#!/usr/bin/env python3
"""Rewrite generalized-field-notation uses `recv.<ncname>` of the 48 NC constants into explicit
`(QITFoundation.Native.<rel> recv)` calls, outside comments. Receiver may be an identifier, a dotted
chain (a.b.c), or a parenthesised expression, including nesting. Usage: rewrite_dots.py nc48.txt ROOT"""
import re, glob, sys, os
nc48 = [l.strip() for l in open(sys.argv[1]) if l.strip()]
root = sys.argv[2]
info = {}
for n in nc48:
    rel = n[len('AxQM.'):]
    sh = rel.split('.')[-1]
    if sh == 'eq_1':
        continue
    info[sh] = rel

def comment_mask(s):
    mask = [False] * len(s); i = 0; depth = 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1; mask[i] = mask[i + 1] = True; i += 2; continue
        if s.startswith('-/', i) and depth:
            depth -= 1; mask[i] = mask[i + 1] = True; i += 2; continue
        if depth:
            mask[i] = True; i += 1; continue
        if s.startswith('--', i):
            while i < len(s) and s[i] != '\n':
                mask[i] = True; i += 1
            continue
        i += 1
    return mask

IDCH = lambda ch: ch.isalnum() or ch in "_'?!«»"

def recv_start(s, j):
    """s[j] is the char right before the dot. Return start index of the receiver term."""
    while True:
        if j < 0:
            return 0
        if s[j] == ')':
            d = 0
            while j >= 0:
                if s[j] == ')': d += 1
                elif s[j] == '(':
                    d -= 1
                    if d == 0: break
                j -= 1
            j -= 1
            continue
        if IDCH(s[j]):
            while j >= 0 and IDCH(s[j]):
                j -= 1
            if j >= 0 and s[j] == '.' and j - 1 >= 0 and (IDCH(s[j - 1]) or s[j - 1] == ')'):
                j -= 1
                continue
            return j + 1
        return j + 1

total = 0
for f in sorted(glob.glob(os.path.join(root, 'QITFoundation/Native/NC/**/*.lean'), recursive=True)):
    s = open(f).read(); cnt = 0
    while True:
        mask = comment_mask(s)
        hit = None
        for sh, rel in sorted(info.items(), key=lambda x: -len(x[0])):
            for m in re.finditer(r'\.' + re.escape(sh) + r'(?![A-Za-z0-9_\'?!])', s):
                if mask[m.start()]:
                    continue
                st = recv_start(s, m.start() - 1)
                recv = s[st:m.start()]
                base = recv.split('.')
                # declarations / qualified names:  `def State.foo`, `State.foo`, `PureState.foo`, `AxQM.State.foo`
                if recv in ('State', 'PureState', 'AxQM', 'AxQM.State', 'AxQM.PureState') or recv.startswith('QITFoundation'):
                    continue
                if not recv or recv[-1] in ' \n':
                    continue
                hit = (st, m.end(), recv, rel)
                break
            if hit:
                break
        if not hit:
            break
        st, en, recv, rel = hit
        s = s[:st] + '(QITFoundation.Native.' + rel + ' ' + recv + ')' + s[en:]
        cnt += 1
    if cnt:
        open(f, 'w').write(s); total += cnt
        print(os.path.relpath(f, root), cnt)
print('total', total)
