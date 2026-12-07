import sys
fr=set(l.strip()[5:] for l in open('frontier22.txt') if l.strip())
rows=[l.rstrip('\n').split('|') for l in open('evidence/native-nc/bridge-levels.txt') if l.startswith('LEVELS|')]
skip=set(sys.argv[1:])
mods=sorted(set(r[7] for r in rows))
hdr=open('/dev/stdin').read() if False else None
imps=["import QITFoundation.Native.NC"]+["import "+m.replace("QITFoundation.Native.NC","AxQM.NC") for m in mods if m!="QITFoundation.Native.NC"]
out=["/-\nCopyright (c) 2026 Axiomatic_AI. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/"]+imps+["""
/-!
# Bridge: native N&C re-derivations = AxQMLib N&C constants

For every non-internal constant declared in `QITFoundation.Native.NC.*` that has an AxQMLib
counterpart `AxQM.<rel>`, this file proves `@QITFoundation.Native.<rel>.{us} = @AxQM.<rel>.{us}`
by `rfl`, with explicit universe levels. Equality of the constants implies equality of their types.
(The two auto-generated `congr_simp` lemmas have no AxQMLib counterpart and are omitted.)

This module imports `AxQM.NC.*` on purpose; it lives in its own library `QITFoundationNativeBridge`
and is never imported by `QITFoundation.Native.NC`.
-/

namespace QITFoundation.Native.Bridge
"""]
n=0;nf=0
for r in rows:
    rel,lv,has=r[1],r[2],r[3]
    if has!='true' or rel in skip: continue
    u=f".{{{lv}}}" if lv else ""
    tag=" (frontier 22)" if rel in fr else ""
    nf+= rel in fr
    out.append(f"/-- Bridge{tag}: `QITFoundation.Native.{rel}` = `AxQM.{rel}`. -/\ntheorem {rel}_bridge{u} :\n    @QITFoundation.Native.{rel}{u} = @AxQM.{rel}{u} := rfl\n")
    n+=1
out.append("end QITFoundation.Native.Bridge\n")
open('QITFoundation/Native/Bridge/NC.lean','w').write("\n".join(out))
print(n,"lemmas;",nf,"frontier")
