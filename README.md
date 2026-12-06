# foundation-ax

Quantum-information foundations in Lean 4, built on the postulates of quantum mechanics as
formalized in [AxQMLib](https://github.com/Axiomatic-AI/AxQMLib).

AxQMLib states the postulates (quantum systems, states, unitary evolution, measurement,
composition by tensor product, observables) as Lean structures and develops Nielsen & Chuang on
top of them. foundation-ax adds the operator and state-level layer used by our paper
formalizations:

- **Postulates/**: Hamiltonian dynamics (propagator, Schrödinger and Heisenberg pictures,
  Heisenberg equation of motion), observables and measurement API on `AxQM.*`.
- **Mathlib/**: density operators, partial traces, spectral calculus, eigenbases, polar
  decomposition, trace norm (duality, triangle inequality, tensor products), von Neumann and
  quantum relative entropy, and the supporting lemmas for Klein's inequality.
- **API/**: state-level entropies, trace distance and relative entropy.
- **Bosonic/**: truncated bosonic modes (annihilation, creation and number operators, exact and
  truncated canonical commutation relations, two-mode systems).

## Guarantees

- Lean `v4.36.0`; depends only on AxQMLib (pinned commit) and the Mathlib it pins.
- Every declaration in `QITFoundation.*` uses only Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). No `sorry`, no `native_decide`, no project-local `axiom`.
  The postulates of quantum mechanics are AxQMLib structures, not Lean axioms.
- CI builds the library and runs the axiom audit `scripts/AxiomAudit.lean` on every push.

## Build

```
lake exe cache get   # Mathlib cache
lake build
lake env lean scripts/AxiomAudit.lean
```

## Use

```toml
[[require]]
name = "QITFoundation"
git = "https://github.com/Englund-Garage/foundation-ax"
rev = "v0.1.0"
```

## Status

v0.1.0 is the core layer. Ports of the Wilde *Quantum Information Theory* layer, the bosonic
Fock-space layer and the channel-coding layer to AxQMLib are in progress for v0.2.0. Open
problems are listed in `SORRY_BOUNTIES.md`.

## Licence

MIT (see `LICENSE`). See `NOTICE` for third-party credits.
