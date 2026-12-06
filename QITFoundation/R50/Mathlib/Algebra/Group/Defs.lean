import Mathlib.Algebra.Group.Defs

/-!
Compatibility names for natural powers (orchestrator-reviewed).

The reference (fork) environment exposes `Monoid.npow` / `Monoid.toPow` as structure members; in
upstream Mathlib v4.34.1 `Monoid` inherits its power from `NPow` (`Monoid.toNPow`, `Monoid.Pow`).
We export the inherited projection under the old name and deliberately do NOT add a new global
`Pow` instance (an earlier lane draft added `@[default_instance high] instance Monoid.toPow`,
which would change elaboration of `^` everywhere downstream; removed). `Monoid.toPow` is a
version-skew infrastructure name and is excluded from the R50 work set.
-/

namespace Monoid

export NPow (npow)

end Monoid
