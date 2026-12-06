/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
The thermal entropy per mode `g(t) = (t+1) log(t+1) − t log t` and its inverse `gInv` on `[0,∞)`. Native: own work, not derived from openai/math.

`g` is continuous, `g 0 = 0`, strictly increasing on `[0,∞)` (its derivative `log((t+1)/t)` is positive
for `t > 0`) and unbounded (`g t ≥ log (t+1)`). So for `s ≥ 0` the lower level cut `{t ≥ 0 | s ≤ g t}`
is the ray `[t₀, ∞)` with `g t₀ = s` (intermediate value theorem), and `gInv s = t₀`. -/
import QITFoundation.R50.Native.Fock.Basic

noncomputable section

namespace Native.Fock

open Set Real

theorem g_zero : g 0 = 0 := by simp [g]

theorem continuous_g : Continuous g := by
  have h : g = fun t => (t + 1) * log (t + 1) - t * log t := rfl
  rw [h]
  exact (continuous_mul_log.comp (continuous_id.add continuous_const)).sub continuous_mul_log

/-- `g' t = log (t+1) − log t` for `t > 0`. -/
theorem hasDerivAt_g {t : ℝ} (ht : 0 < t) : HasDerivAt g (log (t + 1) - log t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x + 1) * log (x + 1)) (log (t + 1) + 1) t := by
    exact ((hasDerivAt_mul_log (x := t + 1) (by linarith)).comp t
      ((hasDerivAt_id t).add_const 1)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun x : ℝ => x * log x) (log t + 1) t := hasDerivAt_mul_log ht.ne'
  exact (h1.sub h2).congr_deriv (by ring)

theorem g_strictMonoOn : StrictMonoOn g (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_g.continuousOn fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_g ht).deriv, sub_pos]
  exact log_lt_log ht (lt_add_one t)

theorem g_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  rw [← g_zero]
  exact g_strictMonoOn.monotoneOn self_mem_Ici ht ht

/-- `g t ≥ log (t+1)` on `[0,∞)`, so `g` is unbounded. -/
theorem log_add_one_le_g {t : ℝ} (ht : 0 ≤ t) : log (t + 1) ≤ g t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [g]
  have : t * log t ≤ t * log (t + 1) :=
    mul_le_mul_of_nonneg_left (log_le_log ht (by linarith)) ht.le
  simp only [g]
  nlinarith

/-- For `s ≥ 0` there is `t₀ ≥ 0` with `g t₀ = s` (intermediate value theorem on `[0, eˢ − 1]`). -/
theorem exists_g_eq {s : ℝ} (hs : 0 ≤ s) : ∃ t, 0 ≤ t ∧ g t = s := by
  set T := exp s - 1
  have hT : 0 ≤ T := by simp only [T, sub_nonneg]; exact one_le_exp hs
  have hgT : s ≤ g T := by
    have := log_add_one_le_g hT
    rwa [show T + 1 = exp s by simp [T], log_exp] at this
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hT continuous_g.continuousOn
    (show s ∈ Icc (g 0) (g T) from ⟨by rw [g_zero]; exact hs, hgT⟩)
  exact ⟨t, ht.1, hgt⟩

theorem gInv_eq_of_g_eq {s t : ℝ} (ht : 0 ≤ t) (hgt : g t = s) : gInv s = t := by
  have hset : {u : ℝ | 0 ≤ u ∧ s ≤ g u} = Ici t := by
    ext u
    simp only [mem_ofPred_eq, mem_Ici, ← hgt]
    constructor
    · rintro ⟨hu, h⟩
      exact (g_strictMonoOn.le_iff_le ht hu).1 h
    · intro h
      exact ⟨ht.trans h, g_strictMonoOn.monotoneOn ht (ht.trans h) h⟩
  rw [gInv, hset, csInf_Ici]

theorem g_gInv {s : ℝ} (hs : 0 ≤ s) : g (gInv s) = s := by
  obtain ⟨t, ht, hgt⟩ := exists_g_eq hs
  rw [gInv_eq_of_g_eq ht hgt, hgt]

theorem gInv_g {t : ℝ} (ht : 0 ≤ t) : gInv (g t) = t := gInv_eq_of_g_eq ht rfl

theorem gInv_nonneg (s : ℝ) : 0 ≤ gInv s := by
  obtain ⟨t, ht, hgt⟩ := exists_g_eq (le_max_right s 0)
  have hne : ({u : ℝ | 0 ≤ u ∧ s ≤ g u}).Nonempty := ⟨t, ht, hgt ▸ le_max_left s 0⟩
  exact le_csInf hne fun u hu => hu.1

end Native.Fock
