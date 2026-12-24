import OMAStatements.S_mo_509401
import Mathlib

/-! The `k`-th derivative of `z ↦ (z + 1) ^ (-s)` is `(∏ i < k, (-s - i)) * (z + 1) ^ (-s - k)`
(shift invariance and the formula for iterated derivatives of integer powers), and
`∑ 1 / (n + 1) ^ (s + k)` is the Riemann zeta value at `s + k > 1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := by
  intro s k h f
  have hD : ∀ z : ℂ, iteratedDeriv k f z =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * (z + 1) ^ (-(s : ℤ) - (k : ℤ)) := by
    intro z
    have h1 := iteratedDeriv_comp_add_const (n := k) (f := fun y : ℂ => y ^ (-(s : ℤ)))
      (s := (1 : ℂ))
    have h2 : iteratedDeriv k f z = iteratedDeriv k (fun y : ℂ => y ^ (-(s : ℤ))) (z + 1) :=
      congrFun h1 z
    rw [h2, iteratedDeriv_eq_iterate, iter_deriv_zpow]
    simp only [Int.cast_neg, Int.cast_natCast]
  have hp : ∀ n : ℕ, ((n : ℂ) + 1) ^ (-(s : ℤ) - (k : ℤ)) = 1 / ((n : ℂ) + 1) ^ (s + k) := by
    intro n
    have e : -(s : ℤ) - (k : ℤ) = -((s + k : ℕ) : ℤ) := by omega
    rw [e, zpow_neg, zpow_natCast, one_div]
  have hz : riemannZeta ((s + k : ℕ) : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (s + k) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [Complex.natCast_re]; exact_mod_cast h)]
    refine tsum_congr (fun n => ?_)
    rw [Complex.cpow_natCast]
  rw [hz, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [hD, hp]
