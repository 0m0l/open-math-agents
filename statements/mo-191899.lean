import Mathlib

namespace OMA.S_mo_191899

open Filter

noncomputable def sigma (n : ℕ) : ℝ :=
  (Nat.divisors n).sum (fun d => (d : ℝ))

noncomputable def H (n : ℕ) : ℝ :=
  (Finset.Icc 1 n).sum (fun k => (1 : ℝ) / (k : ℝ))

noncomputable def eulerGamma : ℝ :=
  limUnder atTop (fun n : ℕ => H n - Real.log (n : ℝ))

noncomputable def robin (n : ℕ) : Prop :=
  sigma n / ((n : ℝ) * Real.log (Real.log (n : ℝ))) < Real.exp eulerGamma

noncomputable def lagarias (n : ℕ) : Prop :=
  sigma n < H n + Real.exp (H n) * Real.log (H n)

noncomputable def weakened (n : ℕ) : Prop :=
  sigma n / ((n : ℝ) * Real.log (Real.log (n : ℝ) + eulerGamma)) <
    Real.exp eulerGamma +
      (Real.log (n : ℝ) + eulerGamma) /
        ((n : ℝ) * Real.log (Real.log (n : ℝ) + eulerGamma))

theorem main :
    (∀ n : ℕ, 1 < Real.log (Real.log (n : ℝ)) → weakened n → lagarias n) ∧
    (∀ n : ℕ, 1 < Real.log (Real.log (n : ℝ)) → robin n → weakened n) := by
  sorry

end OMA.S_mo_191899
