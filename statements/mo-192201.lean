import Mathlib

namespace OMA.S_mo_192201

noncomputable def binomPoly (n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial n : ℚ)⁻¹) *
    Finset.prod (Finset.range n) (fun i => Polynomial.X - Polynomial.C (i : ℚ))

noncomputable def newtonCoeff (f : Polynomial ℚ) (n : ℕ) : ℚ :=
  Finset.sum (Finset.range (n + 1))
    (fun k => (-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * f.eval (k : ℚ))

noncomputable def newtonDivide (f : Polynomial ℚ) : Polynomial ℚ :=
  Finset.sum (Finset.range (f.natDegree + 1))
    (fun n => Polynomial.C (newtonCoeff f n / ((n + 1 : ℕ) : ℚ)) * binomPoly n)

theorem main : ∀ (f : Polynomial ℚ) (m : ℕ),
    (newtonDivide f).eval (m : ℚ) =
      (1 / ((m + 1 : ℕ) : ℚ)) *
        Finset.sum (Finset.range (m + 1)) (fun k => f.eval (k : ℚ)) := by
  sorry

end OMA.S_mo_192201
