import Mathlib

namespace OMA.S_mo_405619

theorem main :
    ∀ (d : ℕ) (a b : Fin (d + 1) → ℝ) (_ : ∀ i, a i ≤ b i)
      (u v : (Fin (d + 1) → ℝ) → ℝ)
      (_ : ContDiff ℝ 1 u) (_ : ContDiff ℝ 2 v),
      ∫ x in Set.Icc a b,
        (u x * ∑ i : Fin (d + 1),
            fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1) +
          ∑ i : Fin (d + 1),
            fderiv ℝ u x (Pi.single i 1) * fderiv ℝ v x (Pi.single i 1)) =
        ∑ i : Fin (d + 1),
          ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (b i) x) * fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1)) -
           (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (a i) x) * fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1))) := by
  sorry

end OMA.S_mo_405619
