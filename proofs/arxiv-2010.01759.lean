import OMAStatements.S_arxiv_2010_01759
import Mathlib

open OMA.S_arxiv_2010_01759 PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  unfold kSeries
  set u := loweringUnit (MvPolynomial (Fin n) ℤ)
  have h1 : (1 - X : PowerSeries (MvPolynomial (Fin n) ℤ)) ^ r = (u ^ (r : ℤ)).val := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  rw [h1, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  push_cast
  ring
