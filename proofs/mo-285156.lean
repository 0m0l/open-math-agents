import OMAStatements.S_mo_285156
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_285156.main := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hp : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℚ[X]) = cyclotomic 5 ℚ := by
    rw [cyclotomic_prime ℚ 5]
    simp [Finset.sum_range_succ]
    ring
  rw [hp]
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  haveI : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  haveI : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  let g := galCyclotomicEquivUnitsZMod (n := 5) (K := ℚ) (L := CyclotomicField 5 ℚ) hirr
  haveI : IsCyclic (ZMod 5)ˣ := ZMod.isCyclic_units_prime (by norm_num)
  refine ⟨isCyclic_of_surjective g.symm.toMonoidHom g.symm.surjective, ?_⟩
  rw [Nat.card_congr g.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide
