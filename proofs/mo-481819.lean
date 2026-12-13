import OMAStatements.S_mo_481819
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481819.main) := by
  intro H
  obtain ⟨e⟩ := H 1
  have hirr : Irreducible (cyclotomic 4 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  haveI : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  haveI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have g := galXPowEquivUnitsZMod (n := 4) (K := ℚ) (L := CyclotomicField 4 ℚ) hirr
  have h1 : (X ^ 4 - C ((1 : ℤ) : ℚ) : ℚ[X]) = X ^ 4 - 1 := by simp
  rw [h1] at e
  have hc := Nat.card_congr (e.symm.toEquiv.trans g.toEquiv)
  rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hc
  have : Nat.totient 4 = 2 := by decide
  omega
