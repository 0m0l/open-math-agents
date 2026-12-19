import OMAStatements.S_mo_474120
import Mathlib.Algebra.Polynomial.Splits

open OMA.S_mo_474120
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_474120.main := by
  intro F _ _ _ f hf
  let p : Polynomial F := X ^ Fintype.card F - X
  let g := EuclideanDomain.gcd f p
  change ((∃ a : F, f.eval a = 0) ↔ 1 ≤ g.natDegree) ∧
    ((∃ a : F, f.eval a = 0) ↔ ¬ IsUnit g)
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hleft : g ∣ f := EuclideanDomain.gcd_dvd_left f p
  have hright : g ∣ p := EuclideanDomain.gcd_dvd_right f p
  have hg : g ≠ 0 := by
    intro h
    exact hf (zero_dvd_iff.mp (h ▸ hleft))
  have hp : p.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hcard
  have hs : p.Splits := by
    rw [splits_iff_card_roots]
    change (X ^ Fintype.card F - X : Polynomial F).roots.card = _
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq F hcard]
    simp
  have hdegree : (∃ a : F, f.eval a = 0) ↔ 1 ≤ g.natDegree := by
    constructor
    · rintro ⟨a, ha⟩
      have hap : IsRoot p a := by
        simp [p, IsRoot, FiniteField.pow_card]
      have hd : X - C a ∣ g :=
        EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr hap)
      simpa using natDegree_le_of_dvd hd hg
    · intro hd
      have hdeg : g.degree ≠ 0 := degree_ne_of_natDegree_ne (Nat.ne_of_gt hd)
      obtain ⟨a, ha⟩ := (hs.of_dvd hp.ne_zero hright).exists_eval_eq_zero hdeg
      exact ⟨a, eval_eq_zero_of_dvd_of_eval_eq_zero hleft ha⟩
  exact ⟨hdegree, hdegree.trans ⟨not_isUnit_of_natDegree_pos g,
    fun hu => natDegree_pos_of_not_isUnit_of_dvd_monic hp hu hright⟩⟩
