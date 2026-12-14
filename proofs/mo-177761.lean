import OMAStatements.S_mo_177761
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hX : (X ^ Fintype.card K - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hg : gcd f (X ^ Fintype.card K - X) ≠ 0 := by
    intro h
    rw [gcd_eq_zero_iff] at h
    exact hX h.2
  constructor
  · rintro ⟨a, ha⟩
    have h1 : X - C a ∣ f := dvd_iff_isRoot.2 ha
    have h2 : X - C a ∣ X ^ Fintype.card K - X :=
      dvd_iff_isRoot.2 (by simp [IsRoot, FiniteField.pow_card])
    have h3 : X - C a ∣ gcd f (X ^ Fintype.card K - X) := dvd_gcd h1 h2
    have := natDegree_le_of_dvd h3 hg
    rw [natDegree_X_sub_C] at this
    omega
  · intro h
    have hs : Splits (X ^ Fintype.card K - X : K[X]) := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq K hq]
      rfl
    have hs2 : Splits (gcd f (X ^ Fintype.card K - X)) := hs.of_dvd hX (gcd_dvd_right _ _)
    obtain ⟨a, ha⟩ := hs2.exists_eval_eq_zero (by
      intro hd
      rw [degree_eq_natDegree hg] at hd
      norm_cast at hd
      omega)
    refine ⟨a, ?_⟩
    have := dvd_iff_isRoot.2 ha
    exact dvd_iff_isRoot.1 (this.trans (gcd_dvd_left _ _))
