import OMAStatements.S_mo_177761
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  let p : K[X] := X ^ Fintype.card K - X
  have hc : 1 < Fintype.card K := Fintype.one_lt_card
  have hp : p.natDegree = Fintype.card K := FiniteField.X_pow_card_sub_X_natDegree_eq K hc
  have hn : p ≠ 0 := by
    intro h
    simp [h] at hp
    omega
  have hg : gcd f p ≠ 0 := fun h => hn (by simpa [h] using gcd_dvd_right f p)
  change _ ↔ 0 < (gcd f p).natDegree
  constructor
  · rintro ⟨a, ha⟩
    have hd : X - C a ∣ gcd f p := dvd_gcd (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr (by simp [IsRoot, p, FiniteField.pow_card]))
    have hh := natDegree_le_of_dvd hd hg
    simp at hh
    omega
  · intro h
    have hs : p.Splits := by
      apply splits_iff_card_roots.mpr
      rw [hp]
      simp [p, FiniteField.roots_X_pow_card_sub_X]
    have ht := hs.of_dvd hn (gcd_dvd_right f p)
    obtain ⟨a, ha⟩ := ht.exists_eval_eq_zero (by first | exact ne_of_gt h | exact ne_of_gt (natDegree_pos_iff_degree_pos.mp h))
    exact ⟨a, dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr ha) (gcd_dvd_left f p))⟩
