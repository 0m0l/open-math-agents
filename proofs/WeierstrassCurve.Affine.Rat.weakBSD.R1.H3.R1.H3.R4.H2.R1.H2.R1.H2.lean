import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1

/-!
The cardinality of the stable point quotient follows by comparing the two dyadic
growth laws. This comparison is due to @brennanmceachran in the merged
`finite_layer_witness` proof. The logarithm then removes the power of two.
https://github.com/lefttosolve2/open-math-agents/blob/7426aa3819b95b23ad41b2f08ecc3f65b01fc9a8/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1.lean
-/

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
  (index_range_nsmul_eq relIndex_torsion_bound card_quotient_range_nsmul_pow_succ)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1 (quotient_growth)

private theorem log_two_pow_mul (r m : ℕ) (hm : m ≠ 0) :
    Nat.log 2 (2 ^ r * m) = r + Nat.log 2 m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_right_comm, Nat.log_mul_base (by decide : 1 < 2)
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hm), ih]
    omega

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1.H2 := by
  intro A B _ _ _ hB U V
  have hfin : Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) := by
    apply Nat.finite_of_card_ne_zero
    change (nsmulAddMonoidHom (α := A) 2).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  obtain ⟨hp, i, hi⟩ := quotient_growth A 2 hfin
  obtain ⟨j, hj⟩ := card_quotient_range_nsmul_pow_succ (A := A)
  have hu : Nat.card (A ⧸ U) = 2 ^ Module.finrank ℤ A :=
    Nat.eq_of_mul_eq_mul_right (hp (max i j))
      ((hi (max i j) (le_max_left ..)).symm.trans (hj _ (le_max_right ..)))
  letI : Finite {x : B // (2 : ℕ) • x = 0} := hB
  letI : Finite ((nsmulAddMonoidHom (α := B) 2).ker) := by
    change Finite {x : B // (2 : ℕ) • x = 0}
    infer_instance
  letI : Finite V := Finite.of_injective _ (AddSubgroup.inclusion_injective
    (show V ≤ (nsmulAddMonoidHom (α := B) 2).ker from inf_le_left))
  rw [hu, log_two_pow_mul _ _ Nat.card_pos.ne']
