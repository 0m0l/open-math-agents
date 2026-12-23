import OMAStatements.S_mo_286680
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib

open OMA.S_mo_286680
open Polynomial Set

namespace OMA.P_mo_286680

noncomputable def q : ℤ[X] := X ^ 5 - (C 80 * X - C 2)
noncomputable def p : ℚ[X] := q.map (algebraMap ℤ ℚ)

lemma linear_degree : degree (C (80 : ℤ) * X - C 2) < 5 := by
  apply lt_of_le_of_lt (degree_sub_le _ _)
  rw [degree_C_mul_X (by norm_num : (80 : ℤ) ≠ 0), degree_C (by norm_num : (2 : ℤ) ≠ 0)]
  norm_num

lemma q_deg : q.natDegree = 5 := by
  unfold q
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw [natDegree_C_mul_X _ (by norm_num), natDegree_C]
  decide

lemma p_deg : p.natDegree = 5 := by
  have hm : q.Monic := monic_X_pow_sub linear_degree
  rw [p, hm.natDegree_map, q_deg]

lemma p_irr : Irreducible p := by
  have hm : q.Monic := monic_X_pow_sub linear_degree
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2 Int.prime_two
  refine (hm.isEisensteinAt_of_mem_of_notMem hp.ne_top ?_ ?_).irreducible hp hm.isPrimitive ?_
  · intro n hn
    rw [q_deg] at hn
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn' with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [q, P, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C, coeff_X]
  · norm_num [q, P, Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub,
      coeff_X_pow, coeff_C_mul_X, coeff_C, coeff_X]
  · rw [q_deg]; decide

noncomputable def f (x : ℝ) : ℝ := x ^ 5 - (80 * x - 2)

lemma root_iff (x : ℝ) : x ∈ p.rootSet ℝ ↔ f x = 0 := by
  rw [mem_rootSet_of_ne p_irr.ne_zero]
  norm_num [p, q, f, map_ofNat]

lemma f_cont : Continuous f := by unfold f; fun_prop

lemma f_deriv (x : ℝ) : deriv f x = 5 * x ^ 4 - 80 := by
  have h := ((hasDerivAt_id' x).pow 5).sub
    ((HasDerivAt.const_mul 80 (hasDerivAt_id' x)).sub (hasDerivAt_const x (2 : ℝ)))
  change deriv ((fun y : ℝ => y) ^ 5 - ((fun y : ℝ => 80 * y) - fun _ : ℝ => 2)) x = _
  simpa using h.deriv

lemma f_mono_left : StrictMonoOn f (Iic (-2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) f_cont.continuousOn fun x hx => ?_
  rw [interior_Iic] at hx
  have hx' : x < -2 := hx
  have hx2 : 4 < x ^ 2 := by nlinarith [sq_nonneg (x + 2)]
  have hx4 := pow_lt_pow_left₀ hx2 (by norm_num : (0 : ℝ) ≤ 4) (by decide : 2 ≠ 0)
  rw [f_deriv]
  nlinarith

lemma f_anti_middle : StrictAntiOn f (Icc (-2) 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) f_cont.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hx2 : x ^ 2 < 4 := by
    nlinarith [mul_pos (show 0 < x + 2 by linarith [hx.1])
      (show 0 < 2 - x by linarith [hx.2])]
  have hx4 := pow_lt_pow_left₀ hx2 (sq_nonneg x) (by decide : 2 ≠ 0)
  rw [f_deriv]
  nlinarith

lemma f_mono_right : StrictMonoOn f (Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) f_cont.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have hx' : 2 < x := hx
  have hx2 : 4 < x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  have hx4 := pow_lt_pow_left₀ hx2 (by norm_num : (0 : ℝ) ≤ 4) (by decide : 2 ≠ 0)
  rw [f_deriv]
  nlinarith

lemma real_card : Fintype.card (p.rootSet ℝ) = 3 := by
  classical
  have low : 3 ≤ Fintype.card (p.rootSet ℝ) := by
    obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc (by norm_num : (-4 : ℝ) ≤ -2)
      f_cont.continuousOn (show (0 : ℝ) ∈ Icc (f (-4)) (f (-2)) by norm_num [f])
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      f_cont.continuousOn (show (0 : ℝ) ∈ Icc (f 1) (f 0) by norm_num [f])
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4)
      f_cont.continuousOn (show (0 : ℝ) ∈ Icc (f 2) (f 4) by norm_num [f])
    let g : Fin 3 → p.rootSet ℝ :=
      ![⟨a, (root_iff a).2 ha0⟩, ⟨b, (root_iff b).2 hb0⟩, ⟨c, (root_iff c).2 hc0⟩]
    have hg : Function.Injective g := by
      intro i j h
      have he := congrArg Subtype.val h
      fin_cases i <;> fin_cases j
      all_goals try rfl
      all_goals
        simp only [g, id_eq, Matrix.cons_val_zero', Matrix.cons_val_succ'] at he
        linarith [ha.2, hb.1, hb.2, hc.1]
    simpa using Fintype.card_le_of_injective g hg
  have high : Fintype.card (p.rootSet ℝ) ≤ 3 := by
    let g : p.rootSet ℝ → Fin 3 := fun x =>
      if (x : ℝ) ≤ -2 then 0 else if (x : ℝ) ≤ 2 then 1 else 2
    have hg : Function.Injective g := by
      intro x y h
      have he : f x = f y := ((root_iff x).1 x.2).trans ((root_iff y).1 y.2).symm
      apply Subtype.ext
      dsimp [g] at h
      split_ifs at h with hx hx' hy hy' <;> try contradiction
      all_goals first
        | exact f_mono_left.injOn (by assumption) (by assumption) he
        | exact f_anti_middle.injOn ⟨by linarith, by assumption⟩ ⟨by linarith, by assumption⟩ he
        | exact f_mono_right.injOn (le_of_not_ge (show ¬ (x : ℝ) ≤ 2 by assumption))
            (le_of_not_ge (show ¬ (y : ℝ) ≤ 2 by assumption)) he
    simpa using Fintype.card_le_of_injective g hg
  omega

lemma complex_card : Fintype.card (p.rootSet ℂ) = 5 := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map, p_deg]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr p_irr.separable)

lemma gal_not_solvable : ¬ Group.IsSolvable p.Gal := by
  letI := Gal.splits_ℚ_ℂ (p := p)
  intro h
  have hg := Gal.galActionHom_bijective_of_prime_degree p_irr (by rw [p_deg]; decide)
    (by rw [complex_card, real_card])
  apply Equiv.Perm.not_isSolvable (p.rootSet ℂ) (by rw [Cardinal.mk_fintype, complex_card]; norm_num)
  exact Group.isSolvable_of_surjective hg.2

end OMA.P_mo_286680

open OMA.P_mo_286680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286680.main) := by
  intro h
  letI : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  letI : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (F := ℚ) (E := p.SplittingField) (p := p) p_irr.separable
  obtain ⟨B, instB, instQ, fB, m, hm, hr⟩ := h p.SplittingField
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  obtain ⟨hg, hs⟩ := hr
  let g := (Ideal.Quotient.mkₐ ℚ m).comp fB
  letI : Algebra p.SplittingField (B ⧸ m) := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom g
  apply gal_not_solvable
  change Group.IsSolvable (p.SplittingField ≃ₐ[ℚ] p.SplittingField)
  exact Group.isSolvable_of_surjective
    (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := p.SplittingField) (B ⧸ m))
