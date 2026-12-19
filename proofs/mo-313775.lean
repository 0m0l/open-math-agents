import OMAStatements.S_mo_313775
import Mathlib

-- Problem: mo-313775
-- Upstream: https://mathoverflow.net/questions/313775
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_313775
open OMA.S_mo_313775 WeierstrassCurve

lemma coords {z : ℂ} (hz : z ∈ K) :
    ∃ a b : ℚ, z.re = a ∧ z.im = b := by
  unfold K at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = Complex.I := hx
    exact ⟨0, 1, by simp⟩
  | algebraMap x => exact ⟨x, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb⟩ := hx
    obtain ⟨c,d,hc,hd⟩ := hy
    exact ⟨a+c,b+d,by simp [ha,hb,hc,hd]⟩
  | inv x _ hx =>
    obtain ⟨a,b,ha,hb⟩ := hx
    exact ⟨a/(a*a+b*b),-b/(a*a+b*b),by
      simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,ha,hb]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb⟩ := hx
    obtain ⟨c,d,hc,hd⟩ := hy
    exact ⟨a*c-b*d,a*d+b*c,by simp [ha,hb,hc,hd]⟩

lemma negY_aux (x y : ℂ) : EC.negY x y = -y := by
  simp [Affine.negY, EC, E, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma small : weberField ≤ K := by
  refine sup_le le_rfl (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨x,y,⟨h,ht⟩,rfl⟩
  rw [two_smul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some,
    Affine.Point.some.injEq] at ht
  have hy := ht.2
  rw [negY_aux] at hy
  have hzero : y = 0 := by linear_combination hy / 2
  have he := h.1
  rw [Affine.equation_iff, hzero] at he
  norm_num [EC, E, WeierstrassCurve.baseChange, WeierstrassCurve.map] at he
  have hm : x * (x^2 - 2) = 0 := by linear_combination -he
  rcases mul_eq_zero.mp hm with hx | hx
  · rw [hx, zero_pow (by decide : 2 ≠ 0)]
    exact K.zero_mem
  · rw [sub_eq_zero.mp hx]
    simp

lemma tors {x : ℂ} (hx : x^2 = 2) : affineTwoTorsion x 0 := by
  have h : EC.Nonsingular x 0 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num [EC, E, WeierstrassCurve.baseChange, WeierstrassCurve.map, hx,
      show x^3 = 2*x by rw [pow_succ, hx]]
  refine ⟨h, ?_⟩
  rw [two_smul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some,
    Affine.Point.some.injEq, negY_aux, neg_zero]
  exact ⟨rfl,rfl⟩

end OMA.Aux_mo_313775

open OMA.Aux_mo_313775 OMA.S_mo_313775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  intro heq
  let x : ℂ := ↑(Real.sqrt 2)
  have hx : x^2 = 2 := by
    unfold x
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hm : x ∈ torsionField :=
    (le_sup_right : _ ≤ torsionField) (IntermediateField.subset_adjoin _ _
      ⟨x,0,tors hx,Or.inl rfl⟩)
  rw [heq] at hm
  obtain ⟨a,_,ha,_⟩ := coords (small hm)
  exact irrational_sqrt_two ⟨a, ha.symm⟩
