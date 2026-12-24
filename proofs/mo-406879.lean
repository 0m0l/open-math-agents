import OMAStatements.S_mo_406879

/-!
Proof for YuerWu's question. The trace of a field need not determine the
trace of its curl. The bound makes the *flux* independent of the choice of
field. Extend this functional without increasing its norm, then apply Riesz
representation on the space of square integrable boundary fields.
-/

-- Credit: @fallen-blossom

open MeasureTheory InnerProductSpace OMA.S_mo_406879
open scoped RealInnerProductSpace

private theorem represent {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (R : V → W → Prop) (hz : R 0 0)
    (ha : ∀ x y u v, R x u → R y v → R (x + y) (u + v))
    (hs : ∀ (a : ℝ) x u, R x u → R (a • x) (a • u))
    (N : W) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x u, R x u → |⟪N, u⟫| ≤ C * ‖x‖) :
    ∃ B : V, ‖B‖ ≤ C ∧ ∀ x u, R x u → ⟪N, u⟫ = ⟪B, x⟫ := by
  classical
  have same {x : V} {u v : W} (hu : R x u) (hv : R x v) : ⟪N, u⟫ = ⟪N, v⟫ := by
    have h := hb _ _ (ha _ _ _ _ hu (hs (-1) _ _ hv))
    simp only [neg_one_smul, add_neg_cancel, norm_zero, mul_zero, ← sub_eq_add_neg,
      inner_sub_right, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  let S : Submodule ℝ V :=
    { carrier := {x | ∃ u, R x u}
      zero_mem' := ⟨0, hz⟩
      add_mem' := by
        rintro x y ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨_, ha x y u v hu hv⟩
      smul_mem' := by
        rintro a x ⟨u, hu⟩
        exact ⟨_, hs a x u hu⟩ }
  have hex (x : S) : ∃ u, R x u := x.property
  choose t ht using hex
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪N, t x⟫
      map_add' := by
        intro x y
        exact (same (ht (x + y)) (ha _ _ _ _ (ht x) (ht y))).trans (inner_add_right _ _ _)
      map_smul' := by
        intro a x
        change ⟪N, t (a • x)⟫ = a * ⟪N, t x⟫
        rw [same (ht (a • x)) (hs a _ _ (ht x)), real_inner_smul_right] }
  have hL (x : S) : ‖L x‖ ≤ C * ‖x‖ := by
    rw [Real.norm_eq_abs]
    exact hb _ _ (ht x)
  obtain ⟨g, hg, hgNorm⟩ := exists_extension_norm_eq S (L.mkContinuous C hL)
  refine ⟨(toDual ℝ V).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgNorm]
    exact L.mkContinuous_norm_le hC hL
  · intro x u hu
    let y : S := ⟨x, u, hu⟩
    rw [toDual_symm_apply]
    exact (same hu (ht y)).trans (hg y).symm

private theorem rot_add {F G : Space → Space} (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (x : Space) :
    rot (F + G) x = rot F x + rot G x := by
  have df := hF.differentiable one_ne_zero x
  have dg := hG.differentiable one_ne_zero x
  apply PiLp.ext
  intro i
  simp [rot, fderiv_add df dg]
  abel

private theorem rot_scale {F : Space → Space} (hF : ContDiff ℝ 1 F)
    (a : ℝ) (x : Space) : rot (a • F) x = a • rot F x := by
  have df := hF.differentiable one_ne_zero x
  apply PiLp.ext
  intro i
  simp [rot, fderiv_const_smul df a, mul_sub]

theorem OMA.solution : type_of% @OMA.S_mo_406879.main := by
  intro _ μ ν N C hC
  constructor
  · intro h
    have hz : Traces μ ν 0 0 := by
      refine ⟨fun _ => 0, contDiff_const, Lp.coeFn_zero Space 2 ν, ?_⟩
      filter_upwards [Lp.coeFn_zero Space 2 μ] with x hx
      change (0 : Lp Space 2 μ) x = (0 : Space) at hx
      rw [hx]
      apply PiLp.ext
      intro i
      simp [rot]
    have ha : ∀ x y u v, Traces μ ν x u → Traces μ ν y v →
        Traces μ ν (x + y) (u + v) := by
      rintro x y u v ⟨F, hF, hx, hu⟩ ⟨G, hG, hy, hv⟩
      refine ⟨F + G, hF.add hG, ?_, ?_⟩
      · filter_upwards [hx, hy, Lp.coeFn_add x y] with p hxp hyp hadd
        rw [hadd, Pi.add_apply, hxp, hyp, Pi.add_apply]
      · filter_upwards [hu, hv, Lp.coeFn_add u v] with p hup hvp hadd
        rw [hadd, Pi.add_apply, hup, hvp, rot_add hF hG]
    have hs : ∀ (a : ℝ) x u, Traces μ ν x u → Traces μ ν (a • x) (a • u) := by
      rintro a x u ⟨F, hF, hx, hu⟩
      refine ⟨a • F, contDiff_const.smul hF, ?_, ?_⟩
      · filter_upwards [hx, Lp.coeFn_smul a x] with p hxp hsmul
        rw [hsmul, Pi.smul_apply, hxp, Pi.smul_apply]
      · filter_upwards [hu, Lp.coeFn_smul a u] with p hup hsmul
        rw [hsmul, Pi.smul_apply, hup, rot_scale hF a]
    exact represent (Traces μ ν) hz ha hs N C hC h
  · rintro ⟨B, hB, hs⟩ f g hfg
    rw [hs f g hfg, ← L2.inner_def]
    exact (abs_real_inner_le_norm B f).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

