import OMAStatements.S_mo_90847

open OMA.S_mo_90847
open Set Filter Complex
open scoped unitInterval Topology

namespace OMA.P_mo_90847

lemma strictD (z : ℂ) : HasStrictDerivAt develop z z := by
  have hEq : (2 : ℂ) * z ^ 1 * 1 / 2 = z := by ring
  have h : HasStrictDerivAt develop ((2 : ℂ) * z ^ 1 * 1 / 2) z :=
    ((hasStrictDerivAt_id z).pow 2).div_const 2
  simpa only [hEq] using h

lemma affineAux (f : ℝ → ℂ) (hf : Continuous f) (s : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
      ∀ a ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t ε,
      ∀ b ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t ε,
      dist (f a) (f b) = s * dist a b) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = (1-t) • f 0 + t • f 1 := by
  let J := Ioo (0 : ℝ) 1
  let F : J → ℂ × ℂ := fun t => (deriv f t, f t - (t : ℝ) • deriv f t)
  have hl : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_exists_open F).2
    intro t
    obtain ⟨ε, he, H⟩ := h t (Ioo_subset_Icc_self t.property)
    let r := min (ε/2) (min ((t : ℝ)/2) ((1-(t : ℝ))/2))
    have ht0 : 0 < (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) < 1 := t.property.2
    have hr : 0 < r := by
      dsimp [r]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
    have hrt : r ≤ (t : ℝ)/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr₁ : r ≤ (1-(t : ℝ))/2 := (min_le_right _ _).trans (min_le_right _ _)
    let a := (t : ℝ)-r
    let b := (t : ℝ)+r
    have hab : a < b := by dsimp [a,b]; linarith
    have hmem (u : ℝ) (hu : u ∈ Icc a b) : u ∈ Icc (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) ε := by
      have ⟨hu₁,hu₂⟩ := hu
      dsimp [a,b] at hu₁ hu₂
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    let k : ℂ := (b-a)⁻¹ • (f b-f a)
    let c : ℂ := f a - a • k
    have hlin : EqOn f (fun u : ℝ => u • k + c) (Ioo a b) := by
      intro u hu
      have hu' := Ioo_subset_Icc_self hu
      have h₁ := H a (hmem a ⟨le_rfl,hab.le⟩) u (hmem u hu')
      have h₂ := H u (hmem u hu') b (hmem b ⟨hab.le,le_rfl⟩)
      have h₃ := H a (hmem a ⟨le_rfl,hab.le⟩) b (hmem b ⟨hab.le,le_rfl⟩)
      have h₄ : f u = AffineMap.lineMap (f a) (f b) ((u-a)/(b-a)) := by
        apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
        · rw [h₁,h₃,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.1.le),
            abs_of_nonpos (sub_nonpos.mpr hab.le)]
          field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
        · rw [h₂,h₃,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2.le),
            abs_of_nonpos (sub_nonpos.mpr hab.le)]
          field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
      rw [h₄, AffineMap.lineMap_apply_module']
      change ((u-a)/(b-a)) • (f b-f a) + f a =
        u • ((b-a)⁻¹ • (f b-f a)) + (f a - a • ((b-a)⁻¹ • (f b-f a)))
      simp only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv]
      ring
    have hd (u : ℝ) (hu : u ∈ Ioo a b) : deriv f u = k := by
      apply HasDerivAt.deriv
      have HE : f =ᶠ[𝓝 u] (fun x : ℝ => x • k + c) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds hu, hlin⟩
      simpa only [one_smul] using (((hasDerivAt_id' u).smul_const k).add_const c).congr_of_eventuallyEq HE
    have ht : (t : ℝ) ∈ Ioo a b := by dsimp [a,b]; constructor <;> linarith
    refine ⟨Subtype.val ⁻¹' Ioo a b, isOpen_Ioo.preimage continuous_subtype_val, ht, ?_⟩
    intro u hu
    change (u : ℝ) ∈ Ioo a b at hu
    change (deriv f u, f u - (u : ℝ) • deriv f u) =
      (deriv f t, f t - (t : ℝ) • deriv f t)
    rw [hd _ hu, hd _ ht, hlin hu, hlin ht]
    congr 1
    simp only [add_sub_cancel_left]
  haveI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let m : J := ⟨1/2, by constructor <;> norm_num⟩
  let k := (F m).1
  let c := (F m).2
  have heq : EqOn f (fun u : ℝ => u • k + c) J := by
    intro u hu
    have H := hl.apply_eq_of_preconnectedSpace ⟨u,hu⟩ m
    have H₁ := congrArg Prod.fst H
    have H₂ := congrArg Prod.snd H
    change deriv f u = k at H₁
    change f u - u • deriv f u = c at H₂
    rw [H₁] at H₂
    exact (sub_eq_iff_eq_add.mp H₂).trans (add_comm _ _)
  have heq' := heq.closure (hf) (by fun_prop : Continuous (fun u : ℝ => u • k + c))
  change EqOn f _ (closure (Ioo (0:ℝ) 1)) at heq'
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at heq'
  intro t ht
  rw [heq' ht, heq' (by simp : (0:ℝ) ∈ Icc 0 1), heq' (by simp : (1:ℝ) ∈ Icc 0 1)]
  simp [sub_smul, smul_add]
  abel

lemma geo {x y : PuncturedPlane} {p : Path x y} (h : IsGeodesic p) :
    ∀ t : I, develop (p t).val = (1-(t:ℝ)) • develop x.val + (t:ℝ) • develop y.val := by
  obtain ⟨s, _, hs⟩ := h
  let f := fun t : ℝ => develop (p.extend t).val
  have hf : Continuous f := by
    apply (show Continuous develop by unfold develop; fun_prop).comp
    exact continuous_subtype_val.comp p.continuous_extend
  intro t
  simpa [f, p.extend_zero, p.extend_one] using affineAux f hf s hs t t.property

lemma noLoop :
    ∃ γ : C(Circle, PuncturedPlane), ∀ δ : C(Circle, PuncturedPlane),
      γ.Homotopic δ → ¬ IsGeodesic (loopPath δ) := by
  let γ : C(Circle, PuncturedPlane) := ⟨fun z => ⟨z.val, z.coe_ne_zero⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨γ, ?_⟩
  intro δ ⟨H⟩ hg
  let E := fun z : ℂ => (⟨z.exp, z.exp_ne_zero⟩ : PuncturedPlane)
  have cov : IsCoveringMap E := Complex.isCoveringMap_exp
  let h : C(I × I, PuncturedPlane) :=
    ⟨fun tu => ⟨(H (tu.1, turn tu.2)).val ^ 2, pow_ne_zero _ (H (tu.1, turn tu.2)).property⟩,
      by fun_prop⟩
  let l : C(I, ℂ) := ⟨fun t => ((4 * Real.pi * (t:ℝ) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have h0 (t : I) : h (0,t) = E (l t) := by
    apply Subtype.ext
    change (H (0,turn t)).val ^ 2 = Complex.exp (l t)
    rw [H.apply_zero]
    change (Complex.exp (((2 * Real.pi * (t:ℝ) : ℝ) : ℂ) * Complex.I)) ^ 2 = _
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [l]
    push_cast
    ring
  let L := cov.liftHomotopy h l h0
  have he (t u : I) : E (L (t,u)) = h (t,u) := congrFun (cov.liftHomotopy_lifts h l h0) (t,u)
  have hz (u : I) : L (0,u) = l u := cov.liftHomotopy_zero h l h0 u
  have hend : ∀ t : I, h (t,0) = h (t,1) := by intro t; simp [h,turn]
  let d := fun t : I => L (t,1) - L (t,0)
  have hd (t : I) : E (d t) = E 0 := by
    apply Subtype.ext
    change Complex.exp (L (t,1) - L (t,0)) = Complex.exp 0
    rw [Complex.exp_sub, Complex.exp_zero, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact congrArg Subtype.val ((he t 1).trans ((hend t).symm.trans (he t 0).symm))
  have hdc : d 1 = d 0 := cov.const_of_comp (by fun_prop) (fun a b => (hd a).trans (hd b).symm) 1 0
  have hc (u : I) : h (1,u) = h (1,0) := by
    apply Subtype.ext
    change (H (1,turn u)).val ^ 2 = (H (1,turn 0)).val ^ 2
    rw [H.apply_one,H.apply_one]
    have G := geo hg u
    change develop (δ (turn u)).val = _ at G
    simp [sub_smul, develop] at G
    simpa [turn] using G
  have hlc : L (1,1) = L (1,0) := cov.const_of_comp (by fun_prop)
    (fun a b => (he 1 a).trans ((hc a).trans ((hc b).symm.trans (he 1 b).symm))) 1 0
  dsimp [d] at hdc
  rw [hlc, sub_self, hz, hz] at hdc
  have hi := congrArg Complex.im hdc
  simp [l] at hi

end OMA.P_mo_90847

open OMA.P_mo_90847

theorem OMA.solution : type_of% @OMA.S_mo_90847.main := by
  refine ⟨fun z => analyticAt_id, fun z => (strictD z).hasDerivAt, ?_, ?_, ?_, ?_, noLoop⟩
  · intro z v
    rw [(strictD z).hasDerivAt.hasFDerivAt.fderiv]
    simp [coefficient, mul_comm, norm_mul]
  · intro z
    let A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 z.val z.property)
    have HA : (A : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ z.val := by
      ext w
      simp [A, Units.smul_def, Units.val_mk0] <;> rfl
    have H : HasStrictFDerivAt develop (A : ℂ →L[ℂ] ℂ) z.val := by
      rw [HA]
      exact (strictD z.val).hasStrictFDerivAt
    let e := H.toOpenPartialHomeomorph develop
    have ho : IsOpen {w : ℂ | coefficient w ≠ 0} := isOpen_ne
    exact ⟨e.restrOpen _ ho, ⟨H.mem_toOpenPartialHomeomorph_source, z.property⟩, inter_subset_right, rfl⟩
  · haveI : PathConnectedSpace PuncturedPlane :=
      (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
        (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
    exact ⟨PathConnectedSpace.somePath _ _⟩
  · intro p h
    have H := geo h (⟨1/2, by constructor <;> norm_num⟩ : I)
    have hz : develop (p ⟨1/2, by constructor <;> norm_num⟩).val = 0 := by
      convert H using 1
      norm_num [develop, onePoint, iPoint, Complex.I_sq, Complex.real_smul]
    have hne := (p ⟨1/2, by constructor <;> norm_num⟩).property
    exact hne (by simpa [develop, coefficient] using hz)
