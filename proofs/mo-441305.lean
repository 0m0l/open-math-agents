import OMAStatements.S_mo_441305

open Set Filter Topology
open scoped Manifold ContDiff

open OMA.S_mo_441305

noncomputable section

private def height (n : ℕ) (z : Circle) : ℝ := ((z ^ n : Circle) : ℂ).re

private lemma smooth_height (n : ℕ) : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (height n) := by
  letI := finrank_real_complex_fact'
  have hp : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z ^ n) := contMDiff_id.pow n
  exact Complex.reCLM.contDiff.contMDiff.comp ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hp)

private lemma angular_derivatives (n : ℕ) (z : Circle) :
    deriv (fun t : ℝ => height n (z * Circle.exp t)) 0 = -(n : ℝ) * ((z ^ n : Circle) : ℂ).im ∧
    deriv (deriv (fun t : ℝ => height n (z * Circle.exp t))) 0 =
      -(n : ℝ)^2 * ((z ^ n : Circle) : ℂ).re := by
  let w : ℂ := ((z ^ n : Circle) : ℂ)
  have formula (t : ℝ) : height n (z * Circle.exp t) =
      w.re * Real.cos ((n : ℝ) * t) - w.im * Real.sin ((n : ℝ) * t) := by
    unfold height
    rw [mul_pow, ← Circle.exp_natCast_mul]
    simp [w, Circle.coe_exp, Complex.exp_mul_I, Complex.mul_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, -Circle.exp_natCast_mul, -Complex.ofReal_mul]
  have first (t : ℝ) : HasDerivAt (fun s : ℝ => height n (z * Circle.exp s))
      (w.re * (-Real.sin ((n : ℝ) * t) * n) - w.im * (Real.cos ((n : ℝ) * t) * n)) t := by
    simp only [formula]
    have hlin : HasDerivAt (fun s : ℝ => (n : ℝ) * s) n t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact (((Real.hasDerivAt_cos _).comp t hlin).const_mul w.re).sub
      (((Real.hasDerivAt_sin _).comp t hlin).const_mul w.im)
  have first_eq : deriv (fun t : ℝ => height n (z * Circle.exp t)) = fun t =>
      w.re * (-Real.sin ((n : ℝ) * t) * n) - w.im * (Real.cos ((n : ℝ) * t) * n) :=
    funext fun t => (first t).deriv
  have hlin : HasDerivAt (fun s : ℝ => (n : ℝ) * s) n 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)
  have hd : HasDerivAt (fun t : ℝ =>
      w.re * (-Real.sin ((n : ℝ) * t) * n) - w.im * (Real.cos ((n : ℝ) * t) * n))
      (w.re * (-(Real.cos ((n : ℝ) * 0) * n) * n) -
        w.im * ((-Real.sin ((n : ℝ) * 0) * n) * n)) 0 :=
    ((((Real.hasDerivAt_sin _).comp 0 hlin).neg.mul_const (n : ℝ)).const_mul w.re).sub
      ((((Real.hasDerivAt_cos _).comp 0 hlin).mul_const (n : ℝ)).const_mul w.im)
  constructor
  · rw [first_eq]
    simp [w, mul_comm]
  · rw [first_eq, hd.deriv]
    simp [w]
    ring

private lemma height_morse (n : ℕ) (hn : n ≠ 0) : OMA.S_mo_441305.CircleMorse (height n) := by
  letI := finrank_real_complex_fact'
  refine ⟨smooth_height n, ?_⟩
  intro z
  let parameter (t : ℝ) : Circle := z * Circle.exp t
  let chart (w : Circle) : ℝ := Complex.arg (((z⁻¹ * w : Circle) : ℂ))
  have ha : ContDiffAt ℝ ∞ Complex.arg (1 : ℂ) := by
    have hl := Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane
    have hl' : ContDiffAt ℝ ∞ Complex.log (1 : ℂ) := hl.restrict_scalars ℝ
    have hi := Complex.imCLM.contDiff.contDiffAt.comp (1 : ℂ) hl'
    have heq : (fun w : ℂ => (Complex.log w).im) = Complex.arg := funext Complex.log_im
    rw [← heq]
    exact hi
  have hr : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => z⁻¹ * w) :=
    contMDiff_const.mul contMDiff_id
  have hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => ((z⁻¹ * w : Circle) : ℂ)) z :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hr).contMDiffAt
  have ha' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ Complex.arg (((z⁻¹ * z : Circle) : ℂ)) := by
    simpa using ha.contMDiffAt
  have hp : ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞ parameter 0 :=
    (contMDiff_const.mul contMDiff_circleExp).contMDiffAt
  refine ⟨chart, parameter, by simp [parameter], ha'.comp z hc, hp, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (show -Real.pi < (0 : ℝ) by linarith [Real.pi_pos]) Real.pi_pos]
      with t ht
    change Complex.arg (((z⁻¹ * (z * Circle.exp t) : Circle) : ℂ)) = t
    rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact Circle.arg_exp ht.1 ht.2.le
  · exact Filter.Eventually.of_forall fun w => by
      change z * Circle.exp (Complex.arg (((z⁻¹ * w : Circle) : ℂ))) = w
      rw [Circle.exp_arg, ← mul_assoc, mul_inv_cancel, one_mul]
  · obtain ⟨h₁, h₂⟩ := angular_derivatives n z
    change deriv (fun t : ℝ => height n (z * Circle.exp t)) 0 ≠ 0 ∨
      deriv (deriv (fun t : ℝ => height n (z * Circle.exp t))) 0 ≠ 0
    rw [h₁, h₂]
    by_cases hi : ((z ^ n : Circle) : ℂ).im = 0
    · right
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hre : ((z ^ n : Circle) : ℂ).re ≠ 0 := by
        intro hrz
        have hz : ((z ^ n : Circle) : ℂ) = 0 := Complex.ext hrz hi
        simpa using congrArg norm hz
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn')) hre
    · left
      exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) hi

private def angleCenter (i : Fin 4) : ℝ := ![0, 7 * Real.pi / 16, 14 * Real.pi / 16, -11 * Real.pi / 16] i

private def lowAngle (i : Fin 4) : ℝ := angleCenter i - 6 * Real.pi / 16
private def highAngle (i : Fin 4) : ℝ := angleCenter i + 6 * Real.pi / 16
private def liftPatch (i : Fin 4) : Set Circle := Circle.exp '' Ioo (lowAngle i) (highAngle i)
private def basePatch (i : Fin 4) : Set Circle := Circle.exp '' Ioo (2 * lowAngle i) (2 * highAngle i)

private def angleOn (a b : ℝ) (h : b - a < 2 * Real.pi) :
    Ioo a b ≃ₜ (Circle.exp '' Ioo a b) := by
  have hEmb : IsOpenEmbedding (fun t : Ioo a b => Circle.exp t) :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨Circle.exp.continuous.comp continuous_subtype_val,
        fun x y hxy => Subtype.ext (Circle.exp_injOn_Icc h ⟨x.2.1.le, x.2.2.le⟩
          ⟨y.2.1.le, y.2.2.le⟩ hxy),
        isLocalHomeomorph_circleExp.isOpenMap.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap⟩
  exact hEmb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by ext x; simp))

private def doubleInterval (a b : ℝ) : Ioo a b ≃ₜ Ioo (2 * a) (2 * b) where
  toFun t := ⟨2 * t, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  invFun t := ⟨t / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  left_inv t := by ext; simp
  right_inv t := by ext; change 2 * ((t : ℝ) / 2) = (t : ℝ); ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma liftWidth (i : Fin 4) : highAngle i - lowAngle i < 2 * Real.pi := by
  unfold highAngle lowAngle
  linarith [Real.pi_pos]

private lemma baseWidth (i : Fin 4) : 2 * highAngle i - 2 * lowAngle i < 2 * Real.pi := by
  unfold highAngle lowAngle
  linarith [Real.pi_pos]

private def matchPatch (i : Fin 4) : liftPatch i ≃ₜ basePatch i :=
  ((angleOn _ _ (liftWidth i)).symm.trans (doubleInterval _ _)).trans (angleOn _ _ (baseWidth i))

private lemma matchPatch_coe (i : Fin 4) (z : liftPatch i) :
    (matchPatch i z : Circle) = z.val ^ 2 := by
  obtain ⟨t, ht, heq⟩ := z.property
  have hpre : angleOn _ _ (liftWidth i) ⟨t, ht⟩ = z := by
    apply Subtype.ext
    exact heq
  rw [← hpre]
  let e₁ := angleOn (lowAngle i) (highAngle i) (liftWidth i)
  let e₂ := angleOn (2 * lowAngle i) (2 * highAngle i) (baseWidth i)
  let d := doubleInterval (lowAngle i) (highAngle i)
  change (e₂ (d (e₁.symm (e₁ ⟨t, ht⟩)))).val = (e₁ ⟨t, ht⟩).val ^ 2
  rw [e₁.symm_apply_apply]
  change Circle.exp (2 * t) = Circle.exp t ^ 2
  simpa only [Nat.cast_ofNat] using Circle.exp_natCast_mul t 2

private lemma lift_cover : (⋃ i, liftPatch i) = univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨t, ht, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  have hp := Real.pi_pos
  by_cases h₁ : t < -Real.pi / 3
  · refine mem_iUnion.mpr ⟨3, t, ?_, rfl⟩
    change -11 * Real.pi / 16 - 6 * Real.pi / 16 < t ∧ t < -11 * Real.pi / 16 + 6 * Real.pi / 16
    constructor <;> linarith [ht.1, ht.2]
  by_cases h₂ : t < Real.pi / 4
  · refine mem_iUnion.mpr ⟨0, t, ?_, rfl⟩
    change (0 : ℝ) - 6 * Real.pi / 16 < t ∧ t < 0 + 6 * Real.pi / 16
    constructor <;> linarith
  by_cases h₃ : t < 3 * Real.pi / 4
  · refine mem_iUnion.mpr ⟨1, t, ?_, rfl⟩
    change 7 * Real.pi / 16 - 6 * Real.pi / 16 < t ∧ t < 7 * Real.pi / 16 + 6 * Real.pi / 16
    constructor <;> linarith
  · refine mem_iUnion.mpr ⟨2, t, ?_, rfl⟩
    change 14 * Real.pi / 16 - 6 * Real.pi / 16 < t ∧ t < 14 * Real.pi / 16 + 6 * Real.pi / 16
    constructor <;> linarith [ht.2]

private lemma base_cover : (⋃ i, basePatch i) = univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hl : Circle.exp (t / 2) ∈ ⋃ i, liftPatch i := by rw [lift_cover]; trivial
  obtain ⟨i, hz⟩ := mem_iUnion.mp hl
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have he := matchPatch_coe i ⟨Circle.exp (t / 2), hz⟩
  have hm := (matchPatch i ⟨Circle.exp (t / 2), hz⟩).property
  rw [he, ← Circle.exp_natCast_mul] at hm
  have ht' : ((2 : ℕ) : ℝ) * (t / 2) = t := by norm_num; ring
  rwa [ht'] at hm

private def nestedInter (U D : Set Circle) : ({z : U // (z : Circle) ∈ D}) ≃ₜ (U ∩ D : Set Circle) where
  toFun z := ⟨z, z.1.2, z.2⟩
  invFun z := ⟨⟨z, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma height_one_exp (t : ℝ) : height 1 (Circle.exp t) = Real.cos t := by
  simp [height, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos]

private lemma connected_low_height : IsPreconnected {z : Circle | height 1 z ≤ 0} := by
  have heq : Circle.exp '' Icc (Real.pi / 2) (Real.pi + Real.pi / 2) =
      {z : Circle | height 1 z ≤ 0} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (height_one_exp t).trans_le (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 ht.2)
    · intro hz
      obtain ⟨t, ht, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
      change height 1 (Circle.exp t) ≤ 0 at hz
      rw [height_one_exp] at hz
      have hh : t ≤ -(Real.pi / 2) ∨ Real.pi / 2 ≤ t := by
        by_contra! hh
        exact (not_lt_of_ge hz) (Real.cos_pos_of_mem_Ioo ⟨hh.1, hh.2⟩)
      rcases hh with h | h
      · refine ⟨t + 2 * Real.pi, ⟨?_, ?_⟩, Circle.periodic_exp t⟩ <;> linarith [ht.1, Real.pi_pos]
      · refine ⟨t, ⟨h, ?_⟩, rfl⟩
        linarith [ht.2, Real.pi_pos]
  rw [← heq]
  exact isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn

private lemma preconnected_sign {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (h : X → ℝ) (hc : Continuous h) (hn : ∀ x, h x ≠ 0) (x y : X) :
    0 < h x ↔ 0 < h y := by
  have ho := isPreconnected_iff_ordConnected.mp (isPreconnected_range hc)
  have hno (a b : X) (ha : h a ≤ 0) (hb : 0 < h b) : False := by
    obtain ⟨z, hz⟩ := ho.out (mem_range_self a) (mem_range_self b) (show 0 ∈ Icc (h a) (h b) from ⟨ha, hb.le⟩)
    exact hn z hz
  constructor
  · intro hx
    by_contra! hy
    exact hno y x hy hx
  · intro hy
    by_contra! hx
    exact hno x y hx hy

private lemma not_equivalent : ¬ Nonempty (ContinuousMap.HomotopyEquiv
    {z : Circle | height 1 z ≤ 0} {z : Circle | height 2 z ≤ 0}) := by
  let X := {z : Circle | height 1 z ≤ 0}
  let Y := {z : Circle | height 2 z ≤ 0}
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp connected_low_height
  let sign : Y → ℝ := fun z => (z.val : ℂ).im
  have hc : Continuous sign := Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hn (z : Y) : sign z ≠ 0 := by
    intro hz
    have he : (z.val : ℂ).im = 0 := hz
    have hnorm := Circle.normSq_coe z.val
    rw [Complex.normSq_apply, he, mul_zero, add_zero] at hnorm
    have hz' : height 2 z.val ≤ 0 := z.2
    simp [height, pow_two, Complex.mul_re, he] at hz'
    linarith
  let u : Circle := Circle.exp (Real.pi / 2)
  let v : Circle := -u
  have hu : (u : ℂ) = Complex.I := by
    change ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hv : (v : ℂ) = -Complex.I := by simp [v, hu]
  let yp : Y := ⟨u, by change height 2 u ≤ 0; norm_num [height, Circle.coe_pow, hu, Complex.I_sq]⟩
  let yn : Y := ⟨v, by change height 2 v ≤ 0; norm_num [height, Circle.coe_pow, hv, Complex.I_sq]⟩
  have hp : 0 < sign yp := by simp [sign, yp, hu]
  have hneg : ¬ 0 < sign yn := by simp [sign, yn, hv]
  rintro ⟨e⟩
  obtain ⟨H⟩ := e.right_inv
  have hs (y : Y) : 0 < sign (e (e.invFun y)) ↔ 0 < sign y := by
    have hcon : Continuous (fun t : unitInterval => sign (H (t, y))) :=
      hc.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    simpa only [H.apply_zero, H.apply_one, ContinuousMap.comp_apply, ContinuousMap.id_apply] using
      (preconnected_sign (fun t : unitInterval => sign (H (t, y))) hcon (fun _ => hn _) 0 1)
  have hm := preconnected_sign (sign ∘ e) (hc.comp e.continuous) (fun _ => hn _)
    (e.invFun yp) (e.invFun yn)
  exact hneg ((hs yn).mp (hm.mp ((hs yp).mpr hp)))

theorem OMA.solution : type_of% @OMA.S_mo_441305.main := by
  refine ⟨height 1, height 2, liftPatch, basePatch, height_morse 1 (by decide),
    height_morse 2 (by decide), ?_, lift_cover, base_cover, ?_, ?_, not_equivalent⟩
  · intro i
    exact ⟨isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo,
      isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo⟩
  · intro i
    refine ⟨matchPatch i, fun z => ?_⟩
    simp [height, matchPatch_coe]
  · intro i c
    have htest (z : liftPatch i) :
        (z : Circle) ∈ {x | height 2 x ≤ c} ↔
        (matchPatch i z : Circle) ∈ {x | height 1 x ≤ c} := by
      simp [height, matchPatch_coe]
    exact ⟨(nestedInter _ _).symm.trans (((matchPatch i).subtype htest).trans (nestedInter _ _))⟩
