import OMAStatements.S_mo_441305

open OMA.S_mo_441305
open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace OMA.P_mo_441305

noncomputable def h (n : ℕ) (z : Circle) : ℝ := 1 + ((z ^ n : Circle) : ℂ).re

lemma h_exp (n : ℕ) (t : ℝ) : h n (Circle.exp t) = 1 + Real.cos (n * t) := by
  rw [h, ← Circle.exp_natCast_mul, Circle.coe_exp, exp_ofReal_mul_I_re]

lemma morse (n : ℕ) (hn : n ≠ 0) : CircleMorse (h n) := by
  letI := finrank_real_complex_fact'
  let hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  refine ⟨contMDiff_const.add (Complex.reCLM.contDiff.contMDiff.comp
    (hc.comp (contMDiff_pow n))), ?_⟩
  intro z
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  let chart : Circle → ℝ := fun w => Complex.arg (↑(w / Circle.exp a) : ℂ)
  let param : ℝ → Circle := fun t => Circle.exp (a + t)
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun w : Circle => (↑(w / Circle.exp a) : ℂ)) :=
    hc.comp (contMDiff_id.div_const _)
  have hi : ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun w : Circle => (↑(w / Circle.exp a) : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hd
  have hi0 : (↑(Circle.exp a / Circle.exp a) : ℂ).im = 0 := by simp
  have hpos : ∀ᶠ w : Circle in 𝓝 (Circle.exp a),
      0 < (↑(w / Circle.exp a) : ℂ).re := by
    apply (Complex.reCLM.continuous.comp hd.continuous).continuousAt.eventually
    simp
    change Ioi (0:ℝ) ∈ 𝓝 (1:ℝ)
    exact Ioi_mem_nhds zero_lt_one
  refine ⟨chart, param, by simp [param], ?_, ?_, ?_, ?_, ?_⟩
  · have hsmooth : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ Real.arcsin
        ((↑(Circle.exp a / Circle.exp a) : ℂ).im) :=
      (Real.contDiffAt_arcsin (by rw [hi0]; norm_num) (by rw [hi0]; norm_num)).contMDiffAt
    apply (hsmooth.comp (Circle.exp a) hi.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hpos] with w hw
    change Complex.arg (↑(w / Circle.exp a) : ℂ) =
      Real.arcsin (↑(w / Circle.exp a) : ℂ).im
    rw [Complex.arg_of_re_nonneg hw.le, Circle.norm_coe, div_one]
  · exact (contMDiff_circleExp.comp (contMDiff_const.add contMDiff_id)).contMDiffAt
  · filter_upwards [Ioo_mem_nhds (show -Real.pi < (0:ℝ) by linarith [Real.pi_pos])
        Real.pi_pos] with t ht
    change Complex.arg (↑((Circle.exp (a+t)) / Circle.exp a) : ℂ) = t
    rw [Circle.exp_add, mul_comm (Circle.exp a), mul_div_cancel_right]
    exact Circle.arg_exp ht.1 ht.2.le
  · filter_upwards with w
    change Circle.exp (a + Complex.arg (↑(w / Circle.exp a) : ℂ)) = w
    rw [Circle.exp_add, Circle.exp_arg]
    rw [mul_comm, div_mul_cancel]
  · have he : h n ∘ param = fun t => 1 + Real.cos ((n:ℝ) * (a+t)) := by
      funext t
      exact h_exp n _
    rw [he]
    have d (t : ℝ) : HasDerivAt (fun s : ℝ => (n:ℝ) * (a+s)) n t := by
      simpa using ((hasDerivAt_id t).const_add a).const_mul (n:ℝ)
    have d1 : deriv (fun t => 1 + Real.cos ((n:ℝ) * (a+t))) =
        fun t => -(n:ℝ) * Real.sin ((n:ℝ) * (a+t)) := by
      funext t
      convert ((d t).cos.const_add 1).deriv using 1 <;> ring
    rw [d1]
    have d2 := ((d 0).sin.const_mul (-(n:ℝ))).deriv
    rw [d2]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    by_contra! heq
    have hs : Real.sin ((n:ℝ) * (a+0)) = 0 := by
      rcases mul_eq_zero.mp heq.1 with h0|h0
      · exact False.elim (hn' (neg_eq_zero.mp h0))
      · exact h0
    have asq := Real.sin_sq_add_cos_sq ((n:ℝ) * (a+0))
    rw [hs] at asq
    rcases mul_eq_zero.mp heq.2 with h0|h0
    · exact hn' (neg_eq_zero.mp h0)
    · rcases mul_eq_zero.mp h0 with h0|h0
      · rw [h0] at asq; norm_num at asq
      · exact hn' h0

noncomputable def patch (i : Fin 4) : Set ℝ :=
  Ioo ((i.val:ℝ) * (Real.pi/2) - 5*Real.pi/4)
      ((i.val:ℝ) * (Real.pi/2) - Real.pi/4)

noncomputable def ex2 (t : ℝ) : Circle := Circle.exp (2*t)

lemma ex2_eq (t : ℝ) : ex2 t = Circle.exp t ^ 2 := by
  simp [ex2, ← Circle.exp_add, two_mul, pow_two]

lemma ex2_open : IsOpenMap ex2 :=
  isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2:ℝ) (by norm_num)).isOpenMap

noncomputable def patchHomeo (f : ℝ → Circle) (s : Set ℝ)
    (ho : IsOpen s) (hc : Continuous f) (hm : IsOpenMap f) (hi : InjOn f s) :
    s ≃ₜ f '' s :=
  (hi.bijOn_image.equiv f).toHomeomorphOfContinuousOpen
    (Continuous.restrict hi.bijOn_image.mapsTo hc) (hm.mapsToRestrict ho hi.bijOn_image.mapsTo)

lemma cover : (⋃ i : Fin 4, Circle.exp '' patch i) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨t, ht, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
  have hp := Real.pi_pos
  change -Real.pi < t ∧ t ≤ Real.pi at ht
  by_cases h₀ : t < -Real.pi/2
  · exact mem_iUnion.mpr ⟨0, t, by simp [patch]; constructor <;> linarith, rfl⟩
  by_cases h₁ : t < 0
  · exact mem_iUnion.mpr ⟨1, t, by simp [patch]; constructor <;> linarith, rfl⟩
  by_cases h₂ : t < Real.pi/2
  · exact mem_iUnion.mpr ⟨2, t, by simp [patch]; constructor <;> linarith, rfl⟩
  exact mem_iUnion.mpr ⟨3, t, by simp [patch]; constructor <;> linarith, rfl⟩

lemma localH (i : Fin 4) :
    ∃ e : (Circle.exp '' patch i) ≃ₜ (ex2 '' patch i), ∀ z : (Circle.exp '' patch i : Set Circle), h 2 z = h 1 (e z) := by
  have ho : IsOpen (patch i) := isOpen_Ioo
  have h1 : InjOn Circle.exp (patch i) := by
    apply (Circle.exp_injOn_Ico (a := _) (b := _) ?_).mono Ioo_subset_Ico_self
    unfold patch at *
    linarith [Real.pi_pos]
  have h2 : InjOn ex2 (patch i) := by
    intro x hx y hy he
    have hinj := Circle.exp_injOn_Ico (a := 2*((i.val:ℝ)*(Real.pi/2)-5*Real.pi/4))
      (b := 2*((i.val:ℝ)*(Real.pi/2)-Real.pi/4)) (by ring_nf; exact le_rfl)
    change Circle.exp (2*x) = Circle.exp (2*y) at he
    have hh := hinj (show 2*x ∈ _ by rcases hx with ⟨hl,hr⟩; constructor <;> linarith)
      (show 2*y ∈ _ by rcases hy with ⟨hl,hr⟩; constructor <;> linarith) he
    linarith
  let e₁ := patchHomeo Circle.exp (patch i) ho Circle.exp.continuous
    isLocalHomeomorph_circleExp.isOpenMap h1
  let e₂ := patchHomeo ex2 (patch i) ho (by unfold ex2; fun_prop) ex2_open h2
  refine ⟨e₁.symm.trans e₂, ?_⟩
  intro z
  obtain ⟨w, rfl⟩ := e₁.surjective z
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  change h 2 (Circle.exp w.val) = h 1 (ex2 w.val)
  rw [ex2_eq]
  simp [h]

lemma noEquiv : ¬ Nonempty (ContinuousMap.HomotopyEquiv
    {z | h 1 z ≤ 0} {z | h 2 z ≤ 0}) := by
  have normid (z : Circle) : (z:ℂ).re^2 + (z:ℂ).im^2 = 1 := by
    have hh := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hh
    nlinarith
  have hsub : Subsingleton {z | h 1 z ≤ 0} := by
    constructor
    intro x y
    have hx := x.property
    have hy := y.property
    simp [h] at hx hy
    have ex : (x.val:ℂ).re = -1 := by nlinarith [normid x.val, sq_nonneg (x.val:ℂ).im, sq_nonneg ((x.val:ℂ).re+1)]
    have ey : (y.val:ℂ).re = -1 := by nlinarith [normid y.val, sq_nonneg (y.val:ℂ).im, sq_nonneg ((y.val:ℂ).re+1)]
    apply Subtype.ext
    apply Circle.ext
    apply Complex.ext
    · exact ex.trans ey.symm
    · have hx' := normid x.val
      have hy' := normid y.val
      rw [ex] at hx'
      rw [ey] at hy'
      have hx0 : (x.val:ℂ).im ^ 2 = 0 := by linarith
      have hy0 : (y.val:ℂ).im ^ 2 = 0 := by linarith
      have hx1 : (x.val:ℂ).im = 0 := by exact (sq_eq_zero_iff.mp hx0)
      have hy1 : (y.val:ℂ).im = 0 := by exact (sq_eq_zero_iff.mp hy0)
      rw [hx1, hy1]
  have him (z : {z | h 2 z ≤ 0}) : (z.val:ℂ).re = 0 ∧ (z.val:ℂ).im^2 = 1 := by
    have hz := z.property
    simp [h, pow_two, Complex.mul_re] at hz
    have hn := normid z.val
    constructor <;> nlinarith
  let Y := {z | h 2 z ≤ 0}
  let p : Y := ⟨Circle.exp (Real.pi/2), by
    change h 2 (Circle.exp (Real.pi/2)) ≤ 0
    rw [h_exp]
    norm_num [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]⟩
  let q : Y := ⟨Circle.exp (-Real.pi/2), by
    change h 2 (Circle.exp (-Real.pi/2)) ≤ 0
    rw [h_exp]
    norm_num [show 2 * (-Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]⟩
  have hp : (p.val:ℂ).im = 1 := by simp [p, Circle.coe_exp, exp_ofReal_mul_I_im]
  have hq : (q.val:ℂ).im = -1 := by simp [q, Circle.coe_exp, exp_ofReal_mul_I_im]
  have hf : Finite Y := by
    apply Finite.of_injective (fun z : Y => (⟨(z.val:ℂ).im, by
      have hh := (him z).2
      have : ((z.val:ℂ).im - 1) * ((z.val:ℂ).im + 1) = 0 := by nlinarith
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases mul_eq_zero.mp this with h|h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)⟩ : ({1,-1} : Set ℝ)))
    intro x y hh
    apply Subtype.ext
    apply Circle.ext
    apply Complex.ext
    · rw [(him x).1, (him y).1]
    · exact congrArg Subtype.val hh
  letI : DiscreteTopology Y := Finite.instDiscreteTopology
  rintro ⟨e⟩
  obtain ⟨H⟩ := e.right_inv
  have step (x : Y) : e.toFun (e.invFun x) = x := by
    have hc : Continuous (fun t : unitInterval => H (t,x)) := H.continuous.comp (by fun_prop)
    have he := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) hc
      (x := 0) (y := 1)
    simpa using he
  have he := (step p).symm.trans ((congrArg e.toFun (hsub.elim (e.invFun p) (e.invFun q))).trans (step q))
  have hh := congrArg (fun z : Y => (z.val:ℂ).im) he
  rw [hp, hq] at hh
  norm_num at hh

end OMA.P_mo_441305

open OMA.P_mo_441305

theorem OMA.solution : type_of% @OMA.S_mo_441305.main := by
  classical
  let U : Fin 4 → Set Circle := fun i => Circle.exp '' patch i
  let V : Fin 4 → Set Circle := fun i => ex2 '' patch i
  have hv : (⋃ i, V i) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hh : Circle.exp (t/2) ∈ ⋃ i, U i := by rw [show (⋃ i, U i) = univ from cover]; trivial
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.mp hh
    refine mem_iUnion.mpr ⟨i, s, hs, ?_⟩
    rw [ex2_eq, he, ← ex2_eq, ex2]
    congr 1
    ring
  choose e he using localH
  refine ⟨h 1, h 2, U, V, morse 1 (by decide), morse 2 (by decide),
    fun i => ⟨isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo, ex2_open _ isOpen_Ioo⟩,
    cover, hv, fun i => ⟨e i, he i⟩, ?_, noEquiv⟩
  intro i c
  refine ⟨{
    toFun := fun z => ⟨e i ⟨z.val, z.property.1⟩, (e i ⟨z.val, z.property.1⟩).property,
      by change h 1 (e i ⟨z.val, z.property.1⟩) ≤ c
         rw [← he i]
         exact z.property.2⟩
    invFun := fun z => ⟨(e i).symm ⟨z.val,z.property.1⟩, ((e i).symm ⟨z.val,z.property.1⟩).property,
      by change h 2 ((e i).symm ⟨z.val,z.property.1⟩) ≤ c
         rw [he i]
         simpa using z.property.2⟩
    left_inv := by intro x; ext; simp
    right_inv := by intro x; ext; simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩
