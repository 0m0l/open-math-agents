import OMAStatements.S_mo_397661

open Set OMA.S_mo_397661 Topology Filter
open scoped ContDiff

abbrev W46_q : Model → KleinBundle := Quotient.mk kleinSetoid

theorem W46_eq_iff (a b : Model) : W46_q a = W46_q b ↔ ∃ m n : ℤ, b = move m n a :=
  Quotient.eq

theorem W46_move_cont (m n : ℤ) : Continuous (move m n) := by
  show Continuous (fun x : Model => (sign n * x.1 + (m : ℂ), x.2 + (n : ℂ)))
  fun_prop

theorem W46_move_cd (m n : ℤ) : ContDiff ℂ ∞ (move m n) := by
  show ContDiff ℂ ∞ (fun x : Model => (sign n * x.1 + (m : ℂ), x.2 + (n : ℂ)))
  fun_prop

theorem W46_open : IsOpenMap W46_q := by
  intro U hU
  have h : W46_q ⁻¹' (W46_q '' U) = ⋃ m : ℤ, ⋃ n : ℤ, move m n ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨m, n, h⟩ := (W46_eq_iff x u).1 hux.symm
      exact ⟨m, n, h ▸ hu⟩
    · rintro ⟨m, n, h⟩
      exact ⟨_, h, ((W46_eq_iff x _).2 ⟨m, n, rfl⟩).symm⟩
  have h2 : IsOpen (W46_q ⁻¹' (W46_q '' U)) := by
    rw [h]
    exact isOpen_iUnion fun m => isOpen_iUnion fun n => hU.preimage (W46_move_cont m n)
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h2

def W46_B (a : Model) : Set Model := {x | |x.1.re - a.1.re| < 1/2 ∧ |x.2.re - a.2.re| < 1/2}

theorem W46_B_open (a : Model) : IsOpen (W46_B a) := by
  show IsOpen ({x : Model | |x.1.re - a.1.re| < 1/2} ∩ {x : Model | |x.2.re - a.2.re| < 1/2})
  exact (isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_fst).sub
      continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_snd).sub
      continuous_const)) continuous_const)

theorem W46_mem_B (a : Model) : a ∈ W46_B a := by
  norm_num [W46_B]

theorem W46_inj (a : Model) : InjOn W46_q (W46_B a) := by
  intro x hx y hy hxy
  obtain ⟨m, n, rfl⟩ := (W46_eq_iff x y).1 hxy
  simp only [W46_B, mem_ofPred_eq, move, Complex.add_re, Complex.intCast_re] at hx hy
  have hn : n = 0 := by
    have h1 := abs_lt.1 hx.2
    have h2 := abs_lt.1 hy.2
    have h3 : (n : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < n := by linarith
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  subst hn
  simp only [sign, zpow_zero, one_mul] at hy
  have hm : m = 0 := by
    have h1 := abs_lt.1 hx.1
    have h2 := abs_lt.1 hy.1
    have h3 : (m : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < m := by linarith
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  subst hm
  simp [move, sign]

noncomputable def W46_ph (a : Model) : OpenPartialHomeomorph Model KleinBundle :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Set.InjOn.toPartialEquiv W46_q (W46_B a) (W46_inj a))
    (by exact continuous_quotient_mk'.continuousOn)
    (W46_open.domRestrict (W46_B_open a)) (W46_B_open a)

noncomputable def W46_chart (p : KleinBundle) : OpenPartialHomeomorph KleinBundle Model :=
  (W46_ph p.out).symm

theorem W46_inv_move (b x : Model) (m n : ℤ) (h : move m n x ∈ W46_B b) :
    Function.invFunOn W46_q (W46_B b) (W46_q x) = move m n x := by
  have e : W46_q x = W46_q (move m n x) := (W46_eq_iff _ _).2 ⟨m, n, rfl⟩
  rw [e]
  exact (W46_inj b).leftInvOn_invFunOn h

theorem W46_local (i j : KleinBundle) (x : Model)
    (hx : x ∈ overlap (W46_chart i) (W46_chart j)) :
    ∃ m n : ℤ, move m n x ∈ W46_B j.out := by
  have h2 : W46_q x ∈ W46_q '' W46_B j.out := hx.2
  obtain ⟨y, hy, hyx⟩ := h2
  obtain ⟨m, n, rfl⟩ := (W46_eq_iff x y).1 hyx.symm
  exact ⟨m, n, hy⟩

theorem W46_ev (i j : KleinBundle) (x : Model) (m n : ℤ) (h : move m n x ∈ W46_B j.out) :
    (W46_chart j ∘ (W46_chart i).symm) =ᶠ[𝓝 x] move m n := by
  have hU : move m n ⁻¹' W46_B j.out ∈ 𝓝 x :=
    ((W46_B_open _).preimage (W46_move_cont m n)).mem_nhds h
  filter_upwards [hU] with x' hx'
  exact W46_inv_move _ _ m n hx'

theorem W46_move_fd (m n : ℤ) (x : Model) :
    HasFDerivAt (move m n)
      (((sign n) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) x := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul (sign n)).add_const (m : ℂ)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).add_const (n : ℂ)
  exact h1.prodMk h2

noncomputable def W46_ω : TwoForm :=
  LinearMap.mk₂ ℝ (fun u v : Model => Complex.reCLM u.1 * Complex.imCLM v.1 -
      Complex.imCLM u.1 * Complex.reCLM v.1 +
      (Complex.reCLM u.2 * Complex.imCLM v.2 - Complex.imCLM u.2 * Complex.reCLM v.2))
    (by intro a b c; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intro r a b; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)
    (by intro a b c; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intro r a b; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

theorem W46_ω_apply (u v : Model) : W46_ω u v = Complex.reCLM u.1 * Complex.imCLM v.1 -
      Complex.imCLM u.1 * Complex.reCLM v.1 +
      (Complex.reCLM u.2 * Complex.imCLM v.2 - Complex.imCLM u.2 * Complex.reCLM v.2) := rfl

noncomputable def W46_atlas : KahlerAtlas KleinBundle where
  charts := W46_chart
  mem_chart := fun i => by
    show i ∈ W46_q '' W46_B i.out
    exact ⟨i.out, W46_mem_B _, Quotient.out_eq i⟩
  holomorphic := by
    intro i j
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨m, n, h⟩ := W46_local i j x hx
    refine ⟨move m n ⁻¹' W46_B j.out, (W46_B_open _).preimage (W46_move_cont m n), h, ?_⟩
    refine ((W46_move_cd m n).contDiffOn).congr ?_
    intro x' hx'
    exact W46_inv_move _ _ m n hx'.2
  form := fun _ _ => W46_ω
  smooth := by
    intro i
    apply ContDiff.contDiffOn
    simp only [W46_ω_apply]
    fun_prop
  alternating := by
    intro i x _ u
    simp only [W46_ω_apply]
    ring
  hermitian := by
    intro i x _ u v
    simp only [W46_ω_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  positive := by
    intro i x _ u hu
    simp only [W46_ω_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have h : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu (Prod.ext hc.1 hc.2)
    rcases h with h | h
    · have := Complex.normSq_pos.2 h
      rw [Complex.normSq_apply] at this
      nlinarith [mul_self_nonneg u.2.re, mul_self_nonneg u.2.im]
    · have := Complex.normSq_pos.2 h
      rw [Complex.normSq_apply] at this
      nlinarith [mul_self_nonneg u.1.re, mul_self_nonneg u.1.im]
  closed := by
    intro i x _ u v w
    simp
  compatible := by
    intro i j x hx u v
    obtain ⟨m, n, h⟩ := W46_local i j x hx
    have hfd : fderiv ℝ (W46_chart j ∘ (W46_chart i).symm) x =
        ((sign n) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
      (W46_ev i j x m n h).fderiv_eq.trans (W46_move_fd m n x).fderiv
    dsimp only
    rw [hfd]
    simp only [W46_ω_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rcases Int.even_or_odd n with hn | hn
    · have hs : sign n = 1 := by simp [sign, hn.neg_one_zpow]
      rw [hs]
      simp only [one_mul]
    · have hs : sign n = -1 := by simp [sign, hn.neg_one_zpow]
      rw [hs]
      simp only [neg_one_mul, map_neg]
      ring

theorem W46_sc : SecondCountableTopology KleinBundle :=
  isQuotientMap_quotient_mk'.secondCountableTopology W46_open

noncomputable def W46_Ψ (x : Model) : ℂ × ℂ × ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * x.2),
   Complex.exp (2 * Real.pi * Complex.I * x.1) + Complex.exp (-(2 * Real.pi * Complex.I * x.1)),
   (Complex.exp (2 * Real.pi * Complex.I * x.1) - Complex.exp (-(2 * Real.pi * Complex.I * x.1))) *
     Complex.exp (Real.pi * Complex.I * x.2))

theorem W46_e2 (z : ℂ) (m : ℤ) : Complex.exp (2 * Real.pi * Complex.I * (z + m)) =
    Complex.exp (2 * Real.pi * Complex.I * z) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (z + m) =
      2 * Real.pi * Complex.I * z + m * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem W46_e2n (z : ℂ) (m : ℤ) : Complex.exp (-(2 * Real.pi * Complex.I * (z + m))) =
    Complex.exp (-(2 * Real.pi * Complex.I * z)) := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (z + m)) =
      -(2 * Real.pi * Complex.I * z) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem W46_e1 (z : ℂ) (n : ℤ) : Complex.exp (Real.pi * Complex.I * (z + n)) =
    Complex.exp (Real.pi * Complex.I * z) * sign n := by
  rw [show (Real.pi : ℂ) * Complex.I * (z + n) = Real.pi * Complex.I * z + n * (Real.pi * Complex.I)
      by ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rfl

theorem W46_Ψ_move (m n : ℤ) (x : Model) : W46_Ψ (move m n x) = W46_Ψ x := by
  simp only [W46_Ψ, move]
  rw [W46_e2 x.2 n, W46_e1 x.2 n]
  rcases Int.even_or_odd n with hn | hn
  · have hs : sign n = 1 := by simp [sign, hn.neg_one_zpow]
    rw [hs, one_mul, W46_e2, W46_e2n, mul_one]
  · have hs : sign n = -1 := by simp [sign, hn.neg_one_zpow]
    rw [hs]
    have e3 : Complex.exp (2 * Real.pi * Complex.I * (-1 * x.1 + m)) =
        Complex.exp (-(2 * Real.pi * Complex.I * x.1)) := by
      rw [W46_e2]; ring_nf
    have e4 : Complex.exp (-(2 * Real.pi * Complex.I * (-1 * x.1 + m))) =
        Complex.exp (2 * Real.pi * Complex.I * x.1) := by
      rw [W46_e2n]; ring_nf
    rw [e3, e4]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      ring
    · simp only
      ring

theorem W46_Ψ_inj (x y : Model) (h : W46_Ψ x = W46_Ψ y) : ∃ m n : ℤ, y = move m n x := by
  simp only [W46_Ψ, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
  have hw : y.2 = x.2 + k := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hk]; ring
  rw [hw, W46_e1] at h3
  have hE : Complex.exp (Real.pi * Complex.I * x.2) ≠ 0 := Complex.exp_ne_zero _
  have h3' : Complex.exp (2 * Real.pi * Complex.I * x.1) -
      Complex.exp (-(2 * Real.pi * Complex.I * x.1)) =
      (Complex.exp (2 * Real.pi * Complex.I * y.1) -
      Complex.exp (-(2 * Real.pi * Complex.I * y.1))) * sign k := by
    apply mul_right_cancel₀ hE
    rw [h3]; ring
  rcases Int.even_or_odd k with hn | hn
  · have hs : sign k = 1 := by simp [sign, hn.neg_one_zpow]
    rw [hs] at h3'
    have ha : Complex.exp (2 * Real.pi * Complex.I * y.1) =
        Complex.exp (2 * Real.pi * Complex.I * x.1) := by
      linear_combination (-1/2 : ℂ) * h2 + (-1/2 : ℂ) * h3'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ha
    refine ⟨m, k, Prod.ext ?_ ?_⟩
    · simp only [move, hs]
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hm]; ring
    · simp only [move]
      exact hw
  · have hs : sign k = -1 := by simp [sign, hn.neg_one_zpow]
    rw [hs] at h3'
    have ha : Complex.exp (2 * Real.pi * Complex.I * y.1) =
        Complex.exp (-(2 * Real.pi * Complex.I * x.1)) := by
      linear_combination (-1/2 : ℂ) * h2 + (1/2 : ℂ) * h3'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ha
    refine ⟨m, k, Prod.ext ?_ ?_⟩
    · simp only [move, hs]
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hm]; ring
    · simp only [move]
      exact hw

noncomputable def W46_Ψq : KleinBundle → ℂ × ℂ × ℂ :=
  Quotient.lift W46_Ψ (fun a b hab => by
    obtain ⟨m, n, rfl⟩ := hab
    exact (W46_Ψ_move m n a).symm)

theorem W46_t2 : T2Space KleinBundle := by
  apply T2Space.of_injective_continuous (f := W46_Ψq)
  · intro p q hpq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    obtain ⟨m, n, h⟩ := W46_Ψ_inj a b hpq
    exact (W46_eq_iff a b).2 ⟨m, n, h⟩
  · exact Continuous.quotient_lift (by unfold W46_Ψ; fun_prop) _

theorem OMA.solution : type_of% @OMA.S_mo_397661.main :=
  Or.inr ⟨W46_t2, W46_sc, inferInstance, ⟨W46_atlas⟩⟩
