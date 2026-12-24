import OMAStatements.S_mo_397661

open Set OMA.S_mo_397661 Topology Filter
open scoped ContDiff

/-- The sign (-1)^n as a complex number. -/
noncomputable def K97_sign (n : ℤ) : ℂ := (-1 : ℂ) ^ n

theorem K97_sign_eq (n : ℤ) : K97_sign n = (parity n : ℂ) := by
  rcases Int.even_or_odd n with hn | hn
  · simp [K97_sign, parity, hn, hn.neg_one_zpow]
  · simp [K97_sign, parity, Int.not_even_iff_odd.2 hn, hn.neg_one_zpow]

/-- The deck group acting on complex coordinates z = x + i s, w = y + i t. -/
noncomputable def K97_move (m n : ℤ) (x : C2) : C2 := (K97_sign n * x.1 + m, x.2 + n)

/-- Complex coordinates to base and fiber coordinates. -/
def K97_toReal (x : C2) : BaseFiber := ((x.1.re, x.2.re), (x.1.im, x.2.im))

/-- Base and fiber coordinates to complex coordinates. -/
noncomputable def K97_ofReal (p : BaseFiber) : C2 := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)

theorem K97_to_of (p : BaseFiber) : K97_toReal (K97_ofReal p) = p := rfl

theorem K97_of_to (x : C2) : K97_ofReal (K97_toReal x) = x := rfl

theorem K97_toReal_move (m n : ℤ) (x : C2) :
    K97_toReal (K97_move m n x) = deck m n (K97_toReal x) := by
  simp [K97_toReal, K97_move, deck, K97_sign_eq]

/-- The relation on complex coordinates induced by the deck group. -/
def K97_rel : Setoid C2 := Setoid.comap K97_toReal kleinRel

/-- The complex model of the twisted bundle over the Klein bottle. -/
abbrev K97_Q := Quotient K97_rel

abbrev K97_q : C2 → K97_Q := Quotient.mk K97_rel

theorem K97_eq_iff (a b : C2) : K97_q a = K97_q b ↔ ∃ m n : ℤ, b = K97_move m n a := by
  rw [Quotient.eq]
  show (∃ m n : ℤ, K97_toReal b = deck m n (K97_toReal a)) ↔ _
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    rw [← K97_toReal_move] at h
    rw [← K97_of_to b, h, K97_of_to]
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, K97_toReal_move m n a⟩

theorem K97_move_cont (m n : ℤ) : Continuous (K97_move m n) := by
  show Continuous (fun x : C2 => (K97_sign n * x.1 + (m : ℂ), x.2 + (n : ℂ)))
  fun_prop

theorem K97_move_cd (m n : ℤ) : ContDiff ℂ ∞ (K97_move m n) := by
  show ContDiff ℂ ∞ (fun x : C2 => (K97_sign n * x.1 + (m : ℂ), x.2 + (n : ℂ)))
  fun_prop

theorem K97_open : IsOpenMap K97_q := by
  intro U hU
  have h : K97_q ⁻¹' (K97_q '' U) = ⋃ m : ℤ, ⋃ n : ℤ, K97_move m n ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨m, n, h⟩ := (K97_eq_iff x u).1 hux.symm
      exact ⟨m, n, h ▸ hu⟩
    · rintro ⟨m, n, h⟩
      exact ⟨_, h, ((K97_eq_iff x _).2 ⟨m, n, rfl⟩).symm⟩
  have h2 : IsOpen (K97_q ⁻¹' (K97_q '' U)) := by
    rw [h]
    exact isOpen_iUnion fun m => isOpen_iUnion fun n => hU.preimage (K97_move_cont m n)
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h2

def K97_B (a : C2) : Set C2 := {x | |x.1.re - a.1.re| < 1/2 ∧ |x.2.re - a.2.re| < 1/2}

theorem K97_B_open (a : C2) : IsOpen (K97_B a) := by
  show IsOpen ({x : C2 | |x.1.re - a.1.re| < 1/2} ∩ {x : C2 | |x.2.re - a.2.re| < 1/2})
  exact (isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_fst).sub
      continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_snd).sub
      continuous_const)) continuous_const)

theorem K97_mem_B (a : C2) : a ∈ K97_B a := by
  norm_num [K97_B]

theorem K97_inj (a : C2) : InjOn K97_q (K97_B a) := by
  intro x hx y hy hxy
  obtain ⟨m, n, rfl⟩ := (K97_eq_iff x y).1 hxy
  simp only [K97_B, mem_ofPred_eq, K97_move, Complex.add_re, Complex.intCast_re] at hx hy
  have hn : n = 0 := by
    have h1 := abs_lt.1 hx.2
    have h2 := abs_lt.1 hy.2
    have h3 : (n : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < n := by linarith
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  subst hn
  simp only [K97_sign, zpow_zero, one_mul] at hy
  have hm : m = 0 := by
    have h1 := abs_lt.1 hx.1
    have h2 := abs_lt.1 hy.1
    have h3 : (m : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < m := by linarith
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  subst hm
  simp [K97_move, K97_sign]

noncomputable def K97_ph (a : C2) : OpenPartialHomeomorph C2 K97_Q :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Set.InjOn.toPartialEquiv K97_q (K97_B a) (K97_inj a))
    (by exact continuous_quotient_mk'.continuousOn)
    (K97_open.domRestrict (K97_B_open a)) (K97_B_open a)

noncomputable def K97_chart (p : K97_Q) : OpenPartialHomeomorph K97_Q C2 :=
  (K97_ph p.out).symm

theorem K97_inv_move (b x : C2) (m n : ℤ) (h : K97_move m n x ∈ K97_B b) :
    Function.invFunOn K97_q (K97_B b) (K97_q x) = K97_move m n x := by
  have e : K97_q x = K97_q (K97_move m n x) := (K97_eq_iff _ _).2 ⟨m, n, rfl⟩
  rw [e]
  exact (K97_inj b).leftInvOn_invFunOn h

theorem K97_local (i j : K97_Q) (x : C2)
    (hx : x ∈ transDom (K97_chart i) (K97_chart j)) :
    ∃ m n : ℤ, K97_move m n x ∈ K97_B j.out := by
  have h2 : K97_q x ∈ K97_q '' K97_B j.out := hx.2
  obtain ⟨y, hy, hyx⟩ := h2
  obtain ⟨m, n, rfl⟩ := (K97_eq_iff x y).1 hyx.symm
  exact ⟨m, n, hy⟩

theorem K97_ev (i j : K97_Q) (x : C2) (m n : ℤ) (h : K97_move m n x ∈ K97_B j.out) :
    (K97_chart j ∘ (K97_chart i).symm) =ᶠ[𝓝 x] K97_move m n := by
  have hU : K97_move m n ⁻¹' K97_B j.out ∈ 𝓝 x :=
    ((K97_B_open _).preimage (K97_move_cont m n)).mem_nhds h
  filter_upwards [hU] with x' hx'
  exact K97_inv_move _ _ m n hx'

theorem K97_move_fd (m n : ℤ) (x : C2) :
    HasFDerivAt (K97_move m n)
      (((K97_sign n) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) x := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul (K97_sign n)).add_const (m : ℂ)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).add_const (n : ℂ)
  exact h1.prodMk h2

noncomputable def K97_ω : RealBiform :=
  LinearMap.mk₂ ℝ (fun u v : C2 => Complex.reCLM u.1 * Complex.imCLM v.1 -
      Complex.imCLM u.1 * Complex.reCLM v.1 +
      (Complex.reCLM u.2 * Complex.imCLM v.2 - Complex.imCLM u.2 * Complex.reCLM v.2))
    (by intro a b c; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intro r a b; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)
    (by intro a b c; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intro r a b; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

theorem K97_ω_apply (u v : C2) : K97_ω u v = Complex.reCLM u.1 * Complex.imCLM v.1 -
      Complex.imCLM u.1 * Complex.reCLM v.1 +
      (Complex.reCLM u.2 * Complex.imCLM v.2 - Complex.imCLM u.2 * Complex.reCLM v.2) := rfl

noncomputable def K97_atlas : KahlerData K97_Q where
  chartAt := K97_chart
  mem_chartAt := fun i => by
    show i ∈ K97_q '' K97_B i.out
    exact ⟨i.out, K97_mem_B _, Quotient.out_eq i⟩
  trans_holo := by
    intro i j
    refine ContDiffOn.differentiableOn (n := ∞) ?_ (by simp)
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨m, n, h⟩ := K97_local i j x hx
    refine ⟨K97_move m n ⁻¹' K97_B j.out, (K97_B_open _).preimage (K97_move_cont m n), h, ?_⟩
    refine ((K97_move_cd m n).contDiffOn).congr ?_
    intro x' hx'
    exact K97_inv_move _ _ m n hx'.2
  kform := fun _ _ => K97_ω
  kform_smooth := by
    intro i
    apply ContDiff.contDiffOn
    simp only [K97_ω_apply]
    fun_prop
  kform_skew := by
    intro i x _ u v
    simp only [K97_ω_apply]
    ring
  kform_J := by
    intro i x _ u v
    simp only [K97_ω_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  kform_pos := by
    intro i x _ u hu
    simp only [K97_ω_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.reCLM_apply,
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
  kform_closed := by
    intro i x _ u v w
    simp
  kform_pullback := by
    intro i j x hx u v
    obtain ⟨m, n, h⟩ := K97_local i j x hx
    have hfd : fderiv ℝ (K97_chart j ∘ (K97_chart i).symm) x =
        ((K97_sign n) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
      (K97_ev i j x m n h).fderiv_eq.trans (K97_move_fd m n x).fderiv
    rw [hfd]
    simp only [K97_ω_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rcases Int.even_or_odd n with hn | hn
    · have hs : K97_sign n = 1 := by simp [K97_sign, hn.neg_one_zpow]
      rw [hs]
      simp only [one_mul]
    · have hs : K97_sign n = -1 := by simp [K97_sign, hn.neg_one_zpow]
      rw [hs]
      simp only [neg_one_mul, map_neg]
      ring

theorem K97_sc : SecondCountableTopology K97_Q :=
  isQuotientMap_quotient_mk'.secondCountableTopology K97_open

noncomputable def K97_Ψ (x : C2) : ℂ × ℂ × ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * x.2),
   Complex.exp (2 * Real.pi * Complex.I * x.1) + Complex.exp (-(2 * Real.pi * Complex.I * x.1)),
   (Complex.exp (2 * Real.pi * Complex.I * x.1) - Complex.exp (-(2 * Real.pi * Complex.I * x.1))) *
     Complex.exp (Real.pi * Complex.I * x.2))

theorem K97_e2 (z : ℂ) (m : ℤ) : Complex.exp (2 * Real.pi * Complex.I * (z + m)) =
    Complex.exp (2 * Real.pi * Complex.I * z) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (z + m) =
      2 * Real.pi * Complex.I * z + m * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem K97_e2n (z : ℂ) (m : ℤ) : Complex.exp (-(2 * Real.pi * Complex.I * (z + m))) =
    Complex.exp (-(2 * Real.pi * Complex.I * z)) := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (z + m)) =
      -(2 * Real.pi * Complex.I * z) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem K97_e1 (z : ℂ) (n : ℤ) : Complex.exp (Real.pi * Complex.I * (z + n)) =
    Complex.exp (Real.pi * Complex.I * z) * K97_sign n := by
  rw [show (Real.pi : ℂ) * Complex.I * (z + n) = Real.pi * Complex.I * z + n * (Real.pi * Complex.I)
      by ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rfl

theorem K97_Ψ_move (m n : ℤ) (x : C2) : K97_Ψ (K97_move m n x) = K97_Ψ x := by
  simp only [K97_Ψ, K97_move]
  rw [K97_e2 x.2 n, K97_e1 x.2 n]
  rcases Int.even_or_odd n with hn | hn
  · have hs : K97_sign n = 1 := by simp [K97_sign, hn.neg_one_zpow]
    rw [hs, one_mul, K97_e2, K97_e2n, mul_one]
  · have hs : K97_sign n = -1 := by simp [K97_sign, hn.neg_one_zpow]
    rw [hs]
    have e3 : Complex.exp (2 * Real.pi * Complex.I * (-1 * x.1 + m)) =
        Complex.exp (-(2 * Real.pi * Complex.I * x.1)) := by
      rw [K97_e2]; ring_nf
    have e4 : Complex.exp (-(2 * Real.pi * Complex.I * (-1 * x.1 + m))) =
        Complex.exp (2 * Real.pi * Complex.I * x.1) := by
      rw [K97_e2n]; ring_nf
    rw [e3, e4]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      ring
    · simp only
      ring

theorem K97_Ψ_inj (x y : C2) (h : K97_Ψ x = K97_Ψ y) : ∃ m n : ℤ, y = K97_move m n x := by
  simp only [K97_Ψ, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
  have hw : y.2 = x.2 + k := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hk]; ring
  rw [hw, K97_e1] at h3
  have hE : Complex.exp (Real.pi * Complex.I * x.2) ≠ 0 := Complex.exp_ne_zero _
  have h3' : Complex.exp (2 * Real.pi * Complex.I * x.1) -
      Complex.exp (-(2 * Real.pi * Complex.I * x.1)) =
      (Complex.exp (2 * Real.pi * Complex.I * y.1) -
      Complex.exp (-(2 * Real.pi * Complex.I * y.1))) * K97_sign k := by
    apply mul_right_cancel₀ hE
    rw [h3]; ring
  rcases Int.even_or_odd k with hn | hn
  · have hs : K97_sign k = 1 := by simp [K97_sign, hn.neg_one_zpow]
    rw [hs] at h3'
    have ha : Complex.exp (2 * Real.pi * Complex.I * y.1) =
        Complex.exp (2 * Real.pi * Complex.I * x.1) := by
      linear_combination (-1/2 : ℂ) * h2 + (-1/2 : ℂ) * h3'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ha
    refine ⟨m, k, Prod.ext ?_ ?_⟩
    · simp only [K97_move, hs]
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hm]; ring
    · simp only [K97_move]
      exact hw
  · have hs : K97_sign k = -1 := by simp [K97_sign, hn.neg_one_zpow]
    rw [hs] at h3'
    have ha : Complex.exp (2 * Real.pi * Complex.I * y.1) =
        Complex.exp (-(2 * Real.pi * Complex.I * x.1)) := by
      linear_combination (-1/2 : ℂ) * h2 + (1/2 : ℂ) * h3'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ha
    refine ⟨m, k, Prod.ext ?_ ?_⟩
    · simp only [K97_move, hs]
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hm]; ring
    · simp only [K97_move]
      exact hw

noncomputable def K97_Ψq : K97_Q → ℂ × ℂ × ℂ :=
  Quotient.lift K97_Ψ (fun a b hab => by
    obtain ⟨m, n, rfl⟩ := (K97_eq_iff a b).1 (Quotient.sound hab)
    exact (K97_Ψ_move m n a).symm)

theorem K97_t2 : T2Space K97_Q := by
  apply T2Space.of_injective_continuous (f := K97_Ψq)
  · intro p q hpq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    obtain ⟨m, n, h⟩ := K97_Ψ_inj a b hpq
    exact (K97_eq_iff a b).2 ⟨m, n, h⟩
  · exact Continuous.quotient_lift (by unfold K97_Ψ; fun_prop) _

noncomputable def K97_F : K97_Q → TwistedOverKlein :=
  Quotient.map' K97_toReal (fun _ _ h => h)

theorem K97_ofReal_resp (a b : BaseFiber) (h : kleinRel a b) :
    K97_rel (K97_ofReal a) (K97_ofReal b) := by
  show kleinRel (K97_toReal (K97_ofReal a)) (K97_toReal (K97_ofReal b))
  rw [K97_to_of, K97_to_of]
  exact h

noncomputable def K97_G : TwistedOverKlein → K97_Q :=
  Quotient.map' K97_ofReal K97_ofReal_resp

theorem K97_toReal_cont : Continuous K97_toReal := by
  unfold K97_toReal
  fun_prop

theorem K97_ofReal_cont : Continuous K97_ofReal := by
  show Continuous (fun p : BaseFiber => ((⟨p.1.1, p.2.1⟩ : ℂ), (⟨p.1.2, p.2.2⟩ : ℂ)))
  refine Continuous.prodMk ?_ ?_
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : BaseFiber => (p.1.1, p.2.1)) (by fun_prop)
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : BaseFiber => (p.1.2, p.2.2)) (by fun_prop)

/-- The homeomorphism from the complex model to the twisted bundle. -/
noncomputable def K97_homeo : K97_Q ≃ₜ TwistedOverKlein where
  toFun := K97_F
  invFun := K97_G
  left_inv := by
    intro p
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    rfl
  right_inv := by
    intro p
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    rfl
  continuous_toFun := Continuous.quotient_map' (s := K97_rel) (t := kleinRel) K97_toReal_cont _
  continuous_invFun := Continuous.quotient_map' (s := kleinRel) (t := K97_rel) K97_ofReal_cont _

theorem OMA.solution : type_of% @OMA.S_mo_397661.main :=
  ⟨K97_Q, inferInstance, ⟨K97_t2, K97_sc, inferInstance, ⟨K97_atlas⟩⟩, Or.inr ⟨K97_homeo⟩⟩
