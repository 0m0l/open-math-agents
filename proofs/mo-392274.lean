import OMAStatements.S_mo_392274
import Mathlib

namespace OMA_H_S
open OMA.S_mo_392274 MeasureTheory Complex

lemma fund (q : ℝ) : ∃ c s : ℝ → ℝ, (∀ x, HasDerivAt c (-q * s x) x) ∧ (∀ x, HasDerivAt s (c x) x) ∧
    (∀ x, c (-x) = c x) ∧ (∀ x, s (-x) = -s x) ∧ (∀ x, c x ^ 2 + q * s x ^ 2 = 1) ∧
    (∀ k : ℝ, 0 < k → q = k^2 → (∀ x, c x = Real.cos (k*x)) ∧ (∀ x, s x = Real.sin (k*x) / k)) := by
  rcases lt_trichotomy q 0 with h | h | h
  · obtain ⟨w, hw, hq⟩ : ∃ w : ℝ, 0 < w ∧ q = -w^2 :=
      ⟨Real.sqrt (-q), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩
    have hw0 := hw.ne'
    refine ⟨fun x => Real.cosh (w*x), fun x => Real.sinh (w*x) / w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have := ((hasDerivAt_id x).const_mul w).cosh
      refine this.congr_deriv ?_
      simp only [id]
      rw [hq]; field_simp
    · intro x
      have := (((hasDerivAt_id x).const_mul w).sinh).div_const w
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    · intro x; simp
    · intro x; simp [neg_div]
    · intro x
      have := Real.cosh_sq_sub_sinh_sq (w*x)
      rw [hq]; field_simp; linarith
    · intro k _ hk
      nlinarith [sq_nonneg k]
  · refine ⟨fun _ => 1, fun x => x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simpa [h] using hasDerivAt_const x (1:ℝ)
    · intro x; exact hasDerivAt_id x
    · intro x; rfl
    · intro x; rfl
    · intro x; simp [h]
    · intro k hk hq
      nlinarith [mul_pos hk hk]
  · obtain ⟨w, hw, hq⟩ : ∃ w : ℝ, 0 < w ∧ q = w^2 :=
      ⟨Real.sqrt q, Real.sqrt_pos.2 h, by rw [Real.sq_sqrt h.le]⟩
    have hw0 := hw.ne'
    refine ⟨fun x => Real.cos (w*x), fun x => Real.sin (w*x) / w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have := ((hasDerivAt_id x).const_mul w).cos
      refine this.congr_deriv ?_
      simp only [id]
      rw [hq]; field_simp
    · intro x
      have := (((hasDerivAt_id x).const_mul w).sin).div_const w
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    · intro x; simp
    · intro x; simp [neg_div]
    · intro x
      have := Real.cos_sq_add_sin_sq (w*x)
      rw [hq]; field_simp; linarith
    · intro k hk hqk
      have : w = k := by nlinarith
      subst this
      exact ⟨fun _ => rfl, fun _ => rfl⟩

lemma glue {f g f' g' : ℝ → ℂ} {b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f b = g b) (h1 : f' b = g' b) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ b then f y else g y) (if x ≤ b then f' x else g' x) x := by
  rcases lt_trichotomy x b with h | h | h
  · rw [if_pos h.le]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [if_pos (le_of_lt hy)]
  · subst h
    rw [if_pos le_rfl]
    have A : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Set.Iic x) x :=
      (hf x).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have B : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Set.Ici x) x := by
      rw [h1]
      refine (hg x).hasDerivWithinAt.congr (fun y hy => ?_) (by simp [h0])
      by_cases hy' : y ≤ x
      · have : y = x := le_antisymm hy' hy
        subst this; simp [h0]
      · exact if_neg hy'
    have := A.union B
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.2 h)]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [if_neg (not_le.2 hy)]

lemma hexp (w : ℂ) (x : ℝ) : HasDerivAt (fun y : ℝ => exp (w * y)) (w * exp (w * x)) x := by
  have := ((hasDerivAt_id x).ofReal_comp.const_mul w).cexp
  simpa [mul_comm] using this

lemma match_ (k a C0 C1 : ℝ) (hk : k ≠ 0) (h : C0 ≠ 0 ∨ C1 ≠ 0) :
    ∃ l S : ℂ, l * C0 = exp (-(I*k) * a) + S * exp (I*k*a) ∧
      l * C1 = -(I*k) * exp (-(I*k) * a) + S * (I*k) * exp (I*k*a) ∧ S * starRingEnd ℂ S = 1 ∧
      l = 2 * exp (-(I*k)*a) / (C0 + I * C1 / k) ∧
      S = exp (-(I*k)*a) ^2 * (C0 - I * C1 / k) / (C0 + I * C1 / k) := by
  set z : ℂ := C0 + I * C1 / k with hz
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hz' : (C0:ℂ) - I * C1 / k = starRingEnd ℂ z := by
    simp [hz, map_div₀]; ring
  have hz0 : z ≠ 0 := by
    intro hc
    have h1 := congrArg Complex.re hc
    have h2 := congrArg Complex.im hc
    rw [hz] at h1 h2
    simp [Complex.div_ofReal_re, Complex.div_ofReal_im] at h1 h2
    rcases h with h | h
    · exact h h1
    · rcases h2 with h2 | h2
      · exact h h2
      · exact hk h2
  have hzc : starRingEnd ℂ z ≠ 0 := by simpa using hz0
  have e1 : exp (I*k*a) * exp (-(I*k)*a) = 1 := by
    rw [← Complex.exp_add]; simp
  have ec : starRingEnd ℂ (exp (-(I*k)*a)) = exp (I*k*a) := by
    rw [← Complex.exp_conj]; simp
  have ec' : starRingEnd ℂ (exp (I*k*a)) = exp (-(I*k)*a) := by
    rw [← Complex.exp_conj]; simp
  have hC0 : (C0:ℂ) = (z + starRingEnd ℂ z)/2 := by rw [← hz', hz]; ring
  have hC1 : (C1:ℂ) = k * (z - starRingEnd ℂ z)/(2*I) := by
    rw [← hz', hz]; field_simp; ring
  refine ⟨_, _, ?_, ?_, ?_, rfl, rfl⟩
  all_goals (generalize exp (-(I*k)*a) = F at e1 ec ⊢; generalize exp (I*k*a) = G at e1 ec ⊢)
  · rw [hz', hC0]
    field_simp
    linear_combination (-(starRingEnd ℂ z) * F) * e1
  · rw [hz', hC1]
    field_simp
    rw [Complex.I_sq]
    linear_combination ((starRingEnd ℂ z) * F) * e1
  · rw [hz']
    simp only [map_div₀, map_mul, map_pow, ec, Complex.conj_conj]
    field_simp
    rw [← mul_pow, mul_comm F, e1, one_pow]

lemma Vm (a V₀ : ℝ) : Measurable (fun x => (barrierPotential a V₀ x : ℂ)) := by
  refine Complex.measurable_ofReal.comp ?_
  unfold barrierPotential
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const measurable_const

lemma Vint (a V₀ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => (barrierPotential a V₀ x : ℂ) * f x) := by
  refine (hf.integrable_of_hasCompactSupport hs).bdd_mul (c := |V₀|) (Vm a V₀).aestronglyMeasurable ?_
  filter_upwards with x
  unfold barrierPotential
  split <;> simp

lemma ftc (F f : ℝ → ℂ) (s : Set ℝ) (hs : s.Countable) (hF : Continuous F)
    (hd : ∀ x, x ∉ s → HasDerivAt F (f x) x) (hFs : HasCompactSupport F) (hf : Integrable f)
    (hfs : HasCompactSupport f) : ∫ x, f x = 0 := by
  obtain ⟨R, hR⟩ := (hFs.isCompact.union hfs.isCompact).isBounded.subset_closedBall 0
  set M := |R| + 1 with hM
  have hMp : 0 < M := by positivity
  have out : ∀ x, x ∈ tsupport F ∪ tsupport f → -M < x ∧ x < M := by
    intro x hx
    have := hR hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    have h2 : |x| < M := lt_of_le_of_lt (this.trans (le_abs_self R)) (by linarith)
    exact abs_lt.1 h2
  have e : ∫ x in (-M)..M, f x = ∫ x, f x := by
    refine intervalIntegral.integral_eq_integral_of_support_subset ?_
    intro x hx
    have := out x (Or.inr (subset_tsupport _ hx))
    exact ⟨this.1, this.2.le⟩
  rw [← e, MeasureTheory.integral_eq_of_hasDerivAt_off_countable F f hs hF.continuousOn
    (fun x hx => hd x hx.2) hf.intervalIntegrable]
  have z : ∀ x, ¬ (-M < x ∧ x < M) → F x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (out x (Or.inl h)))
  rw [z M (fun h => lt_irrefl _ h.2), z (-M) (fun h => lt_irrefl _ h.1), sub_zero]

lemma core (hbar m a V₀ E : ℝ) (hh : 0 < hbar) (hm : 0 < m) (ψ d : ℝ → ℂ)
    (h1 : ∀ x, HasDerivAt ψ (d x) x) (hd : Continuous d)
    (h2 : ∀ x, x ≠ -a → x ≠ a → HasDerivAt d
      (((2*m/hbar^2 : ℝ):ℂ) * ((barrierPotential a V₀ x : ℂ) - E) * ψ x) x) :
    ContDiff ℝ 1 ψ ∧ (∀ x, x ≠ -a → x ≠ a →
          DifferentiableAt ℝ (deriv ψ) x ∧
          schrodingerOp hbar m a V₀ ψ x = (E : ℂ) * ψ x) ∧
    (∀ φ : ℝ → ℂ, IsTestFun φ →
          ∫ x, ψ x * schrodingerOp hbar m a V₀ φ x = (E : ℂ) * ∫ x, ψ x * φ x) := by
  have hdψ : deriv ψ = d := funext fun x => (h1 x).deriv
  have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have key : ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ((2*m/hbar^2 : ℝ):ℂ) = 1 := by
    have : (hbar ^ 2 / (2 * m)) * (2*m/hbar^2) = 1 := by
      have := hh.ne'; have := hm.ne'; field_simp
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_one_iff_deriv, hdψ]
    exact ⟨fun x => (h1 x).differentiableAt, hd⟩
  · intro x hx hx'
    rw [hdψ]
    refine ⟨(h2 x hx hx').differentiableAt, ?_⟩
    unfold schrodingerOp
    rw [hdψ, (h2 x hx hx').deriv]
    linear_combination (-((barrierPotential a V₀ x : ℂ) - E) * ψ x) * key
  · rintro φ ⟨hφ, hs⟩
    have hφ0 : Continuous φ := hφ.continuous
    have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hφ1 : ContDiff ℝ 1 (deriv φ) := by
      have h : ContDiff ℝ (1+1) φ := by rw [one_add_one_eq_two]; exact hφ
      exact (contDiff_succ_iff_deriv.1 h).2.2
    have hφ1d : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
    have hφ2 : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv le_rfl
    set κ : ℂ := ((2*m/hbar^2 : ℝ):ℂ) with hκ
    set c : ℂ := ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) with hc
    have I1 : Integrable (fun x => ψ x * deriv (deriv φ) x) :=
      (hψ.mul hφ2).integrable_of_hasCompactSupport (hs.deriv.deriv.mul_left)
    have I2 : Integrable (fun x => (barrierPotential a V₀ x : ℂ) * (ψ x * φ x)) :=
      Vint a V₀ (hψ.mul hφ0) hs.mul_left
    have I3 : Integrable (fun x => ψ x * φ x) :=
      (hψ.mul hφ0).integrable_of_hasCompactSupport hs.mul_left
    have I4 : Integrable (fun x => κ * ((barrierPotential a V₀ x : ℂ) - E) * ψ x * φ x) := by
      refine ((I2.const_mul κ).sub (I3.const_mul (κ * E))).congr ?_
      filter_upwards with x
      simp only [Pi.sub_apply]; ring
    have Z : ∫ x, (ψ x * deriv (deriv φ) x - κ * ((barrierPotential a V₀ x : ℂ) - E) * ψ x * φ x) = 0 := by
      refine ftc (fun x => ψ x * deriv φ x - d x * φ x) _ {-a, a} (Set.toFinite _).countable
        ((hψ.mul hφ1.continuous).sub (hd.mul hφ0)) ?_ ?_ (I1.sub I4) ?_
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        have := ((h1 x).mul (hφ1d x).hasDerivAt).sub ((h2 x hx.1 hx.2).mul (hφd x).hasDerivAt)
        refine this.congr_deriv ?_
        ring
      · exact (hs.deriv.mul_left).sub (hs.mul_left)
      · exact (hs.deriv.deriv.mul_left).sub (hs.mul_left)
    rw [integral_sub I1 I4, sub_eq_zero] at Z
    have e4 : ∫ x, κ * ((barrierPotential a V₀ x : ℂ) - E) * ψ x * φ x
        = κ * (∫ x, (barrierPotential a V₀ x : ℂ) * (ψ x * φ x)) - κ * E * ∫ x, ψ x * φ x := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (I2.const_mul κ) (I3.const_mul _)]
      congr 1; funext x; ring
    have e0 : ∫ x, ψ x * schrodingerOp hbar m a V₀ φ x
        = -c * (∫ x, ψ x * deriv (deriv φ) x) + ∫ x, (barrierPotential a V₀ x : ℂ) * (ψ x * φ x) := by
      rw [← integral_const_mul, ← integral_add (I1.const_mul _) I2]
      congr 1; funext x; unfold schrodingerOp; rw [← hc]; ring
    rw [e0, Z, e4]
    linear_combination (-(∫ x, (barrierPotential a V₀ x : ℂ) * (ψ x * φ x)) + E * ∫ x, ψ x * φ x) * key

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_392274.main := by
  classical
  open OMA_H_S OMA.S_mo_392274 MeasureTheory Complex in
  refine ⟨?_, ?_⟩
  · intro hbar m a V₀ E hh hm ha hE k
    have hk : 0 < k := div_pos (Real.sqrt_pos.2 (by positivity)) hh
    have hk2 : k^2 = 2*m*E/hbar^2 := by
      show (Real.sqrt (2*m*E)/hbar)^2 = _
      rw [div_pow, Real.sq_sqrt (by positivity)]
    set q : ℝ := 2*m*(E-V₀)/hbar^2 with hq
    obtain ⟨c, s, hc, hs, hce, hso, hid, hfree⟩ := fund q
    have n1 : c a ≠ 0 ∨ -q * s a ≠ 0 := by
      by_contra h
      push Not at h
      have := hid a
      rw [h.1] at this
      have h2 : q * s a ^2 = 0 := by linear_combination (-(s a)) * h.2
      rw [h2] at this; norm_num at this
    have n2 : s a ≠ 0 ∨ c a ≠ 0 := by
      by_contra h
      push Not at h
      have := hid a
      rw [h.1, h.2] at this; norm_num at this
    obtain ⟨l1, S1, m1, m2, u1, f1, g1⟩ := match_ k a _ _ hk.ne' n1
    obtain ⟨l2, S2, m3, m4, u2, f2, g2⟩ := match_ k a _ _ hk.ne' n2
    set t : ℂ := (S1 - S2)/2 with ht
    set r : ℂ := (S1 + S2)/2 with hr
    set α : ℂ := l1/2 with hα
    set β : ℂ := -l2/2 with hβ
    set L : ℝ → ℂ := fun x => exp (I*k*x) + r * exp (-(I*k)*x) with hL
    set L' : ℝ → ℂ := fun x => I*k*exp (I*k*x) + r * (-(I*k) * exp (-(I*k)*x)) with hL'
    set L'' : ℝ → ℂ := fun x => -(k:ℂ)^2 * L x with hL''
    set M : ℝ → ℂ := fun x => α * (c x : ℂ) + β * (s x : ℂ) with hM
    set M' : ℝ → ℂ := fun x => α * ((-q * s x : ℝ) : ℂ) + β * (c x : ℂ) with hM'
    set M'' : ℝ → ℂ := fun x => -(q:ℂ) * M x with hM''
    set N : ℝ → ℂ := fun x => t * exp (I*k*x) with hN
    set N' : ℝ → ℂ := fun x => t * (I*k*exp (I*k*x)) with hN'
    set N'' : ℝ → ℂ := fun x => -(k:ℂ)^2 * N x with hN''
    have dL : ∀ x, HasDerivAt L (L' x) x := fun x => (hexp _ x).add ((hexp _ x).const_mul r)
    have dL' : ∀ x, HasDerivAt L' (L'' x) x := by
      intro x
      have := ((hexp (I*k) x).const_mul (I*k)).add (((hexp (-(I*k)) x).const_mul (-(I*k))).const_mul r)
      refine this.congr_deriv ?_
      simp only [hL'', hL]
      linear_combination ((k:ℂ)^2 * (exp (I*k*x) + r * exp (-(I*k)*x))) * Complex.I_sq
    have dM : ∀ x, HasDerivAt M (M' x) x := fun x =>
      ((hc x).ofReal_comp.const_mul α).add ((hs x).ofReal_comp.const_mul β)
    have dM' : ∀ x, HasDerivAt M' (M'' x) x := by
      intro x
      have := ((((hs x).const_mul (-q)).ofReal_comp).const_mul α).add ((hc x).ofReal_comp.const_mul β)
      refine this.congr_deriv ?_
      simp only [hM'', hM]
      push_cast; ring
    have dN : ∀ x, HasDerivAt N (N' x) x := fun x => (hexp _ x).const_mul t
    have dN' : ∀ x, HasDerivAt N' (N'' x) x := by
      intro x
      have := ((hexp (I*k) x).const_mul (I*k)).const_mul t
      refine this.congr_deriv ?_
      simp only [hN'', hN]
      linear_combination ((k:ℂ)^2 * t * exp (I*k*x)) * Complex.I_sq
    have ea : ∀ w : ℂ, exp (w * ((-a:ℝ):ℂ)) = exp (-w * a) := by
      intro w; push_cast; ring_nf
    have v1 : M a = N a := by
      simp only [hM, hN, hα, hβ, ht]
      linear_combination (1/2 : ℂ) * m1 - (1/2 : ℂ) * m3
    have v2 : M' a = N' a := by
      simp only [hM', hN', hα, hβ, ht]
      linear_combination (1/2 : ℂ) * m2 - (1/2 : ℂ) * m4
    have w1 : L (-a) = M (-a) := by
      simp only [hL, hM, hα, hβ, hr, hce, hso, ea, neg_neg]
      push_cast
      linear_combination (-1/2 : ℂ) * m1 - (1/2 : ℂ) * m3
    have w2 : L' (-a) = M' (-a) := by
      simp only [hL', hM', hα, hβ, hr, hce, hso, ea, neg_neg]
      push_cast at m2 m4 ⊢
      linear_combination (1/2 : ℂ) * m2 + (1/2 : ℂ) * m4
    set P : ℝ → ℂ := fun x => if x ≤ a then M x else N x with hP
    set P' : ℝ → ℂ := fun x => if x ≤ a then M' x else N' x with hP'
    have dP : ∀ x, HasDerivAt P (P' x) x := glue dM dN v1 v2
    set ψ : ℝ → ℂ := fun x => if x ≤ -a then L x else P x with hψ
    set d : ℝ → ℂ := fun x => if x ≤ -a then L' x else P' x with hdd
    have haa : -a ≤ a := by linarith
    have dψ : ∀ x, HasDerivAt ψ (d x) x := by
      refine glue dL dP ?_ ?_
      · simp only [hP, if_pos haa]; exact w1
      · simp only [hP', if_pos haa]; exact w2
    have cd : Continuous d := by
      have cP : Continuous P' := by
        refine Continuous.if_le ?_ ?_ continuous_id continuous_const (fun x hx => by rw [hx]; exact v2)
        · exact continuous_iff_continuousAt.2 fun x => (dM' x).continuousAt
        · exact continuous_iff_continuousAt.2 fun x => (dN' x).continuousAt
      refine Continuous.if_le ?_ cP continuous_id continuous_const (fun x hx => ?_)
      · exact continuous_iff_continuousAt.2 fun x => (dL' x).continuousAt
      · rw [hx]; simp only [hP', if_pos haa]; exact w2
    set g : ℝ → ℂ := fun x => ((2*m/hbar^2 : ℝ):ℂ) * ((barrierPotential a V₀ x : ℂ) - E) * ψ x with hg
    have outk : ∀ x, ¬ |x| ≤ a → ((2*m/hbar^2 : ℝ):ℂ) * ((barrierPotential a V₀ x : ℂ) - E) = -(k:ℂ)^2 := by
      intro x hx
      have : (2*m/hbar^2) * (barrierPotential a V₀ x - E) = -k^2 := by
        rw [hk2]; unfold barrierPotential; rw [if_neg hx]; ring
      exact_mod_cast this
    have ink : ∀ x, |x| ≤ a → ((2*m/hbar^2 : ℝ):ℂ) * ((barrierPotential a V₀ x : ℂ) - E) = -(q:ℂ) := by
      intro x hx
      have : (2*m/hbar^2) * (barrierPotential a V₀ x - E) = -q := by
        rw [hq]; unfold barrierPotential; rw [if_pos hx]; ring
      exact_mod_cast this
    have d2 : ∀ x, x ≠ -a → x ≠ a → HasDerivAt d (g x) x := by
      intro x hx hx'
      rcases lt_or_gt_of_ne hx with h | h
      · have e : g x = L'' x := by
          have : ¬ |x| ≤ a := fun hc => by have := (abs_le.1 hc).1; linarith
          simp only [hg, hψ, if_pos h.le, outk x this, hL'']
        rw [e]
        refine (dL' x).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h] with y hy
        simp only [hdd, if_pos (le_of_lt (show y < -a from hy))]
      rcases lt_or_gt_of_ne hx' with h' | h'
      · have e : g x = M'' x := by
          have : |x| ≤ a := abs_le.2 ⟨h.le, h'.le⟩
          simp only [hg, hψ, if_neg (not_le.2 h), hP, if_pos h'.le, ink x this, hM'']
        rw [e]
        refine (dM' x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h h'] with y hy
        simp only [hdd, if_neg (not_le.2 hy.1), hP', if_pos hy.2.le]
      · have e : g x = N'' x := by
          have : ¬ |x| ≤ a := fun hc => by have := (abs_le.1 hc).2; linarith
          simp only [hg, hψ, if_neg (not_le.2 h), hP, if_neg (not_le.2 h'), outk x this, hN'']
        rw [e]
        refine (dN' x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h', Ioi_mem_nhds h] with y hy hy'
        simp only [hdd, if_neg (not_le.2 (show -a < y from hy')), hP', if_neg (not_le.2 (show a < y from hy))]
    have A := core hbar m a V₀ E hh hm ψ d dψ cd d2
    have Vev : ∀ x, barrierPotential a V₀ (-x) = barrierPotential a V₀ x := by
      intro x; unfold barrierPotential; rw [abs_neg]
    have B := core hbar m a V₀ E hh hm (fun x => ψ (-x)) (fun x => -d (-x))
      (fun x => by
        have := (dψ (-x)).scomp x (hasDerivAt_neg x)
        simpa [Function.comp_def] using this)
      (cd.comp continuous_neg).neg
      (fun x hx hx' => by
        have := ((d2 (-x) (fun h => hx' (by linarith)) (fun h => hx (by linarith))).scomp x (hasDerivAt_neg x)).neg
        simpa [Function.comp_def, hg, Vev, Pi.neg_def] using this)
    refine ⟨t, r, ψ, fun x => ψ (-x), fun _ => rfl, A.1, B.1, A.2.1, B.2.1, ?_, ?_, A.2.2, B.2.2, ?_, ?_, ?_⟩
    · intro x hx
      simp only [hψ, if_pos hx.le, hL]
      ring_nf
    · intro x hx
      simp only [hψ, if_neg (not_le.2 (lt_of_le_of_lt haa hx)), hP, if_neg (not_le.2 hx), hN]
    · have key : t * starRingEnd ℂ t + r * starRingEnd ℂ r = 1 := by
        simp only [ht, hr, map_div₀, map_sub, map_add, map_ofNat]
        linear_combination (1/2:ℂ) * u1 + (1/2:ℂ) * u2
      rw [Complex.mul_conj, Complex.mul_conj] at key
      rw [Complex.sq_norm, Complex.sq_norm]
      exact_mod_cast key
    · simp only [ht, hr, map_div₀, map_sub, map_add, map_ofNat]
      linear_combination (1/2:ℂ) * u1 - (1/2:ℂ) * u2
    · intro hV
      have hqk : q = k^2 := by rw [hk2, hq, hV, sub_zero]
      obtain ⟨fc, fs⟩ := hfree k hk hqk
      have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      set e : ℂ := exp (-(I*k)*a) with he
      have e0 : e ≠ 0 := Complex.exp_ne_zero _
      have eul : ∀ y : ℝ, exp (I*k*y) = cos ((k:ℂ)*y) + sin ((k:ℂ)*y) * I := by
        intro y
        rw [← Complex.exp_mul_I]; ring_nf
      have heu : e = cos ((k:ℂ)*a) - sin ((k:ℂ)*a) * I := by
        have : e = exp ((-((k:ℂ)*a)) * I) := by rw [he]; ring_nf
        rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      have z1 : ((c a : ℝ):ℂ) + I * ((-q * s a : ℝ):ℂ) / k = e := by
        rw [heu, fc, fs, hqk]; push_cast; field_simp; ring
      have z1' : ((c a : ℝ):ℂ) - I * ((-q * s a : ℝ):ℂ) / k = cos ((k:ℂ)*a) + sin ((k:ℂ)*a) * I := by
        rw [fc, fs, hqk]; push_cast; field_simp; ring
      have z2 : ((s a : ℝ):ℂ) + I * ((c a : ℝ):ℂ) / k = I * e / k := by
        rw [heu, fc, fs]; push_cast; field_simp
        linear_combination (sin ((k:ℂ)*a)) * Complex.I_sq
      have z2' : ((s a : ℝ):ℂ) - I * ((c a : ℝ):ℂ) / k = -I * (cos ((k:ℂ)*a) + sin ((k:ℂ)*a) * I) / k := by
        rw [fc, fs]; push_cast; field_simp
        linear_combination (sin ((k:ℂ)*a)) * Complex.I_sq
      have prod : e * (cos ((k:ℂ)*a) + sin ((k:ℂ)*a) * I) = 1 := by
        rw [← eul, he, ← Complex.exp_add]; simp
      have s1 : S1 = 1 := by
        rw [g1, z1, z1', div_eq_one_iff_eq e0, sq, mul_assoc, prod, mul_one]
      have s2 : S2 = -1 := by
        rw [g2, z2, z2', div_eq_iff (div_ne_zero (mul_ne_zero I_ne_zero e0) hkC)]
        linear_combination (-I * e / k) * prod
      have t1 : t = 1 := by rw [ht, s1, s2]; norm_num
      have r0 : r = 0 := by rw [hr, s1, s2]; norm_num
      have a1 : α = 1 := by
        rw [hα, f1, z1]; field_simp
      have b1 : β = I * k := by
        rw [hβ, f2, z2]; field_simp
        linear_combination -Complex.I_sq
      refine ⟨t1, r0, fun x => ?_⟩
      have Mx : M x = exp (I*k*x) := by
        rw [eul]
        simp only [hM, a1, b1, fc, fs]
        push_cast; field_simp
      simp only [hψ, hP]
      split_ifs
      · simp [hL, r0]
      · exact Mx
      · simp [hN, t1]
  · rintro hbar m a V₀ hh hm ha hV φ ⟨hφ, hs⟩ ⟨x0, hx0⟩
    have hφ0 : Continuous φ := hφ.continuous
    have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hφ1 : ContDiff ℝ 1 (deriv φ) := by
      have h : ContDiff ℝ (1+1) φ := by rw [one_add_one_eq_two]; exact hφ
      exact (contDiff_succ_iff_deriv.1 h).2.2
    have hφ1d : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
    have hφ1c : Continuous (deriv φ) := hφ1.continuous
    have hφ2 : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv le_rfl
    have cc : Continuous (fun x => starRingEnd ℂ (φ x)) := Complex.continuous_conj.comp hφ0
    have scc : HasCompactSupport (fun x => starRingEnd ℂ (φ x)) := hs.comp_left (map_zero _)
    have I1 : Integrable (fun x => starRingEnd ℂ (φ x) * deriv (deriv φ) x) :=
      (cc.mul hφ2).integrable_of_hasCompactSupport (hs.deriv.deriv.mul_left)
    have I2 : Integrable (fun x => (barrierPotential a V₀ x : ℂ) * (starRingEnd ℂ (φ x) * φ x)) :=
      Vint a V₀ (cc.mul hφ0) hs.mul_left
    have nc : Continuous (fun x => ‖deriv φ x‖^2) := hφ1c.norm.pow 2
    have ns : HasCompactSupport (fun x => ‖deriv φ x‖^2) :=
      hs.deriv.comp_left (g := fun z : ℂ => ‖z‖^2) (by simp)
    have I5 : Integrable (fun x => ‖deriv φ x‖^2) := nc.integrable_of_hasCompactSupport ns
    have I6 : Integrable (fun x => ((‖deriv φ x‖^2 : ℝ) : ℂ)) := I5.ofReal
    have Z : ∫ x, (((‖deriv φ x‖^2 : ℝ) : ℂ) + starRingEnd ℂ (φ x) * deriv (deriv φ) x) = 0 := by
      refine OMA_H_S.ftc (fun x => starRingEnd ℂ (φ x) * deriv φ x) _ ∅ Set.countable_empty
        (cc.mul hφ1c) ?_ (hs.deriv.mul_left) (I6.add I1) ?_
      · intro x _
        have h := ((hφd x).hasDerivAt.star).mul (hφ1d x).hasDerivAt
        refine h.congr_deriv ?_
        rw [Complex.ofReal_pow, ← Complex.conj_mul']
        rfl
      · exact (ns.comp_left (g := fun y : ℝ => (y:ℂ)) Complex.ofReal_zero).add (hs.deriv.deriv.mul_left)
    rw [integral_add I6 I1, integral_complex_ofReal] at Z
    have e0 : ∫ x, starRingEnd ℂ (φ x) * OMA.S_mo_392274.schrodingerOp hbar m a V₀ φ x
        = -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (∫ x, starRingEnd ℂ (φ x) * deriv (deriv φ) x)
          + ∫ x, (barrierPotential a V₀ x : ℂ) * (starRingEnd ℂ (φ x) * φ x) := by
      rw [← integral_const_mul, ← integral_add (I1.const_mul _) I2]
      congr 1; funext x; unfold schrodingerOp; ring
    have e2 : ∫ x, (barrierPotential a V₀ x : ℂ) * (starRingEnd ℂ (φ x) * φ x)
        = ((∫ x, barrierPotential a V₀ x * ‖φ x‖^2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; funext x
      rw [Complex.conj_mul']; push_cast; ring
    have Zs : (∫ x, starRingEnd ℂ (φ x) * deriv (deriv φ) x) = -((∫ x, ‖deriv φ x‖^2 : ℝ) : ℂ) := by
      linear_combination Z
    rw [e0, Zs, e2, neg_mul_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    have p2 : 0 ≤ ∫ x, barrierPotential a V₀ x * ‖φ x‖^2 := by
      refine integral_nonneg fun x => mul_nonneg ?_ (sq_nonneg _)
      unfold barrierPotential
      split
      · exact hV
      · exact le_rfl
    have p1 : 0 < ∫ x, ‖deriv φ x‖^2 := by
      obtain ⟨y, hy⟩ : ∃ y, deriv φ y ≠ 0 := by
        by_contra h
        push Not at h
        have hconst := is_const_of_deriv_eq_zero hφd h
        obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport φ := by
          by_contra h'
          push Not at h'
          exact noncompact_univ ℝ (hs.isCompact.of_isClosed_subset isClosed_univ (fun z _ => h' z))
        exact hx0 (by rw [hconst x0 z]; exact image_eq_zero_of_notMem_tsupport hz)
      exact nc.integral_pos_of_hasCompactSupport_nonneg_nonzero ns (fun x => sq_nonneg _)
        (x := y) (pow_ne_zero _ (norm_ne_zero_iff.2 hy))
    have : 0 < hbar^2/(2*m) := by positivity
    have := mul_pos this p1
    linarith
