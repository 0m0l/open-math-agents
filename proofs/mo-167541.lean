import OMAStatements.S_mo_167541

open OMA.S_mo_167541
open scoped unitInterval

namespace OMA.P_mo_167541

noncomputable section

private lemma continuous_tube : Continuous tube := by
  unfold tube
  refine Continuous.prodMk (continuous_subtype_val.comp continuous_fst) ?_
  refine Continuous.mul ?_ (continuous_subtype_val.comp continuous_snd)
  refine Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))

private lemma nonempty_X : Nonempty X :=
  ⟨⟨tube (0, 1), ⟨(0, 1), rfl⟩⟩⟩

private lemma compactSpace_X : CompactSpace X :=
  isCompact_iff_compactSpace.mp (isCompact_range continuous_tube)

private lemma connectedSpace_X : ConnectedSpace X :=
  isConnected_iff_connectedSpace.mp (isConnected_range continuous_tube)

private lemma conjEq_refl {R : Type*} [Monoid R] [StarMul R] (p : R) : ConjEq p p :=
  ⟨1, by simp⟩

private lemma conjEq_symm {R : Type*} [Monoid R] [StarMul R] {p q : R}
    (h : ConjEq p q) : ConjEq q p := by
  rcases h with ⟨u, rfl⟩
  refine ⟨star u, ?_⟩
  simp only [Unitary.coe_star, star_star, mul_assoc]
  rw [Unitary.coe_star_mul_self, mul_one, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

private lemma conjEq_trans {R : Type*} [Monoid R] [StarMul R] {p q r : R}
    (hpq : ConjEq p q) (hqr : ConjEq q r) : ConjEq p r := by
  rcases hpq with ⟨u, rfl⟩
  rcases hqr with ⟨v, rfl⟩
  refine ⟨v * u, ?_⟩
  simp only [Submonoid.coe_mul, star_mul, mul_assoc]

private lemma atMostClasses_C_X_Complex : AtMostClasses C(X, ℂ) 2 := by
  haveI : ConnectedSpace X := connectedSpace_X
  refine ⟨![0, 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact IsStarProjection.zero _
    · exact IsStarProjection.one _
  · intro p hp
    have hmul : p * p = p := hp.isIdempotentElem
    have hpt : ∀ x : X, p x = 0 ∨ p x = 1 := by
      intro x
      have hx : p x * p x = p x := by
        simpa [ContinuousMap.mul_apply] using congrArg (fun f : C(X, ℂ) => f x) hmul
      have hfac : p x * (p x - 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hcl0 : IsClosed (p ⁻¹' ({0} : Set ℂ)) := isClosed_singleton.preimage p.continuous
    have hcl1 : IsClosed (p ⁻¹' ({1} : Set ℂ)) := isClosed_singleton.preimage p.continuous
    have hcompl : (p ⁻¹' ({0} : Set ℂ))ᶜ = p ⁻¹' ({1} : Set ℂ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hne
        rcases hpt x with h0 | h1
        · exact absurd h0 hne
        · exact h1
      · intro h1 h0
        exact zero_ne_one (h0.symm.trans h1)
    have hclopen : IsClopen (p ⁻¹' ({0} : Set ℂ)) :=
      ⟨hcl0, isClosed_compl_iff.mp (hcompl.symm ▸ hcl1)⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · refine ⟨1, ?_⟩
      have hp1 : p = 1 := by
        ext x
        rcases hpt x with h0 | h1
        · have hx : x ∈ p ⁻¹' ({0} : Set ℂ) := h0
          rw [hemp] at hx
          exact hx.elim
        · exact h1
      rw [hp1]
      exact conjEq_refl 1
    · refine ⟨0, ?_⟩
      have hp0 : p = 0 := by
        ext x
        have hx : x ∈ p ⁻¹' ({0} : Set ℂ) := by rw [huniv]; trivial
        exact hx
      rw [hp0]
      exact conjEq_refl 0

private def e00 : Mat := !![1, 0; 0, 0]

private lemma isStarProjection_e00 : IsStarProjection e00 := by
  rw [isStarProjection_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, Matrix.star_eq_conjTranspose]

private lemma atMostClasses_Mat : AtMostClasses Mat 3 := by
  refine ⟨![0, e00, 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact IsStarProjection.zero _
    · exact isStarProjection_e00
    · exact IsStarProjection.one _
  · intro p hp
    have hmul : p * p = p := hp.isIdempotentElem
    have hstar : star p = p := hp.isSelfAdjoint
    have hp10 : p 1 0 = star (p 0 1) := by
      have := congrArg (fun M : Mat => M 1 0) hstar
      simpa [Matrix.star_eq_conjTranspose] using this.symm
    have ha_star : star (p 0 0) = p 0 0 := by
      have := congrArg (fun M : Mat => M 0 0) hstar
      simpa [Matrix.star_eq_conjTranspose] using this
    have hd_star : star (p 1 1) = p 1 1 := by
      have := congrArg (fun M : Mat => M 1 1) hstar
      simpa [Matrix.star_eq_conjTranspose] using this
    have h00 : p 0 0 * p 0 0 + p 0 1 * p 1 0 = p 0 0 := by
      have := congrArg (fun M : Mat => M 0 0) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : p 0 0 * p 0 1 + p 0 1 * p 1 1 = p 0 1 := by
      have := congrArg (fun M : Mat => M 0 1) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : p 1 0 * p 0 1 + p 1 1 * p 1 1 = p 1 1 := by
      have := congrArg (fun M : Mat => M 1 1) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    by_cases hb : p 0 1 = 0
    · have hc : p 1 0 = 0 := by simp [hp10, hb]
      have ha2 : p 0 0 * p 0 0 = p 0 0 := by simpa [hb] using h00
      have hd2 : p 1 1 * p 1 1 = p 1 1 := by simpa [hb] using h11
      have ha01 : p 0 0 = 0 ∨ p 0 0 = 1 := by
        have : p 0 0 * (p 0 0 - 1) = 0 := by linear_combination ha2
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
      have hd01 : p 1 1 = 0 ∨ p 1 1 = 1 := by
        have : p 1 1 * (p 1 1 - 1) = 0 := by linear_combination hd2
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
      rcases ha01 with ha0 | ha1 <;> rcases hd01 with hd0 | hd1
      · refine ⟨0, ?_⟩
        have hp_eq : p = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb, hc, hd0]
        rw [hp_eq]
        exact conjEq_refl 0
      · refine ⟨1, ?_⟩
        let U : Mat := !![0, 1; 1, 0]
        have hU : U ∈ unitary Mat := by
          rw [Unitary.mem_iff]
          constructor <;>
          · ext i j
            fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
        refine ⟨⟨U, hU⟩, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U, e00, ha0, hb, hc, hd1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
      · refine ⟨1, ?_⟩
        have hp_eq : p = e00 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [e00, ha1, hb, hc, hd0]
        rw [hp_eq]
        exact conjEq_refl e00
      · refine ⟨2, ?_⟩
        have hp_eq : p = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, hd1]
        rw [hp_eq]
        exact conjEq_refl 1
    · have hsum : p 0 0 + p 1 1 = 1 := by
        have hfac : p 0 1 * (p 0 0 + p 1 1 - 1) = 0 := by linear_combination h01
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd h hb
        · exact sub_eq_zero.mp h
      have hd_eq : p 1 1 = 1 - p 0 0 := eq_sub_of_add_eq' hsum
      have ha_im : (p 0 0).im = 0 := by
        have := congrArg Complex.im ha_star
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      have ha_real : ((p 0 0).re : ℂ) = p 0 0 := by
        apply Complex.ext <;> simp [ha_im]
      set a : ℝ := (p 0 0).re
      have hb_mul : p 0 1 * star (p 0 1) = ((‖p 0 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha_eq : a * (1 - a) = ‖p 0 1‖ ^ 2 := by
        have h00' : (a : ℂ) * (a : ℂ) + ((‖p 0 1‖ ^ 2 : ℝ) : ℂ) = (a : ℂ) := by
          rw [ha_real, ← hb_mul, ← hp10]
          exact h00
        have hre := congrArg Complex.re h00'
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at hre
        linarith
      have hb_pos : 0 < ‖p 0 1‖ ^ 2 := by positivity
      have ha_pos : 0 < a := by
        by_contra h
        push_neg at h
        have h1 : 0 ≤ 1 - a := by linarith
        have : a * (1 - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h1
        linarith
      have ha_lt1 : a < 1 := by
        by_contra h
        push_neg at h
        have h1 : 1 - a ≤ 0 := by linarith
        have : a * (1 - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_pos.le h1
        linarith
      set r : ℝ := Real.sqrt a
      set s : ℝ := Real.sqrt (1 - a)
      have hr2 : r ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hs2 : s ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hrs_pos : 0 < r * s := mul_pos hr_pos hs_pos
      have hrs_eq : r * s = ‖p 0 1‖ := by
        have hsq : (r * s) ^ 2 = ‖p 0 1‖ ^ 2 := by
          calc (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
            _ = a * (1 - a) := by rw [hr2, hs2]
            _ = ‖p 0 1‖ ^ 2 := ha_eq
        nlinarith [norm_nonneg (p 0 1)]
      set z : ℂ := p 0 1 / ((r * s : ℝ) : ℂ)
      have hz_mul : ((r : ℂ) * (s : ℂ)) * z = p 0 1 := by
        have hne : ((r * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrs_pos.ne'
        simp only [z]
        rw [← Complex.ofReal_mul]
        exact mul_div_cancel₀ _ hne
      have hz_norm : z * (starRingEnd ℂ) z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnz : ‖z‖ = 1 := by
          simp only [z, norm_div, Complex.norm_real]
          rw [Real.norm_of_nonneg hrs_pos.le, hrs_eq]
          exact div_self (norm_pos_iff.mpr hb).ne'
        simp [hnz]
      have hrs_sum : (r : ℂ) * (r : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
        have : (r : ℝ) * r + s * s = 1 := by
          have : r ^ 2 + s ^ 2 = 1 := by linarith
          linarith [sq r, sq s]
        exact_mod_cast this
      let U : Mat := !![(r : ℂ), -(s : ℂ) * z; (s : ℂ) * (starRingEnd ℂ) z, (r : ℂ)]
      have hU : U ∈ unitary Mat := by
        rw [Unitary.mem_iff]
        constructor
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [U, Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination (s : ℂ) * (s : ℂ) * hz_norm + hrs_sum
          · ring
          · ring
          · linear_combination (s : ℂ) * (s : ℂ) * hz_norm + hrs_sum
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [U, Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination (s : ℂ) * (s : ℂ) * hz_norm + hrs_sum
          · ring
          · ring
          · linear_combination (s : ℂ) * (s : ℂ) * hz_norm + hrs_sum
      refine ⟨1, ⟨U, hU⟩, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, e00, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← ha_real, ← hr2]
        push_cast
        ring
      · linear_combination -hz_mul
      · rw [hp10, ← hz_mul]
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        ring
      · rw [hd_eq, ← ha_real]
        have hs2' : (s : ℂ) * (s : ℂ) = 1 - (a : ℂ) := by
          have : (s : ℝ) * s = 1 - a := by linarith [sq s]
          exact_mod_cast this
        linear_combination -hs2' - (s : ℂ) * (s : ℂ) * hz_norm

private def pTriv : C(X, Mat) := ContinuousMap.const X e00

private lemma isStarProjection_pTriv : IsStarProjection pTriv := by
  rw [isStarProjection_iff']
  constructor <;>
  · ext x i j
    have h := isStarProjection_e00
    rw [isStarProjection_iff'] at h
    first
    | exact congrArg (fun M : Mat => M i j) h.1
    | exact congrArg (fun M : Mat => M i j) h.2

private def pHopfFun (x : X) : Mat :=
  !![(x.1.1 : ℂ), x.1.2; star x.1.2, ((1 - x.1.1 : ℝ) : ℂ)]

private def pHopf : C(X, Mat) where
  toFun := pHopfFun
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
    · exact continuous_star.comp (continuous_snd.comp continuous_subtype_val)
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_fst.comp continuous_subtype_val))

private lemma isStarProjection_pHopf : IsStarProjection pHopf := by
  rw [isStarProjection_iff']
  constructor
  · ext x i j
    rcases x with ⟨_, ⟨⟨t, z⟩, rfl⟩⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hprod : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg ht0 ht1
    have hz : (z : ℂ) * star (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [Circle.norm_coe]
    have hb : (tube (t, z)).2 * (starRingEnd ℂ) (tube (t, z)).2 =
        ((t : ℝ) : ℂ) * ((1 - (t : ℝ) : ℝ) : ℂ) := by
      simp only [tube, map_mul, Complex.conj_ofReal]
      have hsq : ((Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ) *
          (Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ)) =
          (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hprod]
      have hz' : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
        simpa [Complex.star_def] using hz
      calc (Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ) * (z : ℂ) *
            ((Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ) * (starRingEnd ℂ) (z : ℂ))
          = ((Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ) *
              (Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ)) * ((z : ℂ) * (starRingEnd ℂ) (z : ℂ)) := by ring
        _ = (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * 1 := by rw [hsq, hz']
        _ = ((t : ℝ) : ℂ) * ((1 - (t : ℝ) : ℝ) : ℂ) := by push_cast; ring
    fin_cases i <;> fin_cases j <;>
      simp [ContinuousMap.mul_apply, pHopf, pHopfFun, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hb]
      simp only [tube, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · simp only [tube, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · simp only [tube, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · rw [mul_comm ((starRingEnd ℂ) _), hb]
      simp only [tube, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  · ext x i j
    fin_cases i <;> fin_cases j <;>
      simp [pHopf, pHopfFun, Matrix.star_eq_conjTranspose]

private lemma trace_eq_of_conjEq {p q : C(X, Mat)} (h : ConjEq p q) (x : X) :
    Matrix.trace (q x) = Matrix.trace (p x) := by
  rcases h with ⟨u, rfl⟩
  have hu : star ((u : C(X, Mat)) x) * (u : C(X, Mat)) x = 1 :=
    congrArg (fun f : C(X, Mat) => f x) (Unitary.coe_star_mul_self u)
  change Matrix.trace ((u : C(X, Mat)) x * p x * star ((u : C(X, Mat)) x)) = Matrix.trace (p x)
  rw [Matrix.trace_mul_cycle, hu, one_mul]

private lemma not_nullhomotopic_id_circle :
    ¬ ∃ (H : C(I × Circle, Circle)) (c : Circle),
      (∀ z : Circle, H (0, z) = c) ∧ (∀ z : Circle, H (1, z) = z) := by
  rintro ⟨H, c, h0, h1⟩
  let f : C(Circle, ℝ) := ContinuousMap.const Circle (Complex.arg c)
  have hf : ∀ z : Circle, H (0, z) = Circle.exp (f z) := by
    intro z
    simp [f, h0]
  let G : C(I × Circle, ℝ) := Circle.isCoveringMap_exp.liftHomotopy H f hf
  have hG : ∀ s z, Circle.exp (G (s, z)) = H (s, z) := by
    intro s z
    exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f hf) (s, z)
  let h : ℝ → ℝ := fun θ => G (1, Circle.exp θ) - θ
  have hh_cont : Continuous h :=
    (G.continuous.comp (continuous_const.prodMk Circle.exp.continuous)).sub continuous_id
  have hh_exp : ∀ θ : ℝ, Circle.exp (h θ) = 1 := by
    intro θ
    simp only [h, Circle.exp_sub, hG, h1, div_self']
  have hh_2pi : h (2 * Real.pi) = h 0 - 2 * Real.pi := by
    simp only [h, Circle.exp_two_pi, Circle.exp_zero]
    ring
  have hmem : h 0 - Real.pi ∈ Set.Icc (h (2 * Real.pi)) (h 0) := by
    rw [hh_2pi]
    constructor <;> linarith [Real.pi_pos]
  have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' hpi_nonneg hh_cont.continuousOn hmem
  have h1' : Circle.exp (h θ) = 1 := hh_exp θ
  rw [hθ, Circle.exp_sub, hh_exp 0, one_div, inv_eq_one] at h1'
  exact Circle.exp_pi_ne_one h1'

private lemma not_conjEq_pTriv_pHopf : ¬ ConjEq pTriv pHopf := by
  rintro ⟨u, hu⟩
  let tubeX : I × Circle → X := fun tz => ⟨tube tz, ⟨tz, rfl⟩⟩
  have htubeX : Continuous tubeX := continuous_tube.subtype_mk _
  let f : I × Circle → ℂ := fun tz => (u : C(X, Mat)) (tubeX tz) 0 0
  let g : I × Circle → ℂ := fun tz => (u : C(X, Mat)) (tubeX tz) 1 0
  have hf_cont : Continuous f :=
    ((continuous_apply 0).comp ((continuous_apply 0).comp (u : C(X, Mat)).continuous)).comp htubeX
  have hg_cont : Continuous g :=
    ((continuous_apply 0).comp ((continuous_apply 1).comp (u : C(X, Mat)).continuous)).comp htubeX
  have hentry : ∀ tz : I × Circle,
      f tz * star (f tz) = ((tz.1 : ℝ) : ℂ) ∧
      g tz * star (g tz) = ((1 - (tz.1 : ℝ) : ℝ) : ℂ) ∧
      f tz * star (g tz) = (Real.sqrt ((tz.1 : ℝ) * (1 - (tz.1 : ℝ))) : ℂ) * (tz.2 : ℂ) := by
    intro tz
    have hM := congrArg (fun F : C(X, Mat) => F (tubeX tz)) hu
    refine ⟨?_, ?_, ?_⟩
    · have h00 := congrArg (fun M : Mat => M 0 0) hM
      simpa [pHopf, pHopfFun, pTriv, e00, tubeX, tube, f, ContinuousMap.mul_apply,
        ContinuousMap.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose] using h00.symm
    · have h11 := congrArg (fun M : Mat => M 1 1) hM
      simpa [pHopf, pHopfFun, pTriv, e00, tubeX, tube, g, ContinuousMap.mul_apply,
        ContinuousMap.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose] using h11.symm
    · have h01 := congrArg (fun M : Mat => M 0 1) hM
      simpa [pHopf, pHopfFun, pTriv, e00, tubeX, tube, f, g, ContinuousMap.mul_apply,
        ContinuousMap.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose] using h01.symm
  have hnorm_f : ∀ tz : I × Circle, ‖f tz‖ = Real.sqrt (tz.1 : ℝ) := by
    intro tz
    have h1 := (hentry tz).1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have h2 : ‖f tz‖ ^ 2 = (tz.1 : ℝ) := by exact_mod_cast h1
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_g : ∀ tz : I × Circle, ‖g tz‖ = Real.sqrt (1 - (tz.1 : ℝ)) := by
    intro tz
    have h1 := (hentry tz).2.1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have h2 : ‖g tz‖ ^ 2 = 1 - (tz.1 : ℝ) := by exact_mod_cast h1
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  let t1 : I → I := fun s => ⟨1 - (s : ℝ) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
  let t2 : I → I := fun s => ⟨(s : ℝ) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
  have ht1_cont : Continuous t1 :=
    (continuous_const.sub ((continuous_subtype_val).div_const 2)).subtype_mk _
  have ht2_cont : Continuous t2 :=
    ((continuous_subtype_val).div_const 2).subtype_mk _
  have ht1_pos : ∀ s : I, 0 < Real.sqrt (t1 s : ℝ) := fun s =>
    Real.sqrt_pos.mpr (by dsimp [t1]; linarith [s.2.2])
  have ht2_pos : ∀ s : I, 0 < Real.sqrt (1 - (t2 s : ℝ)) := fun s =>
    Real.sqrt_pos.mpr (by dsimp [t2]; linarith [s.2.2])
  let phi1 : I × Circle → ℂ := fun sz => f (t1 sz.1, sz.2) / (Real.sqrt (t1 sz.1 : ℝ) : ℂ)
  let phi2 : I × Circle → ℂ := fun sz => g (t2 sz.1, sz.2) / (Real.sqrt (1 - (t2 sz.1 : ℝ)) : ℂ)
  let HC : I × Circle → ℂ := fun sz => phi1 sz * star (phi2 sz)
  have hphi1_cont : Continuous phi1 := by
    refine Continuous.div (hf_cont.comp ((ht1_cont.comp continuous_fst).prodMk continuous_snd))
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_subtype_val.comp (ht1_cont.comp continuous_fst)))) ?_
    intro sz
    exact Complex.ofReal_ne_zero.mpr (ht1_pos sz.1).ne'
  have hphi2_cont : Continuous phi2 := by
    refine Continuous.div (hg_cont.comp ((ht2_cont.comp continuous_fst).prodMk continuous_snd))
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.comp (ht2_cont.comp continuous_fst))))) ?_
    intro sz
    exact Complex.ofReal_ne_zero.mpr (ht2_pos sz.1).ne'
  have hHC_cont : Continuous HC := hphi1_cont.mul (continuous_star.comp hphi2_cont)
  have hHC_norm : ∀ sz : I × Circle, HC sz ∈ Metric.sphere (0 : ℂ) 1 := by
    intro sz
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 : ‖phi1 sz‖ = 1 := by
      simp only [phi1, norm_div, Complex.norm_real, Real.norm_of_nonneg (ht1_pos sz.1).le,
        hnorm_f]
      exact div_self (ht1_pos sz.1).ne'
    have h2 : ‖phi2 sz‖ = 1 := by
      simp only [phi2, norm_div, Complex.norm_real, Real.norm_of_nonneg (ht2_pos sz.1).le,
        hnorm_g]
      exact div_self (ht2_pos sz.1).ne'
    simp [HC, h1, h2]
  let H : C(I × Circle, Circle) :=
    ⟨fun sz => ⟨HC sz, hHC_norm sz⟩, hHC_cont.subtype_mk _⟩
  apply not_nullhomotopic_id_circle
  refine ⟨H, H (0, 1), ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change HC (0, z) = HC (0, 1)
    have htube1 : tubeX (t1 0, z) = tubeX (t1 0, 1) := by
      apply Subtype.ext
      simp [tubeX, tube, t1]
    have htube0 : tubeX (t2 0, z) = tubeX (t2 0, 1) := by
      apply Subtype.ext
      simp [tubeX, tube, t2]
    have hf_eq : f (t1 0, z) = f (t1 0, 1) := by simp [f, htube1]
    have hg_eq : g (t2 0, z) = g (t2 0, 1) := by simp [g, htube0]
    simp [HC, phi1, phi2, hf_eq, hg_eq]
  · intro z
    apply Subtype.ext
    change HC (1, z) = (z : ℂ)
    have ht1_1 : t1 1 = t2 1 := by
      apply Subtype.ext
      simp [t1, t2]
      norm_num
    have hval1 : (t1 1 : ℝ) = 1 / 2 := by simp [t1]; norm_num
    have hfg := (hentry (t1 1, z)).2.2
    simp only [HC, phi1, phi2, ht1_1, star_div₀]
    rw [← ht1_1]
    have hconj_real : star (Real.sqrt (1 - (t1 1 : ℝ)) : ℂ) = (Real.sqrt (1 - (t1 1 : ℝ)) : ℂ) := by
      simp [Complex.star_def]
    rw [hconj_real]
    have hfg' : f (t1 1, z) * star (g (t1 1, z)) = ((1 / 2 : ℝ) : ℂ) * (z : ℂ) := by
      rw [hfg, hval1]
      have : Real.sqrt (1 / 2 * (1 - 1 / 2)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [this]
    have hsq : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rw [div_mul_div_comm, hval1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsq, hfg']
    have hne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact mul_div_cancel_left₀ (z : ℂ) hne

private lemma not_atMostClasses_C_X_Mat : ¬ AtMostClasses C(X, Mat) 3 := by
  rintro ⟨reps, _, hreps⟩
  let P : Fin 4 → C(X, Mat)
    | 0 => 0
    | 1 => 1
    | 2 => pTriv
    | 3 => pHopf
  have hP_proj : ∀ i : Fin 4, IsStarProjection (P i) := by
    intro i
    fin_cases i
    · exact IsStarProjection.zero _
    · exact IsStarProjection.one _
    · exact isStarProjection_pTriv
    · exact isStarProjection_pHopf
  choose idx hidx using fun i : Fin 4 => hreps (P i) (hP_proj i)
  have hcard : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard
  have hconj : ConjEq (P i) (P j) :=
    conjEq_trans (conjEq_symm (hidx i)) (heq ▸ hidx j)
  let x0 : X := ⟨tube (0, 1), ⟨(0, 1), rfl⟩⟩
  have htr : Matrix.trace (P j x0) = Matrix.trace (P i x0) := trace_eq_of_conjEq hconj x0
  have htr0 : Matrix.trace (0 : Mat) = 0 := by simp [Matrix.trace]
  have htr1 : Matrix.trace (1 : Mat) = 2 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have htr2 : Matrix.trace (pTriv x0) = 1 := by
    simp [pTriv, e00, Matrix.trace, Fin.sum_univ_two]
  have htr3 : Matrix.trace (pHopf x0) = 1 := by
    simp [pHopf, pHopfFun, x0, tube, Matrix.trace, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp [P] at hconj htr hij
  · exact hij rfl
  · rw [htr0, htr1] at htr; norm_num at htr
  · rw [htr0, htr2] at htr; norm_num at htr
  · rw [htr0, htr3] at htr; norm_num at htr
  · rw [htr1, htr0] at htr; norm_num at htr
  · exact hij rfl
  · rw [htr1, htr2] at htr; norm_num at htr
  · rw [htr1, htr3] at htr; norm_num at htr
  · rw [htr2, htr0] at htr; norm_num at htr
  · rw [htr2, htr1] at htr; norm_num at htr
  · exact hij rfl
  · exact not_conjEq_pTriv_pHopf hconj
  · rw [htr3, htr0] at htr; norm_num at htr
  · rw [htr3, htr1] at htr; norm_num at htr
  · exact not_conjEq_pTriv_pHopf (conjEq_symm hconj)
  · exact hij rfl

end

end OMA.P_mo_167541

theorem OMA.solution : type_of% @OMA.S_mo_167541.main :=
  ⟨OMA.P_mo_167541.nonempty_X,
   OMA.P_mo_167541.compactSpace_X,
   OMA.P_mo_167541.connectedSpace_X,
   OMA.P_mo_167541.atMostClasses_C_X_Complex,
   OMA.P_mo_167541.atMostClasses_Mat,
   OMA.P_mo_167541.not_atMostClasses_C_X_Mat⟩
