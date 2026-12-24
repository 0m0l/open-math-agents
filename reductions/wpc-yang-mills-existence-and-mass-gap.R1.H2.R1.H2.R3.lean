import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2
-- Credit: @ururk

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3

/-!
## Finite sums of field words at quadratic times

For a smeared field word let v be its vacuum vector divided by 1 plus
its norm. Write L(v,t) for its positive-energy Laplace transform.

The two open estimates are an individual decay bound for each word
and a comparison within any sequence of words. The comparison tests
Vₙ = ∑_{j<n} exp(-nj) vⱼ at time n² against ONE member of that same
sequence at time r n². The member, r, prefactor and unbounded sample
set are all sequence-dependent. No common reference state is needed.

Without a gap W1 gives words witnessing successive reciprocal bands.
Choose a band below the decay exponent obtained for this sequence.
If k is the first coefficient seen by the band, its projected norm
costs exp(-nk), while the tail is smaller by O(n exp(-n)). This
loss is negligible at the quadratic time scale. Both estimates are
for the selected theory, with no assumption on the action on labels.

This is a reduction of the lower-gap step. It leaves the two dynamical
estimates open and makes no claim of existence or a mass gap.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Decay for each fixed word, with its own exponent and prefactor. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let v := fun w : List (T.labels.carrier × TestFunction) =>
      let x := (T.theory.fields.vector w).1
      ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x
    let L := fun (x : T.H.carrier) (t : ℝ) =>
      ∫ p in {p | 0 < time p}, Real.exp (t * (0 - time p)) ∂T.theory.energyMomentum.diagonal x
    ∀ w, ∃ b M : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → L (v w) t ≤ M * Real.exp (-(b*t))

/-- Compare growing finite sums with a single term of the input sequence.
Only arbitrarily late samples are required. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let v := fun w : List (T.labels.carrier × TestFunction) =>
      let x := (T.theory.fields.vector w).1
      ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x
    let L := fun (x : T.H.carrier) (t : ℝ) =>
      ∫ p in {p | 0 < time p}, Real.exp (t * (0 - time p)) ∂T.theory.energyMomentum.diagonal x
    ∀ w : ℕ → List (T.labels.carrier × TestFunction),
      ∃ j : ℕ, ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∃ᶠ n : ℕ in atTop,
        L (∑ i ∈ Finset.range n, (Real.exp (-(n : ℝ) * i) : ℂ) • v (w i)) ((n : ℝ)^2) ≤
          K * L (v (w j)) (r * (n : ℝ)^2)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Isolate the first surviving coefficient. All later weights together cost at
most a factor of n exp(-n) relative to its weight. -/
theorem eventual_lower (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1)
    (P : E →L[ℂ] E) (hp : ∃ j, P (f j) ≠ 0) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (-(n : ℝ) * k) ≤ ‖P (∑ j ∈ Finset.range n, (Real.exp (-(n : ℝ) * j) : ℂ) • f j)‖ := by
  classical
  let k := Nat.find hp
  have hk : P (f k) ≠ 0 := Nat.find_spec hp
  have hc : 0 < ‖P (f k)‖ / 2 := half_pos (norm_pos_iff.mpr hk)
  refine ⟨k, ‖P (f k)‖ / 2, hc, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ)) * ‖P‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, zero_mul] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop).mul_const ‖P‖)
  filter_upwards [eventually_gt_atTop k, ht.eventually (gt_mem_nhds hc)] with n hn hsmall
  let w (j : ℕ) := Real.exp (-(n : ℝ) * j)
  let u (j : ℕ) := (w j : ℂ) • P (f j)
  let s := (Finset.range n).erase k
  have hw (j : ℕ) : 0 < w j := Real.exp_pos _
  have hu (j : ℕ) : ‖u j‖ = w j * ‖P (f j)‖ := by
    rw [show u j = (w j : ℂ) • P (f j) by rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hw j).le]
  have htail (j : ℕ) (hj : j ∈ s) :
      ‖u j‖ ≤ w k * Real.exp (-(n : ℝ)) * ‖P‖ := by
    rw [hu]
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · have hz : P (f j) = 0 := not_ne_iff.mp (Nat.find_min hp hlt)
      rw [hz, norm_zero, mul_zero]
      exact mul_nonneg (mul_pos (hw k) (Real.exp_pos _)).le (norm_nonneg _)
    · have hjk : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      have hle : w j ≤ w k * Real.exp (-(n : ℝ)) := by
        unfold w
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hjk (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul hle ((P.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hf j))) (norm_nonneg _)
          (mul_pos (hw k) (Real.exp_pos _)).le
  have hsum : ‖∑ j ∈ s, u j‖ ≤ ‖P (f k)‖ / 2 * w k := by
    have hcard : s.card ≤ n := Finset.card_erase_le.trans (Finset.card_range n).le
    calc
      _ ≤ ∑ j ∈ s, ‖u j‖ := norm_sum_le _ _
      _ ≤ s.card • (w k * Real.exp (-(n : ℝ)) * ‖P‖) :=
        Finset.sum_le_card_nsmul _ _ _ htail
      _ ≤ (n : ℝ) * (w k * Real.exp (-(n : ℝ)) * ‖P‖) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (mul_nonneg (mul_pos (hw k) (Real.exp_pos _)).le (norm_nonneg _))
      _ = ((n : ℝ) * Real.exp (-(n : ℝ)) * ‖P‖) * w k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (hw k).le
  have heq : P (∑ j ∈ Finset.range n, (Real.exp (-(n : ℝ) * j) : ℂ) • f j) = u k + ∑ j ∈ s, u j := by
    simp only [map_sum, map_smul]
    exact (Finset.add_sum_erase (Finset.range n) u (Finset.mem_range.mpr hn)).symm
  rw [heq]
  refine le_trans ?_ (norm_sub_le_norm_add (u k) (∑ j ∈ s, u j))
  rw [hu]
  change ‖P (f k)‖ / 2 * w k ≤ _
  linarith only [hsum]

end

/-- A fixed exponential loss in the coefficient cannot cancel quadratic exponential growth. -/
theorem quadratic_dominates (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (c * Real.exp (-(n : ℝ) * k)) ^ 2 *
      Real.exp ((n : ℝ)^2 * a)) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => -(n : ℝ) * k + -(n : ℝ) * k + (n : ℝ)^2 * a)
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hcast
    filter_upwards [hcast.eventually (eventually_ge_atTop ((1 + 2 * (k : ℝ)) / a))] with n hn
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hn)
      (show 0 ≤ (n : ℝ) by positivity)
    linarith only [hmul]
  refine ((Real.tendsto_exp_atTop.comp hdom).const_mul_atTop (pow_pos hc 2)).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Real.exp_add]
  ring

variable {H : HilbertSpace} {L : FieldLabels}

lemma ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis

lemma positive_meas : MeasurableSet {p : Spacetime | 0 < time p} :=
  measurableSet_lt measurable_const ct.measurable

lemma band_meas (b : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
  positive_meas.inter (measurableSet_lt ct.measurable measurable_const)

lemma diagonal_norm (E : EnergyMomentumMeasure H) (v : H.carrier)
    {s : Set Spacetime} (hs : MeasurableSet s) :
    (E.diagonal v).real s = ‖E.projection s v‖ ^ 2 := by
  have hi := ContinuousLinearMap.adjoint_inner_left (E.projection s) (E.projection s v) v
  have hi' := DFunLike.congr_fun (E.intersection hs hs) v
  rw [inter_self, ContinuousLinearMap.comp_apply] at hi'
  rw [E.selfAdjoint hs, hi', ← E.diagonalIdentity hs, inner_self_eq_norm_sq_to_K] at hi
  exact Complex.ofReal_injective (hi.symm.trans (Complex.ofReal_pow _ _).symm)

lemma boundedWord_le (T : WightmanTheory H L) (w : List (L.carrier × TestFunction)) :
    ‖(let x := (T.fields.vector w).1; ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x)‖ ≤ 1 := by
  dsimp only
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  linarith

lemma word_witness (T : WightmanTheory H L) (h : T.W1)
    (P : H.Operator) (hp : P ≠ 0) :
    ∃ w : List (L.carrier × TestFunction), P ((let x := (T.fields.vector w).1; ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x)) ≠ 0 := by
  by_contra! h0
  have hk : T.fields.domain ≤ LinearMap.ker P.toLinearMap := by
    rw [h.domain.cyclicVacuum, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hw := h0 w
    dsimp only at hw
    rw [map_smul, smul_eq_zero] at hw
    exact hw.resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hs := closure_minimal (show (T.fields.domain : Set H.carrier) ⊆
    (LinearMap.ker P.toLinearMap : Set H.carrier) from hk) P.isClosed_ker
  exact hp (ContinuousLinearMap.ext fun x => hs (h.domain.denseDomain x))

lemma weight_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (b t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun p => Real.exp (t * (b - time p))) {p | 0 < time p} μ := by
  have hc : Continuous (fun p => Real.exp (t * (b - time p))) :=
    (continuous_const.mul (continuous_const.sub ct)).rexp
  apply (integrable_const (Real.exp (t * b))).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) positive_meas] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (le_of_lt hp)) ht)

lemma weighted_lower (μ : Measure Spacetime) [IsFiniteMeasure μ] (a b t : ℝ) (ht : 0 ≤ t) :
    μ.real {p | 0 < time p ∧ time p < a} * Real.exp (t * (b - a)) ≤ (∫ p in {p | 0 < time p}, Real.exp (t * (b - time p)) ∂μ) := by
  have hsub : {p : Spacetime | 0 < time p ∧ time p < a} ⊆ {p | 0 < time p} := fun _ hp => hp.1
  have hi := weight_integrable μ b t ht
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrableOn_const) (hi.mono_set hsub) (band_meas a) ?_)
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hp => hsub hp))
  intro p hp
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hp.2.le b) ht)

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H2 := by
  intro h1 h2 g C o T hn hg hc ho ht hf hs
  have hi := h1 g C o T hn hg hc ho ht hf hs
  have hseq := h2 g C o T hn hg hc ho ht hf hs
  by_contra! hno
  have hall (n : ℕ) := word_witness T.theory ht.reconstruction.wightman.w1 _ (hno n)
  choose w hw using hall
  let f (i : ℕ) : T.H.carrier :=
    let x := (T.theory.fields.vector (w i)).1
    ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x
  have hnorm (i : ℕ) : ‖f i‖ ≤ 1 := boundedWord_le T.theory (w i)
  let V (n : ℕ) : T.H.carrier :=
    ∑ i ∈ Finset.range n, (Real.exp (-(n : ℝ) * i) : ℂ) • f i
  let E := T.theory.energyMomentum
  let L (x : T.H.carrier) (t : ℝ) :=
    ∫ p in {p | 0 < time p}, Real.exp (t * (0 - time p)) ∂E.diagonal x
  obtain ⟨j, r, K, hr, hK, hcmp⟩ := hseq w
  obtain ⟨b, M, hb, hfix⟩ := hi (w j)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (mul_pos hb hr)
  let a := 1 / ((m : ℝ) + 1)
  let S := {p : Spacetime | 0 < time p ∧ time p < a}
  obtain ⟨k, c, hc', hl⟩ := eventual_lower f hnorm (E.projection S) ⟨m, hw m⟩
  have hdiv := quadratic_dominates (b*r-a) c (sub_pos.mpr hm) hc' k
  obtain ⟨n, hcmp', hlow, hbig⟩ :=
    (hcmp.and_eventually (hl.and (hdiv.eventually (eventually_gt_atTop (K*M))))).exists
  let t := (n : ℝ)^2
  have hup : L (V n) t ≤ K * (M * Real.exp (-(b*(r*t)))) :=
    hcmp'.trans (mul_le_mul_of_nonneg_left
      (hfix (r*t) (mul_nonneg hr.le (sq_nonneg _))) hK)
  have hbound : (E.diagonal (V n)).real S * Real.exp (t * (0 - a)) ≤ L (V n) t :=
    weighted_lower _ a 0 t (sq_nonneg _)
  rw [diagonal_norm E (V n) (band_meas a)] at hbound
  have he : (c * Real.exp (-(n : ℝ) * k)) ^ 2 * Real.exp (t * (0 - a)) ≤
      K * (M * Real.exp (-(b*(r*t)))) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow 2)
      (Real.exp_pos _).le).trans (hbound.trans hup)
  apply hbig.not_ge
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(b*(r*t))))
  rw [mul_assoc, ← Real.exp_add, mul_assoc K, show (n : ℝ)^2 * (b*r-a) + -(b*(r*t)) =
    t * (0 - a) by dsimp [t]; ring]
  exact he

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3
