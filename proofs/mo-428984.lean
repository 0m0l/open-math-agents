import OMAStatements.S_mo_428984

open Filter MeasureTheory Set OMA.S_mo_428984
open scoped InnerProductSpace Topology

namespace HeatAux

lemma bound {f g : ℝ → ℝ} {a b r : ℝ} (hr : 0 ≤ r)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (g t - a * f t) t)
    (hg : ∀ t ≥ r, g t ≤ a * b) {t : ℝ} (ht : r ≤ t) :
    f t - b ≤ Real.exp (-a * t) * (Real.exp (a * r) * (f r - b)) := by
  have hm : AntitoneOn (fun x => Real.exp (a * x) * (f x - b)) (Ici r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici r)
      (ContinuousOn.mul (by fun_prop) ((hc.mono (Ici_subset_Ici.mpr hr)).sub continuousOn_const))
      (f' := fun x => Real.exp (a * x) * (g x - a * b)) ?_ ?_
    · rw [interior_Ici]
      intro x hx
      have h := (((hasDerivAt_id' x).const_mul a).exp).mul
        ((hd x (hr.trans_lt hx)).sub_const b)
      convert h.hasDerivWithinAt using 1 <;> try rfl
      ring
    · rw [interior_Ici]
      exact fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hg x (le_of_lt hx)))
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hm (mem_Ici.mpr le_rfl) ht ht

lemma exactODE {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (a * b - a * f t) t) {t : ℝ} (ht : 0 ≤ t) :
    f t - b = Real.exp (-a * t) * (f 0 - b) := by
  have h := bound (g := fun _ => a*b) (b := b) le_rfl hc hd (fun _ _ => le_rfl) ht
  have k := bound (g := fun _ => a*(-b)) (a := a) (b := -b) le_rfl hc.neg
    (by
      intro x hx
      convert (hd x hx).neg using 1 <;> try rfl
      simp only [Pi.neg_apply]
      ring) (fun _ _ => le_rfl) ht
  simp only [mul_zero, Real.exp_zero, one_mul, Pi.neg_apply] at h k
  exact le_antisymm h (by linarith)

lemma upper {f g : ℝ → ℝ} {a L : ℝ} (ha : 0 < a) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (g t - a * f t) t)
    (hg : Tendsto g atTop (𝓝 (a * L))) (c : ℝ) (hl : L < c) :
    ∀ᶠ t in atTop, f t < c := by
  obtain ⟨b, hb, hbc⟩ := exists_between hl
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0 : ℝ)).and (hg.eventually (gt_mem_nhds (mul_lt_mul_of_pos_left hb ha))))
  have he : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  filter_upwards [eventually_ge_atTop r,
    (he.mul_const (Real.exp (a*r) * (f r - b))).eventually
      (gt_mem_nhds (show 0 * (Real.exp (a*r) * (f r - b)) < c-b by linarith))] with t ht ht'
  exact sub_lt_sub_iff_right b |>.mp
    ((bound (hr r le_rfl).1 hc hd (fun x hx => (hr x hx).2.le) ht).trans_lt ht')

lemma limitODE {f g : ℝ → ℝ} {a L : ℝ} (ha : 0 < a) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (g t - a * f t) t)
    (hg : Tendsto g atTop (𝓝 (a * L))) : Tendsto f atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨?_, upper ha hc hd hg⟩
  intro c h
  have k := upper (g := -g) (L := -L) ha hc.neg
    (by
      intro x hx
      convert (hd x hx).neg using 1 <;> try rfl
      simp only [Pi.neg_apply]
      ring) (by rw [mul_neg]; exact hg.neg) (-c) (neg_lt_neg h)
  simpa using k

lemma emb (K : ConvexBody E) (h : (interior (K : Set E)).Nonempty) :
    ∃ e : Sphere → E, Topology.IsEmbedding e ∧ range e = frontier (K : Set E) := by
  obtain ⟨e, _, _, he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    K.convex h K.isCompact.isBounded
  refine ⟨e.symm ∘ Subtype.val, e.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  rw [range_comp, Subtype.range_val]
  change e.symm '' Metric.sphere (0 : E) 1 = _
  rw [← he]
  exact e.symm_image_image _

lemma pos (ν : Measure Sphere) [IsFiniteMeasure ν] (v : E) :
    0 < moment ν 2 v ↔ 0 < ν {x | ⟪v, (x : E)⟫_ℝ ≠ 0} := by
  have hc : Continuous (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ 2) := by fun_prop
  unfold moment
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [Function.support]

variable {μ : ℝ → Measure Sphere} (H : HeatFlow μ)
include H

lemma cont (n : ℕ) (v : E) :
    ContinuousOn (fun t => moment (μ t) n v) (Ici 0) :=
  H.continuous _ (by fun_prop)

lemma zero (v : E) {t : ℝ} (ht : 0 ≤ t) : moment (μ t) 0 v = (μ 0).real univ := by
  have h := exactODE (a := 0) (b := 0) (cont H 0 v)
    (by intro x hx; simpa using H.equation 0 v x hx) ht
  simpa [moment] using h

lemma one (v : E) {t : ℝ} (ht : 0 ≤ t) :
    moment (μ t) 1 v = Real.exp (-2*t) * moment (μ 0) 1 v := by
  have h := exactODE (a := 2) (b := 0) (cont H 1 v)
    (by intro x hx; norm_num; simpa [one_add_one_eq_two] using H.equation 1 v x hx) ht
  simpa using h

lemma two (v : E) {t : ℝ} (ht : 0 ≤ t) :
    moment (μ t) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3 =
      Real.exp (-6 * t) * (moment (μ 0) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3) := by
  apply exactODE (cont H 2 v) _ ht
  intro x hx
  have h := H.equation 2 v x hx
  rw [Nat.sub_self, zero H v hx.le] at h
  convert h using 1 <;> try rfl
  norm_num
  ring

lemma limits (n : ℕ) (v : E) :
    Tendsto (fun t => moment (μ t) n v) atTop (𝓝 (roundMoment ((μ 0).real univ) v n)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [roundMoment]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono
      (fun t ht => (zero H v ht).symm))
  | one =>
    rw [roundMoment]
    have he : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa only [zero_mul] using (he.mul_const (moment (μ 0) 1 v)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => (one H v ht).symm))
  | more n ih _ =>
    rw [roundMoment]
    refine limitODE (a := ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) + 1))
      (g := fun t => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * ‖v‖ ^ 2 *
        moment (μ t) n v) (by positivity) (cont H _ v) (H.equation (n+2) v) ?_
    convert ih.const_mul (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * ‖v‖ ^ 2) using 2
    push_cast
    field_simp
    ring

end HeatAux

open HeatAux

theorem OMA.solution : type_of% @OMA.S_mo_428984.main := by
  intro M μ H K₀ h₀
  haveI : IsFiniteMeasure (μ 0) := H.finite 0 le_rfl
  have init := (M.characterization (μ 0) inferInstance).mp ⟨K₀, h₀⟩
  have ex (t : ℝ) (ht : 0 ≤ t) : ∃ K : ConvexBody E, Realizes K (μ t) := by
    haveI := H.finite t ht
    apply (M.characterization _ this).mpr
    constructor
    · intro v
      rw [one H v ht, init.1, mul_zero]
    · intro v hv
      apply (pos (μ t) v).mp
      have hp := (pos (μ 0) v).mpr (init.2 v hv)
      have he := Real.exp_le_one_iff.mpr (show -6 * t ≤ 0 by linarith)
      have hq : 0 ≤ (1 - Real.exp (-6*t)) * (‖v‖ ^ 2 * (μ 0).real univ / 3) :=
        mul_nonneg (sub_nonneg.mpr he) (by positivity)
      linarith [two H v ht, mul_pos (Real.exp_pos (-6*t)) hp]
  let K := fun t : ℝ => if ht : 0 < t then (ex t ht.le).choose else K₀
  have hk (t : ℝ) (ht : 0 ≤ t) : Realizes (K t) (μ t) := by
    rcases ht.eq_or_lt with h | h
    · subst t
      simpa [K] using h₀
    · simpa [K, h] using (ex t h.le).choose_spec
  refine ⟨K, by simp [K], hk, fun t ht => emb _ (hk t ht).1,
    fun t ht L hl => M.uniqueness _ _ _ (H.finite t ht) (hk t ht) hl,
    ?_, ?_, fun t ht v => two H v ht, limits H⟩
  · intro f hf N hN
    apply (H.continuous f hf).congr
    intro t ht
    dsimp only
    rw [← (hN t ht).2, integral_map (hN t ht).1.aemeasurable hf.aestronglyMeasurable]
  · intro t ht
    haveI := H.finite t ht
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ t) univ)
      (measure_ne_top (μ 0) univ)).mp
    simpa [moment, Measure.real] using zero H (0 : E) ht
