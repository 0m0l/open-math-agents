import OMAReductions.R_oeis_a222071_R1

-- Credit: @nixhound
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PackingAverage

/-- Integrate the cube count over translations and bound it by its maximum on an enlarged ball. -/
lemma window (L r : ℝ) (hL : 0 < L)
    (F : Finset (EuclideanSpace ℝ (Fin 7)))
    (hF : (F : Set _) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 7)) (r+1)) :
    ∃ G ⊆ F, ∃ a : EuclideanSpace ℝ (Fin 7),
      (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i+L)) ∧
        (F.card : ℝ) * L^7 ≤
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) (r+2+7*L))).toReal * G.card := by
  classical
  let E := EuclideanSpace ℝ (Fin 7)
  let Q (x : E) : Set E := WithLp.ofLp ⁻¹' Set.Icc (fun i => x i-L) (fun i => x i)
  have qm (x : E) : MeasurableSet (Q x) :=
    (PiLp.volume_preserving_ofLp (Fin 7)).measurable measurableSet_Icc
  have qvol (x : E) : volume (Q x) = (ENNReal.ofReal L)^7 := by
    dsimp only [Q]
    rw [(PiLp.volume_preserving_ofLp (Fin 7)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp
  have memQ (x a : E) : a ∈ Q x ↔ ∀ i, x i ∈ Icc (a i) (a i + L) := by
    change ((∀ i, x i-L ≤ a i) ∧ (∀ i, a i ≤ x i)) ↔ _
    constructor
    · rintro ⟨hl,hu⟩ i
      exact ⟨hu i, by linarith [hl i]⟩
    · intro h
      exact ⟨fun i => by linarith [(h i).2], fun i => (h i).1⟩
  let choices := F.powerset.filter (fun G => ∃ a : E, ∀ x ∈ G, a ∈ Q x)
  have ne : choices.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    0, by simp⟩⟩
  obtain ⟨G,hG,hmax⟩ := choices.exists_max_image Finset.card ne
  obtain ⟨hGF,a,ha⟩ := Finset.mem_filter.mp hG
  refine ⟨G,Finset.mem_powerset.mp hGF,a,fun x hx => (memQ x a).mp (ha x hx),?_⟩
  let W := Metric.ball (0 : E) (r+2+7*L)
  have sub (x : E) (hx : x ∈ F) : Q x ⊆ W := by
    intro t ht
    have hc := (memQ x t).mp ht
    have distle : ‖t-x‖ ≤ 7*L := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc (∑ i, ‖(t-x).ofLp i‖ ^ 2) ≤ ∑ _i : Fin 7, L^2 := by
             apply Finset.sum_le_sum
             intro i _
             change |t i-x i|^2 ≤ L^2
             rw [sq_abs]
             nlinarith [(hc i).1, (hc i).2, mul_nonneg (sub_nonneg.mpr (hc i).1)
               (show 0 ≤ L-(x i-t i) by linarith [(hc i).2])]
           _ ≤ _ := by simp; nlinarith [sq_nonneg L]
    have hn := Metric.mem_closedBall.mp (hF hx)
    rw [dist_zero_right] at hn
    change dist t 0 < _
    rw [dist_zero_right]
    have htriangle : ‖t‖ ≤ ‖t-x‖+‖x‖ := by simpa using norm_add_le (t-x) x
    linarith
  let f (x : E) := (Q x).indicator (fun _ => (1 : ENNReal))
  have point (t : E) :
      ∑ x ∈ F, f x t ≤ W.indicator (fun _ => (G.card : ENNReal)) t := by
    by_cases ht : t ∈ W
    · rw [indicator_of_mem ht]
      let T := F.filter (fun x => t ∈ Q x)
      have hT : T ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        t,fun x hx => (Finset.mem_filter.mp hx).2⟩
      have count : (T.card : ENNReal) = ∑ x ∈ F, f x t := by
        simp only [T,Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, f, indicator_apply]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : t ∈ Q x <;> simp [hx]
      rw [← count]
      exact_mod_cast hmax T hT
    · rw [indicator_of_notMem ht]
      exact le_of_eq (Finset.sum_eq_zero (fun x hx => indicator_of_notMem (fun h => ht (sub x hx h)) _))
  have iq (x : E) : ∫⁻ t, f x t = (ENNReal.ofReal L)^7 := by
    simp [f,lintegral_indicator (qm x),qvol]
  have hi := lintegral_mono (μ := (volume : Measure E)) point
  rw [lintegral_finsetSum F (fun x _ => measurable_const.indicator (qm x)),
    lintegral_indicator measurableSet_ball] at hi
  change (∑ x ∈ F, ∫⁻ t, f x t) ≤ _ at hi
  simp only [iq,Finset.sum_const, nsmul_eq_mul,lintegral_const, Measure.restrict_apply_univ] at hi
  have bound := ENNReal.toReal_mono (by finiteness : (G.card : ENNReal)*volume W ≠ ⊤) hi
  simpa [ENNReal.toReal_ofReal hL.le, mul_comm, W] using bound

theorem average (L η : ℝ) (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ F : Finset (EuclideanSpace ℝ (Fin 7)),
    (F : Set _) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 7)) (r + 1) →
    ∃ G ⊆ F, ∃ a : EuclideanSpace ℝ (Fin 7),
      (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i + L)) ∧
      (F.card : ℝ) * L ^ 7 ≤
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal + η) *
          r ^ 7 * (G.card : ℝ) := by
  let V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal
  have ht : Tendsto (fun r : ℝ => 1+(2+7*L)/r) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have limit : Tendsto (fun r : ℝ => (1+(2+7*L)/r)^7*V) atTop (𝓝 V) := by
    simpa using (ht.pow 7).mul_const V
  filter_upwards [limit.eventually_lt_const (show V < V+η by linarith), eventually_gt_atTop (0:ℝ)]
    with r hbound hr
  intro F hF
  obtain ⟨G,hG,a,ha,hcount⟩ := window L r hL F hF
  refine ⟨G,hG,a,ha,hcount.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [Measure.addHaar_ball_of_pos volume 0 (by positivity), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have he : (r+2+7*L)^7 * V = ((1+(2+7*L)/r)^7*V)*r^7 := by
    field_simp
    ring
  exact he.le.trans (mul_le_mul_of_nonneg_right hbound.le (by positivity))

end PackingAverage

theorem OMA.solution : OMA.R_oeis_a222071_R1.H2 := PackingAverage.average
