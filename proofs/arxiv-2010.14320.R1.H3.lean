import OMAReductions.R_arxiv_2010_14320_R1
import Mathlib
open MeasureTheory Filter Finset Metric
open scoped ENNReal Topology

private theorem covers (μ : Measure ℂ) [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 < a) :
    ∃ (S : Finset ℂ) (r : ℝ), 0 < r ∧ ∀ x : ℂ, μ (ball x r \ ↑S) ≤ ENNReal.ofReal a := by
  classical
  have hp := (ENNReal.ofReal_pos.mpr ha).ne'
  obtain ⟨K, _, hk, hm⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ _) hp
  choose U hu ho _ hs using fun x : ℂ =>
    (measurableSet_singleton x).exists_isOpen_sdiff_lt (measure_ne_top μ _) hp
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x (Set.mem_singleton x)⟩)
  have hc : K ⊆ ⋃ j : ↥S, U j := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hS hx)
    obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,h⟩,hh⟩
  obtain ⟨d,hd,hb⟩ := lebesgue_number_lemma_of_metric hk (fun j : ↥S => ho j) hc
  refine ⟨S,d/2,by positivity,?_⟩
  intro x
  by_cases hh : ∃ y ∈ K, y ∈ ball x (d/2)
  · obtain ⟨y,hy,hxy⟩ := hh
    obtain ⟨j,hj⟩ := hb y hy
    refine le_trans (measure_mono ?_) (hs j).le
    rintro u ⟨hux,hn⟩
    refine ⟨hj ?_,?_⟩
    · rw [mem_ball] at hux hxy ⊢
      linarith [dist_triangle u x y, dist_comm x y]
    · rintro rfl
      exact hn j.property
  · refine le_trans (measure_mono ?_) hm.le
    exact fun u h => ⟨Set.mem_univ _, fun hu => hh ⟨u,hu,h.1⟩⟩

private theorem refresh (μ : Measure ℂ) [IsProbabilityMeasure μ] (i : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    MeasurePreserving (fun p : (ℕ → ℂ) × ℂ => Function.update p.1 i p.2) (P.prod μ) P := by
  classical
  intro P
  have hm : Measurable (fun p : (ℕ → ℂ) × ℂ => Function.update p.1 i p.2) :=
    measurable_update' (X := fun _ : ℕ => ℂ)
  refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun j _ => ht j))]
  have eq : (fun p : (ℕ → ℂ) × ℂ => Function.update p.1 i p.2) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.erase i)) t ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext p
    constructor
    · intro h
      constructor
      · intro j hj
        obtain ⟨hne,hin⟩ := mem_erase.mp hj
        simpa [Function.update_of_ne hne] using h j hin
      · split
        · rename_i hi
          simpa using h i hi
        · trivial
    · rintro ⟨ha,hb⟩ j hj
      by_cases h : j = i
      · subst j
        simpa [show i ∈ s from hj] using hb
      · simp only [Function.update_of_ne h]
        exact ha j (mem_erase.mpr ⟨h,hj⟩)
  rw [eq,Measure.prod_prod]
  unfold P
  rw [Measure.infinitePi_pi _ (fun j _ => ht j)]
  split
  · rename_i hi
    exact prod_erase_mul _ _ hi
  · rename_i hi
    simp [erase_eq_of_notMem hi]

private theorem countHits (μ : Measure ℂ) [IsProbabilityMeasure μ] (S : Finset ℂ)
    (a r b : ℝ) (ha : 0 < a) (hr : b ≤ r)
    (hc : ∀ x : ℂ, μ (ball x r \ ↑S) ≤ ENNReal.ofReal a)
    (n : ℕ) (c : ℕ → (ℕ → ℂ) → ℂ) (mc : ∀ i, Measurable (c i)) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let E := fun i : ℕ => {z : ℕ → ℂ |
      dist (z i) (c i (Function.update z i 0)) < b ∧ z i ∉ S}
    let Y := fun z : ℕ → ℂ => ∑ i ∈ range n, (E i).indicator (1 : (ℕ → ℂ) → ℝ) z
    Integrable Y P ∧ ∀ t : ℝ, t * P.real {z | t ≤ Y z} ≤ n * a := by
  classical
  intro P E Y
  have me (i) : MeasurableSet (E i) := by
    exact (measurableSet_lt ((measurable_pi_apply i).dist
      ((mc i).comp measurable_update_left)) measurable_const).inter
        (S.measurableSet.compl.preimage (measurable_pi_apply i))
  have small (i : ℕ) : P.real (E i) ≤ a := by
    have low : P (E i) ≤ ENNReal.ofReal a := by
      have hp := refresh μ i
      change MeasurePreserving _ (P.prod μ) P at hp
      rw [← hp.measure_preimage (me i).nullMeasurableSet, Measure.prod_apply
        ((me i).preimage hp.measurable)]
      refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal a) ?_) (by simp [P])
      intro z
      refine le_trans (measure_mono ?_) (hc (c i (Function.update z i 0)))
      intro u hu
      change dist (Function.update z i u i) (c i (Function.update (Function.update z i u) i 0))
        < b ∧ Function.update z i u i ∉ S at hu
      simp only [Function.update_self,Function.update_idem] at hu
      exact ⟨hu.1.trans_le hr,hu.2⟩
    exact (ENNReal.toReal_le_of_le_ofReal ha.le low)
  have integ (i : ℕ) : Integrable ((E i).indicator (1 : (ℕ → ℂ) → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator (me i)
  have hi : Integrable Y P := integrable_finsetSum _ fun i _ => integ i
  refine ⟨hi,fun t => (mul_meas_ge_le_integral_of_nonneg ?_ hi t).trans ?_⟩
  · filter_upwards with z
    exact sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · unfold Y
    rw [integral_finsetSum _ fun i _ => integ i]
    simp_rw [fun i => integral_indicator_one (μ := P) (me i)]
    simpa using sum_le_sum (s := range n) fun i _ => small i

theorem OMA.solution : OMA.R_arxiv_2010_14320_R1.H3 := by
  classical
  intro μ hμ c mc δ hδ
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := fun n : ℕ => {z : ℕ → ℂ |
    δ*n ≤ (((range n).filter (fun i =>
      dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹)).image z).card}
  change Tendsto (fun n => P (A n)) atTop (𝓝 0)
  rw [← ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top P (A n)),Metric.tendsto_nhds]
  intro ε hε
  let a := ε*δ/4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨S,r,hr,hc⟩ := covers μ a ha
  have hl : Tendsto (fun n : ℕ => (n+1:ℝ)⁻¹) atTop (𝓝 0) :=
    by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hl.eventually (gt_mem_nhds hr),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2*S.card/δ))] with n hn hs
  have sn := (div_lt_iff₀ hδ).mp hs
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hs
  let E := fun i : ℕ => {z : ℕ → ℂ |
    dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹ ∧ z i ∉ S}
  let Y := fun z : ℕ → ℂ => ∑ i ∈ range n, (E i).indicator (1 : (ℕ → ℂ) → ℝ) z
  have sub : A n ⊆ {z | δ*n/2 ≤ Y z} := by
    intro z hz
    let T := (range n).filter fun i => dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹
    let V := (range n).filter fun i => z ∈ E i
    have hu : T.image z ⊆ S ∪ V.image z := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      by_cases h : z i ∈ S
      · exact mem_union_left _ h
      · obtain ⟨hin,hd⟩ := mem_filter.mp hi
        exact mem_union_right _ (mem_image_of_mem z (mem_filter.mpr ⟨hin,hd,h⟩))
    have hh := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    have he : Y z = (V.card:ℝ) := by
      calc
        Y z = ∑ _i ∈ V, (1:ℝ) := by
          unfold Y V
          rw [Finset.sum_filter]
          apply sum_congr rfl
          intro i _
          by_cases h : z ∈ E i <;> simp [h]
        _ = _ := by simp
    change δ*n ≤ ((T.image z).card:ℝ) at hz
    change δ*n/2 ≤ Y z
    rw [he]
    have ht : ((T.image z).card:ℝ) ≤ S.card + (V.card:ℝ) := by exact_mod_cast hh
    linarith
  have hlim := (countHits μ S a r _ ha (le_of_lt hn) hc n (c n) (mc n)).2 (δ*n/2)
  change δ*n/2 * P.real {z | δ*n/2 ≤ Y z} ≤ n*a at hlim
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  apply lt_of_le_of_lt (measureReal_mono sub)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ δ*(n:ℝ)/2)
  exact lt_of_le_of_lt hlim (by unfold a; nlinarith [mul_pos (mul_pos hε hδ) np])
