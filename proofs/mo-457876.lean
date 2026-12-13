import OMAStatements.S_mo_457876

open OMA.S_mo_457876
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MO457876

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [AddCommGroup X]
variable {γ : T → X} {A B : Set X}

omit [MeasurableSpace X] [MeasurableSpace T] in
private theorem edges_mono {C D : Set X} (hAC : A ⊆ C) (hBD : B ⊆ D) :
    edges γ A B ⊆ edges γ C D :=
  fun _ hp => ⟨hAC hp.1, hBD hp.2⟩

omit [MeasurableSpace X] in
private theorem degree_mono (ν : Measure T) (γ : T → X) (hAB : A ⊆ B) (x : X) :
    degree ν γ A x ≤ degree ν γ B x :=
  measure_mono fun _ ht => hAB ht

private def trim (ν : Measure T) (γ : T → X) (a : ℝ≥0∞) (A B : Set X) : Set X :=
  A ∩ {x | a ≤ degree ν γ B x}

section Measurability

variable [MeasurableAdd₂ X]

private theorem edges_meas (hg : Measurable γ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet (edges γ A B) :=
  (ha.preimage measurable_fst).inter (hb.preimage (measurable_fst.add (hg.comp measurable_snd)))

variable (ν : Measure T) [IsFiniteMeasure ν]

private theorem trim_meas (hg : Measurable γ) (a : ℝ≥0∞)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet (trim ν γ a A B) := by
  have hm : Measurable (degree ν γ B) := by
    have hs : MeasurableSet {p : X × T | p.1 + γ p.2 ∈ B} :=
      hb.preimage (measurable_fst.add (hg.comp measurable_snd))
    exact measurable_measure_prodMk_left hs
  exact ha.inter (measurableSet_le measurable_const hm)

private theorem dual [MeasurableNeg X] (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant]
    (hg : Measurable γ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    mass μ ν γ A B = mass μ ν (-γ) B A := by
  unfold mass
  rw [Measure.prod_apply_symm (edges_meas hg ha hb),
    Measure.prod_apply_symm (edges_meas hg.neg hb ha)]
  refine lintegral_congr fun t => ?_
  rw [← measure_preimage_add_right μ (γ t) ((fun x => (x, t)) ⁻¹' edges (-γ) B A)]
  congr 1
  ext x
  simp [edges, and_comm]

/-- Cost of one pruning step in just one direction. -/
private theorem cost (μ : Measure X) (hg : Measurable γ) (a : ℝ≥0∞)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    mass μ ν γ A B ≤ mass μ ν γ (trim ν γ a A B) B + a * μ (A \ trim ν γ a A B) := by
  let C := trim ν γ a A B
  have hc : MeasurableSet C := trim_meas ν hg a ha hb
  have hU : edges γ A B ⊆ edges γ C B ∪ edges γ (A \ C) B := by
    intro p hp
    by_cases h : p.1 ∈ C
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr ⟨⟨hp.1, h⟩, hp.2⟩
  refine (measure_mono hU).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [Measure.prod_apply (edges_meas hg (ha.diff hc) hb), ← setLIntegral_const,
    ← lintegral_indicator (ha.diff hc)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ A \ C
  · rw [indicator_of_mem hx]
    have hlt : degree ν γ B x < a := lt_of_not_ge (fun h => hx.2 ⟨hx.1, h⟩)
    exact (measure_mono (fun _ ht => ht.2)).trans hlt.le
  · rw [indicator_of_notMem hx]
    have hz : Prod.mk x ⁻¹' edges γ (A \ C) B = ∅ := by
      ext t
      simp [edges, show ¬ (x ∈ A ∧ x ∉ C) from hx]
    rw [hz, measure_empty]

end Measurability

private def levels (ν : Measure T) (γ : T → X) (a b : ℝ≥0∞) (E F : Set X) :
    ℕ → Set X × Set X
  | 0 => (E, F)
  | n + 1 =>
    let u := levels ν γ a b E F n
    let C := trim ν γ a u.1 u.2
    (C, trim ν (-γ) b u.2 C)

omit [AddCommGroup X] in
private theorem splitLoss (μ : Measure X) {E : Set X} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hae : A ⊆ E) (hba : B ⊆ A) :
    μ (E \ B) = μ (E \ A) + μ (A \ B) := by
  have hu : E \ B = (E \ A) ∪ (A \ B) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ A
      · exact Or.inr ⟨h, hx.2⟩
      · exact Or.inl ⟨hx.1, h⟩
    · rintro (h | h)
      · exact ⟨h.1, fun hx => h.2 (hba hx)⟩
      · exact ⟨hae h.1, h.2⟩
  rw [hu]
  exact measure_union (disjoint_left.mpr fun _ hx hy => hx.2 hy.1) (ha.diff hb)

section Iteration

variable [MeasurableAdd₂ X] [MeasurableNeg X] (μ : Measure X) [SFinite μ]
    [μ.IsAddRightInvariant] (ν : Measure T) [IsFiniteMeasure ν]

private theorem pairCost (hg : Measurable γ) (a b : ℝ≥0∞)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    let C := trim ν γ a A B
    let D := trim ν (-γ) b B C
    mass μ ν γ A B ≤ mass μ ν γ C D + (a * μ (A \ C) + b * μ (B \ D)) := by
  intro C D
  have hc : MeasurableSet C := trim_meas ν hg a ha hb
  have hd : MeasurableSet D := trim_meas ν hg.neg b hb hc
  refine (cost ν μ hg a ha hb).trans ?_
  rw [dual ν μ hg hc hb, dual ν μ hg hc hd, ← add_assoc, add_right_comm]
  exact add_le_add (cost ν μ hg.neg b hb hc) le_rfl

/-- At any depth the total loss is charged only to the points already removed. -/
private theorem cumulative (hg : Measurable γ) (a b : ℝ≥0∞) (U V : ℕ → Set X)
    (hu : Antitone U) (hv : Antitone V)
    (hm : ∀ n, MeasurableSet (U n) ∧ MeasurableSet (V n))
    (hs : ∀ n, U (n+1) = trim ν γ a (U n) (V n))
    (ht : ∀ n, V (n+1) = trim ν (-γ) b (V n) (U (n+1))) (n : ℕ) :
    mass μ ν γ (U 0) (V 0) ≤
      mass μ ν γ (U n) (V n) + (a * μ (U 0 \ U n) + b * μ (V 0 \ V n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : mass μ ν γ (U n) (V n) ≤ mass μ ν γ (U (n+1)) (V (n+1)) +
        (a * μ (U n \ U (n+1)) + b * μ (V n \ V (n+1))) := by
      rw [ht n, hs n]
      exact pairCost μ ν hg a b (hm n).1 (hm n).2
    refine ih.trans ((add_le_add hc le_rfl).trans ?_)
    rw [splitLoss μ (hm n).1 (hm (n+1)).1 (hu (Nat.zero_le n)) (hu (Nat.le_succ n)),
      splitLoss μ (hm n).2 (hm (n+1)).2 (hv (Nat.zero_le n)) (hv (Nat.le_succ n)),
      mul_add, mul_add]
    exact le_of_eq (by ac_rfl)

end Iteration

section PassageToLimit

variable [MeasurableAdd₂ X] (ν : Measure T) [IsFiniteMeasure ν]

private theorem limitDegree (hg : Measurable γ) (U : ℕ → Set X) (hu : Antitone U)
    (hm : ∀ n, MeasurableSet (U n)) (x : X) (a : ℝ≥0∞)
    (hl : ∀ n, a ≤ degree ν γ (U n) x) :
    a ≤ degree ν γ (⋂ n, U n) x := by
  let S (n : ℕ) := {t | x + γ t ∈ U n}
  have hd : Antitone S := fun _ _ hij _ ht => hu hij ht
  have hs (n : ℕ) : MeasurableSet (S n) :=
    (hm n).preimage (measurable_const.add hg)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hs n).nullMeasurableSet)
    hd ⟨0, measure_ne_top ν _⟩
  have he : (⋂ n, S n) = {t | x + γ t ∈ ⋂ n, U n} := by
    ext t
    simp [S]
  rw [he] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hl)

private theorem limitMass (μ : Measure X) (hg : Measurable γ) (U V : ℕ → Set X)
    (hu : Antitone U) (hv : Antitone V)
    (hm : ∀ n, MeasurableSet (U n) ∧ MeasurableSet (V n))
    (hfin : μ (U 0) ≠ ∞) (K : ℝ≥0∞)
    (hl : ∀ n, mass μ ν γ (U 0) (V 0) ≤ mass μ ν γ (U n) (V n) + K) :
    mass μ ν γ (U 0) (V 0) ≤ mass μ ν γ (⋂ n, U n) (⋂ n, V n) + K := by
  let S (n : ℕ) := edges γ (U n) (V n)
  have hd : Antitone S := fun _ _ hij => edges_mono (hu hij) (hv hij)
  have hs (n : ℕ) : MeasurableSet (S n) := edges_meas hg (hm n).1 (hm n).2
  have hf : (μ.prod ν) (S 0) ≠ ∞ := by
    have hi : S 0 ⊆ U 0 ×ˢ (univ : Set T) := fun _ hp => ⟨hp.1, mem_univ _⟩
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono hi) ?_
    rw [Measure.prod_prod]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hfin (measure_ne_top _ _))
  have ht := tendsto_measure_iInter_atTop (μ := μ.prod ν) (fun n => (hs n).nullMeasurableSet)
    hd ⟨0, hf⟩
  have he : (⋂ n, S n) = edges γ (⋂ n, U n) (⋂ n, V n) := by
    ext p
    simp [S, edges, forall_and]
  rw [he] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (ht.add (tendsto_const_nhds (x := K))) (Eventually.of_forall hl)

end PassageToLimit

end MO457876

open MO457876

theorem OMA.solution : type_of% @OMA.S_mo_457876.main := by
  intro X T _ _ _ _ _ μ _ _ ν _ γ hg E F hE hF he hf a b budget
  let U (n : ℕ) := (levels ν γ a b E F n).1
  let V (n : ℕ) := (levels ν γ a b E F n).2
  have hs (n) : U (n+1) = trim ν γ a (U n) (V n) := rfl
  have ht (n) : V (n+1) = trim ν (-γ) b (V n) (U (n+1)) := rfl
  have hu : Antitone U := antitone_nat_of_succ_le fun _ _ hx => hx.1
  have hv : Antitone V := antitone_nat_of_succ_le fun _ _ hx => hx.1
  have hm (n : ℕ) : MeasurableSet (U n) ∧ MeasurableSet (V n) := by
    induction n with
    | zero => exact ⟨hE, hF⟩
    | succ n ih =>
      have h := trim_meas ν hg a ih.1 ih.2
      exact ⟨h, trim_meas ν hg.neg b ih.2 h⟩
  let A := ⋂ n, U n
  let B := ⋂ n, V n
  have hAE : A ⊆ E := iInter_subset U 0
  have hBF : B ⊆ F := iInter_subset V 0
  have keep : mass μ ν γ E F ≤ mass μ ν γ A B + (a * μ E + b * μ F) := by
    apply limitMass ν μ hg U V hu hv hm he
    intro n
    refine (cumulative μ ν hg a b U V hu hv hm hs ht n).trans (add_le_add le_rfl ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (measure_mono sdiff_subset) zero_le)
      (mul_le_mul_of_nonneg_left (measure_mono sdiff_subset) zero_le)
  have hpos : 0 < mass μ ν γ A B := by
    by_contra! hz
    have hzero := le_antisymm hz bot_le
    rw [hzero, zero_add] at keep
    exact (not_lt_of_ge keep) budget
  refine ⟨dual ν μ hg hE hF, A, B, MeasurableSet.iInter (fun n => (hm n).1),
    MeasurableSet.iInter (fun n => (hm n).2), hAE, hBF,
    ne_top_of_le_ne_top he (measure_mono hAE), ne_top_of_le_ne_top hf (measure_mono hBF),
    hpos, keep, ?_, ?_, ?_⟩
  · intro x hx
    apply limitDegree ν hg V hv (fun n => (hm n).2)
    intro n
    have h : x ∈ U (n+1) := mem_iInter.mp hx _
    rw [hs] at h
    exact h.2
  · intro y hy
    apply limitDegree ν hg.neg U hu (fun n => (hm n).1)
    intro n
    have h : y ∈ V (n+1) := mem_iInter.mp hy _
    rw [ht] at h
    exact h.2.trans (degree_mono ν (-γ) (hu (Nat.le_succ n)) y)
  · intro C D hCE hDF hC hD
    have hall (n : ℕ) : C ⊆ U n ∧ D ⊆ V n := by
      induction n with
      | zero => exact ⟨hCE, hDF⟩
      | succ n ih =>
        have hx : C ⊆ U (n+1) := by
          rw [hs]
          exact fun x hx => ⟨ih.1 hx, (hC x hx).trans (degree_mono ν γ ih.2 x)⟩
        rw [ht]
        exact ⟨hx, fun y hy => ⟨ih.2 hy, (hD y hy).trans (degree_mono ν (-γ) hx y)⟩⟩
    exact ⟨subset_iInter fun n => (hall n).1, subset_iInter fun n => (hall n).2⟩
