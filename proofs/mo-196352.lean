import OMAStatements.S_mo_196352

open OMA.S_mo_196352
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.P_mo_196352

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma rect_mem (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    s ×ˢ t ∈ steps X Y := ⟨Expr.rect s t hs ht, rfl⟩

lemma ring_steps : IsSetRing (steps X Y) where
  empty_mem := by simpa using rect_mem (∅ : Set X) (univ : Set Y) MeasurableSet.empty MeasurableSet.univ
  union_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨Expr.union a b, rfl⟩
  sdiff_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨Expr.diff a b, rfl⟩

lemma univ_mem_steps : (univ : Set (X × Y)) ∈ steps X Y := by
  simpa using rect_mem (univ : Set X) (univ : Set Y) MeasurableSet.univ MeasurableSet.univ

lemma meas_steps {s : Set (X × Y)} (hs : s ∈ steps X Y) : MeasurableSet s := by
  obtain ⟨e, rfl⟩ := hs
  induction e with
  | rect s t hs ht => exact hs.prod ht
  | union a b ha hb => exact ha.union hb
  | diff a b ha hb => exact ha.diff hb

lemma gen_steps : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom (steps X Y) := by
  apply le_antisymm
  · rw [← generateFrom_prod]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨s, hs, t, ht, rfl⟩
    exact rect_mem s t hs ht
  · exact MeasurableSpace.generateFrom_le fun _ h => meas_steps h

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
variable (m : AddContent ℝ≥0∞ (steps X Y))

def Approx (s : Set (X × Y)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ k ∈ steps X Y, k ⊆ s ∧ IsCompact k ∧ m (s \ k) ≤ ε

lemma approx_bin {s t : Set (X × Y)} (hs : s ∈ steps X Y) (ht : t ∈ steps X Y)
    (as : Approx m s) (at' : Approx m t) :
    Approx m (s ∪ t) ∧ Approx m (s ∩ t) := by
  have hR : IsSetRing (steps X Y) := ring_steps
  have combine (ε : ℝ≥0∞) (he : 0 < ε) :
      ∃ k l, k ∈ steps X Y ∧ l ∈ steps X Y ∧ k ⊆ s ∧ l ⊆ t ∧
        IsCompact k ∧ IsCompact l ∧ m ((s \ k) ∪ (t \ l)) ≤ ε := by
    have hp : 0 < ε / 2 := by simp [he.ne']
    obtain ⟨k, hk, hks, hkc, hke⟩ := as _ hp
    obtain ⟨l, hl, hlt, hlc, hle⟩ := at' _ hp
    refine ⟨k, l, hk, hl, hks, hlt, hkc, hlc, ?_⟩
    exact (addContent_union_le hR (hR.sdiff_mem hs hk) (hR.sdiff_mem ht hl)).trans
      ((add_le_add hke hle).trans_eq (ENNReal.add_halves ε))
  constructor <;> intro ε he <;> obtain ⟨k,l,hk,hl,hks,hlt,hkc,hlc,herr⟩ := combine ε he
  · refine ⟨k ∪ l, hR.union_mem hk hl, union_subset_union hks hlt, hkc.union hlc, ?_⟩
    refine (addContent_mono hR.isSetSemiring (hR.sdiff_mem (hR.union_mem hs ht) (hR.union_mem hk hl))
      (hR.union_mem (hR.sdiff_mem hs hk) (hR.sdiff_mem ht hl)) ?_).trans herr
    intro x hx
    simp only [Set.mem_sdiff, mem_union] at hx ⊢
    tauto
  · refine ⟨k ∩ l, hR.inter_mem hk hl, inter_subset_inter hks hlt, hkc.inter_right hlc.isClosed, ?_⟩
    refine (addContent_mono hR.isSetSemiring (hR.sdiff_mem (hR.inter_mem hs ht) (hR.inter_mem hk hl))
      (hR.union_mem (hR.sdiff_mem hs hk) (hR.sdiff_mem ht hl)) ?_).trans herr
    intro x hx
    simp only [Set.mem_sdiff, mem_inter_iff, mem_union] at hx ⊢
    tauto

lemma approx_rect [BorelSpace X] [BorelSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop ν]
    (hm : ∀ s : Set X, MeasurableSet s → m (s ×ˢ (univ : Set Y)) = μ s)
    (hn : ∀ t : Set Y, MeasurableSet t → m ((univ : Set X) ×ˢ t) = ν t)
    (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Approx m (s ×ˢ t) := by
  intro ε he
  have hp : ε / 2 ≠ 0 := (ENNReal.div_pos_iff.mpr ⟨he.ne', by simp⟩).ne'
  obtain ⟨k, hks, hkc, hke⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s) hp
  obtain ⟨l, hlt, hlc, hle⟩ := ht.exists_isCompact_sdiff_lt (measure_ne_top ν t) hp
  have hkm := hkc.isClosed.measurableSet
  have hlm := hlc.isClosed.measurableSet
  have hR : IsSetRing (steps X Y) := ring_steps
  refine ⟨k ×ˢ l, rect_mem k l hkm hlm, prod_mono hks hlt, hkc.prod hlc, ?_⟩
  have h₁ := rect_mem (s \ k) (univ : Set Y) (hs.diff hkm) MeasurableSet.univ
  have h₂ := rect_mem (univ : Set X) (t \ l) MeasurableSet.univ (ht.diff hlm)
  refine (addContent_mono hR.isSetSemiring (hR.sdiff_mem (rect_mem s t hs ht) (rect_mem k l hkm hlm))
    (hR.union_mem h₁ h₂) ?_).trans ((addContent_union_le hR h₁ h₂).trans ?_)
  · intro x hx
    simp only [Set.mem_sdiff, mem_prod, mem_union, mem_univ, and_true, true_and] at hx ⊢
    tauto
  · rw [hm _ (hs.diff hkm), hn _ (ht.diff hlm)]
    exact (add_le_add hke.le hle.le).trans_eq (ENNReal.add_halves ε)

lemma approx_steps (hr : ∀ (s : Set X) (t : Set Y), MeasurableSet s → MeasurableSet t → Approx m (s ×ˢ t))
    (e : Expr X Y) : Approx m e.eval ∧ Approx m e.evalᶜ := by
  have hR : IsSetRing (steps X Y) := ring_steps
  have he (a : Expr X Y) : a.eval ∈ steps X Y := ⟨a, rfl⟩
  have hc (a : Expr X Y) : a.evalᶜ ∈ steps X Y := by rw [compl_eq_univ_sdiff]; exact hR.sdiff_mem univ_mem_steps (he a)
  induction e with
  | rect s t hs ht =>
    change Approx m (s ×ˢ t) ∧ Approx m (s ×ˢ t)ᶜ
    rw [compl_prod_eq_union]
    exact ⟨hr s t hs ht, (approx_bin m (rect_mem _ _ hs.compl MeasurableSet.univ)
      (rect_mem _ _ MeasurableSet.univ ht.compl) (hr _ _ hs.compl MeasurableSet.univ)
      (hr _ _ MeasurableSet.univ ht.compl)).1⟩
  | union a b ha hb =>
    change Approx m (a.eval ∪ b.eval) ∧ Approx m (a.eval ∪ b.eval)ᶜ
    rw [compl_union]
    exact ⟨(approx_bin m (he a) (he b) ha.1 hb.1).1,
      (approx_bin m (hc a) (hc b) ha.2 hb.2).2⟩
  | diff a b ha hb =>
    change Approx m (a.eval \ b.eval) ∧ Approx m (a.eval \ b.eval)ᶜ
    rw [Set.sdiff_eq, compl_inter, compl_compl]
    exact ⟨(approx_bin m (he a) (hc b) ha.1 hb.2).2,
      (approx_bin m (hc a) (he b) ha.2 hb.1).1⟩

lemma continuous_empty (ha : ∀ s ∈ steps X Y, Approx m s)
    {s : ℕ → Set (X × Y)} (hs : ∀ n, s n ∈ steps X Y) (hd : Antitone s)
    (he : (⋂ n, s n) = ∅) : Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  have hR : IsSetRing (steps X Y) := ring_steps
  rw [ENNReal.tendsto_atTop_zero_iff_lt_of_antitone (fun _ _ hij => addContent_mono hR.isSetSemiring (hs _) (hs _) (hd hij))]
  intro ε hp
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hp.ne' ℕ
  choose k hk hks hkc hke using fun n => ha (s n) (hs n) (δ n) (hδ n)
  have h_empty : (k 0 ∩ ⋂ n, k n) = ∅ := by
    apply eq_empty_of_subset_empty
    rw [← he]
    exact inter_subset_right.trans (iInter_mono hks)
  obtain ⟨I, hI⟩ := (hkc 0).elim_finite_subfamily_closed k (fun n => (hkc n).isClosed) h_empty
  classical
  let J := insert 0 I
  let N := J.sup id
  have hsub : s N ⊆ ⋃ i ∈ J, s i \ k i := by
    intro x hx
    by_contra h
    have hh (i : ℕ) (hi : i ∈ J) : x ∈ k i := by
      have hxi := hd (Finset.le_sup (f := id) hi) hx
      by_contra hki
      exact h (mem_iUnion₂.mpr ⟨i, hi, hxi, hki⟩)
    have hx' : x ∈ k 0 ∩ ⋂ i ∈ I, k i :=
      ⟨hh 0 (by simp [J]), mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hh i (by simp [J, hi])⟩
    simpa [hI] using hx'
  refine ⟨N, (addContent_mono hR.isSetSemiring (hs N)
    (hR.biUnion_mem J fun i _ => hR.sdiff_mem (hs i) (hk i)) hsub).trans_lt ?_⟩
  refine (addContent_biUnion_le hR (fun i _ => hR.sdiff_mem (hs i) (hk i))).trans_lt ?_
  exact ((Finset.sum_le_sum fun i _ => hke i).trans (ENNReal.sum_le_tsum J)).trans_lt hsum

end OMA.P_mo_196352

open OMA.P_mo_196352

theorem OMA.solution : type_of% @OMA.S_mo_196352.main := by
  intro X Y _ _ _ _ μ ν _ _ m hm hn
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  have hR : IsSetRing (steps X Y) := ring_steps
  have hu : m univ = 1 := by simpa using hm univ MeasurableSet.univ
  have hfin : ∀ s ∈ steps X Y, m s ≠ ∞ := fun s hs =>
    ne_top_of_le_ne_top (by simp [hu]) (addContent_mono hR.isSetSemiring hs univ_mem_steps (subset_univ s))
  have ha : ∀ s ∈ steps X Y, Approx m s := by
    rintro _ ⟨e, rfl⟩
    exact (approx_steps m (approx_rect m μ ν hm hn) e).1
  have hsig : m.IsSigmaSubadditive := isSigmaSubadditive_of_addContent_iUnion_eq_tsum hR
    (fun f hf huf hd => addContent_iUnion_eq_sum_of_tendsto_zero hR m hfin
      (fun _ hs hd he => continuous_empty m ha hs hd he) hf huf hd)
  let γ := m.measure hR.isSetSemiring gen_steps.le hsig
  have hg : ∀ s ∈ steps X Y, γ s = m s := fun s hs => m.measure_eq hR.isSetSemiring gen_steps hsig hs
  refine ⟨γ, hg, ?_⟩
  intro τ hτ
  haveI : IsFiniteMeasure τ := ⟨by rw [hτ _ univ_mem_steps, hu]; simp⟩
  exact ext_of_generate_finite _ gen_steps hR.isSetSemiring.isPiSystem
    (fun s hs => (hτ s hs).trans (hg s hs).symm)
    ((hτ _ univ_mem_steps).trans (hg _ univ_mem_steps).symm)
