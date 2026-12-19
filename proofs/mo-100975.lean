import OMAStatements.S_mo_100975

open OMA.S_mo_100975
open MeasureTheory Set TopologicalSpace

namespace OMA.P_mo_100975

lemma union_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U V W : Set X) :
    μ (U ∪ V) ≤ μ (U ∪ W) + μ (V \ W) := by
  refine (measure_mono ?_).trans (measure_union_le (U ∪ W) (V \ W))
  intro x hx
  rcases hx with hu | hv
  · exact Or.inl (Or.inl hu)
  · by_cases hw : x ∈ W
    · exact Or.inl (Or.inr hw)
    · exact Or.inr ⟨hv, hw⟩

lemma ball_refine {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U W : MeasurableSets X) (r : ENNReal)
    (h : W ∈ ball μ U r) :
    ∃ e : ENNReal, 0 < e ∧
      ∀ V : MeasurableSets X, μ (V.val \ W.val) < e → V ∈ ball μ U r := by
  change μ (U.val ∪ W.val) < r at h
  refine ⟨r - μ (U.val ∪ W.val), tsub_pos_of_lt h, ?_⟩
  intro V hv
  change μ (U.val ∪ V.val) < r
  calc
    μ (U.val ∪ V.val) ≤ μ (U.val ∪ W.val) + μ (V.val \ W.val) :=
      union_bound μ _ _ _
    _ < μ (U.val ∪ W.val) + (r - μ (U.val ∪ W.val)) :=
      ENNReal.add_lt_add_left (h.trans_le le_top).ne hv
    _ = r := add_tsub_cancel_of_le h.le

end OMA.P_mo_100975

open OMA.P_mo_100975

theorem OMA.solution : type_of% @OMA.S_mo_100975.main := by
  intro X _ μ
  letI : TopologicalSpace (MeasurableSets X) := ballTopology μ
  have fin : μ univ < ⊤ → ∀ s : Set X, μ s < ⊤ :=
    fun h s => (measure_mono (subset_univ s)).trans_lt h
  have bb : ∀ (U : MeasurableSets X) (r : ENNReal), ball μ U r ∈ balls μ :=
    fun U r => ⟨U, r, rfl⟩
  have basis : μ univ < ⊤ → IsTopologicalBasis (balls μ) := by
    intro hf
    refine ⟨?_, ?_, rfl⟩
    · rintro _ ⟨U, r, rfl⟩ _ ⟨T, s, rfl⟩ W ⟨hr, hs⟩
      obtain ⟨e, he, hU⟩ := ball_refine μ U W r hr
      obtain ⟨d, hd, hT⟩ := ball_refine μ T W s hs
      refine ⟨ball μ W (μ W.val + min e d), bb _ _, ?_, ?_⟩
      · change μ (W.val ∪ W.val) < μ W.val + min e d
        rw [union_self]
        simpa only [add_zero] using ENNReal.add_lt_add_left (fin hf W.val).ne (lt_min he hd)
      · intro V hv
        change μ (W.val ∪ V.val) < μ W.val + min e d at hv
        rw [← measure_add_sdiff W.property.nullMeasurableSet] at hv
        have hl := (ENNReal.add_lt_add_iff_left (fin hf W.val).ne).mp hv
        exact ⟨hU V (hl.trans_le (min_le_left _ _)),
          hT V (hl.trans_le (min_le_right _ _))⟩
    · apply sUnion_eq_univ_iff.mpr
      intro W
      refine ⟨ball μ W ⊤, bb _ _, ?_⟩
      change μ (W.val ∪ W.val) < ⊤
      exact fin hf _
  constructor
  · refine ⟨?_, basis⟩
    intro hb
    obtain ⟨S, ⟨U, r, rfl⟩, hW⟩ :=
      sUnion_eq_univ_iff.mp hb.sUnion_eq (⟨univ, MeasurableSet.univ⟩ : MeasurableSets X)
    change μ (U.val ∪ univ) < r at hW
    rw [union_univ] at hW
    exact hW.trans_le le_top
  · intro hf
    have hb := basis hf
    have rel : ∀ V W : MeasurableSets X,
        (∀ S : Set (MeasurableSets X), IsOpen S → W ∈ S → V ∈ S) ↔
        μ (V.val \ W.val) = 0 := by
      intro V W
      constructor
      · intro h
        have hl : μ (W.val ∪ V.val) ≤ μ W.val := by
          by_contra! hlt
          have hw : W ∈ ball μ W (μ (W.val ∪ V.val)) := by
            change μ (W.val ∪ W.val) < μ (W.val ∪ V.val)
            rwa [union_self]
          have hv := h _ (hb.isOpen (bb _ _)) hw
          change μ (W.val ∪ V.val) < μ (W.val ∪ V.val) at hv
          exact (lt_irrefl _) hv
        rw [measure_sdiff' _ W.property.nullMeasurableSet (fin hf _).ne, union_comm]
        exact tsub_eq_zero_of_le hl
      · intro hz S ho hw
        obtain ⟨B, ⟨U, r, rfl⟩, hwB, hBS⟩ := hb.exists_subset_of_mem_open hw ho
        apply hBS
        change μ (U.val ∪ W.val) < r at hwB
        change μ (U.val ∪ V.val) < r
        calc
          μ (U.val ∪ V.val) ≤ μ (U.val ∪ W.val) + μ (V.val \ W.val) :=
            union_bound μ _ _ _
          _ = μ (U.val ∪ W.val) := by rw [hz, add_zero]
          _ < r := hwB
    refine ⟨rel, ?_⟩
    intro S ho ⟨W, hw⟩
    apply (rel ⟨∅, MeasurableSet.empty⟩ W).mpr _ S ho hw
    simp
