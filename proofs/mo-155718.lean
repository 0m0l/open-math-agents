import OMAStatements.S_mo_155718
open OMA.S_mo_155718

theorem OMA.solution : type_of% @OMA.S_mo_155718.main := by
  intro M _ next R L v up inductionStep bound truth limit mono refute pass cap
  have uniform (h : Nice (Pulse next L) (fun _ => false)) (n : M) :
      ∃ t, ∀ i < n, L i t = v i := by
    obtain ⟨t, ht⟩ := h n
    refine ⟨t, ?_⟩
    intro i hi
    have noChange (s : M) (hs : t ≤ s) : L i (next s) = L i s := by
      by_contra bad
      simpa [Pulse, bad] using ht s hs i hi
    obtain ⟨u, hu⟩ := limit i
    rcases le_total t u with htu | hut
    · exact (inductionStep i t noChange u htu).symm.trans (hu u le_rfl)
    · exact hu t hut
  have converse : (∀ n, ∃ t, ∀ i < n, L i t = v i) → Nice (Pulse next L) (fun _ => false) := by
    intro h n
    obtain ⟨t, ht⟩ := h n
    refine ⟨t, ?_⟩
    intro s hs i hi
    have stable (u : M) (hu : t ≤ u) : L i u = v i :=
      le_antisymm (cap i u) ((ht i hi).symm.le.trans (mono i t u hu))
    simp [Pulse, stable s hs, stable (next s) (hs.trans (up s))]
  refine ⟨?_, ⟨uniform, converse⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨t, ht⟩ := limit i
    refine ⟨t, fun s hs => ?_⟩
    simp [Pulse, ht s hs, ht (next s) (hs.trans (up s))]
  · intro h n
    obtain ⟨t, ht⟩ := uniform h n
    refine ⟨next t, ?_⟩
    intro i hi
    rw [← ht i hi]
    refine ⟨bound i t, ?_⟩
    intro w hw
    obtain ⟨u, hu, bad⟩ := refute i t w hw
    exact ⟨u, hu.trans (up t), bad⟩
  · intro h
    apply converse
    intro n
    obtain ⟨t, ht⟩ := h n
    refine ⟨t, ?_⟩
    intro i hi
    obtain ⟨hv, bad⟩ := ht i hi
    refine le_antisymm (cap i t) (le_of_not_gt ?_)
    intro lt
    obtain ⟨u, hu, no⟩ := bad _ lt
    exact no (pass i t u (lt.le.trans hv) hu)
  · intro h n
    obtain ⟨t, ht⟩ := uniform h n
    exact ⟨next t, fun i hi => ⟨v i, (ht i hi).symm.le.trans (bound i t), truth i⟩⟩
  · intro a b collect n
    obtain ⟨t, ht⟩ := collect n
    refine ⟨t, ?_⟩
    intro s hs i hi
    obtain ⟨w, hw, good⟩ := ht i hi
    exact good s (hw.trans hs)
