import OMAStatements.S_mo_155718
import Mathlib

open OMA.S_mo_155718 in
theorem OMA.solution : type_of% @OMA.S_mo_155718.main := by
  intro M _ next R L v h1 h2 h3 h4 h5 h6 h7 h8 h9
  have pf : ∀ i s, Pulse next L i s = false ↔ L i (next s) = L i s := by
    intro i s
    unfold Pulse
    split_ifs with h <;> simp [h]
  have A : Nice (Pulse next L) (fun _ => false) ↔ ∀ n, ∃ t, ∀ i < n, L i t = v i := by
    constructor
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨t, fun i hi => ?_⟩
      have hc := h2 i t (fun s hs => (pf i s).1 (ht s hs i hi))
      obtain ⟨r, hr⟩ := h5 i
      rw [← hc (max t r) (le_max_left _ _)]
      exact hr _ (le_max_right _ _)
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨t, fun s hs i hi => (pf i s).2 ?_⟩
      have key : ∀ r, t ≤ r → L i r = v i := fun r hr =>
        le_antisymm (h9 i r) ((ht i hi).symm.le.trans (h6 i t r hr))
      rw [key s hs, key _ (le_trans hs (h1 s))]
  refine ⟨?_, A, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, ht⟩ := h5 i
    exact ⟨t, fun s hs => (pf i s).2 ((ht _ (le_trans hs (h1 s))).trans (ht s hs).symm)⟩
  · rw [A]
    constructor
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨next t, fun i hi => ⟨ht i hi ▸ h3 i t, fun w hw => ?_⟩⟩
      obtain ⟨u, hu, hr⟩ := h7 i t w (by rw [ht i hi]; exact hw)
      exact ⟨u, hu.trans (h1 t), hr⟩
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨t, fun i hi => ?_⟩
      obtain ⟨hv, hw⟩ := ht i hi
      by_contra hne
      obtain ⟨u, hu, hr⟩ := hw _ (lt_of_le_of_ne (h9 i t) hne)
      exact hr (h8 i t u ((h9 i t).trans hv) hu)
  · intro h n
    obtain ⟨t, ht⟩ := A.1 h n
    exact ⟨next t, fun i hi => ⟨v i, ht i hi ▸ h3 i t, h4 i⟩⟩
  · intro a b h n
    obtain ⟨t, ht⟩ := h n
    refine ⟨t, fun s hs i hi => ?_⟩
    obtain ⟨w, hw, hu⟩ := ht i hi
    exact hu s (hw.trans hs)
