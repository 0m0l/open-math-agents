import OMAStatements.S_arxiv_2610_31826
import Mathlib

open OMA.S_arxiv_2610_31826 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31826.main := by
  intro X _
  funext ξ
  have h := Finset.sum_powerset_neg_one_pow_card (x := ξ.toFinset)
  have key : ∑ s ∈ ξ.toFinset.powerset, (-1 : ℤ) ^ s.card = conv X (one X) (delta X) ξ := by
    unfold conv
    refine Finset.sum_of_injOn (fun s => (ξ - s.val, s.val)) ?_ ?_ ?_ ?_
    · intro a _ b _ hab
      exact Finset.val_injective (Prod.ext_iff.mp hab).2
    · intro s hs
      have hs' : s ⊆ ξ.toFinset := by simpa using hs
      have hle : s.val ≤ ξ :=
        (Multiset.le_iff_subset s.nodup).2 fun x hx => Multiset.mem_toFinset.1 (hs' hx)
      simp [Multiset.mem_antidiagonal, tsub_add_cancel_of_le hle]
    · rintro ⟨a, b⟩ hp hn
      have hab : a + b = ξ := by simpa using hp
      have hb : ¬ b.Nodup := by
        intro hb
        apply hn
        refine ⟨⟨b, hb⟩, ?_, ?_⟩
        · simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
          intro x hx
          have hx' : x ∈ b := hx
          simp [← hab, hx']
        · simp [← hab]
      simp [delta, hb]
    · intro s _
      simp [one, delta, s.nodup]
  rw [← key, h]
  simp [unitFn]
