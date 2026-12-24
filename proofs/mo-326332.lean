import OMAStatements.S_mo_326332
import Mathlib
open Set

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  classical
  intro P _ F k hF hb
  let G (s : Finset P) : Set P := {x | x ∈ F ∧ ∀ a ∈ s, a ≤ x}
  let Q (n : ℕ) := ∃ s : Finset P, s.card = n ∧ (G s).Infinite
  have hz : Q 0 := ⟨∅, rfl, by simpa [G] using hF⟩
  obtain ⟨s, hs, hi⟩ := Nat.findGreatest_spec (Nat.zero_le k) hz
  have small (a : P) (ha : a ∉ s) : (G (insert a s)).Finite := by
    by_contra hn
    obtain ⟨x,hx⟩ := (show (G (insert a s)).Infinite from hn).nonempty
    obtain ⟨t, ht, hk⟩ := hb x hx.1
    have hsub : insert a s ⊆ t := by
      intro b h
      change b ∈ (t : Set P)
      rw [ht]
      exact hx.2 b h
    have hh := Nat.le_findGreatest (le_trans (Finset.card_le_card hsub) hk) (show Q (insert a s).card from ⟨_,rfl,hn⟩)
    rw [Finset.card_insert_of_notMem ha, hs] at hh
    omega
  let R (x y : P) := x ≠ y ∧ x ⊓ y ∈ s
  have step (u : Finset P) (hu : ∀ x ∈ u, x ∈ G s) : ∃ y, y ∈ G s ∧ ∀ x ∈ u, R x y := by
    let B (x : P) := ⋃ a ∈ (Iic x \ (s : Set P)), G (insert a s)
    have hB (x) (hx : x ∈ u) : (B x).Finite := by
      obtain ⟨t,ht,_⟩ := hb x (hu x hx).1
      apply Finite.biUnion _ (fun a ha => small a ha.2)
      exact (ht ▸ t.finite_toSet : (Iic x).Finite).subset diff_subset
    obtain ⟨y,hy,hn⟩ := (hi.diff (u.finite_toSet.union (u.finite_toSet.biUnion hB))).nonempty
    refine ⟨y,hy,fun x hx => ⟨fun e => hn (Or.inl (e ▸ hx)), ?_⟩⟩
    by_contra h
    apply hn
    right
    apply mem_iUnion₂.mpr ⟨x,hx,?_⟩
    change y ∈ ⋃ a ∈ (Iic x \ (s : Set P)), G (insert a s)
    refine mem_iUnion₂.mpr ⟨x ⊓ y, ⟨inf_le_left,h⟩, ?_⟩
    refine ⟨hy.1, ?_⟩
    intro b hb'
    rcases Finset.mem_insert.mp hb' with rfl | hh
    · exact inf_le_right
    · exact hy.2 b hh
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists (fun x => x ∈ G s) R step
  have hij : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hr i j h).1 e)
    · exact h
    · exact False.elim ((hr j i h).1 e.symm)
  refine ⟨range f, fun x ⟨i,e⟩ => e ▸ (hf i).1, infinite_range_of_injective hij, f 0 ⊓ f 1, ?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
  have hm : f i ⊓ f j ∈ s := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact (hr i j h).2
    · exact False.elim (hn rfl)
    · rw [inf_comm]; exact (hr j i h).2
  have h0 := (hr 0 1 (by decide)).2
  exact le_antisymm (le_inf ((hf 0).2 _ hm) ((hf 1).2 _ hm)) (le_inf ((hf i).2 _ h0) ((hf j).2 _ h0))
