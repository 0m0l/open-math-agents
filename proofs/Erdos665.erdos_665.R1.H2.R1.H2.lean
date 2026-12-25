import OMAReductions.R_Erdos665_erdos_665_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos665_erdos_665_R1_H2_R1.H2 := by
  intro q k n hn hgap
  obtain ⟨rows, _, hr⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin q))) (n := q - k) (by simp)
  have hsize : (rows ×ˢ (univ : Finset (Fin q))).card ≤ n := by
    rw [card_product, hr, card_univ, Fintype.card_fin, Nat.sub_mul]
    rw [pow_two] at hgap
    omega
  obtain ⟨t, ht, _, hcard⟩ := exists_subsuperset_card_eq
    (subset_univ _) hsize (by simpa [pow_two] using hn)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let f : Fin n ↪ (Fin q × Fin q) :=
    ⟨fun x => (e x).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨f, ?_⟩
  intro l thin
  let s := univ.filter (fun x : Fin n => f x ∈ l)
  let fiber := fun i : Fin q => l.filter (fun p => p.1 = i)
  have sub : s.map f ⊆ l := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    exact (mem_filter.mp hx).2
  have cover : l ⊆ s.map f ∪ rowsᶜ.biUnion fiber := by
    intro p hp
    by_cases h : p.1 ∈ rows
    · have pt : p ∈ t := ht (mem_product.mpr ⟨h, mem_univ _⟩)
      obtain ⟨x, hx⟩ := e.surjective ⟨p, pt⟩
      have fx : f x = p := congrArg Subtype.val hx
      exact mem_union_left _ (mem_map.mpr ⟨x, mem_filter.mpr
        ⟨mem_univ _, fx.symm ▸ hp⟩, fx⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨p.1, mem_compl.mpr h, mem_filter.mpr ⟨hp, rfl⟩⟩)
  have lost := card_biUnion_le_card_mul rowsᶜ fiber 2 (fun i _ => thin i)
  rw [card_compl, Fintype.card_fin, hr] at lost
  change s.card ≤ l.card ∧ l.card ≤ s.card + 2 * k
  rw [← card_map f (s := s)]
  refine ⟨card_le_card sub, (card_le_card cover).trans ((card_union_le _ _).trans ?_)⟩
  omega
