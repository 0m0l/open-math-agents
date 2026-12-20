import OMAStatements.S_mo_459015

/- Recovers genuine matches using a single retraction identity.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/9b6b5ecac9dccc8ad16f7650b39ee656e42e9672/proofs/mo-459015.lean -/
open Finset
-- Problem: MathOverflow 459015, deficiency version of Hall's theorem (Ore / Koenig).
-- (=>) the matched part of S injects into N(S), and S minus the matched set has at most n - k elements.
-- (<=) add n - k dummy vertices on the Y side, joined to every x. The deficiency condition is Hall's
-- condition for this graph, so Hall's theorem gives an injection g of X into Y + dummies along edges.
-- At most n - k vertices go to dummies, so at least k go into Y: any k of them form the matching.

theorem OMA.solution : type_of% @OMA.S_mo_459015.main := by
  intro X Y _ _ _ _ E _ n k hX hY hk
  classical
  constructor
  · rintro ⟨S0, hS0, f, hinj, hE⟩ S
    have h1 : (S ∩ S0).card ≤ (univ.filter fun y => ∃ x ∈ S, E x y).card := by
      rw [← card_image_of_injOn (hinj.mono (by intro x hx; exact (mem_inter.mp hx).2))]
      apply card_le_card
      simp only [subset_iff, mem_image, mem_inter, mem_filter, mem_univ, true_and]
      rintro y ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨x, hx, hE x hx'⟩
    have h2 : (S \ S0).card ≤ n - k := by
      simpa [card_univ_sdiff, hX, hS0] using
        (card_le_card (sdiff_subset_sdiff (subset_univ S) le_rfl) :
          (S \ S0).card ≤ (univ \ S0).card)
    have h3 := card_inter_add_card_sdiff S S0
    omega
  · intro hH
    let t : X → Finset (Y ⊕ Fin (n - k)) := fun x =>
      (univ.filter fun y => E x y).disjSum univ
    have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
      · simp
      have hsub : (univ.filter fun y => ∃ x ∈ s, E x y).disjSum
          (univ : Finset (Fin (n - k))) ⊆ s.biUnion t := by
        intro z
        cases z with
        | inl y => simp [t, mem_biUnion]
        | inr j =>
            intro _
            exact mem_biUnion.mpr ⟨x0, hx0, by simp [t]⟩
      exact (hH s).trans (by simpa using card_le_card hsub)
    obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
    let S1 : Finset X := univ.filter fun x => (g x).isLeft
    have hS1 : k ≤ S1.card := by
      have hc : (univ.filter fun x => ¬ (g x).isLeft).card ≤ n - k := by
        have : (univ.filter fun x => ¬ (g x).isLeft).card
            ≤ ((univ : Finset (Fin (n - k))).map (Function.Embedding.inr (α := Y))).card := by
          apply card_le_card_of_injOn g
          · intro x hx
            cases h : g x <;> simp [h] at hx ⊢
          · exact hg.injOn
        simpa using this
      have := card_filter_add_card_filter_not (s := (univ : Finset X))
        (fun x => (g x).isLeft = true)
      rw [card_univ, hX] at this
      show k ≤ (univ.filter fun x => (g x).isLeft = true).card
      have hnk : n - k + k = n := Nat.sub_add_cancel hk
      omega
    obtain ⟨S, hSS1, hSk⟩ := exists_subset_card_eq hS1
    have e : X ≃ Y := Fintype.equivOfCardEq (hX.trans hY.symm)
    let f (x : X) : Y := Sum.elim id (fun _ => e x) (g x)
    have hf (x : X) (hx : x ∈ S) : Sum.inl (f x) = g x := by
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (mem_filter.mp (hSS1 hx)).2
      simp [f, hy]
    refine ⟨S, hSk, f, ?_, ?_⟩
    · intro x hx x' hx' hxx
      apply hg
      rw [← hf x hx, ← hf x' hx', hxx]
    · intro x hx
      simpa [← hf x hx, t] using hgt x
