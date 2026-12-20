import OMAStatements.S_mo_281895

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_281895 Set

private def member (n : ℕ) : Set ℕ →o Prop where
  toFun s := n ∈ s
  monotone' := fun _ _ h hx => h hx

private theorem member_pres (n : ℕ) : Pres (member n) := by
  intro s _ _ a ha
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ hnt
    exact ha.1 ht hnt
  · intro b hb hn
    have sub : a ⊆ ⋃₀ s := ha.2 (fun t ht => subset_sUnion_of_mem ht)
    obtain ⟨t, ht, hnt⟩ := sub hn
    exact hb (mem_image_of_mem _ ht) hnt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by
  intro h
  let f : Set ℕ →o Prop :=
    ⟨fun s => ∀ n : ℕ, n ∈ s, fun _ _ hst hs n => hst (hs n)⟩
  obtain ⟨r, hr, hfr, least⟩ := h (Set ℕ) Prop f
  have bound (n : ℕ) : r ≤ member n :=
    least _ (member_pres n) (fun _ hfull => hfull n)
  let seg (k : ℕ) := Iic k
  let s := range seg
  have directed : DirectedOn (· ≤ ·) s := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨seg (max i j), ⟨_, rfl⟩, Iic_subset_Iic.mpr (le_max_left _ _),
      Iic_subset_Iic.mpr (le_max_right _ _)⟩
  have topLUB : IsLUB s univ := by
    refine ⟨fun _ _ => subset_univ _, ?_⟩
    intro b hb n _
    exact hb (show seg n ∈ s from ⟨n, rfl⟩) (le_refl n)
  have lub := hr s ⟨_, 0, rfl⟩ directed _ topLUB
  have ub : False ∈ upperBounds (r '' s) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ hk
    exact (Nat.not_succ_le_self k) (bound (k+1) (seg k) hk)
  exact lub.2 ub (hfr univ (fun _ => mem_univ _))
