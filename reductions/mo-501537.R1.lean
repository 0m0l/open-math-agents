import OMAStatements.S_mo_501537

namespace OMA.R_mo_501537_R1

-- Credit @bigdegenenergy.

/-- An embedding of finite groups with equal subgroup counts is surjective.
No simplicity or noncommutativity assumption is needed in this case. -/
def H1 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H), Function.Injective f →
    Nat.card (Subgroup G) = Nat.card (Subgroup H) → Function.Surjective f

/-- The remaining case: subgroup counts distinguish embedding-incomparable
finite nonabelian simple groups. -/
def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup G] [IsSimpleGroup H],
    (¬ ∀ a b : G, a * b = b * a) →
    (¬ ∀ a b : H, a * b = b * a) →
    (¬ ∃ f : G →* H, Function.Injective f) →
    (¬ ∃ f : H →* G, Function.Injective f) →
    Nat.card (Subgroup G) ≠ Nat.card (Subgroup H)

/-- The subgroup image map is injective and hence surjective by the count
hypothesis. A preimage of the whole codomain supplies a preimage for each element. -/
theorem h1_proof : H1 := by
  intro G H _ _ _ _ f hf hcount
  have hinj : Function.Injective (fun K : Subgroup G => K.map f) :=
    Subgroup.map_injective hf
  have hsurj := (hinj.bijective_of_nat_card_le hcount.ge).2
  obtain ⟨K, hK⟩ := hsurj (⊤ : Subgroup H)
  change K.map f = ⊤ at hK
  intro y
  have hy : y ∈ K.map f := by
    rw [hK]
    exact Subgroup.mem_top y
  obtain ⟨x, _, hxy⟩ := Subgroup.mem_map.mp hy
  exact ⟨x, hxy⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_501537.main := by
  intro h1 h2 G H _ _ _ _ _ _ hnG hnH hcount
  classical
  change Nat.card (Subgroup G) = Nat.card (Subgroup H) at hcount
  by_cases hGH : ∃ f : G →* H, Function.Injective f
  · obtain ⟨f, hf⟩ := hGH
    exact ⟨MulEquiv.ofBijective f ⟨hf, h1 G H f hf hcount⟩⟩
  by_cases hHG : ∃ f : H →* G, Function.Injective f
  · obtain ⟨f, hf⟩ := hHG
    exact ⟨(MulEquiv.ofBijective f ⟨hf, h1 H G f hf hcount.symm⟩).symm⟩
  exact (h2 G H hnG hnH hGH hHG hcount).elim

end OMA.R_mo_501537_R1
