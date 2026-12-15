import OMAReductions.R_opg_adams_conjecture_R1

-- Reduction opg-adams-conjecture.R1.H2.R2 of step opg-adams-conjecture.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_opg_adams_conjecture_R1_H2_R2

open OMA.S_opg_adams_conjecture (cycles reverse)

/- The path-count idea is from the discussion of note #661907 in the brief.
   Count paths by lists of internal vertices. Appending a missing arc closes
   each return path exactly once, independently of the rotation of a cycle.
   H1 is a general counting problem. H2 only compares paths in a punctured
   tournament and does not count cycles of a reversed tournament. -/

theorem insertion_subset {n : ℕ} (D : Fin n → Fin n → Prop) (a b : Fin n) :
    cycles D ⊆ cycles (fun x y => D x y ∨ (x = a ∧ y = b)) := by
  rintro C ⟨l, hn, hl, he, hc⟩
  exact ⟨l, hn, hl, fun p hp => Or.inl (he p hp), hc⟩

/-- Count the new cycles by cutting them at the inserted arc. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop) (a b : Fin n),
    a ≠ b → ¬ D a b →
    (cycles (fun x y => D x y ∨ (x = a ∧ y = b)) \ cycles D).ncard =
      {l : List (Fin n) | l ≠ [] ∧ (b :: (l ++ [a])).Nodup ∧
        (b :: (l ++ [a])).IsChain D}.ncard

/-- Find an arc with more return paths than forward detours after deletion. -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧
      let D := fun x y => adj x y ∧ ¬ (x = a ∧ y = b)
      {l : List (Fin n) | l ≠ [] ∧ (a :: (l ++ [b])).Nodup ∧
        (a :: (l ++ [b])).IsChain D}.ncard <
      {l : List (Fin n) | l ≠ [] ∧ (b :: (l ++ [a])).Nodup ∧
        (b :: (l ++ [a])).IsChain D}.ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1.H2 := by
  intro count findArc n adj irr tour nt deg
  obtain ⟨a, b, hab, gap⟩ := findArc n adj irr tour nt deg
  refine ⟨a, b, hab, ?_⟩
  have ne : a ≠ b := by
    intro h
    subst b
    exact irr a hab
  let D := fun x y => adj x y ∧ ¬ (x = a ∧ y = b)
  have missing : ¬ D a b := fun h => h.2 ⟨rfl, rfl⟩
  have back : ¬ D b a := fun h => (tour a b ne).mp hab h.1
  have restore : (fun x y => D x y ∨ (x = a ∧ y = b)) = adj := by
    funext x y
    apply propext
    constructor
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h.1
      · exact hab
    · intro h
      by_cases e : x = a ∧ y = b
      · exact Or.inr e
      · exact Or.inl ⟨h, e⟩
  have old := Set.ncard_sdiff_add_ncard_of_subset (insertion_subset D a b) (Set.toFinite _)
  have new := Set.ncard_sdiff_add_ncard_of_subset (insertion_subset D b a) (Set.toFinite _)
  rw [count n D a b ne missing, restore] at old
  rw [count n D b a ne.symm back] at new
  exact lt_of_eq_of_lt new.symm (lt_of_lt_of_eq (Nat.add_lt_add_right gap _) old)

end OMA.R_opg_adams_conjecture_R1_H2_R2
