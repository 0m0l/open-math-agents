import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3

/-! A first-moment criterion for a transversal in a partite triple coloring. -/

open Filter Finset

namespace OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1

/-- Fixing one choice in each block of S leaves all other choices free. -/
def H1 : Prop := ∀ (n : ℕ) (S : Finset (Fin n)) (a : ↥S → Fin n),
  (univ.filter (fun x : Fin n → Fin n => (fun i : ↥S => x i.val) = a)).card =
    n ^ (n - S.card)

/-- On n blocks of size n, cover all monochromatic partial transversals
by lists of local assignments of total size strictly below n^k. -/
def H2 : Prop := ∃ d : ℕ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
  let n := 2 ^ (2 ^ (k / d))
  ∃ (c : Finset (Fin n × Fin n) → Fin 3)
    (bad : (S : Finset (Fin n)) → Finset (↥S → Fin n)),
    (∑ S ∈ powersetCard k (univ : Finset (Fin n)), (bad S).card) < n ^ k ∧
    ∀ (S : Finset (Fin n)), S.card = k → ∀ (x : Fin n → Fin n) (b : Fin 3),
      (∀ e : Finset (Fin n), e ⊆ S → e.card = 3 → c (e.image fun i => (i, x i)) = b) →
      (fun i : ↥S => x i.val) ∈ bad S

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H1_R3.H2 := by
  rintro count ⟨d, hd, h⟩
  refine ⟨d, hd, ?_⟩
  filter_upwards [h] with k hk
  let n : ℕ := 2 ^ (2 ^ (k / d))
  obtain ⟨c, bad, small, cover⟩ := hk
  intro force
  let sets := powersetCard k (univ : Finset (Fin n))
  let fiber := fun (S : Finset (Fin n)) (a : ↥S → Fin n) =>
    univ.filter (fun x : Fin n → Fin n => (fun i : ↥S => x i.val) = a)
  let event := fun S : Finset (Fin n) => (bad S).biUnion (fiber S)
  have all : (univ : Finset (Fin n → Fin n)) ⊆ sets.biUnion event := by
    intro x _
    obtain ⟨S, hs, b, hb⟩ := force (fun e => c (e.image fun i => (i, x i)))
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩,
      mem_biUnion.mpr ⟨_, cover S hs x b hb, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
  obtain ⟨T, ht, _⟩ := force (fun e => c (e.image fun i => (i, i)))
  have kn : k ≤ n := by
    rw [← ht]
    exact (card_le_univ T).trans_eq (Fintype.card_fin n)
  have hn : 0 < n := by unfold n; positivity
  have bound : n ^ n < n ^ n := calc
    n ^ n = (univ : Finset (Fin n → Fin n)).card := by simp [Fintype.card_fun]
    _ ≤ (sets.biUnion event).card := card_le_card all
    _ ≤ ∑ S ∈ sets, (event S).card := card_biUnion_le
    _ ≤ ∑ S ∈ sets, (bad S).card * n ^ (n - k) := by
      refine sum_le_sum fun S hs => ?_
      have eq : S.card = k := (mem_powersetCard.mp hs).2
      calc
        (event S).card ≤ ∑ a ∈ bad S, (fiber S a).card := card_biUnion_le
        _ = _ := by simp [fiber, count n S, eq]
    _ = (∑ S ∈ sets, (bad S).card) * n ^ (n - k) := (sum_mul ..).symm
    _ < n ^ k * n ^ (n - k) := Nat.mul_lt_mul_of_pos_right small (pow_pos hn _)
    _ = n ^ n := by rw [← pow_add, Nat.add_sub_of_le kn]
  exact (lt_irrefl _) bound

end OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1
