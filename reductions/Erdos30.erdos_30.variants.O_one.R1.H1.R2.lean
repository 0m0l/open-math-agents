import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2

/-- Allow arbitrarily many coincidences, bounding only the size of a disjoint family. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (n ^ 2 + n) ∧ A.card = n ∧
    ∀ M : Finset (Finset ℕ), (∀ E ∈ M, E ⊆ A ∧ (∃ a b c d : ℕ, E = {a,b,c,d} ∧ a + c = b + d ∧ a ≠ b ∧ a ≠ d)) →
      (M : Set (Finset ℕ)).PairwiseDisjoint id → M.card ≤ k

/-- Rank-four hypergraph covering lemma. The union of a maximum matching
meets every edge and uses at most four vertices per matched edge. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (P : Finset ℕ → Prop) (k : ℕ),
    (∀ E : Finset ℕ, P E → 1 ≤ E.card ∧ E.card ≤ 4) →
    (∀ M : Finset (Finset ℕ), (∀ E ∈ M, E ⊆ A ∧ P E) →
      (M : Set (Finset ℕ)).PairwiseDisjoint id → M.card ≤ k) →
    ∃ T : Finset ℕ, T.card ≤ 4 * k ∧ ∀ E : Finset ℕ, E ⊆ A → P E → ¬ Disjoint E T

theorem clean (A T : Finset ℕ)
    (hit : ∀ E : Finset ℕ, E ⊆ A → (∃ a b c d : ℕ, E = {a,b,c,d} ∧ a + c = b + d ∧ a ≠ b ∧ a ≠ d) → ¬ Disjoint E T) :
    IsSidon (↑(A \ T) : Set ℕ) := by
  intro a ha b hb c hc d hd h
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_sdiff.mp hd
  by_cases hab : a = b
  · exact Or.inl ⟨hab, by omega⟩
  by_cases had : a = d
  · exact Or.inr ⟨had, by omega⟩
  exfalso
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  refine hit {a,b,c,d} sub ⟨a,b,c,d,rfl,h,hab,had⟩ (Finset.disjoint_left.mpr ?_)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1.H1 := by
  rintro ⟨k, build⟩ cover
  let r := 4 * k
  refine ⟨r ^ 2 + 3 * r + 1, fun m _ _ ↦ ?_⟩
  by_cases hm : m = 0
  · subst m
    exact ⟨∅, by simp, by simp [IsSidon], by simp⟩
  obtain ⟨A, hA, size, bound⟩ := build (m + r)
  have rank : ∀ E : Finset ℕ, (∃ a b c d : ℕ, E = {a,b,c,d} ∧ a + c = b + d ∧ a ≠ b ∧ a ≠ d) → 1 ≤ E.card ∧ E.card ≤ 4 := by
    rintro E ⟨a,b,c,d,rfl,_,_,_⟩
    constructor
    · exact Finset.card_pos.mpr ⟨a, by simp⟩
    · have h₁ := Finset.card_insert_le a ({b,c,d} : Finset ℕ)
      have h₂ := Finset.card_insert_le b ({c,d} : Finset ℕ)
      have h₃ := Finset.card_insert_le c ({d} : Finset ℕ)
      rw [Finset.card_singleton] at h₃
      omega
  obtain ⟨T, small, hit⟩ := cover A (fun E ↦ ∃ a b c d : ℕ, E = {a,b,c,d} ∧ a + c = b + d ∧ a ≠ b ∧ a ≠ d) k rank bound
  change T.card ≤ r at small
  have enough : m ≤ (A \ T).card := by
    have := Finset.le_card_sdiff T A
    omega
  obtain ⟨B, sub, card⟩ := Finset.exists_subset_card_eq enough
  have len : (m + r) ^ 2 + (m + r) ≤ m ^ 2 + (r ^ 2 + 3 * r + 1) * m := by
    nlinarith only [Nat.le_mul_of_pos_right (r ^ 2 + r) (Nat.pos_of_ne_zero hm)]
  exact ⟨B, sub.trans (Finset.sdiff_subset.trans (hA.trans (Finset.Icc_subset_Icc_right len))),
    Set.IsSidon.subset (clean A T hit) (fun _ hx ↦ sub hx), card⟩

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2
