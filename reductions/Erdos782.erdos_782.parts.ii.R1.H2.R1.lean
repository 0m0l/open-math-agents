import OMAReductions.R_Erdos782_erdos_782_parts_ii_R1

/-! A density reduction for Hilbert cubes in the integer squares. -/

-- Reduction Erdos782.erdos_782.parts.ii.R1.H2.R1 of step Erdos782.erdos_782.parts.ii.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos782_erdos_782_parts_ii_R1_H2_R1

open scoped BigOperators
open Erdos782

/-- A fixed positive fraction of the subsets of the generators give square vertices. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ,
    ∃ (a : ℤ) (b : Fin n → ℤ) (S : Finset (Finset (Fin n))),
      (∀ i, 0 < b i) ∧ 2 ^ n ≤ K * S.card ∧
        ∀ s ∈ S, IsSquare (a + ∑ i ∈ s, b i)

/-- The binary density Hales–Jewett assertion in subset notation. -/
def H2 : Prop :=
  ∀ K d : ℕ, 0 < K → ∃ n : ℕ, ∀ S : Finset (Finset (Fin n)),
    2 ^ n ≤ K * S.card →
      ∃ (base : Finset (Fin n)) (blocks : Fin d → Finset (Fin n)),
        (∀ j, (blocks j).Nonempty) ∧
        (∀ j, Disjoint base (blocks j)) ∧
        Pairwise (fun i j => Disjoint (blocks i) (blocks j)) ∧
        ∀ t : Finset (Fin d), base ∪ t.biUnion blocks ∈ S

theorem main : H1 → H2 → OMA.R_Erdos782_erdos_782_parts_ii_R1.H2 := by
  intro hDense hBlocks d _
  obtain ⟨K, hK, hDense⟩ := hDense
  obtain ⟨n, hn⟩ := hBlocks K d hK
  obtain ⟨a, b, S, hb, hS, hSquare⟩ := hDense n
  obtain ⟨base, blocks, hNonempty, hBase, hDisjoint, hMem⟩ := hn S hS
  refine ⟨a + ∑ i ∈ base, b i, fun j => ∑ i ∈ blocks j, b i, ?_, ?_⟩
  · intro j
    exact ne_of_gt (Finset.sum_pos (fun i _ => hb i) (hNonempty j))
  · rintro x ⟨t, rfl⟩
    have hBaseUnion : Disjoint base (t.biUnion blocks) :=
      (Finset.disjoint_biUnion_right base t blocks).2 (fun j _ => hBase j)
    have hBlockSum :
        ∑ i ∈ t.biUnion blocks, b i = ∑ j ∈ t, ∑ i ∈ blocks j, b i :=
      Finset.sum_biUnion (fun _ _ _ _ hij => hDisjoint hij)
    have hs := hSquare (base ∪ t.biUnion blocks) (hMem t)
    rw [Finset.sum_union hBaseUnion, hBlockSum, ← add_assoc] at hs
    exact hs

end OMA.R_Erdos782_erdos_782_parts_ii_R1_H2_R1
