import OMAStatements.S_oeis_a003108
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! The proposed inverse is the product of the geometric series in X and X⁸.
Its coefficient at degree 27 is four, but the cube partitions include 27 as a fifth option. -/

namespace OMAA003108Helpers
open OMA.S_oeis_a003108

def q1 : Nat.Partition 27 := ⟨{27}, by decide, by decide⟩
def q2 : Nat.Partition 27 := ⟨Multiset.replicate 27 1, by decide, by decide⟩
def q3 : Nat.Partition 27 := ⟨Multiset.replicate 19 1 + {8}, by decide, by decide⟩
def q4 : Nat.Partition 27 :=
  ⟨Multiset.replicate 11 1 + Multiset.replicate 2 8, by decide, by decide⟩
def q5 : Nat.Partition 27 :=
  ⟨Multiset.replicate 3 1 + Multiset.replicate 3 8, by decide, by decide⟩

theorem hcube (x : ℕ) (hx : x = 1 ∨ x = 8 ∨ x = 27) : ∃ k : ℕ, 1 ≤ k ∧ x = k ^ 3 := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, le_rfl, rfl⟩
  · exact ⟨2, by norm_num, rfl⟩
  · exact ⟨3, by norm_num, rfl⟩

theorem lower : 5 ≤ a003108 27 := by
  classical
  have hS : ({q1, q2, q3, q4, q5} : Finset (Nat.Partition 27)).card = 5 := by decide
  rw [← hS]
  unfold a003108
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  intro x hx
  apply hcube
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [q1, q2, q3, q4, q5] at hx <;> omega

end OMAA003108Helpers

open OMAA003108Helpers OMA.S_oeis_a003108 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003108.main) := fun h => by
  have := lower
  generalize a003108 = f at *
  have c : ∀ i ∈ Finset.range 27, _ := fun i _ => congrArg (coeff (i + 1)) h
  have d := congrArg (coeff 0) h
  simp [sub_mul, add_mul, coeff_X_pow_mul', Finset.range_add_one] at c d
  omega
