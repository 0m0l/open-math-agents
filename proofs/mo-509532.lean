-- Upstream: statements/mo-509532.lean (declaration OMA.S_mo_509532.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_509532
import Mathlib

open OMA.S_mo_509532

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  intro W hW
  choose f hf using fun n a => (hW n).exists_gt a
  let g : ℕ → ℕ := fun k => Nat.rec (f 0 0) (fun k b => f (k + 1) (b + 1)) k
  have hg : ∀ k, g k ∈ W k := by
    intro k; cases k
    · exact (hf 0 0).1
    · exact (hf _ _).1
  have hs : ∀ k, g k + 1 < g (k + 1) := fun k => (hf (k + 1) (g k + 1)).2
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun k => by have := hs k; omega
  refine ⟨(Set.range g)ᶜ, ?_, fun n h => h (hg n) ⟨n, rfl⟩⟩
  have hsub : Set.range (fun k => g k + 1) ⊆ (Set.range g)ᶜ := by
    rintro _ ⟨k, rfl⟩ ⟨j, hj⟩
    dsimp only at hj
    rcases lt_or_ge k j with h | h
    · have := mono.monotone (show k + 1 ≤ j by omega); have := hs k; omega
    · have := mono.monotone h; omega
  exact Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b h => mono.injective (by simpa using h))
