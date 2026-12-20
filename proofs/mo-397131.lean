import OMAStatements.S_mo_397131
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_397131

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397131.main) := by
  rintro ⟨A, α, hsub, hnoinj⟩
  have hlt : ∀ n : ℕ, Cardinal.mk (α (n + 1)) < Cardinal.mk (α n) := by
    intro n
    apply lt_of_le_not_ge (Cardinal.mk_le_of_injective (Set.inclusion_injective (hsub n)))
    intro hle
    obtain ⟨f⟩ := hle
    exact hnoinj n ⟨f, f.injective⟩
  let S : Set Cardinal.{0} := Set.range (fun n : ℕ => Cardinal.mk (α n))
  have hne : S.Nonempty := ⟨Cardinal.mk (α 0), 0, rfl⟩
  have hmem : (wellFounded_lt (α := Cardinal.{0})).min S hne ∈ S :=
    WellFounded.min_mem _ S hne
  obtain ⟨n, hn⟩ := hmem
  have hlt' : Cardinal.mk (α (n + 1)) < (wellFounded_lt (α := Cardinal.{0})).min S hne := by
    rw [← hn]
    exact hlt n
  exact (wellFounded_lt (α := Cardinal.{0})).not_lt_min S
    (show Cardinal.mk (α (n + 1)) ∈ S from ⟨n + 1, rfl⟩) hlt'
