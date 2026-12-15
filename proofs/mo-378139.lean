import OMAStatements.S_mo_378139
import Mathlib.Data.Set.Finite.Lattice

open OMA.S_mo_378139

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  intro A hinf had
  let U : ℕ → Set ℕ := fun n => ⋃ k : Fin n, A k.1
  let D : ℕ → Set ℕ := fun n => A n \ U n
  have hAU_fin : ∀ n, (A n ∩ U n).Finite := by
    intro n
    have heq : A n ∩ U n = ⋃ k : Fin n, (A n ∩ A k.1) := by
      ext y
      simp [U]
    rw [heq]
    exact Set.finite_iUnion fun k => had n k.1 (Nat.ne_of_gt k.2)
  have hD_inf : ∀ n, (D n).Infinite := by
    intro n
    have heq : D n = A n \ (A n ∩ U n) := by
      ext y; simp [D]
    rw [heq]
    exact (hinf n).diff (hAU_fin n)
  let x : ℕ → ℕ := fun n => (hD_inf n).nonempty.choose
  have hx_mem : ∀ n, x n ∈ D n := fun n => (hD_inf n).nonempty.choose_spec
  let B : Set ℕ := ⋃ n : ℕ, (D n \ {x n})
  refine ⟨B, ?_, ?_⟩
  · intro n
    have hsub : D n \ {x n} ⊆ A n ∩ B := by
      intro y hy
      refine ⟨hy.1.1, Set.mem_iUnion.mpr ⟨n, hy⟩⟩
    exact ((hD_inf n).diff (Set.finite_singleton (x n))).mono hsub
  · intro n hsub
    have hxnB : x n ∈ B := hsub (hx_mem n).1
    rcases Set.mem_iUnion.mp hxnB with ⟨m, hmD, hne⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact (hx_mem n).2 (Set.mem_iUnion.mpr ⟨⟨m, hlt⟩, hmD.1⟩)
    · exact hne rfl
    · exact hmD.2 (Set.mem_iUnion.mpr ⟨⟨n, hgt⟩, (hx_mem n).1⟩)
