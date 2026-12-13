import OMAStatements.S_mo_416024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416024.main := by
  let g : ℕ → ℕ × ℕ × ℕ × ℕ := fun t =>
    (1, 9 * t ^ 3 + 27 * t ^ 2 + 27 * t + 8, 9 * t ^ 4 + 36 * t ^ 3 + 54 * t ^ 2 + 33 * t + 6,
      9 * (t + 1) ^ 4)
  have hg : Function.Injective g := by
    intro s t hst
    have h := congrArg (fun q => q.2.2.2) hst
    simp only [g] at h
    have h2 : (s + 1) ^ 4 = (t + 1) ^ 4 := by omega
    have h3 := Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0) h2
    omega
  refine Set.infinite_of_injective_forall_mem hg ?_
  intro t
  simp only [g, Set.mem_ofPred_eq]
  refine ⟨by norm_num, by positivity, by positivity, by positivity, by simp, by ring⟩
