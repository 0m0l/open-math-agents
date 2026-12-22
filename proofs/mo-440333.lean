import OMAStatements.S_mo_440333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  set f : ℕ → ℝ := fun n => if n = 0 then 1 else 0 with hf
  have hfs : (Function.support f).Finite := by
    apply (Set.finite_singleton 0).subset
    intro n hn
    simp only [Set.mem_singleton_iff]
    by_contra h
    exact hn (by simp [hf, h])
  have hH : OMA.S_mo_440333.H f = f := by
    funext s
    simp only [OMA.S_mo_440333.H, hf]
    by_cases hs : s = 0
    · subst hs; simp
    · have : ∀ n, (if s + n = 0 then (1 : ℝ) else 0) = 0 := fun n => if_neg (by omega)
      simp only [this, tsum_zero, hs, if_false]
  have hk : ∀ k, OMA.S_mo_440333.H^[k] f = f := fun k => Function.iterate_fixed hH k
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h f hfs 3 (by norm_num) 0
    rw [hk] at this
    simp [hf] at this
  · have := h f hfs
    simp only [hk, hH] at this
    simp [hf] at this
