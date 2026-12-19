import OMAStatements.S_mo_376481
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open OMA.S_mo_376481 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_376481.main := by
  constructor
  · intro h
    let g : MvPolynomial (Fin 2) ℝ := X 0 ^ 2
    have hg (x y : ℝ) : eval ![x, y] g = x ^ 2 := by
      simp [g, eval_pow]
    have hnonneg : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
        0 ≤ eval ![x, y] g := by
      intro x y _ _ _ _
      rw [hg]
      exact sq_nonneg x
    obtain ⟨S, co, hco, heval⟩ :=
      (h (-1) 1 (-1) 1 (by norm_num) (by norm_num) g).mp hnonneg
    -- At the center of the square every product of the four distances is one.
    have hsum : ∑ e ∈ S, co e = 0 := by
      simpa [hg] using (heval 0 0).symm
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hco).mp hsum
    have hval := heval 1 0
    rw [hg, Finset.sum_eq_zero (fun e he => by simp [hzero e he])] at hval
    norm_num at hval
  · intro h
    have hrep : Rep (fun t => 0 < t) 0 1 0 1 (0 : MvPolynomial (Fin 2) ℝ) := by
      refine ⟨∅, fun _ => 0, ?_, ?_⟩
      · simp
      · simp
    have hpos := (h 0 1 0 1 (by norm_num) (by norm_num) 0).mpr hrep
    simpa using hpos 0 0 le_rfl zero_le_one le_rfl zero_le_one
