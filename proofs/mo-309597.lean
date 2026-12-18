import OMAStatements.S_mo_309597
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k _ hk c a hrec
  let s : ℕ → (Fin k → ZMod m) := fun n i => a (n + i.val)
  let F : (Fin k → ZMod m) → (Fin k → ZMod m) := fun v i =>
    if h : i.val + 1 < k then v ⟨i.val + 1, h⟩ else ∑ j, c j * v j
  have hstep : ∀ n, s (n + 1) = F (s n) := by
    intro n
    funext i
    simp only [s, F]
    split_ifs with h
    · congr 1
      omega
    · have : n + 1 + i.val = n + k := by have := i.isLt; omega
      rw [this, hrec n]
  obtain ⟨x, y, hxy, hs⟩ := Finite.exists_ne_map_eq_of_infinite s
  have key : ∀ i j, i < j → s i = s j →
      ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n := by
    intro i j hij hsij
    refine ⟨i, j - i, by omega, ?_⟩
    have hall : ∀ t, s (i + t + (j - i)) = s (i + t) := by
      intro t
      induction t with
      | zero => simp only [Nat.add_zero]; rw [show i + (j - i) = j by omega]; exact hsij.symm
      | succ t ih =>
        rw [show i + (t + 1) + (j - i) = (i + t + (j - i)) + 1 by omega,
          show i + (t + 1) = (i + t) + 1 by omega, hstep, hstep, ih]
    intro n hn
    have := congrFun (hall (n - i)) ⟨0, by omega⟩
    simp only [s, Nat.add_zero] at this
    rwa [show i + (n - i) = n by omega] at this
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hs
  · exact key y x h hs.symm
