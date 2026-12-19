import OMAReductions.R_oeis_a037071_R2
import Mathlib

/-!
# Step `oeis-a037071.R2.H2`

A list of length at most `n + 1` containing `d` exactly `n` times has at most one entry other
than `d`. Induction on the list: a head equal to `d` extends either shape; a head different
from `d` forces the tail to consist of `n` copies of `d`.
-/

theorem OMA.solution : OMA.R_oeis_a037071_R2.H2 := by
  intro l d
  induction l with
  | nil =>
    intro n hc _
    left
    simp only [List.count_nil] at hc
    subst hc
    rfl
  | cons x l ih =>
    intro n hc hlen
    by_cases hx : x = d
    · subst hx
      rw [List.count_cons_self] at hc
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [List.length_cons] at hlen
      rcases ih m (by omega) (by omega) with h | ⟨a, b, c, hab, hcd, h⟩
      · left
        rw [h, List.replicate_succ]
      · right
        refine ⟨a + 1, b, c, by omega, hcd, ?_⟩
        rw [h, List.replicate_succ, List.cons_append]
    · rw [List.count_cons_of_ne hx] at hc
      simp only [List.length_cons] at hlen
      have hle := List.count_le_length (a := d) (l := l)
      have heq : List.count d l = l.length := by omega
      have hrep : l = List.replicate n d := by
        rw [List.eq_replicate_iff]
        refine ⟨by omega, fun b hb => ((List.count_eq_length.mp heq) b hb).symm⟩
      right
      exact ⟨0, n, x, by omega, hx, by rw [hrep]; rfl⟩
