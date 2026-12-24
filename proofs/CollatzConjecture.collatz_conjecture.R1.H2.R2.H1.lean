import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
import Mathlib

open CollatzConjecture Function in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  intro n k hn hk hc h1 h2 h4
  have r a : ∃ j, collatzStep^[j] (collatzStep^[a] n) = n :=
    ⟨k * a - a, by rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left a hk)]; exact IsPeriodicPt.mul_const hc a⟩
  set i := argmin fun i => collatzStep^[i] n with hi
  have a := argmin_le (fun i => collatzStep^[i] n) (i + 1)
  have b := argmin_le (fun i => collatzStep^[i] n) (i + 3)
  have q : Set.MapsTo collatzStep {0, 1, 2, 4} {0, 1, 2, 4} := by
    simp [Set.MapsTo, collatzStep, Nat.even_iff]
  have ⟨j, e⟩ := r i
  have q := fun h => q.iterate j (h : collatzStep^[i] n ∈ _)
  have ⟨j, y⟩ := r (i + 2)
  have y : collatzStep^[i + j] (collatzStep^[i + 2] n) = collatzStep^[i] n := by
    rw [iterate_add_apply, y]
  simp only [iterate_succ_apply', ← hi, e] at a b y q
  generalize collatzStep^[i] n = m at *
  have : m % 4 = 3 := by
    simp [collatzStep] at *
    grind
  have I : ∀ j x, collatzStep^[j] x = m → ∃ (l : List ℕ) (t : ℕ) (c : ℤ), l.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (1, 1) = (l.length + 1, c) ∧ (∀ d ∈ l, 1 ≤ d) ∧ 0 < c ∧ (x % 2 = 0 ↔ 0 < t) ∧ 2 ^ (t + l.sum) * (3 * m + 1 : ℤ) = 3 ^ (l.length + 1) * x + 2 ^ t * c := by
    intro j
    induction j with
    | zero => exact fun x h => ⟨[], 0, 1, by simp_all; omega⟩
    | succ j ih =>
      intro x h
      have ⟨l, t, c, w, d, p, o, z⟩ := ih _ h
      obtain ⟨x, rfl | rfl⟩ := x.even_or_odd'
      · exact ⟨l, t + 1, c, w, d, p, by simp, by simp [collatzStep] at z; push_cast; linear_combination 2 * z⟩
      · simp [collatzStep] at z o
        refine ⟨t :: l, 0, _, by simp [w]; rfl, ?_, ?_, ?_, ?_⟩
        · grind
        · positivity
        · grind
        · simp; linear_combination z
  have ⟨l, t, c, h, d, p, o, z⟩ := I _ _ y
  have u : 2 * collatzStep (collatzStep m) = 3 * m + 1 := by grind [collatzStep]
  generalize collatzStep (collatzStep m) = x at *
  obtain rfl : t = 0 := by omega
  zify at u
  have z : (2 ^ (l.sum + 1) - 3 ^ (l.length + 1)) * (x : ℤ) = c := by linear_combination z + 2 ^ l.sum * u
  have v := pos_of_mul_pos_left (z ▸ p) x.cast_nonneg
  refine ⟨l, ?_, d, v, x, ?_⟩
  · rintro rfl
    simp at v
  · simp [h, z]
