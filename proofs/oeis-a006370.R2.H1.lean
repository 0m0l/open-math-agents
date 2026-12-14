import OMAReductions.R_oeis_a006370_R2
import Mathlib

namespace ReachCore

/-- `reach f P k n`: some iterate `f^[t] n` with `t ≤ k` satisfies `P`. -/
def reach (f : ℕ → ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | k + 1, n => P n || reach f P k (f n)

theorem reach_sound (f : ℕ → ℕ) (P : ℕ → Bool) :
    ∀ k n, reach f P k n = true → ∃ t, P (f^[t] n) = true := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih (f n) h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

end ReachCore

namespace OMAFaddatA006370

def cs (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem cs_eq : cs = OMA.S_oeis_a006370.collatzStep := by
  funext n
  simp [cs, OMA.S_oeis_a006370.collatzStep, Nat.even_iff]

theorem table : (List.range 1000).all (fun n => n == 0 || ReachCore.reach cs (· == 1) 200 n) = true := by
  decide +kernel

end OMAFaddatA006370

open ReachCore OMAFaddatA006370

theorem OMA.solution : OMA.R_oeis_a006370_R2.H1 := by
  intro n h0 h1000
  have h := List.all_eq_true.mp table n (by simpa using h1000)
  have h' : reach cs (· == 1) 200 n = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · omega
    · exact h
  obtain ⟨t, ht⟩ := reach_sound _ _ 200 n h'
  exact ⟨t, by simpa [← cs_eq] using ht⟩

