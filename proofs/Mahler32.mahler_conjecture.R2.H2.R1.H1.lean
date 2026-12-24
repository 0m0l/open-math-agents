import OMAReductions.R_Mahler32_mahler_conjecture_R2_H2_R1
import Mathlib
-- Credit: @mjkang-estrella (Codex)
-- Each odd step consumes one factor of two from the current value plus one.

theorem OMA.solution : OMA.R_Mahler32_mahler_conjecture_R2_H2_R1.H1 := by
  intro g _
  let F := fun m : ℕ => (3*m+1)/2
  by_contra! ho
  change ∀ n : ℕ, ¬ 2 ∣ F^[n] g at ho
  have hpow (k : ℕ) (x : ℕ) (h : ∀ n : ℕ, ¬ 2 ∣ F^[n] x) : 2^k ∣ x+1 := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have he : ¬ 2 ∣ x := h 0
      have hh := ih (F x) (fun n => by rw [← Function.iterate_succ_apply]; exact h _)
      have hd : 2^(k+1) ∣ 3 * (x+1) := by
        rw [pow_succ', show 3*(x+1) = 2*(F x+1) by unfold F;omega]
        exact Nat.mul_dvd_mul_left _ hh
      exact ((show Nat.Coprime 2 3 by decide).pow_left (k+1)).dvd_of_dvd_mul_left hd
  exact (Nat.lt_two_pow_self (n := g+1)).not_ge (Nat.le_of_dvd (by omega) (hpow (g+1) g ho))
