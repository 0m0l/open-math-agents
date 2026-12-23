
import OMAReductions.R_Mahler32_mahler_conjecture_R2_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private abbrev T (m : ℕ) := (3 * m + 1) / 2

private theorem odd_orbit_dvd (k g : ℕ) (h : ∀ n : ℕ, ¬ 2 ∣ T^[n] g) :
    2 ^ k ∣ g + 1 := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have h0 : ¬ 2 ∣ g := by simpa using h 0
    have ht : 2 * (T g + 1) = 3 * (g + 1) := by dsimp [T]; omega
    have htdiv : 2 ^ k ∣ T g + 1 := ih (T g) (by
      intro n hn
      apply h (n+1)
      simpa only [Function.iterate_succ_apply] using hn)
    have hm : 2 ^ (k+1) ∣ 3 * (g+1) := by
      rw [← ht, pow_succ]
      simpa only [Nat.mul_comm (2 ^ k) 2] using (Nat.mul_dvd_mul_left 2 htdiv)
    have hc : (2 ^ (k+1)).Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left _
    exact hc.dvd_of_dvd_mul_left hm

theorem OMA.solution : OMA.R_Mahler32_mahler_conjecture_R2_H2_R1.H1 := by
  intro g hg
  by_contra! h
  have hd := odd_orbit_dvd (g+1) g (by simpa only [T] using h)
  have hl := Nat.le_of_dvd (by omega : 0 < g+1) hd
  have hu : g+1 < 2 ^ (g+1) := Nat.lt_two_pow_self
  omega

