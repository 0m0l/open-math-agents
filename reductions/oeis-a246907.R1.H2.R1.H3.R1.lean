import OMAReductions.R_oeis_a246907_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For an odd prime `p`, a solution `n = 2^k * p^2` requires a strict gap between
`p` and `2^(k+1)`. This leaves the prime-square cases beyond the gap and the cases
with composite `w` in the previous reduction by shakayami. -/

namespace OMA.SigmaDefect

open ArithmeticFunction

open OMA.R_oeis_a246907_R1_H2_R1 (sum_le_sigma succ_le_sigma)

/-- The excess of the divisor sum above a composite number bounds its largest proper divisor. -/
theorem composite_le_sq_sigma_defect {m D : ℕ} (hm : 2 ≤ m)
    (hc : ¬ m.Prime) (heq : sigma 1 m = m + D) : m ≤ (D - 1) ^ 2 := by
  let t := m / m.minFac
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hpt : m.minFac ≤ t := Nat.minFac_le_div (by omega) hc
  have ht : 2 ≤ t := hp.two_le.trans hpt
  have hmt : m.minFac * t = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have htm : t < m := by
    calc
      t = 1 * t := (one_mul _).symm
      _ < m.minFac * t := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
      _ = m := hmt
  have hs : m + t + 1 ≤ sigma 1 m := by
    have h := sum_le_sigma (n := m) (by omega) {m, t, 1} (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact dvd_rfl
      · exact ⟨m.minFac, by simpa [Nat.mul_comm] using hmt.symm⟩
      · exact one_dvd _)
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at h
    omega
  have htD : t ≤ D - 1 := by omega
  calc
    m = m.minFac * t := hmt.symm
    _ ≤ t * t := Nat.mul_le_mul_right _ hpt
    _ = t ^ 2 := (pow_two _).symm
    _ ≤ (D - 1) ^ 2 := Nat.pow_le_pow_left htD 2

private theorem sigma_two_pow (k : ℕ) : sigma 1 (2 ^ k) + 1 = 2 * 2 ^ k := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- If `n = 2^k * p^2` satisfies `σ(n + σ(n)) = 3n`, its odd prime factor lies
strictly above `2^(k+1) + sqrt(2^k)`. The squared inequality avoids rounding. -/
theorem prime_square_gap {k p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hsol : let n := 2 ^ k * p ^ 2; sigma 1 (n + sigma 1 n) = 3 * n) :
    2 * 2 ^ k < p ∧ 2 ^ k < (p - 2 * 2 ^ k) ^ 2 := by
  let A : ℕ := 2 ^ k
  let n := A * p ^ 2
  let s := sigma 1 n
  let m := n + s
  change sigma 1 m = 3 * n at hsol
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨j, hj⟩ := ho
    omega
  have hA : 0 < A := by dsimp [A]; positivity
  have hN : 2 ≤ n := by
    calc
      2 ≤ p := hp.two_le
      _ ≤ p ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp.pos
      _ ≤ n := Nat.le_mul_of_pos_left _ hA
  have hIn : n + 1 ≤ s := succ_le_sigma hN
  have hM : 2 ≤ m := by dsimp [m]; omega
  have hOut : m + 1 ≤ 3 * n := hsol ▸ succ_le_sigma hM
  have deficiency : s + 1 ≤ 2 * n := by dsimp [m] at hOut; omega
  have hCop : A.Coprime (p ^ 2) := (ho.coprime_two_left.pow_left k).pow_right 2
  have hSigP : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  have hSig : s = sigma 1 A * (p ^ 2 + p + 1) := by
    dsimp [s, n]
    rw [isMultiplicative_sigma.map_mul_of_coprime hCop, hSigP]
  have identity : s + 1 + p * (p + 1) = 2 * n + 2 * A * (p + 1) := calc
    _ = s + (p ^ 2 + p + 1) := by ring
    _ = (sigma 1 A + 1) * (p ^ 2 + p + 1) := by rw [hSig]; ring
    _ = _ := by rw [show sigma 1 A + 1 = 2 * A from sigma_two_pow k]; dsimp [n]; ring
  have hLe : (2 * A) * (p + 1) ≤ p * (p + 1) := by omega
  have hpGe : 2 * A ≤ p := Nat.le_of_mul_le_mul_right hLe (Nat.succ_pos p)
  have hpGt : 2 * A < p := by
    obtain ⟨j, hj⟩ := ho
    omega
  let d := p - 2 * A
  have hd : 0 < d := by dsimp [d]; omega
  have hpEq : p = 2 * A + d := by dsimp [d]; omega
  have hpMul : p * (p + 1) = 2 * A * (p + 1) + d * (p + 1) := by
    rw [← add_mul, ← hpEq]
  have hDef : 2 * n = s + 1 + d * (p + 1) := by omega
  have hExcess : sigma 1 m = m + (d * (p + 1) + 1) := by
    rw [hsol]
    dsimp [m]
    omega
  have hComposite : ¬ m.Prime := by
    intro hPrime
    have hPrimeSum : sigma 1 m = m + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (sigma_one_apply_prime_pow (i := 1) hPrime)
    have hPos : 0 < d * (p + 1) := Nat.mul_pos hd (Nat.succ_pos p)
    omega
  have hLarge := composite_le_sq_sigma_defect hM hComposite hExcess
  rw [Nat.add_sub_cancel] at hLarge
  refine ⟨hpGt, ?_⟩
  change A < d ^ 2
  by_contra! hSmall
  have hSquare : (p + 1) ^ 2 ≤ 2 * p ^ 2 := by
    have hThree := Nat.mul_le_mul_right p hp3
    nlinarith only [hThree, hp3]
  have hUpper : (d * (p + 1)) ^ 2 ≤ 2 * n := calc
    _ = d ^ 2 * (p + 1) ^ 2 := mul_pow _ _ _
    _ ≤ A * (2 * p ^ 2) := Nat.mul_le_mul hSmall hSquare
    _ = _ := by dsimp [n]; ring
  have hMbig : 2 * n < m := by dsimp [m]; omega
  omega

end OMA.SigmaDefect

namespace OMA.R_oeis_a246907_R1_H2_R1_H3_R1

open ArithmeticFunction

/-- Prime odd square root beyond the proved gap. -/
def H1 : Prop :=
  ∀ k p : ℕ, 1 ≤ k → p.Prime → Odd p → ¬ 3 ∣ p →
    2 * 2 ^ k < p → 2 ^ k < (p - 2 * 2 ^ k) ^ 2 →
    sigma 1 (2 ^ k * p ^ 2) < 2 * (2 ^ k * p ^ 2) →
    sigma 1 (2 ^ k * p ^ 2 + sigma 1 (2 ^ k * p ^ 2)) ≠ 3 * (2 ^ k * p ^ 2)

/-- Composite odd square root. -/
def H2 : Prop :=
  ∀ k w : ℕ, 1 ≤ k → Odd w → 1 < w → ¬ w.Prime → ¬ 3 ∣ w →
    sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) →
    sigma 1 (2 ^ k * w ^ 2 + sigma 1 (2 ^ k * w ^ 2)) ≠ 3 * (2 ^ k * w ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1_H2_R1.H3 := by
  intro primeCase compositeCase k w hk hw hw1 h3 hdef heq
  by_cases hp : w.Prime
  · obtain ⟨hl, hh⟩ := OMA.SigmaDefect.prime_square_gap hp hw heq
    exact primeCase k w hk hp hw h3 hl hh hdef heq
  · exact compositeCase k w hk hw hw1 hp h3 hdef heq

end OMA.R_oeis_a246907_R1_H2_R1_H3_R1
