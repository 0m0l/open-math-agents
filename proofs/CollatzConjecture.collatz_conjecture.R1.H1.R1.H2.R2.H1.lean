import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2
import Mathlib

/-! The inequality: with `m = 3 n`, Bernoulli's inequality in the form
`(m + 1) ^ o * (m - o) ≤ m ^ (o + 1)` (induction on `o`) and `2 ^ e n ^ o ≤ (3 n + 1) ^ o` give
`2 ^ e (m - o) ≤ 3 ^ o m`, which rearranges to `m (2 ^ e - 3 ^ o) ≤ o 2 ^ e`.
The residue part: for `n = 256 q + r` the parities of the first thirteen steps depend on `r` only
(`iterate_spec`), so the iterate is `A q + B`; the kernel checks `A < 256` and `B < r`. -/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H1

open CollatzConjecture

/-- One step of `collatzStep` on `A * q + B` when `A` is even: the parity is that of `B`. -/
def affStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1)

/-- Every coefficient of `q` met in the first `k` steps is even. -/
def evenRun : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | k + 1, p => p.1 % 2 == 0 && evenRun k (affStep p)

theorem affStep_spec (p : ℕ × ℕ) (q : ℕ) (h : p.1 % 2 = 0) :
    collatzStep (p.1 * q + p.2) = (affStep p).1 * q + (affStep p).2 := by
  obtain ⟨A, B⟩ := p
  obtain ⟨c, rfl⟩ : ∃ c, A = 2 * c := ⟨A / 2, by simp at h; omega⟩
  unfold collatzStep affStep
  split_ifs <;> simp only [Nat.even_iff, Nat.mul_assoc, Nat.mul_div_right _ two_pos] at * <;> omega

theorem iterate_spec (k : ℕ) : ∀ (p : ℕ × ℕ) (q : ℕ), evenRun k p = true →
    collatzStep^[k] (p.1 * q + p.2) = (affStep^[k] p).1 * q + (affStep^[k] p).2 := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p q h
    simp only [evenRun, Bool.and_eq_true, beq_iff_eq] at h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, affStep_spec p q h.1, ih _ q h.2]

theorem bern (m : ℕ) : ∀ o : ℕ, (m + 1) ^ o * (m - o) ≤ m ^ (o + 1) := by
  intro o
  induction o with
  | zero => simp
  | succ o ih =>
    rcases Nat.lt_or_ge m (o + 1) with h | h
    · have h0 : m - (o + 1) = 0 := by omega
      rw [h0, mul_zero]
      exact Nat.zero_le _
    · have hx : m - o = (m - (o + 1)) + 1 := by omega
      have hx2 : m - (o + 1) ≤ m := Nat.sub_le _ _
      have h2 : (m + 1) * (m - (o + 1)) ≤ m * (m - o) := by
        rw [hx, add_one_mul, mul_add_one]
        exact Nat.add_le_add_left hx2 _
      calc (m + 1) ^ (o + 1) * (m - (o + 1)) = (m + 1) ^ o * ((m + 1) * (m - (o + 1))) := by ring
        _ ≤ (m + 1) ^ o * (m * (m - o)) := Nat.mul_le_mul_left _ h2
        _ = m * ((m + 1) ^ o * (m - o)) := by ring
        _ ≤ m * m ^ (o + 1) := Nat.mul_le_mul_left _ ih
        _ = m ^ (o + 1 + 1) := by ring

theorem ineq : ∀ n e o : ℕ, 0 < n → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    3 * n * (2 ^ e - 3 ^ o) ≤ o * 2 ^ e := by
  intro n e o hn _h3 h
  have hb := bern (3 * n) o
  have h1 : 2 ^ e * (3 * n) ^ o ≤ 3 ^ o * (3 * n + 1) ^ o := by
    rw [mul_pow]
    calc 2 ^ e * (3 ^ o * n ^ o) = 3 ^ o * (2 ^ e * n ^ o) := by ring
      _ ≤ 3 ^ o * (3 * n + 1) ^ o := Nat.mul_le_mul_left _ h
  have h2 : (3 * n) ^ o * (2 ^ e * (3 * n - o)) ≤ (3 * n) ^ o * (3 ^ o * (3 * n)) := by
    calc (3 * n) ^ o * (2 ^ e * (3 * n - o)) = (2 ^ e * (3 * n) ^ o) * (3 * n - o) := by ring
      _ ≤ (3 ^ o * (3 * n + 1) ^ o) * (3 * n - o) := Nat.mul_le_mul_right _ h1
      _ = 3 ^ o * ((3 * n + 1) ^ o * (3 * n - o)) := by ring
      _ ≤ 3 ^ o * (3 * n) ^ (o + 1) := Nat.mul_le_mul_left _ hb
      _ = (3 * n) ^ o * (3 ^ o * (3 * n)) := by ring
  have h4 := Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega : 0 < 3 * n) o)
  rw [mul_tsub] at h4 ⊢
  rw [show 3 * n * 2 ^ e = 2 ^ e * (3 * n) by ring, show 3 * n * 3 ^ o = 3 ^ o * (3 * n) by ring,
    show o * 2 ^ e = 2 ^ e * o by ring]
  generalize 2 ^ e * (3 * n) = A at h4 ⊢
  generalize 3 ^ o * (3 * n) = B at h4 ⊢
  generalize 2 ^ e * o = C at h4 ⊢
  omega

theorem descent : ∀ n : ℕ, n % 256 ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ) →
    ∃ s : ℕ, s ≤ 13 ∧ collatzStep^[s] n < n := by
  intro n h
  have cert : evenRun 13 (256, n % 256) = true ∧ (affStep^[13] (256, n % 256)).1 < 256 ∧
      (affStep^[13] (256, n % 256)).2 < n % 256 := by
    revert h; generalize n % 256 = r; revert r; decide +kernel
  have e := iterate_spec 13 (256, n % 256) (n / 256) cert.1
  dsimp only at e
  rw [Nat.div_add_mod] at e
  refine ⟨13, le_refl _, ?_⟩
  have := Nat.mul_le_mul_right (n / 256) cert.2.1.le
  have := Nat.div_add_mod n 256
  omega

end OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2.H1 := ⟨ineq, descent⟩
