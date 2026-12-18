import OMAReductions.R_oeis_a279522_R1
import Mathlib

/-!
# The norm-39 quaternion for A279522

Left or right multiplication by `1 + 2i + 3j + 5k` converts a suitable
three-square representation of `39n - m^4` into a quaternion of norm
`n` with weighted coordinate sum `m^2`. The bound `38n ≤ m^4` forces
each of its four coordinates to be nonnegative by Cauchy–Schwarz.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

namespace OMA.R_oeis_a279522_R1_H2_R1

open OMA.S_oeis_a279522

private theorem dot_bound (p q r x y z : ℤ) :
    (p*x + q*y + r*z)^2 ≤ (p^2 + q^2 + r^2) * (x^2 + y^2 + z^2) := by
  nlinarith only [sq_nonneg (p*y-q*x), sq_nonneg (p*z-r*x), sq_nonneg (q*z-r*y)]

private theorem coordinate_nonneg {v x y z d p q r t n : ℤ}
    (hd : 0 < d) (ht : 0 ≤ t) (hcoeff : p^2 + q^2 + r^2 ≤ 38)
    (hN : v^2 + x^2 + y^2 + z^2 = n) (hT : d*v + (p*x + q*y + r*z) = t)
    (hclose : 38*n ≤ t^2) : 0 ≤ v := by
  by_contra! hneg
  have hlt : t < p*x + q*y + r*z := by nlinarith only [hT, mul_neg_of_pos_of_neg hd hneg]
  have hsq := pow_lt_pow_left₀ hlt ht (by decide : 2 ≠ 0)
  have hc := mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ x^2 + y^2 + z^2 by positivity)
  nlinarith only [hsq, dot_bound p q r x y z, hc, hN, hclose, sq_nonneg v]

/-- An integral norm-39 quaternion factorization, with prescribed real part
of the product. The output coordinates may have either sign. -/
def H1 : Prop :=
  ∀ n t a b c : ℤ, t % 39 = 13 → t ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 39 * n →
    ∃ q : Quaternion ℤ, Quaternion.normSq q = n ∧
      q.re + 2 * q.imI + 3 * q.imJ + 5 * q.imK = t

/-- A fourth power in the narrow interval gives an admissible three-square
remainder for every sufficiently large even input in the primitive range. -/
def H2 : Prop :=
  ∀ n : ℕ, 110000000000000 ≤ n → Even n → ¬16 ∣ n →
    ∃ m a b c : ℕ, m ^ 2 % 39 = 13 ∧ 38 * n ≤ m ^ 4 ∧
      m ^ 4 + a ^ 2 + b ^ 2 + c ^ 2 = 39 * n

/-- The outstanding finite range after quaternion descent. -/
def H3 : Prop :=
  ∀ n : ℕ, n < 110000000000000 → Even n → ¬16 ∣ n → n ≠ 28 →
    ∃ w x y z : ℕ, P n w x y z

/-- The two quaternion and three-square inputs alone settle the entire tail. -/
theorem large_even (factor : H1) (shell : H2) {n : ℕ} (h : 110000000000000 ≤ n)
    (hn : Even n) (h16 : ¬16 ∣ n) : ∃ w x y z : ℕ, P n w x y z := by
  obtain ⟨m, a, b, c, hm, close, hs⟩ := shell n h hn h16
  have hmod : (m : ℤ)^2 % 39 = 13 := by exact_mod_cast hm
  obtain ⟨q, hN, hT⟩ := factor n ((m : ℤ)^2) a b c hmod (by
    rw [← pow_mul]
    exact_mod_cast hs)
  rw [Quaternion.normSq_def'] at hN
  have hclose : 38*(n : ℤ) ≤ ((m : ℤ)^2)^2 := by rw [← pow_mul]; exact_mod_cast close
  have ht := sq_nonneg (m : ℤ)
  have hw := coordinate_nonneg (v := q.re) (d := 1) (p := 2) (q := 3) (r := 5)
    (by decide) ht (by decide) hN (by linarith only [hT]) hclose
  have hx := coordinate_nonneg (v := q.imI) (x := q.re) (y := q.imJ) (z := q.imK)
    (d := 2) (p := 1) (q := 3) (r := 5) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  have hy := coordinate_nonneg (v := q.imJ) (x := q.re) (y := q.imI) (z := q.imK)
    (d := 3) (p := 1) (q := 2) (r := 5) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  have hz := coordinate_nonneg (v := q.imK) (x := q.re) (y := q.imI) (z := q.imJ)
    (d := 5) (p := 1) (q := 2) (r := 3) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  refine ⟨q.re.toNat, q.imI.toNat, q.imJ.toNat, q.imK.toNat, ?_, m, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg, hw, hx, hy, hz] using hN
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg, hw, hx, hy, hz, ← pow_two] using hT

theorem main : H1 → H2 → H3 → OMA.R_oeis_a279522_R1.H2 := by
  intro factor shell small n hn h16 h28
  rcases Nat.lt_or_ge n 110000000000000 with h | h
  · exact small n h hn h16 h28
  · exact large_even factor shell h hn h16

end OMA.R_oeis_a279522_R1_H2_R1
