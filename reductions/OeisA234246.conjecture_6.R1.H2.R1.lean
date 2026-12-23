import OMAReductions.R_OeisA234246_conjecture_6_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

-- Credit: @bravehon8690

namespace OMA.R_OeisA234246_conjecture_6_R1_H2_R1

/-- Finite range, allowing unrestricted odd witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 50000 → Odd n →
    n ∉ ([9, 15, 19, 29, 31, 37, 65, 91, 101, 235] : List ℕ) →
    ∃ u v m : ℕ, Odd u ∧ Odd v ∧ n = 2 * u + v ∧
      u.totient + v.totient = m * (m + 1)

/-- A simultaneous prime-values problem. Fix the two small factors A+1, B+1.
As m varies, the displayed equations uniquely prescribe P and Q by division
by D. We ask for integral values with both P+1 and Q+1 prime.
This stronger sufficient condition was tested for odd n in (50000, 1000000).
It is not asserted for small n (for example it fails at 41789). -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Odd n →
    ∃ A B m P Q : ℕ,
      let x := 2 * (A + 1)
      let y := B + 1
      let N := n - (x + y)
      let T := m * (m + 1)
      let D := A * (B - 1) + 2 * B
      x + y ≤ n ∧ 2 ≤ A ∧ 2 ≤ B ∧ A < P ∧ B < Q ∧
      (A + 1).Prime ∧ (B + 1).Prime ∧ (P + 1).Prime ∧ (Q + 1).Prime ∧
      D * P + y * T = B * N ∧ D * Q + A * N = x * T

/-- Invert the two numerator identities without truncated subtraction. -/
theorem recover {x y A B D P Q N T : ℕ} (pos : 0 < D)
    (det : D + y * A = x * B)
    (hp : D * P + y * T = B * N) (hq : D * Q + A * N = x * T) :
    x * P + y * Q = N ∧ A * P + B * Q = T := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left pos
    apply Nat.add_left_cancel (n := y * (x * T))
    calc
      _ = x * (D * P + y * T) + y * (D * Q) := by ring
      _ = (D + y * A) * N + y * (D * Q) := by rw [hp, det]; ring
      _ = y * (D * Q + A * N) + D * N := by ring
      _ = _ := by rw [hq]
  · apply Nat.eq_of_mul_eq_mul_left pos
    apply Nat.add_left_cancel (n := A * (B * N))
    calc
      _ = B * (D * Q + A * N) + A * (D * P) := by ring
      _ = (D + y * A) * T + A * (D * P) := by rw [hq, det]; ring
      _ = A * (D * P + y * T) + D * T := by ring
      _ = _ := by rw [hp]

theorem pair {a p : ℕ} (ha : 2 ≤ a) (hlt : a < p)
    (h : (a + 1).Prime) (k : (p + 1).Prime) :
    Odd ((a + 1) * (p + 1)) ∧ ((a + 1) * (p + 1)).totient = a * p := by
  constructor
  · exact (h.odd_of_ne_two (by omega)).mul (k.odd_of_ne_two (by omega))
  · rw [Nat.totient_mul ((Nat.coprime_primes h k).mpr (by omega)),
        Nat.totient_prime h, Nat.totient_prime k]
    simp

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R1.H2 := by
  intro small large n hn ho he
  by_cases cut : n ≤ 50000
  · exact small n hn cut ho he
  obtain ⟨A, B, m, P, Q, bound, ha, hb, ap, bq, a, b, p, q, hp, hq⟩ :=
    large n (by omega) ho
  obtain ⟨ou, tu⟩ := pair ha ap a p
  obtain ⟨ov, tv⟩ := pair hb bq b q
  have det : A * (B - 1) + 2 * B + (B + 1) * A = 2 * (A + 1) * B := by
    calc
      _ = A * ((B - 1) + 1) + 2 * B + B * A := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ B)]; ring
  obtain ⟨sum, tot⟩ := recover (by omega) det hp hq
  refine ⟨(A+1)*(P+1), (B+1)*(Q+1), m, ou, ov, ?_, by rw [tu, tv, tot]⟩
  calc
    n = n - (2 * (A + 1) + (B + 1)) + (2 * (A + 1) + (B + 1)) :=
      (Nat.sub_add_cancel bound).symm
    _ = _ := by rw [← sum]; ring

end OMA.R_OeisA234246_conjecture_6_R1_H2_R1
