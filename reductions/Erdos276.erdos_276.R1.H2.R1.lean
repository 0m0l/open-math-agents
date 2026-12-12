import OMAReductions.R_Erdos276_erdos_276_R1

namespace OMA.R_Erdos276_erdos_276_R1_H2_R1

/- Ismailescu and Son, A New Kind of Fibonacci-Like Sequence of Composite
Numbers, Theorem 3 and Table 2. The common multiple of the ranks is 5040. -/
/-- Finite certificate for the even positions. Each divisor can be taken
from Table 2 and is smaller than the initial term. -/
def H1 : Prop :=
  let q : ℕ := 129511502555081082458723990740612592095319437933512025195406541068394745828231264515958532145970461367703231950382110924410768870
  ∃ x : ℕ → ℕ, x 0 = 1 + q^2 ∧ x 1 = q * (2 + q) ∧
  (∀ i : ℕ, x (i+2) = x i + x (i+1)) ∧
  ∀ r : ℕ, r < 2520 → ∃ d : ℕ, 2 ≤ d ∧ d < x 0 ∧ d ∣ Nat.fib 5040 ∧ d ∣ x (2*r)

/-- Simultaneous avoidance for the two linear factors of the odd terms. -/
def H2 : Prop :=
  ∃ y : ℕ → ℕ, y 0 = 1 ∧ y 1 = 129511502555081082458723990740612592095319437933512025195406541068394745828231264515958532145970461367703231950382110924410768870 ∧
  (∀ i : ℕ, y (i+2) = y i + y (i+1)) ∧
  ∀ B : ℕ, ∃ n : ℕ, ∀ p : ℕ, p.Prime → p ≤ B →
    ¬ p ∣ y (n+1) ∧ ¬ p ∣ 2*y n + y (n+1)

lemma expandX (x : ℕ → ℕ) (rx : ∀ i : ℕ, x (i+2) = x i + x (i+1)) (i j : ℕ) :
    x (i+j+1) = x i * Nat.fib j + x (i+1) * Nat.fib (j+1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rx, Nat.fib_add_two]
  | more j h k =>
    rw [show x (i+(j+2)+1) = x (i+j+1) + x (i+(j+1)+1) from rx (i+j+1), h, k,
      show Nat.fib (j+2+1) = Nat.fib (j+1) + Nat.fib (j+2) from @Nat.fib_add_two (j+1), @Nat.fib_add_two j]
    ring

lemma pairX (x : ℕ → ℕ) (rx : ∀ i : ℕ, x (i+2) = x i + x (i+1))
    (y : ℕ → ℕ) (ry : ∀ i : ℕ, y (i+2) = y i + y (i+1))
    (a : x 0 = y 0 ^ 2 + y 1 ^ 2) (b : x 1 = y 1 * (2*y 0 + y 1)) (n : ℕ) :
    x (2*n) = y n ^ 2 + y (n+1) ^ 2 ∧
    x (2*n+1) = y (n+1) * (2*y n + y (n+1)) := by
  induction n with
  | zero => exact ⟨a,b⟩
  | succ n ih =>
    rw [Nat.mul_succ, show x (2*n+2+1) = x (2*n+1) + x (2*n+2) from rx (2*n+1),
      show x (2*n+2) = x (2*n) + x (2*n+1) from rx (2*n),
      ih.1, ih.2, show y (n+1+1) = y n + y (n+1) from ry n]
    constructor <;> ring

lemma evenD (x : ℕ → ℕ) (rx : ∀ i : ℕ, x (i+2) = x i + x (i+1))
    (h : ∀ r : ℕ, r < 2520 → ∃ d : ℕ, 2 ≤ d ∧ d < x 0 ∧ d ∣ Nat.fib 5040 ∧ d ∣ x (2*r)) (n : ℕ) :
    ∃ d : ℕ, 2 ≤ d ∧ d < x 0 ∧ d ∣ Nat.fib 5040 ∧ d ∣ x (2*n) := by
  by_cases hn : n < 2520
  · exact h n hn
  obtain ⟨d, hd, lt, hf, hx⟩ := evenD x rx h (n-2520)
  refine ⟨d, hd, lt, hf, ?_⟩
  rw [show 2*n = 2*(n-2520)+5039+1 by omega, expandX x rx]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hf _)
termination_by n

lemma factors (x : ℕ → ℕ) (rx : ∀ i : ℕ, x (i+2) = x i + x (i+1))
    (h : ∀ r : ℕ, r < 2520 → ∃ d : ℕ, 2 ≤ d ∧ d < x 0 ∧ d ∣ Nat.fib 5040 ∧ d ∣ x (2*r))
    (y : ℕ → ℕ) (ry : ∀ i : ℕ, y (i+2) = y i + y (i+1)) (lb : 2 ≤ y 1)
    (odd : ∀ n : ℕ, x (2*n+1) = y (n+1) * (2*y n + y (n+1))) (m : ℕ) :
    ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u*v = x m := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨d, hd, lt, _, hv⟩ := evenD x rx h n
    have le : x 0 ≤ x (2*n) := by
      clear hd lt hv
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Nat.mul_succ, show x (2*n+2) = x (2*n) + x (2*n+1) from rx (2*n)]
        exact ih.trans (Nat.le_add_right _ _)
    obtain ⟨v, he⟩ := hv
    refine ⟨d, v, hd, ?_, he.symm⟩
    by_contra! small
    have := Nat.mul_le_mul_left d (show v ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  · have hy : 2 ≤ y (n+1) := by
      induction n with
      | zero => exact lb
      | succ n ih => rw [ry n]; exact ih.trans (Nat.le_add_left _ _)
    exact ⟨_, _, hy, hy.trans (Nat.le_add_left _ _), (odd n).symm⟩

theorem main : H1 → H2 → OMA.R_Erdos276_erdos_276_R1.H2 := by
  rintro ⟨x, x0, x1, rx, h⟩ ⟨y, y0, y1, ry, g⟩
  have odd (n : ℕ) : x (2*n+1) = y (n+1) * (2*y n + y (n+1)) := by
    apply (pairX x rx y ry _ _ n).2
    · rw [y0, y1, x0, one_pow]
    · rw [y0, y1, x1, mul_one]
  have lb : 2 ≤ y 1 := by rw [y1]; decide
  have fac := factors x rx h y ry lb odd
  refine ⟨x 0, x 1, fac 0, ?_, ?_⟩
  · intro k
    rw [← expandX x rx 0 k]
    exact fac _
  · intro S hp
    obtain ⟨n, hn⟩ := g (S.sup id)
    right
    refine ⟨2*n, ?_⟩
    rw [← expandX x rx 0 (2*n), Nat.zero_add, odd n]
    intro p hmem
    obtain ⟨a,b⟩ := hn p (hp p hmem) (Finset.le_sup (f := id) hmem)
    exact fun hd => ((hp p hmem).dvd_mul.mp hd).elim a b

end OMA.R_Erdos276_erdos_276_R1_H2_R1
