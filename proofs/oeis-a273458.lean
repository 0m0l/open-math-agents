import OMAStatements.S_oeis_a273458

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from reductions/oeis-a273458.R1.lean (credit: @dogaozden).
namespace A273458Bridge
open OMA.S_oeis_a273458

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
    |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
    |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3)

end A273458Bridge

-- Adapted from proofs/oeis-a273458.R1.H1.lean, blob ea1a95cc1e37300570f28f26e0e436e9748de512.
namespace Child0

namespace OMA.A273458Sol

def P (n : ℕ) : Prop :=
  ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
    |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3

def check (n : ℕ) (x y z w : ℤ) (m : ℕ) : Bool :=
  decide (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
    |z| ≤ x ∧ |z| ≤ |w| ∧ x - y + z + w = (m : ℤ) ^ 3)

def row (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  check n (r.1 : ℤ) (r.2.1 : ℤ) ((r.2.2.1 : ℤ) - 20) ((r.2.2.2.1 : ℤ) - 20) r.2.2.2.2

def ok : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, r :: t => row n r && ok (n + 1) t

theorem row_spec (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) (h : row n r = true) : P n := by
  obtain ⟨a, b, c, d, m⟩ := r
  simp only [row, check, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨_, _, _, _, h1, h2, h3, h4, h5, m, h6⟩

theorem ok_spec : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (n : ℕ), ok n l = true →
    ∀ k, n ≤ k → k < n + l.length → P k
  | [], n, _, k, h1, h2 => by simp at h2; omega
  | r :: t, n, h, k, h1, h2 => by
    simp only [ok, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact row_spec _ r h.1
    · exact ok_spec t (n + 1) h.2 k (by omega) (by simp at h2; omega)

def t0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 20, 20, 0),
  (0, 0, 20, 21, 1),
  (1, 0, 20, 19, 0),
  (1, 0, 19, 21, 1),
  (1, 1, 19, 21, 0),
  (2, 0, 20, 19, 1),
  (1, 0, 21, 18, 0),
  (1, 1, 19, 22, 1),
  (2, 0, 20, 18, 0),
  (2, 0, 21, 18, 1),
  (2, 1, 21, 18, 0),
  (3, 0, 19, 19, 1),
  (3, 1, 19, 19, 0),
  (2, 1, 18, 22, 1),
  (2, 0, 21, 17, 0),
  (3, 1, 21, 18, 1),
  (2, 2, 18, 22, 0),
  (2, 0, 22, 17, 1),
  (2, 1, 22, 17, 0),
  (3, 0, 21, 17, 1),
  (3, 1, 21, 17, 0),
  (2, 2, 18, 23, 1),
  (3, 0, 22, 23, 2),
  (3, 1, 22, 17, 1),
  (2, 0, 22, 24, 2),
  (4, 0, 20, 17, 1),
  (3, 0, 21, 24, 2),
  (4, 1, 21, 17, 1),
  (3, 1, 23, 23, 2),
  (3, 0, 22, 16, 1),
  (2, 0, 21, 25, 2),
  (3, 2, 17, 23, 1),
  (4, 0, 20, 24, 2),
  (4, 0, 21, 16, 1),
  (2, 1, 22, 25, 2),
  (3, 1, 23, 16, 1),
  (3, 1, 21, 25, 2),
  (4, 1, 22, 16, 1),
  (1, 0, 21, 26, 2),
  (5, 2, 21, 17, 1),
  (2, 0, 20, 26, 2),
  (5, 0, 20, 16, 1),
  (2, 1, 21, 26, 2),
  (3, 0, 23, 15, 1),
  (3, 1, 23, 15, 0),
  (4, 0, 22, 15, 1),
  (3, 0, 19, 26, 2),
  (5, 3, 22, 17, 1),
  (2, 2, 22, 26, 2),
  (5, 2, 22, 16, 1),
  (1, 0, 20, 27, 2),
  (4, 1, 23, 15, 1),
  (1, 1, 21, 27, 2),
  (6, 0, 19, 16, 1),
  (2, 0, 19, 27, 2),
  (5, 1, 22, 15, 1),
  (4, 0, 18, 26, 2),
  (4, 3, 16, 24, 1),
  (2, 2, 21, 27, 2),
  (5, 3, 23, 16, 1),
  (3, 1, 19, 27, 2),
  (4, 0, 23, 14, 1),
  (3, 0, 18, 27, 2),
  (5, 2, 23, 15, 1),
  (0, 0, 20, 28, 2),
  (5, 0, 22, 14, 1),
  (1, 0, 19, 28, 2),
  (7, 0, 17, 17, 1),
  (3, 3, 21, 27, 2),
  (4, 1, 24, 14, 1),
  (2, 1, 19, 28, 2),
  (5, 1, 23, 14, 1),
  (2, 0, 18, 28, 2),
  (4, 4, 16, 25, 1),
  (4, 0, 17, 27, 2),
  (5, 3, 24, 15, 1),
  (7, 1, 19, 15, 0),
  (6, 1, 22, 14, 1),
  (3, 1, 18, 28, 2),
  (6, 3, 23, 15, 1),
  (6, 2, 18, 26, 2),
  (4, 0, 24, 13, 1),
  (3, 0, 17, 28, 2),
  (5, 0, 23, 13, 1),
  (1, 1, 19, 29, 2),
  (6, 2, 23, 14, 1),
  (5, 3, 24, 14, 0),
  (7, 1, 21, 14, 1),
  (4, 2, 18, 28, 2),
  (6, 0, 22, 13, 1),
  (2, 1, 18, 29, 2),
  (5, 1, 24, 13, 1),
  (7, 5, 23, 23, 2),
  (6, 4, 24, 15, 1),
  (5, 2, 24, 13, 0),
  (5, 3, 25, 14, 1),
  (4, 0, 16, 28, 2),
  (6, 3, 24, 14, 1),
  (3, 2, 18, 29, 2),
  (7, 0, 21, 13, 1)]

def t1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3, 1, 17, 29, 2),
  (8, 0, 19, 14, 1),
  (5, 2, 17, 28, 2),
  (5, 2, 25, 13, 1),
  (6, 0, 22, 12, 0),
  (5, 0, 24, 12, 1),
  (5, 1, 16, 28, 2),
  (9, 1, 17, 16, 1),
  (5, 3, 25, 13, 0),
  (6, 0, 23, 12, 1),
  (4, 2, 17, 29, 2),
  (5, 5, 15, 26, 1),
  (2, 2, 18, 30, 2),
  (6, 4, 25, 14, 1),
  (4, 1, 16, 29, 2),
  (5, 1, 25, 12, 1),
  (7, 3, 17, 27, 2),
  (6, 1, 24, 12, 1),
  (5, 2, 25, 12, 0),
  (6, 3, 25, 13, 1),
  (6, 2, 16, 28, 2),
  (8, 2, 22, 13, 1),
  (3, 2, 17, 30, 2),
  (7, 1, 23, 12, 1),
  (5, 3, 17, 29, 2),
  (8, 4, 23, 14, 1),
  (5, 2, 16, 29, 2),
  (9, 3, 21, 14, 1),
  (8, 0, 20, 12, 0),
  (6, 2, 25, 12, 1),
  (7, 4, 24, 13, 0),
  (5, 0, 25, 11, 1),
  (5, 1, 15, 29, 2),
  (6, 0, 24, 11, 1),
  (4, 3, 17, 30, 2),
  (7, 5, 25, 14, 1),
  (4, 2, 16, 30, 2),
  (6, 4, 26, 13, 1),
  (7, 3, 16, 28, 2),
  (7, 0, 23, 11, 1),
  (7, 1, 23, 11, 0),
  (8, 2, 23, 12, 1),
  (6, 3, 16, 29, 2),
  (6, 1, 25, 11, 1),
  (6, 6, 14, 26, 0),
  (6, 3, 26, 12, 1),
  (6, 2, 15, 29, 2),
  (7, 1, 24, 11, 1),
  (3, 3, 17, 31, 2),
  (8, 0, 22, 11, 1),
  (5, 0, 25, 10, 0),
  (9, 5, 23, 14, 1),
  (6, 0, 24, 10, 0),
  (8, 3, 24, 12, 1),
  (5, 2, 15, 30, 2),
  (8, 1, 23, 11, 1),
  (9, 7, 21, 25, 2),
  (6, 2, 26, 11, 1),
  (7, 0, 23, 10, 0),
  (7, 2, 25, 11, 1),
  (8, 4, 16, 28, 2),
  (6, 0, 25, 10, 1),
  (4, 3, 16, 31, 2),
  (8, 5, 25, 13, 1),
  (7, 3, 15, 29, 2),
  (7, 0, 24, 10, 1),
  (7, 1, 24, 10, 0),
  (9, 1, 22, 11, 1),
  (6, 4, 16, 30, 2),
  (8, 4, 25, 12, 1),
  (6, 3, 15, 30, 2),
  (9, 5, 24, 13, 1),
  (11, 1, 15, 15, 0),
  (6, 1, 26, 10, 1),
  (7, 5, 26, 12, 0),
  (7, 1, 25, 10, 1),
  (6, 2, 14, 30, 2),
  (9, 4, 24, 12, 1),
  (5, 4, 16, 31, 2),
  (8, 3, 25, 11, 1),
  (5, 3, 15, 31, 2),
  (8, 1, 24, 10, 1),
  (6, 0, 25, 9, 0),
  (7, 6, 13, 27, 1),
  (8, 2, 24, 10, 0),
  (8, 6, 26, 13, 1),
  (7, 0, 24, 9, 0),
  (7, 5, 27, 12, 1),
  (13, 3, 21, 17, 2),
  (7, 2, 26, 10, 1),
  (7, 4, 15, 30, 2),
  (9, 1, 23, 10, 1),
  (4, 4, 16, 32, 2),
  (6, 0, 26, 9, 1),
  (6, 1, 26, 9, 0),
  (7, 0, 25, 9, 1),
  (7, 1, 25, 9, 0),
  (8, 4, 26, 11, 1),
  (6, 4, 15, 31, 2),
  (10, 3, 23, 11, 1)]

def t2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (8, 6, 26, 12, 0),
  (8, 0, 24, 9, 1),
  (6, 3, 14, 31, 2),
  (9, 4, 25, 11, 1),
  (7, 5, 27, 11, 0),
  (10, 1, 22, 10, 1),
  (8, 5, 26, 11, 0),
  (7, 1, 26, 9, 1),
  (10, 2, 22, 10, 0),
  (8, 3, 26, 10, 1),
  (5, 4, 15, 32, 2),
  (7, 7, 13, 28, 1),
  (9, 1, 23, 9, 0),
  (8, 6, 27, 12, 1),
  (7, 4, 27, 10, 0),
  (9, 3, 25, 10, 1),
  (6, 0, 26, 8, 0),
  (9, 6, 26, 12, 1),
  (7, 0, 25, 8, 0),
  (8, 5, 27, 11, 1),
  (7, 5, 15, 31, 2),
  (11, 0, 20, 10, 1),
  (7, 4, 14, 31, 2),
  (7, 2, 27, 9, 1),
  (8, 0, 24, 8, 0),
  (8, 2, 26, 9, 1),
  (8, 7, 27, 12, 0),
  (11, 4, 23, 11, 1),
  (7, 3, 13, 31, 2),
  (7, 0, 26, 8, 1),
  (6, 5, 15, 32, 2),
  (9, 2, 25, 9, 1),
  (6, 4, 14, 32, 2),
  (8, 0, 25, 8, 1),
  (8, 1, 25, 8, 0),
  (11, 7, 24, 13, 1),
  (9, 3, 25, 9, 0),
  (11, 6, 24, 12, 1),
  (8, 5, 27, 10, 0),
  (11, 3, 23, 10, 1),
  (10, 10, 22, 26, 2),
  (8, 7, 12, 28, 1),
  (9, 1, 24, 8, 0),
  (7, 1, 27, 8, 1),
  (5, 5, 15, 33, 2),
  (8, 1, 26, 8, 1),
  (7, 2, 27, 8, 0),
  (9, 3, 26, 9, 1),
  (8, 2, 26, 8, 0),
  (8, 0, 28, 31, 3),
  (8, 4, 13, 31, 2),
  (9, 0, 27, 31, 3),
  (11, 1, 27, 11, 2),
  (8, 5, 28, 10, 1),
  (7, 0, 26, 7, 0),
  (9, 5, 27, 10, 1),
  (8, 8, 12, 28, 0),
  (8, 0, 27, 32, 3),
  (7, 4, 13, 32, 2),
  (11, 7, 25, 12, 1),
  (9, 7, 27, 11, 0),
  (8, 2, 27, 8, 1),
  (9, 0, 29, 10, 2),
  (9, 1, 29, 30, 3),
  (8, 6, 28, 10, 0),
  (8, 4, 28, 9, 1),
  (6, 5, 14, 33, 2),
  (7, 0, 27, 33, 3),
  (7, 1, 27, 7, 0),
  (8, 0, 26, 33, 3),
  (8, 1, 26, 7, 0),
  (10, 1, 27, 31, 3),
  (10, 6, 14, 30, 2),
  (8, 1, 28, 32, 3),
  (8, 5, 28, 9, 0),
  (9, 0, 25, 33, 3),
  (9, 1, 25, 7, 0),
  (10, 8, 27, 12, 1),
  (10, 0, 23, 7, 0),
  (10, 7, 27, 11, 1),
  (8, 6, 14, 32, 2),
  (7, 0, 26, 34, 3),
  (8, 5, 13, 32, 2),
  (8, 1, 27, 33, 3),
  (15, 5, 23, 15, 2),
  (8, 0, 25, 34, 3),
  (8, 2, 27, 7, 0),
  (9, 1, 26, 33, 3),
  (8, 4, 12, 32, 2),
  (10, 2, 28, 31, 3),
  (7, 6, 14, 33, 2),
  (9, 5, 28, 9, 1),
  (7, 5, 13, 33, 2),
  (9, 0, 24, 34, 3),
  (7, 0, 27, 6, 0),
  (7, 1, 27, 34, 3),
  (8, 0, 26, 6, 0),
  (6, 0, 26, 35, 3),
  (10, 2, 25, 7, 0),
  (7, 0, 25, 35, 3),
  (11, 1, 23, 7, 0)]

def tab : List (ℕ × ℕ × ℕ × ℕ × ℕ) := t0 ++ t1 ++ t2

theorem tab_len : tab.length = 301 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tab_ok : ok 0 tab = true := by decide +kernel

end OMA.A273458Sol

theorem result : A273458Bridge.H1 := by
  intro n hn
  exact OMA.A273458Sol.ok_spec OMA.A273458Sol.tab 0 OMA.A273458Sol.tab_ok n (Nat.zero_le n)
    (by rw [OMA.A273458Sol.tab_len]; omega)

end Child0

-- Adapted from proofs/oeis-a273458.R1.H2.lean, blob 60ae87d02aa25cdca5fe564e014fa2b254c999ab.
namespace Child1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/261682 (proofs/oeis-a273458.lean, @asieke)

/-!
# Ordered four squares with a cube linear form

The three-square theorem is from proofs/oeis-a273458.R2.H1.lean.
The even case, row identity and ordered_rows are from @ordinarybob's
reductions/oeis-a273458.R2.lean (PR 148301).

For odd n at least 15625, choose a cube s in {1, 27, 125} so that
D = 4n − s² is ±1 modulo 5. Its three-square representations have
odd coordinates. If the Hadamard construction always fails, every
positive triple (x,y,z) must satisfy
* x+y+z ≡ s modulo 4,
* x > s and x < s+y+z, also after any permutation.

Rotate any pair for which (3x+4y)/5 is integral. The congruence fixes
the sign of (3y−4x)/5, and the inequalities force x to be the smallest
coordinate. Checking residues modulo 5 shows that with x smallest
both pairs (x,y) and (x,z) can be rotated. The new smallest entry is
a = (3y−4x)/5. Comparing z−3a and z−3x proves inductively that
every power of five divides y−3x. This forces D = 19t², t > 1,
with every representation a permutation of (t,3t,3t) up to signs.
A quaternion of norm p for a prime divisor p of t produces further
representations, contradicting the forced common divisor.

For small odd n, the kernel checks explicit witnesses with score 1.
Each block packs 256 rows, each row holding four bytes x,y,z+128,w+128.
-/

-- Legendre's theorem, from the merged proof proofs/oeis-a273458.R2.H1.lean.
/-!
Step oeis-a273458.R2.H1: the hard direction of Legendre's three-square theorem.
This is Legendre's three-square theorem, the hard direction (Legendre 1798, Gauss 1801), proved
here in full by Dirichlet's method: `red` (reduction of positive ternary forms of determinant
one), `of_sqrt` (a form of determinant one taking the value m), `caseE`, `caseO` (Dirichlet's
theorem on primes in progressions and Jacobi reciprocity give the square root), `three_squares`,
`sorted_three`, then the step as `cor`. No table, no kernel computation.
-/

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

theorem cor : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) → ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m :=
  three_squares

end ThreeSquares

-- The even argument and the auxiliary Hadamard identities are taken
-- from reductions/oeis-a273458.R2.lean, with a fresh namespace.
namespace CubeRows

def H1 : Prop :=
  ∀ number : ℕ, (¬ ∃ exponent rest : ℕ, number = 4 ^ exponent * (8 * rest + 7)) →
    ∃ first second third : ℕ, first ^ 2 + second ^ 2 + third ^ 2 = number

theorem ordered_rows (number target largest first second last : ℤ)
    (norm : largest ^ 2 + first ^ 2 + second ^ 2 + last ^ 2 = number)
    (linear : largest + first + second + last = target)
    (negative : last ≤ 0) (balanced : -last ≤ largest)
    (small : min |first| |second| ≤ largest) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = number ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = target := by
  rcases le_total |first| |second| with order | order
  · rw [min_eq_left order] at small
    exact ⟨largest, -last, first, second, by nlinarith only [norm], by omega,
      balanced, small, order, by linarith only [linear]⟩
  · rw [min_eq_right order] at small
    exact ⟨largest, -last, second, first, by nlinarith only [norm], by omega,
      balanced, small, order, by linarith only [linear]⟩

theorem row_norm (divisor offset top middle low first second third fourth : ℤ)
    (row1 : divisor * first = offset + top + middle + low)
    (row2 : divisor * second = offset + top - middle - low)
    (row3 : divisor * third = offset - top + middle - low)
    (row4 : divisor * fourth = offset - top - middle + low) :
    divisor ^ 2 * (first ^ 2 + second ^ 2 + third ^ 2 + fourth ^ 2) =
      4 * (offset ^ 2 + top ^ 2 + middle ^ 2 + low ^ 2) := by
  calc
    _ = (divisor * first) ^ 2 + (divisor * second) ^ 2 +
        (divisor * third) ^ 2 + (divisor * fourth) ^ 2 := by ring
    _ = _ := by rw [row1, row2, row3, row4]; ring

theorem half_transform (number offset top middle low : ℤ)
    (base : 0 ≤ low) (lower : low ≤ middle)
    (nonnegative : 0 ≤ offset) (fits : offset ≤ top)
    (evenSum : 2 ∣ offset + top + middle + low)
    (identity : offset ^ 2 + top ^ 2 + middle ^ 2 + low ^ 2 = number) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = number ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = 2 * offset := by
  let first := (offset + top + middle + low) / 2
  let second := (offset + top - middle - low) / 2
  let third := (offset - top + middle - low) / 2
  let fourth := (offset - top - middle + low) / 2
  have row1 : 2 * first = offset + top + middle + low := by dsimp [first]; omega
  have row2 : 2 * second = offset + top - middle - low := by dsimp [second]; omega
  have row3 : 2 * third = offset - top + middle - low := by dsimp [third]; omega
  have row4 : 2 * fourth = offset - top - middle + low := by dsimp [fourth]; omega
  have norm := row_norm 2 offset top middle low first second third fourth row1 row2 row3 row4
  exact ordered_rows number (2 * offset) first second third fourth (by nlinarith only [norm, identity])
    (by omega) (by omega) (by omega) ((min_le_left _ _).trans (abs_le.mpr ⟨by omega, by omega⟩))

theorem sort_three (first second third number : ℕ)
    (norm : first ^ 2 + second ^ 2 + third ^ 2 = number) :
    ∃ top middle low : ℕ, low ≤ middle ∧ middle ≤ top ∧ top ^ 2 + middle ^ 2 + low ^ 2 = number := by
  rcases le_total first second with orderA | orderA <;>
    rcases le_total second third with orderB | orderB <;>
    rcases le_total first third with orderC | orderC
  all_goals first
    | exact ⟨first, second, third, by omega, by omega, by omega⟩
    | exact ⟨first, third, second, by omega, by omega, by omega⟩
    | exact ⟨second, first, third, by omega, by omega, by omega⟩
    | exact ⟨second, third, first, by omega, by omega, by omega⟩
    | exact ⟨third, first, second, by omega, by omega, by omega⟩
    | exact ⟨third, second, first, by omega, by omega, by omega⟩

private theorem square_mod_two (value : ℤ) : value ^ 2 % 2 = value % 2 := by
  rw [pow_two, Int.mul_emod]
  have cases : value % 2 = 0 ∨ value % 2 = 1 := by omega
  rcases cases with even | odd <;> simp [*]

private theorem lift_three (number offset root top middle low : ℕ)
    (evenNumber : Even number) (lower : low ≤ middle)
    (fits : offset ≤ top) (cube : 2 * offset = root ^ 3)
    (identity : offset ^ 2 + top ^ 2 + middle ^ 2 + low ^ 2 = number) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = (number : ℤ) ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ ∃ score : ℕ,
      high - next + inner + outer = (score : ℤ) ^ 3 := by
  obtain ⟨half, double⟩ := evenNumber
  have castDouble : (number : ℤ) = (half : ℤ) + half := by exact_mod_cast double
  have expressed : (offset : ℤ) ^ 2 + (top : ℤ) ^ 2 + (middle : ℤ) ^ 2 + (low : ℤ) ^ 2 = number := by
    exact_mod_cast identity
  have parity : (2 : ℤ) ∣ (offset : ℤ) + top + middle + low := by
    have parity1 := square_mod_two (offset : ℤ)
    have parity2 := square_mod_two (top : ℤ)
    have parity3 := square_mod_two (middle : ℤ)
    have parity4 := square_mod_two (low : ℤ)
    omega
  obtain ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, linear⟩ :=
    half_transform (number : ℤ) offset top middle low (by positivity) (by exact_mod_cast lower)
      (by positivity) (by exact_mod_cast fits) parity expressed
  refine ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, root, linear.trans ?_⟩
  exact_mod_cast cube

private theorem exceptional_residues (number : ℕ)
    (bad : ∃ exponent rest : ℕ, number = 4 ^ exponent * (8 * rest + 7)) :
    number % 8 = 7 ∨ number % 32 = 28 ∨ number % 128 = 112 ∨ 64 ∣ number := by
  obtain ⟨exponent, rest, rfl⟩ := bad
  rcases exponent with _ | exponent
  · left; simp
  rcases exponent with _ | exponent
  · right; left; change (4 * (8 * rest + 7)) % 32 = 28; omega
  rcases exponent with _ | exponent
  · right; right; left; change (16 * (8 * rest + 7)) % 128 = 112; omega
  · right; right; right
    refine ⟨4 ^ exponent * (8 * rest + 7), ?_⟩
    simp only [pow_succ]
    ring

theorem ordered_even (threeSquares : H1) : ∀ number : ℕ, Even number →
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = (number : ℤ) ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ ∃ score : ℕ,
      high - next + inner + outer = (score : ℤ) ^ 3 := by
  intro number
  induction number using Nat.strong_induction_on with
  | h number earlier =>
    intro even
    by_cases zero : number = 0
    · subst number
      refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, 0, ?_⟩ <;> norm_num
    by_cases scaled : 128 ∣ number
    · obtain ⟨half, scaledEq⟩ := scaled
      let smaller := 2 * half
      have multiple : number = 64 * smaller := by dsimp [smaller]; omega
      have evenSmaller : Even smaller := ⟨half, by dsimp [smaller]; omega⟩
      have decreases : smaller < number := by omega
      obtain ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, root, cube⟩ :=
        earlier smaller decreases evenSmaller
      refine ⟨8 * high, 8 * next, 8 * inner, 8 * outer, ?_, by omega, by omega, ?_, ?_, 2 * root, ?_⟩
      · rw [multiple]; push_cast; nlinarith only [norm]
      · rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (8 : ℤ))]; omega
      · rw [abs_mul, abs_mul, abs_of_nonneg (by decide : 0 ≤ (8 : ℤ))]; omega
      · push_cast; nlinarith only [cube]
    by_cases obstruction : ∃ exponent rest : ℕ, number = 4 ^ exponent * (8 * rest + 7)
    · have residues := exceptional_residues number obstruction
      have evenMod := Nat.even_iff.mp even
      by_cases small : number = 28
      · subst number
        refine ⟨3, 1, 3, 3, ?_, ?_, ?_, ?_, ?_, 2, ?_⟩ <;> norm_num
      have large : 44 ≤ number := by omega
      have admissible : ¬ ∃ exponent rest : ℕ, number - 16 = 4 ^ exponent * (8 * rest + 7) := by
        intro bad
        have other := exceptional_residues (number - 16) bad
        omega
      obtain ⟨first, second, third, norm⟩ := threeSquares (number - 16) admissible
      obtain ⟨top, middle, low, lower, upper, sum⟩ := sort_three first second third _ norm
      have fits : 4 ≤ top := by
        by_contra! smallTop
        have aBound := Nat.pow_le_pow_left (show top ≤ 3 by omega) 2
        have bBound := Nat.pow_le_pow_left (show middle ≤ 3 by omega) 2
        have cBound := Nat.pow_le_pow_left (show low ≤ 3 by omega) 2
        omega
      exact lift_three number 4 2 top middle low even lower fits (by decide) (by omega)
    · obtain ⟨first, second, third, norm⟩ := threeSquares number obstruction
      obtain ⟨top, middle, low, lower, _upper, sum⟩ := sort_three first second third _ norm
      exact lift_three number 0 0 top middle low even lower (Nat.zero_le _) (by decide) (by simpa using sum)


def Sol (n : ℕ) : Prop :=
  ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
    |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3

end CubeRows

namespace CubeRows

structure Setup (n m : ℕ) (s : ℤ) : Prop where
  cube : s = (m : ℤ)^3
  pos : 0 < s
  parity : s % 2 = 1
  size : s^2 ≤ (n : ℤ)
  residue : (4*(n : ℤ) - s^2) % 5 = 1 ∨ (4*(n : ℤ) - s^2) % 5 = 4
  odd : (n : ℤ) % 2 = 1
  fail : ¬ Sol n

structure Shell (n : ℕ) (s x y z : ℤ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  zpos : 0 < z
  norm : s^2 + x^2 + y^2 + z^2 = 4*(n : ℤ)

variable {n m : ℕ} {s x y z : ℤ}

theorem Shell.sym (h : Shell n s x y z) : Shell n s y x z :=
  ⟨h.ypos,h.xpos,h.zpos,by linarith [h.norm]⟩

theorem Shell.flip (h : Shell n s x y z) : Shell n s x z y :=
  ⟨h.xpos,h.zpos,h.ypos,by linarith [h.norm]⟩

theorem Setup.mod8 (h : Setup n m s) : (4*(n : ℤ) - s^2) % 8 = 3 := by
  have ho := h.odd
  have hs := h.parity
  have he : s^2 % 8 = 1 := by
    rw [pow_two,Int.mul_emod]
    have : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
    rcases this with ht|ht|ht|ht <;> rw [ht] <;> decide
  omega

theorem odd_three (a b c : ℤ) (hn : (a^2+b^2+c^2)%8 = 3) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 := by
  have sq (u : ℤ) : (u^2%8=0 ∧ u%2=0) ∨ (u^2%8=1 ∧ u%2=1) ∨
      (u^2%8=4 ∧ u%2=0) := by
    rw [pow_two,Int.mul_emod]
    have hlo : 0 ≤ u%8 := by omega
    have hhi : u%8 < 8 := by omega
    interval_cases h : u%8 <;> norm_num <;> omega
  have := sq a
  have := sq b
  have := sq c
  omega

theorem parity_three (h : Setup n m s) (g : Shell n s x y z) :
    x%2=1 ∧ y%2=1 ∧ z%2=1 :=
  odd_three x y z (by rw [show x^2+y^2+z^2 = 4*(n:ℤ)-s^2 by linarith [g.norm]]; exact h.mod8)

theorem row_fail (h : Setup n m s) (g : s^2+x^2+y^2+z^2 = 4*(n : ℤ))
    (d : 4 ∣ s+x+y+z)
    (cond : s-x-y+z ≤ 0 ∧ -(s-x-y+z) ≤ s+x+y+z ∧ |s+x-y-z| ≤ s+x+y+z) : False := by
  obtain ⟨hx,hy,hz⟩ := odd_three x y z (by rw [show x^2+y^2+z^2 = 4*(n:ℤ)-s^2 by linarith [g]]; exact h.mod8)
  let a := (s+x+y+z)/4
  let b := (s+x-y-z)/4
  let c := (s-x+y-z)/4
  let e := (s-x-y+z)/4
  have ha : 4*a = s+x+y+z := by dsimp [a]; omega
  have hb : 4*b = s+x-y-z := by dsimp [b]; omega
  have hc : 4*c = s-x+y-z := by dsimp [c]; omega
  have he : 4*e = s-x-y+z := by dsimp [e]; omega
  have norm := row_norm 4 s x y z a b c e ha hb hc he
  obtain ⟨u,v,w,t,h1,h2,h3,h4,h5,h6⟩ :=
    ordered_rows n s a b c e (by nlinarith only [norm,g]) (by omega)
      (by omega) (by omega) ((min_le_left _ _).trans (abs_le.mpr (by
        have := abs_le.mp cond.2.2
        omega)))
  exact h.fail ⟨u,v,w,t,h1,h2,h3,h4,h5,m,h6.trans h.cube⟩

theorem bad_sorted (h : Setup n m s) (g : Shell n s x y z)
    (xy : y ≤ x) (yz : z ≤ y) :
    4 ∣ s-x-y-z ∧ s < z ∧ x < s+y+z := by
  have h0 := h.pos
  have hz := g.zpos
  have hs : s ≤ x := by
    by_contra! lt
    nlinarith [h.size,g.norm]
  have nd : ¬4 ∣ s+x+y+z := by
    intro d
    exact row_fail h g.norm d ⟨by omega,by omega,abs_le.mpr (by omega)⟩
  obtain ⟨hoddX,hoddY,hoddZ⟩ := parity_three h g
  have d : 4 ∣ s-x-y-z := by
    obtain ⟨_,_,_⟩ := parity_three h g
    have := h.parity
    omega
  refine ⟨d,?_,?_⟩
  · by_contra! hle
    exact row_fail (x:=x) (y:=y) (z:=-z) h (by nlinarith [g.norm])
      (by omega) ⟨by omega,by omega,abs_le.mpr (by omega)⟩
  · by_contra! hle
    exact row_fail (x:=x) (y:=-z) (z:=y) h (by nlinarith [g.norm])
      (by omega) ⟨by omega,by omega,abs_le.mpr (by omega)⟩

theorem bad (h : Setup n m s) (g : Shell n s x y z) :
    4 ∣ s-x-y-z ∧ s < x ∧ x < s+y+z := by
  rcases le_total x y with h1|h1 <;>
    rcases le_total y z with h2|h2 <;>
    rcases le_total x z with h3|h3
  all_goals first
    | have := bad_sorted h g (by omega) (by omega); omega
    | have := bad_sorted h g.sym (by omega) (by omega); omega
    | have := bad_sorted h g.flip (by omega) (by omega); omega
    | have := bad_sorted h g.sym.flip (by omega) (by omega); omega
    | have := bad_sorted h g.flip.sym (by omega) (by omega); omega
    | have := bad_sorted h g.sym.flip.sym (by omega) (by omega); omega

end CubeRows

namespace CubeRows

variable {n m : ℕ} {s x y z : ℤ}

def Center (n : ℕ) (s x y z : ℤ) : Prop :=
  Shell n s x y z ∧ x < y ∧ x < z

theorem Center.flip (g : Center n s x y z) : Center n s x z y :=
  ⟨g.1.flip,g.2.2,g.2.1⟩

theorem turn (h : Setup n m s) (g : Shell n s x y z)
    (key : (3*x+4*y)%5 = 0) :
    Center n s x y z ∧ ∃ a b : ℤ, Center n s a b z ∧ 5*a = 3*y-4*x := by
  let a := (3*y-4*x)/5
  let b := (3*x+4*y)/5
  have ha : 5*a = 3*y-4*x := by dsimp [a]; omega
  have hb : 5*b = 3*x+4*y := by dsimp [b]; omega
  have bp : 0 < b := by have := g.xpos; have := g.ypos; omega
  have norm : s^2+a^2+b^2+z^2 = 4*(n : ℤ) := by
    apply mul_left_cancel₀ (show (25:ℤ) ≠ 0 by decide)
    linear_combination 25*g.norm + (5*a+3*y-4*x)*ha + (5*b+3*x+4*y)*hb
  obtain ⟨hx,hy,_⟩ := parity_three h g
  have gp : Shell n s |a| b z :=
    ⟨abs_pos.mpr (by omega),bp,g.zpos,by rw [sq_abs]; exact norm⟩
  have h1 := bad h g
  have h2 := bad h g.sym
  have h4 := bad h gp
  have h3 := bad h gp.sym
  have ap : 0 < a := by
    by_contra! hn
    rw [abs_of_nonpos hn] at h3
    omega
  rw [abs_of_pos ap] at gp h3 h4
  have := h.pos
  have := g.xpos
  exact ⟨⟨g,by omega,by omega⟩,a,b,⟨gp,by omega,by omega⟩,ha⟩

theorem pick (h : Setup n m s) (g : Shell n s x y z) :
    (3*x+4*y)%5=0 ∨ (3*y+4*x)%5=0 ∨ (3*y+4*z)%5=0 ∨ (3*z+4*y)%5=0 ∨ (3*z+4*x)%5=0 := by
  have check : ∀ a b c : Fin 5,
      (((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2)%5=1 ∨ ((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2)%5=4) →
      (3*(a:ℤ)+4*(b:ℤ))%5=0 ∨ (3*(b:ℤ)+4*(a:ℤ))%5=0 ∨ (3*(b:ℤ)+4*(c:ℤ))%5=0 ∨
      (3*(c:ℤ)+4*(b:ℤ))%5=0 ∨ (3*(c:ℤ)+4*(a:ℤ))%5=0 := by decide +kernel
  let r (v : ℤ) : Fin 5 := ⟨(v%5).toNat,by omega⟩
  have er (v : ℤ) : ((r v : Fin 5) : ℤ) = v%5 := by simp [r]; omega
  have sq (v : ℤ) : ((r v : Fin 5) : ℤ)^2%5 = v^2%5 := by
    rw [er,pow_two,pow_two,← Int.mul_emod]
  have hn : 4*(n:ℤ)-s^2 = x^2+y^2+z^2 := by linarith [g.norm]
  have hr := h.residue
  rw [hn] at hr
  have key := check (r x) (r y) (r z) (by
    have := sq x
    have := sq y
    have := sq z
    omega)
  rw [er,er,er] at key
  omega

theorem move (h : Setup n m s) (g : Center n s x y z) :
    ∃ a b : ℤ, Center n s a b z ∧ 5*a = 3*y-4*x := by
  rcases pick h g.1 with d|d|d|d|d
  · exact (turn h g.1 d).2
  · exact (lt_asymm g.2.1 (turn h g.1.sym d).1.2.1).elim
  · exact (lt_asymm g.2.1 (turn h g.1.sym.flip d).1.2.2).elim
  · exact (lt_asymm g.2.2 (turn h g.1.sym.flip.sym d).1.2.2).elim
  · exact (lt_asymm g.2.2 (turn h g.1.flip.sym d).1.2.1).elim

theorem power_dvd (h : Setup n m s) (k : ℕ) :
    ∀ {a b c : ℤ}, Center n s a b c → (5:ℤ)^k ∣ b-3*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z g
    obtain ⟨a,b,u,v⟩ := move h g
    obtain ⟨r,hr⟩ := ih g
    obtain ⟨t,ht⟩ := ih g.flip
    obtain ⟨w,hw⟩ := ih u.flip
    have eq : 9*r = 5*(t-w) := by
      apply mul_left_cancel₀ (show (5:ℤ)^k ≠ 0 by positivity)
      linear_combination -9*hr+5*ht-5*hw-3*v
    obtain ⟨r',he⟩ : 5 ∣ r := by omega
    exact ⟨r',by rw [hr,he,pow_succ]; ring⟩

theorem axis (h : Setup n m s) (g : Center n s x y z) : y = 3*x := by
  have hd := power_dvd h (y-3*x).natAbs g
  have ht : (y-3*x).natAbs < 5^(y-3*x).natAbs :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have hd' : 5^(y-3*x).natAbs ∣ (y-3*x).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  by_contra hn
  exact Nat.not_le.mpr ht (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hd')

end CubeRows

namespace CubeRows

variable {n m : ℕ} {s x y z : ℤ}

theorem on_axis (h : Setup n m s) (g : Center n s x y z) :
    ∃ t : ℤ, 1 < t ∧ 4*(n:ℤ)-s^2 = 19*t^2 ∧ t ∣ x ∧ t ∣ y ∧ t ∣ z := by
  have hy := axis h g
  have hz := axis h g.flip
  have hn := g.1.norm
  rw [hy,hz] at hn
  have := (bad h g.1).2.1
  have := h.pos
  exact ⟨x,by omega,by nlinarith only [hn],dvd_refl _,⟨3,by linarith⟩,⟨3,by linarith⟩⟩

theorem force_axis (h : Setup n m s) (g : Shell n s x y z) :
    ∃ t : ℤ, 1 < t ∧ 4*(n:ℤ)-s^2 = 19*t^2 ∧ t ∣ x := by
  rcases pick h g with d|d|d|d|d
  · obtain ⟨t,h1,h2,h3,_⟩ := on_axis h (turn h g d).1
    exact ⟨t,h1,h2,h3⟩
  · obtain ⟨t,h1,h2,_,h3,_⟩ := on_axis h (turn h g.sym d).1
    exact ⟨t,h1,h2,h3⟩
  · obtain ⟨t,h1,h2,_,_,h3⟩ := on_axis h (turn h g.sym.flip d).1
    exact ⟨t,h1,h2,h3⟩
  · obtain ⟨t,h1,h2,_,_,h3⟩ := on_axis h (turn h g.sym.flip.sym d).1
    exact ⟨t,h1,h2,h3⟩
  · obtain ⟨t,h1,h2,_,h3,_⟩ := on_axis h (turn h g.flip.sym d).1
    exact ⟨t,h1,h2,h3⟩

theorem shell_of_norm (h : Setup n m s) (hn : x^2+y^2+z^2 = 4*(n:ℤ)-s^2) :
    Shell n s |x| |y| |z| := by
  obtain ⟨_,_,_⟩ := odd_three x y z (by rw [hn];exact h.mod8)
  exact ⟨abs_pos.mpr (by omega),abs_pos.mpr (by omega),abs_pos.mpr (by omega),
    by rw [sq_abs,sq_abs,sq_abs];linarith⟩

theorem exists_axis (h : Setup n m s) :
    ∃ t : ℤ, 1 < t ∧ 4*(n:ℤ)-s^2 = 19*t^2 := by
  have hs := h.size
  have ht := h.mod8
  let D := (4*(n:ℤ)-s^2).toNat
  have eq : (D:ℤ) = 4*(n:ℤ)-s^2 := by dsimp [D];omega
  obtain ⟨a,b,c,hc⟩ := ThreeSquares.three_squares D (by
    rintro ⟨k,j,hj⟩
    cases k with
    | zero => simp only [pow_zero,one_mul] at hj; omega
    | succ k =>
      rw [pow_succ,mul_right_comm] at hj
      omega)
  have hh : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2 = 4*(n:ℤ)-s^2 := by
    rw [← eq]; exact_mod_cast hc
  obtain ⟨t,h1,h2,_⟩ := force_axis h (shell_of_norm h hh)
  exact ⟨t,h1,h2⟩

end CubeRows

namespace CubeRows

variable {n m : ℕ} {s : ℤ}

/-- Rotating (u,3,3) by a quaternion of norm p. -/
theorem quat (a b c d u : ℤ) (hu : u^2 = 1) :
    ((a^2+b^2-c^2-d^2)*u+6*(b*c-a*d)+6*(b*d+a*c))^2 +
    (2*(b*c+a*d)*u+3*(a^2-b^2+c^2-d^2)+6*(c*d-a*b))^2 +
    (2*(b*d-a*c)*u+6*(c*d+a*b)+3*(a^2-b^2-c^2+d^2))^2 =
    19*(a^2+b^2+c^2+d^2)^2 := by
  linear_combination (a^2+b^2+c^2+d^2)^2*hu

theorem no_shell (h : Setup n m s) : False := by
  obtain ⟨t,ht,he⟩ := exists_axis h
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (show t.natAbs ≠ 1 by omega)
  have pt : (p:ℤ) ∣ t := by
    rw [← Int.natAbs_dvd_natAbs]; simpa using hpt
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,rfl⟩ := pt
    have hm := h.mod8
    rw [he,show (19:ℤ)*((2:ℕ)*k)^2 = 4*(19*k^2) by norm_num;ring] at hm
    omega
  have p2 : ¬(p:ℤ) ∣ 2 := by
    intro d
    have d' : p ∣ 2 := by exact_mod_cast d
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp d' |>.resolve_left hp.ne_one)
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have all (x y z : ℤ) (hn : x^2+y^2+z^2 = 19*(p:ℤ)^2) : (p:ℤ) ∣ x := by
    obtain ⟨k,hk⟩ := pt
    have g : (x*k)^2+(y*k)^2+(z*k)^2 = 4*(n:ℤ)-s^2 := by
      rw [he,hk];linear_combination k^2*hn
    obtain ⟨r,hr,hr',hrx⟩ := force_axis h (shell_of_norm h g)
    have rt : r=t := by nlinarith
    rw [rt,hk] at hrx
    have kd : k ≠ 0 := by rintro rfl; simp at hk; omega
    apply Int.dvd_of_mul_dvd_mul_right kd
    rw [← Int.dvd_natAbs, Int.natCast_natAbs]
    exact hrx
  have pair (a b c d : ℕ) (hn : a^2+b^2+c^2+d^2=p) : a^2+b^2 = 0 ∨ a^2+b^2 = p := by
    have hm : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast hn
    have div (u : ℤ) (hu : u^2=1) := by
      have hq := quat a b c d u hu
      rw [hm] at hq
      exact all _ _ _ hq
    have hsub := dvd_sub (div 1 (by decide)) (div (-1) (by decide))
    have hd : (p:ℤ) ∣ 2*((a:ℤ)^2+(b:ℤ)^2-(c:ℤ)^2-(d:ℤ)^2) := by
      obtain ⟨q,hq⟩ := hsub
      exact ⟨q,by linear_combination hq⟩
    have hadd := dvd_add ((hp'.dvd_mul.mp hd).resolve_left p2) (dvd_refl (p:ℤ))
    have hd' : (p:ℤ) ∣ 2*((a:ℤ)^2+(b:ℤ)^2) := by
      obtain ⟨q,hq⟩ := hadd
      exact ⟨q,by linarith⟩
    have hd'' : p ∣ a^2+b^2 := by exact_mod_cast (hp'.dvd_mul.mp hd').resolve_left p2
    rcases Nat.eq_zero_or_pos (a^2+b^2) with hh|hh
    · exact Or.inl hh
    · have := Nat.le_of_dvd hh hd''
      omega
  obtain ⟨a,b,c,d,hp4⟩ := Nat.sum_four_squares p
  have ns (x : ℕ) : x^2 ≠ p := by
    intro hx
    exact hp.not_isSquare ⟨x,by rw [← hx,pow_two]⟩
  have := ns a
  have := ns b
  have := ns c
  have := ns d
  have := pair a b c d hp4
  have := pair a c b d (by omega)
  have := pair a d b c (by omega)
  omega

end CubeRows

namespace CubeRows

/-- The cube can be chosen from 1, 27, 125, making the complementary
three-square norm congruent to a nonzero square modulo five. -/
theorem large (n : ℕ) (ho : Odd n) (hn : 15625 ≤ n) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  by_contra h
  have hr : (n:ℤ)%5=0 ∨ (n:ℤ)%5=3 ∨ (n:ℤ)%5=2 ∨ (n:ℤ)%5=1 ∨ (n:ℤ)%5=4 := by omega
  rcases hr with hd|hd|hd|hd
  · exact no_shell (show Setup n 1 1 from
      ⟨by decide,by decide,by decide,by norm_num; omega,by norm_num; omega,by omega,h⟩)
  · exact no_shell (show Setup n 1 1 from
      ⟨by decide,by decide,by decide,by norm_num; omega,by norm_num; omega,by omega,h⟩)
  · exact no_shell (show Setup n 3 27 from
      ⟨by decide,by decide,by decide,by norm_num; omega,by norm_num; omega,by omega,h⟩)
  · exact no_shell (show Setup n 5 125 from
      ⟨by decide,by decide,by decide,by norm_num; omega,by norm_num; omega,by omega,h⟩)

end CubeRows

namespace CubeRows

def testC (n p : ℕ) : Bool :=
  let x : ℤ := (p%256 : ℕ)
  let y : ℤ := (p/256%256 : ℕ)
  let z : ℤ := ((p/65536%256 : ℕ) : ℤ)-128
  let w : ℤ := ((p/16777216%256 : ℕ) : ℤ)-128
  decide (x*x+y*y+z*z+w*w = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ x-y+z+w = 1)

theorem test_ok (n p : ℕ) (h : testC n p = true) : Sol n := by
  unfold testC at h
  dsimp only at h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true h
  exact ⟨_,_,_,_,by simpa only [pow_two] using h1,h2,h3,h4,h5,1,by simpa using h6⟩

def checkC (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p => testC n (p%4294967296) && checkC (n+2) k (p/4294967296)

theorem check_ok (a k p n : ℕ) (hc : checkC a k p = true) (hl : a ≤ n)
    (hu : n < a + 2*k) (ho : n%2=a%2) : Sol n := by
  induction k generalizing a p with
  | zero => omega
  | succ k ih =>
    rw [checkC,Bool.and_eq_true] at hc
    by_cases hna : n = a
    · subst n
      exact test_ok _ _ hc.1
    · exact ih (a+2) _ hc.2 (by omega) (by omega) (by omega)

end CubeRows

namespace CubeRows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range0 (n : ℕ) (ho : Odd n) (h : 0 ≤ n) (h' : n < 512) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 1 256 0x7b7e0b137c800d127c7d0b137a810c127d7f0d127a7e0a137d830f107086030e7b7d0a137c7c0a1379830c1178810a127a7d09137c7f0c127b7c09137d7e0c1277830a117a7c08137b7b081379800a127a7b07137a7a06137d800d117c7e0b127d7d0b127a7f0a127b810c1178820a11797f09127b7e0a1281800f0f7c7d0a127a810b117a7e09127d7f0c11797e08127b7d09127c7c09127b800b117a7d0812797d07127b7c08127c7f0b117a7c07127b7b07127a7b061279800911788008117b7f0a1177860a0e79840b0f7c7e0a117d7d0a117e7f0c10797f08117a850c0e7b7e0911827f0e0e7c7d09117a7e0811797e07117c820c0f7b7d08117c7c08117a7d07117b800a107b7c07117a7c06117b7b06117c7f0a107f7f0c0f7d7e0a107f810d0e7a820a0f7b7f091079840a0e7982090f7c7e09107d7d09107d820c0e7e7f0b0f7b7e08107385030c7c7d08107a81090f7c800a0f7b7d07107c7c07107d7f0a0f7b7c06107b7b0510857c0c0c7d810b0e7a80080f7c7f090f7e800b0e7d7e090f7a82090e7b7f080f7c810a0e7a7f070f7c7e080f7d7d080f7d800a0e7b7e070f7a7e060f7c7d070f7a81080e7b7d060f7c7c060f7b7c050f7c820a0d7d7f090e7e7e090e7d830b0c7a80070e7d810a0d7c7f080e7483010b7d7e080e7b7f070e7a7f060e7c81090d7c7e070e7d7d070e7b7e060e7d80090d7c7d060e7b7d050e7c7c050e7983070c7c80080d827f0b0b7f800a0c7d7f080d7e7e080d7d830a0b7b82080c7c7f070d7a82070c7d7e070d7e80090c7f7f090c7c7e060d7d7d060d80800a0b7c7d050d7c7c040d7d82090b7e7f080c758300097c80070c7e81090b7b80060c7d7f070c7e7e070c7b82070b7c7f060c7b7f050c7d7e060c7a8507097c7e050c7d7d050c7c7d040c7b81060b8080090a7d80070b7d82080a7e7f070b7c80060b7b80050b7e81080a7d7f060b7e7e060b7c7f050b7a8506087d7e050b7c7e040b7d7d040b7e80070a7f7f070a778200087f8108097d80060a7d8207097e7f060a857c07077c8206097d7f050a7e7e050a7f8007097d7e040a7d7d030a7c8306087c8105097e8006097f7f06097c8406077d8005097c8004097e7f05097c8205087d7f04097e7e04097d7e03097f8006087d8105087c810408798301067e8005087f7f05087d8004087f8106077e7f04087d7f03087e7e03087e810507827f06067f800507818006067a8301057e8004077f7f04077d8204067e7f03077e7e02077d8304057e8104067d8103067f800406818005057e8003067f7f03067e7f02067f810405808004057e810305827f04047f8003057e8002057f7f02057c8200037f81030480800304827f03037f8002047f7f01047d8200027f810203808002037f800103818002027f810102808001028180010180800001 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range512 (n : ℕ) (ho : Odd n) (h : 512 ≤ n) (h' : n < 1024) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 513 256 0x757e0d1b747e0c1b797c0f1b74810e1a7a7b0f1b7780101a7b801319857c1616767d0d1b787c0e1b757d0c1b76800f1a797b0e1b7a7a0e1b777c0d1b75800e1a718a0f15767c0c1b787b0d1b797e101a797a0d1b7e7f1418777b0c1b7a7d101a767b0b1b787a0c1b79790c1b787e0f1a777a0b1b767a0a1b78790b1b74840f1877790a1b78780a1b7778091b7a7c0f1a7b7b0f1a767e0d1a7d7f1318787d0e1a7b7e1119768310187c7d1119797c0e1a777d0d1a7a7b0e1a797f1019767d0c1a757d0b1a787c0d1a73830d187a7e1019797b0d1a7a7a0d1a7b7d1019767c0b1a79831217787b0c1a7c811317797a0c1a777b0b1a767b0a1a7d801317787a0b1a79790b1a777a0a1a7b7c0f1978790a1a7779091a7878091a7d7d111879801018797d0e198e731010778310177a7c0e197b7b0e197a7f1018787d0d1978800f187d7f12177b7e1018797c0d197c7d10187a7b0d1977800e18797f0f18787c0c197f7f131676800d18797b0c197a7a0c1977820f17787f0e18787b0b197c7c0f18797a0b1976820e17777f0d18787a0a1979790a19767f0c1878790919787808197d8213157b7c0e187b7f10177986121477810e17777e0c18797d0d18767e0b1876810d177a7c0d187b7b0d18787d0c187a7f0f1778800e17777d0b18797c0c187b7e0f177a7b0c187c7d0f17787c0b18797f0e17777c0a18797b0b187a7a0b187f7f1215787b0a18777b0918797a0a187b7d0e17787a09187979091878790818797e0d177c8312147c8111157a800f167a7d0d17787e0c177b7c0d177a821015777e0b17767e0a17797d0c177c7e0f167d7d0f167a7c0c177b7b0c1779841014777d0a177a7f0e16797c0b177c8010157a7b0b17787c0a17777c09177c7d0e16797b0a177a7a0a17787b09176e890610797a0917787a08177979081776820c157b7d0d167c7c0d167c7f0f15797e0c167d7e0f15708c090e78810d157a7d0c168b760f0f7b7c0c1677810c157d801014797d0b167e7f101479800d157a7c0b167b7b0b1676830c147b810f14797c0a167a7f0d157a7b0a1677800b1576800a15797b09167a7a09167c7d0d15797a08167979071677820c14787f0b157a7e0c15777f0a157b800e147b7d0c157c7c0c15797e0b157c7f0e147089070f787e0a157a7d0b157a800d147b7c0b1576810a14797d0a157a820e13787d09157a7c0a157b7b0a157c7e0d14797c0915787c08157a7b09157a7f0c14797b08157a7a0815797a07157b7e0c14797f0b147c7d0c147d7f0e13787f0a14777f09147a7e0b147d810f126e86010e7b7d0b147c7c0b147f7f0f12787e09147c7f0d137a7d0a147d7e0d137b7c0a14797d0914787d081477830b127a7c09147b7b0914797c08147d820f117a7b0814797b07147a7a07147a7f0b13827f10107f800f1178820b12 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range1024 (n : ℕ) (ho : Odd n) (h : 1024 ≤ n) (h' : n < 1536) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 1025 256 0x797a132176770e22747d1121767c122175770d2276760d22737d102175760c2275750b227a7c1520757c1121787a122179791221777e1420757f1320747c1021767b11217b80181e737c0f21727c0e21777a1121747f122078791121797c14207386151d7a7b1420747b0f21767a1021737b0e21727f10207779102178781021757a0f217782161e787f151f747a0e2176790f21747e112077780f217a7a132075790e21737e102074790d2176780e2177770e21777c122075780d2174780c2176770d21787b122075770c2176760c2175760b21767c1120737d0f20727d0e20767f131f7a7f161e777b1120757c10207783161d787a112079791120747c0f20777e131f767b10207388151b7681141e7987191a777a1020757b0f2078791020797f151e747b0e20737b0d20767a0f207a7b131f7a7e151e77790f2078780f20777d121f747a0d207583141d76790e207782151d77780e2075790d2074790c20797b121f76780d2077770d2075780c2071810f1e76770c2075770b2076760b20777f131e7b7c141e787b111f7986181a797a111f767c101f7980151d787e131e7582131d767f121e777b101f72800f1e797d131e787a101f7979101f7a7c131e767b0f1f777e121e7c7d151d7880141d777a0f1f747f101e78790f1f787d121e737f0f1e767a0e1f797f141d797c121e77790e1f78780e1f7780131d757e101e76790d1f7086101b77780d1f747e0f1e7983161b76780c1f77770c1f767d101e76770b1f76760a1f7485131b7e81181a757d0f1e777c101e7580111d747d0e1e737d0d1e787b101e7b7c131d797a101e7b81161b7087101a73800f1d757c0e1e777b0f1e747c0d1e7781131c787a0f1e79790f1e767b0e1e757f101d7a7c121d757b0d1e777a0e1e747f0f1d78790e1e737f0e1d767a0d1e787d111d757a0c1e77790d1e78780d1e797c111d76790c1e75790b1e77780c1e777d101d76780b1e77770b1e76770a1e7b7d131c787c101d767d0f1d787f121c797b101d7a7a101d757d0e1d7a80141b777c0f1d797e121c72830f1b7682121b787b0f1d767c0e1d797a0f1d7b7c121c757c0d1d747c0c1d777b0e1d787e111c7980131b787a0e1d79790e1d7482101b757b0c1d7982141a777a0d1d7a7c111c78790d1d767a0c1d757a0b1d7880121b77790c1d78780c1d76790b1d7683121a77780b1d76780a1d77770a1d7a7b101c777d0f1c708c101573810e1b7a7e121b79851518787c0f1c7b7d121b7c7c121b797b0f1c7a7a0f1c73830f1a777c0e1c75800f1b7a80131a797e111b787b0e1c777f101b797a0e1c7a7d111b7f801618777b0d1c7c7e131a767f0f1b787a0d1c79790d1c7980121a757f0e1b777a0c1c797d101b78790c1c777e0f1b7a7c101b77790b1c78780b1c7d83161777780a1c7777091c7c7d121a n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range1536 (n : ℕ) (ho : Odd n) (h : 1536 ≤ n) (h' : n < 2048) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 1537 256 0x75771227767612277378112778791626717d13267278102774771127707d122675761127737c142673771027787c182572770f277476102775751027727c132673760f2772760e2774750f27717c122673750e2774740e2773740d27757a1426737b132670821524777c1725767914267a7f1b2377781426787b1725747a1326717b1126707b1026797d19247281162475791326737a12267b7b19247678132677771326727a1126747d152574791226777b1625777e18246d881521757812267379112676771226757c15257279102671790f26747811267d801d21797c182475771126767611267780192372780f26777a152574771026787915257576102673770f2672770e26757b142574760f2675750f2673760e26737f152474750e2673750d2674740d2677791425787814257a7d1923727f14247b7c1923767d1624757a1325747e1524717f132479801a2276791325777c162477781325747a122579821b21787b1624757d1524797a1624757912257b7e1a22797d18237678122577771225767c152474791125747d14246d861321707e112475781125857c1e1e76771125787a15247979152474781025757f162374861920757710257676102576831921767b142474770f25747c132475760f25777a1424747f152374760e2575750e25737c122474750d2574740c25777d1623727c1124737f1423767a1324757e1523747b12247779132478781324797b16237a7a1623737b1124757a1224767d1523727b1024717b0f2476791224777f172277781224777c152375801622737e1323737a102475791124727a0f24797a1523767811247777112474791024717e1123767c142373790f24757810247b7b172276771024777b142374780f24737d122373780e2475770f2476760f24727d112374770e2473770d2475760e24767b132374760d2475750d2474750c24777a13237a7b1622787913237c7c1821757b1223727c1023717c0f2372821421777d1522767a1223747b1123757e14227779122378781223737b102376801621757a11237a7a15227d7d1920767d142276791123747a10237778112376821720737a0f23727a0e237579102379801820757d13227678102377771023797a142273790e237a7f182075780f23767c132276770f2374780e2373780d237a7c162175770e2376760e2374770d23787a132275760d2374760c2375750c23728012216e89131d767b1222787d1521708010217d7e191f777a1222797c152178791222757b1122778016207b7d17207c7c1720737f1221767a1122777d1421718212207779112278781122717f1021757a102277891a1b76801520797b142176791022767d132177781022738113207a7d162075790f227b7c1620777c132176780f2277770f227c80191e787b132175780e22 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range2048 (n : ℕ) (ho : Odd n) (h : 2048 ≤ n) (h' : n < 2560) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 2049 256 0x7677172b7273102c71730f2c72720f2c7379162b747c192a6f811829727d182a6d8619277478162b797b1c297a7a1c297577162b7676162b718019296d7e142a717d172a767a192a7378152b798220267779192a7878192a7477152b707d162a7576152b7278142b777c1b29727c172a6f7d152a6894191e7377142b757a182a6d7d132a7476142b7575142b7679182a7277132b7778182a717f18296c8014297376132b707c152a7475132b747a172a797f1e277276122b707f17296e7c132a7375122b7474122b747d19297678172a7275112b737a162a7374112b797c1c286e7f15297274102b7373102b7479162a72730f2b72720e2b737d18297578162a767b19297677162a787f1d27717a142a7379152a747f1a2878791929707a132a727d17297478152a708319277279142a7577152a7676152a757b18297a7a1b287179132a7378142a737c17297079122a6f79112a7477142a777918297576142a6e8317277a7f1e26747b17297178122a7377132a7078112a75801b277476132a7575132a7277122a717c1529797a1a287177112a7376122a777817297475122a767f1b277276112a6f7c13297176102a7375112a7474112a7c8321237275102a71750f2a7374102a717b142972740f2a73730f2a72730e2a707b132974821b266f7b12297c7c1d2674791529727a14297a7b1b2777801c26757815296d84162676771529767b182873791429707a12296f7a1129777a1828747f1927747814297279132970831826757714297676142971791229787c1a27737813297a7d1c26797b1a27737c162874771329727812297576132970801627717811297078102973771229747b16286f8015277476122975751229747e182771771029757a162873761129738c1e20747511297276102971760f2977781628737510297474102972750f29747a152873740f2972740e2973730e29767c1827757915286d8214266e7f132776781528777715286a8c162171811726787a18277979182774791428717e152773801826757c172775781428737d162776771428737913286d861624767b17276e7e12277185192474781328777a1727747c16277577132876761328777d192673781228717d142771801626757b162774771228737c1527757612286f7d1227767a1627737711287c821f22777916277476112875751128767d1826777f1a2573761028717c132774751028757a1527707c122773750f2874740f287679152773740e2873730d28797a1826727b1327747a1427738319247a7c1a25717b12276e7f122675791427767c1726737a13277678142777771427747d1626777b1726727a122774791327787a1726717a1127707a102775781327757c1626767713276f7e1226797c19257c7c1b24727911277478122771791027727d1426 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range2560 (n : ℕ) (ho : Odd n) (h : 2560 ≤ n) (h' : n < 3072) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 2561 256 0x797a1f2d727314307378192f707413306f7a172f6f74123071731330727213307576192f707312306f731130717212306d7a152f707211307171113070711030737b1b2e70821d2c7377182f717c1a2e6f79162f7476182f7575182f747a1b2e6e79152f7a7b202c6d79142f70861f2a7277172f7078162f707f1b2d76781b2e7376172f73801e2c7475172f6c80182d7177162f6e78142f6d78132f6a80162d717b192e7276162f7077152f74791a2e7375162f7474162f6f77142f75781a2e7176152f76771a2e797b1f2c747c1c2d7275152f7076142f7374152f707e1a2d6f76132f6e76122f7175142f717a182e6b7f162d7274142f7373142f767a1c2d6f75122f7676192e7174132f7279182e7273132f7074122f6f74112f6e7e182d7173122f7272122f7073112f797a1e2c7172112f7072102f7171102f7576182e757a1b2d6a86192a757d1d2c7278172e76791b2d6f801a2c77781b2d6e851c2a7377172e767c1d2c717c192d7476172e7575172e6e80192c777b1d2c747a1a2d6d7d162d7277162e6c7d152d707c182d75791a2d7376162e6b8b1c277475162e7177152e6b80162c6f7c172d757c1c2c737a192d7276152e717b182d6e7c162d7375152e7474152e7479192d7176142e777d1e2b777a1c2c7578192d7275142e7677192d7374142e6d7f172c747c1b2c7175132e707e192c7379182d7274132e7373132e70831c2a6d7b142d7174122e777f1f2a7273122e7577182d7676182d7173112e7272112e77791b2c7172102e71710f2e6e8b1e267378172d6e7a142d7179162d747b1a2c7477172d707d182c7576172d727c192c7079152d7278162d75821f29767f1e2a6f79142d76791a2c7377162d77781a2c7178152d7476162d7575162d767c1c2b6d7d152c7078142d7277152d747a192c6f78132d6e78122d7376152d727b182c7475152d797c1e2a757f1d2a7678192c7077132d7276142d6f77122d737a182c7375142d7474142d7176132d767e1d2a787f1f297076122d7275132d707b162c7374132d7578182c7175122d7677182c7075112d7274122d7373122d6e7b142c7174112d7074102d7273112d7a7a1d2a7173102d7272102d71720f2d707a152c7577172c7676172c737f1b2a6f7a142c737c192b6e7a132c77791a2b7378162c7179152c6c81162a6b81152a7477162c747b192b7576162c797d1e297278152c6f79132c6e79122c757a192b6f80182a7377152c7178142c7679192b7476152c7575152c7078132c717f192a7277142c797f1f28767c1b2a777e1d297376142c7177132c7475142c727b172b7077122c6f77112c7276132c79791b2a7678182b7375132c7474132c737a172b7076112c73801b297275122c6d8217297374122c7175112c7075102c737d192a7274112c7373112c7174102c n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range3072 (n : ℕ) (ho : Odd n) (h : 3072 ≤ n) (h' : n < 3584) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 3073 256 0x71771a3376771e326f711334707013346b7916336f7012346f6f11346e7c1b3273751a3374741a3370771933767a203173791d32777c22306d7817336d7c1a32717619336c7816336f771833717a1c327275193376761d32737419337582242e6e77173370761833747b1f3172791c326d7716336e7b1a3271751833707a1b326f7617337274183373731833727c1e316d7b19326e7616337075173375761c326d7615336c761433717417337a82272c727317336a7b16327979213072781b326e751533707416336d75143370791a3271731633727216336f74153374761b3275751b326e7414337073153371781a32717215336b7a16326f731433707c1c316e73133370721433717114336e7918326f7213336e7212337071133374751a326f711233707012336f7011336c791632717719326f78183275781d31747c1f3076771d31727619326883192f6e7817327375193274741932707b1b316d781632767d212f6c78153273791c31717618326f7717326c821c2f77791f3072751832717a1b317374183275771c31707617326d7715326c771432717d1d3068891c2c717517326f7616326b7f193072741732737317326e76153273781b31707516327383222d727c1d3074771b31717416326f75153272731632778827296e7514326d75133270741532737b1d3072781a317173153272721532707919316e74133273771a3170731432747d1f2f717214326f7313326e7312327178193170721332717113326f72123277771d30707112326f711132707011326d7d19307078183173761931737a1c30747519316c7d1830777a1f2f6f7c1a307177183174791c30717e1d2f7a7a212e6b80192f727618317982252b76771c3073751831747418316e7f1b2f707b1a307481212d6d7c183071761731707e1c2f73791b306c7c1730727517316b7c1630737417317076163177791e2f78781e2f75771b3076761b30717516316e7b1830717d1c2f7274163173731631707a1930707515317582222c767f212d73781a30717415317188222a7273153174771a30717919307074143176791d2f6b861c2c71731431727214317983252a727819307073133170791830717213316c7a15307377193070721231717112317476193070711131707010316e7d192f7283202c75791c2f6e791630727b1b2f727718306d7915307078173071811e2d737618306c7d172f74751830737a1b2f6f781630717717306e821c2d717b1a2f6e78153074791b2f727617307187212a70771630737517307474173076771b2f727a1a2f6f77153071761630757e1f2d6e7714306d7713307275163073791a2f737416306f7b182f72821f2c717a192f6f761430717515306e76133075771a2f7274153073731530707514307279192f707a182f6f75133071741430 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range3584 (n : ℕ) (ho : Odd n) (h : 3584 ≤ n) (h' : n < 4096) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 3585 256 0x71731a3772721a3774792135747c23347b822b2f73761e366f74193774751e367677213570781d36707319376e791c36717219376e741837777c2533727a203571771d366a7a19366f731837697a18366d791b3670721837717118376e7c1e356e73173774741d366b7d1c356c791a366f72173770771c36707117376e781b366b7919366e7216376d7c1d3571761c366f71163770701637687d193572751c366e71153773741c366f7015376c7c1c356b821f336e7014376f6f143770761b366e6f13376e6e123774771f356a78173671751b366a821e33737b213472741b3673731b366f761a366d7b1c35687c18356f7a1d356c77183667891f3070751a366b7717366e7619366c7b1b3571741a3673771e3572731a3670791d356d7618366f751936727b2034707f21336c7617366a7b19357074193671781d356e75183671731936727219366f791c357c7d28306d7517366f7418366d801f336c7516366b7515367073183674751d35717218366e791b357677203468811b336d7416366f7317366c74153671771c3570721736717117366e7316366f781b3572761c356d7315366f72163673751c35707116366f8121326e72153670771b356d7214366f7115367070153675771f346e7114366d7113366f7014366d7819356e7013366f6f13366e6f123673741b356c781835757a2133708021326b78173570761a356e77193573781e34777821337488282d71751a3574771e346d77183572741a3573731a35748225306c77173569821c326b7716356f7a1c34707519356e7618356d7e1d3372781d34717419356c811e32727319357086242f6f7518356c7616356b76153574761d3475751d34707418356e751735767b223271731835727218356d751635707c1e336f74173578792232737a1f3372771c34707317356e7416357172173573761c346d7415356c7414356f731635747c213275781f3370721635717116356c801d326d731435648c1c2d6f7215356f781a34707115356e7214356d7213356e7c1c336f711435707014356e71133570771a346f7013356e7012356f6f123574781e336d7c1b3371761a3475771e3376761e336f77193472751a34717d1f3273741a346f8321307182223072791d33707619346b7c1933757a20326e7b1b33707a1c3371751934767920326b7f1b327274193473731934707d1e3275761d336a7f1a3271791c33707518346f7a1b33687f18326c7b1933717418346e85212f727318346f751734747a1f326a7b17336e7a1a3373771c337074173475791f3274761c3371731734727217346d7a19336f74163471781b336e7d1c326f791a33707316347189252c7172163472771b336a7a16336f7315347a7a233073761b33707215347171153474791e32717b1d326f7214346d79183370711434 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range4096 (n : ℕ) (ho : Odd n) (h : 4096 ≤ n) (h' : n < 4608) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 4097 256 0x6d6e153b6c6e143b6d6d143b797a283671731d3a72721d3a6d7d21386e751c3a6b8323366e882833697b1c396c7a1e396e791f396f741c3a717720396d8224366d751b3a70731c3a6b85243571721c3a6b7a1d396e7c2138737520396e741b3a6d791e39687e1d38717d24376a7a1c396f731b3a677e1c3870771f3970721b3a71711b3a708025366c791d396e781e3971761f396e731a3a757f28356a7d1e3872751f396f721a3a73741f3970711a3a6d73193a747722386d781d39757622386a791b396e72193a7581293470761e396f71193a7070193a687919396d72183a71751e396b7c1e38757924376e71183a73731e396f70183a6b781b397a7a28356d71173a6a7c1d386d771c396e70173a6f6f173a7476213870751d396d70163a737d25366e6f163a71741d396e761c396d6f153a6e6e153a718528336d6e143a6d6d133a747c25366f751c39717e24366d761b39727720386977183970741c39767723377376203871731c3972721c396e751b39767a2536697b1b3870781f386b7619396c7a1d386f741b396a7618396d751a396c80213670731b39707e233671721b396b7a1c386c7519396e741a396a8321356f781e386b75183974741f386f731a39767622376d74193970721a3971711a3970771e38698320356c7418396e7319396e781d386b7417396a7416396f721939777824367071193972751e387979263573741e386c7317396e7218396b731639707a20376f711839707018396d72173970761d38747d25356c7216396e7117396e771c386f701739747a23366d71163972741d386c7115396e7016396f6f16396f761c386d7015396c7014396e6f15396a7f1e366d6f14396e6e14396d6e13396c771a387575203771741c38697f1d3672731c386b7719386c7e1f3667821d356a7718386f751b386d761a38677f1b36667f1a367481273370741b3872771f376c76193871731b3872721b3873761f376b76183874751f376a7617386d7d1f366f741a386d751938767a24356e791d3770731a387779243571721a3871771e376e7419386b7517386a7516387379213672761e376f7319386d74183873751e3770721938717119386c741738757721366e73183870771d37717a2036717d22356f7218386d7317387071183871761d376c7316386b7315386e72173872751d37778028326f71173870701738677d19366c7215386c7f1f356e711638757f26336f7016386d7115386c7114386e771b376e7015386f6f15386d70143871791f366e6f14386d6f13386e6e13386f761b376f7a1e36717c213572781f3675792235687c193670751b377678223573771f366e761a3771741b3774761f3672731b376e7a1d36687f1b356c7e1e356f751a376a862132737d233471781e36737a213570741a376c8321336d7a1c36 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range4608 (n : ℕ) (ho : Odd n) (h : 4608 ≤ n) (h' : n < 5120) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 4609 256 0x6d6f193e6e6e193e6f741f3d6a70173e717a253b6c6f183e70731f3d6d6e183e6b6f173e6a6f163e6d79213c6c6e173e6d6d173e6b6e163e677b1d3c6c6d163e6b6d153e6c6c153e6c751d3d7176223c6f731e3d6e78213c7477253b70721e3d71711e3d7374223c6d741d3d697a1e3c6a7d213b667e1e3b6f77213c7a7a2b386e731d3d687a1d3c6b791f3c6c741c3d6f721d3d7076213c70711d3d667a1b3c678322397278243b6d731c3d6a791e3c6f7a233b7274213c7373213c6e721c3d6d7b223b7476243b6f711c3d70701c3d677d1e3b6f76203c7079233b68791c3c6d721b3d6b781e3c6d771f3c7075203c6e711b3d6e7a223b6f701b3d6c721a3d797f2d367273203c697c1f3b6e761f3c6d711a3d6c771e3c777928396e701a3d6f6f1a3d687c1e3b6c71193d68781b3c6d7a213b67781a3c6d70193d70741f3c6e6f193d7078223b71731f3c6c70183d6a7b1f3b6a771c3c6d6f183d6e6e183d7177223b6c761d3c6c6f173d64821e396d6e173d6f741e3c6777193c6c6e163d6d6d163d70731e3c6c6d153d6c6c143d6b7a1f3b787a29386d79203b6a761b3c667b1b3b6e741d3c7077213b6c751c3c6f7b233a6876193c6f731d3c6d7c223a7176213b70721d3c71711d3c6d741c3c7275213b7477243a7374213b6a751a3c65811e396e731c3c6975193c6c741b3c6b791e3b6f721c3c6d781f3b70711c3c7179233a6b741a3c6d731b3c767826396a791d3b6a74193c7175203b6e721b3c6e771f3b6c731a3c6f711b3c70701b3c7377233a707f26386b73193c6d721a3c6f761f3b6a73183c6973173c6e711a3c6d771e3b6f701a3c70751f3b707c2439767d29376b72183c6d71193c6a72173c72731f3b6e70193c6f6f193c6c71183c7677253968781a3b6b71173c6d70183c6f751e3b6e6f183c6b771c3b6c70173c6d761d3b6b70163c6d6f173c6e6e173c71731e3b6c6f163c6b6f153c6d6e163c6e751d3b6c6e153c6d6d153c6c6d143c7177213a6e7f24386f741d3b747824396b761b3b7276213a70731d3b7676243971721d3b6a761a3b717d2538757a26386976193b6e741c3b6c751b3b687e1e396d8627357077203a6f731c3b6a8524366b751a3b70721c3b71711c3b7176203a6a75193b6a8021386975183b7275203a6e731b3b6c741a3b74772339707a22396f721b3b6c7f223870711b3b6d781e3a6d731a3b6a74183b6974173b70761f3a717922396e721a3b6c73193b717c24386f711a3b70701a3b6b73183b72741f3a6d72193b67801e386d7b20396d7e22386e71193b6c72183b6f70193b747622396b72173b6a72163b6d71183b70751e3a6d8526356e70183b6f6f183b71741e3a6b71163b72731e3a6d70173b687c1c396e6f173b6c70163b6b70153b667c1a396d6f163b6e6e163b6c6f153b6d761c3a n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range5120 (n : ℕ) (ho : Odd n) (h : 5120 ≤ n) (h' : n < 5632) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 5121 256 0x6b6f1a416c7c253e737d2b3c6c6e1a416d6d1a417076243f696f1841788030396b6e19416e7320406c6d19416a6e1841696e17416f7220406b6d18416c6c18416a6d17416b7c243e6b6c17416a6c16416b6b16416c78223f6d731f40687d223e6f76233f6b741e4077792b3c6e721f40657a1d3f647a1c3f6f711f4070701f406d77223f6c731e407174233f6d80283c7273233f7376263e68791f3f6d721e406f79253e6e76223f6b731d406e711e4067791e3f6f701e406c77213f6d7a243e6f75223f6c721d4065791c3f7478283d727f2b3b7074223f6d711d407676283d7173223f6e701d406f6f1d406e79243e757f2d3a68781e3f6b892b386c711c406e75213f7474253e67781d3f6d701c406a771f3f6e6f1c406b711b40657c1e3e697b213e647c1d3e7073213f6c701b407172213f7077243e6d6f1b406e6e1b406b761f3f6b701a4068771d3f7176243e7576273d6c6f1a4067771c3f6d6e1a4066771b3f6a761e3f6b6f19406c79223e777a2b3b6c6e19406d6d1940717c283c69761d3f6b6e18406d741f3f6c6d18406b751e3f68761c3f6b6d17406c6c17406e731f3f6b6c16406b6b1540687a1f3e6f721f3f6c741e3f70711f3f7274233e7373233e6e77223e69751c3f6a79203e6d731e3f6c78213e6b741d3f657a1c3e67751a3f6e721e3f498c032f7578283c6f711e3f70701e3f6c731d3f7075223e6d77213e6b78203e69741b3f7174223e6d721d3f68741a3f6b731c3f747e2b3a6e711d3f6e76213e6f701d3f6a781f3e6a731b3f6c721c3f737c293b64801f3c69731a3f6b7e243c6d711c3f69781e3e6b721b3f6e701c3f6f6f1c3f6d76203e7173213e6a721a3f6c711b3f7676273c6972193f6872183f6d701b3f6e75203e6e6f1b3f6a771e3e7375243d6c761f3e6a71193f6c701a3f6971183f7a7d2e386d6f1a3f6e6e1a3f6b70193f7172203e6d751f3e6a70183f6c6f193f747d2a3a6d6e193f66771a3e6b6f183f6e741f3e6a6f173f6c6e183f6d6d183f6c751e3e6b6e173f6a6e163f6c6d173f70721f3e6b6d163f6c6c163f6b6c153f6d741e3e6b751d3e67761a3e7179253c6c7c233c71812a396e731e3e6d78213d6a751c3e71892e356f721e3e697d213c70711e3e69751b3e6f7a243c7377253c68751a3e6d731d3e6b741c3e7575253c6c78203d737a273b6e721d3e6d8529386a741b3e6f711d3e70701d3e677d1f3c69741a3e6a7f233b6874193e7075213d6d721c3e6b731b3e6c7b223c7174213d6e711c3e7273213d6f701c3e65801f3b6c721b3e6973193e6873183e6c771f3d7475243c6d711b3e6b721a3e6f75203d6e701b3e6f6f1b3e6a72193e6d7d243b6c711a3e6d761f3d677c1e3c7173203d6d701a3e6b71193e6e6f1a3e7177233c6a71183e6971173e6c70193e6b8527386c761e3d n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range5632 (n : ℕ) (ho : Odd n) (h : 5632 ≤ n) (h' : n < 6144) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 5633 256 0x6d7a27416b6c1a44696d1944686d18446d7221436a6c19446b6b1944696c18446e7121436a6b1844696b17446a6a17447173254272722542737528416d7624426f7e2b3f6c722043647d2141697822426a731f436a832a3e6d7120436e75244265791f426e7020436f6f204364791e426b721f436f742442707727416c7623426d792641707324426c711f4371722442717627416a721e436d701f436285243e6e6f1f436e7e2a3f7374274166781f426b711e436b762242687b23416e742342737d2d3e6c701e436c7925416a7a24416d6f1e436e6e1e437483313b70722342717123426a7621426b701d437076264167771f42747629406c6f1d436d7422426d6e1d436a701c436b792441697620426b7521426e7322426b6f1c43707928406e7725416c6e1c436d6d1c43707122426a6f1b436c74214268892b3b6a7520426b6e1b4367761e426c6d1b436e7a27406d7321426a6e1a437075254165761c426b6d1a436c6c1a4371742541667a20416a6d1943707021426b6c194368751e42657a1f416a6c18436b6b18436a741f426a6b17436a6a1643687921416d72204265751b4276762a3f6f7524416e7120426b731f426f70204267792041707424416383233e68741d42717324416c721f426d7623416a731e426978214166741b426d711f426c7a254064791d416e701f426f6f1f426b721e42677f243f68782041737b2b3e68731c426f7423416c711e4267731b426a721d42707323416d701e42717223416e6f1e426d7c273f69721c426b711d42707a283f6977204168721b426b7621416c701d4271812d3c6a711c426d6f1d426e6e1d4268771f416c79244069711b426b701c426c75214168711a42677119426c6f1c42707f2b3d6d6e1c4266771d41707625406d74214169701a426b6f1b42687019426b7520416c6e1b426d6d1b426a6f1a427373254068761e41696f19426b6e1a42707121416c6d1a426a751f416a6e194277792c3d696e18426b6d19426c6c19426d7320416a6d1842696d17426b6c18426b741f416a6c17426b6b17426a6b16426f712041707020417376273f727324406c731f416a741e4166751b416f7c283e738530396e7623406d721f41767c2d3c69741d41628c26396e711f416c7722406f701f4168741c417577293e7676293e67741b416c721e416a731d41687c223f71732340727223406d711e417276263f69731c416e701e416f6f1e417474263f68731b416e75224067731a416a83283c6c711d416a721c41777d2e3b6f7422406d701d416285223c6e6f1d41707322406b711c4168721a4167721941647c1e3f6d7521406c701c416a711b416b7620406d6f1c416e6e1c4169711a416e7421406b701b41687e233e637f1f3e6a7a223f6c6f1b416a701a416d6e1b41707221406970194168701841 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range6144 (n : ℕ) (ho : Odd n) (h : 6144 ≤ n) (h' : n < 6656) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 6145 256 0x6b71214676772e426c752545697220466b7f2b426c702146687723456a7624456d6f21466e6e21466d7425456a712046717b2d426e77284463781f4562781e456e7325456b7020466b7524456182244269711f466c6f2046707125456d6e204666772145687a2544657b23446a701f4673792d426f7c2c4265772045687622456b6f1f46727328446d7324456c6e1f466d6d1f46677a2444637b21446e722445677621456a6f1e466f71244570702445697522456b6e1e46658328416c6d1e46696f1d465c8b243e6c732345717a2c4265761f456a6e1d46687521456a7422456b6d1d466c6c1d4671732744696e1c466e712345647a21446f7023456a6d1c466b7322456b6c1c4669742145627a1f44696d1b4674772c426b7725446a6c1b466b6b1b466480254264751d45696c1a466d7122456a6b1a466d7928436e702245696b19466a6a194667741f45696a1846696917466a7724446973204566741e4571792b426e7828436c71214564741c45727b2d41677822446d7021456a7220456e6f21456e74254469772344687e274267731e45667821446b71204574762b4269721f457072254465731c456c7020456d7e2b41687722446d6f20456e6e20456a711f4563781e44737328436d74244467721d45747e303f6b701f4566721c4569711e456e7324446c6f1f45697622446d6e1f456f72244468711d456a701e456f7627436c78264367711c456c7423446b6f1e456876214469701d456c6e1e456d6d1e456c7b28426d73234468701c456a6f1d456776204467701b4566701a456b6e1d456b7422446c6d1d4570702344677d25426e762643686f1b456a6e1c45676f1a456c7322446b6d1c456c6c1c45696e1b456a7421446c772543686e1a456a6d1b45707426436b6c1b456e712244696d1a456f702244686d19456a6c1a456b6b1a45687c2542696c1945686c18456a6b19456c722144696b18456a6a1845696a17456a7320446d712144707d2c40637d21426e7021446f6f2144627d20426d7927426b72204469731f4465741c44717225436b7a26426b7d28416c712044667f254168731e446d7524436d70204471792a416e6f204467731d44657c22426b76234366731c446b711f4469721e446f7727426a7a25426f7324436c701f4473772a4168721d446d6f1f446e6e1f44677b234267721c446d89303b66721b44717527426b701e4469711d4472742742737327426c6f1e44707929416d6e1e446e7323436a701d4467711b4466711a446f7223436e822d3e6b6f1d4469701c447683333b6c6e1d446d6d1d4468701b446a7521436a6f1c44687d2541707526426d7322436b6e1c44696f1b446c6d1c446d772542686f1a44676f19446a6e1b446f712243707022436b6d1b446c6c1b44617e1f41686e19446c7321436a6d1a44 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range6656 (n : ℕ) (ho : Odd n) (h : 6656 ≤ n) (h' : n < 7168) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 6657 256 0x6e7529475e8425446b7325486a6e204967792647647621486b6d20496c6c204971792e456c7225487073294762761f48696e1f496c7628476d712548667522486a6d1f496e7025486b6c1f49686e1e496a772747687826476575214874762e45696d1e496b722448657924476a6c1e496b6b1e4967742248686d1d496c7124486b7627476a7a2946696c1d496d7024486a6b1d496e6f244871712847686c1c496379224768732248696b1c496a6a1c496279214766782447686b1b4964741f48696a1b4963741e4867732148686a1a4969691a496e88343f68691949686818496e7327476673204874752d456a7122486f7227476872214865731f4870752a46697625476b70224863731d4871742a46627f25456c6f2248697121486d6e224866772347707b2e44617f244566721f486d7326476a702148607f2345687120486577224764721d486b6f2148717a2e446f7126476c6e21486d6d214869702048677623476e7c2d446975244766711e4862771f476a6f204865711d4868701f48717329466b6e2048747f33416c6d20486d72254767701e48696f1f486d7628466e71254766701d486f7025476a6e1f486a7b2945686f1e486b6d1f486c6c1f486775224762761e47676f1d48696e1e4871762b45666f1c48656f1b486a6d1e48667521476b6c1e486d712447717228466a732347676e1c48696d1d48666e1b48797a33416a6c1d486b6b1d48686d1c486b722347667f2844676d1b48696c1c48697322476a6b1c486c712347686c1b48617d2245676c1a48696b1b486a6a1b486e6f2347686b1a48676b1948696a1a4871712746686a194869691948686918486b7122477a7b344067732047647c2445697221476c7022476b7928456d7426466d6f22476e6e2247637c2345767c32416a7121476872204764731d47627c22456b7525466f7226466b7021477071264667721f47627f24446c6f2147687a26456d6e214766721e4771742945687d284465721d476a70204768711f476a7524466d7325466e7f2e426b6f204770782b4467711e476c6e20476d6d20476e76284566711d477070254665711c47727c2f426a6f1f4768701e476f752845667a24456b6e1f476c7324466c6d1f4770742845696f1e4766701c4765701b476d722446657a23456a6e1e47686f1d476e7124466b6d1e476c6c1e47676f1c47647a2245696e1d476a7b284467792445697422466a6d1d47686e1c476b6c1d476c722346676e1b47666e1a47696d1c4771762a446d7123466a6c1c476b6b1c476e702346676d1a4773742a44696c1b47687824456a6b1b47686c1a47676c1947627d2244696b1a476a6a1a47686b19476c712246696a1947686a1847696918476d7022466b7625456e6f2246697724456a7a27446f732645707629447779304170722645 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range7168 (n : ℕ) (ho : Odd n) (h : 7168 ≤ n) (h' : n < 7680) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 7169 256 0x6d6e254b686a1d4c69691d4c6876274a6772234b676a1c4c6473214b68691c4c757631476a70244b67691b4c68681b4c62731f4b67681a4c6767194c767d36446975274a6c6e244b6d6d244b6a782a496572214b6477244a6970234b6d72284a6771224b6472204b6d7c2f476e71284a6a6f234b62721e4b6d792d486875264a6b6e234b6870224b6c6d234b627e27486b73274a6077204a6571204b6576244a696f224b6e782d486770214b6c72274a63711e4b6a6e224b697b2b486476234a6b6d224b6c6c224b686f214b6e70274a6f6f274a6a73264a65701f4b6675244a696e214b64701e4b676f204b6176204a6a6d214b6b72264a6b6c214b6a7a2b48666f1f4b686e204b73732d486c71264a656f1e4b6774244a696d204b6d70264a676e1f4b6a6c204b6b6b204b657c28486375214a666e1e4b686d1f4b6674234a656e1d4b646e1c4b696c1f4b6a7628496a6b1f4b6f762c48687727496574224a666d1d4b686c1e4b656d1c4b6972244a696b1e4b6a6a1e4b676c1d4b71742c486e7f3145666c1c4b686b1d4b6a71244a696a1d4b6673224a676b1c4b6872234a666b1b4b686a1c4b69691c4b717a3046676a1b4b666a1a4b68691b4b6d6e244a67691a4b68681a4b6768194b6e72284963731f4a62731e4a6f7128496a70234a6e792d476672214a6b7427496871224a6b6f234a6c772a4871732b486c6e234a6d6d234a6a8330446c7327496970224a6771214a63721e4a6b802f456d762a486d7227496a6f224a70772d476671204a6e7127496b6e224a6f7027496c6d224a65711f4a607b22486b77294864711e4a696f214a6770204a6779274869782848617e25476a6e214a6974254966701f4a6b6d214a6c6c214a677c294765701e4a6d71264964701d4a647d2747696e204a676f1f4a6a7728486d7529486a6d204a767731456b6c204a6c792b47686e1f4a656f1d4a646f1c4a657925486a7d2c46696d1f4a676e1e4a6c7125496a6c1f4a6b6b1f4a666e1d4a6d702549686d1e4a6e6f2549737c3244657c2747696c1e4a676d1d4a6a6b1e4a68732349666d1c4a656d1b4a686c1d4a6b7124496d742848696b1d4a6a6a1d4a61792148666c1b4a69722349686b1c4a6d6f2449696a1c4a676b1b4a666b1a4a6b752748686a1b4a69691b4a676a1a4a6777254868691a4a6769194a6868194a6b7023496c7427486d772a47637822486c6f23495c8524446d6e2349667724486d7327486a75264871772d46687625486b7829476a702249677a274772762d4668712149707027486b6f22496b74264865832b446c6e22496d6d2249677624486970214966802a4571732a476c73264863772148707d30446a6f21496277204861771f48687020496b6e21496a7425486c6d21496e712648657a25476f702648696f204965762248 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range7680 (n : ℕ) (ho : Odd n) (h : 7680 ≤ n) (h' : n < 8192) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 7681 256 0x6b6b234e676e224e6375244d6c70284d6d772e4b646f204e6d6f284d686d224e636f1f4e666e214e6574254d696c224e6773264d6a6b224e6075214d656e204e676d214e767835486d732b4c646e1f4e6f752e4b686c214e6b70274d666d204e696b214e6a6a214e6c6f274d70702b4c656d1f4e676c204e6c772d4b646d1e4e636d1d4e686b204e6573244d696a204e6772254d7077304a647b294b656c1e4e676b1f4e646c1d4e6473234d686a1f4e69691f4e666b1e4e6871254d6c6e264d656b1d4e676a1e4e637b284b68691e4e6273214d666a1d4e6970254d656a1c4e67691d4e68681d4e6771244d66691c4e65691b4e67681c4e6b73294c66681b4e67671b4e66671a4e6c6d254d6870244d6671234d6c72294c708337456272204d61721f4d647a284b696f244d70762f4a6571224d6e70294c6770234d6a6e244d6679294b6a73284c6b6d244d6c6c244d637a274b6a7a2d4a686f234d6670224d62711f4d6b72284c71712c4b6e863744696e234d627a264b6570214d6c71284c6a6d234d6e772e4a6b6c234d6470204d617a254b6e6f284c63701f4d686e224d666f214d607a244b6d742b4b6a72274c696d224d6a762a4b656f204d6a6c224d6b6b224d6873264c646f1f4d71742e4a636f1e4d72732e4a686d214d666e204d6b752a4b5e832848696c214d6e6e274c6a6b214d667b2a4a676d204d646e1e4d636e1d4d6c742a4b6777284b686c204d666d1f4d6e762d4a696b204d6a6a204d656d1e4d6b70264c676c1f4d627c274a6a75294b6c6f264c686b1f4d666c1e4d696a1f4d70702a4b656c1d4d646c1c4d676b1e4d6772244c6b74294b686a1e4d69691e4d6a70254c656b1c4d6c7a2e49676a1d4d5f7c244a68691d4d666a1c4d656a1b4d6c6e254c67691c4d68681c4d66691b4d707f344667681b4d66681a4d67671a4d6a74284b6771234c65802c486b772b4a6a6f244c6875274b657a284a6f7d32476b6e244c6b73284b6c6d244c6277234b74763148757531486c762b4a6576254b6c72284b696f234c647a274a6775264b6770224c6d71284b6a6e234c6d752b4a6e70284b6b6d234c6c6c234c6a73274b686f224c5f8127486e742b4a6675254b6874264b6b7f3047696e224c6b72274b6276224b676f214c6a6d224c6176214b6b6c224c6c71274b617a244a6973264b686e214c6d70274b6c752a4a6e6f274b5f7a224a696d214c6479264a658e33416a6c214c6b6b214c6d742a4a6375224b6674244b6873254b686d204c6b71264b6e732a4a6175204b696c204c5e8327476a6b204c676d1f4c70712a4a6d6f264b6e6e264b6773244b686c1f4c6179234a6474224b696b1f4c6a6a1f4c6a71254b676c1e4c6374214b6d7a2e486673234b686b1e4c6b70254b696a1e4c6d73294a627f2848676b1d4c6a75284a n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range8192 (n : ℕ) (ho : Odd n) (h : 8192 ≤ n) (h' : n < 8704) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 8193 256 0x66671d516670255065671c5166661c5165661b516e732e4e637123506a6d2650627d2b4d6b6c2650676f2550657024505d7e274d68772c4e61712150607120506b712a4f686e25506873294f64702350617d2a4d666f2450696d25506e76304d6d6f2a4f6a6c25506b6b255069762c4e6972294f676e2450656f2350617020506d732d4e6384304a6773284f686d24506a71294f646f22507173304d696c24506f712d4e6a6b2450636f2150688c38456179274e626f2050676d2350656e22506d6e294f6b742c4e5c7d254d686c23506d762f4d646e2150696b23506a6a23505f79254e636e2050647b2b4d626e1f506772274f676c2250656d21506d722c4e6577294e686b22506b6f284f696a22506b772e4d666c2150636d1f50626d1e5071722f4d6672264f676b2150656c20506f7a334b686a215069692150646c1f506b732b4e666b205067792c4d5c7c244d6a6f274f676a2050656b1f50686920506b6e274f646b1e50636b1d50666a1f506d712b4e6870264f67691f5068681f506671254f646a1d506489334766691e50696f264f67681e5065691d5064691c506177254e66681d5067671d5065681c506b6d264f66671c5065671b5066661b505f77234e5e77224e686f254f6c712a4e65792a4d6670244f67782b4d6d702a4e696e254f6e6f2a4e6d742d4d7075304c6a6d254f6774284e6b6c254f6a762c4d6e732d4d6a72294e6479294d6176244e6f722d4d686e244f70712d4d6475264e666f234f6873284e696d244f6674274e5f7a254d6a6c244f6b6b244f5e7a244d676e234f6e6e294e797f3c456972284e69762b4d7477344a686d234f6574264e6773274e666e224f696c234f6a71284e6a6b234f6f803648737d37486075224e676d224f6b70284e6f712c4d6872274e677d2e4b686c224f6079254d6d6e284e696b224f6a6a224f6b742b4d66802f4a6971274e687f304a676c214f6274234e6573254e6772264e686b214f6a70274e696a214f666c204f6577284d6278264d6b6f274e6473244e676b204f6c6e274e6d6d274e686a204f6969204f6a742a4d666b1f4f70732e4c6477274d6970264e676a1f4f6273224e68691f4f6572244e6771254e666a1e4f67792b4c5c82274a67691e4f68681e4f677c2d4b6c6d264e66691d4f6870254e67681d4f6671244e6d712a4d66681c4f67671c4f6e702a4d66671b4f66661a4f6177244d6172204e6571234e6a6e254e6077234d6476264d6b6d254e6c6c254e71712d4c6471224e6b72294d686f244e688533476670234e6371214e6e7a314a6c71294d696e244e61711f4e67782a4c6d70294d6a6d244e676f234e6b6c244e6774274d6d742c4c6176234d6470214e70752f4b686e234e5f76214d666f224e6475254d62701f4e696d234e6f722c4c6b71284d6a6c234e n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range8704 (n : ℕ) (ho : Odd n) (h : 8704 ≤ n) (h' : n < 9216) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 8705 256 0x656b2253626c2053616c1f5364762a516b6d2952666a2253646b21536c80374c6769225368682253636b20536a762f50656a2153686f2852607727517071305066692153646a205367682153696e2852636a1f53626a1e53656920536a6d28525e77255166682053676720536276285163691e53687a304f65681f536570265266671f5364681e5363681d53686e275265671e5366661e5364671d53707a364d65661d5364661c5365651c536a6c27526b6b27525f7a28506375285170702f506a712b51676e2652657429515e762451656f25525f802c4e6b702b51686d2652627527516b742e506c6f2b51696c26526d6e2b516a6b26526179295064742851667329516c732e506b7d344d647e2f4e676d2552687c314e60752551656e2452617f2d4e686c2552637427516a702a51696b25526a6a255265732851666d24526b6f2a516a742d50717b374c6c6e2a516d6d2a51676c2452687129515c792450656d2352686b245264732751696a245267792e4f64772a5069702951666c23527373334e6c722d505f7423515e742251676b23526e74304f67712851686a2352696923526e702d506c6d29517676374c62732551666b225267752b50687028516b762f4f676a22526173245168692252656b215262772850696f28515a82284d5f732251666a21526c752f4f6a6e285167692152686821526b6d2851656a205265712651777a3a4a6d742f4f666920526285314b67682052686f2751657c2e4e65691f52637628506471255166681f5267671f5267742a506575295065681e526a6d275166671e526b6c27516276275065671d5266661d526570255165661c5265651b5268732a505c81294d686e265161712251667429506071215164702451696d265160762550717c374b6a6c26516b6b26515f762450637023515e762350676e25516e722e4f656f2451627022516f712e4f70702e4f686d255160702051657b2d4e6b702a50696c2551666e24516a6b25516c6f2a50617525506d6e2a50636f225166732850676d245160752450656e23516b82364a616f2051686c24515b7d254e63742650696b24516a6a2451666d23516a702950657327506e78324d636e215162742550676c2351626e2051656d22516c6e2950686b235168712850696a235164732650646d2151666c2251717b364b5f742250636d205169702850676b225166762a4f656c2151686a2251696922516a6f285067712750646c2051666b21516b6e2850636c1f51626c1e51676a21516e702c4f686921516870275067752a4f64722550646b1f51666a2051636b1e516b762e4e6769205168682051656a1f5163722450747d3949646a1e5166691f516770265067681f516c6c275065691e516482304b64691d5166681e5167671e51686f265065681d5164681c51 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range9216 (n : ℕ) (ho : Odd n) (h : 9216 ≤ n) (h' : n < 9728) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 9217 256 0x6969265562732854656c255566712a5462772b53647229546d702f536a6e2b54666b255564762c536b6d2b54646c2455676a255567702a54686925555a822b5061772a5363722854656b24556e7634516b753152686f2a545f732554666a245563762b535e73245467692455686824556b712e53667029546b7833516a6d2a54656a23556b6c2a5468732d5361722654666923556e6e2e5367682355646a22555e77275360722554637127546570285465692255686e29545c77255366682255676722557374365064692155627126546a712d536a6c29546568215564702754666721556076285361712554646820556e753351676e285465672055666620556d6e2d536370265464671f55686d285465661f555e7626537073335164661e5565651e556a6b285464651d5564641c555e7d2b51646f26546175285361702454757a3b4d6a702c53676d27546070235467722b535f702254636f2554686c275465732a536c6e2c53696b27546a6a27545f752653626f245468712b53666d26545e752553646e2554616f23546c722f526a773151676c26545f6f21546a7a33506d712f52686b2654656d2554696a26546a6f2b536e7734506b7c354f626e23546b6e2b53666c25546c6d2b53646d245465722953606e2154676b255465762c52737b3a4d686a255469692554656c2454627327536b722e5269773051626d2254696f2a53666b2454616d2154646c235461732653676a245467782f51686924546b6d2a53636c2254656b23546a76305163722753626c215465712853666a23545e732353646b22546769235468682354797a3d4b62722653636b2154656a2254696e2953626b2054616b1f54666922546a6d2953676822546b6c29536c743051617a2b51636a205465692154626a1f54637126536668215467672154646920545f832f4e686e285363691f54656820546271255366672054696d285364681f54666f275363681e5465671f5466661f5467732b5264671e5463671d5465661e54676e275364661d5465651d5464651c54656f26536c6f2c52686d27536d6e2c5266772d5162702453696c27535c7a26516a6b2753666e2653646f25536879305069712b52607022535f70215371723250676d26536e823a4b636f24536a702b52656e2553686c265365772c516a742e51696b26536a6a26535f7928516c6e2b52666d2553646e2453606f215368712a526b732e517274344f676c2553657a2e50636e235366722952686b255369702a52696a2553626e2253617829517475364e616e2153666c2453646d23536e702e51677129526b6e2a52676b24536c6d2a52636d2253686a24536969245366792e50626d215368702952616d20535c7c2750666b2353646c22537783404766712852676a23535b822a4e6869235368742c51 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range9728 (n : ℕ) (ho : Odd n) (h : 9728 ≤ n) (h' : n < 10240) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 9729 256 0x5e6f2357626e2657676b285766712c5666752f55686a28576969285764722b56616e25576c6c2d56656c27575e742756636d2657606e24575c7f2d535d742656666b27575e6e225767742f556c743354676a2757646c2657686927576479305465752e5560732856616d2457696e2c56656b265776773c50636c25576a6d2c565f6d2257666a26576f71335464712a566769265768682657646b255766742e55676f2b565c732456616c235761722856656a2557606c2257636b2457686e2b56666925576b7432546768255760722756626b2357646a24576b702f556a6c2b56616b2257666f2a566569245762712856636a235766682457676724575d7224565b7e2b53626a2257646923576e713254616a2157606a205765682357686d2a56666723576370285661792d54696c2a566269215764682257616920576a702e55656722576666225763682157627027565d71235662682057646721576c6e2e55656621575b7a2854636720576170265662671f576466205765652057656e285663661f5762661e5764651f5766762f5463651e5764641e5763641d57666d28566b763353626f265664732b55646e27566a6f2d55676c28565f7c2d5361782c54616f2556686b28566c6d2d55696a2856656d2756636e265663772d5465762e545f6f23565e6f22565b792754666c2756617b2e53626e255673753851646d2656676b27566b7e3850696f2c55686a2756696927566e6f305470713353656c2656636d25565f6e22566b6d2c556c6c2c556e793751666b265667702b55626d24566b753253676a265661772b5468692656616d235667742e54686f2b55606d2256656b2556636c24566b712f5458822a51696e2b55666a255670773751626c235667692556686825566b6c2b55616c2256617a2d53606c21565f772954656a2456636b235666742d5467773053666924566a7531536768245665702955646a2356616b2156606b20565d7727546a712e5465692356636a225667732d546668235667672356626a215663752b546469225662792d536c6f2e546c7331536568225663692156666722566b883d4b6269205661691f5664682156686d295562752a546567215666662156696c295562681f566a6b295564672056617f30516566205663671f5662671e56646f275564661f5665651f5663661e56676d285564651e5663651d5664641d566d6d2d54686c2855656e27555f823050696b28556a6a28555f792a536c7230535f7527546a7a3451666d2755627429546d713053646e26555e79295364732a54676c27555c7524545f7f2e516a6f2c54686b275561742854696a27556b6e2c5467712b546c6d2c546a732f535694314863732954666c265565762d5360782a53646d255568702b54676b26555f74265471773750686a2655 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range10240 (n : ℕ) (ho : Odd n) (h : 10240 ≤ n) (h' : n < 10752) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 10241 256 0x61651f5a6364205a646d295962641f5a63631f5a62631e5a67743157667833565e6f2559627a3156656c295969763456616e2759686f2e58636d285961803454666b295963722c5868733157606e2659676a29596282365368692959646c2859626d27596b6c2e5860772d575e6e24595d6e235966743057656b285964712c58616d265962762e57636c2759666a28596a7131575a78285767692859686828595d7b2d56686e2d58646b2759626c26595e6d235970763954696d2d586d723456656a27596a6c2d58616c25596e71345666692759666f2c5867682759606c24595d772a575f7a2e565f6c2359646a2659626b2559676e2c58697130576a7433566569265967763256616b245966682659676726596a703057606b2359696c2c585f6b22596a6b2c5864692559626a245967722f576c6e305765682559666e2b58666725595e762a5763692459606a22595f6a2159646f2a58676d2b586468245962692359667631566567245966662459616922595c762857636823596a6a2b585b76275766722e5764672359626822596566235962742c576168215960682059636722595b802e546c6d2f576466225965652259676c2a58616720596576305663662159686b2a58646521596266205961661f5968702e57636520596464205962651f59636e285863641f5962641e5963631e59666c2958687d37536675305666712d576a6e2e57676b2958646d28586b6d2e57686a295869692958707437545f8132536a72315667702d57656c28585b822f535e742857636d27585e782b5661732a57666b2858686f2d57647c335463722b57676a28585b74255768692858696e2d576e6e315660732957707034556a6d2d5766702c57656b27586d7636546a753355636c265864712b57666a27586a7b375362762d5667692758686827585e732757646b26586b7433556a71305661722957686e2c5765702b57656a265863712a576b703056636b2558666926586b7a3753676826586b6b2c576d6e3056666f2b57646a25585f80315368722f566271295764702a576569255860762b56676e2b57666825586767255876763c515d7225575c722457686d2b5764692458656f2a5764742d56696c2b57656824586a6b2b576667245863692358617c30546b6f2f56666e2a5767793354646823585f712657627028576567235866662358676d2a57636822585d71245768712e566d713255646722586170275765662258696b2a576a6a2a576367215869702e566b793653646621586565215862742b56666d2957636620585f70255764652058626f2757646e285763651f5864641f5867712d5663641e5863631d5861742a56696a295774743952656d285765722c56636e275768702d56606f2557687430556d773653666c28575f6f245770713454 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range10752 (n : ℕ) (ho : Odd n) (h : 10752 ≤ n) (h' : n < 11264) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 10753 256 0x65712f5a6a803d546365235c6464235c61732d5a6066215c587929596265225c666b2b5b6364225c6165215c6065205c676a2b5b6264215c6363215c6164205c6a7133596263205c61631f5c62621f5c626d295b62722d5a6b7033595c782c59656b2a5b5b74285a6c6f3359686e2f5a5f732b5a666a2a5b636c295b65702e5a67692a5b68682a5b657431596a6c2f5a6b6b2f5a5e732a5a646b295b587828595e772d59626c285b737b405370824251656a295b677634585889335360722b5a6669295b676e2e5a6768295b62712c5a5b73275a5a73265a65773358686d2e5a6b6f3259646a285b5c772b59696c2e5a626b275b6a6b2e5a6569285b70753a5661712b5a6668285b6767285b71743a56636a275b666e2d5a687131595d72285a61752e596e7c3d546469275b60712a5a676d2d5a626a265b6568275b62702b5a6667275b686c2d5a6d743757667230596369265b6a6a2d5a60752d59656e2c5a6b6e31596468265b6c6d315961702a5a6567265b6666265b67713059666d2c5a5d71275a6a7636576368255b5c71265a5b71255a676c2c5a6467255b646e2b5a6566255b6268245b61742d59696a2c5a63732e595f70285a6367245b66753258656d2b5a6466245b6565245b5e70275a6267235b636e2a5a6b6d3059666c2b5a6366235b5c70255a6465235b64722e59676b2b5a6266225b67702f59686a2b5a6365225b6464225b5f742b596c7033586265215b707036576364215b656c2a5a65712e596264205b6363205b616e285a62631f5b62621e5b677734576e7538566a6d2f59676a2a5a6b6c2f5968692a5a617a3157646c295a60732b59626d285a637932575f6e265a64712d5962722c59656b295a5e6e255a6c7335575d6e245a616d275a666a295a67733158686e2e596769295a6868295a65702d59606d265a696d2e59646b285a63712c59626c275a5f6d255a687231585d732859656a285a5d6d235a647b34565c7327596669285a636b275a6768285a6971315864702c59676e2d59606c255a677c3755646a275a5f722959626b265a686d2d595e6c235a6569275a5e7a2e57696c2d596668275a6767275a636a265a63702b59657a34565d722759606b245a6d7134576469265a5f6b235a626a255a607129596568265a598631536667265a676d2c59616a245a6369255a627830575f712859606a235a75763d536468255a696b2c596269245a6567255a6666255a617029596d7436566169235a6368245a5c7125596069225a5f69215a6467245a67712f586566245a657631576f723656676c2b596168225a6367235a6068215a686b2b596466235a6565235a6267225a63732d585e7026596167215a6366225a616f28596465225a636e29596266215a5c792b576166205a6365215a6464215a606f27596265205a n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range11264 (n : ℕ) (ho : Odd n) (h : 11264 ≤ n) (h' : n < 11776) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 11265 256 0x6365255e6464255e717f43546166245e6d753a59686e315c5d6f285d6265245e626d2b5d6364245e656b2c5d6570305c6165235e6a6c315c6b6b315c6264235e6363235e5b742a5c67692c5d6164225e616d2a5d6263225e677938595e6e285d6163215e6262215e646b2b5d6162205e61611f5e676e305c606d295d626c2a5d656a2b5d60722d5c5d732b5c686d305c66692b5d74743e5767682b5d696c305c636b2a5d6a6b305c616c295d6974365a5e6d275d5f722c5c5b73295c646a2a5d5d6d265d63702e5c5c6d255d606c285d65692a5d6a73365a6970335b66682a5d67672a5d587b2c5a5f6c275d647a3659636a295d646f2e5c616b285d5e6c265d6b6e335b62702d5c6469295d5c6c245d5f79315a5c72295c6568295d626a285d6667295d5b72285c5f712b5c5a72275c5f6b265d5b7a2e5a6369285d666d2e5c616a275d6870325b5d6b245d6468285d6572315b676c2e5c6567285d6666285d6269275d686b2e5c5d71295c696a2e5c5f6a255d626f2c5c6368275d5e6a245d6169265d6c6c325b6467275d5a71265c6566275d5f702a5c6069255d6268265d597d2e59666c2d5c5f69245d5c792e5a6367265d5e70295c6168255d6466265d6565265d686a2d5c69692d5c6068245d6267255d606f2a5c5f68235d5e68225d6366255d5b70265c6465255d656c2c5c6a6d315b70763c576067235d6266245d5f67225d666b2c5c6365245d6464245d6166235d676a2c5c73733c576066225d6265235d6b70345a6364235d646c2b5c6165225d606e295c6065215d6264225d6363225d686e305b6164215d6064205d6263215d5f6e285c6163205d6262205d61621f5d636c2a5c67692b5c68682b5c63712e5b6e743958677c39575d6e265c666f2f5b646b2a5c5c7b2f59606d285c6b733659626c295c71713958656a2a5c676e2f5b64702e5b5f6d275c66692a5c62712d5b67682a5c636b295c616c285c6d6d335a6772325a5d6d255c5c6d245c6a6b2f5b646a295c67833d54606c275c73753d56626b285c6569295c6871325a6573315a6668295c6767295c6d7a3c5661752f5a636a285c616b275c5d6c245c676d2e5b5e762d5a646f2d5b6469285c6d773a57606b265c677534596568285c696b2e5b6667285c5f6b255c6c6d325a656e2d5b5e6b245c6369275c616a265c6771315a67783658636f2c5b6468275c666d2d5b606a255c6567275c6666275c5f752d5a5f6a245c676c2d5b5e6a235c597a2b596368265c6169255c61742e5a696a2d5b6467265c708343516566265c5d792e596268255c5f69235c5e69225c6b6d315a6c6c315a6367255c6168245c636e2b5b6466255c6565255c6068235c627d35576267245c676b2c5b5c752a5a6d7639576366245c6167235c6465245c5b75295a6067225c5f67215c6266235c n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range11776 (n : ℕ) (ho : Odd n) (h : 11776 ≤ n) (h' : n < 12288) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 11777 256 0x5f6e2b5f63642660616d2c5f6474345d5a6f275f5f662460616525605e6623606275335d626425606363256060652460656a2d5f626c2c5f5f6523606164246066692d5f6263246067682d5f606423606f723b5b5f64226061632360626223605f6d2a5f606322605f6321606162226061712f5e6062216061612160606120605e6d295f70743d5a65692c5f6d70385c626b2b5f66682c5f67672c5f5e76305d696b315e6a6a315e5c6d275f62702f5e636a2b5f5c7a315c5f6c295f656e305e616b2a5f567b2c5c64692b5f6870345d5d762f5d5e6c285f65682b5f666d305e66672b5f626a2a5f606b295f61702e5e67823f575c6c265f5b6c255f6a6e345d63692a5f686b305e5f6b285f696a305e616a295f64682a5f5f8138596c70375c65672a5f66662a5f6d6f375c6e6e375c6269295f606a285f5c6b255f6472325d637f3a596873365c6368295f666c2f5e5f6a275f636e2e5e6467295f58762a5d6566295f5e6a265f6177335c686a2f5e5d6a255f6268285f6069275f646d2e5e6a6d335d6674355c6367285f6a71365c5f69265f6466285f6565285f656c2e5e5e69255f6b70365c5d69245f6475345c6267275f6068265f6773355c5e742e5d6366275f676a2e5e6465275f68692e5e6167265f5e68245f5d68235f686e325d6e773d596266265f6067255f6574345c6365265f6464265f5f67245f626d2c5e6166255f6a773a5a6971355c5c742c5d6265255f6066245f6364255f707d42565f66235f5e66225f6165245f72763f58616d2b5e6264245f6363245f5a742a5d5f65225f646b2c5e6164235f6470305d6263235f6064225f5f64215f656a2c5e6163225f6262225f6063215f66692c5e6162215f6062205f6161205f6871345c636b2b5e6a7c3d585c732b5d616c2a5e5f722d5d5f76305c63702f5d646a2b5e61712e5d6374325c6175315c70713a5a65692b5e626b2a5e676d305d66682b5e67672b5e6b6e345c646f2f5d686c305d5f7f3659636a2a5e696b305d6a6a305d616b295e6473325c6771335c64692a5e656e2f5d6274315c5777295c65682a5e6579375a66672a5e5f712c5d6870335c666d2f5d6c74395a61702d5d5a72285d6369295e5c762d5c676c2f5d616a285e5e712b5d6468295e686b2f5d646e2e5d6567295e6666295e6b6d335c6269285e626f2d5d7070395a6774355b5e752e5c656d2e5d6368285e5c71295d59762a5c6169275e6467285e5f702b5d6566285e636e2d5d6273305c616f2c5d6268275e676b2e5d686f325c70733b59686a2e5d6367275e6b74385a646d2d5d6466275e6565275e5f742e5c606f2b5d626e2c5d557d2b5a6267265e656c2d5d5c70285d6a71355b6366265e5b70275d6465265e6167255e5e742d5c636d2c5d5875285c676a2d5d6266255e68692d5d6471305c n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range12288 (n : ℕ) (ho : Odd n) (h : 12288 ≤ n) (h' : n < 12800) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 12289 256 0x5d7d365d5c732e60616c2d61616426625f65256262632662696b33605e6524625d652362606425625b732d6066682e6161632562626225626075335f5e6423625f863d59606324626f713c5d616224625f6323625e63226259732b6060622362616123625f62226264692d61606122625f6121626060216265682d616170306066672d61686b32606174335f626a2c616b7a3f5b646e3160606b2b61627a385d56772b5f5b722c6063692c615e712e606575375e626f3060656d316064682c61616a2b6158923d5465672c6166662c616273335f666c31605d712d6068763a5d62692b61636e3060676b3160606a2a616a6d355f686a316063682b615c712c6059762d5f6b70385e64672b61646d306065662b616670345f5b712b606d6e385e6173325f5e702d605c752f5f62682a616d7d4259606f2e60606929615871286063672a61666b30606471335f64662a6165652a61676a306061682961686930606b733a5d6272325f5f6f2d60616e2e60626729616a6c345f6b6b345f60682861636629615b702a60646529616a70375e6d713a5d5e6f2c6061672861626d2e60666f335f606e2d605f73305f626628616172315f5c742e5f6365286164642861676e335f636c2e606974395d587c305d616627615f6e2c60616d2d606275345e62652761646b2e6063642761606626616a6b335f5a6f2860596f2760656a2e6061652661626c2d6059742b5f626426616363266167682e60606525615d6e2a6073774259666e325f616425617176405a626325615c6e29605f6d2b6060642461676d325f646a2d6061632461626224616576375d686c325f606323615e6d2a606162236166682d6067672d6060622261616122616270305f6061216160602061656e315f636a2c605873295f5c6d28605d722d5f5f6c2a60616b2b6064692c60666d315f6b884654636f305f65682c605f712e5f66672c60676c315f626a2b606b6d355e606b2a60686b315f5d6c2860696a315f646e305f63692b605c6c27605e712d5f5b6c26605f6b296064682b60626f2f5f60702e5f65672b6066662b606575365d5e6b28605d712c5f62692a6073733f5a606a29605d6b2760587a2e5d636e2f5f63682a605b6b2560696e345e616f2e5f64672a606169296065662a605b712a5f6b6c345e646d2f5f5e6a27605a71295f626829605971285f606928606173315e5c6a256063672960717a42586d6e375d646629606565296061682860666b2f5f5e7b345c557d2d5c5e692660676a2f5f626728605d69256060682760616e2d5f636628605b70295f64652860696d335e5f682660616727606a6c335e5e6f2b5f5e6825606375345d62662760656b2e5f6067266063652760646427605d6f2a5f666a2e5f5f6725606166266067692e5f5e6724605d67236062652660 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range12800 (n : ℕ) (ho : Odd n) (h : 12800 ≤ n) (h' : n < 13312) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 12801 256 0x66672f63606326645c6d2b636162266457732b62626a2e635f6325645a7a33605b6d2a6360622564616125645e71306263692e635f622464596d2863606124646a6d376164682e635f6123646060236465672e635f6022645f5f2164686a3362696933625c6c2a636773396059722c6262692d635f7030625b6c2963646d32625e6b2b63606a2c6363682d635c712e62676f36616872396064672d63656c326265662d63626e316261692c635e702f625f6a2b63666b32625c6b2963557a2e60696d366162682c635b6b2863686932625a6b27635e6a2a6363672c635d702e6259712b6264662c6365652c63616e30625d6a2963646c316261682b636d743e5e5f692a635c6a2863637134615c78336062672b635a6a26636179385f626d306263662b6360682a6364652b63606e2f6267693162686831625d6928635a702b6261672a63636c30625f68296359702a625b69266362662a63657337606970386063652a6364642a6360672963607232616b8245595c6f2c625d682763656a3062616629635c6826635f67286366693062626529636768306263642963606d2e625e67276360662863676d34615085305c5d672663586f2862616528635d6e2c625f6627636264286363632863646a2f625f6d2d625e662663606527635c6e2b625d6625635c6624636164276366682f6262632763626b2e62607131615e6d2c625e652563606426635d652463596e286261632663626226635f6425636c6c37605d6d2b625e6424636063256364692e62616225635f6c2c625f63246365682e625e6323636062246361612463646e32615f6223635e622263606123635e6c2b625f612263606022635f6021635289345a63692d62686f366055772b605d6c2a626376375f64682d625f78355f616a2c6265672d6266662d62657135606a6d3660676b32615b6c28626b70395f62692c62696932615e6b2a62616f3061606a2b626d6e395f63682c62646d316159762e605d6b296264672c626173336065662c6261692b625f6a2a62656c3161626e30615b6b27625a6b2662606f2f6162682b62666b31615e6a29626574375f60692a6263672b625e7431606869316164662b6265652b626a6c35606b6b356061682a625f6929625b6a26625f77345f646c30616673375f62672a626b6f385f5e692862737a455963662a62656b306164652a625d6927626378385e5f7331605c692662616729625f68286267693061686830615e77335f62662962636c2f615e68276263652962646429626871375f5d682662616d2e615c682562646b2f61616628625f67276260723160656f336062652862656a2f616364286271733f5c606627625d6725625c67246267682f61666e3360616527625f6626626c6d375f62642762636327625e662562676d336060652662 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range13312 (n : ℕ) (ho : Odd n) (h : 13312 ≤ n) (h' : n < 13824) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 13313 256 0x5f6125666060256664672f655e6124665d6123665f602466657037635e6023665f5f23665e5f22665d6b2c65586c28655f6a2d656f72406063783b6162682e65666f376367723a625c6b2b65646c336463672e6556762e6360692d6564662e6565652e6554762c63656b336468713a625a6b29655c7e396061682d65666a33645d6a2b65647036635f692c656868336462672d65606e3164597530635c6a2a6563662d65636c326464652d6560682c655e692b656b6e3a6258752f635a6a2865596a2765646b326461672c65567930625d692a655f6e30645f682b6562662c6556752d635f76366263652c6564642c65676d36636768326460672b655e682a655a692765686c366361713463606d306461662b656a6a36635d6829657076435e62652b6566783d6063642b655c682865696f3962646a31645b68276560662a655e67296562703463656931646e6e3c6161652a65666831645d67286562642a6563632a65626b30645c672765667138625b6726655e7c3960606529655e6628656a7d435d636a3064616429656174366262632965677038625f6528655c6626655b662565646e3463616b2f64606428655e6527656667306461632865626228655d6526655c7230635f642765626a2f64626f336362733662606327655e64266561622765606b2e645d6425655c6424655f6326655b763262676b34636062266561612665686a34635d63246566662f645f6225655a722e63606125655e6224655d6223655a7631625f612465606024655e6123655f7434625f6023655e6022655f5f226563682e64656c3363686e376257722b6364672e646d713d6065662e64666b33635e70306361692d646a6c3762676a33635f6a2c646869336365703662636d326362682d646d743f5f6c6e3a615a712d6356762d6263672d6460692c64616e316364662d6465652d646188425a637135625f7a386058712b6361682c64656b32635c702e635f692b6461723462626d316362672c6468713961686d36626769326363662c645b702d6364652c64727f49596a6b3662636c316358752e625e7d395f5a702c6361672b64627134625d6f2e635f682a64646b316362662b645f6e2f6358702a6363652b6464642b64656a316360672a645c6f2d6365763a6066693163626c30636768316361662a64676d35625e6e2e635f67296462652a646171336263642a64636b306359742e625a6f2b63606629645f793760687038615d6e2d63646a306361652964627436615f6d2e636264296463632964656e346265723761666830636767306360652864626b2f6367743a606b6d3861616428645e6d2d63626328645f6527645e793660636a2f635a6e2a636b743d5f60642764596e2963586e28636163276462622764616b2e635f64266465682f63646e3362 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range13824 (n : ℕ) (ho : Odd n) (h : 13824 ≤ n) (h' : n < 14336) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 13825 256 0x63662f67646b346664652f6756712c66616d336660682e67676d3865656a34665e692d675f6e32665b7433656669346661672e6767683466696b3865626c33666171366562662e675f682d6759702e6663652e6764642e6767743d63606d3266636b33665e6e316660672d676c6c3b64656e37655e682c675f813f60646a336661662d675c7a38635c733365616c326662652d67627a3d6263642d6766683366676733665a6f2e66676c376558743065636f366560662c67686b3765617438645e672b67527c306361652c675c6e2f666a713d6362642c6763632c675e6d30665f662b67566f2a665f713465646932665a7331655b6e2e6660652b6765683266616b31665e662a6761642b676a743f6262632b675f6c306659733065666c36655f652a67626a316664753b63596e2c66676b366560642a6758732f655c6d2e6661632a6762622a675c7937635e6c2f665b723165646831665f642967557e3462656731666666316660632967616a3066616229675e6428675f7033655d6c2e665f6b2f666a703c635f63286762693066596d2b666062286761612867586d2a665e632767636830665c713165606a2f665f622767646730666061276765663066617639635e622667636d3465707443605f612667606026675b7130655a6c2b665e6125675f6a2e665f60256762682f66616e33655e6024675f5f2467567d34625e5f23675e5e2267656b346564662f6665652f665e6a2d665f733564666a34655b6b2b666a6b38646769346561682e666a6f3b635a6b2a6658712d655d6a2c665f692d6662672e66636c33656271366456712b6563662e665b702f6564652e665779326360682d66646b33655e692c66616d32655b6a2a665d6f30655a702e6561672d665a6a2966676d3764596a28665d692b6662662d6667683365626c326563652d6664642d665c6f2f655c692a6653792e6360672c66606d31655e682b665b692966627438636585455c61662c66596927666a6e3a636075376362652c665f672b6663642c66616c31655c7a3762656932655c6829665f6d306560662b66676732655e672a66596f2c655a68276661652b66676c3664586f2b6562642b6663632b665f662a6667703963606c3065636a31655c67286655782f6360652a665b6727665e6629666469316561642a66577b336262632a66656831655d6628665f6529665c7634635f6c2f655c662766596e2b65606429666b6c39635e65286661632966626229665c6d2d65607033645d6527665f642866636930655c6526665b652566606328665b6d2c656162286663723763527b2e62656730655d6426665f6327665c6425665d6c2d6560622766616127665e632666586d296565743a625d6325665f62266664713763606126665b7935625e62256663682f655d622466 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range14336 (n : ℕ) (ho : Odd n) (h : 14336 ≤ n) (h' : n < 14848) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 14337 256 0x5a692b69636a346861773c6560662e6959692a695c6e3168586929695c682c6961652e696c78456264753d6562642e6963632e69666734685b682b6966703b665f662d695b6e30685d672c695a682a694f8233635f6c326860652d6958682869636e37675378306661642d695e662c6962632d695b76366663693368686e3b665b672a69606b32685f652c69646833685d662b695e6c31685967286960642c696b6b3b66586e2d6861632c6962622c695e652b69576e2c685b6d2f68566e2b685b662969626e36675f642b695a6628695d652a696a76426360632b695a6d2e6861622b69636832685c6529695e642a69636d3667646732685b652869656632685f632a695e6b30685d64296960622a6961612a69646c3667616931685c6428695e6329695b6c2e685b6427695a6426695f62296962683168606129695d7436665f7337665a6c2d685c6327695e6228695b632669646631685f612869606028695d6227695c6b2e6863743b655c6226695e612769576c2a685f602769616830685d612669666e39665c6125695e6026695f5f2669626730685d6025695c6024695e5f2569636630685d5f24695e5e24695d5e2369686c3966596b2b6860682f68666935675c6a2d68576b29685e692e6861713766626c346761672f686a6e3c655d7335665b6a2c686b6d3c6562662f68557932655f682e6863652f6864642f68567f37635e6e326754793165596a2a6855752f6660672e68537930655c692c6853752d665e682d686569346761662e685b773665666834675b692b6862652e685f6d326763642e685f672d685d682c68626b33675874316659692968586928685b73336660662d68717445615c682b68636a33675e672c6861652d685d7234665e6d316762642d6863632d6856742f66656d37665f662c685d672b685968286866673367626f36665977346560652c685e7537655c672a685f6c316761642c68676b376662632c685b672968686a3766696937665a6728685f652b685d662a686369326758733066606b316760642b6862793d635c66296861632b6862622b68656732675b662868647139655a662768616a31675f642a685d652968656c366655732d6660632a685f6b306761622a68626931675e6429685b6527685a652668537e3363676a36665f6329685d6428685976336560622968616129685c642768656631675e63286861793c6358722f666b723f635f6228685d632768606128685b7131665c6326685b6325685e6227685f6a2f67626830675f61276860602768656b35665c622568636730675e6126686a6b39655f6026685d6125685c612468676935665e6025685f5f25685d60246859712f665e5f24685d5f23685e5e236862713765636c3466547d336358712e6662672f6770704162677d4360666e3865 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range14848 (n : ℕ) (ho : Odd n) (h : 14848 ≤ n) (h' : n < 15360) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 14849 256 0x5e652d6b5c662c6b5867296b5e7036696a6f3f676467346a5f642d6b6566346a5b662b6b6a6b3c6860632d6b64703b6861622d6b5a662a6b656b3869657640665966296b5e642c6b5c652b6b666a38695f6f3669527730685f632c6b6268336a5b652a6b60622c6b61612c6b62713a685a65296b577634685965286b6466336a5e632b6b5c642a6b636c37696069326a5f622b6b6072396860612b6b5c7034695d632a6b5a64286b5964276b6168326a597132695e622a6b5c63296b6a6a3b685f612a6b60602a6b5b63286b64763f665d62296b6366326a676837696465326a5e61296b5c62286b5f60296b626c36695b62276b5a62266b5d61286b656e3a6866713d675e60286b5f5f286b5e69306a5b61266b627039685d60276b666d3a685e5f276b5c60266b5b60256b646a36695d5f266b5e5e266b5c5f256b607138685d5e256b5c5e246b5d5d246b66683669676736696067306a55753168587030695b6f3269608042635f6d34696166306a626b3569646e396857702f696265306a67733f666364306a5b73356856702e695f672f6a5f783c6655702d695d682e6a67764165537c34666469356960662f6a5e6d3369666c396865683569527c336661652f6a5e672e6a616b346962642f6a63632f6a686a3968586f2f69607037685b6e31695f662e6a5f6c3369626a34695d672d6a686e3c675973336860652e6a566f2d6953742e686369346961642e6a6d6d3f6662632e6a606b33696468346963753d665b72346865673469666634695f652d6a5f7036685d7135685d662c6a616a336960642d6a57733168586e2e6961632d6a62622d6a5b6d30695e652c6a62693369567330685d6c3169566e2c69556e2b695f642c6a636833695c7134685d652b6a60632c6a6467336961622c6a6566336953863a62686d3b675e642b6a5e6b31696a6f3e66696c3b67616e36685f632b6a58723168586d2d6960622b6a61612b6a5e773a665b6c2f69626832695f6a31695e632a6a5d6b306968683768636732695f622a6a597c396560612a6a5d63296a6b7a46626069316955722e6867713d665e62296a5c6b2f695e6a30695f61296a6060296a616831695d62286a676d3a67646b3668576c2b695e61286a626731695f60286a5f693069656a36685d61276a5b703268646531695e60276a5f5f276a676836685d6f33685d60266a6b6d3d665e5f266a596b2c695c6a2e695d5f256a5e5e256a616730695d5e246a5d5d236a5e763966636b3568626630695b6a2d695c6f326863653069646430695d692e69646a35685b803d635a6a2c695e793b6567703c6660672f69616c3468596a2b69666835685c692d695e682e6961662f6957702e685f6d33685d6e326862652f69626b346863642f6955702c685f672e695a6f30685d682d696a6d3c66 n (by decide +kernel) (by omega) (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem range15360 (n : ℕ) (ho : Odd n) (h : 15360 ≤ n) (h' : n < 15872) : Sol n := by
  obtain ⟨k,hk⟩ := ho
  apply check_ok 15361 256 0x517a33696b7042685f612c6d60602c6d56793769576c2e6c606d376b6d6e42685d622b6d5a6b306c6167336c5e69326c5e612b6d5c6a316c5f602b6d5c622a6d5671316b6668386b6365336c6464336c5d612a6d5f68326c5970336b5e602a6d5f5f2a6d5b6a306c5c61296d61703a6a626b376b6067326c5d60296d6d7446665e5f296d566b2c6c556b2b6c5c60286d636a376b5e68316c5d5f286d5e5e286d527933696364326c5c5f276d596a2e6c5d5e276d6a7041685f67316c5c5e266d5d5d266d586a2d6c5c5d256d5c5c246d616b366b6066316c55702f6b566a2b6c596f326b54702e6b6165316c5a692e6c6b6b3e696264316c6363316c5c682f6c5b6e336b567b386859692d6c597a3a686369366b5f66306c65703d6958692c6c6b7545665b682e6c5d672f6c6065306c6567366b6666366b537833696164306c566f2f6b6263306c5c6d336b5e662f6c616a356b5c672e6c546f2d6b59682c6c596e316b547b36685f652f6c58682b6c6269356b57682a6c5b672d6c60642f6c5b6d326b586e306b61632f6c62622f6c6a6b3d695a672c6c6467356b5e652e6c6566356b5c662d6c59672b6c616e386a5a6d316b5f642e6c5767296c56803b665e6b336b60632e6c5d652d6c61622e6c6769396a6868396a596d306b5a662b6c62713b695e642d6c637740675c652c6c5f6a336b5866296c5f632d6c68703f685d6b326b60622d6c61612d6c5d642c6c576d2e6b5f763c686069336b5a652a6c566d2d6b5e632c6c5965296c5c642b6c5f793e675f622c6c6168336b60612c6c616d376a5b642a6c5d632b6c6669386a6267336b5a64296c577937685e622b6c6366336b5c632a6c5f612b6c60602b6c5d6a316b5c773a685b63296c5d622a6c537631695a63286c5963276c5e612a6c5a6b2f6b5f602a6c5b803f65606d366a6167326b5b62286c5d61296c5a62276c596b2e6b5e60296c5f5f296c5c61286c6365326b6464326b5b61276c5d60286c5b6a2f6b5e5f286c5d69306b5c60276c566b2b6b5b60266c5d5f276c5e5e276c5f6d356a5c5f266c5b5f256c5d5e266c6166316b5c5e256c5d5d256c5c5d246c6265316b636a366a6364316b587434695d723769586a2c6b5f67306b6469366a5b692e6b566a2a6b5d682f6b6568366a676b3a696066306b57743369686a3a695a692d6b6a7040676165306b607038695e672f6b6264306b6363306b5c7236695e713769626a356a58692b6b64713c685f662f6b6a6c3d685b682d6b547833685d672e6b5f743a6860652f6b547430694f7f33665a682c6b61642f6b52742e6962632f6b5e662e6b5c672d6b5e6c336a666b396958682a6b5768296b616a346a5f652e6b666f3c685b672c6b6d7042665d662d6b60642e6b538f405f6269346a61632e6b62622e6b636d38695d6c326a n (by decide +kernel) (by omega) (by omega)
  omega

theorem small (n : ℕ) (ho : Odd n) (h : n < 15625) : Sol n := by
  by_cases h15 : n < 7680
  ·
    by_cases h7 : n < 3584
    ·
      by_cases h3 : n < 1536
      ·
        by_cases h1 : n < 512
        ·
          exact range0 n ho (by omega) (by omega)
        by_cases h2 : n < 1024
        ·
          exact range512 n ho (by omega) (by omega)
        exact range1024 n ho (by omega) (by omega)
      by_cases h5 : n < 2560
      ·
        by_cases h4 : n < 2048
        ·
          exact range1536 n ho (by omega) (by omega)
        exact range2048 n ho (by omega) (by omega)
      by_cases h6 : n < 3072
      ·
        exact range2560 n ho (by omega) (by omega)
      exact range3072 n ho (by omega) (by omega)
    by_cases h11 : n < 5632
    ·
      by_cases h9 : n < 4608
      ·
        by_cases h8 : n < 4096
        ·
          exact range3584 n ho (by omega) (by omega)
        exact range4096 n ho (by omega) (by omega)
      by_cases h10 : n < 5120
      ·
        exact range4608 n ho (by omega) (by omega)
      exact range5120 n ho (by omega) (by omega)
    by_cases h13 : n < 6656
    ·
      by_cases h12 : n < 6144
      ·
        exact range5632 n ho (by omega) (by omega)
      exact range6144 n ho (by omega) (by omega)
    by_cases h14 : n < 7168
    ·
      exact range6656 n ho (by omega) (by omega)
    exact range7168 n ho (by omega) (by omega)
  by_cases h23 : n < 11776
  ·
    by_cases h19 : n < 9728
    ·
      by_cases h17 : n < 8704
      ·
        by_cases h16 : n < 8192
        ·
          exact range7680 n ho (by omega) (by omega)
        exact range8192 n ho (by omega) (by omega)
      by_cases h18 : n < 9216
      ·
        exact range8704 n ho (by omega) (by omega)
      exact range9216 n ho (by omega) (by omega)
    by_cases h21 : n < 10752
    ·
      by_cases h20 : n < 10240
      ·
        exact range9728 n ho (by omega) (by omega)
      exact range10240 n ho (by omega) (by omega)
    by_cases h22 : n < 11264
    ·
      exact range10752 n ho (by omega) (by omega)
    exact range11264 n ho (by omega) (by omega)
  by_cases h27 : n < 13824
  ·
    by_cases h25 : n < 12800
    ·
      by_cases h24 : n < 12288
      ·
        exact range11776 n ho (by omega) (by omega)
      exact range12288 n ho (by omega) (by omega)
    by_cases h26 : n < 13312
    ·
      exact range12800 n ho (by omega) (by omega)
    exact range13312 n ho (by omega) (by omega)
  by_cases h29 : n < 14848
  ·
    by_cases h28 : n < 14336
    ·
      exact range13824 n ho (by omega) (by omega)
    exact range14336 n ho (by omega) (by omega)
  by_cases h30 : n < 15360
  ·
    exact range14848 n ho (by omega) (by omega)
  exact range15360 n ho (by omega) (by omega)

end CubeRows

theorem result : A273458Bridge.H2 := by
  intro n _
  rcases Nat.even_or_odd n with he | ho
  · exact CubeRows.ordered_even ThreeSquares.three_squares n he
  by_cases h : 15625 ≤ n
  · exact CubeRows.large n ho h
  exact CubeRows.small n ho (by omega)

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a273458.main :=
  by
    intro n
    rcases Nat.lt_or_ge 300 n with hN | hN
    · exact Child1.result n hN
    · exact Child0.result n hN
