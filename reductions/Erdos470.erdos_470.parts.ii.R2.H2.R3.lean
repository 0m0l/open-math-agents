import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2
import Mathlib

/-!
# Moving floor quotients for primitive weird numbers

The low-excess construction for `2^k p q` takes `M=2^(k+1)-1`,
`p=M+d`, and `C=M*(p+1)`. In the window `C/(d+1)<q<C/d`, it
requires the excess to fall outside the small-divisor blocks modulo p.
An exact quotient condition is `q=⌊j*p/d⌋` with a nonzero remainder.

The arithmetic hypothesis removes the modular test from the search for
prime pairs. The open distribution hypothesis restricts `d` to the scale
`M^(2/3)`, where the quotient window has about `M^(1/3)` indices.
An almost-prime count in this window does not give the second prime.

Low-excess parent construction by @OrangeHeadz. Research and
formalization for @parton69 with Codex, December 2026.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3

/-- The quotient with nonzero remainder forces the required large residue. -/
def H1 : Prop :=
  ∀ M d j : ℕ, 2 ≤ d →
    let p := M + d
    let q := j * p / d
    let C := M * (p + 1)
    0 < (j * p) % d → d * q < C →
      M + 1 ≤ (C - d * q) % p

/-- Prime values in the moving floor quotient window at unbounded dyadic
scales. The cubed inequalities avoid a real-valued power in the scale bound. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k d j : ℕ, K ≤ k ∧ 4 ≤ k ∧ 2 ≤ d ∧
    let M := 2 ^ (k + 1) - 1
    let p := M + d
    let q := j * p / d
    let C := M * (p + 1)
    M ^ 2 ≤ d ^ 3 ∧ d ^ 3 ≤ 8 * M ^ 2 ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      0 < (j * p) % d ∧ C < (d + 1) * q ∧ d * q < C

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R2.H2 := by
  intro hArithmetic hPrimes K
  obtain ⟨k, d, j, hk, _, hd, hwindow⟩ := hPrimes K
  let N := 2 ^ (k + 1)
  let M := N - 1
  let p := M + d
  let q := j * p / d
  let C := M * (p + 1)
  let A := M * (p + 1) * (q + 1)
  let B := N * p * q
  change M ^ 2 ≤ d ^ 3 ∧ d ^ 3 ≤ 8 * M ^ 2 ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    0 < (j * p) % d ∧ C < (d + 1) * q ∧ d * q < C at hwindow
  obtain ⟨_, _, hp, hq, hpq, hrem, hlo, hhi⟩ := hwindow
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hMN : M + 1 = N := by dsimp [M]; omega
  have hNp : N < p := by dsimp [p]; omega
  have hNq := hNp.trans hpq
  have hexcess : A + d * q = B + C := by
    dsimp only [A, B, C]
    rw [← hMN]
    dsimp only [p]
    ring
  rw [add_mul, one_mul] at hlo
  have hA : B < A := by omega
  have hAq : A < B + q := by omega
  have hdiff : A - B = C - d * q := by omega
  have hres := hArithmetic M d j hd hrem hhi
  change M + 1 ≤ (C - d * q) % p at hres
  refine ⟨k, p, q, hk, hp, hq, hNp, hNq, hpq.ne, hA, hAq, ?_⟩
  change N ≤ (A - B) % p
  rw [hdiff, ← hMN]
  exact hres

end OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3
