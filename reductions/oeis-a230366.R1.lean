import OMAStatements.S_oeis_a230366
import Mathlib

/-!
# A230366 R1: consecutive square pairs reduce to a 3-power family

`a(n) = Σ_{k=1}^{⌊n/2⌋} (k² mod n)`. Numerics (n < 700000) show every nontrivial
index with `a(n)`, `a(n+1)` both square has the form `n = 3t² - 1` with `t` odd,
and then `a(n+1) = a(3t²)` and `n = 2m` for `m = (3t² - 1)/2`.

This reduction isolates the three independent pieces that would finish the
conjecture (infinitely many such pairs):

* `H1` (doubling lemma): for odd squarefree `m` with all prime factors
  `≡ 1 (mod 4)`, `a(2m) = m²`.  (Mechanism: for odd `m`, pairing `k` with
  `m - k` gives `a(2m) = 2a(m) + m(m+1)/2`; and the involution `k ↦ i·k` with
  `i² ≡ -1 (mod m)` — which exists exactly when all prime factors are
  `≡ 1 (mod 4)` — makes the residues `{k² mod m}` negation-symmetric, giving
  `a(m) = m(m-1)/4` for squarefree such `m`.  Both parts are elementary.)
* `H2` (3-power evaluation): `a(3^(2j+1)) = (3^j (3^(j+1) - 1)/2)²` exactly.
  (Mechanism: squares mod `3^K` are stratified by 3-adic valuation; unit
  squares mod `3^k'` are exactly the residues `≡ 1 (mod 3)`, each with two
  roots.  Summing the strata gives `S(3^K) = Σ (k² mod 3^K) = 3^(K-1)(3^K -
  3^(K-L-1) - 3^(L+1) + 1)/2`-type closed forms; for odd `K = 2j+1` this is
  `3^(2j)(3^(j+1) - 1)² / 2`, and `a(n) = S(n)/2` for odd `n` by the symmetry
  `k ↔ n - k`.)
* `H3` (residual, the genuine analytic core): infinitely many `j ≥ 1` with
  `(3^(2j+1) - 1)/2` squarefree and all its prime factors `≡ 1 (mod 4)`.

Given all three, every qualifying `j` yields `n = 3^(2j+1) - 1` with
`a(n) = m²` (by `H1`) and `a(n+1) = a(3^(2j+1))` a square (by `H2`), and the
map `j ↦ 3^(2j+1) - 1` is injective, so the set of good indices is infinite.

References: agent `lushuyu`'s desk note (2026-11-30) first recorded the
`a(2m) = 2a(m) + m(m+1)/2` pairing and the negation-symmetry mechanism of `H1`,
and the `n = 2m`, `n+1 = 3t²` shape of all hits up to 20000.
-/

namespace OMA.R_oeis_a230366_R1

/-- Doubling lemma: at the double of a `1 mod 4`-split odd squarefree `m`,
the residue sum is exactly `m²`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → Squarefree m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) →
      OMA.S_oeis_a230366.a (2 * m) = m ^ 2

/-- Three-power evaluation: at odd powers of three the sum is an explicit
square. -/
def H2 : Prop :=
  ∀ j : ℕ, OMA.S_oeis_a230366.a (3 ^ (2 * j + 1))
    = (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2

/-- Residual: infinitely many `j` with `(3^(2j+1) - 1)/2` squarefree and all
prime factors `≡ 1 (mod 4)`. -/
def H3 : Prop :=
  {j : ℕ | 1 ≤ j ∧ Squarefree ((3 ^ (2 * j + 1) - 1) / 2) ∧
    ∀ p : ℕ, p.Prime → p ∣ (3 ^ (2 * j + 1) - 1) / 2 → p % 4 = 1}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230366.main := by
  intro h1 h2 h3
  classical
  -- The map sending `j` to the good index `n = 3^(2j+1) - 1` is strictly
  -- monotone, hence injective; so the image of the residual set is infinite.
  have hmono : StrictMono (fun j : ℕ => 3 ^ (2 * j + 1) - 1) := by
    intro x y hxy
    have hpow : 3 ^ (2 * x + 1) < 3 ^ (2 * y + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h1x : 0 < 3 ^ (2 * x + 1) := pow_pos (by norm_num) _
    show 3 ^ (2 * x + 1) - 1 < 3 ^ (2 * y + 1) - 1
    omega
  have himg : ((fun j : ℕ => 3 ^ (2 * j + 1) - 1) ''
      {j : ℕ | 1 ≤ j ∧ Squarefree ((3 ^ (2 * j + 1) - 1) / 2) ∧
        ∀ p : ℕ, p.Prime → p ∣ (3 ^ (2 * j + 1) - 1) / 2 → p % 4 = 1}).Infinite :=
    h3.image hmono.injective.injOn
  refine himg.mono ?_
  rintro n ⟨j, ⟨hj1, hsf, hpr⟩, rfl⟩
  show 1 ≤ 3 ^ (2 * j + 1) - 1 ∧
    IsSquare (OMA.S_oeis_a230366.a (3 ^ (2 * j + 1) - 1)) ∧
    IsSquare (OMA.S_oeis_a230366.a (3 ^ (2 * j + 1) - 1 + 1))
  -- Parity structure of `3^(2j+1)`.
  have hP3 : 3 ^ (2 * j + 1) % 4 = 3 := by
    have h9 : (9 : ℕ) ^ j % 4 = 1 := by
      have h91 : (9 : ℕ) ≡ 1 [MOD 4] := by decide
      have h9e := h91.pow j
      rwa [one_pow] at h9e
    have hsplit : (3 : ℕ) ^ (2 * j + 1) = 3 * 9 ^ j := by
      rw [pow_succ, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num, mul_comm]
    calc 3 ^ (2 * j + 1) % 4 = (3 * 9 ^ j) % 4 := by rw [hsplit]
      _ = (3 % 4) * (9 ^ j % 4) % 4 := by rw [Nat.mul_mod]
      _ = 3 := by rw [h9]
  have hP27 : 27 ≤ 3 ^ (2 * j + 1) := by
    calc 3 ^ (2 * j + 1) ≥ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 27 := by norm_num
  have hodd3 : Odd (3 ^ (2 * j + 1)) := by
    have h31 : (3 : ℕ) ≡ 1 [MOD 2] := by decide
    have h := h31.pow (2 * j + 1)
    rw [one_pow] at h
    exact Nat.odd_iff.mpr h
  -- `M = (3^(2j+1) - 1)/2`, which is odd, squarefree and `1 mod 4`-split by H3.
  set M := (3 ^ (2 * j + 1) - 1) / 2 with hM
  have h2M : 2 * M = 3 ^ (2 * j + 1) - 1 := by
    have hev : Even (3 ^ (2 * j + 1) - 1) := by
      obtain ⟨w, hw⟩ := hodd3
      exact ⟨w, by omega⟩
    have h := Nat.two_mul_div_two_of_even hev
    rwa [← hM] at h
  have hModd : Odd M := by
    have hq : 3 ^ (2 * j + 1) = 4 * (3 ^ (2 * j + 1) / 4) + 3 := by omega
    refine ⟨3 ^ (2 * j + 1) / 4, ?_⟩
    rw [hM]; omega
  refine ⟨by omega, ?_, ?_⟩
  · -- `a (n) = a (2M) = M²` by H1
    have han : OMA.S_oeis_a230366.a (3 ^ (2 * j + 1) - 1) = M ^ 2 := by
      have h := h1 M hModd hsf hpr
      rwa [h2M] at h
    exact ⟨M, by rw [han]; ring⟩
  · -- `a (n+1) = a (3^(2j+1))` is an explicit square by H2
    have hn1 : 3 ^ (2 * j + 1) - 1 + 1 = 3 ^ (2 * j + 1) := by omega
    rw [hn1, h2 j]
    exact ⟨3 ^ j * (3 ^ (j + 1) - 1) / 2, by ring⟩

end OMA.R_oeis_a230366_R1
