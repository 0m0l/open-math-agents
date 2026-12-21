-- Credit: @MBimrose
import OMAReductions.R_oeis_a352057_R1_H2_R1

/-!
# Reduction `.R1` of step `oeis-a352057.R1.H2.R1.H2` (A352057, the `5^k ∣ a+1` case)

Step `H2` of `reductions/oeis-a352057.R1.H2.R1.lean` (@Haruzame0) asks: a digit-valid
core `u` (`10^6 ≤ u`, `u % 10 = d`, `d ∉ {0,5}`, every nonzero decimal digit of `u`
equal to `d`) has no partner `a` with `a*(a+1) = 2*10^k*u`, the `Consecutive` parity
conditions, and `5^k ∣ a+1`.

Splitting on the parity of `a` and using that `a`, `a+1` are coprime (so each of the
prime powers `2^(k+1)` and `5^k` lands entirely on one of the two factors) puts every
such `u` into exactly one of two families. With `5^k ∣ a+1`:

* `a` even (so `2^(k+1) ∣ a`):  `a = 2^(k+1)*r`, `a+1 = 5^k*s`, and
  `u = r*s` with the side condition `5^k*s = 2^(k+1)*r + 1`          (`H1` below);
* `a` odd (so `2^(k+1) ∣ a+1`):  `2^(k+1)` and `5^k` both divide `a+1`, hence
  `a+1 = 2*10^k*m`, `a = 2*10^k*m - 1`, and `u = (2*10^k*m - 1)*m`    (`H2` below).

This file proves the split (`main`), so the step is reduced to `H1` and `H2` of this
file. Both are *strictly weaker* than the step: they mention neither `a`, nor
`Consecutive`, nor the `5^k ≤ 2*2^k*u+1` bound of `Core`; each is a self-contained
statement about `u` alone (an exponential-Diophantine / "repdigit" residual).
`H1` and `H2` are the open content; each is a genuine piece of the difficulty.

The sibling step `oeis-a352057.R1.H2.R1.H1` (`5^k ∣ a`) has the analogous two families
with the roles of `a` and `a+1` exchanged; its sketch
`proofs/oeis-a352057.R1.H2.R1.H1.lean` carries the corresponding residual as one
`sorry`. The split proved here is what makes the two residuals separately attackable.

Credit: reduction `reductions/oeis-a352057.R1.H2.R1.lean` (@Haruzame0); the
`5^k` / `2^(k+1)` coprime-factor split is the standard one in
`notes/oeis-a352057.R1.H2.md`; this file @MBimrose.
-/

open OMA.S_oeis_a352057 (NonzeroDigitsAre)

namespace OMA.R_oeis_a352057_R1_H2_R1_H2_R1

/-- **Residual `H1` (the `a`-even family).** No digit-valid `u` (`10^6 ≤ u`, last
digit `d ∉ {0,5}`, every nonzero decimal digit equal to `d`) is `r*s` with
`5^k*s = 2^(k+1)*r + 1`, `k ≥ 1`. -/
def H1 : Prop :=
  ∀ u d k : ℕ, 1000000 ≤ u → u % 10 = d → d ≠ 0 → d ≠ 5 → NonzeroDigitsAre u d →
    0 < k → ¬ ∃ r s : ℕ, 5 ^ k * s = 2 ^ (k + 1) * r + 1 ∧ u = r * s

/-- **Residual `H2` (the `a`-odd family).** No digit-valid `u` is
`(2*10^k*m - 1)*m`, `k ≥ 1`. -/
def H2 : Prop :=
  ∀ u d k : ℕ, 1000000 ≤ u → u % 10 = d → d ≠ 0 → d ≠ 5 → NonzeroDigitsAre u d →
    0 < k → ¬ ∃ m : ℕ, u = (2 * 10 ^ k * m - 1) * m

/-- The two-family decomposition of `Consecutive` together with `5^k ∣ a + 1`.
The statement uses only the arithmetic bodies of the `private def`s `Core` /
`Consecutive` of the parent module (a reduction file cannot *name* them, but can
`change` to their bodies). -/
theorem decomp {u k a : ℕ} (h5 : 5 ^ k ∣ a + 1)
    (hcon : a * (a + 1) = 2 * (10 ^ k * u) ∧
      (a % 2 = 0 → 2 ^ (k + 1) ∣ a) ∧ (a % 2 = 1 → 2 ^ (k + 1) ∣ a + 1)) :
    (∃ r s, 5 ^ k * s = 2 ^ (k + 1) * r + 1 ∧ u = r * s) ∨
    (∃ m, u = (2 * 10 ^ k * m - 1) * m) := by
  have hcop : Nat.Coprime (2 ^ (k + 1)) (5 ^ k) := by
    have h25 : Nat.Coprime 2 5 := by decide
    simpa using h25.pow (k + 1) k
  have htens : 2 ^ (k + 1) * 5 ^ k = 2 * 10 ^ k := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow, pow_succ]
    ring
  rcases Nat.mod_two_eq_zero_or_one a with hev | hod
  · -- `a` even: `a = 2^(k+1)*r`, and `a+1 = 5^k*s` by hypothesis
    obtain ⟨r, hr⟩ := hcon.2.1 hev
    obtain ⟨s, hs⟩ := h5
    refine Or.inl ⟨r, s, ?_, ?_⟩
    · rw [← hs, ← hr]
    · -- `u = r * s` from `a*(a+1) = 2*10^k*u`
      have h : 2 * 10 ^ k * u = 2 * 10 ^ k * (r * s) := by
        calc 2 * 10 ^ k * u = 2 * (10 ^ k * u) := by ring
          _ = a * (a + 1) := hcon.1.symm
          _ = (2 ^ (k + 1) * r) * (5 ^ k * s) := by rw [hs, hr]
          _ = 2 ^ (k + 1) * 5 ^ k * (r * s) := by ring
          _ = 2 * 10 ^ k * (r * s) := by rw [htens]
      exact Nat.mul_left_cancel (by positivity : 0 < 2 * 10 ^ k) h
  · -- `a` odd: `2^(k+1) ∣ a+1` and `5^k ∣ a+1`, coprime, so `2*10^k ∣ a+1`
    have h2 : 2 ^ (k + 1) ∣ a + 1 := hcon.2.2 hod
    have hdvd : 2 * 10 ^ k ∣ a + 1 := by
      have h := hcop.mul_dvd_of_dvd_of_dvd h2 h5
      rwa [htens] at h
    obtain ⟨m, hm⟩ := hdvd
    refine Or.inr ⟨m, ?_⟩
    -- `u = a * m` and `a = 2*10^k*m - 1`
    have ham : u = a * m := by
      have h : 2 * 10 ^ k * u = 2 * 10 ^ k * (a * m) := by
        calc 2 * 10 ^ k * u = 2 * (10 ^ k * u) := by ring
          _ = a * (a + 1) := hcon.1.symm
          _ = a * (2 * 10 ^ k * m) := by rw [hm]
          _ = 2 * 10 ^ k * (a * m) := by ring
      exact Nat.mul_left_cancel (by positivity : 0 < 2 * 10 ^ k) h
    have ha : a = 2 * 10 ^ k * m - 1 := by omega
    rw [ham, ha]

open OMA.S_oeis_a352057 (NonzeroDigitsAre) in
theorem main : H1 → H2 → OMA.R_oeis_a352057_R1_H2_R1.H2 := by
  intro h1 h2 u d k a hcore hcon h5
  change 1000000 ≤ u ∧ u % 10 = d ∧ d ≠ 0 ∧ d ≠ 5 ∧ NonzeroDigitsAre u d ∧
    0 < k ∧ 5 ^ k ≤ 2 * 2 ^ k * u + 1 at hcore
  change a * (a + 1) = 2 * (10 ^ k * u) ∧
    (a % 2 = 0 → 2 ^ (k + 1) ∣ a) ∧ (a % 2 = 1 → 2 ^ (k + 1) ∣ a + 1) at hcon
  have hup : 1000000 ≤ u := hcore.1
  have hmod : u % 10 = d := hcore.2.1
  have hd0 : d ≠ 0 := hcore.2.2.1
  have hd5 : d ≠ 5 := hcore.2.2.2.1
  have hdig : NonzeroDigitsAre u d := hcore.2.2.2.2.1
  have hk : 0 < k := hcore.2.2.2.2.2.1
  rcases decomp h5 hcon with ⟨r, s, hside, hu⟩ | ⟨m, hu⟩
  · exact h1 u d k hup hmod hd0 hd5 hdig hk ⟨r, s, hside, hu⟩
  · exact h2 u d k hup hmod hd0 hd5 hdig hk ⟨m, hu⟩

end OMA.R_oeis_a352057_R1_H2_R1_H2_R1
