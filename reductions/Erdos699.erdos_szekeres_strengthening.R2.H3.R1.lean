import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R2
import Mathlib

/-! # Bundled smooth-block reduction for canonical step Erdos699.erdos_szekeres_strengthening.R2.H3

Credit: @MBimrose

This file packages the repaired `H3Obligations` assembly under the canonical
parent step `OMA.R_Erdos699_erdos_szekeres_strengthening_R2.H3`.

The two bundled hypotheses are the central and general smooth-block exclusion
obligations (the general one includes `p < s*m`).  Neither is proved here.
-/




/-
# Uniform R2.H3 obligations and assembly theorem (Erdős 699)

Canonical parent-dependent reduction for
`OMA.R_Erdos699_erdos_szekeres_strengthening_R2.H3`, in namespace
`OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1`.

This file formalizes an explicit *uniform obligation decomposition* of the
Erdős 699 `R2.H3` target and proves the conditional assembly theorem
`h3_from_obligations`:

* `CentralSmoothBlockExclusion` (central `b = 2, s = 1`, all primes `p ≥ 5`):
  every large central smooth block contains an odd offset which is not
  `p`-smooth.
* `GeneralSmoothBlockExclusion` (noncentral `¬(b = 2 ∧ s = 1)`): under
  `NoWitness` (no prime `q > p` with `n % q < p` dividing `C(n,j)`) and `p < s*m`
  (i.e. `p < j`, the `R2.H3` condition), every
  large smooth block contains an offset `1 ≤ a < p` with `b ∤ a` such that
  `n - a` is not `max p ((b-s)(p-1))`-smooth.
* `h3_from_obligations`: assuming both named obligations, one obtains exactly
  the `R2.H3` conclusion with threshold `max` of the two thresholds.

**Scope caveat.** This is a conditional structural implication from the two
named obligations.  Neither obligation is proved in this file, and the file is
*not* an unconditional proof of `R2.H3` / Erdős 699.

The residue-alignment / Lucas helpers needed for
`non_aligned_prime_is_witness` are self-contained helpers in this file.
The central odd-offset witness lemma is proved directly here via the
single-digit Lucas criterion.
-/

open Nat

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1

/- ## Definitions -/

/-- No-witness hypothesis: no prime `q > p` with `n % q < p` divides `C(n,j)`. -/
private def NoWitness (n j p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → p < q → n % q < p → ¬ q ∣ n.choose j

/-- Local smoothness: every prime divisor of `N` is at most `p`. -/
private def IsPSmooth (p N : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ N → q ≤ p

/-- Central `b = 2, s = 1` smooth-block exclusion obligation (all primes
`p ≥ 5`; the `p ≥ 11` part is established mathematically elsewhere, while
`p = 5, 7` are settled by the fixed-`p` analysis/literature and are included
here so the uniform obligation matches the `R2.H3` central branch after the
`p = 3, 2j = n` clause is excluded). -/
private def CentralSmoothBlockExclusion : Prop :=
  ∃ N : ℕ, ∀ p m : ℕ, p.Prime → 5 ≤ p → p < m → N < 2 * m →
    ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ a % 2 = 1 ∧ ¬ IsPSmooth p (2 * m - a)

/-- Noncentral smooth-block exclusion obligation.  The central case
`b = 2, s = 1` is excluded since it is covered by
`CentralSmoothBlockExclusion`.  Under `NoWitness`, the accepted `Narp.lean`
result says every such `n - a` *is* `T`-smooth, so this obligation is exactly
the uniform large-`n` exclusion of the noncentral smooth block. -/
private def GeneralSmoothBlockExclusion : Prop :=
  ∃ N : ℕ, ∀ n b s m p : ℕ, N < n → p.Prime → 3 ≤ p →
    p < s * m → 2 * s ≤ b → 0 < m → p < n → n = b * m → Nat.Coprime b s →
    ¬ (b = 2 ∧ s = 1) → NoWitness n (s * m) p →
    ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ ¬ b ∣ a ∧
      ¬ IsPSmooth (max p ((b - s) * (p - 1))) (n - a)

/- ## Self-contained Lucas / residue-alignment helpers -/

/-- Single-digit Lucas criterion: if the unit digit of `k` exceeds that of `n`
in base `q`, then the prime `q` divides `C(n,k)`. -/
theorem prime_dvd_choose_of_mod_lt {q n k : ℕ} (hq : q.Prime)
    (hmod : n % q < k % q) : q ∣ n.choose k := by
  letI : Fact q.Prime := ⟨hq⟩
  have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := q)
  have hz : (n % q).choose (k % q) = 0 := Nat.choose_eq_zero_of_lt hmod
  rw [hz, zero_mul] at lucas
  exact Nat.modEq_zero_iff_dvd.mp lucas

/-- Unit-digit consequence of `q ∤ C(n,j)`: the base-`q` units digit of `j` is
at most that of `n`. -/
theorem not_dvd_choose_unit_le {q n j : ℕ} (hq : q.Prime)
    (hnd : ¬ q ∣ n.choose j) : j % q ≤ n % q := by
  by_contra hle
  have hlt : n % q < j % q := Nat.lt_of_not_ge hle
  exact hnd (prime_dvd_choose_of_mod_lt hq hlt)

/-- `a = n % q` and `c = j % q` satisfy the exact alignment congruence modulo `q`. -/
theorem alignment_mod {n j b s m q : ℕ} (hn : n = b * m) (hj : j = s * m) :
    (q : ℤ) ∣ (b * (j % q) : ℤ) - (s * (n % q) : ℤ) := by
  have hn_sub : n - n % q = q * (n / q) := by
    have h := Nat.mod_add_div n q
    omega
  have hj_sub : j - j % q = q * (j / q) := by
    have h := Nat.mod_add_div j q
    omega
  have hndvd_n_nat : q ∣ n - n % q := ⟨n / q, hn_sub⟩
  have hndvd_j_nat : q ∣ j - j % q := ⟨j / q, hj_sub⟩
  have hndvd_nZ : (q : ℤ) ∣ (n : ℤ) - ((n % q : ℕ) : ℤ) := by
    rcases hndvd_n_nat with ⟨t, ht⟩
    refine ⟨(t : ℤ), ?_⟩
    have hcast : ((n - n % q : ℕ) : ℤ) = (n : ℤ) - ((n % q : ℕ) : ℤ) := by
      exact_mod_cast Nat.cast_sub (Nat.mod_le n q)
    rw [← hcast, ht]
    push_cast
    ring
  have hndvd_jZ : (q : ℤ) ∣ (j : ℤ) - ((j % q : ℕ) : ℤ) := by
    rcases hndvd_j_nat with ⟨t, ht⟩
    refine ⟨(t : ℤ), ?_⟩
    have hcast : ((j - j % q : ℕ) : ℤ) = (j : ℤ) - ((j % q : ℕ) : ℤ) := by
      exact_mod_cast Nat.cast_sub (Nat.mod_le j q)
    rw [← hcast, ht]
    push_cast
    ring
  have hbj : (b : ℤ) * (j : ℤ) = (s : ℤ) * (n : ℤ) := by
    rw [hn, hj]
    push_cast
    ring
  have hd1 : (q : ℤ) ∣ (b : ℤ) * ((j : ℤ) - ((j % q : ℕ) : ℤ)) :=
    dvd_mul_of_dvd_right hndvd_jZ (b : ℤ)
  have hd2 : (q : ℤ) ∣ (s : ℤ) * ((n : ℤ) - ((n % q : ℕ) : ℤ)) :=
    dvd_mul_of_dvd_right hndvd_nZ (s : ℤ)
  have hsum : (q : ℤ) ∣
      -((b : ℤ) * ((j : ℤ) - ((j % q : ℕ) : ℤ))) +
        (s : ℤ) * ((n : ℤ) - ((n % q : ℕ) : ℤ)) :=
    dvd_add (dvd_neg.mpr hd1) hd2
  have hrewrite : -((b : ℤ) * ((j : ℤ) - ((j % q : ℕ) : ℤ))) +
        (s : ℤ) * ((n : ℤ) - ((n % q : ℕ) : ℤ))
      = (b : ℤ) * ((j % q : ℕ) : ℤ) - (s : ℤ) * ((n % q : ℕ) : ℤ) := by
    have hbj' : (s : ℤ) * (n : ℤ) = (b : ℤ) * (j : ℤ) := hbj.symm
    calc
      -((b : ℤ) * ((j : ℤ) - ((j % q : ℕ) : ℤ))) +
          (s : ℤ) * ((n : ℤ) - ((n % q : ℕ) : ℤ))
          = (b : ℤ) * ((j % q : ℕ) : ℤ) - (s : ℤ) * ((n % q : ℕ) : ℤ)
              + ((s : ℤ) * (n : ℤ) - (b : ℤ) * (j : ℤ)) := by ring
      _ = (b : ℤ) * ((j % q : ℕ) : ℤ) - (s : ℤ) * ((n % q : ℕ) : ℤ) := by
            rw [hbj']; ring
  rw [hrewrite] at hsum
  exact hsum

/-- Size bound on the alignment defect: if `q ∤ C(n,j)`, `a = n % q < p`, and
`s ≤ b/2`, then `|b*c - s*a| ≤ (b-s)*(p-1)`. -/
theorem alignment_abs_le {n j b s m p q : ℕ}
    (hn : n = b * m) (hj : j = s * m)
    (hq : q.Prime) (hnd : ¬ q ∣ n.choose j)
    (hap : n % q < p) (hsb : 2 * s ≤ b) :
    |(b * (j % q) : ℤ) - (s * (n % q) : ℤ)|
      ≤ (((b - s) * (p - 1) : ℕ) : ℤ) := by
  have hca : j % q ≤ n % q := not_dvd_choose_unit_le hq hnd
  have ha_le : n % q ≤ p - 1 := Nat.le_sub_one_of_lt hap
  have hbs : s ≤ b - s := by omega
  have hsb_le : s ≤ b := by omega
  have hcaZ : ((j % q : ℕ) : ℤ) ≤ ((n % q : ℕ) : ℤ) := by exact_mod_cast hca
  have haZ : ((n % q : ℕ) : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast ha_le
  have hbsZ : ((b - s : ℕ) : ℤ) = (b : ℤ) - (s : ℤ) :=
    Nat.cast_sub hsb_le
  have hcast_bc : (b * (j % q) : ℤ) = (b : ℤ) * ((j % q : ℕ) : ℤ) := by
    push_cast; ring
  have hcast_sa : (s * (n % q) : ℤ) = (s : ℤ) * ((n % q : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast_bc, hcast_sa]
  rw [abs_le]
  constructor
  · have h1 : (s : ℤ) * ((n % q : ℕ) : ℤ) ≤ (s : ℤ) * ((p - 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left haZ (by exact_mod_cast Nat.zero_le s)
    have h2 : (s : ℤ) * ((p - 1 : ℕ) : ℤ)
        ≤ ((b - s : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) := by
      rw [hbsZ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbs) (by exact_mod_cast Nat.zero_le (p - 1))
    have h3 : (0 : ℤ) ≤ (b : ℤ) * ((j % q : ℕ) : ℤ) :=
      mul_nonneg (by exact_mod_cast Nat.zero_le b) (by exact_mod_cast Nat.zero_le (j % q))
    have h4 : ((b - s : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ)
        = ((b - s) * (p - 1) : ℕ) := by push_cast; ring
    nlinarith
  · have h1 : (b : ℤ) * ((j % q : ℕ) : ℤ) ≤ (b : ℤ) * ((n % q : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hcaZ (by exact_mod_cast Nat.zero_le b)
    have h2 : (b : ℤ) * ((n % q : ℕ) : ℤ) - (s : ℤ) * ((n % q : ℕ) : ℤ)
        = ((b - s : ℕ) : ℤ) * ((n % q : ℕ) : ℤ) := by
      rw [hbsZ]; ring
    have h3 : ((b - s : ℕ) : ℤ) * ((n % q : ℕ) : ℤ)
        ≤ ((b - s : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left haZ (by exact_mod_cast Nat.zero_le (b - s))
    have h4 : ((b - s : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ)
        = ((b - s) * (p - 1) : ℕ) := by push_cast; ring
    nlinarith

/-- If the defect is smaller than `q` in absolute value, it vanishes. -/
theorem alignment_eq_of_gt {n j b s m p q : ℕ}
    (hn : n = b * m) (hj : j = s * m)
    (hq : q.Prime) (hnd : ¬ q ∣ n.choose j)
    (hap : n % q < p) (hsb : 2 * s ≤ b)
    (hYq : (b - s) * (p - 1) < q) :
    (b * (j % q) : ℤ) = (s * (n % q) : ℤ) := by
  have hmod := alignment_mod (n := n) (j := j) (b := b) (s := s) (m := m) (q := q) hn hj
  have hbound := alignment_abs_le (n := n) (j := j) (b := b) (s := s) (m := m)
    (p := p) (q := q) hn hj hq hnd hap hsb
  have hlt : |(b * (j % q) : ℤ) - (s * (n % q) : ℤ)| < (q : ℤ) := by
    exact lt_of_le_of_lt hbound (by exact_mod_cast hYq)
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  rcases hmod with ⟨k, hk⟩
  have hk_abs : (q : ℤ) * |k| < (q : ℤ) := by
    have h1 : |(q : ℤ) * k| < (q : ℤ) := by rwa [hk] at hlt
    rwa [abs_mul, abs_of_pos hqpos] at h1
  have hk0 : k = 0 := by
    have hlt1 : |k| < 1 := by nlinarith
    exact Int.abs_lt_one_iff.mp hlt1
  have hzero : (b * (j % q) : ℤ) - (s * (n % q) : ℤ) = 0 := by
    rw [hk, hk0, mul_zero]
  exact sub_eq_zero.mp hzero

/-- Nat-valued form of `alignment_eq_of_gt`. -/
theorem alignment_eq_nat_of_gt {n j b s m p q : ℕ}
    (hn : n = b * m) (hj : j = s * m)
    (hq : q.Prime) (hnd : ¬ q ∣ n.choose j)
    (hap : n % q < p) (hsb : 2 * s ≤ b)
    (hYq : (b - s) * (p - 1) < q) :
    b * (j % q) = s * (n % q) := by
  have h := alignment_eq_of_gt (n := n) (j := j) (b := b) (s := s) (m := m)
    (p := p) (q := q) hn hj hq hnd hap hsb hYq
  rw [← Int.natCast_mod j q, ← Int.natCast_mod n q] at h
  have h' : ((b * (j % q) : ℕ) : ℤ) = ((s * (n % q) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    exact h
  exact_mod_cast h'

/-- Alignment equality forces `b ∣ a` when `b > 0` and `gcd(b,s)=1`. -/
theorem b_dvd_a {b s a c : ℕ} (hb : 0 < b) (hcop : Nat.Coprime b s)
    (hbc : (b * c : ℤ) = (s * a : ℤ)) : b ∣ a := by
  have hbcNat : b * c = s * a := by exact_mod_cast hbc
  have hdvd : b ∣ s * a := ⟨c, hbcNat.symm⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- If `0 < a < q` and `a ≤ n` and `q ∣ n - a`, then `a = n % q`. -/
theorem mod_eq_of_dvd_sub_of_lt {n q a : ℕ} (haq : a < q) (han : a ≤ n)
    (hd : q ∣ n - a) : n % q = a := by
  have hsub : n = (n - a) + a := (Nat.sub_add_cancel han).symm
  have h1 : (n - a) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hstep : ((n - a) + a) % q = a := by
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt haq, zero_add, Nat.mod_eq_of_lt haq]
  calc
    n % q = ((n - a) + a) % q := by conv_lhs => rw [hsub]
    _ = a := hstep

/-- `2*s ≤ b` and `Coprime b s` force `0 < b`. -/
theorem b_pos_of_coprime_half {b s : ℕ} (hcop : Nat.Coprime b s)
    (hsb : 2 * s ≤ b) : 0 < b := by
  by_contra h
  have hb0 : b = 0 := by omega
  have hs0 : s = 0 := by omega
  have hg : Nat.gcd b s = 1 := hcop
  rw [hb0, hs0, Nat.gcd_zero_left] at hg
  omega

/-- Algebraic core: under a large refusal (`q > Y`, `n % q < p`, `q ∤ C(n,j)`),
alignment forces `b ∣ n % q`. -/
theorem b_dvd_n_mod_q_of_large_refusal {n j b s m p q : ℕ}
    (hn : n = b * m) (hj : j = s * m)
    (hcop : Nat.Coprime b s) (hsb : 2 * s ≤ b)
    (hq : q.Prime) (hap : n % q < p)
    (hYq : (b - s) * (p - 1) < q)
    (hnd : ¬ q ∣ n.choose j) : b ∣ n % q := by
  have hbpos : 0 < b := b_pos_of_coprime_half hcop hsb
  have heqNat : b * (j % q) = s * (n % q) :=
    alignment_eq_nat_of_gt hn hj hq hnd hap hsb hYq
  have heq : (b * (j % q) : ℤ) = (s * (n % q) : ℤ) := by
    exact_mod_cast heqNat
  exact b_dvd_a (a := n % q) (c := j % q) hbpos hcop heq

/-- NARP witness lemma: a prime `q > Y` with `q > p`, `n % q < p`, and
`¬ b ∣ n % q` is automatically a Kummer/Lucas witness `q ∣ C(n,j)`. -/
theorem non_aligned_prime_is_witness {n j b s m p q : ℕ}
    (hn : n = b * m) (hj : j = s * m)
    (hcop : Nat.Coprime b s) (hsb : 2 * s ≤ b)
    (hq : q.Prime)
    (hYq : (b - s) * (p - 1) < q)
    (hqp : p < q) (hap : n % q < p)
    (hna : ¬ b ∣ n % q) : q ∣ n.choose j := by
  by_contra hnd
  exact hna (b_dvd_n_mod_q_of_large_refusal hn hj hcop hsb hq hap hYq hnd)

/- ## Smoothness negation and central odd-offset witness -/

/-- Negation of the `IsPSmooth` predicate in existential prime-factor form. -/
theorem not_isPSmooth_iff {T N : ℕ} :
    ¬ IsPSmooth T N ↔ ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ T < q := by
  classical
  constructor
  · intro h
    by_contra hcon
    apply h
    intro q hq hdiv
    have hle : ¬ T < q := fun hlt => hcon ⟨q, hq, hdiv, hlt⟩
    omega
  · rintro ⟨q, hq, hdiv, hTq⟩ hS
    have hqle : q ≤ T := hS q hq hdiv
    omega

/-- Odd-offset witness lemma in the central `n = 2m, j = m` setting:
if `a` is odd, `0 < a < m`, `a < q`, `q` is an odd prime, and `q ∣ 2m - a`,
then `q ∣ C(2m, m)` (single-digit Lucas carry at `m % q > a = (2m) % q`). -/
theorem prime_dvd_choose_of_odd_offset {m a q : ℕ}
    (hq : q.Prime) (hq2 : 2 < q)
    (haodd : a % 2 = 1)
    (haq : a < q) (ham : a < 2 * m)
    (hdiv : q ∣ 2 * m - a) :
    q ∣ (2 * m).choose m := by
  have hmod : (2 * m) % q = a :=
    mod_eq_of_dvd_sub_of_lt haq (le_of_lt ham) hdiv
  set c := m % q with hcdef
  have hc_lt : c < q := Nat.mod_lt _ hq.pos
  have h2c : (2 * c) % q = a := by
    have hmul : (2 * m) % q = ((2 % q) * (m % q)) % q := Nat.mul_mod 2 m q
    rw [Nat.mod_eq_of_lt hq2] at hmul
    rw [← hcdef] at hmul
    rw [hmul] at hmod
    exact hmod
  have hc_gt : a < c := by
    by_contra hle
    have hcle : c ≤ a := Nat.le_of_not_gt hle
    by_cases hlt : 2 * c < q
    · have h2ceq : 2 * c = a := by
        rwa [Nat.mod_eq_of_lt hlt] at h2c
      have hpar : (2 * c) % 2 = 0 := by omega
      rw [h2ceq] at hpar
      omega
    · have hqle : q ≤ 2 * c := Nat.le_of_not_gt hlt
      have hsub_lt : 2 * c - q < q := by omega
      have hsub_mod : (2 * c) % q = 2 * c - q := by
        rw [Nat.mod_eq_sub_mod hqle, Nat.mod_eq_of_lt hsub_lt]
      rw [hsub_mod] at h2c
      omega
  exact prime_dvd_choose_of_mod_lt hq (by rw [hmod, ← hcdef]; exact hc_gt)

/- ## Obligation-to-witness helpers -/

/-- Under the central smooth-block exclusion obligation, every large central
block (`b = 2, s = 1`, prime `p ≥ 5`, `p < m`) has an `R2.H3` witness. -/
theorem central_obligation_implies_witness
    (hcent : CentralSmoothBlockExclusion) :
    ∃ N : ℕ, ∀ p m : ℕ, p.Prime → 5 ≤ p → p < m → N < 2 * m →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (2 * m) % q < p ∧ q ∣ (2 * m).choose m := by
  classical
  obtain ⟨N, hN⟩ := hcent
  refine ⟨N, ?_⟩
  intro p m hp h5 hpm hNlt
  obtain ⟨a, ha1, hap, haodd, hnots⟩ := hN p m hp h5 hpm hNlt
  obtain ⟨q, hq, hqdiv, hTq⟩ := not_isPSmooth_iff.mp hnots
  have hpq : p < q := hTq
  have ham : a < 2 * m := by omega
  have haq : a < q := lt_trans hap hpq
  have hmod : (2 * m) % q = a :=
    mod_eq_of_dvd_sub_of_lt haq (le_of_lt ham) hqdiv
  refine ⟨q, hq, hpq, ?_, ?_⟩
  · rw [hmod]; exact hap
  · exact prime_dvd_choose_of_odd_offset hq (by omega) haodd haq ham hqdiv

/-- Under the noncentral smooth-block exclusion obligation, every large
noncentral `H3`-shaped tuple satisfying its hypotheses has an `R2.H3` witness
(i.e. `¬ NoWitness`). -/
theorem general_obligation_implies_witness
    (hgen : GeneralSmoothBlockExclusion) :
    ∃ N : ℕ, ∀ n j b s m p : ℕ, N < n → p.Prime → 3 ≤ p →
      p < s * m → 2 * s ≤ b → 0 < m → p < n → n = b * m → j = s * m →
      Nat.Coprime b s → ¬ (b = 2 ∧ s = 1) →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q < p ∧ q ∣ n.choose j := by
  classical
  obtain ⟨N, hN⟩ := hgen
  refine ⟨N, ?_⟩
  intro n j b s m p hNn hp hp3 hpj hsb hm hpn hn hj hcop hnc
  subst j
  by_cases hno : NoWitness n (s * m) p
  · obtain ⟨a, ha1, hap, hna, hnots⟩ :=
      hN n b s m p hNn hp hp3 hpj hsb hm hpn hn hcop hnc hno
    obtain ⟨q, hq, hqdiv, hTq⟩ := not_isPSmooth_iff.mp hnots
    have hqp : p < q :=
      lt_of_le_of_lt (le_max_left p ((b - s) * (p - 1))) hTq
    have hYq : (b - s) * (p - 1) < q :=
      lt_of_le_of_lt (le_max_right p ((b - s) * (p - 1))) hTq
    have haq : a < q := lt_trans hap hqp
    have han : a ≤ n := le_of_lt (lt_trans hap hpn)
    have hmod : n % q = a := mod_eq_of_dvd_sub_of_lt haq han hqdiv
    have hap' : n % q < p := by rw [hmod]; exact hap
    have hna' : ¬ b ∣ n % q := by rw [hmod]; exact hna
    have hdvd : q ∣ n.choose (s * m) :=
      non_aligned_prime_is_witness (n := n) (j := s * m) (b := b) (s := s)
        (m := m) (p := p) (q := q) hn rfl hcop hsb hq hYq hqp hap' hna'
    exact ⟨q, hq, hqp, hap', hdvd⟩
  · by_contra hcon
    apply hno
    intro q hq hqp hap hdvd
    exact hcon ⟨q, hq, hqp, hap, hdvd⟩

/- ## Main assembly theorem -/

/-- **Assembly theorem.** The two uniform smooth-block exclusion obligations
imply exactly the `R2.H3` statement (with threshold the maximum of the two
obligation thresholds). -/
theorem h3_from_obligations
    (hcent : CentralSmoothBlockExclusion)
    (hgen : GeneralSmoothBlockExclusion) :
    ∃ N : ℕ, ∀ n p j b s m : ℕ, N < n → p.Prime → 3 ≤ p →
      p < j → j ≤ n / 2 → (p ≠ 3 ∨ 2 * j ≠ n) →
      n = b * m → j = s * m → Nat.Coprime b s →
      (∀ q : ℕ, q.Prime → q ∣ b → q ≤ p) →
      (∀ q e : ℕ, q.Prime → p < q → q ^ e ∣ n - 1 → q ^ e ∣ s * (b - s)) →
      p ∣ Nat.choose n j → n % p < p - 1 →
      (j = p + 1 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧
        n % r < p ∧ ¬ r ∣ Nat.choose n j) →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q < p ∧ q ∣ Nat.choose n j := by
  classical
  obtain ⟨Nc, hc⟩ := central_obligation_implies_witness hcent
  obtain ⟨Ng, hg⟩ := general_obligation_implies_witness hgen
  refine ⟨max Nc Ng, ?_⟩
  intro n p j b s m hNn hp hp3 hpj hjn hclause hn hj hcop hbsmooth hpre
    hpdiv hmodp hstep
  have hNc_lt : Nc < n := lt_of_le_of_lt (le_max_left Nc Ng) hNn
  have hNg_lt : Ng < n := lt_of_le_of_lt (le_max_right Nc Ng) hNn
  by_cases hcentral : b = 2 ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := hcentral
    have hjm : j = m := by simpa using hj
    have hnm : n = 2 * m := by simpa using hn
    have hpm : p < m := by omega
    have hp3ne : p ≠ 3 := by
      intro hp3eq
      have h2j : 2 * j = n := by
        rw [hjm, hnm]
      rcases hclause with h | h
      · exact h hp3eq
      · exact h h2j
    have hp5 : 5 ≤ p := by
      have hodd : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      omega
    have hNc_lt2 : Nc < 2 * m := by simpa [hnm] using hNc_lt
    obtain ⟨q, hq, hpq, hmodlt, hdvd⟩ := hc p m hp hp5 hpm hNc_lt2
    exact ⟨q, hq, hpq, by rw [hnm]; exact hmodlt, by rw [hnm, hjm]; exact hdvd⟩
  · have hjpos : 0 < j := lt_trans (by omega : 0 < p) hpj
    have hm : 0 < m := by
      by_contra hnot
      have hm0 : m = 0 := by omega
      have hj0 : j = 0 := by rw [hj, hm0, mul_zero]
      omega
    have h2j' : j * 2 ≤ n :=
      (Nat.le_div_iff_mul_le (by norm_num : (0 : ℕ) < 2)).mp hjn
    have h2j : 2 * j ≤ n := by simpa [mul_comm] using h2j'
    have h2sm : 2 * (s * m) ≤ b * m := by
      rw [← hn, ← hj]
      exact h2j
    have hsb : 2 * s ≤ b := by
      have hmul : (2 * s) * m ≤ b * m := by simpa [mul_assoc] using h2sm
      exact Nat.le_of_mul_le_mul_right hmul hm
    have hpn : p < n :=
      lt_of_lt_of_le hpj (le_trans hjn (Nat.div_le_self n 2))
    obtain ⟨q, hq, hpq, hmodlt, hdvd⟩ :=
      hg n j b s m p hNg_lt hp hp3 (by omega) hsb hm hpn hn hj hcop hcentral
    exact ⟨q, hq, hpq, hmodlt, hdvd⟩



/- ## Bundled hypotheses for canonical step R2.H3 -/

def H1 : Prop := CentralSmoothBlockExclusion

def H2 : Prop := GeneralSmoothBlockExclusion

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_szekeres_strengthening_R2.H3 := by
  intro h1 h2
  exact h3_from_obligations h1 h2

end OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1
