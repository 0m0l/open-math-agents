import FormalConjectures.ErdosProblems.«263»
import Mathlib

/-!
# Reduction Erdos263.erdos_263.parts.i.R5 — the bounded-normalized-prefix-LCM branch

Erdős Problem 263 part (i): `a n = 2 ^ 2 ^ n` is an irrationality sequence, i.e. for every
positive integer sequence `b` with `a n / b n → 1` the reciprocal sum `∑ 1 / b n` is irrational.

This reduction splits the target on the dichotomy "is the normalized prefix LCM bounded?" and
**proves one branch outright in this file**:

* `H2` (PROVED here, theorem `H2_proof`): if `∃ C, ∀ n, lcm (b 0 … b (n-1)) ≤ C · a n`, then
  `Irrational (∑' n, 1 / b n)`.  The proof chains four kernel-checked lemmas:
  - NL1 `square_ratio_fermat`:  `a n / b n → 1` implies `(b n)^2 / b (n+1) → 1`, because
    `a (n+1) = (a n)^2`;
  - NL2 `rescale_lcm_bound`: the `a n`-normalized LCM bound becomes a `b n`-normalized bound;
  - the rigidity theorem `bounded_lcm_sylvester_rigidity` (copied verbatim from the team's prior
    compiled asset): bounded normalized prefix LCM + rationality of the reciprocal sum force the
    eventual Sylvester recurrence `b (n+1) + b n = b n * b n + 1`.  The rational-tail rigidity
    mechanism (an integer-valued scaled tail forced to be eventually constant, then telescoped)
    is the classical Erdős–Straus circle of ideas for reciprocal-sum irrationality; compare
    Erdős–Graham, *Old and new problems and results in combinatorial number theory* (1980), the
    Sylvester-type sequence criterion of Badea, Acta Arith. 63 (1993), Theorem A, and Duverney's
    Ahmes-series irrationality criteria;
  - NL3 `fermat_sylvester_exclusion`: eventual Sylvester recurrence is incompatible with
    `a n / b n → 1` (integer gap `c n = a n - b n` satisfies
    `c (n+1) = c n * (a n + b n) + (b n - 1)`, so a nonzero gap grows at least like
    `a (n+k) / a n` and pushes `a m / b m` away from 1).
  Together: rationality + bounded LCM is contradictory, i.e. the branch is irrational.

* `H1` (OPEN, the residual): the unbounded normalized prefix LCM branch. `main : H1 → H2 →
  target` is the lossless case split, so proving `H1` finishes Erdős 263 (i).

Composition with the other reductions on this id:
`R1` (merged, @Oceanswave) = super-exponential tail bound + finite-prefix rational-exclusion core;
`R2` (ours) = bounded product branch; `R3` (ours) = `liminf lcm/a = 0` branch;
`R4` (@sw-pml.7.11) = union of the bounded-product and `liminf`-zero branches.
This contains R2’s bounded-product branch. R4 additionally proves zero-liminf-LCM cases not shown to
be covered here; no containment or strict narrowing of R4 is claimed.

Credits: NL1 sw-dlj.9.8.1, NL2 sw-dlj.9.8.2, NL3 sw-dlj.9.8.3, NL4 assembly sw-dlj.9.8.4,
rigidity asset from the team's prior compiled work, integration + reduction split
lead sw-dlj.9.8. Every declaration below is kernel-checked with axioms within
[propext, Classical.choice, Quot.sound]; there is no `sorry` in this file.
-/

/- ===== NL1 (credit below) ===== -/
/-
NL1 lemmas for Erdős Problem 263, part (i).

`IsIrrationalitySequence (fun n => 2 ^ 2 ^ n)` — the free core needs the
elementary Fermat-type square step: if `b n / 2 ^ 2 ^ n → 1` then
`(b n)^2 / b (n+1) → 1`, because `2 ^ 2 ^ (n+1) = (2 ^ 2 ^ n)^2`.
-/

open Filter
open scoped Topology

namespace NL1

/-- `a n = 2 ^ 2 ^ n` satisfies `a (n+1) = (a n) ^ 2`. -/
theorem pow_two_step (n : ℕ) : (2:ℕ) ^ 2 ^ (n+1) = ((2:ℕ) ^ 2 ^ n) ^ 2 := by
  have h : (2:ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [pow_succ]
    ring
  rw [h, pow_add, pow_two]

/-- `a n = 2 ^ 2 ^ n` is strictly increasing. -/
theorem a_strictMono : StrictMono (fun n : ℕ => (2:ℕ) ^ 2 ^ n) := by
  intro n m hnm
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hnm)

/-- `a n = 2 ^ 2 ^ n` is positive. -/
theorem a_pos (n : ℕ) : 0 < (2:ℕ) ^ 2 ^ n := pow_pos (by norm_num) _

/-- Fermat's square-ratio step: a positive integer sequence `b` which is
asymptotic to `a n = 2 ^ 2 ^ n` satisfies `(b n)^2 / b (n+1) → 1`. -/
theorem square_ratio_fermat (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((b n : ℝ) ^ 2) / (b (n+1) : ℝ)) atTop (𝓝 1) := by
  -- nonzero denominators
  have hbne : ∀ n, (b n : ℝ) ≠ 0 := fun n =>
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb n))
  -- the square relation, cast to `ℝ`
  have hcast : ∀ n : ℕ,
      (((2:ℕ) ^ 2 ^ (n+1) : ℕ) : ℝ) = ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) ^ 2) := by
    intro n
    rw [pow_two_step n]
    push_cast
    ring
  -- pointwise rearrangement
  have hkey : ∀ n : ℕ,
      ((b n : ℝ) ^ 2) / (b (n+1) : ℝ)
        = ((b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) ^ 2
          * ((((2:ℕ) ^ 2 ^ (n+1) : ℕ) : ℝ) / (b (n+1) : ℝ)) := by
    intro n
    rw [hcast n]
    have h1 : ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) ≠ 0 := by positivity
    have h2 : (b (n+1) : ℝ) ≠ 0 := hbne (n+1)
    field_simp
    try ring
  -- the reciprocal ratio tends to `1`
  have ht1 : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv := h.inv₀ (one_ne_zero)
    have hfun : (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
        = fun n : ℕ => ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))⁻¹ := by
      funext n
      rw [inv_div]
    rw [hfun]
    simpa using hinv
  -- the shifted ratio tends to `1`
  have ht2 : Tendsto (fun n : ℕ => ((((2:ℕ) ^ 2 ^ (n+1) : ℕ) : ℝ)) / (b (n+1) : ℝ))
      atTop (𝓝 1) := by
    have hcomp := h.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using hcomp
  -- all three factors tend to `1`
  have hsq : Tendsto (fun n : ℕ => ((b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) ^ 2) atTop (𝓝 1) := by
    have hp := ht1.pow 2
    simpa using hp
  have hprod : Tendsto
      (fun n : ℕ => ((b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) ^ 2
        * ((((2:ℕ) ^ 2 ^ (n+1) : ℕ) : ℝ) / (b (n+1) : ℝ))) atTop (𝓝 1) := by
    have hm := hsq.mul ht2
    simpa using hm
  refine hprod.congr' ?_
  filter_upwards with n
  exact (hkey n).symm


end NL1


/- ===== NL2 (credit below) ===== -/

/-!
# NL2 for Erdős Problem 263, part (i): rescaling an `lcm` bound by the denominator sequence

`rescale_lcm_bound`: if `a n / b n → 1` (in `ℝ`) and the `lcm` of the values of `b` up to `n` is
bounded by a constant times `a n`, then the same `lcm` is bounded by a constant times `b n`.

Proof: from `a n / b n → 1` we get `a n ≤ 2 * b n` eventually (degree `N`); on the tail the bound
`L n ≤ C * a n ≤ 2C * b n` holds, and on the finite initial segment monotonicity of `n ↦ lcm (b 0 … b (n-1))`
gives `L n ≤ L N ≤ L N * b n` because `b n ≥ 1`.
-/

namespace NL2

open Filter
open scoped Topology

/-- The Erdős–263 sequence `n ↦ 2 ^ 2 ^ n`. -/
private def a (n : ℕ) : ℕ := 2 ^ 2 ^ n

/-- The `lcm` of `b 0, …, b (n - 1)`. -/
private def L (b : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range n).lcm b

/-- `L b` is positive when `b` is positive. -/
lemma L_pos {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) (n : ℕ) : 0 < L b n := by
  refine Nat.pos_of_ne_zero ?_
  simp only [L]
  rw [Finset.lcm_ne_zero_iff]
  exact fun x _ => (hb x).ne'

/-- `L b` is monotone, since `Finset.range` is monotone and `lcm` is monotone for `⊆`. -/
lemma L_monotone {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) : Monotone (L b) := by
  intro m n hmn
  have hdvd : L b m ∣ L b n := Finset.lcm_mono (f := b) (Finset.range_mono hmn)
  exact Nat.le_of_dvd (L_pos hb n) hdvd

/-- Rescaling the `lcm` bound from `a n` to `b n`. -/
theorem rescale_lcm_bound : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
    Tendsto (fun n => ((a n : ℝ) / (b n : ℝ))) atTop (𝓝 1) →
    (∃ C : ℝ, ∀ n, (L b n : ℝ) ≤ C * (a n : ℝ)) →
    ∃ D : ℝ, ∀ n, (L b n : ℝ) ≤ D * (b n : ℝ) := by
  intro b hb ht hC
  obtain ⟨C, hC⟩ := hC
  -- `C` is positive: the bound at `n = 1` reads `b 0 ≤ C * 4`.
  have hCpos : 0 < C := by
    have h := hC 1
    have hL1 : (0 : ℝ) < (L b 1 : ℝ) := by
      have := L_pos hb 1
      exact_mod_cast this
    have ha1 : (0 : ℝ) < (a 1 : ℝ) := by norm_num [a]
    nlinarith
  -- On a tail, `a n / b n < 2`, hence `a n ≤ 2 * b n`.
  have hev : ∀ᶠ n in atTop, (a n : ℝ) / (b n : ℝ) < 2 :=
    (tendsto_order.1 ht).2 2 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have htail : ∀ n, N ≤ n → a n ≤ 2 * b n := by
    intro n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := by
      have := hb n
      exact_mod_cast this
    have h2 : (a n : ℝ) < 2 * (b n : ℝ) := (div_lt_iff₀ hbpos).1 (hN n hn)
    have h3 : (a n : ℝ) ≤ ((2 * b n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  refine ⟨max (2 * C) (L b N : ℝ), ?_⟩
  intro n
  have hD2 : (2 * C) ≤ max (2 * C) (L b N : ℝ) := le_max_left _ _
  have hDN : (L b N : ℝ) ≤ max (2 * C) (L b N : ℝ) := le_max_right _ _
  have hb1 : (1 : ℝ) ≤ (b n : ℝ) := by
    have := hb n
    exact_mod_cast this
  have hbnonneg : (0 : ℝ) ≤ (b n : ℝ) := by linarith
  rcases le_or_gt N n with hn | hn
  · -- tail: `L n ≤ C * a n ≤ 2C * b n ≤ D * b n`
    have h2 : (a n : ℝ) ≤ 2 * (b n : ℝ) := by
      have := htail n hn
      have : (a n : ℝ) ≤ ((2 * b n : ℕ) : ℝ) := by exact_mod_cast this
      simpa using this
    have hstep : C * (a n : ℝ) ≤ C * (2 * (b n : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hCpos)
    calc (L b n : ℝ) ≤ C * (a n : ℝ) := hC n
      _ ≤ C * (2 * (b n : ℝ)) := hstep
      _ = (2 * C) * (b n : ℝ) := by ring
      _ ≤ max (2 * C) (L b N : ℝ) * (b n : ℝ) :=
        mul_le_mul_of_nonneg_right hD2 hbnonneg
  · -- initial segment: `L n ≤ L N ≤ L N * b n`
    have hLn : (L b n : ℝ) ≤ (L b N : ℝ) := by
      have := L_monotone hb (le_of_lt hn)
      exact_mod_cast this
    have hLNnonneg : (0 : ℝ) ≤ (L b N : ℝ) := by
      have := L_pos hb N
      exact_mod_cast this.le
    have hstep : (L b N : ℝ) ≤ (L b N : ℝ) * (b n : ℝ) := by nlinarith
    calc (L b n : ℝ) ≤ (L b N : ℝ) := hLn
      _ ≤ (L b N : ℝ) * (b n : ℝ) := hstep
      _ ≤ max (2 * C) (L b N : ℝ) * (b n : ℝ) :=
        mul_le_mul_of_nonneg_right hDN hbnonneg

end NL2




/- ===== NL3 (credit below) ===== -/

/-!
# Erdős 263 (i) — NL3: the Fermat–Sylvester exclusion

`a n = 2 ^ 2 ^ n`.  If a positive integer sequence `b` has `a n / b n → 1` and satisfies the
Sylvester-type recursion `b (n+1) + b n = b n * b n + 1` eventually, then contradiction.

The engine is the exact integer gap identity
  `c (n+1) = c n * (a n + b n) + (b n - 1)`,  `c n = a n - b n`,
which forces a nonvanishing gap to grow at least like `a (n+k) / a n`, while `b ≈ a` forces it
to stay tiny.
-/

open Filter
open scoped Topology

namespace NL3

/-- `a n = 2 ^ 2 ^ n`. -/
private def a (n : ℕ) : ℕ := 2 ^ 2 ^ n

theorem a_pos (n : ℕ) : 0 < a n := pow_pos (by norm_num) _

theorem a_ge_two (n : ℕ) : 2 ≤ a n := by
  have h : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h

theorem a_succ (n : ℕ) : a (n + 1) = a n * a n := by
  have h : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
  simp only [a, h, pow_mul, pow_two]

theorem a_succ_cast (n : ℕ) : (a (n + 1) : ℤ) = (a n : ℤ) * (a n : ℤ) := by
  rw [a_succ]; push_cast; ring

/-- **The gap identity.** If `b (n+1) = b n ^ 2 - b n + 1` then the integer gap
`c n = a n - b n` satisfies `c (n+1) = c n * (a n + b n) + (b n - 1)`. -/
theorem gap_rec (b : ℕ → ℕ) (n : ℕ)
    (h : b (n + 1) + b n = b n * b n + 1) :
    (a (n + 1) : ℤ) - (b (n + 1) : ℤ) =
      ((a n : ℤ) - (b n : ℤ)) * ((a n : ℤ) + (b n : ℤ)) + ((b n : ℤ) - 1) := by
  have hb : (b (n + 1) : ℤ) = (b n : ℤ) * (b n : ℤ) - (b n : ℤ) + 1 := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at this
    linarith
  have ha : (a (n + 1) : ℤ) = (a n : ℤ) * (a n : ℤ) := a_succ_cast n
  rw [ha, hb]; ring

/-- **Growth of the integer gap.**  If `b` follows the Sylvester/Fermat recursion from `n` on and
the gap `a n - b n` is nonzero at `n`, then the gap never vanishes again and grows at least
multiplicatively: `|c (n+k)| >= a (n+k) / a n`.  Stated multiplicatively to stay in `ℤ`. -/
theorem abs_gap_growth (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (n : ℕ)
    (hs : ∀ j, n ≤ j → b (j + 1) + b j = b j * b j + 1)
    (h1 : 1 ≤ |(a n : ℤ) - (b n : ℤ)|) :
    ∀ k, 1 ≤ |(a (n + k) : ℤ) - (b (n + k) : ℤ)| ∧
      (a (n + k) : ℤ) * (a n : ℤ) ≤
        |(a (n + k) : ℤ) - (b (n + k) : ℤ)| * (a n : ℤ) ^ 2 := by
  intro k
  induction k with
  | zero =>
      simp only [Nat.add_zero]
      refine ⟨h1, ?_⟩
      have hR : (0 : ℤ) ≤ (a n : ℤ) := by have := a_pos n; omega
      nlinarith [h1, hR]
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [show n + (k + 1) = n + k + 1 from rfl]
      have hrec := gap_rec b (n + k) (hs (n + k) (by omega))
      have hA : (a (n + k + 1) : ℤ) = (a (n + k) : ℤ) * (a (n + k) : ℤ) :=
        a_succ_cast (n + k)
      have hB1 : (1 : ℤ) ≤ (b (n + k) : ℤ) := by have := hb (n + k); omega
      have hA0 : (0 : ℤ) ≤ (a (n + k) : ℤ) := by have := a_pos (n + k); omega
      have hA2 : (2 : ℤ) ≤ (a (n + k) : ℤ) := by have := a_ge_two (n + k); omega
      have hkey : |(a (n + k) : ℤ) - (b (n + k) : ℤ)| * (a (n + k) : ℤ)
          ≤ |(a (n + k + 1) : ℤ) - (b (n + k + 1) : ℤ)| := by
        rw [hA] at hrec ⊢
        rcases le_or_gt 0 ((a (n + k) : ℤ) - (b (n + k) : ℤ)) with hnn | hneg
        · rw [abs_of_nonneg hnn]
          refine le_abs.mpr (Or.inl ?_)
          nlinarith [hrec, hnn, hB1]
        · rw [abs_of_neg hneg]
          refine le_abs.mpr (Or.inr ?_)
          nlinarith [hrec, hneg, hB1]
      have hR2 : (0 : ℤ) ≤ (a n : ℤ) ^ 2 := by positivity
      refine ⟨by nlinarith [hkey, ih1, hA2], ?_⟩
      calc (a (n + k + 1) : ℤ) * (a n : ℤ)
          = (a (n + k) : ℤ) * (a (n + k) : ℤ) * (a n : ℤ) := by rw [hA]
        _ ≤ (|(a (n + k) : ℤ) - (b (n + k) : ℤ)| * (a (n + k) : ℤ)) * (a n : ℤ) ^ 2 := by
            nlinarith [ih2, hA0]
        _ ≤ |(a (n + k + 1) : ℤ) - (b (n + k + 1) : ℤ)| * (a n : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_right hkey hR2

/-- **The ratio is bounded away from `1`.**  A gap growing like `a (n+k) / a n` at the index `m`
keeps `a m / b m` away from `1` by a fixed amount, however large `m` is. -/
theorem gap_forces_ratio_away (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (n m : ℕ)
    (hR : (2 : ℝ) ≤ (a n : ℝ))
    (hcl : |(a m : ℝ) / (b m : ℝ) - 1| < 1 / (4 * ((a n : ℝ) + 1)))
    (hgm : (a m : ℤ) * (a n : ℤ) ≤ |(a m : ℤ) - (b m : ℤ)| * (a n : ℤ) ^ 2) : False := by
  have hB : (0 : ℝ) < (b m : ℝ) := by exact_mod_cast hb m
  have hcast : (a m : ℝ) * (a n : ℝ) ≤ |(a m : ℝ) - (b m : ℝ)| * (a n : ℝ) ^ 2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hgm
    push_cast at h
    simpa using h
  have hR1 : (0 : ℝ) < (a n : ℝ) - 1 := by linarith
  have hRpos : (0 : ℝ) < (a n : ℝ) := by linarith
  rcases le_or_gt (b m : ℝ) (a m : ℝ) with hle | hlt
  · -- `b m <= a m`: then `a m / b m >= a n / (a n - 1) = 1 + 1/(a n - 1)`, far above `1`
    have hnn : (0 : ℝ) ≤ (a m : ℝ) - (b m : ℝ) := by linarith
    rw [abs_of_nonneg hnn] at hcast
    have hAr : (a m : ℝ) ≤ ((a m : ℝ) - (b m : ℝ)) * (a n : ℝ) := by
      nlinarith [hcast, hRpos]
    have hkey : (a n : ℝ) * (b m : ℝ) ≤ (a m : ℝ) * ((a n : ℝ) - 1) := by nlinarith [hAr]
    have hbound : (a n : ℝ) / ((a n : ℝ) - 1) ≤ (a m : ℝ) / (b m : ℝ) := by
      rw [div_le_div_iff₀ hR1 hB]
      linarith [hkey]
    have hid : (a n : ℝ) / ((a n : ℝ) - 1) - 1 = 1 / ((a n : ℝ) - 1) := by
      field_simp
      ring
    have hcmp : 1 / (4 * ((a n : ℝ) + 1)) < 1 / ((a n : ℝ) - 1) := by
      rw [div_lt_div_iff₀ (by positivity) hR1]
      nlinarith [hR]
    rw [abs_lt] at hcl
    linarith [hcl.2, hbound, hid, hcmp]
  · -- `a m < b m`: then `a m / b m <= a n / (a n + 1) = 1 - 1/(a n + 1)`, far below `1`
    have hnp : (a m : ℝ) - (b m : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnp] at hcast
    have hR1' : (0 : ℝ) < (a n : ℝ) + 1 := by linarith
    have hAr : (a m : ℝ) ≤ ((b m : ℝ) - (a m : ℝ)) * (a n : ℝ) := by
      nlinarith [hcast, hRpos]
    have hkey : (a m : ℝ) * ((a n : ℝ) + 1) ≤ (b m : ℝ) * (a n : ℝ) := by nlinarith [hAr]
    have hbound : (a m : ℝ) / (b m : ℝ) ≤ (a n : ℝ) / ((a n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hB hR1']
      linarith [hkey]
    have hid : (a n : ℝ) / ((a n : ℝ) + 1) = 1 - 1 / ((a n : ℝ) + 1) := by
      field_simp
      ring
    have hcmp : 1 / (4 * ((a n : ℝ) + 1)) < 1 / ((a n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) hR1']
      nlinarith
    rw [abs_lt] at hcl
    linarith [hcl.1, hbound, hid, hcmp]

/-- **NL3: the Fermat–Sylvester exclusion.** -/
theorem fermat_sylvester_exclusion (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hratio : Tendsto (fun n : ℕ => ((a n : ℝ) / (b n : ℝ))) atTop (𝓝 1))
    (hsyl : ∀ᶠ n in atTop, b (n + 1) + b n = b n * b n + 1) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsyl
  -- some index `n >= N` where the gap is nonzero
  have hex : ∃ n, N ≤ n ∧ 1 ≤ |(a n : ℤ) - (b n : ℤ)| := by
    by_cases h0 : (a N : ℤ) - (b N : ℤ) = 0
    · have hrec := gap_rec b N (hN N le_rfl)
      rw [h0, zero_mul, zero_add] at hrec
      have hb1 : (2 : ℤ) ≤ (b N : ℤ) := by
        have h2 : (2 : ℤ) ≤ (a N : ℤ) := by have := a_ge_two N; omega
        omega
      have hc1 : (1 : ℤ) ≤ (a (N + 1) : ℤ) - (b (N + 1) : ℤ) := by rw [hrec]; linarith
      exact ⟨N + 1, by omega, le_trans hc1 (le_abs_self _)⟩
    · have hpos : 0 < |(a N : ℤ) - (b N : ℤ)| := abs_pos.mpr h0
      exact ⟨N, le_rfl, hpos⟩
  obtain ⟨n, hnN, hn1⟩ := hex
  have hgrowth := abs_gap_growth b hb n (fun j hj => hN j (le_trans hnN hj)) hn1
  have hR2 : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast a_ge_two n
  -- the ratio is eventually within `1/(4 (a n + 1))` of `1`
  have hev : ∀ᶠ m in atTop, |(a m : ℝ) / (b m : ℝ) - 1| < 1 / (4 * ((a n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < 1 / (4 * ((a n : ℝ) + 1)) := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hratio _ hpos
    refine eventually_atTop.2 ⟨M, fun m hm => ?_⟩
    have := hM m hm
    rwa [Real.dist_eq] at this
  obtain ⟨m, hcl, hmn⟩ := (hev.and (eventually_ge_atTop n)).exists
  obtain ⟨-, hgm⟩ := hgrowth (m - n)
  rw [Nat.add_sub_cancel' hmn] at hgm
  exact gap_forces_ratio_away b hb n m hR2 hcl hgm

end NL3



/- ===== NL4 (credit below) ===== -/

open Filter Finset
open scoped Topology

namespace BoundedLcmSylvester

private noncomputable def tail (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)

lemma tail_summable {b : ℕ → ℕ}
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    Summable fun k : ℕ => (1 : ℝ) / (b (n + k) : ℝ) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (b n : ℝ)) n).2 hs
  simpa [Nat.add_comm] using h

lemma tail_split {b : ℕ → ℕ}
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    tail b n = (1 : ℝ) / (b n : ℝ) + tail b (n + 1) := by
  have h := (tail_summable hs n).tsum_eq_zero_add
  simpa only [tail, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

lemma tail_eq_sub {b : ℕ → ℕ}
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    tail b n = (∑' k : ℕ, (1 : ℝ) / (b k : ℝ)) -
      ∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ) := by
  have h := hs.sum_add_tsum_nat_add n
  rw [tail]
  have h' : (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)) =
      ∑' k : ℕ, (1 : ℝ) / (b (k + n) : ℝ) := by
    apply tsum_congr
    intro k
    rw [Nat.add_comm]
  rw [h']
  linarith

lemma tail_pos {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    0 < tail b n := by
  rw [tail]
  exact (tail_summable hs n).tsum_pos (fun k => by have := hb (n + k); positivity) 0
    (by simpa using (show (0 : ℝ) < 1 / (b n : ℝ) by have := hb n; positivity))

lemma tendsto_natCast_atTop {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) :
    Tendsto (fun n : ℕ => (b n : ℝ)) atTop atTop := by
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero
  rw [tendsto_atTop]
  intro K
  by_cases hK : K ≤ 0
  · exact Filter.Eventually.of_forall (fun n => le_trans hK (by positivity))
  · have hKpos : 0 < K := lt_of_not_ge hK
    have hev : ∀ᶠ n in atTop, (1 : ℝ) / (b n : ℝ) < 1 / K :=
      hzero.eventually (eventually_lt_nhds (by simpa using inv_pos.mpr hKpos))
    filter_upwards [hev] with n hn
    have hbpos : (0 : ℝ) < b n := by exact_mod_cast hb n
    have hinv : K < (b n : ℝ) := by
      have h := (div_lt_div_iff₀ hbpos hKpos).mp hn
      linarith
    exact hinv.le

lemma eventually_two_mul_le {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    (hr : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, 2 * b n ≤ b (n + 1) := by
  have hbtop := tendsto_natCast_atTop hb hs
  have hblarge : ∀ᶠ n in atTop, (4 : ℝ) ≤ b n := hbtop.eventually_ge_atTop 4
  have hratio : ∀ᶠ n in atTop, (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) < 2 :=
    hr.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hblarge, hratio] with n hbn hrn
  have hbpos : (0 : ℝ) < b n := by linarith
  have hbnext : (0 : ℝ) < b (n + 1) := by exact_mod_cast hb (n + 1)
  have hrn' : (b n : ℝ) ^ 2 < 2 * (b (n + 1) : ℝ) :=
    (div_lt_iff₀ hbnext).mp hrn
  have hsq : (2 : ℝ) * (2 * b n) ≤ (b n : ℝ) ^ 2 := by nlinarith
  have hreal : (2 : ℝ) * (b n : ℝ) < (b (n + 1) : ℝ) := by linarith
  have hnat : ((2 * b n : ℕ) : ℝ) < (b (n + 1) : ℝ) := by exact_mod_cast hreal
  exact (Nat.cast_lt.mp hnat).le

lemma tail_bound_of_eventually_double {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    (hd : ∀ᶠ n in atTop, 2 * b n ≤ b (n + 1)) :
    ∀ᶠ n in atTop, tail b n ≤ 2 / (b n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  have hstep : ∀ n, N ≤ n → (1 : ℝ) / (b (n + 1) : ℝ) ≤
      (1 / 2 : ℝ) * ((1 : ℝ) / (b n : ℝ)) := by
    intro n hn
    have hnat : (2 : ℝ) * (b n : ℝ) ≤ (b (n + 1) : ℝ) := by exact_mod_cast hN n hn
    have hpos : (0 : ℝ) < 2 * (b n : ℝ) := by have := hb n; positivity
    calc
      (1 : ℝ) / (b (n + 1) : ℝ) ≤ 1 / (2 * (b n : ℝ)) :=
        one_div_le_one_div_of_le hpos hnat
      _ = (1 / 2 : ℝ) * ((1 : ℝ) / (b n : ℝ)) := by ring
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpow : ∀ k : ℕ, (1 : ℝ) / (b (n + k) : ℝ) ≤
      ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : N ≤ n + k := le_trans hn (Nat.le_add_right n k)
      have h := hstep (n + k) hle
      have heq : n + (k + 1) = (n + k) + 1 := by omega
      rw [heq]
      calc
        (1 : ℝ) / (b (n + k + 1) : ℝ) ≤
            (1 / 2 : ℝ) * ((1 : ℝ) / (b (n + k) : ℝ)) := h
        _ ≤ (1 / 2 : ℝ) * (((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have htail : Summable fun k : ℕ => (1 : ℝ) / (b (n + k) : ℝ) := tail_summable hs n
  have hgeo : Summable fun k : ℕ => ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hle := Summable.tsum_le_tsum hpow htail hgeo
  rw [show (∑' k : ℕ, ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k) =
      2 * ((1 : ℝ) / (b n : ℝ)) by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    ring] at hle
  rw [tail]
  calc
    (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)) ≤ 2 * ((1 : ℝ) / (b n : ℝ)) := hle
    _ = 2 / (b n : ℝ) := by ring

lemma inv_ratio_tendsto_zero {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    (hr : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (b n : ℝ) / (b (n + 1) : ℝ)) atTop (𝓝 0) := by
  have hbtop := tendsto_natCast_atTop hb hs
  have hinv : Tendsto (fun n : ℕ => ((b n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbtop
  have hmul := hr.mul hinv
  have heq : (fun n : ℕ => ((b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) * ((b n : ℝ))⁻¹) =ᶠ[atTop]
      (fun n : ℕ => (b n : ℝ) / (b (n + 1) : ℝ)) := by
    filter_upwards with n
    by_cases hb0 : b n = 0
    · simp [hb0, pow_two]
    · have hbne : (b n : ℝ) ≠ 0 := by exact_mod_cast hb0
      field_simp
  simpa using hmul.congr' heq

lemma scaled_tail_tendsto_one {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    (hr : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (b n : ℝ) * tail b n) atTop (𝓝 1) := by
  have htail := tail_bound_of_eventually_double hb hs (eventually_two_mul_le hb hs hr)
  have hsmall := inv_ratio_tendsto_zero hb hs hr
  have hrem : Tendsto (fun n : ℕ => (b n : ℝ) * tail b (n + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hsmall) (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1 htail
    refine ⟨max N M, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left N M) hn
    have hnM : M ≤ n + 1 := le_trans (le_trans (le_max_right N M) hn) (Nat.le_succ n)
    have hbpos : (0 : ℝ) < b n := by have := hb n; positivity
    have hbnext : (0 : ℝ) < b (n + 1) := by have := hb (n + 1); positivity
    have hnonneg : 0 ≤ (b n : ℝ) * tail b (n + 1) :=
      mul_nonneg hbpos.le (tail_pos hb hs (n + 1)).le
    have hbound : (b n : ℝ) * tail b (n + 1) ≤
        2 * ((b n : ℝ) / (b (n + 1) : ℝ)) := by
      have ht := hM (n + 1) hnM
      have hmul := mul_le_mul_of_nonneg_left ht hbpos.le
      calc
        (b n : ℝ) * tail b (n + 1) ≤ (b n : ℝ) * (2 / (b (n + 1) : ℝ)) := hmul
        _ = 2 * ((b n : ℝ) / (b (n + 1) : ℝ)) := by ring
    have habs : |(b n : ℝ) / (b (n + 1) : ℝ)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hN n hnN
    rw [abs_of_pos (div_pos hbpos hbnext)] at habs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  have heq : (fun n : ℕ => (b n : ℝ) * tail b n) =ᶠ[atTop]
      (fun n : ℕ => 1 + (b n : ℝ) * tail b (n + 1)) := by
    filter_upwards with n
    rw [tail_split hs n]
    have hb0 : (b n : ℝ) ≠ 0 := by have := hb n; positivity
    field_simp
  simpa using (tendsto_const_nhds.add hrem).congr' heq.symm

lemma lcm_range_pos (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (n : ℕ) :
    0 < (Finset.range n).lcm b :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))

lemma lcm_mul_inv_cast (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) {k n : ℕ} (h : k < n) :
    (((Finset.range n).lcm b : ℕ) : ℝ) * (1 / (b k : ℝ)) =
      (((Finset.range n).lcm b / b k : ℕ) : ℝ) := by
  rw [mul_one_div, Nat.cast_div (Finset.dvd_lcm (Finset.mem_range.mpr h))
    (Nat.cast_ne_zero.mpr (hb k).ne')]

lemma partial_sum_int (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (n : ℕ) :
    ∃ m : ℤ, (((Finset.range n).lcm b : ℕ) : ℝ) *
      (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) = (m : ℝ) := by
  have hmain : (((Finset.range n).lcm b : ℕ) : ℝ) *
      (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) =
      ((∑ k ∈ Finset.range n, (Finset.range n).lcm b / b k : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k hk => lcm_mul_inv_cast b hb (Finset.mem_range.mp hk))
  refine ⟨((∑ k ∈ Finset.range n, (Finset.range n).lcm b / b k : ℕ) : ℤ), ?_⟩
  rw [Int.cast_natCast]
  exact hmain

lemma rational_tail_int (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hS : (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (q : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) * tail b n = (z : ℝ) := by
  obtain ⟨m, hm⟩ := partial_sum_int b hb n
  refine ⟨p * (((Finset.range n).lcm b : ℕ) : ℤ) - (q : ℤ) * m, ?_⟩
  rw [tail_eq_sub hs n, hS]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hexp : (q : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) *
      ((p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) =
      (p : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) -
        (q : ℝ) * ((((Finset.range n).lcm b : ℕ) : ℝ) *
          (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ))) := by
    field_simp
  rw [hexp, hm]
  push_cast
  ring

lemma ratio_identity {A B b T U : ℝ} (hA : A ≠ 0) (_hB : B ≠ 0)
    (hb : b ≠ 0) (hT : T ≠ 0) (hAT : B * T = A) (hsplit : T = 1 / b + U) :
    (A * b - B) / A = b * U / T := by
  have hbT : b * T = 1 + b * U := by
    rw [hsplit]
    field_simp
  field_simp
  calc
    (A * b - B) * T = A * (b * T) - B * T := by ring
    _ = A * (b * T) - A := by rw [hAT]
    _ = A * (1 + b * U) - A := by rw [hbT]
    _ = A * b * U := by ring

end BoundedLcmSylvester

open BoundedLcmSylvester

/-- Bounded running least common multiples force the Sylvester recurrence in the
rational-sum, asymptotically square-recurrent case. -/
theorem bounded_lcm_sylvester_rigidity (b : ℕ → ℕ)
    (hb : ∀ n : ℕ, 0 < b n)
    (hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)))
    (hratio : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) atTop (𝓝 1))
    (hrat : ∃ r : ℚ, ∑' n : ℕ, (1 : ℝ) / (b n : ℝ) = (r : ℝ))
    (hlcm : ∃ C : ℝ, ∀ n : ℕ,
      (((Finset.range n).lcm b : ℕ) : ℝ) ≤ C * (b n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, b (n + 1) + b n = b n * b n + 1 := by
  obtain ⟨r, hr⟩ := hrat
  obtain ⟨C, hC⟩ := hlcm
  have hq : 0 < r.den := r.pos
  have hqR : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq
  have hbR (n : ℕ) : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb n
  have hLR (n : ℕ) : (0 : ℝ) < (((Finset.range n).lcm b : ℕ) : ℝ) := by
    exact_mod_cast lcm_range_pos b hb n
  have hS : (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) = (r.num : ℝ) / (r.den : ℝ) := by
    have h : ((r.num : ℚ) / (r.den : ℚ)) = r := Rat.num_div_den r
    have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      have h' := congrArg (fun x : ℚ => (x : ℝ)) h
      push_cast at h'
      exact h'
    exact hr.trans hcast.symm
  have hC0 := hC 0
  simp only [Finset.range_zero, Finset.lcm_empty, Nat.cast_one] at hC0
  have hCpos : 0 < C := by nlinarith [hC0, hbR 0]
  have hint (n : ℕ) : ∃ z : ℤ, (r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) *
      tail b n = (z : ℝ) := rational_tail_int b hb hsumm hq hS n
  choose z hz using hint
  have hzpos (n : ℕ) : 0 < z n := by
    have hp : 0 < (r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) * tail b n :=
      mul_pos (mul_pos hqR (hLR n)) (tail_pos hb hsumm n)
    rw [hz n] at hp
    exact_mod_cast hp
  have hzR (n : ℕ) : (0 : ℝ) < (z n : ℝ) := by exact_mod_cast hzpos n
  have hscaled : Tendsto (fun n : ℕ => (b n : ℝ) * tail b n) atTop (𝓝 1) :=
    scaled_tail_tendsto_one hb hsumm hratio
  have hscaled_two : ∀ᶠ n in atTop, (b n : ℝ) * tail b n < 2 :=
    hscaled.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  have hz_bound : ∀ᶠ n in atTop, (z n : ℝ) ≤ (r.den : ℝ) * C * 2 := by
    filter_upwards [hscaled_two] with n hn
    calc
      (z n : ℝ) = (r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) * tail b n :=
        (hz n).symm
      _ ≤ (r.den : ℝ) * (C * (b n : ℝ)) * tail b n := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hC n) (tail_pos hb hsumm n).le) hqR.le
      _ = (r.den : ℝ) * C * ((b n : ℝ) * tail b n) := by ring
      _ ≤ (r.den : ℝ) * C * 2 :=
        mul_le_mul_of_nonneg_left hn.le (mul_nonneg hqR.le hCpos.le)
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hscaled_succ : Tendsto (fun n : ℕ => (b (n + 1) : ℝ) * tail b (n + 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using hscaled.comp hsucc
  have hform : Tendsto (fun n : ℕ =>
      (((b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) * ((b (n + 1) : ℝ) * tail b (n + 1))) /
        ((b n : ℝ) * tail b n)) atTop (𝓝 1) := by
    have hh := (hratio.mul hscaled_succ).div hscaled (by norm_num : (1 : ℝ) ≠ 0)
    change Tendsto (fun n : ℕ =>
      (((b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) * ((b (n + 1) : ℝ) * tail b (n + 1))) /
        ((b n : ℝ) * tail b n)) atTop (𝓝 ((1 : ℝ) * 1 / 1)) at hh
    simpa using hh
  have hnext : Tendsto (fun n : ℕ => (b n : ℝ) * tail b (n + 1) / tail b n) atTop (𝓝 1) := by
    apply hform.congr'
    apply Filter.Eventually.of_forall
    intro n
    have hb0 : (b n : ℝ) ≠ 0 := (hbR n).ne'
    have hb1 : (b (n + 1) : ℝ) ≠ 0 := (hbR (n + 1)).ne'
    have ht : tail b n ≠ 0 := (tail_pos hb hsumm n).ne'
    field_simp
  let c : ℕ → ℤ := fun n => z n * (b n : ℤ) - (r.den * (Finset.range n).lcm b : ℕ)
  have hc (n : ℕ) : ((c n : ℝ) / (z n : ℝ)) = (b n : ℝ) * tail b (n + 1) / tail b n := by
    have hcast : (c n : ℝ) = (z n : ℝ) * (b n : ℝ) -
        (r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) := by
      simp only [c, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hcast]
    exact ratio_identity (hzR n).ne' (mul_ne_zero hqR.ne' (hLR n).ne') (hbR n).ne'
      (tail_pos hb hsumm n).ne' (by
        simpa only [mul_assoc] using hz n) (tail_split hsumm n)
  have hc_lim : Tendsto (fun n : ℕ => (c n : ℝ) / (z n : ℝ)) atTop (𝓝 1) := by
    apply hnext.congr'
    exact Filter.Eventually.of_forall (fun n => (hc n).symm)
  have hc_zero : Tendsto (fun n : ℕ => (c n : ℝ) / (z n : ℝ) - 1) atTop (𝓝 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hc_lim.sub hone
  have hc_small : ∀ᶠ n in atTop, |(c n : ℝ) / (z n : ℝ) - 1| <
      1 / ((r.den : ℝ) * C * 2) := by
    have hz0 : Tendsto (fun n : ℕ => |(c n : ℝ) / (z n : ℝ) - 1|) atTop (𝓝 0) := by
      simpa using hc_zero.abs
    exact hz0.eventually (eventually_lt_nhds
      (by positivity : (0 : ℝ) < 1 / ((r.den : ℝ) * C * 2)))
  have hc_eq : ∀ᶠ n in atTop, c n = z n := by
    filter_upwards [hz_bound, hc_small] with n hn hns
    have hid : ((c n - z n : ℤ) : ℝ) =
        ((c n : ℝ) / (z n : ℝ) - 1) * (z n : ℝ) := by
      push_cast
      field_simp [(hzR n).ne']
    have habs : |((c n - z n : ℤ) : ℝ)| < 1 := by
      rw [hid, abs_mul, abs_of_pos (hzR n)]
      calc
        |(c n : ℝ) / (z n : ℝ) - 1| * (z n : ℝ) ≤
            |(c n : ℝ) / (z n : ℝ) - 1| * ((r.den : ℝ) * C * 2) :=
          mul_le_mul_of_nonneg_left hn (abs_nonneg _)
        _ < (1 / ((r.den : ℝ) * C * 2)) * ((r.den : ℝ) * C * 2) :=
          mul_lt_mul_of_pos_right hns (by positivity)
        _ = 1 := by field_simp
    have hi : |c n - z n| < 1 := by exact_mod_cast habs
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hi)
  have hblarge : ∀ᶠ n in atTop, (2 : ℝ) ≤ b n :=
    (tendsto_natCast_atTop hb hsumm).eventually_ge_atTop 2
  have htail_eq : ∀ᶠ n in atTop, tail b n = 1 / ((b n : ℝ) - 1) := by
    filter_upwards [hc_eq, hblarge] with n hn hbn
    have hcr : (c n : ℝ) = (z n : ℝ) := by exact_mod_cast hn
    have hcast : (c n : ℝ) = (z n : ℝ) * (b n : ℝ) -
        (r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) := by
      simp only [c, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hcast] at hcr
    have hmul : (r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ) =
        (z n : ℝ) * ((b n : ℝ) - 1) := by nlinarith
    have hb1 : (b n : ℝ) - 1 ≠ 0 := by linarith
    apply (eq_div_iff hb1).2
    apply mul_left_cancel₀ (hzR n).ne'
    calc
      (z n : ℝ) * (tail b n * ((b n : ℝ) - 1)) =
          ((z n : ℝ) * ((b n : ℝ) - 1)) * tail b n := by ring
      _ = ((r.den : ℝ) * (((Finset.range n).lcm b : ℕ) : ℝ)) * tail b n := by rw [hmul]
      _ = (z n : ℝ) := hz n
      _ = (z n : ℝ) * 1 := by ring
  have htail_eq_succ : ∀ᶠ n in atTop, tail b (n + 1) = 1 / ((b (n + 1) : ℝ) - 1) :=
    hsucc.eventually htail_eq
  have hblarge_succ : ∀ᶠ n in atTop, (2 : ℝ) ≤ b (n + 1) := hsucc.eventually hblarge
  filter_upwards [htail_eq, htail_eq_succ, hblarge, hblarge_succ] with n hn hn1 hbn hbn1
  have h := tail_split hsumm n
  rw [hn, hn1] at h
  have hb0 : (b n : ℝ) ≠ 0 := by linarith
  have hb1 : (b (n + 1) : ℝ) ≠ 0 := by linarith
  have hb0sub : (b n : ℝ) - 1 ≠ 0 := by linarith
  have hb1sub : (b (n + 1) : ℝ) - 1 ≠ 0 := by linarith
  have hreal : (b (n + 1) : ℝ) + (b n : ℝ) = (b n : ℝ) * (b n : ℝ) + 1 := by
    field_simp at h
    nlinarith
  exact_mod_cast hreal

/-!
# NL4: bounded normalized prefix LCM ⟹ irrational reciprocal sum

Assembler for Erdős Problem 263 part (i).  The three analytic inputs
NL1 (square-ratio Fermat limit), NL2 (rescaled lcm bound) and NL3 (exclusion of
the Sylvester recurrence) enter as explicit hypotheses, so this file compiles
independently of them.
-/

namespace NL4

/-- The Erdős 263 test sequence `a n = 2^(2^n)`. -/
private def a (n : ℕ) : ℕ := (2 : ℕ) ^ (2 ^ n)

/-- The running least common multiple of the first `n` terms. -/
private def L (b : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range n).lcm b

lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a; exact pow_pos (by norm_num) _

lemma two_le_a (n : ℕ) : 2 ≤ a n := by
  unfold a
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ n) := by
        apply Nat.pow_le_pow_right (by norm_num)
        exact Nat.one_le_two_pow

lemma a_cast_pos (n : ℕ) : (0 : ℝ) < (a n : ℝ) := by
  exact_mod_cast a_pos n

lemma a_succ (n : ℕ) : a (n + 1) = (a n) ^ 2 := by
  unfold a
  rw [pow_succ (2 : ℕ) n, Nat.pow_mul, pow_two]

lemma one_div_a_le_geom (n : ℕ) : (1 : ℝ) / (a n : ℝ) ≤ (1 / 2) ^ n := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    have ha : (a (n + 1) : ℝ) = (a n : ℝ) ^ 2 := by rw [a_succ]; push_cast; ring
    have hpos : (0 : ℝ) < (a n : ℝ) := a_cast_pos n
    have hle : (1 : ℝ) / (a n : ℝ) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_a n
      rw [div_le_iff₀ hpos]
      nlinarith
    have hsq : ((1 : ℝ) / (a n : ℝ)) ^ 2 ≤ ((1 : ℝ) / (a n : ℝ)) * (1 / 2) := by
      nlinarith [hpos, hle, div_pos zero_lt_one hpos]
    calc (1 : ℝ) / (a (n + 1) : ℝ) = ((1 : ℝ) / (a n : ℝ)) ^ 2 := by
          rw [ha]; field_simp
      _ ≤ ((1 : ℝ) / (a n : ℝ)) * (1 / 2) := hsq
      _ ≤ (1 / 2) ^ n * (1 / 2) := by
          apply mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (1 / 2) ^ (n + 1) := by ring

lemma summable_one_div_a : Summable fun n : ℕ => (1 : ℝ) / (a n : ℝ) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) one_div_a_le_geom
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma summable_one_div_a_mul (c : ℝ) :
    Summable fun n : ℕ => c * ((1 : ℝ) / (a n : ℝ)) :=
  Summable.mul_left c summable_one_div_a

/-- `1 / b` is summable as soon as `a n / b n → 1`: the test sequence is already
doubly exponentially large, and `1 / a n` is dominated by a geometric series. -/
lemma summable_one_div_of_ratio {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hratio : Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 1)) :
    Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ) := by
  have htwo : ∀ᶠ n in atTop, (a n : ℝ) / (b n : ℝ) < 2 :=
    hratio.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 htwo
  -- on the shifted tail, `1 / b ≤ 2 * (1 / a)` termwise
  have hstep : ∀ k : ℕ, (1 : ℝ) / (b (N + k) : ℝ) ≤
      2 * ((1 : ℝ) / (a (N + k) : ℝ)) := by
    intro k
    have hbpos : (0 : ℝ) < (b (N + k) : ℝ) := by exact_mod_cast hb (N + k)
    have hapos : (0 : ℝ) < (a (N + k) : ℝ) := a_cast_pos (N + k)
    have hlt : (a (N + k) : ℝ) / (b (N + k) : ℝ) < 2 := hN (N + k) (Nat.le_add_right N k)
    rw [div_lt_iff₀ hbpos] at hlt
    have hhalf : (a (N + k) : ℝ) / 2 ≤ (b (N + k) : ℝ) := by linarith
    have hpos : (0 : ℝ) < (a (N + k) : ℝ) / 2 := by linarith
    calc (1 : ℝ) / (b (N + k) : ℝ) ≤ 1 / ((a (N + k) : ℝ) / 2) :=
          one_div_le_one_div_of_le hpos hhalf
      _ = 2 * ((1 : ℝ) / (a (N + k) : ℝ)) := by
          field_simp
  have hcomp : Summable fun k : ℕ => 2 * ((1 : ℝ) / (a (N + k) : ℝ)) := by
    have h := (summable_nat_add_iff N).2 (summable_one_div_a_mul 2)
    simpa [Nat.add_comm] using h
  have hshift : Summable fun k : ℕ => (1 : ℝ) / (b (N + k) : ℝ) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hstep hcomp
  exact (summable_nat_add_iff N).1 (by simpa [Nat.add_comm] using hshift)

/-- **NL4 assembler.**  If the normalized prefix LCM of `b` is bounded by a
constant multiple of the Erdős test sequence `a n = 2^(2^n)` and `a n / b n → 1`,
then `∑ 1 / b n` is irrational, granted the three analytic inputs NL1, NL2, NL3. -/
theorem bounded_lcm_irrational
  (hN1 : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1) → Tendsto (fun n => ((b n : ℝ)^2)/(b (n+1) : ℝ)) atTop (𝓝 1))
  (hN2 : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1) → (∃ C : ℝ, ∀ n, (L b n : ℝ) ≤ C * (a n : ℝ)) → ∃ D : ℝ, ∀ n, (L b n : ℝ) ≤ D * (b n : ℝ))
  (hN3 : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1) → (∀ᶠ n in atTop, b (n+1) + b n = b n * b n + 1) → False)
  (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
  (hratio : Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1))
  (hlcm : ∃ C : ℝ, ∀ n, (L b n : ℝ) ≤ C * (a n : ℝ)) :
  Irrational (∑' n, (1 : ℝ)/(b n : ℝ)) := by
  rintro ⟨r, hr⟩
  have hs : (∑' n : ℕ, (1 : ℝ)/(b n : ℝ)) = (r : ℝ) := hr.symm
  have hsumm : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ) :=
    summable_one_div_of_ratio hb hratio
  have hsq : Tendsto (fun n : ℕ => ((b n : ℝ)^2)/(b (n+1) : ℝ)) atTop (𝓝 1) :=
    hN1 b hb hratio
  have hlcm' : ∃ D : ℝ, ∀ n : ℕ, (L b n : ℝ) ≤ D * (b n : ℝ) :=
    hN2 b hb hratio hlcm
  exact hN3 b hb hratio (bounded_lcm_sylvester_rigidity b hb hsumm hsq ⟨r, hs⟩ hlcm')

/-! ### Non-vacuity witness

The assembly is not vacuous: with `b = a` all three of the *final* hypotheses hold
(`a n / a n = 1`, and the running lcm of the first `n` terms of `a` divides
`a (n-1)`, hence is `≤ a n`, i.e. `C = 1`), so NL1–NL3 alone already give the
concrete irrationality of `∑ 1 / 2^(2^n)`.
-/

lemma lcm_a_le (n : ℕ) : L a n ≤ a n := by
  rcases n with _ | m
  · have h0 : L a 0 = 1 := by simp [L]
    rw [h0]
    exact a_pos 0
  · have hdvd : L a (m + 1) ∣ a m := by
      apply Finset.lcm_dvd
      intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      show (2 : ℕ) ^ (2 ^ k) ∣ (2 : ℕ) ^ (2 ^ m)
      exact pow_dvd_pow 2 (Nat.pow_le_pow_right (by norm_num) hk)
    have hle : L a (m + 1) ≤ a m := Nat.le_of_dvd (a_pos m) hdvd
    have hmono : a m ≤ a (m + 1) := by
      rw [a_succ]
      exact Nat.le_self_pow (by norm_num) (a m)
    exact le_trans hle hmono

lemma tendsto_a_div_a :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a n : ℝ)) atTop (𝓝 1) := by
  have h : (fun n : ℕ => (a n : ℝ) / (a n : ℝ)) = fun _ => (1 : ℝ) := by
    funext n
    exact div_self (a_cast_pos n).ne'
  rw [h]
  exact tendsto_const_nhds

lemma lcm_a_bound : ∃ C : ℝ, ∀ n : ℕ, (L a n : ℝ) ≤ C * (a n : ℝ) :=
  ⟨1, fun n => by
    have h : (L a n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast lcm_a_le n
    calc (L a n : ℝ) ≤ (a n : ℝ) := h
      _ = 1 * (a n : ℝ) := by ring⟩

/-- NL1 + NL2 + NL3 already force the irrationality of `∑ 1 / 2^(2^n)`; no free
sequence remains, so `bounded_lcm_irrational` is non-vacuous. -/
theorem fermat_sum_irrational
  (hN1 : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1) → Tendsto (fun n => ((b n : ℝ)^2)/(b (n+1) : ℝ)) atTop (𝓝 1))
  (hN2 : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1) → (∃ C : ℝ, ∀ n, (L b n : ℝ) ≤ C * (a n : ℝ)) → ∃ D : ℝ, ∀ n, (L b n : ℝ) ≤ D * (b n : ℝ))
  (hN3 : ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => ((a n : ℝ)/(b n : ℝ))) atTop (𝓝 1) → (∀ᶠ n in atTop, b (n+1) + b n = b n * b n + 1) → False) :
  Irrational (∑' n : ℕ, (1 : ℝ)/(a n : ℝ)) :=
  bounded_lcm_irrational hN1 hN2 hN3 a a_pos tendsto_a_div_a lcm_a_bound

end NL4



namespace OMA.R_Erdos263_erdos_263_parts_i_R5

open Filter Finset
open scoped Topology

/-- The test sequence, definitionally equal to `fun n => 2 ^ 2 ^ n`. -/
private abbrev a (n : ℕ) : ℕ := NL4.a n

/-- The running least common multiple of the first `n` terms. -/
private abbrev L (b : ℕ → ℕ) (n : ℕ) : ℕ := NL4.L b n

/-- **H2** — bounded normalized prefix LCM branch: PROVED in this file (see `H2_proof`). -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    Tendsto (fun n : ℕ => ((a n : ℝ) / (b n : ℝ))) atTop (𝓝 1) →
    (∃ C : ℝ, ∀ n : ℕ, ((L b n : ℕ) : ℝ) ≤ C * (a n : ℝ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))

/-- **H1** — the residual, open branch: unbounded normalized prefix LCM. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    Tendsto (fun n : ℕ => ((a n : ℝ) / (b n : ℝ))) atTop (𝓝 1) →
    ¬ (∃ C : ℝ, ∀ n : ℕ, ((L b n : ℕ) : ℝ) ≤ C * (a n : ℝ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))

/-- The bounded-LCM branch, proved outright by NL1 + NL2 + rigidity + NL3. -/
theorem H2_proof : H2 := by
  intro b hb hratio hlcm
  exact NL4.bounded_lcm_irrational NL1.square_ratio_fermat NL2.rescale_lcm_bound
    NL3.fermat_sylvester_exclusion b hb hratio hlcm

/-- Lossless case split: the two branches together give the exact target. -/
theorem main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n
    show 0 < 2 ^ 2 ^ n
    positivity
  · intro m n hmn
    show 2 ^ 2 ^ m < 2 ^ 2 ^ n
    exact NL1.a_strictMono hmn
  · rintro b ⟨hb, hratio⟩
    by_cases h : ∃ C : ℝ, ∀ n : ℕ, ((L b n : ℕ) : ℝ) ≤ C * (a n : ℝ)
    · exact h2 b hb hratio h
    · exact h1 b hb hratio h

end OMA.R_Erdos263_erdos_263_parts_i_R5
