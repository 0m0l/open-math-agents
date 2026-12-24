import OMAReductions.R_oeis_a177800_R1
import Mathlib

/-!
# oeis-a177800, reduction of step `R1.H1` to the published Martin–Mauduit–Rivat input

`OMA.R_oeis_a177800_R1.H1` asks for a `q`-uniform power saving for the parity
(`Odious`) weighted additive twists of the primes.

The published proof runs in two moves.  This file isolates the two moves as the
hypotheses `H1` and `H2` and **proves** everything else:

* `H1` — the **von Mangoldt** twist: a power saving for
  `∑_{n ≤ X} Λ(n) t(n) e(β n)`, `t n = (-1)^{s₂(n)}`, uniform in the real
  frequency `β`.  This is Martin–Mauduit–Rivat, *Acta Arith.* **165** (2014),
  Theorem 1 with Remark 2 (base `2`, coefficient `1/2`), for the `Λ`-weighted
  sum; it is the single deep analytic input and it is not in Mathlib.
* `H2` — the elementary **prime-power removal**: `Λ` is supported on prime
  powers, and the total mass of the powers `p^k`, `k ≥ 2`, up to `X` is
  `O(X^{3/4})`, uniformly in the twist.  (Elementary; a self-contained proof
  with the explicit constant `128` is in `drafts/oeis-a177800@t4/W1_prime_powers.lean`,
  prior team of this lane.)

Proved here, sorry-free:
* the **Abel summations** that remove the `log` weight of `Λ` on the primes
  (`1/log p` has total variation `1/log 2` over `[1,X]`), at the cost of half the
  exponent — no dyadic blocks are needed;
* the **bridge** from the real frequency `β` to the `ZMod q` twists of `H1`
  (`stdAddChar (p·t) = exp(2πi (t.val/q) p)`);
* the parity identity `1_Odious - 1/2 = -t/2` on primes;
* the exponent bookkeeping (`η` may be cut to `min η (1/4)`).

Hence step `R1.H1` follows from the published `Λ`-twist estimate alone.

Credit, reused by path not copied: `reductions/oeis-a177800.R1.lean`
for the statement `R1.H1`; Abel helpers adapted from
`drafts/oeis-a177800@t4/W2_abel.lean` (prior team of this lane).
-- Credit: @MBimrose
-/

namespace OMA.R_oeis_a177800_R1_H1_R2

open Finset ArithmeticFunction
open OMA.S_oeis_a177800
open scoped Classical BigOperators

/-- **H1** (published: Martin–Mauduit–Rivat 2014, Thm 1 + Remark 2): a power
saving for the `vonMangoldt`-weighted Thue–Morse twist, uniform in the real
frequency `β`. -/
def H1 : Prop := ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
  ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
    ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * ((-1 : ℂ) ^ (Nat.digits 2 n).sum) *
      Complex.exp (2 * Real.pi * Complex.I * β * n)‖ ≤ C * (X : ℝ) ^ (1 - η)

/-- **H2** (elementary): prime-power removal.  The von Mangoldt-weighted twist
differs from the prime-only `log`-weighted twist by at most `K X^{3/4}`, with `K`
uniform in the twist `a` of norm at most one. -/
def H2 : Prop := ∃ K : ℝ, 0 < K ∧ ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) → ∀ X : ℕ, 2 ≤ X →
  ‖(∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * a n)
    - (∑ p ∈ Nat.primesLE X, (Real.log (p : ℝ)) * a p)‖
  ≤ K * (X : ℝ) ^ ((3:ℝ)/4)

/-! ## Abel summation: the weight `n ↦ 1 / log (max n 2)` -/

lemma max_two_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) ⊔ 2 :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

lemma max_two_two (n : ℕ) : (2 : ℝ) ≤ (n : ℝ) ⊔ 2 := le_max_right _ _

/-- `1/log (max n 2)` is antitone. -/
lemma invlog_anti : Antitone (fun n : ℕ => 1 / Real.log ((n : ℝ) ⊔ 2)) := by
  intro n m hnm
  have hle : ((n : ℝ) ⊔ 2) ≤ ((m : ℝ) ⊔ 2) :=
    max_le_max (by exact_mod_cast hnm) le_rfl
  have hpos : 0 < Real.log ((n : ℝ) ⊔ 2) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) (max_two_two n))
  exact one_div_le_one_div_of_le hpos (Real.log_le_log (max_two_pos n) hle)

lemma invlog_pos (n : ℕ) : 0 < 1 / Real.log ((n : ℝ) ⊔ 2) :=
  one_div_pos.mpr (Real.log_pos (lt_of_lt_of_le (by norm_num) (max_two_two n)))

lemma invlog_zero : 1 / Real.log (((0 : ℕ) : ℝ) ⊔ 2) = 1 / Real.log 2 := by
  rw [show (((0 : ℕ) : ℝ) ⊔ 2) = 2 by
    rw [max_eq_right]; norm_num]

/-- At `n = 0` the weight is the largest value `1/log 2`. -/
lemma invlog_le (n : ℕ) : 1 / Real.log ((n : ℝ) ⊔ 2) ≤ 1 / Real.log 2 := by
  rw [← invlog_zero]
  exact invlog_anti (Nat.zero_le n)

/-- On primes the weight is `1/log p`. -/
lemma invlog_prime {p : ℕ} (hp : p.Prime) :
    1 / Real.log ((p : ℝ) ⊔ 2) = 1 / Real.log (p : ℝ) := by
  rw [max_eq_left (by exact_mod_cast hp.two_le)]

/-- Telescoping of the total variation of the weight. -/
lemma invlog_tel (n : ℕ) :
    ∑ i ∈ Finset.range n,
        ((fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) i
          - (fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) (i + 1))
      = (fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) 0
        - (fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) n := by
  have h := Finset.sum_range_sub (fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) n
  have h2 : ∑ i ∈ Finset.range n,
      ((fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) i
        - (fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) (i + 1))
      = -∑ i ∈ Finset.range n,
          ((fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) (i + 1)
            - (fun k : ℕ => 1 / Real.log ((k : ℝ) ⊔ 2)) i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h]
  ring

/-- **Unweighting (Abel summation).**  A power-saving bound with constant `C`
for the von Mangoldt-weighted twist, plus the prime-power error `H2`, give the
same bound with exponent `1 - η/2` for the *unweighted* prime twist, with a
constant uniform in the twist. -/
lemma abel_prime_twist (η C : ℝ) (hη : 0 < η) (hC : 0 < C) (hη4 : η ≤ 1/4)
    (hH2 : H2) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ = 1) →
      (∀ X : ℕ, 2 ≤ X →
        ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * a n‖ ≤ C * (X : ℝ) ^ (1 - η)) →
      ∀ X : ℕ, 2 ≤ X → ‖∑ p ∈ Nat.primesLE X, a p‖ ≤ C' * (X : ℝ) ^ (1 - η / 2) := by
  let w : ℕ → ℝ := fun n => 1 / Real.log ((n : ℝ) ⊔ 2)
  have w_anti : Antitone w := invlog_anti
  have w_pos : ∀ n, 0 < w n := invlog_pos
  have w_zero : w 0 = 1 / Real.log 2 := invlog_zero
  have w_le_one : ∀ n, w n ≤ 1 / Real.log 2 := invlog_le
  have w_prime : ∀ {p : ℕ}, p.Prime → w p = 1 / Real.log (p : ℝ) := fun {p} hp => invlog_prime hp
  have w_tel : ∀ n, ∑ i ∈ Finset.range n, (w i - w (i + 1)) = w 0 - w n := fun n => invlog_tel n
  obtain ⟨K, hK, hE⟩ := hH2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (C + K) / Real.log 2, ?_, ?_⟩
  · have hCK : 0 < C + K := by linarith
    positivity
  intro a ha hU X hX
  have hCK : 0 < C + K := by linarith
  have hexp : (0 : ℝ) ≤ 1 - η := by linarith
  -- the von-Mangoldt-weighted prime twist as a function
  set b : ℕ → ℂ := fun n => if n.Prime then ((Real.log (n : ℝ) : ℂ) * a n) else 0 with hb
  have hbdef : ∀ n, b n = if n.Prime then ((Real.log (n : ℝ) : ℂ) * a n) else 0 := fun n => by
    rw [hb]
  -- its partial sums
  set S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), b k with hS
  have hSdef : ∀ n, S n = ∑ k ∈ Finset.range (n + 1), b k := fun n => by rw [hS]
  -- `S n` is exactly the weighted prime twist over `primesLE n`
  have hS_eq : ∀ n : ℕ, S n = ∑ p ∈ Nat.primesLE n, ((Real.log (p : ℝ)) * a p) := by
    intro n
    have h1 : S n = ∑ k ∈ (Finset.range (n + 1)).filter Nat.Prime,
        ((Real.log (k : ℝ) : ℂ) * a k) := by
      simp only [hSdef, hbdef, Finset.sum_filter]
    rw [h1, ← Nat.primesLE_eq_filter_range n]
  -- the weight `w` absorbs the log: `w n • b n = a n` on primes, `0` elsewhere
  have hterm : ∀ n : ℕ, w n • b n = if n.Prime then a n else 0 := by
    intro n
    rw [hbdef n]
    by_cases hp : n.Prime
    · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
      have hlogpos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast hp.one_lt)
      have hwtlog : w n * Real.log (n : ℝ) = 1 := by
        rw [w_prime hp, one_div, inv_mul_cancel₀ (ne_of_gt hlogpos)]
      simp only [hp, if_true, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, hwtlog, Complex.ofReal_one, one_mul]
    · simp only [hp, if_false]
      rw [Complex.real_smul]
      simp
  -- uniform bound for the partial sums `S n`
  have hS_bound : ∀ n : ℕ, ‖S n‖ ≤ (C + K) * ((n : ℝ) ⊔ 2) ^ (1 - η) := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · have hS0 : S 0 = 0 := by
          rw [hSdef, Finset.range_one, Finset.sum_singleton, hbdef]
          simp
        rw [hS0, norm_zero]
        exact mul_nonneg hCK.le (Real.rpow_nonneg (max_two_pos 0).le _)
      · have hS1 : S 1 = 0 := by
          rw [hSdef, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hbdef, hbdef]
          simp
        rw [hS1, norm_zero]
        exact mul_nonneg hCK.le (Real.rpow_nonneg (max_two_pos 1).le _)
    · have hn2 : ((n : ℝ) ⊔ 2) = (n : ℝ) := max_eq_left (by exact_mod_cast hn)
      have herr : ‖(∑ i ∈ Finset.Icc 1 n, (vonMangoldt i : ℝ) * a i) - S n‖
          ≤ K * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [hS_eq n]
        exact hE a (fun i => (ha i).le) n hn
      have h34 : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ (1 - η) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hn)) (by linarith)
      rw [hn2]
      calc ‖S n‖
          = ‖(∑ i ∈ Finset.Icc 1 n, (vonMangoldt i : ℝ) * a i)
              - ((∑ i ∈ Finset.Icc 1 n, (vonMangoldt i : ℝ) * a i) - S n)‖ := by
            rw [sub_sub_cancel]
        _ ≤ ‖∑ i ∈ Finset.Icc 1 n, (vonMangoldt i : ℝ) * a i‖
              + ‖(∑ i ∈ Finset.Icc 1 n, (vonMangoldt i : ℝ) * a i) - S n‖ := norm_sub_le _ _
        _ ≤ C * (n : ℝ) ^ (1 - η) + K * (n : ℝ) ^ ((3 : ℝ) / 4) :=
            add_le_add (hU n hn) herr
        _ ≤ (C + K) * (n : ℝ) ^ (1 - η) := by nlinarith [h34, hK]
  -- Abel summation
  have abel : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), w i • b i
      = w n • S n - ∑ i ∈ Finset.range n, (w (i + 1) - w i) • S i := by
    intro n
    have h := Finset.sum_range_by_parts (f := w) (g := b) (n := n + 1)
    simpa [hSdef, Nat.add_sub_cancel] using h
  -- the two pieces of the Abel estimate
  have hnorm : ‖∑ i ∈ Finset.range X, (w (i + 1) - w i) • S i‖
      ≤ ∑ i ∈ Finset.range X, (w i - w (i + 1)) * ‖S i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have heq : ‖w (i + 1) - w i‖ * ‖S i‖ = (w i - w (i + 1)) * ‖S i‖ := by
      rw [Real.norm_eq_abs,
        abs_of_nonpos (by have := w_anti (Nat.le_succ i : i ≤ i + 1); linarith)]
      ring
    rw [norm_smul, heq]
  -- main estimate
  have hmain : ‖∑ i ∈ Finset.range (X + 1), w i • b i‖
      ≤ w X * ‖S X‖ + ∑ i ∈ Finset.range X, (w i - w (i + 1)) * ‖S i‖ := by
    rw [abel X]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hnorm)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (w_pos X)]
  -- bound on the variation sum
  have hvar : ∑ i ∈ Finset.range X, (w i - w (i + 1)) * ‖S i‖
      ≤ (C + K) * (X : ℝ) ^ (1 - η) * (1 / Real.log 2) := by
    have hX2 : ((X : ℝ) ⊔ 2) = (X : ℝ) := max_eq_left (by exact_mod_cast hX)
    have step1 : ∑ i ∈ Finset.range X, (w i - w (i + 1)) * ‖S i‖
        ≤ ∑ i ∈ Finset.range X,
            (w i - w (i + 1)) * ((C + K) * ((X : ℝ) ⊔ 2) ^ (1 - η)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hix : i < X := Finset.mem_range.mp hi
      have hle : ((i : ℝ) ⊔ 2) ≤ ((X : ℝ) ⊔ 2) :=
        max_le_max (by exact_mod_cast hix.le) le_rfl
      have hpowe : ((i : ℝ) ⊔ 2) ^ (1 - η) ≤ ((X : ℝ) ⊔ 2) ^ (1 - η) :=
        Real.rpow_le_rpow (max_two_pos i).le hle hexp
      have hSi : ‖S i‖ ≤ (C + K) * ((X : ℝ) ⊔ 2) ^ (1 - η) :=
        (hS_bound i).trans (mul_le_mul_of_nonneg_left hpowe hCK.le)
      exact mul_le_mul_of_nonneg_left hSi (by have := w_anti (Nat.le_succ i : i ≤ i + 1); linarith)
    refine step1.trans ?_
    have hwX0 : 0 ≤ w X := (w_pos X).le
    have hw0 := w_zero
    have hb1 : w 0 - w X ≤ 1 / Real.log 2 := by
      rw [hw0]; linarith
    have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
    rw [← Finset.sum_mul, w_tel, hX2]
    refine (mul_le_mul_of_nonneg_right hb1 ?_).trans (le_of_eq ?_)
    · exact mul_nonneg hCK.le (Real.rpow_nonneg hXnn _)
    · ring
  have hPsum : ∑ i ∈ Finset.range (X + 1), w i • b i = ∑ p ∈ Nat.primesLE X, a p := by
    simp only [hterm]
    rw [Nat.primesLE_eq_filter_range X, ← Finset.sum_filter]
  rw [← hPsum]
  · have hSX : ‖S X‖ ≤ (C + K) * (X : ℝ) ^ (1 - η) := by
      have : ((X : ℝ) ⊔ 2) = (X : ℝ) := max_eq_left (by exact_mod_cast hX)
      simpa [this] using hS_bound X
    have h1 : w X * ‖S X‖ ≤ (C + K) * (X : ℝ) ^ (1 - η) * (1 / Real.log 2) := by
      refine (mul_le_mul (w_le_one X) hSX (norm_nonneg _)
        (by positivity : (0 : ℝ) ≤ 1 / Real.log 2)).trans (le_of_eq ?_)
      ring
    have h2 : w X * ‖S X‖ + ∑ i ∈ Finset.range X, (w i - w (i + 1)) * ‖S i‖
        ≤ 2 * ((C + K) * (X : ℝ) ^ (1 - η) * (1 / Real.log 2)) := by
      linarith [h1, hvar]
    refine (hmain.trans h2).trans ?_
    have hXX : (X : ℝ) ^ (1 - η) ≤ (X : ℝ) ^ (1 - η / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
      exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hX)
    calc 2 * ((C + K) * (X : ℝ) ^ (1 - η) * (1 / Real.log 2))
        = 2 * (C + K) / Real.log 2 * (X : ℝ) ^ (1 - η) := by ring
      _ ≤ 2 * (C + K) / Real.log 2 * (X : ℝ) ^ (1 - η / 2) := by
          refine mul_le_mul_of_nonneg_left hXX ?_
          have hCK' : 0 < C + K := by linarith
          positivity

/-! ## Unweighting for the Thue–Morse twist -/

/-- `H1`-shaped `Λ` bound plus `H2` give the unweighted real-frequency prime
twist bound, for the twist `a_β n = t(n) e(β n)` of norm one. -/
lemma unweighting (η C : ℝ) (hη : 0 < η) (hC : 0 < C) (hη4 : η ≤ 1/4) (hH2 : H2)
    (hΛ : ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * ((-1 : ℂ) ^ (Nat.digits 2 n).sum) *
        Complex.exp (2 * Real.pi * Complex.I * β * n)‖ ≤ C * (X : ℝ) ^ (1 - η)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
      ‖∑ p ∈ Nat.primesLE X, ((-1 : ℂ) ^ (Nat.digits 2 p).sum) *
        Complex.exp (2 * Real.pi * Complex.I * β * p)‖ ≤ C' * (X : ℝ) ^ (1 - η / 2) := by
  obtain ⟨C', hC', hP⟩ := abel_prime_twist η C hη hC hη4 hH2
  refine ⟨C', hC', ?_⟩
  intro X β hX
  refine hP (fun n => ((-1 : ℂ) ^ (Nat.digits 2 n).sum) *
      Complex.exp (2 * Real.pi * Complex.I * β * n)) ?_ ?_ X hX
  · intro n
    have h1 : ‖((-1 : ℂ) ^ (Nat.digits 2 n).sum)‖ = 1 := by simp
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * n)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (β : ℂ) * n).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp [hre]
    rw [norm_mul, h1, h2, one_mul]
  · intro Y hY
    simpa only [mul_assoc] using hΛ Y β hY

/-! ## Elementary rewrites -/

/-- The parity identity: `1_Odious - 1/2 = -t/2` on primes. -/
lemma weight_eq {p : ℕ} (_hp : p.Prime) :
    ((if Odious p then (1 : ℂ) else 0) - 1 / 2) = -((-1 : ℂ) ^ (Nat.digits 2 p).sum) / 2 := by
  unfold Odious
  by_cases h : Odd (Nat.digits 2 p).sum
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg h, (Nat.not_odd_iff_even.mp h).neg_one_pow]; norm_num

/-- `stdAddChar` of a multiple is a real exponential: the additive character of
`p·t` is `exp(2πi (t.val/q) p)`. -/
lemma char_eq (q : ℕ) [NeZero q] (t : ZMod q) (p : ℕ) :
    ZMod.stdAddChar ((p : ZMod q) * t) =
      Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / q) * p) := by
  have hmul : (p : ZMod q) * t = p • t := by rw [nsmul_eq_mul]
  have hbase : ZMod.stdAddChar t = Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / q)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [hmul, AddChar.map_nsmul_eq_pow, hbase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A rational frequency lies in `[0,1)`. -/
lemma freq_mem_unit (q : ℕ) [NeZero q] (t : ZMod q) :
    0 ≤ (t.val : ℝ) / q ∧ (t.val : ℝ) / q < 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h1 : t.val < q := ZMod.val_lt t
  constructor
  · positivity
  · rw [div_lt_one hq]; exact_mod_cast h1

/-- **Bridge**: a real-frequency power saving for the Thue–Morse twisted primes
implies the rational-twist estimate `H1` of `R1.H1` asks for, uniformly in the
modulus `q` and the twist `t : ZMod q`. -/
lemma bridge (C' η : ℝ) (_hη : 0 < η) (hC' : 0 < C')
    (hprime : ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
      ‖∑ p ∈ Nat.primesLE X, ((-1 : ℂ) ^ (Nat.digits 2 p).sum) * Complex.exp (2 * Real.pi * Complex.I * β * p)‖
        ≤ C' * (X : ℝ) ^ (1 - η)) :
    ∃ C'' : ℝ, 0 < C'' ∧ ∀ (X q : ℕ) [NeZero q] (t : ZMod q), 2 ≤ X →
      ‖∑ p ∈ Nat.primesLE X, ((if Odious p then (1 : ℂ) else 0) - 1/2) *
        ZMod.stdAddChar ((p : ZMod q) * t)‖ ≤ C'' * (X : ℝ) ^ (1 - η) := by
  refine ⟨C' / 2, by linarith, ?_⟩
  intro X q _ t hX
  have hterm : ∀ p ∈ Nat.primesLE X,
      ((if Odious p then (1 : ℂ) else 0) - 1 / 2) * ZMod.stdAddChar ((p : ZMod q) * t) =
        (-(1 / 2)) * (((-1 : ℂ) ^ (Nat.digits 2 p).sum) *
          Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / q) * p)) := by
    intro p hp
    rw [weight_eq (Nat.prime_of_mem_primesLE hp), char_eq]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, norm_mul]
  have h12 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  calc (1 / 2) * ‖∑ p ∈ Nat.primesLE X, ((-1 : ℂ) ^ (Nat.digits 2 p).sum) *
          Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / q) * p)‖
      ≤ (1 / 2) * (C' * (X : ℝ) ^ (1 - η)) := by
        gcongr
        simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
          hprime X ((t.val : ℝ) / q) hX
    _ = C' / 2 * (X : ℝ) ^ (1 - η) := by ring

/-! ## Assembly -/

/-- Monotonicity bookkeeping: since `X ≥ 1`, a weaker exponent saving gives a
larger right-hand side. -/
lemma rpow_mono_exp {X : ℝ} (hX : 1 ≤ X) {η η' : ℝ} (h : η' ≤ η) :
    X ^ (1 - η) ≤ X ^ (1 - η') :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

/-- The assembly: `H1` (published `Λ`-twist estimate) and `H2` (elementary
prime-power removal) give the merged step `OMA.R_oeis_a177800_R1.H1`.
Bookkeeping: `η₁ = min η (1/4)`, final exponent `1 - η₁/2`, constant `C'/2`. -/
lemma assembly_core (hMMR : H1) (hpow : H2) : OMA.R_oeis_a177800_R1.H1 := by
  obtain ⟨η, hη, C, hC, hΛ⟩ := hMMR
  have hη₁pos : 0 < min η (1 / 4) := lt_min hη (by norm_num)
  have hη₁le : min η (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hη₁η : min η (1 / 4) ≤ η := min_le_left _ _
  have hΛ₁ : ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * ((-1 : ℂ) ^ (Nat.digits 2 n).sum) *
        Complex.exp (2 * Real.pi * Complex.I * β * n)‖
        ≤ C * (X : ℝ) ^ (1 - min η (1 / 4)) := by
    intro X β hX
    refine (hΛ X β hX).trans ?_
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (by norm_num) hX
    exact mul_le_mul_of_nonneg_left (rpow_mono_exp hX1 hη₁η) hC.le
  obtain ⟨C', hC', hprime⟩ := unweighting (min η (1 / 4)) C hη₁pos hC hη₁le hpow hΛ₁
  obtain ⟨C'', hC'', hbridge⟩ := bridge C' (min η (1 / 4) / 2) (by positivity) hC' hprime
  exact ⟨min η (1 / 4) / 2, by positivity, C'', hC'', hbridge⟩

/-- **The reduction**: the published `Λ`-twist estimate and the elementary
prime-power removal give the merged step `R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a177800_R1.H1 :=
  fun h1 h2 => assembly_core h1 h2

end OMA.R_oeis_a177800_R1_H1_R2
