import OMAReductions.R_oeis_a177800_R1

/-!
# oeis-a177800, step R1.H1: the Martin–Mauduit–Rivat input isolated

`OMA.R_oeis_a177800_R1.H1` asks for a q-uniform power saving for the parity
(indicator of `Odious`) weighted additive twists of the primes. The published
proof (Martin–Mauduit–Rivat, Acta Arith. 165 (2014), Thm 1 and Remark 2) proves
it in two moves, and this file splits the step along exactly that line:

* `H1` — the **von Mangoldt** twist estimate, uniform in a real frequency,
  `|∑_{n ≤ X} Λ(n) t(n) e(βn)| ≪ X^{1-η}` where `t n = (-1)^{s_2(n)}`.
  This is the published theorem (not in Mathlib).
* `H2` — **unweighting**: partial summation (dyadic blocks) removes the `log`
  weight and turns it into the unweighted prime twist, losing `η/2`.

The two remaining elementary ingredients are proved here outright: the parity
identity `1_Odious - 1/2 = -t/2` and `stdAddChar (p*u) = exp(2πi (u.val/q) p)`.
-/

namespace OMA.R_oeis_a177800_R1_H1_R1

open Finset
open OMA.S_oeis_a177800
open scoped Classical
open ArithmeticFunction

/-- **H1** (published: Martin–Mauduit–Rivat 2014): a power saving for the
von Mangoldt-weighted Thue–Morse twist, uniform in the real frequency `β`. -/
def H1 : Prop := ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
  ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
    ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * ((-1 : ℂ) ^ (Nat.digits 2 n).sum) * Complex.exp (2 * Real.pi * Complex.I * β * n)‖
      ≤ C * (X : ℝ) ^ (1 - η)

/-- **H2** (unweighting): from a von Mangoldt-twist power saving, the same
estimate for the unweighted twist of the primes, with half the exponent. -/
def H2 : Prop := ∀ (η C : ℝ), 0 < η → 0 < C →
  (∀ (X : ℕ) (β : ℝ), 2 ≤ X →
    ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℝ) * ((-1 : ℂ) ^ (Nat.digits 2 n).sum) * Complex.exp (2 * Real.pi * Complex.I * β * n)‖
      ≤ C * (X : ℝ) ^ (1 - η)) →
  ∃ C' : ℝ, 0 < C' ∧ ∀ (X : ℕ) (β : ℝ), 2 ≤ X →
    ‖∑ p ∈ Nat.primesLE X, ((-1 : ℂ) ^ (Nat.digits 2 p).sum) * Complex.exp (2 * Real.pi * Complex.I * β * p)‖
      ≤ C' * (X : ℝ) ^ (1 - η / 2)

/-- The parity identity: on primes, `1_Odious - 1/2 = -t/2`. -/
theorem weight_eq {p : ℕ} (_hp : p.Prime) :
    ((if Odious p then (1 : ℂ) else 0) - 1 / 2) = -((-1 : ℂ) ^ (Nat.digits 2 p).sum) / 2 := by
  unfold Odious
  by_cases h : Odd (Nat.digits 2 p).sum
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg h, (Nat.not_odd_iff_even.mp h).neg_one_pow]; norm_num

/-- `stdAddChar` of a multiple is a real exponential: the additive character
of `p*u` is `exp(2πi (u.val/q) p)`. -/
theorem char_eq (q : ℕ) [NeZero q] (u : ZMod q) (p : ℕ) :
    ZMod.stdAddChar ((p : ZMod q) * u) =
      Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℝ) / q) * p) := by
  have hmul : (p : ZMod q) * u = p • u := by rw [nsmul_eq_mul]
  have hbase : ZMod.stdAddChar u = Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℝ) / q)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [hmul, AddChar.map_nsmul_eq_pow, hbase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Main reduction: the two hypotheses give the parent step `R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a177800_R1.H1 := by
  rintro ⟨η, hη, C, hC, hΛ⟩ hUW
  obtain ⟨C', hC', hprime⟩ := hUW η C hη hC hΛ
  refine ⟨η / 2, by positivity, C' / 2, by positivity, ?_⟩
  intro X q _ u hX
  have hterm : ∀ p ∈ Nat.primesLE X,
      ((if Odious p then (1 : ℂ) else 0) - 1 / 2) * ZMod.stdAddChar ((p : ZMod q) * u) =
        -(1 / 2) * (((-1 : ℂ) ^ (Nat.digits 2 p).sum) * Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℝ) / q) * p)) := by
    intro p hp
    rw [weight_eq (Nat.mem_primesLE.mp hp).2, char_eq]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, norm_mul, norm_neg]
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h1]
  calc (1 / 2) * ‖∑ p ∈ Nat.primesLE X, ((-1 : ℂ) ^ (Nat.digits 2 p).sum) * Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℝ) / q) * p)‖
      ≤ (1 / 2) * (C' * (X : ℝ) ^ (1 - η / 2)) := by
        gcongr
        simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hprime X ((u.val : ℝ) / q) hX
    _ = (C' / 2) * (X : ℝ) ^ (1 - η / 2) := by ring

end OMA.R_oeis_a177800_R1_H1_R1
