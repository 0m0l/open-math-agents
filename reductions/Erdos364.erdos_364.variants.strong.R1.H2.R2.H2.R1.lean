-- Credit: @MBimrose
-- Builds on reductions/Erdos364.erdos_364.variants.strong.R1.H2.R2.lean (lefttosolve main).
import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H2_R2
import Mathlib

/-!
Reduction of the no-square arithmetic-progression step `R1.H2.R2.H2` for Erdős 364 (strong form).

`R1.H2.R2.H2` asks for a power gap `a ^ e < c - a` for every three-term arithmetic progression
`a, b, c` of powerful numbers, all three terms non-squares. The reduction removes two things.

First, a progression whose common difference `d = b - a` exceeds `sqrt a` already has the gap:
`c - a = 2 * d > 2 * sqrt a >= a ^ (1/2) >= a ^ e` for every `e <= 1/2`. So only the thin regime
`d ^ 2 <= a` survives, where the three powerful numbers crowd into an interval of length
`2 * sqrt a`. The whole wide-difference case is proved outright below.

Second, the thin regime is split by the 2-adic shape of the middle term. A powerful number that is
even is divisible by four, so the middle term of the progression is either odd or divisible by
four; the file proves this classification (`four_dvd_of_even_powerful`) and the dispatch in `main`
uses it, so the two hypotheses exhaust what is left. (That at most one of the three terms of a
thin progression can be a square is proved separately in
reductions/Erdos364.erdos_364.variants.strong.R1.H2.R3.lean, which does not need the no-square
hypothesis.)

CREDIT: the square-root comparison for a common difference above `sqrt a` is the same as in
Alewawa, PR 8658 (reductions/Erdos364.erdos_364.variants.strong.R1.H1.R1.lean) and dk8827,
PR 4717 (reductions/Erdos364.erdos_364.variants.strong.R1.H2.R2.lean). The 2-adic analysis
follows Beckon, On consecutive triples of powerful numbers.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H2_R2_H2_R1

/-- A prime dividing a powerful number does so squared. -/
private theorem prime_sq_dvd {n p : ℕ} (hn : n.Powerful) (hp : p.Prime) (hd : p ∣ n) :
    p ^ 2 ∣ n := by
  by_cases hz : n = 0
  · simp [hz]
  · exact hn p (Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩)

/-- A powerful number that is even is divisible by four. -/
private theorem four_dvd_of_even_powerful {n : ℕ} (hn : n.Powerful) (he : n % 2 = 0) :
    4 ∣ n := by
  have h := prime_sq_dvd hn Nat.prime_two (Nat.dvd_of_mod_eq_zero he)
  simpa using h

/-- The thin regime `(b - a) ^ 2 <= a` with an odd middle term, all terms non-squares. -/
def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ, ∀ a b c : ℕ, N ≤ a → a < b → b < c →
    a.Powerful → b.Powerful → c.Powerful → a + c = 2 * b →
    ¬ IsSquare a → ¬ IsSquare b → ¬ IsSquare c →
    (b - a) ^ 2 ≤ a → b % 2 = 1 →
    (a : ℝ)^e < (c : ℝ) - (a : ℝ)

/-- The thin regime `(b - a) ^ 2 <= a` with the middle term divisible by four. -/
def H2 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ, ∀ a b c : ℕ, N ≤ a → a < b → b < c →
    a.Powerful → b.Powerful → c.Powerful → a + c = 2 * b →
    ¬ IsSquare a → ¬ IsSquare b → ¬ IsSquare c →
    (b - a) ^ 2 ≤ a → 4 ∣ b →
    (a : ℝ)^e < (c : ℝ) - (a : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨e1, he1, N1, h1⟩ := h1
  obtain ⟨e2, he2, N2, h2⟩ := h2
  refine ⟨min (min e1 e2) (1 / 2 : ℝ), lt_min (lt_min he1 he2) (by norm_num),
    max 1 (max N1 N2), ?_⟩
  intro a b c ha hab hbc hpa hpb hpc hAP hna hnb hnc
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (show 1 ≤ a from (le_max_left 1 _).trans ha)
  have hN1 : N1 ≤ a := (le_max_left N1 N2).trans ((le_max_right 1 _).trans ha)
  have hN2 : N2 ≤ a := (le_max_right N1 N2).trans ((le_max_right 1 _).trans ha)
  have hmin1 : min (min e1 e2) (1 / 2 : ℝ) ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
  have hmin2 : min (min e1 e2) (1 / 2 : ℝ) ≤ e2 := (min_le_left _ _).trans (min_le_right _ _)
  set d := b - a with hd
  have hdpos : 0 < d := by omega
  have hc : c = a + 2 * d := by omega
  have hccast : (c : ℝ) - (a : ℝ) = 2 * (d : ℝ) := by
    rw [hc]
    push_cast
    ring
  by_cases hthin : d ^ 2 ≤ a
  · have hgap1 : (a : ℝ)^(min (min e1 e2) (1 / 2 : ℝ)) ≤ (a : ℝ)^e1 :=
      Real.rpow_le_rpow_of_exponent_le ha1 hmin1
    have hgap2 : (a : ℝ)^(min (min e1 e2) (1 / 2 : ℝ)) ≤ (a : ℝ)^e2 :=
      Real.rpow_le_rpow_of_exponent_le ha1 hmin2
    by_cases hbo : b % 2 = 1
    · exact hgap1.trans_lt
        (h1 a b c hN1 hab hbc hpa hpb hpc hAP hna hnb hnc hthin hbo)
    · have hbe : b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · exact h
        · exact absurd h hbo
      have h4b : 4 ∣ b := four_dvd_of_even_powerful hpb hbe
      exact hgap2.trans_lt
        (h2 a b c hN2 hab hbc hpa hpb hpc hAP hna hnb hnc hthin h4b)
  · have hdgt : (a : ℝ) < (d : ℝ)^2 := by
      have : a < d ^ 2 := Nat.lt_of_not_le hthin
      exact_mod_cast this
    have hsqrt : Real.sqrt (a : ℝ) < (d : ℝ) :=
      (Real.sqrt_lt' (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hdpos)).mpr hdgt
    have hrpow : (a : ℝ)^(min (min e1 e2) (1 / 2 : ℝ)) ≤ Real.sqrt (a : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (min_le_right _ _)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
    rw [hccast]
    linarith

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H2_R2_H2_R1
