import OMAStatements.S_arxiv_2402_02660

-- Reduction R1 of arxiv-2402.02660: Stirling-Ramanujan Transcendence Conjecture (Conjecture 1).
-- Unconditionally establishes via Euler's formula for even zeta values that transcendence of pi
-- implies transcendence of stirlingRamanujan (-(2 * k)) = zeta(2k) for every positive integer k.
-- Splits the conjecture into H1 (transcendence of pi, Lindemann 1882) and H2 (all remaining
-- integers: n >= 0, Euler-Mascheroni constant at n = -1, and odd zeta values at n = -(2k + 1)).
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2402_02660_R1

open Polynomial

private lemma stirlingRamanujan_neg_two_mul (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_arxiv_2402_02660.stirlingRamanujan (-(2 * (k : ℤ))) =
      (riemannZeta (2 * (k : ℂ))).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hneg : -(2 * ((m + 1 : ℕ) : ℤ)) = Int.negSucc (2 * m + 1) := by
    omega
  rw [hneg]
  change (riemannZeta (((2 * m : ℕ) : ℂ) + 2)).re = (riemannZeta (2 * ((m + 1 : ℕ) : ℂ))).re
  congr 2
  push_cast
  ring

private lemma exists_rat_mul_pi_pow_eq_stirlingRamanujan (k : ℕ) (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧
      OMA.S_arxiv_2402_02660.stirlingRamanujan (-(2 * (k : ℤ))) = (q : ℝ) * Real.pi ^ (2 * k) := by
  have hk0 : k ≠ 0 := by omega
  let q : ℚ :=
    (-1) ^ (k + 1) * (2 : ℚ) ^ (2 * k - 1) * _root_.bernoulli (2 * k) / ((2 * k).factorial : ℚ)
  have hzeta : (riemannZeta (2 * (k : ℂ))).re = (q : ℝ) * Real.pi ^ (2 * k) := by
    rw [show (2 * (k : ℂ)) = 2 * (k : ℕ) by rfl, riemannZeta_two_mul_nat hk0]
    have hcast :
        ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
            (_root_.bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
          (((q : ℝ) * Real.pi ^ (2 * k) : ℝ) : ℂ) := by
      simp only [q]
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  have hpos : (0 : ℝ) < (q : ℝ) * Real.pi ^ (2 * k) := by
    have hsum := hasSum_zeta_nat hk0
    have hterm_nonneg : ∀ n : ℕ, (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 * k) := fun n => by positivity
    have hone : (1 : ℝ) ≤
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
      have h1 := le_hasSum hsum 1 (fun n _ => hterm_nonneg n)
      simpa using h1
    have hqeq :
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) =
        (q : ℝ) * Real.pi ^ (2 * k) := by
      simp only [q]
      push_cast
      ring
    linarith
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, Rat.cast_zero, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨q, hq0, ?_⟩
  rw [stirlingRamanujan_neg_two_mul k hk, hzeta]

private lemma transcendental_stirlingRamanujan_neg_two_mul (hpi : Transcendental ℚ Real.pi)
    (k : ℕ) (hk : 1 ≤ k) :
    Transcendental ℚ (OMA.S_arxiv_2402_02660.stirlingRamanujan (-(2 * (k : ℤ)))) := by
  obtain ⟨q, hq0, heq⟩ := exists_rat_mul_pi_pow_eq_stirlingRamanujan k hk
  rw [heq]
  let f : Polynomial ℚ := C q * X ^ (2 * k)
  have hdeg : f.natDegree = 2 * k := by
    simp [f, hq0]
  have hdeg0 : f.natDegree ≠ 0 := by
    rw [hdeg]
    omega
  have hlead : f.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_ne_zero]
    intro hf0
    have := congrArg Polynomial.natDegree hf0
    simp [hdeg0] at this
  have hmem : f.leadingCoeff ∈ nonZeroDivisors ℚ :=
    mem_nonZeroDivisors_of_ne_zero hlead
  have htr : Transcendental ℚ (Polynomial.aeval Real.pi f) :=
    hpi.aeval f hdeg0 hmem
  simpa [f] using htr

def H1 : Prop :=
  Transcendental ℚ Real.pi

def H2 : Prop :=
  ∀ n : ℤ, (¬ ∃ k : ℕ, 1 ≤ k ∧ n = -(2 * (k : ℤ))) →
    Transcendental ℚ (OMA.S_arxiv_2402_02660.stirlingRamanujan n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2402_02660.main := by
  intro h1 h2 n
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ n = -(2 * (k : ℤ))
  · obtain ⟨k, hk, rfl⟩ := h
    exact transcendental_stirlingRamanujan_neg_two_mul h1 k hk
  · exact h2 n h

end OMA.R_arxiv_2402_02660_R1
