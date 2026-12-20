import OMAStatements.S_arxiv_2208_13356

-- Credit: @dynamicwebpaige

/-!
# Reduction of the Flint-Hills Series Convergence Conjecture

Reduction of `OMA.S_arxiv_2208_13356.main` (Flint-Hills series, arXiv:2208.13356)
via Alekseyev's 2011 criterion connecting convergence of
`∑ n, 1 / (n ^ 3 * sin(n) ^ 2)` to the irrationality measure `μ(π) < 5 / 2`.

Unconditional foundational lemmas established here:
* `abs_sin_add_int_mul_pi`: invariance of `|Real.sin x|` under integer shifts by `π`.
* `sin_nat_ne_zero`: `Real.sin n ≠ 0` for all positive integers `n` (via `irrational_pi`).
* `abs_sin_ge_of_abs_sub_le`: Jordan-type lower bound
  `(2 / π) * |n - k * π| ≤ |sin n|` whenever `|n - k * π| ≤ π / 2`.
* `term_nonneg`: nonnegativity of each Flint-Hills summand.
* `term_le_of_abs_sub_le`: upper bound on each summand from a lower bound on `|n - k * π|`.

The problem is split into two hypotheses:
* `H1`: Alekseyev's theorem: an irrationality measure exponent `μ ∈ [2, 5 / 2)` for `π`
  implies summability of the Flint-Hills series.
* `H2`: Existence of an irrationality measure bound `μ(π) < 5 / 2`.
-/

namespace OMA.R_arxiv_2208_13356_R1

/-- Alekseyev's criterion: an irrationality measure bound `μ(π) < 5 / 2` implies
convergence of the Flint-Hills series `∑ n, 1 / (n ^ 3 * sin(n) ^ 2)`. -/
def H1 : Prop :=
  ∀ (μ C : ℝ), 2 ≤ μ → μ < 5 / 2 → 0 < C →
    (∀ (p q : ℕ), 0 < q → C / (q : ℝ) ^ μ ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) →
    Summable (fun n : ℕ => 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2))

/-- Existence of an irrationality measure exponent `μ < 5 / 2` for `π`. -/
def H2 : Prop :=
  ∃ (μ C : ℝ), 2 ≤ μ ∧ μ < 5 / 2 ∧ 0 < C ∧
    ∀ (p q : ℕ), 0 < q → C / (q : ℝ) ^ μ ≤ |Real.pi - (p : ℝ) / (q : ℝ)|

/-- Adding an integer multiple of `π` preserves `|Real.sin x|`. -/
lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + (k : ℝ) * Real.pi)| = |Real.sin x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have h : x + ((n : ℝ) + 1) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi := by ring
    rw [h, Real.sin_add_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h : x + (-(n : ℝ) - 1) * Real.pi = (x + (-(n : ℝ)) * Real.pi) - Real.pi := by ring
    rw [h, Real.sin_sub_pi, abs_neg, ih]

/-- For every positive integer `n`, `Real.sin n ≠ 0` because `π` is irrational. -/
lemma sin_nat_ne_zero : ∀ n : ℕ, 0 < n → Real.sin (n : ℝ) ≠ 0 := by
  intro n hn hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hk
    exact hn0 hk.symm
  have hpi : (((n : ℚ) / (k : ℚ) : ℚ) : ℝ) = Real.pi := by
    push_cast
    rw [div_eq_iff hk0]
    linarith
  exact irrational_pi ⟨(n : ℚ) / (k : ℚ), hpi⟩

/-- Jordan-type lower bound on `|Real.sin n|` from the distance to the nearest integer
multiple of `π`. -/
lemma abs_sin_ge_of_abs_sub_le :
    ∀ (n : ℕ) (k : ℤ), |(n : ℝ) - (k : ℝ) * Real.pi| ≤ Real.pi / 2 →
      (2 / Real.pi) * |(n : ℝ) - (k : ℝ) * Real.pi| ≤ |Real.sin (n : ℝ)| := by
  intro n k hle
  set x : ℝ := (n : ℝ) - (k : ℝ) * Real.pi
  have hsin_eq : |Real.sin (n : ℝ)| = |Real.sin x| := by
    have hn : (n : ℝ) = x + (k : ℝ) * Real.pi := by
      dsimp [x]
      ring
    rw [hn, abs_sin_add_int_mul_pi]
  rw [hsin_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hle ⊢
    exact (Real.mul_le_sin hx hle).trans (le_abs_self _)
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx] at hle ⊢
    calc
      (2 / Real.pi) * (-x) ≤ Real.sin (-x) := Real.mul_le_sin hnx hle
      _ = -Real.sin x := Real.sin_neg x
      _ ≤ |Real.sin x| := neg_le_abs _

/-- Every term of the Flint-Hills series is nonnegative. -/
lemma term_nonneg : ∀ n : ℕ, 0 ≤ 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2) := by
  intro n
  positivity

/-- Upper bound on a Flint-Hills summand given a positive lower bound on `|n - k * π|`. -/
lemma term_le_of_abs_sub_le {n : ℕ} {k : ℤ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hlo : δ ≤ |(n : ℝ) - (k : ℝ) * Real.pi|)
    (hhi : |(n : ℝ) - (k : ℝ) * Real.pi| ≤ Real.pi / 2) :
    1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2) ≤
      (Real.pi ^ 2 / 4) / (((n : ℝ) ^ 3) * δ ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_ge : (2 / Real.pi) * δ ≤ |Real.sin (n : ℝ)| := by
    calc
      (2 / Real.pi) * δ ≤ (2 / Real.pi) * |(n : ℝ) - (k : ℝ) * Real.pi| := by
        exact mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ |Real.sin (n : ℝ)| := abs_sin_ge_of_abs_sub_le n k hhi
  have hsin_sq : ((2 / Real.pi) * δ) ^ 2 ≤ (Real.sin (n : ℝ)) ^ 2 := by
    have h1 : ((2 / Real.pi) * δ) ^ 2 ≤ |Real.sin (n : ℝ)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    simpa [sq_abs] using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < ((n : ℝ) ^ 3) * ((2 / Real.pi) * δ) ^ 2 := by positivity
  have hden_le : ((n : ℝ) ^ 3) * ((2 / Real.pi) * δ) ^ 2 ≤
      ((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsin_sq (by positivity)
  calc
    1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2)
        ≤ 1 / (((n : ℝ) ^ 3) * ((2 / Real.pi) * δ) ^ 2) :=
      one_div_le_one_div_of_le hden_pos hden_le
    _ = (Real.pi ^ 2 / 4) / (((n : ℝ) ^ 3) * δ ^ 2) := by
      field_simp [hpi.ne', hδ.ne', hn_pos.ne']
      ring

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_13356.main := by
  intro h1 h2
  obtain ⟨μ, C, hμ2, hμ5, hC, hbound⟩ := h2
  exact h1 μ C hμ2 hμ5 hC hbound

end OMA.R_arxiv_2208_13356_R1
