import OMAReductions.R_OeisA145355_conjecture_R1
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Lower square gaps via rational approximation

Extract the square of the half-factorial and split lower approximants by their
reduced denominators.
-/

-- Reduction OeisA145355.conjecture.R1.H1.R1 of step OeisA145355.conjecture.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA145355_conjecture_R1_H1_R1

private def factorialScale (n : ℕ) : ℕ := (n / 2).factorial

private noncomputable def normalizedRoot (n : ℕ) : ℝ :=
  Real.sqrt ((n.factorial / factorialScale n ^ 2 : ℕ) : ℝ)

/-- A uniform gap for lower continued-fraction convergents with small denominators
that divide the half-factorial. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, 2 ≤ n → ∀ j : ℕ,
      let a := factorialScale n
      let x := normalizedRoot n
      let q := x.convergent j
      q.den ∣ a → q.den ^ 2 ≤ a → (q : ℝ) < x →
        ε ≤ (a : ℝ) * (x - (q : ℝ))

/-- A uniform gap for large reduced denominators dividing the half-factorial,
within half a unit of the root on the original scale. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, 2 ≤ n → ∀ q : ℚ,
      let a := factorialScale n
      let x := normalizedRoot n
      q.den ∣ a → a < q.den ^ 2 →
        (q : ℝ) < x → (a : ℝ) * (x - (q : ℝ)) < 1 / 2 →
          ε ≤ (a : ℝ) * (x - (q : ℝ))

private theorem scaledRoot_sq (n : ℕ) :
    ((factorialScale n : ℝ) * normalizedRoot n) ^ 2 = (n.factorial : ℝ) := by
  have hd : factorialScale n ^ 2 ∣ n.factorial := by
    rw [pow_two, factorialScale]
    exact (Nat.factorial_mul_factorial_dvd_factorial_add (n / 2) (n / 2)).trans
      (Nat.factorial_dvd_factorial (by omega))
  calc
    ((factorialScale n : ℝ) * normalizedRoot n) ^ 2 =
        ((n.factorial / factorialScale n ^ 2 : ℕ) : ℝ) * (factorialScale n : ℝ) ^ 2 := by
      rw [mul_pow, normalizedRoot, Real.sq_sqrt (by positivity), mul_comm]
    _ = (n.factorial : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd

theorem main : H1 → H2 → OMA.R_OeisA145355_conjecture_R1.H1 := by
  rintro ⟨ε₁, hε₁, small⟩ ⟨ε₂, hε₂, large⟩
  let ε := min (1 / 2 : ℝ) (min ε₁ ε₂)
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hε₁ hε₂)
  obtain ⟨L, hL⟩ := exists_nat_ge (1 / ε)
  have hLε : 1 ≤ (L : ℝ) * ε := (div_le_iff₀ hε).mp hL
  refine ⟨L, ?_⟩
  intro n hn r hr
  by_cases hrpos : 0 < r
  · let a := factorialScale n
    let x := normalizedRoot n
    let q : ℚ := Rat.divInt r (a : ℤ)
    have ha : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hq : (q : ℝ) = (r : ℝ) / (a : ℝ) := by
      simp [q, Rat.divInt_eq_div, Rat.cast_div]
    have hden : q.den ∣ a := Int.natCast_dvd_natCast.mp (Rat.den_dvd r (a : ℤ))
    have hsq : ((a : ℝ) * x) ^ 2 = (n.factorial : ℝ) := scaledRoot_sq n
    have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
    have hrSq : (r : ℝ) ^ 2 < (n.factorial : ℝ) := by exact_mod_cast hr
    have hrx : (r : ℝ) < (a : ℝ) * x := by
      apply (sq_lt_sq₀ hrR.le (mul_nonneg ha.le hx)).mp
      rwa [hsq]
    have hqx : (q : ℝ) < x := by
      rw [hq, div_lt_iff₀ ha, mul_comm]
      exact hrx
    let δ := (a : ℝ) * (x - (q : ℝ))
    have hεδ : ε ≤ δ := by
      by_cases hnear : δ < 1 / 2
      · by_cases hd : q.den ^ 2 ≤ a
        · have hdR : (q.den : ℝ) ^ 2 ≤ a := by exact_mod_cast hd
          have hdpos : (0 : ℝ) < 2 * (q.den : ℝ) ^ 2 := by
            have := q.den_pos
            positivity
          have happ : |x - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
            rw [abs_of_pos (sub_pos.mpr hqx), lt_div_iff₀ hdpos]
            have hmul : (q.den : ℝ) ^ 2 * (x - (q : ℝ)) ≤ δ :=
              mul_le_mul_of_nonneg_right hdR (sub_nonneg.mpr hqx.le)
            calc
              (x - (q : ℝ)) * (2 * (q.den : ℝ) ^ 2) =
                  2 * ((q.den : ℝ) ^ 2 * (x - (q : ℝ))) := by ring
              _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hmul (by norm_num)
              _ < 1 := by linarith only [hnear]
          obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent happ
          have hjGap : ε₁ ≤ δ := by
            change ε₁ ≤ (a : ℝ) * (x - (q : ℝ))
            rw [hj] at hden hd hqx ⊢
            exact small n hn j hden hd hqx
          exact (min_le_right _ _).trans ((min_le_left _ _).trans hjGap)
        · have hgap : ε₂ ≤ δ := large n hn q hden (lt_of_not_ge hd) hqx hnear
          exact (min_le_right _ _).trans ((min_le_right _ _).trans hgap)
      · exact (min_le_left _ _).trans (le_of_not_gt hnear)
    have hδeq : δ = (a : ℝ) * x - (r : ℝ) := by
      dsimp only [δ]
      rw [hq, mul_sub, mul_div_cancel₀ _ ha.ne']
    have hfactor : (n.factorial : ℝ) - (r : ℝ) ^ 2 =
        δ * ((a : ℝ) * x + (r : ℝ)) := by
      rw [hδeq, ← hsq]
      ring
    have hscaled : 1 ≤ (L : ℝ) * δ :=
      hLε.trans (mul_le_mul_of_nonneg_left hεδ (Nat.cast_nonneg L))
    have hbound : (r : ℝ) ≤ (L : ℝ) * ((n.factorial : ℝ) - (r : ℝ) ^ 2) := by
      have hsum : (0 : ℝ) ≤ (a : ℝ) * x + (r : ℝ) :=
        add_nonneg (mul_nonneg ha.le hx) hrR.le
      calc
        (r : ℝ) ≤ (a : ℝ) * x + (r : ℝ) := le_add_of_nonneg_left (mul_nonneg ha.le hx)
        _ ≤ ((L : ℝ) * δ) * ((a : ℝ) * x + (r : ℝ)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hscaled hsum
        _ = (L : ℝ) * ((n.factorial : ℝ) - (r : ℝ) ^ 2) := by rw [hfactor, mul_assoc]
    exact_mod_cast hbound
  · exact (le_of_not_gt hrpos).trans
      (mul_nonneg (Int.natCast_nonneg L) (sub_nonneg.mpr hr.le))

end OMA.R_OeisA145355_conjecture_R1_H1_R1
