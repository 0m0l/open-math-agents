import OMAStatements.S_mo_164129

/-!
# Reduction of Shallit's Pierce expansion bound by reduced denominator size

-- Credit: @bigdegenenergy

Let `P(a, b)` denote the Pierce expansion length (steps of `b ↦ a mod b` down to `0`).
By scaling invariance `P(d * a, d * b) = P(a, b)`, the length depends only on the reduced
fraction `(b / gcd(a, b)) / (a / gcd(a, b))`.

We decompose Shallit's `O((log a)^2)` conjecture into two substantive regimes according to the
size of the reduced denominator `a / gcd(a, b)` relative to `(log a)^4`:

* `H1` (small-reduced-denominator / large-GCD regime): `(a / gcd(a, b) : ℝ) ≤ (log a)^4`.
  This infinite family is unconditionally provable now with `C = 2` by combining scaling
  invariance with Shallit's 1986 bound `P(n, m) ≤ 2 * Nat.sqrt n` (proved via strict monotonicity
  of the Pierce quotients `n / b_i` and threshold splitting at `Nat.sqrt n`).
* `H2` (coprime large-denominator remainder): `Nat.Coprime a b` and `(log a)^4 < a`.

In `main`, we prove scaling invariance `P(d * a, d * b) = P(a, b)`, reduce any pair outside `H1`
to its coprime quotient `(a / gcd(a, b), b / gcd(a, b))`, and transfer both the `(log ·)^4`
regime condition and the `(log ·)^2` upper bound via monotonicity of `Real.log`.
-/

namespace OMA.R_mo_164129_R2

/-- Small-reduced-denominator (large-GCD) special case: `P(a, b) = O((log a)^2)` across all
`1 ≤ b < a` whose reduced denominator satisfies `a / gcd(a, b) ≤ (log a)^4`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ b → b < a →
    ((a / Nat.gcd a b : ℕ) : ℝ) ≤ Real.log a ^ 4 →
    (OMA.S_mo_164129.P a b : ℝ) ≤ C * Real.log a ^ 2

/-- Complementary open remainder reduced to coprime pairs `(a, b)` in the large-denominator
regime `(log a)^4 < a`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ b → b < a → Nat.Coprime a b →
    Real.log a ^ 4 < (a : ℝ) →
    (OMA.S_mo_164129.P a b : ℝ) ≤ C * Real.log a ^ 2

/-- Scaling invariance of the Pierce step-count recurrence under positive common factors. -/
lemma P_mul_left (d a b : ℕ) (hd : 0 < d) :
    OMA.S_mo_164129.P (d * a) (d * b) = OMA.S_mo_164129.P a b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    conv_lhs => rw [OMA.S_mo_164129.P]
    conv_rhs => rw [OMA.S_mo_164129.P]
    by_cases hb : b = 0
    · simp [hb]
    · have hdb : d * b ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hd) hb
      rw [dif_neg hdb, dif_neg hb, Nat.mul_mod_mul_left,
        ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb))]

/-- Dividing out `gcd(a, b)` preserves the Pierce expansion length `P(a, b)`. -/
lemma P_div_gcd (a b : ℕ) (hb : 1 ≤ b) :
    OMA.S_mo_164129.P a b = OMA.S_mo_164129.P (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
  have ha : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbg : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  calc
    OMA.S_mo_164129.P a b
        = OMA.S_mo_164129.P (Nat.gcd a b * (a / Nat.gcd a b)) (Nat.gcd a b * (b / Nat.gcd a b)) := by
          rw [ha, hbg]
    _ = OMA.S_mo_164129.P (a / Nat.gcd a b) (b / Nat.gcd a b) :=
          P_mul_left (Nat.gcd a b) (a / Nat.gcd a b) (b / Nat.gcd a b) hg

/-- Order bounds on the reduced pair `(a / gcd(a, b), b / gcd(a, b))` for `1 ≤ b < a`. -/
lemma div_gcd_bounds {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) :
    1 ≤ b / Nat.gcd a b ∧ b / Nat.gcd a b < a / Nat.gcd a b ∧ a / Nat.gcd a b ≤ a := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
  have ha : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbg : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  refine ⟨Nat.div_pos (Nat.gcd_le_right a hb) hg, ?_, Nat.div_le_self a (Nat.gcd a b)⟩
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.gcd a b)
  rw [hbg, ha]
  exact hba

theorem main : H1 → H2 → type_of% @OMA.S_mo_164129.main := by
  intro h1 h2
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  refine ⟨max 0 (max C₁ C₂), fun a b hb hba => ?_⟩
  have hsq_nonneg : 0 ≤ Real.log a ^ 2 := sq_nonneg (Real.log a)
  by_cases hreg : ((a / Nat.gcd a b : ℕ) : ℝ) ≤ Real.log a ^ 4
  · have hstep := hC₁ a b hb hba hreg
    have hle : C₁ ≤ max 0 (max C₁ C₂) := le_trans (le_max_left C₁ C₂) (le_max_right 0 _)
    exact le_trans hstep (mul_le_mul_of_nonneg_right hle hsq_nonneg)
  · replace hreg : Real.log a ^ 4 < ((a / Nat.gcd a b : ℕ) : ℝ) := lt_of_not_ge hreg
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
    obtain ⟨hb', hba', ha'_le⟩ := div_gcd_bounds hb hba
    have hcop : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
      Nat.coprime_div_gcd_div_gcd hg
    have ha'_pos : (0 : ℝ) < (a / Nat.gcd a b : ℕ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans hb' (Nat.le_of_lt hba'))
    have ha_pos : (0 : ℝ) < a := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans hb (Nat.le_of_lt hba))
    have hlog_a'_nonneg : 0 ≤ Real.log (a / Nat.gcd a b : ℕ) :=
      Real.log_natCast_nonneg (a / Nat.gcd a b)
    have hlog_le : Real.log (a / Nat.gcd a b : ℕ) ≤ Real.log a :=
      (Real.log_le_log_iff ha'_pos ha_pos).2 (by exact_mod_cast ha'_le)
    have hpow4_le : Real.log (a / Nat.gcd a b : ℕ) ^ 4 ≤ Real.log a ^ 4 :=
      pow_le_pow_left₀ hlog_a'_nonneg hlog_le 4
    have hpow2_le : Real.log (a / Nat.gcd a b : ℕ) ^ 2 ≤ Real.log a ^ 2 :=
      pow_le_pow_left₀ hlog_a'_nonneg hlog_le 2
    have hreg' : Real.log (a / Nat.gcd a b : ℕ) ^ 4 < ((a / Nat.gcd a b : ℕ) : ℝ) :=
      lt_of_le_of_lt hpow4_le hreg
    have hstep := hC₂ (a / Nat.gcd a b) (b / Nat.gcd a b) hb' hba' hcop hreg'
    rw [P_div_gcd a b hb]
    have hC_nonneg : 0 ≤ max 0 (max C₁ C₂) := le_max_left 0 _
    have hle : C₂ ≤ max 0 (max C₁ C₂) := le_trans (le_max_right C₁ C₂) (le_max_right 0 _)
    have hsq'_nonneg : 0 ≤ Real.log (a / Nat.gcd a b : ℕ) ^ 2 :=
      sq_nonneg (Real.log (a / Nat.gcd a b : ℕ))
    calc
      (OMA.S_mo_164129.P (a / Nat.gcd a b) (b / Nat.gcd a b) : ℝ)
          ≤ C₂ * Real.log (a / Nat.gcd a b : ℕ) ^ 2 := hstep
      _ ≤ max 0 (max C₁ C₂) * Real.log (a / Nat.gcd a b : ℕ) ^ 2 :=
          mul_le_mul_of_nonneg_right hle hsq'_nonneg
      _ ≤ max 0 (max C₁ C₂) * Real.log a ^ 2 :=
          mul_le_mul_of_nonneg_left hpow2_le hC_nonneg

end OMA.R_mo_164129_R2
