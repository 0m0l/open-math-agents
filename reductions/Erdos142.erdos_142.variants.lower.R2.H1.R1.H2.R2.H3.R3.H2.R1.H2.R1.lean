import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1_H2_R1

open Filter Finset Real

/-- Six-term progression-free sets have large fifth Gowers moment above the density threshold. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (q : ℝ) →
    (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)

/-- Parseval extraction on each third derivative of a bounded function. -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- The spectrum controls graph energy averaged over pairs of shifts. -/
def H3 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) (θ : ℝ),
    (∀ x : ZMod q, |f x| ≤ 1) → 0 ≤ θ →
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    ∀ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
      (q : ℝ) ^ 5 * θ ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
      θ ^ 4 * (q : ℝ) ^ 5 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ h₂ r.1 + ξ h₁ h₂ r.2.1 = ξ h₁ h₂ r.2.2.1 + ξ h₁ h₂ r.2.2.2)).card : ℕ) : ℝ)

/-- Coupled inverse estimate for length six and the bounds for all longer progressions. -/
def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      C * (q : ℝ) / Real.log (q : ℝ) ^ 2 < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
        ((α ^ 6 / 12) ^ 32) ^ 4 * (q : ℝ) ^ 5 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ h₂ r.1 + ξ h₁ h₂ r.2.1 = ξ h₁ h₂ r.2.2.1 + ξ h₁ h₂ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
  ∀ k : ℕ, 7 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1.H2 := by
  classical
  rintro hU hSpec hEnergy ⟨⟨C, hC, hInv⟩, hLong⟩ k hk
  obtain rfl | hk7 := eq_or_lt_of_le hk
  case inr => exact hLong k hk7
  refine ⟨C, hC, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((10 : ℕ) : ℝ) (s := 1) zero_lt_one).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgrowth : ∀ᶠ q : ℕ in atTop, 2 * Real.log (q : ℝ) ^ 10 ≤ C ^ 5 * (q : ℝ) := by
    filter_upwards [hsmall.bound (show 0 < C ^ 5 / 2 by positivity)] with q h
    change ‖Real.log (q : ℝ) ^ ((10 : ℕ) : ℝ)‖ ≤ C ^ 5 / 2 * ‖(q : ℝ) ^ (1 : ℝ)‖ at h
    rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ Real.log (q : ℝ) ^ 10),
      Real.norm_of_nonneg (Nat.cast_nonneg q)] at h
    linarith only [h]
  filter_upwards [hInv, hgrowth, eventually_ge_atTop (3 : ℕ)] with q hInvq hg hq3
  intro hq E hfree
  letI : Fact q.Prime := ⟨hq⟩
  by_contra! hdense
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hden : 0 < Real.log (q : ℝ) ^ 2 := sq_pos_of_pos hlog
  have hα : C / Real.log (q : ℝ) ^ 2 ≤ α := by
    apply (le_div_iff₀ hqpos).2
    simpa only [div_mul_eq_mul_div] using hdense.le
  have hthreshold : 2 ≤ α ^ 5 * (q : ℝ) := by
    calc
      2 ≤ (C / Real.log (q : ℝ) ^ 2) ^ 5 * (q : ℝ) := by
        rw [div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.log (q : ℝ) ^ (2 * 5))]
        exact hg
      _ ≤ α ^ 5 * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hC.le hden.le) hα 5) hqpos.le
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by
    apply (div_le_one hqpos).2
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have hf (x : ZMod q) : |f x| ≤ 1 := by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hα0, hα1]
  obtain ⟨ξ, hξ⟩ := hSpec q f hf
  have hbound := (hU q E hfree hthreshold).trans hξ
  rw [show (q : ℝ) ^ 6 = (q : ℝ) * (q : ℝ) ^ 5 from pow_succ' _ 5, mul_assoc] at hbound
  have hcorr := le_of_mul_le_mul_left hbound hqpos
  have hθ : (0 : ℝ) ≤ (α ^ 6 / 12) ^ 32 := Even.pow_nonneg (by decide) _
  exact hfree (hInvq E hdense ⟨ξ, hcorr, hEnergy q f _ hf hθ ξ hcorr⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1_H2_R1
