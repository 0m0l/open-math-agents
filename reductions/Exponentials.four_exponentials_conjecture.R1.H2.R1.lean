import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1

-- Reduction Exponentials.four_exponentials_conjecture.R1.H2.R1 of step Exponentials.four_exponentials_conjecture.R1.H2
-- Credit: @csjune

/-!
# Torsion-Free Normalization and Gelfond-Schneider Decomposition for Four Exponentials

Decomposes the normalized Four Exponentials target `H2` into:
1. `H1`: Adjacent exponential torsion exclusion — for `w ≠ 0` and `α ∉ ℚ`, `exp w` and
   `exp (α * w)` cannot both be roots of unity, allowing symmetry `(w, α, β) ↦ (α * w, α⁻¹, β)`
   to make `exp w` multiplicatively torsion-free (`∀ n > 0, exp w ^ n ≠ 1`).
2. `H2`: The classical Gelfond-Schneider theorem (1934) in torsion-free exponential form,
   discharging all cases where `α`, `β`, or irrational `α * β` is algebraic over `ℚ`.
3. `H3`: The remaining open transcendental-ratio core with `exp w` algebraic and torsion-free,
   `α` and `β` both transcendental over `ℚ`, and `α * β` either transcendental over `ℚ` or rational.
-/

namespace OMA.R_Exponentials_four_exponentials_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ w α : ℂ, w ≠ 0 → (∀ q : ℚ, α ≠ (q : ℂ)) →
    (∃ n : ℕ, 0 < n ∧ Complex.exp w ^ n = 1) →
    ∀ m : ℕ, 0 < m → Complex.exp (α * w) ^ m ≠ 1

def H2 : Prop :=
  ∀ w γ : ℂ, w ≠ 0 → (∀ n : ℕ, 0 < n → Complex.exp w ^ n ≠ 1) →
    (∀ q : ℚ, γ ≠ (q : ℂ)) → IsAlgebraic ℚ γ → IsAlgebraic ℚ (Complex.exp w) →
    Transcendental ℚ (Complex.exp (γ * w))

def H3 : Prop :=
  ∀ w α β : ℂ, w ≠ 0 →
    (∀ n : ℕ, 0 < n → Complex.exp w ^ n ≠ 1) →
    IsAlgebraic ℚ (Complex.exp w) →
    Transcendental ℚ α → Transcendental ℚ β →
    (Transcendental ℚ (α * β) ∨ ∃ q : ℚ, α * β = (q : ℂ)) →
    Transcendental ℚ (Complex.exp (α * w)) ∨
      Transcendental ℚ (Complex.exp (β * w)) ∨
      Transcendental ℚ (Complex.exp (α * β * w))

lemma torsion_free_step (h2 : H2) (h3 : H3) {w α β : ℂ}
    (hw : w ≠ 0) (hw_tf : ∀ n : ℕ, 0 < n → Complex.exp w ^ n ≠ 1)
    (hα : ∀ q : ℚ, α ≠ (q : ℂ)) (hβ : ∀ q : ℚ, β ≠ (q : ℂ)) :
    Transcendental ℚ (Complex.exp w) ∨ Transcendental ℚ (Complex.exp (α * w)) ∨
      Transcendental ℚ (Complex.exp (β * w)) ∨ Transcendental ℚ (Complex.exp (α * β * w)) := by
  by_cases hew : Transcendental ℚ (Complex.exp w)
  · exact Or.inl hew
  · have hew_alg : IsAlgebraic ℚ (Complex.exp w) := Classical.not_not.mp hew
    by_cases hα_tr : Transcendental ℚ α
    · by_cases hβ_tr : Transcendental ℚ β
      · by_cases hab_q : ∃ q : ℚ, α * β = (q : ℂ)
        · exact Or.inr (h3 w α β hw hw_tf hew_alg hα_tr hβ_tr (Or.inr hab_q))
        · by_cases hab_tr : Transcendental ℚ (α * β)
          · exact Or.inr (h3 w α β hw hw_tf hew_alg hα_tr hβ_tr (Or.inl hab_tr))
          · have hab_not_q : ∀ q : ℚ, α * β ≠ (q : ℂ) := fun q hq => hab_q ⟨q, hq⟩
            have hab_alg : IsAlgebraic ℚ (α * β) := Classical.not_not.mp hab_tr
            exact Or.inr (Or.inr (Or.inr (h2 w (α * β) hw hw_tf hab_not_q hab_alg hew_alg)))
      · have hβ_alg : IsAlgebraic ℚ β := Classical.not_not.mp hβ_tr
        exact Or.inr (Or.inr (Or.inl (h2 w β hw hw_tf hβ hβ_alg hew_alg)))
    · have hα_alg : IsAlgebraic ℚ α := Classical.not_not.mp hα_tr
      exact Or.inr (Or.inl (h2 w α hw hw_tf hα hα_alg hew_alg))

theorem main : H1 → H2 → H3 → OMA.R_Exponentials_four_exponentials_conjecture_R1.H2 := by
  intro h1 h2 h3 w α β hw hα hβ
  by_cases hw_tor : ∃ n : ℕ, 0 < n ∧ Complex.exp w ^ n = 1
  · have hα0 : α ≠ 0 := by simpa using hα 0
    have hw' : α * w ≠ 0 := mul_ne_zero hα0 hw
    have hw'_tf : ∀ m : ℕ, 0 < m → Complex.exp (α * w) ^ m ≠ 1 := h1 w α hw hα hw_tor
    have hα_inv : ∀ q : ℚ, α⁻¹ ≠ (q : ℂ) := by
      intro q hq
      rcases eq_or_ne q 0 with rfl | hq0
      · exact inv_ne_zero hα0 (by simpa using hq)
      · apply hα q⁻¹
        calc α = (α⁻¹)⁻¹ := (inv_inv α).symm
          _ = (q : ℂ)⁻¹ := by rw [hq]
          _ = ((q⁻¹ : ℚ) : ℂ) := by push_cast; rfl
    have h_swapped := torsion_free_step h2 h3 hw' hw'_tf hα_inv hβ
    have e1 : α⁻¹ * (α * w) = w := inv_mul_cancel_left₀ hα0 w
    have e2 : β * (α * w) = α * β * w := by ring
    have e3 : α⁻¹ * β * (α * w) = β * w := by
      calc α⁻¹ * β * (α * w) = (α⁻¹ * α) * (β * w) := by ring
        _ = 1 * (β * w) := by rw [inv_mul_cancel₀ hα0]
        _ = β * w := one_mul (β * w)
    rw [e1, e2, e3] at h_swapped
    rcases h_swapped with hA | hW | hAB | hB
    · exact Or.inr (Or.inl hA)
    · exact Or.inl hW
    · exact Or.inr (Or.inr (Or.inr hAB))
    · exact Or.inr (Or.inr (Or.inl hB))
  · have hw_tf : ∀ n : ℕ, 0 < n → Complex.exp w ^ n ≠ 1 :=
      fun n hn h => hw_tor ⟨n, hn, h⟩
    exact torsion_free_step h2 h3 hw hw_tf hα hβ

end OMA.R_Exponentials_four_exponentials_conjecture_R1_H2_R1
