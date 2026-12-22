import FormalConjectures.ErdosProblems.«238»

/-!
# A regime split for Erdős Problem 238

The statement is monotone in both constants: a witness for `(c₁, c₂)` is a witness for any
smaller pair. In the formal statement `c₂` is a natural number and `c₁` a real. `H1` is `c₂ = 1`
(every gap between odd primes is at least `2`, so only a long initial block of odd primes below
`x` is needed). `H2` is the remaining regime `c₂ ≥ 2`, stated only for positive natural `c₁`,
which `good_mono` extends to all real `c₁`.
-/

namespace OMA.R_Erdos238_erdos_238_R3

open Filter Real

/-- Regime `c₂ = 1`, all positive real `c₁`. -/
def H1 : Prop := ∀ c₁ : ℝ, 0 < c₁ → ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
    c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
    ∧ ∀ i : Fin (k - 1), 1 < primeGap (m + i.1)

/-- Regime `c₂ ≥ 2`, positive natural-number constants only. -/
def H2 : Prop := ∀ c₁ c₂ : ℕ, 0 < c₁ → 2 ≤ c₂ → ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
    (c₁ : ℝ) * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
    ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1)

/-- Monotonicity of the conclusion in both constants. -/
lemma good_mono {a c₁ : ℝ} {b c₂ : ℕ}
    (h : ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
      a * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), b < primeGap (m + i.1))
    (h₁ : c₁ ≤ a) (h₂ : c₂ ≤ b) :
    ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
      c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1) := by
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨k, hk, f, m, hf, hg⟩ := hx
  refine ⟨k, lt_of_le_of_lt ?_ hk, f, m, hf, fun i => lt_of_le_of_lt h₂ (hg i)⟩
  exact mul_le_mul_of_nonneg_right h₁ (Real.log_nonneg hx1)

theorem main : H1 → H2 → type_of% @Erdos238.erdos_238 := by
  intro h₁ h₂ c₁ hc₁ c₂ hc₂
  by_cases h1 : c₂ = 1
  · subst h1
    exact h₁ c₁ hc₁
  · have hc₂' : 2 ≤ c₂ := by omega
    have hc₁' : 0 < ⌈c₁⌉₊ := Nat.ceil_pos.mpr hc₁
    exact good_mono (h₂ ⌈c₁⌉₊ c₂ hc₁' hc₂') (Nat.le_ceil c₁) le_rfl

end OMA.R_Erdos238_erdos_238_R3
