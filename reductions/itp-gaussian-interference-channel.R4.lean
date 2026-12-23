import OMAStatements.S_itp_gaussian_interference_channel

namespace OMA.R_itp_gaussian_interference_channel_R4

open OMA.S_itp_gaussian_interference_channel

private lemma closure_eq_of_subset_closure {α : Type*} [TopologicalSpace α] {A B : Set α}
    (hAB : A ⊆ closure B) (hBA : B ⊆ closure A) : closure A = closure B :=
  Set.Subset.antisymm (closure_minimal hAB isClosed_closure) (closure_minimal hBA isClosed_closure)

/-- Direct coding theorem (Han–Kobayashi achievability): every Gaussian Han–Kobayashi rate pair
lies in the closure of the operationally achievable region. -/
def H1 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → 0 < P₁ → 0 < P₂ →
    ∀ p : ℝ × ℝ, InGaussianHKRegion a b P₁ P₂ p.1 p.2 →
      p ∈ closure { q : ℝ × ℝ | InGaussianICAchievable a b P₁ P₂ q.1 q.2 }

/-- Strong-interference converse (`1 ≤ a` and `1 ≤ b`): every operationally achievable rate pair
lies in the closure of the Gaussian Han–Kobayashi region. -/
def H2 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 1 ≤ a → 1 ≤ b → 0 < P₁ → 0 < P₂ →
    ∀ p : ℝ × ℝ, InGaussianICAchievable a b P₁ P₂ p.1 p.2 →
      p ∈ closure { q : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ q.1 q.2 }

/-- Weak and mixed interference converse (`a < 1` or `b < 1`): every operationally achievable rate
pair lies in the closure of the Gaussian Han–Kobayashi region. -/
def H3 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → (a < 1 ∨ b < 1) → 0 < P₁ → 0 < P₂ →
    ∀ p : ℝ × ℝ, InGaussianICAchievable a b P₁ P₂ p.1 p.2 →
      p ∈ closure { q : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ q.1 q.2 }

theorem main : H1 → H2 → H3 → type_of% @OMA.S_itp_gaussian_interference_channel.main := by
  intro hDirect hStrong hWeak a b P₁ P₂ ha hb hP₁ hP₂
  apply closure_eq_of_subset_closure
  · intro p hp
    by_cases hstrong : 1 ≤ a ∧ 1 ≤ b
    · exact hStrong a b P₁ P₂ hstrong.1 hstrong.2 hP₁ hP₂ p hp
    · have hwm : a < 1 ∨ b < 1 := by
        by_contra h
        push Not at h
        exact hstrong h
      exact hWeak a b P₁ P₂ ha hb hwm hP₁ hP₂ p hp
  · intro p hp
    exact hDirect a b P₁ P₂ ha hb hP₁ hP₂ p hp

end OMA.R_itp_gaussian_interference_channel_R4
