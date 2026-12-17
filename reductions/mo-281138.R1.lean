import OMAStatements.S_mo_281138

/-! The third question concerns a continuous limit of the raw value. Tightness
and persistent upper tails for its logarithm on one diverging scale rule out
every deterministic positive affine normalization. -/
namespace OMA.R_mo_281138_R1

open OMA.S_mo_281138 Filter
open scoped Topology

/-- Quantile obstruction for affine normalization of the raw value. -/
def H1 : Prop := ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
    (∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop,
      1-ε < cdf (fiber leaves n) value (Real.exp (B*u n))) →
    (∀ B : ℝ, 0<B → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop,
      cdf (fiber leaves n) value (Real.exp (B*u n)) ≤ 1-δ) →
    ¬ affineContinuous (fiber leaves) value

/-- The signed Catalan core gives a common logarithmic scale with an
unbounded limiting upper tail. In the written construction u(n)=n^alpha. -/
def H2 : Prop := ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
    (∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop,
      1-ε < cdf (fiber leaves n) value (Real.exp (B*u n))) ∧
    (∀ B : ℝ, 0<B → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop,
      cdf (fiber leaves n) value (Real.exp (B*u n)) ≤ 1-δ)

/-- Exponential mean value at fixed leaf count. -/
def H3 : Prop := ∃ K : ℝ, 0<K ∧
    Tendsto (fun n : ℕ => mean (fiber leaves n) value /
      (((Real.sqrt 2-1)/(3/Real.sqrt 5-1))^n)) atTop (𝓝 K)

/-- Mean and continuous limit of the leaf count at fixed arithmetic value. -/
def H4 : Prop := (∃ μ : ℝ,0<μ ∧
    Tendsto (fun n : ℕ => mean (fiber value n) leaves / n) atTop (𝓝 μ)) ∧
    affineContinuous (fiber value) leaves

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_281138.main := by
  rintro bridge ⟨u,ug,typical,tail⟩ meanValue ⟨meanSize,sizeLaw⟩
  exact ⟨meanValue,meanSize,bridge u ug typical tail,sizeLaw⟩

end OMA.R_mo_281138_R1
