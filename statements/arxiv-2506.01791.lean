import Mathlib

/-!
Rotaru, Patrinos and Glineur, Conjecture 1, equations (9)–(11)
(https://arxiv.org/abs/2506.01791). The subgradient inequality includes the
curvature correction, as follows from the definition by shifting the
function by a quadratic. The displayed finite sum for `Eₖ` is evaluated
also at the negative arguments used by the conjecture.
-/

open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2506_01791

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def curvature (f : E → ℝ) (μ : ℝ) (L : WithTop ℝ) : Prop :=
  LowerSemicontinuous f ∧
  ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * ‖x‖ ^ 2) ∧
  ∀ l : ℝ, L = l → ConvexOn ℝ Set.univ (fun x => l / 2 * ‖x‖ ^ 2 - f x)

def subgradient (f : E → ℝ) (μ : ℝ) (x g : E) : Prop :=
  ∀ y, f x + ⟪g, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

def assumptions (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (L₁ L₂ : WithTop ℝ) : Prop :=
  0 ≤ μ₁ ∧ (μ₁ : WithTop ℝ) < L₁ ∧ (μ₂ : WithTop ℝ) < L₂ ∧
  curvature f₁ μ₁ L₁ ∧ curvature f₂ μ₂ L₂ ∧
  (∃ x g, subgradient f₁ μ₁ x g) ∧
  (∀ x, (∃ g, subgradient f₁ μ₁ x g) → ∃ g, subgradient f₂ μ₂ x g) ∧
  (∀ g, (∃ x, subgradient f₂ μ₂ x g) → ∃ x, subgradient f₁ μ₁ x g) ∧
  BddBelow (Set.range (f₁ - f₂))

def dca {N : ℕ} (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (x : Fin (N + 2) → E) : Prop :=
  (∃ g, subgradient f₁ μ₁ (x 0) g) ∧
  ∀ k : Fin (N + 1), ∃ g,
    subgradient f₂ μ₂ (x k.castSucc) g ∧ subgradient f₁ μ₁ (x k.succ) g

noncomputable def bestStep {N : ℕ} (x : Fin (N + 2) → E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (N + 1) =>
    ‖x k.castSucc - x k.succ‖ ^ 2)

noncomputable def geom (k : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * k), (z ^ (j + 1))⁻¹

-- At a zero ratio the geometric sum has limit +∞ for N ≥ 1.
noncomputable def minGeom (N : ℕ) (a b : ℝ) : ℝ :=
  if a = 0 then geom N b else if b = 0 then geom N a else min (geom N a) (geom N b)

noncomputable def rate (N : ℕ) (η ρ : ℝ) : ℝ :=
  (1 + η) * (1 + ρ) / (η + ρ) * N +
    (1 - η) * (1 - ρ) / (η - ρ) *
      ∑ k ∈ Finset.range (N + 1), max 0 (geom k η - geom k ρ)

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (L₁ L₂ : WithTop ℝ)
    {N : ℕ} (x : Fin (N + 2) → E),
    1 ≤ N → 0 < μ₁ + μ₂ → assumptions f₁ f₂ μ₁ μ₂ L₁ L₂ → dca f₁ f₂ μ₁ μ₂ x →
    let F := f₁ - f₂
    let gap := F (x 0) - F (x (Fin.last (N + 1)))
    (∀ l : ℝ, L₂ = l → μ₂ < 0 → 0 < μ₁ → μ₁ < l →
      μ₁ / 2 * bestStep x ≤ gap /
        (1 + μ₂ / μ₁ + min (rate N (l / μ₁) (μ₂ / μ₁)) (geom N (μ₂ / μ₁)))) ∧
    (∀ l : ℝ, L₂ = l → l ≤ μ₁ → 0 < μ₁ →
      μ₁ / 2 * bestStep x ≤ gap /
        (1 + μ₂ / μ₁ + minGeom N (l / μ₁) (μ₂ / μ₁))) ∧
    (∀ l : ℝ, L₁ = l → l ≤ μ₂ →
      μ₂ / 2 * bestStep x ≤ gap /
        (1 + μ₁ / μ₂ + minGeom N (l / μ₂) (μ₁ / μ₂))) := by
  sorry

end OMA.S_arxiv_2506_01791
