import Mathlib

/-!
# Downward basic construction of commuting square subfactor
Source: Keshab Bakshi, https://mathoverflow.net/questions/511823

Question (quoted): "Is the inclusion R_{-1} ⊂ R_0 again naturally realizable
as a commuting-square subfactor arising from a finite-dimensional commuting-square grid?"

We use the Jones corner description of the downward construction. In the
tower N ⊂ P ⊂ M = ⟨P,e_N⟩ take p ∈ P of trace t = [P:N]⁻¹. The predecessor
pair is pPp ⊂ pMp with normalized trace. Indeed if p is the downward Jones
projection, t⁻¹ᐟ² p e_N identifies the e_N corner with the p corner, carrying
N e_N to pMp and the predecessor times e_N to pPp. All projections of this
trace in P give isomorphic pairs. See V. F. R. Jones, Index for subfactors,
Invent. Math. 72 (1983), §3.1.

The given grid includes the first upward row, which the source explicitly
recalls is a commuting-square grid. A realization gives simultaneous unital
trace-preserving *-embeddings of the two algebraic row unions with 2-norm
dense images, i.e. the usual finite tracial inductive-limit presentation.
Credit: @mjkang-estrella (Codex)
-/

noncomputable section
open Filter Topology

namespace OMA.S_mo_511823

abbrev Alg (M : Type) [CStarAlgebra M] := StarSubalgebra ℂ M
abbrev Tr (M : Type) [CStarAlgebra M] := M →ₗ[ℂ] ℂ

variable {M : Type} [CStarAlgebra M]

def traceSq (τ : Tr M) (x : M) := (τ (star x * x)).re

def Proj (p : M) := star p = p ∧ p * p = p

/-- The normalized faithful trace, with the left regular representation contractive. -/
structure TraceState (τ : Tr M) : Prop where
  one : τ 1 = 1
  cyclic : ∀ x y, τ (x * y) = τ (y * x)
  realStar : ∀ x, τ (star x) = star (τ x)
  positive : ∀ x, 0 ≤ traceSq τ x
  faithful : ∀ x, traceSq τ x = 0 → x = 0
  opBound : ∀ x y, traceSq τ (x * y) ≤ ‖x‖ ^ 2 * traceSq τ y

/-- Weak convergence on bounded parts in the tracial representation. -/
def Weak (τ : Tr M) (x : ℕ → M) (y : M) :=
  ∀ a b, Tendsto (fun n ↦ τ (a * x n * b)) atTop (𝓝 (τ (a * y * b)))

/-- Finite diffuse factor in the tracial model. Weak compactness is on the
operator unit ball, tested by the trace. In the separable setting here one
can use sequences. The comparison clause is the projection comparison
characterization of a factor. -/
structure Factor (τ : Tr M) (A : Alg M) : Prop where
  compact : ∀ x : ℕ → M, (∀ n, x n ∈ A) → (∀ n, ‖x n‖ ≤ 1) →
    ∃ (y : M) (_ : y ∈ A) (s : ℕ → ℕ), StrictMono s ∧ Weak τ (x ∘ s) y
  comparison : ∀ p ∈ A, ∀ q ∈ A, Proj p → Proj q → τ p = τ q →
    ∃ u ∈ A, star u * u = p ∧ u * star u = q
  diffuse : ∀ t : ℝ, t ∈ Set.Icc 0 1 → ∃ p ∈ A, Proj p ∧ τ p = t

/-- In the finite tracial representation this is E_A(x) = y. -/
def Expect (τ : Tr M) (A : Alg M) (x y : M) :=
  y ∈ A ∧ ∀ z ∈ A, τ (z * x) = τ (z * y)

def ConnectedInclusion (A B : Alg M) :=
  ∀ x ∈ A, (∀ y ∈ B, x * y = y * x) → ∃ c : ℂ, x = c • (1 : M)

/-- A connected nondegenerate commuting square, by the product-span
and tracial conditional-expectation identities. -/
structure Square (τ : Tr M) (A B C D : Alg M) : Prop where
  ab : A ≤ B
  ac : A ≤ C
  bd : B ≤ D
  cd : C ≤ D
  edges : ConnectedInclusion A B ∧ ConnectedInclusion A C ∧
    ConnectedInclusion B D ∧ ConnectedInclusion C D
  span : ∀ x ∈ D, x ∈ Submodule.span ℂ {w | ∃ y ∈ B, ∃ z ∈ C, w = y * z}
  commutes : ∀ x ∈ B, ∃ y ∈ A, Expect τ C x y

/-- Markov basic construction recognized by its Jones projection. -/
structure Basic (τ : Tr M) (A B C : Alg M) (e : M) (t : ℝ) : Prop where
  ab : A ≤ B
  bc : B ≤ C
  mem : e ∈ C
  proj : Proj e
  commutes : ∀ a ∈ A, e * a = a * e
  expectation : ∀ x ∈ B, ∃ y, Expect τ A x y ∧ e * x * e = y * e
  markov : ∀ x ∈ B, τ (x * e) = t * τ x
  span : ∀ z ∈ C, z ∈ Submodule.span ℂ {w | ∃ x ∈ B, ∃ y ∈ B, w = x * e * y}

/-- Two successive rows, indexed horizontally. The horizontal Markov
parameter is strictly below one, as a stationary finite-dimensional
tower cannot have a diffuse II₁ limit. -/
structure Grid (τ : Tr M) (A B : ℕ → Alg M) : Prop where
  finite : ∀ j, Module.Finite ℂ (B j)
  square : ∀ j, Square τ (A j) (A (j+1)) (B j) (B (j+1))
  horizontal : ∃ (δ : ℝ) (e : ℕ → M), 0 < δ ∧ δ < 1 ∧
    (∀ j, Basic τ (A j) (A (j+1)) (A (j+2)) (e j) δ ∧
      Basic τ (B j) (B (j+1)) (B (j+2)) (e j) δ) ∧
    (∀ j, e j * e (j+1) * e j = (δ : ℂ) • e j)

def RowLimit (τ : Tr M) (A : ℕ → Alg M) (P : Alg M) :=
  (∀ j, A j ≤ P) ∧
  ∀ x ∈ P, ∀ ε : ℝ, 0 < ε → ∃ j, ∃ a ∈ A j, traceSq τ (x - a) < ε

/-- Simultaneous realization in the two corners, including density in each. -/
def Realized (τ : Tr M) (P : Alg M) (p : M) : Prop :=
  ∃ (D : Type) (_ : CStarAlgebra D) (σ : Tr D) (U V : ℕ → Alg D) (F : D → M),
    TraceState σ ∧ Grid σ U V ∧ F 1 = p ∧
    (∀ j, ∀ x ∈ V j, p * F x = F x ∧ F x * p = F x ∧
      τ (F x) = τ p * σ x ∧ F (star x) = star (F x) ∧
      (∀ c : ℂ, F (c • x) = c • F x) ∧
      ∀ y ∈ V j, F (x + y) = F x + F y ∧ F (x * y) = F x * F y) ∧
    (∀ j, ∀ x ∈ U j, F x ∈ P) ∧
    (∀ x ∈ P, ∀ ε : ℝ, 0 < ε → ∃ j, ∃ a ∈ U j, traceSq τ (p * x * p - F a) < ε) ∧
    (∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ j, ∃ a ∈ V j, traceSq τ (p * x * p - F a) < ε)

theorem main :
    ∀ (M : Type) [CStarAlgebra M] (τ : Tr M) (N P : Alg M)
      (A B C : ℕ → Alg M) (e : M) (t : ℝ),
    TraceState τ → Factor τ N → Factor τ P → Factor τ ⊤ →
    Grid τ A B → Grid τ B C →
    RowLimit τ A N → RowLimit τ B P → RowLimit τ C ⊤ →
    0 < t → (∀ j, Basic τ (A j) (B j) (C j) e t) →
    ∀ p ∈ P, Proj p → τ p = (t : ℂ) → Realized τ P p := by
  sorry

end OMA.S_mo_511823

end
