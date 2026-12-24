import Mathlib

/-!
# Deforming isometric embeddings in low codimension

Source: https://mathoverflow.net/questions/100804

Let `F : R^n -> R^N` be a global real-analytic embedding with induced metric
`g_F = dF . dF`, in low codimension `n < N < n(n+3)/2`, that is free in the
low-codimension sense: at every point `x in R^n`, the first and second partial
derivatives `dF/dx_i(x)` and `d^2 F / dx_i dx_j (x)` span a subspace of the
largest possible dimension `N` (all of `R^N`).

The question asks when Nash's isometric deformation theorem extends to low
codimension `N < n(n+3)/2`, or for examples where it fails. We state the
existence of a low-codimension free global real-analytic embedding `F` such
that for every regularity order `k >= 3` (the standard Nash regularity range)
and every `eps > 0`, there is a compactly supported smooth symmetric
`(2,0)`-tensor `h` on `R^n` whose `C^k` norm is at most `eps` and for which
`g_F + h` is everywhere positive definite, yet the isometric deformation
equation `g_{F+V} = g_F + h` admits no global `C^k` solution `V : R^n -> R^N`.
-/

namespace OMA.S_mo_100804

open scoped ContDiff

/-- Euclidean space `R^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `i`-th standard basis vector in `R^n`. -/
noncomputable def stdBasis (n : ℕ) (i : Fin n) : E n :=
  EuclideanSpace.single i (1 : ℝ)

/-- First partial derivative `dF/dx_i` at `x`. -/
noncomputable def partialDeriv {n N : ℕ} (F : E n → E N) (i : Fin n) (x : E n) : E N :=
  fderiv ℝ F x (stdBasis n i)

/-- Second partial derivative `d^2 F / dx_i dx_j` at `x`. -/
noncomputable def secondPartialDeriv {n N : ℕ} (F : E n → E N) (i j : Fin n) (x : E n) : E N :=
  fderiv ℝ (partialDeriv F j) x (stdBasis n i)

/-- Induced Riemannian metric `g_F = dF . dF` in standard coordinates on `R^n`. -/
noncomputable def inducedMetric {n N : ℕ} (F : E n → E N) (x : E n) (i j : Fin n) : ℝ :=
  inner ℝ (partialDeriv F i x) (partialDeriv F j x)

/-- Symmetry of a `(2,0)`-tensor at a point. -/
def IsSymmTensor {n : ℕ} (g : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, g i j = g j i

/-- Positive definiteness of a symmetric `(2,0)`-tensor at a point. -/
def IsPosDefTensor {n : ℕ} (g : Fin n → Fin n → ℝ) : Prop :=
  IsSymmTensor g ∧
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, v i * g i j * v j

/-- Freeness in low codimension `N < n(n+3)/2`: the first and second partial
derivatives span the entire ambient space `R^N` at every point. -/
def IsFreeLowCodim {n N : ℕ} (F : E n → E N) : Prop :=
  ∀ x : E n,
    Submodule.span ℝ
      (Set.range (fun i : Fin n => partialDeriv F i x) ∪
        Set.range (fun p : Fin n × Fin n => secondPartialDeriv F p.1 p.2 x)) = ⊤

/-- A free global real-analytic embedding `F : R^n -> R^N` in low codimension. -/
def IsFreeGlobalAnalyticEmbedding {n N : ℕ} (F : E n → E N) : Prop :=
  AnalyticOnNhd ℝ F Set.univ ∧
  Topology.IsClosedEmbedding F ∧
  (∀ x : E n, Function.Injective (fderiv ℝ F x)) ∧
  IsFreeLowCodim F

theorem main :
    ∃ (n N : ℕ), n < N ∧ N < n * (n + 3) / 2 ∧
      ∃ F : E n → E N,
        IsFreeGlobalAnalyticEmbedding F ∧
        ∀ (k : ℕ), 3 ≤ k → ∀ ε : ℝ, 0 < ε →
          ∃ h : E n → (Fin n → Fin n → ℝ),
            ContDiff ℝ ∞ h ∧
            HasCompactSupport h ∧
            (∀ x : E n, IsSymmTensor (h x)) ∧
            (∀ x : E n, IsPosDefTensor (fun i j => inducedMetric F x i j + h x i j)) ∧
            (∀ m : ℕ, m ≤ k → ∀ x : E n, ‖iteratedFDeriv ℝ m h x‖ ≤ ε) ∧
            ¬ ∃ V : E n → E N,
                ContDiff ℝ k V ∧
                ∀ (x : E n) (i j : Fin n),
                  inducedMetric (fun y => F y + V y) x i j =
                    inducedMetric F x i j + h x i j := by
  sorry

end OMA.S_mo_100804
