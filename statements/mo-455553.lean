import Mathlib

/-!
# Exactly when the second Chern integral is a curvature norm

Source: https://mathoverflow.net/questions/455553
Credit: @Cameron-Lyons

Use a unitary frame, the usual second Chern class, and complex component
norms. Write S for the complex scalar trace. With dμ = ω^n, the density
of 8π² n(n−1) c₂ ∧ ω^(n−2) relative to dμ is the contraction of
(tr Θ)² − tr(Θ ∧ Θ). We define it below by the wedge contraction
tr B tr C − tr(BC) of two (1,1)-forms, before simplifying it to norms.

The geometric assertion in the question is then ∫ C = c ∫ |Rm|²
with c = 8π². Using the real Riemannian tensor norm makes c = 32π².
Other conventions, including absorption of 8π², are covered by the
parameter c. The condition is an integral balance, with a dimension
obstruction. The examples use the actual constant unitary components
of Fubini–Study metrics and their products. A space form with parameter
a > 0 has Ricci tensor (n+1)a times its metric. Scaling the metric realizes
every such a. The product example is CP^13 × CP^1 in dimension 14.
-/

namespace OMA.S_mo_455553

open MeasureTheory
open scoped BigOperators Real ComplexConjugate

noncomputable section

abbrev Tensor (ι : Type) := ι → ι → ι → ι → ℂ

variable {ι : Type}

def kaehler (R : Tensor ι) : Prop :=
  ∀ i j k l, conj (R i j k l) = R j i l k ∧
    R i j k l = R i l k j ∧ R i j k l = R k j i l

def spaceForm (ι : Type) [DecidableEq ι] (a : ℝ) : Tensor ι :=
  fun i j k l => (if i = j ∧ k = l then (a:ℂ) else 0) +
    (if i = l ∧ k = j then (a:ℂ) else 0)

def product {κ : Type} (P : Tensor ι) (Q : Tensor κ) : Tensor (ι ⊕ κ)
  | .inl i, .inl j, .inl k, .inl l => P i j k l
  | .inr i, .inr j, .inr k, .inr l => Q i j k l
  | _, _, _, _ => 0

def example14 (t : ℝ) := product (spaceForm (Fin 13) (1/14)) (spaceForm (Fin 1) (t/2))

variable [Fintype ι]

def ric (R : Tensor ι) (i j : ι) := ∑ k, R i j k k
def scalar (R : Tensor ι) := (∑ i, ric R i i).re

def ricSq (R : Tensor ι) := ∑ i, ∑ j, Complex.normSq (ric R i j)
def rmSq (R : Tensor ι) := ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (R i j k l)

def wedge (P Q : ι → ι → ℂ) :=
  (∑ i, P i i) * (∑ i, Q i i) - ∑ i, ∑ j, P i j * Q j i

def chern (R : Tensor ι) : ℝ :=
  (wedge (ric R) (ric R) - ∑ i, ∑ j, wedge (R i j) (R j i)).re

def einstein [DecidableEq ι] (R : Tensor ι) : Prop :=
  ∃ a : ℝ, ∀ i j, ric R i j = if i = j then (a:ℂ) else 0

/-- Exact criterion for any normalization, with the sharp first possible
nonflat complex dimension for the literal identity in complex norms. -/
theorem main :
    (∀ (ι X : Type) [Fintype ι] [MeasurableSpace X] (μ : Measure X)
      (R : X → Tensor ι), 2 ≤ Fintype.card ι → (∀ x, kaehler (R x)) →
      Integrable (fun x => scalar (R x)^2) μ →
      Integrable (fun x => ricSq (R x)) μ → Integrable (fun x => rmSq (R x)) μ →
      (∀ c : ℝ, ((∫ x, chern (R x) ∂μ) = c * ∫ x, rmSq (R x) ∂μ) ↔
        (∫ x, scalar (R x)^2 ∂μ) =
          2 * (∫ x, ricSq (R x) ∂μ) + (c-1) * ∫ x, rmSq (R x) ∂μ) ∧
      (Fintype.card ι ≤ 13 →
        ((∫ x, chern (R x) ∂μ) = 8*π^2 * ∫ x, rmSq (R x) ∂μ) →
          ∀ᵐ x ∂μ, R x = 0)) ∧
    (let R := spaceForm (Fin 2) 1
     kaehler R ∧ einstein R ∧ chern R ≠ 8*π^2 * rmSq R) ∧
    (∃ t ∈ Set.Ioo (0:ℝ) 1,
      let R := example14 t
      kaehler R ∧ ¬einstein R ∧ 0 < rmSq R ∧ chern R = 8*π^2 * rmSq R) := by
  sorry

end

end OMA.S_mo_455553
