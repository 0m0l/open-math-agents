import Mathlib

/-!
# Existence of complete Kähler metrics on bounded domains

Source: https://mathoverflow.net/questions/449367
A Kähler metric is written as a smooth positive Hermitian matrix in the
ambient complex coordinates. Completeness refers to its induced length metric.
-/
namespace OMA.S_mo_449367

open scoped BigOperators ComplexConjugate

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev MetricCoefficients (n : ℕ) := Space n → Matrix (Fin n) (Fin n) ℂ

noncomputable def formValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Space n) : ℝ :=
  (∑ i, ∑ j, conj (v i) * A i j * v j).re

noncomputable def partialZ {n : ℕ} (f : Space n → ℂ) (x : Space n) (i : Fin n) : ℂ :=
  (deriv (fun t : ℝ => f (x + Pi.single i (t : ℂ))) 0
    - Complex.I * deriv (fun t : ℝ => f (x + Pi.single i ((t : ℂ) * Complex.I))) 0) / 2

noncomputable def pathLength {n : ℕ} (A : MetricCoefficients n) (p : ℝ → Space n) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (formValue (A (p t)) (deriv p t))

noncomputable def lengthDistance {n : ℕ} (Ω : Set (Space n)) (A : MetricCoefficients n)
    (x y : Ω) : ℝ :=
  sInf {r : ℝ | ∃ p : ℝ → Space n,
    p 0 = x ∧ p 1 = y ∧ ContDiffOn ℝ 1 p (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ Ω) ∧ r = pathLength A p}

theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∃ A : MetricCoefficients n,
        (∀ i j, ContDiffOn ℝ ⊤ (fun x => A x i j) Ω) ∧
        (∀ x ∈ Ω, (∀ i j, A x i j = conj (A x j i)) ∧
          ∀ v : Space n, v ≠ 0 → 0 < formValue (A x) v) ∧
        (∀ x ∈ Ω, ∀ i j k : Fin n,
          partialZ (fun y => A y k j) x i = partialZ (fun y => A y k i) x j) ∧
        ∃ h : MetricSpace Ω, letI : MetricSpace Ω := h
          CompleteSpace Ω ∧ ∀ x y : Ω, dist x y = lengthDistance Ω A x y := by
  sorry

end OMA.S_mo_449367
