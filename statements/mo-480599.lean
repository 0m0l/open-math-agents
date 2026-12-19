import Mathlib

/- Source: https://mathoverflow.net/questions/480599
   On a bounded domain with Dirichlet boundary conditions, continuity
   and a positive quadratic expansion at the unique interior minimum
   suffice for the leading harmonic-oscillator eigenvalues. The
   quadratic form is written in orthonormal coordinates. -/

namespace OMA.S_mo_480599

open MeasureTheory Filter Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def Test {n : ℕ} (Ω : Set (E n)) (f : E n → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

noncomputable def axis {n : ℕ} (i : Fin (n+1)) : E n := WithLp.toLp 2 (Pi.single i 1)

noncomputable def gradientSq {n : ℕ} (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin (n+1), (fderiv ℝ f x (axis i))^2

noncomputable def rq {n : ℕ} (Ω : Set (E n)) (h : ℝ) (V f : E n → ℝ) : ℝ :=
  (∫ x in Ω, h^2 * gradientSq f x + V x * (f x)^2) /
    (∫ x in Ω, (f x)^2)

noncomputable def minmax {n : ℕ} (Ω : Set (E n)) (h : ℝ)
    (V : E n → ℝ) (k : ℕ) : ℝ :=
  sInf {v | ∃ S : Submodule ℝ (E n → ℝ), Module.Finite ℝ S ∧
    Module.finrank ℝ S = k ∧ (∀ f ∈ S, Test Ω f) ∧
    v = sSup {q | ∃ f ∈ S, f ≠ 0 ∧ q = rq Ω h V f}}

theorem main :
    ∀ (n : ℕ) (Ω : Set (E n)) (a : Fin (n+1) → ℝ) (V : E n → ℝ),
      IsOpen Ω → IsCompact (closure Ω) → 0 ∈ Ω →
      (∀ i, 0 < a i) → ContinuousOn V (closure Ω) → V 0 = 0 →
      (∀ x ∈ closure Ω, x ≠ 0 → 0 < V x) →
      Tendsto (fun x => (V x - ∑ i, a i * (x i)^2) / ‖x‖^2)
        (nhdsWithin 0 ({0}ᶜ : Set (E n))) (nhds 0) →
      let ground := ∑ i, Real.sqrt (a i)
      let gap := 2 * sInf (Set.range (fun i => Real.sqrt (a i)))
      Tendsto (fun h : ℝ => (minmax Ω h V 1 / h, minmax Ω h V 2 / h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ground, ground + gap)) ∧
      Tendsto (fun h : ℝ => (minmax Ω h V 2 - minmax Ω h V 1) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds gap) := by
  sorry

end OMA.S_mo_480599
