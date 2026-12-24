import OMAReductions.R_arxiv_2206_15373_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Poisson summation for D4 x D4 from Poisson summation for Z^8.  D4 has index 2 in Z^4, and
its indicator is (1 + (-1)^(sum a)) / 2 = (1 + e(<a, h>)) / 2 with h = (1/2, 1/2, 1/2, 1/2).
The dual lattice of D4 is Z^4 together with the coset Z^4 + h.
H1 is twisted Poisson summation over Z^8 (analysis).
H2 writes a sum over D4 x D4 as one quarter of four twisted sums over Z^8 (characters).
H3 writes a sum over the dual lattice as the sum of four shifted sums over Z^8 (cosets).
-/

namespace OMA.R_arxiv_2206_15373_R1_H2_R1

open MeasureTheory
open scoped RealInnerProductSpace

/-- Twisted Poisson summation over Z^8 for Schwartz functions on R^4 x R^4. -/
def H1 : Prop :=
  ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ℝ)
    (v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
    Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      f (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ)))) ∧
    Summable (fun m : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      ∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + v.1⟫ +
          ⟪z.2, WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + v.2⟫ : ℝ) : ℂ))) ∧
    ∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      (f (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ))) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((⟪(WithLp.toLp 2 (fun i => (p.1 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), v.1⟫ +
            ⟪(WithLp.toLp 2 (fun i => (p.2 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), v.2⟫ : ℝ) : ℂ)) =
    ∑' m : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      ∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + v.1⟫ +
          ⟪z.2, WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + v.2⟫ : ℝ) : ℂ))

/-- Character sum: a sum over D4 x D4 is a quarter of four twisted sums over Z^8. -/
def H2 : Prop :=
  ∀ (g : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ),
    Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      g (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ)))) →
    ∀ (h : EuclideanSpace ℝ (Fin 4)), (∀ i, h i = 1 / 2) →
    Summable (fun z : {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.1 i = (a i : ℝ)) ∧
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.2 i = (a i : ℝ))} => g z.1) ∧
    4 * ∑' z : {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.1 i = (a i : ℝ)) ∧
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.2 i = (a i : ℝ))}, g z.1 =
      ∑ s ∈ ({(0, 0), (h, 0), (0, h), (h, h)} :
          Finset (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))),
        (∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
          (g (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ))) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((⟪(WithLp.toLp 2 (fun i => (p.1 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.1⟫ +
                ⟪(WithLp.toLp 2 (fun i => (p.2 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.2⟫ : ℝ) :
                  ℂ))).re

/-- Cosets: a sum over the dual lattice of D4 x D4 is the sum of four shifted sums over Z^8. -/
def H3 : Prop :=
  ∀ (G : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℂ)
    (h : EuclideanSpace ℝ (Fin 4)), (∀ i, h i = 1 / 2) →
    (∀ s ∈ ({(0, 0), (h, 0), (0, h), (h, h)} :
          Finset (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))),
      Summable (fun m : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
        G (WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + s.1, WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + s.2))) →
    Summable (fun w : {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.1, y⟫ = (k : ℝ)) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.2, y⟫ = (k : ℝ))} => (G w.1).re) ∧
    ∑' w : {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.1, y⟫ = (k : ℝ)) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.2, y⟫ = (k : ℝ))}, (G w.1).re =
      ∑ s ∈ ({(0, 0), (h, 0), (0, h), (h, h)} :
          Finset (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))),
        (∑' m : (Fin 4 → ℤ) × (Fin 4 → ℤ),
          G (WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + s.1, WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + s.2)).re

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2206_15373_R1.H2 := by
  intro h1 h2 h3 f
  let h : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hh : ∀ i, h i = 1 / 2 := fun i => rfl
  let G : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℂ := fun w =>
    ∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
      (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ : ℝ) : ℂ))
  obtain ⟨hA, hB⟩ := h2 (fun z => f z) (h1 f 0).1 h hh
  obtain ⟨hC, hD⟩ := h3 G h hh (fun s _ => (h1 f s).2.1)
  refine ⟨hA, hC, ?_⟩
  have hE : ∀ s ∈ ({(0, 0), (h, 0), (0, h), (h, h)} :
      Finset (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))),
      (∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
          (f (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ))) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((⟪(WithLp.toLp 2 (fun i => (p.1 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.1⟫ +
                ⟪(WithLp.toLp 2 (fun i => (p.2 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.2⟫ : ℝ) :
                  ℂ))).re =
      (∑' m : (Fin 4 → ℤ) × (Fin 4 → ℤ),
          G (WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + s.1,
            WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + s.2)).re := by
    intro s _
    rw [(h1 f s).2.2]
  rw [Finset.sum_congr rfl hE] at hB
  have hD' : ∑' w : {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.1, y⟫ = (k : ℝ)) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.2, y⟫ = (k : ℝ))}, (G w.1).re =
      ∑ s ∈ ({(0, 0), (h, 0), (0, h), (h, h)} :
          Finset (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))),
        (∑' m : (Fin 4 → ℤ) × (Fin 4 → ℤ),
          G (WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + s.1,
            WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + s.2)).re := hD
  change _ = (1 / 4 : ℝ) * ∑' w : {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.1, y⟫ = (k : ℝ)) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.2, y⟫ = (k : ℝ))}, (G w.1).re
  rw [hD', ← hB]
  ring

end OMA.R_arxiv_2206_15373_R1_H2_R1
