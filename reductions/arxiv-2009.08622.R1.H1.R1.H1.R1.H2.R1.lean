import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the finite image of the two-descent map over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B` and `L = K[θ]/(g)`.  An element of `L` is constant when it is
integral over `ℚ` (it lies in the constant fields of the factors of `L`).
H1 (geometric part): modulo constants and squares, the classes `x - θ` of affine points
with `y ≠ 0` lie in a finite set.  The valuations of `x - θ` are even outside a finite set
of places, and the two-torsion of the Picard groups of the factors of `L` is finite.
H2 (constant part): inside one such coset `s · constants · squares`, finitely many affine
points with `y ≠ 0` represent every class of `x - θ` that occurs (this is a two-descent
over number fields).
The file proves that the two parts give the finite image.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Geometric part: finitely many classes of `x - θ` modulo constants and squares. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∃ T : Finset (AdjoinRoot g),
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∃ s ∈ T, ∃ c w : AdjoinRoot g, IsIntegral ℚ c ∧
          AdjoinRoot.of g x - AdjoinRoot.root g = s * c * w ^ 2

/-- Constant part: in each coset `s · constants · squares`, finitely many affine points
with `y ≠ 0` represent every square class of `x - θ` that occurs. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ s : AdjoinRoot g, ∃ F : Finset (RatFunc ℚ × RatFunc ℚ),
      (∀ z ∈ F, z.2 ≠ 0 ∧ (genericCurve P).Nonsingular z.1 z.2) ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∀ c w : AdjoinRoot g, IsIntegral ℚ c →
          AdjoinRoot.of g x - AdjoinRoot.root g = s * c * w ^ 2 →
          ∃ z ∈ F, ∃ w' : AdjoinRoot g,
            AdjoinRoot.of g x - AdjoinRoot.root g =
              (AdjoinRoot.of g z.1 - AdjoinRoot.root g) * w' ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  classical
  obtain ⟨T, hT⟩ := h1'
  choose F hF using h2'
  refine ⟨T.biUnion F, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp hz
    exact (hF s).1 z hs
  · intro x y hxy hy
    obtain ⟨s, hs, c, w, hc, hw⟩ := hT x y hxy hy
    obtain ⟨z, hz, w', hw'⟩ := (hF s).2 x y hxy hy c w hc hw
    exact ⟨z, Finset.mem_biUnion.mpr ⟨s, hs, hz⟩, w', hw'⟩

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1
