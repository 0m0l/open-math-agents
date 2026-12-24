import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the geometric part of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B`, `L = K[θ]/(g)` and let `O` be the integral closure of `ℚ[T]` in `L`.
For a nonzero `d ∈ ℚ[T]`, an element `u` of `L` is a `d`-unit when `u` is a unit of `O[1/d]`:
`u v = 1` and both `dᵏ u` and `dᵏ v` are integral over `ℚ[T]` for some `k`.
H1 (class group part): for a suitable `d` (the bad places), modulo `d`-units and squares
the classes `x - θ` lie in a finite set.  Outside the places over `d` the valuations of
`x - θ` are even, and the two-torsion of the Picard group of `O[1/d]` is finite.
H2 (unit part): for every nonzero `d`, the `d`-units modulo constants and squares form a
finite set (the `d`-units modulo constants are finitely generated, since a unit with no
zeros or poles outside the places over `d` and infinity is determined by its valuations there).
The file proves that the two parts give the geometric part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Class group part: modulo `d`-units and squares, finitely many classes of `x - θ`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∃ d : ℚ[X], d ≠ 0 ∧ ∃ T : Finset (AdjoinRoot g),
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∃ s ∈ T, ∃ u v w : AdjoinRoot g, u * v = 1 ∧
          (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
            IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) ∧
          AdjoinRoot.of g x - AdjoinRoot.root g = s * u * w ^ 2

/-- Unit part: the `d`-units modulo constants and squares lie in a finite set. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ d : ℚ[X], d ≠ 0 → ∃ T : Finset (AdjoinRoot g),
      ∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ∃ t ∈ T, ∃ c w : AdjoinRoot g, IsIntegral ℚ c ∧ u = t * c * w ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  classical
  obtain ⟨d, hd, T, hT⟩ := h1'
  obtain ⟨T', hT'⟩ := h2' d hd
  refine ⟨(T ×ˢ T').image (fun p => p.1 * p.2), ?_⟩
  intro x y hxy hy
  obtain ⟨s, hs, u, v, w, huv, hint, hw⟩ := hT x y hxy hy
  obtain ⟨t, ht, c, w', hc, hu⟩ := hT' u v huv hint
  refine ⟨s * t, Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩,
    c, w * w', hc, ?_⟩
  rw [hw, hu]
  ring

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1
