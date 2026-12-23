import Mathlib

/-!
# SL(2, Z) induces area-preserving automorphisms of T^2 x I (Remark 1)

Source: https://arxiv.org/abs/2510.08384 (Section 2.1, `\begin{remark}\label{remark:dt}`,
`article.tex` lines 228-230)
Credit: @yhay81

Claim: Any `2 × 2` matrix chosen from `SL(2, ℤ)`, the group of determinant-one matrices with
integer entries, gives rise to an area-preserving automorphism of `T² × I`.

Conventions:
- `T²` is modeled as `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` (i.e. `(ℝ / ℤ) × (ℝ / ℤ)`) with its
  standard product Lebesgue/Haar measure `volume`.
- `I` is modeled as `Set.Icc (0 : ℝ) 1` with its subspace Lebesgue measure `volume`, and
  `T² × I` carries the product measure `volume`.
- Each `A ∈ SL(2, ℤ)` acts linearly on `T²` via
  `(x, y) ↦ (A 0 0 • x + A 0 1 • y, A 1 0 • x + A 1 1 • y)`.
- We state that for every `A ∈ SL(2, ℤ)` there exists a continuous additive group automorphism
  `φ : T² ≃ₜ+ T²` given by that matrix formula such that:
  1. `φ` is compatible with matrix multiplication and the identity (so `A ↦ φ` gives an action of
     `SL(2, ℤ)` by automorphisms of `T²`),
  2. `φ` preserves the area measure `volume` on `T²` (hence on each slice `T² × {t}`), and
  3. the induced homeomorphism `Φ(p, t) = (φ p, t)` of `T² × I` preserves `volume` on `T² × I`.
- Note: `T² ≃+ T²` with `Continuous φ` and `Continuous φ.symm` is used instead of a custom wrapper
  type; the slice-preservation `(Φ (p, t)).2 = t` is built into `Prod.map φ id`.

Not stated here: Theorem 2.1 (`\label{theorem:ribbon}`), Lemma 2.2 (`\label{lemma:non_swatch}`),
Dehn filling homeomorphisms, Wirtinger presentations, and the conjectures in Section 5.
-/

namespace OMA.S_arxiv_2510_08384

open MeasureTheory

/-- The flat two-torus `(ℝ / ℤ) × (ℝ / ℤ)`. -/
abbrev T2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The closed unit interval `[0, 1]`. -/
abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

/-- Linear action of a `2 × 2` integer matrix on `T²`. -/
def matAct (M : Matrix (Fin 2) (Fin 2) ℤ) (p : T2) : T2 :=
  (M 0 0 • p.1 + M 0 1 • p.2, M 1 0 • p.1 + M 1 1 • p.2)

theorem main :
    ∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      ∃ φ : T2 ≃+ T2,
        (∀ p : T2, φ p = matAct A.1 p) ∧
        Continuous φ ∧
        Continuous φ.symm ∧
        MeasurePreserving φ volume volume ∧
        MeasurePreserving (Prod.map φ (id : UnitI → UnitI)) volume volume ∧
        (∀ B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ∀ p : T2, φ (matAct B.1 p) = matAct (A * B).1 p) := by
  sorry

end OMA.S_arxiv_2510_08384
