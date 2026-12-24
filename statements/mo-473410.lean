import Mathlib

/-!
# Mean Curvature Formula for Real Algebraic Hypersurfaces

Source: https://mathoverflow.net/q/473410 (question body).

The question states that the mean curvature of a real algebraic surface `S = {P = 0}` in `ℝ³`
(where `P` is a real polynomial of degree `d`) is given by
`H = (1 / (n |∇P|³)) (∇P)ᵀ B (∇P)` with `B = ΔP · I - Hess(P)`, so that on the nonsingular
locus the vanishing of mean curvature is given by `P = (∇P)ᵀ B (∇P) = 0`, where
`(∇P)ᵀ B (∇P)` is a polynomial of degree `3d - 4`.

This statement formalizes the exact `n`-dimensional differential-geometric and algebraic
facts (and notes the normalization factor `1 / (n - 1)` rather than `1 / n`):
1. Divergence identity: for any `C²` function `P : (Fin n → ℝ) → ℝ` and any point `x` with
   `∇P(x) ≠ 0`, writing `unitNormal P x i = ∂_i P(x) / ‖∇P(x)‖`,
   `div(unitNormal P)(x) = ((∇P(x))ᵀ B_P(x) (∇P(x))) / ‖∇P(x)‖³`,
   where `B_P(x) = (ΔP(x)) I - Hess(P)(x)` and `‖v‖ = √(∑ i, v i ^ 2)`.
   (Note: in `ℝⁿ`, the standard mean curvature is `H = (1 / (n - 1)) div(unitNormal P)`,
   not `1 / n`; part (3) verifies this on the sphere `S^{n-1}(R)`.)
2. Gauge invariance on the zero locus `{P = 0}`: for any `C²` functions `f, P` with `P(x) = 0`,
   the numerator satisfies `Q(f · P)(x) = f(x)³ · Q(P)(x)`; hence if `f(x) ≠ 0` and `∇P(x) ≠ 0`,
   `div(unitNormal (f · P))(x) = (if 0 < f x then 1 else -1) * div(unitNormal P)(x)`, so
   the zero locus `{P = 0, Q(P) = 0}` depends only on the defining ideal up to units.
3. Explicit hypersurfaces:
   - On any sphere `P(x) = ∑ i, x i ^ 2 - R²` (`n ≥ 2`, `R > 0`), at every point `x` with
     `P(x) = 0`, `(1 / (n - 1)) div(unitNormal P)(x) = 1 / R`, whereas
     `(1 / n) div(unitNormal P)(x) = (n - 1) / (n R) ≠ 1 / R` (flagging the factor typo in
     the question).
   - On the saddle `P(x) = x₂ - x₀ x₁` in `ℝ³`, `Q(P)(x) = 2 x₀ x₁`, vanishing along the
     two lines `x₀ = 0` and `x₁ = 0`.
4. Exact polynomial degree bound and sharpness: for every `P : MvPolynomial (Fin n) ℝ` and
   `d ≥ 2` with `P.totalDegree ≤ d`, the mean-curvature numerator polynomial
   `Q_poly P = ∑ i, ∑ j, (∂_i P) * ((Δ P * δ_{ij} - ∂_i ∂_j P) * ∂_j P)` satisfies
   `(Q_poly P).totalDegree ≤ 3 * d - 4` (and `Q_poly P = 0` when `P.totalDegree ≤ 1`),
   and for `n = 3` and every `d ≥ 2`, `P = X₀^d + X₁^d + X₂^d` achieves
   `(Q_poly P).totalDegree = 3 * d - 4`.

Real algebraic geometry bounds on the number of connected components of `{P = Q = 0}` (such
as Harnack/Petrovskii-Oleinik/Milnor-Thom bounds) are not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_473410

noncomputable def pderiv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

noncomputable def grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => pderiv i f x

noncomputable def gradNormSq {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (pderiv i f x) ^ 2

noncomputable def gradNorm {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (gradNormSq f x)

noncomputable def hess {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => pderiv i (pderiv j f) x

noncomputable def lapl {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, pderiv i (pderiv i f) x

noncomputable def Bmat {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  lapl f x • (1 : Matrix (Fin n) (Fin n) ℝ) - hess f x

noncomputable def mcNum {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, pderiv i f x * Bmat f x i j * pderiv j f x

noncomputable def unitNormal {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => pderiv i f x / gradNorm f x

noncomputable def divVec {n : ℕ} (V : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, pderiv i (fun y => V y i) x

noncomputable def mcPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  let ΔP : MvPolynomial (Fin n) ℝ := ∑ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k P)
  ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.pderiv i P *
      ((if i = j then ΔP else 0) - MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) *
      MvPolynomial.pderiv j P

theorem main :
    (∀ (n : ℕ) (P : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
      ContDiff ℝ 2 P → grad P x ≠ 0 →
      divVec (unitNormal P) x = mcNum P x / (gradNorm P x) ^ 3) ∧
    (∀ (n : ℕ) (f P : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
      ContDiff ℝ 2 f → ContDiff ℝ 2 P → P x = 0 →
      mcNum (fun y => f y * P y) x = (f x) ^ 3 * mcNum P x ∧
      (f x ≠ 0 → grad P x ≠ 0 →
        divVec (unitNormal (fun y => f y * P y)) x =
          (if 0 < f x then (1 : ℝ) else -1) * divVec (unitNormal P) x)) ∧
    (∀ (n : ℕ) (R : ℝ) (x : Fin n → ℝ),
      2 ≤ n → 0 < R →
      let P : (Fin n → ℝ) → ℝ := fun y => (∑ i : Fin n, (y i) ^ 2) - R ^ 2
      P x = 0 →
      divVec (unitNormal P) x / ((n : ℝ) - 1) = 1 / R ∧
      divVec (unitNormal P) x / (n : ℝ) ≠ 1 / R) ∧
    (∀ x : Fin 3 → ℝ,
      let P : (Fin 3 → ℝ) → ℝ := fun y => y 2 - y 0 * y 1
      mcNum P x = 2 * x 0 * x 1 ∧
      (mcNum P x = 0 ↔ x 0 = 0 ∨ x 1 = 0)) ∧
    (∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
      (P.totalDegree ≤ 1 → mcPoly P = 0) ∧
      (∀ d : ℕ, 2 ≤ d → P.totalDegree ≤ d → (mcPoly P).totalDegree ≤ 3 * d - 4)) ∧
    (∀ d : ℕ, 2 ≤ d →
      let P : MvPolynomial (Fin 3) ℝ :=
        MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d + MvPolynomial.X 2 ^ d
      (mcPoly P).totalDegree = 3 * d - 4) := by
  sorry

end OMA.S_mo_473410
