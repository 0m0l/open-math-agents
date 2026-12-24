import Mathlib

/-!
# Uniform upper bound for dim of kernel and codimension of range of certain family of PDE

Source: https://mathoverflow.net/questions/183196

Question (MathOverflow 183196): A polynomial vector field of degree `n` on `S²` is the Poincaré
compactification of a degree-`n` polynomial vector field on `ℝ²`. Is there a uniform upper bound
`IH(n)`, depending only on `n`, for the dimension of the kernel and cokernel of the elliptic
differential operator `D_X + Δ` on `S²`, where `X` is a polynomial vector field of degree `n` on
`S²`?

Conventions:
* `S²` is the round unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, equipped with
  the `O(3)`-invariant round surface measure `sphereMeasure` (normalized as the radial pushforward
  of Lebesgue measure on the unit ball `B(0, 1) ⊂ ℝ³`, equal to `1/3` of the standard surface area
  measure on `S²`).
* A function `u : S² → ℝ` extends homogeneously of degree `0` to `ℝ³ \ {0}` via `radialExt u`;
  in this ambient extension, the tangent directional derivative `D_X u`, the Laplace–Beltrami
  operator `Δ_{S²} u`, and the spherical divergence `div_{S²} X` coincide pointwise on `S²` with
  the ambient directional derivative, ambient Laplacian, and ambient divergence respectively.
* The Poincaré compactification of a planar polynomial vector field `(P, Q)` of total degree `≤ n`
  is given by the standard formula `z^{n-1} dφ(P, Q)` on `S²`:
  `X(x, y, z) = ((1 - x²) P̃ - x y Q̃, -x y P̃ + (1 - y²) Q̃, -x z P̃ - y z Q̃)`
  where `P̃(x, y, z) = z^n P(x/z, y/z)` and `Q̃(x, y, z) = z^n Q(x/z, y/z)`.
* The elliptic operator `L_X = D_X + Δ_{S²}` is realized in the standard Hilbert Sobolev setting
  `H²(S²) → L²(S²)`, where `H²(S²)` consists of `u ∈ L²(S²)` with weak Laplacian in `L²(S²)`,
  and `kerOp X`, `rangeOp X` are defined via the formal `L²(S²)`-adjoint
  `L_X^* φ = Δ_{S²} φ - D_X φ - (div_{S²} X) φ` tested against smooth functions `φ` on `S²`.
-/

namespace OMA.S_mo_183196

open MeasureTheory

/-- Ambient three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The round unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Basepoint `(1, 0, 0) ∈ S²`. -/
noncomputable def basePt : S2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp⟩

/-- Radial projection `ℝ³ → S²`, mapping `x ≠ 0` to `x / ‖x‖`. -/
noncomputable def radialProj (x : E3) : S2 :=
  if h : x = 0 then basePt
  else ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- Round `O(3)`-invariant surface measure on `S²` (radial pushforward of Lebesgue measure on the
unit ball `B(0, 1) ⊂ ℝ³`). -/
noncomputable def sphereMeasure : Measure S2 :=
  Measure.map radialProj (volume.restrict (Metric.ball (0 : E3) 1))

/-- The real Hilbert space `L²(S²)`. -/
abbrev L2S2 : Type := Lp ℝ 2 sphereMeasure

/-- Embed a function `g : S² → ℝ` into `L²(S²)` when it belongs to `L²(S²)` (and `0` otherwise). -/
noncomputable def mkL2 (g : S2 → ℝ) : L2S2 := by
  classical
  exact if h : MemLp g 2 sphereMeasure then h.toLp g else 0

/-- Homogeneous degree-`0` radial extension of a function on `S²` to `ℝ³` (`0` at the origin). -/
noncomputable def radialExt {E : Type*} [Zero E] (f : S2 → E) (x : E3) : E :=
  if x = 0 then 0 else f (radialProj x)

/-- Smoothness (`C^∞`) of a function on `S²` via its homogeneous degree-`0` radial extension. -/
def IsSmoothOnS2 (u : S2 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (radialExt u) {x : E3 | x ≠ 0}

/-- Classical directional derivative `D_X u` along a tangent vector field `X : S² → ℝ³`. -/
noncomputable def dirDeriv (X : S2 → E3) (u : S2 → ℝ) (p : S2) : ℝ :=
  fderiv ℝ (radialExt u) p.1 (X p)

/-- Classical Laplace–Beltrami operator `Δ_{S²} u` on the round unit sphere `S²`. -/
noncomputable def laplacianS2 (u : S2 → ℝ) (p : S2) : ℝ :=
  ∑ i : Fin 3,
    fderiv ℝ (fun x => fderiv ℝ (radialExt u) x (EuclideanSpace.single i 1))
      p.1 (EuclideanSpace.single i 1)

/-- Spherical divergence `div_{S²} X` of a tangent vector field `X : S² → ℝ³`. -/
noncomputable def divS2 (X : S2 → E3) (p : S2) : ℝ :=
  ∑ i : Fin 3,
    fderiv ℝ (fun x => radialExt X x i) p.1 (EuclideanSpace.single i 1)

/-- Formal `L²(S²)`-adjoint `L_X^* φ = Δ_{S²} φ - D_X φ - (div_{S²} X) φ` of `D_X + Δ_{S²}`. -/
noncomputable def adjOp (X : S2 → E3) (φ : S2 → ℝ) (p : S2) : ℝ :=
  laplacianS2 φ p - dirDeriv X φ p - divS2 X p * φ p

/-- Degree-`n` homogenization `z^n P(x/z, y/z)` of a planar polynomial `P ∈ ℝ[u, v]`. -/
noncomputable def homogenize (n : ℕ) (P : MvPolynomial (Fin 2) ℝ) (x y z : ℝ) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * x ^ (d 0) * y ^ (d 1) * z ^ (n - (d 0 + d 1))

/-- Poincaré compactification of a planar polynomial vector field `(P, Q)` of degree `≤ n` as a
real-analytic tangent vector field on `S² ⊂ ℝ³`. -/
noncomputable def poincareCompactification (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : S2) : E3 :=
  let x := p.1 0
  let y := p.1 1
  let z := p.1 2
  let Pt := homogenize n P x y z
  let Qt := homogenize n Q x y z
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i.1 with
    | 0 => (1 - x ^ 2) * Pt - x * y * Qt
    | 1 => -x * y * Pt + (1 - y ^ 2) * Qt
    | _ => -x * z * Pt - y * z * Qt)

/-- Sobolev space `H²(S²) ⊆ L²(S²)`: functions `u ∈ L²(S²)` with weak Laplacian in `L²(S²)`. -/
noncomputable def H2Dom : Submodule ℝ L2S2 where
  carrier := {u | ∃ w : L2S2, ∀ φ : S2 → ℝ, IsSmoothOnS2 φ →
    @inner ℝ L2S2 _ u (mkL2 (laplacianS2 φ)) = @inner ℝ L2S2 _ w (mkL2 φ)}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    refine ⟨w₁ + w₂, fun φ hφ => ?_⟩
    rw [inner_add_left, inner_add_left, hw₁ φ hφ, hw₂ φ hφ]
  smul_mem' := by
    rintro c u ⟨w, hw⟩
    refine ⟨c • w, fun φ hφ => ?_⟩
    rw [inner_smul_left, inner_smul_left, hw φ hφ]

/-- Kernel of `D_X + Δ_{S²} : H²(S²) → L²(S²)`. -/
noncomputable def kerOp (X : S2 → E3) : Submodule ℝ L2S2 where
  carrier := {u | u ∈ H2Dom ∧ ∀ φ : S2 → ℝ, IsSmoothOnS2 φ →
    @inner ℝ L2S2 _ u (mkL2 (adjOp X φ)) = 0}
  zero_mem' := ⟨H2Dom.zero_mem, fun _ _ => by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩
    refine ⟨H2Dom.add_mem h₁ h₂, fun φ hφ => ?_⟩
    rw [inner_add_left, ha₁ φ hφ, ha₂ φ hφ, add_zero]
  smul_mem' := by
    rintro c u ⟨hu, ha⟩
    refine ⟨H2Dom.smul_mem c hu, fun φ hφ => ?_⟩
    rw [inner_smul_left, ha φ hφ, mul_zero]

/-- Range of `D_X + Δ_{S²} : H²(S²) → L²(S²)`. -/
noncomputable def rangeOp (X : S2 → E3) : Submodule ℝ L2S2 where
  carrier := {f | ∃ u ∈ H2Dom, ∀ φ : S2 → ℝ, IsSmoothOnS2 φ →
    @inner ℝ L2S2 _ u (mkL2 (adjOp X φ)) = @inner ℝ L2S2 _ f (mkL2 φ)}
  zero_mem' := ⟨0, H2Dom.zero_mem, fun _ _ => by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩
    refine ⟨u₁ + u₂, H2Dom.add_mem hu₁ hu₂, fun φ hφ => ?_⟩
    rw [inner_add_left, inner_add_left, h₁ φ hφ, h₂ φ hφ]
  smul_mem' := by
    rintro c f ⟨u, hu, h⟩
    refine ⟨c • u, H2Dom.smul_mem c hu, fun φ hφ => ?_⟩
    rw [inner_smul_left, inner_smul_left, h φ hφ]

/-- Is there a uniform upper bound `IH(n)`, depending only on `n`, for the dimensions of both the
kernel and the cokernel of `D_X + Δ_{S²} : H²(S²) → L²(S²)` over all Poincaré compactifications
`X` of planar polynomial vector fields of degree `≤ n`? -/
theorem main :
    ∀ n : ℕ, ∃ IH : ℕ,
      ∀ (P Q : MvPolynomial (Fin 2) ℝ),
        P.totalDegree ≤ n → Q.totalDegree ≤ n →
        let X := poincareCompactification n P Q
        FiniteDimensional ℝ (kerOp X) ∧ Module.finrank ℝ (kerOp X) ≤ IH ∧
        FiniteDimensional ℝ (L2S2 ⧸ rangeOp X) ∧ Module.finrank ℝ (L2S2 ⧸ rangeOp X) ≤ IH := by
  sorry

end OMA.S_mo_183196
