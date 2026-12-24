import Mathlib

/-!
# Smooth Inner Approximation of Bounded Lipschitz Domains (Verchota's Theorem A.1)

Source: https://mathoverflow.net/questions/499930

Let `D ⊆ ℝ^{d+1}` be a bounded Lipschitz domain, i.e., a bounded open set whose boundary `∂D` is
locally the graph of a Lipschitz function in an affine-isometric coordinate cylinder.

Verchota's approximation theorem (Theorem A.1 in G. Verchota's 1982 thesis and Theorem 1.12 in
*Layer potentials and regularity for the Dirichlet problem for Laplace's equation in Lipschitz
domains*, J. Funct. Anal. 59 (1984), 572–611) asserts that `D` can be approximated from the
interior by a sequence of bounded `C^∞` domains `Ω_j` (`closure (Ω_j) ⊆ D`) with all five
geometric and measure-theoretic properties:

1. **Regular family of cones**: there is a smooth vector field `h : ℝ^{d+1} → ℝ^{d+1}` and uniform
   constants `c > 0`, `δ > 0` such that at every boundary point `Q ∈ ∂D`, `c ≤ ‖h Q‖`, the
   truncated interior cone `{Q + s • h Q + w | 0 < s < δ, ‖w‖ < c * s}` lies in `D`, and the
   truncated exterior cone `{Q - s • h Q + w | 0 < s < δ, ‖w‖ < c * s}` lies in `(closure D)ᶜ`.
2. **Smooth approximating domains and homeomorphisms**: there exist bounded `C^∞` domains
   `Ω_j` with `closure (Ω_j) ⊆ D` and homeomorphisms `Λ_j : ∂D ≃ₜ ∂Ω_j` such that
   `sup_{Q ∈ ∂D} ‖Q - Λ_j(Q)‖ → 0` as `j → ∞`.
3. **Coordinate cylinder covering and uniform/a.e./`L^q` graph convergence**: there is a finite
   cover of `∂D` by shrunk concentric coordinate cylinders `Z_k^* ⊂ Z_k` (`k : Fin N`) with
   Lipschitz charts `(Z_k, φ_k)` for `D` such that on each `Z_k^*`, `Ω_j` is given by a `C^∞`
   chart `(Z_k^*, φ_{k,j})` with:
   - `φ_{k,j} → φ_k` uniformly on `B(0, r_k^*)`,
   - `‖∇ φ_{k,j}(x)‖ ≤ ‖∇ φ_k‖_{L^∞(B(0, r_k))}` for all `x ∈ B(0, r_k^*)`,
   - `∇ φ_{k,j} → ∇ φ_k` pointwise a.e. and in `L^q(B(0, r_k^*))` for every `1 ≤ q < ∞`.
4. **Surface measure Radon–Nikodym weights `ω_j`**: with `σ = μHE[d]|_{∂D}` and
   `σ_j = μHE[d]|_{∂Ω_j}` the `d`-dimensional Euclidean Hausdorff surface measures, there exist
   uniform constants `0 < m ≤ M` and functions `ω_j : ℝ^{d+1} → ℝ` with `m ≤ ω_j(Q) ≤ M` on `∂D`
   such that for every measurable `E ⊆ ∂D`,
   `∫⁻ Q in E, ENNReal.ofReal (ω_j Q) ∂μHE[d] = μHE[d] (Λ_j '' E)`,
   and `ω_j → 1` pointwise a.e. and in `L^q(∂D, μHE[d])` for every `1 ≤ q < ∞`.
5. **Convergence of outward unit normals**: there exist outward unit normal vector fields `N`
   (a.e. on `∂D`) and `N_j` (everywhere on `∂Ω_j`) such that `N_j ∘ Λ_j → N` pointwise a.e.
   and in `L^q(∂D, μHE[d])` for every `1 ≤ q < ∞`.
-/

namespace OMA.S_mo_499930

open MeasureTheory Filter Topology
open scoped MeasureTheory NNReal ENNReal Classical

/-- Euclidean space `ℝ^n`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Projection onto the first `d` coordinates of `ℝ^{d+1}`. -/
def projBase (d : ℕ) (y : Rn (d + 1)) : Rn d :=
  WithLp.toLp 2 (fun i : Fin d => y.ofLp i.castSucc)

/-- Projection onto the last coordinate of `ℝ^{d+1}`. -/
def projLast (d : ℕ) (y : Rn (d + 1)) : ℝ :=
  y.ofLp (Fin.last d)

/-- Combine horizontal coordinates `x ∈ ℝ^d` and vertical coordinate `t ∈ ℝ` into `ℝ^{d+1}`. -/
def mkPoint (d : ℕ) (x : Rn d) (t : ℝ) : Rn (d + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)

/-- An affine-isometric coordinate cylinder `A⁻¹(B_d(0, r) × (-h, h))` in `ℝ^{d+1}`. -/
structure CoordCylinder (d : ℕ) where
  A : Rn (d + 1) ≃ᵃⁱ[ℝ] Rn (d + 1)
  r : ℝ
  hr : 0 < r
  h : ℝ
  hh : 0 < h

/-- The open cylinder subset of `ℝ^{d+1}` determined by a `CoordCylinder`. -/
def CoordCylinder.set {d : ℕ} (Z : CoordCylinder d) : Set (Rn (d + 1)) :=
  { y | ‖projBase d (Z.A y)‖ < Z.r ∧ |projLast d (Z.A y)| < Z.h }

/-- `(Z, φ)` is a Lipschitz coordinate chart for an open set `D ⊆ ℝ^{d+1}`: `φ` is Lipschitz on
`B_d(0, Z.r)`, takes values in `(-Z.h, Z.h)`, and in the cylinder `Z.set`, membership in `D` is
characterized by `t > φ(x)`. -/
def IsLipschitzChart {d : ℕ} (D : Set (Rn (d + 1))) (Z : CoordCylinder d)
    (φ : Rn d → ℝ) : Prop :=
  (∃ L : ℝ≥0, LipschitzOnWith L φ (Metric.ball 0 Z.r)) ∧
  (∀ x ∈ Metric.ball 0 Z.r, |φ x| < Z.h) ∧
  (∀ y ∈ Z.set, y ∈ D ↔ φ (projBase d (Z.A y)) < projLast d (Z.A y))

/-- `(Z, φ)` is a `C^∞` coordinate chart for an open set `Ω ⊆ ℝ^{d+1}`. -/
def IsSmoothChart {d : ℕ} (Ω : Set (Rn (d + 1))) (Z : CoordCylinder d)
    (φ : Rn d → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) φ (Metric.ball 0 Z.r) ∧
  (∀ x ∈ Metric.ball 0 Z.r, |φ x| < Z.h) ∧
  (∀ y ∈ Z.set, y ∈ Ω ↔ φ (projBase d (Z.A y)) < projLast d (Z.A y))

/-- `D ⊆ ℝ^{d+1}` is a Lipschitz domain: it is open, and every boundary point `p ∈ ∂D` lies in
some Lipschitz coordinate chart for `D`. -/
def IsLipschitzDomain {d : ℕ} (D : Set (Rn (d + 1))) : Prop :=
  IsOpen D ∧
  ∀ p ∈ frontier D, ∃ (Z : CoordCylinder d) (φ : Rn d → ℝ),
    p ∈ Z.set ∧ IsLipschitzChart D Z φ

/-- `Ω ⊆ ℝ^{d+1}` is a `C^∞` domain: it is open, and every boundary point `p ∈ ∂Ω` lies in some
`C^∞` coordinate chart for `Ω`. -/
def IsSmoothDomain {d : ℕ} (Ω : Set (Rn (d + 1))) : Prop :=
  IsOpen Ω ∧
  ∀ p ∈ frontier Ω, ∃ (Z : CoordCylinder d) (φ : Rn d → ℝ),
    p ∈ Z.set ∧ IsSmoothChart Ω Z φ

/-- Intrinsic characterization of the outward unit normal `ν` to a domain `D` at a boundary point
`Q`: `‖ν‖ = 1` and for every `ε > 0`, within a small ball around `Q`, points with
`⟨y - Q, ν⟩ < -ε ‖y - Q‖` lie in `D` while points with `⟨y - Q, ν⟩ > ε ‖y - Q‖` lie outside `D`. -/
def IsUnitOutwardNormal {d : ℕ} (D : Set (Rn (d + 1))) (Q ν : Rn (d + 1)) : Prop :=
  ‖ν‖ = 1 ∧
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball Q δ,
    (inner ℝ (y - Q) ν < -ε * ‖y - Q‖ → y ∈ D) ∧
    (inner ℝ (y - Q) ν > ε * ‖y - Q‖ → y ∉ D)

/-- Extend a boundary homeomorphism `Λ : A ≃ₜ B` to a total function on `ℝ^{d+1}` by the identity
outside `A`. -/
noncomputable def liftHomeo {d : ℕ} {A B : Set (Rn (d + 1))} (Λ : A ≃ₜ B)
    (x : Rn (d + 1)) : Rn (d + 1) :=
  if hx : x ∈ A then (Λ ⟨x, hx⟩ : Rn (d + 1)) else x

/-- Verchota's Theorem A.1: smooth inner approximation of any bounded Lipschitz domain
`D ⊆ ℝ^{d+1}` with regular cones, uniform boundary homeomorphisms, uniform/a.e./`L^q`
convergence of local defining graphs and gradients, uniform bounds and convergence of surface
measure Radon–Nikodym weights `ω_j`, and a.e./`L^q` convergence of outward unit normals. -/
theorem main :
    ∀ (d : ℕ) (D : Set (Rn (d + 1))),
      IsLipschitzDomain D →
      Bornology.IsBounded D →
      -- (i) Regular family of cones via a smooth transverse vector field `h`
      (∃ (h : Rn (d + 1) → Rn (d + 1)) (c δ : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) h ∧ 0 < c ∧ 0 < δ ∧
        ∀ Q ∈ frontier D, c ≤ ‖h Q‖ ∧
          ∀ s ∈ Set.Ioo 0 δ, ∀ w : Rn (d + 1), ‖w‖ < c * s →
            Q + s • h Q + w ∈ D ∧ Q - s • h Q + w ∉ closure D) ∧
      -- (ii)–(v) Smooth inner approximating domains `Ω_j`, homeomorphisms `Λ_j`,
      -- coordinate cylinder cover, surface measure weights `ω_j`, and outward normals
      ∃ (Ω : ℕ → Set (Rn (d + 1)))
        (Λ : ∀ j, frontier D ≃ₜ frontier (Ω j)),
        -- (ii) Smoothness, inner containment, and uniform convergence `sup |Q - Λ_j(Q)| → 0`
        (∀ j, IsSmoothDomain (Ω j) ∧ Bornology.IsBounded (Ω j) ∧ closure (Ω j) ⊆ D) ∧
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ Q : frontier D,
          ‖(Q : Rn (d + 1)) - (Λ j Q : Rn (d + 1))‖ < ε) ∧
        -- (iii) Finite covering by coordinate cylinders `(Z_k, φ_k)` and shrunk cylinders `Z_k^*`
        (∃ (N : ℕ) (Z Zstar : Fin N → CoordCylinder d)
            (φ : Fin N → Rn d → ℝ) (φApprox : Fin N → ℕ → Rn d → ℝ),
          frontier D ⊆ ⋃ k : Fin N, (Zstar k).set ∧
          ∀ k : Fin N,
            (Zstar k).A = (Z k).A ∧
            (Zstar k).r < (Z k).r ∧
            (Zstar k).h < (Z k).h ∧
            IsLipschitzChart D (Z k) (φ k) ∧
            (∀ j : ℕ, IsSmoothChart (Ω j) (Zstar k) (φApprox k j)) ∧
            (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Metric.ball 0 (Zstar k).r,
              |φApprox k j x - φ k x| < ε) ∧
            (∀ j : ℕ, ∀ x ∈ Metric.ball 0 (Zstar k).r,
              ENNReal.ofReal ‖fderiv ℝ (φApprox k j) x‖ ≤
                eLpNorm (fun y => fderiv ℝ (φ k) y) ⊤
                  (volume.restrict (Metric.ball 0 (Z k).r))) ∧
            (∀ᵐ x ∂(volume.restrict (Metric.ball 0 (Zstar k).r)),
              Tendsto (fun j => fderiv ℝ (φApprox k j) x) atTop (𝓝 (fderiv ℝ (φ k) x))) ∧
            (∀ q : ℝ, 1 ≤ q →
              Tendsto (fun j => ∫ x in Metric.ball 0 (Zstar k).r,
                ‖fderiv ℝ (φApprox k j) x - fderiv ℝ (φ k) x‖ ^ q) atTop (𝓝 0))) ∧
        -- (iv) Surface measure Jacobians `ω_j`
        (∃ (m M : ℝ) (ω : ℕ → Rn (d + 1) → ℝ),
          0 < m ∧ m ≤ M ∧
          (∀ j, ∀ Q ∈ frontier D, m ≤ ω j Q ∧ ω j Q ≤ M) ∧
          (∀ j, ∀ E ⊆ frontier D, MeasurableSet E →
            ∫⁻ Q in E, ENNReal.ofReal (ω j Q) ∂(μHE[d]) =
              (μHE[d]) ((liftHomeo (Λ j)) '' E)) ∧
          (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
            Tendsto (fun j => ω j Q) atTop (𝓝 1)) ∧
          (∀ q : ℝ, 1 ≤ q →
            Tendsto (fun j => ∫ Q in frontier D, |ω j Q - 1| ^ q ∂(μHE[d]))
              atTop (𝓝 0))) ∧
        -- (v) Outward unit normal vectors `N` and `N_j`
        (∃ (normD : Rn (d + 1) → Rn (d + 1)) (normΩ : ℕ → Rn (d + 1) → Rn (d + 1)),
          (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)), IsUnitOutwardNormal D Q (normD Q)) ∧
          (∀ j, ∀ P ∈ frontier (Ω j), IsUnitOutwardNormal (Ω j) P (normΩ j P)) ∧
          (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
            Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q))) ∧
          (∀ q : ℝ, 1 ≤ q →
            Tendsto (fun j => ∫ Q in frontier D,
              ‖normΩ j (liftHomeo (Λ j) Q) - normD Q‖ ^ q ∂(μHE[d]))
              atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_499930
