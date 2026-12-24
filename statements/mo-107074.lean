import Mathlib

/-!
MathOverflow 107074: Strake's splitting theorem for nonnegative complex sectional curvature.

Strake's splitting theorem states that if (M^n, g) is an open (complete, connected,
noncompact) Riemannian manifold with sectional curvature K ≥ 0 and soul Σ^k, and the
normal holonomy group of Σ is trivial, then M splits isometrically as Σ × ℝ^{n-k},
where ℝ^{n-k} carries a complete metric with K ≥ 0. Since nonnegative complex sectional
curvature K_ℂ ≥ 0 implies K ≥ 0 (strictly for n ≥ 4), the question asks whether an open
manifold with n ≥ 4, K_ℂ ≥ 0, and trivial normal holonomy of Σ splits isometrically into
Σ × ℝ^{n-k}, where ℝ^{n-k} carries a complete metric with K_ℂ ≥ 0.

Here we use the Riemann (0,4)-tensor sign convention
  R_{ijkl} = ∑_m g_{lm} (∂_i Γ^m_{jk} - ∂_j Γ^m_{ik} + ∑_p (Γ^m_{ip} Γ^p_{jk} - Γ^m_{jp} Γ^p_{ik})),
under which the unit round sphere satisfies R_{0110} = g_{00} g_{11} > 0 and K_ℂ ≥ 0 is
  Re(R(X, Y, Ȳ, X̄)) ≥ 0   for all X, Y ∈ T_p M ⊗ ℂ.

Source: https://mathoverflow.net/questions/107074
-/

open scoped BigOperators ContDiff Classical

namespace OMA.S_mo_107074

/-- Coordinate partial derivative in the k-th standard basis direction. -/
noncomputable def partialDir {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

/-- Christoffel symbols Γ^k_{ij}(x) of a coordinate metric g. -/
noncomputable def christoffel {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ k m *
    (partialDir i (fun y => g y j m) x +
     partialDir j (fun y => g y i m) x -
     partialDir m (fun y => g y i j) x)

/-- Riemann (0,4)-curvature tensor R_{ijkl}(x) = g(R(∂_i, ∂_j)∂_k, ∂_l).
For the unit round sphere S^n in stereographic coordinates, R_{0110} = g_{00} g_{11}. -/
noncomputable def riem04 {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j k l : Fin n) : ℝ :=
  ∑ m : Fin n, g x l m *
    (partialDir i (fun y => christoffel g y m j k) x -
     partialDir j (fun y => christoffel g y m i k) x +
     ∑ p : Fin n,
       (christoffel g x m i p * christoffel g x p j k -
        christoffel g x m j p * christoffel g x p i k))

/-- Nonnegative complex sectional curvature at x: Re(R(X, Y, conj Y, conj X)) ≥ 0
for all complexified tangent vectors X, Y ∈ ℂ^n. -/
def NonnegComplexSecAt {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ X Y : Fin n → ℂ,
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (riem04 g x i j k l : ℂ) * X i * Y j * starRingEnd ℂ (Y k) * starRingEnd ℂ (X l)).re

/-- A smooth, connected, noncompact Riemannian n-manifold (without boundary) given by a
countable smooth atlas and compatible smooth positive-definite metric tensors. -/
structure OpenRiemManifold (M : Type) [TopologicalSpace M] (n : ℕ) where
  charts : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
  cover : ∀ p : M, ∃ a : ℕ, p ∈ (charts a).source
  transSmooth : ∀ a b : ℕ,
    ContDiffOn ℝ ∞ ((charts b) ∘ (charts a).symm)
      ((charts a).target ∩ (charts a).symm ⁻¹' (charts b).source)
  g : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  g_symm : ∀ a x, x ∈ (charts a).target → (g a x).IsSymm
  g_posDef : ∀ a x, x ∈ (charts a).target → (g a x).PosDef
  g_smooth : ∀ a i j, ContDiffOn ℝ ∞ (fun x => g a x i j) (charts a).target
  g_compat : ∀ a b x,
    x ∈ (charts a).target →
    (charts a).symm x ∈ (charts b).source →
    ∀ i j : Fin n,
      g a x i j = ∑ p : Fin n, ∑ q : Fin n,
        fderiv ℝ ((charts b) ∘ (charts a).symm) x (EuclideanSpace.single i 1) p *
        g b ((charts b) ((charts a).symm x)) p q *
        fderiv ℝ ((charts b) ∘ (charts a).symm) x (EuclideanSpace.single j 1) q

/-- Squared speed of a curve γ at time t computed in an active chart. -/
noncomputable def speedSq {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (γ : ℝ → M) (t : ℝ) : ℝ :=
  if h : ∃ a : ℕ, γ t ∈ (R.charts a).source then
    let a := Classical.choose h
    let v := derivWithin (R.charts a ∘ γ) (Set.Icc (0 : ℝ) 1) t
    ∑ i : Fin n, ∑ j : Fin n, R.g a (R.charts a (γ t)) i j * v i * v j
  else 0

/-- A C¹ curve γ : [0, 1] → M. -/
def IsC1Curve {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : ℕ, γ t ∈ (R.charts a).source →
    ContDiffWithinAt ℝ 1 (R.charts a ∘ γ) (Set.Icc (0 : ℝ) 1) t

/-- Riemannian length of a curve γ on [0, 1]. -/
noncomputable def curveLen {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (speedSq R γ t)

/-- Riemannian distance between p and q as the infimum of lengths of C¹ curves. -/
noncomputable def riemDist {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (p q : M) : ℝ :=
  sInf { L : ℝ | ∃ γ : ℝ → M, IsC1Curve R γ ∧ γ 0 = p ∧ γ 1 = q ∧ curveLen R γ = L }

/-- Metric completeness of a Riemannian manifold. -/
def IsComplete {M : Type} [TopologicalSpace M] {n : ℕ} (R : OpenRiemManifold M n) : Prop :=
  ∀ u : ℕ → M,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → riemDist R (u i) (u j) < ε) →
    ∃ p : M, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → riemDist R (u i) p < ε

/-- Metric completeness of a smooth Riemannian metric gF on ℝ^d. -/
def IsCompleteEucl {d : ℕ}
    (gF : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  let lenF : (ℝ → EuclideanSpace ℝ (Fin d)) → ℝ := fun γ =>
    ∫ t in (0 : ℝ)..1,
      let v := derivWithin γ (Set.Icc (0 : ℝ) 1) t
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, gF (γ t) i j * v i * v j)
  let distF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun p q =>
    sInf { L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = p ∧ γ 1 = q ∧ lenF γ = L }
  ∀ u : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → distF (u i) (u j) < ε) →
    ∃ p : EuclideanSpace ℝ (Fin d), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → distF (u i) p < ε

/-- Chart a is a submanifold chart adapted to the k-dimensional submanifold N. -/
def IsAdaptedChart {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (k : ℕ) (N : Set M) (a : ℕ) : Prop :=
  N ∩ (R.charts a).source =
    (R.charts a).symm '' { x ∈ (R.charts a).target | ∀ j : Fin n, k ≤ j.val → x j = 0 }

/-- N is a k-dimensional soul of the open manifold M: a nonempty compact connected
boundaryless smooth embedded submanifold that is totally convex, totally geodesic,
and a strong deformation retract of M. -/
def IsSoul {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (k : ℕ) (N : Set M) : Prop :=
  N.Nonempty ∧ IsCompact N ∧ IsConnected N ∧
  (∀ p ∈ N, ∃ a : ℕ, p ∈ (R.charts a).source ∧ IsAdaptedChart R k N a) ∧
  (∀ a : ℕ, IsAdaptedChart R k N a →
    ∀ x ∈ (R.charts a).target, (∀ j : Fin n, k ≤ j.val → x j = 0) →
    ∀ i j m : Fin n, i.val < k → j.val < k → k ≤ m.val →
      christoffel (R.g a) x m i j = 0) ∧
  (∀ p ∈ N, ∀ q ∈ N, ∀ γ : ℝ → M,
    IsC1Curve R γ → γ 0 = p → γ 1 = q → curveLen R γ = riemDist R p q →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ N) ∧
  (∃ H : ℝ × M → M, Continuous H ∧
    (∀ p : M, H (0, p) = p) ∧
    (∀ p : M, H (1, p) ∈ N) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ N, H (t, q) = q))

/-- Trivial normal holonomy of the k-dimensional soul N: every normal-parallel vector
field along any piecewise C¹ loop in N returns to its initial vector. -/
def HasTrivialNormalHolonomy {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (k : ℕ) (N : Set M) : Prop :=
  ∀ (m : ℕ) (s : Fin (m + 1) → ℝ) (γ : ℝ → M) (V : ℕ → ℝ → Fin n → ℝ),
    s 0 = 0 →
    s ⟨m, Nat.lt_succ_self m⟩ = 1 →
    StrictMono s →
    ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
    γ 0 = γ 1 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ N) →
    (∀ r : Fin m, ∀ t ∈ Set.Icc (s r.castSucc) (s r.succ), ∀ a : ℕ,
      γ t ∈ (R.charts a).source →
      ContDiffWithinAt ℝ 1 (R.charts a ∘ γ) (Set.Icc (s r.castSucc) (s r.succ)) t ∧
      ∀ j : Fin n, ContDiffWithinAt ℝ 1 (fun u => V a u j) (Set.Icc (s r.castSucc) (s r.succ)) t) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℕ,
      γ t ∈ (R.charts a).source → γ t ∈ (R.charts b).source →
      ∀ p : Fin n, V b t p = ∑ i : Fin n,
        fderiv ℝ ((R.charts b) ∘ (R.charts a).symm) (R.charts a (γ t))
          (EuclideanSpace.single i 1) p * V a t i) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : ℕ,
      IsAdaptedChart R k N a → γ t ∈ (R.charts a).source →
      ∀ i : Fin n, i.val < k →
        ∑ j : Fin n, R.g a (R.charts a (γ t)) i j * V a t j = 0) →
    (∀ r : Fin m, ∀ t ∈ Set.Icc (s r.castSucc) (s r.succ), ∀ a : ℕ,
      IsAdaptedChart R k N a → γ t ∈ (R.charts a).source →
      let x := R.charts a (γ t)
      let v := derivWithin (R.charts a ∘ γ) (Set.Icc (s r.castSucc) (s r.succ)) t
      ∀ w : Fin n → ℝ,
        (∀ i : Fin n, i.val < k → ∑ j : Fin n, R.g a x i j * w j = 0) →
        ∑ p : Fin n, ∑ j : Fin n, R.g a x p j * w p *
          (derivWithin (fun u => V a u j) (Set.Icc (s r.castSucc) (s r.succ)) t +
           ∑ i : Fin n, ∑ l : Fin n, christoffel (R.g a) x j i l * v i * V a t l) = 0) →
    ∀ a : ℕ, γ 0 ∈ (R.charts a).source → V a 1 = V a 0

/-- M splits isometrically as N × (ℝ^{n-k}, gF) for a complete smooth metric gF on ℝ^{n-k}
with nonnegative complex sectional curvature. -/
def SplitsIsometrically {M : Type} [TopologicalSpace M] {n : ℕ}
    (R : OpenRiemManifold M n) (k : ℕ) (N : Set M) : Prop :=
  ∃ (gF : EuclideanSpace ℝ (Fin (n - k)) → Matrix (Fin (n - k)) (Fin (n - k)) ℝ)
    (Φ : M ≃ N × EuclideanSpace ℝ (Fin (n - k))),
    (∀ y, (gF y).IsSymm) ∧
    (∀ y, (gF y).PosDef) ∧
    (∀ i j, ContDiff ℝ ∞ (fun y => gF y i j)) ∧
    IsCompleteEucl gF ∧
    (∀ y, NonnegComplexSecAt gF y) ∧
    (∀ a b : ℕ, IsAdaptedChart R k N b →
      let U := { x ∈ (R.charts a).target | (Φ ((R.charts a).symm x)).1.val ∈ (R.charts b).source }
      let φ₁ := fun x => R.charts b (Φ ((R.charts a).symm x)).1.val
      let φ₂ := fun x => (Φ ((R.charts a).symm x)).2
      ContDiffOn ℝ ∞ φ₁ U ∧ ContDiffOn ℝ ∞ φ₂ U ∧
      (∀ x ∈ U, ∀ i j : Fin n,
        R.g a x i j =
          (∑ p : Fin n, ∑ q : Fin n,
            fderiv ℝ φ₁ x (EuclideanSpace.single i 1) p *
            R.g b (φ₁ x) p q *
            fderiv ℝ φ₁ x (EuclideanSpace.single j 1) q) +
          (∑ r : Fin (n - k), ∑ s : Fin (n - k),
            fderiv ℝ φ₂ x (EuclideanSpace.single i 1) r *
            gF (φ₂ x) r s *
            fderiv ℝ φ₂ x (EuclideanSpace.single j 1) s))) ∧
    (∀ (a b : ℕ) (hb : IsAdaptedChart R k N b),
      let embed : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun u =>
        WithLp.toLp 2 (fun j : Fin n => if h : j.val < k then u ⟨j.val, h⟩ else 0)
      let W : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
        { z | embed z.1 ∈ (R.charts b).target }
      let invChart : (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) →
          EuclideanSpace ℝ (Fin n) := fun z =>
        if hz : embed z.1 ∈ (R.charts b).target then
          have hmem : (R.charts b).symm (embed z.1) ∈ N := by
            have hset : (R.charts b).symm (embed z.1) ∈ N ∩ (R.charts b).source := by
              rw [hb]
              exact ⟨embed z.1, ⟨hz, fun j hj => by simp [embed, Nat.not_lt.mpr hj]⟩, rfl⟩
            exact hset.1
          R.charts a (Φ.symm (⟨(R.charts b).symm (embed z.1), hmem⟩, z.2))
        else 0
      ∀ z (hz : z ∈ W),
        Φ.symm (⟨(R.charts b).symm (embed z.1), by
          have hset : (R.charts b).symm (embed z.1) ∈ N ∩ (R.charts b).source := by
            rw [hb]
            exact ⟨embed z.1, ⟨hz, fun j hj => by simp [embed, Nat.not_lt.mpr hj]⟩, rfl⟩
          exact hset.1⟩, z.2) ∈ (R.charts a).source →
        ContDiffAt ℝ ∞ invChart z)

/-- Question (MO 107074): Does every open Riemannian n-manifold (n ≥ 4) with nonnegative
complex sectional curvature and a soul N^k having trivial normal holonomy split isometrically
as N × ℝ^{n-k}, where ℝ^{n-k} carries a complete metric with nonnegative complex sectional
curvature? -/
theorem main :
    ∀ (n k : ℕ), 4 ≤ n → k < n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [SecondCountableTopology M] (_ : ¬ CompactSpace M)
      (R : OpenRiemManifold M n) (N : Set M),
      IsComplete R →
      (∀ a : ℕ, ∀ x ∈ (R.charts a).target, NonnegComplexSecAt (R.g a) x) →
      IsSoul R k N →
      HasTrivialNormalHolonomy R k N →
      SplitsIsometrically R k N := by
  sorry

end OMA.S_mo_107074
