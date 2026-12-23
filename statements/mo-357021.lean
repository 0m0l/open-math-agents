import Mathlib

/-!
MathOverflow 357021: Stability of bubbles under the harmonic map heat flow.

Let S be a compact smooth Riemannian surface and M a compact smooth three-dimensional
Riemannian manifold. Let Φ : S × [0, ∞) → M be Struwe's weak global solution to the
harmonic map heat flow with smooth initial data φ : S → M. Except at finitely many
points in space-time, Φ is smooth and satisfies ∂_t Φ = τ(Φ), and at each singular
point a non-constant harmonic map S² → M bubbles off in the sense of Struwe (1985).

Given a sequence of smooth maps φ_k → φ in C^∞, Struwe weak global solutions Φ_k
with initial data φ_k, singularities (x_k, t_k) ∈ S × (0, T] with (x_k, t_k) → (x, T)
at which harmonic bubbles u_k : S² → M form, and assuming u_k → u in C^∞ to a
harmonic map u : S² → M, the question asks whether Φ necessarily has a bubble of u
at (x, T).

Source: https://mathoverflow.net/questions/357021
-/

open scoped BigOperators ContDiff Topology Classical
open Filter

namespace OMA.S_mo_357021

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

/-- Laplace-Beltrami operator Δ_g u = g^{ij} (∂_i ∂_j u - Γ^k_{ij} ∂_k u). -/
noncomputable def laplaceBeltrami {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j *
    (partialDir i (partialDir j u) x -
     ∑ k : Fin n, christoffel g x k i j * partialDir k u x)

/-- γ-th component of the tension field τ(u) in local charts around x ∈ S and u(x) ∈ M. -/
noncomputable def tensionComp {ns nm : ℕ}
    (gS : EuclideanSpace ℝ (Fin ns) → Matrix (Fin ns) (Fin ns) ℝ)
    (gM : EuclideanSpace ℝ (Fin nm) → Matrix (Fin nm) (Fin nm) ℝ)
    (u : EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin nm))
    (x : EuclideanSpace ℝ (Fin ns)) (γ : Fin nm) : ℝ :=
  laplaceBeltrami gS (fun y => u y γ) x +
  ∑ i : Fin ns, ∑ j : Fin ns, ∑ α : Fin nm, ∑ β : Fin nm,
    (gS x)⁻¹ i j * christoffel gM (u x) γ α β *
    partialDir i (fun y => u y α) x * partialDir j (fun y => u y β) x

/-- Pointwise Dirichlet energy density (1/2) gS^{ij} gM_{αβ}(u) ∂_i u^α ∂_j u^β. -/
noncomputable def energyDensity {ns nm : ℕ}
    (gS : EuclideanSpace ℝ (Fin ns) → Matrix (Fin ns) (Fin ns) ℝ)
    (gM : EuclideanSpace ℝ (Fin nm) → Matrix (Fin nm) (Fin nm) ℝ)
    (u : EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin nm))
    (x : EuclideanSpace ℝ (Fin ns)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin ns, ∑ j : Fin ns, ∑ α : Fin nm, ∑ β : Fin nm,
    (gS x)⁻¹ i j * gM (u x) α β *
    partialDir i (fun y => u y α) x * partialDir j (fun y => u y β) x

/-- Inverse stereographic projection ℝ² → S² ⊂ ℝ³. -/
noncomputable def stereoInv (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let r2 := y 0 * y 0 + y 1 * y 1
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => 2 * y 0 / (1 + r2)
    | ⟨1, _⟩ => 2 * y 1 / (1 + r2)
    | ⟨2, _⟩ => (r2 - 1) / (1 + r2))

/-- The unit 2-sphere S² ⊂ ℝ³. -/
abbrev Sphere2 : Type := { z : EuclideanSpace ℝ (Fin 3) // ‖z‖ = 1 }

/-- South-pole inverse stereographic chart ℝ² → S². -/
noncomputable def stereoSouth (y : EuclideanSpace ℝ (Fin 2)) : Sphere2 :=
  ⟨stereoInv y, by
    have hne : 1 + y 0 * y 0 + y 1 * y 1 ≠ 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 3, (stereoInv y i) ^ 2 = 1 := by
      simp [Fin.sum_univ_three, stereoInv]
      field_simp [hne]
      ring
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_one]⟩

/-- North-pole inverse stereographic chart ℝ² → S². -/
noncomputable def stereoNorth (y : EuclideanSpace ℝ (Fin 2)) : Sphere2 :=
  ⟨WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => (stereoInv y) 0
    | ⟨1, _⟩ => (stereoInv y) 1
    | ⟨2, _⟩ => -(stereoInv y) 2), by
    have hne : 1 + y 0 * y 0 + y 1 * y 1 ≠ 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 3, (WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => (stereoInv y) 0
        | ⟨1, _⟩ => (stereoInv y) 1
        | ⟨2, _⟩ => -(stereoInv y) 2) i) ^ 2 = 1 := by
      simp [Fin.sum_univ_three, stereoInv]
      field_simp [hne]
      ring
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_one]⟩

/-- Round metric on ℝ² pulled back from the unit 2-sphere via inverse stereographic projection. -/
noncomputable def roundSphereMetric (y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := 4 / (1 + y 0 * y 0 + y 1 * y 1) ^ 2
  Matrix.of (fun i j => if i = j then s else 0)

/-- A finite smooth Riemannian atlas on a compact manifold, with a smooth partition of unity
and a compactly contained shrinking cover. -/
structure ClosedRiemManifold (X : Type) [TopologicalSpace X] (n : ℕ) where
  k : ℕ
  charts : Fin k → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))
  cover : ∀ p : X, ∃ a : Fin k, p ∈ (charts a).source
  transSmooth : ∀ a b : Fin k,
    ContDiffOn ℝ ∞ ((charts b) ∘ (charts a).symm)
      ((charts a).target ∩ (charts a).symm ⁻¹' (charts b).source)
  g : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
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
  compactSet : Fin k → Set X
  compactSet_compact : ∀ a : Fin k, IsCompact (compactSet a)
  compactSet_sub : ∀ a : Fin k, compactSet a ⊆ (charts a).source
  compactSet_cover : ∀ p : X, ∃ a : Fin k, p ∈ compactSet a
  pou : Fin k → X → ℝ
  pou_nonneg : ∀ a p, 0 ≤ pou a p
  pou_supp : ∀ a, tsupport (pou a) ⊆ (charts a).source
  pou_sum : ∀ p, ∑ a : Fin k, pou a p = 1
  pou_smooth : ∀ a b, ContDiffOn ℝ ∞ (pou a ∘ (charts b).symm) (charts b).target

/-- Smoothness of a map u : S → M in the atlases of S and M. -/
def IsSmoothMap {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    (RS : ClosedRiemManifold S 2) (RM : ClosedRiemManifold M 3) (u : S → M) : Prop :=
  Continuous u ∧
  ∀ a : Fin RS.k, ∀ b : Fin RM.k,
    ContDiffOn ℝ ∞ ((RM.charts b) ∘ u ∘ (RS.charts a).symm)
      ((RS.charts a).target ∩ (u ∘ (RS.charts a).symm) ⁻¹' (RM.charts b).source)

/-- Global Dirichlet energy of a map u : S → M computed via the partition of unity. -/
noncomputable def totalEnergy {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    (RS : ClosedRiemManifold S 2) (RM : ClosedRiemManifold M 3) (u : S → M) : ℝ :=
  ∑ a : Fin RS.k, ∫ x in (RS.charts a).target,
    RS.pou a ((RS.charts a).symm x) *
    Real.sqrt ((RS.g a x).det) *
    (if h : ∃ b : Fin RM.k, u ((RS.charts a).symm x) ∈ (RM.charts b).source then
      let b := Classical.choose h
      energyDensity (RS.g a) (RM.g b) ((RM.charts b) ∘ u ∘ (RS.charts a).symm) x
    else 0)

/-- Smoothness of a map u : S² → M, checked in stereographic charts from both poles. -/
def IsSmoothSphereMap {M : Type} [TopologicalSpace M]
    (RM : ClosedRiemManifold M 3) (u : Sphere2 → M) : Prop :=
  Continuous u ∧
  ∀ b : Fin RM.k,
    ContDiffOn ℝ ∞ ((RM.charts b) ∘ u ∘ stereoSouth) ((u ∘ stereoSouth) ⁻¹' (RM.charts b).source) ∧
    ContDiffOn ℝ ∞ ((RM.charts b) ∘ u ∘ stereoNorth) ((u ∘ stereoNorth) ⁻¹' (RM.charts b).source)

/-- Harmonic map S² → M: smooth and vanishing tension field in both stereographic charts. -/
def IsHarmonicSphereMap {M : Type} [TopologicalSpace M]
    (RM : ClosedRiemManifold M 3) (u : Sphere2 → M) : Prop :=
  IsSmoothSphereMap RM u ∧
  ∀ y : EuclideanSpace ℝ (Fin 2), ∀ b : Fin RM.k, ∀ γ : Fin 3,
    (u (stereoSouth y) ∈ (RM.charts b).source →
      tensionComp roundSphereMetric (RM.g b) (fun w => RM.charts b (u (stereoSouth w))) y γ = 0) ∧
    (u (stereoNorth y) ∈ (RM.charts b).source →
      tensionComp roundSphereMetric (RM.g b) (fun w => RM.charts b (u (stereoNorth w))) y γ = 0)

/-- C^∞ convergence of a sequence of smooth maps φ_k → φ between compact manifolds S and M. -/
def TendstoCInf {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    (RS : ClosedRiemManifold S 2) (RM : ClosedRiemManifold M 3)
    (φs : ℕ → S → M) (φ : S → M) : Prop :=
  (∀ x : S, Tendsto (fun k => φs k x) atTop (𝓝 (φ x))) ∧
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (a : Fin RS.k) (b : Fin RM.k) (x : EuclideanSpace ℝ (Fin 2)),
      (RS.charts a).symm x ∈ RS.compactSet a →
      φ ((RS.charts a).symm x) ∈ (RM.charts b).source →
      φs k ((RS.charts a).symm x) ∈ (RM.charts b).source ∧
      ‖iteratedFDeriv ℝ d ((RM.charts b) ∘ φs k ∘ (RS.charts a).symm) x -
       iteratedFDeriv ℝ d ((RM.charts b) ∘ φ ∘ (RS.charts a).symm) x‖ < ε

/-- C^∞ convergence of a sequence of smooth sphere maps u_k → u on S². -/
def TendstoSphereCInf {M : Type} [TopologicalSpace M]
    (RM : ClosedRiemManifold M 3) (us : ℕ → Sphere2 → M) (u : Sphere2 → M) : Prop :=
  (∀ z : Sphere2, Tendsto (fun k => us k z) atTop (𝓝 (u z))) ∧
  ∀ (d : ℕ) (ε R : ℝ), 0 < ε → 0 < R → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (b : Fin RM.k) (y : EuclideanSpace ℝ (Fin 2)), ‖y‖ ≤ R →
      (u (stereoSouth y) ∈ (RM.charts b).source →
        us k (stereoSouth y) ∈ (RM.charts b).source ∧
        ‖iteratedFDeriv ℝ d (fun w => RM.charts b (us k (stereoSouth w))) y -
         iteratedFDeriv ℝ d (fun w => RM.charts b (u (stereoSouth w))) y‖ < ε) ∧
      (u (stereoNorth y) ∈ (RM.charts b).source →
        us k (stereoNorth y) ∈ (RM.charts b).source ∧
        ‖iteratedFDeriv ℝ d (fun w => RM.charts b (us k (stereoNorth w))) y -
         iteratedFDeriv ℝ d (fun w => RM.charts b (u (stereoNorth w))) y‖ < ε)

/-- Φ forms a bubble of the harmonic map u : S² → M at (x, T) in the sense of Struwe (1985):
there exist x_m → x, t_m → T (with 0 < t_m ≤ T), r_m ↓ 0, and a chart around x with a
linear identification A : ℝ² ≃ₗ[ℝ] ℝ² pulling back gS(x) to the Euclidean inner product such
that the rescaled slices y ↦ Φ(ψ⁻¹(ψ(x_m) + r_m A y), t_m) converge in C^∞_{loc}(ℝ², M)
to u ∘ stereoSouth. -/
def HasBubbleAt {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    (RS : ClosedRiemManifold S 2) (RM : ClosedRiemManifold M 3)
    (Φ : S → ℝ → M) (x : S) (T : ℝ) (u : Sphere2 → M) : Prop :=
  ∃ (a : Fin RS.k) (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (xm : ℕ → S) (tm rm : ℕ → ℝ),
    x ∈ (RS.charts a).source ∧
    (∀ v w : EuclideanSpace ℝ (Fin 2),
      ∑ i : Fin 2, ∑ j : Fin 2,
        RS.g a (RS.charts a x) i j * (A v) i * (A w) j = v 0 * w 0 + v 1 * w 1) ∧
    Tendsto xm atTop (𝓝 x) ∧
    Tendsto tm atTop (𝓝 T) ∧
    (∀ m, 0 < tm m ∧ tm m ≤ T) ∧
    (∀ m, 0 < rm m) ∧
    Tendsto rm atTop (𝓝 0) ∧
    (∀ m, xm m ∈ (RS.charts a).source) ∧
    (∀ (d : ℕ) (ε R : ℝ), 0 < ε → 0 < R → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ∀ (b : Fin RM.k) (y : EuclideanSpace ℝ (Fin 2)), ‖y‖ ≤ R →
        let q := RS.charts a (xm m) + rm m • A y
        q ∈ (RS.charts a).target ∧
        (u (stereoSouth y) ∈ (RM.charts b).source →
          Φ ((RS.charts a).symm q) (tm m) ∈ (RM.charts b).source ∧
          ‖iteratedFDeriv ℝ d
              (fun w => RM.charts b (Φ ((RS.charts a).symm (RS.charts a (xm m) + rm m • A w)) (tm m))) y -
           iteratedFDeriv ℝ d
              (fun w => RM.charts b (u (stereoSouth w))) y‖ < ε))

/-- Struwe's weak global solution to the harmonic map heat flow on S × [0, ∞) → M
with smooth initial data φ : S → M and finite singular set `sing`. -/
structure StruweFlow {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    (RS : ClosedRiemManifold S 2) (RM : ClosedRiemManifold M 3) (φ : S → M) where
  Φ : S → ℝ → M
  sing : Finset (S × ℝ)
  sing_pos : ∀ p ∈ sing, 0 < p.2
  init : ∀ x : S, Φ x 0 = φ x
  smooth_away : ∀ (a : Fin RS.k) (b : Fin RM.k) (x₀ : S) (t₀ : ℝ),
    0 ≤ t₀ → (x₀, t₀) ∉ sing →
    x₀ ∈ (RS.charts a).source → Φ x₀ t₀ ∈ (RM.charts b).source →
    ContDiffAt ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => RM.charts b (Φ ((RS.charts a).symm p.1) p.2))
      (RS.charts a x₀, t₀)
  heat_eq : ∀ (x₀ : S) (t₀ : ℝ), 0 < t₀ → (x₀, t₀) ∉ sing →
    ∀ (a : Fin RS.k) (b : Fin RM.k),
      x₀ ∈ (RS.charts a).source → Φ x₀ t₀ ∈ (RM.charts b).source →
      ∀ γ : Fin 3,
        deriv (fun t => RM.charts b (Φ x₀ t) γ) t₀ =
          tensionComp (RS.g a) (RM.g b)
            (fun y => RM.charts b (Φ ((RS.charts a).symm y) t₀)) (RS.charts a x₀) γ
  energy_noninc : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    totalEnergy RS RM (fun x => Φ x t) ≤ totalEnergy RS RM (fun x => Φ x s)
  sing_bubble : ∀ p ∈ sing,
    ∃ u : Sphere2 → M, IsHarmonicSphereMap RM u ∧
      (∃ z₁ z₂ : Sphere2, u z₁ ≠ u z₂) ∧
      HasBubbleAt RS RM Φ p.1 p.2 u

/-- Question (MO 357021): Are bubbles of Struwe's harmonic map heat flow S × [0, ∞) → M³
stable under C^∞ perturbations of the initial data? -/
theorem main :
    ∀ (S M : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
      [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      (RS : ClosedRiemManifold S 2) (RM : ClosedRiemManifold M 3)
      (φ : S → M) (_ : IsSmoothMap RS RM φ)
      (F : StruweFlow RS RM φ)
      (φs : ℕ → S → M) (_ : ∀ k, IsSmoothMap RS RM (φs k))
      (_ : TendstoCInf RS RM φs φ)
      (Fs : ∀ k, StruweFlow RS RM (φs k))
      (T : ℝ) (_ : 0 < T)
      (xk : ℕ → S) (tk : ℕ → ℝ) (x : S)
      (_ : ∀ k, (xk k, tk k) ∈ (Fs k).sing ∧ tk k ≤ T)
      (_ : Tendsto xk atTop (𝓝 x))
      (_ : Tendsto tk atTop (𝓝 T))
      (uk : ℕ → Sphere2 → M) (u : Sphere2 → M)
      (_ : ∀ k, IsHarmonicSphereMap RM (uk k) ∧ HasBubbleAt RS RM (Fs k).Φ (xk k) (tk k) (uk k))
      (_ : IsHarmonicSphereMap RM u)
      (_ : TendstoSphereCInf RM uk u),
      HasBubbleAt RS RM F.Φ x T u := by
  sorry

end OMA.S_mo_357021
