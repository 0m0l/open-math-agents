import Mathlib.Geometry.Manifold.Instances.Real

open scoped ContDiff Manifold

universe u v

namespace OMA.S_mo_343952

/-- A group `G` acts smoothly on an `n`-dimensional smooth manifold `M` when every group element
acts by a `C^∞` map. -/
def IsSmoothAction (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (G : Type v) [Group G] [MulAction G M] : Prop :=
  ∀ g : G, ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : M => g • x)

/-- Local coordinate representation of a pointwise complex `k`-form in `chartAt` at `x₀`. -/
noncomputable def chartRepr (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {k : ℕ}
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ)
    (x₀ : M) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℂ :=
  (α ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm u)).compContinuousLinearMap
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm u)

/-- Smoothness of a pointwise complex `k`-form on a subset `U ⊆ M`. -/
def IsSmoothFormOn (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {k : ℕ} (U : Set M)
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
  ∀ x₀ ∈ U, ContDiffOn ℝ ∞ (chartRepr n α x₀)
    ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).target ∩
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm ⁻¹' U)

/-- A global smooth complex differential `k`-form `α ∈ Ω^k(M; ℂ)`. -/
structure DiffForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (k : ℕ) where
  toFun : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ
  smooth : ∀ x₀ : M, ContDiffOn ℝ ∞ (chartRepr n toFun x₀)
    (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target

/-- Pointwise exterior derivative `(dα)_x(v₀, ..., v_k)` of a complex `k`-form on `M`. -/
noncomputable def extDerivVal (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {k : ℕ}
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ)
    (x : M) (v : Fin (k + 1) → TangentSpace (𝓡 n) x) : ℂ :=
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  let w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
    fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)
  ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) *
    (fderiv ℝ (chartRepr n α x) (e x) (w j)) (j.removeNth w)

/-- The fixed-point locus `M^g = {x ∈ M | g • x = x}`. -/
def fixedSet {M : Type u} {G : Type v} [Group G] [MulAction G M] (g : G) : Set M :=
  {x : M | g • x = x}

/-- The tangent space `T_x(M^g) = {v ∈ T_x M | d(g)_x v = v}` at a point `x ∈ M^g`. -/
noncomputable abbrev fixedTangent (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    (g : G) (x : fixedSet (M := M) g) : Submodule ℝ (TangentSpace (𝓡 n) x.1) :=
  LinearMap.ker
    ((Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) z)
        (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g • y) x.1) x.2 -
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x.1)).toLinearMap)

/-- A smooth complex differential `k`-form `α ∈ Ω^k(M^g; ℂ)` on the fixed-point submanifold
`M^g`. -/
structure FixedDiffForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    (g : G) (k : ℕ) where
  toFun : ∀ x : fixedSet (M := M) g, fixedTangent n g x [⋀^Fin k]→L[ℝ] ℂ
  smooth : ∀ x₀ : fixedSet (M := M) g, ∃ U : Set M, IsOpen U ∧ x₀.1 ∈ U ∧
    ∃ α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ,
      IsSmoothFormOn n U α ∧
      ∀ x : fixedSet (M := M) g, x.1 ∈ U →
        ∀ v : Fin k → fixedTangent n g x,
          toFun x v = α x.1 (fun i => (v i).1)

/-- The exterior derivative relation `β = dη` between `η ∈ Ω^k(M^g; ℂ)` and
`β ∈ Ω^(k+1)(M^g; ℂ)`. -/
def IsFixedExtDeriv (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    {g : G} {k : ℕ} (η : FixedDiffForm n M g k) (β : FixedDiffForm n M g (k + 1)) : Prop :=
  ∀ (x₀ : fixedSet (M := M) g) (U : Set M), IsOpen U → x₀.1 ∈ U →
    ∀ α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ,
      IsSmoothFormOn n U α →
      (∀ x : fixedSet (M := M) g, x.1 ∈ U →
        ∀ v : Fin k → fixedTangent n g x,
          η.toFun x v = α x.1 (fun i => (v i).1)) →
      ∀ v : Fin (k + 1) → fixedTangent n g x₀,
        β.toFun x₀ v = extDerivVal n α x₀.1 (fun i => (v i).1)

/-- `G`-invariance of a delocalized degree-`k` form `(φ_g)_{g ∈ G} ∈ (⨁_g Ω^k(M^g; ℂ))^G`
under the induced maps `h : M^g → M^(h g h⁻¹)`, i.e. `h^* φ_(h g h⁻¹) = φ_g`. -/
def IsDelocalizedInvariant (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    {k : ℕ} (φ : ∀ g : G, FixedDiffForm n M g k) : Prop :=
  ∀ (g h : G) (x : fixedSet (M := M) g)
    (hx' : h • x.1 ∈ fixedSet (M := M) (h * g * h⁻¹))
    (v : Fin k → fixedTangent n g x)
    (w : Fin k → fixedTangent n (h * g * h⁻¹) ⟨h • x.1, hx'⟩),
    (∀ i, (w i).1 = mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) x.1 (v i).1) →
    (φ (h * g * h⁻¹)).toFun ⟨h • x.1, hx'⟩ w = (φ g).toFun x v

/-- A delocalized equivariant even form `φ ∈ Ω^0_G(M) = (⨁_{g ∈ G} Ω^even(M^g; ℂ))^G`. -/
structure DelocEvenForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (G : Type v) [Group G] [MulAction G M] where
  comp : ∀ (g : G) (p : ℕ), FixedDiffForm n M g (2 * p)
  equivariant : ∀ p : ℕ, IsDelocalizedInvariant n (fun g => comp g p)

/-- A delocalized equivariant odd form `η ∈ (⨁_{g ∈ G} Ω^odd(M^g; ℂ))^G`. -/
structure DelocOddForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (G : Type v) [Group G] [MulAction G M] where
  comp : ∀ (g : G) (p : ℕ), FixedDiffForm n M g (2 * p + 1)
  equivariant : ∀ p : ℕ, IsDelocalizedInvariant n (fun g => comp g p)

/-- Exactness `φ = d_G η` of an even form `φ ∈ Ω^0_G(M)` in the delocalized de Rham complex. -/
def IsExactDelocEvenForm (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    (φ : DelocEvenForm n M G) : Prop :=
  (∀ (g : G) (x : fixedSet (M := M) g) (v : Fin 0 → fixedTangent n g x),
    (φ.comp g 0).toFun x v = 0) ∧
  ∃ η : DelocOddForm n M G, ∀ (g : G) (p : ℕ),
    IsFixedExtDeriv n (η.comp g p) (φ.comp g (p + 1))

/-- Evaluation of a matrix of complex `1`-forms `A ∈ Ω^1(M; gl_r(ℂ))` on a tangent vector. -/
noncomputable def evalConnForm (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (DiffForm n M 1))
    (x : M) (v : TangentSpace (𝓡 n) x) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of (fun a b => (A a b).toFun x (fun _ => v))

/-- The trivial connection `d` (zero connection `1`-form) on `M × ℂ^r`. -/
noncomputable def trivialConnForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (r : ℕ) :
    Matrix (Fin r) (Fin r) (DiffForm n M 1) :=
  Matrix.of (fun _ _ => ⟨fun _ => 0, fun _ => contDiffOn_const (c := 0)⟩)

/-- `G`-invariance `g^* A = ρ(g) A ρ(g)⁻¹` of a connection `∇ = d + A` on the trivial complex
`G`-vector bundle `E = M × ℂ^r` with fiber representation `ρ`. -/
def IsInvariantConnection (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    {r : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ)
    (A : Matrix (Fin r) (Fin r) (DiffForm n M 1)) : Prop :=
  ∀ (g : G) (x : M) (v : TangentSpace (𝓡 n) x),
    evalConnForm n A (g • x) (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g • y) x v) =
      (ρ g).1 * evalConnForm n A x v * (ρ g⁻¹).1

/-- Curvature `2`-form `Ω = dA + A ∧ A ∈ Ω^2(M; gl_r(ℂ))` of the connection `∇ = d + A`. -/
noncomputable def curvatureVal (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (DiffForm n M 1))
    (x : M) (v : Fin 2 → TangentSpace (𝓡 n) x) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of (fun a b => extDerivVal n (A a b).toFun x v) +
    (evalConnForm n A x (v 0) * evalConnForm n A x (v 1) -
      evalConnForm n A x (v 1) * evalConnForm n A x (v 0))

/-- Wedge product of a matrix-valued `k`-form and a matrix-valued `l`-form. -/
noncomputable def matFormWedge {r k l : ℕ} {V : Type u}
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin (k + l) → V) : Matrix (Fin r) (Fin r) ℂ :=
  (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin (k + l)),
      (Equiv.Perm.sign σ : ℤ) •
        (P (fun i => v (σ (Fin.castAdd l i))) *
          Q (fun j => v (σ (Fin.natAdd k j))))

/-- The `p`-fold exterior power `Ω^∧p` of the curvature `2`-form `Ω` at `x ∈ M`. -/
noncomputable def curvatureWedgePow (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (DiffForm n M 1)) (x : M) :
    ∀ p : ℕ, (Fin (2 * p) → TangentSpace (𝓡 n) x) → Matrix (Fin r) (Fin r) ℂ
  | 0 => fun _ => 1
  | p + 1 => matFormWedge (curvatureWedgePow n A x p) (curvatureVal n A x)

/-- Degree-`2p` component of the delocalized equivariant Chern character form
`ch_g(E, d + A) = tr(g · exp((i / (2π)) Ω_g)) ∈ Ω^even(M^g; ℂ)` on `M^g`. -/
noncomputable def equivariantChernCharVal (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {G : Type v} [Group G] [MulAction G M]
    {r : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ)
    (A : Matrix (Fin r) (Fin r) (DiffForm n M 1))
    (g : G) (p : ℕ) (x : fixedSet (M := M) g)
    (v : Fin (2 * p) → fixedTangent n g x) : ℂ :=
  ((p.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ p *
    ((ρ g).1 * curvatureWedgePow n A x.1 p (fun i => (v i).1)).trace

/-- Equivariant Venice Lemma: for every finite group `G`, every smooth finite-dimensional
`G`-manifold `M`, and every exact even form `φ` in the delocalized equivariant de Rham complex
`Ω^0_G(M) = (⨁_{g ∈ G} Ω^even(M^g; ℂ))^G`, there exists a trivial complex `G`-vector bundle
`E = M × ℂ^r` with a `G`-invariant connection `∇ = d + A` such that
`ch_g(E, ∇) - ch_g(E, d) = tr(g · exp((i / (2π)) Ω_g)) - ch_g(E, d) = φ_g` on `M^g` for all
`g ∈ G`. -/
theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (G : Type v) [Group G] [Fintype G] [MulAction G M],
      IsSmoothAction n M G →
      ∀ (φ : DelocEvenForm n M G), IsExactDelocEvenForm n φ →
    ∃ (r : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ)
      (A : Matrix (Fin r) (Fin r) (DiffForm n M 1)),
      IsInvariantConnection n ρ A ∧
      ∀ (g : G) (p : ℕ) (x : fixedSet (M := M) g)
        (v : Fin (2 * p) → fixedTangent n g x),
        equivariantChernCharVal n ρ A g p x v -
          equivariantChernCharVal n ρ (trivialConnForm n M r) g p x v =
        (φ.comp g p).toFun x v := by
  sorry

end OMA.S_mo_343952
