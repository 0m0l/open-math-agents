import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OMA.S_mo_513425

/-- Complex projective `N`-space, realized as the projectivization of `ℂ^{N+1}`. -/
abbrev ProjSpace (N : ℕ) : Type :=
  Projectivization ℂ (Fin (N + 1) → ℂ)

/-- The classical quotient topology on complex projective `N`-space induced from
`ℂ^{N+1} \ {0}`. -/
noncomputable instance projTopology (N : ℕ) : TopologicalSpace (ProjSpace N) :=
  TopologicalSpace.coinduced
    (fun v : {w : Fin (N + 1) → ℂ // w ≠ 0} => Projectivization.mk ℂ v.1 v.2)
    instTopologicalSpaceSubtype

/-- Topological closure of a subset of `ℙ^N(ℂ)` in the classical topology. -/
def projClosure {N : ℕ} (S : Set (ProjSpace N)) : Set (ProjSpace N) :=
  closure S

/-- Convergence in `ℙ^N(ℂ)` with respect to the classical topology. -/
def TendstoProj {N : ℕ} {ι : Type*} (F : Filter ι) (f : ι → ProjSpace N)
    (x : ProjSpace N) : Prop :=
  Filter.Tendsto f F (nhds x)

/-- Representative vector in `ℂ^{N+1}` of an affine point `z ∈ ℂ^N` in the `i`-th
standard affine chart (inserting `1` at coordinate `i`). -/
def chartVec {N : ℕ} (i : Fin (N + 1)) (z : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  i.insertNth (1 : ℂ) z

/-- Inclusion `ℂ^N → ℙ^N(ℂ)` of the `i`-th standard affine chart `{v_i ≠ 0}`. -/
noncomputable def chartToProj {N : ℕ} (i : Fin (N + 1)) (z : Fin N → ℂ) : ProjSpace N :=
  Projectivization.mk ℂ (chartVec i z)
    (fun h => one_ne_zero
      ((Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) z).symm.trans (congr_fun h i)))

/-- Preimage of a subset of `ℙ^N(ℂ)` in the `i`-th standard affine chart `ℂ^N`. -/
def chartPreimage {N : ℕ} (i : Fin (N + 1)) (S : Set (ProjSpace N)) : Set (Fin N → ℂ) :=
  {z : Fin N → ℂ | chartToProj i z ∈ S}

/-- Projective zero locus in `ℙ^N(ℂ)` of a family of polynomials in `N + 1` variables. -/
def homogZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ProjSpace N) :=
  {p : ProjSpace N | ∀ f ∈ S, ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = p → MvPolynomial.eval v f = 0}

/-- A subset of `ℙ^N(ℂ)` is Zariski-closed if it is cut out by homogeneous polynomials. -/
def IsProjZariskiClosed {N : ℕ} (Z : Set (ProjSpace N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) ∧ Z = homogZeroLocus S

/-- A subset `U ⊆ X` is Zariski-open in `X` if `U = X \ Z` for a Zariski-closed `Z`. -/
def IsZariskiOpenIn {N : ℕ} (X U : Set (ProjSpace N)) : Prop :=
  U ⊆ X ∧ ∃ Z : Set (ProjSpace N), IsProjZariskiClosed Z ∧ U = X \ Z

/-- Irreducibility of a projective subset with respect to the Zariski topology. -/
def IsProjIrreducible {N : ℕ} (X : Set (ProjSpace N)) : Prop :=
  X.Nonempty ∧ ∀ Z₁ Z₂ : Set (ProjSpace N),
    IsProjZariskiClosed Z₁ → IsProjZariskiClosed Z₂ → X ⊆ Z₁ ∪ Z₂ → X ⊆ Z₁ ∨ X ⊆ Z₂

/-- Complex Jacobian linear map `ℂ^N →ₗ[ℂ] ℂ^r` of `r` polynomials at `z ∈ ℂ^N`. -/
noncomputable def polyJacobian {N r : ℕ} (f : Fin r → MvPolynomial (Fin N) ℂ)
    (z : Fin N → ℂ) : (Fin N → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
  Matrix.toLin' (fun a j => MvPolynomial.eval z (MvPolynomial.pderiv j (f a)))

/-- `X ⊆ ℙ^N(ℂ)` is a smooth irreducible complex projective variety of dimension `m`. -/
def IsSmoothProjVariety {N : ℕ} (m : ℕ) (X : Set (ProjSpace N)) : Prop :=
  m ≤ N ∧ IsProjZariskiClosed X ∧ IsProjIrreducible X ∧
    ∀ p ∈ X, ∃ (i : Fin (N + 1)) (z₀ : Fin N → ℂ) (g : MvPolynomial (Fin N) ℂ)
      (f : Fin (N - m) → MvPolynomial (Fin N) ℂ),
      chartToProj i z₀ = p ∧ MvPolynomial.eval z₀ g ≠ 0 ∧
      (∀ z : Fin N → ℂ, MvPolynomial.eval z g ≠ 0 →
        (chartToProj i z ∈ X ↔ ∀ a : Fin (N - m), MvPolynomial.eval z (f a) = 0)) ∧
      Function.Surjective (polyJacobian f z₀)

/-- The `d`-dimensional complex algebraic torus `(ℂˣ)^d`. -/
abbrev AlgTorus (d : ℕ) : Type :=
  Fin d → ℂˣ

/-- Combined coordinate assignment `(t, t⁻¹, z)` for regular functions on `T × ℂ^N`. -/
def torusChartAssign {d N : ℕ} (t : AlgTorus d) (z : Fin N → ℂ) :
    (Fin d ⊕ Fin d) ⊕ Fin N → ℂ :=
  Sum.elim (Sum.elim (fun k => (t k : ℂ)) (fun k => (((t k)⁻¹ : ℂˣ) : ℂ))) z

/-- An algebraic (regular) left action of the algebraic torus `(ℂˣ)^d` on `X ⊆ ℙ^N(ℂ)`. -/
def IsRegularTorusAction {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N) : Prop :=
  (∀ x ∈ X, act 1 x = x) ∧
  (∀ (s t : AlgTorus d) (x : ProjSpace N), x ∈ X → act s (act t x) = act (s * t) x) ∧
  (∀ (t : AlgTorus d) (x : ProjSpace N), x ∈ X → act t x ∈ X) ∧
  ∀ (t₀ : AlgTorus d) (x₀ : ProjSpace N), x₀ ∈ X →
    ∃ (i j : Fin (N + 1)) (z₀ : Fin N → ℂ)
      (P : Fin N → MvPolynomial ((Fin d ⊕ Fin d) ⊕ Fin N) ℂ)
      (Q : MvPolynomial ((Fin d ⊕ Fin d) ⊕ Fin N) ℂ),
      chartToProj i z₀ = x₀ ∧
      MvPolynomial.eval (torusChartAssign t₀ z₀) Q ≠ 0 ∧
      ∀ (t : AlgTorus d) (z : Fin N → ℂ),
        chartToProj i z ∈ X →
        MvPolynomial.eval (torusChartAssign t z) Q ≠ 0 →
        act t (chartToProj i z) = chartToProj j (fun k =>
          MvPolynomial.eval (torusChartAssign t z) (P k) /
            MvPolynomial.eval (torusChartAssign t z) Q)

/-- The fixed-point locus `X^T` of the torus action on `X`. -/
def torusFixedPoints {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N) : Set (ProjSpace N) :=
  {x ∈ X | ∀ t : AlgTorus d, act t x = x}

/-- A group homomorphism `ℂˣ →* (ℂˣ)^d` is an algebraic cocharacter if its components are
integer powers. -/
def IsAlgCocharacter {d : ℕ} (lam : ℂˣ →* AlgTorus d) : Prop :=
  ∃ w : Fin d → ℤ, ∀ (α : ℂˣ) (k : Fin d), lam α k = α ^ w k

/-- The fixed-point locus `X^{ℂˣ}` of a cocharacter `lam : ℂˣ →* T`. -/
def cocharFixedPoints {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N)
    (lam : ℂˣ →* AlgTorus d) : Set (ProjSpace N) :=
  {x ∈ X | ∀ α : ℂˣ, act (lam α) x = x}

/-- Filter on `ℂˣ` corresponding to `α → 0` (`α ≠ 0`). -/
noncomputable def puncturedZeroFilter : Filter ℂˣ :=
  Filter.comap (fun α : ℂˣ => (α : ℂ)) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)

/-- Braden-MacPherson hypothesis 1(a): for every `x ∈ X^T` there exist an algebraic
cocharacter `μ` of `T` and a Zariski-open neighborhood `U` of `x` in `X` such that
`lim_{α → 0} μ(α) · y = x` for all `y ∈ U`. -/
def HasContractingCocharacters {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N) : Prop :=
  ∀ x ∈ torusFixedPoints X act,
    ∃ (μ : ℂˣ →* AlgTorus d) (U : Set (ProjSpace N)),
      IsAlgCocharacter μ ∧ IsZariskiOpenIn X U ∧ x ∈ U ∧
      ∀ y ∈ U, TendstoProj puncturedZeroFilter (fun α => act (μ α) y) x

/-- Exponential map `ℂ^d → (ℂˣ)^d` from the Lie algebra of `T` to `T`. -/
noncomputable def expTorus {d : ℕ} (v : Fin d → ℂ) : AlgTorus d :=
  fun k => Units.mk0 (Complex.exp (v k)) (Complex.exp_ne_zero (v k))

/-- An orbit `T · x` in `X` is one-dimensional if the Lie algebra of its stabilizer in `T`
has complex codimension `1` in `ℂ^d`. -/
def IsOneDimTorusOrbit {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N) (O : Set (ProjSpace N)) : Prop :=
  ∃ x ∈ X, O = Set.range (fun t : AlgTorus d => act t x) ∧
    ∃ H : Submodule ℂ (Fin d → ℂ),
      (H : Set (Fin d → ℂ)) =
        {v : Fin d → ℂ | ∀ s : ℂ, act (expTorus (s • v)) x = x} ∧
      Module.finrank ℂ H + 1 = d

/-- Braden-MacPherson hypothesis 1(b): `X` has finitely many one-dimensional `T`-orbits. -/
def HasFinitelyManyOneDimOrbits {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N) : Prop :=
  {O : Set (ProjSpace N) | IsOneDimTorusOrbit X act O}.Finite

/-- The Bialynicki-Birula attracting cell `C_x = {y ∈ X | lim_{α → 0} lam(α) · y = x}`. -/
def bbCell {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N)
    (lam : ℂˣ →* AlgTorus d) (x : ProjSpace N) : Set (ProjSpace N) :=
  {y ∈ X | TendstoProj puncturedZeroFilter (fun α => act (lam α) y) x}

/-- Regularity of a map `φ : ℂ^k → ℙ^N(ℂ)` as a morphism of complex algebraic varieties. -/
def IsRegularFromAffine {k N : ℕ} (φ : (Fin k → ℂ) → ProjSpace N) : Prop :=
  ∀ u₀ : Fin k → ℂ, ∃ (i : Fin (N + 1)) (P : Fin N → MvPolynomial (Fin k) ℂ)
    (Q : MvPolynomial (Fin k) ℂ),
    MvPolynomial.eval u₀ Q ≠ 0 ∧
    ∀ u : Fin k → ℂ, MvPolynomial.eval u Q ≠ 0 →
      φ u = chartToProj i (fun r => MvPolynomial.eval u (P r) / MvPolynomial.eval u Q)

/-- Regularity of a map `ψ : C → ℂ^k` on `C ⊆ ℙ^N(ℂ)` as a morphism of complex algebraic
varieties. -/
def IsRegularToAffine {k N : ℕ} (C : Set (ProjSpace N))
    (ψ : ProjSpace N → (Fin k → ℂ)) : Prop :=
  ∀ p₀ ∈ C, ∃ (i : Fin (N + 1)) (z₀ : Fin N → ℂ) (P : Fin k → MvPolynomial (Fin N) ℂ)
    (Q : MvPolynomial (Fin N) ℂ),
    chartToProj i z₀ = p₀ ∧ MvPolynomial.eval z₀ Q ≠ 0 ∧
    ∀ z : Fin N → ℂ, chartToProj i z ∈ C → MvPolynomial.eval z Q ≠ 0 →
      ψ (chartToProj i z) =
        fun r => MvPolynomial.eval z (P r) / MvPolynomial.eval z Q

/-- A subset `C ⊆ ℙ^N(ℂ)` is isomorphic as a complex algebraic variety to an affine space
`𝔸^k_ℂ`. -/
def IsAlgebraicAffineSpace {N : ℕ} (C : Set (ProjSpace N)) : Prop :=
  ∃ (k : ℕ) (φ : (Fin k → ℂ) → ProjSpace N) (ψ : ProjSpace N → (Fin k → ℂ)),
    (∀ u : Fin k → ℂ, φ u ∈ C) ∧
    (∀ u : Fin k → ℂ, ψ (φ u) = u) ∧
    (∀ p ∈ C, φ (ψ p) = p) ∧
    IsRegularFromAffine φ ∧ IsRegularToAffine C ψ

/-- The Bialynicki-Birula decomposition of `X` attached to an algebraic cocharacter `lam`
with `X^{ℂˣ} = X^T` is a `T`-invariant stratification of `X` by affine spaces (in
particular, the closure of every BB cell is a union of BB cells). -/
def IsBBStratification {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N)
    (lam : ℂˣ →* AlgTorus d) : Prop :=
  IsAlgCocharacter lam ∧
  cocharFixedPoints X act lam = torusFixedPoints X act ∧
  (∀ y ∈ X, ∃ x ∈ torusFixedPoints X act, y ∈ bbCell X act lam x) ∧
  (∀ x ∈ torusFixedPoints X act, ∀ (t : AlgTorus d) (y : ProjSpace N),
    y ∈ bbCell X act lam x → act t y ∈ bbCell X act lam x) ∧
  (∀ x ∈ torusFixedPoints X act, IsAlgebraicAffineSpace (bbCell X act lam x)) ∧
  (∀ x ∈ torusFixedPoints X act, ∃ S ⊆ torusFixedPoints X act,
    projClosure (bbCell X act lam x) = ⋃ y ∈ S, bbCell X act lam y)

/-- `v ∈ ℂ^N` is a complex tangent vector to `S ⊆ ℂ^N` at `z` if it is the velocity at `0`
of a complex-differentiable curve in `S` through `z`. -/
def IsTangentVec {N : ℕ} (S : Set (Fin N → ℂ)) (z v : Fin N → ℂ) : Prop :=
  ∃ γ : ℂ → (Fin N → ℂ),
    γ 0 = z ∧ (∀ᶠ t in nhds (0 : ℂ), γ t ∈ S) ∧ HasDerivAt γ v 0

/-- The complex tangent space to `S ⊆ ℂ^N` at `z` is the submodule `T`. -/
def HasTangentSpace {N : ℕ} (S : Set (Fin N → ℂ)) (z : Fin N → ℂ)
    (T : Submodule ℂ (Fin N → ℂ)) : Prop :=
  (T : Set (Fin N → ℂ)) = {v : Fin N → ℂ | IsTangentVec S z v}

/-- Convergence of a sequence of equal-dimensional complex subspaces `T_n → τ` in the
complex Grassmannian of `ℂ^N`. -/
def TendstoGrassmann {N : ℕ} (T : ℕ → Submodule ℂ (Fin N → ℂ))
    (τ : Submodule ℂ (Fin N → ℂ)) : Prop :=
  (∀ n : ℕ, Module.finrank ℂ (T n) = Module.finrank ℂ τ) ∧
  ∀ v ∈ τ, ∃ u : ℕ → (Fin N → ℂ),
    (∀ n : ℕ, u n ∈ T n) ∧ Filter.Tendsto u Filter.atTop (nhds v)

/-- Whitney condition (a) for a pair of strata `(A, B)` in `ℙ^N(ℂ)`: in every standard
affine chart, whenever `x_n ∈ B` converges to `y ∈ A` and `T_{x_n} B → τ`, one has
`T_y A ⊆ τ`. -/
def SatisfiesWhitneyA {N : ℕ} (A B : Set (ProjSpace N)) : Prop :=
  ∀ (i : Fin (N + 1)) (y : Fin N → ℂ) (x : ℕ → (Fin N → ℂ))
    (Ty : Submodule ℂ (Fin N → ℂ)) (Tx : ℕ → Submodule ℂ (Fin N → ℂ))
    (τ : Submodule ℂ (Fin N → ℂ)),
    y ∈ chartPreimage i A →
    (∀ n : ℕ, x n ∈ chartPreimage i B) →
    Filter.Tendsto x Filter.atTop (nhds y) →
    HasTangentSpace (chartPreimage i A) y Ty →
    (∀ n : ℕ, HasTangentSpace (chartPreimage i B) (x n) (Tx n)) →
    TendstoGrassmann Tx τ →
    Ty ≤ τ

/-- Whitney condition (b) for a pair of strata `(A, B)` in `ℙ^N(ℂ)`: in every standard
affine chart, whenever `x_n ∈ B` and `a_n ∈ A` (`x_n ≠ a_n`) both converge to `y ∈ A`,
`T_{x_n} B → τ`, and the secant lines `ℂ · (x_n - a_n) → ℓ`, one has `ℓ ⊆ τ`. -/
def SatisfiesWhitneyB {N : ℕ} (A B : Set (ProjSpace N)) : Prop :=
  ∀ (i : Fin (N + 1)) (y : Fin N → ℂ) (x a : ℕ → (Fin N → ℂ))
    (Tx : ℕ → Submodule ℂ (Fin N → ℂ)) (τ ℓ : Submodule ℂ (Fin N → ℂ)),
    y ∈ chartPreimage i A →
    (∀ n : ℕ, x n ∈ chartPreimage i B) →
    (∀ n : ℕ, a n ∈ chartPreimage i A) →
    (∀ n : ℕ, x n ≠ a n) →
    Filter.Tendsto x Filter.atTop (nhds y) →
    Filter.Tendsto a Filter.atTop (nhds y) →
    (∀ n : ℕ, HasTangentSpace (chartPreimage i B) (x n) (Tx n)) →
    TendstoGrassmann Tx τ →
    TendstoGrassmann (fun n => Submodule.span ℂ {x n - a n}) ℓ →
    ℓ ≤ τ

/-- The Bialynicki-Birula stratification of `X` is a Whitney stratification if every pair
of distinct strata `C_q ⊆ closure C_p` satisfies Whitney conditions (a) and (b). -/
def IsWhitneyBBStratification {d N : ℕ} (X : Set (ProjSpace N))
    (act : AlgTorus d → ProjSpace N → ProjSpace N)
    (lam : ℂˣ →* AlgTorus d) : Prop :=
  IsBBStratification X act lam ∧
  ∀ p ∈ torusFixedPoints X act, ∀ q ∈ torusFixedPoints X act,
    p ≠ q → bbCell X act lam q ⊆ projClosure (bbCell X act lam p) →
    SatisfiesWhitneyA (bbCell X act lam q) (bbCell X act lam p) ∧
    SatisfiesWhitneyB (bbCell X act lam q) (bbCell X act lam p)

/-- Given a smooth irreducible complex projective variety `X` equipped with an algebraic
torus action `T` having a contracting cocharacter near every fixed point `x ∈ X^T` and
finitely many one-dimensional `T`-orbits, together with an algebraic cocharacter `lam` of
`T` with `X^{ℂˣ} = X^T` whose Bialynicki-Birula decomposition is a stratification, is this
Bialynicki-Birula stratification automatically a Whitney stratification? -/
theorem main :
    ∀ (N m d : ℕ) (X : Set (ProjSpace N))
      (act : AlgTorus d → ProjSpace N → ProjSpace N)
      (lam : ℂˣ →* AlgTorus d),
      IsSmoothProjVariety m X →
      IsRegularTorusAction X act →
      HasContractingCocharacters X act →
      HasFinitelyManyOneDimOrbits X act →
      IsBBStratification X act lam →
      IsWhitneyBBStratification X act lam := by
  sorry

end OMA.S_mo_513425
