import Mathlib

/-!
# Elliptic orbital integrals and square integrable representations

Source: https://mathoverflow.net/questions/515364
Credit: @chenyangsu

## The question (Alexander Braverman)

Let `F` be a non-archimedean local field and `G` a split semisimple group over `F`. Let `π` be an
irreducible square integrable representation of `G(F)`, and let `H` be the Hecke algebra of `G(F)`
(locally constant compactly supported distributions). Let `Ω` be a regular semisimple elliptic
conjugacy class in `G(F)` and let `μ` be an invariant measure supported on `Ω`. Is there `h ∈ H`
with `π(h) ≠ 0` and `μ ⋆ h ∈ H`? The author writes: in fact I only need it for `G = PGL(N)`.

## Scope of this formalization

Mathlib has no theory of split semisimple groups over local fields, so this file states the
question for `G = PGL(N)`, the case the author says is the one needed. It is stated for every
`N` (for `N = 0` there is no regular elliptic class and for `N = 1` the group is trivial).
The side question (can square integrability be relaxed?) is not formalized.

## Conventions

* Non-archimedean local field: a nontrivially normed field `F` that is locally compact and whose
  norm is ultrametric. These are exactly the finite extensions of `ℚ_p` and the fields `𝔽_q((t))`.
* `PGL F N` is `GL_N(F)` modulo its center (the scalar matrices), with the quotient topology of the
  usual topology on `GL_N(F)`. By Hilbert 90 this is the group of `F`-points of `PGL(N)`.
  It carries the Borel σ-algebra, and `ν` is an arbitrary (left) Haar measure on it. Nothing below
  depends on the normalization of `ν`.
* A representation `ρ` of `PGL F N` on a complex vector space `V` is smooth if every vector has an
  open stabilizer, and irreducible if `V ≠ 0` and `0`, `V` are the only invariant subspaces.
* Square integrable: `PGL_N(F)` has trivial center, so this means that every matrix coefficient
  `g ↦ ℓ (ρ g v)`, with `v ∈ V` and `ℓ` in the smooth dual (a linear functional fixed by an open
  set of group elements), lies in `L²(G, ν)`.
* Hecke algebra: `H` is identified with the functions `h : G → ℂ` that are locally constant and
  compactly supported, via `h ↦ h ν`.
* `π(h) = ∫ h(g) π(g) dν(g)`. It is nonzero iff `ℓ (π(h) v) = ∫ h(g) ℓ (ρ g v) dν(g)` is nonzero for
  some vector `v` and some linear functional `ℓ` (for smooth `ρ` the integrand is locally constant
  with compact support, so `π(h) v` is a finite sum). This is how `π(h) ≠ 0` is written below.
* Regular semisimple elliptic classes of `PGL_N(F)`: the conjugacy class in `PGL_N(F)` of the image
  of some `A ∈ GL_N(F)` whose characteristic polynomial is irreducible and separable over `F`.
  (Separable means regular semisimple; irreducible means that the centralizing torus
  `F[A]ˣ / Fˣ` is anisotropic, that is, elliptic. Both conditions do not depend on the lift `A`.)
* Invariant measure supported on `Ω`: a Borel measure `μ` on `G`, finite on compact sets (Radon),
  invariant under conjugation by every element of `G`, with `μ (Ωᶜ) = 0`. These are exactly the
  nonnegative multiples of the orbital measure of `Ω`.
* `μ ⋆ h` is the function `g ↦ ∫ h(x⁻¹ g) dμ(x)`, the density of the distribution `μ ⋆ (h ν)`
  with respect to `ν`. Since `h` has compact support and `μ` is finite on compact sets, the
  integrand is integrable for every `g`. As `μ` is conjugation invariant, this equals
  `g ↦ ∫ h(g x⁻¹) dμ(x)`, so left and right convolution agree.
-/

open MeasureTheory

namespace OMA.S_mo_515364

/-- `PGL_N(F)`: the general linear group modulo its center, with the quotient topology. -/
abbrev PGL (F : Type) [NontriviallyNormedField F] (N : ℕ) : Type :=
  Matrix.GeneralLinearGroup (Fin N) F ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin N) F)

/-- The Borel σ-algebra on `PGL_N(F)`. -/
instance instMeasurableSpacePGL (F : Type) [NontriviallyNormedField F] (N : ℕ) :
    MeasurableSpace (PGL F N) :=
  borel (PGL F N)

/-- A representation is smooth when every vector has an open stabilizer. -/
def IsSmoothRep {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v : V, IsOpen {g : G | ρ g v = v}

/-- Irreducible: `V` is nonzero and its only invariant subspaces are `0` and `V`. -/
def IsIrreducibleRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- A linear functional in the smooth dual: it is fixed by an open set of group elements. -/
def IsSmoothFunctional {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V) : Prop :=
  IsOpen {g : G | ∀ w : V, ℓ (ρ g w) = ℓ w}

/-- Square integrable (for a group with trivial center): every matrix coefficient
`g ↦ ℓ (ρ g v)` with `ℓ` in the smooth dual lies in `L²(G, ν)`. -/
def IsSquareIntegrableRep {G V : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [AddCommGroup V] [Module ℂ V] (ν : Measure G) (ρ : Representation ℂ G V) : Prop :=
  ∀ (v : V) (ℓ : Module.Dual ℂ V), IsSmoothFunctional ρ ℓ → MemLp (fun g => ℓ (ρ g v)) 2 ν

/-- Membership in the Hecke algebra: locally constant with compact support. -/
def IsHecke {G : Type} [TopologicalSpace G] (h : G → ℂ) : Prop :=
  IsLocallyConstant h ∧ HasCompactSupport h

/-- `π(h) ≠ 0`, written through the matrix coefficients `ℓ (π(h) v) = ∫ h(g) ℓ (ρ g v) dν(g)`. -/
def ActsNonzero {G V : Type} [Group G] [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]
    (ν : Measure G) (ρ : Representation ℂ G V) (h : G → ℂ) : Prop :=
  ∃ (v : V) (ℓ : Module.Dual ℂ V), ∫ g, h g * ℓ (ρ g v) ∂ν ≠ 0

/-- The convolution `μ ⋆ h : g ↦ ∫ h(x⁻¹ g) dμ(x)`. -/
noncomputable def conv {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (h : G → ℂ) :
    G → ℂ :=
  fun g => ∫ x, h (x⁻¹ * g) ∂μ

/-- `A ∈ GL_N(F)` has irreducible separable characteristic polynomial, so its image in `PGL_N(F)`
is regular semisimple elliptic. -/
def IsRegularEllipticLift {F : Type} [NontriviallyNormedField F] {N : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin N) F) : Prop :=
  Irreducible (A : Matrix (Fin N) (Fin N) F).charpoly ∧
    (A : Matrix (Fin N) (Fin N) F).charpoly.Separable

/-- The conjugacy class of `γ`. -/
def conjClass {G : Type} [Group G] (γ : G) : Set G :=
  {x : G | IsConj γ x}

/-- For `G = PGL(N)` over a non-archimedean local field: for every smooth irreducible square
integrable representation `π`, every regular semisimple elliptic conjugacy class `Ω` and every
invariant Radon measure `μ` supported on `Ω`, some `h` in the Hecke algebra has `π(h) ≠ 0` and
`μ ⋆ h` in the Hecke algebra. -/
theorem main :
    ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
      (N : ℕ) (ν : Measure (PGL F N)) [ν.IsHaarMeasure]
      (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (PGL F N) V),
      IsSmoothRep ρ → IsIrreducibleRep ρ → IsSquareIntegrableRep ν ρ →
      ∀ (A : Matrix.GeneralLinearGroup (Fin N) F), IsRegularEllipticLift A →
      ∀ (μ : Measure (PGL F N)), IsFiniteMeasureOnCompacts μ →
        (∀ (g : PGL F N) (s : Set (PGL F N)), μ ((fun x => g * x * g⁻¹) ⁻¹' s) = μ s) →
        μ (conjClass (QuotientGroup.mk A : PGL F N))ᶜ = 0 →
      ∃ h : PGL F N → ℂ, IsHecke h ∧ ActsNonzero ν ρ h ∧ IsHecke (conv μ h) := by
  sorry

end OMA.S_mo_515364
