import Mathlib

/-!
MathOverflow 230676
Source: https://mathoverflow.net/questions/230676/uniform-convergence-of-long-geodesic-to-liouville-measure
Credit: @asieke

Question.  For closed geodesics `γ n` on a given hyperbolic surface `S` that become equidistributed
for the area, the source quotes `i(γ n, c) / l(γ n) → l(c)` for each closed curve `c` (true up to a
constant factor depending on the normalisation of the area).  Can one expect more than this pointwise
convergence of functions on the set of closed curves, namely uniform convergence?

Answer: no.  `main` says that on each hyperbolic surface `S` no sequence of long closed geodesics
approximating the area has `i(γ n, ·) / l(γ n)` converging to the length function uniformly on the
set of closed curves.

Stronger negative results (any sequence, any multiple of the length, primitive curves only) and the
positive results on closed surfaces are separate theorems in `proof.lean`; see `comparison.md`.
-/

namespace OMA.S_mo_230676

open UpperHalfPlane MeasureTheory Filter Topology

/-- A complete hyperbolic surface of finite area, presented as the quotient of the hyperbolic plane
by its group `G` of deck transformations: `G` acts by isometries, freely and properly
discontinuously, and has a fundamental domain `D` of finite hyperbolic area.  Closed surfaces and
finite-area surfaces with cusps, orientable or not, are included.  Finite area is needed for the
question to make sense: see the normalisation in `ApproximatesArea`. -/
structure HyperbolicSurface where
  G : Type
  [group : Group G]
  [action : MulAction G ℍ]
  [isometric : IsIsometricSMul G ℍ]
  [properlyDiscontinuous : ProperlyDiscontinuousSMul G ℍ]
  free : ∀ (g : G) (z : ℍ), g • z = z → g = 1
  D : Set ℍ
  fundamental : IsFundamentalDomain G D (volume : Measure ℍ)
  finite_area : (volume : Measure ℍ) D < ⊤

instance HyperbolicSurface.instGroup (S : HyperbolicSurface) : Group S.G := S.group

instance HyperbolicSurface.instAction (S : HyperbolicSurface) : MulAction S.G ℍ := S.action

instance HyperbolicSurface.instIsometric (S : HyperbolicSurface) :
    IsIsometricSMul S.G ℍ := S.isometric

instance HyperbolicSurface.instProper (S : HyperbolicSurface) :
    ProperlyDiscontinuousSMul S.G ℍ := S.properlyDiscontinuous

/-- The points of the surface: orbits of the deck group, with the quotient topology. -/
abbrev HyperbolicSurface.Points (S : HyperbolicSurface) : Type :=
  Quotient (MulAction.orbitRel S.G ℍ)

/-- The universal covering map. -/
def HyperbolicSurface.proj (S : HyperbolicSurface) (z : ℍ) : S.Points :=
  Quotient.mk (MulAction.orbitRel S.G ℍ) z

/-- A closed geodesic of `S`, parametrised by arc length: a unit speed geodesic line of the
hyperbolic plane which a deck transformation translates by `length > 0`, so that its projection to
`S` closes up after time `length`.  Geodesics running several times around a shorter one are
allowed, as they represent closed curves too. -/
structure ClosedGeodesic (S : HyperbolicSurface) where
  lift : ℝ → ℍ
  unitSpeed : Isometry lift
  length : ℝ
  length_pos : 0 < length
  deck : S.G
  deck_smul : ∀ t : ℝ, deck • lift t = lift (t + length)

variable {S : HyperbolicSurface}

/-- Pairs of times, one in each period, at which the two closed geodesics pass through the same
point of `S` transversally, that is, along two distinct geodesic lines of the universal cover. -/
def crossings (α β : ClosedGeodesic S) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ico 0 α.length ∧ p.2 ∈ Set.Ico 0 β.length ∧
    ∃ g : S.G, α.lift p.1 = g • β.lift p.2 ∧
      Set.range α.lift ≠ (fun z : ℍ => g • z) '' Set.range β.lift}

/-- The geometric intersection number `i(α, β)`: the number of transversal crossings, counted with
multiplicity. -/
noncomputable def intersectionNumber (α β : ClosedGeodesic S) : ℝ :=
  ((crossings α β).ncard : ℝ)

/-- The closed geodesics `γ n` approximate the area: for all continuous `f : S → ℝ`, the averages of
`f` along `γ n` converge to `L_g(f)`.

* Normalisation.  For `f = 1` every average along `γ n` is `1`, so the condition forces
  `L_g(1) = 1`.  Hence `L_g` is the hyperbolic area divided by the total area, and `L_g(f)` is the
  average `⨍` of `f` over a fundamental domain.
* Integrability.  `L_g(f)` is a real number only if `f` is integrable, so the condition is imposed
  for exactly these `f`.  On a closed surface every continuous `f` is integrable and the clause
  excludes nothing.  On a surface with cusps it excludes only unbounded `f` without a finite integral,
  for which the source's formula has no meaning. -/
def ApproximatesArea (γ : ℕ → ClosedGeodesic S) : Prop :=
  ∀ f : C(S.Points, ℝ), IntegrableOn (fun z => f (S.proj z)) S.D volume →
    Tendsto (fun n => (γ n).length⁻¹ * ∫ t in (0 : ℝ)..(γ n).length, f (S.proj ((γ n).lift t)))
      atTop (𝓝 (⨍ z in S.D, f (S.proj z)))

/-- The displayed functions `c ↦ i(γ n, c) / l(γ n)` on the set of closed geodesics of `S`. -/
noncomputable def ratio (γ : ℕ → ClosedGeodesic S) (n : ℕ) (c : ClosedGeodesic S) : ℝ :=
  intersectionNumber (γ n) c / (γ n).length

/-- On each hyperbolic surface `S`, there is no sequence of long closed geodesics approximating the
area for which `i(γ n, ·) / l(γ n)` converges to the length function uniformly on the set of all
closed geodesics of `S`.

With cusps, testing all integrable continuous `f` is so strong that no sequence approximates the
area, so the content is in the case of closed surfaces.  The answer does not rest on this, nor on a
missing constant factor: `proof.lean` proves the failure for every sequence `γ` on every `S`, and for
every positive multiple of the length. -/
theorem main : ∀ S : HyperbolicSurface,
    ¬ ∃ γ : ℕ → ClosedGeodesic S, Tendsto (fun n => (γ n).length) atTop atTop ∧
      ApproximatesArea γ ∧ TendstoUniformly (ratio γ) (fun c => c.length) atTop := by
  sorry

end OMA.S_mo_230676
