import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# MathOverflow 437947: When is a wonderful compactification a toric variety?

Source: https://mathoverflow.net/questions/437947
Asked by: Aidan

For an essential finite central hyperplane arrangement `A` in `C^n` (`n >= 1`) and a
De Concini-Procesi building set `G` in its intersection lattice `L(A)`, the wonderful
compactification `Y_{A, G}` is the closure of the projective arrangement complement inside
`P(C^n) x \prod_{X in G} P(C^n / X)`. We characterize when `Y_{A, G}` is a projective toric
variety: this holds if and only if every flat in `G` of complex codimension at least `2` is
spanned by a subset of a single common `C`-basis of `C^n`.
-/

namespace OMA.S_mo_437947

/-- A finite central hyperplane arrangement `A` in `C^n` is essential if every `H in A` has
complex codimension `1` and the intersection of all hyperplanes in `A` is `{0}`. -/
def IsEssentialArrangement {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  (∀ H ∈ A, Module.finrank ℂ H + 1 = n) ∧ ⨅ H ∈ A, H = ⊥

/-- The intersection lattice `L(A)` of a central hyperplane arrangement `A` in `C^n`, consisting
of all intersections of subfamilies of `A` (with the empty intersection equal to `C^n`). -/
def intersectionLattice {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
    Set (Submodule ℂ (Fin n → ℂ)) :=
  {X | ∃ S ⊆ A, X = ⨅ H ∈ S, H}

/-- The inclusion-minimal elements of `{Y in G | X <= Y}`, corresponding to the maximal building
set elements below `X` in the reverse-inclusion order on `L(A)`. -/
def minBuildingFactors {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ)))
    (X : Submodule ℂ (Fin n → ℂ)) : Set (Submodule ℂ (Fin n → ℂ)) :=
  {Y | Y ∈ G ∧ X ≤ Y ∧ ∀ Z ∈ G, X ≤ Z → Z ≤ Y → Y ≤ Z}

/-- A subset `G` of `L(A) \ {C^n}` is a De Concini-Procesi building set of `A` if for every proper
flat `X in L(A) \ {C^n}`, with `M = minBuildingFactors G X`, the intersection map
`(Z_Y)_{Y in M} |-> \bigcap_{Y in M} Z_Y` induces an order isomorphism from the product of
intervals `\prod_{Y in M} [C^n, Y]_{L(A)}` onto `[C^n, X]_{L(A)}`. -/
def IsBuildingSet {n : ℕ} (A G : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  (∀ Y ∈ G, Y ∈ intersectionLattice A ∧ Y ≠ ⊤) ∧
    ∀ X ∈ intersectionLattice A, X ≠ ⊤ →
      (∀ f : minBuildingFactors G X → Submodule ℂ (Fin n → ℂ),
        (∀ Y, f Y ∈ intersectionLattice A ∧ Y.1 ≤ f Y) →
          (⨅ Y, f Y) ∈ intersectionLattice A ∧ X ≤ ⨅ Y, f Y) ∧
      (∀ Z ∈ intersectionLattice A, X ≤ Z →
        ∃ f : minBuildingFactors G X → Submodule ℂ (Fin n → ℂ),
          (∀ Y, f Y ∈ intersectionLattice A ∧ Y.1 ≤ f Y) ∧ ⨅ Y, f Y = Z) ∧
      (∀ f g : minBuildingFactors G X → Submodule ℂ (Fin n → ℂ),
        (∀ Y, f Y ∈ intersectionLattice A ∧ Y.1 ≤ f Y) →
        (∀ Y, g Y ∈ intersectionLattice A ∧ Y.1 ≤ g Y) →
          (⨅ Y, f Y ≤ ⨅ Y, g Y ↔ ∀ Y, f Y ≤ g Y))

/-- The De Concini-Procesi ambient multi-projective space `P(C^n) x \prod_{X in G} P(C^n / X)`. -/
def AmbientProduct {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Type :=
  Projectivization ℂ (Fin n → ℂ) ×
    ∀ X : G, Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)

/-- Openness in `AmbientProduct G` for the canonical complex Euclidean quotient-and-product
topology on `P(C^n) x \prod_{X in G} P(C^n / X)`. -/
def IsAmbientOpen {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (U : Set (AmbientProduct G)) : Prop :=
  @IsOpen (AmbientProduct G)
    (@instTopologicalSpaceProd _ _
      (@instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ (Fin n → ℂ)) inferInstance)
      (@Pi.topologicalSpace _ _ fun X =>
        @instTopologicalSpaceQuotient _
          (projectivizationSetoid ℂ ((Fin n → ℂ) ⧸ X.1)) inferInstance)) U

/-- The image of the projective arrangement complement `P(C^n \ \bigcup_{H in A} H)` under the
natural diagonal map into `P(C^n) x \prod_{X in G} P(C^n / X)`. -/
def complementImage {n : ℕ} (A G : Finset (Submodule ℂ (Fin n → ℂ))) :
    Set (AmbientProduct G) :=
  {y | ∃ (v : Fin n → ℂ) (hv : v ≠ 0) (_ : ∀ H ∈ A, v ∉ H)
      (hG : ∀ X : G, Submodule.Quotient.mk v ≠ (0 : (Fin n → ℂ) ⧸ X.1)),
      y = (Projectivization.mk ℂ v hv,
        fun X => Projectivization.mk ℂ (Submodule.Quotient.mk v) (hG X))}

/-- The De Concini-Procesi wonderful compactification `Y_{A, G}`, defined as the closure of the
image of the projective complement of `A` inside `P(C^n) x \prod_{X in G} P(C^n / X)` in its
canonical complex Euclidean quotient-and-product topology. -/
def wonderfulCompactification {n : ℕ} (A G : Finset (Submodule ℂ (Fin n → ℂ))) :
    Set (AmbientProduct G) :=
  @closure (AmbientProduct G)
    (@instTopologicalSpaceProd _ _
      (@instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ (Fin n → ℂ)) inferInstance)
      (@Pi.topologicalSpace _ _ fun X =>
        @instTopologicalSpaceQuotient _
          (projectivizationSetoid ℂ ((Fin n → ℂ) ⧸ X.1)) inferInstance))
    (complementImage A G)

/-- Linear coordinate identifications `(C^n / X) ~= (Fin (finrank C (C^n / X)) -> C)` for the
quotient factors indexed by `X in G`. -/
def QuotientCoords {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Type :=
  ∀ X : G, ((Fin n → ℂ) ⧸ X.1) ≃ₗ[ℂ] (Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → ℂ)

/-- Polynomial variables for `(C^*)^d x P(C^n) x \prod_{X in G} P(C^n / X)`: torus variables, base
homogeneous coordinates on `P(C^n)`, and homogeneous coordinates on each `P(C^n / X)`. -/
def ChartVar (d n : ℕ) (G : Finset (Submodule ℂ (Fin n → ℂ))) : Type :=
  Fin d ⊕ (Fin n ⊕ Σ X : G, Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)))

/-- Multi-homogeneity of `P in C[t, z, (w_X)_{X in G}]` of multi-degree `(deg0, degG)` in the
homogeneous coordinates `(z, (w_X)_{X in G})`. -/
def IsMultiHomog {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (P : MvPolynomial (ChartVar d n G) ℂ) (deg0 : ℕ) (degG : G → ℕ) : Prop :=
  ∀ m ∈ P.support,
    (∑ i : Fin n, m (Sum.inr (Sum.inl i)) = deg0) ∧
      ∀ X : G, ∑ k : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)),
        m (Sum.inr (Sum.inr ⟨X, k⟩)) = degG X

/-- Evaluation of a chart polynomial `P` at a torus point `t in (C^*)^d` and homogeneous coordinate
representatives `(z, w)` of a point in `AmbientProduct G`. -/
noncomputable def evalChart {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (t : Fin d → ℂˣ) (z : Fin n → ℂ)
    (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (P : MvPolynomial (ChartVar d n G) ℂ) : ℂ :=
  MvPolynomial.eval
    (fun u : ChartVar d n G =>
      match u with
      | Sum.inl j => (t j : ℂ)
      | Sum.inr (Sum.inl i) => z i
      | Sum.inr (Sum.inr xk) => coords xk.1 (w xk.1) xk.2) P

/-- Nonvanishing of a multi-homogeneous polynomial `Q` at `(t, y)` in
`(C^*)^d x AmbientProduct G`. -/
def ChartNonzero {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (Q : MvPolynomial (ChartVar d n G) ℂ)
    (t : Fin d → ℂˣ) (y : AmbientProduct G) : Prop :=
  ∃ (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0),
    y = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X)) ∧
      evalChart coords t v w Q ≠ 0

/-- Local multi-homogeneous polynomial representation of a `P(C^n)`-valued component at `(t, y)`. -/
def RepresentsBase {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (F : Fin n → MvPolynomial (ChartVar d n G) ℂ)
    (t : Fin d → ℂˣ) (y : AmbientProduct G) (p : Projectivization ℂ (Fin n → ℂ)) : Prop :=
  ∀ (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0),
    y = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X)) →
      ∀ hF : (fun i => evalChart coords t v w (F i)) ≠ 0,
        p = Projectivization.mk ℂ (fun i => evalChart coords t v w (F i)) hF

/-- Local multi-homogeneous polynomial representation of a `P(C^n / X)`-valued component. -/
def RepresentsFactor {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (X : G)
    (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar d n G) ℂ)
    (t : Fin d → ℂˣ) (y : AmbientProduct G)
    (pX : Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)) : Prop :=
  ∀ (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X' : G, (Fin n → ℂ) ⧸ X'.1) (hw : ∀ X', w X' ≠ 0),
    y = (Projectivization.mk ℂ v hv, fun X' => Projectivization.mk ℂ (w X') (hw X')) →
      ∀ hF : (coords X).symm (fun k => evalChart coords t v w (F k)) ≠ 0,
        pX = Projectivization.mk ℂ ((coords X).symm (fun k => evalChart coords t v w (F k))) hF

/-- Algebraic regularity of a map `act : (C^*)^d x Y -> Y` as a morphism of complex quasi-projective
varieties: near every `(t0, y0)`, each projective factor of `act t y` is represented on a basic
Zariski-open neighborhood by multi-homogeneous polynomials of common multi-degree not all vanishing
at `(t0, y0)`. -/
def IsRegularTorusMap {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y : Set (AmbientProduct G)) (act : (Fin d → ℂˣ) → Y → Y) : Prop :=
  ∃ coords : QuotientCoords G, ∀ (t0 : Fin d → ℂˣ) (y0 : Y),
    (∃ (dQ0 : ℕ) (dQG : G → ℕ) (Q : MvPolynomial (ChartVar d n G) ℂ)
        (d0 : ℕ) (dG : G → ℕ) (F : Fin n → MvPolynomial (ChartVar d n G) ℂ),
      IsMultiHomog Q dQ0 dQG ∧ (∀ i, IsMultiHomog (F i) d0 dG) ∧
        ChartNonzero coords Q t0 y0.1 ∧ (∃ i, ChartNonzero coords (F i) t0 y0.1) ∧
        ∀ (t : Fin d → ℂˣ) (y : Y), ChartNonzero coords Q t y.1 →
          RepresentsBase coords F t y.1 (act t y).1.1) ∧
    ∀ X : G,
      ∃ (dQ0 : ℕ) (dQG : G → ℕ) (Q : MvPolynomial (ChartVar d n G) ℂ) (d0 : ℕ) (dG : G → ℕ)
          (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar d n G) ℂ),
        IsMultiHomog Q dQ0 dQG ∧ (∀ k, IsMultiHomog (F k) d0 dG) ∧
          ChartNonzero coords Q t0 y0.1 ∧ (∃ k, ChartNonzero coords (F k) t0 y0.1) ∧
          ∀ (t : Fin d → ℂˣ) (y : Y), ChartNonzero coords Q t y.1 →
            RepresentsFactor coords X F t y.1 ((act t y).1.2 X)

/-- Algebraic regularity of the inverse of an orbit map `orb : (C^*)^d -> Y` on its image: near
every `orb t0`, each torus coordinate `t_j` is a ratio `A / B` of multi-homogeneous polynomials of
equal multi-degree with `B` nonvanishing at `orb t0`. -/
def IsRegularOrbitInv {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    {Y : Set (AmbientProduct G)} (orb : (Fin d → ℂˣ) → Y) : Prop :=
  ∃ coords : QuotientCoords G, ∀ (t0 : Fin d → ℂˣ) (j : Fin d),
    ∃ (d0 : ℕ) (dG : G → ℕ) (A B : MvPolynomial (ChartVar 0 n G) ℂ),
      IsMultiHomog A d0 dG ∧ IsMultiHomog B d0 dG ∧
        ChartNonzero coords B 1 (orb t0).1 ∧
        ∀ (t : Fin d → ℂˣ) (v : Fin n → ℂ) (hv : v ≠ 0)
          (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0),
          (orb t).1 = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X)) →
          evalChart coords 1 v w B ≠ 0 →
            evalChart coords 1 v w A = (t j : ℂ) * evalChart coords 1 v w B

/-- A subvariety `Y` of `P(C^n) x \prod_{X in G} P(C^n / X)` is an `(n - 1)`-dimensional projective
toric variety if it carries an algebraically regular group action of the complex algebraic torus
`(C^*)^{n - 1}` admitting a basepoint `y0 in Y` whose orbit map `t |-> act t y0` is injective, has
open and dense image in `Y`, and has an algebraically regular inverse on its image. -/
def IsProjectiveToricVariety {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y : Set (AmbientProduct G)) : Prop :=
  ∃ act : (Fin (n - 1) → ℂˣ) → Y → Y,
    (∀ y : Y, act 1 y = y) ∧
    (∀ (s t : Fin (n - 1) → ℂˣ) (y : Y), act (s * t) y = act s (act t y)) ∧
    IsRegularTorusMap Y act ∧
    ∃ y0 : Y,
      Function.Injective (fun t => act t y0) ∧
      (∃ U : Set (AmbientProduct G), IsAmbientOpen U ∧
        Set.range (fun t => (act t y0).1) = Y ∩ U) ∧
      (∀ U : Set (AmbientProduct G), IsAmbientOpen U → (Y ∩ U).Nonempty →
        ∃ t : Fin (n - 1) → ℂˣ, (act t y0).1 ∈ U) ∧
      IsRegularOrbitInv (fun t => act t y0)

/-- A building set `G` in `C^n` is coordinate-aligned if there exists a single `C`-basis `b` of
`C^n` such that every `X in G` of complex codimension at least `2` is spanned by a subset of `b`. -/
def IsCoordinateAligned {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
    ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X →
      ∃ S : Finset (Fin n), X = Submodule.span ℂ (b '' (S : Set (Fin n)))

/-- The De Concini-Procesi wonderful compactification `Y_{A, G}` of an essential finite central
hyperplane arrangement `A` in `C^n` (`n >= 1`) with respect to a building set `G` is a projective
toric variety if and only if `G` is coordinate-aligned. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ A G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsEssentialArrangement A → IsBuildingSet A G →
          (IsProjectiveToricVariety (wonderfulCompactification A G) ↔ IsCoordinateAligned G) := by
  sorry

end OMA.S_mo_437947
