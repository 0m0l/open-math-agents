import OMAStatements.S_mo_437947
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace Mathoverflow437947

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

/-- Algebraic regularity of a morphism `f : Y1 -> Y2` between quasi-projective subvarieties of
`AmbientProduct G1` and `AmbientProduct G2`. -/
def IsRegularSubvarietyMap {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y1 : Set (AmbientProduct G1)) (Y2 : Set (AmbientProduct G2)) (f : Y1 → Y2) : Prop :=
  ∃ (c1 : QuotientCoords G1) (c2 : QuotientCoords G2), ∀ y0 : Y1,
    (∃ (dQ0 : ℕ) (dQG : G1 → ℕ) (Q : MvPolynomial (ChartVar 0 n G1) ℂ)
        (d0 : ℕ) (dG : G1 → ℕ) (F : Fin n → MvPolynomial (ChartVar 0 n G1) ℂ),
      IsMultiHomog Q dQ0 dQG ∧ (∀ i, IsMultiHomog (F i) d0 dG) ∧
        ChartNonzero c1 Q 1 y0.1 ∧ (∃ i, ChartNonzero c1 (F i) 1 y0.1) ∧
        ∀ y : Y1, ChartNonzero c1 Q 1 y.1 → RepresentsBase c1 F 1 y.1 (f y).1.1) ∧
    ∀ X : G2,
      ∃ (dQ0 : ℕ) (dQG : G1 → ℕ) (Q : MvPolynomial (ChartVar 0 n G1) ℂ) (d0 : ℕ) (dG : G1 → ℕ)
          (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar 0 n G1) ℂ),
        IsMultiHomog Q dQ0 dQG ∧ (∀ k, IsMultiHomog (F k) d0 dG) ∧
          ChartNonzero c1 Q 1 y0.1 ∧ (∃ k, ChartNonzero c1 (F k) 1 y0.1) ∧
          ∀ y : Y1, ChartNonzero c1 Q 1 y.1 →
            ∀ (v : Fin n → ℂ) (hv : v ≠ 0)
              (w : ∀ X' : G1, (Fin n → ℂ) ⧸ X'.1) (hw : ∀ X', w X' ≠ 0),
              y.1 = (Projectivization.mk ℂ v hv, fun X' => Projectivization.mk ℂ (w X') (hw X')) →
              ∀ hF : (c2 X).symm (fun k => evalChart c1 1 v w (F k)) ≠ 0,
                (f y).1.2 X =
                  Projectivization.mk ℂ ((c2 X).symm (fun k => evalChart c1 1 v w (F k))) hF

/-- Biregular isomorphism between subvarieties `Y1 \subseteq AmbientProduct G1` and
`Y2 \subseteq AmbientProduct G2`: a bijection `e : Y1 ~= Y2` such that both `e` and `e.symm` are
algebraically regular and preserve relative ambient openness. -/
def IsBiregularlyIsomorphic {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y1 : Set (AmbientProduct G1)) (Y2 : Set (AmbientProduct G2)) : Prop :=
  ∃ e : Y1 ≃ Y2,
    IsRegularSubvarietyMap Y1 Y2 e ∧ IsRegularSubvarietyMap Y2 Y1 e.symm ∧
      (∀ U2 : Set (AmbientProduct G2), IsAmbientOpen U2 →
        ∃ U1 : Set (AmbientProduct G1), IsAmbientOpen U1 ∧
          {y : Y1 | (e y).1 ∈ U2} = {y : Y1 | y.1 ∈ U1}) ∧
      ∀ U1 : Set (AmbientProduct G1), IsAmbientOpen U1 →
        ∃ U2 : Set (AmbientProduct G2), IsAmbientOpen U2 ∧
          {y : Y2 | (e.symm y).1 ∈ U1} = {y : Y2 | y.1 ∈ U2}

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

/-- Existence of a faithful algebraically regular group action of `(C^*)^r` on `Y`. -/
def HasFaithfulRegularTorusAction {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y : Set (AmbientProduct G)) (r : ℕ) : Prop :=
  ∃ act : (Fin r → ℂˣ) → Y → Y,
    (∀ y : Y, act 1 y = y) ∧
    (∀ (s t : Fin r → ℂˣ) (y : Y), act (s * t) y = act s (act t y)) ∧
    (∀ s t : Fin r → ℂˣ, (∀ y : Y, act s y = act t y) → s = t) ∧
    IsRegularTorusMap Y act

/-- Existence of a direct-sum decomposition `C^n = \bigoplus_{j < k} W_j` into `k` nonzero
subspaces that simultaneously grades every `X in G` of complex codimension at least `2`. -/
def HasCompatibleGrading {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) (k : ℕ) : Prop :=
  ∃ W : Fin k → Submodule ℂ (Fin n → ℂ),
    (∀ j, W j ≠ ⊥) ∧ iSupIndep W ∧ ⨆ j, W j = ⊤ ∧
      ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X → X = ⨆ j, X ⊓ W j

/-- A building set `G` in `C^n` is coordinate-aligned if there exists a single `C`-basis `b` of
`C^n` such that every `X in G` of complex codimension at least `2` is spanned by a subset of `b`. -/
def IsCoordinateAligned {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
    ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X →
      ∃ S : Finset (Fin n), X = Submodule.span ℂ (b '' (S : Set (Fin n)))

/-- The blown-up building locus `G_bl = {X in G | 2 <= codim_C(X) <= n - 1}` of nontrivial proper
higher-codimension flats in `G`. -/
noncomputable def blownUpLocus {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.filter _ (fun X => 2 ≤ n - Module.finrank ℂ X ∧ X ≠ ⊥)
    (fun _ => Classical.propDecidable _) G

/-- The sublattice of `Submodule C (Fin n -> C)` generated by a set of subspaces `S` under `+`
(`sup`) and intersection (`inf`). -/
def generatedSublattice {n : ℕ} (S : Set (Submodule ℂ (Fin n → ℂ))) :
    Set (Submodule ℂ (Fin n → ℂ)) :=
  {X | ∀ L : Set (Submodule ℂ (Fin n → ℂ)),
    S ⊆ L → (∀ U ∈ L, ∀ V ∈ L, U ⊔ V ∈ L) → (∀ U ∈ L, ∀ V ∈ L, U ⊓ V ∈ L) → X ∈ L}

/-- Distributivity of a collection of subspaces of `C^n` under `sup` and `inf`. -/
def IsDistributiveSubspaceSet {n : ℕ} (L : Set (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∀ U ∈ L, ∀ V ∈ L, ∀ W ∈ L, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W)

/-- A family `F` of nonempty subsets of `Fin n` is a Postnikov building set if it contains every
singleton `{i}` and is closed under union of intersecting members. -/
def IsPostnikovBuildingSet {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ F) ∧
    (∀ I ∈ F, I.Nonempty) ∧
    ∀ I ∈ F, ∀ J ∈ F, (I ∩ J).Nonempty → I ∪ J ∈ F

/-- The `i`-th coordinate hyperplane `ker(b_i^*)` associated with a basis `b` of `C^n`. -/
noncomputable def coordHyperplane {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (i : Fin n) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (b.coord i)

/-- The Boolean central hyperplane arrangement `{ker(b_i^*) | i in Fin n}` of a basis `b`. -/
noncomputable def booleanArrangement {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _) (coordHyperplane b) Finset.univ

/-- The coordinate building set `{\bigcap_{i in I} ker(b_i^*) | I in F}` of a family `F`. -/
noncomputable def booleanBuildingSet {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (F : Finset (Finset (Fin n))) : Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
    (fun I => ⨅ i ∈ I, coordHyperplane b i) F

/-- The maximal building set `G_max(A) = L(A) \ {C^n}` of all proper flats of `A`. -/
noncomputable def maximalBuildingSet {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.filter _ (fun X => X ≠ ⊤) (fun _ => Classical.propDecidable _)
    (@Finset.image _ _ (fun _ _ => Classical.propDecidable _)
      (fun S : Finset (Submodule ℂ (Fin n → ℂ)) => ⨅ H ∈ S, H) A.powerset)

/-- Reducibility of a proper flat `X in L(A)`: existence of two proper flats `U, V in L(A)` with
`X = U \cap V`, additive codimension, and localized hyperplane partition `A_X = A_U \cup A_V`. -/
def IsReducibleFlat {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ)))
    (X : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∃ U ∈ intersectionLattice A, ∃ V ∈ intersectionLattice A,
    U ≠ ⊤ ∧ V ≠ ⊤ ∧ X = U ⊓ V ∧
      n - Module.finrank ℂ X = (n - Module.finrank ℂ U) + (n - Module.finrank ℂ V) ∧
      ∀ H ∈ A, X ≤ H → U ≤ H ∨ V ≤ H

/-- The De Concini-Procesi minimal building set `G_min(A)` of irreducible proper flats in `L(A)`. -/
noncomputable def minimalBuildingSet {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.filter _ (fun X => ¬ IsReducibleFlat A X) (fun _ => Classical.propDecidable _)
    (maximalBuildingSet A)

/-- Modularity of a flat `X in L(A)`: `codim(X \cap Y) + codim(X + Y) = codim(X) + codim(Y)` with
`X + Y in L(A)` for every flat `Y in L(A)` (Stanley's modularity condition in `L(A)`). -/
def IsModularFlat {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ)))
    (X : Submodule ℂ (Fin n → ℂ)) : Prop :=
  X ∈ intersectionLattice A ∧ ∀ Y ∈ intersectionLattice A, X ⊔ Y ∈ intersectionLattice A

/-- Supersolvability of an essential arrangement `A` in `C^n`: existence of a complete chain
`C^n = X_0 > X_1 > ... > X_n = {0}` of modular flats in `L(A)` with `codim_C(X_k) = k`. -/
def IsSupersolvableArrangement {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∃ X : Fin (n + 1) → Submodule ℂ (Fin n → ℂ),
    (∀ k : Fin (n + 1), IsModularFlat A (X k) ∧ Module.finrank ℂ (X k) + k.1 = n) ∧
      ∀ j k : Fin (n + 1), j ≤ k → X k ≤ X j

/-- Extended vertex coordinate on `Fin (n + 1)` identifying `C^{n + 1} / C . 1` with `Fin n -> C`
by gauging the last vertex `Fin.last n` to `0`. -/
def vertexCoord {n : ℕ} (u : Fin (n + 1)) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : u.1 < n then LinearMap.proj ⟨u.1, h⟩ else 0

/-- The essential graphic central hyperplane arrangement `A(Gamma)` in `C^{n + 1} / C . 1 ~= C^n`
associated with a simple graph `Gamma` on `Fin (n + 1)`, with hyperplanes `x_u = x_v` for edges
`{u, v}` of `Gamma`. -/
noncomputable def graphicArrangement {n : ℕ} (Gamma : SimpleGraph (Fin (n + 1))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
    (fun p : Fin (n + 1) × Fin (n + 1) => LinearMap.ker (vertexCoord p.1 - vertexCoord p.2))
    (@Finset.filter _ (fun p : Fin (n + 1) × Fin (n + 1) => Gamma.Adj p.1 p.2)
      (fun _ => Classical.propDecidable _) Finset.univ)

/-- A vertex subset `B` of `Gamma` induces a `2`-vertex-connected subgraph if `|B| >= 3`,
`Gamma[B]` is connected, and `Gamma[B \ {v}]` remains connected for every `v in B`. -/
def IsTwoConnectedInduced {m : ℕ} (Gamma : SimpleGraph (Fin m)) (B : Finset (Fin m)) : Prop :=
  3 ≤ B.card ∧ (Gamma.induce (B : Set (Fin m))).Connected ∧
    ∀ v ∈ B, (Gamma.induce ((B.erase v : Finset (Fin m)) : Set (Fin m))).Connected

/-- A simple graph `Gamma` on `Fin (n + 1)` admits a block host tree if there exists a tree `T` on
`Fin (n + 1)` (not required to be a subgraph of `Gamma`) on which every proper `2`-connected
induced vertex subset `B` (`3 <= |B| <= n`) induces a connected subtree (i.e., the hypergraph of
proper `2`-connected induced blocks is arboreal in the sense of Flament). -/
def HasBlockHostTree {n : ℕ} (Gamma : SimpleGraph (Fin (n + 1))) : Prop :=
  ∃ T : SimpleGraph (Fin (n + 1)), T.IsTree ∧
    ∀ B : Finset (Fin (n + 1)), B.card ≤ n → IsTwoConnectedInduced Gamma B →
      (T.induce (B : Set (Fin (n + 1)))).Connected

private structure wga_TopBox (α : Type*) where
 t : TopologicalSpace α
private noncomputable def wgeo_projBox (V : Type*) [AddCommGroup V] [Module ℂ V]
 [TopologicalSpace V] : wga_TopBox (Projectivization ℂ V) :=
 ⟨@instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ V) inferInstance⟩
private noncomputable def wgeo_ambBox {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) :
 wga_TopBox (AmbientProduct G) :=
 ⟨@instTopologicalSpaceProd _ _ (wgeo_projBox (Fin n → ℂ)).t
  (@Pi.topologicalSpace _ _ fun X => (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t)⟩
private lemma wga_p {p} (h : ¬p → False) : p := Classical.byContradiction h
private lemma wgeo_normSq_pos {r : ℕ} {v : Fin r → ℂ} (hv : v ≠ 0) :
 0 < ∑ a : Fin r, ‖v a‖ ^ 2 :=
 let ⟨a, ha⟩ := Function.ne_iff.mp hv
 Finset.sum_pos' (fun i _ => sq_nonneg ‖v i‖) ⟨a, Finset.mem_univ a, by positivity⟩
private noncomputable def wgeo_vecProj {r : ℕ} (v : Fin r → ℂ) : Fin r × Fin r → ℂ :=
 fun ij => (v ij.1 * starRingEnd ℂ (v ij.2)) / ((∑ a : Fin r, ‖v a‖ ^ 2 : ℝ) : ℂ)
private lemma wgeo_vecProj_smul {r : ℕ} (c : ℂ) (hc : c ≠ 0) (v : Fin r → ℂ) : wgeo_vecProj (c • v)
 = wgeo_vecProj v := by
 ext ⟨i, j⟩
 simp only [wgeo_vecProj, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_pow,
  ← Finset.mul_sum, Complex.ofReal_mul]
 rw [show c * v i * (starRingEnd ℂ c * starRingEnd ℂ (v j)) =
  (c * starRingEnd ℂ c) * (v i * starRingEnd ℂ (v j)) by ring,
  Complex.mul_conj, Complex.normSq_eq_norm_sq,
  mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
private noncomputable def wgeo_projEmbed {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
 (e : V ≃ₗ[ℂ] (Fin r → ℂ)) (p : Projectivization ℂ V) : Fin r × Fin r → ℂ :=
 Projectivization.lift (fun v => wgeo_vecProj (e v.1))
  (fun a b t h => by
   have ht : (t : ℂ) ≠ 0 := by
    intro h0
    apply a.2
    rw [h, h0, zero_smul]
   change wgeo_vecProj (e a.1) = wgeo_vecProj (e b.1)
   rw [h, map_smul, wgeo_vecProj_smul t ht]) p
private lemma wgeo_projEmbed_mk {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
 (e : V ≃ₗ[ℂ] (Fin r → ℂ)) (v : V) (hv : v ≠ 0) :
 wgeo_projEmbed e (Projectivization.mk ℂ v hv) = wgeo_vecProj (e v) := rfl
private lemma wgeo_projEmbed_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ} (e : V
 ≃ₗ[ℂ] (Fin r → ℂ)) : Function.Injective (wgeo_projEmbed e) := by
 intro p q h
 induction p using Projectivization.ind with | h u k =>
 induction q using Projectivization.ind with | h v b =>
 obtain ⟨j, f⟩ := Function.ne_iff.mp (e.map_ne_zero_iff.mpr b)
 have c : ∀ {w : V}, w ≠ 0 → ((∑ a, ‖e w a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun m =>
  Complex.ofReal_ne_zero.mpr (wgeo_normSq_pos (e.map_ne_zero_iff.mpr m)).ne'
 have d : e u j ≠ 0 := fun n => div_ne_zero (mul_ne_zero f ((map_ne_zero (starRingEnd ℂ)).mpr f))
  (c b) (by simpa [wgeo_projEmbed_mk, wgeo_vecProj, n] using (congr_fun h (j, j)).symm)
 have g : starRingEnd ℂ (e u j) / ((∑ a, ‖e u a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr d) (c k)
 have o : starRingEnd ℂ (e v j) / ((∑ a, ‖e v a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr f) (c b)
 refine (Projectivization.mk_eq_mk_iff ℂ u v k b).mpr ⟨Units.mk0 _ (div_ne_zero o g),
  e.injective (funext fun i => (mul_right_cancel₀ g ?_).symm)⟩
 have l : wgeo_vecProj (e u) (i, j) = wgeo_vecProj (e v) (i, j) := congr_fun h (i, j)
 simp only [wgeo_vecProj] at l
 simp only [Units.smul_def, Units.val_mk0, map_smul, Pi.smul_apply, smul_eq_mul]
 rw [← mul_div_assoc, l, mul_div_assoc, mul_right_comm, div_mul_cancel₀ _ g, mul_comm]
private lemma wgeo_continuous_vecProj {r : ℕ} :
 Continuous (fun v : {v : Fin r → ℂ // v ≠ 0} => wgeo_vecProj v.1) :=
 continuous_pi fun ij => Continuous.div
  (((continuous_apply ij.1).comp continuous_subtype_val).mul
   (Complex.continuous_conj.comp ((continuous_apply ij.2).comp continuous_subtype_val)))
  (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun a _ =>
   (((continuous_apply a).comp continuous_subtype_val).norm).pow 2))
  fun v => Complex.ofReal_ne_zero.mpr (wgeo_normSq_pos v.2).ne'
private lemma wga_a {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {r : ℕ} (e : V
 ≃ₗ[ℂ] (Fin r → ℂ)) (he : Continuous e) : @Continuous _ _ (wgeo_projBox V).t _ (wgeo_projEmbed e)
 := by
 let _ := (wgeo_projBox V).t
 exact continuous_coinduced_dom.mpr (wgeo_continuous_vecProj.comp
  ((he.comp continuous_subtype_val).subtype_mk fun v => e.map_ne_zero_iff.mpr v.2))
private lemma wga_b {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
 [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (X : Submodule ℂ (Fin n → ℂ))
 (e : ((Fin n → ℂ) ⧸ X) →ₗ[ℂ] W) : Continuous e :=
 (Submodule.isQuotientMap_mkQ X).continuous_iff.mpr
  (LinearMap.continuous_of_finiteDimensional (e.comp X.mkQ))
private lemma wga_c {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {r : ℕ} (e : V
 ≃ₗ[ℂ] (Fin r → ℂ)) (hs : Continuous e.symm) : @CompactSpace (Projectivization ℂ V) (wgeo_projBox
 V).t := by
 let _ := (wgeo_projBox V).t
 by_cases f : r = 0
 · exact ⟨by convert isCompact_empty; exact Set.eq_empty_of_forall_notMem fun p _ =>
    Projectivization.ind (fun v a => a (e.injective (funext fun i => (f ▸ i).elim0))) p⟩
 · let S : Set (Fin r → ℂ) := Metric.sphere 0 1
   have c : ∀ x : S, e.symm x.1 ≠ 0 := fun x d => by
    simpa [e.symm.map_eq_zero_iff.mp d] using mem_sphere_zero_iff_norm.mp x.2
   let g : S → Projectivization ℂ V := fun x => Projectivization.mk ℂ (e.symm x.1) (c x)
   have j : Continuous g := continuous_quot_mk.comp ((hs.comp continuous_subtype_val).subtype_mk c)
   have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1); refine ⟨?_⟩
   convert isCompact_range j
   refine (Set.eq_univ_of_forall fun p => ?_).symm
   induction p using Projectivization.ind with | h v a =>
   have b : ‖e v‖ ≠ 0 := norm_ne_zero_iff.mpr (e.map_ne_zero_iff.mpr a)
   refine ⟨⟨((‖e v‖ : ℂ)⁻¹) • e v, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ b]⟩,
    (Projectivization.mk_eq_mk_iff ℂ _ v _ a).mpr
     ⟨(Units.mk0 _ (Complex.ofReal_ne_zero.mpr b))⁻¹, by simp [Units.smul_def]⟩⟩
private lemma wgeo_proj_t2 {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {r : ℕ} (e
 : V ≃ₗ[ℂ] (Fin r → ℂ)) (he : Continuous e) : @T2Space (Projectivization ℂ V) (wgeo_projBox V).t
 := by
 let _ := (wgeo_projBox V).t
 exact T2Space.of_injective_continuous (wgeo_projEmbed_injective e) (wga_a e he)
private noncomputable def wgeo_ambEmbed {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 (coords : QuotientCoords G) (y : AmbientProduct G) :
 (Fin n × Fin n → ℂ) ×
  ∀ X : G, Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) ×
   Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → ℂ :=
 (wgeo_projEmbed (LinearEquiv.refl ℂ (Fin n → ℂ)) y.1,
  fun X => wgeo_projEmbed (coords X) (y.2 X))
private lemma wgeo_amb_isClosedMap {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))} (coords :
 QuotientCoords G) :
 let _ : TopologicalSpace (AmbientProduct G) := (wgeo_ambBox G).t
 Continuous
 (wgeo_ambEmbed coords) ∧ Function.Injective (wgeo_ambEmbed coords) ∧ CompactSpace (AmbientProduct
 G) ∧ T2Space (AmbientProduct G) := by
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ : ∀ X : G, TopologicalSpace _ := fun X => (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 have b : Continuous (wgeo_ambEmbed coords) :=
  ((wga_a _ continuous_id).comp continuous_fst).prodMk (continuous_pi fun X =>
   (wga_a (coords X) (wga_b X.1 (coords X).toLinearMap)).comp
    ((continuous_apply X).comp continuous_snd))
 have a : Function.Injective (wgeo_ambEmbed coords) := fun _ _ h =>
  Prod.ext (wgeo_projEmbed_injective _ (congr_arg Prod.fst h))
   (funext fun X => wgeo_projEmbed_injective _ (congr_fun (congr_arg Prod.snd h) X))
 have : CompactSpace (AmbientProduct G) := @instCompactSpaceProd _ _ _ _
  (wga_c (LinearEquiv.refl ℂ _) continuous_id) (@Pi.compactSpace _ _ _ fun X =>
   wga_c (coords X) (LinearMap.continuous_of_finiteDimensional (coords X).symm.toLinearMap))
 exact ⟨b, a, inferInstance, T2Space.of_injective_continuous a b⟩
private def wga_unitCube (m : ℕ) : Set (Fin m → ℝ) :=
 Set.Icc (0 : Fin m → ℝ) 1
private def wgeo_hasDim {α : Type*} (d : α → α → ℝ) (S : Set α) (m : ℕ) : Prop :=
 ∃ (f : ℕ → (Fin m → ℝ) → α) (C : ℕ → ℝ),
  (∀ k, 0 ≤ C k) ∧
  (∀ k, ∀ x ∈ wga_unitCube m, ∀ y ∈ wga_unitCube m, d (f k x) (f k y) ≤ C k * dist x y) ∧
  S ⊆ ⋃ k, f k '' wga_unitCube m
private lemma wga_d {m} {x} (h : x ∈ wga_unitCube m) (i) : 0 ≤ x i ∧ x i ≤ 1 := ⟨h.1 i, h.2 i⟩
private lemma wga_e {m K} (q : 1 ≤ K) {x} (p : x ∈ wga_unitCube m) :
 ∃ a : Fin m → Fin K, ∀ i, (a i : ℝ) ≤ x i * K ∧ x i * K ≤ a i + 1 := by
 have b : (0 : ℝ) < K := by positivity
 refine ⟨fun i => ⟨min (K - 1) ⌊x i * K⌋₊, by omega⟩, fun i => ⟨(Nat.cast_le.mpr
  (Nat.min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (p.1 i) b.le)), ?_⟩⟩
 dsimp only; by_cases h : ⌊x i * K⌋₊ ≤ K - 1
 · rw [Nat.min_eq_right h]; exact (Nat.lt_floor_add_one _).le
 · rw [Nat.min_eq_left (by omega), Nat.cast_sub q, Nat.cast_one, sub_add_cancel]
   simpa using mul_le_mul_of_nonneg_right (p.2 i) b.le
private lemma wga_f {m N} (hm : m < N) (f : _ → Fin N → ℝ) (C) (hC : 0 ≤ C)
 (hf : ∀ x ∈ wga_unitCube m, ∀ y ∈ wga_unitCube m, dist (f x) (f y) ≤ C * dist x y) :
 MeasureTheory.volume (f '' wga_unitCube m) = 0 := by
 have r : ∀ K : ℕ, 1 ≤ K → MeasureTheory.volume (f '' wga_unitCube m) ≤
   ENNReal.ofReal ((2 * (C + 1)) ^ N / (K : ℝ) ^ (N - m)) := fun K k => by
  have e : (0 : ℝ) < K := by positivity
  let S : (Fin m → Fin K) → Set (Fin m → ℝ) := fun a =>
   wga_unitCube m ∩ Set.Icc (fun i => (a i : ℝ) / K) fun i => ((a i : ℝ) + 1) / K
  refine ((MeasureTheory.measure_mono (Set.image_subset_iff.mpr fun x d => by
    obtain ⟨a, n⟩ := wga_e k d; exact Set.mem_iUnion.mpr ⟨a, x, ⟨d, fun i =>
     (div_le_iff₀ e).mpr (n i).1, fun i => (le_div_iff₀ e).mpr (n i).2⟩, rfl⟩)).trans
   (MeasureTheory.measure_iUnion_fintype_le _ fun a => f '' S a)).trans
   ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal ((2 * (C + 1) / K) ^ N)) fun a _ => ?_).trans
    ?_)
  · rcases (S a).eq_empty_or_nonempty with o | ⟨b, c⟩; · simp [o]
    let R := (C + 1) / K
    refine (MeasureTheory.measure_mono (t := Set.Icc (fun j => f b j - R) fun j => f b j + R)
     (Set.image_subset_iff.mpr fun x d => ?_)).trans ?_
    · have p : dist (f x) (f b) ≤ R := (hf x d.1 b c.1).trans
       ((mul_le_mul (by linarith) ((dist_pi_le_iff (by positivity)).mpr fun i => abs_le.mpr
        ⟨by linarith [d.2.1 i, c.2.2 i, add_div (a i : ℝ) 1 K],
         by linarith [d.2.2 i, c.2.1 i, add_div (a i : ℝ) 1 K]⟩)
        dist_nonneg (by linarith)).trans_eq (mul_one_div _ _))
      have l : ∀ j, |f x j - f b j| ≤ R := fun j =>
       by simpa [Real.dist_eq] using (dist_le_pi_dist (f x) (f b) j).trans p
      exact ⟨fun j => by linarith [(abs_le.mp (l j)).1],
       fun j => by linarith [(abs_le.mp (l j)).2]⟩
    · rw [← Set.pi_univ_Icc, MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc, show ∀ j, f b j + R - (f b j - R) = 2 * (C + 1) / K from
       fun _ => by dsimp [R]; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by positivity) N).symm.le
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
     Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
     ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by
     push_cast; rw [div_pow, pow_sub₀ _ e.ne' hm.le]; field_simp [e.ne']))
 refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun h hε _ => ?_) bot_le
 rw [zero_add]; obtain ⟨K, k⟩ := exists_nat_gt ((2 * (C + 1)) ^ N / (h : ℝ))
 have hεr : 0 < (h : ℝ) := by exact_mod_cast hε
 have s : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (N - m) := (Nat.cast_le.mpr K.le_succ).trans
  (le_self_pow₀ (by exact_mod_cast K.succ_pos) (by omega))
 exact (r (K + 1) K.succ_pos).trans ((ENNReal.ofReal_le_ofReal (q := (h : ℝ)) ((div_le_iff₀
  (pow_pos (Nat.cast_pos.mpr K.succ_pos) _)).mpr (by nlinarith [(div_lt_iff₀ hεr).mp k]))).trans
  (by simp))
private lemma wga_g {m N : ℕ} (hm : m < N) : ¬ wgeo_hasDim dist (wga_unitCube N) m := by
 rintro ⟨f, C, c, a, b⟩
 have h := (MeasureTheory.measure_mono b).trans_eq
  (MeasureTheory.measure_iUnion_null fun k => wga_f hm (f k) (C k) (c k) (a k))
 rw [wga_unitCube, ← Set.pi_univ_Icc, MeasureTheory.volume_pi_pi] at h
 simp [Real.volume_Icc] at h
private lemma wgeo_hasDim_mono {α : Type*} {d : α → α → ℝ} {S T : Set α} {m : ℕ}
 (hST : S ⊆ T) (hT : wgeo_hasDim d T m) : wgeo_hasDim d S m :=
 let ⟨f, C, hC, hf, hc⟩ := hT; ⟨f, C, hC, hf, hST.trans hc⟩
private lemma wgeo_hasDim_mono_nat {α : Type*} {d : α → α → ℝ} {S : Set α} {m1 m2 : ℕ} (hm : m1 ≤
 m2) (hS : wgeo_hasDim d S m1) : wgeo_hasDim d S m2 := by
 obtain ⟨f, C, g, l, m⟩ := hS
 refine ⟨fun k x => f k fun i => x (Fin.castLE hm i), C, g, fun k x c y b =>
  (l k _ ⟨fun _ => c.1 _, fun _ => c.2 _⟩ _ ⟨fun _ => b.1 _, fun _ => b.2 _⟩).trans
   (mul_le_mul_of_nonneg_left ((dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y _)
    (g k)), fun a n => ?_⟩
 obtain ⟨k, u, e, rfl⟩ := Set.mem_iUnion.mp (m n)
 exact Set.mem_iUnion.mpr ⟨k, fun j => if h : j.1 < m1 then u ⟨j.1, h⟩ else 0,
  ⟨fun j => by dsimp; split_ifs; exacts [e.1 _, le_rfl],
   fun j => by dsimp; split_ifs; exacts [e.2 _, zero_le_one]⟩, by simp⟩
private lemma wga_h {α : Type*} {d : α → α → ℝ} {S : ℕ → Set α} {m : ℕ} (hS : ∀ n, wgeo_hasDim d (S
 n) m) : wgeo_hasDim d (⋃ n, S n) m := by
 choose f C i e g using hS
 refine ⟨fun p => f p.unpair.1 p.unpair.2, fun p => C p.unpair.1 p.unpair.2,
  fun _ => i _ _, fun _ => e _ _, fun a h => ?_⟩
 obtain ⟨n, c⟩ := Set.mem_iUnion.mp h; obtain ⟨k, x, b, rfl⟩ := Set.mem_iUnion.mp (g n c)
 exact Set.mem_iUnion.mpr ⟨Nat.pair n k, x, b, by simp⟩
private lemma wgeo_hasDim_biUnion_finite {α ι : Type*} {d : α → α → ℝ} {I : Set ι} (hI : I.Finite)
 (a_def : α) (hd0 : ∀ x, d x x ≤ 0) {S : ι → Set α} {m : ℕ} (hS : ∀ i ∈ I, wgeo_hasDim d (S i) m) :
 wgeo_hasDim d (⋃ i ∈ I, S i) m := by
 rcases I.eq_empty_or_nonempty with rfl | hne
 · exact ⟨fun _ _ => a_def, fun _ => 0, fun _ => le_rfl,
    fun _ _ _ _ _ => by simpa using hd0 a_def, by simp⟩
 · obtain ⟨e, g⟩ := (Set.countable_iff_exists_surjective hne).mp hI.countable
   refine wgeo_hasDim_mono (fun a b => ?_) (wga_h fun k => hS (e k).1 (e k).2)
   obtain ⟨i, f, b⟩ := Set.mem_iUnion₂.mp b; obtain ⟨k, c⟩ := g ⟨i, f⟩
   exact Set.mem_iUnion.mpr ⟨k, c ▸ b⟩
private lemma wgeo_hasDim_point {α : Type*} {d : α → α → ℝ} (hd0 : ∀ x, d x x ≤ 0)
 (a : α) : wgeo_hasDim d {a} 0 :=
 ⟨fun _ _ => a, fun _ => 0, fun _ => le_rfl, fun _ _ _ _ _ => by simpa using hd0 a,
  fun _ hx => Set.mem_iUnion.mpr ⟨0, 0, ⟨fun i => i.elim0, fun i => i.elim0⟩, hx.symm⟩⟩
private lemma wgeo_hasDim_prod {α β : Type*} {d1 : α → α → ℝ} {d2 : β → β → ℝ} {S1 : Set α} {S2 :
 Set β} {m1 m2 : ℕ} (h1 : wgeo_hasDim d1 S1 m1) (h2 : wgeo_hasDim d2 S2 m2) : wgeo_hasDim (fun p q :
 α × β => max (d1 p.1 q.1) (d2 p.2 q.2)) (S1 ×ˢ S2) (m1 + m2) := by
 obtain ⟨f1, C1, e, k, m⟩ := h1; obtain ⟨f2, C2, n, h, l⟩ := h2
 refine ⟨fun p x => (f1 p.unpair.1 (x ∘ Fin.castAdd m2), f2 p.unpair.2 (x ∘ Fin.natAdd m1)),
  fun p => max (C1 p.unpair.1) (C2 p.unpair.2), fun _ => le_max_of_le_left (e _),
  fun _ x g y f => max_le
   ((k _ _ ⟨fun _ => g.1 _, fun _ => g.2 _⟩ _ ⟨fun _ => f.1 _, fun _ => f.2 _⟩).trans
    (mul_le_mul (le_max_left _ _) ((dist_pi_le_iff dist_nonneg).mpr fun _ => dist_le_pi_dist x y _)
     dist_nonneg (le_max_of_le_left (e _))))
   ((h _ _ ⟨fun _ => g.1 _, fun _ => g.2 _⟩ _ ⟨fun _ => f.1 _, fun _ => f.2 _⟩).trans
    (mul_le_mul (le_max_right _ _) ((dist_pi_le_iff dist_nonneg).mpr fun _ => dist_le_pi_dist x y _)
     dist_nonneg (le_max_of_le_right (n _)))), ?_⟩
 rintro ⟨a, b⟩ ⟨v, u⟩; obtain ⟨t, r, d, rfl⟩ := Set.mem_iUnion.mp (m v)
 obtain ⟨s, o, c, rfl⟩ := Set.mem_iUnion.mp (l u)
 exact Set.mem_iUnion.mpr ⟨Nat.pair t s, Fin.append r o,
  ⟨Fin.addCases (fun i => by simpa using d.1 i) (fun j => by simpa using c.1 j),
   Fin.addCases (fun i => by simpa using d.2 i) (fun j => by simpa using c.2 j)⟩,
  by simp [Function.comp_def]⟩
private lemma wgeo_hasDim_locLip {α β : Type*} [PseudoMetricSpace α] [SecondCountableTopology α]
 [PseudoMetricSpace β] {S : Set α} {m : ℕ} (hS : wgeo_hasDim dist S m) (T : Set β) [Nonempty β] {R :
 α → β → Prop} (hTR : ∀ t ∈ T, ∃ s ∈ S, R s t) (hloc : ∀ s ∈ S, ∃ (r L : ℝ) (Φ : α → β), 0 < r ∧ 0 ≤
 L ∧ (∀ x ∈ Metric.ball s r, ∀ y ∈ Metric.ball s r, dist (Φ x) (Φ y) ≤ L * dist x y) ∧ ∀ s' ∈ S, s'
 ∈ Metric.ball s r → ∀ t, R s' t → Φ s' = t) : wgeo_hasDim dist T m := by
 let b0 := Classical.arbitrary β
 obtain ⟨f, C, hC, hf, H⟩ := hS
 choose o LS V D g N hRS using fun s : S => hloc s.1 s.2
 obtain ⟨O, J, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
  (fun s : S => Metric.ball s.1 (o s)) fun _ => Metric.isOpen_ball
 rcases O.eq_empty_or_nonempty with he | hne
 · refine ⟨fun _ _ => b0, fun _ => 0, fun _ => le_rfl, fun _ _ _ _ _ => by simp, fun t Y => ?_⟩
   obtain ⟨s, q, _⟩ := hTR t Y
   have hm : s ∈ ⋃ u ∈ O, Metric.ball u.1 (o u) :=
    hU ▸ Set.mem_iUnion.mpr ⟨⟨s, q⟩, Metric.mem_ball_self (D _)⟩
   simp [he] at hm
 obtain ⟨P, Z⟩ := (Set.countable_iff_exists_surjective hne).mp J
 let b : ℕ → (Fin m → ℕ) → (Fin m → ℝ) → Fin m → ℝ := fun K a u i => ((a i : ℝ) + u i) / (K + 1)
 let U : ℕ × ℕ × ℕ × (Fin m → ℕ) → Prop := fun w => (∀ i, w.2.2.2 i ≤ w.2.2.1) ∧
  ∀ u ∈ wga_unitCube m, f w.1 (b w.2.2.1 w.2.2.2 u) ∈ Metric.ball (P w.2.1).1.1 (o (P w.2.1).1)
 have e : ∀ K a, (∀ i, a i ≤ K) → ∀ u ∈ wga_unitCube m, b K a u ∈ wga_unitCube m :=
  fun K a Q u c => ⟨fun i => div_nonneg (add_nonneg (Nat.cast_nonneg _) (c.1 i)) (by positivity),
   fun i => (div_le_one (by positivity)).mpr
    (by linarith [show (a i : ℝ) ≤ K by exact_mod_cast Q i, (wga_d c i).2])⟩
 have F : ∀ (K : ℕ) a u v, dist (b K a u) (b K a v) ≤ dist u v / (K + 1) := fun K a u v =>
  (dist_pi_le_iff (by positivity)).mpr fun i => by
   rw [Real.dist_eq, show b K a u i - b K a v i = (u i - v i) / (K + 1) by dsimp [b]; ring,
    abs_div, abs_of_pos (show (0 : ℝ) < K + 1 by positivity)]
   exact div_le_div_of_nonneg_right (by simpa [Real.dist_eq] using dist_le_pi_dist u v i)
    (by positivity)
 obtain ⟨d, hdc⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × (Fin m → ℕ))
 let _ : DecidablePred U := Classical.decPred _
 refine ⟨fun n u => if U (d n) then V (P (d n).2.1).1
   (f (d n).1 (b (d n).2.2.1 (d n).2.2.2 u)) else b0,
  fun n => if U (d n) then LS (P (d n).2.1).1 * C (d n).1 else 0,
  fun n => by dsimp; split_ifs; exacts [mul_nonneg (g _) (hC _), le_rfl],
  fun n u c v p => ?_, fun t Y => ?_⟩
 · dsimp; split_ifs with A; swap; · simp
   refine (N _ _ (A.2 u c) _ (A.2 v p)).trans ((mul_le_mul_of_nonneg_left
    (hf _ _ (e _ _ A.1 u c) _ (e _ _ A.1 v p)) (g _)).trans ?_)
   rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ((F ..).trans
    (div_le_self dist_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (d n).2.2.1])))
    (mul_nonneg (g _) (hC _))
 · obtain ⟨s, q, M⟩ := hTR t Y
   obtain ⟨y, W, B⟩ := Set.mem_iUnion₂.mp (hU.symm.subset
    (Set.mem_iUnion.mpr ⟨(⟨s, q⟩ : S), Metric.mem_ball_self (D ⟨s, q⟩)⟩))
   obtain ⟨j, hj⟩ := Z ⟨y, W⟩; obtain ⟨k, z, hz, G⟩ := Set.mem_iUnion.mp (H q)
   have hδ : 0 < o y - dist (f k z) y.1 := sub_pos.mpr (G.symm ▸ Metric.mem_ball.mp B)
   obtain ⟨K, hK⟩ := exists_nat_gt (C k / (o y - dist (f k z) y.1))
   have l : (0 : ℝ) < K + 1 := by positivity
   obtain ⟨a, Q⟩ := wga_e K.succ_pos hz; let u : Fin m → ℝ := fun i => z i * (K + 1) - a i
   have c : u ∈ wga_unitCube m :=
    ⟨fun i => by have h := (Q i).1; push_cast at h; exact sub_nonneg.mpr h,
     fun i => by have h := (Q i).2; push_cast at h; exact sub_le_iff_le_add'.mpr h⟩
   have E : b K (fun i => (a i).1) u = z := funext fun i => by
    dsimp [b, u]; rw [add_sub_cancel, mul_div_cancel_right₀ _ l.ne']
   obtain ⟨n, hn⟩ := hdc (k, j, K, fun i => (a i).1)
   have A : U (k, j, K, fun i => (a i).1) := ⟨fun i => Nat.lt_succ_iff.mp (a i).2, fun v p => by
    dsimp only; rw [hj, Metric.mem_ball]
    have hd : dist (b K (fun i => (a i).1) v) z ≤ 1 / (K + 1) := E ▸ (F ..).trans
     (div_le_div_of_nonneg_right ((dist_pi_le_iff zero_le_one).mpr fun i => abs_le.mpr
      ⟨by linarith [(wga_d p i).1, (wga_d c i).2], by linarith [(wga_d p i).2, (wga_d c i).1]⟩)
      l.le)
    have h1 : C k * (1 / ((K : ℝ) + 1)) < o y - dist (f k z) y.1 := by
     rw [mul_one_div, div_lt_iff₀ l]; nlinarith [(div_lt_iff₀ hδ).mp hK]
    linarith [dist_triangle (f k (b K (fun i => (a i).1) v)) (f k z) y.1,
     (hf k _ (e K _ (fun i => Nat.lt_succ_iff.mp (a i).2) v p) z hz).trans
      (mul_le_mul_of_nonneg_left hd (hC k))]⟩
   exact Set.mem_iUnion.mpr ⟨n, u, c, by simp [hn, A, E, G, hj, hRS y s q B t M]⟩
private lemma wgeo_vecProj_lip {r : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) {u v : Fin r → ℂ} (hu0 :
 δ ≤ ∑ a, ‖u a‖ ^ 2) (hv0 : δ ≤ ∑ a, ‖v a‖ ^ 2) (huR : ∀ a, ‖u a‖ ≤ R) (hvR : ∀ a, ‖v a‖ ≤ R) : dist
 (wgeo_vecProj u) (wgeo_vecProj v) ≤ (2 * R / δ + 2 * (r : ℝ) * R ^ 3 / δ ^ 2) * dist u v := by
 have e : 0 ≤ R := by linarith
 have c : 0 < ∑ a, ‖u a‖ ^ 2 := hδ.trans_le hu0; have d : 0 < ∑ a, ‖v a‖ ^ 2 := hδ.trans_le hv0
 refine (dist_pi_le_iff (by positivity)).mpr fun ⟨i, j⟩ => ?_
 rw [dist_eq_norm, wgeo_vecProj, wgeo_vecProj]
 set b : ℝ := ∑ a, ‖u a‖ ^ 2; set sv : ℝ := ∑ a, ‖v a‖ ^ 2
 set A := u i * starRingEnd ℂ (u j); set B := v i * starRingEnd ℂ (v j)
 have f : ‖A - B‖ ≤ 2 * R * dist u v := by
  rw [show A - B = (u i - v i) * starRingEnd ℂ (u j) + v i * starRingEnd ℂ (u j - v j) by
   dsimp [A, B]; rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_; simp only [norm_mul, RingHomIsometric.norm_map, ← dist_eq_norm]
  linarith [mul_le_mul (dist_le_pi_dist u v i) (huR j) (norm_nonneg _) dist_nonneg,
   mul_le_mul (hvR i) (dist_le_pi_dist u v j) dist_nonneg e]
 have h : |sv - b| ≤ 2 * r * R * dist u v := (show |sv - b| ≤ ∑ a, |‖v a‖ ^ 2 - ‖u a‖ ^ 2| by
  simpa [sv, b, ← Finset.sum_sub_distrib] using
   Finset.abs_sum_le_sum_abs (fun a => ‖v a‖ ^ 2 - ‖u a‖ ^ 2) Finset.univ).trans
   ((Finset.sum_le_sum (g := fun _ => dist u v * (2 * R)) fun a _ => by
    rw [show ‖v a‖ ^ 2 - ‖u a‖ ^ 2 = (‖v a‖ - ‖u a‖) * (‖v a‖ + ‖u a‖) by ring, abs_mul,
     abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans (by
     simpa [dist_eq_norm, norm_sub_rev] using dist_le_pi_dist u v a))
     (by linarith [huR a, hvR a]) (by positivity) dist_nonneg).trans
    (by simp [nsmul_eq_mul]; linarith))
 have : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ne'
 have : (sv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.ne'
 rw [show A / (b : ℂ) - B / sv = (A - B) / b + B * ↑(sv - b) / ↑(b * sv) by
  push_cast; field_simp; ring]
 refine (norm_add_le _ _).trans ?_
 simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c, abs_of_pos d,
  show ‖B‖ = ‖v i‖ * ‖v j‖ by simp [B]]
 linarith [div_le_div₀ (by positivity) f hδ hu0, div_le_div₀ (by positivity)
  (mul_le_mul (mul_le_mul (hvR i) (hvR j) (norm_nonneg _) e) h (abs_nonneg _) (by positivity))
  (mul_pos hδ hδ) (mul_le_mul hu0 hv0 hδ.le c.le),
  show 2 * R * dist u v / δ + R * R * (2 * r * R * dist u v) / (δ * δ) =
   (2 * R / δ + 2 * r * R ^ 3 / δ ^ 2) * dist u v by ring]
private lemma wgeo_proj_hasDim {r : ℕ} (hr : 1 ≤ r) : wgeo_hasDim dist (Set.range (wgeo_projEmbed
 (LinearEquiv.refl ℂ (Fin r → ℂ)))) (2 * (r - 1)) := by
 obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
 let c : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (mul_comm k 2))
 have F : ∀ (a : Fin (k + 1)) (K : ℕ), wgeo_hasDim dist
   {P | ∃ v : Fin (k + 1) → ℂ, v a = 1 ∧ (∀ i, ‖v i‖ ≤ K + 1) ∧ P = wgeo_vecProj v} (2 * k) :=
  fun a K => by
   let R : ℝ := K + 1; have d : 0 < R := by positivity
   let g : (Fin (2 * k) → ℝ) → Fin (k + 1) → ℂ := fun x =>
    a.insertNth 1 fun j => ⟨R * (2 * x (c (j, 0)) - 1), R * (2 * x (c (j, 1)) - 1)⟩
   have B : ∀ x, (1 : ℝ) ≤ ∑ i, ‖g x i‖ ^ 2 := fun x =>
    (by simp [g] : (1 : ℝ) = ‖g x a‖ ^ 2).le.trans
     (Finset.single_le_sum (f := fun i => ‖g x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
   have A : ∀ x ∈ wga_unitCube (2 * k), ∀ i, ‖g x i‖ ≤ 2 * R := fun x l => a.succAboveCases
    (by simp [g]; linarith [Nat.cast_nonneg (α := ℝ) K]) fun j => by
     have b : ∀ s, |R * (2 * x s - 1)| ≤ R := fun s => (abs_mul _ _).trans_le (by
      rw [abs_of_pos d]; exact mul_le_of_le_one_right d.le
       (abs_le.mpr ⟨by linarith [(wga_d l s).1], by linarith [(wga_d l s).2]⟩))
     simpa [g] using (Complex.norm_le_abs_re_add_abs_im _).trans
      (by linarith [b (c (j, 0)), b (c (j, 1))])
   let L : ℝ := 2 * (2 * R) / 1 + 2 * ↑(k + 1) * (2 * R) ^ 3 / 1 ^ 2
   have G : 0 ≤ L := by positivity
   refine ⟨fun _ => wgeo_vecProj ∘ g, fun _ => L * (4 * R), fun _ => by positivity,
    fun _ x l y D => (wgeo_vecProj_lip zero_lt_one
     (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) K])
     (B x) (B y) (A x l) (A y D)).trans ?_, ?_⟩
   · change L * dist (g x) (g y) ≤ _; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left
      ((dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr fun i => ?_) G
     refine a.succAboveCases (by simp only [g, Fin.insertNth_apply_same, dist_self]; positivity)
      (fun j => ?_) i
     have b : ∀ s, |R * (2 * x s - 1) - R * (2 * y s - 1)| ≤ 2 * R * dist x y := fun s => by
      rw [show R * (2 * x s - 1) - R * (2 * y s - 1) = 2 * R * (x s - y s) by ring, abs_mul,
       abs_of_pos (show 0 < 2 * R by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist x y s)
       (by positivity)
     rw [dist_eq_norm]; simpa [g] using (Complex.norm_le_abs_re_add_abs_im _).trans
      (by dsimp; linarith [b (c (j, 0)), b (c (j, 1))])
   · rintro _ ⟨v, m, e, rfl⟩
     let t : Fin (2 * k) → ℝ := fun s => if (c.symm s).2 = 0 then (v (a.succAbove (c.symm s).1)).re
      else (v (a.succAbove (c.symm s).1)).im
     have q : ∀ s, |t s| ≤ R := fun s => by
      dsimp [t]; split_ifs
      exacts [(Complex.abs_re_le_norm _).trans (e _), (Complex.abs_im_le_norm _).trans (e _)]
     have w : ∀ s, 0 ≤ (t s / R + 1) / 2 ∧ (t s / R + 1) / 2 ≤ 1 := fun s =>
      ⟨by linarith [(div_le_div_iff_of_pos_right d).mpr (abs_le.mp (q s)).1,
        neg_div R R, div_self d.ne'],
       by linarith [(div_le_div_iff_of_pos_right d).mpr (abs_le.mp (q s)).2, div_self d.ne']⟩
     refine Set.mem_iUnion.mpr ⟨0, fun s => (t s / R + 1) / 2, ⟨fun s => (w s).1, fun s => (w s).2⟩,
      congr_arg wgeo_vecProj (funext (a.succAboveCases (by simp [g, m]) fun j => ?_))⟩
     have o : ∀ u : ℝ, R * (2 * ((u / R + 1) / 2) - 1) = u := fun u => by field_simp [d.ne']; ring
     exact Complex.ext (by simp [g, t, o]) (by simp [g, t, o])
 refine wgeo_hasDim_mono ?_ (wga_h fun n => F ⟨n.unpair.1 % (k + 1), Nat.mod_lt _ hr⟩ n.unpair.2)
 rintro _ ⟨p, rfl⟩; induction p using Projectivization.ind with | h u E =>
 obtain ⟨a, z⟩ := Function.ne_iff.mp E; obtain ⟨K, H⟩ := exists_nat_gt ‖(u a)⁻¹ • u‖
 refine Set.mem_iUnion.mpr ⟨Nat.pair a.1 K, by
  simpa [Nat.mod_eq_of_lt a.2] using ⟨(u a)⁻¹ • u, inv_mul_cancel₀ z,
   fun i => (norm_le_pi_norm _ i).trans (by linarith),
   (wgeo_vecProj_smul _ (inv_ne_zero z) u).symm⟩⟩
private lemma wgeo_proj_not_hasDim {V : Type*} [AddCommGroup V] [Module ℂ V] {r m : ℕ} (hr : 1 ≤ r)
 (hm : m < 2 * (r - 1)) (e : V ≃ₗ[ℂ] (Fin r → ℂ)) : ¬ wgeo_hasDim dist (Set.range (wgeo_projEmbed
 e)) m := by
 rintro ⟨f, C, U, T, w⟩; obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
 let i : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (mul_comm k 2))
 let d : ℝ := (2 * (k + 1 : ℝ))⁻¹; have hδ : 0 < d := by positivity
 let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
 let nm : (Fin (k + 1) × Fin (k + 1) → ℂ) → Fin (2 * k) → ℝ := fun P s =>
  cl (if (i.symm s).2 = 0 then (P ((i.symm s).1.succ, 0)).re else (P ((i.symm s).1.succ, 0)).im)
 let dn : (Fin (k + 1) × Fin (k + 1) → ℂ) → ℝ := fun P => max d (P (0, 0)).re
 let L : ℝ := 1 / d + 1 / d ^ 2
 refine wga_g hm ⟨fun n x s => nm (f n x) s / dn (f n x), fun n => L * C n,
  fun n => mul_nonneg (by positivity) (U n), fun n x l y O => ?_, fun x l => ?_⟩
 · rw [mul_assoc]; refine ((dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr
    fun s => ?_).trans (mul_le_mul_of_nonneg_left (T n x l y O) (by positivity))
   set P := f n x; set Q := f n y
   have z : 0 < dn P := hδ.trans_le (le_max_left _ _)
   have K : 0 < dn Q := hδ.trans_le (le_max_left _ _)
   have J : ∀ {a b}, |(P (a, b)).re - (Q (a, b)).re| ≤ dist P Q ∧
     |(P (a, b)).im - (Q (a, b)).im| ≤ dist P Q := fun {a b} =>
    have h : ‖P (a, b) - Q (a, b)‖ ≤ dist P Q := by simpa [dist_eq_norm] using dist_le_pi_dist P Q _
    ⟨(Complex.abs_re_le_norm (P _ - Q _)).trans h, (Complex.abs_im_le_norm (P _ - Q _)).trans h⟩
   have G : |dn Q - dn P| ≤ dist P Q := by
    simpa only [dn, max_comm d, abs_sub_comm] using (abs_max_sub_max_le_abs _ _ d).trans J.1
   have D : |nm P s - nm Q s| ≤ dist P Q := by
    have A : ∀ a b, |cl a - cl b| ≤ |a - b| := fun a b => by
     simp only [cl, max_comm (0 : ℝ)]; refine (abs_max_sub_max_le_abs _ _ _).trans ?_
     cases le_total 1 a <;> cases le_total 1 b <;> simp only [min_eq_left, min_eq_right, *] <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
       by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
    refine (A _ _).trans ?_; split_ifs; exacts [J.1, J.2]
   have B : |nm Q s| ≤ 1 := (abs_of_nonneg (show 0 ≤ nm Q s from le_max_left _ _)).trans_le
    (max_le zero_le_one (min_le_left _ _))
   rw [Real.dist_eq, show nm P s / dn P - nm Q s / dn Q =
    (nm P s - nm Q s) / dn P + nm Q s * (dn Q - dn P) / (dn P * dn Q) by
     field_simp [z.ne', K.ne']; ring]
   refine (abs_add_le _ _).trans ?_
   rw [abs_div, abs_div, abs_mul, abs_of_pos z, abs_of_pos (mul_pos z K)]
   dsimp [L]; linarith [div_le_div₀ (b := dn P) dist_nonneg D hδ (le_max_left _ _),
    div_le_div₀ (b := dn P * dn Q) dist_nonneg ((mul_le_of_le_one_left (abs_nonneg _) B).trans
     G) (sq_pos_of_pos hδ) (by
      rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hδ.le z.le),
    one_div_mul_eq_div d (dist P Q), one_div_mul_eq_div (d ^ 2) (dist P Q)]
 · let v : Fin (k + 1) → ℂ := Fin.cons 1 fun j => ⟨x (i (j, 0)), x (i (j, 1))⟩
   have o : v ≠ 0 := fun h => one_ne_zero (congr_fun h 0 : (1 : ℂ) = 0)
   set S := ∑ a, ‖v a‖ ^ 2; have c : 0 < S := wgeo_normSq_pos o
   have H : 1 ≤ S := (by simp [v] : (1 : ℝ) = ‖v 0‖ ^ 2).le.trans
    (Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
   have E : S ≤ 2 * (k + 1) := (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) (Fin.cases
    (by simp [v]) fun j _ => by
     simp only [v, Fin.cons_succ, Complex.sq_norm, Complex.normSq_mk]
     have p := wga_d l (i (j, 0)); have q := wga_d l (i (j, 1)); nlinarith)).trans
     (by simp [nsmul_eq_mul, mul_comm, Nat.cast_add_one])
   obtain ⟨n, u, R, F⟩ := Set.mem_iUnion.mp
    (w ⟨Projectivization.mk ℂ (e.symm v) (e.symm.map_ne_zero_iff.mpr o), rfl⟩)
   refine Set.mem_iUnion.mpr ⟨n, u, R, funext fun s => ?_⟩
   dsimp only; rw [F, wgeo_projEmbed_mk, e.apply_symm_apply]
   have N : dn (wgeo_vecProj v) = S⁻¹ := by
    simp only [dn, wgeo_vecProj, v, Fin.cons_zero, map_one, mul_one, one_div, ← Complex.ofReal_inv,
     Complex.ofReal_re]; exact max_eq_right (inv_anti₀ c E)
   have A : ∀ a, cl (x a / S) / S⁻¹ = x a := fun a => by
    rw [show cl (x a / S) = x a / S from (congr_arg (max 0)
     (min_eq_right (div_le_one_of_le₀ ((l.2 a).trans H) c.le))).trans
     (max_eq_right (div_nonneg (l.1 a) c.le)), div_inv_eq_mul, div_mul_cancel₀ _ c.ne']
   obtain ⟨⟨j, b⟩, rfl⟩ := i.surjective s
   have M : wgeo_vecProj v (j.succ, 0) = v j.succ / S := by simp [wgeo_vecProj, S]; simp [v]
   fin_cases b
   · simpa [nm, N, M, Complex.div_ofReal_re, v, ← div_inv_eq_mul] using A _
   · simpa [nm, N, M, Complex.div_ofReal_im, v, ← div_inv_eq_mul] using A _
private lemma wgeo_hasDim_pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, PseudoMetricSpace (β i)]
 [∀ i, Nonempty (β i)] (S : ∀ i, Set (β i)) (m : ι → ℕ) (hS : ∀ i, wgeo_hasDim dist (S i) (m i)) :
 wgeo_hasDim dist (Set.univ.pi S) (∑ i, m i) := by
 let _ : DecidableEq ι := Classical.typeDecidableEq ι
 suffices h : ∀ I : Finset ι, wgeo_hasDim dist (Set.univ.pi fun i : I => S i.1) (∑ i ∈ I, m i) by
  obtain ⟨f, C, d, n, o⟩ := h Finset.univ
  refine ⟨fun k x i => f k x ⟨i, Finset.mem_univ i⟩, C, d, fun k x b y e =>
   (dist_pi_le_iff (mul_nonneg (d k) dist_nonneg)).mpr fun i =>
    (dist_le_pi_dist _ _ ⟨i, _⟩).trans (n k x b y e), fun g l => ?_⟩
  obtain ⟨k, x, b, c⟩ := Set.mem_iUnion.mp (o fun i _ => l i.1 trivial)
  exact Set.mem_iUnion.mpr ⟨k, x, b, funext fun i => congr_fun c ⟨i, _⟩⟩
 intro I; induction I using Finset.induction_on with
 | empty => exact ⟨fun _ _ i => (Finset.notMem_empty _ i.2).elim, fun _ => 0, fun _ => le_rfl,
   fun _ _ _ _ _ => (dist_pi_le_iff (by simp)).mpr fun i => (Finset.notMem_empty _ i.2).elim,
   fun _ _ => Set.mem_iUnion.mpr ⟨0, 0, ⟨fun j => j.elim0, fun j => j.elim0⟩,
    funext fun i => (Finset.notMem_empty _ i.2).elim⟩⟩
 | @insert a J t r =>
  rw [Finset.sum_insert t]; obtain ⟨f, C, d, n, o⟩ := wgeo_hasDim_prod (hS a) r
  let mg : β a × (∀ j : J, β j.1) → ∀ i : (insert a J : Finset ι), β i.1 := fun p i =>
   if h : i.1 = a then h.symm ▸ p.1 else p.2 ⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 h⟩
  refine ⟨fun k x => mg (f k x), C, d, fun k x b y e =>
   (dist_pi_le_iff (mul_nonneg (d k) dist_nonneg)).mpr fun ⟨q, im⟩ => ?_, fun g l => ?_⟩
  · dsimp [mg]; split_ifs with h
    · subst h; exact (le_max_left _ _).trans (n k x b y e)
    · exact ((dist_le_pi_dist _ _ _).trans (le_max_right _ _)).trans (n k x b y e)
  · have s : (g ⟨a, Finset.mem_insert_self a J⟩,
      fun j : J => g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) ∈ S a ×ˢ Set.univ.pi fun j : J => S j.1 :=
     ⟨l ⟨a, Finset.mem_insert_self a J⟩ trivial,
      fun j _ => l ⟨j.1, Finset.mem_insert_of_mem j.2⟩ trivial⟩
    obtain ⟨k, x, b, c⟩ := Set.mem_iUnion.mp (o s)
    refine Set.mem_iUnion.mpr ⟨k, x, b, funext fun ⟨q, im⟩ => ?_⟩
    dsimp [mg]; rw [c]; split_ifs with h; · subst h; rfl
    · rfl
private lemma wgeo_not_union_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
 ℂ V] {ι : Type*} [Finite ι] (U : ι → Submodule ℂ V) (hU : ∀ i, U i ≠ ⊤) : (⋃ i, (U i : Set V)) ≠
 Set.univ := by
 cases nonempty_fintype ι
 let _ : DecidableEq ι := Classical.typeDecidableEq ι
 suffices h : ∀ s : Finset ι, ∃ v : V, ∀ i ∈ s, v ∉ U i from fun y =>
  let ⟨v, m⟩ := h Finset.univ
  let ⟨i, A⟩ := Set.mem_iUnion.mp (y.symm ▸ Set.mem_univ v); m i (Finset.mem_univ i) A
 intro s; induction s using Finset.induction_on with
 | empty => exact ⟨0, by simp⟩
 | @insert a t _ r =>
  obtain ⟨v, m⟩ := r
  obtain ⟨w, u⟩ : ∃ w, w ∉ U a := by
   by_contra h; exact hU a (eq_top_iff.mpr fun x _ => Classical.not_not.mp (not_exists.mp h x))
  by_contra f; push Not at f
  choose g j l using fun k : Fin ((insert a t).card + 1) => f (v + (k.1 : ℂ) • w)
  obtain ⟨b, c, n, o⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin ((insert a t).card + 1) =>
   (⟨g k, j k⟩ : (insert a t : Finset ι))) (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
  have p := l b
  have q : v + (c.1 : ℂ) • w ∈ U (g b) := by
   rw [show g b = g c from congr_arg Subtype.val o]; exact l c
  have B : (b.1 : ℂ) - c.1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne n))
  have d : w ∈ U (g b) := by
   have s := (U (g b)).smul_mem ((b.1 : ℂ) - c.1)⁻¹ ((U (g b)).sub_mem p q)
   rwa [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ B, one_smul] at s
  exact (Finset.mem_insert.mp (j b)).elim (fun e => u (e ▸ d)) fun z =>
   m _ z (by simpa using (U (g b)).sub_mem p ((U (g b)).smul_mem (b.1 : ℂ) d))
private lemma wga_i {n} (A : Finset (Submodule ℂ (Fin n → ℂ))) : ⊤ ∈ intersectionLattice A :=
 ⟨∅, Finset.empty_subset A, by simp⟩
private lemma wga_j {n} {A : Finset (Submodule ℂ (Fin n → ℂ))} {X Y} (g : X ∈ intersectionLattice A)
 (h : Y ∈ intersectionLattice A) : X ⊓ Y ∈ intersectionLattice A := by
 let _ : ∀ p : Prop, Decidable p := Classical.dec
 obtain ⟨S, b, rfl⟩ := g; obtain ⟨T, a, rfl⟩ := h
 exact ⟨S ∪ T, Finset.union_subset b a,
  by ext; simp [Submodule.mem_iInf, or_imp, forall_and]⟩
private lemma wgeo_interLat_eq_biInf {n : ℕ} {A : Finset (Submodule ℂ (Fin n → ℂ))} {X : Submodule ℂ
 (Fin n → ℂ)} (hX : X ∈ intersectionLattice A) : X = ⨅ H ∈ A, ⨅ (_ : X ≤ H), H := by
 obtain ⟨S, a, rfl⟩ := hX
 exact le_antisymm (le_iInf₂ fun _ _ => le_iInf id)
  (le_iInf₂ fun H h => iInf₂_le_of_le H (a h) (iInf_le_of_le (biInf_le _ h) le_rfl))
private lemma wgeo_interLat_finite {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
 (intersectionLattice A).Finite := by
 let _ : ∀ p : Prop, Decidable p := Classical.dec
 refine (A.powerset.finite_toSet.image fun S => ⨅ H ∈ S, H).subset ?_
 rintro _ ⟨S, a, rfl⟩; exact ⟨S, Finset.mem_powerset.mpr a, rfl⟩
private lemma wgeo_hyperplane_ne_top {n : ℕ} {A : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) {H : Submodule ℂ (Fin n → ℂ)} (hH : H ∈ A) :
 H ≠ ⊤ := fun h => by have := hA.1 H hH; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
private lemma wga_k {n} (U : Submodule ℂ (Fin n → ℂ)) : Module.finrank ℂ U ≤ n := by
 simpa using Submodule.finrank_le U
private lemma wga_l {n} {U : Submodule ℂ (Fin n → ℂ)} (h : Module.finrank ℂ U = n) : U = ⊤ :=
 Submodule.eq_top_of_finrank_eq (by simpa using h)
private lemma wga_m {α} [Preorder α] {K} {c : Fin (K + 1) → α} (h : ∀ i : Fin K, c i.succ <
 c i.castSucc) : Antitone c := Fin.antitone_iff_succ_le.mpr fun i => (h i).le
private lemma wga_n {n} {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) {X}
 (hX : X ∈ intersectionLattice A) : (∃ c : Fin (n - Module.finrank ℂ X + 1) → _, c 0 = ⊤ ∧
 c (Fin.last _) = X ∧ (∀ i, c i ∈ intersectionLattice A) ∧ ∀ i : Fin _, c i.succ < c i.castSucc) ∧
 ∀ (k) (c : Fin (k + 1) → _), (∀ i, X ≤ c i) → (∀ i : Fin k, c i.succ < c i.castSucc) →
  k ≤ n - Module.finrank ℂ X := by
 refine ⟨?_, fun k c w m => ?_⟩
 · suffices h : ∀ d, ∀ U ∈ intersectionLattice A, n - Module.finrank ℂ U = d →
    ∃ c : Fin (d + 1) → Submodule ℂ (Fin n → ℂ), c 0 = ⊤ ∧ c (Fin.last d) = U ∧
     (∀ i, c i ∈ intersectionLattice A) ∧ ∀ i : Fin d, c i.succ < c i.castSucc from h _ X hX rfl
   intro d; induction d with
   | zero =>
    intro U _ L; have := wga_k U
    exact ⟨fun _ => ⊤, rfl, (wga_l (by omega)).symm, fun _ => wga_i A, fun i => i.elim0⟩
   | succ d g =>
    intro U B L; have := wga_k U
    have E : ∀ r, ∀ Z ∈ intersectionLattice A, U ≤ Z →
      Module.finrank ℂ Z - Module.finrank ℂ U = r + 1 →
      ∃ W ∈ intersectionLattice A, U < W ∧ Module.finrank ℂ U + 1 = Module.finrank ℂ W := by
     intro r; induction r with
     | zero =>
      intro Z v a F; exact ⟨Z, v, lt_of_le_of_ne a fun e => by subst e; omega,
       by have := Submodule.finrank_mono a; omega⟩
     | succ r f =>
      intro Z v a F
      obtain ⟨H, b, y, u⟩ : ∃ H ∈ A, U ≤ H ∧ ¬ Z ≤ H := by
       by_contra z; push Not at z
       have := Submodule.finrank_mono ((wgeo_interLat_eq_biInf B).symm ▸
        le_iInf₂ fun H N => le_iInf fun D => z H N D : Z ≤ U); omega
      have l : Z ⊔ H = ⊤ := by
       have J : H < Z ⊔ H := lt_of_le_of_ne le_sup_right fun e => u (e ▸ le_sup_left)
       have := Submodule.finrank_lt_finrank_of_lt J; have := wga_k (Z ⊔ H)
       have := hA.1 H b; exact wga_l (by omega)
      have G := Submodule.finrank_sup_add_finrank_inf_eq Z H
      rw [l, finrank_top, Module.finrank_fin_fun] at G; have := hA.1 H b
      exact f (Z ⊓ H) (wga_j v ⟨{H}, Finset.singleton_subset_iff.mpr b, by simp⟩)
       (le_inf a y) (by omega)
    obtain ⟨W, M, x, K⟩ := E d ⊤ (wga_i A) le_top
     (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    obtain ⟨c, t, s, q, p⟩ := g W M (by omega)
    exact ⟨Fin.snoc c U, by simpa [Fin.snoc] using t, by simp,
     Fin.lastCases (by simpa using B) (fun j => by simpa using q j),
     Fin.lastCases (by simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, s]; exact x)
      fun j => by simp only [Fin.succ_castSucc, Fin.snoc_castSucc]; exact p j⟩
 · have l : ∀ j (o : j ≤ k), Module.finrank ℂ (c ⟨j, Nat.lt_succ_of_le o⟩) + j ≤ n := by
    intro j; induction j with
    | zero => exact fun _ => wga_k (c 0)
    | succ j g =>
     intro o; have := g (by omega)
     have D : Module.finrank ℂ (c ⟨j + 1, _⟩) < Module.finrank ℂ (c ⟨j, _⟩) :=
      Submodule.finrank_lt_finrank_of_lt (m ⟨j, o⟩); omega
   have := l k le_rfl; have := Submodule.finrank_mono (w ⟨k, Nat.lt_succ_self k⟩); omega
private lemma wgeo_building_props {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA :
 IsEssentialArrangement A) (hG : IsBuildingSet A G) {X : Submodule ℂ (Fin n → ℂ)} (hX : X ∈
 intersectionLattice A) (hXne : X ≠ ⊤) :  let M := minBuildingFactors G X
 (X = ⨅ Y : M, Y.1) ∧ (∀ Y ∈
 G, X ≤ Y → ∃! Z : M, Z.1 ≤ Y) ∧ (n - Module.finrank ℂ X = ∑ Y ∈ @Finset.filter (Submodule ℂ (Fin n
 → ℂ)) (· ∈ minBuildingFactors G X) (Classical.decPred _) G, (n - Module.finrank ℂ Y)) := by
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 let _ : ∀ a b : Submodule ℂ (Fin n → ℂ), Decidable (a ≤ b) := fun _ _ => Classical.dec _
 intro M; let _ : DecidableEq M := Classical.typeDecidableEq _
 let _ : Fintype M := (G.finite_toSet.subset fun _ h => h.1).fintype
 obtain ⟨t, o, m⟩ := hG.2 X hX hXne
 refine ⟨le_antisymm (t (·.1) fun Y => ⟨(hG.1 Y.1 Y.2.1).1, le_rfl⟩).2
  (let ⟨f, hf, he⟩ := o X hX le_rfl; he ▸ iInf_mono fun Y => (hf Y).2),
  fun Y x hXY => ?_, ?_⟩
 · obtain ⟨Z, hZS, E⟩ := (G.filter fun Z => X ≤ Z ∧ Z ≤ Y).exists_min_image
    (fun W => Module.finrank ℂ W) ⟨Y, Finset.mem_filter.mpr ⟨x, hXY, le_rfl⟩⟩
   obtain ⟨hZG, hXZ, w⟩ := Finset.mem_filter.mp hZS
   let Z0 : M := ⟨Z, hZG, hXZ, fun W hWG hXW y => (Submodule.eq_of_le_of_finrank_eq y
    (le_antisymm (Submodule.finrank_mono y)
     (E W (Finset.mem_filter.mpr ⟨hWG, hXW, y.trans w⟩)))).symm.le⟩
   refine ⟨Z0, w, fun Z1 hZ1 => ?_⟩; by_contra hne
   let B : M → M → Submodule ℂ (Fin n → ℂ) := fun U W => if W = U then Y else ⊤
   have N : ∀ U, U.1 ≤ Y → (∀ W, B U W ∈ intersectionLattice A ∧ W.1 ≤ B U W) ∧
     (⨅ W, B U W) = Y := fun U hU => ⟨fun W => by
      dsimp [B]; split_ifs with h; exacts [⟨(hG.1 Y x).1, h ▸ hU⟩, ⟨wga_i A, le_top⟩],
     le_antisymm (iInf_le_of_le U (by simp [B]))
      (le_iInf fun W => by dsimp [B]; split_ifs <;> simp)⟩
   obtain ⟨m0, e0⟩ := N Z0 w; obtain ⟨m1, e1⟩ := N Z1 hZ1
   exact (hG.1 Y x).2 (by simpa [B, hne] using (m _ _ m0 m1).mp (e0.trans e1.symm).le Z1)
 · let d : M → ℕ := fun Y => n - Module.finrank ℂ Y.1
   rw [show ∑ Y ∈ @Finset.filter _ (· ∈ M) (Classical.decPred _) G, (n - Module.finrank ℂ Y) =
    ∑ Y : M, d Y from Finset.sum_subtype _ (fun Y =>
     ⟨fun h => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
      fun h => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h.1, h⟩⟩) _]
   refine le_antisymm ?_ ?_
   · obtain ⟨c, _, s, l, O⟩ := (wga_n hA hX).1; let K := n - Module.finrank ℂ X
     choose g L H using fun i : Fin (K + 1) => o (c i) (l i) (s ▸ wga_m O i.le_last)
     have ht : ∀ j (T : j ≤ K), j + ∑ Y, Module.finrank ℂ (g ⟨j, Nat.lt_succ_of_le T⟩ Y) ≤
       ∑ Y, Module.finrank ℂ (g 0 Y) := by
      intro j; induction j with | zero => intro _; exact (zero_add _).le | succ j ih =>
      intro T; have h1 := ih (Nat.le_of_succ_le T); let i : Fin K := ⟨j, T⟩
      have p : (⨅ Y, g i.succ Y) < ⨅ Y, g i.castSucc Y := by rw [H, H]; exact O i
      have F := (m _ _ (L _) (L _)).mp p.le
      obtain ⟨Y0, h0⟩ : ∃ Y, g i.succ Y < g i.castSucc Y := wga_p fun V =>
       p.not_ge ((m _ _ (L _) (L _)).mpr fun Y => (eq_of_le_of_not_lt (F Y) (not_exists.mp V Y)).ge)
      have h2 : ∑ Y, Module.finrank ℂ (g ⟨j + 1, _⟩ Y) < ∑ Y, Module.finrank ℂ (g ⟨j, _⟩ Y) :=
       Finset.sum_lt_sum (fun Y _ => Submodule.finrank_mono (F Y))
        ⟨Y0, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt h0⟩
      omega
     have h2 : ∑ Y, Module.finrank ℂ (g 0 Y) ≤
       (∑ Y, Module.finrank ℂ (g (Fin.last K) Y)) + ∑ Y, d Y := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun Y _ => ?_
      have := wga_k (g 0 Y); have := Submodule.finrank_mono (L (Fin.last K) Y).2; dsimp [d]; omega
     have h1 : K + ∑ Y, Module.finrank ℂ (g (Fin.last K) Y) ≤ _ := ht K le_rfl; omega
   · choose Q h0 hl hm p using fun Y : M => (wga_n hA (hG.1 Y.1 Y.2.1).1).1
     suffices hc : ∀ I : Finset M, ∃ c : Fin (∑ Y ∈ I, d Y + 1) → M → Submodule ℂ (Fin n → ℂ),
       (∀ k Y, c k Y ∈ intersectionLattice A ∧ Y.1 ≤ c k Y) ∧
       (∀ k : Fin (∑ Y ∈ I, d Y), ∃ Y, c k.succ Y < c k.castSucc Y ∧
        ∀ Z ≠ Y, c k.succ Z = c k.castSucc Z) ∧
       (∀ Y, c 0 Y = ⊤) ∧ ∀ Y, c (Fin.last _) Y = if Y ∈ I then Y.1 else ⊤ by
      obtain ⟨c, l, v, _, _⟩ := hc Finset.univ
      refine (wga_n hA hX).2 _ (fun k => ⨅ Y, c k Y) (fun k => (t _ (l k)).2) fun k => ?_
      obtain ⟨Y, R, hz⟩ := v k
      exact lt_of_le_of_ne ((m _ _ (l _) (l _)).mpr fun Z =>
       if h : Z = Y then h ▸ R.le else (hz Z h).le) fun e =>
       R.not_ge ((m _ _ (l _) (l _)).mp e.ge Y)
     intro I; induction I using Finset.induction_on with
     | empty => exact ⟨fun _ _ => ⊤, fun _ _ => ⟨wga_i A, le_top⟩, fun k => k.elim0,
       fun _ => rfl, by simp⟩
     | @insert a J V ih =>
      obtain ⟨c, l, v, hc0, s⟩ := ih; rw [Finset.sum_insert V, add_comm (d a)]
      let S := ∑ Y ∈ J, d Y
      let D : Fin (S + d a + 1) → M → Submodule ℂ (Fin n → ℂ) := fun k =>
       if q : k.1 ≤ S then c ⟨k.1, Nat.lt_succ_of_le q⟩
       else Function.update (c (Fin.last S)) a (Q a ⟨k.1 - S, by dsimp only [S, d] at *; omega⟩)
      have r : ∀ k : Fin (S + d a + 1), (q : S ≤ k.1) → D k =
        Function.update (c (Fin.last S)) a (Q a ⟨k.1 - S, by dsimp only [S, d] at *; omega⟩) :=
       fun k q => by
        dsimp only [D]; split_ifs with h
        · have e := le_antisymm h q; refine funext fun Y => ?_
          rw [show c ⟨k.1, _⟩ Y = c (Fin.last S) Y from congr_arg (c · Y) (Fin.ext e)]
          by_cases u : Y = a
          · subst u; rw [Function.update_self, s, if_neg V, ← h0 Y]
            exact congr_arg (Q Y) (show (0 : Fin (d Y + 1)) = ⟨k.1 - S, _⟩ from
             Fin.ext (by change 0 = k.1 - S; omega))
          · rw [Function.update_of_ne u]
        · rfl
      refine ⟨D, fun k Y => ?_, fun k => ?_, fun Y => by simp [D, hc0], fun Y => ?_⟩
      · dsimp only [D]; split_ifs with q; · exact l _ Y
        by_cases u : Y = a
        · subst u; rw [Function.update_self]
          exact ⟨hm Y _, (hl Y).symm.le.trans (wga_m (p Y) (Fin.le_last _))⟩
        · rw [Function.update_of_ne u]; exact l _ Y
      · by_cases q : k.1 < S
        · obtain ⟨Y, R, hz⟩ := v ⟨k.1, q⟩; have h1 : k.1 + 1 ≤ S := q
          exact ⟨Y, by simpa [D, h1, q.le] using R,
           fun Z hZ => by simpa [D, h1, q.le] using hz Z hZ⟩
        · have z := le_of_not_gt q; have P : S ≤ k.succ.1 := Nat.le_succ_of_le z
          refine ⟨a, ?_, fun Z hZ => by simp [r k.succ P, r k.castSucc z, hZ]⟩
          rw [r k.succ P, r k.castSucc z, Function.update_self, Function.update_self]
          have kl : k.1 - S < d a := by have : k.1 < S + d a := k.2; omega
          exact (congr_arg (Q a) (Fin.ext (by change k.1 + 1 - S = k.1 - S + 1; omega))).trans_lt
           (p a ⟨k.1 - S, kl⟩)
      · rw [r _ (Nat.le_add_right S _)]; by_cases u : Y = a
        · subst u; rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
          exact (congr_arg (Q Y) (Fin.ext (Nat.add_sub_cancel_left S (d Y)))).trans (hl Y)
        · simpa [u] using s Y
private noncomputable def wgeo_locMap {n d : ℕ} (Z : Submodule ℂ (Fin n → ℂ))
 (e : ((Fin n → ℂ) ⧸ Z) ≃ₗ[ℂ] (Fin d → ℂ)) (U : Submodule ℂ (Fin n → ℂ)) :
 Submodule ℂ (Fin d → ℂ) :=
 Submodule.map (e.toLinearMap.comp Z.mkQ) U
private noncomputable def wgeo_locArr {n d : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ)))
 (Z : Submodule ℂ (Fin n → ℂ)) (e : ((Fin n → ℂ) ⧸ Z) ≃ₗ[ℂ] (Fin d → ℂ)) :
 Finset (Submodule ℂ (Fin d → ℂ)) :=
 @Finset.image _ _ (fun _ _ => Classical.dec _) (wgeo_locMap Z e)
  (@Finset.filter _ (fun H => Z ≤ H) (Classical.decPred _) A)
private noncomputable def wgeo_locBuild {n d : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ)))
 (Z : Submodule ℂ (Fin n → ℂ)) (e : ((Fin n → ℂ) ⧸ Z) ≃ₗ[ℂ] (Fin d → ℂ)) :
 Finset (Submodule ℂ (Fin d → ℂ)) :=
 @Finset.image _ _ (fun _ _ => Classical.dec _) (wgeo_locMap Z e)
  (@Finset.filter _ (fun Y => Z ≤ Y) (Classical.decPred _) G)
private lemma wgeo_locMap_orderIso {n d : ℕ} (Z : Submodule ℂ (Fin n → ℂ)) (e : ((Fin n → ℂ) ⧸ Z)
 ≃ₗ[ℂ] (Fin d → ℂ)) :
 let q : (Fin n → ℂ) →ₗ[ℂ] (Fin d → ℂ) := e.toLinearMap.comp Z.mkQ
 Function.Surjective q ∧ LinearMap.ker q = Z ∧ (∀ U, Z ≤ U → Submodule.comap q (wgeo_locMap Z e U) =
 U) ∧ (∀ V, wgeo_locMap Z e (Submodule.comap q V) = V) ∧ (∀ U1 U2, Z ≤ U1 → Z ≤ U2 → (wgeo_locMap Z
 e U1 ≤ wgeo_locMap Z e U2 ↔ U1 ≤ U2)) := by
 intro q; have b : Function.Surjective q := e.surjective.comp (Submodule.Quotient.mk_surjective Z)
 have c : LinearMap.ker q = Z := by ext; simp [q]
 have a : ∀ U, Z ≤ U → Submodule.comap q (wgeo_locMap Z e U) = U := fun U h => by
  rw [wgeo_locMap, Submodule.comap_map_eq, c, sup_eq_left.mpr h]
 exact ⟨b, c, a, Submodule.map_comap_eq_of_surjective b, fun U1 U2 g f =>
  ⟨fun h => a U1 g ▸ a U2 f ▸ Submodule.comap_mono h, Submodule.map_mono⟩⟩
private lemma wgeo_loc_isBuildingSet {n d : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA :
 IsEssentialArrangement A) (hG : IsBuildingSet A G) {Z : Submodule ℂ (Fin n → ℂ)} (hZG : Z ∈ G) (e :
 ((Fin n → ℂ) ⧸ Z) ≃ₗ[ℂ] (Fin d → ℂ)) : IsEssentialArrangement (wgeo_locArr A Z e) ∧ IsBuildingSet
 (wgeo_locArr A Z e) (wgeo_locBuild G Z e) := by
 obtain ⟨hs, R, j, r, hoq⟩ := wgeo_locMap_orderIso Z e
 set q : (Fin n → ℂ) →ₗ[ℂ] (Fin d → ℂ) := e.toLinearMap.comp Z.mkQ
 set o := wgeo_locMap Z e
 have hd : Module.finrank ℂ Z + d = n := by
  have h := Submodule.finrank_quotient_add_finrank Z; simp [e.finrank_eq] at h; omega
 let _ : ∀ p : Prop, Decidable p := Classical.dec
 have c : ∀ (F : Finset _) {K}, K ∈ @Finset.image _ _ (fun _ _ => Classical.dec _) o
   (@Finset.filter _ (Z ≤ ·) (Classical.decPred _) F) ↔ ∃ H ∈ F, Z ≤ H ∧ o H = K := by
  simp [and_assoc]
 have l : ∀ V : Submodule ℂ _, Z ≤ V.comap q :=
  fun V => R ▸ fun _ h => by simp [LinearMap.mem_ker.mp h]
 have a : ∀ {V W : Submodule ℂ _}, V.comap q ≤ W.comap q ↔ V ≤ W := fun {V W} =>
  ⟨fun h => r V ▸ r W ▸ (Submodule.map_mono h : o _ ≤ o _), Submodule.comap_mono⟩
 have k : ∀ V : Submodule ℂ _, V ∈ intersectionLattice (wgeo_locArr A Z e) ↔
   V.comap q ∈ intersectionLattice A :=
  fun V => ⟨fun ⟨S, hS, hV⟩ => ⟨A.filter fun H => Z ≤ H ∧ o H ∈ S, Finset.filter_subset _ _, by
    subst hV; ext v; simp only [Submodule.mem_comap, Submodule.mem_iInf, Finset.mem_filter]
    exact ⟨fun L H ⟨_, m, b⟩ => j H m ▸ L _ b, fun L K t =>
     let ⟨H, m, b, eH⟩ := (c A).mp (hS t); eH ▸ ⟨v, L H ⟨m, b, eH.symm ▸ t⟩, rfl⟩⟩⟩,
   fun hU => ⟨(A.filter (V.comap q ≤ ·)).image o, fun K t => by
     rcases Finset.mem_image.mp t with ⟨H, hH, rfl⟩
     exact (c A).mpr ⟨H, (Finset.mem_filter.mp hH).1, (l V).trans (Finset.mem_filter.mp hH).2, rfl⟩,
    by ext w; obtain ⟨v, rfl⟩ := hs w
       simp only [Submodule.mem_iInf, Finset.mem_image, Finset.mem_filter]
       refine ⟨fun u _ h => by rcases h with ⟨H, ⟨_, b⟩, rfl⟩; exact ⟨v, b u, rfl⟩, fun L => ?_⟩
       change v ∈ V.comap q; rw [wgeo_interLat_eq_biInf hU]; simp_rw [Submodule.mem_iInf]
       exact fun H m b => j H ((l V).trans b) ▸ L _ ⟨H, ⟨m, b⟩, rfl⟩⟩⟩
 refine ⟨⟨fun K t => ?_, eq_bot_iff.mpr fun w hw => ?_⟩, ⟨fun K t => ?_, fun V hV Q => ?_⟩⟩
 · obtain ⟨H, hHA, hZH, rfl⟩ := (c A).mp t
   have he : LinearMap.ker (q.domRestrict H) ≃ₗ[ℂ] Z :=
    ⟨⟨⟨fun x => ⟨x.1.1, R ▸ LinearMap.mem_ker.mp x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
     fun z => ⟨⟨z.1, hZH z.2⟩, by change q z.1 = 0; rw [← LinearMap.mem_ker, R]; exact z.2⟩,
     fun _ => rfl, fun _ => rfl⟩
   have hrg : LinearMap.range (q.domRestrict H) = o H := by ext; simp [o, wgeo_locMap, q]
   linarith [LinearMap.finrank_range_add_finrank_ker (q.domRestrict H), he.finrank_eq,
    congr_arg (fun S : Submodule ℂ _ => Module.finrank ℂ S) hrg, hA.1 H hHA]
 · obtain ⟨v, rfl⟩ := hs w; refine LinearMap.mem_ker.mp (R.symm ▸ ?_)
   rw [wgeo_interLat_eq_biInf (hG.1 Z hZG).1]; simp_rw [Submodule.mem_iInf] at hw ⊢
   exact fun H m b => j H b ▸ hw _ ((c A).mpr ⟨H, m, b, rfl⟩)
 · obtain ⟨Y, P, O, rfl⟩ := (c G).mp t
   exact ⟨(k _).mpr (by rw [j Y O]; exact (hG.1 Y P).1),
    fun T => (hG.1 Y P).2 (by rw [← j Y O, T]; rfl)⟩
 · set U := V.comap q
   have i : ∀ {W}, U ≤ W → (o W).comap q = W := fun h => j _ ((l V).trans h)
   obtain ⟨N, hsU, hoU⟩ := hG.2 U ((k V).mp hV) fun T =>
    Q (eq_top_iff.mpr (a.mp (show Submodule.comap q ⊤ ≤ U by rw [T]; exact le_top)))
   let D : minBuildingFactors (wgeo_locBuild G Z e) V → minBuildingFactors G U := fun K =>
    ⟨K.1.comap q, by obtain ⟨Y, m, b, eY⟩ := (c G).mp K.2.1; rwa [← eY, j Y b],
     a.mpr K.2.2.1, fun W m b h3 => i b ▸ a.mpr (K.2.2.2 _ ((c G).mpr ⟨W, m, (l V).trans b, rfl⟩)
      (a.mp (by rwa [i b])) (a.mp (by rwa [i b])))⟩
   let E : minBuildingFactors G U → minBuildingFactors (wgeo_locBuild G Z e) V := fun Y =>
    ⟨o Y.1, (c G).mpr ⟨Y.1, Y.2.1, (l V).trans Y.2.2.1, rfl⟩,
     a.mp (by rw [i Y.2.2.1]; exact Y.2.2.1), fun K t m b => by
      obtain ⟨W, g1, g2, rfl⟩ := (c G).mp t
      exact Submodule.map_mono (Y.2.2.2 W g1 (j W g2 ▸ a.mpr m)
       ((hoq W Y.1 g2 ((l V).trans Y.2.2.1)).mp b))⟩
   have M : ∀ K, E (D K) = K := fun K => Subtype.ext (r K.1)
   have B : ∀ f : minBuildingFactors (wgeo_locBuild G Z e) V → Submodule ℂ (Fin d → ℂ),
     (⨅ K, f K).comap q = ⨅ Y, (f (E Y)).comap q := fun f => by
    ext; simp only [Submodule.mem_comap, Submodule.mem_iInf]
    exact ⟨fun h Y => h (E Y), fun h K => M K ▸ h (D K)⟩
   have y : ∀ {f : minBuildingFactors (wgeo_locBuild G Z e) V → Submodule ℂ (Fin d → ℂ)},
     (∀ K, f K ∈ intersectionLattice (wgeo_locArr A Z e) ∧ K.1 ≤ f K) →
     ∀ Y, (f (E Y)).comap q ∈ intersectionLattice A ∧ Y.1 ≤ (f (E Y)).comap q :=
    fun J Y => ⟨(k _).mp (J _).1, i Y.2.2.1 ▸ a.mpr (J (E Y)).2⟩
   refine ⟨fun f J => ⟨(k _).mpr (by rw [B]; exact (N _ (y J)).1),
     a.mp (by rw [B]; exact (N _ (y J)).2)⟩, fun W hW hVW => ?_,
    fun f g J hg => ⟨fun h K => a.mp (by
     simpa [M K] using (hoU _ _ (y J) (y hg)).mp (by simpa [B] using a.mpr h) (D K)),
     iInf_mono⟩⟩
   obtain ⟨f0, s, he0⟩ := hsU _ ((k W).mp hW) (a.mpr hVW)
   exact ⟨fun K => o (f0 (D K)), fun K => ⟨(k _).mpr (by
     rw [i ((D K).2.2.1.trans (s _).2)]; exact (s _).1),
    a.mp (by rw [i ((D K).2.2.1.trans (s _).2)]; exact (s (D K)).2)⟩,
    by rw [← r (⨅ K, _), B, show (⨅ Y, _) = W.comap q from (iInf_congr fun Y => by
        rw [show D (E Y) = Y from Subtype.ext (i Y.2.2.1),
         i (Y.2.2.1.trans (s Y).2)]).trans he0, r W]⟩
private lemma wgeo_fiber_localization {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hG :
 IsBuildingSet A G) (coords : QuotientCoords G) {y : AmbientProduct G} (hy : y ∈
 wonderfulCompactification A G) {v0 : Fin n → ℂ} (hv0 : v0 ≠ 0) (hy1 : y.1 = Projectivization.mk ℂ
 v0 hv0) : (∀ X : G, v0 ∉ X.1 → ∃ hq : Submodule.Quotient.mk v0 ≠ (0 : (Fin n → ℂ) ⧸ X.1), y.2 X =
 Projectivization.mk ℂ (Submodule.Quotient.mk v0) hq) ∧ True ∧ (∀ (Z : G), v0 ∈ Z.1 →
  let GZ := wgeo_locBuild G Z.1 (coords Z)
  ∃ z ∈ wonderfulCompactification (wgeo_locArr A Z.1 (coords Z)) GZ, ∀
 (Y : G) (_ : Z.1 ≤ Y.1), ∃ (hYm : wgeo_locMap Z.1 (coords Z) Y.1 ∈ GZ) (eY : ((Fin n → ℂ) ⧸ Y.1)
 ≃ₗ[ℂ] ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) ⧸ wgeo_locMap Z.1 (coords Z) Y.1)), (∀ x :
 Fin n → ℂ, eY (Submodule.Quotient.mk x) = Submodule.Quotient.mk (coords Z (Submodule.Quotient.mk
 x))) ∧ z.2 ⟨wgeo_locMap Z.1 (coords Z) Y.1, hYm⟩ = Projectivization.map eY.toLinearMap eY.injective
 (y.2 Y)) := by
 let _ := hG; let _ : ∀ p : Prop, Decidable p := Classical.dec
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ : ∀ X : G, TopologicalSpace _ := fun X => (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 refine ⟨fun X P => ?_, trivial, fun Z _ => ?_⟩
 · have hq : (Submodule.Quotient.mk v0 : _ ⧸ X.1) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero _).mp P
   refine ⟨hq, wga_p fun T => ?_⟩
   have := wgeo_proj_t2 (coords X) (wga_b X.1 (coords X).toLinearMap)
   obtain ⟨U2, V2, hU2, hV2, O, R, hdj⟩ := t2_separation T
   let W : Set (Fin n → ℂ) := {v | (Submodule.Quotient.mk v : _ ⧸ X.1) ≠ 0}
   have hW : IsOpen W := by
    convert (isOpen_compl_singleton (x := (0 : Fin _ → ℂ))).preimage
     (LinearMap.continuous_of_finiteDimensional ((coords X).toLinearMap.comp X.1.mkQ)) using 1
    ext; simp [W]
   let B : W → Projectivization ℂ (_ ⧸ X.1) := fun v => Projectivization.mk ℂ _ v.2
   have D : ∀ {v} (c : ℂˣ) (h : v ∈ W), B ⟨v, h⟩ ∈ V2 → ∃ h', B ⟨(c : ℂ) • v, h'⟩ ∈ V2 :=
    fun {v} c h hm => ⟨by dsimp [W]; exact smul_ne_zero c.ne_zero h,
     by rwa [show B ⟨(c : ℂ) • v, _⟩ = B ⟨v, h⟩ from
      (Projectivization.mk_eq_mk_iff ℂ _ _ _ h).mpr ⟨c, Submodule.Quotient.mk_smul ..⟩]⟩
   let M := {p | ∀ v (r : v ≠ 0), p = Projectivization.mk ℂ v r → ∃ h, B ⟨v, h⟩ ∈ V2}
   have hUo : IsOpen M := by
    change IsOpen (Projectivization.mk' ℂ ⁻¹' M)
    convert (hW.isOpenMap_subtype_val _ (hV2.preimage (show Continuous B from
     continuous_quot_mk.comp ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk
      _)))).preimage continuous_subtype_val using 1
    ext ⟨v, r⟩; simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_image, Subtype.exists,
     exists_and_right, exists_eq_right, Projectivization.mk'_eq_mk, M]
    exact ⟨fun h => h v r rfl, fun ⟨h, hm⟩ u Q F =>
     let ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ u v Q r).mp F.symm; hc ▸ D c h hm⟩
   let Ω : Set (AmbientProduct G) := M ×ˢ {f | f X ∈ U2}
   obtain ⟨_, ⟨h1, h2⟩, v, r, _, _, rfl⟩ := mem_closure_iff.mp hy Ω
    (hUo.prod (hU2.preimage (continuous_apply X)))
    ⟨hy1 ▸ fun u Q F =>
     let ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ u v0 Q hv0).mp F.symm; hc ▸ D c hq R, O⟩
   exact Set.disjoint_left.mp hdj h2 (h1 v r rfl).2
 · set g := coords Z; set GZ := wgeo_locBuild G Z.1 g; set o := wgeo_locMap Z.1 g
   obtain ⟨hs, _, j, _⟩ := wgeo_locMap_orderIso Z.1 g
   have d : ∀ Y : G, Z.1 ≤ Y.1 → {e : ((Fin n → ℂ) ⧸ Y.1) ≃ₗ[ℂ] (_ ⧸ o Y.1) //
     ∀ x, e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g (Submodule.Quotient.mk x))} :=
    fun Y b => ⟨LinearEquiv.ofBijective (Y.1.liftQ ((o Y.1).mkQ.comp (g.toLinearMap.comp Z.1.mkQ))
     fun x hx => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, rfl⟩))
      ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq => by
       obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
       exact (Submodule.Quotient.mk_eq_zero _).mpr (j Y.1 b ▸
        (Submodule.Quotient.mk_eq_zero (o Y.1)).mp (LinearMap.mem_ker.mp hq))), fun u => by
       obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
       obtain ⟨x, rfl⟩ := hs w; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩, fun _ => rfl⟩
   choose s i l using fun K : GZ =>
    let ⟨Y, h, e⟩ := Finset.mem_image.mp K.2
    (⟨⟨Y, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2, e.symm⟩ :
     ∃ (Y : G) (_ : Z.1 ≤ Y.1), K.1 = o Y.1)
   let k : ∀ K : GZ, (_ ⧸ (s K).1) ≃ₗ[ℂ] (_ ⧸ K.1) :=
    fun K => (d (s K) (i K)).1.trans (Submodule.quotEquivOfEq _ _ (l K).symm)
   let N : AmbientProduct G → AmbientProduct GZ := fun a =>
    (Projectivization.map g.toLinearMap g.injective (a.2 Z),
     fun K => Projectivization.map (k K).toLinearMap (k K).injective (a.2 (s K)))
   have E : ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [AddCommGroup W]
     [Module ℂ W] [TopologicalSpace W] (e : V ≃ₗ[ℂ] W), Continuous e →
     @Continuous _ _ (wgeo_projBox V).t (wgeo_projBox W).t
      (Projectivization.map e.toLinearMap e.injective) := fun {V W} _ _ _ _ _ _ e F => by
    let _ := (wgeo_projBox V).t; let _ := (wgeo_projBox W).t
    exact continuous_coinduced_dom.mpr
     (continuous_quot_mk.comp ((F.comp continuous_subtype_val).subtype_mk _))
   let _ := (wgeo_projBox (Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ)).t
   let _ : ∀ K : GZ, TopologicalSpace _ := fun K => (wgeo_projBox (_ ⧸ K.1)).t
   let _ := (wgeo_ambBox GZ).t
   have S : Continuous N := ((E g (wga_b Z.1 g.toLinearMap)).comp
    ((continuous_apply Z).comp continuous_snd)).prodMk (continuous_pi fun K =>
     (E (k K) (wga_b _ (k K).toLinearMap)).comp ((continuous_apply _).comp continuous_snd))
   refine ⟨N y, closure_mono (by
    rintro _ ⟨_, ⟨v, _, hAv, J, rfl⟩, rfl⟩
    refine ⟨g (Submodule.Quotient.mk v), g.map_ne_zero_iff.mpr (J Z), fun _ hH m => by
      rcases Finset.mem_image.mp hH with ⟨H, h, rfl⟩
      exact hAv H (Finset.mem_filter.mp h).1 (j H (Finset.mem_filter.mp h).2 ▸ m),
     fun K h0 => J (s K) ((Submodule.Quotient.mk_eq_zero _).mpr (j _ (i K) ▸
      show _ ∈ o _ from l K ▸ (Submodule.Quotient.mk_eq_zero K.1).mp h0)),
     Prod.ext rfl (funext fun K => by
      dsimp [N, k]; rw [Projectivization.map_mk]; congr 1; simp [(d _ (i K)).2])⟩)
    (image_closure_subset_closure_image S ⟨y, hy, rfl⟩), fun Y b => ?_⟩
   have hYm : o Y.1 ∈ GZ := Finset.mem_image.mpr ⟨Y.1, Finset.mem_filter.mpr ⟨Y.2, b⟩, rfl⟩
   refine ⟨hYm, (d Y b).1, (d Y b).2, ?_⟩; set K : GZ := ⟨_, hYm⟩
   change Projectivization.map (k K).toLinearMap (k K).injective (y.2 (s K)) = _
   have : ∀ (U : G) (L : ((Fin n → ℂ) ⧸ U.1) ≃ₗ[ℂ] (_ ⧸ K.1)),
     (∀ x, L (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g (Submodule.Quotient.mk x))) →
     U = Y → Projectivization.map L.toLinearMap L.injective (y.2 U) =
      Projectivization.map (d Y b).1.toLinearMap (d Y b).1.injective (y.2 Y) := by
    rintro U L h1 rfl; induction y.2 U using Projectivization.ind with | h q _ =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Projectivization.map_mk, LinearEquiv.coe_toLinearMap, h1, (d U b).2]
   exact this (s K) (k K) (fun x => by simp [k, (d _ (i K)).2])
    (Subtype.ext (by rw [← j _ (i K), ← j Y.1 b]; exact congr_arg _ (l K).symm))
private lemma wgeo_exists_coords {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) :
 Nonempty (QuotientCoords G) :=
 ⟨fun X => (Module.finBasis ℂ ((Fin n → ℂ) ⧸ X.1)).equivFun⟩
private lemma wgeo_ftCV (d n : ℕ) (G : Finset (Submodule ℂ (Fin n → ℂ))) : Nonempty (Fintype
 (ChartVar d n G)) := by
 let _ : Fintype G := G.fintypeCoeSort
 exact ⟨@instFintypeSum (Fin d) _ _ (@instFintypeSum (Fin n) _ _ Sigma.instFintype)⟩
private lemma wgeo_contEval {σ : Type} (P : MvPolynomial σ ℂ) : Continuous (fun x : σ → ℂ =>
 MvPolynomial.eval x P) := by
 induction P using MvPolynomial.induction_on with
 | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
 | add p q a b => simp only [map_add]; exact a.add b
 | mul_X p i a => simp only [map_mul, MvPolynomial.eval_X]; exact a.mul (continuous_apply i)
private lemma wgeo_supC {σ : Type} {c : ℂ} {m : σ →₀ ℕ} (hm : m ∈ (MvPolynomial.C c : MvPolynomial σ
 ℂ).support) : m = 0 := by
 let _ : DecidableEq σ := Classical.typeDecidableEq σ
 exact wga_p fun h =>
  MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm h)])
private lemma wgeo_sup1 {σ : Type} {m : σ →₀ ℕ}
 (hm : m ∈ (1 : MvPolynomial σ ℂ).support) : m = 0 :=
 wgeo_supC (c := 1) (by simpa using hm)
private lemma wgeo_supX {σ : Type} {u : σ} {m : σ →₀ ℕ} (hm : m ∈ (MvPolynomial.X u : MvPolynomial σ
 ℂ).support) : m = Finsupp.single u 1 := by
 let _ : DecidableEq σ := Classical.typeDecidableEq σ
 exact wga_p fun h =>
  MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_X, if_neg (Ne.symm h)])
private lemma wgeo_proj_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
 [FiniteDimensional ℂ V] (h1 : Module.finrank ℂ V = 1) :
 Subsingleton (Projectivization ℂ V) := ⟨fun p q => by
 induction p using Projectivization.ind with | h u hu =>
 induction q using Projectivization.ind with | h v hv =>
 let e := (Module.finBasisOfFinrankEq ℂ V h1).equivFun
 have nz : ∀ {w}, w ≠ 0 → e w 0 ≠ 0 := fun hw h0 =>
  hw (e.map_eq_zero_iff.mp (funext fun i => Fin.eq_zero i ▸ h0))
 exact (Projectivization.mk_eq_mk_iff ℂ u v hu hv).mpr
  ⟨Units.mk0 _ (div_ne_zero (nz hu) (nz hv)), e.injective (funext fun i => by
   simp [Units.smul_def, Fin.eq_zero i, div_mul_cancel₀ _ (nz hv)])⟩⟩
private lemma wgeo_codim_pos {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hG : IsBuildingSet A
 G) (X : G) : 1 ≤ n - Module.finrank ℂ X.1 ∧ Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1) = n -
 Module.finrank ℂ X.1 := by
 have b : Module.finrank ℂ X.1 < n := lt_of_le_of_ne (wga_k X.1) fun e => (hG.1 X.1 X.2).2 (wga_l e)
 have a := Submodule.finrank_quotient_add_finrank X.1; rw [Module.finrank_fin_fun] at a; omega
private def wgeo_inUbl {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) (v : Fin n → ℂ) : Prop :=
 v ≠ 0 ∧ ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X → v ∉ X
private noncomputable def wgeo_sectionVec {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hG : IsBuildingSet A G) (v : Fin n → ℂ) (hv : wgeo_inUbl G v) : AmbientProduct G :=
 (Projectivization.mk ℂ v hv.1, fun X =>
  if h2 : 2 ≤ n - Module.finrank ℂ X.1 then
   Projectivization.mk ℂ (Submodule.Quotient.mk v)
    (fun h0 => hv.2 X.1 X.2 h2 ((Submodule.Quotient.mk_eq_zero _).mp h0))
  else
   let h1 : 1 ≤ Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1) := by
    have := wgeo_codim_pos hG X; omega
   let b := Module.finBasis ℂ ((Fin n → ℂ) ⧸ X.1)
   Projectivization.mk ℂ (b ⟨0, h1⟩) (b.ne_zero ⟨0, h1⟩))
private lemma wgeo_sectionVec_mem {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA :
 IsEssentialArrangement A) (hG : IsBuildingSet A G) {v : Fin n → ℂ} (hv : wgeo_inUbl G v) :
 wgeo_sectionVec hG v hv ∈ wonderfulCompactification A G := by
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ : ∀ X : G, TopologicalSpace _ := fun X => (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 obtain ⟨u, D⟩ := Set.nonempty_compl.mpr (wgeo_not_union_subspaces (fun H : A => H.1)
  fun H => wgeo_hyperplane_ne_top hA H.2)
 have h : ∀ H ∈ A, u ∉ H := fun H f m => D (Set.mem_iUnion.mpr ⟨⟨H, f⟩, m⟩)
 let s : ℕ → Fin n → ℂ := fun k => v + (1 / ((k : ℂ) + 1)) • u
 have r : Filter.Tendsto s Filter.atTop (nhds v) := by
  simpa [s] using tendsto_const_nhds.add
   ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const u)
 have o : ∀ H : A, ∀ᶠ k in Filter.atTop, s k ∉ H.1 := fun ⟨H, f⟩ =>
  Nat.cofinite_eq_atTop ▸ (Set.Subsingleton.finite fun q B p z =>
   wga_p fun i => by
    set c : ℂ := ((q : ℂ) + 1)⁻¹ - ((p : ℂ) + 1)⁻¹
    have E : c ≠ 0 := sub_ne_zero.mpr (mt inv_inj.mp fun e =>
     i (by exact_mod_cast add_right_cancel e))
    have w := H.sub_mem B z
    rw [show s q - s p = c • u by simp only [s, c, one_div, sub_smul]; abel] at w
    exact h H f (by
     simpa [smul_smul, inv_mul_cancel₀ E] using H.smul_mem c⁻¹ w)).compl_mem_cofinite
 let _ : Fintype A := A.fintypeCoeSort
 obtain ⟨K, x⟩ := Filter.eventually_atTop.mp ((r.eventually
  (isOpen_compl_singleton.mem_nhds hv.1)).and (Filter.eventually_all.mpr o))
 have g : ∀ k, ∀ H ∈ A, s (k + K) ∉ H := fun k H f => (x _ (Nat.le_add_left K k)).2 ⟨H, f⟩
 have l : ∀ k (X : G), (Submodule.Quotient.mk (s (k + K)) : (Fin n → ℂ) ⧸ X.1) ≠ 0 :=
  fun k X F => by
   obtain ⟨S, j, b⟩ := (hG.1 X.1 X.2).1
   obtain ⟨H, d⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
    (hG.1 X.1 X.2).2 (by simp [b, e])
   exact g k H (j d) ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
    (b ▸ (Submodule.Quotient.mk_eq_zero _).mp F) H) d)
 have a := r.comp (Filter.tendsto_add_atTop_nat K)
 let y : ℕ → AmbientProduct G := fun k =>
  (Projectivization.mk ℂ (s (k + K)) (x _ (Nat.le_add_left K k)).1,
   fun X => Projectivization.mk ℂ (Submodule.Quotient.mk (s (k + K))) (l k X))
 refine mem_closure_of_tendsto (?_ : Filter.Tendsto y Filter.atTop (nhds _))
  (Filter.Eventually.of_forall fun k => ⟨s (k + K), _, g k, _, rfl⟩)
 refine (continuous_quot_mk.continuousAt.tendsto.comp
  (tendsto_subtype_rng.mpr a)).prodMk_nhds (tendsto_pi_nhds.mpr fun X => ?_)
 dsimp only [wgeo_sectionVec]; split_ifs
 · exact continuous_quot_mk.continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr (continuous_quot_mk.continuousAt.tendsto.comp a))
 · exact (@tendsto_const_nhds _ (wgeo_projBox _).t ℕ _ Filter.atTop).congr fun _ =>
    (wgeo_proj_subsingleton (by have := wgeo_codim_pos hG X; omega)).elim _ _
private lemma wgeo_sectionVec_unique {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hG :
 IsBuildingSet A G) {y : AmbientProduct G} (hy : y ∈ wonderfulCompactification A G) {v : Fin n → ℂ}
 (hv : wgeo_inUbl G v) (hy1 : y.1 = Projectivization.mk ℂ v hv.1) : y = wgeo_sectionVec hG v hv
 := by
 obtain ⟨c⟩ := wgeo_exists_coords G; obtain ⟨a, _, _⟩ := wgeo_fiber_localization hG c hy hv.1 hy1
 refine Prod.ext hy1 (funext fun X => ?_)
 dsimp only [wgeo_sectionVec]; split_ifs with b
 · exact (a X (hv.2 X.1 X.2 b)).2
 · exact (wgeo_proj_subsingleton (by have := wgeo_codim_pos hG X; omega)).elim _ _
private def wgeo_isZHomog {r n : ℕ} (P : MvPolynomial (Fin r ⊕ Fin n) ℂ) (D : ℕ) : Prop :=
 ∀ m ∈ P.support, ∑ i : Fin n, m (Sum.inr i) = D
private lemma wgeo_zHomog_of_dvd {r n : ℕ} {P Q : MvPolynomial (Fin r ⊕ Fin n) ℂ} {D : ℕ} (hP : P ≠
 0) (hPh : wgeo_isZHomog P D) (hdvd : Q ∣ P) : ∃ E ≤ D, wgeo_isZHomog Q E := by
 let _ : DecidableEq ((Fin r ⊕ Fin n) →₀ ℕ) := Classical.typeDecidableEq _
 obtain ⟨R, rfl⟩ := hdvd; let c : ((Fin r ⊕ Fin n) →₀ ℕ) → ℕ := fun m => ∑ a, m (Sum.inr a)
 let t : MvPolynomial (Fin r ⊕ Fin n) ℂ → ℕ → MvPolynomial (Fin r ⊕ Fin n) ℂ := fun A k =>
  ∑ m ∈ A.support.filter (c · = k), MvPolynomial.monomial m (A.coeff m)
 have w : ∀ A k m, (t A k).coeff m =
   if c m = k then A.coeff m else 0 := fun A k m => by
  simp only [t, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]; split_ifs <;> simp_all
 have o := MvPolynomial.support_nonempty.mpr (left_ne_zero_of_mul hP)
 have l := MvPolynomial.support_nonempty.mpr (right_ne_zero_of_mul hP)
 have J : ∀ {a b}, a ∈ Q.support → b ∈ R.support →
   (∀ u ∈ Q.support, ∀ v ∈ R.support, c u + c v = c a + c b → c u = c a ∧ c v = c b) →
   c a + c b = D := fun {a b} S O g => wga_p fun T =>
  mul_ne_zero (a := t Q (c a)) (b := t R (c b)) (fun e => MvPolynomial.mem_support_iff.mp S
    (by simpa [w] using congr_arg (·.coeff a) e))
   (fun e => MvPolynomial.mem_support_iff.mp O
    (by simpa [w] using congr_arg (·.coeff b) e)) <|
   MvPolynomial.ext _ _ fun m => by
    rw [MvPolynomial.coeff_mul, (MvPolynomial.notMem_support_iff (p := 0)).mp (by simp)]
    by_cases f : c m = c a + c b
    · rw [← MvPolynomial.notMem_support_iff.mp fun s => T (f.symm.trans (hPh m s)),
       MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun q d => ?_; simp only [w]
      by_cases h : q.1 ∈ Q.support ∧ q.2 ∈ R.support
      · obtain ⟨p, F⟩ := g _ h.1 _ h.2 (by
         simp only [c, ← Finset.sum_add_distrib, ← Finsupp.add_apply,
          Finset.mem_antidiagonal.mp d, f])
        rw [if_pos p, if_pos F]
      · simp only [MvPolynomial.mem_support_iff, not_and_or, not_not] at h; rcases h with h | h <;>
         simp [h]
    · refine Finset.sum_eq_zero fun q d => ?_; simp only [w]; by_cases p : c q.1 = c a
      · rw [if_pos p, if_neg fun F => f (by simp only [← Finset.mem_antidiagonal.mp d, ← p,
         ← F, c, Finsupp.add_apply, Finset.sum_add_distrib]), mul_zero]
      · simp [p]
 obtain ⟨N, B, x⟩ := Q.support.exists_min_image c o
 obtain ⟨U, z, G⟩ := R.support.exists_min_image c l
 obtain ⟨M, j, H⟩ := Q.support.exists_max_image c o
 obtain ⟨L, i, K⟩ := R.support.exists_max_image c l
 have := J B z fun u g v y _ => by have := x u g; have := G v y; omega
 have := J j i fun u g v y _ => by have := H u g; have := K v y; omega
 have := x M j; have := G L i
 exact ⟨c N, by omega, fun m f => show c m = _ by have := x m f; have := H m f; omega⟩
private lemma wga_ev_opt {τ : Type*} [DecidableEq τ] (a : τ)
 (y : {i : τ // i ≠ a} → ℂ) (x : ℂ) (Q : MvPolynomial τ ℂ) :
 ((((MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe a).symm).trans
   (MvPolynomial.optionEquivLeft ℂ _)) Q).map (MvPolynomial.eval y)).eval x =
  MvPolynomial.eval (fun i => if h : i = a then x else y ⟨i, h⟩) Q := by
 induction Q using MvPolynomial.induction_on with
 | C c =>
  rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
  simp
 | add p q hp hq =>
  rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
 | mul_X p i hp =>
  rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]; apply congr_arg
  rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
   MvPolynomial.eval_X]
  by_cases h : i = a
  · subst h
    have ho : (Equiv.optionSubtypeNe i).symm i = none :=
     (Equiv.optionSubtypeNe i).injective (by rw [Equiv.apply_symm_apply]; rfl)
    rw [ho, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.eval_X, dif_pos rfl]
  · have ho : (Equiv.optionSubtypeNe a).symm i = some ⟨i, h⟩ :=
     (Equiv.optionSubtypeNe a).injective (by rw [Equiv.apply_symm_apply]; rfl)
    rw [ho, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.eval_C,
     MvPolynomial.eval_X, dif_neg h]
private lemma wgeo_mvpoly_eq_zero_of_open {σ : Type} [Finite σ] {P : MvPolynomial σ ℂ} {U : Set (σ →
 ℂ)} (hU : IsOpen U) (hne : U.Nonempty) (hvan : ∀ x ∈ U, MvPolynomial.eval x P = 0) : P = 0 := by
 cases nonempty_fintype σ
 suffices h : ∀ k (τ : Type) [Fintype τ], Fintype.card τ = k → ∀ (Q : MvPolynomial τ ℂ)
   (V : Set (τ → ℂ)), IsOpen V → V.Nonempty → (∀ x ∈ V, MvPolynomial.eval x Q = 0) → Q = 0 from
  h _ σ rfl P U hU hne hvan
 intro k; induction k with
 | zero =>
  intro τ _ n Q _ _ ⟨x, u⟩ c; let _ := Fintype.card_eq_zero_iff.mp n
  have e := MvPolynomial.eq_C_of_isEmpty Q; rw [e] at c ⊢; simpa using c x u
 | succ k s =>
  intro τ _ n Q V A ⟨g, l⟩ c; let _ : DecidableEq τ := Classical.typeDecidableEq τ
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by rw [n]; omega)
  obtain ⟨o, hε, w⟩ := Metric.isOpen_iff.mp A g l
  let _ : Fintype {i : τ // i ≠ a} := Subtype.fintype _
  let e := (MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe a).symm).trans
   (MvPolynomial.optionEquivLeft ℂ _)
  apply e.injective; rw [map_zero]; refine Polynomial.ext fun d => ?_; rw [Polynomial.coeff_zero]
  refine s {i // i ≠ a} (by have := Fintype.card_congr (Equiv.optionSubtypeNe a); simp_all)
   ((e Q).coeff d) (Metric.ball (fun j => g j.1) o) Metric.isOpen_ball
   ⟨_, Metric.mem_ball_self hε⟩ fun y t => ?_
  set p := (e Q).map (MvPolynomial.eval y)
  suffices v : p = 0 by simpa [p] using congr_arg (·.coeff d) v
  by_contra hne; let f : ℕ → ℂ := fun m => g a + (o / (m + 2) : ℝ)
  refine (Set.infinite_range_of_injective (f := f) fun r q h => ?_)
   (p.roots.toFinset.finite_toSet.subset (Set.range_subset_iff.mpr fun m =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)))
  · have B := (div_eq_div_iff (by positivity) (by positivity)).mp
     (Complex.ofReal_injective (add_left_cancel h))
    exact_mod_cast (by nlinarith : (r : ℝ) = q)
  · let z : τ → ℂ := fun i => if h : i = a then f m else y ⟨i, h⟩
    refine (wga_ev_opt a y (f m) Q).trans
     (c z (w (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun i => by
     dsimp [z]; split_ifs with h
     · subst h; rw [dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
       exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) m])
     · exact (dist_le_pi_dist y _ ⟨i, h⟩).trans_lt (Metric.mem_ball.mp t)))))
private lemma wgeo_nozero_on_torus_is_monomial {r : ℕ} {P : MvPolynomial (Fin r) ℂ} (hno : ∀ t : Fin
 r → ℂˣ, MvPolynomial.eval (fun j => (t j : ℂ)) P ≠ 0) : ∃ (c : ℂ) (u : Fin r →₀ ℕ), c ≠ 0 ∧ P =
 MvPolynomial.monomial u c := by
 induction r with
 | zero =>
  have e := MvPolynomial.eq_C_of_isEmpty P
  exact ⟨_, 0, by rw [e] at hno; simpa using hno 1,
   by rw [e, MvPolynomial.C_eq_smul_one]; ext m; simp [Subsingleton.elim m 0]⟩
 | succ r R =>
  set q := MvPolynomial.finSuccEquiv ℂ r P
  have l : ∀ t : Fin r → ℂˣ, ∃ c k, c ≠ 0 ∧
    q.map (MvPolynomial.eval fun j => (t j : ℂ)) = Polynomial.monomial k c := fun t => by
   suffices T : ∀ d (f : Polynomial ℂ), f.natDegree = d → (∀ z ≠ 0, f.eval z ≠ 0) →
     ∃ c k, c ≠ 0 ∧ f = Polynomial.monomial k c from T _ _ rfl fun z A => by
    let y : Fin (r + 1) → ℂˣ := Fin.cons (Units.mk0 z A) t
    have : (fun j => (y j : ℂ)) = Fin.cons z fun j => (t j : ℂ) :=
     funext (Fin.cases (by simp [y]) fun _ => by simp [y])
    simpa [q, this, MvPolynomial.eval_eq_eval_mv_eval'] using hno y
   intro d; induction d with
   | zero =>
    intro f E n; rw [Polynomial.eq_C_of_natDegree_eq_zero E] at n ⊢
    exact ⟨f.coeff 0, 0, by simpa using n 1 one_ne_zero, by simp [Polynomial.monomial_zero_left]⟩
   | succ d G =>
    intro f E n; have p : f ≠ 0 := fun h => n 1 one_ne_zero (by simp [h])
    obtain ⟨z, A⟩ := Complex.exists_root
     (by rw [Polynomial.degree_eq_natDegree p, E]; exact_mod_cast d.succ_pos)
    obtain ⟨g, rfl⟩ : Polynomial.X ∣ f := by
     simpa [wga_p fun h => n z h A] using Polynomial.dvd_iff_isRoot.mpr A
    obtain ⟨c, k, v, rfl⟩ := G g (by
     rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (right_ne_zero_of_mul p),
      Polynomial.natDegree_X] at E; omega) fun w S M => n w S (by simp [M])
    exact ⟨c, k + 1, v, Polynomial.X_mul_monomial _ _⟩
  have H : q ≠ 0 := fun h => let ⟨c, k, v, m⟩ := l 1
   v (by simpa [h] using congr_arg (·.coeff k) m.symm)
  set i := q.natDegree
  have o : q = Polynomial.monomial i (q.coeff i) := Polynomial.ext fun k => by
   rw [Polynomial.coeff_monomial]; split_ifs with D; · exact D ▸ rfl
   refine wga_p fun L =>
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr H) L (wgeo_mvpoly_eq_zero_of_open
     (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_compl_singleton)
     ⟨1, fun _ _ => one_ne_zero⟩ fun x N => ?_)
   obtain ⟨c, F, _, B⟩ := l fun j => Units.mk0 (x j) (N j trivial)
   have Q : ∀ s, MvPolynomial.eval x (q.coeff s) = if F = s then c else 0 := fun s => by
    simpa [Polynomial.coeff_monomial, show (fun j => (Units.mk0 (x j) (N j trivial) : ℂ)) = x from
     rfl] using congr_arg (·.coeff s) B
   rw [map_mul, Polynomial.leadingCoeff, Q i, Q k]; split_ifs <;> simp_all
  obtain ⟨c, u, v, J⟩ := R (P := q.coeff i) fun t M => by
   obtain ⟨ct, F, K, B⟩ := l t; rw [o, Polynomial.map_monomial, M] at B
   exact K (by simpa using congr_arg (·.coeff F) B.symm)
  refine ⟨c, Finsupp.cons i u, v, (MvPolynomial.finSuccEquiv ℂ r).injective
   (Polynomial.ext fun k => MvPolynomial.ext _ _ fun m => ?_)⟩
  let _ : DecidableEq (Fin r →₀ ℕ) := Classical.typeDecidableEq _
  let _ : DecidableEq (Fin (r + 1) →₀ ℕ) := Classical.typeDecidableEq _
  have O : Finsupp.cons i u = Finsupp.cons k m ↔ i = k ∧ u = m :=
   ⟨fun h => ⟨by simpa using DFunLike.congr_fun h 0, Finsupp.ext fun j => by
    simpa using DFunLike.congr_fun h j.succ⟩, fun ⟨a, b⟩ => a ▸ b ▸ rfl⟩
  change (q.coeff k).coeff m = _; rw [o, MvPolynomial.finSuccEquiv_coeff_coeff,
   Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases D : i = k; · subst D; simp [J, MvPolynomial.coeff_monomial, O]
  · simp [D, O]
private lemma wgeo_comm_diag {n : ℕ} {ι : Type*} (M : ι → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hcomm : ∀
 i j, M i ∘ₗ M j = M j ∘ₗ M i) (hdiag : ∀ i, ∃ (m : ℕ) (c : ℂ), 1 ≤ m ∧ c ≠ 0 ∧ M i ^ m = c •
 LinearMap.id) : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ i k, ∃ μ : ℂ, M i (b k) = μ • b k := by
 suffices h : ∀ d (V : Submodule ℂ (Fin n → ℂ)), Module.finrank ℂ V = d →
   (∀ i, ∀ v ∈ V, M i v ∈ V) → ∃ b : Module.Basis (Fin d) ℂ V,
    ∀ i k, ∃ μ : ℂ, M i (b k).1 = μ • (b k).1 from
  let ⟨b, hb⟩ := h n ⊤ (by simp) fun _ _ _ => trivial; ⟨b.map Submodule.topEquiv, hb⟩
 intro d; induction d using Nat.strong_induction_on with | h d ih =>
 intro V u W; rcases eq_or_ne d 0 with rfl | _
 · exact Submodule.finrank_eq_zero.mp u ▸ ⟨Module.Basis.empty _, fun _ k => k.elim0⟩
 by_cases hs : ∀ i, ∃ μ : ℂ, ∀ v ∈ V, M i v = μ • v
 · let b := Module.finBasisOfFinrankEq ℂ V u
   exact ⟨b, fun i k => let ⟨μ, h⟩ := hs i; ⟨μ, h _ (b k).2⟩⟩
 obtain ⟨l, U⟩ := not_forall.mp hs; obtain ⟨m, c, hm, hc, z⟩ := hdiag l
 have R : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
 let T : Module.End ℂ V := (M l).restrict (W l)
 have Z : ∀ t (v : V), ((T ^ t) v).1 = (M l ^ t) v.1 := fun t =>
  Nat.rec (fun _ => rfl) (fun _ y v => by simp [pow_succ', y, T]) t
 obtain ⟨r, w, B, D⟩ : ∃ (r : ℂ) (w : V), w ≠ 0 ∧ M l w.1 = r • w.1 := by
  suffices g : ∀ k (p : Polynomial ℂ), p.natDegree = k → p ≠ 0 → Polynomial.aeval T p = 0 →
    ∃ (r : ℂ) (w : V), w ≠ 0 ∧ M l w.1 = r • w.1 from
   g m (Polynomial.X ^ m - Polynomial.C c) Polynomial.natDegree_X_pow_sub_C
    (Polynomial.monic_X_pow_sub_C c (by omega)).ne_zero (LinearMap.ext fun v => Subtype.ext (by
     simp [Z, z, Algebra.algebraMap_eq_smul_one]))
  intro k; induction k with
  | zero =>
   intro p L H N; rw [Polynomial.eq_C_of_natDegree_eq_zero L] at H N
   let b := Module.finBasisOfFinrankEq ℂ V u
   have Q := LinearMap.congr_fun N (b ⟨0, by omega⟩)
   simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.zero_apply, smul_eq_zero] at Q
   exact (H (by simp [Q.resolve_right (b.ne_zero _)])).elim
  | succ k ik =>
   intro p L H N; obtain ⟨r, hr⟩ := Complex.exists_root
    (by rw [Polynomial.degree_eq_natDegree H, L]; exact_mod_cast k.succ_pos)
   obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr; have hq := right_ne_zero_of_mul H
   by_cases h : Polynomial.aeval T q = 0
   · exact ik q (by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq,
       Polynomial.natDegree_X_sub_C] at L; omega) hq h
   · obtain ⟨v, hn⟩ : ∃ v, (Polynomial.aeval T q) v ≠ 0 :=
      wga_p fun e => h (LinearMap.ext fun x => not_not.mp (not_exists.mp e x))
     exact ⟨r, _, hn, sub_eq_zero.mp (congr_arg Subtype.val (by
      simpa [map_mul, Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun N v))⟩
 have he : ∀ {v}, M l v = r • v → ∀ t, (M l ^ t) v = r ^ t • v := fun o t =>
  Nat.rec (by simp) (fun _ y => by
   rw [pow_succ', Module.End.mul_apply, y, map_smul, o, smul_smul, pow_succ]) t
 have F : r ^ m = c := sub_eq_zero.mp ((smul_eq_zero.mp (show (r ^ m - c) • w.1 = 0 by
  rw [sub_smul, ← he D m, z]; simp)).resolve_right (Subtype.coe_ne_coe.mpr B))
 have G : r ≠ 0 := fun e => hc (by rw [← F, e, zero_pow (by omega)])
 let S : Module.End ℂ (Fin n → ℂ) := ∑ t ∈ Finset.range m, (r⁻¹ • M l) ^ t
 let P : Module.End ℂ (Fin n → ℂ) := (m : ℂ)⁻¹ • S
 have J : ∀ v ∈ V, P v ∈ V := fun v o => by
  simp only [P, S, smul_pow, LinearMap.smul_apply, LinearMap.sum_apply]
  exact V.smul_mem _ (V.sum_mem fun t _ => V.smul_mem _
   (Nat.rec o (fun _ y => by rw [pow_succ']; exact W l _ y) t))
 have K : ∀ v, M l (P v) = r • P v := fun v => by
  have Q : (r⁻¹ • M l - 1) * S = 0 := by
   rw [mul_geom_sum, smul_pow, z, smul_smul, inv_pow, F, inv_mul_cancel₀ hc, one_smul]
   exact sub_self 1
  have h1 : r⁻¹ • M l (P v) = P v := sub_eq_zero.mp (by
   simpa [P, Module.End.mul_apply, LinearMap.sub_apply, smul_sub, smul_comm (m : ℂ)⁻¹] using
    congr_arg ((m : ℂ)⁻¹ • ·) (LinearMap.congr_fun Q v))
  rw [← one_smul ℂ (M l (P v)), ← mul_inv_cancel₀ G, mul_smul, h1]
 have A : ∀ {v}, M l v = r • v → P v = v := fun o => by
  simp only [P, S, smul_pow, LinearMap.smul_apply, LinearMap.sum_apply, he o, smul_smul, inv_pow,
   inv_mul_cancel₀ (pow_ne_zero _ G), one_smul, Finset.sum_const, Finset.card_range,
   ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ R]
 have hPc : ∀ j v, M j (P v) = P (M j v) := fun j v => by
  simp only [P, S, smul_pow, map_smul, LinearMap.smul_apply, LinearMap.sum_apply, map_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun t _ => congr_arg _ (Nat.rec rfl (fun _ y => by
   rw [pow_succ', Module.End.mul_apply, ← LinearMap.comp_apply, hcomm j l, LinearMap.comp_apply,
    y, ← Module.End.mul_apply]) t))
 let E : Bool → Submodule ℂ (Fin n → ℂ) :=
  fun b => V ⊓ LinearMap.ker (if b then M l - r • LinearMap.id else P)
 choose bE Y using fun b => ih _ (lt_of_le_of_ne (u ▸ Submodule.finrank_mono inf_le_left)
  fun e => by
   have hE : ∀ v ∈ V, v ∈ E b := fun v o => by
    rwa [Submodule.eq_of_le_of_finrank_eq (S₁ := E b) inf_le_left (e.trans u.symm)]
   cases b
   · exact B (Subtype.ext (by simpa [E, A D] using (hE w.1 w.2).2))
   · exact U ⟨r, fun v o => sub_eq_zero.mp (LinearMap.mem_ker.mp (hE v o).2)⟩) (E b) rfl
  fun j v o => ⟨W j v o.1, LinearMap.mem_ker.mpr (by
   have O := LinearMap.mem_ker.mp o.2
   cases b
   · rw [if_neg Bool.false_ne_true] at O ⊢; rw [← hPc, O, map_zero]
   · rw [if_pos rfl] at O ⊢
     simp [show M l (M j v) = M j (M l v) from LinearMap.congr_fun (hcomm l j) v,
      sub_eq_zero.mp O])⟩
 let f : E false × E true →ₗ[ℂ] V := ((E false).subtype.codRestrict V fun x => x.2.1).coprod
   ((E true).subtype.codRestrict V fun x => x.2.1)
 have hf : Function.Bijective f := ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun p h => by
   have s : p.1.1 + p.2.1 = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp h)
   have hy : p.2.1 = 0 := by
    simpa [show P p.1.1 = 0 from LinearMap.mem_ker.mp p.1.2.2,
     A (sub_eq_zero.mp (LinearMap.mem_ker.mp p.2.2.2))] using congr_arg P s
   exact Prod.ext (Subtype.ext (by simpa [hy] using s)) (Subtype.ext hy)),
  fun ⟨v, o⟩ => ⟨(⟨v - P v, V.sub_mem o (J v o), by simp [A (K v)]⟩,
   ⟨P v, J v o, by simp [K v]⟩), Subtype.ext (sub_add_cancel _ _)⟩⟩
 let b0 := ((bE false).prod (bE true)).map (LinearEquiv.ofBijective f hf)
 let eq := Fintype.equivFinOfCardEq (u ▸ (Module.finrank_eq_card_basis b0).symm)
 exact ⟨b0.reindex eq, fun i k => by
  rcases h : eq.symm k with a | a <;> (convert Y _ i a using 3 <;> (simp [b0, h, f]; rfl))⟩

private lemma wgb_mvpoly_locLip {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (R : ℝ)
 (hR : 1 ≤ R) : ∃ L ≥ 0, ∀ x y : σ → ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R →
  ‖MvPolynomial.eval x P - MvPolynomial.eval y P‖ ≤ L * dist x y := by
 have hR0 : 0 ≤ R := by linarith
 induction P using MvPolynomial.induction_on with
 | C _ => exact ⟨0, le_rfl, fun _ _ _ _ => by simp⟩
 | add P Q hP hQ =>
  obtain ⟨a, ha, fa⟩ := hP; obtain ⟨b, hb, fb⟩ := hQ
  refine ⟨a + b, add_nonneg ha hb, fun x y hx hy => ?_⟩
  simpa only [map_add, add_sub_add_comm, add_mul] using
   (norm_add_le _ _).trans (add_le_add (fa x y hx hy) (fb x y hx hy))
 | mul_X P i hP =>
  obtain ⟨a, ha, fa⟩ := hP
  let M : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖ * R ^ ∑ j, m j
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨a * R + M, by positivity, fun x y hx hy => ?_⟩
  have hb : ‖MvPolynomial.eval y P‖ ≤ M := by
   rw [MvPolynomial.eval_eq']; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
   rw [norm_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]; refine mul_le_mul_of_nonneg_left
    (Finset.univ.cons_induction (by simp) fun j s hj ih => by
     rw [Finset.prod_cons, Finset.prod_cons, norm_pow]; exact mul_le_mul (pow_le_pow_left₀
      (norm_nonneg _) ((norm_le_pi_norm y j).trans hy) _) ih (by positivity) (pow_nonneg hR0 _))
    (norm_nonneg _)
  simp only [map_mul, MvPolynomial.eval_X]
  rw [show MvPolynomial.eval x P * x i - MvPolynomial.eval y P * y i =
   (MvPolynomial.eval x P - MvPolynomial.eval y P) * x i +
   MvPolynomial.eval y P * (x i - y i) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul]
  refine add_le_add ?_ (mul_le_mul hb
   (by simpa only [dist_eq_norm] using dist_le_pi_dist x y i) (norm_nonneg _) hM)
  rw [mul_right_comm]
  exact mul_le_mul (fa x y hx hy) ((norm_le_pi_norm x i).trans hx) (norm_nonneg _)
   (mul_nonneg ha dist_nonneg)
private lemma wgb_lin_bd {r s : ℕ} (T : (Fin r → ℂ) →ₗ[ℂ] Fin s → ℂ) :
 ∃ M : ℝ, 1 ≤ M ∧ ∀ u, ‖T u‖ ≤ M * ‖u‖ :=
 ⟨max 1 ‖T.toContinuousLinearMap‖, le_max_left _ _, fun u =>
  (T.toContinuousLinearMap.le_opNorm u).trans
   (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))⟩
private lemma wgb_vp_norm {r : ℕ} (u : Fin r → ℂ) : ‖wgeo_vecProj u‖ ≤ 1 :=
 (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨i, j⟩ => by
  by_cases h : u = 0
  · simp [wgeo_vecProj, h]
  · have hs := wgeo_normSq_pos h
    simp only [wgeo_vecProj, norm_div, norm_mul, RingHomIsometric.norm_map, Complex.norm_real,
     Real.norm_of_nonneg hs.le]
    refine (div_le_one hs).mpr ?_
    have hi := Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun _ _ => sq_nonneg _)
     (Finset.mem_univ i)
    have hj := Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun _ _ => sq_nonneg _)
     (Finset.mem_univ j)
    nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
private lemma wgb_vp_lip {d : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Fin d → ℂ, δ ≤ ∑ k, ‖u k‖ ^ 2 → δ ≤ ∑ k, ‖v k‖ ^ 2 →
  (∀ k, ‖u k‖ ≤ R) → (∀ k, ‖v k‖ ≤ R) →
  dist (wgeo_vecProj u) (wgeo_vecProj v) ≤ C * dist u v :=
 ⟨2 * R / δ + 2 * d * R ^ 3 / δ ^ 2, by positivity, fun _ _ => wgeo_vecProj_lip hδ hR⟩
private lemma wgb_unit {r : ℕ} {w : Fin r → ℂ} (hw : w ≠ 0) :
 ∃ (s : ℝ) (u : Fin r → ℂ) (a : Fin r), 0 < s ∧ u = ((s : ℂ)⁻¹) • w ∧
  ∑ i, ‖u i‖ ^ 2 = 1 ∧ (∀ i, ‖u i‖ ≤ 1) ∧ 1 / (r : ℝ) ≤ ‖u a‖ ^ 2 ∧ 0 < ‖u a‖ ∧
  wgeo_vecProj w = wgeo_vecProj u := by
 have h0 := wgeo_normSq_pos hw
 let s := Real.sqrt (∑ i, ‖w i‖ ^ 2)
 have hs : 0 < s := Real.sqrt_pos.mpr h0
 let u : Fin r → ℂ := ((s : ℂ)⁻¹) • w
 have h1 : ∑ i, ‖u i‖ ^ 2 = 1 := by
  simp only [u, s, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
   Real.norm_eq_abs, abs_of_nonneg hs.le, mul_pow, ← Finset.mul_sum, inv_pow,
   Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
 obtain ⟨i0, _⟩ := Function.ne_iff.mp hw
 have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Fin.pos i0)
 obtain ⟨a, ha⟩ : ∃ a, 1 / (r : ℝ) ≤ ‖u a‖ ^ 2 := by
  by_contra h
  have hs' := Finset.sum_lt_sum_of_nonempty ⟨i0, Finset.mem_univ _⟩
   (g := fun _ : Fin r => 1 / (r : ℝ)) fun i _ => lt_of_not_ge fun hi => h ⟨i, hi⟩
  simp [h1, hr.ne'] at hs'
 exact ⟨s, u, a, hs, rfl, h1, fun i => by
   nlinarith [norm_nonneg (u i), h1 ▸ Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)],
  ha, by nlinarith [norm_nonneg (u a), one_div_pos.mpr hr],
  (wgeo_vecProj_smul _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')) w).symm⟩
private lemma wgb_col_mk {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
 (e : V ≃ₗ[ℂ] Fin r → ℂ) (p : Projectivization ℂ V) (a : Fin r)
 {u : Fin r → ℂ} (hu : ∀ i, wgeo_projEmbed e p (i, a) = u i) (hne : u ≠ 0) :
 p = Projectivization.mk ℂ (e.symm u) (fun h => hne (e.symm.injective (by simp [h]))) := by
 induction p using Projectivization.ind with | h v hv =>
 let c : ℂ := starRingEnd ℂ (e v a) / ((∑ i, ‖e v i‖ ^ 2 : ℝ) : ℂ)
 have heq : u = c • e v := funext fun i => by
  rw [← hu i, wgeo_projEmbed_mk]; simp only [wgeo_vecProj, Pi.smul_apply, smul_eq_mul, c]; ring
 have hc : c ≠ 0 := fun h => hne (by simp [heq, h])
 refine (Projectivization.mk_eq_mk_iff ℂ _ _ hv _).mpr ⟨(Units.mk0 c hc)⁻¹, e.injective ?_⟩
 simp [Units.smul_def, map_smul, heq, smul_smul, hc]
private lemma wgb_linEquiv_projLip {V W : Type*} [AddCommGroup V] [Module ℂ V]
 [AddCommGroup W] [Module ℂ W] {r : ℕ}
 (e1 : V ≃ₗ[ℂ] Fin r → ℂ) (e2 : W ≃ₗ[ℂ] Fin r → ℂ) (f : V ≃ₗ[ℂ] W) :
 ∃ L ≥ 0, ∀ p q : Projectivization ℂ V,
  dist (wgeo_projEmbed e2 (Projectivization.map f.toLinearMap f.injective p))
   (wgeo_projEmbed e2 (Projectivization.map f.toLinearMap f.injective q)) ≤
  L * dist (wgeo_projEmbed e1 p) (wgeo_projEmbed e1 q) := by
 by_cases hr : r = 0
 · exact ⟨0, le_rfl, fun p _ =>
    Projectivization.ind (fun _ hv => (hv (e1.injective (funext fun i => Fin.elim0 (hr ▸ i)))).elim)
     p⟩
 · let A := e1.symm.trans (f.trans e2)
   obtain ⟨M1, hM1, hAb⟩ := wgb_lin_bd A.toLinearMap
   obtain ⟨M2, hM2, hAl⟩ := wgb_lin_bd A.symm.toLinearMap
   have hM1p : 0 < M1 := by linarith
   have hM2p : 0 < M2 := by linarith
   have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
   let η : ℝ := 1 / (2 * r * M2)
   have hη : 0 < η := by positivity
   obtain ⟨C, hC, hCl⟩ := wgb_vp_lip (d := r) (sq_pos_of_pos hη) hM1
   let L : ℝ := max (4 * r) (C * M1)
   refine ⟨L, by positivity, fun p q => ?_⟩
   induction p using Projectivization.ind with | h u0 hu0 =>
   induction q using Projectivization.ind with | h v0 hv0 =>
   obtain ⟨su, u, a, hsu, hu, hu1, hub, ha, _, hpu⟩ :=
    wgb_unit (w := e1 u0) (fun h => hu0 (e1.injective (by simp [h])))
   obtain ⟨sv, v, _, hsv, hv, hv1, hvb, _, _, hpv⟩ :=
    wgb_unit (w := e1 v0) (fun h => hv0 (e1.injective (by simp [h])))
   have hmp : ∀ (x : V) (hx : x ≠ 0) (s : ℝ), 0 < s →
     wgeo_projEmbed e2 (Projectivization.map f.toLinearMap f.injective
      (Projectivization.mk ℂ x hx)) = wgeo_vecProj (A (((s : ℂ)⁻¹) • e1 x)) := fun x hx s hs => by
    rw [Projectivization.map_mk, wgeo_projEmbed_mk, map_smul,
     wgeo_vecProj_smul _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'))]
    simp [A]
   rw [hmp u0 hu0 su hsu, ← hu, hmp v0 hv0 sv hsv, ← hv, wgeo_projEmbed_mk, wgeo_projEmbed_mk,
    hpu, hpv]
   let P := wgeo_vecProj u; let Q := wgeo_vecProj v
   by_cases hd : 1 / (2 * (r : ℝ)) ≤ dist P Q
   · calc dist (wgeo_vecProj (A u)) (wgeo_vecProj (A v))
      ≤ ‖wgeo_vecProj (A u)‖ + ‖wgeo_vecProj (A v)‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 := by linarith [wgb_vp_norm (A u), wgb_vp_norm (A v)]
      _ = 4 * (r : ℝ) * (1 / (2 * (r : ℝ))) := by field_simp; ring
      _ ≤ L * dist P Q := mul_le_mul (le_max_left _ _) hd (by positivity) (by positivity)
   · have hbd : ∀ (w : Fin r → ℂ), ∑ i, ‖w i‖ ^ 2 = 1 → (∀ i, ‖w i‖ ≤ 1) →
       1 / (2 * (r : ℝ)) ≤ ‖w a‖ ^ 2 →
       wgeo_vecProj (A w) = wgeo_vecProj (A fun i => wgeo_vecProj w (i, a)) ∧
        η ^ 2 ≤ ∑ i, ‖A (fun i => wgeo_vecProj w (i, a)) i‖ ^ 2 ∧
        ∀ i, ‖A (fun i => wgeo_vecProj w (i, a)) i‖ ≤ M1 := fun w hw1 hwb hwa => by
      let z := starRingEnd ℂ (w a) • w
      have he : (fun i => wgeo_vecProj w (i, a)) = z := funext fun i => by
       simp [z, wgeo_vecProj, hw1, mul_comm]
      have hne : starRingEnd ℂ (w a) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr fun h0 => by
       rw [h0, norm_zero, zero_pow (by norm_num)] at hwa
       linarith [show 0 < 1 / (2 * (r : ℝ)) by positivity]
      have hzn : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
       simp only [z, Pi.smul_apply, smul_eq_mul, norm_mul, RingHomIsometric.norm_map]
       exact mul_le_one₀ (hwb a) (norm_nonneg _) (hwb i)
      have hlo : η ≤ ‖A z‖ := by
       have hza : 1 / (2 * (r : ℝ)) ≤ ‖z a‖ := by
        simp only [z, Pi.smul_apply, smul_eq_mul, norm_mul, RingHomIsometric.norm_map, ← sq]
        exact hwa
       have h1 : 1 / (2 * (r : ℝ)) ≤ M2 * ‖A z‖ :=
        (hza.trans (norm_le_pi_norm z a)).trans (by simpa using hAl (A z))
       have h2 := (div_le_iff₀' (show (0 : ℝ) < 2 * r by positivity)).mp h1
       exact (div_le_iff₀' (by positivity)).mpr (by linarith)
      obtain ⟨j, hj⟩ : ∃ j, η ≤ ‖A z j‖ := by
       by_contra h
       exact not_lt_of_ge hlo ((pi_norm_lt_iff hη).mpr fun j => lt_of_not_ge fun s => h ⟨j, s⟩)
      rw [he]
      exact ⟨by rw [map_smul, wgeo_vecProj_smul _ hne],
       (pow_le_pow_left₀ hη.le hj 2).trans (Finset.single_le_sum
        (f := fun i => ‖A z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)),
       fun i => (norm_le_pi_norm _ i).trans ((hAb _).trans (mul_le_of_le_one_right hM1p.le hzn))⟩
     have hva : 1 / (2 * (r : ℝ)) ≤ ‖v a‖ ^ 2 := by
      have he : (P (a, a) - Q (a, a)).re = ‖u a‖ ^ 2 - ‖v a‖ ^ 2 := by
       simp only [P, Q, wgeo_vecProj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
       rw [hu1, hv1]; norm_cast; simp
      have h1 : ‖u a‖ ^ 2 - ‖v a‖ ^ 2 ≤ dist P Q := he ▸ (le_abs_self _).trans
       ((Complex.abs_re_le_norm _).trans
        (by simpa only [dist_eq_norm] using dist_le_pi_dist P Q (a, a)))
      have : 1 / (r : ℝ) = 2 * (1 / (2 * (r : ℝ))) := by field_simp
      linarith
     obtain ⟨eu, du, ru⟩ := hbd u hu1 hub ((one_div_le_one_div_of_le hrp (by linarith)).trans ha)
     obtain ⟨ev, dv, rv⟩ := hbd v hv1 hvb hva
     rw [eu, ev]; refine (hCl _ _ du dv ru rv).trans ?_
     have hdl : dist (A fun i => P (i, a)) (A fun i => Q (i, a)) ≤ M1 * dist P Q := by
      rw [dist_eq_norm, ← map_sub]
      refine (hAb _).trans (mul_le_mul_of_nonneg_left ?_ hM1p.le)
      rw [← dist_eq_norm]
      exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist P Q (i, a)
     exact ((mul_le_mul_of_nonneg_left hdl hC).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
private lemma wgb_quot_lip_helper {n r d : ℕ} (W : Submodule ℂ (Fin n → ℂ))
 (eW : W ≃ₗ[ℂ] Fin r → ℂ) (X : Submodule ℂ (Fin n → ℂ))
 (eX : ((Fin n → ℂ) ⧸ X) ≃ₗ[ℂ] Fin d → ℂ) (w0 : W) (hw0 : w0 ≠ 0) (hw0X : w0.1 ∉ X) :
 ∃ (ρ L : ℝ) (ψ : (Fin r × Fin r → ℂ) → Fin d × Fin d → ℂ), 0 < ρ ∧ 0 ≤ L ∧
  (∀ p ∈ Metric.ball (wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0)) ρ,
   ∀ q ∈ Metric.ball (wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0)) ρ,
    dist (ψ p) (ψ q) ≤ L * dist p q) ∧
  ∀ (w : W) (hw : w ≠ 0), wgeo_projEmbed eW (Projectivization.mk ℂ w hw) ∈
    Metric.ball (wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0)) ρ →
   w.1 ∉ X ∧ ψ (wgeo_projEmbed eW (Projectivization.mk ℂ w hw)) =
    wgeo_vecProj (eX (Submodule.Quotient.mk w.1)) := by
 let T : (Fin r → ℂ) →ₗ[ℂ] Fin d → ℂ :=
  (eX.toLinearMap.comp X.mkQ).comp (W.subtype.comp eW.symm.toLinearMap)
 obtain ⟨M, hM, hTb⟩ := wgb_lin_bd T
 have hMp : 0 < M := by linarith
 obtain ⟨s0, u0, a, hs0, hu0, h1, hub, _, hap, hp0⟩ :=
  wgb_unit (w := eW w0) (fun h => hw0 (eW.injective (by simp [h])))
 have hTu : T u0 ≠ 0 := fun h0 => hw0X ((Submodule.Quotient.mk_eq_zero _).mp (eX.injective (by
  have : ((s0 : ℂ)⁻¹) • eX (Submodule.Quotient.mk w0.1) = 0 := by simpa [T, hu0] using h0
  simpa [hs0.ne'] using this)))
 obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hTu
 let lf : (Fin r × Fin r → ℂ) → Fin r → ℂ := fun Q j => Q (j, a)
 let P0 := wgeo_vecProj u0
 have hl0 : lf P0 = starRingEnd ℂ (u0 a) • u0 := funext fun j => by
  simp [lf, P0, wgeo_vecProj, h1, mul_comm]
 let ε : ℝ := ‖u0 a‖ * ‖T u0 k0‖ / 2
 have hε : 0 < ε := half_pos (mul_pos hap (norm_pos_iff.mpr hk0))
 let ρ : ℝ := min 1 (ε / M)
 obtain ⟨C, hC, hCl⟩ := wgb_vp_lip (d := d) (sq_pos_of_pos hε) (R := 2 * M) (by linarith)
 have hE0 : wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0) = P0 := by
  rw [wgeo_projEmbed_mk, hp0]
 have hlf : ∀ p q, dist (lf p) (lf q) ≤ dist p q := fun p q =>
  (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist p q (j, a)
 have hbd : ∀ Q ∈ Metric.ball P0 ρ, ε ≤ ‖T (lf Q) k0‖ ∧
   ε ^ 2 ≤ ∑ k, ‖T (lf Q) k‖ ^ 2 ∧ ∀ k, ‖T (lf Q) k‖ ≤ 2 * M := fun Q hQ => by
  rw [Metric.mem_ball] at hQ
  have hTd : ‖T (lf Q) k0 - T (lf P0) k0‖ < ε := by
   rw [← Pi.sub_apply, ← map_sub]
   exact ((norm_le_pi_norm _ k0).trans (by simpa only [dist_eq_norm] using hTb _)).trans_lt
    ((mul_lt_mul_of_pos_left ((hlf Q P0).trans_lt (hQ.trans_le (min_le_right _ _)))
     (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith)))
  have h0n : ‖T (lf P0) k0‖ = 2 * ε := by
   simp only [hl0, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, RingHomIsometric.norm_map, ε]
   ring
  have hek : ε ≤ ‖T (lf Q) k0‖ := by
   have := norm_sub_norm_le (T (lf P0) k0) (T (lf Q) k0)
   rw [norm_sub_rev, h0n] at this; linarith
  have hQn : ‖lf Q‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => by
   have d1 : ‖lf Q j - lf P0 j‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (lf Q) (lf P0) j).trans
     ((hlf Q P0).trans (hQ.le.trans (min_le_left _ _)))
   have d2 : ‖lf P0 j‖ ≤ 1 := by
    rw [hl0, Pi.smul_apply, smul_eq_mul, norm_mul, RingHomIsometric.norm_map]
    exact mul_le_one₀ (hub a) (norm_nonneg _) (hub j)
   linarith [norm_sub_norm_le (lf Q j) (lf P0 j)]
  exact ⟨hek, (pow_le_pow_left₀ hε.le hek 2).trans
   (Finset.single_le_sum (f := fun k => ‖T (lf Q) k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k0)),
   fun k => (norm_le_pi_norm _ k).trans ((hTb _).trans (by nlinarith))⟩
 refine ⟨ρ, C * M, fun Q => wgeo_vecProj (T (lf Q)), by positivity, by positivity,
  fun p h1' q h2' => ?_, fun w hw hB => ?_⟩
 · rw [hE0] at h1' h2'
   obtain ⟨_, d1, r1⟩ := hbd p h1'; obtain ⟨_, d2, r2⟩ := hbd q h2'
   refine ((hCl _ _ d1 d2 r1 r2).trans (mul_le_mul_of_nonneg_left ?_ hC)).trans_eq
    (mul_assoc _ _ _).symm
   rw [dist_eq_norm, ← map_sub]
   exact (hTb _).trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hlf p q)
    (by positivity))
 · rw [hE0] at hB; obtain ⟨hek, _, _⟩ := hbd _ hB
   let c : ℂ := starRingEnd ℂ (eW w a) / ((∑ j, ‖eW w j‖ ^ 2 : ℝ) : ℂ)
   have hTw : T (lf (wgeo_projEmbed eW (Projectivization.mk ℂ w hw))) =
     c • eX (Submodule.Quotient.mk w.1) := by
    have hv : lf (wgeo_projEmbed eW (Projectivization.mk ℂ w hw)) = c • eW w := funext fun j => by
     simp only [lf, wgeo_projEmbed_mk, wgeo_vecProj, c, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv, map_smul]; simp [T]
   refine ⟨fun hm => by simp [hTw, (Submodule.Quotient.mk_eq_zero _).mpr hm] at hek; linarith, ?_⟩
   change wgeo_vecProj (T (lf _)) = _
   rw [hTw, wgeo_vecProj_smul _ (fun h0 => by simp [hTw, h0] at hek; linarith)]
private lemma wgb_mcshane_c {α ι : Type} [PseudoMetricSpace α] [Fintype ι] {D : Set α}
 (hne : D.Nonempty) {L : ℝ} (hL : 0 ≤ L) (f : D → ι → ℂ) (hb : ∀ p, ‖f p‖ ≤ 1)
 (hl : ∀ p q : D, dist (f p) (f q) ≤ L * dist p.1 q.1) :
 ∃ g : α → ι → ℂ, (∀ x y, dist (g x) (g y) ≤ 2 * L * dist x y) ∧ ∀ p : D, g p.1 = f p := by
 let _ : Nonempty D := hne.to_subtype
 let E : (D → ℝ) → α → ℝ := fun φ x => ⨅ p : D, φ p + L * dist x p.1
 have hE : ∀ φ : D → ℝ, (∀ p, -1 ≤ φ p) → (∀ p q : D, |φ p - φ q| ≤ L * dist p.1 q.1) →
   (∀ x y, |E φ x - E φ y| ≤ L * dist x y) ∧ ∀ p : D, E φ p.1 = φ p := fun φ h0 hφ => by
  have hd : ∀ x, BddBelow (Set.range fun p : D => φ p + L * dist x p.1) := fun x =>
   ⟨-1, by rintro _ ⟨p, rfl⟩; linarith [h0 p, mul_nonneg hL (dist_nonneg (x := x) (y := p.1))]⟩
  have hm : ∀ x y, E φ x - L * dist x y ≤ E φ y := fun x y => le_ciInf fun p => by
   linarith [ciInf_le (hd x) p, mul_le_mul_of_nonneg_left (dist_triangle x y p.1) hL]
  exact ⟨fun x y => abs_sub_le_iff.mpr
    ⟨by linarith [hm x y], by linarith [dist_comm x y ▸ hm y x]⟩,
   fun p => le_antisymm (by simpa using ciInf_le (hd p.1) p)
    (le_ciInf fun q => by linarith [(abs_le.mp (hφ p q)).2])⟩
 have hc : ∀ (π : ℂ → ℝ), (∀ z, |π z| ≤ ‖z‖) → (∀ z w, π (z - w) = π z - π w) → ∀ i,
   (∀ x y, |E (fun p => π (f p i)) x - E (fun p => π (f p i)) y| ≤ L * dist x y) ∧
    ∀ p : D, E (fun p => π (f p i)) p.1 = π (f p i) := fun π h1 h2 i =>
  hE _ (fun p => (abs_le.mp ((h1 _).trans ((norm_le_pi_norm _ i).trans (hb p)))).1) fun p q =>
   (h2 (f p i) (f q i) ▸ (h1 (f p i - f q i)).trans
    (by simpa only [dist_eq_norm] using dist_le_pi_dist (f p) (f q) i)).trans (hl p q)
 have hr := hc Complex.re Complex.abs_re_le_norm Complex.sub_re
 have hi := hc Complex.im Complex.abs_im_le_norm Complex.sub_im
 refine ⟨fun x i => ⟨E (fun p => (f p i).re) x, E (fun p => (f p i).im) x⟩,
  fun x y => (dist_pi_le_iff (by positivity)).mpr fun i => ?_,
  fun p => funext fun i => Complex.ext ((hr i).2 p) ((hi i).2 p)⟩
 rw [dist_eq_norm]; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
 simp only [Complex.sub_re, Complex.sub_im]; linarith [(hr i).1 x y, (hi i).1 x y]
private lemma wgb_loc_coord_ext {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hG : IsBuildingSet A G) (c : QuotientCoords G) (Z X : G) (hZX : Z.1 ≤ X.1)
 (cK : ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) ⧸ wgeo_locMap Z.1 (c Z) X.1) ≃ₗ[ℂ]
  Fin (Module.finrank ℂ
   ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) ⧸ wgeo_locMap Z.1 (c Z) X.1)) → ℂ) :
 ∃ (L : ℝ) (g : (Fin (Module.finrank ℂ
    ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) ⧸ wgeo_locMap Z.1 (c Z) X.1)) ×
   Fin (Module.finrank ℂ
    ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) ⧸ wgeo_locMap Z.1 (c Z) X.1)) → ℂ) →
   Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) × Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → ℂ),
  0 ≤ L ∧ (∀ a b, dist (g a) (g b) ≤ L * dist a b) ∧
  ∀ (eY : ((Fin n → ℂ) ⧸ X.1) ≃ₗ[ℂ]
    ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) ⧸ wgeo_locMap Z.1 (c Z) X.1)),
   (∀ x, eY (Submodule.Quotient.mk x) = Submodule.Quotient.mk (c Z (Submodule.Quotient.mk x))) →
   ∀ p, g (wgeo_projEmbed cK (Projectivization.map eY.toLinearMap eY.injective p)) =
    wgeo_projEmbed (c X) p := by
 let K := wgeo_locMap Z.1 (c Z) X.1
 let e0 := LinearEquiv.ofBijective
  (Submodule.liftQ X.1 (K.mkQ.comp ((c Z).toLinearMap.comp Z.1.mkQ))
   fun x hx => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, rfl⟩))
  ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr
     ((wgeo_locMap_orderIso Z.1 (c Z)).2.2.1 X.1 hZX ▸
      (Submodule.Quotient.mk_eq_zero K).mp (LinearMap.mem_ker.mp hq))),
   fun u => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((c Z).symm w)
    exact ⟨Submodule.Quotient.mk x, by
     change Submodule.Quotient.mk (c Z (Submodule.Quotient.mk x)) = _; simp [hx]⟩⟩
 have hd := e0.finrank_eq
 have hp : 1 ≤ Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1) :=
  (wgeo_codim_pos hG X).2 ▸ (wgeo_codim_pos hG X).1
 let cK' := cK.trans (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hd))
 obtain ⟨L0, hL0, hl0⟩ := wgb_linEquiv_projLip cK' (c X) e0.symm
 let D := Set.range (wgeo_projEmbed cK)
 have hne : D.Nonempty := by
  have hv : e0 ((c X).symm (Pi.single ⟨0, hp⟩ 1)) ≠ 0 := fun h => one_ne_zero (α := ℂ)
   (by simpa using congr_fun (congr_arg (c X) (congr_arg e0.symm h)) ⟨0, hp⟩)
  exact ⟨_, Projectivization.mk ℂ _ hv, rfl⟩
 let f : D → _ := fun P => wgeo_projEmbed (c X)
  (Projectivization.map e0.symm.toLinearMap e0.symm.injective (Classical.choose P.2))
 obtain ⟨g, hgl, hgd⟩ := wgb_mcshane_c hne hL0 f
  (fun P => by
   dsimp only [f]
   generalize Projectivization.map e0.symm.toLinearMap e0.symm.injective (Classical.choose P.2) = q
   induction q using Projectivization.ind with | h _ _ =>
   rw [wgeo_projEmbed_mk]; exact wgb_vp_norm _)
  fun a b => by
   let qa := Classical.choose a.2; have ha : wgeo_projEmbed cK qa = a.1 := Classical.choose_spec a.2
   let qb := Classical.choose b.2; have hb : wgeo_projEmbed cK qb = b.1 := Classical.choose_spec b.2
   refine (hl0 qa qb).trans (mul_le_mul_of_nonneg_left ?_ hL0)
   have he : ∀ q, wgeo_projEmbed cK' q =
     fun ij => wgeo_projEmbed cK q (finCongr hd ij.1, finCongr hd ij.2) := fun q => by
    induction q using Projectivization.ind with | h _ _ =>
    funext ⟨_, _⟩; simp only [wgeo_projEmbed_mk, wgeo_vecProj, cK', LinearEquiv.trans_apply,
     LinearEquiv.funCongrLeft_apply]
    congr 2; exact Fintype.sum_equiv (finCongr hd) _ _ fun _ => rfl
   rw [← ha, ← hb, he, he]
   exact (dist_pi_le_iff dist_nonneg).mpr fun ⟨i, j⟩ =>
    dist_le_pi_dist _ _ (finCongr hd i, finCongr hd j)
 refine ⟨2 * L0, g, by positivity, hgl, fun eY heY p => ?_⟩
 obtain rfl : eY = e0 := LinearEquiv.ext fun q => by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact heY x
 let q := Projectivization.map e0.toLinearMap e0.injective p
 refine (hgd ⟨wgeo_projEmbed cK q, q, rfl⟩).trans ?_
 dsimp only [f]
 rw [wgeo_projEmbed_injective cK (Classical.choose_spec (⟨q, rfl⟩ : wgeo_projEmbed cK q ∈ D))]
 congr 1; dsimp only [q]; induction p using Projectivization.ind with | h v _ =>
 rw [Projectivization.map_mk, Projectivization.map_mk]; congr 1; exact e0.symm_apply_apply v
private lemma wgb_prod_lip {α β ι : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [Fintype ι]
 {γ : ι → Type*} [∀ i, PseudoMetricSpace (γ i)] {x0 : α} {ρ0 L0 : ℝ} {ψ0 : α → β} (hρ0 : 0 < ρ0)
 (hL0 : 0 ≤ L0)
 (hl0 : ∀ x ∈ Metric.ball x0 ρ0, ∀ y ∈ Metric.ball x0 ρ0, dist (ψ0 x) (ψ0 y) ≤ L0 * dist x y)
 {ρi Li : ι → ℝ} {ψi : ∀ i, α → γ i} (hρi : ∀ i, 0 < ρi i) (hLi : ∀ i, 0 ≤ Li i)
 (hli : ∀ i, ∀ x ∈ Metric.ball x0 (ρi i), ∀ y ∈ Metric.ball x0 (ρi i),
  dist (ψi i x) (ψi i y) ≤ Li i * dist x y) :
 ∃ (ρ L : ℝ), 0 < ρ ∧ 0 ≤ L ∧ ρ ≤ ρ0 ∧ (∀ i, ρ ≤ ρi i) ∧ ∀ x ∈ Metric.ball x0 ρ,
  ∀ y ∈ Metric.ball x0 ρ, dist (ψ0 x, fun i => ψi i x) (ψ0 y, fun i => ψi i y) ≤ L * dist x y := by
 let fρ : Option ι → ℝ := fun o => Option.casesOn o ρ0 ρi
 let ρ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ fρ
 have hLs : 0 ≤ ∑ i, Li i := Finset.sum_nonneg fun i _ => hLi i
 refine ⟨ρ, L0 + ∑ i, Li i, (Finset.lt_inf'_iff _).mpr fun o _ => Option.casesOn o hρ0 hρi,
  add_nonneg hL0 hLs, Finset.inf'_le fρ (Finset.mem_univ none),
  fun i => Finset.inf'_le fρ (Finset.mem_univ (some i)), fun x hx y hy => ?_⟩
 have hb : ∀ {z}, z ∈ Metric.ball x0 ρ → ∀ o, z ∈ Metric.ball x0 (fρ o) := fun h o =>
  Metric.mem_ball.mpr ((Metric.mem_ball.mp h).trans_le (Finset.inf'_le fρ (Finset.mem_univ o)))
 exact max_le ((hl0 x (hb hx none) y (hb hy none)).trans
   (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLs) (dist_nonneg : 0 ≤ dist x y)))
  ((dist_pi_le_iff (mul_nonneg (add_nonneg hL0 hLs) dist_nonneg)).mpr fun i =>
   (hli i x (hb hx (some i)) y (hb hy (some i))).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => hLi j) (Finset.mem_univ i)).trans
     (le_add_of_nonneg_left hL0)) dist_nonneg))
private lemma wgb_mix_lip {α β γ ι : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
 [Fintype γ] {δ : γ → Type*} [∀ x, PseudoMetricSpace (δ x)] [Fintype ι] {ε : ι → Type*}
 [∀ z, PseudoMetricSpace (ε z)] {κ : ι → Type*} [∀ z, Fintype (κ z)] {ζ : ∀ z, κ z → Type*}
 [∀ z k, PseudoMetricSpace (ζ z k)] (P : γ → Prop)
 (S : Set (α × ∀ z, ε z × ∀ k, ζ z k)) (R : (α × ∀ z, ε z × ∀ k, ζ z k) → β × (∀ x, δ x) → Prop)
 (q0 : α × ∀ z, ε z × ∀ k, ζ z k) {a0 : α} (hq : q0.1 = a0)
 (h0 : ∃ (ρ L : ℝ) (ψ : α → β), 0 < ρ ∧ 0 ≤ L ∧
  (∀ a ∈ Metric.ball a0 ρ, ∀ b ∈ Metric.ball a0 ρ, dist (ψ a) (ψ b) ≤ L * dist a b) ∧
  ∀ p E, p.1 ∈ Metric.ball a0 ρ → R p E → ψ p.1 = E.1)
 (hi : ∀ x, P x → ∃ (z : ι) (k : κ z) (L : ℝ) (g : ζ z k → δ x), 0 ≤ L ∧
  (∀ u v, dist (g u) (g v) ≤ L * dist u v) ∧ ∀ p E, R p E → g ((p.2 z).2 k) = E.2 x)
 (ho : ∀ x, ¬ P x → ∃ (ρ L : ℝ) (ψ : α → δ x), 0 < ρ ∧ 0 ≤ L ∧
  (∀ a ∈ Metric.ball a0 ρ, ∀ b ∈ Metric.ball a0 ρ, dist (ψ a) (ψ b) ≤ L * dist a b) ∧
  ∀ p E, p.1 ∈ Metric.ball a0 ρ → R p E → ψ p.1 = E.2 x) :
 ∃ (ρ L : ℝ) (Φ : (α × ∀ z, ε z × ∀ k, ζ z k) → β × ∀ x, δ x), 0 < ρ ∧ 0 ≤ L ∧
  (∀ p ∈ Metric.ball q0 ρ, ∀ q ∈ Metric.ball q0 ρ, dist (Φ p) (Φ q) ≤ L * dist p q) ∧
  ∀ p ∈ S, p ∈ Metric.ball q0 ρ → ∀ E, R p E → Φ p = E := by
 let _ : DecidablePred P := fun _ => Classical.dec _
 obtain ⟨ρ0, L0, ψ0, hρ0, hL0, hl0, he0⟩ := h0
 choose zi ki Li gi hLi hli hei using hi
 choose ρo Lo ψo hρo hLo hlo heo using ho
 have hb : ∀ {p r}, p ∈ Metric.ball q0 r → p.1 ∈ Metric.ball a0 r := fun hp => by
  rw [Metric.mem_ball, ← hq]; exact (le_max_left _ _).trans_lt (Metric.mem_ball.mp hp)
 obtain ⟨ρ, L, hρ, hL, hr0, hrX, hl⟩ := wgb_prod_lip (x0 := q0) (ψ0 := fun p => ψ0 p.1)
  (ρi := fun x => if h : P x then 1 else ρo x h) (Li := fun x => if h : P x then Li x h else Lo x h)
  (ψi := fun x p => if h : P x then gi x h ((p.2 (zi x h)).2 (ki x h)) else ψo x h p.1) hρ0 hL0
  (fun p h1 q h2 =>
   (hl0 _ (hb h1) _ (hb h2)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hL0))
  (fun x => by split_ifs with h; exacts [zero_lt_one, hρo x h])
  (fun x => by split_ifs with h; exacts [hLi x h, hLo x h]) fun x p h1 q h2 => by
   split_ifs with h
   · exact (hli x h _ _).trans (mul_le_mul_of_nonneg_left
      ((((dist_le_pi_dist (p.2 (zi x h)).2 (q.2 (zi x h)).2 (ki x h)).trans
       (le_max_right _ _)).trans (dist_le_pi_dist p.2 q.2 (zi x h))).trans
       (le_max_right _ _)) (hLi x h))
   · rw [dif_neg h] at h1 h2
     exact (hlo x h _ (hb h1) _ (hb h2)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (hLo x h))
 refine ⟨ρ, L, _, hρ, hL, hl, fun p _ hB E hR =>
  Prod.ext (he0 p E (hb (Metric.ball_subset_ball hr0 hB)) hR) (funext fun x => ?_)⟩
 dsimp only; split_ifs with h
 · exact hei x h p E hR
 · exact heo x h p E (hb (Metric.ball_subset_ball (by simpa only [dif_neg h] using hrX x) hB)) hR
private lemma wgb_loc_mem {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))} (c : QuotientCoords G)
 (Z X : G) (hZX : Z.1 ≤ X.1) : wgeo_locMap Z.1 (c Z) X.1 ∈ wgeo_locBuild G Z.1 (c Z) :=
 Finset.mem_image.mpr ⟨X.1,
 (@Finset.mem_filter _ (fun Y : Submodule ℂ (Fin n → ℂ) => Z.1 ≤ Y)
  (Classical.decPred _) _ _).mpr ⟨X.2, hZX⟩, rfl⟩
private lemma wgb_bot_lip {n r : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (eW : W ≃ₗ[ℂ] Fin r → ℂ)
 (w0 : W) (hw0 : w0 ≠ 0) :
 ∃ (ρ L : ℝ) (ψ : (Fin r × Fin r → ℂ) → Fin n × Fin n → ℂ), 0 < ρ ∧ 0 ≤ L ∧
  (∀ p ∈ Metric.ball (wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0)) ρ,
   ∀ q ∈ Metric.ball (wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0)) ρ,
    dist (ψ p) (ψ q) ≤ L * dist p q) ∧
  ∀ (w : W) (hw : w ≠ 0), wgeo_projEmbed eW (Projectivization.mk ℂ w hw) ∈
   Metric.ball (wgeo_projEmbed eW (Projectivization.mk ℂ w0 hw0)) ρ →
   ψ (wgeo_projEmbed eW (Projectivization.mk ℂ w hw)) = wgeo_vecProj w.1 := by
 obtain ⟨ρ, L, ψ, hρ, hL, hl, he⟩ := wgb_quot_lip_helper W eW (⊥ : Submodule ℂ (Fin n → ℂ))
  (Submodule.quotEquivOfEqBot ⊥ rfl) w0 hw0
  (fun h => hw0 (Subtype.ext ((Submodule.mem_bot ℂ).mp h)))
 exact ⟨ρ, L, ψ, hρ, hL, hl, fun w hw hB => (he w hw hB).2⟩
private lemma wgb_wtop_dim {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hG : IsBuildingSet A G) (c : QuotientCoords G) (W : Submodule ℂ (Fin n → ℂ)) (hWt : W = ⊤)
 (eW : W ≃ₗ[ℂ] Fin (Module.finrank ℂ W) → ℂ)
 (bS : Set (Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W) → ℂ))
 (hbS : ∀ Q ∈ bS, ∃ (w : W) (hw : w ≠ 0), (∀ X : G, w.1 ∉ X.1) ∧
  Q = wgeo_projEmbed eW (Projectivization.mk ℂ w hw))
 (hbd : wgeo_hasDim dist bS (2 * (Module.finrank ℂ W - 1))) (S : Set (AmbientProduct G))
 (hS : ∀ y ∈ S, y ∈ wonderfulCompactification A G ∧ ∃ (w : W) (hw : w ≠ 0),
  wgeo_projEmbed eW (Projectivization.mk ℂ w hw) ∈ bS ∧
  y.1 = Projectivization.mk ℂ w.1 (fun h => hw (Subtype.ext h))) :
 wgeo_hasDim dist (wgeo_ambEmbed c '' S) (2 * (n - 1)) := by
 have hrE : 2 * (Module.finrank ℂ W - 1) = 2 * (n - 1) := by
  rw [hWt, finrank_top, Module.finrank_pi, Fintype.card_fin]
 rw [← hrE]; refine wgeo_hasDim_locLip hbd (wgeo_ambEmbed c '' S)
  (R := fun Q E => ∃ y ∈ wonderfulCompactification A G, ∃ (w : W) (hw : w ≠ 0),
   Q = wgeo_projEmbed eW (Projectivization.mk ℂ w hw) ∧
   y.1 = Projectivization.mk ℂ w.1 (fun h => hw (Subtype.ext h)) ∧ E = wgeo_ambEmbed c y)
  (by rintro _ ⟨y, hy, rfl⟩; obtain ⟨hyc, w, hw, hQb, hy1⟩ := hS y hy
      exact ⟨_, hQb, y, hyc, w, hw, rfl, hy1, rfl⟩) fun _ hQ => ?_
 obtain ⟨w0, hw0, hwo, rfl⟩ := hbS _ hQ
 obtain ⟨ρ0, L0, ψ0, hρ0, hL0, hl0, he0⟩ := wgb_bot_lip W eW w0 hw0
 choose ρX LX ψX hρX hLX hlX heX using fun X : G =>
  wgb_quot_lip_helper W eW X.1 (c X) w0 hw0 (hwo X)
 obtain ⟨ρ, Lt, hρ, hLt, hr0, hrX, hlip⟩ := wgb_prod_lip hρ0 hL0 hl0 hρX hLX hlX
 refine ⟨ρ, Lt, fun Q => (ψ0 Q, fun X => ψX X Q), hρ, hLt, hlip, ?_⟩
 rintro _ _ hB _ ⟨y, hy, w, hw, rfl, hy1, rfl⟩
 refine Prod.ext (by dsimp only [wgeo_ambEmbed]; rw [he0 w hw (Metric.ball_subset_ball hr0 hB),
  hy1, wgeo_projEmbed_mk]; rfl) (funext fun X => ?_)
 obtain ⟨hwX, hψ⟩ := heX X w hw (Metric.ball_subset_ball (hrX X) hB)
 obtain ⟨_, hyX⟩ := (wgeo_fiber_localization hG c hy (fun h => hw (Subtype.ext h)) hy1).1 X hwX
 dsimp only [wgeo_ambEmbed]; rw [hψ, hyX, wgeo_projEmbed_mk]
private lemma wgb_flat {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) (v : Fin n → ℂ) :
 let W := ⨅ H ∈ A, ⨅ (_ : v ∈ H), H
 v ∈ W ∧ W ∈ intersectionLattice A ∧ (∀ H ∈ A, ¬ W ≤ H → v ∉ H) ∧
  ∀ X ∈ intersectionLattice A, ¬ W ≤ X → v ∉ X := by
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 let dp : DecidablePred fun H : Submodule ℂ (Fin n → ℂ) => v ∈ H := Classical.decPred _
 refine ⟨(Submodule.mem_iInf _).mpr fun _ => (Submodule.mem_iInf _).mpr fun _ =>
   (Submodule.mem_iInf _).mpr id,
  ⟨@Finset.filter _ _ dp A, @Finset.filter_subset _ _ dp A,
   by ext; simp [Submodule.mem_iInf, @Finset.mem_filter _ _ dp]⟩,
  fun H hH hW m => hW (iInf₂_le_of_le H hH (iInf_le_of_le m le_rfl)),
  fun X hX hW m => hW ?_⟩
 rw [wgeo_interLat_eq_biInf hX]
 exact le_iInf₂ fun H hH => le_iInf fun hXH => iInf₂_le_of_le H hH (iInf_le_of_le (hXH m) le_rfl)
private lemma wgb_wonderful_hasDim : ∀ n, 1 ≤ n → ∀ A G : Finset (Submodule ℂ (Fin n → ℂ)),
 IsEssentialArrangement A → IsBuildingSet A G → ∀ c : QuotientCoords G,
  wgeo_hasDim dist (wgeo_ambEmbed c '' wonderfulCompactification A G) (2 * (n - 1)) := by
 intro n; induction n using Nat.strong_induction_on with | h n ih =>
 intro hn A G hA hG c
 let fl : (Fin n → ℂ) → Submodule ℂ (Fin n → ℂ) := fun v => ⨅ H ∈ A, ⨅ (_ : v ∈ H), H
 let SW : Submodule ℂ (Fin n → ℂ) → Set (AmbientProduct G) := fun W =>
  {y ∈ wonderfulCompactification A G |
   ∃ (v : Fin n → ℂ) (hv : v ≠ 0), y.1 = Projectivization.mk ℂ v hv ∧ fl v = W}
 refine wgeo_hasDim_mono
  (T := ⋃ W ∈ {W ∈ intersectionLattice A | W ≠ ⊥}, wgeo_ambEmbed c '' SW W)
  (by rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v, hv, hy1⟩ : ∃ v hv, y.1 = Projectivization.mk ℂ v hv :=
       Projectivization.ind (fun v hv => ⟨v, hv, rfl⟩) y.1
      exact Set.mem_iUnion₂.mpr ⟨fl v, ⟨(wgb_flat A v).2.1, fun hb => hv
       ((Submodule.mem_bot ℂ).mp (hb ▸ (wgb_flat A v).1))⟩, y, ⟨hy, v, hv, hy1, rfl⟩, rfl⟩)
  (wgeo_hasDim_biUnion_finite ((wgeo_interLat_finite A).subset fun _ h => h.1) 0
   (fun _ => by simp) fun W ⟨hWL, hWb⟩ => ?_)
 let r := Module.finrank ℂ W
 have hr : 1 ≤ r := by have := Submodule.nontrivial_iff_ne_bot.mpr hWb; exact Module.finrank_pos
 have hrn : r ≤ n := by simpa [r] using Submodule.finrank_le W
 let eW : W ≃ₗ[ℂ] Fin r → ℂ := (Module.finBasis ℂ W).equivFun
 let bS : Set (Fin r × Fin r → ℂ) := {Q | ∃ (w : W) (hw : w ≠ 0),
  (∀ H ∈ A, ¬ W ≤ H → w.1 ∉ H) ∧ Q = wgeo_projEmbed eW (Projectivization.mk ℂ w hw)}
 have hbd : wgeo_hasDim dist bS (2 * (r - 1)) :=
  wgeo_hasDim_mono (T := Set.range (wgeo_projEmbed (LinearEquiv.refl ℂ (Fin r → ℂ))))
   (fun _ ⟨w, hw, _, hQ⟩ => ⟨Projectivization.mk ℂ (eW w)
    (fun h => hw (eW.injective (by simp [h]))), hQ.symm⟩) (wgeo_proj_hasDim hr)
 have hXo : ∀ X : G, ¬ W ≤ X.1 → ∀ w : W, (∀ H ∈ A, ¬ W ≤ H → w.1 ∉ H) → w.1 ∉ X.1 :=
  fun X hX w hw m => (wgb_flat A w.1).2.2.2 X.1 (hG.1 X.1 X.2).1 (fun h =>
   hX ((le_iInf₂ fun H hH => le_iInf fun hm => by_contra fun hn' => hw H hH hn' hm).trans h)) m
 by_cases hWt : W = ⊤
 · exact wgb_wtop_dim hG c W hWt eW bS
    (fun _ ⟨w, hw, ho, hQ⟩ => ⟨w, hw, fun X =>
     hXo X (fun h => (hG.1 X.1 X.2).2 (top_le_iff.mp (hWt ▸ h))) w ho, hQ⟩) hbd (SW W)
    fun y ⟨hy, v, hv, hy1, hf⟩ =>
     have hm : v ∈ W := hf ▸ (wgb_flat A v).1
     have hw : (⟨v, hm⟩ : W) ≠ 0 := fun h => hv (congr_arg Subtype.val h)
     ⟨hy, ⟨v, hm⟩, hw, ⟨⟨v, hm⟩, hw, hf ▸ (wgb_flat A v).2.2.1, rfl⟩, hy1⟩
 · have hbp := wgeo_building_props hA hG hWL hWt
   let dp : DecidablePred (fun Y : Submodule ℂ (Fin n → ℂ) => Y ∈ minBuildingFactors G W) :=
    Classical.decPred _
   let MF := @Finset.filter _ _ dp G
   have hbs : n - Module.finrank ℂ W = ∑ Y ∈ MF, (n - Module.finrank ℂ Y) := hbp.2.2
   let _ : DecidableEq MF := Classical.typeDecidableEq MF
   have hne : MF.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => hWt
    (Submodule.eq_top_of_finrank_eq
     (by rw [e, Finset.sum_empty] at hbs; rw [Module.finrank_pi, Fintype.card_fin]
         dsimp only [r] at hrn; omega))
   have hZm : ∀ Z : MF, Z.1 ∈ G ∧ Z.1 ∈ minBuildingFactors G W :=
    fun Z => (@Finset.mem_filter _ _ dp _ _).mp Z.2
   let Zg : MF → G := fun Z => ⟨Z.1, (hZm Z).1⟩
   let GZ := fun Z : MF => wgeo_locBuild G (Zg Z).1 (c (Zg Z))
   let cZ : ∀ Z, QuotientCoords (GZ Z) := fun Z => Classical.choice (wgeo_exists_coords (GZ Z))
   have hdZ : ∀ Z : MF, 1 ≤ Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) ∧
     Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) = n - Module.finrank ℂ Z.1 := fun Z =>
    let ⟨h1, h2⟩ := wgeo_codim_pos hG (Zg Z); ⟨h2 ▸ h1, h2⟩
   have hZd : ∀ Z : MF, wgeo_hasDim dist (wgeo_ambEmbed (cZ Z) '' wonderfulCompactification
     (wgeo_locArr A (Zg Z).1 (c (Zg Z))) (GZ Z))
     (2 * (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) - 1)) := fun Z => by
    obtain ⟨hAZ, hGZ⟩ := wgeo_loc_isBuildingSet hA hG (Zg Z).2 (c (Zg Z))
    have hle : n - Module.finrank ℂ Z.1 ≤ n - r := hbs ▸ Finset.single_le_sum
     (f := fun Y : Submodule ℂ (Fin n → ℂ) => n - Module.finrank ℂ Y) (fun _ _ => Nat.zero_le _) Z.2
    exact ih _ (lt_of_le_of_lt ((hdZ Z).2.symm ▸ hle) (Nat.sub_lt hn hr)) (hdZ Z).1 _ _ hAZ hGZ _
   have hsum : ∑ Z : MF, (n - Module.finrank ℂ Z.1) = n - r :=
    (Finset.sum_attach MF fun Y => n - Module.finrank ℂ Y).trans hbs.symm
   have hpL : 2 * (r - 1) +
     ∑ Z : MF, 2 * (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) - 1) ≤ 2 * (n - 1) := by
    obtain ⟨z0, hz0⟩ := hne
    have hcd : 1 ≤ MF.card := Finset.card_pos.mpr ⟨z0, hz0⟩
    have ha : (∑ Z : MF, (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) - 1)) + MF.card = n - r := by
     rw [show MF.card = ∑ _ : MF, (1 : ℕ) by simp, ← Finset.sum_add_distrib, ← hsum]
     exact Finset.sum_congr rfl fun Z _ => by have := hdZ Z; omega
    rw [← Finset.mul_sum]; omega
   refine wgeo_hasDim_mono_nat hpL ?_
   refine wgeo_hasDim_locLip (wgeo_hasDim_prod hbd (wgeo_hasDim_pi _ _ hZd))
    (wgeo_ambEmbed c '' SW W)
    (R := fun QF E => ∃ y ∈ SW W, ∃ (w : W) (hw : w ≠ 0),
     QF.1 = wgeo_projEmbed eW (Projectivization.mk ℂ w hw) ∧
     y.1 = Projectivization.mk ℂ w.1 (fun h => hw (Subtype.ext h)) ∧ E = wgeo_ambEmbed c y ∧
     ∀ Z : MF, ∃ z : AmbientProduct (GZ Z), QF.2 Z = wgeo_ambEmbed (cZ Z) z ∧
      ∀ Y : G, (Zg Z).1 ≤ Y.1 → ∃ (hY : wgeo_locMap (Zg Z).1 (c (Zg Z)) Y.1 ∈ GZ Z)
       (eY : ((Fin n → ℂ) ⧸ Y.1) ≃ₗ[ℂ]
        ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1)) → ℂ) ⧸
         wgeo_locMap (Zg Z).1 (c (Zg Z)) Y.1)),
       (∀ x, eY (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (c (Zg Z) (Submodule.Quotient.mk x))) ∧
       z.2 ⟨_, hY⟩ = Projectivization.map eY.toLinearMap eY.injective (y.2 Y))
    (by rintro _ ⟨y, ⟨hy, v, hv, hy1, hf⟩, rfl⟩
        let w : W := ⟨v, hf ▸ (wgb_flat A v).1⟩
        have hw : w ≠ 0 := fun h => hv (congr_arg Subtype.val h)
        choose z hz hzY using fun Z : MF =>
         (wgeo_fiber_localization hG c hy hv hy1).2.2 (Zg Z) ((hZm Z).2.2.1 w.2)
        exact ⟨(_, fun Z => wgeo_ambEmbed (cZ Z) (z Z)),
         ⟨⟨w, hw, hf ▸ (wgb_flat A v).2.2.1, rfl⟩, fun Z _ => ⟨z Z, hz Z, rfl⟩⟩,
         y, ⟨hy, v, hv, hy1, hf⟩, w, hw, rfl, hy1, rfl, fun Z => ⟨z Z, rfl, hzY Z⟩⟩)
    fun QF ⟨⟨w0, hw0, hwo, hQ1⟩, _⟩ => wgb_mix_lip (fun X : G => W ≤ X.1) _ _ QF hQ1
     (let ⟨ρ, L, ψ, hρ, hL, hl, he⟩ := wgb_bot_lip W eW w0 hw0
      ⟨ρ, L, ψ, hρ, hL, hl, by
       rintro p _ hb ⟨y, _, w, hw, hp1, hy1, rfl, _⟩
       dsimp only [wgeo_ambEmbed]; rw [hp1, he w hw (hp1 ▸ hb), hy1, wgeo_projEmbed_mk]; rfl⟩)
     (fun X hWX => by
      obtain ⟨⟨Zm, hM⟩, hZX, _⟩ := hbp.2.1 X.1 X.2 hWX
      let Z : MF := ⟨Zm, (@Finset.mem_filter _ _ dp _ _).mpr ⟨hM.1, hM⟩⟩
      have hK := wgb_loc_mem c (Zg Z) X hZX
      obtain ⟨L, g, hL, hl, he⟩ := wgb_loc_coord_ext hG c (Zg Z) X hZX (cZ Z ⟨_, hK⟩)
      refine ⟨Z, ⟨_, hK⟩, L, g, hL, hl, ?_⟩
      rintro p _ ⟨y, _, _, _, _, _, rfl, hzA⟩
      obtain ⟨z, hpz, hzY⟩ := hzA Z; obtain ⟨_, eY, heY, hzK⟩ := hzY X hZX
      rw [hpz]; dsimp only [wgeo_ambEmbed]; rw [show z.2 ⟨_, hK⟩ = _ from hzK, he eY heY])
     fun X hX => by
      obtain ⟨ρ, L, ψ, hρ, hL, hl, he⟩ := wgb_quot_lip_helper W eW X.1 (c X) w0 hw0
       (hXo X hX w0 hwo)
      refine ⟨ρ, L, ψ, hρ, hL, hl, ?_⟩
      rintro p _ hb ⟨y, hy, w, hw, hp1, hy1, rfl, _⟩
      obtain ⟨hwX, hψ⟩ := he w hw (hp1 ▸ hb)
      obtain ⟨_, hyX⟩ := (wgeo_fiber_localization hG c hy.1 (fun h => hw (Subtype.ext h))
       hy1).1 X hwX
      dsimp only [wgeo_ambEmbed]; rw [hp1, hψ, hyX, wgeo_projEmbed_mk]
private lemma wgeo_fiber_hasDim {n : ℕ} (hn : 1 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G) (coords : QuotientCoords G)
 {w0 : Fin n → ℂ} (hw0 : w0 ≠ 0) :
 let W0 : Submodule ℂ (Fin n → ℂ) := ⨅ H ∈ A, ⨅ (_ : w0 ∈ H), H
 let MF := @Finset.filter _ (· ∈ minBuildingFactors G W0) (Classical.decPred _) G
 let fib := {y ∈ wonderfulCompactification A G | y.1 = Projectivization.mk ℂ w0 hw0}
 (W0 = ⊤ → wgeo_hasDim dist (wgeo_ambEmbed coords '' fib) 0) ∧
 (W0 ≠ ⊤ → wgeo_hasDim dist (wgeo_ambEmbed coords '' fib)
  (2 * ((n - Module.finrank ℂ W0) - MF.card))) := by
 let _ := hn; intro W0 MF fib
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 have hWL : W0 ∈ intersectionLattice A := by
  let dp : DecidablePred fun H : Submodule ℂ (Fin n → ℂ) => w0 ∈ H := Classical.decPred _
  exact ⟨@Finset.filter _ _ dp A, @Finset.filter_subset _ _ dp A,
   by ext; simp [W0, Submodule.mem_iInf, @Finset.mem_filter _ _ dp]⟩
 have hwW : w0 ∈ W0 := (Submodule.mem_iInf _).mpr fun _ =>
  (Submodule.mem_iInf _).mpr fun _ => (Submodule.mem_iInf _).mpr id
 have hXo : ∀ X : G, ¬ W0 ≤ X.1 → w0 ∉ X.1 := fun X hX m => hX (by
  rw [wgeo_interLat_eq_biInf (hG.1 X.1 X.2).1]
  exact le_iInf₂ fun H hH => le_iInf fun hXH => iInf₂_le_of_le H hH (iInf_le_of_le (hXH m) le_rfl))
 refine ⟨fun ht => ?_, fun hnt => ?_⟩
 · have hu : wgeo_inUbl G w0 := ⟨hw0, fun X hX _ =>
    hXo ⟨X, hX⟩ fun h => (hG.1 X hX).2 (top_le_iff.mp (ht ▸ h))⟩
   exact wgeo_hasDim_mono (T := {wgeo_ambEmbed coords (wgeo_sectionVec hG w0 hu)})
    (by rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
        exact Set.mem_singleton_iff.mpr (congr_arg _ (wgeo_sectionVec_unique hG hy hu hy1)))
    (wgeo_hasDim_point (fun _ => by simp) _)
 · have hbp := wgeo_building_props hA hG hWL hnt
   let _ : DecidableEq MF := Classical.typeDecidableEq MF
   have hZm : ∀ Z : MF, Z.1 ∈ G ∧ Z.1 ∈ minBuildingFactors G W0 :=
    fun Z => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp Z.2
   let Zg : MF → G := fun Z => ⟨Z.1, (hZm Z).1⟩
   let GZ := fun Z : MF => wgeo_locBuild G (Zg Z).1 (coords (Zg Z))
   let cZ : ∀ Z, QuotientCoords (GZ Z) := fun Z => Classical.choice (wgeo_exists_coords (GZ Z))
   have hZd : ∀ Z : MF, wgeo_hasDim dist (wgeo_ambEmbed (cZ Z) '' wonderfulCompactification
     (wgeo_locArr A (Zg Z).1 (coords (Zg Z))) (GZ Z))
     (2 * (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) - 1)) := fun Z =>
    let ⟨hAZ, hGZ⟩ := wgeo_loc_isBuildingSet hA hG (Zg Z).2 (coords (Zg Z))
    wgb_wonderful_hasDim _ ((wgeo_codim_pos hG (Zg Z)).2 ▸ (wgeo_codim_pos hG (Zg Z)).1) _ _
     hAZ hGZ _
   have hde : (∑ Z : MF, 2 * (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) - 1)) =
     2 * ((n - Module.finrank ℂ W0) - MF.card) := by
    have ha : (∑ Z : MF, (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1) - 1)) + MF.card =
      n - Module.finrank ℂ W0 := by
     rw [show MF.card = ∑ _ : MF, (1 : ℕ) by simp, ← Finset.sum_add_distrib, hbp.2.2,
      ← Finset.sum_attach MF]
     exact Finset.sum_congr rfl fun Z _ => by
      obtain ⟨h1, h2⟩ := wgeo_codim_pos hG (Zg Z); rw [h2]; dsimp only [Zg] at h1 ⊢; omega
    rw [← Finset.mul_sum]; omega
   rw [← hde]; obtain ⟨f, C, hC, hf, hcov⟩ := wgeo_hasDim_pi _ _ hZd
   have hXm : ∀ X : G, W0 ≤ X.1 → ∃ (Z : MF) (_ : (Zg Z).1 ≤ X.1)
     (hK : wgeo_locMap (Zg Z).1 (coords (Zg Z)) X.1 ∈ GZ Z) (L : ℝ) (g : _ → _),
     0 ≤ L ∧ (∀ a b, dist (g a) (g b) ≤ L * dist a b) ∧
     ∀ (eY : ((Fin n → ℂ) ⧸ X.1) ≃ₗ[ℂ]
       ((Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ (Zg Z).1)) → ℂ) ⧸
        wgeo_locMap (Zg Z).1 (coords (Zg Z)) X.1)),
      (∀ x, eY (Submodule.Quotient.mk x) =
       Submodule.Quotient.mk (coords (Zg Z) (Submodule.Quotient.mk x))) →
      ∀ p, g (wgeo_projEmbed (cZ Z ⟨_, hK⟩) (Projectivization.map eY.toLinearMap eY.injective p)) =
       wgeo_projEmbed (coords X) p := fun X hWX => by
    obtain ⟨⟨Zm, hM⟩, hZX, _⟩ := hbp.2.1 X.1 X.2 hWX
    let Z : MF := ⟨Zm, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hM.1, hM⟩⟩
    have hK := wgb_loc_mem coords (Zg Z) X hZX
    obtain ⟨L, g, hL, hl, he⟩ := wgb_loc_coord_ext hG coords (Zg Z) X hZX (cZ Z ⟨_, hK⟩)
    exact ⟨Z, hZX, hK, L, g, hL, hl, he⟩
   let _ : ∀ X : G, Decidable (W0 ≤ X.1) := fun _ => Classical.dec _
   choose Zi hZXi hKi Li gi hLi hli hei using hXm
   let LX : G → ℝ := fun X => if h : W0 ≤ X.1 then Li X h else 0
   have hLX : ∀ X, 0 ≤ LX X := fun X => by
    dsimp only [LX]; split_ifs with h; exacts [hLi X h, le_rfl]
   let Lt : ℝ := ∑ X, LX X
   have hLt : 0 ≤ Lt := Finset.sum_nonneg fun X _ => hLX X
   refine ⟨fun k x => (wgeo_vecProj w0, fun X => if h : W0 ≤ X.1 then
     gi X h ((f k x (Zi X h)).2 ⟨_, hKi X h⟩)
     else wgeo_vecProj (coords X (Submodule.Quotient.mk w0))),
    fun k => Lt * C k, fun k => mul_nonneg hLt (hC k), fun k x hx y hy => ?_, ?_⟩
   · have h0 : 0 ≤ Lt * C k * dist x y := mul_nonneg (mul_nonneg hLt (hC k)) dist_nonneg
     refine max_le (by simpa using h0) ((dist_pi_le_iff h0).mpr fun X => ?_)
     dsimp only; split_ifs with h
     · refine ((hli X h _ _).trans (mul_le_mul_of_nonneg_left
        ((((dist_le_pi_dist (f k x (Zi X h)).2 (f k y (Zi X h)).2 _).trans (le_max_right _ _)).trans
         (dist_le_pi_dist (f k x) (f k y) (Zi X h))).trans (hf k x hx y hy)) (hLi X h))).trans ?_
       rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
        ((show LX X = Li X h from dif_pos h) ▸ Finset.single_le_sum (f := LX) (fun Y _ => hLX Y)
         (Finset.mem_univ X)) (mul_nonneg (hC k) dist_nonneg)
     · simpa using h0
   · rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
     choose z hz hzY using fun Z : MF =>
      (wgeo_fiber_localization hG coords hy hw0 hy1).2.2 (Zg Z) ((hZm Z).2.2.1 hwW)
     obtain ⟨k, x, hx, hfx⟩ := Set.mem_iUnion.mp (hcov fun Z _ => ⟨z Z, hz Z, rfl⟩)
     refine Set.mem_iUnion.mpr ⟨k, x, hx, Prod.ext
      (by dsimp only [wgeo_ambEmbed]; rw [hy1, wgeo_projEmbed_mk]; rfl) (funext fun X => ?_)⟩
     dsimp only; rw [hfx]; split_ifs with h
     · obtain ⟨hY, eY, heY, hzK⟩ := hzY (Zi X h) X (hZXi X h)
       change gi X h (wgeo_projEmbed (cZ (Zi X h) ⟨_, hKi X h⟩) ((z (Zi X h)).2 ⟨_, hY⟩)) = _
       rw [hzK, hei X h eY heY]; rfl
     · obtain ⟨_, hyX⟩ := (wgeo_fiber_localization hG coords hy hw0 hy1).1 X (hXo X h)
       dsimp only [wgeo_ambEmbed]; rw [hyX, wgeo_projEmbed_mk]
private lemma wgb_avoid {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) (w u : Fin n → ℂ)
 (hu : ∀ H ∈ A, u ∉ H) :
 Filter.Tendsto (fun k : ℕ => w + ((1 : ℂ) / ((k : ℂ) + 1)) • u) Filter.atTop (nhds w) ∧
  ∀ᶠ k : ℕ in Filter.atTop, ∀ H ∈ A, w + ((1 : ℂ) / ((k : ℂ) + 1)) • u ∉ H := by
 refine ⟨by
  simpa using tendsto_const_nhds.add
   ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const u), ?_⟩
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 suffices ∀ H ∈ A, ∀ᶠ k : ℕ in Filter.atTop, w + ((1 : ℂ) / ((k : ℂ) + 1)) • u ∉ H from
  A.induction_on (by simp) (fun _ _ _ ih h =>
   ((h _ (Finset.mem_insert_self _ _)).and (ih fun _ m => h _ (Finset.mem_insert_of_mem m))).mono
    fun _ hk _ m => (Finset.mem_insert.mp m).elim (· ▸ hk.1) (hk.2 _)) this
 intro H hH; refine Filter.eventually_atTop.mpr ?_
 by_cases hk : ∃ k : ℕ, w + ((1 : ℂ) / ((k : ℂ) + 1)) • u ∈ H
 · obtain ⟨k1, h1⟩ := hk
   refine ⟨k1 + 1, fun k2 hle h2 => hu H hH ?_⟩
   let c : ℂ := 1 / ((k1 : ℂ) + 1) - 1 / ((k2 : ℂ) + 1)
   have hc : c ≠ 0 := sub_ne_zero.mpr fun e => (show k1 ≠ k2 by omega) (Nat.cast_injective
    (add_right_cancel (by simpa only [one_div, inv_inj] using e)))
   have hd : c • u ∈ H := by
    simpa only [c, sub_smul, add_sub_add_left_eq_sub] using H.sub_mem h1 h2
   have hm := H.smul_mem c⁻¹ hd; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm
 · exact ⟨0, fun k _ m => hk ⟨k, m⟩⟩
private lemma wgb_mk_ne {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hG : IsBuildingSet A G) {x : Fin n → ℂ} (hx : ∀ H ∈ A, x ∉ H) (Y : G) :
 (Submodule.Quotient.mk x : (Fin n → ℂ) ⧸ Y.1) ≠ 0 := fun h0 => by
 obtain ⟨S, hSA, hYS⟩ := (hG.1 Y.1 Y.2).1
 obtain ⟨H, hHS⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
  (hG.1 Y.1 Y.2).2 (by simpa [e] using hYS)
 have m := (Submodule.Quotient.mk_eq_zero _).mp h0; rw [hYS] at m
 exact hx H (hSA hHS) ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp m H) hHS)
private lemma wgb_out_arr {n : ℕ} {A : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) : ∃ z, ∀ H ∈ A, z ∉ H := by
 obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr
  (wgeo_not_union_subspaces (fun H : A => H.1) fun H => wgeo_hyperplane_ne_top hA H.2)
 exact ⟨z, fun H hH m => hz (Set.mem_iUnion.mpr ⟨⟨H, hH⟩, m⟩)⟩
private lemma wgeo_fiber_proj_surj {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G) (X : G)
 {v0 : Fin n → ℂ} (hv0 : v0 ≠ 0) (hv0X : v0 ∈ X.1) :
 ∀ q : Projectivization ℂ ((Fin n → ℂ) ⧸ X.1), ∃ y ∈ wonderfulCompactification A G,
   y.1 = Projectivization.mk ℂ v0 hv0 ∧ y.2 X = q := by
 obtain ⟨c⟩ := wgeo_exists_coords G
 let _ : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) := (wgeo_projBox _).t
 let _ : ∀ Y : G, TopologicalSpace (Projectivization ℂ ((Fin n → ℂ) ⧸ Y.1)) :=
  fun _ => (wgeo_projBox _).t
 let _ : TopologicalSpace (AmbientProduct G) := (wgeo_ambBox G).t
 obtain ⟨hcE, hinj, hcp, ht2⟩ := wgeo_amb_isClosedMap c
 have : T2Space (Projectivization ℂ (Fin n → ℂ)) :=
  wgeo_proj_t2 (LinearEquiv.refl ℂ _) continuous_id
 have hXc : Continuous (c X) := (Submodule.isQuotientMap_mkQ X.1).continuous_iff.mpr
  ((c X).toLinearMap.comp X.1.mkQ).continuous_of_finiteDimensional
 have : T2Space (Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)) := wgeo_proj_t2 (c X) hXc
 let img := (fun y : AmbientProduct G => y.2 X) ''
  {y ∈ wonderfulCompactification A G | y.1 = Projectivization.mk ℂ v0 hv0}
 have hcl : IsClosed img := ((IsCompact.of_isClosed_subset
  (@isCompact_univ _ (wgeo_ambBox G).t hcp)
  (isClosed_closure.inter (isClosed_singleton.preimage continuous_fst))
  (Set.subset_univ _)).image ((continuous_apply X).comp continuous_snd)).isClosed
 have hgd : ∀ u, (∀ H ∈ A, u ∉ H) → ∀ hq : (Submodule.Quotient.mk u : (Fin n → ℂ) ⧸ X.1) ≠ 0,
   Projectivization.mk ℂ (Submodule.Quotient.mk u) hq ∈ img := fun u hu hq => by
  obtain ⟨ht, hA'⟩ := wgb_avoid A v0 u hu
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
   (hA'.and (ht.eventually (isOpen_compl_singleton.mem_nhds hv0)))
  let pts : ℕ → AmbientProduct G := fun k =>
   (Projectivization.mk ℂ _ (hK (k + K) (Nat.le_add_left K k)).2,
    fun Y => Projectivization.mk ℂ _ (wgb_mk_ne hG (hK (k + K) (Nat.le_add_left K k)).1 Y))
  obtain ⟨_, ⟨y, rfl⟩, φ, hφ, hlE⟩ := (isCompact_range hcE).tendsto_subseq fun k => ⟨pts k, rfl⟩
  have hl : Filter.Tendsto (pts ∘ φ) Filter.atTop (nhds y) :=
   (hcE.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.mpr hlE
  refine ⟨y, ⟨mem_closure_of_tendsto hl (Filter.Eventually.of_forall fun k =>
    ⟨_, _, (hK _ (Nat.le_add_left K _)).1, _, rfl⟩),
   tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hl)
    (continuous_quot_mk.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr
     ((ht.comp (Filter.tendsto_add_atTop_nat K)).comp hφ.tendsto_atTop)))⟩,
   tendsto_nhds_unique (((continuous_apply X).comp continuous_snd).continuousAt.tendsto.comp hl)
    (tendsto_const_nhds.congr fun k => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ hq).mpr
     ⟨(Units.mk0 (((φ k + K : ℕ) : ℂ) + 1) (Nat.cast_add_one_ne_zero _))⁻¹, by
      simp [Units.smul_def, one_div, (Submodule.Quotient.mk_eq_zero _).mpr hv0X]⟩).symm)⟩
 intro q; induction q using Projectivization.ind with | h w hw =>
 obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
 obtain ⟨z, hz⟩ := wgb_out_arr hA
 obtain ⟨ht, hA'⟩ := wgb_avoid A u z hz
 let us : ℕ → Fin n → ℂ := fun k => u + ((1 : ℂ) / ((k : ℂ) + 1)) • z
 have hqt : Filter.Tendsto (fun k => (Submodule.Quotient.mk (us k) : (Fin n → ℂ) ⧸ X.1))
   Filter.atTop (nhds (Submodule.Quotient.mk u)) := continuous_quot_mk.continuousAt.tendsto.comp ht
 obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hA'.and
  ((hXc.continuousAt.tendsto.comp hqt).eventually
   (isOpen_compl_singleton.mem_nhds (fun h => hw ((c X).injective (h.trans (map_zero _).symm))))))
 have hqk : ∀ k, (Submodule.Quotient.mk (us (k + K)) : (Fin n → ℂ) ⧸ X.1) ≠ 0 := fun k h0 =>
  (hK (k + K) (Nat.le_add_left K k)).2
   (by change c X (Submodule.Quotient.mk _) = 0; rw [h0, map_zero])
 have hp : Filter.Tendsto
   (fun k => Projectivization.mk ℂ (Submodule.Quotient.mk (us (k + K))) (hqk k)) Filter.atTop
   (nhds (Projectivization.mk ℂ (Submodule.Quotient.mk u) hw)) :=
  continuous_quot_mk.continuousAt.tendsto.comp
   (tendsto_subtype_rng.mpr (hqt.comp (Filter.tendsto_add_atTop_nat K)))
 obtain ⟨y, ⟨hy, hy1⟩, hyX⟩ := hcl.mem_of_tendsto hp
  (Filter.Eventually.of_forall fun k => hgd _ (hK (k + K) (Nat.le_add_left K k)).1 (hqk k))
 exact ⟨y, hy, hy1, hyX⟩
private lemma wgb_evalChart_scale {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 (c : QuotientCoords G) {P : MvPolynomial (ChartVar d n G) ℂ} {d0 : ℕ} {dG : G → ℕ}
 (hP : IsMultiHomog P d0 dG) (t : Fin d → ℂˣ) (c0 : ℂ) (cG : G → ℂ)
 (v : Fin n → ℂ) (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) :
 evalChart c t (c0 • v) (fun X => cG X • w X) P =
  c0 ^ d0 * (∏ X : G, cG X ^ dG X) * evalChart c t v w P := by
 let _ : Fintype G := G.fintypeCoeSort
 let _ : Fintype (ChartVar d n G) :=
  @instFintypeSum (Fin d) _ _ (@instFintypeSum (Fin n) _ _ Sigma.instFintype)
 simp only [evalChart, MvPolynomial.eval_eq', Finset.mul_sum]
 refine Finset.sum_congr rfl fun m hm => ?_
 obtain ⟨h0, hX⟩ := hP m hm
 have sp : ∀ f : ChartVar d n G → ℂ, ∏ u, f u ^ m u = (∏ j, f (Sum.inl j) ^ m (Sum.inl j)) *
   (∏ i, f (Sum.inr (Sum.inl i)) ^ m (Sum.inr (Sum.inl i))) *
   ∏ X, ∏ k, f (Sum.inr (Sum.inr ⟨X, k⟩)) ^ m (Sum.inr (Sum.inr ⟨X, k⟩)) := fun f => by
  change (∏ u : Fin d ⊕ (Fin n ⊕ Σ X : G, Fin _), f u ^ m u) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma, mul_assoc]
 rw [sp, sp]
 simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_pow,
  Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h0, hX]
 ring
private lemma wgeo_chartNonzero_forall {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 (coords : QuotientCoords G) {Q : MvPolynomial (ChartVar d n G) ℂ} {d0 : ℕ} {dG : G → ℕ}
 (hQ : IsMultiHomog Q d0 dG) {t : Fin d → ℂˣ} {y : AmbientProduct G}
 (hnz : ChartNonzero coords Q t y)
 (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0)
 (hy : y = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X))) :
 evalChart coords t v w Q ≠ 0 := by
 obtain ⟨v1, hv1, w1, hw1, hy1, hQ1⟩ := hnz
 have he := hy1.symm.trans hy
 obtain ⟨c0, hc0⟩ := (Projectivization.mk_eq_mk_iff ℂ v1 v hv1 hv).mp (congr_arg Prod.fst he)
 choose cG hcG using fun X => (Projectivization.mk_eq_mk_iff ℂ (w1 X) (w X) (hw1 X) (hw X)).mp
  (congr_fun (congr_arg Prod.snd he) X)
 rw [show v1 = (c0 : ℂ) • v by rw [← Units.smul_def, hc0],
  show w1 = fun X => (cG X : ℂ) • w X from funext fun X => by rw [← Units.smul_def, hcG X],
  wgb_evalChart_scale coords hQ] at hQ1
 exact right_ne_zero_of_mul hQ1
private lemma wgeo_regular_factor_hasDim {d n m : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hn : 1 ≤ n) {A : Finset (Submodule ℂ (Fin n → ℂ))} (hG : IsBuildingSet A G)
 {Y : Set (AmbientProduct G)} {act : (Fin d → ℂˣ) → Y → Y} {coords : QuotientCoords G}
 (hreg : ∀ (t0 : Fin d → ℂˣ) (y0 : Y) (X : G),
  ∃ (dQ0 : ℕ) (dQG : G → ℕ) (Q : MvPolynomial (ChartVar d n G) ℂ) (d0 : ℕ) (dG : G → ℕ)
   (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar d n G) ℂ),
   IsMultiHomog Q dQ0 dQG ∧ (∀ k, IsMultiHomog (F k) d0 dG) ∧
    ChartNonzero coords Q t0 y0.1 ∧ (∃ k, ChartNonzero coords (F k) t0 y0.1) ∧
    ∀ (t : Fin d → ℂˣ) (y : Y), ChartNonzero coords Q t y.1 →
     RepresentsFactor coords X F t y.1 ((act t y).1.2 X))
 (t0 : Fin d → ℂˣ) (X : G) {S : Set (AmbientProduct G)} (hSY : S ⊆ Y)
 (hSdim : wgeo_hasDim dist (wgeo_ambEmbed coords '' S) m) :
 wgeo_hasDim dist
  {P | ∃ (y : AmbientProduct G) (hy : y ∈ S),
   P = wgeo_projEmbed (coords X) ((act t0 ⟨y, hSY hy⟩).1.2 X)} m := by
 let _ : Nonempty (Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) ×
  Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → ℂ) := ⟨0⟩
 refine wgeo_hasDim_locLip hSdim _ (R := fun E P => ∃ (y : AmbientProduct G) (hy : y ∈ S),
   E = wgeo_ambEmbed coords y ∧ P = wgeo_projEmbed (coords X) ((act t0 ⟨y, hSY hy⟩).1.2 X))
  (fun _ ⟨y, hy, hP⟩ => ⟨_, ⟨y, hy, rfl⟩, y, hy, rfl, hP⟩) fun E ⟨y0, hy0, hE0⟩ => ?_
 obtain ⟨_, _, Q, _, _, F, hQh, hFh, hQ0, ⟨k0, hFk0⟩, hrep⟩ := hreg t0 ⟨y0, hSY hy0⟩ X
 have hcl : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ} (e : V ≃ₗ[ℂ] Fin r → ℂ)
   (p : Projectivization ℂ V), ∃ a : Fin r, 1 / (r : ℝ) ≤ ‖wgeo_projEmbed e p (a, a)‖ :=
  fun e p => Projectivization.ind (fun w hw => by
   obtain ⟨_, u, a, _, _, h1, _, ha, _, hp⟩ :=
    wgb_unit (w := e w) (fun h => hw (e.injective (by simp [h])))
   exact ⟨a, by
    rw [wgeo_projEmbed_mk, hp]
    simp only [wgeo_vecProj, h1, Complex.ofReal_one, div_one, norm_mul,
     RingHomIsometric.norm_map, ← sq]
    exact ha⟩) p
 obtain ⟨a0, ha0⟩ := hcl (LinearEquiv.refl ℂ _) y0.1
 choose aX haX using fun Z : G => hcl (coords Z) (y0.2 Z)
 let _ : Fintype (ChartVar d n G) := Classical.choice (wgeo_ftCV d n G)
 let tv : ((Fin n × Fin n → ℂ) × ∀ Z : G, Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) ×
   Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1)) → ℂ) → ChartVar d n G → ℂ := fun E' u => match u with
  | Sum.inl j => (t0 j : ℂ)
  | Sum.inr (Sum.inl i) => E'.1 (i, a0)
  | Sum.inr (Sum.inr xk) => E'.2 xk.1 (xk.2, aX xk.1)
 have htl : ∀ a b, dist (tv a) (tv b) ≤ dist a b := fun a b =>
  (dist_pi_le_iff dist_nonneg).mpr fun u => by
   rcases u with _ | i | xk
   · simp [tv]
   · exact (dist_le_pi_dist a.1 b.1 (i, a0)).trans (le_max_left _ _)
   · exact ((dist_le_pi_dist (a.2 xk.1) (b.2 xk.1) (xk.2, aX xk.1)).trans
      (dist_le_pi_dist a.2 b.2 xk.1)).trans (le_max_right _ _)
 let mc : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ fun o : Option G =>
  Option.casesOn o (1 / (2 * (n : ℝ)))
   fun Z => 1 / (2 * (Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1) : ℝ))
 have hdp : ∀ Z : G, (0 : ℝ) < Module.finrank ℂ ((Fin n → ℂ) ⧸ Z.1) :=
  fun Z => Nat.cast_pos.mpr ((wgeo_codim_pos hG Z).2 ▸ (wgeo_codim_pos hG Z).1)
 have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
 have hmc : 0 < mc := (Finset.lt_inf'_iff _).mpr fun o _ =>
  Option.casesOn o (by positivity) fun Z => by have := hdp Z; positivity
 have hrep_y : ∀ y : AmbientProduct G, dist (wgeo_ambEmbed coords y) E < mc →
   ∃ (hv : (fun i => (wgeo_ambEmbed coords y).1 (i, a0)) ≠ 0)
    (hw : ∀ Z, (coords Z).symm (fun k => (wgeo_ambEmbed coords y).2 Z (k, aX Z)) ≠ 0),
    y = (Projectivization.mk ℂ _ hv, fun Z => Projectivization.mk ℂ _ (hw Z)) ∧
    ∀ P, evalChart coords t0 (fun i => (wgeo_ambEmbed coords y).1 (i, a0))
     (fun Z => (coords Z).symm (fun k => (wgeo_ambEmbed coords y).2 Z (k, aX Z))) P =
     MvPolynomial.eval (tv (wgeo_ambEmbed coords y)) P := fun y hd => by
  subst hE0
  have hne : ∀ {r : ℕ}, (0 : ℝ) < r → ∀ {z z0 : ℂ}, 1 / (r : ℝ) ≤ ‖z0‖ →
    dist z z0 < 1 / (2 * (r : ℝ)) → z ≠ 0 := by
   intro r hr z z0 h0 h1 hz; rw [hz, dist_zero_left] at h1
   linarith [one_div_pos.mpr (show (0 : ℝ) < 2 * r by positivity),
    show 1 / (r : ℝ) = 2 * (1 / (2 * (r : ℝ))) by field_simp]
  have hv : (fun i => (wgeo_ambEmbed coords y).1 (i, a0)) ≠ 0 := fun h => hne hnp ha0
   (((dist_le_pi_dist (wgeo_ambEmbed coords y).1 (wgeo_ambEmbed coords y0).1 (a0, a0)).trans
    (le_max_left _ _)).trans_lt (hd.trans_le (Finset.inf'_le _ (Finset.mem_univ none))))
   (congr_fun h a0)
  have hw' : ∀ Z, (fun k => (wgeo_ambEmbed coords y).2 Z (k, aX Z)) ≠ 0 := fun Z h =>
   hne (hdp Z) (haX Z) ((((dist_le_pi_dist ((wgeo_ambEmbed coords y).2 Z)
     ((wgeo_ambEmbed coords y0).2 Z) (aX Z, aX Z)).trans
    (dist_le_pi_dist (wgeo_ambEmbed coords y).2 (wgeo_ambEmbed coords y0).2 Z)).trans
    (le_max_right _ _)).trans_lt (hd.trans_le (Finset.inf'_le _ (Finset.mem_univ (some Z)))))
    (congr_fun h (aX Z))
  exact ⟨hv, fun Z h => hw' Z ((coords Z).symm.injective (by simp [h])),
   Prod.ext (wgb_col_mk (LinearEquiv.refl ℂ _) y.1 a0 (fun _ => rfl) hv)
    (funext fun Z => wgb_col_mk (coords Z) (y.2 Z) (aX Z) (fun _ => rfl) (hw' Z)),
   fun P => by
    rw [evalChart]; refine congr_arg (fun f => MvPolynomial.eval f P) (funext fun u => ?_)
    rcases u with _ | _ | _ <;> simp [tv]⟩
 obtain ⟨hv0, hw0, hy0r, hev0⟩ := hrep_y y0 (by simpa [hE0] using hmc)
 have hQn : MvPolynomial.eval (tv E) Q ≠ 0 := by
  rw [← hE0, ← hev0]; exact wgeo_chartNonzero_forall coords hQh hQ0 _ hv0 _ hw0 hy0r
 have hFn : MvPolynomial.eval (tv E) (F k0) ≠ 0 := by
  rw [← hE0, ← hev0]; exact wgeo_chartNonzero_forall coords (hFh k0) hFk0 _ hv0 _ hw0 hy0r
 let Rv : ℝ := ‖tv E‖ + 2
 have hRv : 1 ≤ Rv := by dsimp only [Rv]; linarith [norm_nonneg (tv E)]
 obtain ⟨LQ, hLQ, hQl⟩ := wgb_mvpoly_locLip Q Rv hRv
 choose LF hLF hFl using fun k => wgb_mvpoly_locLip (F k) Rv hRv
 let ε := ‖MvPolynomial.eval (tv E) (F k0)‖ / 2
 have hε : 0 < ε := half_pos (norm_pos_iff.mpr hFn)
 let εQ := ‖MvPolynomial.eval (tv E) Q‖ / 2
 have hεQ : 0 < εQ := half_pos (norm_pos_iff.mpr hQn)
 let Lm : ℝ := 1 + LQ + ∑ k, LF k
 have hLFk : ∀ k, LF k ≤ Lm := fun k => (Finset.single_le_sum (f := LF) (fun j _ => hLF j)
  (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by linarith))
 have hLm : 1 ≤ Lm := le_add_of_le_of_nonneg (by linarith) (Finset.sum_nonneg fun k _ => hLF k)
 have hLmp : 0 < Lm := by linarith
 let ρ := min (min 1 mc) (min (ε / Lm) (εQ / Lm))
 let RF : ℝ := 1 + (∑ k, ‖MvPolynomial.eval (tv E) (F k)‖) + Lm
 have hRF : 1 ≤ RF := by
  dsimp only [RF]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
   norm_nonneg (MvPolynomial.eval (tv E) (F k))]
 obtain ⟨C, hC, hCl⟩ := wgb_vp_lip (d := Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1))
  (sq_pos_of_pos hε) hRF
 have hR0 : ‖tv E‖ ≤ Rv := by dsimp only [Rv]; linarith
 have hbd : ∀ E' ∈ Metric.ball E ρ, ‖tv E'‖ ≤ Rv ∧ MvPolynomial.eval (tv E') Q ≠ 0 ∧
   ε ^ 2 ≤ ∑ k, ‖MvPolynomial.eval (tv E') (F k)‖ ^ 2 ∧
   ∀ k, ‖MvPolynomial.eval (tv E') (F k)‖ ≤ RF := fun E' hB => by
  have hd := Metric.mem_ball.mp hB
  have hd1 : dist (tv E') (tv E) ≤ 1 :=
   (htl E' E).trans (hd.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hn' : ‖tv E'‖ ≤ Rv := by
   have := norm_sub_norm_le (tv E') (tv E); rw [← dist_eq_norm] at this; dsimp only [Rv]; linarith
  have hlt : ∀ {P L η}, L ≤ Lm →
    ‖MvPolynomial.eval (tv E') P - MvPolynomial.eval (tv E) P‖ ≤ L * dist (tv E') (tv E) →
    dist E' E < η / Lm → ‖MvPolynomial.eval (tv E') P - MvPolynomial.eval (tv E) P‖ < η :=
   fun hLL hp hη => (hp.trans (mul_le_mul hLL (htl E' E) dist_nonneg (by linarith))).trans_lt
    ((mul_lt_mul_of_pos_left hη (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith)))
  have hQd := hlt
   (by dsimp only [Lm]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hLF k])
   (hQl _ _ hn' hR0) (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hFd := hlt (hLFk k0) (hFl k0 _ _ hn' hR0)
   (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlo : ε ≤ ‖MvPolynomial.eval (tv E') (F k0)‖ := by
   have := norm_sub_norm_le (MvPolynomial.eval (tv E) (F k0)) (MvPolynomial.eval (tv E') (F k0))
   rw [norm_sub_rev] at this; dsimp only [ε] at hFd ⊢; linarith
  refine ⟨hn', fun h0 => by
    rw [h0, zero_sub, norm_neg] at hQd; dsimp only [εQ] at hQd hεQ; linarith,
   (pow_le_pow_left₀ hε.le hlo 2).trans (Finset.single_le_sum
    (f := fun k => ‖MvPolynomial.eval (tv E') (F k)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k0)), fun k => ?_⟩
  have h1 := (hFl k _ _ hn' hR0).trans ((mul_le_of_le_one_right (hLF k) hd1).trans (hLFk k))
  have h2 := Finset.single_le_sum (f := fun j => ‖MvPolynomial.eval (tv E) (F j)‖)
   (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  dsimp only [RF]
  linarith [norm_sub_norm_le (MvPolynomial.eval (tv E') (F k)) (MvPolynomial.eval (tv E) (F k))]
 refine ⟨ρ, C * Lm, fun E' => wgeo_vecProj fun k => MvPolynomial.eval (tv E') (F k),
  lt_min (lt_min zero_lt_one hmc) (lt_min (div_pos hε hLmp) (div_pos hεQ hLmp)),
  mul_nonneg hC hLmp.le, fun a h1 b h2 => ?_, ?_⟩
 · obtain ⟨n1, _, d1, r1⟩ := hbd a h1; obtain ⟨n2, _, d2, r2⟩ := hbd b h2
   refine ((hCl _ _ d1 d2 r1 r2).trans (mul_le_mul_of_nonneg_left
    ((dist_pi_le_iff (mul_nonneg hLmp.le dist_nonneg)).mpr fun k => ?_) hC)).trans_eq
    (mul_assoc _ _ _).symm
   rw [dist_eq_norm]
   exact (hFl k _ _ n1 n2).trans (mul_le_mul (hLFk k) (htl a b) dist_nonneg hLmp.le)
 · rintro _ _ hB _ ⟨y, hy, rfl, rfl⟩
   obtain ⟨_, hQne, hδF, _⟩ := hbd _ hB
   obtain ⟨hv, hw, hyr, hev⟩ := hrep_y y
    ((Metric.mem_ball.mp hB).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
   have hFne : (coords X).symm (fun k => evalChart coords t0
     (fun i => (wgeo_ambEmbed coords y).1 (i, a0))
     (fun Z => (coords Z).symm (fun j => (wgeo_ambEmbed coords y).2 Z (j, aX Z))) (F k)) ≠ 0 :=
    fun h0 => by
     have : ∀ k, MvPolynomial.eval (tv (wgeo_ambEmbed coords y)) (F k) = 0 := fun k => by
      rw [← hev]; simpa using congr_fun (congr_arg (coords X) h0) k
     simp [this] at hδF; linarith [sq_pos_of_pos hε]
   rw [hrep t0 ⟨y, hSY hy⟩ ⟨_, hv, _, hw, hyr, (hev Q).symm ▸ hQne⟩ _ hv _ hw hyr hFne,
    wgeo_projEmbed_mk, LinearEquiv.apply_symm_apply]
   exact congr_arg wgeo_vecProj (funext fun k => (hev (F k)).symm)
private lemma wgeo_torus_connected (r : ℕ) :
 IsConnected (Set.univ : Set (Fin r → ℂˣ)) := by
 have hc : IsPreconnected {z : ℂ | z ≠ 0} := isPreconnected_of_forall_pair fun z hz w hw => by
  have hpath : ∀ g : ℝ → ℂ, Continuous g → (∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0) →
    g 0 = z → g 1 = w → ∃ s ⊆ {z : ℂ | z ≠ 0}, z ∈ s ∧ w ∈ s ∧ IsPreconnected s :=
   fun g hg hn h0 h1 => ⟨g '' Set.Icc 0 1, fun _ ⟨t, ht, e⟩ => e ▸ hn t ht,
    ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩,
    isPreconnected_Icc.image g hg.continuousOn⟩
  have cr := Complex.continuous_ofReal
  by_cases hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * z + (t : ℝ) * w ≠ 0
  · exact hpath _ (((cr.comp (continuous_const.sub continuous_id')).mul continuous_const).add
     ((cr.comp continuous_id').mul continuous_const)) hs (by simp) (by simp)
  · obtain ⟨t, ⟨ht0, ht1⟩, h0⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t : ℝ) : ℂ) * z + (t : ℝ) * w = 0 := by_contra fun h => hs fun t ht e => h ⟨t, ht, e⟩
    have htp : 0 < t := lt_of_le_of_ne ht0 fun e => hz (by subst e; simpa using h0)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
    let s : ℝ := (1 - t) / t
    have hsp : 0 < s := div_pos (sub_pos.mpr (lt_of_le_of_ne ht1 fun e =>
     hw (by subst e; simpa using h0))) htp
    have hwz : w = -(s : ℂ) * z := mul_left_cancel₀ htc (by
     rw [eq_neg_of_add_eq_zero_right h0]; dsimp only [s]; push_cast; field_simp [htc])
    refine hpath (fun u => (((1 - u : ℝ) : ℂ) + (u : ℝ) * -(s : ℂ) +
      ((u * (1 - u) : ℝ) : ℂ) * Complex.I) * z)
     ((((cr.comp (continuous_const.sub continuous_id')).add
       ((cr.comp continuous_id').mul continuous_const)).add
      ((cr.comp (continuous_id'.mul (continuous_const.sub continuous_id'))).mul
       continuous_const)).mul continuous_const) (fun u _ he => ?_) (by simp) (by simp [hwz])
    have e := (mul_eq_zero.mp he).resolve_right hz
    rcases mul_eq_zero.mp (show u * (1 - u) = 0 by simpa using congr_arg Complex.im e) with
     rfl | h1
    · linarith [show (1 : ℝ) = 0 by simpa using congr_arg Complex.re e]
    · obtain rfl : u = 1 := by linarith
      linarith [show -s = 0 by simpa using congr_arg Complex.re e]
 let f : {z : ℂ // z ≠ 0} → ℂˣ := fun z => Units.mk0 z.1 z.2
 have himg : f '' Set.univ = Set.univ := Set.eq_univ_of_forall fun u =>
  ⟨⟨(u : ℂ), u.ne_zero⟩, trivial, Units.ext rfl⟩
 have : PreconnectedSpace ℂˣ := ⟨himg ▸
  (@Subtype.preconnectedSpace _ _ {z : ℂ | z ≠ 0} hc).isPreconnected_univ.image f
   (Units.continuous_iff.mpr ⟨continuous_subtype_val,
    continuous_subtype_val.inv₀ fun z => z.2⟩).continuousOn⟩
 exact ⟨⟨1, trivial⟩, isPreconnected_univ⟩
private lemma wgeo_pullback_section {r n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hG : IsBuildingSet A G) (coords : QuotientCoords G)
 {P : MvPolynomial (ChartVar r n G) ℂ} {d0 : ℕ} {dG : G → ℕ} (hP : IsMultiHomog P d0 dG) :
 ∃ P' : MvPolynomial (Fin r ⊕ Fin n) ℂ, wgeo_isZHomog P' (d0 + ∑ X ∈ @Finset.filter _
   (fun X : G => 2 ≤ n - Module.finrank ℂ X.1)
   (Classical.decPred _) Finset.univ, dG X) ∧
  ∀ (t : Fin r → ℂˣ) (v : Fin n → ℂ), MvPolynomial.eval (Sum.elim (fun j => (t j : ℂ)) v) P' =
    evalChart coords t v
     (fun X => if 2 ≤ n - Module.finrank ℂ X.1 then Submodule.Quotient.mk v
      else (Module.finBasis ℂ ((Fin n → ℂ) ⧸ X.1))
       ⟨0, (wgeo_codim_pos hG X).2 ▸ (wgeo_codim_pos hG X).1⟩) P := by
 let _ : Fintype G := G.fintypeCoeSort
 let _ : Fintype (ChartVar r n G) :=
  @instFintypeSum (Fin r) _ _ (@instFintypeSum (Fin n) _ _ Sigma.instFintype)
 let b0 : ∀ X : G, (Fin n → ℂ) ⧸ X.1 := fun X => (Module.finBasis ℂ ((Fin n → ℂ) ⧸ X.1))
  ⟨0, (wgeo_codim_pos hG X).2 ▸ (wgeo_codim_pos hG X).1⟩
 let sb : ChartVar r n G → MvPolynomial (Fin r ⊕ Fin n) ℂ := fun u => match u with
  | Sum.inl j => MvPolynomial.X (Sum.inl j)
  | Sum.inr (Sum.inl i) => MvPolynomial.X (Sum.inr i)
  | Sum.inr (Sum.inr xk) => if 2 ≤ n - Module.finrank ℂ xk.1.1 then
    ∑ i, MvPolynomial.C (coords xk.1 (Submodule.Quotient.mk (Pi.single i 1)) xk.2) *
     MvPolynomial.X (Sum.inr i)
   else MvPolynomial.C (coords xk.1 (b0 xk.1) xk.2)
 let wt : ChartVar r n G → ℕ := fun u => match u with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr xk) => if 2 ≤ n - Module.finrank ℂ xk.1.1 then 1 else 0
 have hC : ∀ c, wgeo_isZHomog (MvPolynomial.C c : MvPolynomial (Fin r ⊕ Fin n) ℂ) 0 :=
  fun c m hm => by
   obtain rfl : m = 0 := by_contra fun h =>
    MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm h)])
   simp
 have hM : ∀ {a b : MvPolynomial (Fin r ⊕ Fin n) ℂ} {d1 d2}, wgeo_isZHomog a d1 →
   wgeo_isZHomog b d2 → wgeo_isZHomog (a * b) (d1 + d2) := fun h1 h2 m hm => by
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  simp [Finset.sum_add_distrib, h1 x hx, h2 y hy]
 have hS : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r ⊕ Fin n) ℂ) D,
   (∀ i ∈ s, wgeo_isZHomog (f i) D) → wgeo_isZHomog (∑ i ∈ s, f i) D := fun _ f D =>
  Finset.sum_induction f (fun p => wgeo_isZHomog p D)
   (fun _ _ h1 h2 m hm => (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h1 m) (h2 m))
   (by simp [wgeo_isZHomog])
 have hsb : ∀ u, wgeo_isZHomog (sb u) (wt u) := fun u => by
  rcases u with j | i | xk
  · intro m hm; simp [wgeo_supX hm, wt]
  · intro m hm; simp [wgeo_supX hm, wt, Finsupp.single_apply]
  · dsimp only [sb, wt]; split_ifs
    · refine hS _ _ 1 fun i _ => ?_
      simpa using hM (hC _) fun m hm => by simp [wgeo_supX hm, Finsupp.single_apply]
    · exact hC _
 let _ : DecidableEq (ChartVar r n G) := Classical.typeDecidableEq _
 refine ⟨MvPolynomial.eval₂ MvPolynomial.C sb P, ?_, fun t v => ?_⟩
 · rw [MvPolynomial.eval₂_eq']
   refine hS _ _ _ fun m hm => ?_
   obtain ⟨hm0, hmG⟩ := hP m hm
   have hP' : ∀ s : Finset (ChartVar r n G),
     wgeo_isZHomog (∏ u ∈ s, sb u ^ m u) (∑ u ∈ s, m u * wt u) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hC 1
    | @insert u s hu ih =>
     rw [Finset.prod_insert hu, Finset.sum_insert hu]
     refine hM ?_ ih
     have := hsb u; generalize m u = k
     induction k with
     | zero => simpa using hC 1
     | succ k ik => rw [pow_succ, Nat.succ_mul]; exact hM ik this
   have hde : ∑ u, m u * wt u = d0 + ∑ X ∈ @Finset.filter _
     (fun X : G => 2 ≤ n - Module.finrank ℂ X.1) (Classical.decPred _) Finset.univ, dG X := by
    change (∑ u : Fin r ⊕ (Fin n ⊕ Σ X : G, Fin _), m u * wt u) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [wt, mul_zero, Finset.sum_const_zero, zero_add, mul_one, hm0, add_right_inj]
    rw [@Finset.sum_filter _ _ Finset.univ _ (fun X : G => 2 ≤ n - Module.finrank ℂ X.1)
     (Classical.decPred _)]
    exact Finset.sum_congr rfl fun X _ => by
     by_cases h : 2 ≤ n - Module.finrank ℂ X.1 <;> simp [h, ← hmG X]
   simpa only [zero_add] using hM (hC _) (hde ▸ hP' Finset.univ)
 · rw [evalChart, MvPolynomial.eval_eval₂, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
   refine Finset.sum_congr rfl fun m _ => by
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval_C]
    refine congr_arg _ (Finset.prod_congr rfl fun u _ => congr_arg (· ^ m u) ?_)
    rcases u with _ | _ | xk
    · simp [sb]
    · simp [sb]
    · dsimp only [sb]; split_ifs with h2
      · simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
        conv_rhs => rw [show v = ∑ i, v i • Pi.single i 1 from funext fun a => by
         simp [Pi.single_apply]]
        change _ = coords xk.1 (xk.1.1.mkQ (∑ i, v i • Pi.single i 1)) xk.2
        rw [map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Submodule.mkQ_apply]; rw [mul_comm]
      · simp only [MvPolynomial.eval_C, b0]
private lemma wgeo_proj_fst_surj {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
 (p : Projectivization ℂ (Fin n → ℂ)) :
 ∃ y ∈ wonderfulCompactification A G, y.1 = p := by
 obtain ⟨c⟩ := wgeo_exists_coords G
 let _ : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) := (wgeo_projBox _).t
 let _ : ∀ X : G, TopologicalSpace (Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)) :=
  fun _ => (wgeo_projBox _).t
 let _ : TopologicalSpace (AmbientProduct G) := (wgeo_ambBox G).t
 have hcp := (wgeo_amb_isClosedMap c).2.2.1
 have : T2Space (Projectivization ℂ (Fin n → ℂ)) :=
  wgeo_proj_t2 (LinearEquiv.refl ℂ _) continuous_id
 induction p using Projectivization.ind with | h w hw =>
 obtain ⟨u, hu⟩ := wgb_out_arr hA
 obtain ⟨ht, hA'⟩ := wgb_avoid A w u hu
 obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
  (hA'.and (ht.eventually (isOpen_compl_singleton.mem_nhds hw)))
 have hp : Filter.Tendsto
   (fun k => Projectivization.mk ℂ _ (hK (k + K) (Nat.le_add_left K k)).2) Filter.atTop
   (nhds (Projectivization.mk ℂ w hw)) :=
  continuous_quot_mk.continuousAt.tendsto.comp
   (tendsto_subtype_rng.mpr (ht.comp (Filter.tendsto_add_atTop_nat K)))
 exact ((IsCompact.of_isClosed_subset (@isCompact_univ _ (wgeo_ambBox G).t hcp)
  isClosed_closure (Set.subset_univ _)).image continuous_fst).isClosed.mem_of_tendsto hp
  (Filter.Eventually.of_forall fun k => by
   obtain ⟨ha, hs⟩ := hK (k + K) (Nat.le_add_left K k)
   exact ⟨(Projectivization.mk ℂ _ hs, fun X => Projectivization.mk ℂ _ (wgb_mk_ne hG ha X)),
    subset_closure ⟨_, hs, ha, _, rfl⟩, rfl⟩)
private lemma wgb_vp_contAt {α : Type*} [TopologicalSpace α] {m : ℕ}
 {g : α → Fin m → ℂ} {out : α → Fin m × Fin m → ℂ} {y0 : α} {V : Set α}
 (hVo : IsOpen V) (h0V : y0 ∈ V) (hgc : ∀ j, Continuous fun y => g y j)
 (hgn : ∀ y ∈ V, g y ≠ 0) (heq : ∀ y ∈ V, wgeo_vecProj (g y) = out y) :
 ContinuousAt out y0 := by
 let _ : ∀ y, Decidable (g y ≠ 0) := fun _ => Classical.propDecidable _
 let gs : α → {u : Fin m → ℂ // u ≠ 0} := fun y =>
  if h : g y ≠ 0 then ⟨g y, h⟩ else ⟨g y0, hgn y0 h0V⟩
 have hd : ∀ y (hy : y ∈ V), gs y = ⟨g y, hgn y hy⟩ := fun y hy => dif_pos (hgn y hy)
 have hgs : Filter.Tendsto gs (nhds y0) (nhds (gs y0)) := by
  rw [hd y0 h0V]
  refine tendsto_subtype_rng.mpr (((continuous_pi hgc).continuousAt (x := y0)).congr' ?_)
  exact Filter.eventually_of_mem (hVo.mem_nhds h0V) fun y hy =>
   (congr_arg Subtype.val (hd y hy)).symm
 have hc : Filter.Tendsto (fun y => wgeo_vecProj (gs y).1) (nhds y0)
   (nhds (wgeo_vecProj (gs y0).1)) :=
  Filter.Tendsto.comp wgeo_continuous_vecProj.continuousAt hgs
 rw [hd y0 h0V, heq y0 h0V] at hc
 exact hc.congr' (Filter.eventually_of_mem (hVo.mem_nhds h0V) fun y hy => by
  rw [hd y hy]; exact heq y hy)
private lemma wgeo_regular_continuous {r n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 {Y : Set (AmbientProduct G)} {act : (Fin r → ℂˣ) → Y → Y}
 (hreg : IsRegularTorusMap Y act) (t : Fin r → ℂˣ) :
 @Continuous Y Y (@instTopologicalSpaceSubtype _ Y (wgeo_ambBox G).t)
  (@instTopologicalSpaceSubtype _ Y (wgeo_ambBox G).t) (act t) := by
 obtain ⟨c, hreg⟩ := hreg
 let _ : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) := (wgeo_projBox _).t
 let _ : ∀ X : G, TopologicalSpace (Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)) :=
  fun _ => (wgeo_projBox _).t
 let _ : TopologicalSpace (AmbientProduct G) := (wgeo_ambBox G).t
 obtain ⟨hEc, hinj, hcp, _⟩ := wgeo_amb_isClosedMap c
 have hEy : Continuous fun y : Y => wgeo_ambEmbed c y.1 := hEc.comp continuous_subtype_val
 refine continuous_iff_continuousAt.mpr fun y0 => ?_
 obtain ⟨⟨_, _, Q, _, _, B, hQh, hBh, hQ0, ⟨ib, hBi⟩, hrB⟩, hrX⟩ := hreg t y0
 have hnz : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (e : V ≃ₗ[ℂ] Fin m → ℂ)
   (p : Projectivization ℂ V), ∃ a, wgeo_projEmbed e p (a, a) ≠ 0 := fun e p =>
  Projectivization.ind (fun w hw => by
   have hew : e w ≠ 0 := fun h => hw (e.injective (h.trans (map_zero _).symm))
   obtain ⟨a, ha⟩ := Function.ne_iff.mp hew
   rw [wgeo_projEmbed_mk]
   exact ⟨a, div_ne_zero (mul_ne_zero ha ((map_ne_zero (starRingEnd ℂ)).mpr ha))
    (Complex.ofReal_ne_zero.mpr (wgeo_normSq_pos hew).ne')⟩) p
 obtain ⟨a0, ha0⟩ := hnz (LinearEquiv.refl ℂ _) y0.1.1
 choose aX haX using fun Z : G => hnz (c Z) (y0.1.2 Z)
 let vy : Y → Fin n → ℂ := fun y i => (wgeo_ambEmbed c y.1).1 (i, a0)
 let wy : Y → ∀ Z : G, (Fin n → ℂ) ⧸ Z.1 := fun y Z =>
  (c Z).symm fun k => (wgeo_ambEmbed c y.1).2 Z (k, aX Z)
 let W : Set Y := {y | vy y a0 ≠ 0} ∩
  ⋂ Z : G, {y | (wgeo_ambEmbed c y.1).2 Z (aX Z, aX Z) ≠ 0}
 have hWo : IsOpen W := (isOpen_compl_singleton.preimage
  ((continuous_apply (a0, a0)).comp (continuous_fst.comp hEy))).inter
  (isOpen_iInter_of_finite fun Z => isOpen_compl_singleton.preimage
   ((continuous_apply (aX Z, aX Z)).comp ((continuous_apply Z).comp (continuous_snd.comp hEy))))
 have hy0W : y0 ∈ W := ⟨ha0, Set.mem_iInter.mpr haX⟩
 have hyr : ∀ y ∈ W, ∃ (hv : vy y ≠ 0) (hw : ∀ Z, wy y Z ≠ 0),
   y.1 = (Projectivization.mk ℂ (vy y) hv, fun Z => Projectivization.mk ℂ (wy y Z) (hw Z)) :=
  fun y ⟨h1, h2⟩ =>
   have hv : vy y ≠ 0 := fun h => h1 (congr_fun h a0)
   have hw' : ∀ Z, (fun k => (wgeo_ambEmbed c y.1).2 Z (k, aX Z)) ≠ 0 :=
    fun Z h => Set.mem_iInter.mp h2 Z (congr_fun h (aX Z))
   ⟨hv, fun Z h => hw' Z ((c Z).symm.injective (h.trans (map_zero _).symm)),
    Prod.ext (wgb_col_mk (LinearEquiv.refl ℂ _) y.1.1 a0 (fun _ => rfl) hv)
     (funext fun Z => wgb_col_mk (c Z) (y.1.2 Z) (aX Z) (fun _ => rfl) (hw' Z))⟩
 have hec : ∀ P, Continuous fun y : Y => evalChart c t (vy y) (wy y) P := fun P =>
  (wgeo_contEval P).comp (continuous_pi fun u => by
   rcases u with _ | j | xk
   · exact continuous_const
   · exact (continuous_apply (j, a0)).comp (continuous_fst.comp hEy)
   · simp only [wy, LinearEquiv.apply_symm_apply]
     exact (continuous_apply (xk.2, aX xk.1)).comp
      ((continuous_apply xk.1).comp (continuous_snd.comp hEy)))
 have hfac : ∀ {m : ℕ} {dQ0 dQG d0 dG} (P : MvPolynomial (ChartVar r n G) ℂ)
   (F : Fin m → MvPolynomial (ChartVar r n G) ℂ) (k : Fin m) (out : Y → Fin m × Fin m → ℂ),
   IsMultiHomog P dQ0 dQG → IsMultiHomog (F k) d0 dG →
   ChartNonzero c P t y0.1 → ChartNonzero c (F k) t y0.1 →
   (∀ y (hv : vy y ≠ 0) (hw : ∀ Z, wy y Z ≠ 0),
    y.1 = (Projectivization.mk ℂ (vy y) hv, fun Z => Projectivization.mk ℂ (wy y Z) (hw Z)) →
    ChartNonzero c P t y.1 → (fun j => evalChart c t (vy y) (wy y) (F j)) ≠ 0 →
    wgeo_vecProj (fun j => evalChart c t (vy y) (wy y) (F j)) = out y) →
   ContinuousAt out y0 := fun {m _ _ _ _} P F k out hPh hFh hP0 hF0 heq => by
  let g : Y → Fin m → ℂ := fun y j => evalChart c t (vy y) (wy y) (F j)
  let V : Set Y := W ∩ {y | evalChart c t (vy y) (wy y) P ≠ 0 ∧ g y k ≠ 0}
  have hVo : IsOpen V := hWo.inter ((isOpen_compl_singleton.preimage (hec P)).inter
   (isOpen_compl_singleton.preimage (hec (F k))))
  obtain ⟨hv0, hw0, hr0⟩ := hyr y0 hy0W
  have h0V : y0 ∈ V := ⟨hy0W, wgeo_chartNonzero_forall c hPh hP0 _ hv0 _ hw0 hr0,
   wgeo_chartNonzero_forall c (hFh) hF0 _ hv0 _ hw0 hr0⟩
  exact wgb_vp_contAt hVo h0V (fun j => hec (F j)) (fun y hy h => hy.2.2 (congr_fun h k))
   fun y hy => let ⟨hv, hw, hr⟩ := hyr y hy.1
    heq y hv hw hr ⟨_, hv, _, hw, hr, hy.2.1⟩ fun h => hy.2.2 (congr_fun h k)
 change Filter.Tendsto (act t) (nhds y0) (nhds (act t y0))
 refine tendsto_subtype_rng.mpr ((hEc.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.mpr
  (ContinuousAt.prodMk
   (hfac Q B ib (fun y => (wgeo_ambEmbed c (act t y).1).1) hQh (hBh ib) hQ0 hBi
    fun y hv hw hr hP hF => by
     dsimp only [wgeo_ambEmbed]; rw [hrB t y hP _ hv _ hw hr hF, wgeo_projEmbed_mk]; rfl)
   (continuousAt_pi.mpr fun X => ?_)))
 obtain ⟨_, _, QX, _, _, BX, hQXh, hBXh, hQX0, ⟨kb, hBk⟩, hrBX⟩ := hrX X
 exact hfac QX BX kb (fun y => (wgeo_ambEmbed c (act t y).1).2 X) hQXh (hBXh kb) hQX0 hBk
  fun y hv hw hr hP hF => by
   dsimp only [wgeo_ambEmbed]
   rw [hrBX t y hP _ hv _ hw hr (fun h => hF ((c X).symm.injective (h.trans (map_zero _).symm))),
    wgeo_projEmbed_mk, LinearEquiv.apply_symm_apply]

private lemma wgc_a {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 [TopologicalSpace V] [TopologicalSpace W] {f : V →ₗ[ℂ] W} (hf : Function.Injective f)
 (hc : Continuous f) :
 @Continuous _ _ (wgeo_projBox V).t (wgeo_projBox W).t (Projectivization.map f hf) := by
 let _ := (wgeo_projBox V).t; let _ := (wgeo_projBox W).t
 exact continuous_coinduced_dom.mpr <| continuous_quot_mk.comp <|
  (hc.comp continuous_subtype_val).subtype_mk fun v => (map_ne_zero_iff f hf).mpr v.2
private lemma wgc_b {n} {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
 (hG : IsBuildingSet A G) {S : Set (wonderfulCompactification A G)}
 (hS : @IsClosed _ (@instTopologicalSpaceSubtype _ _ (wgeo_ambBox G).t) S)
 (h : ∀ v (u : wgeo_inUbl G v), ⟨wgeo_sectionVec hG v u, wgeo_sectionVec_mem hA hG u⟩ ∈ S)
 (y : wonderfulCompactification A G) : y ∈ S := by
 let _ := (wgeo_ambBox G).t; by_contra hy
 obtain ⟨U, hU, e⟩ := isOpen_induced_iff.mp hS.isOpen_compl
 obtain ⟨z, zU, c⟩ := mem_closure_iff.mp y.2 U hU (by change y ∈ Sᶜ at hy; rwa [← e] at hy)
 have zY : z ∈ wonderfulCompactification A G := subset_closure c
 have zn : (⟨z, zY⟩ : wonderfulCompactification A G) ∈ Sᶜ := by rwa [← e]
 obtain ⟨v, hv, _, g, ze⟩ := c
 have u : wgeo_inUbl G v := ⟨hv, fun X hX _ m => g ⟨X, hX⟩
  ((Submodule.Quotient.mk_eq_zero _).mpr m)⟩
 have q : (⟨z, zY⟩ : wonderfulCompactification A G) = ⟨_, wgeo_sectionVec_mem hA hG u⟩ :=
  Subtype.ext (wgeo_sectionVec_unique hG zY u (congr_arg Prod.fst ze))
 exact zn (q.symm ▸ h v u)
private lemma wgc_c {n} {X : Submodule ℂ (Fin n → ℂ)} (h : 1 ≤ n - Module.finrank ℂ X) : X ≠ ⊤ :=
 fun e => by rw [e, finrank_top, Module.finrank_fin_fun] at h; omega
private lemma wgc_d {n} (hn : 1 ≤ n) (G : Finset (Submodule ℂ (Fin n → ℂ))) {ι : Type*} [Finite ι]
 (E : ι → Submodule ℂ (Fin n → ℂ)) (hE : ∀ i, E i ≠ ⊤) :
 ∃ v, wgeo_inUbl G v ∧ ∀ i, v ∉ E i := by
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 let B := G.filter fun X : Submodule ℂ _ => 2 ≤ n - Module.finrank ℂ X
 obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr <| wgeo_not_union_subspaces
  (fun u : Option (ι ⊕ B) => u.casesOn ⊥ (Sum.elim E Subtype.val)) fun u => u.casesOn
   (wgc_c (by simpa)) fun s => s.casesOn hE fun X => wgc_c (Nat.one_le_of_lt
    (Finset.mem_filter.mp X.2).2)
 exact ⟨v, ⟨fun h => hv <| Set.mem_iUnion.mpr ⟨none, h⟩, fun X hX h2 m => hv <| Set.mem_iUnion.mpr
  ⟨some (.inr ⟨X, Finset.mem_filter.mpr ⟨hX, h2⟩⟩), m⟩⟩,
  fun i m => hv <| Set.mem_iUnion.mpr ⟨some (.inl i), m⟩⟩
private lemma wgc_e {α : Type*} [TopologicalSpace α] (hc : IsPreconnected (Set.univ : Set α))
 {S T : Set α} (hS : IsClosed S) (hT : IsClosed T) (hu : ∀ x, x ∈ S ∨ x ∈ T)
 (hd : ∀ x, x ∈ S → x ∈ T → False) {a} (ha : a ∈ S) (b) : b ∈ S := by_contra fun hb =>
 let ⟨x, _, p, q⟩ := hc Sᶜ Tᶜ hS.isOpen_compl hT.isOpen_compl
  (fun x _ => (Classical.em (x ∈ S)).elim (.inr ∘ hd x) .inl) ⟨b, trivial, hb⟩ ⟨a, trivial, hd a ha⟩
 (hu x).elim p q
private lemma wgc_f {p : Polynomial ℂ} {f : ℕ → ℂ} (hf : Function.Injective f)
 (hr : ∀ k, p.eval (f k) = 0) : p = 0 := by_contra fun h =>
 (Set.infinite_range_of_injective hf).not_finite <| p.roots.toFinset.finite_toSet.subset
  fun _ ⟨k, e⟩ => e ▸ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr (hr k))
private lemma wgc_g {n} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) {P : Fin n → Prop} {v}
 (hv : v ∈ Submodule.span ℂ (b '' {i | P i})) {j} (hj : ¬P j) : b.repr v j = 0 :=
 Submodule.span_induction (fun _ ⟨i, hi, e⟩ => by
  subst e; simp [b.repr_self, Finsupp.single_eq_of_ne fun h : j = i => hj (h ▸ hi)]) (by simp)
  (fun _ _ _ _ x y => by simp [x, y]) (fun _ _ _ x => by simp [x]) hv
private lemma wgc_h {n k} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (s : Fin n → Fin k) (hs : Function.Surjective s)
 (hX : ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X →
  X ≤ ⨆ a, X ⊓ Submodule.span ℂ (b '' {i | s i = a})) :
 (∀ a, Submodule.span ℂ (b '' {i | s i = a}) ≠ ⊥) ∧
  iSupIndep (fun a => Submodule.span ℂ (b '' {i | s i = a})) ∧
  (⨆ a, Submodule.span ℂ (b '' {i | s i = a})) = ⊤ ∧
  ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X → X = ⨆ a, X ⊓ Submodule.span ℂ (b '' {i | s i = a}) :=
 ⟨fun a h => let ⟨i, e⟩ := hs a; b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸
   Submodule.subset_span ⟨i, e, rfl⟩)),
  iSupIndep_def.mpr fun a => Submodule.disjoint_def.mpr fun v p q => b.repr.injective <|
   Finsupp.ext fun j => by
    rw [map_zero, Finsupp.zero_apply]
    exact if e : s j = a then wgc_g b (P := (s · ≠ a)) (iSup₂_le (fun _ _ => Submodule.span_mono <|
     Set.image_mono fun _ r => show s _ ≠ a by rwa [r]) q) (not_not.mpr e) else wgc_g b p e,
  eq_top_iff.mpr fun v _ => b.sum_repr v ▸ Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem
   (s i) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl, rfl⟩)),
  fun X g h2 => le_antisymm (hX X g h2) (iSup_le fun _ => inf_le_left)⟩
private lemma wgc_i {r n} {G : Finset (Submodule ℂ (Fin n → ℂ))} (c : ℂ) :
 IsMultiHomog (MvPolynomial.C c : MvPolynomial (ChartVar r n G) ℂ) 0 0 := fun _ h => by
 rw [wgeo_supC h]; exact ⟨Finset.sum_const_zero, fun _ => Finset.sum_const_zero⟩
private lemma wgc_j {r n} {G : Finset (Submodule ℂ (Fin n → ℂ))} :
 IsMultiHomog (1 : MvPolynomial (ChartVar r n G) ℂ) 0 0 := fun _ h => by
 rw [wgeo_sup1 h]; exact ⟨Finset.sum_const_zero, fun _ => Finset.sum_const_zero⟩
private lemma wgc_k {r n} {G : Finset (Submodule ℂ (Fin n → ℂ))} {ι : Type*} (s : Finset ι)
 {f : ι → MvPolynomial (ChartVar r n G) ℂ} {d e} (hf : ∀ a ∈ s, IsMultiHomog (f a) d e) :
 IsMultiHomog (∑ a ∈ s, f a) d e := by
 let _ : DecidableEq (ChartVar r n G) := Classical.typeDecidableEq _
 exact fun m h => let ⟨a, ha, q⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h); hf a ha m q
private lemma wgc_l {r n} {G : Finset (Submodule ℂ (Fin n → ℂ))}
 {P Q : MvPolynomial (ChartVar r n G) ℂ} {d e} (hP : IsMultiHomog P 0 0)
 (hQ : IsMultiHomog Q d e) : IsMultiHomog (P * Q) d e := by
 let _ : DecidableEq (ChartVar r n G) := Classical.typeDecidableEq _; intro m h
 obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q h)
 obtain ⟨p, f⟩ := hP a ha; obtain ⟨q, g⟩ := hQ b hb
 exact ⟨Finset.sum_add_distrib.trans (by rw [p, q, zero_add]),
  fun X => Finset.sum_add_distrib.trans (by rw [f X, g X, Pi.zero_apply, zero_add])⟩
private lemma wgc_m {r n} {G : Finset (Submodule ℂ (Fin n → ℂ))} (a : Fin n) :
 IsMultiHomog (MvPolynomial.X (.inr (.inl a)) : MvPolynomial (ChartVar r n G) ℂ) 1 0 := fun _ h =>
 by
 rw [wgeo_supX h]; let _ : DecidableEq (ChartVar r n G) := Classical.typeDecidableEq _
 exact ⟨(Finset.sum_eq_single a (fun _ _ g => Finsupp.single_eq_of_ne fun e =>
  g (Sum.inl.inj (Sum.inr.inj e))) (by simp)).trans Finsupp.single_eq_same,
  fun _ => Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne fun e =>
   Sum.inr_ne_inl (Sum.inr.inj e)⟩
private lemma wgc_n : ∀ {r} {P : MvPolynomial (Fin r) ℂ},
 (∀ t : Fin r → ℂˣ, (∃ m ≥ 1, t ^ m = 1) → MvPolynomial.eval (fun l => (t l : ℂ)) P = 0) → P = 0
 | 0, P, hP => by
  have h := hP Fin.elim0 ⟨1, le_rfl, funext fun i => i.elim0⟩
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0 (fun x _ g => (g (Subsingleton.elim x 0)).elim)
   fun g => by simp [MvPolynomial.notMem_support_iff.mp g]] at h
  ext m; rw [Subsingleton.elim m 0]; simpa using h
 | k + 1, P, hP => (MvPolynomial.finSuccEquiv ℂ k).injective <| by
  rw [map_zero]; refine Polynomial.ext fun d => wgc_n fun t ⟨m, hm, ht⟩ => ?_
  let θ (s : ℕ) : ℝ := 2 * .pi / (s + 3)
  let ω (s : ℕ) := Complex.exp (θ s * .I)
  have hb (s : ℕ) : 0 < (s : ℝ) + 3 := by linarith [s.cast_nonneg (α := ℝ)]
  let p := (MvPolynomial.finSuccEquiv ℂ k P).map (MvPolynomial.eval fun l => (t l : ℂ))
  suffices hp : p = 0 by simpa [p] using congr_arg (·.coeff d) hp
  refine wgc_f (f := ω) (fun a b h => ?_) fun s => ?_
  · have I s : θ s ∈ Set.Icc 0 .pi := ⟨(div_pos Real.two_pi_pos (hb s)).le,
     (div_le_iff₀ (hb s)).mpr (by nlinarith [Real.pi_pos, s.cast_nonneg (α := ℝ)])⟩
    have c := Real.injOn_cos (I a) (I b)
     (by simpa [ω, Complex.exp_mul_I, Complex.cos_ofReal_re] using congr_arg Complex.re h)
    rw [div_eq_div_iff (hb a).ne' (hb b).ne', mul_right_inj' Real.two_pi_pos.ne'] at c
    exact Nat.cast_injective (R := ℝ) (by linarith)
  · rw [← MvPolynomial.eval_eq_eval_mv_eval']
    let u : Fin (k + 1) → ℂˣ := Fin.cons (.mk0 (ω s) (Complex.exp_ne_zero _)) t
    refine (show (Fin.cons (ω s) fun l => (t l : ℂ)) = fun l => (u l : ℂ) from
     funext fun l => Fin.cases rfl (fun _ => rfl) l) ▸
     hP u ⟨m * (s + 3), Nat.mul_pos hm (by omega), funext fun l => Fin.cases (Units.ext ?_) ?_ l⟩
    · change ω s ^ _ = 1; have z : (s : ℂ) + 3 ≠ 0 := by exact_mod_cast (s + 2).succ_ne_zero
      rw [mul_comm, pow_mul, ← Complex.exp_nat_mul,
       show ((s + 3 : ℕ) : ℂ) * ((θ s : ℂ) * .I) = 2 * Real.pi * .I
       by simp only [θ]; push_cast; rw [← mul_assoc, mul_div_cancel₀ _ z],
       Complex.exp_two_pi_mul_I, one_pow]
    · intro j; simpa [u, pow_mul] using congr_arg (· ^ (s + 3)) (congr_fun ht j)
private lemma wgc_o {r n} (hn : 1 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
 {f : (Fin r → ℂˣ) → wonderfulCompactification A G → wonderfulCompactification A G}
 (h1 : ∀ y, f 1 y = y) (hm : ∀ s t y, f (s * t) y = f s (f t y))
 {P : Fin n → Fin n → MvPolynomial (Fin r) ℂ}
 (hi : ∀ t : Fin r → ℂˣ, Function.Injective
  (Matrix.toLin' fun i j => MvPolynomial.eval (fun l => (t l : ℂ)) (P i j)))
 (hd : ∀ t y, (f t y).1.1 = Projectivization.map _ (hi t) y.1.1) :
 ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (u : Fin n → Fin r →₀ ℕ)
  (D : (Fin r → ℂˣ) → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) (hD : ∀ t, Function.Injective (D t)),
  (∀ t j, D t (b j) = (∏ l, (t l : ℂ) ^ u j l) • b j) ∧ (∀ v, D 1 v = v) ∧
  ∀ t y, (f t y).1.1 = Projectivization.map (D t) (hD t) y.1.1 := by
 have : NeZero n := ⟨by omega⟩
 let e (i : Fin n) : Fin n → ℂ := Pi.single i 1
 let ev (t : Fin r → ℂˣ) := MvPolynomial.eval fun l => (t l : ℂ)
 let M t := Matrix.toLin' fun i j => ev t (P i j)
 have sc {p q : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ} (hp : Function.Injective p)
  (hq : Function.Injective q) (ha : ∀ y : wonderfulCompactification A G,
   Projectivization.map p hp y.1.1 = Projectivization.map q hq y.1.1) :
  ∃ c : ℂ, c ≠ 0 ∧ p = c • q := by
  have c0 v (hv : v ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ p v = c • q v := by
   obtain ⟨y, hy, y1⟩ := wgeo_proj_fst_surj hA hG (.mk ℂ v hv)
   obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [y1, Projectivization.map_mk] using ha ⟨y, hy⟩)
   exact ⟨c, c.ne_zero, by rw [← Units.smul_def, hc]⟩
  choose c hc ce using fun i => c0 (e i) fun h =>
   (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congr_fun h i)
  refine ⟨c 0, hc 0, LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
  change p (e i) = c 0 • q (e i); rw [ce i]; by_cases g : i = 0
  · rw [g]
  obtain ⟨d, _, de⟩ := c0 (e 0 + e i) fun h =>
   (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e, g] using congr_fun h i)
  rw [map_add, map_add, ce 0, ce i, smul_add, ← sub_eq_zero] at de
  have v := hq (show q ((c 0 - d) • e 0 + (c i - d) • e i) = q 0 by
   simp only [sub_smul, map_add, map_sub, map_smul, map_zero]; convert de using 1; abel)
  have v0 := sub_eq_zero.mp (by simpa [e, Ne.symm g] using congr_fun v 0)
  have vi := sub_eq_zero.mp (by simpa [e, g] using congr_fun v i); rw [v0, vi]
 have Mm s t := sc (p := M (s * t)) (q := M s ∘ₗ M t) (hi (s * t)) ((hi s).comp (hi t)) fun y =>
  ((hd (s * t) y).symm.trans (by rw [hm, hd, hd])).trans (by
   induction y.1.1 using Projectivization.ind with | h _ _ => simp [M, ev, Projectivization.map_mk])
 obtain ⟨c1, z1, M1⟩ := sc (p := M 1) (q := .id) (hi 1) Function.injective_id fun y =>
  ((hd 1 y).symm.trans (by rw [h1])).trans
   (by induction y.1.1 using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk])
 have dn u : (M u).det ≠ 0 :=
  let g := LinearEquiv.ofBijective (M u) ⟨hi u, LinearMap.injective_iff_surjective.mp (hi u)⟩
  left_ne_zero_of_mul_eq_one (b := g.symm.toLinearMap.det) <| by
   rw [← LinearMap.det_comp, show M u ∘ₗ g.symm.toLinearMap = .id from
    LinearMap.ext g.apply_symm_apply, LinearMap.det_id]
 choose μ μn μe using fun p : (Fin r → ℂˣ) × (Fin r → ℂˣ) =>
  show ∃ z : ℂ, z ^ n = 1 ∧ M p.1 ∘ₗ M p.2 = z • (M p.2 ∘ₗ M p.1) by
   obtain ⟨a, za, ha⟩ := Mm p.1 p.2; obtain ⟨b, _, hb⟩ := Mm p.2 p.1; rw [mul_comm] at hb
   have q : M p.1 ∘ₗ M p.2 = (a⁻¹ * b) • (M p.2 ∘ₗ M p.1) := smul_right_injective _ za
    (by dsimp only; rw [← ha, hb, smul_smul, mul_inv_cancel_left₀ za])
   have dt := congr_arg LinearMap.det q
   simp only [LinearMap.det_comp, LinearMap.det_smul, Module.finrank_fin_fun] at dt
   exact ⟨_, mul_right_cancel₀ (mul_ne_zero (dn p.1) (dn p.2))
    (by simpa [one_mul, mul_comm (M p.2).det] using dt.symm), q⟩
 have Mc a b : Continuous fun t : Fin r → ℂˣ => ev t (P a b) := (wgeo_contEval _).comp
  (continuous_pi fun l => Units.continuous_val.comp (continuous_apply l))
 have fc k : Continuous fun p : (Fin r → ℂˣ) × _ => M p.1 (M p.2 (e 0)) k := by
  change Continuous fun p : _ × _ => ∑ a, ev p.1 (P k a) * ∑ b, ev p.2 (P a b) * e 0 b
  exact continuous_finsetSum _ fun a _ => ((Mc k a).comp continuous_fst).mul <|
   continuous_finsetSum _ fun b _ => ((Mc a b).comp continuous_snd).mul continuous_const
 have μc : Continuous μ := continuous_iff_continuousAt.mpr fun p => by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp fun h : M p.2 (M p.1 (e 0)) = 0 =>
   (one_ne_zero : (1 : ℂ) ≠ 0) <| by
    simpa [e] using congr_fun ((map_eq_zero_iff _ (hi p.1)).mp
     ((map_eq_zero_iff _ (hi p.2)).mp h)) 0
  have d := (fc k).comp continuous_swap
  exact ((fc k).continuousAt.div d.continuousAt hk).congr <| Filter.eventually_of_mem
   ((isOpen_compl_singleton.preimage d).mem_nhds hk) fun x hx =>
    (div_eq_iff hx).mpr (congr_fun (LinearMap.congr_fun (μe x) (e 0)) k)
 have cm s t : M s ∘ₗ M t = M t ∘ₗ M s := by
  have q := (wgeo_torus_connected r).isPreconnected
  have h : μ (s, t) = 1 := wgc_e (S := μ ⁻¹' {1}) (T := μ ⁻¹' ({z | z ^ n = 1} \ {1}))
   (Set.univ_prod_univ ▸ q.prod q) (isClosed_singleton.preimage μc)
   (((Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset.finite_toSet.subset fun z hz =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
     (Polynomial.X_pow_sub_C_ne_zero (by omega) 1)).mpr
     (by simp [show z ^ n = 1 from hz]))).sdiff.isClosed.preimage μc)
   (fun p => (Classical.em (μ p = 1)).imp_right fun g => ⟨μn p, g⟩) (fun _ a b => b.2 a)
   (mul_right_cancel₀ (mul_ne_zero z1 z1) <| by
    simpa [e, M1, mul_assoc] using (congr_fun (LinearMap.congr_fun (μe (1, 1)) (e 0)) 0).symm)
   (s, t)
  simpa [h] using μe (s, t)
 obtain ⟨b, be⟩ := wgeo_comm_diag (fun t : {t : Fin r → ℂˣ // ∃ m ≥ 1, t ^ m = 1} => M t.1)
  (fun s t => cm s.1 t.1) fun ⟨t, m, gm, ht⟩ => by
   have pw k : ∃ c : ℂ, c ≠ 0 ∧ M (t ^ k) = c • M t ^ k := by
    induction k with
    | zero => exact ⟨c1, z1, by simpa [Module.End.one_eq_id] using M1⟩
    | succ k ih =>
     obtain ⟨a, za, ha⟩ := ih; obtain ⟨d, zd, h0⟩ := Mm t (t ^ k)
     exact ⟨d * a, mul_ne_zero zd za,
      by rw [pow_succ', h0, ha, LinearMap.comp_smul, smul_smul, pow_succ', Module.End.mul_eq_comp]⟩
   obtain ⟨d, zd, de⟩ := pw m; rw [ht, M1] at de
   exact ⟨m, d⁻¹ * c1, gm, mul_ne_zero (inv_ne_zero zd) z1, smul_right_injective _ zd
    (by dsimp only; rw [← de, smul_smul, mul_inv_cancel_left₀ zd])⟩
 let N i j := ∑ a, ∑ k, MvPolynomial.C (b.coord i (e a) * b j k) * P a k
 have Ne t i j : ev t (N i j) = b.repr (M t (b j)) i := by
  change _ = b.coord i (M t (b j))
  rw [show M t (b j) = ∑ a, (∑ k, ev t (P a k) * b j k) • e a from
   funext fun _ => by simp [e, Pi.single_apply]; rfl]
  simp only [N, ev, map_sum, map_mul, map_smul, MvPolynomial.eval_C, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
 have Md t j : M t (b j) = ev t (N j j) • b j := by
  conv_lhs => rw [← b.sum_repr (M t (b j))]
  refine (Finset.sum_eq_single j (fun i _ g => ?_) (by simp)).trans (by rw [Ne])
  rw [← Ne, show N i j = 0 from wgc_n fun t ht => by
   obtain ⟨c, hc⟩ := be ⟨t, ht⟩ j; rw [Ne, hc, map_smul, b.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne g, smul_zero], map_zero, zero_smul]
 choose c u _ Nm using fun j => wgeo_nozero_on_torus_is_monomial (P := N j j) fun t h0 =>
  b.ne_zero j (hi t (by rw [Md, h0, zero_smul, map_zero]))
 refine ⟨b, u, fun t => c1⁻¹ • M t, fun t _ _ h => hi t (smul_right_injective _ (inv_ne_zero z1) h),
  fun t j => ?_, fun _ => by simp [M1, smul_smul, inv_mul_cancel₀ z1], fun t y => ?_⟩
 · have hc : c j = c1 := by
    simpa [ev, Nm j, MvPolynomial.eval_monomial, M1, b.repr_self] using Ne 1 j j
   simp only [ev, LinearMap.smul_apply, Md, Nm j, MvPolynomial.eval_monomial, hc, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ z1, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ fun _ _ => pow_zero _]
 · rw [hd]; induction y.1.1 using Projectivization.ind with | h v hv =>
   exact (Projectivization.map_mk _ _ v hv).trans (((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
    ⟨.mk0 c1 z1, by simp [Units.smul_def, smul_smul, mul_inv_cancel₀ z1]; rfl⟩).trans
    (Projectivization.map_mk (c1⁻¹ • M t) _ v hv).symm)
private lemma wgc_p {n d} (hn : 2 ≤ n) {G : Finset (Submodule ℂ (Fin n → ℂ))} {v}
 (hv : wgeo_inUbl G v) {P : MvPolynomial (Fin n) ℂ} (h1 : 1 ≤ d)
 (hh : ∀ m ∈ P.support, ∑ a, m a = d - 1)
 (hz : ∀ u, wgeo_inUbl G u → MvPolynomial.eval u P ≠ 0) : d = 1 := by_contra fun ne => by
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 let B := G.filter fun X : Submodule ℂ _ => 2 ≤ n - Module.finrank ℂ X
 have sp (X : Submodule ℂ (Fin n → ℂ)) (h2 : 2 ≤ n - Module.finrank ℂ X) :
  X ⊔ .span ℂ {v} ≠ ⊤ := fun ht => by
  have := X.finrank_sup_add_finrank_inf_eq (.span ℂ {v})
  rw [ht, finrank_top, Module.finrank_fin_fun, finrank_span_singleton hv.1] at this; omega
 obtain ⟨w, hw⟩ := Set.nonempty_compl.mpr <| wgeo_not_union_subspaces
  (fun o : Option B => o.casesOn ⊥ Subtype.val ⊔ .span ℂ {v}) fun o =>
   o.casesOn (sp _ (by simpa)) fun X => sp _ (Finset.mem_filter.mp X.2).2
 have pl (a b : ℂ) (hb : b ≠ 0) : wgeo_inUbl G (a • v + b • w) := by
  have e : w = b⁻¹ • (a • v + b • w) + (-(b⁻¹ * a)) • v := by
   rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, neg_smul,
    add_comm ((b⁻¹ * a) • v), add_neg_cancel_right]
  have sv (c : ℂ) : c • v ∈ Submodule.span ℂ {v} := Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  exact ⟨fun h0 => hw <| Set.mem_iUnion.mpr ⟨none, by
    rw [e, h0, smul_zero, zero_add]; exact Submodule.mem_sup_right (sv _)⟩,
   fun X hX h2 m => hw <| Set.mem_iUnion.mpr ⟨some ⟨X, Finset.mem_filter.mpr ⟨hX, h2⟩⟩,
    e ▸ Submodule.add_mem_sup (X.smul_mem _ m) (sv _)⟩⟩
 let L (x y : Fin n → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun a => .C (x a) + .C (y a) * .X) P
 have le x y s : (L x y).eval s = MvPolynomial.eval (x + s • y) P := by
  simp [L, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq', Polynomial.eval_finsetSum,
   Polynomial.eval_prod, mul_comm s]
 have pn s : (L v w).eval s ≠ 0 := by
  rw [le]; rcases eq_or_ne s 0 with rfl | hs
  · simpa using hz v hv
  · simpa using hz _ (pl 1 s hs)
 have pd := Polynomial.eq_C_of_natDegree_eq_zero <| by_contra fun g =>
  let ⟨s, hs⟩ := Complex.exists_root (f := L v w) (by
   rw [Polynomial.degree_eq_natDegree fun h => pn 0 (by simp [h])]
   exact_mod_cast Nat.pos_of_ne_zero g)
  pn s hs
 have pc (s : ℂ) : MvPolynomial.eval (v + s • w) P = MvPolynomial.eval v P := by
  have h0 := le v w 0; rw [zero_smul, add_zero, pd, Polynomial.eval_C] at h0
  rw [← le, pd, Polynomial.eval_C, h0]
 have hr := wgc_f (p := L w v - .C (MvPolynomial.eval v P) * .X ^ (d - 1))
  (f := fun k : ℕ => (k : ℂ) + 1) (fun _ _ h => Nat.cast_injective (add_right_cancel h)) fun k => by
   have sc (c : ℂ) u : MvPolynomial.eval (c • u) P = c ^ (d - 1) * MvPolynomial.eval u P := by
    simp only [MvPolynomial.eval_eq', Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow,
     Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact Finset.sum_congr rfl fun m hm => by rw [hh m hm]; ring
   simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, le, show w + ((k : ℂ) + 1) • v = ((k : ℂ) + 1) • (v + ((k : ℂ) + 1)⁻¹ • w) by
     rw [smul_add, smul_smul, mul_inv_cancel₀ (k.cast_add_one_ne_zero), one_smul, add_comm],
    sc, pc, mul_comm, sub_self]
 exact hz w (by simpa using pl 0 1 one_ne_zero) <| by
  simpa [le, zero_pow (show d - 1 ≠ 0 by omega)] using
   congr_arg (Polynomial.eval 0) (sub_eq_zero.mp hr)
private lemma wgc_q {r n} (hn : 2 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
 {f : (Fin r → ℂˣ) → wonderfulCompactification A G → wonderfulCompactification A G}
 (h1 : ∀ y, f 1 y = y) (hm : ∀ s t y, f (s * t) y = f s (f t y))
 (hr : IsRegularTorusMap (wonderfulCompactification A G) f) :
 ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (u : Fin n → Fin r →₀ ℕ)
  (D : (Fin r → ℂˣ) → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) (hD : ∀ t, Function.Injective (D t)),
  (∀ t j, D t (b j) = (∏ l, (t l : ℂ) ^ u j l) • b j) ∧ (∀ v, D 1 v = v) ∧
  ∀ t y, (f t y).1.1 = Projectivization.map (D t) (hD t) y.1.1 := by
 obtain ⟨co, rg⟩ := hr; have : NeZero n := ⟨by omega⟩
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 let _ : DecidableEq (MvPolynomial (Fin r ⊕ Fin n) ℂ) := Classical.typeDecidableEq _
 let se (t : Fin r → ℂˣ) (v : Fin n → ℂ) := Sum.elim (fun j => (t j : ℂ)) v
 let ev := MvPolynomial.eval (R := ℂ) (σ := Fin r ⊕ Fin n)
 let sy {v} (h : wgeo_inUbl G v) : wonderfulCompactification A G :=
  ⟨wgeo_sectionVec hG v h, wgeo_sectionVec_mem hA hG h⟩
 obtain ⟨vs, us, _⟩ := wgc_d (by omega) G Empty.elim fun x => x.elim
 have Uo : IsOpen {v | wgeo_inUbl G v} := isOpen_compl_singleton.inter <| by
  let B := G.filter fun X : Submodule ℂ _ => 2 ≤ n - Module.finrank ℂ X
  change IsOpen {v | ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X → v ∉ X}
  convert isOpen_iInter_of_finite fun X : B => X.1.closed_of_finiteDimensional.isOpen_compl using 1
  ext; simp [B]
 have lc t0 v0 (u0 : wgeo_inUbl G v0) : ∃ (D : ℕ) (Q : MvPolynomial (Fin r ⊕ Fin n) ℂ)
  (B : Fin n → _), (∀ i, wgeo_isZHomog (B i) D) ∧ ev (se t0 v0) Q ≠ 0 ∧
  (∃ i, ev (se t0 v0) (B i) ≠ 0) ∧ ∀ t v (u : wgeo_inUbl G v), ev (se t v) Q ≠ 0 →
   ∀ z : (fun i => ev (se t v) (B i)) ≠ 0, (f t (sy u)).1.1 = .mk ℂ _ z := by
  obtain ⟨⟨_, _, Q, _, _, B, qh, bh, q0, ⟨i, bi⟩, rp⟩, _⟩ := rg t0 (sy u0)
  obtain ⟨Q', _, qe⟩ := wgeo_pullback_section hG co qh
  choose B' bh' be using fun j => wgeo_pullback_section hG co (bh j)
  let wO (v : Fin n → ℂ) (X : G) : (Fin n → ℂ) ⧸ X.1 := if 2 ≤ n - Module.finrank ℂ X.1 then
   Submodule.Quotient.mk v else Module.finBasis ℂ _ ⟨0, (wgeo_codim_pos hG X).2 ▸
    (wgeo_codim_pos hG X).1⟩
  have wz v (u : wgeo_inUbl G v) X : wO v X ≠ 0 := by
   dsimp [wO]; split_ifs with h2
   · exact fun h => u.2 X.1 X.2 h2 ((Submodule.Quotient.mk_eq_zero _).mp h)
   · exact (Module.finBasis ℂ _).ne_zero _
  have sc v (u : wgeo_inUbl G v) : wgeo_sectionVec hG v u =
   (.mk ℂ v u.1, fun X => .mk ℂ (wO v X) (wz v u X)) :=
   Prod.ext rfl (funext fun _ => by dsimp [wgeo_sectionVec, wO]; split_ifs <;> rfl)
  refine ⟨_, Q', B', bh', (qe t0 v0).symm ▸ wgeo_chartNonzero_forall co qh q0 v0 u0.1 _
   (wz v0 u0) (sc v0 u0), ⟨i, (be i t0 v0).symm ▸ wgeo_chartNonzero_forall co (bh i) bi v0 u0.1 _
   (wz v0 u0) (sc v0 u0)⟩, fun t v u qn bn => ?_⟩
  have e : (fun j => evalChart co t v (wO v) (B j)) = _ := funext fun j => (be j t v).symm
  rw [rp t (sy u) ⟨v, u.1, _, wz v u, sc v u, by rwa [← qe]⟩ v u.1 _ (wz v u) (sc v u)
   (e.symm ▸ bn)]; congr 1
 obtain ⟨D, Q0, A0, ah, q0, ⟨s, as⟩, r0⟩ := lc 1 vs us
 have an : A0 s ≠ 0 := fun h => as (by simp [ev, h])
 let _ : NormalizationMonoid (MvPolynomial (Fin r ⊕ Fin n) ℂ) := Classical.choice inferInstance
 let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial (Fin r ⊕ Fin n) ℂ)
 let g := Finset.univ.gcd A0
 obtain ⟨F, Fu, Fg⟩ := Finset.univ.extract_gcd A0 ⟨s, Finset.mem_univ s⟩
 have hF i : A0 i = g * F i := Fu i (Finset.mem_univ i)
 have gn : g ≠ 0 := fun h => an (by simp [hF s, h])
 obtain ⟨E, _, gh⟩ := wgeo_zHomog_of_dvd an (ah s) ⟨F s, hF s⟩
 have fn : F s ≠ 0 := fun h => an (by simp [hF s, h])
 have Fh i : wgeo_isZHomog (F i) (D - E) := by
  by_cases z : F i = 0
  · simp [z, wgeo_isZHomog]
  have ai : A0 i ≠ 0 := hF i ▸ mul_ne_zero gn z
  obtain ⟨d, _, ih⟩ := wgeo_zHomog_of_dvd ai (ah i) ⟨g, by rw [hF i, mul_comm]⟩
  obtain ⟨m, km⟩ := MvPolynomial.support_nonempty.mpr ai
  obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ (hF i ▸ km))
  have q := ah i m km; rw [← e] at q
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, gh a ha, ih b hb] at q
  exact (show d = D - E by omega) ▸ ih
 have Fp t0 v0 (u0 : wgeo_inUbl G v0) :
  ∃ z : (fun i => ev (se t0 v0) (F i)) ≠ 0, (f t0 (sy u0)).1.1 = .mk ℂ _ z := by
  obtain ⟨_, Q1, B, _, q1, ⟨k, b1⟩, r1⟩ := lc t0 v0 u0
  have cr i j : F i * B j = F j * B i := by
   let p := Q0 * A0 s * Q1 * B k
   have pn : p ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h => q0 (by simp [ev, h])) an)
    (fun h => q1 (by simp [ev, h]))) (fun h => b1 (by simp [ev, h]))
   let U : Set (Fin r ⊕ Fin n → ℂ) := (⋂ l, {x | x (.inl l) ≠ 0}) ∩
    (fun x a => x (.inr a)) ⁻¹' {v | wgeo_inUbl G v}
   have oU : IsOpen U := (isOpen_iInter_of_finite fun _ => isOpen_compl_singleton.preimage
    (continuous_apply _)).inter (Uo.preimage (continuous_pi fun _ => continuous_apply _))
   refine sub_eq_zero.mp <| wgeo_mvpoly_eq_zero_of_open
    (oU.inter (isOpen_compl_singleton.preimage (wgeo_contEval p)))
    (by_contra fun e => pn <| wgeo_mvpoly_eq_zero_of_open oU
     ⟨Sum.elim (fun _ => 1) vs, Set.mem_iInter.mpr fun _ => one_ne_zero, us⟩ fun x hx =>
      by_contra fun z => e ⟨x, hx, z⟩) fun x ⟨⟨hl, xv⟩, xp⟩ => ?_
   change ev x p ≠ 0 at xp; simp only [p, ev, map_mul, mul_ne_zero_iff] at xp
   let tx : Fin r → ℂˣ := fun l => .mk0 _ (Set.mem_iInter.mp hl l)
   have xe : se tx (x ∘ .inr) = x := funext fun u => by cases u <;> rfl
   have An : (fun a => ev (se tx (x ∘ .inr)) (A0 a)) ≠ 0 := fun h => xp.1.1.2 (xe ▸ congr_fun h s)
   have Bn : (fun a => ev (se tx (x ∘ .inr)) (B a)) ≠ 0 := fun h => xp.2 (xe ▸ congr_fun h k)
   obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ An Bn).mp
    ((r0 tx _ xv (xe.symm ▸ xp.1.1.1) An).symm.trans (r1 tx _ xv (xe.symm ▸ xp.1.2) Bn))
   have ci := congr_fun hc i; have cj := congr_fun hc j
   simp only [ev, xe, Pi.smul_apply, Units.smul_def, smul_eq_mul, hF, map_mul] at ci cj
   exact mul_left_cancel₀ (a := ev x g) (fun h0 => xp.1.1.2 (by simp [ev, hF s, h0]))
    (by simp only [ev, map_sub, map_mul, mul_zero, mul_sub, ← mul_assoc, ← ci, ← cj]; ring)
  obtain ⟨H, hH⟩ : F s ∣ B s := (Finset.dvd_gcd fun j _ => ⟨B j, (cr s j).symm⟩).trans
   ((Finset.gcd_mul_right' Finset.univ F (B s)).dvd.trans (by rw [Fg, one_mul]))
  have BF a : B a = H * F a := mul_left_cancel₀ fn (by rw [cr s a, hH]; ring)
  have Bn : (fun i => ev (se t0 v0) (B i)) ≠ 0 := fun h => b1 (congr_fun h k)
  have Fn : (fun i => ev (se t0 v0) (F i)) ≠ 0 := fun h =>
   b1 (by simp [ev, BF k, show ev (se t0 v0) (F k) = 0 from congr_fun h k])
  exact ⟨Fn, (r1 t0 v0 u0 q1 Bn).trans <| (Projectivization.mk_eq_mk_iff ℂ _ _ Bn Fn).mpr
   ⟨.mk0 (ev (se t0 v0) H) fun h0 => b1 (by simp [ev, BF k, h0]),
    funext fun a => by simp [Units.smul_def, ev, BF a]⟩⟩
 let F1 i : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun _ => 1) MvPolynomial.X) (F i)
 have fe i v : MvPolynomial.eval v (F1 i) = ev (se 1 v) (F i) := by
  rw [MvPolynomial.eval_eval₂, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
  exact Finset.sum_congr rfl fun _ _ => by simp [se, Fintype.prod_sum_type]
 have fc i j : F1 i * .X j = F1 j * .X i := sub_eq_zero.mp <|
  wgeo_mvpoly_eq_zero_of_open Uo ⟨vs, us⟩ fun v hv => by
   obtain ⟨z, e⟩ := Fp 1 v hv; rw [h1] at e
   obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ v _ hv.1 z).mp e
   have ci := congr_fun hc i; have cj := congr_fun hc j
   simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, ← fe] at ci cj
   simp [← ci, ← cj]; ring
 let G0 : MvPolynomial (Fin n) ℂ := ∑ m ∈ (F1 0).support,
  MvPolynomial.monomial (m - .single 0 1) ((F1 0).coeff m)
 have h0 : F1 0 = .X 0 * G0 := by
  rw [mul_comm, Finset.sum_mul]; conv_lhs => rw [MvPolynomial.as_sum (F1 0)]
  refine Finset.sum_congr rfl fun m km => ?_
  have p : 1 ≤ m 0 := Nat.pos_of_ne_zero fun z => MvPolynomial.mem_support_iff.mp km <| by
   let i1 : Fin n := ⟨1, by omega⟩; have c := congr_arg (·.coeff (m + .single i1 1)) (fc 0 i1)
   rwa [MvPolynomial.coeff_mul_X, MvPolynomial.coeff_mul_X', if_neg (by
    simp [z, Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by simp [i1]) : (0 : Fin n) ≠ i1)])] at c
  have q {v : Fin n →₀ ℕ} (h : 1 ≤ v 0) := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  refine MvPolynomial.ext _ _ fun u => ?_; simp only [MvPolynomial.coeff_monomial,
   MvPolynomial.coeff_mul_X', Finsupp.mem_support_iff]; split_ifs with a b c _ d <;> try rfl
  exacts [(c (a ▸ rfl)).elim, by cases a; omega, (a ((q p).symm.trans (d ▸ q (by omega)))).elim]
 have FG j : F1 j = G0 * .X j := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0)
  (by rw [mul_comm, fc j 0, h0]; ring)
 have Gn v (hv : wgeo_inUbl G v) : MvPolynomial.eval v G0 ≠ 0 := fun z =>
  (Fp 1 v hv).1 (funext fun j => by simp [← fe, FG j, z])
 have Gs m (km : m ∈ G0.support) : ∑ a, m a + 1 = D - E := by
  have q : m + .single 0 1 ∈ (F1 0).support := by
   rwa [FG 0, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X,
    ← MvPolynomial.mem_support_iff]
  dsimp only [F1] at q; rw [MvPolynomial.eval₂_eq'] at q
  obtain ⟨m0, k0, k1⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum q)
  rw [show MvPolynomial.C _ * _ = MvPolynomial.monomial (m0.comapDomain .inr
   Sum.inr_injective.injOn) ((F 0).coeff m0) by
   rw [Fintype.prod_sum_type]; simp [MvPolynomial.monomial_eq]] at k1
  simpa [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply] using (congr_arg
   (fun x : Fin n →₀ ℕ => ∑ a, x a) (Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset k1))).trans (Fh 0 m0 k0)
 obtain ⟨m0, k0⟩ := MvPolynomial.support_nonempty.mpr fun h : G0 = 0 => Gn vs us (by simp [h])
 have F1h : ∀ i, wgeo_isZHomog (F i) 1 := wgc_p (d := D - E) hn us (by rw [← Gs m0 k0]; omega)
  (fun m km => by rw [← Gs m km]; omega) Gn ▸ Fh
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ (X : G) := (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 let _ : TopologicalSpace (wonderfulCompactification A G) :=
  @instTopologicalSpaceSubtype _ _ (wgeo_ambBox G).t
 have ac := wgeo_regular_continuous ⟨co, rg⟩
 let M i j : MvPolynomial (Fin r) ℂ := ∑ m ∈ (F i).support.filter (· (.inr j) = 1),
  .monomial (m.comapDomain .inl Sum.inl_injective.injOn) ((F i).coeff m)
 let L (t : Fin r → ℂˣ) := Matrix.toLin' fun i j => MvPolynomial.eval (fun l => (t l : ℂ)) (M i j)
 have Me t v i : L t v i = ev (se t v) (F i) := by
  have un m (km : m ∈ (F i).support) a b (ha : m (.inr a) = 1) (hb : m (.inr b) ≠ 0) : a = b :=
   by_contra fun h => by
    have := (Finset.sum_pair (f := fun c => m (.inr c)) h).symm.trans_le
     (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    rw [F1h i m km] at this; omega
  change ∑ j, _ * v j = ev _ _; rw [MvPolynomial.eval_eq']
  trans ∑ j, ∑ m ∈ (F i).support.filter (· (.inr j) = 1), (F i).coeff m * ∏ u, se t v u ^ m u
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M, map_sum, MvPolynomial.eval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m km => ?_
    obtain ⟨mF, mj⟩ := Finset.mem_filter.mp km
    rw [Fintype.prod_sum_type, Finset.prod_eq_single j (fun a _ ha => by
     rw [by_contra fun h => ha (un m mF j a mj h).symm, pow_zero]) (by simp), mj, pow_one]
    simp [se, mul_assoc]
  · rw [← Finset.sum_biUnion fun a _ b _ h => Finset.disjoint_left.mpr fun m p q =>
     h (un m (Finset.mem_filter.mp p).1 a b (Finset.mem_filter.mp p).2
      ((Finset.mem_filter.mp q).2.symm ▸ one_ne_zero))]
    refine Finset.sum_congr (Finset.ext fun m => ⟨fun h =>
     (Finset.mem_filter.mp (Finset.mem_biUnion.mp h).choose_spec.2).1, fun km => ?_⟩)
     fun _ _ => rfl
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((F1h i m km).symm ▸ one_ne_zero)
    have := Finset.single_le_sum (f := fun c => m (.inr c)) (fun _ _ => Nat.zero_le _)
     (Finset.mem_univ j)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
     ⟨km, by have := F1h i m km; omega⟩⟩
 have Mi t : Function.Injective (L t) := LinearMap.injective_iff_surjective.mpr <|
  LinearMap.range_eq_top.mp <| by_contra fun ne => by
   obtain ⟨w, _, hw⟩ := SetLike.not_le_iff_exists.mp (mt top_unique ne)
   have w0 : w ≠ 0 := fun h => hw (h ▸ Submodule.zero_mem _)
   have pc : IsClosed {p : Projectivization ℂ (Fin n → ℂ) |
    ∀ v hv, p = .mk ℂ v hv → v ∈ LinearMap.range (L t)} := by
    rw [← isOpen_compl_iff]; refine isOpen_coinduced.mpr ?_
    convert (LinearMap.range (L t)).closed_of_finiteDimensional.isOpen_compl.preimage
     continuous_subtype_val using 1
    ext ⟨v, hv⟩; refine ⟨fun h m => h fun u hu e => ?_, fun h a => h (a v hv rfl)⟩
    obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff ℂ u v hu hv).mp e.symm
    exact Submodule.smul_mem _ (c : ℂ) m
   obtain ⟨y, yY, y1⟩ := wgeo_proj_fst_surj hA hG (.mk ℂ w w0)
   exact hw <| wgc_b hA hG
    (S := {z | ∀ v hv, (f t z).1.1 = .mk ℂ v hv → v ∈ LinearMap.range (L t)})
    (pc.preimage (continuous_fst.comp ((@continuous_subtype_val _ (wgeo_ambBox G).t _).comp
     (ac t)))) (fun u hu v hv e => by
      obtain ⟨z, ha⟩ := Fp t u hu
      obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff ℂ v _ hv z).mp (e.symm.trans ha)
      exact Submodule.smul_mem _ (c : ℂ) ⟨u, funext (Me t u)⟩) (f t⁻¹ ⟨y, yY⟩) w w0
    (by rw [← hm, mul_inv_cancel, h1, y1])
 have _ := wgeo_proj_t2 (LinearEquiv.refl ℂ (Fin n → ℂ)) continuous_id
 let hs := @continuous_subtype_val _ (wgeo_ambBox G).t (· ∈ wonderfulCompactification A G)
 exact wgc_o (by omega) hA hG h1 hm Mi fun t => wgc_b hA hG
  (isClosed_eq (continuous_fst.comp (hs.comp (ac t)))
   ((wgc_a (Mi t) (L t).continuous_of_finiteDimensional).comp (continuous_fst.comp hs)))
  fun v hv => (Fp t v hv).2.trans <| by
   change _ = Projectivization.map _ _ (.mk ℂ v hv.1)
   rw [Projectivization.map_mk]; congr 1; exact funext fun i => (Me t v i).symm
private lemma wgc_r : ∀ {r B} {u v : Fin r → ℕ},
 (∀ l, u l < B) → (∀ l, v l < B) → ∑ l, u l * B ^ l.1 = ∑ l, v l * B ^ l.1 → u = v
 | 0, _, _, _, _, _, _ => funext fun i => i.elim0
 | k + 1, B, u, v, hu, hv, e => by
  have q (w : Fin (k + 1) → ℕ) : ∑ l, w l * B ^ l.1 = w 0 + B * ∑ l : Fin k, w l.succ * B ^ l.1 :=
   by simp [Fin.sum_univ_succ, pow_succ', Finset.mul_sum, mul_left_comm]
  rw [q, q] at e
  have h0 : u 0 = v 0 := by
   simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] using
    congr_arg (· % B) e
  exact funext fun l => Fin.cases h0 (congr_fun <| wgc_r (fun l => hu l.succ) (fun l => hv l.succ)
   (Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt (hu 0)) (Nat.add_left_cancel (h0 ▸ e)))) l
private lemma wgc_s {r n} (hn : 1 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
 (ha : HasFaithfulRegularTorusAction (wonderfulCompactification A G) r) :
 HasCompatibleGrading G (r + 1) := by
 obtain ⟨f, h1, hm, fa, rf⟩ := ha
 by_cases n1 : n = 1
 · subst n1; obtain rfl : r = 0 := by_contra fun hr => by
    have s : Subsingleton (wonderfulCompactification A G) := ⟨fun _ _ => Subtype.ext <| Prod.ext
     ((wgeo_proj_subsingleton (by simp)).elim _ _) <| funext fun X =>
      (wgeo_proj_subsingleton (by have := wgeo_codim_pos hG X; omega)).elim _ _⟩
    have := congr_arg Units.val (congr_fun (fa (fun _ => .mk0 2 two_ne_zero) 1 fun _ => s.elim _ _)
     ⟨0, Nat.pos_of_ne_zero hr⟩); norm_num at this
   exact ⟨fun _ => ⊤, fun _ => top_ne_bot, iSupIndep_def.mpr fun i => by simp [Fin.eq_zero i],
    by simp, fun X hX _ => by have := (wgeo_codim_pos hG ⟨X, hX⟩).1; omega⟩
 obtain ⟨b, u, D, Di, Dd, D1, hd⟩ := wgc_q (by omega) hA hG h1 hm rf
 let _ : DecidableEq (Submodule ℂ (Fin n → ℂ)) := Classical.typeDecidableEq _
 let _ : DecidableEq (Fin r →₀ ℕ) := Classical.typeDecidableEq _
 let Y := wonderfulCompactification A G
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ (X : G) := (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 let _ : TopologicalSpace (wonderfulCompactification A G) :=
  @instTopologicalSpaceSubtype _ _ (wgeo_ambBox G).t
 have ac := wgeo_regular_continuous rf; obtain ⟨co, rg⟩ := rf
 have Xi X (hX : X ∈ G) (h2 : 2 ≤ n - Module.finrank ℂ X) t x (hx : x ∈ X) : D t x ∈ X := by
  by_cases xb : X = ⊥
  · subst xb; simp [(Submodule.mem_bot ℂ).mp hx]
  have fr s : Module.finrank ℂ (X.map (D s)) = Module.finrank ℂ X :=
   (LinearEquiv.ofBijective (D s) ⟨Di s, LinearMap.injective_iff_surjective.mp (Di s)⟩
    ).finrank_map_eq X
  have Xp s : X.map (D s) ∈ G := by
   let dp := Classical.decPred fun W : Submodule ℂ (Fin n → ℂ) => ¬X.map (D s) ≤ W
   let B := @Finset.filter _ _ dp (maximalBuildingSet A)
   have := Submodule.nontrivial_iff_ne_bot.mpr xb
   obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr <| wgeo_not_union_subspaces
    (fun o : Option B => o.casesOn (⊥ : Submodule ℂ X) fun W => (W.1.comap (D s)).comap X.subtype)
    fun o => o.casesOn bot_ne_top fun W ht => ((@Finset.mem_filter _ _ dp _ _).mp W.2).2
     fun _ ⟨y, hy, e⟩ =>
     e ▸ Submodule.eq_top_iff'.mp ht ⟨y, hy⟩
   have v0 : v.1 ≠ 0 := fun h => hv <| Set.mem_iUnion.mpr ⟨none, Subtype.ext h⟩
   have w0 : D s v.1 ≠ 0 := fun h => v0 (Di s (by simpa using h))
   let W : Submodule ℂ (Fin n → ℂ) := ⨅ H ∈ A, ⨅ (_ : D s v.1 ∈ H), H
   have WL : W ∈ intersectionLattice A :=
    let d := Classical.decPred fun H : Submodule ℂ (Fin n → ℂ) => D s v.1 ∈ H
    ⟨@Finset.filter _ _ d A, @Finset.filter_subset _ _ d A,
     by ext; simp [W, Submodule.mem_iInf, @Finset.mem_filter _ _ d]⟩
   have fd := wgeo_fiber_hasDim hn hA hG co w0
   let Xg : G := ⟨X, hX⟩
   have dX : Module.finrank ℂ ((Fin n → ℂ) ⧸ X) = n - Module.finrank ℂ X :=
    (wgeo_codim_pos hG Xg).2
   have sj : Set.range (wgeo_projEmbed (co Xg)) ⊆ {P | ∃ (y : AmbientProduct G)
    (hy : y ∈ Y ∧ y.1 = .mk ℂ (D s v.1) w0),
    P = wgeo_projEmbed (co Xg) ((f s⁻¹ ⟨y, hy.1⟩).1.2 Xg)} :=
    fun _ ⟨q, e⟩ => let ⟨y, hy, p1, pX⟩ := wgeo_fiber_proj_surj hA hG Xg v0 v.2 q
    ⟨(f s ⟨y, hy⟩).1, ⟨(f s _).2, by rw [hd, p1, Projectivization.map_mk]⟩, e.symm.trans <| by
     change _ = wgeo_projEmbed (co Xg) ((f s⁻¹ (f s ⟨y, hy⟩)).1.2 Xg)
     rw [← hm, inv_mul_cancel, h1, pX]⟩
   have nd {m} (lt : m < 2 * (n - Module.finrank ℂ X - 1)) dm : False :=
    wgeo_proj_not_hasDim (by rw [dX]; omega) (by rw [dX]; exact lt) (co Xg) <| wgeo_hasDim_mono sj
     (wgeo_regular_factor_hasDim hn hG (fun a z Z => (rg a z).2 Z)
      (S := {y ∈ Y | y.1 = .mk ℂ (D s v.1) w0}) s⁻¹ Xg (fun _ h => h.1) dm)
   have wn : W ≠ ⊤ := fun ht => nd (by omega) (fd.1 ht)
   have Il : X.map (D s) ≤ W := by_contra fun g => let ⟨S, hS, e⟩ := WL
    hv <| Set.mem_iUnion.mpr ⟨some ⟨W, (@Finset.mem_filter _ _ dp _ _).mpr
     ⟨(@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨(@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mpr
       ⟨S, Finset.mem_powerset.mpr hS, e.symm⟩, wn⟩, g⟩⟩, by simp [W]⟩
   have cW := Submodule.finrank_mono Il; rw [fr] at cW
   let dm := Classical.decPred (· ∈ minBuildingFactors G W)
   let M := @Finset.filter _ _ dm G
   have ge : 2 * (n - Module.finrank ℂ X - 1) ≤ 2 * (n - Module.finrank ℂ W - M.card) :=
    by_contra fun g => nd (Nat.lt_of_not_le g) (by convert fd.2 wn using 3)
   have bs : n - Module.finrank ℂ W = ∑ Z ∈ M, (n - Module.finrank ℂ Z) :=
    (wgeo_building_props hA hG WL wn).2.2
   have : 1 ≤ M.card := Finset.card_pos.mpr <| by_contra fun e => wn <| by
    rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.sum_empty] at bs
    have : Module.finrank ℂ W ≤ n := by simpa using W.finrank_le
    exact Submodule.eq_top_of_finrank_eq (by simp; omega)
   obtain ⟨Z, hZ⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
   obtain ⟨ZG, _, WZ, _⟩ := (@Finset.mem_filter _ _ dm _ _).mp (hZ ▸ Finset.mem_singleton_self Z)
   rw [hZ, Finset.sum_singleton] at bs
   have : Module.finrank ℂ Z ≤ n := by simpa using Z.finrank_le
   rwa [Submodule.eq_of_le_of_finrank_eq (Il.trans WZ) (by rw [fr]; omega)]
  have cl (Z : Submodule ℂ (Fin n → ℂ)) : IsClosed {s | X.map (D s) ≤ Z} := by
   rw [show {s | X.map (D s) ≤ Z} = ⋂ y : X, {s | D s y.1 ∈ Z} by ext; simp [SetLike.le_def]]
   refine isClosed_iInter fun y => Z.closed_of_finiteDimensional.preimage ?_
   simp_rw [show ∀ s, D s y.1 = ∑ j, (b.repr y.1 j * ∏ l, (s l : ℂ) ^ u j l) • b j from fun s => by
    conv_lhs => rw [← b.sum_repr y.1, map_sum]; simp [Dd, smul_smul]]
   refine continuous_finsetSum _ fun j _ => ?_
   have p : Continuous fun s : Fin r → ℂˣ => ∏ l, (s l : ℂ) ^ u j l := continuous_finsetProd
    Finset.univ fun l _ => (Units.continuous_val.comp (continuous_apply (i := l))).pow _
   exact ((continuous_const (y := b.repr y.1 j)).mul p).smul continuous_const
  let S := (G.erase X).filter fun Z : Submodule ℂ _ => Module.finrank ℂ Z = Module.finrank ℂ X
  exact wgc_e (T := ⋃ Z ∈ S, {s | X.map (D s) ≤ Z}) (wgeo_torus_connected r).isPreconnected
   (cl X) (S.finite_toSet.isClosed_biUnion fun Z _ => cl Z)
   (fun s => if e : X.map (D s) = X then .inl e.le else .inr <| Set.mem_iUnion₂.mpr
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e, Xp s⟩, fr s⟩, fun _ => id⟩)
   (fun s hs hT => let ⟨Z, hZ, sZ⟩ := Set.mem_iUnion₂.mp hT; let ⟨ze, fZ⟩ := Finset.mem_filter.mp hZ
    Finset.ne_of_mem_erase ze ((Submodule.eq_of_le_of_finrank_eq sZ ((fr s).trans fZ.symm)
     ).symm.trans (Submodule.eq_of_le_of_finrank_eq hs (fr s))))
   (by rintro _ ⟨y, hy, rfl⟩; rwa [D1]) t ⟨x, hx, rfl⟩
 let U := Finset.univ.image u
 have mu j : u j ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ j)
 have Xs X (hX : X ∈ G) (h2 : 2 ≤ n - Module.finrank ℂ X) :
  X ≤ ⨆ w ∈ U, X ⊓ .span ℂ (b '' {j | u j = w}) := fun x hx => by
  let y w := ∑ j ∈ Finset.univ.filter (u · = w), b.repr x j • b j
  have xs : x = ∑ w ∈ U, y w := by
   conv_lhs => rw [← b.sum_repr x]
   exact (Finset.sum_fiberwise_of_maps_to (fun j _ => mu j) _).symm
  let B := Finset.univ.sup (fun p : Fin n × Fin r => u p.1 p.2) + 1
  let ts : Fin r → ℂˣ := fun l => .mk0 ((2 : ℂ) ^ B ^ l.1) (pow_ne_zero _ two_ne_zero)
  let ev (w : Fin r →₀ ℕ) : ℂ := ∏ l, (ts l : ℂ) ^ w l
  have lb w (hw : w ∈ U) l : w l < B := let ⟨j, _, e⟩ := Finset.mem_image.mp hw
   e ▸ Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin n × Fin r => u p.1 p.2)
    (Finset.mem_univ (j, l)))
  have vi a (ha : a ∈ U) c (hc : c ∈ U) (e : ev a = ev c) : a = c := by
   simp only [ev, ts, Units.val_mk0, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm (B ^ _)] at e
   have q : (2 : ℝ) ^ ∑ l, a l * B ^ l.1 = 2 ^ ∑ l, c l * B ^ l.1 := by exact_mod_cast e
   exact Finsupp.ext <| congr_fun <| wgc_r (lb a ha) (lb c hc) <|
    Nat.pow_right_injective (a := 2) le_rfl (by exact_mod_cast q)
  have Dx k w : (D ts ^ k) (y w) = (ev w ^ k) • y w := by
   induction k with
   | zero => simp
   | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ, ← smul_smul]; congr 1
    simp only [y, map_sum, map_smul, Dd, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ h => by rw [(Finset.mem_filter.mp h).2, smul_comm]
  rw [xs]; refine Submodule.sum_mem _ fun w hw => Submodule.mem_iSup_of_mem w <|
   Submodule.mem_iSup_of_mem hw ⟨?_, Submodule.sum_mem _ fun j h => Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨j, (Finset.mem_filter.mp h).2, rfl⟩⟩
  let q : Polynomial ℂ := ∏ z ∈ U.erase w, (.X - .C (ev z))
  have qu : q.eval (ev w) ≠ 0 := by
   rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun z hz => by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun e => (Finset.ne_of_mem_erase hz).symm (vi w hw z (Finset.mem_of_mem_erase hz) e)
  have qm : (Polynomial.aeval (D ts) q) x ∈ X := q.induction_on'
   (fun _ _ a c => by rw [map_add]; exact X.add_mem a c) fun k c => by
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    refine X.smul_mem c ?_; induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ']; exact Xi X hX h2 ts _ ih
  have ae z : (Polynomial.aeval (D ts) q) (y z) = q.eval (ev z) • y z := q.induction_on'
   (fun _ _ a c => by simp [a, c, add_smul]) fun _ _ => by simp [Dx, smul_smul, mul_comm]
  have qe : (Polynomial.aeval (D ts) q) x = q.eval (ev w) • y w := by
   rw [xs, map_sum, Finset.sum_eq_single w (fun z hz g => by
    rw [ae, Polynomial.eval_prod,
     Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨g, hz⟩) (by simp), zero_smul])
    fun h => (h hw).elim, ae]
  simpa [qe, smul_smul, inv_mul_cancel₀ qu] using X.smul_mem (q.eval (ev w))⁻¹ qm
 have cg : r + 1 ≤ U.card := by_contra fun lt => by
  let u0 := u ⟨0, hn⟩; have m0 := mu ⟨0, hn⟩
  let L : (Fin r → ℚ) →ₗ[ℚ] U.erase u0 → ℚ :=
   LinearMap.pi fun w => ∑ l, ((w.1 l : ℚ) - u0 l) • LinearMap.proj l
  obtain ⟨a, aK, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L.ker) fun hb => by
   have p := L.finrank_range_add_finrank_ker
   have q : Module.finrank ℚ (LinearMap.range L) ≤ (U.erase u0).card :=
    (Submodule.finrank_le _).trans (by simp)
   have := Finset.card_pos.mpr ⟨u0, m0⟩; rw [Finset.card_erase_of_mem m0] at q
   rw [hb, finrank_bot, Module.finrank_pi, Fintype.card_fin] at p; omega
  let d : ℕ := ∏ l, (a l).den
  let z l : ℤ := (a l * d).num
  have az l : (z l : ℚ) = a l * d := by
   obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ l)
   have e : a l * d = (((a l).num * k : ℤ) : ℚ) := by
    dsimp [d]; rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; rfl
   dsimp only [z]; rw [e, Rat.num_intCast]
  obtain ⟨l0, z0⟩ := Function.ne_iff.mp a0
  let t : Fin r → ℂˣ := fun l => .mk0 ((2 : ℂ) ^ z l) (zpow_ne_zero _ two_ne_zero)
  let c : ℂ := (2 : ℂ) ^ ∑ l, z l * u0 l
  have Ds : D t = c • .id := b.ext fun j => by
   have ho : ∑ l, z l * (u j l : ℤ) = ∑ l, z l * u0 l := by
    by_cases g : u j = u0
    · rw [g]
    have h0 : ∑ l, a l * ((u j l : ℚ) - u0 l) = 0 := by
     simpa [L, mul_comm (a _)] using congr_fun (LinearMap.mem_ker.mp aK)
      ⟨u j, Finset.mem_erase.mpr ⟨g, mu j⟩⟩
    have hq : ∑ l, (z l : ℚ) * (u j l - u0 l) = 0 := by
     simp_rw [az, mul_right_comm _ (d : ℚ), ← Finset.sum_mul]; exact mul_eq_zero_of_left h0 _
    simpa [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using
     (by exact_mod_cast hq : ∑ l, z l * ((u j l : ℤ) - u0 l) = 0)
   have hp : (∏ l, (t l : ℂ) ^ u j l) = c := by
    simp only [t, Units.val_mk0, ← zpow_natCast, ← zpow_mul, c, ← ho]
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, zpow_add₀ two_ne_zero, ih]
   simpa [hp] using Dd t j
  obtain ⟨_, _, _, _⟩ := wgeo_amb_isClosedMap co
  have te := fa t 1 fun y => (h1 y).symm ▸ wgc_b hA hG (isClosed_eq (ac t) continuous_id)
   (fun v hv => Subtype.ext <| wgeo_sectionVec_unique hG (f t _).2 hv <| by
    rw [hd]; change Projectivization.map _ _ (.mk ℂ v hv.1) = _
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨.mk0 c (zpow_ne_zero _ two_ne_zero), by simp [Ds, Units.smul_def]⟩) y
  have hr : (2 : ℝ) ^ z l0 = 1 := Complex.ofReal_injective
   (by simpa [t] using congr_arg Units.val (congr_fun te l0))
  have hz : z l0 = 0 := by_contra fun g => (lt_or_gt_of_ne g).elim
   (fun p => by linarith [zpow_lt_one_of_neg₀ (a := (2 : ℝ)) one_lt_two p])
   fun p => by linarith [one_lt_zpow₀ (a := (2 : ℝ)) one_lt_two p]
  exact z0 <| (mul_eq_zero.mp (by simpa [hz] using (az l0).symm)).resolve_right <|
   Nat.cast_ne_zero.mpr (show 0 < d from Finset.prod_pos fun l _ => (a l).pos).ne'
 let e : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
 let s (j : Fin n) : Fin (r + 1) := ⟨min (e ⟨u j, mu j⟩).1 r, by omega⟩
 refine ⟨_, wgc_h b s (fun a => ?_) fun X hX h2 => (Xs X hX h2).trans <| iSup₂_le fun w hw =>
  le_iSup_of_le ⟨min (e ⟨w, hw⟩).1 r, by omega⟩ <| inf_le_inf_left X <| Submodule.span_mono <|
   Set.image_mono fun j (q : u j = w) => by dsimp [s]; subst q; rfl⟩
 obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e.symm ⟨a.1, by omega⟩).2
 exact ⟨j, Fin.ext <| by
  dsimp [s]; rw [show e ⟨u j, mu j⟩ = ⟨a.1, by omega⟩ from e.eq_symm_apply.mp (Subtype.ext hj)]
  dsimp; omega⟩
private lemma wgc_t {r n} (hn : 1 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
 (W : Fin (r + 1) → Submodule ℂ (Fin n → ℂ)) (wn : ∀ j, W j ≠ ⊥) (wi : iSupIndep W)
 (wt : ⨆ j, W j = ⊤) (wX : ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X → X = ⨆ j, X ⊓ W j) :
 ∃ (f : (Fin r → ℂˣ) → wonderfulCompactification A G → wonderfulCompactification A G)
  (D : (Fin r → ℂˣ) → (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ),
  (∀ t j, ∀ v ∈ W j, D t v = (if h : j.1 = 0 then (1 : ℂ) else t ⟨j.1 - 1, by omega⟩) • v) ∧
  (∀ y, f 1 y = y) ∧ (∀ s t y, f (s * t) y = f s (f t y)) ∧
  (∀ s t, (∀ y, f s y = f t y) → s = t) ∧ IsRegularTorusMap (wonderfulCompactification A G) f ∧
  ∀ t y, (f t y).1.1 = Projectivization.map (D t).toLinearMap (D t).injective y.1.1 := by
 let I := Σ j, Fin (Module.finrank ℂ (W j))
 let _ : DecidableEq I := Classical.typeDecidableEq _
 let _ : DecidableEq G := Classical.typeDecidableEq _
 let _ : DecidableEq (ChartVar r n G) := Classical.typeDecidableEq _
 let B j := Module.finBasis ℂ (W j)
 have br j {v} (hv : v ∈ W j) : v = ∑ k, (B j).repr ⟨v, hv⟩ k • (B j k).1 := by
  simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
   (congr_arg Subtype.val ((B j).sum_repr ⟨v, hv⟩)).symm
 let b : Module.Basis I ℂ (Fin n → ℂ) := .mk (v := fun p : I => (B p.1 p.2).1)
  (Fintype.linearIndependent_iff.mpr fun g hg ⟨j, k⟩ => by
  rw [Fintype.sum_sigma] at hg
  let m i := ∑ l, g ⟨i, l⟩ • (B i l).1
  have hm i : m i ∈ W i := Submodule.sum_mem _ fun l _ => (W i).smul_mem _ (B i l).2
  exact Fintype.linearIndependent_iff.mp (B j).linearIndependent (fun l => g ⟨j, l⟩)
   (Subtype.ext <| by
    simpa [m, AddSubmonoidClass.coe_finsetSum] using Submodule.disjoint_def.mp
     (iSupIndep_def.mp wi j) _ (hm j) (eq_neg_of_add_eq_zero_left
     ((Finset.add_sum_erase _ m (Finset.mem_univ j)).trans hg) ▸ Submodule.neg_mem _
     (Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem
      (Finset.ne_of_mem_erase hi) (hm i)))) k)
  (wt ▸ iSup_le fun j v hv => br j hv ▸ Submodule.sum_mem _ fun k _ =>
   Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨j, k⟩ : I), rfl⟩))
 let ω (t : Fin r → ℂˣ) (j : Fin (r + 1)) : ℂ :=
  if h : j.1 = 0 then 1 else t ⟨j.1 - 1, by omega⟩
 let P j : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ := b.constr ℂ fun p => if p.1 = j then b p else 0
 have PW j i {v} (hv : v ∈ W i) : P j v = if i = j then v else 0 := by
  have e : v = ∑ k, (B i).repr ⟨v, hv⟩ k • b ⟨i, k⟩ := by simpa [b] using br i hv
  conv_lhs => rw [e, map_sum]
  split_ifs with h
  · conv_rhs => rw [e]
    simp only [P, map_smul, Module.Basis.constr_basis, h, ↓reduceIte]
  · simp only [P, map_smul, Module.Basis.constr_basis, if_neg h, smul_zero, Finset.sum_const_zero]
 have PX j (X : G) (h2 : 2 ≤ n - Module.finrank ℂ X.1) x (hx : x ∈ X.1) : P j x ∈ X.1 :=
  Submodule.iSup_induction (fun i => X.1 ⊓ W i) (motive := (P j · ∈ X.1)) (wX X.1 X.2 h2 ▸ hx)
   (fun i _ h => by rw [PW j i h.2]; split_ifs; exacts [h.1, X.1.zero_mem]) (by simp)
   fun _ _ a c => by rw [map_add]; exact X.1.add_mem a c
 let dl t := ∑ j, ω t j • P j
 have DW t j v (hv : v ∈ W j) : dl t v = ω t j • v := by
  simp only [dl, LinearMap.sum_apply, LinearMap.smul_apply, PW _ j hv]
  rw [Finset.sum_eq_single j (fun _ _ h => by rw [if_neg h.symm, smul_zero]) (by simp), if_pos rfl]
 have db t (p : I) : dl t (b p) = ω t p.1 • b p := DW t p.1 _ (by simp [b])
 have dm s t : dl (s * t) = dl s ∘ₗ dl t := b.ext fun p => by
  simp only [LinearMap.comp_apply, db, map_smul, smul_smul]
  congr 1; dsimp [ω]; split_ifs <;> simp [mul_comm]
 have d1 : dl 1 = LinearMap.id := b.ext fun p => by rw [db]; dsimp [ω]; split_ifs <;> simp
 let D t : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ := LinearEquiv.ofLinearMap (dl t) (dl t⁻¹)
  (by rw [← dm, mul_inv_cancel, d1]) (by rw [← dm, inv_mul_cancel, d1])
 have di t (X : G) (h2 : 2 ≤ n - Module.finrank ℂ X.1) x (hx : x ∈ X.1) : dl t x ∈ X.1 := by
  rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun j _ => X.1.smul_mem _ (PX j X h2 x hx)
 let E t (X : G) h2 := X.1.mapQ X.1 (dl t) (di t X h2)
 have ec s t X h2 : E (s * t) X h2 = E s X h2 ∘ₗ E t X h2 := LinearMap.ext fun q =>
  Quotient.inductionOn' q fun x => congr_arg Submodule.Quotient.mk (LinearMap.congr_fun (dm s t) x)
 have e1 X h2 : E 1 X h2 = LinearMap.id := LinearMap.ext fun q =>
  Quotient.inductionOn' q fun x => congr_arg Submodule.Quotient.mk (LinearMap.congr_fun d1 x)
 have ej t X h2 : Function.Injective (E t X h2) := fun _ _ h => by
  simpa [← LinearMap.comp_apply, ← ec, inv_mul_cancel, e1] using congr_arg (E t⁻¹ X h2) h
 let am t (y : AmbientProduct G) : AmbientProduct G :=
  (Projectivization.map (D t).toLinearMap (D t).injective y.1,
   fun X => if h2 : 2 ≤ n - Module.finrank ℂ X.1 then Projectivization.map _ (ej t X h2) (y.2 X)
    else y.2 X)
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ (X : G) := (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 have ac t : Continuous (am t) :=
  ((wgc_a (D t).injective (dl t).continuous_of_finiteDimensional).comp continuous_fst).prodMk <|
   continuous_pi fun X => by
    split_ifs
    · exact (wgc_a _ (X.1.isQuotientMap_mkQ.continuous_iff.mpr <| continuous_quot_mk.comp
       (dl t).continuous_of_finiteDimensional)).comp ((continuous_apply X).comp continuous_snd)
    · exact (continuous_apply X).comp continuous_snd
 have aY t : ∀ y ∈ wonderfulCompactification A G, am t y ∈ wonderfulCompactification A G :=
  (isClosed_closure.preimage (ac t)).closure_subset_iff.mpr
   fun _ ⟨v, hv, _, g, e⟩ => by
    subst e
    have u : wgeo_inUbl G (D t v) := ⟨(map_ne_zero_iff _ (D t).injective).mpr hv,
     fun X hX h2 m => g ⟨X, hX⟩ <| (Submodule.Quotient.mk_eq_zero _).mpr <| by
      have := di t⁻¹ ⟨X, hX⟩ h2 (dl t v) m
      rwa [← LinearMap.comp_apply, ← dm, inv_mul_cancel, d1] at this⟩
    have q : am t (.mk ℂ v hv, fun X => .mk ℂ _ (g X)) = wgeo_sectionVec hG (D t v) u := Prod.ext
     (Projectivization.map_mk (D t).toLinearMap (D t).injective v hv) <| funext fun X => by
      dsimp [am, wgeo_sectionVec]; split_ifs
      · exact Projectivization.map_mk _ _ _ _
      · exact (wgeo_proj_subsingleton (by have := wgeo_codim_pos hG X; omega)).elim _ _
    exact Set.mem_preimage.mpr (q.symm ▸ wgeo_sectionVec_mem hA hG u)
 let f t (y : wonderfulCompactification A G) : wonderfulCompactification A G :=
  ⟨am t y.1, aY t y.1 y.2⟩
 have rg : IsRegularTorusMap (wonderfulCompactification A G) f := by
  obtain ⟨co⟩ := wgeo_exists_coords G
  let _ := Classical.choice (wgeo_ftCV r n G)
  let μ (j : Fin (r + 1)) : MvPolynomial (ChartVar r n G) ℂ :=
   if h : j.1 = 0 then 1 else .X (.inl ⟨j.1 - 1, by omega⟩)
  have μh j : IsMultiHomog (μ j) 0 0 := by
   dsimp [μ]; split_ifs
   · exact wgc_j
   · intro m km; rw [wgeo_supX km]
     exact ⟨Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne fun e => Sum.inl_ne_inr e.symm,
      fun _ => Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne fun e => Sum.inl_ne_inr e.symm⟩
  have ce c j x t v w : evalChart co t v w (MvPolynomial.C c * μ j * .X x) =
   c * ω t j * evalChart co t v w (.X x) := (map_mul _ _ _).trans <| congr_arg₂ _
    ((map_mul _ _ _).trans <| congr_arg₂ _ (MvPolynomial.eval_C _)
     (by dsimp only [μ, ω, evalChart]; split_ifs; exacts [map_one _, MvPolynomial.eval_X _])) rfl
  refine ⟨co, fun t0 y0 => ?_⟩
  obtain ⟨v0, hv0, y1⟩ : ∃ v hv, y0.1.1 = .mk ℂ v hv := y0.1.1.ind fun v hv => ⟨v, hv, rfl⟩
  choose w0 hw0 yX using fun X : G => show ∃ w hw, y0.1.2 X = .mk ℂ w hw from
   (y0.1.2 X).ind fun w hw => ⟨w, hw, rfl⟩
  have yr : y0.1 = (.mk ℂ v0 hv0, fun X => .mk ℂ (w0 X) (hw0 X)) := Prod.ext y1 (funext yX)
  have c1 : ChartNonzero co 1 t0 y0.1 := ⟨v0, hv0, w0, hw0, yr, by simp [evalChart]⟩
  refine ⟨?_, fun X => if h2 : 2 ≤ n - Module.finrank ℂ X.1 then ?_ else
   ⟨0, 0, 1, 0, 0, fun _ => 1, wgc_j, fun _ => wgc_j, c1,
    ⟨⟨0, (wgeo_codim_pos hG X).2 ▸ (wgeo_codim_pos hG X).1⟩, c1⟩, fun _ _ _ _ _ _ _ _ _ =>
     (wgeo_proj_subsingleton (by have := wgeo_codim_pos hG X; omega)).elim _ _⟩⟩
  · let F i := ∑ j, ∑ a, MvPolynomial.C (P j (Pi.single a 1) i) * μ j * .X (.inr (.inl a))
    have Fe t v w i : evalChart co t v w (F i) = D t v i := by
     change _ = (∑ j, ω t j • P j) v i
     conv_rhs => rw [show v = ∑ a, v a • Pi.single a 1 from funext fun _ => by
      simp [Pi.single_apply], LinearMap.sum_apply, Finset.sum_apply]
     refine (map_sum _ _ _).trans <| Finset.sum_congr rfl fun j _ => (map_sum _ _ _).trans ?_
     simp only [LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
     exact Finset.sum_congr rfl fun a _ => (ce _ j _ t v w).trans
      ((congr_arg _ (MvPolynomial.eval_X _)).trans (by change _ * v a = _; ring))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ((map_ne_zero_iff _ (D t0).injective).mpr hv0)
    exact ⟨0, 0, 1, 1, 0, F, wgc_j, fun _ => wgc_k _ fun j _ => wgc_k _ fun a _ =>
     wgc_l (wgc_l (wgc_i _) (μh j)) (wgc_m a), c1, ⟨i, v0, hv0, w0, hw0, yr, by rwa [Fe]⟩,
     fun t y _ v hv w _ hr _ => by
      change Projectivization.map (D t).toLinearMap (D t).injective y.1.1 = _
      rw [congr_arg Prod.fst hr, Projectivization.map_mk]; congr 1
      exact funext fun k => (Fe t v w k).symm⟩
  · let Q j := X.1.mapQ X.1 (P j) (PX j X h2)
    let F k := ∑ j, ∑ l, MvPolynomial.C (co X (Q j ((co X).symm (Pi.single l 1))) k) * μ j *
     .X (.inr (.inr ⟨X, l⟩))
    have Fe t v w k : evalChart co t v w (F k) = co X (E t X h2 (w X)) k := by
     obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (w X)
     rw [show E t X h2 (w X) = ∑ j, ω t j • Q j (w X) by
      rw [← hx]; change X.1.mkQ (dl t x) = _; simp [dl, Q, LinearMap.sum_apply],
      map_sum, Finset.sum_apply]
     refine (map_sum _ _ _).trans <| Finset.sum_congr rfl fun j _ => (map_sum _ _ _).trans ?_
     conv_rhs => rw [show w X = ∑ l, co X (w X) l • (co X).symm (Pi.single l 1) from
      (co X).injective (by ext; simp [map_sum, Pi.single_apply])]
     simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
     exact Finset.sum_congr rfl fun l _ => (ce _ j _ t v w).trans
      ((congr_arg _ (MvPolynomial.eval_X _)).trans (by change _ * co X (w X) l = _; ring))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ((map_ne_zero_iff _ (co X).injective).mpr
     ((map_ne_zero_iff _ (ej t0 X h2)).mpr (hw0 X)))
    refine ⟨0, 0, 1, 0, fun Y => if Y = X then 1 else 0, F, wgc_j,
     fun _ => wgc_k _ fun j _ => wgc_k _ fun l _ =>
     wgc_l (wgc_l (wgc_i _) (μh j)) fun m km => ?_, c1, ⟨k, v0, hv0, w0, hw0, yr, by rwa [Fe]⟩,
     fun t y _ v _ w _ hr _ => by
      dsimp only [f, am]; rw [dif_pos h2, congr_fun (congr_arg Prod.snd hr) X,
       Projectivization.map_mk]; congr 1
      exact (co X).injective (by rw [(co X).apply_symm_apply]; ext a; exact (Fe t v w a).symm)⟩
    rw [wgeo_supX km]
    refine ⟨Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne fun e =>
     Sum.inl_ne_inr (Sum.inr.inj e), fun Y => ?_⟩
    by_cases g : Y = X
    · subst g; exact ((Finset.sum_eq_single l (fun _ _ h =>
       @Finsupp.single_eq_of_ne (ChartVar r n G) ℕ _ _ _ 1 fun e =>
        h (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2)) (by simp)).trans
       (@Finsupp.single_eq_same (ChartVar r n G) ℕ _ _ 1)).trans (if_pos rfl).symm
    · exact (Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne fun e =>
       g (congr_arg Sigma.fst (Sum.inr.inj (Sum.inr.inj e)))).trans (if_neg g).symm
 refine ⟨f, D, DW, fun y => Subtype.ext <| Prod.ext
   (by simp [f, am, show (D 1).toLinearMap = .id from d1])
   (funext fun X => by dsimp [f, am]; split_ifs <;> simp [e1]),
  fun s t y => Subtype.ext <| Prod.ext (by
   change (am (s * t) y.1).1 = (am s (am t y.1)).1; dsimp only [am]
   induction y.1.1 using Projectivization.ind with | h v _ =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk]
    congr 1; exact LinearMap.congr_fun (dm s t) v)
   (funext fun X => by
    dsimp [f, am]; split_ifs
    · induction y.1.2 X using Projectivization.ind with | h _ _ =>
       simp [ec, Projectivization.map_mk]
    · rfl),
  fun s t he => ?_, rg, fun _ _ => rfl⟩
 obtain ⟨v, hu, hv⟩ := wgc_d hn G (fun j => ⨆ i ≠ j, W i) fun j ht => wn j <| eq_bot_iff.mpr
  fun x hx => Submodule.disjoint_def.mp (iSupIndep_def.mp wi j) x hx (ht.symm ▸ trivial)
 have vj j : ∃ k, b.repr v ⟨j, k⟩ ≠ 0 := by_contra fun a => hv j <| by
  rw [← b.sum_repr v, Fintype.sum_sigma]; refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : i = j
  · subst h; simp [fun k => not_not.mp fun g => a ⟨k, g⟩]
  · exact Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem h <|
     Submodule.sum_mem _ fun k _ => (W i).smul_mem _ (by simp [b])
 have q := congr_arg (fun z : wonderfulCompactification A G => z.1.1)
  (he ⟨wgeo_sectionVec hG v hu, wgeo_sectionVec_mem hA hG hu⟩)
 dsimp [f, am, wgeo_sectionVec] at q; rw [Projectivization.map_mk, Projectivization.map_mk] at q
 obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp q
 have co p : ω s p.1 * b.repr v p = c * (ω t p.1 * b.repr v p) := by
  have hr a : b.repr (D a v) p = ω a p.1 * b.repr v p := by
   change b.repr (dl a v) p = _; conv_lhs => rw [← b.sum_repr v, map_sum, map_sum]
   simp [Finsupp.finsetSum_apply, db, b.repr_self, Finsupp.single_apply, mul_comm]
  simpa [Units.smul_def, hr] using (congr_arg (b.repr · p) hc).symm
 obtain ⟨k0, z0⟩ := vj 0
 have c1 : (c : ℂ) = 1 := mul_right_cancel₀ z0 (by simpa [ω] using (co ⟨0, k0⟩).symm)
 ext l; obtain ⟨k, zk⟩ := vj l.succ
 exact mul_right_cancel₀ zk (by simpa [ω, c1] using co ⟨l.succ, k⟩)
private lemma wgc_u {n} (hn : 1 ≤ n) {G : Finset (Submodule ℂ (Fin n → ℂ))}
 (hg : HasCompatibleGrading G (n - 1 + 1)) : IsCoordinateAligned G := by
 obtain ⟨W, ne, hi, ht, wX⟩ := hg; have e := Nat.sub_add_cancel hn
 have hp j : 1 ≤ Module.finrank ℂ (W j) :=
  have := Submodule.nontrivial_iff_ne_bot.mpr (ne j); Module.finrank_pos
 have hs (s : Finset (Fin (n - 1 + 1))) :
  Module.finrank ℂ ↥(⨆ j ∈ s, W j) = ∑ j ∈ s, Module.finrank ℂ (W j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
   rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih, ← Submodule.finrank_sup_add_finrank_inf_eq,
    ((iSupIndep_def.mp hi a).mono_right <| iSup₂_le fun j hj => le_iSup₂_of_le j
     (fun q : j = a => ha (q ▸ hj)) le_rfl).eq_bot, finrank_bot, add_zero]
 have su : ∑ j, Module.finrank ℂ (W j) = n := by
  have h := (hs Finset.univ).symm
  rwa [show (⨆ j ∈ (Finset.univ : Finset _), W j) = ⊤ by simpa using ht, finrank_top,
   Module.finrank_fin_fun] at h
 choose v vW v0 using fun j => Submodule.exists_mem_ne_zero_of_ne_bot (ne j)
 have Ws j : W j = .span ℂ {v j} := (Submodule.eq_of_le_of_finrank_eq
  (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vW j))) <| (finrank_span_singleton (v0 j)
   ).trans <| by_contra fun h => (Finset.sum_lt_sum (fun i _ => hp i)
   ⟨j, Finset.mem_univ j, (hp j).lt_of_ne h⟩).ne (by simp [e, su])).symm
 have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
 let b := basisOfLinearIndependentOfCardEqFinrank (b := fun i : Fin n => v (i.cast e.symm))
  (Fintype.linearIndependent_iff.mpr fun c hc i => (smul_eq_zero.mp <| Submodule.disjoint_def.mp
   (iSupIndep_def.mp hi (i.cast e.symm)) _ ((W _).smul_mem _ (vW _)) <| eq_neg_of_add_eq_zero_left
   ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans hc) ▸ Submodule.neg_mem _
   (Submodule.sum_mem _ fun k hk => Submodule.mem_iSup_of_mem (k.cast e.symm) <|
    Submodule.mem_iSup_of_mem (fun h => Finset.ne_of_mem_erase hk (Fin.cast_injective _ h))
     ((W _).smul_mem _ (vW _)))).resolve_right (v0 _)) (by simp)
 refine ⟨b, fun X hX h2 => let dp := Classical.decPred (b · ∈ X)
  ⟨@Finset.filter _ _ dp Finset.univ, le_antisymm ?_
   (Submodule.span_le.mpr fun _ ⟨i, hi, q⟩ => q ▸ ((@Finset.mem_filter _ _ dp _ _).mp hi).2)⟩⟩
 conv_lhs => rw [wX X hX h2]
 refine iSup_le fun j x hx => ?_
 obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (Ws j ▸ hx.2)
 rcases eq_or_ne c 0 with rfl | hc
 · simp
 have hb : b (j.cast e) = v j := by simp [b]
 exact hb ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨j.cast e,
  (@Finset.mem_filter _ _ (Classical.decPred (b · ∈ X)) _ _).mpr
   ⟨Finset.mem_univ _, by simpa [hb, smul_smul, inv_mul_cancel₀ hc] using X.smul_mem c⁻¹ hx.1⟩,
  rfl⟩)
/-- Exact effective torus-rank characterization for wonderful compactifications: for every `n >= 1`,
every essential central hyperplane arrangement `A` in `C^n`, every building set `G` of `A`, and
every `r >= 0`, `Y_{A, G}` admits a faithful algebraically regular `(C^*)^r`-action if and only if
`C^n` splits into `r + 1` nonzero direct summands simultaneously grading every flat in `G` of
complex codimension at least `2`. -/
theorem wonderfulCompactification_hasFaithfulTorusAction_iff {n : ℕ} (hn : 1 ≤ n)
    {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
    (hG : IsBuildingSet A G) (r : ℕ) :
    HasFaithfulRegularTorusAction (wonderfulCompactification A G) r ↔
      HasCompatibleGrading G (r + 1) := by
 refine ⟨wgc_s hn hA hG, fun ⟨W, a, b, c, d⟩ => ?_⟩
 obtain ⟨f, _, _, p, q, s, t, _⟩ := wgc_t hn hA hG W a b c d; exact ⟨f, p, q, s, t⟩
/-- Main geometric characterization resolving MathOverflow 437947: for every `n >= 1`, every
essential finite central hyperplane arrangement `A` in `C^n`, and every De Concini-Procesi building
set `G` of `A`, the wonderful compactification `Y_{A, G}` is a projective toric variety if and only
if `G` is coordinate-aligned (every flat in `G` of complex codimension at least `2` is spanned by a
subset of a single common `C`-basis of `C^n`). -/
theorem wonderfulCompactification_isToric_iff :
    ∀ n : ℕ, 1 ≤ n →
      ∀ A G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsEssentialArrangement A → IsBuildingSet A G →
          (IsProjectiveToricVariety (wonderfulCompactification A G) ↔ IsCoordinateAligned G) := by
 intro n hn A G hA hG; refine ⟨fun ⟨f, p, q, s, y, hi, _, _, _⟩ =>
  wgc_u hn (wgc_s hn hA hG ⟨f, p, q, fun _ _ h => hi (h y), s⟩), fun ⟨b, hb⟩ => ?_⟩
 have e := Nat.sub_add_cancel hn
 obtain ⟨wn, wi, wt, wX⟩ := wgc_h (G := G) b (Fin.cast e.symm) (fun j => ⟨j.cast e, by simp⟩)
  fun X hX h2 => let ⟨S, hS⟩ := hb X hX h2; hS ▸ Submodule.span_le.mpr fun _ ⟨i, hi, q⟩ =>
   q ▸ Submodule.mem_iSup_of_mem (i.cast e.symm)
    ⟨Submodule.subset_span ⟨i, hi, rfl⟩, Submodule.subset_span ⟨i, rfl, rfl⟩⟩
 obtain ⟨f, D, DW, h1, hm, _, rg, a1⟩ := wgc_t hn hA hG _ wn wi wt wX
 have tu v (hv : ∀ i, b.repr v i ≠ 0) : wgeo_inUbl G v := ⟨fun h => hv ⟨0, hn⟩ (by simp [h]),
  fun X hX h2 m => by
   obtain ⟨S, rfl⟩ := hb X hX h2
   obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by_contra fun h => wgc_c (Nat.one_le_of_lt h2) <| by
    rw [Finset.eq_univ_iff_forall.mpr fun i => not_not.mp fun g => h ⟨i, g⟩, Finset.coe_univ,
     Set.image_univ, b.span_eq]
   exact hv i (wgc_g b m hi)⟩
 let v0 := ∑ i, b i
 have Dr t (i : Fin n) : b.repr (D t v0) i =
  if h : i.1 = 0 then (1 : ℂ) else t ⟨i.1 - 1, by omega⟩ := by
  have db (j : Fin n) : D t (b j) =
   (if h : j.1 = 0 then (1 : ℂ) else t ⟨j.1 - 1, by omega⟩) • b j := by
   simpa using DW t (j.cast e.symm) (b j) (Submodule.subset_span ⟨j, rfl, rfl⟩)
  simp only [v0, map_sum, db, map_smul, b.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
   smul_eq_mul]; simp [Finsupp.single_apply]
 have vu : wgeo_inUbl G v0 := tu v0 fun i => by
  simp [v0, map_sum, b.repr_self, Finsupp.finsetSum_apply, Finsupp.single_apply]
 have Du t : wgeo_inUbl G (D t v0) := tu _ fun i => by
  rw [Dr]; split_ifs; exacts [one_ne_zero, (t _).ne_zero]
 let y0 : wonderfulCompactification A G := ⟨wgeo_sectionVec hG v0 vu, wgeo_sectionVec_mem hA hG vu⟩
 have ob t : (f t y0).1 = wgeo_sectionVec hG (D t v0) (Du t) := wgeo_sectionVec_unique hG (f t y0).2
  (Du t) ((a1 t y0).trans (Projectivization.map_mk (D t).toLinearMap (D t).injective v0 vu.1))
 let _ := (wgeo_projBox (Fin n → ℂ)).t
 let _ (X : G) := (wgeo_projBox ((Fin n → ℂ) ⧸ X.1)).t
 let _ := (wgeo_ambBox G).t
 let Ut : Set (AmbientProduct G) := {y | ∀ v hv, y.1 = .mk ℂ v hv → ∀ i, b.repr v i ≠ 0}
 have r0 : Set.range (fun t => (f t y0).1) = wonderfulCompactification A G ∩ Ut := by
  ext y; refine ⟨?_, fun ⟨yY, yU⟩ => ?_⟩
  · rintro ⟨t, rfl⟩; refine ⟨(f t y0).2, fun v hv q i => ?_⟩
    obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff ℂ v _ hv (Du t).1).mp
     (q.symm.trans (congr_arg Prod.fst (ob t)))
    rw [Units.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, Dr]
    refine mul_ne_zero c.ne_zero ?_; split_ifs; exacts [one_ne_zero, (t _).ne_zero]
  · obtain ⟨v, hv, y1⟩ : ∃ v hv, y.1 = .mk ℂ v hv := y.1.ind fun v hv => ⟨v, hv, rfl⟩
    have n0 := yU v hv y1; let c := Units.mk0 _ (n0 ⟨0, hn⟩)
    let t (l : Fin (n - 1)) := Units.mk0 (b.repr v ⟨l.1 + 1, by omega⟩ / c)
     (div_ne_zero (n0 _) c.ne_zero)
    refine ⟨t, (ob t).trans (wgeo_sectionVec_unique hG yY (Du t) <| y1.trans <|
     (Projectivization.mk_eq_mk_iff ℂ v _ hv _).mpr ⟨c, b.repr.injective <| Finsupp.ext fun i => by
      simp only [Units.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, Dr]
      split_ifs with h
      · rw [mul_one]; exact congr_arg _ (Fin.ext h.symm)
      · simp only [t, Units.val_mk0, mul_div_cancel₀ _ c.ne_zero]
        exact congr_arg _ (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)))⟩).symm⟩
 obtain ⟨co⟩ := wgeo_exists_coords G
 have Uo : IsAmbientOpen Ut := IsOpen.preimage continuous_fst
  (t := {p | ∀ v hv, p = Projectivization.mk ℂ v hv → ∀ i, b.repr v i ≠ 0}) <|
  isOpen_coinduced.mpr <| by
   convert isOpen_iInter_of_finite fun i => isOpen_compl_singleton.preimage
    ((b.coord i).continuous_of_finiteDimensional.comp continuous_subtype_val) using 1
   exact Set.ext fun ⟨v, hv⟩ => ⟨fun h => Set.mem_iInter.mpr (h v hv rfl), fun h u hu q i => by
    obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff ℂ u v hu hv).mp q.symm
    simpa [Units.smul_def] using mul_ne_zero c.ne_zero (Set.mem_iInter.mp h i)⟩
 refine ⟨f, h1, hm, rg, y0, fun s t q => by
   obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ (Du s).1 (Du t).1).mp
    (congr_arg Prod.fst ((ob s).symm.trans ((congr_arg Subtype.val q).trans (ob t))))
   have c1 : (c : ℂ) = 1 := by simpa [Units.smul_def, Dr] using congr_arg (b.repr · ⟨0, hn⟩) hc
   ext l; simpa [Units.smul_def, Dr, c1] using (congr_arg (b.repr · ⟨l.1 + 1, by omega⟩) hc).symm,
  ⟨Ut, Uo, r0⟩, fun U hU ⟨_, yY, yU⟩ => ?_, co, ?_⟩
 · obtain ⟨_, zU, v, hv, _, g, rfl⟩ := mem_closure_iff.mp yY U hU yU
   let F : A ⊕ Fin n → Submodule ℂ (Fin n → ℂ) := Sum.elim Subtype.val fun i => (b.coord i).ker
   obtain ⟨u, hu⟩ := Set.nonempty_compl.mpr <| wgeo_not_union_subspaces F fun s => s.casesOn
    (fun H => wgeo_hyperplane_ne_top hA H.2) fun i ht => (one_ne_zero : (1 : ℂ) ≠ 0)
     (by simpa [F, b.repr_self] using Submodule.eq_top_iff'.mp ht (b i))
   let sq (k : ℕ) := v + ((1 : ℂ) / (k + 1)) • u
   have st : Filter.Tendsto sq .atTop (nhds v) := by
    simpa [sq] using tendsto_const_nhds.add
     ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const u)
   obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <| (st.eventually
    (isOpen_compl_singleton.mem_nhds hv)).and <| Filter.eventually_all.mpr fun X : G =>
    ((((co X).toLinearMap.comp X.1.mkQ).continuous_of_finiteDimensional.continuousAt.tendsto.comp
     st).eventually (isOpen_compl_singleton.mem_nhds ((map_ne_zero_iff _ (co X).injective).mpr
      (g X)))).mono fun k h (q : (Submodule.Quotient.mk (sq k) : _ ⧸ X.1) = 0) =>
       h (by change co X (Submodule.Quotient.mk _) = 0; rw [q, map_zero])
   let tk := st.comp (Filter.tendsto_add_atTop_nat K)
   let pt (k : ℕ) : AmbientProduct G := (.mk ℂ _ (hK (k + K) (by omega)).1,
    fun X => .mk ℂ _ ((hK (k + K) (by omega)).2 X))
   have av s : ∀ᶠ k in .atTop, sq (k + K) ∉ F s := (Filter.tendsto_add_atTop_nat K).eventually
    (p := (sq · ∉ F s)) <| Nat.cofinite_eq_atTop ▸ (show {k | sq k ∈ F s}.Subsingleton from
     fun a ha c hc =>
     by_contra fun ne => hu <| Set.mem_iUnion.mpr ⟨s, by
      let z : ℂ := 1 / (a + 1) - 1 / (c + 1)
      have d : z ≠ 0 := sub_ne_zero.mpr fun q => Ne.symm ne
       (by simpa using (div_eq_div_iff a.cast_add_one_ne_zero c.cast_add_one_ne_zero).mp q)
      have m : z • u ∈ F s := by convert (F s).sub_mem ha hc using 1; simp [z, sq, sub_smul]
      exact (inv_smul_smul₀ d u) ▸ (F s).smul_mem z⁻¹ m⟩).finite.compl_mem_cofinite
   have tp : Filter.Tendsto pt .atTop (nhds (.mk ℂ v hv, fun X => .mk ℂ _ (g X))) :=
    (continuous_quot_mk.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr tk)).prodMk_nhds
     (tendsto_pi_nhds.mpr fun _ => continuous_quot_mk.continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr (continuous_quot_mk.continuousAt.tendsto.comp tk)))
   obtain ⟨k, kU, kA⟩ := ((tp.eventually (hU.mem_nhds zU)).and
    (Filter.eventually_all.mpr av)).exists
   obtain ⟨t, ht⟩ : pt k ∈ Set.range fun t => (f t y0).1 := r0.symm ▸
    ⟨subset_closure ⟨_, _, fun H hH => kA (.inl ⟨H, hH⟩), _, rfl⟩, fun w hw q i => by
     obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff ℂ w _ hw _).mp q.symm
     simpa [Units.smul_def] using mul_ne_zero c.ne_zero (kA (.inr i))⟩
   exact ⟨t, by dsimp at ht; rwa [ht]⟩
 · let _ := Classical.choice (wgeo_ftCV 0 n G)
   let _ : DecidableEq (ChartVar 0 n G) := Classical.typeDecidableEq _
   let L i : MvPolynomial (ChartVar 0 n G) ℂ :=
    ∑ a, .C (b.coord i (Pi.single a 1)) * .X (.inr (.inl a))
   have lh i : IsMultiHomog (L i) 1 0 := wgc_k _ fun a _ => wgc_l (wgc_i _) (wgc_m a)
   have le i v w : evalChart co 1 v w (L i) = b.repr v i := by
    change _ = b.coord i v; conv_rhs => rw [show v = ∑ a, v a • Pi.single a 1 from
     funext fun _ => by simp [Pi.single_apply], map_sum]
    refine (map_sum _ _ _).trans <| Finset.sum_congr rfl fun a _ => ((map_mul _ _ _).trans
     (congr_arg₂ _ (MvPolynomial.eval_C _) (MvPolynomial.eval_X _))).trans ?_
    change _ * v a = _; rw [map_smul, smul_eq_mul]; ring
   refine fun t0 j => ⟨1, 0, L ⟨j.1 + 1, by omega⟩, L ⟨0, hn⟩, lh _, lh _, ?_,
    fun t v hv w _ q _ => ?_⟩
   · choose w0 hw0 yX using fun X : G => show ∃ w hw, (f t0 y0).1.2 X = .mk ℂ w hw from
      ((f t0 y0).1.2 X).ind fun w hw => ⟨w, hw, rfl⟩
     exact ⟨D t0 v0, (Du t0).1, w0, hw0,
      Prod.ext (congr_arg Prod.fst (ob t0) : (f t0 y0).1.1 = _) (funext yX),
      by simp [le, Dr]⟩
   · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ v (Du t).1 hv).mp
      ((congr_arg Prod.fst (ob t)).symm.trans (congr_arg Prod.fst q))
     have h0 : (c : ℂ) * b.repr v ⟨0, hn⟩ = 1 := by
      simpa [Units.smul_def, Dr] using congr_arg (b.repr · ⟨0, hn⟩) hc
     have hj : (c : ℂ) * b.repr v ⟨j.1 + 1, by omega⟩ = t j := by
      simpa [Units.smul_def, Dr] using congr_arg (b.repr · ⟨j.1 + 1, by omega⟩) hc
     rw [le, le]; exact mul_left_cancel₀ c.ne_zero
      (by rw [← mul_assoc, hj, mul_comm (c : ℂ), mul_assoc, h0, mul_one])
/-- Automatic orbit-density corollary: for every `n >= 1`, an essential central hyperplane
arrangement `A` in `C^n`, and a building set `G` of `A`, `Y_{A, G}` is a projective toric variety
if and only if it admits any faithful algebraically regular `(C^*)^{n - 1}`-action. -/
theorem wonderfulCompactification_isToric_iff_faithfulMaxTorus {n : ℕ} (hn : 1 ≤ n)
    {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
    (hG : IsBuildingSet A G) :
    IsProjectiveToricVariety (wonderfulCompactification A G) ↔
      HasFaithfulRegularTorusAction (wonderfulCompactification A G) (n - 1) :=
 ⟨fun ⟨f, p, q, s, y, hi, _, _, _⟩ => ⟨f, p, q, fun _ _ h => hi (h y), s⟩, fun h =>
  (wonderfulCompactification_isToric_iff n hn A G hA hG).mpr (wgc_u hn (wgc_s hn hA hG h))⟩

private noncomputable def wlat_f {α} (p : α → Prop) := @Finset.filter α p (Classical.decPred p)

private lemma wlat_m {α} {p : α → Prop} {S : Finset α} {x} : x ∈ wlat_f p S ↔ x ∈ S ∧ p x :=
  let _ := Classical.decPred p; Finset.mem_filter

private noncomputable def wlat_i {α β} := @Finset.image α β (Classical.decEq β)

private lemma wlat_j {α β} {f : α → β} {S : Finset α} {y} : y ∈ wlat_i f S ↔ ∃ x ∈ S, f x = y :=
  let _ := Classical.decEq β; Finset.mem_image

private lemma wlat_r (n : ℕ) : Module.finrank ℂ (Fin n → ℂ) = n := by simp

private lemma wlat_t (n : ℕ) : Module.finrank ℂ ↥(⊤ : Submodule ℂ (Fin n → ℂ)) = n := by simp

private lemma wlat_p {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (S : Finset (Fin n))
    (v : Fin n → ℂ) : v ∈ Submodule.span ℂ (b '' (S : Set _)) ↔ ∀ i ∉ S, b.repr v i = 0 := by
 refine ⟨fun hv i hi => ?_, fun hv => b.sum_repr v ▸ Submodule.sum_mem _ fun i _ =>
  if h : i ∈ S then Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  else by simp [hv i h]⟩
 induction hv using Submodule.span_induction with
 | mem _ h =>
  obtain ⟨j, m, rfl⟩ := h; rw [b.repr_self, Finsupp.single_eq_of_ne (by rintro rfl; exact hi m)]
 | zero => simp
 | add _ _ _ _ x y => simp [x, y]
 | smul _ _ _ x => simp [x]

private lemma wlat_b {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {S : Finset (Fin n)}
    {i : Fin n} : b i ∈ Submodule.span ℂ (b '' (S : Set _)) ↔ i ∈ S :=
  ⟨fun h => of_not_not fun hi => by simpa using (wlat_p b S _).mp h i hi,
    fun h => Submodule.subset_span ⟨i, h, rfl⟩⟩

private lemma wlat_k {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} (S : Finset (Fin n)) :
    Module.finrank ℂ ↥(Submodule.span ℂ (b '' (S : Set _))) = S.card := by
 rw [show b '' (S : Set _) = Set.range (b ∘ (Subtype.val : S → _)) by ext; simp,
  finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective), Fintype.card_coe]

private noncomputable def wlat_h {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (I : Finset (Fin n)) : Submodule ℂ (Fin n → ℂ) := ⨅ i ∈ I, coordHyperplane b i

private lemma wlat_s {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} (I) :
    wlat_h b I = Submodule.span ℂ (b '' ((Iᶜ : Finset _) : Set _)) := by
  ext; rw [wlat_p]; simp [wlat_h, Submodule.mem_iInf, coordHyperplane]

private lemma wlat_c {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} (I) :
    Module.finrank ℂ ↥(wlat_h b I) = n - I.card := by
  rw [wlat_s, wlat_k, Finset.card_compl, Fintype.card_fin]

private lemma wlat_l {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {I J} :
    wlat_h b I ≤ wlat_h b J ↔ J ⊆ I := by
 rw [wlat_s, wlat_s, ← Finset.compl_subset_compl]; exact ⟨fun h _ m => wlat_b.mp (h (wlat_b.mpr m)),
  fun h => Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))⟩

private lemma wlat_e {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {I J} :
    wlat_h b I = wlat_h b J ↔ I = J := by
  rw [le_antisymm_iff, wlat_l, wlat_l, le_antisymm_iff, and_comm]

private lemma wlat_d {n : ℕ} (B : Finset (Submodule ℂ (Fin n → ℂ)))
    (hd : IsDistributiveSubspaceSet (generatedSublattice (B : Set (Submodule ℂ (Fin n → ℂ))))) :
    ∃ L : Finset _, ⊥ ∈ L ∧ ⊤ ∈ L ∧ (∀ W ∈ B, W ∈ L) ∧ (∀ U ∈ L, ∀ V ∈ L, U ⊓ V ∈ L) ∧
      (∀ U ∈ L, ∀ V ∈ L, U ⊔ V ∈ L) ∧
      IsDistributiveSubspaceSet (L : Set (Submodule ℂ (Fin n → ℂ))) := by
 let _ := Classical.decEq (Submodule ℂ (Fin n → ℂ))
 let ok U := U = ⊥ ∨ U = ⊤ ∨ U ∈ generatedSublattice (B : Set (Submodule ℂ (Fin n → ℂ)))
 have d1 : IsDistributiveSubspaceSet ok := by
  rintro U (rfl | rfl | u) V (rfl | rfl | v) W (rfl | rfl | w)
  all_goals first | exact hd U u V v W w | simp
 have hT {T} : T ⊆ B → ok (T.inf id) := by
  induction T using Finset.cons_induction with
  | empty => exact fun _ => .inr (.inl rfl)
  | cons X T _ ih =>
   intro s; rw [Finset.inf_cons, id]
   have x : X ∈ generatedSublattice (B : Set _) := fun _ a _ _ => a (s (Finset.mem_cons_self X T))
   rcases ih fun _ m => s (Finset.mem_cons_of_mem m) with e | e | t
   · exact .inl (by simp [e])
   · exact .inr (.inr (by simpa [e] using x))
   · exact .inr (.inr fun M a b c => c _ (x M a b c) _ (t M a b c))
 let g : Finset (Submodule ℂ (Fin n → ℂ)) → Submodule ℂ (Fin n → ℂ) := (·.inf id)
 have hF {F} : F ⊆ B.powerset → ok (F.sup g) ∧ ∀ {U}, ok U → U ⊓ F.sup g = F.sup (U ⊓ g ·) := by
  induction F using Finset.cons_induction with
  | empty => exact fun _ => ⟨.inl rfl, fun _ => by simp⟩
  | cons T F _ ih =>
   intro s; rcases ih fun _ m => s (Finset.mem_cons_of_mem m) with ⟨o, d⟩
   have t := hT (Finset.mem_powerset.mp (s (Finset.mem_cons_self T F))); simp only [Finset.sup_cons]
   refine ⟨?_, fun u => (d1 _ u _ t _ o).trans (by rw [d u])⟩; change ok (T.inf id ⊔ _)
   rcases t with e | e | x; · rwa [e, bot_sup_eq]
   · exact .inr (.inl (by rw [e, top_sup_eq]))
   · rcases o with f | f | y; · exact .inr (.inr (by rwa [f, sup_bot_eq]))
     · exact .inr (.inl (by rw [f, sup_top_eq]))
     · exact .inr (.inr fun M a b c => b _ (x M a b c) _ (y M a b c))
 have mk A U (h : A ⊆ B.powerset) (e : A.sup g = U) : U ∈ B.powerset.powerset.image (·.sup g) :=
  Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr h, e⟩
 have mf {U} (h : U ∈ B.powerset.powerset.image (·.sup g)) : ∃ A ⊆ B.powerset, A.sup g = U := by
  obtain ⟨A, a, rfl⟩ := Finset.mem_image.mp h; exact ⟨A, Finset.mem_powerset.mp a, rfl⟩
 refine ⟨_, mk ∅ ⊥ (by simp) rfl, mk {∅} ⊤ (by simp) Finset.sup_singleton, fun W h =>
  mk {{W}} W (by simp [h]) (Finset.sup_singleton.trans Finset.inf_singleton),
  fun _ u _ v => ?_, fun _ u _ v => ?_, fun _ u _ v _ w => ?_⟩
 · rcases mf u with ⟨A, a, rfl⟩; rcases mf v with ⟨C, c, rfl⟩
   refine mk (C.biUnion fun Y => A.image (· ∪ Y)) _ (fun _ m => ?_) ?_
   · rcases Finset.mem_biUnion.mp m with ⟨_, y, m⟩; rcases Finset.mem_image.mp m with ⟨_, x, rfl⟩
     exact Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.mem_powerset.mp (a x)) (Finset.mem_powerset.mp (c y)))
   · rw [Finset.sup_biUnion, (hF c).2 (hF a).1]; refine Finset.sup_congr rfl fun Y y => ?_
     rw [Finset.sup_image, inf_comm, (hF a).2 (hT (Finset.mem_powerset.mp (c y)))]
     exact Finset.sup_congr rfl fun _ _ => by simp [g, Finset.inf_union, inf_comm]
 · rcases mf u with ⟨A, a, rfl⟩; rcases mf v with ⟨C, c, rfl⟩
   exact mk (A ∪ C) _ (Finset.union_subset a c) Finset.sup_union
 · rcases mf u with ⟨_, a, rfl⟩; rcases mf v with ⟨_, c, rfl⟩; rcases mf w with ⟨_, d, rfl⟩
   exact d1 _ (hF a).1 _ (hF c).1 _ (hF d).1

private lemma wlat_g {n : ℕ} (L : Finset (Submodule ℂ (Fin n → ℂ))) (bL : ⊥ ∈ L)
    (hi : ∀ U ∈ L, ∀ V ∈ L, U ⊓ V ∈ L) (hs : ∀ U ∈ L, ∀ V ∈ L, U ⊔ V ∈ L)
    (dL : IsDistributiveSubspaceSet (L : Set (Submodule ℂ (Fin n → ℂ)))) :
    ∃ (J : Finset (Submodule ℂ (Fin n → ℂ))) (C : J → Submodule ℂ _),
      (∀ U, C U ≤ U.1) ∧ (∀ W ∈ L, W ≤ ⨆ (U : J) (_ : U.1 ≤ W), C U) ∧
      ∀ c : J → _, (∀ U, c U ∈ C U) → ∑ U, c U = 0 → ∀ U, c U = 0 := by
 have q S : S ⊆ L → (⨆ V ∈ S, V) ∈ L ∧ ∀ U ∈ L, U ⊓ (⨆ V ∈ S, V) = ⨆ V ∈ S, U ⊓ V := by
  induction S using Finset.cons_induction with
  | empty => exact fun _ => ⟨by simpa using bL, fun _ _ => by simp⟩
  | cons a S _ ih =>
   intro s; rcases ih fun _ h => s (Finset.mem_cons_of_mem h) with ⟨m, d⟩
   have ha := s (Finset.mem_cons_self a S)
   simp only [Finset.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
   exact ⟨hs _ ha _ m, fun U u => by rw [dL U u a ha _ m, d U u]⟩
 let r : Submodule ℂ (Fin n → ℂ) → Submodule ℂ (Fin n → ℂ) :=
  fun U => ⨆ V ∈ wlat_f (· < U) L, V
 let J := wlat_f (fun U => r U < U) L
 have ex (U : J) : ∃ C, C ≤ U.1 ∧ r U.1 ⊓ C = ⊥ ∧ r U.1 ⊔ C = U.1 := by
  obtain ⟨K, a⟩ := Submodule.exists_isCompl ((r U.1).comap U.1.subtype)
  refine ⟨K.map U.1.subtype, U.1.map_subtype_le K, ?_,
   le_antisymm (sup_le (iSup₂_le fun _ h => (wlat_m.mp h).2.le)
    (U.1.map_subtype_le K)) fun x hx => ?_⟩
  · rw [eq_bot_iff]; rintro _ ⟨h, y, k, rfl⟩
    have m : y ∈ (r U.1).comap U.1.subtype ⊓ K := ⟨h, k⟩
    rw [a.inf_eq_bot, Submodule.mem_bot] at m; simp [m]
  · obtain ⟨a, ha, b, k, e⟩ := Submodule.mem_sup.mp
     (by rw [a.sup_eq_top]; trivial : (⟨x, hx⟩ : U.1) ∈ _)
    exact Submodule.mem_sup.mpr ⟨a, ha, b, ⟨b, k, rfl⟩, congrArg Subtype.val e⟩
 let C := fun U => (ex U).choose; have y := fun U => (ex U).choose_spec
 have p k : ∀ W ∈ L, Module.finrank ℂ ↥W ≤ k → W ≤ ⨆ (U : J) (_ : U.1 ≤ W), C U := by
  induction k with
  | zero => intro W _ h; rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)]; exact bot_le
  | succ k ih =>
   intro W w x; have hr : r W ≤ ⨆ (U : J) (_ : U.1 ≤ W), C U := iSup₂_le fun V h => by
    rcases wlat_m.mp h with ⟨v, lt⟩
    exact (ih V v (Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt lt).trans_le x))).trans
     (iSup₂_le fun U u => le_iSup₂ (f := fun (U : J) (_ : U.1 ≤ W) => C U) U (u.trans lt.le))
   by_cases lt : r W < W
   · exact (y ⟨W, wlat_m.mpr ⟨w, lt⟩⟩).2.2.symm.le.trans (sup_le hr
      (le_iSup₂ (f := fun (U : J) (_ : U.1 ≤ W) => C U) ⟨W, wlat_m.mpr ⟨w, lt⟩⟩ le_rfl))
   · exact (of_not_not fun h =>
      lt (lt_of_le_of_ne (iSup₂_le fun _ m => (wlat_m.mp m).2.le) fun e => h e.ge)).trans hr
 refine ⟨J, C, fun U => (y U).1, fun W w => p _ W w le_rfl, fun c hc z O => ?_⟩
 by_contra h0; obtain ⟨U, a, b⟩ := (wlat_f (c · ≠ 0) Finset.univ).exists_max_image
  (fun V : J => Module.finrank ℂ ↥V.1) ⟨O, wlat_m.mpr ⟨Finset.mem_univ O, h0⟩⟩
 rcases wlat_m.mp U.2 with ⟨u, t⟩; let S := wlat_f (fun V => ¬(U.1 ≤ V)) J
 have o : S ⊆ L := fun _ h => (wlat_m.mp (wlat_m.mp h).1).1
 let _ := Classical.decEq J
 have f : c U ∈ ⨆ V ∈ S, V := by
  rw [eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ c (Finset.mem_univ U)).trans z)]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun V v => ?_)
  by_cases z : c V = 0; · simp [z]
  exact le_iSup₂ (f := fun W _ => W) V.1 (wlat_m.mpr ⟨V.2, fun le => not_lt_of_ge
   (b V (wlat_m.mpr ⟨Finset.mem_univ V, z⟩)) (Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le fun e => (Finset.mem_erase.mp v).1 (Subtype.ext e.symm)))⟩)
   ((y V).1 (hc V))
 rcases q S o with ⟨i, j⟩
 have l : U.1 ⊓ (⨆ V ∈ S, V) < U.1 := lt_of_le_of_ne inf_le_left fun e =>
  not_le_of_gt t <| (e.symm.trans (j U.1 u)).le.trans <| iSup₂_le fun V v =>
   le_iSup₂ (f := fun W _ => W) (U.1 ⊓ V) (wlat_m.mpr ⟨hi _ u _ (o v),
    lt_of_le_of_ne inf_le_left fun h => (wlat_m.mp v).2 (inf_eq_left.mp h)⟩)
 have r : c U ∈ r U.1 ⊓ C U :=
  ⟨le_iSup₂ (f := fun W _ => W) _ (wlat_m.mpr ⟨hi _ u _ i, l⟩) ⟨(y U).1 (hc U), f⟩, hc U⟩
 rw [(y U).2.1, Submodule.mem_bot] at r; exact (wlat_m.mp a).2 r

/-- Alignment iff blown-up sublattice distributivity. -/
theorem isCoordinateAligned_iff_distributive {n : ℕ}
    (G : Finset (Submodule ℂ (Fin n → ℂ))) :
    IsCoordinateAligned G ↔
      IsDistributiveSubspaceSet
        (generatedSublattice (blownUpLocus G : Set (Submodule ℂ (Fin n → ℂ)))) := by
 refine ⟨fun ⟨b, hb⟩ => ?_, fun hd => ?_⟩
 · let f := fun S : Finset (Fin n) => Submodule.span ℂ (b '' (S : Set _))
   have su A B : f (A ∪ B) = f A ⊔ f B := by
    simp only [f, Finset.coe_union, Set.image_union, Submodule.span_union]
   have si A B : f (A ∩ B) = f A ⊓ f B := Submodule.ext fun _ => by
    simp only [f, Submodule.mem_inf, wlat_p, Finset.mem_inter, not_and_or, or_imp, forall_and]
   have sb {X} (h : X ∈ generatedSublattice (blownUpLocus G : Set _)) : ∃ S, X = f S :=
    h (fun Y => ∃ S, Y = f S) (fun _ m => hb _ (wlat_m.mp m).1 (wlat_m.mp m).2.1)
     (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; exact ⟨_, (su _ _).symm⟩)
     (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; exact ⟨_, (si _ _).symm⟩)
   intro _ u _ v _ w; rcases sb u with ⟨_, rfl⟩; rcases sb v with ⟨_, rfl⟩
   rcases sb w with ⟨_, rfl⟩; rw [← su, ← si, Finset.inter_union_distrib_left, su, si, si]
 · obtain ⟨L, a, t, s, i, o, d⟩ := wlat_d (blownUpLocus G) hd
   obtain ⟨J, C, y, p, q⟩ := wlat_g L a i o d
   let f (U : J) := Module.finBasis ℂ ↥(C U); let I := Σ U : J, Fin (Module.finrank ℂ ↥(C U))
   let v (x : I) := (f x.1 x.2).1
   have l : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun g h ⟨U, k⟩ => by
    rw [Fintype.sum_sigma] at h
    refine Fintype.linearIndependent_iff.mp (f U).linearIndependent (g ⟨U, ·⟩) (Subtype.ext ?_) k
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, ZeroMemClass.coe_zero] using
     q (fun V => ∑ j, g ⟨V, j⟩ • (f V j).1)
      (fun V => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (f V j).2) h U
   have r (U : J) (R : Set I) (m : ∀ k, (⟨U, k⟩ : I) ∈ R) : C U ≤ Submodule.span ℂ (v '' R) :=
    fun x u => by
     have e := congrArg (·.1) ((f U).sum_repr ⟨x, u⟩)
     simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at e
     exact e ▸ Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨U, k⟩, m k, rfl⟩)
   let b := Module.Basis.mk l <| (p ⊤ t).trans <|
    iSup₂_le fun U _ => Set.image_univ ▸ r U _ fun _ => trivial
   let e : I ≃ Fin n := Fintype.equivFinOfCardEq (by simp [← Module.finrank_eq_card_basis b])
   exact ⟨b.reindex e, fun X g c => if z : X = ⊥ then ⟨∅, by simp [z]⟩ else
    ⟨wlat_f (fun k => (e.symm k).1.1 ≤ X) .univ, le_antisymm
     ((p X (s X (wlat_m.mpr ⟨g, c, z⟩))).trans <| iSup₂_le fun U u =>
      (r U {x | x.1.1 ≤ X} fun _ => u).trans <| Submodule.span_mono <| by
       rintro _ ⟨x, h, rfl⟩; exact ⟨e x, wlat_m.mpr ⟨by simp, by simpa using h⟩, by simp [b]⟩)
     (Submodule.span_le.mpr <| by
      rintro _ ⟨k, h, rfl⟩; simpa [b] using (wlat_m.mp h).2 (y _ (f _ _).2))⟩⟩

/-- Distributive-sublattice criterion: `Y_{A, G}` is a projective toric variety if and only if
the sublattice of `Submodule C (C^n)` generated by the blown-up locus `G_{bl}` is distributive. -/
theorem wonderfulCompactification_isToric_iff_distributive {n : ℕ} (hn : 1 ≤ n)
    {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
    (hG : IsBuildingSet A G) :
    IsProjectiveToricVariety (wonderfulCompactification A G) ↔
      IsDistributiveSubspaceSet
        (generatedSublattice (blownUpLocus G : Set (Submodule ℂ (Fin n → ℂ)))) :=
  (wonderfulCompactification_isToric_iff n hn A G hA hG).trans
    (isCoordinateAligned_iff_distributive G)

private lemma wlat_v {V} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h : Module.finrank ℂ V = 1) (p q : Projectivization ℂ V) : p = q :=
  have t (r : Projectivization ℂ V) :=
   Submodule.eq_top_of_finrank_eq (r.finrank_submodule.trans h.symm)
  Projectivization.submodule_injective ((t p).trans (t q).symm)

private lemma wlat_w {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))} {X} (xG : X ∈ G) (ht : X ≠ ⊤)
    (hn : X ∉ blownUpLocus G) (hb : X ≠ ⊥) : Module.finrank ℂ (_ ⧸ X) = 1 := by
 have := (Submodule.finrank_lt_finrank_of_lt ht.lt_top).trans_eq (wlat_t n)
 have := (Submodule.finrank_quotient_add_finrank X).trans (wlat_r n)
 have : ¬2 ≤ n - Module.finrank ℂ ↥X := fun h => hn (wlat_m.mpr ⟨xG, h, hb⟩); omega

private noncomputable def wlat_a {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (h2 : ∀ X ∈ G2, X ≠ ⊤) (hb : blownUpLocus G2 ⊆ blownUpLocus G1)
    (y : AmbientProduct G1) : AmbientProduct G2 :=
 (y.1, fun X => if c1 : X.1 ∈ blownUpLocus G2 then y.2 ⟨X.1, (wlat_m.mp (hb c1)).1⟩
  else if c2 : X.1 = ⊥ then
   Projectivization.map X.1.mkQ (LinearMap.ker_eq_bot.mp (X.1.ker_mkQ.trans c2)) y.1
  else Projectivization.mk'' ⊤ ((finrank_top ℂ _).trans
   (wlat_w X.2 (h2 _ X.2) c1 c2)))

private lemma wlat_o {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (h2 : ∀ X ∈ G2, X ≠ ⊤) (hb : blownUpLocus G2 ⊆ blownUpLocus G1) :
    let t := fun G : Finset (Submodule ℂ (Fin n → ℂ)) => @instTopologicalSpaceProd _ _
      (@instTopologicalSpaceQuotient _ _ inferInstance) (@Pi.topologicalSpace _ _ fun X : G =>
        @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ (_ ⧸ X.1)) inferInstance)
    @Continuous _ _ (t G1) (t G2) (wlat_a h2 hb) := by
 let _ : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
  @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ _) inferInstance
 let _ (X : G1) : TopologicalSpace (Projectivization ℂ (_ ⧸ X.1)) :=
  @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ _) inferInstance
 let _ (X : G2) : TopologicalSpace (Projectivization ℂ (_ ⧸ X.1)) :=
  @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ _) inferInstance
 refine Continuous.prodMk continuous_fst (continuous_pi fun X => ?_); split_ifs with c1 c2
 · exact (continuous_apply (⟨X.1, (wlat_m.mp (hb c1)).1⟩ : G1)).comp continuous_snd
 · have cm : Continuous fun v : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ (X.1.mkQ v.1)
     fun h => v.2 ((Submodule.mem_bot ℂ).mp (c2 ▸ (Submodule.Quotient.mk_eq_zero _).mp h)) :=
    continuous_quot_mk.comp ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _)
   exact (cm.quotient_lift _).comp continuous_fst
 · exact continuous_const

private lemma wlat_x {V} {m : ℕ} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (hs : ∀ c : ℂ, Continuous fun v : V => c • v) (e : V ≃ₗ[ℂ] Fin m → ℂ) (he : Continuous e) :
    @T2Space (Projectivization ℂ V) (@instTopologicalSpaceQuotient _ _ inferInstance) := by
 let _ : TopologicalSpace (Projectivization ℂ V) := @instTopologicalSpaceQuotient _ _ inferInstance
 let q : {v : V // v ≠ 0} → Projectivization ℂ V := fun v => Projectivization.mk ℂ v.1 v.2
 have qo : IsOpenMap q := fun U hU => isOpen_coinduced.mpr <| by
  convert isOpen_iUnion fun c : ℂˣ => (((hs c).comp continuous_subtype_val).subtype_mk
   fun x : {v : V // v ≠ 0} => smul_ne_zero c.ne_zero x.2).isOpen_preimage _ hU
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion]
  refine ⟨fun ⟨y, m, e⟩ => ?_, fun ⟨c, m⟩ =>
   ⟨_, m, (Projectivization.mk_eq_mk_iff ℂ _ x.1 _ x.2).mpr ⟨c, rfl⟩⟩⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ y.1 x.1 y.2 x.2).mp e
  exact ⟨c, (Subtype.ext (Units.smul_def c x.1 ▸ hc) : (⟨(c : ℂ) • x.1, _⟩ : {v : V // _}) = y) ▸ m⟩
 have qs : Function.Surjective q := fun p => ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩
 refine (@t2_iff_isClosed_diagonal (Projectivization ℂ V) _).mpr (((qo.prodMap qo).isQuotientMap
  (continuous_quot_mk.prodMap continuous_quot_mk) (qs.prodMap qs)).isClosed_preimage.mp ?_)
 rw [show Prod.map q q ⁻¹' Set.diagonal _ = ⋂ i : Fin m, ⋂ j : Fin m,
   {p : {v : V // v ≠ 0} × {v : V // v ≠ 0} | e p.1.1 i * e p.2.1 j = e p.1.1 j * e p.2.1 i} by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, Prod.map_apply, Set.mem_diagonal_iff, Set.mem_iInter,
   q, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ i j => by dsimp; rw [← hc, map_smul]; dsimp; ring, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (e.map_ne_zero_iff.mpr y.2)
  exact ⟨e x.1 j / e y.1 j, e.injective <| funext fun i => by
   rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h i j,
    mul_div_cancel_right₀ _ hj]⟩]
 exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)

private lemma wlat_y {n : ℕ} (hn : 1 ≤ n) {A1 G1 A2 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (a1 : IsEssentialArrangement A1) (g1 : IsBuildingSet A1 G1)
    (a2 : IsEssentialArrangement A2) (g2 : IsBuildingSet A2 G2)
    (p : blownUpLocus G2 ⊆ blownUpLocus G1) (q : blownUpLocus G1 ⊆ blownUpLocus G2) :
    ∀ y ∈ wonderfulCompactification A1 G1,
      wlat_a (fun _ h => (g2.1 _ h).2) p y ∈ wonderfulCompactification A2 G2 ∧
      wlat_a (fun _ h => (g1.1 _ h).2) q (wlat_a (fun _ h => (g2.1 _ h).2) p y) = y := by
 let _ := Classical.decEq (Submodule ℂ (Fin n → ℂ))
 let _ : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V],
  TopologicalSpace (Projectivization ℂ V) :=
  fun _ _ _ _ => @instTopologicalSpaceQuotient _ _ inferInstance
 dsimp only [wonderfulCompactification, AmbientProduct]
 let P1 := Projectivization ℂ (Fin n → ℂ) × ∀ X : G1, Projectivization ℂ (_ ⧸ X.1)
 let P2 := Projectivization ℂ (Fin n → ℂ) × ∀ X : G2, Projectivization ℂ (_ ⧸ X.1)
 have n2 X h := (g2.1 X h).2; have n1 X h := (g1.1 X h).2
 let φ : P1 → P2 := wlat_a n2 p; let ψ : P2 → P1 := wlat_a n1 q
 have hΦ : Continuous φ := wlat_o n2 p; have hΨ : Continuous ψ := wlat_o n1 q
 let _ : T2Space (Projectivization ℂ (Fin n → ℂ)) :=
  wlat_x continuous_const_smul (.refl ℂ _) continuous_id
 let _ : ∀ X : G1, T2Space (Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)) := fun X =>
  let e := (Module.finBasis ℂ (_ ⧸ X.1)).equivFun
  wlat_x (fun c => isQuotientMap_quot_mk.continuous_iff.mpr
   (continuous_quot_mk.comp (continuous_const_smul c))) e
   (isQuotientMap_quot_mk.continuous_iff.mpr
    (e.toLinearMap.comp X.1.mkQ).continuous_of_finiteDimensional)
 let C2 : Set P2 := complementImage A2 G2
 have l : IsClosed {y : P1 | φ y ∈ closure C2 ∧ ψ (φ y) = y} :=
  (isClosed_closure.preimage hΦ).inter (isClosed_eq (hΨ.comp hΦ) continuous_id)
 have o : ∀ {A : Finset (Submodule ℂ (Fin n → ℂ))} {X}, X ∈ intersectionLattice A ∧ X ≠ ⊤ →
     ∀ {v}, (∀ H ∈ A, v ∉ H) → Submodule.Quotient.mk v ≠ (0 : _ ⧸ X) := by
  rintro A _ ⟨⟨S, s, rfl⟩, ne⟩ v w
  obtain ⟨H, h⟩ := Finset.nonempty_of_ne_empty (s := S) fun e => ne (by simp [e])
  exact fun m => w H (s h) (iInf₂_le (f := fun K _ => K) H h
   ((Submodule.Quotient.mk_eq_zero _).mp m))
 have d : ∀ {Ga Gb : Finset (Submodule ℂ (Fin n → ℂ))} (h : ∀ X ∈ Gb, X ≠ ⊤)
     (b : blownUpLocus Gb ⊆ blownUpLocus Ga) {v} (z : v ≠ 0)
     (a : ∀ X : Ga, Submodule.Quotient.mk v ≠ (0 : _ ⧸ X.1))
     (c : ∀ X : Gb, Submodule.Quotient.mk v ≠ (0 : _ ⧸ X.1)),
     wlat_a h b (Projectivization.mk ℂ v z, fun X => Projectivization.mk ℂ _ (a X)) =
     (Projectivization.mk ℂ v z, fun X => Projectivization.mk ℂ _ (c X)) := by
  intro _ _ h b _ _ _ _; exact Prod.ext rfl <| funext fun X => by
   dsimp [wlat_a]
   split_ifs with c1 c2 <;> [rfl; rfl; exact wlat_v (wlat_w X.2 (h _ X.2) c1 c2) _ _]
 have r (R : Finset (Submodule ℂ (Fin n → ℂ))) (v u : Fin n → ℂ) (b : ∀ H ∈ R, v ∉ H ∨ u ∉ H) :
     ∀ᶠ k : ℕ in Filter.atTop, ∀ H ∈ R, v + ((k + 1 : ℕ) : ℂ)⁻¹ • u ∉ H := by
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine (R.finite_toSet.biUnion fun H m => Set.Subsingleton.finite fun a ha c hc =>
   of_not_not fun _ => ?_).subset fun _ h => by
   push Not at h; obtain ⟨H, m, x⟩ := h; exact Set.mem_biUnion m x
  have z := H.sub_mem ha hc; rw [add_sub_add_left_eq_sub, ← sub_smul] at z
  replace z := (H.smul_mem_iff (sub_ne_zero.mpr <| inv_injective.ne <|
   (Nat.cast_injective (R := ℂ)).ne (show a + 1 ≠ c + 1 by omega))).mp z
  exact (b H m).elim (fun f => f (add_sub_cancel_right v _ ▸ H.sub_mem ha (H.smul_mem _ z))) (· z)
 have f (R : Finset (Submodule ℂ (Fin n → ℂ))) : (∀ H ∈ R, H ≠ ⊤) → ∃ u, ∀ H ∈ R, u ∉ H := by
  induction R using Finset.cons_induction with
  | empty => exact fun _ => ⟨0, by simp⟩
  | cons H R _ ih =>
   intro ne; obtain ⟨u, b⟩ := ih fun _ h => ne _ (Finset.mem_cons_of_mem h)
   obtain ⟨w, hw⟩ : ∃ w, w ∉ H := by
    by_contra h; push Not at h; exact ne H (by simp) (eq_top_iff.mpr fun x _ => h x)
   obtain ⟨k, hk⟩ := (r (R.cons H ‹_›) w u fun _ m =>
    (Finset.mem_cons.mp m).elim (fun e => .inl (e ▸ hw)) (.inr ∘ b _)).exists
   exact ⟨_, hk⟩
 refine closure_minimal (fun _ ⟨v, w, _, _, e⟩ => e ▸ ?_) l
 let S := insert ⊥ (A1 ∪ A2)
 obtain ⟨u, b⟩ := f S fun H h t => (Finset.mem_insert.mp h).elim
  (fun e => by have := wlat_t n; rw [← t, e, finrank_bot] at this; omega)
  fun m => by
   have f := (Finset.mem_union.mp m).elim (a1.1 H) (a2.1 H); rw [t, wlat_t] at f; omega
 obtain ⟨K, j⟩ := Filter.eventually_atTop.mp (r S v u fun _ m => .inr (b _ m))
 let g := fun m => v + ((m + K + 1 : ℕ) : ℂ)⁻¹ • u
 have k m : g m ≠ 0 := by simpa [g] using j (m + K) (by omega) ⊥ (by simp [S])
 have i1 m (X : G1) := o (g1.1 X.1 X.2) fun _ h => j (m + K) (by omega) _ (by simp [S, h])
 have t : Filter.Tendsto g Filter.atTop (nhds v) := by
  have z : Filter.Tendsto (fun m : ℕ => ((m + (K + 1) : ℕ) : ℂ)⁻¹) Filter.atTop (nhds 0) :=
   tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Function.comp_def, norm_inv, Complex.norm_natCast] using tendsto_inv_atTop_zero.comp
     (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat _)))
  simpa [g, Nat.add_assoc] using (tendsto_const_nhds (x := v)).add (z.smul tendsto_const_nhds)
 refine l.mem_of_tendsto ((continuous_quot_mk.continuousAt.tendsto.comp
  ((tendsto_subtype_rng (f := fun m => ⟨g m, k m⟩)).mpr t)).prodMk_nhds (tendsto_pi_nhds.mpr
  fun X => continuous_quot_mk.continuousAt.tendsto.comp ((tendsto_subtype_rng (f := fun m =>
   ⟨X.1.mkQ (g m), i1 m X⟩)).mpr
   ((continuous_quot_mk : Continuous X.1.mkQ).continuousAt.tendsto.comp t))))
  (Filter.Eventually.of_forall fun m => ?_)
 have v2 H (h : H ∈ A2) : g m ∉ H := j (m + K) (by omega) _ (by simp [S, h])
 have i2 (X : G2) := o (g2.1 X.1 X.2) v2; have d1 := d n2 p (k m) (i1 m) i2
 exact ⟨subset_closure ⟨_, k m, v2, i2, d1⟩, (congrArg ψ d1).trans (d n1 q (k m) i2 (i1 m))⟩

private lemma wlat_z {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    {Y1 : Set (AmbientProduct G1)} {Y2 : Set (AmbientProduct G2)} (h2 : ∀ X ∈ G2, X ≠ ⊤)
    (hb : blownUpLocus G2 ⊆ blownUpLocus G1) (f : Y1 → Y2)
    (hf : ∀ y : Y1, (f y).1 = wlat_a h2 hb y.1) : IsRegularSubvarietyMap Y1 Y2 f := by
 let _ := Classical.decEq (ChartVar 0 n G1)
 have i : IsMultiHomog (1 : MvPolynomial (ChartVar 0 n G1) ℂ) 0 0 := fun m r => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at r
  exact if h : 0 = m then h ▸ ⟨Finset.sum_eq_zero fun _ _ => rfl,
   fun _ => Finset.sum_eq_zero fun _ _ => rfl⟩ else absurd (if_neg h) r
 let c1 : QuotientCoords G1 := fun _ => (Module.finBasis ℂ _).equivFun
 let c2 : QuotientCoords G2 := fun _ => (Module.finBasis ℂ _).equivFun
 refine ⟨c1, c2, fun y0 => ?_⟩
 have o (P : MvPolynomial (ChartVar 0 n G1) ℂ)
     (h : evalChart c1 1 y0.1.1.rep (fun X => (y0.1.2 X).rep) P ≠ 0) : ChartNonzero c1 P 1 y0.1 :=
  ⟨_, y0.1.1.rep_nonzero, _, fun X => (y0.1.2 X).rep_nonzero,
   Prod.ext y0.1.1.mk_rep.symm (funext fun X => (y0.1.2 X).mk_rep.symm), h⟩
 have u := o 1 (by simp [evalChart])
 have l : ∀ {m} (α : (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ), Function.Injective α →
     ∃ F : Fin m → MvPolynomial (ChartVar 0 n G1) ℂ, (∀ k, IsMultiHomog (F k) 1 0) ∧
      (∃ k, ChartNonzero c1 (F k) 1 y0.1) ∧
      ∀ v w, (fun k => evalChart c1 1 v w (F k)) = α v := fun α hi => by
  let x := fun i : Fin n => (Sum.inr (Sum.inl i) : ChartVar 0 n G1)
  let F := fun k => ∑ i, MvPolynomial.C (α (Pi.single i 1) k) * MvPolynomial.X (x i)
  have q v w k : evalChart c1 1 v w (F k) = α v k := by
   refine (_root_.map_sum (MvPolynomial.eval _) _ _).trans ?_
   conv_rhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℂ) from
    funext fun j => by simp [Pi.single_apply], map_sum, Finset.sum_apply]
   exact Finset.sum_congr rfl fun i _ => (RingHom.map_mul _ _ _).trans
    ((congrArg₂ (· * ·) (MvPolynomial.eval_C _) (MvPolynomial.eval_X _)).trans
     (by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]))
  obtain ⟨j, d⟩ := Function.ne_iff.mp (map_zero α ▸ hi.ne y0.1.1.rep_nonzero)
  refine ⟨F, fun k m r => ?_, ⟨j, o _ (by rwa [q])⟩, fun v w => funext (q v w)⟩
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum r) with ⟨i, _, s⟩
  have h0 := MvPolynomial.mem_support_iff.mpr <| right_ne_zero_of_mul <|
   (MvPolynomial.coeff_C_mul ..).symm.trans_ne (MvPolynomial.mem_support_iff.mp s)
  rcases Finset.mem_singleton.mp (MvPolynomial.support_X (R := ℂ) (n := x i) ▸ h0)
  exact ⟨(Finset.sum_eq_single i (fun j _ h => Finsupp.single_eq_of_ne fun e =>
    h (Sum.inl.inj (Sum.inr.inj e))) (by simp)).trans Finsupp.single_eq_same,
   fun _ => Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne nofun⟩
 refine ⟨?_, fun X => ?_⟩
 · obtain ⟨F, t, d, q⟩ := l LinearMap.id fun _ _ => id
   refine ⟨0, 0, 1, 1, 0, F, i, t, u, d, fun y _ v hv w _ e a => ?_⟩
   rw [hf y]; dsimp only [wlat_a]; rw [congrArg Prod.fst e]
   exact (Projectivization.mk_eq_mk_iff ℂ v _ hv a).mpr ⟨1, (one_smul ℂ _).trans (q v w)⟩
 · by_cases b : X.1 ∈ blownUpLocus G2
   · let Z : G1 := ⟨X.1, (wlat_m.mp (hb b)).1⟩
     let p := fun k => (Sum.inr (Sum.inr ⟨Z, k⟩) : ChartVar 0 n G1)
     obtain ⟨j, d⟩ := Function.ne_iff.mp ((c1 Z).map_ne_zero_iff.mpr (y0.1.2 Z).rep_nonzero)
     refine ⟨0, 0, 1, 0, fun W => @ite _ (W = Z) (Classical.dec _) 1 0,
      fun k => MvPolynomial.X (p k), i, fun k m r => ?_, u,
      ⟨j, o _ ((MvPolynomial.eval_X (p j)).trans_ne d)⟩,
      fun y _ v _ w hw e a => ?_⟩
     · rcases Finset.mem_singleton.mp (MvPolynomial.support_X (R := ℂ) (n := p k) ▸ r)
       refine ⟨Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne nofun, fun W => ?_⟩
       rcases eq_or_ne W Z with rfl | ne
       · dsimp only; rw [@if_pos _ (Classical.dec _) rfl]
         exact (Finset.sum_eq_single (f := fun j => Finsupp.single (p k) (1 : ℕ) (p j)) k
          (fun _ _ h => Finsupp.single_eq_of_ne fun e =>
           h (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2))
          fun h => absurd (Finset.mem_univ k) h).trans Finsupp.single_eq_same
       · dsimp only; rw [@if_neg _ (Classical.dec _) ne]
         exact Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne fun e =>
          ne (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1
     · rw [hf y]; dsimp only [wlat_a]; rw [dif_pos b, congrFun (congrArg Prod.snd e) Z]
       exact (Projectivization.mk_eq_mk_iff ℂ (w Z) _ (hw Z) a).mpr ⟨1, by
        rw [one_smul, show (fun k => evalChart c1 1 v w (MvPolynomial.X (p k))) = c2 X (w Z)
         from funext fun _ => MvPolynomial.eval_X _, (c2 X).symm_apply_apply]⟩
   · by_cases z : X.1 = ⊥
     · obtain ⟨F, t, d, q⟩ := l ((c2 X).toLinearMap.comp X.1.mkQ)
        ((c2 X).injective.comp (LinearMap.ker_eq_bot.mp (X.1.ker_mkQ.trans z)))
       refine ⟨0, 0, 1, 1, 0, F, i, t, u, d, fun y _ v _ w _ e a => ?_⟩
       rw [hf y]; dsimp only [wlat_a]
       rw [dif_neg b, dif_pos z, congrArg Prod.fst e, Projectivization.map_mk]
       exact (Projectivization.mk_eq_mk_iff ℂ (X.1.mkQ v) _ _ a).mpr
        ⟨1, by rw [one_smul, q v w]; exact (c2 X).symm_apply_apply _⟩
     · have r := wlat_w X.2 (h2 _ X.2) b z
       exact ⟨0, 0, 1, 0, 0, fun _ => 1, i, fun _ => i, u, ⟨⟨0, by omega⟩, u⟩,
        fun _ _ _ _ _ _ _ _ => wlat_v r _ _⟩

/-- Equal blown-up loci give isomorphic models. -/
theorem biregularIso_of_eq_blownUpLocus {n : ℕ} (hn : 1 ≤ n)
    {A1 G1 A2 G2 : Finset (Submodule ℂ (Fin n → ℂ))} (hA1 : IsEssentialArrangement A1)
    (hG1 : IsBuildingSet A1 G1) (hA2 : IsEssentialArrangement A2) (hG2 : IsBuildingSet A2 G2)
    (hbl : blownUpLocus G1 = blownUpLocus G2) : IsBiregularlyIsomorphic
      (wonderfulCompactification A1 G1) (wonderfulCompactification A2 G2) := by
 have h1 := wlat_y hn hA1 hG1 hA2 hG2 hbl.symm.subset hbl.subset
 have h2 := wlat_y hn hA2 hG2 hA1 hG1 hbl.subset hbl.symm.subset
 let e : wonderfulCompactification A1 G1 ≃ wonderfulCompactification A2 G2 :=
  ⟨fun y => ⟨_, (h1 y.1 y.2).1⟩, fun y => ⟨_, (h2 y.1 y.2).1⟩,
   fun y => Subtype.ext (h1 y.1 y.2).2, fun y => Subtype.ext (h2 y.1 y.2).2⟩
 let q V [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] :=
  @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ V) inferInstance
 let t (G : Finset (Submodule ℂ (Fin n → ℂ))) := @instTopologicalSpaceProd _ _ (q (Fin n → ℂ))
  (@Pi.topologicalSpace _ _ fun X : G => q ((Fin n → ℂ) ⧸ X.1))
 have n2 X h := (hG2.1 X h).2; have n1 X h := (hG1.1 X h).2
 exact ⟨e, wlat_z n2 hbl.symm.subset e fun _ => rfl, wlat_z n1 hbl.subset e.symm fun _ => rfl,
  fun _ u => ⟨_, @IsOpen.preimage _ _ (t G1) (t G2) _ (wlat_o n2 hbl.symm.subset) _ u, rfl⟩,
  fun _ u => ⟨_, @IsOpen.preimage _ _ (t G2) (t G1) _ (wlat_o n1 hbl.subset) _ u, rfl⟩⟩

private lemma wlat_u {n : ℕ} {U H : Submodule ℂ (Fin n → ℂ)}
    (hH : Module.finrank ℂ ↥H + 1 = n) (hn : ¬(U ≤ H)) :
    Module.finrank ℂ ↥(U ⊓ H) + 1 = Module.finrank ℂ ↥U := by
 have := Submodule.finrank_lt_finrank_of_lt
  (lt_of_le_of_ne le_sup_right fun e => hn (le_sup_left.trans e.symm.le))
 have := (U ⊔ H).finrank_le.trans_eq (wlat_r n)
 have := Submodule.finrank_sup_add_finrank_inf_eq U H; omega

private lemma wlat_C {n : ℕ} {A : Finset (Submodule ℂ (Fin n → ℂ))} (a : IsEssentialArrangement A)
    {U} (h : U ∈ intersectionLattice A) (u : U ≠ ⊤) :
    ∃ W ∈ intersectionLattice A, U < W ∧ Module.finrank ℂ ↥U + 1 = Module.finrank ℂ ↥W := by
 rcases h with ⟨S, o, rfl⟩; induction S using Finset.cons_induction with
 | empty => exact absurd (by simp) u
 | cons H T _ ih =>
  have e : (⨅ K ∈ T.cons H ‹_›, K) = (⨅ K ∈ T, K) ⊓ H := by
   simp only [Finset.mem_cons, iInf_or, iInf_inf_eq, iInf_iInf_eq_left, inf_comm]
  have j : T ⊆ A := fun _ m => o (Finset.mem_cons_of_mem m)
  by_cases c : (⨅ K ∈ T, K) ≤ H
  · have k := e.trans (inf_eq_left.mpr c); obtain ⟨W, l, v, x⟩ := ih j fun y => u (k.trans y)
    exact ⟨W, l, k.trans_lt v, by rwa [k]⟩
  · exact ⟨_, ⟨T, j, rfl⟩, e.trans_lt (lt_of_le_of_ne inf_le_left
     fun k => c (k.symm.trans_le inf_le_right)),
     by rw [e]; exact wlat_u (a.1 H (o (Finset.mem_cons_self H T))) c⟩

private lemma wlat_n {n : ℕ} {A G : Finset (Submodule ℂ (Fin n → ℂ))}
    (a : IsEssentialArrangement A) (b : IsBuildingSet A G) {Z W1 W2 : Submodule ℂ (Fin n → ℂ)}
    (z : Z ∈ intersectionLattice A) (t : Z ≠ ⊤) (m1 : W1 ∈ minBuildingFactors G Z)
    (m2 : W2 ∈ minBuildingFactors G Z) (d : W1 ≠ W2) :
    n - Module.finrank ℂ ↥W1 + (n - Module.finrank ℂ ↥W2) ≤ n - Module.finrank ℂ ↥Z := by
 let _ : Fintype (minBuildingFactors G Z) := Fintype.ofFinset
  (wlat_f (· ∈ minBuildingFactors G Z) G) fun _ => wlat_m.trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
 let _ := Classical.decEq (minBuildingFactors G Z); rcases b.2 Z z t with ⟨cl, _, q⟩
 let f (V : Submodule ℂ (Fin n → ℂ)) := n - Module.finrank ℂ ↥V
 have p k : ∀ g : minBuildingFactors G Z → Submodule ℂ (Fin n → ℂ),
     (∀ Y, g Y ∈ intersectionLattice A ∧ Y.1 ≤ g Y) → ∑ Y, f (g Y) = k → k ≤ f (⨅ Y, g Y) := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
   intro g hg s; obtain ⟨O, _, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s.trans_ne (by omega))
   obtain ⟨W, l, w, x⟩ := wlat_C a (hg O).1 fun u => h0 (by dsimp only [f]; rw [u, wlat_t]; omega)
   let r Y := if Y = O then W else g Y
   have y Y : r Y ∈ intersectionLattice A ∧ Y.1 ≤ r Y :=
    if h : Y = O then by dsimp only [r]; rw [h, if_pos rfl]; exact ⟨l, (hg O).2.trans w.le⟩
    else by dsimp only [r]; rw [if_neg h]; exact hg Y
   have le : (⨅ Y, g Y) ≤ ⨅ Y, r Y := (q g r hg y).mpr fun Y =>
    if h : Y = O then by dsimp only [r]; rw [h, if_pos rfl]; exact w.le
    else by dsimp only [r]; rw [if_neg h]
   have h1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le fun e =>
    not_le_of_gt w (by simpa only [r, ↓reduceIte] using (q r g y hg).mp e.symm.le O))
   have h2 := W.finrank_le.trans_eq (wlat_r n); have h3 := (⨅ Y, r Y).finrank_le.trans_eq (wlat_r n)
   have h4 := Finset.add_sum_erase _ (fun Y => f (g Y)) (Finset.mem_univ O)
   have h5 := Finset.add_sum_erase _ (fun Y => f (r Y)) (Finset.mem_univ O)
   rw [show f (r O) = f W from congrArg f (if_pos rfl), Finset.sum_congr rfl fun Y m =>
    congrArg f (if_neg (Finset.mem_erase.mp m).1 : r Y = g Y)] at h5
   have h8 := ih r y (by rw [s, show f (g O) = f W + 1 by dsimp only [f]; omega] at h4; omega)
   dsimp only [f] at h8 ⊢; omega
 have g0 (Y : minBuildingFactors G Z) := And.intro (b.1 Y.1 Y.2.1).1 (le_refl Y.1)
 let k (Y : minBuildingFactors G Z) := f Y.1
 let a1 : minBuildingFactors G Z := ⟨W1, m1⟩; let a2 : minBuildingFactors G Z := ⟨W2, m2⟩
 have e1 := Finset.add_sum_erase _ k (Finset.mem_univ a1)
 have e2 := Finset.add_sum_erase _ k
  (Finset.mem_erase.mpr ⟨fun e : a2 = a1 => d (congrArg (·.1) e.symm), Finset.mem_univ a2⟩)
 exact ((Nat.add_le_add_left (Nat.le.intro e2) _).trans_eq e1).trans
  ((p _ _ g0 rfl).trans (Nat.sub_le_sub_left (Submodule.finrank_mono (cl _ g0).2) n))

private lemma wlat_q {n : ℕ} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {U} :
    U ∈ intersectionLattice (booleanArrangement b) ↔ ∃ K, U = wlat_h b K :=
 ⟨fun ⟨S, s, e⟩ => ⟨wlat_f (coordHyperplane b · ∈ S) .univ, e ▸ le_antisymm
  (le_iInf₂ fun _ m => iInf₂_le _ (wlat_m.mp m).2) (le_iInf₂ fun _ m => by
   obtain ⟨i, _, rfl⟩ := wlat_j.mp (s m); exact iInf₂_le _ (wlat_m.mpr ⟨Finset.mem_univ i, m⟩))⟩,
  fun ⟨K, e⟩ => ⟨wlat_i (coordHyperplane b) K, fun _ h => by
   obtain ⟨i, _, rfl⟩ := wlat_j.mp h; exact wlat_j.mpr ⟨i, Finset.mem_univ i, rfl⟩,
   e ▸ by ext; simp [wlat_h, Submodule.mem_iInf, wlat_j]⟩⟩

private lemma wlat_A {n : ℕ} (b : Module.Basis (Fin n) ℂ _) {F} (f : IsPostnikovBuildingSet F) :
    IsBuildingSet (booleanArrangement b) (booleanBuildingSet b F) := by
 refine ⟨fun Y h => ?_, fun X x _ => ?_⟩
 · rcases wlat_j.mp h with ⟨I, m, rfl⟩
   exact ⟨wlat_q.mpr ⟨I, rfl⟩, fun t =>
    (f.2.1 I m).ne_empty (wlat_e.mp (by simpa [wlat_h] using t))⟩
 · rcases wlat_q.mp x with ⟨K, rfl⟩
   let M := minBuildingFactors (booleanBuildingSet b F) (wlat_h b K)
   choose j o using fun Y : M => show ∃ J, (J ∈ F ∧ J ⊆ K ∧
       ∀ I ∈ F, I ⊆ K → J ⊆ I → I ⊆ J) ∧ Y.1 = wlat_h b J from by
    rcases Y.2 with ⟨y, k, t⟩; obtain ⟨J, l, e⟩ := wlat_j.mp y
    exact ⟨J, ⟨l, wlat_l.mp (e.symm ▸ k), fun I a c d => wlat_l.mp
     (e.symm ▸ t _ (wlat_j.mpr ⟨I, a, rfl⟩) (wlat_l.mpr c) (e ▸ wlat_l.mpr d))⟩, e.symm⟩
   let _ := Fintype.ofFinset (wlat_f (· ∈ M) (booleanBuildingSet b F)) fun _ =>
    wlat_m.trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
   have q (L : M → _) : (⨅ Y, wlat_h b (L Y)) = wlat_h b (Finset.univ.biUnion L) := by
    ext; simp only [wlat_h, Submodule.mem_iInf, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h i ⟨Y, m⟩ => h Y i m, fun h Y i m => h i ⟨Y, m⟩⟩
   have r {g : M → _} (h : ∀ Y, g Y ∈ intersectionLattice (booleanArrangement b) ∧ Y.1 ≤ g Y) :
       ∃ L : M → _, (∀ Y, L Y ⊆ j Y) ∧ (∀ Y, g Y = wlat_h b (L Y)) ∧
        (⨅ Y, g Y) = wlat_h b (Finset.univ.biUnion L) := by
    choose L l using fun Y => wlat_q.mp (h Y).1
    exact ⟨L, fun Y => wlat_l.mp ((o Y).2 ▸ l Y ▸ (h Y).2), l, (iInf_congr l).trans (q L)⟩
   refine ⟨fun _ h => ?_, fun Z z k => ?_, fun _ _ a c => ?_⟩
   · obtain ⟨L, l, _, e⟩ := r h; exact ⟨e ▸ wlat_q.mpr ⟨_, rfl⟩, e.symm ▸ wlat_l.mpr
      (Finset.biUnion_subset.mpr fun Y _ => (l Y).trans (o Y).1.2.1)⟩
   · rcases wlat_q.mp z with ⟨S, rfl⟩
     refine ⟨fun Y => wlat_h b (S ∩ j Y), fun Y => ⟨wlat_q.mpr ⟨_, rfl⟩,
      (o Y).2.symm ▸ wlat_l.mpr Finset.inter_subset_right⟩, (q _).trans (wlat_e.mpr <|
       Finset.ext fun i => ?_)⟩
     simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
     refine ⟨fun ⟨_, h, _⟩ => h, fun m => ?_⟩
     obtain ⟨J, s, x⟩ := (F.filter fun J => i ∈ J ∧ J ⊆ K).exists_max_image Finset.card
      ⟨{i}, Finset.mem_filter.mpr ⟨f.1 i, by simp [wlat_l.mp k m]⟩⟩
     rcases Finset.mem_filter.mp s with ⟨l, g, w⟩
     let Y : M := ⟨_, wlat_j.mpr ⟨J, l, rfl⟩, wlat_l.mpr w, fun _ z a c => by
      obtain ⟨I, y, rfl⟩ := wlat_j.mp z; have d := wlat_l.mp c
      exact wlat_l.mpr (Finset.eq_of_subset_of_card_le d
       (x I (Finset.mem_filter.mpr ⟨y, d g, wlat_l.mp a⟩))).ge⟩
     exact ⟨Y, m, wlat_e.mp (o Y).2 ▸ g⟩
   · obtain ⟨A, u, p, d⟩ := r a; obtain ⟨C, v, w, y⟩ := r c
     rw [d, y, wlat_l]; simp_rw [p, w, wlat_l]
     refine ⟨fun s Y i n => ?_, fun h => Finset.biUnion_mono fun Y _ => h Y⟩
     obtain ⟨W, _, m⟩ := Finset.mem_biUnion.mp (s (Finset.mem_biUnion.mpr ⟨Y, by simp, n⟩))
     have z := f.2.2 _ (o Y).1.1 _ (o W).1.1 ⟨i, Finset.mem_inter.mpr ⟨v Y n, u W m⟩⟩
     have k := Finset.union_subset (o Y).1.2.1 (o W).1.2.1
     have e := le_antisymm (Finset.subset_union_left.trans ((o W).1.2.2 _ z k (by simp)))
      (Finset.subset_union_right.trans ((o Y).1.2.2 _ z k (by simp)))
     rwa [show Y = W from Subtype.ext ((o Y).2.trans (e ▸ (o W).2.symm))]

private lemma wlat_bA {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    IsEssentialArrangement (booleanArrangement b) := ⟨fun _ h => by
  rcases wlat_j.mp h with ⟨i, _, rfl⟩; have f := wlat_c (b := b) {i}
  rw [show wlat_h b {i} = coordHyperplane b i by simp [wlat_h],
   Finset.card_singleton] at f; omega, by
  simpa [wlat_s] using show (⨅ H ∈ booleanArrangement b, H) = wlat_h b Finset.univ from
   le_antisymm (le_iInf₂ fun i _ => iInf₂_le _ (wlat_j.mpr ⟨i, by simp, rfl⟩))
    (le_iInf₂ fun _ m => by rcases wlat_j.mp m with ⟨i, _, rfl⟩; exact iInf₂_le _ (by simp))⟩

/-- Postnikov booleanization of an aligned building set. -/
theorem postnikov_booleanization {n : ℕ} (hn : 1 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
    (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (hb : ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X →
      ∃ S : Finset (Fin n), X = Submodule.span ℂ (b '' (S : Set (Fin n)))) :
    ∃ F : Finset (Finset (Fin n)), IsPostnikovBuildingSet F ∧ Finset.univ ∈ F ∧
      IsEssentialArrangement (booleanArrangement b) ∧
      IsBuildingSet (booleanArrangement b) (booleanBuildingSet b F) ∧
      blownUpLocus (booleanBuildingSet b F) = blownUpLocus G ∧
      IsBiregularlyIsomorphic (wonderfulCompactification A G)
        (wonderfulCompactification (booleanArrangement b) (booleanBuildingSet b F)) := by
 let q (X : Submodule ℂ _) := wlat_f (b · ∉ X) .univ
 have hi {X} (h : X ∈ blownUpLocus G) : X = wlat_h b (q X) ∧ 2 ≤ (q X).card := by
  rcases wlat_m.mp h with ⟨xG, hc, _⟩; obtain ⟨S, rfl⟩ := hb X xG hc
  let U := Submodule.span ℂ (b '' (S : Set _))
  have e : q U = Sᶜ := Finset.ext fun i => by
   rw [wlat_m, Finset.mem_compl]
   exact ⟨fun h m => h.2 (wlat_b.mpr m), fun h => ⟨Finset.mem_univ i, fun m => h (wlat_b.mp m)⟩⟩
  have xe : U = wlat_h b (q U) := by rw [wlat_s, e, compl_compl]
  change 2 ≤ n - Module.finrank ℂ ↥U at hc; rw [xe, wlat_c] at hc
  have : (q U).card ≤ n := by simpa using (q U).card_le_univ
  exact ⟨xe, show 2 ≤ (q U).card by omega⟩
 let F : Finset (Finset (Fin n)) :=
  insert Finset.univ (Finset.univ.image ({·}) ∪ wlat_i q (blownUpLocus G))
 have w {I} (m : I ∈ F) (u : I ≠ Finset.univ) (c : I.card ≠ 1) : ∃ X ∈ blownUpLocus G, q X = I :=
  wlat_j.mp <|
   (Finset.mem_union.mp ((Finset.mem_insert.mp m).resolve_left u)).resolve_left
   fun s => by rcases Finset.mem_image.mp s with ⟨i, _, rfl⟩; exact c (by simp)
 have s1 {I J : Finset (Fin n)} (c : I.card = 1) : (I ∩ J).Nonempty → I ⊆ J := fun ⟨_, k⟩ => by
  obtain ⟨_, rfl⟩ := Finset.card_eq_one.mp c
  simp [Finset.mem_singleton.mp (Finset.mem_inter.mp k).1 ▸ (Finset.mem_inter.mp k).2]
 have t : IsPostnikovBuildingSet F := ⟨fun i => by simp [F], fun I m =>
   if u : I = Finset.univ then u ▸ ⟨⟨0, hn⟩, by simp⟩ else Finset.card_pos.mp <|
    if c : I.card = 1 then by omega else by obtain ⟨_, x, rfl⟩ := w m u c; have := (hi x).2; omega,
  fun I a J d g => if u : I ∪ J = Finset.univ then by simp [u, F]
   else if c1 : I.card = 1 then by rwa [Finset.union_eq_right.mpr (s1 c1 g)]
   else if c2 : J.card = 1 then by
    rwa [Finset.union_eq_left.mpr (s1 c2 (Finset.inter_comm I J ▸ g))]
   else by
    obtain ⟨X, hX, rfl⟩ := w a (fun e => u (by simp [e])) c1
    obtain ⟨Y, hY, rfl⟩ := w d (fun e => u (by simp [e])) c2
    let _ := Classical.decEq (Submodule ℂ (Fin n → ℂ))
    have o : X ⊓ Y = wlat_h b (q X ∪ q Y) := by
     conv_lhs => rw [(hi hX).1, (hi hY).1]
     ext; simp [wlat_h, Submodule.mem_iInf, or_imp, forall_and]
    have p : Module.finrank ℂ ↥(X ⊓ Y) = n - (q X ∪ q Y).card := by rw [o, wlat_c]
    have : (q X ∪ q Y).card < n := by
     simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr u)
    have : 2 ≤ (q X ∪ q Y).card := (hi hX).2.trans (Finset.card_le_card Finset.subset_union_left)
    rcases (hG.1 X (wlat_m.mp hX).1).1 with ⟨A1, s1, e1⟩
    rcases (hG.1 Y (wlat_m.mp hY).1).1 with ⟨A2, s2, e2⟩
    have l : X ⊓ Y ∈ intersectionLattice A := ⟨_, Finset.union_subset s1 s2, by
     simp [e1, e2, iInf_or, iInf_inf_eq]⟩
    have r {U} (u : U ∈ G) (z : X ⊓ Y ≤ U) : ∃ W ∈ minBuildingFactors G (X ⊓ Y), W ≤ U := by
     obtain ⟨W, h, m⟩ := (wlat_f (fun W => X ⊓ Y ≤ W ∧ W ≤ U) G).exists_min_image
      (Module.finrank ℂ ↥·) ⟨_, wlat_m.mpr ⟨u, z, le_rfl⟩⟩; rcases wlat_m.mp h with ⟨g, c, d⟩
     exact ⟨W, ⟨g, c, fun V a x y => (Submodule.eq_of_le_of_finrank_eq y (by
      have := Submodule.finrank_mono y; have := m V (wlat_m.mpr ⟨a, x, y.trans d⟩); omega)).ge⟩, d⟩
    obtain ⟨W1, m1, l1⟩ := r (wlat_m.mp hX).1 inf_le_left
    obtain ⟨W2, m2, l2⟩ := r (wlat_m.mp hY).1 inf_le_right
    have z : W1 = W2 := of_not_not fun ne => by
     have := wlat_n hA hG l (fun t => by rw [t, wlat_t] at p; omega) m1 m2 ne
     have f1 := Submodule.finrank_mono l1; have f2 := Submodule.finrank_mono l2
     rw [(hi hX).1, wlat_c] at f1; rw [(hi hY).1, wlat_c] at f2
     have := Finset.card_union_add_card_inter (q X) (q Y)
     have := Finset.one_le_card.mpr g; omega
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (wlat_j.mpr ⟨X ⊓ Y,
     wlat_m.mpr ⟨le_antisymm m1.2.1 (le_inf l1 (z ▸ l2)) ▸ m1.1, by omega,
      fun e => by rw [e, finrank_bot] at p; omega⟩, Finset.ext fun i => by
      simp only [q, wlat_m, Finset.mem_univ, true_and, Finset.mem_union,
       Submodule.mem_inf, not_and_or]⟩))⟩
 have bA := wlat_bA hn b
 have bG := wlat_A b t
 have v : blownUpLocus (booleanBuildingSet b F) = blownUpLocus G := Finset.ext fun Y => ⟨fun h =>
  by rcases wlat_m.mp h with ⟨y, hc, ne⟩; obtain ⟨I, m, rfl⟩ := wlat_j.mp y
     change 2 ≤ n - Module.finrank ℂ ↥(wlat_h b I) at hc; rw [wlat_c] at hc
     have : I.card ≤ n := by simpa using I.card_le_univ
     obtain ⟨_, x, rfl⟩ := w m (fun e => ne (by change wlat_h b I = ⊥; rw [e, wlat_s]; simp))
      (by omega); change wlat_h b _ ∈ _; rwa [← (hi x).1],
  fun h => wlat_m.mpr ⟨wlat_j.mpr ⟨_, by simp [F, wlat_j.mpr ⟨Y, h, rfl⟩], (hi h).1.symm⟩,
   (wlat_m.mp h).2⟩⟩
 exact ⟨F, t, Finset.mem_insert_self _ _, bA, bG, v,
  biregularIso_of_eq_blownUpLocus hn hA hG bA bG v.symm⟩

private lemma wlat_B {n : ℕ} {B : Finset (Submodule ℂ (Fin n → ℂ))}
    (c : ∀ H ∈ B, Module.finrank ℂ ↥H + 1 = n) (h : B.card = n) (z : ⨅ H ∈ B, H = ⊥) :
    ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      (∀ i, coordHyperplane b i ∈ B) ∧ B = booleanArrangement b := by
 let e : Fin n ≃ B := (Fintype.equivFinOfCardEq (by simpa using h)).symm
 have l (S : Finset (Fin n)) : n - Module.finrank ℂ ↥(S.inf fun j => (e j).1) ≤ S.card := by
  induction S using Finset.cons_induction with
  | empty => rw [Finset.inf_empty, wlat_t]; simp
  | cons j S _ ih =>
   rw [Finset.inf_cons, Finset.card_cons]
   have := Submodule.finrank_sup_add_finrank_inf_eq (e j).1 (S.inf fun k => (e k).1)
   have := (Submodule.finrank_le ((e j).1 ⊔ S.inf fun k => (e k).1)).trans_eq (wlat_r n)
   have := c (e j).1 (e j).2; omega
 choose v p using fun i : Fin n => show ∃ v, v ∉ (e i).1 ∧ ∀ j ≠ i, v ∈ (e j).1 from by
  have q := l (Finset.univ.erase i)
  rw [Finset.card_erase_of_mem (by simp), Finset.card_fin] at q; have := i.2
  obtain ⟨v, x, y⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
   fun u : (Finset.univ.erase i).inf (fun j => (e j).1) = ⊥ => by rw [u, finrank_bot] at q; omega
  have k j (d : j ≠ i) : v ∈ (e j).1 :=
   Finset.inf_le (f := fun k => (e k).1) (Finset.mem_erase.mpr ⟨d, Finset.mem_univ j⟩) x
  refine ⟨v, fun u => y ((Submodule.mem_bot ℂ).mp (z ▸ by
   simp only [Submodule.mem_iInf]; intro H m; obtain ⟨j, r⟩ := e.surjective ⟨H, m⟩
   rw [← show (e j).1 = H from congrArg (·.1) r]; exact (eq_or_ne j i).elim (· ▸ u) (k j))), k⟩
 have q : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun a u i =>
  of_not_not fun o => (p i).1 ((Submodule.smul_mem_iff _ o).mp <|
   eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ (fun j => a j • v j)
    (by simp)).trans u) ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun j m =>
     Submodule.smul_mem _ _ ((p j).2 i (Finset.mem_erase.mp m).1.symm)))
 let b := Module.Basis.mk q (Submodule.eq_top_of_finrank_eq (by simp [finrank_span_eq_card q])).ge
 have d j : wlat_h b {j} = coordHyperplane b j := by simp [wlat_h]
 have w j : coordHyperplane b j = (e j).1 := Submodule.eq_of_le_of_finrank_eq
  (by rw [← d j, wlat_s, Submodule.span_le]; rintro _ ⟨i, m, rfl⟩
      simpa [b] using (p i).2 j (Ne.symm (by simpa using m)))
  (by have f := wlat_c (b := b) {j}; have := c _ (e j).2; have := j.2
      rw [d j, Finset.card_singleton] at f; omega)
 refine ⟨b, fun i => (w i).symm ▸ (e i).2, Finset.ext fun H => ⟨fun m => wlat_j.mpr
  ⟨e.symm ⟨H, m⟩, by simp, (w _).trans (congrArg (·.1) (e.apply_symm_apply _))⟩,
  fun m => by rcases wlat_j.mp m with ⟨j, _, rfl⟩; exact (w j).symm ▸ (e j).2⟩⟩

/-- Alignment dichotomy for `maximalBuildingSet`. -/
theorem maximalBuildingSet_aligned_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) :
    IsBuildingSet A (maximalBuildingSet A) ∧
      (3 ≤ n → (IsCoordinateAligned (maximalBuildingSet A) ↔ A.card = n)) ∧
      (n ≤ 2 → IsCoordinateAligned (maximalBuildingSet A)) := by
 have mb {X} : X ∈ maximalBuildingSet A ↔ X ∈ intersectionLattice A ∧ X ≠ ⊤ :=
  wlat_m.trans (and_congr_left' (wlat_j.trans (by simp [intersectionLattice, eq_comm])))
 refine ⟨⟨fun _ => mb.mp, fun X xL xn => ?_⟩, fun n3 => ⟨?_, fun hc => ?_⟩, fun n2 =>
  ⟨Pi.basisFun ℂ _, fun X _ _ =>
   ⟨∅, by simp [Submodule.finrank_eq_zero.mp (by omega : Module.finrank ℂ ↥X = 0)]⟩⟩⟩
 · let x : minBuildingFactors _ X := ⟨X, mb.mpr ⟨xL, xn⟩, le_rfl, fun _ _ h _ => h⟩
   have u (Y : minBuildingFactors _ X) : Y = x :=
    Subtype.ext (le_antisymm (Y.2.2.2 X x.2.1 le_rfl Y.2.2.1) Y.2.2.1)
   have eq (f : minBuildingFactors _ X → Submodule ℂ (Fin n → ℂ)) : (⨅ Y, f Y) = f x :=
    le_antisymm (iInf_le f x) (le_iInf fun Y => by rw [u Y])
   exact ⟨fun f h => eq f ▸ h x, fun Z z h => ⟨fun _ => Z, fun Y => ⟨z, u Y ▸ h⟩, eq _⟩,
    fun f g _ _ => by rw [eq, eq]; exact ⟨fun h Y => u Y ▸ h, fun h => h x⟩⟩
 · rintro ⟨b0, c0⟩; let _ := Classical.decEq (Submodule ℂ (Fin n → ℂ))
   have st k : k ≤ n → ∃ B ⊆ A, B.card = k ∧ Module.finrank ℂ ↥(B.inf id) + k = n := by
    induction k with
    | zero => exact fun _ => ⟨∅, by simp, rfl, by rw [Finset.inf_empty, wlat_t, add_zero]⟩
    | succ k ih =>
     intro _; obtain ⟨B, u, c, f⟩ := ih (by omega)
     obtain ⟨H, v, w⟩ : ∃ H ∈ A, ¬(B.inf id ≤ H) := by
      by_contra h; push Not at h
      rw [eq_bot_iff.mpr ((le_iInf₂ h).trans hA.2.le), finrank_bot] at f; omega
     have := wlat_u (hA.1 H v) w
     refine ⟨insert H B, Finset.insert_subset v u, by
      rw [Finset.card_insert_of_notMem fun m => w (Finset.inf_le m), c], ?_⟩
     rw [Finset.inf_insert, id, inf_comm]; omega
   obtain ⟨B, u, c, f⟩ := st n le_rfl; obtain ⟨b, d, _⟩ := wlat_B (fun _ h => hA.1 _ (u h)) c
    (Submodule.finrank_eq_zero.mp
     (by rw [show (⨅ H ∈ B, H) = B.inf id by simp [Finset.inf_eq_iInf]]; omega))
   have g i := u (d i); let R := (Finset.univ : Finset (Fin n)).powersetCard 2
   have al {X} (x : X ∈ intersectionLattice A) (r : Module.finrank ℂ ↥X = n - 2) :
       ∃ Q : R, X = wlat_h b0 Q.1 := by
    obtain ⟨S, rfl⟩ := c0 X (mb.mpr ⟨x, fun t => by rw [t, wlat_t] at r; omega⟩) (by omega)
    rw [wlat_k] at r
    exact ⟨⟨Sᶜ, Finset.mem_powersetCard.mpr ⟨by simp, by
     rw [Finset.card_compl, Fintype.card_fin]; omega⟩⟩, by rw [wlat_s, compl_compl]⟩
   choose φ e using fun P : R =>
    al (X := wlat_h b P.1) ⟨P.1.image (coordHyperplane b), by simp [Finset.subset_iff, g],
     by ext; simp [wlat_h, Submodule.mem_iInf]⟩
     (by rw [wlat_c, (Finset.mem_powersetCard.mp P.2).2])
   have s := Finite.surjective_of_injective (f := φ) fun a r h =>
    Subtype.ext (wlat_e.mp ((e a).trans (by rw [h, e r])))
   by_contra ne; obtain ⟨K, l, z⟩ : ∃ H ∈ A, H ∉ B := by
    by_contra h; push Not at h
    exact ne ((le_antisymm (Finset.card_le_card h) (Finset.card_le_card u)).trans c)
   have y i : K ≠ coordHyperplane b i := fun h => z (h ▸ d i)
   have pr i : ∃ j ≠ i, ∀ k, k ≠ i → k ≠ j → b k ∈ K := by
    have := hA.1 K l; have fi := hA.1 _ (g i)
    have := wlat_u fi fun h => y i (Submodule.eq_of_le_of_finrank_eq h (by omega))
    obtain ⟨Q, r⟩ := al (X := K ⊓ coordHyperplane b i) ⟨{K, coordHyperplane b i},
     Finset.insert_subset l (by simp [g i]), by simp [iInf_or, iInf_inf_eq]⟩ (by omega)
    obtain ⟨P, rfl⟩ := s Q; have t := r.trans (e P).symm
    have v := Finset.singleton_subset_iff.mp (wlat_l.mp (show wlat_h b P.1 ≤ wlat_h b {i} by
     rw [← t]; exact le_iInf₂ fun _ m => (Finset.mem_singleton.mp m).symm ▸ inf_le_right))
    obtain ⟨j, x⟩ := Finset.card_eq_one.mp
     (by rw [Finset.card_erase_of_mem v, (Finset.mem_powersetCard.mp P.2).2])
    exact ⟨j, (Finset.mem_erase.mp (x ▸ Finset.mem_singleton_self j)).1,
     fun k a c => (t ▸ show b k ∈ wlat_h b P.1 by
     rw [wlat_s, wlat_b, Finset.mem_compl, ← Finset.insert_erase v, x]; simp [a, c]).1⟩
   let o : Fin n := ⟨0, hn⟩; obtain ⟨p, q, m0⟩ := pr o
   have nb r s (m : ∀ k, k ≠ r → k ≠ s → b k ∈ K) (hr : b r ∈ K) : False := y s <| by
    have le : wlat_h b {s} ≤ K := by
     rw [wlat_s, Submodule.span_le]; rintro _ ⟨k, h, rfl⟩
     exact (eq_or_ne k r).elim (· ▸ hr) fun c => m k c (by simpa using h)
    simp only [wlat_h, Finset.mem_singleton, iInf_iInf_eq_left] at le
    have := hA.1 _ (g s); have := hA.1 K l
    exact (Submodule.eq_of_le_of_finrank_eq le (by omega)).symm
   obtain ⟨w, _, k⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {o, p}) (t := .univ)
    (by rw [Finset.card_pair q.symm, Finset.card_fin]; omega)
   rw [Finset.mem_insert, Finset.mem_singleton, not_or] at k
   obtain ⟨z, _, m1⟩ := pr w
   exact (eq_or_ne o z).elim
    (fun e => nb p o (fun j a c => m0 j c a) (m1 p (Ne.symm k.2) (e ▸ q)))
    fun h => nb o p m0 (m1 o (Ne.symm k.1) h)
 · obtain ⟨b, _, e⟩ := wlat_B hA.1 hc hA.2; refine ⟨b, fun X h _ => ?_⟩
   have xL := (mb.mp h).1; rw [e] at xL
   obtain ⟨K, rfl⟩ := wlat_q.mp xL; exact ⟨Kᶜ, wlat_s (b := b) K⟩

/-- Maximal-building-set toric dichotomy: `G_{max}` is a building set, for `n >= 3` its wonderful
compactification `Y_{A, G_{max}}` is toric if and only if `A` is Boolean (`|A| = n`), and for
`n <= 2` it is always toric. -/
theorem maximalBuildingSet_isToric_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) :
    IsBuildingSet A (maximalBuildingSet A) ∧
      (3 ≤ n → (IsProjectiveToricVariety
        (wonderfulCompactification A (maximalBuildingSet A)) ↔ A.card = n)) ∧
      (n ≤ 2 → IsProjectiveToricVariety
        (wonderfulCompactification A (maximalBuildingSet A))) :=
  let h := maximalBuildingSet_aligned_dichotomy hn hA
  let he := wonderfulCompactification_isToric_iff n hn A (maximalBuildingSet A) hA h.1
  ⟨h.1, fun h3 => he.trans (h.2.1 h3), fun h2 => he.mpr (h.2.2 h2)⟩

private lemma wcmb_V {α β} [DecidableEq β] {f : α → β} :∀s:Finset α,Function.Injective f→(s.image f
 ).card=s.card:=Finset.card_image_of_injective
private lemma wcmb_k {V} [AddCommGroup V] [Module ℂ V] {s : Set V} {x} :x∈s→ x∈Submodule.span ℂ s:=
 fun h=>Submodule.subset_span h
private lemma wcmb_p {V} [AddCommGroup V] [Module ℂ V] {s : Set V} {U : Submodule ℂ V} :s⊆U→
 Submodule.span ℂ s≤U:=Submodule.span_le.mpr
private lemma wcmb_D {V} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :∀{U W:Submodule ℂ V}
 ,U≤W→Module.finrank ℂ U=Module.finrank ℂ W→U=W:=Submodule.eq_of_le_of_finrank_eq
private lemma wcmb_T {V} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :∀U W:Submodule ℂ V,
 Module.finrank ℂ ↥(U⊔W)+Module.finrank ℂ ↥(U⊓W)=Module.finrank ℂ U+Module.finrank ℂ W:=fun U W=>
 Submodule.finrank_sup_add_finrank_inf_eq U W
private lemma wcmb_O {V} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :∀{U:Submodule ℂ V},
 Module.finrank ℂ U=0→U=⊥:=Submodule.finrank_eq_zero.mp
private lemma wcmb_K {α} {G : SimpleGraph α} {u v} :G.connectedComponentMk u=G.connectedComponentMk
 v↔G.Reachable u v:=SimpleGraph.ConnectedComponent.eq
private noncomputable def wcmb_E n :DecidableEq (Submodule ℂ (Fin n→ℂ)):=Classical.decEq _
private noncomputable def wcmb_x {n} (i : Fin n) :Submodule ℂ (Fin n→ℂ):=LinearMap.ker (
 LinearMap.proj i)
private lemma wcmb_F {V} [AddCommGroup V] [Module ℂ V] {v : V} {U : Submodule ℂ V} :v∈U→
 Submodule.span ℂ {v}≤U:=fun h=>wcmb_p (Set.singleton_subset_iff.mpr h)
private lemma wcmb_Q {α} {s : Finset α} :(s=∅→False)→ s.Nonempty:=Finset.nonempty_iff_ne_empty.mpr
private noncomputable def wcmb_A {α} (p : α → Prop) (s : Finset α) :=@Finset.filter _ p (fun _=>
 Classical.propDecidable _) s
private lemma wcmb_a {α} {p : α → Prop} {s : Finset α} {x} :x∈wcmb_A p s↔x∈s∧p x:=by
 simp only[wcmb_A,@Finset.mem_filter _ _ (fun _=>Classical.propDecidable _)]
private noncomputable def wcmb_X {α β} (f : α → β) (s : Finset α) :=@Finset.image _ _ (fun _ _=>
 Classical.propDecidable _) f s
private lemma wcmb_L {α β} {f : α → β} {s : Finset α} {y} :y∈wcmb_X f s↔∃x∈s,f x=y:=by
 simp only[wcmb_X,@Finset.mem_image _ _ (fun _ _=>Classical.propDecidable _)]
private noncomputable def wcmb_d {n} (S : Finset (Submodule ℂ (Fin n → ℂ))) :=⨅H∈S,H
private noncomputable def wcmb_b {n} (X : Submodule ℂ (Fin n → ℂ)) :=n-Module.finrank ℂ X
private noncomputable def wcmb_e {n} (S : Finset (Submodule ℂ (Fin n → ℂ))) :=wcmb_b (wcmb_d S)
private noncomputable def wcmb_j {n} (A : Finset (Submodule ℂ (Fin n → ℂ))) X :=wcmb_A (X≤ ·) A
private lemma wcmb_v {n} (X : Submodule ℂ (Fin n → ℂ)) :Module.finrank ℂ X≤n:=by
 simpa using Submodule.finrank_le X
private lemma wcmb_m {n} {X : Submodule ℂ (Fin n → ℂ)} :wcmb_b X=0↔X=⊤:=⟨fun h=>
 Submodule.eq_top_of_finrank_eq (by
 have:=wcmb_v X;rw[Module.finrank_fin_fun];dsimp only[wcmb_b] at h;omega),
 fun h=>by subst h;simp[wcmb_b]⟩
private lemma wcmb_Y {n} {X Y : Submodule ℂ (Fin n → ℂ)} :X≤Y→ wcmb_b Y≤wcmb_b X:=fun h=>
 Nat.sub_le_sub_left (Submodule.finrank_mono h) n
private lemma wcmb_ai {n} {X Y : Submodule ℂ (Fin n → ℂ)} :X≤Y→ wcmb_b X=wcmb_b Y→X=Y:=fun h c=>
 wcmb_D h (by
 have:=wcmb_v X;have:=wcmb_v Y;dsimp only[wcmb_b] at c;omega)
private lemma wcmb_aj {n} {X Y : Submodule ℂ (Fin n → ℂ)} :X<Y→ wcmb_b Y< wcmb_b X:=fun h=>by
 have:=Submodule.finrank_lt_finrank_of_lt h;have:=wcmb_v Y;dsimp only[wcmb_b];omega
private lemma wcmb_C {n} :∀U V:Submodule ℂ (Fin n→ℂ),wcmb_b (U⊓V)+wcmb_b (U⊔V)=wcmb_b U+wcmb_b V:=
 fun U V=>by
 have:=wcmb_T U V;have:=wcmb_v U;have:=wcmb_v V;have:=wcmb_v (U⊓V);have:=wcmb_v (U⊔V);dsimp only[
  wcmb_b];omega
private lemma wcmb_Z {n} {f : (Fin n → ℂ) →ₗ[ℂ] ℂ} (hf : f ≠ 0) :Module.finrank ℂ (LinearMap.ker f)+
 1=n:=by
 obtain⟨v,hv⟩:∃v,f v≠0:=by by_contra h;exact hf (LinearMap.ext fun v=>not_not.mp
  (not_exists.mp h v))
 have hk:=LinearMap.finrank_range_add_finrank_ker f
 rw[LinearMap.range_eq_top.mpr fun c=>⟨(c*(f v)⁻¹)•v,by simp[mul_assoc,inv_mul_cancel₀
  hv]⟩,
  finrank_top,Module.finrank_self,Module.finrank_fin_fun] at hk;omega
private lemma wcmb_ak {n} [DecidableEq (Submodule ℂ (Fin n → ℂ))] (S T) :wcmb_d (n:=n) (S∪T)=wcmb_d
 S⊓wcmb_d T:=by simp[wcmb_d,iInf_or,iInf_inf_eq]
private lemma wcmb_al {n α} :∀(s:Finset α) (u:α→Submodule ℂ (Fin n→ℂ)),wcmb_b (⨅a∈s,u a)≤∑a∈s,wcmb_b
 (u a):=fun s u=>by
 let _:=Classical.decEq α;induction s using Finset.induction_on with
 | empty=>simp[wcmb_m.mpr]
 | insert a s h ih=>
  rw[Finset.iInf_insert,Finset.sum_insert h];have:=wcmb_C (u a) (⨅b∈s,u b);omega
private lemma wcmb_am {n α} {F : Finset α} {u v : α → Submodule ℂ (Fin n → ℂ)} :wcmb_b (⨅a∈F,u a)=∑a
 ∈F,wcmb_b (u a)→(∀a∈F,u a≤v a)→ wcmb_b (⨅a∈F,v a)=∑a∈F,wcmb_b (v a):=fun hr hl=>by
 let _:=Classical.decEq α
 have st:∀{P Q R:Submodule ℂ (Fin n→ℂ)},wcmb_b (P⊓Q)=wcmb_b P+wcmb_b Q→P≤R→ wcmb_b (R⊓Q)=wcmb_b R+
  wcmb_b Q:=fun{P Q R} h l=>by
  have:=wcmb_C P Q;have:=wcmb_C R Q;have:=wcmb_Y (sup_le (l.trans le_sup_left) le_sup_right:P⊔Q≤R⊔Q)
   ;omega
 induction F using Finset.induction_on with
 | empty=>simp[wcmb_m.mpr]
 | insert a F h ih=>
  rw[Finset.iInf_insert,Finset.sum_insert h] at hr⊢;have:=wcmb_C (u a) (⨅b∈F,u b);have:=wcmb_al F u;
   have h1:=st (Q:=⨅b∈F,u b) (by omega) (hl a (Finset.mem_insert_self _ _));have l':∀b∈F,u b≤v b:=
   fun _ m=>hl _ (Finset.mem_insert_of_mem m);rw[inf_comm,st (P:=⨅b∈F,u b) (Q:=v a) (R:=⨅b∈F,v b) (
   by rwa[inf_comm,add_comm]) (iInf₂_mono fun _ m=>l' _ m),add_comm,ih (by omega) l']
private lemma wcmb_s {n A X} (hX : X ∈ intersectionLattice (n := n) A) :wcmb_d (wcmb_j A X)=X:=
 let⟨_,hS,e⟩:=hX;e▸le_antisymm (biInf_mono fun _ h=>wcmb_a.mpr ⟨hS h,biInf_le _ h⟩) (le_iInf₂ fun _
  h=>(wcmb_a.mp h).2)
private lemma wcmb_aw {n A X} :X∈maximalBuildingSet (n:=n) A↔X∈intersectionLattice A∧X≠⊤:=by
 simp only[maximalBuildingSet,intersectionLattice,Set.mem_ofPred,eq_comm (a:=X),@Finset.mem_filter _
  _ (fun _=>Classical.propDecidable _),@Finset.mem_image _ _ (fun _=>fun _=>Classical.propDecidable
  _),Finset.mem_powerset]
private lemma wcmb_t {n A X} :X∈minimalBuildingSet (n:=n) A↔X∈intersectionLattice A∧X≠⊤∧¬
 IsReducibleFlat A X:=by
 simp only[minimalBuildingSet,wcmb_aw,and_assoc,@Finset.mem_filter _ _ (fun _=>
  Classical.propDecidable _)]
private lemma wcmb_B {n G X} :X∈blownUpLocus (n:=n) G↔X∈G∧2≤n-Module.finrank ℂ X∧X≠⊥:=wcmb_a
private def wcmb_0 {n} (A : Finset (Submodule ℂ (Fin n → ℂ))) :=∀H∈A,Module.finrank ℂ H+1=n
private lemma wcmb_R {n A} (hA : wcmb_0 (n := n) A) {H} (hH : H ∈ A) :H≠⊤:=fun h=>by
 have:=hA H hH;rw[h,finrank_top,Module.finrank_fin_fun] at this;omega
private lemma wcmb_9 {n A S} (hA : wcmb_0 (n := n) A) (hS : S ⊆ A) (hn : S.Nonempty) :wcmb_d S≠⊤:=
 let⟨_,h⟩:=hn;fun t=>wcmb_R hA (hS h) (top_unique (t▸biInf_le _ h))
private lemma wcmb_an {n A} (hA : wcmb_0 (n := n) A) {X} (hX : X ∈ intersectionLattice A) (hc :
 wcmb_b X = 1) :X∈A:=by
 rcases hX with⟨S,hS,rfl⟩
 obtain⟨H,m⟩:S.Nonempty:=wcmb_Q fun e=>by
  rw[e,show⨅H∈(∅:Finset _),H=⊤ by simp,wcmb_m.mpr rfl] at hc;omega
 have g:⨅K∈S,K≤H:=biInf_le _ m;have:=wcmb_Y g
 have:wcmb_b H=1:=by have:=hA H (hS m);have:=wcmb_v H;dsimp only[wcmb_b];omega
 exact wcmb_ai g (by omega)▸hS m
private lemma wcmb_aa {n} [DecidableEq (Submodule ℂ (Fin n → ℂ))] {A} (hA : wcmb_0 (n := n) A) {X}
 (hX : X ∈ intersectionLattice A) :IsReducibleFlat A X↔∃S1 S2,S1.Nonempty∧S2.Nonempty∧Disjoint S1 S2
 ∧S1∪S2=wcmb_j A X∧wcmb_e (wcmb_j A X)=wcmb_e S1+wcmb_e S2:=by
 refine⟨fun⟨U,hU,V,hV,Ut,Vt,e,hc,hp⟩=> ?_,fun⟨S1,S2,h1,h2,_,hu,hr⟩=> ?_⟩
 · subst e
   have ne:∀{W},W∈intersectionLattice A→W≠⊤→(wcmb_j A W).Nonempty:=fun h t=>
    wcmb_Q fun e=>t (by rw[←wcmb_s h,e];simp[wcmb_d])
   refine⟨_,_,ne hU Ut,ne hV Vt,Finset.disjoint_left.mpr fun H a b=>wcmb_R hA (wcmb_a.mp a).1<|
    top_unique<|wcmb_m.mp (show wcmb_b (U⊔V)=0 by
    have:=wcmb_C U V;change wcmb_b _=wcmb_b U+wcmb_b V at hc;omega)▸
    sup_le (wcmb_a.mp a).2 (wcmb_a.mp b).2,Finset.ext fun H=>by
     simp only[Finset.mem_union,wcmb_j,wcmb_a];exact⟨fun o=>o.elim (fun a=>⟨a.1,inf_le_left.trans
      a.2⟩) fun a=>⟨a.1,inf_le_right.trans a.2⟩,fun⟨a,b⟩=>(hp H a b).imp (⟨a, ·⟩) (⟨a, ·⟩)⟩,
    by dsimp only[wcmb_e];rwa[wcmb_s hU,wcmb_s hV,wcmb_s hX]⟩
 · have s1:S1⊆A:=fun _ h=>(wcmb_a.mp (hu▸Finset.mem_union_left S2 h)).1
   have s2:S2⊆A:=fun _ h=>(wcmb_a.mp (hu▸Finset.mem_union_right S1 h)).1
   exact⟨wcmb_d S1,⟨S1,s1,rfl⟩,wcmb_d S2,⟨S2,s2,rfl⟩,wcmb_9 hA s1 h1,wcmb_9 hA s2 h2,by
    rw[←wcmb_ak,hu,wcmb_s hX],by dsimp only[wcmb_e] at hr;rwa[wcmb_s hX] at hr,
    fun _ a b=>(Finset.mem_union.mp (hu▸wcmb_a.mpr ⟨a,b⟩)).imp (biInf_le _ ·) (biInf_le _ ·)⟩
private lemma wcmb_ao {n A} :∀k {X},X∈intersectionLattice (n:=n) A→X≠⊤→ wcmb_b X≤k→∃F:Finset (
 Submodule ℂ (Fin n→ℂ)),F⊆minimalBuildingSet A∧wcmb_d F=X∧wcmb_b X=∑Y∈F,wcmb_b Y∧∀H∈A,X≤H→∃Y∈F,Y≤H
 | 0,_,_,nt,c=>(nt (wcmb_m.mp (by omega))).elim
 | k+1,X,hX,nt,c=>by
  let _:=wcmb_E n;by_cases r:IsReducibleFlat A X
  · obtain⟨U,Ul,V,Vl,Ut,Vt,rfl,hc,hp⟩:=r
    have:=mt wcmb_m.mp Ut;have:=mt wcmb_m.mp Vt;change wcmb_b (U⊓V)=wcmb_b U+wcmb_b V at hc;obtain⟨
     F1,m1,i1,c1,p1⟩:=wcmb_ao k Ul Ut (by omega);obtain⟨F2,m2,i2,c2,p2⟩:=wcmb_ao k Vl Vt (by omega)
    exact⟨F1∪F2,Finset.union_subset m1 m2,by rw[wcmb_ak,i1,i2],
     by rw[Finset.sum_union (Finset.disjoint_left.mpr fun Y a b=>(wcmb_t.mp (m1 a)).2.1
      (top_unique<|(wcmb_m (X:=U⊔V)).mp (by have:=wcmb_C U V;omega)▸sup_le (i1▸biInf_le _ a) (i2▸
       biInf_le _ b))),←c1,←c2,hc],
     fun H a h=>(hp H a h).elim (fun l=>let⟨Y,m,y⟩:=p1 H a l;⟨Y,Finset.mem_union_left _ m,y⟩) fun l
      =>let⟨Y,m,y⟩:=p2 H a l;⟨Y,Finset.mem_union_right _ m,y⟩⟩
  · exact⟨{X},by simp[wcmb_t,hX,nt,r],by simp[wcmb_d],by simp,
     fun _ _ h=>⟨X,by simp,h⟩⟩
private lemma wcmb_ax {n A} (hA : wcmb_0 (n := n) A) {Z} (hZ : Z ∈ intersectionLattice A) (Zt : Z ≠
 ⊤) :∃Z'∈intersectionLattice A,Z<Z'∧wcmb_b Z=wcmb_b Z'+1:=by
 let _:=wcmb_E n;rcases hZ with⟨S,hS,rfl⟩
 induction S using Finset.induction_on with
 | empty=>simp at Zt
 | insert H S _ ih=>
  have hS':=(Finset.subset_insert H S).trans hS;change wcmb_d _≠⊤ at Zt;change∃Z'∈_,wcmb_d _<Z'∧
   wcmb_b (wcmb_d _)=_;rw[wcmb_d,Finset.iInf_insert,←wcmb_d] at Zt⊢
  by_cases h:wcmb_d S≤H
  · rw[inf_eq_right.mpr h] at Zt⊢;exact ih hS' Zt
  · refine⟨wcmb_d S,⟨S,hS',rfl⟩,lt_of_le_of_ne inf_le_right fun e=>h (e▸inf_le_left),?_⟩
    have:wcmb_b H=1:=by
     have:=hA H (hS (Finset.mem_insert_self H S));dsimp only[wcmb_b];omega
    have:=wcmb_C H (wcmb_d S);have:=wcmb_aj (lt_of_le_of_ne le_sup_left fun e:H=H⊔_=>h (e▸
     le_sup_right));omega
/-- The De Concini-Procesi minimal building set of an essential arrangement is a valid
building set and is contained in every building set of the arrangement. -/
theorem minimalBuildingSet_isBuildingSet {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) :
    IsBuildingSet A (minimalBuildingSet A) ∧
      ∀ G : Finset (Submodule ℂ (Fin n → ℂ)), IsBuildingSet A G →
        minimalBuildingSet A ⊆ G := by
 have _:=hn;let _:=wcmb_E n
 refine⟨⟨fun _ h=>⟨(wcmb_t.mp h).1,(wcmb_t.mp h).2.1⟩,fun X hX hXt=> ?_⟩,fun G hG X hX=> ?_⟩
 · obtain⟨F,Fm,Fi,Fc,Fp⟩:=wcmb_ao _ hX hXt le_rfl
   let gz Z Y:=wcmb_d (wcmb_j A Z∩wcmb_j A Y)
   have gl:∀{Z Y},Y∈intersectionLattice A→ gz Z Y∈intersectionLattice A∧Y≤gz Z Y:=fun hY=>⟨⟨_,fun _
    m=>(wcmb_a.mp (Finset.mem_inter.mp m).1).1,rfl⟩,(wcmb_s hY).ge.trans (biInf_mono
    Finset.inter_subset_right)⟩;have gi:∀{Z},Z∈intersectionLattice A→X≤Z→(⨅Y∈F,gz Z Y)=Z:=fun{Z} hZ
    xz=>
    le_antisymm ((le_iInf₂ fun H m=>let⟨Y,hY,l⟩:=Fp H (wcmb_a.mp m).1 (xz.trans (wcmb_a.mp m).2);(
     biInf_le (gz Z) hY).trans (biInf_le _ (Finset.mem_inter.mpr ⟨m,wcmb_a.mpr ⟨(wcmb_a.mp m).1,l⟩⟩)
     )).trans (wcmb_s hZ).le) (le_iInf₂ fun _ _=>(wcmb_s hZ).ge.trans (biInf_mono
     Finset.inter_subset_left))
   have il:∀{s:Finset (Submodule ℂ (Fin n→ℂ))} {f:_→_},(∀Y∈s,f Y∈intersectionLattice A)→(⨅Y∈s,f Y)∈
    intersectionLattice A:=fun{s f} h=>⟨s.biUnion fun Y=>wcmb_j A (f Y),fun _ m=>
    let⟨_,_,x⟩:=Finset.mem_biUnion.mp m;(wcmb_a.mp x).1,le_antisymm (le_iInf₂ fun _ m=>
     let⟨Y,y,x⟩:=Finset.mem_biUnion.mp m;(biInf_le f y).trans (wcmb_a.mp x).2) (le_iInf₂ fun Y m=>(
     biInf_mono fun _ x=>
     Finset.mem_biUnion.mpr ⟨Y,m,x⟩).trans (wcmb_s (h Y m)).le)⟩
   have bl:∀Z∈minimalBuildingSet A,X≤Z→∃Y∈F,Y≤Z:=fun Z hZ xz=>by
    obtain⟨Zl,Zt,Zr⟩:=wcmb_t.mp hZ;have rc:=gi Zl xz▸wcmb_am (Fi.symm▸Fc) fun Y h=>(gl (wcmb_t.mp (
     Fm h)).1).2;obtain⟨H0,m0⟩:=wcmb_Q fun e:wcmb_j A Z=∅=>Zt (by rw[←wcmb_s Zl,e];simp[wcmb_d])
    obtain⟨Y0,yF,l0⟩:=Fp H0 (wcmb_a.mp m0).1 (xz.trans (wcmb_a.mp m0).2)
    set V:=⨅Y∈F.erase Y0,gz Z Y
    have ze:Z=gz Z Y0⊓V:=by rw[←Finset.iInf_insert,Finset.insert_erase yF,gi Zl xz]
    have u0:gz Z Y0≠⊤:=fun t=>wcmb_R hA.1 (wcmb_a.mp m0).1 (top_unique<|t▸biInf_le _ (
     Finset.mem_inter.mpr ⟨m0,wcmb_a.mpr ⟨(wcmb_a.mp m0).1,l0⟩⟩));refine⟨Y0,yF,(gl (Z:=Z) (wcmb_t.mp
     (Fm yF)).1).2.trans ?_⟩
    by_cases vt:V=⊤; · exact(ze.trans (by simp[vt])).ge
    refine(Zr ⟨_,(gl (wcmb_t.mp (Fm yF)).1).1,V,il fun _ m=>
     (gl (wcmb_t.mp (Fm (Finset.mem_of_mem_erase m))).1).1,u0,vt,ze,?_,fun H a h=>
      let⟨Y,m,l⟩:=Fp H a (xz.trans h)
      let g:gz Z Y≤H:=biInf_le _ (Finset.mem_inter.mpr ⟨wcmb_a.mpr ⟨a,h⟩,wcmb_a.mpr ⟨a,l⟩⟩)
      if e:Y=Y0 then .inl (e▸g)
      else .inr ((biInf_le (gz Z) (Finset.mem_erase.mpr ⟨e,m⟩)).trans g)⟩
     ).elim
    rw[←Finset.add_sum_erase F _ yF] at rc;have:=wcmb_C (gz Z Y0) V;rw[←ze] at this;have:=wcmb_al (
     F.erase Y0) (gz Z);change wcmb_b Z=wcmb_b (gz Z Y0)+wcmb_b V;dsimp only[V] at *;omega
   have mF:∀{Y},Y∈minBuildingFactors (minimalBuildingSet A) X↔Y∈F:=fun{Y}=>
    ⟨fun⟨m,l,mn⟩=>let⟨W,wF,wY⟩:=bl Y m l;le_antisymm (mn W (Fm wF) (Fi▸biInf_le _ wF) wY) wY▸wF,fun
     yF=>⟨Fm yF,Fi▸biInf_le _ yF,fun Z hZ l hZY=>let⟨W,wF,wZ⟩:=bl Z hZ l;(by_contra fun ne:W≠Y=>(
     wcmb_t.mp (Fm yF)).2.1<|wcmb_m.mp<|by
     let v Q:=if Q∈({W,Y}:Finset _) then Y else ⊤
     have r:=wcmb_am (v:=v) (Fi.symm▸Fc) fun Q _=>by
      dsimp[v];split_ifs with h
      · rcases Finset.mem_insert.mp h with rfl | h
        exacts[wZ.trans hZY,Finset.mem_singleton.mp h▸le_rfl]
      · exact le_top
     have iY:(⨅Q∈F,v Q)=Y:=le_antisymm ((biInf_le v yF).trans (by simp[v])) (le_iInf₂ fun _ _=>by
      dsimp[v];split_ifs<;>simp)
     simp only[iY,v,apply_ite wcmb_b,wcmb_m.mpr rfl,Finset.sum_ite_mem,Finset.inter_eq_right.mpr (
      show{W,Y}⊆F by simp[Finset.insert_subset_iff,wF,yF]),Finset.sum_pair ne] at r;omega)▸wZ⟩⟩
   let u (q:minBuildingFactors _ X→Submodule ℂ (Fin n→ℂ)) Q:=if m:Q∈F then q ⟨Q,mF.mpr m⟩ else ⊤
   have cv:∀g,(⨅Y,g Y)=⨅Q∈F,u g Q:=fun g=>le_antisymm (le_iInf₂ fun _ h=>by
    dsimp[u];rw[dif_pos h];exact iInf_le g _) (le_iInf fun Y=>(biInf_le (u g) (mF.mp Y.2)).trans (by
    simp[u,mF.mp Y.2]))
   refine⟨fun f hf=>cv f▸⟨il fun _ h=>by dsimp[u];rw[dif_pos h];exact(hf _).1,
    Fi▸iInf₂_mono fun _ h=>by dsimp[u];rw[dif_pos h];exact(hf ⟨_,mF.mpr h⟩).2⟩,
    fun Z hZ l=>⟨fun Y=>gz Z Y.1,fun Y=>gl (wcmb_t.mp Y.2.1).1,(cv _).trans ((iInf_congr fun _=>
     iInf_congr fun h=>dif_pos h).trans (gi hZ l))⟩,
    fun f g hf hg=>⟨fun h Y=>inf_eq_left.mp<|wcmb_ai inf_le_left ?_,iInf_mono⟩⟩
   have ru:∀{q},(∀Z,Z.1≤q Z)→∑Q∈F,wcmb_b (u q Q)=wcmb_b (⨅Z,q Z):=fun q=>
    cv _▸(wcmb_am (Fi.symm▸Fc) fun _ m=>by dsimp[u];rw[dif_pos m];exact q ⟨_,mF.mpr m⟩).symm
   simpa[u,mF.mp Y.2] using(((Finset.sum_eq_sum_iff_of_le fun Q m=>show wcmb_b (u f Q)≤wcmb_b (u (
    fun Z=>f Z⊓g Z) Q) by simp[u,m,wcmb_Y inf_le_left]).mp<|(ru fun Z=>(hf Z).2).trans<|(congr_arg
    wcmb_b<|(inf_eq_left.mpr h).symm.trans iInf_inf_eq.symm).trans (ru fun Z=>le_inf (hf Z).2 (hg Z
    ).2).symm) _ (mF.mp Y.2)).symm
 · obtain⟨Xl,Xt,Xr⟩:=wcmb_t.mp hX;obtain⟨h1,h2,h3⟩:=hG.2 X Xl Xt
   let _:=Classical.decEq (minBuildingFactors G X)
   have Xe:(⨅Y:minBuildingFactors G X,Y.1)=X:=let⟨f0,o0,e⟩:=h2 X Xl le_rfl;le_antisymm ((iInf_mono
    fun Y=>(o0 Y).2).trans e.le) (le_iInf fun Y=>Y.2.2.1);obtain⟨Y0⟩:Nonempty (minBuildingFactors G
    X):=not_isEmpty_iff.mp fun _=>Xt (by rw[←Xe,iInf_of_empty])
   by_cases ha:∀Y,Y=Y0
   · exact(Xe.symm.trans (le_antisymm (iInf_le _ Y0) (le_iInf fun Y=>ha Y▸le_rfl)))▸Y0.2.1
   · obtain⟨Y1,y1⟩:=not_forall.mp ha
     let up u (f:minBuildingFactors G X→Submodule ℂ (Fin n→ℂ)):=Function.update f Y0 u
     have fv:∀Y,up ⊤ Subtype.val Y∈intersectionLattice A∧Y.1≤up ⊤ Subtype.val Y:=fun Y=>
      if e:Y=Y0 then⟨by simp only[up,e,Function.update_self];exact⟨∅,by simp,by simp⟩,
       by simp[up,e]⟩
      else by simp[up,e,(hG.1 Y.1 Y.2.1).1]
     set U:=Y0.1;set V:=⨅Y,up ⊤ Subtype.val Y;have Ul:=(hG.1 U Y0.2.1).1;have UV:X=U⊓V:=Xe▸
      le_antisymm (le_inf (iInf_le _ Y0) (iInf_mono fun Y=>(fv Y).2)) (le_iInf fun Y=>if e:Y=Y0 then
      e▸inf_le_left else inf_le_right.trans ((iInf_le _ Y).trans (by simp[up,e])))
     have ie:∀f,f Y0=⊤→(⨅Y,up U f Y)=U⊓⨅Y,f Y:=fun f h0=>le_antisymm (le_inf ((iInf_le _ Y0).trans (
      by simp[up])) (iInf_mono fun Y=>
      if e:Y=Y0 then by simp[e,h0] else by simp[up,e]))
      (le_iInf fun Y=>if e:Y=Y0 then by simp[up,e]
       else inf_le_right.trans ((iInf_le f Y).trans (by simp[up,e])))
     have ch:∀k Z,Z∈intersectionLattice A→V≤Z→ wcmb_b Z=k→ wcmb_b U+k≤wcmb_b (U⊓Z):=fun k=>by
      induction k with
      | zero=>intro Z _ _ c;rw[wcmb_m.mp c,inf_top_eq];omega
      | succ k ih=>
       intro Z Zl VZ c;obtain⟨W,Wl,lt,c'⟩:=wcmb_ax hA.1 Zl fun t=>by
        rw[wcmb_m.mpr t] at c;omega
       have:=ih W Wl (VZ.trans lt.le) (by omega)
       have:=wcmb_aj<|lt_of_le_of_ne (inf_le_inf_left U lt.le) fun he=>lt.not_ge<|by
        obtain⟨fz,zf,rfl⟩:=h2 Z Zl (UV▸inf_le_right.trans VZ);obtain⟨fw,zw,rfl⟩:=h2 W Wl (UV▸
         inf_le_right.trans (VZ.trans lt.le));have t0:∀{f:minBuildingFactors G X→_},(∀Y,f Y∈
         intersectionLattice A∧Y.1≤f Y)→V≤⨅Y,f Y→ f Y0=⊤:=fun hf h=>
         top_unique (by simpa[up] using(h3 _ _ fv hf).mp h Y0)
        have hu:∀{f},(∀Y,f Y∈intersectionLattice A∧Y.1≤f Y)→∀Y,up U f Y∈intersectionLattice A∧Y.1≤up
         U f Y:=fun hf Y=>
         if e:Y=Y0 then by simp[up,e,Ul,U] else by simpa[up,e] using hf Y
        have p:=(h3 _ _ (hu zw) (hu zf)).mp (by rw[ie _ (t0 zw (VZ.trans lt.le)),ie _ (t0 zf
         VZ),he])
        exact iInf_mono fun Y=>if e:Y=Y0 then by simp[e,t0 zf VZ]
         else by simpa[up,e] using p Y
       omega
     have ge:=ch _ V (h1 _ fv).1 le_rfl rfl;have ms:=wcmb_C U V;refine(Xr ⟨U,Ul,V,(h1 _ fv).1,(hG.1
      U Y0.2.1).2,fun t=>(hG.1 Y1.1 Y1.2.1).2 (top_unique (t▸(iInf_le _ Y1).trans (by simp[up,y1])))
      ,UV,by rw[UV];change wcmb_b (U⊓V)=wcmb_b U+wcmb_b V;omega,fun H HA XH=> ?_⟩).elim;obtain⟨fh,zh
      ,eh⟩:=h2 H ⟨{H},by simpa,by simp⟩ XH
     obtain⟨Yh,yh⟩:∃Y,fh Y≠⊤:=by
      by_contra a;exact wcmb_R hA.1 HA (by rw[←eh];simp[fun Y=>not_not.mp (not_exists.mp a
       Y)])
     have he:fh Yh=H:=(wcmb_ai (eh▸iInf_le fh Yh) (by
      have:=mt wcmb_m.mp yh;have:=wcmb_Y (eh▸iInf_le fh Yh)
      have:wcmb_b H=1:=by have:=hA.1 H HA;dsimp only[wcmb_b];omega
      omega)).symm
     exact if e:Yh=Y0 then .inl (by have g:Yh.1≤H:=he▸(zh Yh).2;rwa[e] at g) else .inr (((iInf_le _
      Yh).trans (by simp[up,e])).trans (he▸(zh Yh).2))
private noncomputable def wcmb_n (n : ℕ) :Submodule ℂ (Fin (n+1)→ℂ):=LinearMap.ker (∑u,
 LinearMap.proj u)
private lemma wcmb_ap (n : ℕ) :Module.finrank ℂ (wcmb_n n)=n:=by
 rw[wcmb_n];simpa using wcmb_Z (f:=∑u:Fin (n+1),LinearMap.proj (R:=ℂ) u) fun h=>
  by simpa[Pi.single_apply] using LinearMap.congr_fun h (Pi.single 0 (1:ℂ))
private noncomputable def wcmb_1 (n : ℕ) :wcmb_n n→ₗ[ℂ] Module.Dual ℂ (Fin n→ℂ):=∑u,
 LinearMap.smulRight ((LinearMap.proj u).comp (wcmb_n n).subtype) (vertexCoord u)
private lemma wcmb_aQ (n : ℕ) :Function.Bijective (wcmb_1 n):=by
 have inj:Function.Injective (wcmb_1 n):=fun x y h=>Subtype.ext<|funext<|by
  have d:=sub_eq_zero.mpr h
  have ci:∀i:Fin n,(x-y).1 i.castSucc=0:=fun i=>by
   simpa[wcmb_1,Fin.sum_univ_castSucc,vertexCoord,Fin.is_lt,Pi.single_apply] using
    LinearMap.congr_fun d (Pi.single i 1)
  have sm:∑u,(x-y).1 u=0:=by simpa using LinearMap.mem_ker.mp (x-y).2
  rw[Fin.sum_univ_castSucc,Finset.sum_eq_zero fun i _=>ci i,zero_add] at sm;exact Fin.lastCases (
   sub_eq_zero.mp sm) fun i=>sub_eq_zero.mp (ci i)
 exact⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
  rw[wcmb_ap,Subspace.dual_finrank_eq,Module.finrank_fin_fun])).mp inj⟩
private noncomputable def wcmb_G (n : ℕ) :wcmb_n n≃ₗ[ℂ] Module.Dual ℂ (Fin n→ℂ):=
 LinearEquiv.ofBijective (wcmb_1 n) (wcmb_aQ n)
private lemma wcmb_aR {n} (u v : Fin (n + 1)) :Pi.single u 1-Pi.single v 1∈wcmb_n n:=by
 simp[wcmb_n]
private noncomputable def wcmb_c {n} (u v : Fin (n + 1)) :wcmb_n n:=⟨_,wcmb_aR u v⟩
private lemma wcmb_ay {n} (u v : Fin (n + 1)) :wcmb_G n (wcmb_c u v)=vertexCoord u-vertexCoord v:=by
 ext;simp[wcmb_G,wcmb_1,wcmb_c,sub_mul,Finset.sum_sub_distrib,Pi.single_apply]
private lemma wcmb_2 {n} {u v : Fin (n + 1)} (h : u ≠ v) :wcmb_c u v≠0:=fun e=>
 by simpa[wcmb_c,h.symm] using congr_fun (congr_arg Subtype.val e) u
private lemma wcmb_aS {k V} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {f : Fin k → V} :⊤
 ≤Submodule.span ℂ (Set.range f)→Module.finrank ℂ V=k→LinearIndependent ℂ f:=fun sp fr=>
 let L:=Fintype.linearCombination ℂ f;Fintype.linearIndependent_iff.mpr fun c h=>
  congr_fun ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L) (by
   rw[Module.finrank_fin_fun,fr])).mpr (LinearMap.range_eq_top.mp (top_unique (by
   rwa[Fintype.range_linearCombination]))) (h.trans L.map_zero.symm))
private noncomputable def wcmb_U {k V} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f :
 Fin k → V) (sp : ⊤ ≤ Submodule.span ℂ (Set.range f)) (fr : Module.finrank ℂ V = k) :=
 Module.Basis.mk (wcmb_aS sp fr) sp
private lemma wcmb_W {n V} [AddCommGroup V] [Module ℂ V] :∀(b:Module.Basis (Fin n) ℂ V) (S:Finset (
 Fin n)),Module.finrank ℂ (Submodule.span ℂ (b '' S))=S.card:=fun b S=>by
 rw[show b '' (S:Set _)=Set.range (b∘(Subtype.val:S→_)) by ext;simp,
  finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),Fintype.card_coe]
private noncomputable def wcmb_f {n} (X : Submodule ℂ (Fin n → ℂ)) :Submodule ℂ (wcmb_n n):=
 X.dualAnnihilator.map (wcmb_G n).symm.toLinearMap
private lemma wcmb_az {n} {X : Submodule ℂ (Fin n → ℂ)} {y} :y∈wcmb_f X↔∀z∈X,wcmb_G n y z=0:=by
 simp[wcmb_f,Submodule.mem_dualAnnihilator]
private lemma wcmb_H {n} (X : Submodule ℂ (Fin n → ℂ)) :Module.finrank ℂ (wcmb_f X)=n-Module.finrank
 ℂ X:=by
 have:=Subspace.finrank_add_finrank_dualAnnihilator_eq X;rw[wcmb_f,LinearEquiv.finrank_map_eq];rw[
  Module.finrank_fin_fun] at this;omega
private lemma wcmb_aA {n} {X Y : Submodule ℂ (Fin n → ℂ)} :wcmb_f Y≤wcmb_f X↔X≤Y:=by
 simp[wcmb_f,Submodule.map_le_map_iff_of_injective (wcmb_G n).symm.injective,
  Subspace.dualAnnihilator_le_dualAnnihilator_iff]
private lemma wcmb_aq {n} {X Y : Submodule ℂ (Fin n → ℂ)} :wcmb_f X=wcmb_f Y↔X=Y:=by
 simp[le_antisymm_iff,wcmb_aA,and_comm]
private lemma wcmb_ab {n} (U V : Submodule ℂ (Fin n → ℂ)) :wcmb_f (U⊓V)=wcmb_f U⊔wcmb_f V:=by
 rw[wcmb_f,Subspace.dualAnnihilator_inf_eq,Submodule.map_sup];rfl
private lemma wcmb_aB {n} (U V : Submodule ℂ (Fin n → ℂ)) :wcmb_f (U⊔V)=wcmb_f U⊓wcmb_f V:=by
 rw[wcmb_f,Submodule.dualAnnihilator_sup_eq,Submodule.map_inf _ (wcmb_G n).symm.injective];rfl
private lemma wcmb_aC {n} (S : Finset (Submodule ℂ (Fin n → ℂ))) :wcmb_f (wcmb_d S)=⨆H∈S,wcmb_f H:=
 by
 let _:=wcmb_E n;induction S using Finset.induction_on with
 | empty=>simpa[wcmb_d] using wcmb_O (by simp[wcmb_H])
 | insert _ _ _ ih=>rw[wcmb_d,Finset.iInf_insert,wcmb_ab,←wcmb_d,ih,Finset.iSup_insert]
private lemma wcmb_aT {n} :∀G:Finset (Submodule ℂ (Fin n→ℂ)),IsCoordinateAligned G↔∃w:Module.Basis (
 Fin n) ℂ (wcmb_n n),∀X∈blownUpLocus G,∃T:Finset (Fin n),wcmb_f X=Submodule.span ℂ (w '' T):=fun G=>
 by
 have sp:∀(b:Module.Basis (Fin n) ℂ (Fin n→ℂ)) (w:Module.Basis (Fin n) ℂ (wcmb_n n)),(∀i j,i≠j→
  wcmb_G n (w i) (b j)=0)→∀S:Finset (Fin n),wcmb_f (Submodule.span ℂ (b '' S))=Submodule.span ℂ (w
  '' ↑(Sᶜ:Finset _)):=fun b w h S=>
  (wcmb_D (wcmb_p (by
   rintro _ ⟨i,hi,rfl⟩;refine wcmb_az.mpr fun _=>Submodule.span_induction ?_ (map_zero _) (fun _ _ _
    _ a c=>by simp[a,c]) (fun _ _ _ a=>by simp[a])
   rintro _ ⟨j,hj,rfl⟩;exact h i j fun e=>Finset.mem_compl.mp hi (e▸hj)))
   (by rw[wcmb_H,wcmb_W,wcmb_W,Finset.card_compl,Fintype.card_fin])).symm
 refine⟨fun⟨b,hb⟩=>⟨b.dualBasis.map (wcmb_G n).symm,fun X hX=> ?_⟩,fun⟨w,hw⟩=>
  ⟨(w.map (wcmb_G n)).dualBasis.map (Module.evalEquiv ℂ _).symm,fun X hG hc=>
   if hb:X=⊥ then⟨∅,by simp[hb]⟩ else let⟨T,hT⟩:=hw X (wcmb_B.mpr ⟨hG,hc,hb⟩);⟨Tᶜ,wcmb_aq.mp ?_⟩⟩⟩
 · obtain⟨hG,hc,_⟩:=wcmb_B.mp hX;obtain⟨S,rfl⟩:=hb X hG hc
   exact⟨Sᶜ,sp b _ (fun i j ne=>by simp[ne.symm]) S⟩
 · rw[sp _ w (fun i j ne=>by
    change Module.evalEquiv ℂ _ ((Module.evalEquiv ℂ _).symm _) (w.map (wcmb_G n) i)=0
    simp[ne]) Tᶜ,compl_compl,hT]
private lemma wcmb_ac {V} [AddCommGroup V] [Module ℂ V] :∀f:Fin 2→Submodule ℂ V,(⨆j,f j)=f 0⊔f 1:=
 fun f=>le_antisymm (iSup_le fun j=>by fin_cases j;exacts[le_sup_left,le_sup_right]) (sup_le (
 le_iSup f 0) (le_iSup f 1))
private lemma wcmb_aD {n G} {W0 W1 : Submodule ℂ (Fin n → ℂ)} :W0≠⊥→W1≠⊥→Disjoint W0 W1→W0⊔W1=⊤→(∀X∈
 G,2≤wcmb_b X→X=(X⊓W0)⊔(X⊓W1))→HasCompatibleGrading (n:=n) G 2:=fun h0 h1 hd ht hX=>
 ⟨![W0,W1],fun j=>by fin_cases j;exacts[h0,h1],fun j=>by
  fin_cases j;exacts[hd.mono_right (iSup₂_le fun i h=>by fin_cases i;exacts[(h rfl).elim,
   le_rfl]),hd.symm.mono_right (iSup₂_le fun i h=>by fin_cases i;exacts[le_rfl,(h rfl).elim])],
  by simpa[wcmb_ac] using ht,fun X hG hc=>by simpa[wcmb_ac] using hX X hG hc⟩
private noncomputable def wcmb_g {n} (B : Finset (Fin (n + 1))) :Submodule ℂ (wcmb_n n):=⨅u∉B,
 LinearMap.ker ((LinearMap.proj u).comp (wcmb_n n).subtype)
private lemma wcmb_y {n} {B : Finset (Fin (n + 1))} {y} :y∈wcmb_g B↔∀u∉B,y.1 u=0:=by
 simp[wcmb_g,Submodule.mem_iInf]
private lemma wcmb_I {n} {B : Finset (Fin (n + 1))} {u v} (hu : u ∈ B) (hv : v ∈ B) :wcmb_c u v∈
 wcmb_g B:=wcmb_y.mpr fun x h=>by
 simp[wcmb_c,show x≠u from fun e=>h (e▸hu),show x≠v from fun e=>h (e▸hv)]
private lemma wcmb_z {n} :∀B:Finset (Fin (n+1)),(∀v∈B,wcmb_g B=Submodule.span ℂ ((wcmb_c · v) '' ↑(
 B.erase v)))∧Module.finrank ℂ (wcmb_g B)=B.card-1:=fun B=>by
 have sp:∀v∈B,wcmb_g B=Submodule.span ℂ ((wcmb_c · v) '' ((B.erase v:Finset (Fin (n+1))):Set (Fin (n
  +1)))):=fun v hv=>le_antisymm (fun y hy=>(show∑u∈B.erase v,y.1 u•wcmb_c u v=y from Subtype.ext<|
  funext fun x=>by
  rw[show(∑u∈B.erase v,y.1 u•wcmb_c u v).1 x=∑u∈B.erase v,y.1 u*((Pi.single u 1:Fin _→ℂ) x-(
   Pi.single v 1:Fin _→ℂ) x) by simp[wcmb_c]];simp only[Pi.single_apply,mul_sub,
   Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_erase]
  by_cases xv:x=v
  · subst xv;have:=(Finset.sum_subset B.subset_univ fun u _=>wcmb_y.mp hy u).trans (by
     simpa using LinearMap.mem_ker.mp y.2)
    rw[←Finset.add_sum_erase B _ hv] at this;simp[eq_neg_of_add_eq_zero_left this]
  · by_cases xB:x∈B; · simp[xv,xB]
    · simpa[xv,xB] using(wcmb_y.mp hy x xB).symm)▸
  Submodule.sum_mem _ fun u h=>Submodule.smul_mem _ _ (wcmb_k ⟨u,h,rfl⟩))
  (wcmb_p fun _ ⟨_,h,e⟩=>e▸wcmb_I (Finset.mem_of_mem_erase h) hv)
 refine⟨sp,if hn:B.Nonempty then ?_ else ?_⟩
 · obtain⟨v,hv⟩:=hn
   rw[sp v hv,show(wcmb_c · v) '' ↑(B.erase v)=Set.range (fun u:B.erase v=>wcmb_c u.1 v) by
    ext;simp[and_comm],finrank_span_eq_card
    (Fintype.linearIndependent_iff.mpr fun c hc u=>by
     have hx:∑a:B.erase v,c a*((Pi.single a.1 1:Fin _→ℂ) u.1-(Pi.single v 1:Fin _→ℂ) u.1)=0:=by
      simpa[AddSubmonoidClass.coe_finsetSum,wcmb_c] using congr_fun (congr_arg Subtype.val hc) u.1
     rw[Finset.sum_eq_single u (fun a _ h=>by simp[(Finset.mem_erase.mp u.2).1,
      show u.1≠a.1 from fun e=>h (Subtype.ext e.symm)]) (by simp)] at hx
     simpa[(Finset.mem_erase.mp u.2).1] using hx),
    Fintype.card_coe,Finset.card_erase_of_mem hv]
 · simp[Finset.not_nonempty_iff_eq_empty.mp hn,show wcmb_g (∅:Finset (Fin (n+1)))=⊥ from
    eq_bot_iff.mpr fun y h=>Subtype.ext<|funext fun u=>wcmb_y.mp h u (by simp)]
private noncomputable def wcmb_q {n} (H : SimpleGraph (Fin (n + 1))) :Submodule ℂ (wcmb_n n):=
 Submodule.span ℂ {y | ∃u v,H.Adj u v∧y=wcmb_c u v}
private noncomputable def wcmb_h {m} {H : SimpleGraph (Fin m)} (C : H.ConnectedComponent) :=wcmb_A (
 H.connectedComponentMk · =C) Finset.univ
private lemma wcmb_i {m} {H : SimpleGraph (Fin m)} {C : H.ConnectedComponent} {u} :u∈wcmb_h C↔
 H.connectedComponentMk u=C:=by simp[wcmb_h,wcmb_a]
private lemma wcmb_ar {n} (u : Fin (n + 1)) :wcmb_c u u=0:=Subtype.ext (by simp[wcmb_c])
private lemma wcmb_ad {n} (a b c : Fin (n + 1)) :wcmb_c a c=wcmb_c a b+wcmb_c b c:=Subtype.ext (by
 simp[wcmb_c])
private lemma wcmb_aE {n} {H : SimpleGraph (Fin (n + 1))} {u v} (r : H.Reachable u v) :wcmb_c u v∈
 wcmb_q H:=by
 obtain⟨w⟩:=r;induction w with
 | nil=>simp[wcmb_ar]
 | @cons a b c h _ ih=>exact wcmb_ad a b c▸add_mem (wcmb_k ⟨a,b,h,rfl⟩) ih
private lemma wcmb_aF {V} {G H : SimpleGraph V} {B : Set V} :∀{a b},G.Walk a b→(∀{x y},G.Adj x y→ x∈
 B→H.Adj x y∧y∈B)→∀(ha:a∈B) (hb:b∈B),(H.induce B).Reachable ⟨a,ha⟩ ⟨b,hb⟩:=fun p he ha hb=>by
 induction p with
 | nil=>exact .refl _
 | @cons x y _ h _ ih=>exact(SimpleGraph.Adj.reachable (show(H.induce B).Adj ⟨x,ha⟩ ⟨y,(he h ha).2⟩
   from(he h ha).1)).trans (ih (he h ha).2 hb)
private lemma wcmb_aG {n} (H : SimpleGraph (Fin (n + 1))) :wcmb_q H=⨆C:H.ConnectedComponent,wcmb_g (
 wcmb_h C):=le_antisymm (wcmb_p fun _ ⟨u,_,h,e⟩=>e▸le_iSup (fun C=>wcmb_g (wcmb_h C)) (
 H.connectedComponentMk u) (wcmb_I (wcmb_i.mpr rfl) (wcmb_i.mpr (wcmb_K.mpr h.symm.reachable)))) (
 iSup_le fun C=>let⟨v,hv⟩:=C.exists_rep;hv▸((wcmb_z _).1 v (wcmb_i.mpr rfl)).le.trans (wcmb_p fun _
 ⟨_,h,e⟩=>
 e▸wcmb_aE (wcmb_K.mp (wcmb_i.mp (Finset.mem_of_mem_erase h)))))
private lemma wcmb_ae {n} (H : SimpleGraph (Fin (n + 1))) [Fintype H.ConnectedComponent] :(∀s:Finset
 H.ConnectedComponent,Module.finrank ℂ ↥(s.sup fun C=>wcmb_g (wcmb_h C))=∑C∈s,((wcmb_h C).card-1))∧
 Module.finrank ℂ (wcmb_q H)=∑C:H.ConnectedComponent,((wcmb_h C).card-1)∧Module.finrank ℂ (wcmb_q H)
 =n+1-Fintype.card H.ConnectedComponent:=by
 let _:=Classical.decEq H.ConnectedComponent
 have hs:∀s:Finset H.ConnectedComponent,Module.finrank ℂ ↥(s.sup fun C=>wcmb_g (wcmb_h C))=∑C∈s,((
  wcmb_h C).card-1):=fun s=>by induction s using Finset.induction_on with
  | empty=>simp
  | insert C s hC ih=>
   have hd:wcmb_g (wcmb_h C)⊓s.sup (fun D=>wcmb_g (wcmb_h D))=⊥:=eq_bot_iff.mpr fun y ⟨a,b⟩=>
    Subtype.ext<|funext fun u=>if hu:u∈wcmb_h C then(Finset.sup_le fun _ h' _ hz=>wcmb_y.mp hz u fun
    m=>
    hC ((wcmb_i.mp hu).symm.trans (wcmb_i.mp m)▸h'):
    _≤LinearMap.ker ((LinearMap.proj u).comp (wcmb_n n).subtype)) b else wcmb_y.mp a u hu
   have h:=wcmb_T (wcmb_g (wcmb_h C)) (s.sup fun D=>wcmb_g (wcmb_h D));rw[Finset.sup_insert,
    Finset.sum_insert hC];rwa[hd,finrank_bot,add_zero,(wcmb_z _).2,ih] at h
 have h1:Module.finrank ℂ (wcmb_q H)=∑C:H.ConnectedComponent,((wcmb_h C).card-1):=by
  rw[wcmb_aG,←
  Finset.sup_univ_eq_iSup,hs]
 have ha:(∑C:H.ConnectedComponent,((wcmb_h C).card-1))+Fintype.card H.ConnectedComponent=n+1:=by
  rw[←Finset.card_univ,Finset.card_eq_sum_ones,←Finset.sum_add_distrib,Finset.sum_congr rfl fun C _
   =>Nat.sub_add_cancel (let⟨u,h⟩:=C.exists_rep;Finset.card_pos.mpr ⟨u,wcmb_i.mpr h⟩),←
   Finset.card_biUnion fun _ _ _ _ ne=>Finset.disjoint_left.mpr fun _ a b=>
   ne ((wcmb_i.mp a).symm.trans (wcmb_i.mp b)),
   Finset.eq_univ_iff_forall.mpr fun _=>Finset.mem_biUnion.mpr ⟨_,by simp,wcmb_i.mpr rfl⟩,
   Finset.card_fin]
 exact⟨hs,h1,by omega⟩
private noncomputable def wcmb_M {n} (u v : Fin (n + 1)) :=LinearMap.ker (vertexCoord u-vertexCoord
 v)
private lemma wcmb_3 {n} {G : SimpleGraph (Fin (n + 1))} {H} :H∈graphicArrangement G↔∃u v,G.Adj u v∧
 H=wcmb_M u v:=by
 change H∈wcmb_X _ (wcmb_A _ _)↔_;simp[wcmb_L,wcmb_a,wcmb_M,eq_comm]
private lemma wcmb_4 {n} (u v : Fin (n + 1)) :wcmb_f (wcmb_M u v)=Submodule.span ℂ {wcmb_c u v}:=by
 rw[wcmb_M,←wcmb_ay];refine(wcmb_D (wcmb_F (wcmb_az.mpr fun _=>id)) ?_).symm
 by_cases h:u=v
 · subst h;rw[wcmb_ar,map_zero,LinearMap.ker_zero];simp[wcmb_H]
 · have:=wcmb_Z (f:=wcmb_G n (wcmb_c u v)) (by simp[wcmb_2 h])
   rw[finrank_span_singleton (wcmb_2 h),wcmb_H];omega
private lemma wcmb_aH {n} (u v : Fin (n + 1)) :wcmb_M u v=wcmb_M v u:=by
 ext;simp only[wcmb_M,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero];exact eq_comm
private lemma wcmb_af {n} (G : SimpleGraph (Fin (n + 1))) :∀H∈graphicArrangement G,Module.finrank ℂ
 H+1=n:=fun _ h=>
 let⟨u,v,a,e⟩:=wcmb_3.mp h;e▸wcmb_Z (by rw[←wcmb_ay];simp[wcmb_2 a.ne])
private def wcmb_5 {n} (G : SimpleGraph (Fin (n + 1))) (S : Finset (Submodule ℂ (Fin n → ℂ))) :
 SimpleGraph (Fin (n+1)) where
 Adj u v:=G.Adj u v∧wcmb_M u v∈S
 symm:=⟨fun _ _ h=>⟨h.1.symm,wcmb_aH _ _▸h.2⟩⟩
 loopless:=⟨fun _ h=>h.1.ne rfl⟩
private lemma wcmb_as {n} {G : SimpleGraph (Fin (n + 1))} {S} (hS : S ⊆ graphicArrangement G) :
 wcmb_f (wcmb_d S)=wcmb_q (wcmb_5 G S):=by
 rw[wcmb_aC,wcmb_q];exact le_antisymm (iSup₂_le fun _ m=>
  let⟨u,v,h,e⟩:=wcmb_3.mp (hS m)
  e▸wcmb_4 u v▸wcmb_F (wcmb_k ⟨u,v,⟨h,e▸m⟩,rfl⟩))
  (wcmb_p fun _ ⟨u,v,⟨_,m⟩,e⟩=>
   e▸(le_iSup₂ (f:=fun H (_:H∈S)=>wcmb_f H) _ m) (wcmb_4 u v▸wcmb_k rfl))
private lemma wcmb_aI {n} (G : SimpleGraph (Fin (n + 1))) (hc : G.Connected) :IsEssentialArrangement
 (graphicArrangement G):=⟨wcmb_af G,eq_bot_iff.mpr fun z hz=>funext fun i=>by
 have w:∀{a b},G.Walk a b→ vertexCoord a z=vertexCoord b z:=fun p=>by
  induction p with
  | nil=>rfl
  | @cons x y _ h _ ih=>exact(sub_eq_zero.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
    hz (wcmb_M x y)) (wcmb_3.mpr ⟨x,y,h,rfl⟩))).trans ih
 simpa[vertexCoord,Fin.is_lt] using w (Classical.choice (hc i.castSucc (Fin.last n)))⟩
private lemma wcmb_aJ {n} :∀(G:SimpleGraph (Fin (n+1))) {B:Finset (Fin (n+1))},B.card≤n→
 IsTwoConnectedInduced G B→∃X∈blownUpLocus (minimalBuildingSet (graphicArrangement G)),wcmb_f X=
 wcmb_g B:=fun G {B} Bc B2=>by
 let _:=wcmb_E n;set A:=graphicArrangement G
 set SB:=wcmb_A (wcmb_f · ≤wcmb_g B) A;have sA:SB⊆A:=fun _ h=>(wcmb_a.mp h).1
 have mS:∀{u v},G.Adj u v→(wcmb_M u v∈SB↔u∈B∧v∈B):=fun{u v} h=>by
  rw[wcmb_a,and_iff_right (wcmb_3.mpr ⟨u,v,h,rfl⟩),wcmb_4,Submodule.span_le,Set.singleton_subset_iff
   ,SetLike.mem_coe,wcmb_y]
  exact⟨fun d=>⟨by_contra fun a=>by
   simpa[wcmb_c,h.ne'] using d u a,
   by_contra fun a=>by simpa[wcmb_c,h.ne] using d v a⟩,fun⟨a,b⟩=>wcmb_y.mp (wcmb_I a b)⟩
 set X:=wcmb_d SB;have h3:=B2.1
 have an:wcmb_f X=wcmb_g B:=by
  obtain⟨v0,ov⟩:=Finset.card_pos.mp (by omega:0<B.card)
  rw[wcmb_as sA];refine le_antisymm (wcmb_p fun _ ⟨_,_,⟨h,m⟩,e⟩=>
   e▸wcmb_I ((mS h).mp m).1 ((mS h).mp m).2) (((wcmb_z B).1 v0 ov).le.trans<|
   wcmb_p fun _ ⟨u,hu,e⟩=>e▸wcmb_aE ?_)
  obtain⟨p⟩:=B2.2.1 ⟨u,Finset.mem_of_mem_erase hu⟩ ⟨v0,ov⟩;exact⟨p.map (G':=wcmb_5 G SB) ⟨
   Subtype.val,fun{x z} h=>⟨h,(mS h).mpr ⟨x.2,z.2⟩⟩⟩⟩
 have lc:wcmb_j A X=SB:=le_antisymm (fun _ h=>wcmb_a.mpr ⟨(wcmb_a.mp h).1,an▸wcmb_aA.mpr (wcmb_a.mp
  h).2⟩) fun _ h=>wcmb_a.mpr ⟨sA h,biInf_le _ h⟩
 have cd:wcmb_e SB=B.card-1:=by dsimp only[wcmb_e,wcmb_b];rw[←wcmb_H,an,(wcmb_z
  B).2]
 refine⟨X,wcmb_B.mpr ⟨wcmb_t.mpr ⟨⟨SB,sA,rfl⟩,fun h=>by
  dsimp only[wcmb_e,wcmb_b] at cd;rw[show wcmb_d SB=⊤ from h] at cd;simp at cd;omega,
  fun hr=> ?_⟩,by change 2≤wcmb_e SB;omega,fun h=>by
   dsimp only[wcmb_e,wcmb_b] at cd;rw[show wcmb_d SB=⊥ from h] at cd;simp at cd;omega⟩,
  an⟩
 obtain⟨S1,S2,h1,h2,_,hu,rk⟩:=(wcmb_aa (wcmb_af G) ⟨SB,sA,rfl⟩).mp hr;change S1∪S2=wcmb_j A X at hu;
  change wcmb_e (wcmb_j A X)=_ at rk;rw[lc] at hu rk
 let vs T:=wcmb_A (fun u=>∃v∈B,(wcmb_5 G T).Adj u v) B
 have sd:∀T1 T2,T2.Nonempty→T1∪T2=SB→ wcmb_e SB=wcmb_e T1+wcmb_e T2→2*(vs T1).card≤2*wcmb_e T1+(vs
  T1∩vs T2).card:=by
  intro T1 T2 n2 uT rT;set G1:=wcmb_5 G T1
  let _:=Fintype.ofFinite G1.ConnectedComponent;let _:=Classical.decEq G1.ConnectedComponent
  let N:=Finset.univ.filter fun C:G1.ConnectedComponent=>2≤(wcmb_h C).card
  have tB:∀{u v},G1.Adj u v→ u∈B∧v∈B:=fun h=>(mS h.1).mp (uT▸Finset.mem_union_left T2 h.2)
  have hU:N.biUnion wcmb_h=vs T1:=Finset.ext fun u=>by
   simp only[Finset.mem_biUnion,N,Finset.mem_filter,Finset.mem_univ,true_and,vs,wcmb_a];refine⟨fun⟨C
    ,hC,hu⟩=> ?_,fun⟨_,v,_,h⟩=>⟨_,Finset.one_lt_card.mpr ⟨u,wcmb_i.mpr rfl,v,wcmb_i.mpr (wcmb_K.mpr
    h.symm.reachable),h.ne⟩,wcmb_i.mpr rfl⟩⟩
   obtain⟨w,hw,ne⟩:=Finset.exists_mem_ne hC u;obtain⟨p⟩:=wcmb_K.mp ((wcmb_i.mp hu).trans (wcmb_i.mp
    hw).symm)
   cases p with
   | nil=>exact(ne rfl).elim
   | cons h=>exact⟨(tB h).1,_,(tB h).2,h⟩
  have pd:(N:Set G1.ConnectedComponent).PairwiseDisjoint wcmb_h:=fun _ _ _ _ ne=>
   Finset.disjoint_left.mpr fun _ a b=>ne ((wcmb_i.mp a).symm.trans (wcmb_i.mp b))
  have ad:(∑C∈N,((wcmb_h C).card-1))+N.card=(vs T1).card:=by
   rw[←hU,Finset.card_biUnion pd,Finset.card_eq_sum_ones,←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun _ h=>Nat.sub_add_cancel (by
    have:=(Finset.mem_filter.mp h).2;omega)
  have r1:wcmb_e T1=∑C∈N,((wcmb_h C).card-1):=by
   dsimp only[wcmb_e,wcmb_b];rw[←wcmb_H,wcmb_as (Finset.subset_union_left.trans (uT▸sA)),(wcmb_ae G1
    ).2.1];exact(Finset.sum_subset N.subset_univ fun _ _ h=>by simp[N] at h;omega).symm
  have ct:∀C∈N,2≤(wcmb_h C∩vs T2).card:=fun C hC=>by_contra fun lt=>by
   set K:=wcmb_h C;have K2:2≤K.card:=(Finset.mem_filter.mp hC).2;have KB:K⊆B:=fun _ m=>(wcmb_a.mp (
    hU▸Finset.mem_biUnion.mpr ⟨C,hC,m⟩)).1
   obtain⟨b,hb⟩:(B\K).Nonempty:=wcmb_Q fun e=>by
    have:=Finset.single_le_sum (f:=fun D=>(wcmb_h D).card-1) (fun _ _=>Nat.zero_le _) hC;rw[show
     wcmb_h C=B from le_antisymm KB (Finset.sdiff_eq_empty_iff_subset.mp e)] at this;have:wcmb_e T2≠
     0:=mt wcmb_m.mp (wcmb_9 (wcmb_af G) (Finset.subset_union_right.trans (uT▸sA)) n2);omega
   obtain⟨v,vK,kv⟩:∃v∈K,∀x∈K∩vs T2,x=v:=if e:(K∩vs T2).Nonempty then let⟨v,m⟩:=e;⟨v,(
    Finset.mem_inter.mp m).1,fun _ u=>Finset.card_le_one_iff.mp (by omega) u m⟩ else
    let⟨v,m⟩:=Finset.card_pos.mp (by omega:0<K.card);⟨v,m,fun _ u=>(e ⟨_,u⟩).elim⟩;obtain⟨a,aK,av⟩:=
     Finset.exists_mem_ne (by omega:1<K.card) v;obtain⟨bB,bn⟩:=Finset.mem_sdiff.mp hb
   have st:∀{x y:(B.erase v:Finset _)},(G.induce _).Walk x y→ x.1∈K→ y.1∈K:=by
    intro x y p;induction p with
    | nil=>exact id
    | @cons x z _ h _ ih=>
     intro xK;have xB:=Finset.mem_of_mem_erase x.2;have zB:=Finset.mem_of_mem_erase z.2;exact(
      Finset.mem_union.mp (uT.symm▸(mS h).mpr ⟨xB,zB⟩)).elim (fun m=>ih (wcmb_i.mpr (wcmb_i.mp xK▸
      wcmb_K.mpr (SimpleGraph.Adj.reachable (G:=G1) ⟨h.symm,wcmb_aH x.1 z.1▸m⟩)))) fun m=>((
      Finset.mem_erase.mp x.2).1 (kv _ (Finset.mem_inter.mpr ⟨xK,wcmb_a.mpr ⟨xB,z.1,zB,h,m⟩⟩))).elim
   exact bn (st (Classical.choice (B2.2.2 v (KB vK) ⟨a,Finset.mem_erase.mpr ⟨av,KB aK⟩⟩ ⟨b,
    Finset.mem_erase.mpr ⟨fun e=>bn (e▸vK),bB⟩⟩)) aK)
  have:N.card*2≤(vs T1∩vs T2).card:=by
   rw[←hU,Finset.biUnion_inter,Finset.card_biUnion fun _ a _ b ne=>
    (pd a b ne).mono Finset.inter_subset_left Finset.inter_subset_left]
   simpa using Finset.sum_le_sum ct
  omega
 have:=sd S1 S2 h2 hu rk;have:=Finset.inter_comm (vs S2) (vs S1)▸sd S2 S1 h1 (Finset.union_comm S1
  S2▸hu) (add_comm (wcmb_e S1) _▸rk)
 have cv:vs S1∪vs S2=B:=le_antisymm (Finset.union_subset (fun _ h=>(wcmb_a.mp h).1) fun _ h=>(
  wcmb_a.mp h).1) fun u uB=>by
  obtain⟨w,hw,ne⟩:=Finset.exists_mem_ne (by omega:1<B.card) u;obtain⟨p⟩:=B2.2.1 ⟨u,uB⟩ ⟨w,hw⟩;cases
   p with
  | nil=>exact(ne rfl).elim
  | @cons _ z _ h=>exact Finset.mem_union.mpr ((Finset.mem_union.mp (hu.symm▸(mS h).mpr ⟨uB,z.2⟩)
    ).imp (fun m=>wcmb_a.mpr ⟨uB,z.1,z.2,h,m⟩) fun m=>wcmb_a.mpr ⟨uB,z.1,z.2,h,m⟩)
 have:=cv▸Finset.card_union_add_card_inter (vs S1) (vs S2);omega
private lemma wcmb_aU {n} :∀(G:SimpleGraph (Fin (n+1))) {X},X∈blownUpLocus (minimalBuildingSet (
 graphicArrangement G))→∃B,B.card≤n∧IsTwoConnectedInduced G B∧wcmb_f X=wcmb_g B:=fun G {X} hX=>by
 let _:=wcmb_E n;set A:=graphicArrangement G;obtain⟨Xm,c2,Xb⟩:=wcmb_B.mp hX;obtain⟨Xl,_,Xr⟩:=
  wcmb_t.mp Xm
 set S:=wcmb_j A X;set GX:=wcmb_5 G S;have sA:S⊆A:=fun _ h=>(wcmb_a.mp h).1
 let _:=Fintype.ofFinite GX.ConnectedComponent;let _:=Classical.decEq GX.ConnectedComponent
 have an:wcmb_f X=wcmb_q GX:=by rw[←wcmb_s Xl,wcmb_as sA]
 have fr:n-Module.finrank ℂ X=∑C:GX.ConnectedComponent,((wcmb_h C).card-1):=by rw[←
  wcmb_H,an,(wcmb_ae
  GX).2.1]
 obtain⟨C0,oC⟩:∃C:GX.ConnectedComponent,2≤(wcmb_h C).card:=by
  by_contra a;rw[Finset.sum_eq_zero fun C _=>by have:=not_exists.mp a C;omega] at fr;omega
 have sp:∀(B1:Finset (Fin (n+1))) (U:Submodule ℂ (wcmb_n n)),2≤B1.card→1≤n-Module.finrank ℂ X-(
  B1.card-1)→Module.finrank ℂ U≤n-Module.finrank ℂ X-(B1.card-1)→(∀{u v},GX.Adj u v→(u∈B1∧v∈B1)∨
  wcmb_c u v∈U)→False:=fun B1 U b1 p2 u2 ed=>by
  set S1:=wcmb_A (wcmb_f · ≤wcmb_g B1) S
  have rU:∀{T} (W:Submodule ℂ (wcmb_n n)),(∀H∈T,wcmb_f H≤W)→ wcmb_e T≤Module.finrank ℂ W:=fun W h=>
   by rw[wcmb_e,wcmb_b,←wcmb_H,wcmb_aC];exact Submodule.finrank_mono (iSup₂_le
   h)
  have r1:=(rU (T:=S1) (wcmb_g B1) fun _ h=>(wcmb_a.mp h).2).trans_eq (wcmb_z B1).2
  have r2:=(rU (T:=S\S1) U fun _ h=>by
   obtain⟨mS,n1⟩:=Finset.mem_sdiff.mp h;obtain⟨u,v,a,rfl⟩:=wcmb_3.mp (sA mS);rw[wcmb_4,
    Submodule.span_le,Set.singleton_subset_iff];exact(ed ⟨a,mS⟩).resolve_left fun⟨x,y⟩=>
    n1 (wcmb_a.mpr ⟨mS,by simpa[wcmb_4,Submodule.span_le] using wcmb_I x y⟩)).trans u2
  have rS:wcmb_e S=n-Module.finrank ℂ X:=by dsimp only[wcmb_e,wcmb_b];rw[wcmb_s
   Xl]
  have hu:S1∪S\S1=S:=Finset.union_sdiff_of_subset fun _ h=>(wcmb_a.mp h).1;have:=wcmb_ak S1 (S\S1)▸
   wcmb_C (wcmb_d S1) (wcmb_d (S\S1));rw[hu] at this;dsimp only[wcmb_e] at * ;have ne:∀{T},0< wcmb_e
   (n:=n) T→T.Nonempty:=fun h=>
   wcmb_Q fun e=>by
    rw[e,show wcmb_e ∅=0 from wcmb_m.mpr (by simp[wcmb_d])] at h;omega
  exact Xr ((wcmb_aa (wcmb_af G) Xl).mpr ⟨S1,S\S1,ne (by dsimp only[wcmb_e,S1] at *;omega),ne (by
   dsimp only[wcmb_e,S1] at *;omega),Finset.disjoint_sdiff,hu,by
   dsimp only[wcmb_e,S1,S,A] at *;omega⟩)
 set B:=wcmb_h C0
 have un:∀C≠C0,(wcmb_h C).card≤1:=fun C1 ne=>by_contra fun gt=>by
  have es:=(Finset.add_sum_erase Finset.univ (fun C=>(wcmb_h C).card-1) (Finset.mem_univ C0)).symm;
   have:=Finset.single_le_sum (f:=fun C=>(wcmb_h C).card-1) (fun _ _=>Nat.zero_le _) (
   Finset.mem_erase.mpr ⟨ne,Finset.mem_univ C1⟩);exact sp B ((Finset.univ.erase C0).sup fun C=>
   wcmb_g (wcmb_h C)) oC (by dsimp only[B];omega) (by rw[(wcmb_ae GX).1];dsimp only[B];omega) fun{u
   v} h=>
   have rc:=wcmb_K.mpr h.symm.reachable
   if e:GX.connectedComponentMk u=C0 then .inl ⟨wcmb_i.mpr e,wcmb_i.mpr (e▸rc)⟩
   else .inr (Finset.le_sup (f:=fun C=>wcmb_g (wcmb_h C)) (by simp[e]) (wcmb_I (wcmb_i.mpr rfl) (
    wcmb_i.mpr rc)))
 have nB:wcmb_f X=wcmb_g B:=by
  rw[an,wcmb_aG];exact le_antisymm (iSup_le fun C=>if e:C=C0 then e▸le_rfl else(wcmb_O (by
   rw[(wcmb_z _).2];have:=un C e;omega)).le.trans bot_le) (le_iSup (fun C=>wcmb_g (wcmb_h C)) C0)
 have cd:n-Module.finrank ℂ X=B.card-1:=by rw[←wcmb_H,nB,(wcmb_z B).2]
 have:=mt wcmb_O Xb;have:=wcmb_v X;obtain⟨u0,ou⟩:=Finset.card_pos.mp (by omega:0<B.card)
 refine⟨B,by omega,⟨by omega,have:Nonempty (B:Set (Fin (n+1))):=⟨⟨u0,ou⟩⟩
  ⟨fun⟨u,hu⟩ ⟨w,hw⟩=>wcmb_aF (Classical.choice (wcmb_K.mp ((wcmb_i.mp hu).trans (wcmb_i.mp hw).symm)
   )) (fun h ha=>⟨h.1,wcmb_i.mpr (wcmb_i.mp ha▸wcmb_K.mpr h.symm.reachable)⟩) hu hw⟩,
  fun v hv=>by_contra fun nc=> ?_⟩,nB⟩
 set BE:=B.erase v;set H':=G.induce (BE:Set (Fin (n+1)));have Ec:BE.card=B.card-1:=
  Finset.card_erase_of_mem hv;obtain⟨a0,oa⟩:BE.Nonempty:=Finset.card_pos.mp (by omega)
 obtain⟨⟨b0,ob⟩,nr⟩:∃b,¬H'.Reachable ⟨a0,oa⟩ b:=by
  by_contra a;have:Nonempty (BE:Set (Fin (n+1))):=⟨⟨a0,oa⟩⟩;exact nc ⟨fun x y=>(not_not.mp (
   not_exists.mp a x)).symm.trans (not_not.mp (not_exists.mp a y))⟩
 let D1:=wcmb_A (fun u=>∃h,H'.Reachable ⟨a0,oa⟩ ⟨u,h⟩) BE;let D2:=BE\D1
 have sD:D1⊆BE:=fun _ h=>(wcmb_a.mp h).1;have:0<D1.card:=Finset.card_pos.mpr ⟨a0,wcmb_a.mpr ⟨oa,oa,
  .refl _⟩⟩;have:0<D2.card:=Finset.card_pos.mpr ⟨b0,Finset.mem_sdiff.mpr ⟨ob,fun h=>nr (wcmb_a.mp h
  ).2.2⟩⟩;have:=Finset.card_sdiff_add_card_eq_card sD;have c1:(insert v D1).card=D1.card+1:=
  Finset.card_insert_of_notMem fun h=>(Finset.mem_erase.mp (sD h)).1 rfl;have c2':(insert v D2).card
  =D2.card+1:=Finset.card_insert_of_notMem fun h=>(Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1
  rfl;refine sp (insert v D1) (wcmb_g (insert v D2)) (by omega) (by dsimp only[D2] at *;omega) (by
  rw[(wcmb_z _).2,c2'];dsimp only[D2] at *;omega) fun{u w} h=> ?_;have rc:=wcmb_K.mpr
  h.symm.reachable;have Cu:GX.connectedComponentMk u=C0:=by_contra fun ne=>(not_le_of_gt (
  Finset.one_lt_card.mpr ⟨u,wcmb_i.mpr rfl,w,wcmb_i.mpr rc,h.ne⟩)) (un _ ne)
 have uB:u∈B:=wcmb_i.mpr Cu;have wB:w∈B:=wcmb_i.mpr (Cu▸rc);have cl:∀{x y},y∈B→G.Adj x y→ x∈D1→ y∈
  insert v D1:=fun{x y} yB a x1=>
  if e:y=v then e▸Finset.mem_insert_self _ _ else let⟨hx,rx⟩:=(wcmb_a.mp x1).2;
   Finset.mem_insert_of_mem (wcmb_a.mpr ⟨Finset.mem_erase.mpr ⟨e,yB⟩,_,rx.trans (
   SimpleGraph.Adj.reachable (show H'.Adj ⟨x,hx⟩ ⟨y,Finset.mem_erase.mpr ⟨e,yB⟩⟩ from a))⟩)
 have m2:∀{x},x∈B→ x∉D1→ x∈insert v D2:=fun xB n1=>
  if e:_=v then e▸Finset.mem_insert_self _ _
  else Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨e,xB⟩,n1⟩)
 exact if u1:u∈D1 then .inl ⟨Finset.mem_insert_of_mem u1,cl wB h.1 u1⟩ else if w1:w∈D1 then .inl ⟨cl
  uB h.1.symm w1,Finset.mem_insert_of_mem w1⟩ else .inr (wcmb_I (m2 uB u1) (m2 wB w1))
private lemma wcmb_aK {n α} [DecidableEq α] :∀(r:Finset α→ℕ),r ∅=0→(∀{X Y:Finset α},X⊆Y→ r X≤r Y)→(∀
 X Y,r (X∪Y)+r (X∩Y)≤r X+r Y)→∀k (F:Fin n→Finset α),∑i,(F i).card≤k→(∀J:Finset (Fin n),J.card≤r (
 J.biUnion F))→∃e:Fin n→ α,(∀i,e i∈F i)∧∀J:Finset (Fin n),J.card≤r (J.image e)
 | r,r0,rm,rs,k,F,hk,hF=>by
  by_cases h1:∀i,(F i).card≤1
  · choose e he using fun i=>wcmb_Q fun q:F i=∅=>by
     have:=hF {i};simp[q,r0] at this
    exact⟨e,he,fun J=>(hF J).trans (rm fun _ m=>let⟨i,j,x⟩:=Finset.mem_biUnion.mp m;
     Finset.mem_image.mpr ⟨i,j,Finset.card_le_one_iff.mp (h1 i) (he i) x⟩)⟩
  · obtain⟨i0,oi⟩:∃i,1<(F i).card:=by simpa using h1
    obtain⟨a,ha,_,_,_⟩:=Finset.one_lt_card.mp oi
    cases k with
    | zero=>exact absurd (Finset.single_le_sum (f:=fun i=>(F i).card) (fun _ _=>Nat.zero_le _) (
      Finset.mem_univ i0)) (by omega)
    | succ k=>
     have dc:∀{S},S⊆F i0→S.card<(F i0).card→(∀J:Finset (Fin n),J.card≤r (J.biUnion (Function.update
      F i0 S)))→∃e,(∀i,e i∈F i)∧∀J:Finset (Fin n),J.card≤r (J.image e):=fun hS lt ho=>
      let⟨e,he,hr⟩:=wcmb_aK r r0 rm rs k _ (Nat.le_of_lt_succ ((Finset.sum_lt_sum (fun i _=>by
       by_cases q:i=i0<;>simp[q,lt.le]) ⟨i0,by simp,by simp[lt]⟩).trans_le hk)) ho;⟨e,fun i=>if q:i=
       i0 then q▸hS (by simpa[q] using he i) else by simpa[q] using he i,hr⟩
     by_cases ho:∀J:Finset (Fin n),J.card≤r (J.biUnion (Function.update F i0 ((F i0).erase a)))
     · exact dc (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem ha) ho
     · refine dc (Finset.singleton_subset_iff.mpr ha) (by simpa using oi) fun J2=>by_contra fun h2=>
        ?_
       obtain⟨J1,h1⟩:∃J:Finset (Fin n),r (J.biUnion _)<J.card:=by simpa using ho
       replace h2:=not_le.mp h2
       have mm:∀(J:Finset (Fin n)) S,r (J.biUnion (Function.update F i0 S))<J.card→ i0∈J∧J.biUnion (
        Function.update F i0 S)=S∪(J.erase i0).biUnion F:=fun J S h=>by
        have m:i0∈J:=by_contra fun hn=>h.not_ge<|by
         rw[Finset.biUnion_congr rfl fun i m=>Function.update_of_ne (fun e:i=i0=>hn (e▸m)) S F];
          exact hF J
        refine⟨m,?_⟩;conv_lhs=>rw[←Finset.insert_erase m]
        rw[Finset.biUnion_insert,Function.update_self,Finset.biUnion_congr rfl fun _ h=>
         Function.update_of_ne (Finset.mem_erase.mp h).1 _ _]
       obtain⟨m1,u1⟩:=mm J1 _ h1;obtain⟨m2,u2⟩:=mm J2 _ h2
       set K1:=J1.erase i0;set K2:=J2.erase i0;have hsm:=rs ((F i0).erase a∪K1.biUnion F) ({a}∪
        K2.biUnion F);have hru:=hF (insert i0 (K1∪K2))
       rw[Finset.card_insert_of_notMem (by simp[K1,K2]),show(insert i0 (K1∪K2)).biUnion F=((F i0
        ).erase a∪K1.biUnion F)∪({a}∪K2.biUnion F) by
        ext x;by_cases e:x=a<;>simp[Finset.union_biUnion,e,ha]] at hru
       have:=(hF (K1∩K2)).trans<|rm (X:=(K1∩K2).biUnion F) (Y:=((F i0).erase a∪K1.biUnion F)∩({a}∪
        K2.biUnion F)) fun _ x=>
        let⟨i,m,xi⟩:=Finset.mem_biUnion.mp x;Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (
         Finset.mem_biUnion.mpr ⟨i,(Finset.mem_inter.mp m).1,xi⟩),Finset.mem_union_right _ (
         Finset.mem_biUnion.mpr ⟨i,(Finset.mem_inter.mp m).2,xi⟩)⟩
       rw[u1] at h1;rw[u2] at h2;have:=Finset.card_erase_add_one m1;have:=Finset.card_erase_add_one
        m2;have:=Finset.card_union_add_card_inter K1 K2;dsimp only[K1,K2] at *;omega
/-- For any connected graph `Gamma` on `Fin (n + 1)` with `n >= 1`, its graphic arrangement is
essential and the minimal building set is coordinate-aligned if and only if `Gamma` has a
block host tree. -/
theorem graphicMinimal_aligned_iff_hasBlockHostTree {n : ℕ} (hn : 1 ≤ n)
    (Gamma : SimpleGraph (Fin (n + 1))) (hconn : Gamma.Connected) :
    IsEssentialArrangement (graphicArrangement Gamma) ∧
      (IsCoordinateAligned (minimalBuildingSet (graphicArrangement Gamma)) ↔
        HasBlockHostTree Gamma) := by
 have _:=hn;refine⟨wcmb_aI Gamma hconn,(wcmb_aT _).trans ⟨?_,?_⟩⟩
 · rintro⟨w,hw⟩;let _:=Classical.decEq (Sym2 (Fin (n+1)))
   let Ai i:=wcmb_A (fun u=>∀B,B.card≤n→IsTwoConnectedInduced Gamma B→ w i∈wcmb_g B→ u∈B)
    Finset.univ
   have wA:∀i,w i∈wcmb_g (Ai i):=fun i=>wcmb_y.mpr fun u hu=>by
    simp only[Ai,wcmb_a,Finset.mem_univ,true_and,not_forall] at hu;obtain⟨B,_,_,m,nu⟩:=hu;exact
     wcmb_y.mp m u nu
   let F i:=Finset.univ.filter fun e:Sym2 (Fin (n+1))=>¬e.IsDiag∧∀u∈e,u∈Ai i
   let fg (E:Finset (Sym2 (Fin (n+1)))):=SimpleGraph.fromEdgeSet (E:Set (Sym2 (Fin (n+1))))
   have gm:∀{X Y},X⊆Y→ wcmb_q (fg X)≤wcmb_q (fg Y):=fun h=>Submodule.span_mono fun _ ⟨u,v,a,e⟩=>⟨u,v
    ,SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h) a,e⟩
   obtain⟨e,he,eJ⟩:=wcmb_aK (fun E=>Module.finrank ℂ (wcmb_q (fg E))) (by
    rw[show wcmb_q (fg ∅)=⊥ by simp[fg,wcmb_q]];simp) (fun h=>Submodule.finrank_mono (gm h)) (fun X
    Y=>by
    have:=Submodule.finrank_mono (s:=wcmb_q (fg (X∪Y))) (t:=wcmb_q (fg X)⊔wcmb_q (fg Y)) (wcmb_p fun
     _ ⟨u,v,⟨m,d⟩,q⟩=>q▸(Finset.mem_union.mp m).elim (fun x=>Submodule.mem_sup_left (wcmb_k ⟨u,v,⟨x,
     d⟩,rfl⟩)) fun x=>Submodule.mem_sup_right (wcmb_k ⟨u,v,⟨x,d⟩,rfl⟩));have:=Submodule.finrank_mono
     (le_inf (gm (X:=X∩Y) Finset.inter_subset_left) (gm Finset.inter_subset_right))
    have:=wcmb_T (wcmb_q (fg X)) (wcmb_q (fg Y));omega)
    _ F le_rfl fun J=>by
     rw[←wcmb_W w J];refine Submodule.finrank_mono (wcmb_p fun _ ⟨i,m,q⟩=>q▸ ?_)
     obtain⟨v0,ov⟩:=wcmb_Q fun q:Ai i=∅=>
      w.ne_zero i (Subtype.ext<|funext fun u=>wcmb_y.mp (wA i) u (by simp[q]))
     exact(((wcmb_z _).1 v0 ov).le.trans<|wcmb_p fun _ ⟨u,hu,q⟩=>
      q▸wcmb_k ⟨u,v0,⟨Finset.mem_biUnion.mpr ⟨i,m,Finset.mem_filter.mpr ⟨by
       simp,Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp hu).1,
       by simp[Finset.mem_of_mem_erase hu,ov]⟩⟩,(Finset.mem_erase.mp hu).1⟩,rfl⟩) (wA i)
   set ET:=Finset.univ.image e;set T:=fg ET
   let _:=Fintype.ofFinite T.ConnectedComponent;let _:=Fintype.ofFinite T.edgeSet
   have Tc:T.Connected:=by
    have:n≤n+1-Fintype.card T.ConnectedComponent:=by
     simpa[T,ET,(wcmb_ae T).2.2] using eJ Finset.univ
    have:=Fintype.card_pos_iff.mpr ⟨T.connectedComponentMk 0⟩
    have:=Fintype.card_le_one_iff_subsingleton.mp (by omega:Fintype.card T.ConnectedComponent≤
     1)
    exact⟨fun _ _=>wcmb_K.mp (Subsingleton.elim _ _)⟩
   refine⟨T,SimpleGraph.isTree_iff_connected_and_card.mpr ⟨Tc,by
    have Te:T.edgeSet=ET:=by
     rw[SimpleGraph.edgeSet_fromEdgeSet,sdiff_eq_left];exact Set.disjoint_left.mpr fun _ x=>
      let⟨i,_,q⟩:=Finset.mem_image.mp x;q▸(Finset.mem_filter.mp (he i)).2.1
    have:ET.card≤n:=Finset.card_image_le.trans (by simp);have:=Tc.card_vert_le_card_edgeSet_add_one
    rw[Te,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.card_fin] at this⊢;omega⟩,
    fun B Bc B2=> ?_⟩
   obtain⟨X,hX,eX⟩:=wcmb_aJ Gamma Bc B2;obtain⟨S,hS⟩:=hw X hX;rw[eX] at hS
   have Sc:S.card=B.card-1:=by rw[←wcmb_W w S,←hS,(wcmb_z B).2]
   set TB:=fg (S.image e)
   have eB:∀x∈S.image e,∀u∈x,u∈B:=by
    rintro _ x u hu;obtain⟨i,m,rfl⟩:=Finset.mem_image.mp x;exact(wcmb_a.mp ((Finset.mem_filter.mp (
     he i)).2.2 u hu)).2 B Bc B2 (hS.symm▸wcmb_k ⟨i,m,rfl⟩)
   have le:wcmb_q TB≤wcmb_g B:=wcmb_p (by
    rintro _ ⟨u,v,a,rfl⟩;rw[SimpleGraph.fromEdgeSet_adj] at a
    exact wcmb_I (eB _ a.1 u (by simp)) (eB _ a.1 v (by simp)))
   have eq:=wcmb_D le (le_antisymm (Submodule.finrank_mono le) (by rw[(wcmb_z B).2,←Sc];exact eJ S))
   obtain⟨u0,ou⟩:=Finset.card_pos.mp (by have:=B2.1;omega:0<B.card);have:Nonempty (B:Set (Fin (n+1))
    ):=⟨⟨u0,ou⟩⟩;refine⟨fun⟨u,hu⟩ ⟨v,hv⟩=> ?_⟩
   have hr:TB.Reachable u v:=by_contra fun nr=>by
    let C:=wcmb_A (TB.Reachable u) Finset.univ
    have h0:wcmb_c u v∈LinearMap.ker ((∑x∈C,LinearMap.proj x).comp (wcmb_n n).subtype):=wcmb_p (by
     rintro _ ⟨a,b,e,rfl⟩;simp only[SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,
      LinearMap.sum_apply,LinearMap.proj_apply,Submodule.coe_subtype]
     have mb:b∈C↔a∈C:=by
      simp only[C,wcmb_a,Finset.mem_univ,true_and];exact⟨(·.trans e.symm.reachable),(·.trans
       e.reachable)⟩
     by_cases m:a∈C<;>simp[wcmb_c,Pi.single_apply,Finset.sum_sub_distrib,mb,m])
     (eq.symm▸wcmb_I hu hv)
    simp[wcmb_c,Pi.single_apply,Finset.sum_sub_distrib,C,wcmb_a,nr] at h0
   exact wcmb_aF (Classical.choice hr) (fun h _=>⟨SimpleGraph.fromEdgeSet_mono (
    Finset.coe_subset.mpr (Finset.image_subset_image S.subset_univ)) h,eB _ h.1 _ (by simp)⟩) hu hv
 · rintro⟨T,hT,hTB⟩;let _:=Fintype.ofFinite T.edgeSet;let _:=Classical.decRel T.Adj
   let qv:Fin n≃T.edgeFinset:=(Fintype.equivFinOfCardEq (by
    rw[Fintype.card_coe];have:=hT.card_edgeFinset;rw[Fintype.card_fin] at this;omega)).symm
   let ep i:=(qv i).1.out;let wf i:=wcmb_c (ep i).1 (ep i).2
   have qp:∀i,s((ep i).1,(ep i).2)=(qv i).1:=fun i=>Quot.out_eq _
   have ms:∀{S:Finset (Fin n)} {a b},T.Adj a b→(∀i,(qv i).1=s(a,b)→ i∈S)→ wcmb_c a b∈Submodule.span
    ℂ (wf '' S):=fun{S a b} h hi=>by
    let i:=qv.symm ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr h⟩
    have ei:(qv i).1=s(a,b):=congr_arg Subtype.val (qv.apply_symm_apply _)
    rcases Sym2.eq_iff.mp ((qp i).trans ei) with⟨x,y⟩ | ⟨x,y⟩
    · exact(show wf i=wcmb_c a b by simp[wf,x,y])▸wcmb_k ⟨i,hi i ei,rfl⟩
    · exact(show -wf i=wcmb_c a b from Subtype.ext (by ext;simp[wf,wcmb_c,x,y]))▸neg_mem (wcmb_k ⟨i,
       hi i ei,rfl⟩)
   have ws:∀{V} {H:SimpleGraph V} (g:V→Fin (n+1)) (S:Finset (Fin n)),(∀{a b},H.Adj a b→ wcmb_c (g a)
    (g b)∈Submodule.span ℂ (wf '' S))→∀{a b},H.Walk a b→ wcmb_c (g a) (g b)∈Submodule.span ℂ (wf ''
    S):=by
    intro V H g S hS a b p;induction p with
    | nil=>simp[wcmb_ar]
    | @cons a c d h _ ih=>exact wcmb_ad (g a) (g c) (g d)▸add_mem (hS h) ih
   have tp:⊤≤Submodule.span ℂ (Set.range wf):=by
    rw[←show wcmb_g Finset.univ=(⊤:Submodule ℂ (wcmb_n n)) by ext;simp[wcmb_y],
     (wcmb_z _).1 0 (by simp),←Set.image_univ,←Finset.coe_univ]
    exact wcmb_p fun _ ⟨u,_,q⟩=>q▸ws id Finset.univ (fun h=>ms h fun _ _=>by simp) (Classical.choice
     (hT.connected.preconnected u 0))
   refine⟨wcmb_U wf tp (by simp[wcmb_ap]),fun X hX=> ?_⟩
   obtain⟨B,Bc,B2,eX⟩:=wcmb_aU Gamma hX;obtain⟨v0,ov⟩:=Finset.card_pos.mp (by
    have:=B2.1;omega:0<B.card);refine⟨Finset.univ.filter fun i=>∀x∈(qv i).1,x∈B,?_⟩
   rw[eX,show(wcmb_U wf tp _:_→_)=wf by ext;simp[wcmb_U]]
   exact le_antisymm (((wcmb_z B).1 v0 ov).le.trans<|wcmb_p fun _ ⟨u,hu,q⟩=>
    q▸ws Subtype.val _ (fun{a c} h=>ms h fun i ei=>by simp[ei]) (Classical.choice ((hTB B Bc B2
     ).preconnected ⟨u,Finset.mem_of_mem_erase hu⟩ ⟨v0,ov⟩)))
    (wcmb_p fun _ ⟨i,m,q⟩=>by
     have g:=(Finset.mem_filter.mp m).2;rw[←qp i] at g
     exact q▸wcmb_I (g _ (by simp)) (g _ (by simp)))

/-- Graphic minimal-model criterion: for every connected simple graph `Gamma` on `n + 1` vertices
(`n >= 1`), `A_Gamma` is essential and `Y_{A_Gamma, G_{min}}` is a projective toric variety if
and only if `Gamma` admits a spanning host tree on which every biconnected block induces a
connected subtree. -/
theorem graphicMinimal_isToric_iff_hasBlockHostTree {n : ℕ} (hn : 1 ≤ n)
    (Gamma : SimpleGraph (Fin (n + 1))) (hconn : Gamma.Connected) :
    IsEssentialArrangement (graphicArrangement Gamma) ∧
      (IsProjectiveToricVariety (wonderfulCompactification (graphicArrangement Gamma)
        (minimalBuildingSet (graphicArrangement Gamma))) ↔ HasBlockHostTree Gamma) :=
  let h := graphicMinimal_aligned_iff_hasBlockHostTree hn Gamma hconn
  let hm := (minimalBuildingSet_isBuildingSet hn h.1).1
  ⟨h.1, (wonderfulCompactification_isToric_iff n hn _ _ h.1 hm).trans h.2⟩

/-- The braid arrangement `A(K_{n + 1})` is essential, any of its building sets is
coordinate-aligned if and only if `n + 1 <= 3`, and for `n >= 3` no building set of the braid
arrangement has a compatible `2`-grading. -/
theorem braidArrangement_aligned_and_grading {n : ℕ} (hn : 1 ≤ n) :
    IsEssentialArrangement (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) ∧
      (∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          (IsCoordinateAligned G ↔ n + 1 ≤ 3)) ∧
      (3 ≤ n → ∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          ¬ HasCompatibleGrading G 2) := by
 have hA:=wcmb_aI (⊤:SimpleGraph (Fin (n+1))) ⟨fun u v=>if e:u=v then e▸ .refl _ else
  SimpleGraph.Adj.reachable (G:=⊤) e⟩
 have ng:3≤n→∀G,IsBuildingSet (graphicArrangement (⊤:SimpleGraph (Fin (n+1)))) G→¬
  HasCompatibleGrading G 2:=fun n3 G hG ⟨W,Wn,Wi,Wt,WX⟩=>by
  have dW:W 0⊓W 1=⊥:=((Wi 0).mono_right (le_iSup₂ (f:=fun i (_:i≠0)=>W i) 1 (by
   omega))).eq_bot
  have ab:wcmb_f (n:=n) ⊤=⊥:=wcmb_O (by simp
   [wcmb_H])
  set U0:=wcmb_f (W 1);set U1:=wcmb_f (W 0);have h0:U0≠⊥:=fun h=>Wn 0 (by
   rwa[wcmb_aq.mp (h.trans ab.symm),inf_top_eq] at dW);have h1:U1≠⊥:=fun h=>Wn 1 (by
   rwa[wcmb_aq.mp (h.trans ab.symm),top_inf_eq] at dW)
  have hd:U0⊓U1=⊥:=by rw[inf_comm,←wcmb_aB,←wcmb_ac,Wt,ab]
  have ht:U0⊔U1=⊤:=by
   rw[sup_comm,←wcmb_ab,dW];exact Submodule.eq_top_of_finrank_eq (by simp[wcmb_H,wcmb_ap])
  have cS:∀S:Finset (Fin (n+1)),0<S.card→((⊤:SimpleGraph (Fin (n+1))).induce (S:Set (Fin (n+1)))
   ).Connected:=fun S h=>let⟨u,hu⟩:=Finset.card_pos.mp h;have:Nonempty (S:Set (Fin (n+1))):=⟨⟨u,hu⟩⟩
   ⟨fun x y=>if e:x=y then e▸ .refl _ else SimpleGraph.Adj.reachable (G:=(⊤:SimpleGraph _).induce _)
   (Subtype.coe_ne_coe.mpr e)⟩
  have hB:∀B:Finset (Fin (n+1)),B.card=3→ wcmb_g B≤(wcmb_g B⊓U0)⊔(wcmb_g B⊓U1):=fun B Bc y hy=>by
   obtain⟨X,hX,eX⟩:=wcmb_aJ ⊤ (by omega) ⟨by omega,cS B (by omega),
    fun v hv=>cS _ (by rw[Finset.card_erase_of_mem hv];omega)⟩
   obtain⟨Xm,c2,_⟩:=wcmb_B.mp hX;have aX:=congr_arg wcmb_f (WX X ((minimalBuildingSet_isBuildingSet
    hn hA).2 G hG Xm) c2);rw[wcmb_ac,wcmb_aB,wcmb_ab,wcmb_ab,eX] at aX;obtain⟨u0,m0,u1,m1,rfl⟩:=
    Submodule.mem_sup.mp (ht▸Submodule.mem_top:y∈U0⊔U1);have x0:u0∈wcmb_g B:=aX.symm▸⟨
    add_sub_cancel_right u0 u1▸sub_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right m1),
    Submodule.mem_sup_right m0⟩;exact Submodule.mem_sup.mpr ⟨u0,⟨x0,m0⟩,u1,⟨add_sub_cancel_left u0
    u1▸sub_mem hy x0,m1⟩,rfl⟩
  have pu:∀{u v},u≠v→ wcmb_c u v∈U0∨wcmb_c u v∈U1:=fun{u v} uv=>by
   obtain⟨p0,m0,p1,m1,ep⟩:=Submodule.mem_sup.mp (ht▸Submodule.mem_top:wcmb_c u v∈_)
   have pB:p0∈wcmb_g {u,v}:=wcmb_y.mpr fun y hy=>by
    obtain⟨x,hx⟩:(Finset.univ\({u,v,y}:Finset _)).Nonempty:=Finset.card_pos.mp (by
     have h:=Finset.card_sdiff_add_card_inter Finset.univ {u,v,y}
     have:(Finset.univ∩{u,v,y}).card≤3:=(Finset.card_le_card Finset.inter_subset_right).trans ((
      Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by
      simp))));rw[Finset.card_univ,Fintype.card_fin] at h;omega)
    simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at hy hx
    obtain⟨q0,⟨qB,q0U⟩,q1,⟨_,q1U⟩,eq⟩:=Submodule.mem_sup.mp (hB {u,v,x} (by
     simp[uv,Ne.symm hx.2.1,Ne.symm hx.2.2.1]) (wcmb_I (u:=u) (v:=v) (by simp) (by
     simp)))
    exact(sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp (hd▸⟨sub_mem m0 q0U,(show q1-p1=p0-q0 by
     rw[sub_eq_sub_iff_add_eq_add,add_comm q1,eq,ep])▸sub_mem q1U m1⟩)):p0=q0)▸wcmb_y.mp qB y (by
     simp[hy,Ne.symm hx.2.2.2])
   rw[(wcmb_z {u,v}).1 v (by simp),Finset.pair_comm,Finset.erase_insert (by simp[uv.symm]),
    Finset.coe_singleton,Set.image_singleton] at pB
   rcases Submodule.mem_span_singleton.mp pB with⟨c,ec⟩;exact if hc:c=0 then .inr (by
    rw[←ep,←ec,hc,zero_smul,zero_add];exact m1) else .inl (by
    rw[←inv_smul_smul₀ hc (wcmb_c u v),ec];exact U0.smul_mem c⁻¹ m0)
  let a1:Fin (n+1):=⟨1,by omega⟩
  have a10:a1≠0:=Fin.ne_of_val_ne Nat.one_ne_zero
  have st:∀{V V':Submodule ℂ (wcmb_n n)},V⊓V'=⊥→V'≠⊥→(∀{u v},u≠v→ wcmb_c u v∈V∨wcmb_c u v∈V')→
   wcmb_c a1 0∈V→False:=fun{V V'} d n' o ha=>n'<|by
   have al:⊤≤V:=by
    rw[←show wcmb_g Finset.univ=(⊤:Submodule ℂ (wcmb_n n)) by ext;simp[wcmb_y],
     (wcmb_z _).1 0 (by simp)]
    refine wcmb_p fun _ ⟨u,hu,e⟩=>e▸if ua:u=a1 then ua▸ha else ?_
    have u0:=(Finset.mem_erase.mp hu).1;exact(o u0).resolve_right fun hu'=>(o ua).elim (fun m=>
     wcmb_2 u0 ((Submodule.mem_bot ℂ).mp (d▸⟨wcmb_ad u a1 0▸add_mem m ha,hu'⟩))) fun m=>wcmb_2 a10 (
     (Submodule.mem_bot ℂ).mp (d▸⟨ha,(by
     rw[wcmb_ad u a1 0,add_sub_cancel_left]:wcmb_c u 0-wcmb_c u a1=wcmb_c a1 0)▸sub_mem hu' m⟩))
   rw[←top_inf_eq V',←top_unique al,d]
  exact(pu a10).elim (st hd h1 pu) (st (inf_comm U0 U1▸hd) h0 fun h=>(pu h).symm)
 refine⟨hA,fun G hG=>⟨fun⟨b,hb⟩=>by_contra fun gt=>ng (by omega) G hG ?_,fun _=>
  ⟨Pi.basisFun ℂ (Fin n),fun X _ c=>
   ⟨∅,by simp[wcmb_O (by omega:Module.finrank ℂ X=0)]⟩⟩⟩,ng⟩
 let i0:Fin n:=⟨0,by omega⟩;let i1:Fin n:=⟨1,by omega⟩
 refine wcmb_aD (W0:=Submodule.span ℂ (b '' ({i0}:Set (Fin n)))) (W1:=Submodule.span ℂ (b '' ({i0}ᶜ:
  Set (Fin n)))) (fun h=>b.ne_zero i0 ((Submodule.mem_bot ℂ).mp (h▸wcmb_k ⟨i0,rfl,rfl⟩))) (fun h=>
  b.ne_zero i1 ((Submodule.mem_bot ℂ).mp (h▸wcmb_k ⟨i1,Fin.ne_of_val_ne Nat.one_ne_zero,rfl⟩))) (
  b.linearIndependent.disjoint_span_image (by simp)) (by
  rw[←Submodule.span_union,←Set.image_union,Set.union_compl_self,Set.image_univ,
  b.span_eq])
  fun X XG c=> ?_
 obtain⟨S,rfl⟩:=hb X XG c;exact le_antisymm (wcmb_p fun _ ⟨i,hi,q⟩=>q▸if e:i=i0 then
  Submodule.mem_sup_left ⟨wcmb_k ⟨i,hi,rfl⟩,wcmb_k ⟨i,e,rfl⟩⟩ else Submodule.mem_sup_right ⟨wcmb_k ⟨
  i,hi,rfl⟩,wcmb_k ⟨i,e,rfl⟩⟩) (sup_le inf_le_left inf_le_left)

/-- Braid-arrangement dichotomy and torus rigidity: for every building set `G` of the essential
braid arrangement `A_{K_{n + 1}}` (`n >= 1`), `Y_{A_{K_{n + 1}}, G}` is toric if and only if
`n + 1 <= 3`, and for `n + 1 >= 4` (`n >= 3`) it admits no faithful regular `(C*)^1`-action. -/
theorem braidArrangement_isToric_iff {n : ℕ} (hn : 1 ≤ n) :
    IsEssentialArrangement (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) ∧
      (∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          (IsProjectiveToricVariety (wonderfulCompactification
            (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G) ↔ n + 1 ≤ 3)) ∧
      (3 ≤ n → ∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          ¬ HasFaithfulRegularTorusAction (wonderfulCompactification
            (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G) 1) :=
  let h := braidArrangement_aligned_and_grading hn
  ⟨h.1,
    fun G hG => (wonderfulCompactification_isToric_iff n hn _ G h.1 hG).trans (h.2.1 G hG),
    fun h3 G hG hf => h.2.2 h3 G hG
      ((wonderfulCompactification_hasFaithfulTorusAction_iff hn h.1 hG 1).mp hf)⟩

/-- Rank-3 alignment criterion on `blownUpLocus`. -/
theorem rankThree_aligned_iff {G : Finset (Submodule ℂ (Fin 3 → ℂ))} (hG : ∀ X ∈ G, X ≠ ⊤) :
    IsCoordinateAligned G ↔ (blownUpLocus G).card ≤ 2 ∨
      ((blownUpLocus G).card = 3 ∧ ⨆ X ∈ blownUpLocus G, X = ⊤) := by
 let B := blownUpLocus G
 have o {X} (h : X ∈ B) : Module.finrank ℂ ↥X = 1 := by
  rcases wlat_m.mp h with ⟨xG, _, ne⟩
  have : Module.finrank ℂ ↥X < 3 := by
   simpa [wlat_r] using Submodule.finrank_lt_finrank_of_lt (hG X xG).lt_top
  have := Nat.pos_of_ne_zero fun z => ne (Submodule.finrank_eq_zero.mp z); omega
 change IsCoordinateAligned G ↔ B.card ≤ 2 ∨ B.card = 3 ∧ ⨆ X ∈ B, X = ⊤
 refine ⟨fun ⟨b, hb⟩ => ?_, fun hc => ?_⟩
 · choose f h using fun X : B => show ∃ i, X.1 = Submodule.span ℂ {b i} from by
    obtain ⟨S, e⟩ := hb X.1 (wlat_m.mp X.2).1 (wlat_m.mp X.2).2.1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ((wlat_k (b := b) S).symm.trans (e ▸ o X.2))
    exact ⟨i, by simpa using e⟩
   have a : Function.Injective f := fun X Y e => Subtype.ext ((h X).trans (e ▸ (h Y).symm))
   have := Fintype.card_le_of_injective f a; simp at this
   refine (le_or_gt B.card 2).imp id fun _ => ⟨by omega, eq_top_iff.mpr ?_⟩
   rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
   obtain ⟨X, rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨a, by simp; omega⟩).2 i
   exact le_iSup₂ (f := fun Y _ => Y) X.1 X.2 ((h X).symm ▸ Submodule.subset_span rfl)
 · let _ := Classical.decEq (Submodule ℂ (Fin 3 → ℂ))
   choose v u using fun X : B => show ∃ v, v ≠ 0 ∧ X.1 = Submodule.span ℂ {v} from by
    obtain ⟨v, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (wlat_m.mp X.2).2.2
    exact ⟨v, z, (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
     (by simp [finrank_span_singleton z, o X.2])).symm⟩
   have i : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c z X =>
    of_not_not fun k => by
     let E := B.erase X.1; have q : E.card = B.card - 1 := Finset.card_erase_of_mem X.2
     have w : v X ∈ E.sup id := by
      rw [← inv_smul_smul₀ k (v X), eq_neg_of_add_eq_zero_left
       ((Finset.add_sum_erase _ (fun Y => c Y • v Y) (by simp)).trans z), smul_neg]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Y m =>
       Finset.le_sup (f := id) (Finset.mem_erase.mpr
        ⟨Subtype.val_injective.ne (Finset.mem_erase.mp m).1, Y.2⟩)
        (Submodule.smul_mem _ _ ((u Y).2.symm ▸ Submodule.subset_span rfl))))
     have p : X.1 ≤ E.sup id := (u X).2.symm ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr w
     rcases hc with _ | ⟨_, r⟩
     · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : E.card ≤ 1) with r | r
       · rw [Finset.card_eq_zero.mp r, Finset.sup_empty] at w
         exact (u X).1 ((Submodule.mem_bot ℂ).mp w)
       · obtain ⟨Y, t⟩ := Finset.card_eq_one.mp r; have y : Y ∈ E := t ▸ by simp
         exact (Finset.mem_erase.mp y).1 (Submodule.eq_of_le_of_finrank_eq (by simpa [t] using p)
          (by rw [o X.2, o (Finset.mem_of_mem_erase y)])).symm
     · obtain ⟨Y, Z, _, d⟩ := Finset.card_eq_two.mp (by omega : E.card = 2)
       have := Submodule.finrank_sup_add_finrank_inf_eq Y Z
       rw [show Y ⊔ Z = ⊤ from eq_top_iff.mpr (r.symm.trans_le (iSup₂_le fun W m =>
        (eq_or_ne W X.1).elim (fun e => by simpa [e, d] using p) fun n => by
         simpa [d] using Finset.le_sup (s := E) (f := id) (Finset.mem_erase.mpr ⟨n, m⟩))),
        wlat_t, o (Finset.mem_of_mem_erase (by simp [d] : Y ∈ E)),
        o (Finset.mem_of_mem_erase (by simp [d] : Z ∈ E))] at this; omega
   have s := (linearIndepOn_id_range_iff i.injective).mpr i; let b := Module.Basis.extend s
   let _ := FiniteDimensional.fintypeBasisIndex b
   let e := Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b, wlat_r])
   exact ⟨b.reindex e, fun X g c => if z : X = ⊥ then ⟨∅, by simp [z]⟩ else
    let x : B := ⟨X, wlat_m.mpr ⟨g, c, z⟩⟩
    ⟨{e ⟨v x, s.subset_extend (by simp) ⟨x, rfl⟩⟩}, by simpa [b] using (u x).2⟩⟩

/-- Rank-`3` toric criterion: for every essential arrangement `A` in `C^3` and building set `G`,
`Y_{A, G}` is a projective toric variety if and only if `|G_{bl}| <= 2`, or `|G_{bl}| = 3` and
the three blown-up lines are non-coplanar (span `C^3`). -/
theorem rankThree_isToric_iff {A G : Finset (Submodule ℂ (Fin 3 → ℂ))}
    (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G) :
    IsProjectiveToricVariety (wonderfulCompactification A G) ↔
      (blownUpLocus G).card ≤ 2 ∨
        ((blownUpLocus G).card = 3 ∧ ⨆ X ∈ blownUpLocus G, X = ⊤) :=
  (wonderfulCompactification_isToric_iff 3 (Nat.succ_le_succ (Nat.zero_le 2)) A G hA hG).trans
    (rankThree_aligned_iff fun X hX => (hG.1 X hX).2)

private noncomputable def wcmb_ag :ℕ→ℕ
 | 0=>2
 | k+1=>(Nat.exists_infinite_primes (wcmb_ag k+1)).choose
private lemma wcmb_6 :(∀k,Nat.Prime (wcmb_ag k))∧Function.Injective wcmb_ag:=⟨fun k=>by
 cases k;exacts[Nat.prime_two,(Nat.exists_infinite_primes _).choose_spec.2],
 (strictMono_nat_of_lt_succ fun _=>(Nat.exists_infinite_primes _).choose_spec.1).injective⟩
private noncomputable def wcmb_r {n} (I : Finset (Fin n)) :Submodule ℂ (Fin n→ℂ):=⨅i∈I,wcmb_x i
private lemma wcmb_w {n} {I : Finset (Fin n)} {z} :z∈wcmb_r I↔∀i∈I,z i=0:=by
 simp[wcmb_r,wcmb_x,Submodule.mem_iInf]
private lemma wcmb_aL {n} (I : Finset (Fin n)) :wcmb_r I=Submodule.span ℂ (Pi.basisFun ℂ (Fin n) ''
 ↑(Iᶜ:Finset _)):=le_antisymm (fun z hz=>(show z=∑i∈Iᶜ,z i•Pi.basisFun ℂ (Fin n) i from funext fun j
 =>by
 simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.basisFun_apply,Pi.single_apply,mul_ite,
  mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_compl]
 exact if m:j∈I then by simp[m,wcmb_w.mp hz j m] else by simp[m])▸
 Submodule.sum_mem _ fun i h=>Submodule.smul_mem _ _ (wcmb_k ⟨i,h,rfl⟩))
 (wcmb_p fun _ ⟨i,h,e⟩=>e▸wcmb_w.mpr fun j m=>by
  simp[Pi.basisFun_apply,show j≠i from fun q=>Finset.mem_compl.mp h (q▸m)])
private lemma wcmb_S {n} (I : Finset (Fin n)) :Module.finrank ℂ (wcmb_r I)=n-I.card:=by
 rw[wcmb_aL,wcmb_W,Finset.card_compl,Fintype.card_fin]
private lemma wcmb_at {n} {H} :H∈booleanArrangement (Pi.basisFun ℂ (Fin n))↔∃i,wcmb_x i=H:=by
 change H∈wcmb_X _ _↔_;simp[wcmb_L,show∀i:Fin n,coordHyperplane (Pi.basisFun ℂ (Fin n)) i=wcmb_x i
  from fun _=>by
  ext;simp[wcmb_x,coordHyperplane,Pi.basisFun_repr]]
private noncomputable def wcmb_o {n m} (q : Fin n × Fin n × Fin m) :=wcmb_ag (Fintype.equivFin _ q
 ).1
private lemma wcmb_ah {n m} (q : Fin n × Fin n × Fin m) :(wcmb_o q:ℂ)≠0:=Nat.cast_ne_zero.mpr (
 wcmb_6.1 _).ne_zero
private lemma wcmb_aM {n m} :Function.Injective (@wcmb_o n m):=fun _ _ h=>(Fintype.equivFin _
 ).injective (Fin.ext (wcmb_6.2 h))
private noncomputable def wcmb_l {n m} (q : Fin n × Fin n × Fin m) :Submodule ℂ (Fin n→ℂ):=
 LinearMap.ker (LinearMap.proj q.1+(wcmb_o q:ℂ)•LinearMap.proj q.2.1)
private lemma wcmb_7 {n m} {i j : Fin n} {a b : Fin m} {z} :a≠b→ z∈wcmb_l (i,j,a)→ z∈wcmb_l (i,j,b)→
 z i=0∧z j=0:=fun ne h1 h2=>by
 change z i+wcmb_o _*z j=0 at h1 h2
 have zj:=(mul_eq_zero.mp (show((wcmb_o (i,j,a):ℂ)-wcmb_o (i,j,b))*z j=0 by
  linear_combination h1-h2)).resolve_left (sub_ne_zero.mpr fun e=>
   ne (congr_arg (·.2.2) (wcmb_aM (Nat.cast_injective e))))
 exact⟨by simpa[zj] using h1,zj⟩
/-- For every `n >= 3` and `M`, there exists an essential non-supersolvable arrangement of size at
least `M` disjoint from the standard Boolean frame whose minimal building set is coordinate-aligned
and has the exact permutohedral blown-up locus of cardinality `2^n - n - 2`. -/
theorem exists_large_frameDisjoint_permutohedral_minimal {n : ℕ} (hn : 3 ≤ n) (M : ℕ) :
    ∃ A : Finset (Submodule ℂ (Fin n → ℂ)),
      IsEssentialArrangement A ∧ M ≤ A.card ∧
        Disjoint A (booleanArrangement (Pi.basisFun ℂ (Fin n))) ∧
        ¬ IsSupersolvableArrangement A ∧
        blownUpLocus (minimalBuildingSet A) =
          blownUpLocus (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n)))) ∧
        (blownUpLocus (minimalBuildingSet A)).card = 2 ^ n - n - 2 ∧
        IsCoordinateAligned (minimalBuildingSet A) := by
 let _:=wcmb_E n;let m:=max 3 M
 let tf (k:Fin 3):Fin m:=⟨k.1,k.2.trans_le (le_max_left 3 M)⟩
 let pI:Finset (Fin n×Fin n×Fin m):=Finset.univ.filter fun q=>q.1< q.2.1
 set A:=wcmb_X wcmb_l pI;have pm:∀{i j:Fin n},i< j→∀t,wcmb_l (i,j,t)∈A:=fun h t=>
  wcmb_L.mpr ⟨_,by simp[pI,h],rfl⟩
 have A1:∀H∈A,Module.finrank ℂ H+1=n:=fun _ h=>let⟨q,hq,e⟩:=wcmb_L.mp h;e▸wcmb_Z fun z=>by
  simpa[(Finset.mem_filter.mp hq).2.ne'] using LinearMap.congr_fun z (Pi.single q.1 1)
 have ti:Function.Injective tf:=fun _ _ e=>Fin.ext (Fin.mk.inj e);have pz:∀{i j:Fin n} {z},z∈wcmb_l
  (i,j,tf 0)→ z∈wcmb_l (i,j,tf 1)→ z i=0∧z j=0:=wcmb_7 (ti.ne (by omega))
 let sv (q:Fin n×Fin n×Fin m):Fin n→ℂ:=Pi.single q.1 (-(wcmb_o q:ℂ))+Pi.single q.2.1 1
 have sm:∀{q:Fin n×Fin n×Fin m},q.1< q.2.1→ sv q∈wcmb_l q∧sv q q.2.1=1:=fun h=>⟨by
  change sv _ _+_*sv _ _=0;simp[sv,h.ne,h.ne'],by simp[sv,h.ne']⟩
 have Ae:IsEssentialArrangement A:=⟨A1,eq_bot_iff.mpr fun z hz=>funext fun k=>by
  have g:∀{i j},i< j→∀t,z∈wcmb_l (i,j,t):=fun h t=>
   (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz _) (pm h t)
  exact if hk:k.1=0 then(pz (g (show k<⟨1,by omega⟩ from Fin.lt_def.mpr (by simp[hk])) _) (g (
   Fin.lt_def.mpr (by simp[hk])) _)).1
  else(pz (g (show⟨0,by omega⟩< k from Fin.lt_def.mpr (by simp;omega)) _) (g (Fin.lt_def.mpr (by
   simp;omega)) _)).2⟩
 have o1:(⟨0,by omega⟩:Fin n)<⟨1,by omega⟩:=Fin.lt_def.mpr (by simp)
 have cd:M≤A.card:=(le_max_right 3 M).trans<|by
  have c:=Finset.card_le_card (s:=Finset.univ.image fun t:Fin m=>wcmb_l (_,_,t)) fun _ h=>
   let⟨t,_,e⟩:=Finset.mem_image.mp h;e▸pm o1 t
  rwa[wcmb_V _ fun a b (e:wcmb_l _=_)=>by_contra fun ne=>
   one_ne_zero ((sm (q:=(_,_,a)) o1).2▸(wcmb_7 ne (sm o1).1 (e▸(sm o1).1)).2),
   Finset.card_fin] at c
 have dj:Disjoint A (booleanArrangement (Pi.basisFun ℂ (Fin n))):=Finset.disjoint_left.mpr fun _ h1
  h2=>by
  obtain⟨q,hq,rfl⟩:=wcmb_L.mp h1;have lt:=(Finset.mem_filter.mp hq).2;obtain⟨k,hk⟩:=wcmb_at.mp h2
  by_cases e:k=q.2.1
  · have g:sv q∈wcmb_x k:=hk.symm▸(sm lt).1
    exact one_ne_zero ((sm lt).2.symm.trans (e▸g))
  · have g:(Pi.single q.2.1 1:Fin n→ℂ)∈wcmb_l q:=hk▸show _∈wcmb_x k from Pi.single_eq_of_ne e 1
    change(Pi.single q.2.1 1:Fin n→ℂ) q.1+_*(Pi.single q.2.1 1:Fin n→ℂ) q.2.1=0 at g;simp[lt.ne,
     wcmb_ah q] at g
 have cl:∀I:Finset (Fin n),2≤I.card→ wcmb_r I∈intersectionLattice A:=fun I h2=>
  ⟨(pI.filter fun q=>q.1∈I∧q.2.1∈I).image wcmb_l,fun _ h=>
   let⟨q,hq,e⟩:=Finset.mem_image.mp h;e▸wcmb_L.mpr ⟨q,(Finset.mem_filter.mp hq).1,rfl⟩,
   le_antisymm (le_iInf₂ fun _ h=>let⟨q,hq,e⟩:=Finset.mem_image.mp h;e▸fun z hz=>
    show z q.1+_*z q.2.1=0 by
     simp[wcmb_w.mp hz _ (Finset.mem_filter.mp hq).2.1,wcmb_w.mp hz _ (Finset.mem_filter.mp hq).2.2]
      )
   fun z hz=>wcmb_w.mpr fun i hi=>by
    obtain⟨j,hj,ne⟩:=Finset.exists_mem_ne h2 i;have g:∀{a b},a< b→ a∈I→ b∈I→∀t,z∈wcmb_l (a,b,t):=fun
     h a b t=>
     (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz _) (Finset.mem_image.mpr ⟨_,by
      simp[pI,h,a,b],rfl⟩)
    exact(lt_or_gt_of_ne ne.symm).elim (fun h=>(pz (g h hi hj _) (g h hi hj _)).1) fun h=>(pz (g h
     hj hi _) (g h hj hi _)).2⟩
 have ci:∀I:Finset (Fin n),2≤I.card→¬IsReducibleFlat A (wcmb_r I):=fun I h2 ⟨U,_,V,_,Ut,Vt,UV,co,pt⟩
  =>by
  let kp (W:Submodule ℂ (Fin n→ℂ)) k:=∀z∈W,z k=0
  have nb:∀k,¬(kp U k∧kp V k):=fun k ⟨a,b⟩=>by
   have sp:U⊔V=⊤:=wcmb_m.mp (by
    have:=UV▸wcmb_C U V;change wcmb_b _=wcmb_b U+wcmb_b V at co;omega)
   have m:(Pi.single k 1:Fin n→ℂ)∈wcmb_x k:=(sup_le (show U≤wcmb_x k from a) b) (sp.symm▸
    Submodule.mem_top);simp[wcmb_x] at m
  have pg:∀{i j},i< j→ i∈I→ j∈I→(kp U i∧kp U j)∨(kp V i∧kp V j):=fun{i j} h hi hj=>by
   have g:∀k:Fin 3,U≤wcmb_l (i,j,tf k)∨V≤wcmb_l (i,j,tf k):=fun k=>
    pt _ (pm h _) fun z hz=>show z i+_*z j=0 by simp[wcmb_w.mp hz _ hi,wcmb_w.mp hz
     _ hj]
   have tw:∀{W} {a b:Fin 3},a≠b→W≤wcmb_l (i,j,tf a)→W≤wcmb_l (i,j,tf b)→ kp W i∧kp W j:=fun ne x y=>
    ⟨fun _ z=>(wcmb_7 (ti.ne ne) (x z) (y z)).1,fun _ z=>(wcmb_7 (ti.ne ne) (x z) (y z)).2⟩
   rcases g 0 with x | x<;>rcases g 1 with y | y;exacts[.inl (tw (by omega) x y),(g 2).elim (.inl<|
    tw (by omega) x ·) (.inr<|tw (by omega) y ·),(g 2).elim (.inl<|tw (by omega) y ·) (.inr<|tw (by
    omega) x ·),.inr (tw (by omega) x y)]
  have ps:∀{i j},i≠j→ i∈I→ j∈I→(kp U i∧kp U j)∨(kp V i∧kp V j):=fun ne a b=>(lt_or_gt_of_ne ne).elim
   (pg · a b) fun h=>(pg h b a).imp And.symm And.symm;obtain⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp h2
  have sd:∀{W W'},W'≠⊤→ wcmb_r I≤W→ wcmb_b (wcmb_r I)=wcmb_b W+wcmb_b W'→(∀i∈I,i≠a→ kp W i∨kp W' a)→
   ¬(kp W a∧kp W' a)→ kp W a→False:=fun{W _} nt le c p na ka=>nt<|wcmb_m.mp<|by
   rw[le_antisymm (fun _ z=>wcmb_w.mpr fun i hi=>if e:i=a then e▸ka _ z else((p i hi e
    ).resolve_right fun x=>na ⟨ka,x⟩) _ z) le] at c;omega
  exact(ps ab ha hb).elim (sd Vt (UV▸inf_le_left) co (fun _ hi e=>(ps e hi ha).imp And.left
   And.right) (nb a) ·.1) (sd Ut (UV▸inf_le_right) (add_comm (wcmb_b U) _▸co) (fun _ hi e=>(ps e hi
   ha).symm.imp And.left And.right) (and_comm.not.mpr (nb a)) ·.1)
 set B0:=blownUpLocus (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n))));have cbt:∀{I
  :Finset (Fin n)},2≤I.card→I.card< n→ wcmb_r I≠⊤∧2≤n-Module.finrank ℂ (wcmb_r I)∧wcmb_r I≠⊥:=fun{I}
  a b=>
  ⟨fun h=>by have:=wcmb_S I;rw[h] at this;simp at this;omega,by rw[wcmb_S];omega,
   fun h=>by have:=wcmb_S I;rw[h] at this;simp at this;omega⟩
 have Bm:∀X,X∈B0↔∃I:Finset (Fin n),2≤I.card∧I.card< n∧X=wcmb_r I:=fun X=>
  by
   rw[wcmb_B,wcmb_aw];refine⟨?_,?_⟩
   · rintro⟨⟨⟨S,hS,rfl⟩,_⟩,c,b⟩
     let I:=Finset.univ.filter fun i=>wcmb_x i∈S
     have e:(⨅H∈S,H)=wcmb_r I:=le_antisymm (le_iInf₂ fun _ h=>biInf_le _ (Finset.mem_filter.mp h).2)
      (le_iInf₂ fun _ m=>let⟨i,q⟩:=wcmb_at.mp (hS m);q▸biInf_le _ (by simp[I,q,m]))
     have:I.card≤n:=by simpa using I.card_le_univ
     have:I.card≠n:=fun q=>b (wcmb_O (by rw[e,wcmb_S,q];simp))
     rw[e,wcmb_S] at c;exact⟨I,by omega,by omega,e⟩
   · rintro⟨I,a,b,rfl⟩;obtain⟨t,c,d⟩:=cbt a b;exact⟨⟨⟨I.image fun i=>
      wcmb_x i,fun _ h=>let⟨i,_,q⟩:=Finset.mem_image.mp h
      wcmb_at.mpr ⟨i,q⟩,by ext;simp[wcmb_r,wcmb_x,Submodule.mem_iInf]⟩,t⟩,c,d⟩
 have Bc:B0.card=2^n-n-2:=by
  let G:Finset (Finset (Fin n)):=insert ∅ (insert Finset.univ (Finset.univ.image singleton))
  have:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  rw[show B0=Gᶜ.image wcmb_r from Finset.ext fun X=>by
   simp only[Bm,Finset.mem_image,Finset.mem_compl,G,Finset.mem_insert,Finset.mem_univ,true_and,
    not_or,not_exists,←Finset.card_eq_zero,←Finset.card_eq_iff_eq_univ,Fintype.card_fin,eq_comm (a:=
    X),←and_assoc];refine exists_congr fun I=>and_congr_left fun _=> ?_
   have:I.card≤n:=by simpa using I.card_le_univ
   rw[show(∀x,¬{x}=I)↔I.card≠1 by simp[Finset.card_eq_one,eq_comm]];omega,
   wcmb_V _ fun I J e=>by
    have s:∀{U V:Finset (Fin n)},wcmb_r U≤wcmb_r V→V⊆U:=fun h i m=>by_contra fun k=>by
     have g:=wcmb_w.mp (h (wcmb_w.mpr fun j hj=>Pi.single_eq_of_ne
     (M:=fun _=>ℂ) (fun q:j=i=>k (q▸hj)) 1)) i m;simp at g
    exact le_antisymm (s e.ge) (s e.le),Finset.card_compl,Fintype.card_finset,Fintype.card_fin,
   Finset.card_insert_of_notMem (by simp[Finset.univ_nonempty.ne_empty.symm]),
   Finset.card_insert_of_notMem fun h=>by
    obtain⟨_,_,e⟩:=Finset.mem_image.mp h;have:=congr_arg Finset.card e;simp at this;omega,
   wcmb_V _ Finset.singleton_injective];simp;omega
 have bl:blownUpLocus (minimalBuildingSet A)=B0:=Finset.ext fun X=>by
  rw[Bm];refine⟨fun hX=> ?_,fun⟨I,a,b,e⟩=>e▸wcmb_B.mpr ⟨wcmb_t.mpr ⟨cl I a,(cbt a b).1,ci I a⟩,(cbt
   a b).2⟩⟩
  obtain⟨Xm,c2,Xb⟩:=wcmb_B.mp hX;obtain⟨Xl,_,Xr⟩:=wcmb_t.mp Xm
  set Z:=wcmb_A (fun i=>∀z∈X,z i=0) Finset.univ
  set Q:=wcmb_A (fun q=>X≤wcmb_l q∧q.1∉Z∧q.2.1∉Z) pI;have ql:∀{q},q∈Q→ q.1< q.2.1:=fun h=>(
   Finset.mem_filter.mp (wcmb_a.mp h).1).2;have zi:∀{q:Fin n×Fin n×Fin m},X≤wcmb_l q→(q.1∈Z↔q.2.1∈Z)
   :=fun{q} h=>
   ⟨fun a=>wcmb_a.mpr ⟨Finset.mem_univ _,fun z hz=>(mul_eq_zero.mp (by
    have g:z q.1+wcmb_o q*z q.2.1=0:=h hz
    simpa[(wcmb_a.mp a).2 z hz] using g)).resolve_left (wcmb_ah q)⟩,
    fun b=>wcmb_a.mpr ⟨Finset.mem_univ _,fun z hz=>by
     have g:z q.1+wcmb_o q*z q.2.1=0:=h hz;simpa[(wcmb_a.mp b).2 z hz] using g⟩⟩
  have qu:∀{a b},a∈Q→ b∈Q→ s(a.1,a.2.1)=s(b.1,b.2.1)→ a=b:=fun ha hb e=>
   (Sym2.eq_iff.mp e).elim (fun⟨i,j⟩=>Prod.ext i<|Prod.ext j<|by_contra fun ne=>
    (wcmb_a.mp ha).2.2.1<|wcmb_a.mpr ⟨by simp,fun _ z=>
     (wcmb_7 ne ((wcmb_a.mp ha).2.1 z) (i▸j▸(wcmb_a.mp hb).2.1 z)).1⟩)
    fun⟨i,j⟩=>absurd (i▸j▸ql hb) (ql ha).not_gt
  have Qe:Q=∅:=by_contra fun ne=>by
   obtain⟨q0,hq0⟩:=wcmb_Q ne
   let H:SimpleGraph (Fin n):=
    {Adj:=fun a b=>∃q∈Q,s(q.1,q.2.1)=s(a,b)
     symm:=⟨fun _ _ ⟨q,h,e⟩=>⟨q,h,e.trans Sym2.eq_swap⟩⟩
     loopless:=⟨fun _ ⟨_,h,e⟩=>(ql h).ne (by
      rcases Sym2.eq_iff.mp e with⟨x,y⟩ | ⟨x,y⟩<;>exact x.trans y.symm)⟩}
   let qe {a b} (h:H.Adj a b):=Classical.choose h
   have oq:∀{a b} (h:H.Adj a b),qe h∈Q∧s((qe h).1,(qe h).2.1)=s(a,b):=fun h=>Classical.choose_spec h
   let pf (f:Bool) (d:H.Dart):ℕ:=if(if f then d.fst< d.snd else d.snd< d.fst) then wcmb_o (qe d.adj)
    else 1
   let pn f {a b} (w:H.Walk a b):ℕ:=(w.darts.map (pf f)).prod
   have pc:∀f {a b c} (h:H.Adj a b) (w:H.Walk b c),pn f (.cons h w)=pf f ⟨(a,b),h⟩*pn f w:=fun _ _ _
    =>by simp[pn]
   have rl:∀{z},z∈X→∀{a b} (w:H.Walk a b),(pn false w:ℂ)*z a=(-1)^w.length*(pn true w:ℂ)*z b:=by
    intro z hz a b w;induction w with
    | nil=>simp[pn]
    | @cons a b _ h w ih=>
     have zq:z (qe h).1+wcmb_o (qe h)*z (qe h).2.1=0:=(wcmb_a.mp (oq h).1).2.1 hz;have lq:=ql (oq h
      ).1
     rcases Sym2.eq_iff.mp (oq h).2 with⟨r1,r2⟩ | ⟨r1,r2⟩<;>rw[r1,r2] at zq lq<;>simp only[pc,pf,
      Bool.false_eq_true,lq,lq.not_gt,ite_true,ite_false,one_mul,Nat.cast_mul,
      SimpleGraph.Walk.length_cons,pow_succ]
     · linear_combination(pn false w:ℂ)*zq-wcmb_o (qe h)*ih
     · linear_combination(pn false w:ℂ)*zq-ih
   have nd:∀{q},q∈Q→∀f {a b} (w:H.Walk a b),s(q.1,q.2.1)∉w.edges→¬wcmb_o q∣pn f w:=by
    intro q hq f a b w;have hp:=wcmb_6.1 (Fintype.equivFin _ q).1
    induction w with
    | nil=>exact fun _=>hp.not_dvd_one
    | @cons a b _ h w ih=>
     intro nm;rw[SimpleGraph.Walk.edges_cons,List.mem_cons,not_or] at nm;have n1:¬wcmb_o q∣wcmb_o (
      qe h):=fun d=>nm.1 ((oq h).2▸congr_arg (fun r=>s(r.1,r.2.1)) (wcmb_aM ((
      Nat.prime_dvd_prime_iff_eq hp (wcmb_6.1 _)).mp d)))
     cases f<;>simp only[pc,pf]<;>split_ifs<;>exact hp.not_dvd_mul (by
      first | exact n1 | exact hp.not_dvd_one) (ih nm.2)
   have ac:H.IsAcyclic:=by
    intro a p hp;cases p with
    | nil=>exact hp.not_nil .nil
    | @cons a b _ h t=>
     have hq:=(oq h).1
     have nZ:a∉Z:=by
      rcases Sym2.eq_iff.mp (oq h).2 with⟨r1,_⟩ | ⟨_,r2⟩;exacts[r1▸(wcmb_a.mp hq).2.2.1,r2▸(
       wcmb_a.mp hq).2.2.2]
     obtain⟨z,hz,za⟩:∃z∈X,z a≠0:=by
      by_contra g;exact nZ (wcmb_a.mpr ⟨Finset.mem_univ _,fun z m=>not_not.mp fun k=>g ⟨z,m,k⟩⟩)
     have sq:=congr_arg (· ^2) (mul_right_cancel₀ za (rl hz (.cons h t)));rw[mul_pow,←pow_mul,
      mul_comm _ 2,pow_mul,neg_one_sq,one_pow,one_mul] at sq
     have pe:=Nat.mul_self_inj.mp (by
      simpa only[pow_two] using(Nat.cast_injective (R:=ℂ) (by push_cast;exact sq):pn false (.cons h
       t)^2=pn true (.cons h t)^2))
     have nt:s((qe h).1,(qe h).2.1)∉t.edges:=(oq h).2.symm▸(List.nodup_cons.mp hp.edges_nodup).1
     rcases lt_or_gt_of_ne h.ne with lt | lt<;>simp only[pc,pf,Bool.false_eq_true,lt,lt.not_gt,
      ite_true,ite_false,one_mul] at pe;exacts[nd hq false t nt (pe▸dvd_mul_right _ _),nd hq true t
      nt (pe.symm▸dvd_mul_right _ _)]
   have h0:H.Adj q0.1 q0.2.1:=⟨q0,hq0,rfl⟩
   let K:=H.deleteEdges {s(q0.1,q0.2.1)}
   have Kc:K.IsAcyclic:=ac.anti (SimpleGraph.deleteEdges_le _)
   let rt {a b} (h:K.Adj a b):ℂ:=if a< b then -(wcmb_o (qe h.1):ℂ)⁻¹ else -(wcmb_o (qe h.1):ℂ)
   let wt {a b} (w:K.Walk a b):ℂ:=(w.darts.map fun d=>rt d.adj).prod
   have wc:∀{a b c} (p:K.Walk a b) (h:K.Adj b c),wt (p.concat h)=wt p*rt h:=fun _ _=>by simp[wt]
   let _:=fun x=>Classical.propDecidable (K.Reachable q0.1 x)
   let z (x:Fin n):ℂ:=if r:K.Reachable q0.1 x then wt (Classical.choice r).toPath.1 else 0
   have zp:∀{x} (p:K.Path q0.1 x),z x=wt p.1:=fun p=>by
    dsimp only[z];rw[dif_pos ⟨p.1⟩,congr_arg Subtype.val ((Kc.subsingleton_path _ _).elim _ p)]
   have zZ:∀i∈Z,z i=0:=fun i hi=>dif_neg fun⟨p⟩=>by
    cases p.reverse with
    | nil=>exact(wcmb_a.mp hq0).2.2.1 hi
    | cons h _=>
     obtain⟨_,m,e⟩:=h.1;rcases Sym2.eq_iff.mp e with⟨r1,_⟩ | ⟨_,r2⟩;exacts[(wcmb_a.mp m).2.2.1 (r1▸
      hi),(wcmb_a.mp m).2.2.2 (r2▸hi)]
   have zq:∀q∈Q,q≠q0→ z q.1+wcmb_o q*z q.2.1=0:=fun q hq nq=>by
    have hk:K.Adj q.1 q.2.1:=SimpleGraph.deleteEdges_adj.mpr ⟨⟨q,hq,rfl⟩,fun e:s(q.1,q.2.1)=s(q0.1,
     q0.2.1)=>nq (qu hq hq0 e)⟩
    by_cases r:K.Reachable q0.1 q.1
    · set pa:=(Classical.choice r).toPath;set pb:=(Classical.choice (r.trans hk.reachable)).toPath
      by_cases ha:q.1∈pb.1.support
      · rw[zp pa,zp pb,Kc.path_concat pa.2 pb.2 hk ha,wc]
        simp only[rt,ql hq,ite_true,qu (oq hk.1).1 hq (oq hk.1).2,mul_neg];rw[←mul_assoc,mul_comm (
         wcmb_o q:ℂ),mul_assoc,mul_inv_cancel₀ (wcmb_ah q)];ring
      · rw[zp ⟨_,pb.2.concat ha hk.symm⟩,zp pb,wc]
        simp only[rt,(ql hq).not_gt,ite_false,qu (oq hk.symm.1).1 hq ((oq hk.symm.1).2.trans
         Sym2.eq_swap)];ring
    · simp[z,r,show¬K.Reachable q0.1 q.2.1 from fun r'=>r (r'.trans hk.symm.reachable)]
   set H0:=wcmb_l q0;set S2:=(wcmb_j A X).erase H0;have qA:H0∈A:=wcmb_L.mpr ⟨q0,(wcmb_a.mp hq0).1,
    rfl⟩
   have zn:z∉H0:=by
    change z q0.1+wcmb_o q0*z q0.2.1≠0;rw[zp ⟨.nil,.nil⟩,show z q0.2.1=0 from dif_neg (
     SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ac h0)];simp[wt]
   have z2:z∈wcmb_d S2:=by
    simp only[wcmb_d,Submodule.mem_iInf];intro _ h
    obtain⟨nq,hL⟩:=Finset.mem_erase.mp h;obtain⟨hA,le⟩:=wcmb_a.mp hL;obtain⟨q,hq,rfl⟩:=wcmb_L.mp hA
    exact if h1:q.1∈Z then show z q.1+_*z q.2.1=0 by simp[zZ _ h1,zZ _ ((zi le).mp h1)]
     else zq q (wcmb_a.mpr ⟨hq,le,h1,mt (zi le).mpr h1⟩) fun e=>nq (e▸rfl)
   have xe:X=H0⊓wcmb_d S2:=by
    rw[←wcmb_s Xl,←Finset.insert_erase (s:=wcmb_j A X) (wcmb_a.mpr ⟨qA,(wcmb_a.mp hq0).2.1⟩),wcmb_d,
     Finset.iInf_insert,←wcmb_d]
   have:wcmb_b H0=1:=by have:=A1 _ qA;dsimp only[wcmb_b];omega
   have:=xe▸wcmb_C H0 (wcmb_d S2)
   have:=wcmb_aj (lt_of_le_of_ne le_sup_left fun e:H0=H0⊔_=>
    zn (e▸Submodule.mem_sup_right z2))
   have cc:wcmb_b X=wcmb_b H0+wcmb_b (wcmb_d S2):=by dsimp only[wcmb_b] at *;omega
   exact Xr ⟨H0,⟨{H0},by simpa,by simp⟩,_,⟨S2,fun _ h=>
    (wcmb_a.mp (Finset.mem_of_mem_erase h)).1,rfl⟩,wcmb_R A1 qA,fun t:wcmb_d S2=⊤=>by
     rw[wcmb_m.mpr t] at cc;dsimp only[wcmb_b] at *;omega,xe,cc,fun H a l=>
     if e:H=H0 then .inl e.ge else .inr (biInf_le _ (Finset.mem_erase.mpr ⟨e,wcmb_a.mpr ⟨a,l⟩⟩))⟩
  have Xe:X=wcmb_r Z:=le_antisymm (fun z hz=>wcmb_w.mpr fun _ h=>((@wcmb_a _ (fun i=>∀z∈X,z i=0) _ _
   ).mp h).2 z hz) (wcmb_s Xl▸le_iInf₂ fun _ h=>by
   obtain⟨hA,le⟩:=wcmb_a.mp h;obtain⟨q,hq,rfl⟩:=wcmb_L.mp hA
   by_cases h1:q.1∈Z
   · exact fun z hz=>show z q.1+_*z q.2.1=0 by
      simp[wcmb_w.mp hz _ h1,wcmb_w.mp hz _ ((zi le).mp h1)]
   · exact(Finset.notMem_empty q (Qe▸wcmb_a.mpr ⟨hq,le,h1,mt (zi le).mpr h1⟩)).elim)
  have:Z.card≤n:=by simpa using Z.card_le_univ
  have:Z.card≠n:=fun e=>Xb (wcmb_O (by rw[Xe,wcmb_S,e];simp))
  rw[Xe,wcmb_S] at c2;exact⟨Z,by omega,by omega,Xe⟩
 refine⟨A,Ae,cd,dj,fun⟨Xf,hXf,_⟩=> ?_,bl,bl▸Bc,Pi.basisFun ℂ (Fin n),fun X Xm c=>
  if b:X=⊥ then⟨∅,by simp[b]⟩ else let⟨I,_,_,e⟩:=(Bm X).mp (bl▸wcmb_B.mpr ⟨Xm,c,b⟩);⟨Iᶜ,e▸wcmb_aL I⟩
   ⟩
 obtain⟨⟨_,Xm⟩,f1⟩:=hXf ⟨n-1,by omega⟩;set X1:=Xf ⟨n-1,by omega⟩
 have fx:Module.finrank ℂ X1=1:=by dsimp at f1;omega
 obtain⟨v,vX,v0⟩:∃v∈X1,v≠0:=by
  by_contra g
  rw[show X1=⊥ from eq_bot_iff.mpr fun x m=>not_not.mp fun k=>g ⟨x,m,k⟩,finrank_bot] at fx;omega
 have mh:∀{i j:Fin n},i< j→ v i≠0∨v j≠0→∃p:ℕ,0< p∧v i+p*v j=0:=fun{i j} lt hv=>by
  set Y:=wcmb_r {i,j}
  have fY:Module.finrank ℂ Y=n-2:=by simp[Y,wcmb_S,lt.ne]
  have:=wcmb_T X1 Y
  have:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left:X1⊓Y≤X1) fun e=>
   hv.elim (fun h=>h (wcmb_w.mp (e▸vX).2 i (by simp))) fun h=>h (wcmb_w.mp (e▸vX).2 j (by simp)))
  have:=wcmb_v (X1⊔Y);obtain⟨q,hq,eq⟩:=wcmb_L.mp (wcmb_an A1 (Xm Y (cl _ (by simp[lt.ne]))) (by
   dsimp only[wcmb_b];omega));have lq:=(Finset.mem_filter.mp hq).2
  have sb:∀x,x=q.1∨x=q.2.1→ x=i∨x=j:=fun x hx=>by_contra fun g=>by
   have m:(Pi.single x 1:Fin n→ℂ)∈wcmb_l q:=eq.symm▸Submodule.mem_sup_right (wcmb_w.mpr fun k hk=>
    Pi.single_eq_of_ne (M:=fun _=>ℂ) (by
    rintro rfl;simp only[Finset.mem_insert,Finset.mem_singleton] at hk;exact g hk) 1)
   change(Pi.single x 1:Fin n→ℂ) q.1+_*(Pi.single x 1:Fin n→ℂ) q.2.1=0 at m
   rcases hx with rfl | rfl<;>simp[lq.ne,lq.ne',wcmb_ah q] at m
  have ei:q.1=i∧q.2.1=j:=by
   rcases sb _ (.inl rfl) with r | r<;>rcases sb _ (.inr rfl) with s | s<;>rw[r,s] at lq;exacts[
    absurd lq (lt_irrefl _),⟨r,s⟩,absurd lq lt.not_gt,absurd lq (lt_irrefl _)]
  have vm:v q.1+_*v q.2.1=0:=(eq.symm▸Submodule.mem_sup_left vX:v∈wcmb_l q);exact⟨wcmb_o q,(wcmb_6.1
   _).pos,by rwa[ei.1,ei.2] at vm⟩
 obtain⟨a,va⟩:=Function.ne_iff.mp v0;have nz:∀k,v k≠0:=fun k=>if e:k=a then e▸va else(lt_or_gt_of_ne
  e).elim (fun h hk=>let⟨p,hp,g⟩:=mh h (.inr va);va (by simpa[hk,hp.ne'] using g)) fun h hk=>
  let⟨_,_,g⟩:=mh h (.inl va);va (by simpa[hk] using g)
 let i0:Fin n:=⟨0,by omega⟩;let i1:Fin n:=⟨1,by omega⟩;let i2:Fin n:=⟨2,by omega⟩
 obtain⟨p1,_,e1⟩:=mh (show i0< i1 from Nat.zero_lt_one) (.inl (nz _));obtain⟨p2,_,e2⟩:=mh (show i1<
  i2 from Nat.lt_succ_self 1) (.inl (nz _));obtain⟨p3,_,e3⟩:=mh (show i0< i2 from Nat.zero_lt_succ 1
  ) (.inl (nz _));have h0:((p1*p2+p3:ℕ):ℂ)=0:=mul_right_cancel₀ (nz i2) (by
  rw[zero_mul];push_cast;linear_combination e3-e1+p1*e2);exact absurd (Nat.cast_eq_zero.mp h0) (by
  omega)

/-- Arbitrarily large non-supersolvable frame-disjoint arrangements with permutohedral minimal
wonderful compactification: for every `n >= 3` and `M`, there is an essential non-supersolvable
arrangement `A` in `C^n` with `|A| >= M`, disjoint from the standard coordinate hyperplanes,
whose minimal model `Y_{A, G_{min}}` has `|G_{bl}| = 2^n - n - 2`, is toric, and is biregularly
isomorphic to the permutohedral variety `Y_{B_n, G_{max}}`. -/
theorem exists_large_frameDisjoint_permutohedral_toric {n : ℕ} (hn : 3 ≤ n) (M : ℕ) :
    ∃ A : Finset (Submodule ℂ (Fin n → ℂ)),
      IsEssentialArrangement A ∧ M ≤ A.card ∧
        Disjoint A (booleanArrangement (Pi.basisFun ℂ (Fin n))) ∧
        ¬ IsSupersolvableArrangement A ∧
        blownUpLocus (minimalBuildingSet A) =
          blownUpLocus (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n)))) ∧
        (blownUpLocus (minimalBuildingSet A)).card = 2 ^ n - n - 2 ∧
        IsProjectiveToricVariety (wonderfulCompactification A (minimalBuildingSet A)) ∧
        IsBiregularlyIsomorphic (wonderfulCompactification A (minimalBuildingSet A))
          (wonderfulCompactification (booleanArrangement (Pi.basisFun ℂ (Fin n)))
            (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n))))) :=
  let hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ 1)) hn
  let ⟨A, hA, hM, hdisj, hnss, hbl, hcard, hal⟩ :=
    exists_large_frameDisjoint_permutohedral_minimal hn M
  let hm := (minimalBuildingSet_isBuildingSet hn1 hA).1
  let hB := wlat_bA hn1 (Pi.basisFun ℂ (Fin n))
  let hBm := (maximalBuildingSet_aligned_dichotomy hn1 hB).1
  ⟨A, hA, hM, hdisj, hnss, hbl, hcard,
    (wonderfulCompactification_isToric_iff n hn1 A _ hA hm).mpr hal,
    biregularIso_of_eq_blownUpLocus hn1 hA hm hB hBm hbl⟩

private lemma wcmb_8 :∀{U V:Submodule ℂ (Fin 3→ℂ)},U≠V→(Module.finrank ℂ U=2→Module.finrank ℂ V=2→
 Module.finrank ℂ ↥(U⊓V)=1)∧(Module.finrank ℂ U=1→Module.finrank ℂ V=1→Module.finrank ℂ ↥(U⊔V)=2):=
 fun{U V} ne=>by
 have lt:Module.finrank ℂ U=Module.finrank ℂ V→Module.finrank ℂ U<Module.finrank ℂ ↥(U⊔V):=fun e=>
  Submodule.finrank_lt_finrank_of_lt<|lt_of_le_of_ne le_sup_left fun h=>
  ne (wcmb_D (h▸le_sup_right) e.symm).symm
 have:=wcmb_T U V;have:=wcmb_v (U⊔V);refine⟨fun a b=>by
  have:=lt (a.trans b.symm);omega,fun a b=> ?_⟩;have:=lt (a.trans b.symm);have:=
  Submodule.finrank_mono (inf_le_left:U⊓V≤U)
 by_cases h:Module.finrank ℂ ↥(U⊓V)=0
 · omega
 · exact absurd ((wcmb_D inf_le_left (by omega)).symm.trans (wcmb_D inf_le_right (by omega))) ne
private lemma wcmb_N {A X} :IsEssentialArrangement (n:=3) A→(X∈blownUpLocus (minimalBuildingSet A)↔X
 ∈intersectionLattice A∧Module.finrank ℂ X=1∧3≤(wcmb_j A X).card):=fun hA=>by
 let _:=wcmb_E 3;rw[wcmb_B,wcmb_t]
 have r1:∀{H},H∈A→ wcmb_e {H}=1:=fun{H} h=>by
  have:=hA.1 _ h;dsimp only[wcmb_e,wcmb_b];rw[show wcmb_d {H}=H by simp[wcmb_d]];omega
 refine⟨fun⟨⟨hl,_,nr⟩,c2,hb⟩=> ?_,fun⟨hl,hf,c3⟩=>
  ⟨⟨hl,fun h=>by rw[h] at hf;simp at hf,fun hr=> ?_⟩,by omega,fun h=>by
   rw[h] at hf;simp at hf⟩⟩
 · have:=mt wcmb_O hb;have hf:Module.finrank ℂ X=1:=by omega
   refine⟨hl,hf,by_contra fun lt=> ?_⟩
   have rk:wcmb_e (wcmb_j A X)=2:=by dsimp only[wcmb_e,wcmb_b];rw[wcmb_s hl,hf]
   have rle:=wcmb_al (wcmb_j A X) id;change wcmb_e _≤_ at rle
   rw[rk,Finset.sum_congr rfl fun H (h:H∈wcmb_j A X)=>
    show wcmb_b (id H)=1 by have:=hA.1 H (wcmb_a.mp h).1;dsimp[wcmb_b];omega] at rle
   simp at rle;obtain⟨H1,H2,ne,e⟩:=Finset.card_eq_two.mp (by omega:(wcmb_j A X).card=2)
   exact nr ((wcmb_aa hA.1 hl).mpr ⟨{H1},{H2},by simp,by simp,by simpa,e.symm,by
    rw[rk,r1 (wcmb_a.mp (e▸Finset.mem_insert_self _ _)).1,r1 (wcmb_a.mp (e▸Finset.mem_insert_of_mem
     (Finset.mem_singleton_self _))).1]⟩)
 · obtain⟨S1,S2,n1,n2,hd,hu,rk⟩:=(wcmb_aa hA.1 hl).mp hr
   have g:∀{T},T⊆wcmb_j A X→T.Nonempty→1≤wcmb_e T∧(1<T.card→2≤wcmb_e T):=fun s ne=>
    let sA:_⊆A:=fun _ m=>(wcmb_a.mp (s m)).1;⟨Nat.pos_of_ne_zero (mt wcmb_m.mp (wcmb_9 hA.1 sA ne)),
     fun c=>by
    obtain⟨U,u,V,v,d⟩:=Finset.one_lt_card.mp c;have:=(wcmb_8 d).1 (by have:=hA.1 _ (sA u);omega) (by
     have:=hA.1 _ (sA v);omega);have:=wcmb_Y (le_inf (biInf_le _ u) (biInf_le _ v):wcmb_d _≤U⊓V)
    dsimp only[wcmb_e,wcmb_b] at *;omega⟩
   have:=g (hu▸Finset.subset_union_left) n1;have:=g (hu▸Finset.subset_union_right) n2;have:=hu▸
    Finset.card_union_of_disjoint hd
   have:wcmb_e (wcmb_j A X)=2:=by dsimp only[wcmb_e,wcmb_b];rw[wcmb_s hl,hf]
   omega
private lemma wcmb_au {A} :IsEssentialArrangement (n:=3) A→(IsCoordinateAligned (minimalBuildingSet
 A)↔(blownUpLocus (minimalBuildingSet A)).card≤2∨(blownUpLocus (minimalBuildingSet A)).card=3∧⨆L∈
 blownUpLocus (minimalBuildingSet A),L=⊤):=fun hA=>by
 let _:=wcmb_E 3;set B:=blownUpLocus (minimalBuildingSet A);have hl:∀L∈B,Module.finrank ℂ L=1:=fun _
  h=>((wcmb_N hA).mp h).2.1
 let ln (v:Fin 3→ℂ):=Submodule.span ℂ {v}
 have ex:∀U:Submodule ℂ _,Module.finrank ℂ U<3→∃v,Module.finrank ℂ ↥(U⊔ln v)=Module.finrank ℂ U+1:=
  fun U h=>by
  obtain⟨v,hv⟩:∃v,v∉U:=by
   by_contra a;rw[show U=⊤ from eq_top_iff.mpr fun x _=>not_not.mp fun k=>a ⟨x,k⟩] at h;simp at h
  have s:=wcmb_T U (ln v)
  exact⟨v,by
   rwa[show U⊓ln v=⊥ from eq_bot_iff.mpr fun _ ⟨u,m⟩=>
   let⟨c,e⟩:=Submodule.mem_span_singleton.mp m;if z:c=0 then by simp[←e,z]
   else(hv (by rw[←inv_smul_smul₀ z v,e];exact U.smul_mem c⁻¹ u)).elim,finrank_bot,
   add_zero,finrank_span_singleton (v:=v) fun e=>hv (e▸U.zero_mem)] at s⟩
 refine⟨fun⟨b,hb⟩=> ?_,fun h=> ?_⟩
 · let ls:=Finset.univ.image fun i:Fin 3=>Submodule.span ℂ {b i}
   have hs:B⊆ls:=fun L hL=>by
    obtain⟨m,c,_⟩:=wcmb_B.mp hL;obtain⟨S,hS⟩:=hb L m c;obtain⟨i,rfl⟩:=Finset.card_eq_one.mp (by
     rw[←wcmb_W b S,←hS,hl L hL]);exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,by
     simpa using hS.symm⟩
   have:B.card≤ls.card:=Finset.card_le_card hs;have:ls.card≤3:=Finset.card_image_le.trans (by simp);
    refine if h2:B.card≤2 then .inl h2 else .inr ⟨by omega,top_unique ?_⟩
   rw[Finset.eq_of_subset_of_card_le hs (by omega),←b.span_eq];exact wcmb_p fun _ ⟨i,e⟩=>e▸(le_iSup₂
    (f:=fun L (_:L∈ls)=>L) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (wcmb_k rfl)
 · have vc:∀L∈B,∃v,L=ln v∧Module.finrank ℂ (ln v)=1:=fun L m=>by
    have f:=hl L m;obtain⟨v,x,d⟩:∃v∈L,v≠0:=by
     by_contra a;rw[show L=⊥ from eq_bot_iff.mpr fun x y=>not_not.mp fun k=>a ⟨x,y,k⟩] at f;simp
      at f
    have e:=(wcmb_D (wcmb_F x) (by rw[finrank_span_singleton d,f])).symm;exact⟨v,e,
     finrank_span_singleton d⟩
   have e2:∀{a b},Module.finrank ℂ ↥(ln a⊔ln b)=2→∃c,ln a⊔ln b⊔ln c=⊤:=fun{a b} f=>
    let⟨c,s⟩:=ex (ln a⊔ln b) (by omega);⟨c,Submodule.eq_top_of_finrank_eq (by simp[s,f])⟩;have e1:∀{
     a},Module.finrank ℂ (ln a)=1→∃b c,ln a⊔ln b⊔ln c=⊤:=fun{a} f=>
    let⟨b,s⟩:=ex (ln a) (by omega);let⟨c,t⟩:=e2 (by omega);⟨b,c,t⟩
   obtain⟨v0,v1,v2,ht,hs⟩:∃a b c,ln a⊔ln b⊔ln c=⊤∧B⊆{ln a,ln b,ln c}:=by
    rcases h with _ | ⟨c,t⟩
    · rcases (by omega:B.card=0∨B.card=1∨B.card=2) with c | c | c
      · obtain⟨a,s⟩:=ex ⊥ (by simp);rw[bot_sup_eq,finrank_bot] at s
        obtain⟨b,d,t⟩:=e1 s;exact⟨a,b,d,t,by simp[Finset.card_eq_zero.mp c]⟩
      · obtain⟨U,e⟩:=Finset.card_eq_one.mp c;obtain⟨a,rfl,f⟩:=vc U (by simp[e])
        obtain⟨b,d,t⟩:=e1 f;exact⟨a,b,d,t,by simp[e]⟩
      · obtain⟨U,V,d,e⟩:=Finset.card_eq_two.mp c
        obtain⟨a,rfl,f0⟩:=vc U (by simp[e]);obtain⟨b,rfl,f1⟩:=vc V (by simp[e]);obtain⟨g,t⟩:=e2 ((
         wcmb_8 d).2 f0 f1);exact⟨a,b,g,t,by simp[e,Finset.insert_subset_iff]⟩
    · obtain⟨U,V,W,_,_,_,e⟩:=Finset.card_eq_three.mp c
      obtain⟨a,rfl,_⟩:=vc U (by simp[e]);obtain⟨b,rfl,_⟩:=vc V (by simp[e]);obtain⟨g,rfl,_⟩:=vc W (
       by simp[e]);exact⟨a,b,g,by simpa[e,iSup_or,iSup_sup_eq,sup_assoc] using t,by simp[e]⟩
   let bf:=![v0,v1,v2]
   refine⟨wcmb_U bf (ht▸sup_le (sup_le (wcmb_F<|wcmb_k ⟨0,rfl⟩) (wcmb_F<|wcmb_k ⟨1,rfl⟩)) (wcmb_F<|
    wcmb_k ⟨2,rfl⟩)) (by simp),fun X m c=>if b:X=⊥ then⟨∅,by simp[b]⟩ else ?_⟩
   rcases by simpa using hs (wcmb_B.mpr ⟨m,c,b⟩) with rfl | rfl | rfl
   exacts[⟨{0},by simp[wcmb_U,bf,ln]⟩,⟨{1},by simp[wcmb_U,bf,ln]⟩,⟨{2},by simp[wcmb_U,bf,ln]⟩]
private noncomputable def wcmb_P (a : Fin 3 → ℂ) :(Fin 3→ℂ)→ₗ[ℂ] ℂ:=∑r,a r•LinearMap.proj r
private def wcmb_av :Set (Finset (Fin 9)):={I | I.card≤1∨(I.card=2∧∀i∈I,∀j∈I,i≠j→ i.1/3≠j.1/3)∨(∃b:
 Fin 3,I=Finset.univ.filter fun i:Fin 9=>i.1/3=b.1)∨I=Finset.univ}
private lemma wcmb_aN [DecidableEq (Submodule ℂ (Fin 3 → ℂ))] :∀(u:Fin 9→Fin 3→ℂ) (l:Fin 3→Fin 3→ℂ),
 (∀b:Fin 3,l b≠0∧∀i:Fin 9,i.1/3=b.1→ wcmb_P (u i) (l b)=0)→(∀i j k:Fin 9,i< j→ j< k→ i.1/3< k.1/3→(
 Matrix.of ![u i,u j,u k]).det≠0)→ let A:=Finset.univ.image fun i=>LinearMap.ker (wcmb_P (u i));
 IsEssentialArrangement A∧A.card=9∧Nonempty (intersectionLattice A≃o wcmb_avᵒᵈ)∧blownUpLocus (
 minimalBuildingSet A)=Finset.univ.image (fun b=>Submodule.span ℂ {l b})∧(blownUpLocus (
 minimalBuildingSet A)).card=3:=fun u l bk dt=>by
 let H i:=LinearMap.ker (wcmb_P (u i))
 have sw:∀{a b c:Fin 3→ℂ},(Matrix.of ![b,a,c]).det= -(Matrix.of ![a,b,c]).det∧(Matrix.of ![a,c,b]
  ).det= -(Matrix.of ![a,b,c]).det:=fun{_ _ _}=>
  ⟨by simp[Matrix.det_fin_three];ring,
   by simp[Matrix.det_fin_three];ring⟩
 have d2:∀{a b c:Fin 9},a< b→ a≠c→ b≠c→¬(a.1/3=b.1/3∧b.1/3=c.1/3)→(Matrix.of ![u a,u b,u c]).det≠0:=
  fun ab ac bc h=>(lt_or_gt_of_ne bc).elim (fun g=>dt _ _ _ ab g (by omega)) fun cb=>(lt_or_gt_of_ne
  ac).elim (fun g=>by rw[sw.2,neg_ne_zero];exact dt _ _ _ g cb (by omega)) fun g=>by
  rw[sw.2,sw.1,neg_neg];exact dt _ _ _ g ab (by omega)
 have dn:∀{i j k:Fin 9},i≠j→ i≠k→ j≠k→¬(i.1/3=j.1/3∧j.1/3=k.1/3)→(Matrix.of ![u i,u j,u k]).det≠0:=
  fun ij ik jk h=>(lt_or_gt_of_ne ij).elim (d2 · ik jk h) fun g=>by
  rw[sw.1,neg_ne_zero];exact d2 g jk ik (by omega)
 have da:∀{i j k:Fin 9},i≠j→ i≠k→ j≠k→¬(i.1/3=j.1/3∧j.1/3=k.1/3)→H i⊓H j⊓H k=⊥:=fun{i j k} ij ik jk
  h=>eq_bot_iff.mpr fun z ⟨⟨ha,hb⟩,hc⟩=>by
  have mv:(Matrix.of ![u i,u j,u k]).mulVec z=0:=by
   ext r;have g:∀{w},z∈LinearMap.ker (wcmb_P w)→ dotProduct w z=0:=fun x=>by
    simpa[dotProduct,wcmb_P] using x
   fin_cases r;exacts[g ha,g hb,g hc]
  have:=congr_arg (Matrix.of ![u i,u j,u k]).adjugate.mulVec mv;rwa[Matrix.mulVec_mulVec,
   Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero,smul_eq_zero,
   or_iff_right (dn ij ik jk h)] at this
 have pk:∀i j:Fin 9,∃k:Fin 9,i≠k∧j≠k∧k.1/3≠i.1/3:=fun i j=>
  ⟨if i.1/3≠0∧j.1/3≠0 then 0 else if i.1/3≠1∧j.1/3≠1 then 3 else 6,by
   split_ifs<;>omega,by split_ifs<;>omega,by split_ifs<;>dsimp<;>omega⟩
 have hf:∀i,Module.finrank ℂ (H i)=2:=fun i=>by
  obtain⟨j,ij,_,ji⟩:=pk i i;obtain⟨k,ik,jk,_⟩:=pk i j
  have:=wcmb_Z (f:=wcmb_P (u i)) fun e=>dn ij ik jk (fun h=>ji h.1.symm) (
   Matrix.det_eq_zero_of_row_eq_zero 0 fun r=>by
   simpa[wcmb_P,Pi.single_apply] using LinearMap.congr_fun e (Pi.single r 1))
  dsimp[H] at *;omega
 have inj:Function.Injective H:=fun i j e=>by_contra fun ne=>by
  obtain⟨k,ik,jk,ki⟩:=pk i j;have b:=da ne ik jk fun h=>ki (h.1.trans h.2).symm;have s:=wcmb_T (H i)
   (H k);have:=wcmb_v (H i⊔H k);rw[←e,inf_idem] at b;rw[b,finrank_bot,hf i,hf k] at s;omega
 set A:=Finset.univ.image H;have b0:H 0⊓H 3⊓H 6=⊥:=da (Fin.ne_of_val_ne (by omega)) (
  Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (by dsimp;omega)
 have Ae:IsEssentialArrangement A:=⟨fun _ h=>let⟨i,_,e⟩:=Finset.mem_image.mp h;by rw[←e,hf],
  eq_bot_iff.mpr<|(le_inf (le_inf (biInf_le _ (Finset.mem_image.mpr ⟨0,by simp,rfl⟩)) (biInf_le _ (
   Finset.mem_image.mpr ⟨3,by simp,rfl⟩))) (biInf_le _ (Finset.mem_image.mpr ⟨6,by simp,rfl⟩))
   ).trans b0.le⟩
 let bf (b:Fin 3):=Finset.univ.filter fun i:Fin 9=>i.1/3=b.1
 let bm (b t:Fin 3):Fin 9:=⟨3*b.1+t.1,by omega⟩
 have mbm:∀b t,bm b t∈bf b:=fun b t=>by simp[bf,bm];omega
 have bc:∀b,3≤(bf b).card:=fun b=>Finset.two_lt_card.mpr ⟨_,mbm b 0,_,mbm b 1,_,mbm b 2,
  Fin.ne_of_val_ne (by dsimp[bm];omega),Fin.ne_of_val_ne (by dsimp[bm];omega),Fin.ne_of_val_ne (by
  dsimp[bm];omega)⟩;have bi:∀{i j:Fin 9} b,i≠j→ i.1/3=b.1→ j.1/3=b.1→H i⊓H j=Submodule.span ℂ {l b}
  :=fun{i j} b ne a c=>
  (wcmb_D (wcmb_F (⟨(bk b).2 i a,(bk b).2 j c⟩:l b∈H i⊓H j)) (by
   rw[finrank_span_singleton (bk b).1,(wcmb_8 (inj.ne ne)).1 (hf i) (hf j)])).symm
 let fl (I:Finset (Fin 9)):=⨅i∈I,H i
 let cl X:=wcmb_A (X≤H ·) Finset.univ
 have be:∀b,fl (bf b)=Submodule.span ℂ {l b}:=fun b=>le_antisymm ((le_inf (biInf_le _ (mbm b 0)) (
  biInf_le _ (mbm b 1))).trans (bi (i:=bm b 0) (j:=bm b 1) b (Fin.ne_of_val_ne (by dsimp[bm];omega))
  (by dsimp[bm];omega) (by dsimp[bm];omega)).le) (le_iInf₂ fun i h=>wcmb_F ((bk b).2 i (
  Finset.mem_filter.mp h).2))
 have cm:∀I∈wcmb_av,cl (fl I)=I:=by
  rintro I (h1 | ⟨h2,cr⟩ | ⟨b,rfl⟩ | rfl)
  · rcases (by omega:I.card=0∨I.card=1) with c | c
    · ext k;simp[Finset.card_eq_zero.mp c,cl,fl,wcmb_a,wcmb_R Ae.1 (Finset.mem_image.mpr ⟨k,
       Finset.mem_univ k,rfl⟩)]
    · obtain⟨i,rfl⟩:=Finset.card_eq_one.mp c;ext k
      simp only[cl,wcmb_a,Finset.mem_univ,true_and,fl,Finset.mem_singleton,iInf_iInf_eq_left];exact⟨
       fun h=>inj (wcmb_D h (by rw[hf,hf])).symm,fun e=>e▸le_rfl⟩
  · obtain⟨i,j,ne,rfl⟩:=Finset.card_eq_two.mp h2;ext k
    simp only[cl,wcmb_a,Finset.mem_univ,true_and,show fl {i,j}=H i⊓H j by
     simp[fl,iInf_or,iInf_inf_eq],
     Finset.mem_insert,Finset.mem_singleton]
    exact⟨fun hk=>by_contra fun nk=>by
     have f1:=(wcmb_8 (inj.ne ne)).1 (hf i) (hf j);rw[(inf_eq_left.mpr hk).symm.trans (da ne (
      Ne.symm (not_or.mp nk).1) (Ne.symm (not_or.mp nk).2) fun x=>cr i (by simp) j (by simp) ne x.1)
      ,finrank_bot] at f1
     omega,fun o=>o.elim (· ▸inf_le_left) (· ▸inf_le_right)⟩
  · ext k;simp only[cl,wcmb_a,be b,bf,Finset.mem_filter,Finset.mem_univ,true_and,Submodule.span_le,
     Set.singleton_subset_iff]
    exact⟨fun hk=>by_contra fun nk=>(bk b).1 ((Submodule.mem_bot ℂ).mp (da (i:=bm b 0) (j:=bm b 1) (
     k:=k) (Fin.ne_of_val_ne (by dsimp[bm];omega)) (fun e=>nk (by rw[←e];dsimp[bm];omega)) (fun e=>
     nk (by rw[←e];dsimp[bm];omega)) (by dsimp[bm];omega)▸⟨⟨(bk b).2 _ (by dsimp[bm];omega),(bk b).2
     _ (by dsimp[bm];omega)⟩,hk⟩)),(bk b).2 k⟩
  · exact Finset.eq_univ_iff_forall.mpr fun k=>wcmb_a.mpr ⟨by simp,biInf_le _ (by simp)⟩
 have cs:∀X∈intersectionLattice A,cl X∈wcmb_av∧fl (cl X)=X:=fun X hX=>by
  have fx:fl (cl X)=X:=by
   conv_rhs=>rw[←wcmb_s hX]
   ext;simp[fl,cl,wcmb_d,wcmb_j,wcmb_a,A,Finset.mem_image]
  refine⟨?_,fx⟩;set I:=cl X
  have kl:∀{a c:Fin 9} b,a∈I→ c∈I→ a≠c→ a.1/3=b.1→ c.1/3=b.1→ bf b⊆I:=fun{_ _} b ha hc ne x y k hk=>
   wcmb_a.mpr ⟨by simp,fx▸(le_inf (biInf_le _ ha) (biInf_le _
   hc)).trans
   ((bi b ne x y).le.trans (wcmb_F ((bk b).2 k (Finset.mem_filter.mp hk).2)))⟩
  by_cases h1:I.card≤1; · exact .inl h1
  by_cases h2:I.card=2
  · exact .inr (.inl ⟨h2,fun a ha c hc ne e=>absurd (Finset.card_le_card (kl ⟨a.1/3,by omega⟩ ha hc
     ne rfl e.symm)) (by have:=bc ⟨a.1/3,by omega⟩;omega)⟩)
  obtain⟨i,hi,j,hj,ne⟩:=Finset.one_lt_card.mp (by omega:1<I.card)
  by_cases hs:∀k∈I,k.1/3=i.1/3
  · exact .inr (.inr (.inl ⟨⟨i.1/3,by omega⟩,le_antisymm (fun k m=>by simp[hs k m]) (kl _ hi hj ne
     rfl (hs j hj))⟩))
  · obtain⟨k,hk,ki⟩:∃k∈I,k.1/3≠i.1/3:=by
     by_contra g;exact hs fun k m=>not_not.mp fun d=>g ⟨k,m,d⟩
    have xb:X=⊥:=eq_bot_iff.mpr<|fx▸if kj:k=j then by
     obtain⟨r,hr,rj⟩:=Finset.exists_mem_ne (s:=I.erase i) (by rw[Finset.card_erase_of_mem hi];omega)
      j;obtain⟨ri,rI⟩:=Finset.mem_erase.mp hr;exact(le_inf (le_inf (biInf_le _ hi) (biInf_le _ hj))
      (biInf_le _ rI)).trans (da ne ri.symm rj.symm fun x=>ki (kj▸x.1.symm)).le
     else(le_inf (le_inf (biInf_le _ hi) (biInf_le _ hj)) (biInf_le _ hk)).trans (da ne (fun e=>ki (
      by rw[e])) (Ne.symm kj) fun x=>ki (x.1.trans x.2).symm).le
    exact .inr (.inr (.inr (Finset.eq_univ_iff_forall.mpr fun _=>wcmb_a.mpr ⟨by simp,xb▸
     bot_le⟩)))
 have fL:∀I,fl I∈intersectionLattice A:=fun I=>
  ⟨I.image H,fun _ h=>
   let⟨i,_,e⟩:=Finset.mem_image.mp h;e▸Finset.mem_image.mpr ⟨i,by simp,rfl⟩,
   by ext;simp[fl,Submodule.mem_iInf]⟩
 let bl (b:Fin 3):=Submodule.span ℂ {l b}
 have cb:∀b,cl (bl b)=bf b:=fun b=>by
  dsimp[bl];rw[←be b];exact cm _ (.inr (.inr (.inl ⟨b,rfl⟩)))
 have hB:blownUpLocus (minimalBuildingSet A)=Finset.univ.image bl:=by
  ext X;rw[wcmb_N Ae,Finset.mem_image,show wcmb_j A X=(cl X).image H from Finset.ext fun _=>by
   simp only[wcmb_j,cl,wcmb_a,A,Finset.mem_image,Finset.mem_univ,true_and]
   exact⟨fun⟨⟨i,e⟩,h⟩=>⟨i,e▸h,e⟩,fun⟨i,h,e⟩=>⟨⟨i,e⟩,e▸h⟩⟩,wcmb_V _ inj]
  refine⟨fun⟨hl,fr,_⟩=> ?_,fun⟨b,_,e⟩=>
   e▸⟨by rw[show bl b=_ from(be b).symm];exact fL _,finrank_span_singleton (bk b).1,(cb
    b).symm▸bc b⟩⟩
  rcases cs X hl with⟨_ | ⟨_,_⟩ | ⟨b,hb⟩ | hu,fx⟩
  · omega
  · omega
  · exact⟨b,Finset.mem_univ b,by rw[←fx,hb,be b]⟩
  · rw[show X=⊥ from eq_bot_iff.mpr (fx▸hu▸(le_inf (le_inf (biInf_le _ (Finset.mem_univ 0)) (
     biInf_le _ (Finset.mem_univ 3))) (biInf_le _ (Finset.mem_univ 6))).trans b0.le)] at fr
    simp at fr
 exact⟨Ae,by rw[wcmb_V _ inj,Finset.card_fin],
  ⟨⟨⟨fun X=>OrderDual.toDual ⟨cl X.1,(cs X.1 X.2).1⟩,fun I=>⟨fl (OrderDual.ofDual I).1,fL _⟩,fun X=>
   Subtype.ext (cs X.1 X.2).2,fun I=>Subtype.ext (cm _ (OrderDual.ofDual I).2)⟩,fun{X Y}=>⟨fun h=>
   show X.1≤Y.1 from(cs X.1 X.2).2▸(cs Y.1 Y.2).2▸biInf_mono h,fun(h:X.1≤Y.1) _ m=>wcmb_a.mpr ⟨by
   simp,h.trans (wcmb_a.mp m).2⟩⟩⟩⟩,
  hB,by rw[hB,wcmb_V _ fun a b e=>Fin.ext (by
   have:=Finset.mem_filter.mp (cb b▸show bm a 0∈cl (bl b) by rw[←e,cb a];exact mbm a 0)
   dsimp[bm] at this;omega),Finset.card_fin]⟩
private def wcmb_u (a b c : Fin 3 → ℤ) :ℤ:=a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-
 b 1*c 0)
private def wcmb_J (w : ℤ → Fin 3 → ℤ) (i : Fin 9) :Fin 3→ℤ:=if i.1/3=0 then ![0,1,i.1%3+1] else if
 i.1/3=1 then ![1,0,i.1%3+1] else w (i.1%3+1)
private lemma wcmb_aO :∀(w:ℤ→Fin 3→ℤ),(∀r,w r 0=1)→(∀{a b c:ℤ},1≤a→ a≤3→1≤b→ b≤3→1≤c→ c≤3→ wcmb_u ![
 0,1,a] ![1,0,b] (w c)≠0∧(b< c→ wcmb_u ![0,1,a] (w b) (w c)≠0∧wcmb_u ![1,0,a] (w b) (w c)≠0)∧(a< b→
 wcmb_u ![1,0,a] ![1,0,b] (w c)≠0))→∀i j k:Fin 9,i< j→ j< k→ i.1/3< k.1/3→(Matrix.of ![fun t=>(
 wcmb_J w i t:ℂ),fun t=>wcmb_J w j t,fun t=>wcmb_J w k t]).det≠0:=fun w w0 hw i j k h1 h2 _ e=>by
 rw[Matrix.det_fin_three] at e;refine absurd (Int.cast_eq_zero.mp (show((wcmb_u (wcmb_J w i) (wcmb_J
  w j) (wcmb_J w k):ℤ):ℂ)=0 by
  rw[←e];simp[wcmb_u];ring)) ?_
 have rg:∀x:Fin 9,1≤(x.1:ℤ)%3+1∧(x.1:ℤ)%3+1≤3:=fun _=>by omega
 have lt:∀{x y:Fin 9},x< y→ x.1/3=y.1/3→(x.1:ℤ)%3+1<(y.1:ℤ)%3+1:=fun(_:_<_) _=>by omega
 have g:=hw (rg i).1 (rg i).2 (rg j).1 (rg j).2 (rg k).1 (rg k).2;have j1:=lt h1;have j2:=lt h2;
  dsimp only[wcmb_J];have:i.1/3≤j.1/3∧j.1/3≤k.1/3:=⟨Nat.div_le_div_right h1.le,Nat.div_le_div_right
  h2.le⟩
 rcases (by omega:i.1/3=0∨i.1/3=1) with p | p<;>rcases (by omega:j.1/3=0∨j.1/3=1∨j.1/3=2) with q | q
  | q<;>rcases (by omega:k.1/3=1∨k.1/3=2) with r | r<;>try omega
 all_goals simp only[p,q,r,ite_true,ite_false,reduceCtorEq,OfNat.ofNat_ne_one]
 exacts[by have:=j1 (p.trans q.symm);simp[wcmb_u];omega,
  by have:=j1 (p.trans q.symm);simp[wcmb_u,w0];omega,
  by have:=j2 (q.trans r.symm);simp[wcmb_u];omega,g.1,
  (g.2.1 (j2 (q.trans r.symm))).1,g.2.2 (j1 (p.trans q.symm)),(g.2.1 (j2 (q.trans r.symm))).2]
/-- There exist two essential arrangements of `9` hyperplanes in `C^3` with isomorphic intersection
lattices such that the minimal building set of `A1` is coordinate-aligned while that of `A2` is not
coordinate-aligned yet has a compatible `2`-grading. -/
theorem exists_latticeIso_nine_minimal_sep :
    ∃ A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ)),
      IsEssentialArrangement A1 ∧ IsEssentialArrangement A2 ∧
        A1.card = 9 ∧ A2.card = 9 ∧
        Nonempty (intersectionLattice A1 ≃o intersectionLattice A2) ∧
        IsCoordinateAligned (minimalBuildingSet A1) ∧
        ¬ IsCoordinateAligned (minimalBuildingSet A2) ∧
        HasCompatibleGrading (minimalBuildingSet A2) 2 := by
 let _:=wcmb_E 3;let l2:Fin 3→Fin 3→ℂ:=![![1,0,0],![0,1,0],![1, -1,0]]
 obtain⟨e1,c1,⟨i1⟩,B1,_⟩:=wcmb_aN (fun i t=>wcmb_J (fun r=>![1,r,0]) i t) (fun b=>Pi.single b 1) (
  fun b=>
  ⟨fun h=>(one_ne_zero:(1:ℂ)≠0) (by simpa using congr_fun h b),fun i hi=>by
  fin_cases b<;>(dsimp only[wcmb_J];rw[hi];simp[wcmb_P,Fin.sum_univ_three])⟩)
  (wcmb_aO (fun r=>![1,r,0]) (fun _=>rfl) fun{a b c} _ _ _ _ _ _=>
   ⟨by simp[wcmb_u];nlinarith,fun _=>⟨by simp[wcmb_u];omega,by simp[wcmb_u];omega⟩,
    fun _=>by simp[wcmb_u];nlinarith⟩)
 obtain⟨e2,c2,⟨i2⟩,B2,B2c⟩:=wcmb_aN (fun i t=>wcmb_J (fun r=>![1,1,r+6]) i t) l2 (fun b=>by
  fin_cases b<;>refine⟨fun h=>by
   first | simpa[l2] using congr_fun h 0 | simpa[l2] using congr_fun h 1,
   fun i hi=>by dsimp only[wcmb_J,l2];rw[hi];simp[wcmb_P,Fin.sum_univ_three];try ring⟩)
  (wcmb_aO (fun r=>![1,1,r+6]) (fun _=>rfl) fun _ _ _ _ _ _=>⟨by simp[wcmb_u];omega,
   fun _=>⟨by simp[wcmb_u];omega,by simp[wcmb_u];omega⟩,
   fun _=>by simp[wcmb_u];omega⟩)
 let v2:Fin 3→ℂ:=![0,0,1]
 let W0:Submodule ℂ (Fin 3→ℂ):=wcmb_x 2
 have lW:∀b,l2 b∈W0:=fun b=>by fin_cases b<;>rfl
 refine⟨_,_,e1,e2,c1,c2,⟨i1.trans i2.symm⟩,⟨Pi.basisFun ℂ (Fin 3),fun X m c=>
  if b:X=⊥ then⟨∅,by simp[b]⟩ else let⟨i,_,e⟩:=Finset.mem_image.mp (B1▸wcmb_B.mpr ⟨m,c,b⟩);⟨{i},by
   simp[←e,Pi.basisFun_apply]⟩⟩,?_,
  wcmb_aD (W0:=W0) (W1:=Submodule.span ℂ {v2}) (fun h=>one_ne_zero (congr_fun ((Submodule.mem_bot ℂ
   ).mp (show(![1,0,0]:Fin 3→ℂ)∈⊥ from h▸show _∈W0 from rfl)) 0)) (by simp[v2]) (
   Submodule.disjoint_def.mpr fun _ a b=>by
   rcases Submodule.mem_span_singleton.mp b with⟨c,rfl⟩;simp[show c=0 by
    simpa[v2,W0,wcmb_x] using a])
   (eq_top_iff.mpr fun z _=>(show ![z 0,z 1,0]+z 2•v2=z by ext r;fin_cases r<;>simp
    [v2])▸
    add_mem (Submodule.mem_sup_left (show ![z 0,z 1,0]∈W0 from rfl)) (Submodule.mem_sup_right (
     Submodule.smul_mem _ _ (wcmb_k (rfl:v2=_)))))
   fun X m c=>if b:X=⊥ then by simp[b] else by
    obtain⟨j,_,rfl⟩:=Finset.mem_image.mp (B2▸wcmb_B.mpr ⟨m,c,b⟩)
    exact le_antisymm ((le_inf le_rfl (wcmb_F (lW j))).trans le_sup_left) (sup_le inf_le_left
     inf_le_left)⟩
 rw[wcmb_au e2,B2c];rintro(h | ⟨_,ht⟩); · omega
 exact one_ne_zero (show v2 2=0 from(iSup₂_le fun L hL=>
  let⟨b,_,e⟩:=Finset.mem_image.mp (B2▸hL);e▸wcmb_F (lW b):_≤W0)
  (ht.symm▸(Submodule.mem_top:v2∈⊤)))

/-- Matroid non-invariance at `(n, |A|) = (3, 9)`: there exist essential `9`-plane arrangements
`A_1, A_2` in `C^3` with order-isomorphic intersection lattices such that `Y_{A_1, G_{min}}` is a
projective toric variety, whereas `Y_{A_2, G_{min}}` is not toric yet carries a faithful regular
`(C*)^1`-action. -/
theorem exists_latticeIso_nine_minimal_toric_sep :
    ∃ A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ)),
      IsEssentialArrangement A1 ∧ IsEssentialArrangement A2 ∧
        A1.card = 9 ∧ A2.card = 9 ∧
        Nonempty (intersectionLattice A1 ≃o intersectionLattice A2) ∧
        IsProjectiveToricVariety (wonderfulCompactification A1 (minimalBuildingSet A1)) ∧
        ¬ IsProjectiveToricVariety (wonderfulCompactification A2 (minimalBuildingSet A2)) ∧
        HasFaithfulRegularTorusAction
          (wonderfulCompactification A2 (minimalBuildingSet A2)) 1 :=
  let h3 : 1 ≤ 3 := Nat.succ_le_succ (Nat.zero_le 2)
  let ⟨A1, A2, hA1, hA2, hc1, hc2, hiso, hal1, hnal2, hgr2⟩ :=
    exists_latticeIso_nine_minimal_sep
  let hm1 := (minimalBuildingSet_isBuildingSet h3 hA1).1
  let hm2 := (minimalBuildingSet_isBuildingSet h3 hA2).1
  ⟨A1, A2, hA1, hA2, hc1, hc2, hiso,
    (wonderfulCompactification_isToric_iff 3 h3 A1 _ hA1 hm1).mpr hal1,
    fun ht => hnal2 ((wonderfulCompactification_isToric_iff 3 h3 A2 _ hA2 hm2).mp ht),
    (wonderfulCompactification_hasFaithfulTorusAction_iff h3 hA2 hm2 1).mpr hgr2⟩

private lemma wcmb_aP {A1 A2} :IsEssentialArrangement (n:=3) A1→IsEssentialArrangement (n:=3) A2→(
 intersectionLattice A1≃o intersectionLattice A2)→A1.card=A2.card∧(A1.card≤8→IsCoordinateAligned (
 minimalBuildingSet A1)→IsCoordinateAligned (minimalBuildingSet A2)):=fun h1 h2 e=>by
 let _:=wcmb_E 3
 have hl:∀{A H},H∈A→H∈intersectionLattice (n:=3) A:=fun h=>⟨{_},by simpa,by simp⟩
 have ca:∀{A} (hA:IsEssentialArrangement (n:=3) A) (X:intersectionLattice A),X.1∈A↔X.1≠⊤∧∀Y:
  intersectionLattice A,X<Y→Y.1=⊤:=fun hA X=>⟨fun h=>⟨wcmb_R hA.1 h,fun Y lt=>
  Submodule.eq_top_of_finrank_eq (by
  have:=Submodule.finrank_lt_finrank_of_lt (lt:X.1<Y.1);have:=hA.1 _ h
  have:=wcmb_v Y.1;rw[Module.finrank_fin_fun];omega)⟩,
  fun⟨nt,mx⟩=>let⟨Y,Yl,lt,c⟩:=wcmb_ax hA.1 X.2 nt;wcmb_an hA.1 X.2 (by
   rw[show Y=⊤ from mx ⟨Y,Yl⟩ lt,wcmb_m.mpr rfl] at c;exact c)⟩
 have et:∀X,(e X).1=⊤↔X.1=⊤:=fun X=>
  ⟨fun h=>top_unique (e.le_iff_le.mp (show e ⟨⊤,∅,by simp,by simp⟩≤e X from h▸le_top)),fun h=>
   top_unique (e.symm_apply_le.mp (show(e.symm ⟨⊤,∅,by simp,by simp⟩).1≤X.1 from h.symm▸le_top))⟩
 have eb:∀X,(e X).1=⊥↔X.1=⊥:=fun X=>
  ⟨fun h=>bot_unique (e.map_rel_iff.mp (show(e X).1≤(e ⟨⊥,A1,le_rfl,h1.2.symm⟩).1 from h.le.trans
   bot_le)),fun h=>bot_unique (show(e X).1≤(⟨⊥,A2,le_rfl,h2.2.symm⟩:intersectionLattice A2).1 from
   e.le_symm_apply.mp (show X.1≤_ from h.le.trans bot_le))⟩
 have eA:∀X,(e X).1∈A2↔X.1∈A1:=fun X=>(ca h2 _).trans<|(and_congr (et X).not ⟨fun h Y lt=>(et Y).mp
  (h _ (e.lt_iff_lt.mpr lt)),fun h Y lt=>e.apply_symm_apply Y▸(et _).mpr (h _ (e.symm_apply_apply X▸
  e.symm.lt_iff_lt.mpr lt))⟩).trans (ca h1 _).symm;have cb:∀(S T:Finset _) (s1:∀X∈S,X∈
  intersectionLattice A1) (s2:∀Y∈T,Y∈intersectionLattice A2),(∀X:intersectionLattice A1,(e X).1∈T↔
  X.1∈S)→S.card=T.card:=fun S T s1 s2 eq=>
  Finset.card_bij (fun X h=>(e ⟨X,s1 X h⟩).1) (fun _ h=>(eq ⟨_,s1 _ h⟩).mpr h) (fun _ _ _ _ h=>
   congr_arg Subtype.val (e.injective (Subtype.ext h))) fun Y h=>
   have es:=e.apply_symm_apply ⟨Y,s2 Y h⟩;⟨_,(eq _).mp (es.symm▸h),congr_arg Subtype.val es⟩
 have f1:∀{A} (hA:IsEssentialArrangement (n:=3) A) (Z:intersectionLattice A),Module.finrank ℂ Z.1=1↔
  Z.1≠⊥∧Z.1≠⊤∧Z.1∉A:=fun hA Z=>⟨fun f=>⟨fun h=>by
  rw[h] at f;simp at f,fun h=>by rw[h] at f;simp at f,
  fun h=>by have:=hA.1 _ h;omega⟩,
  fun⟨b,t,nA⟩=>by
   have:=wcmb_v Z.1;have:=mt wcmb_O b;have:=mt wcmb_m.mp t
   have:=mt (wcmb_an hA.1 Z.2) nA;dsimp only[wcmb_b] at *;omega⟩
 set B1:=blownUpLocus (minimalBuildingSet A1);set B2:=blownUpLocus (minimalBuildingSet A2)
 have eB:∀X,(e X).1∈B2↔X.1∈B1:=fun X=>by
  rw[wcmb_N h2,wcmb_N h1,and_iff_right (e X).2,and_iff_right X.2,f1 h2,f1 h1,←cb (wcmb_j A1 X.1) (
   wcmb_j A2 (e X).1) (fun _ h=>hl (wcmb_a.mp h).1) (fun _ h=>hl (wcmb_a.mp h).1) fun _=>by
   simp[wcmb_j,wcmb_a,eA]];simp only[ne_eq,eb,et,eA,iff_self]
 have Bc:=cb B1 B2 (fun _ h=>((wcmb_N h1).mp h).1) (fun _ h=>((wcmb_N h2).mp h).1) eB;refine⟨cb A1
  A2 (fun _=>hl) (fun _=>hl) eA,fun hc ha=> ?_⟩
 rw[wcmb_au h1] at ha;rw[wcmb_au h2];refine ha.imp (Bc▸ ·) fun⟨h3,ht⟩=>⟨Bc▸h3,?_⟩
 change B1.card=3 at h3
 have np:¬(B1:Set _).PairwiseDisjoint (wcmb_j A1):=fun pd=>by
  have:B1.card*3≤∑L∈B1,(wcmb_j A1 L).card:=by
   simpa using Finset.sum_le_sum (s:=B1) fun _ h=>((wcmb_N h1).mp h).2.2
  have:=Finset.card_biUnion pd▸Finset.card_le_card (t:=A1) (Finset.biUnion_subset.mpr fun _ _ _ m=>(
   wcmb_a.mp m).1);omega
 simp only[Set.PairwiseDisjoint,Set.Pairwise,Finset.mem_coe,not_forall,Finset.not_disjoint_iff]
  at np;obtain⟨La,aB,Lb,bB,ab,H,Ha,Hb⟩:=np;obtain⟨Lc,cE,cb'⟩:=Finset.exists_mem_ne (s:=B1.erase La)
  (by rw[Finset.card_erase_of_mem aB];omega) Lb;obtain⟨ca',cB⟩:=Finset.mem_erase.mp cE
 have nc:¬Lc≤H:=fun cH=>wcmb_R h1.1 (wcmb_a.mp Ha).1<|top_unique<|by
  rw[←ht,show blownUpLocus _=B1 from rfl,←Finset.eq_of_subset_of_card_le (s:={La,Lb,Lc}) (t:=B1) (by
   simp[Finset.insert_subset_iff,aB,bB,cB]) (by simp[h3,ab,ca'.symm,cb'.symm])];simp[(wcmb_a.mp Ha
   ).2,(wcmb_a.mp Hb).2,cH]
 let fB L (h:L∈B1):=(e ⟨L,((wcmb_N h1).mp h).1⟩).1
 set H':=(e ⟨H,hl (wcmb_a.mp Ha).1⟩).1;have H'A:H'∈A2:=(eA _).mpr (wcmb_a.mp Ha).1
 have eH:fB La aB⊔fB Lb bB=H':=wcmb_D (sup_le (e.map_rel_iff.mpr (wcmb_a.mp Ha).2) (
  e.map_rel_iff.mpr (wcmb_a.mp Hb).2)) (by
  have:=(wcmb_8 fun h:fB La aB=fB Lb bB=>
   ab (congr_arg Subtype.val (e.injective (Subtype.ext h)))).2
   ((wcmb_N h2).mp ((eB _).mpr aB)).2.1 ((wcmb_N h2).mp ((eB _).mpr bB)).2.1
  have:=h2.1 _ H'A;omega)
 exact top_unique<|(Submodule.eq_top_of_finrank_eq (by
  have:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left:H'≤H'⊔fB Lc cB) fun q=>nc (
   e.map_rel_iff.mp (q▸le_sup_right)))
  have:=wcmb_v (H'⊔fB Lc cB);have:=h2.1 _ H'A;rw[eH,Module.finrank_fin_fun];omega):
  fB La aB⊔fB Lb bB⊔fB Lc cB=⊤)▸
  sup_le (sup_le (le_iSup₂_of_le (f:=fun L (_:L∈B2)=>L) _ ((eB _).mpr aB) le_rfl) (le_iSup₂_of_le (f
   :=fun L (_:L∈B2)=>L) _ ((eB _).mpr bB) le_rfl)) (le_iSup₂_of_le (f:=fun L (_:L∈B2)=>L) _ ((eB _
   ).mpr cB) le_rfl)
/-- For essential arrangements of at most `8` hyperplanes in `C^3`, coordinate-alignment of the
minimal building set is an invariant of the intersection lattice. -/
theorem latticeIso_minimal_aligned_iff_of_le_eight
    {A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ))}
    (hA1 : IsEssentialArrangement A1) (hA2 : IsEssentialArrangement A2)
    (hcard : A1.card ≤ 8)
    (hiso : Nonempty (intersectionLattice A1 ≃o intersectionLattice A2)) :
    IsCoordinateAligned (minimalBuildingSet A1) ↔
      IsCoordinateAligned (minimalBuildingSet A2) :=
 let⟨e⟩:=hiso;let h:=wcmb_aP hA1 hA2 e
 ⟨h.2 hcard,(wcmb_aP hA2 hA1 e.symm).2 (h.1▸hcard)⟩

/-- Sharpness of `(3, 9)`: for any two essential arrangements `A_1, A_2` in `C^3` with
`|A_1| <= 8` and order-isomorphic intersection lattices, `Y_{A_1, G_{min}}` is a projective toric
variety if and only if `Y_{A_2, G_{min}}` is. -/
theorem latticeIso_minimal_isToric_iff_of_le_eight
    {A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ))}
    (hA1 : IsEssentialArrangement A1) (hA2 : IsEssentialArrangement A2)
    (hcard : A1.card ≤ 8)
    (hiso : Nonempty (intersectionLattice A1 ≃o intersectionLattice A2)) :
    IsProjectiveToricVariety (wonderfulCompactification A1 (minimalBuildingSet A1)) ↔
      IsProjectiveToricVariety (wonderfulCompactification A2 (minimalBuildingSet A2)) :=
  let h3 : 1 ≤ 3 := Nat.succ_le_succ (Nat.zero_le 2)
  let hm1 := (minimalBuildingSet_isBuildingSet h3 hA1).1
  let hm2 := (minimalBuildingSet_isBuildingSet h3 hA2).1
  ((wonderfulCompactification_isToric_iff 3 h3 A1 _ hA1 hm1).trans
    (latticeIso_minimal_aligned_iff_of_le_eight hA1 hA2 hcard hiso)).trans
    (wonderfulCompactification_isToric_iff 3 h3 A2 _ hA2 hm2).symm

end Mathoverflow437947

theorem OMA.solution : type_of% @OMA.S_mo_437947.main :=
  Mathoverflow437947.wonderfulCompactification_isToric_iff
