import Mathlib

namespace OMA.S_mo_343634

open scoped ContDiff Topology

universe u v

abbrev Coordinates (n : ℕ) := Fin n → ℝ

structure ConvexDomain (n : ℕ) where
  carrier : Set (Coordinates n)
  convex : Convex ℝ carrier
  interior_nonempty : (interior carrier).Nonempty

def SmoothMap {m n : ℕ} (U : ConvexDomain m) (V : ConvexDomain n)
    (f : U.carrier → V.carrier) : Prop :=
  ∃ F : Coordinates m → Coordinates n, ContDiffOn ℝ ∞ F U.carrier ∧
    ∀ x : U.carrier, F x = (f x).val

structure ChenStructure (X : Type u) where
  isPlot : ∀ {n : ℕ} (U : ConvexDomain n), (U.carrier → X) → Prop
  constant : ∀ {n : ℕ} (U : ConvexDomain n) (x : X), isPlot U (fun _ => x)
  precompose : ∀ {m n : ℕ} {U : ConvexDomain m} {V : ConvexDomain n}
    {p : V.carrier → X} {f : U.carrier → V.carrier},
    isPlot V p → SmoothMap U V f → isPlot U (p ∘ f)
  locality : ∀ {n : ℕ} (U : ConvexDomain n) (p : U.carrier → X),
    (∀ x : U.carrier, ∃ (V : ConvexDomain n) (h : V.carrier ⊆ U.carrier),
      Subtype.val ⁻¹' V.carrier ∈ 𝓝 x ∧ isPlot V (p ∘ Set.inclusion h)) →
    isPlot U p

structure Plot {X : Type u} (S : ChenStructure X) where
  dim : ℕ
  domain : ConvexDomain dim
  map : domain.carrier → X
  isPlot : S.isPlot domain map

abbrev PlotPoints {X : Type u} (S : ChenStructure X) :=
  Σ p : Plot S, p.domain.carrier

def evaluate {X : Type u} {S : ChenStructure X} (a : PlotPoints S) : X :=
  a.1.map a.2

def PlotTopology {X : Type u} (_S : ChenStructure X) := X

instance {X : Type u} (S : ChenStructure X) : TopologicalSpace (PlotTopology S) :=
  TopologicalSpace.coinduced (evaluate (S := S)) inferInstance

def Compatible {X : Type u} [TopologicalSpace X] (S : ChenStructure X) : Prop :=
  ∀ p : Plot S, Continuous p.map

def topologyComparison {X : Type u} [TopologicalSpace X] (S : ChenStructure X)
    (h : Compatible S) : C(PlotTopology S, X) :=
  ⟨id, continuous_coinduced_dom.2 (continuous_sigma h)⟩

def PlotRelation {X : Type u} {S : ChenStructure X} (a b : PlotPoints S) : Prop :=
  ∃ f : a.1.domain.carrier → b.1.domain.carrier,
    SmoothMap a.1.domain b.1.domain f ∧ b.1.map ∘ f = a.1.map ∧ f a.2 = b.2

abbrev PlotColimit {X : Type u} (S : ChenStructure X) :=
  Quot (PlotRelation (S := S))

def colimitComparison {X : Type u} [TopologicalSpace X] (S : ChenStructure X)
    (h : Compatible S) : C(PlotColimit S, X) := by
  have respects : ∀ a b : PlotPoints S, PlotRelation a b → evaluate a = evaluate b := by
    rintro a b ⟨f, _, commutes, mapsPoint⟩
    exact (congrFun commutes a.2).symm.trans (congrArg b.1.map mapsPoint)
  exact ⟨Quot.lift evaluate respects, continuous_quot_lift respects (continuous_sigma h)⟩

def mapComponents {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f) (fun {_ _} p =>
    ZerothHomotopy.sound (p.map f.continuous))

def mapGenLoop {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : X) (p : GenLoop (Fin n) X x) :
    GenLoop (Fin n) Y (f x) :=
  ⟨f.comp p.1, fun a ha => congrArg f (p.2 a ha)⟩

def mapHomotopyGroup {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : X) : HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map (mapGenLoop f n x) (fun {_ _} ⟨H⟩ => ⟨H.compContinuousMap f⟩)

def IsWeakHomotopyEquivalence {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  Function.Bijective (mapComponents f) ∧
    ∀ (x : X) (n : ℕ), 0 < n → Function.Bijective (mapHomotopyGroup f n x)

/--
John Klein, https://mathoverflow.net/questions/343634

For a Chen space with a compatible topology, suppose the identity from its
plot-final topology to its given topology is a weak homotopy equivalence.
Then the evaluation map from the ordinary topological colimit of its plot
domains to the given space is a weak homotopy equivalence.

For the opening reference to Chen spaces, we use the 1977 convention in the
linked nLab entry, following Chen, Iterated Path Integrals, §1.2
(https://doi.org/10.1090/S0002-9904-1977-14320-6). Each convex domain
is written in coordinates on its affine hull, so it has nonempty interior
in those coordinates, including dimension zero. Smoothness of a plot
morphism uses ContDiffOn on the entire source convex set in these
coordinates. Locality is expressed using relatively open covers by convex
subdomains, in pointwise neighborhood form.

The note specifying the ordinary colimit is implemented by taking the
topological sum of the plot domains, then the quotient by the identifications
induced by the commuting smooth triangles. The displayed topology on
L ({}_SM) is the topology coinduced by evaluation on that sum. Weak
homotopy equivalence uses path components and the induced maps on all
positive-degree based homotopy groups. The sentence marked Hypothesis is
used as stated. The parenthetical beginning I.e. is the author's explanation
of that premise.

For the finite control, point plots and sample points of an interval and
a square were enumerated with the constant plots into discrete targets of
sizes zero, one, and two. The generated identifications agreed with equality
of evaluations on every sampled pair, giving zero, one, and two classes.
In general, point plots identify all marked plot points with the same
evaluation. The resulting quotient topology is the plot-final topology,
so the stated premise supplies the weak homotopy equivalence.

Not stated here: the smooth deformation description and the sphere
triangulation discussion are explanatory text. The assertion here is that
the displayed weak-equivalence hypothesis suffices for the ordinary colimit.
-/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (S : ChenStructure X) (h : Compatible S),
      IsWeakHomotopyEquivalence (topologyComparison S h) →
        IsWeakHomotopyEquivalence (colimitComparison S h) := by
  sorry

end OMA.S_mo_343634
