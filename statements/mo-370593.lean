import Mathlib

/-!
# Cover by $K$-invariant affine open sets

Source: https://mathoverflow.net/questions/370593 (Simon Parker, 1 September 2020)
Credit: @sobrien032

Question. Is there a cover of $X$ by $K$-invariant affine open sets?

`main` states that every such action admits a cover by invariant affine Zariski opens.

Conventions:
* A variety over `ℂ` is described in the classical closed-point language. An `AffineChart`
  identifies its image with the zero set of an ideal of multivariate polynomials. An `Atlas`
  is a finite cover by such charts whose intersections are open with regular changes of
  coordinates. A set is Zariski open if each of its points in each chart has a principal
  open neighborhood contained in it. The separation condition says that the diagonal is
  closed in each pair of charts. This uses the convention allowing reducible varieties.
* `HasFormula` expresses regularity by a common polynomial denominator nonzero at the given
  point. Its nonvanishing locus maps into the chosen target chart and the specified quotients
  give the target coordinates there. An affine open has a single affine chart identifying
  it with an affine algebraic set, compatible in both directions with the ambient atlas.
* The nonsingularity condition is the local Jacobian criterion. In an affine chart, on a
  principal neighborhood of each point the locus is cut out by finitely many equations
  whose gradients are linearly independent at the given point.
* The group has a nonsingular, separated real algebraic atlas. Its Euclidean chart topology
  is the topology of the compact connected group, and multiplication and inversion are
  regular in the real coordinates. These give the usual Lie group structure by the smooth
  implicit function theorem. The joint action is regular on the real point loci using the
  real and imaginary parts of the complex affine coordinates. Each fixed group element
  separately acts by a regular map in the complex coordinates.
* A cover is expressed by requiring an affine Zariski open containing each point. Closure
  under every group element is equivalent to invariance because inverses are group elements.
  The parenthetical about quasi-projectivity permits a restriction if needed. The statement
  uses the general variety hypothesis. The counterexample is already projective.
* The paragraph about extending the action to a complexification motivates the cover
  question. The formal claim is the explicitly posed cover question.
-/

open MvPolynomial

namespace OMA.S_mo_370593

structure Param (k X : Type) where
  Index : Type
  Points : Type
  coords : Points → Index → k
  place : Points → X

abbrev Param.prod {k X Y : Type} (A : Param k X) (B : Param k Y) : Param k (X × Y) where
  Index := A.Index ⊕ B.Index
  Points := A.Points × B.Points
  coords t := Sum.elim (A.coords t.1) (B.coords t.2)
  place t := (A.place t.1, B.place t.2)

abbrev Param.real {X : Type} (A : Param ℂ X) : Param ℝ X where
  Index := A.Index ⊕ A.Index
  Points := A.Points
  coords t := Sum.elim (fun i => (A.coords t i).re) (fun i => (A.coords t i).im)
  place := A.place

def Param.HasFormula {k X Y : Type} [Field k] (A : Param k X) (B : Param k Y)
    (f : X → Y) (p : A.Points) : Prop :=
  ∃ (d : MvPolynomial A.Index k) (n : B.Index → MvPolynomial A.Index k),
    eval (A.coords p) d ≠ 0 ∧
    ∀ q : A.Points, eval (A.coords q) d ≠ 0 →
      ∃ t : B.Points, B.place t = f (A.place q) ∧
        ∀ i, B.coords t i = eval (A.coords q) (n i) / eval (A.coords q) d

structure AffineChart (k X : Type) [Field k] where
  dim : ℕ
  ideal : Ideal (MvPolynomial (Fin dim) k)
  place : (zeroLocus k ideal) ↪ X

abbrev AffineChart.param {k X : Type} [Field k] (A : AffineChart k X) : Param k X where
  Index := Fin A.dim
  Points := zeroLocus k A.ideal
  coords t := t.val
  place := A.place

structure Atlas (k X : Type) [Field k] where
  size : ℕ
  chart : Fin size → AffineChart k X
  cover : ∀ x : X, ∃ i, x ∈ Set.range (chart i).place
  transition : ∀ i j (p : (chart i).param.Points),
    (chart i).param.place p ∈ Set.range (chart j).place →
      ((chart i).param).HasFormula (chart j).param id p

def Atlas.IsOpen {k X : Type} [Field k] (A : Atlas k X) (U : Set X) : Prop :=
  ∀ i (p : (A.chart i).param.Points), (A.chart i).param.place p ∈ U →
    ∃ q : MvPolynomial (A.chart i).param.Index k, eval ((A.chart i).param.coords p) q ≠ 0 ∧
      ∀ t : (A.chart i).param.Points, eval ((A.chart i).param.coords t) q ≠ 0 →
        (A.chart i).param.place t ∈ U

def Atlas.IsAffine {k X : Type} [Field k] (A : Atlas k X) (U : Set X) : Prop :=
  ∃ B : AffineChart k X, Set.range B.place = U ∧
    (∀ i (t : B.param.Points), B.param.place t ∈ Set.range (A.chart i).place →
      B.param.HasFormula (A.chart i).param id t) ∧
    ∀ i (p : (A.chart i).param.Points), (A.chart i).param.place p ∈ U →
      ((A.chart i).param).HasFormula B.param id p

def Atlas.IsSeparated {k X : Type} [Field k] (A : Atlas k X) : Prop :=
  ∀ i j, let B := (A.chart i).param
         let C := (A.chart j).param
         ∃ s : Set (MvPolynomial (B.Index ⊕ C.Index) k),
           ∀ (p : B.Points) (q : C.Points), B.place p = C.place q ↔
             ∀ f ∈ s, eval (Sum.elim (B.coords p) (C.coords q)) f = 0

def AffineChart.IsNonsingular {k X : Type} [Field k] (A : AffineChart k X) : Prop :=
  ∀ p : A.param.Points,
    ∃ (q : MvPolynomial (Fin A.dim) k) (m : ℕ) (f : Fin m → MvPolynomial (Fin A.dim) k),
      eval p.val q ≠ 0 ∧
      (∀ z : Fin A.dim → k, eval z q ≠ 0 →
        (z ∈ zeroLocus k A.ideal ↔ ∀ i, eval z (f i) = 0)) ∧
      LinearIndependent k (fun i j => eval p.val (pderiv j (f i)))

def Atlas.IsNonsingular {k X : Type} [Field k] (A : Atlas k X) : Prop :=
  ∀ i, (A.chart i).IsNonsingular

def Atlas.IsRegularMap {k X Y : Type} [Field k] (A : Atlas k X) (B : Atlas k Y)
    (f : X → Y) : Prop :=
  ∀ i (p : (A.chart i).param.Points),
    ∃ j, ((A.chart i).param).HasFormula (B.chart j).param f p

def Atlas.IsRealAlgebraicGroup {G : Type} [Group G] [TopologicalSpace G] (A : Atlas ℝ G) : Prop :=
  A.IsSeparated ∧ A.IsNonsingular ∧
    (∀ i, Topology.IsOpenEmbedding (A.chart i).place) ∧
    A.IsRegularMap A (fun g => g⁻¹) ∧
    ∀ i j (p : ((A.chart i).param.prod (A.chart j).param).Points),
      ∃ l, ((A.chart i).param.prod (A.chart j).param).HasFormula (A.chart l).param
        (fun g => g.1 * g.2) p

def Atlas.IsRealRegularAction {G X : Type} (A : Atlas ℝ G) (B : Atlas ℂ X)
    (f : G × X → X) : Prop :=
  ∀ i j (p : ((A.chart i).param.prod (B.chart j).param.real).Points),
    ∃ l, ((A.chart i).param.prod (B.chart j).param.real).HasFormula (B.chart l).param.real f p

theorem main :
    ∀ (X K : Type) [Group K] [TopologicalSpace K] [T2Space K]
      [IsTopologicalGroup K] [CompactSpace K] [ConnectedSpace K]
      (A : Atlas ℂ X) (B : Atlas ℝ K) (act : MulAction K X),
      A.IsSeparated → A.IsNonsingular → B.IsRealAlgebraicGroup →
      B.IsRealRegularAction A (fun p => act.smul p.1 p.2) →
      (∀ k : K, A.IsRegularMap A (act.smul k)) →
      ∀ x : X, ∃ U : Set X,
        x ∈ U ∧ A.IsOpen U ∧ A.IsAffine U ∧
          ∀ (k : K) (y : X), y ∈ U → act.smul k y ∈ U := by
  sorry

end OMA.S_mo_370593
