import Mathlib

/-!
# Harmonic 1-forms on a cohomology torus

Source: https://mathoverflow.net/questions/497995

On a closed smooth `n`-manifold whose de Rham cohomology ring is isomorphic,
as a graded ring, to that of `T^n`, is the Hodge star of every harmonic
1-form for every Riemannian metric a wedge of `n - 1` closed 1-forms?

Here `n = k + 1`. The orientation used by the Hodge star is specified by the
signed metric volume form. Harmonicity on a closed manifold is expressed as
closedness of the form and its Hodge dual. Both zero forms and the empty
wedge (the constant function one) are included.

Forms are specified in tangent fibers and tested in coordinates. The torus
uses the standard covering `ℝⁿ → (ℝ/ℤ)ⁿ` as its coordinate presentation:
pullback along this covering gives exactly the periodic forms. This
presentation of the smooth torus also serves as a choice of manifold in the
universal quantifier. The other choice uses the charts of an arbitrary closed
smooth manifold.

The de Rham group in each degree is the quotient of closed forms by exact
differences. The graphs of addition, wedge multiplication and the unit
specify preservation of the graded ring operations on these quotients.
-/

namespace OMA.S_mo_497995

open scoped Manifold ContDiff BigOperators
open Set

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure ClosedManifold (n : ℕ) where
  Point : Type
  [topology : TopologicalSpace Point]
  [hausdorff : T2Space Point]
  [secondCountable : SecondCountableTopology Point]
  [compact : CompactSpace Point]
  [charted : ChartedSpace (Model n) Point]
  [smooth : IsManifold (𝓘(ℝ, Model n)) ∞ Point]

/-- A way to compute pullbacks to local Euclidean coordinates. The two
presentations below use charts and the standard torus covering, respectively. -/
structure Coordinates (n : ℕ) where
  Point : Type
  Chart : Type
  domain : Chart → Set (Model n)
  param : Chart → Model n → Point
  tangent : Chart → Model n → Model n →L[ℝ] Model n

noncomputable def ClosedManifold.coordinates {n : ℕ} (M : ClosedManifold n) :
    Coordinates n := by
  letI := M.topology
  letI := M.charted
  exact
    { Point := M.Point
      Chart := M.Point
      domain p := (chartAt (Model n) p).target
      param p := (chartAt (Model n) p).symm
      tangent p x :=
        mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ((chartAt (Model n) p).symm) x }

noncomputable def torus (n : ℕ) : Coordinates n where
  Point := Fin n → AddCircle (1 : ℝ)
  Chart := Unit
  domain _ := univ
  param _ x i := (x i : AddCircle (1 : ℝ))
  tangent _ _ := ContinuousLinearMap.id ℝ (Model n)

inductive Presentation (n : ℕ) where
  | manifold (M : ClosedManifold n)
  | standardTorus

noncomputable def Presentation.coordinates {n : ℕ} : Presentation n → Coordinates n
  | .manifold M => M.coordinates
  | .standardTorus => torus n

abbrev Form {n : ℕ} (A : Coordinates n) (p : ℕ) :=
  A.Point → Model n [⋀^Fin p]→L[ℝ] ℝ

noncomputable def pull {n p : ℕ} (A : Coordinates n) (a : Form A p) (c : A.Chart)
    (x : Model n) : Model n [⋀^Fin p]→L[ℝ] ℝ :=
  (a (A.param c x)).compContinuousLinearMap (A.tangent c x)

def Smooth {n p : ℕ} {A : Coordinates n} (a : Form A p) : Prop :=
  ∀ c, ContDiffOn ℝ ∞ (pull A a c) (A.domain c)

def IsClosed {n p : ℕ} {A : Coordinates n} (a : Form A p) : Prop :=
  Smooth a ∧ ∀ c x, x ∈ A.domain c → extDeriv (pull A a c) x = 0

def IsExact {n : ℕ} {A : Coordinates n} : {p : ℕ} → Form A p → Prop
  | 0, a => a = 0
  | p + 1, a => ∃ b : Form A p, Smooth b ∧
      ∀ c x, x ∈ A.domain c → pull A a c x = extDeriv (pull A b c) x

abbrev ClosedForms {n : ℕ} (A : Coordinates n) (p : ℕ) :=
  {a : Form A p // IsClosed a}

def ExactDifference {n p : ℕ} {A : Coordinates n} (a b : ClosedForms A p) : Prop :=
  IsExact (a.val - b.val)

def DeRham {n : ℕ} (A : Coordinates n) (p : ℕ) :=
  Quot (ExactDifference (A := A) (p := p))

def formClass {n p : ℕ} {A : Coordinates n} (a : ClosedForms A p) : DeRham A p :=
  Quot.mk _ a

noncomputable def wedgeValue {n p q : ℕ} (a : Model n [⋀^Fin p]→L[ℝ] ℝ)
    (b : Model n [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (p + q) → Model n) : ℝ :=
  (∑ s : Equiv.Perm (Fin (p + q)),
    ((Equiv.Perm.sign s : ℤ) : ℝ) *
      a (fun i => v (s (Fin.castAdd q i))) * b (fun j => v (s (Fin.natAdd p j)))) /
    ((p.factorial : ℝ) * (q.factorial : ℝ))

def AddGraph {n p : ℕ} {A : Coordinates n} (a b c : DeRham A p) : Prop :=
  ∃ u v w : ClosedForms A p, formClass u = a ∧ formClass v = b ∧
    formClass w = c ∧ w.val = u.val + v.val

def WedgeGraph {n p q : ℕ} {A : Coordinates n}
    (a : DeRham A p) (b : DeRham A q) (c : DeRham A (p + q)) : Prop :=
  ∃ (u : ClosedForms A p) (v : ClosedForms A q) (w : ClosedForms A (p + q)),
    formClass u = a ∧ formClass v = b ∧ formClass w = c ∧
      ∀ x t, w.val x t = wedgeValue (u.val x) (v.val x) t

def UnitGraph {n : ℕ} {A : Coordinates n} (a : DeRham A 0) : Prop :=
  ∃ u : ClosedForms A 0, formClass u = a ∧ ∀ x t, u.val x t = 1

def HasTorusCohomology {n : ℕ} (A : Coordinates n) : Prop :=
  ∃ e : ∀ p, DeRham A p ≃ DeRham (torus n) p,
    (∀ p a b c, AddGraph a b c ↔ AddGraph (e p a) (e p b) (e p c)) ∧
    (∀ p q a b c, WedgeGraph a b c ↔ WedgeGraph (e p a) (e q b) (e (p + q) c)) ∧
    (∀ a, UnitGraph a ↔ UnitGraph (e 0 a))

abbrev Metric {n : ℕ} (A : Coordinates n) := A.Point → Model n →L[ℝ] Model n →L[ℝ] ℝ

/-- Positive definite symmetric bilinear forms with smooth coordinate coefficients. -/
def IsRiemannian {n : ℕ} {A : Coordinates n} (g : Metric A) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x v, v ≠ 0 → 0 < g x v v) ∧
  (∀ c i j, ContDiffOn ℝ ∞
    (fun x => g (A.param c x)
      (A.tangent c x (EuclideanSpace.basisFun (Fin n) ℝ i))
      (A.tangent c x (EuclideanSpace.basisFun (Fin n) ℝ j))) (A.domain c))

def IsMetricVolume {n : ℕ} {A : Coordinates n} (g : Metric A) (vol : Form A n) : Prop :=
  Smooth vol ∧ (∀ x, vol x ≠ 0) ∧
    ∀ (x : A.Point) (v : Fin n → Model n),
      (vol x v) ^ 2 = Matrix.det (Matrix.of fun i j => g x (v i) (v j))

/-- The star of a 1-form is contraction of the metric volume by its metric dual vector. -/
def IsHodgeDual {k : ℕ} {A : Coordinates (k + 1)} (g : Metric A)
    (vol : Form A (k + 1)) (a : Form A 1) (b : Form A k) : Prop :=
  ∀ x, ∃ u : Model (k + 1), (∀ v, g x u v = a x (fun _ => v)) ∧
    ∀ v, b x v = vol x (Fin.cons u v)

def Claim {k : ℕ} (A : Coordinates (k + 1)) : Prop :=
  HasTorusCohomology A →
  ∀ (g : Metric A) (vol : Form A (k + 1)) (a : Form A 1) (b : Form A k),
    IsRiemannian g → IsMetricVolume g vol → IsHodgeDual g vol a b →
    IsClosed a → IsClosed b →
    ∃ beta : Fin k → ClosedForms A 1,
      ∀ (x : A.Point) (v : Fin k → Model (k + 1)),
        b x v = Matrix.det (Matrix.of fun i j => (beta i).val x (fun _ => v j))

theorem main : ∀ (k : ℕ) (M : Presentation (k + 1)), Claim M.coordinates := by
  sorry

end OMA.S_mo_497995
