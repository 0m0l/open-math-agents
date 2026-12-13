import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Real.Sqrt

/-!
# Nyman, Ashwin and Ditlevsen, Conjecture 2

Source: Nonlinearity 33 (2020), 2853–2904, §2.2, §3.3, Figure 9 and Appendix D.
https://doi.org/10.1088/1361-6544/ab7292

Equation (12) allows a positive time multiplier and a single slow-coordinate
change across the entire fast fiber. The numbered tables for one fast and
two slow coordinates specify the subtypes. Table 9, the text and Appendix C
give the cusp sign convention here; the opposite labeling of the two
nonzero signs in Figure 9 has the same exclusion at zero. The equation for
the printed cusp quantity W, including its unsquared final term, is from
Table 7 and Appendix C. The six subsequent qualitative events concern the
projected fold diagrams on both sides of an unfolding.
-/

namespace OMA.S_arxiv_1902_09203

namespace Jets

open scoped ContDiff
noncomputable section

abbrev Slow := ℝ × ℝ
abbrev P := ℝ × Slow
abbrev Field := P → ℝ

def dx (g : Field) : Field := fun p => deriv (fun x => g (x, p.2)) p.1
def du (g : Field) : Field := fun p => deriv (fun u => g (p.1, u, p.2.2)) p.2.1
def dv (g : Field) : Field := fun p => deriv (fun v => g (p.1, p.2.1, v)) p.2.2

def gradY (g : Field) (p : P) : Slow := (du g p, dv g p)
def perp (w : Slow) : Slow := (-w.2, w.1)
def dot (w z : Slow) : ℝ := w.1 * z.1 + w.2 * z.2

/-- The counterclockwise unit perpendicular to the slow gradient, in the Euclidean metric. -/
def unitPerp (g : Field) (p : P) : Slow :=
  let w := perp (gradY g p)
  let r := Real.sqrt (dot w w)
  (w.1 / r, w.2 / r)

/-- The contraction of the two-by-two slow Hessian of `f` with the same vector twice. -/
def slowHessAlong (f : Field) (p : P) (w : Slow) : ℝ :=
  w.1 * (du (du f) p * w.1 + dv (du f) p * w.2) +
  w.2 * (du (dv f) p * w.1 + dv (dv f) p * w.2)

/-- Table 7 of Nyman, Ashwin and Ditlevsen, including its unsquared last term. -/
def publishedW (g : Field) (p : P) : ℝ :=
  let t := unitPerp g p
  dx (dx (dx g)) p / 2 * slowHessAlong (dx g) p t - dot (gradY (dx (dx g)) p) t

def Fold (g : Field) (p : P) : Prop := g p = 0 ∧ dx g p = 0

def OrdinaryCusp (g : Field) (p : P) : Prop :=
  Fold g p ∧ dx (dx g) p = 0 ∧ dx (dx (dx g)) p ≠ 0 ∧
    dot (perp (gradY g p)) (gradY (dx g) p) ≠ 0

end
end Jets

/-! Smooth compact domains and global unfoldings from Nyman, Ashwin and
Ditlevsen, Nonlinearity 33 (2020), pp. 2858–2859. -/

namespace Classification
open Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev State := ℝ × Plane
abbrev FastField := State → ℝ
abbrev Parameters (r : ℕ) := Fin r → ℝ

/-- Compact smooth domains with nonempty interior, represented by regular
defining functions with the convention that the negative side is inside. -/
structure Region where
  fastDef : ℝ → ℝ
  slowDef : Plane → ℝ
  smoothFast : ContDiff ℝ ∞ fastDef
  smoothSlow : ContDiff ℝ ∞ slowDef
  compactFast : IsCompact {x | fastDef x ≤ 0}
  compactSlow : IsCompact {y | slowDef y ≤ 0}
  hasFastInterior : ∃ x, fastDef x < 0
  hasSlowInterior : ∃ y, slowDef y < 0
  regularFast : ∀ x, fastDef x = 0 → deriv fastDef x ≠ 0
  regularSlow : ∀ y, slowDef y = 0 →
    (deriv (fun u => slowDef (u, y.2)) y.1,
     deriv (fun v => slowDef (y.1, v)) y.2) ≠ (0 : Plane)

def Region.M (d : Region) : Set ℝ := {x | d.fastDef x ≤ 0}
def Region.N (d : Region) : Set Plane := {y | d.slowDef y ≤ 0}
def Region.carrier (d : Region) : Set State := d.M ×ˢ d.N

/-- Equation (10). The derivative of a regular defining function has the
outward normal's sign in the one fast dimension. -/
def Admissible (d : Region) (g : FastField) : Prop :=
  ContDiff ℝ ∞ g ∧
  (∀ x, d.fastDef x = 0 → ∀ y ∈ d.N, g (x, y) * deriv d.fastDef x < 0) ∧
  (∀ x ∈ d.M, ∀ y, d.slowDef y = 0 → g (x, y) = 0 →
    deriv (fun z => g (z, y)) x ≠ 0)

/-- A smooth diffeomorphism of a compact domain, given by an ambient
representative of its inverse. Smoothness is required up to its boundary. -/
def DiffeoOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (f : E → E) : Prop :=
  ContDiffOn ℝ ∞ f s ∧ MapsTo f s s ∧ ∃ inv : E → E,
    ContDiffOn ℝ ∞ inv s ∧ MapsTo inv s s ∧ LeftInvOn inv f s ∧ RightInvOn inv f s

/-- Global fibered contact equivalence, eq. (12). -/
def GloballyEquivalent (d : Region) (g h : FastField) : Prop :=
  ∃ (X : State → ℝ) (Y : Plane → Plane) (S : State → ℝ),
    DiffeoOn d.carrier (fun p => (X p, Y p.2)) ∧ ContDiffOn ℝ ∞ S d.carrier ∧
    ∀ p ∈ d.carrier, 0 < S p ∧ h p = S p * g (X p, Y p.2)

abbrev Family (r : ℕ) := State × Parameters r → ℝ

/-- The parameter space and the compact state domain are distinct.
Only the state domain matters for equality of the central field. -/
def IsUnfolding (d : Region) (g : FastField) {r : ℕ} (F : Family r) : Prop :=
  ContDiffOn ℝ ∞ F (d.carrier ×ˢ univ) ∧ ∀ p ∈ d.carrier, F (p, 0) = g p

/-- Changes of variables act on every point of the compact product for
every sufficiently small parameter. The slow coordinates are fibered and the
change of coordinates, multiplier and parameter map depend smoothly on the
parameters, with the identity values required on p. 2859. -/
structure FactorData (d : Region) (r k : ℕ) where
  W : Set (Parameters r)
  openW : IsOpen W
  zeroW : 0 ∈ W
  X : State × Parameters r → ℝ
  Y : Plane × Parameters r → Plane
  S : State × Parameters r → ℝ
  L : Parameters r → Parameters k
  smoothX : ContDiffOn ℝ ∞ X (d.carrier ×ˢ W)
  smoothY : ContDiffOn ℝ ∞ Y (d.N ×ˢ W)
  smoothS : ContDiffOn ℝ ∞ S (d.carrier ×ˢ W)
  smoothL : ContDiffOn ℝ ∞ L W
  change : ∀ t ∈ W, DiffeoOn d.carrier (fun p => (X (p,t), Y (p.2,t)))
  positive : ∀ t ∈ W, ∀ p ∈ d.carrier, 0 < S (p,t)
  basedX : ∀ p ∈ d.carrier, X (p,0) = p.1
  basedY : ∀ y ∈ d.N, Y (y,0) = y
  basedS : ∀ p ∈ d.carrier, S (p,0) = 1
  basedL : L 0 = 0

def FactorsThrough (d : Region) {r k : ℕ} (H : Family r) (F : Family k) : Prop :=
  ∃ a : FactorData d r k, ∀ t ∈ a.W, ∀ p ∈ d.carrier,
    H (p,t) = a.S (p,t) * F ((a.X (p,t), a.Y (p.2,t)), a.L t)

def IsVersal (d : Region) (g : FastField) {k : ℕ} (F : Family k) : Prop :=
  IsUnfolding d g F ∧ ∀ (r : ℕ) (H : Family r), IsUnfolding d g H → FactorsThrough d H F

def HasVersal (d : Region) (g : FastField) (k : ℕ) : Prop :=
  ∃ F : Family k, IsVersal d g F

/-- One is the minimum dimension of a versal unfolding. -/
def CodimensionOne (d : Region) (g : FastField) : Prop :=
  HasVersal d g 1 ∧ ¬ HasVersal d g 0

end
end Classification

/-! Nyman–Ashwin–Ditlevsen, Nonlinearity 33 (2020). The counts of subcases
are 3, 4, 1, 10, 10, 10. The row numbering is that of Tables 9 and D1–D3.
Their headers refer back to the tests of Tables 5–8. -/

namespace Classification
open Set Filter Jets
open scoped Matrix Topology
noncomputable section

def cofold (d : Region) (g : FastField) (y : Plane) : Set State :=
  {p | p ∈ d.carrier ∧ p.2 = y ∧ Fold g p}

def quadratic (g : FastField) (p : State) : Prop := Fold g p ∧ dx (dx g) p ≠ 0
def cubic (g : FastField) (p : State) : Prop :=
  Fold g p ∧ dx (dx g) p = 0 ∧ dx (dx (dx g)) p ≠ 0

def coordinateDerivative : Fin 3 → FastField → FastField := ![dx, du, dv]
def hessian (g : FastField) (p : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => coordinateDerivative i (coordinateDerivative j g) p

/-- Table 9 counts eigenvalues with algebraic multiplicities. -/
def positiveIndex (g : FastField) (p : State) : ℕ :=
  let A := Real.sign (dx (dx g) p) • hessian g p
  (A.charpoly.roots.filter (fun e => 0 < e)).card

def lengthY (v : Plane) : ℝ := Real.sqrt (dot v v)
def unitY (v : Plane) : Plane := (v.1 / lengthY v, v.2 / lengthY v)
def crossY (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def foldDirection (g : FastField) (p : State) : Plane := dx (dx g) p • gradY g p
def cuspDirection (g : FastField) (p : State) : Plane :=
  (dx (dx (dx g)) p / dot (gradY (dx g) p) (unitPerp g p)) • perp (gradY g p)

def foldCurvature (g : FastField) (p : State) : ℝ :=
  let t := unitPerp g p
  let r := lengthY (perp (gradY g p))
  Real.sign (dx (dx g) p) * slowHessAlong g p t / (2*r) -
    (dot (gradY (dx g) p) t)^2 / (8 * |dx (dx g) p| * r)

def curvatureVector (g : FastField) (p : State) : Plane :=
  let t := unitPerp g p
  let r := lengthY (perp (gradY g p))
  (slowHessAlong g p t / (2*r) -
    (dot (gradY (dx g) p) t)^2 / (8 * dx (dx g) p * r)) • unitY (gradY g p)

/-- The paper's umbral map (section 2). In one fast dimension a nonconstant
orbit in a compact fiber is monotone and its limit is a single equilibrium.
Membership is expressed by a whole trajectory rather than a supplied jump
relation. Distinct endpoints exclude the trivial trajectory. -/
def umbra (d : Region) (g : FastField) (p : State) : Set State :=
  {q | p ∈ d.carrier ∧ q ∈ d.carrier ∧ q.2 = p.2 ∧ q ≠ p ∧
    ∃ x : ℝ → ℝ, (∀ t, x t ∈ d.M ∧ HasDerivAt x (g (x t, p.2)) t) ∧
      Tendsto x atBot (𝓝 p.1) ∧ Tendsto x atTop (𝓝 q.1)}

def sheetTrace (d : Region) (g : FastField) (p : State) : Set State :=
  insert p (umbra d g p)

inductive CuspCase
  | stableLips | unstableLips | stableBeaks | unstableBeaks
  deriving DecidableEq

inductive Label
  | foldTangency (row : Fin 3)
  | cuspTangency (row : CuspCase)
  | swallowtail
  | foldFold (row : Fin 10)
  | cuspFold (row : Fin 10)
  | tripleFold (row : Fin 10)
  deriving DecidableEq

/-- The four rows of Table 9. Its sign names are also those in section
3.3.2. Figure 9 interchanges the printed words “beaks” and “lips”. Both
printings reject zero. -/
def cuspSigns (g : FastField) (p : State) : CuspCase → Prop
  | .stableLips => 0 < publishedW g p ∧ dx (dx (dx g)) p < 0
  | .unstableLips => 0 < publishedW g p ∧ 0 < dx (dx (dx g)) p
  | .stableBeaks => publishedW g p < 0 ∧ dx (dx (dx g)) p < 0
  | .unstableBeaks => publishedW g p < 0 ∧ 0 < dx (dx (dx g)) p

def twoFolds (d : Region) (g : FastField) (y : Plane) (p q : State) : Prop :=
  p ≠ q ∧ cofold d g y = {p,q}

def threeFolds (d : Region) (g : FastField) (y : Plane) (p q r : State) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ cofold d g y = {p,q,r}

/-- Appendix D, Table D1. Compare the ordered curvatures on rows 1, 2, 4
and 5. The appendix places the extra ordering on row 5. Its printed
covering names for opposed pairs reverse those in section 3.3.4 and
Figure 9; this definition uses the numbered rows of the appendix. -/
def d1Row (d : Region) (g : FastField) (p q : State) (row : Fin 10) : Prop :=
  let a := dot (foldDirection g p) (foldDirection g q)
  let k := foldCurvature g p
  let l := foldCurvature g q
  let hits := umbra d g p = {q}
  let share := umbra d g p = umbra d g q
  let free := Disjoint (sheetTrace d g p) (sheetTrace d g q)
  match row.val with
  | 0 => hits ∧ 0 < a ∧ k > l
  | 1 => hits ∧ 0 < a ∧ k < l
  | 2 => share ∧ 0 < a
  | 3 => free ∧ 0 < a ∧ k < l
  | 4 => hits ∧ a < 0 ∧ k + l < 0 ∧ k < l
  | 5 => share ∧ a < 0 ∧ k + l < 0
  | 6 => free ∧ a < 0 ∧ k + l < 0
  | 7 => hits ∧ a < 0 ∧ 0 < k + l
  | 8 => share ∧ a < 0 ∧ 0 < k + l
  | _ => free ∧ a < 0 ∧ 0 < k + l

/-- Appendix D, Table D2, in its ordered fold–cusp coordinates. -/
def d2Row (d : Region) (g : FastField) (p q : State) (row : Fin 10) : Prop :=
  let a := dot (foldDirection g p) (cuspDirection g q)
  let s := dx (dx (dx g)) q
  let u := umbra d g p
  let v := umbra d g q
  (if row.val < 5 then 0 < a else a < 0) ∧
  match row.val % 5 with
  | 0 => u = {q} ∧ s < 0
  | 1 => p ∈ v ∧ 0 < s
  | 2 => (u ∩ v).Nonempty ∧ 0 < s
  | 3 => Disjoint (sheetTrace d g p) (sheetTrace d g q) ∧ s < 0
  | _ => Disjoint (sheetTrace d g p) (sheetTrace d g q) ∧ 0 < s

/-- Cofactors provide the canonical relation
`det(v₂,v₃) v₁ + det(v₃,v₁) v₂ + det(v₁,v₂) v₃ = 0`.
All coefficients are nonzero exactly when the three lines are pairwise
transverse. The covering choice in (16) is independent of the common sign
and of a permutation of the three points. -/
def tripleCoeffs (g : FastField) (p q r : State) : ℝ × ℝ × ℝ :=
  let a := foldDirection g p
  let b := foldDirection g q
  let c := foldDirection g r
  (crossY b c, crossY c a, crossY a b)

def isCovering (a : ℝ × ℝ × ℝ) : Prop :=
  (0 < a.1 ∧ 0 < a.2.1 ∧ 0 < a.2.2) ∨ (a.1 < 0 ∧ a.2.1 < 0 ∧ a.2.2 < 0)

/-- Appendix D, Table D3. Its five interaction patterns are recorded by
actual landing sets, in the enumeration of the three distinct folds in
the row. Rows 7–8 are read according to their captions and Figure 9:
the first two umbrae share a landing site, and the third sheet is free. -/
def d3Row (d : Region) (g : FastField) (p q r : State) (row : Fin 10) : Prop :=
  let u := umbra d g p
  let v := umbra d g q
  let w := umbra d g r
  let a := sheetTrace d g p
  let b := sheetTrace d g q
  let c := sheetTrace d g r
  let cover := isCovering (tripleCoeffs g p q r)
  (if row.val % 2 = 0 then ¬ cover else cover) ∧
  match row.val / 2 with
  | 0 => u = {q} ∧ v = {r}
  | 1 => u = {q} ∧ v = w
  | 2 => u = {q} ∧ Disjoint a c ∧ Disjoint b c
  | 3 => u = v ∧ Disjoint a c ∧ Disjoint b c
  | _ => Disjoint a b ∧ Disjoint a c ∧ Disjoint b c

/-- Nonempty is essential in the fiber tests. A vacant fiber contributes
no label. Tables 5–9 and D1–D3 specify the six constructors. For the
swallowtail we include `gₓₓ = 0`, which is explicit in Figure 9 and in
the definition of a higher-order cusp. -/
def sourceRow (d : Region) (g : FastField) (y : Plane) : Label → Prop
  | .foldTangency k => ∃ p : State, cofold d g y = {p} ∧ gradY g p = 0 ∧
      (hessian g p).det ≠ 0 ∧ positiveIndex g p = k.val + 1
  | .cuspTangency k => ∃ p : State, cofold d g y = {p} ∧
      dx (dx g) p = 0 ∧ dot (perp (gradY g p)) (gradY (dx g) p) = 0 ∧
      publishedW g p ≠ 0 ∧ cuspSigns g p k
  | .swallowtail => ∃ p : State, cofold d g y = {p} ∧ dx (dx g) p = 0 ∧
      dx (dx (dx g)) p = 0 ∧ dx (dx (dx (dx g))) p ≠ 0
  | .foldFold k => ∃ p q : State, twoFolds d g y p q ∧ quadratic g p ∧ quadratic g q ∧
      crossY (gradY g p) (gradY g q) = 0 ∧ curvatureVector g p ≠ curvatureVector g q ∧
      d1Row d g p q k
  | .cuspFold k => ∃ p q : State, twoFolds d g y p q ∧ quadratic g p ∧ cubic g q ∧
      dot (foldDirection g p) (cuspDirection g q) ≠ 0 ∧ d2Row d g p q k
  | .tripleFold k => ∃ p q r : State, threeFolds d g y p q r ∧
      quadratic g p ∧ quadratic g q ∧ quadratic g r ∧
      (let a := tripleCoeffs g p q r
       a.1 * a.2.1 * a.2.2 ≠ 0) ∧ d3Row d g p q r k

/-- Table 6 gives the potential degeneracies before the typicality tests of
Table 8. The higher-order-cusp condition uses both vanishing derivatives as
in Table 5 and Figure 9. A multiple fiber must satisfy the indicated fold
or cusp tests, except in the last clause where three arbitrary folds suffice. -/
def degenerateFiber (d : Region) (g : FastField) (y : Plane) : Prop :=
  ∃ p ∈ cofold d g y,
    gradY g p = 0 ∨
    (dx (dx g) p = 0 ∧ dot (perp (gradY g p)) (gradY (dx g) p) = 0) ∨
    (dx (dx g) p = 0 ∧ dx (dx (dx g)) p = 0) ∨
    (∃ q ∈ cofold d g y, p ≠ q ∧ quadratic g p ∧ quadratic g q ∧
      crossY (gradY g p) (gradY g q) = 0) ∨
    ((∃ q ∈ cofold d g y, p ≠ q) ∧ (∃ q ∈ cofold d g y, cubic g q)) ∨
    (∃ q ∈ cofold d g y, ∃ r ∈ cofold d g y, p ≠ q ∧ p ≠ r ∧ q ≠ r)

/-- There is exactly one slow parameter point with any degeneracy, and
exactly one listed subtype there. An additional higher-order degeneracy at
a different parameter prevents a field from passing this test, even when
the higher-order event belongs to no red box (Figure 9 caption). -/
def ExactlyOneListed (d : Region) (g : FastField) : Prop :=
  (∃! z : Plane × Label, sourceRow d g z.1 z.2) ∧
    ∃ y : Plane, degenerateFiber d g y ∧ ∀ z : Plane, degenerateFiber d g z → z = y

def ExactDetection : Prop :=
  ∀ (d : Region) (g : FastField), Admissible d g →
    (CodimensionOne d g ↔ ExactlyOneListed d g)

end
end Classification

/-! The six events in the sentence following Conjecture 2 (p. 2871).
Only the fold curves and the marked ordinary cusps in the slow plane are
compared. In particular no global normal form of a fast vector field at
a projection intersection is asserted. -/

namespace Classification
open Set Jets
noncomputable section

inductive Event
  | foldTangency | cuspTangency | swallowtail | foldFold | cuspFold | tripleFold
  deriving DecidableEq

def Label.event : Label → Event
  | .foldTangency _ => .foldTangency
  | .cuspTangency _ => .cuspTangency
  | .swallowtail => .swallowtail
  | .foldFold _ => .foldFold
  | .cuspFold _ => .cuspFold
  | .tripleFold _ => .tripleFold

abbrev Diagram := (Plane × ℝ → Prop) × (Plane × ℝ → Prop)

/-- The coordinates are the two slow variables and the ordinary real
unfolding parameter. The second subset marks the ordinary cusp tips. -/
def projectedDiagram (allowed : Set State) (F : ℝ → FastField) : Diagram :=
  (fun w => ∃ x, (x,w.1) ∈ allowed ∧ Fold (F w.2) (x,w.1),
   fun w => ∃ x, (x,w.1) ∈ allowed ∧ OrdinaryCusp (F w.2) (x,w.1))

def signChoice (b : Bool) : ℝ := if b then 1 else -1

/-- Table 4 gives the local models. For the last three events the two
components below specify only the plane curves pictured in Figure 10:
two quadratically tangent smooth curves, a semicubical cusp crossing a
transverse line, or three pairwise transverse concurrent lines. -/
def picturedDiagram (e : Event) (b c : Bool) : Diagram :=
  match e with
  | .foldTangency => projectedDiagram univ (fun t p =>
      p.1^2 + signChoice b * p.2.1^2 + signChoice c * p.2.2^2 + t)
  | .cuspTangency => projectedDiagram univ (fun t p =>
      signChoice b * p.1^3 + signChoice c * p.1 * p.2.2^2 + t*p.1 + p.2.1)
  | .swallowtail => projectedDiagram univ (fun t p =>
      p.1^4 + t*p.1^2 + p.2.1*p.1 + p.2.2)
  | .foldFold =>
      (fun w => w.1.2 = 0 ∨ w.1.2 = w.2 + w.1.1^2, fun _ => False)
  | .cuspFold =>
      (fun w => w.1.2 = 0 ∨ ∃ s : ℝ, w.1.1 = s^3 ∧ w.1.2 = w.2+s^2,
       fun w => w.1.1 = 0 ∧ w.1.2 = w.2)
  | .tripleFold =>
      (fun w => w.1.1 = 0 ∨ w.1.2 = 0 ∨ w.1.1+w.1.2 = w.2, fun _ => False)

/-- A change of local slow coordinates and an invertible reparametrization
of the one-parameter path identify the drawings as germs. The orientation
of the bifurcation parameter is free. Both marked sets are transported
at every point of a neighborhood of the critical fiber and parameter. -/
def sameDrawingAt (D E : Diagram) (y : Plane) : Prop :=
  ∃ (U V : Set (Plane × ℝ)), IsOpen U ∧ IsOpen V ∧ (y,0) ∈ U ∧
    ∃ (A B : Plane × ℝ → Plane) (k l : ℝ → ℝ),
      let forward := fun w : Plane × ℝ => (A w, k w.2)
      let backward := fun w : Plane × ℝ => (B w, l w.2)
      forward (y,0) = 0 ∧ ContinuousOn forward U ∧ ContinuousOn backward V ∧
      MapsTo forward U V ∧ MapsTo backward V U ∧
      LeftInvOn backward forward U ∧ RightInvOn backward forward V ∧
      ∀ w ∈ U, (D.1 w ↔ E.1 (forward w)) ∧ (D.2 w ↔ E.2 (forward w))

def hasPicture (d : Region) (F : Family 1) (y : Plane) (e : Event) (b c : Bool) : Prop :=
  sameDrawingAt
    (projectedDiagram d.carrier (fun t p => F (p, fun _ => t)))
    (picturedDiagram e b c) y

/-- In the fold-tangency model of Table 4 the fast Hessian direction is
positive, so the two slow signs contribute the index minus one. For its cusp
model the cubic sign determines stability and the product of the two signs
determines the lips/beaks label of Table 9. The remaining cases have one
projected picture per coarse event, with their additional sheet labels
specified by `sourceRow`. -/
def pictureSigns (k : Label) (b c : Bool) : Prop :=
  match k with
  | .foldTangency i =>
      ((if b then 1 else 0) + (if c then 1 else 0) : ℕ) = i.val
  | .cuspTangency .stableLips => b = false ∧ c = false
  | .cuspTangency .unstableLips => b = true ∧ c = true
  | .cuspTangency .stableBeaks => b = false ∧ c = true
  | .cuspTangency .unstableBeaks => b = true ∧ c = false
  | _ => True

def occurs (d : Region) (F : Family 1) (y : Plane) (e : Event) : Prop :=
  ∃ b c : Bool, hasPicture d F y e b c

def occursAs (d : Region) (F : Family 1) (y : Plane) (k : Label) : Prop :=
  ∃ b c : Bool, pictureSigns k b c ∧ hasPicture d F y k.event b c

/-- The classification and its event assertion use the same field, slow
fiber and Figure 9 leaf. The general domain is specialized to a single
compact cylinder only in the disproof. -/
def PublishedConjecture : Prop :=
  ∀ (d : Region) (g : FastField), Admissible d g →
    (CodimensionOne d g ↔ ExactlyOneListed d g) ∧
    (CodimensionOne d g → ∀ (y : Plane) (k : Label), sourceRow d g y k →
      ∀ F : Family 1, IsVersal d g F →
        occursAs d F y k ∧ ∀ e : Event, occurs d F y e → e = k.event)

end
end Classification

theorem main : Classification.PublishedConjecture := by
  sorry

end OMA.S_arxiv_1902_09203
