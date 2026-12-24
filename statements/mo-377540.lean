import Mathlib

/-!
# Reflection-symmetric annuli with one interior mark

Source: https://mathoverflow.net/questions/377540 (Riccardo)
Credit: @Cameron-Lyons (Codex)

Take precisely the chamber drawn in the question: both distinguished
boundary marks lie on the same ray, and the interior mark lies on the
opposite segment. The whole reflection-fixed set also has other chambers.
Normalize to radii 1 and exp(u+v), marked points -1, -exp(u+v) and exp u,
where u,v > 0. Set a = exp(-u), b = exp(-v), q = ab, T = u/(u+v).
Record (a,b,qT). The closure is K, with the five edges given below.
Neither the pair (a,b) nor the thin chart alone retains all limits.

These coordinates use ordinary stable marked bordered surfaces (compare
C.-C. M. Liu, arXiv:math/0210257, on gluing interior and boundary nodes).
Near infinite width, a and b are absolute plumbing parameters for the
two sides of the marked point. If both vanish a three-pointed sphere
intervenes. Indeed in the annulus coordinate z use 1/z and z/exp(u+v)
at the ends and z/exp(u) on the middle sphere. The products of opposite
local coordinates are exactly a and b. At a=1 or b=1 the interior point
bubbles on the corresponding boundary, away from its original mark.

At zero width L=u+v, scale the log strip to width one. Two equal necks
of length π/L separate the two boundary marks from the interior point.
In exponential strip coordinates their real plumbing parameters both
equal s=exp(-π²/L). The second disk retains the point at height T, hence
at exp(iπT) on a semicircle. T=0,1 give the two boundary bubbles.
Thus (s,T) are the thin chart coordinates, including the corners.
This explains the choice of compactifying coordinates, and why a
pentagon picture alone would not establish smoothness.

The theorem proves the graph closure and compactness, identifies the
complement of the open configurations, gives both coordinate changes
and constructs a Mathlib IsManifold structure on that closure. Its model
with corners is the actual inclusion of the closed square in the real
plane, and its atlas is required to be exactly the two displayed charts.
-/

namespace OMA.S_mo_377540
noncomputable section
open Set Topology Filter Real
open scoped ContDiff

abbrev Pair := ℝ × ℝ
abbrev Space := Pair × ℝ
abbrev seg := Set.Icc (0:ℝ) 1
abbrev inside := Set.Ioo (0:ℝ) 1
abbrev interiorSquare : Set Pair := inside ×ˢ inside

def prod (x : Pair) := x.1 * x.2
def entropy (t : ℝ) := t * log t

/-- Weight the fractional position by ab so it vanishes over either long end. -/
def recordPt (x : Pair) : Space :=
  (x,x.2 * entropy x.1 * (log (prod x))⁻¹)

def K : Set Space :=
  {p | p.1.1 ∈ seg ∧ p.1.2 ∈ seg ∧ 0 ≤ p.2 ∧ p.2 ≤ prod p.1 ∧
    p.2 * entropy (prod p.1) = prod p.1 * (p.1.2 * entropy p.1.1)}

def far : Set Pair := {x | x.1 ∈ seg ∧ x.2 ∈ seg ∧ prod x < 1}
def near : Set Pair := Ico (0:ℝ) 1 ×ˢ seg

def farPart : Set Space := {p ∈ K | prod p.1 < 1}
def nearPart : Set Space := {p ∈ K | 0 < prod p.1}

/-- On (0,1), exchange reciprocal outer radius and strip plumbing parameter.
core 0 = 1 and seam 1 = 0. -/
def core (s : ℝ) := exp (π^2 * (log s)⁻¹)
def seam (r : ℝ) := expNegInvGlue (-log r / π^2)
def thinChart (p : Space) : Pair := (seam (prod p.1),p.2 / prod p.1)
def thinInv (y : Pair) : Space :=
  ((exp (y.2 * log (core y.1)),exp ((1-y.2) * log (core y.1))),core y.1 * y.2)

def Coordinates (D : Set Space) (U : Set Pair) (f : Space → Pair) (g : Pair → Space) : Prop :=
  ContinuousOn f D ∧ MapsTo f D U ∧ ContinuousOn g U ∧ MapsTo g U D ∧
  LeftInvOn g f D ∧ LeftInvOn f g U

def forward (x : Pair) := (core (prod x), log x.1 / log (prod x))
def backward (y : Pair) := (exp (y.2 * log (core y.1)), exp ((1-y.2) * log (core y.1)))

def edges : Set Space :=
  {p | ∃ t ∈ seg, p = ((0,t),0) ∨ p = ((t,1),t) ∨ p = ((1,1),t) ∨
    p = ((1,t),0) ∨ p = ((t,0),0)}

abbrev Box := ↥(seg ×ˢ seg)
abbrev Patch := OpenPartialHomeomorph ↥K Box

def expressed (e : Patch) (D : Set Space) (U : Set Pair)
    (f : Space → Pair) (g : Pair → Space) : Prop :=
  e.source = Subtype.val ⁻¹' D ∧ e.target = Subtype.val ⁻¹' U ∧
  (∀ z ∈ e.source, (e z).val = f z.val) ∧
  (∀ x ∈ e.target, (e.symm x).val = g x.val)

def smoothPentagon : Prop :=
  ∃ m : ModelWithCorners ℝ Pair Box, (∀ x : Box, m x = x.val) ∧
    ∃ c : ChartedSpace Box ↥K,
      letI : ChartedSpace Box ↥K := c
      IsManifold m ∞ ↥K ∧ ∃ A B : Patch, atlas Box ↥K = {A,B} ∧
        expressed A farPart far Prod.fst recordPt ∧ expressed B nearPart near thinChart thinInv

theorem main :
    (∀ u v : ℝ, 0 < u → 0 < v →
      let x := (exp (-u),exp (-v))
      x ∈ interiorSquare ∧ recordPt x = (x,exp (-(u+v))*(u/(u+v))) ∧
        thinChart (recordPt x) = (exp (-π^2/(u+v)),u/(u+v))) ∧
    closure (recordPt '' interiorSquare) = K ∧ IsCompact K ∧
    K \ (recordPt '' interiorSquare) = edges ∧
    ¬InjOn Prod.fst K ∧ ¬InjOn thinChart K ∧
    K = farPart ∪ nearPart ∧
    Coordinates farPart far Prod.fst recordPt ∧ Coordinates nearPart near thinChart thinInv ∧
    (∀ x ∈ far, 0 < prod x → thinChart (recordPt x) = forward x ∧
      backward (forward x) = x ∧ ContDiffAt ℝ ∞ forward x) ∧
    (∀ y ∈ near, 0 < y.1 → (thinInv y).1 = backward y ∧
      forward (backward y) = y ∧ ContDiffAt ℝ ∞ backward y) ∧
    smoothPentagon := by
  sorry

end
end OMA.S_mo_377540
