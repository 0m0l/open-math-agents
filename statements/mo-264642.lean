import Mathlib

/-!
Quantitative estimates on square-filling curves and billiards.
The radius is Euclidean, and the reported area is clipped to the unit square.
The theorem also quantifies why an unclipped tube of area one is a different convention.

For the usual diagonal Peano polygons of the ternary subdivision, the trace in every
cell joins the two grid vertices of even coordinate sum. Folding each coordinate
gives exactly these segments, irrespective of their traversal order. The alternative
center-to-center construction permits any visiting order, including the usual
adjacent-cell ternary Peano order. Both have the same least covering stage,
indexed starting at the unsplit square at stage zero. The diagonal convention has
a closed area formula. The center-to-center axis-parallel segments have an exact
one-dimensional integral whose integrand is computed recursively with elementary
operations on their vertical section endpoints.

A specular billiard of unit horizontal velocity and slope s is unfolded on the
square torus of period two; exchanging axes also handles vertical directions.
Random billiard flights use a fresh independent uniform angle in the inward half
circle at each hit. The result holds for every measurable choice of side and
location from earlier draws, hence for successive billiard collision points.
The zeroth uniform variable permits a random initial boundary point. The tail
bound is uniform over these choices. Histories have product uniform law.

Source: https://mathoverflow.net/questions/264642
Peano approximating polygons: Michael Bader, Space-Filling Curves, Chapter 5,
https://doi.org/10.1007/978-3-642-31046-1
Credit: @dzako.
-/

namespace OMA.S_mo_264642
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section

abbrev Pt := ℝ × ℝ

def sq : Set Pt := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def d2 (p q : Pt) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

def tube (P : Set Pt) (r : ℝ) : Set Pt := {z ∈ sq | ∃ p ∈ P, d2 z p ≤ r^2}

def radius (k : ℕ) := Real.sqrt 2 /(2*k)

def halfCell (k : ℕ) := (1:ℝ)/(2*k)

def center {k : ℕ} (a : Fin k × Fin k) : Pt :=
  (((a.1.val:ℝ)+1/2)/k,((a.2.val:ℝ)+1/2)/k)

def gridPath {k : ℕ} (e : Fin (k*k) ≃ Fin k × Fin k) : Set Pt :=
  range (center ∘ e) ∪ {z | ∃ i j : Fin (k*k), j.val=i.val+1 ∧
    ∃ t ∈ Icc (0:ℝ) 1, z = (1-t) • center (e i) + t • center (e j)}

def gap (a b x : ℝ) : ℝ := max (max (a-x) (x-b)) 0

structure Box where
  xlo : ℝ
  xhi : ℝ
  ylo : ℝ
  yhi : ℝ
  hx : xlo ≤ xhi
  hy : ylo ≤ yhi

def boxSet (B : Box) : Set Pt := Icc B.xlo B.xhi ×ˢ Icc B.ylo B.yhi

abbrev Circle := AddCircle (2:ℝ)

def fold (x : ℝ) : ℝ := ‖(x : Circle)‖

def flight (a b s t : ℝ) : Pt := (fold (a+t),fold (b+s*t))

def trace (a b s T : ℝ) : Set Pt := flight a b s '' Icc 0 T

def lengthIn : List Pt → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | p::l,a,b => let u := max a p.1
                  let v := min b p.2
                  max (v-u) 0 + lengthIn l a b - lengthIn l u v

def sectionEnds (B : Box) (r x : ℝ) : Pt :=
  if (gap B.xlo B.xhi x)^2 ≤ r^2 then
    let s := Real.sqrt (r^2-(gap B.xlo B.xhi x)^2)
    (B.ylo-s,B.yhi+s)
  else (1,0)

def pathBoxes : List Box → Set Pt
  | [] => ∅
  | B::l => boxSet B ∪ pathBoxes l

inductive Side | bottom | top | left | right deriving DecidableEq

instance : MeasurableSpace Side := ⊤

def frame (s : Side) (q : Pt) : Pt :=
  match s with
  | .bottom => q
  | .top => (q.1,1-q.2)
  | .left => (q.2,q.1)
  | .right => (1-q.2,q.1)

def unframe (s : Side) (q : Pt) : Pt :=
  match s with
  | .bottom => q
  | .top => (q.1,1-q.2)
  | .left => (q.2,q.1)
  | .right => (q.2,1-q.1)

def localRay (b θ t : ℝ) : Pt := (b+t*cos θ,t*sin θ)

def chord (s : Side) (b u : ℝ) : Set Pt :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ localRay b (π*u) t ∈ sq ∧ z=frame s (localRay b (π*u) t)}

def direction (b : ℝ) (q : Pt) := arccos ((q.1-b)/sqrt ((q.1-b)^2+q.2^2))

def chance (k : ℕ) : ℝ := 1/(8*π*k)

def startMark (k : ℕ) (s : Side) (b : ℝ) (q : Pt) := min (direction b (unframe s q)/π) (1-chance k)

def Hist : ℕ → Type
  | 0 => unitInterval
  | n+1 => Hist n × unitInterval

abbrev histSpace : (n : ℕ) → MeasureSpace (Hist n) :=
  Nat.rec (motive := fun n => MeasureSpace (Hist n)) (inferInstanceAs (MeasureSpace unitInterval))
    (fun n (ih : MeasureSpace (Hist n)) => @MeasureTheory.Measure.prod.measureSpace (Hist n) unitInterval ih inferInstance)

instance (n : ℕ) : MeasureSpace (Hist n) := histSpace n

abbrev Starts := (n : ℕ) → Hist n → Side × unitInterval

def draws (S : Starts) : (n : ℕ) → Hist n → Set Pt
  | 0,_ => ∅
  | n+1,h => draws S n h.1 ∪ chord (S n h.1).1 (S n h.1).2 h.2

def missed (k : ℕ) (S : Starts) (q : Pt) : (n : ℕ) → Set (Hist n)
  | 0 => univ
  | n+1 => {h | h.1 ∈ missed k S q n ∧
      (h.2:ℝ) ∉ Icc (startMark k (S n h.1).1 (S n h.1).2 q)
        (startMark k (S n h.1).1 (S n h.1).2 q+chance k)}

def diagPath (k : ℕ) : Set Pt := {z ∈ sq | fold (k*z.1) = fold (k*z.2)}

def orient (i : ℕ) (u : ℝ) := if Even i then u else 1-u

def cell (k i : ℕ) (u : ℝ) := ((i:ℝ)+orient i u)/k

def firstStage (r : ℝ) : ℕ := ⌈log (sqrt 2/(2*r))/log 3⌉₊

theorem main :
    (∀ n : ℕ, diagPath (3^n) = {p | ∃ (i j : Fin (3^n)) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧
      p=(cell (3^n) i t,cell (3^n) j t)}) ∧
    (∀ (k : ℕ), 0 < k → ∀ r : ℝ, 0 ≤ r →
      volume.real (tube (diagPath k) r) = 1-(max (1-sqrt 2*k*r) 0)^2) ∧
    (∀ n : ℕ, ∀ r : ℝ, 0 < r →
      ((volume (tube (diagPath (3^n)) r) = 1) ↔ firstStage r ≤ n) ∧
      (∀ e : Fin ((3^n)*(3^n)) ≃ Fin (3^n) × Fin (3^n),
        (sq ⊆ tube (gridPath e) r ↔ firstStage r ≤ n) ∧
        (volume (tube (gridPath e) r) = 1 ↔ firstStage r ≤ n))) ∧
    (∀ (l : List Box) (r : ℝ), volume (tube (pathBoxes l) r) =
      ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (lengthIn (l.map fun B => sectionEnds B r x) 0 1)) ∧
    (sq ⊆ tube ({((1/2,1/2):Pt)} : Set Pt) 2 ∧
      4 ≤ volume {z : Pt | ∃ p ∈ ({((1/2,1/2):Pt)} : Set Pt), d2 z p ≤ 2^2}) ∧
    (∀ (a b : ℝ) (m : ℤ) (q : ℕ), 0 < q → Function.Periodic (flight a b ((m:ℝ)/q)) (2*q)) ∧
    (∀ s ε : ℝ, Irrational s → 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
      ∀ a ∈ Icc (0:ℝ) 1, ∀ b : ℝ, sq ⊆ tube (trace a b s T) ε) ∧
    (∀ r T : ℝ, 0 ≤ r → r < 1 → ¬ sq ⊆ tube (trace 0 0 0 T) r) ∧
    (∀ k : ℕ, 0 < k → ∀ S : Starts, (∀ n, Measurable (S n)) → ∀ n : ℕ,
      volume {h : Hist n | ¬ sq ⊆ tube (draws S n h) (2/(k:ℝ))} ≤
        (k:ℝ≥0∞)^2*(1-ENNReal.ofReal (chance k))^n) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (S : Starts), (∀ n, Measurable (S n)) →
      ∀ obs : (n : ℕ) → Ω → Hist n, (∀ n, MeasurePreserving (obs n) μ volume) →
        ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → ∃ n, sq ⊆ tube (draws S n (obs n ω)) r) := by
  sorry

end
end OMA.S_mo_264642
