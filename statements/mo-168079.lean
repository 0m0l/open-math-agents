import Mathlib

/-!
# Minimum polygon overlap for a translation of prescribed length

Source: https://mathoverflow.net/questions/168079
Credit: @sturdy4days

Use the standard vertical trapezoidal decomposition for a polygon. The
pieces may share boundaries. They need only be disjoint up to planar
null sets, and a vertical side may degenerate to a point. Thus triangles,
nonconvex polygons and polygons with holes are allowed. The parameters
n and m count trapezoids. No input conversion cost is asserted here.

Keep P fixed and translate Q by (x,y) with x²+y² = R². The formula
below uses only arithmetic, min, max and a parallel-slope test. The
objective is the ordinary planar Lebesgue measure of the intersection.
The signed sum of ramps computes it by integrating the length of each
vertical section. Each of the four endpoints and the height differences
at those endpoints depend affinely on the shift.

The rational circle chart misses only (-R,0), which is added separately.
Use every real root of each nonzero event numerator of degree at most
two. On each complementary interval the objective has the form
p(t)/(1+t²)² with p of degree at most four. Include the roots of its
derivative numerator after cancellation, and one sample per interval.
The sample covers constant intervals. Redundant candidates are harmless.

The theorem bounds the number of events and candidate directions, proves
that the prescribed lists exist, and guarantees that every least-score
candidate gives a minimum-area translation. The bound is on list size,
independently of how root finding or sorting is implemented.
-/

noncomputable section

namespace OMA.S_mo_168079

def MatchCell (S : Finset ℝ) (t u : ℝ) : Prop :=
  ∀ a ∈ S, (t < a ↔ u < a) ∧ (a < t ↔ a < u)

def PW (d : ℕ) (S : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∉ S, ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * d ∧
    ∀ u, MatchCell S t u → f u = p.eval u / (1 + u^2)^d

def shiftX (R t : ℝ) := R * (1 - t^2) / (1+t^2)
def shiftY (R t : ℝ) := R * (2 * t) / (1+t^2)

structure Trap where
  l : ℝ
  r : ℝ
  b : ℝ
  B : ℝ
  t : ℝ
  T : ℝ

def Trap.Valid (P : Trap) : Prop :=
  P.l ≤ P.r ∧ ∀ x ∈ Set.Icc P.l P.r, P.b * x + P.B ≤ P.t * x + P.T

def Trap.move (P : Trap) (x y : ℝ) : Trap :=
  ⟨P.l + x, P.r + x, P.b, P.B + y - P.b*x, P.t, P.T + y - P.t*x⟩

def left (P Q : Trap) := max P.l Q.l
def right (P Q : Trap) := max (left P Q) (min P.r Q.r)

def overlap (P Q : Trap) : ℝ :=
  ∫ x in left P Q..right P Q,
    max 0 (min (P.t*x+P.T) (Q.t*x+Q.T) - max (P.b*x+P.B) (Q.b*x+Q.B))

def ramp (L U p q : ℝ) : ℝ :=
  if p = 0 then (U - L) * max 0 q
  else ((max 0 (p*U+q))^2 - (max 0 (p*L+q))^2) / (2*p)

def formula (P Q : Trap) : ℝ :=
  let L := left P Q
  let U := right P Q
  ramp L U (P.t-Q.b) (P.T-Q.B) - ramp L U (P.t-Q.t) (P.T-Q.T) -
    ramp L U (P.b-Q.b) (P.B-Q.B) + ramp L U (P.b-Q.t) (P.B-Q.T)


def Trap.region (P : Trap) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Set.Icc P.l P.r ∧ z.2 ∈ Set.Icc (P.b*z.1+P.B) (P.t*z.1+P.T)}

/-- Input polygon in vertical trapezoid representation. Disjointness
up to planar null sets permits all edges to belong to the closed pieces. -/
structure Poly (n : ℕ) where
  piece : Fin n → Trap
  valid : ∀ i, (piece i).Valid
  disjoint : Pairwise fun i j => MeasureTheory.AEDisjoint MeasureTheory.volume
    (piece i).region (piece j).region

def Poly.region {n : ℕ} (P : Poly n) : Set (ℝ × ℝ) := ⋃ i, (P.piece i).region

def shared {n m : ℕ} (P : Poly n) (Q : Poly m) (x y : ℝ) : Set (ℝ × ℝ) :=
  P.region ∩ {z | (z.1 - x, z.2 - y) ∈ Q.region}

def score {n m : ℕ} (P : Poly n) (Q : Poly m) (x y : ℝ) : ℝ :=
  ∑ i, ∑ j, formula (P.piece i) ((Q.piece j).move x y)


/-- The horizontal sides of the two vertical strips. The first bit
selects the moving strip and the second selects its right endpoint. -/
abbrev Side := Bool × Bool

def side (P Q : Trap) (R : ℝ) (i : Side) (t : ℝ) : ℝ :=
  if i.1 then (if i.2 then Q.r else Q.l) + shiftX R t
  else if i.2 then P.r else P.l

/-- Differences of slopes and translated intercepts for each of
the four choices of one supporting line from each trapezoid. -/
def slope (P Q : Trap) (i : Side) :=
  (if i.1 then P.t else P.b) - (if i.2 then Q.t else Q.b)

def offset (P Q : Trap) (R : ℝ) (i : Side) (t : ℝ) :=
  (if i.1 then P.T else P.B) -
    ((if i.2 then Q.T else Q.B) + shiftY R t - (if i.2 then Q.t else Q.b) * shiftX R t)

/-- Event tests. Either two strip endpoints exchange order or a
height difference at one of these endpoints changes sign. -/
abbrev TestIdx := (Side × Side) ⊕ (Side × Side)

def testLine (P Q : Trap) (R : ℝ) : TestIdx → ℝ → ℝ
  | .inl (i,j), t => side P Q R i t - side P Q R j t
  | .inr (i,j), t => slope P Q i * side P Q R j t + offset P Q R i t


/-- Numerator after canceling one factor of `1 + t^2` in the quotient rule. -/
def critPoly (p : Polynomial ℝ) : Polynomial ℝ :=
  p.derivative + p.derivative * Polynomial.X ^ 2 - Polynomial.C 4 * (p * Polynomial.X)

/-- Omit the everywhere-critical case, where the arc value is constant. -/
noncomputable def critical (p : Polynomial ℝ) : Finset ℝ :=
  (critPoly p).roots.toFinset
/-- Open cells are indexed by the number of breakpoints to the left. -/
def cellRank (S : Finset ℝ) (t : ℝ) : ℕ := (S.filter (· < t)).card

/-- Keep all breakpoints. For each open cell add one sample and the real
roots of its critical polynomial, allowing redundant roots outside the cell.
Neither the sample rule nor the polynomial rule refers to extremal values. -/
def CandidateList (S : Finset ℝ) (F : ℝ → ℝ) (T : Finset ℝ) : Prop :=
  ∃ (I : Finset ℕ) (a : ℕ → ℝ) (p : ℕ → Polynomial ℝ),
    (∀ i, i ∈ I ↔ ∃ t ∉ S, cellRank S t = i) ∧
    (∀ i ∈ I, a i ∉ S ∧ cellRank S (a i) = i ∧ (p i).natDegree ≤ 4 ∧
      ∀ u, MatchCell S (a i) u → F u = (p i).eval u / (1 + u^2)^2) ∧
    T = S ∪ (I.biUnion fun i => insert (a i) (critical (p i)))

def dirs (R : ℝ) (T : Finset ℝ) : Finset (ℝ × ℝ) :=
  insert (-R, 0) (T.image (fun t => (shiftX R t, shiftY R t)))


/-- Events are precisely the isolated zeros of the affine tests along
the circle chart. Tests that vanish identically introduce no events. -/
def Events {n m : ℕ} (P : Poly n) (Q : Poly m) (R : ℝ) (S : Finset ℝ) : Prop :=
  ∀ t : ℝ, t ∈ S ↔ ∃ k : Fin n × Fin m × TestIdx,
    testLine (P.piece k.1) (Q.piece k.2.1) R k.2.2 t = 0 ∧
    ∃ u, testLine (P.piece k.1) (Q.piece k.2.1) R k.2.2 u ≠ 0

def along {n m : ℕ} (P : Poly n) (Q : Poly m) (R t : ℝ) :=
  score P Q (shiftX R t) (shiftY R t)

theorem main : ∀ {n m : ℕ} (P : Poly n) (Q : Poly m) (R : ℝ), 0 ≤ R →
    (∀ x y, MeasureTheory.volume (shared P Q x y) = ENNReal.ofReal (score P Q x y)) ∧
    (∃ S, Events P Q R S) ∧
    ∀ S, Events P Q R S →
      S.card ≤ 64*n*m ∧ PW 2 S (along P Q R) ∧
      (∃ T, CandidateList S (along P Q R) T) ∧
      ∀ T, CandidateList S (along P Q R) T →
        (dirs R T).card ≤ 384*n*m + 6 ∧
        (∀ z ∈ dirs R T, z.1^2 + z.2^2 = R^2) ∧
        (∃ z ∈ dirs R T, ∀ w ∈ dirs R T, score P Q z.1 z.2 ≤ score P Q w.1 w.2) ∧
        ∀ z ∈ dirs R T, (∀ w ∈ dirs R T, score P Q z.1 z.2 ≤ score P Q w.1 w.2) →
          ∀ x y : ℝ, x^2 + y^2 = R^2 →
            MeasureTheory.volume (shared P Q z.1 z.2) ≤ MeasureTheory.volume (shared P Q x y) := by
  sorry

end OMA.S_mo_168079

end
