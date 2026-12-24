import Mathlib

/-!
# Complexity of the minimum dilation triangulation

Source: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2025.48
(also https://jocg.org/index.php/jocg/article/download/5783/4087/18910)
Credit: @sbkoth

We formalize the decision version of the minimum dilation triangulation problem:
given a finite planar point set `S` with rational coordinates and a rational threshold `δ`,
does `S` admit a triangulation whose dilation (maximum over distinct pairs of graph shortest-path
length divided by Euclidean distance) is at most `δ`?

Definitions:
- `toR2 p := ((p.1 : ℝ), (p.2 : ℝ))` embeds rational points into `ℝ × ℝ`.
- `ValidPoints S` requires distinct points, at least 3 points, and non-collinearity.
- `IsPSLG S G` defines a plane straight-line graph on `S` (even allowing collinear triples):
  no point of `S` lies on the open segment of any edge, and distinct edges have disjoint open
  segments.
- `IsTriangulation S G` defines a triangulation as an edge-maximal PSLG on `S` (equivalent to
  a triangulation of `conv(S)` for every finite non-collinear point set).
- `walkLen S w` is the sum of Euclidean edge lengths along a walk `w`.
- `HasDilationLe S G δ` asserts that every pair of distinct vertices is joined by a walk of
  length at most `δ * euclid i j` (for finite connected graphs, equivalent to graph dilation ≤ `δ`).
- Prefix-free binary encodings into `List Bool` measure true bit-size (not unary magnitude).
- `InP` and `NPHard` use Mathlib's `Turing.TM2ComputableInPolyTime`.
-/

namespace OMA.S_e_mdt_complexity

/-- A point in the plane with rational coordinates. -/
abbrev RatPt : Type := ℚ × ℚ

/-- Embedding of a rational point into `ℝ × ℝ`. -/
def toR2 (p : RatPt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Euclidean distance between two rational points. -/
noncomputable def euclid (a b : RatPt) : ℝ :=
  Real.sqrt (((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2)

/-- A valid finite planar point set: pairwise distinct, at least 3 points, and not all
collinear. -/
def ValidPoints (S : List RatPt) : Prop :=
  S.Nodup ∧ 3 ≤ S.length ∧ ¬ Collinear ℝ (Set.range (fun i : Fin S.length => toR2 (S.get i)))

/-- A plane straight-line graph (PSLG) on `S`: no vertex lies on the open segment of any edge,
and distinct edges have disjoint open segments. -/
def IsPSLG (S : List RatPt) (G : SimpleGraph (Fin S.length)) : Prop :=
  (∀ i j k : Fin S.length, G.Adj i j → k ≠ i → k ≠ j →
    toR2 (S.get k) ∉ openSegment ℝ (toR2 (S.get i)) (toR2 (S.get j))) ∧
  (∀ i j u v : Fin S.length, G.Adj i j → G.Adj u v → s(i, j) ≠ s(u, v) →
    Disjoint (openSegment ℝ (toR2 (S.get i)) (toR2 (S.get j)))
             (openSegment ℝ (toR2 (S.get u)) (toR2 (S.get v))))

/-- A triangulation of `S` is an edge-maximal plane straight-line graph on `S`. -/
def IsTriangulation (S : List RatPt) (G : SimpleGraph (Fin S.length)) : Prop :=
  IsPSLG S G ∧
  ∀ i j : Fin S.length, i ≠ j → ¬ G.Adj i j →
    ¬ IsPSLG S (G ⊔ SimpleGraph.fromEdgeSet {s(i, j)})

/-- Euclidean length of a walk in a graph on `S`. -/
noncomputable def walkLen {S : List RatPt} {G : SimpleGraph (Fin S.length)} :
    ∀ {u v : Fin S.length}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ rest => euclid (S.get u) (S.get v) + walkLen rest

/-- `G` has geometric dilation at most `δ` on `S`. -/
def HasDilationLe (S : List RatPt) (G : SimpleGraph (Fin S.length)) (δ : ℚ) : Prop :=
  ∀ i j : Fin S.length, i ≠ j →
    ∃ w : G.Walk i j, walkLen w ≤ (δ : ℝ) * euclid (S.get i) (S.get j)

/-- Decision problem: does `S` admit a triangulation with dilation at most `δ`? -/
def MDTDec (p : List RatPt × ℚ) : Prop :=
  ValidPoints p.1 ∧
  ∃ G : SimpleGraph (Fin p.1.length), IsTriangulation p.1 G ∧ HasDilationLe p.1 G p.2

/-- Prefix-free self-delimiting framing of a bitstring. -/
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  frame ((Nat.digits 2 n).map (fun d => d == 1))

/-- Prefix-free binary encoding of an integer. -/
def encInt (z : ℤ) : List Bool :=
  decide (0 ≤ z) :: encNat z.natAbs

/-- Prefix-free binary encoding of a rational number. -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Prefix-free binary encoding of a rational planar point. -/
def encPt (p : RatPt) : List Bool :=
  encRat p.1 ++ encRat p.2

/-- Prefix-free encoding of a list given a prefix-free element encoding. -/
def encList {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (fun x => true :: e x) ++ [false]

/-- Binary encoding of an MDT decision instance `(S, δ)`. -/
def encInstance (p : List RatPt × ℚ) : List Bool :=
  encList encPt p.1 ++ encRat p.2

/-- Binary encoding of a pair of bitstrings. -/
def encPair (p : List Bool × List Bool) : List Bool :=
  frame p.1 ++ p.2

/-- Binary encoding of a Boolean value. -/
def encBool (b : Bool) : List Bool := [b]

/-- The minimum dilation triangulation decision problem is solvable in polynomial time. -/
def InP : Prop :=
  ∃ f : List RatPt × ℚ → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encInstance encBool f) ∧
    ∀ p : List RatPt × ℚ, ValidPoints p.1 → (f p = true ↔ MDTDec p)

/-- A binary language lies in NP if it has a polynomial-time TM2 verifier with a polynomially
bounded binary witness. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

/-- The minimum dilation triangulation decision problem is NP-hard under polynomial-time
many-one (Karp) reductions. -/
def NPHard : Prop :=
  ∀ L : List Bool → Prop, InNP L →
    ∃ f : List Bool → List RatPt × ℚ,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encInstance f) ∧
      ∀ x : List Bool, ValidPoints (f x).1 ∧ (L x ↔ MDTDec (f x))

/-- Open problem: deciding whether a rational planar point set has a triangulation of dilation
at most `δ` is either in P or NP-hard. -/
theorem main : InP ∨ NPHard := by
  sorry

end OMA.S_e_mdt_complexity
