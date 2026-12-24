import Mathlib

/-!
# A variant to the Cerf-Stasiak formula (Thurston variant)

Source: https://mathoverflow.net/questions/509245

Hauke Reddmann asks about an arrow-free variant of Thurston's form of the Cerf-Stasiak formula
$S = T + \frac{3}{7} B$ (in integer units, $S = 7T + 3B$) for rational knots and links, where:
- $T$ is Tait's writhe (the sum of signed crossings under an orientation of the link),
- $B$ is the checkerboard region difference (white minus black regions),
- $M$ is the self-linking writhe (the sum of signed self-crossings, counting mixed crossings as $0$),
- $R$ and $L$ are the numbers of right and left steps along the Stern-Brocot path defining the
  rational 4-tangle via Conway's continued fraction.

We prove the identity $S - 7M = 3(R - L)$ for all rational knots and links built from a finite
path $w \in \{L, R\}^*$, in both forms:
1. For every component orientation $\sigma$, the exact correction is given by the mixed crossings:
   $$S(w, \sigma) - 7 M(w) = 3 (R(w) - L(w)) + 7 L_{\mathrm{mix}}(w, \sigma).$$
2. Averaging over all component orientations cancels the mixed crossing terms, yielding
   $$\bar{S}(w) - 7 M(w) = 3 (R(w) - L(w)).$$
   In particular, for knots (one component), there are no mixed crossings and the identity holds
   directly for every orientation.

Formalization notes:
* A finite word `w : List Step` builds a 4-tangle on boundary ports `{TL, TR, BL, BR}` starting
  from the horizontal 0-tangle (`TL ↔ TR`, `BL ↔ BR`): `Step.R` twists the right pair `(TR, BR)`
  and `Step.L` twists the bottom pair `(BL, BR)`. The diagram is closed by the denominator closure
  (`TL ↔ BL`, `TR ↔ BR`).
* Each port tracks the open arc id (`Bool`) ending there and its canonical exit sign (`±1`).
  Each twist adds a crossing record recording its kind (`L`/`R`), the two arc ids, and the relative
  sign `da * db`.
* The two uniform smoothings (A-smoothing / white: cap `(TR, BR)` at `R`, pass straight at `L`;
  B-smoothing / black: cap `(BL, BR)` at `L`, pass straight at `R`) satisfy
  `whiteRegions w = countR w + 1` and `blackRegions w = countL w + 1`, so
  `checkerboardDiff w = countR w - countL w`. (Starting from the 2-crossing seed adds 1 to each
  region count and leaves the difference `R - L` unchanged.)
* Under denominator closure, the two arcs either merge into a single component (a knot, where all
  crossings are self-crossings and relative arc orientation is fixed by the closing edge `TL—BL`)
  or close separately into two components (a 2-component link, where self-crossings have `arc1 = arc2`
  and mixed crossings have `arc1 ≠ arc2`).
-/

namespace OMA.S_mo_509245

/-- A step in the Stern-Brocot path defining a rational 4-tangle. -/
inductive Step
  | L
  | R
  deriving DecidableEq, Repr

/-- The four boundary ports of a 4-tangle. -/
inductive Port
  | TL
  | TR
  | BL
  | BR
  deriving DecidableEq, Repr

/-- The three perfect matchings of the four boundary ports. -/
inductive Matching
  | horiz -- TL ↔ TR and BL ↔ BR
  | vert  -- TL ↔ BL and TR ↔ BR
  | diag  -- TL ↔ BR and TR ↔ BL
  deriving DecidableEq, Repr

/-- A crossing created by a twist step in the 4-tangle construction. -/
structure Crossing where
  kind    : Step
  arc1    : Bool
  arc2    : Bool
  relSign : ℤ
  deriving DecidableEq, Repr

/-- State of the 4-tangle: each port carries `(arcId, exitDir)` and `crossings` records all twists. -/
structure TangleState where
  ports     : Port → Bool × ℤ
  crossings : List Crossing

/-- The horizontal 0-tangle: arc `false` runs `TL → TR`, arc `true` runs `BL → BR`. -/
def initTangle : TangleState where
  ports
    | .TL => (false, -1)
    | .TR => (false, 1)
    | .BL => (true, -1)
    | .BR => (true, 1)
  crossings := []

/-- Apply one elementary twist step: `R` twists `(TR, BR)`, `L` twists `(BL, BR)`. -/
def applyStep (st : TangleState) : Step → TangleState
  | .R =>
    let p1 := st.ports .TR
    let p2 := st.ports .BR
    let c : Crossing := { kind := .R, arc1 := p1.1, arc2 := p2.1, relSign := p1.2 * p2.2 }
    { ports := fun
        | .TR => p2
        | .BR => p1
        | q   => st.ports q
      crossings := c :: st.crossings }
  | .L =>
    let p1 := st.ports .BL
    let p2 := st.ports .BR
    let c : Crossing := { kind := .L, arc1 := p1.1, arc2 := p2.1, relSign := p1.2 * p2.2 }
    { ports := fun
        | .BL => p2
        | .BR => p1
        | q   => st.ports q
      crossings := c :: st.crossings }

/-- Build the rational 4-tangle diagram from a Stern-Brocot path `w`. -/
def buildTangle (w : List Step) : TangleState :=
  w.foldl applyStep initTangle

/-- Number of right steps in the path. -/
def countR (w : List Step) : ℕ := w.count .R

/-- Number of left steps in the path. -/
def countL (w : List Step) : ℕ := w.count .L

/-- One step of the white (A-) smoothing: cap/cup `(TR, BR)` at `R`, pass straight at `L`. -/
def whiteStep (s : Matching × ℕ) : Step → Matching × ℕ
  | .R =>
    match s.1 with
    | .horiz => (.vert, s.2)
    | .vert  => (.vert, s.2 + 1)
    | .diag  => (.horiz, s.2)
  | .L => s

/-- One step of the black (B-) smoothing: cap/cup `(BL, BR)` at `L`, pass straight at `R`. -/
def blackStep (s : Matching × ℕ) : Step → Matching × ℕ
  | .L =>
    match s.1 with
    | .horiz => (.horiz, s.2 + 1)
    | .vert  => (.horiz, s.2)
    | .diag  => (.vert, s.2)
  | .R => s

/-- Number of circles added when closing a 4-tangle matching by denominator closure (`TL↔BL, TR↔BR`). -/
def closeCircles (m : Matching) (closed : ℕ) : ℕ :=
  match m with
  | .vert  => closed + 2
  | .horiz => closed + 1
  | .diag  => closed + 1

/-- Number of white checkerboard regions (circles in the uniform white smoothing). -/
def whiteRegions (w : List Step) : ℕ :=
  let s := w.foldl whiteStep (.horiz, 0)
  closeCircles s.1 s.2

/-- Number of black checkerboard regions (circles in the uniform black smoothing). -/
def blackRegions (w : List Step) : ℕ :=
  let s := w.foldl blackStep (.horiz, 0)
  closeCircles s.1 s.2

/-- Checkerboard region difference `B = W - B_black`. -/
def checkerboardDiff (w : List Step) : ℤ :=
  (whiteRegions w : ℤ) - (blackRegions w : ℤ)

/-- Whether denominator closure yields a 2-component link (rather than a 1-component knot). -/
def isTwoComp (st : TangleState) : Bool :=
  (st.ports .TL).1 == (st.ports .BL).1

/-- Relative orientation of arc `true` with respect to arc `false` when the two arcs merge into a knot. -/
def knotRelOrient (st : TangleState) : ℤ :=
  -((st.ports .TL).2 * (st.ports .BL).2)

/-- Oriented sign of a crossing under component orientation assignment `σ : Bool → ℤ`. -/
def crossingSign (st : TangleState) (σ : Bool → ℤ) (c : Crossing) : ℤ :=
  if isTwoComp st then
    c.relSign * σ c.arc1 * σ c.arc2
  else
    c.relSign * (if c.arc1 = c.arc2 then 1 else knotRelOrient st)

/-- Whether a crossing is a self-crossing (both strands lie on the same component of the closure). -/
def isSelfCrossing (st : TangleState) (c : Crossing) : Bool :=
  !isTwoComp st || (c.arc1 == c.arc2)

/-- Tait's writhe: sum of oriented signs over all crossings. -/
def taitWrithe (w : List Step) (σ : Bool → ℤ) : ℤ :=
  let st := buildTangle w
  (st.crossings.map (crossingSign st σ)).sum

/-- Self-linking writhe `M`: sum of signs over self-crossings (mixed crossings count as `0`). -/
def selfWrithe (w : List Step) : ℤ :=
  let st := buildTangle w
  ((st.crossings.filter (isSelfCrossing st)).map (crossingSign st (fun _ => 1))).sum

/-- Mixed writhe: sum of oriented signs over mixed crossings (equals twice the linking number). -/
def mixedWrithe (w : List Step) (σ : Bool → ℤ) : ℤ :=
  let st := buildTangle w
  ((st.crossings.filter (fun c => !isSelfCrossing st c)).map (crossingSign st σ)).sum

/-- Cleared-denominator Cerf-Stasiak-Thurston value `S = 7T + 3B`. -/
def stasiakValue (w : List Step) (σ : Bool → ℤ) : ℤ :=
  7 * taitWrithe w σ + 3 * checkerboardDiff w

/-- Mean Stasiak value over all four orientation assignments `(σ false, σ true) ∈ {±1}²`. -/
def meanStasiak (w : List Step) : ℚ :=
  ((stasiakValue w (fun _ => 1) : ℚ) +
   (stasiakValue w (fun b => if b then -1 else 1) : ℚ) +
   (stasiakValue w (fun b => if b then 1 else -1) : ℚ) +
   (stasiakValue w (fun _ => -1) : ℚ)) / 4

/--
For every rational knot or link built from a Stern-Brocot path `w : List Step`:
1. The two uniform smoothings yield `countR w + 1` white and `countL w + 1` black regions.
2. For every component orientation `σ` taking values in `{1, -1}`, the exact identity
   `S(w, σ) - 7M(w) = 3(R(w) - L(w)) + 7·mixedWrithe(w, σ)` holds.
3. Averaging over all component orientations cancels the mixed crossing terms, yielding
   `meanStasiak w - 7M(w) = 3(R(w) - L(w))`.
-/
theorem main :
    ∀ w : List Step,
      (whiteRegions w = countR w + 1 ∧ blackRegions w = countL w + 1) ∧
      (∀ σ : Bool → ℤ, (∀ b, σ b = 1 ∨ σ b = -1) →
        stasiakValue w σ - 7 * selfWrithe w =
          3 * ((countR w : ℤ) - (countL w : ℤ)) + 7 * mixedWrithe w σ) ∧
      meanStasiak w - 7 * (selfWrithe w : ℚ) =
        3 * ((countR w : ℤ) - (countL w : ℤ)) := by
  sorry

end OMA.S_mo_509245
