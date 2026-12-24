import Mathlib

/-!
# Distribution of Random Knots from Braids

Source: https://mathoverflow.net/questions/241616

Formalizes the random plat-closure knot distribution question of MathOverflow 241616:
for a fixed `n ≥ 2` and large fixed `l`, let `R_{2n, l}` be a uniform random braid word of
length `l` in the `4n - 2` Artin generators `{σ_1, ..., σ_{2n-1}, σ_1⁻¹, ..., σ_{2n-1}⁻¹}`
of `B_{2n}`, and let `R_{2n, l}^{pl}` be its plat closure up to planar isotopy and
Reidemeister moves.

Planar link diagrams are represented faithfully as closed Morse tangle diagrams (Turaev's
presentation of planar link diagrams modulo planar isotopy — snakes, far commutation, and
90-degree crossing rotations — together with Reidemeister moves R1, R2, R3). The statement
captures the OP's conjecture that for some fixed `n ≥ 2` and all sufficiently large `l`,
the distribution over knot equivalence classes is either uniform on each minimal-crossing
fiber or (even weakly) decreasing in minimal crossing number.
-/

namespace OMA.S_mo_241616

/-- Elementary horizontal slice of a planar Morse link diagram, mapping `a` strands at the top
to `b` strands at the bottom (moving top to bottom):
- `cup k i hi`: inserts a local minimum (new strand pair at positions `i, i + 1`).
- `cap k i hi`: closes adjacent strands `i, i + 1` with a local maximum.
- `cross pos k i hi`: crosses strands `i, i + 1` (`pos = true` means strand `i` passes over
  strand `i + 1`; `pos = false` means strand `i + 1` passes over strand `i`). -/
inductive Slice : ℕ → ℕ → Type
  | cup (k i : ℕ) (hi : i ≤ k) : Slice k (k + 2)
  | cap (k i : ℕ) (hi : i ≤ k) : Slice (k + 2) k
  | cross (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) : Slice k k

/-- A planar Morse tangle diagram from `a` top strands to `b` bottom strands. -/
inductive MorseTangle : ℕ → ℕ → Type
  | nil (k : ℕ) : MorseTangle k k
  | cons {a b c : ℕ} (s : Slice a b) (rest : MorseTangle b c) : MorseTangle a c

/-- Vertical composition (top-to-bottom concatenation) of Morse tangles. -/
def MorseTangle.append : ∀ {a b c : ℕ}, MorseTangle a b → MorseTangle b c → MorseTangle a c
  | _, _, _, .nil _, t => t
  | _, _, _, .cons s rest, t => .cons s (rest.append t)

/-- A closed planar link diagram (0 top strands, 0 bottom strands). -/
abbrev LinkDiagram := MorseTangle 0 0

/-- Crossing weight of a single elementary slice (`1` for a crossing, `0` for cup/cap). -/
def Slice.crossingWeight : ∀ {a b : ℕ}, Slice a b → ℕ
  | _, _, .cup _ _ _ => 0
  | _, _, .cap _ _ _ => 0
  | _, _, .cross _ _ _ _ => 1

/-- Number of crossings in a Morse tangle diagram. -/
def crossingCount : ∀ {a b : ℕ}, MorseTangle a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons s rest => s.crossingWeight + crossingCount rest

/-- Shift strand indices `≥ i` up by 2 when inserting a cup at `i`. -/
def shiftUp2 (i x : ℕ) : ℕ :=
  if x < i then x else x + 2

/-- Shift strand indices `≥ i` down by 2 when deleting a cap at `i`. -/
def shiftDown2 (i x : ℕ) : ℕ :=
  if x < i then x else x - 2

/-- Update the active-strand endpoint pairing when passing a cup at `i`. -/
def stepCup (i : ℕ) (p : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = i then i + 1
  else if x = i + 1 then i
  else shiftUp2 i (p (shiftDown2 i x))

/-- Update the active-strand endpoint pairing when passing a crossing at `i, i + 1`. -/
def stepSwap (i : ℕ) (p : ℕ → ℕ) (x : ℕ) : ℕ :=
  let sw (y : ℕ) : ℕ := if y = i then i + 1 else if y = i + 1 then i else y
  sw (p (sw x))

/-- Update the active-strand endpoint pairing and closed-component counter at a cap at `i`. -/
def stepCap (i : ℕ) (p : ℕ → ℕ) (c : ℕ) : (ℕ → ℕ) × ℕ :=
  if p i = i + 1 then
    (fun x => shiftDown2 i (p (shiftUp2 i x)), c + 1)
  else
    let a := p i
    let b := p (i + 1)
    (fun x =>
      let y := shiftUp2 i x
      shiftDown2 i (if y = a then b else if y = b then a else p y), c)

/-- Update strand pairing and closed-component counter across a single elementary slice. -/
def stepSlice : ∀ {a b : ℕ}, Slice a b → (ℕ → ℕ) → ℕ → (ℕ → ℕ) × ℕ
  | _, _, .cup _ i _, p, c => (stepCup i p, c)
  | _, _, .cap _ i _, p, c => stepCap i p c
  | _, _, .cross _ _ i _, p, c => (stepSwap i p, c)

/-- Trace strand endpoints through a Morse tangle, counting closed link components. -/
def traceComponents : ∀ {a b : ℕ}, MorseTangle a b → (ℕ → ℕ) → ℕ → (ℕ → ℕ) × ℕ
  | _, _, .nil _, p, c => (p, c)
  | _, _, .cons s rest, p, c =>
    let pc := stepSlice s p c
    traceComponents rest pc.1 pc.2

/-- Number of link components of a closed planar link diagram. -/
def componentCount (D : LinkDiagram) : ℕ :=
  (traceComponents D id 0).2

/-- A closed planar link diagram represents a knot iff it has exactly one component. -/
def IsKnot (D : LinkDiagram) : Prop :=
  componentCount D = 1

/-- Complete set of local planar-isotopy (Turaev) and Reidemeister (R1, R2, R3) moves on
Morse tangle diagrams. -/
inductive LocalStep : ∀ {a b : ℕ}, MorseTangle a b → MorseTangle a b → Prop
  | snakeL (k i : ℕ) (hi : i + 1 ≤ k) :
      LocalStep
        (.cons (.cup k i (Nat.le_of_succ_le hi)) (.cons (.cap k (i + 1) hi) (.nil k)))
        (.nil k)
  | snakeR (k i : ℕ) (hi : i + 1 ≤ k) :
      LocalStep
        (.cons (.cup k (i + 1) hi) (.cons (.cap k i (Nat.le_of_succ_le hi)) (.nil k)))
        (.nil k)
  | farCupCup (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) :
      LocalStep
        (.cons (.cup k i (Nat.le_trans hij hj))
          (.cons (.cup (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) (.nil (k + 4))))
        (.cons (.cup k j hj)
          (.cons (.cup (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)))
            (.nil (k + 4))))
  | farCapCap (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) :
      LocalStep
        (.cons (.cap (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
          (.cons (.cap k i (Nat.le_trans hij hj)) (.nil k)))
        (.cons (.cap (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)))
          (.cons (.cap k j hj) (.nil k)))
  | farCupCapL (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) :
      LocalStep
        (.cons (.cup (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)))
          (.cons (.cap (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) (.nil (k + 2))))
        (.cons (.cap k j hj) (.cons (.cup k i (Nat.le_trans hij hj)) (.nil (k + 2))))
  | farCupCapR (k i j : ℕ) (hji : j ≤ i) (hi : i ≤ k) :
      LocalStep
        (.cons (.cup (k + 2) (i + 2) (Nat.add_le_add_right hi 2))
          (.cons (.cap (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
            (.nil (k + 2))))
        (.cons (.cap k j (Nat.le_trans hji hi)) (.cons (.cup k i hi) (.nil (k + 2))))
  | farCupCrossL (pos : Bool) (k i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ k) :
      LocalStep
        (.cons (.cup k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
          (.cons (.cross pos (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) (.nil (k + 2))))
        (.cons (.cross pos k j hj)
          (.cons (.cup k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
            (.nil (k + 2))))
  | farCupCrossR (pos : Bool) (k i j : ℕ) (hji : j + 2 ≤ i) (hi : i ≤ k) :
      LocalStep
        (.cons (.cup k i hi)
          (.cons (.cross pos (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
            (.nil (k + 2))))
        (.cons (.cross pos k j (Nat.le_trans hji hi)) (.cons (.cup k i hi) (.nil (k + 2))))
  | farCapCrossL (pos : Bool) (k i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ k) :
      LocalStep
        (.cons (.cross pos (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
          (.cons (.cap k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) (.nil k)))
        (.cons (.cap k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
          (.cons (.cross pos k j hj) (.nil k)))
  | farCapCrossR (pos : Bool) (k i j : ℕ) (hji : j + 2 ≤ i) (hi : i ≤ k) :
      LocalStep
        (.cons (.cross pos (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
          (.cons (.cap k i hi) (.nil k)))
        (.cons (.cap k i hi) (.cons (.cross pos k j (Nat.le_trans hji hi)) (.nil k)))
  | farCrossCross (p₁ p₂ : Bool) (k i j : ℕ) (hij : i + 2 ≤ j) (hj : j + 2 ≤ k) :
      LocalStep
        (.cons (.cross p₁ k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
          (.cons (.cross p₂ k j hj) (.nil k)))
        (.cons (.cross p₂ k j hj)
          (.cons (.cross p₁ k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
            (.nil k)))
  | rotL (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) :
      LocalStep
        (.cons (.cup k i (Nat.le_trans (Nat.le_add_right i 2) hi))
          (.cons (.cross pos (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi)))
            (.cons (.cap k (i + 2) hi) (.nil k))))
        (.cons (.cross (!pos) k i hi) (.nil k))
  | rotR (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) :
      LocalStep
        (.cons (.cup k (i + 2) hi)
          (.cons (.cross pos (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi)))
            (.cons (.cap k i (Nat.le_trans (Nat.le_add_right i 2) hi)) (.nil k))))
        (.cons (.cross (!pos) k i hi) (.nil k))
  | r1Right (pos : Bool) (k i : ℕ) (hi : i + 1 ≤ k) :
      LocalStep
        (.cons (.cup k (i + 1) hi)
          (.cons (.cross pos (k + 2) i (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ (k + 1))))
            (.cons (.cap k (i + 1) hi) (.nil k))))
        (.nil k)
  | r1Left (pos : Bool) (k i : ℕ) (hi : i + 1 ≤ k) :
      LocalStep
        (.cons (.cup k i (Nat.le_of_succ_le hi))
          (.cons (.cross pos (k + 2) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi)))
            (.cons (.cap k i (Nat.le_of_succ_le hi)) (.nil k))))
        (.nil k)
  | r1Cup (pos : Bool) (k i : ℕ) (hi : i ≤ k) :
      LocalStep
        (.cons (.cup k i hi)
          (.cons (.cross pos (k + 2) i (Nat.add_le_add_right hi 2)) (.nil (k + 2))))
        (.cons (.cup k i hi) (.nil (k + 2)))
  | r1Cap (pos : Bool) (k i : ℕ) (hi : i ≤ k) :
      LocalStep
        (.cons (.cross pos (k + 2) i (Nat.add_le_add_right hi 2))
          (.cons (.cap k i hi) (.nil k)))
        (.cons (.cap k i hi) (.nil k))
  | r2 (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) :
      LocalStep
        (.cons (.cross pos k i hi) (.cons (.cross (!pos) k i hi) (.nil k)))
        (.nil k)
  | r3 (pos : Bool) (k i : ℕ) (hi : i + 3 ≤ k) :
      LocalStep
        (.cons (.cross pos k i (Nat.le_of_succ_le hi))
          (.cons (.cross pos k (i + 1) hi)
            (.cons (.cross pos k i (Nat.le_of_succ_le hi)) (.nil k))))
        (.cons (.cross pos k (i + 1) hi)
          (.cons (.cross pos k i (Nat.le_of_succ_le hi))
            (.cons (.cross pos k (i + 1) hi) (.nil k))))

/-- One local planar-isotopy or Reidemeister step applied anywhere inside a closed link diagram. -/
inductive RStep : LinkDiagram → LinkDiagram → Prop
  | mk {a b : ℕ} (pre : MorseTangle 0 a) {u v : MorseTangle a b} (suf : MorseTangle b 0)
      (h : LocalStep u v) :
      RStep (pre.append (u.append suf)) (pre.append (v.append suf))

/-- Equivalence of planar link diagrams under planar isotopy and Reidemeister moves. -/
def ReidemeisterEq : LinkDiagram → LinkDiagram → Prop :=
  Relation.EqvGen RStep

/-- Minimal crossing number of the link represented by `D`. -/
noncomputable def minCrossing (D : LinkDiagram) : ℕ :=
  sInf {m : ℕ | ∃ D' : LinkDiagram, ReidemeisterEq D D' ∧ crossingCount D' = m}

/-- Artin braid generators `{σ_1, ..., σ_{2n-1}, σ_1⁻¹, ..., σ_{2n-1}⁻¹}` of `B_{2n}`. -/
abbrev BraidGen (n : ℕ) := Fin (2 * n - 1) × Bool

/-- Top `n` disjoint plat cups connecting `(0, 1), (2, 3), ..., (2n - 2, 2n - 1)`. -/
def topCups : (n : ℕ) → MorseTangle 0 (2 * n)
  | 0 => .nil 0
  | n + 1 => (topCups n).append (.cons (.cup (2 * n) (2 * n) (le_refl _)) (.nil (2 * n + 2)))

/-- Bottom `n` disjoint plat caps connecting `(0, 1), (2, 3), ..., (2n - 2, 2n - 1)`. -/
def bottomCaps : (n : ℕ) → MorseTangle (2 * n) 0
  | 0 => .nil 0
  | n + 1 => .cons (.cap (2 * n) (2 * n) (le_refl _)) (bottomCaps n)

/-- Convert a braid word of length `l` in `B_{2(m+1)}` into a `2(m+1)`-strand Morse tangle. -/
def braidTangleSucc (m : ℕ) : ∀ (l : ℕ), (Fin l → BraidGen (m + 1)) →
    MorseTangle (2 * (m + 1)) (2 * (m + 1))
  | 0, _ => .nil (2 * (m + 1))
  | l + 1, w =>
    let g := w 0
    .cons
      (.cross g.2 (2 * (m + 1)) g.1.val (Nat.succ_le_of_lt (Nat.succ_lt_succ g.1.isLt)))
      (braidTangleSucc m l (fun i => w i.succ))

/-- Convert a braid word of length `l` in `B_{2n}` into a `2n`-strand Morse tangle. -/
def braidTangle : ∀ (n l : ℕ), (Fin l → BraidGen n) → MorseTangle (2 * n) (2 * n)
  | 0, _, _ => .nil 0
  | m + 1, l, w => braidTangleSucc m l w

/-- Plat closure of a braid word `w` of length `l` in `B_{2n}`. -/
def platClosure (n l : ℕ) (w : Fin l → BraidGen n) : LinkDiagram :=
  (topCups n).append ((braidTangle n l w).append (bottomCaps n))

/-- Number of braid words of length `l` in `B_{2n}` whose plat closure is Reidemeister-equivalent
to `K`. -/
noncomputable def platCount (n l : ℕ) (K : LinkDiagram) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun w : Fin l → BraidGen n => ReidemeisterEq (platClosure n l w) K)).card

/-- Probability that the plat closure `R_{2n, l}^{pl}` of a uniform random braid word of length
`l` in `B_{2n}` is Reidemeister-equivalent to `K`. -/
noncomputable def platProb (n l : ℕ) (K : LinkDiagram) : ℚ :=
  (platCount n l K : ℚ) / (Fintype.card (Fin l → BraidGen n) : ℚ)

/-- Conjecture from MO 241616: for some fixed `n ≥ 2` and all sufficiently large `l`, the
distribution of `R_{2n, l}^{pl}` over knot equivalence classes is either uniform over knots of
the same minimal crossing number or (even weakly) decreasing as minimal crossing number
increases. -/
theorem main :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ L₀ : ℕ, ∀ l : ℕ, L₀ ≤ l →
      (∀ K₁ K₂ : LinkDiagram, IsKnot K₁ → IsKnot K₂ →
        minCrossing K₁ = minCrossing K₂ → platProb n l K₁ = platProb n l K₂) ∨
      (∀ K₁ K₂ : LinkDiagram, IsKnot K₁ → IsKnot K₂ →
        minCrossing K₁ < minCrossing K₂ → platProb n l K₂ ≤ platProb n l K₁) := by
  sorry

end OMA.S_mo_241616
