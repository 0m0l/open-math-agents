import Mathlib.Init

/-!
# Minimal Model (Resolution) for the Colored Operad of Integral Rectangle Dissections

Formalization of MathOverflow problem `mo-218028`:
Given the set `C` of axis-aligned rectangles of integral dimensions as colors, the colored
operad `P` (over any base ring `k`) has `P(R; R_1, ..., R_n) = k` if `R` is the disjoint
union of `R_1, ..., R_n` (a rectangle dissection), and `0` otherwise.

We formalize:
1. The exact colored operad `P` of integral rectangle dissections (`Rect`, `IsDissection`,
   operadic partial composition `substAt`), together with its colored operad axioms
   (unitality, closure, sequential and parallel associativity, and symmetric equivariance).
2. The exact coarsening criterion characterizing operadically decomposable vs. indecomposable
   dissections of `P`.
3. The explicit Stasheff `A_infinity` minimal model on the 1D horizontal-strip sub-operad
   `P_horiz ⊆ P`, proving `d^2 = 0` in all arities `n ≥ 2` with the exact Koszul-graded
   Stasheff sign convention, minimality, and `H_0 ≅ As`.
4. The two fundamental 2D obstructions showing why the 1D quadratic binary minimal model
   does not extend to `P`:
   - **Non-binary generation (arity 5)**: the 5-rectangle pinwheel dissection `pinwheel5`
     of `[0,3] × [0,3]` is completely indecomposable, so every reduced operad model whose
     degree-0 trees generate `P` requires a degree-0 generator in arity 5.
   - **Non-quadraticity (arity 4)**: on the `2 × 2` grid `[0,2] × [0,2]`, the two distinct
     weight-3 binary dissection trees `gridHV` and `gridVH` evaluate to the same dissection
     (up to permutation) yet lie in disjoint connected components under all quadratic
     (arity-3) binary-tree rewrites, forcing a non-quadratic degree-1 syzygy in arity 4.
-/

namespace OMA.S_mo_218028

/-- An axis-aligned rectangle `[x0, x1] × [y0, y1]` with positive integer dimensions. -/
structure Rect where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  hx : x0 < x1
  hy : y0 < y1
  deriving DecidableEq

/-- Unit-cell membership `(x, y) ∈ [x0, x1) × [y0, y1)`. -/
def Rect.contains (R : Rect) (x y : Nat) : Prop :=
  R.x0 ≤ x ∧ x < R.x1 ∧ R.y0 ≤ y ∧ y < R.y1

/-- `Rs` is a valid rectangle dissection of `R` (the non-zero operations of the colored
operad `P`): every tile lies inside `R`, and every unit cell of `R` lies in a unique tile. -/
def IsDissection (R : Rect) (Rs : List Rect) : Prop :=
  (∀ S ∈ Rs, ∀ x y, S.contains x y → R.contains x y) ∧
  (∀ x y, R.contains x y →
    ∃ i : Fin Rs.length,
      (Rs.get i).contains x y ∧
      ∀ j : Fin Rs.length, (Rs.get j).contains x y → j = i)

/-- Operadic partial composition `Rs ∘_i Ts`: replaces the `i`-th input color of `Rs`
by the list of input colors `Ts`. -/
def substAt (Rs : List Rect) (i : Nat) (Ts : List Rect) : List Rect :=
  Rs.take i ++ Ts ++ Rs.drop (i + 1)

/-- A dissection `(R, Rs)` is operadically decomposable in `P` if it arises (up to
permutation of inputs) as a non-trivial partial composition `Ps ∘_i Ts` of valid
dissections with `2 ≤ Ps.length` and `2 ≤ Ts.length`. -/
def IsDecomposable (R : Rect) (Rs : List Rect) : Prop :=
  ∃ (Ps Ts : List Rect) (i : Nat) (hi : i < Ps.length),
    2 ≤ Ps.length ∧ 2 ≤ Ts.length ∧
    IsDissection R Ps ∧
    IsDissection (Ps.get ⟨i, hi⟩) Ts ∧
    List.Perm (substAt Ps i Ts) Rs

/-- A dissection `(R, Rs)` admits a proper rectangular coarsening if some proper subset
`Ts` of `Rs` with `2 ≤ Ts.length` and non-empty complement `Us` tiles a rectangle `S`. -/
def HasProperCoarsening (R : Rect) (Rs : List Rect) : Prop :=
  ∃ (S : Rect) (Ts Us : List Rect),
    2 ≤ Ts.length ∧ 1 ≤ Us.length ∧
    List.Perm (Ts ++ Us) Rs ∧
    IsDissection S Ts ∧
    IsDissection R (S :: Us)

/-- Construct a horizontal strip `[x0, x0 + w] × [y0, y0 + h]`. -/
def mkStrip (x0 y0 w h : Nat) (hw : 0 < w) (hh : 0 < h) : Rect :=
  ⟨x0, x0 + w, y0, y0 + h, Nat.lt_add_of_pos_right hw, Nat.lt_add_of_pos_right hh⟩

/-- Sum of a list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | w :: ws => w + natSum ws

/-- Consecutive horizontal strips of widths `ws` starting at `(x0, y0)` with fixed height `h`. -/
def horizStrips (x0 y0 h : Nat) (hh : 0 < h) :
    (ws : List Nat) → (∀ w ∈ ws, 0 < w) → List Rect
  | [], _ => []
  | w :: ws, hw =>
    mkStrip x0 y0 w h (hw w (List.Mem.head _)) hh ::
      horizStrips (x0 + w) y0 h hh ws (fun u hu => hw u (List.Mem.tail _ hu))

/-- Stasheff sign `(-1)^(i * (q - 1) + p)` for the differential `d(μ_n)` in the `A_infinity`
minimal model of `As`. -/
def stasheffSign (p q i : Nat) : Int :=
  if (i * (q - 1) + p) % 2 = 0 then 1 else -1

/-- Weight-2 operadic tree `μ_p ∘_i μ_q` in the free operad `F(E_1D)`. -/
structure W2Tree where
  p : Nat
  q : Nat
  i : Nat
  hp : 2 ≤ p
  hq : 2 ≤ q
  hi : i < p
  deriving DecidableEq

/-- Canonical weight-3 operadic trees in the free graded operad `F(E_1D)`:
- `seq r s t a b` represents `(μ_r ∘_a μ_s) ∘_{a+b} μ_t = μ_r ∘_a (μ_s ∘_b μ_t)`;
- `par r s t a b` (with `a < b`) represents
  `(μ_r ∘_a μ_s) ∘_{b+s-1} μ_t = (-1)^((s-2)(t-2)) (μ_r ∘_b μ_t) ∘_a μ_s`. -/
inductive W3Tree where
  | seq (r s t a b : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t)
      (ha : a < r) (hb : b < s) : W3Tree
  | par (r s t a b : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t)
      (ha : a < b) (hb : b < r) : W3Tree
  deriving DecidableEq

/-- Coefficient of the weight-2 tree `t` in `d(μ_n)`. -/
def dMu (n : Nat) (t : W2Tree) : Int :=
  if t.p + t.q = n + 1 then stasheffSign t.p t.q t.i else 0

/-- Coefficient of the canonical weight-3 tree `u` in `d(t)` using the graded Leibniz rule
`d(μ_p ∘_i μ_q) = d(μ_p) ∘_i μ_q + (-1)^(p-2) μ_p ∘_i d(μ_q)` and Koszul parallel sign
`(-1)^((s-2)(t'-2))`. -/
def dW2 (t : W2Tree) (u : W3Tree) : Int :=
  match u with
  | W3Tree.seq r s t' a b _ _ _ _ _ =>
    (if t.p = r + s - 1 ∧ t.q = t' ∧ t.i = a + b then stasheffSign r s a else 0) +
    (if t.p = r ∧ t.q = s + t' - 1 ∧ t.i = a then
      (if (r - 2) % 2 = 0 then 1 else -1) * stasheffSign s t' b else 0)
  | W3Tree.par r s t' a b _ _ _ _ _ =>
    (if t.p = r + s - 1 ∧ t.q = t' ∧ t.i = b + s - 1 then stasheffSign r s a else 0) +
    (if t.p = r + t' - 1 ∧ t.q = s ∧ t.i = a then
      (if ((s - 2) * (t' - 2)) % 2 = 0 then 1 else -1) * stasheffSign r t' b else 0)

/-- Helper to enumerate all `i < p` for fixed `(p, q)`. -/
def enumW2ForPQ (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (k : Nat) → k ≤ p → List W2Tree
  | 0, _ => []
  | k + 1, hk =>
    ⟨p, q, k, hp, hq, hk⟩ :: enumW2ForPQ p q hp hq k (Nat.le_of_lt hk)

/-- Helper to enumerate all `(p, q)` with `p + q = n + 1`, `2 ≤ p`, `2 ≤ q`. -/
def enumW2Aux (n : Nat) : (k : Nat) → List W2Tree
  | 0 => []
  | k + 1 =>
    let p := k + 2
    let rest := enumW2Aux n k
    if h : p + 2 ≤ n + 1 then
      let q := n + 1 - p
      enumW2ForPQ p q (Nat.le_add_left 2 k) (by omega) p (Nat.le_refl p) ++ rest
    else
      rest

/-- Complete list of all weight-2 trees of total arity `n`. -/
def allW2Trees (n : Nat) : List W2Tree :=
  enumW2Aux n n

/-- Sum of a list of integers. -/
def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

/-- Coefficient of a canonical weight-3 tree `u` in `d(d(μ_n))`. -/
def dSquaredCoeff (n : Nat) (u : W3Tree) : Int :=
  intSum ((allW2Trees n).map (fun t => dMu n t * dW2 t u))

/-- The `3 × 3` square `[0, 3] × [0, 3]`. -/
def square3x3 : Rect := ⟨0, 3, 0, 3, by omega, by omega⟩

/-- The 5-rectangle pinwheel dissection `Π_5` of `[0, 3] × [0, 3]`:
four `2 × 1` / `1 × 2` rectangles surrounding a central `1 × 1` square. -/
def pinwheel5 : List Rect :=
  [ ⟨0, 2, 0, 1, by omega, by omega⟩,
    ⟨2, 3, 0, 2, by omega, by omega⟩,
    ⟨1, 3, 2, 3, by omega, by omega⟩,
    ⟨0, 1, 1, 3, by omega, by omega⟩,
    ⟨1, 2, 1, 2, by omega, by omega⟩ ]

mutual
  /-- A reduced colored operad tree over a collection `Gen` of generators of arity `≥ 2`. -/
  inductive OpTree (Gen : Rect → List Rect → Type) : Rect → Type
    | leaf (c : Rect) : OpTree Gen c
    | node {c : Rect} {cs : List Rect} (g : Gen c cs) (hge : 2 ≤ cs.length)
        (ch : OpTreeList Gen cs) : OpTree Gen c

  /-- Typed list of child subtrees matching the input colors `cs` of a generator. -/
  inductive OpTreeList (Gen : Rect → List Rect → Type) : List Rect → Type
    | nil : OpTreeList Gen []
    | cons {c : Rect} {cs : List Rect} :
        OpTree Gen c → OpTreeList Gen cs → OpTreeList Gen (c :: cs)
end

mutual
  /-- Leaf colors of a reduced colored operad tree. -/
  def OpTree.leaves {Gen : Rect → List Rect → Type} : {c : Rect} → OpTree Gen c → List Rect
    | c, OpTree.leaf _ => [c]
    | _, OpTree.node _ _ ch => OpTreeList.leaves ch

  /-- Concatenated leaf colors of a list of child subtrees. -/
  def OpTreeList.leaves {Gen : Rect → List Rect → Type} :
      {cs : List Rect} → OpTreeList Gen cs → List Rect
    | _, OpTreeList.nil => []
    | _, OpTreeList.cons t ts => OpTree.leaves t ++ OpTreeList.leaves ts
end

/-- The `2 × 2` square `[0, 2] × [0, 2]`. -/
def square2x2 : Rect := ⟨0, 2, 0, 2, by omega, by omega⟩

/-- The four `1 × 1` unit squares tiling `[0, 2] × [0, 2]`. -/
def grid4 : List Rect :=
  [ ⟨0, 1, 0, 1, by omega, by omega⟩,
    ⟨0, 1, 1, 2, by omega, by omega⟩,
    ⟨1, 2, 0, 1, by omega, by omega⟩,
    ⟨1, 2, 1, 2, by omega, by omega⟩ ]

/-- A binary dissection tree whose internal nodes are binary (arity-2) cuts in `P`. -/
inductive BinTree : Rect → Type
  | leaf (c : Rect) : BinTree c
  | bin {c c1 c2 : Rect} (hd : IsDissection c [c1, c2])
      (t1 : BinTree c1) (t2 : BinTree c2) : BinTree c

/-- Leaf rectangles of a binary dissection tree. -/
def BinTree.leaves : {c : Rect} → BinTree c → List Rect
  | c, BinTree.leaf _ => [c]
  | _, BinTree.bin _ t1 t2 => t1.leaves ++ t2.leaves

/-- One quadratic (arity-3) or symmetric (arity-2) rewrite step on binary dissection trees:
child swap, left/right associativity on a 2-node (3-leaf) subtree, and congruence. -/
inductive QuadStep : {c : Rect} → BinTree c → BinTree c → Prop
  | swap {c c1 c2 : Rect} {hd : IsDissection c [c1, c2]} {hd' : IsDissection c [c2, c1]}
      (t1 : BinTree c1) (t2 : BinTree c2) :
      QuadStep (BinTree.bin hd t1 t2) (BinTree.bin hd' t2 t1)
  | assocL {c c1 c2 a b c2' : Rect}
      {hd : IsDissection c [c1, c2]} {hd1 : IsDissection c1 [a, b]}
      {hd' : IsDissection c [a, c2']} {hd2 : IsDissection c2' [b, c2]}
      (ta : BinTree a) (tb : BinTree b) (tc : BinTree c2) :
      QuadStep (BinTree.bin hd (BinTree.bin hd1 ta tb) tc)
        (BinTree.bin hd' ta (BinTree.bin hd2 tb tc))
  | assocR {c c1 c2 b d c1' : Rect}
      {hd : IsDissection c [c1, c2]} {hd2 : IsDissection c2 [b, d]}
      {hd' : IsDissection c [c1', d]} {hd1 : IsDissection c1' [c1, b]}
      (ta : BinTree c1) (tb : BinTree b) (td : BinTree d) :
      QuadStep (BinTree.bin hd ta (BinTree.bin hd2 tb td))
        (BinTree.bin hd' (BinTree.bin hd1 ta tb) td)
  | congrL {c c1 c2 : Rect} {hd : IsDissection c [c1, c2]}
      {t1 t1' : BinTree c1} (h : QuadStep t1 t1') (t2 : BinTree c2) :
      QuadStep (BinTree.bin hd t1 t2) (BinTree.bin hd t1' t2)
  | congrR {c c1 c2 : Rect} {hd : IsDissection c [c1, c2]}
      (t1 : BinTree c1) {t2 t2' : BinTree c2} (h : QuadStep t2 t2') :
      QuadStep (BinTree.bin hd t1 t2) (BinTree.bin hd t1 t2')

/-- Reflexive-transitive closure of quadratic (arity-3) binary-tree rewrites. -/
inductive QuadEquiv {c : Rect} : BinTree c → BinTree c → Prop
  | refl (t : BinTree c) : QuadEquiv t t
  | step {t1 t2 t3 : BinTree c} : QuadStep t1 t2 → QuadEquiv t2 t3 → QuadEquiv t1 t3

/-- Main theorem for `mo-218028`:
1. **Colored operad structure of `P`**: `IsDissection` with `substAt` satisfies unitality,
   closure under partial composition, sequential and parallel associativity, and symmetric
   equivariance.
2. **Coarsening criterion**: a dissection `(R, Rs)` is operadically decomposable in `P` iff
   it admits a proper rectangular coarsening.
3. **Explicit 1D Stasheff `A_infinity` minimal model**: on the horizontal-strip sub-operad
   `P_horiz ⊆ P`, consecutive strips form valid dissections closed under `substAt`, and the
   Stasheff differential `dMu` / `dW2` satisfies `d^2 = 0` in every arity `n ≥ 2` and
   produces the exact associativity relation `μ_2 ∘_0 μ_2 - μ_2 ∘_1 μ_2` at `n = 3`.
4. **Arity-5 non-binary generation obstruction**: `pinwheel5` is an indecomposable valid
   dissection of `[0,3] × [0,3]`, so every reduced operad model whose degree-0 trees cover
   all dissections of `P` up to permutation must contain a degree-0 generator of arity 5
   representing `pinwheel5`.
5. **Arity-4 non-quadraticity obstruction**: there exist two binary dissection trees
   `tHV, tVH : BinTree square2x2` evaluating to `grid4` (up to permutation) that are NOT
   connected by any chain of quadratic (arity-3) rewrites (`¬ QuadEquiv tHV tVH`), so every
   minimal model of `P` requires a non-quadratic degree-1 syzygy in arity 4. -/
theorem main :
    -- (1) Colored operad axioms for P
    (∀ R : Rect, IsDissection R [R]) ∧
    (∀ (R : Rect) (Rs Ts : List Rect) (i : Nat) (hi : i < Rs.length),
      IsDissection R Rs → IsDissection (Rs.get ⟨i, hi⟩) Ts →
      IsDissection R (substAt Rs i Ts)) ∧
    (∀ (Rs Ts Us : List Rect) (i j : Nat),
      i < Rs.length → j < Ts.length →
      substAt (substAt Rs i Ts) (i + j) Us = substAt Rs i (substAt Ts j Us)) ∧
    (∀ (Rs Ts Us : List Rect) (i j : Nat),
      i < j → j < Rs.length →
      substAt (substAt Rs i Ts) (j - 1 + Ts.length) Us = substAt (substAt Rs j Us) i Ts) ∧
    (∀ (R : Rect) (Rs Rs' : List Rect),
      IsDissection R Rs → List.Perm Rs Rs' → IsDissection R Rs') ∧
    -- (2) Coarsening characterization of operadic decomposability
    (∀ (R : Rect) (Rs : List Rect),
      IsDissection R Rs → (IsDecomposable R Rs ↔ HasProperCoarsening R Rs)) ∧
    -- (3) 1D horizontal-strip sub-operad and Stasheff A_infinity minimal model
    (∀ (x0 y0 h : Nat) (hh : 0 < h) (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w)
      (hne : ws ≠ []),
      IsDissection
        (mkStrip x0 y0 (natSum ws) h
          (by
            cases ws with
            | nil => exact False.elim (hne rfl)
            | cons w ws' =>
              have h1 := hw w (List.Mem.head _)
              simp only [natSum]
              omega)
          hh)
        (horizStrips x0 y0 h hh ws hw)) ∧
    (∀ (n : Nat) (u : W3Tree), 2 ≤ n → dSquaredCoeff n u = 0) ∧
    (dMu 3 ⟨2, 2, 0, by omega, by omega, by omega⟩ = 1 ∧
     dMu 3 ⟨2, 2, 1, by omega, by omega, by omega⟩ = -1) ∧
    -- (4) Arity-5 non-binary generation obstruction (pinwheel5)
    IsDissection square3x3 pinwheel5 ∧
    ¬ IsDecomposable square3x3 pinwheel5 ∧
    (∀ (Gen : Rect → List Rect → Type),
      (∀ c cs, Gen c cs → IsDissection c cs) →
      (∀ c Rs, IsDissection c Rs → ∃ t : OpTree Gen c, List.Perm t.leaves Rs) →
      ∃ cs : List Rect, cs.length = 5 ∧ List.Perm cs pinwheel5 ∧ Nonempty (Gen square3x3 cs)) ∧
    -- (5) Arity-4 non-quadraticity obstruction (2x2 grid interchange)
    (∃ (tHV tVH : BinTree square2x2),
      List.Perm tHV.leaves grid4 ∧
      List.Perm tVH.leaves grid4 ∧
      ¬ QuadEquiv tHV tVH) := by
  sorry

end OMA.S_mo_218028
