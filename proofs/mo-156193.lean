import OMAStatements.S_mo_156193
import Mathlib

/-!
# The conditional probability of extending a noncrossing random polygonal path is O(1/k)

Source: https://mathoverflow.net/questions/156193 (question by kaleidoscop)
Credit: @OriRune (Lean statement).
Credit: @emirhanbakir (reduction `mo-156193.R4`: measurability of the noncrossing event, positivity of
its probability and the sorted-path lemma, copied with proofs in the last part); the compact-window
technique used there is due to @DoyeonKim3604.
Credit: ideas already present in public work on this problem: passing to expected counts (@para1lel,
reduction `mo-156193.R1`), and local path surgery with deletion of a vertex and bounded multiplicity
(@DoyeonKim3604, reduction `mo-156193.R2`).
The charging between point sets of different size follows the idea of M. Sharir and E. Welzl, Random
triangulations of planar point sets, and M. Hoffmann, A. Schulz, M. Sharir, A. Sheffer, C. D. Toth and
E. Welzl, Counting plane graphs: flippability and its applications.

## The theorem

There is `C` with `q k / q (k - 1) ≤ C / k` for all `k ≥ 1`, where `q k` is the probability that the open
path through `k + 1` independent uniform points of the unit square has pairwise disjoint open edges.

## The proof

1. Reduction. For `n` points in general position let `F` be the number of noncrossing orderings of all
   points and `O` the number of noncrossing orderings that omit exactly one point. Relabelling by an
   injective map preserves the product law, so `E F = n! * q (n - 1)` and `E O = n! * q (n - 2)`. Hence the
   deterministic inequality `n * F ≤ C * O` for every such point set gives `(k + 1) * q k ≤ C * q (k - 1)`.
2. Blockers. Fix a noncrossing path `p 0, ..., p (n - 1)`. An interior vertex `x` is free if the triangle
   `x-1, x, x+1` contains no other point; a free vertex can be skipped. If a fixed fraction of the vertices
   is free, this is enough. Otherwise let `g x` be the point in the triangle of a blocked `x` with least
   angle at `x-1`. The segments from `x-1` and `x` to `g x` cross no path edge, those of different odd `x`
   do not cross each other, and `g` is at most two-to-one.
3. Regular vertices. Let `T` be a maximal noncrossing edge set containing the path and these segments.
   Every side of an edge of `T` that contains a point carries exactly one empty triangle of `T`. Charge each
   triangle to its vertex of middle abscissa and each hull edge to its left end: triangles + hull edges
   `≤ 2 * n`. So the triangles without a path edge number at most 2 plus the number of free vertices, and all
   but few vertices are regular: interior, blocked, and each triangle there has exactly one path edge.
4. Blocks. At a regular vertex `q` the `T`-neighbours other than `q-1`, `q+1` form blocks of consecutive
   path vertices, whose two ends are joined to `q-1` and `q+1`.
5. Surgery. For most odd `x` the vertex `m = g x` has only regular vertices near it on the path, and `g m` is
   regular with boundedly many triangles. The near block of `m` contains `x-1` and `x`. If a block of length
   at least 2 near `m` runs parallel to the path, a 2-opt move with one deletion works. Otherwise `T` has no
   short chords there. On the far side `m` has a block of length at least 2, or a single neighbour `k`; in
   the latter case `k = g m`, and the block of `k` around `m-1, m, m+1` is used instead. Always two of the
   available edge switches interlace, so together (a double bridge) they give one path, and a new edge makes
   one vertex skippable. Every path has at least `c * n` moves of these three kinds.
6. Decoding. Call a path edge light if at most `K` vertices see it vertically. A vertex sees at most two path
   edges, so at most `2 * n / (K + 1)` edges are heavy; only moves that remove light edges (at most 8 of
   them) are used. Relative to the shortened path, a removed edge is an uncrossed segment with at most
   `8 * K` vertical walls, and from a given point there are boundedly many of these. All changed edges are
   within boundedly many such steps of the deleted vertex, and a path is determined by its edge set up to
   reversal. So each shortened ordering arises from boundedly many full ones. Double counting gives
   `n * F ≤ C * O` for large `n`; small `n` is trivial.

Planar facts are stated through signs of orientation determinants. The longer point-position lemmas were
produced by a search program from the three-term Grassmann-Pluecker relations and are checked by Lean like
all other proofs.
-/

/-! ### Part: Geo -/

section

namespace OMA.P156193

/-- Oriented-matroid style identities of the orientation determinant of planar points indexed by `ℕ`. -/
structure OM (o : ℕ → ℕ → ℕ → ℝ) : Prop where
  swap : ∀ a b c, o b a c = - o a b c
  cyc : ∀ a b c, o b c a = o a b c
  gp : ∀ a b c d e, o a b c * o a d e - o a b d * o a c e + o a b e * o a c d = 0
  aff : ∀ a b c d, o a b c = o a b d + o b c d + o c a d

/-- The segments `ab` and `cd` cross properly. -/
def Cr (o : ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : Prop :=
  o a b c * o a b d < 0 ∧ o c d a * o c d b < 0

/-- `z` lies strictly inside the triangle `abc`. -/
def In (o : ℕ → ℕ → ℕ → ℝ) (z a b c : ℕ) : Prop :=
  (0 < o a b z ∧ 0 < o b c z ∧ 0 < o c a z) ∨ (o a b z < 0 ∧ o b c z < 0 ∧ o c a z < 0)

variable {o : ℕ → ℕ → ℕ → ℝ}

namespace OM
variable (H : OM o) {a b c : ℕ}
include H
theorem cyP (h : 0 < o a b c) : 0 < o b c a := by rw [H.cyc]; exact h
theorem cyN (h : o a b c < 0) : o b c a < 0 := by rw [H.cyc]; exact h
theorem ccP (h : 0 < o a b c) : 0 < o c a b := by rw [H.cyc, H.cyc]; exact h
theorem ccN (h : o a b c < 0) : o c a b < 0 := by rw [H.cyc, H.cyc]; exact h
theorem saP (h : 0 < o a b c) : o b a c < 0 := by rw [H.swap]; linarith
theorem saN (h : o a b c < 0) : 0 < o b a c := by rw [H.swap]; linarith
theorem sbP (h : 0 < o a b c) : o a c b < 0 := by rw [H.cyc, H.swap]; linarith
theorem sbN (h : o a b c < 0) : 0 < o a c b := by rw [H.cyc, H.swap]; linarith
theorem scP (h : 0 < o a b c) : o c b a < 0 := by rw [H.swap, H.cyc]; linarith
theorem scN (h : o a b c < 0) : 0 < o c b a := by rw [H.swap, H.cyc]; linarith
theorem self1 (a b : ℕ) : o a a b = 0 := by have := H.swap a a b; linarith
theorem self2 (a b : ℕ) : o a b a = 0 := by rw [H.cyc]; exact H.self1 a b
theorem self3 (a b : ℕ) : o b a a = 0 := by rw [H.cyc, H.cyc]; exact H.self1 a b
theorem mirror : OM (fun a b c => - o a b c) :=
  ⟨fun a b c => by simp [H.swap a b c], fun a b c => by simp [H.cyc a b c],
   fun a b c d e => by have := H.gp a b c d e; linarith,
   fun a b c d => by have := H.aff a b c d; linarith⟩
variable (p q r s t : ℕ)
theorem g0 : o p q r - o p q s - o q r s + o p r s = 0 := by
  have h1 := H.aff p q r s
  have h2 := H.swap p r s
  linarith
theorem g1 : o p q r * o p s t - o p q s * o p r t + o p q t * o p r s = 0 := H.gp p q r s t
theorem g2 : o p q r * o q s t - o p q s * o q r t + o p q t * o q r s = 0 := by
  have := H.gp q p r s t
  rw [H.swap p q r, H.swap p q s, H.swap p q t] at this; linarith
theorem g3 : o p q r * o r s t - o p r s * o q r t + o p r t * o q r s = 0 := by
  have := H.gp r p q s t
  rw [show o r p q = o p q r by rw [H.cyc, H.cyc], H.swap p r s, H.swap p r t, H.swap q r t, H.swap q r s] at this
  linarith
theorem g4 : o p q s * o r s t - o p r s * o q s t + o p s t * o q r s = 0 := by
  have := H.gp s p q r t
  rw [show o s p q = o p q s by rw [H.cyc, H.cyc], show o s p r = o p r s by rw [H.cyc, H.cyc],
    show o s q r = o q r s by rw [H.cyc, H.cyc], H.swap r s t, H.swap p s t, H.swap q s t] at this
  linarith
theorem g5 : o p q t * o r s t - o p r t * o q s t + o p s t * o q r t = 0 := by
  have := H.gp t p q r s
  rw [show o t p q = o p q t by rw [H.cyc, H.cyc], show o t p r = o p r t by rw [H.cyc, H.cyc],
    show o t q r = o q r t by rw [H.cyc, H.cyc], show o t r s = o r s t by rw [H.cyc, H.cyc],
    show o t p s = o p s t by rw [H.cyc, H.cyc], show o t q s = o q s t by rw [H.cyc, H.cyc]] at this
  linarith
end OM

theorem gpos {A B C D E F : ℝ} (h : A * B - C * D + E * F = 0) (h1 : 0 < A * B) (h2 : C * D < 0)
    (h3 : 0 < E * F) : False := by linarith
theorem gneg {A B C D E F : ℝ} (h : A * B - C * D + E * F = 0) (h1 : A * B < 0) (h2 : 0 < C * D)
    (h3 : E * F < 0) : False := by linarith

theorem apos {A B C D : ℝ} (h : A - B - C + D = 0) (h1 : 0 < A) (h2 : B < 0) (h3 : C < 0) (h4 : 0 < D) : False := by linarith
theorem aneg {A B C D : ℝ} (h : A - B - C + D = 0) (h1 : A < 0) (h2 : 0 < B) (h3 : 0 < C) (h4 : D < 0) : False := by linarith

theorem rp {x : ℝ} (h : x ≠ 0) (f : x < 0 → False) : 0 < x := (lt_or_gt_of_ne h).resolve_left f
theorem rn {x : ℝ} (h : x ≠ 0) (f : 0 < x → False) : x < 0 := (lt_or_gt_of_ne h).resolve_right f
theorem pp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := mul_pos hx hy
theorem nn {x y : ℝ} (hx : x < 0) (hy : y < 0) : 0 < x * y := mul_pos_of_neg_of_neg hx hy
theorem pn {x y : ℝ} (hx : 0 < x) (hy : y < 0) : x * y < 0 := mul_neg_of_pos_of_neg hx hy
theorem np {x y : ℝ} (hx : x < 0) (hy : 0 < y) : x * y < 0 := mul_neg_of_neg_of_pos hx hy

theorem Cr.symm {a b c d : ℕ} (h : Cr o a b c d) : Cr o c d a b := ⟨h.2, h.1⟩
theorem Cr.swapR (H : OM o) {a b c d : ℕ} (h : Cr o a b c d) : Cr o a b d c :=
  ⟨by rw [mul_comm]; exact h.1, by rw [H.swap c d a, H.swap c d b]; have := h.2; linarith⟩
theorem Cr.swapL (H : OM o) {a b c d : ℕ} (h : Cr o a b c d) : Cr o b a c d :=
  (h.symm.swapR H).symm
theorem Cr.sgn {a b c d : ℕ} (h : Cr o a b c d) :
    ((0 < o a b c ∧ o a b d < 0) ∨ (o a b c < 0 ∧ 0 < o a b d)) ∧
    ((0 < o c d a ∧ o c d b < 0) ∨ (o c d a < 0 ∧ 0 < o c d b)) :=
  ⟨mul_neg_iff.mp h.1, mul_neg_iff.mp h.2⟩
theorem not_two {x y : ℝ} (h : x * y < 0) (hx : 0 < x) (hy : 0 < y) : False := by
  have := mul_pos hx hy; linarith
theorem not_two' {x y : ℝ} (h : x * y < 0) (hx : x < 0) (hy : y < 0) : False := by
  have := mul_pos_of_neg_of_neg hx hy; linarith

theorem In.n12 {z a b c : ℕ} (h : In o z a b c) (h1 : 0 < o a b z) (h2 : o b c z < 0) : False := by
  rcases h with h | h <;> linarith [h.1, h.2.1]
theorem In.n21 {z a b c : ℕ} (h : In o z a b c) (h1 : o a b z < 0) (h2 : 0 < o b c z) : False := by
  rcases h with h | h <;> linarith [h.1, h.2.1]
theorem In.n13 {z a b c : ℕ} (h : In o z a b c) (h1 : 0 < o a b z) (h2 : o c a z < 0) : False := by
  rcases h with h | h <;> linarith [h.1, h.2.2]
theorem In.n31 {z a b c : ℕ} (h : In o z a b c) (h1 : o a b z < 0) (h2 : 0 < o c a z) : False := by
  rcases h with h | h <;> linarith [h.1, h.2.2]
theorem In.n23 {z a b c : ℕ} (h : In o z a b c) (h1 : 0 < o b c z) (h2 : o c a z < 0) : False := by
  rcases h with h | h <;> linarith [h.2.1, h.2.2]
theorem In.n32 {z a b c : ℕ} (h : In o z a b c) (h1 : o b c z < 0) (h2 : 0 < o c a z) : False := by
  rcases h with h | h <;> linarith [h.2.1, h.2.2]

/-- nondegeneracy on the first `n` indices -/
def ND (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ a b c, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c → o a b c ≠ 0


end OMA.P156193

end

/-! ### Part: Iface -/

section

namespace MO156193

open OMA.S_mo_156193

/-- Distinct abscissas and no three collinear points. -/
def Generic {n : ℕ} (x : Fin n → Plane) : Prop :=
  (∀ i j, i ≠ j → x i 0 ≠ x j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0) ≠ 0

/-- Noncrossing orderings of all `m + 2` points. -/
def Full (m : ℕ) (x : Fin (m + 2) → Plane) : Type :=
  {f : Fin (m + 2) → Fin (m + 2) // Function.Injective f ∧ Noncrossing (n := m + 1) (x ∘ f)}

/-- Noncrossing orderings that omit exactly one of the `m + 2` points. -/
def Omit (m : ℕ) (x : Fin (m + 2) → Plane) : Type :=
  {f : Fin (m + 1) → Fin (m + 2) // Function.Injective f ∧ Noncrossing (n := m) (x ∘ f)}

/-- The deterministic counting inequality. -/
def DetIneq (C : ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin (m + 2) → Plane), Generic x →
    ((m : ℝ) + 2) * (Nat.card (Full m x) : ℝ) ≤ C * (Nat.card (Omit m x) : ℝ)

/-- What the measure side has to provide. -/
def MeasureSide : Prop := ∀ C : ℝ, 0 < C → DetIneq C → type_of% @OMA.S_mo_156193.main

end MO156193

end

/-! ### Part: Defs -/

section

open OMA.S_mo_156193 MO156193

namespace OMA.P156193

/-! ## Common definitions -/

/-- orientation determinant of the points `(X a, Y a), (X b, Y b), (X c, Y c)` -/
def det (X Y : ℕ → ℝ) (a b c : ℕ) : ℝ :=
  (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)

theorem det_OM (X Y : ℕ → ℝ) : OM (det X Y) :=
  ⟨fun a b c => by unfold det; ring, fun a b c => by unfold det; ring,
   fun a b c d e => by unfold det; ring, fun a b c d => by unfold det; ring⟩

/-- abscissa / ordinate of the `i`-th vertex of the path `x ∘ f` (zero out of range) -/
noncomputable def px {N k : ℕ} (x : Fin N → Plane) (f : Fin k → Fin N) (i : ℕ) : ℝ :=
  if h : i < k then x (f ⟨i, h⟩) 0 else 0
noncomputable def py {N k : ℕ} (x : Fin N → Plane) (f : Fin k → Fin N) (i : ℕ) : ℝ :=
  if h : i < k then x (f ⟨i, h⟩) 1 else 0

def XInj (X : ℕ → ℝ) (n : ℕ) : Prop := ∀ i j, i < n → j < n → i ≠ j → X i ≠ X j

/-- the path `0,1,…,n-1` is noncrossing -/
def PathNC (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i j, i + 1 < j → j + 1 < n → ¬ Cr o i (i + 1) j (j + 1)

/-- `a,b` are neighbours in the new path `g 0, g 1, …, g (n-2)` -/
def NewAdj (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∃ i, i + 2 < n ∧ ((g i = a ∧ g (i + 1) = b) ∨ (g i = b ∧ g (i + 1) = a))

/-- one step: along an edge of the new path, or along a light edge of the old path -/
def Stp (n : ℕ) (Light : ℕ → Prop) (g : ℕ → ℕ) (a b : ℕ) : Prop :=
  NewAdj n g a b ∨ ∃ i, i + 1 < n ∧ Light i ∧ ((a = i ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i))

/-- reachable in at most `r` steps -/
def Rch (n : ℕ) (Light : ℕ → Prop) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = b
  | r + 1, a, b => Rch n Light g r a b ∨ ∃ c, Rch n Light g r a c ∧ Stp n Light g c b

/-- `g 0, …, g (n-2)` is a noncrossing path on all vertices but `x`, obtained from the path
`0,1,…,n-1` by a modification near `x` that only removes light edges; old and new edges never cross
(field `nx`, needed for decoding). -/
structure IsMove (n : ℕ) (o : ℕ → ℕ → ℕ → ℝ) (Light : ℕ → Prop) (r x : ℕ) (g : ℕ → ℕ) : Prop where
  x_lt : x < n
  lt : ∀ i, i + 1 < n → g i < n
  ne : ∀ i, i + 1 < n → g i ≠ x
  inj : ∀ i j, i + 1 < n → j + 1 < n → g i = g j → i = j
  nc : ∀ i j, i + 1 < j → j + 2 < n → ¬ Cr o (g i) (g (i + 1)) (g j) (g (j + 1))
  nx : ∀ i j, i + 1 < n → j + 2 < n → ¬ Cr o i (i + 1) (g j) (g (j + 1))
  rem : ∀ i, i + 1 < n → ¬ NewAdj n g i (i + 1) →
    Light i ∧ Rch n Light g r x i ∧ Rch n Light g r x (i + 1)
  add : ∀ a b, NewAdj n g a b → a + 1 ≠ b → b + 1 ≠ a →
    Rch n Light g r x a ∧ Rch n Light g r x b
  few : {i | i + 1 < n ∧ ¬ NewAdj n g i (i + 1)}.ncard ≤ 8

/-- height at abscissa `t` of the line through vertices `i`, `i+1` -/
noncomputable def ht (X Y : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Y i + (Y (i + 1) - Y i) * ((t - X i) / (X (i + 1) - X i))

/-- the edge `i,i+1` passes strictly over/under abscissa `t` -/
def Spn (X : ℕ → ℝ) (i : ℕ) (t : ℝ) : Prop :=
  (X i < t ∧ t < X (i + 1)) ∨ (X (i + 1) < t ∧ t < X i)

/-- vertex `v` sees the edge `i,i+1` vertically: no other path edge is strictly between -/
def Hit (X Y : ℕ → ℝ) (n v i : ℕ) : Prop :=
  Spn X i (X v) ∧ ∀ j, j + 1 < n → Spn X j (X v) →
    ¬ ((Y v < ht X Y j (X v) ∧ ht X Y j (X v) < ht X Y i (X v)) ∨
       (ht X Y i (X v) < ht X Y j (X v) ∧ ht X Y j (X v) < Y v))

/-- the edge `i,i+1` is seen vertically by at most `K` vertices -/
def LightK (X Y : ℕ → ℝ) (n K i : ℕ) : Prop := {v | v < n ∧ Hit X Y n v i}.ncard ≤ K

/-! ## Module statements -/

/-- MODULE Bridge: noncrossing in the sense of the problem is `PathNC`. -/
def BridgeStmt : Prop :=
  ∀ (N k : ℕ) (x : Fin N → Plane), Generic x → ∀ f : Fin (k + 1) → Fin N, Function.Injective f →
    (Noncrossing (n := k) (x ∘ f) ↔ PathNC (det (px x f) (py x f)) (k + 1))

/-- MODULE Walls, part 1: few heavy edges. -/
def WallStmt : Prop :=
  ∀ (n K : ℕ) (X Y : ℕ → ℝ), XInj X n → ND (det X Y) n → PathNC (det X Y) n →
    {i | i + 1 < n ∧ ¬ LightK X Y n K i}.ncard * (K + 1) ≤ 2 * n

/-- `h` arises from the full path `f` by a move of radius `r` removing only `K`-light edges. -/
def ArisesFrom (K r : ℕ) {m : ℕ} (x : Fin (m + 2) → Plane) (f : Fin (m + 2) → Fin (m + 2))
    (h : Fin (m + 1) → Fin (m + 2)) : Prop :=
  ∃ (x0 : ℕ) (g : ℕ → ℕ),
    IsMove (m + 2) (det (px x f) (py x f)) (LightK (px x f) (py x f) (m + 2) K) r x0 g ∧
    ∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩

/-- MODULE Walls + Decode, part 2: bounded multiplicity. -/
def DecodeStmt : Prop :=
  ∀ K r : ℕ, ∃ C : ℕ, ∀ (m : ℕ) (x : Fin (m + 2) → Plane), Generic x →
    ∀ h : Fin (m + 1) → Fin (m + 2), Function.Injective h → Noncrossing (n := m) (x ∘ h) →
      {f : Fin (m + 2) → Fin (m + 2) | Function.Injective f ∧ Noncrossing (n := m + 1) (x ∘ f) ∧
        ArisesFrom K r x f h}.ncard ≤ C

/-- MODULE Local (geometry + surgery): every path has linearly many moves. `Light` is arbitrary. -/
def LocalStmt : Prop :=
  ∃ (δ c : ℝ) (r M n0 : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ (n : ℕ) (X Y : ℕ → ℝ) (Light : ℕ → Prop), n0 ≤ n → XInj X n → ND (det X Y) n →
      PathNC (det X Y) n → ({i | i + 1 < n ∧ ¬ Light i}.ncard : ℝ) ≤ δ * n →
      ∃ (S : Finset ℕ) (x0 : ℕ → ℕ) (g : ℕ → ℕ → ℕ),
        c * n ≤ (S.card : ℝ) ∧ (∀ s ∈ S, IsMove n (det X Y) Light r (x0 s) (g s)) ∧
        ∀ s ∈ S, {s' | s' ∈ S ∧ x0 s' = x0 s ∧ ∀ i, i + 1 < n → g s' i = g s i}.ncard ≤ M

/-- MODULE Rearr (pure index combinatorics): the three path rearrangements that delete one vertex `x`.
`T` is a noncrossing symmetric relation containing the path edges.
* ear: delete an interior vertex whose neighbours are joined by `T`;
* 2-opt: `0..l1, l2..u1 (reversed), u2..n-1`;
* double bridge: `0..l1, u3..l4, u2..l3, u1..l2, u4..n-1`.
In the last two, exactly one cut has a gap, and the missing vertex is `x`. -/
def RearrStmt : Prop :=
  ∀ D : ℕ, ∃ r : ℕ, ∀ (n : ℕ) (o : ℕ → ℕ → ℕ → ℝ) (T : ℕ → ℕ → Prop) (Light : ℕ → Prop),
    (∀ a b, T a b → T b a) → (∀ i, i + 1 < n → T i (i + 1)) →
    (∀ a b c d, T a b → T c d → ¬ Cr o a b c d) →
    (∀ x, 0 < x → x + 1 < n → T (x - 1) (x + 1) → Light (x - 1) → Light x →
      ∃ g, IsMove n o Light r x g) ∧
    (∀ x l1 u1 l2 u2, l1 < u1 → u1 ≤ l2 → l2 < u2 → u2 < n →
      ((u1 = l1 + 2 ∧ u2 = l2 + 1 ∧ x = l1 + 1) ∨ (u1 = l1 + 1 ∧ u2 = l2 + 2 ∧ x = l2 + 1)) →
      T l1 l2 → T u1 u2 → (∀ i, l1 ≤ i → i < u1 → Light i) → (∀ i, l2 ≤ i → i < u2 → Light i) →
      ∃ g, IsMove n o Light r x g) ∧
    (∀ x l1 u1 l2 u2 l3 u3 l4 u4, u1 ≤ l2 → u2 ≤ l3 → u3 ≤ l4 → u4 < n →
      ((u1 = l1 + 2 ∧ u2 = l2 + 1 ∧ u3 = l3 + 1 ∧ u4 = l4 + 1 ∧ x = l1 + 1) ∨
       (u1 = l1 + 1 ∧ u2 = l2 + 2 ∧ u3 = l3 + 1 ∧ u4 = l4 + 1 ∧ x = l2 + 1) ∨
       (u1 = l1 + 1 ∧ u2 = l2 + 1 ∧ u3 = l3 + 2 ∧ u4 = l4 + 1 ∧ x = l3 + 1) ∨
       (u1 = l1 + 1 ∧ u2 = l2 + 1 ∧ u3 = l3 + 1 ∧ u4 = l4 + 2 ∧ x = l4 + 1)) →
      T l1 u3 → T l4 u2 → T l3 u1 → T l2 u4 →
      (∀ i, l1 ≤ i → i < u1 → Light i) → (∀ i, l2 ≤ i → i < u2 → Light i) →
      (∀ i, l3 ≤ i → i < u3 → Light i) → (∀ i, l4 ≤ i → i < u4 → Light i) →
      (l2 ≤ l1 + D ∨ l3 ≤ l2 + D ∨ l4 ≤ l3 + D) →
      ∃ g, IsMove n o Light r x g)

end OMA.P156193

end

/-! ### Part: GA -/

section

namespace OMA.P156193
variable {o : ℕ → ℕ → ℕ → ℝ}

theorem core_1 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t r q : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_t : t < n) (b_r : r < n) (b_q : q < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gt : g ≠ t) (ne_gr : g ≠ r) (ne_gq : g ≠ q) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zt : z ≠ t) (ne_zr : z ≠ r) (ne_zq : z ≠ q) (ne_ps : p ≠ s) (ne_pt : p ≠ t) (ne_pr : p ≠ r) (ne_pq : p ≠ q) (ne_st : s ≠ t) (ne_sr : s ≠ r) (ne_sq : s ≠ q) (ne_tr : t ≠ r) (ne_tq : t ≠ q) (ne_rq : r ≠ q)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t r < 0) (q1 : 0 < o g t q) (he : Cr o g t r q) (hn : ¬ Cr o r q p s) (hr : ¬ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) :
    Cr o g z r q := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgtr := r1
  have hgtq := q1
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hgpt := rp (N g p t b_g b_p b_t ne_gp ne_gt ne_pt) fun hgpt => gpos (H.g1 g z p s t) (nn hgzp hgst) (pn hgzs hgpt) (pp hgzt hgps)
    have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
    have hzpt := rn (N z p t b_z b_p b_t ne_zp ne_zt ne_pt) fun hzpt => gneg (H.g3 g z p s t) (np hgzp hpst) (pp hgps hzpt) (pn hgpt hzps)
    have hzst := rp (N z s t b_z b_s b_t ne_zs ne_zt ne_st) fun hzst => gpos (H.g4 g z p s t) (pp hgzs hpst) (pn hgps hzst) (nn hgst hzps)
    rcases lt_or_gt_of_ne (N g r q b_g b_r b_q ne_gr ne_gq ne_rq) with hgrq | hgrq
    · have htrq := rn (N t r q b_t b_r b_q ne_tr ne_tq ne_rq) fun htrq => aneg (H.g0 g t r q) hgtr hgtq htrq hgrq
      exact not_two' he.2 (H.cyN hgrq) (H.cyN htrq)
    · have htrq := rn (N t r q b_t b_r b_q ne_tr ne_tq ne_rq) fun htrq => not_two he.2 (H.cyP hgrq) (H.cyP htrq)
      rcases lt_or_gt_of_ne (N g z r b_g b_z b_r ne_gz ne_gr ne_zr) with hgzr | hgzr
      · have hgzq := rp (N g z q b_g b_z b_q ne_gz ne_gq ne_zq) fun hgzq => gpos (H.g1 g z t r q) (pp hgzt hgrq) (np hgzr hgtq) (nn hgzq hgtr)
        have hzrq := rp (N z r q b_z b_r b_q ne_zr ne_zq ne_rq) fun hzrq => hG ⟨(np hgzr hgzq), (pn (H.cyP hgrq) (H.cyN hzrq))⟩
        have hztr := rn (N z t r b_z b_t b_r ne_zt ne_zr ne_tr) fun hztr => gpos (H.g4 g z t r q) (nn hgzr htrq) (np hgtr hzrq) (pp hgrq hztr)
        have hzpr := rp (N z p r b_z b_p b_r ne_zp ne_zr ne_pr) fun hzpr => gpos (H.g2 g z p t r) (nn hgzp hztr) (pn hgzt hzpr) (nn hgzr hzpt)
        have hptr := rn (N p t r b_p b_t b_r ne_pt ne_pr ne_tr) fun hptr => gpos (H.g4 g z p t r) (pp hgzt hptr) (pn hgpt hztr) (nn hgtr hzpt)
        have hzsr := rn (N z s r b_z b_s b_r ne_zs ne_zr ne_sr) fun hzsr => gneg (H.g2 g z s t r) (pn hgzs hztr) (pp hgzt hzsr) (np hgzr hzst)
        have hstr := rp (N s t r b_s b_t b_r ne_st ne_sr ne_tr) fun hstr => gneg (H.g4 g z s t r) (pn hgzt hstr) (nn hgst hztr) (np hgtr hzst)
        have hztq := rp (N z t q b_z b_t b_q ne_zt ne_zq ne_tq) fun hztq => gneg (H.g3 g z t r q) (pn hgzt htrq) (nn hgtr hztq) (pn hgtq hztr)
        have hzpq := rn (N z p q b_z b_p b_q ne_zp ne_zq ne_pq) fun hzpq => gneg (H.g2 g z p t q) (np hgzp hztq) (pp hgzt hzpq) (pn hgzq hzpt)
        have hptq := rp (N p t q b_p b_t b_q ne_pt ne_pq ne_tq) fun hptq => gneg (H.g4 g z p t q) (pn hgzt hptq) (pp hgpt hztq) (pn hgtq hzpt)
        have hpsr := rn (N p s r b_p b_s b_r ne_ps ne_pr ne_sr) fun hpsr => gpos (H.g2 z p s t r) (nn hzps hptr) (np hzpt hpsr) (pp hzpr hpst)
        have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => gneg (H.g2 z p s t q) (np hzps hptq) (nn hzpt hpsq) (np hzpq hpst)
        have hprq := rp (N p r q b_p b_r b_q ne_pr ne_pq ne_rq) fun hprq => gneg (H.g4 z p t r q) (pn hzpr htrq) (nn hztr hprq) (pn hzrq hptr)
        have hsrq := rn (N s r q b_s b_r b_q ne_sr ne_sq ne_rq) fun hsrq => gpos (H.g4 z s t r q) (nn hzsr htrq) (np hztr hsrq) (pp hzrq hstr)
        exact hn ⟨(pn (H.cyP hprq) (H.cyN hsrq)), (np hpsr hpsq)⟩
      · have hgpr := rp (N g p r b_g b_p b_r ne_gp ne_gr ne_pr) fun hgpr => gpos (H.g1 g z p t r) (nn hgzp hgtr) (pn hgzt hgpr) (pp hgzr hgpt)
        have hgsr := rn (N g s r b_g b_s b_r ne_gs ne_gr ne_sr) fun hgsr => gneg (H.g1 g z s t r) (pn hgzs hgtr) (pp hgzt hgsr) (pn hgzr hgst)
        have hpsr := rn (N p s r b_p b_s b_r ne_ps ne_pr ne_sr) fun hpsr => hr ⟨hgzr, (H.sbN hgsr), hpsr⟩
        have hptr := rn (N p t r b_p b_t b_r ne_pt ne_pr ne_tr) fun hptr => gpos (H.g2 g p s t r) (pp hgps hptr) (pn hgpt hpsr) (pp hgpr hpst)
        have hstr := rp (N s t r b_s b_t b_r ne_st ne_sr ne_tr) fun hstr => gneg (H.g3 g p s t r) (pn hgps hstr) (nn hgst hpsr) (np hgsr hpst)
        have hptq := rp (N p t q b_p b_t b_q ne_pt ne_pq ne_tq) fun hptq => gneg (H.g3 g p t r q) (pn hgpt htrq) (nn hgtr hptq) (pn hgtq hptr)
        have hprq := rp (N p r q b_p b_r b_q ne_pr ne_pq ne_rq) fun hprq => gneg (H.g4 g p t r q) (pn hgpr htrq) (nn hgtr hprq) (pn hgrq hptr)
        have hsrq := rn (N s r q b_s b_r b_q ne_sr ne_sq ne_rq) fun hsrq => gpos (H.g4 g s t r q) (nn hgsr htrq) (np hgtr hsrq) (pp hgrq hstr)
        have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => gpos (H.g1 p s t r q) (pp hpst hprq) (np hpsr hptq) (nn hpsq hptr)
        exact hn ⟨(pn (H.cyP hprq) (H.cyN hsrq)), (np hpsr hpsq)⟩

theorem core_2 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t q : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_t : t < n) (b_q : q < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gt : g ≠ t) (ne_gq : g ≠ q) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zt : z ≠ t) (ne_zq : z ≠ q) (ne_ps : p ≠ s) (ne_pt : p ≠ t) (ne_pq : p ≠ q) (ne_st : s ≠ t) (ne_sq : s ≠ q) (ne_tq : t ≠ q)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t z < 0) (q1 : 0 < o g t q) (he : Cr o g t z q) (hn : ¬ Cr o z q p s) :
    False := by
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgtq := q1
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hgpt := rp (N g p t b_g b_p b_t ne_gp ne_gt ne_pt) fun hgpt => gpos (H.g1 g z p s t) (nn hgzp hgst) (pn hgzs hgpt) (pp hgzt hgps)
    have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
    have hzpt := rn (N z p t b_z b_p b_t ne_zp ne_zt ne_pt) fun hzpt => gneg (H.g3 g z p s t) (np hgzp hpst) (pp hgps hzpt) (pn hgpt hzps)
    have hzst := rp (N z s t b_z b_s b_t ne_zs ne_zt ne_st) fun hzst => gpos (H.g4 g z p s t) (pp hgzs hpst) (pn hgps hzst) (nn hgst hzps)
    rcases lt_or_gt_of_ne (N g z q b_g b_z b_q ne_gz ne_gq ne_zq) with hgzq | hgzq
    · have hgsq := rp (N g s q b_g b_s b_q ne_gs ne_gq ne_sq) fun hgsq => gpos (H.g1 g z s t q) (pp hgzs hgtq) (pn hgzt hgsq) (nn hgzq hgst)
      have hzsq := rp (N z s q b_z b_s b_q ne_zs ne_zq ne_sq) fun hzsq => apos (H.g0 g z s q) hgzs hgzq hzsq hgsq
      have hztq := rp (N z t q b_z b_t b_q ne_zt ne_zq ne_tq) fun hztq => gneg (H.g2 g z s t q) (pn hgzs hztq) (pp hgzt hzsq) (np hgzq hzst)
      exact not_two' he.2 (H.cyN hgzq) (H.sbP hztq)
    · have hztq := rp (N z t q b_z b_t b_q ne_zt ne_zq ne_tq) fun hztq => not_two he.2 (H.cyP hgzq) (H.sbN hztq)
      have hzpq := rn (N z p q b_z b_p b_q ne_zp ne_zq ne_pq) fun hzpq => gneg (H.g2 g z p t q) (np hgzp hztq) (pp hgzt hzpq) (pn hgzq hzpt)
      have hptq := rp (N p t q b_p b_t b_q ne_pt ne_pq ne_tq) fun hptq => gneg (H.g4 g z p t q) (pn hgzt hptq) (pp hgpt hztq) (pn hgtq hzpt)
      have hzsq := rp (N z s q b_z b_s b_q ne_zs ne_zq ne_sq) fun hzsq => gpos (H.g2 g z s t q) (pp hgzs hztq) (pn hgzt hzsq) (pp hgzq hzst)
      have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => gneg (H.g2 z p s t q) (np hzps hptq) (nn hzpt hpsq) (np hzpq hpst)
      exact hn ⟨(pn (H.sbN hzpq) (H.sbP hzsq)), (np (H.cyN hzps) hpsq)⟩

theorem core_3 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t z < 0) (q1 : 0 < o g t p) (he : Cr o g t z p) :
    False := by
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hgpt := (H.sbP q1)
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hgps := rn (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gpos (H.g1 g z p s t) (nn hgzp hgst) (pn hgzs hgpt) (pp hgzt hgps)
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
  exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)

theorem core_4 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_t : t < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zt : z ≠ t) (ne_ps : p ≠ s) (ne_st : s ≠ t)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t z < 0) (q1 : 0 < o g t s) (he : Cr o g t z s) :
    False := by
  have hgzs := hs
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hzst := rn (N z s t b_z b_s b_t ne_zs ne_zt ne_st) fun hzst => not_two he.2 (H.cyP hgzs) hzst
  rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hzps := rp (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => gpos (H.g4 g z p s t) (pp hgzs hpst) (pn hgps hzst) (nn hgst hzps)
    exact not_two hc.2 (H.cyP hgps) (H.cyP hzps)

theorem core_5 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t q : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_t : t < n) (b_q : q < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gq : g ≠ q) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zt : z ≠ t) (ne_zq : z ≠ q) (ne_ps : p ≠ s) (ne_pt : p ≠ t) (ne_pq : p ≠ q) (ne_sq : s ≠ q) (ne_tq : t ≠ q)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t p < 0) (q1 : 0 < o g t q) (he : Cr o g t p q) :
    Cr o g z p q := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgpt := (H.sbN r1)
  have hgtq := q1
  have hgps := rp (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => aneg (H.g0 g p s t) hgps hgpt hpst hgst
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
  have hzpt := rn (N z p t b_z b_p b_t ne_zp ne_zt ne_pt) fun hzpt => gneg (H.g3 g z p s t) (np hgzp hpst) (pp hgps hzpt) (pn hgpt hzps)
  rcases lt_or_gt_of_ne (N g p q b_g b_p b_q ne_gp ne_gq ne_pq) with hgpq | hgpq
  · have hgsq := rp (N g s q b_g b_s b_q ne_gs ne_gq ne_sq) fun hgsq => gpos (H.g1 g p s t q) (pp hgps hgtq) (pn hgpt hgsq) (nn hgpq hgst)
    have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => apos (H.g0 g p s q) hgps hgpq hpsq hgsq
    have hptq := rp (N p t q b_p b_t b_q ne_pt ne_pq ne_tq) fun hptq => gneg (H.g2 g p s t q) (pn hgps hptq) (pp hgpt hpsq) (np hgpq hpst)
    exact not_two' he.2 (H.cyN hgpq) (H.sbP hptq)
  · have hgzq := rp (N g z q b_g b_z b_q ne_gz ne_gq ne_zq) fun hgzq => gneg (H.g1 g z p t q) (np hgzp hgtq) (pp hgzt hgpq) (np hgzq hgpt)
    have hptq := rp (N p t q b_p b_t b_q ne_pt ne_pq ne_tq) fun hptq => not_two he.2 (H.cyP hgpq) (H.sbN hptq)
    have hzpq := rn (N z p q b_z b_p b_q ne_zp ne_zq ne_pq) fun hzpq => gneg (H.g3 g z p t q) (np hgzp hptq) (pp hgpt hzpq) (pn hgpq hzpt)
    exact hG ⟨(np hgzp hgzq), (pn (H.cyP hgpq) (H.cyN hzpq))⟩

theorem core_6 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t : ℕ)
    (b_g : g < n) (b_p : p < n) (b_s : s < n)
    (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t p < 0) (q1 : 0 < o g t s) (he : Cr o g t p s) :
    Cr o g z p s := by
  by_contra hG
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgpt := (H.sbN r1)
  have hgps := rp (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => aneg (H.g0 g p s t) hgps hgpt hpst hgst
  exact not_two he.2 (H.cyP hgps) hpst

theorem core_7 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t r : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t r < 0) (q1 : 0 < o g t p) (he : Cr o g t r p) (hr : ¬ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) :
    Cr o g z r p := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hgpt := (H.sbP q1)
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hgps := rn (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gpos (H.g1 g z p s t) (nn hgzp hgst) (pn hgzs hgpt) (pp hgzt hgps)
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
  exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)

theorem core_8 (H : OM o) {n : ℕ} (N : ND o n) (g z p s t r : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_t : t < n) (b_r : r < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gr : g ≠ r) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zt : z ≠ t) (ne_zr : z ≠ r) (ne_ps : p ≠ s) (ne_pr : p ≠ r) (ne_st : s ≠ t) (ne_sr : s ≠ r) (ne_tr : t ≠ r)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) (r1 : o g t r < 0) (q1 : 0 < o g t s) (he : Cr o g t r s) (hr : ¬ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) :
    Cr o g z r s := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgtr := r1
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
    have hzst := rp (N z s t b_z b_s b_t ne_zs ne_zt ne_st) fun hzst => gpos (H.g4 g z p s t) (pp hgzs hpst) (pn hgps hzst) (nn hgst hzps)
    rcases lt_or_gt_of_ne (N g s r b_g b_s b_r ne_gs ne_gr ne_sr) with hgsr | hgsr
    · have hstr := rn (N s t r b_s b_t b_r ne_st ne_sr ne_tr) fun hstr => not_two he.2 (H.scN hgsr) (H.ccP hstr)
      have hzsr := rp (N z s r b_z b_s b_r ne_zs ne_zr ne_sr) fun hzsr => gneg (H.g3 g z s t r) (pn hgzs hstr) (nn hgst hzsr) (np hgsr hzst)
      have hpsr := rp (N p s r b_p b_s b_r ne_ps ne_pr ne_sr) fun hpsr => gneg (H.g3 g p s t r) (pn hgps hstr) (nn hgst hpsr) (np hgsr hpst)
      have hgzr := rn (N g z r b_g b_z b_r ne_gz ne_gr ne_zr) fun hgzr => hr ⟨hgzr, (H.sbN hgsr), hpsr⟩
      exact hG ⟨(np hgzr hgzs), (pn (H.scN hgsr) (H.scP hzsr))⟩
    · have hgzr := rn (N g z r b_g b_z b_r ne_gz ne_gr ne_zr) fun hgzr => gneg (H.g1 g z s t r) (pn hgzs hgtr) (pp hgzt hgsr) (pn hgzr hgst)
      have hzsr := rp (N z s r b_z b_s b_r ne_zs ne_zr ne_sr) fun hzsr => apos (H.g0 g z s r) hgzs hgzr hzsr hgsr
      have hstr := rn (N s t r b_s b_t b_r ne_st ne_sr ne_tr) fun hstr => gpos (H.g3 g z s t r) (pp hgzs hstr) (np hgst hzsr) (pp hgsr hzst)
      exact not_two' he.2 (H.scP hgsr) (H.ccN hstr)

theorem core_9 (H : OM o) {n : ℕ} (N : ND o n) (g z p s r q : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_r : r < n) (b_q : q < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gr : g ≠ r) (ne_gq : g ≠ q) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zr : z ≠ r) (ne_zq : z ≠ q) (ne_ps : p ≠ s) (ne_pr : p ≠ r) (ne_pq : p ≠ q) (ne_sr : s ≠ r) (ne_sq : s ≠ q) (ne_rq : r ≠ q)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (r1 : o g s r < 0) (q1 : 0 < o g s q) (he : Cr o g s r q) (hn : ¬ Cr o r q p s) (hr : ¬ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) :
    Cr o g z r q := by
  by_contra hG
  have hgzs := hs
  have hgsr := r1
  have hgsq := q1
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
    rcases lt_or_gt_of_ne (N g r q b_g b_r b_q ne_gr ne_gq ne_rq) with hgrq | hgrq
    · have hsrq := rn (N s r q b_s b_r b_q ne_sr ne_sq ne_rq) fun hsrq => aneg (H.g0 g s r q) hgsr hgsq hsrq hgrq
      exact not_two' he.2 (H.cyN hgrq) (H.cyN hsrq)
    · have hsrq := rn (N s r q b_s b_r b_q ne_sr ne_sq ne_rq) fun hsrq => not_two he.2 (H.cyP hgrq) (H.cyP hsrq)
      rcases lt_or_gt_of_ne (N g z r b_g b_z b_r ne_gz ne_gr ne_zr) with hgzr | hgzr
      · have hgzq := rp (N g z q b_g b_z b_q ne_gz ne_gq ne_zq) fun hgzq => gpos (H.g1 g z s r q) (pp hgzs hgrq) (np hgzr hgsq) (nn hgzq hgsr)
        have hzrq := rp (N z r q b_z b_r b_q ne_zr ne_zq ne_rq) fun hzrq => hG ⟨(np hgzr hgzq), (pn (H.cyP hgrq) (H.cyN hzrq))⟩
        have hzsr := rn (N z s r b_z b_s b_r ne_zs ne_zr ne_sr) fun hzsr => gpos (H.g4 g z s r q) (nn hgzr hsrq) (np hgsr hzrq) (pp hgrq hzsr)
        have hzpr := rp (N z p r b_z b_p b_r ne_zp ne_zr ne_pr) fun hzpr => gpos (H.g2 g z p s r) (nn hgzp hzsr) (pn hgzs hzpr) (nn hgzr hzps)
        have hpsr := rn (N p s r b_p b_s b_r ne_ps ne_pr ne_sr) fun hpsr => gpos (H.g4 g z p s r) (pp hgzs hpsr) (pn hgps hzsr) (nn hgsr hzps)
        have hzsq := rp (N z s q b_z b_s b_q ne_zs ne_zq ne_sq) fun hzsq => gneg (H.g3 g z s r q) (pn hgzs hsrq) (nn hgsr hzsq) (pn hgsq hzsr)
        have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => gneg (H.g4 g z p s q) (pn hgzs hpsq) (pp hgps hzsq) (pn hgsq hzps)
        have hprq := rp (N p r q b_p b_r b_q ne_pr ne_pq ne_rq) fun hprq => gneg (H.g4 z p s r q) (pn hzpr hsrq) (nn hzsr hprq) (pn hzrq hpsr)
        exact hn ⟨(pn (H.cyP hprq) (H.cyN hsrq)), (np hpsr hpsq)⟩
      · have hgpr := rp (N g p r b_g b_p b_r ne_gp ne_gr ne_pr) fun hgpr => gpos (H.g1 g z p s r) (nn hgzp hgsr) (pn hgzs hgpr) (pp hgzr hgps)
        have hpsr := rn (N p s r b_p b_s b_r ne_ps ne_pr ne_sr) fun hpsr => hr ⟨hgzr, (H.sbN hgsr), hpsr⟩
        have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => gneg (H.g3 g p s r q) (pn hgps hsrq) (nn hgsr hpsq) (pn hgsq hpsr)
        have hprq := rp (N p r q b_p b_r b_q ne_pr ne_pq ne_rq) fun hprq => gneg (H.g4 g p s r q) (pn hgpr hsrq) (nn hgsr hprq) (pn hgrq hpsr)
        exact hn ⟨(pn (H.cyP hprq) (H.cyN hsrq)), (np hpsr hpsq)⟩

theorem core_10 (H : OM o) {n : ℕ} (N : ND o n) (g z p s q : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_q : q < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gq : g ≠ q) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zq : z ≠ q) (ne_ps : p ≠ s) (ne_pq : p ≠ q) (ne_sq : s ≠ q)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (r1 : o g s z < 0) (q1 : 0 < o g s q) (he : Cr o g s z q) (hn : ¬ Cr o z q p s) :
    False := by
  have hgzs := hs
  have hgsq := q1
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  rcases lt_or_gt_of_ne (N g z q b_g b_z b_q ne_gz ne_gq ne_zq) with hgzq | hgzq
  · have hzsq := rp (N z s q b_z b_s b_q ne_zs ne_zq ne_sq) fun hzsq => apos (H.g0 g z s q) hgzs hgzq hzsq hgsq
    exact not_two' he.2 (H.cyN hgzq) (H.sbP hzsq)
  · have hzsq := rp (N z s q b_z b_s b_q ne_zs ne_zq ne_sq) fun hzsq => not_two he.2 (H.cyP hgzq) (H.sbN hzsq)
    rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
    · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
      exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
    · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
      have hzpq := rn (N z p q b_z b_p b_q ne_zp ne_zq ne_pq) fun hzpq => gneg (H.g2 g z p s q) (np hgzp hzsq) (pp hgzs hzpq) (pn hgzq hzps)
      have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => gneg (H.g4 g z p s q) (pn hgzs hpsq) (pp hgps hzsq) (pn hgsq hzps)
      exact hn ⟨(pn (H.sbN hzpq) (H.sbP hzsq)), (np (H.cyN hzps) hpsq)⟩

theorem core_11 (H : OM o) {n : ℕ} (N : ND o n) (g z p s : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (r1 : o g s z < 0) (q1 : 0 < o g s p) (he : Cr o g s z p) :
    False := by
  have hgzs := hs
  have hgps := (H.sbP q1)
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
  exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)

theorem core_12 (H : OM o) {n : ℕ} (N : ND o n) (g z p s q : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_q : q < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gq : g ≠ q) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zq : z ≠ q) (ne_ps : p ≠ s) (ne_pq : p ≠ q) (ne_sq : s ≠ q)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (r1 : o g s p < 0) (q1 : 0 < o g s q) (he : Cr o g s p q) :
    Cr o g z p q := by
  by_contra hG
  have hgzs := hs
  have hgps := (H.sbN r1)
  have hgsq := q1
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
  rcases lt_or_gt_of_ne (N g p q b_g b_p b_q ne_gp ne_gq ne_pq) with hgpq | hgpq
  · have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => apos (H.g0 g p s q) hgps hgpq hpsq hgsq
    exact not_two' he.2 (H.cyN hgpq) (H.sbP hpsq)
  · have hgzq := rp (N g z q b_g b_z b_q ne_gz ne_gq ne_zq) fun hgzq => gneg (H.g1 g z p s q) (np hgzp hgsq) (pp hgzs hgpq) (np hgzq hgps)
    have hpsq := rp (N p s q b_p b_s b_q ne_ps ne_pq ne_sq) fun hpsq => not_two he.2 (H.cyP hgpq) (H.sbN hpsq)
    have hzpq := rn (N z p q b_z b_p b_q ne_zp ne_zq ne_pq) fun hzpq => gneg (H.g3 g z p s q) (np hgzp hpsq) (pp hgps hzpq) (pn hgpq hzps)
    exact hG ⟨(np hgzp hgzq), (pn (H.cyP hgpq) (H.cyN hzpq))⟩

theorem core_13 (H : OM o) {n : ℕ} (N : ND o n) (g z p s r : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (r1 : o g s r < 0) (q1 : 0 < o g s p) (he : Cr o g s r p) (hr : ¬ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) :
    Cr o g z r p := by
  by_contra hG
  have hgzs := hs
  have hgps := (H.sbP q1)
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
  exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)

theorem hp_cl (H : OM o) {n : ℕ} (N : ND o n) (g w z s t : ℕ)
    (b_g : g < n) (b_w : w < n) (b_t : t < n)
    (ne_gw : g ≠ w) (ne_gt : g ≠ t) (ne_wt : w ≠ t)
    (h1 : 0 < o g w z) (h2 : 0 < o g w s) (h3 : 0 < o g z t) (h4 : 0 < o g t s) (h5 : 0 < o g z s) :
    0 < o g w t := by
  refine (lt_or_gt_of_ne (N g w t b_g b_w b_t ne_gw ne_gt ne_wt)).resolve_left fun hG => ?_
  have hgwz := h1
  have hgws := h2
  have hgzt := h3
  have hgst := (H.sbP h4)
  have hgzs := h5
  have hgwt := hG
  exact gneg (H.g1 g w z s t) (pn hgwz hgst) (pp hgws hgzt) (np hgwt hgzs)

theorem hp_cl' (H : OM o) {n : ℕ} (N : ND o n) (g w z s t : ℕ)
    (b_g : g < n) (b_w : w < n) (b_t : t < n)
    (ne_gw : g ≠ w) (ne_gt : g ≠ t) (ne_wt : w ≠ t)
    (h1 : o g w z < 0) (h2 : o g w s < 0) (h3 : 0 < o g z t) (h4 : 0 < o g t s) (h5 : 0 < o g z s) :
    o g w t < 0 := by
  refine (lt_or_gt_of_ne (N g w t b_g b_w b_t ne_gw ne_gt ne_wt)).resolve_right fun hG => ?_
  have hgwz := h1
  have hgws := h2
  have hgzt := h3
  have hgst := (H.sbP h4)
  have hgzs := h5
  have hgwt := hG
  exact gpos (H.g1 g w z s t) (nn hgwz hgst) (np hgws hgzt) (pp hgwt hgzs)

theorem hp_end (H : OM o) {n : ℕ} (N : ND o n) (g w z p s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_wp : w ≠ p) (ne_ws : w ≠ s) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (h1 : 0 < o g w z) :
    0 < o g w p ∨ 0 < o g w s := by
  by_contra hG
  have hgwz := h1
  have hgwp := rn (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) fun hgwp => hG (Or.inl hgwp)
  have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => hG (Or.inr hgws)
  rcases lt_or_gt_of_ne (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) with hgzp | hgzp
  · have hgzs := rp (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two' hc.1 hgzp hgzs
    have hgps := rn (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gpos (H.g1 g w z p s) (pp hgwz hgps) (np hgwp hgzs) (nn hgws hgzp)
    have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hgzs := rn (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two hc.1 hgzp hgzs
    have hgps := rp (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gneg (H.g1 g w z p s) (pn hgwz hgps) (nn hgwp hgzs) (np hgws hgzp)
    have hzps := rp (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => apos (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two hc.2 (H.cyP hgps) (H.cyP hzps)

theorem hp_endp (H : OM o) {n : ℕ} (N : ND o n) (g w z s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_zs : z ≠ s)
    (hc : Cr o g z w s) (h1 : 0 < o g w z) :
    0 < o g w s := by
  refine (lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws)).resolve_left fun hG => ?_
  have hgwz := h1
  have hgws := hG
  have hgzs := rp (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two' hc.1 (H.sbP hgwz) hgzs
  have hwzs := rp (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => apos (H.g0 g w z s) hgwz hgws hwzs hgzs
  exact not_two' hc.2 (H.cyN hgws) (H.sbP hwzs)

end OMA.P156193

end

/-! ### Part: GB -/

section

namespace OMA.P156193
variable {o : ℕ → ℕ → ℕ → ℝ}

theorem tri_cl (H : OM o) {n : ℕ} (N : ND o n) (g w v z p s t : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_p : p < n) (b_s : s < n) (b_t : t < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_gt : g ≠ t) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_wt : w ≠ t) (ne_vz : v ≠ z) (ne_vs : v ≠ s) (ne_vt : v ≠ t) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_zt : z ≠ t) (ne_ps : p ≠ s) (ne_st : s ≠ t)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) :
    In o t g w v := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hpst := t3
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
    exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
  · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
    have hzst := rp (N z s t b_z b_s b_t ne_zs ne_zt ne_st) fun hzst => gpos (H.g4 g z p s t) (pp hgzs hpst) (pn hgps hzst) (nn hgst hzps)
    rcases lt_or_gt_of_ne (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) with hgwz | hgwz
    · have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
      have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n31 hgwz (H.saN hgvz)
      have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
      rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
      · have hgwt := rn (N g w t b_g b_w b_t ne_gw ne_gt ne_wt) fun hgwt => gpos (H.g1 g w z s t) (nn hgwz hgst) (np hgws hgzt) (pp hgwt hgzs)
        have hgvt := rp (N g v t b_g b_v b_t ne_gv ne_gt ne_vt) fun hgvt => gneg (H.g1 g w v z t) (np hgwv hgzt) (nn hgwz hgvt) (np hgwt hgvz)
        have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n21 hgws hwvs
        have hwvt := rp (N w v t b_w b_v b_t ne_wv ne_wt ne_vt) fun hwvt => hG (Or.inr ⟨hgwt, hwvt, (H.saP hgvt)⟩)
        have hwzt := rp (N w z t b_w b_z b_t ne_wz ne_wt ne_zt) fun hwzt => gpos (H.g2 g w v z t) (nn hgwv hwzt) (np hgwz hwvt) (nn hgwt hwvz)
        have hwst := rp (N w s t b_w b_s b_t ne_ws ne_wt ne_st) fun hwst => gpos (H.g2 g w v s t) (nn hgwv hwst) (np hgws hwvt) (nn hgwt hwvs)
        exact gneg (H.g5 g w z s t) (np hgwt hzst) (pp hgzt hwst) (np hgst hwzt)
      · have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n12 hgws hwvs
        have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
        exact i2.n13 hgws (H.saP hgvs)
    · have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
      have hgvz := rn (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n13 hgwz (H.saP hgvz)
      have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
      rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
      · have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gpos (H.g1 g w v z s) (pp hgwv hgzs) (pn hgwz hgvs) (nn hgws hgvz)
        have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
        exact i2.n21 hgws hwvs
      · have hgwt := rp (N g w t b_g b_w b_t ne_gw ne_gt ne_wt) fun hgwt => gneg (H.g1 g w z s t) (pn hgwz hgst) (pp hgws hgzt) (np hgwt hgzs)
        have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n12 hgws hwvs
        have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => i2.n13 hgws (H.saP hgvs)
        have hgvt := rn (N g v t b_g b_v b_t ne_gv ne_gt ne_vt) fun hgvt => gneg (H.g1 g w v s t) (pn hgwv hgst) (pp hgws hgvt) (pn hgwt hgvs)
        have hwvt := rn (N w v t b_w b_v b_t ne_wv ne_wt ne_vt) fun hwvt => hG (Or.inl ⟨hgwt, hwvt, (H.saN hgvt)⟩)
        have hwzt := rn (N w z t b_w b_z b_t ne_wz ne_wt ne_zt) fun hwzt => gpos (H.g2 g w v z t) (pp hgwv hwzt) (pn hgwz hwvt) (pp hgwt hwvz)
        have hwst := rn (N w s t b_w b_s b_t ne_ws ne_wt ne_st) fun hwst => gpos (H.g2 g w v s t) (pp hgwv hwst) (pn hgws hwvt) (pp hgwt hwvs)
        exact gpos (H.g5 g w z s t) (pp hgwt hzst) (pn hgzt hwst) (nn hgst hwzt)

theorem tri_cl_w (H : OM o) {n : ℕ} (N : ND o n) (g w v z s t : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n) (b_t : t < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_gt : g ≠ t) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_wt : w ≠ t) (ne_vz : v ≠ z) (ne_vs : v ≠ s) (ne_vt : v ≠ t)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z w s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o w s t) :
    In o t g w v := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hwst := t3
  have hgwz := rp (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) fun hgwz => not_two hc.1 (H.sbN hgwz) hgzs
  have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
  have hgvz := rn (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n13 hgwz (H.saP hgvz)
  have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
  rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
  · have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gpos (H.g1 g w v z s) (pp hgwv hgzs) (pn hgwz hgvs) (nn hgws hgvz)
    have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
    exact i2.n21 hgws hwvs
  · have hgwt := rp (N g w t b_g b_w b_t ne_gw ne_gt ne_wt) fun hgwt => gneg (H.g1 g w z s t) (pn hgwz hgst) (pp hgws hgzt) (np hgwt hgzs)
    have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n12 hgws hwvs
    have hwvt := rp (N w v t b_w b_v b_t ne_wv ne_wt ne_vt) fun hwvt => gpos (H.g2 g w v s t) (pp hgwv hwst) (pn hgws hwvt) (pp hgwt hwvs)
    have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => i2.n13 hgws (H.saP hgvs)
    have hgvt := rn (N g v t b_g b_v b_t ne_gv ne_gt ne_vt) fun hgvt => gneg (H.g1 g w v s t) (pn hgwv hgst) (pp hgws hgvt) (pn hgwt hgvs)
    exact hG (Or.inl ⟨hgwt, hwvt, (H.saN hgvt)⟩)

theorem tri_cl_v (H : OM o) {n : ℕ} (N : ND o n) (g w v z s t : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n) (b_t : t < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_gt : g ≠ t) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_wt : w ≠ t) (ne_vz : v ≠ z) (ne_vs : v ≠ s) (ne_vt : v ≠ t)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z v s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o v s t) :
    In o t g w v := by
  by_contra hG
  have hgzs := hs
  have hgzt := t1
  have hgst := (H.sbP t2)
  have hvst := t3
  have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => not_two hc.1 (H.sbN hgvz) hgzs
  have hgwz := rn (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) fun hgwz => i1.n13 hgwz (H.saP hgvz)
  have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
  have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
  rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
  · have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gneg (H.g1 g w v z s) (np hgwv hgzs) (nn hgwz hgvs) (np hgws hgvz)
    have hgwt := rn (N g w t b_g b_w b_t ne_gw ne_gt ne_wt) fun hgwt => gpos (H.g1 g w z s t) (nn hgwz hgst) (np hgws hgzt) (pp hgwt hgzs)
    have hgvt := rp (N g v t b_g b_v b_t ne_gv ne_gt ne_vt) fun hgvt => gneg (H.g1 g w v z t) (np hgwv hgzt) (nn hgwz hgvt) (np hgwt hgvz)
    have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n21 hgws hwvs
    have hwvt := rn (N w v t b_w b_v b_t ne_wv ne_wt ne_vt) fun hwvt => gneg (H.g3 g w v s t) (np hgwv hvst) (pp hgvs hwvt) (pn hgvt hwvs)
    exact hG (Or.inr ⟨hgwt, hwvt, (H.saP hgvt)⟩)
  · have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n12 hgws hwvs
    have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
    exact i2.n13 hgws (H.saP hgvs)

theorem tri_cl_tw_pp (H : OM o) {n : ℕ} (N : ND o n) (g w v z p s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_vz : v ≠ z) (ne_vs : v ≠ s)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z w) (t2 : 0 < o g w s) (t3 : 0 < o p s w) :
    False := by
  have hgwz := (H.sbP t1)
  have hgws := t2
  have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
  have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n31 hgwz (H.saN hgvz)
  have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
  have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => i2.n12 hgws hwvs
  have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
  exact i2.n13 hgws (H.saP hgvs)

theorem tri_cl_tw_pv (H : OM o) {n : ℕ} (N : ND o n) (g w v z s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_vz : v ≠ z) (ne_vs : v ≠ s)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z v s) (hs : 0 < o g z s) (t1 : 0 < o g z w) (t2 : 0 < o g w s) (t3 : 0 < o v s w) :
    False := by
  have hgwz := (H.sbP t1)
  have hgws := t2
  have hwvs := (H.ccP t3)
  have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
  have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n31 hgwz (H.saN hgvz)
  have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
  have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
  exact i2.n13 hgws (H.saP hgvs)

theorem tri_cl_tv_pp (H : OM o) {n : ℕ} (N : ND o n) (g w v z p s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_vz : v ≠ z) (ne_vs : v ≠ s)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z v) (t2 : 0 < o g v s) (t3 : 0 < o p s v) :
    False := by
  have hgvz := (H.sbP t1)
  have hgvs := t2
  have hgwz := rp (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) fun hgwz => i1.n31 hgwz (H.saN hgvz)
  have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
  have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
  have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => i2.n13 hgws (H.saP hgvs)
  have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
  exact i2.n21 hgws hwvs

theorem tri_cl_tv_pw (H : OM o) {n : ℕ} (N : ND o n) (g w v z s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_vz : v ≠ z)
    (i1 : In o z g w v) (i2 : In o s g w v) (hc : Cr o g z w s) (hs : 0 < o g z s) (t1 : 0 < o g z v) (t2 : 0 < o g v s) (t3 : 0 < o w s v) :
    False := by
  have hgvz := (H.sbP t1)
  have hgvs := t2
  have hwvs := (H.sbP t3)
  have hgwz := rp (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) fun hgwz => i1.n31 hgwz (H.saN hgvz)
  have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
  have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
  have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
  exact i2.n12 hgws hwvs

theorem tri_end (H : OM o) {n : ℕ} (N : ND o n) (g w v z p s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_wp : w ≠ p) (ne_ws : w ≠ s) (ne_vz : v ≠ z) (ne_vp : v ≠ p) (ne_vs : v ≠ s) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (i1 : In o z g w v) (hc : Cr o g z p s) (n1 : ¬ Cr o g w p s) (n2 : ¬ Cr o g v p s) (m1 : ¬ In o p g w v) (m2 : ¬ In o s g w v) :
    False := by
  rcases lt_or_gt_of_ne (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) with hgwz | hgwz
  · have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
    have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n31 hgwz (H.saN hgvz)
    have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
    rcases lt_or_gt_of_ne (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) with hgzp | hgzp
    · have hgzs := rp (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two' hc.1 hgzp hgzs
      rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
      · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
        exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
      · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
        rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
        · have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gneg (H.g1 g w v z s) (np hgwv hgzs) (nn hgwz hgvs) (np hgws hgvz)
          have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => m2 (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
          have hwzs := rp (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gpos (H.g2 g w v z s) (nn hgwv hwzs) (np hgwz hwvs) (nn hgws hwvz)
          have hvzs := rn (N v z s b_v b_z b_s ne_vz ne_vs ne_zs) fun hvzs => gneg (H.g3 g w v z s) (np hgwv hvzs) (pp hgvz hwvs) (pn hgvs hwvz)
          have hwzp := rn (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g3 g w z p s) (nn hgwz hzps) (np hgzp hwzs) (pp hgzs hwzp)
          have hwps := rp (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => gpos (H.g5 g w z p s) (nn hgws hzps) (pn hgzs hwps) (pp hgps hwzs)
          have hvps := rn (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gneg (H.g5 g v z p s) (pn hgvs hzps) (pp hgzs hvps) (pn hgps hvzs)
          have hwvp := rn (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => gneg (H.g1 w v z p s) (np hwvz hwps) (pp hwvp hwzs) (pn hwvs hwzp)
          have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
          have hgwp := rn (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) fun hgwp => gpos (H.g1 g w v z p) (nn hgwv hgzp) (np hgwz hgvp) (pp hgwp hgvz)
          exact m1 (Or.inr ⟨hgwp, hwvp, (H.saP hgvp)⟩)
        · have hgwp := rn (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) fun hgwp => gneg (H.g1 g w z p s) (np hgwz hgps) (pp hgwp hgzs) (pn hgws hgzp)
          have hwps := rp (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => n1 ⟨(np hgwp hgws), (pn (H.cyP hgps) (H.cyN hwps))⟩
          have hwzp := rn (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g4 g w z p s) (nn hgwp hzps) (np hgzp hwps) (pp hgps hwzp)
          have hwvp := rn (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => gpos (H.g2 g w v z p) (nn hgwv hwzp) (np hgwz hwvp) (nn hgwp hwvz)
          have hvzp := rp (N v z p b_v b_z b_p ne_vz ne_vp ne_zp) fun hvzp => gpos (H.g4 g w v z p) (nn hgwz hvzp) (pn hgvz hwzp) (nn hgzp hwvz)
          have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gneg (H.g2 g w v p s) (np hgwv hwps) (nn hgwp hwvs) (pn hgws hwvp)
          have hvps := rn (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gpos (H.g4 w v z p s) (nn hwvp hzps) (np hwzp hvps) (pp hwps hvzp)
          have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
          have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
          exact m1 (Or.inr ⟨hgwp, hwvp, (H.saP hgvp)⟩)
    · have hgzs := rn (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two hc.1 hgzp hgzs
      rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
      · have hzps := rp (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
        rcases lt_or_gt_of_ne (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) with hgwp | hgwp
        · have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => gneg (H.g1 g w v z p) (np hgwv hgzp) (nn hgwz hgvp) (np hgwp hgvz)
          have hwvp := rp (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => m1 (Or.inr ⟨hgwp, hwvp, (H.saP hgvp)⟩)
          have hwzp := rp (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g2 g w v z p) (nn hgwv hwzp) (np hgwz hwvp) (nn hgwp hwvz)
          have hvzp := rn (N v z p b_v b_z b_p ne_vz ne_vp ne_zp) fun hvzp => gneg (H.g3 g w v z p) (np hgwv hvzp) (pp hgvz hwvp) (pn hgvp hwvz)
          have hwzs := rn (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gneg (H.g3 g w z p s) (np hgwz hzps) (pp hgzp hwzs) (np hgzs hwzp)
          have hwps := rn (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => gneg (H.g4 g w z p s) (np hgwp hzps) (pp hgzp hwps) (np hgps hwzp)
          have hvps := rp (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gpos (H.g4 g v z p s) (pp hgvp hzps) (pn hgzp hvps) (nn hgps hvzp)
          have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gpos (H.g1 w v z p s) (nn hwvz hwps) (pn hwvp hwzs) (pp hwvs hwzp)
          have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
          have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gpos (H.g1 g w v z s) (nn hgwv hgzs) (np hgwz hgvs) (pp hgws hgvz)
          exact m2 (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
        · have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gpos (H.g1 g w z p s) (nn hgwz hgps) (pn hgwp hgzs) (pp hgws hgzp)
          have hwps := rn (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => n1 ⟨(pn hgwp hgws), (np (H.cyN hgps) (H.cyP hwps))⟩
          have hwzp := rp (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g4 g w z p s) (pp hgwp hzps) (pn hgzp hwps) (nn hgps hwzp)
          have hwvp := rp (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => gneg (H.g2 g w v z p) (np hgwv hwzp) (nn hgwz hwvp) (pn hgwp hwvz)
          have hvzp := rn (N v z p b_v b_z b_p ne_vz ne_vp ne_zp) fun hvzp => gneg (H.g4 g w v z p) (np hgwz hvzp) (pp hgvz hwzp) (pn hgzp hwvz)
          have hwzs := rn (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gneg (H.g3 g w z p s) (np hgwz hzps) (pp hgzp hwzs) (np hgzs hwzp)
          have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gpos (H.g2 g w v z s) (nn hgwv hwzs) (np hgwz hwvs) (nn hgws hwvz)
          have hvps := rp (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gpos (H.g4 w v z p s) (pp hwvp hzps) (pn hwzp hvps) (nn hwps hvzp)
          have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => aneg (H.g0 g w v p) hgwv hgwp hwvp hgvp
          have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
          exact m2 (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
      · have hzps := rp (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => apos (H.g0 g z p s) hgzp hgzs hzps hgps
        exact not_two hc.2 (H.cyP hgps) (H.cyP hzps)
  · have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
    have hgvz := rn (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n13 hgwz (H.saP hgvz)
    have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
    rcases lt_or_gt_of_ne (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) with hgzp | hgzp
    · have hgzs := rp (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two' hc.1 hgzp hgzs
      rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
      · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
        exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
      · have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two hc.2 (H.cyP hgps) (H.cyP hzps)
        rcases lt_or_gt_of_ne (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) with hgwp | hgwp
        · have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gpos (H.g1 g w z p s) (pp hgwz hgps) (np hgwp hgzs) (nn hgws hgzp)
          have hwps := rp (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => n1 ⟨(np hgwp hgws), (pn (H.cyP hgps) (H.cyN hwps))⟩
          have hwzp := rn (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g4 g w z p s) (nn hgwp hzps) (np hgzp hwps) (pp hgps hwzp)
          have hwvp := rn (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => gneg (H.g2 g w v z p) (pn hgwv hwzp) (pp hgwz hwvp) (np hgwp hwvz)
          have hvzp := rp (N v z p b_v b_z b_p ne_vz ne_vp ne_zp) fun hvzp => gneg (H.g4 g w v z p) (pn hgwz hvzp) (nn hgvz hwzp) (np hgzp hwvz)
          have hwzs := rp (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gneg (H.g3 g w z p s) (pn hgwz hzps) (nn hgzp hwzs) (pn hgzs hwzp)
          have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gpos (H.g2 g w v z s) (pp hgwv hwzs) (pn hgwz hwvs) (pp hgws hwvz)
          have hvps := rn (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gpos (H.g4 w v z p s) (nn hwvp hzps) (np hwzp hvps) (pp hwps hvzp)
          have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => apos (H.g0 g w v p) hgwv hgwp hwvp hgvp
          have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
          exact m2 (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)
        · have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => gneg (H.g1 g w v z p) (pn hgwv hgzp) (pp hgwz hgvp) (pn hgwp hgvz)
          have hwvp := rn (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => m1 (Or.inl ⟨hgwp, hwvp, (H.saN hgvp)⟩)
          have hwzp := rn (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g2 g w v z p) (pp hgwv hwzp) (pn hgwz hwvp) (pp hgwp hwvz)
          have hvzp := rp (N v z p b_v b_z b_p ne_vz ne_vp ne_zp) fun hvzp => gneg (H.g3 g w v z p) (pn hgwv hvzp) (nn hgvz hwvp) (np hgvp hwvz)
          have hwzs := rp (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gneg (H.g3 g w z p s) (pn hgwz hzps) (nn hgzp hwzs) (pn hgzs hwzp)
          have hwps := rp (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => gneg (H.g4 g w z p s) (pn hgwp hzps) (nn hgzp hwps) (pn hgps hwzp)
          have hvps := rn (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gpos (H.g4 g v z p s) (nn hgvp hzps) (np hgzp hvps) (pp hgps hvzp)
          have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gpos (H.g1 w v z p s) (pp hwvz hwps) (np hwvp hwzs) (nn hwvs hwzp)
          have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
          have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gpos (H.g1 g w v z s) (pp hgwv hgzs) (pn hgwz hgvs) (nn hgws hgvz)
          exact m2 (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)
    · have hgzs := rn (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two hc.1 hgzp hgzs
      rcases lt_or_gt_of_ne (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) with hgps | hgps
      · have hzps := rp (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => not_two' hc.2 (H.cyN hgps) (H.cyN hzps)
        rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
        · have hgwp := rp (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) fun hgwp => gneg (H.g1 g w z p s) (pn hgwz hgps) (nn hgwp hgzs) (np hgws hgzp)
          have hwps := rn (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => n1 ⟨(pn hgwp hgws), (np (H.cyN hgps) (H.cyP hwps))⟩
          have hwzp := rp (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g4 g w z p s) (pp hgwp hzps) (pn hgzp hwps) (nn hgps hwzp)
          have hwvp := rp (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => gpos (H.g2 g w v z p) (pp hgwv hwzp) (pn hgwz hwvp) (pp hgwp hwvz)
          have hvzp := rn (N v z p b_v b_z b_p ne_vz ne_vp ne_zp) fun hvzp => gpos (H.g4 g w v z p) (pp hgwz hvzp) (np hgvz hwzp) (pp hgzp hwvz)
          have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gneg (H.g2 g w v p s) (pn hgwv hwps) (pp hgwp hwvs) (np hgws hwvp)
          have hvps := rp (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gpos (H.g4 w v z p s) (pp hwvp hzps) (pn hwzp hvps) (nn hwps hvzp)
          have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
          have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
          exact m1 (Or.inl ⟨hgwp, hwvp, (H.saN hgvp)⟩)
        · have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gneg (H.g1 g w v z s) (pn hgwv hgzs) (pp hgwz hgvs) (pn hgws hgvz)
          have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => m2 (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)
          have hwzs := rn (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gpos (H.g2 g w v z s) (pp hgwv hwzs) (pn hgwz hwvs) (pp hgws hwvz)
          have hvzs := rp (N v z s b_v b_z b_s ne_vz ne_vs ne_zs) fun hvzs => gneg (H.g3 g w v z s) (pn hgwv hvzs) (nn hgvz hwvs) (np hgvs hwvz)
          have hwzp := rp (N w z p b_w b_z b_p ne_wz ne_wp ne_zp) fun hwzp => gpos (H.g3 g w z p s) (pp hgwz hzps) (pn hgzp hwzs) (nn hgzs hwzp)
          have hwps := rn (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) fun hwps => gpos (H.g5 g w z p s) (pp hgws hzps) (np hgzs hwps) (nn hgps hwzs)
          have hvps := rp (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => gneg (H.g5 g v z p s) (np hgvs hzps) (nn hgzs hvps) (np hgps hvzs)
          have hwvp := rp (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) fun hwvp => gneg (H.g1 w v z p s) (pn hwvz hwps) (nn hwvp hwzs) (np hwvs hwzp)
          have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
          have hgwp := rp (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) fun hgwp => gpos (H.g1 g w v z p) (pp hgwv hgzp) (pn hgwz hgvp) (nn hgwp hgvz)
          exact m1 (Or.inl ⟨hgwp, hwvp, (H.saN hgvp)⟩)
      · have hzps := rp (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => apos (H.g0 g z p s) hgzp hgzs hzps hgps
        exact not_two hc.2 (H.cyP hgps) (H.cyP hzps)

theorem tri_end_w (H : OM o) {n : ℕ} (N : ND o n) (g w v z s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_vz : v ≠ z) (ne_vs : v ≠ s) (ne_zs : z ≠ s)
    (i1 : In o z g w v) (hc : Cr o g z w s) (n2 : ¬ Cr o g v w s) :
    In o s g w v := by
  by_contra hG
  rcases lt_or_gt_of_ne (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) with hgwz | hgwz
  · have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
    have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n31 hgwz (H.saN hgvz)
    have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
    have hgzs := rn (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two hc.1 (H.sbN hgwz) hgzs
    rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
    · have hwzs := rn (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => not_two' hc.2 (H.cyN hgws) (H.sbP hwzs)
      have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gpos (H.g2 g w v z s) (nn hgwv hwzs) (np hgwz hwvs) (nn hgws hwvz)
      have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(pn (H.sbN hgwv) hgvs), (np (H.cyN hgws) (H.sbN hwvs))⟩
      exact hG (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
    · have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gpos (H.g1 g w v z s) (nn hgwv hgzs) (np hgwz hgvs) (pp hgws hgvz)
      have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
      have hwzs := rn (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gneg (H.g2 g w v z s) (np hgwv hwzs) (nn hgwz hwvs) (pn hgws hwvz)
      exact not_two hc.2 (H.cyP hgws) (H.sbN hwzs)
  · have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
    have hgvz := rn (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n13 hgwz (H.saP hgvz)
    have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
    have hgzs := rp (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two' hc.1 (H.sbP hgwz) hgzs
    rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
    · have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gpos (H.g1 g w v z s) (pp hgwv hgzs) (pn hgwz hgvs) (nn hgws hgvz)
      have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
      have hwzs := rp (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => gneg (H.g2 g w v z s) (pn hgwv hwzs) (pp hgwz hwvs) (np hgws hwvz)
      exact not_two' hc.2 (H.cyN hgws) (H.sbP hwzs)
    · have hwzs := rp (N w z s b_w b_z b_s ne_wz ne_ws ne_zs) fun hwzs => not_two hc.2 (H.cyP hgws) (H.sbN hwzs)
      have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gpos (H.g2 g w v z s) (pp hgwv hwzs) (pn hgwz hwvs) (pp hgws hwvz)
      have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(np (H.sbP hgwv) hgvs), (pn (H.cyP hgws) (H.sbP hwvs))⟩
      exact hG (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)

theorem tri_end_v (H : OM o) {n : ℕ} (N : ND o n) (g w v z s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_ws : w ≠ s) (ne_vz : v ≠ z) (ne_vs : v ≠ s) (ne_zs : z ≠ s)
    (i1 : In o z g w v) (hc : Cr o g z v s) (n1 : ¬ Cr o g w v s) :
    In o s g w v := by
  by_contra hG
  rcases lt_or_gt_of_ne (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) with hgwz | hgwz
  · have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n21 hgwz hwvz
    have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n31 hgwz (H.saN hgvz)
    have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
    have hgzs := rp (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two' hc.1 (H.sbP hgvz) hgzs
    rcases lt_or_gt_of_ne (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) with hgvs | hgvs
    · have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gneg (H.g1 g w v z s) (np hgwv hgzs) (nn hgwz hgvs) (np hgws hgvz)
      have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => aneg (H.g0 g w v s) hgwv hgws hwvs hgvs
      have hvzs := rp (N v z s b_v b_z b_s ne_vz ne_vs ne_zs) fun hvzs => gpos (H.g3 g w v z s) (nn hgwv hvzs) (pn hgvz hwvs) (nn hgvs hwvz)
      exact not_two' hc.2 (H.cyN hgvs) (H.sbP hvzs)
    · have hvzs := rp (N v z s b_v b_z b_s ne_vz ne_vs ne_zs) fun hvzs => not_two hc.2 (H.cyP hgvs) (H.sbN hvzs)
      have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gneg (H.g3 g w v z s) (np hgwv hvzs) (pp hgvz hwvs) (pn hgvs hwvz)
      have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => n1 ⟨(np hgwv hgws), (pn (H.cyP hgvs) (H.cyN hwvs))⟩
      exact hG (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
  · have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => i1.n12 hgwz hwvz
    have hgvz := rn (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => i1.n13 hgwz (H.saP hgvz)
    have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
    have hgzs := rn (N g z s b_g b_z b_s ne_gz ne_gs ne_zs) fun hgzs => not_two hc.1 (H.sbN hgvz) hgzs
    rcases lt_or_gt_of_ne (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) with hgvs | hgvs
    · have hvzs := rn (N v z s b_v b_z b_s ne_vz ne_vs ne_zs) fun hvzs => not_two' hc.2 (H.cyN hgvs) (H.sbP hvzs)
      have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => gneg (H.g3 g w v z s) (pn hgwv hvzs) (nn hgvz hwvs) (np hgvs hwvz)
      have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => n1 ⟨(pn hgwv hgws), (np (H.cyN hgvs) (H.cyP hwvs))⟩
      exact hG (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)
    · have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gneg (H.g1 g w v z s) (pn hgwv hgzs) (pp hgwz hgvs) (pn hgws hgvz)
      have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
      have hvzs := rn (N v z s b_v b_z b_s ne_vz ne_vs ne_zs) fun hvzs => gpos (H.g3 g w v z s) (pp hgwv hvzs) (np hgvz hwvs) (pp hgvs hwvz)
      exact not_two hc.2 (H.cyP hgvs) (H.sbN hvzs)

theorem tri_end_wv (H : OM o) {n : ℕ} (N : ND o n) (g w v z : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_z : z < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gz : g ≠ z) (ne_wv : w ≠ v) (ne_wz : w ≠ z) (ne_vz : v ≠ z)
    (i1 : In o z g w v) (hc : Cr o g z w v) :
    False := by
  rcases lt_or_gt_of_ne (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) with hgwv | hgwv
  · have hwvz := rp (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => not_two' hc.2 (H.cyN hgwv) hwvz
    have hgwz := rp (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) fun hgwz => i1.n21 hgwz hwvz
    have hgvz := rp (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => aneg (H.g0 g w v z) hgwv hgwz hwvz hgvz
    exact i1.n13 hgwz (H.saP hgvz)
  · have hwvz := rn (N w v z b_w b_v b_z ne_wv ne_wz ne_vz) fun hwvz => not_two hc.2 (H.cyP hgwv) hwvz
    have hgwz := rn (N g w z b_g b_w b_z ne_gw ne_gz ne_wz) fun hgwz => i1.n12 hgwz hwvz
    have hgvz := rn (N g v z b_g b_v b_z ne_gv ne_gz ne_vz) fun hgvz => apos (H.g0 g w v z) hgwv hgwz hwvz hgvz
    exact i1.n31 hgwz (H.saN hgvz)

theorem side_end (H : OM o) {n : ℕ} (N : ND o n) (g w v p s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_p : p < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_wp : w ≠ p) (ne_ws : w ≠ s) (ne_vp : v ≠ p) (ne_vs : v ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o w v p s) (n1 : ¬ Cr o g w p s) (n2 : ¬ Cr o g v p s) (m1 : ¬ In o p g w v) (m2 : ¬ In o s g w v) :
    False := by
  rcases lt_or_gt_of_ne (N w v p b_w b_v b_p ne_wv ne_wp ne_vp) with hwvp | hwvp
  · have hwvs := rp (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => not_two' hc.1 hwvp hwvs
    rcases lt_or_gt_of_ne (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) with hwps | hwps
    · have hvps := rn (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => aneg (H.g0 w v p s) hwvp hwvs hvps hwps
      exact not_two' hc.2 (H.cyN hwps) (H.cyN hvps)
    · have hvps := rn (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => not_two hc.2 (H.cyP hwps) (H.cyP hvps)
      rcases lt_or_gt_of_ne (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) with hgwp | hgwp
      · have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => m1 (Or.inr ⟨hgwp, hwvp, (H.saP hgvp)⟩)
        have hgps := rp (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gpos (H.g4 g w v p s) (nn hgwp hvps) (np hgvp hwps) (nn hgps hwvp)
        have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
        have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => gpos (H.g3 g w v p s) (nn hgwv hvps) (np hgvp hwvs) (nn hgvs hwvp)
        have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gpos (H.g2 g w v p s) (pp hgwv hwps) (np hgwp hwvs) (nn hgws hwvp)
        exact m2 (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)
      · rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
        · have hgps := rp (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => n1 ⟨(pn hgwp hgws), (np (H.cyN hgps) (H.cyP hwps))⟩
          have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => gneg (H.g4 g w v p s) (pn hgwp hvps) (pp hgvp hwps) (pn hgps hwvp)
          have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gpos (H.g5 g w v p s) (nn hgws hvps) (np hgvs hwps) (pp hgps hwvs)
          exact n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
        · have hgwv := rp (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => gneg (H.g2 g w v p s) (np hgwv hwps) (pp hgwp hwvs) (pn hgws hwvp)
          have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => m2 (Or.inl ⟨hgws, hwvs, (H.saN hgvs)⟩)
          have hgvp := rn (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => gneg (H.g3 g w v p s) (pn hgwv hvps) (pp hgvp hwvs) (pn hgvs hwvp)
          have hgps := rp (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gneg (H.g1 g w v p s) (pn hgwv hgps) (pp hgwp hgvs) (pn hgws hgvp)
          exact n2 ⟨(np hgvp hgvs), (pn (H.cyP hgps) (H.cyN hvps))⟩
  · have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => not_two hc.1 hwvp hwvs
    rcases lt_or_gt_of_ne (N w p s b_w b_p b_s ne_wp ne_ws ne_ps) with hwps | hwps
    · have hvps := rp (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => not_two' hc.2 (H.cyN hwps) (H.cyN hvps)
      rcases lt_or_gt_of_ne (N g w p b_g b_w b_p ne_gw ne_gp ne_wp) with hgwp | hgwp
      · rcases lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) with hgws | hgws
        · have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => gneg (H.g2 g w v p s) (pn hgwv hwps) (nn hgwp hwvs) (np hgws hwvp)
          have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => m2 (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
          have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => gneg (H.g3 g w v p s) (np hgwv hvps) (nn hgvp hwvs) (np hgvs hwvp)
          have hgps := rn (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gneg (H.g1 g w v p s) (np hgwv hgps) (nn hgwp hgvs) (np hgws hgvp)
          exact n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
        · have hgps := rn (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => n1 ⟨(np hgwp hgws), (pn (H.cyP hgps) (H.cyN hwps))⟩
          have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => gneg (H.g4 g w v p s) (np hgwp hvps) (nn hgvp hwps) (np hgps hwvp)
          have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => gpos (H.g5 g w v p s) (pp hgws hvps) (pn hgvs hwps) (nn hgps hwvs)
          exact n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
      · have hgvp := rp (N g v p b_g b_v b_p ne_gv ne_gp ne_vp) fun hgvp => m1 (Or.inl ⟨hgwp, hwvp, (H.saN hgvp)⟩)
        have hgps := rn (N g p s b_g b_p b_s ne_gp ne_gs ne_ps) fun hgps => gpos (H.g4 g w v p s) (pp hgwp hvps) (pn hgvp hwps) (pp hgps hwvp)
        have hgvs := rp (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => n2 ⟨(pn hgvp hgvs), (np (H.cyN hgps) (H.cyP hvps))⟩
        have hgwv := rn (N g w v b_g b_w b_v ne_gw ne_gv ne_wv) fun hgwv => gpos (H.g3 g w v p s) (pp hgwv hvps) (pn hgvp hwvs) (pp hgvs hwvp)
        have hgws := rn (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => gpos (H.g2 g w v p s) (nn hgwv hwps) (pn hgwp hwvs) (pp hgws hwvp)
        exact m2 (Or.inr ⟨hgws, hwvs, (H.saP hgvs)⟩)
    · have hvps := rp (N v p s b_v b_p b_s ne_vp ne_vs ne_ps) fun hvps => apos (H.g0 w v p s) hwvp hwvs hvps hwps
      exact not_two hc.2 (H.cyP hwps) (H.cyP hvps)

theorem side_g (H : OM o) {n : ℕ} (N : ND o n) (g w v s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_ws : w ≠ s) (ne_vs : v ≠ s)
    (hc : Cr o w v g s) (h1 : 0 < o g w v) :
    0 < o g w s := by
  refine (lt_or_gt_of_ne (N g w s b_g b_w b_s ne_gw ne_gs ne_ws)).resolve_left fun hG => ?_
  have hgwv := h1
  have hgws := hG
  have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => not_two hc.1 (H.cyP hgwv) hwvs
  have hgvs := rn (N g v s b_g b_v b_s ne_gv ne_gs ne_vs) fun hgvs => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
  exact not_two hc.2 (H.sbN hgws) (H.sbN hgvs)

theorem side_g' (H : OM o) {n : ℕ} (N : ND o n) (g w v s : ℕ)
    (b_g : g < n) (b_w : w < n) (b_v : v < n) (b_s : s < n)
    (ne_gw : g ≠ w) (ne_gv : g ≠ v) (ne_gs : g ≠ s) (ne_wv : w ≠ v) (ne_ws : w ≠ s) (ne_vs : v ≠ s)
    (hc : Cr o w v g s) (h1 : 0 < o g w v) :
    0 < o g s v := by
  refine (lt_or_gt_of_ne (N g s v b_g b_s b_v ne_gs ne_gv ne_vs.symm)).resolve_left fun hG => ?_
  have hgwv := h1
  have hgvs := (H.sbN hG)
  have hwvs := rn (N w v s b_w b_v b_s ne_wv ne_ws ne_vs) fun hwvs => not_two hc.1 (H.cyP hgwv) hwvs
  have hgws := rp (N g w s b_g b_w b_s ne_gw ne_gs ne_ws) fun hgws => apos (H.g0 g w v s) hgwv hgws hwvs hgvs
  exact not_two' hc.2 (H.sbP hgws) (H.sbP hgvs)

/-- two empty triangles on the same side -/
theorem apex_uniq (H : OM o) {n : ℕ} (N : ND o n) (p q r s : ℕ)
    (b_p : p < n) (b_q : q < n) (b_r : r < n) (b_s : s < n)
    (ne_pr : p ≠ r) (ne_ps : p ≠ s) (ne_qr : q ≠ r) (ne_qs : q ≠ s) (ne_rs : r ≠ s)
    (h1 : 0 < o p q r) (h2 : 0 < o p q s) (c1 : ¬ Cr o p s q r) (c2 : ¬ Cr o q s p r) (e1 : ¬ In o s p q r) (e2 : ¬ In o r p q s) :
    False := by
  have hpqr := h1
  have hpqs := h2
  rcases lt_or_gt_of_ne (N p r s b_p b_r b_s ne_pr ne_ps ne_rs) with hprs | hprs
  · have hqrs := rp (N q r s b_q b_r b_s ne_qr ne_qs ne_rs) fun hqrs => c1 ⟨(np (H.sbP hpqs) (H.sbN hprs)), (pn (H.cyP hpqr) hqrs)⟩
    exact e1 (Or.inl ⟨hpqs, hqrs, (H.saN hprs)⟩)
  · have hqrs := rn (N q r s b_q b_r b_s ne_qr ne_qs ne_rs) fun hqrs => c2 ⟨(pn (H.cyP hpqs) (H.sbP hqrs)), (np (H.sbP hpqr) hprs)⟩
    exact e2 (Or.inl ⟨hpqr, (H.sbN hqrs), (H.ccP hprs)⟩)

/-- angular transitivity -/
theorem tr_hp (H : OM o) {n : ℕ} (N : ND o n) (g a b c w : ℕ)
    (b_g : g < n) (b_a : a < n) (b_c : c < n)
    (ne_ga : g ≠ a) (ne_gc : g ≠ c) (ne_ac : a ≠ c)
    (h1 : 0 < o g a b) (h2 : 0 < o g b c) (h3 : 0 < o g w a) (h4 : 0 < o g w c) (h5 : 0 < o g w b) :
    0 < o g a c := by
  refine (lt_or_gt_of_ne (N g a c b_g b_a b_c ne_ga ne_gc ne_ac)).resolve_left fun hG => ?_
  have hgab := h1
  have hgbc := h2
  have hgaw := (H.sbP h3)
  have hgcw := (H.sbP h4)
  have hgbw := (H.sbP h5)
  have hgac := hG
  exact gneg (H.g1 g a b c w) (pn hgab hgcw) (nn hgac hgbw) (np hgaw hgbc)

theorem core_side (H : OM o) {n : ℕ} (N : ND o n) (g z p s : ℕ)
    (b_g : g < n) (b_z : z < n) (b_p : p < n) (b_s : s < n)
    (ne_gz : g ≠ z) (ne_gp : g ≠ p) (ne_gs : g ≠ s) (ne_zp : z ≠ p) (ne_zs : z ≠ s) (ne_ps : p ≠ s)
    (hc : Cr o g z p s) (hs : 0 < o g z s) :
    0 < o p s g := by
  refine (lt_or_gt_of_ne (N p s g b_p b_s b_g ne_ps ne_gp.symm ne_gs.symm)).resolve_left fun hG => ?_
  have hgzs := hs
  have hgps := (H.ccN hG)
  have hgzp := rn (N g z p b_g b_z b_p ne_gz ne_gp ne_zp) fun hgzp => not_two hc.1 hgzp hgzs
  have hzps := rn (N z p s b_z b_p b_s ne_zp ne_zs ne_ps) fun hzps => aneg (H.g0 g z p s) hgzp hgzs hzps hgps
  exact not_two' hc.2 (H.cyN hgps) (H.cyN hzps)

end OMA.P156193

end

/-! ### Part: GD -/

section

namespace OMA.P156193
variable {o : ℕ → ℕ → ℕ → ℝ}

theorem d_empty (H : OM o) {n : ℕ} (N : ND o n) (a b c g z : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_z : z < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_az : a ≠ z) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bz : b ≠ z) (ne_cg : c ≠ g) (ne_cz : c ≠ z) (ne_gz : g ≠ z)
    (or : 0 < o a b c) (ig : In o g a b c) (nz : ¬ (0 < o a b z ∧ 0 < o b c z ∧ 0 < o c a z ∧ o a g z < 0)) (iz : In o z a b g) :
    False := by
  have habc := or
  rcases lt_or_gt_of_ne (N a b z b_a b_b b_z ne_ab ne_az ne_bz) with habz | habz
  · have hbgz := rn (N b g z b_b b_g b_z ne_bg ne_bz ne_gz) fun hbgz => iz.n21 habz hbgz
    have hagz := rp (N a g z b_a b_g b_z ne_ag ne_az ne_gz) fun hagz => iz.n31 habz (H.saN hagz)
    have habg := rn (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) fun habg => apos (H.g0 a b g z) habg habz hbgz hagz
    have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbgz := rp (N b g z b_b b_g b_z ne_bg ne_bz ne_gz) fun hbgz => iz.n12 habz hbgz
    have hagz := rn (N a g z b_a b_g b_z ne_ag ne_az ne_gz) fun hagz => iz.n13 habz (H.saP hagz)
    have habg := rp (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) fun habg => aneg (H.g0 a b g z) habg habz hbgz hagz
    have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hbcz := rp (N b c z b_b b_c b_z ne_bc ne_bz ne_cz) fun hbcz => gpos (H.g2 a b c g z) (pp habc hbgz) (pn habg hbcz) (pp habz hbcg)
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    have hacz := rn (N a c z b_a b_c b_z ne_ac ne_az ne_cz) fun hacz => gneg (H.g1 a b c g z) (pn habc hagz) (pp habg hacz) (pn habz hacg)
    exact nz ⟨habz, hbcz, (H.saN hacz), hagz⟩

theorem d_ag (H : OM o) {n : ℕ} (N : ND o n) (a b c g u v : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_u : u < n) (b_v : v < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_au : a ≠ u) (ne_av : a ≠ v) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bu : b ≠ u) (ne_bv : b ≠ v) (ne_cg : c ≠ g) (ne_cu : c ≠ u) (ne_cv : c ≠ v) (ne_gu : g ≠ u) (ne_gv : g ≠ v) (ne_uv : u ≠ v)
    (or : 0 < o a b c) (ig : In o g a b c) (nu : ¬ (0 < o a b u ∧ 0 < o b c u ∧ 0 < o c a u ∧ o a g u < 0)) (nv : ¬ (0 < o a b v ∧ 0 < o b c v ∧ 0 < o c a v ∧ o a g v < 0)) (n1 : ¬ Cr o a b u v) (n2 : ¬ Cr o b c u v) :
    ¬ Cr o a g u v := by
  intro hG
  have habc := or
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    rcases lt_or_gt_of_ne (N a g u b_a b_g b_u ne_ag ne_au ne_gu) with hagu | hagu
    · have hagv := rp (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => not_two' hG.1 hagu hagv
      rcases lt_or_gt_of_ne (N a u v b_a b_u b_v ne_au ne_av ne_uv) with hauv | hauv
      · have hguv := rn (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => aneg (H.g0 a g u v) hagu hagv hguv hauv
        exact not_two' hG.2 (H.cyN hauv) (H.cyN hguv)
      · have hguv := rn (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => not_two hG.2 (H.cyP hauv) (H.cyP hguv)
        rcases lt_or_gt_of_ne (N a b u b_a b_b b_u ne_ab ne_au ne_bu) with habu | habu
        · have habv := rp (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => gpos (H.g1 a b g u v) (pp habg hauv) (np habu hagv) (nn habv hagu)
          have hbuv := rp (N b u v b_b b_u b_v ne_bu ne_bv ne_uv) fun hbuv => n1 ⟨(np habu habv), (pn (H.cyP hauv) (H.cyN hbuv))⟩
          have hbgu := rn (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) fun hbgu => gpos (H.g4 a b g u v) (nn habu hguv) (np hagu hbuv) (pp hauv hbgu)
          have hbcu := rn (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gneg (H.g2 a b c g u) (pn habc hbgu) (pp habg hbcu) (np habu hbcg)
          have hcgu := rp (N c g u b_c b_g b_u ne_cg ne_cu ne_gu) fun hcgu => gneg (H.g4 a b c g u) (pn habg hcgu) (nn hacg hbgu) (np hagu hbcg)
          have hbgv := rp (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => gneg (H.g3 a b g u v) (pn habg hguv) (nn hagu hbgv) (pn hagv hbgu)
          have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gpos (H.g2 a b c g v) (pp habc hbgv) (pn habg hbcv) (pp habv hbcg)
          have hcuv := rn (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gpos (H.g4 b c g u v) (nn hbcu hguv) (np hbgu hcuv) (pp hbuv hcgu)
          exact n2 ⟨(np hbcu hbcv), (pn (H.cyP hbuv) (H.cyN hcuv))⟩
        · have hacu := rn (N a c u b_a b_c b_u ne_ac ne_au ne_cu) fun hacu => gneg (H.g1 a b c g u) (pn habc hagu) (pp habg hacu) (pn habu hacg)
          have hbcu := rn (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => nu ⟨habu, hbcu, (H.saN hacu), hagu⟩
          have hbgu := rn (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) fun hbgu => gpos (H.g2 a b c g u) (pp habc hbgu) (pn habg hbcu) (pp habu hbcg)
          have hcgu := rp (N c g u b_c b_g b_u ne_cg ne_cu ne_gu) fun hcgu => gneg (H.g3 a b c g u) (pn habc hcgu) (nn hacg hbcu) (np hacu hbcg)
          have hbgv := rp (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => gneg (H.g3 a b g u v) (pn habg hguv) (nn hagu hbgv) (pn hagv hbgu)
          have hbuv := rp (N b u v b_b b_u b_v ne_bu ne_bv ne_uv) fun hbuv => gneg (H.g4 a b g u v) (pn habu hguv) (nn hagu hbuv) (pn hauv hbgu)
          have hcuv := rn (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gpos (H.g4 a c g u v) (nn hacu hguv) (np hagu hcuv) (pp hauv hcgu)
          have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gpos (H.g1 b c g u v) (pp hbcg hbuv) (np hbcu hbgv) (nn hbcv hbgu)
          exact n2 ⟨(np hbcu hbcv), (pn (H.cyP hbuv) (H.cyN hcuv))⟩
    · have hagv := rn (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => not_two hG.1 hagu hagv
      rcases lt_or_gt_of_ne (N a u v b_a b_u b_v ne_au ne_av ne_uv) with hauv | hauv
      · have hguv := rp (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => not_two' hG.2 (H.cyN hauv) (H.cyN hguv)
        rcases lt_or_gt_of_ne (N a b v b_a b_b b_v ne_ab ne_av ne_bv) with habv | habv
        · have habu := rp (N a b u b_a b_b b_u ne_ab ne_au ne_bu) fun habu => gneg (H.g1 a b g u v) (pn habg hauv) (nn habu hagv) (np habv hagu)
          have hbuv := rn (N b u v b_b b_u b_v ne_bu ne_bv ne_uv) fun hbuv => n1 ⟨(pn habu habv), (np (H.cyN hauv) (H.cyP hbuv))⟩
          have hbgu := rp (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) fun hbgu => gpos (H.g4 a b g u v) (pp habu hguv) (pn hagu hbuv) (nn hauv hbgu)
          have hbcu := rp (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gpos (H.g2 a b c g u) (pp habc hbgu) (pn habg hbcu) (pp habu hbcg)
          have hcgu := rn (N c g u b_c b_g b_u ne_cg ne_cu ne_gu) fun hcgu => gpos (H.g4 a b c g u) (pp habg hcgu) (np hacg hbgu) (pp hagu hbcg)
          have hbcv := rn (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gneg (H.g2 a b c u v) (pn habc hbuv) (pp habu hbcv) (np habv hbcu)
          have hcuv := rp (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gpos (H.g4 b c g u v) (pp hbcu hguv) (pn hbgu hcuv) (nn hbuv hcgu)
          exact n2 ⟨(pn hbcu hbcv), (np (H.cyN hbuv) (H.cyP hcuv))⟩
        · have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => gneg (H.g1 a b c g v) (pn habc hagv) (pp habg hacv) (pn habv hacg)
          have hbcv := rn (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => nv ⟨habv, hbcv, (H.saN hacv), hagv⟩
          have hbgv := rn (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => gpos (H.g2 a b c g v) (pp habc hbgv) (pn habg hbcv) (pp habv hbcg)
          have hcgv := rp (N c g v b_c b_g b_v ne_cg ne_cv ne_gv) fun hcgv => gneg (H.g3 a b c g v) (pn habc hcgv) (nn hacg hbcv) (np hacv hbcg)
          have hbgu := rp (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) fun hbgu => gpos (H.g3 a b g u v) (pp habg hguv) (pn hagu hbgv) (nn hagv hbgu)
          have hbuv := rn (N b u v b_b b_u b_v ne_bu ne_bv ne_uv) fun hbuv => gpos (H.g5 a b g u v) (pp habv hguv) (np hagv hbuv) (nn hauv hbgv)
          have hcuv := rp (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gneg (H.g5 a c g u v) (np hacv hguv) (nn hagv hcuv) (np hauv hcgv)
          have hbcu := rp (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gneg (H.g1 b c g u v) (pn hbcg hbuv) (nn hbcu hbgv) (np hbcv hbgu)
          exact n2 ⟨(pn hbcu hbcv), (np (H.cyN hbuv) (H.cyP hcuv))⟩
      · have hguv := rp (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => apos (H.g0 a g u v) hagu hagv hguv hauv
        exact not_two hG.2 (H.cyP hauv) (H.cyP hguv)

theorem d_ag_c (H : OM o) {n : ℕ} (N : ND o n) (a b c g v : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_v : v < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_av : a ≠ v) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bv : b ≠ v) (ne_cg : c ≠ g) (ne_cv : c ≠ v) (ne_gv : g ≠ v)
    (or : 0 < o a b c) (ig : In o g a b c) (nv : ¬ (0 < o a b v ∧ 0 < o b c v ∧ 0 < o c a v ∧ o a g v < 0)) (n1 : ¬ Cr o a b c v) :
    ¬ Cr o a g c v := by
  intro hG
  have habc := or
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    have hagv := rn (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => not_two hG.1 (H.sbN hacg) hagv
    rcases lt_or_gt_of_ne (N a c v b_a b_c b_v ne_ac ne_av ne_cv) with hacv | hacv
    · have hcgv := rn (N c g v b_c b_g b_v ne_cg ne_cv ne_gv) fun hcgv => not_two' hG.2 (H.cyN hacv) (H.sbP hcgv)
      have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gneg (H.g3 a b c g v) (pn habc hcgv) (nn hacg hbcv) (np hacv hbcg)
      have habv := rn (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => nv ⟨habv, hbcv, (H.saN hacv), hagv⟩
      exact n1 ⟨(pn habc habv), (np (H.cyN hacv) (H.cyP hbcv))⟩
    · have habv := rn (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => gneg (H.g1 a b c g v) (pn habc hagv) (pp habg hacv) (pn habv hacg)
      have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => apos (H.g0 a b c v) habc habv hbcv hacv
      have hcgv := rn (N c g v b_c b_g b_v ne_cg ne_cv ne_gv) fun hcgv => gpos (H.g3 a b c g v) (pp habc hcgv) (np hacg hbcv) (pp hacv hbcg)
      exact not_two hG.2 (H.cyP hacv) (H.sbN hcgv)

theorem d_ag_bc (H : OM o) {n : ℕ} (N : ND o n) (a b c g : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_cg : c ≠ g)
    (or : 0 < o a b c) (ig : In o g a b c) :
    ¬ Cr o a g b c := by
  intro hG
  have habc := or
  have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => not_two hG.2 (H.cyP habc) hbcg
  have habg := rn (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) fun habg => ig.n12 habg hbcg
  have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
  exact ig.n31 habg (H.saN hacg)

theorem d_bg (H : OM o) {n : ℕ} (N : ND o n) (a b c g u v : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_u : u < n) (b_v : v < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_au : a ≠ u) (ne_av : a ≠ v) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bu : b ≠ u) (ne_bv : b ≠ v) (ne_cg : c ≠ g) (ne_cu : c ≠ u) (ne_cv : c ≠ v) (ne_gu : g ≠ u) (ne_gv : g ≠ v) (ne_uv : u ≠ v)
    (or : 0 < o a b c) (ig : In o g a b c) (nu : ¬ (0 < o a b u ∧ 0 < o b c u ∧ 0 < o c a u ∧ o a g u < 0)) (nv : ¬ (0 < o a b v ∧ 0 < o b c v ∧ 0 < o c a v ∧ o a g v < 0)) (n1 : ¬ Cr o a b u v) (n2 : ¬ Cr o b c u v) :
    ¬ Cr o b g u v := by
  intro hG
  have habc := or
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    rcases lt_or_gt_of_ne (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) with hbgu | hbgu
    · have hbgv := rp (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => not_two' hG.1 hbgu hbgv
      rcases lt_or_gt_of_ne (N b u v b_b b_u b_v ne_bu ne_bv ne_uv) with hbuv | hbuv
      · have hguv := rn (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => aneg (H.g0 b g u v) hbgu hbgv hguv hbuv
        exact not_two' hG.2 (H.cyN hbuv) (H.cyN hguv)
      · have hguv := rn (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => not_two hG.2 (H.cyP hbuv) (H.cyP hguv)
        rcases lt_or_gt_of_ne (N a g u b_a b_g b_u ne_ag ne_au ne_gu) with hagu | hagu
        · have hcgu := rp (N c g u b_c b_g b_u ne_cg ne_cu ne_gu) fun hcgu => gneg (H.g4 a b c g u) (pn habg hcgu) (nn hacg hbgu) (np hagu hbcg)
          have hacu := rn (N a c u b_a b_c b_u ne_ac ne_au ne_cu) fun hacu => aneg (H.g0 a c g u) hacg hacu hcgu hagu
          rcases lt_or_gt_of_ne (N a b u b_a b_b b_u ne_ab ne_au ne_bu) with habu | habu
          · have hbcu := rn (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gneg (H.g2 a b c g u) (pn habc hbgu) (pp habg hbcu) (np habu hbcg)
            have habv := rp (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => gpos (H.g2 a b g u v) (pp habg hbuv) (np habu hbgv) (nn habv hbgu)
            have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gpos (H.g2 a b c g v) (pp habc hbgv) (pn habg hbcv) (pp habv hbcg)
            have hauv := rp (N a u v b_a b_u b_v ne_au ne_av ne_uv) fun hauv => gpos (H.g4 a b g u v) (nn habu hguv) (np hagu hbuv) (nn hauv hbgu)
            have hcuv := rn (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gpos (H.g4 a c g u v) (nn hacu hguv) (np hagu hcuv) (pp hauv hcgu)
            exact n2 ⟨(np hbcu hbcv), (pn (H.cyP hbuv) (H.cyN hcuv))⟩
          · have hbcu := rn (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => nu ⟨habu, hbcu, (H.saN hacu), hagu⟩
            have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gpos (H.g1 b c g u v) (pp hbcg hbuv) (np hbcu hbgv) (nn hbcv hbgu)
            have hcuv := rn (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gpos (H.g4 b c g u v) (nn hbcu hguv) (np hbgu hcuv) (pp hbuv hcgu)
            exact n2 ⟨(np hbcu hbcv), (pn (H.cyP hbuv) (H.cyN hcuv))⟩
        · have hagv := rn (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => gneg (H.g3 a b g u v) (pn habg hguv) (pp hagu hbgv) (pn hagv hbgu)
          have habu := rp (N a b u b_a b_b b_u ne_ab ne_au ne_bu) fun habu => apos (H.g0 a b g u) habg habu hbgu hagu
          have hauv := rn (N a u v b_a b_u b_v ne_au ne_av ne_uv) fun hauv => gneg (H.g4 a b g u v) (pn habu hguv) (pp hagu hbuv) (pn hauv hbgu)
          have habv := rp (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => n1 ⟨(pn habu habv), (np (H.cyN hauv) (H.cyP hbuv))⟩
          have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => gneg (H.g1 a b c g v) (pn habc hagv) (pp habg hacv) (pn habv hacg)
          have hbcv := rp (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gpos (H.g2 a b c g v) (pp habc hbgv) (pn habg hbcv) (pp habv hbcg)
          exact nv ⟨habv, hbcv, (H.saN hacv), hagv⟩
    · have hbgv := rn (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => not_two hG.1 hbgu hbgv
      rcases lt_or_gt_of_ne (N b u v b_b b_u b_v ne_bu ne_bv ne_uv) with hbuv | hbuv
      · have hguv := rp (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => not_two' hG.2 (H.cyN hbuv) (H.cyN hguv)
        rcases lt_or_gt_of_ne (N a g v b_a b_g b_v ne_ag ne_av ne_gv) with hagv | hagv
        · have hcgv := rp (N c g v b_c b_g b_v ne_cg ne_cv ne_gv) fun hcgv => gneg (H.g4 a b c g v) (pn habg hcgv) (nn hacg hbgv) (np hagv hbcg)
          have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => aneg (H.g0 a c g v) hacg hacv hcgv hagv
          rcases lt_or_gt_of_ne (N a b v b_a b_b b_v ne_ab ne_av ne_bv) with habv | habv
          · have hbcv := rn (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gneg (H.g2 a b c g v) (pn habc hbgv) (pp habg hbcv) (np habv hbcg)
            have habu := rp (N a b u b_a b_b b_u ne_ab ne_au ne_bu) fun habu => gneg (H.g2 a b g u v) (pn habg hbuv) (nn habu hbgv) (np habv hbgu)
            have hbcu := rp (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gpos (H.g2 a b c g u) (pp habc hbgu) (pn habg hbcu) (pp habu hbcg)
            have hauv := rn (N a u v b_a b_u b_v ne_au ne_av ne_uv) fun hauv => gneg (H.g5 a b g u v) (np habv hguv) (nn hagv hbuv) (pn hauv hbgv)
            have hcuv := rp (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gneg (H.g5 a c g u v) (np hacv hguv) (nn hagv hcuv) (np hauv hcgv)
            exact n2 ⟨(pn hbcu hbcv), (np (H.cyN hbuv) (H.cyP hcuv))⟩
          · have hbcv := rn (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => nv ⟨habv, hbcv, (H.saN hacv), hagv⟩
            have hbcu := rp (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gneg (H.g1 b c g u v) (pn hbcg hbuv) (nn hbcu hbgv) (np hbcv hbgu)
            have hcuv := rp (N c u v b_c b_u b_v ne_cu ne_cv ne_uv) fun hcuv => gneg (H.g5 b c g u v) (np hbcv hguv) (nn hbgv hcuv) (np hbuv hcgv)
            exact n2 ⟨(pn hbcu hbcv), (np (H.cyN hbuv) (H.cyP hcuv))⟩
        · have hagu := rn (N a g u b_a b_g b_u ne_ag ne_au ne_gu) fun hagu => gpos (H.g3 a b g u v) (pp habg hguv) (pn hagu hbgv) (pp hagv hbgu)
          have habv := rp (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => apos (H.g0 a b g v) habg habv hbgv hagv
          have hauv := rp (N a u v b_a b_u b_v ne_au ne_av ne_uv) fun hauv => gpos (H.g5 a b g u v) (pp habv hguv) (pn hagv hbuv) (nn hauv hbgv)
          have habu := rp (N a b u b_a b_b b_u ne_ab ne_au ne_bu) fun habu => n1 ⟨(np habu habv), (pn (H.cyP hauv) (H.cyN hbuv))⟩
          have hacu := rn (N a c u b_a b_c b_u ne_ac ne_au ne_cu) fun hacu => gneg (H.g1 a b c g u) (pn habc hagu) (pp habg hacu) (pn habu hacg)
          have hbcu := rp (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gpos (H.g2 a b c g u) (pp habc hbgu) (pn habg hbcu) (pp habu hbcg)
          exact nu ⟨habu, hbcu, (H.saN hacu), hagu⟩
      · have hguv := rp (N g u v b_g b_u b_v ne_gu ne_gv ne_uv) fun hguv => apos (H.g0 b g u v) hbgu hbgv hguv hbuv
        exact not_two hG.2 (H.cyP hbuv) (H.cyP hguv)

theorem d_bg_c (H : OM o) {n : ℕ} (N : ND o n) (a b c g v : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_v : v < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_av : a ≠ v) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bv : b ≠ v) (ne_cg : c ≠ g) (ne_cv : c ≠ v) (ne_gv : g ≠ v)
    (or : 0 < o a b c) (ig : In o g a b c) (nv : ¬ (0 < o a b v ∧ 0 < o b c v ∧ 0 < o c a v ∧ o a g v < 0)) (n1 : ¬ Cr o a b c v) :
    ¬ Cr o b g c v := by
  intro hG
  have habc := or
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    have hbgv := rp (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => not_two' hG.1 (H.sbP hbcg) hbgv
    rcases lt_or_gt_of_ne (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) with hbcv | hbcv
    · have habv := rn (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => gpos (H.g2 a b c g v) (pp habc hbgv) (pn habg hbcv) (pp habv hbcg)
      have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => apos (H.g0 a b c v) habc habv hbcv hacv
      have hcgv := rp (N c g v b_c b_g b_v ne_cg ne_cv ne_gv) fun hcgv => gneg (H.g3 a b c g v) (pn habc hcgv) (nn hacg hbcv) (np hacv hbcg)
      exact not_two' hG.2 (H.cyN hbcv) (H.sbP hcgv)
    · have hcgv := rp (N c g v b_c b_g b_v ne_cg ne_cv ne_gv) fun hcgv => not_two hG.2 (H.cyP hbcv) (H.sbN hcgv)
      have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => gpos (H.g3 a b c g v) (pp habc hcgv) (np hacg hbcv) (pp hacv hbcg)
      have hagv := rn (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => gpos (H.g4 a b c g v) (pp habg hcgv) (np hacg hbgv) (pp hagv hbcg)
      have habv := rn (N a b v b_a b_b b_v ne_ab ne_av ne_bv) fun habv => nv ⟨habv, hbcv, (H.saN hacv), hagv⟩
      exact n1 ⟨(pn habc habv), (np (H.cyN hacv) (H.cyP hbcv))⟩

theorem d_bg_a (H : OM o) {n : ℕ} (N : ND o n) (a b c g v : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_v : v < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_av : a ≠ v) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bv : b ≠ v) (ne_cg : c ≠ g) (ne_cv : c ≠ v) (ne_gv : g ≠ v)
    (or : 0 < o a b c) (ig : In o g a b c) (nv : ¬ (0 < o a b v ∧ 0 < o b c v ∧ 0 < o c a v ∧ o a g v < 0)) (n1 : ¬ Cr o b c a v) :
    ¬ Cr o b g a v := by
  intro hG
  have habc := or
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    have hbgv := rn (N b g v b_b b_g b_v ne_bg ne_bv ne_gv) fun hbgv => not_two hG.1 (H.cyP habg) hbgv
    rcases lt_or_gt_of_ne (N a b v b_a b_b b_v ne_ab ne_av ne_bv) with habv | habv
    · have hbcv := rn (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => gneg (H.g2 a b c g v) (pn habc hbgv) (pp habg hbcv) (np habv hbcg)
      have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => apos (H.g0 a b c v) habc habv hbcv hacv
      have hagv := rn (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => gpos (H.g1 a b c g v) (pp habc hagv) (pn habg hacv) (nn habv hacg)
      exact not_two hG.2 (H.sbN habv) (H.sbN hagv)
    · have hagv := rn (N a g v b_a b_g b_v ne_ag ne_av ne_gv) fun hagv => not_two' hG.2 (H.sbP habv) (H.sbP hagv)
      have hacv := rn (N a c v b_a b_c b_v ne_ac ne_av ne_cv) fun hacv => gneg (H.g1 a b c g v) (pn habc hagv) (pp habg hacv) (pn habv hacg)
      have hbcv := rn (N b c v b_b b_c b_v ne_bc ne_bv ne_cv) fun hbcv => nv ⟨habv, hbcv, (H.saN hacv), hagv⟩
      exact n1 ⟨(pn (H.cyP habc) hbcv), (np (H.sbP habv) (H.sbN hacv))⟩

theorem d_bg_ac (H : OM o) {n : ℕ} (N : ND o n) (a b c g : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_cg : c ≠ g)
    (or : 0 < o a b c) (ig : In o g a b c) :
    ¬ Cr o b g a c := by
  intro hG
  have habc := or
  have hacg := rp (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => not_two' hG.2 (H.sbP habc) hacg
  have habg := rn (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) fun habg => ig.n13 habg (H.saP hacg)
  have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => apos (H.g0 a b c g) habc habg hbcg hacg
  exact ig.n21 habg hbcg

theorem d_far (H : OM o) {n : ℕ} (N : ND o n) (a b c g u : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_u : u < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_au : a ≠ u) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bu : b ≠ u) (ne_cg : c ≠ g) (ne_cu : c ≠ u) (ne_gu : g ≠ u)
    (or : 0 < o a b c) (ig : In o g a b c) (nu : ¬ (0 < o a b u ∧ 0 < o b c u ∧ 0 < o c a u ∧ o a g u < 0)) (n1 : ¬ Cr o g u a b) (n2 : ¬ Cr o g u b c) :
    0 < o a g u := by
  refine (lt_or_gt_of_ne (N a g u b_a b_g b_u ne_ag ne_au ne_gu)).resolve_left fun hG => ?_
  have habc := or
  have hagu := hG
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    rcases lt_or_gt_of_ne (N a b u b_a b_b b_u ne_ab ne_au ne_bu) with habu | habu
    · have hbgu := rn (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) fun hbgu => n1 ⟨(np (H.cyN hagu) (H.cyP hbgu)), (pn habg habu)⟩
      have hbcu := rn (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => gneg (H.g2 a b c g u) (pn habc hbgu) (pp habg hbcu) (np habu hbcg)
      have hcgu := rp (N c g u b_c b_g b_u ne_cg ne_cu ne_gu) fun hcgu => gneg (H.g4 a b c g u) (pn habg hcgu) (nn hacg hbgu) (np hagu hbcg)
      exact n2 ⟨(np (H.cyN hbgu) (H.cyP hcgu)), (pn hbcg hbcu)⟩
    · have hacu := rn (N a c u b_a b_c b_u ne_ac ne_au ne_cu) fun hacu => gneg (H.g1 a b c g u) (pn habc hagu) (pp habg hacu) (pn habu hacg)
      have hbcu := rn (N b c u b_b b_c b_u ne_bc ne_bu ne_cu) fun hbcu => nu ⟨habu, hbcu, (H.saN hacu), hagu⟩
      have hbgu := rn (N b g u b_b b_g b_u ne_bg ne_bu ne_gu) fun hbgu => gpos (H.g2 a b c g u) (pp habc hbgu) (pn habg hbcu) (pp habu hbcg)
      have hcgu := rp (N c g u b_c b_g b_u ne_cg ne_cu ne_gu) fun hcgu => gneg (H.g3 a b c g u) (pn habc hcgu) (nn hacg hbcu) (np hacu hbcg)
      exact n2 ⟨(np (H.cyN hbgu) (H.cyP hcgu)), (pn hbcg hbcu)⟩

theorem d_far_c (H : OM o) {n : ℕ} (N : ND o n) (a b c g : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_cg : c ≠ g)
    (or : 0 < o a b c) (ig : In o g a b c) :
    0 < o a g c := by
  refine (lt_or_gt_of_ne (N a g c b_a b_g b_c ne_ag ne_ac ne_cg.symm)).resolve_left fun hG => ?_
  have habc := or
  have hacg := (H.sbN hG)
  have habg := rn (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) fun habg => ig.n13 habg (H.saP hacg)
  have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => apos (H.g0 a b c g) habc habg hbcg hacg
  exact ig.n21 habg hbcg

theorem d_near_b (H : OM o) {n : ℕ} (N : ND o n) (a b c g : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_cg : c ≠ g)
    (or : 0 < o a b c) (ig : In o g a b c) :
    o a g b < 0 := by
  refine (lt_or_gt_of_ne (N a g b b_a b_g b_b ne_ag ne_ab ne_bg.symm)).resolve_right fun hG => ?_
  have habc := or
  have habg := (H.sbP hG)
  have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
  have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
  exact ig.n31 habg (H.saN hacg)

theorem d_mutual (H : OM o) {n : ℕ} (N : ND o n) (a b g d e : ℕ)
    (b_b : b < n) (b_g : g < n) (b_d : d < n) (b_e : e < n)
    (ne_bg : b ≠ g) (ne_bd : b ≠ d) (ne_be : b ≠ e) (ne_gd : g ≠ d) (ne_ge : g ≠ e) (ne_de : d ≠ e)
    (h1 : 0 < o a g d) (h2 : 0 < o a g e) (h3 : o a g b < 0) (i : In o b d g e) :
    False := by
  have hagd := h1
  have hage := h2
  have habg := (H.sbN h3)
  rcases lt_or_gt_of_ne (N b g d b_b b_g b_d ne_bg ne_bd ne_gd) with hbgd | hbgd
  · have hbge := rp (N b g e b_b b_g b_e ne_bg ne_be ne_ge) fun hbge => i.n12 (H.scN hbgd) (H.cyN hbge)
    have hgde := rp (N g d e b_g b_d b_e ne_gd ne_ge ne_de) fun hgde => gneg (H.g3 a b g d e) (pn habg hgde) (pp hagd hbge) (pn hage hbgd)
    have hbde := rp (N b d e b_b b_d b_e ne_bd ne_be ne_de) fun hbde => aneg (H.g0 b g d e) hbgd hbge hgde hbde
    exact i.n13 (H.scN hbgd) (H.scP hbde)
  · have hbge := rn (N b g e b_b b_g b_e ne_bg ne_be ne_ge) fun hbge => i.n21 (H.scP hbgd) (H.cyP hbge)
    have hgde := rn (N g d e b_g b_d b_e ne_gd ne_ge ne_de) fun hgde => gpos (H.g3 a b g d e) (pp habg hgde) (pn hagd hbge) (pp hage hbgd)
    have hbde := rn (N b d e b_b b_d b_e ne_bd ne_be ne_de) fun hbde => apos (H.g0 b g d e) hbgd hbge hgde hbde
    exact i.n31 (H.scP hbgd) (H.scN hbde)

theorem d_two_sn (H : OM o) {n : ℕ} (N : ND o n) (a b c g e f : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_e : e < n) (b_f : f < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_ae : a ≠ e) (ne_af : a ≠ f) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_be : b ≠ e) (ne_bf : b ≠ f) (ne_cg : c ≠ g) (ne_ce : c ≠ e) (ne_cf : c ≠ f) (ne_ge : g ≠ e) (ne_gf : g ≠ f) (ne_ef : e ≠ f)
    (or : 0 < o a b c) (ig : In o g a b c) (or2 : o c e f < 0) (ig2 : In o g c e f) (ne : ¬ (0 < o a b e ∧ 0 < o b c e ∧ 0 < o c a e ∧ o a g e < 0)) (nf : ¬ (0 < o a b f ∧ 0 < o b c f ∧ 0 < o c a f ∧ o a g f < 0)) (ma : ¬ (o c e a < 0 ∧ o e f a < 0 ∧ o f c a < 0 ∧ 0 < o c g a)) (mb : ¬ (o c e b < 0 ∧ o e f b < 0 ∧ o f c b < 0 ∧ 0 < o c g b)) (c1 : ¬ Cr o a b c e) (c2 : ¬ Cr o a b e f) (c4 : ¬ Cr o b c e f) :
    False := by
  have habc := or
  have hcef := or2
  rcases lt_or_gt_of_ne (N a b g b_a b_b b_g ne_ab ne_ag ne_bg) with habg | habg
  · have hbcg := rn (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n21 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => apos (H.g0 a b c g) habc habg hbcg hacg
    exact ig.n31 habg (H.saN hacg)
  · have hbcg := rp (N b c g b_b b_c b_g ne_bc ne_bg ne_cg) fun hbcg => ig.n12 habg hbcg
    have hacg := rn (N a c g b_a b_c b_g ne_ac ne_ag ne_cg) fun hacg => ig.n13 habg (H.saP hacg)
    rcases lt_or_gt_of_ne (N c g e b_c b_g b_e ne_cg ne_ce ne_ge) with hcge | hcge
    · have hgef := rp (N g e f b_g b_e b_f ne_ge ne_gf ne_ef) fun hgef => ig2.n12 (H.sbN hcge) (H.cyN hgef)
      have hcgf := rn (N c g f b_c b_g b_f ne_cg ne_cf ne_gf) fun hcgf => aneg (H.g0 c g e f) hcge hcgf hgef hcef
      exact ig2.n13 (H.sbN hcge) (H.ccN hcgf)
    · have hgef := rn (N g e f b_g b_e b_f ne_ge ne_gf ne_ef) fun hgef => ig2.n21 (H.sbP hcge) (H.cyP hgef)
      have hcgf := rn (N c g f b_c b_g b_f ne_cg ne_cf ne_gf) fun hcgf => ig2.n31 (H.sbP hcge) (H.ccP hcgf)
      rcases lt_or_gt_of_ne (N b c e b_b b_c b_e ne_bc ne_be ne_ce) with hbce | hbce
      · have hbcf := rp (N b c f b_b b_c b_f ne_bc ne_bf ne_cf) fun hbcf => gneg (H.g2 b c g e f) (pn hbcg hcef) (nn hbce hcgf) (np hbcf hcge)
        have hbef := rp (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => mb ⟨(H.cyN hbce), (H.cyN hbef), (H.scP hbcf), (H.cyP hbcg)⟩
        exact c4 ⟨(np hbce hbcf), (pn (H.cyP hbef) (H.cyN hcef))⟩
      · have hace := rn (N a c e b_a b_c b_e ne_ac ne_ae ne_ce) fun hace => gpos (H.g3 a b c g e) (pp habc hcge) (np hacg hbce) (pp hace hbcg)
        have habe := rp (N a b e b_a b_b b_e ne_ab ne_ae ne_be) fun habe => c1 ⟨(pn habc habe), (np (H.cyN hace) (H.cyP hbce))⟩
        have hage := rp (N a g e b_a b_g b_e ne_ag ne_ae ne_ge) fun hage => ne ⟨habe, hbce, (H.saN hace), hage⟩
        have hagf := rn (N a g f b_a b_g b_f ne_ag ne_af ne_gf) fun hagf => gpos (H.g3 a c g e f) (nn hacg hgef) (pn hage hcgf) (pp hagf hcge)
        have hbgf := rp (N b g f b_b b_g b_f ne_bg ne_bf ne_gf) fun hbgf => gneg (H.g4 a b c g f) (pn habg hcgf) (nn hacg hbgf) (np hagf hbcg)
        have haef := rn (N a e f b_a b_e b_f ne_ae ne_af ne_ef) fun haef => gpos (H.g4 a c g e f) (nn hace hgef) (pn hage hcef) (pp haef hcge)
        have hbef := rp (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => gneg (H.g4 a b c e f) (pn habe hcef) (nn hace hbef) (np haef hbce)
        have hbcf := rp (N b c f b_b b_c b_f ne_bc ne_bf ne_cf) fun hbcf => apos (H.g0 b c g f) hbcg hbcf hcgf hbgf
        have habf := rp (N a b f b_a b_b b_f ne_ab ne_af ne_bf) fun habf => c2 ⟨(pn habe habf), (np (H.cyN haef) (H.cyP hbef))⟩
        have hacf := rn (N a c f b_a b_c b_f ne_ac ne_af ne_cf) fun hacf => gneg (H.g1 a b c g f) (pn habc hagf) (pp habg hacf) (pn habf hacg)
        exact nf ⟨habf, hbcf, (H.saN hacf), hagf⟩

end OMA.P156193

end

/-! ### Part: Tri -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ}

/-- `T` is a maximal noncrossing edge set on the vertices `0..n-1`. -/
structure Tg (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) : Prop where
  symm : ∀ {a b}, T a b → T b a
  lt : ∀ {a b}, T a b → a < n
  ne : ∀ {a b}, T a b → a ≠ b
  nc : ∀ {a b c d}, T a b → T c d → ¬ Cr o a b c d
  max : ∀ {a b}, a < n → b < n → a ≠ b → (∀ c d, T c d → ¬ Cr o a b c d) → T a b

theorem Tg.rt {n : ℕ} {T : ℕ → ℕ → Prop} (hT : Tg o n T) {a b : ℕ} (h : T a b) : b < n := hT.lt (hT.symm h)

theorem cr_mirror {a b c d : ℕ} : Cr (fun a b c => - o a b c) a b c d ↔ Cr o a b c d := by
  unfold Cr; simp
theorem in_mirror {z a b c : ℕ} : In (fun a b c => - o a b c) z a b c ↔ In o z a b c := by
  unfold In; simp only [Left.neg_pos_iff, Left.neg_neg_iff]; exact Or.comm
theorem ND.mirror {n : ℕ} (N : ND o n) : ND (fun a b c => - o a b c) n :=
  fun a b c ha hb hc h1 h2 h3 => neg_ne_zero.mpr (N a b c ha hb hc h1 h2 h3)
theorem Tg.mirror {n : ℕ} {T : ℕ → ℕ → Prop} (hT : Tg o n T) : Tg (fun a b c => - o a b c) n T :=
  ⟨hT.symm, hT.lt, hT.ne, fun h1 h2 h3 => hT.nc h1 h2 (cr_mirror.mp h3),
   fun h1 h2 h3 h4 => hT.max h1 h2 h3 fun c d h5 h6 => h4 c d h5 (cr_mirror.mpr h6)⟩

/-- first element of a finite set for a transitive irreflexive relation -/
theorem exists_first (Q : Finset ℕ) (hQ : Q.Nonempty) (R : ℕ → ℕ → Prop)
    (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, R a b → R b c → R a c) (ir : ∀ a ∈ Q, ¬ R a a) :
    ∃ t ∈ Q, ∀ s ∈ Q, ¬ R s t := by
  obtain ⟨t, ht, hm⟩ := Finset.exists_min_image Q (fun t => (Q.filter fun s => R s t).card) hQ
  refine ⟨t, ht, fun s hs hst => ?_⟩
  have : (Q.filter fun u => R u s).card < (Q.filter fun u => R u t).card := by
    refine Finset.card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨h1, tr u h1 s hs t ht h2 hst⟩
    · exact ir s hs (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hs, hst⟩))).2
  have := hm s hs; omega

theorem Cr.ne {a b c d : ℕ} (H : OM o) (h : Cr o a b c d) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ a ≠ b ∧ c ≠ d := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp [H.self1, H.self2, H.self3] at h1 h2

theorem ne_of_pos {a b c : ℕ} (H : OM o) (h : o a b c ≠ 0) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [H.self1, H.self2, H.self3] at h

/-- number of (ordered) `T`-edges crossing the segment `g z` -/
noncomputable def cnt (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (g z : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter fun p => T p.1 p.2 ∧ Cr o g z p.1 p.2).card

/-- every `T`-edge crossing the new segment `g t` also crosses `g z` -/
theorem core_sub (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g z p s t : ℕ} (hg : g < n) (hz : z < n) (hps : T p s) (hc : Cr o g z p s) (hs : 0 < o g z s)
    (ht : t < n) (htQ : t = s ∨ (0 < o g z t ∧ 0 < o g t s ∧ 0 < o p s t))
    (hmin : ∀ r < n, (r = s ∨ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) → ¬ 0 < o g r t)
    {r q : ℕ} (hrq : T r q) (hr : o g t r < 0) (hq : 0 < o g t q) (he : Cr o g t r q) :
    Cr o g z r q := by
  have hp := hT.lt hps; have hs' := hT.rt hps; have hr' := hT.lt hrq; have hq' := hT.rt hrq
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc.ne H
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := he.ne H
  have hn : ¬ Cr o r q p s := hT.nc hrq hps
  have hrQ : ¬ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r) := fun h =>
    hmin r hr' (Or.inr h) (H.sbN hr)
  have hrs : r ≠ s := by
    rintro rfl; exact hmin r hr' (Or.inl rfl) (H.sbN hr)
  rcases htQ with rfl | ⟨t1, t2, t3⟩
  · -- t = s
    have hqz : q ≠ z := by rintro rfl; have := H.sbP hs; linarith
    by_cases hrz : r = z
    · subst hrz
      exfalso
      by_cases hqp : q = p
      · subst hqp; (apply core_11 H N g r q t <;> first | assumption | omega)
      · (apply core_10 H N g r p t q <;> first | assumption | omega)
    by_cases hrp : r = p
    · subst hrp; (apply core_12 H N g z r t q <;> first | assumption | omega)
    by_cases hqp : q = p
    · subst hqp; (apply core_13 H N g z q t r <;> first | assumption | omega)
    (apply core_9 H N g z p t r q <;> first | assumption | omega)
  · have hqz : q ≠ z := by rintro rfl; have := H.sbP t1; linarith
    have htp : t ≠ p := by rintro rfl; simp [H.self2] at t3
    have hts : t ≠ s := by rintro rfl; simp [H.self3] at t2
    have htz : t ≠ z := by rintro rfl; simp [H.self3] at t1
    by_cases hrz : r = z
    · subst hrz
      exfalso
      by_cases hqp : q = p
      · subst hqp; (apply core_3 H N g r q s t <;> first | assumption | omega)
      by_cases hqs : q = s
      · subst hqs; (apply core_4 H N g r p q t <;> first | assumption | omega)
      (apply core_2 H N g r p s t q <;> first | assumption | omega)
    by_cases hrp : r = p
    · subst hrp
      by_cases hqs : q = s
      · subst hqs; (apply core_6 H N g z r q t <;> first | assumption | omega)
      (apply core_5 H N g z r s t q <;> first | assumption | omega)
    by_cases hqp : q = p
    · subst hqp; (apply core_7 H N g z q s t r <;> first | assumption | omega)
    by_cases hqs : q = s
    · subst hqs; (apply core_8 H N g z p q t r <;> first | assumption | omega)
    (apply core_1 H N g z p s t r q <;> first | assumption | omega)

/-- descent: a crossed segment `g z` can be replaced by one with fewer crossings -/
theorem core_step (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g z p s : ℕ} (hg : g < n) (hz : z < n) (hps : T p s) (hc : Cr o g z p s) (hs : 0 < o g z s) :
    ∃ t, t < n ∧ (t = s ∨ (0 < o g z t ∧ 0 < o g t s ∧ 0 < o p s t)) ∧
      cnt o n T g t < cnt o n T g z := by
  have hp := hT.lt hps; have hs' := hT.rt hps
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc.ne H
  let Q := (Finset.range n).filter fun t => t = s ∨ (0 < o g z t ∧ 0 < o g t s ∧ 0 < o p s t)
  have hQ : ∀ t, t ∈ Q ↔ t < n ∧ (t = s ∨ (0 < o g z t ∧ 0 < o g t s ∧ 0 < o p s t)) := fun t => by
    simp [Q]
  have hgz : ∀ t ∈ Q, 0 < o g z t := fun t ht => by
    rcases ((hQ t).mp ht).2 with rfl | h
    · exact hs
    · exact h.1
  obtain ⟨t, htQ, hm⟩ := exists_first Q ⟨s, (hQ s).mpr ⟨hs', Or.inl rfl⟩⟩ (fun a b => 0 < o g a b)
    (fun a ha b hb c hc h1 h2 => by
      have e1 := hgz a ha; have e2 := hgz b hb; have e3 := hgz c hc
      have ea := ((hQ a).mp ha).1; have ec := ((hQ c).mp hc).1
      obtain ⟨x1, x2, x3⟩ := ne_of_pos H e1.ne'
      obtain ⟨y1, y2, y3⟩ := ne_of_pos H e3.ne'
      have hac : a ≠ c := by
        rintro rfl; have := H.sbP h1; linarith
      (apply tr_hp H N g a b c z <;> first | assumption | omega))
    (fun a _ h => by simp [H.self3] at h)
  obtain ⟨ht, htQ'⟩ := (hQ t).mp htQ
  refine ⟨t, ht, htQ', ?_⟩
  have hmin : ∀ r < n, (r = s ∨ (0 < o g z r ∧ 0 < o g r s ∧ 0 < o p s r)) → ¬ 0 < o g r t :=
    fun r hr h => hm r ((hQ r).mpr ⟨hr, h⟩)
  unfold cnt
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · rintro ⟨r, q⟩ h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨h1, h2, ?_⟩
    rcases h3.sgn.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact (core_sub H N hT hg hz hps hc hs ht htQ' hmin (hT.symm h2) a2 a1 (h3.swapR H)).swapR H
    · exact core_sub H N hT hg hz hps hc hs ht htQ' hmin h2 a1 a2 h3
  · intro h
    have h0 : ((p, s) : ℕ × ℕ) ∈ (Finset.range n ×ˢ Finset.range n).filter
        fun q => T q.1 q.2 ∧ Cr o g z q.1 q.2 := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hp, hs'⟩, hps, hc⟩
    have h1 := (Finset.mem_filter.mp (h h0)).2.2
    rcases htQ' with rfl | ⟨t1, t2, t3⟩
    · exact (h1.ne H).2.2.2.1 rfl
    · rcases hc.sgn with ⟨_, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩
      · exact not_two h1.2 b1 t3
      · -- the side of `g` is determined by the orientation
        have : 0 < o p s g := by (apply core_side H N g z p s <;> first | assumption | omega)
        linarith

/-- A region `K` of vertices not joined to `g`, closed under the descent step, is empty. -/
theorem region_empty (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g : ℕ} (hg : g < n) (K : ℕ → Prop) (hK1 : ∀ z, K z → z < n ∧ g ≠ z) (hK2 : ∀ z, K z → ¬ T g z)
    (hend : ∀ z p s, K z → T p s → Cr o g z p s → K p ∨ K s)
    (hcl : ∀ z p s t, K z → K s → T p s → Cr o g z p s → 0 < o g z s → t < n →
      0 < o g z t → 0 < o g t s → 0 < o p s t → K t)
    (hcl' : ∀ z p s t, K z → K s → T p s → Cr o g z p s → o g z s < 0 → t < n →
      o g z t < 0 → o g t s < 0 → o p s t < 0 → K t) : ∀ z, ¬ K z := by
  intro z0 hz0
  have key : ∀ m z, cnt o n T g z = m → K z → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro z hm hz
      obtain ⟨hzn, hgz⟩ := hK1 z hz
      have : ∃ c d, T c d ∧ Cr o g z c d := by
        by_contra hcon
        push Not at hcon
        exact hK2 z hz (hT.max hg hzn hgz hcon)
      obtain ⟨c, d, hcd, hcr⟩ := this
      have : ∃ p s, T p s ∧ Cr o g z p s ∧ K s := by
        rcases hend z c d hz hcd hcr with h | h
        · exact ⟨d, c, hT.symm hcd, hcr.swapR H, h⟩
        · exact ⟨c, d, hcd, hcr, h⟩
      obtain ⟨p, s, hps, hc, hs⟩ := this
      rcases hc.sgn.1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · -- `s` on the right : mirror image
        obtain ⟨t, ht, htQ, hlt⟩ := core_step H.mirror N.mirror hT.mirror hg hzn hps
          (cr_mirror.mpr hc) (by simpa using h2)
        have e : ∀ y, cnt (fun a b c => - o a b c) n T g y = cnt o n T g y := fun y => by
          unfold cnt; simp only [cr_mirror]
        rw [e, e] at hlt
        refine ih _ (hm ▸ hlt) t rfl ?_
        rcases htQ with rfl | ⟨t1, t2, t3⟩
        · exact hs
        · exact hcl' z p s t hz hs hps hc h2 ht (by linarith) (by linarith) (by linarith)
      · obtain ⟨t, ht, htQ, hlt⟩ := core_step H N hT hg hzn hps hc h2
        refine ih _ (hm ▸ hlt) t rfl ?_
        rcases htQ with rfl | ⟨t1, t2, t3⟩
        · exact hs
        · exact hcl z p s t hz hs hps hc h2 ht t1 t2 t3
  exact key _ z0 rfl hz0

/-- GAP LEMMA: if some vertex lies to the left of the edge `g w`, then `g` has a neighbour there. -/
theorem gap_left (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g w z : ℕ} (hgw : T g w) (hz : z < n) (h : 0 < o g w z) : ∃ v, T g v ∧ 0 < o g w v := by
  by_contra hcon
  push Not at hcon
  have hg := hT.lt hgw; have hw := hT.rt hgw; have ngw := hT.ne hgw
  refine region_empty H N hT hg (fun z => z < n ∧ 0 < o g w z) ?_ ?_ ?_ ?_ ?_ z ⟨hz, h⟩
  · rintro z ⟨h1, h2⟩; exact ⟨h1, (ne_of_pos H h2.ne').2.1⟩
  · rintro z ⟨h1, h2⟩ h3; have := hcon z h3; linarith
  · rintro z p s ⟨h1, h2⟩ h3 h4
    have hp := hT.lt h3; have hs := hT.rt h3
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h4.ne H
    obtain ⟨_, _, n7⟩ := ne_of_pos H h2.ne'
    by_cases e1 : w = p
    · subst e1; exact Or.inr ⟨hs, by (apply hp_endp H N g w z s <;> first | assumption | omega)⟩
    by_cases e2 : w = s
    · subst e2; exact Or.inl ⟨hp, by
        have h4' := h4.swapR H
        (apply hp_endp H N g w z p <;> first | assumption | omega)⟩
    rcases hp_end H N g w z p s hg hw h1 hp hs ngw n5 n1 n2 e1 e2 n3 n4 n6 h4 h2 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hs, h⟩
  · rintro z p s t ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6 h7 h8 t1 t2 t3
    have ngt := (ne_of_pos H t1.ne').2.1
    have hwt : w ≠ t := by
      rintro rfl; have := H.sbP h2; linarith
    exact ⟨h8, hp_cl H N g w z s t hg hw h8 ngw ngt hwt h2 h4 t1 t2 h7⟩
  · rintro z p s t ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6 h7 h8 t1 t2 t3
    have ngt := (ne_of_pos H t1.ne).2.1
    have hwt : w ≠ t := by
      rintro rfl; have := H.sbP h4; linarith
    have := hp_cl' H.mirror N.mirror g w z s t hg hw h8 ngw ngt hwt (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ⟨h8, by linarith⟩

theorem tri_cl_all (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g w v z p s t : ℕ} (hg : g < n) (hw : w < n) (hv : v < n) (hz : z < n) (hs' : s < n) (ht : t < n)
    (hp : p < n) (ngw : g ≠ w) (ngv : g ≠ v) (nwv : w ≠ v) (i1 : In o z g w v) (i2 : In o s g w v)
    (hc : Cr o g z p s) (hs : 0 < o g z s) (t1 : 0 < o g z t) (t2 : 0 < o g t s) (t3 : 0 < o p s t) :
    In o t g w v := by
  have aux : ∀ y, In o y g w v → w ≠ y ∧ v ≠ y := by
    intro y hy
    constructor
    · rintro rfl; rcases hy with h | h <;> simp [H.self3] at h
    · rintro rfl; rcases hy with h | h <;> simp [H.self3] at h
  obtain ⟨a1, a2⟩ := aux z i1
  obtain ⟨b1, b2⟩ := aux s i2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc.ne H
  obtain ⟨_, ngt, nzt⟩ := ne_of_pos H t1.ne'
  have nts : t ≠ s := by rintro rfl; simp [H.self3] at t2
  have ntp : t ≠ p := by rintro rfl; simp [H.self2] at t3
  by_cases e1 : t = w
  · subst e1; exfalso
    by_cases e2 : p = v
    · subst e2; (apply tri_cl_tw_pv H N g t p z s <;> first | assumption | omega)
    · (apply tri_cl_tw_pp H N g t v z p s <;> first | assumption | omega)
  by_cases e3 : t = v
  · subst e3; exfalso
    by_cases e2 : p = w
    · subst e2; (apply tri_cl_tv_pw H N g p t z s <;> first | assumption | omega)
    · (apply tri_cl_tv_pp H N g w t z p s <;> first | assumption | omega)
  by_cases e2 : p = w
  · subst e2; (apply tri_cl_w H N g p v z s t <;> first | assumption | omega)
  by_cases e4 : p = v
  · subst e4; (apply tri_cl_v H N g w p z s t <;> first | assumption | omega)
  (apply tri_cl H N g w v z p s t <;> first | assumption | omega)

/-- an empty `T`-triangle -/
def Tri (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  T a b ∧ T b c ∧ T a c ∧ ∀ z < n, ¬ In o z a b c

theorem In.rot {z a b c : ℕ} (h : In o z a b c) : In o z b c a := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h2, h3, h1⟩
  · exact Or.inr ⟨h2, h3, h1⟩
theorem In.flip (H : OM o) {z a b c : ℕ} (h : In o z a b c) : In o z b a c := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨H.saP h1, H.saP h3, H.saP h2⟩
  · exact Or.inl ⟨H.saN h1, H.saN h3, H.saN h2⟩
section
variable {n : ℕ} {T : ℕ → ℕ → Prop} {a b c : ℕ}
theorem Tri.rot (hT : Tg o n T) (h : Tri o n T a b c) : Tri o n T b c a :=
  ⟨h.2.1, hT.symm h.2.2.1, hT.symm h.1, fun z hz hi => h.2.2.2 z hz hi.rot.rot⟩
theorem Tri.flip (H : OM o) (hT : Tg o n T) (h : Tri o n T a b c) : Tri o n T b a c :=
  ⟨hT.symm h.1, h.2.2.1, h.2.1, fun z hz hi => h.2.2.2 z hz (hi.flip H)⟩
theorem Tri.sw (H : OM o) (hT : Tg o n T) (h : Tri o n T a b c) : Tri o n T a c b :=
  ((h.rot hT).rot hT).flip H hT
theorem tri_mirror : Tri (fun a b c => - o a b c) n T a b c ↔ Tri o n T a b c := by
  unfold Tri; simp only [in_mirror]
end

/-- E1 (existence): a `T`-edge with a vertex on its left has an empty `T`-triangle on its left. -/
theorem apex_left (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g w z : ℕ} (hgw : T g w) (hz : z < n) (h : 0 < o g w z) : ∃ v, Tri o n T g w v ∧ 0 < o g w v := by
  have hg := hT.lt hgw; have hw := hT.rt hgw; have ngw := hT.ne hgw
  obtain ⟨v0, hv0, hv0'⟩ := gap_left H N hT hgw hz h
  let Q := (Finset.range n).filter fun v => T g v ∧ 0 < o g w v
  have hQ : ∀ t, t ∈ Q ↔ T g t ∧ 0 < o g w t := fun t => by
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hT.rt h.1, h⟩⟩
  obtain ⟨v, hvQ, hm⟩ := exists_first Q ⟨v0, (hQ v0).mpr ⟨hv0, hv0'⟩⟩ (fun a b => 0 < o g a b)
    (fun a ha b hb c hc h1 h2 => by
      have e1 := ((hQ a).mp ha).2; have e2 := ((hQ b).mp hb).2; have e3 := ((hQ c).mp hc).2
      have ea := hT.rt ((hQ a).mp ha).1; have ec := hT.rt ((hQ c).mp hc).1
      obtain ⟨x1, x2, x3⟩ := ne_of_pos H e1.ne'
      obtain ⟨y1, y2, y3⟩ := ne_of_pos H e3.ne'
      have hac : a ≠ c := by
        rintro rfl; have := H.sbP h1; linarith
      (apply tr_hp H N g a b c w <;> first | assumption | omega))
    (fun a _ h => by simp [H.self3] at h)
  obtain ⟨hgv, hwv⟩ := (hQ v).mp hvQ
  have hv := hT.rt hgv
  obtain ⟨_, ngv, nwv⟩ := ne_of_pos H hwv.ne'
  have hmin : ∀ u, T g u → 0 < o g w u → ¬ 0 < o g u v := fun u h1 h2 => hm u ((hQ u).mpr ⟨h1, h2⟩)
  have inp : ∀ {z}, In o z g w v → 0 < o g w z ∧ 0 < o w v z ∧ 0 < o v g z := by
    intro z hi
    rcases hi with h | ⟨h1, h2, h3⟩
    · exact h
    · have := H.aff g w v z; linarith
  -- the triangle is empty
  have hemp : ∀ z, ¬ (z < n ∧ In o z g w v) := by
    refine region_empty H N hT hg _ ?_ ?_ ?_ ?_ ?_
    · rintro z ⟨h1, h2⟩; exact ⟨h1, (ne_of_pos H (inp h2).1.ne').2.1⟩
    · rintro z ⟨h1, h2⟩ h3
      exact hmin z h3 (inp h2).1 (H.cyP (inp h2).2.2)
    · rintro z p s ⟨h1, h2⟩ h3 h4
      have hp := hT.lt h3; have hs := hT.rt h3
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h4.ne H
      have nwz : w ≠ z := by rintro rfl; have := (inp h2).1; simp [H.self3] at this
      have nvz : v ≠ z := by rintro rfl; have := (inp h2).2.1; simp [H.self3] at this
      have c1 := hT.nc hgw h3
      have c2 := hT.nc hgv h3
      by_contra hcon
      push Not at hcon
      have m1 : ¬ In o p g w v := fun h => hcon.1 hp h
      have m2 : ¬ In o s g w v := fun h => hcon.2 hs h
      by_cases e1 : p = w
      · subst e1
        by_cases e2 : s = v
        · subst e2; (apply tri_end_wv H N g p s z <;> first | assumption | omega)
        · exact m2 (by (apply tri_end_w H N g p v z s <;> first | assumption | omega))
      by_cases e2 : p = v
      · subst e2
        by_cases e3 : s = w
        · subst e3
          have h4' := h4.swapR H
          (apply tri_end_wv H N g s p z <;> first | assumption | omega)
        · exact m2 (by (apply tri_end_v H N g w p z s <;> first | assumption | omega))
      have h4' := h4.swapR H
      have c1' := hT.nc hgw (hT.symm h3)
      have c2' := hT.nc hgv (hT.symm h3)
      by_cases e3 : s = w
      · subst e3; exact m1 (by (apply tri_end_w H N g s v z p <;> first | assumption | omega))
      by_cases e4 : s = v
      · subst e4; exact m1 (by (apply tri_end_v H N g w s z p <;> first | assumption | omega))
      (apply tri_end H N g w v z p s <;> first | assumption | omega)
    · rintro z p s t ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6 h7 h8 t1 t2 t3
      exact ⟨h8, tri_cl_all H N hT hg hw hv h1 h3 h8 (hT.lt h5) ngw ngv nwv h2 h4 h6 h7 t1 t2 t3⟩
    · rintro z p s t ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6 h7 h8 t1 t2 t3
      refine ⟨h8, in_mirror.mp (tri_cl_all H.mirror N.mirror hT.mirror hg hw hv h1 h3 h8 (hT.lt h5)
        ngw ngv nwv (in_mirror.mpr h2) (in_mirror.mpr h4) (cr_mirror.mpr h6) ?_ ?_ ?_ ?_)⟩ <;> linarith
  -- the third side is not crossed
  have hside : T w v := by
    refine hT.max hw hv nwv fun p s hps hc => ?_
    have hp := hT.lt hps; have hs := hT.rt hps
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc.ne H
    have gcase : ∀ s, T g s → Cr o w v g s → False := by
      intro s hgs hc
      have hs := hT.rt hgs
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc.ne H
      have e1 : 0 < o g w s := by (apply side_g H N g w v s <;> first | assumption | omega)
      have e2 : 0 < o g s v := by (apply side_g' H N g w v s <;> first | assumption | omega)
      exact hmin s hgs e1 e2
    by_cases e1 : g = p
    · subst e1; exact gcase s hps hc
    by_cases e2 : g = s
    · subst e2; exact gcase p (hT.symm hps) (hc.swapR H)
    have c1 := hT.nc hgw hps
    have c2 := hT.nc hgv hps
    have m1 : ¬ In o p g w v := fun h => hemp p ⟨hp, h⟩
    have m2 : ¬ In o s g w v := fun h => hemp s ⟨hs, h⟩
    (apply side_end H N g w v p s <;> first | assumption | omega)
  exact ⟨v, ⟨hgw, hside, hgv, fun z hz hi => hemp z ⟨hz, hi⟩⟩, hwv⟩

/-- E1 (uniqueness) -/
theorem apex_left_uniq (H : OM o) {n : ℕ} (N : ND o n) {T : ℕ → ℕ → Prop} (hT : Tg o n T)
    {g w u v : ℕ} (h1 : Tri o n T g w u) (h2 : Tri o n T g w v) (h3 : 0 < o g w u) (h4 : 0 < o g w v) :
    u = v := by
  by_contra huv
  have hg := hT.lt h1.1; have hw := hT.rt h1.1; have hu := hT.rt h1.2.1; have hv := hT.rt h2.2.1
  obtain ⟨n1, n2, n3⟩ := ne_of_pos H h3.ne'
  obtain ⟨_, m2, m3⟩ := ne_of_pos H h4.ne'
  have c1 := hT.nc h2.2.2.1 h1.2.1
  have c2 := hT.nc h2.2.1 h1.2.2.1
  have e1 := h1.2.2.2 v hv
  have e2 := h2.2.2.2 u hu
  (apply apex_uniq H N g w u v <;> first | assumption | omega)

end OMA.P156193

end

/-! ### Part: LDefs -/

section

namespace OMA.P156193
open Classical

variable (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (Light : ℕ → Prop)

/-- interior vertex whose triangle contains another vertex -/
def Bk (x : ℕ) : Prop := 0 < x ∧ x + 1 < n ∧ ∃ z < n, In o z (x - 1) x (x + 1)

/-- `g` is the blocker of `x`: the vertex inside the triangle with least angle at `x-1` -/
def IsG (x g : ℕ) : Prop := 0 < x ∧ x + 1 < n ∧ g < n ∧ In o g (x - 1) x (x + 1) ∧
  ∀ z < n, In o z (x - 1) x (x + 1) → z ≠ g → 0 < o (x - 1) x (x + 1) * o (x - 1) g z

/-- exactly one of the three sides is a path edge -/
def One (a b c : ℕ) : Prop :=
  ((a + 1 = b ∨ b + 1 = a) ∧ ¬ (b + 1 = c ∨ c + 1 = b) ∧ ¬ (a + 1 = c ∨ c + 1 = a)) ∨
  (¬ (a + 1 = b ∨ b + 1 = a) ∧ (b + 1 = c ∨ c + 1 = b) ∧ ¬ (a + 1 = c ∨ c + 1 = a)) ∨
  (¬ (a + 1 = b ∨ b + 1 = a) ∧ ¬ (b + 1 = c ∨ c + 1 = b) ∧ (a + 1 = c ∨ c + 1 = a))

/-- regular vertex: interior, every triangle there has exactly one path edge, and no non-path hull edge -/
structure Reg (q : ℕ) : Prop where
  pos : 0 < q
  lt : q + 1 < n
  one : ∀ b c, Tri o n T q b c → One q b c
  hull : ∀ u, T q u → u + 1 ≠ q → q + 1 ≠ u → (∃ z < n, 0 < o q u z) ∧ ∃ z < n, o q u z < 0

/-- nice vertex: regular, blocked, and all path edges in its triangles are light -/
structure Nice (q : ℕ) : Prop where
  reg : Reg o n T q
  bk : Bk o n q
  light : ∀ b c i, Tri o n T q b c → (i = q ∨ i = b ∨ i = c) → (i + 1 = q ∨ i + 1 = b ∨ i + 1 = c) → Light i

/-- the block of `u` at `q` -/
def Blo (q s t : ℕ) : Prop := s ≤ t ∧ (∀ i, s ≤ i → i < t → Tri o n T q i (i + 1)) ∧
  (t + 1 < q ∨ q + 1 < s) ∧
  ((Tri o n T q (q - 1) t ∧ Tri o n T q (q + 1) s) ∨ (Tri o n T q (q - 1) s ∧ Tri o n T q (q + 1) t))

/-- number of triangles at `q` -/
noncomputable def deg (q : ℕ) : ℕ := {p : ℕ × ℕ | p.1 < p.2 ∧ Tri o n T q p.1 p.2}.ncard

def PathIn : Prop := ∀ i, i + 1 < n → T i (i + 1)

/-! ### statements -/

/-- LOCAL 1: any noncrossing symmetric edge set extends to a maximal one. -/
def ExtendStmt : Prop := ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (R : ℕ → ℕ → Prop), OM o →
  (∀ a b, R a b → R b a) → (∀ a b, R a b → a < n ∧ a ≠ b) → (∀ a b c d, R a b → R c d → ¬ Cr o a b c d) →
  ∃ T, Tg o n T ∧ ∀ a b, R a b → T a b

/-- LOCAL 2: triangle counts (`X` = abscissas). -/
def CountStmt : Prop := ∀ (X Y : ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop), 3 ≤ n → XInj X n →
  ND (det X Y) n → Tg (det X Y) n T → PathIn n T →
  {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri (det X Y) n T p.1 p.2.1 p.2.2}.ncard ≤ 2 * n ∧
  {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri (det X Y) n T p.1 p.2.1 p.2.2 ∧
      p.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.2.2}.ncard +
    {p : ℕ × ℕ | p.1 + 1 < p.2 ∧ T p.1 p.2 ∧ ((∀ z < n, ¬ 0 < det X Y p.1 p.2 z) ∨
      ∀ z < n, ¬ det X Y p.1 p.2 z < 0)}.ncard ≤
    {x : ℕ | 0 < x ∧ Tri (det X Y) n T (x - 1) x (x + 1)}.ncard + 2

/-- LOCAL 3: blocker facts. -/
structure GFacts (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : Prop where
  ex : ∀ x, Bk o n x → ∃ g, IsG o n x g
  free : ∀ x, 0 < x → x + 1 < n → ¬ Bk o n x → ∀ i, i + 1 < n → ¬ Cr o (x - 1) (x + 1) i (i + 1)
  nc1 : ∀ x g, IsG o n x g → ∀ i, i + 1 < n → ¬ Cr o (x - 1) g i (i + 1) ∧ ¬ Cr o x g i (i + 1)
  emp : ∀ x g, IsG o n x g → ∀ z < n, ¬ In o z (x - 1) x g
  two : ∀ x x' g, IsG o n x g → IsG o n x' g → x ≤ x' + 1
  nc2 : ∀ x x' g g' a a', IsG o n x g → IsG o n x' g' → x + 1 < x' → g + 2 ≠ x → g' + 2 ≠ x' →
    (a = x - 1 ∨ a = x) → (a' = x' - 1 ∨ a' = x') → ¬ Cr o a g a' g'
  sides : ∀ x g u, IsG o n x g → u < n → u ≠ g → (∃ z < n, 0 < o u g z) ∧ ∃ z < n, o u g z < 0
def GStmt : Prop := ∀ o n, OM o → ND o n → PathNC o n → GFacts o n

/-- LOCAL 3': if the far side of the blocker `m` of `x` has a single apex `k`, then `k` blocks `m`. -/
def ThinStmt : Prop := ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop), OM o → ND o n → PathNC o n →
  Tg o n T → PathIn n T → ∀ x m k, IsG o n x m → 1 < x → m + 2 ≠ x → T (x - 1) m → T x m → Bk o n m →
    Tri o n T m (m - 1) k → Tri o n T m (m + 1) k → k ≠ x → k + 1 ≠ x → IsG o n m k

/-- LOCAL 4: blocks at regular vertices. -/
def BlockStmt : Prop := ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop), OM o → ND o n → Tg o n T →
  PathIn n T → ∀ q, Reg o n T q → ∀ u, T q u → u + 1 ≠ q → q + 1 ≠ u → ∃ s t, s ≤ u ∧ u ≤ t ∧ Blo o n T q s t

/-- how the deleted vertex `x` determines `m` up to boundedly many choices -/
def Near (D m x : ℕ) : Prop := (∃ q, m ≤ q + (D + 2) ∧ q ≤ m + (D + 2) ∧
  (q = x ∨ Tri o n T q (x - 1) x ∨ Tri o n T q x (x + 1))) ∨ IsG o n m x

/-- LOCAL 5: the surgery at `m`. -/
def SurgStmt : Prop := ∀ D : ℕ, 3 ≤ D → ∃ r : ℕ, ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop)
  (Light : ℕ → Prop), OM o → ND o n → Tg o n T → PathIn n T → ∀ x m, 0 < x →
    (∀ q, m ≤ q + (D + 2) → q ≤ m + (D + 2) → Nice o n T Light q) → Tri o n T m (x - 1) x →
    (∀ k, Tri o n T m (m - 1) k → Tri o n T m (m + 1) k → k ≠ x → k + 1 ≠ x →
      IsG o n m k ∧ Nice o n T Light k ∧ deg o n T k ≤ D) →
    (∃ a b, a ≠ b ∧ Tri o n T (m - 1) m a ∧ Tri o n T (m - 1) m b) →
    ∃ y g, IsMove n o Light r y g ∧ Near o n T D m y

end OMA.P156193

end

/-! ### Part: LBase -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

theorem OM.sb (H : OM o) (a b c : ℕ) : o a c b = - o a b c := by
  rw [← H.cyc a c b, H.swap b c a, H.cyc a b c]

theorem Tri.sgn (H : OM o) (N : ND o n) (hT : Tg o n T) {a b c : ℕ} (h : Tri o n T a b c) :
    o a b c < 0 ∨ 0 < o a b c :=
  lt_or_gt_of_ne (N a b c (hT.lt h.1) (hT.rt h.1) (hT.rt h.2.1) (hT.ne h.1) (hT.ne h.2.2.1) (hT.ne h.2.1))

theorem apex_right_uniq (H : OM o) (N : ND o n) (hT : Tg o n T) {g w u v : ℕ}
    (h1 : Tri o n T g w u) (h2 : Tri o n T g w v) (h3 : o g w u < 0) (h4 : o g w v < 0) : u = v :=
  apex_left_uniq H.mirror N.mirror hT.mirror (tri_mirror.mpr h1) (tri_mirror.mpr h2)
    (by linarith) (by linarith)

theorem apex_right (H : OM o) (N : ND o n) (hT : Tg o n T) {g w z : ℕ} (hgw : T g w) (hz : z < n)
    (h : o g w z < 0) : ∃ v, Tri o n T g w v ∧ o g w v < 0 := by
  obtain ⟨v, h1, h2⟩ := apex_left H.mirror N.mirror hT.mirror hgw hz (by linarith)
  exact ⟨v, tri_mirror.mp h1, by linarith⟩

theorem apex_two (H : OM o) (N : ND o n) (hT : Tg o n T) {a b c d e : ℕ}
    (h1 : Tri o n T a b c) (h2 : Tri o n T a b d) (h3 : Tri o n T a b e) : c = d ∨ c = e ∨ d = e := by
  rcases h1.sgn H N hT with a1 | a1 <;> rcases h2.sgn H N hT with a2 | a2 <;>
    rcases h3.sgn H N hT with a3 | a3
  · exact Or.inl (apex_right_uniq H N hT h1 h2 a1 a2)
  · exact Or.inl (apex_right_uniq H N hT h1 h2 a1 a2)
  · exact Or.inr (Or.inl (apex_right_uniq H N hT h1 h3 a1 a3))
  · exact Or.inr (Or.inr (apex_left_uniq H N hT h2 h3 a2 a3))
  · exact Or.inr (Or.inr (apex_right_uniq H N hT h2 h3 a2 a3))
  · exact Or.inr (Or.inl (apex_left_uniq H N hT h1 h3 a1 a3))
  · exact Or.inl (apex_left_uniq H N hT h1 h2 a1 a2)
  · exact Or.inl (apex_left_uniq H N hT h1 h2 a1 a2)

/-- an edge with vertices on both sides has two different apexes -/
theorem two_apexes (H : OM o) (N : ND o n) (hT : Tg o n T) {a b : ℕ} (hab : T a b)
    (h1 : ∃ z < n, 0 < o a b z) (h2 : ∃ z < n, o a b z < 0) :
    ∃ c d, c ≠ d ∧ Tri o n T a b c ∧ Tri o n T a b d := by
  obtain ⟨z, hz, h⟩ := h1
  obtain ⟨z', hz', h'⟩ := h2
  obtain ⟨c, c1, c2⟩ := apex_left H N hT hab hz h
  obtain ⟨d, d1, d2⟩ := apex_right H N hT hab hz' h'
  exact ⟨c, d, by rintro rfl; linarith, c1, d1⟩

theorem path_nc (H : OM o) (hP : PathNC o n) {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) :
    ¬ Cr o i (i + 1) j (j + 1) := by
  intro h
  obtain ⟨h1, h2, h3, h4, _, _⟩ := h.ne H
  rcases lt_trichotomy i j with h5 | h5 | h5
  · exact hP i j (by omega) hj h
  · exact h1 h5
  · exact hP j i (by omega) hi h.symm

theorem Rch.mono {g : ℕ → ℕ} {r r' a b : ℕ} (hr : r ≤ r') (h : Rch n Light g r a b) :
    Rch n Light g r' a b := by
  induction hr with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem IsMove.mono {r r' x : ℕ} {g : ℕ → ℕ} (hr : r ≤ r') (h : IsMove n o Light r x g) :
    IsMove n o Light r' x g :=
  ⟨h.x_lt, h.lt, h.ne, h.inj, h.nc, h.nx,
   fun i h1 h2 => ⟨(h.rem i h1 h2).1, (h.rem i h1 h2).2.1.mono hr, (h.rem i h1 h2).2.2.mono hr⟩,
   fun a b h1 h2 h3 => ⟨(h.add a b h1 h2 h3).1.mono hr, (h.add a b h1 h2 h3).2.mono hr⟩, h.few⟩

theorem IsG.uniq (H : OM o) (N : ND o n) {x g g' : ℕ} (h : IsG o n x g) (h' : IsG o n x g') : g = g' := by
  by_contra hne
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨_, _, h3', h4', h5'⟩ := h'
  have a1 := h5 g' h3' h4' (Ne.symm hne)
  have a2 := h5' g h3 h4 hne
  rw [H.sb (x - 1) g g'] at a2
  linarith

theorem PathIn.bwd (hT : Tg o n T) (hp : PathIn n T) {i : ℕ} (h : 0 < i) (h' : i < n) : T (i - 1) i := by
  have := hp (i - 1) (by omega)
  rwa [Nat.sub_add_cancel h] at this

/-- vertices seeing the edge `a b` as an empty triangle: at most two -/
theorem apex_ncard (H : OM o) (N : ND o n) (hT : Tg o n T) (a b : ℕ) : {q | Tri o n T q a b}.ncard ≤ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, d, e, hc, hd, he, h1, h2, h3⟩ := (Set.two_lt_ncard_iff
    (Set.finite_of_ncard_pos (by omega))).mp hcon
  rcases apex_two H N hT (Tri.rot hT hc) (Tri.rot hT hd) (Tri.rot hT he) with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

end OMA.P156193

end

/-! ### Part: LCount -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

theorem cover_ncard {α β : Type*} {S : Set α} (hS : S.Finite) {W : Set β} (f : α → Finset β) (k : ℕ)
    (hk : ∀ a ∈ S, (f a).card ≤ k) (hW : ∀ w ∈ W, ∃ a ∈ S, w ∈ f a) : W.ncard ≤ k * S.ncard := by
  have h1 : W ⊆ (hS.toFinset.biUnion f : Finset β) := by
    intro w hw
    obtain ⟨a, ha, h⟩ := hW w hw
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, hS.mem_toFinset.mpr ha, h⟩)
  calc W.ncard ≤ ((hS.toFinset.biUnion f : Finset β) : Set β).ncard :=
        Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    _ = (hS.toFinset.biUnion f).card := Set.ncard_coe_finset _
    _ ≤ hS.toFinset.card * k := Finset.card_biUnion_le_card_mul _ _ _ fun a ha =>
        hk a (hS.mem_toFinset.mp ha)
    _ = k * S.ncard := by rw [Set.ncard_eq_toFinset_card S hS, Nat.mul_comm]

theorem Tri.lt3 (hT : Tg o n T) {a b c : ℕ} (h : Tri o n T a b c) : a < n ∧ b < n ∧ c < n :=
  ⟨hT.lt h.1, hT.rt h.1, hT.rt h.2.1⟩
theorem Tri.ne3 (hT : Tg o n T) {a b c : ℕ} (h : Tri o n T a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨hT.ne h.1, hT.ne h.2.1, hT.ne h.2.2.1⟩

theorem nice_of (H : OM o) (hT : Tg o n T) {q : ℕ} (hbk : Bk o n q)
    (h0 : ∀ a b c, a < b → b < c → Tri o n T a b c → a + 1 ≠ b → b + 1 ≠ c → q ≠ a ∧ q ≠ b ∧ q ≠ c)
    (h2 : ∀ x, 0 < x → Tri o n T (x - 1) x (x + 1) → q ≠ x - 1 ∧ q ≠ x ∧ q ≠ x + 1)
    (hh : ∀ a b, a + 1 < b → T a b → ((∀ z < n, ¬ 0 < o a b z) ∨ ∀ z < n, ¬ o a b z < 0) → q ≠ a ∧ q ≠ b)
    (hv : ∀ i, i + 1 < n → ¬ Light i → q ≠ i ∧ q ≠ i + 1 ∧ ¬ Tri o n T q i (i + 1)) :
    Nice o n T Light q := by
  have srt : ∀ a b c, a < b → b < c → Tri o n T a b c → (q = a ∨ q = b ∨ q = c) →
      (a + 1 = b ∧ b + 1 ≠ c) ∨ (a + 1 ≠ b ∧ b + 1 = c) := by
    intro a b c hab hbc h hq
    by_cases e1 : a + 1 = b <;> by_cases e2 : b + 1 = c
    · exfalso
      obtain ⟨x1, x2, x3⟩ := h2 b (by omega) (by
        have : b - 1 = a := by omega
        rw [this, e2]; exact h)
      omega
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · obtain ⟨x1, x2, x3⟩ := h0 a b c hab hbc h e1 e2; omega
  refine ⟨⟨hbk.1, hbk.2.1, ?_, ?_⟩, hbk, ?_⟩
  · intro b c h
    obtain ⟨n1, n2, n3⟩ := h.ne3 hT
    unfold One
    rcases lt_or_gt_of_ne n1 with a1 | a1 <;> rcases lt_or_gt_of_ne n2 with a2 | a2 <;>
      rcases lt_or_gt_of_ne n3 with a3 | a3
    · have := srt q b c a1 a2 h (by omega); omega
    · omega
    · have := srt q c b a3 a2 (h.sw H hT) (by omega); omega
    · have := srt c q b a3 a1 ((h.rot hT).rot hT) (by omega); omega
    · have := srt b q c a1 a3 (h.flip H hT) (by omega); omega
    · have := srt b c q a2 a3 (h.rot hT) (by omega); omega
    · omega
    · have := srt c b q a2 a1 ((h.rot hT).flip H hT) (by omega); omega
  · intro u hu h3 h4
    have hne := hT.ne hu
    by_contra hcon
    rcases lt_or_gt_of_ne hne with a | a
    · refine (hh q u (by omega) hu ?_).1 rfl
      by_contra hc; push Not at hc; exact hcon hc
    · refine (hh u q (by omega) (hT.symm hu) ?_).2 rfl
      by_contra hc; push Not at hc
      obtain ⟨⟨z, z1, z2⟩, y, y1, y2⟩ := hc
      exact hcon ⟨⟨y, y1, H.saN y2⟩, z, z1, H.saP z2⟩
  · intro b c i h hi hi'
    by_contra hl
    obtain ⟨l1, l2, l3⟩ := h.lt3 hT
    obtain ⟨x1, x2, x3⟩ := hv i (by omega) hl
    have : (b = i ∧ c = i + 1) ∨ (b = i + 1 ∧ c = i) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact x3 h
    · exact x3 (h.sw H hT)

theorem nonnice_card (H : OM o) (N : ND o n) (hT : Tg o n T)
    (hc : {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri o n T p.1 p.2.1 p.2.2 ∧
        p.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.2.2}.ncard +
      {p : ℕ × ℕ | p.1 + 1 < p.2 ∧ T p.1 p.2 ∧ ((∀ z < n, ¬ 0 < o p.1 p.2 z) ∨
        ∀ z < n, ¬ o p.1 p.2 z < 0)}.ncard ≤
      {x : ℕ | 0 < x ∧ Tri o n T (x - 1) x (x + 1)}.ncard + 2) :
    {q | q < n ∧ ¬ Nice o n T Light q}.ncard ≤
      9 * {x | 0 < x ∧ x + 1 < n ∧ ¬ Bk o n x}.ncard + 12 + 4 * {i | i + 1 < n ∧ ¬ Light i}.ncard := by
  set S0 := {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri o n T p.1 p.2.1 p.2.2 ∧
        p.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.2.2} with hS0
  set Sh := {p : ℕ × ℕ | p.1 + 1 < p.2 ∧ T p.1 p.2 ∧ ((∀ z < n, ¬ 0 < o p.1 p.2 z) ∨
        ∀ z < n, ¬ o p.1 p.2 z < 0)} with hSh
  set S2 := {x : ℕ | 0 < x ∧ Tri o n T (x - 1) x (x + 1)} with hS2
  set Sb := {x | 0 < x ∧ x + 1 < n ∧ ¬ Bk o n x} with hSb
  set Sv := {i | i + 1 < n ∧ ¬ Light i} with hSv
  have f0 : S0.Finite := (Finset.finite_toSet (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n)).subset
    fun p hp => by
      have := hp.2.2.1.lt3 hT
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]; exact this
  have fh : Sh.Finite := (Finset.finite_toSet (Finset.range n ×ˢ Finset.range n)).subset
    fun p hp => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      exact ⟨hT.lt hp.2.1, hT.rt hp.2.1⟩
  have f2 : S2.Finite := (Set.finite_Iio n).subset fun x hx => (hx.2.lt3 hT).2.1
  have fb : Sb.Finite := (Set.finite_Iio n).subset fun x hx => by
    have := hx.2.1; simp only [Set.mem_Iio]; omega
  have fv : Sv.Finite := (Set.finite_Iio n).subset fun x hx => by
    have := hx.1; simp only [Set.mem_Iio]; omega
  have h2b : S2.ncard ≤ Sb.ncard := Set.ncard_le_ncard (fun x hx => ⟨hx.1, (hx.2.lt3 hT).2.2, fun hb => by
    obtain ⟨_, _, z, hz, hi⟩ := hb
    exact hx.2.2.2.2 z hz hi⟩) fb
  -- the five kinds of exceptional vertices
  set W0 := {q | ∃ p ∈ S0, q ∈ ({p.1, p.2.1, p.2.2} : Finset ℕ)} with hW0
  set Wh := {q | ∃ p ∈ Sh, q ∈ ({p.1, p.2} : Finset ℕ)} with hWh
  set W2 := {q | ∃ x ∈ S2, q ∈ ({x - 1, x, x + 1} : Finset ℕ)} with hW2
  let fvv : ℕ → Finset ℕ := fun i => insert i (insert (i + 1) ((Finset.range n).filter fun q => Tri o n T q i (i + 1)))
  set Wv := {q | ∃ i ∈ Sv, q ∈ fvv i} with hWv
  have c0 : W0.ncard ≤ 3 * S0.ncard := cover_ncard f0 _ 3 (fun p _ => Finset.card_le_three) fun w hw => hw
  have ch : Wh.ncard ≤ 2 * Sh.ncard := cover_ncard fh _ 2 (fun p _ => Finset.card_le_two) fun w hw => hw
  have c2 : W2.ncard ≤ 3 * S2.ncard := cover_ncard f2 _ 3 (fun p _ => Finset.card_le_three) fun w hw => hw
  have cv : Wv.ncard ≤ 4 * Sv.ncard := by
    refine cover_ncard fv fvv 4 (fun i _ => ?_) fun w hw => hw
    have : ((Finset.range n).filter fun q => Tri o n T q i (i + 1)).card ≤ 2 := by
      refine le_trans (le_of_eq ?_) (apex_ncard H N hT i (i + 1))
      rw [← Set.ncard_coe_finset]; congr 1; ext q
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨(h.lt3 hT).1, h⟩⟩
    have e1 := Finset.card_insert_le i (insert (i + 1) ((Finset.range n).filter fun q => Tri o n T q i (i + 1)))
    have e2 := Finset.card_insert_le (i + 1) ((Finset.range n).filter fun q => Tri o n T q i (i + 1))
    simp only [fvv]; omega
  have hsub : {q | q < n ∧ ¬ Nice o n T Light q} ⊆ (((({0, n - 1} ∪ Sb) ∪ W0) ∪ Wh) ∪ W2) ∪ Wv := by
    rintro q ⟨hq, hnice⟩
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hcon
    refine hnice (nice_of H hT ?_ ?_ ?_ ?_ ?_)
    · by_contra hb; exact a3 ⟨by omega, by omega, hb⟩
    · intro a b c h1 h2 h3 h4 h5
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> exact a4 ⟨(a, b, c), ⟨h1, h2, h3, h4, h5⟩, by simp [e]⟩
    · intro x h1 h2
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> exact a6 ⟨x, ⟨h1, h2⟩, by simp [e]⟩
    · intro a b h1 h2 h3
      refine ⟨?_, ?_⟩ <;> intro e <;> exact a5 ⟨(a, b), ⟨h1, h2, h3⟩, by simp [e]⟩
    · intro i h1 h2
      refine ⟨?_, ?_, ?_⟩
      · intro e; exact a7 ⟨i, ⟨h1, h2⟩, by simp [fvv, e]⟩
      · intro e; exact a7 ⟨i, ⟨h1, h2⟩, by simp [fvv, e]⟩
      · intro h3; exact a7 ⟨i, ⟨h1, h2⟩, by simp only [fvv, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; exact Or.inr (Or.inr ⟨hq, h3⟩)⟩
  have fin : ((((({0, n - 1} ∪ Sb) ∪ W0) ∪ Wh) ∪ W2) ∪ Wv : Set ℕ).Finite := by
    have g0 : W0.Finite := (Set.finite_Iio n).subset (by
      rintro q ⟨p, hp, hq⟩; have := hp.2.2.1.lt3 hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Set.mem_Iio]; omega)
    have gh : Wh.Finite := (Set.finite_Iio n).subset (by
      rintro q ⟨p, hp, hq⟩; have e1 := hT.lt hp.2.1; have e2 := hT.rt hp.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Set.mem_Iio]; omega)
    have g2 : W2.Finite := (Set.finite_Iio n).subset (by
      rintro q ⟨p, hp, hq⟩; have := hp.2.lt3 hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Set.mem_Iio]; omega)
    have gv : Wv.Finite := (Set.finite_Iio n).subset (by
      rintro q ⟨p, hp, hq⟩; have := hp.1
      simp only [fvv, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hq
      simp only [Set.mem_Iio]; omega)
    exact ((((((Set.toFinite _).union fb).union g0).union gh).union g2).union gv)
  have t := Set.ncard_le_ncard hsub fin
  have u1 := Set.ncard_union_le (((({0, n - 1} ∪ Sb) ∪ W0) ∪ Wh) ∪ W2) Wv
  have u2 := Set.ncard_union_le ((({0, n - 1} ∪ Sb) ∪ W0) ∪ Wh) W2
  have u3 := Set.ncard_union_le (({0, n - 1} ∪ Sb) ∪ W0) Wh
  have u4 := Set.ncard_union_le ({0, n - 1} ∪ Sb) W0
  have u5 := Set.ncard_union_le {0, n - 1} Sb
  have u6 : ({0, n - 1} : Set ℕ).ncard ≤ 2 := by
    have := Set.ncard_insert_le 0 {n - 1}
    rw [Set.ncard_singleton] at this; exact this
  omega

/-- few vertices have many triangles -/
theorem hub_card (H : OM o) (hT : Tg o n T) (D : ℕ)
    (hc : {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri o n T p.1 p.2.1 p.2.2}.ncard ≤ 2 * n) :
    {q | q < n ∧ D < deg o n T q}.ncard * (D + 1) ≤ 6 * n := by
  set S := {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri o n T p.1 p.2.1 p.2.2} with hS
  set P := {p : ℕ × ℕ × ℕ | p.2.1 < p.2.2 ∧ Tri o n T p.1 p.2.1 p.2.2} with hP
  have fP : P.Finite := (Finset.finite_toSet (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n)).subset
    fun p hp => by
      have := hp.2.lt3 hT
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]; exact this
  have fS : S.Finite := fP.subset fun p hp => ⟨hp.2.1, hp.2.2⟩
  have h1 : P.ncard ≤ 3 * S.ncard := by
    refine cover_ncard fS (fun p => {(p.1, p.2.1, p.2.2), (p.2.1, p.1, p.2.2), (p.2.2, p.1, p.2.1)}) 3
      (fun p _ => Finset.card_le_three) ?_
    rintro ⟨q, b, c⟩ ⟨h2, h3⟩
    simp only at h2 h3
    obtain ⟨n1, n2, n3⟩ := h3.ne3 hT
    rcases lt_or_gt_of_ne n1 with a1 | a1
    · exact ⟨(q, b, c), ⟨a1, h2, h3⟩, by simp⟩
    rcases lt_or_gt_of_ne n3 with a3 | a3
    · exact ⟨(b, q, c), ⟨a1, a3, h3.flip H hT⟩, by simp⟩
    · exact ⟨(b, c, q), ⟨h2, a3, h3.rot hT⟩, by simp⟩
  have fB : {q | q < n ∧ D < deg o n T q}.Finite := (Set.finite_Iio n).subset fun x hx => hx.1
  have h2 : fB.toFinset.card * (D + 1) ≤ fP.toFinset.card := by
    calc fB.toFinset.card * (D + 1) = ∑ _q ∈ fB.toFinset, (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ fB.toFinset, (fP.toFinset.filter fun p => p.1 = q).card := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hd := ((fB.mem_toFinset).mp hq).2
          have : deg o n T q ≤ (fP.toFinset.filter fun p => p.1 = q).card := by
            unfold deg
            rw [← Set.ncard_coe_finset]
            refine Set.ncard_le_ncard_of_injOn (fun p => (q, p.1, p.2)) ?_ ?_ (Finset.finite_toSet _)
            · rintro ⟨b, c⟩ ⟨e1, e2⟩
              simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact ⟨⟨e1, e2⟩, trivial⟩
            · rintro ⟨b, c⟩ _ ⟨b', c'⟩ _ e
              simpa using e
          omega
      _ ≤ fP.toFinset.card := by
          rw [← Finset.card_biUnion]
          · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun q _ => Finset.filter_subset _ _)
          · intro x _ y _ hxy
            refine Finset.disjoint_left.mpr fun p hp hp' => hxy ?_
            rw [← (Finset.mem_filter.mp hp).2, ← (Finset.mem_filter.mp hp').2]
  rw [Set.ncard_eq_toFinset_card _ fB]
  rw [Set.ncard_eq_toFinset_card _ fP] at h1
  omega

end OMA.P156193

end

/-! ### Part: LPlan -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

/-- closing a noncrossing family under reversal of edges -/
theorem nc_sym (H : OM o) {R : ℕ → ℕ → Prop} (h : ∀ a b c d, R a b → R c d → ¬ Cr o a b c d) :
    ∀ a b c d, (R a b ∨ R b a) → (R c d ∨ R d c) → ¬ Cr o a b c d := by
  intro a b c d h1 h2 hc
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h _ _ _ _ h1 h2 hc
  · exact h _ _ _ _ h1 h2 (hc.swapR H)
  · exact h _ _ _ _ h1 h2 (hc.swapL H)
  · exact h _ _ _ _ h1 h2 ((hc.swapL H).swapR H)

/-- deleting a vertex that is not blocked -/
theorem ear_case (hR : RearrStmt) : ∃ r : ℕ, ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (Light : ℕ → Prop), OM o →
    PathNC o n → GFacts o n → ∀ x, 0 < x → x + 1 < n → ¬ Bk o n x → Light (x - 1) → Light x →
    ∃ g, IsMove n o Light r x g := by
  obtain ⟨r, hr⟩ := hR 0
  refine ⟨r, fun o n Light H hP G x h0 h1 hb l1 l2 => ?_⟩
  let R : ℕ → ℕ → Prop := fun a b => (a + 1 = b ∧ b < n) ∨ (a = x - 1 ∧ b = x + 1)
  have hRn : ∀ a b c d, R a b → R c d → ¬ Cr o a b c d := by
    rintro a b c d (⟨rfl, h2⟩ | ⟨rfl, rfl⟩) (⟨rfl, h4⟩ | ⟨rfl, rfl⟩) hc
    · exact path_nc H hP h2 h4 hc
    · exact G.free x h0 h1 hb a h2 hc.symm
    · exact G.free x h0 h1 hb c h4 hc
    · exact (hc.ne H).1 rfl
  refine (hr n o (fun a b => R a b ∨ R b a) Light (fun a b h => h.symm)
    (fun i hi => Or.inl (Or.inl ⟨rfl, hi⟩)) (nc_sym H hRn)).1 x h0 h1 (Or.inl (Or.inr ⟨rfl, rfl⟩)) l1 l2

/-- the candidates: odd vertices with two blocked vertices -/
def Cd (o : ℕ → ℕ → ℕ → ℝ) (n x : ℕ) : Prop := x % 2 = 1 ∧ Bk o n (x - 1) ∧ Bk o n x

theorem Cd.g_ne (G : GFacts o n) {x g : ℕ} (h : Cd o n x) (hg : IsG o n x g) : g + 2 ≠ x := by
  intro e
  obtain ⟨_, ⟨h1, h2, z, hz, hi⟩, _⟩ := h
  refine G.emp x g hg z hz ?_
  have e1 : x - 1 - 1 = g := by omega
  have e2 : x - 1 + 1 = x := by omega
  rw [e1, e2] at hi
  exact hi.rot

theorem T_exists (hE : ExtendStmt) (H : OM o) (hP : PathNC o n) (G : GFacts o n) (g1 : ℕ → ℕ)
    (hg : ∀ x, Bk o n x → IsG o n x (g1 x)) :
    ∃ T, Tg o n T ∧ PathIn n T ∧ ∀ x, Cd o n x → T (x - 1) (g1 x) ∧ T x (g1 x) := by
  let R : ℕ → ℕ → Prop := fun a b => (a + 1 = b ∧ b < n) ∨ ∃ x, Cd o n x ∧ (a = x - 1 ∨ a = x) ∧ b = g1 x
  have hRn : ∀ a b c d, R a b → R c d → ¬ Cr o a b c d := by
    rintro a b c d (⟨rfl, h2⟩ | ⟨x, h1, h2, rfl⟩) (⟨rfl, h4⟩ | ⟨y, h3, h4, rfl⟩) hc
    · exact path_nc H hP h2 h4 hc
    · rcases h4 with rfl | rfl
      · exact (G.nc1 y _ (hg y h3.2.2) a h2).1 hc.symm
      · exact (G.nc1 c _ (hg c h3.2.2) a h2).2 hc.symm
    · rcases h2 with rfl | rfl
      · exact (G.nc1 x _ (hg x h1.2.2) c h4).1 hc
      · exact (G.nc1 a _ (hg a h1.2.2) c h4).2 hc
    · have gx := hg x h1.2.2
      have gy := hg y h3.2.2
      have ex := h1.g_ne G gx
      have ey := h3.g_ne G gy
      have ox := h1.1
      have oy := h3.1
      rcases lt_trichotomy x y with h | h | h
      · exact G.nc2 x y _ _ a c gx gy (by omega) ex ey h2 h4 hc
      · subst h; exact (hc.ne H).2.2.2.1 rfl
      · exact G.nc2 y x _ _ c a gy gx (by omega) ey ex h4 h2 hc.symm
  have hlt : ∀ a b, R a b → a < n ∧ b < n ∧ a ≠ b := by
    rintro a b (⟨rfl, h2⟩ | ⟨x, h1, h2, rfl⟩)
    · exact ⟨by omega, h2, by omega⟩
    · obtain ⟨g0, g2, g3, g4, _⟩ := hg x h1.2.2
      refine ⟨by omega, g3, ?_⟩
      rcases h2 with rfl | rfl
      · intro e; rw [← e] at g4
        rcases g4 with g4 | g4 <;> simp [H.self1, H.self2, H.self3] at g4
      · intro e; rw [← e] at g4
        rcases g4 with g4 | g4 <;> simp [H.self1, H.self2, H.self3] at g4
  obtain ⟨T, hT, hsub⟩ := hE o n (fun a b => R a b ∨ R b a) H (fun a b h => h.symm)
    (fun a b h => by
      rcases h with h | h
      · exact ⟨(hlt a b h).1, (hlt a b h).2.2⟩
      · exact ⟨(hlt b a h).2.1, (hlt b a h).2.2.symm⟩) (nc_sym H hRn)
  exact ⟨T, hT, fun i hi => hsub _ _ (Or.inl (Or.inl ⟨rfl, hi⟩)), fun x hx =>
    ⟨hsub _ _ (Or.inl (Or.inr ⟨x, hx, Or.inl rfl, rfl⟩)), hsub _ _ (Or.inl (Or.inr ⟨x, hx, Or.inr rfl, rfl⟩))⟩⟩

theorem isG_ncard (G : GFacts o n) (y : ℕ) : {m | IsG o n m y}.ncard ≤ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, d, e, hc, hd, he, h1, h2, h3⟩ := (Set.two_lt_ncard_iff
    (Set.finite_of_ncard_pos (by omega))).mp hcon
  have a1 := G.two c d y hc hd; have a2 := G.two d c y hd hc
  have a3 := G.two c e y hc he; have a4 := G.two e c y he hc
  have a5 := G.two d e y hd he; have a6 := G.two e d y he hd
  omega

theorem near_card (H : OM o) (N : ND o n) (hT : Tg o n T) (G : GFacts o n) (D y : ℕ) :
    {m | Near o n T D m y}.Finite ∧ {m | Near o n T D m y}.ncard ≤ 5 * (2 * D + 5) + 2 := by
  let Q : Set ℕ := {y} ∪ {q | Tri o n T q (y - 1) y} ∪ {q | Tri o n T q y (y + 1)}
  have f1 : {q | Tri o n T q (y - 1) y}.Finite := (Set.finite_Iio n).subset fun q h => (h.lt3 hT).1
  have f2 : {q | Tri o n T q y (y + 1)}.Finite := (Set.finite_Iio n).subset fun q h => (h.lt3 hT).1
  have fQ : Q.Finite := ((Set.finite_singleton y).union f1).union f2
  have cQ : Q.ncard ≤ 5 := by
    have u1 := Set.ncard_union_le ({y} ∪ {q | Tri o n T q (y - 1) y}) {q | Tri o n T q y (y + 1)}
    have u2 := Set.ncard_union_le {y} {q | Tri o n T q (y - 1) y}
    have u3 := apex_ncard H N hT (y - 1) y
    have u4 := apex_ncard H N hT y (y + 1)
    rw [Set.ncard_singleton] at u2
    simp only [Q]; omega
  let W : Set ℕ := {m | ∃ q ∈ Q, m ∈ Finset.Icc (q - (D + 2)) (q + (D + 2))}
  have cW : W.ncard ≤ (2 * D + 5) * Q.ncard :=
    cover_ncard fQ _ _ (fun q _ => by rw [Nat.card_Icc]; omega) fun w hw => hw
  have fW : W.Finite := by
    refine (fQ.biUnion (t := fun q => ((Finset.Icc (q - (D + 2)) (q + (D + 2)) : Finset ℕ) : Set ℕ))
      fun q _ => Finset.finite_toSet _).subset ?_
    rintro m ⟨q, hq, hm⟩
    exact Set.mem_biUnion hq (Finset.mem_coe.mpr hm)
  have fG : {m | IsG o n m y}.Finite := (Set.finite_Iio n).subset fun m h => by
    have := h.2.1; simp only [Set.mem_Iio]; omega
  have hsub : {m | Near o n T D m y} ⊆ W ∪ {m | IsG o n m y} := by
    rintro m (⟨q, h1, h2, h3⟩ | h)
    · refine Or.inl ⟨q, ?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rcases h3 with h3 | h3 | h3
      · exact Or.inl (Or.inl h3)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h3
    · exact Or.inr h
  refine ⟨(fW.union fG).subset hsub, ?_⟩
  have t1 := Set.ncard_le_ncard hsub (fW.union fG)
  have t2 := Set.ncard_union_le W {m | IsG o n m y}
  have t3 := isG_ncard G y
  have t4 : (2 * D + 5) * Q.ncard ≤ (2 * D + 5) * 5 := Nat.mul_le_mul_left _ cQ
  omega

end OMA.P156193

end

/-! ### Part: LFinal -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

/-- a candidate `x` whose blocker `m` has a nice neighbourhood and a nice small blocker `k` -/
def Okc (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (Light : ℕ → Prop) (g1 : ℕ → ℕ) (D x : ℕ) : Prop :=
  Cd o n x ∧ (∀ q, g1 x ≤ q + (D + 2) → q ≤ g1 x + (D + 2) → Nice o n T Light q) ∧
    Nice o n T Light (g1 (g1 x)) ∧ deg o n T (g1 (g1 x)) ≤ D

theorem okc_move (hTh : ThinStmt) {D r : ℕ}
    (hS : ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop)
      (Light : ℕ → Prop), OM o → ND o n → Tg o n T → PathIn n T → ∀ x m, 0 < x →
      (∀ q, m ≤ q + (D + 2) → q ≤ m + (D + 2) → Nice o n T Light q) → Tri o n T m (x - 1) x →
      (∀ k, Tri o n T m (m - 1) k → Tri o n T m (m + 1) k → k ≠ x → k + 1 ≠ x →
        IsG o n m k ∧ Nice o n T Light k ∧ deg o n T k ≤ D) →
      (∃ a b, a ≠ b ∧ Tri o n T (m - 1) m a ∧ Tri o n T (m - 1) m b) →
      ∃ y g, IsMove n o Light r y g ∧ Near o n T D m y)
    (H : OM o) (N : ND o n) (hP : PathNC o n) (G : GFacts o n) (hT : Tg o n T) (hp : PathIn n T)
    {g1 : ℕ → ℕ} (hg : ∀ x, Bk o n x → IsG o n x (g1 x))
    (hTg : ∀ x, Cd o n x → T (x - 1) (g1 x) ∧ T x (g1 x)) {x : ℕ} (hx : Okc o n T Light g1 D x) :
    ∃ y g, IsMove n o Light r y g ∧ Near o n T D (g1 x) y := by
  obtain ⟨hc, hw, hk, hd⟩ := hx
  have gx := hg x hc.2.2
  obtain ⟨t1, t2⟩ := hTg x hc
  have hm := hw (g1 x) (by omega) (by omega)
  have x0 := gx.1
  have hx1 : 0 < x - 1 := hc.2.1.1
  refine hS o n T Light H N hT hp x (g1 x) x0 hw ?_ ?_ ?_
  · -- the triangle `m, x-1, x` is empty
    have h1 : Tri o n T (x - 1) x (g1 x) :=
      ⟨hp.bwd hT x0 (by have := gx.2.1; omega), t2, t1, G.emp x _ gx⟩
    exact (h1.rot hT).rot hT
  · intro k k1 k2 k3 k4
    have e := hTh o n T H N hP hT hp x (g1 x) k gx (by omega) (hc.g_ne G gx) t1 t2 hm.bk k1 k2 k3 k4
    have : k = g1 (g1 x) := e.uniq H N (hg _ hm.bk)
    rw [this] at e ⊢
    exact ⟨e, hk, hd⟩
  · have hm0 := hm.reg.pos
    have hmn := hm.reg.lt
    obtain ⟨s1, s2⟩ := G.sides x (g1 x) (g1 x - 1) gx (by omega) (by omega)
    exact two_apexes H N hT (hp.bwd hT hm0 (by omega)) s1 s2

theorem odd_card (n : ℕ) : n / 2 ≤ ((Finset.range n).filter fun x => x % 2 = 1).card := by
  calc n / 2 = ((Finset.range (n / 2)).image fun i => 2 * i + 1).card := by
        rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
    _ ≤ _ := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩

/-- number of good candidates -/
theorem okc_card (H : OM o) (N : ND o n) (hT : Tg o n T) (G : GFacts o n)
    {g1 : ℕ → ℕ} (hg : ∀ x, Bk o n x → IsG o n x (g1 x)) (D : ℕ) :
    n / 2 ≤ ((Finset.range n).filter fun x => Okc o n T Light g1 D x).card +
      2 * ({x | 0 < x ∧ x + 1 < n ∧ ¬ Bk o n x}.ncard + 2) +
      (2 * D + 7) * {q | q < n ∧ ¬ Nice o n T Light q}.ncard + 2 * {q | q < n ∧ D < deg o n T q}.ncard := by
  set Sb := {x | 0 < x ∧ x + 1 < n ∧ ¬ Bk o n x} with hSb
  set NN := {q | q < n ∧ ¬ Nice o n T Light q} with hNN
  set HB := {q | q < n ∧ D < deg o n T q} with hHB
  have fNN : NN.Finite := (Set.finite_Iio n).subset fun q h => h.1
  have fHB : HB.Finite := (Set.finite_Iio n).subset fun q h => h.1
  have fSb : Sb.Finite := (Set.finite_Iio n).subset fun x hx => by
    have := hx.2.1; simp only [Set.mem_Iio]; omega
  -- `g1` is injective on candidates
  have inj : ∀ x y, Cd o n x → Cd o n y → g1 x = g1 y → x = y := by
    intro x y hx hy e
    have a1 := hg x hx.2.2; have a2 := hg y hy.2.2
    rw [← e] at a2
    have b1 := G.two x y _ a1 a2; have b2 := G.two y x _ a2 a1
    have o1 := hx.1; have o2 := hy.1
    omega
  let A1 : Set ℕ := {0, n - 1} ∪ Sb
  let A2 : Set ℕ := {x | x - 1 ∈ A1 ∧ 0 < x}
  let B1 : Set ℕ := {x | Cd o n x ∧ ∃ q ∈ NN, g1 x ∈ Finset.Icc (q - (D + 2)) (q + (D + 2))}
  let B2 : Set ℕ := {x | Cd o n x ∧ ∃ k ∈ NN, IsG o n (g1 x) k}
  let B3 : Set ℕ := {x | Cd o n x ∧ ∃ k ∈ HB, IsG o n (g1 x) k}
  have fA1 : A1.Finite := (Set.toFinite _).union fSb
  have cA1 : A1.ncard ≤ Sb.ncard + 2 := by
    have u := Set.ncard_union_le {0, n - 1} Sb
    have v := Set.ncard_insert_le 0 {n - 1}
    rw [Set.ncard_singleton] at v
    simp only [A1]; omega
  have cA2 : A2.ncard ≤ Sb.ncard + 2 := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun x => x - 1) (fun x h => h.1) ?_ fA1) cA1
    intro a ha b hb e
    have h1 : 0 < a := ha.2
    have h2 : 0 < b := hb.2
    simp only at e; omega
  -- fibres through `g1`
  have fib : ∀ (W : Set ℕ), W.Finite → {x | Cd o n x ∧ g1 x ∈ W}.ncard ≤ W.ncard := fun W hW =>
    Set.ncard_le_ncard_of_injOn g1 (fun x h => h.2) (fun a ha b hb e => inj a b ha.1 hb.1 e) hW
  have cB1 : B1.ncard ≤ (2 * D + 5) * NN.ncard := by
    let W : Set ℕ := {m | ∃ q ∈ NN, m ∈ Finset.Icc (q - (D + 2)) (q + (D + 2))}
    have cW : W.ncard ≤ (2 * D + 5) * NN.ncard :=
      cover_ncard fNN _ _ (fun q _ => by rw [Nat.card_Icc]; omega) fun w hw => hw
    have fW : W.Finite := by
      refine (fNN.biUnion (t := fun q => ((Finset.Icc (q - (D + 2)) (q + (D + 2)) : Finset ℕ) : Set ℕ))
        fun q _ => Finset.finite_toSet _).subset ?_
      rintro m ⟨q, hq, hm⟩
      exact Set.mem_biUnion hq (Finset.mem_coe.mpr hm)
    exact le_trans (fib W fW) cW
  have two_step : ∀ (V : Set ℕ), V.Finite → {x | Cd o n x ∧ ∃ k ∈ V, IsG o n (g1 x) k}.ncard ≤ 2 * V.ncard := by
    intro V hV
    let W : Set ℕ := {m | ∃ k ∈ V, IsG o n m k}
    have fIk : ∀ k, {m | IsG o n m k}.Finite := fun k => (Set.finite_Iio n).subset fun m h => by
      have := h.2.1; simp only [Set.mem_Iio]; omega
    have fW : W.Finite := (Set.finite_Iio n).subset (by
      rintro m ⟨k, _, h⟩; have := h.2.1; simp only [Set.mem_Iio]; omega)
    have cW : W.ncard ≤ 2 * V.ncard :=
      cover_ncard hV (fun k => (fIk k).toFinset) 2 (fun k _ => by
        rw [← Set.ncard_eq_toFinset_card _ (fIk k)]; exact isG_ncard G k)
        (by rintro m ⟨k, hk, h⟩; exact ⟨k, hk, (fIk k).mem_toFinset.mpr h⟩)
    exact le_trans (fib W fW) cW
  have cB2 : B2.ncard ≤ 2 * NN.ncard := two_step NN fNN
  have cB3 : B3.ncard ≤ 2 * HB.ncard := two_step HB fHB
  -- covering of the odd vertices
  have hodd := odd_card n
  have hcov : (((Finset.range n).filter fun x => x % 2 = 1 : Finset ℕ) : Set ℕ) ⊆
      ((((((Finset.range n).filter fun x => Okc o n T Light g1 D x : Finset ℕ) : Set ℕ) ∪ A1) ∪ A2) ∪ B1) ∪ B2 ∪ B3 := by
    intro x hx
    obtain ⟨hxn, hxo⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    rw [Finset.mem_range] at hxn
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hcon
    have bk_of : ∀ y, y < n → y ∉ A1 → Bk o n y := by
      intro y hy hy'
      simp only [A1, Set.mem_union, not_or, Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
      by_contra hb; exact hy'.2 ⟨by omega, by omega, hb⟩
    have b1 := bk_of x hxn c1
    have b2 := bk_of (x - 1) (by omega) fun h => c2 ⟨h, by omega⟩
    have hc : Cd o n x := ⟨hxo, b2, b1⟩
    have gm := (hg x b1).2.2.1
    refine c0 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxn, hc, ?_, ?_, ?_⟩))
    · intro q h1 h2
      by_contra hq
      by_cases hqn : q < n
      · exact c3 ⟨hc, q, ⟨hqn, hq⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · refine c3 ⟨hc, n - 1, ⟨by omega, fun hn => ?_⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have := hn.reg.lt; omega
    · have hbm : Bk o n (g1 x) := by
        by_contra hb
        exact c3 ⟨hc, g1 x, ⟨gm, fun hn => hb hn.bk⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      by_contra hq
      exact c4 ⟨hc, g1 (g1 x), ⟨(hg _ hbm).2.2.1, hq⟩, hg _ hbm⟩
    · have hbm : Bk o n (g1 x) := by
        by_contra hb
        exact c3 ⟨hc, g1 x, ⟨gm, fun hn => hb hn.bk⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      by_contra hq
      exact c5 ⟨hc, g1 (g1 x), ⟨(hg _ hbm).2.2.1, by omega⟩, hg _ hbm⟩
  have fA2 : A2.Finite := (fA1.image fun x => x + 1).subset fun x hx =>
    ⟨x - 1, hx.1, by have := hx.2; simp only; omega⟩
  have cdf : ∀ (Q : ℕ → Prop), {x | Cd o n x ∧ Q x}.Finite := fun Q => (Set.finite_Iio n).subset fun x hx => by
    have := hx.1.2.2.2.1; simp only [Set.mem_Iio]; omega
  have fall := ((((((Finset.finite_toSet ((Finset.range n).filter fun x => Okc o n T Light g1 D x)).union
    fA1).union fA2).union (cdf _ : B1.Finite)).union (cdf _ : B2.Finite)).union (cdf _ : B3.Finite))
  have t := Set.ncard_le_ncard hcov fall
  rw [Set.ncard_coe_finset] at t
  have u1 := Set.ncard_union_le ((((((Finset.range n).filter fun x => Okc o n T Light g1 D x : Finset ℕ) : Set ℕ) ∪ A1) ∪ A2) ∪ B1 ∪ B2) B3
  have u2 := Set.ncard_union_le (((((Finset.range n).filter fun x => Okc o n T Light g1 D x : Finset ℕ) : Set ℕ) ∪ A1) ∪ A2 ∪ B1) B2
  have u3 := Set.ncard_union_le ((((Finset.range n).filter fun x => Okc o n T Light g1 D x : Finset ℕ) : Set ℕ) ∪ A1 ∪ A2) B1
  have u4 := Set.ncard_union_le (((Finset.range n).filter fun x => Okc o n T Light g1 D x : Finset ℕ) ∪ A1 : Set ℕ) A2
  have u5 := Set.ncard_union_le (((Finset.range n).filter fun x => Okc o n T Light g1 D x : Finset ℕ) : Set ℕ) A1
  rw [Set.ncard_coe_finset] at u5
  have e7 : (2 * D + 7) * NN.ncard = (2 * D + 5) * NN.ncard + 2 * NN.ncard := by ring
  omega

end OMA.P156193

end

/-! ### Part: LocalAsm -/

section

namespace OMA.P156193
open Classical

theorem local_assemble (hR : RearrStmt) (hE : ExtendStmt) (hC : CountStmt) (hG : GStmt)
    (hTh : ThinStmt) (hS : SurgStmt) : LocalStmt := by
  obtain ⟨re, hre⟩ := ear_case hR
  obtain ⟨rs, hrs⟩ := hS 240 (by norm_num)
  refine ⟨1 / 1000000, 1 / 1000000, max re rs, 5 * (2 * 240 + 5) + 2, 100000, by norm_num, by norm_num, ?_⟩
  intro n X Y Light hn hX N hP hL
  have H := det_OM X Y
  have G := hG _ n H N hP
  set o := det X Y with ho
  set Hv := {i | i + 1 < n ∧ ¬ Light i} with hHv
  set Sb := {x | 0 < x ∧ x + 1 < n ∧ ¬ Bk o n x} with hSb
  have fHv : Hv.Finite := (Set.finite_Iio n).subset fun x hx => by
    have := hx.1; simp only [Set.mem_Iio]; omega
  have hvn : 1000000 * Hv.ncard ≤ n := by
    have : (1000000 : ℝ) * Hv.ncard ≤ n := by linarith
    exact_mod_cast this
  have final : ∀ S : Finset ℕ, n ≤ 1000000 * S.card → (1 / 1000000 : ℝ) * n ≤ (S.card : ℝ) := by
    intro S h
    have : (n : ℝ) ≤ 1000000 * S.card := by exact_mod_cast h
    linarith
  by_cases hρ : n ≤ 100000 * Sb.ncard
  · -- many removable vertices
    let S : Finset ℕ := (Finset.range n).filter fun x =>
      0 < x ∧ x + 1 < n ∧ ¬ Bk o n x ∧ Light (x - 1) ∧ Light x
    have hmem : ∀ x ∈ S, 0 < x ∧ x + 1 < n ∧ ¬ Bk o n x ∧ Light (x - 1) ∧ Light x := fun x hx =>
      (Finset.mem_filter.mp hx).2
    have hmv : ∀ x ∈ S, ∃ g, IsMove n o Light re x g := fun x hx => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hmem x hx
      exact hre o n Light H hP G x a1 a2 a3 a4 a5
    choose! g hg using hmv
    refine ⟨S, fun x => x, g, final S ?_, fun s hs => (hg s hs).mono (le_max_left _ _), ?_⟩
    · have hcov : Sb ⊆ ((S : Set ℕ) ∪ Hv) ∪ {x | x - 1 ∈ Hv ∧ 0 < x} := by
        rintro x ⟨a1, a2, a3⟩
        by_cases l1 : Light x
        · by_cases l2 : Light (x - 1)
          · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), a1, a2, a3, l2, l1⟩)))
          · exact Or.inr ⟨⟨by omega, l2⟩, a1⟩
        · exact Or.inl (Or.inr ⟨a2, l1⟩)
      have f2 : {x | x - 1 ∈ Hv ∧ 0 < x}.Finite := (fHv.image fun x => x + 1).subset fun x hx =>
        ⟨x - 1, hx.1, by have := hx.2; simp only; omega⟩
      have c2 : {x | x - 1 ∈ Hv ∧ 0 < x}.ncard ≤ Hv.ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun x => x - 1) (fun x h => h.1) ?_ fHv
        intro a ha b hb e
        have h1 : 0 < a := ha.2
        have h2 : 0 < b := hb.2
        simp only at e; omega
      have t := Set.ncard_le_ncard hcov (((Finset.finite_toSet S).union fHv).union f2)
      have u1 := Set.ncard_union_le ((S : Set ℕ) ∪ Hv) {x | x - 1 ∈ Hv ∧ 0 < x}
      have u2 := Set.ncard_union_le (S : Set ℕ) Hv
      rw [Set.ncard_coe_finset] at u2
      omega
    · intro s hs
      have : {s' | s' ∈ S ∧ s' = s ∧ ∀ i, i + 1 < n → g s' i = g s i} ⊆ {s} := fun s' h => h.2.1
      have t := Set.ncard_le_ncard this (Set.finite_singleton s)
      rw [Set.ncard_singleton] at t
      simp only
      omega
  · -- few removable vertices
    have hex : ∀ x, Bk o n x → ∃ g, IsG o n x g := G.ex
    choose! g1 hg1 using hex
    obtain ⟨T, hT, hp, hTg⟩ := T_exists hE H hP G g1 hg1
    obtain ⟨hc1, hc2⟩ := hC X Y n T (by omega) hX N hT hp
    have k1 : {q | q < n ∧ ¬ Nice o n T Light q}.ncard ≤ 9 * Sb.ncard + 12 + 4 * Hv.ncard :=
      nonnice_card (Light := Light) H N hT hc2
    have k2 := hub_card H hT 240 hc1
    have k3 : n / 2 ≤ ((Finset.range n).filter fun x => Okc o n T Light g1 240 x).card +
        2 * (Sb.ncard + 2) + (2 * 240 + 7) * {q | q < n ∧ ¬ Nice o n T Light q}.ncard +
        2 * {q | q < n ∧ 240 < deg o n T q}.ncard := okc_card (Light := Light) H N hT G hg1 240
    set S : Finset ℕ := (Finset.range n).filter fun x => Okc o n T Light g1 240 x with hSdef
    have hmem : ∀ x ∈ S, Okc o n T Light g1 240 x := fun x hx => (Finset.mem_filter.mp hx).2
    have hmv : ∀ x ∈ S, ∃ y g, IsMove n o Light rs y g ∧ Near o n T 240 (g1 x) y := fun x hx =>
      okc_move hTh hrs H N hP G hT hp hg1 hTg (hmem x hx)
    choose! y g hyg using hmv
    refine ⟨S, y, g, final S ?_, fun s hs => (hyg s hs).1.mono (le_max_right _ _), ?_⟩
    · omega
    · intro s hs
      obtain ⟨n1, n2⟩ := near_card H N hT G 240 (y s)
      refine le_trans ?_ n2
      refine Set.ncard_le_ncard_of_injOn g1 ?_ ?_ n1
      · rintro s' ⟨h1, h2, _⟩
        have := (hyg s' h1).2
        rw [h2] at this; exact this
      · rintro a ⟨ha, _⟩ b ⟨hb, _⟩ e
        have ca := (hmem a ha).1; have cb := (hmem b hb).1
        have a1 := hg1 a ca.2.2; have a2 := hg1 b cb.2.2
        rw [← e] at a2
        have b1 := G.two a b _ a1 a2; have b2 := G.two b a _ a2 a1
        have o1 := ca.1; have o2 := cb.1
        omega

end OMA.P156193

end

/-! ### Part: SMove -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

/-- the 2-opt part of `RearrStmt` for fixed data -/
def GSpart (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (Light : ℕ → Prop) (r : ℕ) : Prop :=
  ∀ x l1 u1 l2 u2, l1 < u1 → u1 ≤ l2 → l2 < u2 → u2 < n →
      ((u1 = l1 + 2 ∧ u2 = l2 + 1 ∧ x = l1 + 1) ∨ (u1 = l1 + 1 ∧ u2 = l2 + 2 ∧ x = l2 + 1)) →
      T l1 l2 → T u1 u2 → (∀ i, l1 ≤ i → i < u1 → Light i) → (∀ i, l2 ≤ i → i < u2 → Light i) →
      ∃ g, IsMove n o Light r x g

/-- the double bridge part of `RearrStmt` for fixed data -/
def BSpart (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (Light : ℕ → Prop) (D r : ℕ) : Prop :=
  ∀ x l1 u1 l2 u2 l3 u3 l4 u4, u1 ≤ l2 → u2 ≤ l3 → u3 ≤ l4 → u4 < n →
      ((u1 = l1 + 2 ∧ u2 = l2 + 1 ∧ u3 = l3 + 1 ∧ u4 = l4 + 1 ∧ x = l1 + 1) ∨
       (u1 = l1 + 1 ∧ u2 = l2 + 2 ∧ u3 = l3 + 1 ∧ u4 = l4 + 1 ∧ x = l2 + 1) ∨
       (u1 = l1 + 1 ∧ u2 = l2 + 1 ∧ u3 = l3 + 2 ∧ u4 = l4 + 1 ∧ x = l3 + 1) ∨
       (u1 = l1 + 1 ∧ u2 = l2 + 1 ∧ u3 = l3 + 1 ∧ u4 = l4 + 2 ∧ x = l4 + 1)) →
      T l1 u3 → T l4 u2 → T l3 u1 → T l2 u4 →
      (∀ i, l1 ≤ i → i < u1 → Light i) → (∀ i, l2 ≤ i → i < u2 → Light i) →
      (∀ i, l3 ≤ i → i < u3 → Light i) → (∀ i, l4 ≤ i → i < u4 → Light i) →
      (l2 ≤ l1 + D ∨ l3 ≤ l2 + D ∨ l4 ≤ l3 + D) →
      ∃ g, IsMove n o Light r x g

theorem rearr_parts (hR : RearrStmt) (D : ℕ) : ∃ r : ℕ, ∀ (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ)
    (T : ℕ → ℕ → Prop) (Light : ℕ → Prop), Tg o n T → PathIn n T →
    GSpart o n T Light r ∧ BSpart o n T Light D r := by
  obtain ⟨r, hr⟩ := hR D
  refine ⟨r, fun o n T Light hT hp => ?_⟩
  obtain ⟨_, h2, h3⟩ := hr n o T Light (fun a b h => hT.symm h) hp (fun a b c d h1 h2 => hT.nc h1 h2)
  exact ⟨h2, h3⟩

/-- move at a fat block in good orientation -/
theorem gs_move {r : ℕ} (hT : Tg o n T) (hG : GSpart o n T Light r) {q s t : ℕ}
    (hq : Nice o n T Light q) (hst : s < t) (hin : ∀ i, s ≤ i → i < t → Tri o n T q i (i + 1))
    (hav : t + 1 < q ∨ q + 1 < s) (h1 : Tri o n T q (q - 1) s) (h2 : Tri o n T q (q + 1) t) :
    ∃ x g, IsMove n o Light r x g ∧ (x = q ∨ (s < x ∧ x ≤ t)) := by
  have q0 := hq.reg.pos
  have qn := hq.reg.lt
  have tn := (h2.lt3 hT).2.2
  have la : Light (q - 1) := hq.light _ _ (q - 1) h1 (by omega) (by omega)
  have lb : Light q := hq.light _ _ q h2 (by omega) (by omega)
  have ls : ∀ i, s ≤ i → i < t → Light i := fun i a b => hq.light _ _ i (hin i a b) (by omega) (by omega)
  have T1 := h1.2.1
  have T2 := h2.2.1
  by_cases e : t = s + 1
  · subst e
    rcases hav with h | h
    · obtain ⟨g, hg⟩ := hG q s (s + 1) (q - 1) (q + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hT.symm T1) (hT.symm T2) (fun i a b => ls i (by omega) (by omega))
        (fun i a b => by rcases (by omega : i = q - 1 ∨ i = q) with rfl | rfl <;> assumption)
      exact ⟨q, g, hg, Or.inl rfl⟩
    · obtain ⟨g, hg⟩ := hG q (q - 1) (q + 1) s (s + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        T1 T2 (fun i a b => by rcases (by omega : i = q - 1 ∨ i = q) with rfl | rfl <;> assumption)
        (fun i a b => ls i (by omega) (by omega))
      exact ⟨q, g, hg, Or.inl rfl⟩
  · have T3 : T q (s + 2) := (hin (s + 1) (by omega) (by omega)).2.2.1
    rcases hav with h | h
    · obtain ⟨g, hg⟩ := hG (s + 1) s (s + 2) (q - 1) q (by omega) (by omega) (by omega) (by omega) (by omega)
        (hT.symm T1) (hT.symm T3) (fun i a b => ls i (by omega) (by omega))
        (fun i a b => by rcases (by omega : i = q - 1) with rfl; assumption)
      exact ⟨s + 1, g, hg, Or.inr ⟨by omega, by omega⟩⟩
    · obtain ⟨g, hg⟩ := hG (s + 1) (q - 1) q s (s + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        T1 T3 (fun i a b => by rcases (by omega : i = q - 1) with rfl; assumption)
        (fun i a b => ls i (by omega) (by omega))
      exact ⟨s + 1, g, hg, Or.inr ⟨by omega, by omega⟩⟩

/-- bad switch at the path edges `i` and `j` -/
def BS (T : ℕ → ℕ → Prop) (i j : ℕ) : Prop := T i (j + 1) ∧ T (i + 1) j

/-- the ear created by a bad switch at `i, j` -/
def Ear (T : ℕ → ℕ → Prop) (i j x : ℕ) : Prop :=
  (x = i ∧ 0 < i ∧ T (i - 1) (j + 1)) ∨ (x = j ∧ 0 < j ∧ T (j - 1) (i + 1)) ∨
  (x = i + 1 ∧ T (i + 2) j) ∨ (x = j + 1 ∧ T (j + 2) i)

/-- the deleted vertex is not an end of another cut -/
def Free (i j k l x : ℕ) : Prop :=
  ((x = i ∨ x = j) → k + 1 ≠ x ∧ l + 1 ≠ x ∧ i + 1 ≠ x ∧ j + 1 ≠ x) ∧
  ((x = i + 1 ∨ x = j + 1) → k ≠ x ∧ l ≠ x ∧ i ≠ x ∧ j ≠ x)

def Cl (D i j k l : ℕ) : Prop :=
  (i ≤ k + (D - 1) ∧ k ≤ i + (D - 1)) ∨ (i ≤ l + (D - 1) ∧ l ≤ i + (D - 1)) ∨
  (j ≤ k + (D - 1) ∧ k ≤ j + (D - 1)) ∨ (j ≤ l + (D - 1) ∧ l ≤ j + (D - 1))

theorem dbl_aux {D r : ℕ} (hT : Tg o n T) (hB : BSpart o n T Light D r) {i j k l x : ℕ}
    (hij : i < j) (hkl : k < l) (h1 : BS T i j) (h2 : BS T k l)
    (hint : (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)) (he : Ear T i j x)
    (hf : Free i j k l x)
    (hxn : x + 1 < n) (li : Light i) (lj : Light j) (lk : Light k) (ll : Light l) (lx : Light x)
    (lx' : Light (x - 1)) (hnear : Cl D i j k l) (hD : 1 ≤ D) :
    ∃ g, IsMove n o Light r x g := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  obtain ⟨hc1, hc2⟩ := hf
  unfold Cl at hnear
  have a1' := hT.symm a1; have a2' := hT.symm a2; have b1' := hT.symm b1; have b2' := hT.symm b2
  have hln : l + 1 < n := hT.rt b1
  have hjn : j + 1 < n := hT.rt a1
  have lone : ∀ e, Light e → ∀ y, e ≤ y → y < e + 1 → Light y := fun e he y h3 h4 => by
    rwa [show y = e by omega]
  have ltwo : ∀ e, Light e → Light (e + 1) → ∀ y, e ≤ y → y < e + 2 → Light y := fun e h5 h6 y h3 h4 => by
    rcases (by omega : y = e ∨ y = e + 1) with rfl | rfl <;> assumption
  rcases he with ⟨rfl, p, e1⟩ | ⟨rfl, p, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩
  · have := hc1 (Or.inl rfl)
    have q1 : x - 1 + 1 = x := by omega
    have lw := ltwo (x - 1) lx' (by rwa [q1])
    have e1' := hT.symm e1
    rcases hint with h | h
    · exact hB x (x - 1) (x + 1) k (k + 1) j (j + 1) l (l + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) e1 b2' a2' b1 (fun y h3 h4 => lw y h3 (by omega)) (lone k lk) (lone j lj) (lone l ll) (by omega)
    · exact hB x k (k + 1) (x - 1) (x + 1) l (l + 1) j (j + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) b1 a2' b2' e1 (lone k lk) (fun y h3 h4 => lw y h3 (by omega)) (lone l ll) (lone j lj) (by omega)
  · have := hc1 (Or.inr rfl)
    have q1 : x - 1 + 1 = x := by omega
    have lw := ltwo (x - 1) lx' (by rwa [q1])
    rcases hint with h | h
    · exact hB x i (i + 1) k (k + 1) (x - 1) (x + 1) l (l + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) a1 b2' e1 b1 (lone i li) (lone k lk) (fun y h3 h4 => lw y h3 (by omega)) (lone l ll) (by omega)
    · exact hB x k (k + 1) i (i + 1) l (l + 1) (x - 1) (x + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) b1 e1 b2' a1 (lone k lk) (lone i li) (lone l ll) (fun y h3 h4 => lw y h3 (by omega)) (by omega)
  · have := hc2 (Or.inl rfl)
    have lw := ltwo i li lx
    have e1' := hT.symm e1
    rcases hint with h | h
    · exact hB (i + 1) i (i + 2) k (k + 1) j (j + 1) l (l + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) a1 b2' e1' b1 lw (lone k lk) (lone j lj) (lone l ll) (by omega)
    · exact hB (i + 1) k (k + 1) i (i + 2) l (l + 1) j (j + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) b1 e1' b2' a1 (lone k lk) lw (lone l ll) (lone j lj) (by omega)
  · have := hc2 (Or.inr rfl)
    have lw := ltwo j lj lx
    have e1' := hT.symm e1
    rcases hint with h | h
    · exact hB (j + 1) i (i + 1) k (k + 1) j (j + 2) l (l + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) e1' b2' a2' b1 (lone i li) (lone k lk) lw (lone l ll) (by omega)
    · exact hB (j + 1) k (k + 1) i (i + 1) l (l + 1) j (j + 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) b1 a2' b2' e1' (lone k lk) (lone i li) (lone l ll) lw (by omega)

theorem BS.sw (hT : Tg o n T) {i j : ℕ} (h : BS T i j) : BS T j i := ⟨hT.symm h.2, hT.symm h.1⟩
theorem Ear.sw {i j x : ℕ} (h : Ear T i j x) : Ear T j i x := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- the pairs `{i,j}` and `{k,l}` interlace -/
def Lace (i j k l : ℕ) : Prop :=
  (min i j < min k l ∧ min k l < max i j ∧ max i j < max k l) ∨
  (min k l < min i j ∧ min i j < max k l ∧ max k l < max i j)

theorem Cl.sw1 {D i j k l : ℕ} (h : Cl D i j k l) : Cl D j i k l := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
theorem Cl.sw2 {D i j k l : ℕ} (h : Cl D i j k l) : Cl D i j l k := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
theorem Free.sw1 {i j k l x : ℕ} (h : Free i j k l x) : Free j i k l x :=
  ⟨fun e => by have := h.1 e.symm; exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩,
   fun e => by have := h.2 e.symm; exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩⟩
theorem Free.sw2 {i j k l x : ℕ} (h : Free i j k l x) : Free i j l k x :=
  ⟨fun e => by have := h.1 e; exact ⟨this.2.1, this.1, this.2.2⟩,
   fun e => by have := h.2 e; exact ⟨this.2.1, this.1, this.2.2⟩⟩

/-- two interlacing bad switches together with an ear give a move -/
theorem dbl_move {D r : ℕ} (hT : Tg o n T) (hB : BSpart o n T Light D r) {i j k l x : ℕ}
    (h1 : BS T i j) (h2 : BS T k l) (hij : i ≠ j) (hkl : k ≠ l) (hint : Lace i j k l) (he : Ear T i j x)
    (hf : Free i j k l x)
    (hxn : x + 1 < n) (li : Light i) (lj : Light j) (lk : Light k) (ll : Light l) (lx : Light x)
    (lx' : Light (x - 1)) (hnear : Cl D i j k l) (hD : 1 ≤ D) :
    ∃ g, IsMove n o Light r x g := by
  unfold Lace at hint
  rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hkl with b | b
  · rw [min_eq_left a.le, max_eq_right a.le, min_eq_left b.le, max_eq_right b.le] at hint
    exact dbl_aux hT hB a b h1 h2 hint he hf hxn li lj lk ll lx lx' hnear hD
  · rw [min_eq_left a.le, max_eq_right a.le, min_eq_right b.le, max_eq_left b.le] at hint
    exact dbl_aux hT hB a b h1 (h2.sw hT) hint he hf.sw2 hxn li lj ll lk lx lx' hnear.sw2 hD
  · rw [min_eq_right a.le, max_eq_left a.le, min_eq_left b.le, max_eq_right b.le] at hint
    exact dbl_aux hT hB a b (h1.sw hT) h2 hint he.sw hf.sw1 hxn lj li lk ll lx lx' hnear.sw1 hD
  · rw [min_eq_right a.le, max_eq_left a.le, min_eq_right b.le, max_eq_left b.le] at hint
    exact dbl_aux hT hB a b (h1.sw hT) (h2.sw hT) hint he.sw hf.sw1.sw2 hxn lj li ll lk lx lx'
      hnear.sw1.sw2 hD

end OMA.P156193

end

/-! ### Part: SBlock -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

/-- `BlockStmt` for fixed data -/
def BlP (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) : Prop :=
  ∀ q, Reg o n T q → ∀ u, T q u → u + 1 ≠ q → q + 1 ≠ u → ∃ s t, s ≤ u ∧ u ≤ t ∧ Blo o n T q s t

/-- no fat block in good orientation at `q` -/
def NG (o : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (q : ℕ) : Prop :=
  ∀ s t, s < t → Blo o n T q s t → ¬ (Tri o n T q (q - 1) s ∧ Tri o n T q (q + 1) t)

theorem no3 (H : OM o) (N : ND o n) (hT : Tg o n T) {a b c d e : ℕ}
    (h1 : Tri o n T a b c) (h2 : Tri o n T a b d) (h3 : Tri o n T a b e) (n1 : c ≠ d) (n2 : c ≠ e)
    (n3 : d ≠ e) : False := by
  rcases apex_two H N hT h1 h2 h3 with h | h | h
  · exact n1 h
  · exact n2 h
  · exact n3 h

theorem NG.bad {q s t : ℕ} (h : NG o n T q) (hb : Blo o n T q s t) :
    Tri o n T q (q - 1) t ∧ Tri o n T q (q + 1) s := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  rcases h4 with h4 | h4
  · exact h4
  · rcases Nat.lt_or_ge s t with h5 | h5
    · exact (h s t h5 ⟨h1, h2, h3, Or.inr h4⟩ h4).elim
    · have : s = t := by omega
      subst this; exact h4

/-- the block reaches down past `u` when `u-1,u` is seen from `q` -/
theorem Blo.lo (H : OM o) (N : ND o n) (hT : Tg o n T) {q s t u : ℕ} (hq : Reg o n T q)
    (hb : Blo o n T q s t) (h1 : s ≤ u) (h2 : u ≤ t) (h0 : 0 < u) (h : Tri o n T q (u - 1) u) : s < u := by
  by_contra hcon
  have hs : s = u := by omega
  subst hs
  obtain ⟨_, b2, b3, b4⟩ := hb
  have hq0 := hq.pos
  have ho := hq.one _ _ h
  unfold One at ho
  have a1 := h.sw H hT
  rcases Nat.lt_or_ge s t with h5 | h5
  · have a2 := b2 s le_rfl h5
    rcases b4 with ⟨_, b4⟩ | ⟨b4, _⟩
    · exact no3 H N hT a1 a2 (b4.sw H hT) (by omega) (by omega) (by omega)
    · exact no3 H N hT a1 a2 (b4.sw H hT) (by omega) (by omega) (by omega)
  · have : s = t := by omega
    subst this
    rcases b4 with ⟨b4, b5⟩ | ⟨b4, b5⟩ <;>
      exact no3 H N hT a1 (b4.sw H hT) (b5.sw H hT) (by omega) (by omega) (by omega)

theorem Blo.hi (H : OM o) (N : ND o n) (hT : Tg o n T) {q s t u : ℕ} (hq : Reg o n T q)
    (hb : Blo o n T q s t) (h1 : s ≤ u) (h2 : u ≤ t) (h : Tri o n T q u (u + 1)) : u < t := by
  by_contra hcon
  have hs : t = u := by omega
  subst hs
  obtain ⟨_, b2, b3, b4⟩ := hb
  have hq0 := hq.pos
  have ho := hq.one _ _ h
  unfold One at ho
  rcases Nat.lt_or_ge s t with h5 | h5
  · have a2 := b2 (t - 1) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at a2
    rcases b4 with ⟨b4, _⟩ | ⟨_, b4⟩
    · exact no3 H N hT h (a2.sw H hT) (b4.sw H hT) (by omega) (by omega) (by omega)
    · exact no3 H N hT h (a2.sw H hT) (b4.sw H hT) (by omega) (by omega) (by omega)
  · have : s = t := by omega
    subst this
    rcases b4 with ⟨b4, b5⟩ | ⟨b4, b5⟩ <;>
      exact no3 H N hT h (b4.sw H hT) (b5.sw H hT) (by omega) (by omega) (by omega)

/-- in bad orientation only the bottom of a block is attached to `q+1` -/
theorem Blo.bot (H : OM o) (N : ND o n) (hT : Tg o n T) {q s t u : ℕ} (hq0 : 0 < q) (hng : NG o n T q)
    (hb : Blo o n T q s t) (h1 : s ≤ u) (h2 : u ≤ t) (h : Tri o n T q (q + 1) u) : u = s := by
  by_contra hcon
  have hbad := hng.bad hb
  obtain ⟨_, b2, b3, _⟩ := hb
  have a2 := b2 (u - 1) (by omega) (by omega)
  rw [show u - 1 + 1 = u by omega] at a2
  rcases Nat.lt_or_ge u t with h5 | h5
  · exact no3 H N hT (h.sw H hT) (a2.sw H hT) (b2 u h1 h5) (by omega) (by omega) (by omega)
  · have : u = t := by omega
    subst this
    exact no3 H N hT (h.sw H hT) (a2.sw H hT) (hbad.1.sw H hT) (by omega) (by omega) (by omega)

theorem Blo.top (H : OM o) (N : ND o n) (hT : Tg o n T) {q s t u : ℕ} (hq0 : 0 < q) (hng : NG o n T q)
    (hb : Blo o n T q s t) (h1 : s ≤ u) (h2 : u ≤ t) (h : Tri o n T q (q - 1) u) : u = t := by
  by_contra hcon
  have hbad := hng.bad hb
  obtain ⟨_, b2, b3, _⟩ := hb
  have a2 := b2 u h1 (by omega)
  rcases Nat.lt_or_ge s u with h5 | h5
  · have a3 := b2 (u - 1) (by omega) (by omega)
    rw [show u - 1 + 1 = u by omega] at a3
    exact no3 H N hT (h.sw H hT) a2 (a3.sw H hT) (by omega) (by omega) (by omega)
  · have : u = s := by omega
    subst this
    exact no3 H N hT (h.sw H hT) a2 (hbad.2.sw H hT) (by omega) (by omega) (by omega)

theorem Blo.T_mem (hT : Tg o n T) {q s t u : ℕ} (hb : Blo o n T q s t) (h1 : s ≤ u) (h2 : u ≤ t) : T q u := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  rcases Nat.lt_or_ge u t with h | h
  · exact (b2 u h1 h).1
  · have : u = t := by omega
    subst this
    rcases b4 with ⟨b4, _⟩ | ⟨_, b4⟩ <;> exact b4.2.2.1

/-- LEMMA Q: no short chords in a nice region without good fat blocks -/
theorem no_short (H : OM o) (N : ND o n) (hT : Tg o n T) (hBl : BlP o n T) {lo hi : ℕ}
    (hreg : ∀ q, lo ≤ q → q ≤ hi → Reg o n T q) (hng : ∀ q, lo ≤ q → q ≤ hi → NG o n T q) :
    ∀ d a b, b = a + d → 2 ≤ d → lo ≤ a → b ≤ hi → ¬ T a b := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hb hd ha hbh hab
    have rb := hreg b (by omega) hbh
    obtain ⟨s, t, h1, h2, h3⟩ := hBl b rb a (hT.symm hab) (by omega) (by omega)
    have hbad := (hng b (by omega) hbh).bad h3
    have ht : t + 1 < b := by have := h3.2.2.1; omega
    have ho := rb.one _ _ hbad.1
    unfold One at ho
    refine ih (b - 1 - t) (by omega) t (b - 1) (by omega) (by omega) (by omega) (by omega) ?_
    exact hT.symm hbad.1.2.1

/-- the length of a block is at most the number of triangles -/
theorem Blo.len (H : OM o) (hT : Tg o n T) {q s t : ℕ} (hb : Blo o n T q s t) : t ≤ s + deg o n T q := by
  have fP : {p : ℕ × ℕ | p.1 < p.2 ∧ Tri o n T q p.1 p.2}.Finite :=
    (Finset.finite_toSet (Finset.range n ×ˢ Finset.range n)).subset fun p hp => by
      have := hp.2.lt3 hT
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]; exact this.2
  have h1 : ((Finset.Ico s t : Finset ℕ) : Set ℕ).ncard ≤ deg o n T q := by
    unfold deg
    refine Set.ncard_le_ncard_of_injOn (fun i => (i, i + 1)) ?_ ?_ fP
    · intro i hi
      obtain ⟨a, b⟩ := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
      exact ⟨Nat.lt_succ_self i, hb.2.1 i a b⟩
    · intro i _ j _ e
      simpa using e
  rw [Set.ncard_coe_finset, Nat.card_Ico] at h1
  omega

end OMA.P156193

end

/-! ### Part: SEar -/

section

namespace OMA.P156193
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

/-- the ear at the new edge `m-1, t` -/
theorem ear_Z (H : OM o) (N : ND o n) (hT : Tg o n T) (hBl : BlP o n T) {m t a : ℕ} (hm : 1 < m)
    (hq : Nice o n T Light (m - 1)) (hng : NG o n T (m - 1)) (h : Tri o n T m (m - 1) t)
    (h' : Tri o n T m (m - 1) a) (ha : a ≠ t) (f1 : t + 1 ≠ m - 1) (f2 : m ≠ t) :
    ∃ x, ((x = m - 1 ∧ T (m - 2) t) ∨ (x = t ∧ T (m - 1) (t + 1) ∧ t + 1 ≠ a)) ∧ Light x ∧
      (x = m - 1 → Light (m - 2)) := by
  have q0 := hq.reg.pos
  have em : m - 1 + 1 = m := by omega
  have t1 : Tri o n T (m - 1) (m - 1 + 1) t := by rw [em]; exact h.flip H hT
  have t2 : Tri o n T (m - 1) (m - 1 + 1) a := by rw [em]; exact h'.flip H hT
  obtain ⟨s1, t1', h1, h2, h3⟩ := hBl (m - 1) hq.reg t t1.2.2.1 (by omega) (by omega)
  have e1 := h3.bot H N hT q0 hng h1 h2 t1
  subst e1
  have hbad := hng.bad h3
  rcases Nat.lt_or_ge t t1' with h5 | h5
  · have h6 := h3.2.1 t le_rfl h5
    refine ⟨t, Or.inr ⟨rfl, h6.2.2.1, ?_⟩, hq.light _ _ t h6 (by omega) (by omega), fun e => absurd e.symm (hT.ne t1.2.2.1)⟩
    rintro rfl
    have := h3.bot H N hT q0 hng (by omega) (by omega) t2
    omega
  · have e2 : t1' = t := by omega
    subst e2
    have e3 : m - 1 - 1 = m - 2 := by omega
    have h6 := hbad.1
    rw [e3] at h6
    exact ⟨m - 1, Or.inl ⟨rfl, h6.2.1⟩, hq.light _ _ (m - 1) t1 (by omega) (by omega),
      fun _ => hq.light _ _ (m - 2) h6 (by omega) (by omega)⟩

/-- the ear at the new edge `m+1, s` -/
theorem ear_S (H : OM o) (N : ND o n) (hT : Tg o n T) (hBl : BlP o n T) {m s b : ℕ}
    (hq : Nice o n T Light (m + 1)) (hng : NG o n T (m + 1)) (h : Tri o n T m (m + 1) s)
    (h' : Tri o n T m (m + 1) b) (hb : b ≠ s) (f1 : s ≠ m + 2) (f2 : m ≠ s) :
    ∃ x, ((x = m + 1 ∧ T (m + 2) s) ∨ (x = s ∧ 0 < s ∧ T (s - 1) (m + 1) ∧ s ≠ b + 1)) ∧
      Light (x - 1) ∧ (x = m + 1 → Light x) := by
  have q0 := hq.reg.pos
  have em : m + 1 - 1 = m := by omega
  have t1 : Tri o n T (m + 1) (m + 1 - 1) s := by rw [em]; exact h.flip H hT
  have t2 : Tri o n T (m + 1) (m + 1 - 1) b := by rw [em]; exact h'.flip H hT
  obtain ⟨s1, t1', h1, h2, h3⟩ := hBl (m + 1) hq.reg s t1.2.2.1 (by omega) (by omega)
  have e1 := h3.top H N hT q0 hng h1 h2 t1
  subst e1
  have hbad := hng.bad h3
  rcases Nat.lt_or_ge s1 s with h5 | h5
  · have h6 := h3.2.1 (s - 1) (by omega) (by omega)
    rw [show s - 1 + 1 = s by omega] at h6
    refine ⟨s, Or.inr ⟨rfl, by omega, hT.symm h6.1, ?_⟩, hq.light _ _ (s - 1) h6 (by omega) (by omega), fun e => ?_⟩
    · rintro rfl
      have := h3.top H N hT q0 hng (by omega) (by omega) t2
      omega
    · have := h3.2.2.1; omega
  · have e2 : s1 = s := by omega
    subst e2
    have h6 := hbad.2
    exact ⟨m + 1, Or.inl ⟨rfl, h6.2.1⟩, hq.light _ _ (m + 1 - 1) t1 (by omega) (by omega),
      fun _ => hq.light _ _ (m + 1) h6 (by omega) (by omega)⟩

/-- the eight possible orders of interlacing pairs -/
theorem lace_of {i j k l : ℕ}
    (h : (i < k ∧ k < j ∧ j < l) ∨ (j < l ∧ l < i ∧ i < k) ∨ (l < i ∧ i < k ∧ k < j) ∨
      (j < k ∧ k < i ∧ i < l) ∨ (k < i ∧ i < l ∧ l < j) ∨ (l < j ∧ j < k ∧ k < i)) : Lace i j k l := by
  unfold Lace
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [min_eq_left (by omega : i ≤ j), max_eq_right (by omega : i ≤ j), min_eq_left (by omega : k ≤ l),
      max_eq_right (by omega : k ≤ l)]; exact Or.inl ⟨a, b, c⟩
  · rw [min_eq_right (by omega : j ≤ i), max_eq_left (by omega : j ≤ i), min_eq_right (by omega : l ≤ k),
      max_eq_left (by omega : l ≤ k)]; exact Or.inl ⟨a, b, c⟩
  · rw [min_eq_left (by omega : i ≤ j), max_eq_right (by omega : i ≤ j), min_eq_right (by omega : l ≤ k),
      max_eq_left (by omega : l ≤ k)]; exact Or.inr ⟨a, b, c⟩
  · rw [min_eq_right (by omega : j ≤ i), max_eq_left (by omega : j ≤ i), min_eq_left (by omega : k ≤ l),
      max_eq_right (by omega : k ≤ l)]; exact Or.inl ⟨a, b, c⟩
  · rw [min_eq_left (by omega : i ≤ j), max_eq_right (by omega : i ≤ j), min_eq_left (by omega : k ≤ l),
      max_eq_right (by omega : k ≤ l)]; exact Or.inr ⟨a, b, c⟩
  · rw [min_eq_right (by omega : j ≤ i), max_eq_left (by omega : j ≤ i), min_eq_right (by omega : l ≤ k),
      max_eq_left (by omega : l ≤ k)]; exact Or.inr ⟨a, b, c⟩

set_option maxHeartbeats 1600000 in
/-- finish with the left end of the near block and a switch to the right of `m` -/
theorem finish_Z {D r : ℕ} (H : OM o) (N : ND o n) (hT : Tg o n T) (hBl : BlP o n T)
    (hB : BSpart o n T Light D r) (hD : 3 ≤ D) {m s t a k l : ℕ} (hmD : D + 2 < m) (hmn : m + D + 3 < n)
    (hm : Nice o n T Light m) (hq : Nice o n T Light (m - 1)) (hng : NG o n T (m - 1))
    (hst : s < t) (hblk : ∀ i, s ≤ i → i < t → Tri o n T m i (i + 1))
    (h : Tri o n T m (m - 1) t) (h' : Tri o n T m (m - 1) a) (ha : a ≠ t)
    (hfar : t + D + 2 < m ∨ m + D + 2 < s)
    (h2 : BS T k l) (lk : Light k) (ll : Light l) (k1 : m ≤ k) (k2 : k + 1 ≤ m + (D - 1))
    (l1 : l + D + 1 < m ∨ m + D + 1 < l) (l2 : l = t → t + 1 = a) (l3 : l + 1 ≠ t)
    (hord : (t ≤ l ∧ (m < s ∨ l < m)) ∨ (m < s ∧ l < m)) :
    ∃ y g, IsMove n o Light r y g ∧ Near o n T D m y := by
  have tn := (h.lt3 hT).2.2
  have b1 := hblk (t - 1) (by omega) (by omega)
  rw [show t - 1 + 1 = t by omega] at b1
  obtain ⟨x, hx, lx, lx'⟩ := ear_Z H N hT hBl (by omega) hq hng h h' ha (by omega) (by omega)
  have li : Light (m - 1) := hm.light _ _ (m - 1) h (by omega) (by omega)
  have lj : Light (t - 1) := hm.light _ _ (t - 1) b1 (by omega) (by omega)
  have hbs : BS T (m - 1) (t - 1) := by
    refine ⟨?_, ?_⟩
    · rw [show t - 1 + 1 = t by omega]; exact h.2.1
    · rw [show m - 1 + 1 = m by omega]; exact b1.1
  have hear : Ear T (m - 1) (t - 1) x := by
    rcases hx with ⟨e, h5⟩ | ⟨e, h5, _⟩
    · refine Or.inl ⟨e, by omega, ?_⟩
      rw [show m - 1 - 1 = m - 2 by omega, show t - 1 + 1 = t by omega]; exact h5
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
      rw [show t - 1 + 2 = t + 1 by omega]; exact hT.symm h5
  have hxn : x + 1 < n := by
    rcases hx with ⟨e, _⟩ | ⟨e, h5, _⟩
    · omega
    · have := hT.rt h5; omega
  have lx1 : Light (x - 1) := by
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e, show m - 1 - 1 = m - 2 by omega]; exact lx' e
    · rw [e]; exact lj
  have hxv : x = m - 1 ∨ x = t := by rcases hx with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  obtain ⟨g, hg⟩ := dbl_move (x := x) hT hB hbs h2 (by omega) (by omega) (lace_of (by omega)) hear
    ⟨fun e => by omega, fun e => by rcases hx with ⟨e', _⟩ | ⟨e', _, h7⟩ <;> omega⟩ hxn li lj lk ll lx lx1
    (Or.inl ⟨by omega, by omega⟩) (by omega)
  refine ⟨x, g, hg, Or.inl ?_⟩
  rcases hxv with e | e
  · exact ⟨x, by omega, by omega, Or.inl rfl⟩
  · exact ⟨m, by omega, by omega, Or.inr (Or.inl (by rw [e]; exact b1))⟩

set_option maxHeartbeats 1600000 in
/-- finish with the right end of the near block and a switch to the left of `m` -/
theorem finish_S {D r : ℕ} (H : OM o) (N : ND o n) (hT : Tg o n T) (hBl : BlP o n T)
    (hB : BSpart o n T Light D r) (hD : 3 ≤ D) {m s t b k l : ℕ} (hmD : D + 2 < m) (hmn : m + D + 3 < n)
    (hm : Nice o n T Light m) (hq : Nice o n T Light (m + 1)) (hng : NG o n T (m + 1))
    (hst : s < t) (hblk : ∀ i, s ≤ i → i < t → Tri o n T m i (i + 1))
    (h : Tri o n T m (m + 1) s) (h' : Tri o n T m (m + 1) b) (hb : b ≠ s)
    (hfar : t + D + 2 < m ∨ m + D + 2 < s)
    (h2 : BS T k l) (lk : Light k) (ll : Light l) (k1 : k + 1 ≤ m) (k2 : m ≤ k + (D - 1))
    (l1 : l + D + 1 < m ∨ m + D + 1 < l) (l2 : l ≠ s) (l3 : l + 1 = s → s = b + 1)
    (hord : (l < s ∧ (s < m ∨ m < l)) ∨ (s < m ∧ m < l)) :
    ∃ y g, IsMove n o Light r y g ∧ Near o n T D m y := by
  have tn := (h.lt3 hT).2.2
  have b1 := hblk s le_rfl hst
  obtain ⟨x, hx, lx1, lx'⟩ := ear_S H N hT hBl hq hng h h' hb (by omega) (by omega)
  have li : Light m := hm.light _ _ m h (by omega) (by omega)
  have lj : Light s := hm.light _ _ s b1 (by omega) (by omega)
  have hbs : BS T m s := ⟨b1.2.2.1, h.2.1⟩
  have hear : Ear T m s x := by
    rcases hx with ⟨e, h5⟩ | ⟨e, h6, h5, _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨e, h5⟩))
    · exact Or.inr (Or.inl ⟨e, h6, h5⟩)
  have lx : Light x := by
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩
    · exact lx' e
    · rw [e]; exact lj
  have hxn : x + 1 < n := by
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩
    · omega
    · have := hT.rt b1.2.1; omega
  obtain ⟨g, hg⟩ := dbl_move (x := x) hT hB hbs h2 (by omega) (by omega) (lace_of (by omega)) hear
    ⟨fun e => by rcases hx with ⟨e', _⟩ | ⟨e', _, _, h7⟩ <;> omega,
     fun e => by rcases hx with ⟨e', _⟩ | ⟨e', _, _, h7⟩ <;> omega⟩ hxn li lj lk ll lx lx1
    (Or.inl ⟨by omega, by omega⟩) (by omega)
  refine ⟨x, g, hg, Or.inl ?_⟩
  rcases hx with ⟨e, _⟩ | ⟨e, _⟩
  · exact ⟨x, by omega, by omega, Or.inl rfl⟩
  · exact ⟨m, by omega, by omega, Or.inr (Or.inr (by rw [e]; exact b1))⟩

end OMA.P156193

end

/-! ### Part: Surg -/

section

namespace OMA.P156193
open Classical

set_option maxHeartbeats 1600000 in
/-- LOCAL 5, from the rearrangement lemmas and the block lemma -/
theorem surg (hR : RearrStmt) (hBS : BlockStmt) : SurgStmt := by
  intro D hD
  obtain ⟨r, hr⟩ := rearr_parts hR D
  refine ⟨r, ?_⟩
  intro o n T Light H N hT hp x0 m hx0 hw htri hthin hap
  obtain ⟨hG, hB⟩ := hr o n T Light hT hp
  have hBl : BlP o n T := fun q hq => hBS o n T H N hT hp q hq
  have hm := hw m (by omega) (by omega)
  have hmD : D + 2 < m := by
    by_contra hc
    have := (hw 0 (by omega) (by omega)).reg.pos
    omega
  have hmn : m + D + 3 < n := by
    have := (hw (m + (D + 2)) (by omega) (by omega)).reg.lt
    omega
  by_cases hng : ∀ q, m ≤ q + (D + 2) → q ≤ m + (D + 2) → NG o n T q
  swap
  · -- a good fat block nearby
    push Not at hng
    obtain ⟨q, q1, q2, hq⟩ := hng
    unfold NG at hq
    push Not at hq
    obtain ⟨s, t, hst, hb, h1, h2⟩ := hq
    obtain ⟨x, g, hg, hx⟩ := gs_move hT hG (hw q q1 q2) hst hb.2.1 hb.2.2.1 h1 h2
    refine ⟨x, g, hg, Or.inl ⟨q, q1, q2, ?_⟩⟩
    rcases hx with rfl | ⟨h3, h4⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ?_)
      have := hb.2.1 (x - 1) (by omega) (by omega)
      rwa [show x - 1 + 1 = x by omega] at this
  have hngm := hng m (by omega) (by omega)
  have m0 := hm.reg.pos
  -- the near block
  have hone := hm.reg.one _ _ htri
  unfold One at hone
  obtain ⟨s, t, s1, s2, hb⟩ := hBl m hm.reg x0 htri.2.2.1 (by omega) (by omega)
  have hs := hb.lo H N hT hm.reg s1 s2 hx0 htri
  have hst : s < t := by omega
  have hbad := hngm.bad hb
  -- no short chords at `m`
  have hshort := no_short H N hT hBl (lo := m - (D + 2)) (hi := m + (D + 2))
    (fun q h1 h2 => (hw q (by omega) h2).reg) (fun q h1 h2 => hng q (by omega) h2)
  have far : ∀ u, T m u → u + 1 ≠ m → m + 1 ≠ u → (u + D + 2 < m ∨ m + D + 2 < u) := by
    intro u hu h1 h2
    by_contra hc
    rcases lt_or_gt_of_ne (hT.ne hu) with h | h
    · exact hshort (u - m) m u (by omega) (by omega) (by omega) (by omega) hu
    · exact hshort (m - u) u m (by omega) (by omega) (by omega) (by omega) (hT.symm hu)
  have av := hb.2.2.1
  have hfar : t + D + 2 < m ∨ m + D + 2 < s := by
    have f1 := far t (hb.T_mem hT hst.le le_rfl) (by omega) (by omega)
    have f2 := far s (hb.T_mem hT le_rfl hst.le) (by omega) (by omega)
    omega
  -- the other apex of `m-1,m`
  obtain ⟨a, ha, hat⟩ : ∃ a, Tri o n T m (m - 1) a ∧ a ≠ t := by
    obtain ⟨c, d, hcd, h1, h2⟩ := hap
    by_cases e : c = t
    · exact ⟨d, h2.flip H hT, fun e' => hcd (e.trans e'.symm)⟩
    · exact ⟨c, h1.flip H hT, e⟩
  have hone' := hm.reg.one _ _ ha
  unfold One at hone'
  obtain ⟨s', t', s1', s2', hb'⟩ := hBl m hm.reg a ha.2.2.1 (by omega) (by omega)
  have hbad' := hngm.bad hb'
  have hta := hb'.top H N hT m0 hngm s1' s2' ha
  subst hta
  have hdis : a < s ∨ t < s' := by
    by_contra hc
    rcases Nat.lt_or_ge t a with h | h
    · have := hb'.top H N hT m0 hngm (u := t) (by omega) (by omega) hbad.1
      omega
    · have := hb.top H N hT m0 hngm (u := a) (by omega) (by omega) ha
      omega
  have av' := hb'.2.2.1
  have hfar' : a + D + 2 < m ∨ m + D + 2 < s' := by
    have f1 := far a ha.2.2.1 (by omega) (by omega)
    have f2 := far s' (hb'.T_mem hT le_rfl s1') (by omega) (by omega)
    omega
  have nl := hw (m - 1) (by omega) (by omega)
  have nr := hw (m + 1) (by omega) (by omega)
  have gl := hng (m - 1) (by omega) (by omega)
  have gr := hng (m + 1) (by omega) (by omega)
  have hss : s' ≠ s := by omega
  rcases Nat.lt_or_ge s' a with hf | hf
  · -- FAT far block
    have b1' := hb'.2.1 s' le_rfl hf
    have b2' := hb'.2.1 (a - 1) (by omega) (by omega)
    rw [show a - 1 + 1 = a by omega] at b2'
    by_cases hz : (t < s' ∧ (m < s ∨ s' < m)) ∨ (m < s ∧ s' < m)
    · exact finish_Z H N hT hBl hB hD hmD hmn hm nl gl hst hb.2.1 hbad.1 ha hat hfar
        (k := m) (l := s') ⟨b1'.2.2.1, hbad'.2.2.1⟩
        (hm.light _ _ m hbad'.2 (by omega) (by omega)) (hm.light _ _ s' b1' (by omega) (by omega))
        le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine finish_S H N hT hBl hB hD hmD hmn hm nr gr hst hb.2.1 hbad.2 hbad'.2 hss hfar
        (k := m - 1) (l := a - 1) ⟨?_, ?_⟩
        (hm.light _ _ (m - 1) ha (by omega) (by omega)) (hm.light _ _ (a - 1) b2' (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [show a - 1 + 1 = a by omega]; exact ha.2.1
      · rw [show m - 1 + 1 = m by omega]; exact b2'.1
  · -- THIN far block with single apex `a`
    have hsa : s' = a := by omega
    subst hsa
    obtain ⟨hg1, hk, hdeg⟩ := hthin s' ha hbad'.2 (by omega) (by omega)
    have k0 := hk.reg.pos
    have t1 : Tri o n T s' (m - 1) m := ((ha.rot hT).rot hT).sw H hT
    have t2 : Tri o n T s' m (m + 1) := (hbad'.2.rot hT).rot hT
    obtain ⟨μ, ν, u1, u2, hbk⟩ := hBl s' hk.reg m t2.1 (by omega) (by omega)
    have v1 := hbk.lo H N hT hk.reg u1 u2 (by omega) t1
    have v2 := hbk.hi H N hT hk.reg u1 u2 t2
    have hlen := hbk.len H hT
    by_cases hgk : Tri o n T s' (s' - 1) μ ∧ Tri o n T s' (s' + 1) ν
    · obtain ⟨x, g, hg, hx⟩ := gs_move hT hG hk (by omega) hbk.2.1 hbk.2.2.1 hgk.1 hgk.2
      refine ⟨x, g, hg, ?_⟩
      rcases hx with rfl | ⟨h3, h4⟩
      · exact Or.inr hg1
      · exact Or.inl ⟨x, by omega, by omega, Or.inl rfl⟩
    · have hbk' := hbk.2.2.2.resolve_right hgk
      have w1 := hbk.2.1 μ le_rfl (by omega)
      have w2 := hbk.2.1 (ν - 1) (by omega) (by omega)
      rw [show ν - 1 + 1 = ν by omega] at w2
      by_cases hz : (t < s' ∧ (m < s ∨ s' < m)) ∨ (m < s ∧ s' < m)
      · refine finish_Z H N hT hBl hB hD hmD hmn hm nl gl hst hb.2.1 hbad.1 ha hat hfar
          (k := ν - 1) (l := s' - 1) ⟨?_, ?_⟩
          (hk.light _ _ (ν - 1) w2 (by omega) (by omega)) (hk.light _ _ (s' - 1) hbk'.1 (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show s' - 1 + 1 = s' by omega]; exact hT.symm w2.1
        · rw [show ν - 1 + 1 = ν by omega]; exact hT.symm hbk'.1.2.1
      · exact finish_S H N hT hBl hB hD hmD hmn hm nr gr hst hb.2.1 hbad.2 hbad'.2 hss hfar
          (k := μ) (l := s') ⟨hT.symm hbk'.2.2.1, hT.symm w1.2.2.1⟩
          (hk.light _ _ μ w1 (by omega) (by omega)) (hk.light _ _ s' hbk'.2 (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end OMA.P156193

end

/-! ### Part: Block -/

section

namespace OMA.P156193.Blk
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop}

/-- Cone lemma: a `T`-neighbour `e` of `q` is not in the cone of an empty `T`-triangle at `q`. -/
theorem cone (H : OM o) (N : ND o n) (hT : Tg o n T) {q a b e : ℕ} (h : Tri o n T q a b) (he : T q e)
    (hea : e ≠ a) (heb : e ≠ b) (h0 : 0 < o q a b) (h1 : 0 < o q a e) (h2 : 0 < o q e b) : False := by
  have he' := hT.rt he
  rcases lt_or_gt_of_ne (N a b e (hT.rt h.1) (hT.rt h.2.1) he' (hT.ne h.2.1) hea.symm heb.symm) with h3 | h3
  · exact hT.nc he h.2.1 ⟨np (H.sbP h1) h2, pn (H.cyP h0) h3⟩
  · exact h.2.2.2 e he' (Or.inl ⟨h1, h3, H.ccP h2⟩)

/-- the angular order around `q` is transitive on each side of a line through `q` -/
theorem trS (H : OM o) (N : ND o n) {q e a b c : ℕ} (hq : q < n) (ha : a < n) (hc : c < n) (hac : a ≠ c)
    (h : (0 < o q e a ∧ 0 < o q e b ∧ 0 < o q e c) ∨ (o q e a < 0 ∧ o q e b < 0 ∧ o q e c < 0))
    (h1 : 0 < o q a b) (h2 : 0 < o q b c) : 0 < o q a c := by
  have hqa := (ne_of_pos H h1.ne').1
  have hqc := (ne_of_pos H h2.ne').2.1
  rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact tr_hp H N q a b c e hq ha hc hqa hqc hac h1 h2 a1 a3 a2
  · have := tr_hp H.mirror N.mirror q c b a e hq hc ha hqc hqa hac.symm
      (by have := H.sbP h2; linarith) (by have := H.sbP h1; linarith)
      (by linarith) (by linarith) (by linarith)
    exact H.sbN (by linarith)

/-- consecutive triangles around `q` turn in the same direction -/
theorem turn (H : OM o) (N : ND o n) (hT : Tg o n T) {q a b c : ℕ} (h1 : Tri o n T q a b)
    (h2 : Tri o n T q b c) (hac : a ≠ c) : 0 < o q a b ↔ 0 < o q b c := by
  have h1' := h1.sw H hT
  constructor
  · intro h
    rcases h2.sgn H N hT with h3 | h3
    · exact absurd (apex_right_uniq H N hT h1' h2 (H.sbP h) h3) hac
    · exact h3
  · intro h
    rcases h1.sgn H N hT with h3 | h3
    · exact absurd (apex_left_uniq H N hT h1' h2 (H.sbN h3) h) hac
    · exact h3

/-- the triangles at `q` over `v, s, s+1, …, t, v` cannot close up when `q` has a further neighbour `e` -/
theorem closed (H : OM o) (N : ND o n) (hT : Tg o n T) {q e v s t : ℕ} (hst : s ≤ t) (he : T q e)
    (hv : T q v) (hve : v ≠ e) (hev : ∀ i, s ≤ i → i ≤ t → i ≠ e ∧ i ≠ v)
    (h1 : ∀ i, s ≤ i → i < t → Tri o n T q i (i + 1) ∧ 0 < o q i (i + 1))
    (h2 : Tri o n T q v s) (h2' : 0 < o q v s) (h3 : Tri o n T q t v) (h3' : 0 < o q t v) : False := by
  have hq := hT.lt he
  have hvn := hT.rt hv
  have hen := hT.rt he
  have nb : ∀ i, s ≤ i → i ≤ t → T q i := fun i hi hi' => by
    rcases Nat.lt_or_ge i t with h | h
    · exact (h1 i hi h).1.1
    · obtain rfl : i = t := le_antisymm hi' h
      exact h3.1
  have sd : ∀ w, T q w → w ≠ e → o q e w < 0 ∨ 0 < o q e w := fun w hw hwe =>
    lt_or_gt_of_ne (N q e w hq hen (hT.rt hw) (hT.ne he) (hT.ne hw) hwe.symm)
  -- being on the left of `q e` propagates backwards
  have bk : ∀ a b, Tri o n T q a b → 0 < o q a b → a ≠ e → b ≠ e → 0 < o q e b → 0 < o q e a := by
    intro a b hab hpos hae hbe hb
    rcases sd a hab.1 hae with h | h
    · exact (cone H N hT hab he hae.symm hbe.symm hpos (H.sbN h) hb).elim
    · exact h
  -- all of the cycle is on one side
  have one : (0 < o q e v ∧ ∀ i, s ≤ i → i ≤ t → 0 < o q e i) ∨
      (o q e v < 0 ∧ ∀ i, s ≤ i → i ≤ t → o q e i < 0) := by
    rcases sd v hv hve with h | h
    · refine Or.inr ⟨h, fun i hi => ?_⟩
      induction i, hi using Nat.le_induction with
      | base =>
        intro _
        refine (sd s (nb s le_rfl hst) (hev s le_rfl hst).1).resolve_right fun h' => ?_
        exact lt_asymm h (bk v s h2 h2' hve (hev s le_rfl hst).1 h')
      | succ i hi ih =>
        intro hi'
        obtain ⟨t1, t2⟩ := h1 i hi (by omega)
        refine (sd (i + 1) (nb _ (by omega) hi') (hev _ (by omega) hi').1).resolve_right fun h' => ?_
        exact lt_asymm (ih (by omega)) (bk i (i + 1) t1 t2 (hev i hi (by omega)).1 (hev _ (by omega) hi').1 h')
    · have key : ∀ k i, i + k = t → s ≤ i → 0 < o q e i := by
        intro k
        induction k with
        | zero =>
          rintro i rfl hi
          exact bk _ _ h3 h3' (hev _ hi le_rfl).1 hve h
        | succ k ih =>
          intro i hk hi
          obtain ⟨t1, t2⟩ := h1 i hi (by omega)
          exact bk i (i + 1) t1 t2 (hev i hi (by omega)).1 (hev _ (by omega) (by omega)).1
            (ih (i + 1) (by omega) (by omega))
      exact Or.inl ⟨h, fun i hi hi' => key (t - i) i (by omega) hi⟩
  -- so the order is transitive along the cycle
  have lt : ∀ i, s ≤ i → i ≤ t → 0 < o q v i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact h2'
    | succ i hi ih =>
      intro hi'
      refine trS H N (e := e) hq hvn (hT.rt (nb _ (by omega) hi')) (hev _ (by omega) hi').2.symm ?_
        (ih (by omega)) (h1 i hi (by omega)).2
      rcases one with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b i hi (by omega), b _ (by omega) hi'⟩
      · exact Or.inr ⟨a, b i hi (by omega), b _ (by omega) hi'⟩
  exact lt_asymm (lt t hst le_rfl) (H.sbP h3')

/-- two ends of a block of length at least two do not hang on the same vertex -/
theorem ends (H : OM o) (N : ND o n) (hT : Tg o n T) {q e v s t : ℕ} (hst : s < t) (he : T q e)
    (hv : T q v) (hve : v ≠ e) (hev : ∀ i, s ≤ i → i ≤ t → i ≠ e ∧ i ≠ v)
    (h1 : ∀ i, s ≤ i → i < t → Tri o n T q i (i + 1)) (h2 : Tri o n T q s v) (h3 : Tri o n T q t v)
    (h0 : 0 < o q s (s + 1)) : False := by
  have pos : ∀ i, s ≤ i → i < t → 0 < o q i (i + 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact h0
    | succ i hi ih =>
      intro hi'
      exact (turn H N hT (h1 i hi (by omega)) (h1 (i + 1) (by omega) hi') (by omega)).mp (ih (by omega))
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  refine closed H N hT hst.le he hv hve hev (fun i hi hi' => ⟨h1 i hi hi', pos i hi hi'⟩) (h2.sw H hT) ?_ h3 ?_
  · exact (turn H N hT (h2.sw H hT) (h1 s le_rfl hst) (hev (s + 1) (by omega) (by omega)).2.symm).mpr h0
  · exact (turn H N hT (h1 r (by omega) (by omega)) h3 (hev r (by omega) (by omega)).2).mp
      (pos r (by omega) (by omega))

/-- maximal run downwards -/
theorem down (F : ℕ → Prop) (u : ℕ) :
    ∃ s, s ≤ u ∧ (∀ i, s ≤ i → i < u → F i) ∧ ∀ j, j + 1 = s → ¬ F j := by
  induction u with
  | zero => exact ⟨0, le_rfl, fun i _ h => absurd h (by omega), fun j h => absurd h (by omega)⟩
  | succ u ih =>
    by_cases h : F u
    · obtain ⟨s, h1, h2, h3⟩ := ih
      refine ⟨s, by omega, fun i hi hi' => ?_, h3⟩
      by_cases e : i = u
      · rw [e]; exact h
      · exact h2 i hi (by omega)
    · refine ⟨u + 1, le_rfl, fun i _ h => absurd h (by omega), fun j hj => ?_⟩
      obtain rfl : j = u := by omega
      exact h

/-- maximal run upwards -/
theorem up (F : ℕ → Prop) {u m : ℕ} (hum : u ≤ m) (hm : ¬ F m) :
    ∃ t, u ≤ t ∧ (∀ i, u ≤ i → i < t → F i) ∧ ¬ F t := by
  classical
  have ex : ∃ t, u ≤ t ∧ ¬ F t := ⟨m, hum, hm⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, fun i hi hi' => ?_, (Nat.find_spec ex).2⟩
  by_contra h
  exact Nat.find_min ex hi' ⟨hi, h⟩

end OMA.P156193.Blk

namespace OMA.P156193

/-- LOCAL 4 -/
theorem block : BlockStmt := by
  intro o n T H N hT hP q R u hu hu1 hu2
  have hq0 := R.pos
  have hqn := R.lt
  have hqn' : q < n := by omega
  have hp : T q (q - 1) := hT.symm (hP.bwd hT hq0 hqn')
  have hs' : T q (q + 1) := hP q hqn
  have hun := hT.rt hu
  obtain ⟨s, s1, s2, s3⟩ := Blk.down (fun i => Tri o n T q i (i + 1)) u
  obtain ⟨t, t1, t2, t3⟩ := Blk.up (fun i => Tri o n T q i (i + 1)) (u := u) (m := n) hun.le
    fun h => absurd (hT.rt h.1) (lt_irrefl _)
  have run : ∀ i, s ≤ i → i < t → Tri o n T q i (i + 1) := fun i hi hi' => by
    rcases Nat.lt_or_ge i u with h | h
    · exact s2 i hi h
    · exact t2 i h hi'
  -- the run consists of neighbours of `q` other than `q - 1`, `q + 1`
  have mem : ∀ i, s ≤ i → i ≤ t → T q i ∧ i + 1 ≠ q ∧ q + 1 ≠ i := by
    intro i hi hi'
    by_cases h : i < t
    · have h1 := run i hi h
      have h2 := R.one _ _ h1
      refine ⟨h1.1, ?_⟩
      unfold One at h2; omega
    · by_cases h' : i = u
      · subst h'; exact ⟨hu, hu1, hu2⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h1 := run j (by omega) (by omega)
        have h2 := R.one _ _ h1
        refine ⟨h1.2.2.1, ?_⟩
        unfold One at h2; omega
  have hst : s ≤ t := s1.trans t1
  have out : t + 1 < q ∨ q + 1 < s := by
    have a1 : ¬ (s ≤ q ∧ q ≤ t) := fun h => hT.ne (mem q h.1 h.2).1 rfl
    have a2 : ¬ (s ≤ q - 1 ∧ q - 1 ≤ t) := fun h => (mem (q - 1) h.1 h.2).2.1 (by omega)
    have a3 : ¬ (s ≤ q + 1 ∧ q + 1 ≤ t) := fun h => (mem (q + 1) h.1 h.2).2.2 rfl
    omega
  -- apexes over an edge of the run
  have ap : ∀ w, s ≤ w → w ≤ t → ∀ c, Tri o n T q w c → c = w + 1 ∨ c + 1 = w ∨ c = q - 1 ∨ c = q + 1 := by
    intro w hw hw' c hc
    have h1 := mem w hw hw'
    have h2 := R.one _ _ hc
    unfold One at h2; omega
  have two : ∀ w, s ≤ w → w ≤ t → ∃ c d, c ≠ d ∧ Tri o n T q w c ∧ Tri o n T q w d := fun w hw hw' => by
    have h1 := mem w hw hw'
    have h2 := R.hull w h1.1 h1.2.1 h1.2.2
    exact two_apexes H N hT h1.1 h2.1 h2.2
  refine ⟨s, t, s1, t1, hst, run, out, ?_⟩
  obtain ⟨c, d, hcd, hc, hd⟩ := two t hst le_rfl
  have hc1 := ap t hst le_rfl c hc
  have hd1 := ap t hst le_rfl d hd
  have hct : c ≠ t + 1 := by rintro rfl; exact t3 hc
  have hdt : d ≠ t + 1 := by rintro rfl; exact t3 hd
  rcases Nat.lt_or_ge s t with hlt | hge
  · -- the run has length at least two
    have et : Tri o n T q t (q - 1) ∨ Tri o n T q t (q + 1) := by
      have : c = q - 1 ∨ c = q + 1 ∨ d = q - 1 ∨ d = q + 1 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl hc
      · exact Or.inr hc
      · exact Or.inl hd
      · exact Or.inr hd
    obtain ⟨c', d', hcd', hc', hd'⟩ := two s le_rfl hst
    have hc1' := ap s le_rfl hst c' hc'
    have hd1' := ap s le_rfl hst d' hd'
    have hcs : c' + 1 ≠ s := fun h => s3 c' h (by rw [h]; exact hc'.sw H hT)
    have hds : d' + 1 ≠ s := fun h => s3 d' h (by rw [h]; exact hd'.sw H hT)
    have es : Tri o n T q s (q - 1) ∨ Tri o n T q s (q + 1) := by
      have : c' = q - 1 ∨ c' = q + 1 ∨ d' = q - 1 ∨ d' = q + 1 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl hc'
      · exact Or.inr hc'
      · exact Or.inl hd'
      · exact Or.inr hd'
    -- both ends on the same vertex is impossible
    have no : ∀ e v, T q e → T q v → v ≠ e → (∀ i, s ≤ i → i ≤ t → i ≠ e ∧ i ≠ v) →
        Tri o n T q s v → Tri o n T q t v → False := by
      intro e v he hv hve hev h2 h3
      rcases (run s le_rfl hlt).sgn H N hT with h | h
      · exact Blk.ends H.mirror N.mirror hT.mirror hlt he hv hve hev
          (fun i hi hi' => tri_mirror.mpr (run i hi hi')) (tri_mirror.mpr h2) (tri_mirror.mpr h3) (by linarith)
      · exact Blk.ends H N hT hlt he hv hve hev run h2 h3 h
    rcases et with et | et <;> rcases es with es | es
    · refine (no (q + 1) (q - 1) hs' hp (by omega) (fun i hi hi' => ?_) es et).elim
      have := mem i hi hi'; omega
    · exact Or.inl ⟨et.sw H hT, es.sw H hT⟩
    · exact Or.inr ⟨es.sw H hT, et.sw H hT⟩
    · refine (no (q - 1) (q + 1) hp hs' (by omega) (fun i hi hi' => ?_) es et).elim
      have := mem i hi hi'; omega
  · -- the run is the single vertex `u`
    obtain rfl : s = t := le_antisymm hst hge
    have hcs : c + 1 ≠ s := fun h => s3 c h (by rw [h]; exact hc.sw H hT)
    have hds : d + 1 ≠ s := fun h => s3 d h (by rw [h]; exact hd.sw H hT)
    have : (c = q - 1 ∧ d = q + 1) ∨ (c = q + 1 ∧ d = q - 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hc.sw H hT, hd.sw H hT⟩
    · exact Or.inl ⟨hd.sw H hT, hc.sw H hT⟩

end OMA.P156193

end

/-! ### Part: Thin -/

section

namespace OMA.P156193.Thn
variable {o : ℕ → ℕ → ℕ → ℝ}

/-- `m` with path neighbours `p, s` on one side of the line `a m`, `k` the common apex of the empty triangles
`m p k`, `m s k`, and `z` inside `p m s`: then `k` is inside `p m s` -/
theorem inside (H : OM o) {n : ℕ} (N : ND o n) (m a p s k z : ℕ)
    (b_m : m < n) (b_a : a < n) (b_p : p < n) (b_s : s < n) (b_k : k < n) (b_z : z < n)
    (ne_ma : m ≠ a) (ne_mp : m ≠ p) (ne_ms : m ≠ s) (ne_mk : m ≠ k) (ne_mz : m ≠ z) (ne_ap : a ≠ p) (ne_as : a ≠ s) (ne_ak : a ≠ k) (ne_az : a ≠ z) (ne_ps : p ≠ s) (ne_pk : p ≠ k) (ne_pz : p ≠ z) (ne_sk : s ≠ k) (ne_sz : s ≠ z) (ne_kz : k ≠ z)
    (h1 : 0 < o a m p) (h2 : 0 < o a m s) (c1 : ¬ Cr o m a p k) (c2 : ¬ Cr o m a s k) (c3 : ¬ Cr o m p s k) (c4 : ¬ Cr o m s p k) (i1 : ¬ In o a m p k) (i2 : ¬ In o a m s k) (i3 : ¬ In o p m s k) (i4 : ¬ In o s m p k) (iz : In o z p m s) (e1 : ¬ In o z m p k) (e2 : ¬ In o z m s k) :
    In o k p m s := by
  by_contra hG
  have hmap := (H.saP h1)
  have hmas := (H.saP h2)
  rcases lt_or_gt_of_ne (N m p z b_m b_p b_z ne_mp ne_mz ne_pz) with hmpz | hmpz
  · have hmsz := rp (N m s z b_m b_s b_z ne_ms ne_mz ne_sz) fun hmsz => iz.n12 (H.saN hmpz) hmsz
    have hpsz := rn (N p s z b_p b_s b_z ne_ps ne_pz ne_sz) fun hpsz => iz.n13 (H.saN hmpz) (H.saP hpsz)
    have hmps := rn (N m p s b_m b_p b_s ne_mp ne_ms ne_ps) fun hmps => apos (H.g0 m p s z) hmps hmpz hpsz hmsz
    have hmaz := rn (N m a z b_m b_a b_z ne_ma ne_mz ne_az) fun hmaz => gneg (H.g1 m a p s z) (np hmap hmsz) (nn hmas hmpz) (pn hmaz hmps)
    rcases lt_or_gt_of_ne (N m a k b_m b_a b_k ne_ma ne_mk ne_ak) with hmak | hmak
    · rcases lt_or_gt_of_ne (N m k z b_m b_k b_z ne_mk ne_mz ne_kz) with hmkz | hmkz
      · have hmsk := rp (N m s k b_m b_s b_k ne_ms ne_mk ne_sk) fun hmsk => gpos (H.g1 m a s k z) (nn hmas hmkz) (np hmak hmsz) (nn hmaz hmsk)
        have hskz := rn (N s k z b_s b_k b_z ne_sk ne_sz ne_kz) fun hskz => e2 (Or.inl ⟨hmsz, hskz, (H.saN hmkz)⟩)
        have hpsk := rn (N p s k b_p b_s b_k ne_ps ne_pk ne_sk) fun hpsk => gpos (H.g3 m p s k z) (nn hmps hskz) (pn hmsk hpsz) (pp hmsz hpsk)
        have hmpk := rn (N m p k b_m b_p b_k ne_mp ne_mk ne_pk) fun hmpk => c3 ⟨(np hmps hmpk), (pn (H.cyP hmsk) (H.cyN hpsk))⟩
        exact hG (Or.inl ⟨(H.saN hmpk), hmsk, (H.saN hpsk)⟩)
      · have hmpk := rn (N m p k b_m b_p b_k ne_mp ne_mk ne_pk) fun hmpk => gneg (H.g1 m a p k z) (np hmap hmkz) (nn hmak hmpz) (np hmaz hmpk)
        have hpkz := rp (N p k z b_p b_k b_z ne_pk ne_pz ne_kz) fun hpkz => e1 (Or.inr ⟨hmpz, hpkz, (H.saP hmkz)⟩)
        have hpsk := rn (N p s k b_p b_s b_k ne_ps ne_pk ne_sk) fun hpsk => gneg (H.g2 m p s k z) (np hmps hpkz) (nn hmpk hpsz) (np hmpz hpsk)
        have hmsk := rp (N m s k b_m b_s b_k ne_ms ne_mk ne_sk) fun hmsk => c4 ⟨(pn (H.sbN hmps) hmsk), (np (H.cyN hmpk) (H.sbN hpsk))⟩
        exact hG (Or.inl ⟨(H.saN hmpk), hmsk, (H.saN hpsk)⟩)
    · have hapk := rn (N a p k b_a b_p b_k ne_ap ne_ak ne_pk) fun hapk => i1 (Or.inl ⟨(H.sbN hmap), (H.cyP hapk), (H.ccP hmak)⟩)
      have hmpk := rn (N m p k b_m b_p b_k ne_mp ne_mk ne_pk) fun hmpk => c1 ⟨(np hmap hmak), (pn (H.cyP hmpk) (H.cyN hapk))⟩
      have hmsk := rn (N m s k b_m b_s b_k ne_ms ne_mk ne_sk) fun hmsk => gneg (H.g1 m a p s k) (np hmap hmsk) (nn hmas hmpk) (pn hmak hmps)
      have hpsk := rp (N p s k b_p b_s b_k ne_ps ne_pk ne_sk) fun hpsk => c4 ⟨(pn (H.sbN hmps) hmsk), (np (H.cyN hmpk) (H.sbN hpsk))⟩
      exact i4 (Or.inr ⟨hmps, (H.sbP hpsk), (H.ccN hmsk)⟩)
  · have hmsz := rn (N m s z b_m b_s b_z ne_ms ne_mz ne_sz) fun hmsz => iz.n21 (H.saP hmpz) hmsz
    have hpsz := rp (N p s z b_p b_s b_z ne_ps ne_pz ne_sz) fun hpsz => iz.n31 (H.saP hmpz) (H.saN hpsz)
    have hmps := rp (N m p s b_m b_p b_s ne_mp ne_ms ne_ps) fun hmps => aneg (H.g0 m p s z) hmps hmpz hpsz hmsz
    have hmaz := rn (N m a z b_m b_a b_z ne_ma ne_mz ne_az) fun hmaz => gpos (H.g1 m a p s z) (nn hmap hmsz) (np hmas hmpz) (pp hmaz hmps)
    rcases lt_or_gt_of_ne (N m a k b_m b_a b_k ne_ma ne_mk ne_ak) with hmak | hmak
    · rcases lt_or_gt_of_ne (N m k z b_m b_k b_z ne_mk ne_mz ne_kz) with hmkz | hmkz
      · have hmpk := rp (N m p k b_m b_p b_k ne_mp ne_mk ne_pk) fun hmpk => gpos (H.g1 m a p k z) (nn hmap hmkz) (np hmak hmpz) (nn hmaz hmpk)
        have hpkz := rn (N p k z b_p b_k b_z ne_pk ne_pz ne_kz) fun hpkz => e1 (Or.inl ⟨hmpz, hpkz, (H.saN hmkz)⟩)
        have hpsk := rp (N p s k b_p b_s b_k ne_ps ne_pk ne_sk) fun hpsk => gneg (H.g2 m p s k z) (pn hmps hpkz) (pp hmpk hpsz) (pn hmpz hpsk)
        have hmsk := rn (N m s k b_m b_s b_k ne_ms ne_mk ne_sk) fun hmsk => c4 ⟨(np (H.sbP hmps) hmsk), (pn (H.cyP hmpk) (H.sbP hpsk))⟩
        exact hG (Or.inr ⟨(H.saP hmpk), hmsk, (H.saP hpsk)⟩)
      · have hmsk := rn (N m s k b_m b_s b_k ne_ms ne_mk ne_sk) fun hmsk => gneg (H.g1 m a s k z) (np hmas hmkz) (nn hmak hmsz) (np hmaz hmsk)
        have hskz := rp (N s k z b_s b_k b_z ne_sk ne_sz ne_kz) fun hskz => e2 (Or.inr ⟨hmsz, hskz, (H.saP hmkz)⟩)
        have hpsk := rp (N p s k b_p b_s b_k ne_ps ne_pk ne_sk) fun hpsk => gpos (H.g3 m p s k z) (pp hmps hskz) (np hmsk hpsz) (nn hmsz hpsk)
        have hmpk := rp (N m p k b_m b_p b_k ne_mp ne_mk ne_pk) fun hmpk => c3 ⟨(pn hmps hmpk), (np (H.cyN hmsk) (H.cyP hpsk))⟩
        exact hG (Or.inr ⟨(H.saP hmpk), hmsk, (H.saP hpsk)⟩)
    · have hapk := rn (N a p k b_a b_p b_k ne_ap ne_ak ne_pk) fun hapk => i1 (Or.inl ⟨(H.sbN hmap), (H.cyP hapk), (H.ccP hmak)⟩)
      have hmpk := rn (N m p k b_m b_p b_k ne_mp ne_mk ne_pk) fun hmpk => c1 ⟨(np hmap hmak), (pn (H.cyP hmpk) (H.cyN hapk))⟩
      have hask := rn (N a s k b_a b_s b_k ne_as ne_ak ne_sk) fun hask => i2 (Or.inl ⟨(H.sbN hmas), (H.cyP hask), (H.ccP hmak)⟩)
      have hmsk := rn (N m s k b_m b_s b_k ne_ms ne_mk ne_sk) fun hmsk => c2 ⟨(np hmas hmak), (pn (H.cyP hmsk) (H.cyN hask))⟩
      have hpsk := rn (N p s k b_p b_s b_k ne_ps ne_pk ne_sk) fun hpsk => c3 ⟨(pn hmps hmpk), (np (H.cyN hmsk) (H.cyP hpsk))⟩
      exact i3 (Or.inr ⟨(H.sbP hmps), (H.cyN hpsk), (H.ccN hmpk)⟩)

/-- every other vertex inside `p m s` is beyond the ray `p k` -/
theorem angle_p (H : OM o) {n : ℕ} (N : ND o n) (m p s k z : ℕ)
    (b_m : m < n) (b_p : p < n) (b_s : s < n) (b_k : k < n) (b_z : z < n)
    (ne_mp : m ≠ p) (ne_ms : m ≠ s) (ne_mk : m ≠ k) (ne_mz : m ≠ z) (ne_ps : p ≠ s) (ne_pk : p ≠ k) (ne_pz : p ≠ z) (ne_sk : s ≠ k) (ne_sz : s ≠ z) (ne_kz : k ≠ z)
    (h0 : 0 < o p m s) (ik : In o k p m s) (iz : In o z p m s) (e1 : ¬ In o z m p k) (e2 : ¬ In o z m s k) :
    0 < o p k z := by
  refine (lt_or_gt_of_ne (N p k z b_p b_k b_z ne_pk ne_pz ne_kz)).resolve_left fun hG => ?_
  have hmps := (H.saP h0)
  have hpkz := hG
  rcases lt_or_gt_of_ne (N m p z b_m b_p b_z ne_mp ne_mz ne_pz) with hmpz | hmpz
  · have hmsz := rp (N m s z b_m b_s b_z ne_ms ne_mz ne_sz) fun hmsz => iz.n12 (H.saN hmpz) hmsz
    have hpsz := rn (N p s z b_p b_s b_z ne_ps ne_pz ne_sz) fun hpsz => iz.n13 (H.saN hmpz) (H.saP hpsz)
    have hmkz := rn (N m k z b_m b_k b_z ne_mk ne_mz ne_kz) fun hmkz => e1 (Or.inr ⟨hmpz, hpkz, (H.saP hmkz)⟩)
    have hskz := rp (N s k z b_s b_k b_z ne_sk ne_sz ne_kz) fun hskz => gpos (H.g5 m p s k z) (nn hmpz hskz) (pn hmsz hpkz) (nn hmkz hpsz)
    exact e2 (Or.inl ⟨hmsz, hskz, (H.saN hmkz)⟩)
  · have hmsz := rn (N m s z b_m b_s b_z ne_ms ne_mz ne_sz) fun hmsz => iz.n21 (H.saP hmpz) hmsz
    have hpsz := rn (N p s z b_p b_s b_z ne_ps ne_pz ne_sz) fun hpsz => aneg (H.g0 m p s z) hmps hmpz hpsz hmsz
    exact iz.n31 (H.saP hmpz) (H.saN hpsz)

theorem angle_n (H : OM o) {n : ℕ} (N : ND o n) (m p s k z : ℕ)
    (b_m : m < n) (b_p : p < n) (b_s : s < n) (b_k : k < n) (b_z : z < n)
    (ne_mp : m ≠ p) (ne_ms : m ≠ s) (ne_mk : m ≠ k) (ne_mz : m ≠ z) (ne_ps : p ≠ s) (ne_pk : p ≠ k) (ne_pz : p ≠ z) (ne_sk : s ≠ k) (ne_sz : s ≠ z) (ne_kz : k ≠ z)
    (h0 : o p m s < 0) (ik : In o k p m s) (iz : In o z p m s) (e1 : ¬ In o z m p k) (e2 : ¬ In o z m s k) :
    o p k z < 0 := by
  refine (lt_or_gt_of_ne (N p k z b_p b_k b_z ne_pk ne_pz ne_kz)).resolve_right fun hG => ?_
  have hmps := (H.saN h0)
  have hpkz := hG
  rcases lt_or_gt_of_ne (N m p z b_m b_p b_z ne_mp ne_mz ne_pz) with hmpz | hmpz
  · have hmsz := rp (N m s z b_m b_s b_z ne_ms ne_mz ne_sz) fun hmsz => iz.n12 (H.saN hmpz) hmsz
    have hpsz := rp (N p s z b_p b_s b_z ne_ps ne_pz ne_sz) fun hpsz => apos (H.g0 m p s z) hmps hmpz hpsz hmsz
    exact iz.n13 (H.saN hmpz) (H.saP hpsz)
  · have hmsz := rn (N m s z b_m b_s b_z ne_ms ne_mz ne_sz) fun hmsz => iz.n21 (H.saP hmpz) hmsz
    have hpsz := rp (N p s z b_p b_s b_z ne_ps ne_pz ne_sz) fun hpsz => iz.n31 (H.saP hmpz) (H.saN hpsz)
    have hmkz := rp (N m k z b_m b_k b_z ne_mk ne_mz ne_kz) fun hmkz => e1 (Or.inl ⟨hmpz, hpkz, (H.saN hmkz)⟩)
    have hskz := rn (N s k z b_s b_k b_z ne_sk ne_sz ne_kz) fun hskz => gpos (H.g5 m p s k z) (pp hmpz hskz) (np hmsz hpkz) (pp hmkz hpsz)
    exact e2 (Or.inr ⟨hmsz, hskz, (H.saP hmkz)⟩)

variable {n : ℕ} {T : ℕ → ℕ → Prop}

theorem inne (H : OM o) {z a b c : ℕ} (h : In o z a b c) : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> rcases h with h | h <;> simp [H.self1, H.self2, H.self3] at h

theorem isG_mirror {x g : ℕ} (h : IsG o n x g) : IsG (fun a b c => - o a b c) n x g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, in_mirror.mpr h4, fun z hz hi hne => ?_⟩
  have := h5 z hz (in_mirror.mp hi) hne
  linarith

theorem pathNC_mirror (h : PathNC o n) : PathNC (fun a b c => - o a b c) n :=
  fun i j h1 h2 h3 => h i j h1 h2 (cr_mirror.mp h3)

/-- the path neighbours of the blocker `m` of `y + 1` lie on the far side of the line `y m` -/
theorem far (H : OM o) (N : ND o n) (hP : PathNC o n) {y m u : ℕ} (hG : IsG o n (y + 1) m)
    (h0 : 0 < o y (y + 1) (y + 2)) (hu : u < n) (hmu : u = m + 1 ∨ m = u + 1) (huy : u ≠ y) :
    0 < o y m u := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hG
  replace h2 : y + 2 < n := h2
  replace h4 : In o m y (y + 1) (y + 2) := h4
  replace h5 : ∀ z < n, In o z y (y + 1) (y + 2) → z ≠ m → 0 < o y (y + 1) (y + 2) * o y m z := h5
  obtain ⟨m1, m2, m3⟩ := inne H h4
  by_cases huc : u = y + 2
  · subst huc
    exact d_far_c H N y (y + 1) (y + 2) m (by omega) (by omega) h2 h3 (by omega) (by omega) m1.symm
      (by omega) m2.symm m3.symm h0 h4
  have nc : ∀ j, j + 1 < n → ¬ Cr o m u j (j + 1) := by
    intro j hj h
    rcases hmu with rfl | rfl
    · exact path_nc H hP hu hj h
    · exact path_nc H hP h3 hj (h.swapL H)
  refine d_far H N y (y + 1) (y + 2) m u (by omega) (by omega) h2 h3 hu (by omega) (by omega) m1.symm
    huy.symm (by omega) m2.symm (by omega) m3.symm (Ne.symm huc) (by omega) h0 h4 ?_
    (nc y (by omega)) (nc (y + 1) h2)
  rintro ⟨a1, a2, a3, a4⟩
  exact not_two (by have := h5 u hu (Or.inl ⟨a1, a2, a3⟩) (by omega); linarith : o y (y + 1) (y + 2) * -o y m u < 0)
    h0 (by linarith)

/-- the statement for one orientation of the triangle of `x = y + 1` -/
theorem core (H : OM o) (N : ND o n) (hP : PathNC o n) (hT : Tg o n T) {y p k : ℕ}
    (hG : IsG o n (y + 1) (p + 1)) (h0 : 0 < o y (y + 1) (y + 2)) (hmx : p + 2 ≠ y) (hta : T (p + 1) y)
    (hB : ∃ z < n, In o z p (p + 1) (p + 2)) (h1 : Tri o n T (p + 1) p k)
    (h2 : Tri o n T (p + 1) (p + 2) k) (hk : k ≠ y) :
    In o k p (p + 1) (p + 2) ∧ ∀ z < n, In o z p (p + 1) (p + 2) → z ≠ k →
      0 < o p (p + 1) (p + 2) * o p k z := by
  have hm := hT.lt h1.1
  have hp := hT.rt h1.1
  have hs := hT.rt h2.1
  have hkn := hT.rt h1.2.1
  have hy := hT.rt hta
  have nmk := hT.ne h1.2.2.1
  have npk := hT.ne h1.2.1
  have nsk := hT.ne h2.2.1
  obtain ⟨m1, m2, m3⟩ := inne H (show In o (p + 1) y (y + 1) (y + 2) from hG.2.2.2.1)
  have f1 : 0 < o y (p + 1) p := far H N hP hG h0 hp (Or.inr rfl) (by omega)
  have f2 : 0 < o y (p + 1) (p + 2) := far H N hP hG h0 hs (Or.inl rfl) hmx
  have hin : In o k p (p + 1) (p + 2) := by
    obtain ⟨z, hz, hi⟩ := hB
    by_cases hzk : z = k
    · rw [← hzk]; exact hi
    obtain ⟨z1, z2, z3⟩ := inne H hi
    have hzy : y ≠ z := by
      rintro rfl
      rcases hi with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have := H.scP f1; linarith
      · have := H.cyN a2; have := H.cyN this; linarith
    exact inside H N (p + 1) y p (p + 2) k z hm hy hp hs hkn hz m1 (by omega) (by omega) nmk z2.symm
      (by omega) (Ne.symm hmx) hk.symm hzy (by omega) npk z1.symm nsk z3.symm (Ne.symm hzk) f1 f2
      (hT.nc hta h1.2.1) (hT.nc hta h2.2.1) (hT.nc h1.1 h2.2.1) (hT.nc h2.1 h1.2.1)
      (h1.2.2.2 y hy) (h2.2.2.2 y hy) (h2.2.2.2 p hp) (h1.2.2.2 (p + 2) hs) hi (h1.2.2.2 z hz) (h2.2.2.2 z hz)
  refine ⟨hin, fun z hz hi hzk => ?_⟩
  obtain ⟨z1, z2, z3⟩ := inne H hi
  have e1 := h1.2.2.2 z hz
  have e2 := h2.2.2.2 z hz
  rcases lt_or_gt_of_ne (N p (p + 1) (p + 2) hp hm hs (by omega) (by omega) (by omega)) with h | h
  · refine nn h ?_
    (apply angle_n H N (p + 1) p (p + 2) k z <;> first | assumption | omega)
  · refine pp h ?_
    (apply angle_p H N (p + 1) p (p + 2) k z <;> first | assumption | omega)

end OMA.P156193.Thn

namespace OMA.P156193

/-- LOCAL 3' -/
theorem thin : ThinStmt := by
  intro o n T H N hP hT _ x m k hG hx hmx hta _ hB h1 h2 _ hk1
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b1, b2, b3⟩ := hB
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hta' : T (p + 1) y := hT.symm hta
  have hyn : y + 2 < n := hG.2.1
  refine ⟨b1, b2, hT.rt h1.2.1, ?_⟩
  rcases lt_or_gt_of_ne (N y (y + 1) (y + 2) (by omega) (by omega) hyn (by omega) (by omega) (by omega)) with h | h
  · obtain ⟨c1, c2⟩ := Thn.core H.mirror N.mirror (Thn.pathNC_mirror hP) hT.mirror (Thn.isG_mirror hG)
      (by linarith) (by omega) hta' (by obtain ⟨z, hz, hi⟩ := b3; exact ⟨z, hz, in_mirror.mpr hi⟩)
      (tri_mirror.mpr h1) (tri_mirror.mpr h2) (by omega)
    refine ⟨in_mirror.mp c1, fun z hz hi hzk => ?_⟩
    have := c2 z hz (in_mirror.mpr hi) hzk
    show 0 < o p (p + 1) (p + 2) * o p k z
    linarith
  · exact Thn.core H N hP hT hG h (by omega) hta' b3 h1 h2 (by omega)

end OMA.P156193

end

/-! ### Part: G -/

section

namespace OMA.P156193.GF
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ}

/-- two oppositely oriented triangles `a b c`, `d e f` around `g`: two of their sides cross
(generated from the 3-term relations) -/
theorem two_core (H : OM o) {n : ℕ} (N : ND o n) (a b c g d e f : ℕ)
    (b_a : a < n) (b_b : b < n) (b_c : c < n) (b_g : g < n) (b_d : d < n) (b_e : e < n) (b_f : f < n)
    (ne_ab : a ≠ b) (ne_ac : a ≠ c) (ne_ag : a ≠ g) (ne_ad : a ≠ d) (ne_ae : a ≠ e) (ne_af : a ≠ f) (ne_bc : b ≠ c) (ne_bg : b ≠ g) (ne_bd : b ≠ d) (ne_be : b ≠ e) (ne_bf : b ≠ f) (ne_cg : c ≠ g) (ne_cd : c ≠ d) (ne_ce : c ≠ e) (ne_cf : c ≠ f) (ne_gd : g ≠ d) (ne_ge : g ≠ e) (ne_gf : g ≠ f) (ne_de : d ≠ e) (ne_df : d ≠ f) (ne_ef : e ≠ f)
    (p1 : 0 < o a b g) (p2 : 0 < o b c g) (p3 : 0 < o c a g) (q1 : o d e g < 0) (q2 : o e f g < 0) (q3 : o f d g < 0) (r1 : 0 < o a g d) (r2 : 0 < o a g e) (r3 : o d g b < 0) (nf : ¬ (0 < o a b f ∧ 0 < o b c f ∧ 0 < o c a f ∧ o a g f < 0)) (mc : ¬ (o d e c < 0 ∧ o e f c < 0 ∧ o f d c < 0 ∧ 0 < o d g c)) (c1 : ¬ Cr o a b d e) (c2 : ¬ Cr o a b e f) (c3 : ¬ Cr o b c d e) (c4 : ¬ Cr o b c e f) :
    False := by
  have habg := p1
  have hbcg := p2
  have hacg := (H.saP p3)
  have hgde := (H.ccN q1)
  have hgef := (H.ccN q2)
  have hgdf := (H.scN q3)
  have hagd := r1
  have hage := r2
  have hbgd := (H.scN r3)
  have hcgd := rn (N c g d b_c b_g b_d ne_cg ne_cd ne_gd) fun hcgd => gpos (H.g4 a b c g d) (pp habg hcgd) (np hacg hbgd) (pp hagd hbcg)
  have hagf := rn (N a g f b_a b_g b_f ne_ag ne_af ne_gf) fun hagf => gneg (H.g2 a g d e f) (pn hagd hgef) (pp hage hgdf) (pn hagf hgde)
  have habc := rp (N a b c b_a b_b b_c ne_ab ne_ac ne_bc) fun habc => aneg (H.g0 a b c g) habc habg hbcg hacg
  have haef := rn (N a e f b_a b_e b_f ne_ae ne_af ne_ef) fun haef => apos (H.g0 a g e f) hage hagf hgef haef
  have hbcd := rp (N b c d b_b b_c b_d ne_bc ne_bd ne_cd) fun hbcd => apos (H.g0 b c g d) hbcg hbcd hcgd hbgd
  rcases lt_or_gt_of_ne (N a b e b_a b_b b_e ne_ab ne_ae ne_be) with habe | habe
  · have hace := rp (N a c e b_a b_c b_e ne_ac ne_ae ne_ce) fun hace => gpos (H.g1 a b c g e) (pp habc hage) (pn habg hace) (nn habe hacg)
    have habf := rp (N a b f b_a b_b b_f ne_ab ne_af ne_bf) fun habf => gneg (H.g1 a b g e f) (pn habg haef) (nn habe hagf) (np habf hage)
    have hacf := rn (N a c f b_a b_c b_f ne_ac ne_af ne_cf) fun hacf => gneg (H.g1 a b c g f) (pn habc hagf) (pp habg hacf) (pn habf hacg)
    have hbce := rp (N b c e b_b b_c b_e ne_bc ne_be ne_ce) fun hbce => apos (H.g0 a b c e) habc habe hbce hace
    have hbge := rp (N b g e b_b b_g b_e ne_bg ne_be ne_ge) fun hbge => gneg (H.g2 a b c g e) (pn habc hbge) (pp habg hbce) (np habe hbcg)
    have hbgf := rn (N b g f b_b b_g b_f ne_bg ne_bf ne_gf) fun hbgf => gneg (H.g3 a b g e f) (pn habg hgef) (pp hage hbgf) (np hagf hbge)
    have hcgf := rp (N c g f b_c b_g b_f ne_cg ne_cf ne_gf) fun hcgf => gneg (H.g4 a b c g f) (pn habg hcgf) (nn hacg hbgf) (np hagf hbcg)
    have hbef := rn (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => aneg (H.g0 a b e f) habe habf hbef haef
    have hcdf := rp (N c d f b_c b_d b_f ne_cd ne_cf ne_df) fun hcdf => aneg (H.g0 c g d f) hcgd hcgf hgdf hcdf
    have hbcf := rn (N b c f b_b b_c b_f ne_bc ne_bf ne_cf) fun hbcf => nf ⟨habf, hbcf, (H.saN hacf), hagf⟩
    have hcef := rn (N c e f b_c b_e b_f ne_ce ne_cf ne_ef) fun hcef => c4 ⟨(pn hbce hbcf), (np (H.cyN hbef) (H.cyP hcef))⟩
    have hcde := rn (N c d e b_c b_d b_e ne_cd ne_ce ne_de) fun hcde => gneg (H.g2 b c d e f) (pn hbcd hcef) (pp hbce hcdf) (np hbcf hcde)
    exact mc ⟨(H.cyN hcde), (H.cyN hcef), (H.scP hcdf), (H.scN hcgd)⟩
  · rcases lt_or_gt_of_ne (N a c f b_a b_c b_f ne_ac ne_af ne_cf) with hacf | hacf
    · rcases lt_or_gt_of_ne (N b c f b_b b_c b_f ne_bc ne_bf ne_cf) with hbcf | hbcf
      · have hcgf := rp (N c g f b_c b_g b_f ne_cg ne_cf ne_gf) fun hcgf => gneg (H.g3 a b c g f) (pn habc hcgf) (nn hacg hbcf) (np hacf hbcg)
        have hcdf := rp (N c d f b_c b_d b_f ne_cd ne_cf ne_df) fun hcdf => aneg (H.g0 c g d f) hcgd hcgf hgdf hcdf
        rcases lt_or_gt_of_ne (N c d e b_c b_d b_e ne_cd ne_ce ne_de) with hcde | hcde
        · have hcef := rp (N c e f b_c b_e b_f ne_ce ne_cf ne_ef) fun hcef => mc ⟨(H.cyN hcde), (H.cyN hcef), (H.scP hcdf), (H.scN hcgd)⟩
          have hbce := rp (N b c e b_b b_c b_e ne_bc ne_be ne_ce) fun hbce => gpos (H.g2 b c d e f) (pp hbcd hcef) (np hbce hcdf) (nn hbcf hcde)
          have hbef := rp (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => c4 ⟨(pn hbce hbcf), (np (H.cyN hbef) (H.cyP hcef))⟩
          have habf := rn (N a b f b_a b_b b_f ne_ab ne_af ne_bf) fun habf => gpos (H.g2 a b c e f) (pp habc hbef) (pn habe hbcf) (pp habf hbce)
          exact c2 ⟨(pn habe habf), (np (H.cyN haef) (H.cyP hbef))⟩
        · have hbde := rn (N b d e b_b b_d b_e ne_bd ne_be ne_de) fun hbde => gneg (H.g4 b c g d e) (pn hbcd hgde) (pp hbgd hcde) (pn hbde hcgd)
          have hbce := rp (N b c e b_b b_c b_e ne_bc ne_be ne_ce) fun hbce => c3 ⟨(pn hbcd hbce), (np (H.cyN hbde) (H.cyP hcde))⟩
          have hcef := rp (N c e f b_c b_e b_f ne_ce ne_cf ne_ef) fun hcef => gneg (H.g2 b c d e f) (pn hbcd hcef) (pp hbce hcdf) (np hbcf hcde)
          have hbef := rp (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => c4 ⟨(pn hbce hbcf), (np (H.cyN hbef) (H.cyP hcef))⟩
          have habf := rn (N a b f b_a b_b b_f ne_ab ne_af ne_bf) fun habf => gpos (H.g2 a b c e f) (pp habc hbef) (pn habe hbcf) (pp habf hbce)
          exact c2 ⟨(pn habe habf), (np (H.cyN haef) (H.cyP hbef))⟩
      · have habf := rn (N a b f b_a b_b b_f ne_ab ne_af ne_bf) fun habf => nf ⟨habf, hbcf, (H.saN hacf), hagf⟩
        have hbgf := rp (N b g f b_b b_g b_f ne_bg ne_bf ne_gf) fun hbgf => gneg (H.g2 a b c g f) (pn habc hbgf) (pp habg hbcf) (np habf hbcg)
        have hbge := rn (N b g e b_b b_g b_e ne_bg ne_be ne_ge) fun hbge => gneg (H.g3 a b g e f) (pn habg hgef) (pp hage hbgf) (np hagf hbge)
        have hbde := rn (N b d e b_b b_d b_e ne_bd ne_be ne_de) fun hbde => apos (H.g0 b g d e) hbgd hbge hgde hbde
        have hbef := rn (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => c2 ⟨(pn habe habf), (np (H.cyN haef) (H.cyP hbef))⟩
        have hbce := rn (N b c e b_b b_c b_e ne_bc ne_be ne_ce) fun hbce => gneg (H.g2 a b c e f) (pn habc hbef) (pp habe hbcf) (np habf hbce)
        have hcef := rn (N c e f b_c b_e b_f ne_ce ne_cf ne_ef) fun hcef => gneg (H.g5 a b c e f) (np habf hcef) (nn hacf hbef) (np haef hbcf)
        have hcde := rn (N c d e b_c b_d b_e ne_cd ne_ce ne_de) fun hcde => c3 ⟨(pn hbcd hbce), (np (H.cyN hbde) (H.cyP hcde))⟩
        have hcdf := rp (N c d f b_c b_d b_f ne_cd ne_cf ne_df) fun hcdf => gneg (H.g2 b c d e f) (pn hbcd hcef) (nn hbce hcdf) (pn hbcf hcde)
        exact mc ⟨(H.cyN hcde), (H.cyN hcef), (H.scP hcdf), (H.scN hcgd)⟩
    · have habf := rn (N a b f b_a b_b b_f ne_ab ne_af ne_bf) fun habf => gneg (H.g1 a b c g f) (pn habc hagf) (pp habg hacf) (pn habf hacg)
      have hace := rn (N a c e b_a b_c b_e ne_ac ne_ae ne_ce) fun hace => gneg (H.g1 a b c e f) (pn habc haef) (pp habe hacf) (np habf hace)
      have hbcf := rp (N b c f b_b b_c b_f ne_bc ne_bf ne_cf) fun hbcf => apos (H.g0 a b c f) habc habf hbcf hacf
      have hbgf := rp (N b g f b_b b_g b_f ne_bg ne_bf ne_gf) fun hbgf => gneg (H.g2 a b c g f) (pn habc hbgf) (pp habg hbcf) (np habf hbcg)
      have hbge := rn (N b g e b_b b_g b_e ne_bg ne_be ne_ge) fun hbge => gneg (H.g3 a b g e f) (pn habg hgef) (pp hage hbgf) (np hagf hbge)
      have hcef := rn (N c e f b_c b_e b_f ne_ce ne_cf ne_ef) fun hcef => aneg (H.g0 a c e f) hace hacf hcef haef
      have hbde := rn (N b d e b_b b_d b_e ne_bd ne_be ne_de) fun hbde => apos (H.g0 b g d e) hbgd hbge hgde hbde
      have hbef := rn (N b e f b_b b_e b_f ne_be ne_bf ne_ef) fun hbef => c2 ⟨(pn habe habf), (np (H.cyN haef) (H.cyP hbef))⟩
      have hbce := rn (N b c e b_b b_c b_e ne_bc ne_be ne_ce) fun hbce => gneg (H.g2 a b c e f) (pn habc hbef) (pp habe hbcf) (np habf hbce)
      have hcde := rn (N c d e b_c b_d b_e ne_cd ne_ce ne_de) fun hcde => c3 ⟨(pn hbcd hbce), (np (H.cyN hbde) (H.cyP hcde))⟩
      have hacd := rp (N a c d b_a b_c b_d ne_ac ne_ad ne_cd) fun hacd => gneg (H.g3 a b c d e) (pn habc hcde) (nn hacd hbce) (np hace hbcd)
      have hcdf := rp (N c d f b_c b_d b_f ne_cd ne_cf ne_df) fun hcdf => gneg (H.g2 a c d e f) (pn hacd hcef) (nn hace hcdf) (pn hacf hcde)
      exact mc ⟨(H.cyN hcde), (H.cyN hcef), (H.scP hcdf), (H.scN hcgd)⟩

/-- positively oriented blocker configuration: `g` lies in the triangle `a b c`, and no vertex of the
triangle has a smaller angle at `a` -/
structure PG (o : ℕ → ℕ → ℕ → ℝ) (n a b c g : ℕ) : Prop where
  ha : a < n
  hb : b < n
  hc : c < n
  hg : g < n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ag : a ≠ g
  bg : b ≠ g
  cg : c ≠ g
  or : 0 < o a b c
  ig : In o g a b c
  mn : ∀ z < n, ¬ (0 < o a b z ∧ 0 < o b c z ∧ 0 < o c a z ∧ o a g z < 0)

theorem in_ne (H : OM o) {z a b c : ℕ} (h : In o z a b c) : a ≠ z ∧ b ≠ z ∧ c ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp [H.self1, H.self2, H.self3] at h1 h2 h3

theorem in_pos (H : OM o) {z a b c : ℕ} (h : In o z a b c) (hp : 0 < o a b c) :
    0 < o a b z ∧ 0 < o b c z ∧ 0 < o c a z := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact h
  · have := H.aff a b c z; linarith

theorem isG_mirror {x g : ℕ} : IsG (fun a b c => - o a b c) n x g ↔ IsG o n x g := by
  unfold IsG; simp only [in_mirror, neg_mul_neg]

theorem pathNC_mirror (hP : PathNC o n) : PathNC (fun a b c => - o a b c) n :=
  fun i j h1 h2 h3 => hP i j h1 h2 (cr_mirror.mp h3)

theorem pg_of_isG (H : OM o) {x g : ℕ} (h : IsG o n x g) (hp : 0 < o (x - 1) x (x + 1)) :
    PG o n (x - 1) x (x + 1) g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨n1, n2, n3⟩ := in_ne H h4
  refine ⟨by omega, by omega, h2, h3, by omega, by omega, by omega, n1, n2, n3, hp, h4, ?_⟩
  rintro z hz ⟨z1, z2, z3, z4⟩
  have hzg : z ≠ g := by rintro rfl; rw [H.self3] at z4; exact lt_irrefl _ z4
  exact not_two' (by have := h5 z hz (Or.inl ⟨z1, z2, z3⟩) hzg; nlinarith) z4 z4

/-- the orientation of the triangle of `x`, up to mirror image -/
theorem sgn_x (N : ND o n) {x : ℕ} (h0 : 0 < x) (h1 : x + 1 < n) :
    0 < o (x - 1) x (x + 1) ∨ 0 < - o (x - 1) x (x + 1) := by
  rcases lt_or_gt_of_ne (N (x - 1) x (x + 1) (by omega) (by omega) h1 (by omega) (by omega)
    (by omega)) with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl h

theorem not_cr_swap (H : OM o) {a b c d : ℕ} (h : ¬ Cr o a b c d) : ¬ Cr o a b d c :=
  fun h' => h (h'.swapR H)

/-- FACT F: a segment `u w` that does not end at `b` and is not crossed by the sides `a b`, `b c`
crosses neither `a g` nor `b g`. -/
theorem PG.F (H : OM o) (N : ND o n) {a b c g u w : ℕ} (h : PG o n a b c g) (hu : u < n) (hw : w < n)
    (ub : u ≠ b) (wb : w ≠ b) (n1 : ¬ Cr o a b u w) (n2 : ¬ Cr o b c u w) :
    ¬ Cr o a g u w ∧ ¬ Cr o b g u w := by
  obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, or, ig, mn⟩ := h
  have nu := mn u hu
  have nw := mn w hw
  have n1' := not_cr_swap H n1
  have n2' := not_cr_swap H n2
  constructor
  · intro hcr
    obtain ⟨m1, m2, m3, m4, _, m6⟩ := hcr.ne H
    revert hcr
    by_cases e1 : u = c
    · subst e1; (apply d_ag_c H N a b u g w <;> first | assumption | omega)
    by_cases e2 : w = c
    · subst e2
      refine not_cr_swap H ?_
      (apply d_ag_c H N a b w g u <;> first | assumption | omega)
    (apply d_ag H N a b c g u w <;> first | assumption | omega)
  · intro hcr
    obtain ⟨m1, m2, m3, m4, _, m6⟩ := hcr.ne H
    revert hcr
    by_cases e1 : u = c
    · subst e1
      by_cases e3 : w = a
      · subst e3
        refine not_cr_swap H ?_
        (apply d_bg_ac H N w b u g <;> first | assumption | omega)
      (apply d_bg_c H N a b u g w <;> first | assumption | omega)
    by_cases e2 : w = c
    · subst e2
      by_cases e3 : u = a
      · subst e3; (apply d_bg_ac H N u b w g <;> first | assumption | omega)
      refine not_cr_swap H ?_
      (apply d_bg_c H N a b w g u <;> first | assumption | omega)
    by_cases e3 : u = a
    · subst e3; (apply d_bg_a H N u b c g w <;> first | assumption | omega)
    by_cases e4 : w = a
    · subst e4
      refine not_cr_swap H ?_
      (apply d_bg_a H N w b c g u <;> first | assumption | omega)
    (apply d_bg H N a b c g u w <;> first | assumption | omega)

/-- FACT D3: an uncrossed segment from `g` leaves on the far side of the line `a g`. -/
theorem PG.far (H : OM o) (N : ND o n) {a b c g u : ℕ} (h : PG o n a b c g) (hu : u < n)
    (ua : u ≠ a) (ub : u ≠ b) (ug : u ≠ g) (n1 : ¬ Cr o g u a b) (n2 : ¬ Cr o g u b c) :
    0 < o a g u := by
  obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, or, ig, mn⟩ := h
  have nu := mn u hu
  by_cases e1 : u = c
  · subst e1; (apply d_far_c H N a b u g <;> first | assumption | omega)
  (apply d_far H N a b c g u <;> first | assumption | omega)

theorem PG.near (H : OM o) (N : ND o n) {a b c g : ℕ} (h : PG o n a b c g) : o a g b < 0 := by
  obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, or, ig, mn⟩ := h
  (apply d_near_b H N a b c g <;> first | assumption | omega)

/-- the two path edges at `x` and any path edge -/
theorem pnc (H : OM o) (hP : PathNC o n) {x i : ℕ} (h0 : 0 < x) (h1 : x + 1 < n) (hi : i + 1 < n) :
    ¬ Cr o (x - 1) x i (i + 1) ∧ ¬ Cr o x (x + 1) i (i + 1) := by
  refine ⟨?_, path_nc H hP h1 hi⟩
  have := path_nc H hP (i := x - 1) (j := i) (by omega) hi
  rwa [Nat.sub_add_cancel h0] at this

theorem nc1_pos (H : OM o) (N : ND o n) (hP : PathNC o n) {x g : ℕ} (h : IsG o n x g)
    (hp : 0 < o (x - 1) x (x + 1)) {i : ℕ} (hi : i + 1 < n) :
    ¬ Cr o (x - 1) g i (i + 1) ∧ ¬ Cr o x g i (i + 1) := by
  have hG := pg_of_isG H h hp
  obtain ⟨p1, p2⟩ := pnc H hP h.1 h.2.1 hi
  by_cases e1 : i = x
  · subst e1
    refine ⟨?_, fun hc => (hc.ne H).1 rfl⟩
    obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, or, ig, mn⟩ := hG
    (apply d_ag_bc H N (i - 1) i (i + 1) g <;> first | assumption | omega)
  by_cases e2 : i + 1 = x
  · subst e2
    exact ⟨fun hc => (hc.ne H).1 (by simp), fun hc => (hc.ne H).2.1 rfl⟩
  exact hG.F H N (by omega) hi e1 e2 p1 p2

theorem nc1 (H : OM o) (N : ND o n) (hP : PathNC o n) {x g : ℕ} (h : IsG o n x g) {i : ℕ}
    (hi : i + 1 < n) : ¬ Cr o (x - 1) g i (i + 1) ∧ ¬ Cr o x g i (i + 1) := by
  rcases sgn_x N h.1 h.2.1 with hp | hp
  · exact nc1_pos H N hP h hp hi
  · have := nc1_pos H.mirror N.mirror (pathNC_mirror hP) (isG_mirror.mpr h) hp hi
    simpa only [cr_mirror] using this

/-- existence of the first vertex -/
theorem ex_pos (H : OM o) (N : ND o n) {x : ℕ} (h : Bk o n x) (hp : 0 < o (x - 1) x (x + 1)) :
    ∃ g, IsG o n x g := by
  obtain ⟨h0, h1, z, hz, hzi⟩ := h
  let Q := (Finset.range n).filter fun t => In o t (x - 1) x (x + 1)
  have hQ : ∀ t, t ∈ Q ↔ t < n ∧ In o t (x - 1) x (x + 1) := fun t => by simp [Q]
  obtain ⟨t, htQ, hm⟩ := exists_first Q ⟨z, (hQ z).mpr ⟨hz, hzi⟩⟩ (fun p q => 0 < o (x - 1) p q)
    (fun p hp' q hq r hr h2 h3 => by
      obtain ⟨p1, p2⟩ := (hQ p).mp hp'
      obtain ⟨q1, q2⟩ := (hQ q).mp hq
      obtain ⟨r1, r2⟩ := (hQ r).mp hr
      have p3 := (in_pos H p2 hp).1
      have q3 := (in_pos H q2 hp).1
      have r3 := (in_pos H r2 hp).1
      obtain ⟨a1, a2, a3⟩ := ne_of_pos H h2.ne'
      obtain ⟨b1, b2, b3⟩ := ne_of_pos H h3.ne'
      obtain ⟨c1, c2, _⟩ := in_ne H p2
      obtain ⟨d1, d2, _⟩ := in_ne H q2
      obtain ⟨e1, e2, _⟩ := in_ne H r2
      have hpr : p ≠ r := by
        rintro rfl; have := H.sbP h2; linarith
      (apply tr_hp H N (x - 1) p q r x <;> first | assumption | omega))
    (fun p _ h => by simp [H.self3] at h)
  obtain ⟨t1, t2⟩ := (hQ t).mp htQ
  refine ⟨t, h0, h1, t1, t2, fun w hw hwi hne => mul_pos hp ?_⟩
  obtain ⟨c1, _, _⟩ := in_ne H t2
  obtain ⟨d1, _, _⟩ := in_ne H hwi
  rcases lt_or_gt_of_ne (N (x - 1) t w (by omega) t1 hw c1 d1 (Ne.symm hne)) with h2 | h2
  · exact absurd (H.sbN h2) (hm w ((hQ w).mpr ⟨hw, hwi⟩))
  · exact h2

theorem bk_mirror {x : ℕ} : Bk (fun a b c => - o a b c) n x ↔ Bk o n x := by
  unfold Bk; simp only [in_mirror]

theorem ex (H : OM o) (N : ND o n) {x : ℕ} (h : Bk o n x) : ∃ g, IsG o n x g := by
  rcases sgn_x N h.1 h.2.1 with hp | hp
  · exact ex_pos H N h hp
  · obtain ⟨g, hg⟩ := ex_pos H.mirror N.mirror (bk_mirror.mpr h) hp
    exact ⟨g, isG_mirror.mp hg⟩

theorem free (H : OM o) (N : ND o n) (hP : PathNC o n) {x : ℕ} (h0 : 0 < x) (h1 : x + 1 < n)
    (h : ¬ Bk o n x) {i : ℕ} (hi : i + 1 < n) : ¬ Cr o (x - 1) (x + 1) i (i + 1) := by
  intro hc
  obtain ⟨m1, m2, m3, m4, _, m6⟩ := hc.ne H
  obtain ⟨p1, p2⟩ := pnc H hP h0 h1 hi
  have q1 : ¬ Cr o x (x - 1) i (i + 1) := fun h => p1 (h.swapL H)
  have r1 : ¬ In o i x (x - 1) (x + 1) := fun h2 => h ⟨h0, h1, i, by omega, h2.flip H⟩
  have r2 : ¬ In o (i + 1) x (x - 1) (x + 1) := fun h2 => h ⟨h0, h1, i + 1, hi, h2.flip H⟩
  (apply side_end H N x (x - 1) (x + 1) i (i + 1) <;> first | assumption | omega)

theorem emp_pos (H : OM o) (N : ND o n) {a b c g z : ℕ} (h : PG o n a b c g) (hz : z < n) :
    ¬ In o z a b g := by
  obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, or, ig, mn⟩ := h
  intro hi
  have nz := mn z hz
  obtain ⟨m1, m2, m3⟩ := in_ne H hi
  have p := in_pos H ig or
  have hcz : c ≠ z := by
    rintro rfl
    have := in_pos H hi p.1
    have h2 := H.sbP this.2.1
    linarith [p.2.1]
  (apply d_empty H N a b c g z <;> first | assumption | omega)

theorem emp (H : OM o) (N : ND o n) {x g : ℕ} (h : IsG o n x g) {z : ℕ} (hz : z < n) :
    ¬ In o z (x - 1) x g := by
  rcases sgn_x N h.1 h.2.1 with hp | hp
  · exact emp_pos H N (pg_of_isG H h hp) hz
  · have := emp_pos H.mirror N.mirror (pg_of_isG H.mirror (isG_mirror.mpr h) hp) hz
    simpa only [in_mirror] using this

/-- D3 at both triangles forces opposite orientations; then `two_core` applies. -/
theorem two_pos (H : OM o) (N : ND o n) (hP : PathNC o n) {x x' g : ℕ} (h : IsG o n x g)
    (h' : IsG o n x' g) (hx : x + 1 < x') (hp : 0 < o (x - 1) x (x + 1)) : False := by
  have hn := h'.2.1
  have hx0 := h.1
  have hG := pg_of_isG H h hp
  obtain ⟨c1, c3⟩ := pnc H hP h.1 h.2.1 (i := x' - 1) (by omega)
  obtain ⟨c2, c4⟩ := pnc H hP h.1 h.2.1 hn
  rw [Nat.sub_add_cancel h'.1] at c1 c3
  obtain ⟨k1, k2⟩ := nc1 H N hP h' (i := x - 1) (by omega)
  obtain ⟨k3, k4⟩ := nc1 H N hP h' (i := x) (by omega)
  obtain ⟨l1, l2⟩ := nc1 H N hP h (i := x' - 1) (by omega)
  obtain ⟨l3, l4⟩ := nc1 H N hP h (i := x') hn
  rw [Nat.sub_add_cancel h.1] at k1 k2
  rw [Nat.sub_add_cancel h'.1] at l1 l2
  obtain ⟨m1, m2, m3⟩ := in_ne H h'.2.2.2.1
  have r1 := hG.far H N (u := x' - 1) (by omega) (by omega) (by omega) m1
    (fun h => k1 (h.swapL H)) (fun h => k3 (h.swapL H))
  have r2 := hG.far H N (u := x') (by omega) (by omega) (by omega) m2
    (fun h => k2 (h.swapL H)) (fun h => k4 (h.swapL H))
  rcases sgn_x N h'.1 hn with hq | hq
  · have := (pg_of_isG H h' hq).far H N (u := x - 1) (by omega) (by omega) (by omega) hG.ag
      (fun h => l1 (h.swapL H)) (fun h => l3 (h.swapL H))
    have h2 := H.scP r1
    linarith
  · have hG' := pg_of_isG H.mirror (isG_mirror.mpr h') hq
    have r3 := hG'.far H.mirror N.mirror (u := x) (by omega) (by omega) (by omega) hG.bg
      (fun h => l2 ((cr_mirror.mp h).swapL H)) (fun h => l4 ((cr_mirror.mp h).swapL H))
    have nf := hG.mn (x' + 1) hn
    have mc := hG'.mn (x + 1) h.2.1
    obtain ⟨p1, p2, p3⟩ := in_pos H hG.ig hp
    obtain ⟨q1, q2, q3⟩ := in_pos H.mirror hG'.ig hq
    simp only [Left.neg_pos_iff, Left.neg_neg_iff] at r3 mc q1 q2 q3
    obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, -, -, -⟩ := hG
    by_cases e1 : x' - 1 = x + 1
    · rw [e1] at r3
      have := H.cyP p2
      linarith
    · (apply two_core H N (x - 1) x (x + 1) g (x' - 1) x' (x' + 1) <;> first | assumption | omega)

theorem two (H : OM o) (N : ND o n) (hP : PathNC o n) {x x' g : ℕ} (h : IsG o n x g)
    (h' : IsG o n x' g) : x' ≤ x + 1 := by
  by_contra hx
  push Not at hx
  rcases sgn_x N h.1 h.2.1 with hp | hp
  · exact two_pos H N hP h h' hx hp
  · exact two_pos H.mirror N.mirror (pathNC_mirror hP) (isG_mirror.mpr h) (isG_mirror.mpr h') hx hp

/-- a segment not crossed by the path and not ending at `x` crosses no chord of `x` -/
theorem chord (H : OM o) (N : ND o n) {x g u w a : ℕ} (h : IsG o n x g) (hu : u < n) (hw : w < n)
    (ub : u ≠ x) (wb : w ≠ x) (hf : ∀ i, i + 1 < n → ¬ Cr o u w i (i + 1)) (ha : a = x - 1 ∨ a = x) :
    ¬ Cr o a g u w := by
  have q1 : ¬ Cr o (x - 1) x u w := fun h1 => by
    have := hf (x - 1) (by have := h.2.1; omega)
    rw [Nat.sub_add_cancel h.1] at this
    exact this h1.symm
  have q2 : ¬ Cr o x (x + 1) u w := fun h1 => hf x h.2.1 h1.symm
  have key : ¬ Cr o (x - 1) g u w ∧ ¬ Cr o x g u w := by
    rcases sgn_x N h.1 h.2.1 with hp | hp
    · exact (pg_of_isG H h hp).F H N hu hw ub wb q1 q2
    · have := (pg_of_isG H.mirror (isG_mirror.mpr h) hp).F H.mirror N.mirror hu hw ub wb
        (fun h => q1 (cr_mirror.mp h)) (fun h => q2 (cr_mirror.mp h))
      simpa only [cr_mirror] using this
  rcases ha with rfl | rfl
  · exact key.1
  · exact key.2

/-- `x` and `x'` cannot block each other when they are not adjacent -/
theorem mutual_pos (H : OM o) (N : ND o n) (hP : PathNC o n) {x x' : ℕ} (h : IsG o n x x')
    (h' : IsG o n x' x) (hx : x + 1 < x') (hp : 0 < o (x - 1) x (x + 1)) : False := by
  have hn := h'.2.1
  have h0 := h.1
  have hG := pg_of_isG H h hp
  obtain ⟨c1, c3⟩ := pnc H hP h.1 h.2.1 (i := x' - 1) (by omega)
  obtain ⟨c2, c4⟩ := pnc H hP h.1 h.2.1 hn
  rw [Nat.sub_add_cancel h'.1] at c1 c3
  have f1 := hG.far H N (u := x' - 1) (by omega) (by omega) (by omega) (by omega)
    (fun h => c1 (h.symm.swapR H)) (fun h => c3 (h.symm.swapR H))
  have f2 := hG.far H N (u := x' + 1) hn (by omega) (by omega) (by omega)
    (fun h => c2 h.symm) (fun h => c4 h.symm)
  have f3 := hG.near H N
  have hi := h'.2.2.2.1
  (apply d_mutual H N (x - 1) x x' (x' - 1) (x' + 1) <;> first | assumption | omega)

theorem nc2 (H : OM o) (N : ND o n) (hP : PathNC o n) {x x' g g' a a' : ℕ} (h : IsG o n x g)
    (h' : IsG o n x' g') (hx : x + 1 < x') (ha : a = x - 1 ∨ a = x) (ha' : a' = x' - 1 ∨ a' = x') :
    ¬ Cr o a g a' g' := by
  intro hc
  have hn := h'.2.1
  have h0 := h.1
  have f1 : ∀ i, i + 1 < n → ¬ Cr o a g i (i + 1) := fun i hi => by
    rcases ha with rfl | rfl
    · exact (nc1 H N hP h hi).1
    · exact (nc1 H N hP h hi).2
  have f2 : ∀ i, i + 1 < n → ¬ Cr o a' g' i (i + 1) := fun i hi => by
    rcases ha' with rfl | rfl
    · exact (nc1 H N hP h' hi).1
    · exact (nc1 H N hP h' hi).2
  have e1 : g' = x := by
    by_contra hne
    exact chord H N h (by omega) h'.2.2.1 (by omega) hne f2 ha hc
  have e2 : g = x' := by
    by_contra hne
    exact chord H N h' (by omega) h.2.2.1 (by omega) hne f1 ha' hc.symm
  subst e1 e2
  rcases sgn_x N h.1 h.2.1 with hp | hp
  · exact mutual_pos H N hP h h' hx hp
  · exact mutual_pos H.mirror N.mirror (pathNC_mirror hP) (isG_mirror.mpr h) (isG_mirror.mpr h') hx hp

/-- a vertex inside a triangle: every line through it has vertices on both sides (`s = 1` or `-1`) -/
theorem sides_aux (H : OM o) (N : ND o n) {a b c g u : ℕ} (h : PG o n a b c g) (hu : u < n)
    (hug : u ≠ g) {s : ℝ} (hs : s ≠ 0) (hcon : ∀ z < n, s * o u g z ≤ 0) : False := by
  obtain ⟨ha, hb, hc, hg, ab, ac, bc, ag, bg, cg, or, ig, mn⟩ := h
  obtain ⟨p1, p2, p3⟩ := in_pos H ig or
  have key : s * o u g a * o b c g + s * o u g b * o c a g + s * o u g c * o a b g = 0 := by
    have k := H.gp g u a b c
    rw [H.swap u g a, H.swap u g b, H.swap u g c, H.sb g c a, ← H.cyc g b c, ← H.cyc g c a,
      ← H.cyc g a b] at k
    linear_combination -s * k
  have t1 := mul_nonpos_of_nonpos_of_nonneg (hcon a ha) p2.le
  have t2 := mul_nonpos_of_nonpos_of_nonneg (hcon b hb) p3.le
  have t3 := mul_nonpos_of_nonpos_of_nonneg (hcon c hc) p1.le
  have z1 : o u g a = 0 := by
    have : s * o u g a * o b c g = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right p2.ne')).resolve_left hs
  have z2 : o u g b = 0 := by
    have : s * o u g b * o c a g = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right p3.ne')).resolve_left hs
  by_cases e : u = a
  · exact N u g b hu hg hb hug (by omega) (by omega) z2
  · exact N u g a hu hg ha hug e (by omega) z1

theorem sides_pos (H : OM o) (N : ND o n) {a b c g u : ℕ} (h : PG o n a b c g) (hu : u < n)
    (hug : u ≠ g) : (∃ z < n, 0 < o u g z) ∧ ∃ z < n, o u g z < 0 := by
  constructor
  · by_contra hcon
    push Not at hcon
    exact sides_aux H N h hu hug one_ne_zero fun z hz => by linarith [hcon z hz]
  · by_contra hcon
    push Not at hcon
    exact sides_aux H N h hu hug (neg_ne_zero.mpr one_ne_zero) fun z hz => by linarith [hcon z hz]

theorem sides (H : OM o) (N : ND o n) {x g u : ℕ} (h : IsG o n x g) (hu : u < n) (hug : u ≠ g) :
    (∃ z < n, 0 < o u g z) ∧ ∃ z < n, o u g z < 0 := by
  rcases sgn_x N h.1 h.2.1 with hp | hp
  · exact sides_pos H N (pg_of_isG H h hp) hu hug
  · have := sides_pos H.mirror N.mirror (pg_of_isG H.mirror (isG_mirror.mpr h) hp) hu hug
    simp only [Left.neg_pos_iff, Left.neg_neg_iff] at this
    exact ⟨this.2, this.1⟩

end OMA.P156193.GF

namespace OMA.P156193

/-- LOCAL 3. The side conditions `g + 2 ≠ x`, `g' + 2 ≠ x'` of `nc2` are not needed. -/
theorem gfacts : GStmt := by
  intro o n H N hP
  exact ⟨fun x h => GF.ex H N h, fun x h0 h1 h i hi => GF.free H N hP h0 h1 h hi,
    fun x g h i hi => GF.nc1 H N hP h hi, fun x g h z hz => GF.emp H N h hz,
    fun x x' g h h' => GF.two H N hP h' h,
    fun x x' g g' a a' h h' hx _ _ ha ha' => GF.nc2 H N hP h h' hx ha ha',
    fun x g u h hu hug => GF.sides H N h hu hug⟩

end OMA.P156193

end

/-! ### Part: Extend -/

section

namespace OMA.P156193.Ext
open Classical
variable {o : ℕ → ℕ → ℕ → ℝ} {n : ℕ}

/-- a finite symmetric noncrossing edge set without loops -/
def Good (o : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ a b, (a, b) ∈ S → (b, a) ∈ S) ∧ (∀ a b, (a, b) ∈ S → a ≠ b) ∧
  ∀ a b c d, (a, b) ∈ S → (c, d) ∈ S → ¬ Cr o a b c d

/-- an uncrossed edge can be added -/
theorem good_insert (H : OM o) {S : Finset (ℕ × ℕ)} (hS : Good o S) {a b : ℕ} (hab : a ≠ b)
    (h : ∀ c d, (c, d) ∈ S → ¬ Cr o a b c d) : Good o (insert (a, b) (insert (b, a) S)) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have mem : ∀ p q, (p, q) ∈ insert (a, b) (insert (b, a) S) ↔
      ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∨ (p, q) ∈ S := fun p q => by
    simp only [Finset.mem_insert, Prod.mk.injEq, or_assoc]
  have h' : ∀ p q c d, ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) → (c, d) ∈ S → ¬ Cr o p q c d := by
    rintro p q c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hcd hc
    · exact h c d hcd hc
    · exact h c d hcd (hc.swapL H)
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, fun p q c d hpq hcd hc => ?_⟩
  · rcases (mem p q).mp hpq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hm
    · exact (mem _ _).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))
    · exact (mem _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact (mem _ _).mpr (Or.inr (h1 p q hm))
  · rcases (mem p q).mp hpq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hm
    · exact hab
    · exact hab.symm
    · exact h2 p q hm
  · rcases (mem p q).mp hpq with e1 | m1 <;> rcases (mem c d).mp hcd with e2 | m2
    · obtain ⟨n1, n2, n3, n4, _, _⟩ := hc.ne H
      omega
    · exact h' p q c d e1 m2 hc
    · exact h' c d p q e2 m1 hc.symm
    · exact h3 p q c d m1 m2 hc

end OMA.P156193.Ext

namespace OMA.P156193
open Ext Classical

/-- LOCAL 1 -/
theorem extend : ExtendStmt := by
  intro o n R H hsym hlt hnc
  let P := Finset.range n ×ˢ Finset.range n
  have hP : ∀ a b, (a, b) ∈ P ↔ a < n ∧ b < n := fun a b => by simp [P]
  let F := P.powerset.filter (Good o)
  have hF : ∀ S, S ∈ F ↔ S ⊆ P ∧ Good o S := fun S => by simp [F]
  let S0 := P.filter fun p => R p.1 p.2
  have hS0 : ∀ a b, (a, b) ∈ S0 ↔ R a b := fun a b => by
    simp only [S0, Finset.mem_filter, hP]
    exact ⟨fun h => h.2, fun h => ⟨⟨(hlt a b h).1, (hlt b a (hsym a b h)).1⟩, h⟩⟩
  have h0 : S0 ∈ F := (hF S0).mpr ⟨Finset.filter_subset _ _,
    fun a b h => (hS0 b a).mpr (hsym a b ((hS0 a b).mp h)),
    fun a b h => (hlt a b ((hS0 a b).mp h)).2,
    fun a b c d h h' => hnc a b c d ((hS0 a b).mp h) ((hS0 c d).mp h')⟩
  obtain ⟨S, hle, hSF, hmax⟩ := F.exists_le_maximal h0
  obtain ⟨hsub, hgood⟩ := (hF S).mp hSF
  refine ⟨fun a b => (a, b) ∈ S, ⟨fun h => hgood.1 _ _ h, fun h => ((hP _ _).mp (hsub h)).1,
    fun h => hgood.2.1 _ _ h, fun h h' => hgood.2.2 _ _ _ _ h h', ?_⟩,
    fun a b h => hle ((hS0 a b).mpr h)⟩
  intro a b ha hb hab h
  have h1 : insert (a, b) (insert (b, a) S) ∈ F := by
    refine (hF _).mpr ⟨?_, good_insert H hgood hab h⟩
    exact Finset.insert_subset ((hP a b).mpr ⟨ha, hb⟩)
      (Finset.insert_subset ((hP b a).mpr ⟨hb, ha⟩) hsub)
  have h2 : S ≤ insert (a, b) (insert (b, a) S) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  exact hmax h1 h2 (Finset.mem_insert_self _ _)

end OMA.P156193

end

/-! ### Part: Count -/

section

/-!
# Module Count: triangle counts for a maximal noncrossing edge set

Every empty triangle is charged to its vertex with middle abscissa, together with the side (above/below the
opposite edge); every hull edge is charged to its left endpoint, together with the side without vertices.  No
slot is charged twice, so (number of triangles) + (number of hull edges) is at most `2 n`.  Counting the
incidences of path edges and triangles gives the second inequality.
-/

namespace OMA.P156193.Cnt
open Classical

variable {X Y : ℕ → ℝ} {n : ℕ} {T : ℕ → ℕ → Prop}

/-- ordinates, reflected for the second side -/
def Ys (Y : ℕ → ℝ) (s : Bool) (i : ℕ) : ℝ := if s then Y i else - Y i

theorem det_true (X Y : ℕ → ℝ) : det X (Ys Y true) = det X Y := by
  funext a b c; simp [det, Ys]
theorem det_false (X Y : ℕ → ℝ) : det X (Ys Y false) = fun a b c => - det X Y a b c := by
  funext a b c; simp only [det, Ys, Bool.false_eq_true, if_false]; ring

theorem nd_s (N : ND (det X Y) n) (s : Bool) : ND (det X (Ys Y s)) n := by
  cases s
  · rw [det_false]; exact N.mirror
  · rw [det_true]; exact N
theorem tg_s (hT : Tg (det X Y) n T) (s : Bool) : Tg (det X (Ys Y s)) n T := by
  cases s
  · rw [det_false]; exact hT.mirror
  · rw [det_true]; exact hT
theorem tri_s (s : Bool) {a b c : ℕ} : Tri (det X (Ys Y s)) n T a b c ↔ Tri (det X Y) n T a b c := by
  cases s
  · rw [det_false]; exact tri_mirror
  · rw [det_true]
/-- the side is determined by the sign -/
theorem side_eq {s s' : Bool} {a b c : ℕ} (h : 0 < det X (Ys Y s) a b c) (h' : 0 < det X (Ys Y s') a b c) :
    s = s' := by
  cases s <;> cases s' <;> simp only [det_true, det_false] at h h' <;> first | rfl | linarith

/-- the open angle of an empty triangle contains no edge -/
theorem no_inner {o : ℕ → ℕ → ℕ → ℝ} (H : OM o) (N : ND o n) (hT : Tg o n T) {q p r s : ℕ}
    (ht : Tri o n T q p r) (h0 : 0 < o q p r) (hs : T q s) (h1 : 0 < o q p s) (h2 : 0 < o q s r) :
    False := by
  have hps : p ≠ s := (ne_of_pos H h1.ne').2.2
  have hsr : s ≠ r := (ne_of_pos H h2.ne').2.2
  have hs' := hT.rt hs
  rcases lt_or_gt_of_ne (N p r s (hT.rt ht.1) (hT.rt ht.2.1) hs' (hT.ne ht.2.1) hps hsr.symm) with h3 | h3
  · exact hT.nc hs ht.2.1 ⟨mul_neg_of_neg_of_pos (H.sbP h1) h2, mul_neg_of_pos_of_neg (H.cyP h0) h3⟩
  · exact ht.2.2.2 s hs' (Or.inl ⟨h1, h3, H.ccP h2⟩)

/-- the triangle above (or below) whose opposite edge `q` lies is unique -/
theorem opp_uniq (N : ND (det X Y) n) (hT : Tg (det X Y) n T) {q p r p' r' : ℕ}
    (h1 : Tri (det X Y) n T q p r) (h2 : Tri (det X Y) n T q p' r') (a1 : X p < X q) (a2 : X q < X r)
    (b1 : X p' < X q) (b2 : X q < X r') (h3 : 0 < det X Y q p r) (h4 : 0 < det X Y q p' r') :
    p = p' ∧ r = r' := by
  have H := det_OM X Y
  have key : ∀ {p r p' r' : ℕ}, Tri (det X Y) n T q p r → T q p' → T q r' → X p < X q → X q < X r →
      X p' < X q → X q < X r' → 0 < det X Y q p r →
      ¬ 0 < det X Y q p p' ∧ ¬ 0 < det X Y q r' r := by
    intro p r p' r' h1 h2 h2' a1 a2 b1 b2 h3
    have p1 := sub_pos.mpr a1
    have p2 := sub_pos.mpr a2
    have p3 := sub_pos.mpr b1
    have p4 := sub_pos.mpr b2
    constructor
    · intro h
      refine no_inner H N hT h1 h3 h2 h ?_
      have e : (X q - X p) * det X Y q p' r =
          (X q - X p') * det X Y q p r + (X r - X q) * det X Y q p p' := by unfold det; ring
      have h5 : 0 < (X q - X p) * det X Y q p' r := by
        rw [e]; exact add_pos (mul_pos p3 h3) (mul_pos p2 h)
      exact (pos_iff_pos_of_mul_pos h5).mp p1
    · intro h
      refine no_inner H N hT h1 h3 h2' ?_ h
      have e : (X r - X q) * det X Y q p r' =
          (X r' - X q) * det X Y q p r + (X q - X p) * det X Y q r' r := by unfold det; ring
      have h5 : 0 < (X r - X q) * det X Y q p r' := by
        rw [e]; exact add_pos (mul_pos p4 h3) (mul_pos p1 h)
      exact (pos_iff_pos_of_mul_pos h5).mp p2
  have k1 := key h1 h2.1 h2.2.2.1 a1 a2 b1 b2 h3
  have k2 := key h2 h1.1 h1.2.2.1 b1 b2 a1 a2 h4
  have hq := hT.lt h1.1
  constructor
  · by_contra hne
    have := N q p p' hq (hT.rt h1.1) (hT.rt h2.1) (hT.ne h1.1) (hT.ne h2.1) hne
    rcases lt_or_gt_of_ne this with h | h
    · exact k2.1 (H.sbN h)
    · exact k1.1 h
  · by_contra hne
    have := N q r r' hq (hT.rt h1.2.2.1) (hT.rt h2.2.2.1) (hT.ne h1.2.2.1) (hT.ne h2.2.2.1) hne
    rcases lt_or_gt_of_ne this with h | h
    · exact k1.2 (H.sbN h)
    · exact k2.2 h

/-- triangle `t` is charged to the slot `q` -/
def RT (X Y : ℕ → ℝ) (n : ℕ) (T : ℕ → ℕ → Prop) (t : ℕ × ℕ × ℕ) (q : ℕ × Bool) : Prop :=
  ∃ p r, X p < X q.1 ∧ X q.1 < X r ∧ Tri (det X (Ys Y q.2)) n T q.1 p r ∧
    0 < det X (Ys Y q.2) q.1 p r ∧ ({t.1, t.2.1, t.2.2} : Finset ℕ) = {q.1, p, r}

/-- hull edge `e` is charged to the slot `q` -/
def RH (X Y : ℕ → ℝ) (n : ℕ) (e : ℕ × ℕ) (q : ℕ × Bool) : Prop :=
  ∃ b, X q.1 < X b ∧ b < n ∧ q.1 < n ∧ (e = (q.1, b) ∨ e = (b, q.1)) ∧
    ∀ z < n, ¬ det X (Ys Y q.2) q.1 b z < 0

/-- one of the two sides is empty -/
def Hull (X Y : ℕ → ℝ) (n a b : ℕ) : Prop :=
  (∀ z < n, ¬ 0 < det X Y a b z) ∨ ∀ z < n, ¬ det X Y a b z < 0

theorem tri_slot (hX : XInj X n) (N : ND (det X Y) n) (hT : Tg (det X Y) n T) {a b c : ℕ}
    (h : Tri (det X Y) n T a b c) : ∃ q : ℕ × Bool, q.1 < n ∧ RT X Y n T (a, b, c) q := by
  have H := det_OM X Y
  have fin : ∀ p q r, X p < X q → X q < X r → Tri (det X Y) n T q p r →
      ({a, b, c} : Finset ℕ) = {q, p, r} → ∃ q : ℕ × Bool, q.1 < n ∧ RT X Y n T (a, b, c) q := by
    intro p q r h1 h2 h3 h4
    rcases h3.sgn H N hT with h5 | h5
    · exact ⟨(q, false), hT.lt h3.1, p, r, h1, h2, (tri_s false).mpr h3,
        by simp only [det_false]; linarith, h4⟩
    · exact ⟨(q, true), hT.lt h3.1, p, r, h1, h2, (tri_s true).mpr h3, by simp only [det_true]; exact h5, h4⟩
  have ha := hT.lt h.1; have hb := hT.rt h.1; have hc := hT.rt h.2.1
  have t2 := h.rot hT
  have t3 := t2.rot hT
  rcases lt_or_gt_of_ne (hX a b ha hb (hT.ne h.1)) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hX b c hb hc (hT.ne h.2.1)) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (hX a c ha hc (hT.ne h.2.2.1)) with h3 | h3
  · exact fin a b c h1 h2 (h.flip H hT) (by ext; simp; tauto)
  · linarith
  · exact fin a c b h3 h2 (t3) (by ext; simp; tauto)
  · exact fin c a b h3 h1 (t3.flip H hT) (by ext; simp; tauto)
  · exact fin b a c h1 h3 h (by ext; simp)
  · exact fin b c a h2 h3 (t2.flip H hT) (by ext; simp; tauto)
  · linarith
  · exact fin c b a h2 h1 t2 (by ext; simp; tauto)

theorem hull_slot (hX : XInj X n) (hT : Tg (det X Y) n T) {a b : ℕ} (h : T a b) (hh : Hull X Y n a b) :
    ∃ q : ℕ × Bool, q.1 < n ∧ RH X Y n (a, b) q := by
  have H := det_OM X Y
  have ha := hT.lt h; have hb := hT.rt h
  rcases lt_or_gt_of_ne (hX a b ha hb (hT.ne h)) with h1 | h1 <;> rcases hh with h2 | h2
  · refine ⟨(a, false), ha, b, h1, hb, ha, Or.inl rfl, fun z hz h3 => h2 z hz ?_⟩
    simp only [det_false] at h3; linarith
  · refine ⟨(a, true), ha, b, h1, hb, ha, Or.inl rfl, fun z hz h3 => h2 z hz ?_⟩
    simp only [det_true] at h3; exact h3
  · refine ⟨(b, true), hb, a, h1, ha, hb, Or.inr rfl, fun z hz h3 => h2 z hz ?_⟩
    simp only [det_true] at h3; exact H.saN h3
  · refine ⟨(b, false), hb, a, h1, ha, hb, Or.inr rfl, fun z hz h3 => h2 z hz ?_⟩
    simp only [det_false] at h3; exact H.saP (by linarith)

theorem sorted_eq {a b c a' b' c' : ℕ} (h1 : a < b) (h2 : b < c) (h1' : a' < b') (h2' : b' < c')
    (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have m := fun x => Finset.ext_iff.mp h x
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have m1 := (m a).mp (by simp)
  have m2 := (m b).mp (by simp)
  have m3 := (m c).mp (by simp)
  omega

theorem slot_tt (N : ND (det X Y) n) (hT : Tg (det X Y) n T) {t t' : ℕ × ℕ × ℕ} {q : ℕ × Bool}
    (h : RT X Y n T t q) (h' : RT X Y n T t' q) (s1 : t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (s2 : t'.1 < t'.2.1 ∧ t'.2.1 < t'.2.2) : t = t' := by
  obtain ⟨p, r, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨p', r', h1', h2', h3', h4', h5'⟩ := h'
  obtain ⟨rfl, rfl⟩ := opp_uniq (nd_s N q.2) (tg_s hT q.2) h3 h3' h1 h2 h1' h2' h4 h4'
  obtain ⟨e1, e2, e3⟩ := sorted_eq s1.1 s1.2 s2.1 s2.2 (h5.trans h5'.symm)
  exact Prod.ext e1 (Prod.ext e2 e3)

theorem slot_th (hT : Tg (det X Y) n T) {t : ℕ × ℕ × ℕ} {e : ℕ × ℕ} {q : ℕ × Bool}
    (h : RT X Y n T t q) (h' : RH X Y n e q) : False := by
  obtain ⟨p, r, h1, h2, h3, h4, _⟩ := h
  obtain ⟨b, h5, _, _, _, h6⟩ := h'
  have hT' := tg_s hT q.2
  have k1 := h6 p (hT'.rt h3.1)
  have k2 := h6 r (hT'.rt h3.2.1)
  push Not at k1 k2
  have e : (X b - X q.1) * det X (Ys Y q.2) q.1 p r =
      (X p - X q.1) * det X (Ys Y q.2) q.1 b r - (X r - X q.1) * det X (Ys Y q.2) q.1 b p := by
    unfold det; ring
  have l1 := mul_pos (sub_pos.mpr h5) h4
  have l2 := mul_nonneg (sub_nonneg.mpr h1.le) k2
  have l3 := mul_nonneg (sub_nonneg.mpr h2.le) k1
  nlinarith

theorem slot_hh (N : ND (det X Y) n) {e e' : ℕ × ℕ} {q : ℕ × Bool}
    (h : RH X Y n e q) (h' : RH X Y n e' q) (s1 : e.1 < e.2) (s2 : e'.1 < e'.2) : e = e' := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨b', h1', h2', _, h4', h5'⟩ := h'
  have hb : b = b' := by
    by_contra hne
    have H := det_OM X (Ys Y q.2)
    have k := nd_s N q.2 q.1 b b' h3 h2 h2' (fun e => by rw [← e] at h1; exact lt_irrefl _ h1)
      (fun e => by rw [← e] at h1'; exact lt_irrefl _ h1') hne
    rcases lt_or_gt_of_ne k with k | k
    · exact h5 b' h2' k
    · exact h5' b h2 (H.sbP k)
  subst hb
  rcases h4 with rfl | rfl <;> rcases h4' with rfl | rfl <;> simp only at s1 s2 ⊢
  · omega
  · omega

/-- triangles and hull edges together: at most `2 n` -/
theorem bound1 (hX : XInj X n) (N : ND (det X Y) n) (hT : Tg (det X Y) n T) (S : Finset (ℕ × ℕ × ℕ))
    (E : Finset (ℕ × ℕ))
    (hS : ∀ t ∈ S, (t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧ Tri (det X Y) n T t.1 t.2.1 t.2.2)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ T e.1 e.2 ∧ Hull X Y n e.1 e.2) : S.card + E.card ≤ 2 * n := by
  have := Finset.card_le_card_of_forall_subsingleton (s := S.disjSum E)
    (t := Finset.range n ×ˢ (Finset.univ : Finset Bool))
    (fun a q => Sum.elim (fun t => RT X Y n T t q) (fun e => RH X Y n e q) a) ?_ ?_
  · rw [Finset.card_disjSum, Finset.card_product, Finset.card_range, Finset.card_univ,
      Fintype.card_bool] at this
    omega
  · intro a ha
    rcases Finset.mem_disjSum.mp ha with ⟨t, ht, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨q, h1, h2⟩ := tri_slot hX N hT (hS t ht).2
      exact ⟨q, Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_univ _⟩, h2⟩
    · obtain ⟨q, h1, h2⟩ := hull_slot hX hT (hE e he).2.1 (hE e he).2.2
      exact ⟨q, Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_univ _⟩, h2⟩
  · rintro q _ a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rcases Finset.mem_disjSum.mp ha with ⟨t, ht, rfl⟩ | ⟨e, he, rfl⟩ <;>
      rcases Finset.mem_disjSum.mp hb with ⟨t', ht', rfl⟩ | ⟨e', he', rfl⟩
    · exact congrArg Sum.inl (slot_tt N hT ha' hb' (hS t ht).1 (hS t' ht').1)
    · exact (slot_th hT ha' hb').elim
    · exact (slot_th hT hb' ha').elim
    · exact congrArg Sum.inr (slot_hh N ha' hb' (hE e he).1 (hE e' he').1)

/-- incidences of path edges: every side of a path edge carries a triangle, unless it is a hull edge -/
theorem bound2 (hn : 3 ≤ n) (N : ND (det X Y) n) (hT : Tg (det X Y) n T) (hP : PathIn n T)
    (A B : Finset (ℕ × ℕ × ℕ)) (E : Finset (ℕ × ℕ))
    (hA : ∀ i c, i + 1 < c → Tri (det X Y) n T i (i + 1) c → (i, i + 1, c) ∈ A)
    (hB : ∀ i c, c < i → Tri (det X Y) n T c i (i + 1) → (c, i, i + 1) ∈ B)
    (hE : ∀ i, i + 1 < n → Hull X Y n i (i + 1) → (i, i + 1) ∈ E)
    (hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    2 * (n - 1) ≤ A.card + B.card + E.card := by
  have := Finset.card_le_card_of_forall_subsingleton
    (s := Finset.range (n - 1) ×ˢ (Finset.univ : Finset Bool)) (t := (A.disjSum B).disjSum E)
    (fun (i : ℕ × Bool) a => Sum.elim (Sum.elim
        (fun t : ℕ × ℕ × ℕ => i.1 = t.1 ∧ 0 < det X (Ys Y i.2) t.1 t.2.1 t.2.2)
        (fun t : ℕ × ℕ × ℕ => i.1 = t.2.1 ∧ 0 < det X (Ys Y i.2) t.2.1 t.2.2 t.1))
      (fun e : ℕ × ℕ => i.1 = e.1 ∧ ∀ z < n, ¬ 0 < det X (Ys Y i.2) e.1 e.2 z) a) ?_ ?_
  · rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_bool] at this
    omega
  · rintro ⟨i, s⟩ hi
    have hi : i + 1 < n := by
      have := Finset.mem_range.mp (Finset.mem_product.mp hi).1
      simp only at this; omega
    by_cases hz : ∃ z < n, 0 < det X (Ys Y s) i (i + 1) z
    · obtain ⟨z, hz, h⟩ := hz
      obtain ⟨v, h1, h2⟩ := apex_left (det_OM X (Ys Y s)) (nd_s N s) (tg_s hT s) (hP i hi) hz h
      have h3 := (tri_s s).mp h1
      have v1 := hT.ne h3.2.1
      have v2 := hT.ne h3.2.2.1
      rcases Nat.lt_or_ge (i + 1) v with h4 | h4
      · exact ⟨Sum.inl (Sum.inl (i, i + 1, v)), Finset.inl_mem_disjSum.mpr
          (Finset.inl_mem_disjSum.mpr (hA i v h4 h3)), rfl, h2⟩
      · exact ⟨Sum.inl (Sum.inr (v, i, i + 1)), Finset.inl_mem_disjSum.mpr
          (Finset.inr_mem_disjSum.mpr (hB i v (by omega) ((h3.rot hT).rot hT))), rfl, h2⟩
    · push Not at hz
      refine ⟨Sum.inr (i, i + 1), Finset.inr_mem_disjSum.mpr (hE i hi ?_), rfl,
        fun z hz' h => absurd h (not_lt.mpr (hz z hz'))⟩
      cases s
      · refine Or.inr fun z hz' h => ?_
        have := hz z hz'
        simp only [det_false] at this; linarith
      · refine Or.inl fun z hz' h => ?_
        have := hz z hz'
        simp only [det_true] at this; linarith
  · rintro a ha ⟨i, s⟩ ⟨_, h⟩ ⟨i', s'⟩ ⟨_, h'⟩
    rcases Finset.mem_disjSum.mp ha with ⟨b, hb, rfl⟩ | ⟨e, he, rfl⟩
    · rcases Finset.mem_disjSum.mp hb with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨h1, h2⟩ := h
        obtain ⟨h1', h2'⟩ := h'
        exact Prod.ext (h1.trans h1'.symm) (side_eq h2 h2')
      · obtain ⟨h1, h2⟩ := h
        obtain ⟨h1', h2'⟩ := h'
        exact Prod.ext (h1.trans h1'.symm) (side_eq h2 h2')
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨h1', h2'⟩ := h'
      refine Prod.ext (h1.trans h1'.symm) ?_
      obtain ⟨e1, e2, e3⟩ := hE' e he
      obtain ⟨z, hz, z1, z2⟩ : ∃ z < n, e.1 ≠ z ∧ e.2 ≠ z := by
        by_contra hcon
        push Not at hcon
        have a0 := hcon 0 (by omega)
        have a1 := hcon 1 (by omega)
        have a2 := hcon 2 (by omega)
        omega
      have k := N e.1 e.2 z e1 e2 hz e3 z1 z2
      have k1 := h2 z hz
      have k2 := h2' z hz
      simp only at k1 k2 ⊢
      cases s <;> cases s' <;> simp only [det_true, det_false] at k1 k2 <;>
        first | rfl | exact absurd (le_antisymm (by linarith) (by linarith)) k

theorem count_main : CountStmt := by
  intro X Y n T hn hX N hT hP
  set R := Finset.range n with hR
  set S : Finset (ℕ × ℕ × ℕ) := (R ×ˢ (R ×ˢ R)).filter fun p =>
    p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri (det X Y) n T p.1 p.2.1 p.2.2 with hS
  set E : Finset (ℕ × ℕ) := (R ×ˢ R).filter fun p =>
    p.1 < p.2 ∧ T p.1 p.2 ∧ Hull X Y n p.1 p.2 with hE
  have mS : ∀ t, t ∈ S ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ Tri (det X Y) n T t.1 t.2.1 t.2.2 := by
    intro t
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    have h3 := h.2.2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hT.lt h3.1), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hT.rt h3.1), Finset.mem_range.mpr (hT.rt h3.2.1)⟩⟩
  have mE : ∀ t, t ∈ E ↔ t.1 < t.2 ∧ T t.1 t.2 ∧ Hull X Y n t.1 t.2 := by
    intro t
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hT.lt h.2.1), Finset.mem_range.mpr (hT.rt h.2.1)⟩
  have b1 : S.card + E.card ≤ 2 * n := bound1 hX N hT S E
    (fun t ht => by have := (mS t).mp ht; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩) fun e he => (mE e).mp he
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((Nat.le_add_right _ _).trans b1)
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun t => (mS t).symm)
  set A := S.filter fun p => p.1 + 1 = p.2.1 with hA
  set B := S.filter fun p => p.2.1 + 1 = p.2.2 with hB
  set E1 := E.filter fun p => p.1 + 1 = p.2 with hE1
  set E2 := E.filter fun p => ¬ p.1 + 1 = p.2 with hE2
  set S0 := S.filter fun p => ¬ (p.1 + 1 = p.2.1 ∨ p.2.1 + 1 = p.2.2) with hS0
  have b2 : 2 * (n - 1) ≤ A.card + B.card + E1.card := by
    refine bound2 hn N hT hP A B E1 ?_ ?_ ?_ ?_
    · exact fun i c h1 h2 => Finset.mem_filter.mpr ⟨(mS _).mpr ⟨Nat.lt_succ_self _, h1, h2⟩, rfl⟩
    · exact fun i c h1 h2 => Finset.mem_filter.mpr ⟨(mS _).mpr ⟨h1, Nat.lt_succ_self _, h2⟩, rfl⟩
    · exact fun i h1 h2 => Finset.mem_filter.mpr ⟨(mE _).mpr ⟨Nat.lt_succ_self _, hP i h1, h2⟩, rfl⟩
    · intro e he
      have := (mE e).mp (Finset.mem_filter.mp he).1
      exact ⟨hT.lt this.2.1, hT.rt this.2.1, hT.ne this.2.1⟩
  have c1 : (A ∪ B).card + S0.card = S.card := by
    rw [hA, hB, ← Finset.filter_or, hS0]
    exact Finset.card_filter_add_card_filter_not _
  have c2 := Finset.card_union_add_card_inter A B
  have c3 : E1.card + E2.card = E.card := Finset.card_filter_add_card_filter_not _
  have hfin : {x : ℕ | 0 < x ∧ Tri (det X Y) n T (x - 1) x (x + 1)}.Finite :=
    (Set.finite_Iio n).subset fun x hx => hT.lt hx.2.2.1
  have c4 : (A ∩ B).card ≤ {x : ℕ | 0 < x ∧ Tri (det X Y) n T (x - 1) x (x + 1)}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun t => t.2.1) ?_ ?_ hfin
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp ht)
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
      have h5 := (Finset.mem_filter.mp h2).2
      have h6 := ((mS t).mp h3).2.2
      refine ⟨by omega, ?_⟩
      rw [show t.2.1 - 1 = t.1 by omega, h5]; exact h6
    · intro t ht t' ht' e
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp ht)
      obtain ⟨h1', h2'⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp ht')
      have k1 := (Finset.mem_filter.mp h1).2
      have k2 := (Finset.mem_filter.mp h2).2
      have k1' := (Finset.mem_filter.mp h1').2
      have k2' := (Finset.mem_filter.mp h2').2
      simp only at e k1 k2 k1' k2'
      exact Prod.ext (by omega) (Prod.ext e (by omega))
  have d1 : {p : ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ Tri (det X Y) n T p.1 p.2.1 p.2.2 ∧
      p.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.2.2}.ncard = S0.card := by
    rw [← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun t => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(mS t).mpr ⟨h1, h2, h3⟩, not_or.mpr ⟨h4, h5⟩⟩)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      obtain ⟨h3, h4, h5⟩ := (mS t).mp h1
      exact ⟨h3, h4, h5, not_or.mp h2⟩
  have d2 : {p : ℕ × ℕ | p.1 + 1 < p.2 ∧ T p.1 p.2 ∧ ((∀ z < n, ¬ 0 < det X Y p.1 p.2 z) ∨
      ∀ z < n, ¬ det X Y p.1 p.2 z < 0)}.ncard = E2.card := by
    rw [← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun t => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨h1, h2, h3⟩ := h
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(mE t).mpr ⟨by omega, h2, h3⟩, by omega⟩)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      obtain ⟨h3, h4, h5⟩ := (mE t).mp h1
      exact ⟨by omega, h4, h5⟩
  rw [d1, d2]
  omega

end OMA.P156193.Cnt

/-- LOCAL 2: triangle counts. -/
theorem OMA.P156193.count : OMA.P156193.CountStmt := OMA.P156193.Cnt.count_main

end

/-! ### Part: Bridge -/

section

open OMA.S_mo_156193 MO156193

namespace OMA.P156193.Bri

/-- If the lines through `ab` and `cd` meet in a point that is strictly inside `cd`, and `c` is not on
the line `ab`, then `c` and `d` are on different sides of the line `ab`. -/
theorem meet_sign {ax ay bx by' cx cy dx dy s u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (h0 : ax + s * (bx - ax) = cx + u * (dx - cx))
    (h1 : ay + s * (by' - ay) = cy + u * (dy - cy))
    (hne : (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax) ≠ 0) :
    ((bx - ax) * (cy - ay) - (by' - ay) * (cx - ax)) *
      ((bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)) < 0 := by
  have key : u * ((bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)) =
      - ((1 - u) * ((bx - ax) * (cy - ay) - (by' - ay) * (cx - ax))) := by
    linear_combination (by' - ay) * h0 - (bx - ax) * h1
  set P := (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax)
  set Q := (bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)
  have h2 : u * (P * Q) = - ((1 - u) * (P * P)) := by
    calc u * (P * Q) = P * (u * Q) := by ring
      _ = - ((1 - u) * (P * P)) := by rw [key]; ring
  have h3 : 0 < (1 - u) * (P * P) := mul_pos (by linarith) (mul_self_pos.mpr hne)
  by_contra h4
  have h5 : 0 ≤ u * (P * Q) := mul_nonneg hu0.le (not_lt.mp h4)
  linarith

/-- Conversely the sign changes give a common point (solve the 2x2 system). -/
theorem sign_meet {ax ay bx by' cx cy dx dy : ℝ}
    (h1 : ((bx - ax) * (cy - ay) - (by' - ay) * (cx - ax)) *
      ((bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)) < 0)
    (h2 : ((dx - cx) * (ay - cy) - (dy - cy) * (ax - cx)) *
      ((dx - cx) * (by' - cy) - (dy - cy) * (bx - cx)) < 0) :
    ∃ s u : ℝ, 0 < s ∧ s < 1 ∧ 0 < u ∧ u < 1 ∧
      ax + s * (bx - ax) = cx + u * (dx - cx) ∧ ay + s * (by' - ay) = cy + u * (dy - cy) := by
  have frac : ∀ P Q : ℝ, P * Q < 0 → P - Q ≠ 0 ∧ 0 < P / (P - Q) ∧ P / (P - Q) < 1 := by
    intro P Q h
    rcases mul_neg_iff.mp h with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · have h3 : 0 < P - Q := by linarith
      exact ⟨h3.ne', div_pos hP h3, (div_lt_one h3).mpr (by linarith)⟩
    · have h3 : P - Q < 0 := by linarith
      exact ⟨h3.ne, div_pos_of_neg_of_neg hP h3, (div_lt_one_of_neg h3).mpr (by linarith)⟩
  obtain ⟨n1, p1, q1⟩ := frac _ _ h1
  obtain ⟨n2, p2, q2⟩ := frac _ _ h2
  refine ⟨_, _, p2, q2, p1, q1, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- membership in an open segment of the plane, in coordinates -/
theorem mem_seg {a b p : Plane} : p ∈ openSegment ℝ a b ↔
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p 0 = a 0 + s * (b 0 - a 0) ∧ p 1 = a 1 + s * (b 1 - a 1) := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨s, h0, h1, by simp, by simp⟩
  · rintro ⟨s, h0, h1, h2, h3⟩
    refine ⟨s, ⟨h0, h1⟩, ?_⟩
    funext i
    fin_cases i
    · simpa using h2.symm
    · simpa using h3.symm

/-- orientation of three points of the plane -/
def dt (a b c : Plane) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem seg_iff {a b c d : Plane} (h1 : dt a b c ≠ 0) (h2 : dt c d a ≠ 0) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) ↔
      ¬ (dt a b c * dt a b d < 0 ∧ dt c d a * dt c d b < 0) := by
  rw [← not_iff_not, not_not, Set.not_disjoint_iff]
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨s, s0, s1, e0, e1⟩ := mem_seg.mp hp
    obtain ⟨u, u0, u1, e2, e3⟩ := mem_seg.mp hq
    exact ⟨meet_sign u0 u1 (e0.symm.trans e2) (e1.symm.trans e3) h1,
      meet_sign s0 s1 (e2.symm.trans e0) (e3.symm.trans e1) h2⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨s, u, s0, s1, u0, u1, e0, e1⟩ := sign_meet h3 h4
    refine ⟨![a 0 + s * (b 0 - a 0), a 1 + s * (b 1 - a 1)], mem_seg.mpr ⟨s, s0, s1, ?_, ?_⟩,
      mem_seg.mpr ⟨u, u0, u1, ?_, ?_⟩⟩
    · simp
    · simp
    · simpa using e0
    · simpa using e1

/-- two consecutive edges of a nondegenerate path have disjoint interiors -/
theorem seg_adj {a b c : Plane} (h : dt a b c ≠ 0) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ b c) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨s, s0, s1, e0, e1⟩ := mem_seg.mp hp
  obtain ⟨u, u0, u1, e2, e3⟩ := mem_seg.mp hq
  have h0 := e0.symm.trans e2
  have h1 := e1.symm.trans e3
  apply h
  have key : (1 - s) * dt a b c = 0 := by
    unfold dt
    linear_combination (c 0 - b 0) * h1 - (c 1 - b 1) * h0
  rcases mul_eq_zero.mp key with h2 | h2
  · linarith
  · exact h2

end OMA.P156193.Bri

namespace OMA.P156193

open Bri

theorem bridge : BridgeStmt := by
  intro N k x hx f hf
  have hdt : ∀ a b c : Fin (k + 1), a ≠ b → a ≠ c → b ≠ c → dt (x (f a)) (x (f b)) (x (f c)) ≠ 0 :=
    fun a b c h1 h2 h3 => hx.2 _ _ _ (fun h => h1 (hf h)) (fun h => h2 (hf h)) (fun h => h3 (hf h))
  have hdet : ∀ (a b c : ℕ) (ha : a < k + 1) (hb : b < k + 1) (hc : c < k + 1),
      det (px x f) (py x f) a b c = dt (x (f ⟨a, ha⟩)) (x (f ⟨b, hb⟩)) (x (f ⟨c, hc⟩)) := by
    intro a b c ha hb hc
    simp only [det, px, py, dt, dif_pos ha, dif_pos hb, dif_pos hc]
  have hfar : ∀ (i j : ℕ) (hi : i < k) (hj : j < k), i + 1 < j →
      (Disjoint (openSegment ℝ (x (f ⟨i, by omega⟩)) (x (f ⟨i + 1, by omega⟩)))
        (openSegment ℝ (x (f ⟨j, by omega⟩)) (x (f ⟨j + 1, by omega⟩))) ↔
      ¬ Cr (det (px x f) (py x f)) i (i + 1) j (j + 1)) := by
    intro i j hi hj hij
    rw [seg_iff (hdt _ _ _ (by simp) (by simp; omega) (by simp; omega))
      (hdt _ _ _ (by simp) (by simp; omega) (by simp; omega))]
    unfold Cr
    rw [hdet i (i + 1) j (by omega) (by omega) (by omega),
      hdet i (i + 1) (j + 1) (by omega) (by omega) (by omega),
      hdet j (j + 1) i (by omega) (by omega) (by omega),
      hdet j (j + 1) (i + 1) (by omega) (by omega) (by omega)]
  constructor
  · intro h i j hij hj
    refine (hfar i j (by omega) (by omega) hij).mp ?_
    exact h ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp; omega)
  · intro h
    have main : ∀ i j : Fin k, i < j →
        Disjoint (openSegment ℝ ((x ∘ f) i.castSucc) ((x ∘ f) i.succ))
          (openSegment ℝ ((x ∘ f) j.castSucc) ((x ∘ f) j.succ)) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i < j := hij
      rcases Nat.lt_or_ge (i + 1) j with h1 | h1
      · exact (hfar i j hi hj h1).mpr (h i j h1 (by omega))
      · obtain rfl : j = i + 1 := by omega
        exact seg_adj (hdt ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 1 + 1, by omega⟩
          (by simp) (by simp; omega) (by simp))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact main i j h1
    · exact (main j i h1).symm

end OMA.P156193

end

/-! ### Part: Walls -/

section

namespace OMA.P156193.Wal

/-- If the lines through `ab` and `cd` meet in a point that is strictly inside `cd`, and `c` is not on
the line `ab`, then `c` and `d` are on different sides of the line `ab`. -/
theorem meet_sign {ax ay bx by' cx cy dx dy s u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (h0 : ax + s * (bx - ax) = cx + u * (dx - cx))
    (h1 : ay + s * (by' - ay) = cy + u * (dy - cy))
    (hne : (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax) ≠ 0) :
    ((bx - ax) * (cy - ay) - (by' - ay) * (cx - ax)) *
      ((bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)) < 0 := by
  have key : u * ((bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)) =
      - ((1 - u) * ((bx - ax) * (cy - ay) - (by' - ay) * (cx - ax))) := by
    linear_combination (by' - ay) * h0 - (bx - ax) * h1
  set P := (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax)
  set Q := (bx - ax) * (dy - ay) - (by' - ay) * (dx - ax)
  have h2 : u * (P * Q) = - ((1 - u) * (P * P)) := by
    calc u * (P * Q) = P * (u * Q) := by ring
      _ = - ((1 - u) * (P * P)) := by rw [key]; ring
  have h3 : 0 < (1 - u) * (P * P) := mul_pos (by linarith) (mul_self_pos.mpr hne)
  by_contra h4
  have h5 : 0 ≤ u * (P * Q) := mul_nonneg hu0.le (not_lt.mp h4)
  linarith

/-- the point of the edge `i,i+1` at an abscissa strictly inside, as a convex combination -/
theorem spn_param {X : ℕ → ℝ} (Y : ℕ → ℝ) {i : ℕ} {t : ℝ} (h : Spn X i t) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ t = X i + s * (X (i + 1) - X i) ∧
      ht X Y i t = Y i + s * (Y (i + 1) - Y i) := by
  refine ⟨(t - X i) / (X (i + 1) - X i), ?_, ?_, ?_, ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (div_lt_one (by linarith)).mpr (by linarith)
    · exact (div_lt_one_of_neg (by linarith)).mpr (by linarith)
  · have h3 : X (i + 1) - X i ≠ 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (by linarith : (0 : ℝ) < X (i + 1) - X i).ne'
      · exact (by linarith : X (i + 1) - X i < 0).ne
    rw [div_mul_cancel₀ _ h3]
    ring
  · unfold ht
    ring

/-- no edge that spans the abscissa of `v` passes through `v` -/
theorem ht_ne_pt {X Y : ℕ → ℝ} {n v i : ℕ} (hnd : ND (det X Y) n) (hv : v < n) (hi : i + 1 < n)
    (h : Spn X i (X v)) : ht X Y i (X v) ≠ Y v := by
  obtain ⟨s, -, -, e0, e1⟩ := spn_param Y h
  intro e
  have hvi : i ≠ v := by
    rintro rfl
    rcases h with h | h <;> linarith [h.1, h.2]
  have hvi' : i + 1 ≠ v := by
    rintro rfl
    rcases h with h | h <;> linarith [h.1, h.2]
  apply hnd i (i + 1) v (by omega) hi hv (by omega) hvi hvi'
  rw [e] at e1
  unfold det
  linear_combination (X (i + 1) - X i) * e1 - (Y (i + 1) - Y i) * e0

/-- two different path edges have different heights over a common interior abscissa -/
theorem ht_ne_lt {X Y : ℕ → ℝ} {n i j : ℕ} {t : ℝ} (hnd : ND (det X Y) n)
    (hnc : PathNC (det X Y) n) (hij : i < j) (hj : j + 1 < n)
    (h1 : Spn X i t) (h2 : Spn X j t) : ht X Y i t ≠ ht X Y j t := by
  obtain ⟨s, s0, s1, e0, e1⟩ := spn_param Y h1
  obtain ⟨u, u0, u1, e2, e3⟩ := spn_param Y h2
  intro e
  have hx : X i + s * (X (i + 1) - X i) = X j + u * (X (j + 1) - X j) := by rw [← e0, ← e2]
  have hy : Y i + s * (Y (i + 1) - Y i) = Y j + u * (Y (j + 1) - Y j) := by rw [← e1, ← e3, e]
  rcases Nat.lt_or_ge (i + 1) j with h3 | h3
  · refine hnc i j h3 hj ⟨?_, ?_⟩
    · exact meet_sign u0 u1 hx hy
        (hnd i (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact meet_sign s0 s1 hx.symm hy.symm
        (hnd j (j + 1) i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · obtain rfl : j = i + 1 := by omega
    apply hnd i (i + 1) (i + 1 + 1) (by omega) (by omega) hj (by omega) (by omega) (by omega)
    have key : (1 - s) * det X Y i (i + 1) (i + 1 + 1) = 0 := by
      unfold det
      linear_combination (X (i + 1 + 1) - X (i + 1)) * hy - (Y (i + 1 + 1) - Y (i + 1)) * hx
    rcases mul_eq_zero.mp key with h4 | h4
    · linarith
    · exact h4

theorem ht_ne {X Y : ℕ → ℝ} {n i j : ℕ} {t : ℝ} (hnd : ND (det X Y) n)
    (hnc : PathNC (det X Y) n) (hij : i ≠ j) (hi : i + 1 < n) (hj : j + 1 < n)
    (h1 : Spn X i t) (h2 : Spn X j t) : ht X Y i t ≠ ht X Y j t := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ht_ne_lt hnd hnc h hj h1 h2
  · exact (ht_ne_lt hnd hnc h hi h2 h1).symm

/-- two edges seen from `v` on the same side are equal -/
theorem hit_inj {X Y : ℕ → ℝ} {n v i j : ℕ} (hnd : ND (det X Y) n) (hnc : PathNC (det X Y) n)
    (hv : v < n) (hi : i + 1 < n) (hj : j + 1 < n) (h1 : Hit X Y n v i) (h2 : Hit X Y n v j)
    (hs : Y v < ht X Y i (X v) ↔ Y v < ht X Y j (X v)) : i = j := by
  by_contra hij
  have e0 := ht_ne hnd hnc hij hi hj h1.1 h2.1
  have e1 := ht_ne_pt hnd hv hi h1.1
  have e2 := ht_ne_pt hnd hv hj h2.1
  have a1 := h1.2 j hj h2.1
  have a2 := h2.2 i hi h1.1
  by_cases hY : Y v < ht X Y i (X v)
  · have hY' := hs.mp hY
    rcases lt_or_gt_of_ne e0 with h | h
    · exact a2 (Or.inl ⟨hY, h⟩)
    · exact a1 (Or.inl ⟨hY', h⟩)
  · have hY' : ¬ Y v < ht X Y j (X v) := fun h => hY (hs.mpr h)
    have b1 := lt_of_le_of_ne (not_lt.mp hY) e1
    have b2 := lt_of_le_of_ne (not_lt.mp hY') e2
    rcases lt_or_gt_of_ne e0 with h | h
    · exact a1 (Or.inr ⟨h, b2⟩)
    · exact a2 (Or.inr ⟨h, b1⟩)

/-- a vertex sees at most two path edges -/
theorem hit_two {X Y : ℕ → ℝ} {n v : ℕ} (hnd : ND (det X Y) n) (hnc : PathNC (det X Y) n)
    (hv : v < n) (s : Finset ℕ) (hs : ∀ i ∈ s, i + 1 < n ∧ Hit X Y n v i) : s.card ≤ 2 := by
  classical
  have h := Finset.card_le_card_of_injOn (s := s) (t := (Finset.univ : Finset Bool))
    (fun i => decide (Y v < ht X Y i (X v))) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (by
      intro i hi j hj hij
      have hi' := hs i hi
      have hj' := hs j hj
      exact hit_inj hnd hnc hv hi'.1 hj'.1 hi'.2 hj'.2 (decide_eq_decide.mp hij))
  simpa using h

end OMA.P156193.Wal

namespace OMA.P156193

open Wal

theorem walls : WallStmt := by
  classical
  intro n K X Y _ hnd hnc
  have hset : {i | i + 1 < n ∧ ¬ LightK X Y n K i} =
      (((Finset.range n).filter fun i => i + 1 < n ∧ ¬ LightK X Y n K i : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro h
      exact ⟨by omega, h⟩
    · intro h
      exact h.2
  rw [hset, Set.ncard_coe_finset]
  have h := Finset.card_mul_le_card_mul (r := fun i v => Hit X Y n v i)
    (s := (Finset.range n).filter fun i => i + 1 < n ∧ ¬ LightK X Y n K i)
    (t := Finset.range n) (m := K + 1) (n := 2)
    (by
      intro i hi
      have h1 : ¬ LightK X Y n K i := (Finset.mem_filter.mp hi).2.2
      have h2 : {v | v < n ∧ Hit X Y n v i} =
          ((Finset.bipartiteAbove (fun i v => Hit X Y n v i) (Finset.range n) i : Finset ℕ) :
            Set ℕ) := by
        ext v
        simp [Finset.bipartiteAbove]
      unfold LightK at h1
      rw [h2, Set.ncard_coe_finset] at h1
      omega)
    (by
      intro v hv
      refine hit_two hnd hnc (Finset.mem_range.mp hv) _ ?_
      intro i hi
      have h1 := Finset.mem_filter.mp hi
      exact ⟨(Finset.mem_filter.mp h1.1).2.1, h1.2⟩)
  rw [Finset.card_range] at h
  linarith

end OMA.P156193

end

/-! ### Part: Rearr -/

section

namespace OMA.P156193.Rea

open OMA.P156193

section lib
variable {n : ℕ} {Light : ℕ → Prop} {g : ℕ → ℕ}

theorem adjS {a b : ℕ} (h : NewAdj n g a b) : NewAdj n g b a := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi, h.symm⟩

theorem stpS {a b : ℕ} (h : Stp n Light g a b) : Stp n Light g b a := by
  rcases h with h | ⟨i, hi, hl, h⟩
  · exact Or.inl (adjS h)
  · exact Or.inr ⟨i, hi, hl, h.symm.imp And.symm And.symm⟩

/-- more steps are allowed -/
theorem rchM {r s a b : ℕ} (h : Rch n Light g r a b) (hs : r ≤ s) : Rch n Light g s a b := by
  induction hs with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- concatenation of walks -/
theorem rchT {r s a b c : ℕ} (h : Rch n Light g r a b) (h' : Rch n Light g s b c) :
    Rch n Light g (r + s) a c := by
  induction s generalizing c with
  | zero => cases h'; exact h
  | succ s ih =>
    rcases h' with h' | ⟨d, h1, h2⟩
    · exact Or.inl (ih h')
    · exact Or.inr ⟨d, ih h1, h2⟩

theorem rch1 {a b : ℕ} (h : Stp n Light g a b) : Rch n Light g 1 a b := Or.inr ⟨a, rfl, h⟩

/-- reversal of walks -/
theorem rchS {r a b : ℕ} (h : Rch n Light g r a b) : Rch n Light g r b a := by
  induction r generalizing b with
  | zero => exact Eq.symm h
  | succ r ih =>
    rcases h with h | ⟨c, h1, h2⟩
    · exact Or.inl (ih h)
    · have := rchT (rch1 (stpS h2)) (ih h1)
      rwa [Nat.add_comm] at this

/-- step along a light old edge -/
theorem rchL {i : ℕ} (h : i + 1 < n) (hl : Light i) : Rch n Light g 1 i (i + 1) :=
  rch1 (Or.inr ⟨i, h, hl, Or.inl ⟨rfl, rfl⟩⟩)

/-- step along a new edge -/
theorem rchN {a b : ℕ} (h : NewAdj n g a b) : Rch n Light g 1 a b := rch1 (Or.inl h)

/-- walk along a block that survives in the new path -/
theorem rchW {a k : ℕ} (h : ∀ i, a ≤ i → i < a + k → NewAdj n g i (i + 1)) :
    Rch n Light g k a (a + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact Or.inr ⟨a + k, ih fun i h1 h2 => h i h1 (by omega), Or.inl (h (a + k) (by omega) (by omega))⟩

/-- the two sides of a cut are at distance at most two (light edges) -/
theorem rchC {l u : ℕ} (hu : u < n) (h : u = l + 1 ∨ u = l + 2)
    (hl : ∀ i, l ≤ i → i < u → Light i) : Rch n Light g 2 l u := by
  rcases h with rfl | rfl
  · exact rchM (rchL hu (hl l le_rfl (by omega))) (by omega)
  · exact rchT (rchL (by omega) (hl l le_rfl (by omega))) (rchL hu (hl (l + 1) (by omega) (by omega)))

/-- all requirements on a move, reduced to checks on the explicit map `g`; `C` is the set of cut edges -/
theorem mk {o : ℕ → ℕ → ℕ → ℝ} {T : ℕ → ℕ → Prop} {r x : ℕ} (hS : ∀ a b, T a b → T b a)
    (hP : ∀ i, i + 1 < n → T i (i + 1)) (hN : ∀ a b c d, T a b → T c d → ¬ Cr o a b c d)
    (C : Finset ℕ) (hC : C.card ≤ 8) (hx : x < n) (h1 : ∀ i, i + 1 < n → g i < n ∧ g i ≠ x)
    (h2 : ∀ i j, i + 1 < n → j + 1 < n → g i = g j → i = j)
    (h4 : ∀ i, i + 1 < n → i ∉ C → NewAdj n g i (i + 1))
    (h5 : ∀ i ∈ C, Light i ∧ Rch n Light g r x i ∧ Rch n Light g r x (i + 1))
    (h6 : ∀ i, i + 2 < n → g (i + 1) = g i + 1 ∨ g i = g (i + 1) + 1 ∨
      (T (g i) (g (i + 1)) ∧ Rch n Light g r x (g i) ∧ Rch n Light g r x (g (i + 1)))) :
    IsMove n o Light r x g := by
  have h3 : ∀ i, i + 2 < n → T (g i) (g (i + 1)) := by
    intro i hi
    have a1 := (h1 i (by omega)).1
    have a2 := (h1 (i + 1) (by omega)).1
    rcases h6 i hi with h | h | h
    · rw [h] at a2 ⊢; exact hP _ a2
    · rw [h] at a1 ⊢; exact hS _ _ (hP _ a1)
    · exact h.1
  have h7 : ∀ i, i + 1 < n → ¬ NewAdj n g i (i + 1) → i ∈ C := fun i hi h => by
    by_contra h'; exact h (h4 i hi h')
  refine ⟨hx, fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2, h2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj; exact hN _ _ _ _ (h3 i (by omega)) (h3 j hj)
  · intro i j hi hj; exact hN _ _ _ _ (hP i hi) (h3 j hj)
  · intro i hi h; exact h5 i (h7 i hi h)
  · rintro a b ⟨i, hi, h⟩ hab hba
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h6 i hi with h | h | h
      · exact absurd h.symm hab
      · exact absurd h.symm hba
      · exact h.2
    · rcases h6 i hi with h | h | h
      · exact absurd h.symm hba
      · exact absurd h.symm hab
      · exact h.2.symm
  · refine le_trans (Set.ncard_le_ncard (t := (C : Set ℕ)) ?_ C.finite_toSet) ?_
    · rintro i ⟨hi, h⟩; exact h7 i hi h
    · rw [Set.ncard_coe_finset]; exact hC

end lib

/-! ### The three explicit maps -/

/-- ear: skip `x` -/
def gE (x p : ℕ) : ℕ := if p < x then p else p + 1

/-- 2-opt: `0..l1, l2..u1 (reversed), u2..` -/
def gO (l1 u1 l2 p : ℕ) : ℕ :=
  if p ≤ l1 then p else if p ≤ l1 + 1 + (l2 - u1) then l1 + l2 + 1 - p else p + 1

/-- double bridge: `0..l1, u3..u3+d, u2..u2+c, u1..u1+b, u4..` -/
def gB (l1 u1 b u2 c u3 d p : ℕ) : ℕ :=
  if p ≤ l1 then p else if p ≤ l1 + 1 + d then p - (l1 + 1) + u3
  else if p ≤ l1 + 2 + d + c then p - (l1 + 2 + d) + u2
  else if p ≤ l1 + 3 + d + c + b then p - (l1 + 3 + d + c) + u1 else p + 1

section moves
variable {n : ℕ} {o : ℕ → ℕ → ℕ → ℝ} {T : ℕ → ℕ → Prop} {Light : ℕ → Prop}

theorem ear {r x : ℕ} (hS : ∀ a b, T a b → T b a)
    (hP : ∀ i, i + 1 < n → T i (i + 1)) (hN : ∀ a b c d, T a b → T c d → ¬ Cr o a b c d)
    (hr : 1 ≤ r) (h0 : 0 < x) (hx : x + 1 < n) (hT : T (x - 1) (x + 1)) (k1 : Light (x - 1))
    (k2 : Light x) : IsMove n o Light r x (gE x) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  replace hT : T y (y + 2) := hT
  replace k1 : Light y := k1
  have r0 : Rch n Light (gE (y + 1)) r (y + 1) (y + 1) := rchM (r := 0) rfl (by omega)
  have r1 : Rch n Light (gE (y + 1)) r (y + 1) y := rchM (rchS (rchL (by omega) k1)) hr
  have r2 : Rch n Light (gE (y + 1)) r (y + 1) (y + 2) := rchM (rchL hx k2) hr
  refine mk hS hP hN {y, y + 1} (le_trans Finset.card_le_two (by omega)) (by omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi; unfold gE; split_ifs <;> omega
  · intro i j hi hj; unfold gE; split_ifs <;> omega
  · intro i hi hC
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hC
    by_cases h : i < y
    · exact ⟨i, by omega, Or.inl (by unfold gE; split_ifs <;> omega)⟩
    · exact ⟨i - 1, by omega, Or.inl (by unfold gE; split_ifs <;> omega)⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨k1, r1, r0⟩
    · exact ⟨k2, r0, r2⟩
  · intro i hi
    by_cases h : i = y
    · subst h
      have e1 : gE (i + 1) i = i := by unfold gE; split_ifs <;> omega
      have e2 : gE (i + 1) (i + 1) = i + 2 := by unfold gE; split_ifs <;> omega
      rw [e1, e2]; exact Or.inr (Or.inr ⟨hT, r1, r2⟩)
    · left; unfold gE; split_ifs <;> omega

theorem opt {r x l1 u1 l2 u2 : ℕ} (hS : ∀ a b, T a b → T b a)
    (hP : ∀ i, i + 1 < n → T i (i + 1)) (hN : ∀ a b c d, T a b → T c d → ¬ Cr o a b c d)
    (hr : 5 ≤ r) (h2 : u1 ≤ l2) (h4 : u2 < n)
    (hx : (u1 = l1 + 2 ∧ u2 = l2 + 1 ∧ x = l1 + 1) ∨ (u1 = l1 + 1 ∧ u2 = l2 + 2 ∧ x = l2 + 1))
    (t1 : T l1 l2) (t2 : T u1 u2) (k1 : ∀ i, l1 ≤ i → i < u1 → Light i)
    (k2 : ∀ i, l2 ≤ i → i < u2 → Light i) : IsMove n o Light r x (gO l1 u1 l2) := by
  have e1 : gO l1 u1 l2 l1 = l1 := by unfold gO; split_ifs <;> omega
  have e2 : gO l1 u1 l2 (l1 + 1) = l2 := by unfold gO; split_ifs <;> omega
  have e3 : gO l1 u1 l2 (l1 + 1 + (l2 - u1)) = u1 := by unfold gO; split_ifs <;> omega
  have e4 : gO l1 u1 l2 (l1 + 1 + (l2 - u1) + 1) = u2 := by unfold gO; split_ifs <;> omega
  have n1 : Rch n Light (gO l1 u1 l2) 1 l1 l2 := rchN ⟨l1, by omega, Or.inl ⟨e1, e2⟩⟩
  have n2 : Rch n Light (gO l1 u1 l2) 1 u1 u2 :=
    rchN ⟨l1 + 1 + (l2 - u1), by omega, Or.inl ⟨e3, e4⟩⟩
  have c1 : Rch n Light (gO l1 u1 l2) 2 l1 u1 := rchC (by omega) (by omega) k1
  have c2 : Rch n Light (gO l1 u1 l2) 2 l2 u2 := rchC (by omega) (by omega) k2
  have hx1 : Rch n Light (gO l1 u1 l2) 2 x l1 := by
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact rchM (rchS (rchL (by omega) (k1 _ le_rfl (by omega)))) (by omega)
    · exact rchT (rchS (rchL (by omega) (k2 _ le_rfl (by omega)))) (rchS n1)
  have r0 : Rch n Light (gO l1 u1 l2) r x x := rchM (r := 0) rfl (by omega)
  have r1 : Rch n Light (gO l1 u1 l2) r x l1 := rchM hx1 (by omega)
  have r2 : Rch n Light (gO l1 u1 l2) r x l2 := rchM (rchT hx1 n1) (by omega)
  have r3 : Rch n Light (gO l1 u1 l2) r x u1 := rchM (rchT hx1 c1) (by omega)
  have r4 : Rch n Light (gO l1 u1 l2) r x u2 := rchM (rchT hx1 (rchT c1 n2)) (by omega)
  refine mk hS hP hN {l1, l2, x} (le_trans Finset.card_le_three (by omega)) (by omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi; unfold gO; split_ifs <;> omega
  · intro i j hi hj; unfold gO; split_ifs <;> omega
  · intro i hi hC
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hC
    by_cases h : i < l1
    · exact ⟨i, by omega, Or.inl (by unfold gO; split_ifs <;> omega)⟩
    by_cases h' : i < l2
    · exact ⟨l1 + l2 - i, by omega, Or.inr (by unfold gO; split_ifs <;> omega)⟩
    · exact ⟨i - 1, by omega, Or.inl (by unfold gO; split_ifs <;> omega)⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hi with rfl | rfl | rfl
    · exact ⟨k1 _ le_rfl (by omega), r1, r0⟩
    · exact ⟨k2 _ le_rfl (by omega), r2, r4⟩
    · exact ⟨k1 _ (by omega) (by omega), r0, r3⟩
    · exact ⟨k1 _ le_rfl (by omega), r1, r3⟩
    · exact ⟨k2 _ le_rfl (by omega), r2, r0⟩
    · exact ⟨k2 _ (by omega) (by omega), r0, r4⟩
  · intro i hi
    by_cases h : i = l1
    · subst h; rw [e1, e2]; exact Or.inr (Or.inr ⟨t1, r1, r2⟩)
    by_cases h' : i = l1 + 1 + (l2 - u1)
    · subst h'; rw [e3, e4]; exact Or.inr (Or.inr ⟨t2, r3, r4⟩)
    · have : gO l1 u1 l2 (i + 1) = gO l1 u1 l2 i + 1 ∨ gO l1 u1 l2 i = gO l1 u1 l2 (i + 1) + 1 := by
        unfold gO; split_ifs <;> omega
      exact this.imp_right Or.inl

/-- the walk along the short block joins the two groups of cut ends -/
theorem join {g : ℕ → ℕ} {D l1 u1 l2 u2 l3 u3 l4 u4 : ℕ} (c1 : Rch n Light g 2 l1 u1)
    (c2 : Rch n Light g 2 l2 u2) (c3 : Rch n Light g 2 l3 u3) (c4 : Rch n Light g 2 l4 u4)
    (n1 : Rch n Light g 1 l1 u3) (n2 : Rch n Light g 1 l4 u2) (n3 : Rch n Light g 1 l3 u1)
    (n4 : Rch n Light g 1 l2 u4)
    (w : Rch n Light g D u1 l2 ∨ Rch n Light g D u2 l3 ∨ Rch n Light g D u3 l4) :
    ∀ v, (v = l1 ∨ v = u1 ∨ v = l2 ∨ v = u2 ∨ v = l3 ∨ v = u3 ∨ v = l4 ∨ v = u4) →
      Rch n Light g (D + 9) l1 v := by
  have a2 : Rch n Light g 3 l1 l3 := rchT n1 (rchS c3)
  have b1 : Rch n Light g 3 l2 l4 := rchT n4 (rchS c4)
  have w' : Rch n Light g (D + 6) l1 l2 := by
    rcases w with w | w | w
    · exact rchM (rchT c1 w) (by omega)
    · exact rchM (rchT a2 (rchT (rchS w) (rchS c2))) (by omega)
    · exact rchM (rchT n1 (rchT w (rchS b1))) (by omega)
  rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact rchM (r := 0) rfl (by omega)
  · exact rchM c1 (by omega)
  · exact rchM w' (by omega)
  · exact rchM (rchT w' c2) (by omega)
  · exact rchM a2 (by omega)
  · exact rchM n1 (by omega)
  · exact rchM (rchT w' b1) (by omega)
  · exact rchM (rchT w' n4) (by omega)

/-- index data of the double bridge: blocks `u1..u1+b`, `u2..u2+c`, `u3..u3+d`; exactly one of the four
cuts has a gap, namely `x` -/
def BD (x l1 u1 b u2 c u3 d u4 : ℕ) : Prop :=
  (u1 = l1 + 2 ∧ u2 = u1 + b + 1 ∧ u3 = u2 + c + 1 ∧ u4 = u3 + d + 1 ∧ x = l1 + 1) ∨
  (u1 = l1 + 1 ∧ u2 = u1 + b + 2 ∧ u3 = u2 + c + 1 ∧ u4 = u3 + d + 1 ∧ x = u1 + b + 1) ∨
  (u1 = l1 + 1 ∧ u2 = u1 + b + 1 ∧ u3 = u2 + c + 2 ∧ u4 = u3 + d + 1 ∧ x = u2 + c + 1) ∨
  (u1 = l1 + 1 ∧ u2 = u1 + b + 1 ∧ u3 = u2 + c + 1 ∧ u4 = u3 + d + 2 ∧ x = u3 + d + 1)

section gB
variable {x l1 u1 b u2 c u3 d u4 : ℕ} (hx : BD x l1 u1 b u2 c u3 d u4)
include hx

/-- the part of `BD` that is needed most of the time -/
theorem BD.lin : l1 + 1 ≤ u1 ∧ u1 ≤ l1 + 2 ∧ u1 + b + 1 ≤ u2 ∧ u2 ≤ u1 + b + 2 ∧ u2 + c + 1 ≤ u3 ∧
    u3 ≤ u2 + c + 2 ∧ u3 + d + 1 ≤ u4 ∧ u4 ≤ u3 + d + 2 ∧ u4 = l1 + b + c + d + 5 := by
  unfold BD at hx; omega

theorem gB_rng (h4 : u4 < n) {i : ℕ} (hi : i + 1 < n) :
    gB l1 u1 b u2 c u3 d i < n ∧ gB l1 u1 b u2 c u3 d i ≠ x := by
  unfold gB; rcases hx with h | h | h | h <;> split_ifs <;> omega

theorem gB_inj {i j : ℕ} (h : gB l1 u1 b u2 c u3 d i = gB l1 u1 b u2 c u3 d j) : i = j := by
  have := hx.lin
  clear hx
  unfold gB at h; split_ifs at h <;> omega

theorem gB_val : gB l1 u1 b u2 c u3 d l1 = l1 ∧ gB l1 u1 b u2 c u3 d (l1 + 1) = u3 ∧
    gB l1 u1 b u2 c u3 d (l1 + 1 + d) = u3 + d ∧ gB l1 u1 b u2 c u3 d (l1 + 1 + d + 1) = u2 ∧
    gB l1 u1 b u2 c u3 d (l1 + 2 + d + c) = u2 + c ∧ gB l1 u1 b u2 c u3 d (l1 + 2 + d + c + 1) = u1 ∧
    gB l1 u1 b u2 c u3 d (l1 + 3 + d + c + b) = u1 + b ∧
    gB l1 u1 b u2 c u3 d (l1 + 3 + d + c + b + 1) = u4 := by
  have := hx.lin
  clear hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold gB <;> split_ifs <;> omega

theorem gB_step {i : ℕ} (h1 : i ≠ l1) (h2 : i ≠ l1 + 1 + d) (h3 : i ≠ l1 + 2 + d + c)
    (h4 : i ≠ l1 + 3 + d + c + b) :
    gB l1 u1 b u2 c u3 d (i + 1) = gB l1 u1 b u2 c u3 d i + 1 := by
  have := hx.lin
  clear hx
  unfold gB; split_ifs <;> omega

theorem gB_adjA {i : ℕ} (h4 : u4 < n) (hi : i < l1) : NewAdj n (gB l1 u1 b u2 c u3 d) i (i + 1) := by
  have := hx.lin
  clear hx
  exact ⟨i, by omega, Or.inl (by unfold gB; split_ifs <;> omega)⟩

theorem gB_adjB {i : ℕ} (h4 : u4 < n) (h : u1 ≤ i) (hi : i < u1 + b) :
    NewAdj n (gB l1 u1 b u2 c u3 d) i (i + 1) := by
  have := hx.lin
  clear hx
  exact ⟨i - u1 + (l1 + 3 + d + c), by omega, Or.inl (by unfold gB; split_ifs <;> omega)⟩

theorem gB_adjC {i : ℕ} (h4 : u4 < n) (h : u2 ≤ i) (hi : i < u2 + c) :
    NewAdj n (gB l1 u1 b u2 c u3 d) i (i + 1) := by
  have := hx.lin
  clear hx
  exact ⟨i - u2 + (l1 + 2 + d), by omega, Or.inl (by unfold gB; split_ifs <;> omega)⟩

theorem gB_adjD {i : ℕ} (h4 : u4 < n) (h : u3 ≤ i) (hi : i < u3 + d) :
    NewAdj n (gB l1 u1 b u2 c u3 d) i (i + 1) := by
  have := hx.lin
  clear hx
  exact ⟨i - u3 + (l1 + 1), by omega, Or.inl (by unfold gB; split_ifs <;> omega)⟩

theorem gB_adjE {i : ℕ} (h : u4 ≤ i) (hi : i + 1 < n) :
    NewAdj n (gB l1 u1 b u2 c u3 d) i (i + 1) := by
  have := hx.lin
  clear hx
  exact ⟨i - 1, by omega, Or.inl (by unfold gB; split_ifs <;> omega)⟩

/-- `x` is next to the lower end of its cut -/
theorem BD.gap (h4 : u4 < n) (k1 : ∀ i, l1 ≤ i → i < u1 → Light i)
    (k2 : ∀ i, u1 + b ≤ i → i < u2 → Light i) (k3 : ∀ i, u2 + c ≤ i → i < u3 → Light i)
    (k4 : ∀ i, u3 + d ≤ i → i < u4 → Light i) :
    ∃ l, x = l + 1 ∧ l + 1 < n ∧ Light l ∧ (l = l1 ∨ l = u1 + b ∨ l = u2 + c ∨ l = u3 + d) := by
  rcases hx with h | h | h | h
  · exact ⟨l1, by omega, by omega, k1 _ (by omega) (by omega), by omega⟩
  · exact ⟨u1 + b, by omega, by omega, k2 _ (by omega) (by omega), by omega⟩
  · exact ⟨u2 + c, by omega, by omega, k3 _ (by omega) (by omega), by omega⟩
  · exact ⟨u3 + d, by omega, by omega, k4 _ (by omega) (by omega), by omega⟩

/-- the removed edges lie in the cuts, and their ends are `x` or ends of cuts -/
theorem BD.cut {i : ℕ} (hi : i = l1 ∨ i = u1 + b ∨ i = u2 + c ∨ i = u3 + d ∨ i = x) :
    ((l1 ≤ i ∧ i < u1) ∨ (u1 + b ≤ i ∧ i < u2) ∨ (u2 + c ≤ i ∧ i < u3) ∨ (u3 + d ≤ i ∧ i < u4)) ∧
    (i = x ∨ i = l1 ∨ i = u1 ∨ i = u1 + b ∨ i = u2 ∨ i = u2 + c ∨ i = u3 ∨ i = u3 + d ∨ i = u4) ∧
    (i + 1 = x ∨ i + 1 = l1 ∨ i + 1 = u1 ∨ i + 1 = u1 + b ∨ i + 1 = u2 ∨ i + 1 = u2 + c ∨
      i + 1 = u3 ∨ i + 1 = u3 + d ∨ i + 1 = u4) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hx with h | h | h | h <;> omega
  · tauto
  · rcases hx with h | h | h | h <;> omega

/-- all ends of the cuts, and `x`, are close to `x` -/
theorem gB_near {D r : ℕ} (hr : 2 * D + 20 ≤ r) (h4 : u4 < n)
    (k1 : ∀ i, l1 ≤ i → i < u1 → Light i)
    (k2 : ∀ i, u1 + b ≤ i → i < u2 → Light i) (k3 : ∀ i, u2 + c ≤ i → i < u3 → Light i)
    (k4 : ∀ i, u3 + d ≤ i → i < u4 → Light i) (hD : b ≤ D ∨ c ≤ D ∨ d ≤ D) :
    ∀ v, (v = x ∨ v = l1 ∨ v = u1 ∨ v = u1 + b ∨ v = u2 ∨ v = u2 + c ∨ v = u3 ∨ v = u3 + d ∨
      v = u4) → Rch n Light (gB l1 u1 b u2 c u3 d) r x v := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := gB_val hx
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hx.lin
  have wb := rchW (Light := Light) fun i a b => gB_adjB hx h4 a b
  have wc := rchW (Light := Light) fun i a b => gB_adjC hx h4 a b
  have wd := rchW (Light := Light) fun i a b => gB_adjD hx h4 a b
  have hv := join (D := D) (rchC (g := gB l1 u1 b u2 c u3 d) (by omega) (by omega) k1)
    (rchC (by omega) (by omega) k2) (rchC (by omega) (by omega) k3) (rchC h4 (by omega) k4)
    (rchN ⟨l1, by omega, Or.inl ⟨e1, e2⟩⟩) (rchN ⟨l1 + 1 + d, by omega, Or.inl ⟨e3, e4⟩⟩)
    (rchN ⟨l1 + 2 + d + c, by omega, Or.inl ⟨e5, e6⟩⟩)
    (rchN ⟨l1 + 3 + d + c + b, by omega, Or.inl ⟨e7, e8⟩⟩)
    (hD.imp (rchM wb) (Or.imp (rchM wc) (rchM wd)))
  obtain ⟨l, rfl, hl, hl', h⟩ := hx.gap h4 k1 k2 k3 k4
  have hx1 : Rch n Light (gB l1 u1 b u2 c u3 d) (1 + (D + 9)) (l + 1) l1 :=
    rchT (rchS (rchL hl hl')) (rchS (hv l (by omega)))
  rintro v (rfl | h)
  · exact rchM (r := 0) rfl (by omega)
  · exact rchM (rchT hx1 (hv v h)) (by omega)

end gB

theorem bridge {D r x l1 u1 b u2 c u3 d u4 : ℕ} (hS : ∀ a b, T a b → T b a)
    (hP : ∀ i, i + 1 < n → T i (i + 1)) (hN : ∀ a b c d, T a b → T c d → ¬ Cr o a b c d)
    (hr : 2 * D + 20 ≤ r) (h4 : u4 < n) (hx : BD x l1 u1 b u2 c u3 d u4)
    (t1 : T l1 u3) (t2 : T (u3 + d) u2) (t3 : T (u2 + c) u1) (t4 : T (u1 + b) u4)
    (k1 : ∀ i, l1 ≤ i → i < u1 → Light i) (k2 : ∀ i, u1 + b ≤ i → i < u2 → Light i)
    (k3 : ∀ i, u2 + c ≤ i → i < u3 → Light i) (k4 : ∀ i, u3 + d ≤ i → i < u4 → Light i)
    (hD : b ≤ D ∨ c ≤ D ∨ d ≤ D) : IsMove n o Light r x (gB l1 u1 b u2 c u3 d) := by
  have rv := gB_near hx hr h4 k1 k2 k3 k4 hD
  refine mk hS hP hN {l1, u1 + b, u2 + c, u3 + d, x} (le_trans Finset.card_le_five (by omega))
    ?_ (fun i hi => gB_rng hx h4 hi) (fun i j _ _ h => gB_inj hx h) ?_ ?_ ?_
  · obtain ⟨l, h, h', -⟩ := hx.gap h4 k1 k2 k3 k4
    omega
  · intro i hi hC
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hC
    by_cases h1 : i < l1
    · exact gB_adjA hx h4 h1
    by_cases h2 : u4 ≤ i
    · exact gB_adjE hx h2 hi
    have : (u1 ≤ i ∧ i < u1 + b) ∨ (u2 ≤ i ∧ i < u2 + c) ∨ (u3 ≤ i ∧ i < u3 + d) := by
      clear rv k1 k2 k3 k4
      rcases hx with h | h | h | h <;> omega
    rcases this with h | h | h
    · exact gB_adjB hx h4 h.1 h.2
    · exact gB_adjC hx h4 h.1 h.2
    · exact gB_adjD hx h4 h.1 h.2
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨h1, h2, h3⟩ := hx.cut hi
    refine ⟨?_, rv _ h2, rv _ h3⟩
    rcases h1 with h | h | h | h
    · exact k1 _ h.1 h.2
    · exact k2 _ h.1 h.2
    · exact k3 _ h.1 h.2
    · exact k4 _ h.1 h.2
  · intro i hi
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := gB_val hx
    by_cases h1 : i = l1
    · rw [h1, e1, e2]; exact Or.inr (Or.inr ⟨t1, rv _ (by simp), rv _ (by simp)⟩)
    by_cases h2 : i = l1 + 1 + d
    · rw [h2, e3, e4]; exact Or.inr (Or.inr ⟨t2, rv _ (by simp), rv _ (by simp)⟩)
    by_cases h3 : i = l1 + 2 + d + c
    · rw [h3, e5, e6]; exact Or.inr (Or.inr ⟨t3, rv _ (by simp), rv _ (by simp)⟩)
    by_cases h5 : i = l1 + 3 + d + c + b
    · rw [h5, e7, e8]; exact Or.inr (Or.inr ⟨t4, rv _ (by simp), rv _ (by simp)⟩)
    · exact Or.inl (gB_step hx h1 h2 h3 h5)

end moves

end OMA.P156193.Rea

namespace OMA.P156193

/-- MODULE Rearr -/
theorem rearr : RearrStmt := by
  intro D
  refine ⟨2 * D + 20, fun n o T Light hS hP hN => ⟨?_, ?_, ?_⟩⟩
  · intro x h0 hx hT k1 k2
    exact ⟨_, Rea.ear hS hP hN (by omega) h0 hx hT k1 k2⟩
  · intro x l1 u1 l2 u2 _ h2 _ h4 hx t1 t2 k1 k2
    exact ⟨_, Rea.opt hS hP hN (by omega) h2 h4 hx t1 t2 k1 k2⟩
  · intro x l1 u1 l2 u2 l3 u3 l4 u4 h1 h2 h3 h4 hx t1 t2 t3 t4 k1 k2 k3 k4 hD
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    exact ⟨_, Rea.bridge (D := D) hS hP hN le_rfl h4 hx t1 t2 t3 t4 k1 k2 k3 k4 (by omega)⟩

end OMA.P156193

end

/-! ### Part: Decode -/

section

/-!
# Module Decode: bounded multiplicity of the surgery

For fixed `h` every light edge of the old path is a decoding step `St` (an edge of `h`, or a segment that is
not crossed by `h` and has at most `8 K` walls).  The step relation has bounded out-degree (`deg_St`), so the
ball `Bl` of radius `r` around the omitted label is bounded, the two paths have the same edges outside the
ball, and a path through all labels is determined by its edges up to reversal.
-/

open OMA.S_mo_156193 MO156193

namespace OMA.P156193.Dec

/-! ### Combinatorial part -/

/-- Binary splitting: if every nonempty subset `S` of `R` has a pivot `p` in its `s`-range which belongs to
`Q b` for all other `b ∈ S`, and all `Q b` have at most `k` elements, then `R` is small. -/
theorem tree_count {V : Type*} [DecidableEq V] (s : V → ℝ) : ∀ (k : ℕ) (R : Finset V)
    (Q : V → Finset V), (∀ b ∈ R, (Q b).card ≤ k) →
    (∀ S ⊆ R, S.Nonempty → ∃ p, (∃ b ∈ S, s b ≤ s p) ∧ (∃ b ∈ S, s p ≤ s b) ∧
      ∀ b ∈ S, b ≠ p → p ∈ Q b ∧ s b ≠ s p) →
    R.card < 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro R Q hQ hp
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    obtain ⟨p, _, _, h⟩ := hp R (Finset.Subset.refl _) hR
    have h0 : R ⊆ {p} := by
      intro b hb
      by_contra hbp
      have h1 := (h b hb (by simpa using hbp)).1
      have h2 := hQ b hb
      have := Finset.card_pos.mpr ⟨p, h1⟩
      omega
    have := Finset.card_le_card h0
    rw [Finset.card_singleton] at this
    norm_num; omega
  | succ k ih =>
    intro R Q hQ hp
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    obtain ⟨p, _, _, h⟩ := hp R (Finset.Subset.refl _) hR
    have h1 : (R.filter fun b => s p < s b).card < 2 ^ (k + 1) := by
      refine ih _ (fun b => (Q b).erase p) ?_ ?_
      · intro b hb
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
        have h3 := h b hb1 (fun e => by rw [e] at hb2; exact lt_irrefl _ hb2)
        rw [Finset.card_erase_of_mem h3.1]
        have := hQ b hb1; omega
      · intro S hS hne
        obtain ⟨p', ⟨b1, hb1, hb1'⟩, hb2, h3⟩ := hp S (hS.trans (Finset.filter_subset _ _)) hne
        refine ⟨p', ⟨b1, hb1, hb1'⟩, hb2, fun b hb hbp => ⟨Finset.mem_erase.mpr ⟨?_, (h3 b hb hbp).1⟩,
          (h3 b hb hbp).2⟩⟩
        intro e
        have := (Finset.mem_filter.mp (hS hb1)).2
        rw [e] at hb1'; linarith
    have h2 : (R.filter fun b => s b < s p).card < 2 ^ (k + 1) := by
      refine ih _ (fun b => (Q b).erase p) ?_ ?_
      · intro b hb
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
        have h3 := h b hb1 (fun e => by rw [e] at hb2; exact lt_irrefl _ hb2)
        rw [Finset.card_erase_of_mem h3.1]
        have := hQ b hb1; omega
      · intro S hS hne
        obtain ⟨p', hb1, ⟨b2, hb2, hb2'⟩, h3⟩ := hp S (hS.trans (Finset.filter_subset _ _)) hne
        refine ⟨p', hb1, ⟨b2, hb2, hb2'⟩, fun b hb hbp => ⟨Finset.mem_erase.mpr ⟨?_, (h3 b hb hbp).1⟩,
          (h3 b hb hbp).2⟩⟩
        intro e
        have := (Finset.mem_filter.mp (hS hb2)).2
        rw [e] at hb2'; linarith
    have h3 : R ⊆ insert p ((R.filter fun b => s p < s b) ∪ (R.filter fun b => s b < s p)) := by
      intro b hb
      by_cases hbp : b = p
      · exact Finset.mem_insert.mpr (Or.inl hbp)
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
      rcases lt_or_gt_of_ne (h b hb hbp).2 with h4 | h4
      · exact Or.inr (Finset.mem_filter.mpr ⟨hb, h4⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hb, h4⟩)
    have h4 := Finset.card_le_card h3
    have h5 := Finset.card_insert_le p
      ((R.filter fun b => s p < s b) ∪ (R.filter fun b => s b < s p))
    have h6 := Finset.card_union_le (R.filter fun b => s p < s b) (R.filter fun b => s b < s p)
    have h7 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

open Classical in
/-- points reachable from `x` in at most `r` steps -/
noncomputable def Bl {V : Type*} [Fintype V] (St : V → V → Prop) (x : V) : ℕ → Finset V
  | 0 => {x}
  | r + 1 => Bl St x r ∪ (Bl St x r).biUnion fun c => Finset.univ.filter (St c)

open Classical in
theorem card_Bl {V : Type*} [Fintype V] {St : V → V → Prop} {x : V} {c : ℕ}
    (h : ∀ a, (Finset.univ.filter (St a)).card ≤ c) : ∀ r, (Bl St x r).card ≤ (c + 1) ^ r
  | 0 => by simp [Bl]
  | r + 1 => by
    have ih := card_Bl h r (x := x)
    have h1 := Finset.card_union_le (Bl St x r)
      ((Bl St x r).biUnion fun c => Finset.univ.filter (St c))
    have h2 : ((Bl St x r).biUnion fun c => Finset.univ.filter (St c)).card ≤ (Bl St x r).card * c :=
      Finset.card_biUnion_le_card_mul _ _ _ fun a _ => h a
    calc (Bl St x (r + 1)).card ≤ (Bl St x r).card + (Bl St x r).card * c := by
          rw [Bl]; omega
      _ = (Bl St x r).card * (c + 1) := by ring
      _ ≤ (c + 1) ^ r * (c + 1) := Nat.mul_le_mul_right _ ih
      _ = (c + 1) ^ (r + 1) := by ring

theorem mem_Bl_zero {V : Type*} [Fintype V] {St : V → V → Prop} {x : V} : x ∈ Bl St x 0 := by
  simp [Bl]

theorem mem_Bl_succ {V : Type*} [Fintype V] {St : V → V → Prop} {x : V} {r : ℕ} {b : V}
    (h : b ∈ Bl St x r ∨ ∃ c ∈ Bl St x r, St c b) : b ∈ Bl St x (r + 1) := by
  classical
  rw [Bl]
  rcases h with h | ⟨c, h1, h2⟩
  · exact Finset.mem_union.mpr (Or.inl h)
  · exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨c, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩))

/-- neighbours in the path `p` -/
def Adj {V : Type*} {k : ℕ} (p : Fin k → V) (a b : V) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < k), (p ⟨i, by omega⟩ = a ∧ p ⟨i + 1, hi⟩ = b) ∨
    (p ⟨i, by omega⟩ = b ∧ p ⟨i + 1, hi⟩ = a)

theorem Adj.symm {V : Type*} {k : ℕ} {p : Fin k → V} {a b : V} : Adj p a b → Adj p b a :=
  fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩

/-- the neighbours of `p j` are `p (j-1)` and `p (j+1)` -/
theorem Adj.of_inj {V : Type*} {k : ℕ} {p : Fin k → V} (hp : Function.Injective p) {j : ℕ}
    (hj : j < k) {b : V} (h : Adj p (p ⟨j, hj⟩) b) :
    (∃ hj' : j + 1 < k, b = p ⟨j + 1, hj'⟩) ∨ (∃ i, ∃ h' : i + 1 = j, b = p ⟨i, by omega⟩) := by
  obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have := hp h1; simp only [Fin.mk.injEq] at this; subst this
    exact Or.inl ⟨hi, h2.symm⟩
  · have := hp h2; simp only [Fin.mk.injEq] at this; subst this
    exact Or.inr ⟨i, rfl, h1.symm⟩

open Classical in
theorem card_nbr {V : Type*} [Fintype V] {k : ℕ} {p : Fin k → V} (hp : Function.Injective p) (a : V) :
    (Finset.univ.filter (Adj p a)).card ≤ 2 := by
  by_cases ha : ∃ j, p j = a
  · obtain ⟨⟨j, hj⟩, rfl⟩ := ha
    have : Finset.univ.filter (Adj p (p ⟨j, hj⟩)) ⊆
        {(if h : j + 1 < k then p ⟨j + 1, h⟩ else p ⟨j, hj⟩), p ⟨j - 1, by omega⟩} := by
      intro b hb
      rcases Adj.of_inj hp hj (Finset.mem_filter.mp hb).2 with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
      · simp [h1, h2]
      · subst h1; simp [h2]
    exact (Finset.card_le_card this).trans Finset.card_le_two
  · have : Finset.univ.filter (Adj p a) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun b _ ⟨i, hi, h⟩ => ha ?_
      rcases h with h | h
      · exact ⟨_, h.1⟩
      · exact ⟨_, h.2⟩
    rw [this]; simp

/-- a path is determined by its first vertex and its adjacency relation -/
theorem eq_of_adj {V : Type*} {k : ℕ} {p q : Fin (k + 1) → V} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : ∀ a b, Adj p a b → Adj q a b) (h0 : p 0 = q 0) : p = q := by
  have key : ∀ n (hn : n < k + 1), p ⟨n, hn⟩ = q ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | n
      · exact h0
      have h1 : Adj p (p ⟨n, by omega⟩) (p ⟨n + 1, hn⟩) := ⟨n, hn, Or.inl ⟨rfl, rfl⟩⟩
      have h2 := h _ _ h1
      rw [ih n (by omega) (by omega)] at h2
      rcases Adj.of_inj hq _ h2 with ⟨_, h3⟩ | ⟨i, h3, h4⟩
      · exact h3
      · rw [← ih i (by omega) (by omega)] at h4
        have := hp h4; simp only [Fin.mk.injEq] at this; omega
  funext ⟨n, hn⟩
  exact key n hn

theorem adj_rev {V : Type*} {k : ℕ} {q : Fin k → V} {a b : V} (h : Adj q a b) :
    Adj (q ∘ Fin.rev) a b := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨k - 2 - i, by omega, ?_⟩
  have e1 : (q ∘ Fin.rev) ⟨k - 2 - i, by omega⟩ = q ⟨i + 1, hi⟩ :=
    congrArg q (Fin.ext (by simp only [Fin.val_rev]; omega))
  have e2 : (q ∘ Fin.rev) ⟨k - 2 - i + 1, by omega⟩ = q ⟨i, by omega⟩ :=
    congrArg q (Fin.ext (by simp only [Fin.val_rev]; omega))
  rw [e1, e2]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-- a path through all points is determined by its adjacency relation up to reversal -/
theorem eq_or_rev {V : Type*} {k : ℕ} {p q : Fin (k + 1) → V} (hp : Function.Injective p)
    (hq : Function.Bijective q) (h : ∀ a b, Adj p a b ↔ Adj q a b) :
    p = q ∨ p = q ∘ Fin.rev := by
  obtain ⟨⟨j, hj⟩, hj'⟩ := hq.2 (p 0)
  have huniq : ∀ c, Adj q (p 0) c → ∀ c', Adj q (p 0) c' → c = c' := by
    intro c hc c' hc'
    rcases Adj.of_inj hp (j := 0) (by omega) ((h _ _).mpr hc) with ⟨_, h1⟩ | ⟨i, h1, _⟩
    · rcases Adj.of_inj hp (j := 0) (by omega) ((h _ _).mpr hc') with ⟨_, h2⟩ | ⟨i, h1, _⟩
      · rw [h1, h2]
      · omega
    · omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Or.inl (eq_of_adj hp hq.1 (fun a b => (h a b).mp) hj'.symm)
  rcases Nat.lt_or_ge (j + 1) (k + 1) with hj1 | hj1
  · exfalso
    have a1 : Adj q (p 0) (q ⟨j + 1, hj1⟩) := by rw [← hj']; exact ⟨j, hj1, Or.inl ⟨rfl, rfl⟩⟩
    have a2 : Adj q (p 0) (q ⟨j - 1, by omega⟩) := by
      rw [← hj']
      refine ⟨j - 1, by omega, Or.inr ⟨rfl, congrArg q (Fin.ext ?_)⟩⟩
      simp only; omega
    have := hq.1 (huniq _ a1 _ a2)
    simp only [Fin.mk.injEq] at this; omega
  · right
    refine eq_of_adj hp (hq.1.comp Fin.rev_injective) (fun a b hab => adj_rev ((h a b).mp hab)) ?_
    rw [← hj']
    exact congrArg q (Fin.ext (by simp only [Fin.val_rev, Fin.val_zero]; omega))

/-! ### Geometry of labelled points -/

section labels
variable {V : Type*}

/-- height at abscissa `t` of the line through `a`, `b` -/
noncomputable def hL (X Y : V → ℝ) (a b : V) (t : ℝ) : ℝ :=
  Y a + (Y b - Y a) * ((t - X a) / (X b - X a))
/-- slope -/
noncomputable def sl (X Y : V → ℝ) (a b : V) : ℝ := (Y b - Y a) / (X b - X a)
def Sp (X : V → ℝ) (a b : V) (t : ℝ) : Prop := (X a < t ∧ t < X b) ∨ (X b < t ∧ t < X a)
def DL (X Y : V → ℝ) (a b c : V) : ℝ := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
def CrL (X Y : V → ℝ) (a b c d : V) : Prop :=
  DL X Y a b c * DL X Y a b d < 0 ∧ DL X Y c d a * DL X Y c d b < 0
/-- `v` sees the segment `ab` vertically: no edge of `E` is strictly between them -/
def Wall (X Y : V → ℝ) (E : V → V → Prop) (a b v : V) : Prop :=
  Sp X a b (X v) ∧ ∀ c d, E c d → Sp X c d (X v) →
    ¬ ((Y v < hL X Y c d (X v) ∧ hL X Y c d (X v) < hL X Y a b (X v)) ∨
       (hL X Y a b (X v) < hL X Y c d (X v) ∧ hL X Y c d (X v) < Y v))

theorem hL_sl (X Y : V → ℝ) (a b : V) (t : ℝ) : hL X Y a b t = Y a + sl X Y a b * (t - X a) := by
  unfold hL sl; ring

theorem hL_left (X Y : V → ℝ) (a b : V) : hL X Y a b (X a) = Y a := by
  rw [hL_sl]; ring

theorem Y_sl {X Y : V → ℝ} {a b : V} (h : X a ≠ X b) : Y b = Y a + sl X Y a b * (X b - X a) := by
  have : X b - X a ≠ 0 := sub_ne_zero.mpr h.symm
  unfold sl; field_simp; ring

theorem hL_symm {X Y : V → ℝ} {a b : V} (h : X a ≠ X b) (t : ℝ) : hL X Y a b t = hL X Y b a t := by
  have h1 : X b - X a ≠ 0 := sub_ne_zero.mpr h.symm
  have h2 : X a - X b ≠ 0 := sub_ne_zero.mpr h
  unfold hL; field_simp; ring

theorem DL_sl {X Y : V → ℝ} {a b : V} (h : X a ≠ X b) (c : V) :
    DL X Y a b c = (X b - X a) * (Y c - hL X Y a b (X c)) := by
  have := Y_sl (Y := Y) h
  rw [hL_sl]; unfold DL
  linear_combination (-(X c - X a)) * this

theorem CrL.symm {X Y : V → ℝ} {a b c d : V} (h : CrL X Y a b c d) : CrL X Y c d a b := ⟨h.2, h.1⟩

/-- two segments that change their vertical order cross -/
theorem cross_of_change {X Y : V → ℝ} {a b c d : V} {t0 t1 : ℝ} (hab : X a < X b) (hcd : X c < X d)
    (h0a : X a ≤ t0) (h0c : X c ≤ t0) (h01 : t0 < t1) (h1b : t1 ≤ X b) (h1d : t1 ≤ X d)
    (H0 : hL X Y a b t0 < hL X Y c d t0) (H1 : hL X Y c d t1 < hL X Y a b t1) :
    CrL X Y a b c d := by
  have eb := Y_sl (Y := Y) hab.ne
  have ed := Y_sl (Y := Y) hcd.ne
  rw [hL_sl, hL_sl] at H0 H1
  unfold CrL
  rw [DL_sl hab.ne, DL_sl hab.ne, DL_sl hcd.ne, DL_sl hcd.ne, hL_sl, hL_sl, hL_sl, hL_sl, eb, ed]
  set s := sl X Y a b
  set u := sl X Y c d
  have hus : u < s := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.mpr hcon) (sub_nonneg.mpr h01.le)]
  have k1 := mul_nonneg (sub_nonneg.mpr hus.le) (sub_nonneg.mpr h0a)
  have k2 := mul_nonneg (sub_nonneg.mpr hus.le) (sub_nonneg.mpr h0c)
  have k3 := mul_nonneg (sub_nonneg.mpr hus.le) (sub_nonneg.mpr h1b)
  have k4 := mul_nonneg (sub_nonneg.mpr hus.le) (sub_nonneg.mpr h1d)
  have e1 : 0 < Y c - (Y a + s * (X c - X a)) := by nlinarith
  have e2 : Y c + u * (X d - X c) - (Y a + s * (X d - X a)) < 0 := by nlinarith
  have e3 : Y a - (Y c + u * (X a - X c)) < 0 := by nlinarith
  have e4 : 0 < Y a + s * (X b - X a) - (Y c + u * (X b - X c)) := by nlinarith
  have p1 := sub_pos.mpr hab
  have p2 := sub_pos.mpr hcd
  exact ⟨mul_neg_of_pos_of_neg (mul_pos p1 e1) (mul_neg_of_pos_of_neg p1 e2),
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p2 e3) (mul_pos p2 e4)⟩

/-- an edge `cd` that passes strictly between `p` and the segment `a hi` starts inside the cone -/
theorem inside {X Y : V → ℝ} (hX : Function.Injective X)
    (hD : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL X Y a b c ≠ 0) {a lo hi p c d : V}
    (hap : X a < X p) (hlo : X p ≤ X lo) (hhi : X p < X hi) (hs : sl X Y a lo ≤ sl X Y a p)
    (hcp : X c < X p) (hpd : X p < X d) (h1 : Y p < hL X Y c d (X p))
    (h2 : hL X Y c d (X p) < hL X Y a hi (X p)) (nlo : ¬ CrL X Y a lo c d)
    (nhi : ¬ CrL X Y a hi c d) :
    (c = a ∧ sl X Y a p < sl X Y a d ∧ sl X Y a d < sl X Y a hi) ∨
    (X a < X c ∧ sl X Y a lo ≤ sl X Y a c ∧ sl X Y a c ≤ sl X Y a hi) := by
  have eYp := Y_sl (Y := Y) hap.ne
  have hpos := sub_pos.mpr hap
  have hlp : hL X Y a lo (X p) ≤ Y p := by
    rw [hL_sl, eYp]
    nlinarith [mul_le_mul_of_nonneg_right hs hpos.le]
  have hahi := hap.trans hhi
  have halo := hap.trans_le hlo
  by_cases hca : c = a
  · subst hca
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · rw [hL_sl, eYp] at h1
      exact lt_of_mul_lt_mul_right (by linarith) hpos.le
    · rw [hL_sl, hL_sl] at h2
      exact lt_of_mul_lt_mul_right (by linarith) hpos.le
  right
  have hcd := hcp.trans hpd
  rcases lt_or_gt_of_ne (fun e => hca (hX e)) with h | h
  · exfalso
    have hda : d ≠ a := fun e => by rw [e] at hpd; exact lt_asymm hap hpd
    have h3 := hD c d a (fun e => by rw [e] at hcd; exact lt_irrefl _ hcd) hca hda
    rw [DL_sl hcd.ne] at h3
    have h4 : Y a - hL X Y c d (X a) ≠ 0 := right_ne_zero_of_mul h3
    rcases lt_or_gt_of_ne h4 with h5 | h5
    · exact nhi (cross_of_change hahi hcd le_rfl h.le hap hhi.le hpd.le
        (by rw [hL_left]; linarith) h2)
    · exact nlo (cross_of_change hcd halo h.le le_rfl hap hpd.le hlo
        (by rw [hL_left]; linarith) (by linarith)).symm
  · refine ⟨h, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      refine nlo (cross_of_change hcd halo le_rfl h.le hcp hpd.le hlo ?_ (by linarith)).symm
      rw [hL_left, hL_sl, Y_sl (Y := Y) h.ne]
      nlinarith [mul_lt_mul_of_pos_right hcon (sub_pos.mpr h)]
    · by_contra hcon
      push Not at hcon
      refine nhi (cross_of_change hahi hcd h.le le_rfl hcp hhi.le hpd.le ?_ h2)
      rw [hL_left, hL_sl, Y_sl (Y := Y) h.ne]
      nlinarith [mul_lt_mul_of_pos_right hcon (sub_pos.mpr h)]

/-! reflections -/
theorem hL_negY (X Y : V → ℝ) (a b : V) (t : ℝ) : hL X (fun v => - Y v) a b t = - hL X Y a b t := by
  unfold hL; ring
theorem sl_negY (X Y : V → ℝ) (a b : V) : sl X (fun v => - Y v) a b = - sl X Y a b := by
  unfold sl; ring
theorem DL_negY (X Y : V → ℝ) (a b c : V) : DL X (fun v => - Y v) a b c = - DL X Y a b c := by
  unfold DL; ring
theorem CrL_negY (X Y : V → ℝ) (a b c d : V) : CrL X (fun v => - Y v) a b c d ↔ CrL X Y a b c d := by
  unfold CrL; simp only [DL_negY, neg_mul_neg]
theorem hL_negX (X Y : V → ℝ) (a b : V) (t : ℝ) : hL (fun v => - X v) Y a b (-t) = hL X Y a b t := by
  unfold hL
  rw [show (-t - -X a) / (-X b - -X a) = (t - X a) / (X b - X a) by
    rw [← neg_div_neg_eq]; congr 1 <;> ring]
theorem DL_negX (X Y : V → ℝ) (a b c : V) : DL (fun v => - X v) Y a b c = - DL X Y a b c := by
  unfold DL; ring
theorem CrL_negX (X Y : V → ℝ) (a b c d : V) : CrL (fun v => - X v) Y a b c d ↔ CrL X Y a b c d := by
  unfold CrL; simp only [DL_negX, neg_mul_neg]
theorem Sp_negX (X : V → ℝ) (a b : V) (t : ℝ) : Sp (fun v => - X v) a b (-t) ↔ Sp X a b t := by
  unfold Sp; simp only [neg_lt_neg_iff]; tauto
theorem Wall_negX (X Y : V → ℝ) (E : V → V → Prop) (a b v : V) :
    Wall (fun v => - X v) Y E a b v ↔ Wall X Y E a b v := by
  unfold Wall; simp only [Sp_negX, hL_negX]

theorem sl_ne {X Y : V → ℝ} (hD : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL X Y a b c ≠ 0) {a b p : V}
    (hb : X a < X b) (hp : X a < X p) (hbp : b ≠ p) : sl X Y a b ≠ sl X Y a p := by
  intro e
  have hab : a ≠ b := fun e => by rw [e] at hb; exact lt_irrefl _ hb
  have hap : a ≠ p := fun e => by rw [e] at hp; exact lt_irrefl _ hp
  refine hD a b p hab hap hbp ?_
  rw [DL_sl hb.ne, hL_sl, e, Y_sl (Y := Y) hp.ne]; ring

/-- the pivot of a set of candidates on the right of `a` -/
theorem pivot [Fintype V] {X Y : V → ℝ} {E : V → V → Prop} (hX : Function.Injective X)
    (hD : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL X Y a b c ≠ 0) (hE : ∀ a b, E a b → E b a)
    (a : V) (S : Finset V) (hS : S.Nonempty) (h1 : ∀ b ∈ S, X a < X b)
    (h2 : ∀ b ∈ S, ∀ c d, E c d → ¬ CrL X Y a b c d) :
    ∃ p, (∃ b ∈ S, sl X Y a b ≤ sl X Y a p) ∧ (∃ b ∈ S, sl X Y a p ≤ sl X Y a b) ∧
      ∀ b ∈ S, b ≠ p → (Wall X Y E a b p ∨ E a p) ∧ sl X Y a b ≠ sl X Y a p := by
  classical
  set C : Finset V := Finset.univ.filter fun v => X a < X v ∧ (∃ b ∈ S, sl X Y a b ≤ sl X Y a v) ∧
    (∃ b ∈ S, sl X Y a v ≤ sl X Y a b) with hC
  have hSC : ∀ b ∈ S, b ∈ C := fun b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 b hb, ⟨b, hb, le_rfl⟩, ⟨b, hb, le_rfl⟩⟩
  by_cases hcase : ∃ p ∈ C, E a p
  · obtain ⟨p, hp, hEp⟩ := hcase
    obtain ⟨_, hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hp2, hp3, fun b hb hbp => ⟨Or.inr hEp, sl_ne hD (h1 b hb) hp1 hbp⟩⟩
  obtain ⟨p, hp, hmin⟩ := C.exists_min_image X (hS.imp hSC)
  obtain ⟨_, hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hp2, hp3, fun b hb hbp => ⟨Or.inl ?_, sl_ne hD (h1 b hb) hp1 hbp⟩⟩
  have hpb : X p < X b := lt_of_le_of_ne (hmin b (hSC b hb)) fun e => hbp (hX e).symm
  refine ⟨Or.inl ⟨hp1, hpb⟩, ?_⟩
  -- no edge separates `p` from the segment `ab`
  have main : ∀ c d, E c d → X c < X p → X p < X d →
      ¬ ((Y p < hL X Y c d (X p) ∧ hL X Y c d (X p) < hL X Y a b (X p)) ∨
         (hL X Y a b (X p) < hL X Y c d (X p) ∧ hL X Y c d (X p) < Y p)) := by
    intro c d hcd hcp hpd hbad
    have fin : ∀ q, X a < X q → (∃ b ∈ S, sl X Y a b ≤ sl X Y a q) →
        (∃ b ∈ S, sl X Y a q ≤ sl X Y a b) → q ∈ C := fun q q1 q2 q3 =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, q1, q2, q3⟩
    rcases hbad with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain ⟨lo, hlo, hlo'⟩ := hp2
      rcases inside hX hD hp1 (hmin lo (hSC lo hlo)) hpb hlo' hcp hpd h3 h4 (h2 lo hlo c d hcd)
        (h2 b hb c d hcd) with ⟨rfl, h5, h6⟩ | ⟨h5, h6, h7⟩
      · exact hcase ⟨d, fin d (hp1.trans hpd) ⟨lo, hlo, hlo'.trans h5.le⟩ ⟨b, hb, h6.le⟩, hcd⟩
      · have := hmin c (fin c h5 ⟨lo, hlo, h6⟩ ⟨b, hb, h7⟩)
        linarith
    · obtain ⟨up, hup, hup'⟩ := hp3
      have hD' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL X (fun v => - Y v) a b c ≠ 0 :=
        fun a b c h1 h2 h3 => by rw [DL_negY]; exact neg_ne_zero.mpr (hD a b c h1 h2 h3)
      have key := inside (Y := fun v => - Y v) (lo := up) (hi := b) (p := p) (a := a) (c := c) (d := d)
        hX hD' hp1 (hmin up (hSC up hup)) hpb (by rw [sl_negY, sl_negY]; linarith) hcp hpd
        (by rw [hL_negY]; linarith) (by rw [hL_negY, hL_negY]; linarith)
        (by rw [CrL_negY]; exact h2 up hup c d hcd) (by rw [CrL_negY]; exact h2 b hb c d hcd)
      simp only [sl_negY, neg_lt_neg_iff, neg_le_neg_iff] at key
      rcases key with ⟨rfl, h5, h6⟩ | ⟨h5, h6, h7⟩
      · exact hcase ⟨d, fin d (hp1.trans hpd) ⟨b, hb, h6.le⟩ ⟨up, hup, h5.le.trans hup'⟩, hcd⟩
      · have := hmin c (fin c h5 ⟨b, hb, h7⟩ ⟨up, hup, h6⟩)
        linarith
  intro c d hcd hsp
  rcases hsp with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact main c d hcd h3 h4
  · have := main d c (hE _ _ hcd) h3 h4
    rwa [hL_symm (h3.trans h4).ne] at this

open Classical in
/-- few light candidates on the right -/
theorem deg_right [Fintype V] {X Y : V → ℝ} {E : V → V → Prop} (hX : Function.Injective X)
    (hD : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL X Y a b c ≠ 0) (hE : ∀ a b, E a b → E b a)
    (a : V) (W D : ℕ) (hN : (Finset.univ.filter (E a)).card ≤ D) :
    (Finset.univ.filter fun b => X a < X b ∧ (∀ c d, E c d → ¬ CrL X Y a b c d) ∧
      (Finset.univ.filter (Wall X Y E a b)).card ≤ W).card < 2 ^ (W + D + 1) := by
  refine tree_count (sl X Y a) (W + D) _
    (fun b => Finset.univ.filter (Wall X Y E a b) ∪ Finset.univ.filter (E a)) ?_ ?_
  · intro b hb
    have := (Finset.mem_filter.mp hb).2.2.2
    exact (Finset.card_union_le _ _).trans (add_le_add this hN)
  · intro S hS hne
    obtain ⟨p, h1, h2, h3⟩ := pivot hX hD hE a S hne
      (fun b hb => (Finset.mem_filter.mp (hS hb)).2.1)
      (fun b hb => (Finset.mem_filter.mp (hS hb)).2.2.1)
    refine ⟨p, h1, h2, fun b hb hbp => ⟨?_, (h3 b hb hbp).2⟩⟩
    rcases (h3 b hb hbp).1 with h4 | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)

open Classical in
/-- one decoding step: an edge, or an uncrossed segment with at most `W` walls -/
def St [Fintype V] (X Y : V → ℝ) (E : V → V → Prop) (W : ℕ) (a b : V) : Prop :=
  E a b ∨ ((∀ c d, E c d → ¬ CrL X Y a b c d) ∧ (Finset.univ.filter (Wall X Y E a b)).card ≤ W)

open Classical in
theorem deg_St [Fintype V] {X Y : V → ℝ} {E : V → V → Prop} (hX : Function.Injective X)
    (hD : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL X Y a b c ≠ 0) (hE : ∀ a b, E a b → E b a)
    (W D : ℕ) (hN : ∀ a, (Finset.univ.filter (E a)).card ≤ D) (a : V) :
    (Finset.univ.filter (St X Y E W a)).card ≤ D + 1 + 2 * 2 ^ (W + D + 1) := by
  have h1 := deg_right hX hD hE a W D (hN a)
  have h2 := deg_right (X := fun v => - X v) (Y := Y) (E := E) (fun u v e => hX (neg_injective e))
    (fun a b c h1 h2 h3 => by rw [DL_negX]; exact neg_ne_zero.mpr (hD a b c h1 h2 h3)) hE a W D (hN a)
  simp only [CrL_negX, neg_lt_neg_iff] at h2
  have h3 : ∀ b, Finset.univ.filter (Wall (fun v => - X v) Y E a b) =
      Finset.univ.filter (Wall X Y E a b) := fun b =>
    Finset.filter_congr fun v _ => Wall_negX X Y E a b v
  simp only [h3] at h2
  set R := Finset.univ.filter fun b => X a < X b ∧ (∀ c d, E c d → ¬ CrL X Y a b c d) ∧
      (Finset.univ.filter (Wall X Y E a b)).card ≤ W
  set L := Finset.univ.filter fun b => X b < X a ∧ (∀ c d, E c d → ¬ CrL X Y a b c d) ∧
      (Finset.univ.filter (Wall X Y E a b)).card ≤ W
  have h4 : Finset.univ.filter (St X Y E W a) ⊆
      insert a (Finset.univ.filter (E a) ∪ (R ∪ L)) := by
    intro b hb
    by_cases hba : b = a
    · exact Finset.mem_insert.mpr (Or.inl hba)
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
    rcases (Finset.mem_filter.mp hb).2 with h5 | h5
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩)
    · refine Or.inr (Finset.mem_union.mpr ?_)
      rcases lt_or_gt_of_ne (fun e => hba (hX e)) with h6 | h6
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6, h5⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6, h5⟩)
  have h5 := Finset.card_le_card h4
  have h6 := Finset.card_insert_le a (Finset.univ.filter (E a) ∪ (R ∪ L))
  have h7 := Finset.card_union_le (Finset.univ.filter (E a)) (R ∪ L)
  have h8 := Finset.card_union_le R L
  have h9 := hN a
  omega

end labels

/-! ### From indices to labels -/

/-- among the edges over a vertex of height `y` take the one next to `y` towards edge `i` -/
theorem nearest (n : ℕ) (P : ℕ → Prop) (H : ℕ → ℝ) (y : ℝ) (i : ℕ) (hi : i + 1 < n) (hP : P i) :
    ∃ e, e + 1 < n ∧ P e ∧ (e = i ∨ (y < H e ∧ H e < H i) ∨ (H i < H e ∧ H e < y)) ∧
      ∀ j, j + 1 < n → P j → ¬ ((y < H j ∧ H j < H e) ∨ (H e < H j ∧ H j < y)) := by
  classical
  set T := (Finset.range n).filter fun e => e + 1 < n ∧ P e ∧
    (e = i ∨ (y < H e ∧ H e < H i) ∨ (H i < H e ∧ H e < y)) with hT
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hP, Or.inl rfl⟩
  obtain ⟨e, he, hmin⟩ := T.exists_min_image (fun e => |H e - y|) ⟨i, hiT⟩
  obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp he
  refine ⟨e, h1, h2, h3, fun j hj hPj hbad => ?_⟩
  have hjT : j ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj, hPj, Or.inr ?_⟩
    rcases h3 with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hbad
    · rcases hbad with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact Or.inl ⟨h5, h6.trans h4⟩
      · linarith
    · rcases hbad with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · linarith
      · exact Or.inr ⟨h3.trans h5, h6⟩
  have h4 := hmin j hjT
  rcases hbad with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h4; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h4; linarith

section transfer
variable {m : ℕ} (x : Fin (m + 2) → Plane) (f : Fin (m + 2) → Fin (m + 2))

/-- abscissa and ordinate of a label -/
def LX (v : Fin (m + 2)) : ℝ := x v 0
def LY (v : Fin (m + 2)) : ℝ := x v 1

theorem px_lab {i : ℕ} (hi : i < m + 2) : px x f i = LX x (f ⟨i, hi⟩) := by simp [px, hi, LX]
theorem py_lab {i : ℕ} (hi : i < m + 2) : py x f i = LY x (f ⟨i, hi⟩) := by simp [py, hi, LY]

theorem det_lab {a b c : ℕ} (ha : a < m + 2) (hb : b < m + 2) (hc : c < m + 2) :
    det (px x f) (py x f) a b c = DL (LX x) (LY x) (f ⟨a, ha⟩) (f ⟨b, hb⟩) (f ⟨c, hc⟩) := by
  unfold det DL
  rw [px_lab x f ha, px_lab x f hb, px_lab x f hc, py_lab x f ha, py_lab x f hb, py_lab x f hc]

theorem ht_lab {i : ℕ} (hi : i + 1 < m + 2) (t : ℝ) :
    ht (px x f) (py x f) i t = hL (LX x) (LY x) (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) t := by
  unfold ht hL
  rw [px_lab x f (i := i) (by omega), px_lab x f hi, py_lab x f (i := i) (by omega), py_lab x f hi]

theorem spn_lab {i : ℕ} (hi : i + 1 < m + 2) (t : ℝ) :
    Spn (px x f) i t ↔ Sp (LX x) (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) t := by
  unfold Spn Sp
  rw [px_lab x f (i := i) (by omega), px_lab x f hi]

end transfer

theorem CrL_swapR {V : Type*} {X Y : V → ℝ} {a b c d : V} (h : CrL X Y a b c d) : CrL X Y a b d c := by
  refine ⟨by rw [mul_comm]; exact h.1, ?_⟩
  have e : ∀ q, DL X Y d c q = - DL X Y c d q := fun q => by unfold DL; ring
  rw [e, e, neg_mul_neg]; exact h.2

open Classical in
theorem St.symm {V : Type*} [Fintype V] {X Y : V → ℝ} {E : V → V → Prop} {W : ℕ} {a b : V}
    (hX : Function.Injective X) (hE : ∀ a b, E a b → E b a) (h : St X Y E W a b) :
    St X Y E W b a := by
  by_cases hab : a = b
  · subst hab; exact h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (hE _ _ h)
  · refine Or.inr ⟨fun c d hcd hc => h1 c d hcd (CrL_swapR hc.symm).symm, ?_⟩
    refine le_trans (le_of_eq (congrArg _ (Finset.filter_congr fun v _ => ?_))) h2
    unfold Wall
    have e : ∀ t, hL X Y b a t = hL X Y a b t := hL_symm fun e => hab (hX e).symm
    have e' : ∀ t, Sp X b a t ↔ Sp X a b t := fun t => by unfold Sp; tauto
    simp only [e, e']

section move
variable {m : ℕ} {x : Fin (m + 2) → Plane} {f : Fin (m + 2) → Fin (m + 2)}
  {h : Fin (m + 1) → Fin (m + 2)} {K r x0 : ℕ} {g : ℕ → ℕ}

theorem adj_new (hh : ∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩)
    {a b : ℕ} (ha : a < m + 2) (hb : b < m + 2) (H : NewAdj (m + 2) g a b) :
    Adj h (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
  obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := H
  · exact ⟨i, by omega, Or.inl ⟨hh ⟨i, by omega⟩ ha, hh ⟨i + 1, by omega⟩ hb⟩⟩
  · exact ⟨i, by omega, Or.inr ⟨hh ⟨i, by omega⟩ hb, hh ⟨i + 1, by omega⟩ ha⟩⟩

open Classical in
/-- a light edge of the old path is a decoding step -/
theorem light_step (hf : Function.Injective f)
    (mv : IsMove (m + 2) (det (px x f) (py x f)) (LightK (px x f) (py x f) (m + 2) K) r x0 g)
    (hh : ∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩)
    {i : ℕ} (hi : i + 1 < m + 2) (hl : LightK (px x f) (py x f) (m + 2) K i) :
    St (LX x) (LY x) (Adj h) (8 * K) (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
  by_cases hn : NewAdj (m + 2) g i (i + 1)
  · exact Or.inl (adj_new hh _ _ hn)
  refine Or.inr ⟨?_, ?_⟩
  · have key : ∀ j (hj : j + 1 < m + 1), ¬ CrL (LX x) (LY x) (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
        (h ⟨j, by omega⟩) (h ⟨j + 1, hj⟩) := by
      intro j hj hc
      have g1 := mv.lt j (by omega)
      have g2 := mv.lt (j + 1) (by omega)
      refine mv.nx i j hi (by omega) ?_
      unfold Cr
      rw [det_lab x f (by omega) hi g1, det_lab x f (by omega) hi g2, det_lab x f g1 g2 (by omega),
        det_lab x f g1 g2 hi, ← hh ⟨j, by omega⟩ g1, ← hh ⟨j + 1, by omega⟩ g2]
      exact hc
    rintro c d ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hc
    · exact key j hj hc
    · exact key j hj (CrL_swapR hc)
  · set X := px x f with hX
    set Y := py x f with hY
    set R := (Finset.range (m + 2)).filter fun e => e + 1 < m + 2 ∧ ¬ NewAdj (m + 2) g e (e + 1) with hR
    have hRc : R.card ≤ 8 := by
      refine le_trans (le_of_eq ?_) mv.few
      rw [← Set.ncard_coe_finset]
      refine congrArg Set.ncard (Set.ext fun e => ⟨fun h => ?_, fun h => ?_⟩)
      · exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := h.1; omega), h⟩)
    set T : ℕ → Finset (Fin (m + 2)) := fun e => Finset.univ.filter fun v =>
      ∃ j, ∃ hj : j < m + 2, f ⟨j, hj⟩ = v ∧ Hit X Y (m + 2) j e with hT
    have hTc : ∀ e ∈ R, (T e).card ≤ K := by
      intro e he
      obtain ⟨_, he1, he2⟩ := Finset.mem_filter.mp he
      have hle : LightK X Y (m + 2) K e := (mv.rem e he1 he2).1
      refine le_trans ?_ hle
      have hsub : ((T e : Finset (Fin (m + 2))) : Set (Fin (m + 2))) ⊆
          (fun j : ℕ => if hj : j < m + 2 then f ⟨j, hj⟩ else f 0) ''
            {v | v < m + 2 ∧ Hit X Y (m + 2) v e} := by
        intro v hv
        obtain ⟨j, hj, hv1, hv2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        exact ⟨j, ⟨hj, hv2⟩, by simp only [hj, dif_pos]; exact hv1⟩
      have hfin : {v | v < m + 2 ∧ Hit X Y (m + 2) v e}.Finite :=
        (Set.finite_Iio (m + 2)).subset fun v hv => hv.1
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
    have hsub : Finset.univ.filter (Wall (LX x) (LY x) (Adj h) (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ⊆
        R.biUnion T := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨⟨j, hj⟩, rfl⟩ := (Finite.injective_iff_surjective.mp hf) v
      obtain ⟨e, he1, he2, he3, he4⟩ := nearest (m + 2) (fun e => Spn X e (X j))
        (fun e => ht X Y e (X j)) (Y j) i hi
        (by rw [hX, spn_lab x f hi, px_lab x f hj]; exact hv1)
      have hne : ¬ NewAdj (m + 2) g e (e + 1) := by
        intro hna
        rcases he3 with rfl | he3
        · exact hn hna
        · refine hv2 _ _ (adj_new hh (by omega) he1 hna) ?_ ?_
          · have := (spn_lab x f he1 (X j)).mp he2
            rw [hX, px_lab x f hj] at this; exact this
          · rw [hX, hY, ht_lab x f he1, ht_lab x f hi, px_lab x f hj, py_lab x f hj] at he3
            exact he3
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), he1, hne⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl, he2, he4⟩
    calc _ ≤ (R.biUnion T).card := Finset.card_le_card hsub
      _ ≤ R.card * K := Finset.card_biUnion_le_card_mul _ _ _ hTc
      _ ≤ 8 * K := Nat.mul_le_mul_right _ hRc

/-- everything the move can reach lies in the ball -/
theorem rch_ball (hxi : Function.Injective (LX x)) (hf : Function.Injective f)
    (mv : IsMove (m + 2) (det (px x f) (py x f)) (LightK (px x f) (py x f) (m + 2) K) r x0 g)
    (hh : ∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩) :
    ∀ (s b : ℕ) (hb : b < m + 2),
      Rch (m + 2) (LightK (px x f) (py x f) (m + 2) K) g s x0 b →
      f ⟨b, hb⟩ ∈ Bl (St (LX x) (LY x) (Adj h) (8 * K)) (f ⟨x0, mv.x_lt⟩) s := by
  intro s
  induction s with
  | zero =>
    intro b hb H
    have : x0 = b := H
    subst this
    exact mem_Bl_zero
  | succ s ih =>
    intro b hb H
    refine mem_Bl_succ ?_
    rcases H with H | ⟨c, H1, H2⟩
    · exact Or.inl (ih b hb H)
    · refine Or.inr ?_
      have hc : c < m + 2 := by
        rcases H2 with ⟨i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨i, hi, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact mv.lt i (by omega)
        · exact mv.lt (i + 1) (by omega)
        · omega
        · omega
      refine ⟨_, ih c hc H1, ?_⟩
      rcases H2 with H2 | ⟨i, hi, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl (adj_new hh _ _ H2)
      · exact light_step hf mv hh hi hl
      · exact (light_step hf mv hh hi hl).symm hxi fun _ _ => Adj.symm

/-- outside the ball the two paths have the same edges -/
theorem agree (hxi : Function.Injective (LX x)) (hf : Function.Injective f)
    (mv : IsMove (m + 2) (det (px x f) (py x f)) (LightK (px x f) (py x f) (m + 2) K) r x0 g)
    (hh : ∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩) (a b : Fin (m + 2))
    (hab : ¬ (a ∈ Bl (St (LX x) (LY x) (Adj h) (8 * K)) (f ⟨x0, mv.x_lt⟩) r ∧
      b ∈ Bl (St (LX x) (LY x) (Adj h) (8 * K)) (f ⟨x0, mv.x_lt⟩) r)) :
    Adj f a b ↔ Adj h a b := by
  have hball := rch_ball hxi hf mv hh r
  constructor
  · rintro ⟨i, hi, H⟩
    by_cases hn : NewAdj (m + 2) g i (i + 1)
    · have := adj_new hh (by omega) hi hn
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact this
      · exact this.symm
    · obtain ⟨_, h1, h2⟩ := mv.rem i hi hn
      have h3 := hball _ (by omega) h1
      have h4 := hball _ hi h2
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨h3, h4⟩ hab
      · exact absurd ⟨h4, h3⟩ hab
  · rintro ⟨i, hi, H⟩
    have g1 := mv.lt i (by omega)
    have g2 := mv.lt (i + 1) (by omega)
    rw [hh ⟨i, by omega⟩ g1, hh ⟨i + 1, hi⟩ g2] at H
    have hna : NewAdj (m + 2) g (g i) (g (i + 1)) := ⟨i, by omega, Or.inl ⟨rfl, rfl⟩⟩
    have key : Adj f (f ⟨g i, g1⟩) (f ⟨g (i + 1), g2⟩) := by
      by_cases c1 : g i + 1 = g (i + 1)
      · exact ⟨g i, by omega, Or.inl ⟨rfl, congrArg f (Fin.ext c1)⟩⟩
      by_cases c2 : g (i + 1) + 1 = g i
      · exact ⟨g (i + 1), by omega, Or.inr ⟨rfl, congrArg f (Fin.ext c2)⟩⟩
      obtain ⟨h1, h2⟩ := mv.add _ _ hna c1 c2
      have h3 := hball _ g1 h1
      have h4 := hball _ g2 h2
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨h3, h4⟩ hab
      · exact absurd ⟨h4, h3⟩ hab
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · exact key.symm

end move

/-- the label omitted by `h` is unique -/
theorem omitted {m : ℕ} {h : Fin (m + 1) → Fin (m + 2)} (hh : Function.Injective h) {u v : Fin (m + 2)}
    (hu : ∀ i, h i ≠ u) (hv : ∀ i, h i ≠ v) : u = v := by
  classical
  by_contra huv
  have h1 : (Finset.univ.image h).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hh, Finset.card_univ, Fintype.card_fin]
  have h2 : v ∉ Finset.univ.image h := by simpa using hv
  have h3 : u ∉ insert v (Finset.univ.image h) := by simpa [huv] using hu
  have h4 := Finset.card_le_univ (insert u (insert v (Finset.univ.image h)))
  rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2, h1, Fintype.card_fin] at h4
  omega

open Classical in
theorem decode_main : DecodeStmt := by
  intro K r
  set c : ℕ := 2 + 1 + 2 * 2 ^ (8 * K + 2 + 1) with hc
  refine ⟨2 ^ ((c + 1) ^ r * (c + 1) ^ r) * 2, ?_⟩
  intro m x hx h hhi _
  set F := {f : Fin (m + 2) → Fin (m + 2) | Function.Injective f ∧ Noncrossing (n := m + 1) (x ∘ f) ∧
        ArisesFrom K r x f h} with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨f0, hf0⟩
  · rw [h0]; simp
  have hxi : Function.Injective (LX x) := fun u v e => by
    by_contra huv; exact hx.1 u v huv e
  have hD : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → DL (LX x) (LY x) a b c ≠ 0 := hx.2
  have hom : ∀ {f : Fin (m + 2) → Fin (m + 2)} {x0 : ℕ} {g : ℕ → ℕ}, Function.Injective f →
      ∀ (mv : IsMove (m + 2) (det (px x f) (py x f)) (LightK (px x f) (py x f) (m + 2) K) r x0 g),
      (∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩) → ∀ i, h i ≠ f ⟨x0, mv.x_lt⟩ := by
    intro f x0 g hf mv hh i e
    rw [hh i (mv.lt i (by omega))] at e
    have := hf e
    simp only [Fin.mk.injEq] at this
    exact mv.ne i (by omega) this
  obtain ⟨hf0i, _, x00, g0, mv0, hh0⟩ := hf0
  set z := f0 ⟨x00, mv0.x_lt⟩ with hz
  set B := Bl (St (LX x) (LY x) (Adj h) (8 * K)) z r with hB
  have hBc : B.card ≤ (c + 1) ^ r :=
    card_Bl (fun a => deg_St hxi hD (fun _ _ => Adj.symm) (8 * K) 2 (card_nbr hhi) a) r
  have hag : ∀ f ∈ F, ∀ a b, ¬ (a ∈ B ∧ b ∈ B) → (Adj f a b ↔ Adj h a b) := by
    rintro f ⟨hfi, _, x0, g, mv, hh⟩ a b hab
    have e : f ⟨x0, mv.x_lt⟩ = z := omitted hhi (hom hfi mv hh) (hom hf0i mv0 hh0)
    refine agree hxi hfi mv hh a b ?_
    rw [e]; exact hab
  let Φ : (Fin (m + 2) → Fin (m + 2)) → Finset (Fin (m + 2) × Fin (m + 2)) × Bool := fun f =>
    ((B ×ˢ B).filter fun p => Adj f p.1 p.2, decide (f 0 < f (Fin.last (m + 1))))
  have hmaps : ∀ f ∈ F, Φ f ∈
      (((B ×ˢ B).powerset ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _) := by
    intro f _
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hinj : Set.InjOn Φ F := by
    intro f1 h1 f2 h2 e
    have e1 : ((B ×ˢ B).filter fun p => Adj f1 p.1 p.2) = (B ×ˢ B).filter fun p => Adj f2 p.1 p.2 :=
      congrArg Prod.fst e
    have e2 : decide (f1 0 < f1 (Fin.last (m + 1))) = decide (f2 0 < f2 (Fin.last (m + 1))) :=
      congrArg Prod.snd e
    have hiff : ∀ a b, Adj f1 a b ↔ Adj f2 a b := by
      intro a b
      by_cases hab : a ∈ B ∧ b ∈ B
      · have := Finset.ext_iff.mp e1 (a, b)
        simpa [Finset.mem_filter, Finset.mem_product, hab.1, hab.2] using this
      · rw [hag f1 h1 a b hab, hag f2 h2 a b hab]
    rcases eq_or_rev h1.1 ⟨h2.1, Finite.injective_iff_surjective.mp h2.1⟩ hiff with h3 | h3
    · exact h3
    · exfalso
      have a1 : f1 0 = f2 (Fin.last (m + 1)) := by rw [h3]; simp
      have a2 : f1 (Fin.last (m + 1)) = f2 0 := by rw [h3]; simp
      rw [a1, a2, decide_eq_decide] at e2
      have hne : f2 0 ≠ f2 (Fin.last (m + 1)) := fun e => by
        have := h2.1 e
        simp [Fin.ext_iff] at this
      rcases lt_or_gt_of_ne hne with h4 | h4
      · exact lt_asymm h4 (e2.mpr h4)
      · exact lt_asymm h4 (e2.mp h4)
  calc F.ncard ≤ ((((B ×ˢ B).powerset ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _)).ncard :=
        Set.ncard_le_ncard_of_injOn Φ hmaps hinj (Finset.finite_toSet _)
    _ = 2 ^ (B.card * B.card) * 2 := by
        rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_powerset, Finset.card_product]
        simp
    _ ≤ 2 ^ ((c + 1) ^ r * (c + 1) ^ r) * 2 := by
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hBc hBc))

end OMA.P156193.Dec

/-- MODULE Decode: bounded multiplicity of the surgery. -/
theorem OMA.P156193.decode : OMA.P156193.DecodeStmt := OMA.P156193.Dec.decode_main

end

/-! ### Part: Plan -/

section

open OMA.S_mo_156193 MO156193

namespace OMA.P156193

theorem px_lt {N k : ℕ} (x : Fin N → Plane) (f : Fin k → Fin N) {i : ℕ} (h : i < k) :
    px x f i = x (f ⟨i, h⟩) 0 := by simp [px, h]
theorem py_lt {N k : ℕ} (x : Fin N → Plane) (f : Fin k → Fin N) {i : ℕ} (h : i < k) :
    py x f i = x (f ⟨i, h⟩) 1 := by simp [py, h]

theorem xinj_of_generic {N k : ℕ} {x : Fin N → Plane} (hx : Generic x) {f : Fin k → Fin N}
    (hf : Function.Injective f) : XInj (px x f) k := by
  intro i j hi hj hij
  rw [px_lt x f hi, px_lt x f hj]
  exact hx.1 _ _ fun h => hij (by simpa using hf h)

theorem nd_of_generic {N k : ℕ} {x : Fin N → Plane} (hx : Generic x) {f : Fin k → Fin N}
    (hf : Function.Injective f) : ND (det (px x f) (py x f)) k := by
  intro a b c ha hb hc hab hac hbc
  unfold det
  rw [px_lt x f ha, px_lt x f hb, px_lt x f hc, py_lt x f ha, py_lt x f hb, py_lt x f hc]
  exact hx.2 _ _ _ (fun h => hab (by simpa using hf h)) (fun h => hac (by simpa using hf h))
    (fun h => hbc (by simpa using hf h))

theorem nc_castSucc {m : ℕ} {x : Fin (m + 2) → Plane} {f : Fin (m + 2) → Fin (m + 2)}
    (h : Noncrossing (n := m + 1) (x ∘ f)) :
    Noncrossing (n := m) (x ∘ (f ∘ Fin.castSucc)) := by
  intro i j hij
  exact h i.castSucc j.castSucc fun e => hij (Fin.castSucc_injective _ e)

/-- the determinant of the new path in terms of the old indices -/
theorem det_comp {m : ℕ} {x : Fin (m + 2) → Plane} {f : Fin (m + 2) → Fin (m + 2)}
    {h : Fin (m + 1) → Fin (m + 2)} {g : ℕ → ℕ} (hg : ∀ i, i + 1 < m + 2 → g i < m + 2)
    (hh : ∀ (i : Fin (m + 1)) (hi : g i < m + 2), h i = f ⟨g i, hi⟩)
    {a b c : ℕ} (ha : a < m + 1) (hb : b < m + 1) (hc : c < m + 1) :
    det (px x h) (py x h) a b c = det (px x f) (py x f) (g a) (g b) (g c) := by
  have key : ∀ i (hi : i < m + 1), h ⟨i, hi⟩ = f ⟨g i, hg i (by omega)⟩ := fun i hi =>
    hh ⟨i, hi⟩ (hg i (by omega))
  unfold det
  rw [px_lt x h ha, px_lt x h hb, px_lt x h hc, py_lt x h ha, py_lt x h hb, py_lt x h hc,
    px_lt x f (hg a (by omega)), px_lt x f (hg b (by omega)), px_lt x f (hg c (by omega)),
    py_lt x f (hg a (by omega)), py_lt x f (hg b (by omega)), py_lt x f (hg c (by omega)),
    key a ha, key b hb, key c hc]

open Classical in
theorem assemble (hB : BridgeStmt) (hW : WallStmt) (hD : DecodeStmt) (hL : LocalStmt) :
    ∃ C : ℝ, 0 < C ∧ DetIneq C := by
  obtain ⟨δ, c, r, M, n0, hδ, hc, hL⟩ := hL
  let K : ℕ := ⌈2 / δ⌉₊
  have hK : 2 ≤ δ * (K + 1) := by
    have h1 : 2 / δ ≤ K := Nat.le_ceil _
    have h2 : 2 ≤ K * δ := (div_le_iff₀ hδ).mp h1
    nlinarith
  obtain ⟨Cd, hD⟩ := hD K r
  let C1 : ℝ := (Cd * M : ℕ) / c
  let C2 : ℝ := ((n0 * n0 ^ n0 : ℕ) : ℝ)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2 + 1, by positivity, ?_⟩
  intro m x hx
  set FF : Finset (Fin (m + 2) → Fin (m + 2)) :=
    Finset.univ.filter fun f => Function.Injective f ∧ Noncrossing (n := m + 1) (x ∘ f) with hFF
  set OO : Finset (Fin (m + 1) → Fin (m + 2)) :=
    Finset.univ.filter fun f => Function.Injective f ∧ Noncrossing (n := m) (x ∘ f) with hOO
  have hcF : (Nat.card (Full m x)) = FF.card := by
    unfold Full; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcO : (Nat.card (Omit m x)) = OO.card := by
    unfold Omit; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcF, hcO]
  have hOnn : (0 : ℝ) ≤ OO.card := by positivity
  by_cases hn : m + 2 < n0
  · -- small case
    by_cases h0 : FF.card = 0
    · rw [h0]; simp only [Nat.cast_zero, mul_zero]; positivity
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hf' := (Finset.mem_filter.mp hf).2
    have hO1 : 1 ≤ OO.card := by
      refine Finset.card_pos.mpr ⟨f ∘ Fin.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · exact hf'.1.comp (Fin.castSucc_injective _)
      · exact nc_castSucc hf'.2
    have hF1 : FF.card ≤ n0 ^ n0 := by
      calc FF.card ≤ Fintype.card (Fin (m + 2) → Fin (m + 2)) := Finset.card_le_univ _
        _ = (m + 2) ^ (m + 2) := by simp
        _ ≤ n0 ^ (m + 2) := Nat.pow_le_pow_left hn.le _
        _ ≤ n0 ^ n0 := Nat.pow_le_pow_right (by omega) hn.le
    have h1 : ((m : ℝ) + 2) * FF.card ≤ C2 := by
      have : (m + 2) * FF.card ≤ n0 * n0 ^ n0 := Nat.mul_le_mul hn.le hF1
      calc ((m : ℝ) + 2) * FF.card = (((m + 2) * FF.card : ℕ) : ℝ) := by push_cast; ring
        _ ≤ C2 := by simp only [C2]; exact_mod_cast this
    have h2 : (1 : ℝ) ≤ OO.card := by exact_mod_cast hO1
    nlinarith
  · -- main case
    have hn' : n0 ≤ m + 2 := by omega
    have H : ∀ f ∈ FF, ∃ (S : Finset ℕ) (x0 : ℕ → ℕ) (g : ℕ → ℕ → ℕ),
        c * (m + 2 : ℕ) ≤ (S.card : ℝ) ∧
        (∀ s ∈ S, IsMove (m + 2) (det (px x f) (py x f)) (LightK (px x f) (py x f) (m + 2) K) r
          (x0 s) (g s)) ∧
        ∀ s ∈ S, {s' | s' ∈ S ∧ x0 s' = x0 s ∧ ∀ i, i + 1 < m + 2 → g s' i = g s i}.ncard ≤ M := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      have a1 := xinj_of_generic hx hf'.1
      have a2 := nd_of_generic hx hf'.1
      have a3 := (hB _ _ x hx f hf'.1).mp hf'.2
      refine hL (m + 2) _ _ _ hn' a1 a2 a3 ?_
      have h1 := hW (m + 2) K _ _ a1 a2 a3
      set w := {i | i + 1 < m + 2 ∧ ¬ LightK (px x f) (py x f) (m + 2) K i}.ncard
      have h2 : (w : ℝ) * (K + 1) ≤ 2 * (m + 2 : ℕ) := by exact_mod_cast h1
      have h3 : (0 : ℝ) < K + 1 := by positivity
      have h4 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon h3, mul_le_mul_of_nonneg_right hK h4]
    choose! S x0 g h1 h2 h3 using H
    let Φ : (Σ _ : Fin (m + 2) → Fin (m + 2), ℕ) → (Fin (m + 1) → Fin (m + 2)) :=
      fun p i => if hi : g p.1 p.2 i < m + 2 then p.1 ⟨g p.1 p.2 i, hi⟩ else 0
    have hΦ : ∀ f s, f ∈ FF → s ∈ S f → ∀ (i : Fin (m + 1)) (hi : g f s i < m + 2),
        Φ ⟨f, s⟩ i = f ⟨g f s i, hi⟩ := by
      intro f s _ _ i hi; simp [Φ, hi]
    have hmem : ∀ p ∈ FF.sigma S, Φ p ∈ OO := by
      rintro ⟨f, s⟩ hp
      obtain ⟨hf, hs⟩ := Finset.mem_sigma.mp hp
      have hf' := (Finset.mem_filter.mp hf).2
      have mv := h2 f hf s hs
      have hinj : Function.Injective (Φ ⟨f, s⟩) := by
        intro i j hij
        rw [hΦ f s hf hs i (mv.lt i (by omega)), hΦ f s hf hs j (mv.lt j (by omega))] at hij
        have := hf'.1 hij
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (mv.inj i j (by omega) (by omega) this)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, ?_⟩
      refine (hB _ _ x hx _ hinj).mpr ?_
      intro i j hij hj hcr
      refine mv.nc i j hij (by omega) ?_
      have e := fun a b c (ha : a < m + 1) (hb : b < m + 1) (hc : c < m + 1) =>
        det_comp (x := x) (f := f) (h := Φ ⟨f, s⟩) (g := g f s) mv.lt (hΦ f s hf hs) ha hb hc
      unfold Cr at hcr ⊢
      rw [e _ _ _ (by omega) (by omega) (by omega), e _ _ _ (by omega) (by omega) (by omega),
        e _ _ _ (by omega) (by omega) (by omega), e _ _ _ (by omega) (by omega) (by omega)] at hcr
      exact hcr
    -- lower bound for the number of pairs
    have hlow : c * ((m : ℝ) + 2) * FF.card ≤ ((FF.sigma S).card : ℝ) := by
      rw [Finset.card_sigma]; push_cast
      calc c * ((m : ℝ) + 2) * FF.card = ∑ _f ∈ FF, c * ((m + 2 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ f ∈ FF, ((S f).card : ℝ) := Finset.sum_le_sum fun f hf => h1 f hf
    -- upper bound through the fibres of `Φ`
    have hup : (FF.sigma S).card ≤ OO.card * (Cd * M) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Φ) (t := OO) hmem]
      calc _ ≤ ∑ _h ∈ OO, Cd * M := Finset.sum_le_sum fun h hh => ?_
        _ = OO.card * (Cd * M) := by rw [Finset.sum_const, smul_eq_mul]
      have hh' := (Finset.mem_filter.mp hh).2
      set Fb := (FF.sigma S).filter fun p => Φ p = h with hFb
      have him : (Fb.image Sigma.fst).card ≤ Cd := by
        refine le_trans ?_ (hD m x hx h hh'.1 hh'.2)
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro f hf
        obtain ⟨⟨f', s⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hf, hs⟩ := Finset.mem_sigma.mp hp1
        have hf' := (Finset.mem_filter.mp hf).2
        refine ⟨hf'.1, hf'.2, x0 f' s, g f' s, h2 f' hf s hs, fun i hi => ?_⟩
        rw [← hp2]; exact hΦ f' s hf hs i hi
      have hfb : ∀ b ∈ Fb.image Sigma.fst, (Fb.filter fun a => a.1 = b).card ≤ M := by
        intro b hb
        obtain ⟨⟨f, s⟩, hp, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hf, hs⟩ := Finset.mem_sigma.mp hp1
        have hf' := (Finset.mem_filter.mp hf).2
        have mv := h2 f hf s hs
        refine le_trans ?_ (h3 f hf s hs)
        have hfin : {s' | s' ∈ S f ∧ x0 f s' = x0 f s ∧
            ∀ i, i + 1 < m + 2 → g f s' i = g f s i}.Finite :=
          (S f).finite_toSet.subset fun s' h => h.1
        rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image (f := Sigma.snd)]
        · refine Set.ncard_le_ncard ?_ hfin
          rintro s' ⟨⟨f', s''⟩, hq, rfl⟩
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
          simp only at hq2; subst hq2
          obtain ⟨hq3, hq4⟩ := Finset.mem_filter.mp hq1
          obtain ⟨_, hs'⟩ := Finset.mem_sigma.mp hq3
          have mv' := h2 f' hf s'' hs'
          have hg : ∀ i, i + 1 < m + 2 → g f' s'' i = g f' s i := by
            intro i hi
            have e1 := congrFun (hq4.trans hp2.symm) ⟨i, by omega⟩
            rw [hΦ f' s'' hf hs' ⟨i, by omega⟩ (mv'.lt i hi),
              hΦ f' s hf hs ⟨i, by omega⟩ (mv.lt i hi)] at e1
            have := hf'.1 e1
            simpa using this
          refine ⟨hs', ?_, hg⟩
          -- the missing index is determined
          by_contra hne
          have hcard : ((Finset.range (m + 1)).image (g f' s)).card = m + 1 := by
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro i hi j hj hij
            simp only [Finset.coe_range, Set.mem_Iio] at hi hj
            exact mv.inj i j (by omega) (by omega) hij
          have hsub : (Finset.range (m + 1)).image (g f' s) ⊆
              ((Finset.range (m + 2)).erase (x0 f' s'')).erase (x0 f' s) := by
            intro y hy
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            have hi' : i + 1 < m + 2 := by have := Finset.mem_range.mp hi; omega
            refine Finset.mem_erase.mpr ⟨mv.ne i hi', Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
            · rw [← hg i hi']; exact mv'.ne i hi'
            · exact Finset.mem_range.mpr (mv.lt i hi')
          have h5 := Finset.card_le_card hsub
          rw [hcard, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range] at h5
          · omega
          · exact Finset.mem_range.mpr mv'.x_lt
          · exact Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_range.mpr mv.x_lt⟩
        · rintro ⟨f1, s1⟩ ha ⟨f2, s2⟩ hb' hab
          have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb')).2
          simp only at e1 e2 hab
          subst e1; subst e2; subst hab; rfl
      calc Fb.card ≤ M * (Fb.image Sigma.fst).card := Finset.card_le_mul_card_image _ _ hfb
        _ ≤ M * Cd := Nat.mul_le_mul_left _ him
        _ = Cd * M := Nat.mul_comm _ _
    have hup' : ((FF.sigma S).card : ℝ) ≤ OO.card * ((Cd * M : ℕ) : ℝ) := by exact_mod_cast hup
    have h5 : ((m : ℝ) + 2) * FF.card ≤ C1 * OO.card := by
      have h6 : c * (((m : ℝ) + 2) * FF.card) ≤ ((Cd * M : ℕ) : ℝ) * OO.card := by nlinarith
      have : C1 * OO.card = ((Cd * M : ℕ) : ℝ) * OO.card / c := by simp only [C1]; ring
      rw [this, le_div_iff₀ hc]; linarith
    nlinarith

end OMA.P156193

end

/-! ### Part: Measure -/

section

/-!
# Measure side of MO 156193

The probability statement `OMA.S_mo_156193.main` is deduced from the deterministic counting
inequality `MO156193.DetIneq C`, which compares, for a generic configuration of `m + 2` points,
the number of noncrossing orderings of all points with the number of noncrossing orderings that
omit exactly one point.

Argument:
1. almost every configuration of independent uniform points is `Generic`;
2. for an injective `f : Fin a → Fin b` the map `x ↦ x ∘ f` sends the law of `b` independent
   uniform points to the law of `a` independent uniform points;
3. hence the expected number of injective `f` with `Noncrossing (x ∘ f)` is the number of
   injective maps times the corresponding noncrossing probability;
4. integrating the counting inequality and cancelling the common factor `(m + 2)!` gives
   `(m + 2) * q (m + 1) ≤ C * q m`.

Credit: the lemmas `Meas.measurable_disjoint_openSegment`, `Meas.measurable_noncrossing`,
`Meas.sorted_path_noncrossing`, `Meas.simpleProbability_lower` and `Meas.simpleProbability_pos`
(measurability of the noncrossing event and positivity of its probability) are copied, with their
proofs, from the merged reduction `mo-156193.R4` by @emirhanbakir; the compact-window
measurability technique for open-segment disjointness used there builds on @DoyeonKim3604.
-/

namespace MO156193

open OMA.S_mo_156193



end MO156193

namespace MO156193.Meas

open OMA.S_mo_156193 MeasureTheory Set

/-! ### The law of `n` independent uniform points -/

/-- The law of `n` independent uniform points of the unit square. -/
noncomputable def law (n : ℕ) : Measure (Fin n → Plane) :=
  Measure.pi fun _ : Fin n => uniformSquare

theorem isProbabilityMeasure_uniformSquare : IsProbabilityMeasure uniformSquare := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  unfold uniformSquare
  infer_instance

theorem isProbabilityMeasure_law (n : ℕ) : IsProbabilityMeasure (law n) := by
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  unfold law
  infer_instance

theorem simpleProbability_eq (n : ℕ) :
    simpleProbability n = (law (n + 1)).real {x | Noncrossing x} := rfl

/-- The law of the points is Lebesgue measure restricted to the unit box. -/
theorem law_eq_restrict (n : ℕ) :
    law n = (volume : Measure (Fin n → Plane)).restrict
      (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1) := by
  have h : uniformSquare =
      (volume : Measure Plane).restrict (Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1) := by
    unfold uniformSquare
    rw [volume_pi, Measure.restrict_pi_pi]
  unfold law
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [h]

theorem law_absolutelyContinuous (n : ℕ) : law n ≪ (volume : Measure (Fin n → Plane)) := by
  rw [law_eq_restrict]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-! ### Almost every configuration is generic -/

/-- A graph over all coordinates except `(k, c)` is Lebesgue null: its translates in the direction
of the coordinate `(k, c)` are pairwise disjoint. -/
theorem volume_graph_eq_zero {n : ℕ} (k : Fin n) (c : Fin 2) (h : (Fin n → Plane) → ℝ)
    (hm : Measurable h)
    (hind : ∀ (x : Fin n → Plane) (t : ℝ), h (x - Pi.single k (Pi.single c t)) = h x) :
    (volume : Measure (Fin n → Plane)) {x | x k c = h x} = 0 := by
  refine Measure.addHaar_eq_zero_of_disjoint_translates (volume : Measure (Fin n → Plane))
    (fun m : ℕ => Pi.single k (Pi.single c (1 / ((m : ℝ) + 1)))) ?_ ?_ ?_
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [Pi.norm_single, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_le_one hm0]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · intro p q hpq
    refine Set.disjoint_left.mpr fun x hxp hxq => hpq ?_
    have key : ∀ r : ℕ, ∀ y : Fin n → Plane, y k c = h y →
        Pi.single k (Pi.single c (1 / ((r : ℝ) + 1))) + y = x →
        x k c - 1 / ((r : ℝ) + 1) = h x := by
      intro r y hy hyx
      have h1 : x - Pi.single k (Pi.single c (1 / ((r : ℝ) + 1))) = y := by
        rw [← hyx, add_sub_cancel_left]
      have h2 := hind x (1 / ((r : ℝ) + 1))
      rw [h1] at h2
      rw [← h2, ← hy, ← h1]
      simp
    obtain ⟨_, rfl, y, hy, hyx⟩ := Set.mem_add.mp hxp
    obtain ⟨_, rfl, z, hz, hzx⟩ := Set.mem_add.mp hxq
    have h1 := key p y hy hyx
    have h2 := key q z hz hzx
    have h3 : 1 / ((p : ℝ) + 1) = 1 / ((q : ℝ) + 1) := by linarith
    have h4 : (p : ℝ) + 1 = (q : ℝ) + 1 := by
      simpa using h3
    exact_mod_cast (add_right_cancel h4)
  · exact measurableSet_eq_fun ((measurable_pi_apply c).comp (measurable_pi_apply k)) hm

/-- Two given points have distinct abscissas almost surely. -/
theorem ae_abscissa_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ x ∂(law n), x i 0 ≠ x j 0 := by
  have h0 : (volume : Measure (Fin n → Plane)) {x | x i 0 = x j 0} = 0 := by
    refine volume_graph_eq_zero i 0 (fun x => x j 0)
      ((measurable_pi_apply 0).comp (measurable_pi_apply j)) fun x t => ?_
    simp [Pi.single_eq_of_ne hij.symm]
  have h1 : law n {x | x i 0 = x j 0} = 0 := law_absolutelyContinuous n h0
  rw [ae_iff]
  simpa using h1

/-- If two points have distinct abscissas, collinearity with a third point determines the ordinate
of the third point, so collinearity has probability zero. -/
theorem ae_det_ne_zero {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ x ∂(law n),
      (x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0) ≠ 0 := by
  have hc : ∀ (l : Fin n) (d : Fin 2), Measurable fun x : Fin n → Plane => x l d :=
    fun l d => (measurable_pi_apply d).comp (measurable_pi_apply l)
  have h0 : (volume : Measure (Fin n → Plane))
      {x | x k 1 = x i 1 + (x j 1 - x i 1) * (x k 0 - x i 0) / (x j 0 - x i 0)} = 0 := by
    refine volume_graph_eq_zero k 1
      (fun x => x i 1 + (x j 1 - x i 1) * (x k 0 - x i 0) / (x j 0 - x i 0))
      ((hc i 1).add ((((hc j 1).sub (hc i 1)).mul ((hc k 0).sub (hc i 0))).div
        ((hc j 0).sub (hc i 0)))) fun x t => ?_
    simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk]
  have h1 := law_absolutelyContinuous n h0
  have h2 : ∀ᵐ x ∂(law n),
      ¬ x k 1 = x i 1 + (x j 1 - x i 1) * (x k 0 - x i 0) / (x j 0 - x i 0) := by
    rw [ae_iff]
    simpa using h1
  filter_upwards [ae_abscissa_ne hij, h2] with x hx hx2 h
  apply hx2
  have h3 : x j 0 - x i 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp
  linarith

/-- Almost every configuration is generic. -/
theorem ae_generic (n : ℕ) : ∀ᵐ x ∂(law n), Generic x := by
  have h1 : ∀ᵐ x ∂(law n), ∀ i j : Fin n, i ≠ j → x i 0 ≠ x j 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    · exact (ae_abscissa_ne hij).mono fun x hx _ => hx
  have h2 : ∀ᵐ x ∂(law n), ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      (x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0) ≠ 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    by_cases hik : i = k
    · exact Filter.Eventually.of_forall fun x _ h => absurd hik h
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun x _ _ h => absurd hjk h
    exact (ae_det_ne_zero hij hik hjk).mono fun x hx _ _ _ => hx
  filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩

/-! ### Reordering and dropping points -/

/-- Selecting `a` of `b` independent uniform points by an injective map gives `a` independent
uniform points. -/
theorem measurePreserving_comp {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f) :
    MeasurePreserving (fun x : Fin b → Plane => x ∘ f) (law b) (law a) := by
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  have hmeas : Measurable (fun x : Fin b → Plane => x ∘ f) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (f i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin b → Plane => x ∘ f) ⁻¹' (Set.pi univ s) =
      Set.pi univ (Function.extend f s fun _ => univ) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Function.comp]
    constructor
    · intro h j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hf.extend_apply]
        exact h i
      · rw [Function.extend_apply' _ _ _ hj]
        exact mem_univ _
    · intro h i
      have h' := h (f i)
      rwa [hf.extend_apply] at h'
  rw [hpre, law, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf _ _ ?_ ?_).symm
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj]
    exact measure_univ
  · intro i
    rw [hf.extend_apply]

/-! ### Expected number of orderings -/

/-- The number of injective maps `f` with `x ∘ f ∈ E` as a sum of indicators. -/
theorem card_eq_sum {a b : ℕ} (E : Set (Fin a → Plane)) (x : Fin b → Plane) :
    (Nat.card {f : Fin a → Fin b // Function.Injective f ∧ x ∘ f ∈ E} : ℝ) =
      ∑ f : Fin a ↪ Fin b,
        ((fun y : Fin b → Plane => y ∘ f) ⁻¹' E).indicator (fun _ => (1 : ℝ)) x := by
  classical
  let e : {f : Fin a → Fin b // Function.Injective f ∧ x ∘ f ∈ E} ≃
      {f : Fin a ↪ Fin b // x ∘ f ∈ E} :=
    { toFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩
      invFun := fun f => ⟨f.1, f.1.injective, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Set.indicator_apply, mem_preimage]

theorem integrable_card {a b : ℕ} {E : Set (Fin a → Plane)} (hE : MeasurableSet E) :
    Integrable (fun x : Fin b → Plane =>
      (Nat.card {f : Fin a → Fin b // Function.Injective f ∧ x ∘ f ∈ E} : ℝ)) (law b) := by
  have : IsProbabilityMeasure (law b) := isProbabilityMeasure_law b
  simp only [card_eq_sum]
  refine integrable_finsetSum _ fun f _ => ?_
  exact (integrable_const (1 : ℝ)).indicator
    ((measurePreserving_comp f f.injective).measurable hE)

/-- The expected number of injective maps `f` with `x ∘ f ∈ E`. -/
theorem integral_card {a b : ℕ} {E : Set (Fin a → Plane)} (hE : MeasurableSet E) :
    ∫ x : Fin b → Plane,
      (Nat.card {f : Fin a → Fin b // Function.Injective f ∧ x ∘ f ∈ E} : ℝ) ∂(law b) =
      (b.descFactorial a : ℝ) * (law a).real E := by
  have : IsProbabilityMeasure (law b) := isProbabilityMeasure_law b
  simp only [card_eq_sum]
  rw [integral_finsetSum _ fun (f : Fin a ↪ Fin b) _ => (integrable_const (1 : ℝ)).indicator
    ((measurePreserving_comp f f.injective).measurable hE)]
  have h : ∀ f : Fin a ↪ Fin b,
      ∫ x, ((fun y : Fin b → Plane => y ∘ f) ⁻¹' E).indicator (fun _ => (1 : ℝ)) x ∂(law b) =
        (law a).real E := by
    intro f
    have hf := measurePreserving_comp f f.injective
    rw [integral_indicator_const _ (hf.measurable hE), smul_eq_mul, mul_one]
    exact hf.measureReal_preimage hE.nullMeasurableSet
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### Measurability and positivity

The five results of this section are copied, with their proofs, from the merged reduction
`mo-156193.R4` by @emirhanbakir (building on @DoyeonKim3604); only the name of the product measure
was changed. -/

theorem measurable_disjoint_openSegment {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {a b c d : α → Plane}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    MeasurableSet {ω : α | Disjoint (openSegment ℝ (a ω) (b ω)) (openSegment ℝ (c ω) (d ω))} := by
  let I (q : ℚ) : Set ℝ := Icc (q : ℝ) (1 - (q : ℝ))
  let hit (q : ℚ) : Set α :=
    {ω | ∃ s ∈ I q, ∃ t ∈ I q,
      (1 - s) • a ω + s • b ω = (1 - t) • c ω + t • d ω}
  have hclosed (q : ℚ) : IsClosed (hit q) := by
    have : CompactSpace ↥(I q) := isCompact_iff_compactSpace.mp isCompact_Icc
    let H : Set (α × (↥(I q) × ↥(I q))) :=
      {p | (1 - (p.2.1 : ℝ)) • a p.1 + (p.2.1 : ℝ) • b p.1 =
           (1 - (p.2.2 : ℝ)) • c p.1 + (p.2.2 : ℝ) • d p.1}
    have hcH : IsClosed H := by
      apply isClosed_eq
      · exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul
          (ha.comp continuous_fst)).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
            (hb.comp continuous_fst))
      · exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul
          (hc.comp continuous_fst)).add
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
            (hd.comp continuous_fst))
    have he : hit q = Prod.fst '' H := by
      ext ω
      constructor
      · rintro ⟨s, hs, t, ht, h⟩
        exact ⟨(ω, ⟨s, hs⟩, ⟨t, ht⟩), h, rfl⟩
      · rintro ⟨⟨ω, s, t⟩, h, rfl⟩
        exact ⟨s, s.property, t, t.property, h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace H hcH
  have heq :
      {ω : α | Disjoint (openSegment ℝ (a ω) (b ω)) (openSegment ℝ (c ω) (d ω))} =
      (⋃ q : {q : ℚ // 0 < q}, hit q.val)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Set.disjoint_left,
      openSegment_eq_image, Set.mem_image]
    constructor
    · intro hd'
      rintro ⟨q, s, hs, t, ht, h⟩
      have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property
      exact hd' (a := (1 - s) • a ω + s • b ω)
        ⟨s, ⟨hq.trans_le hs.1, by linarith [hs.2]⟩, rfl⟩
        ⟨t, ⟨hq.trans_le ht.1, by linarith [ht.2]⟩, h.symm⟩
    · intro h y hy hz
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨t, ht, he⟩ := hz
      have hmin : (0 : ℝ) < min (min s (1 - s)) (min t (1 - t)) :=
        lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) (lt_min ht.1 (sub_pos.mpr ht.2))
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hmin
      have hqr : (0 : ℚ) < q := by exact_mod_cast hq0
      have h1 : (q : ℝ) < s := (lt_min_iff.mp (lt_min_iff.mp hq).1).1
      have h2 : (q : ℝ) < 1 - s := (lt_min_iff.mp (lt_min_iff.mp hq).1).2
      have h3 : (q : ℝ) < t := (lt_min_iff.mp (lt_min_iff.mp hq).2).1
      have h4 : (q : ℝ) < 1 - t := (lt_min_iff.mp (lt_min_iff.mp hq).2).2
      exact h ⟨⟨q, hqr⟩, s, ⟨h1.le, by linarith⟩, t, ⟨h3.le, by linarith⟩, he.symm⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun q : {q : ℚ // 0 < q} => (hclosed q.val).measurableSet).compl

/-- The noncrossing event on `n + 1` vertices is measurable. -/
theorem measurable_noncrossing (n : ℕ) :
    MeasurableSet {x : Fin (n + 1) → Plane | Noncrossing x} := by
  change MeasurableSet {x : Fin (n + 1) → Plane |
    ∀ i j : Fin n, i ≠ j →
      Disjoint (openSegment ℝ (x i.castSucc) (x i.succ))
        (openSegment ℝ (x j.castSucc) (x j.succ))}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurable_disjoint_openSegment (continuous_apply _) (continuous_apply _)
    (continuous_apply _) (continuous_apply _)

theorem sorted_path_noncrossing {n : ℕ} (x : Fin (n + 1) → Plane)
    (hx : StrictMono fun i => x i 0) : Noncrossing x := by
  have span (i : Fin n) (z : Plane)
      (hz : z ∈ openSegment ℝ (x i.castSucc) (x i.succ)) :
      x i.castSucc 0 < z 0 ∧ z 0 < x i.succ 0 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have he : x i.castSucc 0 < x i.succ 0 := hx Fin.castSucc_lt_succ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [mul_pos hb (sub_pos.mpr he), congrArg (fun r : ℝ => r * x i.castSucc 0) hab]
    · nlinarith [mul_pos ha (sub_pos.mpr he), congrArg (fun r : ℝ => r * x i.succ 0) hab]
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hb : x i.succ 0 ≤ x j.castSucc 0 := hx.monotone (show i.succ ≤ j.castSucc from h)
    linarith [(span i z hi).2, (span j z hj).1]
  · have hb : x j.succ 0 ≤ x i.castSucc 0 := hx.monotone (show j.succ ≤ i.castSucc from h)
    linarith [(span j z hj).2, (span i z hi).1]

/-- Explicit vertical-strip lower bound on `simpleProbability n`. -/
theorem simpleProbability_lower (n : ℕ) :
    1 ≤ ((n : ℝ) + 1) ^ (n + 1) * simpleProbability n := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by unfold N; positivity
  let strip (i : Fin (n + 1)) (j : Fin 2) : Set ℝ :=
    if j = 0 then Ico ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N) else Icc 0 1
  let box (i : Fin (n + 1)) : Set Plane := Set.pi univ (strip i)
  have hsub : Set.pi univ box ⊆ {x : Fin (n + 1) → Plane | Noncrossing x} := by
    intro x hx
    apply sorted_path_noncrossing
    intro i j hij
    have hi := hx i (mem_univ i) 0 (mem_univ _)
    have hj := hx j (mem_univ j) 0 (mem_univ _)
    simp only [strip, if_true, mem_Ico] at hi hj
    exact hi.2.trans_le (le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (show i.val + 1 ≤ j.val from hij)) hN.le) hj.1)
  have hvol (i : Fin (n + 1)) : (uniformSquare (box i)).toReal = N⁻¹ := by
    have htop : ((i.val : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_iff₀ hN, one_mul]
      unfold N
      exact_mod_cast (show i.val + 1 ≤ n + 1 from i.isLt)
    have hI : Ico ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N) ⊆ Icc (0 : ℝ) 1 :=
      fun y hy => ⟨le_trans (by positivity) hy.1, hy.2.le.trans htop⟩
    unfold uniformSquare box
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [strip, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hI,
      Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Ico, Real.volume_Icc]
    rw [show ((i.val : ℝ) + 1) / N - (i.val : ℝ) / N = N⁻¹ by rw [← sub_div]; ring]
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  have : IsProbabilityMeasure (law (n + 1)) := isProbabilityMeasure_law (n + 1)
  have hbox : (law (n + 1)).real (Set.pi univ box) = (N⁻¹) ^ (n + 1) := by
    unfold Measure.real law
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    simp only [hvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle : (law (n + 1)).real (Set.pi univ box) ≤ simpleProbability n :=
    measureReal_mono hsub
  rw [hbox, inv_pow] at hle
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (pow_pos hN _)).mp hle

/-- Every finite noncrossing event has strictly positive probability. -/
theorem simpleProbability_pos (n : ℕ) : 0 < simpleProbability n := by
  by_contra! h
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1)) h
  linarith [simpleProbability_lower n]

/-! ### Integrating the counting inequality -/

/-- The counting inequality in expectation: `(m + 2) * q (m + 1) ≤ C * q m`. -/
theorem simpleProbability_succ_le {C : ℝ} (hdet : DetIneq C) (m : ℕ) :
    ((m : ℝ) + 2) * simpleProbability (m + 1) ≤ C * simpleProbability m := by
  have hfull : MeasurableSet {y : Fin (m + 2) → Plane | Noncrossing (n := m + 1) y} :=
    measurable_noncrossing (m + 1)
  have homit : MeasurableSet {y : Fin (m + 1) → Plane | Noncrossing (n := m) y} :=
    measurable_noncrossing m
  have hmono : ∫ x, ((m : ℝ) + 2) * (Nat.card (Full m x) : ℝ) ∂(law (m + 2)) ≤
      ∫ x, C * (Nat.card (Omit m x) : ℝ) ∂(law (m + 2)) :=
    integral_mono_ae ((integrable_card (b := m + 2) hfull).const_mul _)
      ((integrable_card (b := m + 2) homit).const_mul _)
      ((ae_generic (m + 2)).mono fun x hx => hdet m x hx)
  have h1 : ∫ x, (Nat.card (Full m x) : ℝ) ∂(law (m + 2)) =
      ((m + 2).factorial : ℝ) * simpleProbability (m + 1) := by
    have h := integral_card (b := m + 2) hfull
    rw [Nat.descFactorial_self] at h
    exact h
  have h2 : ∫ x, (Nat.card (Omit m x) : ℝ) ∂(law (m + 2)) =
      ((m + 2).factorial : ℝ) * simpleProbability m := by
    have h := integral_card (b := m + 2) homit
    have hd : (m + 2).descFactorial (m + 1) = (m + 2).factorial := by
      rw [← Nat.descFactorial_self (m + 2), Nat.descFactorial_succ (m + 2) (m + 1)]
      simp
    rw [hd] at h
    exact h
  rw [integral_const_mul, integral_const_mul, h1, h2] at hmono
  have hpos : (0 : ℝ) < ((m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 2)
  refine le_of_mul_le_mul_left ?_ hpos
  calc ((m + 2).factorial : ℝ) * (((m : ℝ) + 2) * simpleProbability (m + 1))
      = ((m : ℝ) + 2) * (((m + 2).factorial : ℝ) * simpleProbability (m + 1)) := by ring
    _ ≤ C * (((m + 2).factorial : ℝ) * simpleProbability m) := hmono
    _ = ((m + 2).factorial : ℝ) * (C * simpleProbability m) := by ring

end MO156193.Meas

/-- The probability statement follows from the deterministic counting inequality. -/
theorem MO156193.measureSide : MO156193.MeasureSide := by
  intro C hC hdet
  refine ⟨C, hC, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hq : 0 < OMA.S_mo_156193.simpleProbability m := Meas.simpleProbability_pos m
  have hq' : 0 < OMA.S_mo_156193.simpleProbability (m + 1) := Meas.simpleProbability_pos (m + 1)
  have h := Meas.simpleProbability_succ_le hdet m
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  unfold OMA.S_mo_156193.extendProbability
  rw [Nat.add_sub_cancel, div_le_div_iff₀ hq hm]
  push_cast
  linarith

end

/-- The conditional probability that the `k`-th edge can be appended is at most `C / k`. -/
theorem OMA.solution : type_of% @OMA.S_mo_156193.main := by
  obtain ⟨C, hC, h⟩ := OMA.P156193.assemble OMA.P156193.bridge OMA.P156193.walls OMA.P156193.decode
    (OMA.P156193.local_assemble OMA.P156193.rearr OMA.P156193.extend OMA.P156193.count OMA.P156193.gfacts
      OMA.P156193.thin (OMA.P156193.surg OMA.P156193.rearr OMA.P156193.block))
  exact MO156193.measureSide C hC h
