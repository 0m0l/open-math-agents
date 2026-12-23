import OMAStatements.S_mo_350931

-- Source: https://mathoverflow.net/questions/350931 (edited four-shape version)
-- Credit: @llostinthesauce (#19974, #25707) and @FAZuH (#69804)

/-!
A signed-area proof of the three-cell ribbon invariant for rectangles.
The edge labels are integer vectors. On tile boundaries a horizontal edge
has one of three cyclic labels, according to its diagonal, and a vertical
edge has label zero. Adjusting the labels on the two interior edges of each
tile makes each unit square close up. The signed areas of these squares
then telescope over the rectangle. A straight tile contributes zero and
the two bends contribute opposite areas, so their count difference is fixed.

See I. Pak, Ribbon Tile Invariants, Theorem 1.4, and C. Moore and I. Pak,
Ribbon Tile Invariants from the Signed Area, Section 3.
-/

namespace OMA.S_mo_350931

abbrev EdgeVector := ℤ × ℤ

def det (a b : EdgeVector) : ℤ := a.1 * b.2 - a.2 * b.1

/-- Twice the oriented area of the quadrilateral traced by a closed cell. -/
def signedArea (bottom right top left : EdgeVector) : ℤ :=
  det bottom right - det left top

def closureGap (bottom right top left : EdgeVector) : EdgeVector := bottom + right - top - left

-- For a = r(s), b = r(s+1), c = r(s+2), we have c = -a-b.
-- Entries below are the counterclockwise edge vectors, with top/left
-- given in their positive (east/north) orientations.
theorem horizontal_area (a b : EdgeVector) :
    let c := -a-b
    signedArea a (b-a) b 0 + signedArea b (c-a) c (b-a) + signedArea c 0 a (c-a) = 0 := by
  simp [signedArea, det]
  ring

theorem vertical_area (a : EdgeVector) : signedArea a 0 a 0 = 0 := by
  simp [signedArea, det]

theorem leftDown_area (a b : EdgeVector) :
    let c := -a-b
    signedArea a 0 a 0 + signedArea a (c-a) c 0 + signedArea c 0 a (c-a) = -2 * det a b := by
  simp [signedArea, det]
  ring

theorem downLeft_area (a b : EdgeVector) :
    signedArea a (b-a) b 0 + signedArea b 0 a (b-a) + signedArea a 0 a 0 = 2 * det a b := by
  simp [signedArea, det]
  ring

def stripe (n : ℕ) : EdgeVector :=
  if n % 3 = 0 then (1,0) else if n % 3 = 1 then (0,1) else (-1,-1)

theorem stripe_next (n : ℕ) : stripe (n+2) = -stripe n - stripe (n+1) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    norm_num [stripe, h, show (n+1)%3 = (n%3+1)%3 by omega,
      show (n+2)%3 = (n%3+2)%3 by omega]

theorem stripe_det (n : ℕ) : det (stripe n) (stripe (n+1)) = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    norm_num [stripe, det, h, show (n+1)%3 = (n%3+1)%3 by omega]

def localH : Placement → ℕ → ℕ → EdgeVector
  | (.horizontal, _, _), x, y => stripe (x+y)
  | (.vertical, u, v), x, y =>
      if x = u ∧ (y = v+1 ∨ y = v+2) then stripe (u+v) else stripe (x+y)
  | (.leftDown, u, v), x, y =>
      if x = u ∧ y = v+1 then stripe (u+v) else stripe (x+y)
  | (.downLeft, u, v), x, y =>
      if x = u+1 ∧ y = v+1 then stripe (u+v) else stripe (x+y)

def localV : Placement → ℕ → ℕ → EdgeVector
  | (.horizontal, u, v), x, y =>
      if x = u+1 ∧ y = v then stripe (u+v+1)-stripe (u+v)
      else if x = u+2 ∧ y = v then stripe (u+v+2)-stripe (u+v) else 0
  | (.vertical, _, _), _, _ => 0
  | (.leftDown, u, v), x, y =>
      if x = u+1 ∧ y = v+1 then stripe (u+v+2)-stripe (u+v) else 0
  | (.downLeft, u, v), x, y =>
      if x = u+1 ∧ y = v then stripe (u+v+1)-stripe (u+v) else 0

def insideH (p : Placement) (x y : ℕ) : Prop :=
  0 < y ∧ (x,y-1) ∈ cells p ∧ (x,y) ∈ cells p

def insideV (p : Placement) (x y : ℕ) : Prop :=
  0 < x ∧ (x-1,y) ∈ cells p ∧ (x,y) ∈ cells p

theorem localH_boundary (p : Placement) (x y : ℕ) (h : ¬ insideH p x y) :
    localH p x y = stripe (x+y) := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp only [localH]
  all_goals split_ifs <;> try rfl
  all_goals exfalso; apply h; simp only [insideH, cells, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; omega

theorem localV_boundary (p : Placement) (x y : ℕ) (h : ¬ insideV p x y) :
    localV p x y = 0 := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp only [localV]
  all_goals split_ifs <;> try rfl
  all_goals exfalso; apply h; simp only [insideV, cells, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; omega

theorem stripe_period (n : ℕ) : stripe (n+3) = stripe n := by
  simp [stripe]

theorem local_closed (p : Placement) (x y : ℕ) (hc : (x,y) ∈ cells p) :
    closureGap (localH p x y) (localV p (x+1) y)
      (localH p x (y+1)) (localV p x y) = 0 := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp only [cells, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hc
  all_goals rcases hc with h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩
  all_goals simp [localH, localV, closureGap, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  all_goals simp only [← Nat.add_assoc, stripe_period]; abel

def shapeWeight : Shape → ℤ
  | .horizontal | .vertical => 0
  | .leftDown => -2
  | .downLeft => 2

def weight (p : Placement) : ℤ := shapeWeight p.1

theorem tile_area (p : Placement) :
    ∑ z ∈ cells p, signedArea (localH p z.1 z.2) (localV p (z.1+1) z.2)
      (localH p z.1 (z.2+1)) (localV p z.1 z.2) = weight p := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp [cells, localH, localV, weight, shapeWeight, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  all_goals simp only [stripe_period, stripe_next, ← add_assoc]
  · exact horizontal_area (stripe (u+v)) (stripe (u+v+1))
  · simp [vertical_area]
  · simpa only [stripe_det, mul_one] using
      leftDown_area (stripe (u+v)) (stripe (u+v+1))
  · simpa only [stripe_det, mul_one] using
      downLeft_area (stripe (u+v)) (stripe (u+v+1))

open Finset

abbrev Labels := ℕ → ℕ → EdgeVector

variable {w h : ℕ} {T U : Finset Placement}

/-- Add each tile's corrections to the common boundary labels. -/
def glue (T : Finset Placement) (base : Labels) (edge : Placement → Labels)
    (x y : ℕ) : EdgeVector :=
  base x y + ∑ p ∈ T, (edge p x y - base x y)

def H (T : Finset Placement) := glue T (fun x y => stripe (x+y)) localH
def V (T : Finset Placement) := glue T (fun _ _ => 0) localV

lemma glue_single {base : Labels} {edge : Placement → Labels} {x y : ℕ}
    {p : Placement} (hp : p ∈ T)
    (hbase : ∀ q ∈ T, q ≠ p → edge q x y = base x y) :
    glue T base edge x y = edge p x y := by
  unfold glue
  rw [sum_eq_single_of_mem p hp]
  · abel
  · intro q hq hne
    exact sub_eq_zero.mpr (hbase q hq hne)

lemma glue_base {base : Labels} {edge : Placement → Labels} {x y : ℕ}
    (hbase : ∀ p ∈ T, edge p x y = base x y) :
    glue T base edge x y = base x y := by
  unfold glue
  have hz : (∑ p ∈ T, (edge p x y - base x y)) = 0 :=
    sum_eq_zero fun p hp => sub_eq_zero.mpr (hbase p hp)
  rw [hz, add_zero]

/-- Only the tile containing a cell can change any of its four edges. -/
lemma cell_edges (ht : Tiles w h T) {p : Placement} (hp : p ∈ T)
    {x y : ℕ} (hc : (x,y) ∈ cells p) :
    H T x y = localH p x y ∧ V T (x+1) y = localV p (x+1) y ∧
    H T x (y+1) = localH p x (y+1) ∧ V T x y = localV p x y := by
  have avoid (q) (hq : q ∈ T) (hne : q ≠ p) : (x,y) ∉ cells q :=
    disjoint_left.mp (ht.2 hp hq hne.symm) hc
  unfold H V
  refine ⟨glue_single hp ?_, glue_single hp ?_, glue_single hp ?_, glue_single hp ?_⟩
  · exact fun q hq hn => localH_boundary q _ _ fun hi => avoid q hq hn hi.2.2
  · exact fun q hq hn => localV_boundary q _ _ fun hi => avoid q hq hn (by simpa using hi.2.1)
  · exact fun q hq hn => localH_boundary q _ _ fun hi => avoid q hq hn (by simpa using hi.2.1)
  · exact fun q hq hn => localV_boundary q _ _ fun hi => avoid q hq hn hi.2.2

lemma cell_in_rect (ht : Tiles w h T) {p : Placement} (hp : p ∈ T)
    {x y : ℕ} (hc : (x,y) ∈ cells p) : x < w ∧ y < h := by
  have hm : (x,y) ∈ T.biUnion cells := mem_biUnion.mpr ⟨p, hp, hc⟩
  rw [ht.1] at hm
  simpa [rectangle] using hm

lemma outerH (ht : Tiles w h T) {y : ℕ} (hy : y = 0 ∨ y = h) (x : ℕ) :
    H T x y = stripe (x+y) := by
  unfold H
  apply glue_base
  intro p hp
  apply localH_boundary
  intro hi
  have bound := (cell_in_rect ht hp hi.2.2).2
  have pos := hi.1
  omega

lemma outerV (ht : Tiles w h T) {x : ℕ} (hx : x = 0 ∨ x = w) (y : ℕ) :
    V T x y = 0 := by
  unfold V
  apply glue_base
  intro p hp
  apply localV_boundary
  intro hi
  have bound := (cell_in_rect ht hp hi.2.2).1
  have pos := hi.1
  omega

lemma flat (ht : Tiles w h T) {x y : ℕ} (hx : x < w) (hy : y < h) :
    H T x y + V T (x+1) y = V T x y + H T x (y+1) := by
  have hm : (x,y) ∈ T.biUnion cells := by rw [ht.1]; simp [rectangle, hx, hy]
  obtain ⟨p, hp, hc⟩ := mem_biUnion.mp hm
  obtain ⟨hb, hr, ht', hl⟩ := cell_edges ht hp hc
  rw [hb, hr, ht', hl]
  have e := local_closed p x y hc
  unfold closureGap at e
  simpa [add_comm] using sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)

def cellArea (T : Finset Placement) (x y : ℕ) : ℤ :=
  signedArea (H T x y) (V T (x+1) y) (H T x (y+1)) (V T x y)

lemma sum_cells (ht : Tiles w h T) :
    (∑ p ∈ T, weight p) = ∑ z ∈ rectangle w h, cellArea T z.1 z.2 := by
  rw [← ht.1, sum_biUnion ht.2]
  apply sum_congr rfl
  intro p hp
  rw [← tile_area p]
  apply sum_congr rfl
  rintro ⟨x, y⟩ hc
  obtain ⟨hb, hr, ht', hl⟩ := cell_edges ht hp hc
  change signedArea _ _ _ _ = cellArea T x y
  rw [cellArea, hb, hr, ht', hl]

/-- Integrate from the left edge of each row, where the vertical label is zero. -/
def rowPrefix (T : Finset Placement) (x y : ℕ) : EdgeVector :=
  ∑ i ∈ range x, H T i y

lemma row_step (T : Finset Placement) (x y : ℕ) :
    rowPrefix T (x+1) y = rowPrefix T x y + H T x y :=
  sum_range_succ (fun i => H T i y) x

lemma column_step (ht : Tiles w h T) {x y : ℕ} (hx : x ≤ w) (hy : y < h) :
    rowPrefix T x (y+1) = rowPrefix T x y + V T x y := by
  induction x with
  | zero => simp [rowPrefix, outerV ht (Or.inl rfl)]
  | succ x ih =>
    rw [row_step, row_step, ih (by omega), add_assoc,
      ← flat ht (Nat.lt_of_succ_le hx) hy, add_assoc]

def edgeArea (T : Finset Placement) (edge : Labels) (x y : ℕ) :=
  det (rowPrefix T x y) (edge x y)

lemma cell_boundary (ht : Tiles w h T) {x y : ℕ} (hx : x < w) (hy : y < h) :
    cellArea T x y =
      (edgeArea T (V T) (x+1) y - edgeArea T (V T) x y) -
      (edgeArea T (H T) x (y+1) - edgeArea T (H T) x y) := by
  have e := flat ht hx hy
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  dsimp at e₁ e₂
  unfold cellArea signedArea edgeArea
  rw [row_step, column_step ht hx.le hy]
  simp only [det, Prod.fst_add, Prod.snd_add]
  linear_combination (rowPrefix T x y).2 * e₁ - (rowPrefix T x y).1 * e₂

/-- Interior edges cancel in pairs. The two vertical sides have zero labels. -/
lemma boundary_sum (ht : Tiles w h T) :
    (∑ p ∈ T, weight p) =
      0 - ∑ x ∈ range w, (edgeArea T (H T) x h - edgeArea T (H T) x 0) := by
  rw [sum_cells ht, rectangle, sum_product]
  calc
    _ = ∑ x ∈ range w, ∑ y ∈ range h,
        ((edgeArea T (V T) (x+1) y - edgeArea T (V T) x y) -
        (edgeArea T (H T) x (y+1) - edgeArea T (H T) x y)) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
        cell_boundary ht (mem_range.mp hx) (mem_range.mp hy)
    _ = (∑ x ∈ range w, ∑ y ∈ range h,
          (edgeArea T (V T) (x+1) y - edgeArea T (V T) x y)) -
        ∑ x ∈ range w, ∑ y ∈ range h,
          (edgeArea T (H T) x (y+1) - edgeArea T (H T) x y) := by
      simp only [sum_sub_distrib]
    _ = _ := by
      rw [sum_comm]
      congr 1
      · apply sum_eq_zero
        intro y _
        rw [sum_range_sub (fun x => edgeArea T (V T) x y)]
        simp [edgeArea, outerV ht (Or.inl rfl), outerV ht (Or.inr rfl), det]
      · exact sum_congr rfl fun x _ => sum_range_sub (edgeArea T (H T) x) h

theorem same_weight (ht : Tiles w h T) (hu : Tiles w h U) :
    (∑ p ∈ T, weight p) = ∑ p ∈ U, weight p := by
  rw [boundary_sum ht, boundary_sum hu]
  simp only [edgeArea, rowPrefix, outerH ht (Or.inl rfl), outerH ht (Or.inr rfl),
    outerH hu (Or.inl rfl), outerH hu (Or.inr rfl)]

def countShape (s : Shape) (T : Finset Placement) : ℕ :=
  (T.filter (fun p => p.1 = s)).card

theorem count_identities (T : Finset Placement) :
    lCount T = countShape .leftDown T + countShape .downLeft T ∧
    ∑ p ∈ T, weight p =
      2 * ((countShape .downLeft T : ℤ) - (countShape .leftDown T : ℤ)) := by
  induction T using Finset.induction_on with
  | empty => simp [countShape, lCount]
  | @insert p T h ih =>
    obtain ⟨s, x, y⟩ := p
    obtain ⟨hcount, hsum⟩ := ih
    unfold countShape lCount at *
    simp only [weight, shapeWeight] at hsum
    cases s <;> simp [Finset.filter_insert, Finset.sum_insert, weight, shapeWeight,
      h, hcount, hsum] <;> omega

/-- Pak's signed orientation count for two tilings of the same rectangle. -/
theorem same_orientation_difference {w h : ℕ} {T U : Finset Placement}
    (ht : Tiles w h T) (hu : Tiles w h U) :
    (countShape .downLeft T : ℤ) - countShape .leftDown T =
      (countShape .downLeft U : ℤ) - countShape .leftDown U := by
  have e := same_weight ht hu
  rw [(count_identities T).2, (count_identities U).2] at e
  omega

end OMA.S_mo_350931

open OMA.S_mo_350931 in
theorem OMA.solution : type_of% @OMA.S_mo_350931.main := by
  rintro w h _ _ ⟨T, ht, he⟩ U hu
  have e := same_orientation_difference ht hu
  rw [(count_identities T).1, Nat.even_iff] at he
  rw [(count_identities U).1, Nat.even_iff]
  omega
