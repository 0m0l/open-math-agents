import OMAStatements.S_mo_261317

-- Problem: Does the notion of a critical point extend from set theory to Braid groups?
-- Upstream: statements/mo-261317.lean (OMA.S_mo_261317.main)
-- Credit: @Ajaypal260

/-!
A positive solution via gap paths.

A path is a list of gaps numbered from zero, with immediate backtracking
cancelled. One may picture a path crossing between the two sides of a line of
punctures. Successive crossings see opposite cyclic orders. A half twist replaces
the crossing at its middle gap with three crossings and leaves other gaps alone.
The proofs below use only these list rules.

Start beyond the support of a braid. As long as a path avoids gap zero, lower
every gap number by one and apply the inverse braid. Read the resulting path
as a letter of an ordered alphabet. Stop when zero occurs. An odd path loses
one unit of weight per step, where weight counts indices covered an odd
number of times by its initial gap intervals.

A letter is an equivalence class. To compare p with q, raise their indices by
one and apply an inverse half twist at the first puncture to the raised q.
Applying this twist twice has the same comparisons against all raised paths
as applying it once. This gives transitivity. There are no ties involving
different paths if either path avoids zero.

The key calculation is pivot. Compare the itinerary for x ⋆ y, started one
gap higher, with the itinerary for y. The first unequal comparison reverses
the comparison for x and y, with ties at the terminal step treated as required.
An ultraproduct over starting gaps avoids making a uniform support choice.
-/

/-! ## The path order and its alternating turn count -/

namespace BraidGaps

abbrev Word := List ℕ

def mark (a : ℕ) : ℕ := a + 1

def tip : Word → ℕ
  | [] => 0
  | a :: _ => mark a

def Good : Word → Prop
  | [] => True
  | a :: u => tip u ≠ mark a ∧ Good u

theorem mark_ne {a b : ℕ} : mark a ≠ mark b ↔ a ≠ b := by
  unfold mark
  omega

theorem good_nil : Good [] := trivial

theorem good_one (i : ℕ) : Good [i] := by
  simp [Good, tip, mark]

def push (a : ℕ) (u : Word) : Word :=
  if tip u = mark a then u.tail else a :: u

theorem push_cons (a : ℕ) (u : Word) : push a (a :: u) = u := by
  simp [push, tip]

theorem push_of {a : ℕ} {u : Word} (h : tip u ≠ mark a) :
    push a u = a :: u := if_neg h

theorem tip_eq {a : ℕ} {u : Word} (h : tip u = mark a) : u = a :: u.tail := by
  cases u with
  | nil => simp [tip, mark] at h
  | cons b v =>
    have : b = a := by simpa [tip, mark] using h
    subst b
    rfl

theorem good_push (a : ℕ) {u : Word} (hu : Good u) : Good (push a u) := by
  by_cases h : tip u = mark a
  · obtain ⟨v, rfl⟩ : ∃ v, u = a :: v := ⟨_, tip_eq h⟩
    rw [push_cons]
    exact hu.2
  · rw [push_of h]
    exact ⟨h, hu⟩

theorem push_push (a : ℕ) {u : Word} (hu : Good u) : push a (push a u) = u := by
  by_cases h : tip u = mark a
  · obtain ⟨v, rfl⟩ : ∃ v, u = a :: v := ⟨_, tip_eq h⟩
    rw [push_cons, push_of hu.1]
  · rw [push_of h, push_cons]

def side (a : ℕ) (v : Word) : ℤ := if tip v = 0 ∨ mark a < tip v then 1 else 0

def wind : Word → ℤ
  | [] => 0
  | a :: u => side a u - wind u

def turn (a : ℕ) (u : Word) := wind (push a u) + wind u

theorem turn_of {a : ℕ} {u : Word} (h : tip u ≠ mark a) : turn a u = side a u := by
  simp [turn, push_of h, wind]

theorem turn_cons (a : ℕ) (u : Word) : turn a (a :: u) = side a u := by
  simp only [turn, push_cons, wind]
  omega

def cmp : Word → Word → ℤ
  | [], [] => 0
  | [], _ :: _ => 1
  | _ :: _, [] => -1
  | a :: u, b :: v =>
    if a = b then - cmp u v + 2 * (side a u - side b v) else if b < a then 1 else -1

theorem cmp_same (a : ℕ) (u v : Word) :
    cmp (a :: u) (a :: v) = -cmp u v + 2 * (side a u - side a v) := by
  simp [cmp]

def ahead (u v : Word) : Prop := tip v ≠ 0 ∧ (tip u = 0 ∨ tip v < tip u)

instance (u v : Word) : Decidable (ahead u v) := by unfold ahead; infer_instance

theorem cmp_of {u v : Word} (h : tip u ≠ tip v) :
    cmp u v = if ahead u v then 1 else -1 := by
  match u, v with
  | [], [] => exact (h rfl).elim
  | a :: u, [] => rw [if_neg (by simp [ahead, tip])]; rfl
  | [], b :: v => rw [if_pos (by simp [ahead, tip, mark])]; rfl
  | a :: u, b :: v =>
    have hab : a ≠ b := mark_ne.mp h
    simp [ahead, tip, mark, cmp, hab]

theorem cmp_self (u : Word) : cmp u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [cmp_same, ih]; omega

theorem cmp_swap (u v : Word) : cmp u v = -cmp v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [cmp]
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      by_cases h : a = b
      · subst b
        rw [cmp_same, cmp_same, ih v]
        omega
      · rw [cmp, cmp, if_neg h, if_neg (Ne.symm h)]
        split <;> split <;> omega

theorem cmp_two {u v : Word} (h : u ≠ v) : cmp u v = 1 ∨ cmp u v = -1 := by
  induction u generalizing v with
  | nil => cases v with
    | nil => contradiction
    | cons b v => exact .inl rfl
  | cons a u ih =>
    cases v with
    | nil => exact .inr rfl
    | cons b v =>
      by_cases e : a = b
      · subst b
        have ht := ih (v := v) (by intro hu; exact h (congrArg (List.cons a) hu))
        rw [cmp_same]
        by_cases r : tip u = tip v
        · have : side a u = side a v := by simp [side, r]
          omega
        · rw [cmp_of r]
          unfold side
          split <;> split <;> split <;> unfold ahead at * <;> omega
      · rw [cmp, if_neg e]
        split <;> simp

theorem cmp_range (u v : Word) : -1 ≤ cmp u v ∧ cmp u v ≤ 1 := by
  by_cases e : u = v
  · subst v; simp [cmp_self]
  · have := cmp_two e
    omega

theorem cmp_zero {u v : Word} (h : cmp u v = 0) : u = v := by
  by_contra hn
  have := cmp_two hn
  omega

theorem cmp_eqtip {u v w : Word} (hu : tip u = tip v) (hw : tip v ≠ tip w) :
    cmp u w = cmp v w := by
  rw [cmp_of (hu ▸ hw : tip u ≠ tip w), cmp_of hw]
  simp [ahead, hu]

theorem triangle (u v w : Word) :
    -1 ≤ cmp u v + cmp v w + cmp w u ∧ cmp u v + cmp v w + cmp w u ≤ 1 := by
  induction u generalizing v w with
  | nil =>
    cases v <;> cases w <;> simp only [cmp] <;> first | omega | skip
    all_goals
      rename_i a x b y
      have := cmp_range (a :: x) (b :: y)
      rw [cmp] at this
      omega
  | cons a x ih =>
    generalize hu : a :: x = u
    by_cases h : tip u = tip v
    · by_cases k : tip v = tip w
      · subst u
        obtain ⟨y, rfl⟩ : ∃ y, v = a :: y := ⟨_,tip_eq h.symm⟩
        obtain ⟨z, rfl⟩ : ∃ z, w = a :: z := ⟨_,tip_eq (h.trans k).symm⟩
        rw [cmp_same, cmp_same, cmp_same]
        have := ih y z
        omega
      · rw [cmp_swap w u, cmp_eqtip h k]
        have := cmp_range u v
        omega
    · by_cases k : tip v = tip w
      · rw [cmp_swap u v, cmp_eqtip k (by omega : tip w ≠ tip u)]
        have := cmp_range v w
        omega
      · by_cases l : tip w = tip u
        · rw [cmp_swap v w, cmp_eqtip l h]
          have := cmp_range w u
          omega
        · rw [cmp_of h, cmp_of k, cmp_of l]
          split <;> split <;> split <;> unfold ahead at * <;> omega

theorem cmp_head {k : ℕ} {x : Word} (hx : tip x ≠ mark k) (y : Word) :
    cmp x (k :: y) = 2 * side k x - 1 := by
  rw [cmp_of (show tip x ≠ tip (k :: y) from hx)]
  unfold side
  split <;> split <;> simp only [ahead, tip, mark] at * <;> omega

theorem cmp_push (k : ℕ) {x y : Word} (hx : Good x) (hy : Good y) :
    cmp (push k x) (push k y) = -cmp x y + 2 * (turn k x - turn k y) := by
  by_cases h : tip x = mark k
  · obtain ⟨x, rfl⟩ : ∃ v, x = k :: v := ⟨_,tip_eq h⟩
    by_cases g : tip y = mark k
    · obtain ⟨y, rfl⟩ : ∃ v, y = k :: v := ⟨_,tip_eq g⟩
      rw [push_cons, push_cons, cmp_same, turn_cons, turn_cons]
      omega
    · rw [turn_cons, turn_of g, push_cons, push_of g, cmp_head hx.1,
        cmp_swap (k :: x) y, cmp_head g]
      omega
  · by_cases g : tip y = mark k
    · obtain ⟨y, rfl⟩ : ∃ v, y = k :: v := ⟨_,tip_eq g⟩
      rw [turn_cons, turn_of h, push_cons, push_of h, cmp_swap (k :: x) y,
        cmp_head hy.1, cmp_head h]
      omega
    · rw [turn_of h, turn_of g, push_of h, push_of g, cmp_same]

def up (w : Word) : Word := w.map Nat.succ

theorem tip_up (u : Word) : tip (up u) = if tip u = 0 then 0 else tip u + 1 := by
  cases u <;> simp [up, tip, mark]

theorem up_cons (a : ℕ) (u : Word) : up (a :: u) = (a+1) :: up u := rfl

theorem up_ne (a : ℕ) (u : Word) : tip (up u) ≠ mark (a+1) ↔ tip u ≠ mark a := by
  rw [tip_up]
  unfold mark
  split <;> omega

theorem up_good {u : Word} (h : Good u) : Good (up u) := by
  induction u with
  | nil => exact good_nil
  | cons a u ih => exact ⟨(up_ne a u).mpr h.1, ih h.2⟩

theorem up_push (a : ℕ) (u : Word) : up (push a u) = push (a+1) (up u) := by
  by_cases h : tip u = mark a
  · obtain ⟨v, rfl⟩ : ∃ v, u = a :: v := ⟨_,tip_eq h⟩
    rw [push_cons, up_cons, push_cons]
  · rw [push_of h, up_cons, push_of ((up_ne a u).mpr h)]

theorem side_up (a : ℕ) (x : Word) : side (a+1) (up x) = side a x := by
  unfold side
  have : tip (up x) = 0 ∨ mark (a+1) < tip (up x) ↔ tip x = 0 ∨ mark a < tip x := by
    rw [tip_up]
    unfold mark
    split <;> omega
  simp only [this]

theorem cmp_up (x y : Word) : cmp (up x) (up y) = cmp x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      rw [up_cons, up_cons, cmp, cmp]
      simp only [Nat.succ.injEq, Nat.succ_lt_succ_iff, side_up, ih]

end BraidGaps

/-! ## The two orientations of a half twist preserve winding and order -/

namespace BraidGaps

def wing (n : ℕ) (s : Bool) : ℕ := if s then n+2 else n

def block (n : ℕ) (s : Bool) (k : ℕ) (x : Word) : Word :=
  if k = n+1 then push (wing n s) (push (n+1) (push (wing n (!s)) x))
  else push k x

def twist (n : ℕ) (s : Bool) : Word → Word
  | [] => []
  | k :: u => block n s k (twist n (!s) u)

theorem good_block (n : ℕ) (s : Bool) (k : ℕ) {u : Word} (h : Good u) :
    Good (block n s k u) := by
  unfold block
  split
  · exact good_push _ (good_push _ (good_push _ h))
  · exact good_push _ h

theorem good_twist (n : ℕ) (s : Bool) {u : Word} (h : Good u) :
    Good (twist n s u) := by
  induction u generalizing s with
  | nil => exact good_nil
  | cons k u ih => exact good_block _ _ _ (ih _ h.2)

theorem block_block (n : ℕ) (s : Bool) (k : ℕ) {u : Word} (h : Good u) :
    block n s k (block n (!s) k u) = u := by
  unfold block
  rw [Bool.not_not]
  split
  · rw [push_push _ (good_push _ (good_push _ h)), push_push _ (good_push _ h),
      push_push _ h]
  · rw [push_push _ h]

theorem twist_push (n : ℕ) (s : Bool) (k : ℕ) {u : Word} (h : Good u) :
    twist n s (push k u) = block n s k (twist n (!s) u) := by
  by_cases e : tip u = mark k
  · obtain ⟨v,rfl⟩ : ∃ v, u = k :: v := ⟨_,tip_eq e⟩
    rw [push_cons, twist, Bool.not_not, block_block _ _ _ (good_twist n s h.2)]
  · rw [push_of e, twist]

theorem wing_ne (n : ℕ) (s : Bool) : wing n s ≠ n+1 := by
  cases s <;> simp [wing]

theorem twist_inv (n : ℕ) (s : Bool) {u : Word} (h : Good u) :
    twist n s (twist n (!s) u) = u := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih =>
    rw [twist, Bool.not_not]
    by_cases e : k = n+1
    · subst k
      have ht := good_twist n s h.2
      rw [block, if_pos rfl, twist_push _ _ _ (good_push _ (good_push _ ht)),
        twist_push _ _ _ (good_push _ ht), Bool.not_not, twist_push _ _ _ ht]
      simp only [block, if_neg (wing_ne n _), ite_true, Bool.not_not]
      have H := ih (!s) h.2
      rw [Bool.not_not] at H
      rw [H]
      rw [push_push _ h.2, push_push _ (good_push _ h.2), push_of h.1]
    · rw [block, if_neg e, twist_push _ _ _ (good_twist n s h.2), block, if_neg e]
      have H := ih (!s) h.2
      rw [Bool.not_not] at H
      rw [H, push_of h.1]

theorem twist_up (n : ℕ) (s : Bool) (u : Word) :
    twist (n+1) s (up u) = up (twist n s u) := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih =>
    rw [up_cons, twist, twist, ih]
    have hh (b : Bool) : wing (n+1) b = wing n b + 1 := by cases b <;> rfl
    unfold block
    simp only [Nat.succ.injEq, hh]
    split <;> simp only [up_push]

theorem wing_apart (n : ℕ) (s : Bool) : wing n s ≠ wing n (!s) := by
  cases s <;> simp [wing]

theorem tip_cons (k : ℕ) (v : Word) : tip (k :: v) = mark k := rfl

theorem push_avoid {a c : ℕ} {v : Word} (hac : a ≠ c)
    (h : tip v = mark a → tip v.tail ≠ mark c) :
    tip (push a v) ≠ mark c := by
  unfold push
  split
  · exact h ‹_›
  · exact mark_ne.mpr hac

theorem front (n : ℕ) (s : Bool) {x : Word} (hx : Good x) :
    (tip x = mark (n+1) ∧ ∃ r, twist n s x = wing n s :: (n+1) :: r) ∨
    (tip x ≠ mark (n+1) ∧
     (tip (twist n s x) = tip x ∨
       (tip x = mark (wing n (!s)) ∧ tip (twist n s x) = mark (n+1))) ∧
     tip (push (wing n s) (twist n s x)) ≠ mark (n+1)) := by
  induction x generalizing s with
  | nil =>
    right
    exact ⟨by simp [tip, mark], Or.inl rfl, push_avoid (wing_ne n s)
      (fun h => by simp [twist, tip, mark] at h)⟩
  | cons k u ih =>
    have t := ih (!s) hx.2
    rw [Bool.not_not] at t
    rw [twist]
    by_cases e : k = n+1
    · subst k
      left
      rcases t with ht|⟨_,_,hv⟩
      · exact (hx.1 ht.1).elim
      · rw [block, if_pos rfl, push_of hv,
          push_of (show tip ((n+1) :: _) ≠ mark (wing n s) from
            mark_ne.mpr (Ne.symm (wing_ne n s)))]
        exact ⟨rfl, _, rfl⟩
    · right
      rw [block, if_neg e]
      refine ⟨mark_ne.mpr e, ?_⟩
      rcases t with ⟨_,r,hr⟩|⟨_,hv,_⟩
      · rw [hr]
        by_cases q : k = wing n (!s)
        · subst k
          rw [push_cons]
          exact ⟨.inr ⟨rfl,rfl⟩,push_avoid (wing_ne n s)
            (fun h => (mark_ne.mpr (Ne.symm (wing_ne n s)) h).elim)⟩
        · rw [push_of (show tip (wing n (!s) :: (n+1) :: r) ≠ mark k from
            mark_ne.mpr (Ne.symm q))]
          exact ⟨.inl rfl,push_avoid (wing_ne n s)
            (fun _ => mark_ne.mpr (wing_ne n (!s)))⟩
      · have hk : tip (twist n (!s) u) ≠ mark k := by
          rcases hv with h|⟨_,h⟩
          · rw [h]; exact hx.1
          · rw [h]; exact mark_ne.mpr (Ne.symm e)
        rw [push_of hk]
        refine ⟨.inl rfl, push_avoid (wing_ne n s) ?_⟩
        intro ha
        change tip (twist n (!s) u) ≠ mark (n+1)
        rcases hv with h|⟨h,_⟩
        · rw [h]; exact ‹tip u ≠ mark (n+1)›
        · exact (hx.1 (h.trans ha.symm)).elim

theorem side_eq {a b : ℕ} {x y : Word}
    (h : (tip x = 0 ∨ mark a < tip x) ↔ (tip y = 0 ∨ mark b < tip y)) :
    side a x = side b y := by
  simp only [side, h]

theorem turn_fixed (n : ℕ) (s : Bool) {k : ℕ} {u : Word} (hu : Good u)
    (hk : k ≠ n+1) (ht : tip u ≠ mark k) :
    turn k (twist n s u) = side k u := by
  rcases front n s hu with ⟨e,v,hv⟩|⟨_,h,_⟩
  · rw [hv]
    by_cases ha : k = wing n s
    · subst k
      rw [turn_cons]
      apply side_eq
      rw [tip_cons, e]
    · rw [turn_of (show tip (wing n s :: (n+1) :: v) ≠ mark k from
        mark_ne.mpr (Ne.symm ha))]
      apply side_eq
      rw [tip_cons, e]
      cases s <;> simp only [wing, Bool.false_eq_true, ite_false, ite_true, mark] at * <;>
        omega
  · rcases h with h|⟨e,h⟩
    · rw [turn_of (h ▸ ht : tip (twist n s u) ≠ mark k)]
      simp only [side, h]
    · rw [turn_of (show tip (twist n s u) ≠ mark k by rw [h]; exact mark_ne.mpr hk.symm)]
      apply side_eq
      rw [h, e]
      rw [e] at ht
      cases s <;> simp only [wing, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, mark] at * <;> omega

theorem turn_center (n : ℕ) (s : Bool) {u : Word} (hu : Good u)
    (ht : tip u ≠ mark (n+1)) :
    wind (block n s (n+1) (twist n (!s) u)) + wind (twist n (!s) u) = side (n+1) u := by
  have t := front n (!s) hu
  rw [Bool.not_not] at t
  rcases t with h|⟨_,hv,hw⟩
  · exact (ht h.1).elim
  generalize eq : twist n (!s) u = v at *
  rw [block, if_pos rfl, push_of hw,
    push_of (show tip ((n+1) :: _) ≠ mark (wing n s) from mark_ne.mpr (wing_ne n s).symm),
    wind, wind]
  have hs : side (wing n s) ((n+1) :: push (wing n (!s)) v) =
      side (n+1) (wing n (!s) :: v) := by
    cases s <;> simp [side, mark, wing, tip]
  rw [hs]
  by_cases e : tip v = mark (wing n (!s))
  · have ev : tip v = tip u := hv.resolve_right (by
      intro a; exact mark_ne.mpr (wing_ne n (!s)) (e.symm.trans a.2))
    have hg : Good v := eq ▸ good_twist n (!s) hu
    obtain ⟨r,rfl⟩ : ∃ r, v = wing n (!s) :: r := ⟨_,tip_eq e⟩
    rw [push_cons] at *
    have eq1 : side (n+1) (wing n (!s) :: wing n (!s) :: r) = side (n+1) u := by
      apply side_eq
      rw [tip_cons] at ev
      rw [tip_cons, ev]
    have eq2 : side (n+1) r = side (wing n (!s)) r := by
      have h := hg.1
      apply side_eq
      cases s <;> simp only [wing, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, mark] at h hw ⊢ <;>
          omega
    rw [eq1, eq2, wind]
    omega
  · have h : side (wing n (!s)) v = side (n+1) u := by
      rcases hv with h|⟨f,h⟩
      · apply side_eq
        cases s <;> simp only [wing, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ite_true, ite_false, mark] at e ht ⊢ <;>
            omega
      · simp only [side, h, f]
        cases s <;> simp [wing, mark]
    rw [push_of e, wind, h]
    omega

theorem wind_twist (n : ℕ) (s : Bool) {u : Word} (hu : Good u) :
    wind (twist n s u) = wind u := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih =>
    rw [twist, wind]
    have t := ih (!s) hu.2
    by_cases e : k = n+1
    · subst k
      have h := turn_center n s hu.2 hu.1
      omega
    · rw [block, if_neg e]
      have h := turn_fixed n (!s) hu.2 e hu.1
      unfold turn at h
      omega

theorem cmp_block (n : ℕ) (s : Bool) (k : ℕ) {x y : Word} (hx : Good x) (hy : Good y) :
    cmp (block n s k x) (block n s k y) =
      -cmp x y + 2 * (wind (block n s k x) + wind x - (wind (block n s k y) + wind y)) := by
  unfold block
  split
  · rw [cmp_push _ (good_push _ (good_push _ hx)) (good_push _ (good_push _ hy)),
        cmp_push _ (good_push _ hx) (good_push _ hy), cmp_push _ hx hy]
    unfold turn
    omega
  · exact cmp_push k hx hy

theorem twist_ne_nil (n : ℕ) (s : Bool) {u : Word} (hu : Good u) (h : u ≠ []) :
    twist n s u ≠ [] := by
  intro e
  have g := twist_inv n (!s) hu
  rw [Bool.not_not, e, twist] at g
  exact h g.symm

theorem cmp_twist (n : ℕ) (s : Bool) {x y : Word} (hx : Good x) (hy : Good y) :
    cmp (twist n s x) (twist n s y) = cmp x y := by
  induction x generalizing s y with
  | nil =>
    by_cases h : y = []
    · subst y; rfl
    · have g := twist_ne_nil n s hy h
      rw [twist]
      cases he : twist n s y with
      | nil => exact (g he).elim
      | cons a v => cases y with
        | nil => contradiction
        | cons k u => rfl
  | cons k u ih =>
    let v := push k y
    have hv : Good v := good_push k hy
    have e : push k v = y := push_push k hy
    have f : push k u = k :: u := push_of hx.1
    have H : cmp (twist n s (push k u)) (twist n s (push k v)) =
        cmp (push k u) (push k v) := by
      rw [twist_push _ _ _ hx.2, twist_push _ _ _ hv,
        cmp_block _ _ _ (good_twist _ _ hx.2) (good_twist _ _ hv), ih (!s) hx.2 hv,
        ← twist_push _ _ _ hx.2, ← twist_push _ _ _ hv, wind_twist _ _ (good_push _ hx.2),
        wind_twist _ _ (good_push _ hv), wind_twist _ _ hx.2, wind_twist _ _ hv]
      exact (cmp_push k hx.2 hv).symm
    rw [f, e] at H
    exact H

end BraidGaps

/-! ## Cancellation and the Artin relations on reduced paths -/

namespace BraidGaps

abbrev Path := {u : Word // Good u}

def base : Path := ⟨[], good_nil⟩

def edge (k : ℕ) (p : Path) : Path := ⟨push k p.val, good_push k p.property⟩

def cross (n : ℕ) (s : Bool) (p : Path) : Path :=
  ⟨twist n s p.val, good_twist _ _ p.property⟩

theorem edge_edge (k : ℕ) (p : Path) : edge k (edge k p) = p :=
  Subtype.ext (push_push _ p.property)

theorem cross_base (n : ℕ) (s : Bool) : cross n s base = base := rfl

theorem cross_other (n : ℕ) (s : Bool) (j : ℕ) (p : Path) (h : j ≠ n+1) :
    cross n s (edge j p) = edge j (cross n (!s) p) := by
  apply Subtype.ext
  change twist n s (push j p.val) = push j (twist n (!s) p.val)
  rw [twist_push n s j p.property, block, if_neg h]

theorem cross_one (n : ℕ) (s : Bool) (p : Path) :
    cross n s (edge (n+1) p) =
      edge (wing n s) (edge (n+1) (edge (wing n (!s)) (cross n (!s) p))) := by
  apply Subtype.ext
  change twist n s (push (n+1) p.val) = _
  rw [twist_push n s _ p.property, block, if_pos rfl]
  rfl

theorem path_induction {P : Path → Prop} (p : Path) (h0 : P base)
    (h : ∀ (k : ℕ) (x : Path), P x → P (edge k x)) : P p := by
  obtain ⟨x,hx⟩ := p
  induction x with
  | nil => exact h0
  | cons k x ih =>
    have H := h k ⟨x,hx.2⟩ (ih hx.2)
    have e : edge k ⟨x,hx.2⟩ = ⟨k::x,hx⟩ := Subtype.ext (push_of hx.1)
    rwa [e] at H

theorem cross_far (n m : ℕ) (h : n+2 ≤ m ∨ m+2 ≤ n) (s : Bool) (p : Path) :
    cross n s (cross m s p) = cross m s (cross n s p) := by
  induction p using path_induction generalizing s with
  | h0 => rfl
  | h j p ih =>
    have w (b : Bool) : wing n b ≠ m+1 := by cases b <;> simp [wing] <;> omega
    have v (b : Bool) : wing m b ≠ n+1 := by cases b <;> simp [wing] <;> omega
    by_cases a : j = n+1
    · subst j
      rw [cross_other m s _ p (by omega), cross_one, cross_one,
          cross_other _ _ _ _ (w s), cross_other _ _ _ _ (by omega),
          cross_other _ _ _ _ (w (!s)), Bool.not_not, ih]
    · by_cases b : j = m+1
      · subst j
        rw [cross_other n s _ p a, cross_one, cross_one,
          cross_other _ _ _ _ (v s), cross_other _ _ _ _ (by omega),
          cross_other _ _ _ _ (v (!s)), Bool.not_not, ih]
      · rw [cross_other m s _ p b, cross_other n s _ _ a, cross_other n s _ p a,
          cross_other m s _ _ b, ih]

theorem cross_adj (n : ℕ) (s : Bool) (p : Path) :
    cross n s (cross (n+1) s (cross n s p)) =
      cross (n+1) s (cross n s (cross (n+1) s p)) := by
  induction p using path_induction generalizing s with
  | h0 => rfl
  | h j p ih =>
    by_cases h : j = n+1 ∨ j = n+2
    · rcases h with rfl|rfl <;> cases s <;>
        simp (disch := omega) only [cross_one, wing, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, cross_other, edge_edge, ih]
    · rw [cross_other _ _ _ p (by omega), cross_other _ _ _ _ (by omega),
          cross_other _ _ _ _ (by omega), cross_other _ _ _ p (by omega),
          cross_other _ _ _ _ (by omega), cross_other _ _ _ _ (by omega), ih]

def artin (n : ℕ) : Equiv.Perm Path where
  toFun := cross n true
  invFun := cross n false
  left_inv p := Subtype.ext (twist_inv n false p.property)
  right_inv p := Subtype.ext (twist_inv n true p.property)

end BraidGaps

/-! ## The group action, the shift and finite support -/

namespace BraidGaps

open OMA.S_mo_261317

abbrev B := InfiniteBraidGroup

-- The presentation lemmas and shift construction are from the scout
-- brennanmceachran.
-- Uses note #2560420

lemma adjacent_eq (i : ℕ+) :
    braidGenerator i * braidGenerator (i+1) * braidGenerator i =
    braidGenerator (i+1) * braidGenerator i * braidGenerator (i+1) := by
  have h : adjacentBraidRelator i ∈ infiniteBraidRelators := Or.inr ⟨i,rfl⟩
  unfold adjacentBraidRelator at h
  simpa only [map_mul, braidGenerator, PresentedGroup.of] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem h

lemma far_eq (i j : ℕ+) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    braidGenerator i * braidGenerator j = braidGenerator j * braidGenerator i := by
  have h' : farCommutationRelator i j ∈ infiniteBraidRelators := Or.inl ⟨i,j,h,rfl⟩
  unfold farCommutationRelator at h'
  simpa only [map_mul, braidGenerator, PresentedGroup.of] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem h'

lemma exists_shift : ∃ sh : InfiniteBraidGroup →* InfiniteBraidGroup,
    ∀ i : ℕ+, sh (braidGenerator i) = braidGenerator (i+1) := by
  let f := fun i : ℕ+ => braidGenerator (i+1)
  have h : ∀ r ∈ infiniteBraidRelators, FreeGroup.lift f r = 1 := by
    rintro r (⟨i,j,h,rfl⟩ | ⟨i,rfl⟩)
    · simp only [farCommutationRelator,map_mul,map_inv,FreeGroup.lift_apply_of,f]
      exact mul_inv_eq_one.mpr (far_eq _ _ (by simp; omega))
    · simp only [adjacentBraidRelator,map_mul,map_inv,FreeGroup.lift_apply_of,f]
      exact mul_inv_eq_one.mpr (adjacent_eq _)
  exact ⟨PresentedGroup.toGroup h, fun _ => PresentedGroup.toGroup.of h⟩


theorem braid_induction {P : B → Prop} (x : B) (unit : P 1) (letter : ∀ i, P (braidGenerator i))
    (inv : ∀ y, P y → P y⁻¹) (prod : ∀ y z, P y → P z → P (y*z)) : P x := by
  let H : Subgroup B := {
    carrier := {y | P y}
    one_mem' := unit
    mul_mem' := fun {y z} => prod y z
    inv_mem' := fun {y} => inv y }
  exact PresentedGroup.generated_by _ H letter x

def gen (i : ℕ+) := artin ((i : ℕ)-1)

theorem valid_relations : ∀ r ∈ infiniteBraidRelators, FreeGroup.lift gen r = 1 := by
  rintro r (⟨i,j,h,rfl⟩ | ⟨i,rfl⟩)
  · simp only [farCommutationRelator, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply mul_inv_eq_one.mpr
    apply Equiv.ext
    intro p
    exact cross_far ((i : ℕ)-1) ((j : ℕ)-1) (by have := i.pos; have := j.pos; omega) true p
  · simp only [adjacentBraidRelator, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply mul_inv_eq_one.mpr
    apply Equiv.ext
    intro p
    have h : ((i+1 : ℕ+) : ℕ)-1 = ((i : ℕ)-1)+1 := by
      change (i : ℕ)+1-1 = _
      have := i.pos
      omega
    unfold gen
    rw [h]
    exact cross_adj _ true p

def act : B →* Equiv.Perm Path := PresentedGroup.toGroup valid_relations

theorem act_gen (i : ℕ+) : act (braidGenerator i) = gen i :=
  PresentedGroup.toGroup.of valid_relations

theorem act_gen_apply (i : ℕ+) (p : Path) :
    act (braidGenerator i) p = cross ((i : ℕ)-1) true p := by
  rw [act_gen]
  rfl

theorem act_mul (x y : B) (p : Path) : act (x*y) p = act x (act y p) := by
  rw [map_mul]; rfl

theorem act_one (p : Path) : act 1 p = p := by rw [map_one]; rfl

theorem undo (x : B) (p : Path) : act x⁻¹ (act x p) = p := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem redo (x : B) (p : Path) : act x (act x⁻¹ p) = p := by
  rw [← act_mul, mul_inv_cancel, act_one]

def raisePath (p : Path) : Path := ⟨up p.val, up_good p.property⟩

theorem shifted (sh : B →* B) (hs : ∀ i, sh (braidGenerator i) = braidGenerator (i+1))
    (x : B) (p : Path) :
    act (sh x) (raisePath p) = raisePath (act x p) := by
  induction x using braid_induction generalizing p with
  | unit => rw [map_one, act_one, act_one]
  | letter i =>
    rw [hs, act_gen_apply, act_gen_apply]
    have h : ((i+1 : ℕ+) : ℕ)-1 = ((i : ℕ)-1)+1 := by
      change (i : ℕ)+1-1 = _
      have := i.pos
      omega
    rw [h]
    exact Subtype.ext (twist_up _ _ _)
  | inv y ih =>
    rw [map_inv]
    apply (act (sh y)).injective
    rw [redo, ih, redo]
  | prod y z ihy ihz => rw [map_mul, act_mul, act_mul, ihz, ihy]

theorem cmp_act (x : B) (p q : Path) :
    cmp (act x p).val (act x q).val = cmp p.val q.val := by
  induction x using braid_induction generalizing p q with
  | unit => rw [act_one, act_one]
  | letter i =>
    rw [act_gen_apply, act_gen_apply]
    exact cmp_twist _ _ p.property q.property
  | inv y ih =>
    have e := ih (act y⁻¹ p) (act y⁻¹ q)
    rw [redo, redo] at e
    exact e.symm
  | prod y z ihy ihz => rw [act_mul, act_mul, ihy, ihz]

def start (m : ℕ) : Path := ⟨[m],good_one m⟩

theorem support (x : B) : ∃ N : ℕ, ∀ m ≥ N, act x (start m) = start m := by
  induction x using braid_induction with
  | unit => exact ⟨0,fun m _ => act_one _⟩
  | letter i =>
    refine ⟨(i : ℕ)+2, ?_⟩
    intro m hm
    rw [act_gen_apply]
    apply Subtype.ext
    change twist _ true [m] = [m]
    rw [twist, block, if_neg (by omega), twist, push_of (by simp [tip, mark])]
  | inv y ih =>
    obtain ⟨N,h⟩ := ih
    refine ⟨N,fun m hm => ?_⟩
    apply (act y).injective
    rw [redo, h m hm]
  | prod y z ihy ihz =>
    obtain ⟨A,ha⟩ := ihy
    obtain ⟨B,hb⟩ := ihz
    exact ⟨max A B,fun m hm => by rw [act_mul,hb m (by omega),ha m (by omega)]⟩

end BraidGaps

/-! ## The first half twist and its effect on the set of raised paths -/

namespace BraidGaps

theorem tip_up_ne (u : Word) : tip (up u) ≠ mark 0 := by
  rw [tip_up]
  unfold mark
  split <;> omega

theorem cmp_last (u w : Word) : cmp (0 :: u) (up w) = -1 := by
  rw [cmp_of (show tip (0 :: u) ≠ tip (up w) from (tip_up_ne w).symm)]
  have h := tip_up_ne w
  rw [if_neg]
  unfold ahead
  rw [tip_cons]
  unfold mark at *
  omega

theorem cmp_next_last (u : Word) {w : Word} (hw : Good w) : cmp (1 :: 0 :: u) (up w) = -1 := by
  by_cases h : tip (up w) = mark 1
  · have e : tip w = mark 0 := by
      by_contra hn
      exact (up_ne 0 w).mpr hn h
    obtain ⟨v,rfl⟩ : ∃ v, w = 0 :: v := ⟨_,tip_eq e⟩
    rw [up_cons, cmp_same, cmp_last]
    have hb : side 1 (up v) = 1 := by
      have hh : tip v ≠ mark 0 := hw.1
      rw [side_up 0]
      unfold side
      rw [if_pos (by unfold mark at *; omega)]
    rw [hb]
    rfl
  · rw [cmp_of (show tip (1 :: 0 :: u) ≠ tip (up w) from Ne.symm h)]
    have g := tip_up_ne w
    rw [if_neg]
    unfold ahead
    rw [tip_cons]
    unfold mark at *
    omega

theorem turn_twist {k : ℕ} (h : k ≠ 1) (s : Bool) {v : Word} (hv : Good v) :
    turn k (twist 0 s v) = turn k v := by
  have E := wind_twist 0 (!s) (good_push k hv)
  rw [twist_push _ _ _ hv, Bool.not_not, block, if_neg h] at E
  unfold turn
  rw [E, wind_twist _ _ hv]

theorem across {k : ℕ} (h : k ≠ 1) (s : Bool) {v : Word} (hv : Good v) :
    twist 0 s (push k v) = push k (twist 0 (!s) v) := by
  rw [twist_push _ _ _ hv, block, if_neg h]

theorem first_cross (s : Bool) {u : Word} (hu : Good (0 :: u)) :
    twist 0 s (up (0 :: u)) =
      wing 0 s :: 1 :: push (wing 0 (!s)) (twist 0 (!s) (up u)) := by
  have h := front 0 (!s) (up_good hu.2)
  rcases h with ⟨e,_⟩|⟨_,_,h⟩
  · exact ((up_ne 0 u).mpr hu.1 e).elim
  · rw [up_cons, twist, block, if_pos rfl, push_of h,
        push_of (show tip (1 :: _) ≠ mark (wing 0 s) from mark_ne.mpr (wing_ne 0 s).symm)]

theorem miss_zero {u : Word} (hu : Good (0 :: u)) :
    tip (twist 0 false (up u)) ≠ mark 0 := by
  rcases front 0 false (up_good hu.2) with ⟨e,_⟩|⟨_,h,_⟩
  · exact ((up_ne 0 u).mpr hu.1 e).elim
  · rcases h with h|⟨_,h⟩
    · rw [h]; exact tip_up_ne u
    · rw [h]; decide

theorem first_pos {u : Word} (hu : Good (0 :: u)) :
    ∃ w, twist 0 true (up (0 :: u)) = 2 :: 1 :: 0 :: w := by
  rw [first_cross _ hu]
  change ∃ w, 2 :: 1 :: push 0 (twist 0 false (up u)) = 2 :: 1 :: 0 :: w
  rw [push_of (miss_zero hu)]
  exact ⟨_,rfl⟩

theorem first_cmp (s : Bool) {u v : Word} (hu : Good (0 :: u)) (hv : Good v) :
    cmp (twist 0 s (twist 0 s (up (0 :: u)))) (up v) =
    cmp (twist 0 s (up (0 :: u))) (up v) := by
  have hg := good_twist 0 s (up_good hu)
  cases s with
  | false =>
    obtain ⟨w,hw⟩ : ∃ w, twist 0 false (up (0 :: u)) = 0 :: w :=
      ⟨_,first_cross false hu⟩
    rw [hw] at hg ⊢
    have q : tip (twist 0 false (0 :: w)) = mark 0 := by
      rcases front 0 false hg with ⟨h,_⟩|⟨_,h,_⟩
      · simp [tip, mark] at h
      · rcases h with h|⟨h,_⟩
        · exact h
        · simp [tip, wing, mark] at h
    obtain ⟨r,h⟩ : ∃ r, twist 0 false (0 :: w) = 0 :: r := ⟨_,tip_eq q⟩
    rw [h,cmp_last,cmp_last]
  | true =>
    obtain ⟨w,hw⟩ := first_pos hu
    rw [hw] at hg ⊢
    obtain ⟨r,hr⟩ : ∃ r, twist 0 false (1 :: 0 :: w) = 0 :: r := by
      rcases front 0 false hg.2 with h|h
      · obtain ⟨r,hr⟩ := h.2
        exact ⟨_,hr⟩
      · exact (h.1 rfl).elim
    have g : Good (0 :: r) := hr ▸ good_twist 0 false hg.2
    rw [twist,block,if_neg (by decide : 2 ≠ 0+1)]
    change cmp (push 2 (twist 0 false (1 :: 0 :: w))) (up v) = _
    rw [hr]
    have t : push 2 (1 :: 0 :: w) = 2 :: 1 :: 0 :: w := push_of (show tip (1 :: 0 :: w) ≠ mark 2 by rw [tip_cons]; decide)
    rw [← t]
    let b := push 1 v
    have hb : Good b := good_push _ hv
    have he : up v = push 2 (up b) := by
      rw [← up_push 1 b]
      exact congrArg up (push_push 1 hv).symm
    rw [he, cmp_push _ g (up_good hb), cmp_push _ hg.2 (up_good hb),
        cmp_last, cmp_next_last _ hb,
        turn_of (show tip (0 :: r) ≠ mark 2 by rw [tip_cons]; decide),
        turn_of (show tip (1 :: 0 :: w) ≠ mark 2 by rw [tip_cons]; decide)]
    rfl

theorem barrier (s : Bool) {x y : Word} (hx : Good x) (hy : Good y) :
    cmp (twist 0 s (twist 0 s (up x))) (up y) = cmp (twist 0 s (up x)) (up y) := by
  induction x generalizing s y with
  | nil => rfl
  | cons k u ih =>
    cases k with
    | zero => exact first_cmp s hx hy
    | succ k =>
      let v := push (k+1) y
      have hv : Good v := good_push _ hy
      have e : up y = push (k+2) (up v) := by
        rw [← up_push (k+1) v]
        exact congrArg up (push_push _ hy).symm
      have g : up ((k+1) :: u) = push (k+2) (up u) := by
        rw [← up_push (k+1), push_of hx.1]
      have h : k+2 ≠ 1 := by omega
      have hh := up_good hx.2
      have ht := good_twist 0 (!s) hh
      rw [g,e,across h s hh,across h s ht,cmp_push _ (good_twist 0 (!s) ht) (up_good hv),
        cmp_push _ ht (up_good hv), turn_twist h (!s) ht, ih (!s) hx.2 hv]

theorem motion (s : Bool) {x : Word} (hx : Good x) :
    cmp (twist 0 s (up x)) (up x) =
      if 0 ∈ x then (if s then 1 else -1) else 0 := by
  induction x generalizing s with
  | nil => simp [up, twist, cmp]
  | cons k u ih =>
    cases k with
    | zero =>
      rw [first_cross _ hx,up_cons]
      cases s <;> simp [cmp, wing]
    | succ k =>
      have g : up ((k+1) :: u) = push (k+2) (up u) := by
        rw [← up_push (k+1), push_of hx.1]
      have h : k+2 ≠ 1 := by omega
      have hh := up_good hx.2
      rw [g,across h s hh,cmp_push _ (good_twist 0 (!s) hh) hh,turn_twist h (!s) hh,
        ih (!s) hx.2]
      cases s <;> by_cases e : 0 ∈ u <;> simp [e]

end BraidGaps

/-! ## The ordered alphabet of comparison classes -/

namespace BraidGaps

def sign (p q : Path) := cmp p.val q.val

theorem sign_swap (x y : Path) : sign x y = -sign y x := cmp_swap _ _

theorem sign_self (x : Path) : sign x x = 0 := cmp_self _

theorem sign_zero {x y : Path} (h : sign x y = 0) : x = y := Subtype.ext (cmp_zero h)

theorem sign_range (x y : Path) : -1 ≤ sign x y ∧ sign x y ≤ 1 := cmp_range _ _

theorem sign_trans {a b c : Path} (h : sign a b ≤ 0) (g : sign b c ≤ 0) :
    sign a c ≤ 0 := by
  by_cases e : sign a b = 0
  · rwa [sign_zero e]
  by_cases f : sign b c = 0
  · rwa [← sign_zero f]
  have t : -1 ≤ sign a b + sign b c + sign c a := (triangle a.val b.val c.val).1
  rw [sign_swap]
  omega

theorem sign_act (x : B) (p q : Path) : sign (act x p) (act x q) = sign p q := cmp_act x p q

theorem sign_raise (p q : Path) : sign (raisePath p) (raisePath q) = sign p q := cmp_up _ _

def bump := cross 0 false

theorem sign_bump (p q : Path) : sign (bump p) (bump q) = sign p q :=
  cmp_twist 0 false p.property q.property

theorem bump_compare (p : Path) :
    sign (bump (raisePath p)) (raisePath p) = if 0 ∈ p.val then -1 else 0 := by
  exact motion false p.property

theorem bump_ge (p : Path) : sign (bump (raisePath p)) (raisePath p) ≤ 0 := by
  rw [bump_compare]
  split <;> omega

theorem bump_fixed (p : Path) :
    bump (raisePath p) = raisePath p ↔ 0 ∉ p.val := by
  constructor
  · intro e h
    have q := bump_compare p
    rw [e, sign_self, if_pos h] at q
    omega
  · intro h
    apply sign_zero
    rw [bump_compare, if_neg h]

theorem bump_barrier (p q : Path) :
    sign (bump (bump (raisePath p))) (raisePath q) =
      sign (bump (raisePath p)) (raisePath q) := barrier false p.property q.property

def under (p q : Path) := sign (bump (raisePath q)) (raisePath p) ≤ 0

theorem under_trans {p q r : Path} (hp : under p q) (hq : under q r) : under p r := by
  have e : sign (bump (bump (raisePath r))) (bump (raisePath q)) ≤ 0 := by
    rw [sign_bump]; exact hq
  unfold under
  rw [← bump_barrier]
  exact sign_trans e hp

theorem under_total (x y : Path) : under x y ∨ under y x := by
  rcases le_total (sign (raisePath y) (raisePath x)) 0 with h|h
  · exact .inl (sign_trans (bump_ge y) h)
  · exact .inr (sign_trans (bump_ge x) (by rw [sign_swap]; omega))

structure Level where
  pt : Path

instance : Preorder Level where
  le a b := under a.pt b.pt
  le_refl a := bump_ge a.pt
  le_trans _ _ _ := under_trans

instance : DecidableLE Level :=
  fun x y => inferInstanceAs (Decidable (sign (bump (raisePath y.pt)) (raisePath x.pt) ≤ 0))

instance : DecidableLT Level :=
  fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

instance : @Std.Total Level (· ≤ ·) where
  total a b := under_total a.pt b.pt

abbrev Digit := Antisymmetrization Level (· ≤ ·)

def digit (p : Path) : Digit := toAntisymmetrization (· ≤ ·) (Level.mk p)

theorem digit_le (p q : Path) :
    digit p ≤ digit q ↔ sign (bump (raisePath q)) (raisePath p) ≤ 0 := Iff.rfl

theorem digit_eq {x y : Path} (e : digit x = digit y) (h : 0 ∉ x.val) : x = y := by
  have f := (bump_fixed x).mpr h
  have h1 := (digit_le x y).mp e.le
  have h2 := (digit_le y x).mp e.ge
  rw [f] at h2
  have z := sign_bump (raisePath x) (raisePath y)
  rw [f, sign_swap (raisePath x) (bump _)] at z
  apply sign_zero
  rw [← sign_raise]
  omega

theorem bump_hit {p q : Path} (h : bump (raisePath p) = raisePath q) :
    0 ∉ p.val ∧ p = q := by
  have a := bump_barrier p q
  rw [← h, sign_self, sign_bump] at a
  have f := sign_zero a
  refine ⟨(bump_fixed p).mp f, sign_zero ?_⟩
  rw [← sign_raise, ← h, f, sign_self]

end BraidGaps

/-! ## Counting odd multiplicities to control termination -/

namespace BraidGaps

def oddPath : Word → Bool
  | [] => false
  | _ :: v => !oddPath v

def bit (i : ℕ) : Word → Bool
  | [] => false
  | k :: v => if i < k then !bit i v else bit i v

theorem odd_push (k : ℕ) (v : Word) : oddPath (push k v) = !oddPath v := by
  by_cases h : tip v = mark k
  · obtain ⟨r,rfl⟩ : ∃ r, v = k :: r := ⟨_,tip_eq h⟩
    rw [push_cons,oddPath,Bool.not_not]
  · rw [push_of h,oddPath]

theorem bit_push (i k : ℕ) (v : Word) :
    bit i (push k v) = if i < k then !bit i v else bit i v := by
  by_cases h : tip v = mark k
  · obtain ⟨r,rfl⟩ : ∃ r, v = k :: r := ⟨_,tip_eq h⟩
    rw [push_cons,bit]
    split <;> simp
  · rw [push_of h,bit]

theorem odd_twist (n : ℕ) (s : Bool) (u : Word) :
    oddPath (twist n s u) = oddPath u := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih => rw [twist,block,oddPath]; split <;> simp only [odd_push,ih,Bool.not_not]

def exch (n i : ℕ) := if i = n then n+1 else if i = n+1 then n else i

theorem exch_inv (n i : ℕ) : exch n (exch n i) = i := by
  unfold exch
  split <;> split <;> first | omega | (split <;> omega)

theorem bit_block (n : ℕ) (s : Bool) (i k : ℕ) (v : Word) :
    bit i (block n s k v) = if exch n i < k then !bit i v else bit i v := by
  unfold block
  split
  next h =>
    subst k
    simp only [bit_push]
    by_cases h1 : i < n
    · have h2 : i < n+1 := by omega
      have h3 (b : Bool) : i < wing n b := by cases b <;> simp [wing] <;> omega
      have h4 : exch n i < n+1 := by unfold exch; split <;> first | omega | (split <;> omega)
      simp only [if_pos (h3 _), if_pos h2, if_pos h4, Bool.not_not]
    by_cases h2 : n+1 < i
    · have h3 (b : Bool) : ¬ i < wing n b := by cases b <;> simp [wing] <;> omega
      have h4 : ¬ exch n i < n+1 := by unfold exch; split <;> first | omega | (split <;> omega)
      simp only [if_neg (h3 _), if_neg (by omega : ¬i < n+1), if_neg h4]
    rcases (show i = n ∨ i = n+1 by omega) with rfl|rfl <;> cases s <;>
      simp [exch, wing]
  next h =>
    rw [bit_push]
    have e : exch n i < k ↔ i < k := by
      unfold exch
      split <;> first | omega | (split <;> omega)
    simp only [e]

theorem bit_twist (n : ℕ) (s : Bool) (i : ℕ) (u : Word) :
    bit i (twist n s u) = bit (exch n i) u := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih => rw [twist, bit_block, ih, bit]

def marks (v : Word) : Set ℕ := {i | bit i v = true}

theorem finite_marks (v : Word) : (marks v).Finite := by
  induction v with
  | nil =>
    have h : marks [] = ∅ := by ext i; simp [marks, bit]
    rw [h]; exact Set.finite_empty
  | cons k u ih =>
    refine ((Set.finite_lt_nat k).union ih).subset ?_
    intro i hi
    change bit i (k::u) = true at hi
    rw [bit] at hi
    split at hi
    · exact Or.inl ‹_›
    · exact Or.inr hi

noncomputable def weight (p : Path) : ℕ := (marks p.val).ncard

theorem weight_cross (n : ℕ) (s : Bool) (p : Path) :
    weight (cross n s p) = weight p := by
  have h : marks (cross n s p).val = exch n '' marks p.val := by
    ext i
    change bit i (twist n s p.val) = true ↔ ∃ j, bit j p.val = true ∧ exch n j = i
    rw [bit_twist]
    constructor
    · exact fun a => ⟨_,a,exch_inv _ _⟩
    · rintro ⟨j,hj,rfl⟩
      rw [exch_inv]
      exact hj
  unfold weight
  rw [h,Set.ncard_image_of_injective _ (Function.LeftInverse.injective (exch_inv n))]

theorem preserved (x : B) (p : Path) :
    weight (act x p) = weight p ∧ oddPath (act x p).val = oddPath p.val := by
  induction x using braid_induction generalizing p with
  | unit => rw [act_one]; exact ⟨rfl,rfl⟩
  | letter i =>
    rw [act_gen_apply]
    exact ⟨weight_cross _ _ _,odd_twist _ _ _⟩
  | inv y ih =>
    have e := ih (act y⁻¹ p)
    rw [redo] at e
    exact ⟨e.1.symm,e.2.symm⟩
  | prod y z ihy ihz =>
    rw [act_mul]
    exact ⟨(ihy _).1.trans (ihz _).1, (ihy _).2.trans (ihz _).2⟩

theorem bit_succ (i : ℕ) (w : Word) : bit i.succ (up w) = bit i w := by
  induction w with
  | nil => rfl
  | cons k v ih => simp only [up_cons,bit,ih,Nat.succ_lt_succ_iff]

theorem bit_zero (w : Word) : bit 0 (up w) = oddPath w := by
  induction w with
  | nil => rfl
  | cons k v ih => simp only [up_cons,bit,if_pos (Nat.zero_lt_succ k),ih,oddPath]

theorem odd_up (w : Word) : oddPath (up w) = oddPath w := by
  induction w with
  | nil => rfl
  | cons k v ih => rw [up_cons,oddPath,oddPath,ih]

theorem weight_raise (p : Path) (h : oddPath p.val = true) :
    weight (raisePath p) = weight p + 1 := by
  have e : marks (up p.val) = insert 0 (Nat.succ '' marks p.val) := by
    ext i
    cases i with
    | zero => simp [marks,bit_zero,h]
    | succ i => simp [marks,bit_succ]
  have z : 0 ∉ Nat.succ '' marks p.val := by simp
  change (marks (up p.val)).ncard = (marks p.val).ncard + 1
  rw [e, Set.ncard_insert_of_notMem z ((finite_marks _).image _),
      Set.ncard_image_of_injective _ Nat.succ_injective]

theorem good_of_up {w : Word} (h : Good (up w)) : Good w := by
  induction w with
  | nil => exact good_nil
  | cons k u ih => exact ⟨(up_ne k u).mp h.1,ih h.2⟩

theorem up_pred {w : Word} (h : 0 ∉ w) : up (w.map Nat.pred) = w := by
  induction w with
  | nil => rfl
  | cons k u ih =>
    have hu : 0 ∉ u := by simp_all
    have hk : k ≠ 0 := by intro e; subst k; exact h List.mem_cons_self
    rw [List.map_cons, up_cons, ih hu,show k.pred + 1 = k from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)]

def down (p : Path) : Path :=
  if h : 0 ∈ p.val then base
  else ⟨p.val.map Nat.pred, good_of_up (by rw [up_pred h]; exact p.property)⟩

theorem raise_down (p : Path) (h : 0 ∉ p.val) : raisePath (down p) = p := by
  unfold down
  rw [dif_neg h]
  exact Subtype.ext (up_pred h)

theorem raise_clear (p : Path) : 0 ∉ (raisePath p).val := by
  change 0 ∉ p.val.map Nat.succ
  simp

theorem down_raise (p : Path) : down (raisePath p) = p := by
  unfold down
  rw [dif_neg (raise_clear p)]
  apply Subtype.ext
  change (p.val.map Nat.succ).map Nat.pred = p.val
  simp [List.map_map,Function.comp_def]

theorem down_odd {p : Path} (h : 0 ∉ p.val) (ho : oddPath p.val = true) :
    oddPath (down p).val = true := by
  have e := odd_up (down p).val
  change oddPath (raisePath (down p)).val = oddPath (down p).val at e
  rw [raise_down _ h] at e
  exact e.symm.trans ho

theorem weight_down {p : Path} (h : 0 ∉ p.val) (ho : oddPath p.val = true) :
    weight p = weight (down p) + 1 := by
  have e := weight_raise (down p) (down_odd h ho)
  rwa [raise_down _ h] at e

end BraidGaps

/-! ## Itineraries and the comparison induction -/

namespace BraidGaps

open OMA.S_mo_261317

def step (x : B) (p : Path) : Path := act x⁻¹ (down p)

def tour (x : B) : ℕ → Path → List Digit
  | 0, _ => []
  | n+1, p => if 0 ∈ p.val then [] else digit (step x p) :: tour x n (step x p)

theorem tour_stop (x : B) (n : ℕ) {p : Path} (h : 0 ∈ p.val) : tour x n p = [] := by
  cases n with
  | zero => rfl
  | succ n => rw [tour, if_pos h]

theorem tour_more (x : B) (n : ℕ) {p : Path} (h : 0 ∉ p.val) :
    tour x (n+1) p = digit (step x p) :: tour x n (step x p) := by
  rw [tour, if_neg h]

theorem prepend_lt (d : Digit) (u v : List Digit) :
    d :: u < d :: v ↔ u < v := List.lex_cons_iff

theorem prepend_le (d : Digit) (u v : List Digit) :
    d :: u ≤ d :: v ↔ u ≤ v := by
  rw [← not_lt, prepend_lt, not_lt]

theorem head_lt {a b : Digit} (h : a < b) (u v : List Digit) :
    a :: u < b :: v := List.Lex.rel h

theorem head_le {a b : Digit} {u v : List Digit} (h : a :: u ≤ b :: v) :
    a ≤ b := by
  by_contra! hn
  exact (not_le_of_gt (head_lt hn v u)) h

theorem act_bump (p : Path) : act (braidGenerator 1)⁻¹ p = bump p := by
  rw [map_inv,act_gen]
  rfl

theorem step_recover (x : B) {p : Path} (h : 0 ∉ p.val) :
    raisePath (act x (step x p)) = p := by
  rw [step, redo, raise_down _ h]

theorem step_odd (x : B) {p : Path} (h : 0 ∉ p.val) (ho : oddPath p.val = true) :
    oddPath (step x p).val = true := by
  rw [step,(preserved _ _).2]
  exact down_odd h ho

theorem step_weight (x : B) {p : Path} (h : 0 ∉ p.val) (ho : oddPath p.val = true) :
    weight (step x p) + 1 = weight p := by
  rw [step,(preserved _ _).1,← weight_down h ho]

variable (sh : B →* B)

theorem transport (hs : ∀ i, sh (braidGenerator i) = braidGenerator (i+1))
    (x y : B) {p : Path} (h : 0 ∉ p.val) :
    step (braidStar sh x y) (raisePath (act x p)) =
    act (sh x) (bump (raisePath (step y p))) := by
  rw [step,down_raise,braidStar,mul_inv_rev,mul_inv_rev,mul_inv_rev,← map_inv,inv_inv,
      act_mul,act_mul,act_mul,undo,← map_inv,act_bump,step,← shifted sh hs,raise_down _ h]

theorem pivot (hs : ∀ i, sh (braidGenerator i) = braidGenerator (i+1))
    (x y : B) {p : Path} (h : 0 ∉ p.val) :
    sign (step (braidStar sh x y) (raisePath (act x p))) p =
      sign (bump (raisePath (step y p))) (raisePath (step x p)) := by
  have e : act (sh x) (raisePath (step x p)) = p := by
    rw [shifted sh hs,step_recover _ h]
  rw [transport sh hs x y h,← sign_act (sh x) (bump _) (raisePath (step x p)), e]

theorem level_step {p t r s : Path} (h : 0 ∉ p.val)
    (e : sign t p = sign (bump (raisePath s)) (raisePath r)) (ne : t ≠ p) :
    digit r ≤ digit s ↔ digit p < digit t := by
  rw [digit_le,← not_le,digit_le,(bump_fixed p).mpr h,sign_raise,sign_swap p t,← e]
  have g : sign t p ≠ 0 := fun he => ne (sign_zero he)
  omega

theorem tie_stops {t p r s : Path} (e : sign t p = sign (bump (raisePath s)) (raisePath r))
    (ne : t ≠ p) (d : digit r = digit s) : 0 ∈ r.val ∧ 0 ∈ s.val := by
  have H : 0 ∈ s.val := by
    by_contra h
    have eq := digit_eq d.symm h
    rw [(bump_fixed s).mpr h,eq,sign_self] at e
    exact ne (sign_zero e)
  refine ⟨?_,H⟩
  by_contra h
  rw [digit_eq d h] at h
  exact h H

theorem nonzero_case (x y z : B) (n : ℕ) {p t r s : Path} (h : 0 ∉ p.val)
    (e : sign t p = sign (bump (raisePath s)) (raisePath r)) (ne : t ≠ p) :
    digit r :: tour x n r ≤ digit s :: tour y n s ↔
    digit p :: (digit s :: tour y n s) < digit t :: tour z (n+1) t := by
  have f := level_step h e ne
  constructor
  · intro le
    exact head_lt (f.mp (head_le le)) _ _
  · intro lt
    have g := List.head_le_of_lt lt
    have he : digit p ≠ digit t := fun eq => ne (digit_eq eq h).symm
    rcases (f.mpr (lt_of_le_of_ne g he)).lt_or_eq with a|a
    · exact (head_lt a _ _).le
    · obtain ⟨h1,h2⟩ := tie_stops e ne a
      rw [tour_stop _ _ h1,tour_stop _ _ h2,a]

theorem compare_tour (hs : ∀ i, sh (braidGenerator i) = braidGenerator (i+1))
    (x y : B) (n : ℕ) (p : Path) (h : 0 ∉ p.val) (ho : oddPath p.val = true)
    (hn : weight p ≤ n) :
    tour x n p ≤ tour y n p ↔
      digit p :: tour y n p < tour (braidStar sh x y) (n+1) (raisePath (act x p)) := by
  induction n generalizing p with
  | zero =>
    have e := weight_down h ho
    omega
  | succ n ih =>
    rw [tour_more x n h,tour_more y n h,tour_more _ (n+1) (raise_clear _)]
    have e := pivot sh hs x y h
    by_cases he : step (braidStar sh x y) (raisePath (act x p)) = p
    · have eq := e
      rw [he,sign_self] at eq
      obtain ⟨hs0,hsr⟩ := bump_hit (sign_zero eq.symm)
      have hr : 0 ∉ (step x p).val := hsr ▸ hs0
      rw [he,prepend_lt,hsr,prepend_le]
      have hw := step_weight x h ho
      have g := ih (step x p) hr (step_odd x h ho) (by omega)
      rwa [step_recover x h] at g
    · exact nonzero_case _ _ _ n h e he

noncomputable def approx (x : B) (m : ℕ) : List Digit :=
  tour x (weight (start m) + 1) (start (m+1))

theorem approx_pad {x : B} {m : ℕ} (h : act x (start m) = start m) :
    approx x m = digit (start m) :: tour x (weight (start m)) (start m) := by
  have e : step x (raisePath (start m)) = start m := by
    rw [step,down_raise]
    exact (congrArg (act x⁻¹) h).symm.trans (undo x _)
  change tour x _ (raisePath (start m)) = _
  rw [tour_more _ _ (raise_clear _),e]

theorem approx_comparison (hs : ∀ i, sh (braidGenerator i) = braidGenerator (i+1))
    (x y : B) (m : ℕ) (hm : 0 < m) (hx : act x (start m) = start m)
    (hy : act y (start m) = start m) :
    approx x m ≤ approx y m ↔ approx y m < approx (braidStar sh x y) m := by
  have clear : 0 ∉ (start m).val := by
    change 0 ∉ [m]
    simp [Nat.ne_of_lt hm]
  have a := compare_tour sh hs x y (weight (start m)) (start m) clear rfl le_rfl
  rw [hx] at a
  rw [approx_pad hx,approx_pad hy,prepend_le]
  exact a

end BraidGaps

/-! ## One ordered type for all finite supports -/

namespace BraidGaps

open OMA.S_mo_261317 Filter Ultrafilter

abbrev Target := Germ (hyperfilter ℕ : Filter ℕ) (List Digit)

noncomputable def gauge (x : B) : Target := (approx x : Target)

theorem gauge_cmp (sh : B →* B) (hs : ∀ i, sh (braidGenerator i) = braidGenerator (i+1))
    (x y : B) : gauge x ≤ gauge y ↔ gauge y < gauge (braidStar sh x y) := by
  obtain ⟨a,ha⟩ := support x
  obtain ⟨b,hb⟩ := support y
  have ev : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ),
      (approx x m ≤ approx y m ↔ approx y m < approx (braidStar sh x y) m) := by
    apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [eventually_ge_atTop (a+b+1)] with m hm
    exact approx_comparison sh hs x y m (by omega) (ha _ (by omega)) (hb _ (by omega))
  unfold gauge
  rw [Germ.coe_le, Germ.coe_lt]
  exact ⟨fun h => (ev.and h).mono (fun _ e => e.1.mp e.2),
    fun h => (ev.and h).mono (fun _ e => e.1.mpr e.2)⟩

theorem critical_gauge : CriticalPointGaugeExists := by
  obtain ⟨sh, hs⟩ := exists_shift
  refine ⟨sh,hs,Target,inferInstance,gauge,?_⟩
  intro x y
  have e := gauge_cmp sh hs x y
  exact ⟨fun h => le_of_not_gt (fun g => h.not_ge (e.mpr g)), e.mp⟩

end BraidGaps

theorem OMA.solution : type_of% @OMA.S_mo_261317.main := by
  exact BraidGaps.critical_gauge
