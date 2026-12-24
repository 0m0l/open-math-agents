import OMAStatements.S_mo_404618
import Mathlib

/-!
# Two Langton ants on the initially white plane

Credit: @Cameron-Lyons.

This proves the complete classification through taxicab distance nine and gives
a two-part reduction for the rest of MathOverflow 404618. Translate the left ant
to the origin, always keeping the signs of the coordinates of the other ant.

* Twenty-four offsets have a first head-on exchange at the explicit time m in
  short_table. We prove that their least period is exactly 4m.
* The remaining offset (1,4) has an expanding diamond orbit. At time
  120 k² + 520 k + 548 the ants are at (10,-4-6k) north and (-1,12+6k) south.
  See diamond for the infinite-orbit proof and diamond_escape for the consequence.
* For larger distances a hypothetical least period 8n gives a first positive
  mirror at time 4n. A blank at any intervening multiple of four can only exchange
  the initial rows, with the vertical gap divisible by four. We need to exclude
  that event only for a lower right ant. Otherwise a smaller mirror suffices.
  Both remaining assertions are stated below. Neither is assumed for small offsets.

The desk notes of @Chihiro-g (2435744, 2436944) identified (1,4) as the
exceptional growing circuit in a much larger numerical survey. The affine ray
decomposition, window tests and polynomial-time orbit certificate below give
a proof of that escape. The crossing and reversal approach is due to @ilpoli
and @survexman (PR 241832), with reversible-step details also in @Qianfanshuihe's
note 2588316. The midpoint and line-charge approach follows @alinamuliak
and @Chihiro-g. The mixed xy charge is motivated by @Ho2ru's note 2623982.
All computations used in the proof are checked in the kernel.
-/

namespace OMA.R_mo_404618_R3
open OMA.S_mo_404618

/-- Exclude an exact exchange of rows on a fresh white board.
The right ant starts strictly below the left one. -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → Odd x.natAbs → y < 0 → y % 4 = 0 →
    11 ≤ x.natAbs + y.natAbs →
    ∀ n : ℕ, 0 < n → step^[4*n] (initial (0,0) (x,y)) ≠ initial (0,y) (x,0)

/-- Descent for nonempty mirrors. The test at time t uses only the two incoming edges
and reflection of the black set. It suffices to inspect trajectories without an exchange
in the first half of the segment or a blank at any positive multiple of four in it. -/
def H2 : Prop :=
  ∀ x y : ℤ, 0 < x → Odd x.natAbs → Even y.natAbs → 11 ≤ x.natAbs + y.natAbs →
    let run := fun t : ℕ => step^[t] (initial (0,0) (x,y))
    let c : Cell := (x,y-1)
    let mirror := fun t : ℕ =>
      (run t).black.image (fun z => c-z) = (run t).black ∧
      (run t).first.direction = (run t).second.direction ∧
      (run t).first.position + (run t).second.position = c + (run t).first.direction
    ∀ n : ℕ, 0 < n →
      (∀ i ≤ 2*n, (run i).first ≠
        ⟨(run i).second.position - (run i).second.direction, -(run i).second.direction⟩) →
      (∀ j : ℕ, 0 < j → j ≤ n → (run (4*j)).black ≠ ∅) →
      mirror (4*n) → ∃ k : ℕ, 0 < k ∧ k < 4*n ∧ mirror k


/- The expanding diamond at signed separation (1,4). -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
theorem diamond (k : ℕ) :
    let s := (step^[120*k^2+520*k+548]) (initial (0,0) (1,4))
    s.first = ⟨(10,-4-6*(k:ℤ)),(0,1)⟩ ∧
    s.second = ⟨(-1,12+6*(k:ℤ)),(0,-1)⟩ := by
  -- The finite simulator uses one bit for each point in a 64 by 64 reference square. Its
  -- windows are checked on every move. The actual grid is infinite throughout the proof.
  let Zones := List (Cell × Cell)
  let Game := ℕ × Ant × Ant

  let index (p : Cell) : ℕ := (p.1 + 32 + 64 * (p.2 + 32)).toNat

  let bit (p : Cell) : ℕ := 1 <<< index p

  let inside (p : Cell) (R : Cell × Cell) : Bool :=
    decide (R.1.1 ≤ p.1 ∧ p.1 ≤ R.2.1 ∧ R.1.2 ≤ p.2 ∧ p.2 ≤ R.2.2)

  let allowed (rs : Zones) (p : Cell) : Bool := rs.any (inside p)

  let drive (bits : ℕ) (w : Ant) : Ant :=
    let d := w.direction
    let u := if bits.testBit (index w.position) then (-d.2, d.1) else (d.2, -d.1)
    ⟨(w.position.1 + u.1, w.position.2 + u.2), u⟩

  let next (g : Game) : Game :=
    let a := g.2.1
    let b := g.2.2
    (bit a.position ^^^ (bit b.position ^^^ g.1), drive g.1 a, drive g.1 b)

  let trial (U V : Zones) (n : ℕ) (g : Game) : Bool × Game :=
    Nat.rec (motive := fun _ => Bool × Game) (true,g)
      (fun _ s => (s.1 && allowed U s.2.2.1.position && allowed V s.2.2.2.position, next s.2)) n

  -- A point is a base cell plus a and b times two velocity vectors. A marker
  -- is either a point (tag zero) or a rightward diagonal ray of slope +1 or -1.
  -- The board is the XOR of its markers. A panel records the board and both ants.
  let Drift := Cell × Cell
  let K := Cell × Drift
  let Patch := List (ℤ × K)
  let Walker := K × Cell
  let Movie := Patch × Walker × Walker

  let locate (a b : ℕ) (p : K) : Cell :=
    (p.1.1 + (a : ℤ)*p.2.1.1 + (b : ℤ)*p.2.2.1,
     p.1.2 + (a : ℤ)*p.2.1.2 + (b : ℤ)*p.2.2.2)

  let ink (s : ℤ) (p q : Cell) : Bool :=
    if s = 0 then decide (p = q)
    else decide (p.1 ≤ q.1 ∧ q.2 - p.2 = (if s = 1 then 1 else -1) * (q.1 - p.1))

  let image (a b : ℕ) (B : Patch) (q : Cell) : Bool :=
    B.foldr (fun p t => ink p.1 (locate a b p.2) q ^^ t) false

  let safe (p : Cell) : Bool := inside p ((-32,-32),(31,31))

  let axis (v : Cell) : Bool :=
    decide ((v.1 = 0 ∧ (v.2 = 0 ∨ v.2 = 2 ∨ v.2 = -2)) ∨
            (v.2 = 0 ∧ (v.1 = 2 ∨ v.1 = -2)))

  let slot (v : Cell) : ℕ :=
    if v.1 = 0 then ((v.2 + 2) / 2).toNat else ((v.1 + 14) / 4).toNat

  let stamp (p : K) : ℕ :=
    index p.1 + 4096 * (slot p.2.1 + 5 * slot p.2.2)

  let admissible (p : K) : Bool := safe p.1 && axis p.2.1 && axis p.2.2

  let bump (p : K) (x y : ℤ) : K := ((p.1.1 + x, p.1.2 + y),p.2)

  -- Use coordinates x+y and x-y. A fan is a quadrant on one parity sublattice.
  -- Each ray is the difference of two fans and each singleton the difference of
  -- four fans. We check cancellation of equal affine fan tips, including velocities.
  let tips (m : ℤ × K) : List K :=
    let p := m.2
    if m.1 = 0 then [p,bump p 1 (-1),bump p 1 1,bump p 2 0]
    else if m.1 = 1 then [p,bump p 1 (-1)]
    else [p,bump p 1 1]

  let pack {α : Type} (k : α → ℕ) (l : List α) : ℕ :=
    l.foldr (fun x t => (1 <<< k x) ^^^ t) 0

  let signature (B : Patch) : Bool :=
    let l := B.flatMap tips
    l.all admissible && decide (pack stamp l = 0)

  let flat (B : Patch) : Patch :=
    B.map fun m => (m.1, m.2.1,(0,0),(0,0))

  let pins (dr : Cell → Drift) (ps : List Cell) : Patch :=
    ps.map (fun p => (0,p,dr p))

  let fan (p q : Cell) : Bool :=
    decide (p.1 + p.2 ≤ q.1 + q.2 ∧ p.1 - p.2 ≤ q.1 - q.2 ∧
      (q.1 + q.2 - p.1 - p.2) % 2 = 0)

  let parity {α : Type} (f : α → Bool) (l : List α) : Bool :=
    l.foldr (fun x t => f x ^^ t) false

  have packed_append {α : Type} (k : α → ℕ) (l r : List α) :
      pack k (l ++ r) = pack k l ^^^ pack k r := by
    induction l with
    | nil => simp [pack]
    | cons x l ih =>
      change (1 <<< k x) ^^^ pack k (l ++ r) = (1 <<< k x) ^^^ pack k l ^^^ pack k r
      rw [ih, Nat.xor_assoc]

  have parity_append {α : Type} (f : α → Bool) (l r : List α) :
      parity f (l ++ r) = (parity f l ^^ parity f r) := by
    induction l with
    | nil => simp [parity]
    | cons x l ih =>
      change (f x ^^ parity f (l ++ r)) = (f x ^^ parity f l ^^ parity f r)
      rw [ih, Bool.xor_assoc]

  have packed_bit {α : Type} (k : α → ℕ) (l : List α) (i : ℕ) :
      (pack k l).testBit i = parity (fun x => decide (k x = i)) l := by
    induction l with
    | nil => simp [pack,parity]
    | cons x l ih =>
      change ((1 <<< k x) ^^^ pack k l).testBit i =
        (decide (k x = i) ^^ parity (fun y => decide (k y = i)) l)
      rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, ih]

  have xor_cancel (a b : Bool) : (a ^^ b) = false ↔ a = b := by
    cases a <;> cases b <;> decide

  have nz_member {α : Type} (f : α → Bool) (l : List α)
      (h : parity f l = true) : ∃ x ∈ l, f x = true := by
    induction l with
    | nil => simp [parity] at h
    | cons x l ih =>
      by_cases e : f x = true
      · exact ⟨x, List.mem_cons_self, e⟩
      · change (f x ^^ parity f l) = true at h
        rw [Bool.eq_false_iff.mpr e, Bool.false_xor] at h
        obtain ⟨y,hy,ey⟩ := ih h
        exact ⟨y,List.mem_cons_of_mem x hy,ey⟩

  -- A zero code really means even multiplicity for every represented feature.
  -- Peel off one equal pair at a time. No assumption of probabilistic hashing is used.
  have zero_code {α : Type} (k : α → ℕ) (f : α → Bool) (l : List α)
      (hk : ∀ x ∈ l, ∀ y ∈ l, k x = k y → f x = f y)
      (hz : pack k l = 0) : parity f l = false := by
    suffices ∀ n : ℕ, ∀ s : List α, s.length ≤ n → (∀ x ∈ s, x ∈ l) →
        pack k s = 0 → parity f s = false from
      this l.length l le_rfl (fun _ h => h) hz
    intro n
    induction n with
    | zero =>
      intro s h _ _
      cases s <;> simp_all [parity]
    | succ n ih =>
      intro s hs hl he
      cases s with
      | nil => rfl
      | cons x t =>
        have hb := congrArg (fun m : ℕ => m.testBit (k x)) he
        rw [packed_bit, Nat.zero_testBit] at hb
        change (decide (k x = k x) ^^ parity (fun y => decide (k y = k x)) t) = false at hb
        rw [xor_cancel, decide_eq_true_eq.mpr rfl] at hb
        obtain ⟨y,hy,ey⟩ := nz_member _ t hb.symm
        have ef := hk y (hl y (List.mem_cons_of_mem x hy)) x
          (hl x List.mem_cons_self) (of_decide_eq_true ey)
        obtain ⟨u,v,rfl⟩ := List.append_of_mem hy
        have hsub : ∀ z ∈ u ++ v, z ∈ l := by
          intro z hz'
          apply hl z
          simp only [List.mem_append, List.mem_cons] at hz' ⊢
          tauto
        have hlen : (u ++ v).length ≤ n := by
          simp only [List.length_cons, List.length_append] at hs ⊢
          omega
        change (1 <<< k x) ^^^ pack k (u ++ y :: v) = 0 at he
        rw [packed_append] at he
        change (1 <<< k x) ^^^ (pack k u ^^^ ((1 <<< k y) ^^^ pack k v)) = 0 at he
        rw [of_decide_eq_true ey, ← Nat.xor_assoc (pack k u), Nat.xor_comm (pack k u) (1 <<< k x),
          Nat.xor_assoc (1 <<< k x) (pack k u), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at he
        have hg := ih (u ++ v) hlen hsub ((packed_append k u v).trans he)
        rw [parity_append] at hg
        change (f x ^^ parity f (u ++ y :: v)) = false
        rw [parity_append]
        change (f x ^^ (parity f u ^^ (f y ^^ parity f v))) = false
        rw [ef, Bool.xor_left_comm, ← Bool.xor_assoc (f x), Bool.xor_self, Bool.false_xor, hg]

  have index_bound (p : Cell) (h : safe p = true) : index p < 4096 := by
    simp only [safe, inside, decide_eq_true_eq] at h
    unfold index
    omega

  have index_inj (p q : Cell) (hp : safe p = true) (hq : safe q = true)
      (h : index p = index q) : p = q := by
    simp only [safe, inside, decide_eq_true_eq] at hp hq
    unfold index at h
    exact Prod.ext (by omega) (by omega)

  have slot_bound (x : Cell) (hx : axis x = true) : slot x < 5 := by
    simp only [axis, decide_eq_true_eq] at hx
    unfold slot
    split <;> omega

  have slot_inj (x y : Cell) (hx : axis x = true) (hy : axis y = true)
      (h : slot x = slot y) : x = y := by
    simp only [axis, decide_eq_true_eq] at hx hy
    unfold slot at h
    split at h <;> split at h <;> exact Prod.ext (by omega) (by omega)

  have stamp_inj (x y : K) (hx : admissible x = true) (hy : admissible y = true)
      (h : stamp x = stamp y) : x = y := by
    simp only [admissible, Bool.and_eq_true] at hx hy
    have a := index_bound _ hx.1.1
    have b := index_bound _ hy.1.1
    have u := slot_bound _ hx.1.2
    have v := slot_bound _ hy.1.2
    unfold stamp at h
    exact Prod.ext (index_inj _ _ hx.1.1 hy.1.1 (by omega))
      (Prod.ext (slot_inj _ _ hx.1.2 hy.1.2 (by omega)) (slot_inj _ _ hx.2 hy.2 (by omega)))

  have fan_plus (x y : ℤ) (q : Cell) :
      (fan (x,y) q ^^ fan (x+1,y-1) q) =
        decide (x ≤ q.1 ∧ q.2-y = q.1-x) := by
    rw [Bool.eq_iff_iff]
    simp only [fan, Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    omega

  have fan_minus (x y : ℤ) (q : Cell) :
      (fan (x,y) q ^^ fan (x+1,y+1) q) =
        decide (x ≤ q.1 ∧ q.2-y = -(q.1-x)) := by
    rw [Bool.eq_iff_iff]
    simp only [fan, Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    omega

  have fan_dot (x y : ℤ) (q : Cell) :
      (fan (x,y) q ^^ (fan (x+1,y-1) q ^^ (fan (x+1,y+1) q ^^ fan (x+2,y) q))) =
        decide ((x,y) = q) := by
    rw [← Bool.xor_assoc, fan_plus,
      show (x+2,y) = (x+1+1,y+1-1) from Prod.ext (by dsimp; omega) (by dsimp; omega),
      fan_plus]
    rw [Bool.eq_iff_iff]
    simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq,
      Prod.ext_iff]
    omega

  have shift_bump (a b : ℕ) (p : K) (x y : ℤ) :
      locate a b (bump p x y) = ((locate a b p).1+x,(locate a b p).2+y) := by
    exact Prod.ext (by simp only [locate,bump]; ring) (by simp only [locate,bump]; ring)

  have tips_eq (a b : ℕ) (m : ℤ × K) (q : Cell) :
      parity (fun p => fan (locate a b p) q) (tips m) = ink m.1 (locate a b m.2) q := by
    unfold tips ink
    by_cases h : m.1 = 0
    · simp only [h, if_true, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false,
        shift_bump, ← sub_eq_add_neg, add_zero]
      exact fan_dot _ _ _
    · by_cases j : m.1 = 1
      · simp only [j, one_ne_zero, if_true, if_false, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false,
          shift_bump, ← sub_eq_add_neg, one_mul]
        exact fan_plus _ _ _
      · simp only [h, j, if_false, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false,
          shift_bump, neg_one_mul]
        exact fan_minus _ _ _

  have expand_tips (a b : ℕ) (B : Patch) (q : Cell) :
      image a b B q = parity (fun p => fan (locate a b p) q) (B.flatMap tips) := by
    induction B with
    | nil => rfl
    | cons m B ih =>
      rw [List.flatMap_cons, parity_append, tips_eq, ← ih]
      rfl

  have no_ink (a b : ℕ) (B : Patch) (q : Cell) (h : signature B = true) :
      image a b B q = false := by
    simp only [signature, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rw [expand_tips]
    apply zero_code _ _ _ _ h.2
    intro x hx y hy e
    rw [stamp_inj _ _ (h.1 x hx) (h.1 y hy) e]

  have image_append (a b : ℕ) (B C : Patch) (q : Cell) :
      image a b (B ++ C) q = (image a b B q ^^ image a b C q) :=
    parity_append (fun m : ℤ × K => ink m.1 (locate a b m.2) q) B C

  let Box := Cell × Cell

  -- Each walker has its own union of reference rectangles. Test linear inequalities
  -- on the extrema of a rectangle and both velocity coefficients. This suffices for
  -- all nonnegative a,b, including cases where a ray meets the window.
  let spanApart (l h u v : ℤ) : Bool :=
    decide ((0 < l ∧ 0 ≤ u ∧ 0 ≤ v) ∨ (h < 0 ∧ u ≤ 0 ∧ v ≤ 0))

  let apartBoxes (d e : Drift) (R S : Box) : Bool :=
    spanApart (R.1.1-S.2.1) (R.2.1-S.1.1) (d.1.1-e.1.1) (d.2.1-e.2.1) ||
    spanApart (R.1.2-S.2.2) (R.2.2-S.1.2) (d.1.2-e.1.2) (d.2.2-e.2.2)

  let stable (d : Drift) (R : Box) (m : ℤ × K) : Bool :=
    let p := m.2
    let x := R.1.1-p.1.1
    let X := R.2.1-p.1.1
    let y := R.1.2-p.1.2
    let Y := R.2.2-p.1.2
    let u := d.1.1-p.2.1.1
    let v := d.2.1-p.2.2.1
    let w := d.1.2-p.2.1.2
    let z := d.2.2-p.2.2.2
    if d = p.2 then true
    else if m.1 = 0 then spanApart x X u v || spanApart y Y w z
    else
      let j : ℤ := if m.1 = 1 then 1 else -1
      let l := if m.1 = 1 then y-X else y+x
      let h := if m.1 = 1 then Y-x else Y+X
      decide (X < 0 ∧ u ≤ 0 ∧ v ≤ 0) || spanApart l h (w-j*u) (z-j*v) ||
        decide (w = j*u ∧ z = j*v ∧ 0 ≤ x ∧ 0 ≤ u ∧ 0 ≤ v)

  let guarded (B : Patch) (d : Drift) (U : Zones) : Bool :=
    U.all fun R => safe R.1 && safe R.2 && B.all (stable d R)

  let separate (d e : Drift) (U V : Zones) : Bool :=
    decide (d = e) || U.all fun R => V.all (apartBoxes d e R)

  let velocity (U : Zones) (d e : Drift) (q : Cell) : Drift :=
    if allowed U q then d else e

  let lin (a b : ℕ) (x u v : ℤ) := x + (a : ℤ)*u + (b : ℤ)*v

  have lin_lower (a b : ℕ) (x u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      x ≤ lin a b x u v := by
    unfold lin
    have s := mul_nonneg (Int.natCast_nonneg a) hu
    have t := mul_nonneg (Int.natCast_nonneg b) hv
    omega

  have lin_upper (a b : ℕ) (x u v : ℤ) (hu : u ≤ 0) (hv : v ≤ 0) :
      lin a b x u v ≤ x := by
    unfold lin
    have s := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) hu
    have t := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b) hv
    omega

  have span_avoids (a b : ℕ) (x : ℤ) {l h u v : ℤ}
      (hl : l ≤ x) (hh : x ≤ h) (ho : spanApart l h u v = true) :
      lin a b x u v ≠ 0 ∧ x ≠ 0 := by
    simp only [spanApart, decide_eq_true_eq] at ho
    rcases ho with ⟨hp,hu,hv⟩ | ⟨hp,hu,hv⟩
    · have := lin_lower a b x u v hu hv
      omega
    · have := lin_upper a b x u v hu hv
      omega

  have xdifference (a b : ℕ) (p q : K) :
      (locate a b q).1 - (locate a b p).1 =
      lin a b (q.1.1-p.1.1) (q.2.1.1-p.2.1.1) (q.2.2.1-p.2.2.1) := by
    simp only [locate,lin]
    ring

  have ydifference (a b : ℕ) (p q : K) :
      (locate a b q).2 - (locate a b p).2 =
      lin a b (q.1.2-p.1.2) (q.2.1.2-p.2.1.2) (q.2.2.2-p.2.2.2) := by
    simp only [locate,lin]
    ring

  have separated_cells (a b : ℕ) {d e : Drift} {R S : Box} {p q : Cell}
      (hr : inside p R = true) (hs : inside q S = true) (h : apartBoxes d e R S = true) :
      locate a b (p,d) ≠ locate a b (q,e) := by
    simp only [inside, decide_eq_true_eq] at hr hs
    simp only [apartBoxes, Bool.or_eq_true] at h
    intro he
    rcases h with h|h
    · have j := span_avoids a b (p.1-q.1) (by omega) (by omega) h
      have e1 := xdifference a b (q,e) (p,d)
      rw [he, sub_self] at e1
      exact j.1 e1.symm
    · have j := span_avoids a b (p.2-q.2) (by omega) (by omega) h
      have e1 := ydifference a b (q,e) (p,d)
      rw [he, sub_self] at e1
      exact j.1 e1.symm

  have lin_det (a b : ℕ) (x y u v w z j : ℤ) :
      lin a b y w z - j * lin a b x u v =
      lin a b (y-j*x) (w-j*u) (z-j*v) := by
    unfold lin
    ring

  have ray_constant (a b : ℕ) (x y u v w z j l h x₀ x₁ : ℤ)
      (hl : l ≤ y-j*x) (hh : y-j*x ≤ h)
      (hx : x₀ ≤ x) (hX : x ≤ x₁)
      (ok : (x₁ < 0 ∧ u ≤ 0 ∧ v ≤ 0) ∨ spanApart l h (w-j*u) (z-j*v) = true ∨
        (w = j*u ∧ z = j*v ∧ 0 ≤ x₀ ∧ 0 ≤ u ∧ 0 ≤ v)) :
      (0 ≤ lin a b x u v ∧ lin a b y w z = j * lin a b x u v) ↔
      (0 ≤ x ∧ y = j*x) := by
    have le := lin_det a b x y u v w z j
    rcases ok with ⟨hn,hu,hv⟩ | ha | ⟨hw,hz,hp,hu,hv⟩
    · have := lin_upper a b x u v hu hv
      omega
    · have := span_avoids a b _ hl hh ha
      omega
    · have := lin_lower a b x u v hu hv
      rw [hw,hz,sub_self,sub_self] at le
      simp only [lin, mul_zero, add_zero] at le
      rw [hw,hz]
      unfold lin at *
      omega

  have same_drift (a b : ℕ) (s : ℤ) (p q : Cell) (d : Drift) :
      ink s (locate a b (p,d)) (locate a b (q,d)) = ink s p q := by
    unfold ink
    by_cases h : s = 0
    · rw [if_pos h, if_pos h, decide_eq_decide]
      simp only [Prod.ext_iff, locate]
      omega
    · rw [if_neg h,if_neg h,decide_eq_decide]
      rw [xdifference a b (p,d) (q,d), ydifference a b (p,d) (q,d)]
      simp only [lin, sub_self, mul_zero, add_zero, locate]
      exact and_congr (by omega) Iff.rfl

  have stable_cell (a b : ℕ) (q : Cell) (d : Drift) (R : Box) (m : ℤ × K)
      (hq : inside q R = true) (hs : stable d R m = true) :
      ink m.1 (locate a b m.2) (locate a b (q,d)) = ink m.1 m.2.1 q := by
    simp only [inside, decide_eq_true_eq] at hq
    by_cases hd : d = m.2.2
    · subst d
      exact same_drift a b m.1 m.2.1 q m.2.2
    simp only [stable, if_neg hd] at hs
    unfold ink
    by_cases h : m.1 = 0
    · simp only [if_pos h, Bool.or_eq_true] at hs
      rw [if_pos h,if_pos h,decide_eq_decide, Prod.ext_iff, Prod.ext_iff]
      rcases hs with hs|hs
      · have j := span_avoids a b (q.1-m.2.1.1) (by omega) (by omega) hs
        have g := xdifference a b m.2 (q,d)
        dsimp only at g
        omega
      · have j := span_avoids a b (q.2-m.2.1.2) (by omega) (by omega) hs
        have g := ydifference a b m.2 (q,d)
        dsimp only at g
        omega
    · simp only [if_neg h, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hs
      rw [if_neg h,if_neg h,decide_eq_decide]
      rw [← sub_nonneg, ← sub_nonneg (a := q.1) (b := m.2.1.1),
          xdifference a b m.2 (q,d), ydifference a b m.2 (q,d)]
      dsimp only
      exact ray_constant a b _ _ _ _ _ _ _ _ _ _ _
        (by split <;> simp only [one_mul,neg_one_mul] <;> omega)
        (by split <;> simp only [one_mul,neg_one_mul] <;> omega)
        (by omega) (by omega) hs

  have allowed_safe {B : Patch} {d : Drift} {U : Zones} {p : Cell}
      (h : guarded B d U = true) (hp : allowed U p = true) : safe p = true := by
    simp only [guarded, List.all_eq_true, Bool.and_eq_true] at h
    obtain ⟨R,hr,hi⟩ := List.any_eq_true.mp hp
    have hz := (h R hr).1
    simp only [safe, inside, decide_eq_true_eq] at hi hz ⊢
    omega

  have image_stable (a b : ℕ) {B : Patch} {d : Drift} {U : Zones} {p : Cell}
      (h : guarded B d U = true) (hp : allowed U p = true) :
      image a b B (locate a b (p,d)) = image 0 0 B p := by
    simp only [guarded, List.all_eq_true, Bool.and_eq_true] at h
    obtain ⟨R,hr,hi⟩ := List.any_eq_true.mp hp
    have hu := (h R hr).2
    clear h
    induction B with
    | nil => rfl
    | cons m B ih =>
      have s := stable_cell a b p d R m hi (hu m List.mem_cons_self)
      have t := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      change (ink m.1 (locate a b m.2) (locate a b (p,d)) ^^ image a b B (locate a b (p,d))) =
        (ink m.1 (locate 0 0 m.2) p ^^ image 0 0 B p)
      rw [s, t]
      simp [locate]

  have apart_or_equal (a b : ℕ) {U V : Zones} {d e : Drift} {p q : Cell}
      (h : separate d e U V = true) (hp : allowed U p = true) (hq : allowed V q = true)
      (he : locate a b (p,d) = locate a b (q,e)) : d = e := by
    simp only [separate, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h|h
    · exact h
    obtain ⟨R,hr,ir⟩ := List.any_eq_true.mp hp
    obtain ⟨S,hs,is'⟩ := List.any_eq_true.mp hq
    exact (separated_cells a b ir is' (h R hr S hs) he).elim

  have v_left {U : Zones} {d e : Drift} {p : Cell} (hp : allowed U p = true) :
      velocity U d e p = d := by simp [velocity,hp]

  have v_right {U V : Zones} {d e : Drift} {q : Cell}
      (h : separate d e U V = true) (hq : allowed V q = true) : velocity U d e q = e := by
    unfold velocity
    split
    · rename_i hp
      apply apart_or_equal 0 0 h hp hq
      simp [locate]
    · rfl

  let active (U V : Zones) (p : Cell) : Bool := allowed U p || allowed V p

  have loc_inj (a b : ℕ) (p q : Cell) (d : Drift)
      (h : locate a b (p,d) = locate a b (q,d)) : p = q := by
    simp only [locate, Prod.ext_iff] at h
    exact Prod.ext (by omega) (by omega)

  have active_inj (a b : ℕ) {U V : Zones} {d e : Drift} {p q : Cell}
      (hs : separate d e U V = true) (hp : active U V p = true) (hq : active U V q = true) :
      locate a b (p,velocity U d e p) = locate a b (q,velocity U d e q) ↔ p = q := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simp only [active, Bool.or_eq_true] at hp hq
    rcases hp with hp|hp <;> rcases hq with hq|hq
    · rw [v_left hp, v_left hq] at h
      exact loc_inj a b p q d h
    · rw [v_left hp, v_right hs hq] at h
      rw [apart_or_equal a b hs hp hq h] at h
      exact loc_inj a b p q e h
    · rw [v_right hs hp, v_left hq] at h
      rw [apart_or_equal a b hs hq hp h.symm] at h
      exact loc_inj a b p q e h
    · rw [v_right hs hp, v_right hs hq] at h
      exact loc_inj a b p q e h

  have active_safe {B : Patch} {U V : Zones} {d e : Drift} {p : Cell}
      (hu : guarded B d U = true) (hv : guarded B e V = true)
      (hp : active U V p = true) : safe p = true := by
    rcases Bool.or_eq_true _ _ |>.mp hp with h|h
    · exact allowed_safe hu h
    · exact allowed_safe hv h

  have active_read (a b : ℕ) {B : Patch} {U V : Zones} {d e : Drift} {p : Cell}
      (hu : guarded B d U = true) (hv : guarded B e V = true)
      (hs : separate d e U V = true) (hp : active U V p = true) :
      image a b B (locate a b (p,velocity U d e p)) = image 0 0 B p := by
    simp only [active, Bool.or_eq_true] at hp
    rcases hp with h|h
    · rw [v_left h]
      exact image_stable a b hu h
    · rw [v_right hs h]
      exact image_stable a b hv h

  let showsBoard (a b : ℕ) (B : Patch) (black : Finset Cell) : Prop :=
    ∀ p : Cell, decide (p ∈ black) = image a b B p

  let transport (a b : ℕ) (d : Drift) (w : Ant) : Ant :=
    ⟨locate a b (w.position,d),w.direction⟩

  let plain (w : Walker) : Ant := ⟨w.1.1,w.2⟩

  let represents (a b : ℕ) (M : Movie) (s : Configuration) : Prop :=
    showsBoard a b M.1 s.black ∧
    s.first = transport a b M.2.1.1.2 (plain M.2.1) ∧
    s.second = transport a b M.2.2.1.2 (plain M.2.2)

  let still (_ : Cell) : Drift := ((0,0),(0,0))

  have flat_eq (B : Patch) (p : Cell) :
      image 0 0 (flat B) p = image 0 0 B p := by
    induction B with
    | nil => rfl
    | cons m B ih =>
      change (ink m.1 (locate 0 0 (m.2.1,(0,0),(0,0))) p ^^ image 0 0 (flat B) p) =
        (ink m.1 (locate 0 0 m.2) p ^^ image 0 0 B p)
      rw [ih]
      simp [locate]

  have pins_apply (a b : ℕ) (dr : Cell → Drift) (l : List Cell) (q : Cell) :
      image a b (pins dr l) q =
       parity (fun x => decide (locate a b (x,dr x) = q)) l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      change (decide (locate a b (x,dr x) = q) ^^ image a b (pins dr l) q) =
        (decide (locate a b (x,dr x) = q) ^^ parity (fun y => decide (locate a b (y,dr y) = q)) l)
      rw [ih]

  have parity_congr {α : Type} (f g : α → Bool) (l : List α)
      (h : ∀ x ∈ l, f x = g x) : parity f l = parity g l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      change (f x ^^ parity f l) = (g x ^^ parity g l)
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

  have seed_correct (B : Patch) (seed : List Cell)
      (h : signature (flat B ++ pins still seed) = true) (hs : seed.all safe = true)
      (p : Cell) (hp : safe p = true) :
      image 0 0 B p = (pack index seed).testBit (index p) := by
    have he := no_ink 0 0 _ p h
    rw [image_append, flat_eq, xor_cancel, pins_apply] at he
    rw [he, packed_bit]
    apply parity_congr
    intro x hx
    rw [decide_eq_decide]
    simp only [locate, Nat.cast_zero, zero_mul, add_zero, Prod.mk.eta]
    exact ⟨fun e => congrArg index e, index_inj _ _ (List.all_eq_true.mp hs x hx) hp⟩

  have pins_read (a b : ℕ) {B : Patch} {U V : Zones} {d e : Drift} {q : Cell}
      (hu : guarded B d U = true) (hv : guarded B e V = true)
      (hs : separate d e U V = true) (hq : active U V q = true)
      (l : List Cell) (hl : l.all (active U V) = true) :
      image a b (pins (velocity U d e) l) (locate a b (q,velocity U d e q)) =
        (pack index l).testBit (index q) := by
    rw [pins_apply, packed_bit]
    apply parity_congr
    intro p hp
    have h := List.all_eq_true.mp hl _ hp
    rw [decide_eq_decide, active_inj a b hs h hq]
    exact ⟨fun j => congrArg index j, index_inj _ _ (active_safe hu hv h) (active_safe hu hv hq)⟩

  have packed_equal (a b : ℕ) (dr : Cell → Drift) (l r : List Cell)
      (hl : ∀ x ∈ l, safe x = true) (hr : ∀ x ∈ r, safe x = true)
      (he : pack index l = pack index r) (p : Cell) :
      image a b (pins dr l) p = image a b (pins dr r) p := by
    rw [pins_apply,pins_apply,← xor_cancel,← parity_append]
    have hk : ∀ x ∈ l ++ r, safe x = true := by
      intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hr x)
    apply zero_code index
    · intro x hx y hy h
      rw [index_inj _ _ (hk _ hx) (hk _ hy) h]
    · rw [packed_append, he, Nat.xor_self]

  have flip_read (B : Finset Cell) (p q : Cell) :
      decide (q ∈ toggle B p) = (decide (p = q) ^^ decide (q ∈ B)) := by
    by_cases h : p = q
    · subst q
      by_cases e : p ∈ B <;> simp [toggle,e]
    · have hx := Ne.symm h
      by_cases e : p ∈ B <;> simp [toggle,e,h,hx]

  have coupled (a b : ℕ) (d : Drift) (w : Ant) (B : Finset Cell) (bits : ℕ)
      (h : decide (locate a b (w.position,d) ∈ B) = bits.testBit (index w.position)) :
      moveAnt B (transport a b d w) = transport a b d (drive bits w) := by
    simp only [moveAnt, transport, drive]
    by_cases j : locate a b (w.position,d) ∈ B
    · erw [if_pos j, if_pos (h.symm.trans (decide_eq_true j))]
      congr 1
      exact Prod.ext (by simp only [locate]; ring) (by simp only [locate]; ring)
    · have he : ¬bits.testBit (index w.position) = true := by rw [← h,decide_eq_true_eq]; exact j
      erw [if_neg j, if_neg he]
      congr 1
      exact Prod.ext (by simp only [locate]; ring) (by simp only [locate]; ring)

  -- The list l is the history of flips in the moving windows. It is existential.
  -- Only the much smaller XOR of the visited cells has to be supplied to the checker.
  let synced (a b : ℕ) (U V : Zones) (d e : Drift) (B : Patch) (mask : ℕ)
      (s : Configuration) (g : Game) : Prop :=
    s.first = transport a b d g.2.1 ∧ s.second = transport a b e g.2.2 ∧
    ∃ l : List Cell, l.all (active U V) = true ∧ g.1 = pack index l ^^^ mask ∧
      showsBoard a b (pins (velocity U d e) l ++ B) s.black

  have synced_step (a b : ℕ) {U V : Zones} {d e : Drift} {B : Patch} {mask : ℕ}
      (hu : guarded B d U = true) (hv : guarded B e V = true)
      (hs : separate d e U V = true)
      (hz : ∀ q, safe q = true → image 0 0 B q = mask.testBit (index q))
      (s : Configuration) (g : Game)
      (hr : synced a b U V d e B mask s g)
      (hx : allowed U g.2.1.position = true) (hy : allowed V g.2.2.position = true) :
      synced a b U V d e B mask (step s) (next g) := by
    obtain ⟨hf,ht,l,hl,hg,hb⟩ := hr
    have hread : ∀ p, active U V p = true →
        decide (locate a b (p,velocity U d e p) ∈ s.black) = g.1.testBit (index p) := by
      intro p hp
      rw [hb, image_append, pins_read a b hu hv hs hp l hl, active_read a b hu hv hs hp,
        hz p (active_safe hu hv hp), hg, Nat.testBit_xor]
    have ax : active U V g.2.1.position = true := by simp [active,hx]
    have ay : active U V g.2.2.position = true := by simp [active,hy]
    have rx := hread _ ax
    have ry := hread _ ay
    rw [v_left hx] at rx
    rw [v_right hs hy] at ry
    refine ⟨?_,?_,g.2.1.position :: g.2.2.position :: l,?_,?_,?_⟩
    · change moveAnt s.black s.first = transport a b d (drive g.1 g.2.1)
      rw [hf]
      exact coupled a b d g.2.1 s.black g.1 rx
    · change moveAnt s.black s.second = transport a b e (drive g.1 g.2.2)
      rw [ht]
      exact coupled a b e g.2.2 s.black g.1 ry
    · simp [ax,ay,hl]
    · change bit g.2.1.position ^^^ (bit g.2.2.position ^^^ g.1) =
        bit g.2.1.position ^^^ (bit g.2.2.position ^^^ pack index l) ^^^ mask
      rw [hg, Nat.xor_assoc, Nat.xor_assoc]
    · intro p
      change decide (p ∈ toggle (toggle s.black s.first.position) s.second.position) =
        (decide (locate a b (g.2.1.position,velocity U d e g.2.1.position) = p) ^^
         (decide (locate a b (g.2.2.position,velocity U d e g.2.2.position) = p) ^^
          image a b (pins (velocity U d e) l ++ B) p))
      rw [flip_read, flip_read, hf, ht, hb, v_left hx, v_right hs hy, Bool.xor_left_comm]

  have trial_correct (a b : ℕ) {U V : Zones} {d e : Drift} {B : Patch} {mask : ℕ}
      (hu : guarded B d U = true) (hv : guarded B e V = true)
      (hs : separate d e U V = true)
      (hz : ∀ q, safe q = true → image 0 0 B q = mask.testBit (index q))
      (s : Configuration) (g : Game)
      (hr : synced a b U V d e B mask s g)
      (n : ℕ) (ok : (trial U V n g).1 = true) :
      synced a b U V d e B mask ((step^[n]) s) (trial U V n g).2 := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      change ((trial U V n g).1 && allowed U (trial U V n g).2.2.1.position &&
        allowed V (trial U V n g).2.2.2.position) = true at ok
      simp only [Bool.and_eq_true] at ok
      rw [Function.iterate_succ_apply']
      exact synced_step a b hu hv hs hz _ _ (ih ok.1.1) ok.1.2 ok.2

  -- A witness supplies two lists of rectangles, the reference seed and the net flips.
  -- The checker verifies the seed and the output with global fan identities. During
  -- the simulation a read needs only the two local windows, as proved above.
  let Witness := Zones × Zones × List Cell × List Cell

  let verify (M N : Movie) (n : ℕ) (W : Witness) : Bool :=
    let U := W.1
    let V := W.2.1
    let seed := W.2.2.1
    let delta := W.2.2.2
    let d := M.2.1.1.2
    let e := M.2.2.1.2
    let g : Game := (pack index seed,plain M.2.1,plain M.2.2)
    let r : Game := (pack index delta ^^^ pack index seed,plain N.2.1,plain N.2.2)
    guarded M.1 d U && guarded M.1 e V && separate d e U V &&
      seed.all safe && signature (flat M.1 ++ pins still seed) && delta.all safe &&
      signature ((pins (velocity U d e) delta ++ M.1) ++ N.1) &&
      decide (N.2.1.1.2 = d ∧ N.2.2.1.2 = e) && decide (trial U V n g = (true,r))

  have verify_sound (M N : Movie) (n : ℕ) (W : Witness)
      (check : verify M N n W = true) (a b : ℕ) (s : Configuration)
      (init : represents a b M s) : represents a b N ((step^[n]) s) := by
    rcases W with ⟨U,V,seed,delta⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hs⟩,hseed⟩,hbase⟩,hdelta⟩,hfinal⟩,hd,he⟩,ht⟩ := check
    let g : Game := (pack index seed,plain M.2.1,plain M.2.2)
    have hstart : synced a b U V M.2.1.1.2 M.2.2.1.2 M.1 (pack index seed) s g := by
      refine ⟨init.2.1,init.2.2,[],rfl,?_,init.1⟩
      exact (Nat.zero_xor _).symm
    have hz := seed_correct M.1 seed hbase hseed
    have ok : (trial U V n g).1 = true := congrArg Prod.fst ht
    have hn := trial_correct a b hu hv hs hz s g hstart n ok
    dsimp only [g] at hn
    rw [ht] at hn
    obtain ⟨hf,ht',l,hl,hg,hb⟩ := hn
    have hpack : pack index l = pack index delta := by
      change pack index delta ^^^ pack index seed = pack index l ^^^ pack index seed at hg
      have hj := congrArg (fun t : ℕ => t ^^^ pack index seed) hg
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hj
      exact hj.symm
    refine ⟨?_,by rw [hd]; exact hf,by rw [he]; exact ht'⟩
    intro p
    have h := no_ink a b _ p hfinal
    rw [image_append, xor_cancel, image_append] at h
    have hl' : ∀ x ∈ l, safe x = true :=
      fun x hx => active_safe hu hv (List.all_eq_true.mp hl x hx)
    rw [hb, image_append, packed_equal a b _ l delta hl' (List.all_eq_true.mp hdelta) hpack, h]

  -- A straight run exchanges one unit of b for one of a in twenty ticks. A corner
  -- uses b=0 and takes the next panel at (0,a). Only the fourth corner adds three.
  let remap (f : K → K) (M : Movie) : Movie :=
    (M.1.map (fun m => (m.1,f m.2)), (f M.2.1.1,M.2.1.2), (f M.2.2.1,M.2.2.2))

  let upA (p : K) : K := (locate 1 0 p,p.2)
  let upB (p : K) : K := (locate 0 1 p,p.2)
  let lastA (p : K) : K := (p.1,p.2.1,(0,0))
  let firstB (k : ℕ) (p : K) : K := (locate 0 k p,p.2.2,(0,0))
  let fixOrigin (p : K) : K := (p.1,(0,0),(0,0))

  let blank : Movie := ([],(((0,0),(0,0),(0,0)),(0,1)),(((1,4),(0,0),(0,0)),(0,1)))

  let reachable (M : Movie) (a b t : ℕ) : Prop :=
    represents a b M ((step^[t]) (initial (0,0) (1,4)))

  have remap_correct (f : K → K) (a b x y : ℕ) (M : Movie) (t : ℕ)
      (hf : ∀ p, locate a b (f p) = locate x y p) :
      reachable (remap f M) a b t ↔ reachable M x y t := by
    have hm : ∀ (B : Patch) (q : Cell),
        image a b (B.map fun m => (m.1,f m.2)) q = image x y B q := by
      intro B q
      induction B with
      | nil => rfl
      | cons m B ih =>
        change (ink m.1 (locate a b (f m.2)) q ^^
          image a b (B.map fun m => (m.1,f m.2)) q) =
          (ink m.1 (locate x y m.2) q ^^ image x y B q)
        rw [hf, ih]
    have ht : ∀ w : Walker, transport a b (f w.1).2 (plain (f w.1,w.2)) =
        transport x y w.1.2 (plain w) := by
      intro w
      change Ant.mk (locate a b (f w.1)) w.2 = Ant.mk (locate x y w.1) w.2
      rw [hf]
    simp only [reachable, represents, remap, showsBoard, hm, ht]

  have arrive (M N : Movie) (n : ℕ) (W : Witness)
      (hc : verify M N n W = true) (a b t : ℕ) (hr : reachable M a b t) :
      reachable N a b (n+t) := by
    unfold reachable
    rw [Function.iterate_add_apply]
    exact verify_sound M N n W hc a b _ hr

  have straight (M : Movie) (W : Witness)
      (hc : verify (remap upB M) (remap upA M) 20 W = true)
      (a b t : ℕ) (hr : reachable M a b t) : reachable M (a+b) 0 (20*b+t) := by
    induction b generalizing a t with
    | zero => simpa only [add_zero,mul_zero,zero_add] using hr
    | succ b ih =>
      have e := remap_correct upB a b a (b+1) M t (by
        intro p
        exact Prod.ext (by simp only [locate,upB,Nat.cast_add,Nat.cast_one,Nat.cast_zero]; ring)
          (by simp only [locate,upB,Nat.cast_add,Nat.cast_one,Nat.cast_zero]; ring))
      have j := remap_correct upA a b (a+1) b M (20+t) (by
        intro p
        exact Prod.ext (by simp only [locate,upA,Nat.cast_add,Nat.cast_one,Nat.cast_zero]; ring)
          (by simp only [locate,upA,Nat.cast_add,Nat.cast_one,Nat.cast_zero]; ring))
      rw [show a + b.succ = a + 1 + b by omega,show 20*b.succ + t = 20*b + (20+t) by omega]
      exact ih (a+1) (20+t) (j.mp (arrive _ _ 20 _ hc a b t (e.mpr hr)))

  have corner (M N : Movie) (n k : ℕ) (W : Witness)
      (hc : verify (remap lastA M) (remap (firstB k) N) n W = true)
      (a t : ℕ) (hr : reachable M a 0 t) : reachable N 0 (a+k) (n+t) := by
    have e := remap_correct lastA a 0 a 0 M t (by intro p; simp [lastA,locate])
    have j := remap_correct (firstB k) a 0 0 (a+k) N (n+t) (by
      intro p
      exact Prod.ext (by simp only [locate,firstB,Nat.cast_add,Nat.cast_zero]; ring)
        (by simp only [locate,firstB,Nat.cast_add,Nat.cast_zero]; ring))
    exact j.mp (arrive _ _ n _ hc a 0 t (e.mpr hr))

  have begin_walk (M : Movie) (W : Witness)
      (hc : verify blank (remap fixOrigin M) 548 W = true) : reachable M 0 0 548 := by
    have e := remap_correct fixOrigin 0 0 0 0 M 548 (by intro p; simp [fixOrigin,locate])
    have h : reachable blank 0 0 0 := by
      refine ⟨?_,?_,?_⟩
      · intro p
        change decide (p ∈ (∅ : Finset Cell)) = false
        simp
      · rfl
      · rfl
    exact e.mp (arrive _ _ 548 _ hc 0 0 0 h)

  -- The four panels. Each marker gives its tag, base, a velocity and b velocity.
  let panel0 : Movie := ([(0,((0,-1),(0,0),(0,0))),
      (0,((1,-1),(0,0),(0,0))),
      (0,((1,0),(0,0),(0,0))),
      (0,((0,2),(0,0),(0,0))),
      (0,((1,1),(0,0),(0,0))),
      (0,((2,0),(0,0),(0,0))),
      (0,((-2,5),(0,0),(0,0))),
      (0,((0,3),(0,0),(0,0))),
      (0,((-2,6),(0,0),(0,0))),
      (0,((-1,5),(0,0),(0,0))),
      (0,((2,2),(0,0),(0,0))),
      (0,((3,1),(0,0),(0,0))),
      (0,((-1,6),(0,0),(0,0))),
      (0,((2,3),(0,0),(0,0))),
      (0,((2,4),(0,0),(0,0))),
      (0,((3,4),(0,0),(0,0))),
      (-1,((3,-14),(0,-2),(0,-2))),
      (1,((3,-13),(0,-2),(0,-2))),
      (0,((0,14),(0,2),(0,2))),
      (0,((1,14),(0,2),(0,2))),
      (-1,((2,14),(0,2),(0,2))),
      (1,((0,15),(0,2),(0,2))),
      (0,((11,-1),(2,0),(2,0))),
      (0,((11,0),(2,0),(2,0))),
      (0,((9,3),(2,0),(2,0))),
      (0,((10,2),(2,0),(2,0))),
      (0,((11,1),(2,0),(2,0))),
      (0,((9,4),(2,0),(2,0))),
      (0,((10,5),(2,0),(2,0))),
      (-1,((11,5),(2,0),(2,0))),
      (1,((12,-1),(2,0),(2,0))),
      (0,((-9,-1),(-2,0),(-2,0))),
      (0,((-8,0),(-2,0),(-2,0))),
      (0,((-7,1),(-2,0),(-2,0))),
      (0,((-6,2),(-2,0),(-2,0))),
      (0,((-5,3),(-2,0),(-2,0))),
      (0,((-6,5),(-2,0),(-2,0))),
      (0,((-5,4),(-2,0),(-2,0))),
      (-1,((-9,-2),(-2,0),(-2,0))),
      (1,((-6,6),(-2,0),(-2,0))),
      (0,((9,-5),(2,0),(0,-2))),
      (0,((10,-5),(2,0),(0,-2))),
      (0,((10,-4),(2,0),(0,-2))),
      (0,((11,-4),(2,0),(0,-2))),
      (1,((9,-4),(2,0),(0,-2))),
      (1,((12,-4),(2,0),(0,-2))),
      (0,((-2,12),(-2,0),(0,2))),
      (0,((-1,12),(-2,0),(0,2))),
      (0,((-1,13),(-2,0),(0,2))),
      (0,((0,13),(-2,0),(0,2))),
      (1,((-2,13),(-2,0),(0,2))),
      (1,((1,13),(-2,0),(0,2)))],(((10,-4),(2,0),(0,-2)),(0,1)),(((-1,12),(-2,0),(0,2)),(0,-1)))

  let panel1 : Movie := ([(0,((0,-1),(0,0),(0,0))),
      (0,((1,-1),(0,0),(0,0))),
      (0,((1,0),(0,0),(0,0))),
      (0,((0,2),(0,0),(0,0))),
      (0,((1,1),(0,0),(0,0))),
      (0,((2,0),(0,0),(0,0))),
      (0,((-2,5),(0,0),(0,0))),
      (0,((0,3),(0,0),(0,0))),
      (0,((-2,6),(0,0),(0,0))),
      (0,((-1,5),(0,0),(0,0))),
      (0,((2,2),(0,0),(0,0))),
      (0,((3,1),(0,0),(0,0))),
      (0,((-1,6),(0,0),(0,0))),
      (0,((2,3),(0,0),(0,0))),
      (0,((2,4),(0,0),(0,0))),
      (0,((3,4),(0,0),(0,0))),
      (-1,((3,-14),(0,-2),(0,-2))),
      (1,((3,-13),(0,-2),(0,-2))),
      (0,((0,14),(0,2),(0,2))),
      (0,((1,14),(0,2),(0,2))),
      (-1,((2,14),(0,2),(0,2))),
      (1,((0,15),(0,2),(0,2))),
      (0,((14,-1),(2,0),(2,0))),
      (0,((14,0),(2,0),(2,0))),
      (0,((12,3),(2,0),(2,0))),
      (0,((13,2),(2,0),(2,0))),
      (0,((14,1),(2,0),(2,0))),
      (0,((12,4),(2,0),(2,0))),
      (0,((13,5),(2,0),(2,0))),
      (-1,((14,5),(2,0),(2,0))),
      (1,((15,-1),(2,0),(2,0))),
      (0,((-12,-1),(-2,0),(-2,0))),
      (0,((-11,0),(-2,0),(-2,0))),
      (0,((-10,1),(-2,0),(-2,0))),
      (0,((-9,2),(-2,0),(-2,0))),
      (0,((-8,3),(-2,0),(-2,0))),
      (0,((-9,5),(-2,0),(-2,0))),
      (0,((-8,4),(-2,0),(-2,0))),
      (-1,((-12,-2),(-2,0),(-2,0))),
      (1,((-9,6),(-2,0),(-2,0))),
      (0,((6,12),(0,2),(2,0))),
      (0,((7,11),(0,2),(2,0))),
      (-1,((6,10),(0,2),(2,0))),
      (-1,((7,12),(0,2),(2,0))),
      (0,((-10,-3),(0,-2),(-2,0))),
      (0,((-9,-4),(0,-2),(-2,0))),
      (-1,((-9,-5),(0,-2),(-2,0))),
      (-1,((-8,-3),(0,-2),(-2,0)))],(((7,11),(0,2),(2,0)),(0,1)),(((-10,-3),(0,-2),(-2,0)),(0,-1)))

  let panel2 : Movie := ([(0,((0,-1),(0,0),(0,0))),
      (0,((1,-1),(0,0),(0,0))),
      (0,((1,0),(0,0),(0,0))),
      (0,((0,2),(0,0),(0,0))),
      (0,((1,1),(0,0),(0,0))),
      (0,((2,0),(0,0),(0,0))),
      (0,((-2,5),(0,0),(0,0))),
      (0,((0,3),(0,0),(0,0))),
      (0,((-2,6),(0,0),(0,0))),
      (0,((-1,5),(0,0),(0,0))),
      (0,((2,2),(0,0),(0,0))),
      (0,((3,1),(0,0),(0,0))),
      (0,((-1,6),(0,0),(0,0))),
      (0,((2,3),(0,0),(0,0))),
      (0,((2,4),(0,0),(0,0))),
      (0,((3,4),(0,0),(0,0))),
      (-1,((3,-17),(0,-2),(0,-2))),
      (1,((3,-16),(0,-2),(0,-2))),
      (0,((0,17),(0,2),(0,2))),
      (0,((1,17),(0,2),(0,2))),
      (-1,((2,17),(0,2),(0,2))),
      (1,((0,18),(0,2),(0,2))),
      (0,((14,-1),(2,0),(2,0))),
      (0,((14,0),(2,0),(2,0))),
      (0,((12,3),(2,0),(2,0))),
      (0,((13,2),(2,0),(2,0))),
      (0,((14,1),(2,0),(2,0))),
      (0,((12,4),(2,0),(2,0))),
      (0,((13,5),(2,0),(2,0))),
      (-1,((14,5),(2,0),(2,0))),
      (1,((15,-1),(2,0),(2,0))),
      (0,((-12,-1),(-2,0),(-2,0))),
      (0,((-11,0),(-2,0),(-2,0))),
      (0,((-10,1),(-2,0),(-2,0))),
      (0,((-9,2),(-2,0),(-2,0))),
      (0,((-8,3),(-2,0),(-2,0))),
      (0,((-9,5),(-2,0),(-2,0))),
      (0,((-8,4),(-2,0),(-2,0))),
      (-1,((-12,-2),(-2,0),(-2,0))),
      (1,((-9,6),(-2,0),(-2,0))),
      (0,((-8,9),(-2,0),(0,2))),
      (1,((-8,10),(-2,0),(0,2))),
      (1,((-6,9),(-2,0),(0,2))),
      (0,((5,-13),(2,0),(0,-2))),
      (1,((4,-12),(2,0),(0,-2))),
      (1,((6,-13),(2,0),(0,-2)))],(((-7,9),(-2,0),(0,2)),(0,-1)),(((4,-13),(2,0),(0,-2)),(0,1)))

  let panel3 : Movie := ([(0,((0,-1),(0,0),(0,0))),
      (0,((1,-1),(0,0),(0,0))),
      (0,((1,0),(0,0),(0,0))),
      (0,((0,2),(0,0),(0,0))),
      (0,((1,1),(0,0),(0,0))),
      (0,((2,0),(0,0),(0,0))),
      (0,((-2,5),(0,0),(0,0))),
      (0,((0,3),(0,0),(0,0))),
      (0,((-2,6),(0,0),(0,0))),
      (0,((-1,5),(0,0),(0,0))),
      (0,((2,2),(0,0),(0,0))),
      (0,((3,1),(0,0),(0,0))),
      (0,((-1,6),(0,0),(0,0))),
      (0,((2,3),(0,0),(0,0))),
      (0,((2,4),(0,0),(0,0))),
      (0,((3,4),(0,0),(0,0))),
      (-1,((3,-17),(0,-2),(0,-2))),
      (1,((3,-16),(0,-2),(0,-2))),
      (0,((0,17),(0,2),(0,2))),
      (0,((1,17),(0,2),(0,2))),
      (-1,((2,17),(0,2),(0,2))),
      (1,((0,18),(0,2),(0,2))),
      (0,((17,-1),(2,0),(2,0))),
      (0,((17,0),(2,0),(2,0))),
      (0,((15,3),(2,0),(2,0))),
      (0,((16,2),(2,0),(2,0))),
      (0,((17,1),(2,0),(2,0))),
      (0,((15,4),(2,0),(2,0))),
      (0,((16,5),(2,0),(2,0))),
      (-1,((17,5),(2,0),(2,0))),
      (1,((18,-1),(2,0),(2,0))),
      (0,((-15,-1),(-2,0),(-2,0))),
      (0,((-14,0),(-2,0),(-2,0))),
      (0,((-13,1),(-2,0),(-2,0))),
      (0,((-12,2),(-2,0),(-2,0))),
      (0,((-11,3),(-2,0),(-2,0))),
      (0,((-12,5),(-2,0),(-2,0))),
      (0,((-11,4),(-2,0),(-2,0))),
      (-1,((-15,-2),(-2,0),(-2,0))),
      (1,((-12,6),(-2,0),(-2,0))),
      (0,((-5,-11),(0,-2),(-2,0))),
      (0,((-4,-12),(0,-2),(-2,0))),
      (0,((-5,-10),(0,-2),(-2,0))),
      (-1,((-4,-13),(0,-2),(-2,0))),
      (-1,((-4,-10),(0,-2),(-2,0))),
      (0,((14,6),(0,2),(2,0))),
      (0,((13,8),(0,2),(2,0))),
      (0,((14,7),(0,2),(2,0))),
      (-1,((14,5),(0,2),(2,0))),
      (-1,((14,8),(0,2),(2,0)))],(((-4,-10),(0,-2),(-2,0)),(0,1)),(((13,6),(0,2),(2,0)),(0,-1)))

  -- Witnesses for the prefix, four straight runs and four corners.
  let initialMoves : Witness := ([((-32,-32),(31,31))],[((-32,-32),(31,31))],[],[(-9,-2),(-9,-1),(-8,-3),
      (-8,0),(-7,-4),(-7,1),(-6,-5),(-6,2),(-6,5),(-6,6),(-5,-6),(-5,3),(-5,4),(-5,7),(-4,-7),(-4,8),(-3,-8),
      (-3,9),(-2,-9),(-2,5),(-2,6),(-2,10),(-2,12),(-2,13),(-1,-10),(-1,5),(-1,6),(-1,11),(-1,12),(-1,13),
      (-1,14),(0,-11),(0,-1),(0,2),(0,3),(0,12),(0,13),(0,14),(1,-12),(1,-1),(1,0),(1,1),(1,14),(2,-13),(2,0),
      (2,2),(2,3),(2,4),(2,14),(3,-13),(3,1),(3,4),(3,13),(4,-12),(4,12),(5,-11),(5,11),(6,-10),(6,10),(7,-9),
      (7,9),(8,-8),(8,8),(9,-7),(9,-5),(9,-4),(9,3),(9,4),(9,7),(10,-6),(10,-5),(10,-4),(10,-3),(10,2),(10,5),
      (10,6),(11,-5),(11,-4),(11,-2),(11,-1),(11,0),(11,1)])

  let road0 : Witness := ([((9,-7),(13,-4))],[((-4,12),(-2,14)),((-1,13),(0,15))],[(-11,-2),(-11,-1),(-10,-3),
      (-10,0),(-9,-4),(-9,1),(-8,-5),(-8,2),(-8,5),(-8,6),(-7,-6),(-7,3),(-7,4),(-7,7),(-6,-7),(-6,8),(-5,-8),
      (-5,9),(-4,-9),(-4,10),(-3,-10),(-3,11),(-2,-11),(-2,5),(-2,6),(-2,12),(-2,14),(-2,15),(-1,-12),(-1,5),
      (-1,6),(-1,13),(-1,14),(-1,15),(-1,16),(0,-13),(0,-1),(0,2),(0,3),(0,14),(0,15),(0,16),(1,-14),(1,-1),
      (1,0),(1,1),(1,16),(2,-15),(2,0),(2,2),(2,3),(2,4),(2,16),(3,-15),(3,1),(3,4),(3,15),(4,-14),(4,14),
      (5,-13),(5,13),(6,-12),(6,12),(7,-11),(7,11),(8,-10),(8,10),(9,-9),(9,-7),(9,-6),(9,9),(10,-8),(10,-7),
      (10,-6),(10,-5),(10,8),(11,-7),(11,-6),(11,-4),(11,3),(11,4),(11,7),(12,-3),(12,2),(12,5),(12,6),
      (13,-2),(13,-1),(13,0),(13,1)],[(-4,12),(-4,13),(-3,12),(-3,13),(-3,14),(-2,13),(-2,14),(-1,13),(-1,14),
      (-1,15),(0,14),(0,15),(9,-7),(9,-6),(10,-7),(10,-6),(10,-5),(11,-6),(11,-5),(12,-6),(12,-5),(12,-4),
      (13,-5),(13,-4)])

  let curve0 : Witness := ([((6,-5),(14,12))],[((-12,-4),(-5,10)),((-4,8),(-2,12)),((-1,11),(0,13))],[(-9,-2),
      (-9,-1),(-8,-3),(-8,0),(-7,-4),(-7,1),(-6,-5),(-6,2),(-6,5),(-6,6),(-5,-6),(-5,3),(-5,4),(-5,7),(-4,-7),
      (-4,8),(-3,-8),(-3,9),(-2,-9),(-2,5),(-2,6),(-2,10),(-2,12),(-2,13),(-1,-10),(-1,5),(-1,6),(-1,11),
      (-1,12),(-1,13),(-1,14),(0,-11),(0,-1),(0,2),(0,3),(0,12),(0,13),(0,14),(1,-12),(1,-1),(1,0),(1,1),
      (1,14),(2,-13),(2,0),(2,2),(2,3),(2,4),(2,14),(3,-13),(3,1),(3,4),(3,13),(4,-12),(4,12),(5,-11),(5,11),
      (6,-10),(6,10),(7,-9),(7,9),(8,-8),(8,8),(9,-7),(9,-5),(9,-4),(9,3),(9,4),(9,7),(10,-6),(10,-5),(10,-4),
      (10,-3),(10,2),(10,5),(10,6),(11,-5),(11,-4),(11,-2),(11,-1),(11,0),(11,1)],[(-12,-2),(-12,-1),(-11,-3),
      (-11,0),(-10,-4),(-10,-3),(-10,1),(-9,-4),(-9,-2),(-9,-1),(-9,2),(-9,5),(-9,6),(-8,0),(-8,3),(-8,4),
      (-8,7),(-7,1),(-7,8),(-6,2),(-6,5),(-6,6),(-6,9),(-5,3),(-5,4),(-5,7),(-5,10),(-4,8),(-4,11),(-3,9),
      (-3,12),(-2,10),(-2,12),(-1,11),(-1,12),(-1,13),(0,12),(0,13),(6,10),(6,12),(7,9),(7,11),(7,12),(8,8),
      (8,11),(9,-5),(9,-4),(9,3),(9,4),(9,7),(9,10),(10,-5),(10,-4),(10,-3),(10,2),(10,5),(10,6),(10,9),
      (11,-4),(11,-2),(11,-1),(11,0),(11,1),(11,8),(12,-4),(12,3),(12,4),(12,7),(13,-3),(13,2),(13,5),(13,6),
      (14,-2),(14,-1),(14,0),(14,1)])

  let road1 : Witness := ([((6,11),(9,14))],[((-12,-6),(-9,-3))],[(-14,-2),(-14,-1),(-13,-3),(-13,0),(-12,-4),
      (-12,-3),(-12,1),(-11,-4),(-11,2),(-11,5),(-11,6),(-10,-3),(-10,3),(-10,4),(-10,7),(-9,-4),(-9,8),
      (-8,-5),(-8,9),(-7,-6),(-7,10),(-6,-7),(-6,11),(-5,-8),(-5,12),(-4,-9),(-4,13),(-3,-10),(-3,14),
      (-2,-11),(-2,5),(-2,6),(-2,15),(-1,-12),(-1,5),(-1,6),(-1,16),(0,-13),(0,-1),(0,2),(0,3),(0,16),(1,-14),
      (1,-1),(1,0),(1,1),(1,16),(2,-15),(2,0),(2,2),(2,3),(2,4),(2,16),(3,-15),(3,1),(3,4),(3,15),(4,-14),
      (4,14),(5,-13),(5,13),(6,-12),(6,12),(7,-11),(7,11),(8,-10),(8,12),(9,-9),(9,11),(9,12),(10,-8),(10,11),
      (11,-7),(11,10),(12,-6),(12,9),(13,-5),(13,8),(14,-4),(14,3),(14,4),(14,7),(15,-3),(15,2),(15,5),(15,6),
      (16,-2),(16,-1),(16,0),(16,1)],[(-12,-3),(-11,-5),(-11,-4),(-10,-6),(-10,-5),(-10,-3),(-9,-6),(-9,-4),
      (6,12),(6,14),(7,11),(7,13),(7,14),(8,12),(8,13),(9,11)])

  let curve1 : Witness := ([((-8,9),(7,17))],[((-10,-16),(5,-3))],[(-12,-2),(-12,-1),(-11,-3),(-11,0),
      (-10,-4),(-10,-3),(-10,1),(-9,-4),(-9,2),(-9,5),(-9,6),(-8,-3),(-8,3),(-8,4),(-8,7),(-7,-4),(-7,8),
      (-6,-5),(-6,9),(-5,-6),(-5,10),(-4,-7),(-4,11),(-3,-8),(-3,12),(-2,-9),(-2,5),(-2,6),(-2,13),(-1,-10),
      (-1,5),(-1,6),(-1,14),(0,-11),(0,-1),(0,2),(0,3),(0,14),(1,-12),(1,-1),(1,0),(1,1),(1,14),(2,-13),(2,0),
      (2,2),(2,3),(2,4),(2,14),(3,-13),(3,1),(3,4),(3,13),(4,-12),(4,12),(5,-11),(5,11),(6,-10),(6,12),(7,-9),
      (7,11),(7,12),(8,-8),(8,11),(9,-7),(9,10),(10,-6),(10,9),(11,-5),(11,8),(12,-4),(12,3),(12,4),(12,7),
      (13,-3),(13,2),(13,5),(13,6),(14,-2),(14,-1),(14,0),(14,1)],[(-10,-3),(-9,-5),(-9,-4),(-8,-6),(-8,-3),
      (-8,9),(-8,10),(-7,-7),(-7,-4),(-7,11),(-6,-8),(-6,-5),(-6,9),(-6,12),(-5,-9),(-5,-6),(-5,10),(-5,13),
      (-4,-10),(-4,-7),(-4,11),(-4,14),(-3,-11),(-3,-8),(-3,12),(-3,15),(-2,-12),(-2,-9),(-2,13),(-2,16),
      (-1,-13),(-1,-10),(-1,14),(-1,17),(0,-14),(0,-11),(0,14),(0,17),(1,-15),(1,-12),(1,14),(1,17),(2,-16),
      (2,-13),(2,14),(2,17),(3,-16),(3,-13),(3,13),(3,16),(4,-15),(4,12),(4,15),(5,-14),(5,-13),(5,11),(5,14),
      (6,12),(6,13),(7,11)])

  let road2 : Witness := ([((-10,9),(-7,11))],[((4,-15),(7,-13))],[(-14,-2),(-14,-1),(-13,-3),(-13,0),
      (-12,-4),(-12,1),(-11,-5),(-11,2),(-11,5),(-11,6),(-10,-6),(-10,3),(-10,4),(-10,7),(-9,-7),(-9,8),
      (-8,-8),(-8,9),(-8,11),(-8,12),(-7,-9),(-7,10),(-7,13),(-6,-10),(-6,14),(-5,-11),(-5,15),(-4,-12),
      (-4,16),(-3,-13),(-3,17),(-2,-14),(-2,5),(-2,6),(-2,18),(-1,-15),(-1,5),(-1,6),(-1,19),(0,-16),(0,-1),
      (0,2),(0,3),(0,19),(1,-17),(1,-1),(1,0),(1,1),(1,19),(2,-18),(2,0),(2,2),(2,3),(2,4),(2,19),(3,-18),
      (3,1),(3,4),(3,18),(4,-17),(4,-14),(4,17),(5,-16),(5,-15),(5,-13),(5,16),(6,-12),(6,15),(7,-11),(7,14),
      (8,-10),(8,13),(9,-9),(9,12),(10,-8),(10,11),(11,-7),(11,10),(12,-6),(12,9),(13,-5),(13,8),(14,-4),
      (14,3),(14,4),(14,7),(15,-3),(15,2),(15,5),(15,6),(16,-2),(16,-1),(16,0),(16,1)],[(-10,9),(-10,10),
      (-9,11),(-8,9),(-8,11),(-7,10),(4,-14),(5,-15),(5,-13),(6,-15),(7,-14),(7,-13)])

  let curve2 : Witness := ([((-15,-12),(-4,9))],[((4,-13),(17,8))],[(-12,-2),(-12,-1),(-11,-3),(-11,0),
      (-10,-4),(-10,1),(-9,-5),(-9,2),(-9,5),(-9,6),(-8,-6),(-8,3),(-8,4),(-8,7),(-8,9),(-8,10),(-7,-7),
      (-7,8),(-7,11),(-6,-8),(-6,12),(-5,-9),(-5,13),(-4,-10),(-4,14),(-3,-11),(-3,15),(-2,-12),(-2,5),(-2,6),
      (-2,16),(-1,-13),(-1,5),(-1,6),(-1,17),(0,-14),(0,-1),(0,2),(0,3),(0,17),(1,-15),(1,-1),(1,0),(1,1),
      (1,17),(2,-16),(2,0),(2,2),(2,3),(2,4),(2,17),(3,-16),(3,1),(3,4),(3,16),(4,-15),(4,-12),(4,15),(5,-14),
      (5,-13),(5,-11),(5,14),(6,-10),(6,13),(7,-9),(7,12),(8,-8),(8,11),(9,-7),(9,10),(10,-6),(10,9),(11,-5),
      (11,8),(12,-4),(12,3),(12,4),(12,7),(13,-3),(13,2),(13,5),(13,6),(14,-2),(14,-1),(14,0),
      (14,1)],[(-15,-2),(-15,-1),(-14,-3),(-14,0),(-13,-4),(-13,1),(-12,-5),(-12,-2),(-12,-1),(-12,2),(-12,5),
      (-12,6),(-11,-6),(-11,-3),(-11,0),(-11,3),(-11,4),(-11,7),(-10,-7),(-10,-4),(-10,1),(-10,8),(-9,-8),
      (-9,-5),(-9,2),(-9,5),(-9,6),(-9,9),(-8,-9),(-8,-6),(-8,3),(-8,4),(-8,7),(-8,9),(-7,-10),(-7,-7),(-7,8),
      (-6,-11),(-6,-8),(-5,-12),(-5,-11),(-5,-10),(-5,-9),(-4,-12),(4,-12),(5,-13),(5,-11),(6,-13),(6,-10),
      (7,-12),(7,-9),(8,-11),(8,-8),(9,-10),(9,-7),(10,-9),(10,-6),(11,-8),(11,-5),(12,-7),(12,-4),(12,3),
      (12,4),(13,-6),(13,-3),(13,2),(13,5),(13,8),(14,-5),(14,-2),(14,-1),(14,0),(14,1),(14,6),(14,7),(14,8),
      (15,-4),(15,3),(15,4),(15,7),(16,-3),(16,2),(16,5),(16,6),(17,-2),(17,-1),(17,0),(17,1)])

  let road3 : Witness := ([((-7,-14),(-4,-10))],[((13,6),(16,10))],[(-17,-2),(-17,-1),(-16,-3),(-16,0),
      (-15,-4),(-15,1),(-14,-5),(-14,2),(-14,5),(-14,6),(-13,-6),(-13,3),(-13,4),(-13,7),(-12,-7),(-12,8),
      (-11,-8),(-11,9),(-10,-9),(-10,10),(-9,-10),(-9,11),(-8,-11),(-8,12),(-7,-12),(-7,-11),(-7,-10),(-7,13),
      (-6,-12),(-6,-10),(-6,14),(-5,-11),(-5,15),(-4,-12),(-4,16),(-3,-13),(-3,17),(-2,-14),(-2,5),(-2,6),
      (-2,18),(-1,-15),(-1,5),(-1,6),(-1,19),(0,-16),(0,-1),(0,2),(0,3),(0,19),(1,-17),(1,-1),(1,0),(1,1),
      (1,19),(2,-18),(2,0),(2,2),(2,3),(2,4),(2,19),(3,-18),(3,1),(3,4),(3,18),(4,-17),(4,17),(5,-16),(5,16),
      (6,-15),(6,15),(7,-14),(7,14),(8,-13),(8,13),(9,-12),(9,12),(10,-11),(10,11),(11,-10),(11,10),(12,-9),
      (12,9),(13,-8),(13,8),(14,-7),(14,7),(15,-6),(15,6),(15,8),(16,-5),(16,6),(16,7),(16,8),(17,-4),(17,3),
      (17,4),(17,7),(18,-3),(18,2),(18,5),(18,6),(19,-2),(19,-1),(19,0),(19,1)],[(-7,-11),(-7,-10),(-6,-13),
      (-6,-12),(-6,-10),(-5,-14),(-5,-13),(-5,-12),(-5,-11),(-4,-14),(13,10),(14,7),(14,8),(14,9),(14,10),
      (15,6),(15,8),(15,9),(16,6),(16,7)])

  let curve3 : Witness := ([((-5,-19),(11,-10))],[((-2,18),(-1,20)),((0,6),(14,20))],[(-15,-2),(-15,-1),
      (-14,-3),(-14,0),(-13,-4),(-13,1),(-12,-5),(-12,2),(-12,5),(-12,6),(-11,-6),(-11,3),(-11,4),(-11,7),
      (-10,-7),(-10,8),(-9,-8),(-9,9),(-8,-9),(-8,10),(-7,-10),(-7,11),(-6,-11),(-6,12),(-5,-12),(-5,-11),
      (-5,-10),(-5,13),(-4,-12),(-4,-10),(-4,14),(-3,-11),(-3,15),(-2,-12),(-2,5),(-2,6),(-2,16),(-1,-13),
      (-1,5),(-1,6),(-1,17),(0,-14),(0,-1),(0,2),(0,3),(0,17),(1,-15),(1,-1),(1,0),(1,1),(1,17),(2,-16),(2,0),
      (2,2),(2,3),(2,4),(2,17),(3,-16),(3,1),(3,4),(3,16),(4,-15),(4,15),(5,-14),(5,14),(6,-13),(6,13),
      (7,-12),(7,12),(8,-11),(8,11),(9,-10),(9,10),(10,-9),(10,9),(11,-8),(11,8),(12,-7),(12,7),(13,-6),
      (13,6),(13,8),(14,-5),(14,6),(14,7),(14,8),(15,-4),(15,3),(15,4),(15,7),(16,-3),(16,2),(16,5),(16,6),
      (17,-2),(17,-1),(17,0),(17,1)],[(-5,-11),(-5,-10),(-4,-13),(-4,-12),(-4,-10),(-3,-14),(-3,-11),(-2,-15),
      (-2,-12),(-2,18),(-2,19),(-1,-16),(-1,-13),(-1,18),(-1,19),(-1,20),(0,-17),(0,-14),(0,17),(0,18),(0,19),
      (0,20),(1,-18),(1,-15),(1,17),(1,20),(2,-19),(2,-16),(2,17),(2,20),(3,-19),(3,-16),(3,16),(3,19),
      (4,-18),(4,-15),(4,15),(4,18),(5,-17),(5,-14),(5,14),(5,17),(6,-16),(6,-13),(6,13),(6,16),(7,-15),
      (7,-12),(7,12),(7,15),(8,-14),(8,-11),(8,11),(8,14),(9,-13),(9,-11),(9,10),(9,13),(10,-12),(10,-11),
      (10,-10),(10,9),(10,12),(11,-11),(11,-10),(11,8),(11,11),(12,7),(12,10),(13,6),(13,8),(13,9),(14,6),
      (14,7)])

  have entry : verify blank (remap fixOrigin panel0) 548 initialMoves = true := by decide +kernel

  have walk0 : verify (remap upB panel0) (remap upA panel0) 20 road0 = true := by decide +kernel

  have turn0 : verify (remap lastA panel0) (remap (firstB 0) panel1) 158 curve0 = true := by decide +kernel

  have walk1 : verify (remap upB panel1) (remap upA panel1) 20 road1 = true := by decide +kernel

  have turn1 : verify (remap lastA panel1) (remap (firstB 0) panel2) 136 curve1 = true := by decide +kernel

  have walk2 : verify (remap upB panel2) (remap upA panel2) 20 road2 = true := by decide +kernel

  have turn2 : verify (remap lastA panel2) (remap (firstB 0) panel3) 202 curve2 = true := by decide +kernel

  have walk3 : verify (remap upB panel3) (remap upA panel3) 20 road3 = true := by decide +kernel

  have turn3 : verify (remap lastA panel3) (remap (firstB 3) panel0) 144 curve3 = true := by decide +kernel

  -- Assemble the nine checked transitions. One circuit with r straight runs per
  -- side takes 80r+640 ticks, and the next circuit has r+3 runs per side.
  have visits : ∀ j : ℕ, reachable panel0 0 (3*j) (120*j^2 + 520*j + 548) := by
    intro j
    induction j with
    | zero => exact begin_walk panel0 initialMoves entry
    | succ j ih =>
      have transit : ∀ r t : ℕ, reachable panel0 0 r t →
          reachable panel0 0 (r+3) (80*r+640+t) := by
        intro r t h
        have advance0 := corner panel0 panel1 158 0 curve0 turn0 _ _
          (straight panel0 road0 walk0 0 r _ h)
        simp only [zero_add,add_zero] at advance0
        have advance1 := corner panel1 panel2 136 0 curve1 turn1 _ _
          (straight panel1 road1 walk1 0 r _ advance0)
        simp only [zero_add,add_zero] at advance1
        have advance2 := corner panel2 panel3 202 0 curve2 turn2 _ _
          (straight panel2 road2 walk2 0 r _ advance1)
        simp only [zero_add,add_zero] at advance2
        have advance3 := corner panel3 panel0 144 3 curve3 turn3 _ _
          (straight panel3 road3 walk3 0 r _ advance2)
        simp only [zero_add] at advance3
        rw [show 80*r+640+t = 144+(20*r+(202+(20*r+(136+(20*r+(158+(20*r+t))))))) by omega]
        exact advance3
      rw [show 3*j.succ = 3*j+3 by omega,show 120*j.succ^2+520*j.succ+548 =
        80*(3*j)+640+(120*j^2+520*j+548) by rw [Nat.succ_eq_add_one]; ring]
      exact transit _ _ ih
  obtain ⟨_,hf,hs⟩ := visits k
  dsimp only
  rw [hf,hs]
  change Ant.mk (locate 0 (3*k) ((10,-4),(2,0),(0,-2))) (0,1) = _ ∧
    Ant.mk (locate 0 (3*k) ((-1,12),(-2,0),(0,2))) (0,-1) = _
  simp only [locate,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat,zero_mul,mul_zero,add_zero,
    Ant.mk.injEq, Prod.mk.injEq, and_true, true_and]
  constructor <;> ring

/- Returns, including the possible interchange of labels. -/
theorem conf_eq {s t : Configuration} (hb : s.black = t.black)
    (hf : s.first = t.first) (hs : s.second = t.second) : s = t := by
  cases s
  cases t
  simp_all

theorem toggle_flip (B : Finset Cell) (p q : Cell) :
    decide (q ∈ toggle B p) = (decide (p = q) ^^ decide (q ∈ B)) := by
  by_cases h : p = q
  · subst q
    by_cases e : p ∈ B <;> simp [toggle,e]
  · have hx := Ne.symm h
    by_cases e : p ∈ B <;> simp [toggle,e,h,hx]

theorem toggle_comm (B : Finset Cell) (p q : Cell) :
    toggle (toggle B p) q = toggle (toggle B q) p := by
  apply Finset.ext
  intro r
  rw [← decide_eq_decide, toggle_flip,toggle_flip,toggle_flip,toggle_flip,Bool.xor_left_comm]

theorem swap_iterate (t : ℕ) (s : Configuration) :
    step^[t] ⟨s.black,s.second,s.first⟩ =
    ⟨(step^[t] s).black,(step^[t] s).second,(step^[t] s).first⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact conf_eq (toggle_comm _ _ _) rfl rfl

theorem returns_form (p q : Cell) (t : ℕ) :
    Returns p q t ↔ step^[t] (initial p q) = initial p q ∨
      step^[t] (initial p q) = initial q p := by
  constructor
  · rintro ⟨hb,h⟩
    rcases h with ⟨hf,hs⟩|⟨hf,hs⟩
    · exact Or.inl (conf_eq hb hf hs)
    · exact Or.inr (conf_eq hb hf hs)
  · intro h
    unfold Returns
    dsimp only
    rcases h with h|h
    · rw [h]
      exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    · rw [h]
      exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem returns_swap {p q : Cell} {t : ℕ} (h : Returns p q t) : Returns q p t := by
  have e : step^[t] (initial q p) =
      ⟨(step^[t] (initial p q)).black,(step^[t] (initial p q)).second,
        (step^[t] (initial p q)).first⟩ := swap_iterate t (initial p q)
  rw [returns_form,e]
  rcases (returns_form p q t).mp h with h|h
  · rw [h]
    exact Or.inl rfl
  · rw [h]
    exact Or.inr rfl

theorem twice {p q : Cell} {t : ℕ} (h : Returns p q t) :
    step^[t+t] (initial p q) = initial p q := by
  rw [Function.iterate_add_apply]
  rcases (returns_form p q t).mp h with h|h
  · rw [h,h]
  · rw [h]
    have e := swap_iterate t (initial p q)
    rw [h] at e
    exact e

theorem periodic_extension {s : Configuration} {T : ℕ} (h : step^[T] s = s)
    (m t : ℕ) : step^[T*m+t] s = step^[t] s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show T*m.succ+t = T*m+t+T by rw [Nat.mul_succ]; omega,
      Function.iterate_add_apply, h, ih]

theorem diamond_escape {t : ℕ} (ht : 0 < t) : ¬ Returns (0,0) (1,4) t := by
  intro h
  let p := t + t
  have e := periodic_extension (twice h) (120*p+520) 548
  change step^[p*(120*p+520)+548] (initial (0,0) (1,4)) =
    step^[548] (initial (0,0) (1,4)) at e
  rw [show p*(120*p+520)+548 = 120*p^2+520*p+548 by ring] at e
  have d := (diamond p).1
  rw [e] at d
  have f : (step^[548] (initial (0,0) (1,4))).first =
      ⟨(10,-4-6*(↑(0:ℕ):ℤ)),(0,1)⟩ := (diamond 0).1
  have g := congrArg (fun a : Ant => a.position.2) (d.symm.trans f)
  dsimp only at g
  omega

/- Changing the origin and the order of the ants. -/
theorem translate_blank {p q u w : Cell} {t : ℕ} (v : Cell)
    (h : step^[t] (initial p q) = initial u w) :
    step^[t] (initial (p-v) (q-v)) = initial (u-v) (w-v) := by
  let shiftB (B : Finset Cell) := B.image (fun x => x-v)
  let shiftA (a : Ant) : Ant := ⟨a.position-v,a.direction⟩
  let shift (s : Configuration) : Configuration := ⟨shiftB s.black,shiftA s.first,shiftA s.second⟩
  have hit : ∀ (x : Cell) (B : Finset Cell), x-v ∈ shiftB B ↔ x ∈ B := by
    intro x B
    simp [shiftB, sub_left_inj]
  have tg : ∀ (x : Cell) (B : Finset Cell), shiftB (toggle B x) = toggle (shiftB B) (x-v) := by
    intro x B
    apply Finset.ext
    intro y
    obtain ⟨z,rfl⟩ : ∃ z, y = z-v := ⟨y+v,(add_sub_cancel_right y v).symm⟩
    rw [hit, ← decide_eq_decide, toggle_flip, toggle_flip,
      (decide_eq_decide.mpr (hit z B)), (decide_eq_decide.mpr sub_left_inj)]
  have mv : ∀ (B : Finset Cell) (a : Ant),
      shiftA (moveAnt B a) = moveAnt (shiftB B) (shiftA a) := by
    rintro B ⟨a,d⟩
    simp only [moveAnt,shiftA,hit]
    congr 1
    exact Prod.ext (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega)
  have comm : Function.Commute shift step := by
    intro s
    exact conf_eq ((tg _ _).trans (congrArg (fun B => toggle B (s.second.position-v)) (tg _ _)))
      (mv _ _) (mv _ _)
  have init : ∀ x y, shift (initial x y) = initial (x-v) (y-v) := by
    intro x y
    exact conf_eq (by simp [shift,shiftB,initial]) rfl rfl
  rw [← init,← init,← (comm.iterate_right t) (initial p q), h]

theorem translate_return {p q : Cell} {t : ℕ} (v : Cell) (h : Returns p q t) :
    Returns (p-v) (q-v) t := by
  rw [returns_form]
  rcases (returns_form p q t).mp h with h|h
  · exact Or.inl (translate_blank v h)
  · exact Or.inr (translate_blank v h)

theorem translate_least {p q : Cell} {T : ℕ}
    (h : IsLeast {t | 0 < t ∧ Returns p q t} T) :
    IsLeast {t | 0 < t ∧ Returns (0,0) (q.1-p.1,q.2-p.2) t} T := by
  constructor
  · have hh := translate_return p h.1.2
    rw [sub_self] at hh
    exact ⟨h.1.1,hh⟩
  · intro t ht
    have hh := translate_return (-p) ht.2
    change Returns ((0:Cell) - -p) (q - p - -p) t at hh
    rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, sub_add_cancel] at hh
    exact h.2 ⟨ht.1,hh⟩

theorem swap_least {p q : Cell} {T : ℕ}
    (h : IsLeast {t | 0 < t ∧ Returns p q t} T) :
    IsLeast {t | 0 < t ∧ Returns q p t} T :=
  ⟨⟨h.1.1,returns_swap h.1.2⟩,fun _ ht => h.2 ⟨ht.1,returns_swap ht.2⟩⟩

/- Coordinate parity of the incoming edges. -/
theorem cell_phase (p : Cell) (a : Ant) (n : ℕ) (B : Finset Cell)
    (h : (a.position.1-p.1) % 2 = ((n:ℤ)+1)/2 % 2 ∧
         (a.position.2-p.2) % 2 = (n:ℤ)/2 % 2 ∧
         a.direction.1 % 2 = (n:ℤ) % 2 ∧ a.direction.2 % 2 = ((n:ℤ)+1) % 2) :
    ((moveAnt B a).position.1-p.1) % 2 = ((n.succ:ℤ)+1)/2 % 2 ∧
    ((moveAnt B a).position.2-p.2) % 2 = (n.succ:ℤ)/2 % 2 ∧
    (moveAnt B a).direction.1 % 2 = (n.succ:ℤ) % 2 ∧
    (moveAnt B a).direction.2 % 2 = ((n.succ:ℤ)+1) % 2 := by
  rcases a with ⟨⟨x,y⟩,⟨u,v⟩⟩
  have turn : ∀ (l z m : ℤ), l % 2 = m/2 % 2 → z % 2 = m % 2 →
      (l+z) % 2 = (m+1)/2 % 2 ∧ (l + -z) % 2 = (m+1)/2 % 2 := by
    intro l z m hl hz
    rcases Int.emod_two_eq z with e|e <;> omega
  dsimp only at h
  have xh := turn _ _ _ h.1 h.2.2.2
  have yh := turn _ _ _ h.2.1 h.2.2.1
  by_cases hg : (x,y) ∈ B <;> simp only [moveAnt,hg,if_true,if_false,Nat.cast_succ] <;>
    rw [add_sub_right_comm,add_sub_right_comm y] <;> omega

theorem both_phases (p q : Cell) (n : ℕ) :
    let s := step^[n] (initial p q)
    ((s.first.position.1-p.1) % 2 = ((n:ℤ)+1)/2 % 2 ∧
     (s.first.position.2-p.2) % 2 = (n:ℤ)/2 % 2 ∧
     s.first.direction.1 % 2 = (n:ℤ) % 2 ∧ s.first.direction.2 % 2 = ((n:ℤ)+1) % 2) ∧
    ((s.second.position.1-q.1) % 2 = ((n:ℤ)+1)/2 % 2 ∧
     (s.second.position.2-q.2) % 2 = (n:ℤ)/2 % 2 ∧
     s.second.direction.1 % 2 = (n:ℤ) % 2 ∧ s.second.direction.2 % 2 = ((n:ℤ)+1) % 2) := by
  induction n with
  | zero =>
    simp [initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨cell_phase p _ n _ ih.1,cell_phase q _ n _ ih.2⟩

theorem distinct {p q : Cell} (ho : Odd (p.1-q.1).natAbs) (n : ℕ) :
    (step^[n] (initial p q)).first.position ≠ (step^[n] (initial p q)).second.position := by
  intro h
  obtain ⟨k,hk⟩ := ho
  obtain ⟨⟨a,_⟩,⟨b,_⟩⟩ := both_phases p q n
  rw [h] at a
  omega

theorem return_phase {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
    (he : Even (p.2-q.2).natAbs) {T : ℕ} (h : Returns p q T) :
    T % 4 = 0 ∧ step^[T] (initial p q) = initial p q := by
  obtain ⟨⟨x,y,u,_⟩,_⟩ := both_phases p q T
  obtain ⟨m,hm⟩ := ho
  obtain ⟨n,hn⟩ := he
  rcases (returns_form p q T).mp h with h|h
  · rw [h] at x y u
    simp only [initial] at x y u
    exact ⟨by omega,h⟩
  · rw [h] at x y u
    simp only [initial] at x y u
    omega

theorem meet_odd {p q : Cell} (ho : Odd (p.1-q.1).natAbs) {m : ℕ}
    (h : (step^[m] (initial p q)).first.position =
      (step^[m] (initial p q)).second.position - (step^[m] (initial p q)).second.direction) :
    m % 2 = 1 := by
  obtain ⟨⟨a,_⟩,⟨b,_,c,_⟩⟩ := both_phases p q m
  obtain ⟨k,hk⟩ := ho
  rw [h,Prod.fst_sub] at a
  omega

/- Time reversal along a segment and the commuting spatial half-turn. -/
theorem reflect_segment {p q : Cell} (ho : Odd (p.1-q.1).natAbs) (k n : ℕ) :
    let s := step^[n+k] (initial p q)
    let r := step^[k] (initial p q)
    step^[n] ⟨s.black, ⟨s.second.position - s.second.direction, -s.second.direction⟩,
      ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩ =
    ⟨r.black, ⟨r.second.position - r.second.direction, -r.second.direction⟩,
     ⟨r.first.position - r.first.direction, -r.first.direction⟩⟩ := by
  let back (a : Ant) : Ant := ⟨a.position-a.direction,-a.direction⟩
  let reverse (s : Configuration) : Configuration := ⟨s.black,back s.second,back s.first⟩
  have cancel : ∀ B x, toggle (toggle B x) x = B := by
    intro B x
    apply Finset.ext
    intro y
    rw [← decide_eq_decide,toggle_flip,toggle_flip,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have prev : ∀ B a, (back (moveAnt B a)).position = a.position := by
    rintro B ⟨⟨x,y⟩,⟨u,v⟩⟩
    simp [back,moveAnt,Prod.ext_iff]
  have undo : ∀ (B : Finset Cell) (a : Ant),
      moveAnt (toggle B a.position) (back (moveAnt B a)) = back a := by
    rintro B ⟨⟨x,y⟩,⟨u,v⟩⟩
    by_cases h : (x,y) ∈ B <;> simp [back, moveAnt,toggle,h,sub_eq_add_neg]
  have restore : ∀ (B : Finset Cell) (a : Ant) (x : Cell), x ≠ a.position →
      moveAnt (toggle (toggle B a.position) x) (back (moveAnt B a)) = back a := by
    intro B a x hx
    have he : (back (moveAnt B a)).position ∈ toggle (toggle B a.position) x ↔
        (back (moveAnt B a)).position ∈ toggle B a.position := by
      rw [prev]
      by_cases h : x ∈ B <;> by_cases f : a.position ∈ B <;> simp [toggle,h,f,hx,Ne.symm hx]
    have same : ∀ (X Y : Finset Cell) (w : Ant), (w.position ∈ X ↔ w.position ∈ Y) →
        moveAnt X w = moveAnt Y w := by
      intro X Y w hw
      simp only [moveAnt,hw]
    exact (same _ _ _ he).trans (undo B a)
  have law : ∀ s : Configuration, s.first.position ≠ s.second.position →
      step (reverse (step s)) = reverse s := by
    rintro ⟨B,a,b⟩ ha
    dsimp only at ha
    refine conf_eq ?_ ?_ ?_
    · change toggle (toggle (toggle (toggle B a.position) b.position)
        (back (moveAnt B b)).position) (back (moveAnt B a)).position = B
      rw [prev,prev,cancel,cancel]
    · change moveAnt (toggle (toggle B a.position) b.position) (back (moveAnt B b)) = back b
      rw [toggle_comm]
      exact restore B b a.position ha
    · exact restore B a b.position (Ne.symm ha)
  change step^[n] (reverse (step^[n+k] (initial p q))) = reverse (step^[k] (initial p q))
  induction n with
  | zero => rw [zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply' step (n+k) (initial p q),
      Function.iterate_succ_apply,law _ (distinct ho (n+k)), ih]

theorem rotate_path (p q c : Cell) (n : ℕ) :
    let s := step^[n] (initial p q)
    step^[n] ⟨∅,⟨c-p,(0,-1)⟩,⟨c-q,(0,-1)⟩⟩ =
    ⟨s.black.image (fun x => c-x),⟨c-s.first.position,-s.first.direction⟩,
      ⟨c-s.second.position,-s.second.direction⟩⟩ := by
  let flipB (B : Finset Cell) := B.image (fun x => c-x)
  let flipA (a : Ant) : Ant := ⟨c-a.position,-a.direction⟩
  let rot (s : Configuration) : Configuration := ⟨flipB s.black,flipA s.first,flipA s.second⟩
  have hit : ∀ (x : Cell) (B : Finset Cell), c-x ∈ flipB B ↔ x ∈ B := by
    intro x B
    simp [flipB]
  have tg : ∀ (x : Cell) (B : Finset Cell), flipB (toggle B x) = toggle (flipB B) (c-x) := by
    intro x B
    apply Finset.ext
    intro y
    obtain ⟨z,rfl⟩ : ∃ z, y = c-z := ⟨c-y,(sub_sub_cancel c y).symm⟩
    rw [hit, ← decide_eq_decide, toggle_flip, toggle_flip,
      (decide_eq_decide.mpr (hit z B)), (decide_eq_decide.mpr sub_right_inj)]
  have mv : ∀ (B : Finset Cell) (a : Ant),
      flipA (moveAnt B a) = moveAnt (flipB B) (flipA a) := by
    rintro B ⟨⟨x,y⟩,⟨u,v⟩⟩
    by_cases h : (x,y) ∈ B <;> simp [flipA,moveAnt,hit,h,Prod.ext_iff] <;> constructor <;> ring
  have comm : Function.Commute rot step := by
    intro s
    exact conf_eq ((tg _ _).trans (congrArg (fun B => toggle B (c-s.second.position)) (tg _ _)))
      (mv _ _) (mv _ _)
  have init : rot (initial p q) = ⟨∅,⟨c-p,(0,-1)⟩,⟨c-q,(0,-1)⟩⟩ :=
    conf_eq (by simp [rot,flipB,initial]) rfl rfl
  rw [← init,← (comm.iterate_right n) (initial p q)]

/- A head-on exchange determines a period. Its first occurrence gives the least one. -/
theorem reflect_meeting {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
    {m : ℕ} (hm : (step^[m] (initial p q)).first =
      ⟨(step^[m] (initial p q)).second.position - (step^[m] (initial p q)).second.direction,
        -(step^[m] (initial p q)).second.direction⟩)
    {k : ℕ} (hk : k ≤ m) :
    let s := step^[k] (initial p q)
    step^[m-k+m] (initial p q) =
      ⟨s.black, ⟨s.second.position - s.second.direction, -s.second.direction⟩,
        ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩ := by
  have h := reflect_segment ho k (m-k)
  rw [Nat.sub_add_cancel hk] at h
  dsimp only at h ⊢
  rw [Function.iterate_add_apply, ← h]
  apply congrArg
  refine conf_eq rfl hm ?_
  rw [hm]
  simp

theorem meet_period {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
    {m : ℕ} (hm : (step^[m] (initial p q)).first =
      ⟨(step^[m] (initial p q)).second.position - (step^[m] (initial p q)).second.direction,
        -(step^[m] (initial p q)).second.direction⟩) :
    step^[4*m] (initial p q) = initial p q := by
  let c := p + q - (0,1)
  have hc : c-p = q-(0,1) := by
    simp [c,Prod.ext_iff]; ring
  have hd : c-q = p-(0,1) := by
    simp [c,Prod.ext_iff]; ring
  have ht : step^[m+m] (initial p q) = ⟨∅,⟨c-p,(0,-1)⟩,⟨c-q,(0,-1)⟩⟩ := by
    rw [hc,hd]
    exact reflect_meeting ho hm (Nat.zero_le m)
  have g := rotate_path p q c (m+m)
  dsimp only at g
  rw [ht] at g
  rw [show 4*m = (m+m)+(m+m) by omega,Function.iterate_add_apply,ht,g]
  exact conf_eq (by simp [initial]) (by simp [initial]) (by simp [initial])

theorem least_divides {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
    (he : Even (p.2-q.2).natAbs) {T : ℕ}
    (h : IsLeast {t | 0 < t ∧ Returns p q t} T) {u : ℕ}
    (e : step^[u] (initial p q) = initial p q) : T ∣ u := by
  have a := periodic_extension (return_phase ho he h.1.2).2 (u/T) (u%T)
  rw [Nat.add_comm, Nat.mod_add_div, e] at a
  have r := (returns_form p q (u%T)).mpr (Or.inl a.symm)
  apply Nat.dvd_of_mod_eq_zero
  by_contra j
  have l : T ≤ u%T := h.2 ⟨Nat.pos_of_ne_zero j,r⟩
  exact (Nat.mod_lt u h.1.1).not_ge l

theorem meet_mod {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
    (he : Even (p.2-q.2).natAbs) {T : ℕ}
    (h : IsLeast {t | 0 < t ∧ Returns p q t} T) {m : ℕ}
    (hm : (step^[m] (initial p q)).first =
      ⟨(step^[m] (initial p q)).second.position - (step^[m] (initial p q)).second.direction,
        -(step^[m] (initial p q)).second.direction⟩) :
    T % 8 = 4 ∧ ∃ r : ℕ, m = T/4 * (2*r+1) := by
  have j := meet_odd ho (congrArg Ant.position hm)
  have dv := least_divides ho he h (meet_period ho hm)
  have ee : T = 4*(T/4) := by have := (return_phase ho he h.1.2).1; omega
  rw [ee] at dv
  have km : T/4 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (4:ℕ)) dv
  have odd_div : ∀ z, z ∣ m → z % 2 = 1 := by
    intro z hz
    have hh : ¬2 ∣ z := by
      intro hc
      have h0 := Nat.mod_eq_zero_of_dvd (hc.trans hz)
      omega
    omega
  have hk := odd_div _ km
  refine ⟨by omega,?_⟩
  obtain ⟨a,ha⟩ := km
  have dj : a ∣ m := ⟨T/4,ha.trans (Nat.mul_comm _ _)⟩
  obtain ⟨r,hr⟩ := Nat.odd_iff.mpr (odd_div a dj)
  exact ⟨r,by rw [ha,hr]⟩

theorem first_meet {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
    (he : Even (p.2-q.2).natAbs) {T : ℕ}
    (h : IsLeast {t | 0 < t ∧ Returns p q t} T) {m : ℕ}
    (hm : (step^[m] (initial p q)).first =
      ⟨(step^[m] (initial p q)).second.position - (step^[m] (initial p q)).second.direction,
        -(step^[m] (initial p q)).second.direction⟩)
    (early : ∀ n < m, (step^[n] (initial p q)).first ≠
      ⟨(step^[n] (initial p q)).second.position - (step^[n] (initial p q)).second.direction,
        -(step^[n] (initial p q)).second.direction⟩) : T = 4*m := by
  obtain ⟨ht,r,hr⟩ := meet_mod ho he h hm
  let d := T/4
  have e : T = 4*d := by unfold d; omega
  have hh : m = d + 2*d*r := by rw [hr]; unfold d; ring
  have j := reflect_meeting ho hm (show d ≤ m by omega)
  have ll : m-d+m = T*r+d := by
    rw [e,hh,Nat.add_sub_cancel_left]
    ring
  rw [ll,periodic_extension (return_phase ho he h.1.2).2] at j
  by_cases eq : d < m
  · exact (early d eq (congrArg Configuration.first j)).elim
  omega

/- Kernel-checked first exchanges for all other admissible offsets in the small ball. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem short_table (q : Cell) (m : ℕ)
    (ho : Odd (((0,0):Cell).1-q.1).natAbs) (he : Even (((0,0):Cell).2-q.2).natAbs)
    (hin : (q,m) ∈ ([((1,-8),447),((1,-6),159),((1,-4),81),((1,-2),11),((1,0),7),((1,2),71),((1,6),115),
        ((1,8),95),((3,-6),137),((3,-4),121),((3,-2),1181),((3,0),15),((3,2),239),((3,4),155),((3,6),165),
        ((5,-4),217),((5,-2),541),((5,0),987),((5,2),147),((5,4),301),((7,-2),1685),((7,0),203),((7,2),1533),
        ((9,0),449)] : List (Cell × ℕ))) :
    IsLeast {t | 0 < t ∧ Returns (0,0) q t} (4*m) := by
  let Game := ℕ × Ant × Ant

  let index (p : Cell) : ℕ := (p.1 + 32 + 64 * (p.2 + 32)).toNat

  let bit (p : Cell) : ℕ := 1 <<< index p

  let drive (bits : ℕ) (w : Ant) : Ant :=
    let d := w.direction
    let u := if bits.testBit (index w.position) then (-d.2, d.1) else (d.2, -d.1)
    ⟨(w.position.1 + u.1, w.position.2 + u.2), u⟩

  let next (g : Game) : Game :=
    let a := g.2.1
    let b := g.2.2
    (bit a.position ^^^ (bit b.position ^^^ g.1), drive g.1 a, drive g.1 b)


  let headOn (u v : Ant) : Bool :=
    decide (u.position = v.position - v.direction ∧ u.direction = -v.direction)

  let small (p : Cell) : Bool :=
    decide (-32 ≤ p.1 ∧ p.1 < 32 ∧ -32 ≤ p.2 ∧ p.2 < 32)

  let track (q : Cell) (m : ℕ) : Bool × Game :=
    Nat.rec (motive := fun _ => Bool × Game) (true,0,⟨(0,0),(0,1)⟩,⟨q,(0,1)⟩)
      (fun _ s => let g := s.2
        (s.1 && small g.2.1.position && small g.2.2.position && !headOn g.2.1 g.2.2,next g)) m

  let front (q : Cell) (m : ℕ) : Bool :=
    let z := track q m
    z.1 && headOn z.2.2.1 z.2.2.2

  have small_injective (p q : Cell) (hp : small p = true) (hq : small q = true)
      (hi : index p = index q) : p = q := by
    simp only [small,decide_eq_true_eq] at hp hq
    unfold index at hi
    exact Prod.ext (by omega) (by omega)

  have agrees (B : Finset Cell) (c : ℕ) (a : Ant)
      (hc : decide (a.position ∈ B) = c.testBit (index a.position)) :
      moveAnt B a = drive c a := by
    simp only [moveAnt,drive,← hc,decide_eq_true_eq]

  have meeting_iff (a b : Ant) : headOn a b = true ↔
      a = ⟨b.position-b.direction,-b.direction⟩ := by
    cases a
    simp only [headOn,decide_eq_true_eq,Ant.mk.injEq]

  have track_ok (q : Cell) (n : ℕ) (h : (track q n).1 = true) :
      let g := (track q n).2
      let s := step^[n] (initial (0,0) q)
      s.first = g.2.1 ∧ s.second = g.2.2 ∧
      (∀ p : Cell, small p = true → decide (p ∈ s.black) = g.1.testBit (index p)) ∧
      (∀ i < n, headOn (step^[i] (initial (0,0) q)).first
        (step^[i] (initial (0,0) q)).second = false) := by
    induction n with
    | zero =>
      refine ⟨rfl,rfl,?_,by simp⟩
      intro p hp
      change decide (p ∈ (∅ : Finset Cell)) = Nat.testBit 0 (index p)
      simp
    | succ n ih =>
      let g := (track q n).2
      let s := step^[n] (initial (0,0) q)
      change ((track q n).1 && small g.2.1.position && small g.2.2.position &&
        !headOn g.2.1 g.2.2) = true at h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨⟨⟨h,ha⟩,hb⟩,hn⟩ := h
      obtain ⟨u,v,rd,pr⟩ := ih h
      rw [Function.iterate_succ_apply']
      refine ⟨?_,?_,?_,?_⟩
      · change moveAnt s.black (step^[n] (initial (0,0) q)).first = drive g.1 g.2.1
        rw [u]
        exact agrees _ _ _ (rd _ ha)
      · change moveAnt s.black (step^[n] (initial (0,0) q)).second = drive g.1 g.2.2
        rw [v]
        exact agrees _ _ _ (rd _ hb)
      · intro p hp
        change decide (p ∈ toggle (toggle s.black (step^[n] (initial (0,0) q)).first.position)
          (step^[n] (initial (0,0) q)).second.position) =
          (bit g.2.1.position ^^^ (bit g.2.2.position ^^^ g.1)).testBit (index p)
        have key : ∀ x, small x = true → (bit x).testBit (index p) = decide (x=p) := by
          intro x hx
          unfold bit
          rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_decide]
          exact ⟨small_injective _ _ hx hp,congrArg index⟩
        rw [toggle_flip,toggle_flip,rd p hp,u,v,Nat.testBit_xor,Nat.testBit_xor,
            key _ ha,key _ hb,Bool.xor_left_comm]
      · intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
        · exact pr i hlt
        · rw [u,v]
          exact hn

  have front_period (q : Cell) (m : ℕ)
      (ho : Odd (((0,0):Cell).1-q.1).natAbs) (he : Even (((0,0):Cell).2-q.2).natAbs)
      (h : front q m = true) :
      IsLeast {t | 0 < t ∧ Returns (0,0) q t} (4*m) := by
    classical
    simp only [front,Bool.and_eq_true] at h
    obtain ⟨u,v,_,early⟩ := track_ok q m h.1
    have meet := h.2
    rw [← u, ← v,meeting_iff] at meet
    have hm := meet_odd ho (congrArg Ant.position meet)
    have ex : ∃ t : ℕ, 0 < t ∧ Returns (0,0) q t :=
      ⟨4*m, by omega, (returns_form _ _ _).mpr (Or.inl (meet_period ho meet))⟩
    have least : IsLeast {t | 0 < t ∧ Returns (0,0) q t} (Nat.find ex) :=
      ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
    have eq := first_meet ho he least meet (by
      intro i hi h
      have hx := (meeting_iff _ _).mpr h
      rw [early i hi] at hx
      contradiction)
    rw [← eq]
    exact least
  let g0 : List (Cell × ℕ) := [((1,-8),447),((1,-6),159),((1,-4),81),((1,-2),11),((1,0),7),((1,2),71),((1,6),
      115),((1,8),95),((3,-6),137),((3,-4),121)]
  have b0 : g0.all (fun z => front z.1 z.2) = true := by decide +kernel
  let g1 : List (Cell × ℕ) := [((3,-2),1181),((3,0),15),((3,2),239),((3,4),155),((3,6),165),((5,-4),217)]
  have b1 : g1.all (fun z => front z.1 z.2) = true := by decide +kernel
  let g2 : List (Cell × ℕ) := [((5,-2),541),((5,0),987),((5,2),147),((5,4),301)]
  have b2 : g2.all (fun z => front z.1 z.2) = true := by decide +kernel
  let g3 : List (Cell × ℕ) := [((7,-2),1685),((7,0),203)]
  have b3 : g3.all (fun z => front z.1 z.2) = true := by decide +kernel
  let g4 : List (Cell × ℕ) := [((7,2),1533),((9,0),449)]
  have b4 : g4.all (fun z => front z.1 z.2) = true := by decide +kernel
  have hf : (g0 ++ g1 ++ g2 ++ g3 ++ g4).all (fun z => front z.1 z.2) = true := by
    simp only [List.all_append,b0,b1,b2,b3,b4, Bool.and_self]
  exact front_period q m ho he (List.all_eq_true.mp hf (q,m) hin)


theorem short_classification (x y : ℤ) (hx : 0 < x) (ho : Odd x.natAbs)
    (he : Even y.natAbs) (hs : x.natAbs + y.natAbs ≤ 9) (hd : (x,y) ≠ ((1,4) : Cell)) :
    ∃ m : ℕ, Odd m ∧ IsLeast {t | 0 < t ∧ Returns (0,0) (x,y) t} (4*m) := by
  let table : List (Cell × ℕ) := [((1,-8),447),((1,-6),159),((1,-4),81),((1,-2),11),((1,0),7),((1,2),71),
      ((1,6),115),((1,8),95),((3,-6),137),((3,-4),121),((3,-2),1181),((3,0),15),((3,2),239),((3,4),155),
      ((3,6),165),((5,-4),217),((5,-2),541),((5,0),987),((5,2),147),((5,4),301),((7,-2),1685),((7,0),203),
      ((7,2),1533),((9,0),449)]
  have row : (x,y) ∈ table.map Prod.fst := by
    obtain ⟨k,hk⟩ := ho
    obtain ⟨j,hj⟩ := he
    simp only [ne_eq,Prod.mk.injEq] at hd
    simp only [table,List.map_cons,List.map_nil,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,
      or_false]
    have cx : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 := by omega
    rcases cx with rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega
  obtain ⟨⟨u,m⟩,ha,hu⟩ := List.mem_map.mp row
  change u = (x,y) at hu
  subst u
  have allodd : table.all (fun z => decide (z.2 % 2 = 1)) = true := by decide +kernel
  have hp : Odd m := Nat.odd_iff.mpr (of_decide_eq_true (List.all_eq_true.mp allodd _ ha))
  refine ⟨m,hp,short_table (x,y) m ?_ ?_ ha⟩
  · simpa using ho
  · simpa using he

theorem short_result (x y : ℤ) (hx : 0 < x) (ho : Odd x.natAbs)
    (he : Even y.natAbs) (hs : x.natAbs + y.natAbs ≤ 9)
    (T : ℕ) (h : IsLeast {t | 0 < t ∧ Returns (0,0) (x,y) t} T) :
    ∃ r : ℕ, T = 4*(2*r+1) := by
  by_cases hd : (x,y) = ((1,4) : Cell)
  · rw [hd] at h
    exact (diamond_escape h.1.1 h.1.2).elim
  obtain ⟨m,⟨r,hr⟩,least⟩ := short_classification x y hx ho he hs hd
  exact ⟨r,(le_antisymm (h.2 least.1) (least.2 h.1)).trans (by rw [hr])⟩

/- Blank boards at multiples of four. The port potentials encode all row and column cuts.
The mixed moment additionally detects a row exchange modulo four. -/
theorem cardinal_rotate (a : Ant) (B : Finset Cell)
    (ha : a.direction = (0,1) ∨ a.direction = (1,0) ∨ a.direction = (0,-1) ∨
      a.direction = (-1,0)) :
    (moveAnt B a).direction = (0,1) ∨ (moveAnt B a).direction = (1,0) ∨
    (moveAnt B a).direction = (0,-1) ∨ (moveAnt B a).direction = (-1,0) := by
  rcases a with ⟨p,d⟩
  dsimp only at ha
  rcases ha with rfl|rfl|rfl|rfl <;> by_cases h : p ∈ B <;> simp [moveAnt,h]

theorem directions (p q : Cell) (n : ℕ) :
    let s := step^[n] (initial p q)
    (s.first.direction = (0,1) ∨ s.first.direction = (1,0) ∨
      s.first.direction = (0,-1) ∨ s.first.direction = (-1,0)) ∧
    (s.second.direction = (0,1) ∨ s.second.direction = (1,0) ∨
      s.second.direction = (0,-1) ∨ s.second.direction = (-1,0)) := by
  induction n with
  | zero => exact ⟨Or.inl rfl,Or.inl rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨cardinal_rotate _ _ ih.1,cardinal_rotate _ _ ih.2⟩

theorem upright (p q : Cell) {n : ℕ} (hn : n % 4 = 0) :
    let s := step^[n] (initial p q)
    (s.first.direction = (0,1) ∨ s.first.direction = (0,-1)) ∧
    (s.second.direction = (0,1) ∨ s.second.direction = (0,-1)) := by
  obtain ⟨⟨_,_,a,_⟩,⟨_,_,b,_⟩⟩ := both_phases p q n
  obtain ⟨u,v⟩ := directions p q n
  dsimp only
  constructor
  · rcases u with h|h|h|h
    · exact Or.inl h
    · rw [h] at a
      simp at a
      omega
    · exact Or.inr h
    · rw [h] at a
      norm_num at a
      omega
  · rcases v with h|h|h|h
    · exact Or.inl h
    · rw [h] at b
      simp at b
      omega
    · exact Or.inr h
    · rw [h] at b
      norm_num at b
      omega

set_option maxHeartbeats 9000000 in
theorem blank_structure (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs)
    {n : ℕ} (hn : n%4 = 0)
    (hb : (step^[n] (initial (0,0) (x,y))).black = ∅) :
    let s := step^[n] (initial (0,0) (x,y))
    s.first.position.1 = 0 ∧ s.second.position.1 = x ∧
    s.first.direction = (0,1) ∧ s.second.direction = (0,1) ∧
    ((y = 0 ∧ s.first.position.2 = s.second.position.2) ∨
     (s.first.position.2 = 0 ∧ s.second.position.2 = y) ∨
     (s.second.position.2 = 0 ∧ s.first.position.2 = y ∧ y%4 = 0)) := by
  let shade (p : Cell) : ℤ := if (p.1+p.2) % 2 = 0 then 1 else -1

  let port (j x u v s : ℤ) : ℤ :=
    if j < x then 2 else if j = x then
      (if u = 0 then -v*s else if u = 1 then 0 else 2) else 0

  let lineWeight (row : Bool) (j : ℤ) (z : Cell) : ℤ :=
    if j = (if row then z.2 else z.1) then shade z else 0

  let charge (row : Bool) (j : ℤ) (a : Ant) : ℤ :=
    if row then port j a.position.2 a.direction.2 (-a.direction.1) (shade a.position)
    else port j a.position.1 a.direction.1 a.direction.2 (shade a.position)

  have port_turn (j x u v s : ℤ) (b : Bool)
      (hs : s = 1 ∨ s = -1)
      (hd : (u,v) = ((0,1) : Cell) ∨ (u,v) = ((1,0) : Cell) ∨
       (u,v) = ((0,-1) : Cell) ∨ (u,v) = ((-1,0) : Cell)) :
      let i := if b then -v else v
      let k := if b then u else -u
      (port j (x+i) i k (-s) + (if j = x then (if b then -s else s) else 0)) % 4 =
        port j x u v s % 4 := by
    simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;>
      rcases hs with rfl|rfl <;> norm_num [port] <;> split_ifs <;> omega


  have shade_changes (a : Ant) (B : Finset Cell)
      (ha : a.direction = (0,1) ∨ a.direction = (1,0) ∨ a.direction = (0,-1) ∨
        a.direction = (-1,0)) :
      shade (moveAnt B a).position = -shade a.position := by
    rcases a with ⟨⟨x,y⟩,d⟩
    dsimp only at ha
    rcases ha with rfl|rfl|rfl|rfl <;> by_cases h : (x,y) ∈ B <;>
      simp [moveAnt,h,shade] <;> split_ifs <;> omega

  have charge_turn (row : Bool) (j : ℤ) (B : Finset Cell) (a : Ant)
      (ha : a.direction = (0,1) ∨ a.direction = (1,0) ∨ a.direction = (0,-1) ∨
        a.direction = (-1,0)) :
      (charge row j (moveAnt B a) +
        (if a.position ∈ B then -lineWeight row j a.position else lineWeight row j a.position)) % 4 =
      charge row j a % 4 := by
    have hh := shade_changes a B ha
    have sh : shade a.position = 1 ∨ shade a.position = -1 := by unfold shade; split <;> simp
    rcases a with ⟨p,⟨u,v⟩⟩
    dsimp only at ha hh sh
    have hb : (v,-u) = ((0,1):Cell) ∨ (v,-u) = ((1,0):Cell) ∨
        (v,-u) = ((0,-1):Cell) ∨ (v,-u) = ((-1,0):Cell) := by
      simp only [Prod.mk.injEq] at *
      omega
    cases row
    · have e := port_turn j p.1 u v (shade p) (decide (p ∈ B)) sh ha
      simp only [charge,Bool.false_eq_true,if_false,hh]
      by_cases h : p ∈ B <;> by_cases hj : j = p.1 <;>
        simpa [moveAnt,h,hj,lineWeight] using e
    · have e := port_turn j p.2 v (-u) (shade p) (decide (p ∈ B)) sh hb
      simp only [charge,if_true,hh]
      by_cases h : p ∈ B <;> by_cases hj : j = p.2 <;>
        simpa [moveAnt,h,hj,lineWeight] using e

  have weight_toggle (w : Cell → ℤ) (B : Finset Cell) (p : Cell) :
      (∑ z ∈ toggle B p, w z) = (∑ z ∈ B, w z) + (if p ∈ B then -w p else w p) := by
    by_cases h : p ∈ B
    · simp [toggle,h,Finset.sum_erase_eq_sub h,sub_eq_add_neg]
    · simp [toggle,h,Finset.sum_insert h,add_comm]

  have conserved {p q : Cell} (ho : Odd (p.1-q.1).natAbs) (n : ℕ) (row : Bool) (j : ℤ) :
      let s := step^[n] (initial p q)
      ((∑ z ∈ s.black, lineWeight row j z) + charge row j s.first + charge row j s.second) % 4 =
      (charge row j ⟨p,(0,1)⟩ + charge row j ⟨q,(0,1)⟩) % 4 := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      let s := step^[n] (initial p q)
      have ne : s.first.position ≠ s.second.position := distinct ho n
      have ht : s.second.position ∈ toggle s.black s.first.position ↔ s.second.position ∈ s.black := by
        by_cases h : s.first.position ∈ s.black <;> simp [toggle,h,Ne.symm ne]
      have x := charge_turn row j s.black s.first (directions p q n).1
      have y := charge_turn row j s.black s.second (directions p q n).2
      rw [Function.iterate_succ_apply']
      change ((∑ z ∈ toggle (toggle s.black s.first.position) s.second.position, lineWeight row j z) +
        charge row j (moveAnt s.black s.first) + charge row j (moveAnt s.black s.second)) % 4 = _
      rw [weight_toggle,weight_toggle,if_congr ht rfl rfl]
      change ((∑ z ∈ s.black, lineWeight row j z) +
        charge row j s.first + charge row j s.second) % 4 = _ at ih
      omega


  have at_column (a : Ant) (j : ℤ) (ha : a.direction = (0,1) ∨ a.direction = (0,-1)) :
      charge false j a % 2 = if j = a.position.1 then 1 else 0 := by
    rcases ha with h|h <;> simp [charge,port,h,shade] <;> split_ifs <;> omega

  have at_row (a : Ant) (j : ℤ) (ha : a.direction = (0,1)) :
      charge true j a = if j < a.position.2 then 2 else 0 := by
    simp [charge,port,ha]

  have match_columns {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
      {s : Configuration} (h : s.first.direction = (0,1) ∨ s.first.direction = (0,-1))
      (k : s.second.direction = (0,1) ∨ s.second.direction = (0,-1))
      (hx : (s.first.position.1-p.1) % 2 = 0) (hy : (s.second.position.1-q.1) % 2 = 0)
      (hc : ∀ j, (charge false j s.first + charge false j s.second) % 4 =
        (charge false j ⟨p,(0,1)⟩ + charge false j ⟨q,(0,1)⟩) % 4) :
      s.first.position.1 = p.1 ∧ s.second.position.1 = q.1 := by
    obtain ⟨m,hm⟩ := ho
    have hh : ∀ j, (j = p.1 ∨ j = q.1) → (j = s.first.position.1 ∨ j = s.second.position.1) := by
      intro j hj
      have e := hc j
      have a := at_column _ j h
      have b := at_column _ j k
      have c := at_column ⟨p,(0,1)⟩ j (Or.inl rfl)
      have d := at_column ⟨q,(0,1)⟩ j (Or.inl rfl)
      dsimp only at c d
      by_contra hn
      obtain ⟨nu,nv⟩ := not_or.mp hn
      rw [if_neg nu] at a
      rw [if_neg nv] at b
      rcases hj with hj|hj
      · rw [if_pos hj] at c
        rw [if_neg (show j ≠ q.1 by omega)] at d
        omega
      · rw [if_pos hj] at d
        rw [if_neg (show j ≠ p.1 by omega)] at c
        omega
    have f := hh _ (Or.inl rfl)
    have g := hh _ (Or.inr rfl)
    omega

  have match_headings {p q : Cell} (ho : Odd (p.1-q.1).natAbs)
      {s : Configuration} (h : s.first.direction = (0,1) ∨ s.first.direction = (0,-1))
      (k : s.second.direction = (0,1) ∨ s.second.direction = (0,-1))
      (hx : s.first.position.1 = p.1) (hy : s.second.position.1 = q.1)
      (hu : (s.first.position.2-p.2) % 2 = 0) (hv : (s.second.position.2-q.2) % 2 = 0)
      (hc : ∀ j, (charge false j s.first + charge false j s.second) % 4 =
        (charge false j ⟨p,(0,1)⟩ + charge false j ⟨q,(0,1)⟩) % 4) :
      s.first.direction = (0,1) ∧ s.second.direction = (0,1) := by
    obtain ⟨m,hm⟩ := ho
    have sp : shade s.first.position = shade p := by unfold shade; split_ifs <;> omega
    have sq : shade s.second.position = shade q := by unfold shade; split_ifs <;> omega
    have n : p.1 ≠ q.1 := by omega
    constructor
    · rcases h with h|h
      · exact h
      have e := hc p.1
      simp [charge,port,h,hx,hy,sp,n] at e
      unfold shade at e
      split_ifs at e <;> omega
    · rcases k with k|k
      · exact k
      have e := hc q.1
      simp [charge,port,k,hx,hy,sq,Ne.symm n] at e
      unfold shade at e
      split_ifs at e <;> omega

  have row_interval (u v w z : ℤ)
      (he : ∀ j : ℤ, ((if j < u then 2 else 0) + (if j < v then (2:ℤ) else 0)) % 4 =
        ((if j < w then 2 else 0) + (if j < z then (2:ℤ) else 0)) % 4) :
      (w = z ∧ u = v) ∨ (u = w ∧ v = z) ∨ (v = w ∧ u = z) := by
    have endpoints : ∀ (a b c d : ℤ), a ≠ b →
        (∀ j : ℤ, ((if j < a then 2 else 0) + (if j < b then (2:ℤ) else 0)) % 4 =
          ((if j < c then 2 else 0) + (if j < d then (2:ℤ) else 0)) % 4) →
        a = c ∨ a = d := by
      intro a b c d hab h
      have f := h a
      have g := h (a-1)
      by_contra hn
      have hc : (a-1 < c) ↔ (a < c) := by omega
      have hd : (a-1 < d) ↔ (a < d) := by omega
      rw [if_pos (show a-1 < a by omega),if_congr hc rfl rfl,if_congr hd rfl rfl] at g
      rw [if_neg (lt_irrefl _)] at f
      by_cases k : a < b
      · rw [if_pos k] at f
        rw [if_pos (show a-1 < b by omega)] at g
        omega
      · rw [if_neg k] at f
        rw [if_neg (show ¬a-1 < b by omega)] at g
        omega
    by_cases h : u = v
    · have eq : w = z := by
        by_contra hn
        have f := endpoints w z u v hn (fun j => (he j).symm)
        have g := endpoints z w u v (Ne.symm hn) (fun j => by rw [add_comm]; exact (he j).symm)
        omega
      exact Or.inl ⟨eq,h⟩
    have f := endpoints u v w z h he
    have g := endpoints v u w z (Ne.symm h) (fun j => by rw [add_comm]; exact he j)
    omega


  let mass (z : Cell) : ℤ := shade z * (z.1*z.2)

  let moment (a : Ant) : ℤ :=
    let x := a.position.1
    let y := a.position.2
    if a.direction.1 = 0 then -a.direction.2*(x*y) + (x+1)*(y%2)
    else 1 + (a.direction.1*x-1)*(y%2)

  let bonus (a : Ant) : ℤ :=
    if a.direction.1 = 0 then 1 - a.position.2 % 2 else 0

  have moment_law (a : Ant) (B : Finset Cell)
      (ha : a.direction = (0,1) ∨ a.direction = (1,0) ∨ a.direction = (0,-1) ∨
        a.direction = (-1,0)) :
      moment (moveAnt B a) % 4 =
      (moment a + bonus a +
        (if a.direction.1 = 0 then 1 else -1) *
        (if a.position ∈ B then -(a.position.1*a.position.2) else a.position.1*a.position.2)) % 4 := by
    rcases a with ⟨⟨x,y⟩,d⟩
    have e : ∃ k : ℤ, y = 2*k ∨ y = 2*k+1 := ⟨y/2,by omega⟩
    dsimp only at ha
    have up : (y+1)%2 = 1-y%2 := by omega
    have dn : (y + -1)%2 = 1-y%2 := by omega
    rcases ha with rfl|rfl|rfl|rfl <;> by_cases h : (x,y) ∈ B <;>
      simp only [moment,bonus,moveAnt,h,if_true,if_false,neg_zero,neg_neg,add_zero,one_ne_zero,
        show (-1:ℤ) ≠ 0 by decide, up, dn] <;>
      obtain ⟨k,rfl|rfl⟩ := e <;>
      simp only [show 2*k%2=0 by omega,show (2*k+1)%2=1 by omega] <;>
      ring_nf <;> omega

  have moment_both {p q : Cell} (hp : (p.1+p.2)%2 = 0) (hq : (q.1+q.2)%2 = 1)
      (he : Even (p.2-q.2).natAbs) (n : ℕ) :
      let s := step^[n] (initial p q)
      bonus s.first = bonus s.second ∧
      (if s.first.direction.1 = 0 then (1:ℤ) else -1) = shade s.first.position ∧
      (if s.second.direction.1 = 0 then (1:ℤ) else -1) = -shade s.second.position := by
    obtain ⟨⟨f,g,i,_⟩,⟨v,w,j,_⟩⟩ := both_phases p q n
    obtain ⟨d,hd⟩ := he
    let s := step^[n] (initial p q)
    have du : ∀ (a : Ant), (a.direction = (0,1) ∨ a.direction = (1,0) ∨
        a.direction = (0,-1) ∨ a.direction = (-1,0)) →
        (a.direction.1 = 0 ↔ a.direction.1 % 2 = 0) := by
      intro a h
      rcases h with h|h|h|h <;> norm_num [h]
    have fa := du s.first (directions p q n).1
    have fb := du s.second (directions p q n).2
    unfold s at fa fb
    have ee : (n:ℤ)/2 + ((n:ℤ)+1)/2 = n := by omega
    dsimp only
    have sum : ∀ (x y u v : ℤ), (x-u)%2 = ((n:ℤ)+1)/2%2 → (y-v)%2 = (n:ℤ)/2%2 →
        (x+y)%2 = ((u+v)+(n:ℤ))%2 := by
      intro x y u v hx hy
      omega
    have st := sum _ _ _ _ f g
    have su := sum _ _ _ _ v w
    unfold bonus shade
    refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega


  have mixed_conserved {p q : Cell} (hp : (p.1+p.2)%2 = 0) (hq : (q.1+q.2)%2 = 1)
      (ho : Odd (p.1-q.1).natAbs) (he : Even (p.2-q.2).natAbs) (n : ℕ) :
      let s := step^[n] (initial p q)
      (moment s.first - moment s.second - ∑ z ∈ s.black, mass z) % 4 =
        (moment ⟨p,(0,1)⟩ - moment ⟨q,(0,1)⟩) % 4 := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      let s := step^[n] (initial p q)
      have ne : s.first.position ≠ s.second.position := distinct ho n
      have ht : s.second.position ∈ toggle s.black s.first.position ↔ s.second.position ∈ s.black := by
        by_cases h : s.first.position ∈ s.black <;> simp [toggle,h,Ne.symm ne]
      obtain ⟨hbonus,hf,hs⟩ := moment_both hp hq he n
      have x := moment_law s.first s.black (directions p q n).1
      have y := moment_law s.second s.black (directions p q n).2
      rw [hf] at x
      rw [hs,← hbonus] at y
      rw [Function.iterate_succ_apply']
      change (moment (moveAnt s.black s.first) - moment (moveAnt s.black s.second) -
        ∑ z ∈ toggle (toggle s.black s.first.position) s.second.position, mass z) % 4 = _
      rw [weight_toggle,weight_toggle,if_congr ht rfl rfl]
      change (moment s.first - moment s.second - ∑ z ∈ s.black, mass z) % 4 = _ at ih
      change moment (moveAnt s.black s.first) % 4 = (moment s.first + bonus s.first +
        shade s.first.position * (if s.first.position ∈ s.black then
          -(s.first.position.1*s.first.position.2) else s.first.position.1*s.first.position.2)) % 4 at x
      change moment (moveAnt s.black s.second) % 4 = (moment s.second + bonus s.first +
        -shade s.second.position * (if s.second.position ∈ s.black then
          -(s.second.position.1*s.second.position.2) else s.second.position.1*s.second.position.2)) % 4 at y
      have mm : ∀ z : Cell, (if z ∈ s.black then -mass z else mass z) =
          shade z * (if z ∈ s.black then -(z.1*z.2) else z.1*z.2) := by
        intro z
        by_cases h : z ∈ s.black <;> simp [mass,h]
      rw [mm,mm]
      rw [neg_mul] at y
      omega
  let s := step^[n] (initial (0,0) (x,y))
  have ho' : Odd (((0,0):Cell).1-((x,y):Cell).1).natAbs := by simpa using ho
  have he' : Even (((0,0):Cell).2-((x,y):Cell).2).natAbs := by simpa using he
  have con : ∀ row j, (charge row j s.first + charge row j s.second) % 4 =
      (charge row j ⟨(0,0),(0,1)⟩ + charge row j ⟨(x,y),(0,1)⟩) % 4 := by
    intro row j
    have g := conserved ho' n row j
    dsimp only at g
    rw [hb,Finset.sum_empty,zero_add] at g
    exact g
  obtain ⟨⟨a,b,_⟩,⟨c,d,_⟩⟩ := both_phases (0,0) (x,y) n
  have hu := upright (0,0) (x,y) hn
  have l : ((n:ℤ)+1)/2%2 = 0 := by omega
  have m : (n:ℤ)/2%2 = 0 := by omega
  rw [l] at a c
  rw [m] at b d
  obtain ⟨fx,sx⟩ := match_columns (s := s) ho' hu.1 hu.2 a c (con false)
  obtain ⟨fd,sd⟩ := match_headings (s := s) ho' hu.1 hu.2 fx sx b d (con false)
  refine ⟨fx,sx,fd,sd,?_⟩
  have row := con true
  simp only [at_row _ _ fd,at_row _ _ sd,at_row ⟨(0,0),(0,1)⟩ _ rfl,
    at_row ⟨(x,y),(0,1)⟩ _ rfl] at row
  rcases row_interval _ _ _ _ row with ⟨g,h⟩|h|⟨g,h⟩
  · exact Or.inl ⟨g.symm,h⟩
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨g,h,?_⟩)
  obtain ⟨j,hj⟩ := ho
  obtain ⟨k,hk⟩ := he
  have mix := mixed_conserved (by decide) (by dsimp; omega) ho' he' n
  change (moment s.first - moment s.second - ∑ z ∈ s.black, mass z) % 4 = _ at mix
  change s.black = ∅ at hb
  have yy : y%2 = 0 := by omega
  simp only [hb,Finset.sum_empty,sub_zero,moment,fd,sd,fx,sx,g,h,yy,if_true,
      zero_mul,mul_zero,neg_one_mul,Int.zero_emod,add_zero,zero_sub,neg_neg] at mix
  have mod : x*y%4 = 0 := by omega
  rw [Int.mul_emod] at mod
  have dx : x%4 = 1 ∨ x%4 = 3 := by omega
  rcases dx with e|e <;> rw [e] at mod <;> omega

/- A mirror at time n is equivalent to a labelled return at time 2n. -/
theorem mirror_criterion (x y : ℤ) (ho : Odd x.natAbs) (n : ℕ) :
    let s := step^[n] (initial (0,0) (x,y))
    let c : Cell := (x,y-1)
    (s.black.image (fun z => c-z) = s.black ∧ s.first.direction = s.second.direction ∧
      s.first.position + s.second.position = c + s.first.direction) ↔
    step^[n+n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
  let c : Cell := (x,y-1)
  let S := initial (0,0) (x,y)
  let turn (u : Configuration) : Configuration :=
    ⟨u.black.image (fun z => c-z),⟨c-u.first.position,-u.first.direction⟩,
      ⟨c-u.second.position,-u.second.direction⟩⟩
  let rv (u : Configuration) : Configuration :=
    ⟨u.black,⟨u.second.position-u.second.direction,-u.second.direction⟩,
      ⟨u.first.position-u.first.direction,-u.first.direction⟩⟩
  have twiceTurn : ∀ u, turn (turn u) = u := by
    rintro ⟨B,⟨p,d⟩,⟨q,e⟩⟩
    simp [turn,Finset.image_image]
  have base : rv S = turn S := by
    simp [S,rv,turn,initial,c]
  have law : ∀ t, step^[t] (turn S) = turn (step^[t] S) := by
    intro t
    have b : turn S = ⟨∅,⟨c-(0,0),(0,-1)⟩,⟨c-(x,y),(0,-1)⟩⟩ :=
      conf_eq (by simp [S,turn,initial]) rfl rfl
    rw [b]
    exact rotate_path (0,0) (x,y) c t
  have e : ∀ (u : Configuration), (u.black.image (fun z => c-z) = u.black ∧
      u.first.direction = u.second.direction ∧ u.first.position + u.second.position =
        c + u.first.direction) ↔ turn u = rv u := by
    intro u
    constructor
    · rintro ⟨hb,hd,hp⟩
      simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at hp
      refine conf_eq hb ?_ ?_
      · change Ant.mk (c-u.first.position) (-u.first.direction) =
          Ant.mk (u.second.position-u.second.direction) (-u.second.direction)
        rw [← hd]
        congr 1
        exact Prod.ext (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega)
      · change Ant.mk (c-u.second.position) (-u.second.direction) =
          Ant.mk (u.first.position-u.first.direction) (-u.first.direction)
        rw [← hd]
        congr 1
        exact Prod.ext (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega)
    · intro h
      have hf := congrArg Configuration.first h
      simp only [turn,rv,Ant.mk.injEq,neg_inj] at hf
      refine ⟨congrArg Configuration.black h,hf.2,?_⟩
      rw [← hf.2] at hf
      simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at hf
      exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
  have hp : Odd (((0,0):Cell).1-((x,y):Cell).1).natAbs := by simpa using ho
  change (_ ∧ _ ∧ _) ↔ step^[n+n] S = S
  rw [e]
  constructor
  · intro h
    have j : step^[n] (rv (step^[n] S)) = rv S := reflect_segment hp 0 n
    rw [← h,← law,← Function.iterate_add_apply,law,base] at j
    exact (twiceTurn _).symm.trans ((congrArg turn j).trans (twiceTurn _))
  · intro h
    have j : step^[n] (rv (step^[n+n] S)) = rv (step^[n] S) := reflect_segment hp n n
    rw [h,base,law] at j
    exact j

/- Translation drift and the only possible intermediate blank. -/
theorem no_drift {p q : Cell} {T t : ℕ} (ht : 0 < T)
    (h : step^[T] (initial p q) = initial p q)
    (v : ℤ) (g : step^[t] (initial p q) = initial (p.1,p.2+v) (q.1,q.2+v)) :
    v = 0 := by
  have along : ∀ k : ℕ, step^[t*k] (initial p q) =
      initial (p.1,p.2+(k:ℤ)*v) (q.1,q.2+(k:ℤ)*v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih]
      have shift := translate_blank (0,-(k:ℤ)*v) g
      have g0 : ∀ a : Cell, a - (0,-(k:ℤ)*v) = (a.1,a.2+(k:ℤ)*v) := by
        intro a
        exact Prod.ext (by simp) (by simp)
      rw [g0,g0,g0,g0] at shift
      rw [shift]
      simp only [Nat.cast_succ]
      congr 2 <;> ring
  have same := periodic_extension h t 0
  rw [Nat.add_zero,Nat.mul_comm,along] at same
  have f := congrArg (fun z : Configuration => z.first.position.2) same
  change p.2 + (T:ℤ)*v = p.2 at f
  have hz : (T:ℤ)*v = 0 := by omega
  exact (mul_eq_zero.mp hz).resolve_left (by omega)

theorem empty_mirror (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs)
    {T i : ℕ} (hleast : IsLeast {t | 0 < t ∧ Returns (0,0) (x,y) t} T)
    (hp : 0 < i) (hi : i < T) (hm : i%4 = 0)
    (hb : (step^[i] (initial (0,0) (x,y))).black = ∅) :
    y ≠ 0 ∧ y%4 = 0 ∧ step^[i] (initial (0,0) (x,y)) = initial (0,y) (x,0) ∧
      step^[i] (initial (0,y) (x,0)) = initial (0,0) (x,y) := by
  let s := step^[i] (initial (0,0) (x,y))
  have hox : Odd (((0,0):Cell).1-((x,y):Cell).1).natAbs := by simpa using ho
  have hey : Even (((0,0):Cell).2-((x,y):Cell).2).natAbs := by simpa using he
  have hf := (return_phase hox hey hleast.1.2).2
  have diff : s ≠ initial (0,0) (x,y) := by
    intro eq
    have ht : T ≤ i := hleast.2 ⟨hp,(returns_form _ _ i).mpr (Or.inl eq)⟩
    omega
  obtain ⟨f,g,d,e,rows⟩ := blank_structure x y ho he hm hb
  have frame : s = initial (0,s.first.position.2) (x,s.second.position.2) := by
    refine conf_eq hb ?_ ?_
    · change s.first = Ant.mk (0, s.first.position.2) (0,1)
      exact congrArg₂ Ant.mk (Prod.ext f rfl : s.first.position = (0,s.first.position.2)) d
    · change s.second = Ant.mk (x, s.second.position.2) (0,1)
      exact congrArg₂ Ant.mk (Prod.ext g rfl : s.second.position = (x,s.second.position.2)) e
  rcases rows with ⟨hy,hg⟩|⟨hy,hg⟩|⟨hy,hg,hm'⟩
  · change s.first.position.2 = s.second.position.2 at hg
    have hz : s.first.position.2 = 0 := by
      apply no_drift hleast.1.1 hf (t := i)
      change s = _
      refine frame.trans ?_
      simp [hy,hg]
    have ht : s.second.position.2 = y := by omega
    exact (diff (frame.trans (by rw [hz,ht]))).elim
  · exact (diff (frame.trans (by rw [hy,hg]))).elim
  have sw : step^[i] (initial (0,0) (x,y)) = initial (0,y) (x,0) :=
    frame.trans (by rw [hy,hg])
  have hn : y ≠ 0 := by
    intro h
    apply diff
    exact sw.trans (by rw [h])
  have period : step^[i+i] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
    apply (mirror_criterion x y ho i).mp
    rw [sw]
    simp [initial]
  rw [Function.iterate_add_apply,sw] at period
  exact ⟨hn,hm',sw,period⟩

/- Reduction for the remaining normalized offsets. -/
theorem oriented (h₁ : H1) (h₂ : H2) (x y : ℤ) (hx : 0 < x) (ho : Odd x.natAbs)
    (he : Even y.natAbs) (T : ℕ) (h : IsLeast {t | 0 < t ∧ Returns (0,0) (x,y) t} T) :
    ∃ k : ℕ, T = 4*(2*k+1) := by
  by_cases near : x.natAbs + y.natAbs ≤ 9
  · exact short_result x y hx ho he near T h
  have far : 11 ≤ x.natAbs + y.natAbs := by
    obtain ⟨m,hm⟩ := ho
    obtain ⟨n,hn⟩ := he
    omega
  have hox : Odd (((0,0):Cell).1-((x,y):Cell).1).natAbs := by simpa using ho
  have hey : Even (((0,0):Cell).2-((x,y):Cell).2).natAbs := by simpa using he
  obtain ⟨ht,hr⟩ := return_phase hox hey h.1.2
  by_cases good : T % 8 = 4
  · exact ⟨T/8, by omega⟩
  let n := T/8
  have te : T = 8*n := by unfold n; omega
  have tn := h.1.1
  have hn : 0 < n := by omega
  have clean : ∀ j : ℕ, 0 < j → j ≤ n →
      (step^[4*j] (initial (0,0) (x,y))).black ≠ ∅ := by
    intro j hj hu hb
    obtain ⟨hy,hm,sw,rev⟩ := empty_mirror x y ho he h (i := 4*j)
      (by omega) (by omega) (by omega) hb
    rcases lt_or_gt_of_ne hy with hlt|hgt
    · exact h₁ x y hx ho hlt hm far j hj sw
    · have eq := translate_blank (0,y) rev
      have u : ((0,y):Cell)-(0,y) = (0,0) := sub_self _
      have v : ((x,0):Cell)-(0,y) = (x,-y) := by simp
      have w : ((0,0):Cell)-(0,y) = (0,-y) := by simp
      have z : ((x,y):Cell)-(0,y) = (x,0) := by simp
      rw [u,v,w,z] at eq
      exact h₁ x (-y) hx ho (by omega) (by omega) (by simpa using far) j hj eq
  have safe : ∀ i ≤ 2*n, (step^[i] (initial (0,0) (x,y))).first ≠
      ⟨(step^[i] (initial (0,0) (x,y))).second.position -
        (step^[i] (initial (0,0) (x,y))).second.direction,
        -(step^[i] (initial (0,0) (x,y))).second.direction⟩ := by
    intro i _ hm
    exact good (meet_mod hox hey h hm).1
  have e : step^[4*n+4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
    rwa [show 4*n+4*n = T by omega]
  obtain ⟨k,hk,hlt,hm⟩ := h₂ x y hx ho he far n hn safe clean
    ((mirror_criterion x y ho (4*n)).mpr e)
  have hg := (mirror_criterion x y ho k).mp hm
  have hle : T ≤ k+k := h.2 ⟨by omega,(returns_form _ _ _).mpr (Or.inl hg)⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_404618.main := by
  intro h₁ h₂ p q ho he T h
  rcases lt_or_ge p.1 q.1 with hlt|hge
  · exact oriented h₁ h₂ _ _ (by exact sub_pos.mpr hlt)
      (by rwa [← neg_sub p.1 q.1, Int.natAbs_neg])
      (by rwa [← neg_sub p.2 q.2, Int.natAbs_neg]) T (translate_least h)
  · have hx : 0 < p.1-q.1 := by obtain ⟨m,hm⟩ := ho; omega
    exact oriented h₁ h₂ _ _ hx ho he T (translate_least (swap_least h))

end OMA.R_mo_404618_R3
