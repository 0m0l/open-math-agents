import OMAStatements.S_arxiv_2004_00516

/-!
# A counterexample to the all-powers bound in Olukoya, Conjecture 3.10

Credit: @FahadSirafy
Source: https://arxiv.org/abs/2004.00516v1

We construct a one-letter synchronizing transducer with 85 states over
2048 letters. Every state is forced and permutes the alphabet. The machine
has infinite order, but the minimized core of its sixth power has at most
five states. This refutes the conjunction in the formal statement. The
separate asymptotic exponential-growth question is left open by this argument.

Each letter has a phase modulo 512, a data bit and an auxiliary bit.
The data bit controls a short transmission window. Six consecutive gates
telescope to one of five actions. Over a half-cycle the interaction of
two involutions transmits a bit to the next site, permitting unbounded
propagation. Everything below is proved on finite input words.
-/

namespace OMA.S_arxiv_2004_00516.Mealy.Boundary

variable {n : ℕ} {Q R : Type} (A : Mealy n Q) (B : Mealy n R)

theorem read_length (p : Q) (x : List (Fin n)) :
    (A.read p x).length = x.length := by
  induction x generalizing p with
  | nil => rfl
  | cons c x ih => simp [read, ih]

theorem read_append (p : Q) (x y : List (Fin n)) :
    A.read p (x ++ y) = A.read p x ++ A.read (x.foldl A.step p) y := by
  induction x generalizing p with
  | nil => rfl
  | cons c x ih => simp [read, ih]

theorem cascade_read (p : Q) (q : R) (x : List (Fin n)) :
    (A.cascade B).read (p, q) x = B.read q (A.read p x) := by
  induction x generalizing p q with
  | nil => rfl
  | cons c x ih => simp only [read, cascade, List.cons.injEq, true_and]; exact ih _ _

theorem cascade_end (p : Q) (q : R) (x : List (Fin n)) :
    x.foldl (A.cascade B).step (p, q) =
      (x.foldl A.step p, (A.read p x).foldl B.step q) := by
  induction x generalizing p q with
  | nil => rfl
  | cons c x ih => exact ih (A.step p c) (B.step q (A.emit p c))

theorem cascade_sync (ha : A.StronglySynchronizing) (hb : B.StronglySynchronizing) :
    (A.cascade B).StronglySynchronizing := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨a + b, ?_⟩
  rintro w hw ⟨p, q⟩ ⟨r, s⟩
  let u := w.take a
  let v := w.drop a
  have hu : u.length = a := by simp [u, hw]
  have hv : v.length = b := by simp [v, hw]
  have he : w = u ++ v := (List.take_append_drop a w).symm
  rw [he, List.foldl_append, List.foldl_append, cascade_end, cascade_end, ha u hu p r,
      cascade_end, cascade_end]
  exact Prod.ext rfl (hb _ ((read_length A _ v).trans hv) _ _)

theorem power_sync (h : A.StronglySynchronizing) (m : ℕ) :
    (A.power m).StronglySynchronizing := by
  induction m with
  | zero => exact ⟨0, fun _ _ p q => by cases p; cases q; rfl⟩
  | succ m ih => exact cascade_sync _ _ h ih

end OMA.S_arxiv_2004_00516.Mealy.Boundary

namespace OMA.S_arxiv_2004_00516.Mealy.Growth

open Boundary
variable {n : ℕ} {Q : Type} (A : Mealy n Q)

def splitAt (j : ℕ) :
    (i : ℕ) → PowerStates Q (j+i) → PowerStates Q i × PowerStates Q j
  | 0, p => ((), p)
  | i+1, p => ((p.1, (splitAt j i p.2).1), (splitAt j i p.2).2)

lemma split_onto (j i : ℕ) : Function.Surjective (splitAt (Q := Q) j i) := by
  induction i with
  | zero =>
    rintro ⟨x,y⟩
    exact ⟨y, Prod.ext (Subsingleton.elim (α := Unit) _ _) rfl⟩
  | succ i ih =>
    rintro ⟨x,y⟩
    obtain ⟨p,hp⟩ := ih (x.2,y)
    refine ⟨(x.1,p), ?_⟩
    change ((x.1, (splitAt j i p).1), (splitAt j i p).2) = (x, y)
    rw [hp]
    rfl

lemma split_read (j i : ℕ) (p : PowerStates Q (j+i)) (x : List (Fin n)) :
    (A.power (j+i)).read p x =
      (A.power j).read (splitAt j i p).2 ((A.power i).read (splitAt j i p).1 x) := by
  induction i generalizing x with
  | zero =>
    have hx : (A.power 0).read () x = x := by
      induction x with
      | nil => rfl
      | cons a w ih => exact congrArg (List.cons a) ih
    rw [splitAt]
    exact congrArg ((A.power j).read p) hx.symm
  | succ i ih =>
    change (A.cascade (A.power (j+i))).read (p.1,p.2) x =
      (A.power j).read (splitAt j i p.2).2
        ((A.cascade (A.power i)).read (p.1,(splitAt j i p.2).1) x)
    rw [cascade_read, cascade_read, ih]

end OMA.S_arxiv_2004_00516.Mealy.Growth

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

variable {n : ℕ} {Q : Type}

def drive (A : Mealy n Q) (f : ℕ → Q) (x : Fin n) : ℕ → Fin n
  | 0 => x
  | t+1 => A.emit (f t) (drive A f x t)

abbrev Bits := Bool × Bool
abbrev Gate := Equiv.Perm Bits

end OMA.S_arxiv_2004_00516.Mealy.Pulse

/-! ## Five actions suffice for the sixth power

A single input determines the entire six-state tuple reached in the
cascade. Its action on the next letter depends only on a tag. After that
letter, the new tuple is again independent of the starting state.
-/

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

variable {n : ℕ} {Q : Type}

private def packet (f : ℕ → Q) : (m : ℕ) → PowerStates Q m
  | 0 => ()
  | m+1 => (f 0, packet (fun i => f (i+1)) m)

private lemma step_packet (A : Mealy n Q) (future : Fin n → ℕ → Q)
    (reset : ∀ p x, A.step p x = future x 0)
    (next : ∀ p x t, t < 5 → future (A.emit p x) t = future x (t+1))
    (m : ℕ) (hm : m ≤ 6) (p : PowerStates Q m) (x : Fin n) (f : ℕ → Q)
    (he : ∀ i < m, future x i = f i) :
    (A.power m).step p x = packet f m := by
  induction m generalizing x f with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ m ih =>
    change (A.step p.1 x, (A.power m).step p.2 (A.emit p.1 x)) =
      (f 0, packet (fun i => f (i+1)) m)
    refine Prod.ext ((reset _ _).trans (he 0 (Nat.zero_lt_succ m))) ?_
    refine ih (by omega) p.2 _ _ (fun i hi => ?_)
    exact (next _ _ i (by omega)).trans (he (i+1) (Nat.succ_lt_succ hi))

theorem small {n : ℕ} {Q : Type} [Nonempty Q] [Finite Q] (A : Mealy n Q)
    (future : Fin n → ℕ → Q) (tag : Fin n → Fin 5) (out : Fin 5 → Fin n → Fin n)
    (reset : ∀ p x, A.step p x = future x 0)
    (next : ∀ p x t, t < 5 → future (A.emit p x) t = future x (t+1))
    (act : ∀ x y, drive A (future x) y 6 = out (tag x) y) :
    (A.power 6).minCoreSize ≤ 5 := by
  let B := A.power 6
  let state := fun x => packet (future x) 6
  have step (p : PowerStates Q 6) (x : Fin n) : B.step p x = state x :=
    step_packet A future reset next 6 le_rfl p x _ (fun _ _ => rfl)
  have last (w : List (Fin n)) (x : Fin n) :
      ∃ y, w.foldl B.step (state x) = state y := by
    induction w generalizing x with
    | nil => exact ⟨x,rfl⟩
    | cons a w ih =>
      rw [List.foldl_cons,step]
      exact ih a
  have head (p : PowerStates Q 6) (hp : B.Forced p) :
      ∃ i, ∀ y, B.emit p y = out i y := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨x⟩ := hn
      obtain ⟨w,hw⟩ := hp
      obtain ⟨a,ha⟩ := last w x
      have ep : p = state a := (hw _).symm.trans ha
      rw [ep]
      exact ⟨tag a,act a⟩
    · exact ⟨0,fun y => (hn ⟨y⟩).elim⟩
  let F (i : Fin 5) (w : List (Fin n)) :=
    match w with
    | [] => []
    | a :: v => out i a :: B.read (state a) v
  have sub : Set.range (fun p : {p // B.Forced p} => B.read p.val) ⊆ Set.range F := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨i,hi⟩ := head p.val p.property
    refine ⟨i,?_⟩
    funext w
    cases w with
    | nil => rfl
    | cons a v =>
      change out i a :: B.read (state a) v = B.emit p.val a :: B.read (B.step p.val a) v
      rw [hi,step]
  unfold minCoreSize
  rw [Nat.card_coe_set_eq]
  apply le_trans (Set.ncard_le_ncard sub (Set.finite_range F))
  have hcard := Nat.card_le_card_of_surjective (Set.rangeFactorization F) Set.rangeFactorization_surjective
  simpa only [Nat.card_coe_set_eq,Nat.card_fin] using hcard

end OMA.S_arxiv_2004_00516.Mealy.Pulse

/-! ## Propagation rules out finite order

Two alternating strings differ only in their first payload. One block of
K steps moves that distinction one place to the right, independently of
the boundary state. Consequently no state of a positive power can act as
the identity, since K copies of that state would preserve both strings.
-/
namespace OMA.S_arxiv_2004_00516.Mealy.Pulse
open Boundary Growth

variable {n K : ℕ} {Q : Type}

private lemma drive_tail (A : Mealy n Q) (f : ℕ → Q) (x : Fin n) (k : ℕ) :
    drive A f x (k+1) = drive A (fun t => f (t+1)) (A.emit (f 0) x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [drive,ih,drive]

/-- Reading a pair amounts to driving the second letter with the successive
transitions of the first one. -/
theorem pair_of_drive {n K : ℕ} {Q : Type} [Nonempty Q] (A : Mealy n Q)
    (x y x' y' : Fin n)
    (h : ∀ f : ℕ → Q, drive A f x K = x' ∧
      drive A (fun t => A.step (f t) (drive A f x t)) y K = y')
    (p : PowerStates Q K) : (A.power K).read p [x,y] = [x',y'] := by
  induction K generalizing x y with
  | zero =>
    have e := h (fun _ => Classical.arbitrary Q)
    exact congrArg₂ List.cons e.1 (congrArg (fun a => [a]) e.2)
  | succ k ih =>
    change (A.cascade (A.power k)).read (p.1,p.2) [x,y] = _
    rw [cascade_read,read,read,read]
    apply ih _ _
    intro f
    let g : ℕ → Q := fun t => Nat.casesOn t p.1 f
    have e := h g
    rw [drive_tail,drive_tail A (fun t => A.step (g t) (drive A g x t))] at e
    simp only [drive_tail A g x] at e
    exact e

private def blanks (tile : Bool → Bool → Fin n) : ℕ → List (Fin n)
  | 0 => []
  | 1 => [tile false false]
  | m+2 => tile false false :: tile true false :: blanks tile m

section
variable (A : Mealy n Q) (tile : Bool → Bool → Fin n)
    (hr : ∀ (p : PowerStates Q K) (b : Bool), (A.power K).read p
      [tile true b,tile false false] = [tile false b,tile true b])
include hr

private lemma pair_tail (p : PowerStates Q K) (b : Bool) (w : List (Fin n)) :
    (A.power K).read p (tile true b :: tile false false :: w) =
      tile false b :: tile true b ::
        (A.power K).read ((A.power K).step ((A.power K).step p (tile true b))
          (tile false false)) w := by
  have e := hr p b
  simp only [read,List.cons.injEq] at e
  rw [read,read,e.1,e.2.1]

private lemma zero_tail (p : PowerStates Q K) (m : ℕ) :
    (A.power K).read p (tile true false :: blanks tile m) = blanks tile (m+1) := by
  induction m using Nat.twoStepInduction generalizing p with
  | zero =>
    have e := hr p false
    simp only [read,List.cons.injEq] at e
    exact congrArg (fun x => [x]) e.1
  | one => exact hr p false
  | more m ih _ =>
    rw [blanks,pair_tail A tile hr,ih]
    rfl

private lemma advance_bit (p : PowerStates Q K) (b : Bool) (m : ℕ) :
    (A.power K).read p (tile true b :: blanks tile (m+1)) =
      tile false b :: tile true b :: blanks tile m := by
  cases m with
  | zero => exact hr p b
  | succ m => rw [blanks,pair_tail A tile hr,zero_tail A tile hr]

private lemma propagated (m : ℕ) (p : PowerStates Q (K*m)) (b : Bool) :
    ((A.power (K*m)).read p (tile true b :: blanks tile m)).drop m = [tile true b] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    revert p
    rw [Nat.mul_succ]
    intro p
    rw [split_read A (K*m) K,advance_bit A tile hr,read]
    exact ih _

end

private lemma repeat_identity (A : Mealy n Q) (m : ℕ) (p : PowerStates Q m)
    (e : ∀ w, (A.power m).read p w = w) (k : ℕ) :
    ∃ q : PowerStates Q (k*m), ∀ w, (A.power (k*m)).read q w = w := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨(),fun w => ?_⟩
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (List.cons a) ih
  | succ k ih =>
    rw [Nat.succ_mul]
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := split_onto (k*m) m (p,q)
    refine ⟨r,fun w => ?_⟩
    rw [split_read,hr]
    exact (hq _).trans (e _)

theorem infinite {n K : ℕ} {Q : Type} [Nonempty Q] (A : Mealy n Q)
    (hs : A.StronglySynchronizing) (tile : Bool → Bool → Fin n)
    (hne : tile true false ≠ tile true true)
    (hr : ∀ (p : PowerStates Q K) (b : Bool), (A.power K).read p
      [tile true b,tile false false] = [tile false b,tile true b]) :
    A.HasInfiniteOrder := by
  intro m hm
  have inhabited (j : ℕ) : Nonempty (PowerStates Q j) := by
    induction j with
    | zero => exact ⟨()⟩
    | succ j ih => exact ⟨(Classical.arbitrary Q,Classical.choice ih)⟩
  obtain ⟨d,hd⟩ := power_sync A hs m
  let w := List.replicate d (tile true false)
  let p := w.foldl (A.power m).step (Classical.choice (inhabited m))
  refine ⟨p,⟨w,fun q => hd w (List.length_replicate ..) q _⟩,?_⟩
  by_contra! hid
  obtain ⟨q,hq⟩ := repeat_identity A m p hid K
  have eq (b : Bool) := propagated A tile hr m q b
  simp only [hq] at eq
  cases m with
  | zero => omega
  | succ m =>
    have e : [tile true false] = [tile true true] := (eq false).symm.trans (eq true)
    exact hne (List.cons.inj e).1

end OMA.S_arxiv_2004_00516.Mealy.Pulse

/-! ## Four pulses and their partial products

The two gates are involutions. The first flips an auxiliary bit and
the second adds this bit to the data bit. For residue r, the first gate
is supported on six consecutive offsets j-r and the second on the six
offsets 7(j-r). Their supports meet at the single offset zero. -/
namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

def auxFlip : Gate where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

def addAux : Gate where
  toFun x := (x.1 ^^ x.2, x.2)
  invFun x := (x.1 ^^ x.2, x.2)
  left_inv x := by rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv x := by rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl

def gateU (z : ℤ) : Gate := if 0 ≤ z ∧ z < 6 then auxFlip else 1

def gateV (z : ℤ) : Gate := if 0 ≤ z ∧ z < 42 ∧ z % 7 = 0 then addAux else 1

def stage (q r : ℕ) (u v : Gate) : Gate :=
  if q = 0 then 1
  else if q ≤ 1+r then u
  else if q ≤ 7 then v*u
  else if q ≤ 8+r then u*(v*u)
  else v*(u*(v*u))

def Y (i : ℕ) (z : ℤ) : Gate :=
  stage (i/6) (i%6) (gateU (z + ↑(i%6 : ℕ))) (gateV (z + 7*↑(i%6 : ℕ)))

def label (i : ℕ) : Fin 5 :=
  if i/6 = 0 then 1
  else if i/6 = 1 + i%6 then 2
  else if i/6 = 7 then 3
  else if i/6 = 8 + i%6 then 4
  else 0

def effect (l : Fin 5) (z : ℤ) : Gate :=
  if l = 1 then gateU z
  else if l = 2 then gateV (z-6)
  else if l = 3 then gateU (z-42)
  else if l = 4 then gateV (z-48)
  else 1

end OMA.S_arxiv_2004_00516.Mealy.Pulse

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

private theorem stage_succ (q r : ℕ) (hr : r < 6) (u v : Gate) :
    stage (q+1) r u v =
      (if q = 0 then u else if q = 1+r then v else if q = 7 then u else
        if q = 8+r then v else 1) * stage q r u v := by
  by_cases h₀ : q = 0
  · subst q
    simp [stage]
  by_cases h₁ : q < 1+r
  · simp [stage, h₀, show q+1 ≤ 1+r by omega, h₁.le, h₁.ne,
      show q ≠ 7 by omega, show q ≠ 8+r by omega]
  by_cases h₂ : q = 1+r
  · simp [stage, h₂, show 1+r+1 ≤ 7 by omega]
  by_cases h₃ : q < 7
  · simp [stage, h₀, h₂, h₃.ne, h₃.le, show q ≠ 8+r by omega,
      show ¬q+1 ≤ 1+r by omega, show ¬q ≤ 1+r by omega, show q+1 ≤ 7 by omega]
  by_cases h₄ : q = 7
  · simp [stage, h₄, show 7 ≠ 1+r by omega, show ¬7 ≤ 1+r by omega, show ¬8 ≤ 1+r by omega]
  have ha : ¬q+1 ≤ 1+r := by omega
  have hb : ¬q ≤ 1+r := by omega
  have hc : ¬q+1 ≤ 7 := by omega
  have hd : ¬q ≤ 7 := by omega
  simp only [stage, h₀, h₂, h₄, ha, hb, hc, hd, Nat.succ_ne_zero, ↓reduceIte]
  split_ifs <;> first | rfl | exact one_mul _ | omega

theorem jump (i : ℕ) (z : ℤ) :
    Y (i+6) z = effect (label i) (z + ↑i) * Y i z := by
  unfold Y
  rw [show (i+6)/6 = i/6 + 1 by omega, show (i+6)%6 = i%6 by omega,
    stage_succ _ _ (by omega)]
  congr 1
  unfold label
  split
  · simp [effect, show i%6 = i by omega]
  split
  · simp [effect, show z + ↑i - 6 = z + 7 * ↑(i%6 : ℕ) by omega]
  split
  · simp [effect, show z + ↑i - 42 = z + ↑(i%6 : ℕ) by omega]
  split
  · simp [effect, show z + ↑i - 48 = z + 7 * ↑(i%6 : ℕ) by omega]
  simp [effect]

theorem startY (i : ℕ) (hi : i < 6) (z : ℤ) : Y i z = 1 := by
  simp [Y, stage, Nat.div_eq_of_lt hi]

private theorem u_invol (z : ℤ) : gateU z * gateU z = 1 := by
  unfold gateU
  split
  · ext x <;> simp [auxFlip]
  · exact one_mul _

private theorem v_invol (z : ℤ) : gateV z * gateV z = 1 := by
  unfold gateV
  split
  · apply Equiv.ext
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  · exact one_mul _

private theorem final_stage (q r : ℕ) (hq : 14 ≤ q) (hr : r < 6) (z : ℤ) :
    stage q r (gateU (z + ↑r)) (gateV (z + 7*↑r)) =
    if z = 0 then addAux * (auxFlip * (addAux * auxFlip)) else 1 := by
  simp only [stage, show q ≠ 0 by omega, show ¬q ≤ 1+r by omega,
    show ¬q ≤ 7 by omega, show ¬q ≤ 8+r by omega, ↓reduceIte]
  split
  · subst z
    have hu : 0 ≤ (0 : ℤ) + ↑r ∧ (0 : ℤ) + ↑r < 6 := by omega
    have hv : 0 ≤ (0 : ℤ) + 7*↑r ∧ (0 : ℤ) + 7*↑r < 42 ∧
        ((0 : ℤ) + 7*↑r)%7 = 0 := by omega
    rw [gateU, gateV, if_pos hu, if_pos hv]
  · by_cases hu : 0 ≤ z + ↑r ∧ z + ↑r < 6
    · have hv : gateV (z + 7*↑r) = 1 := if_neg (by omega)
      rw [hv, one_mul, one_mul, u_invol]
    · have h : gateU (z + ↑r) = 1 := if_neg hu
      rw [h, one_mul, mul_one, v_invol]

theorem stopY (i : ℕ) (hi : 84 ≤ i) (z : ℤ) : Y i z = Y 84 z := by
  unfold Y
  rw [final_stage _ _ (by omega) (by omega), final_stage _ _ (by omega) (by omega)]

theorem flipY (b : Bool) : Y 84 0 (false,b) = (true,b) := by
  cases b <;> rfl

theorem clearY (i : ℕ) (z : ℤ) (h : z < -35 ∨ 35 < z) : Y i z = 1 := by
  have hu : gateU (z + ↑(i%6 : ℕ)) = 1 := if_neg (by omega)
  have hv : gateV (z + 7*↑(i%6 : ℕ)) = 1 := if_neg (by omega)
  rw [Y, hu, hv]
  simp [stage]

end OMA.S_arxiv_2004_00516.Mealy.Pulse

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

noncomputable section

abbrev Letter := Fin 2048
abbrev State := Fin 85

def codes : (Fin 512 × Bits) ≃ Letter :=
  Fintype.equivFinOfCardEq (by simp [Bits])

def pack (p : ℕ) (b : Bits) : Letter := codes (⟨p % 512, Nat.mod_lt _ (by decide)⟩, b)
def phase (x : Letter) : ℕ := (codes.symm x).1.val
def bits (x : Letter) : Bits := (codes.symm x).2

def hot (p : ℕ) (b : Bits) : State :=
  if h : p < 84 ∧ b.1 = true then ⟨p, by omega⟩ else ⟨84, by decide⟩

def future (x : Letter) (t : ℕ) : State := hot ((phase x + t) % 512) (bits x)

def tick (i p : ℕ) : Gate :=
  let z : ℤ := (p : ℤ) - 256 - (i : ℤ)
  Y (i+1) z * (Y i z)⁻¹

def machine : Mealy 2048 State where
  step _ x := future x 0
  emit q x := pack (phase x + 1) (tick q.val (phase x) (bits x))

theorem phase_pack (p : ℕ) (b : Bits) : phase (pack p b) = p % 512 := by
  simp [phase, pack]

theorem bits_pack (p : ℕ) (b : Bits) : bits (pack p b) = b := by
  simp [bits, pack]

theorem phase_lt (x : Letter) : phase x < 512 := (codes.symm x).1.isLt

theorem unpack (x : Letter) : pack (phase x) (bits x) = x := by
  simp only [pack, Nat.mod_eq_of_lt (phase_lt x)]
  exact codes.apply_symm_apply x

theorem emit_pack (q : State) (p : ℕ) (b : Bits) :
    machine.emit q (pack p b) = pack (p%512 + 1) (tick q.val (p%512) b) := by
  simp only [machine,phase_pack,bits_pack]

theorem future_pack (p : ℕ) (b : Bits) (t : ℕ) :
    future (pack p b) t = hot ((p+t)%512) b := by
  simp only [future,phase_pack,bits_pack,Nat.mod_add_mod]

end
end OMA.S_arxiv_2004_00516.Mealy.Pulse

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

theorem permutes (q : State) : Function.Bijective (machine.emit q) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have hp := congrArg phase h
  have hb := congrArg bits h
  simp only [machine, phase_pack] at hp
  simp only [machine, bits_pack] at hb
  have hxy : phase x = phase y := by
    have := phase_lt x
    have := phase_lt y
    omega
  rw [hxy] at hb
  have e := (tick q.val (phase y)).injective hb
  exact (unpack x).symm.trans ((congrArg₂ pack hxy e).trans (unpack y))

theorem sync : machine.StronglySynchronizing := by
  refine ⟨1, ?_⟩
  intro w hw p q
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
  rfl

theorem all_forced (q : State) : machine.Forced q := by
  refine ⟨[pack q.val (true, false)], ?_⟩
  intro p
  change future (pack q.val (true, false)) 0 = q
  rw [future_pack, Nat.add_zero, Nat.mod_eq_of_lt (show q.val < 512 by omega)]
  unfold hot
  split
  · rfl
  · rename_i h
    simp at h
    apply Fin.ext
    simp
    omega

/-- During the five updates following a step, changes to the bits can
only occur outside the phase range that selects an active state. -/
theorem guarded (q : State) (x : Letter) (t : ℕ) (ht : t < 5) :
    future (machine.emit q x) t = future x (t+1) := by
  change future (pack (phase x + 1) (tick q.val (phase x) (bits x))) t = _
  rw [future_pack, show phase x + 1 + t = phase x + (t+1) by omega]
  unfold future
  by_cases h : (phase x + (t+1)) % 512 < 84
  · have hz : (phase x : ℤ) - 256 - q.val < -35 ∨ 35 < (phase x : ℤ) - 256 - q.val := by
      have := phase_lt x
      omega
    simp [tick, clearY _ _ hz]
  · simp [hot, h]

end OMA.S_arxiv_2004_00516.Mealy.Pulse

/-! ## A six-step window

Use the value 84 to start an inactive window. The actual state can wrap
around to 0, ..., 4 near the end of this window, but those transitions
still have trivial gates. The nontrivial gates telescope in the frame
of the two phases moving together.
-/

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse

noncomputable section

def index (x : Letter) : ℕ := (future x 0).val
def tag (x : Letter) : Fin 5 := label (index x)
def output (l : Fin 5) (y : Letter) : Letter :=
  pack (phase y + 6) (effect l (↑(phase y) - 256) (bits y))

private theorem late_tick (i p : ℕ) (h : 84 ≤ i) : tick i p = 1 := by
  unfold tick
  dsimp only
  rw [stopY (i+1) (by omega),stopY i h,mul_inv_cancel]

private theorem early_tick (i p : ℕ) (h : i < 5) : tick i p = 1 := by
  simp [tick,startY (i+1) (by omega),startY i (by omega)]

private theorem align (x : Letter) (t p : ℕ) (ht : t < 6) :
    tick (future x t).val p = tick (index x+t) p := by
  have hx := phase_lt x
  simp only [index, future, Nat.add_zero, Nat.mod_eq_of_lt hx, hot]
  split
  · rename_i h
    split
    · dsimp only
      congr 1
      omega
    · rename_i hn
      have hh : 84 ≤ phase x := by
        by_contra! h'
        exact hn ⟨h',h.2⟩
      dsimp only
      rw [early_tick _ _ (by omega),late_tick _ _ (by omega)]
  · rename_i h
    split
    · rename_i he
      have hh : 84 ≤ (phase x + t) % 512 := by
        by_contra! h'
        exact h ⟨h',he.2⟩
      dsimp only
      rw [late_tick _ _ (by omega),late_tick _ _ (by omega)]
    · dsimp only
      rw [late_tick _ _ (by omega),late_tick _ _ (by omega)]

private theorem frame_tick (i p t : ℕ) (hi : i ≤ 84) (hp : p < 512) (ht : t < 6) :
    tick (i+t) ((p+t)%512) =
      Y (i+t+1) ((p:ℤ)-256-i) * (Y (i+t) ((p:ℤ)-256-i))⁻¹ := by
  unfold tick
  dsimp only
  by_cases h : p + t < 512
  · rw [Nat.mod_eq_of_lt h, show (↑(p+t : ℕ) : ℤ) - 256 - ↑(i+t : ℕ) =
        (p:ℤ) - 256 - i by omega]
  · have a : (↑((p+t)%512 : ℕ) : ℤ) - 256 - ↑(i+t : ℕ) < -35 ∨
        35 < (↑((p+t)%512 : ℕ) : ℤ) - 256 - ↑(i+t : ℕ) := by omega
    have b : (p:ℤ) - 256 - i < -35 ∨ 35 < (p:ℤ) - 256 - i := by omega
    simp only [clearY _ _ a, clearY _ _ b]

private theorem pack_mod_shift (p : ℕ) (b : Bits) :
    pack (p%512+1) b = pack (p+1) b := by
  simp only [pack,Nat.mod_add_mod]

private theorem window (x y : Letter) (t : ℕ) (ht : t ≤ 6) :
    drive machine (future x) y t =
      pack (phase y + t)
        ((Y (index x + t) (↑(phase y) - 256 - ↑(index x)) *
         (Y (index x) (↑(phase y) - 256 - ↑(index x)))⁻¹) (bits y)) := by
  induction t with
  | zero =>
    simp only [drive,Nat.add_zero,mul_inv_cancel,Equiv.Perm.one_apply,unpack]
  | succ t ih =>
    have hi : index x ≤ 84 := Nat.le_of_lt_succ (future x 0).isLt
    rw [drive, ih (by omega), emit_pack,pack_mod_shift,align x t _ ht,
        frame_tick _ _ _ hi (phase_lt y) ht]
    rw [← Equiv.Perm.mul_apply, mul_assoc, inv_mul_cancel_left]
    rfl

theorem action (x y : Letter) :
    drive machine (future x) y 6 = output (tag x) y := by
  rw [window _ _ _ le_rfl, jump, mul_assoc, mul_inv_cancel, mul_one, sub_add_cancel]
  rfl

theorem six : (machine.power 6).minCoreSize ≤ 5 :=
  small machine future tag output (fun _ _ => rfl) guarded action

end
end OMA.S_arxiv_2004_00516.Mealy.Pulse

/-! ## One block transmits a bit

The phases 400 and 144 exchange places after 256 ticks. The leading
letter never visits a phase that a gate can change. Its transmission
window is the interval from tick 112 up to, but excluding, tick 196.
During that window the relative offset at the second letter is zero.
-/

namespace OMA.S_arxiv_2004_00516.Mealy.Pulse
noncomputable section

def tile (u b : Bool) : Letter := pack (if u then 400 else 144) (b,false)

theorem tile_ne : tile true false ≠ tile true true := by
  intro e
  have h := congrArg bits e
  simp [tile,bits_pack] at h

private theorem lead (f : ℕ → State) (b : Bool) (t : ℕ) (ht : t ≤ 256) :
    drive machine f (tile true b) t = pack (400+t) (b,false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,ih (by omega),emit_pack]
    have hq := (f t).isLt
    have low : ((400 + t) % 512 : ℕ) < 144 ∨ 400 ≤ (400 + t) % 512 := by omega
    have off : tick (f t).val ((400+t)%512) = 1 := by
      unfold tick
      dsimp only
      rw [clearY _ _ (by omega),clearY _ _ (by omega),inv_one,one_mul]
    rw [off, Equiv.Perm.one_apply]
    simp only [pack, Nat.mod_add_mod, Nat.add_assoc]

private def signal (b : Bool) (t : ℕ) : Gate := if b then Y (t-112) 0 else 1

private theorem idle_tick (p : ℕ) : tick 84 p = 1 := by
  unfold tick
  dsimp only
  rw [stopY 85 (by decide),mul_inv_cancel]

private theorem receive (t : ℕ) (ht : t < 256) (b : Bool) :
    tick (hot ((400+t)%512) (b,false)).val (144+t) * signal b t =
      signal b (t+1) := by
  cases b with
  | false =>
    simp only [hot, Bool.false_eq_true, and_false, ↓reduceDIte, idle_tick, one_mul]
    rfl
  | true =>
    simp only [signal, if_true]
    by_cases he : t < 112
    · have h : ¬(400+t)%512 < 84 := by omega
      simp only [hot, and_true, h, ↓reduceDIte,
        idle_tick, one_mul, show t-112 = 0 by omega, show t+1-112 = 0 by omega]
    by_cases hl : 196 ≤ t
    · have cold : hot ((400+t)%512) (true,false) = ⟨84, by decide⟩ := by
        unfold hot
        rw [dif_neg (by omega)]
      rw [cold, idle_tick, one_mul, stopY _ (by omega), stopY (t+1-112) (by omega)]
    have active : (hot ((400+t)%512) (true,false)).val = t-112 := by
      rw [hot, dif_pos ⟨by omega,rfl⟩]
      dsimp only
      omega
    rw [active]
    have z : (↑(144+t : ℕ) : ℤ) - 256 - ↑(t-112 : ℕ) = 0 := by omega
    unfold tick
    dsimp only
    rw [z,inv_mul_cancel_right,show t-112+1 = t+1-112 by omega]

private theorem follow_bit (f : ℕ → State) (b : Bool) (t : ℕ) (ht : t ≤ 256) :
    drive machine (fun j => machine.step (f j) (drive machine f (tile true b) j))
      (tile false false) t =
      pack (144+t) (signal b t (false,false)) := by
  induction t with
  | zero =>
    rw [signal,startY _ (by decide)]
    simp [tile,drive]
  | succ t ih =>
    rw [drive,ih (by omega),lead f b t (by omega),emit_pack]
    change pack ((144+t)%512+1)
      (tick (future (pack (400+t) (b,false)) 0).val ((144+t)%512)
        (signal b t (false,false))) = _
    rw [future_pack,Nat.add_zero (400+t),Nat.mod_eq_of_lt (show 144+t < 512 by omega),
      ← Equiv.Perm.mul_apply, receive t (by omega)]
    rfl

theorem pair_rule (p : PowerStates State 256) (b : Bool) :
    (machine.power 256).read p [tile true b,tile false false] = [tile false b,tile true b] := by
  refine pair_of_drive machine _ _ _ _ (fun f => ?_) p
  rw [lead f b 256 le_rfl, follow_bit f b 256 le_rfl]
  refine ⟨rfl,?_⟩
  have e : signal b 256 (false,false) = (b,false) := by
    cases b with
    | false => rfl
    | true => rw [signal,if_pos rfl,stopY _ (by decide),flipY]
  rw [e]
  rfl

end
end OMA.S_arxiv_2004_00516.Mealy.Pulse

open OMA.S_arxiv_2004_00516.Mealy.Pulse

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_00516.main) := by
  intro h
  have hi : machine.HasInfiniteOrder := infinite machine sync tile tile_ne pair_rule
  have h6 : 6 ≤ (machine.power 6).minCoreSize :=
    (h 2048 85 (by decide) (by decide) machine permutes sync all_forced hi).1 6
  exact (by decide : ¬ (6 : ℕ) ≤ 5) (h6.trans six)
