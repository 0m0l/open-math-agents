import OMAStatements.S_mo_338447

-- Credit: @Cameron-Lyons
/-!
# A linear upper bound for bounded halting

Dmitry Krachun, MathOverflow 338447
https://mathoverflow.net/questions/338447

We answer the exponential lower bound question in the negative, in
the precise three-symbol, unary-table model of the statement.
In fact ClockDecider.linear gives a constant K independent of n and
a decider with at most K n working states for every positive n.

The key is the quantifier order. Choose a machine B of at most n
states that runs for the greatest finite time on blank input.
This is a nonuniform choice, with no requirement of computing B
from n. Race the input machine against B, giving the input priority
in case of a tie. Although the time bound may be enormous, the
clock is just B itself. Neither its running time nor a list of the
halting machines needs to be stored in the finite control.

The original discussion mentions Chaitin's constant. We use the
classical Busy Beaver time bound instead. See also @treybeathard-jpg
in lefttosolve2/open-math-agents pull request 264965 for the clock
idea in a different model. Here we build the simulator directly,
including the parser and the compilation to one-cell moves. In
particular no universal-machine or compilation bound is assumed.

The only varying factor in the control is one state of B. The fixed
part implements seven Boolean stacks on one tape. One stack initially
holds the actual input, another keeps the unread suffix, one counts
records and four represent the two simulated tapes. The machine
restores the table before each lookup. Intermediate bounded jumps use
a factor of 15 in the number of states and no extra tape symbols.
-/

namespace ClockDecider
open OMA.S_mo_338447
noncomputable section

/-! ## Compiling bounded jumps to ordinary transitions -/
section

abbrev Letter := Fin 3
abbrev Tape := ℤ → Letter
abbrev Jump (Q : Type) := Q → Letter → Bool ⊕ (Q × Letter × ℤ)

def put (t : Tape) (z : ℤ) (a : Letter) : Tape := fun i => if i=z then a else t i

@[simp] theorem put_read (t : Tape) (z : ℤ) : put t z (t z) = t := by
  funext i
  by_cases h : i=z <;> simp [put,h]

def inputTape (w : List Letter) : Tape :=
  fun i => if 0 ≤ i then w[i.toNat]?.getD 0 else 0

/-- Jumps of up to seven cells. The range needs to hold only along
the executions used to establish a return value. -/
inductive Path {Q : Type} (P : Jump Q) : Q → Tape → ℤ → Bool → Prop
  | stop {q t z b} (e : P q (t z) = .inl b) : Path P q t z b
  | move {q t z b q' a d} (e : P q (t z) = .inr (q',a,d)) (h : -7≤d ∧ d≤7)
      (go : Path P q' (put t z a) (z+d) b) : Path P q t z b

theorem Path.walk {Q : Type} {P : Jump Q} {q q' t z b d}
    (e : P q (t z) = .inr (q',t z,d)) (h : -7≤d ∧ d≤7) (go : Path P q' t (z+d) b) :
    Path P q t z b := by
  apply Path.move e h
  rwa [put_read]

def slot (d : ℤ) : Fin 15 := ⟨(d+7).toNat%15, Nat.mod_lt _ (by decide)⟩
def dist (i : Fin 15) : ℤ := (i.val:ℤ)-7

theorem dist_slot {d : ℤ} (h : -7 ≤ d ∧ d ≤ 7) : dist (slot d) = d := by
  unfold dist slot
  dsimp
  omega

@[simp] theorem dist_0 : dist (slot 0) = 0 := by decide

def right (d : ℤ) : Bool := decide (0≤d)
def shift (b : Bool) : ℤ := if b then 1 else -1
def nextDist (d : ℤ) := d-shift (right d)

theorem nextDist_small {d : ℤ} (h : -7 ≤ d ∧ d ≤ 7) :
    -7 ≤ nextDist d ∧ nextDist d ≤ 7 := by
  simp only [nextDist,shift,right, decide_eq_true_eq]
  split <;> omega

variable {Q : Type} {m : ℕ}

/-- The finite control keeps a signed distance until the next instruction.
In particular, a zero jump goes right one cell and comes straight back. -/
def jumpTable (P : Jump Q) (e : Q × Fin 15 ≃ Fin m) : Table m :=
  fun i a =>
    let v := e.symm i
    let d := dist v.2
    if d = 0 then
      match P v.1 a with
      | .inl b => .inl b
      | .inr (q,u,k) => .inr (e (q,slot (nextDist k)),u,right k)
    else .inr (e (v.1,slot (nextDist d)),a,right d)

def Finish (M : Table m) (q : Fin m) (t : Tape) (z : ℤ) (b : Bool) : Prop :=
  ∃ k, (advance M)^[k] (.inr ⟨q,t,z⟩) = .inl b

theorem Finish.ret {M : Table m} {q t z b} (h : M q (t z) = .inl b) :
    Finish M q t z b :=
  ⟨1,by simp [advance,writeStep,h]⟩

theorem Finish.step {M : Table m} {q t z b q' u r} (h : M q (t z) = .inr (q',u,r))
    (h' : Finish M q' (put t z u) (z+shift r) b) : Finish M q t z b := by
  obtain ⟨k,hk⟩ := h'
  refine ⟨k+1,?_⟩
  rw [Function.iterate_succ_apply]
  have hh : advance M (.inr ⟨q,t,z⟩) = .inr ⟨q',put t z u,z+shift r⟩ := by
    simp [advance,writeStep,h,shift]
    rfl
  rwa [hh]

theorem finish_residual (P : Jump Q) (e : Q × Fin 15 ≃ Fin m) (q : Q) (t : Tape) (b : Bool)
    (c : ℕ) {z d : ℤ} (hd : -7 ≤ d ∧ d ≤ 7) (hc : - (c:ℤ) ≤ d ∧ d ≤ c)
    (h : Finish (jumpTable P e) (e (q,slot 0)) t (z+d) b) :
    Finish (jumpTable P e) (e (q,slot d)) t z b := by
  induction c generalizing z d with
  | zero =>
    have : d=0 := by omega
    simpa [this] using h
  | succ c ih =>
    by_cases h0 : d=0
    · simpa [h0] using h
    have he : jumpTable P e (e (q,slot d)) (t z) =
        .inr (e (q,slot (nextDist d)),t z,right d) := by
      simp [jumpTable,dist_slot hd,h0]
    apply Finish.step he
    rw [put_read]
    apply ih (nextDist_small hd)
    · simp only [nextDist,shift,right,decide_eq_true_eq]
      split <;> omega
    · rwa [show z+shift (right d)+nextDist d = z+d by unfold nextDist; ring]

theorem finish_jump (P : Jump Q) (e : Q × Fin 15 ≃ Fin m)
    {q t z b} (h : Path P q t z b) :
    Finish (jumpTable P e) (e (q,slot 0)) t z b := by
  induction h with
  | stop h => exact Finish.ret (by simp [jumpTable,h])
  | @move q t z b q' a d h hd _ ih =>
    have he : jumpTable P e (e (q,slot 0)) (t z) =
        .inr (e (q',slot (nextDist d)),a,right d) := by
      simp [jumpTable,h]
    refine Finish.step he (finish_residual P e _ _ _ 7 (nextDist_small hd)
      (by have := nextDist_small hd; omega) ?_)
    rwa [show z+shift (right d)+nextDist d = z+d by unfold nextDist; ring]

theorem jump_compile [Fintype Q] (P : Jump Q) (q : Q) :
    ∃ m, ∃ hm : 0 < m, ∃ D : Table m, m = Fintype.card Q * 15 ∧
      ∀ (w : List Letter) (b : Bool), Path P q (inputTape w) (-1) b → Returns hm D w b := by
  let f := Fintype.equivFin (Q × Fin 15)
  let m := Fintype.card (Q × Fin 15)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨q,slot 0⟩
  let z : Fin m := ⟨0,hm⟩
  let e := f.trans (Equiv.swap (f (q,slot (-1))) z)
  have he : e (q,slot (-1)) = z := by simp [e]
  refine ⟨m,hm,jumpTable P e,by simp [m],?_⟩
  intro w b h
  change Finish _ z (inputTape w) 0 b
  rw [←he]
  apply finish_residual P e _ _ _ 1 (by norm_num) (by norm_num)
  rw [zero_add]
  exact finish_jump _ _ h

end

/-! ## Disjoint stack addresses and initial alignment -/
section

inductive Lane where
  | buf | prog | idx | il | ir | cl | cr
  deriving DecidableEq

instance : Fintype Lane :=
  ⟨{.buf, .prog, .idx, .il, .ir, .cl, .cr}, by intro i; cases i <;> simp⟩

structure Store where
  buf : List Bool := []
  prog : List Bool := []
  idx : List Bool := []
  il : List Bool := []
  ir : List Bool := []
  cl : List Bool := []
  cr : List Bool := []

def Store.get (s : Store) : Lane → List Bool
  | .buf => s.buf
  | .prog => s.prog
  | .idx => s.idx
  | .il => s.il
  | .ir => s.ir
  | .cl => s.cl
  | .cr => s.cr

def Store.set (s : Store) (i : Lane) (l : List Bool) : Store :=
  match i with
  | .buf => {s with buf := l}
  | .prog => {s with prog := l}
  | .idx => {s with idx := l}
  | .il => {s with il := l}
  | .ir => {s with ir := l}
  | .cl => {s with cl := l}
  | .cr => {s with cr := l}

@[simp] theorem Store.get_set (s : Store) (i : Lane) (l : List Bool) :
    (s.set i l).get i = l := by cases i <;> rfl

theorem Store.get_other (s : Store) {i k : Lane} (h : k≠i) (l : List Bool) :
    (s.set i l).get k = s.get k := by cases i <;> cases k <;> first | rfl | contradiction

def digit (b : Bool) : Letter := if b then 2 else 1

def symbol : Option Bool → Letter
  | none => 0
  | some b => digit b

def bit (a : Letter) : Bool := decide (a=2)

@[simp] theorem digit_ne (b : Bool) : digit b ≠ 0 := by cases b <;> decide
@[simp] theorem bit_digit (b : Bool) : bit (digit b) = b := by cases b <;> decide

/-- The input occupies the right ray. The other six stacks use
disjoint residue classes on the left ray. Each stack has a permanent
blank sentinel immediately before its bottom, in its own lane. -/
def base : Lane → ℤ
  | .buf => -1
  | .prog => -1
  | .idx => -2
  | .il => -3
  | .ir => -4
  | .cl => -5
  | .cr => -6

def stride (i : Lane) : ℤ := if i=.buf then 1 else -6
def addr (i : Lane) (j : ℕ) : ℤ := base i + j*stride i

theorem base_bound (i : Lane) : -6 ≤ base i ∧ base i ≤ -1 := by cases i <;> decide
theorem stride_bound (i : Lane) : -6 ≤ stride i ∧ stride i ≤ 1 := by cases i <;> decide

@[simp] theorem addr_zero (i : Lane) : addr i 0 = base i := by simp [addr]
theorem addr_step (i : Lane) (j : ℕ) : addr i j + stride i = addr i (j+1) := by
  unfold addr; push_cast; ring
theorem addr_back (i : Lane) (j : ℕ) : addr i (j+1) + -stride i = addr i j := by
  rw [←addr_step]; ring

@[simp] theorem addr_buf (j : ℕ) : addr .buf (j+1) = (j:ℤ) := by
  simp [addr,base,stride]

theorem addr_left {i : Lane} (hi : i≠.buf) (j : ℕ) : addr i (j+1) ≤ -7 := by
  have := base_bound i
  simp only [addr,stride,if_neg hi]
  omega

theorem base_ne_addr (k i : Lane) (j : ℕ) : base k ≠ addr i (j+1) := by
  have := base_bound k
  by_cases h : i=.buf
  · subst i; rw [addr_buf]; omega
  have := addr_left h j
  omega

theorem addr_inj {k i : Lane} {u v : ℕ} (h : addr k (u+1) = addr i (v+1)) :
    k=i ∧ u=v := by
  by_cases hk : k=.buf
  · subst k
    rw [addr_buf] at h
    by_cases hi : i=.buf
    · subst i; rw [addr_buf] at h; exact ⟨rfl,by omega⟩
    have := addr_left hi v
    omega
  by_cases hi : i=.buf
  · subst i; rw [addr_buf] at h
    have := addr_left hk u
    omega
  have := base_bound k
  have := base_bound i
  simp only [addr,stride,if_neg hi,if_neg hk] at h
  have hu : u=v := by omega
  have he : base k = base i := by omega
  have hinj : ∀ a b : Lane, a ≠ .buf → b ≠ .buf → base a = base b → a=b := by decide
  exact ⟨hinj k i hk hi he,hu⟩

structure Aligned (t : Tape) (s : Store) : Prop where
  blank : ∀ i, t (base i)=0
  data : ∀ i j, t (addr i (j+1)) = symbol ((s.get i).reverse[j]?)

def initial (l : List Bool) : Store := {buf:=l.reverse}

lemma aligned_input (l : List Bool) :
    Aligned (inputTape (l.map digit)) (initial l) := by
  constructor
  · intro i
    have := base_bound i
    exact if_neg (by omega)
  · intro i j
    by_cases h : i=.buf
    · subst i
      simp [inputTape,initial,Store.get]
      cases l[j]? <;> rfl
    have := addr_left h j
    rw [inputTape,if_neg (by omega)]
    cases i <;> first | contradiction | simp [initial,Store.get,symbol]

end

/-! ## Altering the top cell of a stack -/
section

variable {i : Lane} {s : Store} {t : Tape}

theorem Aligned.filled (h : Aligned t s) (i : Lane) {j : ℕ} (hj : j < (s.get i).length) :
    t (addr i (j+1)) ≠ 0 := by
  rw [h.data,List.getElem?_eq_getElem (by simpa using hj)]
  exact digit_ne _

theorem Aligned.top (h : Aligned t s) (i : Lane) :
    t (addr i ((s.get i).length+1)) = 0 := by
  rw [h.data,List.getElem?_eq_none (by simp)]
  rfl

theorem Aligned.edit (h : Aligned t s) {l : List Bool} {j : ℕ} {a : Letter}
    (hch : ∀ k : ℕ, (if k=j then a else symbol ((s.get i).reverse[k]?)) =
      symbol (l.reverse[k]?)) :
    Aligned (put t (addr i (j+1)) a) (s.set i l) := by
  constructor
  · intro k
    rw [put, if_neg (base_ne_addr k i j), h.blank]
  · intro k v
    rw [put, h.data]
    by_cases hk : k=i
    · subst k
      have he : addr i (v+1)=addr i (j+1) ↔ v=j :=
        ⟨fun e => (addr_inj e).2,by rintro rfl; rfl⟩
      simpa only [Store.get_set,he] using hch v
    · rw [if_neg (fun e => hk (addr_inj e).1),Store.get_other _ hk]

theorem Aligned.push (h : Aligned t s) (i : Lane) (x : Bool) :
    Aligned (put t (addr i ((s.get i).length+1)) (digit x)) (s.set i (x::s.get i)) := by
  apply h.edit
  intro k
  rw [List.reverse_cons]
  by_cases hk : k < (s.get i).length
  · rw [List.getElem?_append_left (by simpa), if_neg hk.ne]
  · rw [List.getElem?_append_right (by simpa using le_of_not_gt hk),List.length_reverse]
    by_cases he : k=(s.get i).length
    · simp [he,symbol]
    · rw [if_neg he,List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]

theorem Aligned.pop (h : Aligned t s) {x : Bool} {l : List Bool} (he : s.get i = x::l) :
    t (addr i (l.length+1)) = digit x ∧
    Aligned (put t (addr i (l.length+1)) 0) (s.set i l) := by
  constructor
  · rw [h.data,he,List.reverse_cons,List.getElem?_append_right (by simp)]
    simp [symbol]
  · apply h.edit
    intro k
    rw [he,List.reverse_cons]
    by_cases hk : k < l.length
    · rw [List.getElem?_append_left (by simpa), if_neg hk.ne]
    · rw [List.getElem?_eq_none (l:=l.reverse) (by simp; omega)]
      by_cases he' : k=l.length
      · rw [if_pos he']; rfl
      · rw [if_neg he',List.getElem?_eq_none (by simp; omega)]

end

/-! ## Finite control for stack operations -/
section

inductive Op (Q : Type) where
  | halt (b : Bool)
  | goto (q : Q)
  | push (i : Lane) (b : Bool) (q : Q)
  | pop (i : Lane) (k : Option Bool → Q)

abbrev Program (Q : Type) := Q → Op Q
variable {Q : Type}

inductive Runs (P : Program Q) : Q → Store → Bool → Prop where
  | halt {q s b} (e : P q = .halt b) : Runs P q s b
  | goto {q s b q'} (e : P q = .goto q') (h : Runs P q' s b) : Runs P q s b
  | push {q s b i x q'} (e : P q = .push i x q')
      (h : Runs P q' (s.set i (x::s.get i)) b) : Runs P q s b
  | empty {q s b i k} (e : P q = .pop i k) (h0 : s.get i = [])
      (h : Runs P (k none) s b) : Runs P q s b
  | pop {q s b i k x l} (e : P q = .pop i k) (he : s.get i = x::l)
      (h : Runs P (k (some x)) (s.set i l) b) : Runs P q s b

/-- Start at -1. Phase 0 is at the sentinel, phase 1 seeks the first
free cell, phase 2 removes the top and phase 3 returns to the sentinel. -/
abbrev Phase := Option (Lane × Fin 4)
def engine (P : Program Q) : Jump (Q × Phase) :=
  fun (q,p) a =>
    match p with
    | none =>
      match P q with
      | .halt b => .inl b
      | .goto r => .inr ((r,none),a,0)
      | .push i _ _ | .pop i _ => .inr ((q,some (i,0)),a,base i+1)
    | some (i,0) => .inr ((q,some (i,1)),a,stride i)
    | some (i,1) =>
      if a=0 then
        match P q with
        | .push _ x r => .inr ((r,some (i,3)),digit x,-stride i)
        | _ => .inr ((q,some (i,2)),a,-stride i)
      else .inr ((q,p),a,stride i)
    | some (i,2) =>
      match P q with
      | .pop _ k =>
        if a=0 then .inr ((k none,none),a,-1-base i)
        else .inr ((k (some (bit a)),some (i,3)),0,-stride i)
      | _ => .inl false
    | some (i,_) =>
      if a=0 then .inr ((q,none),a,-1-base i)
      else .inr ((q,p),a,-stride i)

theorem base_in (i : Lane) : -7 ≤ base i+1 ∧ base i+1 ≤ 7 := by
  have := base_bound i
  omega

theorem base_out (i : Lane) : -7 ≤ -1-base i ∧ -1-base i ≤ 7 := by
  have := base_bound i
  omega

theorem step_in (i : Lane) : -7 ≤ stride i ∧ stride i ≤ 7 := by
  have := stride_bound i
  omega

theorem step_out (i : Lane) : -7 ≤ -stride i ∧ -stride i ≤ 7 := by
  have := stride_bound i
  omega

variable {P : Program Q} {q : Q} {s : Store} {t : Tape} {b : Bool}

theorem rewind (i : Lane) (ht : Aligned t s)
    (h : Path (engine P) (q,none) t (-1) b) (j : ℕ) (hj : j ≤ (s.get i).length) :
    Path (engine P) (q,some (i,3)) t (addr i j) b := by
  induction j with
  | zero =>
    rw [addr_zero]
    refine Path.walk (q':=(q,none)) ?_ (base_out i) ?_
    · simp [engine, ht.blank]
    · rwa [show base i + (-1-base i) = -1 by ring]
  | succ j ih =>
    refine Path.walk (q':=(q,some (i,3))) ?_ (step_out i) ?_
    · simp [engine,ht.filled i hj]
    · rw [addr_back]
      exact ih (by omega)

theorem scan (i : Lane) (ht : Aligned t s)
    (h : Path (engine P) (q,some (i,1)) t (addr i ((s.get i).length+1)) b) :
    Path (engine P) (q,some (i,0)) t (base i) b := by
  have aux (k j : ℕ) (hk : j+k=(s.get i).length) :
      Path (engine P) (q,some (i,1)) t (addr i (j+1)) b := by
    induction k generalizing j with
    | zero =>
      simp only [add_zero] at hk
      rwa [hk]
    | succ k ih =>
      refine Path.walk (q':=(q,some (i,1))) ?_ (step_in i) ?_
      · simp [engine,ht.filled i (j:=j) (by omega)]
      · rw [addr_step]
        exact ih _ (by omega)
  refine Path.walk (q':=(q,some (i,1))) rfl (step_in i) ?_
  rw [← addr_zero i, addr_step]
  exact aux _ 0 (Nat.zero_add _)

end

/-! ## Correctness and size of the stack compiler -/
section

variable {Q : Type} {P : Program Q} {q : Q} {s : Store} {t : Tape} {b : Bool}

theorem Runs.engine_correct (h : Runs P q s b) (ht : Aligned t s) :
    Path (engine P) (q,none) t (-1) b := by
  induction h generalizing t with
  | halt e => exact Path.stop (by simp [engine,e])
  | @goto q s b q' e _ ih =>
    refine Path.walk (q':=(q',none)) (d:=0) (by simp [engine,e]) (by decide) ?_
    rw [add_zero]
    exact ih ht
  | @push q s b i x r e _ ih =>
    refine Path.walk (q':=(q,some (i,0))) (by simp [engine,e]) (base_in i) ?_
    rw [show -1+(base i+1) = base i by ring]
    apply scan i ht
    refine Path.move (q':=(r,some (i,3))) (a:=digit x) ?_ (step_out i) ?_
    · simp [engine,ht.top,e]
    rw [addr_back]
    have ht' := ht.push i x
    exact rewind i ht' (ih ht') _ (by simp)
  | @empty q s b i k e h0 _ ih =>
    refine Path.walk (q':=(q,some (i,0))) (by simp [engine,e]) (base_in i) ?_
    rw [show -1+(base i+1) = base i by ring]
    apply scan i ht
    refine Path.walk (q':=(q,some (i,2))) ?_ (step_out i) ?_
    · simp [engine,ht.top,e]
    rw [addr_back,h0,List.length_nil,addr_zero]
    refine Path.walk (q':=(k none,none)) ?_ (base_out i) ?_
    · simp [engine,ht.blank,e]
    rw [show base i + (-1-base i) = -1 by ring]
    exact ih ht
  | @pop q s b i k x l e he _ ih =>
    refine Path.walk (q':=(q,some (i,0))) (by simp [engine,e]) (base_in i) ?_
    rw [show -1+(base i+1) = base i by ring]
    apply scan i ht
    refine Path.walk (q':=(q,some (i,2))) ?_ (step_out i) ?_
    · simp [engine,ht.top,e]
    rw [addr_back,he,List.length_cons]
    obtain ⟨hra,ht'⟩ := ht.pop he
    refine Path.move (q':=(k (some x),some (i,3))) (a:=0) ?_ (step_out i) ?_
    · simp [engine,hra,e]
    rw [addr_back]
    exact rewind i ht' (ih ht') _ (by simp)

theorem compile [Fintype Q] (P : Program Q) (q : Q) :
    ∃ m, ∃ hm : 0 < m, ∃ D : Table m, m = Fintype.card Q * Fintype.card Phase * 15 ∧
      ∀ (l : List Bool) (b : Bool), Runs P q (initial l) b → Returns hm D (l.map digit) b := by
  obtain ⟨m,hm,D,e,h⟩ := jump_compile (engine P) (q,none)
  refine ⟨m,hm,D,by rwa [Fintype.card_prod] at e,?_⟩
  intro l b hl
  exact h _ _ (hl.engine_correct (aligned_input l))

end

/-! ## The controller and the format of the table -/
section

/-- Fields of the unary input. Skipping a record means ignoring one
field after a return tag, or three fields after a transition tag. -/
inductive Job where
  | header | skip | one | two | three | tag | copy | letter | dir (a : Letter)
  deriving DecidableEq, Fintype

/-- Finite instructions independent of both machines' sizes. During a
simulated move the Boolean c selects the clock tape when true. -/
inductive Code where
  | load (a : Letter)
  | carry (a : Letter) (x : Bool)
  | count (a : Letter)
  | select
  | read (job : Job) (n : Letter)
  | echo (job : Job) (n : Letter) (x : Bool)
  | triple (k : Letter)
  | accept
  | write (c r : Bool) (w : Letter)
  | marks (c r : Bool) (w : Letter)
  | pull (c r : Bool) (v : Letter)
  | tick (v : Letter)
  deriving Fintype

def afterField : Job → Letter → Code
  | .header, _ | .one, _ => .select
  | .skip, n => if n=0 then .read .one 0 else .read .three 0
  | .three, _ => .read .two 0
  | .two, _ => .read .one 0
  | .tag, n => if n=0 then .accept else .read .copy 0
  | .copy, _ => .read .letter 0
  | .letter, a => .read (.dir a) 0
  | .dir a, n => .write false (decide (n ≠ 0)) a

def side (c r : Bool) : Lane :=
  if c then (if r then .cl else .cr) else (if r then .il else .ir)

abbrev Control (m : ℕ) := Fin m × Letter × Code

variable {m : ℕ}

/-- The extra letter keeps the clock head while simulating the input,
and the input head while simulating the clock. The only register whose
size depends on m is the current state of the clock. -/
def controller (B : Table m) : Program (Control m) :=
  fun (q,h,z) =>
    match z with
    | .load a => .pop .buf fun x =>
        (q,h,match x with | none => .count a | some u => .carry a u)
    | .carry a x => .push .prog x (q,h,.load a)
    | .count a =>
      if a=0 then .goto (q,h,.read .header 0)
      else .push .idx true (q,h,.count (a-1))
    | .select => .pop .idx fun x =>
        (q,h,match x with | none => .read .tag 0 | some _ => .read .skip 0)
    | .read j v => .pop .prog fun x => (q,h,.echo j v (x.getD false))
    | .echo j v x => .push .buf x (q,h,
        if x then (if j=.copy then .triple 2 else .read j (v+1)) else afterField j v)
    | .triple k => .push .idx true (q,h,if k=0 then .read .copy 0 else .triple (k-1))
    | .accept => .halt true
    | .write c r w => .push (side c r) false (q,h,.marks c r w)
    | .marks c r w =>
      if w=0 then .goto (q,h,.pull c r 0)
      else .push (side c r) true (q,h,.marks c r (w-1))
    | .pull c r v => .pop (side c (!r)) fun x =>
      if x.getD false then (q,h,.pull c r (v+1))
      else if c then (q,v,.load h) else (q,h,.tick v)
    | .tick v =>
      match B q h with
      | .inl _ => .halt false
      | .inr (p,w,r) => .goto (p,v,.write true r w)

abbrev Run (B : Table m) (q : Fin m) (h : Letter) (z : Code) (s : Store) (o : Bool) :=
  Runs (controller B) (q,h,z) s o

def marks (n : ℕ) := List.replicate n true
def unary (n : ℕ) := marks n ++ [false]

abbrev Entry (n : ℕ) := Bool ⊕ (Fin n × Letter × Bool)

def packet {n : ℕ} : Entry n → List Bool
  | .inl out => unary 0 ++ unary out.toNat
  | .inr (p,w,r) => unary 1 ++ unary p.val ++ unary w.val ++ unary r.toNat

def row {n : ℕ} (M : Table n) (p : Fin n) : List (Entry n) :=
  (List.finRange 3).map (M p)

def tableWord {n : ℕ} (M : Table n) :=
  unary n ++ ((List.finRange n).flatMap (row M)).flatMap packet

@[simp] theorem unary_map (n : ℕ) : (unary n).map digit = encodeNat n := by
  simp [unary,marks,digit,encodeNat]

theorem tableWord_map {n : ℕ} (M : Table n) : (tableWord M).map digit = encode M := by
  unfold tableWord encode
  rw [List.map_append,unary_map,List.flatMap_assoc,List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro p _
  simp only [row,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  cases M p a with
  | inl b => simp [packet]
  | inr v => rcases v with ⟨p',w,r⟩; simp [packet]

@[simp] theorem marks_reverse (n : ℕ) : (marks n).reverse = marks n := by
  simp [marks]

theorem marks_add (a b : ℕ) : marks (a+b) = marks a ++ marks b :=
  List.replicate_add a b true

@[simp] theorem marks_zero : marks 0 = [] := rfl

theorem marks_succ (n : ℕ) : marks (n+1) = true :: marks n := List.replicate_succ

theorem unary_rev (n : ℕ) : (unary n).reverse = false :: marks n := by
  simp [unary]

theorem unary_succ (n : ℕ) : unary (n+1) = true :: unary n := by
  simp [unary,marks_succ]

end

/-! ## Reading unary fields and recording a new state -/
section

def mem (s : Store) (f p i : List Bool) : Store := {s with buf:=f,prog:=p,idx:=i}

variable {m : ℕ} {B : Table m} {q : Fin m} {h : Letter} {o : Bool} {s : Store}

/-- Transfer the used prefix back in front of the unread input. -/
theorem run_load (a : Letter) (f p i : List Bool)
    (k : Run B q h (.count a) (mem s [] (f.reverse ++ p) i) o) :
    Run B q h (.load a) (mem s f p i) o := by
  induction f generalizing p with
  | nil => exact Runs.empty rfl rfl k
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at k
    refine Runs.pop rfl rfl ?_
    exact Runs.push rfl (ih (x::p) k)

theorem run_count (a : Letter) (p i : List Bool)
    (k : Run B q h (.read .header 0) (mem s [] p (marks a.val ++ i)) o) :
    Run B q h (.count a) (mem s [] p i) o := by
  fin_cases a
  · exact Runs.goto rfl k
  · exact Runs.push rfl (Runs.goto rfl k)
  · exact Runs.push rfl (Runs.push rfl (Runs.goto rfl k))

def letterOf (n : ℕ) : Letter := ⟨n%3,by omega⟩

@[simp] theorem letter_val (a : Letter) : letterOf a.val = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem letter_succ (n : ℕ) : letterOf (n+1) = letterOf n + 1 := by
  apply Fin.ext
  change (n+1)%3 = (n%3+1)%3
  omega

theorem run_field (j : Job) (hj : j ≠ .copy) (n : ℕ) (v : Letter) (f p i : List Bool)
    (k : Run B q h (afterField j (v+letterOf n)) (mem s ((unary n).reverse ++ f) p i) o) :
    Run B q h (.read j v) (mem s f (unary n ++ p) i) o := by
  induction n generalizing f v with
  | zero =>
    rw [show letterOf 0 = 0 by rfl,add_zero] at k
    exact Runs.pop rfl rfl (Runs.push rfl k)
  | succ n ih =>
    rw [unary_succ, List.cons_append]
    rw [unary_succ,List.reverse_cons,List.append_assoc,List.singleton_append,
      letter_succ,add_comm (letterOf n) 1,←add_assoc] at k
    refine Runs.pop rfl rfl ?_
    refine Runs.push (i:=.buf) (x:=true) (q':=(q,h,.read j (v+1))) ?_ (ih (v+1) (true::f) k)
    simp [controller,hj]

theorem run_read (j : Job) (hj : j ≠ .copy) (n : ℕ) (f p i : List Bool)
    (k : Run B q h (afterField j (letterOf n)) (mem s ((unary n).reverse ++ f) p i) o) :
    Run B q h (.read j 0) (mem s f (unary n ++ p) i) o :=
  run_field j hj n 0 f p i (by rwa [zero_add])

/-- The new state becomes a record offset of three times its value. -/
theorem run_copy (n : ℕ) (f p i : List Bool)
    (k : Run B q h (.read .letter 0)
      (mem s ((unary n).reverse ++ f) p (marks (3*n) ++ i)) o) :
    Run B q h (.read .copy 0) (mem s f (unary n ++ p) i) o := by
  induction n generalizing f i with
  | zero =>
    rw [Nat.mul_zero,marks_zero,List.nil_append] at k
    exact Runs.pop rfl rfl (Runs.push rfl k)
  | succ n ih =>
    rw [unary_succ,List.cons_append]
    rw [unary_succ,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.mul_succ,marks_add,List.append_assoc] at k
    refine Runs.pop rfl rfl (Runs.push rfl ?_)
    exact Runs.push rfl (Runs.push rfl (Runs.push rfl
      (ih (true::f) (true::true::true::i) k)))

end

/-! ## Skipping records and decoding the selected instruction -/
section

variable {m n : ℕ} {B : Table m} {q : Fin m} {h : Letter} {o : Bool} {s : Store}

theorem run_skip (a : Entry n) (f p i : List Bool)
    (k : Run B q h .select (mem s ((packet a).reverse ++ f) p i) o) :
    Run B q h (.read .skip 0) (mem s f (packet a ++ p) i) o := by
  cases a with
  | inl b =>
    simp only [packet,List.append_assoc]
    refine run_read .skip (by decide) 0 _ _ _ ?_
    refine run_read .one (by decide) b.toNat _ _ _ ?_
    simpa only [packet,List.reverse_append,List.append_assoc,afterField] using k
  | inr v =>
    rcases v with ⟨p',w,r⟩
    simp only [packet,List.append_assoc]
    refine run_read .skip (by decide) 1 _ _ _ ?_
    refine run_read .three (by decide) p'.val _ _ _ ?_
    refine run_read .two (by decide) w.val _ _ _ ?_
    refine run_read .one (by decide) r.toNat _ _ _ ?_
    simpa only [packet,List.reverse_append,List.append_assoc,afterField] using k

theorem run_select (xs : List (Entry n)) (f p : List Bool)
    (k : Run B q h (.read .tag 0)
      (mem s ((xs.flatMap packet).reverse ++ f) p []) o) :
    Run B q h .select (mem s f (xs.flatMap packet ++ p) (marks xs.length)) o := by
  induction xs generalizing f with
  | nil => exact Runs.empty rfl rfl k
  | cons a xs ih =>
    rw [List.flatMap_cons,List.reverse_append,List.append_assoc] at k
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,marks_succ]
    refine Runs.pop rfl rfl ?_
    exact run_skip a f _ _ (ih _ k)

theorem run_tag_halt (b : Bool) (f p : List Bool) :
    Run B q h (.read .tag 0) (mem s f (packet (n:=n) (.inl b) ++ p) []) true := by
  simp only [packet,List.append_assoc]
  refine run_read .tag (by decide) 0 _ _ _ ?_
  exact Runs.halt rfl

theorem run_tag_move (v : Fin n) (w : Letter) (r : Bool) (f p : List Bool)
    (k : Run B q h (.write false r w)
       (mem s ((packet (.inr (v,w,r))).reverse ++ f) p (marks (3*v.val))) o) :
    Run B q h (.read .tag 0) (mem s f (packet (.inr (v,w,r)) ++ p) []) o := by
  simp only [packet,List.append_assoc]
  refine run_read .tag (by decide) 1 _ _ _ ?_
  refine run_copy v.val _ _ _ ?_
  refine run_read .letter (by decide) w.val _ _ _ ?_
  simp only [letter_val,afterField]
  refine run_read (.dir w) (by simp) r.toNat _ _ _ ?_
  have hr : decide (letterOf r.toNat ≠ 0) = r := by cases r <;> rfl
  simpa only [packet,List.reverse_append,List.append_assoc,List.append_nil,afterField,hr] using k

end

/-! ## Indexing the encoded transition table -/
section

variable {m n : ℕ} {B : Table m} {q : Fin m} {h : Letter} {o : Bool} {s : Store}

theorem split_range (p : Fin n) : ∃ xs ys : List (Fin n),
    List.finRange n = xs ++ p :: ys ∧ xs.length = p.val := by
  have hp : p.val < (List.finRange n).length := by simp
  refine ⟨_,(List.finRange n).drop (p.val+1),?_,List.length_take_of_le hp.le⟩
  have e := List.take_append_drop p.val (List.finRange n)
  rw [List.drop_eq_getElem_cons hp, List.getElem_finRange] at e
  exact e.symm

theorem rows_length (M : Table n) (xs : List (Fin n)) :
    (xs.flatMap (row M)).length = 3*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [row,Nat.mul_succ,add_comm]

theorem split_table (M : Table n) (p : Fin n) (a : Letter) :
    ∃ xs ys, (List.finRange n).flatMap (row M) = xs ++ M p a :: ys ∧
      xs.length = a.val + 3*p.val := by
  obtain ⟨ps,pt,hp,ep⟩ := split_range p
  obtain ⟨as',at',ha,ea⟩ := split_range a
  refine ⟨ps.flatMap (row M) ++ as'.map (M p),at'.map (M p) ++ pt.flatMap (row M),?_,?_⟩
  · rw [hp,List.flatMap_append,List.flatMap_cons,show row M p = _ from
        congrArg (List.map (M p)) ha]
    simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  · rw [List.length_append,rows_length,List.length_map,ea,ep,add_comm]

/-- A successful fetch is independent of how much of the table
was read in the preceding round. -/
theorem lookup {M : Table n} {p : Fin n} {a : Letter} {f g : List Bool}
    (ht : f.reverse ++ g = tableWord M)
    (k : ∀ l r, l.reverse ++ (packet (M p a) ++ r) = tableWord M →
      Run B q h (.read .tag 0) (mem s l (packet (M p a) ++ r) []) o) :
    Run B q h (.load a) (mem s f g (marks (3*p.val))) o := by
  obtain ⟨xs,ys,e,elen⟩ := split_table M p a
  have hw : tableWord M = unary n ++
      (xs.flatMap packet ++ (packet (M p a) ++ ys.flatMap packet)) := by
    rw [tableWord,e,List.flatMap_append,List.flatMap_cons]
  apply run_load
  rw [ht,hw]
  apply run_count
  rw [← marks_add,← elen]
  refine run_read .header (by decide) n _ _ _ ?_
  refine run_select xs _ _ ?_
  apply k
  simp only [List.reverse_append,List.reverse_reverse,List.append_nil,List.append_assoc,hw]

theorem lookup_halt {M : Table n} {p : Fin n} {a : Letter} {f g : List Bool} {b : Bool}
    (ht : f.reverse ++ g = tableWord M) (e : M p a = .inl b) :
    Run B q h (.load a) (mem s f g (marks (3*p.val))) true := by
  apply lookup ht
  rw [e]
  intro l r _
  exact run_tag_halt _ _ _

theorem lookup_move {M : Table n} {p v : Fin n} {a w : Letter} {r : Bool} {f g : List Bool}
    (ht : f.reverse ++ g = tableWord M) (e : M p a = .inr (v,w,r))
    (k : ∀ f' g', f'.reverse ++ g' = tableWord M →
      Run B q h (.write false r w) (mem s f' g' (marks (3*v.val))) o) :
    Run B q h (.load a) (mem s f g (marks (3*p.val))) o := by
  apply lookup ht
  rw [e]
  intro l u hl
  apply run_tag_move
  apply k
  simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc] using hl

end

/-! ## Moving the two simulated tape heads -/
section

structure Ribbon where
  l : List Letter
  a : Letter
  r : List Letter

def clean : Ribbon := ⟨[],0,[]⟩
def front (l : List Letter) := l.head?.getD 0

def slide (x : Ribbon) (w : Letter) (r : Bool) : Ribbon :=
  if r then ⟨w::x.l,front x.r,x.r.tail⟩ else ⟨x.l.tail,front x.l,w::x.r⟩

def pack (l : List Letter) := l.flatMap fun a => unary a.val

def banks (x y : Ribbon) : Store :=
  {il:=pack x.l,ir:=pack x.r,cl:=pack y.l,cr:=pack y.r}

@[simp] theorem Store.set_set (s : Store) (i : Lane) (l u : List Bool) :
    (s.set i l).set i u = s.set i u := by cases i <;> rfl

@[simp] theorem Store.set_get (s : Store) (i : Lane) :
    s.set i (s.get i) = s := by cases i <;> rfl

variable {m : ℕ} {B : Table m} {q : Fin m} {h : Letter} {o : Bool} {s : Store}

def resume (q : Fin m) (h : Letter) (c : Bool) (v : Letter) : Control m :=
  if c then (q,v,.load h) else (q,h,.tick v)

theorem run_pop_letter (c r : Bool) (n : ℕ) (v : Letter) (u : List Bool)
    (he : s.get (side c (!r)) = unary n ++ u)
    (k : Runs (controller B) (resume q h c (v+letterOf n)) (s.set (side c (!r)) u) o) :
    Run B q h (.pull c r v) s o := by
  induction n generalizing s v with
  | zero =>
    rw [show letterOf 0 = 0 by rfl,add_zero] at k
    exact Runs.pop rfl he k
  | succ n ih =>
    rw [unary_succ,List.cons_append] at he
    rw [letter_succ,add_comm (letterOf n) 1,←add_assoc] at k
    refine Runs.pop rfl he ?_
    refine ih (v+1) (s:=s.set (side c (!r)) (unary n ++ u)) (Store.get_set ..) ?_
    rwa [Store.set_set]

theorem run_pull (c r : Bool) (l : List Letter)
    (he : s.get (side c (!r)) = pack l)
    (k : Runs (controller B) (resume q h c (front l)) (s.set (side c (!r)) (pack l.tail)) o) :
    Run B q h (.pull c r 0) s o := by
  cases l with
  | nil =>
    rw [List.tail_nil,← he,Store.set_get] at k
    exact Runs.empty rfl he k
  | cons a l =>
    refine run_pop_letter c r a.val 0 (pack l) he ?_
    rw [zero_add,letter_val]
    exact k

theorem run_write (c r : Bool) (w : Letter)
    (k : Run B q h (.pull c r 0)
      (s.set (side c r) (unary w.val ++ s.get (side c r))) o) :
    Run B q h (.write c r w) s o := by
  fin_cases w
  · exact Runs.push rfl (Runs.goto rfl k)
  · refine Runs.push rfl (Runs.push rfl (Runs.goto rfl ?_))
    simp only [Store.get_set,Store.set_set]
    exact k
  · refine Runs.push rfl (Runs.push rfl (Runs.push rfl (Runs.goto rfl ?_)))
    simp only [Store.get_set,Store.set_set]
    exact k

theorem run_slide (c r : Bool) (w : Letter) (l : List Letter)
    (he : s.get (side c (!r)) = pack l)
    (k : Runs (controller B) (resume q h c (front l))
      ((s.set (side c r) (unary w.val ++ s.get (side c r))).set
        (side c (!r)) (pack l.tail)) o) :
    Run B q h (.write c r w) s o := by
  apply run_write
  refine run_pull c r l ?_ k
  rw [Store.get_other _ (by cases c <;> cases r <;> decide)]
  exact he

theorem run_input (x y : Ribbon) (w : Letter) (r : Bool) (f g i : List Bool)
    (k : Run B q y.a (.tick (slide x w r).a) (mem (banks (slide x w r) y) f g i) o) :
    Run B q y.a (.write false r w) (mem (banks x y) f g i) o := by
  cases r
  · exact run_slide false false w x.l rfl k
  · exact run_slide false true w x.r rfl k

theorem run_clock (x y : Ribbon) (w : Letter) (r : Bool) (f g i : List Bool)
    (k : Run B q (slide y w r).a (.load x.a) (mem (banks x (slide y w r)) f g i) o) :
    Run B q x.a (.write true r w) (mem (banks x y) f g i) o := by
  cases r
  · exact run_slide true false w y.l rfl k
  · exact run_slide true true w y.r rfl k

end

/-! ## Correspondence with the original integer-indexed tape -/
section

variable {n : ℕ}

def moved (d : Config n) (p : Fin n) (w : Letter) (r : Bool) : Config n :=
  ⟨p,put d.tape d.head w,d.head + shift r⟩

structure View (d : Config n) (x : Ribbon) : Prop where
  here : d.tape d.head = x.a
  left : ∀ j : ℕ, d.tape (d.head-j-1) = x.l[j]?.getD 0
  right : ∀ j : ℕ, d.tape (d.head+j+1) = x.r[j]?.getD 0

theorem view_zero (hn : 0 < n) : View (starts hn []) clean := by
  constructor
  · rfl
  · intro j; simp [starts,clean]
  · intro j; simp [starts,clean]

theorem View.moved_view {d : Config n} {x : Ribbon} (hx : View d x) (p : Fin n)
    (w : Letter) (r : Bool) : View (moved d p w r) (slide x w r) := by
  cases r
  · constructor
    · change put d.tape d.head w (d.head + -1) = front x.l
      rw [put,if_neg (by omega),front,List.head?_eq_getElem?]
      simpa [sub_eq_add_neg] using hx.left 0
    · intro j
      change put d.tape d.head w (d.head + -1 - j - 1) = x.l.tail[j]?.getD 0
      rw [put,if_neg (by omega),List.getElem?_tail,
        show d.head + -1 - j - 1 = d.head - (↑(j+1 : ℕ)) - 1 by omega]
      exact hx.left _
    · intro j
      change put d.tape d.head w (d.head + -1 + j + 1) = (w::x.r)[j]?.getD 0
      cases j with
      | zero => rw [put,if_pos (by omega)]; rfl
      | succ j =>
        rw [put,if_neg (by omega),List.getElem?_cons_succ,
          show d.head + -1 + (↑(j+1 : ℕ)) + 1 = d.head + j + 1 by omega]
        exact hx.right _
  · constructor
    · change put d.tape d.head w (d.head + 1) = front x.r
      rw [put,if_neg (by omega),front,List.head?_eq_getElem?]
      simpa using hx.right 0
    · intro j
      change put d.tape d.head w (d.head + 1 - j - 1) = (w::x.l)[j]?.getD 0
      cases j with
      | zero => rw [put,if_pos (by omega)]; rfl
      | succ j =>
        rw [put,if_neg (by omega),List.getElem?_cons_succ,
          show d.head + 1 - (↑(j+1 : ℕ)) - 1 = d.head - j - 1 by omega]
        exact hx.left _
    · intro j
      change put d.tape d.head w (d.head + 1 + j + 1) = x.r.tail[j]?.getD 0
      rw [put,if_neg (by omega),List.getElem?_tail,
        show d.head + 1 + j + 1 = d.head + (↑(j+1 : ℕ)) + 1 by omega]
      exact hx.right _

end

/-! ## Clock invariants and determinism -/
section

variable {m n : ℕ} {B : Table m} {M : Table n}
  {d : Config n} {p : Fin n} {w : Letter} {r b : Bool}

/-- At time k the machine has already halted. -/
def ByTime (M : Table n) (d : Config n) (k : ℕ) : Prop :=
  ∃ a, (advance M)^[k] (.inr d) = .inl a

def Stops (M : Table n) (d : Config n) := ∃ k, ByTime M d k

theorem stops_iff_returns (M : Table n) (hn : 0 < n) (l : List Letter) :
    Stops M (starts hn l) ↔ ∃ b, Returns hn M l b := by
  unfold Stops ByTime Returns
  exact exists_comm

@[simp] theorem byTime_zero (M : Table n) (d : Config n) : ¬ ByTime M d 0 := by
  simp [ByTime]

theorem byTime_halt (e : M d.state (d.tape d.head) = .inl b) : ByTime M d 1 := by
  exact ⟨b,by simp [advance,writeStep,e]⟩

theorem byTime_move (e : M d.state (d.tape d.head) = .inr (p,w,r)) (k : ℕ) :
    ByTime M d (k+1) ↔ ByTime M (moved d p w r) k := by
  have he : advance M (.inr d) = .inr (moved d p w r) := by
    simp [advance,writeStep,e,moved,shift]
    rfl
  simp only [ByTime,Function.iterate_succ_apply,he]

theorem stops_move (e : M d.state (d.tape d.head) = .inr (p,w,r)) :
    Stops M d ↔ Stops M (moved d p w r) := by
  constructor
  · rintro ⟨_ | k,h⟩
    · exact (byTime_zero _ _ h).elim
    · exact ⟨k,(byTime_move e k).mp h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,(byTime_move e k).mpr h⟩

theorem sticky (M : Table n) {a : Bool} (k : ℕ) :
    (advance M)^[k] (.inl a) = .inl a :=
  Function.iterate_fixed (by rfl : advance M (.inl a) = .inl a) k

theorem persists {x : Bool ⊕ Config n} {k t : ℕ} (he : (advance M)^[k] x = .inl b)
    (h : k ≤ t) : (advance M)^[t] x = .inl b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,Function.iterate_add_apply,he,sticky]

theorem ByTime.mono {k t : ℕ} (h : ByTime M d k) (hle : k ≤ t) : ByTime M d t := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,persists hu hle⟩

theorem returns_unique {hn : 0 < n} {l : List Letter} {a : Bool}
    (h : Returns hn M l a) (h' : Returns hn M l b) : a=b := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact Sum.inl.inj ((persists hk (le_max_left k j)).symm.trans (persists hj (le_max_right k j)))

/-- Whenever the input halts at all, it halts no later than the clock. -/
def Covers (M : Table n) (d : Config n) (B : Table m) (e : Config m) : Prop :=
  Stops M d → ∀ k, ByTime B e k → ByTime M d k

theorem Covers.step {e : Config m} {u : Fin m} {a : Letter} {z : Bool}
    (h : Covers M d B e) (hi : M d.state (d.tape d.head) = .inr (p,w,r))
    (hc : B e.state (e.tape e.head) = .inr (u,a,z)) :
    Covers M (moved d p w r) B (moved e u a z) := by
  intro hs k hb
  apply (byTime_move hi _).mp
  exact h ((stops_move hi).mpr hs) _ ((byTime_move hc _).mpr hb)

end

/-! ## Correctness of the race -/
section

variable {m n : ℕ} {B : Table m} {M : Table n}

/-- Race the clock. At the start of each round the two head symbols
are in the control and the input state is encoded in the index lane.
The input gets the first chance to halt, including on a tie. -/
theorem race {e : Config m} {d : Config n} {x y : Ribbon} {o : Bool}
    {k : ℕ} (hk : ByTime B e k) (hc : Covers M d B e)
    (hx : View d x) (hy : View e y) (ho : o=true ↔ Stops M d)
    {f g : List Bool} (ht : f.reverse ++ g = tableWord M) :
    Run B e.state y.a (.load x.a)
      (mem (banks x y) f g (marks (3*d.state.val))) o := by
  induction k generalizing e d x y f g with
  | zero => exact (byTime_zero _ _ hk).elim
  | succ k ih =>
    cases hi : M d.state (d.tape d.head) with
    | inl b =>
      rw [ho.mpr ⟨1,byTime_halt hi⟩]
      rw [hx.here] at hi
      exact lookup_halt ht hi
    | inr u =>
      rcases u with ⟨p,w,r⟩
      have ei := hi
      rw [hx.here] at ei
      apply lookup_move ht ei
      intro l t hl
      apply run_input
      cases hb : B e.state (e.tape e.head) with
      | inl b =>
        have hn : ¬ Stops M d := by
          intro hs
          exact byTime_zero _ _ ((byTime_move hi 0).mp (hc hs 1 (byTime_halt hb)))
        have hf : o=false := Bool.eq_false_iff.mpr (fun he => hn (ho.mp he))
        rw [hf]
        rw [hy.here] at hb
        exact Runs.halt (by simp [controller,hb])
      | inr v =>
        rcases v with ⟨u,a,z⟩
        have h' := ih ((byTime_move hb _).mp hk) (hc.step hi hb) (hx.moved_view p w r)
          (hy.moved_view u a z) (ho.trans (stops_move hi)) hl
        rw [hy.here] at hb
        refine Runs.goto (q':=(u,(slide x w r).a,.write true z a)) ?_ ?_
        · simp [controller,hb]
        exact run_clock _ _ _ _ _ _ _ h'

theorem race_start (hm : 0 < m) (hn : 0 < n)
    (hit : Stops B (starts hm [])) (hc : Covers M (starts hn []) B (starts hm [])) :
    ∃ o, Run B ⟨0,hm⟩ 0 (.load 0) (initial (tableWord M)) o ∧
      (o=true ↔ ∃ b, Returns hn M [] b) := by
  classical
  obtain ⟨k,hk⟩ := hit
  let o := decide (Stops M (starts hn []))
  have ho : o=true ↔ Stops M (starts hn []) := by simp [o]
  refine ⟨o,?_,ho.trans (stops_iff_returns M hn [])⟩
  exact race hk hc (view_zero hn) (view_zero hm) ho
    (f:=(tableWord M).reverse) (g:=[]) (by simp)

end

/-! ## Choosing a clock that covers every halter -/
section

abbrev Machines (n : ℕ) := (i : Fin (n+1)) × Table i.val

def atBlank {n : ℕ} (a : Machines n) (k : ℕ) : Prop :=
  ∃ h : 0 < a.1.val, ByTime a.2 (starts h []) k

abbrev Halters (n : ℕ) := {a : Machines n // ∃ k, atBlank a k}

/-- This choice of a clock is nonuniform in n. The decider is not
asked to compute a maximum, only to have a bounded number of states. -/
theorem clock_exists {n : ℕ} (hn : 0 < n) :
    ∃ m, ∃ hm : 0 < m, ∃ B : Table m, m ≤ n ∧ Stops B (starts hm []) ∧
      ∀ s, ∀ hs : 0 < s, s ≤ n → ∀ M : Table s, Covers M (starts hs []) B (starts hm []) := by
  classical
  let lamp : Table 1 := fun _ _ => .inl false
  have he : ByTime lamp (starts (by decide) []) 1 := by
    exact byTime_halt (b:=false) rfl
  let a : Halters n := ⟨⟨⟨1,by omega⟩,lamp⟩,1,Nat.one_pos,he⟩
  let time : Halters n → ℕ := fun x => Nat.find x.property
  have hne : (Finset.univ : Finset (Halters n)).Nonempty := ⟨a,Finset.mem_univ _⟩
  obtain ⟨x,_,hmx⟩ := Finset.exists_max_image Finset.univ time hne
  have hx : atBlank x.val (time x) := Nat.find_spec x.property
  obtain ⟨hm,hb⟩ := hx
  refine ⟨x.val.1.val,hm,x.val.2,Nat.lt_succ_iff.mp x.val.1.isLt,⟨time x,hb⟩,?_⟩
  intro s hs hle M hstop k hk
  obtain ⟨t,ht⟩ := hstop
  let y : Halters n := ⟨⟨⟨s,by omega⟩,M⟩,t,hs,ht⟩
  have hmin : time x ≤ k := Nat.find_min' x.property ⟨hm,hk⟩
  have hy : atBlank y.val (time y) := Nat.find_spec y.property
  obtain ⟨_,hy'⟩ := hy
  exact hy'.mono ((hmx y (Finset.mem_univ _)).trans hmin)

end

/-! ## The uniform state bound -/
section

def overhead : ℕ := Fintype.card (Letter × Code) * Fintype.card Phase * 15

/-- A constant multiple of n states suffices. -/
theorem linear {n : ℕ} (hn : 0 < n) :
    ∃ m, ∃ hm : 0 < m, ∃ D : Table m, DecidesThrough hm D n ∧ m ≤ n * overhead := by
  obtain ⟨j,hj,B,hjn,hit,hclock⟩ := clock_exists hn
  obtain ⟨m,hm,D,em,hd⟩ := compile (controller B) (⟨0,hj⟩,0,.load 0)
  refine ⟨m,hm,D,?_,?_⟩
  · intro s hs hle M
    obtain ⟨o,h,ho⟩ := race_start hj hs hit (hclock s hs hle M)
    have hr := hd _ _ h
    rw [tableWord_map] at hr
    refine ⟨⟨o,hr⟩,?_,?_⟩
    · exact fun ht => ho.mp (returns_unique hr ht)
    · intro hstop
      rwa [← ho.mpr hstop]
  · rw [em, show Fintype.card (Control j) = j * Fintype.card (Letter × Code) by
       unfold Control
       rw [Fintype.card_prod,Fintype.card_fin],mul_assoc j (Fintype.card (Letter × Code)),mul_assoc j]
    unfold overhead
    generalize Fintype.card (Letter × Code) = k
    exact Nat.mul_le_mul_right _ hjn

open Filter

theorem exceeds_linear {c : ℝ} (hc : 1 < c) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n*L : ℕ) : ℝ) < c ^ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).mul_const (L:ℝ)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  have hp : 0 < c := by linarith
  simp only [pow_one,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hp _),one_mul] at hn
  simpa using hn

theorem no_exponential (c : ℝ) (hc : 1 < c) (N : ℕ) :
    ∃ n ≥ N, ∃ m, ∃ hm : 0 < m, ∃ D : Table m, DecidesThrough hm D n ∧ (m:ℝ) < c ^ n := by
  obtain ⟨n,hn,hN,h⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop N).and (exceeds_linear hc overhead))).exists
  obtain ⟨m,hm,D,hd,hle⟩ := linear hn
  exact ⟨n,hN,m,hm,D,hd,lt_of_le_of_lt (Nat.cast_le.mpr hle) h⟩

end

end
end ClockDecider

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338447.main) := by
  rintro ⟨c,hc,N,h⟩
  obtain ⟨n,hn,m,hm,D,hd,lt⟩ := ClockDecider.no_exponential c hc N
  exact lt.not_ge (h n hn m hm D hd)
