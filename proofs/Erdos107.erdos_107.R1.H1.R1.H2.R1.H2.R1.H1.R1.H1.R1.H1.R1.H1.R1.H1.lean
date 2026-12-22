import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new.

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 44) (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10cb6428041df6d90c241a8cb96a072bb6da810eca878040987210906e9c842410ca8728042a418c1d94c601986530906e994c24100a9656042a54c601db953090570794cb07f0a10b70b8a5b864a069ee196810a60a75428066150c2419754309041e42a5d4a0107a527631a0552e18e81986310904085b974a06e150c2419742109041d50c6010649875409041842a1d4a01527431a0400a85428042150ca01062965430904007654280401d95001314341e41fe1ee552819875309058427531a040005431205607653280401950d410a76538040150c801953210904021950019542109048073741c32bb6e2810eca728069f2e5a81dcb950906a2e5528184b953a041800dcb8509041b29ee152810b8654805b06598743090509d946810a87428040060653210905da7b965a06a2e596810a75328042a14ca0165421090401d4c4c1985310906e14c42419873109072f6616810edb8580432d50a01db876090552e1ce8102590c4241a5b964a069ee59281a8b964a042950ca010a74328042a10ca01654310905d50c42410054313050dd94681b843109042a5952010a8754806594c42419865109043b6e1201db87509042e194e010cb87280772e18241 0x5d0cb7328044affb654241b7d953a04098654090401950dc10e613713a002845cc02a1d5017532109065d508241d75420905a1360a10085431041fa12e58e8185b963a05916f0cb8548040372e1c1dc87609043b21d601272f5d9681cbd975a07fb5d8241fd97609072fb5d681ecfd98a043fb2ea0100a0ecb54804bcbed98a04700021951c198542090552194e810670ed9858044983f04e7fb6582410cb53280551d8ca81068066b5d963a043b6d5201002150c60106c12900543240580b0ba7540904284490015084815c32a1d6015c4d402590d4179f0fd0a76328043e838616d8ca810eca7580772d8c2410e0dca760907f72e42410edca580697219281a5cb64a0419e9fb6da81343fa9d6010a8632807abf72281dc863090404c015084410054213041d95060107dba85409042a1486011530f007806a0ed0ea8758043fd42550e8a8edb6a04395a85b642a0400690710098755043843882a1d4e010e20e300754310552e58e810cb8758042be58c842410f60b00b863280509d8c68106601300742110401d484410a87418042a1d46010a70670e0075432804029d51010bb0aa9642109041a82a190a010ca6428041aa9ed95281076dcb6509069ee55281) (cond (Nat.blt j 3) 0x72b6596810a85418048bc3b729201547321a06dd508241a4cb73a043b6dd601db7320904012b0043211043d6e950c2410a54218043a42cc6bc28c32e1920100b8761042a030b09654209047947987a000a76548047fc19c7c03b6e0e01222b8321090511ac16a16b009653504284329952010ea6548044b466c3aa1d2010a842180448e12d8ca8106e0f00cb654804006587b654a0419c1ac3fc4e83faa1e010ea8328044e772a0c24113606a0eca7c654a07abf71a81dc653090401a0b5321090402550d410edb53804aba865090432a1920100a8644045f4784688680c385fc3b721e010feca780772194241ecfdb8a043b2192010019931002a1d1010ca8748046e44905e85e0087b964a0459d3176fdb950904036e544187cb96a043fc190485759800032e1c010edb8780432e1d2010cb873807f6e18241db8650904036e19419874209040261cd4154321952010f30a742180660c842411a30ed0cb8328076590c2410ecdb65309069f2d92811380edca78044ef72a18241b8d953a043b50ecfdbaa0723b65a810fec878040dcb8769044f86a44fc02ea184117916000b8742043b6dd201282dd952010a865480772dd824117e0e80ecb74804c9d94681128 (cond (Nat.blt j 4) 0x468451e62302a322b17d1b385b964a048ac5f86d0481485d82c123f1b21a11a0261ca7d96b0468468c6906986947b069c6cc6a06a46a86ac0508bca9c2ec8d87d07d402594cc112b0ac0ad1f70c9a039c2b9085d82c10ae1b00af0fc17e0b0008b82c08e400ed13bdc873090504ca8c6c08b47dcf0a42a20c8c49a47bf6594c2411f4403c03b03e09847849e802339853209042d4307d0ea1360f40ed23ffdb8509043e448c3c09dc4a09d07803d08dc3ec78c3f07943e8023a23ba7b853a049d43a9cca0123b74b853a043b21d2010fc129fb65a81cb7d96b044844804880160fd96509044e44d44d80122108e001ae26b1f31e52681a50e9cb8d96b040543760b047d89c48d47ec8dc0008760307661d82411a90ee42c1a54b90b069d6e42c1a76b90b0472611fa16d22d06623012e1f40f800188010c84810543218041d0c8601084321804290c8601076321805e222ba743090692dd8e81a4b963a06618c8241d96320905a07f0650e3a4b863a0499029c8b49808ac7c86e43b2952010eca74804a0097650046fc6bdb23a1f11331e4134341d4c8601a4c863a06594c824184b653a045da932d8e81db63209044c84f83fa9d2010b713406f007de1ee59681 0x10a87218048e4be42f3661c8241728650a061ca542c1a7b864a04bc8c85942c12ae13017113113223d2b41601611622b31a5136174b8ed96a046db872090431321facaed98a047ec4d04dc4d80ba86309044e46004fc3fae1e01db8630907fae542411f30c863280723ae5a81dca8659045b48d85ac0009650105600753050401d501410076501042a1d42012245cc1331a10829429c2a0aa42ac2b02b44d02b81e00ba3210904b5c1d03b68ca01611008650304a2e5a3d860a057063a1b860a045a04d4036e19c122610a88aecae08884e088c4e7f6d9424107013927013613a27413cca8d96b045a889c4f44f04f8012a06706e06a002bc9903804321750b04d3cc86142c141148b807bd6001dc1e41e82909ec1ec1f41c01f82983f438c1fe92d94e81b87d96b047e89bc2809c521b40ad0a30a60a71b81e40a813e1bb0f6005008540504021940410087503048e81a0ad81980066a1b760a04306e06f07007107206427307307543a760a0419c1d4acc3d02e81d81dc8f41841ec3f428cadc8e01f4ad89a01f81e47cc9a8b1ad0a607c07f0a01b11bd0a11371b40ef00c85d82c10a8732807661cc2410ff122336e1cc241873b90b061ee58e812af27a1be))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x106206b381f81fcf0cb80ca8df45800150c8813790600031f33636c4fc3d4021cc0c10751c93402ba1e207f37b0b50084303043a42d42dc2e038c01e9a1b870a048d8021cc04107000a4301040290c0c100a730304029500c11373712e1d90c24107107200643050422b00750ab0e00ae0bb0e51240e70e93770e20ea0f60b50b900798cd8e36f0e80fc0ca732804dac029d00c100a7644061ce542c12711e8007640104ad43e83f87a47ecac72db656c10019c01950cc10630001508141005430504bf4a98bc0d8c498d807a5b874a046e801d0c8010bb604061448fe9dae52c155958032e610136e01f1bc10ae03d5327818bc4cb4000b876304a746e802590cc12383370ed0ab409d8cca1d6e52c1a75b94b06a16e52c12362e123426a3282f6853b90b048dcbdc2e08e88ee972dd28123b0ca888f08ddd2d8ca812342ff2662fd2bf008ec99c8f08f48f88fc04c01d90c01006432207661d9241876b94b0401d0c88122c00db943076e50c2410a6879432a061ce502c100a8722049f372e50241fed94090582e72e600598764090401d9510100654030400764328066190c241ba6430905a00653050429d94201217650a0505d94281437650a04ac401950c01 (cond (Nat.blt j 7) 0x10f80087645043b0f8c2dd0ca01609b0aeb721d9241512683b80250c0c10b90e00e10a7652805485902c13270a75218076e148241987520904cb402e1d4012b41f21832dd8601cb7d94b07fb650e41fd9430904ae8ad8adc0dcb764906ddb64ec10ecb75807fb64c2412b500b9885d8c2810a80f00bc0bd0102e40a70bb0bc3f50a8dcb8649042f8c8618e502c1036e1d92410b43b90b700b9852061da50ec10b6859432a042b43a0a217530a061d650ec1366275521740b04bb40100190c0c10065303041ccdc1e0261d8c2416c01d0c04100743030401d4c04100753030401d8c0410a87308042a1d02013b11740f02293ae22c142c02801a8ab9507136737f0a532537d0a6659432a042a194a01653940b04c80298be80742b48abe590c2410712a8643950b041802dc0366194116007e2e4226147ec032e1c810be1ffdb8f96b04ac02fc22ea3a7301a8013b2ee22533d3611e42292f023836722b2f322c2f522a0002e1d14106b0f42e71391b90c29cceccfc78478a1ee54e811e23641f01f10b51f23632351e42ac1e60b42ae1e71ea1e9006f8ce4bdcbe088594ee42c122e1af1b02ef1232b42f00084301046d8bb43aa102012a2a8c654a046e06e40647 0x4c80484af0ed0e90adcaec00087431061d2e4ec1a84b93b04ab4ab8ec0abcbf0dfa9f2d9681006dc69c68069003773374790a843080401432a15201854b93b05600db93304be42b4becbe80a85b93b06a1764ec1482a8bd8bdcbe0030d986420904d381d9086010603d0854c2c12bd42e3fe2b1986543904de0c390acaccac400754308042950c20122d215430a051981d948601365986520904e889db8640906ea190e41008643506192e4ec10ca8658053fdb930904ffcac1084a94a90a9cdb03b2196010073a1517430a0451aedb87439076590424137d00764100404312400671202320650c75218044b372e50e41fdb9439076594824175a864a05d72192810652a23a02b83a22b92b70002a1d4812e932d3633623ef33034cc4cc8fc772e4c24133385b932a0764c8424100d9635046b8cc4cc8ccc3ead9364ec1001c40150c0c136d3b742a1ed427382ec4ac1c4aa03c0c9d09a96dd92813a30730fe3641bb1e03270f10f2185e43c1080ec8c94cecf9cca4fa46a8cb43d0cb8433ab75210904ec88a36dd0c24100c9614ae42c132632832b0f2371009d8cf8cea61d44241443e9d46013a9ff65a8198521090530cb852806e17652c1003f42190ca010ec)) (cond (Nat.blt j 9) 0x4029c40410f3000190c0010064302040150c0811f5451a11b0d8cfd4032a1c810ca8328041c4d8cbc0fe0e33822a22f2c280a5970ea212c92b83214ca0146c181b595364ec106800db633041a3fb58c241377c8ed65a04de003242ff37043f005baa3654e8133c3a1373374375002b81e8dc8498dd0dcc0964d53b049d354c842414a20029830a94a543f4a10129c30ba0a978ce12a619254ec10a532b32c4a33f332e47f0a943d00296952e4ec10712b41424a54570ba0b90129529858d2811f0300db960049b0d8d3b12c8b4700054744eb7d3b11d80501a21ee4ca810a8720804037500654070550065323047e440854208051a0dd12a91be61d50e414403ae00654250538839d1b0ac92a2594842417401d484813b81e044000ca87704cd8329cc6012f84732f72ae1fddca530904029d4c41a7b632a069ee4ca813b9321950b04ee8b2f618bd43b6d9601fdb630904007d06c2fb46c3f92ef2f03b52f23b72f30161d952e4ec12b2436007542206a32d96814723a92e1ed8ca81217430a046bc008bd1194fc8ba0ba4eb8cc8ec0fe8bb10f0bad180bc848c046512243f43b4733f93fa4ae3312b31ed325087151b90e0008743080429d0c2012b62ba (cond (Nat.blt j 10) 0x43ac3c83cc3d14e8e852b404c3e92875b93b0429d4c2011b02760e70ad46e00b6303044fc20b83ed3b03af2b54753f94770e33b30bf3b20e0014ae9f2196810ef0e1b65d93b04fd8de11c11f03a9c860137ea7c632a0403fb2901fec6309043b195201c65d93b040372194137c3a5fdcb309051921f2cca81321b90b0405673f64324ea012813a94f43d48908948991b91bd0f50f04bd3f4af90f84c118518d1884c91c08a919918218ee42c100b13247e4e853b2ba08f2302224374f9343008e85e00348e8edd4d48b8bac8808848893891ad0e53e4ae90f50f8890352153a4e346a43812b43a12c3b9643b90b044b50ec8940478521741b90b048890e50dc88d0f12880005310104014c804160010c81810043101051413bc33043af12553037d1244fb84b932a04ad0d8401200a44ef2304ee22f227221225224001b490096431048b888854e43e30076530048d0da118c8cd0c5942c11a7087431804047e06d0cb88af94c8ed92f06949c93e13cc2a1d0e013a92ac0a9011a92d149c7b8a987ac99c5d002261e01f41f81ab173db94209052f09940250c8012fd0cb9328045dc7f0047536c3fe1f84ea36e1f75231f41772220001d84181007620604029d8141 0x1367fdb876904036e0d41371b87d93b06e1f58ec1b87d53b04bc93ecca828df1e51201285a9009653104b131a5b932a04be558f2a3b5ac10eca52804632e5f723b4e2081f87951b17b97ac00cb842806972e1281428631a04fbc0db8753904f848acdc001b849343653400d9655054d560ca8718053851a6e1f4c6c1db87549051a7fb4c42415252fbb95ed3b0554832e54a013f3d9521090561785e996ccac13ec017a56d0036e61c10a80765308042843843898e50c2812b60601ab17a00db935076e4c42410cb96480432e5960100cb964050915d76cc842413f70d48c4a4fe12dc8643904fe551741634c5ac5b005704360fca878052b50dce2e42e90e42eafeb93090403fae9013e500ea865047d965439054f4f805804fe5934cac122997b4ec1b65ed3b04ee32bfada81013ac5809bc586e53b4ec1965d32b07fb4c824100f9458e192ccac1864931b06196ccac1865931b041d9082010764108041d9482010765108044b04c40865b93b06996e4ec113700b94350481d4d93ad1d02844dc3c82e08fcaad1e45ad2ecac04843214c201218530a0432a08601a8d632a0428823a73a23138800ea07f0e60a20e73f93f701384403658c42411641630b0061279)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x14918005b6392990fd6e5102d8f486c1fdb6319041fc1ef2e7b4ac14a2a7ecb6a0407e18ee4ac184b921a06196e4ac147823f10207606543706447d00eb63d92b051e405aac8edb6a051e403a9d1014310ea42180721f65ac15a95a2fdcb95905486e42c184b952a06932d4a81f9521090772fe56c100cc72db64ac1953d92b0612d88681a4b953a05886542c1634000194c9c10f8653910b0594e482c1f9653090594e486c11b6dcb91090772e4824184b521a0614ee46c1653b91b061d6e4ac1a4c853a049c87af72fe5ac11c02a19501575150efabf6628156dfd921090721764ac100fc47405246200a8ed96a07aa3e5ac137fb644241433cb5d92b069fb6d681a4cb53a06d4f646c100ddd9813bca91d52e4ec1431436547631a050cbf6dcc241b73d92b07abf6e2814293e3fed92090403b64941631920b07fb484241007310406dcf486c100010c81010f92212e8004310404010c41812742b12b60f5007320104028c404132101581488e8d890dfd89cdf93897f98c406243e762153f521001d8c820100763220401d8c9010a9632804f993f4018c8181003210104ddc02618dc10096303040258c1414760062101057b802e1cd41987610905b23632d 0x117a6c2f54202bfabf2e28152e02a3b25a81a8ecb6a04d3d4ac7bc01e4071070fd53109041a42ff2e7f56c1a8fcb6a04073b7261742ba67f658ca41963d52b07658842410ea523a7ec96a0514b316667f4ff101a41a02e02881987639520a07fb548241001a81b01b500b40fb00ed52504807eecbfd9b041f32e7b56c10feca48042a693194e811652bcc65ed2b041f6a3fb1a81067001bf2dbb56c12b85e8161fd5210906db254a81ec9fd5b0406e94f44f67240e7547621a0658f486c1a76ed2b043ac04a94784f34f60e14f01aa4e860790bd4c00b8651053a82a13a5c802b001d4c401853b92b042a1cc6010a85318061cee4ac10aea8edb5a0505cc82810b2502fe12d4c681b53d92b040263117fd5e420a20650674be2a506a002f550a8631804056863d192f819ad8f54ac123c0b74bf4790b80b9531920b042e81d15dcb9529049fc025948c1017958b4df4fab654c4241201c212d8c6816a3631950b040004310004014c41010063104042a10420106b4b0102a194e015ee07e5fb64842410ab502b4720e2734af2404402484141863920b0514a9fdcb92904036e48c1cb9d52b046112ad19429429c035484c11c9b12a372d94a41005b16effb219641) (cond (Nat.blt j 14) 0x16f4256f40146b85c83b03a917e60a75318043a9db83a1f90294c86010671a5a5cb73a056e96e400fb0a7310804c32016816916a16b6e83e316c16d16f445c4f6eedb6210905d4ee46c100b6325056d03f2dd6013eadb7f96b0445a785cb62a042b83b214e015f603b2fe5ac1cbfd96a042a85b16b05ec05a50ed965805695ed169c5d96a96ac5e46805f05f8007f5320b20a76218047d16885f372dd8a41876b92b05ec03f45c8ef8039d932bae62814f53d007907a2b34f29fb5ac11b600ca744043f29d2010a862180432908601cafeb8a076e188241537620a05ad15dae1f656c15240e20653351be07fa4b952a07ae7f56c1015a1ce41ad2bd3a57c36e1d8641db87629041a958c03658cc106a06b007621004014c81012a247db87ed6b0484e287b652a053e8019484c173e56a37d6a80075321054dd88681db87329042c41f07fc01d8c4010002e594812e25ea1a66bf3c032e10810ecb848043fae120100c86400403b2e4c106100feb95041883fb212010fec64807fa58c241060c87e96b069321ce8116f18189c5350ed63b952a0654f486c11a01312f7740b84d53b07fb54c241241f428039c30aa70bd11794cb2dbf56c11001179b6e194a412f1 (cond (Nat.blt j 15) 0x437fe66807a54a763a041fc1c892a617f018ada801b9a8b7218ca416a23fc864921b066194ca413ed2bc768415320a040060958c0186022208182e3e263213e2230b00b113f46e1ad22a002fc3804f4295042011771672e60e80e9163001a9094fd002e58d813bf27b00b93050402e4c9410ecb968049e89ed9fc32e6160100db631051981c4cf02f0189fb8d36b5b62a296d654a04036d95c17a034a0cf6760ab0a80aefeb9329040874b53b061d2486c1748653a04fdb5310904329d060177e169a86b95b04f5807725f21872c877c015c8f7760c765380614e486c1c7ed96a04576e5ee00a874205d2a14e8116a32e568177501ee59fccb99943fb1d201874953b05d3218e8100953130618e486c123f07631080407691a61a800b9201044d88f080dec4c98ec83218c60152501d817818d5cf98dffb2c824174a863a04ec218f2cac101e9891a10096313044bc8d403a932636ea74b93b04db9cad8d17e83ea1d2015fa06400a876104fc9e857c8029d948100a76540429d8c60100a763404cec02a195810a7321804cd595325747b97a036d5b05bd1c8b58c6972e4e81a4cb93a04ca45c45cd952486c156f182f0faf6e4842410eb6241780ed37f6e44241 0x176b76901bddbc8df01832011bccac47244a2060e11dc1873476475864932b06192e4ac10a412407d011f2ea194e411c1ac5069601a8cb1bc9ce4d228009620105a0cb620805d85d8dd888f145573390095203057360001f82ac1d0c82010fd3407fe0c8642804fae0864c2c1421930b04d8a9ee50a81a8d942a051fd399ce1ce5ce806e672d3e6621930b04809ce1cd8f4110608046e046b2f501cd88c082a12ed9764ac1521930b051a0000962110432e486010a50cb6218047ddd31af9c94772f73173022a061fed95390403b64d41879320a06db654a813231ed974cac143f01afdb953907f6d94e41361ee54a817f02ef009521305abd0e8b9000e2075410804572572346a53f6e482410cb9428048421920b048004791416320a05bfc32190601021e4c8681654932b04b8c1d508601a86b32b04025084c10c8621804036509016f64a3012e89b80009632106ea18ca41fdb932907fb64ca416ef22e6f16a16f02bd6e50740610096543042b03b1d0601db954390431d50601c7eb95a0406a642430d3f92e87743807b37b118dfcf9c02e54d412ea0a43ee6315f30686f01600ed8548058f42882a14c2017290a30a8853d92b047fc03ffdb9320904e0a1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x5ed94b41c8018c844117f7b6865d93b076e3e4ec1875d93b04036e0cc17b9ed8f93b043fb1d601caed87a071fb61a810ca76580431d8c601a76b93b0404b93753cc201870062e9e3310f0376060876931b0450c18a1865932b04ebd39138d8b14bc04e9198eee1b652c153b00021951414f457a533470017811b12e939432e19601636414f42ec186b642930b042bc1d5082010018b20765438057f9eb81876db86539052cdc992c9f0e30f00b61636310bc0002a1d9817a7061ac18018be7753875b84644ba0660aa11cc5de01f10c5e881b5e901d1e8c1b82d01d7b67f4ec12660a707707dfd32109052d41dc00a60be0ebb93d92b0418402e5898113c1640f207a0ab00183b25aec2ecd94b0a500a7524056fd7ad7b13894a52bdded381df5df0299394bdb86439040063b03b6e1a01766062c832a1c20132f06199cf5fbc032a1d015e80618c329c8601181834054320805acd6dd791794de52eee536cec15214a70b277333c4a8875932b05dd0db92dddcd2b52f01ed2a81f48590c281016990ca61d90e41252a51b8dcd1d8fa5cb126af475a86b93b05af418254bdf932109051dc32d8ca010793f3218630a04dccdd3b5be4ec10d0f4fc90e4fd76dbe4ec1 (cond (Nat.blt j 18) 0x1060914f5eb47d07d6172e4a8136b0ec8548056f29f2e568177e7f31e67f5773063a839c3a03ac0987542906e9d50a4100754330418e5062adbec7065ac19a20a7630804187e06395dc059c7800063b019a90ba76c3a6671a5cb94a04eb0182457b0e0062c418a80feca58041824064a419671e35bd76cb93a061dae4ec10ec764805fdbb3f6de8106d002b9bc9fd418bc0cb87180419b0677063c81d432e4c20142942847e4818c1f157f74428c18eda86b94b042d8193f5a41018e237c667758632a04329d4a01013892dd4db654390595f55c32d94a017fe4e30608074a656f0639418bf126086c45d85cc6f591158c00e073d76c062d02c42c95218ca816b04a5060dd4842cd28d29c01ae445cc5f9d21486815ea16e4ac15d3fc05ac5671dfe5ce00329950117c0ca5418045e46d05d06d4031d9501414e801ae1000ac77d5a7caed96a040414b01a57801919f8036e18c14b50a864380568c187cb86d93b04187306294d9dcb92c3e5950e41f987439045fdd32e4e81874d93b07b63e5ac1ecaf98b045ad30ca7548044fc4f0698aaa9d6e4ac1b85d92b054a81820c7ed85a0615364ec100f966194c6414f10cb862804187f6ff98621090588dd72e5281 0x58bc9f5be59dd8ddbe818aa139064a84ed291a01dd0193e068cc4ddbe83f425bc118c0186823f0679007246f8068a65b94b0419818c05b95ba0f70fd12c1352a1b86d32b0449403f64d41ecbfd3b0418e686cb32a056f806b60095431046d16bc4c43dd9b95900150858109da8494193406581580193f1a60021a54c193e06b064fc183d4675ba060fd6e57905905f4053e2c18ba063e019b80a7642805ab49bc193c061c8599ff21d24cac15b6a5c874a04183b06f006dc7906a46a8fac494190c820113a0a4320804850c828123400ed984046a56904996888c83b6196010eb288535ba75439040321d481062bc18ed060cc19ad2ea0670bb0a76418047ba971d9281a4c763a046da61d8ca41170005a829d5060164182b1ac060b45b96a0443501cdb6e190a4172c063fc2a19060152a16632616bdb63109076e18ca412f9001885fd1a52fc7983b2996010094322051a2a32e5281a6cb94a0419bf0a64328043c944f7065a81d14cd5c14bc18c2e0036e1841524579077063b0192106481f80e0679032dd5201258d0877e7a01f11fb7a92b70eca418054f8029504815e41fa1fb75cb92a043b1d5201ecfd97a053374b75d92b040063b969818bc06a0019a9)) (cond (Nat.blt j 20) 0x16ee069d44b83b1d0a010bf0f16add364ec1016b1532e4e815b61280f6060f82ddba8ac08068fd7d41a2f060fdd294ca8164ea7b542a043b150a0100ec65407b3f6d6816ad5364ec1440142d02d439d0b75d93b040062acd903842e4aa03801a3600a4324041a6675cb93a04290842015aa0c754280659508641017f85b2618c864113c08186a181a200629009865429057c8150842010668261908641724066064f019fc0019eb061953e019fb28182afd9321905d298ca81b85d93b041d084201063da61508641002d019a406688a0659019e5732060fc18e2061a019f5066a87f772194e410608c18785e75e6207135060e8665cb93a049a93c05e9fdfb3f65a81fd932090418ad1694e9062b83efb3f6da81007c87fc7e09c92c87d8013b4b51f11fe1e31f7271061d12c47d41875014ac48c5b17981833061d04b818735ed1aa17f46e0078c1b07e96e11d190096323061da4cac11b53c196d068a84edfb50b91dd1cc7137061f06ed9c860c25f7123064a84f419ea063b0a8818701795ea012a0401ca13bdbe97804f1784aa19e83f97cc186e5e93321b4cac1284b0013c4fa7274746d6f819e65bf064983f1bb979d7c4186c001869062ac1fc19e507e (cond (Nat.blt j 21) 0x41a2b065c81ab585cb93a0440689c1ae41f5066f5eadeb04f42a019a6067904f81bc1aa4070064a819e206b94ccd8ca442c1666065b8c9c1aad742b91b0405fc17963866c062bd8d01a6d0a85408044c4c801fd518842810a907c9876219041c01e418ad2ff069f84c0eec29d8820106ab0192357032cfdb6209041ae5062f1d52d8ac1005b01a780649019b663d7a14419fd0a45f5601e40060a4192c067cc1845ada3c19fc066c9e846801f43b69d6011a6062065346a44f0329d42010ca742805dddd610ca81875910b04baded031d0ca0100c764404ad31fb6da816e94766a6b84d93b0419fb4e50756e10b646c1a7d864a045ab1fb612810181c806ab5b91b017997c58fc58c3c869c58059c906a075007432405d214ca811632b01831d4ca01a75b93b045972bb65e81caedb7a05af5e004d0594a99af05981b41963001a7b0ca5428044c32bb6d68113461ae4006490263413817c6fa0019e2065e1d9fe61d524106213b1ad16f12273f77ea64b93b04363906200ca8640419e30018a1758642a05bd050019e80ba067989fa9b2e4e810bc069a02f46b98061f819be4ff063bc1925488066ec1971665701978987421907e5908641a7cb94a0432dd0a01 0x11360c1b772d0c6417ff0c1a37001b1e57f7a90632371fb001af5a75cb4b05cf84526430a040060c84068c88f029d4820106bc418c01508001068b84e81911515e407f76fc06423a0651f45787007e86742640c1abe22c6e222a7a1db86319048e1b069cd5d9100adc19b91f022d1f1064c9926b5755ae200065f507e51312612c3003b83d0ad44d4193432d06ba818f900806ba41a296f913c23c5460e8066d87b43d84065bc184a9950a4c6c10cb9548040065b552654d6a15bd094c4281001ab42226b8777495b5c065a9b977218c6415711c1a6900192c33d64ab41968069f819e466800196517b06b84192b067fc4acab261d8c64100964210438c5605e15a029508201426310a040068fc1afc067d43807065805d81abc175726376e50864176d34025908c13c4910230563526431a04d0a52108069721ca8100606ad819f606ad5b99ef9fb88a5fb01d4842016e028193b2d4fa18a4c6c1652931b043b218a017650bf01bec029d89017620a72108046064d43b21ca01066c21ca4c6c17b4536db9431904150c420101ad7f6e4c6417bb642931b043c80129db932190459ca915b82d15bc032e5501341abc1f2064dd5b0585eddf95a8cc068d01a322ea))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x12b3068988901868061d42d42d840ac739db42109051d17eaa1ad0ac15fa32d5f8062dc0735d9652190477a58b4c6c1062d16e97d4000d976505fc459410c842019653219042c45b45b99d41d88420172270806cd01ae9067801a722a5061b0684aa47e8580288206ae4183e061a9d842adea019fa0ac067f16fc19fb0a30a40d82b800182f6bb2ab1019f9067ec37340ca86280419b52387280a12b306c916f57d81c002b572f1d3c818ab067b552bc20bf82849c56f01dc00aa2ef0a006c1f906b2f006c881ae0ba654390432994a010018bf067881aa906df85e8a8818651390cb7528041e88060a1ad07067dcac1ca819e50819f4067c8298bb01f07d400cbe07cc9ac7d01ed6d85067c818a52b6ba86319041c0006bec197e06794036d9541067bffb64c6412e0062066dc18c0069c5b001aaa183647ac38838dde6dd7652c1009a019ee72106c9419bc1e9060b69d6d92c1060e1cbf6d9086417750679cab019e9067a0006189d9c5067aca90792a1b652c1fdb8649041d5dc819e40680679832194a01067900235248d01cc31d94a0176cb94a04006aa81aa80699124418ab069d41b6a26e060c419c02e50c41341950ca01069f01ae1209bc021d90c1 0x11bc073001a6d069bc3069d81a018fa076068a821241bb072006fcc9dde99a9dec3901cd8c43d4006cd0ca5e8d8dcbd588c1a31069841920107c874bc06d1b15f655086410864208042fc38589589000ff3a7b93ed2b041b0eb16d999a593486c1006e0dacce81b1dd18b9dce992ccac163563c14b958dd8816ccc6216326386220fea6480419ed778a65ed2b0400a506c80bb819a006ad819a93a01b4306841ab862a4b27764352b363806df4ae58e4034c84c12e15af181b2936906cad7e01ab836b758621a041a3f879421a04329d4601068fc18a1063cae53b4ac1001ae0437776b86ed3b043590c9e8fae7f4ec1410dc0067e01ab41b77a41b8d98754905dd01a7b0365908641481aba06bdcd06c80a2ad06090182362c581e06bd8b72d3b4ec12024a50a601a42742fd9421090502b306dba1ae50a8186cb42a06e53f4ec1067bddb3b3ee628100ad018a9061e9fa01ae32bc0b50755f61a9067b4018727e1a6cafd98a05d81ec5cfc1b67483f29d60107c061b81e02ec1c4014021d9401865943b0766194e412782b5062cdcecac4f226061a818770b773a0b8357ac2bc027d76006cfc18b22ac061c818a100a8c1aed2e206d801aef06bcc1a7c068901876) (cond (Nat.blt j 25) 0x10096320041c63068b61d258ec1fed6329043290ca0126f070ab2b61d28100ca54407fb61da41caed85a0615358ec106f9fd9508641301c63cad754a061d758ec1ed7f65b041c26caed74a054c9842c1742d61b07fb584241000329d5012ef2b5181c2e875964b046bc1b2c542761b07b2a18641008761304000d9643041effb590e411b163c06c980068d8036594c167c63fb594e4106da98e529018ef06c8caacaa803f70cb96080432e586010cb96280432e58e0166c66d00cb962059b41a700cb98280432e60e013f106384032e5d0162e0698432dd96010a406bbdfc7f6594e410669003659141d965329076594c641965db3b058cc03f6e54100db94704d3b467e1e46f40f023867f0c67e914be41b6332d06ed81a6006bc9d218ca812781bf2794018bd06e941b386690019b7067959a05b801d95081067f4ac41bb3001ef658c864106bea1b2e4e810c206f06484bfc5d4b8419fe062c44063c06d05d01801b37001a7c06f0c1b351b37c022f2322333240cba81a7b7acd965429041b331b174006b673067c86b819f66a906eb003b21901068bc1ab300e062918f8c801af906de819f4067f41baa081b39068b81b37069dc6dc1a41ab2068c43e43125 (cond (Nat.blt j 26) 0x100ca656041ce5061a4db9ca14c6813ea060ac9b7b64c86412700019a0065fccf0422206ca8890cec8948e4183c38e9832a10a013734b922b67c229001ca306abd4b0ce80329d4811ff06c9ffb6486413e79875219047fccd88808e40364c9411bb219dc1b36223a5b842a04db488cdfc894032426f36e071f40070fc1abd06fdc6a0d881bfd767167009c89e01ba73220ba874b92b069d2e4ac136af963219041afd00ca74204329d0201071d888c1923365874930b044c88841b2c2204af225008271264262a4b932a0692e58a81069bc0365894152f0b400d9321042bffb4c864106bb003b58d416b3003070c01ca80688daec1e772e54e410ba07906fa5ac53f01ae91ea22901211abc69c02ffeca864905c941bef065c80062807fc02a591810a9432805c881c42a594201071941c660673a7453d41bffb59424106d481c74071e01c770c1bf30708c7d81a32b61d68106ffda06fd9b11c015098c6c1066fed6319041c7c4fe987d65b041a3c4419a34c1c3cfed976907fb658641cad974a05d0a586c101da8024c84c1cb942190772e486412eca76b92b04186e0f4061070d81c3763729d86414e57ffb5886417729f592c100d9623041c62071980258c9c1 0x43a9d4a0122a06bac196c1f2064f4aac193c074852910b041d356fe528310a06e0f646c1001aa6067f418b9074b41cbf071a01928007652205d6e4ca81072f9bdc2a148201652910b041b32074b9bdedcf646c1527310a040061d418ba071a41d26069fc0071c41caa062981869062941c4f981cbca7cb85a0418b2073dc3a950a01062ddba003a99501072dc0215088173f20187ba8b932a048edc1021e1060d4a40b1205c2dcc39e074e01a79020ae4c68123b701d36069dc06e9cbed96a04d0ecb8780418640034b92ea6e6eafd96a041b3800182dcb6d93b047a8ed65a04e0f63cd4110ad43a488c60ad8c68193fb82a05ca18c681b87f96b041d2a001b300ea87280403aa1d010ea842807abf71681061e86728430a0470ea7208040a8edc5a0588f15364ec12a8a8c542a069f150a810739c2a084201220cb5d93b0440edb828041b3e82b531a0538c1cf53c0b87d64b06e1358ec1073ddca10c6810003b7280100dca67041a06b418e926806b06c76d781a65069ec1a2d3f2070dc32a1ce0106cb41bbf879210a0661cc8641078065d69ee58e816f00624c9a88ac1cbe4f7070a88b88bd244b241c237fbdc65439065950c64123d074310804032a150123c))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x12b506c98186f07a06eb02941f89901dac069dccec1d36527430a041da7643910b041eddbc180006aa41a79069a9eadea4183206a88a06c8c19eb873941b04214842010750749c1e0d001b760098657041bb206ca08bcd900259514100975370402614dc1241aa20698c182b00b9437041a7adcb9419041a76759432a06a2d0ca81653941b041aa60a5076b01d260b0076760072c01aed060c08d42c81d6c0753108041834064858c6502c107c07e00186e0608c1b41a6200a8756041d2506b075e52a81a647af70024c8541541ae8068fc1d6f00edb84041d20072a43b61d601739072a42f8196b071f01dc207580ad41a6272b2b400bfc18f8068d41d7606bbc62ab073fc024c40c1072949f5ce4c072a32d364ec12fea5cb42a05cdad0b646c1071e44001d6cf96431905ccc1c77a7edb4a048062bc01d0808111b752910b05d731873d91b04085b432a041c7d1590a442c172d0018e187b432a04a92d0f646c172a001bb6071fb6e1086410084320041bbf081af3725241b0ab818e60019730a906590ac819632ad0086522049b08c0f528431a05c901d3b2480018af59dbc0260c8c1009732305d2e4ca8126d06e26406ee01bec074954181bad071d41d6a46e (cond (Nat.blt j 29) 0x1076f109cc4281001c620718c1dff072c36e148641009874504de0037219c10085320041c691818aa3b5069bc1c25077b8029d09010a7420804cecbf1ffc4c610a442c1077cdeb90a0c42810b2009fd5f4bec19382f9019f002e59501076c81db363b064e05070dc1cff077d2e3659681073e81aba067981ca3061b4ebd1981d60067a4192a1b507791fe828828c1c610cbc0ad214a4c6c10ab27b7a83340ad0a50ac076fc032e4f533312a001b3106ee81ded076e01ac1d6a077a81cf306c0688593651681690c1de006d81d6e59281077881d6c0628cc841be0071f46c8e7752fe3ef3c1bbf4000097647041cbb0097437052066125066c881800c840010697717a1a76b91b046b41d670ad076ec1aa607384be82f01da5064f819c1d6500b9750041ceb2e306ee81c8036dd14106706906800bb8290c42017a2065881bb606edc1d63061e8be071a91852f576c001db206877a072f877a1543761b06e150c64106ed21dae46c1061d8bd1da0bc4f8951cc828106ec76dcc8641001db04e1069ec1cb60b108bb87069f01caf075e81f819331807647742ee743b91b041a6e076bc1b28061873b91b041a41f81941ec0063f4291ef41c4e88197e0792be0bf 0x4e90e841c630b20b301fdc1827b62d91b06932d8a81161a4b632a046d41823070d85079a01cf7754b91b04dfc1c3e547210a06dcb646c1001c34063ba1d6d8ac12e4078a4d9a92d4ca8106082d4b646c116c7be001ca9072a81d71075b52ac4073d84ac518391520842817fbb82d91b0403fd0713ac2be001cf21270a7540806152442c1548310a05fd43e806a506f81fc8ae41c3f0758468ce9d28c1ca118fe048c02e63f506efdfc41c25070f818e91a272912b001a01c3a06ec0adc2a06bc1d3c076f48ec1c3c0086542041d39078d41ceb17a0075320041ba5201bbc7ee0ea7548041c60070e8e904a4ed03a9d0a01071881d73075c4c89414fc3f64c424154b932a042b13dcb53190400638c4e41c3f445380541b74062dc4e41e3007532080492bb28d85ed02c0218c42010a70c1c370669418ba7bb0788c1d35fdcb919041c3a070dc18bf070ec0077a81c69070c04074ccf062e01c32070cc50058c210c42010668419a2077a01c2e427530a041d303018b5070bc1c30dcb63190400a40f50f312e01ebdefe10ae46c1542b91b041b0037244c1101e21076ac1de1070b0197a00b6533041df712aa7cb54a040079653c91b05eb01a76070a02a108201)) (cond (Nat.blt j 31) 0x40062fc8c4b43920afd0067cc307adc1e7c23c077cc1e7e0658039a61d4c6413aa011b01c352b5063a01cb706980ba01df707ab829439038f661d0e41dc8743904e9cef41d77064f01d74075ce9fb21a813bd4773be1af074df72e4c6415e0001c3f6fe074c519c1d35072c802194cc1070e372e14e4107e079b00079bc1d2f081afd6fb075c51901d34074c41c3700510807ab0ab01e38d98753907721d4e41075b81c32075ac1d6a008c06075b41c31075a81d6900a97f658c64107a9c8b00071a01cab3c1d7b4ad07a981e6b079b41e7cd654219049909a41e7e22cc87d65b048ec1d68070b01e66075941d64d97f65b07f65842410ed9748048b00228075a88a4025d84c142b961a048a43b6d0a01cbd974a0432d0ca010c1dfc079f1d4a586c1264074d81e6a0019b7875963b041dec078fc8dd4ca582c1ed9f65b06d3654e81001bfe0708c1bb5071a01d70073b4180010c858142f4354280042102041d633e14251e5a4cb82a06932dca810668d9fc1c320719e932e0e811fc0f06331fe1ff2f2699441bb7067a81e73078f81ab8071dc19f2075e860f4066112ec1c60063e801d500812f0654910b05fd818c19ce8c0079b41cfc0649dd52e4ac1 (cond (Nat.blt j 32) 0x4cc442fc064c41a652a3081f2907bb8ab81e6507bc019b21380743fd012fc1ca8328064ec1d2a06acccec1e6a13646b137432a7cb86a04fed0cd88019b0077076b08918d80065901eb5076d18db53219041938a64b53b04cddd068d5c901efd07be81e6407998db01a31079881e637e200d53230419dfddff49e81e68079981e6a065aed93b4ec1caeb96a0419717a0001df52b707bd81ef9001bb9381ce123800d9634041df352507907bd0193c401ef72ef2b507b801ebfdc9651907fb5946415f6594424106781cf44076f01dbfcb8ed6b076619464107bfc0141c6a327510a07661d4641dc87519041db5071f4087c963a051071ec1db301c064c01ea10768001d94d0107a882dd94e010a9653806614c8641141b3e071f41c77071e01db20ecb738041d7400b8732041d6e22446e071c82f01c7106fc72e3656c1067f0400bc818fd007632004bf3654c8641070e819f9201ee16e807aa81ea9077f4025944c1fd9651904196fdcb9519069ee54e81726d98731907721cc641076981c6a0768c1da2001eb70788c1e7f078841be6dc9643904ca019ed00cb95304032e194177cfd532190772d90e41cb8ed5b043ad90a01075efadbf56c17b606f9ae3b25a81 0x1580077cc1db1077c81f2b7dad81dae069ba86519054067c40532065069a55842dc3077c41daf077c01f290728c1daca86b53b0400c1eb807ad81eaf079c928b21b54ec14a0076bc1dae017e81deb07ab91fd2800076e01e26070076e41f75076e898c1e2506efd3c0a98036e1541db54219041b41901bbc7ba0ed9648048fd5d14881d6d073d01cf113b061066a41efa067068a74b53b05aa5307c881de3194a403f64cc1068fd853700f953404a069e403f655c1601d65681ca615cb86d53b041ca707aa41c7607ab53a41de306ee01de4077880367181eb6069d81d630c1920072981d7307ab08f01de10ea6428041de2601de110e0678430018a107a876e1946415819bfdb9510904043200b953604dc9932e4e81181dba077f94941ea55a70ec6428041ea2c8fd95a053e4187a0fc8648061b2e5681001db7075d41db65e4071883079e1cb93d81d72006060ac1db6076d432194e010c1d01c0eb86d95b044e81d34075c93cd7841e75032e54c241070069948675013c80254c8c10698c3b654e0106e0ed86480403f6554106b071bbf54c8241642951b06d9354ec1079bc02fe064cca941e6d33e3fccbed95a041e84b819aa274075981ee17fd069cd3a40)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41af53b1067cdeb4fcc3e42f01af10bd1837a9068882ed0a01fa200764200400fa1200f807dfc1fa0078882e43fd0981aeb079fc1efc07b122062ec18a6062881dec2beeafcb6a061ed90a81121001f7507d941c31065801fb507df41d2d5e207dd81f7c07efc3876e1d46410e4001c290ed9638041b81d2007585ec81fbc74e2cd1c18f6077c81df107ec81ce107dcc1df4069ac3c429c1da786ed95a055da9f2192810fe86480723f65a8100fec86040065b5e9c1de00789003fb2981078bb2bfb1e81078b8032a1c01017603a82a82882ac1eec06b065a41dbc2ae2a556d0a006b983cb2e754ec10042c006af01b6107adcb932904006591df81db70ea870804aa03aa1ce01076bdde61ee542816fd87b653a041bfb6e40095301040254c8410bc1c1b6c562070d019304ff061d89e85060180063801dbc0ea8648041ebf00b8653041f7a4b107cec3c02e41bc1c3153f061cc19360ecb648041d6e642b91b05eb4192b6bd532910b0400778c1f34076dc40cb9538041a94e92b8df53dc1b31063701db9077dc1dc1dba07b8b21b6d6c107afc1dff00036e54c100db955041ee807306aa01d053790c1db5077cc1db607af81ebc062d41eb5dc86519041a819f3 0x107aa81eab076bc1db06f406a881bb71ffb2e4e41cb9ed3b041ab7069e01df30fea728072e74cac136fa7b952a0578ddac007a9c2079a81ea26f9623074941e73001e7f00b87470403b2e101065e81e3c73a7675e2066ad6fc1eff36a077b00069f080c1d6406a9c28201f207f8c1ae5009320304182e5ba06f9819a90769019b15bd077a8da00079901eb2141df8073fc1ebe079b42079f8d076916e41ea12b801baddf01f6c5b806f907801eb95ae533078e292e18a81dc86219040076941a752eb079ec18e97795b5001eb6078c418ea2e907ae41df3069d01e7a06d91de21f2d968106dc41bbf079c86ec1fbb5a9079c54b81a7fa4c862a041e3ddb8621904072837edc93219056bd48c1bbb37f864c93b041ba5069bd6c4cf025aa6e306ea01eb307abc1eb0001df0077d41d772e5076f400769c1ef35b03330076526041fc1ca900b8765041dbc5a2077b431d952012cef41d65364181c3a0a05f30e1ae5528106dfd2e84e400b900da867042079b01f25069993e04dc006685c801dee07dc01f7b4b71366b16f506998be45cc1f2d0019f83e53f807dfc1f6f07e9c1fa607dc43ac4ec1a700ed9848044d21d64c6c1842931b0509d442811e80019fe07dbc8) (cond (Nat.blt j 36) 0x41bab07ba1bbc0258901bb807081cf41d81d7207b9c1e30064f81ee606f981e3367b0628cb3f8066e8030187e201ba862306ea43aa1960118a00b8755041be106fa43fa1d201078e0187f3f4067f019f7067efa3f65a81071a01e33a7e865a0407670789c1fb507be8367406aa0187c06fec19f907c8800798c1ee6077a81821230078a96cc073207ecd9c8187a546321a0419f67fd07bfc1e7e001ded06fd01abd333079dc1ee3332064c41d6706eb419f507894187806eed9c0073807af819f8077981dec079943a9d060106edc182d331067cc192f012f41ac4b01d5373607af019f6775077901dea079a42d0cec1e6322a18cc0cbc576a06aedc996b56b1b8c183510192e5fa63e64b932a041ba307ab401d0848107ac5d84006bac29cdadeec1c23002b937ba0a606e060c40075f9eb4c2c2b41bff40032e4d4145ee1e998e372cc824100ecba4041e605f546c0eca6480772d94e4177bdc321090403b2d90106f801ae4a65c32b041e35325079818a31974cac172a001b6406e9c1bf757b5ee001abe07f8729fa5ac106cac1ea807a9c1e7c7ad3b753d06fd4ee5ce4dd400798c1e620a90a86408041e31074c4d07f06fc7f72e4e417aa649320a041e28 (cond (Nat.blt j 37) 0x10629418af17c0a19418a73f4154b81e6910187506bb8183ab93d21b0418e7062c01a77062940190c5c14e106284186a063fc1f2707b903e8073c062e4183a062a41e71076cc1f2607bb12b0187b0698401bc0a0f19a16f19ad2ad7e1cec187f062a01f2501906b981ff40a0dc1f361b80a0e46e418a0078c418a21c014c84411ba3ed0bc119a58f14a97d98e819250096213041a2ba4b853a0448d0d06f83f1990fc86ec6079d07068ed207ab4197807080de800a0de5cc842411e0078a40523078f81e3f079801e610689d9c018a4009532504fa03e018b006ff419803a9d081581e6f067e01ea900ec7460419f83c1f243080b5079902a1cf47068d419720b237607a9cdd03a988601874920b040298c841068aa996e4ac1070b01ab5071d06c68ee14a81001a3026a061f0187d001e27070b83e01eb10fa8648041a2d076818fc1a2e268fd95329041e3d069941867061e83805841ee1061e43a18c201064fc0061cc3932bfb128100ca740040543800593c41e2c078b840e77f27a7649321a043aa1c6016a3068a4006e801aed0b9321804187b3b307afc507cb4d801f3011d9c1a277a677b077d41e7a079d08ec3a9d020106bf81be6748652a04eedbd01cbb 0x41f2307e899e81b7c56f1f7065d009875329041c370076536048b01af106cb7654c8241069f88d419ed329510a052015dc1d6700dc963044fc19641ac0ed9628061fb65a8100ed9620403658d810ed9738043b65ca016f906400b9656045e05e418a000b765204037255c1061f01e7707bbc4901e760639d54670688028a622900cb955041a670799e1da54ec1649532a0419fe074e48901b2806d981c7b06d9f72d482411bfb2e5641066f018e70669bfb54424100cb742044e87164cb546c16a73a3001f6b1436a6429d2d4ac107bac1f6507ac81fe507d8c1a3d0e7079ac0721950b041bef072b01b72135070a80561079f01e7d079f81e7fdc521090418bf6ad863952b06e4f14ac107b941f3f00b87400612e18e81069d81f3b063a42a18c201001f20075cd2b0287107bd01af70a09428680a0a802614cc106fa41eb6242079d018b8062b81efa077840476e5486410d9e18961d254ac1062ac1ef7076f8006f881c7ff5321090758c8424106ea36e7d4ec107cb41ff807fd81fb216216c07bc01eef0018af07cb81eec00c8742041f2c076e018af07c841ee87ee079ad7f81ee7db53209059c01db413d076f80192804cc1aeb07fe4283c07cec6f4283e))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x116d987d53b041f2506ba0e2a756b2a52c0309f52d829236f7001af70a0841f3007e801ab008186607fe45ac7b05a829226f60078772e19641dcb651904287f067b828ff078f41cbd0a3e4210842016f256527f84b962a04bd870842a0032db54ec122f1bc001a21068d819fd0689c283a07ca07067ec01af2a8074844d06b1c9c186373b5bb63c064cc1f60fd96219077258864163b13f141b740a39428e70095303049e41abab9c953a0419fc068c419f806888283507c8f72e18e41067d40071b822a85a90a3e428f706df96bc1fb70c19f7122001ae707fc41f2007ae5306df56b81f33a4b652a041a7f120001ff0106989fc4b068dbf9cc8193c4a65b2075e08b56b4b8828be06d981b37546310a052a0292e066b01ba1529310a041ba9011fc193b00d932304eb019c4f1ba928803258d413c28b906ea882a0d987529049d968028f062d07dac19390a3b94a41b75965ed3b05694e941fada8fe96a07fa4c4241ca8e96b0419fdc65e93b0419f910007f9c47fe07e9018327ee52777e436064cc1f6e627067e019fb07bd3197b4ec157fa4c652a0400a084406db1aec28e507bc61f2596817f3072d8b981f6907df41e2863912ec86ed3b0419f312c001eff (cond (Nat.blt j 40) 0x10a1c075a20b9542804293b603b26160169d8953258e81c54d63b07b27f5ac1700d98761907721d86410a1c01f38011075ee59764ec13370a5cc297500d5aa0777b60a5c82973a5b962a043b61d2010a5c9ab02061b8d00292b0a6ac406e901d763243230a489a97f65d8e416a532937a742931b0405af006321505d5258ec1103b65d601fd97619040fd9876904bec286a32a854963b0429a10a4915a8000987530428ac072f06c81cee03b3e61681ecfd95a0661ff5ac1954d63b07f58c8641002929077d0014c84c1072c97e14d90ca8157d0a5d4293a07cdc28a652c0a0a9df1ca029370a5e54e5ca8282d06ddcbd94fc29760a97548041f652ef07efc006ec428bf0a48801d94c810a48ca903b02924077bc28a10a975380401d50d413e4fed9659041ba206eed7b01e212a8007652405ba81c7f5f1201fef1802a1d1810a5982967065b4292f07dd4c0698047221a10a4b81d3927127307cbd29a13258e81070c5dcc3b721201066b49d006fd4be07cb01aef555c8ab123242ae4000a4fc1978964d93b05adc5f1ca8000a8646047981feb0a290296008293c065d56b9ad5ca000a4f819650a49c4068e05d986219049b0292507fb1be41eb66f74b8 0x1077902b02a54ca0157b4c29e30a9742805f88fc10bd0b8029d08815b636c075ea61d0c6414ff7287c1dea0a39c28680a2d8db090a7d9cb029f30729d998706bc428be06ed13cdca43fa99601dcb8439053e4192b0a4e82064a81c627fe36b001ef3060e01eb4a6ec84a041dfcdc8421905be5585be805f515edc2a594a0107081bddbe0007aa01d2900a542605bd860a5d828af0a2d7f6590e4136efd97439042a590a0106f6ee752931b04f880073074b889029780a5901c3c0a6d4029eade9028e07a256207ec48801dbb5f70e67ae06b888074b4533c874c93b041d695f20a2b828294e3063f42f07dc306f9c28e46711f80769ccf5ea41fbd07fd41ba400ea8640400f3062ddcf81fee3b37a7726076947d8007fcc2e9bbc01d4c9010e2875c93b0428a907dc400a7a428b43e1db24ec10a29c28a101da001d085410a6981de30076412041ebc0076422040190844162a6fd0a6dc29ba17b6594641fed963907fb658a410a6fc29a407e8428f051f98d81b8004900a6fc286e5e419798bd81f300828aa5636b70029616b80758029ac0a1d430a1f428772fcdc8763904f9028f1071940d98763904be028ef3e20718c006ecc28ea0a1b828a70a6f40372d5c1)) (cond (Nat.blt j 42) 0x100a5424042a6000186c0673af06cbc1bb90a6a0296ad986439041bff0029e00780af4a70a4a01e770a48b72dd8e410ac0a19828ff065b0007cbc29260a4801e6644297807c8c1f30079cc1e28079d538002e5d481004b82e5d9429bc0740bc0e1003c41ce30a6c81842a39069cbfb6592416607b106091aa80190c801070ec1d7d078b4363e06080eec1a82a26071abf650c6410a89dd841e79079f029b80a784006cc830a5b4b007654604297907cd81bc00a6f8021d95c10a598407cd160a6f9cf593a10ecb658041b2000b8652042978077c0007c8828f90a3ce1db252c1078e37250864100dcb85041d2b0a5a13ec1ef3079941e63019ec3b660a010a3d0d07cb05077d81ef307bb4287e5290ea76580428eba7ec84a05a09cd9ccddd95e97015dc7001e69061a81efe079b02926075e54814c029f753b06f9829f5829431a048b659750ec1fed4319069dbb52c1001ded07bac1ee46f3078b4292172b724d94310905498c42810019367a407b9b6590c641060a4b901de956307b9c1ee6072c029ee0a1c53f028bfcbfd98a04df5cc4256c4e5064a0dd5cc01c6c5230a590193501ca5c99e9296d90a81071a8da4dcc9a02924002dc02a5d1810a7ec29fc5a2 (cond (Nat.blt j 43) 0x5fc018a3002a5906010aa9c28af0a5f84a84bdd524cac1061e41e7c068c09cc1a750029be3070bd679103072a92d96f53b04d0b96ac0a8f8efc7f4286e001b790a1c10dc286c07ed0283a3e00a9cc2a720a9d40078fbf6594a410aab02a71062f81eb0066de1d658ac1620071898e0286926d0a1b41b76001fa20643218041f710064324041f7d0728951908681481e730054210042a6b079c41eaa066c4011a8c2c9bc01f7d07db61d650ac107de41c7e3c60ae0a9a54858c2c107a9c00b10a9dd0858c2c1421650b042a78fd9630904282b1200a9fc2a650a88c2a6801bfdc00b96340402e5cd0107880bccfb32e750ec12770bc6a3061a81aa86fe3429a906699dfcc1c3ec59418a4a7b962a05e91e983b61ca01082a82982a710a9b8007dc01f2a07db5b876d94b041ef4fd96549041982a3b07ac82a3d00407db42590ca015c1f3d67206106407ab41f620a5a81f6400a8724055cd5f81c29065271067068001d3e0a3078d029ad07cc9ae01f31065d029320a2f1df0292a77edc8754905df00060b018320609429610608d7904e400a7c0297e0a9c01e370a5e4025d4c416745e82c907d98776f0e3a5b762a047a17f040818290a4e508c7079f005f16b4 0x10a6f829bc169001d704640096425041bef1428bd0a38419a0075b85a43a03b2596010a78519829bb16613b0ecfec9329042a322b207ef5d6d906810b907cb8007ba419fb063b41a356401d8848106db41ffe1859029e90a3e82a6f0c800cb9330460c29b606a8d6001bbf06fa429fc06dcc29fb1e986b932a041bbccb9fd3b0400a6e01cae0a6c829f887c932a041be5ec9fd3b0400a2bc010840c10032103041d7c0c1eb0527641a0429fb1c0120071d642109041f32dc96309042a240aac61f259281987d64b0429a70a6b405276ea73442d0a5882a6a737063b828c2aae85b942a043a9486010aae403a9d5010a6841bb7fec94390450a68829a80a0435068a41e3bec8fd6b041fe800fd6350661f4cac106788043287c942a041e3607f9001624c2a630ab8c29725a66e8081cbc3048c1eae064063a829ab062a818018418b10a7adb803bc1efc07bb41fba07a9019ee07dec1b32001fa906eb01cb60a28c29f213d0a1fc29aff63210904713d0a5f029aaed9f63b04025d80c1321960b06d764ca810a0d032d48601002978d97f63b04282a0a97328040072c43e01ea36429a05429e007bc41e790b942180440e30096427041fad062eff658824107db4187c)))))) (cond (Nat.blt j 66) (cond (Nat.blt j 55) (cond (Nat.blt j 49) (cond (Nat.blt j 46) (cond (Nat.blt j 45) 0x41a67000321d941101da60abdc1e742b6079d82b3f2df0a5c7b27d4ec11fd84c932a040075b428e5181db2064401a62070c81d7f06907bd82866865c32b041f28075fc1b829e9007520204296a06e070c41c276680a5c41eab07ab01dad06beb6fd3b04e983ad952013310002e590810acd43b2592013e00a6c7fb254e4132d081eee079fc1db00a0f81a3a067068001e7d075d9d2d94a811c29e20a0f372dd4e4107dd40c96d53b0772594e41079942ae6001e630768d1dd507991ab41c2326d69ac0283733687c952a041de6c95ed3b041c220002a5d5810cac028a40829f21c1e3f075fd1cd1101bff0129c7bc2af8078fc00a3ac9079b81962001efa078f41a2c063f81a3a069982abe4c1b7f07ccd7b8296e0a0c02a670aa06edc1bfd00754150590a9aa19724ec15c29a02e40a2d400ac882b236f50a5fc2935064f852aa07bdc287e068dc192f07cc028b4083dc297706ef028fd101d3f0759804a2c87d53b042af1078e000a4cc1ca61ef6a3078dc4a402ea0a39c018c85010a4a50dc0194c4c1067c4014c840137c07ca41a30002a3e0aa942b2507bb029b40a8b82fdca81ffc077c01ee6401eae082af953d0a4841f330a7c02f85ac29230a7901a29 0x107ee428a8c87d32b041ebe6fd3a30029ef07fd82a3d00ecb85041ec507ac9dd82b33001d7d4a4075dc28a90eb87480429ec07fcc03b2e1c10a8e53e721fb5ac17220040c2075e52801d730ad841ff00a3ec2a630a4cc007da81e6a1af07d802ab90a0f5f901fef0a98800a1d4282f0a1981ffa0a9842b2c07fb828670a5b81f3f0a3f4286b07ee41fb80a1f800c2864141d760097637040081d7447b075b82b3c0a79028f60a8c82a33001f65079946a81f3b0aad0283812966e1640028700a0a81f7807fd458c2b2766d0a188296907ce828f80097431042865078d81eea0a1e000c286e0ee0ef07dd01f610064212041978065901be533d0a0b8287607cdc2863001aa2079801efe07cd81881ba700ba751069edd96810acdc2832076942aad076f82a791c29312a8068f44b1bb0fa429f90ecb718041af3549321a0402e5d00100b871205d24c86810abdc2aa600ba81f37076c4cf428be064ec1a7706a8d41029a70c2b620a1c42aac079e41db9079e01e7a069a41daa2a333c6e63ee4af64b952a04cc8dbc1da50730a6a81efc064c01da60a7c02972070c0ebc29790029bd0a4c4196d0a3c82a2a4e0228079e02af90a3a9f841fa5077e4286b0a40a60a5) (cond (Nat.blt j 47) 0x10a6e01b70077e82bc50a3a028e407fe41f2974025940c1db87639041dff0c84218042b7d0afa01d61001efb710ddcf41ef16000a2e85bc28aa13b1a57e0076f01b81fae07eb419b106bb439840a38c28b00040a2e45b828a90a1cc69028aa7bf0a0f82aa5060b02b7000cb876044f5ef02060d81ff90a2b81ab40a3842be707fc81b69001fa11b50a1fc1fe3002076e12fc1db20ae802a290a4e82aa20a5c8007ea41ea907ea07b81f7f06ba02af80a1f5e981fe10a8cc1f6d002a7d3aa06e94510307ea029a007e9c1ae7087b41ea80abdc1f7e7a50a1f02a3207f801f6c0028b316817e0a291ee42a7b0639828a907df46c4287b07efc0076d12ec28a2002b7b0a58429350a9e4296d015987101db214c9d2e429600a9e0296c987d63b0429280a4a400a7f58564202a773a4142a58c601076bc0190c481323076a029fe0a9b02a6dc87d63b0429240a4940601f7e00d96310429751003724dc16c04cd541f7b0a5cccb4036e4dc107de42920077cc197d082b730a5fc1f81fff0a9c8077e077801d490a8b4286a3e306cd872630c28ae07b94642172707aee1e54ca8100dcc2be9d2ccac1071dc8fa13258a810a6c8007b801aff3a507789bfc1f39077ec01ec (cond (Nat.blt j 48) 0x41bc1a400a3ec28eb0a3b01dfd0c1fef07312006e0680100ae8c2c231e70aac9b9830a3e828f60a3ac28250fd9858042ae50aca82b330a0ec28eb07f8c006cb87077e82981eec37e07f88297218010841410c2b3106bcc28bc06ea05fc5f48b82b287fd061aa1ee50a811340a3fc2bed0a0c1a002ae11b52630aefc4c5fb04b94902e190a01001fa50c0369077b82b2c0aaf829ae0640a5ac296c001df307f941fe4067a01b30182b2b06bb428b606e885dc2b220c28fa0fd0a0ac1ce65616e58a810af9c007cbe1ee58a813f30738ddb41cf5b87d32b041e620a7a02be40a5b000aae08ec2ae00a7c42be90ad99f893edf8c00ac85e0c2a2e001e34078d5f941e300ae841efe0a1bc28a4011401aff07dec30ac90d801de50a3dd3c82a3c5690aad403594d41772242bf64f7001de907507eedf07aecdb41881fba07ec42961078d019be06be891c2b38143f2e1e010a8e419f10a9842be407bec1e3b0ed07bf01aeb765072ec2b7d0f607cdced41e7fa7eb64a041e3c0acb4019509c1071d01ff00aec428ac078e02b27002aaf2a90bb12707be41ae80adebb5bf4ec1061853c42b3d0028ea0afc028e60aab5dc3661942410b876a0aced3bc00a99c28a43fd 0x61f58ca81100372d8c15b375b642a047b58003068ee1f64ca8107e8c287b46506ec82b6d072ec2b6b076e804e106de81abe0ad801db90ada81efb0adb02b654c1f245000adec02e1d5017429f700b86500428760adec8b429f10af85d2028370a2a479c2a64101a2f7607952d8ca81cbd875a042b28001a3306f9d52dd8a81cbd965a042b25012a81caf4f736d077f0af8dc81a6a0add01fa26e40ad882b6a0aeec35950a1c02b7e0a7ac2dd90a01002abf0a3f11d41be84630ecb8580402e18cc10abdc1db73c3736fdcb6390428270acf81a2b0a0982b3c0a09429e506e8c1cac0020a0981a2a0a094282443506e882b3d072ac2b3b076a80443b64ca010acbc1b69076a02b3907ba82b3b0acd372fe4ec107bca9f2cca8100036d8dc1079e9d52ccac10a8c420a085cb42b32001ffe068b41ffd06cc01ffcb64d32b041b790acc1d6d88681cb6d32b0400a185c864c2c106a881ff7002a7700b8752042ae40a0ec1da60a6d82ae60b76318041ffb0abae1db64ec10a89c19f217a001f3e605a003fb64c11c2ae91850acdc2ab80aae42bf0102b3b077f4ddc1dfc0a9c82ae0c85d63b0420a6ec1c429780a5e40182ae62a7069bc0077fc1ff1075122002b32))) (cond (Nat.blt j 52) (cond (Nat.blt j 50) 0x106b9d2001d2a57206b943b60ca0100db8370403720dc107bf83b2cca01dcb310904e06bc428a206f9dbcb8d93b0696e0ca81a7b832a04a3c01d4c981875210905d6e0ca8106dd07a02aa90a38297b6528100dcb77042a390b29f1d764ec10acc81fec06bc4283aecfd87a041ab7d86f93b040072f84e82a340a8d41f3c102bf4140069e41c81bb5141cbd1390a8ce9dacc6c10a8cc70ecb728041bb60a59802e1c8810a1a42bf00c1f385f707fc000a2a9d941fe70a8bc28a80029650afe02be00a0c42bac0b0b61524c6c15b30a0b8eb800a5ec28a00a4d4297826600865410428ff0b0c420a5882bf50a19018f8002c68065a428a50b0b0287d0a0c400aee82c210aebc2ca12650a1a02b300aea9d902b31062985bc2b782a02429780b643280429670a5cc8e828a20aea04601d056428ae073b49942a290a3a4600ba7610403650d410a2a0286806ea41a6c073b400abf029667c283e0a2d028b60140705428aa2610a8972db652c10b763280428a30a2c8006e9980710c2bab079b42ba90096537042b3a580382af60a4cd2b01bff0a6f91e990a880018c41411f36f70acbc28a40adf9be01def75b631a05d6e58a8175b972a043b72160106300ca857042971 (cond (Nat.blt j 51) 0x1501f6a0a0f41c68071b0187c4734ff072a45e81ca8061fc1c74071f01c6f0a2d81f7d07d802baa0acb030a6d83d82b3274b621a042c3d013d41de807ee02b314f70acd400adb1fdc2bba0aac42c36067201d351b10b1d42aac0aea41ec2ba407c0a7c028e40a78829bb0b0f429fa0a2b82caa182cb5071c42cb16380b1bc28ad0a2b0306d0a3b61524cac106c902cbf0add0055d2e0ca8164b832a0419c35a000282e073f42a220b3d805829ad0b2bc2c3c0b2ac2b6f0b1a428a7007a890087543042838dcb8549042cf10b543280429750b2fc29340a48b2d7652c10ecb5280402e148810a3b828a60a3e41c200a38018196e0ca810642ba0a48c1ec2a7e0760a3901c22002c2e6e20b19c2c2f0b3b070a2f82923ed9f53b041bfd07bc118028f62702f2070f028f40b86528041c60cbd952a041e3f865930b0429a04886d9428101800b83220552e0ca81502bae0ae982a9fdc3cbd932a041c6d342b6e302a740b1d42b710b2c42b6c5b9073a800a0cc1bf90adcc03e58d41cbd953a07b5fe5ac10b1e43b5d52010b2b03ed4ca01d75f93b042c6e06e9802dd4cc100fb7540403f6dc0121b530a0428ee443b2c86010a9a11cbd832a042b6106c801ba20a1a51 0x1b8d632a0432e08601218430a041aaaa7cb84a041f6d0aece61084241002ce6102aed06fb58a42bad0aea82ba972b0aebc6942bf50aec82c7106bfc2bb3065882bb90b3c42ced0b5801fee0b1faa2d952810aec02d37428531a041aa507da400b2b8b1e107ce02c6e4b90aebc2be4141c6c0ad9830b3a82cee4b8b6d953a042c3901307fa42ca6071b83b6d92010a38c28e26c28c1bfa6320aec42b74061b41b2107fb81fed0018300a7a02c770b4c050b3981bf80b2932fb61a810a384297106fec2ba90cb72180429f9b7d832a042bb700286f0b399d2d94e810aef42bb5018c82b360aecc1f6f0aed01ff6b7d963a042d330aee42bb8002bf04fd073e02c760b00b0f450a7dc2c6207c8cc85842c162fcbd963a041f2f0aebc1d82bb432b761a042ab6001f251b107ca12a42b7f282bab0a7a15841cb40abf02ab50aec829002e5c8810fc0a8ac29f80a1f04d428ec0a7d029e912d0a8882c65085ec28f51828620a3cc1c6d0a2d01cae4340028ad060881b7d0a1841aa54fb2ef0affc2873070e43b6992014f70a1dc1e770b3841fbd4a507ee42cb7a65d93b041fbd07e982b2e00dca65042bab0adfc1deb0acd02b380b0843bc1fe00f0005e028f00a4d41c75)) (cond (Nat.blt j 53) 0x1001c77865d94b042a7d008643304293306bb029340a69c021949410087525041c3f0b3a81b480ec071941c6375cb84a041fae071943b71d6010b1ec40ca7648042c740719429acc76d93b041bef06fc81bf3001c670abd431d8ca010b1cc1c630afdc1c610039c3a9dae0ca810a0a82b71077a69fb61a81065070f400b2c828aa39fdc1c2d0b3ac2cb300a8546041c7d0b5bc2d7006afc500986510598029210addc2bf966f0abfc3801bb40651fb07dc93cc2be90aff830afe1d2e54e810760b49c2be70b48c28ff0b384006c902bfe0b4e82d260020b295bed9cc2d390aef42d360ac842d78001f6b07db82a82be50c2bf60b4c2a1b24ec10abfc2bbb07df5dec1974482be3002cff0b4e028af0a2ac2be20b4d82d37070c81b30141c630ba0a50710b0f42bf206c801bae0abe72fb61e810f6070881c330a6c32f619681b5d832a04ba8ac800abe81bfa0b0881bec001d7d1f80b4bc1abccb7d95b04c073e1ef828f50b3e4286d0b3bc1bf90a2e195258ec10098547042cba0a6e428b20b1e81bad0abd81bf60a4d02bb20b5b8196b0b2c030a2be9ed90a81774060fc2ca3075d42bbe073a82bbf0aa9c2cad0af881be60af90007fd81c6da7ed65a041c77 (cond (Nat.blt j 54) 0x10b79c1a6f0076516042c6b0acd42c6c0b0d02c37241b3518584c399b02d6b008542504412d6f80b6802dbb082b8c0b1941bc3902d750b0d42d710a5b42d2f002d2a0a7f04ec2d2e0edb728042d6f0b1ac2d73002de66b90b4a01ce7002b6d6a90b7941f42c68009872506086542c100183b070dc02a19541081c690b0a02cbb0ab8001376b3124102d61066fc2cf50b6c826620670b0f01982ec2d6c0b0b02d680a5902d26001d270b1882f07cc2c3a0aad42c3b0a4b7d932a0400a5881ca80a5982aaf0028aa06fbc28ff07394024c8141dcb942907fb650a410b5ac2c3c202aaa0a6bc1bef1340a9e802590c010aa942aa63740a6bc2a6a33b072841c2b13013807eb81ba80a9c41c7a0a6cc2ca70779c29ac0b09429b40a6d42cba7e814021949c1071b81e20073f830fb071d29b2e1281071d01be8071d800bb5828f9066a83061071cc01670728428f80f80fd0ae9429bb066a429b60600a6b01c720b5b6db60ca81072e01cfa001cb906c9c2915066c42ca1d6612c10a3a02a6a875d94b0429a40098437042da007df42bfc0a5e02b321030acdc3cc2cfa0aa8619364ec10a4dc1bb10a6ac1c6c1c3dc2cf00adfc1cc1d00071e829a0070d4297f0708429aa 0x400b4b8c0a7adc8c1ab00a8c01d7012f074ac1ced07ff8197756e0b6bc2a600a0a01d6f245f81d2e0a3b02a2a21cd820b5cc4c02a2437e001ced0a1e04c4287b0a6c1b0a1f02afc852930b041d680690aea21464c2c10e9b7d952a042d230b690021505410b1f829a60b6e5d2e14a810b1b400b8802bf7741d30074ec29a30b8074f03002ba70b19c2c630b7fc1bfb702ae6074e82a220b7073a2e3650a81b8d952a041ab7074e41d600a6802c690a69c29fa1e5075a42dbb06aac2d36075e81d7900297900dc933041801cff0a4f40364c901b8d932a04d182ba1072842c610b0f82c3d0b7e42c4021d8c410b189ff08e01bf4542abf0b4e960b1942d240a6cc1cf90b1ec2c660b39c2aaa0b1b02ae90b69029be0b68028a1102db606a9818bd0b4b01ca9082d310b50b1902deb0b306ce81ffe001d730b5d8021508010af07ff01b3800186e0690b6d81baf002d600fd0b6b02df30738429f136b521610b042db01370a794292d0a8b81fee0b6cdfe402e148011aa1697740edb528042cfd1720add01a75b7d965a042c6c0eb081c350b6c82d250b0f000b6e02d3c06dddd6e192810a5dc2ae0001c81cb40a18829770a7a02dd94a0100521010429bd0adb829ba)))) (cond (Nat.blt j 60) (cond (Nat.blt j 57) (cond (Nat.blt j 56) 0x42b6a0bf0029ee0b84218042c600abe82db50087427042f0021909410b6a81cff12d0e8001c620b4d82aa20a9b8f802a300b0f400b4c0308283c0b5c82cb30b4d45d42aa12360b4b4ef418e21fb3a5074903d000b5bc2c630b4b07f42d2000780c0af9c2d29102d700b4a02d6e0b4a82d2b001c2b0a6301d6a08eb0182e202cf80b4a8ee82d270b4a42a7e0b5bc2d280129463680c6f890af942db500cb754042d3b0b8a82d6d0a0bc2d6b001c66070ee619042413b80b5d42daa0a9e8025951c10b8bc2d2d1f60b5a82e270b5a000a7802c33075b42da800e9418270b3c42d2337b37a0020b4a81c360a9d8ed001b6a76d93b042bbc0b59c1bb70fe06ee429a50b8ac2b2b0acdc00aca42a2e0abe42a2f0a0ac50c0250c081182a630029f10a8e42ae8b76d94b041e7e068a81d3a0a8dc2dee0a8b400a0ac30a7bc2a2e0ab981d39079f400a7ddcbc2a3c06fec282a3aa0c2b240829ee0a8b42ae5074e01e7c002a640abe42a3d0acb00074e028f60a8d05075b4eaadf650a810b59c7aa1924c2c10aec885d902810f30029b0074f42d780acac2c230b1e4dd81c290b3882d3f36c101ce4075b552e18a81b5d962a042cf2001e7b07c8a18a4c2c10779905d88281 0x10b2f82ca407f982bbd0a4b02cf50a7e400679c29f60b3b820b3d02bbc182de2076bc1db00a79829ea0029f70b2ad952e4ac1002d790b2c42cfd0b8b829e70a78da9429f5076b02cb30b2d321b64ec10b2d42cb6001da50aedc2ba60b6f42cf2076ac2cf40a5e81fed073d800b2fc2d2d07fbc3069b01a6f0acbc1a680b6a02ce90b3802cea0b8902af20b8a178c29a30ac9c2cf0179db8f53b05cbc2d750ae902db90b6ec2cf00b3c82cf10b3f868c29be0a7e0296a00b07b842d3c071f03b660e010b4db2fb65e810b3942da30b2f02e780b3981a6d1b70acfc2dba1b90a8cc20a8f01d7c1ec07a902b310afe82b2a0b6b029220ada41db50a6e82a3a076d029fb077d55ec00a7d01f48e03b64c2011f30a6e41d7f0b8a01d31102b670e500d95350403655141079b42daf0b9980075e82b610ac95f072a41c6343aeafdb7a069bb6528146e001a82dea0b5e02e6a42e0a8c42d7b22223eb9c875a04192c4f70b3e41ba90afdc2c600b3a5d0a7b06ccd0a4f41ca2075e0eb02df2e3652c12420acfc7a42b2f5c2dc2a653f11ee0a18028640bb0b2ec0075d020a18090a0ec00a1882d780b2e42d790b6fc61e8502bef082d7a481bea13206fb01d2a0b8f81c6f) (cond (Nat.blt j 58) 0x100fa81e2043d2e03f34ec0aef99064c2c1102cad0aded9524c2c1217540a0400b8e82d693e80b78800a9881e3c0854218042cb40b6a82b760ade02c2e0ade82df10b780ed81dac077f8a8a16d886810b2b82a144201b74d32b0545d08281001d260a7a82ae40aecc00a8d41d25082ba90ade42b7b078e829320a70028a4070b02a660a2a81e390b6984d828a81a97a10a5f02ae20b08ae5364ec10aec02a210a79c19a80a7e41dbf0fc068f3a4c842411e707ba403a58d41302e3c87b532a041a7f1a6066e0a0b8d030829bf0a8bc29fb070882e300b7cc29fd002de60ba8c2b6a0b5fc2db50afb02db60b69c2a780b6a400b6ac2de80b38d0a82e60078b82ca70ada42b6a0b6882c230b6982da70b6a321ba4ec10a9da1fb6da810b69c3fa1d6010a4e003fb210100a752604722972cca810a4f800b5d02d6f0ba902c740a4b84002e660b8d42cb70b4c02af80b2e5cac2ce70b8ec2d2c0a3902ce90b8e81e7c0b2f420b68c2de0302dbf0b3857cc2ce0001db00b7982bb10b7a029a30a6a800b8bc2e67069cc5e81d610ab802a2b241daf0aec046f26ad6770a4c02d7f0b6ac29310b2b82933ecbf93b07fb2e42412680a4e000b2e018a9dc8f96b042932081e77 (cond (Nat.blt j 59) 0x1ba85439042a3406ba41deb0b8c1db6164c86813a90610b8b818c1cf80030b9d42e230bbd42da4521730b056881af90b7f01ae62fc76a079f87cdad42ce6002ce3074f97f01ea0849321a041cbf077f01e740b2c02df80608589ce881ae4653932b041a6a0053212042e790baa42aa00b8a0282c38f0000c841413fb2e506db42b3d1bf0790b5b42baa7230b0d42c770b3c02ef10baf0196f0b3c42b2574d80cf82ab87f05fc0a4c81cbc0b8801e760e3701eb3402dbea54b32b06152ccac10adf41df9315b82cbc875b32b041d36079b420a9d5bf82b2a1f90b9e58e000a9cc1b225f31f80abe41e39637069802e7806af028f16e56e80698c60b3d025a40b5b82cf2076dc28660a9e81e33001e220c2e2f077b82e330a7a61ee482812f2078b400b9f029790b3d02df1078e4ad42a77a8cb64a041e2f0b3b8286201ad0ad42cf11a80b7f42ced5a984b652a041e2a652930b042866417520a041ffe002def0bb842d7056f7542109042cb216a06ac81fbe0b3a02aa80789969000b9982e700b9b41ab10aa802aa76ba6bb0aea01a350aed820a9a01e62202cbb0adf42b7e0b0d42db23bd0b9d01e250a5c41d3007cb82dbe0b19c2dbd2b72ad1c2dbc2af 0x10aed020a3e42e690a2cc292606a8c28700a2c01f620a2a400a1eda9028ad0a1f8286f07d801f6100014841410828796a20a2ad9f81e780028f50b99428af0a1ac29230a2802925001a320a2802bea0b9e829b50ec0b0e02c370a2f81f670a1d82ef274b630a0428be0b6fc28bc0a0cb2db54ac10a09c006ca4293e0a6d829b50a2f82d21f965329042a760a490300e941ee263e003987654920b0418e696541090428bf0a1b828e30a0d828e00acd41f64ca7d95b042d2408283707ba028b7001f65a8ed95a0428370a3a028f60a0e4283a002d2f0b6c82ca60a3a2a3f65a810b8dc2d200a6f02d3700b6542041a240b7e4507fd505d4c2810a6d828670a2e428610c287c009210304286a069b828e30a0d42834001f630a2d828b40a3c819a500018c81c120018841410a18828a90a0f028a72b10a2f019a20a2c400a488025cc0c131ae01d770a9f82aa60a9fc1d7c0093207042b6b0b8ec2863007640205d2e4c281417630a0592e4c2810b694283b1e70a1c212e4c6810a188286b00931050428e707c8028620a1a02aad0cb63080428620b39c20b3b029a60a29c1978002efb0b6a951d8c281070c800a9f0da450ba802cf5062079f02ea80bbb696e5d281))) (cond (Nat.blt j 63) (cond (Nat.blt j 61) 0x44d867000b591d6e18a810b58428e0078f01f3f0a4b029d0420174b921a049e430a5902933a5ed93a0429315c00a3f028efa5cb63a0400ab8c2e770ab9c2d7a001de60b4802e7606af028ec0a3e41f400bddc2ea836b0b4942d6e07ef02ba50b4ec1cfd5710b8e82d3900863250432dd0601078c820a4f0292b0a2d81f770760a4e01f3802ddb64ac10a1c41df907cd81fb20a1f02938002df10b0b9e9c2cb90b3ec2f750bd8002e610810aea01b40258c1c1342e7e0bdc02dff0b98c2e795fe06dd42f2506d882b387240778c2aa20abc829320aaf81b240b4b82d350760b5881ca80b59c1fb50adf82aba0a4f42d640a4cc607df41f7c0a3f41f2707f8428740a1dc80a1b81fae0a1d41fb26eaf962109041faeca5d93b05cecc868100b6327041fb50b4fc2d380190a4d01fb7547310a0400ade24f4c868100d9327041fb467307e801fa10a3f4286b0a1b828fc07e943fa95201a5e873a0400b4d02aa107b9c20ab9ced02b7366d01bdc1db60aaf41f710aaf829ed06bdc2d210aeac2e7b0b6902d6a07dc82d6b0b4ac18f50075412042ef70b4a0e30297f0bab42ef20b4b42ef90b2e82d35242d2e08282b0a4bc00076302041842ba70a1f04849521a042871 (cond (Nat.blt j 62) 0x42ea90afdde9c29ab002d76079d01e760bbe42e3206af1a0bbd42b25067c81e7a07899218207ee029280a0896001cc1a9eac1d6d841920b041ae600edb720429ac00eb87004283106adc297e77b77c002926a53d92b06e1b64ac11c1b41fb406400a741404029d0401075941d32077f81970782a0c8601418320a0402a14d810b6982fa101d20c86813d906c065add32e0e810b0a81e6c0b6b03b71d2010c4002af70aebc19eb0aec00078e02b760aee41e6d0a67310b5f01d2a0b8c41fb4001df9079af1d764ac1079a41df6079e81e290a2a000a5e829690a0801aa60a2942af30b8c1da81e350b8bc1ead0a5b41e3607ecc2d3b07ec419a1c7ea85a041e680adc800720ab0afc14b832dcc2010ab202d3e078f82dfa0cb841805bd50618c281748630a05006bf1d218868107df01eb2a86c92b0772484241002efb0b5b41e7c0aeb02a340a0c5ab82fa937d0b6801fee074bc296e5a354293f0aa07eac1f6c0a5b000853218042d6f07f942e01d67073e02baa442eb40ab901de5076e0196d078f01975074dc1cfa06a9c2e290b5b02e283c20b4d42d6b2480b5a41e6407d9ca07ddca8d002972e0e810b8ed520c8681854920b06e0f64ac1fdb8329042968 0x1770dcbf98b04293f0a6c46fc19627a8853920b040214c9410a08c29b80b08c2bbb7b00ca6538043a994e010c1f710bdb82f270b7bc2df70b6842e3a0b7f319764ac10a3f400a7b829bd060e4006fe02a2d06dfc547610187c07ecc1b6c0ace02873062edcc9ccc1e2e0b8883070ac2b630a7a02f370bafc2ee90bb982c340bb942daf077b429bc0b76418042de50a0f81e3407fa01fa30038247b4001df17b707e901df0063c42beb079e84d02db10aecc2ea31fd07bc038230bdd53cc00ae94364c86011b3075a4282f0accc2aa006ed43b69d2010eda548042dfb282dbd0b6321805c907b0fd002d94c4106bd41d6e0b7f81e2906ca13b42b6b7be0bcb8fc41a7f5e20cb5418041fbf3660b7cc03fb614133007de42c28987320907fa0c824106fd02dcc8601cb7e83b04007894297d0b6d82d7f06f07ed419829f33c2f6800b8654042db907ba16ec2fb30b8651805dbc1fc29350acf81eb10a68401948441a53b92b042bf500a75360428792618f64ac10a59050bfc01e2e07a942efd6f5078d01d630a0b43b6dce010b6d02fb9cad865a04282f0b785ced886810b6e4296e019f029ae0b78c29b107a0cb73180428740bedc294c42010029b00a0d82eac)) (cond (Nat.blt j 64) 0x4283a7ee0a0ec2fb90a0f428a30a1b028720a1ac00bae84062f8282f0bffc28a20b8b8283b0a0e02d700baa40066cf66194a410ba9c2e6d0a1d429a30bea8292a0a9bc29780a4e029ea0a4f4293a0a480293b0a8c0293c0020bff0193e0a5dc30a7a42eae0a5e828ff0aefc28720a1a02a2f0b9b0287412616a0a6bc29fa0b2b029b70a5b02e330a688287b0a6ccb0a4dc293b0a4f000b8a828370b5b02ea50a18c28350a0d01ff90a0e0287e07781fa5b0029750a79c29780a3f42a2d963ed2b04b061df6e1d0a410e0c429210a1b82ea20b9a02870007630004297d0b5a02ca700731000429237380b8976e1cc6410a8710804292f0a6a8287e87b921a042933a7c653a07fa484241c65e92b0400ba881b2c0a0a429a50a6a8282c7bd064c4f0b7f81db40b5800072d82ca67610e60ba8292e1ce810bbb429af442a730be842fe46e4065942fe60a0b419670bb8d51d94e810b5ec2fe60bd8c2df306aa01e221210aee02863582ea71c2e7f7a00a0d028261e7063fc192e0b8c89d82dfb0a0a01ba406e8cab828257b80a1bc20af95ee863c00b0b029b20b0b69f614a81db8f95b07b63e56c10bab01ef80a0bc07b507de070bdd400b3a02dbd0b7cfe618ca41 (cond (Nat.blt j 65) 0x10b0881efb0bf802e660b9ac2a760a1a40079d58e4c8681079cc6c4018c84010b98c18660cb8518047bc28f3a76ed3b042e75516320a042df80abd42aee0038a15f1341c730aaa01bfa3018bd082fbc0a2bc2fe20e19418f70abb14c42fa701ccc2ef2281ea2874962b04383e063d4296b0afe42ee80b3bc1b730a5c42efc201eae0b9881c3618307cd01fa50a3cc19780a5cc1eb50b9a050848829b8102b2757900286e0f30f50f4003861077b81c7b0b994007ab428b90a0f1e8400a3c829a90c297a0a994007d8828aa0b9ec28ad07e8028f10b09429790b6881f6d0a990296e0759721bb4ac10b98800b8d95a01f620a2a800bebc2ee10b99c1c76071d55c82e3f0b09c2b210b0e818ed1a607e8429b31b60019eb067882e3e0bb801c740b99800aac82fe00e08c19a40e09419a5066982dbb0b8cc2aa70748c2e38079880258c941dc9632904293e070a82a610a4fca0abb82c237250a5882aacdb5210904296c575009532705ece19254ac100b5325042d6f0a7cc286e0cb8638041924a84b53b042fa50bab82e740a1f02eb700874260420bec1ec82a690a0c0006384293e066b028bd0bcadec429670a4b800a5f429b01030a191d2994e81063fc2868 0x10ba9692e5ce810b1b02b42bf70b2b829657234ae533682d7c00cba8605ab02f616e66200ad302aff0e0b419f10e1c819f30b8a02ea006cd42af407abc1bc1c029ad064e029ae078f428f00bcd03068b828e1060b428b30b7a9af02fa50a7dc2afb7a3062c028e50b1c82ea60a3902a281390a8c299724ac10babc2e4192400021d91c10bb994f402e190010dae02fa10a9cc3f2d92010bdf42eab0a88c2ffd0bdf029aa0b1b42db90b9902af60a6dc2dbd5a80a6e40779d985309076618ca410a5dc18350b9f819ff067f01a220bde818a70a88029b20b1aa92d886810abc829b307be01a429b5a4c953a04013661d8a416fc0688b661cca410b9cc2fed0b5ac2e7807a881882a3c0a6f8192b0a684287864293c0a6cc2cb80e2d5eb000b6f02f770bdd02f73282e7707a841842a3b064a829a00a3882be660293b0bc981b330b2dc2fbcdcb852904182e1b721d0a410bdac2bef06a8040a1bc2e76dcb8629044994e1886811335400b19c19fd0b0e82eb0002fe60b8d7721d4a41dc873290438ac0ba8029b50a1bc05374a600a072bc2be707ad01d82af50bce42fb30beec1c7c0a96518042d655e7081e760b99dbbc2f710a8f830bea00070f018fe0a5d02bba))))) (cond (Nat.blt j 77) (cond (Nat.blt j 71) (cond (Nat.blt j 68) (cond (Nat.blt j 67) 0x10aef038260e2d82ef60ae9c2bbd0bcb82f39001ba973f07ee41ee5002fa70bab42fac0bf942eafcb7d93b042fa84e107b8c01c1ebc0063213041ef0071c0387b078f42fe5212f839230bec82fbcd87f96b065d5086410e2902f7d0bf8153218e8107af81eab07ee7b3f61681008079fc01d9098108382b10382c002c39081a2a07af800e288386e0b298386d013b81b7c0becc2d2807eb02fb90ba8f72dd0e414b94a00b74208041e28077c01df306ba000e2e02dad0bde02e7e76c73476f0bdf42fb60ba802f7a47e07ab41def4ed077c41ae7077c8000da960042c2900d9861059d82fb4142aed0b2fdcd02fb77637c2dbc068ac2deb0b995aac20b6a838eb103001a3f6260e3ac1ce10b7dc19f90038b30b6a1cdddcc1dec0e3c81cbb001eac07ac81ea54fd078fc1ea30719038f17e2002db7073dc2eb1a5b963a0419ef07bd40290c88107a8038af0aef82f2e0b6900294c98107a8438e60e3901ded0e2b42ffd202fb073c00d98730419f30729c2067f438f1072f019f2067c000bbbddd1cf038b00e3ac1cb40e2e8386ecbed85a0766150e410729b2fa61681071fe61fb5ac101c9438e50e2a81a66007dc2e7e0043214042e7e63b0b9fc2ea00ba841ff1 0x1079b41e64079bd2f4e9080e3ac1a82cef0b2851cc38e4079a59c94882bba0e4cd5a038b5079d01e3eb7d964a06d765928137852b761a054ae186810bba61864c2c107b8d09d84281001e2d073842fe00bf842ee60aed438fd0e3f81ee1460b7d954a0428aa001ef607bf01eef07aa41eed0658c1af44c60a4d42fbc0bef420a3a01dea07ca41e3f076f400b2f56070c92901d350bf8060b59fe60c8641832951b04382317fb6546410e4dc1a6c1c18b2010e4f07ce028a412a079a01c75069ac2964481fe8070b928018b1074c692e0ca8127b2fe62c110393452806ed82fff0bcafb60c8641b76d83b0400e0f82c6e0698c1f6f0e2fc2bb0102cbc0b1fc38a30b1ec38f707f981af707b85518c8281079a41ea3832910b042a230abac1ae706b9800bcbc28620bce02be00aef42efc0e0b000b4edbc819ae063f9ba02c7b0b3e40261d5c10bcb42be00e0a81a3e0bbe838ba0aeac2be10bcc82f3d0019730bfb8297806781e9c1aaa0bfcc1f330bfac807b981eec0642108041ebe079e01ebc0f50bbb81c6107b8a92dcca8106b88442cf987429041f2a0fc078e819380a4d820b1947d042ba070802fae068f5bb419a9063e42eae0b1d82cf4068e82f29) (cond (Nat.blt j 69) 0x10e0bc0071b6dd7646c10e0b41aae00393307ce8eed58a1f65968107f84386500cb544042f2b43406c9c406c96d3618e81b4d963a042833073b4042b761a050ae186810adfbfb618641074fed7618e810e19400adcc38ad0add8021d8dc1072c1f502cfc0b2aca0e2982cb607f07cec50e4e82ffa0e4e42ffb081cfd07cbc1e713b052007edc2f22002f790bfec39770bff028620bc841ab10086513042b6d0e2ac2fff07ed418772e146410e3bc1f260e0801bf20a0c43924067e41aa80acc82efa070f429b7001ef64780a38c1aaa0e4c8396d06e881b6406e8c1e7e1fd102efe07be41efb0bbeced41aa70e48c2c240c2ff90bdfc2830071b41e6872b631a0438ed002cfe073dc38e50e3b03939079981abd002ff54f9542630b042db200387e0e5c1590387f075d42f6707bd83725079a81e70081ef10a0881ef452b0bbe41b0393f5304f707bf81e683a6079ac60e4f000e4c02c5eb03001cf20e0e41e6601c881e67079b450bbd81a53d01e65563079a1f894a03939fed863904393b52b731a06d76192813a0001d640bfc42d760e1f509d8c2810e38618e442c106db82b23070b800a3cc2d75077d41f340a5c82832077a01e6aa7b862a0696e18a81 (cond (Nat.blt j 70) 0x10e4a41cbf002df300db7650438ba082ea20b6c42dee7e1079dc1ee5079bc1d2a002ebb070cced81e6e0b7b4fec1e390b8b53cc00bdb103fe00296f0b7c41e7107ec028ec062b419ff079901ee507b981f81eeb07bb54ed08870cb7518042dd442010b75328042f680053100042df93f957e431930b0428ea07af00079b8fcc2de507b841e310b89800e4eddfd6bc1c7e7a10bec82d250c2968079a81fa90a79c2c31078f41ebf07807aedba439320a3a02df307ae80250c4c1002d3c181db407cf42de607cfc38ae0c2e710bac26190c6410b69039397b407ae00070b81c2fa5b432a0618e506c107ad4392c002f3d0b057453ba5b732a0428e00b7ac1eb30b6f01eb20b6eded42db1002e630a2fc2a1977107da82d66063e0392a0bdda96e18e81a7b863a042eb40e1f41fb60e307d8839a87f80e407d91d2e18e8107abc38311039360b50e5f801950801078d42ceb56c5690a78fe594864107ac81d680ac0e4c01e3c0a1981cb40e407ce0386d0af0030e2e839ac060e82b01d750e19c2bad0063101041d6e1e20e1d438770adac1ee00ad9c00b39c70e0b4382e0bccc02194d4107f9c1f2d0af9839690e6ac2c6d0a7a840ad941ebe865910b051e0c9d94281 0x5fa696e50a8107c9c1f2801fd8293107da81f2707f94182b0720c38e607ba0182a060b000b8d15f8b5fa57f302ef30b79c1ffc0baf8e7f36670a4c01f6907f90182aeafd97a0438e475b842a041827060ac182a0029300bb802df20a0902de40beb02fab0bb882e310e4883a9d4201073817da1d64c2c10a4ac2de907efc1f7c073dc1abd002da35e70b1fc2cf40a0e4b46d5a30bafc38f70c1eb200b7650042e2d7e40bea16956fd680292c002ff500dcb73057c403b2dd0107dd83b1d96011ef0c2928474441ffc06adc2f734a30e3d838fa072e4382c0758319364ec107be93002ef00a0d42eb1c76d94b04eb9f94b7fb01d0e4901f711eb582d7a5610b1d83b699601501df1450d82fed56f0bb8c2db70b7fc2eb53af0b8432804a0bbb028310bab428bd7e20b7d838ea07da01eed0a0b729b652c10e3bc3074e41ef307aee610c42417ea001ef507bc9585d6d0ca81a5c742a043881c750aeb01c76071de9bb6d281071e5fc839e7eafdc7a071d364ec10028f95699364ec107fb01ef806a9c39290e5905074c15f94e81eeb0b6dc2f439300e3a42ba70e38838ea832d91b042f620bfef19360ec10e39297190a81001ca50a3a038e507bc02db3074))) (cond (Nat.blt j 74) (cond (Nat.blt j 72) 0x17ed0a1f42f287b90bbc82f350608c2f2900a6541042c391370baf03928060b039ee078c850b5d1f881e3d0e48020e78038ef0e5c42f290b8842e780b9e43935072c41caf0e6dc1baf0a9b00063842061d41cb80a5a41fa2076902e20069bc193407cfc2f280a0d42ef7061d81db50e2a029270e2f029651c2f670a1dc28b04b0201cf4001f61119fc382e0bbf02f2b060c32e7b52c17ea060c01d67060b8007aec2aa9062e080c1f3f082efa0b7f41eb10bca42ea5074ec2ea60afd800e2903a610bca02dfc060a82efa0bbcc292a07c882e3c0a4b82dec001870072cc296407df41d7f0b7ec1a6a07fe0192f07ce82f230bbc81871076c038a3074b829220acb01fac0e2dc28abc84ed3b0697210a810b1941ced002fe000cb874042ef20039b50e5981cae0bbf82df6002eed1737fe0e2cc4fc1eb30ba8c2bad0bf8838b40a307bcc396e0e6e02550ca010e8a8293b0babc392353adcb9549043a26a5b984a0439a20bb9c39bf07fb002ea14410b95328059d41fb007fac2c2b0bb99fb839626438f20a9f028370bcdc38ef40d0bc98286b5b0f9876490488890bedc3add9601468064fe9add968100eba76042e747f00b7b16c4032d914166b11f93f6508641 (cond (Nat.blt j 73) 0x10a3b82dfd0e5c039f20e9c83823863b91b0439760e5e41c7107dbc397b00406fa01a7407df41fa90a3a81ae60e6da97218a81fc864390400a3a42c7e0e5ac28340bff82c2b0e5d40060d18ca4c6c10a18429ab06f8c28320b0a41a300e5ce9fa192810e9ac2ded0e8d020e9a8297b0e58c1fa80a0b82bff07ea438f90bcd42b650a39002fa0b0d01d3bdb63219042e7f0e7d01d640ad8c5c42b650a094383d0a08c00b691fc839300c1e770e0c41b700e59028220b58038b00e99028240e9a43a67063e439240e6803a370e9cc39250abc0032e1501078e03a3e002c670b4e42e2f1c1f6e0638819c60a0a418230e9881867079ac1eb5942d31b042ce60c2d7f0b8881f7a0e6a82ca30ad901e39c64ed3b0428bd0a5001bba0699d0a4c42810b28000e4d01f61062bc28bc0e4c41abf06994283756807bac1fa107b98193b0b1fc027677607e881b7f0bee440c282307ff03933076ec1f606a30a2ec1ee5067883a36069901df6854b92b042c7d07dfc1939003e41ead0e7a43a3a0e2a42fbc07d803a270e8d1a848a439bd071b42cee00187306288183e0b8843a260e7981bb10b6fc392d06ed21d24c6c1071e549d04281074a000b7dc2cb806ec400bce02e3d 0x10bc801da40768c60b7b428fb0bdbc3aa70a1ac28311029ba07fcc1df507f88286e066941fb00ae881e260e4b41e030a4840329d4010a084297407fc42aa80aaf41ff507fd000b2ec1dc1d63001f7400a7522041d6a0a49c383407ff82ead0a2b42cb6075c839a90b0e01b2e0039e5281abe064b03a321b10c39fe0a28440779438f907eb82abd0a4a050e0cc29290b89c2dbd071e81fb00a0842ab90a4c01de60a4d41c7b0e3982b7d001abf069902ff10bda01db60e790906af4192b0e8c401d509010e9a8287f865b94b041de207eac2072942e2a0b6e82e220e8ac1d740778c2abd075d41c780b1881d7e0e2d4006a802e6f06fd99524c6c107eac29ff0ea6528041f2d0bbbcfa4292f0b8e02c3f0e7ac38b2076902fe50e2d9ca1906810e3f01dbd07eb69f194a8100283d179066ac00bee039ba0e88439af0ea8418650b9a039300e5d039aa0fa87580439b100765020401d9448107584192c07a8c2971079c0f07bf42eed06b982aeb06ccc19aa0680bf942c38063e82fa6659210a04fd83a6b078ac2aee07bfc90e5f420a0e039687ec0a3c01faf0028320e7fc21c4069d41beb069fc1fac0e4d4287d0afd438240e5f4397b001f7b0b295ea41fa0681bea)) (cond (Nat.blt j 75) 0x439e10e7891b81b670e7981cbc001ff90b1c01b660738d8cae46c10c2f700eaec29750ea901ff90e59439690be942b29076d829340e482132d8e811000e1a438390e78039bc0b5cc39bd0e6fbb23e5ac10b1cc3b210a010e78321364ec1002ea807ae802618cc107ac8387d72252b0097643043ab126e0a384286d0e9f02aea0e4943ab40a1bc3a7b0e0c0396f0e0b03abe083a3b0e7a43abb0e5a8196907b801b000e2a81b2006efc1be301ca41e429e664193b0e79891e50b7b47986060ec5063a439f30087545041ea007bf5bf82f75062c41eff07afc2e7907f9428b90bdd82f770b58039210eaf8206cb81c270a7881fe30a6e41fe10028320e7d420a4c428350a7942e6c0a0cc1bb00befc38f20029310a6dc1baf07efc29b8076c839f30a79000a1c028760a1a439a50a48028230a19c1e280e1d81ebc06698007aa82cf50b3d81ea607aec2de007a902ce60b3c439ff0e9881be30e9902fb30b2a81bb106fdc2aa006fb01a2d06f983a6b063901a26078a81b390a1d6593b4ec1067f42821067f81b690aaa038f40e3f42b290ac9ae1fa5ac10acc02b2b001f3006be42afe06d982d7c081ea30e8fc393e0bec03a6207ad9006b9000b9c470e3e438fa (cond (Nat.blt j 76) 0x1143a6a0e3a83b29ce010e18c2b310e9903a62070fc39a70a98655364ec1501ba5c86d95b042cad0e4fc1ba30e4f97a55001aed0e0a0397b077cd3078d4392a06e882f755e8f953219053002cf50b3d039f30e1bc38a60e28c606bac28700e09829a806dbc393f0e4d83a3c0ca632804287ea86d93b041bef073ac382b070dc39780bdc43aa50e5e52b839773f2bb6568106df698ee46c10a1c17881e7e30e0e8e400e8fc60b5c8193606ed43a360086422043ab90b2c838380e4941df7077e439700b6a82e69401df00c1ae906eec3fc39290e7c82c72542b90b043aa00e6e490b1d80241a2e073d82f6ba8cb54a0529c1beb001be7070bc2f694a60ed95480480e5ac392e0eaa40372a1c10e0cb2a3656c10b8e039f10e9d2dbb64e81479078e3e55086417ae0e4b41af20e4b3fb2e4641db6f95b041b6f5b50040a2881b240e9e81b6706dbc2f7c0b1e01b6e532b91b041b6ca7cb53a041be0003a700e9b039760a2fc2e6e0abf81db300865310400eb9c18ab0bab839760e6e839f00e7e01d691e70a6e82fefa8ed94a042ca00a4e4382d0e9a42e7b0e6f43abf0e88c38e80eba41daf0a1a03abd0a7b830e6ec39e60e1b8383e00b86310439e40e7801dbd 0x42fac078c039a70a2f41e2f0a38020a4f43a7a0e9f838e40a7982f28074ac39aa63f070d41eb50e6d03a330e5dc3a7d079c02ffb1630e9d81bff2620a49028fe06e32b0e7c800a3dc28bd070b83938070ac1c760a7a439a90beb15a82f27083ac3a300e8ec386a0e38c39b7074a839b80e6c839b60e6cc3aa10e1ec00c393b0e59038e200b6535041d280e9e839b04ec0e6c41c200708c39b40e6f43a7f0e1e400e794292e0a3b802d9514100cb654043b25142e730bfd43b2d0e8cc3a310828a80e0f829fe0e5b81e68003a2c0a69b29f652c10ecb028ba74cb63a0429a80a2e000e9b03aa50b991532d8e810a2fc2ead0a29828bc0e5b028be001b650a68c38770bfb81aea0bb943a6a070802e620bac93063bc28e8632951b041c6a0c3ab61a20ea883ab2658542a0439bb0a4902b600b3881e600e9d01cba0028e30e4b81b650e2d43abb282a330ae8438a50e4804202dbf0e3ec3fa9ce010ace83a6d00a8732041c670a9a4a060001b2d0e6c03968101d210b2d8283f0095103042a670b6942b370ba8d7dc38f70e4c02c720b3bff6d94641001ba90a0f41ba80eba03ab00e4cc60bedc0077e5906ea0190397d0e3c82c7d0ea43280400e5f01b754c1beb)))) (cond (Nat.blt j 83) (cond (Nat.blt j 80) (cond (Nat.blt j 78) 0x7f6e10e41002aa30a3c59b9b0a4c429370a4a83a660a3901ee20a4a050a3a0387e0a8802a3e07b9039b70e9a438fe07b842b750a78439bf5280759028e70c2b740e7c428ee0e5ec2df50ec901ca80780cb853804d9000adb71fb656810ada828e307fd000e4e060e8c82c660b8901e650e580393e0e3e8fe84883b2200dcb67069318ca810b8971bb64e810fec6580403c1ba20aef829e00e2d02ee70bc881fef0ecec3974067882eef0b49cd0e3d438e50e4ec39600b4ccc074ec300cb866041e640e7a01d250e3cc1eb90b3942cff0e9b400e4dc1d230bb9ff6d886414f16320e7b82de80ebe080b5803a6a101aa207d1a18ae46c107f4fb06dda1b2d4e81070f8006da839a50b2b83a610b3854cae42c164b953a043b2d4e010660b38c00a3ec284392c074e82caa001f670b49029f10e4e42ba800192e0ebc439620adc82b730e8d8fa41fe20a7c02b760ec9c3c43b280a88c3b610b48c39380bdbc2ba7078d0397e85cb63a0429a80039a80e9c039a9078cc29aa0acf81e320a5f53c43064b03aef0e5802b713e707f801d230bba829ee0ec942a320bec028ef5f40a6d03bc29a175cb63a0400e3941c36074ac39ab0709c2eb90b7b02b2e001d8d0e69439a6 (cond (Nat.blt j 79) 0x41ef3001c7b0b1b50a1946810b6f000ebc43aed0bdec3af40028fc74cb92a0440e3d0036e14c11039f60e89c1af706d882bab0aeabf6548241071d42b439a837b6240a9c800e7cc3b3f0bc9039eb0038f03780e7cc2ac2ba8003c02f2b53976f0a7841f344f972b0ec0a09c2ff706fc02bf5070f403b659011710688c3a6f0a6bc1fa23c2922382dea0e7b41f79071a439e10b7903b350ecdc2b7e0cb6538041cb80e4b83b3d0adfd20e7f850e2b82a3007aec39e70eb901ebd0e4ac40e887f6e486410829660a3cc1ef00ae9039ee0a7374002925071dc1d732470aec81ce00ab881c27003a200ae8439ff0a8d01c6c0a3c42964071a8293f071d81c2e0718839a0071842dff003ae80e5a02b770e6f428038e20adf02ae00a3c02cbf0a58c60bcd8cd43aa20eafc1d028b71440ec86380439be0e9801c6b070fff65442410b7f00071941c29070f82dfb0030aee41cba070802819982c805260c2aa10bcc839bb0aaf439ba071c3f6e54641072e01f81bff0b00aedd9901bfe002a290e5e19f8293707d0eaf41c3e36a0bd9c2963001f281400e1c02f750a6d438600e1b438620e0c54b429f20e9e4296f0e7882a610bde82a270a3ac2a6c0a6c59610ca815e9 0x10f4075ec07b1082ae8075e800b6843aed0eed02079f429220abd429f3077882eff0bdbc39e31028e70768400b6a02d78876d91b042d7a0a4843b760e2b61d6d8ec10ef843bea0bdb01fb30edb400ef842b270e1d870e9801ee17ac075d43ae906a8c2d7d0a3f83be20eec02da50b5d402e10c41843b91b0402e14cc1cb6d91b041e6a07bc01de8542b61b043b670bd983afe0e28c38a20eb8c3b64079b83b65079ac28e4079a800bebc1c650bcb43ae10ebb42d6f0eb883a67079cc38a256a0aae000eddd90e8f43b2c0e88c3ab50bb882ae80e7e82b200e2b029300e8fc3a250e6c82aaa0e70e1b429a31020edc1aec1ef4003b720a1882977a7b653a043001c2345d940072c4aa01cf9a86d95b041cf90e8b82fc1c600b4cc2d790b5a4036d94c1181dbb241efd2aa1364ec128007ec02dfb0b7f43a200ae8c1fac0babc39f40b7dc3b680eda82bb1541f660e0d81cec0edc41efe0e1ac1983a320b3f42935071f193ab0b8d4d0e1c4297b0a3f038650afa02af8302976072b439b72a4071881cf60bc070f5d0b5d83a3500db913054cb646c1642d91b043a340ed070e439ed67f00db65106d97646c1ed6f95b0723b592810c84328042f2d083bb50ed9c1db1)) (cond (Nat.blt j 81) 0x420a29880e7d41ea7003bb40eac430ef942f7e0eeb43a300eff02b6200954370438b3072982daf072941e2253e0e9e83bfc40007db829a30ef881ab50b1e03a290efec397a0b7a03bbc0e7b439f50e7c038b24aa06e0b6f81ca50a8a02df80e7b82d760018e20efd83bf70e991ba42c770efe83be2069d83ab50ef840258c5c1009651104ba41d3a0eee420eebc39ea0e5dc38af06b0e7c82dbb072882a250b7d439eb0b5cc00a1fc9f039ef0edf83b2c0e7c42ca6753b92b054c9d86c10e7cc2dfd0798c1fbf0e7c82a22003ba96f40b9e4d06ad43a7f0b6bc1bb40efd03be20b7843aaf0818bc0efbc3a3e079bc39716e30e7803bbc069c09e42eb50edf82d6f0e7b100e7b82930076bc2a210e7c401819e70b0b03aef0e29c3be00efc82ea40bdd01e7c0eeec21aa1384a20b6982b220a4bc0082d720eac83a360b3b42a6a30006ab5e9c032a11c100ca8500490136bd0bf143bb60bdbc3bed0accc30ebd4292a0b6841df408d0e5b43af0003a6c0e8bc48c3a3113713601ed81eeb87cb64a043a690e8b03a2d57b0e8bc3a30001f3d0a5c83b250b19c1a660e5a439e40ebb0407ba4686d8f646c10ebb42f6c0ebc02dac0ef9c3bb62aa0bdc82e7a4f6002ae9 (cond (Nat.blt j 82) 0x10ee91607ce81f6c07cf007290beadfcc3b3f0648802dd9001143c210e3dc1e2f0bee839e50adf82f41cfc0edf439a00eda83ab80e9b43a700bbc840fc1620738fb1be56c10b7ac1d2217526664cb53a043a6f0b6f400b6dc1b750e9b81c2e26407480007ea01fa70a5c83a2a0e98c1e330bbb82da516f0e9e81c3f0029fc06bf829ef07e9c1fa61429ed0e8843a620e89839b3203a2e0e89c1df30f27230ece43b650e8a42d780bbb43e42e310b8c83d439ac06dcd6f438b00f613d0b7ebb2fe56c1001e03b7fcafdb8a04b4829f30a7e41afb0a7b03b281f207e901fa30084324042eff0a7a43a3e0ebac2dfd0e8952fc6143be50e5f440e88c1def0b6ac1deeb62d51b042e2c0b7c81cb96fc32000ed955041b3d06db8007cb038e40e8f4bf8498072c0bac41943ab70b79c30a5ac00e8942d261610e9bc2dab0e6e40077843a27082ded077a03001de3077903a20001dec0f0bc2df1077a83a26077ac0068f019ed0a8bc1a6b073a83b6b0ec882e250efbc4cc397f0bea060bfe83b70a8b642a041f2507cdc1f270c1c438bd00ba651041ca7076e000ead0bd42d62643951b041f6503abf6da810ecc83a3500d0e28ee94c86410eca538045073e0bbc1d60 0x10efe83a6a002ba60a7d0382e0bd901b17a81cc015d802fe200edb640419380b49020bbd82ef50aa802a43afb0e3841c300bf9438e00eec43c6e0adfd7a039600e4d8396e0edb8382c0eed01cf9079b82e230a6b03b6c0eddc2d439ef0ede03b726200edcc00f0903c260ed65380438f10bde039260e5a429f00e0a9500036e99810aac003f6d941303c330e4a43ab50bfb039e30f1a82bb0083c200f0881ced0e3b82aef0e48c39660a7b4382740076a0bbbc2f200a30eec038bb070a82ca62470eeac20e5a039380e4e83b660e0c81ee00e2e83bf10e98400adf429eb0e0942f3b0e0f01b2a0eeb438345e1875b64b043c68fd642190429f00ed943bee07bc02cb4072e028200eb940361d1410e9903b6807d942e2075b632a0429029a10bbf83b6d0b8a06b46bc29b51ae002f7d0bfb4029d51810efb43c2e0a8800075ec28ea0087536043a38001fb30edec3c2706be82db31600f180182a702d690e8c81e43aeb0ed9c2c7c07ed02cad4790eba402e5d0810a5f02df2742910b04297a0adb42f770bf9c293f0a5f560018aa0ebe03aa40f0f402430e0bc207ebc3c2306bd84f03c3c0e8b800f08c38f90ea942fbc0e9b839b31761640e2dc1cea0e7601d35))) (cond (Nat.blt j 86) (cond (Nat.blt j 84) 0x107ff01c6606fec4a02caf07ff81fff1260ecac6ca1d2442c1075e42cad47f0b9ac2b6b0adda18b646c1002a2e0a7bc3ca20b2ec2beb143b280eca830eaa8032e19010a9a03f800ebe43877081d7e375077981d750779c2de8074b839eb0b99c3ac3dc2eb70fc003bec7640e4e829b33740c04781ab7ac077943af70e3e84b838750a8ae1ca546c17620a6c4007ecc3aa90f2a83c750aeac3af007ca01ea40e2f82afa0093211041fea0a0d02cf70a4a018c30f0ec3f43bf007eec3ae70aeb02be40e5c029f40e5cc3ae90adb839310a99d7dc18290e5bc397d0a884383b0e877e075d83abe075e41b86ac1de10e3ec20f0d01d21129074a400bc901fb7003bea281e310a8fc250842010a990de81b660a8dc0250c4810edc88f2952e4ac16ef6ee0076427041fec07fac19f8a64b92b042bb60a8c43a640e9943aa606bd1ddc1d6f067102efe0bbf42ea60a20b16310ec8d8982fe913600b86230420e9c55b83a6f0f1904f42f280f1f8006b078d41caa0e9ac1f750bcbc3aa607fa82e301be0edf83a240b7d800f0a83c2c062004064083c290e3dc392c0a7d83830773075ac3002ef90bbe0a942aa30ac0e3902caf0839710e58439630edbc383b07ba438e3 (cond (Nat.blt j 85) 0x43cbc07fb43caa0bb809cc28300a8ac2aa30e4d03b792750c2a640aa942a670f2c820e6881fae1b20ebf82d2d003c350bffc3cb90bbbc3bbd0accc6b82d2c002a7c0aa882a750acb0282d0abfc3aa707eb03ca707a9c2a7107aa02e7d07a901e7074cb82a042db45290acd418320ac8804720aec83abc1f80a9fc3b75082a7a0aa802a790a0ac3ae00ea941db8002a7a0aa803c650e1a43bf80e5f43bb5076dc38bf0aafc59c2beb0a8982afa72f001ff0342f3c0bb90ba19bca0a8f840c3b3d4700aec03aba482cf20a9d5da0026190c10a9e02bf00a8d03bfe0e19c3bf62f70e5ec2a2f0acdc1fff0ae902ba10ae99d841f2b0a88c38a8002b690ad9c2baa07695ba838b7102a360a0a0392c0adb83b360c0077b0293b16607bb80143a31543b3d06dcc2cee0a0843cb20f0f02a210bb943003bad0eee140028240ada830e8bc29f90b39429fc0afd429ec0b9cc2a2000d8545042a210a1c82b7b0a8b1cd82fe80efc000adf42ce70adec3c7b0addc00a9bc2a75079e21d364ac109da02b610acfc282007ff42b660ade400ae9470a9b02be6003c3f077803c610b2a01de20e4b41de30076326043a280e5844f029320e4ec2a2b1250f14a10bcac40a9c429fe 0x41ffe27802a2d94a810e1d02822061fa0ad906810001d5080106db42ea60f1c03ba40f1e000b4902d250efa42d290e4b03c770e2d43a6a0e6f42a240abd400aab82ab406ed82aa76270abd419690a19828650eae03afa0ecf43ab9071b43a3a0a0dc3cf60f3842e362ad1c28e50bbe81cec0a1b02d70083af40b1d440eb901ea30eb9800e9a83ae507a881cff0b8ec3142f6d62f06f941ce10bca01eaab62d31b0400b1c83cb50eb802a280f3c01be207a941eab0bc983ae7b72d31b0400a3cc3ced0f3b829f30afe029f1003c7b0f1f41dea0f2901d6000386f1330660ee8c3a330b9943bfd0ecd832e1c2010f3c41fbf0ecd83bf8064c428210e6e028220a0bc287963c061b8f0f0c480f0d83c79077e83c7b071903967077f4397c0f1e85dc2a667e3082aac0a8e42837070d82cbc0eac47077901db500347d0eb9df00b8656041de20aa84e0ed8439740ec902ebf07ff45b4bc000ecd838b40c20b2e43ce00f2f43c270ecfdf0e5e01dbb3b2001db10759c1dff3b1782ce6076e83cbf0f2f000ecf83b210f1f03a2606ff81ce50b88ff6548641076bc00bd8c2eeb2c2afc676182b720ecc82b700aecd4901dae6f30bdcc3d83afd00a8624042cf8070a43be3)) (cond (Nat.blt j 87) 0x43b7d0ee983cf10ea8c00b18450abf01a42b3d0f3c03ba50ea88007dac28290e8e828640a0a800a4ac2f60074dc2ca70a2c830eec43b740f3bc3aff2680e9e43a280e2843d2e0e8981d340a9a43962074f03c760a8ff21b652c10050e9f83ba50ee841b43d3d07d861e4c42810e88c2a61075d02f6c0e4fc2a3f0bd8819ae3659281a7cb62a042a64062e9fb800a0fc3d360f4843b7c00b9822041f2f5e20e5a41ab7074ac1d703839fd0e7ec3a29103cb90a4dc3d310a8883d320f2eea3655281075b83cf207cdc3cf1075c19464c2c10028b371a0ea9c3cf00f0a8bb03b720a8fd30bea018aba85d94b046079c840e1e03c2c0b6ec30a8c42a2e0bafe9d6ccac12b60f0d83c2c0ba8c3c2e0ef982ea6001f610a8c4902d97652c10c00f0d03f41fee0a0cd366d2e70b2883ca90e79c00e2901aed0f1ec39e60f2a020a8a01f3d068d81fed66c2e600c82972d8a812bc5800e4b850e7c81af806ac81af60a0bc00edb6280402e588811039ed0e38c03b65141629431a041af3009e039bf0e5a43aa14a010f0a000f2843ca0008542404021d50410abe029a207de83ce00b4c01f6c0e4909d82a200b1d09dd8fc30ade03bf90f0943b2807fe83b2c872930b042833 (cond (Nat.blt j 88) 0x1000000f04000007c1000002f0400000fc1000004f04000017c1000006f0400001fc1000008f04000027c10098763040261d9410cba988043b72ea010edba18043b6e8e010edba48043b6e96010edba68043b6e9e010edba880403b6e88100edba4043fb6ea0100ba961043b6e5a01987b96b06a1ee5ac100b976506a5ee5ac100dcb97043b6a1e01dc987690529429e93361e206587b661da41081ba806c981bf906ea43b29066b83d3c4e00a2ec1bbc0adb83d290f4fc2afc0a9a03c784a300cc4296207c066e42b250e5d829f60b2d81e690acd42b340b5cc28bd0a7a4036cc8c10a9a82c2234b102fa70bea429380a9d83ca80f3d039e20798c02d4c8c10e7d81e61864b53b041e380f2883ca10f2a43ca80f2a80075841db606ba01e600f3c42f6a0b2c428bc242c2b076d040eeb03c740eeb43d690eec42c6d0ad943a3006a0a9982bbe0aa9439240ca7208043d260e8843ca30a99c3c7c0a8ca9ed94a810aef83ce8003aa70a1b03d630f4b8f5f0701d7e0e8ac39f80e8dc40a8c03ce706b0f4843ba30a9c020f29829e40c1d2d0e3cd7074ec2ca00eef42eb60070f3d000f2a03c310b7902c680ecb82a630a9840343c7e0a1f83b230f3c800abf41a82b3e 0x40)))))))

theorem ok : empty (outer blk 89 700 90 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 89 700 90 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
