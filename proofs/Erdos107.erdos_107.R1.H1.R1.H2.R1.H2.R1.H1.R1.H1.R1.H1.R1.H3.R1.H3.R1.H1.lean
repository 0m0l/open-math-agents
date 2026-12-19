import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1
-- Credit: @dicksonsam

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false)],[(2493,true)],[(1400,false)],[(18,true)],[(564,true)],[(3567,true)]]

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
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> decide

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

/- ## Clauses as bit masks -/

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

/- ## Resolution on masks -/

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

/- ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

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

/- ## The certificate stream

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
  (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43965ed952810a9741804016f1341700fd13d0bb1720fe1600bc0bd0be0ed417610a043d1aba97539061d658ec10e8dca963904380013416a13512f16b1371380b616d13b0b8681a81ac60ed0ee0a8742804032a61010ed0b8161987b96b044fc58f6d9442410b7164163005944c05984c84cc2c459c5a03d418c2cc19819cf102d038c2d44fa595042411600c76548043f8012c16212d1271630f012e12f1300ae1650f11661321331340af7c2c321f65ac10a8c8db97a043821f2e5681064d965109076594c24106400b9651044d52064974b53b041944d44c8198d317650a0419aa5ed4ec1066067068069829731a041a81ac1b01b400fc0e51250e60f8ba96439045ba96109040259050100641030400fc0fd1330ff12007e1341350e2136122124402800150c1c14429c1a0c004310004010c4081dc74309050dd942810f1843961b050dd946811330f84328040321d18100f8744041c21ffb5a81061003c04983c43ac49c2d03c83cc3d01c84a04a42d44a83dc1cc0261d54100dba950421d0ca010719875309040150404198751090402a1d4c1009865105e0c8654805306406507dc8dba7a04197b594c241edb5309054076531805d2594e81a74b53b043c03b8329d0a01dca9759043f2a62010ca9828072bfb5e81ca7fe5b060a594681fe531090432084201d74e53b07235d0a81003ac2d82c03b01e42e02e43b43b81e82ec2f02f580ac0610cb9548041a03cc3f21d2010e2281943c723fb5a812bb594424111b0ae7212594e8166d94c4241003941c82c839c2d432a552011c380800db653045001bc2bcd0e33c741f0ea311427531a043a11b95310906a1ed96c184a953a0432ea1201002942f029c2a42f82ff21f6dac1c87d65b0403b6d941ed654090400b607b0b70640a4000009f042e01902980261d4c1004210204321d06014001d5040136d9504241d65410906a5ed96c1ca9d65b0432a5d201002b01dc1e01e42b42b82bc1ec1f4021d5141075432804025d5001542961b0772550e41742961b04032e55810c874280432d50a01c87db5b07b6d50e41001fc2801b01b42881c032a1d2010a87418072b6e6281417530a06e61d4e410018c194036ea001a87db6b06a1ed92c1edb6439040781d1f641d4000017c17c1801841d41d832ea62010fedc78041881d94c201875964b061e50ca81875943b061da50ec10ca87280431d4c2010c76328071f6e5681c75db4b071f6e5a81edb410907b6d0c241952b41b06596d0ec1a95b43b061ea596810ca95280772a592410077400000fc175f009876304c0ca98480772a5da41080000000f057000002f057000006f0400001fc1000008f0560098765043fb726010fedca8040372e4410098647040261d1c10cb98480432e592010a974280661ed96c1427651a07b6d94241b65430906e5944241ca9db6b042a59520100000007c1000004f0400002bc100000bf043fb72201654310906590c42419843109043210ca0100c87440723659281879654a07b6594241 0x48945dc325952010ac17727106626b1e60b70cb65480499c7dc6ec1a47d46d47ec2983dc87529046e41ad0009c08d49c47f88f86f09c89cc7fc1e81909809877261d6410a70fec988041946cc1ec8123124eda963907aea58e41c96eb3b046a4781a0feba8807facc864159aa95b32b0438c2a402672682332341b326926a23723823907f17e1b0007530204321cc20198732190401d4c98177b5948641343e02c06da1258ca8187a953a0612a54a81ed6321906e54c8641952b61b072a758ec1075320807b6d8424184a932a04ca584281007ec8dc7906888e4794a0fedcb8045cc6a81e9d2484281eda9539041c81f3136a4a8148032d8d41a92b31b0772cc4241007e08b87cc8bc6f07e87f05e88c08c46f43fb712012311fe0650bb068987db6b045cc8a43fb662016058c7c85a612594a8106a074069ba93219061d64cac1075210804187ad948641652b31b0713654a81c8feb6a07657acec107d06307531080401ea2201eb2211ec1ed1ee2222231ef1f11771781b1005421104617d20d1f81a21a41f7b98653907b6d94641372a36dac10a865480401e41fa1bf1fb1a81e61e71e81fd1a91fe1671610bb0a71621630a80a9ed65319045b02a44e87c001e21f81e31bd1f91a61e61fb1a700fedc40469c7a05905b81e06a372a1d6410feca88045cc7f8321d020112c0075422041e403f2a1010631b37c9b6542190759508641542631b0458aa1f596c14058c3fb6a2010a2169486904bbb6a586412f1f6a5681007a86d46bc5e06e04d87b05e44dc10c8420117a586c002595081126ba9521904ab653219040254c8010ca9328042078144e41b8a006a05c45c92124062ba95319061254ca81007806945b86b85bc4b41d01d44d6ea58c6411872801be1a316c1aa1ac16d12b1310db6548044c9d254c281742931b05d2594a81749520a06a56d8ec100a953504185498c4281edb63190401b417f1b51a01a11a21b71a41a51a616506adca9619046c01a018509d4c2811aa4469e10a586c1006c05ec5d46c44f85f45f86cc4fc5806806846886a659508641ba96519041b05a6e594c641b96421906596cc6c1eb96539043ac32a59201cafeb9a044bd0ca9eb3b07facc424117bdca931905094c4281842931b0432108201005ac6845b05986884bc5b85bc3b468c6904c05c45cc3e0021d91410f80764328043b561210054303041bca0ed0fc00754120401d904811220076422045d0015040c1068875a93b0661d84241ba93109049642931b044dc5b05c8013f17516013a1761231611621631781241790e21260bc5b721d4e410bc0bdedb6539043e7b5950e41) (cond (Nat.blt j 3) 0x4cb8cbcab4d8cd90cc0cc85e4b907e42b0b9ae61d8a4133806eb9862190441ed16300db655049987edb531904720032633c32732133d3292a833e33f32b13032d1740a76548047d0b83ae61da410aa13f0ad1600b01b3b98651904c9d946813310a8732804a987b53b0713618a81feb53090761bad6c100bf0cc8bf4bdccccb80bf8bfc9f8cd0cd4c84b84498b88cd8c8c5a8b8c4cc01508501007421404210842010c421080419589653219055007653604b8c01d4c90100753220401d8c98100c765404b8448962e35c7b6e5950a4117b17e5c6d449f13594a810fb26d0fc23e441a570b1c4db32a0432a82aaca8d96b0449c4a802ed32326f3253262f213b00a876504ab04d870badafeb9a0550fda8480448e12994a81223eda65390723f69a8100bfced65eb3b06196a4ec12331fe00b8cbe4b90af8be8a9cb98b9c994becbf0aa03b4aa4ba84c402594cc1ba96539049f9627c0ed27aed965390565c5f9923b12a0ee0ef876932b059524cac10ee0762108046c4abb1f6a5a81169b9652190658acc6c10beda9eb3b07b6a4c6410feb988041d9482010ae167529310a0402ea2af2eb2782b72b82362ec2ed2790be2ba2bb2bc23726126216a07541080432e5960100ba967041d2e9950e410722ef0f30c841080401d50081546210a04926ad987539045d85dc99c2e0994a8eea1d4e41da8753906ea5886411751210740760f3c4d962a048cd518c4281071d96eb3b042a42ac4dc2b402bb2a62bc2a82a92272bd2be0af26b2ac1b70f31be0a75308049c41d4029d9501272c7da65a041d01d41d82c9027900a9654048e802a1d0810a95308048e81e4ab6e614864107bdb6542904e3f13614a810b7ca7db6b0403ae194100a8654043f29d201cafeb8a042a14ca01cafed8a04bd85eb3b0402732a927426e2aa2372761f52ab2ac23807d23927a0e123a26026200a986604907d0adc7db65a04a901f48abad950a410e1654b32b049b08bc3941b02e76a7adac10fda988042e76bfada810bcfeb3209041f828002a026b2652a122e26c26d26e1ec2a22a322f2702712721ed0b82310065425042b07a04b7b6d88641ed65419049d47c2552d8ac12712211ff1bf0af1e10b05851320eaa9cb65a061258c6816dc0e679fa9cb63a0418018418818c023d2792262641e427b22706c1b61ed0bd0650660b70e106707800db635041a3b6cc4241008fc9d898498c9e09e46f06f46f8490027423f2392752222602612621e02772232782642652661e1170 (cond (Nat.blt j 4) 0x1104b89df6a7ad6c1964b53b04700f9cf84ff4ea8fa0da0ff8ffceac7c08d01f84f82b89bc4fc7ac2a450af182ab136d4e8100f90fe8f94efcfecea0d98ff0ff4f80ea47b88c802a5d94113b26c13c0e2d96eb5b042a3ad4c86412bf00f84eece90e949acfbc9b89a403f53e03ba3f63a33e13e23e33613f73f83a43f93e636222d2f22f33a100b9643047087421804dc47e8ad0dccbe01ecbe8bf4ae4bf8fa8025d08812fe3650ca942804bf8bfc7d6a52d4ec12ff3202e6829431a042acc88c8cc9003b83ee3b93b33ef37c3ba3bb3bc33a3f03f137d3f233b2260ae33767721d8a412ae17d33536d0fb1e72f31ac00ed65507b6d486412f216e073974b52b0402e588c107800d54350423af33d33b2b01ec0b13e10780ba00ec4f9cec8fa0ecced0ed4cccfa4fa8eb46ecee07fc7c81bcebf2a7552c10a9432804406e07d87a962a047a050710ad3bd0721c2d82de5cad46c11c8241f01f4a07e07f00eb0f88eb4f8ceb8ebccb8f90f94ea06d8ecc7e81a8eaa1e594a8108721080481e40a93b9729651a042a5cca010b00b184a972a071365ca810fca848041d01d765f94ec107507600ee4ee8e98e9ceecef0ef4ea4eacec652d94e813adc8db94a04bc8efc03b637b3b73643a23a33a43223b83b93653a63a73a832316800cb9860432e1d2012b30741bf00edb6304bf0025950012e93bb1bf2ea3ba1e1654d884281b96530904adb6d94c241132370987d65b04784c84bc61d6d8ac11a31e12f21a71c7ecc84babae54c241539610a04893fad8424116f953b61b045acba83210860100db0ea0cd4dd0bccea4ea8cd85ec6fde2e52fcba9530905d254ca81e653219076a7996c1101d8bffb658424120310c820118417900d94e84cb8db0bb0e88e8ccbc5d06e05b40310c90116ec4da93a06a4ad86c1175165749320a054c9842c100d94cfcdecca0d98b98df0df4ca45b8dac6c8e88a881d94ca013cddca965906ea5942413c7a8cf909d94281676dbb56c1076510805d36d1f363b6d44241ed5321906125cca81381908e6a1f54ec12e51a413deda965906a4ad46c113d00db4ce0db8ce4ce8cecae4dbcdc0cf4cfc6961e594e812a724d85536417000cd8cdcce0adcdb4db868c036e59813681e200b9653072bfb6681cafdb9a045af6dbf96c13ff94c86410c873280765b94ec187a963a04032b36132c36232d 0x52b50b138938d1bd1c13912c12c8be1d79f3ab46c4710610ec12f00b6540040261d0c10614e9987b64b04fd2a5ed52c106017416632f0fdb988049fc1985f859c5d85a01c05a7b550864117606ec87d54b076db94ec1c7db94a0650ad46c1009432004394bcaa52d8ec1a93b51b051983d0321c82017dca4c4281431650b0404794af47a47443d47b47c3fb4b14b243e2e737a3682a42a52c3fb69e012e20feda98069f6e5681a7db65a050d49bcb990b9184180c392da1e590a810a7432804d2fca96db5b069f6d9281134135642b51b04046f4a547046a4a64334714733f14a74a846b4344354752bd00ba963040150c80100543220661d50a4136c0643d0c801950dc10db6538041841a21d258ac14a926207421080401d0c80112e2ef441804a50c7d964a071f6d9281c7da94a0428828fad5086410a9360c7db54a050a832a5ca011240b7643b51b05ca50c681010f51cd0e11d1085184efd1d51d908899d08d1dcf80aacee8ab83c0c3e61ed87db65a0432a54e013e600c752404031d51010ed0c721080431d0ca01874953b04fa89e440f23383e8872961b044fb1361ca81010b91a8fdced51ad1b0fe08f4a843a43b83b0984042d4693f63b446a46b3f723c2a0532961b040254c8c127b33223e0ec0e90e6011950a9198fcd0c50c90ccec51a0fd0fd4ec8d9068d0b031d4ca013fd0f6d9502411e63b61e83b83a10bf0be010b109d18cfc1194fc4fc8fb06f09dbad950241b654209046f4afc9d8a802ec042943f42a4244603ed42c42d3ab4614624253ee3ef46342f4302772e033d2e12bf33e2fd3fa0ff26a36106b2343a6c97db6b04a88fa08d0ef119c9acdd89c8b911985e89b460af2793ff27713543b0c9732805090dec2e09f61254c6810b82bb3783b1427310a06ea5cc6410108d0e50910e8f9d09909ce950ed0f08b4fa50f50a89c43fcbdcfd0e809f402e595c13600e00053211047ee61d4864100954350401d94981162590c50c8b12742deb9651904c42f2ac3bfad946411f337674a953a0769fadac10ed3750cba74806e9cc8641ba87519071369ce81327510a042ac042b37642c42d1fe3fb2621380ac23b659464100965130713658e81dca951906e58c86411e600763200438403ee4243ef36f4254261f73f423b0b00ec0e01e40e2ca9db5b072a7f96c10af0bd962b51b042f858c03ea3e44203ec36b4214223af2373ba0a73e633d33a283c43c863741ec))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x153f57b5285665684e657d52957e1250fe3eea550e4100a954507b6a55241a95b64b04efd4d93c8da97a05484036d91412fe5314bb6d0c64136d526431a04150c420187a652a04bec6c42fea56cc6c11b1729510a054590c281015b14c55b54e54e92e15b95bd3f01b51e83c14b8025948811538c01d5098136408ffc18849d48c052e56a4f756c4f84f92fd3ab37f37b0c7542804056752c5684f553556a4f64f70684f9875a94b050c7b6a59241ba9421904dea1d650ac11200c75208053d94990c281ba9430904053f5244ed4ab5614ee3770074324061d24cac1874a93b04cd0053b52652053c4e95285294a753d53e4ea4eb7078c64694b23bb4b3273348a90e8014c81810065303046d03d801484101ba96309051d53c0f014d94853ed4dd39148948d4912894e14e53953994e949949d4a171be2605333a44f9dca962904fad1f8f8d39e1d658ac13e952c4ac32e0f100db98204036e61010cb9828054992d93a8c9cf1490a954180433b04b30874108051c87f91d10d46951dcbdd2b4bd069cbc51c0884052e52f47a5305314be4ff3663e4dca9539041a570e16138f1f655281621e58ca81d95e63b057014a93d51d54b14b6552d8ec1ed9543904dce0a58c681529631a050e323654a810148d3b94911bd4993d06acd8c2a54ca01879532a047cd1d52dcca109cec0ca94b005204eb4e55214ae4ed4ee46c5225234af4f04f14f23fc2b233816c07e07f985321904014c84c107e00542170402150d410cb85380439801d951810e737c22823c2cda068c2d039824ab07b0bc525013e53e939539939d1953ed3f12a53a8cc53d8d9cebc2cce3343c5b11b53c4bbc02a5510147d134201ed487a954a041ec2ad40fca878052b01805f32a7f9ac10ab2bdfe632190429d3d94e63b071f650a81013c92fd3cd3d13d50e51d13e90b93e404ba4f04b54f147e4bc4bd4be43c4f24f34bf47f4f443d32806d00b9861041b88c4ea032a1520100a875105f13b2703b594c86413270065323045a04f90cd0f839fad8c8641db8e65b04afd0f81d0406c974b62b051ad0dcbd6a36e5e811b62fb1610a00b3013992ad39d1d12c92cd0c93a13a51d51d81952b41a91921d258ec1079074320804e16a532650b04aae50ad86c1383c8bfcfa93b61b051d0489006e4538004e04ab4a54e146e4ac (cond (Nat.blt j 7) 0x15390615721ee46a42506d5a90c9742805e757805e40321c9010075202054eca9875439042bc0150c4c10bf0c95428060a55068137ec95db3b05952cc6c13ad074310806ea5d0e4113c1ab4620a3364017fd7a97918816b57ad7b58858896b96bd7bd5b12e14b49e96ffaea54e4152f576ba97549056beea1d52411a74e73b347e2460c765280432594a01c76db4b0725b6cec10a65b50a80ac3a30ab0aa017dd6f16957957e56996a538aea590641101b02d9499042815a2017d80190c8810ee0d96328040190c481d96eb4b07fad0c641017b96cd5f16f17c15f56848b81bc1901d968159805ed5b25ee57b5bb5f057c57d0ee3ff3fd42f3674a21aa016d97b16c57b55e96e16e56e94e17b97bd5ed7c02dd294036e19415325295ad00ca9540508c280e30a5a057d06057c16156264284390f90036594010fed65804342a0a03fa13b13c684f6a5b6cec169b3720179979d6cd6d14c97a17a55d8ff839d1ec2f068cea55fcd80ff2e55086411832950a01361a54d63b043fb69601016ad7857896bd78d7915c43895acfd41ed4e41e51d85f8cecfdfad950e4133d016fd6916b43802a91e0d0074215054d558579cfad188ab4fb0bec5e805bd5a25ab5290be0a8476054210804580ab8abc4f0253f5e53e92f32f9178016ed6815a549d6f55a8fcc1f81fc3dcecc7016e95fd5a169969d6a14996f16f55a549cfc802ea59412e30a44724e746700ba653056c14ac29829c032a5d013ad07d5e24c32a1c20156c1f63d3d15e0313a07907a0f23ae00a96350405b45795625a05a15a25205b65b75631310b5567987421904956512a52b0ca7548041a4eb0700b96350402e58c413f206833a3e2123075420804491098c4281952b31b04ce005ac5ad57957a5af53c4610a4169565016ad5c14e55e53dd4e91d802a59141067ba943190419d83a3016a15b54d95d13d16a94dcf814ecfc8fc4e80fd0cc81b3b6cc864112b3603b91e1e5482811c6d91067532066016955a94cd5c55cd3c569d6a14d13c93e13e84c16c13a14b8ee419c4a4c0097541042550ca014e168cbcfb0df7b6d8c2413ee32c3bc3b40095420061e550a811b01e10ef729541a05ca550281541630b04b85ca504281327a94b31b04057a 0x406e06ab6e16ac6ad62c6e26e36706b14f806a50b0076544041d950a010ae6bc56037600b9655059a55ad384e80da4ba99b8d94da889002a5910127e4a036a987d54b04bdc7fe1ea5928126f00b9513052bc7fd8f99bc9b61ca546c137322226b374223d94e53b0479806b66b76a26a36a46226b86b96a66a76a806028db7b6d9524136d6ad6760a96528042a594e010ca965804ff06887e18dd8d46f59a0dad994562a6642003659141ed9421907b650c64116d13e4a901ab9abd9e99ed9f17e9ac58f9800db96404d903ec29c01950c41163ed96439052942a590a0134fd880fa0fbed963190403658d414324ba0fa1610a95428043e9980687b64c4241431872931b043e48e31f654a8101a8da919bd9c19c57bda95a998cd9cd2ecd5ec538202a58c6011be63946523663bc95d63b045e41f45d87178ed95319046b528090063103048a519c7019f99fd9a99ad9b17a9a81a858b92d88335631078166ed96309042a58ca011b82301b91e622e6351740fd171e65421907b654c2411793202f94622301b9542b61b048b088c6a36ff996811a61a5019859dd9898f19e189598d99199578d9e59e999989989d9ed99d9a57910a4b8c7d06a45e0bfce845894c18f81a0025d4cc1759532a0402594c414b41730c95328040254c8811720095324048b91acd8d2b832e1ca012b1626edb875904e5b84fd6675e25b213d5e41fa5f84652eb729531a05ca58c6814a14754b95b51bc717adca5942816401d080812201ff185c978d3b431b81f327b2e90ebe65420904062e5f76355f81f6729430a0599d50d842c11b742f1a7019998ad99d7d18c98d19a57d57d97e1882ea590241070531640b0521b4620a93b41b04062c6626276635f06305ae6646655f146c6666325af3f436c12d5704c032595015a8c9db65a046bd800c8722043f21ca015710fec7280403f26101829531a055dfad94c641653b41b0727fada811c1e96d87b58b654319056bdb5e9c75eb4b04784187fad04241729530a054d904281018c97f41d950e0163c43a1f3017e98c17d58c56f97f95f18c98cd7d96fd8851a002a5d84133907606542437f4250642aa4794274284294690c1d06ccc84c88d9a1d254ac1018b57e17c96ed6f0aa030765418058dd0b405f562b5f062c5b95f75f957762e5f15ba5bb62f5fb0f64e4)) (cond (Nat.blt j 9) 0x167867f4b55f10f2009643505f070234b98754905bfd507a07c758642a04ca8cb03d41dc3d01e807627787797267657666e477a77b0fedc5805da16bc4841ad7e4f096432804691000b9645043e9be8795cad072846e50c4241ba84219048895b43148420146856b4b17610a81ed932190402e4c8c1eb93219061d764ec14a10fed87805493613acec101cd1da9cd5dadbe1cddce1db1db5be9ced9983d19b5cac2dde317b02190ca011770643108049bee61d92416ec6fd0ca865805be402a191410b7ba84319071d7652c1c76d94b05d610ca812206f95ac987631904073f76072c72d76176272f73147809adc7bdbc41b0073e73f72b72c7616ee0e81381b01f76f7c7d965a06e550c6410b213c0b32781af0b401cedcf1ca1ca5a9dcf5cf9badcadcb55cc1f06a40150c9012ba56c56a5ac0065435052cd1c8bacbb49275335389bd6d8bda61d4c64101cddce1c91c95ce9ca0385ab9ad559559d6a5cbdbe1af1ae807217377236a27396e67270e007712b1263fc5f457a7345384a66f12ff46600765240518c25362f701bf9cd1bfdcd5b89c85a81cd9cddc8db91ce1c942f81d41d81dd7c9cc96d9bbd18c5c06898fde5a843f43d5ab009653505967123d1c65a8986421904ae0b9831d0820130d5ae2e46b619b9c32a192010ac3aea194e410aa6334006f872e72f6bc6fb7307316fd6be6ff5b06e90cba8780565aab96310904309b89ac54c446c072c6f872e6bb6e610e01bd1ca9cadcb5be5bed0f968ee6190e41234614b8072872967472a72b6b872c1fda7d954a04aec031d0901279b98743904ae36bae62810a0728631a071f6a1a8107dba864390721b64ec10c864280406fe6ff66a7216ae00d9535053f01e15e01e50b8ac31f658a8101bf1b9dbf9bb02947bea576cec15720ca9628055b90a81d9082014a357501b85bddb89be198dbe5be9b99a9dba14bc28581335ff37f4bb2ac864953b04aa88cc9f47ac03b655413a4555a81aee590c6412f8eb96439042a190a01008642204fb83c76d4c8641eb532090402d4c4c10ca842804600a965604bbf29b6d6c10feda68045a64d53b0406e96346eb6786261f264a953a058ac7c99f432990a01728431a054fb2bfb5a8127753fc7d642a07593acec101ab1b89ab5b919c41ad826723c2ea2b926a36e26b36f (cond (Nat.blt j 10) 0x12af081c44b01a407e87fe7e97e37ff7ac7eb7ec0608018217ad0a87ae0a50696a022c0c9d85c3ae50c6412b80bb0bc343c488ded4dc02f83e99a102bc0ba0bd01f99ff1ff5fa5fa9ffdeb1ec1ec57f1ed19c1edc07e67fc7e77e87e97677fd7fe0a57ab1a54a35240e9066619f460087525047c9ec17d1cb4ad76a1d524162d087fded14a0885ee01b4a9d0ac07fa659432a04a9829007e07f67e17bb7f77a47e37e47627f87f97a50a07a662e07d0616787a900b94350428830617b0a7db96a042a53b47e8d9cec4a8d7b828d7b42d17b029829d9f14a03c43a16b070a20aa0a401fcdef9ee1fd1e85f85cfdfd9e881f5e8c2f9207a1375149ce0b10b2875d94b069db652c10c76518047d8294d8d999fb14803b59ac31d4420107ec5da84a061d64c6c1758431a040314c901675009310304283176a4e81eda9109041e210aa46c101ec1f99f9ded1cc9fa1fa5dd9de44dc824a921da50ac11606605bf4f31612390e837816201eb9f91f95dc9ec5ec9cc1f9ddd1ed42bc8c802595141ed96549041a5d9d45401d909814ef482d5ddcb125eb96549058d42d53d160e3103801a095ba07e00d943507653acec113963913a23237113b01e9def5ef9ea9f81eb1db5eb9d8832a18a010bb00ca8640618a4c6c10b70f51350f1a64d93b0407b87b97a67247bb7bc0ba06036936b1340b61330b901e85eddee1e91ee9e98185d9f176e528187db96a05dc01a8031d91012829028c9c5d864a07ae508241d8eb96a04077a7b07757b173e77e7b373f76013a98764390402590cc17362695e226beda943904025908c14bb0c764280407aa7757ab7777787ad73a1a4b96543904989d9128807a87a97757767aa7ab77877977a6a41320e91f63266ab4e17690f54f21227d109cf9cb56b4f4fa7201c601e9dea1cd5dd1dd5bcdea5ea9cddde1a8c4c43a1da03d03d81ecc7396ff23e2602a15a176052106b00db95607ae550e415a114ac1cab2a36d6c1b985439042a150a0101e85e89bb5e91cc44ad7e97f139848152a58e811221bd3ffcafed5a04cd7553acec1331c7d542a04077c77d76976a6e877f72c7a076c76d76e 0x1001876061881878061941867096b81a80060f81874060fc187506088186106189f801876061dc186366806090187806195ab01c8ae4fe159df88fd0cdd3d96b01a8f6170733a61df1b87320613383360604293b01251271687f97b647000db93605dec19321b6cec100ca86605dd432995201162a65db3b045b86985b00060e0186e061bdff0183b060f1ee81870061c4183d6627fe060fdda9a987e01b0accfc9584fb8cc53c019093a0771060bc186c16214cc9a3aa0ff1201217f35a246a1e7874d93b044a1895e131122066d86eb3b056a94e2ea188641001834061a8186b060dc18387b6061b4183b7661f40682af3ee53c53d7b83ea5a214e341a400c8400176c060a818671b75a07ec7ee06186e614c2412ad94c82415bc66c5b9001830061981832060cc18347b2061a01869060d4190aacfa9ed0f98ca55f83fb65a010fed978058e8036e588100db97204cc18df661d0e4137300b98710418381f2db6541904c001828060f81829060fdfb0182b060b1ea8186006184182e060c1ce99d87a1c2a33e23be321ed9876905c1dd815d9ff8183b1ab131083e1f80637953643958e5a1400060f0183d060a01829060a9ea0183e060fc182d73867468a85f86e61d4a417e2060cd8d58ed952d4ac1675470b985319042d96b80060e018397e67a4060e8183b7e867058ef0bec4b03cdeecbf0dd03a50d0824a2c00608418370608818257a306099527c3bb7a53b756f30da6e59506416f40cbe2e61d0a410c0060d018227a0060d922797a20fb3b456c3265233f60018337fe060d1f84182006085dfc1835060d989df8c182466b449e0edd498eccbd92d49205ddee049ded8032a1d012f63e736e2a10e30e55f642ec76d93b052e5d218ca81076310805a8eea18c64162e12da75d93b044a8e8007f6060b1fddfc4182d7ba7f97fa778060b8182f7fb7bb6207bc7fd664289c53fceb12bb136e4e8100b9865041d9f95ebc2fd48c31d94e016e70c75408053f261950a415345653e40e25ff0ba987621905ab81d831d882010f94f1ba862090407ed0608dfb818247f07f10609418260609dfcdfd1fd45917e1da8036e61815f80ed0ec2700e83a04aa07b06007977a0c54328042a0bc5e98032a1d810ca7658045))))

theorem ok : empty (outer blk 11 455 12 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 h567 h89a hc0 _hc1 hc2 hc3 _hc4 hc5 hc6 hc7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 11 455 12 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert h567
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert h89a
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · have h1 := hc0.1; revert h1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · have h2 := hc0.2; revert h2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
    · revert hc2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert hc3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert hc5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert hc6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · have h1 := hc7.1; revert h1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · have h2 := hc7.2; revert h2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
