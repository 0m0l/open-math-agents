import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,true)]]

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
  (cond (Nat.blt j 53) (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10a8741805559d24c86810ab5b6e4c82415a132e4e81a4cb93a069f2e4e810edc848043fb292010a7321805d0769873209043b21ce01025cc842410a87328061e594e816532109041c1800a9741041d429d086010a94328041c5d254ca810af0ca87480432e1d2010a20770a4db87609043b29d201a7cb95a0429d4ca019875309042a1d52019754109065d5082410a85418042950860185cb94a06972e52810edc858043fb29601dc8760905a0ec874804000a874206e9d042410074210041ae1e50ca8106b879632a041dc1b358c8424187cb94a041e032e552010edc87804806c6fb3f6ea815c3fb21e0155e0670ca85480723b65681ba85309043214ca010160635c3fb29e010a85328050c85d63b04d5832e152010ec854806e1758ec1ecfdb8a0409742109042a1d0a01879654a0661d0c24165421090429d0ca01281d50ca01987540906e9d502410a875280432a1d601759432a072bb662815c3b29d601640985430906e950c2416543109042a150a010ca542804a0a87218061e54ca81879542a076e54c241d95430906a32e5681caed95a043b2a1e010261c84241ba7210905ca50c6810ca8728043b69ca01db943090772a1424100dca72069f2e5281 (cond (Nat.blt j 2) 0x12372dcc241002610c6010a843180662dd5281a8c754a0521ea7b2de811c802a6dd5281a9c754a076dd4c241dc75309056eafdc7a043faa6201001d060a9431804250c8601a9b654a042f801950dc10252d94e8194b753a042eb72dd42410a70a8087321806ea10c241b98430906932dce81b973209043aa61201db73209069325ce81a8edb7a06a7b6de810fea848042a5d5201eafdc9a07725d42410002a61c4100a8746041e43e402a5d1810a8432805085d82c10a80a84218047064b98750906e61482410fb00a8754042a148601521760b040db98769041841884bc032e61010cb9848061258ca810a0849653a0610e582c168a849532a043f848028028428828d505d82c1542760b0550dd82c10a30a4054321804290294c85d82c10af0a50a6070c87d63b076e1cc2410a60be001bd4c9d82c1742a1d4e010a97538076e1d4241db9750905571d79f060061062063dc87509042dc18c1900008760306e61d8241d98760906ea1d824100976030772e182410edb9880772e58241fdb960904036e58c1db96309076e594241db976090432e61601fed96090432e5ca010cb97380432e5d2010cb9758051074321804210c86010a4321804296e9d0c241 0x106f134954b60b041a44d068e56dcca817c1882d819828a972dd281a5c974a076dd0c2410f20f30fea858042a5cca010f4dc9730904000edb9407fb65da4113e00db97304588595745d06582c116a007187d3b2a14241eca876907661d4241d985209047b43d43d8017b300ba742090458401d0c80108743280425d0ca0113bb98740907661d0241ba87409061d2582c10ef12a16812c12e12fdb97409045a04c84d45a46806e001bd1bb431760b042fb72a1da4100ba87106a32e5e81a87cb6b06ea1cc241ba87509043b7292010edca580772e1da41b9743090772d9424150380036e5d41db97309043c4380b2439d70954328042950ca010e6ba85409076e5502411680e50cb95280479e165cca81529431a042d0000975400451701b8010849753a041903f6a2d9528112e07200f0e00690b7a8b754a041982a44bd0a54c6811bd0cb94280400edb948043a2e614c241b98540906616d82c1085432807f72d82410b006308532180421d4ca010b0ba75309054c5d82c1b975309043a9d52010715880cb84280402e1d1c1428531a043b6dd2010a9421805494b732a04524017fb2d824100feca40530664032dd52012450c4005742a610a017e12dcca81)) (cond (Nat.blt j 4) 0x10ec75480451bf1e10c4846226341e7b3f6de811fc005d44a059c3f4032e5d010041f7404e85ac6ac5b41985cc1a32bb6de81004d510edb978047d03e0d2220084322047888cd80a983280662d94e816bf6d94241741e450feca8804183b3f6e681743b25d2011a11a300726d0ca974805dba9730905a0c973280401721731832a61201caedb9a0401a91ea0cb9838046a871f216d16e1ad0f60eca84804032a10811e41ea1b92631ec0fec8480765cc8241c8ed97a0401fe953210906d4c84241983210905d2594e810cb9538043b6d4e010ca83280478bf6e54241a8b653a046b0036d94411680c9754805cdca97690725fb5ac10eca988043fb2620123000032a61016c0cb987690772e5da411aba1b980a0402ea5c410098601041fa1d6582c10098501041df72e54241743960b0696e5d281a8b974a042a84f05b85a82e1d520113400b984204289d4e582c10ecb848043b6e12010875318042ef2e7b5ac1531960b07fb594241a4b953a046986dcc86182c1b8d653a0432e0ca01017702a614a010a98548040261d54100987570402a6148100a9854043aa61601173008752204021d508117612eb98730905d12b1341360edb95805a0a95218042a550601 (cond (Nat.blt j 5) 0x1440372e5c123adc9876904923b21d079086d81f47c81e85ec2801ecb0a70f807c277006d02c1800975030432e542010cb9708048942fc688036e5541fdb9769042f82f03803e0bc02fc384016c1c5cc00e426ea1b970a042e5d52010e93c3b83ac3a03c46ac8983cc3d612e54e812790ee0ef321850b04aa43c03d83d43c8022e16516c16e23f177179006801d099c0372e4c116a242e85844c459059c5ac41e61a61a500853200469869c6a08d01d06a47e660ed82c11bd1af1a91aa1ab1ac1ad1e01ae1b21b60003f72d41fdcb769045fc6bdd0ed82c1fdb75090469c0187077209b01b08b41b42a0417e06a27e0a30097501041b429a0ea5c28106d0a90ab0e50ad071005f019418002330af0ad0edca8804032a600100dca9704f2ee2242f117422513612d1612261290eca858043b6a16010ca85280432a1460100ca85204321cca01a87d96b04423006bb9851090432a61601007c48d2152582c113922e2341332ad2370fec8580765d0c24106c00527526e00ca874047982e428e61d042412270ca7418048a43d48b801240fb1250f7008754004321d52010e87548048c83f02ca1fb6da810eda74804026140c100db9610403729dc1244f85e8329d5201 0x138ab4b847ded94c824127c3200a832180661f2dac10a86538043b261201b98320906a3b6da81a4c983a043ecc883f401e71ee0620660670a9831804bd83e0ca0022700753200661ed96c13231ea1e3001bcaa0b9c036e59412e72e806f2a82ea0ecb9880432e606012a7819750a0521a434dccbc071e61e7b97d65b045fc025d4dc1167cb7ed6b06a32dd2810cb7428049d89dca8c9e042a5006dcb94dacbac2c448403661d4137532114be7594c82412e72ea43a750a04bab29f596c12eb1b700bfcbe4bf8df001a61a73692e11aa3661ac1a3238d65430904dd0af1d2a142812f2ca8d65b04de83b729e013773a53753a237437f001dc71a13640c7432804aec68c690694d80de4df8032a1c812af2b523132e32f17c2ed74c850a04dc4c8ccc2ea54c24133f3730a9542804033c2ee16a1ed96c10b900db653076d94c24112f0ed26e2b12b41ad185a02f83d43d83dc3e0c9c0318750a050e1d42811e30ca831804ac039cc85d42c12e10ea0e80ed2ac0b20ee1a812a1630b90f10f00f30f23220019c0214814100853050402150141008650104021d4041008750304021d4d810087546046d49ca86e1c28116926417a2a71710750762e307807707a))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1248ecfc82a54c601449883ad0bc6f49d0dbc994ee89bd0e89d49d8ca40220174367362b98764906e61c82411fdb98754904ccc7008732004e85017216312048fa85b64b06a56d92c1985b64b048c87bc4cc7d49907d85ecc884ac7e88ec8f87f49889f8ac87f87fc880bc4bc8884888bd488c0181d90ca0198764090401d9510100654030404001d0814100743050401d500c122822922a3ec3643ed008754404fd879cfd443361ee987b64b043a1cca010c4d002f7336071337db6430906a1ed92c1a97b64b04db87cb661cc241408d8cc0cc4cdcbd0ce0433436e3e136f07d3f03a63e33f13f208ffcfe8fd4fe4fdc007e3f707fb95430905088fccffcfc4ff000c53f03a8005217650a050dd942811fb3361fd1ff321650b04ca0fb0cb0e9000a800752050401d4c14100754050401d940413b9201805e8c90032e5941872960b061ce582c11f72251f217e1a02bb07e0793e433e721960b04bb8025cc94132da4b973a0401292fcb987109046cc7bee61942411ec1f41fe1838838c32a1c6011320e30e8431804c9849803a1d1010771260f7081c049c8dccdc012707017f12b1671281651291b812a1b9005a44c0f34d8402a1d1010ea874804cc402a1cd01 (cond (Nat.blt j 8) 0x7fb6592414773f04b64a047943f0714a8875943b0485d4c2810001d951814760ab879754a0428902700ae47e0afa7b854a04ff02ccf8d1c0ff44b11fcffb2e3596c10ff987d65b0433e508ef8f910cd1c11f82bc00bb0bd47f00eef2e7596c1543960b069ee55281008b4edc8d88d003321bd0c6ecbf4aec79c6f002e5d0813b623200bd06ec6e06f800740054205040150c141005432005194bb0adcae0df41d94ca0100653050419cdc4ec03acec696e61281009863304b28ea0186ea1c82412a906137906d0682ea17a0791f40a607a06983a850a0402a14d01538740a045c85d85d07f0eba14e582c1859632a04ac8e9ceb5088ab109803590d413b017a975d64b04794047243c3fd107016339410d801d0c8813be2620720a12a73a13a83ac3a943c34fae1d6592c13e9db96429076e590e410096437076e5902410064320042190ca013f4531640b042a18ca01dca8649050e839dca54c6813be43c010b402a1d48142e43046546801094e89b75a874a0696e1d28107d32a007540004ca8ec8ce36610c24146036f3703760ed9858050a4ef8efd0a8f80f84c90ed0f88fecf8c0369ba8764906ea1d524126526833934aa89b32d90c2410652ab648 0x14ba32643712153a1ac375fed6309050a2e5758ec13743720044314320b73a236d36e4331240fa4344ee70c9e14e5c2c100a97030404f83711f53731e01a43fd1b0375008a42510b8300df50b83fd0bc8b4db4023d0ab1ec1bb011a11a4cec025d0c412bb234743950b048914b90f919098023d0a4300de10a43e92b10a88988ad2f09f48c402380a62661b600ac10eb72e58e41dcb96490772e5964100cb963044d0ab90cc1b43b40190c0c13ccc0490cdcc99012c07f2b200731010401cc80413373ed0a9742804ac06a80210c0c13f93ec339008310104ac51fc0150c0c13fb2b32b2005420304014c404107b3e02b300a310104029c40412ad2b300a43030402a1c0c1368437321870b0519cad0acc01850074303044982a1cc601462731960b04fc849d0c802f44b74b4069170012dccf8ca4ca8fbc28c38372e5524107527f321960b04fb92e0fa09f50f4f842e10ca012f03bf1e1650ca810790094303051e772e4c24107885b932a047189b87d63b04000b9850043b2616010edb858045cb8d64b06e1f592c10cb8758040fed643907f590c241276ec9fd6b043fb2ea0100fcae5f58ec13ba2ad002b42590ca01008764507661d9241db976490402e59141)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x53b13b55c94cd5d03dc3d95d52bd2d54c54b94bc03202801d941010076506052912992a12c08bd2b12c92d92d159850c5b4190c86010e00e24e653c4e753e3006c1d44a94f801d5010107a4a0002d53c94fd1984cd3b65d50c2414f25604f453a3ae4735770a14e24f74f64e34f94f8dc87309054c850050b24ef53c46346e4704654f23ac4714644720a74e15750bf393d53d02ed0f8e953d81c11b04db72a582414a64a44aa53e0a96328053d53f82a51c54bc3b21d60100b3715344ac1204bd081c82d94d52121013a471610b60064324045845882dc2e02e42e8019508c1db96549054dd2915b43b52e93d93944914fc02a1c8811260eca7280558138802c1943e91f14b85b42e03a51f42a1c82015294b64f24f31e54b75694f40bc53ca8cb94a055ad3d14f50c53d90fd1e11f93f405284a507113e16d36f0ae1a2526008754704021d5141007630004cd81d90c60142c007542204eb45474061123064063101894b06b52e109c046c125132b96430905b13d47213e36047e06a13716636826f70db51cc50f0875963b04798db548d0dd50281437530a04dc06f4da4034db8cc4dc0dc403725dc132924d90d9cdacdb85005310505b3a5370371436127128 0x11afb752109043a14860187a964a045d2ea58c2410131e32f61e51e21b51b71b63e83a52e93ab0f23fa3ac3310e51b04b82e10e73b03f13f44b13b33f8a8c974a0519ceccad8ed50cd29b27b6de813b50ff4a92a0003a0014c804140f0cae8aeccacaf1480c81384c846fcbc87846f8f903b87a8fd8fb03847f4c894c90c8ae12fd0bcfe8fec6c46b032a142011c036400ca87304ee8fb40372d8c11a6646e8f803a86dc798fa02f4a4bd008732204bf0bf54b50b47a50b90c045a342a3f53f61ae1a70a98508040214c041004ed2dccf4aa10b91f89b09b518ca914b40210c04100b94310650ed82c143b840a050c404b34f34f41360b62630bd2660bb014c14892c52cd2c80008753404de801d4c0c1005f47f11fae61d4e41b987529055d2d950c2410b02483bb14dd401d0c0410b80a87408053a00261d1411d19404f70a8730804ea4c9d942810a517f1bc005b8eec6886b8ea0027d27e2ee27f4e34a408688ad4690684e9c2c46b4ee47800987b53b04021d0d812f7564125b96530904023b4744b31ee23c0781ef4754b74760621568032a1ce012234f456957a2a852a987420905584329d0a0157f4ba0e90e512f07a5634b10a056c1a25304b2532) (cond (Nat.blt j 12) 0x4025d50413c010c4101195a56ac6cc02e1d1410d9d59e04b99814f81976e10c641006958f075ad1b6e5cc6410168372e5864116a17f567873961b054e068149cc4281286942a148201852961b045f8f310e58428144db43d61b046a113c00063101076e584241842961b05557516017553d52f177a8edb4a045f10630102e50ca01176cb9d64b054c98640dc94309050c6582c1a8ec94a05517d0a521080729f592c1a8ed64a0696d0ca8146bfed61090772d0c241a5cb42a06d0b586c10003b72801caec98a072a3592c11710149559d294456c5fb1ed632caedb8a043ab6e10c2414f90002e5d1c1b97d64b058b7590c424113e527431a053e805383735cfc17d4607d13426a07e5eda7c984a0488d3888993c89b402a1910102a1ed8ec1433dcb6309044bd0c5094bec88dc00a8745048872a76dac14bb3a20c84328072bb6da8100c8644061f299281c8edb6a042b400032101040108404107a0edb93805184f84cd54a0b8cfb402e61c415221e242a1ea0ba0f40ed964806e618c2410664c0150c0410f70875408051810ad0b13c53c8e987b63b04eead8c842410fd1ab3f31ed1f00edb65804c808da61f6dac100b7650043a1d4a0100e8754043aa1d601 0x1314d9bc59883250ca0100974330419002a5d101a9b974a040325d1010644695203ac46b4ba67ba8b742a051ad09d946814681c2c5191d0b586c12327b5d281ed7f65b040429651a076d94424143ed65310907d94c4241cb7d65b076e7d96c1ed9f65b0445f80643e43331610ec7428052b32bb65e813f23fd013c0cb36dd44241429751a04043b4e24e54e44e94ec4ed4bfdb9720905298a0097520053c4567b098a1adc5c115a05bc36300d56753ee654309072df996c1016b802dd51414e80cb752806e57592c13221ef0001d481c1db975290476ad5fe1bf829431a0402a61181a9cb74a042a08420153f00a8524053ac9d568d3cc01606275704be4e71a85a24e4015b18819b99b49895d02e9509d86c100a9756059d0ca59c52ec46655e227b6632bf56c476255b57d56f49941d5a90d919b988d89189589b7210c24163f0ec84280404a14a2664299009c47989a49907a85e16b999da807a59a56e809864309044fee990c2411780775f766566423956b0b13ff07433656f5ae337158f869c5bd8f12c8ab09f59f56b16b56cd5c16d96dd99c6e9d0a586c112657b5939d2cd55fb5fc427310a057f17f7721cc641636129011e51e98f02dd0ca010ed)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4c9d842817346ebdb8761907721d86416ea1f7724036e5d864167a57a369d6d92c10e16602e55b057b3323336fc0d595598bd2a1f192c136372b1786b05340ec01c90e5310fd4214e586c162b005310204294c420137b1f93b30a95108055a1cfcec55bc9c449a972e4e810f2b95d61b06e4f586c1576529310a0406fe6b433356653a360154a15b43d029476ab62373a1f3010bdc85992ea1d864133653833e437651a050dd842810f00f1743961b0610e586c1599b44cd5a0fd1852244c855fd8bd5dcd00ba9410425f54b04b211b892cc0db9751904e8493ad06e572011d0032a51010ca43280690ed86c100db613043cd2a92a2a5ed96c1ba975190419c21d4420101ca0036e514167861a71291299ad929d2943b92f82f819c32d0ca0100cb7440403fd4213ff288d95a5c9000043101042ee61d842410bb0bc832961b055cc1ed8acbf94818f88a8bdcc994a10bc7f58cc1a0fd91e032a10a014315b7dc74309043f40321d1011d7e15a0ba8fd8fe4fea1650c6816fc561098d42852a10845f98c818004f03bb4ef6aa3ffc8ed94a0721fb5ac1942d61b042fc06bb08754280421d506015381f6542961b04015040c126d6a04a700db95304ec4036dd441 (cond (Nat.blt j 15) 0x57b17815f88e5bf97c82ad8a01b2616d86c1542b61b04363c2d0a14428172e2419c5a0067566098b654a05a910dfd950c24163fa8cb54a043e772fd96c142b5a6203a9d0a012b5677664632663ec7f65b042e43e4063300a984404021d0881628428751a05c8dd0ad86c16216276660f701aad7ed79979cd16918db079069dbf16bc8c4fad9e59a58b9b1e00de3f27324f177f6e1da414158804683ee0edc95805995cb84a04d016d16dd6ecdc5724a3a537a3783250ad86c1296a959d5b58a12bd6c998d4a10c6816720952108045ad0a5c942a045bc5c036f81ef1675f366a576a87ed6b045885b45c000b820a16f16c004bcd5ad5b05b436aa5cb84a065d6d92c137c3713700ed9758056854f95912981b0d842b61b04a008432005bc12f02caa7b6d281983b61b06a5fb5ac1528310a045882a54820113195b432a04063e3341ac16f6e45773c7e55d8ecd981985ba58c650ed86c10ed98480772d842411a53b5fdb610906972612813b56f54b4010ad991a8cef90b0037259c14bc3be0cb98280598da95990db77190c2412ac06d0fa5d3c496a757a6a90f16e973663d6bb975431905ba9cddcf9cca586c14bc5a476d127fdb961907fb6586413e16ea6eb 0x5adc02e610010a75eb5ea751960b057b10e1442811fdb85d61b04000ecba4047fc03b2a5415e73701f01ef439650a057a0e9c65be5bf6680eda84805be4cc5cac0372a1c17a96f11ad6385e000ca846059f04854ca586c15e5006c56e0025d0dc162a62b1ad777429019c57c5595ce17f48c9ccee61d864163a06a4ff5207f157052100a8763048882610ca0119c899c845705283f6424535a97db6b0508432a5ce016e00168d3f4fc616a5928142022101f98fec4b54bda98c8d8894c1d810a18d03b550843108053d4c916d435a056157e6e32ff13813e06747d068c97d65b055895842b4e070676015a032a606014832a5920156198b431a06ea5942410d80ca9428044d81c44dd50f057601da84aaa75d528112d4db0edb5480465777a6feca769054d7f6d442412776dd0ad46c16d9ab6dfd96c1015c08b727b6d2811b85a85bfb4d653a0662dd0a8112e127129128002e0a73f0ff12112356b56d0ca98280662d0ca811c02d945410bf743b61b0500bdcaeb74a051972bb6d281b7ed65a045f86b800bb0731ad77556456602ea50c24106e070071094b5dcc2d559005625235605246a5525dc97519065f2d96810b90fe015894a517a473a3b90eb5a52e1)) (cond (Nat.blt j 17) 0x421c8420106c062d990098c695e84dc402a15181a8cb64a0418c18b60670609c183f00a95460402a5910106b36c4803aa6101009ac01904041543610b048ec02d95001092b44062a006ae7ec4b417906091f845dc1d0186d4e923f7777a27e77a4528532610b040321061b45a4186c3c02e59541db9651905f841d944201db951090610e546c17703600ef0629f72d442417f7060bea52d46c133d729410a04012f1ea56d86c1010c5942c1061bdace1ed9528100ddceac04ded1ca54428178586e4f546c1262fed510906a3b59681a96ed5b053d01838010f109d18a1d5082413e036eb96420904cd9e8cfd76e508241061d0495d9d0a51976e5d5241db964190509bf6e592413f20094320061da50ec17f83bb0cb87280429d8ca01db8764905e8c32e4ca01061a43aa1ca012ff00a872404c85f848e7abf6e2812fe1e00fea72805efa9dbb52c1fed430906e5750ec1729530a060a54c681536410a04fe3fb504241729310a06e4f506c1006f8780bf8784ce144f676e4a90ec0ed43a00cba9605785dac7b4cd4cd83b978dda0025d84c12027366a66724285e85341e05e763a63b62b0f81bd7a701ff97fd7a5bf0d9d9ac495798ecdfcc02e5d101722730 (cond (Nat.blt j 18) 0x43062e018b910183f26b4a0c8d954a040268060dc18b447e008b4e22f2ed0041418b4062d4622c1c80ac00800965400418e3062c3fb659641079fdb9659041e418b007a062c41ecc8323ae5281227b96ed5b0650b546c10a5005915e41b8adcae07a950e586c11fe2fb062a6a365528100c8544048ec8f018a9062ab23b596812202e022201be018364224fe7e0060ac1869063e02060c5a917f59b4182e56e5a1063895fc186b0018262a85244706ac6a321ca9f8003fb59416ad3f4255f5fb51a48b502c1869cad984a07f99442413f0ca8e65b047989f90ea14681019c0180aae1d6586c155bc0182e3fa4f6437210a050dd442817b6060861ca586c1060f818ed19ff0f9d1987851960b05ed50e1c42813e77e2879651a049d42cd4b19f4a310f50f0843b851a04790006084c63d063995c55bc07f63e14f44604f6673871960b05be5ebcf915b5ef47f418320af52817a67921bdd0ae1c6810edb42804443716fcbd984a05adc6fad365ce81019e3f5944241675421422001833671b87d65b059cd9d407f66e8262061f00331061f52e89dc187f7c18b57af7f372f142062f0dd418bf061a1e941872061a9eccab48e9fb08ec187800182c06192a72d9281 0x10c8652804e940986543904620e8c32150a0100c86540400a437e22e9950e41db6543906d950c641b65421904de4df0c00ca654041928065a41927a54db3b04b001d950a01064d76d50864100db655056c8edb5a04dc85d81922b96421906e590c641063fc32990a01074310807f6cc4241a64db3b040004320404010c818136d0032104040108410112b009875305c943c12d4192a537064d119d0d484281064c90991800190c141062f661d48641399f818715adb98751904ed0eed6883b7262011ced81921987b54b05fe76d50c241060a2a5b6d6c1c96db5b04584dd2a32592816a5064d4073b46556176d06e5700a865480447666306a10e84328055c599c9d95c8c9d946810018f657326e57b274017bc18280619d6897c07994cc7a086bb33e76a2265a66a15a3060a96c8373646053c72406976b061a5bb40261cc415a75a926c2725bc77606285ff95f8182b5ac000261d0c15310b500b974506e5f552c1064c470628818bacb6ed5b04a98192e07b01ad9f0fd2fb60e9018f052d0b20eda87804480615fdc1e32a3552c1ca8ed5b07fb550e410018214eb0618018f4016ac1927062c8192976e18ad0b890b0b8cb908adf84ca101418e91705a5))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x17770fec6580419b7c64ed3b0697190a81036d0842411e61ed0ac1068880879642a0616590a8100964220419fe565217430a05db3253b4ec13ed066b0a900319b729f6dac142b0fea758041bc18374b60b7fb642190697259281c87db6b04ceafdc8a04000754310419237e066b0764828829ae5950e410a6fb654390429829e9fb6da810b1067b802a1950100ca85506a325968163fca8db6b07727edac10ea87180551af67706c5e25c3a9c8201a54cb3b069f150a810ea54280403a99501eafdc5a055c54db3b0429400765418041ec19af005421106e550864107afb542190550acc6c10680790af987db5b04f3e3a8c654a06a32552810ad00ca865058af1bb6d681dc9fb5b041d41d83faa1e010ec6428041db72cc4241a64cb3b043a990a01eafdc6a07abf6da81c64db3b041c400ea8428042a1082015fe0a86428042a194a011643e187c964a069f259281d96fb5b041963065af21b6d6c1ecfd98a043b218a010019790ca86480419ae2b2066a58c9799dbd5ed7e8036a1941987b32b05bde61ecc6c1065c6e6150e41064f4036a15413cea80321500132900c842206a136cec100c5426076cc842410c521080454419654ae59486414aa1b6d6c1 (cond (Nat.blt j 21) 0x418a331fc02ed3801aad4f900a9752045c4c15ab21ea5968106a903845b03d05b61ea55281ca9db5b04056c4ef4f0302e81ae5d6ccac1e8fdb6a07a3f71a81068ecbfdb32190617190a810fc0019c1a01a81ac5a83a190a01cafdb9a05fdb6d8c4241305885845804e9e679201de1fb25a814e54e60fe875804183a3f29a810e852080772990e4185a642a0400a00a964280428083c1f090a228b0e8721804b87ecb6a04c10b00181cc03b2d96010736a173ffecb439041a801d50cc12a407907adca9639048075215430a041e821d486010a9721805d6590a8197cb42a043b25d60100214842011e5473729631a042a5d4a010ec972807725d5241005ac3a1fe9f841dc1d50c2010a54308059841a3d632065912a83ea1d60100765220549d0c281068f909e9f21928106adb64319076d90864100db64304036d9141fdb64390448118c1d9082010b45ab6c1d88420142e2402e594c110d75e00c985205689ea819eb76da5c872a04dc002d07a8fed31090419e8b62d31b06972d8a8102d9750ac1b65d32b07fb508241fed3209045dc9643906a3b25a8177ea8fec6a0419be24a00e3cd068b55d01a38c97ed4b05dee9725ca81066ec000c9652043b259601 0x4031d91017a400864260488c3b0196f060e41fc18ac061919061d03cc3d03d43d83df6d8c82411f506f6a106bc42bc18e206380c12507500ca966041dc1e07cc3e01af11efc8ea96a047b76d4c8241eafdb9a047a930e87230fc875804321d4601c8fea6a0401d94481a64ed3b065974c6c10f300cec4a819c4ac18819e9006532304b0e06fb1aea5d52410c97528054a82e04904aaa5ed0ac10c972180403032a5d6010b00ae0ad2780b5729641a0725bb4ec1b64d31b043a0012c1b2065e9ecc053a00db865041838c7edb6a04c92a1f6dac152800edb840432a5ca010ed86480511b5ba64219043fcca149b6a7edac138021951411aa00a6545046a81af2241ab0ecfda8a043b21ca015ae1726ea06706b8ea5b6cec11a806aa3b3f69681ba63209043b150a0154ca63a040061e41aa90fec7580474fb75c964a045e81abb17916c006881ab61a31b90032190a011a64f7ba64319046984061cc1aa3c9edb6a0490c96428044001a7f14036a5941ba964390468c3846881925cacc6c10032a5960187ca96a041a780ec8718055e0037219c113c6b317c06ab05f44b03a44985d3b3f69a810fb0fcda9fb5b0480018640609403b2a1017bda97cb6b0772bee6c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1fecb86907f6e1d24172100032e584122d00cb865041bac6fe06dc16c50cc07756dca9ae1dc9cacdc36e508641060b01ab206bd01d90c201876942b05be9bbdd9dc95c98dcb6e50c64100b9433041ba506bd4dd09b96c5d65082811b40c4d01b76876cb4b059a00064e01b3a20032a58c110e0a76218042a588601370205d8016a577db962190697258a810003259141c96ed4b042885c05aae5b50ac1c94d31b0616588681759410a048590c28136b759210a055b2e4b506c1a5cb92a0406ec1790b617a06de01abb6bf00b9852045ed4d9ec9afdca5b642a0559d5e91c42e10c20109b9419386e26bf6be33603fb2e5a416e20ecb85807f590c6416ba01d8aa1ee52c177ba87b54b06ea1d0e4176c475493504b04b44bdcb44adea019a7db6321905ae43bc5b42a88b41aaf061c029439c5b81a2c06506f12473f1c1b29063e42e03d83b818f86bb00fd64504432706656f0fd16ffd421090419ee5f50ac1001aad06ac03edd658ca812bd0f30f20018f4062d018f2ca9ed6b05d001939062b41aa006596e61d8a4173afb9876906e61d0e41769230b98421905cfc29d0c2010c74308041d0c8201dcb64390402d90d4100b64330402d50dc1b98643904029d9101 0x42902e99ac4070810858c2c17feec96309040635280caeb98a05981eb01e7fb590a41eb9fd6b0729fb5ac1b87ed6b072bfae2810fca758040070d01beb071b038c2ac2b938cbf098089190b4c6c1b92d31b058ec2fc1ba1001b755f773d7c19fb832960b057e9fbcdc1e93f98c8641987d64b041bb2e798ec1218958a296e0ca81a5b932a072d398ec1cb8e63b04ca58428177a62477962d06efc1ab8626237627a7edb4a04076b231421960b07d8c8424175b932a041c2a0cb7218043b6dd60187b942a06df64ca81771ed9f63b072fb66281001bc1b01bfca7cb64a05600ec98405da1af9d8425e01d7900061ec1c31fecb63907b2ff5ac16c02e58cc1fd6320905ed00656e9c8372e50e415e37b2157ac3a94820106eca97b25281c94d63b040a5b842a0696e50a81dc942190578e9fb2528106ba47eb72e10e41eafcb8a047f32e7f5ac1c87d64b04503fb258e4173bfec961907f59086415b35eccb5d64b072df592c15ba068983066d81b2b00b9752041d4601c99dfbf58c8641b94d63b041b72fdcb969041c43b2dd601b7ecb5a0402e1d48175b430a0403ae1d41cb4d63b0403b2e181a8ecb4a069fb2d28156706ac478b21358ec11e500ed01b755b6) (cond (Nat.blt j 25) 0x45f82fc1ceea54b63b06553d8ec1073b81ce6ecaf95b0400654308049f09f42d50c2017a50098653041c8eac18a0d987549051f418397e706284183ab96db4b051f84c0193b0cb9718041c240864308040190c08112f47c875942b043b64ca0128afc580ae58072ec1c78071c81a68073884bc98ea5b2d2c1a86cb4b044cc2a188601b96d32b061b2d0a81fd32109043b21960100fd93504cbc02760752108044b4b476072c5ddd0b5ca594681007520205ca58c281729430a054590c281303fd0fc2a594a01009652004daea5bb4ec106bc49cae574c6c1001c3e879652a043e54990c681008bcaa04a4a881d9486010a75218041ca2526430a041c380f534900ca870041c64070f81c780ca86580418e3a86b42b061e5886810c86218043f721bb52c1fed4219040a75cb4b041bfdcb4ed3b06e574cac1266021e548681719520a042a1c4201001c6706db5acc2a1d42010a87518041c64060e419ff517430a048a82a14420162f0bc876421904ca9cb08ac4d81a9ef019fa181a3a06ebc02e615010f500b9750041ba7629068b5ec818d8cdedd60a36367b4060e98d5ed7fb650e417b27a807556466d63a26d78186df650a8101e9d006da1ec8507180b801c78 0x1009543104025508c1fdb9439046f01d6742a3ca30d450074cc0074881d79060bc1d24060b03b29c201070f8182a00a870205700b9635076e58c641fdb963906e5b54ec10763108076e4c4241842931b0614a4c6c10cb8528046073e01d62542931b041d3adc85439076e150e410ec8528041d23001a2506a074e95098c6c1074976e594e410765318076d4c4241fd53109058ecbfd5b05384cb53a05af80068073a21e58c281073d8790712f073dc3285de132d8e81133131012c41d32681ca86f500b9613052bbfb2d8641073c2172d8e81011112b41d2e581ca46f15ec13f4ab6f0073b87db853190617258e81073c41cef02552d8ec10749c56ee842951b05bb12adbad2a81d4c42014a8db95319041c7d0748d290006e88dd9abbb3ee628118a987d54b0418a0fd542190759508641b96fd5b041cea010a59a81ce9f65420904084c963a0458018670fd001ce1373b84d63b0403f659410fa001caf073e58bc1cf200bdc1cf3072a8bd3d90842410ad421650b041c31070c89072a41cbf1a6072a81ce100f654504912d073c81cee073bc02e55141073d3b2bd96c1073d40005421305c0075212041ceb2ec073b429b6e550e41070aa15258ec1072841ce7))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x10fca878046854962b07655086417200af07691eb5aa4018c40c1566076903881da6ba853190400cb5428045074841f7fb658e4107d17b0a01300a10a306ba419bb470141da0b96ed3b0654b4c6c13a7003d41d7546d272c8eb95a051e43d4adb54319041dba1f7632d31b051ec5ece8f2bfad681b54ed3b0400eb0e5301d744e507567a00fdb65041da4241d6d4f8075b81b829c8420126a1ba070a03b85075c1bc29ed50a81076ced5358ec1caedb5a040db9521905bfc025508013c0076e95bdeb3f6e1d641001db30651fc56b0098423055bdf069e03880261504145cdc9464075e29ed95281464074fecb65904193727814ae21f2d928187cb54a06d9354ec10740c0074ece953363fd53219053f01c81c7a073010d84074e41da41bf1f543df654219041ad18bb2fd96c12fb417d868c1c770730159418652af72587cb65a060a55068117f1a01a1fd65419060a58c681067e41ce00ef1b81ee2d0f0017a07b21580183d720060fa9f215281a7c954a04fc7b23d96c1fec953907fb2596415620758c1cf0f65431905b850d40074a81d751b0b94d53b047950cc407581c076fd6310906e7f5968101a074063fbf54c8241021f2e568106bc01d27075c41d28 (cond (Nat.blt j 28) 0x1076835950c64106ae002762ac4fa142fc1d7933a541630b05086e534c6c1654d31b057841ab4075ec0dcb6319054a95b63b04462077f0019be101e20136542630b041aafc9ed65a041d75064986909b400fa0606bfb550241714b02f41d731a2001de442e006421304facaa0181da41af91630a3078b85077a81de627c2690bb27f87c942a053b10c0fd00354c4c100d6313043d43cc3d01df7012078bc1ab80ca8708041841de62801950d410a60f012a7760e3076f83e0aeea52d8ec1a85b63b043071dc253a063e818fb07894bd1699fb14b5fb41831734200077954e0bcd69418307eb1dfb1ccc027223f078637fed6319048f5cc72a7f5ac153684a963a054d04001dec0765a30e95a42419ad5a52ee0fb72ea84b53b043210c201c8eb64a0440aa241e54afadbf56c10feb988040071ad4880241de5524074e15f038849d5f41d94c20157d872951b0401c840811a3116a7fb54c241987d51b042841dea0788c1db60148725bb56c11af469076d0006f0b90f373f0ac065c01da70779c018c8141076c81d81dff52422b0639005710a2076a01c35075c8032e5501076e81d67076a81db0141df10c1dea124d98543904c0778c019c94036615416ad077840 0x1368068a7f5950e41068f41b65068e4c341b660ecb828057acf579071f070ea87080403aa1d014ed52167b1a8879631a057dc18bf1650ea7218047b53b93bf15358ec14f00076682819ff001a21071d17a819fefed654907f9950e41068cc1a2f5eb0b95428042e54ca01074d97813e15baa3b6d681071c0400987250402e6088166b3c19f4010954d63b043daa1758ec1a8ed95a043cea2d50a810e523dcb5d63b048728531a061ed50a810ee0edb878049da086582c1b8d942a0432e08601001e7d63e4a10679c18230edb828060ad4c681001970ed6310907fb58ca41429630a043f41e2fa8b942a05ff01e7647a001af0734075d82fc1c2306907a858ec1e75064ec1938636070951e46ac01d080017fa600321c8810fec72804607a8c1ce5c7eb94a041e350fca728051cc186eb87d54b0419b95732a6b87ed5b048bc8c8000db94304af08123142a50c201a9c964a06a72552816002a50f7081e36133078073076004c45ac19f1fb59681013fc19270604f920ae07f549b1fb65681105ec1cacc7eb95a0429ae53b4ec142b0039432550a0106bcc03259501147006c9f841da3141abc012d41df70f21740e187c954a04b4f606bbd74f0a9cb65a0431af7be)) (cond (Nat.blt j 30) 0x100cb01cba32e07ba46981f330ec87080419e807cc21e508281875932b041f27249e6172d92811e91eb1f0001f3307c9c19ed067a9ba01eff07cb0025c844100742020419e9db87439041ea90a754280661d50e4107bdd2c1384af5098c42811e2752931b041dfd063c434e9cb6ed3b0441792ff42f00b98b96172e4a813a507ab01ead33007b9d0b405213fd7a457407ab10b01ee6001efd06eb9b801efb0678402a59581676729541a05ca5502812700e1546310a05a8938038403b80b7430804ee0ee401d0c10123052247d0076536041e2300975340401d4c981069b8029d510100c7544041cbc06bb81aaf07b32d078b018ae067d019f6067dc1b2a22707af41e6a069b851018bb2f6068f02941ea60095433041cb1a9b954a05acc1eed068f41a714f1542d01873068f01870180062dc3007bc1826069bc1a71001a780754208041ee7393f100ec98280436ad6ae07ba094ec10186e069bb72e54e41069adad02b818335a8018a01ee8079fb72550e415f8006321507718c8241a7ec95a0403b25501a8ec95a0568695318ec130fcd4a93e84b13f372d50e4133abf2d68116d2ef001ee807b8c1bf106db03d97f81ebe6b80ca7218047c8da44a01e790ff00a (cond (Nat.blt j 31) 0x123029cd01f7b07dbc1a35068c9cc01cff07d9c1a8b801ac1a3306c736737201cfd07bfc206cb4707d90ca93f4006cb8efcb8dc845875931b0429d4420107bc69d7b4ec12e4534001e662fb07cfcbf81acf84006c9d5cc1e6507cf91a81a93dd4c81e66064e81b0036a4f007cc91e0efa1d72d2c11e106d981f3c52606c9d3d402e1604366073d14fcda13b81f23073cc23c1a233bc1e006d954941b2656700c8158d59a5b2d0a8106c90aacfa4ef8018a4ee2fe56156406c8ced0a98b8cfa0bbcef022e407c9c1f2107cec1ba72e52e72e63e42e82ea2e900baa9db2d2c10a7520804ba8a954c0bc8aa9d6588681013981efb373381f65086a87441b2807cdc02f853b53e06bf4a80f88a94325886012a52a62a72a82a9b94fd3b048f001a60c1f302eb2ec07cc8f8001d4844107bf41ee93b41d0e8c854880401af62a806be0ac800065431057a41af6709b41d7e414dd3d4bc4b142581b8ead52e7007d871a108ad81ef907bcc1f2d07cacd2a51f8070f81b305e517a07bd45dc5e13f8007ae47a7cb92a051538493f0b90becee4033407bbcd9ffb250e4107ce18915943250820107cb90247c61ca4c6c117ba7c942a041f2775a842a049f47c07c47d47d01ef7 0x107ec8cfc02d951413aa32d968107aff2174cac185cb32a04cb3b2ff4ec100ef81fa82bf3f3b96fd3b0472f4009540204207cac9b8b3375f007ae47001d8c8201546320a0401d94d0107e98a8c073b07ef01fa5332521630b041eb3141f2561058c8281546321a041d504201021524cac1879321a043ae152012fbb85d32b0400432108041d084201361d24cac100010c84819874219041db4464071b81ea707b981c21071bc1865438079edaa01f21076940261cd410b1874963b0661d0c641db97439061d250ec1874953b07661d0e4107b80e908f01aa51e123d23edb932190419f406fe81ea007b881ee72e107b921da4cac10095323041b2c2682bc07dac99cc06bd402e591c107cd81def57f0095422047b4cd8ab480c1ec8f08f41b479c707eb0207ce01fa207dd01a6207e80186506f07de41f6d2eb07ca08f898c8fc1f65262001f381400b10a74208069d6e52c106cd41fa807dc01f6d07dbc02370681e200a7424041fa607ce41f6d07dac1b4b948e01c7e06dc18946e81f351b71b853e001fa0068e81a377354a407db01c01a3807107cf81d01ef907c908d41c94ee1d6e52c1065901f6807400187a3e21e8714a94ac150c8201007543004150c4201))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x106fdf2e758ec147643447c012993a803fb2d41fecb549041f7d7fe0cb531804036e4d4106ab4036d4c415bf0d3aea1eccac107dfdafc0210d4cd849432508601181f74438db9632904bc7fae58e4107643407fbc1ffc00eb98404283806458df41f7a0a212e0cb87180400ab06fc01fe706fa81f7806fb41fe806fe51e11b028280a180037b142a81bef07f981be94f207ddc1bec4e300eca85041bf70087526041ae987cb63a04282442c010b8ba10b01fe7076dc2831a85cb4b04306fa4dc0db01abd4ae4a33716b237337237586cb32a041a800964218041be43b806b8ca836d908241b64d32b0545d082813b7859321a05aacdba1f2cca81063000150c9012c006dec1ff0541bfd6b206ef8791d181df407bec1b80255084107ea2e534cac10696a53680e278bf5d07f90006ea81918076321804000b9323052242a590601a96cb3b0400f400754230551d8ca8106cfa1d2ccac1db8742907fb2cca4107eea1db2cec106ab0006d981cc1fa80cb94080432d9060107ea0207606ea81fe506cdc1aa907ff41fb607ef43a4007ef41d508601101841f6807fec3b29c60100a871204b10007cd81a533550765408053015581fad66ed532109041b732af (cond (Nat.blt j 34) 0x4287b0a0a02869074e828b4654d63b042828074e028710a1d428720a1d82874001d2607fa01a6a701bb006ec81ce621b2e61270a1e55c028610a0a41c2a07fd0a981cb706fa428ab0a18c286400d6535041b81c2a87b932a043b2e1e010001d950810087541041b673e44c2831646074801e3807f881a6406eac1ce007ae21d2586c106fe15a401d0c0010a0e41caf0b973080428a200987370428385004ea52e077e41fe32c3dc18640074212041a090a1fc321c8601071c01caa532071c41c7d0764218058fd58d592d9358ec107807907f958a01c3c0a0e54c58905e0fa1c941ae16f4078a6a5f2d2c10a972080403f58d410bb0a406fa25f2cca8153262800282e280009432204f0f706ecccc402e50d4107ec83c03f828315360a1b428a50028151d0ca81874962b043b772e58a41fdb962905d073a81f70070001bfc07fe8015084810b5421804014c8581246073981f6c07eb850ed007321304c9802e58dc10087324043901a7152a68007dc41fb016637f101bb254c941c05901b81e0283107906c90007e8f72e4ca4106e8e952e4ec107db800098323042e4021cc9810b74218041fbe141cbb06d941b660bc0096430041ff706ff41fa807fe0021d4901 0x10ec0a2a0048029d4901a7cb63a04287836c4f6077821ed94e8187b652a054b7f5948641071881be74028370a3c42863749320a056ffd94c86413be36f001dbb066c0d842834060bc1aeb749210a04ce02870146e80062bc283b009321304283d20287c078905fdb62190419acfdb921904cf2a1ed8ac1060a4286833306b946d4286b0028a30a2c0286adb8721904283733107c00a7324040dc8721905107907b001832c87d65b0428aa0a1c807bb06d884dc010c85810c4d04c801d0c901379139016070e428ae0097544041ce20f2072e9f07aa41c7b454955a42841e3420021d09417028ba63e0f87218041ce556c56d075ba1fb6d68187f964a042d002d50d4107ffddddda8e8d08828a43a2965fd3b0400a1ac6144c0fb0286c57657807ff41c71070cd5a4286d073a4282306fcb64c8424106c06af13c01ff407fc61f2e4e810a38c28a00a0b4286f0a1b81d3f1c282e0a2e41d3e0a1dee1764ec10a1dc287b0a1e4036c07e36e0b80a1b41e3d004983fc187306e0a0b41c2e07806f081fef4b307d36d36e07e4b10b50a1b01fcde81e3c0a1f50a9d8c3e81d640a2d83882c8012a0a1981ff75630a19d2901ce306add3af6e7d8ec107fb828670a2f8286a)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x12cf880063b41eeb0a1b028af0a84308041fb63e006ac9acc1a6d0a0dc1a6500182f070d81c12d98077eeea1d46417f93bedb652190431d9520107df5abc1e6707af43b2a0a012d7dc0194c9c1a84b63b041b6974cb63a04da8210c820106350306a8c1aa918c9d4428107cec0076f81aadec7fd6b041e7e577b74d63b040062f81aa407af01c6a0a280906bd8006fd0283b007632206a2d8ca81dca96190772a59641281f32176d94c64133e0a2b81eb6061e81c3f06bc109d8c681087310805ab00110b81c3c6ab1ae6e30a1d400a08c28fc0a38c1d780a2c01bf50a2cc28262c28a907cb50102832749632a0447a30a1d509d4c681069c81aea076ac18b206b842831069e405e10c488742252f08421080508159c187d071f400a39828bc06a42b0a3d01c6eb87d53b05594eefb23f5ac14670a0b29f2196811428ad00eec5077cc07fc075f0025cc8c1062a4286a0a0a01da2d6532190409873219043dc01cc80813795235253c1bf70a0b028260a1cd7c133f03a1000261c8c100874260428b5008432404018c84c15b0577a74b63b05017c0b9009732104025cc9810b806c841b7a0a1e428a0875962b0519cb0a2d0287b0cd8e1cad86c148fb028e0 0x41b2900192b06e881b6c07af41ae9008542604e071a01e3f0a09dda8ad90a150a582c10a5c800a2e419780a90a10ac071981928067bc1d400a5c81f6207006bb81eef0a4f40321d8c1481c700a2dc1f828350aa156d81fee72007ae028a407ec828428030a30a772f0a3ef6e5d4e4106dc01c2e0a3008072f88c01f350a3ddaadd94282e72d753961b04a0032d8ca0107a42800ecb65056c41b3406d773434829651a041fe6fec6519041fee22a181e2e0874208041cb7063072a97c65b05a8d0e825d4ca01425310a058036dd086410789c287d7fb7fa84b653a0509d8c281068b59f41c7a0a0817018e12f02a83b2952010a49890780a42108042980290c90106107be81fb707ee41fba07ef41fe2db972190568a9325ca810a1996eb25f58ec1db7321906125cca81012bd16802d94d4134b6e50cb654805aa9cb63a06972d8e81a7cb65a0428654790edc748042a4c8201077c428ba06c99d0a4c6c106ce90cc18f40698428f8db753190771d4c64107acc1eb2011955c919019ed5ab0a006c881ff30a2dadd758ec1077b0283e07ef01ef9201e72077bc0077bd23d18d5c11896a54c74d63b041fae00dca750418bd079bc00a0a8306abc1dec3dd2d94e81) (cond (Nat.blt j 38) 0x4007bc41ae60a5a81bb6009e01ea4181b730e70708c3a019300a5801ae563e441fa54c5e41a80063a81cf112b5711840a5a030a7b8321d0a0107ad41b42a03941fa3064b80073b01bb206d913d01ae2066913d41fa20a70a84a25230a6ec4fc027c141e7c06bf0286a00974220452a306d881e74521066883ec29210b70e00a1b03841b680021d086010f107b12007c0bc0a5ac296c0a5b828381002e5cd41079e0025cc881063c01e70065f83dc28fd00293f0a4f860a6d44e0297c07dc8296a0a0bc1cbe0c3d81f7b065f418ef0a732080429710ec001d4c82010075322043a4296e0019210a4c41ab643e329651a05d2594a810a3d41ab362dfdb6519044841ea50a5a918c1bb00a5d329f58ec1079d829cc4201341b3b07ec81b3d07dc8026f641ebb063ec494292b06ac10e3f6e4c641fdb93090429320a4c01b2b07db8025c84c177d4a2fdb65390448bf6d8c6410a0ec3bd362413f402f81a2132e4a81a84b62b06932e4a810a0886072d41e7a0719d0e1d24c42810a5a01e6b0a753080429d4c6010095303041b2e07d941b30001efa0a5a3fb21da41067981ff80ec8408041f38849610a0419f6069e01efea75b63b042838532b61b043b802e54d81 0x50add468107f843b2d0a01ec9f65b072f65d28184c953a0765fd96c106fe418e8002dd4ca0107706ee029e406ed81c2a06ff806b36f7fecb7690429ea07f841b270a5a828f25c29a80097637059ad48d4908d54954999a4ba42a242ea16407fd0182b6e32c4f46532102a3407ac001d90881135062ecd9b6e5d8e415260a6b03d000a1f81f687ee7b30a96548041b7c52d001df12ab0c76538046b9d653a052f84bc600fd655054b8612574cb53a041baf00a0a1dc29f10a79429b70a78459d6b46077b0a9802594d014ba2a3b96db5b053b54ab6d4c864153b87cb53a0429eb0148c0194c0c1849652a043cd2e438829e80740a8836e1d4e41001f3807eb9efa12a58a8100025d8cc113300876250419a67f46ac0641e8067d29d2e4ec174cb93a0419ed1ba329631a040258c8011b9301b6507d9829b407906e17b068cc29f485cb93a04a144842ac4c02b03b0297c0a1a0286207e941a640a7a01f6c07be419390a5a41aeea75b93b0429700a4b81aec0a29821cc820113c532960b041b7707eb0053c1429e407ed029ab0be0af0e70b97730a1842c02cc28f707e854aea12e4ec107a903a4296d06ee41bee463066a0214c42010a6ac2d5d72e4e8107d9c1f66)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x6a3b2de810a6cba9ff5ac10a5f1bfb1d758ec1007a81db007dd58c01f2a0728e92e14a813429e2dc63219047079881e3e0a290287e00ecb84041abf84b532a042a6e0e80a9887f418e8229fb2d681a7ed65a050dfb58c8241006d87a42a3e0a6f9ba81e273f2a4b952a07725486413f53f70fea748042a7a6e6b85c63b04006aa81f230a1cc1e22078cc79000a8b429b6a4b873a041aa80a3c0287100d57c0a0cc2a2b0053211042e5d0a010a1a9d4a586c106fc829a4dcb65190429b0128a4b653a041efb0a1ac290c82010a3a42e1d4a010b873280419e7074b85b019eb067db2f594e810789c3b2cca0132b851a040dcb65390480b87428042a6f0f806bf81dae0a3841f370a48c1be23eb06eedaa4fe41bbd20a0828fe1a006a901e26101f750a5e400097533043c0ee83e6a2e55281203ea10a0107092a1ff5ac152342352d3fa001d69070bc1bb7069c81e250a0e002e550010ecb7480429710ecb5480450a88428360a2e028393e20a0dc1c62063b818ed00a8424043d41b2106ffbfb594e41075b41be53f484b753a04ff03980066d01d6507ca85a43070f81ee507793f594c64106f881df51019e0140063a0010c8001205c06941ac1be006a841df3 (cond (Nat.blt j 41) 0x1082ab91c1cff172008f81c2054b873a055325ce810e4061c07ecfd95a07f661da410029370aacc1e73987d63b054adcc681cbd985a043b2d4a0100296c06cec29737e30a3d11f5efa16e5ce814d2a81e33072f5473a0acc46a41e3f459ac3881c2d5203e523a079b7718c424106ea871402dd0d41dcb7439041a003b2dd010a4b01ca006e0a7a47916fc085b742a041c71101cb306518007b907dc3b18ca010ea8528041cb000fec650419c1bb282b731a07f98c424106000ed63304007c80c0a5f9d5258ec1010a58c6815a84ad072a0018532f001caa072cc025d514185b974a0450abf000542108047c85f1d5258ac1536220a8b975a0612e5ce81342a15020106ee951cc828124f002ae80a0bc28e20ae06bc81f717340a2a42a33072d4a9c1dfb077f41dfe07cc428ab07fa0258842010e5dcb6219041943e87a825084201173a74b62b047dc4b772e50a41172a4b972a042a740a1a81f3006eca92dcca81781b692d94a813c2a760a2ac1af52280a494292d06990292b0a2b818a10a2b12ec29f1073dd10e6183aa15201a85b62b04187e06008296806bb87a828b2079c00a75c63b0440a5a801c1b72cb7d63b0500292dd4a81a4c752a0772dd4e41 0x6612ccac10658b72cc8641974cb3b0400acdcae41e7f6ff38282a0640600a09e612d8ec1984b52b043b258e010a7ac1861fb6321907ad8c8641dcb63290772d486410ec00ecb66041ff50ace41a75066c803725941066f019b20e90f2a7ec63a0419b60eb1b80a765380478ed94c4241002879482934cb9db6b072e771ac10a1a02ac0082b6c07aac1e223f700b8ae9d0864132d073881d300a9cc2a7207f9e196586c10abec2a73142b24079a43076e41ff400dcb67042ab70a18828630a6001a300ef069bea3b2da81001e6207488029d51410a9cc2b7507488282a295ddecc03658c8100ed96504707d941db340182a0b80ecb63805f841ee307aec283c984c63b0661f18ec106fd00372e5410a7f42a730abace00b98730508029af070d41bf101a9c19280a4a8292207fa8407db028bf064b81834201fbd068f40302921076901fe900ecb920403b2e5010ecb9480429aa00edb960428ba7be7ae101f67985cb4b041928068df25f6dac1001eae07cdc282f987dc6b04f984d63b041be70a80aafc29f1954c63b041be53f4070a400a2b03b2e5e010a3f41eeb0630a0a42a7f0a69c029509010e87f00a0a59e52e81d3207a0a6801ea800ba73107fb25da41)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x77258c641001eb80abfea7b2da812f15e82ea001ae80aac98762907261d8e41c9876490428650a1c819bb0076320041ff5062ec48c2b7007ff802d8c801078c01e7f0af8802d4c8c15e107e8cb8c5c83e4286c4220adf0007ed80190c88152f2f8b9632190661d90a4135b941daf0a1ac2942bc1bf60a10650a8bc187f103b725e0106af4283d062d019ce072a41ff7078a828670aef02b693c8072d1147f0a5420805c9c00a2d772584241dc9621904283b6281c246746306ab0cb800a7e02bb70adf828330a0d16b974319056427610a042abfb973219051e41977068f02b610e466e61cc641001ae10a4d4282e07e0aaf0187a60006ee0025885410650e84392b92633e53273732e82640addc282d3490a0f81e01d029330a88818721430a0ec20a0c41c01ab1061e01f00684dc1dfd06ae42b3c002af10aaf54c9d86c10ae9400c1aad0a0b43b17854b62b0430a6a800a2941d81f24061ca616d8ec1001ac296e07b8c1ff66828a375b974a041ffa0eb061fc2ddfe41c7c0b60ec0f37f607ca4196a07c87725c86416f1547210a043840009874704025d0d41071dc2b2f0e7075d470b20c194296807af7725d0e417ee06591fcc1f230ed7f000282e068 0x5e06b902cc1aec269972cec100db63505e281a3a081a70067e4283a07a8c282b07bf81a69241a6d003b19520106cd03a995201c65db3b0428af06ab41aa8002bf00a29428a60afb82b350ab0ac06b97ecc8424100cb6350721f6cec1dc9fb3b05306990690007fa42bef07ff42c3706ff02fc85d8c2810798000adc428b00a2bc29e80adc81f3a07cf01f3d3770adbc8942bed0b088287e0ad802c353280acb42baf0a7c01fbe0acb82be10aec06f02b384630aec428a50aef41fa407c947b01fb00768ff594c24100185a0a3ec40adbc28ae0a2b429e6077c8f901f3807ce41f3b0a1b82d0dd41c27009762304888025d90c107e9418f60a8fc2bfe0af944f1c1ec3240bb12d43f0aeac29ec076f04d82c2f0a3903bc1df10643200e307795b841f7807e800dcb98690418edb9876390428250acb8032e60410ecb9580438419f05c1bee0a0ac5c1594287c0ae9a62d8ca8107ad4306c9d28ee61d0a414a0002bf60aef428730aeec7901ba538b12e2ff42b984b62b041dc4d42c03b2d9201a7ecb6a041fec172b9863190418f66e50679c197b068c325b6cec1068c019fd068cc1af9b98653905bbfed4c4241b953109041a6b87c953a04006af4bb83b259201) (cond (Nat.blt j 45) 0x692e14e810818eb2262215f928b142aa03000abe028390eb8748048b8ec95a05d25486811c80a9f001b1547321a042c3f002c3b0ae8c1fa300c9755041ce127594842410a4db7254ca414c2a765772e54a41849521a040188d079818b23d8d8e4111390a54108041d65547621a042c3307dec282c075321807f594ca410002e1d08174b321a0402e5d0010ab91d25886811e8202c36cb3d62b0721f58ac1a7ecb3a041aad1ed0018a500d63250505cc8281fd62109042a104201849621a040068342962442a82c33061c028af07ad83b6d8e011260639b72594241282bb40a3ccee82bb543c0b19428e10aec81fb674b932a042b6f0ae887f82b700a9d42bf11b084b932a044fc2bf100b8733042a360afc4fb0286200dcb87041de20b0802ba022b54b932a042c2507d8c7ec1aef0afef65fd8ec1754932b072f65d681002ba607aa82b7a0afa4006cf03fb261d82410760a2ec28e80ade02be707aa261f2cec1079db2cc84241581aec0b1ac00a4c96702ba1742861783fc3b2e4e010add01c2b0a1a06b568828b9b932109042be2064c43b219201743b24ca0107bc0032a19c10a7981ff40633c20acf42c3207dc52f4025b0a1b0f9819290b19003b2d901 0x11a30854208046981ab51280ec1b6134240258c941dc9632906e588424106c9019a4061d01b3a126070809dee6194a41067ec18a806bb3ed484241b952109041b3386c952a041b3306dc4017b1a11cbc4b92d9484241db6542907ed950a41dc65439046ec1b2d06ce01ab206cb87fc9b82caaa7ec65a041fa006280006fcb72594a41db5210904187c002c390a5e029e40b0f0193b0aac02c3a4ae0a08828240a09429380649029e50a4f43b0258c8601578067845d09ac2cb00a5941f7e0b1a42966060d4ef02ca8761ce58ac1dc973290429390a0cc1f7f0a5949a8287c739621a0428330a83108042b3707ef8010c40010084310042ab623a00b87230612cc86810b298f0a18c1e32df58ac1cb9d62b041c003594941070064c03b2dce0127774b920a0693b2ce810a1c81afa754b63b05cee54a81fec9209043a9042012360b1c88875c92b0692d486810619f2d758ac122d002a36069d878c2c6e0a9f4fc001d4c0011028694260aaae1ee54a8106bc04521960b048bc18626220120af06184d063d14063cc2aa822edc953090588000073212042c340b73218042cbe4803fb58c10a0b018ef0a090292d6f8242c652c1fad0a8b5400a75340614e58ac1))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x42a213f0975c63b043a9d4a0106cf471fc218430a042a60860198c752a0662d4ca812e5722a9edc7a049c02c3f402c3e0aff8000a9842042c6c0b1c46017e82cab0b3ac2c3f0b3b16a07e5189df41fbc1f40670b0982c660a984080419c2c6a0adb0021d008100854020478cc0b1b42c6ffea9769042a790afdff72d8a41fdcb6590419ba322754b60b05d2d882810a7c652d94a810b1a3f7188241975c62b041b22521b60b07d9484241260077ac02b1077f372dcca4184b731a047782c6f94b752a041ebe0acd403b595410a68bfb54824184b721a072df54ac10018e984b521a07fb594a4107ade92dd4e811a12d88681537621a0772d88241361317620a040db6210907fb588641985b62b041e82c3da8ecb5a0400b0c82d650e55b35b70043214042c6707fc42ca60b29c2bfb0b2a01844bc2c74067ec4c02c3d1ee0689819fd1321f25640adf02cf10a69829a7067b0a842c36072e43dc2cef381c2b0a6ac0372d9411b41af854b63b042a6106010ac98021504811418b7dcb65290429b00b3802c340ae0b0d771884241985c62b0400052105042c320b4a429ac987cb5b042b74dcb5209042965987b52b042d310029f80a1dc29a006ecc68ee6108241 (cond (Nat.blt j 48) 0x44cc2d7b0b1ec2b6f0ad8403725d4133e003b72520122e073a8ab0032e508100ca977042aff0a9a0032e60012b80a1a02f81abe0a8842c270790032105042d23b832109042b6238cd6a1fb1ac1a8edc7a041e7e2e613928226d32d268401b81bc0087a899c1b81b4006107ff4032d8cc10610621bdec6fd3b057dc18818c193d37b06b1c1f3f541e3185b721a042ca2066af1d34cac10a98518057f26171d2c14c00b30b1e02c793250a3895d06dc19380a0cb7d32b0405419680053213042c82a610b1941b75249842da2066fd0ba5d6d8ec11020670b2c82cb70b2e4023a06006198b732a04bfc1a25142cb70aedc29e30b0fc3e82c66342ca0326002c3fdcbf63b04c86d82c133e002c7d0aefc2c760a6f42cb20b0ec3d802953cb07faf2db58ec1406ad1975c32b069d70cac141898b642a041978082c780aee829b80d7ac2cad0b1bc2c712fa002cad0aeb429b90854218057a42c3b98c754a04be42c74c75d32b055841925002c645c2ca2102ca7fdcb639042ca8002cb430384b632a0490b1840cb6dc3b041fbdcb6d53b0770c8424117c5fc5b7987c32b04021c848132d2662d94a81011e08803aa086011402232ee0b59029e007f982bec0abdc2d27 0x1373061d07f42cf23a4753962b06931d4e81081c211b31e53bf0a7e40a75b62b042cf30b4b4ecb1d758ac11f60098c2d7106cc002e61d4100b98570402e60dc13230ec983805e9829b40aaf43b2606017db942d760b6d42db667398b321a041aff2be984b53b04b8802d4c9c106fc098c89c1bee06ed42ca32f10e87418042aae0fe8748042b6b0af843a10860100fea84041bb284a973a0500678aea194a411c32fc2b0070943aa5d20106ccc00aec41bf10b6bee5d50e41dca9329042b7a875a93b04c1b50029ec0ec65380612994e810e8653804adca6529041bae0aea41bb7c65db2b065d2c86c106ec7f6c84241004b84e212a54a8106e940b96532904406e84283e000325d9412e9137131db65329042cf40b6a805c2d391e70693c89080ecb628041bb20b19c2b31101bb1007621206e5c842410ea06f80b900072ae1ea4ca81072cb2a76cec1001aec0a0c41d87b82a2f06b0a89019e262d664dcb3209050b01b0e925d2ccac16330a9f41e02b750b2dc2ca167023725d4e4136106ec02cf42f6a75b32b042cb70ad942ca30b2f81afabf2de81065bb2dbf4ec1002db90a8d4283c33906b98ab41a3f2f20a8a029fd0b1842c2e0b1e42b6c0a9e25d2d8ec1)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x1a5b742a042cb63aa3f70214acc6c1282ca2071ac4bc2ab40b4c021504201417630a04412f0ea9828060add06810b59ce90007bc84b4e8c70b5982d6c0b5b400ade42d0bf9fa829f80a6f6165d0a81982b31b042aac0b0e81c610a0d42d280aecd49d8c681a8c752a0771d50e4101c0b1802bf436a0b30adc82b2506c9c1ae90b7a0286a0a6c029b20ab98cb17b41b700b2e4ed843a706e90de02e70002b82b72682de60ac941b340b1a018210ac901ae80b0f42de763b0a6bc29b10ab957b02c3f060ac1b6f0b2e0e0b6d429e80b2a034280b89840acfc2d260a39828b4142a624747e4081fe33a60b69c2ea8070d419e20051800b6b02c2b5620b19004250b88c2b3c0b48c025d4c417e0142b7807efc2c65421530b052ac20b8f99a48c08bc2d7e0b4a42cf6538002da7549632a042d7c42500df82e6700b85310420b8e9abc2a390b9fc2d7e167070b006647fd00b93240429e236b00b9520042d7b1bc002da70b79c2de86a4066d4e942da12f53fb53d0a2994f82b320b5882bf70aaf02cb40aaec2cba14eec1f2636e135060981feb13608de42e280b6907cc8884f44c46ac00adb802dd50011908c2d4c86017f7003b8eb43aa106010b59c02a1098137e 0x106cf42cb20b8f028be0a8902b3a3a06610b2d01d4ffd10b4b428a93fb0aab42ee43ec00bc02dfe0af0b03b350cb900edb64804bdc2b2507f9c1bb242a0b4acdc03fcbd96dd7817cc28a7202be5082bf9641b3c4a423107dec60a8a42afa0b6c42cee0036c02a60881068702dec741fa406d8418a406cfc007cf4698c542a0430854308042af50abcc2ce90b7a42cf507e841b3e062841b3c00183a068c019f3074c82baa1880b6c81d34436061941b33001de4060bc2a3d98b542a042af20b5b81838068b819f100ecb54041d2f0d95428042ba60709c03a9d50100dc95706a7b2d681060f82dab06bd50bc006ed41bb406e901c76071d02d29b65321904292f0afc82bf50e853280428f985a963a0406f93f0181bb0071c01c370b494292c0afc83a150a0185a974a06e5d0864106e943a1d0a0100b802aee07ec01f733f30b3d01c762f24610c40af8bf72d864112f06c911b108c1f630e72bb1240a7c52169001db27fd2ba062c419a45b3501d31002bab2063365ae2b957d0a1a42a6082013e0ad8c68182b430a042db10fea828041f6806c9418bf06c8c0062ac28e8065f951d8c6815ac074a860028ad071ba96d8ca8117ca85b32b0418a70b2ad6a42dab) (cond (Nat.blt j 52) 0x4cd8ebc02cc8541073a03e29bb2ce81072b01d6c2ff3201c50148ee54c8641072b21ea54e8100cdee594c641101a36072b41cac2fc077e80077cd9bc1c27072c42ae6335dca6539043a195201072cc006d06fc41b800a6881bf846006480688be82b3b32c067cc2d616290768019fd075dd888707e9d2ec1f730b7b92c5090193e067fc9068843101fab132002bfa0ae8029a106fdd0fc18ff1a12f917c0ace819f20b5802c6b075fc2cfe1f307390294a102ded07f0b7f0cad8a019fc075d98841fa64ba07dc92c108c193d067f88068829d2d4ec1cb6fd5b041fa812f002e200d8955aa12dd4a810b7f51b01fb70a1f12e07801939064f00067dc1d71842b31b057ed2d02db807e812a82be2064df72d4c241064e65d2d4ec11bc0a8d81fbd001de30a1881dbd0aef806a30abec2de8282db40a6acdcc69c2df20b399d6a612810b4d50a41f260b284be401d50dc1070b42d603bb36706fad0cc2b760b1d91ac2bee0c2df70b7d4273417233242b2ed06906b001bba1000b0801801b6307ecdd52d8ac1428011804b81fab062ad0ec187f0b6bc7913dc73219042ee6985c73b04d882cec4250aecc7981fa17b007f940082e3b0ade849c1ba90ade41b7b 0x1001c2f3f20b6d02c7e0768429a60bbf829bf74a963a042da7001c3e3204250a6848f8fac2ba03fe0704a50b5918c98ec2ce267d0085436042da567b4ba2380b3899b59f85e41eed074a42ce7206f830a2f13b02ce30b0b01feb069ec28e54fe4b507fd428310b3066d01ef95730b7cc7bae9d4c6416271b50b7d82e30017ac2aa107fb4408d1f90b407b0b60b74800b8bc3852cc2e2e98c742a041baf628002dec1f8542b60b041fe54f9067c41fe8001e3e062a43b2602013b7172182e2a0ea9728042cf90b1c82e21dc7521904207eb41fe543e4ac43f06ea428be6220028b14e10b2e01fe098b650a041a6f0a2e53c81fe90a09419a807bb559c2be15fc0020a2bd2fc1fbe069b81f790a2e02e3a0b7f8007ea42a7543a0b7f400ba902be31700b0bc2be23e96aa0b5d91cc06317ae082be20b4942cfa0bd00ce02e66070943dc3e0fec4070b0cf06c98c42b6e0a51e00b3061fc2df20b5d029c2982c2e3b91686200c2a07a82e370a9c82c6274b632a053b0007fb41baa065901ba8012078c4187c0aecc20a6c916c0073a44d8c801ce7072b82d7c0b1f42b6b0b1982cbc0a78029ec072bc70abc423c4842a6e4fd367364018ddedea12ccac10b98e1298ca81)))))) (cond (Nat.blt j 79) (cond (Nat.blt j 66) (cond (Nat.blt j 59) (cond (Nat.blt j 56) (cond (Nat.blt j 54) 0x41efd2a4067901bafb74d62b045a41ffb0c2ea553807b881f6907ae81f780b9a6dcb546c14fb28056b00e65350425b8559950842ea80ba8c293b0019f200653070440b9a02ea14f73ff5418829b3064eed4b586c1a4cb52a0400a4a76dd4864166da4cb72a042c2fb72d61b041f3a0a6b402350ba982ea70b9807c01a3006ab42e790b1b02e336ea5fd068e2932d4e81002e38428731a0428f95290b9d82c690a0c432320ba8c2ea40b8f65d6d86c106aa400b9fc283b07baff994c641102e3b094a16a42e79636002e7d0a0e5982dd7586c10b8ac29a407cc400a4a772dcc6410b9c0fb82e2b0b294214c82010b3dc30a19828310a0f8a428310a0403e30a1bc80b8c000abe41fa526c0b4d82de10a282ea1d8a41ba87639042b7907eb82de6075ac2ba6070d82d67063c02802f7906106390edc02590d417cde04dc02e611c143a301c6b4320a6b82bad0b6ccb0b8c42a610e0122307ffc2e6e0afd028200bc8c2c6c0c74b20a942080428323bc0a0f402200b9c42e720b9cc6ec2c7e0b7f02f88a0acc2e640b0ddccad86c10b7f55e54cad82c16b30ecb538041ff6012f0282746f065f84912dd4982e2b063ec1e7594b532a07fb5946413bd0a3a949c00b8b44 (cond (Nat.blt j 55) 0x10bac8006d841b240e09c2cbb00a97540420bac0aac1a76174069d44cc00bb845a2a7b6d681066841a730029ee1c2a614e010bfa02c20065e02e7c543761b041a700a0c2a6d50a81069842e7f0a9210804197d92b531a040067ed18d50b7a42d2d528430a042d740a2c82fad0a2cc2df60718428e20a2dc29f2952b61b0429f40a7b429f3009f02ea70a9f89e828760b5c428b40a1dc2e290bde82d720a8e42d750b8d42e325280b8e02e3973507dc530f643c3d4814a59ec1829954b62b043e01f99ee932e0a81064d81cae06fc82a22296c82c790ba8819f90bba019767840a7b951d8428127b1ae6150a410b79c00c0214c9010bee81da7065a990019f14392c2de00a95408050d9520842810aceae0b586c102a32dd6810badc2fb4674434548732a042dba0029776bc00854220419b985a984a0429f400a98560570b1f41ae60768c187a0a29828760a1ac287906106b81e0b9cc2de40bae59942eb7002d220b6d4aa81d7b184567073882c7e0b99426b8066d829f242e5404f6668101bea066d418ea0b9c41aa813b0badc1db12790bad6dcb4c6c15243c0067c42ea853b07b94292b067d13d08d652d8ca81001921071e429ed429413c9991994e0bac4286d 0x10a6e120ea83280490b7d85081b3f0a48c2db70bbc81feb0b3a82f240bb95b90a882f370bce400a3b428e60bbb02ce998cb74a0429ec0a28c2db507cd42fe60b6d81c710ec9428040069972fb596810c2f3427d0bb801d3d07f981ca00a3f81c676aa0b6caa32d4e81002ded0a3d42d660bbf42ce30bbac28e006ce000b9a02db80b5982db30a5942deb082ebd6a60c2da2069841c23001fe20c28fa0b7b028be0b7b82ee40bff4287c01a91bc82da00b698047f07f8028f80a8ce4cad86c10a38828bb0a68c32a4ca010a1c42ee0a9d753a041a370a1dc29a30c94308042ff70a6842de80003b6a0010bc9428e1a8d754a041a370a5fdbaaa3b5d2810bac8297c07ee02a2b0028ff0a3884c029bf4763462610bc8828bedc7421905abc1a3400c7545042cb400cb7560403b2a081069c42da80b5802c2e0baa8382f069fc19a6004068c020b6f460a2b81b260a3a82eb94690b8b4c8c2c2b002da606fc42d3e00ca754042c2b0e0b42ea706d9c0082da40a1bc2d3c1390b0a82ea606d981a7b0e0b01a7c002db90828aa06c8850bad44d42e290b09c00a6a02caca9cb75a042d310b2f42c2506c982ea3017882ca9068a55886084c82c260b0902d380b8982da0)) (cond (Nat.blt j 57) 0x4386a0b2a82e3b079ac1e6c0b8e4193f1c1e28075a82ebb008742405ab6ea5d0e41077c01dec077a41da9002af9075bd6dc03b2d8c10b2c5f8d2882eb707ffc293977f0b7d0f072ad4801a760aaccbe11c019ab063c01b6977807bd81e79079c81deb00d5323042c376260b4f428fc06dc829e10a4d47b0a579102eaf0b7fc2dad0b6dc1db10b8d82ca53690b2d42f21078e8325d0a011fa0abc02a25db754390400e0d42df30bcb82f600c1c7e0bdc82f730ba881e395ba752b31b041e36002f6972dca81a8cb72a042a721e31f40a4a829ff0afbadd7592c10256dd0a8138292507f1f192b741a04021d48011e80b99c79c2c79013b9e889f5cd43610c20173d00d874407fb61da413c2ba40a3c02b28103082e251c2e230b5f000b7b82dbe0a2e5cf828b70029231710628c34b773d0a2d829ba1028b87350b7b402029280bcc07896d11ac1cb1001c6d0bd88ea02e6517d0b1c400b3d0306b0741c00e1902f2416a202efb0bcb429250bd8057390b3cea6dd0a815aa0a6fc1ca4adcc6810f50b8d42968317650a04287d001a6e5b692b631a06a6d8ca8106d001ae406d8428bf0a2f01aeb0a3841aec0029af7395bf0b3fc2db60a2f960acdc2efc06db81aea (cond (Nat.blt j 58) 0x10aea01ab27b97ba0b9bc006eac1bb50a4fc1fa706ee01bb77230b8e81e6707a8372594e41079f5a9c00b2f070b9d82e370b7c02e740bae067b3063dc2ee75ee076a840afd46d81da60b8942ef77ed5365210a0fc308aa829761f207aac2e38079941e7e07ae81e7c0a3d41e73001e7c079e08ec2e37079e818203a9001e62720065e42e362a8079dc01ff56a7b55e81fe0e1a8ee41eed07985bfc2a7a0b8d7725cc641079d404f416b13f002e3a0b7c8567e0d7a018f1b975429041d770778428eb002a6b1fa7b00b8cc28ea075d8f078f1be81ea07ab06b84387e0b2f82e6f3b40b9b42a750b8d6ea5cc641001935063b02c6d0bcecb0b898424d0b7ee5fb6da811ab0e9742804006df0500a97650428e4ba97539041dfb2c1e6c22d0ca7528041db40a68c2b22079ec2e670e1d800af901db71a5075d49e429650b7d0d6b9079e81e77077f43875077e42e66076d81df6001ab7082be3076d86909e029640b7cc1e75078c819690028bf6ef0e1cc2e640b9890075ccc0bb90000db76504036d8cc11802dd95c100b9751042a2f079d81db0077d41df2081e6322406ac5ba8386e0b8fc2e3d2c1d6e1c2ebf000215090107ac42cac079b803c9fdb7539042bfa1b6 0x41e7b5660e3a03218ca010ad980ba9631904383687c963a056a038e4078f81e61001a6e06fc431d8c6010e0cc90b9b01e37078d82e6b00e874204ba4292e0aeb81c7f0838ec07a941e60079cc1e7407ee838e10ad801e3e07ef14b41bfb52f52e064079e000fec7480403fb1d0100fec86040321d001c8fe74a04000db62304183f07bc4f9c38e407bc02eb5078a01df5101eec0b6f01e6b0b986ea5886410a8f213258a810ba84042107f80325952010ca6548041bef06fb9482ea594e41a65ed3b04321952010799038b10fc8748041ded077c81def002eaa0b9ac2e77682ea8079a9f9c19640bbecd7f30042102041972060853d55ac6f82fff065a93ccacc6fc1ea66e9532177298c641ca6db3b041bba07ef02e6907bcc1e760b8d42d230ade46fc1c6a0b2a41fa51e584a652a04087eca6a043b29960100eca64042e300b3f8abc02e99441ba654190402a594814b40adc06dc6f06e82ca1001db20dab08a95d42a367e007ebc387507be01e6c72a0b980293d0b9853d02da60adbcddc96519041bee7e07be0e1ac00afec6f01dac0b8ac2efd7f37651e753c5271e60a1941f31141e6a7280a3f5da02e3e0ec9548041e6adc95319053c612a54e81))) (cond (Nat.blt j 62) (cond (Nat.blt j 60) 0x42b2616f0e5ec00e0b49cc4f41bfb7f30a6dc28fd0bffc2a360a7e400b20e5b01f82ef1501e3b302fa8061f930a3c020bad829a32670bbb00078b839d4e49c4186307eec32a552010c29b10e4d5ec41f3a0619c1c620a3e02c280a7b029b02687b0fdb5309041ba2002f241c1c36061941c600b7e029ea0b8b030ec0f00aefc2f22b74d53b05bfd09c1ba006e8c00bb981e7d26b07ad81f2700db31304283500a9633041f3bca6ed3b041e7206e001eeb06dc02efc0bb902efa0c00a1ac19e7002f7c1dc0c963280447e30e776e7e65a52640aa8eea54c6410a5e819360bba3fb54c6416ff06df01b3c0bbb81c6f060e429bf00a8c2aaf0baf2ea5946410b00aa0a9b41c67060e418370e39000ae07ab42eba7692a1019b0183d066f4186c5605b653e2fe5eea18c641309077ed498187e066b4386948036cc8c15694ffb4c8641078c81ea80a5d81ea907ca41f7300b96430438f506607ffc18ad93b4ec1078c723fada81078c41e32feb3219042cef078d2997acec1002b7b0b9e82e7940be02bbc441e646fe00c7654049c031d4ca010038f8061cc2e770a5901e620ada429655750b59052480e0f803261841ba63219042b6a87ca63a0438ea0032a58e01 (cond (Nat.blt j 61) 0x42c3a0086422042a3207dd418a507cc41ba30adaa972d92815e8001e7a0afbd7e42dbc0e4b82fa00b7f56fc38ab6f76270e18086b9060d019b6060d41cb04e847a854c63b047841dac0b3ec032e15011bb060dc2a321039260bb929321ce81a4cb63a046e07d42ae66bd1bb0ae9407680bbfa572dce810e1002b370b9801ca907d981a3d0a9c82a2e0a9a42cf40e4f42efc0a8b42a680bdb82a3c0029b300a8765046c4488032dd9410b7e02fe40a1e02eae441e705327fc5fd0b6c81864061b42ef4062bc2fb80bcc018a0062c4eb050bc842f350bbe02eb10b2d82da50abbc38230729823c2b340acd42e3d00383b2a10e1e4f882060c8d0b8f81c290a7d4382506fd0292b077942a6416201ee42af30bbdc29f40bbe0287597cb63a04186b0be9400bccc29e80bad42ef80b68ea5ed8ec10bff81cbe0728480bccc60e0dc9f420b0d429fd12f131002ae9082f2c0b8e82aef2290bcc02ef80bcb818680aaa40060ac182c0aa9c1c230bcb42bec0bcbc036dd4c11350aba8591fe829240a7ac2b770a89c2ae80a6dc2ae9a94d63b042ae00050aca8ab01b61172c9edb5a044c81bed0029b70e4ec2c2e06fa42ae3076e9ebc18270cb6538042aa10ee9d50e41 0x41ff50a0ac28f15fa073a17f17edec02866002f6a07ce01f71fdb5219041f080e0de9320ca81a4c963a0693254e81c8edb3a05898af039a80b6f02da587c965a061bb6ce815f20a08cb80007feb29f6d6c166f0e5e0c940065b02dea3b2067ffed9506416300a9f81fa0620d97fb6b07b27edac1073a0286a0e6d800e58403fb2101a4c862a042bfc019c0e0e6f039720b9882c680b1a428b70ba8028a60a1f81d3a0a29018a7081eb00b0942df20e5902c780b8cd7d428e10bde838e16297fb0acd42f6163d0b8e018ae0b8e9d842f396c393e001e7e5a9062cc1a300e58c2c7307ae42d785e77670608418b77730a2f82e370739c28b73018bf061a43b81a3f5e00b8c82e330fa874804396956dca8ed6b043984b31b05ec41d03f41faf07ee02f350e4e81fb918800032610810b8d0032190010bcc839370fec6480693194a81a4cb62a07197b4ec107ea41fa80018b20a1e439ab0a2b400b6d82bff5fd0e6cc38ed0e2e42f6d5fe1f40bcd02a54ca01241e7112a0629819ea0e4d9b8439ba5f71528c38680b0fc0261514114021d04810a8d82ff80e5a801d0c441062a02ebf0f306ee42ea10bd942d20001e7906a0e6942e210629c282d07ccc2b6c003863)) (cond (Nat.blt j 64) (cond (Nat.blt j 63) 0x10e28030030bfa83879062941ab50e5e82af61b53a872807fa42b7b3aa0aef4025d4881072e8387e075b4000b97340429a60b4d02d39078edcc5ccc2e5d4a0107980e982c240039260e7fc392e0e0c1fb43a3007fc4608192106ffc1cef0b9b41d6a0e5d40987631904025d8c417eb0b4d039740e5d8025d0841062f41e7e073bc39bc06cb9984007f98283707906fe90f00190c4c1063ec03258dc106af5f9f724c42410bf9418b90039600a8bc1ee75fc0b880392907ba1ae8ee81fed0b8a03b6e4a010b0f4387d0bff438290e19ee618864107bc01f038fb796bccac2c6407cb02c760bd8c2c650b9d43b660e010aafc2df60a3d2e60c86416be141ee62f20b70ed9748042f760b4c02f740b9b42e6e0bdedefc18f30ada41f610e3ec2e760a0b5882e6194641542de90a3e028356330a2e41d2c0e88439760aec028a60a0b8287f07ef039b3a5c874a040726063dc18a1126069dc1a2322b064999c19d418a236c5f83b80e6d42e6a0b9ac39a23bb0a5f42e730affea7b6da810e69144039a80b1f82c7f075c060788039b20a0ac397300ca84004362f6752028350a0addac283067c00a765404cc439a40029bf0b78c2cb90a0b97e5da41cbd0a0a7f7258e41 0x10af85eb8f9828250abe82e2b077f82d78062bc3a2e078ed524842810039650b3cc20e8a41cf70a8dc2bf7002d7507dc418ac12d0a0e41e38066949c439b700a972406e5f4cac101e06ad8b9c183d060a46902cef0b5c81f6e0e6d039b5062a4187d06689dcc1e350e7d42836065dc4076f41b2e0c39f2072f80342de1382e6b076842e2c1418270aec4282b0a7c44064ec1d362e6060f018280a5e02cee0b5c439b30e89c18fb061f01cbd074b5d2548281526310a040070d81d2607f902ea407ed429e2064f0396b0e19c39b00e5b02c260a2f82bfd003a357e7062f82ae42e20e28838a77f70e3a41c354b762f06da81d28074c828380a0c428b51e1a42b31b042df67e50e2d839260a2edfc002a509810e4cc2aef0afb099dfc01e2eb9d654a06df595281b8d654a042ee506fa01bba073a42d682e5f2e4a810e2d4025d080100293c0b38c1ab8002db40e1b42e3e0b7fc20e8c42d2c3370e8b000b7f0ce4d0e1d8ae03878a87c96b04387c07c89da81c2a06cfc1977064b01cfd3a10a6cc2826c96d31b0463650954308042e360e0e039280ab906e42da872c0aee82b7f3a30af842c2c3ae1e0073fee17592c106efc1bb1073802d3f00cb976065f2e5681) (cond (Nat.blt j 65) 0x41cf218286406a174143a3f0e69c19e1781e27741d28849531a0693254a81c95ed3b0400b9c5bf039af7bc029cad86c1972b61b0402a5c981064c8ac0383b442ca40090b9b1ed039aa1038610addc39f10e7fc1ce97b72b71c2c6b00a97340439790a931080438380adfc2ca10039f30bbac2c6a0e1b82bba0adb41caba4b832a043a24069bb2e358ec10b1a43a2b547310a042dec7b10b7c2152e4ec1003a2e0e5d819b00b5d81da4302ee61c2c650b6b438690ada029bf072983a20079c41a6a0b1983a212e7a4b932a0418b8cb9e65b057a4386aa7edc5a042aa5a4c532a0418aec53d61b041e730b1d800e68839f1062f039e706c8819b2066d4197cb92d61b06e4b546c10e7e030e7e420e0883a2306c883a24002f6a075f039a3061902f220a7fcba08e82c72002a21072b42a220a8c400e0b802e5d5410bbe0397c0e7ac1d7906bf039a0065d819780e1e01ca597b653a06e5f54ec1072982977001a2f07cb01af906be8283b6a207bccc77c065b418f706bb41aeba4c962a0692e60a81241aa30beb83861081c62074c82eb00e5e03977001d341038ae7a14e306dd818af066b84c4283d0a9cc39630a7a87b42afd0e5842e237fe2aea87d65b04aec2cad 0x10a9b438fe065e439a0065e818630e28d1073dc2c3c0b7b8df100bdd40067b002a108810b6fca42190690ad86c1dca42190439200fca98804392f0bdf82ff506dbc392b0b6e02d390779c2bab07d84387d00feca60402a5088100a9420058c96b81e02c2f073a8a8c1f2ac63d62b050ad8c681a97c63b04250c8201066c41d270973108042bae0bda9feccf40067b439ee0e4d9ca407ec066f419671ec06ba419ec065a292d8ca81077fc19a70efa4b983a044d81c22067ac182863a0e6d19a9bedfc850aef2a1f18ec10adb439b1067f81ce40a8e830e1dc1b620b8d83a270e7981920065aa1525cec10a6e8da02f610e4c5c9039e90b6e83a7e0eba0392f7ec2ec0720b2e019400bc8838fb0b2841aa60ae91e7f4062e9fec1eb432a0b2dccac00e6d42d63501cfe0b2a42b7b0afc182c2f210ae8dfcc3a3b197d5f9c1eba0e8a4036dcd410e28c1ce00b2d587f9b32d61b043a61327a4cb32a042e223270a4ac2e2632152cc6c1003a640e6b019e60b6b01e2c142de30e1fc3a370a7d418660b2c41ea70b98038a20aafa92d4ca810e9872d798ec1a7edb5a04bf8bf400e6e818f40e7fd9067b418f70c1ea00e8f428a1074a451000e1a839fa0e6e418f3)))) (cond (Nat.blt j 72) (cond (Nat.blt j 69) (cond (Nat.blt j 67) 0x1849752a0418be0bec80071c01fe80b4f019f40e2b838af082a2a0aae03a37066ec2fe80e1b42c69074cc18bd0b8a82fb106c0019b80e0f82ea40b1a01d32002eef42c0abb5dc81a84001835365067fc2cf9077b42cf8079a01d6d06f801be20afd401d0c4c1066d42cec001d6906cf03aed071ac1fe3067bc1d2b0e2a43af00e2a80321d5010b18c3aed5ed074b655358ac10b88c3ae7001a6d0eba039390e2e038320e2941ba9060d838b64630b8dc39a4081830068841b39068c01fe0067b000b2d019f9357f41e6354a973a0428a40b3982cbd002cc3a7906ea80260c84130393506e9440e2d418e0060c839ef066b02067f55581dfd0e0ac3961005c42ba2066b02e78083a2906cd1ca0182b001fba07d845d81f2800f068a41d7a849432a042b7f1c1de00e8981fb80b4b019e4068a81cff06b8cc342c230a9e4392a0e4e803b2a4410669039600669438ae7e400ec9730578490e6a803aa5dc1b94d62b043aba643aad0e5ac029508810b2a00070e819ec060881aff074e01b2b0c007eb41b700039290addc18b306de439670ead83070e160e7f81ffc1b8ca4d32b042ffe0b3d029c39a3001db60e7f01fae0b48819ba068801ab900ca844040329d101 (cond (Nat.blt j 68) 0x4037295c13661838e1068c81cef101e2307dd81a3954cb63a0403b1d5010a2940076f81cbeecfdb5a0428a3001dbd0edd01f30075b81ce7076f329758ec10e0801ce900a9533042cf20ace400e1d038720e1d82eab0eca0387d0b2841d6b0baf41fa80e6d039be0b0c02c7f00b0b8c42db2082fea0e3d82feb0e3e019e5067f800bad81d69067f81fa60baa45009854306a171d2c10b3982d290e6bd4a50c2810039be0ed8cd903b6a0b3a038320b3ac1db30738400098433041a240b1cc18e60e5e818e70e6841f7f07de81fa00e6d83af106fa439a80b3881e7b0eda03b61001a670aef9306d901d7d101dff0e9941ff70688c1a69082cec0678850678db0e5fc39796120018f90e6b438ef0ebf070e5a0032a1d410ead039e90e8bc18ac0afa41e81d600b2942e373e50790bef80071f01a2e06db419bf0b421080418f6066fd70e3b03ab210396502ea1d0a4107fb41bb20039690aedc1bb9301b3d2c39a70ebd83828241a2506e883a3e077e01dfa077ec50e39c38e50b2f42fb907aac30a0f08dc38b70b1c438750e19c2ff0a87b53b0429ee0a0a88e02ee90789401f60a488ac994b4c6c10bb9c19230788c05f7b95d62b040358c8010aef0ab92a02ee4 0x1069b420b3bd0bc38600e0a039f90e4c81a22078a82b2c0b3c82d7f0b3c0ff02cf10b3fc2ce90e7f41fe70019ad0b3b439fc0ca8208041fe5829430a0403200e4c02ceb067d02ca40e0902b2b069e81eaa0e7d41a740b3c41db10eaa83b21069a41a6e069a838fa0039ac0e6fc3af9075c820b0b839310a7e42ded001da4069ac2e7b1002a610410e9e829f8064b03b220b4a41fe00adc039f60669c2ce87bc4280b5ac38210b1f839f10e9cc3a2114290c42010ebcc00b9a038220e7c81fbe062e82cef4260a9e02c79a8b732a042d230b4980741a6007ef029f40e7c819a30b391ee018f40b5d02ca30b1c839ed429310a0439fc011e02d27201a670bcd42e390c39b70e6d028620e6ec207ad42f780a4d818740ecac2c265400e7d43b7a2f70ee84eb81eb30bff01c225039ef00387f0b2ac38a4143b380e4a430bba01d7b0a4ee9d7592c12e80bdd41a3b0e7ccde41eb30aea03b790e7e0db4d0028350e49438eb0e3b4bcc2d361f5067d028f4a85b74b042d2c66b003924068d83922069882ea34af0e5d428f266a0b4d02d2b002f390a0ac2935066ed3068c01d7b068e42da50b2a00321d8413038792c2f700e7b8dd13a81eae0ae8c3b6952010edcc39f2)) (cond (Nat.blt j 70) 0x42961b63d51b042bf3279068f85a83ae947006acc28be0e1e83a61002d29061a02d7706adc2b6900ca742042dab0a1e039662b7068a01a6b0e1e03a3f0e3f41ae10ad942cf9075f81aa60e4fe131d4e81002f7f9754219046079f418bd4e9071c040c2fbb0e3a438e70e3ac2f7807e8828750b9c02de9066fb65d086410b5c83b7c0b69c38f10b290393d0e3ac00a290297c0a4e41c70001ae4ba74319042937071b8006aa81e7b330066f02b310b3c4296e079e452600eda7580438fa52f0c2d383220ec752804cd01f7b0e3f03927014ac29660a5a8297732a0becc40e38c3b750e3a804e00c3b740e59438e90e38a172592810bec42be20a5d428b40a58000e58838bc0a4fc2be10039b70e7d838a2070c839b600da977042ea70720b18c1aa906adc2b29068d4a073c01aa20076312042ebe066d8cb148c3a250a5914942d2a0e7e871438320e4f82c650e0d02d300e5803aa54a0100b7433043b6d062ec29380e4f4caea572d2c1175002efb66e0b4b41e839f23270bcf4193816a079e1298ca53caa2dd4a81078c42d33004d48e20a5cc6810b3bc2d31001e67383b7c4a2062d439f60e4e03b65182cba0e4c039fb229143936076a8be01a71068f41a6b (cond (Nat.blt j 71) 0x10b4d8397e6e02000e5e8bed38029202bb2bc0039380e4a81b280e2cc3941f6e0aae81abb07bac19e907ba81ee9001eba0ec8028b20b8981abe0aff039780e5e440b4cc39370e4a4321cc2010bbb038b10abcc01d4c08106a8c1ae301ae81dfa974d62b06a1758ac13ba0a6a820e2b4196e0e9d0393206cac39760b2f02d680afe82d350e6f800e2b41ab447c067882aee0ac9039230e5d40342f636b60a6d8bc01b300adb0707acc1df6364974d63b042dfe06bf04064803a7f0e58c53b70b4e82da80ade91e82cb90b6f439780e2ac2d670e2a83a710e4bc2b770e5cc1ab8067b4397184ca73a06e9cc86410018ef063b81ca20e3e438fd0819f00b6943baf0b2d82dba0e4902cb70e5c038fe0038730ba841ab80e4e00074b41abf07ac029a30bc0b1b019f1078c6e5b58ec107ab41eaeb96db3b04d9c2cfe00ed635042f7c0a6d8197727b972d31b0438a2a72b31b0439690e2803a3a0efe1507ad4392b4e3509c15802d693334cd982d3d0e4b83939001876283bbc4e2063d439780e4e01fac0e4ac506ae41eaa07ad0cfc2e7a0ed6548041e610acfd2e4036d95c10a5ec1eb507ad01eb307ce4b9ad974c6c10a3a029b0001ea30c1a3c0b9d81aed2c287b 0x1241a6e0b3903c385e40042103043073942da70ea802d770ead838fdeb65309043a2b071b01f7607bd42a690eae40069a43ab8221db94109043a290097416041f730e1d8025c8401b9d642a04a003b38303a7a0e9e43aa2072f840be0ece43ae506b983b630bec83ba0074060acbf47cc1c657432e506017e40097412056a800eab82f240dab01d3f0718cbe819e7b74d32b042daa0e2f4094b631a053d8025084010e2e832e486010b69ae758ca810678440bf9860019ef0a0e038b74f2003939283b3806ca01ebb0ecb83b7c303aa60e9dc1b203a30bcac1a7b5bd4ec17ff819630a04bc3d4c842410ca810804790c0bf82a2dc86810a6f419bab7d652a06a5f596c1071e425d48601001e6d783b6c07ba81eeb7c181fdc1c320aad4ba419b606fde9d2ccac10e3859f439680e38032a086010e5aaa2d94a81071d029b56276710e5a8396b0839770e68c396c0e9e84002d7a0e5be5d74cac1b75d32b043b6e0e9dc6e432a10601849721a0400a79c287f0e70e8c41c039b80eda43b680e8f03b6b0e5a03b6a0e49ce064a01af906a8cca01c79070941e3e064a41b2806a9021d04201066e83be10eab039b00e5c06327631a041ee1749631a041e614c308397c))) (cond (Nat.blt j 75) (cond (Nat.blt j 73) 0x43210860107c0b6dc1b701828a7101b780ef941f6307d903c62072ac3a3207dc02a2f06ad429f4073c02a31081ff10a06ed0e7a039e7001c2c073981b6a75cb32a0439e5003be90e5c03c3f0e8bc3c260e8b43b720ea801af022b072fc1ca80f0a01f6da7c965a041b2d0e4e02ffc0a8b88d01fed070a41ce30bfc01c2a0e7c400e8b839ee0e8b028620e8a839f40e78439b70fca748059f4206dc950ef98293b22806bb439f10729430b68c297c0e4d82ffa003bbe07cf41869072ec1ca40a5ec1f69a97b32b04506ab41ce80a8a5fa029eca95b32b07f2a58e4187ca95a0400ef8039eb06b9c29350ebd429e80039f20edc439f30edec3bb807cd818630f0d41bfb0e7d02dae003ab1fca8769043aafdb974290420edb83b640ede069828790a1dc07c2ebc0e8883a2000021d08010e3d02ae6083aac0eaac29370ead0387e0ea801a782fe0f1897b81c780eb843929003975141bf3069dc1bf506fd0387d06ecc3936a64b32b041eec0e6f839250ba801c76eca6539042b2387a654a0400f0f57a6d508424122d0eaec2ca40e9e8392307ce01c7207ce4be01f2b53c0eab82a58c6010bbec3a205e406ce0032a5d010003b6d9810bed42a280e1d03a76 (cond (Nat.blt j 74) 0x480097512042fba0f8517630a04e802877073a216508681003bb90097424041ae40eccc30bed818ab0a1ec025c848107f0a80028fb0a83429c00f2bd6d5307de82a380bb9829a30e7a438e906ca83aeb06f9039fa203cad0eed41de610842410bdb060ebd43afe074e81ae00ecbc9e0506e9c20e0a41e000e4ec2d640e4f5cc36dd04241829741a0400f1c438ed06dfc3a7d0e4e83938002de706de1cc02b81ba20b7ec3c700a2b419a80e7283a2506dac0181eb61039ba0e8f039f60c28ac0e3ac90e9ec396c0e5ac3a3e0f0c83b32067d839f80839fb0ed801b694780e7e43a24003af70e09c1b6806cec3b260eeb800eedc1b7f3c2ac00ebb03af50e0941b7a06ce43bac0ec9039340bde82e210a3c03a78219430a0438e707b07c0039310b4e83b3b183c6a0a29c38e60efc84083aeb0eba83af20ebcc38220e5981b640b6d43afe0039b40e7c04629b65d63b043c2b0e5903b2b47106d8819ef0e7f439f10e7c80070883bec0b1c82fec00397b0bffc2ffe0e8843a380e8e43a3a0e8ec3c6a003baf06ddc7721001de837c0630e4ac2d340ed6318043b3400db6370402e1d5c10acc6152ccac1071c9506fb83b7f07d0e79110e6ac39e7415a002108481 0x100d9633041cad0ed6328041ec2f300e4cc28fd0f1b43c6f0ecd41e838270e3841a240a59038290038730ab98037190c10e4c42def0eccc5b0036a1c414ad5c38e7070a819340a6e43cbd0a3e9f902f2d070ac1dc3a3006dc4d06ca9b0f088a0e8a030f1a83c6c0e09038be0688429610e0983c680a480386200db933042ce7003b640e1d038730edac2fff0eab43b614a0100852120615358ec1443aac0f67650f2f0681525cca810eab0036dccc10f2e0a1e81432548601003b340ecf4386d47c0ed901ba10efe03bf40e3d83d2052d0edd028321e606ad0d0ad88025484810eaa327b5d6810e2185003ce80efc1d1b50bea01bb20620ecc42fbf0ece81d760a4d41bbf6691720670b8f03aa082010e00eda82806e75cca81ed7f63b0440efc83bf1a85d64b06a3b5d6810edac4002a7db9d752a042a7b754d63b040073f0710e075b02ea60f0d82e6d0ecd802594881083c2d0e29419e90e7d800a29c1d370a9e82a78001af173100754270438e50e7cc39f10e7d039f50e2881f2b0fc0f0a81fa80fd0fe062d43ca70adcce9e165c86810e7ec1cb427c071b03c310e99c38c00ebfc3b210ec982ca4075988095421805cb43c730b99aa17192c10f1d032e54601)) (cond (Nat.blt j 77) (cond (Nat.blt j 76) 0x1cb9d32b0692e4868101086182c10a58c2e7e07be41e45948618c2817e60e18ea1358ec10038bb0b59c29fa0ecac1eb46e20039e50f2b43c6c0e7982e290eb8c5a000c840c10f1d03aeb0043105042b01ce30e498382a063067d039e80b7c432dcca014ff28ca03c3f1210ac0edd52f01b680aeec2e7d143a6b7c3d20103afc0f2bc025d50c10828230f29828241b007b0a1f41e83bae0029ff069882af10abc000e8c81de24be0e1c03af00ebbc3af20ebc43d21003b7d0edf0382a0a8a03ba5077842e6b0a90ad86a2d90a81a8cb42a0759084241cbed64a0400738860ede03b77a8cb93a042a220edfc1d260e5a76dcc42410af941b620e60f3d72fb58e810e2b6a32cca811b07af003a3d443cf20b10c76328041d660af85df81cec0748c2ae47362c3ca00ede83a26282ff40e3c03c350bdf039331e1074d402d908c100b74270428a2db7210906d93f4ec1141c76ec7fb6b041d7506ce617b1d28174cb32a0400eaf83a7e0eaf029ec0a8b42a2f0b4003c6f17b063e83cec072c83abd0b9943abb0e9842a2c17a2e20a8c0fb000a7a03c6e07fb05e818f90a3c03ceb072c4329d46010b98dd65086810e8faa52ccac10e8da172a52810b4d82ab40038e2477 0x10e3c03b790b97328043b7a0e2c429b80bab419c2a3f0edd038fe5c3bb80bffc3d610f0e880f2a419029a606c903c3207cf03b346f30f4b41b2f0f1f83a660f0b454ff075d46f6a3b65e810a5a030e3e038f3081aac0bce83cad0f6b82b3b061d800bba03c7f72b0edb8007cc028b907cc41827003d660e28c19780a5a01841b77b7d642a041f2f7280a692e3590a810bb901a7c0e3cc1aa7067069fc3ca83790f2a4006ec03c2f1c1c7d0ed983b650f28c3d360f2b41db8548632a043b670f1e43d700eda82a630c387f176745e01f2c0e4e01b2706ccc3a3eb8d652a042b34077cc0b8d632a043d6f07ca486194281243b6a0b3d43b640edb43c210f48400a8e43d3d0a5e839b90beb41c28075a03be50eda4192e0e8e4406a802ec3ca20f28438e70e3b03d6b00cb852056d83ab50f4bc39340edf8026109c11ae07c8c3b2007c94297e1c00edd03c710f5a02064b03c7a0e8883bf20bbbc00ed84032e10810ed9c3d680ebec3cfb0efec3b3e975d63b048614c2810ebec1f200a5e6e364ca8100d06e8460f4d01d3fa8b932a04bd85c402908501140210840100a841304a800071a43b3227f1720ca421804ac02f7f079dd0618c281219630a050c032904201) (cond (Nat.blt j 78) 0x5b883db10bc9490efc43c73083bf7179071801b3d683c6b0edb41b6806dd03a7f0e5b81b6c0f3843cb906dcc28f50eaf43cb70bdc01f6f0b7b01cb10f1983a6c070e81b230718c1ae30e49000bdf02f2e0ee94397206cf99b83ce00f1b43a7e0e5b420f1a82c3e06dc81af10a3d03abc0bdbc1f6e0b7ac3c65070e41c7c071883c730e48c1b2206b8800bec42e650ee982de00eea43db10f1ac1c380053103043c630b7a43bada8b953a041b3d063bc40eebcca144281328610a042dbe0bee400eeacd0b5942fb8003b300f686a16e4ec1082f740bc983b7d06cd9998ba82ef10e9d839650bb883c640ee9c1c310b78c3c3d005bc1b331f00bbc03b630f0c41b6a0bcb8006aedae82f69068803dbd0f690516e0e1bc40ecb4032a15010eb9c2eee0ec941bb907295789c9832948201003be30f5b03c650eee5fa03ca9071c41ca31c00bdb81abc0eddc3b760e48d0a8287f0f2c83c20069ec19ee07fec28e60beb01b6a067d152e60e8154b973a043c3a528731a0429a20beb438f20ee86e0f586c162d003be316506ca6a31d0a81a5c742a043a36103c350bab82f3a0be941aed082e3a06aa028bf0e3f000edf828770a3ac3d7c079941f380e3b41aac003cbd 0x43da80e3e800b5d02feb0bb9039a60b1dc3d7c0ebd42fe20ef982fb6003d223790e68429fe0f4f82fe000ba851043c220b4fc2fb30bbb43de506ece9ee14e81065982e210bca01b76102d6c0d97328042d69073890ae146810b5800075f02ebe0f5d83d770bef01d2f070bc2f6c831960b06d3654e8142b831a042d64001e6e071e01d3c071e41e74073fccd03d7906c8c3ba60c2ff6083d7a0f3e4dc02fb736f0bc9c00e4ec2d680f5c59f02cee003dba0f1fc3d6a06d88cc000f0b43d2e0bbb19b99bc39e70b7f11ac3c340e7d2ea190e410e6d02ac2de70ee9c3d310becc38f90e3ec3a2f0eea4026180c100986130439a40a4c42ab70e7f83c2006166a0aed82aa00eed41aff0e4fc1d2c0bef82d68181af7073a01c72077d01c2d071cc1b230b7c43a320ae9429630bad01ff207efc1b6767706c901db6a87d63b043aa60e5d41b2a36d62406fa43bb70a78c2df30bf983c6d932d61b0430f1eadd764ec15b10f2f03c780f2f8006ba819220f6b429e70efd4cb43d6200407fb41aec06bad0a18c6810a7e41f630f1e03c6d0bef41f7176573f528631a041b6906dd42b7f0a2bc3aa03a93b20a2d43c640bc901ae8014e01dae0bfcc1cf1303dbc0ec8c3cba))))) (cond (Nat.blt j 92) (cond (Nat.blt j 85) (cond (Nat.blt j 82) (cond (Nat.blt j 80) 0x420bf883e363290a5c03de50f2e42bf10f79c29630f7982aa00f7a02fe50f888006cf01d2d072de1525cac106cfc3dfd63f0f7fc382b3b8071c81c700f6a83da90f8803dfc0f7f804439f0201b3a072d419084201078da61d50a41ba75429041e60077841cb30e7c4296b06cbc3d2e00a7546041f6e07ab4db43a710f5e4e9c3d6e0aafc03b2e54100321070439690a7e5a0e5a0e98382d3a70e5cc3db100fbc39a30f7ec3de20e9dc38f80e7e81be90f4903d250f4a82fb90a08c3dad0aaa82a6b0c3d300f4bc3d760b6801c2c06ba83db006cd01b2b0bbc82ff60f8b02be707af83e260f6ec3dbc0f6f43dbe083da80bbcc2ef40bbd43df80f78000e5c43d390f7dc3dbf003d690bfac2e200befc1b2d0bed83be70e5d03abf0f8a81aec068fc3c7107e9429640bff473a4101d0286ccbed95a041af6ed98769040076a42eeb0f68c1af20bfa41af40bef428693c287752b831a043b6d4a01003da806c0e5a800e6883dad0e8903bf20e3d439e538f983c330f7c83a6e0e29c3da606cc02f6a073e43cfc0b6a9aa83abb0e69850f69c2d760ef9838230ef8c1b2d072843de90f5e420b5dc40f58800bf8c2fec0f5ac20b6981b7b074d83d7507a9800f6a43da3 (cond (Nat.blt j 81) 0x400f5ac3db00f6c83db10f78c1b670f791dcc2c23102077b03de80f9a83e210e8ac2aa70e8a03e7b0e6d43e2e0e6b83868001dad749432a041ee40aa943dea0f7d839ac0f7e03866001da90f1d43e340f7a43967074e82aa40a8f43df41ba0f7d9b01af8906bc83c29cb8ed6b043ae513f0f6a03d670e8a01a74075ac1a760e8902ae1101b6a07aec1d3b0799c28a0076a41df5075a8d8c3e2c075b03de60f79c1b210aa883e3d0c1b7007bcc1b6b065e43dad0a8f82f2e0eccc39b706a943c630f8b81cea0f8be172dce810f8b000efc41b804230f1c03e2f0f7d83aab0e3903aac0f78c3de40be9c1c600f4e03d390b79c3de10f5981afe0a9fc1db90f8e82df80f79830f6a82db40e0a820f7a81b6d0e4c83db67c006d9c1b3e0f8fc2bfa07bc43dee0f7bc3df00f7c550f6ec2f260bc9c2f280f8ac3df3002f290f28839b20eaf83c3e0f4c01ce50bfaa132dce810f8f4cc02fec0a5dc3ce00afe01eef0f7b429690f7bc0283bf10bc9f6e5d8a410f1803b2b0e6bc3da00f4fc3d3e0b0843c3f0098733043c3a00a97320418fb0e3a43c680e7e02d3200a743506e5f58ac16be0f4bc3d2e3eb0eadc3db80f4c18e80261d4410f4a02a7506bd03d34069e03e30 0x1075c91f365c84241083c610f6803de30f6843de00f5dc3d760039ed06580000d7633057a45d160eab039ec0f6f0243c0f9a03d730f99c3db50f7883db800b0e7dc3e6c0f8881eb10e9e43c670e5a83a330a6c880f29c3e67077f03df80f7d01dbc0f9a02a660b97218043e790e7e03df4077b80261c9c10f8bc3e300f7d039f80aad42a6e0f9e4396f0e7f81ff100954250420f6d01e3b0e6d41ff8066d439ba0fe077bc1ffa063b03d7407fdc1ff20fc0a9cc00f8c03ea70f8d01fbc0f8e820f9b83e360f8d43e380a1cc00f6e42a710e6cc5ce9ee4ca81001db707bbc1d7a0eaf03df40f5b020f5d43d740f6e9fb03df5077a83def0b7901c438710f7dc00f6bc1e360f6b039b0067f019fd0f5f43cf60f0cc2de20f7b01b3b0f7b41de90f7b839f2070a42e14ca010befc3a2806fe039ec0a9b83e710a9a43e290a9b02a670a9b400e8ac70f6b41e210e5d81e340f6a839ae0e7903a2e0f5ec3a290f9943d6c0f7a83d6e0a99c3d6d06ce42a690e6cc39b80e6d039bb0e6e42e108601082a6c0f99c39bf064c800f1c04077f83a3b0f2cc3dfa06dac1e7c067f019ff0a9902ea60cb5218042a69b5d932a040077b41e2c1fa0aa903e230a98c2a610a9982a67)) (cond (Nat.blt j 83) 0x1243e250a7fc257a07b885181eae02a53b4ec10aef060f5802d340acd0025909c10acd8007af86ba1e5086810a9a82a6725c65082810a8d828a70f8f01eee0a9883a750a98c3a770a8dc00a9802bb707dd82d2f0ead43a76003a2c4680ead15c83a750aed82d2e0001d908012a907ca83a720f6a43da80f8803afd0f8d03e350f4e03dac071f81efe243c61081c6f069f9ffc2c60068e11981a265700a3d42a720f98c3143da30f8fc1ee1003df90f7e819fd141a7d0fac820a9c438b00a3d1156f003e350f98430f8f41a610f8e61d6ccac10a8bc3e352300a8ec2bb156d003e3d0b2e41eb40aec15b0007ef3661d8e412c3ea50b9d03e310f8f41bf9082a2c07e943e35068f43e390f8ec2cb707ac82bae56a001f620f8c55a42a37002aad2c3df2203e750f8f46dc87639041ebc0f7f41eecfecb30906132d8a810a7d1886cc2c10a7c41a24001a717f20fa981a2b87cb62a041ea5065901ee7068ac29f10a7bc0db87639041a6e0fa8ee1f4cac10a7b81ee407b981ea20a68c3e34001c3d069b02c2e0fa850d029ed07b8c1ee507a8429a20f8cc04610a8ec39f50f9b41c3b001c6f0e8c43e370e9943e7f0faac2ca3069a81efb0e5d43e6c0eba01b2b4b9 (cond (Nat.blt j 84) 0x10e294e802a330b2d13e83b294a010618002a148810acd7661486410a8902d74002ca90b4e03aaf0fa882b330a8bc2a230abe81fa70a7a83e6a0c2d730a7e03b7bb97fd6b04ce03e3d003ea70e2881eeb0bef038be0f9bc38bd0bee800aea41dbe4ac001cad0abdc29af0e7e0293406c8c29b00a6c41f750f7d43df407dd81df00b2dc2b6f092d03ee00ecf43e740f9d41de20f28c19c1c43eeb0bae844a80faf43d310fa942ef306a001bf707da01de80bf07d981e3600764270439b10f9c83ca10c206ff01eff06fdc1cad0f8e400f1f84002aae0fb9c2931984d32b056ac00fac43e7d0f5d83e61477003ea50b5d41e3a07dbc1b82af00a6a039f10a4b6e5b50ec10f8ac29a90a6a83b660f8b83ded0f7b01ef10a6d82a2a06c603eb8079b43e69078b43eb90b1e03eeb0f1e43ea20a998396007cd8e0e3942eeb1e61f4cac1c87d32b043ee10fa9c3ebf0ecb41fe1482a760c75218041eed0a9cdd72e52810e9b41efe07cde5534cac10fa943ea6060b48016882a310a49c03b50d410a3b02aa3eb6fd3b043eb90a9943b73a86b32b043ea0083aa00ea882a250ad9c2a680a99c00facc1ef80b5d41f31c8eb65a043e7f0c852180418260003b2a5810fa843eee 0x450fafc1c620e89c3d42af60e4d43f2f0abe02ea8984d53b042afa00ed53504adc2e65ca7ed5b043e380fae81e320039fd070e43e7b0bff06781b730abc83c42b360a8d02a2a0fbec04f30ea9c3d600fbfc3ee60edec3b7c0facc3b31073b41e210e1dc3e290f3883af20b3c429320badc03b6194106ef43cf40ed0ed8748043e730f8c82fef074b83eb20f8d1d403cbe0f2f090e1980321d0816231030b3a14b83ebf0abb83f27b97ed6b043bb20f9d4dc000a9949003eb40f7f039f90e7f01e20103e730b9f8db838f40eec03f240fac03ea00dd8c20fac43ee70fac82e380bab828e60728c18b8003bf80a8a95c02ead073c81e2907289dd9ba000bb803f2f078a02a290faa800ee9d2c01e270e1d42a28074d83e2f0f49c2d7e0e39838bd003eba0f0e94f43ca40638a1325ce81103da00c3eaf0e7dc29bc87ed65a041dfa0789038720a8943ea60f8b03e6d0b5ec38e30e2e800e7bc1c220f8843e6d0fc8c2fee0e2bc00fac61725d2810adcc025d08c1001c2c0faf839eb0f7f4b103eb30c29f70ac9002dd84c10a7d429b00e2a82ffb0fbf81fb20a8e000a7c83e722c2fe6072b81faf0e2a41b320a8e0000edc82041d3f0fb9c03721dc10bf88036e1d41))) (cond (Nat.blt j 88) (cond (Nat.blt j 86) 0x5060c828116e0f58ac1001ca40fc983f62547620a043ea1fed6209041afe66e1758ac10f9803d3906a981a2c001a3d0eafc2aa20cb84080432e10601849620a06106582c1068bc1ae807ab5521c8681003ae10bdb42c200f4c43b2e0e010639c00faf03ef0083abf0bdac1a32003d310aff02ea70a3dc03718cc107cc42e4c86010097327043ba90fdac2ae6068d01a23073843aef0f4c40254c9c106aa0b0fbc9d5318ec1069f42b620c1a6f203aa2072e43ebd069c43967068a6e1f58ac1003ee106aa81ab406acc1ca006af01a2d73606ba801d040c10eab832d506010acbff98c82410bab43aa854b832a042b3407cd00069a03a7b072c81a6a069b81a22069c2dcf58ac10f8a400f4b43a30079a81ab70aafc1aa6fe65329041d3806a9b2e3996c10fb802eaf0f3fc393c0f3f03de70fac81caa4a6081ae3069a01ae10e9e01a640e9dc006b8c19f4067f41a77b53d62b05e9c01670f8bc2e3c0e02b300d9637041bdec81a01d2a241c3f07ec01e30076e849c1f3c079f81e3f0e7e81b6b0ebe41fb60fbb83ebb0c3ced0f3f41c6bed632190429390fbc42cec0babc00f9ec3e3a0f8e42a700f8ec3eba078f82bed0a3842b7400d6323042afa0aecc1be35f4 (cond (Nat.blt j 87) 0x43cf6083f230f7d4fa03d360f4dc3d3a0fde43d380028390e4f4df83e270f8a5e0fdd81a7606d803ab252600bc41cb706bb83eb80fc882bb30f6f43ca80a0e03dbc37d0c506ac36e58824106cbdc06cb80075c43f750f4c83a260f7bdfa81dfa0f7d43eb50fe81e85cb72a04a8c0183dbd0fca83f270c1b3b0bcd03ebd0e6ac3f6100954100438a70fee80849321a041b39b93d62b041a72003d2c0ca840804eb03f6f0f4b1d06c8c29ad611ec3e2b3b90f5d83ca54f58ac10fdbc00be843d610fbac1f3f0eacc3ab50efa43d630efb83ee806df41d7e06acc282a0b1cc1c2607ad41e6f0ab9c3f3a0600f7982fb56240e6dc3ded0f9cdce594a8107aa83bec732960b041a750098327043be90f180292c0a4b9b0f5b82c390a4d01a630ecbc3d7106206ba42d37183db20f4983d27101ca70fda87b8329502010ca5418050601a6507b8c00f9e03ce20f38723b6de810fd9850a69019320f88800f8bc3efa0f9d6932e0e810f9c860f9d438bf0f2f83f6c0c1e38064c03e2f0f881054c82810fdb41b290f5943d62068e01b2a06ac81a64003d65068f14e588681b75d62b041a61001c7c0f9f4606998a0eba01a675e7081af506bd8f068fc1eba0105d88281 0x40342a2407b842cedfdb63290402d8c94100b6323043fba06af019b50f6a801d884010a3841afd0f69c2da90fc803eec07af0019484c11839350b69d52588681009752104397b075ef72a54a410fcfdcb41b75db9532904fd81d000eb983cab067901b6d00392f0f6dc1c819a0003eed065f43d6e849631a041b790fec0382c06ac81e2c0bc843f310f4d03ef7076f819a1079ec3ca80b5fc1aa006cc439620f8ec00a5edd802c2f07acc2b2b0e7ec28263b40bfc43eeb0fadc0259008160e0c1daa0f9ec20f5acfb43fae0e0a81b7707ca42eff0fcbc3d320fbd41dbc065fc1e790f2982d7d069f81b2f0e5803e39003e290f8a83e320a9a41ea3075983e3e075e83c6e0050f7d83e280fd8c286d0fd80ec83e3b703faa06dd03ae6417650a041c4254c86010f6c81d43c6b703e3b419320a043efb003d6670f9c3d67078073a87d62b0450fba12dc3083d683f60fcc43c681b20f6bcf9c3bfd001f6c0f48c3bfc5770f6b800fcb02ef50a5a41b26076ccefc1a75a8d952a043937002b64581b39069f83de84b157400da973043dab0b5c5e03fb658a4106ae4b07dd4036588c1b96d52b0403b58941fed210904035484c10acf01a760065203055ac21d48201)) (cond (Nat.blt j 90) (cond (Nat.blt j 89) 0x107994282d0addc1aa506e0f2fc38e8075cca0eca4dd81d3c0fcf43fa70fa843d2d0a2f76dd50a41061c03d620819e70f6e03db906c983ffb06ed03dba06bf43974075cd4c8680007bfaa12dcec10b4a5f06bec1bb20669c1b663210c3de80f7a83ff90f7a43de7067e42a5d060106d881bbe00325d06010c97318041bbbdb97329040483de40f7883de0443d3a0f6902bf80f5dcc06cb01f9b00632030470a8dc1ef656a5ad4ac1143d6e0e5b8396a0f6c02b3dc96ed2b041b340750fcded8f486c130b0fde43df4433ba75329050c02b800ec803ce506e9c2eec068881b330fcd02bae1400e0b83daa0f6ac39650f5a41fb20ebfc3ce4a87db5b06a1ed4ac106e901b30067fc2bab0fcc76e594a410030fc9019b40f6981bb10f69c1aea0e5841f650f5941fae0f3803c3e00b6525043f6b077d400a8ac2a2d07ba82ce50b3d8c341ae80678428ee06ca83f2d0c3f7006e990a01b330b6900194c4c1503af80f2f41b7f067e800a2941e750f5e41b7e0e4ac19f9003e2d0f8fc3eaf0a2903ef50e9b80103e3c0f8f83e3f0f9883e67071f7fb2d8a410b09c3eec07b943a2d00b96230419ac0fba01ba90e306e9c00f498307ed03fbf0f6bc3d7cdca9629042a23 0x10ec883fed007541205d25946810ffb01bfb0a3ac3fed0bea81e3c516320a044838a96ed2b05d25442810bdb95d21b0401219c2f2d0a39829d5060107c903ffd0a5e82baf0095412061e5506814380b094287b719540a042e650a2ec007fbc3c320eefc48690fdc02c250b098486a0f89060f2f43b3b0bdc01fb60a3c028f20f888a0a1883fbc00ca9430402a50d4134e367c94ed2b06ea4c82410b20a2f100b3d004ed141e2807ec43fbc102ba7075b048360ffe83fb72330fec43eb10f4f41be50fdb43f7606cb83f6c06fd02120dc2b70120e45e83e01bf3002e2172d8a813390b1c11a81bf1235002b280aca8283a0a1cc1e281ea0fecc48360fee83ffe0a1d4287e0a1f400f7e440c3fb322f0789c3e6e0a1c83e6d0a0e429f40ae8c1d270eef41d741218d6fc3c83fbf0a93218043c83fbb0b9001d660c4142b250aaa828370f3b42e03fb80a2d828b5121842a8606ef83ff90ab0ffdc9001cf40f7d090fec01d65d97543905d6590681759321a042b210a0cc3ce90fed028b20a2c4483d0a94108041bb90ffd295324ec10ffc724fb4ac1b94d21b0428c0077f04cc28670affc282e0fed02b780fcb03feb281bad003f780e4d818b8062e438660b3cc2866) (cond (Nat.blt j 91) 0x400f9d018c3c7806fac29620eed84868121e83d2f0eda048331219c1c3d0fefc80fba429640f5919b43ee80f008483a122f82ca5076886e42a6f01bb9bbc30f9c43fb10ea899b8d0abd83fe907ac03d6a070d42b01c6a630070e194f486c16449800a9b01b7b0faa3b5bf96c10f0d02c600f3d7f94842410feb42e6ec97e52b040120984824120b440708c2a68075ec3120cc48303bd12efed9329041c62501c3b0048b50eaec2fea0e0b83fe10799c0075a02c7f481c3907f981c221848b46f60b1ec69e61358ac10f0f002a18d01fed5329041c3d0f4982fe90b1ea0e594a810b1f01c2843a0b0dc6940121ec482b120a1b8293214e81b93d52b0449002e4c941070e0035884c1db9210904035485c10f307ba18d848b1079f0507084025484c1c8fd65a042aa087c952a05ec4006fe02c2cc95ed2b0448316b60b6003cc3ac5121bc3fff0fff1ad01e43b43bae4f486c10b0a01ee707f0feb94c5882c1749531a041ee70b2120b40121fc2c660f4aee5bb4ac1974d21b0439c00b2a02b600ab942b610ff902b630a1c8018c84010a2a828a91f7078fc2b6e0ffa82be50c48240f39c28f4879641a0428bc003e31121e5680486508486f242a711ea1eb0b0c00 0x41ca254b0b2a4480482f06bf470728c387ca9ed65a0438e00eca03f201209c48ae0c286a0e3c448e6079d82bad079c449c2ca9875b62b0401219828bafdb95290614a582c10a0c048ab0a79c000fd865042b6f0b49fb2bf62c10ae9848a7122d41faf123b42ca2db8752904097521090401d949810c2bb4183dec06ef81c2212506bd01eea123fc486087cb52a044c42bed0728cb072904f80122e448af0aff82071b41ee80e0ac483e0b08848e70f4c0a5048fd003b594a010a0ec1ba8120e43a6a070e43f63002baf0f79c1bfd0c1ee5071a8283b062dc486d84cb52a0400baf448390adc43d2b274123e004b00aa801db36c487b3c483e1219470b3dc1cfa122a42bac0f790506fe82071d01bb71661219c486a0a0e01c760faf048f70f4a8013696cb52a07f54842410af8c00b1c41c3e17fad94a41071bc2b750f00ef0050ffd41ebc079ec4070f03071b828a3fec96290428300afe44863002d6b06ebc1ff95ba0b1b84874001b7b0f406eb84f4483e12184282e120b03a3d070b03f36003882ffbb96d65b04482d0ade0506df83cff0afd41b7f123b0483fc87d52b06e1f54ac1121f048b4003d6706e843eae06dec1d9482010f3ec1b7b0b9d6e5f54ac1)))) (cond (Nat.blt j 99) (cond (Nat.blt j 95) (cond (Nat.blt j 93) 0x42f385c1c290b1fc49270fae41f700fbdc1ae10fbd42ef40bbdc2122d05d4486e001ebb32d531a04286e0b2d0036d4dc10a0e829a90bfc03eb70a3c000bdd41c68b96520906596ccac1009652506ea594a41061901a2e06ccc1c380cf0fac41d650bafa592d8ec10f69c80e0dc00f9f03b7106be43da606be848f2417520a042eb30bda82ea40e841080448b10baae612c86c184c621a042eb106c9f1bb6ca8106c901cfd007073e83e35123dc3ea90bf8c3ee70fad003b259010bad43b25ce01072bc1b2606bc41af206bf0006ed83ead0fac43eae0049361248c48ea0f5fc3da0122dc2fb70a0e83c23120b43ee60fab448ba0a0c08082f65070e0382b0bca03da80fa943012d430f6943ea40b9cbf6d94a410048370a2a82072a81b250c3b641239400beec48eb074bc4835001b23fb65329042f610bcec2f66079f02f3c003de5567079d83b60b965429041c2c079e848e04ae0bd902f3a0a1bc00f7d0482d121b03da70f7d40365d84100d98610439e91f10a68029a4120d43bbf121d048750ffa448760f3ad99c5f83da6121b8482d120b039ea0ed0fffc2e048b30a5883ffb0660a3c4286d122b448bf0f5d048780f5d448ac1209038038a7070c03bfb (cond (Nat.blt j 94) 0x449ad0f8a42fbf0eed42a18c601126bc2f73a7c932a0721b6cec1075f42fe0003fed0bae81bab0fadd506eb02ee287ca94a043c6f001c700a6b82f73075c42cfd125b83f200e0e83f3e0f3e03832986b32b042f230bbf002e61441126bc2cf80bcfc2f3c06c9829380a7c400fdec3da70f8983c2c0f0b661ee16c1125fd96d0ca811a3071d402d948c10b3842d2a0e0b802e189c10f7e1eb43878683db20b9a82e700b9b848f3ba32109041be1075883be50f4e020e0f41d69125dc3832066003ee40ef982f2c0ed9828043828124fee608424106e8402cc84c10e0b81d6b07688032d0d410bad500bece5976cec15bb0e1e2a3b65a81d65fb3b041bf61aa1f2d2c153306de03ea41f6a7ecec106de02ee70fcb01d61caedb3a059728ca8100387d00da867069976cec1061e7b2bf5ac112682a324ca81a8c632a041d60c6edb3a041d37003b6596010bb8c2f6d7a00bae365becec10fb88492f0fba82fef06cf8497a124ec2fa7c85db2b04486f01c7e70feac3e756c02e6104100b843704a0baf860faac39780b9d9dc03b7b06ca03db506cb83efc06ce41cbab97410904492b441b39a95db2b06a5b6cac14f3073c848fefb62109042e7a0b9dc0069883826 0x10e8b41fad0bed83a360fc8c329cca014ad0f7c01c3700a753104486bfeca5390432948601141bee0bd8c3f310bbbc30baf7f6d8c2410a7f42daa070d4007790197b0b7936dfd8ec1001a0387506edc1dac72da7edb3a04036d89410b48c282f0b78c486a07aa81ae8001d7106bb43c260bbb83c380fc943c270e7c802dd91c10f8d81b220fc8c3c290f8b83db8b7421090438b50a5883c2b06e881ea0985b32b0450e7b448200bbb43eea0e7943eee0bfb612a5ca8106eec2f690c1aee123bc1afd075f83c210e1b81dab0a2e212a4ca8106eec2ef50660bca42ef30f284006e9018680bb8849bc0fce80125d83c24122f849b80ef804966141bc3123b01ba30e1942ff20e9c02f72125b5fd02eff074e0383e072e049aa85c962a0400eff01da60e6883d7806e0bfc7abf6628107cac00097650042fec07b0097525042f75123981cb206ec81d75076882e350bfb42fe30aca41f280ffe887bb076942fe70bfa000f0f81db20f78c186d0edd42e7b0a4f449390ba842ea20ba8028fe0a4fc1b449240e1f02ea50f8a529402d90941075cc3bf60e2a002e109c1242ebe0fbd42fea0bcf42b26125c0383a125c43862075fee58c4241a94db3b0450efe43da1)) (cond (Nat.blt j 97) (cond (Nat.blt j 96) 0x4025d48c10fe841cf10fe888ec2fae0659c1d270b0d08c8ac41daf23e631001bf20c0120dc49ed0fa23207a8c00fef03121a4486607a9c486c0f1a81d6307a8828f02ab123d02e28123e448fe4e50bc801fe8fdb73290448f6003f310f70fcd03fa70fccc3fb807a82ea150e4106fa42ef922e22f0fdec1ceb0bef01da2074cc1e7906ddc7c81daf001c34124d82b3b0ed7328040361cdc1d832109043ff1503fb54be07f8538802dd0c410bebc30719438b0122bc1de7768b64db3b0448600bdc81c3f0b7fc3f2d123d83e21074e8487f002f781c906cb9fac2fbe6770ffec2302e270f9cc483f0bdc438f30fcb03e2006cf42fe7079c83f740bed400f79c02d8c841126f01a83dbc4e90f7fa97b592810fca43a948601120e2972cca81120f80123bc3b380075426041c7c0fea42f6a0b4cc1e6d0fc8848f75e9122c449b757c4e40060fdb02fad0c2dff0bba83e6b0bda42a2b0e3ac3d640ffec1e6a0e2803ffc0f4a41c63421730b0400b3dc1d2f064b819f20ffc656d8ca8195cb32a0449b24bf003a780bee83d60081cbe074b01f2c0b7c41a2a303882dee071b000b7e42ee42448310cb6428042a240b6c43efd070f03df10039f1126cbb2bee6c1 0x42e6f0faec48a70bee4393b0fdc4292c0e084486b06dcca0fef070fb943ceb0e4a41d7000b542504393b121e83d6cdca94390440f5dc3fbb1258c6123c02a710aaa01aef0fc8bfb2d4e410f7965f2d4a810bfd8006cfc1c640ffa4286e0f7dc1be40fbfc00f9b848750c48e30aa903fe8c97d53b041b3d0fed800718848e40fed41be107184286b001db6dbd4ec10aab98c81cb60f7c8287b002b610075425055e018e60708bf5d50e415720a88c4a350f7b8486d5ef066a02ff4ecafd7b043e390e99818b50eba0014c8481123a83feb1209c49f70bea93d01cb20b98000b6ec1d340b00ed8758042fe80a2121a81d07128a449e4124e04a320fa944934069cc49390ffb04935120c83fb33e007fd420a98d4d818d6d02e3e0e3943eaa0e2f41eab128f03eac0789c3fab06e0020abac49650bca01ded0020b8f08f08f43ea80fea41cf90f6841db00e2f449e5002d35075b448300b8c81daf073e261ed8ac1073e44a38120914901cfe95cb72a043d7f065a83ab70fe9800e8f418ac0eafcc1258049a0126842a3d1c3fe3183f710c4870121b41eae121cc1ea92b2072d13b04926233975b62b0400fce03f83fae0fce83fbf07a9c49240bc848d88df725d4a41) (cond (Nat.blt j 98) 0x1141f232ad2ae0fbe43ffa075a83efb07180019484410718662d9468100b5325043964076ac00f3881efa0a5a049330fff449710ed805c43ffe0c4a2f42b0fbc83eff0e3b03ef40b4801daa983b52b043ef4075d81c3a12a983ff50fae43ff3003aac063ec3b2e122fc48bc00ea844044973123843a9086010bdd0bfc3b23539121902cfc124ae12d94a81074b81df206b9c1a3f014e449ac128e83cbd0b9dc3eb653a0a8983cbc078cc3ea90f3c43aa8063dc3b2a122bc486a068e429a80728c3120b83ae30ffdc3ff3128fa62dd4a810ffb41a620fcd448ed0ee9005350a0e15954e480ffb83fef081cbd1249c2feb063e4487d02a72cca810c487b125cc3da90a484497507288492294cb32a0400ecb82fe70ea9218044922921b60b0400ff943f2d1208049f4123d002dd4c41072c36d7d8ec10e0a91c02fe20748848fe002a7c56f0a4fc3a3752d00d8637057b01b438fd0fefc483d0e3d419f9120fc5063a83afd102f3a0f2bc28e606ac01eb9079a9ebc1ce80f9f03ab6124801cf30ebbc02610d810ffa94a43aef123e01abf0eca4280401030049f8129c049ea0fba03cee0f7ac3cfa0e4b03f270b4f42d3c0018e506d9c3004a2b07b2c3ab0003ffa523 0x41d3e0edac49b60a5b43f44839120e0000ca973041a7407ea41a6806af81af9122f44aac0ef07cac3b69003fff126d84970122c8487106588383275b632a043fe9124b8496d129f82ebb752b60b041d220a5dfb2fd8ec100852020449af5a95ec0002e18dc1068b81ea00beb55d83db66ad0e5a42aa60bb881eab6af0eb123e8382c0e1b43e6f0b9ec3fe7469feb6539043eba0fdd01d32074942b2a0abb4386b126bc3832001e70068b01e7e0f6d0396707aa4393f12af80987ed6b0403b661810bf940361d84100ed765041f41db20e19049b70ed7528041dce0f3d43d270ffd03cf60eb841db40fc983cf81320edc429d94a010e6944c838e82049e2079c03ee00f58448380f9981eb50e4b83f29074b05120b840e9f04abe0e4e04ab8a8c952a04393fc95db3b040123b83fb80e2ec1cab0f5e0383812af800bef032a54a01072a038360e4cc4ab30e4eea576cec1002b29127e449fa127ec2ab70730bdc01c67b98632904296f0095325043ef41c49b2071a41db107698397f0848e82a10fec83aad071e81c7b0bfcc2ff7129802fbd003ef7129844a2e0fbfc1ff912a943efc128c438b4123aa93218e81062d839270e3d838b80172c2b24127d449f606e))) (cond (Nat.blt j 102) (cond (Nat.blt j 100) 0x1120ec3b280e0f0483a0e0a019b3073d438a30e68039a81a20e0c21f28ca810e1b44abc0e4b43d2f068800069ac1ebd06fd439a61ba0838a90b8cc3f750fecc1dfa0a29c4aeb122a4492b0b60bfe8486f6a1001cfa120f42ebe1218dcc1bdc19b901f00edb6405acc3e677438ba0ec8419700fc8849282048a70ca9808043b3b121bc48280ebd44ab60eccbb3faea81074cc1d3c0fbd428b10c1eb80bf97fad8c2414350b40e6802eb20b98c2e75074f438e50ac943fac120e038a3073d40073e262d8c28107bac48670f7ac3f2a128122ebfad94241125f81ab66e70fea4496100486a4c3d2e073d43d630aab0483e122f16a42ab90a2b16b450e1f849f10f1c41a780789c48be06fac1f38083ff71bd06b8c48790ffe4487e0759c48f112ab02ee90fca0297707c1218c486200492c0b5ac497a0fe9c483e075f84a6e0a7125b81f01d2b753b60b042a02fec5750ed9c1fb3075ac49e898cb52a041f630fd8000b9b428610749c7f83fa4122c4387b0a4d01d2828412aa02124a43125dc1d2d003ff206af83ff50ffd048790fba448ec1259c29720f7120f8483d0049270c4975003cc8123881ae3004aa40bb8495b21048e90f1da5ced82c112380861cc2810f1 (cond (Nat.blt j 101) 0x41ab9071844a250fccc4935002f3006da429fe128d04931077e04ae31248c1b6a0019b20efa44a240fa8c1ab7082cbf0f8b01f2c5ea076c000a7f0212484492506da0492b0ffa0492e0b8c4286e0e3b8492f001f79125f44af963506d981dae0a1b41d6f0048e00edd448a912188032a6081123881af71ad075b448e0729101eba0bfe01f280fce83f2f12bac2f280fd9c4960126ac1d340b8b848a4066ec19ae0b48048a60f5ec48be636123dd8fc3fe8a9d653a05c903fe612ab4497e0c953280429e36381278998800f5ad7e080fca02b3d1c2ead0e2ec5121ac38350e2b0386600fec72041a2400c87520403f21d41001a7907bac39b41661e80e1f91b4386f0e0a82122dd7f0392f06a850a41aa5075c44a23003e770f88038ea075b83f270bb941d700038b41289c19ae77d069c41aa4121c0012be849ba241e21201a7607ba038a30e50708039b10e6a456ac103fbe0c48b4121f048b20e096a5f54ec1069b83ea20acb43fbe0028b06f30fad5bd406fd0f0a42b70122bc3dfb122c40121d8382d074801cfa0a9b020fcac49320a4a82f42dee0ede000fdee1ff6d681078942dc39f1124c02ec0120f43b2a0fca81bc3dab1228800b9f81df70065326043 0x107ccb27b6ce810e28839a287c932a042cbd12cb86f03da112cd01a721239c397f0e2d000edd9d1239848bd127e04aff126a44a2a0f6f81e340e0d01ae70fddc497d3848a8124ec70bbb41da7078e04824127ac38fb0d70f6a81da8344a3fa97d63b044a3c682a21001f2d0f5dc2c6f0e7d81f38527630a041a291a70e2fc4a3c077a44a3a076d1d9c4a23127f849f6078cc1da2418520a0652dc868132700014840c1129982243da40f5c81db7076e01f330aecc2b6e281dba0a3981de2076ec03c3da207eb03db7122c850cc85842c10fdec3c201269c3ffb122c84ae2127881d7f128d81de3128d028a60a7e449fd127e01df7127ac3be0001f3b06e841dbf076f802610c4107edc2d60127c049e90ef804a3c004afc07ce42a2e076f41ca55f70efb03e39003f3b0efbc1c3d07e8c22438ed129801e766790e30eef81dbc127b81dbb07ed40b6edc3a043d7c0f5a82c62076c02b6e07cac19fda87c32b041db1076e41da30bbeb1934cac10a5901da467812ba83f390fceea57192c1124e81d70128a8021d448172167a124d83c2c075ca56dc86810002e18cc10f5d01d3b10493706ccc3e6500b973104492e128c04fc4af10a8f83ef10a1c41df7081e6c)) (cond (Nat.blt j 104) (cond (Nat.blt j 103) 0x126dba9632904492912ac42eb60ce99eb8496f7acb975329050a400e498de82a7b3ed07accde40120883e280e8f83a6607c841aac075f02e7612abad4f486c107aac9a0fac38770e3b81aa812d9c3f21ce01a65ed2b0438760e1ec3878001aec0f2a81aed26507bf44aaa075e000ac803f7e068a81d666bc0065427043c3212a883e78073e480eeac49be122a0706bc838710798c2d2d07be83a04932123c84930123ecb122cc38a30c95418043a2606be43c36ba954390432150601073b0da723aa568107c8c48fcba97329051e400ee9c39a51bc004a7112ba84a790f4a0387c129e84973123d148431b50e2d04af10e28e931d8e81005841ae90e1a01e3a124a44aef12cac2d2407bc4492712c980325d5010e7f403261401122ac3caf067a41978b987329041eed07bec01ef076818bc4aa207cc18c01f43ee7241f2912bc43db30f8843b39123e03f2607dd450fdc02ba5129cc4b6d12db03f611249c4a75123b84a74128804b270e5fc39a80ba07cdc2f03a200e7e06c84b770fd9c3fa61601075ac397a0afdc03fb2501078d04b62124865d2d8ac1129b0496f12c80012d944afb0ffac28f10ff84492108397712df03833124068d8012dc839f312ca839fb 0x60ed48681537620a051d92cc1f28070e40141eac07dc7f9884241192c51c01c373a9cb5e62b0652d48681001ea40a794407a9652d88681983b62b04e911ac046907a8ce8e52dcc681004aac129b92902a7746c42512698cf10982ab4b73d21b04012b80fa01e7307d983d304a212aa802fa079a84a220eb803ff43f4079d0df8407812aa41e760048380fd841ea912887b5bf56c10bcf43ff23f22ec37cb73d52b041d44aa6079cc012d94483507a9849fe00cb65504bd43fef07aac4bbc07ab000a0ccef8efc1a32120a43aa95c30f7e038848f70ff123d81d7506ab43e3a06ab838e10c76528041a7e07ad93cc006c9c38a63bbb63db2b041e770b5841dad0fc125984964125886067c44b3912ee04b60125a01ea8120c03e36124bc3a6c0e9d01f2f12cb01ebb076a84aa4a4c653a042f350ba8c1eae0eab039aac65ed2b04fe0036c84c1365cec86c10f8f83eed0049ed27d124841d6a124a81d6b0c2f3163d652a041eb57eb001ea83049230eeec40c48290f8bc3a650e9b41f2806acc1da30b9f44ab587a653a04826f3f20e3d4a12db81ab30e290387f0e28400f8a83ce9123a440e3d10b037ae069f9ec01f2c37e37d3f10050f3a048e80e3cc3ce4) (cond (Nat.blt j 105) 0x41c7f067fc00b00b1fc4b3012dbc4b7012b904b710b0b42baa0e3982a2c06c07eb83e610bc882e220a1e42ae712bac4aab07bb4497c12bc03cbf2f0069b4497d3c3fff06aadcf41f3a12c902fff341f7c12cb4018840c107b90f8917020f7e840f4a001691680fe9848044b770af12bbc49af001ee24e207cf0212bd8486d5a612bf83dad121bc4aff127e01ee3127b830fda929d1f84b761e90a6ec00f0a01a77128e04a3e47d241c6c6b70a6e84aaa12bc04129f02866127b6152dcec1548321a043f674a40254ed8ac14e206fe42d720ffc84afa07af80214c84106fe928614ed86c10fd8c007b8849f10e9f449ea004ae106fc12e449f007ae41f6f00493112790283d129cc713c0b6843121c03f790aa801eb007aa849bd0a1d4cc41eab120ae61f54ac1079a44bf70b5e81a6d128c529c2e70004b7e0eff41a6c128c04a2d128cd1c9ab029af0b9bcfcc4a7e12af8296c079fe5ced8ac100b7325042b6b444ae0721b60b044ae112b804ae30e6804ae21bf0f088397f12b901ea0079fc3c6a1ab003f62129ec4b6612b841a6346e583c7b12afc1f360ecac2d7b0aae41d780f0a93481ebb07aa8296844f0f5801ea107aac4b21182a60c201121980214c081 0x100000003c1000001f0400000bc1000003f04000013c1000005f0400001bc1000007f04000027c10098763040261d9410cba988043b72ea010edba18043b6e8e010edba48043b6e96010edba68043b6e9e010edba880403b6e88100edba4043fb6ea01000008f0402e5d84100b9861043b6a62010ebacbec1a200f8f04a7c127f0497012d8c4a280f8f44b3e0f0b438e507fe83ffe0e3984a661209838f0082c7c)))))))

theorem ok : empty (outer blk 106 700 107 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 106 700 107 CC8.ok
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
        exists_eq_left, v1691, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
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
