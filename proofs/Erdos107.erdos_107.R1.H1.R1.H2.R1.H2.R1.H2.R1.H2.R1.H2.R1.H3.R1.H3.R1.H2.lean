import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,false),(292,false)],[(1435,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41d43b6d9601078b6dc84a041ef21084241074001b402a1c0c106b0c96428042881eb7279dac168032e6141b9c876a06e729da81b86c74b07b729c24100ba866042e990a010b10edb958043f6e560107d37b2a1c241fca870906a171d2c1a86c74b0436ea16010ba865807b6ff2ac1dbfecaa061971d2c1076fec87090767b21a81001b41fa1969d2c1dbeca8a0436e19601001b0032e548106ddcbe76b04037254810fdc958041ac32d90a01060d9ea76a046eba730907fa9cc2410cba7480772ffaac1001cd92e9ce810cba8680772e9c2410124c1d5d7967c1800008730504c861c2c1421870b04261cca010ba8328042ea10a01a732109071cc84241d732109079cc8424100a843106a131cec1a84d73b06a139cec161a242590ca01b96c74b06e5b5d2c10640652cc06637b72e9e41365b2e9281d9eba8a07fae90e4100b6036590a01b9ca86a06e76a1a81d9ea86a04372e560100db9520400000fc10fed958040649873a072a1cc241ea87309061ce8c2c1b9dca8a07727aa2c1edca3090437259601964ca3b0400dca74804372a1a01eca7309061929cec102e771da81b9dca6a07b71cc241a64c73b040b96e74b065ae9d2810feb95807fae9c241 0x1245e037254a01123c96e74b054a61c68116c0fec958041ab65b9d2c100feca506d7658a81281b41b8016edc9e74b047203b993019c196d7250a81025b29d2810ac16c0b64208045a401d08041a86e74b07aa3dd2c100a72050439917ed729ca81b5ca73a05b2d94a1c6c1432710b04021c414102a10c8641432871b050ca1c2c196ca84a0402a1c4c10b53208044eca00b5434044e2d729d281fea8719050dcfea9a0400690740c54328041d6db2a1281fedca7907b729c641b9fed8a0610a9c6c1843a71b04261082010543108054990c6810b52108044fe742090544c3f72d60140e02a5b9d2c1dc5e74b0480fedb58076e7aa2c1db6e74b07faa10e410fdb658076ffaa681000372d401b5d842a06d7210a81d84e73b07b7210e41fe7310906e7f72281dcafe7b040743210905d9084241a742109071d084241d742109079d084241421730b042610ca01098642804029d914100c764504039d91415c32e596010db9658042e590a01edcb98906a5b1d2c10bd0dcb658042d90ca01b6c874a06db29d281201ec1f41f82802882902a02982fc2f83856dcae73b04c869c2c1843a70b065b28ca81216430a042e588601008edc870904e0b64c2cf6fb2a681) (cond (Nat.blt j 3) 0x7b2108641135a96c84b076ffb268117cfeca879040ca84219072a10c641fca8439047cc48448848c490e0fed85e74b040361d4010fed75807b5d086416019819ee7f6a2810849849c4a04a44a801721242c19c4b2a0b0c6c1d84ec3b04dfec3109040371cd41dafec7a045ec742190401a1fedc739045aadb71d281b6da74a07f1d08241742c31b07b6bf1ec1edc310906e7b6a281a84dc3b040c743219075d0c8641072a943219044c05c6a5b5d2c10098436042ea18e01170601c32a39d2c1ca8f74b044e0aedcf74b05d6e5b71d281fedc719040321c4c1432c71b058ca1c6c196dc43a042e58ca01003fb6a6010e1da8e74b0470a20a30a10ba00b542406d76a0a81b5dc74a06a0b1c6c1edc71090400a4098320806d76a0e81ca83219040c843219041ec1f3b2a1c641fca871907b721c64107c0ff96dc84a041f03b659601b5dc84a07b7f2a6810ae006bae7b2a2812401d0c041008730004261cc2010b64308042ea0c20100a8731043abb729ce4100588029cc1410987318041c79d0c8641f743219041fb72b9d2c10630ba8438056070071067432a71b0650a9c6c1329871a0657290e81b6ca43a06e7290e8100b93220402d8c9810b621080658a9c6c1 0x46a06e06805ffaa1c42410072bd1302351752202e01fe17600dc98504af44ec4f001d0c841429870a046dea1cc864117c13b17516d1a617b1271b417ab5c873a046840edca87904032a1cc1ca87219040261c901098210805600e87420403add081fe74219044b803fa1d4100feb75072a3f9ec1447887b76e7fa2c1786b97181fc283b2a10e412721a01a11a20ad1a317d00ed8750428c2e83a3b6a10e410a30a40761f400ec875047982a402680670c5e418c1903941a82a061e5b9fec8a041ac1d01c07cc000fedc504d00fed750403fb1d411efb6ed74a05d3b1ce8139d0b706c141749523e005e82a8150c82010064320046c46f02e01b88f402a1914100ba844047ec2e90ca0153fb721e41fedb9890478edb61d2815878ffb6a1e4173f2108641842c31b0403b6a5810a9eb9fc8b07fb70c6410bf0740feb65806a1f70ec196dc73a07f1d0864122b732c10b07b63f1ec1fedc10906dbb61281842dc1b040138ed8421906a5b612c100dca96042849943c0f1af161b6dca4a06db6a1281eda871907b6a1ce41da8ec7b04261c42010fc1fc784d45ec1843f72a6010a0a42c71b0610b1c6c1b5da42a0469b6939cec1dc8fe7b07f9cc8641036e7b22c1134)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x43ae596010fb9658042e594a010b96538042e590e0127700dba9405d94c864100a964506a59086412750dcb758042e54ca01cb7421905dca7421907a9d08641fa7421904029d0d41a74321905d0a8c6c100ca875041a42c09849b0cac8aee7faa28126cedca319049db723a9ec10b4276284b7b73e9ec11fa2261210b286c184ca32a04c34e3cb9401fa742a10b04a843ca1b047e47ebfa8c42411fad84ea3b0489c0103fedca19047c40742ca1b05d328ca81edca10907fa8c8641732a10b0761fa8ec12b701a2674c032a1c4126d00ca703048fcbd19061271272a87c10b04bd8184188a1018c1901945c819819c1e08a41a42987d81b839c3a0aec7a47a87ac3d87b079803b61dc10ec123131343b43b83808f803b21dc12300f3007b45f841e30e70e80e90ea12112f2c30e32260098434043f48b89bc8ec9c4900ac02bc2ec8ec0078182988e83c81e428c3effb61c24100fc875048841f02f81f8ab4294298022b98b643a043dc3e08a09a43e88d49ac313bfedc709044e03fc01261e6eda8709044b069f2a1c42411a51be12612712812912a005f089cb9c89492e5163288bc03aa1d41ea8721907faa1c2411be17cea73219046b49886ec5fed721ca81 0x426194e0126f864a71b042d6d7290e810964108042dc02d4c901841a70b049b4b809d14a61068100d84ef4efced41acddd226640ef0dc8dd450cdb8a3c8feba71904500df0ee4de4abffa9c42411a700aa4990a9898c73f30feb8580403b2e401b86e74b043367377c9ea86a04dcc9e4033e149dc40003fae94106f27606d3b0dcbea8b04e9cd8832e1960186ba74a04032c2a827e23923b23e0db932804000dca8404ee8ee4cf037219601c86e74b0450fec858076ffb228100cb85204ce4c940ecaf74b07fb29c6410dca438048b403a23a00dcb85804df0bf8bfccc6a1bdd2c12783323a7edbfa8b04c84018df8df01c8be8dc4707413bfedca49042e8e93b67f22c12fe1f3edbfc7b065b6dd28100b36cb96ca4b04684031d08c1edc421906e5b712c1374376d9eca8a07b290864100eca430403b29dc15403a9d10100db432e54a0132200edcb50402614881edb964904bb8da8db0d88e3a336000eba750432ea1601eb742190450e137f24e8432e90e0185a432a07aebdd2c11ec036ebf9ec1c9dba8a04db0be49dcbfe7b040377a85e74b04de0d9ccdcda4cd4058029d08c10a2dcbea7b07ae90864136336596cb74a04cc1d0ae86c1edcba1904027927a) (cond (Nat.blt j 7) 0x1549873a0729cc86411fa0b5432804181b1b0069439871a042ea50a01369283fb5da01ed7321906a535cec12aeda8e76b044ec7320907b71cca411e62af23a36b010cceb5da84a04ed8da40edcf76b0486e53718e811bb71cc64117fa86c73b058c71c2c1098631804040626d03b67ea2c12b2a8fc76a06a531cec11003e5371ce81265fc73219040007310304d3300986328040190c4c1ca86319040edc7409048d87aaa371da811ad16923e221daec76a06d76992813300af23a2a196da73a065369ce8126c0ed9428058c9c42c1429871a045a0000654330426190e010ec5c5d0032ea00100cba82045cc3f4032e1dc100dcba5043d43d0ff071761772a41793f04373f1b96ec4b0489829c5f82a3fb1086410a8d9fec8a04df83f659601dbfec7a0428000cfa90c0fad0bc6d42890c428faebf1ec10a33ee3793f626e3f807d07e008ac9f4df0df4fa4df8dfcd3a222e7721a813773783f408e8cfd8dfc8c49a49f8b84010b809f437210e0122eec8f74b04df40264fec871904dec0dc8e74b0498c032a10c12b9276001bcef832590e010d96438043947fc9c09c4ca4cacd901a4d00dcb90040372e5c13efdb9e76b04f88d909bcbb45d4ddcd98b800372d481 0x1ebfda6a040478fedba7904d84906e36b46efca730907f2990e414aadbeca6a0436d90a01010ac6cc6d02e5942011b406aca86439051bca184fca8739041d2a1f1cec106e2ef42806632233d33b00da12a81d53989bd09c190cdcc8c898c882c82f8f84c9c2d32a58c64133b33927e14a80a88027e00c743504bbc7f49e4594cde59370ec142306906006e2224a60710ae26b3bd0ba27d0b032327f963dc1b0403b7142c4b98bb08f8980ac8f8c44214e006c3d03bd2e3b5d872a0761fb0ec10018019136d10692b532006c2a306e07800fe5194700c873306d931cec10694ba00b9646049881a8fe8199732932b1f92c2c4bf0be89fea5b1cec10720dca9480401003b29d41eca873904d4780060722b733569949cc6c1657310a07b721ce413f13ad2bea9dc86a04e2b02f23ff2763b22f502a771da812f0287b49cc01d0404118fb53008642305909c42c158a882d50820146d064ec7321904eac8989e804a71933f7654731b04ea42d5042012ec0190a1c6c13673e43a0ca9643904b9cfc8ba4e9403bc0098640042ea19201c764219075d908641e76421907dd908641642731b0402e5910100ca865072a39dac1ca8f76b072a1cc6410b943280729908641437))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x13f00f35a34f300594de8cb8e8003721d41ca8ec7b04517b56b078c8643190721950e413384ee46b0feda6804df41f004ed4ee0db9528055a584f50096522055a8a4ea096420805588010c808141591d970cac1ea8fc7b07fb0c82411b2a64ec3b04bf76ffa9a81b64ec3b041e400e60ea0e1243bca8d49c3c83ccbb25ae9ce8113a0d9632804047b0e20e30e50e60e70ea00ca863043af7239dac13b95220ed0ee2e70ef12927e137452f52f94e836e50a0153b53114d8cbdee7b1da81d9ec76a055c403659101161246012f12f9387b23ddac117fb1cc2411f6ebb1ec11652e9ce8101482e531cec14f90d943280767b1d281d9ec84a07fb1c42412fb005954f50c43b4ddce8d3e8be93d002af2bb3233d1a02bc2c02cc2d02d82e03a82e42ed3c42f32dcc86412b50f726c1251d2bd2c52cd2ac036e58c153aed9f76b043a4dcc4843a990b1c6c10f6b9dc64a058cb1c6c10b40e5003dcb814d52952b46a436ea12010dba64806136dce812fbbafc76a043b610a01edfba8a0405d29402ea19010dba86804d47c46eb9d876a053d4497219086414a4864c43b051e0ad0c9bfb710e412b5da8fc7b04aba197712c1b9ed86a06d9370ec1a64dc3b054a83ad90a01 0x15975745a926dfeca739049bfb2190e4103b28c8241864ca3b06e1f28ec157f0db8748047dbfea8a04bf805ec5a223d5a52c02e1ccc1edcb739061b2dd281579261c87ea3b04a38be61f2e8e815a6003721d20156395c874a057915f48d773faa2810cb876807b6e1ce4119d968cac1865a32b055e95ccae7ae190e41231228feba739040eba320904bb2192e8ec1b87ea3b0767ae1a81015c94d881ff5b756d57657002a1cc424137b29cc641eba7319056f56caa190c6414b2a765439055b14c032e9da01fea7319056bd5955b95a00a764219044dc4e44c2a190864147d56e5a95ac562262edcba09049d879d6b16b85873ba1b07aa1cc6410cb8748047e4013b335121c6e82c12f20cb8738047d801751a14a4177963ba1b043258ca010674fe53d53b1e900bd468c690bd8a80bdc694698be16853a8be42f32e590e410790660bd52b0a80a90eba8680514e152d4148d49168003b6e9415a10c4a84844bd1bcb8c6c159c4cbb6e9c64152d13232b06117a062013fd5e3b6990e4106652b00dca66046b037190a01367183acdd3b2990e415610f60e40b2dbfca6a076ffb1a812f4c64e73b04da80521d9eca6a07fb21ce410695a93f900c731504017e0e63e7) (cond (Nat.blt j 11) 0x1274fca710904067e2b1115c15f462b2b5ca64a040219d99d18acab59f17cb72b9dac156d95ca64a0590a9c6c1003897a80259090112966a0962108044a4400edc95059bd9b5890a999d42a59a59f93c25729d28136536936d36c27907c0198c03b661412f8d9eb76a07b6190e4100edca704c841853b58bc7ebadcc8241864b73b057982b579c3a8c2d9d82cd93ae695901a4d99d9328ec107400dc866049c03f721a0112c5f10e95e61bfec8fa7b05932dce81dcbfa7b0569c6a85e0036dd9010e8dbfea7a07193a8ec13640085fc6375f563a18e918c57ed7d0a5f12cc34036e00c8762040321d9015b507464c873a058d83f2e56010bd00dc76404800a8767057d57b8032e9cc137c5f35eccbda86a057a32ff69a81da8fe7b07f9d9524101863f07c63727e00a731304ddbe9cc824152b5e406a00cb8660773fa9e81eb8fa7b05788cc4f92d93a8ec10002a1ccc13f1070427310a04b3d8b835a20616242b95bd2ba00fdcb5042f4d005e0857f386762a31b0618a8c6c157f0dc86280436e18a014a22cc6272795a303b28c424134e5ac22a3d55a140c9402b0402d405bc5f75f9c9da86a057e56bffaa1ce415b15b703aa190e41620445b0b573cb86439044 0x652e98e81015cc4e93c13a8be93c4d90f0ad94ca73a05a1ef6f26575f860006e06406f1035714e82f8eba71090478858dd0050a26b706e6005e82f51e06dac1a6b64725d3ad7d028403d19019c0372e1c10fdc85804419e5dacd1bd43b6c8fe76a057c0b0fc842804037007536b2e22ee5f12e32e4ec863190405e00a02ed1b80dc942804400ecb8704cdce4db9091bed9eb84a0478001b95a4c9ea84a041bd79daa41d0984cb73a052f8eac033f53f5e32e60791b13c32e19201db8e76b04a67f4ba4614bb2456bd84ba73a046d832e10a011b85e1d9ea84a0400cba8480475beebaf76b04188caae139cec10083a267d37800df98e76eb9dac12432e992011dac86b0000cba8404cabb72e1e41ea8f76b0652e1ce816750c94328059b803259101630017e98c18cb2e79dac1b84c73b05d6362840dc864806e72192815261782ad005d85f0c3403aa194137a9908641ea84219059f98352836ff2a281cafe76a04014c57964a985c6e72a1281b9ca64a0568fb2bddac11cc8004722a15752763231cbfc5005c43fb2d601b5ca84a0460b50db86480436e10a01b86c73b055ec9c3b29c424127a0003fb284100fea75051bf2139cec1c86e73b0437210a01269574)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10a394ca63a0403f31206ae2f51e22f62f82f92fa0fc7673fd74ddc036e5841268239d9fca8a05b88036d950122423f0db542804476a6e86e92bb00eca7307f29cc6411647312fc2e64f60b60003b72c416adedcb54905bec032e1401112aea3adda811bb0b70ad72c2f70b84ad513c4206206c59bf109029c2a150a936173a4af227360228011dc1b4076bd9fea8a04ec5db1be45fc1e870a00cba958046c06b403ae9cc13f713a954a73b06569cca81353a8247106701a4910e54d8e007311b04251b17232ee732ba1b0539c50fcedcb71907e9cc864100b87130489ccd08025b2dce8194cb73a047e0198cc0cc46b800eb1fd6ed42c084b86a86805fc691cf068c3a1ac5badcc9bc406fa2e5eb73219051e8ab92f8b98c16c4656ae16d7303e636c182901e829436e93f16ac0740750cb9428041d4cb5c991ec7cccb06b80dcfba8a041c1bb12a01ceebf9da8101cd4df1cddb901965b29ce811680650b14ff082ec1a5c8419850672fc2c03712fa326096310804bebae18c64186ba73a04dc0db000737250ecb95805ae8ee8032615c133f3a1329ce8125cb0dcdaedc7470730ac86ca73a04bccbf8216b2405f15fd632a71b04bf5f747a3b72e9a411f2 0x100fa875055dcdfd3ed3e5ccb286c1642ca1b06d77192816ee23fb7282413af4e8218f8ecd68cf858acf8cf8a1c7282c10001d8c8417ab62822efa8731904a18cfad5328ec13fd6e8edcfa8b053ac3721da01873ca1b040642730b05098c4281873a10b0434e900db9ae0eae58f286c14e36bf6b3b5d864a0763a9da8101bd1be859c780599cc9ec5ccc5a0753b223224206d1dbee56816b34b6174b9fca8a050fca310905cd491e22ebdbec86a04043441bd1ee006f41611607ab72d1621fd1fefa76549046b5ab52c32e8c424129cc0997b6fddac12652e500db860047aed9328ec1fca321907b7f2a28173300ed86405936e8e810ed64280407ac7b7edca43905d97292c101985eb51f928404e64794e97681f71a832b2f36e56a1660ea96439057a1ea99d19c9a88047917928329cca01b9ca74a04cbdb84cb54a4cc4c94c982859bd9fcee1a8da9003aa1cc115bdb727fa2c14f556e0cc80bf19b93959bcddaa5b9cec11f700384766d36918dd0cbd38cdd407a20a906d3745bc4e2373017e59c05c65929cec16655fb3286ba3213722f732a2fe2ff12532632c2fb123121943a71b059dcec19cdaa59eda9d9f2a539cec1a86e73b043942ed99cce3a98c4241) (cond (Nat.blt j 15) 0x402e6154100b985704000033c10087545042ea5960100b965005d950864100742110402e1d40100b76530426150a010b9542805dad0cdd90c86417722b36dd060cd2d5df14a5cca765490559d4ad90e5060bd6e5cb1795f90183b0dca848052a5ed5ed8322d23e7e445f972e1cc64123c3bc77001ad9fe0f8cca4f916f4186176f3b73ba0a52fd48e5fd42d2f8250872d8c864184db63a0421be146a1f806a401b7cba710905edc36e9da01004adc986accb85e612e98e8132e3f732c0023f61771aa1a07bb7ba0003f29d414ad07f86db73a043b61960101bcd285ed436e1da011a2cb8710904fc4ff43e4fcb2e18c64102e5b1cec1fec731904facdb52912ae5b6dce8167401cfc18230a66f401fedd802b1cf400dcba8805fdd1e5d813b47993bc02e9d1815a8114f7a9d952414ef77407b73a4e43a70771f10790fb3a9fedc989056881fc07fd7ff06506026737f0dca76805dc5cdd380dfdbed3c8e9062642093751558c8f92458e1736f093f9459501be5bb6d761d281ed873190407b73a20b857c3a4194813f872096f6293c503b84599cb5ac3eb634007a41c43cc390e84912063357b3eb3eafa87109049388a001e023d4ecdcea76a04853b0b437e 0x100000003c1000001f04000017c1000007f04000023c100000af0400002fc100000df04261d8a01098763804261d92010987658040261d9010ba8768042e61da010c98768043661da01007654104000013c1098740804261d0601098742804261d0e010098744059661d281))))

theorem ok : empty (outer blk 16 700 17 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 16 700 17 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2221, v3294]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1435]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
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
