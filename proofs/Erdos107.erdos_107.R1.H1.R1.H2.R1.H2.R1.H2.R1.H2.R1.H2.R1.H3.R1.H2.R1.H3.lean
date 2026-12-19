import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,true)],[(893,false),(564,false)],[(893,false)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1a6b874a043b699601fb8730907b6bee2c1000372e84120383fb6ea241202f83b6d9601b6d874a0400ecba98042e43fb2e601bac875a042a828c02e9940107f0ecb6580425508601cbd876a04a482e990a014b72990e410eca65804000cba94042b2e721d6810b96428042e550a017642109041cc2d5086010eca958041f42802865cea02c10b97328072e7b5ec1cb9d87b043fb2d601fd8730907b2bf62c1000361d881d765439075d884241765d83b041f42550c201d8321090418c19819c1a32ea0c24107b06896a832a041e01a42e5886010750018c3b6a560106efeda809043fb72e0100b28d00b870304e0cb874804f02ebfb62810feda980403fb6d81dbfba9a04036ea40103fb5cc241fedb709072bb5da810edba98043fb2a60100dba8707b2ff62c1db873090432e1da010082cc34e4137567de06106001d950c2410074301042550ca010b54328076a1cc24195a874a042ea1d20196a874a0402ea54810cba958043aea5601baedc8a042590ca01dc87309040190c0c1bac876a065721d281b5c874a042e98ca010edc958043b72d601dcba809058c6a02c1963a80b042e58c6010c9631806e721da81c9d876a043b2e5601ed87309072ebb62c1 0x1064032a75dac1dca962907f5d95241765d31b05d974cac112800fd87507fb4c42415baebf62c15916135c00edca58041c43fb72a0100cba9207fb61ce41cba8739045804f8259086011601620fba9580458803721d41c87dc3b07f721ce41dc765490770c84241ebfdcaa06a5b0cac10feb958043d6e7b61a81b9ec76a047fed320907f4c84241c87ed3b07b1ff4ec1bafec8a040c86d32b061934cac1a5c864a040008730304021cc1411250ca87480596a1d28112612b0bc444b00321ccc10edc858040372a141b9edc8a0449a17259281383ae596010feba98043d8032ea4010f900cb985071d950e41cb87309043b71da010eb874807f71cc241ebfdc8a040a9c876a043b72a601343fb716010fedc9804712800eda85042e42e83ee996010bc0f800db985043f2ea6010e3cbfed8a042cc0120c5d874a0432590a010c54218041d400b606f0edcb980432e59601062cbed76a0450e30e60e70dba958043edd0fa0edb95806e761da81002f018edd950e4106cb7421090432d90a015432e9960128036a1c0107000eda7504f0cccadb76a041f80dba643906992dcec1a6db74a0429fb6dcc241003b61d201cad876a07fb60c2410ca64280699360ec1) (cond (Nat.blt j 3) 0x44cc8c46807ec6f86f44adc0cb6218047f44e7fb6a0e41321a80b045cc02e594011b7173f83210906db68ca81edaf83b04000d8737046c0612200fedc40469827818018c6f001f21f00b41f31f41fa06d2290751b006f06e1b1071070073076078cbafd8b041e761ff8ec1079002bc03b661412c21ec1ef1f00692251ac2231ad2210186ea1f6cec11bd0605418456ca78b0633000e700c87350720c8424128294d3c3911515597486e99765b32b06a12ccac1586c003b6a50195ca84a05765a0ed9658047c3276dda81683258860196db72a04012e00dc8730403b7210100036a1dc107800dca870403729dc1c87db3b042836cc84241a86b32b04fdba87390772a1ce41eda873906a1edcec1a87b32b0468c036ea48100ca86404490261c86011780ca621807fb6dce41fedb309069b6dca81721b30b0400a31a91a706b0ba9518046a46a86ac1ac02594481442d45a85bf72ea0e4100ed8750458d92a0ca81ed765490458b176992815b2eb5dac1cb9d76b043f2a56010ba6218043f2e560100fca85072ffb6a81c87fe3b0769b8cac1fe321090405c6b8a12500ca9520403b2a141065fec873907b4c842411260fec9580419ad7259281c9ed86a06d7219281 (cond (Nat.blt j 4) 0x10fe0feca88046cc3fa9da013372e9ce41135184f69d34cac10a30a695ba74a0428c9b04c61974cac1cb9d86b04017aca7ed3b069d3b4ec10fec858061729d2810124d4544cc00ec874804ab0ab4abc325486011c2c09ac03fb6d012341a31021272a33df444bc00fcb7680448c81c02b106923dd87ed3b041d44ac013c20795ba84a0656e8ca8195b874a04800cb871045983b2dda01071006d0a0032ea12010cba76806a134cac1160161ba7ed3b06e9ff4ec1c9eba8a07b3eea2810fd00f297603f06a03c432e546010e61c2ac3f5875912312412613b68199bc9ea86a061ae8ca81cbfea8a076a1952410cb86580407ee5b4cac17c4cc02791f7277223144cea574cac1c96d32b07b3f6a6812401051872000b800a9857047fc2e072731f12711fd584b403f60d41ec8fd3b07b27f62c196c832a043b25960103b2ff6ac1cb9ed8b043945c4d0750e7c9ea76a046c9ed76a043ac3b03b848ea1fb4ec1ea7fd3b043faa16010003b5cd41fed7409042f21975d2c1a86d32b042ea1960102a5b4cac196ba32a043db2ebb4ec1003f5085cc2c1521730b05885cc2c11a50a54218046bc4e82610860109652180426188601548a08a48ac8b0b00da87306a761da81 0x116000da87504ce402a1ccc100a873506a1f60ec1a87da3b045b6a1f70ec100edba504036e1dc1da76549044c04c44cb6a0c8641da32109045ec7eb6dd952412b32be131132133765c32b048dc2b48b01f87c090ecba88042f02f432ea1a0100cba82042f36e9d02410e51ba1fb1fc0ec8658061b2cca81ecbfd3b041e428c284290006c1b61f70f61f800fdc350403b261410ee0640600e9621804d0b9521804b228b9ca76a05807bca7fd3b0461f31ef1ed105b81b7aff2a2810ba0eb865804022c1e8a95c32b04c84006d00feca60450fea84804032f0670e41a9001fc286a130cac1b87fd3b06e1fb4ec100dca82047067dcb9549041a1000a7425050da72109045921ee8ca8187ca32a043a9226e003b72e201228b84c32b06e1b0cac1b95c32b0657ae1281e9fb86a043fa54a01006c6e5b0cac11c2fc7cc88038182fb264688dca7409043b29da01007903ee596012a1b9fec8a046ae5b28ca811edecafd3b044aee7b2a281031d34cac106b0b10eba848041842c47e61971d2c13c3b721a0117f14bb832781a30b11e61250f5b5ca84a04b909ac1dc1e02800b9ca86a046884886845fc007f0a01f000cb952041c058c3cc59401712760e127c4c03fb6901))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x7b61cc641642730b05951cc6c1427310a05b09541080432994a01641730b069b21d28192a641a0432484201c9d652a07b5950e4100eda65072ffb5a8106d0cb652804036e9941db654390402f10fed86804e9f61950e412e127ae9cc64128022a2283a622d001fc5a42bc32ea16011be0a03b8482853da84309045cc29d951cc2c107809865080426194a01165098540805341949cc6c1a85d74b054da842190425484201742d31b04189395c842a048b1323f5058961605c9a95006dc32e552010cb9508045883e802dd94c13aa009650204894edc8e87e06b81c0ea36a1cc6410701bfda873290595c84281657310a0769d946413a0065da87219044cc1508420100987240402e9ccc1642731b042608420109864280471ea072304c76a190e4130d12e096430804e237247e727fb628196c874a043f25960100da87a7b6cc42413611b3742b31b047ac6d06d65b6dd2812ad0160680cba828041804b6a1b5d2c1a82d31b076dd08641ed74219048ab23fb5e81cbfed7a043f21960186cb74a04000321030400c84141743210905d4c842417632109075cc84241096532804261cca01654732b0426150a0133913c00dba8004036ea0810ba8768046aff6a1ce41 (cond (Nat.blt j 7) 0x1654db3b04b991b0bbc491976dd28112402ea1cc641fda731904dc83f6996013ba6c03352783e406b3704730a92233b907b144d11981fc60e43e90e13ebfb87319069cee06c1449004e01a4db51c91c0ed943323e1bad876a0429518823e53b7070641d02f43800a6d874a04f80f5976c036dcc81245b87321905ccae06c12bfb6e064100d129501cdb78021c40c1a63d81b07fb60424102e1cc4241731b80b0436e1d201fedb8090400073215043803fc2f4036f5cecd90660076321043f418518d0e419c2b4fd830aa0a80720a0caed86a040d87310904021cc541fed7319061cf6c6c14280ca632804942800edb850403b6dd41fedb1090436e1da01871b10b05d0ac42c1642710b04dece840378dba631904dfd098c428100cec1c002a1d8813264291b936f400369cc8120ce83b61da010fed848041a4cf0fbf61cc8641d84321904ff0ca0942100eba85041d019fae1cc64106e0700033ec369ed732190490e114ff4a07138f45d181b9c69b00fb4894036e5941ed8732904e1a569cca8192a731a04fe01b15701a56697640ba73219041e801d0c8410b93f50770c954280425508201009542404ce003259501c9d875a072769968106323200db737053429 0x43a400d2ac4803fb5da010fb0f21b2003b0db84843e46c4dc13b43f0dc85844f82e994a013ecda6543904cf43fb69a0100372ea60146a4200cba928053b8ead1d0fe52f909ccc84f819f721cc64132c3af333dc87329061f2e8e810074311050c9cc6c1632731b043dc298cac694261506011670642108046c401d08441dc872190458058cc3f11ccf85cc4bc4a0498ef538938256a1ca814250bf0964208052ec3a03cc4bcc0f24210ed0074101044afb61c424192a871a043d43d83dc3e43e03e85943f03ec03ec0fd3f04a522b4a822d3ee112eb6e550e411a10ff0543108048c45980712d12f83ef6e190e412720019818c029d0c4100ba73104ba002e90c412f10d2bd6da85439043e404b02fe1528cbf4036e9dc11a413e16126a134160064310804da8e832dfb4ec11a516400c881e7fb6d0e41340372dc41a86db4b044d432a1960195cb74a06196dd2c11334b4c9db86a04ef8000c8764040321d1010e90794d02b707c2e12e907e1710ab067163232121123192888b12b43ecae4bbf72e1ce414af06347400cb86604bdbfb6cc6413e412b00b7647044acaf8edc00096541051e429c2a128d0d83b460b00ea0e80e006200ed864042c43b594a01377)) (cond (Nat.blt j 9) 0x14ff16f012a12a50e14f4ea01992a85c85cc6ec7fee7fb62815620ab0feda78047fcadd590fa03a36e7b62c12f7479141982a85c45c8ff48d87d369d08641086815c47954b86e029cfd878129c7894f87b48e40095d15cd4f50e001eb23a1342e61f644ba0fc8fe0fd40231172da73219076dcc864107f0fed74804029d0d4100b7435075d950a41525d743219047a559c2610ca01d764219047b08ba8ed7b04647c23c2f61fc864a73b076a10c64196cb74a042590c60100fa875691e71000ba8738055814a90940dcba87904700ba8640538c0dcb9649065ae9d2814bacbaed7b0401bd4bf0fba868043fb29a01bafed7a072a3b5ec12aa2a13ba0031f300d8732044ccec00008743604195f452a8cfc4b0eb85854944e47c4ec03c86bcec92d81c078fb61c864114ae6e575d2c1edb8739043fb6e60100337a4f63b3a96d74b04ec12d8eb4052a42652b96a872a04e95a0ba6508054b92cc258842011741a23a90c5210807b60c42413aa62a831a04eaf17698a81eda64390403254b965d874a072f61d281cbad87b054cd0d53f93fcd0fed658043fb2d201434ecba81907b2ea02410faed63219042e86e42e9cca010c9632805cc6a02c10c542080658ea06c1 (cond (Nat.blt j 10) 0x42e54ca0101e43e4bb3fe43d3ff5fa1f14f652762357a57b5280dba658055a55cd5d15d455345a35a50b9540804ae1951c42c159cca1c6c11af1b1015e43e372ea06416235765380cb6438046d1d90c86411bb0087313046e57b5d950c641f765439044cbeda9a04b52a0edb948054b40533edaf76b0478c03698c81732a81b043d18caa06c12a80cb6328047c47e06f1cea04281b63d81b0468000eda768054e06732d81b041c85f652e9ce81008310304250c42010039c5d83a404ee1b64231b81e51a127d5b95e327e23b5691e81e74e357606900b9654048b139371d0864120a816e48cca891f47b08a09f48f869c8fc1f83b29971d2c10ec0edca6805098c953d0cb196e9d2815331f600dcb67072fb69a81554d56ecfda6a0405b44af4b000cba85057ad4a2e171d2c100edcb6043b6e16015a200dba67047bd24ea5394ac107f07e838071f243dbaed86a0403fb2d014b00038f6e1cc641fdc7319056bd2cd2b52d401f40ba0eb652804bc2eb721a81baec86a04846d4a91baff71a811003eb00dca67042eb71950e411631ef2250ec65280772190e4100ec86404000dcba504ff8fff2eb722c15a80ad4fb1e90b3163fd87319054c54886cb7298c641 0x15bf1be0b2bafdc8a0428b21b5d2c1432710b042a01a194a1c6c1004b32e75d6c1528626198f729b5d2c162d00019509c12459968175f90a7102cde77699086416ac0ba643804067d6a763a07a5548948c02e9950100ba644043b2e520107b00ba940041c41801c1f01aa96dceba8c87b0402ea1cc1ba8fd7b044caea371ec1443eea520157a53f060673eb8fd7b06ea31dac107062e06f654b73b04ddbaff5da81b86c73b0403ad950194a863a041bd2064063015ae56a1ce815e30716a2595f0766a67462706864a873a06a7219681c8ed76a04a53e0bf0fba648055b6ebb5da81001dc010c84c1098643805ac8642190590a1c6c126e3addc87109048d4063e5685fb6dc56ab9ed76a05133828189c654c73b04751300943240652a1ce81b94c73b043aea52010feb948053dc02fb5d959a714f404a04a10b7179dc73219045e4aa35d948641dc6521906e7f5da814ea0fb954806e72996816246260eca94807b3f5da8194a872a043b194e01094210805376542190771908641095320804bb03b190e0176432090589552a1ce81654873b06d531cec1854c73b042e950a01b9c865a043ad50a01baec65a0723f5da81523ebfc85a0400b9653804189d94c8641)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10694ce9c91273f42a206515ac818bb3ea168154ca73a043b150a01007db2faa168154ba73a0432d50a01003f950ed5c71f2cb4ed3b053d656e9ce8116900cb940043254ca010fec94804cc93d006a40a894ba62a04590032e9cc149aa95dca621905d2cdb804ed5a36234611661244656ad12a0f528b3044e8403b25520195ca73a04022343f2c2d000edcb48050c18dee171cec100ba856051297f10e84fc3f5a9848ea571cec10ed546210a058982d084201da8621904c00b432406d3218a81438b4ca73a042a7b2bf5ec1433002f42c42f82fdb8b2bf5da810c39038c2c82d02d96e860eca85804fc0a2403af0eb23da54c73b06e72a16815aaca8d76b04000eba84043aea16010eb8548061529cec100032ea0c11326fc1346b6235175060006542304d988840259088166d66e2ed0ba942804cc461a3068cba8719045e41a43b72da015e2125b65c74b041a493e000eb864055136016e01bc1fd8c44b846b86e2703b57882d97dc3f97902eb71cc4241864c73b0400e8c743219045b83b71d201b86c74b04035d514100d764506d975d2c100fdc7504b5ed6e6141a96d4498183b23f5ec10eb6538044a42d4298708ec8e9d6ec600fdc73f806d002e994e01 0x17226fa18dfde90fc4480fc0ffc8e08a1e9dde407a27673613e633e3fe3aa23700680273776636066a33d6ff01bfc03729941cadb86a0599c8b1e888b5e90fe888c00621bba74321906dd0c86412603b200d43230458d0cb6c6c17c18458c32e9d2010f43f53a765b17b3ee6e43b23b11b53f725de5deee1b5d2c115a89baccdcf96e9b5d2c163f0f3db6420905bd818cf89dd46a5ddc5e9de43edded4ff6e1c42410fb0002ea1c41232e3f5ec126c53b7732c000edb3504dacdb0036dcc01325732b10b0403594d011711a002ea35d2c1dba87190432a10e01480ecbfd7b04595972dd28168017a098730804261cc60143023f760007321107f5cc864100d7323056d17ad8a3fb4c86416b41fd00fda75047fc2a10c156543219045e82d088449426150e010b954380402550d011230b53b613c3f737353f22b3b83c6bc6c06141f772a1c6412d0ca1c6c10ba843804067f10022a6a01ac0cb653804e8059c2e84e0a0b901b804c4765ca74a071975d2c106e00dcb65041c1b832a35d2c165ba84a0401bb12d0b31600c4c42c800ae26b13f0b2130da87109042c007340065435058f5bc04c59529cec113b63e52d0985328043f8292a3f5da81a8ed76a0571b75b4) (cond (Nat.blt j 14) 0x11d0e8fb91c805627ab13600eca8404032a1c4176a37127f0ec8548053802ccac82b6172dce8103b2bddac143346b4764bd1f80b0425376bafd76a044b0a85ca73a04fa5fb8a4635b0da85219043b214a0101fb0cb42a12e07cdfa1080b95fa8390dc5cf861241b13e6098620805fab6e988241150f96a84c83c92e253298a811ea1e900e4204b53f50a73fc3f06af0e01ef73a1ad19fa0b85f98db6a36dda813e17e6ba8d76b050e96984b83d10fe57298a810fbdba621904007c5b70f10f295cb73a043f8a81dd9cdc07ee6e96ea73314684c89b090f8fe52b8fd4fa4df9cf9dd40610e10e8ed9d34977407f4c02a58cc173c7344ac2736692723b93f63e10ed865805f81ef51b9efccd000096531040254c9014384d0cd0d4ec5c9447bb2fc7b91ab1e100ca654046a432950a011b91ba00a0711b515290acc6a06b99fc69c89c699dec6e003b1950176b1b80b572c54cb73a076dcc42410122f84402e1d90153f76700b8733048d5c9ff6dcc641ecfdb8a04006efd7310904dfd1e91ec258c420109863280494377601dc8483a6db8631905ea8036ea141006c2e1950e412e9ecbf76b045066474432fd7421904237c4203e83f16fb3f31606283f27a5002739 (cond (Nat.blt j 15) 0x56a832e54a017b90096522058dd9b99bdce44d007fe060cd7ac2e5942010b96528053e13a82d484201b5c872a06d72a0a8176b52a73501ccc6a19805dd9897b98062bd5e018240b96438050e48d4a9d3c05814dd5261ce813270543208065b29ce81632710b042e58ca010019c02a191c1a65d74b047b92fcc982f93ccc9d9690ca817294f3636061d58e0e17e5b3771335b96c74b072ebf5ec17a8575dcba4390656e10a8195ba42a0772e10e41dca421907a7f2e28196eca4a043fa59601025729d28196ca74a04186f0ec9508052e08231101835094d45e965fb4af1bf5fc2f74e43ab0619c006e1996a19281001830c9dba6a050ae996c42c1003907e071818612f10e201d975d2c1765db4b04bc0bb803b6d1414ba060f418294bb64ca73a05e814a83b190a011bdecfba6a0404f80e84f20e500ed82ea552010bf7af7650cba94805bc1cf99dc294b9c182c060d89843ea9d950e417717357e82612345be7370fb0626334f5feda87905a0096526051f4c9d5103e0cfd0d12b4036a19413f04eb4ec5206796ed4aa0eca86804eb8076f77f2a82a9185819dc032a1cc1ca8db7b041cd39c2e8ae42d07e05e01981953fc3e7721886411fb94a862a047e40088 0x569969538cee95e9bc17842b0032591013b10ac0c94328041d8d810a832e50a010ac429871a047980061f0dc6e571d2c10af7e806488af1680ed15fc0060ddb9c18af0d5f92f0ecc9e55cc18ecb5ca64a0429018f7015f402a191415a7006543105598ec95a10fc18dec81f1700c94eb0ac5694046d0ca864805d98032a18813bc0fec868041c16c41f0694e880350c9c11a5fed421904a060b01d0bd1af0bd418a418bfce990e61ca810780ba9438065bb5d281382a403fb250100e8818e863553a00a843504e94a43206fda831090594a0c6c1018cc182206198eaceb9c63c00ea86405f0607b22a60ae37e37c060e018eca64ed3b0405a4549872a0401cc84c153f01ff5885ab588818752cc03257b52c100c9650043fb1960111aaf25bb4ec1d763219041a405623aa5908641649873a04536f062d7213b4ec1621526372b5c842a054990c68168036aa9432190727f5d281c6ed74a06d7250e81b5c642a042d4c82014c8948985d8073e5818aa2bc019e0dcdfa1884bd65ae9ce813715b37300df8c32590e013b42672b9172557019819dfaa3f5ec107036000feba7072ffa9a8133c0feb65805fa418abb64ed3b0404fb56a151919bfb2e9ce417be5f7368))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x10a21300a3065fc206c32f7b11fb53f0659000638c4e04b8d8418e613d13713c0658c197753e1e8062f405e87a6060c5ef1efea1ed0ec15304e30658407390f622062d5e663552ffeca7390418f826b66c6e20668c072d733fd865490418251fd1b962a4615e3060b14b1ff418a300193d0c7f06e15c98a72175d2c14205e1630060a9b911f54a97b17e13843adcf9cd43a018a56be42f67106285fec000fd9750403fb5cc1ed8fd7b043f6596010614796f300cba860478d04bb0707b56373fc06198bb853721ba3f91bb0ca6438047a47d819341e552f1e6cb7db3b057b418ad4ba0b87f1c9eda6a0403f64735fe0e91f2732db1b043a47c8a064c01932dba84390479b6e19524165ca84a05de032a10a012f707e7eadb842190727ae1a81c6eb84a04186f0c64328041fc01b85231b91ba004a5bb9f57f6ef3eb4685f31e70641e8065356dd6e1d4abb86ed4b04193900a843304fb43f3293b4ec107d0648d6876ea1924115b8f25bb52c1ebafd7b056db27fae28101bd5ef25b2e928195ca42a076e90864102dd9086413bf2a5134063e032e9920195ca64a053c8af5ed418f76b81330098500f96be56f098653804e3ba24700edcb205bb8fa4f999dc192862a (cond (Nat.blt j 18) 0x75d90c641530150c2e7b29a81060bc18b33b0ebfca6a06d931cec1240065aa9931cec13ac00c731306e7b71e81fdc31090418ac062a8037f062ac2c8db592e9ce810eb64280400e1731422baedc7a040063d5b890f91f372a10e41760001936066ec1878264063986c418252726a9669677a8cb76a054c11cea32dd28146795a864a043b254e0195a843a04a37000c8645049b50d019b817e64cb73a04000ca985040372a0016bb00dc87704fcc19181a27670b85f84644c19b363163056e0a7f76421905190ca95d58906e40299514166a13557823d43b37443c136065f418651b9772774144064a418f07392371af5fa84cb73a05cf83b210a0101dccc0018ac0acb84c73b0461a92b5b9ca64a05a904c42e50ca0113294ca73a044c03b250a0126a0a5003b2992010eca84805b8cac17b8186b0eb8428059fc0062e019b37fe95ba64a04000986400402a590c16285fd0a24f000d7423047990cc19c2a418320e416273f5e8065a9d853a44dd8a4a9d0d1af0890187a063d84ac49da8018b3063fc4b40329914112e130013b828dfa05b0b00edc9605cf9ecc21342a42489d8f18d001c18f2499a003fb2d41feba8790432216310658489089554222a1 0x1327330328014882d90ca010b2b6ec84a042ea10a01dc84219040eb9fd8b044e0196752b01498fb0fb4197f00fba94052a5e8c7d806e53fd008654505888c4f94706b9065a6a7b5da814f76ff1ea3af4a60a74291eb165a84c73b0440ab0ea8658043faa56011b600fa0dc8caaa1b1cec17a2065a419252a30649c7a2e7aa12813220b713da94c73b04de400858daf01a3e0075f8c764219053b8fcc021908c16ad064f4dd8bbcbf72a1086416f31be3a34f747c06589eecff41a729908641a96c73b0418fe3b13f24611e01bd1bf0019bc0e96428055c802e5d901693980150c801068d0010c80810746eb00cb965055513060d43ae54a01066986b0d4e406088900fdc8505dce19710ac1865c32b07f7108241fdc320905d97712c1b64dc3b04ec81a006018ed098710804186fdca710904ac5b806ac029cc5415800688d695a642a0418e03a63a7cba643905af003ee99013e50fb6428057003fdf46044e8c0063f018e5780063e2e7b21a8147800cfd2b0d81194d8e57b5d281364e9fd76a04ed03fa54e011418bf0feb858043dee3b5d2816256e10e810042aa0eea31d2c13767018b20042a9062dcac4032d2a60c18b6003aea1a014ad065bcf31d9770ec1)) (cond (Nat.blt j 20) 0x5ea0aa07ddce17e5599cddce5cf04acac8032a1d4100c987005500fedc004719add68d5c01aaa00feca40419b900eba920419b9cbfea9a0403fb2c4152701ae9dc55a419745e601e98446c0cd8c03f71d0131dbd3d818fd065066f8016a16b4d5ec306a884066cc2dc19af1234f5064601ab523806299594197c0629007ca169495e9ed003f2e94106a815dc03fb2d81066c02d003ae6141066ac3fd3c6a571d2c14f10ba9528041b43fa996012290691ee56006584bc0cf2e1bb4ec11e300ba866041a2b00cdcbcdd91bcdbf418f206598ef999819b3065bdca01a30066a42b5cd01972061f0187a03fb2a1e4118cd4bc5aadd89beddb818f0065901931664066c5dfdc9819a70658dcc8186f06594187a0ba4f3061e16067883541a2e0ac7ee079065abf70c86412237eb07b001aa7b96d74b055d940668baff6a681004e41938ca8fd7b04fb7b27f5ec106194394032ea1c106198032e9dc14eacb74219041a6b601896289065f02c2a1b1d2c1a86dc4b052f4031d08c1fdc421904193aebfdc7a07a7f7228196eb74a048b803041401b9ca964390418bc065f400b37f5066a42d53c9494cc94900061d819391e9065b43852cea5b1d2c1065e8c982522 (cond (Nat.blt j 21) 0x177227c0096532041a7406bfddd13fc1a3911de1ee80150c9813ab2a36f4063f81abb3fb6bf5ec15306f0013ac83a9066b9bfdaeded81afd0c193a063f01a3706ae41a3306a88a94d6b86246e038cf5bb01a3e06aa16cb9da7b041b2106c900066d81a2606cb41ab706cac206a81ad98b15ed3068881b2006a901aa906aac0065d81b2806c898d019bb62b5ec6b576f7615ee777279575b5c862a043066fd2cc19e00639a18b4c6c1066b40565066ec197f06698197e06a8001ab513fc2067c819bc068c019ac066a800c1a2b00ecb92041a2e06c986a801c193006a9418f2068b41af70ae00fd762041aae06ab41a7706be42c3fb6a0641068c9485ab01b20973a81b0590aa06c16e1520062c94857d1488325cca01069e49d81b41a7a5f515af4700192d1a3066841a2e06bfc1a3c06aa48069c802e591016a757e4641630a70aa103069f01a75067cd7f52a49c25aa1ce814252702731e82724a3001a787ea1eb3f5002d50820106afc9b1af5aa5a99adc9c36a58c641012801af4578065e52a9d8cdd09943a50c019b1069d11d08c81a65c64ed3b06ebfb1a81001ae3234266573067f6e769da81429065d8dc51f018aa065e1f903900062fde84ab803661c01 0x100000003c1000001f04000017c1000007f04000023c100000af04000033c1098762804261d8e01098764804261d96010098762040261d9010a98768042e61da010c98768043661da010e987680401d95041000004f04261d0201098741804261d0a010987438040261d101659874a04000027c100d7631042ea5da0100875450401d509c1007543704035d0c410098656042ea596017b65a72ee0098540041901afe067e5bd402a1d081067e41afe06bf02ea542010740ba9538041afd06bf81a3906bfc19bf)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v893 : CC8.value h 893 = h 3 7 13 := CC8.value_turn h 3 7 13
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v564, v893]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v893]
      cases h 3 7 13 <;> decide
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
