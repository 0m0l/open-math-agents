import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,false)],[(855,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42b6e5b506c1354a584281001b0029840c187ed96a05b4520714d456597686c16cb06fdcba41907fb6e924106b06000da41005e0a5085310806e57506c10a285cb93a0432e54a01b93d41b054a4c4281020ae906810b4eda41090419914d255400029440c1dcba10907fb684241432ba1b05d4ee86c1432da1b04014c4081c65d43b060b194681a96510904019440c14403b65d015dd76d0e81215feda409042932e7692c15832e59601edbfa4b06e5b692c10edb988040318c6902c1241c325b50ec10149d90681076876ba4b06506902c1200740372584182c961a07ea584241961a40b07b7ea5e81dcba409043b5d4a0107075d943a07e90c8241ed9fa4b04000dba6304037298c1b7da64a05d6e9928175ca64a043b6dd6010edc75807fb6e8241c7da64a05d06e82c182c741a04000da64207b590424100eda65040fed964904a00cb9740772e5924182b961a043b2e0a01cbed97a072dfb5ac1972d61b07fb58424101075ba63a051da6310904032e90c1729631a06a5b50ec1fed430907f50c8241cbaed4b07b2bf52c10fecb78040759643a05d4a506c1d6432090432dd4a01cbad64b05d6e90e8103b6990241da64109043b6a6201829641a076a590241 (cond (Nat.blt j 2) 0x10b87528041a772e1da4100b87630432e14a011b6a58424113d0be0b285ba63a04e1b6a58c641da63209042902ac5b04f46003b81d4a0b71661b72dd46411631620ada63d41b042a8285d6e58e811681390ecb98804016d1c81370b9610806a5b506c107c164284dcb165332d750ec1162005ae16e90e8116800b7522042bc032e5d810063101044bc2e58c20113a13b13c00ed645044c43fb2e20112e0ecb528044ee0ad4c681b5ca43a040164cbda98a072f6a5e8100da97207fb695241feda6490432e1d60100dca53043c02fc21d48201008752404321d4a010e87528044cc21c8420100c876307236a5e8187edc6a05d6ea4e8175b943a043fc3b7206010edc828043b72160100ca812060b29468100cb822060b19068182ca61a0402a0844100c76470403719141feda219040371d04107107651080421d44201009751305e181b03fc029040c106c0b106f07ced7fa4b041c21f2e5a810ad965b43b041dc19c00aa7772e90a4100dba4305c632a40b06596906c100da4200403b6914107600d432507fb504241b95d43b072eb50ec1b75d43b060ae8c6810edb72807fb68c641201ac2e58ca01cb9da3b0658e906c172b931a041d8c4201931a40b040 0x4021cc9010a807f1210a50a7c87ed6b048808840236b8da97a0560b41e4432a10b0725b692c100fa945045fc683b7ea62811a00ed875804c87db96a07b6fea6c1b92da1b0586616e50e81962da1b04694036e50c112b75cb92a046e41931fb65a81ecfa98a043fb1d6010002e591412258ae86c11a185c962a045f83ce1f6d0e810ec071002ce1ee90e8100cb852041b83bc3a40fedb949045e4707b0af0069c7a44804ec02a500c11a4962a40b045ddcca502c11c7e02d82e84842eee1f69ac17c3b6e160185b962a041eee5b50ec10fa759632a040068069eda964907f6a592411b2546d06d43b6e0a0100dcb8704e0700b8732804a146f86fc7843fb262011b25bb52c1b5c962a04007ac87d43b0470fecb58043b21d601ecfda8a0401b7cbeda8a04ba87d43b0400a485cb82a043f2e0a011a5cbafd4b0451b02c7b87d43b04c34006900cb98407b2ff6ac11ad07ded43209043925d750ec11a8b92d41b060a58c68185cb92a041803fb2160187ba63a0723b65e810c8732804075b961a05d6e98a81172a62d41b05a0b81a0001a4036a58c100da965076a594e41da9410904036a5141a96d64b060a594681852941b045f1d4e506c1da4320904021d4981)) (cond (Nat.blt j 4) 0x5cca586c10ba9438044d4036a50c1135da9f64b04025d04c1ed9f64b044dcad02e84a049c50ecb758049f72df592c182b741a0400fb27b1212aa0b76459db00acc5c832dd0e011c02a580c1961a60b050ca982c1732960b04aa82bcaa15752961b0520372e98241feda609061ee9928123a0c87438045e321f69ac10002a591c1dcba64906990c8241a943209049e61da50ec1dca964906a59042410eca988043cc1d4842010852108042d48420100853240402d4c901402e98420100a8617045bb72e88641204e61dae8ac12842211b426317a1b507c962a41b047c81f4227406017d07f0bc0a00fa0a117a0a2003a43a82902888d42e048c8dc5f81fc999b007d9865d0a30ec0ed0f11250740cb8508041d190e1859610a042dc4802f45eda128002d4912d0f12330e50a00e80e9da94209043f48c0a0ed876942b043f4d0a10762108045dc2936a58864123d28806523f0a62400062100040188408106e340372e1411250e90bd0780e00e1da96209048a1cca506c10e4079141f48d88dea5bf52c10de23807f87ca43a04007707c078079032fb66281cbea98a0660b506c1a96ed4b045a000ff1e00c7643804c9d90681142c01ac2d07f02e43b5c743b2e1601 (cond (Nat.blt j 5) 0x4dd0029900c13350020f578db80975a64b04cc900afedaf64b06a5fd92c12c19036e5d601cb9d64b0459040e80e6cb7da6b0432dd0601002f83810832960b0520cb8328045fae3690e8101906658b0e1025ee99281b97da4b0452e5001941bc36990e0175a643a042ebfb6e9a4106aedafe6b06e369d681741a60b06506982c12bd171fe6410905ab97d64b060ae50681cb9e64b04c002e0ce7a9904241fa641090436590e010b964380725f69ac1ed9fa6b072e7a9ac10c97438043b65d6010cb975806e5f69ac12ad2e8edbfa6b05906e82c197db64a0401b82f13c9d11275a97410904a901d87e32df692c1073005fc036a5d41324da74109060a5d068134bfbfb590641fd64109042e990e010ca6438072ebb5ac1ecafd6b046e001641bc1a0dcb97690402e1d5010b97438042e14ca01a97d64b0616590e812f1002ea5ca010ba9738042ea5d2010ba97580402ea5c010097531065d0c8241dc97539065d4c82410075436042e9d0e01005432104029d504106500a964304ba8b80019040c12e1f64320904b8a5d7592c1202806905a3fb6a5a4116a1660b874380476321f592c1a87d64b0470680fd1202402d509010fdcb5d64b043e801a2345910ca586c1 0x11f11fc965da4b04dc802211f91e93722e7c8db97a047d499400c975280463770076424046e4dd469c5dc5e442713a11bf1e01e133f1e23611e30c02e5d9410ab1ef36f1f036d2e21f116b261003841fcda878c7947ec01f12a223f1f21692e000de8cb4bc8cb8f861da906c1876a42b04da87dc7f8bdc6842f85e42f4ec0ec47e0ddb25b506c1170527610a04c9d84281527631a04321482010c9732804018c40c12f985c963a065ce906c13250075313040fda976905b3e223b0ba508e889d5537641a048f82e9cca01829531a0443b02252e8529cf506c1829731a0401bc95ba43a046888a4a8b6a5c8641142f25ee90e812fc859732a04025d488113a33801228cdcb1393a585b972a049ac6d85f48800270172228374008f82d772e4864137400ba92604726d2313b1da97629076a5d924122722e327640a04584cbc8ac7802e5cca01161131a97d43b04decdf05a459cdf86905a0794026c36f17122c13582ba61a044f45975a43b076a5d4e41cba430904e941ec00b975280402e5d4810ec4f72dd9241feda61904c8ce804944d86b003a00b800641050661d84241432761b054c9d86c10af0b000a9747043e41f48f47f41ccdebfb69da41401c0306f325))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x13ba32b26027b2bf2e5006bc1b01b47d87dceb4018c8441987621904a3b43b500a64130402a504c13a73f1061326410a05ca50428127f3a3879632a043a1c8201334433876ed4b054a5042812b53b237900fc02e90420123165bda9641907ea590641469328235239feda419046dc8e493e523b1c01d8c8010bc327410a06a58c8241964a10b04bc0ec8feedd3686c10032dcca011003be232fedba1904e008c4343ab7da43a04fd003eb2293a93aa3abc94da1b04c7e1f250e81328087310804fc2dcf686c1002c52a975319042c65d6a52c10e1442c4ad0f90888894ddd0d46d06ccee5300da64504e84e888944f41d90420123d3a2964ba1b04025904c17088c89ae53686c1004e772a5da411b10b000976470459402a59141a96432906a59082411ac13b1a71a90065436054c9906c113c1a80780772eb2ab0684282ea0f40b923254025d4d410a1fa9753906a5cc82410a12a43b41f21f5007632604ea25d6e92c11f100fa64504dbc7cc6dc35d90e011e7ed7fa6b04dbcb105e8bc4237a32137d1fe37e1ff37c1a53783a33ad00bb47d0fe469aa5d486411a3008e00321d48100c8754049ac7d43214ca011fa87d943a061ee50e811f33743a8372376 (cond (Nat.blt j 8) 0x46b772dd86414c5f12ec4cc2ea4ca0159390ca5042811ffb94d61b047f032e50e01001ec3b6dce01b74d61b052a05d52d0029d84414bd12b009c081bd1e42478c000743210401d0c8c11320ba74280488802a5cdc117426c009643604c10bfda6419046f72e769ac11bb005e87845a82dd04201432a61b064ca986c1974a61b06e7690e810cb9328047a479c02310a2067003c46b0db61ee58e8113623e4770a8973a61b045805c11cc8b800a000edba507fb6dda4117a876ba1b041d00372dcc113f2291f25f692c108ab1b1670711a41f30059d0170974ba1b042988d41ca1e590e810f107e973ba1b0401a31b01a074ba61a044d000097533042ac79079c1d950a01087542804025d51411bf0781b9612940259514122b4a61e70064323050c9842c14a61e6067210a4036ea5c10db9658041ad18859fb6fd92c1961ba0b04fd87fc0372d0c13c7fcfa0dc6172d0e813760031f71e81f432942ddb961090528cd889d8cbc7e87c90e90dc00c79c794c9d0ad288d84036a51012741f00611801cbe9280cfc7bc180513e273fedb969047dd0a021d0420174b961a040087b87c87cd0c50c10cc04777d0c802f900da941044989ec7891e4ba4780bf8ba1d4e586c1 0x5cca986c1832961b06e369ce8122c00a88a90ba4ae95b7b6a582410eb4334600f34382ee87b964a0405730feda88072ffb6a810feda780403fb6901da87619043f2e6201da74209043faa62011a326f0b9742807aa5d06413ee2752ad004e8010c404130eb5094fa4a8c02e1d4811a61cc824112000876350419401d8c8812a00f2183e8fa372e586410b822d001c8dd42e1d0a01121e990e815380b527e3e437d874961b04aa01dcaa402b92bb2bc0a82bd0f45214730ec3e446f00ffcefc2ac025d95c1269291eb72e90e4100ba744051e54d0029d04c1876a43b052d54c03c91b51ac453708390fe43988a51a48a01b800a64108053cc8c93d401a817522e1220e197a643a045e4b012d83a04800190c4419876319041cd2b9100754310499001950d011b52ad2d4bb6a5d86413a716e2273ac32f0f5da973190440e7164da97419069d3586c14f42301f9148b8cfcedcdc4016c16417f0097322069cf586c122b3b406536e33cc97ed6b0488d3c2e7590e8107b0003fb68c10bc0c01d4c8c116549623a0f80f20ba6982e82f20e232c2f30e5005d83f42f045d01b21f30be2701a046f4b80bf0001d90c011a40751a3008c88cc025d0c0100a741704726b)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x132d5f65f81741750fed64804cf69d7592c1b75d64b05287b58c82413380ba7528043f2dd60147b36dcb7d63b043f2e160137c85b732a0400e32fd5ee002c02c43d42c8ca455f40a30a40a60a20a7da876490429c2a46b88acee8bdfaa5842412f83362fe2faa97ed6b056c00eda876904036a60010fed98805930029d90413242613b30064101056a09bd7989c434aecbdb98a04bb41d4046b06106012307132d0632f5eda9769043f6a62010f1769ce81063347b4f479411a80da7e64b0769ff9ac12a600cf8d8033a9009764304fc51fd2903306f403622f95bf2e926433a2661e61e7006e0e9b721d9241562ed976490478d5a53f31765ce811e3732a40b047bc0314c90185ba73a047c43148420143c562852961b0402e22e43bf5ad3bd33856237d53a005c0590029d0541eda74190661d9064122718cc3b699064142832b46f1b732a474874ba1b053f4029c40c116c532710b04adc6d402e5308c48ccb00db9840436e1d6010c02a584c10cbb8ad8030f3213233220100e400a753506165d0e810c6b402ae2621acc8da75a04038a991983003e06e8a842c050050fedb8807b6e5da412a50bbdcba6190442f62f82f700e9ee1f65ac1eda610907b6584241 0x7b6e506415ee5c9c0060413a22f26e5b60e36245672a65bf0076522056cd499042816cae0018381887aa5d92415632a24ec6285bb00fba43044c53a58816850a0ae403fa91c106b58acd3dd7e8ad149cc4281010f8f3f24a20fc875804321d420153d4e60f700fcb84057e138c9f82f82f0613b4d8e4d9855892317690e812be5becbafe4b058ca906c10633803fe46f5705be00baa5d6842c1ea43209056ef65ba92c1db9ea4b04dc7db96a051a40237313a4b9002632bf0d9732804a8caccdb02b183343ed2aa5d7ad92b4da6e43b0595ac6e56e98e8164aa803ea0ae859632a0451005be1a45bdcb9fe4b056b133efd96e43b0717658a8103b698864122bda6ed4b04c87ba62a05699290d525972a41b0725f50ec1d97e43b0499f1765ca815bb0a10369f90ec1da7fe4b046001d05fccf58ad2908eceecebb2365d6813b80a3da6fe4b0403b65d416325b4fe43209075d790ec10c8210807235d4a81005c18b02ec2f02f42f83fb6de01da876390580be0e032e00ea96504cbc9fcb3a7ea642090471735ff859642a043e1cca013342a43ab87fed6a06a5f58ec10f923ded63109047ac01b93e646a461a75d43b054bd0d482528d6932df50ec128e94b00cdcb) (cond (Nat.blt j 12) 0x5ab00009643204fd4ecc3a990e013fe6ec43a46b1783b3cbda75a0403b699c1421320ca982c16703ef22e1e0280214c98100db97304d9832e5ce010cb5328051ccaa4dfad7590e813af0edb528054ae506810043e9166460532760b04029d80c1010848f4dd10c04fc037290c100dc943044f07fc03290c8100c9436045b323690e8100c8322040320c90100c9326042c832484201177003fb716010fedc78043fb722010e71eb1ec1b92fd1ed3ee0af0ec0ed0ee50fc906b3e643209048bdad03d8357c577eda96190433fb3fd014e44bc4b87c4fe9acd2e4ff128149f6a7992c157f5a1972a61b04cbc343a0fe859742a041f44003f54dd598ae82844c3236a56810a2d97e64b05d4e986c1752a61b0654a986c1d75e64b04ecda9c284ec4fe02817c8bc656dd0e810049da881d4ee439439000064215040190c5410a236542d0af62b0108d09109509909ca910f063b567e4b756557256a455b93dd1cd34f52b012814262b6335e6556b48d50d01e19fc18c046c2746290ef0ed0e59690ec14929c18d7bd35540760610174716195f10656928800f22302734695e20d29594702725f0002ec2f15815941bc30f11b822f2724683fc4ac5e14f21234a42ab46f 0x1532610b04fecfe404aa68fed0813cd19183f54eb7341eb2ae4711fd76f429770087bd1f52b90850890a90b0e9404fa4f80d2b51c90c25f590e8143007f6f00a526e0a61c29c1e4cac627200ff9d7690e8197da43a04507c0a20c8a4c95ac54ee9868142c6ec26b010bd0b8900f889951c0aa801e50bda75f64b047c836dd4a013e76f6edbfa7b049851b3b5fd92c16e52a5b9d743a040c9da75a041c43254ca0107695da43a06d7690e810ed9528054a5d06813f73ee43000edb9504fb81cc1d0042997da64a050ac046746846900da970057e5cc5d4a97334742b07353e747c07512d008321304021884c107900c862404e0d8a024bc549d8af12a898d29dbad2b804bd403001d06b49bc085ca43a061729928126cdca6109040fed976904365d0e010650edc838057f83b721a0153f00ca832054b80321d84151c8d190a81c94edd1cceb8f88ec1509d86c1350d50dd7a11e043e71e16e992814ad00854240402652ab479232fed960906df65928101af003fb6d413e0eb7f64b05ad83add4a0100cb752051cdaddaa09e53c82d401b826d00e90ea4ead1f0df0cbb2f65d6813ab4ef4a33d3cdacd286d7650e8141152ba41a0421b41f700fc0eed4add068146f)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x17b07751ddf403f691c11697e97bfb7d965a05de1cadcb1bc9da9bf03258ca0100db96305bf9d95c832e750ec17206fe01de1ba1dd9dd407e275d643a0403659041c9d642a05da048049dd7250e8127c77b1b6c7d643a0723590a816b285c732a05595d8dee9db5ef1daddbd6bc022e36c5613763ee6fe27967d3746a200029d90c100a8641053d04cc02190d81006421104021d8cc12ba4ee0632fd7b973762f0d8eca43fb6586414e64fb7af4fd4f24fe521019e82e1d42014bb4b94bd4e44bf759210a05eb89bb2e3592c10b8210804021084c100b84240406321d2f12f9e9c2cdea53a8c99ead3ad8d53cd3d13d53dd8a958d8a58bdeb16c9d9d8800372ddc15fec75d64b053ed8ed5d999d0fa16e50a815325211b40ec7528046c3b3f69e8100df5290fac9f94b40369d0c123e0924a41857a252e4b10f6000261cc41879743a046c804be4a009df861a91ac0128d29024ac7634a24a54a663d012a4ca5d06814a62a962fa9d643a05289d8007794ba00d65450529d94a50614a30ba9528058aea57592c15e40c95428056c727b59681c9ed75a05d91d4b586c1008c8d809b49c0ec0ccc9b89bd1f919dd891f09cd8956b56fc02754b33ff63563a5fa068100 (cond (Nat.blt j 15) 0x44f1ef58eca91ac97fd889c88025c84411c8fc183209a848e0f7ff0ad6f10ae001828060a57ec03f59141cbea97a05bb81829ec7fd6b05d7290e810a800182a5b75b95e15f701ef5dc1ffd8e0efd8e826b31341406f307b6b16645ea66d07c060a0ba56d81f96e32e350ac1667fed42090418205ed0608806af15bcc8d1bd826767fd0dff1fe5ae5ae1fc5ce1ae8182001ff5ff9ffc18206e501f88182507d7f26e47ff7fd22bc75d43b042801fc07ab5ae005210205c9467ec63400b9624061ee58a815ee6290b9210805fe046722be66d1f866e00c8724059cc06b077e7f6fecba49059a9cb59adac99dae3b65e8167285ba62a04795edd8ad88c3fae16016e8b72d41b058fae0b506c166afeb96490402e5c8411eec8eb92a0407f92336b76b96b86bb6bc6230fc2643f65ae4c577b57e5a009e95ce1bf9ce5699c89ddd8918959858999fd89dbfc077c42a5be6775e35e613b0096213040325890101ae9aedaf0361d4a016bc7ee6bd00d876305afdb81b85efc035d91c115da5dfc27ee6717a15bf76c73f6f376176f76a77076e01df5cc0ae1bd9cc5bde4ca902c116c6f976e6386fb6fc6fe72008c9d7f4cb9cd5efdcd9dc1cdc076a7211dc8dc91c95c980 0x4298a81bf429c815bcd3d15cdbe13dc9e4187557d4a9061a8187372600b9643072dbb52c100cb765040061d4abdcdd5854992c128d6951cd1dd3bc5e1bd018247ef975da4b051cc32e5ca0147407f060802b8033906181ec93b019dfc13c09c95915b1cd018720097fd7b0775060fdec53e9294ff929a5d690ac10657ee6255fd09cc818704e44e74e57f34bb5f5014ed4819e55840325d4816794ed53f00cb756041824060c46819e57c9299e85dfc7f2d7698e81b7da63a046810ad4ae586814a27f401fb58bd1e17f83061a5cad9cc23f65eb42132316c63963a42a63c366018bdfad7b57bd1e9b9dfdd8d58d98dded58e1edd8e51b1789ce59ad99d8f5999f89da40678061a4ff9b89b853892f1fa9b997b17ba1654ca816f94ad62e6ad01aadc8db9d5a15a418293fc6bf4b84b96e66e45fa62c7e85fb4a84bb5eb7cde52f01876a4c8241060d418362fd00b93200589c2c402e0c9816241d8841836002ea5c60156b56c56e570060dd7850dd78c2881a1ad9addae15f19c5aedae97cc18223a46bf0098421057cd7d17d4f060edfd82c476e10aa5640ab2f80ad12700b8324042b9000b852606e3290e81cb8d43b04e060b72e3b52c1060b97e406fc)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x11ec6eb83c742a07ea5d0a4100f0db95ba1b99b9d691bce5cae86c1187247a07b4f340fa9621907ea5c864100fa9750614e58ac183c972a07e9d0c2410cb85380478216e9d28118400186806285bd43b6e0e015bb061f47896e98e032150e013ff437210a055c8da65a060ee58a811b9520f2dca81060cadcb686c102610c8641127086320804018c84c146b3e5d4c8641a75321906dd4c86415620ba7548047a0029d84c13e042075432190432d50e01539060951e81836061bf6e5d86415a83ee5a22ed7699281061a83b6d4e0162453b962a050dd88281962a10b0400853208040150c8c10085434056de990c8641f643219054e479c352d3233e633517a0c8320805df07a80060f0183d6b46221a31796b577b46c6243f062352f0000c84101004320304010c8141984320904c90842810043215042ea10e011e612d5b83f33f40e500a7647057f57f97fe9d0c82415ff62006047362371d8dc8c62e03f43eb5a956b061dd89d89440608d0b4206280ae9d890e4ebd5b0eddff95bdcb518959cfa4ce8000dba9005bd55e12fcdc8187d12700a913ed2acc5a156972a73f00da643051a4187c6fb576061e09f01876061b41864734011c8b007532704021d4881 0x58b51fe0e5d0a81b94da2b05d0a986c10942108040661676063aa5d298ac183b942a04d942a61b04062a4b183ba62a04990032e0c810a323e580063ed8d57e9dcde0e95d9dc1bc3f03f5652bfedba29052b52b9bd019150dd86c16fc398d9ad836385f647e73a6322be990c241025d2e8ac100b9747041d084201942ba1b07e9908641642ba1b0403ea594163172ec9db64a05cba0f250a8187db64a048bdad1ad40743ba2b041cfe9d0ca4106972872b7295e7701941a81ac3b614e0122b85db74a07236dd68106e0018b273f06c6265b362567e063ad1ad7fc70702c30634e006289571ca81f41b48c4859a8d706e07107200192a2ca643a10b0590e882c10604bd061f8187fdcba20905c81cb9c98c721432f659681359e5341706399ce81e08b216e59281b5d964a059f019819cf06b401a8062b6a400da644050d8842814b63dd4e58ac16372588641962a21b05bdc325952016b16f73dd4ee8ac1cbda65a0432dd520166d2c1b01b870628418ba72edb962190418b61fb0cb9648059c1aecbfa9b05a06ec8edb5a043fb20e0106d6c186c7004bf6f06fb6ef018a8325d52010ae00765420550dd8ac1062b818b100a65450418b23d2e845e76715b06725a7) (cond (Nat.blt j 19) 0x5d70ec1a5ba065f80065817882e4bfedb5490419a32c0372d4c16870703994cd00b653504e066d4032d94011a575cb63a043b719601300372d841001b41b85195c1fac04bd1aa066bcf064dd6e42c3fb6e8e41065ea1dae8ec144406706b964ba2b07ea590a4156b7e6018cae86c13060cb9638045e56fffb6d92417b6c7db63a0431cc8201000372e441066bdef94b168c21cc82017b10019677f41216bb6686ba0668019ad29df8613a6e16e58e81a94321906a58c86417660763208040100210c8415c210842015bb350c58001dc3f4901dd21dae4ac176bdcb9429058bdda61dae52c1009421306592886c10042102056a0000a621305d9418b2063dedd368ac1064ec1d8da96421904098743090401d90c8100876450403f10098641043bc14c8420107321080420c84201a965329054dd90a81063061b58b0196bfeda629043c7fb594e41fed64290402a588c10a6210805d4e98ac1cbad65b04197f07c0b6fed6219043a402e9d4016b00b7cbad62b05b973a62b059802e884201061e54063f42de0ee90a81feda4290490b7743a61b050dd842812e7b9da74a042c0196483b972a042c99f4fd928c9b50e48428183cb92a06e4b586c101aa91e57f06679 0x46a019b5306b769d0ca410f86bb1a81ab6780818b9063fcf7760fa0018a6243a81a3ba72d61b060ee9ca8184ba72a044942b45c4d9b23b65681839542a0654f586c12ef0ba9538040060cd5905b05f0077d2c3da6421904498573676d56276b061f018f4062b8021dab2e7b5ac176b7af0ecb8380418fd76cda974290448a0edd0a81fd6421906df2992817620018ec73006299d8018746f853a72e002dc2f1d9a9d358ac10ea005fdb89da94c001ac7711ad0ad1ae7645ad1af5b0d643219076a58ca413c1a3418276752d7616be4b4018c96addce5d0c86410c18e4092e92b95c5dec183906e00cbdeb818a4060e5ebc1b5de8627f061f418a50628c06e54f477877963e06c015d41b53841adff01837060ff6e1d86416b84ae7ac73b73fd97321905ddbf6a5864127a061e018a0061f80768625da9642905799eb36a50c241064210805eb76a5086410687e07e17e2105f41fb698c8641061e418b1062060d9fcb6e1d9241004841fdcdd9f406b00787605fd5fe7a5063a801950c416f36b8060c401d50d0107277500b754104f1819a3060c04f4507a0fd753942b0402a5894100a942104298197f065f418deddf0fc066e5eb43f801720730629db7a1))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x10cb5308048cc7d41873062e41a25063c41a6a1b90626bc003237137108d5ff5ae839839419a7063c018ef011102d4c820123513500b5434048c9fe838c1aa6066901a607b37b40178110974308041d0c420100743020437af0b97308057d04f84d00181a3a067f05d42e90c201973ba2b07b690ca410c973080588007a9db9764905de81a764bb590c6410018690962108044b8183fdcb9629044a45ade8de901a3000a068bc39dd819ccec05a97d97dc18affeb9769046b05e17df276dd281707846b43250c2010c8430804b167943ba2b0723ae52812c3b214e0185cb94a0401a7546e861bd067a8272977a5bf779007b84b0fe06f47b471610018fc063f5f89be5e81b9d5e9be97a8183b401d90c201076420804183a67a441a8210c420100843020419cd386d060f61e81b71be13c6c2150c201406dc00043104041e178c1a7f063d418f60704bf0650f50640f319eb476f277921b815cdabc18343710b975480418341382c6c09e46e8c1b30678019676c32e0c2011706e6063900214c0811b5537610a05a84b001a71172171060c007a766c6ec77300da97305ae55b1fec182d00dba700769d4ca41368060b36dd4ca411bb843962b046984b832e10e01 (cond (Nat.blt j 22) 0x1061ec186c129061bb2e3b5ac112517b27f5ac1061983b25ce0197ca64a040065d83fb2ce010f8b3c872a0402af1b00619d79c4942e0c82013aa00b8434040067f819be0bc004320704199aa902ab061c0ab06b216550e810b5420804025d51c1121621eea5281170062d9d650c281859430a045c0361d42010e875080418e216dfed8769045a83b61420185d963a04206ab59cc4c09fc06b0081866062ac19b406a1240c027d06cb61fb69a810f201a1a0128223a97532906e5d4ca411a3127060db72e98a41127068b01aac0a46fe201dc1aeb1c18bd062d018b31e100a9213041aa5373db953290510cb9548055248428124a06ae4c643a21b040221064801aa06e4019e4f069f16b821d0c2012418ec066fc432a771753b92b04032dd5011fc5c0062c9113f087540805db65d50ca41743921b04150c42010038018ae0669018addcb7629044e432dd4201767362016ec18236e8061e01c01af577d49c9402ea584166c0b96548041a6e0763c0194c8c19876329041a27105a0029d88c116c53ba62a047dcff0a2407ba77f063e0a84a8870628d51884281fa9762904187812d0cb54080418be061d818f6963a21b046f552e58e81069019d07c01a00150c081 0x106398ba0188d3320ff3332333341203211418ef6b5da976390418651fc063986a018e800b9634046982e4c82010639c4140759320a05cbf6a4c86411a5063e02062981f86886ad0901b418fa063f018f9065f019f6067d419f701ebc193b06df019eb771b8ca93a06d72a4e8107cd983219060ca506c1065dc1a2f067c1e917917e419f2067c4017a22906238196a1230e9d987629076a1d8a41060981967dc876290772a58a41fed962907f6a58a410b8540804196f062f019e998543290419e90b50679c21347a217f1a21a1001e02d50c201da9431906d72a528101cd0193e2b02a02ba1a04018b64d4009642505077a1307e80e158187244192a479da6430905fbc0261c8411580c3f3217592c1473164062980066fc197d76a5ff5ac1162001963065896c531fa0002e619810ee00cb963058f772e58e4106d84032e18c10097623044a03a4025d8cc12a20f80b854380615258ac1054210805a67626f2a913c16f062942ea14e010b85308047a42cc8420112e767da97329043f0186d7b4537210a0418f54647bb872961b04c673da743190450c193132617592c11e800f3b2cf58ac11eb03fb29da4185ca74a04387b23f5ac106697f590ca41a85d64b040)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x107a4a113b36e6ccb4de08cc30c8420112e066fc19e0643ba2b0419e8ed9621907aa58864175d964a0617659281c7d964a07176592810fed758043fb616010c543080763aa5e81c3d872a0440d8743804dd4d84dda1cae86c106dcc0874ba2b05ac70f5d0a810c742080402e588c1eb96219075fad9281006420307fad882410feb9880400c53208049b3176a4e811e336d734065c99f0197100c07e1a517610da4da89a8dac19211bfe643219042560562064e8193c01ce9a999dd8806006e89acbb4c9c9a4192332a06cdc18ef060d98bb69d4c64145ce1a90ce9aa99d5aa03f2e0e012fb623063dc9efaa5c86410c18fab85d64b0418f717132b00313c2af23e1ae063d8006ab41a71069950e8f063d052650c1d4b9cc84bdc18fd07a077060c18a01e0c67e0796a50a95ffed642190400668fb6a58a41066859eda00cf04a48f4014c808132a0b85208045063d818f71b33819263c2063c82b06c14c8192867800196900d964505df819f73d06760ab068857d514819a87b5ed9410904006099ae41839197f803fb6981061a48819cd9e819210648d7d06afb58c8641063b1781de8182e066a800a8068a0197c06a801a64063981a38068e50b42e1d5201 0x47c160064217043008754104f941a25068999bcca1ca5be9ba0182f004a0b066d01976065d4f80194c07a13a63713413510197a338dc97619041976339230fda6109040a974219054dd08281115fdbdba9908641642a10b05eec1981bf1065d4194ec40726197bff99086410635f20073b312a3b66c3f214e0112a3731ba12f62c1190e98ac1578722cbafe6b04cb57a9432b7d7b801766605767b4ea6432904dac196d781be974ea4006a37506c06ec87d96b041a2506f067cc1a01d80068b8bd14d8842810e7068905c4187e067c41a234819f0066845d80a97432905de001d0c9413832e15201144068a7725d8a410e2379061e4de8321502011a601ff4de5c3b7067acbb58d0026b5002150c811ef3a81fd3a9061d56f819e9dc87619058c4bd0ba9bd1bafb69c86416ab22085ba72a07f990ca412aa067c158d6f88830f654a81d95e64b0400bc0e530b0f137a0f237d0c853080401d084c137c85b974a045ffa9d0c241743a10b05d0e98ac100ea975041bae6f736e270f65ca81d97ea6b0402b8140067c8cd3b65d8a414f1765d28101f98928c39bc1047fa9886413733a7d87ea6b04e9d106e953001964065941b22070b9788321d5201060f00190c941) (cond (Nat.blt j 26) 0x10edc988051e000c8400113e0fedc380598d99199403fb7101601a35063c818f3069e8206f815a01a2206eec1b731312ef1332f5001b7e19cc1800db98007661d9241987da6b07b6e1da412742e900b2262277f9243903987642904d84333d06aac18e406a88cf01aa100ba4dac4071e41a23070d0bc85005b8cffb6590a413ed3b207a069f83c01a6c00b98da01c76735736070c418f80b3942a41b05ade14e50ac117f0aa00010c84c10639cce5cf4d90043e0f433f327069b4ca4ca317658e81ed96419059ffa90c864167711bd01a7a77a859320a041af90f1932a41b041c27070c81c6c062d8006de81b6d070999d807260f806ea43bc1ce672000da98205be42bc94360ec437337067b803150d012ab432631b043b50dc1cbec5da64a07b698c64110be2a5cc8641725ed97619058bc196473a001b2c06b81d85fe001ec3331b41ed18598532190419623fe3f142306f06088186806c73f063881c293f50763f25b5537620a069d0c86415d0a41a3354c00cb4298c000365900100d964207b650ca4100ed96504250c42010e6ed64329044f0dc4ab0c8032590e010679993aaeda7429044e61d258ac13e8068a1cb01a2932b6720187a00678819e3 0x40000000f04000007c1000002f0400000fc1000005f0400001fc1000009f0400002bc100000cf04000037c1009876304000013c1000006f0402a61981dcba9690401d94c8100a9761040372e8c100dcba50772ea1a410fba988042ea60a010ba9838042ea612010ba98580402ea6081dcba769042ea1d601dca876904032a6001)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v855 : CC8.value h 855 = h 3 5 7 := CC8.value_turn h 3 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v855]
      cases h 3 5 7 <;> decide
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
