import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,false)]]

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
  (cond (Nat.blt j 41) (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432e9d60100cba720402a1c881879432a076e50c241181d90ca019864309076590c24175a864a0418c0008764104029d9041dba864904d1bb650c241502f418003b29d010b80ec751805d72e528102e9b652c1ba5d94b0432e996010cba5280402a1940100a85200451870032a196010ca852806619482419852109041d948601002b1d7b652813bf650c2410a600029d5101a7b654a041e75950c24100a87a964a076ea54241643950b040ba8d96b06a32e5a8107707807f07b0feca7804087a954a061e9952810095435076e99424195321090432e9920100cba64061f2e9a8107653280590ea42c10cb6548043b721e01986530907f6ea4241db653090432195201c8edb6a04037219410fec878077194c241ecfdb6a043b195201036e9cc241ba7d96b0560ca732805b729f2e5a8175e7c3fb2a201ca7ed6b040dba87590402a1d4c187a965a0432ea12010fcba88076ea5824100ba9630402a61001743960b0610e582c100a97400432e5d2010c843180432e9d201cb9ed6b06e9f596c1303fb72201272365d281ed97309040db9650907b6594241fd965090432e59201cbfed9a07b2ff66c1fed6509043fb29201ca8ed6b072bb662810a865480766194241 0x1068683941c818c6217430a042dc7543cc4ccb13c13713e13b16000db865043fb6da010edb878043001904a0087a632a061ea4ca813b64c8424112a0eba64d93b05952a4ec1653a90b044c61ed9528113612efeda909044bb23b69a8113313100032e1c8112487cba5a061f2e928100dba65043f76e98c241dba5309044983e61d298ec187cb65a041d0c8601dcb63090594c842410ca5328041936ea4c241404c402594d41d96530907e594c241653940b0658c84241c87d96b041dbb2fe5ac1dba9409044dee9364ec1123875a94b04b96543090595364ec14b2bb596814cebad632a040125dba964904494c86582c1875964b0432a4ca01075432804e56e1f596c10bc06adb954390550e582c187cb95a07fb2e5a411240f3fed630906e9358ec1954d63b048690c281caed95a0432e88601061bad932a0402cc48e0eb000254c0c1653930b042a54ca010ec87b965a076ea55241ba9d65b042550ca0107e00d653507b594c241fd653090758c842410f0ecbfd6b06a6d8ca8187cb94a042f252d8ca81ca9ed6b0432a486010ca9428048650c281dba9439040721930b061ca4c2c10c87218040b87d96b072fb65a810fedb8807fb64c2410032e9ca01) (cond (Nat.blt j 3) 0x123223a233d97e53b04023a3085d94281583fc029c848112f007fd30076320042a58ca01b96d53b0419c71f4ba7d53b0765b94ec1d96f53b0403658cc11f122e22fed6f53b047c87cc00cba73804880029d0c4174a953a05d298ca810611ab08742180432e90a01631950b050a98c68100388c85942c174a963a05084a963a047f07d5d610c2811fea7b963a047d4780c85d42c11e01fa1fb1fd1fe1ff1e21e30002a1d0c10691ad0054320040150c88198754290401950d410076546061e595281136dba9659045db6e590e4100964350402590cc1009763005b3c5f95f53210905217b00d54350659354ec107b17e07d87cb96a061ee55281c87d54b076e990e41ba4d53b0772e54241fecb959046fa1f2992810bc3c6ab2bb65a810bded9f53b042f40078076321805d0096323076ea4ca41025cc8424116bd53210904321cca01874953b061ea54e81ba9d53b05613b0ec321950b05c0261d0c24113606b00954370458801690065303040194c1410cb865805d165245e85f76ea58e41079ba9db6b061d258ec107916506307b06507810384b721960b044a402a5c8810e6021e54ca813829818c00a60630096533041941876ea54e41068874a93b061daa52c1 (cond (Nat.blt j 4) 0x468b1fb69a811a5feda9290403b6954174a920a054f694a81fed9209046b65d92b049b402aafdba92904526bfd5210905486a42c1dbafd5b049800fdb65290522a70670003659541fd9632906593486c106000fdb9507fb484241260b65ed2b047c8eba6a071fae9a8127d0fec748076e194a41ecfdb8a040ebafd9b06ea7b4ac1c8feb6a06196a4ac127502e9b656c14d123302e9f656c100ba76504e408c001ee00fedb4047aee1f656c1db87619043faea201ed963290658f54ac1d96210904abc3fb66201bafed9a0401d8840127f1e0221ea54a81d9521090488f66194a41dba65290432194e01c8fba6a040dba952906ea7b56c1749521a07b54842410000c840c1321520b048b294c842410e2e532109042b8c85442c198752090432e94e010ac0e20076526076e944241ba9d54b04b0c87428040321d1010c843280612994e8184a953a04029944c11f3427651a042e43210860184a932a0401fdba6d53b0470074303050dd942811f674a653a048f76e9d424106b431750b0492c8b49888980448c81c88cc025d80c112f749653a0612594e81321760b0402a4c8812320c84308042a5cca010cba328048cae5f54ec1bad653a04b22e00a7324048c03 0x4e80dd8aa0db0df88db95309045fc82432e54a011a137d289ecb27c1a2000194c9c19652109075948424136d2a537a370179378521960b045e45e9d2a54a8100a9524041dc5e81d4c8601421960b04a9402a5080127217800cb831d94e011a50fc084321804250c86010a43218046e212a5ce811361262a71a41781b8db96329040258c9411b700973270402e5d9412cc908886a03b02e4bb01a848cbd93632950b056cb9ed5b043c41d01843886a8ccc8c432e906013650edc84805d298868184cba3a0421d04201ba3d52b05068c828100321d060100c874204321d02010ec8748043f21d2010f10076412042b9900a9530043c83a8b942fc02ea5441fdba95907fb6a5641009650305886542c1721950b04025948c1417650a049b81d9482012b20c841080612988681141d41dfb3eea281b87d52b06ea7f56c1064031fae5a81644ba6d52b0460610afeb9fd5b041fc00cba638041ae98f54ac10abfed52090402280095325041c8bfc1c0ae4ae802a590010cb653805d23e2a99354ec10ca80206706530d3943d344055903e54842410cb0620642bbdbaf95b054274006b7b6be56c148036e94c1271000354c941fed530904b75bc7ed96a071fb6da81234))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x12c6803f3ae7f5ac116ec7eb95a0400cba5480402a55001288322953d62b07fb58ca41fd6210906ea7b5ac1ba9fd6b071fae96810f1164005cb1fb6568116416203b654c24133b16fa54d93b04584f13f00aecaf0af594e442c1653920b04cd36ebe5ac1edaf96b076ea44241dba9209061d6a46c1875a92b0401d484010c7521804031d95012cad01f01de594c8241142b42b82c091341320f9c7eda5a043fe94f64ac1ba5d92b045e4027f2b02a52a30a232732584ca53a0428c3ecacb29764ac1ba3d92b041f9d29486810a30a1009bc790bfc7949e8a8001508441dba543904bf8029504812ab07900cdcde09bca2700a33a0272273021d48424116e0600763208046c40194c8c1003210104694025d0c412f16032194a0128af88e89f2594c424123a3a11b53b41b6142f02f8332f370da65309041e89a8026e28dd4b74a652a04b32d1b62f126f489fc6dc000a952205a32b0e87428046cc9b21fb65a8138bc46cc9ec03a1009652204e8c02ea5941228ba6530904db0029948810cb652804c8c99442b42ad0ca974804afdd2594a814c6a802ae0ca9528054c6582c12a814e903b594a0136f3a12a01a330a8469869d0a94c68100720dd0aa8ab329f596c1 0x6e1fb5ac1a9fed6a06e5fb5ac14adcafeb8a042a594a010fcb978043f29d201131cbfed6a0429d48601a7cb65a040477dca87590402a1d8c100a8765051d51dc032ea10147700a984204abc021d5141008764504021d91c108743280432e1d2013733e60cb8648044a50e8bccbd023bc1f03ba3731f33603a907d46e002f944262202fe00ba95304e9194e542c1009650106e76596813a446900db967050d8965b46e1fd3ae137133333063379d65310904eac32a506010095312043f832a4c6012742bc749532a05064c8281d65320904010cacdc4398032a5d011f40ca741804012c00ca871047c43b29d2010e137d002a548601251911990c76e9d4a4137337432a079ba7ed6b06e9ff5ac136c1bb4627450e5db95209047ec014c8041084320804033a684884906984cc000a974204029d0cc123d0097433042f4d84dd0bf81f8036e98c12f42f53fb06442d363430dba962904ad3f6ea5a41feda969050c21d658ac1539620a041a492ed3302f143433238cccd0ef23907342a521a043c88dc010c400174a532a042bd4ca582c100a5312043c032e8c601ba3d62b0400ef1e20f00f206b749621a05d258ca8174a932a04bf82d46ba5d62b07fb58824124a) (cond (Nat.blt j 8) 0x157474000b9871043b818d237f1c2e90c6011fa3312f60a873280661f54ec12e2bad984a055accfe1258ca8136c00e9729354ec100cba44042a959432d0ca010ab569333482a1c8601cbfd98a0765bf96c1fe52109040394c941d87e52b0765b94ac13330a733070d859021e594e810b8732804bfdce594a811e70c43218042a0c8601a4b973a060e594a8107ac4d983a054e7b661da4102d3594e81cbd654a0432d0c601013a4e8d3aeeb61968107800b8742042b4032e61013d2a001484141006520104a433554972e3596c12a05973e50065325040214c9410a73218046cd71a7e6521090692e14e815c1a018c1aa1ce58ac1d87e65b041ac0143fb596010b865280468402109f2e3b5ac100ed865069ee196810611df0fcb748049cb7ed6b0469a92dd8e810261f596c14f126d06a0a753180429d4ca0100a7534042e4014c8441134dcb9629045f82d0c8601b4d753a04d4b5bad965a0429d95201e96530905952486c13a1d764ac100d8742043f61d2010fed7480763fa5a81d75e92b07fa484241008dfb658824100d96250692e58e81531620b07b64842410fcba480429cc4201cbfed8a061ce486c1ed8752906d361ce8100fc4eab6e1d4a413763bf3ba (cond (Nat.blt j 9) 0x61f2d4a81003fb26201623c96ed5b0693258e810033403bc4610ad0a70ae1780c0444ec70b4245df2fb66281fd987690661f54ac15f93785fb0782a85bea7b952a04329c860100da8efcd9d7c002590941021ee54a812be2a2372010a81d8bd4a8405690fb2793ff6594a4100d965304ad3fb65964132306434b17d5b15eedcb9529057bc032e9081a4c653a041be54f486c1323c65ed2b043fb19201a8fec6a04032190815ebdc865290405e75e85e933b00e84f06f0ee5b81a4fed6529044c56e000fedc48043fb6d20132a0feb988042ac1d94c60156e0a7653804f955f76e9d8241421760b04010c85810a8421804284036595c14d4bc3840359494123e0792c1d8dd02e594e015802a1cd010a8731805f0be00cb965043e85ccded6210907b594824128c5d482810ee0a83108056b60e588681075074036e594a41ed9652904bf0a3210f70a86538055b16a03a2a3f2da81a4b653a0772d94a4100888bec9eca3240fed5380403b6554100ed65504f9b2bfb66810e91342290ee0a96538043fae9201b96ed5b0692e54e8156022c009fae1354ac1964d52b06ea354ec13681b72e1d641263b87d53b043f2e120138633f3351fe65a2d5c0cd1c0cb984805c 0x47bcafd6b0ac87e03c8586e1f4cac1114fccc11417530a04b0630a95308041810880075320804c97fb4c82415a9879632a061ed8ca814f2b96ed3b072dbb4ec1441e36d950a4122d1ee036e14ca41db95329042a14c201a8cb95a04057d4e662fdb96309044a95f4be08807d65410905953486c144eb8f0e9f2e56812231e106d1be26400baee57b4ac106b2211e257907267420601890025950810a96548042b15d818c8b59c41bcb9f25fb5ac1a4c953a069325ce8114fa3257b4ac10a9531804e8d94f486c10212548681739521a042a1042010b3417320a044f401559cb8029d94a010b965280429d8d82a03b42aa12594a81005958d54b459c6e84cc194dfed960904b18af09214d800a15ee0a24665fe0a3dba76190428c2a50860106bdb5210904b3f80a60bb0e662662f875960b04adc813f62f0ed984804869d428152fbad952a06eb594a81ed9f65b07d948424100abd8ce1e594a813fa0e90018818cd94e98025509c13254cadd1b920fcb988043f832e552011a81018802ea11c15c390bdceaccec4183fae120110bec04624fe32c32d220339b87ed5b043caeb98a057b4be05d45c801b65ea2b1622b96fd5b04fbc2f85ecfb98a07b2ff56c12bf)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x15615ff879642a058835908424107107207542180403f65941654d32b04b5a03b900b96330432a5960136956c548632a07b2bf66c10a95818432a152016e50aba85b32b045b032148601eb6fd3b0723ad9681015e02916e98ac06ed6ad6f05755ed5785775ef5b95f162a5f30a35f5637009e8021d51c127c27d5ef0cb8548049a01b1ba09cc9d1bab6ea586412be5712f8875961b04b80025d8cc1875963b051acc98c9c9b82a5c860107653080401d4c08100d6533057f02a5cc20100db53704cd989993785fddb32109041d43258ca016285e65e4211c6e574cac10ca95480495fe00fd63505adbb27f5ac1203b25520195cb32a04027f0c952180559c94e627433c6bf5f8b97d32b05ac3f4c84241ecbfd3b0403f54d4197cb32a07b27f56c10ec97480402fb429521a041d9506015f0db6543907f5950e415eca9cb65a05a9179c0db6532907f594ca41005320704ad4ab09d002ea55c1061dba5329055436109d1d294c28143737336d56d419520a056fc8f19f178c026456b5be67b5e267c3262634350032ea1e010ca87480402a1d1010a87418042a1d0a0100a87420402ea1c0100dba85042a10ca0100754120401d508810e9db87539076e1d4641 0x100d6543040359514100db5470403550dc100d643704036d0dc100d9537041fc032ea081dca8769044bc1d8d054321804190c860166f6579d8b76e1d0e4162a46300b96350432e1c6010a9641805518c8681879321a041d504201db9320905058c828100014c84c16340ba875932b0432e4ca012fc3b7007521204991ba82a188c02e50c415fc13507e62533c061fecb43907fb2d8e41384c419cc1d9db661d52416736f35b56e769b702a58860172e5b4cac10bc00fd935042f3b3f6628134c0261d50e410065433041c56b90858c2c10a96428040070854932b042cc40b41792480002e615810a80b1b96fd3b042c45d83b21960186cb32a0460854328043b2152010b585cb32a06a32d96814800098541076e150e4100b9545058f5abd8ed5f42190c201216430a06a1b2d2c10a8621804016b6f2a7c965a043df25bb4ec1076ed3210904016076a76b00a865407661d4a41d987439042a14860114021d4801985d32b05d0bf0e201ad067290615b16290625b3718acda41d0c82015f467262c06466507e07f717cf6ea54641665009521005c859a19a5996ea74cac10be0ba0029c32a1ce010ca872804032a1c810eca878076ea18e4167d0087631042190ca01) (cond (Nat.blt j 13) 0x10a7ebfd98a0431d506010bbc7eb85a0580ec741805974ca83a04000d965004a9d9750ca812b200d965204036e55c1987ed6b0403b659413e507e00ecb95041837060bcab82e595201760060a85a5d901f9b846b4290036551c100dcb8706a2e596810fc0087527061650ca81640261d14113765ebc48832a14e01131125dba862905e80494498a07f4bf6780b87b84f658c82414e30ca8418056a1521886810a43fa418320a07658c4241dba8329040218c4810ca83180407366b5125758632a050e476fc6fa75ca84a05dc08218430a0432a08601a8b932a06ea34cac134b002a002150c410f8dba843906610842410ca842804037f17522a7f80e060dcc00ff4daa01d8dc9773f0fcba7804d7a9060981ee61f4cac16eefed3219044db66150e41cb9ed3b0402a1508185b932a04fbc3f296e4ca81cbfe98a0432948601e96fd3b072ba5968101fdbfb250e411fc0e60717701fb1353ec12b6656e2b86d32b05afc2a7f6590e41a86c94b0429005da991e41c04c7721d0e410ad0e17f41f67f066069dddfc9eadd72cdca7439040258c9c1a7b965a054f829d506011771786029d04201524db8632905d2188681c86ed2b0693218e81009c8ad832e596010e35f0 (cond (Nat.blt j 14) 0x1002a1bb561018af062ac8b9e0619c6b41829ba8d63b06ea364ec10a71b71ad0b10018b4dcb96090772e5924179cc5e9dea02590ca0172f7a9fed64390429d0ca01472e7592c11b054895c98186221effd8c8424145eb5cf1fac3a1c860176587ed95a06e9758ec1ed9f63b048694c2817ac7ab008c55258ca817e41a173f533a5b942a04029484817a7776bad642a05e844bc00e900db9610427797777756b9061d45e47e1fcc0146be15258ec10075324046803f851f5061c818321a6061d5de2ea758ec177277972c7bb01be003658d41230061bdcac4907c84aaea3596c117c003a9ce54a94b048c40e0061d826f76f552e061b531f016f007c0186a061ac186c061b418794616f4463632061dc69869d490fd0722921dd14ed4f54f94fd1b87acac8fd65a051e4800b061d8eb1dcf72e58e4100fed6305180689bc868c258c86013ed1eb4ff474061d018673ef853962b05dc4187143d0c85308054b10d844674b047346a62372aa53d62b041836c8eda5a04053152d72741a530a046fc006191dd818603f20e11e300ca87405ba438d97fb161781c0329d5201fed96390772e4ca410a616a086321805c061a2ebb66281854b93b0578595a60feba7805a 0x401e51e613fdca843905a00db637049bc70f10bf36a065a1fa46dd2cd6ec18eb0c680bb87887a0992e174cac12791bf27a1e01ef1ee001962fecb939045bff658c241165859642a048fc78078c8bc00638d1b03b6596016e4530fed94390560621c8b0acb8d94b06e36592817aa9642109076e190e410a864280401ba54a832a05eeb2a364ec1004baa2e10a8100a842205cadfcc1869821930b050864c2c100a821206eb650a8106094000da63305bf418b04390a8632805ac53f6618c424100d86310402950c4154a632a06e9360ec11f56ff7210002590dc10096430061658ca811fd7ec06a00d6435072a358ec1b85d63b05faf2a3592c100a8322041cc02a150016be1fb4eebad963a04c832e358ec12bc066a5b832a05f8a14a582c17f000a52020432e88201007cd1bc9943e0be818e84e7063a908918ffb658a414b400032ea181061941b8fec58ccd4aa0025d4dc100985370660c842410ca832804c46446546723a7ba060b54b018b5062d9ff018e3062e5cf9b8818e17617b76e34a715fcd2e59e1b994d148e1fb596810a9541805115eeb72e50e417bb00189ef52d9b8db8802a5088156a01fb5ee92cd6529630a0421d082010a9542804015080c1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x58f87e54e1886811fb4ed1fc987532905054c8281002a190601277108b818212301761f72325ed639fd93209048c0196876cb93a0419e0019a5bd47d87ec2a18c601066fa58f486c1065e019bf6f61f61f7005a7fb64ca414e9859321a0432e9460100a8512040132ba6d93b041878064ed3901e83f6596010a632180599169c02a104810b954a862a0552a18e81986210906618c8241187f458d996106482c1c7d965a05ae03b71d2015bf74cba3a040854921b0552988681fd9210906e9b64ac101c992bc2e02a14c6010a17f506189f061c7e61d5241061b9a064a019e1f659681cad965a041e019aea3652c1063b4bd02990ca014dfbf72e10e41ecbf98b043fb29601341821f932109042f32e364ec11018b5a7b832a05d8ce8c1871caed87a0481c0062e9d6a0ca81062de19364ec157f0ed865805d72e9281ed8f93b041834bad832a041867061a401e34bf062ce1924cac1062c029908601701864061981867062062981800b86d93b06e1b652c17f0062b86f92e800f773c0e5370065b877ef7ba2751bd4b95740e752180578018f00c19692418e217786b932a047e87ec7f418af0068c18b2774062988d07e818ae1e11fc1e227d1e327e1e41f01ef 0x4cf86ec037f061b19dd6f0183a064bd2b35978cac1d65e63b040358c841618a803f98d41068bf2e7f9ac101eb55866354ca81064f419603b94f20f87218041a2087fed5a061ffb5a810688803b54d41201a352ef37406184dad9b0182f068a188800629802594d011af067f4f98e80f062e4a9d68d42a94ec09e988d0bb4ed49c09a01a33233013ec7c7b6590e41d96ed3b07b658c241ed6543904bf4ba06ac1a25cb7d65b04abcbb01a2222d0cb721804bf43acdf8ac61d24cac132c00b7424055b1392df615281d96fe3b076178cac1fe321090406c18bb2f60764218048014cadf6596815f60cb7548042dd4860100a754204032e9d015b1005e4863b26a060f4214c860126bd987639076ea14e4176d0a8541807b6590a4127d264ed93209049a006a1766063d87d1da4ad001ae4fcb97d65b0418f65a600a965004025d49c100985270419615af062884848d80372a141236ca8d65b04d8f21f596c12ad062f46cc6d261c842410fb1b47f90098437041a4010c8481232233062859c99d09ac183f0a82bc5803658c41402bcfc419ef060ec8d42d08e07f9cf09dca86390772a18a411782216736ff5bf1b2225067a419a4067ac1970c8ed65a0693214e81) (cond (Nat.blt j 18) 0x1065fc014c85816f30e246c069f81a241e74211e8dba854904dc89e46c819723c1a395e21330b21ab0fcba58043fb61e010b21aa325064dfa4c842411f200d94350761ba4ec113a067f019ea131ba7d86b0661d90e410a7631806d75d9281b76d93b075dba4ec10cb7648072ffb5e810003659141074220075067b4dc8ce02b8cf819ec2ff33a2f8d96e32b04bfcac57cc1f8ae018f407c2a353d0018ad065c019e30a006f3a63a7062c47e8f0b8064e1ca5ca9c901fc18f6066c8187c77a068c5fec826026106d7f500fed94043e1d0601d985329043fa612013f4060f434c9e4fb063f01a522a3fb5a81069c99c4ce55ad09400699dfac187d675002069997c4182a5f71c196a00f2753e80fa874804fa4fac680032a610100fa98404fb41a6c66b4b837e0a7530807b594ca41069b000032105055f8b992e001d4c50157a0b753180401d4c48167a0a9731804dd40261cdc1009872704685422c276ea1da415253eced6320904018c84c1e63210904196d1aa4ba1e606981d3280e7068f89a5eb85d62b05d2a0ca81368796a5fd85e63b0403b25bb068c41a2f068c81a33821960b04192f0cb821806e364ca8100ed93504becddc2501d01930065d56f418e6 (cond (Nat.blt j 19) 0x46062884d7661d4e4106298cc4fb1ec01b34064a02d82d42c80062bc2ed8e019ec261572064064e019fb069b91ed965390418ff2a8965d32b0765950e41061f43fb65e010a9066bcf8d8e418a1d9721090403b58d41965ed3b069ffa5a8106cac3e9c8601ba8e96b0402ea19412b5061ee9ee4ca810ca654804c932bfb5a8106a983f2a1e01001aa31f51f6101abf62d00a7654041c8d66c0fe3706f0066881b57ae1db64ec106e06b001aef0fd2fa0fa3819a00093213041a88eed9764ec11aec86d93b0403a60d410b00cb742806dd364ec10c7432804306590032e19810c1aa600be58cd8a8190c9865439041aa4c7d654a058fb597a4ac100706bcc80096545059524cac124ef06d86d0036a3640a54328054060f15841a6f1e11e22c1a2ddba754904ba080f20a833c865932b04e843a08b7d865a041a2f10de8df0bd019375a0628d94fe3b0761b8cac10bf006b7b6190e41064cd89002234c5b6dd7652c10e10019fb00a7650058b81aa0068b8cc9406590f5900cb7658041a2b068b0580c49851600026194410e706acd3f83fb6d601064e83fb6de01067c418254fd6018e2339008754304cc8025d50c10668c18be0b5432804150c82012fc060a019b6 0x1069dcb6b4069a17b82067ac1a2f3250b206afc3068b47d41af906ce41a3106cf403fc3fe201abe0cb872804fca1ea50a81068ac1a601c9e58864c2c143f47687a621a06d974cac1ba6d32b042e01b3606cc805f907706e850ec19b6ba9ed3b041ab4068940068d43067840254c8413ec06080fa53d80876a93b061d6a4ec1067ddff5bb5bdd2881ab1d965329040062e02cdbd819bb864a93b04012c06b1ad3be3bf068b5ff818206a43f70ec46817406906bf43fb65a015429c021948c1062d02bc021949c14b36a40b76548076ea14a411e406cd32df65ac106d98dc538dd2a14e813432dd060107c745e5aba14e486c1865921b056c81d94420106c8a6194ca410053100046a3b64c42410764108061924c6c1b7d864a05b8fb6194a416a701fde1d2486c16a2061c06fc1af706bcc006da002a19481e96543904025950c107506abc03a5d941ed9543904a1a9068806ad9f661d8ca411c1afe06295529d8e816ab37172f66dba5d93b059e4294c8601b75d92b045d44e19982cf2ffa5e8166f670001b2b1394a8184da1d364ec10700a518000d9325044f59c9994e882dd5060136806d061ec1b2733274a863a041bc5c4e88da7b618ca41066859c805a7))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41aa5321920b04a94c86442c137900d9835045b803654d4100f9835041b30451e801d9508116206af61d7652c1130b85d94b05593297652c10b8521804d33706decee8f40bb4aa88a5106d94bb9306d8c9849e15b64d93b0460a1865d94b049941981aec2a42a3cbed86a05875cb64a044d5ff1d698ca8106cb1206ec85a05980069809e97d89d01b2bfed9109049d01bb0ba7d91b04329d960100a7210049d41ae427b27c0019f506ae01b2b06053700dba8304cac9aeea3656c106dbbb6be62c165a832a054ed294af83b69960106cd6e1364ec13a927a2bd00dba67048bc7dc3b03298c60100a63140555e8266063b500a30f206a9c026151c114036e9d4106bf01b670dab9fbc03618cc13e7241aa50019657b12b82aa2ac4ae00406df819251321be1340e27b01206abcbed87a07fb618e41001af61bc06d846b86e6df58ca8100db75507b5be4ec1b54d93b041a7ccbed65a0432d50a013bc2a07e37a701b881bb8ca7d96b05e865d93b041b38222caed86a040298840123e06a9c8fc0067f8032e19010bd06d80006dcdc81c8531419fc068bc1a2a1f70b406bec1b3b068cc1b3f003fb71e0106e857b03c01a290f106b8418f54d3d9bfc1b75063e01a6d 0x106fec036e15c1401bff0708c036d94410ec114a1694e4eb5a6ecfd96a049070b0067e066f99fdb9058858ffb594e4100d3213054916856a41c700b86548041c227690668d6895e418a03d6d92b89ec7fd5b041c69ec8fd6b055fc3b1c8601069ed972cca8100c87220419200708c1ae906fbeea7f4ec113b3ee9a81001c260709d9b04dba65390596a4ca8106fc03801bfb065ec006fa44fc1a381b29bb4ec1068dae57b4ec106b801c3106dc04f01b2e460007c04e9091bd019b40086212044eca1b2bae5a8167742f13ca8b632a050bd6efae7f4ec106faf2bfada81065c4052006ef41bbc06dc90e61ee4ca8165b932a05ebc1bb22290a74218040241c324fc06ee001794aa875984b07721d524106bcb729d52411662bc57a17b2ab06dfc1b7d38036e4dc1263538201bb24f806dd18f9a904883218ca014f93bc5620698cef94edd72992810fb2bf5ac1070a93d01bb0001be406ec323ae5a81070b3fae50e413f806dc802fd06de81b690caa01b732eb62c070a81a7606eb424b94bb43353c4a253d4a34af4ae001b6406df81b70001a3b008643104bb002a19181069c98a0a94b9cacc037c17206be81ae306e981b6e06be41b642a306bdc1b62001a61) (cond (Nat.blt j 23) 0x403291a8062b05072b5e9c6071e9eebb63e5ac10678c3b018277ea36100032e1d0106c98ad4dacc9869402950081072a5952482c10f5067f019bf0608c5f006b9072df2fb65e8106c881cb42b13673221a1063a81ca67e30f3067e83060845e8532c005f8bdc1be76b7072d41b214e81a006180182106081399f8b6e48424132a0c1c6b072cb23b65a814e903b3f65e81072b43b1d520175cb92a0400065321041ae84382f6064a8ab4ab84b57d4abd5d01bfa06ff41cae06fe13d4bd13dd0f52f8bbf729d4e416ae072b01af8070bcdc4b9d3e13dcba1d72e4e810729c01bf128009632105964c86814f1064950cc2e1946015fadcb8639053b0006889eac1b3f3b46e56380a24f41ba7f0062acce53d86941c41aab06db81be118ff0036a4cc11f100d9322041b780ed9328041bb3070fc3cc1b76071c97a97bcfc0efcbfd192e974cac15f10e00b9001c0ac803654c415a63c0366194106ebc1c3b0b87218041c6d060cc0261d1c10c32ea1a0136e071f01d46ac6b01b3b47156733f36136006b9d9f4be8cf01baf36536906db4dac1b6f001bfbca8d96b05785fa83bea1f65ac106be01ae47ef06cb7fb6a4e4106bc4d9403b6a1015624f61a70ed8548041c29 (cond (Nat.blt j 24) 0x13ab0c1cb876e00ca8640539c8c01a6d06aa01a6c016b01d2f00ec86405972e4a81073ac01e93a42418b862c1e41bc6b13690028c1b6a066b1dbb64e81dba7639047d92effad94a4100edb66045764072b81c7007c0c1d270a157600b932504d8c1dc6f8300d94dfcd8a192486c11bc01db2a0e815f94f0548321a040777fed952904d941ca413706f851816f419af7e35c8bc1a3d1abf986529041d95020163b060b031d9520136ddbaf98b044d01cbc073bc7a86aee1764ec12cdf85060e0407206ce4785db2e8e811bf064b018ec54a321a0403690c01a836e73a3fc1ab063a46f46f00081a6d701aad071946a86ec6f000cba6280419e500a63210698f64ac10649019f7367068b801635f0854920b0419fa067eee0f64ac1067cd932e0e8174cb83a043b719201068a319764ac10729c1ca8001803018d0183d16901cfc6981c3b073b01b60070d87ec6f469fe5950e410628c1b7606bf40365d94106c06fe81ba400f98650418e8623503a41ba6ca4d93b0432e90201065c8029904813c03fb64c128d932e3a5ac1073847331008632504cbc3863d92b0447ab070b403360679dfb5906482c152900cd418e9062b4ccc18b952846e0639c1970067dc18ed330 0x6196a4ec1063b5a88045fc81f41d3c075bc1935288fc1bbb06ee41bbc3e1220070f419fc063b01a2b6a1523066bc5ba921090418b8653a92b0419a800a654204196b0194e486c174a921a05d294c681069ec8e819670708802995001074b81bf906ff800ea06ec61dae4ec11f576edb3a04036e4c41070a01bb032e652930b045181962073deeb655281068841960067f4ea9069482816ea0f00060e306ea87bc18c1bac074fd524c8681064901cf3678749321a072a7b4ec10e874180419fb066bce908f1b94022a06e981ba406e9c7ac19e7062dd9b07b019ae0b80fe87480403fb21010149438d6a56a81bf8067a419eb5e22b70be06e901f05e8bdd4f4190a0ba07b00a8761047a802ea18c1073988fd4a5dc81b3306ac88dd4a81ab9064dd9fc02195081260060fc032a590114377c073981c7b57108795e8c476f2e60019bf37b6b5574062e55d806aa634748653a04d88788d800074ed8c41ce1625009a87976ea19641069dc795dd5c06ac19dc18687839d952011e600b876505d73d4e7062cc18b21aa0cb8638069f2e1a812ce9c0218c8415222429444af00ed964041a370853ad066068fc19c1cf0069073c41a80072e41a6f76f4e900d9c7f81927))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1101924081c6d072ac1d35431071a41cf9530071d13ecab08c14d01cad072f80723075f419fb081b3d430075bc1bbd06ef80075cc1d74075dc1d7f06bc01d7d001bff0ca6328050b41d31075c81c69075f41d7a134018d019eb63625bfcbd8addac47081a2952b23b071952cc1c7a012941cf84b223b65a942a052cc03650881074b41cb6ba6d42b0402988481004f0036e4cc1072cc1c3e072c81ced52c071a1780000542160419ee2ed075c08060bc1d79073c81dac084e44e819a51c1bb1001cef37606a232670181bb006690029d0841164ba4d32b041a65081d24788cc19a80699c4e41a6906a001b2ca65d32b041d63070f81d6e001c3b074f08bc1b2a075ac1d62075b401341a53e71376bc16512306fb41d6c2b1075841b2900f941c65068d81a386a01a1da4cac112c629321a04b8c39d886010c8651805ba92001bec22f230854a93b041c2506fa41a2b063ec31d4c2010e75308044e03b61d2016ad066c8039d9501f965329048ac1d66075e4306006aa40321d94106b841a3d00390fa41c65068cd4adbe01a6074a321a0419b614ad81c290e787da65a0419b4066c214f64ac1066901a3306c9d4943fb21201066b54980101d3600ad81bbe221222 0x4192f06df41bac0edb54805dc01a3a072e41aaa06ec88edddc1c770708c0372a1c106ff1dc0ea81df77e70618c00098637049dc2fc1ca177400edb840432ea16011a976b6630be071ec1ce2074fc1cec0a34ac65573d076dc1a35201cb418307180f419b12fc1b3e0ec8718041c3200a84a882a4c8601071dc196d069f5189c88a881a6416e076f43a1d020106ad81def763072a5d88017b27e27f071d4196b069edc801d81cbaec8f96b041dac06ad0c841da9072a40064881cb6060f1ebc617927c27d065a53791f803e58d41072dc1daa2ff0729c1da7076acac65d93b041db4076cc1dacdbaf93b04c86a42c106edc01e7429179071e1bf999819fd6681a7076d01de721ca421b4067801d7d06fb0000ba93307f6ea4e4100b9636052bd99c1c23076881da326c00dc867041dabc65d32b041dab019a1c8c5fc69c1daa00b844981cab0c2071c18f8c81981aecc068cd4d49941c6f4bd0729003ff071fdae8bfc1c2b071c41c65074e41c7a067b5ca41b29071f81aa5005a9026d26e071c1952e4ec1064e43074dc1c7c067ad0cc1cfb06c9c1c6b06a8c1ca6070980076ad8063c41ca5060addf87070a01c6c2ee46d26b26c562064e085d4c2810769c1dba) (cond (Nat.blt j 28) 0x1079b407e9328072f8ac09f40078f819eb067b1410014c84814b27bb00765360419e60108472fc2f82f93819f006794ca54c2816e24f9073e1de402594dc1865b93b041ec36195201074c01abe378074801b620788002994c410788ccd42881dbf07a06dfc1e2d078941e2c001d2707e072d94864c2c152d072c402550941061801dfd1c1ce506be41ca00739bfae54e410cb9728041d7a06efe1fae5a810e872080402eb2ec073ac19b876d0a2236e594e41075e41df6071e88981e66077c3f6594e41070f81e2606aa41e3901fd989032595201071b81aad072d01d3506af1d99d9c036e5541066cc182976876907d005310705e990854c2c106aedda5d94014c8401070e01a2b078c5dd2e5f58ec197b532a05dcffb2d4e4176b97cb52a05daddd8006adc1828521630b041ab5074e83b595201987f65b0661d8c2417e85f607185f9c1d294ba0729c1d28066c5ce8182a07492e5758ec17a87b07a1066980076b0de01c60659432a0418a90096525041af707584025d89c10098627041bac3dccdcd01cea52f864963b054b402a58c8164b963a043ea58e010ca963805cc4186f00654370401950c016ab06bec02994c010edb6480402d95001065dc0150c5c1 (cond (Nat.blt j 29) 0x10075320041977873961b0440629ff5948641db65219041deb079dc0064b02a108201427531a0509cc42810698c00ac0a6078d819b00085425043061c19f836595201073a018ad074b81daf060b4182b060b819757e1065a4183107ac43e01c7b061ec0073a018887e2079b401d94d01073fc1e68b532109041cec683b6d4e010718eea3552c1060b03060a0182543f060a401d9088107aac187b019f0b001d6f0704c1d92c44074e959c207ae8ecc1e3a2750713b517b177036e194e41181a2f5370259764ec1381e360086531042a194a011b6f9865390432e14a01531001cf0078e41cbd072f8c073c803d50d41070d401d0c881987f54b042a50ca01064e14b12f01a245bb2c70cb8328041d2c101c74b8d963a050f01ca407a8c1bf707a841ea60cb9628040075897fd5ec1e29001d3e078e01e2807aa00073981e2f072cc1cb4073a8192a064ce19254ec10739e61fd4ec1075b16d179d49329f552c1067eee1b54ec10c1c6b071f01e79db86509041e2107a880072f01c6a573162078841c6d012c01d3006c841b22191dd9d41daa4b7065bc19707e05a11c1a6e00dba55042073801b7006fc01baf2b2078ecca81e6e0019f2071c9f99081fa8183d 0x1008bb6e19464162f00a864404fe1a062e36e54424107d86132e4e81842951b0432e10a010ec842806e1354ec1064ebf54c8641064e00077d83dc1db59653219041db50700630076524041d8842014c1c6ed965319043d01f3807cd8032e590107babfad94e4100eb96004906700b9535041a0192807bc8becfe96a048fe9321907661d0a41748652a06197a4ec17ac00ec8660405227a107421080765908641d95421904f060e018fe247c0380a07cbc03ae61011c1dc3ae18a01001eac07cb002194cc19865319041cc1e01c96a48acde032e18a01862931b046156d48425310a076e4c4241fd9310905dd01f20011341eff2b24c1ebd018fc895099ff81dae07aee6150824107aac1ebb07642080592a0ca8165cb83a044008079f81eba07bf81e349865219041c3643106b40a57c67036b118e508168c1bfddb83219049b1d72e0e8103b64c8641fd93219041bf707bcc9a09b400aed96521907658c864107bc087ac7636e276ddb93219061b2e4e811e165cb93a041eab001a65060e4183d651d01ee007bc41ead1b20a8010c0187d6ab073d8a89fb01aa9074f01d3d076f4183b060e7fb2e1a4106aadfb81976060f81a650752108041ca7076df594c8641)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x100db65707654c8641db53219044d4c43729dee1d254ac10a90c19bb790066e91a01e3f55086417c3f01cc1927074076001fb206a881801b2e061062063077a4307ec01de50a807667c06400fd65504e800076f419832a59201060c518c18a5db64219041b0187806e06606f064881c41c819ab066a6132d4e81066a41bc0063e418fd1d4d01fac062881a7c06cec1b2707dbc188f068f01a36070066a419a787cb53a0419a70719800094320040250c8810ba00b943504f063d018f852f10207e9c187d069dc1b3606c8c1b2207da818ca068dc1a31341ac1c620668819a30019ad4003f65541066ac806906c801a35068bc007ea4cec1f3cfeca869042e81b3206bf83076f41fa387b953a04c068c8500f07c9e9f2e4e817e9582a58c601433327651a05c068ba1ce546c1b87d63b061f2e4e8106aeff58c4241070d4ccc073f076fc183b0074324041b45065fff65946415b7fd9421904197c42a5f7fd951090418e954ec56001f740699032e54e0106bbc02e5944100ba86707fb2d96410769cb07dd41f280dee41f6e2360662320ca642804066c074ec59032e58e0100b9640041862db96519041835428651a06a32d92812818bdb84d63b047fd63219049320 0x6a3b25a81015f0bfc3cf72e596414357200ea8648042a188201066a03dc1bc3e0032e54c1dcb9519072e7f56c1065afabf2e2812049421084201dba74290612e58a810fea7480772588241a7ec96a040401dba87b964a0419780003fb2d411680432108044ec1e310ea069a41fb606cbe614c86419875219041dab0eb06c00db963041fa707f8c282707cf01ff612b07cfc1bbc065cc1ce907d80eacc619681b8a0a0883f6592013b407efc51a106c067439c6fd95a05932e4e81743f190a010f306001b9c1b79db8621905c74a862a041983c1f642951b04000fdb9104d019effb2e1641987f96b07e6194641f98742907e6190e4100ba85305294399aefe6144241f964219050aa14681bad964a041de70032e14e0100db855076e14824100b86510540791c1e22101f73168078baa2e5528106d8c1c0193b1c28c2f212e54e8147a0a70720a6000254c8c13c3c8ff0415d2a14a8106cfc1f710b8141e7318fbc013e1c18360f053316b66306b064d82dcff828c288634feae1b656c164a853a041b3c07dba61908641079bc32d90a013ea004f41ac1b3907b079471003b802e54c41b9f953a04cd84e803f655c16b006cd41f44f0006ce819ea073b419eb) (cond (Nat.blt j 33) 0x10a1ad3181b6a067a87d43b2612011f75800096530077254c641fd653190419e606794000a43240692e1ca81a4b873a041aa106dc47b47a819e107ca019e2511a4b952a0400ecb878043b2e1a010ecb8480403b2e1010ecb828041a2206fc01a2177300b984205b0a0e801d4c88106896e354ca8107ea87d519c1b37063a828ac0ea6548076e1cc641181a3726307ac01a3607bd819f5067cc78e1254ca8106cdc707eabf58c824184b952a046e819b2dc952190419b20372594e4107be372e54e412419ee067b01941d391bc06732e134cac12612d94a81d965209046ac01d480811b20a87208041efe066be1f24ca81ec9fd3b0406c1eff07aaf72d94e4116c954d32b06a3b2da810ecb6480459d9b8f07bdc19a84592e4ca81cb9fd3b0401a80ba07fe8668350807a841eb3137164074db842190466028730019bd066ec19e11300a807ac5c13500965130618a546c1077f153c2870001e75078a019b8066f80060a4ab87d54b041841e7d0b6dc96439044f555c3a990a0106680f0ea8728043faa1e0187b642a07abf2da81dcb6439040066c019ae077c45ff65944241427510a0401323f6e1d0a410084324043aa1d201077e03f41d450fe20e065d372588641 (cond (Nat.blt j 34) 0x12b107ddc18781baa7b864a06e9f552c10a2b69ee59281a7b954a04888032e194117a0e60fa2220ec069983ad90a01b8ec96a07adbf56c10feb878040072801a77069d43b83ae1d20100b8744041bf41fd00b8640042cc1883bd1068a828b516f347b0906507ad419c3986ba9ed94e8106df4014c4041066071884065fc1dbddc8751907721cc64106506ec00d98751907661cc64106206eb4006aa4b962a041f3306dfc38c6fc3a41deb068d43fadd201b7ec96a04007adc1f3c07ca41ba8c87d53b041ba8076c803b26101065cffb25964107b9828f2068841ef3001ff70a01bd07ebc1d81f6d2642b040e234301f7932f06eb050a3e772194e41d986539043b219201065b8000ca863042e3fb254e410828665e30689019fd0784a7077076a400798e1f254a810769c19692f44a506bd003e594c100fd657041df900884a1f9a4b652a0405b9dc8753904196307684006687721d4a41065841d7f001a752a1069d019e4072841f34067941ca40679c506cb030a1d01fe6087ec440007fa01a6106dd41b7a28bf419f207f9c0064cc7e8e06e842908420106dc01e7f007fc1e70dcb6519047147dc1d41b7e06ce0606db8290c8201067b4c9d44281fd65109040 0x45d43b2e86010ecba48043b2e9a010ecba780403b2e9010ecb98806eb59528107eac293546c06eeb6e9d8a41068f772e5da4106ef1116e7a70a09c1df8077e81fb1bad321a076e9d0e41065a81fa8070d40354c9c153d073f8a073a04d81abe101b2132d06c801d2d07f801a73077c03077a81cf806acc1dec069fc2dc1aa006ca37254ca4106e881bf2001be7070b4606ff41c2f004dc1ca8dc9632904193407a842941ae85f106f9440a38c1ee1079e81e61863952b041beea4b863a044dc4e41aa306016006413e06fc84e8006f8c3d83dc296d00b8642041ea5001f71066b81fb90688e1d258ac11b20b8064b81e7b067881bfe07ad81ebb07aa828bd0e0090a81bbf06e841be04c4904e805ea07795e852f4197a0ea754804197b44192b0710a5a000b4dcb876905b07db04b04086b028f207ff0c89cf43001fb907e9828f10629c1fa4481f72006a959028f007f91cd1fc54b500a2f540eb00e2ed1a90e126f0a3bd3f889cbe82e45233131748632a048b41a28066e8296200ea864041ababf66281244c00231987421904d06280029d09010a74208043a9d0a01067cc19670a72108048d019b20ec8728041921a7ec86a05ca18c681060067f429370028bc))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x429bf0769c283a0a6d81da8075902923076a81aed0a2ec28b732107ca01ea40a1f428ba069876e54c6413b4db952190402e98cc10753108049b01f3a72a631a0421c84201001b2e06cc81b330a87408041b3406cdc29b500754020428ae0a6d951884281074e81ce7fd96219041caef987539041ae106184193efd96319041915098c6c10e10fc00036a58c10739c29a2076b01b27062fc06ae4f36ed9654219054f828ec0a1d93d03e01d32079c8183b125068d1f0a1e4b9406542109041bfe081e316ab4f0073994f029760a1d13f9ae41e7042f074901a320739c182f001ce214286b083b8348180006a901af30a6a41cbb06adc192e061d0283837b068981d22003b01aa8072e81d610a6a01a690679995358ec10f0064c80078e019fc081e3106ad03a81ee601facd5da6e92dd4e81074f5d281ea4061132df656c107be43b2dd201071ec0fd95329041f200e6073e429a00698419be301cb506aeb2e7f5ac1064b6a3b25681a7ec95a041c7f069945f372e14a411770002594c410c0370078801b65001c67070981cbecb9d65b041bb5b9c965a041cabfd65419041d28077f01b3806abc39c006af01d950a0107654380568c01d95101072a98a128028bb (cond (Nat.blt j 37) 0x154cb63a076d8c86410648c18e1dc8631904cb1098c4281001da006ca01da30a3d8021950c10a0c463e36fe563098fc1b7b7bc42606de01c41b7e001d7c7c1da20a39c293c08283b0a2ec18e7460001ee107af81f6506deff6ea4641078a1952a46c10a5cc006a00da967041da4da65439041b600a5c0b069ccce87fbd94c86411fe0749829213ea0c29e80a7a429f606c8429f4532961b041ff6001b6a06db81b6b06dc4182e0a3b01830075e41ced07ae41cf1062881cc1a7b0a67f1d97f65b041cf5a4b752a06eb65d28113f13c532610b05d0a586c1fd961090403803f6a541201b6606d8c1b641bd06d9c1b6c77e0609829ea06bb04c84c01da532e073f81aad079b41d66a7c865a041a2906cd759508241d654219056b028fa06c8ccc84d01a7e07b07f13b170dc852190692e14a8117406916217106bb8ec95a047943ac7841c790029b60758829b70a6e07076b428600a7bc1db006bccca4c9c20a7941b2f0a3d81da30a28c1eb907aa800a4a029e2076a0407aa41f790a0cfb3f6a28107adc1db9a87d63b041de52a600287f0a2f01a630a3c85181b2b0a3b028e907d8043b724727220006aec1b2a0a3ac28e82429b10a6c829b3074fc3b2ea201 0x4eaffb64c6413ad2e6190c6412429eb76ed94a040db8654904fe883e00cb7528041c830a7a81970064f54990c6811000a78002e9d4016e50a7c94fd9431904e90150c4201001af4875942b0419ceb8cac29bbba7d94b05b8019e67ab001afd7ae06bf96e4fc02a19420173c06ce029f10ea86580403e5d9415b846a659210a0429e9ecaf98b055fc1e360a4a403b2e80100dca67041bb6dc6543904e00dba7305ad82a3600dca7705de029d50a010a75408041d7a7a70bc0b43a41b31e010e82dd764ec10a4cc18700f9ecbf97b04006bb178c1af70ec76580578f72188641c75d93b04de03d06fe92e18a81cb8d96b0400a8f429a40f3067ec03ae9c81063b029286bb00cb654041930064c4812d0a99d7e803fa9d0100ec654043f9d520110df01ab75b7066f0ddbfae4864175eb93a0402cc2662673360ab35454458d84193860700707fa0de0ca0b24997fb2e46412653340a92dab044a66aa54cb93a07b3f6d68140036a33d5b84c1933db8631904006ab419b236875a863a0418ee00019484c1652931b048ec8f0cac2801d5082016a20a854280772150e41110ec26280628c287307898d84ee99f800639e18ee46c133220016000ec854043b150a01)) (cond (Nat.blt j 39) 0x42a682838428c29a827d47c0af06ec80372d9c10aca42a3f1ef1c19f30a9b0df3719086410fea75805cda9fb192810ec7528041a6c06de1d32e4e814360019ec86cb94a046241f428d0e803cd8c1c463e8073801dfe0ec652804fa02ae122e1aa0ec8628042aff3fd65cb94a050cb6e50c6413fd07c005060d069819a00abf0296c060d619650ac142ddb9421904bf1db2e52810a8e400a8cc183a0eda758042ab80a40ea7658045eafd97a043fa99601001e6f44197740000643200500a763280418640629876319041971a6ec84a07721086411509429484201758432a041b3e3fd064b02aeb208fa96e10a81065b402e70640a7520807650c4241526310a04018196907c0ecba58045ba96e192810a8c5fec2aa432536e077ac1ca20a764280418e1d650ec1060d4fe5f70062b7390608dfac29fe141a38077a031d4ca013f70a88850c26019a8065d50c5d6800a4b8eed100182e6f9064f81c310140a4b01e387303b92fe2ff3c182d064f41c306f875cb84a05972e12810edc758043b719601143b6d96016e30a7dddb2e1281b76d94b041a040002dd94017bb0630a9c3b3f6de810ec64280419319364ec1c76d94b0429ef00ef1481f9cdd839d94a01 (cond (Nat.blt j 40) 0x14af5aa1e112207813316216a644e829fb4a90120a7d95dc71e00a5f02b27142a630a8e61d6e52c10aa93f6ea5241fecb949042ab10a2c829a7260001bf106289ab65950c6410a5ec19fe0a8c440019919418a53f94a2874b93b0401b823600754240401d909814a44340c4dc1fba5a5072ac1a2c0a7f029a067a0ac818aa4c68157e57c0f60aca01b003029e50a7c57841d0c42010aae032150a014690a7e01f6b061c029fc1220abf1ed4037215417b2c54d93b044a84e400a9e9ef832e1c2010aa8a1e4842810a9cb6ea48641865a94b042a24874a92b041f680a6c02a2d4354780a6f99ec6a81c7f0a8801fae0fa12b7addba9319056d829e30b85428051b0dd5ea40774072c02ae253b0a9c829fc1029630a590cea61950a410a59402150d4106fd90841b3f079a41f2e002aeb38187f06dd81afd079a019a6067f832e942010aaa41f2c07600a85020402a14881067de1648428106bed59bfb648641067e840a69419b9f98752907e614864146b0002e1d841b86d92b0419e67bf065fc61f8060ec2c11a0029d488152a931a042a710a30a7ec19e3065f800a79c2c029fa061900150c901066a8150842016317641f306766c06ea19fdaf87e02f83b1d0a01 0x10708429f206106e9c1a4f9854219047c88a81ce407ba82ab2476e14864107180183c0a8d81d620ec8528041ca41b7081b3e074b82b630610738c000a8544041d34102ae7fecb619051e402e584c1477191fc084cb63a06172d8e8147d0a853280610a586c11e0db961090401651a3281d230c1c7f0abd018302a4064fc2aa52e2072b41cf70739c3b29ca01071b400728cc0aad42aa4106881c6506cb14a41bfedb963190614a4c6c14b31aa001d3a00ba855041c7b07fa01ca70ca542804032a5501002b2f072bc29ff852961b041b240a881484198f90032195011c1bf6060961e58c681879542a0503f72550e41543961b041fbf4ba00cb95605f16a7f417a28e42e07e8000a9d04073989cdcfc00a8941cf80a39169c1cf100a8751042b250729429f5072a030a6a822710a8e06e82aab0aaf81ce40ade800748840150a586c11af0aca82aa2021ed50a8114407ed92c45885c858c6b54d63b041f77438002a31066bc2aa4072f40073ee1e950a810a7fc5c01fb206bd10d41f740aa8bb3ee968116e16d01ad5c80784de1d57b723073941eee1b10ad88406fdbb7f6628172b0ade029ac0acb09943b21c2010aad550aa9965c2a3a601f7f068902a6446c)))))) (cond (Nat.blt j 61) (cond (Nat.blt j 51) (cond (Nat.blt j 46) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x14d5a04f44d44f9ca42b761a6438005c8af8afc9b4b836e9952411e0065b0186b0769c19e81e10eca758041f3b631db87549045c8db4e94bfc03b21d0107ba8790d0d0bd5851481df02fd50bfc2b71dc8654905407cb46bdebc1bfd2ff0159c59059696d90a81a5b742a041ab0164161b7ec84a043add96010c197f0a988fac5a8f9a9fb2da813e9124002b6906aae9db212c1dcb7649044e84cbabf2de8113300196a07dc01cad1108c4edd6190a8113906a9c0321914113a13700029d49010ea752804bb003aa1d012e512c12edba7649042b3ed9643190772190e4117b12a06fa5decbac0071e82a24064ac1c7b063c47ec1d3a0ada8433c4f04a4067c13ac2a6e52ddc93219041c7752b0718c2b21d324ec107284af41c350aeb42bf92a12a336c070b5de06a06bc8ec6b402e00075426054bd31342a122f2a30a0b819ab406943a950a010afb01c2ad654319041d3500cb963041b75dcb9619049ac1d2306da82a660ec9828046fc2a81f751772d50e41a8ecb5a07abf2d6813ac029ed50a81a8b542a04ae02a084201872961b060a54c6813a50a98c9881b2606100019509411f522d0aef42b6406cb8ac42a3a4f806ed1cfd3981eef98753190400af941eb5 0x106f9c2c3557a076e01a61076fc1fe70ace8000fedc4049881c300f226907fb0e079c7f6595241074e819ae301ce80a9c81ce9269076a01da9071dc2bb80ada8253e4f2068f82abc57706f9003300725a0081db407ef4a802be90afc41d690b0d428270acdc39c2b3a0ace42ec3900076e81be30acd46088d07d48cc1bbe073dc2c3d0aae01bf406f88ab0bc41ce9079b48f96ed5a02d4007f0a32acf65421904bbc298aa98bc1ae90acdc1db90aae01d6584b963a0616e58e81074954902a82ac9a89b0007cc81c7e062ec1d30fd6421906ea3592c1076d0207d2a607580a942ab3076fc1d223be06d8d3e429d48499c2a09a4022c22b06ed81cef2a4072a16cc8d94fc2b400acac2a651330aca44d02b27066e81c6c07ea42c274e91bf5761b91bc17e0adf01f660adec19760ade002680a5d5df818c2b2a0739c19740a9904c81cb606aec2b280afb84cc1cba0ac98c954cc5b42a2a242c3d0798c20b0982b205f80adb02a710adecca80076a03f6a1e01076b819a863928182d062d0b0ade47b82b6a1829e35731375230ae99d72a52810ade52d04f81d301b9074914e94e02a04f02a148201283074994990c2810adfd6a800a991c0aef41b21001ca91b7) (cond (Nat.blt j 44) 0x418e60a1e08d41b2e07dcc1aa47ee07b9819ff187001da32eb077d41baa065955a8c0659019b90b1e028773403a619415b10b19029eb07dc419690ad95f8418b707eac0294c90107f842ca4875d93b046d81ca806ca81fb447f5707ea07b881fb6c4d752a075d7a4ec1002aee16e064b41a7d0c1d7d2e507fe559051819b30aecc58372e4c6415ab2d9f82bb40ac9080acfcc6f71bf25bf419630a28428700acac287c0a4d828aa0a6e80069c42abd5ae5aa0abdc4b82b61077a02afc0b0841b3106bb0196b0a1bc2c7007ea818bd0b1c95888b01fa4001f6b0abac5ac847a064a81cb70aabc1a7a064f15859524c6c1f9654190419ae07ea82c34fd95439044e96a96982aff1750acf42b3a0af9c29b50a0d4287b06b8c20abe01ff306cb42b2b077902bfd0659c2c6c062e42c6e22807e8000aeb21d6e4ec1102bad1b814287a0a1c428a384a532a045849064ec286800196a075941db406a802b750b1989075e02ae70a1801fef068a94b82b622b706fb42b680edb848042baa0a0d002ea10015aa84a752a042a2484a952a0429ff0a9c0025484c1fd95219042c645a057c075bc282e0b1885ac9c028330a6ac6c019340a1a8287b0a1844ea95364ac1002abd (cond (Nat.blt j 45) 0x41f20072e01ab917fb65da41073e81f2c00d973604035cc8c107edc1fb8001f370a0df13660a81155fc1faf066a55e3f94c82415a007ed61ca546c1d87e53b04188007a8c1fb1829651a041df107e83b5944241077c50d006aa0ae9589d92ef07a802bef37b07f842ce42f2077bc33761050ee2c1ef43ba1cc001e2d0abd82bee07f802ce30ae9182ee00a95360402e14d01a7b853a043a8b88bb8ed83fb2ea0107bbc70867152f007ca83010a4d390d9044042b0c4320805807ef970a0971361ce810a0981fbf001de62ec1cba82abe0003660d015f00098323053f82a4c820100d953404b981eac2e807784342a751a04b982ab82e400ff82d0842010c421080692e0ca8100b4324041ff8200070cc2b7aba7d93b041dbb07fd81fbfe65321904adc507a8ffb658641076dcadcca9d4681bad953a042a76001ef307bd01ff307eb01ff6c4d872a0661cc86410e70a7320807b65842412b5001aa20ac816ec1c2800f0a0841a60072982c31065ac2bfb241aa1e987429042af15b9062c02b6d7e906bd819767ea07fa82cad072c95e840b1fc029d50010a7c8287d7f607ee01970f965409055bc8106f929c00aa80197798632190400af841aa707eb8329d4a01 0x42d310a4c02a3d2c2cee6f9141eef0a2a01e7d3ab0b4cccd4dfc28650753a0079841f630a3f81cbe072e0e881cea13d3a3546310a041f7d42847d0a263d462872931b04287a0ab0a1f3b61d4e41002d25078e828f70aea81f210a3e81e3d6730a1841ffa0b4bd9d12942c3e0b0f19dcdd59e57cd7801eb807fb06bc02a1c90107fc01f21382a1c4201772073d432d086010075100045ac18ea47b06607dded3660a81001b6f076954c3694c8641530dba5219042ab90650a1801f77064302d27dba7519056817d01fb80abfc55ba5b300a7322042af500a83260420acfcd0abfc05f53f91633702c007af938c1fec078b41ef5cbd984a041fbb073a41fe25aefed6519051c01f6c46fb4d983a042a0c8201832961b0401a300a975104282e12500a8526059101c7f0d7b0fc04e8d9c207ad81fe4078941fb40789969c907146a0ab9c2ae9013b96b42a3807cd42ab45a64640690754293ab0a1881f29073841f363800ab841fe307f882b2e0b3fc2aef0ac80062fd9f653a054f41842ae04370620ab8d7902ae5cb9d53b0430aac16881fe007efc2b2b0b3f020abf42b300abb02af000fa84d040169d18c1eaf0a75108041dfd077f8043c061a4b932a04e882839))) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x42bed987e53b042bb8073b51e02ce0430076942ce307eb01dad0b407ee42b766419fd0a39c1f250a568667b44566601d842bb007b942ca60a1e01d21182bab5a20b0f029e20f03a626ba8b853a044e99e5ad56a8b854a042ec6f02bf607bdc1fa90b2f41da2079942ce0076a8ea963ac5c1f46e87ace941ca8382b660f107dc019fa0a3931f610a81d84e63b0400b1f82e14ca01075e01c2224806dec1e6f0c74218042e108601006542704021d09c13e9425075e81fa17687630b3c81c3c6be54a852a041ef9079d8296d06cc41ce63d107cf614e582c10a7dc1ce707d902c7100f90d941cef0afa41c39077e81df9004b59b1abc2bc1f7d5c2d6d0b2c41b79075d82cb406a881e654031c842010b7210804031d0901101cef3b907484ee9306aec28b5361675ed8543904786df614a81001ce807bc08d01d7562be654219042963072f261f996c1075d803fa59c1fe632190765798ec10c2e07b214e586c17ff0a7802b650019e10a2af1f61528106c8c017f382ec2d01aaf0a2a45669009310504018c4041073840258c0810033a9079a01cbb3a006cefb614c64100ea0ce4cb800b1f0bbc5e805e90b4001e3e07abea2e1d2810b87408041eae07acc1c6337e 0x440aee0007ef83b65d2010aecbf65cc6410a6a82bb5538011fc2de80afb04d400a974280419793c207cf01f6007d8c2bfb0637ac002db60b6dd09c30afec28220b5c02bbc0a5a5aa510afb8193e0b78c1afa068c2dd358ec1002bf807dfc29670ade0e074a42db907bb8f0a6a42baa0b1ed0ac2cfc0bd282cee7b647a0b78c2be70b49c2de1074982be4429631a050a5842813edfed631907fb58424100a5320041d340aeadca94c681ba3d61b042a3942a310a0405300b39c197942066b0768890ed972804006ca42cf925df82bed0a4f01f320b8742804021d0901fd97439042da60b2b4ff4752b0b38802a608813fa665829631a05ca58c68136e365ca81002d6b342da10cba828042da30b69020af902b760a4cc00af919882872382db50b4e42ba50aee1167c0a4c99c82bb7b74d53b050dd946810b6a81ae1084310806e9f58ec106cb8c5d9428182a731a075d394ec10b8210806e35d0a81001efa5650aee98e02ae3102b7b069898e97f19a19b9bdd9bc1f2266700287d0a4891b41b6106f075cc1b801d0c8011b60adb8286d06cf8807ac82d3d7a35635776360ab842866d96fd5b042da8a8b964a041a3efd95309058d7f94c864166c0076504041efb) (cond (Nat.blt j 49) 0x10028770b5b45882d245a20b4e5dc91c9af4282606007a0b8809b01bea0ff002bf40b3b02bf70a4f42a740b59090b8b07b02d6c0ae9f67fb5a8116c0b4882ba00a2c803b594c1060802d38d65fe3b042bb10a4a4186d070b02afd0a9d82aa207cdc28ea0b8982a5d0601d97e32b042df7ba7d52b041fa90b89c2df984a721a042af60029ed0c1f790a2f43b6a1e0107de81f7e07dfdac4182a0a1d42e224af6e60678459028bf0b88428b8002df20a5f518dfe0014840c10a3ec2aa40a7d82dfb0a9e42dfe0b881d9819bf7e70b4d42dee00015084c114bd54210905fa02bb1082c3207ee429a10b7cc2be30aaa4286e0758180b0842be44b40b4b000b0c82e2307aa1085942c1002c75075fdcd51a41fb607a9802a590817bf6ad0ace028bd0791e30b6c428670b6d1da42bb4fd95319041edb981d8c4201482bf10aed9c8819aa842931b05b84207db10e02da10a5e82bf406206984196f06a06cac007dc8781b881f73001f2239da1cf82baffa64219046f5a9c2dabba9d64b041faedba6519041efc07bf508c2dec0b7bca66b7375675610b6b028bb005310305af821cc4201141db70f00b4c020b78c1bad0a2843b8084a652a042ba56b80a6bae365d28153b (cond (Nat.blt j 50) 0x10050b4f8087a432a05ca90c6814a5002c600b3d4029508810b88295358ec1077ac00a6f429be0afb82902aaa075fc29ff0b0e42c3a0b4c42cf14a1075e02d724650b5e84cc2a01e81f02d37076bc2c260b0f41f41d7c0aad81e41fc1ec1f801230a6f42d3007ed4186407eb8afc2e2b0b8e01f630b8d91a829fc001f31736633004210205685ba44847d58981eae5ae1e60a6ec1f644e00b4fc2d2e26e1ee07ecc2d775b867b0b8a828f34620b181be8e887b02a20076e41dac0afcc2a330b3b9db82a3f0abe42a6d0adf404e30a5b97142c6b7fb0a1c1ba42b740a3e42d42e3c0b7c1c99b882e1c8c30b0b01dba0b0c02c2d0b0bddb42c700b8f5cd1c9d8c5680584481288456584b932a042e284e61ec06fc9ae4006fcdbdc2c3b4a073262f4f984a962a0429b70b8981faf06fc1b8428ec001ba00b1981fed077ec2e600a6d42c340a6d82e2707cf029f90b2b02aa60afdc1f3d0a7f01f3e07cfc2c72063a42a2e101f610a3ec2bf800a97440425f10afe02e210a6b02e2207eb98811c82e250aaf98b000b89d6c42e231e706fb42d270a2984b80067e0477062a17e5fe0c20b4e53942d261e65b01e70a3ac2be76f243a076907900067b1dcc1df507fe02820 0x43ae14a01078f01e3d002d76215430a042d730b7a8057aa7c964a054c02e2d0ba980061c829f452f0b9ec00a2ac03f6a44100fd963041f7300fa9670460654328042d6d2380b5ac98c2d69fd9642907f65902410a7a4eb9485902c10b1a8186a077e149deac1bb507bc029ec001efb0b2982dbc07aa8026190c10ef0a7ddd06dc41fbb0b2901bab0b5f0b0b4c8a07df81f7f077c829a30b75328041f7a0b9c01c6d0b6d02e6e5240a8d0186708772313b0a9981feb0abd004e5122076d81df522207f942e620a7a82e65062d02af7071b42abf0abe43b654a010a18edf654a810b79c1e350b5bc1bbe00a9212041de4219630a041de10b5a0007d902c6d082e3d0b7f42e60060a42af2001fbf0b6c01fe6077bc1f6f2ba075d800b38c1d330a6f4183a4e0060fd3f002274500a227b067e9ea420b3881dec4b607bcc2e3a4b713007ef5dc81fe4077b4afd0f9f941f21001de707dc0207ef01fe007f8c1dec0b38c2d3e2b107cc81ae907f901fef72a075cdca4addcc51dcae11e400b8dc2e380b9942e3b07dc02da90b1902e630b390d2ee0b7e02ce243b3282e83271c50b58c60b1a42a2feda420904a06ed2e97692c12f000cba54041ab901c95bc81fea0b04a9)))) (cond (Nat.blt j 56) (cond (Nat.blt j 53) (cond (Nat.blt j 52) 0x428f60bac4007fc401d94c81060c02a3b0028350a5e4abc283c0639d3221202e230b8942d3e0b8982e70071f020b9e82d2d0b1b4297a0a5c42cb90bbb41dfd002da306ef018a3565062a42d620739192a54a810b9d41aa72c1aae0d7d828ef07b9f66084241060e02c6507dfc296506aa82ee90c1ebb001e750bba41e7707ef0187b073aea2e54a81218530a041eb80002e9d9c10a49c20b5f018a2072f41d731000a4902e71d953109042c635a00b2bc28e3002d7906ec81879069f94ec32994a010c1cb206aad6c16c65934cac163f07dd42e7f06a802e6306a8c00a0a020a5cc18f606eb428320a3842a360020a38030a38829390b0e400a8d42a340609c28e6060ac2e3f0028be0a6dd79c1a6f009b94e800628c2a251ee5604ee26d06fb81aed0a0a41c6a0b68c18b406eb14e400728828670b9f81fa90a965180429ff0b5ac282027a0a09c18b2082b31062842a2353e56007ba01e350029b9078bc2da13cbe82e2a5c01948441061e8df03aa14a010b89a61d902410b0841ca10a0eb7258c2410b7fc2def0b0841e3f0bacc182b1c1f2e07aa01ea914019508c14f400542170428b91c2ea1069ec1ca20a8a02e1d06014f70a2c8790047843907cec1ebf 0x41e750aae41eb900fa9740403ea1d010b5fc287c0a4c01876069b4296c002de50b78a19658ec16a307a882a320a6ea61cc424100753160422605b22bf5ab0bbf81c600b8ac2df50b8b82ea70a29c29e00acc42da50ae942d7b3620a1e070018f40b9f880bbf41f3b070fc2a280ae902df40a9c828f70bbcc29bf0658801c840c10b5e82e2a0baf61c6582c10bbe82a2407dbc29b1062f028e60c2daea8b654a0428740618800ba88cf42da00075420076e5d0e41132002e3a0bbd01eff0b8f428710a3c01ffc0adf661f58ec10ad0a6e0187300025d8dc1063f42d6e079e01eea0b5801e300b6881f700690b0c8292f00da9570419c3cc29ed0b9cc2b790b1cb6948424198751090428b90b7652804d070b76595024106ee41c2ded96549041bed321540b042df600a5420042de207dfc1c2c06e06d0ba982cef0a9b01f6e0b5836e90c2410b8d02daf965d43b042c65078e8bdbfb50c24157c875ed4b0430a0f41c3e0b8a802a14901002c64875a43b041e38064a4057157257307dc418a2142eb40a8fc2eb50badd4942eb80c2da806f8418a856a062b82d670b9d89f82ce60b1fc2b6c0b1e42ee10b4876e9d4e4166f0bbac2eec0649c28f506a842eb0) (cond (Nat.blt j 54) 0x56adcfc90818ad5752846b90aef02e780aeec2f310b9d0017d0ca7428041ac60bd802f30064882f2f1b00d69f6d94c6416b60aee02e71003ff6d8c42410b9bc32d8ca0100306bed6882f651018fd1ab001f23ed653190568018a4ed63109045d06a3b65d0e410fd97280400b38418c28630a190e0bc9c2ab20bca02ab55780bcac192d0760aac44dc2a310badc2dfa0b7dc197b062d02f290a1942f2c0b8a42f2d0aef82e2b0fd9528042e2c0640054303041902eae0add450bcd02bbb11788b063ec2bad0fd9748042f210b9a01af2d65ed3b041ff50a1c42f2e0bced6d04b44ac1d3600287a1400b9d02f2e0abd070a1e440b8ec2bb90b2bc39c2e6d07a916981d6c079bc1e770bcc42e2f0b8b41922549630a04292521a540a042e30002bb4074a428773710ae96a6d94a810095420042e3c0bbe42e600b9882e610b9902e63016e02d3f063d42aae0aeb82d2d0ac8000a1fcbe428a6064c490a0e429770bb90297867d0a8f42d390b4e82cb60b5dc2ebe0a70b4f02cba0b59429bb876954b041f0187b26a0a29840b9b02d270b9b82e6f00a97320402a1cc810badc28af0738829f00a7842d2e0798c2f2c079902f340029750b3f98842cee0bbc43e9cca01 (cond (Nat.blt j 55) 0x10ad9c2b2a06000652150428b10b5b02bfe4c2eba0bdcc00b6e82d7b87a963a042dad0bcb96882d3a0ad91dcc2b2700c854605df82dab00c8751042f7f06fb09f050bdbc2fabfecb769042fa800b965304183f060e82d3a74cb63a041cb347f1f206d80186c0051ae7690b4e06e1d0bdb3b58c8641974d63b046e32ff65e81072bc01ef1ab1eedba731905d93b6594641060ddb9818350bd8c2fa00bd989e000bda42d3e0b6ac2a600a58428a10acdc2afa7720a2882d3d1b10afbc1902d31102f640baac29ff2772b2ed53219059f9b9069c2d61ed97319042d620bdf42f70002f7d0bdbc367c6e21a50b4ff6e5cc641036d9442416e00bcb42ea1002e33062c82e7c0bd881f390b691bc8287a0abcc2d3b0aee02ea8202b3362a0790bacc2dee102be30a5a42bf40a4e82be9156dddac1eb5546f94082ea40bcf515b541b942f2c0ba8000a2982ea50b9902df2429531a050e42afa1401818b3062c82f6b0bca4296a0b9f56c02f3a0095320042ea00a28c2ea20b9842def4370b7b02afc5b307ac5ca54c681429310a042af6006ed652190418ae00d65230418ac0bc8c2abe0b9dffb5486410bccc2e7aca7ed5b042bbd0a1f040abd42de800293d0afa0292e 0x42fa100ca651042e32063d418e30a7f3b1bf56c164cb53a055b400a3c803fb2941061b41abd0a4a5b0b8b84fc28be062ffa9bf56c17b00b39bb2bf56c10b38d93294e814fa0b2ce1b294e816bb063b018ed7b25670b8b81bb5002fba2000a9d01dc2e280b3b82de30bdd82ff30be8c2b6f0b6aa1298ca817e6107d109d8c6810b79c8901c34974d53b048f01bc1cfd03b658c6412270bfbc000eda65042fb30bec081ee43b00963130658f546c14ae1418750c2fe0a7b953a057002bb70b78428ad77f329510a04a001f818bd0c2b620b5cc70b6802dbf0bde08076c87b8d071f0e007b81fb47a9201f418bc082b61678102f21002f670bdbc2df30b7e418bc0ad9018aa4432190a017b50b5882df90b4cc2fa00b2d41bbe021d294ec10b6e88902d6e0f87428058802f7287ca96a041dab5fe0b5d860b3900061a42d717b27a61a50b5bf6e588641962d51b04025884c10aced1f090bec46ca9ed5b05efed5109069d354ec10feda78040060a9d32a4a810b7a82cf4061efb54c82410b2902d330b2982d24019982b680b6900329d0810b48818780b3c42ca40b28800a2dc2de1009654005a0a2e029f60bd8f714c864100c54350430bde42d6e0b6ec2a704428b1))) (cond (Nat.blt j 58) (cond (Nat.blt j 57) 0x1142f640a9d4036994c10e0e03f5952010e0a829f20b9b01aea0bdec2e360e0d4382d0a5882eb20fd9548042bba0b0cc2eb50afe82e371fe062ac2c2c0b09418fa07eb000aaa4037195c100da6570418a70ab0bab82e2f065b829ef0b8a4196d0b4916065d819260bad81d31067e0014c80810bad920e080e0669830bf953f5524842814fa002bb30aed42bb628182c26406fe82fe80bfa42feaa64d32b042ca70b3c82cf50b5d82d750b5e8206fb82f700b6b019a70b6cc2ff1002b7f00feb84043fa192010c29b40bdb723fb5a810668c2fed02d97b4ec1865ed3b042d750bfa80065c419273bc1660e0bced43825742931b042bea001924064982fb80aea42dba27007dac2fbf0b98d9b4192e06fbc382e07ff01d2f06f902ff40e56e00bda5ca99468166b965d31b041bf0fed31090400e0ac18260e0a419a70b8fc2d6c06f4ea0819200b6d819220bed00065d13ac19200b395ff18f88d36a194e4106fa42fe10b59000a4b82a6c0bee4196e061ccbdc18740b1902fb3066a02daf00a543504bdd3483827303b29520100eca84040329d4410e1d294ac10b2f82e370654701e845fd40063dc30adf02cbd0b8d82df00639829ff06ee9d32d4e814f8002faa 0x10e1f001020e1fc2ab20aab1f85fac2e737be0b8b8183f060c9df0186c0aef5dfc2aa30afe029f5063f1f882b2d00387f0e18438a00abd366194641063f82b2b0e0f42b2c0b10fd0b4a8000fed960438780b7ac1dfb0adee61354ec174b953a043e42d26002af50f80baa42e6509ee9f91edc2e273a836d7750aed9de120b7a0182d0f6002ead0aca82bb40e1dc40ba8430e1cc20e1d02b3d0f50acb818f80afc02b250abfc006ed4dac3878063dc2b250ac9000b9841929060f82e60063d82b630ee0ac8c2bee063e000b8c02b320abf8e0ac882b3a063d43871369002b776fe0bcfc2bb00afb02b2a003821066a82b20142a220aa8819a0068ac1939075902070942de20abc01d6277f0aef419b00e1d438330e1bc2baf0aba5ea1ff001b80afa82beb0a79819bd066bc38747b00aaa43872077c838711e93194a810a1bf197b4ec100296d0baf42f350b9e002a619810e0e019a60a5bc2e82b730e1842f6e066a427ac066ad2cc4a02af70e180014386d077b4383f0e1b02af60a8fb2934cac17e66a30a1aa93254a81c95ed3b0400f61230a8d82a276a26a40abc83f6612011236f40acb4aa848292e5ca810ae8c00e0a82bb50aedc382b0e0b42bb80e0b82bb9) (cond (Nat.blt j 59) 0x42efe0b0d01fff065a018bd0bbbc30acdc4ebb55086410bba81a200e2d42a2b065b4197a075ac1978065d419770028741820e2d0383c062e82b2e002ee2082e200b89c2af80ad982b381370020e0ec8bc1a360aad460038b70aab02b640acdbfb54c6410032a18a010a5e41db206de0386b0e1a040baf419660648829320659c2b300648c28ac0a2a819f90b8f7fb550241063f723ad92810acc5e982af10038ab065dc1ca64b10bb8019a3565fd53109040354c8c1063b8193d0b5ec1dac071d428acb64ed3b040065c82f22069901d7d0bc8c1976068942ebd0e29c29b7962d31b043863065f819ad0669c19a80669819a507dc41f720e40e0b81ca1076a81c6c0aca01f40064c019f1182eb2063d029640bbb42dbc066dfb65486410a0d82aac063c419770e0dc1b6e067d019a306dc8021884c10e0b36ea086410e2a1d32a0a8106dd02de01e70b6fc1c63002bfb0a7bc29f00a7cc1e29078a829f60e1d93482aec066ec18ed0a6a0382d34283f0a1802ba50828620b98038770acb80142b710a9d42bfc0afa047e20c38c1937064902b310acac48c2b240aa882a7aa4c962a0438a200387d0e1882eb20e0982bec0658c2a780afa42d6f002e2f065d01934 (cond (Nat.blt j 60) 0x50c5bf800abf038fa0b1c4387d0bda69f2e12810a0f0006fe1de1de5de82c23076841bf90e0d0242c72c074ac2a6707aa01af223e002c42a3f4b90a9981af123d0abcc1b4c90da02a63067a01c7c0ae8c2efe5300bbfc2e280ac9419ea7018be2c29ea0a6ec1df507be76ea1464100fcba4047064f01a710bcdc32a192010a6c81bb810d9c28ec0669c19b0062c818bf328510a06a2e54e810a08800bc8019e3066c402190881062f028e80649800e1f02f62066d0186e428531a0419240a39801c387a066c82f620be8c186b076f4186c0bbf85232075884066fc19ee067a028b60def438250e1c038ed0e3b366190e4107ec8017d7b006ecdecc1fb07b607ec429b2009b02c62068d038eb0a6c438e92607b07af06795ec828b37b5002b64071e8f0b8de61f552c10018e0064b81a630bca4282a102bab07ac828a10ad8458c29657b6165075dfb59086410a387b65442412e30ade819a10668802261fb56c10acf82d6e063e5ecc2a330bfec28be063e838660e38c38e2d984219042b6f07ea0197f07eb819a2066d028e5cb8ed5b042eb7e96fd5b042bb4cae964a043290ca01004ec30ada81a3b0e2f43860002ba80aab019674029be0abf038690b4c01a38 0x17b80b1842ae40065436041a2806901cf8296d0a3c43079901e260bfa82ffd0799d3fc1d220748c4076a438eb0638c6064b81a605300abbdff3729d924106fec386f6a853306a85ab829fa0a3f1ff80079cc2aee0e0b429620bdf82fbb0769daf02c360e3a4386c0a6b42ff90a8c81e65068901a3fa5cb84a0418e00c192b52d7f9081ff653107fddab029f80a3e9ff000e1b19914bd8f98f400b1e99819841cafa5c842a04292bc84ed3b040067f57f81869066c57f765950a415ec061d47182b2d0e4ac2e790bddc3929064b02b3ca4c862a0729358ac10bdfed62190429250e3e438230b1802c7f0bec41a350e2fdfa321bb4ec1001df40b0a029bf0b0a81ef40a9cc38f70e3d82936002be90a2ffb658864107bc9ef02fee0b1ec2bef0aee42c220b0fc1ef3725002f250bc9818fc0bc9d4e55190ca810bc9d7901c76068dd1a41a2f0b090287a0bfb02f2c0ba53f0a9c82067cc183f0669c186c0bdc42c790aedc2bf10b0f42bf60050e3c94ac5e159419b6066f802e108811c2bb50fcb4280440a3eb2f65d2817220a9a94cc04b6101c3ad97e65b042b391bc09fac1da80a3dc29ba0aec5bfc19b946b5600038eb0a0f82ef90bda82a670b1c9bfc2bea46a))))) (cond (Nat.blt j 71) (cond (Nat.blt j 66) (cond (Nat.blt j 63) (cond (Nat.blt j 62) 0x42de20b1cd0ac2a6f0e0d81a7c0a6d01ee70bde01a7d0600a6f81aa301de1ec02c705b70e5b82a6e0e3c42c720b78400aa9dfb9fbc2c78071b82afb0bdd190b5fc2d270aae419673838c00a69120b9f42b7a078f0396c0bae81fed0e3bd50e290392b642c7700a0b0bc2925078ec90ac9c29270e198292a5ae082c200a598297b0b1bda9c2a6b0a3881a78178069d1eb429ba6f5069fc383207b8c1f36700076fc38a41dccc407b881f35ed9431907b65086416bf6e5069f000e0b82e590a0185b964a04382e5f572d06ad428b8069e56bc28bc172077e1ce0057d7a60a9805c53f800a28c2c6a0a3815b4382a0c2d20102a630e0b01a770b19c28b606c07cc438600a2ec39350e0f5cb038790a4f96fc387c07c904802abe3f33f40040a2882c690e4cc28bf0e0a4025d88c10b3f8258842010a9803829069d02c6406907cb82c620b6cc39600e38c00e4a050f70ad84393f0bab41fe00e38880e1dc30ba9f6e1d8a410b2803828068881a722c19c00b2d032e1ce0106080403661d8a410a7c829af0b0f019fe069b838230630a4e01e2c7640a3e5c8c00e4e42ea707ee838bc0e4dc032e94810e1c030ad98392acad654a04fcc2f3b0bff8607abc00adf037b6 0x100d932104292006ad81ab20a5dc2bab0e6a42ef70a9c0392c0e69c29a6073f828dcd028020b2d039aa071c42ee302619506417e50bfcc19a80019a00bca81a6a0af07b07c0a6f80102f2906ae41a690ae1e307a4260ac90183d0add02c2d0b1c42af2063f82cfc0e1bc2af807dcd94b4c6c106af02ca80b39c1ea40839650acb42cf00e689ee9ee42cee1397bc17513a0039260b3b02b780b3a42d6f0029f10a3d81ab00aa8829e70170cb9828042c6c5402e6198100b9761041b3506ba121c1cbb0a4e01ee108dcc1ab262e6fb0e195707bd80065dc507e9428f50e19c032e5d015bf077c5bc838b60ada030be8838650e2e01f670a99827650a9e1ef8287b1a91f30abdc00a89c28ee06bac29e05e45e5436069dc00e1841eb60be8d26f1001f672250e1882b65564077b802ca0839780a7b4386107d9829760e5ddd842a2f001ff80e3e838af1c19712720ab8c20a9dc2fe60b1ec1d660ac8038600e1895fc28b05ea62b0bfb50f02cf65ab5a9002fe306a8c2cbd00a96540428ae08383c0e0f9bfc38600abf800bdf402e591410e2bdba95c99cda821da50ec1001aa56a20a7813b01a7fa5cb93a0400b1c438390e5bc2ce60779038f2060cc38a90acec38a7) (cond (Nat.blt j 64) 0x10a6ac2ab30a3f18bc2abf0e4f440aaf4a0a78429b57b40a7890a0c42810a78c00a9941f2e0a8fc38b15b5076e01f62078fda0e49158838f507bf838a90acc8297607ccc29780e4ec29790c1aef0e4e8392d0aac42ab3528631a057a429b2764002eab0c7652804021948010679d92829b50a6f00210c881528431a0428f46fadba8319054a0c4281002a796f30a8c029351790bff81aef0ab855a01e620a4e01aee0e0f42b290a5a01aea0a6bc296d0a6dc2aa8077c429b965ca84a043b43930072b43fb196010098641041eea73367f0e29dac029ad06ac0196d0fec758041a6b0c296c0feba6804296a0bfbd6ec38f800ec6eb84a0431d90a010c64328041f28001cb7076e81cb80ad94386d07a9c1ae40c1aeb0a898292b06b956e94fa1d724ec10e0c839660c0066bc2f39069e42f800e4a01ae8085210804019509810a9a818eb0a88429260a680032a1d810bfb81e320a4e42af90b4fc293d078ec2a780a4fc2aa40be0a58152084281db86429044a31fae1a8175ca82a041cfe0029ec07ee029ed0abec253f53e060ac04bf0ae9cb0642108041a7b67c065e0d9c18e767b0beb829f41850e3f81abe0a98818e30a7e42d670a3f839610b3842aaa (cond (Nat.blt j 65) 0x10638c1afc6a63b96e0cbfd65a04283f079cca85aa400ade0393c0709c2b710e7c3b6bf66c16a10e7b439f00ac9438750e3b42b280e3bdd9838f10a5ec71439250e7e8393e0bfe439f80e1e42dbe081af93e26a30018bf0b7bc2ea20b7a16d5b88227e0a5bc2df60e2c4f802ebc0b8c02f6000392dc7ed65a049ac2f3e001db5060b82b600e7d4392b0b7e01af50b7e42e6f0bdb818bc0b69c2df00b6e0387adb95429042b2d01bd0bf4215082016b642e0c1db26291039280ca97280400e3f0eb42938061cc297d0e3a828340e3b039b6001daf0ace839ef0e4942df20bda02dea0818340e3a4a999c4a8c18380e4a480038eac8eb95a0439b30039e40655ad6c2f7f06cbc1b3106afc2fb907ea4d0a5c8b2838770ada8392e0e3d81bf90ad8c1ae032507bb41b276740e3901f2f0e2e839310e498386c00964310619650ec17350e4cc2ae20e86528041830060c9ca50c681fed431907f50c4241321e86fd4b043fa1ca010029b018007b841afa0aeb438ec0e6d94b42d680ace4292107f8829b000a8534041ae10a70038a50bee039b40064322042b360bfe029ad0e2d42ae10e2dc2961001afa1038b607be41ebf0e0e4393d0e6c819ee0acd40218c801 0x41a230aeac2baf070e83a30062b80070a018e30639418730639c18ae063b01e720aeb81fef0a8d41c390c2ee56690e2b82b3d068882baa00754100418ac0039380b5d42a6d066b02f6f0bb9018ef0b5802da8b8c965a042fa9b7c965a042af30b4bc18ac0aad028720aafc415d2e18e810039e6141a310a9ec38ea0bad81efc06f802ab407c9c2b39070895b5dc818bf061b4da818e6079b02ba807fa42a6a0b6901c330aeb02df637f066a02fa60aa841f650a7f82f6b0a1c819710aac82a6b0a9b42abddcb8629077218ca41a5b863a0403ae060f0bc82a829616c1bec0b407dd82fb906da439a506be42849cd79d5a439f53429f30838fe0e3f038fa0e0f839fa0abf82b7d0e5e000aabc2ab00e0f460ac902d7b0e00e7e42ab20adf01f320adf418ec06c942e82b300ac9c70a6b02e670bc63c0adc02c4183e0a7b83a25008542204296c6a00b2bc2a2b6a70e3fb2bae56810a8a1aa02dfe47a079ef2bfad681222b54ed3b0400acb0387c67f0acbc29a206dfc39a076d0698830addc2af30ade029a700ba8570438a1063982d82e610e2901aff0e4d59f0183867b0039f00e7d020b50b8842f770bdd0c2800e4a438f60a0e81ea10b68c39e30ae9c0261d0c1))) (cond (Nat.blt j 68) (cond (Nat.blt j 67) 0x10e3d4392a733642930b04183b87a642a042ebd0e6f039fe00387506cd0387700186c0b7bc037259c100d98610570e1c438720a29c387306fdc3875141a673e80aaf41a68061d81a697310bb0bfcd8841f616a50e1d01b335a30778c1ba406df02d710e5b089c20e8cc3a340e9842b6c0e8fc186d0e18839f60b79439f4002bb60aef429e60e4e1aac2b610a9b82bbecafd98a045ac3f2952010b4e02aa40b78caa819240e2ec1b3d6a10aca839a4061bc39ef6b10e4b9ac0b8c1b2906c840202ba50b5d840a1f038fc0bbb42863095fc187f079f82bba07fec1c653b1001c3343d0b4dc39bd0053217041c2506ea02db60aec41e7c0aee02a3f0718c30a5ac2f7a06dd41beb0b8e02fbb0bcec38ab0aec82bb60aed41fec07fb43a3907fb82ca500f84186f32500386e869654a042baf0aec02bb30aec81fe907fa802a611810aed429670e8d41bab07fa82e3406fa02ca10affc2c25001f70061801f3667a3b30e1a418ac076e038f70e3d42ee60bba02578070b41c22060a90dc39b70baf42fb1070801ba30bbac2db10e2cc2bac0aec42bb00aecc3a34062f81fe50b4f005f61418290054210042faf0bba438b1083a260bae000aea436a1d2010aea82bad 0x43a660eb401bed3839a27aa0e5e1eac3976dba94190439e300ba9450594e506c1652941b042f02f5fc439efdba4219042f42ef00adf418ec063b81f2900a4320058c6502c10bc4e80e78c3871063ac39e500ba6310420bc0bd3bd0be0bf02e9750ec1cb6d43b0439380bbe03a65b65d43b043a62002b2707ee02b28654943b041de27370e3dc39b643f0c00abe429fe0e39c1f2b001aa30e0b41b6d3c39250e6f0507ee818ef3f90e3981b7a069dc1f2a0e4b01b2e069adf9c39f40bac36e988641081de562762a002fa70e2fc2fe074ca62a0407773a00890e0b02ee80e4bc2ee90bae1fd90f439630e1ec0061ad89d90a4c6c10bafc50e8e83a380aef8c0bbb402d94901062f03a2d00ba62304400a6520042eb30e7b000e8ac39290e2c82eb235ca950681062e0073b0e4801cf00e3d039e87327310b8d839296ee5330b9f42bb8083a340e4a0392d0e4ec39ad001dea0a7fdfb4393a0b9dc3872434002a390e6b038f50e4d82df273407bc02bb60e8c9cd41ef173673806db018e10618dbf42eae42c07b906101862739073b838f273a73072f06ab9bb0024c40c107b841de807aa00364c541021e994a810bb859803a22001fb80bf901ebded94209041b7e) (cond (Nat.blt j 69) 0x10a0f4386838b071a01ce4063847061d41fad0a19c3a64cb5d94b0428350e994186f00b752204029d480100cba76069f2d4a810261d0c6411ab0b7432804282ecb7d94b041867003e01bf50b2acfd03aad07dec3a260abac18660e8a42e2d0b694282ced865490418690a0f0186a07e881be95b1c7d862a055d40078d01f620618c3a270a0a4694283a061a01fa0062d01be7070ec1be606188007c84c061843d01bf10086547042fae0b2984943aa807cd82ae60e9b8406f901f3b06f942f35083aeb0a9dc2feb0e8f02a7912f060b42aba060ac2968060e84902a7a0029ab060eed97652c1060a42fea060ac4b400b3a82d7d0a6a429650e8c82c380e8d1eb82f31123852910b06997652c1060d41ef40bfa04a829704c39a4514a90c6810e292610c4241ba3d91b054a8c4281003a31070bc1f7c072ac18a80e8b040b38c29a2060c8293e0e8ac3a2a0a4a02c310e8b4293f7af52a631a0439ff00864370418310a6cc183a001e250e4a81fe506afc4060c81dfb0eaf81e2c0a4fc3a61a5c864a041ee30e7d418e500864250429a17e81ad01fe42dbf7fd07aa9fec3a3e060b03abb003a7d0b8a02e2900a8755043a7e0b8a83a790e9d81fe90e7bc392a068 (cond (Nat.blt j 70) 0x4307ed428a50a6c8293c06280206cf02bb1062fc66c0060bc18b70a1d4293f001f750a88429bd0eaa42cb00a6f82071d0182e7aa0e9fc18b10a2062c829a7062ec2842a34002bae062f02ab32c00650eac81c72061bc314842010749c186f0aeb018ba0aac5ae02b33581f72242d3f0aba470719c0364c8c10ace48c030a6f43b3ccaed97a043aab26807dac18b006de43af80c022a22d06ba400e9c02ae775a842a042ae706b9c187a061ec5f05e85f800a29018776b3281879061e840ea805ec5e41b750e1bf1bb6528117e17f0a2980070f87b82a726b12002a190010e9f41b720e9fd9690ca8107da41b839f1832910b0439280a6f1972e928107cfe90b646c1174172c6eda4a0438311781770a1fc00a6b0287e0c2835083a650e9b4f06db0007da818ab0a0d42a7000292a07edc1f6d062a82dd90a0100a7422041b3806da03920079beeb619281003fb716010e688286a0e1d7175d0a81070bc6fda881fe80a1c4287010282e2c282dfe9320904032e1d810ac9c00a99920628530e8e828620e989d690ca810a0f4186a06d8039e0ed83209043a3d75a642a069b2e9281b64d83b04032e998106cf000a0935d3a4ec10a0882871001af40e1f81bbe3c1f6d 0x1071a03f5f5b107ca4d2c29eb0e99480a2d3e5948641060bc19e90be8c196b44192d065b02ff6854d93b043b250ee8830bed42e6c7ef07b9f2bb61681003aec0bdbc3842f029ec0bdec2a740e8f82fa9060d039760e2e429f200a6420056dd90a442c10bc07eb000a8f42ea7283ae90e4802f6c0a7b82f82a730a7a42b7d0a9c43a3b985431905ed418300e5c819640a7b82a685b4842910b042e41fa90020a8e82ea4063ac3ae67e40618000658019bf063a819230eaac3b790bb943afc001feb0a2e828bb0e398700d9634041ca00e6cc2a6a102834064f819bd0a0d8282a141921c7d865a0438ba0adc428af0a8f18c41938ed863190439e10bac800b9f829e40bd8c31d50a010adcdeb0007ee43a3300d96560430b9ef2f6596810bcfc1fb90adc1ea40064dba59486417fa066d02dd50a01063dc1fb60a4f038b14fe00cb6560428730ea882b670a0bb2ffa5a810a1cf2ffb56817fe0be9ffa4c424157fd54e93b057c2df550a81001a2a4610b18419a9066b0006cfdfd54e800e8b42bea0e98828770a2a828ab0e59c18350badfa61d52410a6f43a2a07cc028ac0e8fc3af00e8f418350a9c41a27182eaa00a9652042a220b9b03aad0eab838e5060a02b23)))) (cond (Nat.blt j 76) (cond (Nat.blt j 73) (cond (Nat.blt j 72) 0x1071f4393e76ed92a041e27073ec197f07cb44c08c41ce3072dc2d2100ca870042bb50ecec1ea30b49c3b68ca8ed3b0489003f6061c440c2cfe061cc2f2d0eb9dd8020e1b439e60a9c83bb25750738000e3c02c2e077881cbf0bdf8007f9c2d230a5901dae4fa003b3612d0e3b03bb312c32d0ecfc38680eda8187007c842cfb74c862a04cacca80064881cba0a5b02c200bde829a20aeb81ce5076f839f507cec02a1d001322a84d32b0419760ecf32fb6a2810bfb81f6a0bc943b380ece83abf3720e19438630e2c038e90e39c00e8a028f00eb8038fb0eaf82072d8297e0b3e82f240edc02efe001f29064e028b40cb74080440a4ec3b2c074c02cf872006e921d2442c10a7c43b370abf82fab0ebd43b350a2b81cbe652a91b042ff3002cf00bbe439ff0bbfc07396bb0ee0b3bc1fba0b3d83b28076843ab80e9883b3e0640b08828b30e6b02c230ebdc1cf50b0f828620ebc82f600e8cc39ba064b42ce207e88192e0b3dc4071e01b7556406b91ba41879070b02bf106bc430a7bc28641360a2e0207b902866072c028ea0a7b83a656fc0bb883b774200e3ac29a20baac1933002da807bd03ba60eca43ba4066b89f419311ff01c9dbd800600e4a01cb8 0x10b2ec0072801abf742a91b041cc02ea44c1067c43b2a066dc39340e8a438b00029f0073a41be6071f5d2a58a8106ee439f206b741f740bf8028fa062c880640eef41f7d0b4fc1c09062d03b28077d0a1003b6a5410eca03ba5083aa20a8f428fa0e7a83ba30e680b0e4e02cb5070f439e9003b7f0ee843a770e2b03a7c0e4c03ba9067b438b1079d839e80ee8903c38ee0e5e000c1cb60a1802fb50eea028b60bf8c3a7e079e438ab10392f0eea43b7ffdb6539043ba2003b7f0e5f020edf838a90e4b419ea0e2b8c0e79439753438eb002a380e4cc39e5146015062e0e0eed81f760b4e01a6192a4ac1062b03b20077b03b61920107990b0edec3978102a350e4c039e2fed9519058ca546c1003b750edde99364ac10e1fc39230e3b038a7feda9190439bc732a91b054caa46c1f953219043a2787da53a0438e0001ca60e8e428300be941fe50ede028a60becc3a6e079a43b7b0e4983b790edbc28e80edcc007fd829730ed901d68a85d93b042d2f73706eec1bec0a8a43b6f0be8c1ff70ecb699764ec10a28c38e30bec038fa0af855288428174cba2a06152442c1ba2d91b041feb0038bc07abca0a5b81ca00c02c1ea50b6f438bb18296d071fc01d8c901) (cond (Nat.blt j 74) 0x10a3803abc64a932a041b2447307ea40281942706e02cf8063e03ab1001c781028720828b7071c96f81db50afc51c41ca10eb80306c883ab9001d66075881fe70f0d019a4070d80079903a7b0efc01cf70668c2e3043700036d9541b64d53b041c7c073d0e982e2d00d9327050cc197f07f881d3d071df67e54a810a2c00066881d3a063e418e300d9320043a743a2001fac079c828b30be9d56a00a4d8a1c3bbc083bb90eee83bbb6290eefc39b60e9c03aa60b3b4f0b998197c0ef9400eae828360c3bb40eeac397000ba653041841cba070c01c6c002fa20e6cd9a429340e7803a3c069983b6dca010e5b43a6172b951a05e001db5076d830ead43a3c07f94292d07acc3baf0eee02ff86660eb9428eb0698fe594c64163e0038f50eec83bb3076d43bb60eedc28e90a4ac1e360bfd81e2e183be1067fc3be0003b6592010e1a43b3700ed9840438670e87328043bb2583a7a0eea42ce12038f10eeb43baf0eecc1e32065c030eec02927076c41e2a0a3943bbd0bfc83bbc542a91b0419fa00307180196d0a0a43bba0eecc38bd532a90b043a630e68db0e3e400708990aa46c10b2f42fff0e9854ca442c1003aa807ee0393e0a0903ba90718c1c3b0e8fc1bff (cond (Nat.blt j 75) 0x402a10801075cdc843a7007ca870a3b42fb71aded86539040008742204021d09816b20aeb839fd06ac03ba70f0883b200eea419e70eea82c734a66d60eae8fa03c230ebac2832006531307fb654e41463075bc1f24651930b051903a6942a510a06e974c6c1003bf60efb440eff41ca90efdc3ab27ae0efd42eea0b4bd3b990e546c10eacd88c19230ea8c29220e9950aa4c681003ae20a0a43ae30efdc3bf80efc92064ac19be0a4803ae44c3ae8064841cacdb643190400670e2bc3c6b0ea8c38ae0690b4f82967083bf80eb8028270eb843bf70f0881fb90effc1d620a9b41ff10b6cc1eec0efc01929400074b02d6c082db20efac287e377072c41de6002fb90c3bf30efd43c2007edc24a10779428ed0ed843afe007981a819260b4983abf003a7a0e6a41cf5074e81c6a0efb02d26001ceb0ba742921b050c81920066d839650b301fdc2c41fea0b6b02fb558243106a0648806b4103aef083be90ef8039a55c1fff074d81cf00efc03be80b4881c6607288e0039e90e2959fc3a720e2981a7c0abf819b3079b9caa4c6810032e9860107da43be90efa83beb00a9612058e03bed0e7943a7f00962110440efa83ab2074ec3ab30ef8950a4c6c1063e819ad 0x10e8943c690b8ac3c640f392e1ba56c1d86e95b0438390bff8000fed950480e0bc3c650f0f03b360a58c2d7d081ce20f30e8843c690f1ac3843b20013d830f19403654c010f1882d7c0e5e81bd9c43af10eacc3b68283c740e6c83b6403fa54c641074882ff29ba56c10e7f028e81be0f1994cb646c1073e03c700a60f1b800b88002a1c0810f0e02bf4078f019710f2e002a14c010b5d0197e0e8e6ea364ac1142b7b078c42b3d073f03c028e9073c81d6300a64220429210eaabb63e56c1bad854a040073bc02a190810f0e8a0e40a39039f22c3ac2d028be3d90b646c1103aa506ce03b6ded6f95b04fc72bb59281001cbb42a651a048865d91b0480bd0e9a7fb614641bad853a0400758c1caa381cb70e9f407f00e7a03a650ae9cca99468117498651090428b232a510a06e97646c1004adc6f25c1daa0a8f03abd2920b7a43bba0b7c03c220f2882b740a1ec2c770ae8c387076d102ab9072e81e29077f43ae37bf0ad9c29aa0bbed3fc3ae5078802ff90819f2507fc3a77072c400a3cc2fbdc7d964a04412b1fd67b0a4c800f0ac3af1077a01d75075d82aa07771019ef0a4c428f1075e41d7f0c74208041cbb0bfd71f6192810bee44019e01d7506073d))) (cond (Nat.blt j 79) (cond (Nat.blt j 77) 0x43bb900a65330439750b49c2a8032995010ebe46ec2970072d85e93b0400b9a438720c40e1e03c340f0c800f2842b7d0f4842c220a5b01df80e3bc7e029e20ebd8397100386f0f2941fa00a2ec3cb30f2a83cab0f2b83cb60a88c3cb40038740b9ac3af00e1b83bbc07dfc3af407aac4ec2c360ea95cec3ba806ce1fa829e073473342a530a04393a0eaf038fa7350a4ac8ec0073d4014c8541076f480e1c42e680e4d83aed0ebd83aaf0f2f83c260eee45d039a70ebc43c2c00a9412041ef70f0b40250844107dbc19e1144bc9c82b600e8edbec4a43af10bdcc4b7fb6542410a6a02c3053a12d0ebbc0298c80172f0eadae8f546c1001e3b0620e9f03b280f284006ee1d9429fb0cb73280540fedc680429650f3943b6d0a8d43c250e8e41a3f0eeb428fa0a7eadf6592810f0881be60ecc829fa0b6bc3afc0a8f8b074c0031909010f1ec7d0383a00ca623043b221710eb943bad1fa6190e41079ab21b652c1068fc0254c4c10a7d819a06a20b3bc691dcf593a4ec1c7d642a0400aebc2e190a010f1a41a7b0b8c0293d276001d25073a81b02da6103b2ab7d953a042e2e4220f19c29760f39c1d7eed8651904383d0e0880074afa54c86410e70e3903983c6d (cond (Nat.blt j 78) 0x42c6a0ede81daf076c02bbd0ee804e76ea50a410aa9c3cb82470a7dcba50283ce7182ea20baa41eb307a9c283d081f230bcf03cad07aa8006efce06b843cf6067e81ae2069982be2c76d93b042a39d86f93b041ae6ecfd87a0400f3e03bf406da42e2107bf8196b0e6b4006ed01bb506ed8383f0f1c03cf10a5fc1bba07bf5c9c38210e6b021a1074ac2e7c07ae800f2d81f6d0f4cc2c630b1c028b90b9ec1fb4665002bf60c293300d9545043b745fc0b9e43c6d0f2c81ead0afdc00ed9548065508424106eb8307bdc3c60074a039a60e5e0da01a7e26607d8c3a2e06a843bba0efdc1a260f1a839fc0aee002990c410efac0069941bb20f1d83a700a8fc1ab60b69c0060fc1ef40f0f5bf839a30e5d58b8d941f600e8ac3bf400fec74043ca00fe751804007480688282806ea01ba90a4ac1baa0e0cc29b10a0a41fed079a03c640f39429730a6cc32e9c2010f0f43af80f3dc1bad0b4882b225f30e2f42ab50a2b04c078dbf019600eaac1deb0e40f2a829c28a40c3b658a01566067845adddc2f00283cb20eeec3b7a32c0a4982a72142e740aad43ca60ae882939183c3e0f4982c27065a180758c2bad0afa81dfd0e3d0282807899fc429e70b8841e207fe 0x1d85f93b042c26003d2c0ec8c18ed07bfc2b038fb0a7d838e0128d86e53b040821950b043be50b1bc3c750f1d0007cf1dd42d769875309041f260e3ac2ee60f3fc1ef807b8c3d2b0b1a83d270edd01efa076b82c640b1880401be50edfc3d2a15fbad432a06eb54ca8100d9437042db906f001f62075cddb038660f3b08d19f00215080100853200470bafc3d3c0a7dc29f80e7bc38e4183c600f0d83c34321940b05486502c10f1aaa764ca8100a9520043c670f2fc2cbd0a8d400f0cc3bf50bce839bb0f1983cbe0b2f02a34002b210f3c82cae0baf402a0c9010f2f83dc3cbc0ed98387a0a8c81da00e7a01b42f2b07af802a195810f4b02a7b0f4fc3c380aa89b903ca40040f3bc3062881f3732d0f384c3e800865260419a30aee039e50e4f038770018ff1000bacc1b7f0f4c01f345cca8ad1952506c100297c07d8c30e1cea36596810f2d01aa1068b81f310f2ec00a890bd83c63fed9549043cf30f1803bfc0b1d03c2007afc2c750a9ac7006432405190019084810054212043218860107cae1a50ca81582aae002ab03670ace02aad7e10e6e01f290ecba28043c340afac2be10afa87002bfe0ed9638044e439a113a0ed9838043b65ce010a2e83bf5)) (cond (Nat.blt j 80) 0x486a4c2810bdfc3cac003c6cba9d43b041f66654930b043ce20630ec983d210f3903c700f6a05882f7c0f2a59e839e80f3fdca803b651416bf002b630f4d02eff0b2981f2107c802abf0aed43c7c0ab99ca1b803ce8002f6d0aac83a2a0e3f400afe438bb0b5a2a765968107ab43cfc728069fc39f207d803c65002be00b7c43a330650b8a82abb0a7882efe0f4c02e7b0b9981efd0a9a81fa90f3803cfa0f0ec30b1bc38b90eb9658042bef0f3e81ae70bfb02af10ebd42b28069d03d21003a250aaf81f760a9d818e1070c41c33073f03d6a06d802aad071842dbe0e2e82df5dc92109042c22863c92b042e240b8bc00a49c1fed082dec0f0ec3a2e0b8943c68070b81f7307cc438770f3f42be20e1ec2eeb07cc838f70bbc81f2f0f5e818fd0f59c39790bd9438b40e888006c341c29070ac38b407ba43ce50f5983cbf0ede83d79070bc2da40efe99d4393f07dc82b380acdc292e77c0e1d83cfc0e8842cb82c2ba10c292f0bbc5aec282a07cd82076801f2f002a87943b7d002ef60f4a02ce407bd580b2a02c6f0acf01ea90ed983976060983d310b2a82a690f0cc1f200b0e07143d3407c841e7e0a7cc2aab0b3c439f10f1ef2ff61a810f1eeeb614a81 (cond (Nat.blt j 81) 0x1000009f0400002bc10098763040261d9410cba988043b72ea0100dcba0040261d4c10098755076ea5da4100dba9304036ea54100dca97076e61da41dc9876904dd428fd0a5a01c29077802f9c26f2c1c650719c38f007c943d210f6882a300f3ec3db5071ac2de00f0d8397b07eb82b740a5a838b20f4e03a3d0c3c7607db02bfd0e2d82f2607db42a710e4c83c200bcb42f320f08429f90f09c0254c9c10ecd800f1f43c640650aeec2c71182b7e0b9e036f5070f03c39083c7807dcc1f740e8f83d680eee000e6ac6a03bb70f5b03d680a5f800bca42f2e0bcc03d620b6d02bb20b2d01f2f079e818600e09830f5b81d3a07cac3939083cf516e07dc42cae0bea02cb00f2d400a8cc38fd165168014c43bec0ecfc1f3e0efe039370a8c838fc1647800e88820bc983d3f22b4eb0f5843dbe01bbc1c360f0cc20f1c82a3d0a8f840e4a8007db03ce90ecb42d2200d0ece03c750f0f02e2a2c2aeb0a9e02aec36a0f2ddad83d680f2d4a0f5e03cf10f6ac1c610f0b01fa47ae0e2a03d2e0e8cdaf890bc8c2dfb0e4b030e7fc39fe0f09020f1c01f6b0f3a03b2c0b48400f0e82a3b0b4801ff1002b740a9b02e6e0b9e830f0e45e43ce80f1d03dac1660f3b41f69 0x40000000f04000007c1000002f0400000fc1000004f04000017c1000006f0400001fc1)))))))

theorem ok : empty (outer blk 82 700 83 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 82 700 83 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
