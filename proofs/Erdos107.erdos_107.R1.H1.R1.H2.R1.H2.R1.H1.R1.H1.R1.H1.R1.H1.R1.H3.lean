import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,true)]]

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
  (cond (Nat.blt j 29) (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10fcba5804315086017bfb6582410fedc58072ffb6281c5d874a07b61d8241001b8014c844100542110421d4860108753180421d50601581ac2b42b82bc29002a1d8c142a761a0661d0c2410ba86480432a192010a874180432e90a010a8742804036ea14100dca850401d084419742109058063987210906eb65d2810cb8728057ed9760907f65d8241cbed98a07b3f662810fecba804000a875005d6a58e8175a964a076ea142419632109065908424100cba8405d698ca810c8642805d6990a810cb8758076e98c241da64309076e1d8241343fb6e2010ec875807fb6a4241c8eda6a0406c19832e9ce010700cba758069d484241008752404321d4a017b721d824187cba6a043b721601dba650904a0630cba548054a90c681a542109076e90c241087542806172e9281a754309042150ca01036e94c24138029d4c4100a75410421d4ca0100875440594c8424175d2994e810002a1d84134e00a865405950842413c2a150a01bad985a076e950241985430904d02590c4241336e9d0241dba76090429d0ca010a76548054a9d8681974310905950c42410cba5280696e5d2810a543280400cba7280432e9d20100a8722069d0c424187a964a0421d0ca01 (cond (Nat.blt j 2) 0x100021d8141d98760904025d80c1db97609076ea582412a1daa42c10ba87580432a1d60107c00a8752042e82ec3ec3d03fc4f44f83c43d84fc2d0321d0a011037c8076421a90b042ec2d82f4012016307e07d002f42f82fc380384000ba90307f6ea424178150c8601074321804210c86010a43218041d8c86010fadca4309043b2e9201443d43f8294c8601183fc1c44e832e5d60107112efecb909042c048c3fb292010a4caed98a0400670620a97548076ea1c24107c0e90ea97532090432ea12011262c3a81e212a58e8113084ca53a043e2594c4241d963209072b65968101529d8e810ff0bc0ea0725d528c86810bfdba3209043b72120184cba3a04006807642180520f80b50b60a20a50a80ac0af0b00b2403d032e94e01a532109043a028429031d8ca012e9d508241005421204195d690ca810a30bb0a775cba4a0432e992010b3da64209042a31fb69a81ecfdb8a043fb1d601002d4454a632a042b41fc00ba0af0c87548042d82ac2b400f30e90e8782f9c0a762180429d8ca0132a761a05c742a1d52019862109041c032e8ca0179fbad963a041dc28832e1d201078102943a25d50c241bad975a0418418818c19019400b854a862a043b2e9601 0x1025cc84241742ec7fc6d44ec6c84f839aeb65ce8100329cca010af01d321740b04321d0201521740b047e431d0ca010ac0c8521804029d910100c76440460b50b70a41b11a7ba7d96b04032e61011f72e58241a7b964a0400a01fd87a963a061cea42c1345f36590c2411790b617fb87d96b061698ca811a10fd17e1a30fe0fa0fc17f00036ea0c107900dca87046a3721cc241101e000a207c874960b04c85d82c11f20757c1d216a5d2810cba85804000743050401d500c11ed1b0010dd94281748650a050c5942c10874318040fecb7690432dd5201db75309046986a02a594e01db9650907f659424177b2ff66c10329fb5ac1caed97a07fb594241d975309065f594e8117c17e001dc1e42982a4000a974004029d518100a7435045e9d0e582c100a7533042ec18c3d81cdd2a58e810a10a2bad965a04000a954004029d5001541a90b042cd52988681164541960b0419421d0860169d2a58a8154a963a076e588241e962109044921f2e5a81c87e96b041881e01a43fb2120107a078004d721f65ac112613512213c0e313a138003b76ea1da41202a1cca0100032a1c410c8732804dd987309061ce582c10e6db87309043f03b82c82cc2d02d7b61cc241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1238c87d63b04a0a70a842180551d8ca8184b632a04295086010ecb848042b372e1da41002a5d0a010f3421760b042150860100a8801d4c18184a753a04a883210c201bad653a05d2594e810cb9748041f03fc3fb72201cbfed9a072365d281ed973090402622b1a732109043f8e1f6061854a63b05d5298ec100875460421d502011f426a2b01212661049dd298ca81742960b048b04f83f40421530b049ac6d09b1085942c126d00a64200754c842411f4ba4d53b040007532605d4a582c1226135223220009ac29d8c6010ca865807721d8e411ef004801fc7b87944cc0d96420904884780b521630b0765950e410a965280400764308054990c2810076544041d9486010065433048550c281036ea15241dca8549043b2ea2010feca8807b2ff5ac101d0064322076e9d924117702e9f592c1068ed6430907f590c24100d6435041b358c84241067db96309043258ca01859632a07b27f5ac10cb9858046e32e7b5ac1021d90c2410635061b906e1eb1aadba7309048b0e22e0bd1a3a5b874a045c85cd000036a58c16018216a592811e61e01b31b61b917a0e87528061fb65a81fed930906e9764ec122b0b300a652004889485902c107643280661d90241 0x41844e4329c86011e9008dc8e1b2f2745881fbb658c2411cca032e1960187b932a076e18c2410790a8632806a32e5a8100bd1d782e18ca01ed32109072e3b5ac100ed6350402f10ecba0804abc4a43b2e6201bad430a06eb61d68117f2e21f71a00a87528042a1d4e012a100a875405d4c842410a953280772e54e415029d0c201217430a045aae9f652c11240a87218045a803650dc1125073126879632a077258c241061601829ee4ca810ea7218069fb25a81fec9309061f24ca812ec2bad9863090661f4cac10c8632807f4c84241ec8fd6b0403f58d41036e9d0e4100a8746057975210904025d51410097535042a1486011291b940800b87520402dd94015970672bd141961d358ec1874963b04aa43bbf658c24123d130009f03d8a801a8006bb87d93b06e1f58ec10ecb8580550e885b932a05d658ca81dcb9309040258c0c1000150c90179d5258ec12a300025d95c100b9750048d802e594010ecb758043b2d9601dcb63090512a700cb87604032e1c410ee0b87328042a5cca0100d97350764c84241286874932b0560bd44f0b3f6321090661f58ec1d97f63b049ac0442e1d0a01fd9743907661d0e41267005f069c00f72a0dc87439042a1cc201) (cond (Nat.blt j 6) 0x185ca74a045c45c800e00ad0fc00762100765c84241d9621090723b65e8185c962a043fb21601007ac8a8eb82a022bc2bd0b70b93773b10aa23948ab43d43f87987a42ac79c2b002ab36e23a3fa23813071900cb974045bcc3a61e4321650b0432e58e01b94d63b06dd358ec1ba7d63b0498832dd0a0185a732a0459c580f94f8edd758ec123c0cb7528043e4713f1fb85cb94a0402250c9e49dc6e80258c8011463b600eb00321d501521760b047d400ef0f433a1a501d524cac12ff2721b369d258ca812a5dba96590429d086011391683b7753960b04ed00b97d53b076e5d4e411673b100adcacae5f58ec1db97439046a04a449000874308041f41f8eb44e879c1fee9f6d2c11a10a972180401d50cc11e600d6433046845cc1f4036d0dc11a13270eedb321090549d0c2817c99772a1da4187a632a047c83f2ea2010c872180479c321482015c2a58ca010b96328045e82cc32a5d601309fee5f4cac197b632a05e07b0bc00b630305f85cb64a072a7b5ac1b64fd3b0459ffb2cc241ec9fb6b065f2cca810ec9758040172cb9fe6b07fb58c24100ed6330403f98d410f40f5fe32109072365d681d97e32b0401650a1141e08903c42807a7fb590e41 0x42a5d4a013790b81e838d8c5dccccc446e44b061691a912d1a000c97650469d32f00a10993fb0761e0433425007b07b47a129a9725d2813e50731f637412016cca8ed6b044b4017a0f03f726d1ea0b70fe1e21e50b54218043fb6d601849632a05282d76612813bfed98769047bc00660a3643a5b33521a730a04cb003250e22b40e42ab1e027f383064402bcfb8029d08810003658dc10f31a926200ed96506e9fb5ac10e30ed9758043faea20117516cfeb93090403fae5412bb134fe96309048af29fa5ac10660f30097425041a401be1bf0eded9743904022e9358ec1248690c2810110b50b616807a32107e2330fe00a7522050a8bc919ccf02c61298ca81286b46b83210860120386eb58ca81ba5d63b0432e8860121a530a048699428121a750a041dc6a401af1b01b10c00721ac07442a1bb42807503b65d4e41d97e53b0509794c84241003e84e803658cc100d9635042f04bc4dc5a0a80336d0ca754804b801f41fc7c069ca842c4017518a2418c9949b8afcbc02e4f00d987504c8cec83fb296013bf874b93b04bbe9721d28117817300de8394329d4a011e4076d975439047a09e8074025d494110ad81cc9941d47988f05f48c029c9dc329d0a01))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x113e0e50e6003b658e0134cf08d0c8d73af16c4723b233e16e00ba763044b09d47120cbed97a04dbc3b214a0185cb74a04aed39bfb2e5a4122400ba96304d8cd844a04025d758ec1232087530804d94d98ad800743ec78984e0a70ccc8d747f87754d63b0403ae3af768430a051d8c8529212e58e814a60edb84804032c125224788940365ccc12294b222533da5b932a043294860110df04e44ecab098f2bb5d681ed7f63b0403a937a4642231eb46d47b00408c947f57392b10a804e646954a762a050a12a8034e94e99181184a007630604021d80c14a34e247846547a0ca761804ff51d10932f65d6812e13ffdcb86090509832d50a013fe54b863a04dc03150c20100be48a47c4936d224061423d97e63b04fe47fd386d765d2813f94200602bd481941f8036942c2f84b822400025d0d41974d63b04adcfe01a0029cc90100a7322051e0fe802a5c9813f154a732a076e8c42413f000a73160463604232ef4af0be0e62ba0693f8201d01b4029c840106b721960b0509c025d09c100a942004036b36c33c4254264271ad1ef42943d3f22ae581bc33f43f53f6d87e63b040ed9f63b04fc2eb64ca81321960b040007632004ef80298c8011b84a22b03e1061 (cond (Nat.blt j 9) 0x55d8fe55e0be405311740ed6328044fcec403b6d9010cba438056b0036d8cc10cb632804032e990106553252e2ff0875208054f61f2e9281087420804010840412f50019c23703a75a75a45a83f7004a4e0fedb78054b94b6e1f592c13b45a52ac1a21612159d5a475a1dba750904688861d42810680cb8218041a2e358ca81b8d974a045e8b9818c03e93ee2e51ac036e9d4e414f857900cba74050b05ec3a5d2a4ca81012d0393fb659641fed6109043944b802ea4941ba9d61b0402a4c80175a932a0402a484014a34b5219650a05486582c13b600a952004ad6e9f596c15665334fc12453152f0002a5d5814fb00a765004036e9d410cba658076e9882414ee1f117f22f00a9746042a50ca0113edcb97690403b2e4c10b3986320905388c8398c8424126e13d0096435048c44fc5832e758ec17d4d94e63b04233336f22a5311ee4a5009981f41f91bd1c3b65942410e0092acf811b0f8489c8e08c82988bd1d8042936e4bd17e84a732a044f032e10a010cb8528047148d82150c2012e6b85d94b04c851e9380fa04942881f43b8029c848100029d50810d3ac3a804f62774f827827927a3790ee004d0dbc54bbcbfed7a06e35d5281d75e63b040469079 0x54b42fd89d6f423703e927a00db48c08c91c81a4de91f403e22fe34336e0fed93805280cb56d42c4027614690bcccb02c15956d0ec16d91fe152a4ec13c2e918cdc8dcd6f14a0ed18896e1194fe0d0d7f829ae9f54ec15e337900298dd11dc04263eac7ed96a04fa15fc2ad68cc327353fd6c4e5a700c875204f52252d521392e0006100d763004edf5cc842414f63211b658bcc9df6ea4c2413f84205a65f55a13e5088c16f063a653b4f857a0a6155f87201bd3e53e968892d4a4a4b45a34fd4fc4fe021d2a4ec100a743106e9364ec12d18cf896ad3edd52a4ec14f40bc3a15af5365a85750a147457900a630307e4c8424157b4f3a64d93b043521321a90b052ad5e93d13cd3d4000dba33076ebe4ec1feda309053c13bd3c400e85ad007543704321d4e010054300040150c8014e233f4ed57a4e1ba6d53b041f8ce0ce90f4000d9632048a04f4aec7b45991d07c402ea59410a9615d15f569bb58c424123507a5675e256a00974310418b6ea50e411ec17b749631a0562a500a74330421d0420132900ddeea758ec1ba9d64b04800a963005200fa63004b8fe8c842411fb16b1aa758ca811bf4e64661e316c4bc821960b0402a4848156a4c18c5a5442253c)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x43a1d52015312ee00c8763055e81eea1358ec157a07d53ddba962904ae469bf6ea5a41849653a0403594d41ba9d65b0612a54e810095327044d97a033e9172753962b058ed5a08e8013600a7523059fc4a13b69d358ec14bec8eda7a04500621050506588281749621a043880135118cc8cae9758ac14ea716fd4e5886810c4310b53e4b98b013bd5bb6d88424160efd6210907fb588641e87fd6b043fa1520185ed63a04214c8601753a62b0434244f02bd84ca93a040423ec7fd6b05d72d8a810ec7538040ba9d62b06dd758ac1b93d62b0552a4868184cb93a076e4842414e475cb92a07b3f6de810ec754804042413bfed6209052fee8f58ac15370000c840c1003210504018c404100632010661d842419876209043b0029d95015b24ec00a9752052e49d832ea0a015225b63e727700a98220402a610815b86403b6a54130fb81e41e83b42843c81ec512a358ca81243fb6a20100cec8a83017c98b9c4bf3bc17c5710bc018b8447d0714be1bc17b57900a9324042cc5d1291086582c10189c3848a48a088c3f801be07907526e23300a6322046fc8d94bd4e41d96fc2e06f91b91dcdb97ad7b4038f90f52432f238109b09b40258c8812300653785e15ea 0x44958942b7fb6a5a410b9849621a051f832104201c84d63b04016042f6e13314eb0a7321804029d008100a74120436e67d991ded976290406215a74428c1bd2749620a061ce58ac145a53c5ae53d003e45003b8018c84c10ef2bd21a630a04af805e35e45e50943218057942a4c86013f41662b30cba4080432e9060100a9412041c42a5d4e015ea0eb2a5007653205ab88f41e02a5d0601156c96859914c36e9d8a410fd417620a05e085410804000cba8204ce72a3596c166610f66f06a67d0a85408076e1d8a41100d9876290508551d8828154a873a0402950081002e4a5be56a5bd6a7418f95cd1496901e4b9081f12f93bc6696e58a8185b962a047d84fd98769054bd6d32bb596815c2b59598003b66160166170f00c4ab4ea5ae35b5795b138bc96c0ed4f07300fd965051f198103c057800a986604784032a594157400ca86104bb5284a973a0552a5ce815af67900a5412058bd592ea3596c1547621a055cceac1a080cb9848052812fe61358ec13d69432e152015a3b85d62b04194dfd1bc3b21520185cb62a04047b1b207957f7968078261758ac1caed85a042a615201854d63b0402e8973d62b055dc1cd1d40009875004eb615258ec15f45be5b9) (cond (Nat.blt j 13) 0x4db1be086a5428136c265fed950904f8eeb654e81775009532504022a4bc3652201fc3f56b83676613be7671fe0aa1fd2603661b62307663685fa2317ad7392635f600dc4c72e3641ff36622021a930a0488488888dda6b632a0429e61d8c2416b90b76328056af2df65ac17387a77394fd72572c6ed0b8752805ceceb03754b63b053e9d8ddb1abdea5881cfc6d13f407650054322054d1da55b9d9c012706b36700d9631040365d94100d986504572107a1f200d63240501f200db623047d432d88201018ed8f18f58f8358c860132c9876329041ec46f35687210ef5a41aa2a06ea72b00ba842055ee129d8e810051a77285796a566d7300b94266ae876d92b05d52486c1ed921090404e76ba0b87548059f839d5f1ca13d97d61fb6da816fcba6d93b05db9dbdc859a47959aa132d8e812dca15298828154a631a0402e988c1ba6d92b072dbb4ac1fed920904e631920b06e8f486c154a310a0402fd5b85b66ab00875340421cc860100a732106e8f64ac1ba3d52b07fb64864100ed9250594e486c1fed210905c90035484c1dba6529053a0000976330468c32e98e0100dba650505f50643218057d57d935f7513cd09c5e4b9955973866666215ba0a7624 0x5ef5ef8ef59c418242be4267f942563752f5fe43c096e998d98909dae0c895ecc855bc066966b570d974309055b40007654204a307c841ee231dba754904025d50c107c7af41f91f89df4eddac9fe4dbd32af2b276401ebc3b69d6015b45155bb58afc01950dc11e1c75d64b056d8e69fc1b63175eedfdc18d8ad6ca5d64b05ab5fd1798eb98b8032a14016257a55bf0178c3658ca0172b5af72a2b97277765f97a8005433547653a05d5318ec14f35a300764370463675b130ad51002550ca017ed06edba9549041d94ca017b4006530704363f76c3a66a17e833e00a9522049f4a81cc8077d00dba730568803729dc198764390569c02190d412aac75d63b0568ae97592c17bb7e010de80006320504380decdf401a800432060401d0c0c15f70de857c5bf94b003fb71011c0543760b040150c0c1005430504bbd9a80219418101de9ed83150ca015e9c85d64b059acec56915f97b1790052b774007654605df1b9c195b89a896a5ee58edbf93d55d0691a957a8fe8880694698926d7672a526f3b753a7aa76f33b5e836e4e027e2f837527f6e90dd848e823fd239669238225009d938cec8a8c9edde93f9df006f1089d5388ec4a897f1de53f1dec036a4ad)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x17633e46b07ff27e1e3b8d975a04182600fed95048f7fa5cca4106c54a721a043215060117fc8e975a05068c8281237010b02bc18627ab73a1b61e823b65cca41206dc6cc97fe065762286d95846ec6e9ecb2e3f9ac130d01d85bb42a58860173f060a46c8029508810617bf1b2427060f5e9a152586c137d734853962b07fb65da414770fedc48054e713614e811b21b1cbfd98a05ea365ff9ac1d85e62b07f9884241018c1ae1b85ff8042800963250438d994182d7717390ba865805dd1b83e58842417fa7b100f986506eb5d96814ee776669d87e96b054a5f97b2fe62c1cb8e96b05dedc9696e18a81ed7f96b04d90d9407a07ff76a0e87651ae7256be5787ef0e97283c8a45e4025cc9c110ff00258c1416255bb6616ba0096201041834060d5f9df85cbc3b9cc03d83c9cb5fbc07251a76e81ad46500eda6504484df06b95fcac9efc6bc492e1358ec11af3e90cb84180612a54a810ff84a721a04b8fb5884241774ba7d62b047a0ad99b401f31f40a10f60098633049dc3d8036e98c12e600dca670403718cc1065215f5dc1f9821d50e010737ee7390b773417d6f40725fb060adab51a9dc002e1d8c15f55e51ec46b2710660043101058fc0150c041679 (cond (Nat.blt j 16) 0x52e6d5358ec148c5b6ea5864123c009761304289e0637c294c820100a532404c0620a52108061294ca810617e9068061a9dfc8f58427701873fecb86905688c9d8428149f84e902a614a01264852d61b0400a84328040210c90100a86460421084201062ed6dba76190400a954280509655358ec1cbed95a0407bb7ba060eddc08b8fe001cc84c121bb58a41863d987619047ff661c864121cb092a61758ec1235236234cbed85a05ebcff4032e90812a92e1ca81280061ab6e1d8641532761b043294ca010a8532806e1758ec11f622500cb854047cc88c8b0fd08888a9509d86c17200a4210805e900290c9012007690618c18320618001362a3006210104a842ac010c8481004321405dd0685dd5dd86cdddc310c860113a1b30ec6722f8465ca4d63b040190c8011390063207046c46c9ffc3f2e92010064207046c41dc2bcafcec401d50d41654a93b0595358ec1006540704183c3654ac57417617d17e00753270419e19258ec15a8654963b053c4190942f00d987104418010c410100432040439039c00fed988057bc7a47a00fed8769046d003feed9620905093b658424117639cc46ecdedcbc02ea18414a82818361be1ae4b40662dcca582c1721 0x4d883b1d4a01013d0a8c186c6a136d00a975404a8c01d50c414a01f913a064bcbe401950c4166f57e66673b0f500a6435050e01c93e94849131062e7fb658641062c81878064d01ccaf14b01d018e94bf4bd00a9422041d018ad075873961b05cc6582c12a97fd7ac37a075429610a050a8c4281422ba3d61b0406bf0fedb48053b818fe074602802e10ca010085431040210c88107cba8d64b0402e1910100b8744040214c9814a333a5b000b8761042a818f5085210804032dd50100cba54072ffb5681cb7fe6b0550dd86c1527631a053f0210c4201531760b07f98c424182a531a0755398ec10b8210806e3550a81008b04a8d6772379876219051a9509d82c10c84208042063c9ed49e91f5b4804f0061bc1926ed9761904aac1dc1f1c781f42d08420170182507d2794e70782620a7079547610a049f02e018740ed852961b043b6d3614a81fe632190761798ec10119f2f6616812a30085422042e150a013f6cb8d75b0404b20a546b66c092982a4c0637570700a807107c0724bc002a890609c18e300a543105e95ffc9a92e8b42669581cca586c1061d9fbd1b10d5bb4150842017ac42a731a05cea5cf586c13273b108542080509d8428100036e9541)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1e6542190765f996c1771b8d973a0480a963080451a53ea532610b04214c420106795893b5d4c641060f93c4010582a961a057fc2ec3813bc2e0e0bd340062bc3f9d0a586c1743961b057f02e13b02d428c2e89282f4b0018e93761e70fb06f4e212000dcd1f419f75f90818e83726280029849449c97606274bded96519042a58c601437651a04c0b25f6317650a053942ba0a9cc6810b20b5d74e63b06e35d0a8101cc11cc7ed9751907b5944241087510804010d991c019ea76f476570365734fed6519043e1cac3e909d9468100d9175a0551f5db0bb95b4192506e076210804dd0dbc3b5d4a586c184a752a043d5a1c025d4cc1753961b07fb654e4142a531a06eb655281064b8006691c9550843208048063c402a4c88132a751a04ca584281751960b05198ca944281ba5d61b0402286ffed9f65b07d94c8641001964066cc197706099d2a54e81065e02d490018af065ac02a54c01060992801827060b5528842814653320618c2c8ca5dec9f50e003b69d01542960b0552584281542961b054ca586c153032e7ea0ed7548050910d82e8196f2f35ae438ba2d61b0552a4428174cba2a06132e8a8185cba2a07fb6442410edc74804182469d4b646c11bc 0x40db9610907f6584241675062ec057567a56f062d4000d96130490e942a961a041e440678467bd1589365fd96c118a062d880609c017356e1740e6063983b655201068a40365d4416270bc52852466f4c1d43b65d2017b856d060cd5a81a330608c70ba06eed7f65b053e5d0b586c11b2bb5d28142a751a043290ca01066dd7e80062c9ec1dc8197b1710ad4f4975d61b040064d8f8c02a10cc11675f60bb0ba066cc1a2a062e828c19fe0a55fd005ca12a4ca81064ccf836e4c864116453f3bb0b80689c5a55857e98e54ec19fb0628418b70b36660b608182753e4ee0638c2e82f403fe75cb93a0418e142142000ee93901a3e4f863f0c216f16d064bcee59bc0241d8187f0750c077e63f57d536032dfb5ac163d073db9651907f6594641d965109058d81b4187cdba751905fb17f4187d019994cddfdddc32a5d20106d06c7fa6a377f7ea1c1ab6d944241fd651090432d94e017e80060fed978046b5df15c04f9dc5de85836e5d4641b97d65b0419818c18800637784ab066e03fb58e01062bd8b05bd53a8081a2b4b4061f81e8186b12e0a2630067c4062c6f40628419e45e34c2e83210ca0106d0bb1384fdb8d654a0432e0ca011380065435055098c6c1) (cond (Nat.blt j 20) 0x5ed8043c3b011ed43a9d068c8150c42016e40659c5ad5a818f66e36e552a731a045e0006ad418be061ec1a71068f42671068b819e33c19e840000a43220500678019f117553616a069e14a8c4281431960b04020485d658428153200a7502055a404a95af068c56c41a3f68196b1badba9649056d10c08f210a586c10bc096432805789adc1873064e9bdd3fcbc018e957206abdad0ba4f06ae01aaa062cd4d0187006998b28186a0d5854a5842810fa52c5640046640688419b6a42d61b0419bac7eda4a04006885a432a072bb65281165943d61b041a670019b35a8068e04001870c7ed64a061f2e528175cb94a0419b0068d019af01de5a9c2b8021d0981064f94ff23b6de810872108041aa272a431a058d019a6069843b71d60167bc74d63b051843b1d0a0101b9819fd1ee060dc1a30d96421904183c537060e4186a2a5069cc18b267e067b819230621bd064d16ac29019681a71999c00fe3f077c3f17f1068e8ba01a63066b8cb019a9061c01aa006489afc19e57bc277060ed1ac196c6e13e44e746d07157406d7cfe41c0036594c1646b170bf3018ee062f42a595201069ebd950864153352f67a660786141a3f07a52606380182f08280d7e42418be 0x7b61d864106ad81a6e01f4fb06afc18e572f063b17c15e0da4cd418e95eb06ca01b230608126256b52a866e2ae065841962069f819b31e0067918ec8ecbf060dbdc19f82662372b66184241002d08d76e5d8641fd976190419f1065b8022c0098613048c446f1081cd1b97c41aa1011b03b661201065a90f00067bd1ac2a610a01116c19f32bb5928142a861a042e81a706b30210b586c1987d61b072bb61281102d81a6c6af00ac9300db973047fc19e33256a1068e4c2c6122064bc1a71064c01a6a066847dd0aa1c6811a3871960b0419a027f223063c56981a2dba7d61b04ca9c4281001838007432004021d08816340fc4d400d631405680018c40c10028018be0698019260699c19770f8069840197b43dd7b81a6607f068fc04637bc7bd5ef009854505add8147c9a0f528be0b6c18ad5395ac6eefed9439043069fd5d81a6b069b5bc10c57ad19c1a71068069d41af1b87d94b0418805a50629c1ae17be6ec7fe6ee2e6064a801ed171069a4bd019ff069f12d47f019fe32a760a04ca984281876910b06e9b646c1164007a510ec1bf2ef66b0688ffb6592414418a352f3205a20cba508041abe2f8295c020698818b0069d418f8061fc196906ae41a33))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4da4dbfb63e5ac136b0ed875804187706f742d91b04035d514113acbed75a05db1ae9db9aec1b7f000258c5410a961080402e584810062102043b6d86010096215057c432d8c6012c197d0a765180418fb0096515061da50ec100d76330419ea00d9435041b2fcb6d94b0552a58a810b64328049b4eac486eb5d928106b80006dbc1b2272a961a041a270ed87a962a0404375b94384395e30f20754328041b2d37d06da42d50ca013b4054320804fa0186937c37d06cc0995399e06aa418b66e65e906bd8581dbd51019293a63b406a983214ca0108ba018b62a4064b806e76e60b40c00b4064802c9ebc05b13a2b85d64b041b6006a8471b29f592c106480032e9d8106bd5d99da41ae175a942a05d8d29bb650864106d941ae507606ba4006cd8a060cc0427631a045941972c5d974a0419721f026b00a842204cae10e586c106aa98941edbb41a7b2f406bd8bd42d4842011fbb5d842a0761398ec101ae81aa7061a81aa6066f418776e9065b18882a80239009631405df41ab42a5063b81ae7ed64219057ddcd8dc018f0c5d964a041920069bc1b29065a01826066e47981a742612b12b70620a7310804423c066e76e1cc641ed87319041ab8069c0026f 0x1632951b058c6542c16232b306ceee8f546c1002e81be6070882f01ba546107081007b4ca8dccaa46c1742a91b0427b516706c981b3767c06da41c01bbe16806fd8006dc41b2606f8690b646c106ee41aa506eb81bb606aac1aba752a91b0418f22b8067fc1a22101b2906ca02673199d19d80187dbaf96b053a40c7edb6a045b59ca16d8ca81f963209058caa46c1edaf96b061f698e8100f06ed41bae069e8321d420106ea9d69842811b6ea44241feda91905d66506ddc03b6990100da63304075a910a061daa46c126b00761020449c321c420106bc21f58c681643a91b043e04a4000dba4305de40369904106ba41aeb63f52a430a054a984281643910b043f898400659c19e5065f81aef06eb4029d94810a76428041bb63a067b9864219041b30ba6d63b0419e906d9802e1d501cb8d96b0510a76108042a184201308071101a92065fed8619041ae9544876d91b048d804b906c9881c3981ae70f7632910b040290c4412330f0ba3d91b043b41ae8001aaa00a54330661d8c64176342a631a041aff001b6906eb0ac0dc81ae76b22b1fed7619065d50864131b9405770096103041af52f122906be9cf6eb6592816aeb619281162f9642190403618cc1) (cond (Nat.blt j 24) 0x19874219041bb0064c01be19863219041c394e854a863a040069b003b65901060901bf6069a97c803a1d5016ee0708c3bc3a150a013ea06a9661d90a41701bea854b93b041aad12f85a764a043881a7a0a5071dc1c2907507907f06de83a1d0a01561060a01861baed96a05bbc1b79069d31fae9281070841b7d06df004c1a3200d6437041a66121068ac0190c9010ed43280419fe6e300edb4404019508c16e200db43305aadb8c32d0ca01070c9b8c032e91016e30f87fd0ae17ffed940907fb6506411ad0f3879432a041b7c068807981c6706fe41bfa72a631a041c2b06fb18c6502c17ff6bf071846ad4a98c281ba3d41b058e504281fed41090400d64328051e41fc1bf1071801bf206be01ae600a8737041be306f9c1a6a0edb8580403b6e1010b9659b819b206fec1c2406da81c6106fd01ae16a40a006cddfbc1bac0ae385b0506fdc1b68542a91b041a829ca81528c828106cdb6e8c864101fc81aad00a8531041bfc0087536041bfd087310804b00a7313041bfe2f6e99464100ed955041d944201260fed510904bc0c06cb000a6dba610904ab550a986c1742a61b041be76a87e606a841bf106fce594c864106fd6e9b656c100d9515051ec036545c1 0x106c8ee1fa5ac1072a41c6800eba80041af900ea876043a9d9201016dbfb654641104f43072b189418ab070a81b66754910b04fd81c2306ff83981b77072a01be10e7200060841af307289c841a6506ff42d81b740b706fa81beb003f4db43dd6e83943072a4182006bc81ca1720069901bfc36106dcee8b646c106fa0da804b0062981c2506d86e9764ac14b43f3101af77f300ba84004fce12994e810bf001c715640b87538052b4da25d4c864106ec50a5fcc047d071cb1358ca8106bc178419fa58c8641f963219041c6bc4d863a072e3e5ac1071941c2100ba86305293b618864106fe4196f071e4006206c06ff41a2a0fedb28041839071a41b6106ba1be41bea063a01c655e2071858e41b63621ba8d96b041b7400a8650041c6d77606af83f8329d960164186c0a43208045cbd632a041be80cb21080449ecb58c681010954f40258c8c1639432a07a58c8241684f803a6194106ac81ca7341cae167ba5d94b072d7652c1072a81beb06fbf2ffa6281472fe93219040361d481bad874a043fb5d6012e61d0c641d74e93b06d75d0a810718832d48601001b7c070fc193506ef51a43e43fb616010c85428057cc006fc4fd29f2e92810f206fac18240f1173)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x69325ca81070fc1c3906fd72bae62810709400ca5408059e72badd681a8c975a041b2003b2bf66c106bffb3ee62810eca54806972d8e816af46d85cb63a043b2a12014a6a8cb65a040072f41af6067bc1be706080032e58c1067ce92e5ca8106c8c3b261601066c9acf725c864166a547210a0407a5601cb7067a03b2e8a01070801c750ecba78041aee00ecba40419e6bad630a06eb50ca81063b818e800dba53050d819e5063b9fbc193706d8c1ca606eec3b2a1e010eca738043b294e017f15aa0e107a06fd51e8037295c106d8019e20678c1c6306fa419e4ca8d64b047b54e019355317e843e074981d2d00b9756053f90c715358ec1060c46068b81c66102474067dd1d40466225dc87619041ca7072e4043f18ff5183b3f656816610018ee072ac4c01b7d06ab91c361fe5ac1064ce595086410a50ec5428059dbb3f61681011b810c842011b7dba963906e5b58ec10639968568968c036e4cc11a00633fb0642108050c119831084201067f42990b51980310c901062bd1b17f91bd80c18b577037977106fdddcc1ba1774070a9dd41a39160876d93b041c27066b01cb6017dd8658ca486c10f33e14bcdba921904706ba01c7366f07285d52a4ac1 0x1066f81db26980002610c4100a8431041cba060bb293b4ec14eb067e41a370ca4208050f5d8832a50a0177a06bdba9319076ea54e41761429310a050a54c681d653109040594990075c93e41ba64ed6f90639889018e752000206dd01bed071941bee073c41abf5250659c2cc0ecbfd7b041c2206dd032dd960106e8432e5920173006cbc1dbf74cb63a04a073b01ce70729c1c60067f41d23731c87fd6b05ea1dbc02a1084177a33a0fc842805500a7423059a41d7c076d8fe81870db7421904300d653404ea0ed41aff33e3bb03594c8241376001ab14f7071e4aa004e14f74bf4f8a4b762a0692e58e8100ba435076e5886411731dd528cac106aac1ad3067d41933dca5439048e1bb019f9d9732190419730eca7580418ed06cfe9f2d8e81001afb072e01cb3071cc1c2c067a5bf721fb5ac1071d41b3a77684a962a0529c19b56ff101b3b73a76675cb63a041d693fad65321905c81bfc006cdc1c23067c032a5c60184ca92a0429c025c8441549210a04bec32a55201074c36ea54a41009752304057a4ed5f5069e76d950e4106789806cf81b3d07181bb49bee5fb5ac1b97fd6b052dc3fae6201eb7fd6b04c0fec9880725fb5ac1197db972190612a5ca81) (cond (Nat.blt j 28) 0x402d94d41562201cff06a901d26072c81d25077bc1cbb073b01ae8074803a15b82fd5d81cfd57806fee96e58e8185b963a055d72bae1681cae975a06e1fb5ac1e97fd6b041db71a20039c1c7306f9429c1bf307e073d82a1e8d4fcc942e55bc399dc019730a6001deb06e81aa41a6b06cb418e5076fc1b20069dd5876e550e41101da806f841cb206afc1dfa7a10efecf985a041bef12654c963a0401850b70b80ddf81df74fd0e006efc32a10a01069dc1cf9001beccbe985a041bec064f86001c6a06ef01ced1c2c04806014c92d002a1910100a8744052dc1ded072a01a655fd066a4fa419ab4bb0af064e952e58e8106f9c1ce90ac101bb706ee3b3ee568154cb63a043e800b4069b432950a01071e8006ddba4219040290c801074b9c075d9b077841d2c6aa0749c1ce7077f81ca0068f41d635f50760cba838041ce906ebc1c7b00a983205fa41c3f066fce43c141bf0060f0183d0818b2340077d81da8077dc029d0841060941c69061f01871dba4319041ca9069911a52d1007a49dc9454000da97004036e5dc100d97550765508641141da1077c002a5cc8100a97420769d0c6410718018314ac067f81a3c060c81b37201c8a76a30d001ab6061d018a2 0x107a80057f076981c64077a81b7f015258ca8106ef81e69076d01d6f07a981d2806b941b7d075c81de8061cc19ff301af9fed6319041b2ced6f53b05fba9d32b0455b00709c8658c281f5321090418ee6b0068dc5bad652a04047733e429631a041bbc067941be4077a7fb594e41bad654a040070f42243078f41c2d4b506b982d03f005a7073c41aaa06a981be1007078ec1aa84b406aac1bee06f8032e5ca013f247b729631a0418ee425310a076d8c4241fd631090418e70709c00065321040194c8c10ed6528050e00ed6321907f58c864100d6323041c28764da63219076d8c8641987ed6b0419eb00fd7650661ff5ac177ffed3219054a53a16067076c402ea514157e0749d6ccc06d841bb6078a01d736f1075b81e6506a901daa63c7b80bd0a9141ca606fe1fdc29c2a018230b63e30bf0789c40798402e9d001095c42a9bcd2902b82b50d11841bab3e9467015b82e80072c418e45610bd4b57bb4ad001d27072fc1ca4068903078f41c01cb00638d5801aac0bd56e4b34640e2062e01e9ee8010c808147a0ab07888006c9418e300ba747076e9d4a41063bc19bc077fc1ded0b83b73fddba7219055a61329ca8101ce81d23060901aa0066f9cec1de8))))) (cond (Nat.blt j 44) (cond (Nat.blt j 36) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x10ca9328051e41974137729431a054a4c4281d64310904013275ca94a04f077ff1fae5281001be7064e13f01e64076b4021d0901064e10cc1b36061a85bd1c428429028c306bb41ca985ca94a041b61001ca80629c4e11cc006ce01e6f0a964280402a59101072ec29829c2a41ea05819ac0748c182a0ad066a01e3f075d01da506dfc406f841e3e4f54c4e81ab7067a2972dd2810799c1db806adc1e75072911d81e6862d5f7079e81d7487cb63a04007b841cec073c69ee19281072c01b74079c82ec8163669f2e5281072836e508641db94319045d41ab1527431a07253b4ec1a5c942a057ac0074a85d90eb9fd6b072bfae2810003fb6d0187fed6a052c03e1d4a01135d97421905d6590a810f87428076d90864106eb01eaf072ea9ffb5a810fa73280490ca9638041e35cafed9a041e670fca758069ee58e81a7cb64a041c78cbfed6a043f2e620101fb6ea7b5ac1a8fed6a041a360fa8758041d32001b3606206bcc1b6706e981c6e074fc1924077c41b3c726074c41beb061e81af0065d8187b1d0a45078dcd9fb590c6413ea063b60a58c6815c192c5ae365ca8106fd41a69001afe06c954a58c2816e26bb07a840070d81b2e064e41c621c193a6e1 (cond (Nat.blt j 31) 0x1078f80358c9410788018e506df41a6a0639c1d32006532705007ac47cb6e5d4a411f0072d418e8106074801dec06ee47bc18fe549321a076ea4ca4103f58c8241063cc4063b45066b87240073f018fb0649dd7258a81063ec1d28063c152588681063a832e552010ec95480419a9db9532906572d8e81415320a076d8c824100014c8481067bf594842417ad062dc18b8003bc1ba106e8801d8c88106fd01ab50b7077b18ec1c630e2001d950a0107bd019740096545041c3507089ce36e5d524107be81ef507cc4fac1df47660708802a59401067bb6e990e410af0a806ae01cc3073c81b3f06de81c2ddb64309041de5079dc1be207b981cff0768819e5076dc1f35441d6620306e801cef0738c0061633061b81a2e0a35376b5073d81bba0bd07ae1d07cd01d2f301de73c1db62040e806fb01c2b4ae073f82fa1fb592810e0fd64319051b80ba9fd6b041ce3ecfba8a061f2d928107adc007100b6435076d90c64187a642a051992902d82d00060c01b68079d802ea1dc106ed41dbc066901bff06a27f59086410bc06b643880076e41cb8076a01b7106aac32a54a010e1f2a5281281eb57c1bfb0b8036ea50a410658c1969009432004ad9d650ca81 0x1072e41c7006efc1e2c073981e6e076ec1beb85a742a058f41a7066312507cc41cf272c06cd40063e01b81ca3072901cf907bb01f6b07ad8183407ac43e1d520107e9c1e2906f981ce3063e81f3a065c81e7306fa01973065d1620a844e81beb06fb01b01c3f06c801e376a606ed01cae521069b5ad04841f2f0e522f0c2073b41bb3137067f81f695e2132067983ec4c41a261300fc073c01b33001a27073b45001bb7b97ed5b041bb507d9bb54c8641001ceb06fd16c55f15dff9950241008141e3e401e6dfed6329050341e2f063d01bac0739ddb818f6759621a041869416c1f07b808851220063e0192407b84014c4081063e419bc7019e1061a419bf073901ce7073981b3a00193f0668c1d38066ec1ca306f801be1070d01af5464078b01ba9069881e2a0f607c902077cc48c1b2f06ea01b36001f64073c01cba570072e7f594c24107380000fed630403fb5841072fc1f29101da6074cc1c7e06eec1bbc06bc03c81ba70789c1ba406fa52072f83f802ea55c1072f01b31073af6e994e41077841f33001e32101e6117b58c82410788c18e806e801a6d762063a81be534539407ad47d861f5072e818ed063d90066dd2007a82c5626c078c0258c8601)) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x7b5950e41554073887063a951cc86815c590295042010a8410804315042012b6e950e41063841f2e064074fc1b71036e9cca4100a873604376e074f1ca1d8498a92e60e81146001b6c061ec03660d01876921b0430659372e58a4176d0799c8f41fa4063ac1f22063f418e0063ec0839621a0418e10a83108042a1cc601068a401d8c401001e6a07cb41eb4077e41f68070a418eb064941df8074c41929064b018ed76b15dcc0076a01eab064e36e5d8a410649c2a150601063a81925417320a041eb0db97329041920001c81c260a7071e81cfa079c81afc079941c78079a885d8c2817fe0668c02ba173070902941c78073e1afc1ce753a6b7401caf07298f073f801d9088147e4a813bdba63190419fd07be41f6619ce44075fc1ea2985d64b076e5cc6416b61c0069d81d2407bcc1bfc07ecc1e3d0a54208041e3d158fc006cd03078ec1ea5077a81f3906dac1de9069fdacc1a3a13b65cc641001e3a071f98f109cc42810a84208043150820106cb717661281001bbe24007e8c1d69070ac4911e81b2907431080439c19ef6646b347313a85a642a041d6e077801d70078c41a6a00a87240696e5ca810a82108041ee4120073d6d7660a8106c98007ea81ef6 0x1079f0ea81f2122922700b077f01b341a4071fc02e59101078ec1df50b9432804282a07bd01ef607bdc19270097437041d6707ac01f242a60097325041e7707fb01f22064d1dbde901c2807ae01927065d41efc075fc1ee9073b25d3486c107bf3661c8241063d819600075201065cfb4ac1065cc7f81c250ca5208041962001df107bd01ebf071945070e0283007bb41da0071b41dec071d01dee077bc1c7b073ec1dbf077801de2081c69073903f01dea120001c76073c41cf3ecbfd3b041dee071f41c7e001ca1072d01b900c1ef10718ae5f592c107ba41de5072c41ce0071cc1c650003b2e541281eac07dbc1e3b071ac1ffb064b402a61481070c480b9071b81c35077a01cae071ec1e25ba7d32b041c7d071f84071ec1ca2068077801af2070d81bbe421630b06eb590a81001d6d075b81bb0071f365f992c1071f3f990c241070f01cb7006d42902cc1ebe07afc1bad7f1065cc19637a9001cb0086d028c6d82c8307af41ee019fc0d002c01f2c072e01c2c07fc41cb607db01c28060073bc1ceb067881ff2076dc01b20b007af018ee7ee073b85a41f694819a20019200a97438048b1c1b007f1b20ae0ab07ae41ebb07af01f3807e940364c9c17eb) (cond (Nat.blt j 35) 0x41d0c8201076901ded0a0f83886a81ce80c1eff072f01e2f081e3c7311b416c17316d01fa08c07805b0007cb81d2a101e3a859432a0616590a8122e22d1bd2341ab01cb02a1482011ae527310a045ec0076cc0261d0c1181ea40679615258ac107a90286c52676a07bd4aec1f2626e1a332277d070e43b294a0100a8522041e302252282f807890c9c192007fe83b210a011a15b807bcd58800a0b36dd50e41220133076981d7577e076b9da02cc8fd4b42e47ec7e819a6262014065bc1c42b03f81e2907ca41f2b07cb0c078b8abc1f31066f802e5d84107bec29cbc98bc1c74081eee072ac1f3807ce419a9072dc2a8b841dfe064ec1cc19710a912312c077fcb88007bf81cfa2fa074d829c1c819ac0a9067cc19f42f21b6dc842410748032f407cc0bd69325ce81001dfb2fe87cb62a041ff00002dcc94185cb72a06932dce81066a41f292f9001afd078901b3ca9b963a041b632b007ae81f2e064f41b64064fdde9ebc1ff707cb5e9819a007b8ea2e5d681071a01d2b1019a1070cc19e9141972065c41978073d81b6707a841c3207c98182622ccae985a061525cec122c06688eb40065a4196707ecc1fe1001c2f06794196d87b962a04197306d881fbf 0x772d90e4176d182073d169c28e027512f1330028330074202041db50a2e01e7e1b5fd64209047f296d90a817e7001ea307698e881d3307a881a3406ee828bc064a428bb06cdc974390402752730a2e81dbc6028b9063e696e612817b737ddcb9619072e7f5ac1079f9899b84df5798282a07d841dad7630a2c019c195ea372e50e417e0a5b842a0696e50a81dc94219069fb25281a8ec94a043fa9d6017e1eafcb8a0772e10e41004b42a5d42010709019b307df01a7d732073e418b00a1841b6806da41b6a17e0a726b070d41c370673ad501b6e079d402e5d48100b9754041bab1fb073d802e58c8107ac899499028a2067a01d7f07bc5007ccaa2e5928107d881ffb7b906ec43077e03f2e8e017fc07f991c4bf457f20a29dfc4a88bac023f2680a1a828a653f560076a003b50d4185b964a0696e592817a1cb5ed4b04032e140100cba52041fbf1e8071f41c6d2ff06ff01f6e7bc11eb55e168c1ff22f663ccae984a045d984219049cc1b6b3f4001e7a07ca81ee787b963a041fe90a09c1fee3f22f2271638cae974a04007ac81ce2079a81dea0a0f88cc0067881e612e207d9150bb3266636b73282f11be336e5d0a41072d01d169c1d0842010a1f82870))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) (cond (Nat.blt j 37) 0x1078e7658c4241078e41e60070581e6f540365d1413829280a3dc1f38dc96439041f3b0ec9658041de8fec9439041de91c282c070d942109040329490187c942a0428b9077cc28a7a5c864a0766190e41021924cac1964d32b069f219281077b01ded1428b3077a00068dcb7439041ded075e05a01dbe101e32974d32b041df8077a41e2cec9fd3b041de400287187b742a041e38078c828ad001e610a3ec403661d8e4107a8428780a2a80078e16fc1e3a0019e5063c56d41bbe061d003658c0106cec1b2400d763204193200d643104036e4dc100da96704036e59c10660a1c41fbb0a0c0ef41eaa0768c1937076941baf07c8c286607dec1bb407c903aa1d601076941da60a0981fac0769c03aa6101344081eb307ad4282307adc28e83b6073fc1eb607788007ec81fb5077c843653b307ad8ed41d660699f725cca411310fc00607ec01fb107ecc69029c3fc1de3a4b973a04d8a92dd8e811a31a9077cc283c125dcb7629041a7a068c9ce5886810f812712d06794006ac81eab27c0769c1de6769631a040190c4c17a70768dd076e04b41eac076c8eb025d0c6010ed00f94b074bc1ea91b0076b01da3077881e237eaa9ecb6a041f6d0a8720805f8028b3 0x1fecb959041ab900ba933045a4283a00ba953041fa607df81bb00a4b0297b0a4b428af0c2976521a90b0428e00a3fc1c2b07a9c1bad068b01bb20a4c428a20a49c000ba7560434e90a4f41eed0a4d8293f0a2941aee0a5f0292f07d9df9dee254c8424156d0a4f429390a4ec1ef007da01ff207a901c2101889aabf64c424107d91d6e4c6810e875180404390a2b50e81f2743bdba2109041e2107dfc28e207fdc3b28860107dfc1f41e210788828a20a0a01e2307fdc01d948810097531041c263e79873109041e23601ae1078e8606794021d8cc1dba7639051c36e1d8e415ab079dc28f2063168075e5307aa296e1928100287807a9001d8c58107da82935541cec06a8c1e74201e301ab0788430a5901b366150e410a2d828e1079f828f30038151430a3c803b2e1010a2fc1ea4079e41f2e0321f4cac1078901e28061003481e210a3b860af078801e790789c1dff078d8907a842c000a4d8292507d981df9401f6a077e01dec077e8a00ec984050077fea3b25a810ec8658065974cac10aa077ec2a18c201dc86439041e20077e09c72e7f4ec1dcb86390429c024f0a0d0a0a130b0a3901dfe0a2c8d380078e0286e0a907ea802e594814290798765ff5ac1) (cond (Nat.blt j 39) 0x1076f42ac297b527621a041f740028290660670a2b41a01a46c61dae52c10a2841a41fb706fe028f7081fee06b0a6f81a82929071d0296807bc01bf6069d41bfb0a5e828eb0a5c000759c1eb6141eef2f40a7941c6c1e00a0f4007f9002e9d9c10760a6d41f7807594abc1eed182825062d96f53b041eb3fd9643904d88bc01fab067c46f01f22fd96539041ef907d9c1ffd07d95d6e4ca810a48804210a0ec2d41de5231001f7b30f07cd819ed341f6407d88292038296c071d01c01f7220707fe8bb01fa707bd86e01efe01a583941d3e06bd4036d8dc107b941df90cb9328076e4c4241182968071c2e9ff5ac106b07db4aac28b50a5881b6b0a0d41f761f6e590e4107cc0b981fa10679c6c81ef81c1ef007cf81b7607fd01f3c0a3eadd74cac175cb32a041e781a900987ca96a04283007dc6e5b54ec107cac19e2db96539041f3807cd828f475a962a041c3eb96d32b04032a4cc1079c46882aa5b2cca8107b0029360c8751804293d076cc9f8292375a931a04293a07e9e6174cac1ba9fd3b041e6b00036e58c107eb81fa60a08c29350a4c02938076b828ab0a4d81fa30a18bf6ea4e4185a932a041bb606ed028b506ee4007f97fb2e4e41fecb949042867 0x42971021da4c2c11c869d8281bad962a041de803fa590e410096425058864c2c107fe829690a5a8296b067b800a1f4384507d9c0069a9d0a2f828bf07ae4293a0a3801ebb0a5e4032a61010a5e41a280a6e41ce0073881af3070079a0506aa028320a0a829af0a4dc1a7ff98763905ac04a419eb0a3b029610a5f01eb60a1e94ac1f33199524cac10a4d01efa07ccc2068f99982826223078dc007fe0818703fb658e410f00769c1f2f876932b0500738372e58e4134293b07ac0507fd01fb8876d94b041fb96a91220a4bbf650c241216430a040068d402590c411630aa07b8c1ee1183f81f37062e43f41eeab85d32b041ef307ce81eef0c29750a69f21f592c10b807cc41fb707acc1eb1001ebc987d64b041f2c07ac41fb507abc007ba9932807ff05c47d01e2807cd03ec1e25fd9763904292d00283906caf65bf4ec107b9c296d07ae4297b0c2a81ead237001ea007fd8297a0a90a4881faa141fb323607ab2e1f4cac107adee5bf4ec11e74aa87cb32a04297c010d29f2e5a814119929800a1c829350a084297007e847a0297400fecb50419e6feb876904282900edb8605995107ac41eaf876d32b04f2029790a7a0297a1419432e58a010cb9658042866)) (cond (Nat.blt j 42) (cond (Nat.blt j 41) 0x4a074c53f08072b01ca807d981dc29a9ea9fd3b0431d88601c7ea96a04007fc42a3a0a98c29a906fc82a6c0aa802a330a1ac1cab0a1b003b64d41ed9f53b041f233feba5d32b06e9b4cac106aac029d484107fbcc9c1cf00a3c994a4c2c174a652a04000da933055e01de300d9324041d23078b029b80a89c1ae80a8a41b2406ca41b6f070e01aef0a6a41ab706ae028a80a5f0297e0a2ac0ba93209041f7ddb93209041ca2321950b061daa4ec1dba950904296c2040a0f43d028be87fd96a043e1d4e01002a640a88c20a89c29760a5d02a2006bec00a7a01c790a8ec2a290c29ae0a7f41ff900643030428ea0029eb0a5a41af8071d8296b0a5a81c7a0a5bc296d0029f3edaf93b041c79071ec2978001cfd0a1982a2e0a8e9a8c29736a40a1901a2307ba01cfe06aefa61d8e412600a6cc1e740a1b429ea6a70a6f100093213041f6ee932109041c73ba7d93b041af1564b76d93b065dba4ec106ce9ae56c81eed0cb7648041df6d86e93b0429f50a5df2ffa5e81bad832a06eb618a81075f7fa484241ed8f93b0429690a5cc29755ad0a597175d9281d76e92b0404c4b01f610a58829662c29ed0a5bc296d5a60a5c03081da306b941ded06cc00182822720 0x400a29828a87780aae429fd06ab83c82a3f206942a680a9d8006dbd30a3842190ca010a64328059ec287906cde1da552c10086546059f01afb0749c2aaf102a7b0768828ec0a2841da40aad1dcee9b652c106aa1dd02a3907fd428f30e80a9c029f70a9883b3b650c241002a640a5f81cb406ba029380a1e61daa52c10ab902a69dba9409041d2900a9722042a6b721940b059ecf9c28ed0e87218041d3a0a89c2a6d876ed4b04286b521940b07fb50c24100a9524041d72ba5d43b042ab7001af40e1074801e42aba0a9b02abb0a9b432e9da0100cba72042a370a5c41ca70feca7804293e0a8f02a600a38c03b6e08167b0a98d789ccc19c2dc190036a4dc1da321090520cba518042aaf0a9b802ea554106ba04127075901cbf1c2a960829e0341ab4002a691233a1240299500107ce9a0a4a829f90a8c549c40029f60a1f94864c2c10a1f8287f004881d3f76d072ebfb6a4e41421930b0428c29a907fc0f642930b0450a9883f0292fca9ed3b042a6207ccc2a694ee934cac11146908281062f80120072bdd69886810a6bc29ad072b5ee8ca65d94b041f2e07580e0028f8242a695f506b81ee01f220a1cc3b658a010fe875804287000fec840403faa101) (cond (Nat.blt j 43) 0x1074942ab60a7c0cd029be07dec1f7d0a3b8847a07b8450a9f82aed0abbd09d10a2b42af60abfc2b3c6c1de0ba7ed5b042a7e0abf7b54c424107be46a365b94ec10a6d428a2013f01de57f375a732a04029d49410acc81d3e3829d207eec2a2f0a1d88b028ff0130acc02ae20acc510abbc2ab117e2432e98a01077ac2ae7da621090402a594811a70ab8c1d360b10076512041dbe0a8db1fae9a81965d31b047fed31090403f8085f4307c802b00076842a6e500076e02aae00ba931048801fec4e507dba9ed3b050c03fae9e010a8b7ae7f4ec1c7eb96a040854932b055d828740a1d42a680a8b42b240aadc5c41d2f3ef2830a9982a81db107707ea42a02a42aba0a5e400769c2ae50a1ed28c1d234a00a3e42966002aaf0abf81d2d20019484c100654250428a606c0aad8406cbc2878074eeea754ec100a6326041cff00ea76594c2410a40a1c42973036e98864107bb5e9029720aac0286e0a5c4006bd82a7556b0a3fc015080810a294287a0a19c2a7d0028e72018606a30a3a028a1d98764904a00d964505a901d2f06c9040abc02aa33c2a6f0a6a41cbf0a290d0a9d4e074d82a7941aa8fdb6e1d9241401d690a8d82a7c44287b0a38d30a1ea59750ec1 0x429e70a8dc1fff6330a0f95cb9ed3b05794007dd4025949414c3f21d60107e9c2a2600fc98404297b85a962a0429af0abac2a2006b8c2a31082aaa0a2d83009f48c02af30ac84022e079c4b07d8893bc0a0c883c283e06daf25bf4ec1064f861e416d964fd3b05d6e58a8133f0fcb758042afc0abb9ad09ac2e190a010129043700a2c001a10a0d42af90abac0074d8282d0a5e81bb4a5c964a042b6c002a396210a7e4236b1e90a0c8e0a4cc1fb416f3b20a5d01d340ad901baf00452c06d82e5bb4ec10a6cc1ee5181feb07fc4ec0282f0028ec2210ad8028a7180358c80152906cf725bb4ec15e507d8c1f620a0e0ba8c965a046d428fea7b962a04700d8c30a3f02ab807ea48941ff90a08028353aac85d32b041fbc07cfd78401060a5e43b6a16010a7a4297200ca8700488429a907ff01fb93a600036590c10a5a81fbe0749829a73a407efc04710a4b02b200a28c1ba333d074940067f028e606ed800aa8c1fee0abc81eb207cac29e307e802aa607dc4297207e8828f30a6901fe807f983081fb44be0a39538428e706dc018e34e50030a2a41f3307ce45d868c01c1fbc07bf828e306db828e50c006bb1e1af0a39029ba0a29fb6594e41141b6c07bf00)))) (cond (Nat.blt j 51) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x4286d0a1bc03b60d4107852c07da803e9d50107dac3fae96010fa5218042a6607ba82a77062cafed8a047cd4b002a308283f0a5fc28bb06f1f90a2e81ee90a4ac1ee80abe8042107fe828280819af06d2c28770aa942a630a4a82822001f3bed96439053b41f4ee429f00a3e42af80a98428751eb0ad8c29bf1bc3360a7842af707fb41b740abec28e9182afc0a0d761f8cac1002aeb071a50dc2aa607aa42a3f0a3e53f02b730aaa41ffe0a19028622271c58429f984a521a072ff65e8107aa81ba7d96fe3b041eaa0a0c35d78cac1006cc1da60c2ae60aa841f7b07fdc2afd0a5a829fb0a7f0283f975d32b04283c0150076212042ae00b76218044cc9982ba50a3b02075d828300a6e82a360720a7940141a8287556e2819d0065d81f3662b1fc00cb877041fa80a8b8032e1481079b4f2828a71f20a58c287ca8cb75a040408901db307ed81ff14545d8c2810aacc321442010c4c9985a621a042af90a6f400a1b559bb5bf4ec140196d07cb470097647047c900a4097f81f6f0a8b86e4c8c70a0a07a82b2d0a1e920abfdb9428ba27c4bc0adec00a7ac1913c42862a7b832a0403f2e9010a0cb8fd3b041f2a0aca42a275720a8e138400623c29b507da82a26 (cond (Nat.blt j 46) 0x42a750aac829e684ca63a042a7684ca73a041ff5302c2e24b801cf6765101e76493c4bf00194c4c1073882b740af9c2bf1dba532904074a621a05d298c681ca6ed2b0658f486c1073b40079fc2b6cfed5209044a729bb56c11b0001eab434073841ce2002b61071902bae0adf890ab9bb658ca41db96329041bbf0abd0fa01b7f067c802e5d94107fd81b7c0a4d020acc42b2c0aa942a7f0a190296c001d6307fb42ae60a5ac2b3a0a18d0b42aa442a0adb0010c400143ed97310907661cca41436001c72061a81ca22b10a20063210042ba1072a5f06eac29fd06fe82a5906010ade00365894106de87e1518c86810aea01ca40a380ab10b029d88201060ec7d4018c4001ed9320907b64c4241416320a04ff429d042013fe36b874931b042b300acacb0acbc0076d41db60a6b829e59832109047982b6967b1212f800d986104ae81f7100da6370403618dc10a3dc4d87a82afe0f80708c7c01e2f0b30adf01ea307a901ea54b90ae27c0ad5c2b2907d982b7652c6764870abe8182b00a7646042af807184a801c7b65d8e4107efcf982b70381ffa0a7b028f61e908187607fdc2ba20ac8000a4941f62362b5d874a042b22ed87639042b25009e82bb90a4807 0x17e60adb53fc1a83ae596012b30a1bd4c41bf50a7af72e4ca410b0a5d52e4ec10a58028a8442abb082c610ae941c3643e0af9c007db81d7c07ff01a3c076e848870abec28b80aaa81ffe0a8ac1e780a0802abc0708002150481075f7fa58ca410ca74180723a596810ec8418052c418d28400ac942b260a4882be00af852bf72150e410a1a1ba836e50a0e01fe70ace5fc76618ca41003295060147700ca754042ab10acd29321ce81201c220afc76e1cca41db87429052a02bb5002be20acb02ba10a7ec296b3794750a9d02aec37a0a9d41dab47206a33400763120528040af802bf2dc8732907721d0a414a40aec400a5dc1a02bb04a30018b1073a4d941a42d8c860106b00ba6370442f50b0a829e00a76418042b6d06ff82beb23e0aebd0982bba0ade42bb946dfd93209051a41b400b0f02bee7240b0841e2a079b42bbc46b4f51372a93361a9759321a049d802a54481069c02f1464c82811800ae802bff0ada82b65076b82ab30aaf8287b0ae842bef0aca029ed181ce00076534047acbb61dbb4ec15ea0614e64ef0b0d819bd1e26692fb749321a07fb4c8241079f13dc00abdc2a7ffd9632905306fc658f54ac14b7dba6329041bad0aac028276ac)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x10a5954f42b2e06dfc28b506e9400aacc2ce90b29c021509010b3a41b7d0a6bc1ba30a2dc283a0acb428b400b664db96319077258c6410aca5cf82abc0a2f36e9cc6410e172592810ab981bbe0a2c94bc00698c40076420054cc28b00a6a00072fc2c3d0b2f01a61d964319056dc32990a01068e5348307631080419fa5210a8b403a71b0061cf29bb4ec1001927065861da54ec136cdca7639041efa6f20cba718042cb30b2d02c6677c0b1e42b6c07a882c341f02680aaa1bc15b4fb0bdcc84ad028e306bbc1baf068e031d90a01307f050b2b81ce8082c6a256896ec2c3a07cb00062f82c6707ae9d64c42813250aeea58b4c6c11469c04be067bc532807adc029d44410aedee974c6c1c76ed3b0468c00b188bf15e88896986881a29964d31b05ca99068100eac2aed0edc878042b27002c710afbc2bb6071982a290a4ac2937063d819300afdc2bf8fed8639044b4cf019210b0842be00a5d4ea029aa2b1fd932190772dd8e410a0aca8c28b2a5b762a041ba9752931b04cb44072e8a8c190c4201fd94319040062fe96dd9281426310a0539c077906f9c2b3b075a02b3c0acf42b3e064072d01c7c0ade369950e410a88c1f3500a96560590acf41a01e81c38 0x1db87439042d2a002c6e0a7852b8cd0006ad8dd4dfcd982b770b1b51cd1bc2a38a8ecb6a0402e19481676e190e41002caa7bc642be40af95a8c29bf0af982bb50b1fc2ce00aba02ae633451e9c28f84ac40c3fc06fb01c3500a5424072974cac16eb6681e46691be66506ac2972e5281a5c642a046b3193b4ec10a0cc3fb19601a8fec6a07724c864100c865204e864c93b04006a061062009631304cdb72e4c641081aa50660645760b1c42a360a3b02c7b0b2a401b20ac995ac2cf656f102c7003661cc641067b82c780b29800a8ca1ee592810b1d82ca4002be63f20c1899ef6618c6410a1cc297f00f9c19bc0b1a4c8c2a2e0a5dc28720a86428041a7c6605f6642d31b058b47b800adf0293900a8765042b2a0aaac60aba42aad2310b3d02ca60b29f6ea5064107ce48c82cb807b8818ad5f9069c81f6d0b2a42ae25fb0b2ac8d7fb50c641238ba6d43b042ced062b018ae963d41b0418af062c00285d42ca507be028fb0ade4e882bf9061b82abd069d153334c28e2202ca20b1dd6fc1fab07da07969974cac10cb642807aebf66c16acb64ed3b047a323fada81864a93b042c700002e9d9410a6c96dd88d4f81ba0002c7e5b62c2c7910ed419aa086a01a6b) (cond (Nat.blt j 50) 0x129d32d4e8107cc01afc002d780b5e4a7bf00b9635042d8fa81b3837806ecdfb41a26068adfd41a290afd02d3206bd81ca9b96d31b041ff2071e0193106dcc3f01afe3e226e3ea281d94c6012edfd53109076d4c42410eca64807b2ff56c1a6cb53a0400aed4fc900ed3f5876b93b0429f20b606bb4fedcaa4c68100ec0ee82bb20afb400e70b60aaa001d8c9016340b1ac1de407ea41c660b4c5e1c2d6a0b3f418332a90b08c1f390b3ace842bf106bbc2cef0b3cc29ed102b3f2a727c3a907ec3f6ea52410b1c8fb4192366f0b3dc1ae80ace02bea6712abb96d43b041dc03ab3b500fdb95042bac07b0af9c2cf40b3f02c6f0b3b996360b3b723ae9a81001fff0759c2aff07e0abf4dad8d040afac2b7a0abe82ba4082b320b4982853f01bfd0a5ac1c230a315eac2baa001ae83a73b10aa0aea4032a5901376002bf80afe51bc29f30afa42cb30b2d097bb20280287f658c64142f3750ae983081ae50a60a45b60b2c42a760a9e42cbc0b3b80382b665ab0b4d96bc40b2c00062dc87319042cb90b3ac087c964a042a710b3a42cb70019fe06fe42cab0718833c00608c1800219ada84709d0acfc2d2f0002e6198100b9633041c3ffecb639042cbd6a4 0x15b6002d61da75439044941b20002cf10b3b02c650b0fc2a240acb003bd1641f1d963219041c82b320b5ec1e290b6902cef079b42cea0aec42de10b18c2a200b4981db807cd02d7442e0b2b42b726ac702b734c2dbc0b6f42d6f38015084c11588d2aa58f546c10b3983298ca010acc02d740a0d5da76e94c6410b0ac2d7f76d0b68819a61b6066a019a9001bb406cfc03659541d965219051a02d6a06cd0197007fd44501de94f654c8641ca9ed5b041c230198c69c3299520133e72a651a04282c2a77600f9001ce15370a598182d07fbd7dc02e98d41181976876a32b041be92b90ff07cf0182a0b0c060f776d2a500d532305518c4281076fc1b3363c471338011841eb20a9d59d01be62b6103c85072f02961060a0036588c10fb07ce0a8418260f30b0b213298a8101ca11d82bef0a5bc2ba20a0c03a01e66065cc006e8c1a6a06cb82ae90a5e41b2d0afb82bef00ed65505cba5d354ec1fed5309041d94c201002be10af8966b428283c43807aa4036dd54106ef060b0842be6061fd962190439dff50b01cb1542931b041b7b069881b3106c9829a200fd95504f8add354ec1248002e8fb9fc438dfe41cad06de01a3f06c8c1b223ef1c82403f59541))) (cond (Nat.blt j 55) (cond (Nat.blt j 53) (cond (Nat.blt j 52) 0x42a602d1090a02c2b0a8902daf0a8b428a7073942d77072fc2cad6a30b0f00196841f3b0b88d8c81d2d417630a041ce30aad81ea00a8ac2cab0ad941ff40a9aa0a9d06810a3dc28a7ed7543906e35d4a81002dfc0b4f429b6072fc1cb906ba19f4d0b0d82ca70b5c449bb61d0e410b6a02d60012d12d88e12d42da7079e8029d89010b08939c29c842013fe140258c5c122b076806841a626670b542080429d08201575065ec2d3623506bb00876931b061ca4c6c1082d2f076f85dc1cfe002df1072c02d320b7b819710b4dad761ca812310089c2cb407b842cb51f3002af2082be70ae8c2ba10022250b2cc7c40063bc1d225420acb442790b68c8dc2d71002d2207a802c7607bf82ce0070ac186ded962190418644400aca89d929089fb64c86413ed0a7f028fe0b4942da7001a3c12aed96319052e47b41fbd075a81bbd5b30feda78041d232f90f10aef8c282d7c0a28c28a563118010c85810043102041b280a43108040108418157d0a6d42cae0accc1d380b4889cd3e57d41bad5f263107cac2b2267b281db9063900074c41d2b24183d0b3d42a6a3028dcc5cc8fe42b320b4842a2a0b1adce82a760b1b2a3f2da810e7dcb6319043855ca96d8ca81 0x41e81d670062f30763208042441f400b89c2ac1c654bb06fc12f2e5bb56c1079efb54c82410003b658c10a7accc4aadddc1b320b0842e3b182e230b5dc1ef5071842ceb079813f01bec0aaa86b01b2832dd96ed5b0403a594c10ee32efe531090439803f995410a9901cfd015073002c3337406eb0db8dc0dbc1dbe0b79c1eba06a8c1cfb65d92410b1882de2dcb86490402ea14c143c43d0b6e81c770b7b81b82bf60afd142f606b98183b650c6410631bc26a00f076e41c2cbafed9a04b854c02bbb1f506bf02b7b243078ec5c9ca02061fc2c3f0ae982e2f0a9f82b6e0b2fc2da900be41bbc17e0f67a47a546c0ae942a7d0b2f82aeb0b6a02e260adb42e2e1400b7a43f2e9e010b6d82ba306ee82cb60b6f0aec2debc8fba6a042dbc724001e3616d0b0e9c8c1bb817a13d0f27a07a14680ae842d700a9e42cba0af9f6ea18e417a80ab917814a18c68106f074e55bd5cc043247e7a20b0d432a592017620b6c02db877c7780b789df420b8d02e260a2c1dfc1afd7a0002af90a9a03e9d0a010b3d9dde5d7592c106be800a6c89c82aad06023573e0b6b10b00190844106be02dbd76dd7592c10af98026188c10b7fcb170547631a041aeb2370ada8029d0901) (cond (Nat.blt j 54) 0x10adf81eaf0b2c82e3206bcc2d34067cc2d6600a8652042e3f0a5a02cb0067d0d20b802d6d07de82d6e0b5c01ee60addc1aee2700aafc607c941f3546c47b0a6321804adc1f3e2ba00d932504aec1f392bc6b70b54108061d2486c16b82e40b794b942de9002d7f0b9882b380b3f3a5950e41079ac2de7077e4cd16e81f210019a4076842ba5081af60b6d819f3060f42e95580282c27006321504021d8dc10b698732190519019a70a79c2b320b8f00077b4ad043b70b0e4ee81b2b06cb41b610675e9876942b069ee50a81220072e828cab850a7001eb706afc2c7f0064213041abf0b9cc1d640a00a13ca0b86318042bfe5b443b1432ab862931b0428c00063102041bb91fe06afdb901fc281aa019fa0b6d4ad01b6b001f2a065f419f70a63108041af30ac9c1aee06bbd0f42db3642931b0419e9fe9310904006b91aec2da4067cc19e1060ac1aec0a800ed865043fb5960106bb82db2654d93b061d364ec10b6b02e6d0b0e8006b8c29a00b69c2e29015e55e8a8c29f30b107ac029ea0a3b42dfa7b00b7a818fa0a307b065b02c900c40b88028f70b4982cf40b7c82df6525076b8506cc42a71082e2c0b8d46071a82e7206fd43c8cd8b07a848014076cc0 0x106ac42eac0ed6548041ab10b8b994f646c107e942eaf141fae06af01fa80765208041ab32e100207e882ea80b2d42e7e0b6f01fa507df41fa807df81faa07e801f7f001fa200a7323041fa307dec1fa607df01fa806ab41f7d00a73110402f3076ec1df10aefc1def84b932a0428f047f0b0d02dec0a0d42e760b58c2cae07dc42db907e882a750b6e8607e801d3d07dfc1b2a0873208041aa407df02e780ba882caf000372e1c10b39c2d600b9901f3707db02bac0b9a42e6006c855b81ebd0b5881a210b5d100b9b829770b2fcb0b0f82dec1bb060f01a292442ef0063211058cb646c1076d41e21076841e220a7ac28ea0b9d01fbb0b6802df207fb42e34067a81d380019b70b5e42d7c0b6c01a428e9ca4d93b042e720afd81fb90b5f82d2c0b7c3e5950a4107fa82e319652109041e78754920b041e7a07db82d7f067a81fed0a7800fed9319042e2d0b8bc2d790aee02e2e07cb48c17982d76001b2207ce822e5076b41df9381dfa0b8b82d780b7b42e2d0a3882d2622f4ae002d7107df8ae462bc07ba82de007d8c9d12c7fb64ca413380b8b02deb0b8adafc9d1af0b8000b7b82bfb07bc42a2b0b8ec3fb65a010b4c82e2a0b2e42e630b6ec2e36)) (cond (Nat.blt j 57) (cond (Nat.blt j 56) 0x420a7842ebd4a20bacc292e0b8b42e2e0b8bc07f47b500a6422042eab00a6522042e720a5f02e69526310a054a9906813f8641930b06e934c6c152a410a0400610a8903b6e1e010b9b419240b7b032ea1a010cba878042ee50b3f499c2ef90baac2efa0bab0192d0a3a0907e88b901ba4265876ba3b052b418ad0a4f819360a49419357b24350b7d830b6e4afcb95efc1d2f5725a70b8fc2c7d2e44a30bac420baf82e790aca1ca11bc2c3d4664720bae0b811c4b84b9800b9802ebf7b00a58047bb0bac8b95280032a06af81df2078a0196d281ee80b1b02e240b398b8bfb654a410bab42c7a062d41aec0b7c06075c840bac002a550810759d524c428114fac00b59d1ec5077e80248325077b41e23142ce10600634781f10ac841cb1062c48e42c670b7fcfe0598fa42ea90b5d81f250b7b1e881d6e84a652a06e8b4c6c1075882eaa0b5911e194a4c6c1077d800e87508042863759210a0419f5067d000b6ac2daf068e1e91c0a3f02cba0a1840478067acb067a02daa0b6ac2dac07fa42dad0b6b828fb0aad4292f0a3e9dc02c3f0b8c82df70a1801fec0ba842d6e0b2e41fed07df02de40b79472e207dfc29320ba90025040c10b4f42cba0759e59504241 0x42e210a4dc2ee90b7bc2eed0bbc42d7406cb01b2d74a4f70b4e82f64201ffb43a0b9b82f203c2ef60bbf8024c40c1061b41e2606dd829ad0788190aa46c14a385b642a042d3a864d93b06d9364ec10bbab23b6da81002ee752a631a042ea70080b4c02b93983ad0dc5102ef4072f87ceea750ec100d43130418650a68c1c7247a06abc2d320bce5a0018620bb901c71476010b42ef362a931a0698b4c6c15b94ae0b9849002d280a5832fb65a815e60b4981ae375a631a057a4183c0a5f11cc2d2b1029f20bbb865b6dbafd9b0596a4ca812b2002820fdba639041822082eba060a8187b002ebf0a4e82e3a0b8ec006e841fb92fb5e606eec02194d810a5d4500ed984042cfe0ed9648041baa0ed8658042cfb068c8aa02d300bafc19f50b794ed53851a419695ac0b4842e09ec2eb40a4d1ff02ee40bae829350b8d42e36001c600c1e92c85063ac2f27069f5a0bbc429d94a010bcac2d2e012e01a2f4be06e982de22a60baf029e3ba7d86b0429e407eed1881b7a43f0b9e01f6206e841b6a06dac00b3e01d92b84c420bae829e10b4ac29e30b9c91842e7743e06dfc1f610b306da400ba942dbf0ba9f6ea14e414ba4620b10baa96951e82cfa2740bab82d31) (cond (Nat.blt j 58) 0x16b007d9c1af406ca4193f0bbe019640b6c82f2f0b1dc3d02c6214e0bc85a0bc8c2ee206be02fa454c863a05d5364ec106a83b3f5d681001968070e9fb81b26002f200b8e8297007e90029d5141a754219042f200a6c42f6c0b89aa1fb5ac10bcc01a670a6f42f60070d82f2307ec82f650bc9c2df10b6a910a1ac182f4aa7e62c2d700bde81f47182af30bc902eb30a7e02ee50bcd02d6d0b88c2f370bcf829af0a6b82f3a06eec2fa3061c440b5ce61d906414ba4bf526410a052e81b3c06ce01b3a073880643d91b041bb9077e400e106f941df8003b6596010b59d9650ca810b5941c230b9e82efc0a69c192f06f882f36181ba50bcbc1b750b7ec2e300660a6971fb652810b5d400e30b591e4f40b58c1afb4f60b9e02efa0a8983a14ca0100a643704192e064ac1bbe2f0068c003f6d94106e83abf65a810bca41b6f0b7d42e2a0600a5ff1fa992810b5bc00b9d029e70bc982efc0bc9018740a88029b44ab0b58ca9830bd2ecc8ed96a048a02ef47480a5d41b7c0b9b81bb90031c1b7bfdba919041b7b06edc2e740b9b149c027e0bbc482400759839c1c2d2b10c76318042ceb0a69c7fc2d6c07df02f2f076902f680bbe82f690bbec1a314a70bcb42f2e 0x40000000f04000007c1000002f0400000fc1000004f04000017c1000006f0400001fc1000009f0400002bc10098763040261d94100876500432ea62010edcba8040372e801dba976904036ea4c100dba95040372a5c1db98769077261da41069e5ae4025d8dc10098637041ab01640a0c828331230b507bf4f90b0bdbc1fab07ff42f780bb8c2ebe0a49c2da50bed42e370bda02d360b6816dc18a00ba842fb00bd882fb10a7d829e00679070ff0b6854dcac08cdd0a4c6c1065bc1dac0b8982a2b062f81d370bda81d2e2634b622407f8c02594c41060fd94e4c6c1077b87f8193d077c19464c2c14a40bbf10a944281320014e4283d0a6ec28ad0bbe80299048106fec6801e714b5082afe0b4802eb50baf82a250bd902d7b0bdb82f70064f82f7306e801b7706de01ffb06de41ba406de81e3606e94006e89006ae0196e077b41b7f0a8901ae006ae82f630b7f42d7a06df9d294ca81001fa80776af78a9819270ed0678c1e6e182f390b6a82d2c0b4fc2f720badc4e42f34))))))

theorem ok : empty (outer blk 59 700 60 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 59 700 60 CC8.ok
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
