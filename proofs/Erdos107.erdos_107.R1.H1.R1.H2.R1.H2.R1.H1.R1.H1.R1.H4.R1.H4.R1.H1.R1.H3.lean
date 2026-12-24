import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

-- Machine-checked case refutation. The checking framework (CC8: premise codes, mask resolution, trie
-- database, token stream) is copied unchanged from the merged sibling proofs by `fastnormal1`; only the
-- pins, the certificate blocks and the final assembly differ. The certificate was found with CaDiCaL
-- (LRAT output) and re-encoded as linear resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,false)],[(2475,true)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4372dce010a0181e41e82d20ee98a81327610a05b08432080540ba0750ca65480402601eb000002f047ac0150c54106a543a61b072fa9528100fea5507f950c641cb7e54b072e7952c100b8741042e50c2010b9432804a130974a62b065d2986c183b742a0421d0420124015040c1327651a0429ff9944241cbe654a0401b71e8743a62b043f43f32fa9d281083210807fa9c864183ba72a0401b122f1e71f722617700fea65065ce98ac10732108052073879643a061ee98e81edba61904a1a309431080449e5d298ec1ecb9439072d398ec10b9742807f98c86410e794a632a042e508201007dff990c641943a61b072e7992c187b943a0401fa1fb1e51f316317e0b4873961b05ce594681061087320807fa994641ecba61907fa9842416c32994e0185ba63a0612e98e8187ba65a054c9842c106708431080421d4ca01543761b06a5d4c641077006dc7b078c4cc372a62010bd0e738f4114801bf1bd1e416b1a31e81bb1a11b51e11310fdcb38043983f72de010fd13213313516bdb9ea6b044d44cc2f003f729010be00ca982042f01a43dc4e4d0fea988076faa6281fea6219043f6e0a010fdb838051b8ca62a06e325ce810bab87c63b07b72986410873108065ce986c1006b06cc5c05c848068c6c04ec4e82c44903b5c00654350481310bc1361320f8b7c954a042dd0c2010b74328050d4842816543219041901f6cf254a81006906ac4cc5b86bc6c05ec6a05c03e05a04c950fc1340b70e50690fe602e81f43f6e1e010b071d344d81d210e58ac106b06c0ad06e0ae070441c81c610a586c138fb4c972a04c076181ac1b40254c4c170214c4201ea9753907b6e14e414c41401a61a212a16513f12912b0ae3c1876e3996c1442e150201547210a0400eb17b125601f4299d0a586c10600a1edc9319042d0842010a0b4c932a07aa4c8641005c45e04d44dc5f05f45a03fc3945d7b725da410750e8edb964904025d90c11230fe0e80afedb97690401d9500100965400449c2e5d52010f10670630b87548042e1d0a0100b8744061d658ac1875963b043f81d4c4201ea9521907aa54c641183d5d2594e81743962b04199d254ca81241a8ab4c953a042ac01680eb1290b1009761306a5f996c13212594e81843952b0610e586c104321080418b994c8641b4c973a061254ca81ea97319042e108201427310a0400be0b84308042e10ca01437210a050c9d86c1ea97219042cc84201b3c972a0400ec13506f443f6e1201ea9743906e325d281003a84c44a092c2e5d0e01b87ca6b04bedca659065e995281004843fc49838c3dc3884a83d84b048c3944ac1d81dc2d0180185c0740b2072ec98769043f7262013d5edca96904511d0e586c12c2e1d0e010b6003e44802f43c03ec4904942f01b41b9bb8ca97a042ac1bc1c02a03f72d20107d0b4310804cb4ca93a042e1d0201eda931905d24c4281002803a02d150e586c107b077079003d82cc2e42dc3ec2c818c1f81fe15258ec10ba854804289d0fda878042a21d258ec1da8e65b041c01d400e10f40ac0e00e70eb0e90f00ad0770ed1018018418c190806919e7c1faa1f18ac1081b41c81c000e50bf0f20be0760a60e90e70ee0aa0ab0f40750eb79f07c0fdca880540fdca78041d43f6a6201641d41d82e9d520175e00dc9650418a9d718ac1edb9619043f72e20146a1f196c13c2e1d4a01087542806a1318ac1edb876904210842010db84280799508641542961b06e3255281dc9e65b0400bf07b0760e006fa8c654a042ea1d2010fda84807b6a1da41002c02b82d41c82e42ec2e9c00000af042901c02c5c079eda976905f0ba97280403f72d010fdb988059096310807b6e58a41096210805b0fec958043fb25e010fec98805087fdc6a07b7188641edc63190661f18ac1974c63b0655318ec10872108041d0c42010ba954805ca594681da9e65b07b7194641e6543190663195281001ac1ed800000bf04000037c107eedb9639042ea5d601754963b042ea5d201db9ec6b07b6e596410f8754807261d4a41987c65b041d484201ec6543907b1948641879654a05d2594a810f874280400d61bb6e9da4100606b00a976104048000027c100edba50404818802ea58810104402ea610100e3c2ea6160100c342ea6120100a2c2ea60e01008242ea60a010061c3aea62010041436ea62010000003bc1000003f0432ea6201005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x1879310a0661d50e410fecb78043a036dd5201b7ca93a06df2a568100a931307b728c641b96ca3b04bf4c804b4dc036dd0e01a95431906df2a528123e00ec95507b150c641b96c54b047985879432a048f90c9946c137ecb965190403e43e33e736f3ec1ef943a51b048c7b7294641b8ca65a06e5b296c1a65431904ddc037e3b23bd3e13e536817f3b132e3693bc00feca40403b2a4c12213361fb2231fc0f20dcb83804372e12010dcb858043fb2e2010b80bf0be0b70700bd0a527932f32d2200a619cca586c11a80ba9738045c05bc7a07c05c47c89a422a71364d216d00d80abc01d0c8812b122b00ee8ed8ec8eecdcce8ce94cf4c8ce98cf8eac2c8ca02802846b8a0b80b34c6e41d8c8201202f06cbb2e9924133218aacccc43233350c59c1e4187b2d8424100ec8ed8bfceb8cc419c8f81a01c06e45e86ec03b13b53ad2fe0ae1660ad32307b07c1a90b30b51bc97a643a044987f06d803373723b33af37c36c3ab2fc3aa0ab32107907a1a7306c82e98ca011ab0770ab1632ba0097633042bc2c4025d0c410074323046ac61b61aa1ad2740854208046bd51d8ca811ad239cbea94a043f4372d0a0100e98e88eacdd8cb8e84d8c288ad42a02a8cc8cc04b02b08fccc43fc2d00194c8c11310f612106212f00ea0e90de4bc4ea4dd0d84dc4dfce801b4280bd8d06e06f17c0a6642a02843d02e4c4201009321107b6e486412402e1ccc117b0fa17c0740725c02d94d4117c0dcb728043dc372dd6011a60e100b97200402e5d4811a50b932080439c1cd830900df4de4b98da4db8dd0c84dd4da0188d07612e0752ebecb63190418818c5c0d22407a07c1e41a61a3739641a04690b98c843f7fa990641ecb6519043b940e21c019440c112728b17d13c0c1b9287ba64a0468c02fa37733f32f2fd2a129d2e98e8107f2c69c5b83f43ec3882e54ca0100dccbdcdbcc9cdacdd0af0cf0cb002e9d08106a2f900db965057165ecb9649047e01c05f4c441d90ca0100e6435045cc4c8827974b653a05d0e986c107600e6535045f83cf6eb996c10f084ba53a05d2e54e810af0b500ac0cccb89d16b1c036233e2ff2af332304e8198e173edb61090429612ea4e81545dc2fc50094320059942a61b061eea528100cf0ce0c8ccb0cdc1801dde550cad86c10ba943804372d0e010e700ce0a94cd0c9d42aacb9ea6b07fa98c64112e6831390a6141fc59859c4c8ca584281163003298ca01381a8033233632d2ba32232e3c036e5d010db73280540a0cb7e63b041e02a01cd53aa4e8187ba93a05d2ea4e810f10d873280436e50e0187db94a050ca586c1087432804032a2ae3262ad32327332232becb963907b2e5da410db975804ab836e5d2010db97180436e5ca01ecb965907b2e58a41ecb9619040258c801749632a061e58ca81063278ecb9319049e8025cc441729310a049e858c361c8201b9c653a04400754360419888c28021d08201008fcbb86a0021d4d0106d87db95a072e7996c100afcaa0bd0bb8ab4ac49d8ad48ecaacbc8bacba84abb729da41cb87639047901d8c42011361e400dca650772bf9ac1cb963190402a584c12611f3832961b044c036e152010db8328044c2e329d681b85c63b06e32a4e81b8ca73a043efb25cc64173a651a044ea4ca986c1732a61b048fdd4e986c1070b8c653a06e1f196c1166543c436e4ca01dcae65b054ca986c1b9ca53a0402b074b632a05d2e4ca810b5cb9e63b0402a0753961b0654e986c10e687ba95a0402b02a71f92b10a416a00a9745065d698ec100b9740044fc372dd20115d0b30f4879653a061edd4e81fe65319048001887c41f2a5cc8641071682e9e004321105c0b3975a61b050add4681327510a072df996c106d009f49b49e08948908e87c150e58ac11fc228cbea97a044d530874308043b7f9948641952a61b076e7996c173b952a0401e227a12b425310a044a46c8026f2781fa1fba94321907950c86410e500843210552250600087426041e47b41f47c10c9442c17402712681ba23c26a1f42c7d41944ac1902e5cca0100b97320612e5ce81 0x52f1347f11d013b93f93e94993a94c52d1d06d370a97ec6b044368eca9769059691cd1f12fcee12f4eef2a5d4a41013e92c52c14954b41a4db0d992112ecdf3aa5d4a413f30b97538043ec8905b404f74e50663690b13632ae288f8b8804e44f54f652a4e25254ad4ac3e80653680c41529582ff0b0362492c5158d84a0664ba091e0efcab0de0ab4923d2e1013d13d538d2b14a53f54812ad3c4f9d70643670af00ea9630403a595c1e95432905284bece4ad352192d8188cf72e5cca412f433d0fdb9780470db9548043f83985903842fca9ba99486416570128d3b53e12e53f13ed3d4ce0bc0bd8efcce402e594c11fd4a900b865704580036e61010ee0e1013d51fc2f82fc4d02f594a946c122f00ca6540404e64e54e24ee4b24f54ba4fa4b647d47c2ef54ce3aa5cca414a03b70feca88076ffb2a814634654a047f36a3ac4d29c2ea10e012784393644a5011e139d2bd3d52b53d92f51dd380032a59c13b2e65432904b88ba003b299c1eca962907b2a59641eca9529050f8e90b47f0abeca6219040299494126f3e827047c0ba65480509ea7195281dbafe6b046b0cb10e48428183ba92a07b2a48641011a12c92c51a52813944881e01b41ac1bc71291833a42bb266739652a051802941c4bf02843268011f938d2bd2f12c0407606b12730d06e1201260ce2296cbed4ca9e65b04047c4e14ad42a4e246446506946942c0c1ac41461d1c90f41b81841f8e265239208dcdd90ecbac6dd0f89c0ab0047b4e04ac4294e146346407306846812442bea9fe6b041a41a803faa5410622ae1211803a59401fe6543907fa550e4146c4370686c1e0823f233879652a048c0dbd0d0b906c10dc9a4a94043c4744b94a54224ba06c0610fd06474aa43f003faa4c1a9fec6a0418403b194c138758190194032a5541095310804ecbfa94c6410ca5328042e1cca014889c046f4b046b4344b14694b23f947c2584364373b86c2ea54e0142b532961b04ed10a4ee433ea1f21e620b8891fc28c9a16ea4e81011952b4fd51ac2a0ce4ca0cf42e14ca0133d853961b0404a94644a04a142d3f24757142ffaa58e41410b90bc3a028c3a86d862f3150907e0eb821d502012ba549310a0458ffaa4c6410044c4c45010f928d2911bcb42b37faa5924132d4333fe178fea953905033612ef65321904042346b1742ef162a9e654a04047d43143846846043e4693e642042147e47400cba5307faa58a413eb00ea96504aeffaa5da4100ba97005083faa59641fea9619046b4cd47dcba8cb0180fc8aa437295201fea95290403aa5541ea9f65b04ff65431907fa94864142136283ba52a042b8046743b42d46546a3f146f43143a3f24274374660ab2a70ac2aedcea98a04a9419ccb014c8420126223c44691d402ac2b85ac5a84c8ef01807b582602ad0dc873804f9d5953a62b047fc98cb87ca54a0431ee1ed83b952a045d804633eb4673ea43f16016600976230550dd8ac12f13f30952108065d698ac1ecb95290478836e54e01010e4f8fb7294a411a50a521080478803fc43f4354393e13f83fe4203e04369854329045d32e1d8a4132f076210807b7298a4132e16c16dcb962190550e98ac100a965304eacaaa0e594a81b85c62b0436e10e01085210806e32952811b517700ff509d0c4ecd0a10b10a49a0b3d0b8ca95a061ce54ac1873962b061e48428100a952506e5b28ac100a921307b728864100f80ff8fd1080f98dc0ead0a0ffd08c190194994de88fc99c18c372e1e010db874804036e1d010db87280436e1ce010db87080436e1d601cbea98a0661cc8641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x56f97ed7fc657f17513f462381e50f049c7fcdcc20c72fb332265017bd6f57e97f84f9184d07843b1cc88cc499005ee5e05f65f85ed6215a55f956a12552933913d460301dd0e85d149d0d50d023302612632be2fa4a52fb3665a832517b17c018816915a57b03c969969cdb85e91e05ec5d3b2a4c641017ad7a97cd6e57fd68959d5e84e90f49104885eca963907b2a58641527522577016d17dd5fd7f15914c56814854995d805e65b957e5f25f60704330cda8ca4021d518123b5212f1017bd7e56dd5f17c17d07cc7e47d47a87f47fccc08854807f8bc005b257b5b85e45ec5b05605f05ef5f813343617e12716200eca97041ac2d41b10bc691b1350098541050b4cecf0087541061e5d5281b97c65b04800b985604bfcddee729968146c1f62322bcedca63904c88bf8298c42015641bf1ecb95c63b04aea1e54ca8171b0169179d7897b15b94d16b03a880a052153a5701e6874962b053d41d084201564ea54219052986e12c0056b57d5b45e05e35a05e75be5b356a5a85303ff32d2f712342631c74af5b4704fd56c36d4a13402e551010b95408042e550a012cea0856c0b047f4700ba542761b0551cc4281532761b053f92909ba125cca81474ea73219049b5ca73a0405785615aa5b45260f93fcea954390402e550810dcb54804fc85a101613f30097437052a4025d50414b31fb3eb151b0a0b5310804cfcbacb86d7298e812b8ea632190405ab4fd5b584b953a049809b07cfa94c86413274b0b7ca53a044842dcc42013b8015f050eb3eea95e63b05188eb4cd8ac0ae005a25a50cf982c42b06a4af0aec7bc05795305675655750e83eb13306b08ff04b8388b88e94052e56657752f46a0713c20ea0bc52732c015dd4f95cd5fd6996ad5d959d58d6b14b94b4a53246938b4bd0600065433071950ca410fec65807b190ca4106c37637c13b0e23e50feca78042bc2c329d4ca414f14f332a32517843a520552f2a1f192c10b8753804c952f8fc4f950d44ec056e52456a53a5a15764601420670bd3e043c07342d0ac42a4ee014915b16825d50ca4113b525ca9762904052056a56952157d43c0b93bc3b5061090a548c4e41a8053b5785745695205685374ff5750623b42e2482e0eec48db0632108072e58ca4143913f466521435522391e109c80fecb3806cf2a4a811019c02a58841546210a044f8fcc6bc05624f85365765614be5324f96cdad0d02c4ed0eb8bd8fa45a50ad3c4ea06471123ea5431904612c1c4a804f656b56f57453064da42bceb09c803b2e141166c87e65b042ea1ce01126a87e65b0773faa281014e95915a55954e53c53c1333d42c0a93ac1ac1681af26c27b2ee42312687b954a053a0bbcffceec056952a56d52e56c52453452652c5285385374ef4ee5625630a73aa42a005432504ce8191000e9653044d401950841ea96429044b003a6184100e865304021951810087643043a803a994c13ec3ed0fe6548053c81dd2f403fb1901edba629042a802a588c13b206a4a206807d37608fa8fe5398fd0b850c0eb45f4680fc43dc9b004e05354f653d53232d3fc3762363e600b9876045f818048005282f54bf4ef4a45274be4f64fc4fe4f453753053b52432b0f03fa07737a0e254039d94015403a995c1068e754329054ea54329051a92cfaa54ca410a3385e803aa5d41ea9762907a9d4c6410faea9621904e9820fe 0x15a3095e10d41a95d14fc2e188d088ffc062f6a56e76b90ac13c5a606a4ff5784fa23d0a043e23c67342adc9fe6b058e0b855cee372568157bec9531904067d6b96e267b6be6a362b6af00b8740050d8c8419429c4dc7f54809a13ebaa5d86415aa5a8115a59a95b15f14e56815c82dd4ca01074079437b7ca65a04294fc93d806aa6b26a66bd1331f94fc4f662a1e11e82b90e81af3ec019d5ae1af57c933b700b98710406a766e6bb62363e4746a66b26736ba6af6a35e55ed782804c07d93e55a524ed63a437651a0401d0c4c13d5c96cd6899811bc693a9d0c6411558cec1580be5892e319528120784beca75190425d4420101a8199daad9b1acdaa19f07bd3c95dbaa5d4641190c02e9cca01462ecb9759054e4bc97f6e329d2811baeca731904066867a441cc7a53b08d139bb1944241477ea65109041c918d38cefc06ac6636a667f6735e65e00a95f71b501991999aa9aad9899b19e9a85aa59d99d57c96d14e1794606f3510ff1e54e82304e240d981a0cfd5a4407a0f54a80751c03194d414b82ea1b248e841f4ef14d13801bc70aaeca9539058bc753e24ec406616a766366966762967f6a667e6a26776736725ef5f406c28e0650065317043ed594d88c00ba842056bd4cc78138c8ad2f5c2578588d7e81c2a1318ec12e51ad37c3a352f194d573fb34edd2ec1aaa5318ec10a462a0ba942805d0a4c6c1429310a04ea4066a4f73ec6264263a03a8019a98e18d99e59999c86e52f08906b58986a17a806375e563f63d67d67e63567366f66966d67c6756745b05a752b5b80725037210a010098431057a01803c06d92e488403b195c1614e4f4b10eca98804eac1b41dc032e9841b97ca6b0613298e8152100a6531040298c4c1edca539049f46975ca3b04025d4cc10dc974806e5728ec10b2016d93fd287a994c64147d018dd8919ad9818d11093dd7c53d04f56e05d8062b5ed849632a05699d658ca8117b194c6412ca5a60d874280401d50801016b58c13d8fb32a5d4e4136d5eb36500ff188d8e98f82e01d94ca014fdec5321904cfae1314ec12a1003719520187dc65a055ed5d806245f863063b6375fa5bf5f463d5ef6275a40b10b0382dc5946166156a13915c5781790f8558c698957737f52a063331115b939ea5f196c15e253546d182a0b1ad33c46e364ca7531904f84062563863a5f562162d6345f15f75bc6245a10ad2c58d6956f558178468c588032ea0010ad14dedf32d5735262a756d4f14e00feca98045c91d56f51ad6f11a549ae1318ec13e84331b2a5cc6412a84f92a7018cd8a18bd6dd7c97b17d15f18d17c16816e14ed4f16f05f8a8d5a53b52992bc2e150a0100b8544053e53bd6b14f15d95a42c12f81c4a9469fb18c8641a85c63b04062a6305e75b25ed6255fa57762f62e5fb6275e40a30a416a46d606811324315916cc6854d8356a4aa1a31a44ab00b8542056d06901b01d16cc1dd0d43e43fc5f51941bccf41c005e762c5eb6285e55f96235b05f85755a8295894c90fd6c54d02885f85fd2d4f16846b5c6cd1940372e1812273630dc874804de90f8b46233926a2e73bd4ae156c56c13e93b6a5f98ec14274714ee27c549632a041d109e1f298e8133b018895bd6fd6a54f068158068559bb6e4c64156284b932a0405f05f85ef) (cond (Nat.blt j 6) 0x407b47b07777a107b77d73776d72372473dfec6219041ad7bdcf58f0dfc8a97c62b057a84ecdcc1b60f294a815f256636f5aa73f52a610a054d14d42e54820153501eb9ea9ec1dc5dec1d5e95cc5d9dba9cdc199bf5bf97a9ce18dc666d57e37afec6529045d17944d8dc41a0fb17b96ea0ee5ca8136a972a61b05ce5c954bd4c14c61ee54a8101e95db158ddd9e89cfc1c1ea5e81cf5bc9d89dc9cc8185795afd8c93815cd38bfb19464116f5e01314b80633305b55b34ef4e95243ed974a53b053910c9d46c100b974404f955a612e9ce815b753b5a8522dbea94a055b836d0ca0152843ba61a050ee54681edba60906546982c101dfdde5cd9cf1c85c81b99dd0191df5c89a95ae52d5bb0ce1acd8ddc998981b9c916c8ce41996c18f06f50a933216e5ce8152f52d5f40853208043614ca013ba00db842054bee325d6810fed84807fb184241fec97690654f186c1d8ec95a0407726bb76e73e73f73b6f672b6f76f96f86e06a862c5ae00a9733058d16e96c15a95f90e3fa9cc64154ba63a0551d84281754a63b076fa9d68130072a76776b6ee73776273849bbdcd1d91ad1c91ae8c98c9d8a9a858956815f97d1bc1bc946f16dae5bd3fb18c64100fec65059c56956c425cc42011a74385aea97c63b0468ce9c3c003fb294142dfea9739055d558255298ec153d562dbea95a0773aa56814a26270db540804371502013b354b932a055318ca81db9e63b054f000dce1cd3fb2e5a4101c9d3d1c99c95cc5cc9ce9af9a8c9d95e4480885128556d41b85b80437a06300dcb8204dec98d0c84b802e5d5014eb17d5fb174177013c5bd9ce1c8daedc91cddccdbc1ce5a809cd5d8e1cd6be6bd62766263f3a70fd1fee754319055a4427b0ba1ac07a5bfdb9fe6b054cc26716241214e81265f83a95fa3a801c81cd1bb1c85ba93b9ae1bcdcd59f43e8b0076542049e096ba6b967d665da7fe6b049b95c401d50cc16210761fd6391a71f80075435079d4c864133400b8754056ac488a905b43f6d52012a453517727db5da73a045b806f86af72c6e67236e472767472072d08cc099d5a854236b043d36d22f43c32c01391c89c99b8dbfdcb1bcdb95cad9cdbddc8c9995a401d9518133aa58c241ea963190402a58cc13fe6ab3320063100050dfb6e98e413666712280ba61080401d90d81433876953b048b0c843d802a585c107a32400a9311054dcca806eb6676b917423a53d66c0063211047b150806fc6b56f46bd102a5d0e010098741057b4fcd68ccf1e01ad1989b91bd5af1ae9be99f1bc5b95bc1b999f42fd9d19e45bd1d08d54e0a814c862f400cba8704ce81bc888fd90bd6d95b5aa4021d0d814a53ed671005432305288fad6d8b4b73b966133a00b943204c6723383b952d47f4ff4294a452306b018f59e1bb1ab5bc12b9bbdba5af5abdb85bd42e81e01f19bcc94632667416a23053315a944aee1f152c1ea96519047d0fc19f12f07d4be18fc7d8ef89887f4bc036dd0a014e822332032552932732401ba1af5bc98e5af1ae59d1b95aa5bb02d81d01e19acc86e5f152c166f16522b52e3e55e15eb008743204021d0d01479525629064535a97e54b04ae8f8401cc844163632f58eb8cbb2a7952c14f41f54796377d9d199c06ea6e06b56be6b26a46aa0af13f5f440ca486710d6c426361ed1f42e56270be5e70631fb5ab5a55a901ad59b1a9dafdad1b91aa5ba58c5a85ba8f13e5f31d9c25d0c86415af66d3275ef06b2235265fd671 0x44b5faded1fbc3f5a894b403298cc112006f004ac186406181eb5f9dff5de8eddbb5bc1fb43f1fa56916c5bd8281599b9198de844a09840060fc18647e6060c1ff0182c7ac7b24376397795e987b953a04ed5f9dec19f9bf5a854a58e96d58edbd16bc0060f44a018617fa7e506189ea8182e060b5ba9bb5fa83e5f99ebd9f5fadddce996e53ddfc9bcd9807901f5a8158d4a1fa56d00060f0186206180182c1277fb060b5f8dfe418617e4060ddfd1ea5d0e47736e96ec0a177c2367e90f87e57ae67c7ea7766683f607a66923c06f0eb06b7e8068140299454140a06c67773d47e47f258d59a4314dfce918a877f05ee52c5350636f45b45b74f54ee6f163e07b74a632a040060e5fd9f85e9818297e27ab00a631505dc9d883e59bd6b13e48dd5f00060ddfd018277a47be5e16317e37717b72f0094c5cd99b93e0aa55ed6a88e1bb5de01ddaec07bd060edef9fcc18236626646305e93bc6aadbea97a04dbd4982edcee546810bb003f818330608deedee9fc1e99e9c97e00ef7e176d47a3746f66273f85b86ed4213ef7b35ba6a65bb5bc5bd3f0001838060d9fa818320608dfdc18227b97ef7ff060b5ee83f5e95e999c82e937696bf6e20770657bf0e17880617be55f818fc2bddc82903b9db06fd24793736f56265b76aa6ec4207b242428b30fcd6e8d4ed3e887ba54a051d0036e0c810d87438045f83fb60e013363b25e81300060c818307e4060b1fddff5fc5ff1ecdfa5fe418277b40f777f7a066c0b435d8dae5af01c5f7b90bb600298854139ee58e02a1dac1f439dd9403fae9410e91b7291c4dadbb57f96bda88fe1ea8ff03b29520100ca95306a5718ac13e85afa52c61b05384ef11a43fae0e01174b8ec97a07d950ca41ec9f65b0400609c18267f20608418250ec7b976e7a97fc7f17be00fedc6042a1cddab5ac0195e7ad4c2bc6b6a4f186c17a5cf186c17ac62b73862a73e7a77700b90ba1720087322053cd8ac01cc8581a73c61b054e0bdbeca7a052ed3ad8c6dcf186c172347c779a95c61b05cae54681329510a0568179400e062600ca613042cc03b2988101f8dae58fd8d588c07f77ae7ec0bc7b073143507d62c07ffeca9690763b29e81002e5fd1fa5fc9fb9ed5ecdef9fcddd5dd9eadeedca17e99ed9f9cb87a1dec2a98b9df19e5d85761969b2d7f10d4cbdce590a816b05e157276d79de5a9c422867157472e660543610b055d0bc0c995d97a612e54a81574002d5fa9ec5fc1dc5e9dca9c91355ddc29801d5098122577bfe64219055c36e7992c157183b942a049fd0a5842814f3002bdfa1f91ea5fa9db1daded1cc5ec5e85c91bf8e45dc97c51c4025cc4c11e367067377007f6235764af0ba93280478dc8c45f80ddb9998267817a53e5bf56c53347301f85f95df9f999b99c5da9bed3b94cdbc15b53bc07e072d7b177d7ad7697326206a762d6235bd4ab17853701efddf1d9de91f91cb1ec02a9ebddb1c5ff76d6f962e67fa9c653a05dcd7d45ad2e01f5af57b5daa5e994e8101ef1f81f89de5eddeb1e8de85d8d5e9d91f85eb5bf06d999d9a1bd99e97f1da99a5090025d4d4157000a97570401d4c881420e584281849610a055c436e0c2010dc83080436e1020156b56f156a1688c9d906816276a1006410305d9daa4fed5fbaa5d06415e05f4))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x5d0e54ac10dff800638818e17a9074a65321905ff006f6064a018e0062941934075420804a061d536ab76c00a9547055d650a842c173365700192d063cc1925064e81934064e018ec062ec7fc1931063c419216f2062f018a1064c06c55b419d9a87bc7c0595dc19b50f14dde81fc9b70029cc441feca3190586287605fe67b63e7684018bd365069631632cb9543904da58e9288b99fb2e4f286c16ac76836cfeca109057a99e4819cb1d903076542804956d49cb0b0018b4064c8da550a842c1a654219058e418e0004542a61b040064903e16636305900062bc1923061d0025508810ba54280496e5b94ca3b05c880064a419230639818bb0649c1920063a018aa062ac1870063fd7e49ddf85663963c060bddbd88425d4ca012b1cb9731905db0d99ce9842810618457393626fe577b94c63b050a5cc2810db9428040062d018f8061a418334d988cd11b40062e818ec0638018f4063fc18f7063e079818a2062cdee401d840810ba71080508458c5996985d84a9cd5accb0db9738072e5d8a412a632a4e249d889a05a4029d4441feca5190427b86b063a1760018f4061f018ac063c0187b4bf4e14b44e2679060aee72952813f65eab95c62b050e5d4a814b2752a61b040063a018b2062b818e0063d418ef1ba063ac1876062f818f4060f01877062b018bc16c5280087635058906a46a83fdca989dfe8fd93c6e5f18ec106c53442e5ec5eb5bd0d8730805ebd2c49061dd1d436dd020108406281fe8bdc2ec5061a9c81aadba003ed5fb549610a0519c0062801835061c018e41b3146320439129950ca410fc2fc66efeca62905ae00061f418e10628818b2749610a042e9d0201516e8766a743ba2b05dedad3b6e886413a7653a21b04fe800638c18b60619818a4060b06a818670639018bb72b54c16f20e349d450fd6ec184f03724ca010c5b56a9bb1495e8598dcd9de0e6f50bd472061ccf6655b5439610a040062cc18e01a5060a469c18640638418b872848916c0dc9738043e7fb24c64100cb9330455a926f1ffb2586410d3fd6b96a4380b16684db93a05bb9f85ed870b646b061b085b15ae5b00018ad062e8684183e062ec5fc183d062c8c16600cb973056940372e44126afec965907fb258a417756a663776c0dc9548053882c02bc1866b9c654a06df1952810a16365a6d8ecb7a04fac286e4b186c183db92a040062ac186c7f8061c81868176061a818af061f0187b060c9f95ff81834060e418387ff1670fd06938d80ffc2e1cc20100b8734052b02e0c42016ec839651a044905136983c61b05c13608f1650b74326e24ee4ed3e767a46b42e00186806198182d7b17b27e1a8c975a05cd4182f001874061a818730619018a716e06181b9dd85ce5842810eb63c4ea0ba8308042e0c820142ca83c62b044f8800182606184187e7eb0628c183f061e4183b16971d0609dfc0182b1397aa7b86aa2f32cc2a1e5842810ba87080528002e1c081a87c63b04372dc201dbeca8a06df298e81feca619040061d4183216006089ad44902840061e5ff1f851f4adc5adbd407fa061cdf8018787fb060c0186e13e7ad67f2e87e646b66d060857b5ff1f94182012e987c63b05047172359c9d7f002dd4d01db7e65b04036e1c010fed87804b0095435053f8ab0fc8546d00b8742076fb262815e406ab7c953a040061b9fc5ed9fc0182e060e44d178d18598cfb9ff9de0a91af5fa01d0c82012a463072a67067e7340d84328047ac3d9eb250b186c1065d8ec94a040061901821061a5ec418347ed6f56f96fa77e3bb5b73bd7e426e0018670618c4b9ec01868060f9fa8183006080183309fb1ed5fc03f9fc5ed9bc03ac86f36af5376ad43b5bd63f4a763d6601d7b4519fbc40018627ff7af 0x1068841a34068c019ed066e0bec1a2d068b019b7ea6543904186f2cef9cb8c3bc061ac3d89060b43fcf35952886c10fd62b12b3e50f3132063a4025508014691230019b3067a5fa81a2c068c419eb067f41a29065e41a28066d002a595c1063b8d064ea1d254ec198743190419b2639a95321904010c40813ebcb965390419bbca6543904032a5941061818cd9528c6c195a310a04255042010db9508043c00065b019a70689019f4067fdef419fb06790ba819f0066f819ec066f0bcc197e2fb0043216058f5ad03c419b3558dd491063c47295086414521b73bfb14424100eca5506a5bb16c1db6ec5b076ebb16c13a5060ec036d910187db64a07f2a59641278edbfcab050ee946811a6fea51090763a952810019e5066f5eb81978067d419f0067b0193d066d419eb2bb066b4196f62f0669402e595416280765108072e544241843951b0418b8edba65904afcb9da872d90c64100ba646042e90ca0162600ca5130690f146c1643a51b059cd790032e1141b8ca64a06d0f146c1feca659049936fb292810019ba064b19bdeedce0182bb73c51b040065d4197c06788197a066a819b92a8064a9decabc18f45ac4f75019722637ba2be4113f41332784e035adc212e0bf23a7bb32900197b066d41963066b019e1065e419a9064a4a9c19b8061fcfd14b44c93916f09e1bd96ac3803060a09e5ac1cd83c1c81ce1aedc959de1ee94e81726061d9ba47dcd849a8a001979066cc1961066fc1927065dc19a7066d8a944c02f9ac5ad0187d3f252b7204e22766f45a97e62c3f023ed6b96ba0e3062e41873064d9b8d885fc5cd9ac19d46b89a09984919d89725269061d47d9ba00065f819262a4066d42e2125d4e817ef7730094313050e5d4681751a60b0422646a17eb6fe6e10019b0b95c61b06e4f186c11bd6fb0019b6065c09f0193876f065a4197e065b81976063f819ad4eb7ae2a3063a054771888d68081049d2d03815c83891e01966060a4afdff436b008488f91aa03840065bc9ec1977065a0193776e57f22d2286f35a03247a477e001937063f01974065b819b4065b0197c27a064d819ab4e9fedba69076ebb1ac157c065891cd1d018252bb0ef7f90a62108047f950f18ac12ac3e22660096542044812b4f893ede9db90b80186467a0b35bb73117c7b72270fb0e697c654a05a808e05f5a893985f1df43f43f802730669403fb704100192d061a5a801b8183f00197e066ac18f20659019a5065881972270066a4197c06684192c064b56f82e1aec981af83ed2b56a18c81c956bf51359e884c01dd70b13346a46a30ae064c01b921750ba5408042ca5b29528167a0a73418324bd4a63bb1400c8410173567c060ed94e842c1069429530a04183b6ae0018ec0649c1926065ed3c1eb574e0652a10b04015080416ab1447247f0439520a072e548641001976065e89941833060d02ed5d5e001920060f001d0c901060060c40065c0197b065f418e4063fc18fe065dc9881972260065cc2a9ab5ac03b4c999d419226675a267647f57a1ac542610b04a4256fd6a43ab7ab2bd5631e867c47925bbc3a4183000ca6260589488d5730282fcb001937065e01933065841931065e818e1065b418fc23f065d018fb065bc19700ea47c5770a76aa22f6ae771b96ca1b0419402a5854100965160402a54441edba51905aa03e8bf99b418fa618fd5e99b82c4187b24d30190a2c837b4ed0d87548059f1bd516740609c18ea485895a47f01828060c45654a10b04e88ad11c1b997f4d728549320a042dae4f28ac10019667f94a446d2523a228254c8201001961065b818b5063c01968726065b48cc1964063bc02950cc1feca43906e5b292c1543a10b0402950d4107667967c46b5667f877800a6537056668632a10b041d4c82011c1d9502017ee063d1528842814616e5feca21906e5728ac17f5) (cond (Nat.blt j 10) 0x54d418bd067ecf5a81c183600cba13047941ae26ae7626b51ea065bdd4ee86c16b5126066c889c3b61520185db93a04006ae81b2f06cdc39c1abb6fe5e223d6b1060c41abe001aff06bbc1b3206ae41aba06cbc1b3806cb83983069cce30186b52f43366c0669890e25a2008432404182f141abc0eb06d6af1e41f11211e63bf649ec006bf41aed06cc01ab706ae01b2d06cd81b2c0e430a061a54b50c59a96b00190c5c10064211041a726fb1bc062cc19f1142f95f8182c0dca658041ab80e70696ab1e01ed0fd1e2063a0eed5277001aef06ad03801b28060a81ab7060ac1a385387a8060c94a41964060e98bd38418b8cb9531904006bdc1ae706cc01b2f07606c981b2e181e01d10ad2e65ee996810b90d9754805e80006cb41b2c07306c9c1aea06ab81aaf06bdc2ec1b2b06c8cfc81af8069d01860068cd4cc1d4bc01c57881a6577e067a8182106ac81ab1060952d8c2b20b70d97428052cc1c419ef4f707f001ae406ab41b2a06ca41b250b906c842d81b2b06b881af206ab01a7242663f5a1cb964390661d90e411c1a01839069d5518c42812661d8ca414240ac1d6ac406081ffc9721064d82e99fcc0e7754932b04d72e054210804f4a4060b4006b8c1afe0b2069ac1afa06c8c1aa50af06aec1aeb0ba6528058dd0a01a2ccb9743904183500b963505fe5498c4281cb93219061d24cac1534542631b0466fc0875208061d2e8ec17a3759642a042e990a8c6c1001a7a0a3068fc1af76fb0649c6f1bd1098c4281879642a040069dc6dd23fe01a069d81aea06bb818ac06bcdc064f4349115c90206a8dc9c18bc726063a5f90194006bc818ab641a3a069d41af306bb45981aea06ba4285b00a65340500d9743804ec543219050807cdfac90608c02594c016ad0765308040150c1c144ffcae43a1d0e01064c9d4200699c3061e5cc818f407672d6270600751745efedca109047cc59def00069b01aa006ba81e01ae000a651306950c86410f65fb6944241432951b05a00dca5305ed87b400b37b8001ae2069f01ae106ab81abd061ec1aba07106ae41a2a4a13e56aa46f7f600a96370419eb142e51ac18f87bb6eb065d8025d0cc11361b86f46f91bf0ee59bdd8932a51b058ca946c106089efd87e743f001abe101abd06c068941ab41a61d8c6410675c01d8c881065bc18303ded419221b6001a41aae00db98204006706abc1aa0069c0df81ab700db97205187f298c6412710be36c0fed9880765fb1ac1001a73067ec188186c06ac81aaa065b8196706395eb4fe90f72e5d4641ca651090421d442010019f706aa8186806ac01aa706a99e063d9f8c02a58c016e26e70bc061dc18b70d9732804b98887dca6a0403729541edca50907b7144241932a50b06e4f146c17eb001aa1069f4183f36c6ba0b47baa63c51b0500a50d963280765bb16c1001a7d068e81a6a368067a81a7906a841a244402994d4100a6533041d81876ebb0ec100a5313050affb0c864106095ebae570cac17a5cb97639058dddd594a8c6c1068ac014cfc19e1069941a7a069c01a746740ba310804c1627a942087eca6a05eaf298c8641432004069a55e000c1a6b1bc0020699c19bf001a2a069b7fb6e5a411e2001a6d068a81a6f069a81a383360699c1a6b066e019f3069a01a28068f01a710698018a206198654390521310667003ea59410663f84018a906294fd9d9d9a5a06a0683c4e21dae8ec167877e067cccfedca1907b6fe9ac1edfa98a043b6196010ed8748040361d841773ed7fa6b041879b63ca1b043b5d520175db63a040068d01a3c068a819aa067f01a2e328069841a39067941a3d067e8f061f593ec73b68fa9379c12c66d067a158255328ec1edba319076e3a9ac163afa6543907b27e9ac10ff1c3ac0361d081875ba3b043fb5d2010d75328075fb256810019f10688c1a36066e81a32067bc1a38065fcbf41a2e10187238f85cc0f3bf2134448598819bd535763d87ea6b056bcafc3956c05ec48c4880065f419ef 0x1001c3406bec023f066b0023b062b00071d81c6676f001c6776f001c6100a7623040072a41ca13af001c7107187b6e94a41001c6b0098521040071f32e5d4a41015a53d80071f41c790f9001a3a0076526040068e03d4022d37d008a41bba001c2f0ba7428040068ccda00228066f40070ad79c0071c81c6e6fd001c77071d85c40071b32e54ca41001a2c632001bf50ed001bf4070bc1835001bf3469001bf26e7001c66223007f01968014c8fc800718c1ab1001c32070881a62001c3b52f3ad001c22fca961904007080197b001bfa00a7613040071881c3acb97619040070a41bf92ee001c371af014952dc0070e41c35061c80067d801d9448101484c940070881bf21fb013fd3bc0070cc1c2f065b00070b84a000709b2d94c641001c2bcb9431904006ed43a8006ed32550c641001bb206eb8006ec71950c641001baf0619800708c1823001c21cb972190404ee475001bff06dec0070841bfd7ee013ac2f8006feca940066f01d948601001ba4f54321904006e884c4006e841a6d006a5ff0006fd3b7298241001be206ec91ec006f841bb1edba5090401a61f3001bee12d012ed1fc006fbc1bebcb9610904006fcc1bf298761090404b61f00019a81fd001b364a6001b35068d0006cd17f8006ccc1b38001b32063ec006cc5cd4006cc01a3f001b2f069e0006cb819bf001b2d067dc006cb01b3e001b2b004310404006ca4010c4001001b610ba210804006cfc1b36001b3e22c001b3d7a1001b3c77c001b3b775001b3a06d94006ce401484081001b3706bc4006cd97ac006cd419a2001b340669c006ccd8d8006cc9d90006cc41a6d001af628006cbc89c006d981af4065941bab06e8c1ba713b06eb01b2f06cb84e01bad06d901b74068f01a3d06be419c5f41a6a2e11daa81f46772007652404ac32e594a4100652130418a306ce419f77a4064ae1dae8ac1068f0b8cb90006dbc1b3f06bbc4cc1b6106e981b7313646d06ca81b6906e9c1b7e06e881b2906dfc1885e01a65a95432905a90aec00c84181065d0197a3694a176d00a6211041a3377706cc5e89717c52e066ed4b0187e061fcaa1df10f81a39543ca2b0418697b4839642a0440c1b325b8060adeed6e5ee590a946c1001ba106488db4816b001b2106c881b7706dd81b7a06dbc1b6106cdc1a3d2b4065bbfb7296411337b7b62ca1b05da002d94941fa652190436d9520113000193206b843801b3b1ed06dc41afc12806dc019e02360e53674cba46764066859f43652ca1b042bc7d48c0186a2a1004981b6f06be41b6e0ec654804b894e47b41868edc610905ab4b90006dbc192d43a06bd848c1b6b06ce1ea1eb43c8688032949c1173b92c51b04025c84416a906ba81863063fae5314ac1009842104006db83e81af006cb81ab60649c1b3006bc50d02d41b2806c981b3606ce81b6f068b019e106680196376176c064f57cc9ca6521904032995410b7a63c52b050dd94a81735ca54319045c7fb1486410b416a16c0e606698cce0f658a81060b4cd0cd44c8006cb81afe06c901b3c0f206ab81ae806ba41b6606cf41b6146267b74187a069b4187d0c197676076376476177e061a01a700f106b80193b543621b05ce1cb4006cb01afc06cfc1b3b0ab06d901b6506b981ae76c2b4187846067964d98762190425955c1a216fe001b2006cf50a01afa06ca82a43c41b6306b941ae406ce59155c82b45a82b8bf4fe08b50f99dc18762dca97069a55a41c8183c496a83b47c01a20064c761fb1ac1067d96e4cbc18e3d9ec65a060f654a81066b4780006bf02941b2606bd81ae006ca01b3906b841b3f06a981b350ed43a6735418721dc9930a700db976041a6463b6fc)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x48dd4891d90bc6c4036a2e507c2e93242c247f0eb2b200da422a343f00225ec0aa0183a3684ff206b8400c3671a60ed974805c3b924018a3651bc3b706dfdef59dcee0af84b83b65c6010ed9738041cb006eb0f3e0fca9319042d44bc1cb023a06ba429004f81a7270074ec300780184ecc4a4c16317312d00f941d384fa26fca65319041d39009532204ca44e41bab22a0b112a2680652254fe1204fd0a02ad00fa0fa8042f568010b95fc042d5a6010b16c404f00668004274ef068f80078c81e624a2001e61427066c00079c372bb1ac1001e3e078b93940079d0f880079d4cd00079cb65fa9ac1001e7243c001e6f0799dfe80079c01d6201cd19a00733ec7f65b040078cc1e2346f001e2446c001e6106eb80078c01e2006bf80078fae5f296c1001e60078f01a7e001e3b061c80729ec6f54b040078e1dc80078ec1e37069c40078d9fc40078d54d80078d15b00078cd4e40076fa95318ec1001e3a3ed001dbb6f4001dba6ea001db9654a63b040078d01ce4001e33074f40076d41df0074e40076d01db7001e2753a001e2a0789ae5b14ac1001db0067d80078b61da94ac1001e2a067f40077a41c7c001dab06ea000789e1d254ac1001da8067800077fc1dfb4ad001dfa4ef001df946c001df8570001df7b94c51b040077d4de00077b6d8b146c1001d7e06ed80076e81cb7001d7c073f80075ec1c2c001d7a2b3001d79543620b040075dd8900075d81ba1001daadbeca6a040077c4de80077c0d90007796e729d681001de37fc001db606ce800768b6fb1d281001dbf4f1001de296ba54a040077941d75001daf064dc0076b81a7f001d7585ba73a040075cd8f00075881d7254ba73a040075f50840075f01c77001dbb06ec4036952a001d79849752a040075e60e5d4a81001d77066800075da0e5d0a81001db22be001d717f1001d72839732a040076b9f880075b41c6e001dac066f8006d90988006d8dbc4006d8909d94681001b6006dc00073b8e800076954900073b018fe001ceb724001d24062e8006ce8c9d94281001d21074881bed019918e002e42e9001d680fca98804007599c880075941bb000c9c1a63001d6e4be001d29063f8032100db8720406370ecb8780400759c196b001d68fedca69040074981d363bc001d3d6f6001d26632578001d250758c1c64001d24362001cfe075841a78001d3600ca767040075958b17c4007593f2a5da41001d3b1e6001cfa074abfb6e964100bbc036e5501001d2900ba9540402eb068d40074981ce000b98193a001d31070b40074801cf0369001d295fd4a0001d2800c9653040074bcd840073b4ce80073b0c8c0073ac18fb001ae900a76500402bd00db944040073dc02ea508100ad96c40073fc1968001cfe069f002b6068840073c41cad00ac41920001ce0071a000738d8a40073e1da002ae46c00abdff80073a81c7a00aa81a35001cb9070940072bc1c2e01787fb195241001ab25f0001ab15e500a8d38c05ba0ecb838040073a8193200a88fdc027e063c00072cc0261cc41001ca922f001ca85e8009e837254e01009e818aa001cac0098531040071ec2e9d4e01001ce1072f4af00069f801d94d81001a7c0076534040270066cc0072899980071c82e9d0e01001c605a3fec5439040070f81c72eda5439040070f0dc80070ecdb40070e81cae3a2001c39465001c38072d418b9001c377f8001c36071b6a5950e41 0x10729c00a90780ae07606eeda00c6325051071841d7a3a554ee8014c844126554ca499818178d9881d6237f223207cc1af62f02270f21ef0f90f73ccb4032994411275a90ba6538041d792853b54341b11adca752190419a726d0ba532805fe694f186c1372001c02988fcf38ecca070ea9d318ec12e920c98484c8bd9508641066809a0600ca753046983d8df81cf8073dcdb9da5d0f186c17e01787bf00ba425cc82011af7603ab36b065f01d70264075ca9d718ec1006dc6d46b4ea4014ea88d83b4be8cfc1e2533c57b27e46d061380329d141ca7f54b043846f8398bf03e01b6d00ca64105d001d01e41848ca5ee98e810e82ae2f5232075946a00214c881190a4680413223b42a0c032988c1079a41ce96c9886f42ec022e2ab37a0e522f32e32d071983806f06e07c02ec03a50084322041971176005f88ac3888b07e46e47b42e06d44085f469cbd0e8c6ac00712210fa0e100ca65304f8cab4de02ecaad08c02292280bf1f61b61ea0b51b24ca94dd09c10fe9d318ac10b932601506d0748cbb0a90388a465373109c0ca09074d4698df8de86889b830ec179469d314ac10144d506b20a88029948c12e9462074806074c868cddc5d47ccdec5fdbd81cab0fe36f0bf33b33a12d00ba62604da8dbcc903e879c6b0cf0af08da5cf146c16f66f52313e116e072eced298b146c12fc0dca63804034194f0ba00ba65404b8d0f0cd4cd099ccac029940c11e500a9503041cf83353751a1060d8aaa9cf146c1143806a41bec53d06fd50ca542c1432650b048f82e990e010fe1001f71f600ca975042b068c78c0142c08f82ecc882e8025d04c126a0738082400c7d00087d00214d44c9398ae49d49e0cf0bc422250ed3652f806ca42dc4f005951c4c49d0bcc788bc83bcd88ae0c9d4d16bc8f46f87cc1cec06df9b80ca402990d412fc2b40aa009643004dcc8dcc908cc2d02cc3d0588a9c990884cdc1bf7729641a05c843d5906942c1073e89e4ca50428100d3c2f4cb018f62e42e10a8081cff6ba2a60f500c28e063d42f0cacb8c90f82e92e123e23c0bb32817e17a2602f21fdcb8531904390cf0bc0589a84ae822a41a00782a867b0f56a01ef160070ec034584ae46fdda9daca845cc3168073f4a90a944fddc81ce56e98e816791ec7782bb01bc8bdcbdbf29842410f10f00701ea67e677b9ec65a0763ae528100217a06bf81cf61740031e80021e80030b20032f70021f400dece092c018e727000de822b447000c3791ad2651e756c28b2f56a278933032f32c33126d1bf26a1f510223d07a2bc2601343243ef2b933b37106f0f00ef2721ec17c2b416133f06e90020cb8de06b0cbc9b06f89a4bd4cac798990a2f474ec4186a2c912908a8c3b8dc5b13f42b070fc01cca84a0a32d3771ab32e26b1bd2681f3008753604bbcbcccb898882f21ed00ca9350403298d4116116006a13c1b326d1e706dfd4ec1ce1070ec4ec01948441652a21b04ce4ac8ab4ce001bf23d0cbb563aa0618c9f440e875480512149cbb50f46d81dc0085ecdbc68c8fc7c81f0c909ed0cc4bcaf8036e1ff1bb149f08f4ba8c8c7c47bc01d90d01432631b047b00190c4c14a04611ac) (cond (Nat.blt j 14) 0x11f23bb1f42ee2ed06cdc8849c4490012b0f412c12712a0f648ccda941dfb33430d4b43e632c1e3077ea52e98e812e217c089c81bbb2a227b1733a03ef1b30748cec98a8bac012512a0f212940cc5a8c1df933228b4b23e41e143b14fd81df74220cab81d36077f0e06cec032a55c12fc0048c3c049c4a01df62be36b38cbda841df73302094b03e21bf4390cfd8cb41df54202722714ba0ed2a32a222b16e0689819ae061c0186d23b00da750041873078061c85ccfc801210f012630cb861ccb59fc1df3063887c81d6714b80afc2b8e8c5d82bd2e10ccde89b03ac2421077d08a4da41a24235061a81d7a007b729d0c64100a75400400ea0ec12112220ca802990dc100a6540047b01d61071a8ae018bc327679077bd2a0ee802994c81076d65ee99281079c8a889990bc6b5bb8b881be366b6f52418ff077c0dc81deeca532190498c1de5075c80329d5413741057e81620619000fa0e30e50fb0af076c419c1889fc98cba06a81be01915f9072077a99a01ded24ef41caf07194acdbac18fc1418b7077adbc8dbc1de3075c0dc898725cc8641cb7321906136dce813707a613e0618000bf0e10f60f70ab063788fc9ec6981bbc357d453b9072ac1c612af063e01b9d6e98e81077941de806cd41dac3e9063a998cb8cc98f881eaf06fdc1b273f107284ba41de473ba61a0459caac3b0713b060f403f11e007ab4f8000bb0f20bd241de25f147b3ad0a77da2771a26603233664244203633641ab0799cad0accac81d341e71652341bf1bd3af32c008752604fd51846239ca9f65b043084dc023377d1f64711af4703bb004eddf4eea5cb186c1002d772988241131074fcad800b30ea0eb0b507f5d22b833e076849e54a85d45cd2f4aaca3f93f83fd0cdb41e3e06b981d2c7770a222c00a5213043c90f41aa83a40a53c4e4dfd0ad0c400b10e907d075fcef0ee8db01db03f2007521504c9cfb4e88212e42927522f002c4fe0c947f1dcc5889c0fd0fd443a200ca523065cf14ac106cd5dccab9dc8022726e00ec655054804bd0f1dc000aa0ac0e252132f63b07638922a075e0ed480c1c765f77fa36426b13d00ca97004ec87e87dc1c71071b0ef1dbc3076bc4277127060a400a80e00bb0aa076b4ee1526e1682a00743072ad2285f71b9075d8ecc18b876c101da8071ac6b5cee946814b606ec41da6204ebf29442415b21243ae2214fb002f02f429c18b576926b16527d4fc4af1f606ef8cfd2d05e41ab81aa4300780eca63804480e986d17e0aec00a30bb0b6076a0ecd006f1e5ee952812a71b3075c0eb48c48c88850b4196510de418b22bb0601201fd087cc1ab533c008c4eb0c841da10791a63a94e806eac1da00d96438053d4007f0a10b722e1fe4f6324075b4ea81c6b5ec3392643a81f01ed0fd2ff0719cec81dc1da53a726d12d7ffd8ea97a0400b526e12579d3e2647213a07b8cdc24673354f44e41b9073c41d2a002bc1f02d09b8622b1fb22f0fa06bf8726d075a8e9dc3e1062a0da8cc41a17ad9a81da13ac4670d97538040365d481066b81823066c0ef5fdcb84d972a040361d58129fe0dec3f000af0aa4c9a03fc9a41d7c3a707307446d4611f63240f31a72617ec7ed3aa075f46c89981caf 0x400c24bd00334b9000d807c06ab000c1d0195c0031dd8c008db80201dc51a918907807107a41206d2c1f8ed4cb036d4ca01091d9df418a1064a41cbc2ac12b076a803841a5061a8aacaa0da128ad4f186c10033ea00447900406b22a004071381aa30040696818fc00447d0044b300432600806c26800706923a00617d22d007443b29d60100517700a87510400ccf4008dc0017713f0690621720653488094a80ce847fc025d508106e9c9ac1da106eb91b8ac9da09c91841832001944fc1901a1a5419d82c18d61c1d2933633506dfea5718ec16731f946b3281f800ba544041d7300ca945051b0250c820157166432ba43c61b0419f543b7290798000601050614984c4e5579d3d0c4efc89c8891f51f0cc0cb81bb90608c7851d9ce89e07acca0cf01ee3973c62b041daf7fa7fc23a7fb4393370608c1bbe0032e10022e100d45470f412584d4e68ac8ac4788ab453242b3338090b488c7f81ebf47947832b263076b1fdc1c36077f81bad1fb1ae36a2a90b607c005a45a90684d197459c4c8f55c6042ee1f932e32347b073f95a81e2307707c8c7b81f26469465669321085410804ca4cf899a552986c106de41d6623d078e8ebc1ba06b51a92a443322600944b6064d265713159531a2ae1be2be2ad1ea1e03361a91a7432088bc8b08b8cac8fcc9d99802c58581634774614601ea3a80c1d3e2382fd326266263075941d64549732a04eb01c762232a2016504b934895c59002a5d4016621eb323003160065f000c6e4018dbc030536b00c10c8c02c53f500a13a3e300b63900a2e900a43d00936b00836b0083b00073b000817b00717d0062a40052b90043620033a50023f4004b533346a620fe42428))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 15 700 16 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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
