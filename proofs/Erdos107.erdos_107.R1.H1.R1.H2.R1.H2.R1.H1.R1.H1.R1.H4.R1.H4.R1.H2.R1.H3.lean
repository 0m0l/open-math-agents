import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,false)],[(2749,true)]]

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
  (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42804e8d384d1d06878f007d08908d88c08e89a89e88c88e09ac9fc8d07a098c9e42ed71aa1ab1ac12106800dc98604372612010dc98580437260e010dc9728043725d2010dc97580469c4d04986a44d86bae1f18ac1245bc5cc7859643a0614e586c107d13007512f0dc87580436e1d60112741b4721f992c1008f48a89c4890214c4201184b44c84bc023b26f2241b823326923a07616006d13e0dc87480436e1d201134295071c87e62b0402241fc26b2221b42360dc8538042981d1400cba85045841dc59437210e011281670c02a1cc81545904a05a04a84ac01f92661ff2321af22a260231879643a044e44dc4d44af6e7f9ac1068fe643190470a85428044982a108601b84c62b0721398ac10db843804602e17192c1c85e64b0436e14e01dbfec8a0401ad22122c1eb1e92381ed2241f12331a12231f31ef0740baba8c64b0458858c5943a41c81c436e9c2010dba7180436e9ca010dba7380436e9d2010dba75804036e9d0100a87020402a1c48100a87220402a1cc0100a87400402a1d481879610a061e588281879650a045800261c9410b70660098735040261d1410ab874963b040261d541875963b07b7184241edc620907b7194241fe6210905c983e62b0436dd02010743108041d4c4201ba8c61b04182ea3196c100e64250403994941cbae98b0610e586c153a821a0402a084010a00640fecb78042a10c2010dba538041e01eedf255281ba5c64b041dd50e582c10a54218042a150e01854962b04013c1bb1781a21e21e717e1b31a01621b2130079dc9fe6b041a03c436ea1e010b50b70b90e206b0a8742804381d0098727041c6086582c10f8879652a061ca582c1edc6529042814361d658ac10a875480470543108042d10dd886810b20ec0dba43806ea318ac143a821a04016c12054a873a05d5258ec10dba548041b4016e17e1ae0a752080429d48601fe6520905486582c1dc9e65b06eb254a81003d436e8820100ba72504029c8081003c44ac5cd085d82c1009742505207d40036e910121a760a0436d08601ecba76906d325ca810fecb4804017a0f016a17f132edc640907b7190a41217640a04d0b2004c83904d85985d85ec4b81ea1d2582c121a740a0429d082010790dba21805086582c1bac972a06eb250a81721960b07727992c10a8fe64209061e590a810059c2e03f85c05b83904ec4a05a84804985bc4884e81cc1d03f6e8e01543f6e96014c1cc1d1200fdc940767f71a81dc98769057075bac983a04182eb25d6815c1d2e9718ec1601d0294c4201799839651a05d4e586c10607bb71946410a87538061e5952810607ae9f196c1875964b0418029d50a0165421090400a51340e113d13b1300b11251280f50ef13712113c0f31270600610620630fdba78043f6e92010fdcb88043f660e0100fd98405aec98769043f726201edc976904037259417ae9318ec17ae9f18ec10a4310805d7829cc42017a0e590681873961b05e0fd873806e0f18ac1bac974a05d0e586c1839642a07b71906410fdb838042a1d0e01ba7c64b0403b6e141874962b0761f992c10a7421807990842410019c3fc3d83e03e41cc3a839c2d43a43f72ea0100fdcb4043f6ea201cba8769043fb25e010fec98804ab9fdc6a07b718c641ba8c63b042a0c42010a83208060e588681983c62b0771884241002b01e02e83bc2982ec3ee5ca010fb97380725c842410a872180661f18ac1ec62109061e588681739621a042a1c420100731020402428402ea5cc100a20372a62010090ba0a4b9dba6a0401c288036ea581005000003f0436ea62010000003bc10b000dcba60402c18c1efb6d8c641001942c4026194c1001942bc026190c10018c2bc025d90c10018c1dc258c8201001841e0258c420101f0a700986330407c294026188c101d0a5009762304074284026184c101b0a100976130406c1f4026180c101907d00976030406c1f41f3b661da4101e0747f6e7b5ac101c072776e7b1ac101a0706f6e7adac101806e00db965040581b0036e58c101406a57b6e596410120684fb6e5924101006647b6e58e4100e0643fb6e58a4100c06237b6e5864100a0602fb6e5824100806327b6e5da410061c03b6e5410041403b6e4c100000037c15c000027c1fedb96904014600321030400c4003210104000000bf0400002bc10074003261841005400325d84100824032e59410061c032e58c100430bcb98769040000008f0400001bc1000005f07b72e5a41004140261d94100000007c1000000f040261d8c1 0x4ed8ecccccfa8e844f05acbe0d2f63889a1ce58ac1008743606a1f18ec106100a87430401d0c8410feca8804aca7e64b0403753ab006432504aeae3190e810c03683bf3723a81371382b817b0b832080402e1cd0100cbce94dbce9ce80ed8c944f42587e0ba0ba8ad479caf8780af45e4ae4a8803a637f3b53240dc6428044dcaf05e0aec5dcadca8003ba2ff37d3b33a03703ad36236c36a36e3b93a52fe3743a43723222e21292e0069401b42d0afc1a83cd51761f806b0e14479c5f019039d41ea07407534a9c4a8588b2f11bd09616d1675d826a1f91b9644c47903e07841dc1f43f0595a6dc17d26475e7c18018418818c03a832b3a136b3692fd3213733a313900dc765041b81bdce590a81739652a044b47803d01e44cc371952010c688695cea50a810b823e0b60aa00df8dacdf42d89ccabe169d0e8116226e0a7082e02a42dc9d02a09d4037b0b50ff0b30780a727327400d98decebcd88ce0ba0ba4406916b00874340449c4b003ae2f62f33a83223363783ad379364602ecad01801a82a0ae032e52e62bc0db8718041e418c1f4198b9803723642f13ac3763662e82f42b20a66dc1ea7560b90ba2390dba848043906e05b4010c85017436002a5d4810e11780770be07400bb4ea0e84dacce0cf0ce8e9ce88dccbb0d88dc8d80bc121b80fecb58042d0ab4ab058da00a98520428036e1ca0113813200db8740436e1ce012331e21a213e873960b0489478c6a44fdf0650e412db7c853a061ea50a8187a954a045888a550e586c10854218061e950e81b54c62b072e950a410db543804036e950100ddcaeccacafcd88cbc02a1d8c10a21f487a963a04588e73a961a0402b82bb2e732d33d32933e36d32527d06d0dba8280402a608811af0db82180436ea0e012c9d036ea160107c20412e1fb24700842160419420ea1ef26635e39d00ac4c88cdcb80cd0c98cd8d98bf81949dae1f18ec1087320806dcf18ac1087310806e325d281743962b041d07cc02a60c81381a436dcc201066687b80250c94114795ce590281839640a0510db83080402a332a3392f732962ea7192c1b8c642a0616a50e81421650b043ac4f47dc1f8f0a91feb75c64b0421d50a0100cc4becab0a80bb8ba8ba0c8ccc8bc0c889883d04a1e06d83a721a06169c86810b8310804020c40810db851806e31d0e81b8c973a04e07226a739641a05ce594681382fc4cbf99042411eb3c7a93b8c654a047b4371d4e010874218071d7992c11ed1ec009c4c88bb09e4bccc8c032e1d4122d0e400dba840418c1d9042010084102047f836e042010a1b8c621a06e31c868108742080449371f98ac1b74c62b04371d0e010db7438071d398ac1dbfec7a04023f2f92ae2aa26e23e2e52b02b22b42e42f42624c4f84801ac1b215258ec10f684a963a0520db85480421d042010a9ecba969043fb2e201124b8c972a04b1a0287f7b7194e41b84c63b0524d40db84280436e102010db8418041f94849620a0541a913e0eeba7c62b0570bcb75c62b059008bc9e8af4a809c88f08b08b8ad4a88a90ad08cae325d68100a98420612594e81006532704010840411b206c749621a047ec19003194941a9dc62a0613718e81b85c63b06ea7196c1b87c65b04361082010d84108041b212a54a8184a721a0612a4868117512aa7dc62a07b2484241087521804036e9d81b75c92b0436dd4e01007e89fca949b0ac49909f49a08e89f08903b41a53345fd5597603725ce0161913e1e61611c210c42010043102072ea10e410a8410806125886811e33157402332752aa23d2611403190941ec64319047801907882a1cc601009d08dc8f48bc9c47e48fc9c8a988ec7bc9a8a805f86885982d0037219410e1741bc37190e01b87c64b040319514100a8434046b86c06e40318c94140c0a813b) (cond (Nat.blt j 3) 0x4fd5094bc4299e360462361007542304da44e401d50cc136f4402e950413696e60e81a5b873a0696e10e8117f2f91bddb8e64b045ec01cc40012f943d0b8710804dd61e508681b8dc94a07b2e50a41ec943190696e50e81014813f52953bd3fd3e53e14b0fbc1d94dd086810fc3be435232d7992c12419404ec4fa4a24fc4f64f55315290098743041b5a3e236700a543404ee81c5d4e50ac10f7430f642109076e7992c1987e64b04ae94ee50a812b77773fa6281cbe975a07a5fd92c1013f93c52cd3ad4992f53c93b4018840c1edb61090418480dcba48044e46a4b873a0690ed86c1139274547321a0429504201013dd18d2c528539d1f53a92d53e53f53c93fd3d93f93a5b0dcba58044cc194ddccd0efc02e1d4810dcb75805f00b875404372e9e0100ba871043fb2ea0100ecb9504f84ea0f9c3bc02950d81129005432104ebd90b8543804cb09e0f80cb8bdf2df98ac1954e62b048fe98769072fa616810dcb538054ee1ca8153b721a0661c84241013a92952d43fa61601dcfe95a0661f98ac10dc543804ff15325ca8137301a0804ae4664e34344284624764e44a84ac4af43646c42c4a768eb83fb2560100fec94076ffb26813a73743e63e72cfe0984fb0ebcde8fb8ec42e4294c82013b53ba07120e843cc2e1d4e01a9b875a042a550e010a5954c62b048ce61f192c12ef0b8742804bc0ccc04a34610694b84693ef3ee2fc077307dfb19502410793773b3010d51a51cd2891b50c519d2d90fc01d884013ee3eb3f02a83663f100a731504019084c13ed00a87360692e5ce81a5b973a04ef4e84dacefcbd930fe983804eacdbba61d524136e987c65b051ec654290403f41b92631362e7012a52950951d5184f9d1d92ad0cd2a90f43c8ddc8c08bc8b8ecc03b25d4150031d88013e0ec7210904eda165886810613b3c97e42b04b1f72250ceb09bc02a1cd011fd26000fb119d1f51811bd1b8ff8f8128d0d0ba419c2afb25d0a4117d3a81710f423f85b973a0403f99141231fe42109054dd8868117506633e702c01d508601fe6542904043243442c4303f63b83e443f4754671f12a91b62e01ee1a40854108047bd51d886811ed0ac37fec97539042a88d4a83f994c641011d51c50ed1dd0f50a509d0e91c0efceccfe51850cd0bd0ad1882f8d8c7f07ec7e8dfc198806518020c850136e07836b1ed3702322793ca80a860ea5ca8107c0a612707d073a8b975a048f4bb41c48cc1c08d216e5ca8123517d2a017b2b700f911c90d91c11b10d10d51ad0f50e8ee90f000000bc13ad0b833d1f6060edb876905e3781f0126129ec9731907b2e1da410e837a13a3790e412100dba8204dca12a5ce8185a973a043fb6a2012261bb0610853208049b325f98ac10a97218054ea5ca81278ba5c62b04bec97549041d485d5028126e00e652707f9950241437652a041d950a010a974380403950941c97e54b0403ab3b93773bd425642a5d4e0106c5d4dd90a8106c0da52180498ae3150e81da5e64b05d78abc9b02f315398ac10bddbfec5a0403e93fe361131120130010c10b0e90dd90c4fa0ff46caea718ec10a93108041dcbf06d4436833e93c621a0428c3eee3724e8100ec50ad09cfd50b0f84ef4dfcdd4fc1098ebcfdcda46b41d0be46c46c06bccd4c0543208041d0c8201084320804290c82011312261632f70dc8548046ec58c03194d412ed1211e31ee23022ac85e62b048c42a14860159485d82c10a975280404203fc3ed3b24213ec3e53fb36a3b83a433e0692ee1a71a61a500ca97004ca610e58ac1171061796839652a044f450632293202fd2221b2246ec3e42e10c2012e42b1227348c88d08d88d550dd82c1e65430904e3403e63f93f537f37d3b53373793b13633be3f43e50622e717d1b316c17f17e323c97e64b042a5d0a010098741049c46ac02e1d1010f100ba843042e1086011fe00a84320610a582c1239bac654a0403995141c97e65b042a5d5201543761b0489489829508201a5b874a049fc6a06cc7bc6b4033d (cond (Nat.blt j 4) 0x11bb135a85b63b048d829c19802e610811a61a70a24e000a8744055dc2c92f82e02d0fb4fba12e54e813ef0a3849521a04067166e66c67067267963d63c62f67862d6616640087540050d02841e1c743f61d2015284b10730741b31a01a117400a98510510a952180418c2b92e15c12dd1d21f7256810b00a50ac5640ae019a999199978d9c98956e98dd7fd8f589d8ad8f94912b43a06bc5e801d950015332a23bda75b62b043729d60147b6d90a41570365a74c62b04700a8746041855a023f53f44b85644b10199198d7b98c98a01d41a141a81751761ea1928c2a15060126f16b47cec973290612e5ce81019818fd8ed9858ad6c19a1891090b4f94a20710641a41711720fe5842251e61f585b974a043ea15201017ecfb6a3725e81754962b043f6a16012e6a85b64b0406376355f25fc06971d17c0f659123c1ed018dd8d18a57e58c98d98e188969d7bd7d57cd8a98f98fd8c17c57ecfec03f6e9010677ae1ff9ac100fdb86053b51d8372e0a0100b9822051e165c372e12011751621630ef4f853743600b8741049a10f82f924f900b754104e883f61d60187dc94a043fc8a87b64b06a1ff9ac1ecb6429043ea086011dd6590a8100a8524046f006256235e05f96265f85ca2c5a84dc4c53b002a1d5010f9229a53b61b043de16590a810053102043cd4ac2a144201859421a0405fc5bf6265b95f15bd5fe5f25ff874961b04f0dcb8580402e614810dcb8380402e60c810dcb878044f44a84ac2dc21d50e01007541606a1ed96c10075210043f6a1e015314ac4fd17f434433a8dcb5a0512a107607787b954a0549bb2e54a41077017e16817884d04846ac252f2005ef5f75755ee5b15e25715ea5a75ad5f65a91330fe0ff1201214e10fa0f44a816252f52c53100b8712052990d42ed4c402dcc5410dcb71804584019484c127200b8736043c02d0af93892b14810dc5d0ddd3b52c10b12c50d12cda1750ac176017a57c57a16a56e56956856ad58d6f16ed7917c16d56d04b43e03e86903e43ec3b92882b50d0fbcfc0fe01d4c820137b2c7987a0fb43ba92e14e810da8748061e594e8126c071b85c62b04c9c2c41885d47a02c909aa3725681879521a07b254ca41edb95290692e54e81016dd7995f16c57955d85d96c16816f44883b43bc5e43b82890a50a0f91b0e3212d874a55869d0dd48681005210305a851960b072f99528106643b851a04f013f15d17816c55e96a96ad6dd5e16fd5d81f03f02f55a43b62b052bde0e60e81720e74223bd0671623f7006421204ef50821d6586c11ef07a46e0065427050c87e65b041d661f996c10b75218069edd4e8100b7544050edd4681427f652109052982dd086010dcb438052992c43721ce010b87438042a1d0e54ac1e97f65b072fa5d281016916956b56b15f95dd5c16996815e13c4032d88c10e80b50b647606243de65210905112f0c75218042dcd98f90032dd5c10fdb87804cb6e372568122dec9542906a2d50e810e94b1a95b62b060e548681014d96895e54e96854c95b4a1250be0a90ab1350aa3e53a03a13a932d44372dd20100b87320402e1d08147243e470a7b853a072e3996c100cb855079950c641221a7b543a04057953f4f94be57852953356353d53c5645700b50a00a212c0a13bc2ce004210304b421860b05084ecc2a610a01234435841960b050e09191d81a46972e3992c1a7b943a04d4640dcb73805cee10681015a15c14d94a94815bd4e959d4e148958c2b01dc1e0ece1d6582c1421750b04ea90b50c42dd50a010043212041d41d90d8372ea2013fc1aa3fb3264a000b872206a2e1ce811270dcb728051d72df996c143f1272ec3a1014a94a54f5a51c078014f15953ed3e54b53f54e93dd3fd4a54c14bd4e15914f42841b803b2e1410f706e067061 0x144989ade1ed486815370064327041f8a90a896941e09bc372d520100dcb54041de1ee50a8100b9540043fb69e016202f9a54c62b0443f857b572a74b63b0549869c3f69d2011b907901ca1da5d9c5ec5b85bd6a96a4ab036950e01da8e65b04cf05d76bfb168101d99d8dbe9cc9ae1db5c81cd1c89ca9ce5cd9c99ce1d945dc5b801cc81012322a9223424a87b63b05a9a1ecc8681217320a059fd49402d90d410a732080498c9905905941ac9c49c89bd8a69d6d92c12674f30da8758044ea1ed506810fb46d0ff5a933a63c3a000a743405e22e1159f2cf98ac14f7a7dcb3a041a0601ce5ce9cd05a97cb2e7f9ac157adafcb8a069f7252810fda7580407346e86ff7207337247276f672672f6786ba73c6f807723723816513813a2782652661f22395ed00b9732042d8aa8ae87a999d9a18ac7d60ee5ca8106600b8751060edd46815e55a906126653b5724a8ec9751904da4b90da83ea14e0156d1240f038ad0025d0dc13c072c6e06f87256ff6fc6fe6f772d7276ec6ea6ee7336e672b36b3ed1a927023b06b0ae0b006f22f2300b113d00dcb82044cc4bc4c48f08f5790df41a4b957801a18fd981c7d6920ed48681503f69ce010fda838041f02a1cc2010fa873804a5314ea568a8fe65a0403f6e1014b44b36201d6c849d8a84cc3e001d0c0010074310047d14fd58402e150c10d7aa1f72d6811221f601bf9badba898c8c08a97943e87cc7ec7c806bc6ba6ee6210ae3e15712fb01ba5ba1b85afdbbdae5bf1bc1af5c91aec4b848d157626122e23352fcb5e62b046cc6908a47e29f72d68138d2d5c96b5595ced08681565cb4e62b055b29f72d2815646205f75fe5fb01ad5bf9bd9ae599db85b89be1ba5bfd55ac12800dcb8404cd45b438403fb68814b952013b6a1da41dafec8a058c12bc06ef6b06f96eb6a66616b66626ac6be6f16e26e46b46bd6f36fa6646e56b23d89c48c3e0d902f52d93f54907ba0ee50a815a307307550f5a662583b721a048d08848987f402e5d40117700b9742041a60ee54a815660dca838042985a47ecb38cac7bc7c01c42e82ed4c86aae76a1a815836a1ce01061ca8e62b042f83d03fb296013e643b0a30a0081cd2816b0184f9419806e66e46a36ba6a70f80eb0ec0da85380533cfd96a14c9796971d0e8160fc819406e16e36bd6286b46a26eb6e467e6786b06a66336346af6e56b66a06a46b70097325055e0cd41f489c7d07d4c88e909f45807ca9ced8ac100a9736042a4c82010dca7380418418f6e7996c11e11e20630ef0ac0ad5240e20e30ae06a17c262a8b953a06a2d90e810b10e70095327054d10b81cd00dca8580402a14d01853b61b042dc2e216dc86812c36a0860107d00a8526042811e538040da85480436a10e013e34e84ff01ac5889acd8919d9a959c99f99f59d1a901f51d87d85c06f5aa8b974a050a96c2a31d0e814751aca5b942a05584eb41a8ef0369d0e013806ac6a867f1f11be566072253bc78d2e0062a6b466067867067c6ab5fe67f66c66a66e67e1f016a3910b700a86340402a1d8410641bb23f541c91889a95baa2dd4e810da753807b2dd4a4100dcb7406a372de813a20cc36a2e552813fd32f0ad12806a3305365ad167019d769ff9ac1dafec7a052b31d798ac1019f99f17e5a999bd98d8dc2c029429878c4f4f88aa42ed6d0cfaa2e5ce812f1019f19f59a58c59bd9a19f99e17b57857bd9c06806847846b86bc4ed4dbb6d94a410fa4af4a74604be06706648ad8c1829cfbc297b25d4a410600fda84806a12d8ec1a8b654a04fc449806745e967666767e63566a677))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x106200183b06098fd1ff9fb01863060b82f018627ac2f600dba4205636019bc053b672306821a750a07fb25da416ea6ec002e1fa0fc0182a5e95a3775fec65090485d9428101f942bdebc1825060a018327f97ed060f418200b17f70609dffc18217a7060f1fcc183472d6a128ee5da9da45b13d19801dc1e01e5dd292e60e813ab33a490f8025cc9c13ec6796666e84ec17677000b87210578c2f76df98ac123706b6aa128302869361ce81a4db73a04b4ef33c754b63b059e59e04bc01d4c80107e01ef0299e99f91fdddf1df9fb9ff9fe9dc1fa818337e87ff7fc7ec0a40a87f87f6060ad8dc1b81bc1c1dac9a12cdc9d1ac1c4be5c945bddb8967863a7245a663100a874204999885c8a9ee54e8132f335170a54b63b05a88cc8cc518d9d00261d5c167262f67f6372615bb262db8e65b057893942d01841dc3fb692010b9a4db53a044ac1d807fd7b87b47f47e67f607e77e7ef7f07f27687bc7e0060adef9fddf89f901f1dd0291fb9a62f0662600691675e706a3200670686270098327059a5bf9bf02c7fb190e41987c63b05990c90c95d801b128113ec72449ba18d802a10c0166e3d7f989989dba58bd6cc02a14c016393473aa63f141c92abd950c6416f566dbac954a048168ec9f65b042bc901ecdeac1edeec18227ee0777fa7e56f66f4237fec6539042c98e58acca4aa52a01c44802b407bb7eb7f87697e30796ab2f44bfa8b942a04ab802a0848116232600dba7205a9daa82a7b27d92c1daec98a0407f27b57e57d8bcdf8c89a94aa52e407a20727e27ac06c76c7bd7e57367b27627f97ae7b47e406a06e7be7bc7f16ed007431304ef00261d1c16256e90b54772bd7325fb496cd62ec4d42f31d79c029d4d0100a754604a929ee10e815f454ae56882c19fd2ac61c8242829f6d0e8130b01dec1adeedcedea5cf5eac195d95ed9eb5ef5fc9e95ee418c19dedded5ef9fa91c8ae1cb57d8d5ae44b9db99b902ad0a98b8e3cbbbfb1842414dbf5150be5267c2dacc2b0bc95fc2b4798029d4d814a787b421a076bb2e2811a51ebdb4e62b043fb69601854b93b06a36d0e8162f2bcb43c61b069772d28101ee5dc1dd1e8187bf77a73077869ce9eadec9e89df9ec1ecdf9ddf1c7ac5eb00e6325076e798ec10b93208047e403994d410ff5ff12012263557f00e643504adea2e50e810094327059adbb0b9002ea0cc1db8e63b050f8a91be5ac9ac0ae8aedbdb2d8842416213616205bda54b62b058b17907b86c802a14d812875e25b956f0ea8748047b8182a3b2d681db5e62b06d4f18ac1a8db53a0407ad76e2bd2b32b543900a7436069ee552810077aa77522f063439daecb5a042c1d009739725fec63190401dcdc03fb19410057a67a5fecb9690400ddb403fb718101cc5dcc26e00c077f77d7a776473e7736f21b11a61a72e423e6e06b66b41236e14616e375b88077f77e77c73376b76f76173d7a673b77176a7a077a6ef7696f177273f1211241b01a31a40751a72e32b02b123d2ae6381230e206c07443e79c87b953a05aec95f7657a57a16957d56b54c7b254c6411d6a15856fc5a01ea9f7256810dc9548044c06a110fd8538044b0d0fed8780523969d0916e05ef617992c101cc5bc5cd5d9dcadb99d8dd89dd9d85ce5da5cddda9df9ccdba49e89ecaeca888d43e43ec1901b10d941a817f0ba59ad21ee54a815ef457855f56945cc37294e015bf5ec (cond (Nat.blt j 7) 0x46b9a1debddc9fd5fe4fa9f81de4de83956b4186d47e1235ed739006521204ce5d80186adb7e65b05f9036dc860173d42642773b942a046ecf856c2df250a810a41350018b81a2063cc1878061b018f4063a818fa064bc18e6063a069147737725621210bf0fd6e96fd0ea873805cc819018664b27671002e5480100b9527045d5df8da41828060ac182d17a5b07645b51745b30018f7061d018b4063c81868063d85f81923063c018ef064ac18e206391cbcdbdcd90802cd053e0fd4af76476f76e0bb5a30618d1d03e5b95be52a018382d6bc932a0ed5aa3f007f53819cdc99c5e4182c060a818270608c23680018e5063d468c1922063bd477c37712837d43b952a04de2d3254a817a6dbe974a040062dc1873061b212594a81438652a042c00063bc18ec063e418b4062f818ee176063a018e7060c418303231f37bf361775fe65109048bc8f804b217a062a85d018e60639418f9062f018ec0765438050bbfb1952414a40f223b57e0b9543805988025509c12fc76f1ed0018a50639c5bc18af061ec1839063d018b5062e418e8062cc18e1063f018fd1750ac720060d1ef94c1bccbc4199cd1184195081135fe1fd0ade96e5d2813ed7327b673446125abf6e398ac11568f6fa61681dbec95a050a403fb25410018ec062c418e1063b952e60a8157c73442853b821a040063ac18b8063d018ae062f818b02f04a567d00db85404182857b7a054b972a040163062dc18a3062ec1879063c018a7062f059418b3062d418e8060a0533466864fd1ec9ebc2815a02f91b5ff4881bd1fbcebcef9c9deacecd9b8bbc48e0ed08681124123128a5db43a06d0f18ac100187513f062c018b8062cc187f061bc18ec0629c18b5060f418b71631650639018b154fc1eb81f53a9eac1f15902e91a5fe9699bc36e798ac13e70fb3757657767285aa00b942005dc4372d0a012d0acc4b20dc7408040321d0c100cb74104eeb73f21e8153b742a0403fb21c13f6e87f64b06d71d0a81dbe875a04700187c061c818a40628c4c90c0ead6c4ed16cc0061e418aa0629c182f0619c4c418a9062f818a2062d84dc18a376936877942041d4f186c14a6416c4ec5090ecbb1fd92c11e53b3dbec75a04ae8fb836d48601638b5c942a0599c2f8d00187f060dc186b7f5061ec1821129062e418a4060a44c41861060ec18a3062e0187d77a6af00a9756041a12d499019d3acab1bbddd94bc2959c5a95bcdfbdbfd9bc195bf8f0feda28043fb68e010ea00dba2204036e8c8100dba5204dbac873a05dac032e954106376b537641a07fb1906416e30db95ca1bacfd58b36fb2628163b001871854c62b054cb6fb21681533001872061c1fc818aa7fa122060c818a9060b018747ef7e165b95bc576f0ba4c62b054801d99899d9095ed86e0e902e040ab7320c2b8e7bf6def9cb4d6723ef6e5722459a13984c62b0544c006294183906298183d0618418710ff06773277d7345627bc7a27377a55fe7a37a773137a7330ab01fd0182e0fe0629018700f80618096e4280260c941009852705e806bac984a042a189c02610d41062218430a05dddc99d0e582c177b0018397ed0609c187e0f7061fc1837060841869060edf9086190281fec640905aec03261cc13e239dddae1dcdbd402e5d1010b9421804369086010098427076bb212810a984380610f186c100183a7b9060b8183e4eb6bc43a982a05ac407fa060f418697ba060d1fd0183c061c83a818700e27b77d8ad8fc685ea5ad9af1af9636f410b819490a8752806eb21d6816b326446dfec876905ae10e11acfdaec85a041ce15318ec1985c62b042a615201001861060b018207fa061a5ec9fc82f01824060d0388874d9d5fda9402ea11c12316ab2860b8721804029c84816a677d6f0fec6529041adc99ad5acdadcac837254a01 0x1067c0196f0689419e9279067f019e70e800ba873056d4192a527061a07d1dd949499ea1ed8ac1060988f48f88fd48018f35721e9062c1521c868172c00ba8750480ed37e42476c3b12b66ba064e0369d52010dcdb6bb2de813735b60019ba065c019e10679819e8064e819b60678819b8067a4196863023823923a56d1e4062ae92dd4e810db75480401d4c5c1062dc78c185eaccf4df8fcc0065b019e426c067e419aa5aa067941936066d81962067c419fa0bd7fd2344377d1151c08dc3e3f995064142d062e1ac9bbdbadd2594a815bb437651a05da018e75ac56666d4f4063f40066f09a01978064c819e0066c0197c066e4193a066f8193e066e819f6066e019e10619db2cc4335f35f471fe44ac3a41e81942e403b594c13300630656ac0667e24fd5a61c036ea0012f9a87d65b04cbcda07983c1eca936e0e8184b952a0418e17b3438751a040065dc19b5066dc19b9066a419b2066cc1933064dc19b132a741860073782c9f6a60607bc06b5a60818af0c0066e019a8066d019e5066d81c8183f74185290188ca818c1900066cc19a5065d419b0066c41931065bc19a7066dc19ed066e01935265064a50a97a97ad35920b0060f801508481009542504c99966d6e10ed067005421005d52586c106d60014841414e31f7063b98fa12a54e81738543c61b050e9d4681060ae92e54a811e05f3bac754a045ac6fb6bb15281ec7f65b046fbfb148241daec74a04b743c61b065d314ac15a000193e063e08b819a2064f01976065fc19200669c19a40668019bc06490197e23406590192c06698196e7bf0f16c182d79f3f95b95ba751960b042b9f281f91c1194186506a6796dc6572f624b67467231ea138d5b1df56061f80150c9410a01c187a0638029d50e010da75180599d5b20a9d468156e668084ec4a4183b45aa01d00065c019a022e063f8d0637eadaec97a041a01f4183e060a00064d818f0064f81977063e018fc066d01978064d0197a065f0196e066ac1922065f88b0193c61968bbc02ea54c1060900254c94187a953a059a1cea54a8177d4b856177600eb653056b16b4372e8e01464a3b952a04ec0ba4368c82013ad0a900da83405d52582c13a8098ec4b5b12e76e001963064ac18e5065cc19a3221064c455a65a77fa06ab8c952a05485902c17f912b364500064b81966065f403b194c1b9e654a059e16cce890e828478c0063d41923065a41925064f419660639c7d419a2065b81933063ac19670668c7ec192b533065b418bf7a60b800ba92304182c00a94200436e90a017f95a87f100a95200436e94a01071005321205486182c10085325055e15e4ee1e1b53f11b80793af63466d65da128d4b1d849194f65f195281f542109044efb1bd52c113b63e53297c642a0401e8062c818e6065807b818fe07753697c652a054bdfe54cc3e65d7192c10018f3064e418e3523064b47ac18fb1e5064bc196a064f50a0ff40210c94173400fe65505b8467f51347fe0f5133154c434272ec06e36f73548861502816210018b7064e5fe9e8dfe086950281001964064a59855f0dad08c1a8ba00064d81926063f0196b062a13f01930064bc1966062d019280658ca7397ab7f63f50087212057f08076541807f9504241db9e54b07727952c1a7b942a06e3250a810ff3637ee0627f12e03fb0018a0064a018f01bc063b018ac06480193b00a973205cc3b6d95241063a7b652a06e3194a810fa33e7e976eb194a812ba3f50018e60648419240638018f8064d419221b0064f418ee064a1d841cc187512b4ba0ed5b50627a14a63deddde9ff4182125ebd16ccf002e1cc010fe3ec5bb0b008ecd3f5df13ec1872001878064ec18ff064806d018f606498fc15b84b49dc912e0b95428042e150a01fec954906152582c1b7c952a053d45006a018fe062f818fc063b818f0062e018e6064d418e80648018f9064b418fa)) (cond (Nat.blt j 9) 0x1069881ab106a941aa206a901a7406ae41a70069b0cc819f8069c81a22069f018fc6818c196406406507157076d5b52e9067c48063b01926252ed1e1cf8a2c7065d94e908681a53c61b04361d4e0100a7532048b80329d54148d40006aac1a3c326069dc1a78067e01a7c067d01a7e069b81a66067c8cb01a7f067f01a7606acc1a6a06b76774193e5018f6ba6210905d7950e98ac14b347073685a964a07fb2a5a41062cc2dc5f018bb3eb0fe00a954204025d51c1769060801888815916a4af419e5060f9295bf421d44201066a4187ca75c62b05d6908681223063c5d76e928185dba4a0690f186c10fed758043fb61601d7eca4a0763b29e810d7421804361d0e01066800069ac1a78068ec19e6068a4be419e9069b01a39066f5fcd51f361bddee8b843960b054d9ccc19b76f8061bded4197c1c18b21018306ef008543604197685a974a0400698c19b9068dc1a670053214054e9c8681636064a00069c419e2068f01a22068d019b6067e01a6506990bb01a3d068f8bc81a78061f428459818a53b57ec6ac6ad17c0c1924387b1162e631530066c58d818ae064c998c18b023a5bfdaec95a040068e81a20066f01a6f067e81a630698019e006988bc019b43d4b9fa8c1ea73b004310004010c810162a62d72907d1622311395712a5066b5cd02a50860173a87a943a0418ed060918b1cad4ea50a816e006294186062f064cc196f63c00a52120418e10da74280418fa063f6eb190a81bac742a055886cc9cf6bb1d6810ba1b1358d40067d4b941a64066c81a6c068e019bd066a419b5067fc47206e85230741392280064217040190c54106099fd5c91fedcf06f04a58c8183843c064ac18ba0019f6068b81a6a066d01a61068c01a24068d01a35066e819fc066981c44d8f9c4b419702ff46d56d7237b5313fd3cc18f47281ab0649030064215046e90e98c00067c019ea069a01a2e066c81a33068fc19f42ba068b01a2b066b41a30068881a32068901a62284acbf5c853c53f418f2726209466065b95ac6a56a418e106f1343e546b7b30655f90bb061ac18733a30b9521804197eedb641905ce50cd4e94e1d0a81a3b942a042a614e01060a42e07811e02e418a163f6f45f00ff975c62b0418f03ff0019fd067cc1a2506890accef0a81cc94d5cd00068a819fa068d41a2b068a019f22b2068901a2343f063a93a4196c065b419323687335340019e72b1068fc19eb0689c1a2a068d819f9068a419f70688c19fb066f41984884acef1189ea9c5f0065955881862065d9288fc50b1cd4f7b063606084b0ce95ef9ff8ecc196b7ff84b972a05dd1d810f018eb18d9c19352263f80636712002af068801a280689419e9068841a3d0679419f9067cc19f5067dc1a272b1068d019ff065d0481a0658d581280fbd0a9cccd6345ee7ff25eb81860172769d2e4ac1061994c078decc18c4a0ee50fc18673773a43b1009742705bda5d318ac16bd0639ce950ec543809cf1c3ae5f10019fd06891cf6a2dd0e8122006590d840067b419f36bb061b8fd57900067b1fe9db9ae8fd00068d419f9068b019f10688019eb5e600b8757050c1fe94e5fd1cd9fcd4e10868137b063b5bba96dd0e810019b90688819bd067d41a312a9065ec19e90689819eb067ec19ed068a03d0b98e5e200dcb86051fc788193653352b52ca87b61b049c8d5819663af1c183c843b61b050e148681438721a0696e612813f3062e0186146013a7352b2543871b045f80066c4a849ec197b067b019f1067e819f40678c19f3065cc19bd067941a20068a419eb067b43b0af9b8865ba064bd4b14989b07060b098c9909954908e0186d063e5dec7e55e1df54a87be5cf186c1062d47732107cc187352d5b5760b73c61b04db0fbccb212dc86811f91ee1f00019ad066c419e1277065dc19e8067b419bf067bc19f6 (cond (Nat.blt j 10) 0x10c1975065dc006cac1aba481af206cfc1af64cee01ae80c19a406694a069d41a3b067c01a3e6adfec6429041a3f068ec03ae06ae01b29069e81aa606cf9006bb81b3d06bd113b606b988068b41a2f069dc3066a819f7067e1b802062bdbcded01a64069cc19fc065f419a056c2f9066b419fe001aa106ca0eb41b2506bcc1ab7069e41b3c06a94b06bb5006c9ced41ae51c1a2c068b81a7654a973a0419a8067d59f40150c9c172b2019a0543621b0402a50c016fc067e0197f7682fb2f4729650a0458419ac060b9a947803a478403a7069fc6069cc1ae93af06afc1a7b281aed06c881b3606badc9c1922064901925064a402a5cc0100a9742041a6e061c9fb818f032c7f80e2439621a04193a062981931060fc0141a6f6ed00506ba01b31069a80101aad0086210040081aad67a001ab63a006bc81af1069c81b2506be01af906b981a760699419311f11351fa064e51a45f03957901996dcd6ea141934070065d0a98321ec418fa7b000a742104182300df81aef069f01b2306bd81ab406bdc1af03a406ca81a7406b901a630e35e22dba04cc3064c81b819722a427c0645b50609c9f8196006589ec98b4192f1f8064dd19cb9c7bc8b9ec5ed19c5f948d1ce9086812eb063e019e3067ac58c5cc037c06bb4de81a7a06bd01ab206c841b2906af81af506b881a7206bb8e881b280e15e0249e81a610625b3060949f0193e06581ec1b9819e3064b44c47d819354650649c183574a521a0418f70c196d22b00a543005ec019ff66d065b88c019fe2e8001af106abcdfc1a6f06bf8ddc1aa506aec1af20698c2f96f419f6067e0677d62233609ce81972061e019bf6bc12000de01ae937637e06bc01aae06bf41a6206ba81af106af81a6e0bd5bc00cba75041a3c12c1f12e0067941974060ec4066f819bf6e177b064a019304600bf73712a0e4067876fb25e8184a753a041a018747a60652ff065a4006aa81aae06b981a6206be41a6706bb0dc81aed37a069801ab606ba01a6a06b901b2106ae1a5ab0b97b577d5b81295fd5fe00ba613041a38065b4f543a61b0695318ec10609d52a58e8106490186f7a26a406f063ed154a321a05fcc029d5001ba3c62b052ba136e8e8174dba3a043fb612010fed748041d35fb296810d875480435d48601064d800698c1a7b068dc1aea06af81abb068bc1aa536b068c41aad06af41a3b06ad41af206aa4193f06494b57c0aa5a97ee2657b607f7a60fa5ee322068a819376e828183e4f418015085817760054102041d01841942ddeb0188197e0818260638019819c9a4193706806906a06b06c06d06e06f070067bc0068e01ae7069801a7836806aec87eb2620a75a67a30ba7218041d419eb061fdcf80068b81a7606b941a33068a81aa4068d81aa806ae060a57a17695a406895c754a62b0552a5ca810649018bb065e59c8182154a721a040069c81a2f06ad01a7e06ba41a7c069e81a3206ad4d881a2806ab01aa0063f025730a177d7651ad5e52f9063a419ab0c4063c59b5b36a4c1922185001a29069c41a2e06ac41aa306acc1a7d06ba01a7b069e41ab43610689c1a7f068c41aab0a077c7640f01ac5e42f85c1cc1d01c81973201834063a019aa87a965a0418ef66b6419201418fa064d21f6e96814163670d854380763b29681001aae33606a9c1aa8068a01abb069b0cf01a2c06abc1a7c0eb1b027f07b57a0c19330669018b1060d94801e08d818e7063bcffc4c869c19fb6a0063e1ce94868177c768735766765001ab906a901aad069a8ce8cd01aa506a981aac06b841a2a069e01a7c0e9063946b818ed3fd07c062009752704196e06a065ac1833075233078675678577067e019230a0219f418f500a7521050e948681063d4369c8601064911f04a821d50601c95e62b05506582c12b70019fa 0x1003081816e800c1b6e215d800d20aa07e003067060e800c76c18a900214190197800206ea96c4015106000506bb5de00152065d80191065c401c1b640a106af001c1b270a072f00606c901fd4e18868100506c881f50e18868100406dcc1ab400406dc81a6100406dc41a7600506d85c520004741b606f4003741b3f6f200206cf8f00206cdc1d01aba00306dac183900306dfc1b6373000306ba1543300255a94006b0c1af606f06cc81b6706ce1506ad81a3a06addbf81ab5068d9bb000c1b233f333600406cc01b79066f000c1af3007652004006acc1a41981b2906cc4806ccd106d881b2d06bc41b6e06dd81b271c1a8fa41b3b775007521604d9c506ac02a1d460163a06ac01a367f406ab9be1bc402e5cd016e3066b01aa0069901aa2066e402e60c01069b95c41a32063c1a6f77f16a0365001abc10306ca01b2e301b3d06bb01aae06c881b3606bf8194942753f060ac186806aadb841a62066ddcd45ed3bd6815d418bd00406be4fa530030636bd00206bec1b33521001abe06b801b2206db41801b6e1de06ce41ae806d941aaa06c801b386fe06cc81afa3e606bd850610764208041d9086013f2067f018a8009643004192606a80c9018246fc2ac12b7fc068944b1bb55a5cc8182f53c1f41f372d22a26c56e22c062d95e40141b6162000406d819c000c1b3f66b00206cf9990040201806ab41af75c1afb06a841abf06cc01b6506d901aed3bd6f53b5068d01a36069f88265266068946b41a26181a6b7f86fb063d5b9dcb1d658868100a751404300a7210054cc19eb062b48915c0006d84ec41af7069f41b2c06aedbc41aa950ee41ae92c4261262068841a30068c81a7a081a677f46f7063c5b8c2b019731a97284ff6ae))))

theorem ok : empty (outer blk 11 700 12 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 11 700 12 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert x14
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
