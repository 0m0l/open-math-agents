import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1

-- Machine-checked case refutation. The case split (the parent reduction) is by `fastnormal1`. The checking
-- framework (CC8: premise codes, mask resolution, trie database, token stream) is copied unchanged from
-- the merged sibling proofs by `fastnormal1`; only the pins, the certificate blocks and the final
-- assembly differ. The certificate was found with CaDiCaL (LRAT output) and re-encoded as linear
-- resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,false)],[(3567,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x459028c3eea1e011c1b72e58c641b96dc3b041d8c420116dedc3109045ba5cb0c6c116f009cc7cc69c7d49c86a05e89a829803261cc11670fdc8580459c3f720a011301310a40a97208042a5c860100987230401d880017fb7188241686e85e06f87805f4616200c6327046b859e61318ec11b1179286cc6d06d8b1bb30d3d14215318ac1854c63b054077175170172009985e87a09948f45ec5b551731261b51b91bb17800edc65044904980320c841346b002a1cd0112600c7323046b06b43e049a6131cec11ae16a1710fd984806ea3196c11b116a16d0a8753804b532761b061530cac10a85328042a615201985d63b04023816d16c22f2371c69c4f448a61f14ec113400c5323044d44d82cc1d94ca0113713907905421080469951d8ca811a7008c859c8a48c43ec5f84d40371914117a0764308045e3b710c24112b0089c7808b82d8520022922722d22022c2242261bd1bf162009863305f5130e90b4b9fdc6a06e1f71ac1ba8dc6b043ee612010b30fb8728042a18ca01c987429043fa61f10ac1c632109041d0842010f9c98421907b71086410fb842806e1b712c1ba8dc4b06e1370ec10a86438044b429401fa1f11f912f0e30761660f7163162007e44b44b87c07e03f725e0100c972304a0b707e16607316a0f416c0a87318044f801cc844113f972c61b07b71c86411600fe0fdc758045903ec598150c8201754c63b040103f72620100fdc94041b8017a1ec1ea1bd1eb1211e316e12a12b12c12d0b712e12f07fedc976907b7258241edc961907b7258e41edc964907b725964100dc96506eb25ca81bac973a06eb25d281bac975a05cca586c1128873961b041a21e594e810e1edc653906e9f192c1bac654a06e9f196c15aeb18ca81ba4c63b06e9718ec1ba7c63b043f40294c9810a73108046e63210904c86582c1dc9e63b06eb24ca81006b83f429484201742961b05d4a586c10b10a87528061d258ec1875964b0429d0c6010a7543805950c4241005f02e8690293718c8641729630a061e58ca810a872080401221681a012e13216a17a1301790b517f4c1bcf5120be0bf06b78e0e807c07db87dc3b0403710d4100dc63506e5b712c1ba7dc4b043f719201b8fdc6a061e590e81c643219043ee1d2010a7432807261d0e41003d44ec5cc5c848448c5c42a05a82cc18bb661da41bad983a07260c86410ae00ed965043fae8a01bad982a04bba8dc3b042a0c82010ac00a832604928b00c98750725cc86412c2cc1c43f65ce013365fb1ac137b18c86410700fdc6380400f11631620e507813ac98762907261d8641c987609041f81fd05eea30cac16470a70076320042a419fb58c86410a821080403718d81982c61b0419400e71390bb0e913013807707849407c47261d9241c987639043fae9e01493500318c8c15829d8ca01ba7dc6b0524d65428828585c00e00ed1320670b41291310700710750feba08043fb65e0106606b00dc972041af661d8e4106606500c987107b721da410fdc84805eedc321906e930cac1987c32b06eb0c82810a8721804c06e987c43b0661f18ec100c432307b718c241edc6319041d90ca01217630a07b7190e4106c06d427631a042a1d0a01003ec3c83e81f400000fc13d149351900c732104188190c9d842810fdc7280418c197b718424100edc7504192ea3192c1842c61b07b5cc82410650a98428066135cec10650a8432804007c0a90ee07e000002f043901bc2cc3b000002fc10fed9880661f71ac1d98764907661d8641d9876090403b7254100dc982043fb656010feba88072ea1da410feba38072e8c86410feba58043fae920100dc63706e9370ec1987dc3b040290c9810a8732804c9d90681327651a04c85d82c1edc641907b71946410a421080661f192c1ba5c64b06ea7196c1987c65b042a1d0e010a87548050c9d86c1542761b042950ca010a954280655358ec100506d00eba910400c1fc03ae58c10110760feb988040441fc19f6ea5da4100f07400dcba20403c1c80372e08100f07000dcb720403c1b80372d48100f06c00dcb420403c1a80372cc8100e7803fb6d0100c703fb6ea0100a683fb6e201008603fb6de01006583fb6d601004503fb6d20100000037c1443fb6ce0100730036a59c10074c032a59c10066802ea59c100420036ea44100000033c144032ea4410034c036e58c100000027c1243b6e62010054003261841003400325d84100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x69d7192c100c8320048dbb7208641842961b043f721e010a842080480a854280615258ec10754328050ca586c106c87c943a07727992c100ff508c98d50a582c107b87c954a07727996c100f8cea90a109cffccf44804ac4b88ec6bcd9c1f41f8307c008732604c80284bf803e14263a832d3a633a3fd4251ad36507b07d1261271280e712912a2392ef2f02e722f0fe12c1b81b906e446ec6f0d17100c632004c90c94c9c2b95329527631a041b801d0808106410c90c98dc818c3b25d314ec11ed1ee2663740710bd542630b0404203353343f73ff2ea16b3201ab2ff0064321040190c8c12fc98c642a040190c181975c43b04c39048db42e955003213fa3b53ac32f37a32e3f137c3f90fd1a10fe22d2bb1ac1af1b033900fba84042e81847ec02a5c8810fba728043e616a5ca811a906b06d0f60f71b22bf1ff0fdc958043e83b43ecae5ca87d63b06e1358ec1a85d63b058542148420130484cf478771b952c107e339527641a07950c86410e34c029cc801381d950e01973c41b0439c2e7b71952410873108043d0ced4c5902c108753180403e63e53683662fb3bd2a633b98c743a041d81e7990c8641331dc7e64b05222a1f26543219048f25d7192c10a97528041e9d4b186c11a32ea0750b200bcccf8ed4ca485d902810ef0a97328043b03b403bb33d3a12ef2f03b23ba33b27c16d17017100c63250612a5ca8116c0a10772bc3280f60f70a20f90fb0e5954c63b042a5d0a01101803e0c8885d942812240fb94c732a043fc49cc9c79049079828c4ec03b42bb2e833637a3b33343ab076274427651a04c80c90c941caa319528132ae65421904c9c4de631d528107edc7e65b043f9907e742c61b04ae402b43ad32f3683ac3a42e232d0a50b00b31342ec0fba838072a0c864100a9832042a82ac2b01ac2b86cc6f86f41a83f70c2010fdc32806a1f70ec122ba84dc3b06a1770ec100c630204cb18c6810ee008432604018c8441edc62190470651acec32109042d82b42a5cc60132c731a0403b1cd412ee6c2b02b43fb1d6010e10b90ad0ea0bd0691ac12100de8de4abcbe8dc469098f25c842417c69869c210842012a30fdc74804698018c4041753c743219042a5d0e010cb805901d90420106800da4dc4a9cbcb25d0864112d2e00a798c643a0421d08201ed64219050c9946c10602ba087320804214c82012bd97c654a0488dd4f18ac1542610b048882a5d4e010875428065d7592c100d909e0cecb90d8c890c084320804998ac8284c0a534f2b00e92b598c653a050442c402fc3612682763602753382e12e30e82a00fba8480402a610817c1801843eea02010610621712281fe1676d60640650665d8235719a8c320a05c6540872108043a65cb106c11680e72660e623b0a60f3084310804b0064322048f0aa01dc21d0ca0107a437651a069d318ec1543761b04a883ee9d2010ba7c5ee5d718ec1532610b0429d4ca0100c9c0310c841432610b043f710a017bb7104241278326410a04032a2312e53293212ac23f00edca5043fb68a0100dca22040328c8410fba328043f724e0100c932304025cc9810a92610fba8280402a608810fba858043fb6a201a87dc6b044c07986f84983f72520113000dca82043fb69e0100dca72052421760b04025d0901389a6eb194e81701949061974c63b069d718ec1321640b043ee9d601edc6409044da5f190e8117c64321090402232e5dc6e43b047b390c8424106d1ed97c642a047b801fe1ff2e1504b960b697c632a0504802e81fd26a2ae1fc2bf2e71b11b20043213041d908601edc6429048d2ea7192c1a85c64b0421d086010a94328042a50860108543280418a5d30cac10fd97480420a9284848bc02b31f165321090794c8424194c653a0771b94ec1edc6509066318ca81321650b0401e81e92ab2340be00c7326041bc1fc21d4ca010f697c652a0441750af0ff975d63b0771f98ec1542f838002a522e94c632a041ec6b133d244022e2721e02a22a622ccb96309072e58ca41cba963906e5b10ec1b96c53b046941c86a01cf2e590e41cb96539042a590a0185a964a042a594a0187a965a050858c2c1521630b04215086010875218041ae5d70cac10a9754804027a2702642741af2712790ad 0x14f14a8dc6e64b0429d902014ec4a442cba7fe6b0479d3a8d00fe64504d393811d8b0fdc81804e81c730a06a31cc6810ba810804053d56256d57a57b4fc4b157357c4febafdc7a06ebf726813b40afbafdc6a04efae9ff92c12a84e447b4e14794211bdfe43219052fc321cca01739640a05ce590681dc7e43b052c91a0031cc081a8c732a068b1cc681bac732a042ea086012ff821c30b042e884201014995a54f13ad5ad5a95893b498c9b89c439039439839c590e84e90e94e9c7174a3c972a069325ca81a8c972a045c89902909a0e98e9d29c025cc9410097425052b91acfbcef51a418cfc8eac052056353647a52b56556453c4e73a137f37e37d37c37b12123d26826b26c26d0feda58040372948123c23d07c23e23f3a13a407117a4b426e0624a23253bf4ab00c6326061ce582c13a33ea46446e78a00987550439cee04c44c04bc806923006a3a716a22d127a7c954a0550a586c112408052e4725343763740a84218061258ca8133a3aa3a9a7c932a04ea8052a46e4bb5303710e107c0ae131014d94a54dd2e91b54bcdc4dd0ed03b8dc0dbcdb8eb92b002a1d401009752104997b7254a413a037a3e13ac43a40c749632a046754963b05d5258ac14a92ff4a23a13a00fba528069724ca813a0012c54991900325d40136e33d0fba508047a5c730a0695318ac127d2f8379012b29725d2810097545043ee95201367012a10a9cc681379061364013d50e52993eccf03d8586eb250e810f7014813a13cd3e5290cf84e48b51cccf0cecce8ce088878c890aa81a2a130cac1069a85c32b04fa87c65b0461e412f1a8729631a05ca5906813723713fd469a8c752a041f88e820670721ae013b11f50c13c8ccd1cc6d81b8cb01c08f428c3b44e09a82ac3bc04eb4f142f333331369260a8c932a042a54ca01368edc953904d96a3254a81759632a05486582c1278012b93c539109d3c91d53cd3a90a0cacca47ac7b07b47b87bccc4cd0cbccb87d87e41b01b44a07190caa1f0cac11b3605850fccd9ca594681749653a046d46e550c84241013b12fd3b51c108d394ca61e59528132700976430401d9500132732432343f43300a8742041c4cb46dccb8cc4cc06e870723693254e810e10128d2e51a91e13a0ff52fcc90c8cc807807ac7b8184188efc1e81ec1f10d41e4d00c6542044d8cb43f7152011a70fba428043ee90e0100dc53504de29321ca8100a84300693194e8100c532204ed019f994c86413b484c953a042d404774ba4a24ad43e3f14b32f33b306e06f32b06d1a12f82f707042942d2f60714280740750760772f42f21b41bf1e21e31e45d8505f46f89904c6a325d281a84c92b06a325d681a85c92b047daa1f24ec1a87c64b06a325ce81a8c643a044f4390bd4ca0ca45a4031cc80116500c752404ca5842813bc469cb186c11ac0ba2f7190a029d50a01edc954905d5324ec1bac953a047b9407e0e917c70280047c4a22e20a10fba8c954a0428804644a747a4a943942b4a83be4a068b94b90e81b71d3f62e378fd418418818c190b80be0b88b84afc1946843fb6920100dca42043fb68e0100dca3204f90ce8c9402a1c881729610a042b4ebae9f70ec12e72e9a32c61b045f6eb260e812bebac643a046a8188b80cd4f9c031cc8812e000dc73504ba849cab0827c1b726a007432405d5324ac13ef875963b045a94ca586c1e65320905d3254e8106f0119d1d11d4ead1b4ab00325d48100c974204ab8ab4ab290b186c10e62e53782bf2ea00a753004bf81902bdd7250e81065010ad1c1184fc91bce9519cab0aacd9c03724d4100c932204ca5946813ba2a7329641a04ee3b7258a41329621a043ac030c854100c931204024c8441edc9219049f4ad49fc9fb7261da4113d16816b16c16d872961b06a1f18ac126f0a72108047a89b6e9f18ac1ba8c92b04db48880261cd412e812c16e324832961b0402a1d001a7c654a069f261281a74c62b069f261681)) (cond (Nat.blt j 4) 0x406be6690e3439dc4e63b069320ca81bac832a068b20c6811723b76c5e10870c2c101a89b81afda9dac99f1ae9b857d9ae0ee4ee8eec8f08f48e88ec5f85fcfa0fa4f90f9c1e05a13e93e53e13dc9f6ebfb5a811681345b64701271352402ea18812a200a8761044d08a93fc616413d088904bc69040d0c005f26b41aa065fe63219050ba131cca8116b00842020428c06b96b86aa6b76746b05ee3b13bc3bf4ef4f127500c984204d2244f9709b920a44f34f13bf3e02312322332340fb0756c1c0d8802e9d10142940dedc93090427468c79df57a5725241b82e34a361506b019c1ab0eb4ee0eec7ee1725d2810ba8408042ea10e014e1258c281849650a0402150081849653a047d96b4fe1d524c2c11af0623c05202781f20fd01a84c932a042e9086010fa4fd1ef01a9da9998d6f59e59fd380e80eaceb92f87d13a48fa1d258ac10734e24be164165dc93219048e93d403258dc11ef5f21a7a8c653a0466402e9d501091c01d53dc5ec0548732a045c02ea152011e8018e99d96d0ddce98e9c4f04f42e8eb0bc4fb8788067c66f62e5b3675007432604380029d0c414b74b54b44b34b2229edc742905d2594a814ee167742960b046a92a3b7194a4153c53417a2a5a74d63b06e9358ec132b0ba7408042e9082011dd324c281a4c932a04024c80414e0edc9209050f47d8537d3bf1f81b3a7c953a0499c05a36652204be5654bc749210a050e88a07cc2e9d52013793bb4371af00c95360498c062b63b66866963066a57f6615ee0f14a417f0f20af7c0329d04134de56d55b10e43982a5902012f65b11fd5694f1ba9fe6b04cf02a82e1cca010f10e6a73c41b040329cc415390ee27c3f50f2dc9e43b04c6590281b8fdc7a06e324ca8182c931a043ee08601017f98f58f18b96fd88d5c98d120e44764751f90e537a060442c4fb88a82c8032608811ff0b21a90b637cedc94390461a62ed32432653a829630a050a58c2810ba820806a3250a81017dd7f189d8d58b42f51c51c11bd1b82f8d0ba874804e3e91694ad4b1226a54c63b044090cc3dca908ac8b0062463256862a46c4b246a4a24a187c932a05288062887c542a042e950a0142ebf71681017f96b58b58b15898916cc2e9d0a0127607946746646546446352107e0c87428042ea1ca010ba8738042ea1d60113c872960b047912987a52c03a11fda1ea0661f8a7c832a047db72398ec1a7c854a051cb723996c100dc855050842dc84201271edc543906df150a81016fd7f17917bd7e95f97f96814cd7f57d49a01ac2950e0026190c11324384350a506453c52a4f2522874961b044c08ccef8a6e9f190e8117d4214a40ba731805dba8fe6b040321cc81424561686d48da8f21ca81fe64109042e8c8201327410a0405735f35e45f25ea42e4f812742c46a4e823d06042d42b42a525843961b0610e582c1edc843904d0ba7218042e9c820100ba724046a885d0c2811ea0a100c8722069721ca8100a5212053cd49d0c68143e0ba7528042a10fc0329d4411b72381b6e654209046d005b55bb5645e322e44ff02a29f210a811af016cd3dd6e4fe8bf06d07fc6b86d8883723992c1a7c943a043f71ce010ba732805cf210a81015f56896b56e96f16ed4f93c56cc18cfd0025d84c13f63f53f40630610605c7bafdc8a053e52bd2fd0c43b91987c47e50850d10c8df6eb21d68137d0ba53280697190e81a5c743a047cc7d005b35a65355b45b54ea5ac5371ff009874704fb029d0860117f0a7420804fb4facfa05b802ea1d010ba842804032a1c4100a87430528c3f720e0133d00c9832045bc2ea0ca010f8149d02f3b71d0e413ee85c742a047e0fc02ea14a010fe0fa0f02e60762ea015e12f15f8efc5e4792a3250e8117a015995ad5d968d69149549d6952e95f0b30efc2e8d2b5 (cond (Nat.blt j 5) 0x101df1fe9e91cbc321d420175a960a043f69d60100c8752040329d5810bf0c87538056e08f08f4321d4a0152a861a042dc2e948201b4ca52a069765ce810b16301280ca7328042d02d5cea5868166142a527310a04329d0a0152b431960b045d088c07ae7ac7e97ba6fe7e87e00b76780b862407b79884aa95a43f6a1e0110014c84c132a0ee0ff341e832a14a0101ea1f95ed9ea9f91be9ef1dac1dc2cd9d02d18815957fd8f57f8db0dec3a8a981f42a59520107bedca959057ecbb02dd4ca01009853704e90a0ca87280432a1d201b7ca85a0432a0ca0137a13700da853076a3996c1da8e63b04037215c11589cfd86e56e0ea90a46e86ec077d7b87b77af6ed7626ad0075320049889e01a41b81abb72a16410ee07057c00e65450588c2f8fc82ece982f0e96d3214a813a307642401dd9e91e81ecdcd5ea9ec9ba01f01f42859882897b97b57b0da57ad7a9559aa01f889542740b833a62b1828c290294298916a12d0ac0ad0ae0af17f72843d0b00b10b3a4c983a06931d4e810b22715f35f44235f50e100e653504bcd5c87cd5d82e82e44a0bbe93214a8162e0b65fd0b501dcde95eb5b8c180187b729d6410a96538043911f0bbc077c7ab7a272d6e07aa6a01fd5e307d1c46f3bac873a0401cc84c14a53661b301dd5de5ea1e9daf5ca9dfd9f47e94c178d789785780b36a6315eb36b5ec56a00a85260402a0c8014a226e2a347656c3775ed0af3764731a301dc9dd9e95ae9df1c9de901e01d59e87dd4b57816fd6f96f4800a7522046ecd8588e1e590a81879652a056b8018c84c14bd12a5ac4226ae5635e862a46e1393673681e01af01d8ddc5db5e81ca1ad5dddc89dfd9d47c81a41a81b98bc1bd6e96e56e00372604100dc8650558402a1d4811e50fc875805580a4ab26c27600fba54043ed4ca01b5c983a06d721ce8133b62167b5bd101a29720ca81072c8fba3a057b49cd888073a76c6aa6fd7740601c824c48f0fb521805789533333101cd9d91bd5d81dcdce1dc9da9bedaa1c759a07954d94dc6ec6f05b1eedc860904021d80c17d8801816ad6a96a6ebf6628163b72a5a41dcae98b07b729ca41edca74907b729da410a96328042a590e0132a961a046987e63b05cdcae63b05ab8bb5ca32a05ac14aa586811c072673473073a7637616ed6eb67876230d457c9257c57b6380a85b1d97fe6b04c84bfed321ca81b5c872a042d0842010b52108041dd4a9d86810fda528069765d281da5e64b056b8ddc4c17996c406fc72a7267307396bb66e738edc861904021d84c162c1a94fa4fb17f1a06ab00ca87607b7218e4100876330403b6a5415e200dc98604ba15a83f7296010fdca28043f728e010fdca48043942a09283f6952010660ff4369798ec10a44fa26b57a2e93806e66f16ec6fc72972b72272a6606a76ad4242a62a41e843242e4234252a72a51e94334311e11b2bafed9a046caebfb1a815605612bf5625645b816f0e00a30695fe17b0c87438040321d081a5c874a06eb21d2810f167a3af0ba43280403290c41a4d983a069321ce8198732190478158958d59138901630bd472281e08fc3e8af55fc4cc1955b965c4674168547210a042e95020101bf18c9bd06fa1d658ac1501d48420123e852961b053829f214a81edc85390406f56f66ee16913d007421304f2b327d235a7c753a0509d4c6810a1366427310a07994c424101addb89bbdbc5ac9ba19cdbc05e54d57985e14a44dd4a94e035700065323048bcf801a09dc901aa9bb5bbdad5b81ac1b999c59fd9adbb98905dd4cd4d85d949cac97904d54a149905b3ba7d63b04029cc90153a831960b046454e803fa59412aabafe98a04a9c8a41883271987e65b04ee48b0066a63c13063e0ba 0x4ec99499c56061a89d95a0fed0803ee1d6010962108055e12d56f0fec1863464b87c64b058d0dc16a18e11b0f916c40063cc18a7063d4182a063d018ec062ec187772b24183428036a11c12bb69086415ef42f731732734767426060edfe14a9df1da9ad5fd8fc1dfd8c0182073800a9426053813f188539c02a5c8014ba4e076d4e26ab0018a0062d818ee0628818f00609418e7063bc187200fdc8404d8d2acd912c83f60ca017e42377241d08ce3d999067f67e4bb0ac0a80be1be62862962a18036ea041060b1fe8036a0dc17fe3b1eda3219061325ce8123d7cec1799cadcb85a8ec818326ac56b3aa72c3b34715ba7314f45b73ae4b10018e7061e5ff8186b062bc18e0272ea592413fd623624625629edc942904b6fd218fd79d6a17a59bd0b50bea1f252c1625309b4eccfdc9bc59818373e85673ed495bc0061d418e3063901867062ac18e5062f1fe82ccce5284ce92a1eec8b9bef2ea58a41009762305bd6ea7b1ac1ba9dc6b072ea59641638cba9609059c19bd2b01f41e42bc6c86c46c06bcc989d89e4cd401d9080123823342a5fa2aa0043211057ddbf97e82d42a50c60108743180480b22a142142364fb0ea07fd7f5ddc880d84ea56984b09c03f69d201da7e65b040061edfb418ae062c818b6062a418af062dc18b80a66696684a50760720a81ab1aa1a91a87ae1a6605c43fa8ca0100eda370419976154726ec6f21ff66c10bf49b48c08aca894fc2baa1318ac10fda848040062b418a9062c418b306291fa018aa060dc1835062c9bbdbb82a5946017ff6ec26b5e2dc9ec6b05ba85a1db514999c02a5950112500a96440459de951ac7e1b99b95116866063f47c06d06907f17f5ab6ed3ac3776f05ef3b82753b92dfdd8dcdbdbc6e1f18ec17bb67015ab4dcdd2a58a8184c972a055e4dd6e9f256c143257b0018a9060b1ef0ae90aa586814753e54776e8bac954a048c0dac2e1d0a014766fe661733075430805bad1bd6d40061fc187b0609c18a51461df92a1f256c15655a65f324fecfb2a17252c15b052c3665e53f5371001868062841824062881834061e5edc18227b6061e0187c0a961080401884001cb9620905cb9ac9accc996912adaa1899da5da03f660e010fd982805ef018d5f54f95fd2959c158818a12a58a8185a962a048f9e998c5aa01a14912aee365ca814a41c4c612a58e8106f4bf4b45a97e54aa2324ab4acb96c54b052e52b550b186c1ed97549072e5952415305f501fd0186a061b97f57ad7b5de11c1dc92f9dd7b65d0e415ee53c87a964a040060ec186b060dc18707f3061c5e99fc41868ed3210906e5b4cac10a962080476a16a22f56775f572f7387377ad51ee55c19852cc03b718c1623084911a578800618818667a17285b86bacb965090765f98ec10bf5ea0fd9758056bd6e14dc00619c1868060e5df4183f7ea5f95f8435183f72a20142367e6a022c6b621a960a043f6086582c16b36b536d6b62f80fba21804aac0060a01834060e4183d0618c183a7787e70f500dca95040372a1416793f767a67cb9ca86a04032a088100ca85204032a1c810b21a082a961a05287a962a056ec3c455a10b85328056a6e329d68175a963a0407bb0b82108053eee329ca8172a961a0407f07f6060c8182006091fe1ed41833060a818317681216e200eda6504485c9c3843ec2d19a59a8fa19ad9b03883f02803f729e01edca9490438839c3a1bd01a1874321d5201277680321d5015d7c89dda0c85328043f29d60185a963a043f6a1601eda87690432a1d6010bbedca84907b72a1a41cafd98a04308450c0ea0e40fa16a01fedce49908d5185cd8073806089db99c4ab82f4006085ea839402d4c9010e2b5c842a04ef44883295020154a963a0552a58a8100b5434057a6d72612813e7))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1064b0182f727062d91b09ec8c81e89d0efc6e86d55a07f46dc882df6a16810019bf066f419a2066c019a4065cc18f4066d819be06595f27179fe88d07f1fe49ddfe09d95d43f5fdc9e15edd415f15f8efc029d8901272b7ca32a0492785aa322da7fe6b04036a1c0118b8018332e1278b7da52a04037295c1dafe65a048913ed7d47d16a436a1d2013b83313b97b662700197b063ac19ad57526a00ca870048b499c6b82a1d4601060a81928cad875a046b401d484410075321046b86c00066b819ac065cc19a1065d419b0064c8193a064e019a70639419af3902623dfac895fa89a1fa0026184c13f57e827d060f87c036a1ca0116e2611a81a90628c6aeeb21ca8126d26e46226f270edca219046ec032948010fdc52804706080b8c6b43063fd79c18fd987e64b040065e4197f064c019a77e17e00c84328043150ca012f1766128124ed1ff0ef800668c18b91e02bc4e700196806598197406684192d065e819a3064ac1925062e01923dafdc9a05ee8fa1ef5ef1eed4e003f72901233dca87690402a1d8c1165604b9bfc8d59905a45b0592d329ca8116026072f061cd0a49ded721d28116f3e57be063c82d50ca01063c8db952a5ce81001974065c0197a065e41960065ac1971063f1d41ec9eb5085c84183959b70580276d00193c065e01979065a8193f063ec196f065cc19703d57b1420720062e19edeb0183869b0ff5a913f63e267060a1eb5ce818620618de8ae5b0c6c1166729728565136132617e4d0696bc0818796f31276616a47fc061e1c91c8c0065d8196d065dc1968064f418f9064e818ac065841971064a4196e2651657287275641351313537af3fe6fe062d99e5ea818366190fd5a706099eadce175f831ddd5fc3ee14a0113c63b7700f977f269984321907290c86410fda4380403b69141ed4321906e5b50ec1b87d43b06e1750ec1188942a58c201061b57d00065981962065ac196c063b8193d064c81963063b018a17a43f36f3062ad9b98b5fede803c03bddfc1835060d9dd55e19c72ea58641cb96109055cc1815d03dc0258c50122087a963a043c04f8018c40c15ad57f5a2ed973190418b25ab062bc0064a0187a1336f66f5532123237233ca32109043d03f68ca0100eda35040065841960064dc193b060801d884201232e588641001921063b8193c0649018e0064f81935064f41873062f818f012c6ef6ee52b0fc0f822c7ed7703a40a70a007b6b607707f07e07d009760304a4720637707713e46625697666e40e16fe061f17f98fd5949677678679062b189850f9062a0c8168821c39080003b18d41d97ec3b059999f80064c018d7896ea61318ac100186c6705b90018b6064b4186b6e957e5bf06284183857b060d43b5a85e900064cc1935064d018b50639c186a064b1f91bd82e42e0025d8cc1734736182a5d060157d5e0b8d974a0401d08441060d418a6ed9721904183067b6e857600192d064bc192e06499ef9bc1cbc3f6616010b20b14634c18a05ed98c654a044060b81830061f14c57d8021d09816380ba060ac182c0fd972805ab10b97c00060fc18bc56908754380455ba985c64b055a15942e150e012b65f992c1001923063f018a5062dc183a0043215050e58d018706606f4859640a04186c532641b0616590a81edc4319043ee1420156466e525560b8d975a054c365f90ec152d632001830063ec187c060c418f3061a5d814cc186642d5314305615e55b052f62d52d00187d0638418ab063ec18f9063c8182f063e818306dc519cc3a5ab1aad3a02e42d43ac7b8d7f136f4b77313702644be3973139c3f610a01197e96ed7f1a895bd4889bcecd18020619ca8dcf94c50a85e50ad4bd0b96fd0b178c0062a418f7061ec18bf063c0187d72f461 (cond (Nat.blt j 8) 0x1068841ae806af41a6c06b8c1925249d14f4192426400ba844051e0192613d432861b041921009860305086182c10bb061a10a1d4281061b42c8025d40c1edc950904006b881ab5069a01abb063fcc8418fe063f418fc063e9d2c18620c2cc2dc18266002e151012720618c193707c7755b177e0ae4ff6bb001ae0069b81abb06b881ab3067dc1a6806b841a6606ae418fc2418606d09109418fe063e898819ed2818fd2332ff37a37b063e418f85bf6ff6b47214ee6b63ee3250e810a95438046e8f00b8326056881e12fcaa99f0a912d8183f77a75a964a05d52582c12a5328540a04dc94c8372a0a01535001ab806ad81aab0699819ef068e81ab1069881a6006ae53063d818f223a06796ccb186c1063ccdc44ad3fc18f06802ea1501531532861b054814ea58681246cc1a2b6f36a87636aab5c943a06df250e812b40b531080402dcc9813750043103052c5d06582c166d528741a052988f8006ab01a7f06a941aa706ab81a32069a419e30699149dec073f03f10639cd9418e80639818e407d0a1b8c974a048f0192177665d0e586c14a1528431a041d54a8db8fc2d75d0a81d74e63b04006a981a79066f41a28069fc1aa70638c7e4b9418e21fa3600609418e133f062fc5b000c840c1f63210905ee1950842417ae421960b04010840c1e64210905f883f019fa6ec541960b059d5384ae08e880ba85380402150c4107543180418f647722d76729d0e582c1974f63b04ac86dcaf97b054b8c465001a78066bc1a6b067f81a71062d47ac19f22ef062cccc418e82eb7e0062d0cc9eb018b1062c09c1fe0985ef1327d543960b0559c32950601218430a05cc81d94a9fdc2851840069d01a6f069d819fc069d41a67066ac1a6d067e818af062c018ee46f22573f74a963a04cb018b124a3b73b8062b04e58ac18ab2cc207e8021084816fd0b842180549818e106389485d82c1b8ca74a0418e13275790dca858047d9fb82e1486017b1214f40069b01a6d068fc1a65067d019f20668c19f80629cc9418aaedc63290418a7063951987f1cdadd318ec10b742180401d509c1062892c001d50dc1060b448818a41ba2be061fd2e87b8c975a048bc8f8fa43060d4ca8fa0c062a6d325ce81001a3706990197b068f41a66067f0187d12a066c418b4062d53c4f9818b63bd064ec2d508601b5dc84a040068d01a3a0698819eb061f418bb061f17e4187a53153200975250439c182f009872706d72a12811fc5674f3001a30068d819bf067dc19e9065d019fa061e0bd9354e9018af501e98dc03fb2541061e517be5f4061d9f90a3bf1e466e062cc96e73201e300b432406d35d4a81b4c932a05bf2d3254e81fe9321905785ea088b5d7a4ec13edbafed7a040066d81a27068b419ba066e0186e008754204eda16a586816ef7ba061b4186b1ac4f7b8c954a046b02e10ca013bf1ba4a3428751a050a144281751960b040068b419ff0658c1a25066d019e2067a418672e5061a1790186600edc9305ed4fe5091098706290e9d7a818a500fedc607b27f9ac118182a42b5fc06637022e6231d3b8ff6df550a81bafed5a0755398ec1001a21067f41a26067e019ad067f8193c066ec183f3ff5e95ea47d477060f8ff90850e81861420061fcaf8a9c3a4fcce84187e7af0618c69c19321792bf2e006406306236c5ff061dce7675f80b74328048a6df255281b7ca54a0402550dc1dcae65b056a8cca8e63b043fb29e01a7c532a0539b71798ec1061b6df7152817fc1a7c54e63b04fbaebfb16810019f9067ac19f1064bc19a0060c8fc96f16f51c0fc56dd1d1cb3d90c864100a432104372a1e013f7dcaf64b06df290a8100192946d3752fb5e42fa5e57260019ed067a419f2064a019a3067b019a52730b52f84b406594926800c653507194c864100d65350418ac7eeba8d65b06e3fb1a812f47b4c98521906e1758ec10770019e1066d419e5063fc19200678819ea1a1cb9651906e5b716c10065300041932edc530904192f7b10019bd066dc18fb06087727f9ac123a32a23600ae8200300feda1041a400669019a6066c819bf063d819e1066e019e0065d41841809cdfe1fe9ff02949e08d8317a 0x41bb206ef52e419e4b4d982a0552a5ca81066b81aa4213b1bbc006fcc1beb06ca41b7406bc41a78069c01aeb0669c19bd001be906ef41bed06fa81b2806fc81969065f401d8c00106ba42a1cc20106ba819ba06bb0006e981be74a71a406d982275068806b41af906bf81afb001b7f3f2066a5786eb721681001b6f06fb41bb306fa41be706e941ba306c881bec06df42a81b2c4c1b6006d8802a1d10106bf828001d90c0106bc1c8818d24c2a41b220678ccaca986321906e58c864106a942a18c20106b9419a000c643506d3718e811fc06cbad76612811a942206cc09a8031951414a63e706cdaeb71968106cdd6d41b39001be206dc81bb806eb01bbc06ee41af706ea01bbe06f841b7a322ec98769041aae47806abc1937065a8196b062b81ae506ae2ebfb2681986c32b041ab80a86208041ab9fec6209041abfb4dc62a051f8006cf41bbb06dac1ba106ee81af006cfc1bb406e941bb506ec93badc98a0661fb1ac1481af80e006ca3a61d0a41e9874390661fb12c10669419ae2f6281afe06ac81ab3ec43219041a7106ad91b32e190e41ec6431904193d00a8644042a19060170193dec64109066130c6c10a8410804006b881ba906bd8ac98641907b19086410a8642804006cb41ba906e9c1b7a06e941ba006cac1b3106ac01ba806afba61d924170032ea04107206b9819bd066fdcf419e00678419e20678c1e175ab067f94856b07fdaedef819693918403990d4106bb801950cc106bb819e6327421a042a150e015aeb5c973a07f99086415ae0b53208054dd90a81538642a0419610a985380419f5854961b04c9d50681001b7606abc1b7106c881aa106de4196f4bf3c19f906b8819fa069d41a2377877d069f7f990c641fe6430907f99082410743108056aed7190a810065423046437763528631a05dc02a614a01067a1d8819ea763001b7106dbc1b6206a981af906dc01b6806bcc18819ad066b019aa066a419a7141ab006b901a76352d8663e06ae52066cc19b44a2066d41933064dc4064fc4b42d508201069d11fbf98c4241001b6e06cfc1b6506bb81b6d06be019aa066a7a61d8e410076322041ab4066bc19b00669419eb0699dd0669018f206b801ed9e1bcd29214e586c1e9853090401d48481217530a07f9948641474b4c652a050a0006d8c1b3606d841b6506bb41a79069e81b3c06bbc1ae506b9c1a6c06d93a61d864106ae4197c1b606680197b065eba61d824100e9875041aa13fc974e63b041aa9b5c974a04197f06aa819a106aac7950f41aad0fa1e6a4c973a0419211230b432080437290a013ff00a5422050aa14681542861b041ab0064841aae851960b061d6586c1327510a04006cd81b3506bec506cb4fa772bfa6c1fe9876904006cc41b2406ca8196b065a58a58ac19200669c006ca403fb704116e001b2706c84a8003fb194116b16c001aff0698c1ab206c941ae0065a4e8c19673e5065a1b901965062061a02e4524acc2ededc2f1784197c065f6e31d5281065f4df98d5dfc4b2e371d28113674c932a04ae8186a001b2306ca81ab006ca41afb06c841ab4068fc19637818640b56fb32d46c46d06594dfcf8419623e30dca5480449818213bf1241670ca754804197f1642f14f446d062a0f8c1877b4ca32a04186d3e9001aa606c941af706ac01a3b06bf51d55ddf9daf1a061802c5bdc193f062b156f64a72ac06584decef4193e00ca85104b009843504026109416e657920f94395ccc580197813f13eb4c752a0519c56fa083d418a2001af806c841ab9068d8bcc19f6b4dc82a04af8aa8c953a04186e6a700b9d14b3bafec7a04006bb41a3106bcc1933065a8196b2b8065b0db56bc3ed8906001a7b06be81aec06bc81afb068c0f451cc1934060d4299bb018a129bad1f0bc4193526d060f08d4193626c3703b2064c80261d14100c9840053940321d001061e0ba819ed067b84d04cd0f5bc03dc372a1201eca8769044060f17f418655a9753960b048614c281001a7306bc81ae406ba81a7d068a1aa47060b41f9b90192c061e40261d5c16e2473278064a8ed02d1c882d83fb1d2010feca480419650b7a4c752a059df1d798ec1060f4006bb41aec06bac1abe06b901ae9068881a75069bc192513f5330649819236a928427553e6b92f31722f0081a635bb4bf064b40)) (cond (Nat.blt j 10) 0x4fb41964ba9c62b042a484201306c81afc06bec1afa06be41a7d070801aed53906ef018a03b10c7210805b817ac025c840106ba81b3e53d53e061fc025d050100c73240402dcc90100b7424041afe06dfd88019f713b664728068b54b01be8062bc1a7d0629c18b3228b7d842a04ad818ac77d06fb018a9d84e63b041f03fb61e01441e003721c010679818a8323062800072d81c3a071981ca7072d01c60072b41beb070e01cb5071c41c6a07d0fd06bc1fac69c1af106bbc186c06bb81aec1301a106fd4fe819f0067c419f206f8d506251644f801ab5578064dd8c09e81c2d3260a81ba8c62b05fac1cc9b81b3006de5f061dc1af50762e0a59468106da6d320ca8106fe97dc1bff6ae06bd41b22523069d03721d2010dc8548049d818a80a8540805ffc706ee81837069d45061b9abd6c4186f0708c197c5b4216d761798ec1852c61b06df614a81001cab072a41c3506f801c7c072881caa0718c1c66070b41ae306b981aee17cb4c632a057bd3ec18a287c953a04183106b881abf06fa018667fa06f06ebafed8a0418b27a23fe06ba01978776875c63b041bfb001ca6070d81c77072901bad071f41bbb070a01ca5481a29069b41b43b41abf37306af4da81ae106f941bf106fb81ae906ba819ec069a01a6c0c206c941a7406e841bfa13f060b400728c1ca5070d41c7606eb01bba071ac1c29071f01ca4070ac1c27441a6c06c0ec06af01ae006f90da41bf006fb41ae806ba41a67067ac1a6b853960b041bf57ad7ae06bcc3f85bc1abe7b9066fc19e006ec402a1500117b3e70a843180402150c81068905c81aba2355e65ee1718ec106bc1dc459852109048b9eb01af5009542504182527a137065b88d01ae574a852a05abc8764001c20071e81c7c071b41c7306ec41c62070881c7b06ff81bed06adc1bbb06accd801be706f901abf067881aeb06ad41ab20f61670a95218048b5285c932a041abab7c854a05d9c025d49c122e06fb0a74a932a05ff83729d20106599cf41abd6a8001c7506fe41c71071981c73070ec1c2506ea81c6c06ff41c7406fddc0bc06abdea819b0066c419b2066d8ebc1ba273a06ab06b45981aae06aac3bc5801bb4008542704d06b8d486182c1201d50860122e06ba84cd1e13d8025d09c17370dca75805c86582c15b406da81abf63d7362f36a1874932b06e9f252c16bb001c3d071a01ba106fb81c320718c1aa5069844f418221c92205b136ea718ec106aec2e94860154a932a05ce85840071a01c6606fe01c39070fc1c6406fc81b7d06fa81c23070801c6706688f0af06a841a3d1397fe06a801a7e068901ba70699d4a81a355e222cb4c972a055218ca8100543240615258ac1008754006d3260e811fc06af81b265a7854d63b06eb2616810608c1aa1ba8c63b043fb6160106e9952a0ca81d87e63b054fed361ca8153d7f8001b6e06ef01bf506dbc1c39070e81bf006fa81be806d841c31181b7906bc81afb06be81af9068a41a01ba906d9c19c1bad06e881baf06bf52c8906e901ba506db07b9c062ec1ba7067c9d06eb019fc0fe9848041afe06eb419fc00fed940419fc06b9c19fe074bad984a0472bc06de819febae985a05f539628281bac06d8490698c006ebc1c3506da41c2c070d01bb706da81b3c06f941bed06fc01bfb06dd04883cc3cba61d8a4100fea95042ac1e819e206bac1b2807906e981a01b3806ea01b6506706106006dec1aec06bd92acc9d8868106df01b7d1e65018b306dfc19ea541ba4067d01b6206bdc1ba6067d419f6067e261718ec1067e12193cc19fe1f5067a8190454a872a06d365ce81729320526001c2d070b81bbe06eb81c25066f41b23067ec19e706161a06bd41b39531547610a040070b01b6106d801c2b06eb81bf20708c1bb4641b7406dd81b7906df81ba0066ec1b2106e89d2e2101b3777c427610a041a3b0bcb54c63b040070a41c2806cf81bb90094320041a261f186c1932c61b0650b186c142a871a06eb7252810fea428053fe93b24e81001c2006e801b3506cd01bff06fdc1bb606ec01b6806da81b6d06dc81b74478c9872190402a1c90106b8c02a1cc8100a97360419ab06bc42a4c82010097321041b2306c941ae1101b7006ca06dc0321514127e3152a1ce815ea001baf06ddc1bf606fdc1ba7 (cond (Nat.blt j 11) 0x1072b181e3642c31b050066d81c717b9987c54b041bf806daf2610c64100dc545041bf51f4b86dc5b06ea3716c1ba7d64b041af25ee1b70ec106da81b6006d9c1c31378fec321904306ba81cb8064d49cf26150e41072d41932280073901d33075881d3b073981cf2075841cfd073e1706ce81b7e1a9070ac1c631af1b1071d01ca1c98754905d6a1928106ed81a6f7790b9623d84ec3b06d7610a81001d2e074ec1d3d074f01cf8071c41d39074cc1d37073841d36073cc1ceb073b52071d01c7306fe01b791a40709c1bf506cd41c61066ac19ed2c1ae632eb65d281b5d974a04c071f8f80b1719508641007542205cac1827bad975a040072e41d280739c1d37074d8c06dcc5f81bf7071d89072a5ca41cab072b40072e01d27074d81cec073981ce4071a81d32072e81d2f071ac1d352c1b7217d070801bf606cb81c7507296d7719281badc64a041c393b9071dc1c380668b2618c641cb86519041b2d54a863a042a19520106fb05b6ebb1968107285c841ca3072940072c01cff072f81d2e074b4306da85d41bef071b41a37c642109041c32071f00074b01cb0072f01cfd074a81d28070cc1c61073c81cae0748c1d2b1a61f7071ac3cc5cc1b6306d941b6606d9cfc09901dc3071dc1a352a9265071d01c31070f01bb506dbc1ba3061801c2f068f81b7006ee0aa01a69070e41aee06dc41a6c070f818fb6f273c76173ea7c942a042f1fd5fb01ba3063ec18fc001d2a072b81cba073ec1d28072a81d29070f81c3f074841cb4072b01d43c45c41b64060fc1b6206d841b601a41f5071a4a06ac01c7e2391f3241c2b070b41c37070f04071c8021d0c01071cc1b6a0097435041c752e206d9c1aea1eb6251f21ea1f01ec1ee001cab0749c1ca7072dc1cf8074941d26072a41cfe070f060ee16e06d84183c070a01c2a070d01c391c1aad23606d8018f8063dc1c66071ec18ae1a11f206cfc19418e406291d0721f806d881b3d06da41b6a06dac1ae9063d9fa83070b01b7b63406d9bf994c6411bc623063f81aec062b8183e6b81ea060880073d81d24072ac1cfc1f606d801b3e06cf48b01b7c060e5cd02dd0c601fe6543904bfc18fb001d20072c81cf3074881ca6072881ca4070dc1d21073e4206aa08c45f07b41c610e916906ce818018bf061fd87681f306cf41b3c3ff071dc18f4071d41836064e4196106b906801b7c1a706da46a1d941c6a76306eac18f61aa001d21072941cfd072c41cf2073fc1cf8072a41ce70728c1c36070a01d2006c0e816806cec183606ce4dcdd9c1b3806cdc5ec7b01c60060dc1b79071dc193806b901c7206b94182a258881c6a06d881c6d1a00097537041a3d070b54806841b605e37696f2a5c973a044a1952a841a044071cc8d41c710a9843805c8a106582c1729001ca3068ece80025d0dc11bb001cf7072a41cea073e41cf8073c01c7b070b81ca1070e03805801b3306dc41b6f06406cc5cfc1c6f06cc8f987a81b2f071841b3b06e881bfc07098663e063f01c2b0d6f018f61ab081bfe06db589c6e86a80073a41cef073dc1b3106cc07fc1b6f727731001c7fb5c632a06d725ca8106dc40073c81cf4073941ceb071d81ca4071f01c29073cc2ec4ec1b2e070cc1c3c06df41bf7070841b2c06cd9ce81b6c06adc1ab806da9f071a92062c418aa3fe065d41b2d06ca81ab000ed633045b818e71829d89835b64f300b5424048f86cc18e406d981b7e06fdc1b69001cf1071d41cef073881ce8071cc1c26073c01b2a06ca41b2716b1bc070c14a9cc68106d94a06cc1ce5b8a97250e811bd063841bf406dec1b66001c72071b81cee071c01cbf071f81ce5072a41c23072901ced13506ca01c2d070d81b77169063881b23ba8e63b041b3d06c941b2f064c80261cdc106d901b625701661b7061a43729ca0106c901b2272e063d59a5cb0191af418bd0b006ff6d761ca815ad18dbc5ee95324ec100754330437294a0106cf94aa0c68106fad7ed7d00071b41c7b073913aed761d2816f306cedbf400738c1c73072d01ca9073881c65072e81c77071a41bf8071f82a84a81879 0x41ceb0748c1b7d5b106bac1cec072e898803661d41401a66136072c8f06fe0d06ad9e84021cc9017a12dadd2d17d9a801cbc0085326041aa006cad3b8fb969c1bb706b802a89802b0206d941b6e5e606bb54880076d81df5075f803725c416bf06b8ad371ca81241e3fb1c8641070a363b1d68107495d5318ac106a901ae806dfc214c420106d9f25d4c641001df6077d41dec077801df0074ac1ded076b81cbf073801cae06dfc1ba006e841ced06e881b6b6b806aec306e8c0077d41da7074a81df4077ac1def060077b01dad06fb01cbe072fc1cad073c92b81c77073d41c72073b01ba006f8c1cee06e84f851f9dd95d41b6a07481adc1aba0708ad365ca81001ded074a067ae06f852b08ac0077c81df10749c1daa072cc1caa072ac1d3d1e46b43b6001de7077a01df00768c1df1076b01def077ac1d26076a41cba073c81b6c5a0072ec1cb2072a56941d2806bd41be80749c4187072b0dfc906efc8a52a9eb01caa074f078dacced40077981de7077bc1da2077c01da0601dab6c1db6077b81dea074941da8072e41cf106dace57f06db01b7053f0a96508058b01cb90729c8bc1b393fe074981af306f981cbd074942e1d520100b8752053d959c2e1d060100b87440402e9d581067c88acb072947378081bb822206fa128dab1e94eb81ca31bc001d7f077801db30778ce941bb60afb5da84a065d3086c156cedc210906e5b70ac1001de40778c1dba076f81d7a072b81c7c0ab073a01a747b606db42a979d1a400778c1db9381de2341da9075841dbd073e01d77075f81b3f22306dadebdee82ea1c6017ba7bb223074c41bbe063d87901cbb879651a041cbd072f920a1074cffb19464107d3f04ffb96ec3b0403b10d410753208059d2e5bb12c106ee99d01bbb7bcc64320904288ec819acd54ec3b056f4ec9eb00081db96fc003076c5be80081d65073d40074e01da7075981db6076c81d68076bc1ceb076b41db5073d42ac1bf206eb87f41c76071fc2192cc1d2b074a41d25071801bbc22b06ee41cff4b7073f81cb2001db5074dc1d7b076981d65073a41d7f076bc1dac076c42a81bf11fc4f506eb41cf40765318058a4fb0fabb714c6411ec986c53b040075dc1d79074c41db1074cc1db0076881d61074d41da80758c1daa073981da7076ac1d69075b02981bed1f8073c1707497261d4e4107488d071fb261d4a4106cd4af819a006013e073981ce5071853bc1ba7cb86539041b2a3bd3be07f00a8654053f818b606dcd9530cac1ec65439057af2614c641072841c3b075310804194789106e900218c981068cfb58c424106e94ed50f81ba66696ad6ae74a862a06d3614a81069c850fe001cb8072e429d94e0100a765404ec81a72001d72076841d39076801cb6075e01d33075e81d3107606ef47a01b794459c1c7a987c52b041c7777b7148641070d3617b0ec15d8070d01b640a8653807194c8241001d61075b01cff075c81d2d075d01cb0075c41d75075e41d2b074d81d7a075ec1d3307006dcc1bb71e2071901c7c1e81ea301860072b41c33072c81cb14bb141b33984c32b041c71582a18c60106dd019f9070d41b7743b070d18ec1b6657dc975429041859ec187267a0f117a204f80073e41d68075dc1d2d073cc1d32075cc1cfb075c01cf7072b01d2f075d81d27201b01bb31be071846dc1cae072b41b6f163072d9f904fc6cc03661081061bc03fb25016ab3fa3310fed848041b621ab5f46b9064cb86219046d82066e01cbb52a071c04e01b71635139175719d59d800758c1d220729c1d71074a81d7206706eb86e41c335ea072f45d18d06dc4e06db61fb1ac1001cf2074d81d61075c01d69073d01d26072941cf0075bc1d2006506da01bac1b7070e41c711bd1bf072881c30070a12c01ca7072bc30dc6308041c6c06c9c6a4e941cb71ab5ac070a0fd06b0fd41ce11ad0738dd841ce5001cf0074a41d36074fc1d6e073c81cfe075941d200759c1ca3073b81d6d06306d981baa1b5070dc1c6f1bb1e5061072941ca4070801a2100dc646046f01c7f)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5bd4007ed5bd4007ed81fb5079d40220068b8007aed18c007ccc1bf4001fa9064ec007eac1fa7cb965290401fa06880007ad41ebe001f2d06fdc007e981fa2cb9642904007af81d950a01007cc19fe001eae0a9832804007c941bea001f7b538001eb7075bc01ed1e1001f6707c8d8dc007df17c8007df419e5001f7e07c8b2e1d8641001f7cca8761904007de81f79078e8007dc3b7254641001f6eedc751904007db01ee2001f6e07da96ac007a9c01d94501001f68edc94190401ba0ba841804007bb58ec007d8c1eb8001f6507d872e590641001f6907da261d90641001f3eedc931904007cac6bfaea4c641001f3aedc731904007b841be4001f3707980007c801ee1cba631904007cdc1f3307398007ccc6a80079bc6a0007cc58ec007cbf2e50c6410068819ea001e3d0a9821804007ad01ce7001f2a06ed0007bcc1eb4cba621904007ca81f265f2001e630765218040079887a80079841f230788c007983b24c8641001e3e07bff2e4c8641001e3c077800078ec1f250609c0078e801cc8541001e3877b001e37074b80078d81866001e35077900078d01dbb001e3307afee98c8641001e3107bd8cd00078c0018c8541001e2e779001e2d06de00078b3f94c8641001e2a9853219040078a3d94c8641001e26068d0007895480007890014c8541001e22727001e210053211040077fc1974001dfe079cf2d0c8641001dfcc943219040077e81b22001df9075b80077e3150c8641001df67543219040077d01afe001df35bb001df206fdc0077c588001260ba8708040079fc1e3b5fb001eb43f0001eb557b001eb6078eb2e1d8241001eb4ca8760904007ac81eb1075cc00fc0ba850804007a981bf9001ea807a9199000778401d94101003d9fe40076c42a610201001e280a97408040079f41bb6001e7f079ef2e590241001e7a076880079f01e7806fe00079df2e50c241001e76076a80078fc1e20cba6109040079d81e72533001e72edc5109040076b41d944201001e6e06db00079b41c22001e6bcb93109040079ca61cc4241001dfbcb43109040077df2d484241001da2500076841cba001da0071a40075fdd4c84241001d7d06eb80075f01b7c001d7bc432109040075e41b76001d78065d40075dc00c841c1001d753ba001e39078d41dbf0aa077e81e25078f81e3f075d01df5074a01d6006ee81f57b81b285b106eec1bbf074801cf727f06e801b7e06f20fec1c2c06f881daa06ef41aa406d84a81cdbfb190e41073b44a89e8026109c1081ba806da41cab1235f4001e3c078eccac1e33075c41dbc077c81d26073d01ce0074ef71bf8ec1074c81d3dfe32109041b7d06fb448365f8cac1001e32078b81e38078dc1dea078bc1d6d076e01df3077f828c1d3f07606ed01bb80685a9675074841d22073c07d170c198e070bc1d354f10087534041cb9072d01d2e070941bbd42345ee1cb81bac06be13dc1af9001e36078d41e2c078c01df1077f01e2d076d81d6b077b82841cf5073d81cf7073b89d81cef073e5ab88941da14bc073c93e01abf6f80084324056e8fe41bed06bd9e8c9c09d9cb01ab632752613377ad97e65b041aee06ee81bf8064f765798ec1b4d952a04337b7b3735548210a048900078c01e2f074dc1e27073c002a6148185a984a056d00326154177f068f488654b186c1074dc0078a81dbd078ac1df5078881d60076ac1e21078941de6077c41d81a41ba706eac1cf4073d41ce3069c197ab07089eb0606e841ba206ed40194c0c106fe01d210875308041bafb96c32b041b7ded97539041ab06fe5ac06ba00078981e25077f01e20077f41c41de1077b01d3b072f80325ccc106306e841ba52656bc5fb6a50738539c1aa6081aae5aa06b98999bf0bdd6f1da80074e41dfb076d81da406da81c7206dcd7ac1b7606bcae371d68106ea4b001dfc077e01da2078841e22077e41b41de8076f41d37076d01801b7e06e892 (cond (Nat.blt j 14) 0x10a2d000a5e4c86182c10029770a6b400a5d81fad00297507db800a5d0c85502c1002a230a7e01b34002a2267d0029f60609400a7b2e3729e810029eab8dc97a0400a7c4182e01c9373f996810029e5b8dca5a0400a796df7296810029e1b8dc95a0400a786df7256810029bbbad985a0400a6ed09c00a6e8192b0029b76650029bab7dc65a0400a6a1ef400a6e6d77292810029b3b8dc94a0400a6cedf7252810029b3b5dc94a0400a6c50d000a6c18d800a6adbb800a6bad771d2810029a80639400a6ad2ec00a6a2df7192810029a67f60029a3b8d954a0400a68edf6552810029717610029746ad00296f7b900296e6be00296db8c654a0400a5b6df19528100296585a974a0400a7881cf700297ab4dca3a0400a5cae3724e81002976b4dc93a0400a5cad771ce8100296cb8d973a0400a5bad765ce8100296e5a8002969b7dc63a0400a59edf654e81002965b7dc43a0400a4dc1a3700293856d00293562c00293676600292fb8c953a0400a4bedf254e8100292bb8c653a0400a4bed3194e810029276e300292a6ee002925b8c643a0400a49ed7190e8100297796b873a0400a5d65ad50e810028a054a983a0400a3de16a5ce810028f584a973a0400a3cdfe400a5c41fb500297007fe800a5be1e550e81002926b4dc92a0400a48ad76a0a81002922b4da82a0400a482d369ca810028f8063b400a3eed765ca810028fb3700028f6b7dc62a0400a3e2d3694a810028f0b8d952a0400a3c2df654a810028f23290028f16fe0028eeb5da42a0400a3aadf650a810028eab5d942a0400a3a1aa400a395ca000a3a2d368ca810028b2b8c972a0400a2d10e000a2d539400a2bae3250a810028acb8c642a0400a2b96c800a2bdbac00a2bad31cca810028a6b8c632a0400a2a10ac00a2a51d800a1f81d6600287d83a972a0400a3e8197a0028f9879542a0400a3dc1f770028f6879532a0400a3d21e50ca810028f2879631a0400a098ca1d4681002824328651a0400a088ca1d0681002820328541a04007ff41d37001ffd07ff02832001ffc0a0c0007fed5b0007fe8c9d8c681001ff84b20028e1879610a04007fd0c9d94281001ff2417650a04007fc01d270028b207fd800a1fc187900287f00fba950400a1c81dba00c841cbe00287007fac007eec032a600100bf41e3a00bf002ea1d8100be802ea1c810028ac07d9400a2ac1e3b0028a20799c00a284183e00286800dca650400a1bc1f3900287700ec9650400a1d41ee00028680a1e8193500287e0a1e7b7261a4100286f00dc7650400a1f15b7f725da4100287a0a1cc1eb200287b0a1c81f7000287a0a1e41f290028790a1e12e400a0cc1fb500b881d7900b8402ea158100afd6f4007de8994007fc802a5d48100aec1a6900286e57e00286d06cbc00a1b00261d4c100283c00c96530400a0bc1feb7aa00286400986530400a084bcc007fcc3fae120100ab81d24001f690749002ac068b400a0fc1aad00283e56600283800b96450400a0881fbe775002837068fc00a0e01b6f00283907ef72e1d9241002837ca876490400a0d4283407bf800a0ac1ba7001ff907ed72ea55241009f019b2001f37077dc007ebc1db50028250719400a09c28237b9001f600076544040275071fc007cc01ca0001fa800a9732040271067f800a090ce8007f8c03298cc1001ff300c963304007fe802e58d41001fe407e801d76001ff9077c80264fca763904007fe1b9c007fe41f7dcb8763904007fdf2a1d8e41001ff507fd01ebf001ff4008763504023d573001ef8475001f70072a8007f981e33001fe807f901d6a001f21007653204007f8819b1001fb007db32ea50e41008cc1937001eee2eb001f66071cc007ef01ee8001fbe07ee81d3f001fba06790007f8661d50e41001ef406fd4007db43fae0a01001ee4072f80227066cc007ee80261c941001fb8075b4007df81f3a 0x418790db2b4072a8193d4345bb985c74b04282f0a4a0036e1a90acf8dbc29270a48c046b338069f82aed07ff118128978003370a1cc19b21ee3af0ab90ffc2d0292300984300428a03ee0ab9928c3bd4ed1a4cbc283574c632a05d318c2815620a1ac2ae907fe028a743c0a1f41a7b36a1a40070683f108fe41ab33eb0ab8d2801fd198ccc2b350a0bcec428300750a2b4d0a4b801819cfa82ae247f0eb3f007e07a46533232ba84c63b04297537b42f1a1066b4e3641e40698830acccebc90a2afb65d464125198292b53e2c2ae54b6061fc89c01e246232f0accc186c009854705ec06c14f01dac289a003a50aae8fd97dcfb0f95180293906da17a95ec20630641b35ec06ccd7bc2b2f0aaf419a8076ad1f41b6106ef06fc1a3e017d8e902ab93f50a96418055e4019084414a706df0293306d94287f48287b06ca0fa4293606c9c1bf343d32a3f24a43ced438c28e242a242b2c0a098ea00325d4c10a28c1ac2924112bc306cf4dcd09c5e419a55a2975c61b047fd4d818770aaf400668828711bb0a288282653500c990b828670a2854d25cf186c10a0904ad0a1cc6811b8423065fe61314ec101088eb41c6532537a0aabcfac1b200a3b8c8ccd0cd99d82b260cce0df85c85cdf8018a0068cd2bb65398ec10c6e41b6442900de02aad3e933a0a4a968028ee07fd403aa3770aab0fa01afd0a3acc80cc50c8fdcdedef1ef4ff829bb00c98450429620aacd4b250f186c17a5063fc9d81c6c00dd0ed0bf02a2c526469068f029330aab15098c6c15323fb0a188293407f9dcdcfd41fa407edc1c6a85a942a04988cc01b3316a013d0be428ae0a498fe41aff0a2c4f523017bc1877017b818a8017b419af017b01d20002b71061bc19bc002b65074e400adb4186ddc7fe6b0400adf2a1ff9ac1002b605e4ba9ed6b0400acf82b2806ae000addc2b290a5b800add8287a002b750add02aac001863dc6fe5b0400618771bf16c100183fdc9f65b0400ada02aecb96ec5b0400ad8c1f64002b6207ef400ad902b340668800abeee1f656c1002b2d0abdeea7596c1002b2b0ab9c2ab6002ae60a6ac00ab9ee1f196c1002b600aacc0060bf71bf92c1002b38b96fe4b0400accc1f30002b215a5ba9e64b0400acc01f77002b2fdc9e54b0400acb41f67002b2f0abfc29ba002ae8b75d94b0400ab92e17592c1002af60aac8286d002ab10a5d000aac81a39002b2c0a9f000aac2e17192c1002af00aab2ea7152c1002aacb87c54b0400ac956f000abfc2afb06ab800ac8c297c01fc93a400abe42972002af80a1a800abdc1cbe002af90aba428a9002ab4b54dc3b0400ab882aacba9d63b0400aab2e1f58ec1002aaa064b400aaf42a796ad002a780a58400a9e41a68002af30a7c400a9d4293d002a76673002a75b84c63b0400a9ddb9800aad02a70ba9c53b0400abac28b6002ae50ab842865002ab00a9b2ea710ec1002ae70a79000ab842abd0a18000ab9a1daa4ec1002ae3079ac00ab88293a002ae20ab861da50ec1002ab7dc6e32b0400aa902a605fd002a61b87c62b0400aaea61f18ac1002a3db85c62b0400a8eee1318ac1002aaf0aaad2b800aacc1bb9002ab2070b400aac61d64cac1002aa6b93c61b0400a8dad4b186c10029e10a8e1fd000a7801e2b0029bf6a50029be732c61b0400a6f14cb186c10029ba432c61b0400a9f42a79b96c51b0400a6d98cb146c1002a790a9d6e5b106c10029b2632c41b0400a9d42a710649000a6be0ca986c10029ad732a61b0400a9d41c7b002a740a2dc00a9cc1e310029a8078d800a69c28b30029a6077e400a6941e62002a6e872931b0400a689edc00a685e8c00a680282f00297f0a6fc00a5f81efd00297d0659c00a99a1d6582c100297a)) (cond (Nat.blt j 16) 0x4bd858c29390a0dc04fb1310a4ed7bc018f84372616010ec5e8075a92bc36a9073ed6fc4bc019040015ec0029290a68d1f829bf003a43a94981cb55b34ed0f75e83795255e6077ec5d86f81af9073dd2948807807b4ab01e607a500c525083a43a01cb44ec0f6378524077e85d002d1c91bd0a9394ec8f98eaced444ba3773784ea4f30fe0a3f4ae81dbb0a1f81b364b8435006543504db488828f40aafec6109051dc2b651f3063fc0192981afc5291a10a48084b95213af3a81d39d0b8037195410e75e247b4784ff5e056400e5435044d25cb146c11230a5a47c029210a0dd2b0dc028e1073e81ba42f63f6d97e53b047ec00d694ea87d52ca5f194e815a70a5b0de948804205a33a8515e020c7cd7c4287706c4b05210a594296c5af1f500e9d35774ba1ea46e0a38d5d99c4ffc2f42f01bad06f893a43fcdb53e81dee16c011f41af3495d52e47a51b4fcdba55d82a323fe3a64645201c3b83c828e942300854260402150d815726240a1801b2a06ca024e50a8807a428624f70a5fd1f8283600e8d2d87991a80325d0c10a1b91f10fc7901f370a39257190e810a4815a56bc3d4286f22500c56f3a043e0ec067e020a1b138429fc1e54f30a5ec2832005c428f02cfdd2c8dfd1e50f078484a718ed51dc7bc24e00a7ec3b028b90a0f56d55881cee0a3c41b2f2e701298a37e4b11e146500c97450558d99c3e83f4293a87a943a0559028bd06c8c28fb5aa1c2a35065e8b901ceb00283907cac1cea2e300fc8dcc2964752ec28360a0e001e90a706ca41b2053c07a9404ab1bb43f3f03783714fe33e4b90a588eb91c07a022a626d56006bfc03ef33d4b80f74aa377062901c230acb01ce65a5065d65d3186c100fb52a0dd4db82b220690aa43343d0bd0f50a3a962d4a93893bc292d1671828aa0738c29ee0a3981ae106db4c8def55e0efc79428d4841c720d3ed8c0abc1af25ee4323f31b707ca97bcba0223d7f43ae5f10749004a73f1075c97d047f40a0c16897d400670a850406afcdb095284ed0a2a01b6b3bd1e33a66aa3ba4e007384c842853fce9c79029ec16512c4310bf37347b0a2d01d7f06ed8018c81413ef7ee985c62b0588003703e80abf41902950e03c028e5192f429280ed44293d42e0bc0a356b3695bd1bb5b56764780a5ac28ea3ee156c43066e0255086012275c1bb200f3e60abec18828d0d83ac293b112ecdb90b02e96cc29690a3a0fb035691b94765f61275234e8367075e97dcfaaa1718ec101090ddc296c0a7987f019b400f8c2af87c2810cc3acc0a4d83a029384290b73fa3fb42336b3764fd0065313041ee30a0c0a08296a0a3907e8fa019b20a79004a90b54213695730f3417630a048618c2815a74be13498c652a0429740a5da5d718ac13e3547631a04215042010b54108048a96ccde06c804f32f63f943833a06ab82876072bc29ba0a2c92ec1b390a6ec1ef03ab3bf2ab1b15e700ee02aed501d50a038028b53fe0ac3ef3f843736033919180021d09010a1f428f70a2895a52b01feb0a298282b43907fa0306ab01ffb112e6a1718ac106de0dd06b805673b53f533d0a3f02aeb4b60028ad072ac1eeb2a400ecc2ae83c1c108c2e029273f90a306e3f35363340abac28f04a80f42908419b60a295e242b3f147bc1a845697df8c28ae661 (cond (Nat.blt j 17) 0x1071c029bf26e075955f469d9e19d80499d19c49f018eb07bbcee800b04418d6bc1da516b0b0a90e8ab9a8daad9842b81ae90758c1c3f00b754405a98b841ff60a4d9aecbfc00ae0615f55bd0768c5a42a93ed4e0a2c1df3091f48e41df22ad668307a45ac0382b41da21680a94fa5f70605f45bc4bb062a09295b54dc1df2071ad9b437260e012785631959828ba4744320b0990d81ba3072c18dc1ea52b30d9994fc6b4aac0190c801620076b029ae06fb42af63a5002a8b757c56e41cae5a9075fc5942c244340a6201c77081b6d0a6c429f453c2f4071fd7a19f45ac2ab52f10a4ec0432760b05a8d8894841da90a6ac1be10abcce8800a7205882c214315e023d4e06324af2a43ff0aac81da857b57a07394f81fd01c3732a2e91680638579419653b21ad139a8c743a042a2427b002945802852cc28b34f25ef0affd0bc2af3727065908811d01b7c5684ad0a5e09e8ff53f95e43071c97fc706ef8ab0cb16f4014291766706df09904fc2812c828b24f15a3075e42bfe42e07e859643a0429b40a2c81b661be47206de95981c700a3e42bea0a6a94f41e7c06df0aa8bb429ed003436002436002810ec5a059c1f01fd3c4a5b94b93621690a8f81d9b0d58d2a09d0fe01ca5574072d01c6d4ae6f40b874380428ad27406d881aac2e3071940166165216dd2dd6e13a401d8c4815e45ac07285e181ca607c4ee0a8ed800b873404cf90c8372a0e01069a819ff83a962a041cae071f42e0c8201071f98f029a6005804fc1dd3a425b14b10a8d9333a42e27566f623071f41a67072b0013e0764e80a8d04fd0b49218d06dc2a375aa2210c2a35071ed20b87218041a660aed81c3a4be06994013c186d56a07fc2a588601187b19b52cd6a81cd3942a316310a8d01cef4f74633be2210b7521804ab1c9820a8b86b82a320618004ed473216430a058bc006f0999c4e01e6913706d9c1d6543f6641eb06af41ced2a9004dc1e6806e1393f94271365c706d982a58c6010758d1b13c50f56b47a88e47a42b7263122e06d9819371025620682656f0004d01b12f81ce833b1a80a1f02dd50e015e72a50639c013206a4bc073986b17ac1901aa42a400b75460401300684ba073915ad2a06a55f07cc85939034674ec4381f52390074212058c84814015e87c44b81992e01ce212f3fd1300a8941c6b070d002e1d5011c1bfe071bc4071a48a98bc2a2f546310a052b42e150201068cc2a2000ce019e70758d2ac2ba5006e86895d42b7e1ec5640614b312912a3f8421060f0c982a6d2a9244ac2a20071982e1d4a0100b8724041c69158a48900310c4c1742c31b041c6106fd8cc419e2ca87439041d3e07ad000a89461b91b50094313054d401b217a56d0add828694794bd42922a3a417562443b115800121078c848184aa072d029f61233e35760a4f01e777bc2e3349074b94ed1e06c45e55bd5b078c2b75070f4e8d0dd0a07947982a76075f4c0f1272652c31b0588440543108042866ed94319045840503f001950c414b14af07542080429ee426310a04045684cb83e104a2072b15d15dc0318c8411f257006c9c1b2253f3e93bd42e3ff1bb0fec988046ec6a81d7300b7524055802a6b7b26e46b02677332790a3dccf096b3071bc8dc1e3e00adc3d0c47e072a03d56801d801d4c4c152e0b875380402dd4d0106c841cff2634281ec579c6531090418a41a56ab063cb1950c6410c2 0x402e50c41073a01a06fc2c7e4ae6ee6ed6f22f42e8526431a041f61073855f80190c0c10f56e20aaf82150c201333734ed954390508c018723f6322a90738c9cc2b285bb5700aaf1885af06e92901d230aaf43802fc2e9d6a58a8106bb82e148201063b02abd0a4e1498c4281074954fd591b943f2a0a012bf073f800fa07b088e98b4a901cbe26e0ac8d6d95ac1d7556a0a76262720b0d97f06d42c744a43d2a9581480c847d89f02ae30b0e42aad0aa9db8d5d029fd0a5a0af82935072e1699cc829784029f30a7846c8007a1b447e0ac077b99817e18a0606ba01b61074b41cbd06fc01cfd1429fc0a59c26aa5e452b1ee6ab5e547057852c5751c1ef22304500a88001b347d141a60072f81b6006b9c1dab0aad832ef5ec0aad01ce509db1da42cc1b25676070c000f70781b247c101b3f076a822ee5eb073917b59942a98f98981ae6072ec30a5941bee074ac1a3f072f57d82c714a16a05b82fe2eb15598f7220a7f81b243600a98400771b147b0c1b3e0aad01ca50a963d62506b941cba08296406fb41d2a5f5077ac1cfb0a7a82c59fd6dd3f0bf48383d000f50761b047a081ae4074a41a3d072ec2a17d01dea0b1bd1fcbcdba0bd1a99abc1da8072901deb6ec6f00a0f01cfa0f306c89c84c94d8c297c003d01d429d7cc1de91af0b1b91f819c1d28501beb67f5b74fc0832f12f26e75ae07bb5a95a901ce92fb1f00769dbac1cf90aa84cac2a20003cc1d06b82c6d47d0a79c29e62e746a46b5625be5e6076981d6e0aac59843a5bf8be98ac297137c070a419f4673001cc2958e58841941cb60a5812073d829f54fa67d06fa57c41de71ad2829f80f056d072fc29f9242ab00c3725d6012f807ff5d8800f0071063406ac1de50a35ef06f9d8dd7fc1cf40a7cd9ed3e01cb40a4f880a7d95ac1cbd0a7dc70aab81c7f0768c3b96cc1d240b1a91e8408b918f94fdbec00ef0700b1a51e42836073d02a7c2ff0a7ec29764ff0b2942a5502010acf42ca206480c901dee6ae1af72162c3f36fa003b41b82817b0180d06f919e13d58d17f01cb10a4ec50778829f3568072e829f40a8dc6a01cf10a7c040aaac1da00e90eb0a3ed6c01d210dc984804cd41af9072c9a815f01e7c081be40a7e418fe7330a9e53f1cd0006c6ae6ab0a3d42b36077acf9c00ea06b0b1911d19ed6d55e12f86fd1a5ac181b55a407b8dab98c8bc43c83c42a343e657c077a9180006200432050446794fa1b9432650b0559bb150c241076f088000e506653e1a00b0fd1bc1d78075802aa366506fec2076ec2aa1072c94fd8fc1bfd06706ff8bf0bb02963019f96e0c9d90281532640b04293207aec2a6f56e2e90a7b800e10746285f0072941cf5076d85f02c3b46b46e5644fa46714467b5b55741fb1e22e05d8f58d81e255603b04f34ed075d0ae028280739829b5d95e43b04bc02e8a8254b106c12aa3e207bf400be7c1c58957b41ca25610087521052ec8e52b01cf15e91780b0dd19c1db30a9e47e0e0788462b36375a8074e01c6c63d068f01bf5d95e64b04bb03368953c62b0429af0a7b19f99eca99bb81ef93be013cd7cd4f42dcc8201060f029ea07bdd9f0a90061906b5ff5e74b6264234076b929c7cc90abd41c6853b4655b7076b45cc1d0c82010b50a8d41af02f724ba4293e3fc327197d419e72ba00ec9550725394ec1ec5421904c84af8296232c56117f0065320057ec00b216d0b0b10f0591af8fe82))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106e941f6a183b81b212f66428ff7696e158007d1390a407e065e4ed59d18a0ac920a3fdf91098307ec4ad02b650ab901b223bf69806e901b2084a952a0400a207c07b2fe3b02fba87c63b041d6d06bf42afc84a932a041ba0002801f01e95816c58d97b09cccbd3e9281bc41bec7aa4234fb7bf001ec1dc1f81d84cc1e08065f98f1e8828fd06dfc1b18b199c18178d990ab02d6806b6320c2150c6010630acb5806fe4007907b13107c0766655e12aa0b59828fb009542004df80150c8016f56ba32f00a95200419256ac06707ee02a3407ef418cbe41abc621698c61e94ca81076981bf46b407ed0007612a37a6ef542550ca010d8fc2d60ed6543904a84007306c06d06e0714f46656ec06dd58d019746323775fd2d5ac406bc169428ac0ca8a1ea552810aab880ac901b730a2c8fe4012706d5f65b707cdd0881bb30aab4fe028f5001b81844993c5989ba5e9057355f5270218650a05aa1ab3f94c4241a8c632a04b80006506d06012237c63827b07cf028e17780a3982b2e6a906bac7b41aec73d1e7001801b019c4842ce2421530b058c41d3706ba428ee5ef77627b0acb00065783fdb8833fa082ce0598c01d365213a572e0a9cc017d0660fe0b20a2842afc06da4eecfcc2b2f5ed2682bb6396e5005f01943f5b802c428a02340065425042afa06d9c2b3b3b97370acb4006717a06623923d23a0dc98280403eea181075c81f790018dc0604be06d9188dd9c28e2455258ca813c015084815f528223401c64181d06d8401d508015ff009754704025950010c287d06cdc18ad0a9aae1f996c1074a03ecbb01fe30145db06cf01b30215430a04aa41b30068d44b81cf2b87e64b0405d560c0ed19798cec37254a010c193b0b2ac3725ca017260a7a029f10a5e404870ea4b06740f43700aae82abf013443a402590c015e133600b85260519c9e419c2ae600c53c00c56800b56800b5a400a5a600a5e800a5fe0095fe0096e40086e40084f700753000653c0055790045be0035f40026bb004d07bd2e44c1c6365732746672be256f95881b23064bc4852931b05bf42afc57b522082aee26e122121004c821ed12e68aa89c99942c6e1d6f032a60aced7b968c2aef5ad533418e001311ec12d64aa49c59902c6d196ee1650ca814b506bfcae82f55bd99825ab0bf0b1bc1e745382bd4ff002c04bc7a84ad726f6622b9114f4192a4b406bf82f18ed5b99958c42ca94b9534081e730ace81e302bc4fe074cd5dc1cfc073e82a320abe02c714296f80739c2afa336002bc4b82ae91e912a589b9984ae0353c064a52cc1afd0bb63a56b26a6eb0b2a12e1c802aed063ec1b282694fd074c95d81cfb0b1b82aab6390b9734335378974c62b04012c0ad50a809b18fc2b355e857d072ecad82e58e0a902c685692686e91e70b2992d81cf0394a96bcae11d84063c0297a06bf1bf82eccf36578cac10ab982ae70aba82aec06bfe55318ac137a0112a126963c0b194b5ac4731435a452a0643108058b800cf62927b26763a0acc178d5e01da22b125494acdb902ae40ab9c2b641bf0ab882ae30f608542080401250a6349e49958e02b2e5e1576072d189c1da02af1d48cac5b882ae20ab942b621bd0b2ed5909f42c615a846f (cond (Nat.blt j 20) 0x4517e2654ea849652a061258428107eb1bd01b3f0609dbc4d8429a70713f63fc2ad46e0b93208045e05f01a818716b5004ac4944c84b04bc7984c1984c942c2e7645a57a306eb42c42abb00ca873058a0eb02a4c420162673b0a7b55f50c1ce5946810a0802b3557d32072c670067c429f073e07ff429a22a806088371d520107bc018a8753c61b04ccc1b7e003fc4843ec4888fc7804a84ac2c2873e0ab06d902a690610b7cd9b45d1ca59bca958881ffa0a5fc18a60a7a41978753961b050accc42beb0acc41b7e06e0049c6f84984a18edb818f4fa5b8c2c7a0b3dc2a672bf6ed003e86f42843f04948f1ef476b636b0aee8289cb1bb00215080100874220430b5f0297b849631a041f3916e56d5fa003d81f44946e58d0be1ee436b23670aed81f9cdc1d3006ca18003d43e04886e1ee02bb7074d9d8c1d90c6016b03650aed18cc1de02b80abf41c630acec50a4dc29eb1029bf0dfd80318c501074b40076071004803e83f83f01e17818c5ad9eddbc0bcd2bd6c15fc196f06c8cc98b951c468c01b30ff0fd0fb0aec9b9c70a18998c293e0acac29725bf6b56ef2f243b3fd57e06c881c690a1c158000f76bb070801be52b3003c46bc3d88c03cc3f03ec6c42f01db10be0b3882b210b38c533d4aa5f96ba06ffc286007dd41be4528731a048acac57c9afd2881cf206bf93ed3d41a6374fedfbd0a0c42816e5a83c61b0401ad6e163d3260b7882bac0c2ab346743c5ed003d83c41de3061fc7982cbd070e02e150a012ac4a406fe400f23a42ff07dd01de1003c06a43c43b82590ca016a133607a3a33380a6c0287e06eac79ce8a1d6a52c107a8c2a354340a0c4283687a542a04dc479a0a94c681078b400e40ea1a40ee7e306507489cbce90fc833e1d2a4ac147e0b0fd8cc29232fc07c006883a02f4885ff9ed5ac447b16eb07ec0ca594281428651a044d01eff33c539002fc3905fc38c3a818c7f9ef819f806d988073f5ca829fa0ac841a9ab97e9fec293e11db8e532760b04014c40c166b070b15a9acc1fb706cf01eab2ef0609c4c508c4c800e70600e50e62f55c2ba80cfa09077c01fb92aa62907bec9853dc1e200b1990c8ae42cae07fb9484fff5d798ec1002e42f07e42960067cdacc193806bb18a42dad07be41bfb4ac5bc0b1904ac7d61525cac123e626003885e02f42e838c7dc18d6941ff056e3e46e14e30a4dc1b2d1ed061a46c8c3eb061b01dfc07994287e23d064dda856ea14a582c11f2002f03805d83842f82ece99fc8f917c92070892fc1fa6277a84d63b04f85cc6582c166306ddd5ecbb612a54e81532960b054c6582c1242ab707bc2129cca8184a532a041bf0da7e63b041f2046a4e44ec3a1a52c61b053ecfebb68c4241079a002dd49813650a0a029793ef066e46a9d4a8c6c1002ac2cc2c429f20b5f002e109015f7077c02c7a82a731a04cbc283e086981d7e36107cc400ab3ea2e10acc02b72002945942bc29cecc2aeb0738dbc18e4183836c0aaac28e50b5e10e17d025a72b77c2a7243a0084213ea067f49b82b2d0a94208059d10ad09d442815377ecfe651090400a81600ac1bf0aa3270796393ae27e2a02a227f1340685bb3ab0fb8328050f4dce1ea4ca81282bf50aff42aa42ee3e44230ab902b270a9b99bc01bc5665600b4d800a60a707f0a013c13a06ea199c19a76650a499ee8ea916ba061cca065f0909eb81aab4f80620028c2982941fc2846e82804ec1d8ea4197b20c88edd9d0ed01d01daf0dec401950dc14350ab80292866b4220ac801be6 0x498c1c700669d48c8da54f186c157c006c86dc9c06d46ec6e9ea5ca52ede98b062bd391da12f82b650a3a01b0df429ba4f47b94f67e2a73c61b04fa8ff4296f3fe3e91c406483a941a043860e9d06817ba072ec1c7b5a92cd071e02bfa07bc42bd49c01b64ba5a95a706194fb801b61b50053100041cf9070cc40b1d9f4b757d006d0183e6f8077f81868354f81cf800b8436060e9d46817001b0266662061a4c082b3b0a2f82bb80620debc93e1006bc6b12cd6c8bec183e3e8006b89906a46aca77d6fd4af77a4b20afd16c42b390a2f029ae4e87b62c2aea3f20b0c82a6e072ca16a50e810c2bf007b9dd6590e814fc006ad2b8c9504281009753604c005f48f840b299ef0192e077cd09c2b330aec1a432510b04019440c1005f05e08ec3fc5f4680694183c4af7330b5b12b5cc58c58c929c2e217a47ad00641030513e838fa82ba90874108050a584281ed97419054f54ec1b7523e538742a052a60ea50a8172172323a0b0c02b61628060d1d52586c1077a402332b217517d47f00743220419e80729c29e84a50c2a3b119d018712ad0b7e2165842810ae90183e578005d45c81bf7071f95e54a42bb40b0bc2bb9005cc5e45b85bc5b08bcab85dd899e84ef42c2c62a7ba6287ad47b4ab7ea0a8e19c4aa820aaf1af028cc8c2d82afc009dc1d703634ef005a85c85dc5bc8b5891dfdf95b951e4a8899c18fd2314a00b83108041eb0573071e82a3422d4a0091ddd888cc1fc2df2061ac017516822b2aa16d62277d3b94771ff53b66d062067b82bb4005a48a05c85c45bc5b85d05d41b7c7e87e54747e26e24763a367b4243e43a50a7a54067a001d4c88162122d188b81bf00818695721d1b41cb523022122a4711220a3cc1c66005bc5b88a05b45b05c85ccf895d1b802afd7e447211dc4e84e8d4fc29e70a280522d06fbd1d1880186857146c22f081cb42202294701210a3c81c65005b85905b05b489c5c55cc2afc0ddc14f9afc29e622c7e34713a210186746b22e0a1fd7f9de4ed418663e15ff5607818fa4fc1d1bfd95042410a3c0016b5fb06373e005985b88905a5af0287c228617e82dea22b0a8fddb579429e32290088c5a05b51c1bc91e5fb8df0df9dd4ec43061897fc2baf0609829e287a953a0489c899adc8a51b4016b1680e537c063d11a402e1d1814f537906088ee890aff5ffc1bfe0a6803954c61b057dc287746856c15fe14a878c016513d1fe1681631693790b199df0f9402a54c010dca53804ed94c54bc2dcc42014646b30a1cc29ba5f3220a54c61b041c3783a542a0428e3220001cb332d4eb4b7366004d85804fc4f47dc58599c187542107ee81fbb0b0fddd4e06cfc2b7b34fc8f919cd58028d9c028274635fe6e63703720a5078b8286f4644600c1fe20aa802e108201004d04f44e84fc7d42c3d7733bc7740acec1f740e10a65b50a784a632a0433ee064a41ef0063d7b694c6414a00a8815c429c1832007c04f04dc7c9ec0021d49810adcc306dfdeb829159c20ad8c28690a7f91d418300a7fc013a3b443922a22f07b885cc01ef26e13953f4ef00c932105089e84182d23f0a7ec2a2977f0ad802e1c8201b87ec3b04012812b13312a13013726a1311351eb12d12f0af0b43108053e90d5c802c327683b11c1b323e56672337ea51b8cde02be70af075a1dd5995ff5be41bb1329402a650b5682b6c2c1f695a9)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10b1d81da876e1e95bf0a6f1fcbb654c641075edad83b4022d2ee2372382ec2362020e54690a5994dc196c4f80a2c42d36061b01c360b1c83e04913a52ec18ac76a07c942a710a2e43e4022c2ed2352371c1982d35061ac5738202dba0ade820b0fd2d94d8c9c19bd64ca402ec2361b01844403194501064a82c021d4420179dfd4d452f14630635360b85ee7793ec008a08c0ba48b86b48cc8adcdc346274188589f882d310619ddd81d37075c82af11b40b70b1bc2bbe060882926079842073ec2c725b2078ac02272e80b4c0186606598cc42c6c4b73e906ad03f8286800b9c8b418307b60e36330aef0022522d2e62302287317c4fdefc2d2e061912b419642c19250abcc2da16a4ca810aec8706dd802150001063dc6c02c2a0bbdc37ef138527610a051d499802292e222a22c6c4edeec2a780a9b5d658428132a0b87508041cf24700b198022422b72d4c2c3709ce9fb81ca60f53fe1200638401fd2be2252280759c2c3676d0abad0dd71370b498183c4a51aa084802cea52b0b1a85b06941d6a5b3007f0af42d25060ec19a3112a43a01cb8007ec88caf08848990d5ca951357b546a0b2e42d24060e8193a381ca373811dac19ac0b0d0021d510153f4a41270aec01d6706d62416952752816c0b39c3983f5094c428100880ae48847f888cd484c9ec819370a7082a6f0a990c881dfb073ad5d02c3f211a472f80ae982deb007dc7fcae07f47e8889fc511317b10b4801836064d9f8dc901de506c9884a40d4841a829301694680aff82c3e0bbac4b16c61529cec1073a4c8001f52b61fb3c2cfe060d11f551cc428107e9cbc48e2152a4ec185a432a04bf01df5a43c61b055b400087536041f340ae955a8ef401ef1f62af1ee1f1204a1ea10f42cac6fd064b42cf7060b45c10a03078b4183a0a3a44885e8e8cdd02caa0a40ae902b7c065d42cae2b30699c277d73e1230aad14882d3a6f1260005c87e03c019380b2e96c93ec18793bb5e15343fc007b47c87a07dccb07bcab47e06064ac1e2b060e1f8cac99f13e00210c8810ef0ac9dfd56f0021cc8010a2070ac2859e02e7173a074d018ea074e9ce0ca144281a85c61b0401e91e52a81ed3271f31ea1f2062a53e93f1df9e802db9063063a018e7519f99fd3b9fc5fe8b07f07c43815ef8ab53cd9d59e42bb4a84c61b056da9d7186c1072d018a5328410a041be30b6f01c13e1dc5dcc2ca0072678007b8784a907a5067a7ed07b67b7f64f07c18e3063913a0f073c97ac196a35908aac01e51e01e82a31ed1ee3d9e5fb01e93bce073c57a9e063899e9fd4196931b94a0b2bddc4ff1807815fa018e34e9193dddec40aca41c08259064435432072c42e14420185a741a0401e21e51bd2a01ea6c18bf313b19d9fa59ddfc81dcb073b979c196624fe5507583a951a05f9018bf4e50dca738053c8187f0afd960a7f8fe029fd0ba74380401e61e776a0ac881a42e9d4e0136a42a072a4f006f13b4025d4d4107bf54cc01ba3f14ec7700dc9738042beb061d81e2c0add1d953a82a3d07bec7526006e07806cc9d84e8266d7e84e24418b54ea76e0aa803a4186f06b078b95e801bf7ae72e4e07ab082be71801b51be2741ba1b91bc1bb1383c18b34e6061a52f5785780021d0d813c1e4186c76256e6e1074e802dd0d813eb061c51b10b029a9 0x47ec0214c8010b1a82bf30629c18a35f30a9902aa4122535075c1622707fd402ac2b007b2b7601e8accdb08c0ac41eea063dc193b1ef1f0060e8f841dfb56d7390b3b818a2114813e819670669018be061a81f21519640a04ca42b2c7fb07ecc29a56e34e4075b81ff382a951a0402b30772ad2a92b5548b4ab8da41e0ac41ee7063d07b0ef95a82ceb060dd6d910618402a591c120186607bf5fe0025d504107ebc2075a8407fbdafc3066981ebe0ac9c02b02aa2b1075481d0d9819351ea1e9060d01df5733061f0eed6cc29a007494c91fc0197e5ec0b18c057707591af59e02e2f7ef5eb00abc1cc1c8aa102a93641e73b95e8064cc7a01832077ce0a99068182a751a0418b40afa002a106f2a52ac34894d841c0a9ca9819301e51e4060bc1df072e061dc1ebf063b0ed95882ce35e5241839075b81960e543109053a365f952c1184065b818a807c84199065942810acadbb82b6807f981d6182a941a0402a027f06b2a62a1064f9d060cc2be5060c846310aef82c681f500a7434041d3e07f8c7d4027d06827e181a4a94ce89fc19291be1bd060a01de97273af5be0759d0c5d82c1060c41d6768182f1e613563d0628802e0c9010aee82c6407f801d3b82a741a04009e90027c3350642a05ac4ef2019a01e21317ed061b8187e72d4ae4b0081841d62336075c88b8027d27633227827c2713342a027f2730631c784186d07299fa8197f7ec00a8753044bc187c4ad0fba738051c418ef317640a0419694bf52b1295ad0076310041a67062b94e818ec07294c5d84281064bc1f312211ac009accb9c2741f275df818ab30192e1780609d2f02d2b15cf52a52f8193d060e9ff51e91e02cb45018bd859652a05bc018683c18f40abec7c82caf4fd3b4061f97d45c5cb42e10420184a931a04026727427327127032a26f27627277a4e4201d6a0aedd4d05d1198192a0638c29a267618186411cd9e9c1df146952500ca8550418e606b8c29b32fa085b05c9ffc026d2731ec060a8182b077bd6841fa11f5062bc2c2e0abb56e5390027026432726d3252721eb6730c18e54e97f64a00649c5c418204b50b4914c449825a01ec1ea071f0cc4026f26d26e263324326271547a86d818e9079f419650618018e4064985c1ffd2d02d237764e0075982bb35300a3a479c18e31a3066c42d6617e17d009b89b09889c09a87a49c49b4c94c8d47f447e064945bdff92cc2d224bf075954bd3fdbac28f30609ccbcd942dbc0abac28210ab901c7a72d1b55b2074a07a9190182607eb60a58c6811a0062881e7b068ec1c734ef0a6b868429b3009b89b49a8c8d206281ef15b81839062f15e8f7fb1c347e0a5ece670065890c5842c10099099d03cc849990c6182c17f7064bdfbdec11b11a81ee2187060edffbf14c8241207e40190c9814ee4a6065e5ad02b2807e981d212002672682fb3098cbf498818ff074a8010841c157321fd018797b5567060c818bf062e81e734be064ec7477064adeb11981ebe319650a055e10c5942c1429650a05fdff950c64157e4a047e0ac89ab01cfb07e820aa4c681008fc9848f48f08f8bd851ba23b26007fa81d2356d431750b0418727ae560060ac18ae4af4ff7650a5b4bd99899857c1fbb990c42414307e30b8b12882c91b42ba2073c8ea819b3065b94b4ae1fd81dbb2ba0af858854f82cef0a8ac193b0a6c41eab5a32b5676002065bc023a23923823c1b606b311ac64ec4ac46d0e90689c2ba00a5a94ed8f85543961b0401d0c4c17e8) (cond (Nat.blt j 24) 0x10040f107ce4014f8418fb0043be065f800c19a2002065f802fd3283250a90620643260653223bb4c2a0180ca43b1e8c2f3d0b4fc18f626a24182c0ae99c0b7f8ff19855b42d632211418777790b5942865101c3754a632a048941dbf27682a631a0568c1f3206bc82d652384fa074a802fa3250e940298c88185f2ff09dd82862182ba33f956a0b5818f82d62060a590638c2f3a063cc99c2d322e70ad942a6c0b6e56882db5274076f400a40e80612f874bfc9f4ee4f4382fe78180294c8450ae882dfa77f0b4ec182860fe15a47f418350acf02cff0b4fc18e2067d01937759631a042b78429631a042f780ee275063a14658c2810ae90282106295cb94bc283e0b306d2bd076e42ce20b6c42be90b6d42d2e0ad8403b52f42fd2ddec2d370638077f70819330b1bc2b750a4d5d9c02f42ff0e328be41fc2f34063b4985dc829340818bd078888949fc02f32fe6c92f20e23b164be0bec18be7710a4cc2c6d06ba803590d417fe070802aa80b4e84075801d2176e0a0e818610b8f5fd19b08a02f32063ac8fc2bb76aba85d64b041db40acedee09ac369d0a01263010b8bdc52ee5cebd6060f82e3a062e90a8cf8e062e02c7c0b1a42aa5064b488c2d786a80033ae064e400819390022ec07ca803930774122f32ea26f2ef627270065f02dec183f0282f0a88d4f54ec2d31082b74060e99842e3607fd82deb062f02d7100bd4bb8bbd234f44ea89b8bc81d89bc197b14282e53c0b6a58d58983ec2a22064e418b652306fb41877009852704197b0b280192c0b7a818e26220638c19fb26407ff58fc2b340b4d02d210a7ed8bc015084c15705644e323975c932a041df267b009a8e241c8bb8bc4e90e981c49ac19780b1f42de75ff081e220adbc1bf50659018e05680c2d31269198b0ec002693483a32ed28e94b909a818340dfc020658c40b8c01df463f5375717e70b79419e02bc0bd9002ef2683072695fd56656a0e0077cc02e72e806e21088bace8ca2675ff062f018ac060c01df10aeac2d290cff8cca1658ca810b0bc18bc067d01ee40b5ac1ff666b00bb0994910b98e85080b941def060b89997e9f8c1bf30818b26730b59c1dfa00506b0cbacba018730aea17e420649c2b650a89d4f01dba067c82d7c0aca80101a862bd2ea37f0ae9c2d2507781ff51a81ff80779819ba074e928018ae002142d7b00252b00237c061d400cae0794008197a0050802b43782bd3f72bf2bc06423c2bb2e31419f0067bd7c57d17c819f256c062c418ae07ce430b6904dc18a362e077901ffc0779cdd42d0fcc1de65360ae882b3d066c018ff218640a0400622e1083067c41f2b067a97d41864075dc02e02bc0a40a1a47b82d720a24f800afcae028cad1f3f33742b12bb2e007bc818ff70186c0a1a04c09115d450b3d82c610a4dc28f400853240428306af08dc1ac9ef8fb818e57ba7b542a42c6a400284dc88d8280ad81fc1c53d019b15f836901d2ae2bb37170ad829e93ab3727685bd07fd418e36b80ade41dbf00aedc2b407f2ad3702346050b5f001d50d81075f01867075f4286308187a0b0f818e11364fd4ff066b81d7e0b1b8187812d07fcd8958901f274af0a8dc068ad4ae01f4ae4db8acd7c82d7a7bd12d0ba803d829320619c2c2e 0x4008329cf800c186e0033756770034a94a500344b0a998008dc5007288007d14194308dc42eb106fcc1ce00bce1ba1be4186700610f0621c2ab87b26a9078ec00c181ebc008a0a3840081e429a301e0780ed0611310630a5342a81882a44149fc9c49c81931268002141842da90030a70b698019f0ea2ea0050a30e90b0980103a0032a1d4100533c66c00533f079a001018a6003060fc00818e3003080078584915503801ad107a0684e90b7c02ce2249c8006807933c07733e12333f0bf07c483801ecce41a94060fc1dbb077dc6116982ca16ed0b9f80150c48106edc2f242a0089ad88c2d7926832d6770a1ec2d7b2ad0aa956ec033a337066401a01e4e1215298ac10b9ec183c0b1f81f336ac0b0f02db47f80b2f8297113f777da4e63b0402c1942e8e3c3f900720643ef0c9b040065210041937002e4d0743350b7b02d652610ade000b82c3ecd06f0b70737ccd8c20f062331282deb0087546042dae7f2076c81867268237066f02cb80a5ac1e775f000b542105ccd0998da169cca815b127c73f0dd5298ec10a69c1c360afd800b31c1ab70a8e4a88008aa81a53dc00870f4074d000840af6819ca94008f8c1a22)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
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
