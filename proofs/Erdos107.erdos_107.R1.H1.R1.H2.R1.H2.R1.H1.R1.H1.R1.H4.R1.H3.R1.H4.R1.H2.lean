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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,false)],[(3567,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x6e77196810e31af1b00a85438065d508641c954219046b950e58ac10a87548046e61f7256811fd0f5632c10b061d258ec107432080402a72642a82772abcb96319042c81e82cc2d02a59520100c6545042d42d868c02a02ab27e2ac2a92a32262602a42732a7b97dc6b043ee5ce010eda838043fc2d45e44e44a02d85901c46ac595cca586c10710e60ff00a832404026188c1502a0842010862108045ac021c840107300a7324069f718a8187dc61a043b69d2010eda758042fdd2a0ca8175a832a045f04c9e134744d452c1dc1e01d84a83ee50e0106a432961b048805947b41e90a58c68107a009bc8b09c08fc9cc9e07ca0a590681b96c54b045cbfb71524117b07a681ec3b41a54c9906c107d0f9009949cc9a88e89b87b5b12e38031905410096410043ee50601b94d32b046c642109045af2e590241169321640b045c83718ca01007909a8010c84c10a94218043cc02a50d41007e88b48e88e08f49849987802f04845a02f4e3c4d83d83941f018437190e010f91302c5cc018c84c1170321650b05387dc63a0418b2e5942410e70ed8428041982e03ca10a586c14c48c1d508601067854962b043884ba17718e81008bc6d48b47bc8cc8888c88d88ec37190a01541c0cb718681b96d32b043cc4a03a02df2e58c241686a802a58d41421630b0591bb0a96218042a10860162e5b0c2c100c62150613718a815a1f718a810ed84180403194941521630b042ca106582c1504942f41d50420185dc62a06152586c10f9007f86ec7fc7b888889ea3719281b9dc64a0617719281a7b943a050ca582c10ed84dc63a040318c541879631a06e5b14ec1fedc53906e5b716c1879652a041f194b186c1542631b06a37196810ee007ac6886ac7bc79c7a47dc5c47b8372a0e0106c00a9831043ee60a010098721044affb718641fedc6290449448bfb71964100cb61304032588c1a87c62b06e5f18ac106a00c964304032594c1a32b61b043ee5d2010fb9758043d402a4c9810c4858fee4a813d2006d86e07905e06f04f86ec5d5a07f0e66dc0a83208043ea0ca0107e0b40b20ff6dc5c2a1d06010ed8748042a1d0a01741960b0401d0844100da877061f724e8106487dc53a064cb186c10f3532c60b042a48420107e054210805d254ca81b92c61b069fee4a8154a832a05d524cac10700fa754804295042010a4a7dc95a06553186c1005f86806905804f44986b068c3ee60e010660ad0087326061e594e8100f653507b73d96c1879643a0403d90d41edcf64b0438403258cc10734c3ee61201874962b061e595281681cc3ee54e0106e532961b0615258ec10a8532804b0ed8758061f72528187dc43a061f70ca81432c61b042c61e50ca81076b94c63b0650b186c10fb94280401661261720ec0620fb9858061d658ac1875964b041d50ca016432109050cb182c107521080617710e81852961b043b614a01004e44f859c3844b8032584c1872961b06e57712c1b95c61b06e5718ec1879543a061e54ca816543209054cb186c165321090403150d41b9dc53a0429c842016aa3715281a7b932a0610a546c10a84328064cb182c10fe84280613b24e81004904983982b3b7ee62810ed854804032580c1a8fb95a043ee54a010fb9548042a150a01542961b04a064521960b061770ca810a852180401210ed12632e5b712c1879642a0403190941642c31b04d074210804007a0e70f70fb0b40f8832961b060ca582c1b96dc1b06e5b042c1065002bc3cc1d43c83d83effb710641fedc439058cb106c1b96c43b045001c03d82a83b82f43c718c84241621c30b061e58ca81079066002b03c42b82983a85a97c64b07fb719241002ac3b82a42fc1a428c39c2daa5f71ac1fedc63904032d8cc1a8b632a06a5f18ec1fedc60904c85d82c1321c60b07d8c84241a8b732a07b73d8ec1b73c60b06e770ca81219730a043ee4860102a2d90e81a87b64b07190c82416400ab07e06f0b3b63c10b06d8f706c1fedc1090400a7b64c30b0590b0c2c1a8b642a04007007a0ae0670ab076320805d258ca81ba9630906ea58c641b96dc3b0485d8c281427631a052084210806ccb0c2c1a84b32b04006b00000bf041ded9770ec1749653a0421d0ca015432109050c9442c10872108072d944241729651a040061481d81badb715281b64dc3b07fb70c241fedc319055070c2c1b64c31b042590420100a06e4bfb72a64100806c060fedc869040181a8183fb71da41004068062fedc96904000000df0419403fb714100540036a59c10056c032a59c100438036ea44100000033c16c032ea4410077c036618410057c0365d84100564036e59410035c036e58c1004383b6e620100000027c13c03b72dc10074803261841005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x13ec3f53bb3eb3ef3f4645a4c16a22e16c13a26a2202e40b31c4949c87dcd9c6fc498be87e0deffb70ca41876932b04bb87dee5b0cac1076210804bb458cbacbbc9c08ec8c4e654c32b044ec49803ef3ed3e03e237d3683a23e63b53e93ee2641fa4c59858c60ad16416513448bf06ac72480e837507d00dc8700440a01ac0096430041c81cc5c81d41a21cb106c10e80652f23342e70642e800facfa4f84ef0ef8d90fa8df8f88ec4f94f162389807d84fc032585c10a82f70063215040318c44136e0761a400c62110438048c4f08807fc4f44b0bb0b8880fd0fe8758044c42a1d4e010f9754962b05d6590e8122d07426d0e007613027032b2e60773a1fb6528100874240403b33a23bf3733b73a63ba3392e52bb2bcb64dc2b04bb03f43f878c3faa0e0100feda5044d09b1475200d8735048d88cc1b43fc9989f09801bc3f89a4ac103242bf832dc1b058cb706c10b61f72a000632030480054324049a888a9d6d92c1742961b041a83fa9d60100a7424069fb6528100d948d4399f0fe854804a983f217b58e812a60e7fed620904ab83921d358ac1003e8b0aa308c0037d3ab3a637f33f3a337232523b00a985104ae03a43a86bc032594011af2af2a52a6647fcf4088122aa0a62f2642c10b054739420a042a548201b94dc2b06e5770ac112a279c94321906553042c10a00a8540804894037b3673a02fa3773343781a627c00a8754058a85dc2b061d7712c108521080490a87308042a1cc6010fa87380401cc844126b075cb9521904b81ce548281652c10b0402ee37433b1ef1ec182e089c8d655370ec10b626800d98d90da4bb0db4ce4dc8c98da8a804bc2bc032591c1261221446c87dc7c43808889c489cb26e1ec223642c51b07190c864100c6435042b87e42f88845cee5370ec10bb1f11ee1fb2b60b2942dc1b071950864100954220498003655141a8ed95a04033b33e2fb33f32e3623672e12371f7cb96419043c49883c89b49b05ac032504c116b1bd852941b0594b106c10f01fc16c1281e800cd8bd8d8cca4cd0ce4cf4d88af02a08c87c87845e04f44f83f83a151e00f80ff07f383b61ce011a21e71e11f30612611a610c86410e7432651b042a10c2010613c1806d86fdf4150d842c15459930a513a00cc0cb8cccbc0cd0c8ccdccf06e82aee7718e810fb9328048a87a86e48942a87b44e86f83ec8ac3f03fddb96c51b048f41e4a884fa4cb042c10721b9654c93b054c9842c113f1bb00ca4cd0bf0c9c00000bc12ae32b32f1b20aa16e16d1b31aa783cc1d86ac021cc9013c8d00210c881327651a04fcb96519041941a81f003194d4106600c88cbccb4c80bd4ca4cb8aa0b88c983a859029059c1d07f86f803258dc1644a83b6142011e50ed8538061648428198532190403248441fedc21906e5b70ac10ea171288d06a851ac405981a05aa5d0c8641872dc1b04150c820126c07100c88be4bf46cc6d21d658ec11b71b40753208046e10c9842c1cb961090402f12e42f82b12f52fd1ed1ad17c270009632704a8c0324c4c1842931b0614a4c6c10087426046ba1f719281875932b045f002e92f62f42ec26f2a92ed2f52bc2f00f006b12f6c79500043211042b07d04fc2a10c60108543180401d0c9011402e58d410f30bbcb93219043ce1d24cac113e0f312f68184506200b84bb0a84b94ba099cad0bb418c49c6f45b07edd5258ec16ca2d812d0fe8748049c8b87dc65a061fb656810ee95dc64a0612594e811bc2ca1a800b9cb94af49e8af8b84b98ab49802b5c0ff30019084c1cb962190551f2632c31b058cb146c1269fedc51904398654025950811611b51220a8743806e5770ec123a12ac6532190402b02bd2bb2a32b726d2702b42bc483daa1f71ac11ab 0x439c8f48f8c8d090fea1e5cca81181b0733733637c142b4cfc8cc8988fc021d0d81749320a0401d0c8412684633fe2bc36516413822e2662312321a7013b52b13e52b53c53813d11cc2a109c4f82e03888e08e4bf8ffcfd4dd003fb2941067b97dc3b04cc43faa1e0100a873104e947fe1d370ec12271a600a743404fccdf898c69c4f0984e850f0fdc4ec6a05885829d7712c10a63a517317f00a8534045843b6552010138d1e93953a93852d928d39d2811a53bd3982cc2d01cc02e58cc13fc0dca87804df5094bf1084ff8bf8efcea0cd4c8d53245a1ca582c13a82f20763b3077201ec63771a037a141f0cb0021d058107c32f33833624ce43b44a4d94cf002150481a8dc53a04cf0cf4eb0ef8ea8ea004794e836f1fb3753e8011851ed2fcdc7d90c864136e363012e52dd3952f11e52f4bacf88e80ed4dd4d901c4c98dadb0721f83661f033237b32164fb92a0597ee4a8137b33836033d38df503b7952c61b0404b54724a643b4a84b34e14754b90a53b13713600dc310804030c854196dc31a04fb9dc31a043dcf00321000429cd958fee46810a42372fc3613f33ec2ec82dc31a047b4794bc2a3190e812f0a8c653a043b60820136d32c33333833036f3343310fa8528040214808136fa8ec95a0654b182c13a70129918d2a51992a92892910f51b11bd2c90b03ac1d8afcb80e890e438003b70d413ee932c31b043a80318c4c10a0fed321904ba81dcb9cba00358c8c17cef8af8bdde759210a061e48428100cb64304b85a0a875080550fe8708061d34cac187dca4a04c9c6c61fb296813a5a42c61b04cea94b0c6c100a94260402a54981a94d63b06a56d92c132a33f654321904047146d47e4314754744644783f747d36d00b963704ec581ae3b03aa0ab1ee27f3ef0ad2a04224231b92a100c930304686ccb0c6c12a0872930b061ca4c6c10072100042a1c4201103b61c2012b6879320a0469cbd41ecdd07a09f05e09f4da8cb49c4046b42747243a46e46a33a1b03a71e92ad2ac00da8700480a8740804ac5d24842812b4b92c31b04ae8af42b4b829d6ccac1a7dc65a04c8d94b0c6c10118cffcdfc8f4031884c1164874dc2b045ccd9004693e24384683fc46042f463ba8762906a1ed8ac1181df2d8c8641b62c31b04dc8facedc03bd43318ae850eda878049a87b63b04700cb6350404333f043542643f43643a3f34374313b9065ba8321904ad4cb89aea3724e81a8dcb3a04acb3210906a1eccac11ceb4da00258c9813651ee3741f7a8dc63a047b07e0dc099cca8dca086582c1a8dc32a04afc3ea086012762aa010a0eb84850ad098fa10b0fed0bd0d324c842412602613232e3061edcf43b07b73d4ec136e061b97c32b07d0c84241f53210904da499c9a0ae41d94ca0133b00c9431072e594e411f52a933323133f3272203281f710af47b8d2fc08c26c5902ac33617f22323432501095085088ef90a8cf9a1fc16133571d25886812aa26901080ef0cf02a1d46012ad759621a047e0cc403b83f93f737f3b93fd3ec3fc42042500fb9820403fa61812f32b327900fed950403fb254106622d17922b385278343b61c6012612a6148d879c6f0ac8ad0acc31ea13127e2233731ec1322243878c8950854932b04894a80a2f01f417332a2281f72f900ec8fc8fd4fe4ff8de09d260c842412742ed2ad32b2a13291bb2ee1bd1e22752e10ef2a222600f8cdd8fccfdcff000c8414108db8ca4c9c6c02b86bc9d803ae3f23ab3f13f53fa3a03a12003724d0100dc634064cb0c2c11c4aa1e5886812f100dbcfd4ef0ea4fb4fb0fc079c6d0c80c84c8cda078031e21403e83f33e636e3a8)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x57dd8a8bd97e58818916f58857b168c031d8dc137e46237f0aa5a81eb06f79d36e0b90ba0bb063008764705b281a15d8bddccb086c11e22f73202cc739652a04210c8201085320806d9770ac12b49753219042d82c03b5d4e011a30ba08754380405f55fd5ff5e55f95ee5783640b13740e20a30a446a16d92c10af0ae395c02f061b9a84b63b06a16d8ec10084326040214c98156f27e0c05f35bf56b43136f52e56853e0b81c05f65ab5ef5be5f25ba57136d4310bb0793363653375603fc4fb579752961b06d97706c10b00aa0a40c2b4ca82bc2150ca012a6016e93a8aa53a0ce805ed5b9565432630b042c95b91fc2bca9405ef5b75e25a45e82bd5e75eb5e006f2e43660700714290b40725765771e00775672f61621a20795681e45661e6742931b055c41f01e405b15be5a25e6573577575016fd7b959d6f57916d17a168579402a1cd0158021d8d412bf0af36252e08643180572f71842b1242a41d8c42014f353c431c30b055b805615ae5e25aa57b5bf113b938c506d2092b0530016e97956e179d6d95816b57856a55e96f902ba33c0aa33d5664b60b60b72f052a4e6cb6421905e53856a0a44842ac932c41b053ad381ce590a810691052ac52c016e54f15d96e96a56f5694bd0025cc84108732080434f64e932e4e75294bcb64dc1b0419405a15ae5725b65a5526b63c41b054993910cb042c1b9dc43a0405ae56e5b55b15b95a156b5b05bb53457d33007e07f1eb2f753a4aa0aa07c009632004a8170aa2e346087dcb4a047e12e11181feea1d9241a87b43b053eb2d0c864153a07643280405b357a5ae5675ab5aa52607200742020454602661d0b52bbfb7102414b8631c40b06e4f106c107a0158969898e50b042c14f6015816915cdca50c681729430a041f190f042c10744f2073015f14e55fd4f16815bd68d5e11e01e10bd4b94bc3ea50b0c6c10664354b1b94c31b052b9288c641c30b054b9ca5042814e806b015dd6895a94dd5ed3f49c15e95f95cd690032d8dc15222f80fb971804025c84413ba3b9064edfb97a041906c0af11bc1bc021d91416c01d90c81cb9643905ca5906815d4854885ac0318c0c1121b96c31b043ac4ad4894fee4a8116c16e4fab65c31b044749652a047893b0f853b86d082bc2e2008752504ab10ac4a805753b652ea1d8e412b9a87b65b043b6a02010eda828043b6a12010eda85806a2d902814b7a8b654a06a16ccac1542630b047bc21d50a01527631a05d77192810ed752804056052c2bc008743404025d0c4137c1d2d87dd2cdca58c6813f03a40874208044850a58c2814a6014cd5814d94f94bd2e54fd3cd4dd4e949a61cc86412b43783770fb972804021d894116d27942c30eec3e09e89ed1943f138c9f118c3ea1ca010a872080402a1c90133e4356801cc80812b43b03b32a64a143cb93dc1b05ca4c428114de002a1d10170684c8ce805fc5cca849b09b7194c82411e2849532a050a09d805264e64f94220ed872804cf8021d094123a170430c643109047920a50c6813bc1e2013814852e12f948d4913854953d14a14b529c4a84acff4ef4eb04b04b45c9612900ba833043bc021cc8413a23c02e1cc410e80e3783a550ee0ef0ae00b763105c0076326050d84e45849941dd236136206800c931704030c8441220603bd0b0995088998cac33673ac1b53a63a73b832142627a00a8434049a8798ea4ee004b74ff4eb5244e14fb4b84fc47e1690e30ed42a42037f350c81ccfa8ed93a046ba93219048d24cb706c11e0a8fb93a051a46c83ea1d20126d309bc04f24b14784fe4b24f64e54f942c1630bd 0x597ee528157130372dd2010dcb75807b7f2de81742b61b05d0ed86c1754b63b04288210c42011a874dc53a057994c7182c15e3429531a056b006e46a06be6e34fb5a762022dcf186c14893375549006be6796e06646e167b0dc7328055a13d8ab6a3725e81a8dcb7a054be5cb186c1b74c63b04eb06a533e125cca8163a1d5c90a5cc681570731c60b06a3725281429310a042a10820101a959b5ad6e771d281569742c61b05d0f186c1a8b742a046b50d806ad6ba6b46ab6a966a6336b066d6b15ee53717e2ea3f66395a91a952f0098731053f89e2e5f18ec14ff0da8728045f43ee5c2011794ee4ef37c009720106e4f186c1b92c60b045f451eb56053e128431c60b07d90c42410dc4328054b006a06626a662863f67556923e4f01395fe2fa1ec4ea4f95285eb2ec1e63fa0075402055c0fea553182c14f85a13ef019eda8d8fd9f59fd8e98954852e95996b56fd7815ec5ed3a440a80b013da8dc73a05ccb186c10ea172269170019d99e99f19e18f1a819899f99fd8896e47fd3f92dd58d6a93997ad2e8031d84c1432761b047847814c2a2dd0e815220e6a9dc43a04ff5ccad86c10a9320804fe4372dce01b97c64b06dd3186c1329741a04067167c66d67e66436a6746786316756605f75fd56d16d3f30ff3f41614b64b70615b23632a643c36470f8cfd44bc4c098028828c2902957ccc88f5e15e00a1330479a8b943a0440bd0dc3208041e01e4dac030c84c107a36b37407b07613407912912f07c1fd019ad9819c19d0cfd3dc6439157d82989a74b93b057d0eb493fa36a0ed754804b8c8ad137a0a7532804d8405ef66c6703fc377378019ad9bcd847432650b04d917c109d9468174dc63a043b5d0a01019c18fd99988d99d8d99a82e42acc0b00cfe863fb329650a051cc063063d6216650f3329640a042bad93042c15b4019ad9858c59957f99898e97902d0c9559949d906810b9124b65c40b05d7718e81a8b653a043d4fcc21d4ca01016f98ed8fcc9d906810a12fe019858d18d8cbd6f17d98e98e58f58a54c84c90849ad380ee0498ee44a593323bb333b96c21b06e5b106c156433a5675a953c56507e732960b0422f22b82744cf94aec063d6255b83b44784773684a03a033a5ba33c0cdccea8063163463c63e5b75f16356246383b347747612226e37a52d12d54ed4e8c436747f37f3390d6c16b4df0df51896e423a937227b33b4a83ab2a95a6561018ed6d988cec91d4dccdd0e80dd52a14c4dfc06295ef6335b55178578833792e10b9018b98e58858a18ed8c97b96d123b23a04cec03f96e94a84a835e05e11aa00c730304ddc6b0afc2dc6cc2c94e4062c62f6376395ec6306336385b25ff40ec0df8480ed03fceb91c91c43f03f49a4dd54a04a16ac518cc880782ff729320a04e0cdd9580e94ddd4f96810f14cd4ec4852bd2c84884991e4a8d2889d4e8c38cdb8dbd3b4dee54b706c14a252a379018a589d8b57a58c18b18d17f18d8d3ad37b3ab0f90fa2663725a80fc729630a058f08428132d0c1cca2fa2e346c5b34b20b1849632a056889c96a080188d7e18b16ad7958a43e0c941e41ba4cb146c153737052c4350c70f987ed93a04be04bd5e0062262d6206295e26265f55a82be0f53a44680f23a54fe0fe3a706c294c95dcdf0a9dca5082812a93b32ab32b3623790b9364007520204ae006225a533d07906b0a873280406285f0) (cond (Nat.blt j 6) 0x48550c28143606bb64c32b0480018257ed7f87a07f67fd060849ccaad3e8fd15f1980021d51812321c01d95001539674cb65439057b421508601a8b652a057b57d9d6590a8106301ff9f99fbdfddfd9fe9ecdde5f8803194c416223f42a3003210305ca5ccf2d8c424157263527e1a6087541805df9da077a142936b2a242b36e5e7087421804a957bed974cac170ab9d7718a81541630b05c9021d042013ee01fc1ef1da14e15258c6816e901fc9ee9ef5fa9fb9e9dfaded9db55a55aa5cc8424100fb974043edcca012724b697dc63a056946badf718e814b5a8ed97a056896ac3b6dd601750c0d5a05ac6f1329641a04ca5946817331f622c2791a572d1ee6ae67e1f71a6754b93b0468c5cc07bc7ba7b87bf76277c7e05f57206fc6f95f96ba7226666fd33f0ec3b2652bee4f182c166e7194e8167a6aa2c9a14f4aa97fd881c86582c10a8721805ca09cc281d84680ec25d318ec1009753105be2a3b25e816a06fc0fea85805ad1bf47914864c2c11ec0875218053cdd770ca8116701ec1ea9eb9ecddadcd9dc1ed1e8dbb5bd1ab8d4a3399c01f9bd43d17a4e99bd9bc18ec38c4f44981b82a5cca010f839bb5b8c36a086010ea8218049097421804371086015a5a8ec94a06a371d28100c942705d318ca81921c60b05bb5bcdbbdbc407a377f72b7a97657607787a86e90736ea0e96e26a3321960b051dee7190e8166313006100c743105adae5f182c16e1421760b050865c2c1421c60b04a638b9dc42a05d0f182c16346e9219430a0407a773377a7a173a77e77477677873573772077d6762760dc8728049a98917ed6c8ed93884a5af56d1ae5ad96d83fd9816dd88d6f1a9d6f43ec1996c57913fd7814857bd7c9e5a1d318ec1518caa3ee528166e3c371d02010dc742804b5bab97c61b043a81e20a5cc681849753a054c9d86c11610a5c6c153d84dc73a0613724e810b95e2411843a0076d72d7707286696295f86ef5e40b626753d06e63866a66c85dc73a057f4076976e72b76f6f172873e6320f8009743504885b98f896c124ef2b45b25e116d5f06b33b45bd4e20ea6394e30eb5e266b4b901d9ddb1ca5db5bbdc99cf17cd8c0031d0d410ec083d56b9016b5b63241ff6e43e02b25b05bf5ee6b13b25bb4e00e86374e10e95e06694b701d9dda97c96b0025d08810bc0b70af6e801ce1c81da02d57f42dc99007647607217707672e757d097432805bb11fc3c17d9acd7c19bd6a57f17f40250c8015fa435261759432a042ec2a1d4a010a93108061d7192c16543109057f0073c73673a6f773f6e26230e263a5750e35675fd0dc7438053b4d160a5d06810e74bda8fb97a052f84f09fe1f190e8101bddcedca9d07182c100c74130496684281a701cd1cb9cc9d85cc1ce1ca9c9dbd1ae9cdc2d95c41919c4adc894dc55bd35fb0ba678518c8031d80c162f22f5be6a2450802e89e94f89e57d10cad82c123a0ba5bb4e41730edb438047caa3710e811a2b94c61b047a8036dd0412bd1ed421329410a07b5fd92c113aa85b62b05d06d82c1541760b04ee82e0ca5506810b5b95c64b055b6a2e54e8113d532960b047b03b5d7710e8101bf5cc1c85c9dbfdc95c99aa5b81bd9af9b8d980a999c82955815987d0d814fad8b186c15e90a866600cb60305985ab41d458904a6732c60b05ccad82c14a20a2b9dc73a042aae5f196c11bb1bc3f0329751a04d12c570b75c61b059f44d153724e81a8b753a06a2dd528100c753505509d86c1b9dc75a043b550a01edfb95a0406f26f66b26ee6f562f27566267b52f00cb653046b18c58c94b18d54a941ae1af1b0639122a84b62b046c44819c84a445aa5a87c6e980b9732804032e5d4101badba5bc5bbdab5bc18b58b94a14ad6d18c650ad86c1 0x1064e41935061a8186c72806190183a060edca818b156c56e7be0a7421805d81d85d89d8dcc818e45b41c2a548601720b95c32b049a7b954a040842930b0418a4726733001932063f819377b7060f41833075420805fa14c1ef145d082814eb0a8510804700192b0639c18fa062b41933064b8192a060fc18616fd736737738739728060b418a656156306090c72b549621a04183d001923064c819290639418f8062ac192c064a018e0063901931060f4183f6fb7347357367377266250629018b74b7876930b054f95813f94fddc5dc0ff1c88183b849621a06165886810a84108043b614601741c30b0505d882813ffb1882411018230a854180614a4c2c11f3119cd8c80064996a01e1edd94b0c2c1417520a040063d418f1062c17c018fa0648c187d062dc18fb063a818fe0649018b6062c818f32fc0a22fa5f74f1532060bc49c5fcfcc9b8198fa858018c188018840416e2987610905891de5f95f0629c1874876dc3b04bbe1658ca81061cdee3fb18c2412ca7603ea6ecc74210904187285dc74a04484432206e008753107194c424110077e853961b0509d4c681875dc3b05fb19887d403e65ff0b66a80178418eb061b818ef062ec18a10638818f4062a018ec0dc852804186649acddadeddae801d9080100c764705cccff9dc885d0c28100654230487e57747e9854dc3b04533e7f600c74030614f102c10621c6861d710ec10018b1063941864063a83b9f99dc9d94294ef1df549d0c68177b17e016d418e3062fc18e8061f018e00618876a876056a697a31950c241217530a0594f102c133576da85dc4b041fcbc40061f418e2061c018b5062c4183d062e81877062ec18aa062f818e4061d96c018e32bc0622ba120217650a05a89ce83956d92c13c4ea401d88081cb962090401d884810ea8728048a4eb84e98d1fc5191ab4d940314c0c17ea721930b0418300ed97280696e5ca81876943b061db10ec10eda528040250c0c17be216430a05ec61db712c139d67b00764220616590a810a5fec643905bcc28e1d2582c1114caa3b19681533654c30b04501e8de9e152582c1521740b0429085d502810a975280765d50e41019cde95a8a977192816740a542180612594a816686796787756ad67c77e00187106288183d06290187b7fd061a8187a061f81866060dded89f31cc842410e87ae5f83305e80eda81804cc8ccccd2a2e5d281a8b975a04a6697a96a27f2b96ed3b05e99a8818244ac3f16a34ae2057eb2a266a07d0a5547632a04ca25d30cac16710a4edfc97a04ca8cc08942f8284290295ea02991cc0061d4186a06185dd9f941d086590281096421804f203c00061c8183e061dc1867060e9dcdeedbe01c419c1e0c981dc2e99b00061dc18687f0060a8186e060f4186656a464a8b932a05e85eac02a1d9412be7e419fe928918cbed19932e12c03190c41ba8643905de83a90870c2c10864218041dc1a9ed00060fc18230619c186a061b1fa41832060d81cc1d052bf76b2b50098643049086432805fc9ec5fa81d0cad7d5486a2e50a8101f94183b060c8825ea8aa8b921a0407fc060f4186a060b0186006191ff418617e3060e418304684694ae46646733d0fe87280438c2841d9dd085ae2f900eda8205df49439c432109050d6db710e8176f2b5321c40b06d8f102c17a2219630a05e8c0060d41860060cdeec18387f5060e41828060f1fc94d50bd4a1db56dd6e01c19e8c95cc4cc4ca01f88e01f58c1f9ded0bf5ec55adba128401d0848123600183e0609818607b9060881836060e9fcc1837060bddad6d59e03faa0a010fea848041f8da1dccb2a72aa2ad4c84241c5321090402d50dc1b6dc53a058f2d9314ec1a87b54b07fb7142417a67a3b63c50b05c6210018337fb060ac182f7f7521060d1fa0182c06090acea2d0ca8100cb43105ce96a19ad0990a071ee2e1b65dc4b05eb32d94c241076542805ac10f50854c2c1b65c32b0542b800182b7f3060b418270608dfbdf8018247fc2762792b15a26665a306bba8753904622fba8543905ebf2d90c241))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x4197066c4693e91c0068ac19a6067f01a230689c19ef067cdf91d7a21ae0098541050bea16e52c15a1b643219051972e50ca410c19241651f80639599de8179d2dcbdcf914e590a81001a25067b419fe0668019fd068841a27066e819e977c064b4192e00edc4504192b00c641304192d064b819a4151b9da81d9042014b4fed410904193806cb63d41b053800065e819ee067e019b4067ec19f7068801928064a8fe41927732c41b04192546f5be6a13f64e7060a09061dddec82ca4700019fd6eb066bc19e1067b819ff0679419a9066c819f6067d419f9067f9dd06800150c88142a667062c17c50841868b6dc94a050e0946909643280519418f752f5ba67d46b0648819230609003250cc106492a310ca81653c41b061d650ec17730753108060a58c6814660019eb067bc19f4066a019ec4791a2427063c418fc065d25d7712c14791390019f3067c819a6067882b82bc2c01c97c5ea17081b4ffc1c0fd80067c019e16be067a019a2067c4197e065ac19a5067a419b8067b02872e5952417a67ad72d06494fd9d985c9ea135af6725b97f9a8dc95a0418a06e176300c654305a90032551c10075420041864060b83721ce016ab3e2141829832941b0418ec6a6063b818f1064cc18e6127839642a04215082016610019616b4065ec19bf6b7159ad0dc18ee651c40b061d7106c1327510a040064f41977066ec1dcc9d50281071654c10b04c9d04281064a61d3706c10019bd066b9aac19bf06694193877606e6a4063cdcd1c915f91bdcd8816a5a124f9818351f0663064f8184dc0192100b6545059c11b1ee4efcd891dcda4ef8eecef40065bc19bb066f01970066f419ac064d819a3066cc19b7063c4f89a881e01e41e81f1cc96ec1f553718e81008543506e5b552c13d9e9dc54f10c9486c129aa866fe578469730a8b972a0458d5eaa2e5ce81371060b47a32d948641064d58367063e19a19ddec5a98ce90e594a810019a1066cda80192d066a819ae7697706f000c7633055c58d018630c01d90c01060b1bccea018326a16a20019a7066ac19b0064a99f419b10659019a80dc654805a859899c5ea9a819c81827060c19bdbc4ca90dd94a81437520a061db706c1638063d40066a81972066999e019250668819ab7617686e872112d198f8556a7b47a667d061d9eadb95db19f002e595410765108059e72e54424137f061c9d9c18a87e9060a0006698196e065dc1961066a01921064edcf40190c881639a9dc64a042a50ca01b64c63b059a418b86f96e90639d0d1bed0d4192012f5663a81241e13aa3a0129063e4cac0064f019a1066881974065a419a3065e4197d064d8197a0659418fc79f0600610620fd983805bdc18b45a05e6ba3210905691b7fe66673673573e73476012ea1d82416e5062e10c1bdd0c87944ac4846c47c06d46d803b65d010628c18e73aa3e042d33906384e881862060c8ce8eacce1accca00065f01964065e01974065e8192a065f81931065d41960065f59a818f773373b73d009865305cc5cc1bc94ed51f846c73b3731ab66c062d692e5ce81a5b973a04021d80c1876c10b040290c9810eda5380402194181062f8e8465f777e85a420a04182666600421010476adc654109041d950e01426063bc183c001971065ac1967065c018ea17f726321610b059c81bdc91c8c6854973b05d9cc9d506817ff5aa1f17f2859643a057fc18200e70a5432804006594196106391c81ca1ca8183b6b200a854405cb818e7060d1fb9a8c182d00193a064881963064fc18e2065a1bf9c99ca1bf5bf2a7718e817e57be5737e27bf7ed7fb060ad8e5fe5dc1fe9fb1fadcb018380018f90659c1938064f4193e063e818e0064a4192d06584196600fed970661f71ac1edfd98a043f6616010fd98480558003fb25c15a5634061b02f9e4ff46b06198186e060f1ca9d8c18b30e3060f5d9018e656e4b3b64d32b05cadd91394f7e01c276836357113e001936063c81925062e0193e 0x106c80032980c1001b2b06bebfb658241001b3606bdffb258241001b34068d0006cf3fae58241001afe06bcffb618241001b2900c860304006ce0026180c1001b273fb001b37fc9760904006cd4025d80c1001b351b6001b3406ccf261d8241001b321b9001b2806b90bec006ca81af6db9650904006ca01b24063b4006c901ae057c001b2606c8818bf001b2206af81ab0001abc22c001b2306bbf6e58c241001b2106bf418f0001ab906f01fc41b4006adffb548241001b21987520904006bdc1ab3069a0006acbfb584241001af706bcdffc006bac1a7c001aae0f9001aadfed310904006aabfb0c4241001aeccb9310904006bce61cc4241001ae12f6001a6afc32109040069a1ad000699c5b8006999ae8006995bbc0069909a400698cbe00069881a23001a61067cc006980ab00068fc19a9001a3e27f001a3d7432109040068ec1975001a3a068f80068e4b8c006af41a7806afc1ab5069fc1a7206ad81ab906a9419f12419be060d1585bfc192057e52b068f818244958d5bd5c04a15913c41a2b642c50b07f1908641066eca9fb5ff1ac10698818e0068b81a347f057056a57339dc4b06088006ae41a7406a841ab2069b81a3406ac41ab506ae9e9c1abb06aa9bfc2841d419ed21eadac018bfb96ed5b041d94c2017f8062f3fb54c2417f6062e819e54a65a7068dc1a2d7e1466068d02a5d0a01063e25d354ec17fb1fb566574067aed8f146c1001ab206a8c1ab406aa81a7a06ab81a6706aac18af62a6f807a06e532060a48d4d564565672268234561067de5f719281068bc4d41a2e2559d58418267f9a8b954a044081a20068841823068901a26068dc1a27068a01a29001aa0068a81a6406aa01a7706aad9b12d40210c9014ac06895ff5bec19f8066cc0069d41aa506aa419ae56e004320204306881f8959419a4542610b05ebc0069ec1a3f06a8d4a81a31068c94c81a225fd538001a6d068f81aa2069e81a25068c1ae2d970c2c127d429650a054cd5a0006aa01aa7068d00372a0017ec062bc18a15b17287fa065c5cfc19277f97e00dc87480418e60639d24ba5a308077112125946814321770042102040068d41a79067ec1aa100c6515046067a56821d7706c17aa064d421aa500068c81a76068901a25651c30b058c909d442811f93be0019f5068bc1a73069f1efc031840c13451a506885aa21db0c6c1a85c32b0509d842816fc3b962c1f4001a3d069c41a2a069b9ddc01d4c90125f8c192b3b71f246462a067a019fc0019ee068a01a6c7b86f60628002a14d41060f8021d4cc10085322051bc0214c901007532205fa5bd1199fac1ed78419f61019b87bd653c10b050f509d4c2813af0019e60699c1a337b0065c21cf706c14361019e10a42108054e292e54a817ac005c8182a16f3aa427310a040068b41a3d069841a6606781ccc1a67067e81a3e7275e9005432307150c8641f543219042b02d5e9fb73d52c110183e7fe7247330638c18a30dee9ea0183d6e47a4725987521904ef02d02d42d9bb419aa001a303fb3e50ac0ad001a2d068fc1a36068981a3a72c067cc1a37066e41a6006889fa85bdbc71d0c8641062e4372f0618dcb9df90d50cb146c177c7a31f94ee065cc0068ec1a23068dc1a33068f01a3d066d819ff067c01a347e7062dc2b9ec818bd77e7a24ed7b40a65ff065fc18b30678019bc77c066f8031944c101c9c1a31068d419ee068c819eb0ea06b74f08543080454a900dc64404037251014a50f102c1001a34722068d419e2066bc19fc068c019e9068b402150d017ec0e47aa1b6064c045f36b6060f5d6150e8106395e9dba401d50c010fd6e4774062b41a1bc90a519c1b01870064d01a819366ab065ec0068c019eb068b1bf819f4068c819f8066ac384884192d7e906592ea1d86417764bf3ab7a84320a9743804025d50417018eb0b12fd09b80182a4e83b342f3ba42e42c0019fd) (cond (Nat.blt j 10) 0x40078a4372e9201001deb00da945040077ac032a51c1001dea00ba945040077d43b6e1201001df20ecb848040076c8372a1201001db60dc984804023500a9842040077ddcb00076ac3729d201001daf0dc9748040076a4de00077ec0261d1c1001df90098745040077dc0261d0c1001ded076a41d26001db700db64304007788032d91c1001de00659c0076d01da3fed9649040076fc1a7d001dbe070880077a15f80076e13e80076dc031d90c1001de6009764304007798182f001de507793261d9241001de3061940076e41d7506db40076a83b6d5201001d690dca548040075b437255201001d670dc85480401ea0a9854804007594371d5201001d68fed6549040076b41da93e3001a7e0076546040069f001d95081001da5063f40075d83b6e8e01001da00dcba38040074e403724d81001d7d00cb93704007580032a4dc1001d2d06eb40074c837260e01006c402a60d81006bc02a60c81001d2c0dc973804007498ebc0075e00261cdc1001d760098735040075d00261ccc1001d6a074981ca6001d3400db633040074fdfb80074f81ca3001d2500ca633040074c01cfffed9639040074ec1cfcfec9639040074e41a3b001d3806f900075801d2cfdb9639040074f81a74001d3f0098633040074b9ce40074b4eb80074f4025d8cc1001d3d7ea001d3c074ef261d8e41001d31073b41b3d001cecfeda5390400738437294e01001ce8fed95390400738c37254e01005882a614e01001cbd0dc7538040074b3261d4e41001cbefed65390400748c1cff063f80067d001d94c81001cfd072e41c2d001cee5e8001cf90dcb438040072d7fb690e41001caa0dca438040072b837250e01001ca80dc843804012b0a98438040072996c40073dbe61d0e41001ca8fed6439040072951880073b01ce8776001cf09875439040066ecdf80071e0372a0a01001c7c0dc98280400fb00a9822040072f4372dca01001c700dca728040071d03725ca01001c6e53d001ce00098727040072d81c7206bb8007280036d88c1001cab00cb623040071c4032988c1001c7c071affb658a41001ca706ba00072c41a2f001ca100c7623040072c0025d88c1001cb0774001c390dca528040070f437254a01001c373b8002ec2a614a01001c360dc7528040065c801d94881001c6d0edb428040070d7fb690a41001c300dc9428040070a837210a01001c6f0b984280400ab0a98428040070993dc0071c41c6dcb96429040065851980071ac1c270628400708c3724ca01001c640b983280400a00a9832804006fed6900064e0183f001c6a987432904006fdc0371c501001c3e06fe81a75001c35069dc006fe81bf8feda61904006fe8032984c1001c2506fd3fb658641001c3006be40070e002e58541001bf8cba961904007094032184c1001c3400986130400708c031d85c1001c215ad001c310097613040070c48840070c01c2fc987619040070941be1065b4006f83fb594641001c250708418fb001c2106ef41b30001bb70dc741804006eebfb590641001bff06fec18bf001bfb06edc1baa001bb30dc931804006ebc371cc601001bb2fed631904006ebffb18c641001bf506fc4196c001bf9987431904006fbc1bab063c4006f803b6c8601001ba10dc821804006f982e6086010000000fc10a9821804006e87fb588641001be606f881928001bea987421904006d881b7c73b001b6106effb70c8641001b3f727001b3e6bf001b3d06ee818f5001b3c7a5001b3bc98321904006ce729cc8641001b37d97321904006cd725cc8641001b33007321304006cc41860001b30ed6321904006cbbf18c8641001b2cec6321904006ca81ba076c001b2906eaae58c8641001b2706eba1d8c8641001b257e4001b240659c006c8c018c8441001b21061fc006c83d94c8641001afe063a0006bf4014c84c1001afb7ff001afa06184006be4588006be29d0c8641001af6061e0006bd5ad8006bd3990c8641001af2060a8006bc44d0006bc2150c8641001aee754321904006bb1bd4006bac010c8541001ae90649c006ca01b22feda90904006d901b2006a90006ced0fc006c801afefeda609040 0x4292b065b800a2b4286d00292d0a4a41f2100292c0a4a0283600292f976c10b0400a496e47042c100292d876a90b0400a290c86982c1002928875960b0400a49a1ce582c100287e065d400a1f4c86182c100287b0a0e800a1e81ebe00287907ad000a1e1ec000a1dcc85502c10028afedfcb8a0400a2b5edc00a2afb3f662810028aaedfc98a0400a296eb7262810028a6067fc00a39c1a2b0028f00a39a6372de8100287fbadc97a0400a1f6e3725e8100287b0688c00a3a4287a98dc97a0400a38828aeb9da86a0400a1e7b7f256810028ada8edb5a0400a1ec28b7a9dcb5a0400a1c2eb72568100286eb8dc95a0400a1b1bb400a1ac1f2d00286a0789800a19eeb71d6810028650a1f419b6002864b8dc75a0400a18aa371d68100286098dc75a0400a1d81df600286ba9b875a0400a0f6eb72528100283ba7dc94a0400a0e41f2f00283885dc94a0400a0d2eb71d281002832b8dc74a0400a0c018ed00282f98dc74a0400a0b69771d28100282b7a1002862079dc00a0d1bd800a1c2e719528100286ba5b984a0400a1d41ef600286aa5dcb3a0400a08eeb724e81002821070d000a0829f724e81001ffe07acc007ff6d7724e81001ffba5dc93a04007fe657724e81001ff785dc93a04007fd5d7724e81001ff3a4dc93a04007fc5d3724e81001fef064e4007faa17720e81001fea0a0881932001fe907fd2a771ce81001fe7066bc007f9a6371ce81001fe4b5dc73a04007f8a9771ce81001fe0062e8007efe9371ce81001fbd062d0007ef15371ce81001fe5a9d973a04007f8ea761ce81001fee073b4007fb41eec001ff9a5b983a04007fde92e60e81002821079e400a0821e5d0e81001ffe079e4007ff41ebd001fe307cec007fbe96e60a81001feda4b982a04007fdc1dfd001ff607bcc007fd41f23001ff407ad4007381998007db0caa58681001f6a32a951a04007da018e7001fed879651a04007d941822001f64065b4007d8dffc007fa01dea001fe706fc8007d80ca1d4681001f3e328741a04007cf0ca150681001cad065bc007ce41cac072bc007ce0197c001f37671001fbc879610a04007eedda084281001ca56f7001f6a00fecb704007da41bfa001fac00edca704007df003b6e901001f7a00edba204007ce40372e801001f60668001f3f06ea8007cf59ac007cf01ba9001f7f00fcb9504007d8003b6a541001f6e00edb8404007cbd3f4007dac3b6ea201001f680ecba8804007dcc372ea201001f2800dc98004007db43fae620100ea403aa6101001f3f00edb7604007cf403b6dd01001f3b00edb7204007bf803729c01001f370edba7804007d84372e9e01001ef800dc97004007cb8036e5cc1001f3c00cb97704007ce8186a001f3900cb97304007be8036a5cc1001efa00ca97704007be402ea5cc1001f240edb87804007b8c1a6c001f3700d987304007cd403661c41001f3300c987504007cc403261c41001f2f00a987104007c9403b71941001ef000ed96504007bec03f25941001ee107aeffb6a5a41001ef100ec86504007adffb6a1a41001efb00ba86204007acffb69da41001efc07ac7fb65da41001efa07abbfb25da41001ef807bc3f2e5da41001ef607ad36ea5da41001ef407acb2ea5da41001ef407a9ffb61da41001ef207a93fb21da41001ef0fcb876904007bbbfaa1da41001eecdba876904007bab2ea1da41001ee800a876304007b9802a1d841001ee407b8ffa61da41001ee207b87f261da41001eb700edc5504007a9c3b6e9601001eb10dcba58040079a803725581001e7e00db955040079f0036e54c1001eaa00cb95704007aa0032e54c1001e690798ffb6a5641001e6700da9530400799c032a55c1001e6500ca9530400799002ea55c1001e6200ba9550400798002ea54c1001e6b0edb858040079a03b2e1601001e280dca858040078b037261601001e6d00b98520402a900a98560402a700a9852040078f5aa00079a1df80078883725d601001dfc0dc8758040079b40261d5c1001e6b0098755040079a40261d4c1001e3f077ec1c78001e2900db653040078d1da00078a01df7fed9659040078cc032595c1001e31071d80078a8032194c1001e394e1001b2800c76500400788c03b6d081001de200dca42040077fc3b6e9201)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1063d418e9061d5595074c432a058a42d4193363c1418ac0aa8c3710420100c641704206089ca56901cf31b21b11b31630aa8c1cfa5300a5b14941dbd06bbc4841d4293407f917cc1a6f07eb41fb10a2060a018a800187c0a0e81c0dd83a04a86073e54bc296b524076f01aee1a71b60740a4ccb07f8dbf9cd01fac062e42841fad0a1901faf7a7062c018bc060b01d21062fc0375063c018e406f06aac01d084c1369742c31b05cf81c6c6fe7250a5a0394283c0075422045081db806ba8292f0c006a982a75061d8052900eca80041941fa5077bc1deb0a7b828200a0f41825062a40005421305ce1498d89be0db58d41db206b901ac292aa85dc3b041fb907e881dec07ed818af0a7ac28730a0e818ad062981d350608818b5014b81af606506a84dac29ff007432004186106be8021d504156d075a801d9098162c06aa81f2d5f83c1ebb0789c1cf30a4941fb523a103c82e9791fcdbe81cc29f72a8077919530c6c10a1dc215042010a2901d760029f90f9201c0a94be71950c64107eb89067fc40a1d01de0a8b542a0429f2b54dc3b05bd00064860a54c6810799818240f16f20a95428041fa101f8db996e990f146c107e883a01d0c42010a8f58c7142c10a1ac18fb002a3206ae01d7d0b000cb541041e5bad50b0c6c1679002aa50a9ffb6bf26c1002a7f0a9f7b6bf1ac1002aac0a9efb67f1ac1002ae00aab36e7f1ac1002aa20a9dfb63f1ac1002abbeb8fc6b0400ab82a1fb1ac1002a7aba9dc6b0400aae82aa20a0c400aae42a740a7b400aaeae1f71ac1002ab807ff400aadc2ab6065cc00aab42a690a4bc00a9a3b6bd96c1002a66ed9f65b0400a993b63d96c1002a62ed7f65b0400a9a6ea7716c1002aa50a9c428af002a66ba9d65b0400a992ea7196c1002a7c06df400aa9261f196c1002a3fa97b65b0400a9e02a340a3f400a8cfb6bd92c1002a78b96ed4b0400a8e2ea7712c1002a740a9802975002a77976dc4b0400a9dc19e3002a380699400a9bc2a3b062f000a8c2ea7192c1002a6806fc800a9c261f192c1002a6506cf000a9a02a6407fe000a8a41dee002a6b0a3f400a98829fe0a69c00a7f3b27d8ec1002a3ecb9f63b0400a7e7b57d8ec1002a3e0a8a829b6002a630658c00a8a01fa4002a2707bd000a88829e40029fbba9d63b0400a8dc2a23b96d43b0400a7deea718ec1002a2f06e8800a7cc296e002a36987c63b0400a8ac28f30029efa95c63b0400a886d9718ec1002a260a2ec00a7f818ac002a2d987c53b0400a8982a220a0b800a7e819f3002a29987c43b0400a88829fe0a4c400a78aa5b10ec10029e1a95b63b0400a8881f22002a2107dc000a8842a20065a000a7e829e607be800a6eeea758ac10029bfb64d52b0400a7d429e107f8c00a6daea718ac10029f7987c62b0400a6c6a5718ac10029f3987c32b0400a7b029e80788400a78019e40029aca96b32b0400a7b4287e0029ec0a1b000a7b029eb077e800a7a81ef50029e907bf000a78c29af0a3b000a7a0183c0029a906fc800a6a01c270029a7b62dc1b0400a4f10cb706c10029bb0a69ee5b506c1002938632c71b0400a5e6ea7186c10029ba987c61b0400a6bc2876002973a95c61b0400a6b01b230029ab0a08400a4b6ccb186c100292ba32c61b0400a4a41ff7002928832c61b0400a4981b24002925632c61b0400a48c286c0029220a0c800a688297e079bc00a5f6e4b146c10028fe07b8c00a5f8297a06d9000a68e1db106c10028fa7a20028f90a2a000a5e429750709800a5b41c2700296c0a49400a3d41d220028f4073ac00a3cc1eb70028f2432c31b0400a5c4296d06cd800a3bd8cb086c10028ed07eac00a3b10cad86c10028ea432a91b0400a3a14ca986c100296c875961b0400a5aa1d2586c1002968873961b0400a59828220028bf0a19c00a2f81ebd0028bd07f9800a2f01ee90029620a5861da4c6c10028b9532861b0400a2dd0ca186c10028b5432851b0400a2cc19bd0028b206acc00a2c41df90028b007b8c00a2bddf80 0x1064b2e53b0ec10028a50bb06ce0907bc802387ee169062808f8af87908803b650e010a2cc90c80629ce902928a7b942a041eed0ab90ae006bd063c869018f10ac898cb102c1732c40b041ee206bf01df10a5d82d4fe8acc1a26532640b041e6a0a9f949cc428106c841cad0688c7dc03fa06ab01dee0a9f10ecafc6b42834005802b650a8d09e01e2b07bc9fb829f117e061fcfe4034293d13f13b0700c187621bed8d40321504100293b6ad13d0a3c428bc32dc10a048a03b64ca011f80a08827bd065e0b701f7c0029e00a7c64f718681102b0296b0a5f819fb0a5e47a45ddbac02272aa7bd22d1b36ad008632604296a0c19740a6f429eea8dc62a0419f80a5a00135007610204607dd406fc6380a4c44cc4bc18eb7a200dc61404196f00c7103041f723fb00c651105ee8185108009f8c1f3726e3fe1bf00292c061da615086416f612d1a107a3fc40183b7f9097e0297f0a3b429e00a9a42a7c0a2e428e2060f40061d1fe4186b101ae42647ba16a069dc1b310a8530804283a537420a041aab07ff45d802af73607a0054202042837115c01c7307fed8752960b048f01b1ed45985954dd90a81069c42a61006e819e60858cef819f36630a1ec1db2077c028f2067d429f9019edec82ae023b23c853c41b041ea9076c0258c82010a8f429ff532c10b0406773428fe6705600a2d019ba0a0802a690a490287f0a95328042a201eb07f99fac97b300c3103045c8258c42013bf06ad5ee01ea306db01ba1fb192810c1c670a0d81abd2fa7aa066f654f106c100ef1bc149d0c28125d658ca81078988b5d077ede984dc06672300a2cc1eff0a9610804fc41a4f9469c1f380aaadaa04dc28301340076436041c6006be81e640a0c000a3c9d8401d50c8106ff06a5ec41ff36a566716705431080429f31307a6736062d04f86e09a01c3d065527610a042aa606206bd80276061c428e80a7a03432760b0428f307fbc1a3b0a7c01ac2af507fc458c8a1e8c00a2881826060a4ca41a8287a00a543405ff4294c8201003ad4ac3a1913f6640a8941a390a9dd87be7ab5868dbc530a78828b70a38c29e31801d8c801075bd406a882af006c901d77073881eb10a0943b65d20106837f975dc3b065f719681064c81931061fc1930014984e910a8801ffc0a9c81a34117b819ee0a2f428e807ab41aa71b00a8c83061f828ea0a1f5fd9fe41eac0a2d829ba0a0fe0e594a81067bc2827006d098c2a650a2d1fdc192f064b01d71002fc01950d410609c6064bc0290c901064067f430a38c1aa21ab0a2b828af0a8b419b77f4061e429fc064b0021d4dc1001fb306352511eee5cb706c11418760a38800b90a0a428aa0a2fc1fb1071c83b65d6011ac061d028e00a432080551cc8281067d9ed0016f2fb1a47fe0a9bc28bf0a743280428242e0068d42a65549632a0469828bb061bc00e32dd802a58ca011e8004a1e981ebc07cd419760a39805fb6234f306181d9dbdc1df01ec0a1bc032cc4c11ef07ae87c05e0258842012c2a670a6a47f852f324296f219dc2a3d102a660a9881ab6078dc1e2f0a8520804287d0a3881bfb0a3c149d042810778400a1b829610a7a829fd1780a1b029fa002e802a5954162a0a96308044dc05260a98001950cc10a2cc1959bc2a3e0a8e81aae0789c1fe40a2edd4b0c6c10a3a01bf3076e99bc2935005cdcec781cb1bac18340a30a4175069b0297e078a4920df828ff07ea690acc6c1733071f94fe96e5d28100a542604294842010a7c429f20a4d82a2f070e01df00a975480419aa975c31b0418ba005981f02aac0a68418ed0749428fa0c4b01fb65fe0ad06acc60a1b428a207dd044e614016507b0aa842a34071dc29a0063b01d240a3e692e5ca8112a07ed17f02ac1ab110286b0a2801f72547210a0538e5cb0c6c1013dc1ee6754c32b0429e60a1f059c03a407a237238067bc19af0fd982804e90de8193d5ef5e85e0) (cond (Nat.blt j 14) 0x5ff81824061cc187b5ac767065b42bb80ac8c1a6f2eda54b62b0428f50abe028670eda548042a2246a749610a04ba4ff4c9c19b80adac1ff44e94b586c1069b0c8002a149812a0749310a042a2e1bf4c1de51fe4ad0168dfd1ff4186c061d19adaf5d8019665695a1061501d2e073bc2af307df42b7c102b6907ae42b671792e50a7f420abf02a750ae8829314a117f326077b01cf706fe09e80061ac186c061cdcfc2a72a42b61b042a701764a2175324278073d400658c196d07c5665a073d769061a4187c5a20ad9c293300a8524045a02a2906ae418b00c19ad00752130429f80a3a41de73740acc51f0c841cf22751721790a00698c2b30076ac2ba2019959b429e556357b57d06198186e060941c2300c97570489a5d758ec107fa03063ce1cf186c10778c1e7f1752fd068fd1ec2a6a0a9a4053f06188186a062a02a5cc60100c973704bdc2068f02a6714182901ccc183f171a4b932a041a3b076f89c0021c84814af063f4be87b91f40060f01936241bab0778c1a3bf653109041db31ec97dc53a0405726aa0c6432805ea94d55b55a5cb1ce18dc1838064c9e9c1d2f0afe829ad0074322040321d1c100c974704c0ade81ce00ac9e10b186c1973c61b0461c1bf0975d64b042b2a0abec1b2f0adb41db9f6542190550b182c11e187dc54a040060b818367220702650720acac4ec00a3dc4b41baa07b0778c1de21f307790053d5295636a6060d0183f2ea33a3300698ddd48865d3186c197c654a0418fe0a6dc2a68079063d41fa91f0079981ea497dc43a04b8d2c82aac06bd48901aaf2028ab941c60b044d4cd4292a0abc82b2643d013853892e06dc6cc6c84fc1aec06cb01b2b00ed98204dcc03fa610106ba44f01efd1b40620a0cd7063acc6f76f0075c03b65ce0106bc1bc429294ab061805060e0c94cc82aa700a8322041a3a0a6a80294c981066d8fccbf84bc28fa063d81aa80abfc29af9854109042aff0700a8ac18630abaccb8cc428a3401aa00129c183c063dc282e1af1ac2f02e327e061bc183d0659c7b47b8cd8512e975dc2b043a02936082a2007ba029a63f006a8828fa0aa881b2f069f028bd006b41ab400654370401e91a7063b828e50a6a4287e0829a30bd0be0029f6062dc18762750a5a828f306bd42ae50a00a50a10a2e40071c43843b818e40a684308af418371e71f50ab94287c0a5a4287e0a3c806b06ad0a7d018b5061d0be8bec2a7c078d429fd43e0ab909c87d02af4064d02af60660abdc2ae30a88c00a7cc18b4061cc1c6f0bf06388297f272063bc01d50d810075426042af11019602f72fa2f80abcc2a7973f781e320abd0010c80c10a7e429ff07ab41f2a0aafcbd4be02b210a6e5ea7b953a04efceac28ec0a4ad0f10e47b46c19e400a691aa018ea1037194e010829f60a5841e2e4792f4077d0182e2703e3064e428ed0a2c01b22001fe20a3d91ed0d8ac06b4182a01cb829273e10a5b018e407f8428f50a5f51e8acc182d1bd4380a3a029370a8c829360a4ac18af0029ea6ef17e06abc28e70a8bc2aff0a8d029f52c19397f82ae26d060a019361ab3243270a5ba10e582c10a49450c1d50c2010a5f82ab60a5a42b230a9cc29f72320aadc29a20a3f400a79c0190c8017bb1e6142ab60789c29ef0029e506aa828e23b606ab1ba85d41ab50097437042f83d028f90a54308042ab20aac429f20abf806e7070f9cca442c10ba0a4a429600029e00628418601700a7b02b2a067848fc2d02a6b06ac029e92e707884017316f0a90a5c4184989fe0b95500c210204183222a0a7b02a7308296a0a9a8bc4287406af83b800a5bc29eb0a9c89802a2073a67617123c24292512a077f8b8021af31c8c88400aae48fcaf59801a2c1bc0aab02862072ec29300a19820a2ac3847076f83881f3307a8818fd0028ba23e859432a042abc06dce50f706c10eb07ca5b942a042b21 0x5f07bd028c2a7d0b1e41ebf065841eab074bedd718ec13290975318041ebf12d0672f801d958c4ca1edc1966471062ce63195281068e41fac754c61b057a0193c31b001963065c01976068f41a6c7b4063ac1920061e5fc5cb83b6616014693b13386716b51c193a5a55a3008732005290fe578c1c302253fb56a06cf403b61501542861b041ea55780d1a11b418ac062b890798cca1042810049c1c38494b007ad332060c0db0193c068d95ae60f182c1983c61b0663190e813f3548732a04f0b3e81df0061e4946b141da4073e549d3fa613186c1077a80210840106ad019ac33298dc32a040068b81a61060a10860c2c1077bc1ded0648263710a81064848066a01df0218430a04006090d801a2a0af805063f53fd0a1cc6810a54208041eb2428310a0404a206080192c4f2984c63b041eb51003e8067d663710e812ef01ff0192807acc1ea9528431a0696dd0a81233016fc24721c07237f80649019fe5ef4b9985c63b04b96617186c10afb01c343bf0a15a2063ea63714e8198c653a04ac419e0001ff76ee6fe7267707797f37f77ff063fc1927067e41a23068b16e56e96f08dc1be4070903e90803ec3b60ca010624314635019f53c2be7a54b63b042c3306fe82c380fa85480402a551810b0ac2b2e0abe42a7a07cbc1e7d069f01a7932932a0af946b0bdc2bb9b95f63b0403614c41502c3754dc32a04aa4be42c37521c60b0570b0d01cb40095427041c221ee33b0adf21f714a810dcf46f01f0a071d42e5c860100797ed54a041d73a8fe97a041d730019e77f00a5fc2be806fac015084812ea0b0b82bba070d81844c41a6d2fd3262eb1fa0b94218042bbc0097427041d6e97dc32a041d6e0759400679419f84303fe6ea6f273c7657bf7eb067bc18eb0769421c186e075c01d6c07c9c2b72075b54c14cd2f01d94f01a700b0981a690aed0b9c2be30aee4b982bb60019e4067dc1da4067b980b0a4307786165d0e81069bc2bb30a9d90c81ca30019e2067d41da2062ddef1fa019ec6e774c653a041da5069a01d250aec42bb0853960b042c21073f80066fc19e9421960b0418ab0768019f14296ad73573e7b87e46e30b0e01d670bb075bd950842410640aff81a680aeb02ca50aeeea1f192c12bd0aeb41dbc521760b042c20071d448fd9084241943c60b04a941c3587dc42a041d60001fb56a66bc6bf72e733062f418e5063c17d9ec418650c62108041935065a87d62b042c6407ebea1f18ec100a8757050d50b81d320b1f81e3928dcd39c02a0c9810a9e43789e65d7192c11e907bf81ab30aaf82abd4ef18f9419ab06bb82b804e40ace418b6062f818e9066c09181f220b1c453e4060941e600c2bb44eb0ae80f8dfb82a5d4e01502c29076d42c79076e42a624c2af30018b4062f1c942bb1859742a04780aa01c3f002c740af881da44770018390618818b1062e418e4075e53a4ef82ab70adec2ab84e60ad842be70aae807a47b0721062c019aa062a81f36550077ec1e32859732a04a902bad0680a9c20a5d4681075d41dae078c8031cc541079d0031d0441063a470b743280420add11d45a41e360019a4066dc18aa06e9c2be50aee81e31542760b05094c4281075c1ce1d4f186c10018a00629818ae06680d90031d0d810ae841da90adbc01d4c8c1325410a05eec2ae1751c60b042a2f0b19807757a80628418a9062d16e9bc8abcac25f190e811b2070b02e5d4a010b97548041a7a1ab07df01de20adec18e60aee42b7c468078a01a2e974d63b042c3f33b065a01d498c067b770061f002a5d4c1975c63b041d25079ee5f194e81064e4cd88a8180007dc199d9dd9fdba5bc9db1de01820060a41878062801972341d44fc5b0de81eb44bd4e01829290abfd1a430aecc7ac2b61270082b730a588bc42b6307fdd0d81ac2b6a01ba1bc41eb34bf061dc187f0add01ee70add41d712720adbccd41ff6065881fac23d3770adcc2ba30ad842a3b37a0a401dd8aec187e0f90aec950b186c10650a888898196906700dc544045b02a2907ea41ba00adcc067267a4b87fb)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x106ec4006eb45917bc2d3a014f01b360a0a81c428fd3ed0b2c0293a07b8c2c3c0a0f4293c06e9e54f182c1424076a04f42a5c86010019ae066c41f35060941828060b41a26068b81a39061dc18fa06c81adc2af0069730062065fc28fc078b82be75b10a6a84061b8bb42e5d0e01077ac2e5d0a015320b4d02ba31e306acc7c81fa407dbccd92f81c2063c0b0ac2c2a01cf01874061f42bf20698c1822060aa0a594681068f018f6064881c73069a819aa066b41f310abb01a225ad0a6981afc0657c18780a1ac1824066cc1a2a512fc50a4dc40c28f6079ec7c469a5f5952810a1a02de306bd400ab9c63fb0019a413e36818292b012ec1a264fe0b2e82d2a6635c1abe3f63af6670a5ec2caa54dc53a042ca00b28c037151814765ed0b3ec00668029300a49c20ae881eeb0b6f13f41abb0a0dceb02ca7011d17ad3d96e028ae2430a5dc2ca61ec0b1f428366a307281507182c100187d3a900c954106a3150e8187c543a060a5506810b1dc2830f654109041c79000150c9c10b3efd95082411e23a101fb9fc5fd81860061a418e3063bc19ef067a81ff006f9828e30a0ad8dc63e74216380b281984d842c760a4910d178040dc532804dfc6d3d950c6413630018e0063b10c419ec06b9818f907d906f8d8950f186c1001be10a09818ea067c82e54ca01a7b952a041be5953c61b042cf306f8d39c1d360a3f02c6e0a5990b028392bf954c63b041cf2002e5d4e0107bcc2aae063f02ba307f905081fe50a2e029e80a3c55bd8d829683f6067001fe3060e419eb4e64a006a8c3b654e0107bd8dcc0365d4413b96210a4f8de41bf9076c828b80a7951e028bb07cac2d6a0a2d42d7c0a0a02a7206ad41fb70b68d79c0071bc182f060a01da60b1985f01f6000a84260429630b6901bbc0b1ecfc58c51f01a7f0b1acdc00063d82aa80746e26e13b337f17a7bb07a9a125d4a81142d7847a101efcb75c64b044bd0a5d46816330a2e02b7c076d41dac5a85fb1ab36c0025d4ca017b6060a018f107be9a0b0f01eb912c1380c2d7b0b3a401d50dc107be80067a93942d7b064981ffe07aec1d04d400609c182c07ffc193e065841ee5066d819b7066f819e9062a81ab0302aa0181975566569752b61b0428250a2ac2b720a2b1ea41d7ca82b61b05707bf81b693a93e2554a5d06810b5b82cef529731a054cc1f7907be01f2d07dcc2d334e046c0a0917ac007b802a7b062c4fd4021d49810b5d42a77060981ff9062a01ffb066e01ef312a1c198214c420107ccc4441a0192e6b252452300b97220428a50a2b9ca54c68107bdcefc2d6806d882ce90a2a9407ffd1ac1a7807b8cdcc0062b0fc02a730a2882b6d528079cc4ccee81d7300187f062acfbdff0182107fd01dec0a9c81aa506ae13c0879d7190e8106cbc1ffc4428a7077881df60818c1eec0a2842bbd52607cb04c4ee01d71001aa306ab53ad2f019a9066f12d8187d062a4fb418a17ee6ac4fd00b974205d2d8ca8174b932a041f750b0dc1b244b83b83a274b952a041e2e078b01e2d01fd5fe81fed061e0187c060d14dc30ad85de02d2c07be41b2907fd8063e061634078a41fc0060c81a7c06ca41aaf4e7065f01f264b57f37f8061d8187a062881feb5350759c28780acfea2dcc6810b3f02d290b4901aff06c98df41ff35eb0abec1d7d075a02d263af002a6a0ad842924a8b752a06a2e54a81514b8077c7ee061c41925065f41a776684f353207b33f985c64b041ee61718ac1581fed754c63b0520659c807dec1a3d437407081eb95fa065c81ecb0292dd4e813c9b41b74428751a043d8031d44c1328510a0419ae065b41d40069b81a7d7734b706bd4196c075013a58f81867065cc1a6d3060ed428531a0441e6318ca811419e5010b41a30070321013941863065bc1a6921d4f182c10d2848614c28106bac19e33696400a8d81b68752c61b0692dd4a8100183d4e67ba63433f0b4ac1dec4bf768065a41a6352f (cond (Nat.blt j 17) 0x10afc42bb2070fc1da30b4a1df01be162a0b692e3718e81531860b041ca96e0ca81a7b832a0418ab079943b69ca01079d42aae076c01c42c2f4f90b1980067ccb8dbe42e750acd819a10a3c02bb90b0ec1d336a5010f90fc1c3a06f951897e01e780a6a42c700a6a81f3e079e4306fd41aae0a2cc014c4041070c81bfd4ed07a89bc42cad07a8d7e1cb41be9011801e760a69d0f029a8079dcc0a6a41e7843d06f8d7d81f3c77e067bc8066c019a8079d01ea100fc935041c2806fc019ab4ef4b30709819f1070c81bec525079fc1e7c0b9c82e620a3e7fa5d0e410b38003b65d8107bc81efa0acc69d2ccac1009742304297c0a1ec1c680b39829a00a6981f3407bdc1efa07bec2dfe0a74108042ae8001c2b435079c41bbc5ef0b8ac19a26e90b2941f224bf079ed7c4187d77f0a5f81c2406f9403fadd010a2a9d7b24e810acb03f9d52014bf070b01ffc0a3c028f9010c81bb85eb07cc41ba80668d7a01e76079ddb94073606dfc197906ea419a5065f579c1a790837f04a2068a01c2307c99bd82e2007c9c297b621001b7e06eb579c1a7c06ec57a418a30629818ab063d418fa069fc19e31a50a291ba57b419bc063942c610a3801e82c230b8b429780a3ac1ec1c2a0b998006df41bac5e6069ec1bb05e80628818a5063d018f9065dc197b06df9cd01c24382e2c0a5dea1ed82c10aa9c28a311fd4a0a5e81f280b5b17f8308186d16016a7eb0709de842e64075f41f253ad001b7b06eb979818f2063ed6d01ba5065d41d7b070982e63075f01f243ac1b87a01b27ea00197422706de81bad5e50d8732805fc81977065fd6c868c01d50c4100a85460402150c4107bfc21720619c2d651b30b6c82caf0a2c03801bfa1bc4780b6ec2dba001b7506ea1780196f069a018bc421870b045e01e3b064a058c0065b4186a0ef0fd0639018bc0ed98480418e00a5bdf847fea365d681001bf706dc01ba35bb065a8197606de818757270a9e828b24a6067c418b70aa941ae859ce1fa5799784036e1cc100cb82706c87182c106b8d0283a4036a14c100ed8550509c2d2f06fbdb8828a507bcc0361c88107bc41df000db7260419f206ec15b74d53b052cc02e1d1810d87428042e10860107c940064f81b6406ddd6bc28a647a060d4196a0b4cc18ab7a107bd41a6a069c81b6e060e42d340759c2da52fb076e0696e1718ec107a869ee152810b1ec2c2f0a1f01be6c97f63b07257d8ec1060ed7c82be00a75318042bf64a90018b5062f81b3e06dc56a428a06ac06fa41938474060bc18ba0659028b60b4f01d3f0a2b50fc2af4a5b874a041f3d0b0ad2a068ccec2da25ff076a8a97253d8ec106f800062c818bb06cec1b6e5a60a1f5aa41be6064d51c4182c06289de01eec46f065855d01b65067a5bc834a50b70b4b01f3b1a10b6801da806efd0f42d7f0b4bc2d7707b8c2d2a07b881d3c06790db25d318ac117c079980062c018b906ce41b6c5a40a1eda9c1be4064cd1bc182a064fd5c81b630a1810e82d370b4a02d750c2d290b5e85e81dbf07b8510095425042d7b0b5f5abc2d7c06ef10e80064c41b3706da9688287946d060a0193d062b818b76a506f88283e4380b4d42d26061f9bb82a6157006d84183c5e80783c29720a5a81ebf281ebe076f419e05a1f654e810a5bcfc024a10b38c296d07bd82c6f01a841db12322800feba88043fae9e010feba58043fae92010feba3805b99c89b91bc9bc5bc1bbc1e3222f06cbc1a35064a418a6060d01a3d068d8192d062bc18ab060dd4a03cc2e4db41cfa074e88c16894d88c42cc287e0a0415a020afd02db00a0d41bb306ed90c428360a99429290a8e4006d855e559c1836064d01b386e50a4a81e3c5bf202da807afc706ed428350a4a0287067c06ee428a606f181eb607ad419b70097425041eb622a078e41da9171f6543090550f182c13e20dc5428040064bda81a841bad46142b074ec2cfd3270b2d51d00060d59cc6d8286a07acc006ce95c81965060bc1834061f0bd01877141bae57687c653a042bab0a1a03754c60b0428ff0b7b42872 0x400b3b53a81bec4b91f90e35fc06dcd3d92dd2f41bf606ed41cb906fc450b3ad5f96cc2ca00b8d41bf90b1d42602ce10a9ac2de03f7482cb90a5f02c627ad074e9c002cec06fc040b3a95f42c7f5e13b80aca41beb4b60acf57d01d254e94b8187e03b660a010e15fa06dc53d12ec1cb757d7290b3b41c2c3b9075902da60ba8738041bf977c017c41d2206fc58c7042c10b3a17f01b725224e506f9d2d03b660e011f34b75f606db41bf006ebc1beb067ad4bc2bfb0b7fc35ae5790b28c01d508c10b3a0edc006f912c53897e41b6f4ff52d0ba875806ebb662810afdd7ac1cfc0b38c7bc2e52cc1caf06f9d2ec2cb70a984306fd82c73073a42df90a2dc2bf51951d8428106d9800a5c002a10c8106ffc1bf40eba438042cb96ed3ee062d4006ef52a02a235fc06de8a4ba5ed06d9139d2a92b81be706e981be2063d8196c4b60b8ecc0b2a890b6c59f4193c101c720b2f82c6e4200b7d01df60afc02e660c2cbc3fc421009732504056d0b2942c6f06fac006ee92942a204b7065a4900a87420418640ea874807abf262810fea748042ea1d201675064d12982da90b6a97941b3c4bf5f406dcaa1370ac10b8c82ca14a15ef06d941bbe06df41bb9063b52b56802d290b6c81cfe0b4acfc50d02be7077b4fcd8902cb30a4f95995ec2c7e0b7f41be4073f028f2a7ed95a04006ef01b7b06edd5e95942e650b2d42d270b2cd5f81c67012ac1be906f9819676e90b2b01bf306fc41db642d0afc325d48641076dc0077e82e380af88021509813fc098a81bf076f57b076cc2bed0718c00bad918028a25bd06cd12dc1bad47a5e806cf81bb706dd81bb23ee072d019b2076c82ca10b2b82cac0a9c41c6253f3e7002a2f0b1d81a750a89c2cbb075ac1b6406ac42b7006dd41a7f061bd4f8193b066fdeacf80292e0a4d82eb573f1828ea142074981cfa200064e8292d3a753d063901a740c24f40af88d8c1b365bc00e9818e3069cc19ad0b7c0576006ce9384d881d3b071915f800b7802e32077d0fb8287e0b5f81cf0001aad3bc0a4c9cec0194c8c1064d829290bac02a2a069c02a220b2d81d660aab01b3806cfc2b6b06dc1e985061069e8186a063801e76073b41c2f070f13882a6957357473d0064323042dec0b6f420b8bc1e613eb0b5ec0064d019b8069b81c7f065bd0e90c000b9061d42e82ec2f02f42f9e8de841c6b06e0600a9897067e01c71071b8292e201933062f440dd8d4d81f7400a8722041e7177f741c2a736071c828e10aba95474470078d00067bc2af4070c019eb52f52b4f30c1a31067f41c2c06b8c1e334bd4ac0aaedd801e254eb0b485b842cf8077f42b67077e02d3e0018ba064c019ee0abcc2bb607fa41ab00c1c2f067a94b93c82d2900ed986041a2f070a82e2d078c52ec2ab907a881e230b3fc1df6077ec007f9c2bb4062e0192e067cc1c690a4a41c6c73e078d0e942e2c06389485cc2c122c06fe98b18f01bec078bc0067c41c670a49c1c6a77c0abbd1d91edff81bfe067d8196d528071b4297d2c1f6d0ba9325c84241070a81e760fea528047070982d374ab07f8c2c7a22907ac82e28078c216e5ca811a7062b519d1d44a5ec64a04297f190c24152b078f0000a7541041ea53bc07df94a42d6b0019ee07188307d942e7c0708c19e2070f54f81e6a06fd91cc40aea81fbd06a9088c2cfc0b88bf1884241078a518468407325344e406ad00067e818bb470070fc19e6070f028fc4f9071801abb081f6207980446343f0788c0067a81bf206ab0192c6ae06800874220419b943d07de1cbc1e7f07d801ea70b1bd4892801e3efc653090400818fd06fbd3b188428f8002cb662307094262006fc01bee06f8819a0062996f01da4002cb562106fd58881c2462006fcc1c38066e82abe466071841f650a3d819a84ea6ff7225bb062941c3b)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41c3a6b9070c1ba01c660727cad81cae0bb813062b418bc068a03903815e81cab064e01a731569020b9f82d7e0b9f570fb57c53444079b8c1c39072a15e56995d4ad41cad0bafc2f2c10036e15c1565075d01cb1071c1adc1c2e6e6071902a01d3c6730704418ba063b96c419ff0be66f4ec0bcc29ed50a81114ec2f2019bd01f7c001a6f201d72072941caf071b9b801c366b5070b1b901c620a6074e99c41b9b5a35722b2072a82ebc3c18b8063b15c02bf75760bca50456bc19fd0bc574063fc766d4ea0bcb83a950a0100a8654054e3abf6d681ea8fc6b054fc1f7787b542a04057d071fd5b05d82801d3466b0b7d01d6c072a41c686ba070c1abc1c266be070f01a152ac072902eb62418b2067f82e82d95b95c01ca1064b82e740b5d02e730e80f106152a001d6b071f81ca80719dae41c2f6ae07095af41c3b07f074cd9a819d457c56b2ab0728c2eb52018b10639419fd0b96ed66e1755a856d56f6a75770bcc42fa70b9f01de8666a74b62b054b02a374ba4fd0b9c43982d6a07ad9bb42a27095e1f0e85270b2c12f02d7c62f6640b59c2ee6072b41de50a6ec3ac006507d074c59a15d41d69071f01ca607195adc1c2d6ac0708daec1c39495e95a4aa41ca10bacc6067ec1de64b907ad5bb02a265a61730b76eb0be942a360b5a55b42f2f6640b9c13f018af52b0b9e818a06a52802e1d08156e0feb7480403fae9015230b2b12e02d7862b6600b58c9c02ee2b7ed95a041de0015882be95680bbec036a15c1a54dc3b055895cd1570102f28076fd8f6e9370ac10e00eb8748042c95986b0057c5690b5e15c05a42de70640e54ec103ae94a0106f0b00b2e82ea14a010b8b005795660b5d55dc1b02cb80bbe14c2ea3716c10b2bc3aea1e01baed95a040071ad4d940aef41b01d206376a006fd96995a54e09e05894e94f1a981bfc074e01c70564401e790bac42c680a8ac1eb45b40b9a41f3b0a90a2cc02a1d4810ba8c3aa1d6010b6f82a02dbd00da8470690b706c10eba42804910193d17e00dba87054e15803ae1d601018bd2f02c620b8e13e57d829ed4a9076b0fdc2eae3f34be5b7a5b842a04fd02caaa8ed94a042c630bafc2c61b84dc3b07abf6e281014dc2cfbbadc64a042e32064d02c3c4b6001c3c527142bae53a529077741cf16286ab06ef99c41be757726907313366c06f8d5994b41d2907285ae00210c8410b4c030b4d82de73f83f0071dc18a20b7a55fc2ea10a016fa001aff070e549020aead9b81be457453752607407013052a074982df5076cc2d60071071d5fbc0641ced62406ee81c385235350a9f8275ad1e001c375225340a9f170a9f41924601cec62366c06f895c94d54901c81b84b999c1bbe56152867206fa01c61070801d24070ec1c3c530079956b01d3c0bd805066d8187e061a81f6c076c53982f2e074b42f67074e29d2d8ec1ea7fc6b043a9d0a01014c02a790a9dc192052a6a1ea58a8187a964a042d3785a964a050aa5868182a961a042f610bcf829ee060a1caa5868174a963a0552a58e810e50ba74280402e9d1010ba42080440b1c464b600ba75605d6e9d28102eb7196810adac2e950a010ba754804ba00070941c260a6e43060d13e00070813ac1c24070942d21553f42a650c29b00a6e212a58e81060c93d8006ff93a534fb0a9902cff4fc4eb0f562e06e954a01c2806f9c1c254f8070c831001d0c8c12804fa06ff13a43cd8b01ba35264e74ed073a41d6a070f8182f0b4893cc006fed3993e02a61063a18c01ba65364f94e85920f262b06e894953b01ce8075d4182e4f2ba7dc6b061ea596810a96438042e9d0e010a6b01c3375a964a069f7192810b4ac0063852fc1df7070a99c01c2c070a41c30066a01b7606de216a5d28106fa0182a0085436041b6bcba76190429a20b3dd4ea58a810fba738041c310b3d81e2dbafc65a05c902e950e01 0x123d06fbc6e81ff5001ba607f942f670bef460adf02978002895e18981a26063b81f819bc62d07322633c07f800069ac80a162c50907222516533b781a7907ade1659528100975470435280bd8c79c6982f640999d3901cb773d001f736741a60bdc400087547041b7606de9ad99e81cfa06ee01db3072e81c6a6f26f466400c4303042de16eb0b3b19c52a95e02fb657c0aeac2df2015e15bc1db301890c33313d1fd06a0791640b3d82f45941bb30c1bb2060581aa5067f420bcf55c59dc00781632d88c5902f03ae9d6017819fb0b3d01bb106ec1417e3310685fd0054326042f210c1af50bbe14c42824076e00190c8416ee07dac2d2157b002eff5ff1c1942f3a0a5a41a6632e0b6f836ae67206ec01dab072c98f18fc2fb3874c31b0428220b4e15b82a6b56f0acbc05fd1418c2f380b6f02cef06eb01bab0a59ccb04d81c81b754fb07ed1ac81c55b42aa90c01d8c5814b252b062d01db64b601ac029655fb32a07007ec95ad4881b7306f0aa9c1842f360b6e81b710b3b4031d4c4106ddc2dfb06c844dc1dbd07995da01db1076d02b274f1001b97d01c6f06fe01b6406b8019a45e806ff81b71564062e94bc19a85f21790aa9419f21b5062c5d9c5d81bbb06aec60b3ac29630b7e828320be902ef9101f645740bff82ef06ae561127077cff190c641a5b642a041fe4574001ad5857bc19ef06db82f2f1e9068cdaac1a2b0bbb57cc3820224fc6310904ce01e6400197f0699c1a41bf306fe54a82aa0062a41ba0069905c02f2e06aec18ac17106cfd4fc19a3062d45d06c17b4193d069d438295e3071a81d64068fd8fdcf9aa0dfc1fb20bcf001d484010a8cc5b42c3c008742007f194864107ec292d94a81078f00061069a4021951810a0dc2ab006bb018d7b941e7481a2d0ba8548042d2200a8542042f7707ce43aa1520112c0bdac3ae952010b6e45982f244eb0c287b060ad51884281072d1acc2f7e0b4d02ea60b6d41ca50adb818aa017a04a4484784e744c82ebe1c4069a425350b6d18f02de90a08405e7342ebd701a62068f020b7a15b42820072d98ec05e61270ff1bf31b1301420699d4cc46390aeb14bc00ee7a70a76328041b3f0178c4904b43ae9d201202eb80fb1bb5d4bd8d42d2507e898dc18a30a9980258c90113b0eb9548072614c241fc95309044d44a80063b42c315bd0fa0f61b60c193b0b3d02e7b082e6d0b7982f3d0b6cdff82de50b6b02ba3069dc2eb40bacc4a16d81a3e077fc2aa70adc01def0018ec0b0c02e7a0b3cd6f06d403b66101064e501c406ccc0258c881525061ed9bd1fd6cc1baf0acfc1fb20bac42b3b068ec2d2808e0a9980061b81deb001aa4063a02c2c0b9d82cef5b80f11b106cad8ac1cab071ada902f230b088187707fa82a594a01201faf0bf8818f6566fea9639055b40063942c290b9cc1a2f54a0076431042dab0b5e401d8c9017f40b1e7f1950e410818730bd898941c65016c43a82ea1ca0107ea159d20045af12c00c6434041a770738d99001d8c8810a8e41865069d17d97a818bd0e606a881cec5b90b6a81e63016b01cb3072e01d7b6e96be6ed072b81c77070fc1c35071ad5ed6e0aec2bc1d6367a070c01dc1902ee56018f50dca80150c9410b6893c80075e41cac072d81c756e7070f5af01c336eb071a42b41d616780750625aa5792b9072c42ee35818f3068ac68d6d95f4f0b88420bcd53c42ea10b6842ea00fe016a41cab5781a20ac075819dce0b8815d81d02bfd0c2e390ea8428041d77072d01c736e5070edae81c316e90719c180adc1caf0bb854062f41a295b4068883943855ec8076aca0169c1ca95761a00aa074f99d4c0b7f81d76072cc1c726e4) (cond (Nat.blt j 21) 0x41b2806a8019f05294fe076f41be906f882a624f40b7f13e00066d82282bee6a61e73b527f0ec382ef1076c81d71077b438b10be981ead58fb02f4186852806c9c0342ef0076c41d7000a9624042fa30a9620805a8c7909f03a419b3078b01d2f6af0065200041d2b06ddc1a797b17b26eb078d419661ad45cf03ae8ca010b7a41820badc63a041b210c38aba84b92b054ac2be667e00667a065d429790a5941fb667e2770e4066b82ef5065d02ef40ab902f330ab8c2ffe0e2c02f2e0e1dc2cf20050bba01da9075a060b6dd9e028b406f942b38066b4192c06bdc2a5942010ba902a594e010fb0b88aea371ac10bce16cc19e30b3b82be00ba9c2be15b107ec828bb17c102ae60e2946945b45b02de2062d41ef80aad02ab70acb01dbe07bfc00ee7de5530aefc2ea60af801c6606ec81b2c50e5e4074d41bea7287246ec070a81bf6074b01cbc6b66a57b173e202ea10e385a962a0612a58a81102db10e2894aa586810b380382a0bccc28750a2983d45d85d41af7066ac1e796350f7b5dc64a040243a56fdb9c1cb77390bbd9bfc1bf16a00be00a96540593c2ce717d72207091ac02a590a015c5941dfe07888d66d582ef30bbf038340a498296a07fb152a58a810a4be57718a814700b0da97718a81954c32b042e9486010619019a206f9c28a40a2996982aac07e9401c3852202bb30b9e42bb20a2842ce0441bb3667665066841be60a28c1f6c0a2883078d028ac733077f1bedbddafc1bfd06fa41df8072bc1b756780a2a01d3a0a2ac2b250e1b82eed0a48029280a2942bac974d32b042ef573107e8c2bb50aebc2aaa0b4c829260a58c18720a4a41e700e0b41fef002fd0182cbe663065fc1be40e1b82bb16650a2802bb007da41b3b141afd0b9dc1ba3070dc43c1bb107b981eba0adb01c2f0c1dfa07499bd5af42b3706f9c1df6073f41b736760e1d81e270b398387f0e1b42ba50e2865cb4c6c17a37a207e8438620aeac00bd3840b2f01b390aebc1afb00eda8404c082bad070d02e7406e801ee307adc2b69070b1988287d07d9838320a1f819280e1b0387c0aeec2ba20e1882b2f0e1801e3f0aef018a20aef428b1002ecc082bad0aeb0287b0b2e99859881c6506ec419f1071ad6c4192757c63f0a584197b0e0c41f650a1f01bab0a2981cfe0e1ec2bba00a0ba6640bc8c2d7c06ac8706ef56c0192656d6f90b963e0a4dc2af106b9801d484810c1b2b06adc19ef633063f1abc18f906fc3f194c6410731f71e00beac1ab307c8c1d028330b206f07abc18a40e1b42f3a019842dc40648c283a066841bb60086322041ca90b25ac1876610a723a17a542be607af42ae507ac428ed0e1b01cc1cedfea96590419360bcdd7dc2dff00463e0b5d82efd06a802d0563f06ea9bb9ba9ac82948e12a81bf006ef01deb07288283166b7240710d8e01a38066a0197407fc878018fe0ea8718042ee7064b438200029c2ebf0bb982fff002c420c2ba463b0019ea065ad6981ba6001a79582bc1bb03c1e260ab9818ef078ac2f74141b380bf94206ec818fb3828730a4b01daa0b8ecf95bb8282a00406f07e982fe406e06d06cdc1a78541baf381e250ab9418ee639077a41ba46ac140194c0c1065a08c528c5e41c7b0a3801bc2ebb1b9984c32b0419a07f9001ba52c1e20636101de606e85b95aa4d941be7077882ced6737ba0a18026a10a1882eae0a4a02eb7063d806a807785ee41db5071e18d41ba04a036406594a0aa1750a5fc3b83bc5d8f9540bf901c66170cac1068b46d80201a723c1ba9077fc2abf063a01e240bdb41e2a0a862e06eac1ba757e063d15218ca8162b0a30a4901a2b0e0ec1dbf181da206be58841db2076b42923063a9e0a0b81e27141c3f069f41a6f069b5486182c10b8c81a661b70ea5218046f18b7abe616811b9 0x42e6c0658028361870b1b02d780b1a82c6b0a4ec2bbd00ba8750438fc0a59029a62250a4e42abdb4dc63a042bb40e4b41d3506dfc2e230acfc02dd088100eb745041a61001a236ea063841af401bf42981c6e682f690a0b82e660beb8387e4decc9a01ac1d74076881b71078a81de90bcd69f718e813c86f607e062fc78c19e10bc942e90ca010ba3208042f24a4dc63a0481f90eda428042deb1ed061d82ff90ba5328042a297718e814f701bc5207e0bd8428260b8f82fa60e1d818c1d6c061a212e5ce8106e81bc819310a09d5f41c30077c818650bea9bd01b7606bb82830219c18e81f610a1801ff0081ba6182f6c0bdac0075a81d7806ba420bbd418fc0aaa040019ea6e2075a5c94183dfc65109041fe401ad02aa737c063880075981d7406d8c1e01c606ec06e841b2b062c02ebf0bd9c38290b9dc2ae707fdc2fae0e1ec2aa437166e1006ee077070fcb0bce81fff0b8dc2f7f0e1bc47a40bf99c075941d7306d89bac2b7b0bc8c2f6376f06690386b0bf941ba006ca818b10b9d8183f0688418af06dc01ae807fd82fad6ec2fda4b872a04283907ce838270b7bc2f650e1e41ba60ab942aa236f66cc97f65b0400740be8480bcdc1ffc0b8d0192807ff99075881e3c0087432042eb06330097430041ba77300e1fc7e01c280bd8610e586c1062ac2f3f6af068c819ed067ee0c6582c10eda718049fe9ee0c681012074ec1d696b406ce01bac06d0618c40db902fa30b7f02ebc0b9b1cc01926065ebf19506410adc019bd01006cd81b3d0858c1a819e7074e41d6706184183706b0bcb81def069b81dac072f01baa065c9af82d370b0a42ef0482d3307f881fe30abf438f80aff81835063f81d730aee41ba50e2e800c2c2a00dba830419e5001aff6bc341d3607590183e07d9c1ba706eac1baf074fdabc1b330686bb6bf0b4f82eb706484182c078902ebd0a95438047101bfa0a9e819b70c2f3028907ed42066071941ab8060d81ffb5f3001d34075881ba50bdb15f400b8941df87230c187d0019019ee2746b8241d3207580183a07d8c1b2f06e8c1e2c070b01bfa060b8182d0ada02faf73c065d01971061f8187c077dc2e6306ad41a250678325fd92c1c95f64b049d09d41aff070f98dc9d82b7a0a8fc2d230a8902afa76e00606cb01d2f074f418376b80bac018fa077f42eb60610b4dc182d07881aa01ba008182b0ad942f2d739065c42c3e061ec2e21060a41a22063d038350bdb02eed00182406e8c1ba7074f0181acc1bfa0a9cc2e2d066c02e77fc64109042dff07ac41fad0a86438042fa974182706abc19675ea538642a041c3b0bd8d5d0071abdac1ad019e40fa2ad3e31f1241aad067f47101dea081af30aff18a1acc2d3252b06fd81bef0a9bd4841ff00b8a54941d380609418325220be9c1f3b5232716310b8ec38215ed0e088d842f2e060c42fee01accab03077a41dfa1f00f90678db06589ab81f7807eb81df707c9018346f507ee81de507ed9acaa1ee4ec10afe02ebf07ec428f307ec81da60a5e42fbe07fa838e70abe438aa0b7e81831063b41d3e07ca00181b32067e81aaa6b12aa0f70678590bbf019606ac07f85ce42df9063b41fe30c28e80ada820b4942bf70baf82bf80e2a828f207ec46cc28e70a5e01eb80ad8c1fe90e2f02aee0180bbec1fe00b7e1abc2f6e0bd802e370e0c02f650b9fc2f266bc53c074e5efc06af3be2a80f5066fd70afdd4c400c1aa76ae1ef3bd2a70f4066f96294482e350afd82d2c1c2f240bd8c02a10c011f2154bc06ac1ed1e9502ef7076e01d77072b8d4c186e3002a189010768002a0c801011066e42bf10b49daa1aa4798ee03bda901aa2067c94801beb06f902a644f607f942dfe5e24fa336074b4196d060993e02fe36260bc8c2ff60bfdc00d0066e04302bf00b499a9daa0794edca843b9a8c2effc984219041869))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x13ba5b906dfc29f901906210a0630e33ae07ec81fb8065cc1e25931c60b042d280b8d029f50b4982d24a8b931a0439aa0b0c01fad3b7060b80681c30019070d00601c340180728405c1ca4016072980581d20015074800501d26013074b004c1daf012076c00441db3010076d00401e2100f0788c0381e2600d078a80301e2f00c07bd802c1ef800a07bf40241f2100807c900201b2f00706fd00181c650050739c0101d7a003077c40081eea01de849c1cef068b82fea4c1935064d81f2807ca8d20206ad01aa307c842ce70b3942fac064d029b60a7803970064c41a6a069b02a67064901ae207cd8186f061c02bef0b38c39770b0e01f700afc01f740b1842bee0bda42bbe00c1260bfa52064d41f29064d01f27073b9ddc490aa42f2507dbc1f7327d0a70a8082ce657e2712760b18002c196c06db8a984941ced776442fe8064cc1f2612307db862a70afb9d6a58e8127d064cc1f272a707dc49b839ae2730ba7418041b81f6907dc9ddc1ee306aadd98192507bac1930064b42a7606f076fce95de3f24c4241070c81bbf06ebc3872754931b0567350061200bf8cc064bc1f23064b81f21073a01af60b7b1f0640ade036a1ce010da8718041e019b706f85f842e30068ac1a2e0630bdfc1f6707dac1af20e2f819438af0660da854806a1718ec10070fb7720b7c422ad241cb307cf800fa0b7c1dc42fbd18192a07cb01d02072c9fc818e3064d17801bf306dac1abb32700576c0aff43aa1ce0107cf41925072ac3ae5ce0107bc81eef06ca81eed07b92ebb262812ba2ed003d42fb8079e41e38072f5db41a8776c0b7aca9cab42ea0c2010ba8328041cab0befc1bb67ff062f039210bc841f25077841839853962b046c01f210ba8538040214c0815e80e0981fb0001901a7c06bf01b382700ef0e8760072ddd8de069ddcc81eb3076f41c2e06ee8029d80c1068a89c42f6e0bab82f6f22c265441ac1b4b2380e5e08f48fc576306fc41b7b84ba32a0616e9d2810e5bc2c262380b9948f03690820106fec98cf914ac1ddb840641a7206ed5f069ddcec726c070a48d03a81cb2541eb226d0baa88a0d06721cb41b3706df41bf306bdc1b33076d14076e02fad079b81e2d73e00b87440550b875380402e1d5012018b1062f0984f0da84280616a5ce810bed05c4383d0bed804c1a6c07ab19069c5cd43901c232670ba90888706143a960a05c981b3006fb01db10be981e67078981ab90da8748047060901ab60e3bee37192810bec02e10c201221a84c63b0400be4c1a6b72f341a6606ff49842e7e06ea42f3e0bcfc2dc1dac067e9c72106cac1b7107a981b3d0be841e62078841ca6079c41e7a07807d072e82abb1c36a1d60100ba872042ee806ac036a14a01b8dc65a04a0b85328040069801da66fb341a6572906fdc8ec1e6b72c06b941b2107688029d84c1062b41fb6075071a818a106dd01ba20bcdc1e7306b988e02dc2f7a078ec1dfa071fe1ea58e811ff2380b873280439620af91ca888c8e81b6285ba72a04369d4a010b9942beb007068fdc8c2c82f75078d81df5071e82c720b5f82c7185a963a042c87e88ac2cc2e630e4f83934142060f01838101db6076c82bbc76673523c2340bcc428690b9c41e6d0bcc8293922823f001a3d06af41af92317210b0076b02cc7f818a60a49cb908d12308d82e9cca010b9bc19fe232076cc1db90ad0629c2eae40898007b8018390baf41db3231763001a3a06ae81af622e6fe0ad0bdc01c750a0d42bb7073a82e6d1f81f71eb0af9c3937287f47f0c5251fe34f067ec7e41db107afc2f2d0ab0ba942f2e3889000ac0bdbc1e30066cdbfc1c41d7a06abc1ded073f418028347ac 0x10b6fc1a02afa074a02b2e4000ef0ee0b80f20e90bc07506ea818b41828660a68c70649418ed0688da072a8306b06e9819f40b4ccd901c204c39bf06a8188c2aff0ada440e2a42079901cb6068e42b627795c283f6418bd003c42ec3a02dc3b43b99072a450a1942d3236306ffc1a2207406ea418ec181924062cc29a285a932a041a510e6f41a7e6210abf42b6775a932a0438a6070bcdf819f10ad85ed82a34ba7c64b052dd30ab54283b062e400e60e90b3081a2107006e941c2d0ad9d8f42f60072c400e70e30e90af0ec0e806f06e9018e70a18819fd07abc2b1406fa4c065061e818ae186b44375875a94b041bf90e6c8c0a0fc2f200699c2c7495c643a041a2276a00380306c06e841c296240b2e42cff06885d52582c1003802c43882a8f071fc1ca7067ec1a81b7f0709c2b610a0f0397f082cb70abdc28370e9e18f83a77073f800e10bd0a90e30e60a0ec1a41b7e06384283c067dc1ea90a6381be319f061d0dbc1bf41c2efb069893c21ea552810609c3a7611d2a4ca8174a953a042afe4ab0aba800bb0a50b90bd0e20bf06506de818bd0a0e019f307a94288a06efe1ea4c68168da81bef00eda86042ef5068f019f400a875306e9f196c1137061b019e0073cc3874a7c653a04282d73d4a50a8b02e9c8601a7c632a069f70ca810a09c18a5002c42d42d82c01fc2d028c2ddc5d306dc41867067ac3b860b8d82e356c28290a0b42826739201823070b518c1c730798839e5142ca90628ee1f196c10e5fc1bb30e5c01a3026b0b8521806a1718ac1002b42b81fc2c82c584cf5c2822067a41b6d06fd42b2f11ffd0f81c7906f8c19e70ea0b8c4282900cba80041b680639c2e0dccb5ea0b3d449ee17192c1067f01c67002c82a82b82b42bc2ad540c501fff061f419e40e70b8b828260b8bc28222819e606da81bf20acb018af06d9819b40b5e42ea5a85c64b04032a154100ca87506a1f196c10b3bc2c7ea54c63b069d718ec162ba5dc32a0425fd0a8dd4856e81a281be0029c1d18802ff3067c4ca803070c1b3c2802c60ba821804306ca02a7500eca82047001f419b7202e81b251eaea8f63b041ff1001f01e828028c19b7181b3b06f8c2afd0ba841df8077b41df50628a5cf182c1218730a0400a007d066882e7fa8c632a04186a07fb0007707407306306006607f066a419b20ff3ea07fb90071f81bf606d9987439372c19e93ec0e7d82d6100ba873042e7100da873042c6c06ef8fb0206f90facf9c1c3806f881c32001cc1d01c01c87066bcd541bf3066b403aa15010ea8328042af50ea852806a0ed82c10b9d54860c2c106ac0798007506e7419a91c1c755019770e6fc2e7407f881860001ac1c5a06d7819a81873819a50b1fc187306aac1c2e07fa0392c0e4ec183e070e82b3d5a30e68829aa07f8721fd8ec10c18612616e4ca81070a000676c1a9707206e066942c7c06aa01fe50c4061c01c2b0e4a43938060ecaa81b3906fa41c710f2065f0ef0cf0a3fdb87c63b04006c06ee419b00b1e8186e001901941ad806f073a41ceb0ef3ba07ef81979065fc1c6e06f981b362039272230bfa8293a0e5e15e14ec2a75071f838700b1c41fbbc85f63b0423b8141bb500183a00fcb850612e4ca81071d807c1a83a8ed41fb9065d0ed0cd3abf2e2813ee0019c181d341a01901c67181b2f06efc3a0ecc1fb7065c8197b065a419e1142c720bbf41866069f81c33060c41fbb0e4b91c4206bd019a63b24283320a6f80750081db80aad82ab706a981aa707eccfc000620603de065e42c70061901c7506dac2abf06188fb83e01fb297c632a042c675603f9061e038ba0b5902aed0e19801419018020e43af07ecc19ae0b4982c33) (cond (Nat.blt j 25) 0x42e038600abce50f186c10a8de1ea50e810e9b8307cb02b233a97710e810a0f819390068c6881a290b4d81fc516376b08731080429f773f0aff001a00ac1a107d9018403254d4106dac2c6706107ff02cef2070c1d3a101b650b99c78d50b6c838390a7d54aa50681767005e81963641bef07d8c016f00985370403261541069ac1abc1b0005801ca8064c10902834005d41f200abde97190e81064b82832005d0b0c1cf1501c002950cc1004e45d859c5d45d05c45c05842805a4934dd01ce5074d41d3907195706ef02ca3074dc1c6ca75c61b0419fa06dadc9002e9d50100dba71041ca8101c260b1c02b285e5071801caa42e42a4ea069896901a6e0b2900254c881077c01af306cf82e3700ed954042ca90b2943afa0b28c016e4419f5072b41aec061b1d5324ec1005b05841e05074c4f067ccd381fe90b2f1bf41d6f075b41cad06cc1aa0186a0671b085a972a041a680b1f81de31bb0e0941ae906bb294b186c13ea075d40294c8010b1f46943af4005a04f41d01d2d2c19ef6f9241d210c1d6b075a41ca96a4063069942c7b00ba540041ae5076f47c01b3106e06c06b005985904e81c81d252419ed06cf83077901d210a0981cbb00c9835047d41b785f7060902931005905984bc4dc1c07067ac1d316310e7f45c02b752f906ca802e95101081c7c4200c1a340e3d038f2001d27070c5030016116306d13462e0749819e800c973504025cc88107ef02caf6f03253fc3f84b867a068c0013c13e12712916006a0748c1c2f074ac1f22077c019e3181df506ce8193a067a01d61072e41be6632441cfd292c8029d518100a843604029d0c81065c02077f41b66201b68071d0b071f98a0fd12d19f0012313a12513806608193606f88d072d58b81d3d06cd819e4073fc19386f86ad1039f307b9c1cf5064e97cc1883060dc012212c139124137065073f91074e81cb262d304064dc1a2b6f76ac0c39f207b981cf4064e57c818402950901060d4012c0631370e9882fec0b1ac183a0a48c2ca7060e40136121134137138062381bba242dfe0748c02a1d401073d01bea072b81d360b3a41ef90779c19ba073e81c26077dc025cc9811188439ed182b655ab0d9754804361d5201071ac1c753eb4ab199cc2c3c06cb59b42af30e38c013312f744941daf073b16fc1ca6071a81c2054d973a0418321e00a3f178800fa12d1246c4c01e37068b039e9076bc39e85fd0e8e81d600b18c3aba0a3ec2ca16e20b0e41b2a004a84c04b84bc4b04ac3eda1230f706ec81be3074bc1cf3073bc2c2d0ab956882fe8071ac1bfd064b01c673e74a70098321055815a15b403f25d41076b01aac06abd50dd86c10b7c42df20abb15f82d6506c995a82c71fc731090400fe0f41270fc1290f3544a81eed073b81cf606ec41c686650609c1a2647c5a00adf01aa70a2a46c802950c41ba4c63b0460b0ec2ca13a737f07c54a973a041c3507ab819f86e40b93e6118854a63b042fbf0a5cd4aa4c6810a3cc3940121072f02deb63a06ae1794db000f73848848c4801c6163e067fc1aa01ab0739c1cef0eab439a284a932a04e074c002ea100100ba542042e950201074a41d74069fc5b84ac50b521080402d4c90106bf419a60af0addcef0ac01f18cd521cc281003e83e01c39072fc1ce70d9e81afd066902b42b753ba32d6b8631528731a0400eb0618c5e81c6d32b072cc39e50020f207d800083982f3c003d83b43803cc3bc38419f8068a81a2707906eb81baa070d818f10adc018f3781cae072d8b1439ae4680c1cba6680aa882b6856c6250a1d41a732290adfc2b2954a932a042aad0a18818e047e06b060fd9d000eb0be0f1241927701cac072d030e6b02b2407706eb018ef06ea01a25753960b04383c06a 0x1007e87f07f47cc4a87f82a4d078841d3f73a06becdf83a7e0778c300c9745043abf077f96b81d5f8c2c70066b0187e067e41e2607e076004a07c47e87bc7f07f429cb077fc1d3d73806be4df03a7c077841de90a88c297c06be82d760b8f82ae72a10e4bee971d2c14ab076d002ea1401076bc1bad0b843280498c64b9462a87c61b05cbc39ef6ba078a5ed81d6d0b1cc19630b4882ee006ff81bf62a022e42a971a04ca1c4281971c60b0401e91201f51f407f0e49c3279077dc1d3573006bc4dd03a74077d49d81d611a706cd82cfe069c01bfa42a871a049ec01e71f31f21e31f41e5076fc1f42e29076dc1ce3066302abd0a2e41af006ad81f3107c902d6c00dba41041e440c1abd0b6a1edc2ce50e9a02d6d0d97438043a77074f42eb6074a59f41e7c06dcc1ab30e5b59f839fe007803ec2241e82aba0a2d9dd818eb063b03106006fc3e87b880790aae428b5775063a818eb0620729c1ca3074bc1b6c0aded9d001ea07de81da85c19b3007847b07a07a41dc60aadc28b306ba81f2b0b5981801db1072f41db90b88d886ea3196c10ae898066c1a006ec7a87b079c3d86fde075102ab50a2c41ae807ca42d64076bc1ce2076dc2e213c2b9dc4029d09810eb942d3972606394187c0a5431804396576b63d0e5e41f330b2e03b2c4dc903aa206b9401b41e71e41e90f31bc6c1dac072e01db40720b7f97f0e766072803a67181ffb07eac2a050a1982d370cf070cc1ac01d0c4014c19ab07685c882aa20adf5c8c1ae30e58d10ea8001b61e21e51e71b81ab1ba1e6119301c7e267079c41aa8241ba4076a81cb6076c81c02dfc5fa076a01ab17ab573063808072d01d28073f99cd8e52891f81ab6082dfe0b89c192106b8c2cb907c9001e41e60f0076a42941ff800973120428620b4cddd02eab6fe06ea439746fc006bc6cc6fc6d47806dc6a07903b87896241c7b264079b81aa57610e9881ba10769c1cb3076bc1b42df95f7076941cba1c1e72069a41a65201aae7a80e8ed5c018bd0b4c85072c419e0074941cfb07a919c18d91ec307c841b7a06b802b610b89296e4ca810b7e81bbc722069ac01ad1be1b11bd1b31e11e20ec1e00699d4076941e700698c67a6062ec1caf073e418251c1c79079b01aa366e63400d9834041ab0478066f41ea1072c01dac06a0b7d97d01da206aad5b4036e1c4107485cf43a3e0e8dc2d2e0b5d4982952d86c106df01cb5a75c64b042d360b2c42cb00b4e01fe9063e0396d0ba882b2e6f76fd0699801a81bb1b01b90e71ae1b83dce83a3bba5c64b041c73075fc1cab0769c1942df15ef07fa001d085417750e9ec66f50ad9881c1ab6065f82c2c00a5324042b6f062d439350e9c82b250c3aa5528741a041d72065f401b317d1a91b707d8d8ac2aa00abd0294c42010b4e82d3b065ac9ec3aa106bd43aa3006946d83806d01e60069dc1c6d072a83af8073b5989bc98a0386e46d5f20b2901f3e625005e46c06986cc6c46d06d42fc5075e02b600a974180419770b0942a6e0ada41aa47700c2dbe0e8a419b2075b42776775006c46bc1d76075f82f202750e9b001ae1ad1791760bc1b01b1065d42a6c76e0b08e96d90e812310beac2fa40eca03b643c3b610874318042cfe0b4cc28690aca819640acb4c006b02e46886ac6b46a81d72075e81d3e074a01d26073b819a9065c2e9318ac100dba43041b3c06cd5b9c29770e9b41aa80b494182c2340a4ac2bfe771301e3d068c0346b1002a0c8c106ff01e3e6b9006981cf606bac3a20065bc01a81a51a9068bc2d3c0acd41d6d075d51a06f820c1c3c0bc95adc3b3a0e9c828630b288193e005b81cb63cfe43b39002c869869c68c1a2d0b4e82e6e)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x419f90b5e02f75077ec2ffb2e400aa4a80ab06e4ab89c42b4ab42ac1801fad0a5805900295080106dfc1fb0954c62b05507ab01eae068e81ae80eca81b2d34406c9420b8ac31e814293b3b10e7e81dba0bb9c2883c3606dc500f0f42ebd1c3c3c5ea07b8c4ac9061a42afd0b4980501eab06e06f0bb992006d4aa89f02a4aa429c1b7c0b95308041fac3680b8a07961ea54e81183c324f00e0e4c84a953a041fbd951c60b041b6b5e40f0dc2eb70b7ac495d0e586c107af25d7186c1061842af50b3f802752a227e0a20a4d41b7507e982ff60bb881ba12e54a8107ac02f6807ab07d419ec0b8752804cd01bea009f49fc6ac98c2867078b81e2006a8402e5494106bf0036e94c1063f81ce342a951a040290c8410f0982a220670839ea0c292b0bd8819fd009d89e81eab76b6fb0a4a97cc19fe009e49e08f41b26984c62b0439e706ee829282ae067e42fe5009908e81d09dc9a09d49e468c1dc8f89a89988ec9e0a0ed072d1ff8197907c841df0075801d2c073ec3bac0f0881b3a06e0eda408051f02db00619692d94e810acc03a2c07a902f3c00a840204197106d9840f0a4c9ca0b7929cad86c106ef42a6007aac1bbf00a8726041d24069d01ead0b9f82f6e0e88dfc02f750bdc198c3af0001c49909c05f49c49bc9c82eb106d841ab00edb41ea20e8946070e01bed06be02fe5849320a042a3d069c81cb20ebb82920a7dc53a0419f0009808fc1ac8ec1b89b09848f45e89b81b361c1e6f0779c1d370748c1cf2a53b61b04bd5fd0196f0ee883bf80ebb51cc2da77ec0e3803a240bcd1fb41c2f06bc05069bc2a3a0c386906cf439ee0eda41ab600a7524043b3706fa02fe0001a08f01ac8e85dc9ac98c9b1fc83aeb0e2f83ba006ad4196d0f080bf82dbb06ed41bb7073f439ec0bd9c3ae106de401d4800106f9c2fed005d41cab6ad0eff8023a23226306806722f23322c23717426623b241f7406cc01cf0067d483ca06ce87ec1d7d076e5d0eccc3b3547b141d77066cc1f66075ec1d7f4f32e04bb076f4af8ae01e7926d0b8e53c81d662af2b506ac81d640edf41be10e8fd2c4ac8306cf02923009543604cb802310baa01b92fae3695281008b88fc8d89881909808dc5c08cc1b2c073b04141f70067c4b181b36643b2f1f706980bb037bb00c9755042e343819f5079c88079d06dc3a3a5310ede01aad005b08b08f41889808d09888c45b88d41cea06af1906ca0ba81b2aba5c63b0402994c0107db019ed1c025d4dc106cc540eca87c81a3b069dc1e64079dc1ba7079e82e9d4a013040e0c94b0036a114106a9c02a108810edc43a330089859c8ec8b81a6f00a9532041ba60bc84dd05c43b22141eb406edc3ab00bcfe1d2a4ac187a932a043b6d06afc3b64070901c3000eda54042d6d008d85888dc2e02faa66084a952a042a750ef807d90aa4c681008988c44fc8cc8d07f93281af90b890021d49010e8752805d4e586c11a60ef961fb6928107e801e65073d83be172a931a048743a91b042efd06ffc1ab41ee16b062ec2f220e5dddd82efa008a87ecc22b22c1fa1381ff1bf072d01a2806a981a750b9b25d718ac14eb0e3941e6306dcc1b770a7c4a947074e83b690e010bbc8d901af000a9430044ec3ae406ac01bf006fe403250d4100eda74043b2d06ed615298ac10eee03aa606ff038a70b7b001f01f427832e279301b6f076e801088019b50031e6066dc0081deb007fc8807a01dee077990078901e22182c745b20794e1081d30065b12b11ccb9c3bb30a2f001fc1fe1ff2201f512c1fd082acf0788c1d6173c06bf4e803aa0077945101e270bec81ded078856c41e13803ae27e60b1cc19af062842bad067f01e292a80a10c1ec1c72072d1cbc01f412b1ff381e2207581cec1afc0aeb01e202a806806df418fc6a5 0x1008e4c884acbc4cb4ca42af90602c2070ac29f10a1b02b34073b82ea7063d03ba4071e4032a32c2382ff2f00abe1f29cdc1a6f062a03077dc1df5081f64078bc1c7807d9c39ad071b83ba30ec8c1ced575063b03c2906ab4012932732b0629c1e301c28ea0aaac68c18e6063c818e8063ad5d01aac0f0a0023632832a75cd550aef01b310abd8807ab6d5318ec107dfc1a6c0850c28e86650639419620efac03282342fb2ec0abd018a407d801e2b071d039a90610edfc18e8073a403271253253230628c30aa9c2d7a063b819ef0639e9f71528106a9c01253253213230a3061f02c640b9fdcbc1cba066983c25081ab77eb77f0a38003242f72e812406ec41f350ebec3a730a6d01aa53b8061071903afa00bd81988bc48cc84484480c8cbf8195cb8b3038770bd8c1eae27800da544041a6500da8440436a0ca010e3d02fe623d283cb51c60f2c840c18770b5cc2ef10aa802cb606eb42e7a075d81db5072c4292a3a5a4d653a04f0a6bc1aa000bf0b84bf8becbac3f88a81a6107cd81c66076cc2aa30bfa01e7f06c8018be06a88197f72c003f4becbc0bf81de80e006be40369d441281cee0ed061cc9c81f340a1b4397d0ef0bfc4af4186500be4bc03e4af8bb8bdcbf1c98606fbc1bf90a6fc5e02b220bf9418e2076c01fb60718c1bed5a70bdc470f2bc286c0772002fa2262e52bd2f82ef0f82f62ed2fb7250a9541804015084410e1b21ea54a810f2b08d002a5510123906ca82fba076bc1af223a101bea06fd029ba1730abf568818bda7c654a041fb00a1981be772a951a042f6a0700f2a002f350bbd50f2944065d08c81ba056d378a4c653a0693714e810a6841a7200bc0bc4bb9be85c82c2f0acc0ac55a438e9d318ec10a18001fa2b90ed0ee2bd2e12b72ec0ee9c3a380aae81ff207da02c03bfa0e9b81be00beec2e150a010efe01c6a071981c6863f077a41d7f0e38438e20bfc81da687ba42a061e90ca811e500ba83a4d1f60ea2bd2b50a6941aa006de01fee06ef42a01e6f071941c360b7905bc1e63076cca075f2e3710e81623624067998942f29071942db30baa41afd0039caec7d0accb98ba42ab407c803969069a4026150c107be03abe0a0c83be4070cc3be76f90ecf8dfc3a7806bf019af068b42be367006ba4036e1441068a01a6c0b8b83abc0c02e30e52e50ef881c310ef94183c0630bad9cfc1b720eaee13714e81007bcad862aa0e32e0076b01d786ec7360eefc2fa906ecc2dbd0bfa03b360ee80206ab9ff4397a070bc02a50acd82ef90bbb82fa600ad0b8c380384b847b4ac01f7c070b41bb30bbb4183b0e0c03bac0edf01b2a00207afc008300ac4ae8af82f81baf07df01f7307de41a70701d2e007a4a84a901c0b0aaa4d941d61079901dec068a0cfc4cc3a652f300a8536054bc53650da53280402e95141070c41a3c1c187a0ae9419fdfc9543904027c2a30b82ab0779cce81a23078b41ee90eabd4854f01d3c077b41e29077bc036e9cc13bd0759c1e3e06ea8296707eec1a39068ecdac1e3807bbc39385301f6100150c8010710f1a03be2076ca1ee55281009e09ec1de353f0e8f019ff078ec29780a5bcdd8dec02af2b22a21bf2a6066741eb607ad01a62103b3f06bc81ee4081ba628d2fa0e29c1afd077883be852700ac4ac8a846f81af106fd0cec1cf487a532a041c286bb57f0c1afb0ef9802af2a32b01bc2ac2ae0b0681eb107acc1a3f06bb43b2f06cc9206ab018c33390f9064c41c27066b41c9ae84c8382406e890a94c68106cd89883c3a1af4a03c1ebe7e607ae888cc8c2ea006fe4182600ab82b8a84aa9807ac428760a5841b3b0bbb8207b841ebf541e23069801e2b) (cond (Nat.blt j 29) 0x41bbc0ae9c0086dc2e340043b807188010edc1c3e0073b20f70e50060f7076ec0143d81da80061b33a20e8980183d42fee0063a006fec018b069bc018ea82a2f0072ba0f0b8018ae43d380052b80f3840102a720050eb3a8a4c632a0400cea03a4393a0020e90a4f0036c1a637b3a236936a3792b20e93a7541b3506dc01e3f1c4071e81ca40a2fc306ce0386a0a3c41ea40ebf41d67071c82a6a076fc28630f0c82fb20bfc038a3077fc3bf90ecdc2bfc77f77e0dc543804036a1a40e73791a23673a0081ca20aead7b1306db8506ccc1e3d0ec942fbb0a9a0386e065acf9c1cf000abcdfcda4e84e8c68cd98d9d207088025d44c106e94a06db0306cc41e3b0adb840e1bdff02f730a4fc2065882a320e1b03af10f288037d3671a136e3640e437f37e17e2ad3a10adb5006dac025d50c108386d063f09bc1ee30ec841ba3201b2f078e41fa307c9c1f2907cfc1b2106c902f1eb0386600aacdf8df45fcd94d88da8decdc85f4dfce80e06da4c06e88706f80025d48c106cb41e370ada81b300e18828e907ebc3b750a4dca141a6600a8746041bb20f1f42ef40efd213194e810e7f42cbb07ed01e401d4c8010b7d819390ada82ee3064c5df81afc00de4dd8d805e4de05e85e0cf4d8cdf0a981b7d0097533041b630b306ca01e32079901f7c07c880366144106ee41f2500a97420455e4068d42076e438740eca01ab977906bf5dec192d06af403760708c2a260f1c01af707100a84cecdccdc4ce0dd4407bf01b24078b838390e5a41b27073a81b3f0954328041b01e3f07c9c1ef306ddc2b600ecadac29ed95281673570076d418ef064cc1b01c01af40f1cc3c70009f82d0ce45c4cf4dc02b3e181ea107888fd028a71fa07a9cfdc1ee307a9402ea118107aa00369d1015e71ea3bc3bd06cec1e6c0f0e03c290b900b85440419f0073a0287177ab8d954a04036816d36c36e36916b36a27936d0ace418428b542f07fbc1b354e4201e650629c4ac58c29d50e010be8c3c340bbd83bf500c9543043c3606bf41bf9077901fe00e2fc2de6062f02a2606c850c41cab10393f0e0cc1d42a43d20ba7d65b069cb186c13e36a56000ab36a167168274a87dc5b042e6137d2fa078c029418e100598cb8cb4cb0cc4ce4d9cda09c8594d992f439e70a0841c38202fe80f0b82fa806cc422f90bdfc1ebf0e0b88c81cb20ebf83bbd0bdc82e3006dec1c34064a81a2e064a41cf20f0a0032d36032c3631653382713650a70a0803c2d06cc060bf9c28a70be9c1dfe077e98941b61072b41cb147f0e0b430be9439ff27785a432a041beb074e0032a26f36336406cb8021d48811251310f0c29d7592c10f3d81cf067d1341bd13a322067bc016033d3260e0cc2e290afc83cf20b8a81b230f2e41df700cc8cc0cfcc98ca01c330708c28780a1c83c21b42c61b046081d760a7e41d41af40e4c86ec393306be41df300cf4c909a44f4cc02861070c01beb070c41ff8070bc2f696af072a41cba0e08c38250bdd02f2e0e6c429f90a7e01af30b98c40ebd4c85a732a04ed839f6072902f7c077c5eb8382cb75e64b041dfc00c80cdc39ba141e2506bf4033926513932c33a336070b4287206f9c29fe07fd01c2b06c843be230392d0bffc3821281df2077b81afc072846da1ea50a8185a942a04ec42fad0f3b039f10bddc3e9d6a50e811818ff72a941a05cea506810a2959c06d29f190e81a7dc43a042eb806ba002f80ecf4187f06bf02f2200cc08f1e8ea16d0ac10e28c39e900cacbd41c4c84bf48e8cb81bbc07fa41c20078c41af6071e82f3a0759829e90e1f41ae43f50b8a01c6e3640e0cc3be92e106ff81b77077dc3c2a0efe5cdc38a2 0x1003081b6f0040d50669001570a9f0010fac1c7800406512ca4d972a0400cb0bee400cf9c40bcdc00c798f90193d0032f10f5e800c6074c000c53e20f0b000dc0e2a40081ff000a50ea4f48b802ffa06ee01e75002343b6000e3bc3ba212081e776ac06ee8cc8af81fed00ea0eb0ba4ee463aa343fc844eed83bd06dbc1fee070983ca806fc4dc02ef707ef802a1d00106d082a6c0e2fc2f7c06ef81d380aea4393000edcea8b9ceb86e83f452cf3bb3b958196e070903ca60f2a293614a8106db01feb06cec1b60077a83c300719c1d370e2f4392e)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
