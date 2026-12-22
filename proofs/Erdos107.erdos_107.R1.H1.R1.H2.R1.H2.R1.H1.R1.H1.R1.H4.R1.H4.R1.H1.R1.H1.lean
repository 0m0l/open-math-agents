import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,true)],[(2493,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10096430047a437250e010e10764108042ffb2504241135853941b0402221ed1f12322381300790db8528041de14a586c10f00fd0753208050c9842c1008e08b48cc8846d02a61ce58ac10bb1be1200754308050d884281006bc7e88907c87dc7d48d48d07a08887f48a48bc6c02d42b83f6a62010fec658041e85e36a7b1ac1da8ec6b043d429002a195010f51b7c985319072d94c6410f51601230f6a7db65a07194c86410fda738046cdcea58a81007986e08a47e089c79c7b403f6e9410dba878041ac1b43c402a1d4810ac0fda758042b02bcb0fec648041ac3d769fb1ac10e60db974804029d8d010a7643804029d91010f7c9743190429cc86011a60a743280401aa1fb1761ae1e31b01bf1ef1f50a10a40e20e30a50a30e60e80e50e4503e03c09139327641a041e616590e810ebb87c64b045f04c50c9d86c10543208042a10ca010b5843961b042d401f31ed1e71b81a607a07e07f0a00a10fe0ae1200a2005b06846e87c87a47987b05b46dc69436ea62015570feda38043fb696010feda78043fb6a20100dba3204036e948100dba7204f1673490b30b40b50700b70710720730740750b1076cb86319042c45083981e449c1d81dc3d02903d81e0016317b1770b60b80bc07c0bb0db853806e17192c1006d078c68c6a8c142d82a297618e810bec9753190428001b11a21e11aa188109d8fec6a042969f6196811670f2006f869069c5d869971cf2018890f129b2cc34e005b46f86b468c5d46f46986943fb2ea0100dba80044e43fb2e20107d00ec96505f4b2e9cca4100a8736042a0c42011e0e590681643a1200c654507b1950641ec64109041d504201005d86ac4b05cc6946c058112b2e590a4113350190842010a96538072e508641221ce50ac1b87c65b0436e1ce01005b84905ac5c46a05f468c90753108043984c21e594e81ec6531906e9f196c10b70a75328047532641b072e590641005a46805d45945ec01d50d01875943b061d6592c10ac00b964504012b16417c0f717017616112f0650660670db8758041a32e1d8e41cb87619072e1d8a41cb87649041d8c4201772e58c6411c50b3cb8731906e1f18ec107e382821658ca810001d8c8012401691630ea1221645dd7c1b028c84201062853962b06e8f18ac17c3f614e01edc62190617719281004b43ec4f05894c9d86c1ec6321905bba5c63b04294c42010a532080614e586c1327610a072e584241004f84fc4cc4e449c4f448c2e83c83fb25e010fec98807261d8a41c987649041d884201cb962190429c1a82a1d4a010a875380402a1d5010fd8758042a150e01854962b06617192c1054210805906f3c9b97ec6b07b190c641ec64219054dd90a81282a14ca01985c43b041d90ca010a10039c29036e5ce010db97580725cc8641c9753290414c84201003f438048c2e03c003b19141b96ec4b06a3fb1a81065d87ec6b04026190410a86428043fb61601cb6421906176d9281002b83e02f81d02dc3b42f42b02d81d7261cc64107d00874360549cc428107e87db94a042a148201cb943190419a1650ca810677e1f6d0e81069002b83bc2e01dc29d50e01079a7db95a044879543a05ab95ec4b0400b30ea0660ad0a20b80a8c9875390401d50c010a8743807261d0641c987529041d484201987c65b041ac2a1cca0100a8734043f61ce012020c84201839652a07b1948641cb65219076ffb1a8187db65a0400710a1c98321904c9d506810a832080719504241327410a0400b33d919c2c00770680710b2381ec1c0f4d45403ea1d01a8db94a07261cc2415661f10ec15803ae51410fa73080555fad0c8641a7db43a07b10c8641dbfec4a0400a806c7400000fc10690a600000bf041bb2610c641cba87690403ea61010fa9658043ea10e010fa8738043ea1d601cba964906ea3192c1c987329061e590e81c987549041cc84201c643219041d50ca01007440372618101106700fdcb40404018c036e610100e06100db98204031f0db985804029d0db984804021b0db98380401990db982804011a00dcb9104000000df0540fdb9880400dd00986530401994f2e59524100500000af04150c420100000033c1000002f041d950e01005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x4e90da3b2a59241eca9429044b0284af803ac3b93b23ea3be3e437d3a13793af3e83650aa3819c1989c04f49cee1f29ac11f22b02b124c2e632a27d12a2231232240d20da9728041c04e84e44a84b803613bc3a537e3bb0adb8ca97a06e32a5681418064b8ca75a07a9d50a410f7839542a043d4033b3b606200a96130429bb729864100e804b4dd4db4ef0ce0ecc1f802a5d8411ededba7690524ee3190e8121cca586c10ba973807b2a5da412c1fba9cc8641edca76906e329ce8100d8cda4de4de0784af84ec36e10e010e00ba732807b29cc641b8ca74a0450e7ea74319042fc03aa5d4100a974204036333b3263a1832961b0436e0ca0112f305c5ceca610904c432a61b041bae3290e81dcae64b04036736c37436a33436d36337937f3a432000c9643047c019089089c7e87f42dd50e0116d32d1fa2b73290b616e0b726bea95319045aedf2a5681329eca961904497990c8641472a7992c100bdccfc3b0deccc8d84cecd90be0cb0df1d00da98407b6ea5a410fe074cba962904bf436a5d60100da97204694036e5d810da84380500dba858045bc31e1083dc7acbf47b04f8033c2ef0e70740ef2711280ec00cd4dc4cdcdc8ce0bb83d836a5ce010da97180512f4cba9639049884b8bd836a50e010f6cba9419072ea50a410097311043d425084201cba9319046e08f436a4ca01329410a041d01d4036732b3662e42eb0da8738048e0bb003343223272bf1ac00eca67048a36bfb2681dbfecaa0436a59601171ba9ec6b06a7fb1a810feba8804adc02fa2ea2b732c2ec2b833133733d1a10ec1a313600fdca5044a45b0372a620100ca967045a43a002a1d8c1eda87690403f6a1010fda838043f6a16010b11bb1be1fc1fd2803b2994187fec6a044884c43fb29e0100f8754043e1d4a0185a962a044ac3e148201ca7520904032a2bb32c3203262ee2f10a81b21b31b71b81b60af06a0c6acabc5fca1aa066062537641a0402ef2a52b932a3283242ee2f22fe2e80ad1b01b20651b31f11f21b11b51b607d287ac02590501cba961904019040c187a964a042a590e0185a964a0616a58e810874108047d1f181f43a47f01e42d8a07a00ba4ac0c84bfcb94c80ad0b989f0bd429069c6a5c0a51ab074407cc7d0a9c4a616590a810a7062272e5d5241cb97319072e5d06410a97528042a5d4e010a3527641a047b85a0214c820126500b80af0aacaf4bdc9ccad828c1b47a8481227e06b0db9728047c07c5ca590681739642a041b8d163087320804a325410a0402a12f22f02b62b92ba2e62b02b707517817a35d0e586c113d0fa07eba9c65b042a550e01b95c64b0436e54e01532961b0421d4ca014c21d0ca011e406f753961b0616a50e8108531080402ae4a16a5d2810ef08543280402e32bd27627227a2ab23e2a12b716916c1aa1ab16a587808905de0ea58a8183a972a043ec5ddf061839642a052085210806176e4a8100b972104b183e02150c2010085424050dc842812c61b4b97c64b04027c2332ac2761aa1ab00764300469c1d0842010a97438046cb97429046b802a7000009f049c08b48edb7219046ac9754962b04190680b1a3009dc9888a8a8c9b421d50e0107300875260421c84201cb9721904694036e5d01753962b05d52586c17001508401b75c64b045e402202a426723c23487a965a07b6a58641eda962907b6a59241070875962b046f022281e10691e20f71e30f6009f499c98c8f49cc8b89989f89849904888a43fc3e32ea5da410043211050ca586c10db9438043bc5383c439c3d83a03d47903a821cc42010a973280439dce590681009da1e590a8187a942a045a2ea7192c1008c07b48f08e08888d47b89c899c9b48981b028c2dc3fb2de010b806c0fda878041a43c4d0ea0fc0fd742cc02ea1dc100dba740436e1ca010e50db7538061e58ca810e60e7ba8c65b046a04bd31f30063213044c840edb75c94b043a039cf13e326410a04a24023022922c22e22f26622223b2611fa0e00053211044cc38001d94d810f00f10076541047b87 0x53b12b12dae5f29ac1b5ca64a06df2996812620db543804036dd501011892f51f52c12b11dd1ec6b839c5884a04a8bd45844d8896e32a5281322943a61b04aa8fd404b447c4784744ad1622261e613c2a912b32000643250488404a74e143d4a84b74bd3499ce32900ec64304ed0ed403a991c1fea431904577faa5da41128976a43b071baa52811a33680b936900c80c8830f72c03b2a5410ad076011a52e51f91fd2b92d128d1f10d08f8eb4eb09b4cc4d80994cd0ce8ce4cf89d8ce0fa0cb8d94cdc1e036a50a0136500a7654045e02d03b45f804b74a647b4664b64ab4b143200feca4042a4be8994bf0ecc743e3f7987632904a0aa3a714332c43b43a32a326379ec9421904c9802f72f906f0ee0a500eca9304047542c4ab4a54af0632108072e58ca413a126d00a9765048c42d42ea50e01011cd1dd1ed2992ad1850fd0ed28118d1d12a909928509c2d0fb50d0ea5c2f8684a6cf190a8134dcffa988641273843962b04cf4eb3ca62a04bfc3d8b887c2e5f196c12fd839742a04609754380402a5d8c10ed16a0ef0e60f50e1742a61b05d5298ac137200ff10fd284f88df910791ed00dba950554cff4781d011fd0b91f919cfe8d98019084c132736e2f532498754290508c99c9a003f746343a47b42b4641f33762e84243792651f42f32302f21f71ef011b0fd51e51891991a918d1d51ed0a8fd91bd0e4afc8a8b843fae620100eb963043faa620100ea9670403fb6801132068066062134fda97690402ea59c13cb80031d90c10f01a41a51a61a728ba8bf0188ce8798cef2e9886411cfbc83c3f810c8420136e3b21b11b0853a62b047b8aa83539642a04784aa86ec6c46dc6d4da4780042c4364623e93a6743962b04a989b06c878c6d00266272011acfa05883dc04314393f942e0e72b610bc09ccbdc021d0d01007431304042546642f3e243b4613ed4d72e71e32ea22f2612313ef1fd23222132f010910d50a9195198f84fd566dc7443633ee3a708af4bb08b804233e042d43943f3fc4654552ee2ef50cb06e0cb46b8ce4698cbcfa0f8869036ea0e010109d0850a1188fc918d0dd0f5a2ee2ef1e93353624c018c844198762190450f4cb94109042a50ca013b608ad8b9cba4c1ff13b2be010810f50c90e0fb4ae0f9082bd3e12e42bc10af87dc89003fb42143c43d3ff4314373ec4223f01e133032f33c261da506c124abc2a58ca01137006432004bd4ae4ec403194d412b7121ea58e81b87c43b048c4af47b4adccb0ac07e403f43f83e54363fb2a92b400dba9704ab0afc423c16b37312b3b216f0e113300fc8fe10ccf9cfe4f8cff10a06e0c9cc9841b21b43ba23c2ab1bb26e0c69c4f44d04d84dc02ea14011391bb2e300fc0036ea4011ad27300ba8700403f13ec3fe42f4234293f33a942d42e3be3f43f60fecb38049c86f49d03b81c82c88f83b403b2a5c106400c964704bfbb250c641876943b042f0ad4ad911ae2fd183c01cc2adf0b900ba97204ebc4c8a806c21eea568127e1b1eca9549049d09d42550420100ed0fe9090fa81c0707c071115597edc641904ea9ce9906811aa01088ec5085ab8ca63a046d3a98c86411b500ed8fccfe4fd20ca506c113f00a941306e5b292c1edca4190403743fa3a93753f93ee3f43ef3a233b0b3210804d0bfb3ca92a0474036e1c20126e879210a046fc02a484c1b96ca2b07b728864100f9cea7b729924100dca650402a59041edc6429044bc0)) (cond (Nat.blt j 4) 0x57d56fd5f03953ed40a80e70e644bf96a0e3a93a83ab2b7ecb9419046515149a09dd4fccb9d2ba0da832807f9904241ea64109047141ec1e83bd0b805e25fb5ea5f75bb5f15785ba5775fc5f00e23093a328acc3813d968ce90e9bb2d906413734f60e53b02f8642896914f4ca3a99086411234ee0ba6438041d90a83ad9077a7b643a06a2d90e810d1ed93734e26ea372de816cb8805e35f45f55f05be5b45ea5ad5bd0bb009643204defb2e50a4157a0760b74ed48d9d49942af71d739420a04fa54982ec2bc8c81a005ec5e65e55b65b95f256d5ba56c5af0740aa07f0780a706a0bc30029951413019d6295b81fc253220cc0d903882ad0841b405ea5b55ee5ae5e45b40b30db971804194dd8a93b2e4c6410db932804fb02c4bf53988d09bc361cca013230094322053dd3e405e45e85be5a85655645a70ad3614e407f4e752b36232937e0bb75ba64a04fe419405af5b55ac5e25e65bc5a65bb5b05630ab06e00e64350403a98dc170ba8db97a072e7b1ac14b66c1e41a5d3e30a82f433b4beecb654904372e9e017ea1ed96c17ccd0be29d6d92c12624bd521338a83b62b04dcc369d4e012a9339dafcb7a0405b65a05ba5375bb5a457a5a35b0573781fceec280bb12d92d42841c7b2e582412764f400a8732053e02a1cc201dafcb8a061d2582c13ad1fe739210a052cd3dd1a7b2e4864132da3db92a069f6e4a8147d00eda320429c84201434872961b053882a1c8201da7e65b0538401d08001e654209041d07ac05605a95a55785265685735255aa57e56957f56f075cb64319050ea6431904b06178eecb6219041ace9c1b0ae0ed52881b61ced8ac113f52f87ba64a048a36ebf9ac152f3b13b542818372ea201a87b64b0436a1d60146b4f2759432a052bc057a574573098066060071645a4057957356353457f52e57e4fa5670633ac1ed06450928fd9094da149508949c8854a404f956357857253356557e52d56257d0623ab1ec06409631080520962108072e7a9ac106000feba6041fc2803c7fa98c64100fcba2044ecb8769072e3992c13ed0604fc015bd5cd4cd4a14dd4e94f53c15a15a582ec46f46e68a0dcb83804c5002ea0c81291c13ed2d109cbac9fdce594a8183ba62a04ac0aacc9418418852e42e2ecb754904189180372dce0106207773b942a05a0159d5b13a14ad587b2e58a412ed1654a81ff994864127f1c056456853d52e52c52f53252853e5695314e528372e1e0100ba87204b27234c2ec1cfa21ee996813ea2e43e05d3c582ec1602ed953a61b05227a06e3b2e7996c12f0fe6541904ae5ca550681014f15814a949949d4d94d5480b98032ea1410dcb8580402ea1481ecb976904ad4cf7b2e5864126d690dfb2e59241ecb963904ab8025d5041ecb9549049b49b89bdd6590e81270fe64319049c72df992c1cb9e64b0616e98e812320dcb7580436e50a01ecba61907b2ea5a4175ba94a0650a986c1013f949d3f14b14b42d02d47c42cc03fb68810770cdcc7e4fc261f29ac1009e548d4a92912e53b13b93bd3fd3f94914a53c92941d4ae4dc0d0b400eca61076dfa9ac10771601ee13237f0db874804eb61e5942813a0987431904e9436dd0e0137d2b8b7ca64a05965a210a0594e906c112f12712e126b75ca4b04ba52992a92a2990c8641013953893c93e12b52d41a4ab4d903fb2d601fea65490403fa994106527f657fea642907f9908641303b9ca96a04813816f16e013992f92fd2d52980399514117333a2a533c065732a7996c10e72270e50e10acc95e64b04daee1f256c10800a80a7013812d53ad3951ad3985b8d0730064217040190c44137b1b5205a804e2 (cond (Nat.blt j 5) 0x10fed538043fb5ce01196f51ad7b7fae5da41daeb98a0757ae5281521a3d542a0406e26b06ed6b66ac6e847400954320402e551410095430042855bcbfecb969055b57f035d50e015fcd7eb95a053efae7f1ac1daecb8a07f194c64153b01a89af9ab1b8d8fd5a11a858cdfc36a1c2015662ee66d00962170519d2ad9a8006708067e6bf6a863b6a46b46a76ad6b36756ba6be00fecb40403fb2d8100ecb93046806845c868880fb13f07d07100feb95053a45845d03ec4e44d5c1e7206a05e1188036e5501787cb2d7a52c128213466243f6644e653d62a13901a81acd9f5addab59dd9919f9a998d1ab1a85ae05f12e05f4fa57c869436e506010096410072e7adac100eb643056bd6b83cc5e85a9043c2cebfb2d84241a73b61b057c4db902fa456c12a50ae9f72d68157c5e4535019d59b19bd9e58b10dc036e5c8100dc976052b8efd6a43ac4b43bcf990890d01fd6b17c109c3c4371d4e010f1379c75e94b076bfb1e81019bd9a59cd8998f90c52a8eed69450e71290eb3e23fe4304245a80854108054faa16d92c10da85380406326a66650dc8738056fcd843b61d2586c1c87e64b076bfb22810a74108051e14019ed9fd995a818fd9999d59b85912815eb2e7a5ac116500e9647045a7fa50c64162442442507e4270097413042881fcdf1ce5042810fa0e4018e57d99bd9a19819e99b99d59e45bc4f85802b55d018db3c2e836210a742242142433007b0a81670a007d0ae3311a30a30af3a70a7320804ccc066067767366663d66d66c6616375f4678061343d82e190fb13112e0fe0f213c3f047813d3a91760b713e0f000654300458951631641341663fe3ac113ec2e2e1f996c15a96215aa3fc5ff46006533246ddafeb8a04062a63963d5f06333fb4743a54a256f3e83e6065b75e64b05591d0a586c10dd4ed8ac156f3f747e3a95e20f00f1018bd7b0e9c2d14ece9b6bfade81a7db94a042ad6c0cea0e9d0a81019ad99d8d59858ad8bd8c5980d0ef1303e446c13137d16a0f313230f804d3f2e552413a0009653204800ea6530440e21341351380a2fcba62907f2e98e410f4019859959998b18958ec4a95855804b17b41cc4c0fb8fb421d4c2013ef066132068539410a04062b6286295f716ffe65319044b4df51ac066063c63562462a6206616366276290e40fa1220fbcb9fe6b044914e84983d9390ef97aff2ea5a4118019509c10096520045ec36e54a015e31250f93e4739541a043e4062e62063562f63a5b60f03bc5774bb4b40bd0f30e1ea65219043b83d04a8063362c5b362062d5b46216225f70bb0f10ee0fd0bc1e2605904943d4efc36e55201a95e64b04e3bc5bf18ea95a48c06806e04ecba7690449c36e9ce0142c018856bd8b98cd7f17ed8a17c989d313f0f00d59959ce9c3a4480ee83e0b3b95bc3fd0b60b90ad0720730b1a73b62b041cd0a4bb81f005ff5f65ad62c6306266315f06250f552c0e7443f8ee03d893b752f3aa5733a943136212f0fd0b70ab0f74b54fc06e0c1c42be9d6e52c10730742fc075017dd6ad7d18b97b988d8a98917d57f43d82d3b2d8c6410f23a642e0f333f12c383e83f42d403a990c106600ba633043882c829802e988c10f83b20cec6997992c10ad0b80b70eb0620b9016fd8918a17a17f97c98a57957b803b2e541203d4ebc7fc036e51010eb4270ec3384350ed5b20d8432804cf836d0ca014a987dc94a07b2d0c6414f0d8fcb4a0405fc6206215e75ef5f65b95e0 0x4a439210a05b94d3d4b55917f15cc70e672212653a5a273e83d972a060f6e4a81d97ec6b06e4b186c1fec61090407eb7bb7b57f17bf7727ac7aa7a67e87ea7f567b57d2235e26bf12b12c1c95275f632bca64319050e5842816220b32e40eb0610ec1ef6e357a6e56f26a8842961b05aa28f610a8162d6240e312316c52f16b270cba6109055d4b94f01ebdfc1ee5e91db19d02f95c84a5dec399cb44a95d839d6d83fdde5cf614a8101eddeb5da95d4025d0c8100b974505b9d5802a94f8285af42885ed15726ea72e56583d742a042b42d42cc07b27e57af7a97eb7b37bf0bc5710ff1200a9559bc7dc4d02f5ab02f93942dd4f82a01fc28028428835fd5ff0ea227da87619043a93b429028807b07ad7b17a77e377c76477e7787bc7e97bd66d1320bb6aa4e356f1f50a74c3f43f82d54f02981f41f81fc2819bcbed9d4ae12077503c9bb9506f6b167d6e644b009432304d803890d830899418499828828074eb0af01f9dd91380801ee5f9a1eea528185ba94a04a959b0bf81fb2a4c864107b0d87438065eea4e810a801df954bd36146c01db9ecde8de99df5ee5e9ddd1efdec9dc9e8598d5947ac1f490f30f40ab06d1ca0e86e42c4a02c5a812e54c81f01cc1d01d41d9994c34e2f62f166b5ea0d54328046e035d0ca010ee843910b041d8e561daa46c1388e3b6a44241669451e807a076877d7b37ad73476e7a176c7a67ac77763d2a80096422054f87904842a8ba99901d802d951410eb0ec0a363d0085434042fdaef63ae52816d9f59a5ac99d92bd4a01c81a41a81ac1b0036e508100d954504036e55812e90d5430805a0e29843219043fb54a015ba00d8522058f72d8c8241148a840ba962805732d0dba8480401528c07a973c77dba8761906a1ed8ec16671bc141b92a807a077a4f57797a67207393e76675b600eba90041d062663bd63262d3e56650eca988046e6165cca81ca973190763aa5e8101d913bc02e151c126c843ba1b058ca842c1edba1090406f677b76e73f4ea6f56622fd566876ba2b06ea1d8a4123a0d84308047d616ea128184a963a0610e886c146eedba21905690073576776d6ee73b7314f90a91295f717f0c663b536210a054f4b4b707b01ce5cbc0150c8814ad0d85328041e0076873276c76272c7365f20b706062f4684e12c3fb5d601d7eb94a0435d042010074311053c05d94c51c854e266406f46d06e0097430043614c201437610a041c12b0076072472e7396e14b975eb94a05d76e52814ea07a00b96470579c025d4c81009753004361d4e0100d7532065f9d4e81975b64b052b81a803ae5d81daeb97a0763ae5e8106b0eb7538045f03fb60e0117975a964a060f550a8117567742f408a006f36f772872972f6af6fd7346e84a46b06e45f65b55b817587db95a052c41b13f9af86c4937506d4ff4fb42d281897f13e9590b00d8732053f179fb6e986416ba56c85ba64a048cc06ee6f872472a72f6e36ab6bb4b60640655b413c0790096412041bd55f0feb9619050a0c1ad3e900da872056b56c03fb61e014f66b657bd8eb95a053d93c836150e015f24f04f35be0a36b20dc85380509b2a150641a94321906172a5281feca969043b2a1e0101bd1bad9f9c89bf5ad9b85bddc852a576169c4bca4d4d54da976e52816350a54308042950ca0100a5434058c53a939968979d6f57a56cd1dc2a14c2015f8537610a072e5d864101ac1afdb8dbbdbd59d9ab9be9b81aa9ae5be5bb1284f415fc49d4a1866ba8db95a042a10c2015255e64e447e85db94a057817d5a816ad7996b13850c803614d0100d8532055b40361cc01))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x10aa27006706826712d19a9c5101832796b5df2df190e81b7c653a04fe0bac28c4a45e5b899a19980064b419270648418f5063a018eb063f018a8063c829c9b49904a9c7b87b90a87f47f5060bdb38995aa0b0790dc975804032e5c410626a20636bf0db75280436dd42016a1759632a043bc1825fe63219044c15bb61f98ec10db732805ab2dcf186c1001923063f4187e063ac18e10648418f7062d8036614410d95438058d18d41f1fa1fa47e1fbdfc40361d5c1238101e8980182206806706d6dfe86fd0d19a06859743a046c46e1ee54e5d0a8122212707007747c0018ec063f418f70639818fb0638418bb063c41878062c818b0062b018e50787e47e507723d7ff0652cc57a060d599c01d94c813e62b96c182a2320e0441a5bfdbeee5f18ac1212adfe11ce50f18ac1077953c62b0559ee3b2528107700feb84047b83fa14e0185ec94a040062e418f2063d018bc062c818e8063b818a9062e01b88d090617f600fec6507b61d8e4163c3bc4489818203e1009542705df3fb18c6415d9d1be9bed8b47e447b10f96fd942c61b04ba763b2528101eb460018ec0629c18b0062ec1988b03725d201d8ec97a057ebfb2586410018b0062b018a6062f0187b007543205baa5d7192c16e5009752206e5f18ec1527610a0458590018e2062a818a0062d8183d061d5c22275ea5f90a2480eb17c6270954308040250c081557cc36e4c2012a3b93c62b054a50c28109321080526e67eb001876062e418360628818bb061fc18a3061b81879062bc18a0ed8761904f942d98b541fa55e85ef3fb18864163fb94c62b055b9509d86c10097431043725ce01fec976904025d0cc100974260761fa9ac12a4b9ca64a05fa0032984c1743a61b0476b85eb095432804b8def3617992c15bf2e00d85208049bee4f186c1529310a040061cc187506288183b060fc1837061b418700608c187c061981868062a17dc187b062981822fed87690479c6fbb61d8a4176d76e7a800cb643050cde89f99ce214e5cac14e36be5be5b75b8953c61b0763b2568117913b6bb85ba74a054e4842810a82ed6b11bb0da8658047e002a1d8411f65ba4e32fb6216ae001871061b0187b061dc183b06185fe018644fa3a80617ab1bd1b41ac06b20aeb9f64b05dd59eddd97cc85327040c1824196a0ab3e99086410018794e174abc1820001861061e018232f96fc0d87528040061c4183e060ec187506098183c061d9fc8186a7f15e6060fc1835061ac6999d8e89bfeb941905d0e506c10b4feb9429054a9db9db6e7b1928106406300cb94504032d90416bd1b11a876e7f97b27244d8e84c9ba17e0361cc201875942b04ca5b94ae9ce5842811f37aa2fb06efeb6109041d8ae802e984c167d1a75272ea2e92fa83a942a057e19ed1936eb992c1dbae65b07b6e98241952a61b060ee90a810ba543805506982c1228a42c61b048a2e57292c1001828060c1ef12f8db361f992c16d5dd7d0ca5d4e50ac1f64321905cec0060c5fc8183b060dc1825060f1fec182117d1745e36e123626907366a785b05dd8f1cdca56d6c56270e60db430805b6bf1467681c361d4201064759610a040060b5fb9fdc18337b47fd5daf56fc9941bda173199988c85e45c0195d6455be233234d8ecb4a0763b19281b43c61b05f001829060bc18337f97f37e4060d1ec018287fd4c1ad61646345656b95bb26116ffc6431907ae7e9ac1fa6431907fae58a412b600eb96507fad886415a67291201630ed16f1663bf72c7b77705a75f873db92a05789a944f0906d0ef2ac529874962b04aa18d9ac0aa95e0888ae859550a586c1943a62b04ae60e950a81066ba5c64b07faea5a41d7eba5a0407eed87e65b0763b2de8157757f0018217e777e7e16441326225335a90f80ec72f53a08743080569c6763feb921904701f91ed5fa1ef98b425650a912906c72501ec1fe5f8df9dde9ef5ff5fcd6944cc4d1a8c8ac4fc3fb662015e9 (cond (Nat.blt j 8) 0x10ef06084ed01dc4b0481bcdbd048419db4fa4bc0dcba58041f4032ea44100dca95041f03803ec19736e11bc06912043fb19524113f4ae063ce1ce586c12f2064981a0372a1e01a7db93a04b4770fa832804ec018a80eda758069d6d8ec1063b019320c3a87e83f2a17d92c17a50659de99e9c0069941a6b7e0cb964090402e590c10a5fedb649041963a8db65a040068b81a60069981a2a068c419e7067fc1a39068c01a6b068ed900b963704b9418e50fb065413a92063ac7f418e40669c192aa53b61b0402a14d013e1a85c64b052fc02d9054106f067b418e507007f0da53280654b106c1daec95a040068d819f2066f81a28068841a62068c9380036e4d010db31080402e0c5c1062dc18e64f800db8720402ea1cc1062f87c02ec18b7065e818a80bc0085311041820a8db93a0402e14501067843b6a1e01fcb85490418bb7f2ea810b432d0019ee067981a31068ac19fb067b01a26067d41a2a067f11641f42e1eb8193067e133616e02a4db83980250c54100c943005aadab32e4c864100b9635045d40258c0810b82dee429cc42010073102061f6e4e81ba7c63b04361c42010d7f818274e5ba8c43b042a41876021ea5868187a941a0419ac7b674f0019f7067ec032584c100732110448c372dca0100cba750402e9c88172a941a05caa586817ae066902a81e00066dc19b5066f8197a067bc19f4067e819b3067fc19af067cc19e5329610a04194281dd818f86660fb063e4cd88a02b9ae01c4024c84c10096210045941901959cd9d04ac32ea6201060b01ac187fb1902410a400c642704031905c137fb2592415fdb8ec93a04032904c1932a41b0437b7061b8185d6ea4e81061e93881883c5dec0066d419b8762066c419e769b0096322058ca906c1768063a98e03b418eb329651a05ca81c037773d072645c94186e7240ba653805149300197d066cc19ed066c019e1067a019e2728060a0ca5902810619e1ee98e81532640b0528c3fae1e01009532004032e1541feb964906e5710ac1b53c61b0403ae55010eb5328040065c419a706681cc419b6060e5da4fdd1f1cee906812aeedba40906e57186c1651a40b04ca544281001973066801971066ac19b0065ac19a1066ec197a009854105cfde7c024c85410096317058bd8d9bb106ed3bb6ee11fcdbcc9acaa5912e4bb6ef0ed832804193e2a500d8734040065d0197a065a419aa066d41965065edce9968bfdef9de12e0182f127875963b0449c183b2dcee9868187ba93a05ce80065a41961065d8192c066b019a6721065c01965065b419a5065dcba418731bb0612fb00ba94205f852062adcd54559a837250601932c61b058958982f7b6e99241ba6c61b07fb6e9a415be625932a61b04ca5906814ceb1af4585af9afc02a54d4121ec617724e8185ba43a045a818ac468ec9f64b0763b24e81b83c61b04360c42010019310659c19757bc6bc7bd753941b050e5add5e8006594197a0659019a0065fc196d065d0193e064cc192f065cc197e063e9bbe61d842417232b6061806a0e0094215040250c8017a7636006310007fb18c241cb97649052b82dc025cc8817a0fec641906d93186c1a64c61b05aa5af9aa9b881e0ca5d06816aa4f27af061a8994bb4fc9be1e956e84b82e9d0e01741a60b0400649c193f064e819716e1065ac19300659419700659819360659c032d84c177e44025905c16f63696f5063e9ab4dacda9fcc9e44ec4e43b61d601061d0187bfedb76905a959f9d0ed86c176c0dcb74807f2e5da41b97c61b07b7f2d281329710a043b50ca0143dc61a050f6dc681fedc60906dc7182c100192a0648019362762dba2e53186c15fa080064f81934064a018fe10183a4bccb9760905505d82c100192a064f018ec064901931063ec1930062ddab01925a6541090418707b366e00cb653052d4025d50c1060cdab5684fd0187837a3b766b76a0f20f30f60f7001920064b418f73f62f7329541a06e7194e8136b0018fd064d8192a063d018fe062c440b02760b17fd060e01f8191e892c01c65d718ac163f6a8061c65f194a811303ea001933064b41927063b818f10648818ae063e018fa1d70ad27326a1300ae7fa060d41ec1856c01fc8241a9aa81ad0c2dd318ac167d0ce85db73a058f59ad0e59a50f1b944b00063dc18eb064a81924063b818ff064c018f4063e018f5 0x100b910307fb6c4241001b24067ec1a2287db63a07b7f2e281225001b7206ce81b7106d981b6c06c9c1b3606bbd8c819fa067fc1ab00c197d0e3068c99b81a3300a874404197e065f4006dc019f8065e81af906aa41979001b6e06bf81ae9062f81b6906d901b6206d8c1aea06cb42a8197f0ab066f819f2067d5398025cc5410608c19a20f00740e74a50c484c2d398f402f02981cd7acb9418fb069ad6882a5042017b41fc061e8006d801b2a062ec1ae606cfc1b6b06bfc1ae706ce419bb067bc1c87f938c3b818691330a7065f0186f06998614187a097a418657f30f5068ac18bd061e54068f01878069cc1a72001ae606ce2ea150a414e2ba87319041a39069bc1876061d40062dc1ae206cd41b2c06cec1b87e83a81865065f028c19780a4061f82a98c418615bf5e54e0001b25062d81ae106cb01b3406ce81b2b06b8818640a2065dc28c1a610659819e0062858c16faa76d92814be87db64a04187e5e2060f9fb01875062f4187c0698818ea001b3806c881af306d8c18b306cf81b2906afc1b280679c7d819ea0619c1a3e0658c2e7fb6d8641fedb62907fb6d824100b9613061ced86c100b96230402e580c1061b418ae068b44066d81877062d58981a3a32a7a47a1f719281061a41875061cd0ca582c1001aed4b1067e41f03b614e010619c19f10619bf190864106190006ac41b2406bfc1afc06be418a606bf8031950c100cb65704032d51c106681a065a03ec1bc19640700629c1abe066d418b1cb43219041abc066b08062e9a739651a041e43062ec2069e029c295006684006be01afe38dec19a00a3001b2a061fc1b2506bf4388a0e3fedc4190436d94e01b65c41b04006cac1affa87b43b041ab15a806ab8006bc81aec06bf81aef06bfc1aee06ca41a62061d818306a4060b01872061f41ab406acc18a714182db97c43b0418b0edc4319041aaea96dc4b04006bb81abd06bcc1aed061d4187900987310418ad301a6ecb6541907f1950641069a41e0006bd81aea06b8037190e01066e6a7719281060cc183d060d018a52e3060d418a687a943a04a9018350e87328061fae5681001a7606bd4186b06bc41aeb06abc1ae1069dc1aba06bc003b6a1010ed873804192e1ad503855064a818a10684d247b73f9ac10f31019ad060cce52b067c819f37ae060c49c018ad52d1c2068e8182e760060b41826060b07846e0006b9c1ae506bac1aec06ad81ae000cb62304032588c1060d54e15cc18270628d2dc18282acedfcb7a04182823e0ed753804f84ec41867001ae206ae81ae006aec1ab1069b81ae6b65c64b043b07bedd718ac1061b0032dd5411ec068b01863b52c61b05cd8ef14bc02e548c1068bd5ae0ea54a817fe001a6606b94183b06b841ab706ad01a6706b801abf06ba8192068031d84c1fedc65907fb719241fedc629045ec3b6a0e0100edba50418f60eda98805c63f1eb661097210804183fb72c61b041877a9db72a04197c0a92108041a222e9a83b92b04182053d0618c006ae0182e06ad01aa4069f41ab3172253cc4348d82a4c4201773a9db73a053bc6e94001aa5068dc1a6f06a801a7a06ac01aba20197b7e4066e41d94ca014ca7f67eb09fc5fcc19b57e016211f88006a9c1829062b41a2087dc65a04e3f5001aac06a9418277bb7bc06080186006890928b06984d300069a81a7f068c81a7506ab01ab506aac1aa4060980150c98106698014c8581065d1ef419b2343b72e5486413a17ea7ec066b87c04ededdeec4f0afedc61906a5f71ac17ed009743505ed5fe401d0c881067f01a39cb6410907f19042410db643807b6ff1ac1001aa47fa06a801aa506aa41a7f00cb97504025d84c100fedc504efc4ec4dc0319054112a7607ef12b133062c72dd042415a3001a6c069c81a7f069e41a3c069d01a3a069e01a63069801a6a07f0a76fb3bc1340f71350726cd16b0eb126065f8197f7fc6ec00c9735046801b938d4848076060ac19e21a13f24e4a8dc97a04369cca014a3daecb7a06a2d94e810eda85806a16d8ec13f67b8603f818fc7b4001a64069a81a32068e01a70068d01a2c069b01a61069dc1a3f069f01a62068c01a71068ec1a81ad4858f01965)) (cond (Nat.blt j 10) 0x10698d9ec1ba0542610b04197f062ac0070bc1c380718019ba070a41c32070fc1c22067bc1b7106fd018681341bf1e0069fa9f71968106df41f41f818a9001c31070d01c670709c1bf8070f81c69070f41c631e1b96c41b043b1cb05f81a731c1ba106c981a2ea5db93a041ae706bb5b981aef5a2069e46d44e43d4be61db712c112b0076414041bee06b91cb8006efc1c63071901c29070e01c3e06cac1823876932b05b9c8c08c40070801c60070d81a6c9743219055981a60001c2806fd41c2506fdc1c3f06ff81c2d070d01c3a06ee88b9b91ffc1b2806b801a6b4b113c06da81a292325579cbc81b3a1eb1c032d91c106fa04b5ca1c9021346be068e818e41ec066fc006fb41c23070e01c32070f41bfc22c6e27fd06c981a275e51e906af81ae400b873504182675a963a05aec7a48855dc1ba6cb83219040070881be906f941c29070b81c3406ae83721d60106afc1aba062da1f190e810698418ba5b50818215226b71e5068d15cd6d95bc0070901be6070a81bff06ec41c284a206adc1abd06981be2e17992c13b206adc02a619810c19e66b36766b41e2068c418bafeda869055916fc19b23b8001bf107099ed1ac018bf064b019e0066e0196c001bfa070c01bff06f941c2c0709819a106eb01a3d068f32e5d8e412b80763208042dcc064e019f633206dcb9753906e5f292c106ab4783290c8641068d1f00b9735044925ee90e811f806e8b6ebb12c10a93208076dbb12c1068e2a76d8e81a97b63b0418ae001bea06fe41c2406f9c1abf0c192800975340419ab77e069f819f9001be706fa81c2106ee81be006ff01bb406df4197206fac1bf706f841abd005321505cd85e41a2d068b019a64e2064d8c069b81935065a9df0196e0d9743805df5df8dac197c0618019b506dacad36dff9ac16d08d580ba01a303b806194ef02e9d4e01a75c64b0767b29e81feca61907fb295241532a61b05d52986c1b9ca53a04b858b0006efc1bbc06fc41bec06dc41bb406ea01bf5065981beb06ef89f89067f81a760973108047c4196c72a06885fcc1b7f0609c18f2062f072c1a267eefca976904183eedbfcab0418b33f727d3fbdbaec6b04997ba65a0418f4ca65419041b3a001bb406eb81bea06da81bee06fbc1bb706f901ba727709732080419f6069b92bc19230eb065cc4ac913e06ae41b2e063d41a7206ce5da41b38c654219072e550641060b0006df41bea06f80a8843ef52c275066ecfcc18250d975380418eda97b65b042e8006f9ffb6a5a411b106084196b001be706d841be57848c19fb0ed1360be001bad06ee81bae06ee44f41a32063e5d8018f8762063dc1961663a8b753a04006ddc1bb8067b0b981b6d064b0006f841be206ef41ba106f8c1b7606ee01bb74419ea40226506a9019ed060a8306af05941ab868b95f80192b001bb606f801ba0066a41aa26ab4e706af0006f801bae064c01b3b06efc1ba606f841b7f06ed41bb60fc067c43f51493068139060a01aa1067ac1aba00ba97706e9cc86410eda73804036a1c412458018f70ff067c544e47ba5f2e54c641753c61b040254c881a8dc75a057b6e7190e81b9c743a041839dc7e64b040064901b2f06ea01b6406ecc3c019e5632067e81938067a418f00fe001bb306ed01bae06ea0192306cb81b7c06e841ba706ec81b780ef06790193800976430419ba0064211041a7a987321904021d8d41007632205b8418ec3230064322043fd896a56d92c10a95328042524629064bcf9818e8062f00063e81b7306eac1ba906e941ba006d801b6906dfc1b6f06dc01b3e063a0398183712d06ca109179ea1f71ac1069a99b403b718c1edc6319041a69edc61090419ebb95c63b0419b312256a066c96e81af62fd06ad0bf81ab506acc006e941b7906dfc1ba408196c2270699819af12e06af81ae352106bc4006e8c1b7806da01b62069b43104c420f5066a4192c5360629c1ab2069f9890006cc81ba206ce01b6706df41b3606dc01b7706e841b6106e8c18f200a98710402a1d40112e0689d9f769d0c6414002a5d181066add8419ac06ab41a6006000b961507f2e5864147c066bc3b694a016802a14881068ab2d8c8641181ab8068e81a2247f201a7322c732910b061db6c6c1 (cond (Nat.blt j 11) 0x41e2d4f0001e3406a84006eb5cb40078b15d40078d9cbc0078d41e2f2bf001e34078b818fe001e332fa001e3106e9fb6dd8641001e2f00b7613040078c81e28739001e313ab001e32579001e31072e40078c1aa40078bc6cc006df7b6e94641001dea0db9518040077a86bc0077c86d80077c401d94501001dfb2f8001dfa068ac006dcfb6e90641001df606c980077d819fe001b6fedb6419040077aff2d90641001df6077c01c7b001def22f001de12f8001de007798bd80076fc8a00077b3b728c641001de906be00077a49b4006d8bb6d8c641001deb077941c7d001df0077be61d8c641001de2233001da006efc0076e41bbf001db40765318040076b7fb10c641001dab076f0b800076a81dba073d00076a72a50c641001da7ed74319040076972dd0c641001da306f880076881977001da1674001da0062980075fd6a00075f81cac001d7d076981830001d7c5a7001d7b060bc0075e97840075e41dafb964319040075dc0190c541001d750064313040075cc18e1001da3fedc2190400768419ba001afa638001d7e06c800075f81c60001af7edb6219040076801d7a071b80076941da4065940075e0bc40075c01ce7001af1edb4219040075d01bf4001d6c072940074c661508641001d63f654219040075846b400758299508641001d6b364001d631fd001d280f8001d295e5001d370043216040074d41af5001d2e0db9708040073f41978001d62edca60904006ae94900075901d3efcb9609040075a2ea1d8241001cf50db8508040074e7b7290241001d3c074d8bcc0074a59840074a01aa5001d2706ca40074980150c081001d36074c32e588241001d2ecb94209040073b6610c8241001cfe06d840074abb7284241001aa25b8001d271ac001d2b074941bf2001d30074bcec8007493b7104241001d21063b80073e49f80073c81c76001cf13ef001cee0d93108040073b09a80073ace900073a81b6f001ce92f4001ce812e001ce706aa4007398298c4201001ce47a3001ce30863108040073841ba7001ce00063102040072f81bb6001cbd0953108040072ec1a30001cba06db80071bc8d00071b88c00071b41a67001c6c0a62108040071a9dd00071a41bb5001c6800621020400719801884001001c640952108040071881a29001c610708800718001484081001c3e065e40070f421084201001c3b068ac0070e81b31001c3906eb80070e001084081001c360042100040070d01b6c001c3306fe40070c81c3f001c3106ecc0070c01865001c790032106040070b400c84101001c67071e41cb0072a81c690718c1c3f071c01c72072bc1ca4071b81ca3071e01b41b780098621040218c9c1328631a0401d8c44141906e981ba5064884c00260c841278008632005ff018ad06fb0188d975321905006b8c1b7306cb0b5d0ad5f4196462206ef41b23070bc2f6994c8641066f3254c86410dcfdd804daea15064126f57d1c0071fc1c79071b41c7a067d002a184c112852e329968157a063948b7f2a186410c2bc9ac1a7cba8c95b040071bd7815d4ee0ffc0071a01c7f070fc1c7d071cc1c79070c81c2e070f41c61070d81c7e0719e614c864106ae01f49b07d9d88021d84c10086516041861249841be606ef8306bfc82bb6a146415b606da0b001c74071e41c3c070e01c6e0053213041af806bf41af7060e802594c0106bc949904281066adafc791ce548281001c75070f81c60071cc1c6f071a41c24070cc1c2c071d01c3c071a81c3d23a06efc1aaf1ed0f91ab007651604bd81a7f065b019b506bdc1ba6007541404906afc406a98786a371968106cff2e15064106ca43fc4e40070d01c6f070e01c2e070dc1c64067d07ec1ba35f70b50668c381699ce550a816b7067d4406b8d9f40071b81c6c071b41c2c070d41c6207094798bc19e8196a06fd019f4fda961905ad5ad01ae1 0x42877759310a0400a1d5ca4c42810028730609800a0a1d648428100282606bd800a094182b002824062b400a1b41fb3002822537210a0400a0801dec001fff0a1ad51884281001ffd064c4007ff01e6c0028755f9001dee00fedb5040077b16e000a0dd88c00a0e41c6700283806fec00a0dc1c6900286c5fe00282607af000a1a41af3002826061e000a1941bfb001fed06ff0007fb16b8007fac1cf6001fea063b4007fa41d35001fe8079f800a1801aac00282a073d800a0a41de2002828066ec00a0f578000a0f0032e5cc1001ff562800283806bf400a0d402e61d810028614e10028364b900282d00fcb650400a0ac0372d841002831fedca69040076a5abc00a098032e984100282600fc9650400a0901e7c00282e0a0a0196b002822073e800a0b01bbf00282b00ba9620400a0a01d7e6e2001d7d071cc00a0adde800a0a828206e2002829437002828076b400a09c1b7c0028287a200282700d87630400a0940361d841002823073b000a0881f7f002821073a4007fcd694007ef41965001fbc00db95204007fc0032e5541001fee00cb95304007e9c036e1481001fe906adc007ea002a61441001fe606b84007eb5b9c007ebc1eeb001f7f079d8007e880261d441001fba6b3001fae00e965004007eb01caa001fab0ba965804007ea402a59501001fa500d865404007e8dd94007e881db3001faa06ca8007ea4029d9401001fb3fedca4904007de819b5001faf76a001f78076e4007eb93c400749d5ac007e90032d9141001fa2731001fa906f90007489898007e856ec007e801c2e001faa07e93f2e59241001fa8061b0007e9c1e31001fa653e001fa400b764704007e9c1f7d630001fa63f6001fa7078c4007e9aea1d9241001f79edca549040073c7b6e95241001f355e6001f7307284007df41f25001f64525001f6307dc7b7195241001f6107798007d801ce8edb654904007d901f3efcb654904007cf1efc007cec02d95041001f39fca654904007cdc19a0001f3600a654304007cd002995041001f32008654104007cc01d26001ef700db83204007ce419f3001efc00a983104007cd819f5001f20078ec007bc01db8001ef743c001caeedba63904007bd002618c41001f3907cbccac007ce81de1001f39ba8763904007cdcea0007bc437254e01001ef2071a0007af8182b001ee1075b0007ba002614c41001f23321001ef00d9653804007bb81d7f001eed009653404007bac18bf001ee80a8653804007b9802194d81001eed0a7653804007bac1cbe001eea626001ebb072fc007af41ca5001ead06db0007bcbb7190e41001ef507bbf2e590e41001ee1068c0007b8036950e01001ebe6b2001ebd7f7001ebc5f4001ebb07094007ae81826001eb90609c007ae1f9c007adc1dbc001eb6739001eb5008543004007acc1823001eb2077f0007ac41a65001eb0070ec007abc1d68001eae620001ead077f4007aac01950dc1001eaa061ac0079fc1beb001e6f071cc007ab0fa4007acfb7298a41001c2bedba62904007aa7fb258a41001eb237b001eb507aaf2e5d8a41001eb5074f8007ad1cf0007acc1eb2075e00079b437254a01001e6e061d00078f81c73001e670098521040079b836594a01001e6c0096522040079c401d94981001e7bedca42904006fcfb6e90a41001e60065c40079d41bee001e7fc987429040079e01e72073bc0079c72e550a41001e7a067fc0079841e67cb65429040078ff29950a41001e3d060e00078cc18a9001e2d1ea001e67cb97329040079ac1e650678c0079932e54ca41001e373b4001e3576e001e345e0001e3306ea00078c81df4001e313b4001e306f9001e3cfedca1904006ed3fb6e8641001e21061d40078dcec0006ec0bfc0)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x107ea8aa80090bd9f88a55d138d39179cfb8c348667062f405a53ab353e88b15dd098cc4bc4ca1506814e132433b4bf142d01dbbc9754190429bd4f91a53e0252cffb5d864175db64a05ff806680a6a8c812f400fb4a92a11b7074bff2a586412793c1fe72a100afc28a175dc64a0428677f97f8005a56ecf8d4c9842c16643a0328641a053b8880fe9a995915e41c2966a4ad1a6069a10881bb23a200da832060cae86c1ba83219042825832a61b049c01fbe2784a85b309ad0297f068bc9ec2879101cfd1405744b14ad2f463c97542190428770854208041cfa642a10b0400a0bdbb400a9b372bf9ac1002a7a074e400a0ac1831002ab506fd400aae2e5ff1ac1002aadedcfa6b0400a097b6fe9ac1002aa3ec9fa6b0400aab02aa6cb9fa6b0400aac361fe9ac1002aa3dcaec6b04007fedae800aa901ffadb7ec6b0400aa9c1ab0002aa60a5e400aa96a5fb1ac1002aa50a69c00aa92e1fb1ac1002aa2a87ec6b0400aa8019f0002a7d7ee002a7e6f5002a7da87db6b0400a9e42a6f076bc00a9e81eb2001fe8edbf65b04007f981a2f002a6a077c000a9d029b2001fe3edbf64b0400a99b2e7d92c1001fbf667001fbe668002a680a5b8007ef01a24002a616b7002a3fb97cb4b0400a98c2a3d079b800a8f01a27002a3b07ebc00a8e81f79002a65876ba4b0400a98e1daa52c1002a600a39000a8d2e5728ec1002a32065ec00a8c5ae000a7be61718ec1002a2e732002a330a8b6e5b10ec1002a2bb95c43b0400a8d61daa4ec1002a330a8c81e2a002a32876dc2b0400a8a82a24078f400a88ee5728ac1002a21b94ca2b0400a7fc19310029feb95c62b0400a7f019710029be983c62b0400a8941aac002a24876a92b0400a6d4197f002a2007e8800a7fc19f40029b20a3b400a7f41fe70029b00a2c400a6c41d740029fb0a7ea1da50ac10029f8066ac00a7dc286d0029aa853942b0400a7bc29e9b96ca1b0400a79ee53286c10029e5b93ca1b0400a6ce50f286c10029e1b92ca1b0400a6fc18ab0029be0658400a6b419b40029bc067c000a78429bb5a00029bab95c41b0400a6c5ae000a6dee53106c10029b5b93c41b0400a6cee4b106c10029b70a6c6e5b086c10029bb876ba1b0400a6e419ff0029b8876a61b0400a5e81cf1002979064a000a6d21da906c1002976643a41b0400a6c21da8c6c10029ae876a21b0400a5cd952886c100296e643a21b0400a69dcc400a4e8286600296a0a4ec1fb300296907ad400a4dc1f6900293a077e400a68829a1876951b0400a680297f0759400a5fa1ce506c100293007cfc00a5f0297b876921b0400a585509906c100293f542621b0400a4f5952842c100293b529002964edfb98a0400a5881aa100296306de800a4a9bb400a4b01baa00296d87fca6a0400a5ae1fb29a8100296987dca6a04007adb6fb2968100293806ad000a3fe1f725681002920069a400a3fc28740028fe97db95a0400a3f01a2b002931b9ca75a0400a4bee72996810028fb07ad800a3d81aea0028f50a18c00a3d01a350028f3068f800a3c819f1002927b9ca74a0400a49418a20028ee6bb0028ed4e90028ec85db93a0400a4814d400a3fdfd400a3fae7290e810028fc5720028fb5700028e80a4941fa00028e7749653a0400a2d818250029210a2a000a2d01f290028e80a3fc28340028e70a2ca16550e810028e5759543a0400a38dd2550e810028ec83dcb2a0400a2d41e3a0028b406d8c00a2cc18fb0028ee96ba92a0400a3b25ae90a810028a7839752a0400a29428b00a0c000a2bc1b7c0028a30719c00a3a81e760028a1078ac00a2801d2800287b0659800a3981e7c00287907dd400a3921e54ca810028e2879432a0400a1d01ff00028770a28a0e5946810028a05ad00287f729651a0400a1c81f26002871839541a0400a0ce1e8842810028b5879610a0400a1e42867859310a040 (cond (Nat.blt j 14) 0x549db9c1ad5c4ed08a55c92f428f55ff6b73231a02c1d3f079b4c9035751f71a132f5facba921904cd8066246257256f4615705690a0f41dea072f5ce50c2810a6cd6f09b00218b9b880190c84152f5226e256c3af56d5661a227e5fa2ff6b207c859859818fcea9496152e8ac1144077f42a1d4201072e1d650c2810a6b96dc99c056956c1ee07d90c997c4287432e006f95817b41828169068b000c5f06897d13897e81efc00b642404fac0695912dc025cc8413a656453d1f756e46043667567b7e85665a6142831076f81dbd072c5ee43095ecfa8466a5f770292f06ce1b85881cb805623a55636660a1b44d4286f7e40a8fc2a605f00a3b41e3e6e05ff72d0a4f1fc54a404ab72223457a01a1f45783e71d99c043c6775a24324991f35603725631ba2fdcba761904d4aa18c9036e9d6010a1a72ea44241070e5cd0025040c1573074a54d90428100c212946d06d46e46fd4f0ddc6c94e4df10ad4d54bd5a57898e84a05a002a440c172767e7f35705e66360a1dc510021d4c810a3f81c2b074941da25396c2a818322300a92364375eb539420a0406330a3801e316b30a1c01e6a47b070e00394d0ddcfe194e842c10748428be078bdac41e68014d8bc06b86c86acc5330a7948b401d4c8810a0f4bdd49d5858c81dfe120875ba4b04fd1af1bfc1d5082016ab5670a227900452e37152f4e807f5e4c95421906e55086411e84784714701fc5ba1fe6e016207fe81c4052b36e3a53fd1bd1e352c62f46c46d23f07894988991bc0de002a5454143f3fd4761ea07df97096f97941d6b077dc1da552052e2f02e80a0d8052a5233fc52c0a6881f7d0d9f59e84c172ed32a4e5077d93fcbbc28352e752d0a9d41da413d0075302056d8ae805273a13f9532570432236007531105098367c67a4bd0074326041cfd4005254fe2323f75270a5f46e10b51d028f543962b17d42c40d5304345c0299444142e4234e95233f54ff6275b754d5272e10a0bcba53e54cd4a58901968074f43c9185bc94ecb0db7308043e1cc2010e873080450a181b95cee90a810a0f83aff2908641ca642190479001ba0a0f54532a10b054dcca5502811e34b97332220089cfb06b53e9084500a94110424fc2b60a090af94a039db9d4c05c57e50a0b4ee064f46d91a01d324210a3a50b57fd2f93e0fa97f01d39241ad00a0dc2838006ad08119c28e842c5fe4223f722542a4f73e95220a7d01d720a9a04c88f826656b85a70ea6b552f6b4013dd3c0890fa53e4296f1ae3fe00a96150402a484413fd4640a3950a4ffcfd109074f436e2233fa3e64f252f52d7fa6b94e72b3199a19943effb288641d9eca6a054b819374e82b807ff8ac13d82a3e075b61d2d8ac1739540a055f0a8005f31af3fa3ef3273f843f0a381090ffc029d84c11fc3f64ee3e04614ef5a25a9cb5421904025d0841074b419310874208041d664e1a87b54b04ac0aa01ff60130a0a8fd1488fa40093a17b018e207ed99b07d9200237b4a75a422d4e73b917b4f25eb5a63f55fd52a2c6b429e46a167c0ba45aa0fc9480f9c04a65a34e63b84eb4f05ea4b25a942b3af1914fe230150c90c022a91ac67f67b6af0a381ab00110c53a90a8cdd9d451795e95a80cf950a13f8fe87e48c15e4ee01fb35a01a5076c93a42a5082014ba2a2 0x5180025484c1073ec1cfc0a5c40365d54192ba61a05e91e8cfbcd9829ee735079c80299054137f4a8fca9649045e41d2106dbc6d25cf18ac106dfc000a6215055e9da42e98420100242000ecc1d72012752961b05db021d44201759641a05da1d6590a815664af56d0097521041a7c43d3fc3bf3b1191e57b95bcfc45fc5ba5d6992c173b00a9623041d6a06dc81ab30a194297b22106bd50d5db53dc2b2f07cc8cd06f830a6881de53a1539610a049881c3201bcddcc29300a2841aa2015801aee4386f23ef2f71ae00a6413050c402a505c16211be4f209dc029eb07c9c1eee014f5298ee840cde0dec1afc076fc1eed753ba2b049e99e40075843f02ed9dc1dbd1f60ba01ba0c16122b06f8c5c9bb41dbc0aadcde0cac8d40069c14e5288ed92fd5816f81ae757973b0087524041ba806bd9b00875220401d509c1007542505cbdcac015080810053202040214c94173a67400972110429230a5c0021d4d810a49029232c283e7601852e7fa64209044dba99082411646e1176229642ca1b04c801cbd13d12800ee028220a0906b81abe564072f042ff6e222c014ad1d12c4283973b66d53206ae4e94e90aa838c1e2a3b9167074c81b3a069ec29641ad06af52c158c1cbb73ba92a054a58428183dc62a06a4b186c16bd00ef4e807e4282e5b0078944b7299082416b82a4016e56e0fec19dcd5ea199903fc5bb3f6296f08d0dd897a75f063d5fb0c28f80087534041fb30a30a38d6b4df401de958ed7e57b885ba37423223a38fe96e4fd08bc195ccde999902c16d8fe52a16ddae848028ff0097531041eb10a6bd5f81c2237b5ab6b6072e18cc02990d41643a10b04ed01c6a37806afcc857c01b6f0875208046996d14d83b614a0106ca0ac17fc0096d0db88c083f426417f1a15e00a1d8dd801d6bcfc898c2aab1179d0d97f5ad86c1b9d7c8206aec297b01d182aab007532304191ca96b4fc0477866a016b569843f05af078f81cfa0630aaa9b0abf53e1ca59bd6b0fbdac10e028b72be0076416058c028b86225ee06a759320a0429a4060e55c4061c996a87a1ab42a3c50e312a4a17c2bb5730a68c29a2668736083886215d81ce673d017725245ed5c824bd072d42a3b6ac4cae829a20a68599d2a8b4a8735352e9b817ac289b9d7c16a56b01fa40ed36673c0a2d13b01bf80167240a8e9aad220ae45e95c429a10a6819992a4a4a7a95321905ccd3c0fe42e42b6207aec281b957b969d7d0aa55ec35aa0eb062ec1ca5364073e4296657e57d07ec819f0b8ec95a0404dc8475280a8ddaa0f14ad85dd5b8297e0a5f40254c8416606624a54a373007ae119d6b9d9085a34755a457c5a806581ce02f0fd01d2f065f4360c8201731072fc032ea1c1735065f400d4914a850a8cd2c9ae178cf6fd77062e1b307a2345b84270a8c5a9c297973d0a5b001d480812ec0c00c92b20a8c5af4d6fb07857e4f15a95e45b773f1715b67c2a2f18bb4361c82010072b00760a8bdaed7912b9ad0b6f957c4ef2305a736a2720abd57896d56f5cf41b45be1d6d92c15b34b47002d90dc10a8adca54c2810a9530804b9cf9402a55141077f01fae061fd69ccf400a8a5ad4507057757067a4690a2d818ac076f82ae75791ef0e026c57a1f61f22710a7bd6f0cd028a27f033c53556c5a66770798c19f2994c64153f23e432a10b07fb29064127d001b01a0d6e86e65291820a8949a13841b3606f901ac698c918800151915d0c6e6)) (cond (Nat.blt j 16) 0x42a315e909fec2a290a6c42aa506e94adc1dc1be4074941bbb3336a800ff21e990e812b5761002b795f87fe683921d698ac1060cd4a855b74ae08186206fd02a2d06d95795fdcfe4fcc2b82b760e0010ae1ce98ac100a6525056d41faf0038d5b09fc1923395e169969594a986c100a651705fc09a15c42e9095cee9468106fb42af8060e801264e04a30bb0e70a4c538d4841e1a0bd87ba62a05fd5ff900a306c91d6e98e817ed06cec55662745e00a39881899029bb2670a0981bea47f4e422f47a073bc999ca40365cd0100d975405f917e4e67807c8820af802ba62f02018355bb0a20a4076f01db55fd077880563060d940abc818aa4dbc1fd81928016a53e92802a6206f9818350a4c400b80ff06fdd1f02d1fe41c314d2f01c57a42d9fbcd38f417d18892e4292a3645ec84ba62a041827070c890bf46c5600a3825ee98e811c2bbb0ae85d4e98ac12ea00a6425042bb807fb4182e5b4074da5e64b04ff0fe41f740a7076d00369d40127e6d5f95f1ff57d00361d58163306f981c7c076ac28fe2234b8003dc2c0b0ae073a9f9c0298c5414734b30684b00a484182b062bc37eb5f307eb41ae177b66c42d93ba61a0400ad5be0ab7e400ba6120402d8c54100b65350402e9958128653ba61a04a0db5328052e8dc8df05003b42991a92a9f5b70a27e74a70a3e0cc91f9495db48b07ed5e518c029d90c107306ff81e737b626006f9d78565a82ac2794dd4e986c10a6ac1b3e1cde49c3fb29da415e1669d9eca5a0695318ac13ea7fb0628478cd0ba5328041cbaa53c61b0400e507e26932957e7bf06fdca95ef51a128da915f00254c441539741a0467f97f87f606ec01bb515d0e98ac1070b16f5db41c2b075981d75072d5594ee20ee9ca812e4a72c61b05088de16b0006cd81d610a09d6adf9ca8800be077262061dc42f406cd81d600974328056a42072c0af4af82960633001aa80a9b58c8e80006cc81c25061918ec07af7ad5b72a33a42687ef6eb4a723e00d975004e841d3706189b84bbc1e7d0708c0361d1814ab06e982ba7001c10d07d958de841bb24714ef787951a095ba4b206c0780a3895813a12c42e8bf429f20a7e429b907daa5d718ec126406cb5f8dfadeadb95b9d7c41ffe5b32340c57bb0ba7528045012a529c2aa70ae8c361d0a0106dac05af072e41af62e70a3d41efc001a818fb7e646b0a2f214a986c1117b02d81ccfb42ac1a7b0728d898ac405b242c0644690a2e81e340b0130074e829af061edde15a01ff87bc4d7b17a97a1ec42ea54a010a7b1d4a986c17a6110f93947b108d4081b3e4f92320a6802b6a002b01953e8187e1129818ac3a77bf06194187d09888db0dac2af4061f01aff061e81879001901b3e06aa48c01a7b002a81876061f0029d50c162c5af06c801ae01928d2882979062a4e913ac7e5ef01862061e829a10d0953c1381c9cda25ee9928106c817f81afe00181e00ca9770519818731b10afe4ff01e771e8601c790a9de9cf186c10a2f8075cae9868161df41b344effec95490656e992815ab52a4213af06d9c029945410a2c4cc1ecd2de0f6dca813fbfca9549046a41d3106dfc791206ec003fa483081ab428b5257a153446a070841d263428e73fc0a7ec055dc8fe517764360a29d0b52d06ec306eb88f54cc1d253bd78297b1c1c6f7af06bbc9fc1b31372074bc051dc4fe107754350a298742c4b31ba00a9643041baca95c62b042ea54e0100a975004ee190a5d94e590681071a5ea41ae927906cacdb01d2900e3f229dbd0bc28a085ba62a0656e98a8177752a (cond (Nat.blt j 17) 0x16b137d4af062d1ed0206681806f90287c0aaf16e82bb6629005f5ecd4e9a81590025d4d410b0b56f8406b06f88380287a0ad9818ac5bb5b6062842cb2732941b041ca807f86dcf106c1079c81f8cf801797ba7afca632090698f106c10d96328041ca0d96ec4b04789ef81e699710ec1064bc2e994a01006e56cd6c99a57ecca4197276500ca64505fb54d02aec4a20b1e45ac4cd28018617a7065d8b8cc9d902810ad854b429f00c18a0061fe1ee90e813673310b3dc016e7aba73c41b05e071d97ec4b0401b216b0aff16b5abdad94bdcfd5b02e99060107ecc1fa207fd81e6b7ed5a9060d9bb5699691eac021d40814b532100d875005cec1cebca63219054a81bad061dc70d6a02ea5d6017a312656d4b04752b80b0dc1936078ac2c7c0619c1da07b53f22f30f607dc401ac00975450432b60b1e823f17b7061941caa0b0d41faa002aab076cdf070fc07355252a67c1d3a006a0192f7ed562525060f42a7f0658419310b3ec35a2076c41c3d0a90b1dca94acc01a7062f0192e7ec72452406c7345614f9641abd7a161689aa82aa750612e07ea41f7807fb15fc4060f02a7e065802a79064c02cfacb73219058bd681498fa81daf070ec1c60a973219048a02c7457a2b00a6a8a88013d1a449cc42724078f9b815e55dcfacbd4183e7327300b0b94801fa34a7077b4a8429f62af0aeb02c7307294013c73007dd0192c0acd0183d0abc82aa566f57d43d0fc072fd9065b41d762ae2e54f9002aa257d6ff51df1df418b7064a5c382ab60aca99b820a9d040d8ac81a535dfdaf403ef46b0a5bddc1da02a6132700257a06fa82833060f9dbc2b23004e0d5e12ef7750a8fc032990c1fca6419072990424106fbca9d3c8af86065982cb2765004d097757e07e10afd80258c8010ba632805bbd0f41c3c5735bb2e976f0a8e7f298c6410d97328041bea2b92a24ed01adc1c7c17c06f802829060d1d9418ea005d428617aa7a91793ae060a9bd5bd14b4b953c55bdcec2a772f8060bcdadac02bff6f9060ac1f7417a0778cb801c380b1905ed0ac1ca377a0001d4c4c156e4f061c817f859c1b720afaa1cee86c1873a41b045d1d9d9b9599bdc182973876e56b078acbddab02a317600a0907d1e945d81dbf070d01ce41772bc071fc2c60776427004a5bb40194c4c17690629018f67b46f14ec6fc0aee4ce42aff1f6007542005076b3fb07db42f0d6794f44721818211d8eee329928107cf81ca9c643209042afd5bd0609bf2984241074f8ebc9d81de7078ab63b1968101ba819a62f36390048548802a591c153307a061f13902833a943209050bd8c9cd4ba02ae906090ed17fc1de206da6d4f106c106087fb10424100dca4504b812fc1e230f6078889b804bf0a4941fa7953a41b072a54c6417274bc1e87266e12e20a0b10a400f80aea47982aef061d1af1194197066a060e1ad41fe35ba0a0a4689c993dcabc79d2ed9a5b81c94282b2e14204234280a8d068c1a2c06ec9fd61fb19681653ca1b0405265c2ba6060c886b9653a61b04206d07efc1b999949d185ce000f34f40a59549150ae90183037e181db60aba8186f6b74b70ef34183f5364eb572279268875a64b0569c1ee16ba2ae2ad0aaa1b841cd8914e99068106eac1f41d2b0c9201ce56733e506df654b186c1077d81ca0002ba0060b1781ffc28f90a6d41fbb3370659dab000ee4ff402b7f060ad2c83a88060e94c4182f4ef0a580756d2742630bc5a30719caa9af56f84061a41868433282a2b07ed56fffb190a412a80a3dd8a41fb95eb62e2b96204362f7542a61b04183b003ad681ad42963 0x4be82cab0b6943dc3f02be5008a8193a070d819e318186409af5dedbe95fd5bc30ada04b82b69008a418630b2a42da312d0faa65c41b055f007796f856e533060f42cb601f88ca3299486411ec0a3c14ddbd806236255e872d7e64f65ea0818e53660ada819af0b2cc2be9368060e8dd829e73260a1b41f2576e7664f8066d80076065f85101e7d082a2d6f45f04370a6d818af01f913d17a1cad799991db02065d82ba4062b819665b242f07fb818a97ccb40081e7b0770a6d42924062b42be60aea807b46a5065cc18b2007fc1979065e9f853c57941c8025d4dc17275fd5ff5b75e2435065b41df1438065882be36ef062a82a2876807fa81ef00a19d698c8029e1060d19f87e0b8cdc16ec507be20f658a8183da92a042a2a4b106c10ff007e81d623a71f5075cc0067064d5be41c56f4495fb56bdfb107a9430065a0193d06294180187f290c8196511bdc18421202720609819743e242d3ea6ea760062002a650a8897940720065dccfc2b3d063e004f76bb6a43ad6e64ed062bc43e0528066e419260acd0025cc4c107fac18fd09ec93ed0d8be418f200be42abe4b0433063c406a10608018e10f800a5413042923113f94d94dc1922065b02b30566532a41b042b30071953dc18f47ae43d0719803a75b70778c2bb56e073a22b073a0192056411bb818273ba4e73f37fd062f83d419390719194a906c11f25340097513042b2c43a0acb418f1007b41de007afc1fb977d6f6555d4ad80325d5410818223b566c2b10b1ec3c59801d340659818ef07b990fd4a407350a6b88c07b02b31065a401e91ea0f67bd3a15b16625a061cbdbf819266ea0627b45eb00a9617056b5ef4d7330738497753b23b30798db9dbc8714192c0adc829ae0adad007ed41ebb0aeb828f7064f4186f062f428320a3ec187b076801df76fc4e7369367943ca2b041ef3943a10b041b250658418e606c90191d0ae86c107b801e2c0018713e7575061ac1fb12f0753921b0400ca94380428e5078c01fff0ae9c18b40adad5cc186e002521102b6a0a3902ba60169002ea510176d00a9423040556843a5ec424fb24c76b01ebde99681ec018ff009642704029884413ab06181c84efdbb5bec1ff7953ca2b0426aa5a63ed0b4064d028ec006e1de92b1b8429e20a28cdc08c7e994ca41064c8cdccd4faf5fb2568106bb81eb5069d41ef500edd3d4183b76100a4213054b8df41929061e0e94287f0b0d10e802d5dc2fde9cfa0fb8ed53c402a50841760242c63063bc400a87550614e886c1573060d803e4060ecfa9ac16c32a54ca410a6e15ec317c96a642a042960016ac2b41828ca94219052f018fe73f00efc1836063b9bb97b09c9c9cedcddc2caf5e6060c5cf81eab4320a290056d0b577d5ba5ad5aa76d064941a818e6063942c3a5eb7d80cbec256c5a81a30609428a301bcc1942c395ea6265fc7733603713e50a2890d418210a2ec18220abc0ca0c901a67069d41c6b0069c18e46f20645a80a80b0e17a418e34ba6eb063841975060cca56a62533f5e30a29616ea4e8120636f975ca4b04dbc287f7270a2e1ffcc8c4078e818a23e2432077e830a0d9fc4fa128f5fb25281079a40063802c34062fc1d3d1f0073ad49c2cb93e44a700689ff0c8018237e3070072b1cfc1d3c1ef073a94982cb83e347f061fdfb87b81cf701eb829829b606f881bbe7ec73e37a37c072adc8c7b94954a5042813f10628c0065b4182b061ec9a41eaa36837e7ac066841be0002c2f5e057d7eb7fa))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1065a3f194864100c6523041962063a90b9fe41bfdfec5219041b3c0b3f36a7b16c15ff0ade4196ea94b62b041a240066a5381a2e0626bc0afadb919b02aa266f076b187828a007e99afd18450b9a028a60adb02ba65fc0b0d82ba8068a01967101bae0d0abb5ff1ac13f406fc400b3dc1fac0b2c950b763a361002c6f3f6079e01ee00658c07b60b081980193c009068a5afdd6670a9f454c287b07e8420027b40aff98f8193a00ab5ad42be47624696740b1c82bef7ec0aedc2e610ad957d419f01e1078991e42c39076a6ea718ac106f99ea81fa6067a8ad57a41ee64f600aad97600afb5fa9acc2be246777b077a85068957bc1a267f8067a1aed98c2a796657f57f25a40aed42e3f0a1f42b6307ee17cc19ee4bf4bc1bf07891df019f70b1a51dc2d320a5c81e7257f4b507bec1be3079b41faa7be4bd06da81e6f07fa828e8067f41ea007b975fb29681064801eb00adf88b01eb20dba53806e97992c100a9d56af0aef819681dcf118c2be97f87777e609fc4186f5a00aec42e3b0b0f42aff7ba064e42c620679c2be3075842c6547306ee95ec28ed00a9946ae0aef4673b462776061d41de54d9b02c6b0678da98a0afb4bb819b60c2bb00b8e82c601bccba64190402a47aa0b4cc18ba074f81f7f0b0c0329d4e0100cba770403daa4e6670b1986142be8061ac37a70b4c018b707df02bae00ba752042e3a072b82c2c0040cd9c1f7142c06de0b9c19af0af98186935a9c2bb6075dc929dbd9c1abd8e82ba90b8cc2b710b0a42af70af942c390adcc2bbd0da9538041bae0aef42c7e0b8e019a4070882ce30708cfd002d5d91b82e3100776c7ed061ad0b19b419b96ac63729f9818645750ae982e300adb949c2c320abd02b70102c7c00eda86041b7606dd2a77196811a47b906eb81baa5aa0b8d000acf02c370acf42e335a9066a42bb70a2fc1ca50acfe1f6a568106fc42b60cba9549042b600a5982b61065f80667119f9f8c2bf30aeb5a998b82a6472900b9755041ae143c06b81efc183d0b8bd5b81b740b1d41b7b0acd419a5062c802740aead8f02b2e7274307be72a72956d06afc2c74009cda918dd9dc5fc18670eb59ad1acdef04b90a8186663623567a3e56300819ed3b506a981aba06a9cff1ca01d2d0690b4881cb601acd0a418656356793e462f7ed066d818fe4a7066b9dc9ac88d02e418f9060f12a01df56fb061996d96d0019485c136d061d5eb520b5d82b78ca7532904f6e276e6a30e308fe46009bcad81de807aa4032988c107e8d4ee98a810db530804067e7a47e6066bc18f73f53f662900eb952058a5ac01e3f1c19be066f019ba54ba62a051f25d2e8ac10a7c1ea8193a069e763a996815f40ed84380418ee84d972a0403fb063d8d981f652247a60779363aa5681079e41f3d01a8def419a63f967a1c23eb1a87a07f7229066d8d900261076e81cfb1e142d5aa00981a85eec19a4069cc1aa7a75c62b04fa01db8002d98fc5a81d988818320ac73e065e81998858f5b73c73a77f0097533048b4032a55c176f2019b7066d968040c18ee066c1fdb2a550a410a4995b5cb0047447372b06698292558023957d198e1e8c282507cac1d316ec0a289fb87fc88dca419ad3ab063acced7d91c1684197d061bc18e506007ccdc8dd0a3e839698b106c1fec4219044ee99710ac12fb071e4000b9751058cd7e019edca53219072a5486417b6009752304377b26c0aed81d296e40a1e81971061a07ed7e4e8d7b820619c2ce0735071d02f4801de9b8de849882b6c0adbc3f0022f067a018f0282e990a016f36be2028f987ba53a072994ca4106198032994c16eb064edcbdb80df57a0ed023ed0b7 (cond (Nat.blt j 20) 0x16dbd41c220b1dc297f0819766a35c28e206480187d0b4c41a75300066c5a6f47790828e1063fc187c0b4c01a74068e42ca100cddde196f3066c029e66160b9b5cf07d41e7d00cd8df5d94391bc1bb186fb06284e066bc29a80dca75805bc429e4477060b81bb8ca732190419f01018240b8f42bac068d419290b8976bb25e81068bc2c6c85da73a041b220bbb02e6807e881e3700de0cc5bb819b06ed06cc42e22068c96f44069b41ce5482e67081deb0bbad2f8293c0c04fb078d58fc0361d10106bfc293a00cb81a2f5bd0a581bdc19a74706ea7605b90a2e028b7063d41afe0bba01f22a8b743a053e0032dd0c106cf7b1fd92c14b407d9418fd06e881cf3daec75a041cf600ca51acb6e5060881a3f065a9ed42dc2ca40b8c42cf8060f1e801c28070c01a39074d491830699440b1882c30064fc2a2376a72f066c4196614293b0a58de981a2f0778c206dc9b992c81b3a1fa064e42ea600a6e47b40b8c01821068f819690b3dc183b77f0709c5a85b43b041a630b0b91a40214c8810829380a581e8c1937070b41a36064f02a207670658c2c3f6e606dd52e42cbf012e57d41936065a58c01b7d06388032419b81ec02e2c7fd068e819650b3cc183777b0708c1c2b068d1199d842e2a06ea98d4193a7a67a40b4f0296a0c1827065859b81a6f0da8528042c3b4b7079c01961062953e0032211af9fec1a387635e60c1cb5073f02e38079a92bcad01e6400c8436bd7ad0b8a5fe81a37065882cf0060d1de01c20070a01a3172a0b0b819377a37a10b0a02d39068f42cba0a59c2c30064f9d89794036a1481072cc1cfa0b8d81e684ad2b20798803660ad6b773072f7270aef01851069e42c6b1030b0b019357a4065ad3f81a35065801af50b0b8f841a3bcba7649042c25010fc197a0b0ac18e4061842eb7068e42c364e80b3d5cf819fe0b198036372c0aa6b40aee5c90e069d82c68790f82dad6b70b0982eb0252b0373d0aed539c1f610b3f019680b5842881dbf081975065cc2eb64720abbc1be8018b18ac1a37068ac1c6e00d8470afb02bee6b20aeddc882c660b09169d6982eae0619429f20a40b6adad42c630a7d01a36065cc183e1819714710bad02c620a49430659829610a6ac1eb310d9c1be70af891c19f82d3f0da9528042cf9017cc1f75076ec00af8216a4ca810b3d82d3b07c46c3640b8b806e606bd02c3d0a4801beb07bc01db800cecbccbd1ab02bb16fc0b1802bfe5a15a00aed81a270baa10d8183f0a7b01f81b7a06b882da5078d81e6d4e9061d837350b0f429ee068c3fb190e410b2c41af20b0f42c3b0a3f8193f7695ee0a3fc1db607ba81eed07bad4f01f2d00bc93e52f616a5ca81076ac1a3c529641a0402ef45bfc1f5a9c2abd6f7062b42c600d3b01a25064c0a068c82c3f0afe55f81a6b0b1e1cc13d82079a0007c6f66fe6a60aeadbb818accba9329053a81a23064b88068c02aad3c2abb0b0f42bf757c069a42c7672e0b0f819750c2ba67fe006531704a068dc2d7d6a747c0b3b01c81daf0b4c44001a3f068f615298ac1061ec19bc0b19d9dc03306f10b0e82c390afcd5e01a650b1c9ca81971068a42e7d631060d01e64065f02c600b0d801d084c114021d090143d06ed00201d19f9bdc19720adf81a2a06af32e9d8a413a7002c6d0b0d1c942e784af62c06ef8000753250401948441007521304196c065a02c6972101bbc1b59dc2aad067f0182c641a3a068e588d16b0301829060996e02e730a2c42b770aec589c1a224f34f00aecc2a217b0068ac1be0181f2f06fdc1fbe4f1068c4407ffbb7eea28106df6ea7f1ac10b5905018835fb196810c19734326240a09419419690708002ba5fe6720aaa19d56b81c330b8c418fe 0x41af57ee068e019ef060f8192f6ed6b553206c8c1ab90b7849e82d636fd2355f72ad00ea0e765502a9d90192606bb018343c2cef3f006ae02060ec19e50a1e01bef062994c4183d07c856c01af10b381ba81b220b8dc2de06af07984196500e9d33ef06adc28790a9763060ccd0b5e0182206090192506baddb0187766b0b5842dec0609c607c802eb7063e8aaea1ed8ac1225cf106c106b969cad06c1141eec072074d0287e0b6f20f69ca8106bf403a26660b79ce3ea06ac88061c82d3c0a1d02ce90a473e060b82d73064801ae6006421005ff1cf9d99ec94b82db00a1ed3ac406bec2e300b6e418a5074c48b69ced06c12a400cb41304037e0a073a063f01ae2068a8689adea0ed0ac122900cb42104598037b067d1fe1ce0707d7377601297ac066c419ad06a841e356ac6ab0b2a14c14901aab0a4942de006f882daa0b5ec29ef16ea1d5241ba9754906e9d506410b2fc2c380a4802cb7070fc0079733063841c780a7a00078732063d01aba06888192e0b3e029e7063800375077731063cc1ab90688418214c1af10b3f82e7a7b60aaddcf827fc7f2068a019e6078bc1ae7064982cf206e9904fe73200eecdd01d9cc018f206ae01a20481af00b3f5ed1de418200b9e42ab65a906bc56a81aee062fc186d0a88c50b3bc1cf90a6b81fe4067f840de8c2c300a3f92faa12d8ac10a3f0286d06b8c18b507c8d4801eee07bb01e2d6bc07ab14fc187100ee4207472e061ac1aa8066cc30b58418a5063c01ab67fe401aee0b9dc2ab4067f969c1aeb06bb018bd0b6dd499d8c19fb0668cc57c53e06b85aec1eed001cdcb420a6ac186a0b3b018ef06ad419fd3c1aed0b3e9ec9ce9dddff42e760aacc1aeb774075ac2a7f072f149419fa066881e7153c6b700e06bb01c9cb018ee06ad019fc0b3e5ec5ce72dd4ca4177506ba968dcd2e9d4ca415a306ba07066fc3771075a1cb81d2c06f8dde01c6785db74a0418b0068fcf6fa0728c1cb8067d54802cbe00ecc1b9ca018ea06ac1fe0a06ba02e710aab819f85a106aa01ae506b9818b709481dedcf419f5065f46066c14e018ad6b5061fc1ee757606aec036b728101b5c9c18e906abc19f7241ae70b3d1eb16801ae50b7f028f50a3d018ad068f40361d5016f7067c820a1913dc1e7f07800da41adc9418e706ab52cc1f7f0a6f13c818bc07b8803683af06a7240a7dc18e606ab019f4181ae40b3c5ea1db41ae357c069e1ea419a557d06b841ae2062cc1fb80a0c4187b102ce506de5ab837254f107b841d818bb5720a6ec1ab707b8dac54d0186607a8427770a3c92c828f10a18818aa07be003ae367061942dac0b6a58dda8c287b0a1f1bbc1fa15b101cbddb01a1c8818e406aa9da41d600a9d1c981e664f9067bc03650677210a7d018e306aa419f10c1ae10b3b9e99dadfc42e6a0aa9c1abf0f3530063daa5ed92c1077f8187907e4f14f806a9019ec0b2d52b81caf0a0f81d3e00195bfdb066f029f2281c2c09da41a2b064e818337bb0aeed7c02ca10b2ac1c3a07cdc187652300191bf9a066ec29f125c9c18ad0a6d019bf4a419d941d3c722074801bb7142efc00643230419fd081cf4073d41a7d0b1e81cb40b4e41a62001b3062462206eb82cec0b99aa36dd68101d84181be829ed141a3a064941bbc0a39c1e6b073c53c9880192e079b003a433d7dbe55066d829ec101d69066f019ba47f142da20b6818853c41b3d06794197a72e065b81bac009732005a9949c18f9081b2c0648c19220648428e55286380b9e818be066a01eb16e00a09d6901f7600cec1e7a066c42ca366a6650b4cc1a770b9854841f7506ed01bb2001a6a066b82b230047686f64419b2)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5cac192c0bda02a7206aac2c7106ef02a3806be9adc0515065902d750658c19607ad0b88ce7b50b8f02e3a6e9241a2e068a41be0202f67081ab90bdc81ab006bfc1a2f06eec18e8070e81a280bdd405070a9c01b7106dc1cfc031908c10c1aec06a88019080c106ce5e8d3941970066a818e55240113f4065802f3e064f98958981b6006d981aa206ab06fa8f654a8173cd95ec4b040066e41ae47217a20beac1a7d06db189403f0341938142df5064ec1b2d6e1068d019310648daf418b90b7841981b6706bd418ae5b3cb54209041ae7068e0bcc19c1b3b0818e16fb6a26295e706bf41b6a06581bc42e7e66073c7710a9c802c18b7064dc2f3d0a99c2e2606da01b6773272a652c41b059816a5dd018bd009064dc1b29062d419a4068c81ced0646f806ce02f3b069ec2e2473006d98020193606ca018b4064cc1de37ab141af80c186f069901865081db00b7c01cef070fc2a636fb068847b02dbc62506bc01b666a00b9e82ef101cf0193506c9c1a30073ac18f0761073b00181862064c5df82df406298186f7c26f9075b82a6153f070f41d6d06ec42e690688401419b006aec1930779068fc2fa2069d14f81b630b7b57f01c3c0a98001019af06ae9df02df2076fc2f37082a217780be841a7306d897ec00c193106c8c2f366f2068b018af061a81a3f06181bd81dab067f01daf0b6dd9ec1aeb0027b500399e8100c192e0a8d6ea1d4a41061f8187c060a01b2f076f5edd5e01a727a3073e9c9d5d81b3d073bc1cbe00806e39f942da70e477e7a77f308183f0b5b829fc0a8d1a901d2d0a8d8b001b438ddf41a10a41af1345081dbb7e70618c18b10b5ec00e277c064f81b2410180c060e55d01b019d0a01af00b49de801d2b5730b3dc1873062c02d7a734081b3a0b9bc18e60738800e177b064f41b23069ac2d2f063a96db4b041a6e0022418365710690bf77906442506bb42d24064a819f3067c41ae3076dddf55c02d3a0b3d02ab5068061c01b31062b41a70072802ba0067d018bb00ef08060d55c020680be7787a17ed4829f60a8b81e760749c2a300b7ac01c19c19280bd777068d01a3a0a9a8194282b7e6081a325311294fc073e400660bc77f068cc1a390640a8b0029d4c817ea142a2dfeda769043b694e011657717b6068ccb982cfe06491dcc2a660ae81ee82d7c0b58de819e4182f7f8073b41d220aabc1893f2977192815a2066b41fbe062d01b300b3f000610b777177a7e63018720a89818ff0a89c2a292c30708829ef082dfa569677067982d6100ecced01d650b78c2d600e200ec8ecdf0b577829dbc18700a89018fd0a8942a277e410277a6770b5e02df8075902de20b4fc38403f93b20c1922061fc1abd782d1db89061bc2a230b3e418fc063fc2a610b3e81e5dbc193006bd81865067bc28a206fe4287b062c14ec18e50619c1ef107cac383f994ca415bb57d06c801f2c6fa06cac2f2c0b6a41ab207fad7e41ea1065b803b03f70b276c1c6061b42a21063e8183676d7018a906b9819f1064b81af40b5fc2cbd0638c40818630a2801bf7062b94e41f29079a96e95f01aff6f907cac03ae3af0b176b1856ddd0186c0a88018f90a8842a2377777667300da976042d730b7cc2dae074fc1e680b4e803f43ad0af769064ac1af1074c81a37201aed062981ae3067b82d7c063801aba0d9061a829fe0b3d018f7069dc29bf0ea8328042f2767056053c1b6068d019bd062a9add5e0196972407107a802e7d0b1d81fe65f3001831068a9c8829e506ae003aa767581ae70ac766064a01aee060d90299882d7b0c18f400754240429fa 0x106a8c18f3063c81ab966c06e8c1aae40a0bda42e790bd9c1e2b0c18f60ba9549d902810b8942faa06aa5991ee01b7a0bfd01b28118bc00a846b202e77078a42f655205418f006add9a81ba106ab018f1060064ec18ac07dd5fac1b2710bc5d65042810bee5bf41b7876ca7db63a05ae98b0db400a54af142f624818ed06ad199c1b7e06aa41f72081ba10b9d01e264fd069f9d07ca9adc1b6d06da42e390b8c834bd101b23069d1dac2eab002912b840b9cc1e25702f625a90bd8c2f6d0bd853f11063b01ab366606df41aa8069f42d6e6f26fc063c01b686b206db018a80a76108041f70a76dc4b042e2f069c52e82f340baa01b2076800284e063a41ab066306de81aa5069e819c1e3c0629c2ef5063dc1ba1064d05068a02e3b06aa830eda728042ea72c1e247ae6f80b8b41b68002ef30650629418f5064c830bbc019b306dfdcce9d7712c106a943072e419fe001f4a063941aac63f06dd81aa1069d950bbbddb02faf2e67a506fe0007c241a75501afa4fb0beb9dac2eee7ac0ab89f85395ac14901b62001ec80638c1aaa63d06dd01a7f064cc1975069d01e36068a01ce20bd982190ca010aa91eb01a210a863280418e5a86dc4b07f6a19241067dc2abd00a87220419aa061e9eec3f69ca0107d89aa42f3206cec2ee94fd06dd42ee64be069f1ca40074698a02f330b98c1df5181ced073b837a81c1aa306d941aab73100a7434040072102e78618982f31282f305770bcedd981aae0b9841df3061dc1c250a0a41cf70728c2f7f5f30649418760c2cad0b7ac2fa4065a086bf062b32d0c824106d882fbb001a2c068a81a24073c81d2007bd8006f4795588c2f2e1c2f2d5740bce0306d882fa1081c220728019a3064893b82caa06bb41b337350bc8c2f21001b946220bcb460bcb15cc2f3776206ac81a7206cb419f6072fc006d1536210bcad5c82f2c0bcd9d844069f02f2a06488207eb01871069b41c7e7ba7a10bdb8006c1126200bca95c42f2b0bcd5d803069ec2f294e47af0ab802fe9082e2706cc1ae81b68065b1cc81e99dc1b2f001ac2f2a0c2f295700bcd138df8dfc928c1c2006ba4006581ca419f2065a82de30bbf01b2e0b89400693c1ba70818fe660666067ac1b2206ae08b428a6061b41b7306dc02bbf5fd453841afd4e20a0901a784e47280b9bc006842b06e95dbc1ba406e9ce063f02aa40aa8c1c7f1c1a61066fc18b1062b48b19881b6f06adc6063ec186c7b20b6d02f26cb875490598c1b7606ae447e70b9b28f658a817652b567c32d06f9029d4820106f91be41ab60018a1073981d3f0bdf80062062bc18b90bcac2d3d001881b7e06dfc1ba1217d9db42f200bc8419680d8e82dae638142939061981b790bca41cff7b006ab41ab857d095edb902f3d073f807e10b9996b460018065f40bbf819340bbfc1af906abc1b6a06d9decc2bb6065f8293706b9418f37340097301041fe67b34ba06bcc1f740b995bf81a6e01e742efd060f819605ed065902efc06de81b7d6360b6a819210a4d418620b9b5eb018277ea5ec06aa42d7e069c82060901ce00b5073e807bd0b9882ea8f65ca815a801a6cff8196606bc4196a065a42f680b5ec1b3b1c18b6061fd7a418ee101b7906ddc30a9dc2a767a5071c9bbdbac1be6069897a9fbc193f06f854b419317ac06aa81aa7630b54c62b0589c1b6f064d82a3c06acdaed6d828370b8fd99dce4072c6307ad06aa005d80659c2d781179818eb061f0196606ce019e30658c1df30c18f96eb6ec064f81c6f0b8fc2a7372b09a982d610bc840061dc1afb067cc19f10b7c819eb0b7c42f3206adc1cf3063e81cb90b9980581aba068f5794193a) (cond (Nat.blt j 24) 0x1068c4032a15c107280af01ee8660266cba5419040341bcb3d3b0c201ac1c8281af41ab47fc0a3802067f81f7806efc187d0a1943f1ae019ea06fb42ee40bb8c282507ae81a2607f06ea42a76067fdab01b78064d430b7e818a4264068b828f5071f81ee600b06a293acc06e1c1c41fdaf01bbe7fb061f01b770fb06acc40ba84506fb01ae206b801eb90bb8c1f81a250bb881ba80a9d43064d14ea58a810b7e018a2262068b028f3071f01ee4008241b01a054e9281bc1f4c12606a0676ba06ac42e7f06af81f1fe41bea0bb842ee006e982a73067a41ba70b695c981ae0c94321904032551410f76b3067942bfa06d802d395f1401a29071e4187a07b841ab20b6c82df1062a8e2e43c00819c2eb20020718001080037ef0027f4003f818034e0075066c82dad0bda02a2d0027d9f40092fc1974003ed60b6a83070e4201c6f72be6ae0e206ec000f95db75f5100609ceec2da8072a81b6809bc5d9ddc42eb306ef42eb47ec06bc819610ba981be1016681841bc3e1c6533c18263ba06de42d770b69df9dfb419bb0a994e182f6a06bc5ab1fac3ac1b340afb9a9c19b9071982e2106ac9be050648c2d2d5e51019fd071b4186e07ad41aa60e1c02de5061f83aea1e012b7feba6190400f50a98429b90bb8c1aac003d01add06ab8186e0badc2ee20b7942e7e067e41eb1071a40703cd706a389daec65a042a3f0a5e01ea13b30a6ec3061b02eb50bb814ea586810b9ec1aab07ab803964819c3c02eaa182a3d1dff8ec81b710b5bc2d7f063ec46a47e30e30af982eabf643209041bb30a8802e686727b30b5d41eac062a03867061d42ebdca9f64b0588c02cf4c1903b515847fd06bd02ea77fb3af0b5f0193267947e07aa819240b9dc3864079ac032ea0013af003ac93513d2b940620da872805fe0eb02d797b90659429fa653c41b042eb20e19818a7061f8296f0ba8dfe5ef01af006b899d42e7606ebcec0ec59c0186f0a6cc03f2a5410a6c57f41ea5edafc9b04186e0e0f818f201d205292a5106298186a76a0baa9c0baa419b3063e41a2866606bb81a3b067b01bed0a7d819a90bebc1bfb06cd58802eaf653c42b041c232720bac2e17b12c10bab82a6300306b9c0143882fef00606ee80182fc2dba0050bf0bdf401019ee00306ef400819af002ed1f46482f2f063802b2e0bde82eaa0bde1cfc29ea402eab067ec1976062fc1be206ed01b2a06afc2e2707ea01bfa0be903061ed8b110a8e99d17d7f18c8641011ec2e5047c0bcb42f780acb0e062f418be0a7a019f906f801b280b8942fa206fe0197406ec8196c0bdd81fbe0baed9c82feb3c2cf4069c400c2e0036a1c01011e0d0b62829e52c18ba101bf50818bb0bdd019f60b8881bbd06c9400b5477311e0306fcc90a7902064b42eff635065a4b6ac067c000b42c8061d02ea62818e8064ac19bf002c82cd1d8a00da974046102f700c2064a82e7b0b9d4197b011cc84740a7802efb6310659477a643a069a419700b6e801d1cc1bb0068dc2f21063902af70ba882a6207ec80471182bc31018ea0a6f82f23062d018fd08186f0ba845802ea40ba941ae5074d02ea8011c02b8547100da8740429bc0bc8418b2065a01ba60bda82f6c0818b1065801fb20babd0882fbf13e0b3a01a65011b91bc30ac0a6edcc0183d060e419ea065997e4187406ecc1ba5064901fb107fa36bb262810bbd59e59902f690bda81be85b00bdd000aa0a90625c1b3d 0x10031020e47c00d5241ad307d0032c2bdc0030b30a8cc00d207be001034828bb003442f81ef80033c29ec0040630c1ef50040a87bc00406aa0010a525429003341c290030a406d9c00c5302eec0031c186e00207b061ac00c4f01cc0102842ef50040b1782c0011f0e0b00157642faa0054fa065e8010197a003065f40081b2d001d565571334f6653d41f01dd20aa6e706af818261260a3a9b8819f4064a4c068a41a286b607e882a42eb70a99467a10b8f018720a6e51c0293073d07d8f6bf2d681d8ecb5a041ee00a7e94ea50681061feda9490405104f1441c1207412e07734295b881ab90608428e51c1a2307df42902eb20b0901a247f26b11216bd067bc1be406288286a06dc01b6a06fc8025904410bba02dfb0bb9c2f7006eb42829067c019ef0a9e81ebe068a85072d42d620b5842db36418b20a7fbf2a50641)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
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
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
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
