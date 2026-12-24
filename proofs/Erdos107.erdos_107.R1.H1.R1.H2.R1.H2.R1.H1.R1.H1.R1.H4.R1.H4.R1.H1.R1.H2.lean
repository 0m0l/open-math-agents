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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,true)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x126e2771ee23e27912e22023d22e2602701e91630ad07c16d07d07e2c1d0c07507600fda84041d81dc3f60ca013885d40630fea728043fa9d6011b772a961a0560fdc6480419571a40fdca78041ae9d718ec1008d49bc8b889421cc42010073211044b83ae1ca0107b00edb87044e363a5ce81009a03fc6fc8bc98c1f81944d01b44f81b803aa5c011802e1cd010fb8738042e0c4201b8fdc6a05f009883e48f48e46e48889907ac8a08ac8b07848a44b84e41e019802ea188100a8761043fc1944d819819c1cae32a5e810fdb85804c1a200c654506e17192c1b87c65b042150ca010085434054432761b04280dea75319042e9d0e01da7e64b043f69d601008cc8a87f88d43a87907cc8b07e86f07a84a510fda8580402a6148107653280449c19945560a964380616590e810e7edca96904214c42010ba9758043f72a201ec6531905d4e586c1a87c65b0421d4ca01008947f02f06f079489c7f83edb0ba873807b6a1da410fda8380402a60c81832961b043f6a060100a9812043d43f6ea2010fda98807b6a5da410fdcb8804020c85810098311060ea58681eda9319042bc2ea5ce010ba932807a5cc86410873208042e1cca01329610a07b6e1da41edc6109043f6e0a01b82c61b0401e20a21ed1eb1be1b41e413d1b51b21391ab16217e0f90a50a30fa0bf0e90ec0ed0fc0fe0ff1220670a83108042f0194190180036ea1410a20a8643807b6e1524107d442cc2e14ca01104b81d82c5d6a58e8100ba7540401e417a1a9480261ccc100873170401d0c441007431304025d0d010087414040261d1c1987e64b0610e586c1e643219042a10ca01006a86801b86b86846c05dc6e05f84b85b82a520ab0b50e506f0b90e8ba9c65b042a550e01edc9549043f72de0123a61cc641e987329042dcc4201073210806df254e81532961b04017f1751a317606313112516c1ae1a512312b07eedba869054ea18a810fda53805f0a8653804180187b6ea1241dbae98b042d01e82902a02dc2e82a150e010b407b06000a8732043ee9ce010fda738041a81b3b7215241101a019b994c86414769f996c1005fc4f84843d419ecf214a81e987219044edba52906eb6616810a03c016312e0fc130403c02e950e010ba53080552a58a81a5d984a054dc8428105421080610a586c10087530042e9d4e0175a842a042a614e01075210807a6148641005885ac00000fc112a13113412116b0fb0e50e90e116316c00ba98405bedba96905c0660690760770fdcb58043f72ce01edba72907b6e9ce41edba75907b6e9da410620a721080429cc4201065872961b061ce586c10650a6078254e9d8a81532761b043ee94e010b3210806ebf72281b3c872a07b721da41002b43b43f414c842010ba532805cca586c153a961a06d725ce810b531080401311260cd75e18c0fdba7804e004984afb7261a415cb004883a83ac4b403f72d01603fb69e010feda880403b6e94100dba7204036ea0810fdba58053103f72620100fdc9404d004843d03a83e81dc3ac1e04882c82e3b725da4100dc96505046e9f196c1ba5c62b0429d50e010a52108061d6592c10a8752806eb25d681752961b0400f80ed0790f20bf06c0ef0680f70770fd9858043f660e010fdcba8072ea1da413ee7f71a81edc654907b7188641edc631906ea3196c1987c65b0660f18ac1ba8c63b0661718ec10a85328042a1d4e010a83208054c9d82c1001fc1ec1e42a9b0e506d0750fb9738043ee5d201743961b042a1d0e01987c64b061d258ac1ec64319041d084201879643a07b19086410a8732805ce590a8100d064077edb621904006207e075edb65490400640b100986430400620b1009764304006207609631080400600ad009763304006000000bf042588420101d0a600986230406c298025d88c101b0a2009861304064288025d84c10190a000976030406c2801ffb661da4101e07a0098653040781d9adb9ed6b040701d18db9ec6b040681c96db9ea6b040601c0036e594101606e00db963040501b10edb9649040481a8eedb9639040401a0cedb962904038198aedb9619040301908edb9609040281986edb976904020400edb9504019e000009f07fb6e5a410086d7cb965490401c000033c100500000af04150c420100000037c1000002f041d950e010074803261841005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x185a964a0403b036432f37037f3b22703793bb3b933058d2eb2b01e02742721ad0ba984804b1ff2b62b92830ea27f0f10f80f0487a84fea9219043d078c3d4037d37626d36d3b616a16b0ce1e640a93faa5da411e100dd0ed8eb479ae1f29ac11751e7edca619065ca986c1b8c972a0403a633a3213603b03663753763a836f26600ca98204ab0beafdc6a04b8003fa99412a31b31fa2f226f28021d0c41fe64319047ec3f6e1e012f6e3992c1436faa6281202e10ca0117aa50ca4100dece98ddcbd8cecce4cb4becd908ecda8df4db8e94cd4dac9e89ec6ac7c82902d428428c29429829ca88a98add22ea2670f4b87c63b04b9c7d07947d4b288f05dc19adf2a5281ea9431906df250e81dc9e64b0479c3f059a1650ca812a51630b85208042e1d4a01527310a04032332f2f136137123137c33136032d37336437b32b07a2700ab07907b07c07d1e8208f46f07ac02dd0d01b7c984a046fc3a07a8af8af0a990ea586810fbb7ca43a0772b992c11bd0f21be27cba8c64b043b8037322a37537436636a33e33a36c33d3242f23282ea32a0a407226a070242e9d9601edca769041c499c1c81cc1d09bc9cc9c86fc8ac8b049530a96108042e868edcf186c1077242f1d6a59281186ac523353a962a048d07decf29ca811f90fb00cacdb4d988a88844b04ac00b11a723500dacca4a8c7e802a1d8c122700cf8ca4bf0da0be0bf8c9ccc4d80af82a594e0123d00fdba6041888800261d54187a965a041f89a8580aac7dc01d4c8010e9edba859048a614a586c106b1bc1e11e02271e400cd8cfcce07d8be8c98bfcd84bd8bc8bc0ca4ca0d81f235070781801841888f49808d9c1661f91fa1f8742ea61601682e5cca0116922db8c973a048b41d214e586c116d2c4f02e0c8201250875961b050260452327510a052327541a07aa5442417799504241874951b04c9d0428100acc1a0526e16d00cc4ca8aa08c87e2cf25ca81ea9721904406500b8754046ec2e14c20100b84afcbd8cb4c94a8cbd47cde00987530419a1d658ec1a97e65b0402a5d5411bc0075430053395874952b045cc9ad54c03272ec2fe2fc1bc2eb2bc2ac2ba3262b627c2ef2e52ee1fc5803f6e9011bd0ba98380403f729010f60b60fea988047dc03b7284100eca9707b261da411fc1251b9ea97319043cc2ea5d2010be23c644b002e1cc810b874380581e82630fdb738048f0794b1e023e399ed6421904e5d31ff1ac07fb7da95a076df996c1ea952190799508641b3c952a060e550a81c95d64b0402e72f01a72672b22a52b02f22e92661e61e70f70f50f61260f4064783b43b83bc3c110832108046da0e594a8183a962a0469838c3e5d4e58ac1182e1d4e010f87538043f120fdb838047eee0f18ac100af8ba09f09c08f8b806f43b868a1d658ac117aec65219042ac2fc2e1cc2010bb739210a042dfb6a48641b3ca92a0402e01772bb2e22b72aa23f2772a0271380150c8811b60f50e307f0a017e0e41b50e51a40a81700aa0c6b402a5cc810ea13d1770aa0b012600ad0a90afc9b89d0a98ad8a9c1c43903b43e1cca010a97328042e9cca0107c87fdc6a05ce59068173a961a042ac7a3b719064106707ca75c64b0421d50e01009d4ad09a08a88c03a46a61e594e81873962b04f123314ca186c11310ba8538076a3996c1008909989d09a09909ccab88f89dc38c68c5e571f3873960b045bc01cc40010ec0b9710804025d05010ee0f00ba84380460ba8758043f6a1e011adda8e64b041d50ca010ec00a8c4e87d48e89a48b09e88d898c9f09b49a8a908d02a87a479c598394021d0d01b87c64b0511b40f21770a6879543a07b6a552411760b50a30a50eda87c63b061ea58e81074136071073b7ca93a06df2a56810a60b7543805d64c42811a00b87508040 0x12444a73ae0b9123013f54b07ceeb2612813ae3ac014b94ed3ed4a94e42950ca01cb8e64b072eb992c11bc0dcba5804e9e96e61281014f94814a13bd49139d2f549d4893f94954fd4d53d41b04943f4cc12883f8ea83845d0e98c9c4983885f838c391d0dca878051f91fcaf4e8c1c019819d93b80dba32804d0e80dcba7805e372a7b943a0403b2e141ecb831904fe721f992c100b832204fe43721ce010c873280448373fa6281421e97f64b072fa5ce81013e52b53e94a54c539d3dd0ca186c10b32f34631bc3abbac973a06eb254e81bac943a04bc4fe8e806b803b2514136633b0dc985807b10c86411ef3ec0703ea75a843a06e9f10ec10dba7580404e55264b84ec4bc1330dba878049faa3254e811201fa3773f006a3f2012ed2852d53912cd3a52e5491399388bad00ba9608046e8a946fc4c8ad48a09acccfb2e1da410db8328043fb2ea010fecb58050b04dbfec9a076ebb26c12ff012f11e53e93912ad3cd2e92c53852b4bb0d881fae3250e8117b2661ac07c2e207f0b9365c95e64b0725f992c1b8c953a043725d6013691ac2f03b42ee0dba85804ba56013cd2912812e52d53ad1c92a92cd2dd2c12e90fd2f52b13a82c82e81c82cccfc1d01d7b6e552411a344b901d44a02d02d4372e1e0100cb987042d002e614010fec98804c0690683362b7072ecb3219041c81cc1d0032e8dc10740770780793234271ea1ed96c1a8dcb7a048dd507c83b741a041ddd06582c10f1325410a041dd08004bd42e427732b61b0402e1d0c107d3c04704ad47e4aa4e44764a34a747a4744ba4a9174edb610904372e1201843b61b0428caa216a58e81853b61b0616e5d28100ba8520402ea1401075310804294c42013f9badcb8a046be96dd0e8125ccb7e64b0696e50e810dcb7580582fd2439436a1d6013bba8dcb4a05d6d0ca81ecb43190404734ab4a247546000a964404a80bd84942a50ca012f60874328076e7f9ac1dc9fe6b07b250c6410ba1a6a8dc94a0488c043846d43e4694714700672f320927908bbc40e7011c10dc0150c80126c3be0ec012910d51a91991b908d0ed1911a11851ad1ec1ac9e4dcc0294c9810dca3280403294d010612ed00432110550a586c127100a976504b9899d0ca586c1db9e64b042a5d0e0187b943a0765f992c15036e94a01cbae65b04372ea20136a2e50e810da832804aac683b541a041f0372d4a01a8dcb5a0402d4c8413a90109a152586c1754961b042a150a01a8d975a04043442c4611b71f1128cb7e65b04ec4372dce0100b732304042643000dcba00418803b2e9412edca5e64b0404353f342442842b42242c3f73b94293f94393fb00a965404ab48cc3adc681dd975b0b80a10637819002e90d012e92eb2ee78f0dcb83804372e16010fecb88060ee90a8185ba43a045b48c0caa58681f64321904ca002e8c8810ba320807a57d92c13230dcb328054ca582c1cbe953a04043443342b3eb4253f83fb4293f23fc3e73f93e93e33a9288901a0d382a41c8f2bb2bd2e04152a5868154a960a049281bf72ba62c12aa0bb0b9070387b0f23941d181886841d82e150201328541a072e3996c12f352cf2a0a8101094fccefcff4fc108cfc4f84f8d0b10acfa8fd0eece850840372e9817c32a58201dcafe9b04198a887e4032a5801dcafe6b041f02c42bc1987888bd3065dbae65b04ab4abcac90aa58681b8ca42a042e08420182a961a047807842c0aff6eb992c10ba4328042ec18c5e036d50e013802a1c9c118ba0b8d4ee9ca810b00dcb538043fb2ce01cb5e64b0403763ae1e0328741a04785d2a5868100ef4eecfd8eacef8fd4ed0e94dacdcc6c47f82ea0ca014c3f6d0e0112adbe984a0488c1a952a05d8163102b9616b521ea5928153b842a043d8aec6e003a33653a5853962b0402614d412b81ed00f88dd8e90ec4fb0fb4ed0f90ec8eace88ed4df0a947c803f72c812e100fecb60419803fae98100feca605c00fdba20403f72881343aa5820106e1b600fea9505afe98769040399514106d23cb8ca43a06d7290e810f70fdb53804abf6e3996c1dbe985a042882e150e0112d)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x58fd8a19a99a58c8036a61010fe00a9866041c839fb2ea5a41ecba869048854f8ed9ca8dc95a0518103e40ba952804f9005ad6625f65b86381802e8c8c11eb1765a15a35a510dc802a0c881173a8dcb3a04063f5f25ee63e6276345f45b45a7635626ecba3290448958d584ddd3c03cccfc37260e0143c4ada73b62b052e481c5ecb9549072e7996c1367365018dd7e57dd7f98b97c98bd8e57ed8cd8a97b18e17a16b98849b46e87dd28c5987d82e948d2a4da42a0bac29cdac5fc1b818c7887cc4ea8ee54a81a3b972a043b0ce091ab1ac33212c4b443426810637053c4e953aec95219069f725681017a57b56a50ad813e0a85308042a92f805fa37d315abb25d5241a8dc97a04062d5f15ed5f45f35ef5f762f5be5e25a45e46266240641301b80ee647b02c0cfcd841ed3e4b845d41f802a589010a9210807b6e486413fc1ad2a15522e8eca87690402ea1cc13750feca38044a0ae87a8b0075437042a5d4e010da7538046a9d5258ac14b10aa468f1d0a8116ddc7e64b044e0371d4e013ffc75e64b076bfb1e81017d179d6e159d6d15d1d4ee4ac13f5169a8b975a045991dc913f854b62b042852a005bf5e35705b45fa5b05f05fb53a2f35399875319042c802a1d50106d47306e13b4b91ba0790f8016f16f56e16ad5b56b55817dd69d7817b4ac41e5388aa84f8188fa09b4d0f90dcba380519c194d941986d51840261d141537225539a3b742a0436a1ce011744a113da3b542a068ee10a8113d1f90af753b62b040372e1015280ba4f5c87e65b053cb6bfb2281a7dcb5a051a805735b35b157f5b457b5615eb5a15ae5e65b01a906d2fc2fe612d89f84c90f1a33a6cef14b8eb88819180261d0c152b52c3691fa0fc3e64fd4653ae11c753b2e9f192c14ed00a7424053b929cbf52a4f8019d3c04f43c48f8056f5a65e75b95ac52a528461390b04f48f4057e5a757c5ac53c57a5e65e75a55ab5af5765b81a40684b12793c4b4bdcbe50dd558edc9bca803947ed20ebedba32904b9c02ea0c0100ba73004b2fa2ea3f400edb7504ba3b5d0c641007543206dd75d2c100b87560488c8902134142d0cbc7c005be5bd5735a257c5a65335b55bc4fc2bf233206f86e42e90c2014644a9725d2814bb4eeb7262810b050cac057a56957f52f56d57c5b457e5785a21776d2909b037294e010ff3a927212ddbfecaa048b7f994c6411731b243e015954f55f55a56b55f94ad5ad5e16c16d56d95e85cd72e62e80dca83804032ea1c142473a962a051f499428c842013a24f437423a0dba4380580dba7380436e94e01bac874a052ed3801912b11d93b50a02950c2014eb370437210a043725d20146b242b83fcab3b25c86411ffbac985a0614e5cac10dc85380436e14e01c85e64b076ffb22810158568c3f6e8e01363a3b872a04ec4057e52f52b56457f5754fd5355a053e22f0bd3701210ff1654802a0c8c1832b61b04df44f8700b8730044d0d3e3364121742961b04707d102a1d0a011a32324a84380dba83804053d520528578537009873504da12e92e069cef2eb260e8137268fc0057652b57556b0750bf0b87428061d2586c13b832b741a072fa60e8113c014d54994814e55c15c55915983887e4d0e31721402610dc127140a3c05245374fe52d5335600e033f1f71a340cd0b0e11701b40c394607a16fbadc94a0478c38c05244fc5314f456352f52b33d4af06b00ecb95041bc1c01b519ee97192c1013e53c54c95a55a94fd48d4f53fd4b87c8b16b181d849cce92b05f89ac3241ae96e5d281 0x6a5f196c12ed63a12d3ee3a23f5fe652190654e986c1db9e65b0772b996c147a0b95328041b0fed4ca986c1954a61b04a851a6e3294e814622ae973a61b061ee54e8153001d91bc9d85db1be9cd9c99d95ced8c9dc92b4bf02e4285b0730ca6538053098fdb5fb1267034724e73f407827c2aa06101cc1da9cfdde9ca9dc1d8dbe1d81bc1cd18c1c91dc8be82dd80713e26285e007343c07f59a825d6992c10b9752804d33a85ba64a054f54f8021509815bd53e33d56a085320804214842010ac53e432610b04a472ea7f64b07fa98424153ca61a05d4a986c10dc53280773a9d68101db5cad889ba9c98a3b96036e1d6013e53e45b2533a97e64b0428806bf6f35ff73972e6f972f73f7696ff76a06042b47a2e90a606e53e46d5746a863618566f75ba64a05588ad1582df29928153b3ee85b743a056d8ca18a0ecd5d4073572e72b73b6fb712c41d8188aac9d10a9f57f01cb1cd1cedae9ca5be9bb97e9c8dce9cb51d4b911a07a81a4d3828432990e0168019509c14a30065321056d16a3a98c864100b9532042c4d94db5ca64a04edf6faa5e8123e0db742806e3298e8100b7541049a5299701cd1cc1bb5b8d7bdce9c95cc5cbdc89ce1abdce5ba5bbc18d4b113a05f03fb3a143606253936b3d6a92a9eb9ca65a042e550e01301c81c57906c97941d05a773aa62815ff0abb8ca64a05436673b842a06a57992c1a85e64b07723992c13372e94b6dcfea8a06d7210a814b537a0b52108058d148d8dc321d4a0101c9dcadc91bf1b89a89b81cb1af1c89a85ad9bd5789b990a55454b15f51ecfb8cf80214c88100cba6105454ee436ea620137000ba97604db6e32996812e883ba62a048d7fa98864187ba65a051c024230af4f94806b76796ad4375b3144816c3f99086417e9d7992c11773fa9e8112001bb5badba1acd9d5aa44dc7fe6b041cc3f87a42891a83edd72992815aa6806e46726a6ea6542904029951415a75c06eb6f46f86f16ba6ad6e56a95af6b366f6a33bb36d3752f43f642a839642a041b578ccac5cd242a00ba9620402a5d8413a526c3f55210a710287aa5d4a4197ca65a0569d501af1ba59a5ab403aa5d41085430804cd801d50d01ea7532904021d5041b8ca75a04aba0ee5ca813bd087210804584021d09010b9743807aa5d0a41019ed8f59c615258ac185ca64a055cba990864101ae9af9a99ad5abd9dd9cdb8dab19e5a919b55e5aad8e57a41d50c2013fc5752f75c6b48e08dc2ac1f4efc9f85e16bdce594a813f2ea6521904190aec19b2a7f9ac12a1ff29681eca52190462c02a54981439210a0583cfa7b2a50a413e609421080406af56e66a6686a16ae6b96b866c62e6a05be43e3ae3b13f256b3b516e1e0eea4a813be2781c6dc28cef41d57e545fb3e53e3015b19a19999fd9b1ad99a98b19f968cf9d6f10f0eb0ebcecc3e1cc2010f8743804fc57dbb2a486415f773ba92a04ef8ee4f82df7256813bb254c6410ba95380406a056467a6746646ae67766863e6766385b442a2310ba943805181187723f9ac11773203ab2224bb36f0d8732804fbe1eea56813ad3f287dc95a061ff996810ba972804b993b88729541a041d504201eca954907a99042410dca978065729928127c018a98a19a19e14dba9950641ec6541904da61f29968187dc65a049dcf98372a6201a9c643a07b2a506414a5329410a04052d67263a63163d66e67862b6276605ed6365e267762d63f57d3f33b152a12d379706f42e5d4e01009875704ce8db87a8f00dca80076a3f9ac12d200a4323043888c91c864e71a75645b2120156e402a1cd0153e33a5ab0dc973804cf725f996c133a017f99b98918d18b58c47c56cd4c12d54b87c84d0066e66d5fd00cba8004032ea08100ba836045a84a50912c56bc06604ff) (cond (Nat.blt j 6) 0x11e3ea7431905fa46f46f800618c186d7fe7fa062901834061a8183e7f3060b8186c73a44a66a0ec17c5cb5a10076420046b21e590a810ac0ba6428042e5d0a015b10db872805f918c845620aa1c91fd22157e17c28021d51810874108040060b018267325e457f195ec0060e8182f060c5fc41860061ec1861060d4182b06095cc438c5cceedba619054f06d50b1c9cef449031b77bf62d094f57895f4457900183e060a5fbc182372f060cdfa03855d86896a94efa990c64166a0a3561fea6419047d55dbaa5d06410a7563221122537642a040060b9ca81824060a9ff070bc53616c2f00db85280436e142016344a40bc859610a043dbb298424100ca61304ae4e001824724060b418280619018377ec061b4182c7f6060cc2d8599d9d9cd2d9ad01881b02e5d06011a53c02e5d1016ac00ba746043b94b8c0be63342d4b00543208041fd1b13903610ca01327610a041f2e32a5281b8da94a06176a52812989c3fb616012aed8eca4a07fb184241a43c61b0407ff7b306095fd1bd818297b67fa7fe7b57e8060fde1782a100b97420402dd514100b97560449d57a00a51357366624ff4524dca15b91c16b901e3eca976906a57192c100ca973046b092b637d0d85438045a4abd2a05b8036e0c8156f0fed83804a87fb188641fec97690654f18ac1d8ec95a0407f17fbb8da95a076fb2a281475a85c64b0407f77a17a47e27e806099fcdfb5b90182d00ba9710402a61d8100ba875041cd3b5bd90f95f010c84201494ec81621401d90c015221213ab211c12e10911fc34a24741370f885ca74a043e4a8c07bd7ec7bb6bd7fd7f07e177d06f4e96f243a538144fdd0e986c146e66c0db843804a86e329d2813673e513413927a4730018227787790608deddecdeadeb5fadfedf99f89ae5fe5fb1ef5006b4e55200fb3a500a9763041dd0766942a61b04d56243424567253257012a76713e5e40631a74684b03fc1203a50b883b942a051e4f849f036e1ce011335e4753a62b055a86a429807fc77b7b37b77a57e66b37bc7e07e553e141953e83d4dfd7f5b859c06a05bc33c2941d470684e04e61a007e0770e71a307a4643f8fe654190407e076a7fb7ab7b57e1006431504573f4bd5ad07d01ef1fd1dbdfe5ea5da1efdecc186e7729a810e007d529200190c94125cf0c9d906815a94b907901aadd99da9efdeade95dadebdd9002988541974a62b05cdc1a506d2d53c178daf802994d415f21500770ae0ca642805bea97549040299054107c0786c07647a47a87787b477e7767b37ad7b16a47e67e4593adae57b818e50e986c14af4ec4664612ee157856fdcc118cf3711730b943280616e50e81476432a61b04eb10a8067f77377f7387a37a87ac4e843d1402e5d5010671737904aa0e04ad5c190d07406b612ad94b553ba61a054edba60904da9401cd9ebdeade91ea16d40298c5410d2f0ca81808bc18c18407ad7e27a976b6795b342e43f0e5d698ec14b932822d5b93bd705a007e06777a67717a773077b76942c43da97ec4b041dc84a206916b1c59aa5f192c17220764328056c0ad56c81aaa5f10ec1537641a051ffb19042414a8019c1ec9dfdda9cc1dd1ca402ea5cc147b3b4edca649042dd0ba16590a815a997a643a0418c1891e549d906814a2fe6410904076977276d478007531305e395dbea95a051d036d4ca01114ee5068101da1cb1ddc398bc55d95d0000a9745065d2986c1941a60b051dc076e7317717a47a973d6ff76c7a177276863f76377f76f382cc2852e8ca5bbd5b01a13d425d50e010b94e24a0 0x477a61402ea48c100ba93304182c4fc46e06e75a932a041bc1fc0064881972064ec18fc063e819680ae064c41935064a01937060a018b56f17780fb2dacc1d92807c5bb81878767070061ec69c1f93d81b97a0cc15b6a5718ec12f70018fa0659818f8063f01968064bc1933064d42b018b30656ef7760f9252b9e881b44060a01b86940250c8814f377b5e5a93c61b055a4bb40510c690ad86c100a4320040064cc192f06480196212107518b77a77c0018f3064c818f9063c41921065a4192f064b018ff064a018f5064b8193f062b1b94186f1ff6e852b0f287ba64a05aa5d89eb1eb9ec10943fdaf0182a6bd060a0029d4c410675bd4eb4ed5bb6e4c6410642c1c616e4ca817754a310cb94a12d4c801b92cd3bc361c42014b1a87b61b040064e4193d063a81927064e01920fecb96904482d0f186c175dcb4a075fb2d2810fed758040064b0193c063ec18ad063901932064d01921063c8b7fe061fc187d061291b9187fb18c6411c19cf06188e421f6e9281067943c61b0538ddacfc32e90c641439610a052fd4a90c2810018ab063ec18eb071063bc192b1e27f55ba060f81a8633a42f4bfba7c63b040064cc18a9063e018f9063a41bc18ed06394192b064a418f21e0009431305fd1fc8021d4d8143a4a8116d8183a06600a9752050eccd51c464ba7e8ba7c93b050a40063f818f3062d818e00628c1924063b418f4063901926061c5368361d4a01060d21f71928159abd9060f7b724c6414b5ba5c93b05f8aea718ac187dba3a052c002a5480152a310a054a584281ba3c61b05cd807b90638818e81fb87ba94a042a44d80063c418ab063a818b1062dc1921062a418e4063f018f37b70639818f70639df8c186467d0609c6dda81c9d38c2a80372e1810dc8758061f299281060fc2550ca01cb643190403fb19414704f64712e44be42d00fdb8404a803f61d6010bf87dcb4a061f72528146746e85b432a049087520805ff2a1ed92c1a87c64b051f43fb2a2012ad87ba93a04abfb2a4c641529310a040062d0a062a018e4461573759432a042a1482016e12f1ecba949051d40062cc187a063ac18a9063a818a0062c01874062b418e5062f018af6667f06b06fb723562dbec98a05be15b402e1d48153e7aa56d53c43d56b5640fdb758050f6df7252813bc43d56800187f0629018e6060ec187b061d4186f061b418aa06395dec18bd12d1bd5e252d72b07806c3dbd827366f46e5060a9006e060a0bf019449c5a89ad4cc0061f8187a06394186c0639018a906188183a061e018a30638dde8839bd41dc4b14b1ca96982e02e42e870609c598743190402e1d10153c0b8430805aa587ac5f24f46320b30b20a60722671a901dd8187f061e83294e451f8007432205800187d061d01872774060d01831061e018681265a0087e5dad1c06d81c41942d941f61fb0660018bc773062f8187c061bc18a6061dc1833062f418710628c186d0619c18a51dbb94d84946d41c0191ed9b89b856e9489a8d4816bd3f16cd6d87d47d81821198b3aa5cca41676559e12839641a047e3f6990641062b8da65a048ec0060b818b8061a1ca5b9dbfdff40061c5db4187c062dc186b060b4186d0ff4ff6fd5b40647540d898021d0d817271e96b612e00187e76b060a8183f061bc1833061d121ba006421704185a67b67a1e40fc1ac0676c2a02d86c58817256cc6c1e164282e99020113b006410104916023d599f04f94dd84281fea7419042cd4ee98a810db5308076fa9d681001872762061ac1875060a8182206198187a060d091b10f41a47d30ae1a95f863f6526721bc5af0bd237182e990e011078c3f90dd842813207755bb57b1b81bf00ca76705781a6cbcc1a00061881830061b5cf9fac3c04fc3a9bbd3f88b86c007f6060c4186c7fd061846d8029d9001))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10019f70689c19f05bd0619d59d5a2dd7192c10a40db7538040067dc19ed066f9de818e66e56e0013c52802b53900067c819e60688819e20689019eb3a00ca943805ffc18250658c182375a943a050bf6fa5d6815b327a4fd064c402e94c81063d9fec18e00dca758053ae9f250e8100a7322040067b019e7067a41a250678c197a066e819be0689019ed067f019ea067e9dc1b9c19018750609018355255a46632a12ee5a55a83ed21a954ad79979d4d48e9fe033783bf5ae5af5b0060e94e96d56c5a918b002dcc8815b15b25b3064ec0065e019bc0688819ea0679419e1067ac19fa066e04f9db99849fcbb1699b941881873060881ac032a50c17f62a63a05b47f9edca60905fe818735393722772ee077cbea97a0432dcca01001973066dc19fd0678019fe066f019b30678c19f3139062ccf98182e5a16e074186e7fd5283ef0dc9538056a0186f5a77f67f47f02325be7be7bd0819572f44660019ba36f85a943a0418b25260019a1066cc19be065bc19bc067e419af066fc19b8067bc19f1061a81f0186057d5e057c331060f4183f064f0193a06736f062ed5fc18696a006d0cabc4c84c55944cedf210e816782e8483e91d93840066c419bf0678019b3065b419ba066d819a9067dc19ad061a01e8183e57b57a06536d57d6362742e1d95e64b05ae567f66ec1a1e5842812a30db8708041d4c82016b9b8d953a0418650019ab066e419b6066d019e7066c019af0668419a50659c19a3066dc19a7067c419ba065e419e912d6ad6e75376b672b06291ac418f707406189f3673a4060e018b3061859e0194036e9c010639d5d15cd5d93fd2d43fb61e01060d01932064c18b89b0ae40190c8c1ec63219056d07dcc941831060cdac0d7ed48da49589c834ee17b11ec53fc6d46b06ec5fe54f186c122333e62c1b267736b0019b3066b819b40628419aa066858a89a0ad59918b8ae4182533d060f8006780197c066c019a0067a818a0066c819ad066cc19a96292672b44f256e4cb89a99b814c1abd3e402e10d014f000b8534053c9983b27d92c163e431ca9e64b045dd126200197f0679419ad066b8193b066a019bb0669019ab065ed5a4183656856b4f43784aa6242622af6a815f94ce4c18caa5068153a941a042060f4187b5bf4e85f07ec062bd3addfc18364ed001938065e0197c0678819aa0669419a1066ac19b84f162123f2ac6a500987370418327e14bd4a5063dd5b434ea4e94b10034bc063d95b0e876bb262814a30d2cc0065f41974066901838061d938d7adf9fb25042417794e400196606684196406690197f066c8197b065c819a55624eb2392a6063fddfc594b8d5b8025504c1060d988018ee5fe2b563214332f87a943a052d818725b65a9061880061bc02ea50c110ac000f3066bccdae32a568162423700193d33da94c61b04ff85cc0064f419a3064ec196d065e01929065ec1976065f01969065c41979064fc19ab066a41972066cc19634610609167fa5f223027d5375362eb7f77f9063d82e04f02a361f992c116f00edb8504036e14811ac00db8720479402e1d0410675347a2db7e64b05d8018f47bb0db7328056f02e402a1d0c123973b941a054d13a1ef32e9842413e163a6ef4f551d4ed86c10a51018601e30a71ff0818ae2ff3242290019706f37a10075413052fc0064f41b11a6e93186c132a410a05506582c132a541a050e21f6e96813f377a532a41b040064a0196e0649819380658c1967065f81964064b81974065d818ef0658418f4064f419342b67e27e40638428c49dfbd3f99844d5be90ec2dd0ca010a74328053c035d0ca015f50628418bc0b207c23107d6fa07e53d4dcb818e22f1007321604025cc4c10097315056a02942841b4025c84414948418a936d42e3af6bd00a731304d223 0x41a3b0076320040068d41a7106afc1aa5065d41a79069bc1a67069a41a7506a881a7e1fb7a2064c01b41c16068901872063b418271d53b73b8062d10cc1ac196f0608840c1b0c950f48d4df4be8cd82062e419324312a543e6ba32c6633ad1363a3134001a6606a901a78069a01974069c01a6e06af87e81aa606a841a7d06c06f0688c18ec194062cc1a8306b550c8ed9e841871060990f08d0be4cd4df0c91ce5506813b6065b41820063b01bd0d0a8d0f1ae0ca9bf1985f9c4d04c80068c81aa2065c81a6c06af01a761f8069981a7206ad01aa5069ec1a7f06a901a641123b506a06d0688418b1068065b1ffc18223b477f061bc1824063a90c818eb064b50f90fd9bc18283b946143326306098cf69f190e813a53382e01e142e0feca78040069f81a75069fc1a65069a41a2f069bc1a7306ae41a2406a881a3706ae81a78069f01ab106abddf03e4192a062e419c1a819fe063a018ea5ba061b018214bb65cc6410639819ff3f06385eda8b643a041823663542761b04025d50411d78dffee3190e816765e585b643a0599040854108057aea16d92c1067a4006ac41a7606aa01a26069981a6a069801ab006a981a68069bde061067d419f77730f00648418b063c5e60618dfe2a1f71ac17f9b7c643a0448c3ea0ca01a87fe6b0418e2062ec18bd5ad3e45e42f95e3120001a2106ab01a3906a981a37068ec1aab069c41a65069b81a6a068f41aa1069a41a73069841aa3069d197002590c0176d067bc183d13216513700a943004187a065853e9fc7b6d9064100ba9670402e990c100dba9104036a59c1062cc18b5062c8fe818f562e00dba800418a6065ecc0619aeb190e8100c64340437190e01063a959018eb07c00a9322072e9cc641062b8036e9d01577eda61090418ae0f175a643a0520f800b753405f9818740f8b75410904be41b40069e01a3e068c81a70069a81a3b068a01a20069801a2e06985cec62419bd060adf8018a63ee7e2fec641904af4197857bec9731905685d6590e8108fe18a0fe9f840069d01a243f05ad065e8186e001a38069cc1a3c1af068b41a69069d01a32068a418b4066c801d0c8c1064d1dd8183852f066e616a5d28152a729531065fd5f41929064bdee9edc00679819fa068a81a350689819f8068e01a33068e41a2c068d819fc069c01a20068c41a66068b81a68068bc19b3060cc7e4ddc18e13a8062d018b60f35f30a3062dc291abd7d0bb4ce81ec1e06ec19b0776381823061f8bf96b89065d802e1d4c136ca87b95b06a1f656c172a00a875304fc5dd802e984c15f50658c18ec061f4380a8910e20f61680819232a63bf3e22e22ec3e7001a224bb0eb52e0e7ba5c63b0439dd0e80019be068b81a22069a01a2d067f81a31068fc19f0068ac1a691a40689c3ace8018ac062b81c06cc18762f67fb76e066a018b962f062bd7ac9c819ab7b4413f8422756c0fec978055a65d7192c1065d0183b061a55ac0067bc1a280699819f1068b81a65066ec19ff068a819ed068841a23068ec1a2b067ec1a24066a0df43a09bc18b65e8062b18b01b419a576b062a418ab1b07f8061ccbccd00edc9105ec168818750d874380579c7b1c9828c1863973c61b0763b25e81a8ec97a076fb25e810ec9758050c07ec3aa0ca010b25f0064d42b97a02d1bbb6bb25e812725e65a80da732804182f0b42f47a40e6060d42cc4e0aed5d0f063cc9d9d6ea52812b10019f50688419fc068e819af067cc1a390688819e1068bc19ff067bc1a31067e05d5e95bf01e418aa060e4186a53a6782b63235e05bd562561587e01cc03fb254153ffe97319057e49b4182b142817060b0af0ed83b2a5e015e9060b9700feca504182fea9f64b055b4be0aac2a42ac0066a41a33067f019f6067c81a25066c419ed067a419eb068a56dd4e97d49a5dfdbd81cc18a4060cc93a700ca967047907063d8ac8ef57955ad5a85096f56f14986) (cond (Nat.blt j 10) 0x17e453b841a04fc0006d981af406cc81b7406cf01b6706dd81b7f068d01b3d06df5ef5f85f8c19af062cc1a69062bd7b818b2357fd6a4036e8c81634bac875a041aa40feda380436950e010698c2068b17d41f57dcac97e0d98006de41b3c06bb81b2106de9ead7c8187b67d364fec87690614f18ac1daec85a04006bac1b7506cb42942992ac1a34292b29ee10a815a0842960b04006dcc1b310b106da01b7206ca0036ea1010668aa2e1ce8100a87300578559d8bd78969d4ea1ca8153a742a041a2e007421304006ccc1b2306da81b6b06d941aff06db01b3006ba41afb06c841ae106d841b2a06cd1ea81a640688d9c04f9db1d9f6ebfa6c17f353341a960a04cd5e9ddac19e3064a018e2064a61ea58a81778065941a2647e063d9cae906811419787aa00b872604186c7ab76506a94192e7ac766068c418770da8538054eea0a8177676a7a821d9c006ca01af906ae41af706ca41b3906cb01afb7ec765073760201a2e061d14ee90a81061da0ee9ca81767068c5c8ae325d68100db854056edd894e1d0681b5c974a059d4007a07e06ae81af206cc81b22062941a29765068818f41a28060801a2a6fe064c04001b2307906cec1b2006cd41b3c06be81ab106ae41b2106bc4f77a06106b1019f366012e73c7377e452473806291cf402e90c81123768778769066d019a0063e5d985c818fa6fe7b2067e0186b063f019fe85ba73a041a25064b41a27001ae006b901b2106ad81b3906ab81aec06a841afe06bdc1b2e301a018a40a306767637e34193b060d08065a418fa061bd9a470688c186976b660ed50a81064ac1935db5e64b05de022701af127069bd9b0007306bd01ae906bb41aef06bfbb6dcc6411a800b75300450619d9ad4e19d819ae001ae807406bb01aea06be01af1067fd9b4e950060e59a819681a6669001c01afa06bdc1ae506cc41aa706bc01aaf06b9c1a2d5b1064d0ccc1836061981823529286841838776219e0697617992c15be069c8197553b741a054f1dc55fddcc19f37f40d8532804006adc1ab506bc01b2806bfc1aec06cb81b01af306cb41ae306b9c1aa34c2a4dcc010c40013797a02326a17a84f56a2067936a7f9ac1064b96ac1a27201862064f01860523119c83081a6c62163d4f07f04f9064ad3d95ec006bcc1b2a06b801aa806a801a6a1968179c19eb063c96ad5e8006806bbc19bf069fc1abf06ca41af2a5b873a059bc2a60ca01060e1fb5fd5fb17f41a6898c643a0696e1d281065b1788006bb41aff06b9c1aae06bd818c1ae306c941a7a06606ae81abe06a89de1e819e99e41870062f81935063998d44060d419f1a8b973a0616e5ce814b36ae0bd192b41a3a06798006aa41aab06bcc1a6a06aec1ae706ba81b2277577d677227a83b62b05cc90d418fe063d04065ec3ea14e01985c64b041cd8c01a374ec001ae606adc18695265224ef0b8001ae206ad81ab2063c13ac5521063d0006a8c1ae406ad48dc1ab106aadd06abc1aba06bf01aa506af81af66819b1069c4186728d84b3f4063c019262419e80698c19e6060b0182f0d8753804182f0c875380419a908753080419290618c032a1dc108fd9dad9b1dcc182e3f56f246147d2bd391a49001af106aec1ab0069f81af723206ab01aaa066b01ab506ae41a6c06bb9806bb01ab47b80648419e306785ca4192757233c3ef063ac182a0669818613ee067bfb69d52417f9068d018bf00a7541041825009754304ff4019040c1004210204010840016742d1894e4842812018e200dca76053b93bc543d4386a62b7060942fcae038363b29e81dbfec7a07fb2a5a41001a72438a92c61b047e0aa00069f8a068f81a7c06aac8901abe06a9d9b018bd063cc19b5066cdff1fe5fb15b919c2cc4ccec09e5aa4ba60edd0a812e713b0ae0b9001a7c201a3c22206af81abc063c419b37f700a954704aad19018a63ad0e66a6942a60b04b940081aa9061d80101a7606b881831003 0x1070e41c38071c06c81c33071aceb01be6070bc1c2a141b761a077e4ed06aec18af065f0193b4bd879542a05ce550a81064ddf8d6901a796be5e9edba959058e1bb40070d41c2b070bc1c26066e0277a4a517a001bf306fdc1be9070a81c2e06ed0e9c1c3406f841c25070f41c610718c1c6c070a45ec19b71b617a7a94b11e413f7ef1310bb5210ac06cd8197c6bb0626760dcba4805ca9fd18d59e4d2ff16b009421304025085c107d009410304706a07506b720a8b974a041b01d59ac3b402a109810a306b802a0842016bb1287a706d941826069d9d901a78daecb5a068f6e0a810e8001bed070901c2a06ea81c27070801bf7070ddc8694ed8ac17a7066b1c969d6d92c17e366aa3b942a05fa1df1b919acac9240adc1a367aa00cb7450427a773f001c2106fc81c33070dc1be417b070c81bfa06ec8e6e206decbf0fee50b186c100c9745047f7fb244241b42c61b04566606de019b77fadaecb8a0614ed0ac10bc13b1c1ae2b72c91b04006df41baa070d41bf2a87b62b04d815a54e1d0a81b72c61b043b68f6dca81068b42d8006fe01c25065ec021d4c8106d9c8803a87fdd90006fd81be706f841c2306fac1c24070a00372dd81065e18d58c4196062862c1fe62d1fd76206c901a2adaecb7a058b4bac006fcc1ba806dcc1c2506ed81be906fbc1be006ef81bf006e801bb206fa01ac193b06bd41e93804c03f83c03804e5da069078002e988c1139065d45d11bcb06da1abc96b17356c193c83a742a0614e98ac16be5e263f067ed9e86adc85d4e986c112d12f1f853a210a047d83fb2de01d8ecb7a04f88fb6e8b186c17c007088032ea14106cb8197f06d80006df41bfa06eac1bbe06fd41bb733b06dd41be506fa01bb506ef41bff070801be206dd01ba706066f064c01aea06f3203211250f30e50b512e73d1791b512f065ac5a91944c02a5d020128025d514100742010401d04041221ca582c1cba72090402a5c9815ed0c1998842ad9981a7373f66b066f1abd9d01fc18bd0a067107e063e81f1bf2e8f18ac13e2001bf733206ec01b6c06efc1bee06ed002a5d0810dba748042a5d060100742110418aa06c83b2e9da416796fd0dba848060e950a8183a972a045fa10a986c16a6009721704ed11dc036e95010dba51804025c40c14767ec00a52110466f30acedc91090763b2d681ba2c91b04ebe0f6e8a81001ba606dafb25c4241972c61b05b94e80006da01bbb06db01b7f06dd84881b7806f84bf100e60b40a60760ef6fe13a17642606ab48632097e076a45946f806bb90cdbb18f09001b6b06df81b6712106e941b7506e901b7706cf41bb506de41aac3d1d42cd0944e19fdda696e5ce81725101afd6f6081afe06bdd79c193d06a89e801af60bd001ba606dcc3fc1b7506cec1b7706aa82ec19292ea0a07e70e26be1ad753960b041aa05e106bd0006dd41b3906e913cd9d019a3678001b3006e8c1b7006ed41b6606de43f01b7406ce01bbb06de0bd81ba006dc81b7d06d883802b82801c03a5be04d05c1cca986c162b06a98946f06494ffc3a57c5aac5d15901a7d438181ae706ad1b941ab185a973a0419ac067c90adbc1b854e9d06816bb0da532804dd76bb256811ea003cc1b7a06cc81b7d06db81b6a06de41b720ca8758056f158c02a1d181620068b419e8064c58e41af2638065e99bc19fa66b067e031442c006c9c1b3906de41bb206de81b770f006ec43cc1ba706dbc1b6706dd81b7006cbc1b6b0b70a50770677f00e03f70e10678818290617f4065ac18818e65a97f6065b418d88dd069c94069f81a75067ad067100dba52057a03fb696010d9cda8480098545042c419f42e6060a1adc19764e6001bad06d94caa1c68132a741a061c6582c1007410304006cf83a839c1ba006e9c1ba806dac1b3006ea41a3e06db81a75bac873a059e41aa767d062a5aacd990983c61b04a8c280368c4201832c61b076bb20e81003841b6806ce01ba206ce81b6107707b6e900a53220418666650785ad0679a106582c1)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x17ee001da05ac001db7066880071d81abd001db5065dc0075e002e5cc81013e036a5ce01013d81be5013d41afb00bdc59002f65b900bd5f9002f406ec402f376400bc81c2f00bc499000769c19b7001d6a73b00bb83e002ed070f400748001d94c01001d656e300ba4021d0dc1001cfb5a0001d70066a80075bc8b40075b81c2d001d6d00a5430040075ad9b00075a81bec001d69568001d680679000759c1bf9001d660e7001d65072800075901ae7001d63069cc0073885c404b40a97428040074982a590a01001cee4f2001d3b073efb1950a41001d307ad00ac801d4c881001d2d4f5001d30074b3b6e50641001d2aedb74190404a5177001cf00a52f2002901d3f06ac40074b95ac0074b41ced6e8001d2c073b9b980074981d223fe00a802f00073a41b38001d2500943110400748c1ce6072840073941cb2528001cb1074d01c6d001cb000c6215040073841c7f001ce2675001cff0698c027406ba80275072f4da40073e4010c8581001cf7062c80073e9e980073e59800073e19b80073dd3940072d53b00074901b3e001981cb3ec651090400680a941080400660a841080400640b741080400620a741080400604a501f0b54108040742950420101b26b01a677001ce006cc00072fc1aed001cbe060f80071b42d00071b01bb5001c6b62b001c6a06e9c0071a429084201001c670842108040071941c33001c6406dec00718dcf400718824c84201001c60067ec0070fc1bb4001c3e4bf004071cc1ca6260003072b8019505c1003070cc1d904201001c381f2282001ca9071a41ca4073841ce2072dc1c7b071c41ca0070c01c373fd1ff2230064215042a5906014ea0689d0f81baa067c1cbc1aeaa9b973a041a205f446a5e706dd8029d4c01729641a0402a60c0172d72e6a67636e673b06fa41bf406ee9a8019bd06fbdefffb195241001c610718c1c6d071a41ca2071bc1c711fb070bc1ca1072e41caf06dbc1c781f81e94ff637069f17801b81975067cc1bbf0087537041b6b06ef01a3e00854300419770a98438041b640675a0060dccd4197f0679dc981b7c065523063d661f996c17064b7066e8192e064b4186d5a36e5068e8186c6e006edc5119bc7ad298206ca81aae06ac401f316472600ba8350459401f0071a01c731f1071c419fb065bdc901aae06cb00071e41c70071e818f0063d018f672f062e1cb81b34001c3c071901c62071a81c66071a01c60072c01c79070e81c78070e01c26071cc1c6f072c41c6e0729c1cab072987c81bf906fec7bc7813d98b96dc1941855e81bb632f065e419e17207d3f41834063bc18310669819a95e87e8241bb4067a81b631bf7ee069cc8a41ae15ad069d4ec4998187177b83b952a052c1b88025484c1952a61b0419a1f2a56816230661196e100d873204bd7ecb5a04da99cd995dbc18346707bf06ca1ae1af80070fc79c1c3d06ffc1c39072a41c72071c41c311eb0719c7a01c6a071fc1c68061a85cc5d018e806ebc35d50e01067881b3b065bc01d4c401062bc186a466952c61b06d4b186c183db52a068f6d4a8173db52a051b04a03fb5ce01d87e65b041ab5fb256810d8741805ab0198eac193b060a002ea0c8106cd46cc2bf5fb29681733a53c91b05bb80070b81c62070a81c7a0718c6f01c391b9071c01c7206fbc1ba00688018b90669019b4064e019a100fdb7205ced50a81065f403ee1d4116200fdb860418b80fd8738061f72d6815f9b53c62b041ba4001c3a070881c72070ec1bfc06fe81c6d070f81c641b106ca01c35070c41b7806dd81a3506e9818e63787e7063b98ede9179dfa1cf57d8186d5f8438087b81b2a16806d91bc81b74635774001c2506f9c1c21071c41c3a1b006ddc19f7066ac1b245e862f065d98f419785e1001c20 0x11f8106cc5e05f86943cc1f02841f41ec025d04c127607298a908945ac8e48e819ed7fb074d616ea52812231b077077100591b064e02e83a43e059c1dab00ba530041d381ea1be07f0f843226f005ac8f02946d0d085885903e07e019360b713f26d061b03d81881d3706dbc2a400a41fd1c6d019be00ba8710459451680650ad16d26b07a8cec42e02e4684ed8294c820116d074b01e8036a150112976568623e070b6e13186c1069a4488007f1f80097535046b84c41d69069c82dc1da07f27b912612907700a74300419b6081a37069c01a291390f323a5e2025d3186c1ec97419048d82800181e46a46a079c1f01e8014c84c11b1071d4a914cc1cc1bc4e819b3265263126066f031fa1f91340dc6538050063c01dbf3fb063c5a07d0758801a11a0067d54bc1d2212917e0aa83b752a041e77005dc5d87e07a85e08c84c0192526226f224602f821d442011a21a0063b04c041ac264079d3b25d46411fa2c1e36bfb2681074f02a01d37007989ac5d08806b02f803194d4126f223011e11d41874001ef4068e8007bcc1dae001f2506aa4007cb41ef506a9c007bf418a6001f314a2001ef207bb9eb0007bb41b71001e7806988007bac1b2d001eee07ba81aaf001ee906e88007ba15f4007ca01e69009858d00260476001eb507c941e2b001eb607c901bfa001e6c2f1001e6ba54b62b040079a41926001e68a93b62b040079990fc18e3001e65064b4007abc1efb070d4007ab81efa078f0007ab41834001eac063d4007aac1b2a001eaa070a8007aac1ef506ef0007aa81ef406688007aa41aa5001ea806a94007ad81ea7074dc007ad41ea6078bc007a941eef076c0007a901df7001ea3075ec007a881972001ea1069b0007a801cea001e7f42b076d80079901c38001e65432001e64076a800798c1cad001e7c07b90cec007a9819e7001ebd07a96e76e9a81001eb6069bc0079e418e4001e7f06dec0079dc9e00079d81975001e75067f805f646a017d5d6a5d281001e6706b9c0079981b68001e6f3b3001e6e2f7001e6d3b2001dfda8b653a0405ec2f9001e69061e803f01e873b642a0405e884a972a0405e62bd001e3d84a962a040078ec1b3a00fa1cea50a8100f99ce990a8100f901e637e2001e3107a858800078c1ea403e1078bc1de7001e2e539642a0403be22f001dea627016d9d6a5c681001e2e06a8c0078b41a66001e3b078b01aff006d14e904281006c93c40077a10e884281001e26539610a040078914e000788d0a584281006a94e504281001de5438610a0401a6328410a040076ed0e084281001de15b3001de05b9001dbf3a35fa005fd4dd0428100e805f41b2b001db3073a40076c818b2005e81974001e30068c40078bc0372e881001e2d070f40078b019e0001ceb7bb001cea72c001ce9073a80078a018f7015b5ec00077b91880076dd4d40076e01aa2001dff074b80077ac1ce4001dea072800077a41ce8001e285f5001e292b1001e28077981c38001e27064980078981c22001e25074c80078901abb001e23078881a60001e22078841b23001dbe272001df5062fc0077d019e0001df100b9852040072c41abd001cb000a9856040077b81964001db100b975204053106fa80077d1e800077cc1aaf001d7600a8654040076b83fb61201014a81af2014a402a5d181001deb070bc0077a9fd80123364001dab0769c18f6001daf075bc4b80076b81dbe073d80076b41ba8001da226a001db9) (cond (Nat.blt j 14) 0x12f71ba32b07ccc19e8070ac7f47f0213117b32d2e1075e03c81a3106bbc8dc39c1a7a2006c99481251bb07cc81a2107cc46e419e7070a88948883fcca8bd09901ee9081ef47321650f00af17e2e0063dc3c43981aee01a2641c4906e81f31068801f301b8067981c291fb1fa1fe2772300b9530804bd09901a68081d75068b89807e031631790ad00abcab87a44cc1aeb1f50172620699842611211b707cb819fd07cb46d419e3070987e07dc38c30fb3262f226b2bc063cc1a2c0eb4771f6a5b843a044b82a802290f93241261721242ba063c4bf41d7147f23c0e901423f0698c19fa27407ca88f81f311221373419b20831b11b01af2e42e1073904b44d81c233291f30699129048cbf042b62b51e512f06b9c7c40121069bc1eec1221351b52e0012067e09c81f2f120135069d88f41a6107ca031212fa2ba1b31b44a432707388afcc883e43b911f12b5ba7c62b040250067d89c01f2d0fe1331f01b400a87240492f62ff2fa2b954a872a043cd0ea1ca812652ed301a3b0dca43804abe153186c1077f292e1ca81a4c872a0501e01e106ba0e946fc88d1c40201f250f60c19ee2682322ec2f906aa44850acae01e2d1e743607b846943d47990e10f801c02a1d1012bd5419ec26607c8c3d04a41a6a270231068d41efc230066901a620b20638834380fe0ff4290fa12007becad87941bf732a710a0468991001019ea2640f2127069807908e8a90be51911d08ad28c1a3d068d06f08ec3ac4988f0ac4b906803077d6d53186c137f37e1fd00ad0acc6cc3f41ab51bf009901c8bdcbd8bd4bc81b01a5f08e26b1316488000731b70e10fc2651bb2f02ef2ed2eb0e62c6a01de006ba4fb8fb4ede15298ac1843a62b044cc4c0b8c8f0ab1edc40c5e88c41dc1a2c14a809fc6bc3e41ae6ec974290402ae2ad4c6b43dc5f81ae422f078005fc6909f87ba4c62b041b7a068a13b48d059a94f186c13b5d8eca5a06136e8a811e5006c02c43d47c46d4afc8d84942c82d08b8a8c6d81d7506b1af0a41f0278372b84c62b05eb85a85b8c0779804819c6adc7c194b94ba0ba48dc3acf809e510b60bc1ba32e9d086410e51e42260c6c85ec3d43c83d08aca808ccaa81a05bc3d8021084411ab0a01b21ec2a436e0778c02a60094211043b06a81db006ae41a350f43bf12454ac82150820116000a54130588ced85ba7c61b0589d0a9c42810dba42804027c27b17b0e506ac819ff0031a3cba7419041a2d37e008b542380b134788d9c19b1138b74c61b07b2dd064127606a90009717b0a530f54ae089c7c87d0b94e942c019fd067d02d8a98a901d65068e07845b12ec1f08dcdcc02262c01d505c10ac342f86dc89c5b132b62b716e523069e419f13ac0ea1260e77a2754a62b047b43ec029d04c1064e0025d04414a356e2af26400a4211072ea5064156b0af83a942a04dd8ddc21d0820123c1b712c83dc62a04ed09b0dd80102d46b87f8a2ab1630782ad2ae1fc27627407d0704a32a8161067fa0e990a8123d068b019ad067a01a6f00a953005ddd1f51ec4804958ed9a49a57c401caa8aac5c47e45a8222b2734bf07a0bd2a51681b417f0f407e23b23c47c072a11ec1cf262c6726761b313d226773774227069129061c818e506db9ce458c02a62222a92aa 0x10020caa801437670051240660679001048d4b8dc65a0400c4ac00cbd400d52f500328008b00d4520fc7973132241cbc84a44a8ad8a84183367d077f0be0bd5b9045ea17a222067c81bfa2fb085b4d9cd942842801aa832b5af1ea00c0fb4d845d58b18bc44a035e922107ce01aa827e16e36d1fd2221791292a0077ec88c19f106fe55b0ad59f0ba99fc6c41abe151a07ab2e9506413296b606aa0280898284029b483e4b58f12727e077e49d0498acd9e8ba09fca841f74175a8dc65a045804e87d8d941f6d169060d01d5082014fc1e60733270080f6518224223120072b419fa078d03fc4841f6412506ccc9f019bb0043d05c3d4e1f822627c1732252771af0c18ab222083ecd881bf3137077d41d36003388588949ec5c88909d86b82062a859cd8cd98be46d0ef800841d5248909e85c488c480484ab49e0192b06694b8418af00423c0042ad0032ad0022ad0043c4dc00cb94020aac020cb001cbdc018aa4018aa8018cbc018b8001c9c80183ec0143ec01048c00c4a00088a40749987a020e71ef0e61f90678d78c0701a2207cc899c9989941eea069ac91261201bc))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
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
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
