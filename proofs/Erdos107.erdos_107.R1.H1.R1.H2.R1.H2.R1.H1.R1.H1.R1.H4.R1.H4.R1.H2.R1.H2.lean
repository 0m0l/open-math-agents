import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11fc23100c96470403195141203985cc010c8501143982e03a42e439ee1314ac11b11ea439621a042a5952011a9008848bc7ec7d48d08e08a920f200964220437250e0113916613a00c96270610e58ac116f0b1439652a04c17a0e0421650b0401fc0fd2281e61fd2211ec23622d2312241f21f41ee1fa22300fdba5043f82bae5f196c116370036e5d0112a0731720ad12b0ae0f80f200dba700403f69d0106412f13c512130553875962b0550be06a0fd75280551aa06a5a10e586c106d0a6b84c92b04d0dc9428043882a420b70ae0b60750b4073007847e07c82b21ea54a8187a954a072ea5824100b95250550e586c1421960b04036e55010770db543806d5324ac1007cc3a06e47b07f08847bc6f47a07b87e06dc4c03e03e43fc02e4c94100b9635042b45e83f80248414100962020401884041cb961090614e586c107451516d1251390760e3ba9c65b041c84a950b400c942504032509c150865082815001084041077cb94109041fe1ea5068107487a953a06ea7192c1cba9649054e590a817000b51e01791aa1e51e91a61bc1b51a41ee1bb0670fd0680690e5879310a041a43f82d83e43f5d46010780076536045981d8c4201853921b072e58c6411e1d258ec1074310805c00ec9450428036e50e01081981bc1941b44bc1ac1884d401791b517b1b11a31b01ba1be1e30db853805b0f171d0db8728061e594a8100a8534044b0d130b94c62b06e1718ac1839421a042a1486012d95084241521640b042a150a01cb9640906e17192c1879642a04031908c1005ac6946806a86b86cc5a4c0e234e0f21383d14ae5b10ac14bb1084241cb85429054d9086810754218072e590a41875964b04007217d1691631781ab161843921b0436e10e0100c9653042dc36e1d201879654a0436e1c60106eb85c94b0470f5879621a0550d886c10ed0a85438061ea59681ba8c65b04a0019458837250601009421104196e1318ac1ba9c62b042a10860187a921a06ea3252c10dba87804017512b16c17016313e167139875943b061d658ec10094317072e58c241cb9632904018c4001546321a0470dc9408040325914175dc94a04025900811801904041004d85a03fbb2504241ec94319041d50420105431080661d50e41004a44e44c04bc5883e180fda758072e9cc6416a9f6e4e81537310a04184014c4001068067069004a849c4f04cc4a44dc1e9761969b004bc00000fc1000009f044e84ac3c43bc49c4904e44c04984d036ea62010fecba8043fb2e2010feb988043fb69e010feda880403b6e9c10feda5804036e9c810af0feba08043fae8e010aebac320a041b83fb2620175c6506ee9f196c10db8708061e4c82812661d4c64100a75340419429cc8201873921b061ce58ac1cb921090402e58941003bc3a03e04842dc3b8294c42011a976e4e8126e4f24ac1289003bc3ac3a83f42cce44293b194ca410770053102040314c801cba753904032549c10a7510807b2484241875921b0400ac0e20aa008753505206eb87c65b041e4007c0e30f10bf0bc0b10be00ec965041d94ca01bac653a04032595c111607261969b720e594a817403194941003843942dc1d42e02883a8ccb96519041ccc0765108040314c94133b2544241ba7c53b06e1f14ac10a731080436e1ce01873951b0400780e10b70bb06b0ad0e07c1819486cb96509041a485d94281987c52b042a1c8601001dc2ec2a42981ec2a0026194410a86538042a594e0176a3fb1a81cba96290402a1cd010a83108042a0c8201839621a0660f18ac1ec6210904007d0af06507a07f07c075241d4c820124bc9875290530065325053c6521090540a75218069f6d9681001802a41d41a9e0760640a807806ec987539041d4c4201c9853190661f196c1c98210904036ea001cba8769043ea086010fa8538043ea1ce01ba8c52b047879653a072d94c641ec6531906a36d9681dbfec6a04006e072000002f0418f2e594a41b96ec5b041d948601ec521090401cd009875104025300dc9860404c18c03f72d0101200000cf04041d00db98404039b00db9820403190db98580402970db98480402150db98380401930db982804011400dcb9104000000df04e0fdb98804014600321030400c4003210104000000bf0400002bc100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x107900dc8ef8ed8eb0ead122a70c56df2a4a81edca6290772bf9ac1ea921090402a58841fe6431904ad08d920b7310807f9884241b7ca43a0690f98ac100e80ecf2a7992c1eca94290799084241879421a0403a600a964307b2a59241edca64904372a5e0100e872a3992c1dcae64b04372a1e0100ddccf4cece94dccdc8d84db04d89bc1f81fc9c0280185d1fe50c88ad06b49e8884794b907fc70751b617ecba961904bbc8c87e61e590e812212feec6431904bcc6a46c831be23d1bf87a943a046fc8b088c036e36733836437736d1f8226704c45d488c5f09f8aac8a05d88a88ac033137137f33536d36a33b33736636c26a2ae2762772fc2741f734e1f81300dc8438049a07fc8a488090096327042a58860122a2ed2f72ef222853962b046e836a14e01dafec8a0403b211411b61b5a8db94a048c87fc7d06f8780032e37136d36333d37632c3643322601f82612a52b50087431048e8029d0d012f12691ecb8c654a043fb19601123cb96219049c07c09bc7c46909b435cc420100d7434075ffb1281088a46ac7ecba46986b0032336d33132532933b2791eaa7dc94a047d86ac369d460175a843a04688b94033d3373603640fa2352041c36a58a012f2b96c52b04032d00dba9505807c0bf00cd872751222395c1c436a5960100cd8cc0cf48a4be0c90d8cd88cbc02ea59c10f222d0f700a9866045c44e46d6086582c1383fb19201dafec6a06ea7b1ac12a60feba58043faea2012bb0fa843804ae402a1c90100a8744045e068c6cb2e994a4171800da654046a036950e01cba54290403313242e83323202fd2bdcba9639046fcab09f039c9941a81a4ae002594c812b506a06b07700c9547041b01981b76bfb268106f0da95380436a5ce01cba954905ce550a8100bf4bbc7c0ca0afcca4bdcbd0ad0bd8c80bc07cc3fb2de010fecb58047c83fb2d2011f20f25c7bdf1ec583fb252011fa27f10a88a812342d8313627045d2ac2aa7c1801b018418803b151410620630640650661e017706706817406906a07300bc4c8cbb8ae4afcbc0bf89a89f49d89f8a83261d52411a326b0e50fda87804aa194f10ac10bfc654319076a3b1ac100a8654045f726150a4116f16cc64210906e5bb12c107200780abcbe8be4bd0bc0adcb9f261d8e4112f131272273275272610c6410b113226927e0fda748076a7b1ac10ad00bd0aa8aecac8afc9b899c9f81948b84c661314ec1943c52b041c402b71b82e32bf2ba2f227c2e82ec0bd1ba0fda988048842ec8901a871ad12b0a1094310804287b1950e41077cba9439042a50420106994c321a049ac2902802849d47f489488828829c28c02e92bc2b82b52ea2a02752b72e12b11261fb00ec655072ea5da411a312517526326f648c49b43e48cc21cc42010873208044ecd00c654707b150c641076543807b1950241ec6541907b1950a41217540a045ec4c82a5c8601ec64109044b5ce590681b97c42b04a00a8c9c0ae8a9cac4a842ac1e85ec65219047bd0dd4868122919ce5886811c6009849f4ab50dd94a81739652a042a5d0e010db973806e5f152c1008eca9caac9f47cb2e595241065239076542806e5314ac100c542506e5b152c1ba9c54b042a590a010a94218041c8016e26b2792752722a227423227e26e1bb1b817007c06d13c06500c9545041ac19402550c814c36ea120112f3402150c4150210c820108532080491e31b95c8ac1ad0dd9468187a964a046e421d08601009743006e5f14ec1b74c52b041a436dd0e0100999c0621e41af6c7a8023627822e2660db4bb6a58e411fe1251f2008849909b49c4b3001d94d0184a963a042ac2b4013a26523a27426123c1fe26a26e00cb94104036e51013d01a513a1f10fb382b0210c420100431020436d04201b4c321a046cb96539072ea596411f517d1a51a2b96c53b04674a963a0402682260e3849653a0402a1d08116a0dba74804022823622d222) (cond (Nat.blt j 3) 0x41f52b82bc03b295414e9474b87c53b049cd1a05ac03b29941005210307b19442414b14bd3ff1200e50e687ba75a043f85b44890e594681739651a044843d83abb2a5d64113f161013f939d3a52f13f13fc32e22b01bd27d470cb87529050fc9e529803f652152a4ba52652752f5304e74003b2a4c1b9ea96a044f0032a608142143d14b8402e595410e30765318072e54c64113606613b3a3013993814a0b8823a23ce8c04bd4f50694364a24ae013e93b0fb53914993d12f92f149cfc0fc4884fc8290288c1c294fbc32bc1e71f62e03b43604a13a04354ad1eb4701ed0fa87480529404ba5254f24ef3eb4e23ed28784e20a841983d90cf2e1d0e414a3191f91d836a1d2014a900da98404aec7d10e004fb3e75214b64ee4eb4be184d04d43b03f0c00dcba1044b81e0927c0d1fc02ea1dc10600f042d4794714a54352b8012d53a13f53e13d0fd0ddcfd4cdc42ff2e0b93c52b0529804e94e64b94f24e84f63360763722e33f93fa013a13c53d53e92c138e61d0c241987431904cc8a3b53a93b63ab3b400ef92b4f832ea10e412a13a1377012d53c0ef1380ef52ad3892c52f12b538d3d53b13b402610c411b00be06d6048c02a61181ea94309041c802a50d4100a943304010c4001004320004eacca4850c4281edba439042e9082013a933e00a942704e984c6152486c10db854806e32a5681ea954290436e5520118ef0cfcbe61d254ec100a931306e5728ec1edca3190404e14764ae4b8cb87539043c4fb90e83b119a12994e81012912a11ed2ad2d12e12f51d51cd2d51c52a802ea508126c0dca94805c0db84080436e10a01849310a06124c828198421090436d08601b4ca92a043ec02a4c84132aedca32904bb42d0c4201b96ca3b04baad32a4e81329a93e52b06e1f296c1edca5290772bf96c193a521a07f9484241011991d91cd2a10f91802e3b2a58e4128984cd49bd0881d0c820142d2e03b5320011e51cd1c0db12811ad1a51dd1c90ed0f52951b003fb68013700b80fea988042e05f05f4db85f8bec8d08883fcdb01b76ffb2a8107e409dc9a0cdc8c7aa50c6412f6231b8ca94a042c3b2a58241eca96290499c9e8980bc4fbced2d0f18ac1b54c62b04eac4a836d0c2013ba121e550e8127800b9545049d80473062eca9619079950c241271ca9e65b042ea55201010e91b91cd1850ad1d10a4ced1acff8ce90f91c8cf1d00a976107b6e9da410a50a606d75c69e32c0602fe876943b05e0603eb0ba753804a9828972af0610a137e064eca631904fd45edba6590418fb299524107987ba63a046a41e86986a01941ec6d8046546b42033243043533146242a43837907c50ccc02a594c1061068edba649076ebf9ac11a11a200a9641048075edca75905eedc651905ce994681839651a06e329ce810b8310804043e42c642b82bc2ea5ce0100fe64305ce508681739642a07d9084241010810d0fc50e90990e509d0910c4fbcf90c84c810e002ea610100ba96204c80036ea1c100eca9704bc0b88036ea4010da94380403b250c100ea94704190eb09b4194198d30ab72e1d5241b87c95b04184cfa1eea4a8136bb87c42b0403b255413b33b627c3b126d27f166167eca652907b7194a4116b87ba65a0403729941166257165070eca9769045b804213f43f34263fd3b63ed0623a169b00eca6704e3433ac1f20db9708047c8806200eecbacfc21e994e810ba653804d83b6e98a41b87c62b061e98868136f00eb4b90ec4ca8183b2a5c241a97e65b04afe653190418003f03f83e00d81e75803ef3f73bf643b97ca6b0481e55403ee3f62bdeca651907b7299641879651a04372a6201eca96590403f13a83bd3f03e73ebb87ca6b04f32e44dd09b4de42a403bc3a63bb3ee3e53e936900eb9630403aa59c100a9871042ea1ce0100ba8720436a1ca010da871804036e1d0198721090436dd4e010db7218046b7ca65a06df298a81ea6531907a988424136423d369 0x185a962a06a16d8ac1fcba969041d4067b67766767c66a6656696736636326720ab0770ad52a5ef7c28c36e5ca01721960b04f06b0a20aa7104b40a43108050ad0749621a0502ba46936e4e810feda4804a12787db95a0530680d87218043f61d201067136bf2e28117106987a962a041a41a8067137b00fda84050abb6a1da410188d8e19b58d99a19b18d18ed9918ad8e81d036e5d20107c743961b04ff4ff01f129421d04201749321a07b2e4ca4184db93a04361042014f45b9079749653a056e81f81be1254868107b018f98e97e598d8a98c01ad0d060db9528069f6e5681521960b056dc063f62d63a5fb5f763562a62f5f562c62663606e681bc1c13b56e91991f96c81c52d10067ecb9609046e418bb2d90a415c02d95001069006542704b6c3b0dcb62109049f0d38bd894e500ba8570434ac4352aa0db942805b017cd8b615258ac14b6a8dcb5a04cd76bf2d681a54b62b04c8006205ff62d6325fd6295f95e8628061346b5631f00cb955043881892fd6932e7a9ac1616ad4e588681271953a62b061eea568187dcb5a04361d0e0176a1ee56c13ac0dcba8807b2ea5a41018897f96f57c97f589d60dcb8780574b45796435ab87b543a055e85017fd88d7c97bd7ad7ec5fc82cdcd733e33f371151844422009543005083b2e54e41017f17b17a17b97e05f0928713d60b017fd79d7dd7b4736fecb9429072e7992c11e326f017e17f17d17917f57a0436c3c0190c9411e227a337017d97e97997897c97a57ec4845d90dbb2e5da4136937b2e58a41543962b044d11cb9e65b05ce54868138cc11c4021d0d81017bd7ad6a97d178464693b2d7992c1466264016a17b56b97cd6a97817c96fd7a56e7b2e58641ecb9639051f95acfdd0bfb2e59241464ecb965907b2e1da4100cb855072e3996c146742b46543742c425466e652109050979950c64106c06823aecb9529050ecf97b2d50a413e5016e96d17855f95f16896cd6bd7992b52c8b852c4b80afd2c0af838403fb688100feca40403fb29810b33fe0e923f1ac1ad0a24ba43f4235221fe1ff221461d484241985210904014c84010db7528042ea14a011c1f828c1fd58c7972a3996c10c7b08e05a41a42ea54a01016cd6a0188185486982c1b7ca52a04047f5b05af5b35a55b81c7dc7e079e994842413f8b96ca5b05583b729424126f621a50b050c8057e56b53e47a5695a15ab5aa5ae57a5b35a03ee0723f31ef1ee1f14aa4ab42d4f242f17d0b942b12e561494fd4e10b9100ca96506e32992811321f5307803fe9950ca410ff12143e52b1ed653a21b0594e906c1dca210907b7290641b95ca2b06e5b292c1b75ca4b04e98fd4e9e99084241b54ca2b04fe805a653c57d5a157e0dca658046b50c90ce50e8cac10f50f3011a94b95f95e95c54ed4e559d5ed5c168cef8188ff54c54bcff8ffe1e5486813e21be1bd1e00a83fa00b8746053811e05a82ea10e0116a060061306d87ccfd47f836dd52011e81f800e6545047d87e6df290a8100dca950772b996c124783b7298241421a60b046b7ca54a04fad50e986c1954a62b043f4056052d53957552b56343c53c56d56c781ecfb43c0ec0c24ced08848d3c06c81a2df2a56811a3edca619046e05b254e986c187a620a0436e54e01edc620906e5718ac1014ed4e15950d03a0ea250e98ac1ca94319046c05e805655205375311340ba942804c0ea875a94b07f2a58241fca962907f2a58641eca952904d80c983c402ea54813b64b433e3600e8361014f55850a558d4c13b53e14bd0a90ac4b03c43c84ac2905d11c45e8e4bd00eca6304a4e800fea65045193b84db19798ac11370f61aa1600ba94380402a588c12ff0108d4d05b03d05ac5a4052253653a42353c5284f15265294eb533422)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x17bc7b37b77a37aa7727a56a36a463698753090401d94c81cb975390599e1d6e8ec10054303055b05b0ba58e05b929c5bda8002ea4881324edba3290407aa76c7a17b57b47b376e7a277f73f7af7a47ab67b76a00875450401d50c81cb95439042ab65fadac10eb62180402e589c16ac876921b0401d884010d972180589468dc99bf8c73973762cda9fe6b0436a5520119cbf67ad9681a9eb65a04365486013241fc0ac26719900eba6304df4076277276b77b7a353e160535139437621a072e5d8a4101db99a02907cc7c07d4ec0073a72b76b76e73e77776d66877b0e4079006521304019484416f34ea4ff4fd5305381351e96c81bfb148641d96ec5b0418c3658860196ba52a040774770760433b97c52b044844b4076d63e16f6604f40a201d99cfddb5dc5dd9cb1d8c4f42dd6bd8916c001d50c0127400a87530428c400eb62204ef803fad94101ce9c9ddc58e1cf1cfdd8ddb1bf18e5ce1da1dc1cf9cbdca42c96a97fdbb09a56ad7adb902b1588018c84810b400e6325041d18e03aea620133800feba5041948ddf6e24b900e6530053ac2d0c8201004320204010c8101db4e53b0548821d082012796a9fea965907fb2596411b02fd0fc6a8ca5210904be080f936eca62109040298c94197ba62a0612e98e81849721a0436e1060101ce1cd1bcdcf5ca1c99895ca9c901f95d97adac130a10f5974a52b049edba509076ebb16c11a7fec5109061ee98a8193ba62a065d3146c10e30f0d8ec97a046021ee94a8128380036e1001d8ea97a043fb6120101be9be1ca9cbdb9dc99afdb95bd9c957ddbf1bf41c15a15a56a56f5a89f53559a945e76eb996c14fb63d3260e30dcb84807b6e982410e21734bd00a53250612e94e8101b8dbd9bd1b85bc9afdca5ad1c91bddb9dae5bc1c801a95896dda9088558d68d9f01913e81b43fb662016b60654716b44b94ba4e20bf193d42f521bbd95e62b07fb18864174d953a075fb196815c05eb6fb6b95ea6f5fec65290594f28ac1dbaec6b0772b98ac12f732eca6532904032a59c101bc9b8dbedba5ba83d0ee10d51e48cba95290548c600e6525059c36a7996c14620da9748052a9d25486810ae01a85b85ad19ad1891d52c128406e36e06a06e284a953a05d2a54e814a44724af43c43f5e966901ba1bc9ba5aa9b81aa1ae5bb5afd5b0018840c14f7313883a42c08b479c1f53b15c80361d08100d8744052843fb5d2010a920388ea939ffaea5a4146a0ae84a521a0492b5fae9681eb9fc6b06e9718ac1fc621090406b06be67d6e76b26ae6b46e21780a6214815d58eae58842414b7a952109042e035d486011f5fae5681eb9fa6b0406aa6e16ac6b86bc6ae6770063210053e55b98cf2e7e9ac1063fa62109042c82c406b367366f6bd6aa6a46a86ab6b86b46bc3003fb2d0100fecb6043881f838c3b02b03a8c0615690b606263662e245b019c1e500ad0685a82e22fd3260ae0af093d59069681b0d8c6e82c81ac2cdf019f9aa1aa9a95a85a9d9c1ae9ad5ac59d9ac03883b14bc1f43ad5a18b4816b4ec482f428d2d94b42941e41ed2dd0458d42b0284036e548100dc95604c0e70b30dcb858042982dcbbc37150e0153607ec54e62b0428428ced4e8b6bfb168101aa99f828c19c8b82b42dc380067d6a90ed082881988b42b02d82fc067c6b167f6696ac6a16676a867867e66d6a70ec5b2e7f9ac10bf0ab0e00e153e62b4b74ef096310807b2d8c6416210e052307f0b607106d13f4ab681b00259480106e0096530052f81f836d486015782b20722ed2f607ecb5e62b040399094107d0dcb538042aed4f98ac10704a34fa072121d2d8ec10750a62be52606e0720743a6373dafeb5a04063663a67a0dc8748051c87e65b053d8feb5a04ca436148601327 0x1062f818ba061b9eac18ac0628418aa7f50b4061bda22717f7af061b4182506099b5dfed9919d01871061c1643b5155f14cbfc1e83b4f88b16d57f4ad47b4775f5b94c53b059c8384fd09e4021d91410076432059b02a00190c9c16a966257932a00ca52305fddce171a00f6309ce5d314ac11a1b8ec97a050bc3fae120184ba93a040062b418ba06290187706281e97eea1da410bca87b53b0403fae9810f00fea848057c05dea3b25e81b97e52b065cf14ac16210018a3061f818a5062b018a8060f0187f061dc186f061e818780a27e96326621f5076530804777c060f7fb14c2415bd060ec183d00fec55050988d9fc02b4f8067e0060e2d4f14ac11696791370b10fda848042c418c5237b93e52b048d40061901870060d41877061e018a5061f81868061cc1871062847b868c1f19d847ec7e2060d98fc2a2e5b2d6c10a862a0a9060ddeed8d4eed8e88c42a84cdb802ac28db882b41f82b88d2124c86812320623ad12d0b101db818a7060f41e56e02c47ac1e057755a77286315b3da9eb6b05cd003fb1941feb6539042dc2800060ec186e061a8187b061c01871061e8187e0628c18390740750ad6fd0f11e7076065238a8db97a058f42a1d02010a87418042a1d0a015aa007540205d2594281749310a05d24c8281749651a05d2594a812dea01b48909221223b93c62b0565c037189410dc6548061f719681a7dc65a05518c4281a4d873a05aadcddc81db00060e81868060f8186c63115d0e58ac176e76f001827060e8183d060941866060f01e5ba46cd865c320a05f905e031f65b7743921b04376b001826060f8186c060881833060e818390618c186777d1b01651df8df818f61d6e4ac1daec98a05da07d5dd87d1dd08516310a0566a2d96ec2b0693658e810018207f1060b4183e060cc1834060f46a84fc029d9501225da7ec6b047bc7bae4f086c1edc210904f00dc325051a75dc3b04f7bb33801fe5fbc182a060d81833060f8182c060b5ff468c4e32e5d8e41cb975290429402e5d541629feb9759072e5d0e41076320805ed0cc7fb194e41653c21b04c00653270765fb1ac1fec2109046fdeaaa365d28157c1bb5e5a4d953a057d95ec2b047b807fd7bb7e00609df9818307fb7fe7f7060adfb82b47b17a85ac7957856bd8857f55e55f1e98006099f9c18237e5060b8182a7fd7f665aa45cffb2e5a4126a1b6bb2e281daeb98a05cecdbbfae5da4124589e98783f194c6411e601efdfddf9dfe5fd9fd1ed1332850511e91ebc30a65e31f05a800b6525055d007f77f206089ec9fd5fd1f95ef5ff91326ba8753905de6a1ed96c100cb655045a1d99cf1ec3fae59641766437650a0568c1d9482017af3335b2cb521090402d4c941a87b52b06a12d4ec11aa0a8410804036a10810bd0ecd8eb97a0761fb16c10a2fec52090407a27f27ee7e57f76312fe63067262e5ac5a301ec1fb1eb1f85fb5f8de85f91ef5ed1fc5fd5eb9af88c82847b83bc190bd41958158b1da4962d73872e7a27395777a40a05a707700edba1052c41ac2dc2a4eff65fa9ac10b73acfea631904e9c2d007aa7a87b97bd66c875b93b0560db9208057c4024c808101ea1f91e99ee5df9e91fb5ef01e41acbb59bd9a07984c839dda5d84fd5d8f65f996c124f942101ad5f95fc31a401acdcdcac01fd001fa9ea5ec9f89dedacdac8025d88c11bc849621a045c801d884810da8418045f1d0f45b40ef0e60f00e8cba972905abc07777b07e077b7bc7e47ac7b376000653150419dcdc58819039c7875ca2b04fb54b05e15d45b05e807b97bd6a97af1b4ca953190654e886c10cfbc8d007b577776a7aa7ad7a67b67ba6a677534e6391b706e452117d5ce9cc8c5f62702b55f81341b1660b96ca2b05ca4a89e071feba62904ed4077476776c) (cond (Nat.blt j 7) 0x50060c802595101009654006df195281b9c654a042e99520100874340421d0c2014ec0dcb73805fb1ba6e57086c173ba21a05ced94681439510a07b6e88241651a20b040065f019a8065d8196f0668c197f061d01adf8cd2419232ec0609c8064b59e56a1b890e5952886c100ca653051d1ce5506810aa65a421a06e57292c1feca4290402850019a0064d8182d060b80250c4c10096317040065e01974064e41935064cee5b086c17a33ee953c21b05ee95cee3b256810feb878040064fc1966064b81930065bc1978429095310804fa5fa55bce062d8c4fe001971064b8192c065d81964064f0193d065b4196e0658d5651f1ec4ae9ce1fd018237f2063c4da109cd9ad4f086c16bf6af007310204e8018f90d87108043a1c420187b654a044ee1f6e4e8187db53a05fb9b0fb12d36b4f60093102076d7f92c1b95c64b0436e44201fec642906e71886817bbdc6e42b07f908424100193d063d819657330a097b654a07fb19524100193e064e41937063e41963064c4192a064e818f313f62a060bccec02e594c17e3cba97490418ac6316266a47ef062f0ccc3063999edaadac1cba5ed94a8123f001926064b41e04a1ab9d9daa5db99e40064c8193506494192c0609418fc064e4192b064b818f4064d0a882d4182a0796f30772f30ee6ef070849651a05c0609871750c4a81cc27be139062a0cd40064b818f4063e81937064a41930064a819330648ca802cc18280770752f10ec6ed06e185d2e5bb0ac11281657b5fec962905bb0bc65d3086c107e07fb84c21b04b804ac2e10dc2f44b03d8b8cb880063bc1920063d41925064adff819320649c193706488192e063f818ed064b4192458182027b0ae0608c1c81c0bb1bb058439d1adae82fdba01a42c0afdec46944a89c8bf9ca16ec4c1f9418aa2018ad36e0619ae1f996c175e87ec65a042c418a65a00be2ef2bf2262e0d87e65b044a0036a1d814320da754805ecc4b8ca88ddcac0254c9c12f2001924063dc18fe0649c18fd13a2740a77fc06b0692e50e06e22e723a0cf8ee57b0ac10640fc0018e6063f818fc064941922063ec1929064b818f506390192f2696ff062949c8295fe81a419cb8db8c4e02f9189ac42d8bd449cd6bf060185f05f5ea0ae8bb88fcaf1fec984afc47af42d2bddafeb8a0509ee1fb1ac10018e30648418f806498192b7f206384999bf09a00372e98153900fecb705e8d7abfb2a5a41d7eca5a0421234262b662a42101fb418ef063f018f32677ef2fe5ed6a35eb23bfec6319041876a54c63b048f036e952010018ba063e018f6063c018ed063bc1923063d018fd063e418e9062e09981e5fb9d6caddadc4b02c90d9a942a9ad0ae5acd417017177c456f924ec4c4c4187d061d50353e994e98ac136b562fa653190468088d886842c1229b87ea6b07b27e9ac1b9eca6a07fb28424137100feb8404eac3fa1d201953ca1b061fb256810018f1063b418ac062b818e4063a9ef818bc0638c18bd448e81b5f88f2ab0a66a72041207705b22ea6ab42a67907e164165edba639052be55298ec153f4301ec1e60018ab063b818e7062e818e9062c418a97bb00dcba2043f0580586eb6e62810ba8748043fd6b12e9da84a04b0ed13a13c400629c18ea062d818b8062f018bf0639818bd06395ed9edc18a520a91a903e44f44f9da40210c5416a02a50f32a95b82a876f0752a6b93ec2b041d82e8031884c1b65c21b042a49d039c2a4c42013ae2e2cba9329043e1ec84953a93840062fc18780639dad6e5fb1ac10b00018ba062c418b8061c418b40629018e1061f9eb818b3062f418e5062b5d7b20f022a5dfe19c82ddbf42b818287fe061c8688cc5e061cc1870060a5ffd99c1874646b98a53c52b05967643d5f354c841f0f90d16f5a14af47d4790c6a06f06986ac69298f146c13314ee16526a00187b062b818e4062c418b0062dc18b5 0x54f818a9ca543190419bb87ba54a07fb6e9641001ae6069fc1ae7066d819b706bb802e5c90100a972405bdf2ea5d6410ae066d5bec2f3f2a5da41001aaa06ae01ae006a801ae206bac1ab3066c819b106ba41ae106b941aba06ac41aea064f8193f064f5cf0192f068dcf41a4b306a4e22e600cb65307fb6d96413ffb719641a87db6b0436a04201a8b321a07fb6cca411c3b6a62010a6fcb976907f2e59641fcb652907f2d08241473064e4998de00069f41ab806ad01a7306af41a6806af01aab06ab41931064c8193072f064881a2a008310204021c41812cadf2d950a417f8060cea536cec1a97dc6b06a76d92817e900a9744072d908241cb5431904025d08c136da87b54b040069fc2a1c420100a873605cea1c2810073100040069a01a7a069dc1a6c069cc1aa3069e41aa7065d01aa04753002a61441063b419f8067e418f0067820e590a815018f4063c82a548601063bc353ab95c42b05c5db581c41c00069d41a72065bc1a7406a881a7b4940609c214c4201953c42b056641b544c0069e81aa5069a01aa4068e81a72069bc1a60068f01a7b065b01a6b069e01a7f069c61da50ac10076420051e91ac032e51410dc95280437254e0100cb953061f7256810096522051cc361d0a012a5062db2e50c6410649c19f5067b54e508681853942b0418aacb421090418b60638402e590c1fcb96490418bdfedb64905869b062e8573b7ee6281068b96fc4b06e1710ac1140064e01a60068f41a67069ad985db62a07b6ff12c1435fc42109050fc18bc001a240699c1a6c068881a63064d01a33069901a39068f8fe10ac18abb96421904a2d8c818e0308250ac188e3d14818b4062d81813515062c5642c5c0068881a2e069a81a20069841932064c41a60068c41a62068dc1a3c433b9ca64a050a002550841060f40254c8410094327053de54f18ac13f106291ae418ba061dc29d50a010d75428040319094100b6425058a10872e7d92c15ffb729a41edbf64b059b4d2d0dbb7f2ea81a87b64b043b6a1e01a8db95a0418a306294f0ed853806176d0a8185dc64a04187dfedc60904fdc032580c1001a21067b01a2aba7c95b04182c18fd0197242e141877062d418790018f9063e818fb4eaedbfcab072a7d92c10019f66eb060fc18ba6af0019e4422064f402ea1c01060f7b7f2e2816ac0ed87380400678819e6067e01a200678003261541061a0db5f063dbb27d92c11bfd8ec95a075fb256816ad0d854280403614d010fed73806a16d92c1061b4360c420100d873004fe0fee1eea0e813f383a941a04182e0019b7067cc19b3066d419f80679019f4066b419fc0639418e40a2647e4197c063acfd42f0187e3612f62726022320a876c7ea0b90ba1e92fe72927306399bc88e00066d819a7067f019ea067dc19f30678c2ec2fc18373602f511ce818770670680d96548042dc1a81ac1b14ddda9cd41b82993a48f9d7818f67b29a816de7c1801c818370700019b30679c19e4067d018e00678019f8066a419f000ba96504aacab01f4025884010ba92180418bf489ac2e41831077065a419710b52ef061d4a57fa9952412342224a626b08281d917fc573b0de061a00067bc19f4066b019e2067ac19f3066ec186323775c27406e065e4193372e0c18673329950a4106f5fd7620019e90668819a8066e418bacb97549061d6e92c173fedba429056d002a508410019bb066a419e30669419e8067b419a3067901c82c0182806e065a1fd0182c5e55ed061a4192c3e800db87204186a5730fed87804183afeb9629053060f0183e060fc183d060ef2e550a410d854380763ae56810019b1066d019a2065f819e5066e818ad066b419bd0678418ae065f01ac025d84c123a0a80608019819607ec0609019380a406198ca418b10a3062b8281cd1ecc1c1db018342284a939798c1435bd5e506d1afb8ec65a0400678c19aa066c419ba066f8b00a965704989c2230659d1cdbf12c1e7c50600e706100196c0678419af066f019b8066a090a47fc3256ff060f0c350543a21b050453f1be934ae00a651306997086c10e3feca51907fb288241b9ca54a0537f8440066b019b5066e819b00668419a8066c418a20651fd00ca21304182800c421304bf01fc1dc0259490107a2b6))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x46802b45bc369d0a01067c4608c9819f61701a807106906a062801b4006ea81bba06eec1bb006aa81b7b5ac0064213058ec18e87a917a063f868c691280699fc56d6ea3192c1ba7c64b046bc6c86cc1aff001bba06e981aa706a981b7506ed41bac56b6b567000edba50469003b6a10106a996d01a3e1b35b5067b86bc19ef0638c006e8c1baa06e941b7a06ec81bb706ecc1aa306ea41bac06df01b7206ef01ba7064f04dd6942c4294299f5b42019a606389e8c1afe27117d1a00fb141a23b65c64b040150c9c1839542a04ed5d801b2706c94006e841b6306ebc1bb806ec01ba506edc1ba30a11889803195001068c8015084410f05e206cb03fc18f106484006ed81bb506dac1ba006eac1ba306d801ba206eb41b7c069f01bac06ed04c02a9858372ea60107c5a46019ea37c57d1341321332f61c1d950601064988872d504241071f542109043aea5ad52c1cb9f54b041805cc18fe0ee063fc3e01fc006e901ba906db81bae06de41b7506e941b3e06d901ba606df81a7506dec1bad5a61380648060688c49436590a01060ade06bec18fc06be6a2d90e81fcb97590419783a700cb641045b83901ac1b03a418ec0f3063b4006dfc1ba006e901b7b069c41a7006ea01ba106de41ba906cd01b7606ddd6844d04d4032590c113516cfedc649043983c018ea5b712c1fedc40907fb710641101b2ab65c40b06d97106c106c9c1ae5062f018e5670064001b3737d06ca459c0069a01b6d06cac1b7706dec1b3606dc02063e04ac4b018f612d1647c18f3063c81a2106ba45981b2606ca0006de81b7606db01969062941ae1234065886067987001b6906cd01b2906db01b6506de41b7506dac3e41cc021d4cc1066cc19b4066d8d9490ba96380436a58e01060dc4063cc1965062841abd230064f802a59501067842a550a01001a6006d941b2306dbc1b7306cb81b6806da848c18ee1255c18eb063a819f906b841a2306bf819fa06c80dbc4f803f25941edafc9b04006dd81b7506cac1b3e06d881b3c06db14f9d066881803f03d43fc1843cdc0f42b7080342001a3b068e81b6b06db81b6a06ce850638845ea06693fb729241068ede8458bf2a59241001b7006cedfb9cd818ab001b6e06bfc1b67068d81b6606dbc1b3d77917f064f04c42a5df837190e011002ea5c8110197ecb9731905fa818a6001afb06da81a32068cc2802841a3413b001b2c06da81b2a06cd41af506cdc1b3a068c81b2072d060fc1963065ec18e118182c066d8384930021c85811818bc062b01a418ab24a06f066001b6706ca01b6806cd81b3306cbc1b3f06bcc1b3506ce01a3006bf82ea5060173500a9645041822061fc036a58c1066e82f1f8d50d8320804187e061fc0361cd0159ca57062c81a39062cd4c5421090418b51018a506293f1950241cb6540904199d001b2606cd81b2c0689c18ae062943cc03f191410f1ed9fc6b065f6d0a810ed973804006bc01b2306be01b3506cc81a2106ce41b2706cc41b2106ce948c010840c106598010c8481843942b04010c84010bd00a87510418ff5ae060edbf01a770ed1ea0f7009542605d8c48dfc0192d061b41964009760305085d82c10a9742806e5f192c1061fc253c122066ac19b2063bc006bf41afa06bf01869061a9cea50681539061ec36e9ce0106a8c1a23001aec06cb01afa06b9019f406bf01b2d06adc1b2306c9d3f0197177e062941a79071066a01c81f0806506ac819c1a070076544041d908601065f802a591010935c18ac001afe5207ea2d08681001b2106bd81b2606bd01afd06ad81aed061e01b41aab065e418601366eb061d4006af41ae506bcc1b2506c801afb067b41abb06bf1ddc196a125141a7206a06b07506684187e1e432187db65a0419a54fc0b13a1d6d92c1062981976444ec700a954404006bbc6bc0361c48100d8736046b0035cc541001ab30679419e4edbfa6b07b6ff1ac1fa6542907f1950a416f106487fb6e9a4106784006af81aa700942120436e48601061b8025d084106219f0ff240069f81af306b841aea06bb819ba066ec18312fd065b8192e 0x15ad070bc1afe23f00965460418819bad95ec4b061f6596810d9653805e0feb97804b941c3506bdd4a826302e9688a16263001c79071a81c66071d41ca9072941c7b072901b7606dd41d5c95067722e2380b9070848dc1aeda85b42b0616e90a816a4dbaec4b041abc06dd00071e01c64071d41c66071c41c3a070d41ca5072881ca9072841c7006dc41c7767322a0712340b506ff48cc2d97b968c1ae047207094ae91bc1a777a2065067e85ecb169066c0c067f499cfb019fc28d9d1d9b520067c32e5c82413cc23d06be4ddb6fc4b041b7135406ff841c197c065f6a56d0ac11385225803659501001c3f072981ca557e06dc81b73a7d965a046fd30a87208041aef001c70071a01b69071a41ca1070f01c7a071f41c2d071b41c3e071bc1c32071e41c76070e01c72069bc2b41bf522b0ae069745cc19a806ae11a8f9019f2161067d419f4edc654905794cf9257a46d4f70679c1af166a22122bb97ca4b072908424197ba42a048cb6ebf12c106d9aa5ed0ac1201bf23b606da25ed90a81eb6fc4b041bf546f0669b6a7b12c1064801afa06f8a16a50a8100da872041bfd5f82add8eb65a040070bc1c75071d95b82a594a0106ad436594a0106ee365bb12c1a87dc6b044881b3f06598197d001c37070981c70071ac1c2a06fec1c2c071bc1c64070e41c3d0719c1c60070c01c36070ec1b37070801ec1be31f907c5b4068f572c19e012f0678ccb4ea81b3c56943c067890d4a80187a639138069f61d6506c100732100401d48401066bc4881be3cb95409072995024112b12c06e803cc2e994a010680eb6528041bb706cc93e2a365ce81064fe65409041b35064f15bc0070801c31070881c6506fc41c33070b41c3d20d07106ee47bc1c96a94fc025d09810d97428050c0c87fb194241066d81ba6068b42cc025c8481ec6f54b045b6e7190a81001c2a06fec1c2c070d81bef181a81bb21e806b322974210905085d42c10b97438072e5d4241001c3706fd01c2506fd81bfa070841c28070ec1c31070e41be5070c01bea06c841b2206506eb478c198bf55f94cc1a70422863942b045901a7e3819b216506e9802a18d0100a876104b1641a516a00d974404684032e5d41060fc1a22421d97ec5b054cd0d10f419baa8b743a058ac5a01afc7e30ba7438069d314ac174a652a0767b29e81feca65904006f9c1bf806fa41bed06fec1bf4070b01c25070901c2806f8c1c2d06ff41bbd06fcc1af4061fc1a7206de85c85cc5f419a60d9421805706dfc6d5857052509742180419ae2819657f0065eb2e5d9241060d08e819f7065e83ec4841a7dedc542907fb150a412bf069f2a1f716c100d9644043f81af44ab064c81aa1063ec5b48d04baa5ed96c197ba65a076ebf1ac106bb0006eb41bbe06fb41bba06fa41be206fc01bfd06fe41bf8070881bf206fbc1bb806ba41be8061d01a6706dbc59c5a05c8d06df46a9acc1a7e06dd46ace2e577d068f41a38068e41a3b068c61ea58e812c1a75069d8187f069d32d90c6412381e57a75f81c1a7b069ffd950c641a6543190419205e57f60689802e988c106b9950e98ac1dbaf65b044ac006fc41bf506e941ae106f9c1ae206e99995ec819b006ea01ae34b77ae643a52b061ee99281001bf706e881bee06fc81a690ee06df03b41969001ba606fd81bac06ef41bed06f8c1be45bf43e06a8d5f05f448c1a3172a065e5080006ef01bad06f8c1be006af41ba006fb01bb506ee41be206fa41bf05be175068d05c0d0ba8538041a3606d841b62068e45f8316b068f85fc196a1a10b30659c196616906ca45d85c41a3c00cba85041a391a41a31bb1a71a11a2001bb606ea81ba806eb81ab906ef41bb406f801bb206fb41bbf06fa41bb906fa96eca068d01b3f068dc2e819ff17217c2c1b6000843270418786f10a853080459802a1d5410ca8538041a2d0678c19b8063d1ed402d9084106cbc6b96068d01d41a362a2068e19f8788032ea1c11b41b61b7fedc6290654f182c117f001bab06eb41bb406dd01bb706dfc1b7906ed81be006f901bb006d067fc1a2006888ec419691645b2169066f8026108410b43569d9e5c915d16a06bc025d49c11a116f00c95410436a10a010f2) (cond (Nat.blt j 11) 0x106b880075d50d00075d01bbd001d73074800075c81b35001d7106ef80075c01c3f001d6f06ccc0075b818b2001d6c56c001d6b074cbf7084241001d69075d14ec0075a3f2884241001d66075c01c77001d650678c007593b5884241001d626ae001d61073940075801d6373a001d3f6b5001d3e62f001d3d075adaac0074f19fc0074eff1484241001d39073ec0074e15b00074dd89c0074d82b80074d41cfe7a7001d34f652109040074c9df00074c41cba001d30b652109040074b9eac0074b401484141001d2bc942109040074a6e5084241001d27a942109040074941a3e001d241f6001d239542109040074841b7b001d201fb001cfd073b81cff074a41cf9074c81d24073a1800dba970418fe6fa2b10f82bb13c07290ae84f59d4d66e0075212041ca700542130520a929f81aedbbcd95af01bfc14aae61f10ac10c1b607fb6a592413274e406eb9ab819b406ee02840073c01cf7073a01cf30748c1cf96f50f31f406ce44dc1c7f2b513806c841a32070063ccc8c0073bc1ce1073c81cf60739c1cff074981d2b073e04d81c7e2b41371c1ca26eb06fe03b5adcac43c99bc1b202bf06dec40b30dab02d019b25204e2068ca61f192c1076068c00072fc1cf0073b41cf4073941d24073d84d01c7c2b213566d06bf83c0af7b27f12c13714f506de1ad0cf9ee5bc4c88d88b901a2f00ec625041cc1bc1a2d001cf4073c41ce2073801d26073f41cf306fb81cbc073d81cfa3091f3875942b041c7c07c0ec130071e0ab84c57f81ca027ecb9520904ee4ae01b74dc421090401d48081068a2e57b12c106d95b642a041c85ec2bf6dbb12c10a6071a01bc1ec1ca53354f40a70aa066982a1a800073a41cba073b01cfe073944a41c790e51690054317041d01a6c071c0a984a49d5ca1df01a373aa26e062911f3b6a5524106fa80072981cb5073981cb7073881cf6073ac1ce9073a01cf2073ec1cb306f8c1cf106f89b9038878c1b28504981c6e2a412763f5f406cc538c1b327fb066e5a06689706d95dc818b606807d56d8f10ac144d873941b041c7e3a6071b994e90ac106d808271b9ca65a055c9dda98f10ac1d9ec65a041b71064bce8c18ab3f1a87b63b061f6a4e81062b1baeea718ec106eec0072a41ce3072f01cad073b01ce8072f81cb80739c1ca70b87680730fc071909e83f58d7fb2592416b927027a06cbde859f254e90ac126b3252e967006327f6e76ea06c81b8c006ed41caa073a41cbe072981cbc072e41cbb073901ce5072901cb514898a7650f9071849dc3e98c82d46d9b18032904c118706cdc19ab7ed064068f01c68070b01a27068a036a1ce01068e53a01b346e46f706bf4995b81df654e906c1001ce5072981cbc073a81cb1072e01cb5073841cb70f5070f49cc3d98b82c46c865ffb104241004210507fb10824106cc5e068d81c6206fec19e8953c41b041c6b777068801a2123f6f1068cc1b2e001cac06eb01ca1071c01ce5072f01cb2072c03c01c3826e7e5065b1c00db97204036a5d810da94280419a0068c42a43b8e95fa0183d6ab39cec19e8100299500112b12f32f06cf0c9c4b1bb55f81c37067f25ce94ac1068ac0072981c75072b01cb6072fc1caa0a62c19e506cd16068b83a81c3206c984989f41a7e08dd01866066d819fa001ca2071d81ca9071e81cb5072941c74072ac1ba6072d01ba50a50fd6a773727657c23e2680f206296d90842410678d407f1a506ba83a01c302660e962106bf01ab267c76e6696b02632f32b4274c95210904032a54815b65f400ca94706e7b19281d8ec65a05a28ad18e7aff192812b6336ebad2c16ae06dfc1ae6001c60072801c7c301a240e006bad1f4fdc5980072881c6e06dec1c7f071c01caf071a81ca4072ac1ca10bf0709c8f5ed0193b065c8b07b0e0 0x166c001fe872e001feeb94c21b04007ecc1de8001fb006cb0007ebc1e2b001fbf521c60b04007ef41a37001fbc068f0007eed886882c1001fb9065cc007ee019ac001fb707798007ed81db3001fb5078c0007ed1485842c1001fb2421510b04007ea41b62001fb6570001ea8edfa98a04007ecded0007e96a76e5e81001fa373b001ea3dbec65a04007dbda94007dfea76e5681001f7d57d001f7c065d4007da81f7b06580007da5cfc007da12bc007d9cc84007e9cae8007d9419a3001f3e3ab001f6306e94007d881e2d001f72070d4007dc69f6e5281001f6f87db94a04007db6176e5281001f7b5f2001fa3077f8007e881f27001fa106ffc007e801b27001f6654db92a04007d928f6e4a81001f260739c007cea0e550681001f36060e8007cdc1ee6001f76067d4007ccc1932001f34839521a04007cec1e25001f3c96a320a04007cf5bd0007cec1ef907ac4007cec1f3a06a84007d9003fb7141001e3200fedb5040078c0eac007cac19ec001f2d07088007cecec8007cec032ea441001efa07b84007cdc1939001efa060e4007be403b66101001f31078a400788c03aa6101001e21479001e20068e40077fc1b67001dfe078800077f432ea6201001f2a0dcba7804007be4036e5d81001ef7073f8007b9d590007c901929001f2500edc6304007bec03f2d941001df1432001efa3b2001f2207bf9be8007be0182a001f2006f94007bfc1aee001efe00ba96004007bec1de9fedb76904007c801e7f001ef6fedca5904007bc8372e9601001ee1073dc007b801861001eef063a0007a9c02e5d441001ea500a975504007aa40361d4c1001ea700b875504007a972ea1d641001ea32ff001ea2779001ee3425001db2423001db1069f4007ae9e90007ae41d60001ee16e4001ee007af1098007afc02e595c1001ebd5a1001ea8071c4007a9c036e5081001eb47b2001ea4061c80079d01d36001e79009874104007ad01eb0465001eb300b964704007ac402e59141001eb5ba87649040079d837255201001e77067b000798437215201001e65067980079a802615041001e3a07a852e80078e4025d51c1001ea2079f81bf9001e310076546040079e93d80079a81bf2001e3a077840079a01932001e38072fc0078bc1e766e7001e34067800079f41e33077dc00789c1cb2001e62072e00078c81cf2001e2f079e41d37001e70fedca29040078f5ff00079b4aac0074f3fb6d8a41001e64539001e6c079a3f2e58a41001e6a075b80079a402e588c1001d34fedb529040078c41829001e60fcb9529040077dc025d48c1001dfb064d80079901dfa076e00078f81e3a077bc0078a4182b001e38fcb9429040078db2e5d0a41001e38078d01cb1001e33474001df7f985429040077d41b3e001dee078e261d50a41001e2637d001de006ea00078b3fb70ca41001e29cb97329040078ac1e270738400789b2e54ca41001df40db9518040078981e22cb9641904007883f2e4c641001e22077f81c60001dfd063f80076ec1e25073f80077d01daa001dfa3aa001df2223001df9edca219040077dfb7188641001df8077d01aad001df3cb95219040076941da8001de2087321804007781aa00076fdcdc0076f8014c8481001dbc060d00076ecaec0077a4ef00072e3fb6d8241001cb66e3001dbffec96090400779bfae58241001de407783f2e58241001de2076f9ea800778402e580c1001cac6aa001dbe076e81d25001d6d0d76508040075ac29d94201001db9076d41c28001db8076d32e588241001db3edc5209040076c32e508241001da206bc80076855f80076801d28001d7f06ccc0075f8192e001d7d66a001dac076a01bb7001da0cb65109040076941bbb001d7dcb64109040075e4eac0075e01cf7001d772ee001d76)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12232211fb6fe5f0002a8aa8cf81e0d9ccd4af8e90988fbc02d509413332622a72ad0a33213f5066e85c8fd8fd0fc8fe002d948410ed0e51a83e7067d81d41c419611363b53a5070f429d086012bd00a754404723143ba62a0612e98a8194ba62a0469836e98e0106fbc194adc9c46a8890806cbc1be5072dc1cb2072eb2a7d96c116e0aa71d981891e4180ef400a0064e41c352b637d3bf2a02383e527e38ab88888846c14d2e32952813e50e21f7103c41f26067072e87e03fb2a2012250ae0ba65d8cee8694ba52a04180ac9e70007c2b227a2a0181a6f7615c50df74036151014733b712068ac0084ba52a05d0bd07ecc02ae0ec681faf062f81fad07fd0ca418b400ab49dc2d09ec2c47f81fb10c1fae07eb1e3b276e7f196811640002a15101201fa56e96e700192c070a0dc09cc2c039c1a702710e407fb4e347dae7b196811670ec6538041fc2845b818ad1e407bf801950c411e9601d7a07ea94d073abebfc65a0446f36e207955b92136d8a81a8db54a041fa4001fe8731062cb63ad528134e3c006a643c62b043b8e07f95cb818afd8ec64a04a2cc0019c99499c1a640b807f87b27d96c1063fc1bfb3633730a30ba3a2fec6109043a8032984c127916c16a943a61b0650f18ac187ba94a046b46ac6a89075ac1f7b525181fbd7260629f63b252810da84380436108601a84b62b0400766e06af0ed843805ac2136d4a8113f07dc400b007b806a01ef0002a09c8e81222c079a84ec2a433350e8743804b12e373008a08a9ea01c06f5ae8713487db52a04bd4bfc3e428291f90ac1a4217a019f000e802909b8e8cdf4dfce841965009652604dec5803b195201061b100fe654805cbc8941e6336d3690a222314cb9e8c19b22f12f00696b51aa2fb0ef0ed8748043d21f714a810a08c7cc2985f802ea108107b9419e9001f4880186d007432104b079887c028edd318ac117a23707ec002e9cc8173a952a041ee01a20652eb73ba52a043a001cb943b4dece8ce84ea03c8bc48f088489d0e590a810ed5372f300a9603050a594681131079f0c907e0dcc36d952011262e32e577517c0a87438041eaa079171011dc22ee22a0e827c3fc37a07a010988b51d92e8becdf840830783783fb2f20e80a0901dfc12e2b700df5094ed03c51d52e4be82d52e9dc41bb42fc26d37b37812b12c36b06ae81df92b6010908ad2e0be53d01da412e2b500decec89ad1ccde8bfd2dcbe02cd2e1dbcca8aa8a8098c8b03e43d40255044163066436300954310438cbb41d4fd835d50e010a7541804df43d0007dbd9dc007db96b000a1ad28c00a1fc19bb001f6b5a800287adcaec6b04007da019a100287e061ac00a1f579c00a1f90b4007d93b6ff16c1002875b96fc5b0400a1c3b73d96c1001f3eedbf65b0400a0e91e800a1ab2e7d96c1001f39064e0007ce36dfb16c1001ffe43b00286506bcc007cd0193f001f33db7e65b04007fe6a5f716c1001ffd461001ff6a97db5b04007fd0283bb97ca5b0400a0f4283906ab4007fdc1c33001ff00a0dc1e2d001ff507db8007fd2a1f196c100283c07fc81fb9001ff1068c8007fa90d8007fbc183500282f6ed0028320a0b81dad001fec0a0d81eab001feb875dc3b04007fa4283307b84007fa0283207afc00a0b1bdc00a0ac2827061cc00a0981aa5002825b94ca2b0400a08c1abf002822079b800a0a81f6e0028240a0801ce3001fffb95c52b04007ff41d7a001ffcb95c32b04007ee42823077d000a08a1d258ac1001fbc067ac007eec1ca5001ffe874952b04007eea10e54ac1001fb65a3001ff0 0x107bec28a43fb4a64a51be0669899c3fc3e43f0af403ff3b606cf018bb4761682761d298ae59fc237e26f0620a395d54ad001684a51ed1ea064b129128d1f11e403728941d94ec2b04af8036550012ef4a40e31702be641a6f2a127f52046b078b81ef6a8d543a0400a1c41bf02730a9543804ddc293d0a87308043aa1ce016764662b4276279a96ec2b050c91c1505882c11f7654c21b05ce5042811ac369004ecced5062b51a13438005432104eec1b2d2aa3f03a713423e30cbc99c1fe13b41b12a92a80a2dc60a1a1fb41be726a0d95438051a80318848136d46056200ec5250419b64e01b9741bf100eca25041eba3637ec1ac7f32af238166004d4cd4347400a621304af88d0ab1798f8c1be11b6369004ccccc3309b4da06e02c4f911bd1b84f8207bb8ab01bed07adc6a4043a43b262061bc1ee322f006d41ae695ba62a051acaa44ec03e537c233062841ce407d841bea06ed10dc8b8633c3222af223072b01be907d9428ac1b01b3111b053c246b001ee907ac44faa56d8ac12a6001aff27c07c94197443d1e47bf001afe27b46a1ed7e17ff00187c06bf49e85e8dec1ab807f13b004a46c46cd0e54868133d0049cc9cb80afc484eed1b01fc1ecdd05d51b5a06be818792ef43448e07ce401d0c9811c6b46c0cecbd81f390097432041f7600d974504e8819222a21f807ce828a11b6bb25e811875a374a962a049f81f6727b2e93ee74ba62a047880061c85b9198fb4fc0ba4ef4eaccd10a8ea51c0fd51905a45801ee70a1f41f36065b1d2e94a810da7438044f69d2d4ac174a952a049d49e36a7b16c107d818c00061b01caf33026a1684602e83723240f46a036d07cadbe09a41f3f2730d0f90f02933068b84e49b4864ba52a0428497be0bc2800f8061a81cad32e3f506bacb80dc0c883c99f8dac688cb488002590c8107ad5ef16b42e09e42e81f67003d89061a01cab32c3f306ba4af8f8c8e03c028ea0f51a8070086805f0cac7f87f01eb47bb0a1c82dc193c0b90b8201f66076f49e000619c3d01caa32b42226516343b2e336d2ff0ef67b3684394370a4b81a292680d96438061f659281a7d964a07adbf16c137f7b60a1b763ad92811e10b30b2078a84b52b044b8282900eec8c0adcae4af0cecea4197f2342b32b42b83c93eb3ea3ec0669c1a273fe066841b340668802a1d0012251828e1071ec41be42f0eda748044884829f6d4e811b90b70a0fddc002be0688509e1f6d8a810a2d42e9db400fb2790eda84805ce802b42ac2752b13330e017a1fb3f207bf0f2fb181ef806daca8c442816d07bec1f37edfcb7a05089374db62a0400f7ed7fc5b0524002b92f63ed088e889caacdf8db0bd4facda8ce4bac2ed99ccd061b20a3107004b89c88e08a83a49b3f2a5964100aa5cc48dc1ff807c8c1ff75f3fc94319057dc02b42f13e82f22aa2a22a73342e60b666232f2242350c58c1f2d3f909cc47841ff307cb01bdd80288007bb1cbc1f2022a008c10a8cc8b902d1980cb4ebcff2a5b716c10ef0ed07ba869dcb81fc6f82801ff0002e0f90498ff8e94e98a84cc0b882c98f8cac588d95c3fc3fa0f70ee00fc655043ac8c0697b5ff1ac194db52a06a52d4ac107a0ed7438043b650e01074bc1e5d36d4a81624edafb9b06a5b6d6c107f981ee1a8d964a041ebf723002b4ff4da0c94adc29d8cc40a2c41b22064b46ec6e8ea8e981ebf07c941ea906390b88ae81eaa0d97438044d8bec3e0e84fc0037295410f20ed) (cond (Nat.blt j 15) 0x10b70654642ec3ff2a0071c41ca852d0a3fc18b82ea2c03f2d501edfcb5a0763b2d681303b61c60124bf47e47d948d4a949c1c6e2ed14206184984292433b0a48800603d3a01ca3edafc5b05307d9952a58a8100cf9536a4a81060e828fd01b43a2762938c1c7e0a3d4b80df0287343e0075436053c0fd01c6652237c3ef1bf76b438481df9073b9480ff4db47bccf5536d8a81ca95429043b550e012e300ed95405cd0433707cb8036a5581060cd207cf3b7ee968107cf006f8729060ccb880490c4ae402550941069d4192e3b01ad0948ca848ad28c1860010ccf946d5d850b9020942f2b7069d0a2cbe50ecebc192d1ac2aa30af0bfcd90f88361d02012fb19dc5522b3f94612670a780ad4508af82821075a03bc1a3d00192b06fb3fb6a5a413340eda74b93b040069bcea819282d0a8ac869ca950b851872b73e01b073c4290ccb41f23075901be922b325010b4efc6bdced0a0a009654704025950814272af069b0361d0601007541204bbd0c4e9419231a22a0fa9541904ac4c84ce0cd5c8c190ff029b62ab10c98c9c1efd0608c1d3eba9fc6b04dc3b7eea2810018ff6f86e707fd038800a64623f90614c53f52e82e60096521052c1ce82069901a2b07e8d2e81bf106f8cdf8ef07ed2d81a314371b52a9006a829032e42e64af7397d180fdc6912dc28cefc8bc8b0fe4f94f88a9cc88407e9c22b74247612a81b4001fbb062a0fe92c4ed81c6300f742890f8fd4ea0688fbc8cc8a5b22c4243e03ec3e332014407ee832232a54b373f432068b81ffa068a0ad92c0207e94fe4ed41d2507e84fa81cf23e41b12a6321260252f01f2b2006ec1b97fa2fd00de81c2b17706898182a3b81f74b1068b0009a3a52293e0301fd0ecfc81a3e2b24b20a2cdcf0ad41b4a88182a0cbd802d907e43a3f13a417e1ae0c1a3d2b14b13fe0a2c8a88ad01b01829fed952904bd002233ba2fa32c1c6acbec6b0ca953e622d3fe3e94383ef07ed054ad42c186841c2706284a98a812a8333d07c941f7f3f33af073fc1f7b23aa96dc2b052cc006cd5fccbd87aaa5770ac107df12ccfc08dceb01cfc00ec47e5216f010ccfa819fd3711fe3b52f532700fca6504694bd4698c90f8d0990a09e85b418203e70a68829a308b06cc4bc9fbc007bf81b386b50b000f0744303e737a4ba4b743443322700b6325041a214220a5fc7d929108c54a64a54a8068c819f906efc43211a32770a682136d8e8116906f8899cacc03f2a5c11a02f006b07be81b346b10ac010c0ffc7cd2852c419fc1fa1e606cbcda4017506f42b4b2067f4a375085cc5fd2c07e47e81b8ea8006e4b422107db0937416e10207fedded306fe47e01f253af271001b50a52c019fb16d2031ea2e23e027737342d3fc1f047e3fd10282a7dca8ba45f6a76d9681012b8308194ab4aad1dd1e1dc1d9804263bd6a637042a3f91ed47b3fa4ad067e0ba8ba5c2b8012c11b88a8dbd0a4fe07b11e8fe52b0c9cdcc577638ae4ed802e548c11f276a07bfc28a83b24a91e20fa2f61780a297b7f2628112013300199088ee4db0c90da85981b3f062f91e51a41d214cfb5216b2793e6292b12a47e47e829720e6102ea54e0177228ad47bffb254a41766 (cond (Nat.blt j 16) 0x13f114297a351f8bc81ff83a64a54eb47200964270429374a657f077d1ff55b83dcf99459082815aa47232d136739510a04027461b10fa9efcef0fb5156f33a2d7a028fc3b35ab07aacf8ce9d2d4ba43fb68e01324063a3fb65824136c3e30a5a818e937c013509c5560e56c57c06ac01e264a73fd3750a9a4eec9c029ab00ba8470453361d7917894e94dd69d1a91a01ea73784b12ea321062f1280236b0639429ec36a5300a5a01fc297c0639c18f401326f58fecee465a64b02836e94e012ff5e207a951a0cd14d54dd7804071894cd4c4cfcc07e92e97252c16c18e0063e01932064d804c296e0a5b4b992fc026b3b1070f8cc4025084c15bc52d5a1baec94a0474aa00feba40697b2528153a962a043fa94e0100606a8cb882813c4af90f802898c70a542180436950a015b3daec95a04286a00346600446700423d0095422040092d804b24642347e04ad0af0a74ae4693f033607e0765655428e7381c2d063fcf8c62ea072ec296906488cd01b81923079b95d419fe26656b2c233e07207fa41fb6071940202b92b4fbd40a398d070b0f88cd418fe14ba4192106d075892c518c8cdefd2b0298fc0036594010fed658041ec1cd5891981cb8570079ac037188410f03ae074337063fd5c49881be05730623310a6c81faa07fc41fab077072cc1fb2004241c280aa4a94ad40184cc029b143f22f7bb4a8464079071560539641a0539d1d51c8706c895ac18fc3352f12f04ab0a5fc1a7a53707daa16a59281063842a2d3a2012a81d81b94f4ed022e20a4c91cd1895a4bbc03b30a64a532d1418f607090f9cc0a2f92a41d41b54f11810d018f9073d418fa079944072c95b019f523d562065a2d53b0ac100eb8550400a34a232a0818f3063dc1c214a607206a53943d46c2ad062dd4fc19630080a24a13294a54372277b34a007a10dd4e98ee030a4f0c9dc8018a2062c8cc4a8a1e950e8137b07ea41c3f3133ae0128c1bc19d4d8aed1b11a958922e83ad43b0a4ac036e3b307f47e3e01428b74a206e06653543910ef8187d469fcb5429041caadaecb5a055941fa407294047f09306b06353207c47b4364312217ad47a0740ce3d1981f74072a01bf6001a94cd1f90c0881eb11e41ec1cc1d028b00a4d149559c047d42f1ff7ab4784333343a707a4793bb3bc0a2c8606e06607e841fa214ec152e98a8137d22d0ca901d2d2b400cb85705090047a066794b41dd1d90c50e94dcde83bc1d6c0728c00764753b70a2b8d9d1e4195d52c4303a806b94de8ac41ca242453e073941e3553c22b0737818c18004780754308050a47e5e9418d3f00190c84147e694a41db307347242d47106b3ab7333223a57380a4e0e987fc6430906ea3256c16eb0a4ac6f91c7b6be62c100d811c9e5949549c1bd1b90a50907d1e811b419c1a0b4ad0a4a01ae81852fd10186d081abe07d9c047175552406e46d4284231f377f46c066733062fc9531904bf01875061ec046f4211f177d46a06c0646d352246b426212a81ae500a965004be419148c29240a7543804bc10d94b0ac90dd0c4ed0cec3b69ce0110edc292300a87320428f3322061dd284186a85db64a0400664653bd4693fb1eb77746478badc8018663602f506ad4033437946850c4fb4ed 0x4008306b0a69800d2e800cf940096bc02a0064067755ed02463665d7d17c95a559fb6a582415b647707ad828a93f64e037b33007ed420a49cfb829f8063c8192d56206590192a064a0006227e0656d5e44556d52fccbd2b97c81eb537a5f400a9545057bc28a736334fd8dfa16ea52813fe0649c1e65077941ead2a5369065854fc1925001889ede7442d85a60a5f504a12f53a967b4a8520472157f92a568c1df800642100402a589413f0064dd8f4fc85b82939063b007db2782155a33e03ee)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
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
