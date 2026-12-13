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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,false)],[(2749,false)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ba9728042ea5ce01c972109053987c62b0428c289ce5886810a007f0088499498c8d86a089c6a47d47f48b48f07cc7dc9908b84c43f003b724410790ff07a00ec987042e8187b6e94e41edba549044eaebf71681dbae65b04294c4201e975319042902e1d4e011622c1e43f720a01ec82109042ea08601a8c972a05c86582c10b87218061e594a81edc652906a1f196c10a00a10a20ba164145940171232000002f047cc5d45e47e560ee201d950e01138083f56160604f84e84b8022e1bf1f81f7226782ea1ca010f6879642a043d04de9f150e81138edc54290401ec16e1b82291bc1f309007707807913c13b005bc7c47c88802a194a014402a1950112e1390a8521804290c420106fa4c853a0401f81f41f61e91622231ec1e516717716b1691fa17d222642e81ed700b87340402e60d810b83108042e0c82010b9310807b724c641280372a1810e00b90e20a92c2a82ac2b3b6ea1a410a86208042a190a010a8654807b7188241082a44a42a03eda004d46a86f87d41ac2a42a82ac4804882b01b02a1d4e01004cc7d06a05e06f110fdc838042ea1ce0100c9830042ba0e5886810fda83804ba83c62b0401be13b1e41ed1391a117117b17f1ec17d1b61b5dc987690418c03725941edc6319042842c9ba87c63b0401cc4081682e1c4201879621a07b18842410eebf722814419524c1ac3a03a83d43b83d83c01d99004bc6ac4886e85c47885d46b21e594e810065327042a42a11a54c63b041903f6952010620a875480438a1d658ec10e40753108042e948601e98531907b6948241a7c853a07b7214a410a852080402ea15410ba8748061e595281874963b0439038c01610fd1b117a1671791a81b01730f5075879643a040190c9c10770760ab879543a04180026151c1a54c62b05f513542d970b85ba61d524134c005fc2f83b43a44e86a85b03b84f05cc6a45805c86843f72d2010a98538042a61520100987550402a614810ba98580418c194021d4c810087542043f6a16010b7063782901942ea1d601edba84904b067066547310a042e950201a5c984a0552a58e81381de61f992c1843961b0428e9f210e810a8421807b7210a41004f83bc2d05d04a44f5bb4c873a042e94c6010fda538042d0c4201543761b042e950e01a5c874a07697992c1874962b041d94dd08681001f85a02a42b45845a84b02b84cc5a41ff6ebb26c1ec98769043f726201edc9769041e4036ea1c1eda876907b6e1da4134e3003261481a7c985a06eb2616810fdc85804f0fba53807b721da41edba739069721ce810a7310807a61cc641001b03a03e81f04804dc3eea1e01dbae98b0403a61d41edba859041a41a97502e1d520100a8752043ee9d601edba749041ac6060985e64b0590a74218049e987429042a1d0e01001f41bba5d50e4154a763a06eb25d6810fba5480400ef0bc58150c42014dd0e586c10a54218069725d2810150af0b51200b10e90e30650b30ea5970a96548042a594a010a964280661f996c1875962b061d6592c1e65210904039951410a752180799084241edba759041d5086010fba74807a6150a4174a963a042a150e010743108079950c6410000000fc10ed07f0af442d828c3eea6201edba969043f6a1a010fda8780402a1d84187a963a07b6e9da410873108043ee9ce0173a961a0401829003b6e9410040a200edba304000000ef042c80372e881001a42dc026194c1001a42d4026190c10019c2d4025d90c10019c1ec258c8201001941f0258c42010018c2b402618cc1001842b4025d8cc1001842a4026188c101f0a900976230407c294026184c101d0a5009761304074284026180c101b0a1009760304074284283b661da41001801e41876e7b5ac101e0777f6e7b1ac101c075776e7a9ac101a0736f6e7a5ac101807100db965040581bc036e58c101406d57b6e5964101206b4fb6e5924101006947b6e58e4100e0673fb6e58a4100c06537b6e5864100a0632fb6e5824100806527b6e5da410061c03b6e5410041403b6e4c100000037c168000027c1fedb96904014600321030400c4003210104000000bf0400002bc10074803261841005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x4b9489032e22e03c92e7067edca85904ba09b8ba8bc0bb0bb803bb37f3213b437536b3a52fc3bc3a61712f30bd1741751a71a81a92e40b7521806df2a5681eda952905ce548681879521a047c47c8036936536d3b63a01fb1fc87a965a0460ca873806df294e8127c0ac00ea0b9cec4e90c84ea8bc8eccda4df09b41d1f1e91ea1661670f53c8d09c07948cc8160ea5868153a961a046cae3294e8100dc4bcce98d94b942bc2ea5d601b8ca97a043a85c803a12e037533e3a33702eb2280ee06e0fc07500531020616a58e810f80b85108042a6164c8681b5ca93a07b6a4ca4100de8d9cba4c94e84bb4c8ccdcdb8e90cecdb4df019dc23f4120664c7f489c6afb6ea1e415078402a618411ab00ca870042a1d4a011ad1e4521760b0479860690682682230ca5408048949ec02d50d0162d72612812242252a7b5c843a0489889c02ef2e32f33642f53792ba36333137a1a30a8621804192d3294e81228229da5e62b048a7f9884241229508ad52a127422d26c26b00dacae8bd8598bb0b80ce0db4dd8be0cfcbb8bc0ad4cf8dd5700fdca00403f72c8100fcba60551eb07507667b729d241645e02d6ebf662811ae0a765280429d94e010a765480429d886010a76428048cc8a88c3b58842412334c7e141fb547e8b00cba5104526e2381fb1fca54d62b047f49cc8f02d50860123cb5c874a04036432e3652fcfe65319049b49df65ff9ac126e1f6237a5d974a048dc9802e1d0e0100ce0ca4d80a90d389a09a869cf40033527433e27f3222a40f30f40a20fdcb5805a1e116500cba81048a4e0c3f72920106107e00a88cf0c94ad0cccc90cec9fc4d53edca73907b729d6411fe221222b5c873a042d4c420153a861a043f294e01edca5290772b996c123b23d17ae98752906eb21d68100c989e4aa4a84be8cc0b9cbe4ca04e43f72de01343f29d20135cea1868100a974205d2a18e8100a8740040372a1410b73108040261d1c12391af1b0232b7c843a046c46c8023a2ff2fd2b82bc2ef0fca988041b070fca738043f729e01edca86907b72a5a410fca878048e88f88f002f82ff2f6066238edca769043f7296010fdca88048008bcbe48e8af48fc9fcb8cbe8abcb902b82bc3fb292010feca58043fb29e010feca880403b728411ad5c78420ab1b00ac07a0ad0ae0af0e10b01321310b113012f00bb8bd48e4adcb9898ca94ab4984a8caa4bd0a9caf8aac8d0af4bb1c22e2301ac12b12c44f16612d873960b0459803190d4122b1600ba8708045cc2e9cc2010098745044f84fe1e58828116a1332200f9134177853961b042ea10e010ba8538076a3992c1da8e65b06a17192c11f31fb0854218042f44f42f85e82a402ba2ad2262e72b02be0e60f60e70e80e91a40ea00dca81043a83cc02ba2be2292e32b62332a72e52ab2792752732ae2692ad2bc27b2240fb0fc1a0307f88801a871a335124a2c8841c4e3d24130a059751512169b1e2753961b05d7c2c8185c063087430805f065e6543090421d50e0100ad47d0afcae4b80a88890af8ac48b8a98aa49d09c09b8990aa0adc7fc5dc1cc1943f72e2011ab07117d00dba85043f6e0e010fdb848043f6e160100ba8620402ea1c811f21f4745cc5d03bee325ce81b8c974a06e325d6810edb87c63b06e1318ec1b85c63b047bdf084310804214c420106c739641a05ce594681e974319041c83a8018840c1edc641907b71946410ba7438042e9d4e01a73c62b07b7184241b87c64b069d7192c1073b8c654a069d3186c10fda7380421d0420108754180769f996c1e65410904027b2291eb1bc27d23f27227027427c26626323122126500fdcb4044e83f6e020100b980204036a59c1eda631904cedc98090403261d4130e106c821cc8201425cf18ac10b0009c89a87861ee98e81987c63b06ebf71a810a70068c9b46b87cc8dc9b888c8e04983f6a6201eda97690490fdc9780449aebf72681 0x1b5c943a045846e004b74b447e4e54b62f0839642a04bbbb7250a41dc9e64b060e5086813f4012f8ff52c918d1fd19d2c528cd986acd84a86d325ce81b5c973a04ddc6c0de07e82e150e011fb854a62b0443ef0b9a97e64b042e5d0a0100de05efaa5d0a41b5c974a0404b44bd3f34714b64a74be4a546d28de8884c8c76840e63e6006532504e2fd2e026a227739652a0404b13f046c46e4744a54a246a47e4b34724a44bb4700052103043a43a3aa5442412fe0753208040254c9413be0098753042ea60e0123b1f81a732eb87c95b059062b8c953a04d906b162b643c951a05cf254681839652a043f710e010fdc73804edb73995281a97e65b054dc7e65b042ea5d2010b7542804031d51013a665421090459c31d0860133c011ed1dd0e90e09d90d91f51bd2950d11a0ba8baceb0eacaf08ac7a05dcbf81d9486010ea0075212049c43aae1f196c1ea95319049b49d8d0b873080402e1cc8127f0fdb73804a820e54868132d3254e8132d437521a044ec01d0c0812e90f6df996c1011846e0e8432550e013a2ea9542904e8c042e42c43f47546d1a30a00073100045b4abedf254e810bdedc952904046742447142242043b42843a42646916337537437320bb4ddcad8de02f4adc388694737937a37c37e854962b04337a0fdc878044dc3bc04644373fd4313b342342546e4214384663713763701602e70ae33c06c27e2bc0d85218041e0af4037215c116537e26337f0ab0118d0b8ec10d51ad088dc04e4cdc2e49ec5901d804603f93ff42d46b42343346236d3251f01ad081b41941ec29cca4dc81e41c41c81cc043f43b3b83fa3f842c3ae46a4614693fe3e442e43336c36d3242a02a112c3cbb09c039ccd4a9c9d8ab4cb84a8c2f42f5244cc4c83bc7873962b06d5318ec12f9547321a042d504201004310204042d3600e7e9843190439c04373f83b642b3bc1242ba0b2183a952a18a812f10ca543804bc403a34213bd42743e32a0bc3694cb982a1d0a01010f0bcc3d8cc43dc043143a43537b3ee3ec3a043343c3f04253b63f23fe3f43ba42400a9765047805f43f4acc688af0dd0be0dd61ea58a8187a964a04dd04f0dd42e9d4a011b00ba75480523750b817d4ed329ce81b5ca73a04bcd22e50fe0fdb538047fc2e1d02010b8742804036a15012e216edbe975a07a5c8424174a960a05085d82c10da54380552a5ca81b5ca74a0438c03fe33d3eb36d4283a73f13684293bd16b1bc12f00eca9704b84b883a42d1b2f312a4c632d0a975a962a04aa2e329d6812e30b8521804a9616a58a8100fe1084d88cdd088ecced4fb0ee4ec4f9508ceecfacfe86d83902bce3243253261251b71a81650f40a9752804329d4a01009875705d6a5828175a964a05d6a58e8126213006d1322ac00dca570450673182ba323283f6e0a01dc9e65b06e3254a8100cdceb8fdcea8f84f80fbccc089c9944be1ce586c12662ff0ef328321329323547b403eb3f43b833a3ed3f53aa3353ae3be1aa1380e732c0f606a14bedada9e65b042ea54a0169486582c16003363b43e93f03e73bb3311341a60f20663280650b40b875080418dd64c42810b9eda9319041a403e33223ec32d36e3b73e52a80af07a1a11a21300bf0793c2ebb7294e41edca549040329d50100dca55072b6616810b600a7523046ac029d50c122e0839cb6c03bb3763ae3743bd3a832a3e53783af0b723e2e92e82e72ed2ee087521804bbd02f12fd2f31bb00dca870432b11f32312ac2330bc2f5b7c543a04bd403b93ab1bd2f222c2f4b4c853a049c403b52f43743723bf37036e3763b73a83a927a0a106c1731220b1238388eee1f296c12e32e4223)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x45d05e85f9913d33975b007210107b25c42410fc4210a20ea0eb1790733b00ea982806086582c11710db821806e329ca810720730740750763f80773f953b971a044fc591b0dc9538065729ca8108066d62363f142e5d4a0100b975404c902e548601017ad1c589d9a58ec85d942810ab217640a041d44b7b25d464197ca75a0725f996c1ec975490401d48401217510a043883e04943d805fe5ac62667763063e5e463a5bc66763266f5e666066e66113c13f13d1631670fec9880458dd16112569b4b63a44260073202052d8888c0ab0b9720804d00dca6504d4ab2fe3e0c97e62b0403994941743725d6010f6975a63b0438e1ee54e814b4953a61b0405a15f366b63e6645bb5fd66c62562f5b16276355b96636626361311370fb5284a34a449000b8733052f4ee0de4fed2f971f8edba61907b6e98a410b97108065e9886812f200e6325043f32df98ec1cb9e64b04372dd20187b943a0402e5d001974a63b0402a5d141571943a61b0406276245f25e462657a3ea3f9973a62b044f805706365fa63a6336316256225e26245a65f65ec07907a1201231280dca98804cf802e5cc813a30dcb73804372e12010dcb858043fb2e20184b973a0616e5ce813a3084320804e8c214c820106e4401d95001ecb754905c0ca65280490ca62080401884041fea6109042e7fa990241fea6419048521640b054dd9068126d0b8120015f57856dd6b7fa98824134019480c10b90b75208042d03f02cffa990a41017814d97e56f16c16a373aa62810ea9838040261cc410dc873805d783881c07a0025d4d41441e87974a62b05d2594a81fea621907fa994a41313339543621b0405e63e75f65a55bf57d309fea650907fa9952410765428051881c3d5084241421650b07a9bd52c10ba64280405b787ca65a04806406506a167016f158cef56d55cd788032e98410075430050dd8868106b0ebfea6519050ee98a810680ca6548041c3d950c64106e06c013e55ad6fd68d78d6f15fced6e7aa5a8100a976104b9803aea44100ba976042941bfb72982410b0edca62907b7299241edca659041a8f1a74a5d6986c13402e1d4c1cb7e65b0430665dc13ffe652190405a0572fe6542907f99502414be07542080485d50281fe64209042e5c860197a642a04057856a0b975480402a5d541975a60b065d698ac100875440421d50a0108752080479421d44201952a60b05486982c14050874218042e5d0e01974a52b04052837256a57857741d0e98ac1437651a050dd94a81fe6510907d9484241cb9e65b07a9fd96c143b952a072fa9d2810dcb43804053f5310f0421750b065e9952810b3012a13e93b92f93a95a54b94f1800fea65065d6992c14230b97538040325d5010f9537642a05d4e986c1537621a047dc03990941cb7e62b0460dcb538054ee5ca8153b721a06a5c84241011e93914b8acbea95a072fa9d681cb5e64b0655298ac11fbf642109044d7a9fd92c10ca74280405335204e44ac47252753553c2a02e3403faa620100ea984076faa628100feca40403fb2981eafdc6a07fa98c64100eca8304c27a00eca930403f7288136bb8ca63a04032a60011a627eedca61904fad1b4fb25ce986c1279014911b94bd4b51cd18d2fd38539d3e13953c53dd4994b8ad09c47c449c03f6e98100fdca4048e0498f98f9cfa02f118c8b42ea612013a906e2c9d4717f1a017e0fdb878042e1d4a013f83291f3759642a0512364251ac0b53b148d8c02e10d014b6e3992c1650c5c1404fb5244f74744b64724b84ef4ee5254fd33c33d3e12681e84d1887f8cfcddc9c8021d4d0100b753104cf8dd8fc873a72094201a706534184e42e5a1e5086816004f75204364f94664615214e84b64b24e45224a84ea4b44eb22d0fb3bb3bc43822206437f06d00a986604c9cef0a9898c78cc88c8c994cc953bfea62109042e1d46013ed2e400b875405644c2479d0105c4b3a10b854080615258ec13f817f185012bd2b5391d5258ac1754963b046c8fd6d72a5281ea94319040168007531107aa5cc641013a13a92e528d0dd2d509d0c93cd3c92dd1c52ad2ed2b52f07f83b0eb0eb50a5e18bd471f3548d46d4ff4010c84810e6421960b04f009432504d 0x15ec5b05eb4be33d01d99bd1b91c99da9dc9ec1de5d90990980181b998b538ca943c41ad9b83d4d17b1826ec56b5681007ae73d7335ee060ec6531904cb007277767237677756e1068307f0f2701794fc1e422a2ed2ea46a5fb12c12281d3205c807257656ef76d7ab73973d7aa73b77473f7a272f6bf7730f96db84a1fa5f95fa5266bc00ec64507b190c6415fa6e5564561307fcc9fb7195241ec65429044d1acc5b7b1084241a97c42b0406fe6e87a47667796e773876d6b86fa73e7a373272a5bf66200dcb860419136b92780e40e82372330076210047c5d26500ecba504f6bd53c53916deca975906a5f90ac1ea9754904bc93b45906d47ecaf8aeea5fa92c111aa47e57ac7cc79fa9950a41dcafe6b046b8076276bfe4210907a908424100fe6450772bf92c1dc9fe6b065f290a810aa01ca5a9dc85cadbe5da5cb5dc9cd5addc9dcf14e5886810a9621805a9d7b92916c01851f8021d4d81122ea6531904befb2e5524187ba65a044957804904982c4b8dd24c4281749621a0450087434053a801d0c14100431000406f57666f97305b55b617067801ad1bb19e9cedbe9d95bd1cf5cbdcf08a85988b47d08c08c84b01883aa5ce010ea975805b3b812fcbea97a044ac372dd601255f53f5d65886810dc8718059f21f2a4e8187ca63a055f46802895844009531304fe402e54d011e101c91ce9bb5680ec55fc6d0066e6a87226e06fc67e7231fe2244ae12f13b6e982414e873ba61a059d006f566b6bd6f86f97206fd6ff1fb1e53e1305d846734e373b921a05ceea4a8106801bc9bd5bd99a1ae9a81be9b89ca9bf1bf5ccdb987e0788ef83bb2e798ec10b9320804717157187ba93a0403994d4100a9325046d0188385d6e48681095cce915c869c06f56616b36ee6ef7221f11bb3b7db9e62b052804854ee486810be1e21e7019e1bb1bfd8f9b81af9b89af1ae1ac1bcdc85bc9ca46dbea97a047b47c07b87d07e02cc7d43bc1f81fc7bc2807cc6dc61c824b0db87280573158d0d61d6582c156b4f3383f0ec4d0db7508055ac2d4e36c3f31670b93cacc685036f019cdb9dbe98e5aedae5af5addad5acdaadbb9bf1bb5c907a47b07a87c07d02bc7c43ac1e81ec7ac1f07bc6cd00dcb8780436e1c2010db87180436e1ce0100db8740436e1d6010db874804d879610a061e5902815374290db7308049954fd8855a43fb2de010ef0f03a416d53f163b7ca63a042b0f984e8a9ae3294a81c95e62b045c8d80067c6b86ae6f06b46f46eb62a6f66aa6bf6be6b06ed1331341ba1bd1e20bc3f91bb1e11e50a006b06c1bc06d1a40f734372e0e014f600db8340402e1cd41cbea98a06e32a4a810697d48836cc42010b30fecb38044c0de5c921a60b044f6cf24868107bdc9e62b043725ce01018e17f99c1ab18b9b859f9ba9ac1acd981a906b86c46bc6d46e41d06d82c06d03a86c082470e50f10a112c849620a06165882814775836e102010dc8508042a42c42ca17298e810aa4340b34350e417906b17501a899a97e19e1a998a1ab58e99f81e06a06ac6a46bc6cc1b85c86a83aa616010ea9848044841ac02e5cd010a64e43212588681859621a042e98860193a621a0436e106010db851807b6e99241edba6590612ea4e8185ba93a0509909c3b85ac4d059c58dc7448005ea62063c67e6ad6b667f6706ab7c5e85f45ec6846941806881f05910a8d802ac190188494960a0ac23fa9c8241721a60b043d6e1f29ac197ca64a041ec1f44bc1f90850ee5c681743a61b044e44e006716676a966d6ad6a66356775e36756786696a4173176) (cond (Nat.blt j 6) 0x1061c418a6061edfac3f8ee03e1bccdea12e98e812a21ff2eb0f4a93c62b044ec9ec00619818b37e8061f41862060e01820061d4187a062a418767f8062c8186c061f018680fb6f00f46237230717ea3a90640650aa0bf2a362476416f53e57026e0611a30fa1fd74ba93a049f0a0a207d1b65f80b94310a7b4ca93a072a798ac10690e54be5244bf753962b053b2d31d4e8175ba92a071d798ac10db7538076ffb1e8100182e060f1fd8186b061c1fb81873061b018aa0618818a9060f81860062a1ef818640628418724660677e05f91650f15342645c5e43c07cc2e1042017a507f3ae3a96af0e437e2e70b42780f56e536c0ed76756125486814a4a95e62b0614a582c1a85e62b06a1718ac10ba9538056b654f98ac1209fde9ddc02cd3d7faa5da4100ea975042d2a5f98ac154994bb837214e015a1ea72109061729ca81001864061c0183d2380710a672bcb7e95b076dfa56c107f0fdb748052e36ffb2281c85e62b0407f90608c1836060edee5f84183e060dc18357f3060bc182d060f5ea5c942f13fc8bc1b927ab5e4130db9e63b0458c2e86f4036e10010fed848041a01f5788d9e12594e8152d6ad0b100c653505ac0dc19d9af4ccd3c51f8bd07b4d9d1f7aa7d96c13e363da87e65b0761f996c100ea9550588d5db73faa281ea52109058d32a7996c10dc874804361c860122d87ca52a0772bd96c101ff1fc818647a8060d4186306099f88182c681bc2acc9cc0a9653805bedbf057304e05a607972e0a85308043bbf994c2414eb7654261798ac14e043c4e101fc418287a3060e1fb5fcc1820060e41821060fdef4182763b0d6b8415ced53645a66ac07a7784aa43c0925a46fd36233643b4e00018337ec7f47f27f07a20609dfd9ea81820060f9ef018266ee63aedba439056b212a58e8100ba84005089dd9dd5dddde4b62572a961a0529488c2ea582016f173a214310a05cd0e33d5713f43c1fca893887c9148378acb8e65b04cb90cd2e00060b5fc018367b47fe77a7f8b4ca72a0595381ba0dca848046c7b2a1da414b41d0bd5e36e3996c10018267f3060c5fc8182b7757f91fa0785fc0ba721805bbbb2e1da41574576e7f9ac1dbfecaa04fe12df29f98ac101fd1cfdeadef4182b7fc7777e37f37bf060a9fb5dbcf9c010840416ba7260712ed6a46a56a725d81b89ac1b8c2e9506011c2d52cc78f6d398ec10db42080445f1548721a04fb661f98ac16a66f001fb1e81e91fe5ce1da1f9818227fb0608c18246a16bc6bd0dc985805afaeb66168100ba5420530a9852805486182c16650ca985804b86d325ca81a5c972a043fb2d2010dca548072fa61681dcafe9b07fa61da4101df1de9ef9de1d89fd5efdeb1ef1fadee9fb5fd9ea1ee1ce9fd0ec9595bc9d4ac00d6325058c552f658be94a002614d41985c63b05f6384bc4690b963749cbcd6b1b85d63b05b817c552e1ce81469754961b057c8372d5201468b5ca63a052d9ac8a18325194b7244f8461eca97690407ae7307bd7b44cabeeb7262816b6077983e62b051d006fd7b140290ab06be172a4e8106e391c8076d76b7337a17797ab7bc7a972b6fb7af3988c72e820288aa94a8194b0ba854804372152011b253343ca85c63b04481ce4c86811ac6f94ed12c2091a946d06901da1d99cb9f85dd9df1e99f89dd1e91c99bd9ea895fe00c632504b880298c94107b2a337837a2326ae0c8754805889d64c868167c0a16f85f60db854805bcd39c49fb2a4ca41a93e62b0468519418406ee7ba76a76e77c6fe7307a377407506a6f06370fc299e0b12052a0a0859643a046981e55d08ad0b1bd57c951d8868117017116f147bfaa5d0e4137385b974a042150420101df5ce9b941afa990c64187ba64a0406f57736e57657b076977a0616e72fc5e25b2 0x4197f1f14ab26546d0e40ac0629d0a82cd0b02d15f82d41d98d0ce500e576c0613273fc62b0be329060f365798ac1452a418bf3e77af47e4ff0ac12912a12b6bd3f812d386f4dbdab080619046e21f4373b8ca94a042e6a1398ac1244f42ac0a54e62b055325ca81dcfea5a042e8006488193c065dc0372618100dc956042902de1329ca8154ca72a042bdadee329d2811e8367001920063e818f206591db01932065e818bb064c01960062c0193e063801936111f1e882d81f818b247107f6b0061e53c9cc0ff878c1a1898cadcf933ee0b0060b88dc2955c029829ea5398ac17b76a36a516f7f007a6b40ac1e6b8da94a05b800064bc18fd063ac18f7063bc193d769064c4192d065e01979064a41933065c019770658418bd064ec2cc1ecfec78019588cca1ced03eb0ad060ac2895b5149351ed41fc3fb1d201061d4580a53e06606c060c1ac4183185a964a047888060c8c940372a5410661ac0a972180610e5cac170372a1601ec7210905a987a84c72b04594289add1ac006388192806399d801934064e018ee06498192a06594196f065c018b4064c819240aa061b41c81e5590fc86ddc5fa2ff7321cf8829018220646a91bb33a31148fe58a5e0ca9608047209290c92c0186e6b90fecb58059d81ff2d398ac1ca4e62b05e554175176060df6fa6128167f06e01ce818bc064b818e80648018f8064fc1961064881932063f8192c062b82901b01cd4f801d90c0157f990c641dbae64b042e9086013e81ad5f02f5dbae62b0418622204280097545052e001d50c814b90ca9748040150c4c1061ddfe59f886a5828106184e2e543ba21a04de8190fa1598456d4e4539975e62b05adb6eba5ec10018fea4c952a06d3254a810dca4380436d08601161dbe974a07a5fd96c10018e7063ac18b9725063e418b3063d8192f064881926064d018ed064b819350638c18f7061e418ef063a418fd06f5de5293b717c7716c18327a43f812870786eb71d28164b061a9fb10ea58a817ec0ba43080437261201167843960b059dddf5990186957b84a962a04186a060b8dc74a059d05e599d52a58a810fb25d4a412b1568060cc00639418a137d21f2def406fa062b818e0063b818f2062a01924063ac18fb062f81869060f819280628018e43ed1b60fd0643134fe0609d4545c5d98eb0031949413fe00ba98404da11f8b6bc63c246b8bbaa5318ac113ba97c65b0436a50e0162d62f37700b97520650f18ac1a84c62b05600ba7560527b359dd999d8e85b006f006298187e063e818e1063b418e80629018f1062d81834062d018e4063ac18ba061d8f8c1a1a004321404fd210e58ac10dc843805fe86a43725d201163738743c62b0771ff9ac100dc744043b001d0c9414ec00b9744042e5086013f737800a6525046c25f29968184ca62a050f298a8194ca62a04e84d8c2e10860175dc43a0437250e01543762b06e372528100dc75604fd58c437150e0185ba94a0553298a8162100186d061ac18790639818b0062b4182b061d418330638418b20619418af0628418a8061fc18a90639dfedcd84b9c8c49cfa04a0ea98d82f43c8ad8290f9dff5bb4ef1cd01ddc9c6078502e8f0a0150b55a13d5fb89910c13d36e7996c1751960b0612e54e816297a23e66b22f75ee16a07c2aa0018a9061a418270629418ac061c418ab0619c182f062f418a4062d018ae061d41879063881877061f5fdc18a77323a640b07c16f0b612a6ff1236320a07f93b80730743e412400a653505ef82e0f9cf89ba03f5cbc3b4ac51f84b99889875961b05f99abcbd09a14997ac59ccc0a9ea5f18ac1436749521a05d24c8681eca95290496cb953c62b04196df72568100186006288183e062d0187b0629418a3061f018ba061c018b87ee37ddc8fe6b05c0ac1206f53ba16a7f50d7f9ddcef1e9d2d43a9685ca62a054ad7884f83b09f80060ec187f060f41823))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x11a3066c5ca94d44e84ed544a4fc063b82953a90a86ec186226f0ef10191337d576b8c954a049ccea44d08dd0ea54a81166001a210699419ff068c41a3f067841cc74f90682e4733062e4192f735171063c803729581066c9e906cd91ecc54e62b055c552ea4a81dbfec5a0436d50e010019fd068fc19fb068c41a3d069d81a25068e419bb068ac3b83913d0af818b3578064b11f65d398ac173542513a7ed2a9d318ac1066addf83729d60122c754a62b05887ba95a0550e58ac17b1001a39068a81a36067f81a6f068c41a67069a41a70068981a65068c819b40689050660e70bd4ed769173066854cddc09e4197216427a3ff064ec6ac183223f73d7b7064882fee3295281066a1336c066aa1ee552817e54ea74a962a040069ac1a26068c81a62066bc19fa068801a2e068d41a63068881a613270e30b95c2a508601009432104ac139d0ac181d8c5b4197b52d00cba9106eb2a5e810ca94380432a5d6017bd439652a055b0fd08d02d02f8d890c21eea52813344e0066802a0b0dc7438040372dd01dcfea7a056dbb2dcc6410c754380402dd0c01543961b053982ea55201cbe654a047b51d80067ec19fc068881a2f32f07774ca92a0403b2dd41ea9210904ffcc8800668019fe067e019f70a227d2f109b813ac2f01d45840066ec19fd066e41979067dc19fe0689819692f00ac065994fd127c061c54d93e0b845a0212f1653fb2bb0019b8067e8197e066e81a2a067b819e2067d819f5065a019fc068cc19fd289ed4d428160ab0a14b1061c13dc0255084113e009742304025508c1b9ca64a0401d084814ab00b954404ad11f4187c1693f416f0065427041934e65432905f90187f674065a000679419b1065d419af067b019f3067e819ed065bc193f2720619c1dc1ad4b0d0a24a84ee005421205d8c255086010649fb6e552417e83a759ac8900ba8570616e9928106d43bedba94904aacfaea5718ac1a97c64b043f46859d94e508681759421a04b9c00679819a6065a819a4066c019fa0678419e8067c419f50688019e2065901934066d019ff067a484e326739aa8ab07cc192c06498183c06c06052100a6425041d81b0fa5d941a6e3299281062f04cc18a82a400b874405f883ec187f3e3062ca61f192c1061f418b21fa1ddb19c9c982a99d09859421a07b2a50a4100197f0658c197d066a419f3066e819ea0678419e4066cc19bf066ec19f9064f4192d067e019ad067881c01991d9bc83f12f098076a31610fd2a51ec0649418ff732060d419594fa06700b9841044a419c1a048e61318ac1125062d41b48b49f5ef1ad818783bd062b2a1f192c10f0062b01a4291d9adf72528185a943a043c80066b419b9064f419a3066d019e8067cc1937067c819a7066ac19b5063fc18f96ac72c7c1a81811c1bb03d8ab92a12530db5e64b043f41e10247f018bd72664188ac481230610e4062c019287b76b10ba94380599018a6943e62b05d4e582c1062cb7e94b0436d4c2010620a0063672177c84e62b040066cc196f06694197f066c419eb064bc1935066b0197b067a819e0066b419b4063dc18f17242a65d280a0f60712403faa5411f4062d5168aa4ed018574676e30ed6fe0a40a54b107f231060993913cb8e64b04badcbc36e14e0107bb87ca4b054e1086814626af26d71d0e812b1d398ac113a0019ab0659c197306788192d0669019bc0678c19a50649c19b827e3d1e36e7992c10ed06807c063b818e86fb2297fe00c64250583002ea11c14ba7272e2063e418fb7371cea9c98032e1d4173a43bb74c62b069d398ac10db7438076ffa9e8100196a065f018fe00ba852043c418c18ef00196c066b4197a063f2e1318ac10a93a1063b43bc0065c0197c065981920066d818fa066d4196a065e01d90860146a0638418bb6ee0743208050c5ab42dc02e151410e40db84380402e1d401984e62b04186e061ed9bc183106196a1f992c10b74218076ffaa281db7e64b043f6dd601001930065b8196077a065ac1928064801966065b018ee064f81972062f819a1066a01964 0x15b1060b48dc18686646653c5853f8187ab8ca42a04c9f72b992c1ca8e64b046fc006ba81ae806bd81b2906cc01b2a06c841af106be41af2069d01abe06be01ae606b801c9b061dc1a69069ac69c5f59819856b57ccc8cef1a401a3a16f62a061d9898b0ad0628030699819e8068c5def25f992c16a84bf5a6061b1cc818a7001ab406ac81aac06ba01b2706cb81b2806bbc1ab606b981af4069c81af006be41abc069881af65f1276070381a381e81a517b3e963e00fe965043fa50a0100ea94704ed00290c9412fd518918821ee90e8152c062d54061c01a62069902996999998e9bf4dc0196562a139063859b48d4884353b3af4ef067a9c654a0418326a1063d95fc006bd01ae106af41b2106afc1aed06bbc1ae806bc01b2006c9c1a6b06ba41a3b06948186e069801a621c1a3116617e1746376382fa45884186d85b943a0418765a33e16637790618c187e5e922d0dc7538044d719084241a64210905d7299281061f8ea0182b4e8060001aa506bc81b2006b8c1a6506ac41ae7069ac18f1068d41aa706aec1ae95e43ad06317816e57e368064f5888ef00190c9410688c03190801065c01a35062ac197c739642a04d9818b64344eda97e54b056bf950842415ac52937f11388e888a65f298a81ea65409055a559c0069f41ab306b847d0dd7b1950241567565001ab106aac1af706af41af606a941abf06a9c1ab9068ec1a2b64216e1645747f01fa1665f0066d418f97b60659432e6067fc1a21067e98ac1a2d662001ab8068e81a3e063f1ae018fe001ae006b981aad06af81ae806abc1aa906aec1af506a8c1af406adc1a39068a41aa5069e41a7b06af41aab5c5b05895c9fb87e059019b37b40658d9b802e615810b95428042e150a015eb063d018f36225b537e0dc9428048e5888010840c13ab3c1a2663b065b44820e590681623ec6410907a9904241067dd8aaa57992c173f11ffc182926f0608418b1c85e64b04182355fd61f2a568120006ac41aa106a8c1a7d06abc1ae906aac1ab206ba01a7b1601365667e21ec1380669dea0b5f95fa0f200b943404edc192d060e0192c065a43721d6010f2c87e64b061f2992817ef0fec858072a7992c12fb001a7a069c81aa4068981ae1069e0aa9aa85b0197a0658dfdfb2504241064f088614e506c13a6001a7906a941aa106af81abf06ac01a23069cc4d84b14f1ee07896882d4b1819f5065dc197808dacaf4bd59bdfcc71b11f0001aa7069e01abd06a901a6e06a981a7206a801a220b41419f41b20a9643804913412a53a7b61e0067b8c91d9c5d85dc02e9500100b8546047b06b44b1fbc19a6001a3e06a8c1a7406a801a6e069c01a7c06ae81ab9069a019ee06a941aa2182942c04c449d4ddecc6f419eb321063d8dd55f419371b30ea66a7ee0765f500b854404bf41f47a8197707e1b87787e30649cb4f447f87ca94a049a83fb21e01086ec9b47fc4c5d840068f01a7e2fd5b75791e40eb33c760001a3b06a901a7d068e41a6f069ec1a7e06a881aa606ad41a63069a41a77067e41a6b067a42804b04882acb067994c8bf018f1cb62109056d4dbd5de14ed8ac10608d41ba33f0712019a877252f00a8763065d318ac14b7067b118418285b80657419e77ba0e1141d41d8374ca62a051d8cd80069dc7cc99d0e548681066d407ed19c62c0019f6069d01a30069c81aa6069b41a7d069801aab069b819f056f34ce09fc1dc48c3e42880150c8412f20639c3dc3ac19600b0065f90d4197c2475a1b8dc95a047bfb2550a410095430042a550e010b7edba959040068d41a67067a402ea1c0106166c066e80069ac1a29069b01a69068c41aa20679c1a65063c43e83c019b42ea5a4066d550e98ac1061909c61ee95281577001a69068e81a340699819ea068901a68068b81a7f069841a62068d81a75067901d8b9c18bc0ec0e00f70ed4fd779) (cond (Nat.blt j 10) 0x157d068ac18e7065a41a2c76657166f572061915cc006e89a06cac1b7306cbc1b2306ee01b6906cfc1ba15bb5a55a65bc064a09c89c58d896691c01d908016b00d78832990a015a706af56b578dfcd6a56bc006eb5706dc01b7806ddc1b7e6295fa5f75f96626656265ff006542305890bc038d88a552982c1001b2506db41b7b06ce41baa501b7506dd18989ad8c01abd5b10ca6438059857d17d81abe5b763e6715fc62e2ed165001b7a06ddc1b2706bed206de56801921665663060ed99803c1b6a06de41b7606c981afa441b780ea5f18ec163f57c063fd5f998d984183966400d06ddd306cc8197e06da2a5318ec12a8094310807fb194641fec654907b1bf16c162a065ebf150c641625a97c54b04006dbc1b6c06ce81b361c1b6e064c81ae2065842a4183063b00a06e8c03fb2941feca96904c8dfdc01c1b2606bc3fb18c64100506c9003fb194100306cf803fb7181001ab006dec1b6506cb01ae606cd8196c06d910dcf8c7cd7e41aad0be0ad06d060999067e42235067067b4f901ab8063b018ed575064d18b0280bf8ffdbc02857ad6a57a579c006cd41aaf06d8c1b3306cf41b3c06dc01b6106de81b2d06afc7c87a02f5aadab181ab067e17e10d86e9ae05076853942b05591b8819be0818e047c36e7ee0b8001afd06cbc1b2906ab41ae506d841b3106cfc1b7906cec7c07982edaa5aa961a9434067d833e1067ad8e51062b0f2cc00ea6410428d8ec1a36672060dc2c07a8cb8006dc01abb06cf41afb06cc41b2f06d801b2d06ddc1b2506c9c1b3f06dd81b393541ee5f44326b4064b819617ea247902e5a9daa069c28818be06ac01ab263a0639c18b4063bc21c1a35060d8196206794193c1a21e9065adbc01a7f062858dce3660b53c2b0298cb42b8be83842b4006b881b2e06cdc1b3006dbc1b7606ae81b3806cfc1b3c06c981b2406dac1b3e0b80a1062f41aaf06ac418ee4c7b57cd0c5acc192e2301b50a71e36a66a71a628ef419c18205303234653bc00a9430058e11c95801b41ab106484a0786b953d6355245bc13e36a79952816ed6eba75e64b071d7992c113206e001abd06bd41b3206cac1b7006c941b2906da01aa506ad41b3a06cdc1aff06ccc1b39382ea60a014e64e71e71bd5ed061a49cc6fc642b6ad064a06bc03b190c10b167f6a017f00ea94504fdc1ffaa5042413b479fdc19a93ad6dc5330ab061d81877361063a419a506aa418f973b941a05ac1bb89913edbcc18e96e36e5001a7f06c8c1b6006bf41af906bec1b3106ccc1b2106da81b2d06abc7886e02b59ed9f0817b067a0ec9c7f5076426062cc19ec066e0193e4682ab066bc19b9064fd0c5acdb918ac187e261e550a81ea9f64b04187e07e0fea87804b9aa17992c12e66a2db8e95b06e32a568163b0a3339001b2a06cb01afe06cb41af206be81b3906d8c1afc06bd01b2606aa0ead57ee0a606f0751bb1b1069e8e069981a653d3cdaf419260054325042e950a01116d001d50d8106285ae1d8819a67ac6e8061d1ec418a9065c0187643e061b87ad19d9f0cc0cad8dd1a0cd5ebb297992c1001b3806cd41af706be41aed06a8c1b3e06bbc1abd06c9c1b2106cfc1b2806bd41b3406cd8e9907e9069d41a614ee064846d96f019f70a107024a441a625ff2200f71fb06a062981a78069e99bd8881a6576206781ca018b77277e07fe0669419fd1c18af1787af53ba21a04187b5f54ee062a59d14a697250a81cbe975a0437294e01e97f64b04d8c006bcc1b3806bb41aff06ba41afa06c841af106cc81b3906bec1b2e069f41b301b07f8067dc1ec19018a0069c81a74062c01a6f72c218740a052bc90690a9641807f9904241175edba90905086a42c11301a1 0x43fb616010d842180650f186c1066f363b25281fec976904006fd41ba3070dc1c270708c1c33070941bfd06fcc1c38070a41be5070c41c6d0f40a977f27f6af06bb1d90f0717ff24dc41af7439651a048a802150d810e35fc066f456bf3633a106b8802a551c10c7d4edbeca5a04fac3a0006fc01bee070ac1c2c06eb81c3f070c94fca06c34e1f153272157d560001c23070b41c2a06df41c2b070841c3e070c41c603a436b62a6e66be3647bd7ee62fdbea94a041876064d4cc5bbdbc41c01bdb8daa4006ecc1bed06fd41bab070ac1c29070a01c21070c04069621066d818236333f73b24b362b5385fd06084e89ae4e917e1ae81aac5fa001bea06ec81c27070b01c60071901dc1c2806ff81be4070881c2e06de81bec070f41c2f070801c2a0f75bc7605bd00ba96205a8da941ae25ff3f2534a63e62b044066697d5785ad978818e55e32bc30194ba8cf802a50941727629638065988065f06ac2625066c9ffd8bd2bd89dff4006fa01be60708c1bc1bbc070ac1c2406e981c37070a94dc03b188c10630b613c06bc819b10d9543805bff6faa56811e854ba62a06d5318ac15256f4570533001c3b06d06ff81bee070941c22070c41a81bf673606a814f9d841b380543208057f42625066d8afdaddaed981ae0006706fd01c231354a5066a98fc1af0001bb706406fcc19c1b6d06efc1c3006a070841c2206606fec1c2e5b75b6062e96e11009432004d8c8985a4182c6f87763610ba742805dd08d5bed7f41f98b1be049864931256211320669dba94ee50681dbea75a05bb036d48601b5ca42a04006fb01b767c2dc1bfb06fd01c2706132f4f14fa2edf2992812345a02765fbdbec97a044ac03fb2541065fc3d94ee986817ff6e50db542806d7299281001b7706f8c1bf406fc41b3f07089806ea5606f941bb1701bf306fb01bed06dbc2c1a070802f1685c956899adc81794ee13e8d6bb069c1dcc19a307e67e6a06ba5f1072953a62b043e429d7fc9009432704cd1ff58e1d9d8d1ad41b317a23641377a06a07b00d3c7fb2982414bc22b525001bef06fc01bfc504e1086982c1941a60b041c83cd9c948836dc86015e2b7ca42a041b3f5eb0b8001ba806fa828c1bb0067c81be810306cb9b84b0818be5b13b26a45f0001b6d06e9c1be206fa81bf606f8c1bf806fa6a50842415ba3ad00ea6230403a994c1339063ae52994a8133a065b15b96fde8802e50c016a06a56a2dbea74a04b92d3298a81b4ca52a058e99d0006ec81bbe06fdc1ba6241bba06ee41bef06fb59d49957f59d01a6606c80ccc18e50b95438046a85d93d06a4006d881b6c141bf506ee01b3a06e981bbc101b6006ca81bb0069a1f06be41801a6773406cb019a2069cc3e50f819ae5e51f46a85bc6a606100606ce41bb72af00506ed41bb623300406ddc29400c1b7800ea64304006cd01ba806fc01bee07106c901bb206ea81d41b7406ce81bb815bc01b26067d828545661819b86b606ab8dc11801b41a2c061e97dbeca8a04cc1a92a3190a8163dfec6409055bc006e801b7c06d06ed11f01aef061d9a84006dec1b2e06fa41c01b7d06bfc1a81bb406c06ecc1ba506dfc03a590011c03aa5081cba976904da1af47e02ea50a0106400964300402590801309f99e97064d0186f5b152652a001bb906e981b2806be01941bac06ce01be306dd11887801a61206061b99e402190801066de16590a810db8428052e836e14a0118006ed01af306c8c1ba106dcc6ec3068f002a6110143c42e4ff52052352410006ef01b6d06cac1b2906e99e06e941b71733065d58068b80190c5c1068b89d429d9c41ab8061991d91c8193c001aef06006ca41b6106dac1bba06dcc1b2706e901b7d06bfc1b75701ba31b7726316843b2a62015da902)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x41a745ef06985bb11e48065a81c307e3001ca9073901cad072ec4d01ce9072c46a01ca70738c1cec072e41ce50719c1ceb073e02b81e5d7fd06ae81aed061e4197606aed55f80e31253276c3d04814070fc1aaf069d4186717942f401a7207080198da01842c0036e1481359b01a72068fd1dc95ea0ddf9d2ea4a813646346e95ec001cb812d073d41cf7131073a01c3412e060c03edcee50a816e70fdb7c654a06dd7192c11ec061d9b8dce550a81773a95c64b04aa8012907389d2e98a815ad0ba654805d6e9928177376e061c00071e81c62072dc1cbc070a81c7c072e01c3a17b125073adac128d7942d91894f04f5ee9bac25be0ef5bf0e66be001c79071841cb6072dc1cbb070a44981cec073a81cbd6af4a25e40b54616bb1e45e75ea6285e06bd0f33380f0771001c7a071801cb5072e81cbd072d81c38072f1ab928578d7a42c4963d43f062c17996f189e12e486815be0d8410806136dce81001c76070f01cb6071e81c74175121073bc1c7e070d01cb2072c41cb8072e41ca2073941ec198a7ea56e4a92f40658fb6d842416a947c5be5e40ac0af06cb96fd6c81a7e0087436056fd0e9780032984c15b5843b61b0509d7fc1be8062a19f9fd01a6c0db754805d2e486815bd6a75b0064c19f40168072bc1a76974c63b041a7457f001c33071ac1bfb072bc1c7f072a41cb0069f81ab1060f5ef018320a76a11c60f6e398ec106e06b9c1b00072e81ca56ae125497a0021d0881473508d11fb63b25e81001c740f0073841cab072901c7806cc4b9c1bf306a06da8cc40071941cbb071ec1bf5071e41ce1071bc1ce0071d41ca9071dc1ca3166069e01aab060dc193417263772107d3ba7b60a154d00edb85041b7e06aac1aacd87e62b059b92b8906d9c1bbc067cc361d0e0106cb01b73087b5fe418372a26f93ef2a33bd4700f013b001c6106fc41c71071fc3ac1cbc071cced81b3a07d061b430efa87c62b0419f406cf419f13fc067bd6880072d45803a01cb007713813910f98cb81be736175ba94a06df2a5281578001c700e307281fa1de03c85c0006fac1cb10708c1c7d072dc1c3b071e01ca0071a41cac072d81c6b071e44f1998fc8606dd59c51916993f41ccec01bb306fa1efc1b2642506e941b2467406ef01aa50e9134135098d818fc431063f40071b81c7e06391ce818e3468001caa0718c1c6b071d41c39071f81cb40719c1c6d071f44e99f81d43d4c918b0036e1081849652a041b3b462c65e62b041bae06f8dee81b21061f16d6e1f18ac1060bc4b51af63b29e81a75c62b0418eb062f5ccc18b7ec9f65b040072881c6f06f841c63071d81cac070fd9d9dcc03b2a4412fb064801b345af06ef41afb001bf7070c41ca0071841c3912a071d01caa070f41c2f071ac1ca2130072a41c6d06efc1c63071cc4f18841b287a07f6581a02b59955674401b3343b984c63b041ba606eec1b3a7af06be59a928ffb194e4157a4374380da3ae00ca9730418af0ef12542876e5ff4ec5ab062c019f30609818b66fd063900070b41c3f072841ca5071f01c68071a41bbb071f81c6f3e26700636e51385fd0a93d7f93ad6aae3298a8106090709bece8418e266c065cdb9d6bdc840070ac1c29124071ac1c3f0708c1c6d12a06ee419f3674065b85c62b04299885cd01925753a62b058881836061fb63aa5681feca769049f83a00070901c61071881c750ff071981c7e06f841c3a06ff81c68669067b99bceec181081fd003fae9415fc0feb8480418ffb8ec95a057f0f88fdcfec006ec01c65070f84841c7a2eb775762069f4ff0ff660f186c10f800eca72076fb2628100ca971049001bfb06eac1bb60a3070bc1c3f070a41c60071b01c370fc071d41a2b06bd3fb184241590f112a60b06377a62019af77b3ae85da94a04af81b7163f 0x1065cc186039ce94b59bc18b01780043210050ea586811402e5cc0107f0098737041b280098327049cdbc59e1bc8b001d781ff075cc1d7a072f81d3c075e41d30074c81d2a1a8073e01d62075bc69c1d63070c85b16901c6506b841cb3072d44ac1cb043b762069c8b066905dc1ba906d91f9c029c844106584197c07d26206588036dd5016ef067e4596e325ca81b5c942a05d80182d27153ba71a041ae5001ce0074d41cf81a5074b05fc1d3c072a07e41d3a074d86841d6972e5216632256ea2c3fc3a9e06cac2b81b3e061b9bac606290183416c1aeec9f64b04032a50c1b8c942a046e19b87b9cbc2e81afd66907316e739b7c942a040073f41d6e24206ef40072e81d2f074d01cb6073c81cfe074c01cfc074dc1d361f3148009654004cc83e038c29c021950012b4063881b2459c993e58edfa05664db7e63b05dc56c53941a636fa6b4066cc1aba7ef1c2f90001cf0072d81d2b074b01d32073a01d24074cc1cfe7244f706db45b01abe0076100056e5ab5c858e5c881ca506c841b24001d2a073c87b41cec074c41cfe07a0f30be079062f82881ca4075281ab73ad071940074841d61073ac1d3c071ec7b01ced176178074a41cab1271237a70bd062f43c828513cd731066e8a1ae1e473c09e5b63bc62f064001cb20749c1d2c073c05c45dc1d20075801d3b073a87ac1d28074bc3c42f019b90a040498489e9818bc38c730241c6e33a0787204f3635081ab56af5ac63e077073072880074b41cfd172074981c791ea0749c1d2e074e81cfb7e11ac1e24a047006bf01b2f062ec19b8060e81bed071881e01ca11ceaa16dd0e8100edb75058ef6df98ac1063a41ab23e80ad7fb0669cdc9b85fe75d798ac14bb0619c35d50e01325324001ce50738c1d20074d01d210728c1d276340ff1613a27c19dc9d89d8a99c80073881caa073fc1d20071c85ac1d27073c81cf41e3191a50ddbe13ac1b610fea93c61b042c90dda99a9cdb4e901aac06ab41a7606190ac4c85de0c882c0032a54c1006e85a41d241e0073c41cfd06aa0df419af06ad81aaa1b97b7070e0df81ab23a02e7dbeca7a040072fc1cbd071b41d33074b81ce90739c5a81cef071f41d38073ec6f818330f506ed83e44ed8d98ed8f18e51e41c3f06e9d7fc1c65071841a6c0f006becdc8206eb01beb2e27f806eb87d43bc6dc0169073e81ce6074dc1d2d1b7074841cee1bd63506a941aa7060c98ec1ba62fc7732ba0ab001cbd072ec6f05a01ce5074d81ce9074801cf9071ec1d2c166073dc1d2e071ac5903882b41c418310f7139541ba506e981c68197fe12e98a815a563338ce4f7776fc091843910c0398d983940166073d81cf7073b41cfd070f51c01865062b85bc98c032a51411a90b186c1001c7e073801d31073cc1cb61b7163073d01cea073e85801d27073e04fc1cfb073a02a01ae906bf02f41b1024e9c4bc1ba0070e91b7197992c1060ac19a406ba5bad2f98800298414118186012b062a44a08f8206aadbb9be81abc22b441aa04a5069b40073dc1ce7074901d2e073bc1d261600718c1ce513d1e06a56a606eb18b18c471fd46f207f97d5bd41a6254da12b6e17192c1953c61b0436150a011c0072c41caf073d01cbd073c41cb913c073b01ced138074801d2a072ec1ceb072fc1c3f074881b79070cd19802e1d04137f06de4ddc1c3b060901ba70ea12c4351d89d8b0036e1c81373070bc3fb61e010b6070d02e018b80b700d854404cdf63b25681420954c62b05bac4bc19f22a42b7001caa072a01cb6072c81d23135073941ce6131073b01ced072e81cf913242f06dc81c2c43f06dcc1c355f90e41262e1069fcaddb98ff8389bb9b887fd8dc1c60) (cond (Nat.blt j 14) 0x42123781d81b0827b004e8e0b10ba3c2d04982556f81e81be1594801801cfa0770b8071e019c2dc2b9f56f0620ec06e6b1576004e42ccd0b00b93849554ff7c1cf90760b40b80b507a0708c2d880ba6f02ed00db8540419c9e05073120061081bf501c1370b10ab56c0e92c2d048d3e4036e1101572438721a04189ab001340ae0ec060d8b202c43859fc381a8ad725ca81060004c82b060a90b21c3f8e4f8601cf20650ad0b10ae07306ff03ad30f40760ea060d0c0af0b64ec85ba73a041bbd0f60730e12e9ce810b506fb9706fec1bc28c1ae80a5783edfe8606aac012f0a90e7060c46074d030a60af102a82b82ac2fc28c3ec3ac29d40f50ef07456461b062f55e03841a6c141b820689dd00c915980077901e62074e000778c1e61075a803231f1001de1078fc1c3f001e3d078f96dc0078f59a80078f01a2100aa81e3b065cc02a9078e93b402a8077f6997992c100a901924001e24079cc1d7a001e35129001e24079c41ce1001e23065d80078881978001db3078c54ac0078881e6d0748c00788c1baa001e22073d00078841d68001de2543861b040077881cf9001e2f077fc1c31001e2e077f81a74001e2d0778599c0078b01de206b940078976fa61681001def06ab00078893d80077bc1a27001df8060a8026a7fb009a4cdc0077b58800077b01d69001deb072fc0077997a00077ac19fe001dea068cc0077a41a2f001de8526001de73e7001de6526001dbf060dc0077981d6e001de50b2001de2770001de16ed001de076d001dbf6e1001dbe06f940076f5ae00076f10e588681001d7a438621a040075e99b40075e418b7001d78060e40076e41a23001de8076e138400779c861d428100a887bc0077c8ed00074bc18bf001d3e076f01d30001df206d800074f01dba074cc0077d49f06a00077d81db8072d00077d41d2e001df4077cd7f80077a1ef40074981c6f001de66b0001d34076c8fb0007791ee001fa5b4001d2106388007785ea401f700ba740040077a01afa001dbd5fa007cccb00076801838007d81ced001d72073940075f41873001db7061ac0075ec183e001bb006ec400758c5fc0074881da0775001d637e5001d6a072f800749ddd40075819b00075b59a401e447300788019084c1001d794b7001d7a7a2001d6d76b001d7b06aa80075e81ced001d7906fa40075e01aff001d7706bf40075d81cbe001d75072a00075d01967001d7222b068d00075c4182d001cf4075a41d6e074d81da7076841da8073b01d241b3075888b41d601b9074e01d26075c06d41d71074f81d6a075f55071805e96c81c7306bbc1ce10738c1cbe072a9cdc1b6a072a51a5d894d59dd190197c421860b0418b70619c02908441063fc18e41700ba8428045f5326c00a84130498c19771436e910fe4192b07b0b75408049b019a66fa065b01afb4c1a2476d27e06bcc1ae0266065d0183a170380227074801d6a073981d30075981da2075901d32076841d38062c4f072e01ca3063ec98019764ab070e85d16b01c6d07291cc41c605710698418bd065a90b01c2306adc1bfd4e206ad59a00075941d37073b41d621ac073fc8981d7a076841d2f073941d631ae076801d671ad074e41d69075d8e072dc1ca373006d8c1ca2063e898152a58281070e05c96a81c6b06b9c1cb9072ec197416a 0x400840c199ed8010d067f401531670051620050c01d4c5410037e20030611018b40040600ee004167005681a6e005132005167004165004683a801190f0004603a4014a071c4010873c0042c2c800ce0b700316300213f0051113420e60ea063d07f84ac4ec2ec3881ca3068ac19770f112f003341966003201e4008e7a200234928b12813c1230710e006c0ac0ab2f11391370e50bf0be125665071fc1cc1df30709c19a677b12a0031c182c00318182a003282dc00c90b80040f10030f50040eb0040e600412800372d002124002132003f01b059c4cc3ac385b0bb0ff0be0e4061a439de70d104bc1d6c57c0a90f906fcc1de65210670e8074ed4a82901f03a819364fd4ff00db744041bd6881c2300b842205af02941c81bec440164602ec39190be13007f0f10f01420e27c85e8074902903bc1beb06c0058c2f570ba0e360406d6f10a10be0e20bf06f06a80288307106bc90e14868107552406ff45f80161542ec3c42063bd70660b55760f307c0b80e1582f03802f44816a82984b43f42e4395457b06a57d070acc0a217d064c10c001600ba07b0ed0ec502dc38150bb0bf0bc0f8127126062079074803981cc39440be081c01b84ac1a7c582cc1abb0b5060a8013f0b907a0ec0eb4c2d82fd4126061073fc30bd1250780e50e40790e80e707207c142f03d01aeeb75c62b0479c4e81889f81bfc2dbd4013d0b707007a0d10ba071ec19a700b8752041a41b04e0a27c004ecf0b20bb402d43cc183d1275d4841841cfb07806e0c2e54066941ac1aaa0796e9))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 15 700 16 CC8.ok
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
