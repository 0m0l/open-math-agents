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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,true)],[(1400,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1009c87e89c09848e48c87ec9989b08e03cc5bc1905c84e06c46c86cc6d43dc032590c100c6424050cb96209072ea58a41b96c52b04019080c185a964a041f82f82150820107b1b71781b506912b12c12ecb75429043ad50d886c100c6540042a5952010fec548072e594a41ec52109041d948601009848fc7a47d07c08a07d87a88d45cc49c680684692165886810a96218043bc1d46cc8120785b41c0010c4081849653a042150420100653170469c01948441782c32e5d4a41007e07fc2cc191ce588681749621a0421cc420100731040421d0420100874340401d0c0c100431000401fe1e61be1f600c962306e3188681839621a0436e0420100831020402292271ef2231b11e91bc1b21b81f01ed0aa1fd1290ef12616816916a13d16c1270ae0fecb38044f45c84f84fc1ccf0744114836cc82010711770087546045883905cc2880150c9c1069b3c642a04a0e5cb97329042a5d0e0184a973a05208432080550dd86c1437652a042a5d5201060b97c65b0401f51fb1a31bf1ef1bb1a41e21aa1b01e113a12f132ba9c63b042a4c8201b93c62b04036e4d010db3108041841884d84dc36e5d20113d0b70b80b906d0875208041a8014840413edd318ac10ad743961b04210c420100b43100612a58e81b84c63b0402e104810b5cba96590436e10a01849651a05486582c1ec651090612a54a81070006946ac6e46fc29c1801fc36dd0a01421650b0595084241cb9650906df195281739652a0403194941006dc6c45f42cc031909c1007642004031508c107ab96c54b06e5f152c1493006d46dc4fc5ed81b117d17e1ab1601770b40f60eb1210eeb87c63b0421cc82010ea0eb0a30b507b0f50f60f76985c4c32e595241502a84c41d908201004210107b1904241282972ea592410a30a965280616a58e810a9721805485902c10f90620875218054dd9068106cb75c62b041b4013b16816c17c739642a043d836e5ce010853208072e5d5241537642a042a5d4e01005fc68400000bc112916412812f13317416016606d0875438041d950e0107eba9c62b041e82f02c42d018c3fb2de010fecb58042b6ea7192c1b75c64b0403195141ba9c65b042a550e01b95c64b04036e55010db543806d5318ac13c36e146010db8528042b216a4868185a961a0560b585a942a0616a5d28156e5f18ac10b0743962b05086582c12fb248424108742180436dd0e01b74c92b0401640ec12b12a1381240630b8b85c63b04215086010af702a5d0a01b97c64b042a0036e5d01753961b0436dd4e01004e848b2ea5da4185a962a0616a5ca81cba960905c86582c1004d82fc3f43e83ac3944a84c03a42f83f01d41d81dc1e150dba85805a6dd7c1801c02942c0150c82013ee588424107d843962b06e1f18ac10db843805fb84c62b0485d90281cb964090616590a8100c642505dba8c64b042a1d0a010a8421805085d82c1004982bc3b42b82e4d068069101c53501cd55976029c28c1d400ff0f90b41250ae0eb0f40ec0ad0b80fecb880418c19019419819f2e1d8641cb87609043fb2ea010feda58043fb6a20100dba5204036ea001cba8769042a1d4a010a87538042a1d520100a875405485d82c10a8521805400ec9650500650702018001d88401437621a041802a1c86010a8743806e1f10ac1b87c64b041c01b1e003b81d82c82d03883a01f42d4284d076320804018840c15b2e58424100c6325047ba5c63b0436e14e01062853961b0400e606e0750ac2540db8548051b85c62b04e0038c1ac2f42dc28c3842a41d82ab2e1d8e410763108072e58c641cb87649072e1d8a410fec978043fb26201985c42b0661718ac16cf0db975806e5fb1ac1ec62109054dd88681547621a04214c42010a854180616590e81854963b06617192c12cd001db2e150e41b85c64b04828007307906bc97531905d5258ec1975c64b05d6590e810a5310804150c4201cb6431907b190c64100a543406976d9281dbfec6a04007407a066cb9642906e5bb12c1076421807b1084241004183721d60100000037c11c36e1d6010074c0372618101306700fdcb40404818c036e610101006100db98204039f0db985804031d0db984804029b0db98380402190db98280401970db981804011800dcb9104000000cf0520fdb98804014600321030400c4003210104000000bf0400002bc10075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x4fb441459cb90af06272a798ac128c00fd8fc8fb4e94fb0facee0efbb2e58241ecb97690458cb80ae036dc860100dcba40438038fb2ea5a410eecb7e62b072e798ac10dcb7380436e4860173ba92a06486982c100df4ef4fb0f98fa85a4e94ec0eb0ea4ec8f80dfce8ce84dececcdd0f84dd43fae62010fed98804b9cba8ca42c0ca8cac4c049818c03b298410ae06400fea650403fae98100feca405d06506f00eca93042bc032a60810e90af0b0edca619042c3b72992410710b03270b20b30b40b522d0b61ae22e0b7973a61b05c86982c123b0dc97380403b25d4150ca02e49d2165c86810ba849721a049b02ec36e106010b42790b9b8ca74a047b8c9dce99068173a642a05ce994a811e8753a61b07b719064100e64250403994941743a61b06e31d4e812e3c75e64b0772b996c10874308048c2e3295281543a60b0403623721a006e0aa0a900cc849cea0ea8cf4ce4dc4cfcccc32a72e92ea2ed2a82aa22f1292752701e013d1fbbafec9a04ac8ab82f8684ad85a45a87f4d23913138becc985e86906e85b85c85b4bd4f16f1ad41164388033036f3a237c3683313a82a52e72e82e92ea2a80ba96380512722b02ac0bc17f16913613300cb848cd98e90e98ce4cd4db4ceccbc03fb68010fea98804a84b8cb90b9ca88a908a4d00dba9004036ea5c10e2fda976907b6a59641eda96290448b6a7f9ac12692a72a30b31762ab13e13f1f200ec643048b4497f990c2412ee2f916d1771ad1611651602e800cb971045845ffb25d4641c97e65b0490b200de0c80dd8cdccfccf03d4c84cf8ce0db4c94c9dd275787f42ac2e4036ea5416c3f858c78d83cb8494baa5d4641ea975090527baa5cc641782b4861d42811ee7bb7299641061066fe65109041ac199ca99468100cccbdccbcbe0cd43d86ec29402ea5c81073230eca9659041d88c46bc79478f994842411a5ca9e65b042ea54a0100da4bc4f13b00ca62704207e06d13206f00390bc0bd0cf0cb7b2a5d641ea9752906a5f996c1386e93dcae52b07f948424100fe6550403602e82e932433e0bd3352ed2f92ef3262f73270e71ac12c1461bf0b9753804720928b30e3d0493516644d1ce98868175c00cf4bf4cec2e8ba8cc8bd8b94c90c84c8cbc0bb002a5d84127b27cb87ca6b05b0ba975804a8bb2a5da4100ea97504372a6201edca76907b7298241edca6290403729941dcafe6b0402a580c100a962307b718c641821960b045e436e086010f9179b8ca72a0401d4c5c1ea721090440eb75a621a046e6e329d68100bb4becaf8bb89c7f98842411bca73e62b060e5c8681b8ca73a042e0c420100b94c84becbd4b84aa8b8caa4ba0b9c9809849888d7b65d4e41ea9753904036e5d810da974806e32a5e81eca961907b2a58a41eca964907b2a582411bb2710053102040190c9c13dd64c868137b2a4ca4123e75ba93a047a436dd520122426926d1221ad1211ace642109046a72a7992c10ba94280402ee06b2ec2772b51ee00da98404f1f21ea06c1b80dba848046c81fc39036a5ce010da9758042d1d65886810b50b60875108041bc01d4c0c100531000402ae2b42a426e0622e500ec865047c003b29941dafec8a076bfb2681dbfecaa0436a1d6010da963805d1e3ba9ec6b043faea20100ad4abc9e982aa2b926427b2a22ba2a12bb2631b81fa1fb1fc1fd65b1b75c3fb192011e687fec6a0488b6a7b1ac11fc0f87528043e1d4e010f875480436e5ca010e01fcc972109065d710ac175a963a0725d50e410f87218048c03f69d601229879642a0769fb1ac1c974319071908424100a876304029d91011b80a74218072e1d0a41008b49fc99000000fc12a22a423723326b27822d1a400fdba50436ea62011680fda988045f878078478878c7905fc5b06abb6a1da410fda848041dc6b03cce2c1801844bfb6a59241180190c5c11ef1fa0ed0780ae06206607d1e9cb97319042801a32e5d4e41008753404022c27826023926d22223f1e8879643a0479419078c1883dc3cc182e5fb16c1b97c52b043b14009a49bc8f08b96c42b0429c7d42942a590e011f0) (cond (Nat.blt j 3) 0x5ced94a813a0014c54994b549d3cd3e41c59448b858c5944f44f8a80ff4fd44fc589e12a12b0b006c75ba62a07f2ea5a41fcba60905d6ea4a81163013b93d14a14893ed2d92dd40f006c308a44f858086594281fcb6509042a002ea1dc1a8b652a042c83a0e8005234fd4f04ef4f64e84fc4b24ed3c19c2943b03803845182b02b440fda738049ec2b402a1d4813730a1014913b14813cd3953e53a93e939949538d3b52bcc00fdba70403f2e8c10a80fa062cb9fe6b047f84cc4d486590281fcb6409044ac4b09b8facf8c4b44c0c0e406700e6325072e798ec107dc97e62b041e82d42d8de43801ec3ec1c029cc820133f37716b0b016a0bc0b10a70f02770af082d89fc2b42e82a4cb8ef02e4937f013d93e93c12f129538c49d190ca02fc3e50910b11cccb11dc04f54f94ef4bb4fa4a44e26449918cc9c2f43c42f81e03e1d4002a5910136c0ad0a94218042dc3a4dbd2189b03b09cc2ac2421429470329474013953d92f92853c93b12e13e12d53ac5402ed6685c86881d42e8da82d8db9124a2c2842883c518848d180c0ee342ac2a5906010bf07326f0b03829c1ec28c2e0ed8372dd6010ac754b62b04047c4f24ba4b44ee4e84b147d4f44e74bb302dd25832a58e0100dca95041bc2d0d902c0da0b0dca758045ac5ec36e9d60100a9654042a5486010770780e74380f9436975c62b0438c2a590a0107f2f80e60e90e022e26487a964a07b2e9da413a406e0770ab0a00a54610784652fa013a51c538d2f52c12a51c872c1982accec29ccfdd6a58a810ab00a9634042a4c4201ecb9319042fcac4e87a963a0562262370b8012f53852dd28d3891b12a83b90accf81821e5886812ac1fa2ae0073102047e8b538710a047ec04bd47f4b94b34a54a14ac4b20e90ea22c3a93a10eb0b60b7102a1a00cba6106df298a810e20ee012e92f12a52892d92ed1912811f92c11f128d2bd1941fc258c82010b20b300a632504fbfb2d842410b24230700710b30b40e44210af5838ca9429cc420123f0087536049821ee98e81753960b0478002e984c11ef0053200041987b1d65086811be0a22bb0db9438061f6e4e81a7db93a06176e4e810d8754804361482015d08c02150901426943a61b0616ea52810b730da75b63b06a1ed8ec11fa1e907b012990b92911b12811a11cc88d1e51991b51e90bc1fcfc32d8842410b03ed2b132007f06707b068ecb96290428403b2e54106cec9731905ce4c86810682e32fb069a64c62b042a45aaa4f18ac10740dcba7804372ea201a73b62b043729ce017192f1739521a069d6d8ac1ecb95290436e5520135d5258ac13ed3f12a62418ccd419aa16d92c1101a46dc190cbd0a74c62b04369d0e01010c91951c47941943f6a16011eba8dcb7a061d258ac137f011a10d11890b81e05f8c9b2e7992c10db942804046543f4383f442843238258c4201ecb631904198bacdc6a3725e810da7548076bf2de81543961b0479c9daa12d8ec1010f50a50dd08c1b43e09f32e7996c10db952804042243e42043a4344273e9426ecb9659041a8ae882a13213a726becb963905b10be49b8ee4ed45b7b2dd4a41cb7e65b04ac83c4043b3e343a3fd4394354284213e442f3fb44198ad9ce590681ecb64190401cc85012b2561ce586c147b2dd0a41cb7e64b04594bbdce5086811ae008754406a1ed92c1ecb9429069d6d92c10da8738069f6e52811a1dafcb8a04042c42a3ec4264201a93f33f23eb3b43b53ffecb96490562a62a5cb9ea6b07a9884241cb9ec6b04dcbb2e1da410dcb85804372e12012e736d231ecb96190403b2e9414468a16ea4e8184ba93a04db88c8b908c4b94af080fcdbafe6b061ee9928175ba64a05d2e98a8173ba62a0421d50a01308dc03f83ba3e03f43ee (cond (Nat.blt j 4) 0x163267a6d9859eda81a8598d8d199d9d59a36dfb1ac12b7064645e83ccfcd6a43a82cc4b802a14c810ec067a5db73a05300b9627041b61da486c1853921b04e943d038d0f0506638c739310a042a5c4201007310004066b67163ed96ec2b0764fb0ac16f2e58c2415b50063100056cc29d84201a76d93b040664630637b97c21b06e4f086c15b6759310a0405f463387b621a05ced886810a87108046a405f95f75f163566866263d666628000009f058a58ed9997e98b98b45842e803fb69810fea75804ee02ea1d60100dba85055b15ad5a95a41d83c49e94c46fc018c84010063212055d838402d8c9415a10725760ae0feda48055815881c003b718c1d97ec6b0418d6dcd9c854c42810a30a9a5d963a06976d8e81a5d973a042c9590031884c1edb6109041fffb08424100b932506e4f10ac10097327041f003b10941cb921090765bb12c10097213054914f8e007542104021d09010a85428061d258ec157b07431080435a83a1a5dc64a0405bb859421a07653b0ac1a5d943a04dfe9fae5281943b61b0405ab6215e25e952a1b40a87418054c4242d56943157857c017d179d788e965ced8ac13105cc4281547321a04b0a541080405bd5bb5f95e25ae5e15ef00532140401d4c4c14bca53b62b055803fa94e0138df11d69365ce8158fe1760536d537421a058cb97429069765d281017c17996e08a5ec64a052c944b14eb015e57c17bd7a96c17b96d979149a61d8424100a9871043a002a5d5814f64f44f306ffec61090534af534cb97609072e5d9241461fec6419052a92a538c34f3b95c62b043ec05705ae57a5a75bb4f0393bc36e546010db9538040254c441b93c61b06936e4e810a4310804f8c2a150e01854962b0429508601539421a06976e5281b94c62b0405a157a5ae56d57c5342e41d33e3859321a0405615b657c57f5784bf0a87508054813fdd64c8281479b93ec2b054be976e4e81016b569d4f16914ed6cd6896c55cd5e55e96c92ecbd4f4124f5153f52fd3f0ca36bb25e8154ef93e829d90a0132a32252932832b52cc98742904c9938005a95a35af5385375625ad57e56c5754b84b52cbc4c4ae4b94ba47f4f64be490146479016a16894dd5fd6b94d95856b15f55ad5d12dd2d0bc1c2818b6bfb628128c4ac4b74b814d2361fb1ac1391f13cd2ecf37fb2582410dc9728051d0053257d53c5705a35315a94e84e94ea4ec4b24b14b02eb4f44f52b34f70a85108053e0da548ffae58a414a206a4805775a057a5a652e52f56c5a45394af4acfecb96904b9f6bb2e2814a34ae4af00cb875076bae628100621050452274eafec976907fb188241daec98a05394052657d56357153d56453057756c5254b24b34bc4bd4be4a64a347c4a74a84bf4a52bf3a94e54f44f83ad0d87438052b85471feb964907fb2592414fb76e3b25e812e8014815e14f95cbfb190a4146db87ec6b07f188424163ae7f1ac1013e53f14e54cd59d4c15b55c5200fecb40403fb2d8100ecb93045ec5e85b44cc5982b81a1b06e00feb9504af0ded2dc036e5c8100feda205326843700dc976043fc6e45f05fbfa4842410cf2ad47a2aac87e62b040530dafec7a0769f992c1c75e62b04b80371d5201c74e92b052ec371d0e014be373013ad3a94d54a14f14d94895805dc5b45b0abd0910b05b82801a01808f45c41b5a36dd798ac100eb875076bfade810f6bfae2812a0013d94a94ed3f548d4dd4c53e94c149059c5a0aa909c369c86014a41321dd6590a810ee061079648d85ac5b5a6cff459c5a81982e5e1344a522e3670fe1380f40da821804400ba752043cff2e9ca414af0bc1654b31270683683f20e60e5014a822850bb014d14a53f14c14a948d2fd3d93e9c0f8074508c45985a0a2c580584a8d080fe058859459c3e41f1760eb0361d4a010f30a6 0x6e57086c100db952040365940137873b0ec4b80b427c1610fed65804912f1330e970999a5ae4d457a17f00edc61044d1dc09d8238884077a7b277e859610a0401d84001549610a0436e1420116f4dba97c64b05d844c5bd0056276e7ac7b87747e327337c4ef4fe7325643696e96b16ab6e76384d5e3fb18c6414fc52d4fb01eddef5ea9f8ded85c1c905c5c8c2a584201ba87639072ea58e41364014f1da1eb1dfdefded1ee5ecddc9e993a53e0254c420172b13153d375b63c21b042d6e5718ec136628485aa1d803f89235a8db97a06a1f71ac157bcb9751907b7190a4156a0097542059e151d882811210a8540805b8dc95cc0076777b07f0a00a17240a372f0f401de9cf1e99ec5dcde9d2f53b1c8189aa16d8ec13365656784ea85a973a05be6e5f18ec1019a4b01dca152d8ec185ba74a059e5d0e98ac101dc1ea8591df9da9df5cf5dc5cfdce43f548915b80792ff0d8510804fb468c7bcbe436e53a46f972407d943c61b059e43859e82f8076d16185ba72a04190f9c1a0077f76777976576c72e4af4be6f20753108048c88806c5bb19992c16b4bdc1cc35b46ff6fb2f84b30beb75c63b04022763d0bc5b101d9ddd5dfdd859edd0a586c11b65ac01d85d95cc8c6685f06376ee00943250590f18ac185a943a0588c0135edba76904385ba73a04073a73e13215468f85c3e500a432505885ba43a0406fe7756fb73776f73c7247357287697734f212f6e20043212042f00310c941b96c43b057961db10ec16b14fe0043210051e92a54c4019084414a75ff006431505ad9af616990e81b97ca6b056f698f086c14ea85ba63a04601bc5da5cf139848dcbdaac025d9041876a64b061dae92c13615b74e5edba64907b6e9024185ba62a05886902c1003edc9f6eb992c1edba6090616e90a81421a60b0406e57307367236f16eb7290f673c72f7206ef7221ea127b96c21b046dc03b2c90100cb213042b18e92e918c369442010fd5ae6a50da85280436a1520100da8520436a146010da8508043fb61601859310a043900258c40100963170402e58dc167e6a95fb843961b057f836a10e0107106c2a800c6211043d002d8844100c63150403b18901541c0932300ba850041e3b6e94641ba87609049fea1ed8ac100dcba6057f55bc372a16011052069c6a87c64b057d0601c81b91acdaa1b997fd8c55ad7e95b2165d0a8100743250441a30d87218058bd7c3fb19024101bd5ba9b85ab9bbdaec25f05ef1a25ee14cfc8bd6c598c06ee6ba6e96e06b7471f642109056e95d25cf18ac1d8ec97a045b7b27d92c15ae0dc94280406ba6e16a76e86e767c6f26e36b16b42701a20064210043b44ac02d9054113826200db9440650f18ac11002e1d5c12ea1fa00cb8450588178095a810a4fd1c5bc590b374356c16a406e76e16eb6bc6aa06017b1697aa12d8ac12bb0d84218056940361d101d8ecb4a0763b25281d8ecb7a06d0f18ac116713c4f50db4308043725d20185b743a05d0e582c101aa1aedab9ad1b859d1ad54198b92891b892199598d8c18f590f086c10caed1ba8762904ab97b55e4590a0c3b006be6666716b26215f05ec5781632763ae5e810ea01991af1abeea1d92415fd30ad806a16636a96ae6b467a46700c42130459cd3e33f2626304cc5975c21b04262001ad59a9aad40ee6205e563b859743a045815dc063da8ec97a044f03faa16010feb8580403fae0812eb00ba8520403eea141018dd9d59f59fdaa19859d04f0fc16d56dc19ca3b812746f17fb258a415ae12c130b96ec2b06617086c107601aa58cd9a99c19f99c56c418c66245b30f40bd1380f10f72803b1894107471a1e4009310405000a973404025cc0c13c066b6796656a562d6a35f0cb97629061dae4ac15eb073753921b04062a67f))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1439510a040768062d018ae061c018e1062ec18a7664061bc18bc062d9826340182712b060a19b9acc361d4e017ed4242bd6f7748753a04c0b676012b6ae0097311065cf086c10a827606e84db93a065ce886c1107096ad798295ef862351eb0018a0062e8187f27a062bd5a802ea58815e60a76200ab233107a40062e018b2062f818ad0b17e347b7be0eda848048c439c79c3fb61201018e018ae63a43f5f066e6ee01cec18a70628418b80618c18ae062d0186f061a49d018ad6372c8d9bae125d4e8167c007653605fe03f05b5a81af45b9cb994f086c100c5213059e99aa125886816774fb0a841080402a594c184ba63a051bfb6e996414356306e70018aa0629c1839062c018a4062b818770618c183f26a1760a57fd5ba5e907e00ba862049b002a1d84106c0684650ba135108ac58c5903060a59c5ff9fa99cc595fe980ba7548056940062a8187f06298187306280183f7f907a43007513808b8c1830060b9fec8a47b5ee9db47dc0060d0186b265061fc18a5060f8183a061f81833062ac18721710a00695b55e40792680650b753506652a0747f86fe46242f13707c7f333e5d78cfe8036a5d810bb06f57b490d15513975a21b04590182d060adfe0b40513f34a1604ab85da73a0402a5cd817e34a2176854a93b05fa4bec18217b432b00182d061e0182e061b018a5061e418657f256b00eca60051fc37ff7fb68fe18d87ea6b048d85c8fd80061a5fbc0150c4c16924c023a061e81874060a41860061cc182f060a018a00619dfa16a96e41b90901a44b1e16607523d682b14a9b3ef20913b060901822759641a05fb1bc96dd5c0976143632d0fc135feca62906993086c13e8284d11fd9a56b11e0ba73c21b05fcdefc5af63b29e817f67a9320001869060e81823234061e81822061b8182d061b41829061d018617e70683fe063126605801bd6916cc8dd40a652455f88fa402a50841edba429044cdff1fe9f9dbad6c15a7b6e98a4170032884c1067009751104298ffcc8c7a46f8bf5cdd0b03c82c8bfc412b75ba63a044ad68d1bc036e14811e27ea1622ed7ee1b601fe818720619418327fb060e403b25d01537111b0f905805ecf95fa1fb002150d012616e992810018627f7060d48847fd524c42810ec75080421d50201754c63b05d72992817e4643a21b04006184182e5e4060ec18657ef0619c1827221060a5ea0295e9d7982ea486015857aeedba329055c402a4c84101fb01837060f4182a5e07eb0618c7f5122012911e90285e8d78a1dae8ec1fedba390407e9060cd6f4183e060801827060d0938f915a95e5eb4fddacc2196fdc997cc2c15e18a9ea0e807c87a00060f56f1ffc1834060cc183900ca965043cd4a1e9bfb728a41575b96ca2b0401f5060c16e1fa9fb87fedba690450f05240f1fca962905ba57e80060c8182c7e77e17eb7ff060adf80182d1f2060e061f573c0fe7240ba8508046a049d0c84a53f4293fb729a41edbfcab044d3f2a1da4101fe9e8020a2140060b1ffdfe418320609818307bb7f2125076772072cb97639049ec36e5c6011e101ef9eddff87a418247b806081fd9ed418297e20608c182d7ef5392a85f05bc177622fcb96290402e588c10f30096210050f8032e49410f3564321a75b21b047a1e91ddc02e58cc15403fb6d41fedb62907fb718a41fedc429049fc7b0d5672a40eda548043b69d60100a8542069f6d8e8177136a77c873c21b0427a47a276f16111cc1cb98c05f58b007a77ff761876dc4b0441407a572f87dc64a07b7f2e2810ed87380407f96fea87db6b07b7f2ea810eda8580407e87e25727bc7a87b57f57ef7e90653108072e594e414fd57258ea97a95b63b042a544201 0x106185fb2e5f10ac1cb97209041834fc4210907b6ff12c1c5421090725ff12c100fc64506e5ff12c197db42a057abb7ee6281061803b61d60106185be402a5d4810ed9758061f6d0a8187db43a04cebb6bf26c11bbed9fc6b042a1c82017a7064a369ff1ac1a87d96b05cf88a55a40066b0dc9cd419b626d6a66a25d80a564690789cdc187e00193d066dc1977066c4196e065f81960066ac19ac066d4dc5cd1527d063906b17a44a0ccc295607b26c69950bfc019084c1763b9c642a05ea9f30182b006521306e7194a81145fbfb71924167c07f485f930da921805cc06eeea710ac1001960066b41975060c17990f4dcfb1bd52c1fec654907d50842410765428040064cc19aa0668c197d066a1c9cd9018b1722b75c42b04186d073a8b753a050d94b0186e72722f06ea75c42b05d6990a8106ffeca649040065e019a4064a81979066881935721876c21b0418b00f42ff071146fcb97690531cd94d9aa5f71ac15b80eda988046a80065cc19287f37fe72a7670ea7f50019720649c18c365c86017657287f30e800193c065e8196f3360658c1933065c0197606495ff4d00cba96052e4187b4ff0693b2063fc3b0bddc89d9dc802d4be018a9353ac2a1e3b7425060f01827097421804188aedb742906a2dd0e810a8310805db20e550681839741a05c9dca418e1417620a042fdfd82a50420173272ca9c654a04d00196f064e01931063e9fc819650e22ed6f873d7dbd82acbb8187f0d3855060d4182c72921fcc2f1ca9cc05300065c01937064c018f906591fc419656ed32a064bc1921065b8384bb1bddcf1e6f50aa2ed061f8025d0c014bf2244c18766e745fc54f5ca150f086c1060a2e71952817b676c0d974380418326eb1f30ba74380440609add314ac10b5729edc6529058dd8cd66311356aa5a010cb403220658418f97e948ba55fcfd803b19541fec6529041d94820174a652a07fb148241feca659069d314ac1d9eca7a040064fc18e80649818ff064f5af019332f9064e0dd818e36e672b6e4009753004de87cc032e5d4106191ad5ee9ef0365d4e0106089aec78c2e9d4e011df8df9e9d7192c17fe0954218076fb29e81fedb76905d5298ac10b93e400192a6b22ef063d018e6064cc5f988d7fff2a5da415fc12067556b3be2f80018e6063e818f37b46b00649c192d0649818bc06d0a42af6ba6ff060e87e4186d7ae7f51796fd7f721b81b9c9ec1f9481bc9bc146b24418b7062d454b76e66ee6e973a961a05badfc436e9ce017b36e900cba750400638818e47b006489ab019290648c18ef063d818fc062dc18b82e90a02ab6b66fb7aa6f96bc277060d93f106ae3418b3062c53dad93086c122c6e20796ed6eb061b65c21b044804847cc19c8845cc88818670da853805fb9fc04854f84887d11a908aa2d952814b7a73b21b05b8dfa52c1eb1b8b29d50a410da7538076bb2de81060a4487b7f2de8175db64a043b5d4e01001923063d89a61daa52c14a6cba94290400639cae818fa0648018f5062a418a8063d018e077b07127c6a76ec6ea6ad2684ed0e572c6c21d4c2011e50f45a90610ba5f00a70a90a81ba0628c18a14e62038a1f729a81290edca429053ad3fe1f6e5281009754104b22e57292c1539410a04cd407792b2063e018a0063c818ec062e018bf062841a49d19fdb91dcdb89a949813946f83b56882cc2802846cc187c061e92fda5e90a26ac0636b76b52dee9ef1207ca65c21b053e82e9952017786af00abc18f5061f4187e062f018ef672063a818b5063a4f1bb72172556806627167c6e17706bf6a223d4e20ea57f0b007d07e1b0061e418774bc5d7982e96fc75e219196e53086c1b9ca64a04025d04c1641a20b05afc0062b5dc59b418b7063a818e5061e418b0063901849b19ddaf1dadae82d56ebb72882416a369ab9ab1ce5946810793a13a30dc75380471b3943a21b05d72a528176d6a44a70ca6548051d1946882c10fa) (cond (Nat.blt j 8) 0x1068e81990c17b819e652d53d001a7d06ab01ab7069f81a6047106aa01ab1069dc1ab506a901a6a06aacaa8aac3067dc19f81210e907606a06b7f9066fd0a8ac0ae4ac54c41a3b536068e4ad41a260819ff4340688c1941a330679419108818314e4001ab6069f41ab006aa81a3f06a8c1a3e429066f8021d8d41067d419f6181d0025d5141754921b04185d0e486c1068b819e27e1f6d9281060acae0182c2b7001aa4069d81aaa4a00096212041c00069c01aad068d81aa2069d19de1ce486c1873b92b051f0006aa41aa0069b41a7106aa81aab068d11941aa5069f01a72069fc1a6b0f50bc0bd0be12b4277b57e4067e1b7018770973108057cd7a90c99a94dc2b0517b57e1a93dc2b049f01a6a5b70ac147742c1c37e95a13fa2a052152614a941a2200743130513d9e4006a941a79069fc1a6c5e2876a93b0419e5067900068b01a74069dc1a7d069a9f9419ab57d522067e8a850c019e44310678d0ca9db70ec1001a67069d81a68069841aa006a841a2a43b069c81a6e069d41a7b068d0ff419ee0eb0b30605150097431057c01f8c0a9430805d6a50e811c029d8d017bf3f0276277feb9429053ec9ea9db712c12019ffcb643090419fc067a40068e41a3b069801a73069981a2c069b41a77068881a6a4336019e10b9061f4fd89a52c01877551f419b9067f419ba067ec19e81c19a7067d4f90029d0d01064e402e5d141067d32e50c641066fe1ea50e817b73e84f426f273a7db64a040068e81a26067b818360678c18380019fb068d01a700699c1a71068c81a39069981a6c068941a3f069c90b01a380bc0a30a40a50f23fa43700c3212040370c9412b3a95dc3b05689de5ea019bc380310848100dc4250519e1e5086815745bb009542104b8c361c42010f8710806a5370ec1a9dc64a0419af064989a8250c420197b621a0419e90679c19b40678419e285db64a05eb36dbb0ac142e001a37068901a31068bc1a61067cc1a22068a018e3068d81a3c0698819eb068a42b01cc1d01d419cbbcbd01a01a41b81a81bc1acb941b41b018019a20668d56794f03b542d2a93ba06591edca6bc7a5060915b15fdbb36a7b0ac100b962505fb4fac18a8060b10c1107973a921a076a7b12c10b412e87a942a0418aa3610096524052c42a4cac18b285d963a069d6d0ac10669c4cced80068981a37067a81a24067ec19e20688019f9068b41a33067fcb9828de2eb7c1a01a4cf0c67006a4e74243b13fd0ee0650660ced5f803f818250818b40608d8808345001a2c067f819e10628418b507163e0019f9068901a35067a01a26068dc1a36067f819ea067801a31067f419f7068ac285c2e975e7c180184a66e0684e54223af3fb0bb0630642e82ea00421050419a376006695dbcaca421090440d9621805db1094197cfec4209041a00068981a2c7af3ec7bf525ae90a81fec421905ebf6ebb12c10019fb067f419f4067c01a2e068b419ee067d41a22068a019b70688cfa1eacaec1e132e051558ac4c065b8196f69b2bf2e148197610ea819a72dce2e5b292c1770766fedca4905d91bd87d07e0e7ab0019f8067e81a2b068a819eb067c819f13e5062b019ff0689419b43c18a607540af514935035d886015977b17f67f45f17bc7b7061c818418c1881942825b6d0a81ed7fc6b0418750d96508044900194804175db42a0418320019f1067cc19e6068901a230679019eb067e019ea3be067f819f5066b5a8da888065b0ac41b892b628b30a9e1da50ec10658c196430d3d02b42b637f065f0197072d00b964307f2e5924173afedb64905ce1eb6a5ad0ac15818725ee5bf12c1063a9c22674192d0600019f2067a019ea066fc19ec067f0edc19e3067b819a60679019fd067c419c031884012ae00c641404032591c1c942109061da50ac100762120429d886012a300cb647072d08424100b432504031d91c1c74210904bd003188481edc2109040371894100cb973056 (cond (Nat.blt j 9) 0x419e81c4d018fb1b11786905324bf441b803f195410648d206494006cf93fc1b2b06ce81b3f06ce41b6506bb84901d882a063fb61da410ed8538046b45d43d83dcd981ae706b943066068884c0cd88b41a2775d964a0418fa23f23d001b2806ba81b6106c9c1b3606cec1b2106cd541201ab1730f40f507227c36406b941ae3063a0192d069a05c85d07099dd0064ac19bc066f86a819e0001ae906d801b3a06cd01b3506c981b200711801d50dc11a948852a0fe1710f20f327a36206b8c1ae10087532045bc5c41a653a5233067e0f393a4d5f1063d003b65d01067f08e9d5370ac1001b3b066f01b3506cbc1b3006c841ae406c88694e114981b0a901a7b069f05b05b45b81a623a2066f5ca4c4e628187e00eda9504227e063cc196d065ac006cb81b2606cb41b33066e81aff4f32018ed1a316a3003fb71415234b00ec654804032d95c1063c418f3063d4183f148424196db52a07b6ff16c1001b2c06c981af806c9c18af17c1642f70677fc142b0be86cc1bc006bdc1b2606c94417b16216316417a53e064c0006ae41b3006bd81b2506b941b2406bdc3bc19ea0c5e85881849acf161163068dcddc18b7063f09f018fa063e436a1060117853c064bc192e065801a3d001b2d06c8c1abf06bd01b2c06cb81aee06c881af506adc5e0581f2693418b5063e81fd2cc1a3b0ed13f7655bc4f94a64f25a31b21f3273141b018f8066a61365ce81062e019aa063d4193e3dbec19a3068ef65bb16c1067985e4785d2594a81001aff06c8c1af106ca818a74e406acc1afe06c901af0066adb26517413b5b84f54a257f3f926f4ab067b83a44f02f42f8cb41aae06ab09cc1a6a069ac90f738b28d062f8bbc19e4064ec19e931f068e08b419e50662018a9063dbaec5b05d52e8ac174ba52a0419a9063800299500134372952010638b294842410638c006bc01aea06be01b2306ab01ae306bd81afd066901af706ba54068a8187b16d13413513636a068956c53b91ec187823e876dc2b049ac1a620698d5dc99e13658e81064c81a2f6af0e00b40b532406a941aa30d96438041a7c0ed062d003b149413ee85d964a0419bd87d964a0419b71f606e2c197f062d950e486c100b654004365952016a40dcb5480418b61b5062e32e548241cb5210905d2a54a81a96b52b076a7b16c1060dc006b99d6a59281ba754290418a4674001ae5065c41ab6061b41ae306adc1ae406ba81aa306bc01a7906af42bc4e8484488346c2fe068f56171060904060c8f2b515ee8ae0d57e392ed1a02061bc18a3674330432436068c01a74068c41a720b6068fcefd5959901a3c07e069b019fe6bf575001abe06ac41ae4065c0186c06ad52a41ab606b8c1ae906a881aef069e01a771390ae0a2545c001d94c812fc0da965804c0ff2b200dca2505ed8ad0957a4b74bb07c00ec325043f118c900ca96705eed1981a37ba6dc2b076ebb0ac1dbaec3b042e61dae8ac12a53a1068981a6a0689c1a680ac068d4ed54ed8e81a32074067d32990c64156a6e7001abe06ae11f818612b72ee2b0061dc1863001a7406aa5be95c51b92b8006adc183f069ac1aa2069cc1abc06aa01a7506b801ab606aa41aaf47c21fd8182443e7ec7fb068bd30a112c0f30f40f50097623040258850106285fe09e8ce01a287f767785dc63a053d84a01a636f656d069852a8bf01a2e4a385d973a04365d5201061881a295fd06b0d97108048f01a3807826d07907a001aa106ac01aa206ae41a6e4377e5068a04943b03b43b84ed108187c062954d0cac006a801aaf069e81aa1069b41aae06ad01aba40d1819fa067edce5ce10d9f901a272c1e44903ac3b03b4ab54060a8192d533066992d043211b83fc066fcb94e94e98036a1501068f4b8e152486c13a737d 0x419e20ed070e01c2b00cb6430403b6e9412e446e067887f41ab67ef06bddf9c1afb06cb00070903a01bf70f4070c41c605fc070cc1beb0eb070a41c260f0070d81c2807606b914d82a0b859e19e53dc1abf49bbb718842410f50bc00fca6506e5ff1ac12a842b27d065d81abe27e78a8dd76d8e8187db62a061f6d8e8184db62a04e0689c1aa73c19e054db62a043101afb06be81b3406ccc1af9a8dc64a041aee464003981c2c070c81bfe06ff0614706cb01ab606cac1ab406d9d2a01b244600038c3941bfd070ac1962643b62b0419ad1a606bc01b2f06bd598ea36d928106ba918000e20db6438041aac00b642504006fcc1bba070bc2f41bf5070981bf7070941c2b66806506acc1dc1b6806b9d2886081b274b52a027a06a941aaa06c901b25001bf20b606f941bbf070942f01c2906fdc1bb906fd01be306fd81c2406fc17a819ad070b81c230b906406ac81aad791880365d40100ed754043b550e016692f72f106d911f825cc8201b73c62b04036dcc8100ed734043b4c420106af92f4fcc18f263e2a74fc06be41b81ae93c1aa40d5320806176dce8157100d5317054a1d36dce8100d8512041afd0619d7f4e669203b610e0184db72a041afa008421206a36e52816e608bb0fac197e06b95e8d0a50a91b8006ff02a81bf206ef81b3546f27d062c51b818a806ba90a6ea318ac14270108b63b5d28106bb54c4006fcd6d01bf806eb42a41ba906f841be006fb81bba06aec1ab06302be2792e4853962b054e5d0a8106cc41b6506bc94e5c868163bcb72109058f1536dca8106ad2176e528106da02c8fe80069d01b7c07f06f9c1bb706ca81a75069c01a764380953208042069ec3001bef06f941be662806b9c9801a6f23a069c0006fa41b7906f941be406fb96a8196d2244a53bb062e8032a5dc12b326e069c4ae41a7b069dcad81a7a623a9db75a04aec9bcee8fe0196d069e0006f981d01baf07307b06ecc1be25a706fac1bad06f84196a4cadc19ef435321a0557a8063eddd9d4ed8ac1381a2aa654319071950c6412ee7299681cb9f65b07b73d96c13b1062c072aa067ac1a6522f2b3fedc61904f80ec550f186c1b75c61b041962439751a041aa87323ec6282636eaa9dc54a04006ecc1b7506e9c1ba206406da41ba006606e57a07206e981bb40fd950c6414c7066e852019fe069e52cc3729066addedda460e7068e819eb067bc1d01801d5a0e966b7665f8001881941bb706c06e801bb106dec1901b7306d9c1ba207006ecc1bad06e915e01bb206df92c802150c41727068a5de43725520176600432140550ed8ac10e22a4066f018e9543861b0419b4005432504285000c9651042843719520126afec621907fb7182417697245ed00c9603041a6b439652a050e548681069aedd484241f652109042e50e5d4a81edbf65b07b7d9528143db52a0419b00610ed43080419b67d3a4006df958db06dbc1a2a06da7fb7196411bfb6d9641edbfc6b0402e59441631067a019a80679c1a201ee97b654a0419a3001a24441b6906df41b6306ddc36d9520100b65250419a459d36d8a81068e86e419e80819e2067ec7a419e9065fc006dcc1b79068801b6506cfc19bf00976500419bc067e019f91671e7065f400c1b380098611040181b7506dbc1ab100506de81b795ac00606dcc1b6d06ae8018453900906cf57dc0201b3c06aac01c1b3753500606cd94cc0141b3906d81bbc0101b3806db01a6000306cdc1b71876210904006dbc1b6406be01b3e06cd81b3c06d8c1b69067c01b355291b91a11a01a212e1221230a02b8069d8aa81aaf3b600d8763041b4dc41aaf06bc81af00615d4e5398e13b07206489d068a018b12819f01403f259411661b12b106680197e069ec19260ed74380560735c1929064ac1d9874db52a059001b6a06cc01b3f067ac1b6406cf81b2a06bcc1b311819ec07b2b306aa81aab284dd97e47f433d74d1b417b17c17d069c4ec48fc40648ff1950e41065e8abc197cba8c65b04ab0dc8006cf01b3b06d841b2d)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41d3506dfc0074d1d900074cc190c4201001d31073940074c01b2c001d2f06ce40074b5cc80074b01d3b378001d2beda2109040074a41d37733001d2816d001d27ca72109040074947c41a3a001d241f0ed62109040074887b9fa00074847b41ca5001d201ec0af001cff1ebca62109040073f48d00073f2a5484241001cfa0739e61484241001cf80af001cf71a3001cf6c652109040073d299484241001cf20052105040073c0014840c1001cee33f001ced2f3001cec072ee61084241001cea62c001ce9068cc0073a01a79001ce70ba001ce6339001ce595421090400738c1b3c001ce25401a1073d1ad41ce8073bc1cbb073c01cea1ad073841ca4069e01ca33e50ba06c9c1b2b06ed84bc1b7d4210718c1a6800edb770478c1aaa0b706e9818ba73606b1671364f5edcfa6b0459c1b81be306cc81b6f7bf641a78201c2b09dace067001ce7072f81c7e072841cb8073b21d318ac1070fdef41a6416506f8433360d87518041913f1fc018d3d01a700619418e973c001ce4073a41cbb073a85ec1cb5072f01ce8070f5eec1a6216306efcfe9cec35fd3d0461f710a813f10708c1bb753a060a818e3071853fd5d81878001cba071f1cdc1862067f41a2c001ca71a1071ec5e01cbf073841a6f072e41cf2073981cb8072c81ce5069c42c41a3f16006ef03b5c86010ae06bf41b211a612506dcc1c39061f01b6c4e25e5064776070841abd1ae00d8727054d90b4036a088172d1c1bae06ea418bc74db92a05cd1af83ec3b614601093e0187906dfc187106dc40172072c81ce0071d41cbb072b02ac1c34069f04801b6e06be0fc81b78062b01b2506d89ec81afc1a100eda7704e0ea743804016f071f81c72072e01a66072bc1cbe072f41cb0072a41a680a8070c41a790fd06dac1af53ef06dd418a913706c881b3f7af5bd0042103057c01ba0421c60b054edcf64b04187b75dc42a072e5042413e1753941b041c30061060d818c206ebd3b839d3b40072bc1cb507f061b81b76061981b69001ca167b071a459c1ca800a642504196a4a74ac0639018e27af06de83add4e0107206e891c01c2c001cad072ac1cb3068ec1ca41a773007b069b81a3d1d3a2e9f192c106d901b617ee1ec75a942a07fb6a5a4106dcdd36a4a8187da94a041b73001cab14206dc9fb818a77a8060f00165166072aa9d2d8ac174a962a0418387a5001c7a5bc7c0070f01c3b16116266d072981a302f25b706e8e1ee98a815af87a962a052dd1e01835068c1e840072941c65071f41c70072bc4d81c77071d01c38070e41c7f072901caa162071d99a81a2d1380728c1bc1bf80e406cc81c2800c9875041b01abb06afd68c5e0a2ceb0c06dc81bfc070a4d070b4e6a73c906bedecc021d0d812374b306f8142ed062a7b7f262814b316179ce7e988424156a473068ac26fe7e9061eddf01830001c344a900eda840402a1d40100da85504006ca01ca1071ec1c6e12d070f01c300719c1ca6136139071b41a2406606fbc2ec1b2975dc64a043b5d4a019752109055e0e841b6706fc402150d8185dc64a043614860106ab41ab113606c901aee873962b05672c74dc62a05cf718a810ed73080401d0c0812c19fb18506cd819f62a9f71928100a8732043b69ce01001c3e070e0f5a05034be47c06dc00071b019f4070f41c770ff067d8e1606e9141b3157f092841b7c06d8c1aea4f9001c70071a81c3c070dbf2e58241cb9f64b041b2c060a40071881c600719900688dea51dc18627637f7001c3262c06fe81c66071b037190e012018fb43843d101b2b475061cf2e7e9ac1fa64309040071a01c6106fd81c343b05761d0801869065cf2a7d92c1fca960904197e06c900070e81c380f9070c419e8625070f81bf3071ac37190a010fe00fcb65043911b43a81b7906c8d2c299084241111c8ab05f020679d0bd0d0fe890618c192e001c2d06cc01aee06bfc36a50a01001c325ff 0x1001fa507e90850c4281001fb14a50019757b4001fad062e0007eb00372e881001f7707184007d941974001f6407ae4007e9c1b38001f6406fa8007e8c1be8001d2e632001d2d0fca988040074ac3b2a6201001d29071d80074a01d2a001f7d06cb4007da41cac001f68079a8007d9c1a3a001f7a66a001f795b9001f3500d987604007e8419b5001f7606590007db4ce0007db00372d841001f72768001936763001f6a42f001f3700dc96604007dc81f6c067d0007d992b8007dc1ae0007da81f60fedc76904007db0192d63d00192c7f9001f6f067c8007dbbfae5da41001f6c07d897b4007dad8e8007da81e32001f6b428001f6a3fd001f6900d876104007d9c1eeffcb876904007d941ce6001f64731001f63079a0007d881cba001f36fedca5904007cc8372e9601001efd00db95604007cbc032e5541001ee86e7001f2b06ccc007ba803661441001f2806980007bd01e7c001ebc572001ebb00d875404007ae40361d401001eb700b875004007ad41c6e001eb4063a0007acc1e33001eb20688c007ac4a80007bf0e80006380e80007bc8032d94c10018bd673001ef1fec965904007be81ef4fcb965904007be002e594c1001efa009765704007bbd3bc007bb0372e9201001ea600db84204007ba01af1001eb1060c4007acc1cff001ee75610018ab4f2001ebd2ad0018a97ab001ebd065d4007af01c7d001ee607b813b0007b953a8007ba01ebe06484007ba41e71078ac007a94cb4007a9c1a71001e75078880079e802615041001eb7075800079ac1a36001e6a077a40079a41cbb001e6806ab400799c021d5081001eb607ac01d29001d3c0076542040079e41d3400d801bfb001eaa0dcb538040079d418f1001e63077b40078f01bfe001e3b0e87538040078e57ac0078e01db6001e37067e00078d81c34001e3536f001e6b067ec0078e41d7b00cc802d90d4100cbc02590d41001e2e0749c0074941d27001e6306fc00078fc37254a01001e60069800079cff2e54a41001e2c074b80078d402614841001e6e071880078881965001e21075f80079b14bc03242f600c9002594801001e33068a0007998187f00bfc9800079a81e64077c802ff0076425040077d81a73001ced4e2001e3f071a402f6065ac02f50768002f4066bc0077c021d4ca0100bc40194c9c100bbc1b6e00bb80190c801001e20631001e2c00cb6130402e30da96180402bf0ed8618040077e41874001de10a87518040078c01e2acb96519040077d036e50601001de1069e00078ac1e25cb964190402b500964150402b300964100402b20076415040077f41bae00ad599402b400a6315040077e4ec002b106ea000778c1a3500ad1fac0076a81c77001ca106efc02b100642120402af72b001dbe0873218040076f0214c8601001dba0053212040076e0014c8401001db60843218040076d08e00076cd9f8007797fb72824101ea3fb6d824101e99ab80076e81861001de4076f85d800778c02e580c1001de000b76030400778c1db97fb001dbe076e01c24001db8fedc409040076dbb729024101de59f00076e01db2072c80075995cc0076c0b940075901be800990019481c1001d7c06f800075ec2a0c8201001d790d73208040075dc6a00075d81bfe001d751e0001d74070b00075cc014c8081001d7106eb80075c01d0c8201001d6e071dc0075b4010c8101001d7cedca1090402307ba008bffad84241008b4029840c1001d74cb951090400749c1ab7001d64062e000758c360c4201001d61424001d600d73108040074f818e0001d3d06d880074f018b5001d3b0d53108040074e56d40074e01cbe001d37069e80074d9ebc0) (cond (Nat.blt j 13) 0x10a0f0ffc03285b836162d37633e3b10a3bc33f93a187dc63a0519c283a0a1c858d0ec03f92e437575dc62a041cbc063cc3b5d420132b32a1272313254a50ba181e8bf040828e106bd132b2001e4bec9a46c87fca9649049a510019faa85b93b0403263203254330819f62be1b60a3fc8c44d81d04ad0b803270b12300a3f8007e1ac23b069c0067577b019d19c81a3e019d01a3e019c99c01a61019c59bc1a65019b81a68019e41a7f019e01af3019d42829019cc28a9001b7d066bc006df18f400a6ec1c6e0029ba0a6d32e7f1ac10029b7eb7fc6b0400a6e95f8006dd7b6fe9ac10029a8ec9fa6b0400a6c429ab5680029abdcaec6b04006dbb6ebb1ac10029b006dd800a6bc28fa0029aea97ec6b0400a6b81c230029ada87ec6b0400a6ac19f20029aa066cc00a69c297d068f800a6a02930079b800a5ed784006d836eb996c1001b3edb7e65b0400a5f02976b96ca5b0400a5d01fa50029797a2001b38068fc00a5f419a00029760a5c1dc000a5bc283c0029220a2b000a5b4282500296c07f8400a5c4296b07efc00a5a819e7002969066e805fda97b63b0405fb073b005fa0678005f9074b405f80a3de1d2d8ec1017d9d52d8ec1017cc296a06d8405f20a3f428ba017c428e0001b22dbae62b0400a4eae5728ac1002938b94ca2b0400a4dae4f28ac100293407fd800a39c282f00293206ddc00a4c41ba300293007d9400a3b828a100292e06c9c05e7a97b62b0405e5068d005e4a95b62b0405e2a85b62b0405e0072e805bfa94b62b0405bd0699005bc479016ec28b5874b62b0405b9a54b62b0405b7070d405b6a93b62b0405b4072ac05b306cb805b2953b62b0405b0a43b62b0405af0a3fc1cb2016b828b206d8405ad072a405ac753962b0405ab543762b0400a3b6e4f286c10028ebb97c61b0400a3a41b33015e828a7854961b040578754961b0405760a28c282a015d41fb2015d028a306788057307bf40572072a0057207bb400a39028beb96ca0b0400a2b95e9887282c10028e00a2eae5b102c10028aa576621c40b0400a2a01d230028a7521a60b0400a29419a30028a4570621a50b0400a2895b8197b0028a107e9400a2801ef300287f07dc400a1f81fe200287d07bd400a1f01f2b0028a66f3001e31edfa98a0400a28c1b31002871063dc00a2c21ffb5a810028ae87eca6a0400a2b1ebc00a1a2a3725681002869a8db95a0400a1eee729d6810028794be002864071dc00a18dea000a1881ae70028614ae002874b9ca54a0400a1cae71d528100287073000282387ba94a0400a0841c7b002877879654a0404ffd7eb63a0400a0d01be500283306f9800a0c9d76e4e8100283006abc00a0bdeb800a0b9536e4e81013d4186c013d10c004f385db63a0404f142b013c2136d8e81013b58ac04ec06e8404eb07ad804ea079d4007fd9ea4007fd41e2400283e077a0007fc41fad001ffd75db92a0404e93ff013a2176d8a8101399d76d8a81013912dc00a0a6e7294a810028276a1002826b9c742a0400a0919f0007edcdf8007eda1ee90a81012ecdf004ba07bc804b906d8c04b884a962a0404b6373012d552a58a81001fbb839752a04007ede12594a81001fb306488007ec81ef4001e7f0788404a383a961a04007eb81c3f001faf070fc007ec01cf6001fad849521a04007eb60e548681001fa7067b8007ed41cff001fb407e9e124c8681001fb2749321a04007ec1524c8681001fae06db00079b10dd94681001fab067b4007eb81abc001fad219540a04007ea41a30001fa8549320a04007ea01e63217650a04007e981eb3001fa607e9419a4 (cond (Nat.blt j 14) 0x153f0a3d0038b90cc8ed0380ff4eb4db1590c47f0759475ec4213eb5ad1630cefc1cf113700eda74054d47ec6c81ff80a6b85c800be56233036a3b2291f41d635ea3fb14ffcfa56ac5850b52d078ccdcd9839d590eacb88c98cac7b57acccc7ec2937117f4185cec1b3b1343225342f31b15e60a4e01e2b85a743a07f2dd0a41065d41aa600cb47a82ed4fcd9cebc747a0758179cfe0025d48413fb3e55a713d3b34290e35602be3223273251f90a4e05f12f4fd41d3507ea0ad86b9d7298a810759c28f013d52b2fc2fd2262ee5285e11aa0dca748069d718ac184a753a041e2f066e4196f00c9cef0dd52ad5851f46ec0214c9413f43e60ed4e25630a2d4006b52752652552a0a63ec4303ea1240a181336d0b80b14a53755395374aa23342b42e14c94cb0e80cfcdf8a8c68419e11373b22f73311e22e85bb0dba74807f2e9da412bd6c19b45a60ea7548044f91bd4fc6d83a4fc000675213cda4dc48bc2b54cd09894a14a85251255262fc3442e90e60ef12f0f920bc88b92f0b8c01d4c9c16633211b684db73a042a932e227b27327532113152b12f58790a0a5dcc88c400281913f8c36636e22c0aa5304231909d1f928c2c54c93fc3f548c283907f2ae2f93e93793381bb1b127c17a5b913007de931fd547e81ba148ca5094346b53b1b23ec009532504189c2ee0a3d0afcb801842a000a852e0af530074e08b4bb949cafc1f7e84a921a0428ec0060604fa20d88da88a02994b0ffc03194d414794a04fd0fd2f42e10e707be449c3c402a5d5010a9752804ab828b80a1901bbe1ad52307de52b41d77322129127386f0036a1cc10a5b8be431c00d1d51f028549db4f90f937d2f02e13eb3a23391ab0f60fa0a5b4cb8cbc297f123069a028b619486176dca810194f70f737b2a30740054214053c8b8450f7277007542504cacbc51e818a73f407bc469c283e2a807dcc33350a5a48943b6152011a90698c288297a522002ccbe819a0069980513cd3b87d43610420126927d06dc0af0de8de43b5d52010b02221f247f4393f319084ee80254844117f4f646f0709042ae08bd8292107db48c002a406986a12e4ec1065e8016c4662aa27f0732e05ea004c51e4c2b82a91c8cccd460caa8afc1cbf2a59641002065d87c438c286827f00cc81a3bfeda9590428663f40030a1a89e41f64065ccbb41a39013f93fc2a030ba953804286827707d8819712eb068dc0a9dc65a072a7d96c127a068068d0a8028b4005f8694ba53f02a08a0063c3a45e73362f5064b84f1af4633c3390b052e3a900a975507ea5d5241975a64b053c05c9094bce5d698ac1073a93ad4901a87bddd028be01788cc44ddae18dcdfcbc0498dac9a4b13c4e84342a92a4063062278207b81849e4718508f84287d1e542800184ec948428e10a2f01fb8772ba9fc6b04bbfb7eea28100bd82bc2b92bd1b84c42879063f0ebc18fb00bdc28ea06898bcce9c5b41ce4067f0eb93f5eac1f78004d90b89c9388a8c03f2a541689c84e50e9b262709f56ecba4d918c0de4d850fcfb108034eb1e5063e44b92b06cd5f022f50a3a01a242f116b067e86c5299dbc19fe23d0a4ac788ba85a15c01f83893d400ab1b92680a1b003fa3a21651b0 0x4deaa76dd281078c47b51fc21ba2e9069b46a85fd08c05bb57c33e106a5dec037d4b03e53bc0670ba84280438c29261a75b9fc6510904cec03b20b30a6067fc644015084012304640a6f429320a6f94b88d11d95c9be51ad0c4fc0df402e5cd812362347e65b54744730b7272070e03b0f8024a32690ee3780a0dc29eb2e100e52c2324745705f652a0a31fe5660ee0f90f33a83fb3a50a6affb6596413753760a5884f97c03dc028c52a23047256e0ae0a1067e8eb44e024673ec0a5e48c429f50a78c29a74b34610a4ec018eb04dc293b6232d49c2b54e802e5d1c12664a50db752804ecc02e5d5c1063d1ca7f19042410a3d86817f829ba27f0658cfd0013252910652422a46c5a44f64ed539641a041ebf4e5464460726006543304327c1a03f10a6dc19600035212274695655394e64a71a02614fa4b54a25f7543c62b051d92a9c8d0e90f429370028c1d819ef3a24f406a0680a5b029b80653e23abfed76490425538d0a45e13dc296a4233fa5a316a12006fc9d3b013100e802841d019ed4f20680660a5a836dd42010a6d59c423be32d2231b65a127f001fc1c819eb4f00660640a5a0df829fba8db75a059bc1ffe4f00a4c929ffb5d4a4100db75604ccc594df85b86b85e0dc54ecd89b8dba14f9bf45ccb14fd4ce81af733d068c5c805f81e205a05611b02231ec4390a5ec3b690e016f36f56e000da54104493b7f2d681074b4297900cfd3a8292c3a70a5ccdf81ffe077f0297e0a6a54ea5ca810a3a06ac48437294e0157a42100eb9540429a500cba57047e83ad50e010a5cc032d1210ba972804dd8033707fd8dda12a5ca8101036d06e061066e92fd54c293707fb9190b84688fe435760f31761770a33ac07f1a057e549721a0404d14621a04290a6cc1b0e3ab37425691f066e0dacc893b07c1af083a606decd8860f600743210428eb6b20a5dc7c0fa8fa45f4db0256c77a6e607c57b0113c5f0cc4c06a7419b63696b65ef2e82e117f57a4316bb06fb1af029b4a8ec94a043aa0860121af0336e1a632600cb893a63660676819b34b838c0a4c0297c072acae41e2e13e3a52281ea568083ad7dc297217c2360190a68c1ae237506b8401e942d30a43b1793f01eb0a6b019473a436ded7fa6b055f12d573632fb12e0a7c84f029a733942232a0c28f22b60a5bc4ec1af05b23a2225eb7f64b057d0ca839c29a006afcdc81abe010801895066b8d843b028e20a6b1ad0296ea8db74a041d791e63e06b53660f032836737406af002ea144106af0018446848d981ab637f3e817263006ed029ed2f13fd3eb4f327316700c6435055984d8788361d0a0106f9509439c1be40a680036c3dc1e65724be33306298c882c8d940369d8c10ea4723cc881ab6063c0da8fd42b42b0035a2f13a132a3eb3a33a22f6072fc29b6076f845703310eb062903abb7f25e813624701f606ac03bcf88ee0ddc35d90a011610a8850e95802b06f46a829b900fa0c9d72819a333616b3f408aa8353f13f1603e33750a7945a41aae0a3f01b159c1a003264ea0b84250a3ecef8ba001b954bac1cf824c94297c0c600a9742048884ac5a4dc96cc01930bd5a10a5f3b5fd92c112a00d8741041aa86a10002a1d1811b33f72ff3c2065eccb81ffa0a5e468429720a6c01aa61b467f3ae6a0161))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x428e90028c280f429656c54e050e5063d53dd66647e90a8fd0b48a56c81a6c1fc4267e30a7d19d88850807d02a3a069d99e53a17fc44274601fe4952e98a81068d19c0a00a7325054cc1c376200a8b5ab9bc02a6e06d84007f0a20a007d5fc596b94d40365d4815ae069a14dc88c2aaf0a4880369d581063c13c9163f7e40da5438042a34069c138802ea5dc12a50dca81b2363a5fb0a8a1aa41db653985d974a042a6827f3a446b0a3c90f828bf001e81e41f06416a429eb66d0698c7e0fdc7ad4c87f82aaa5a852f063b13b82a31420081a2c2700a2fc28f137d37e072b01c741fb071dc007b4be4223e86665ea1673a9071d9a9b63add28100742120402dd0941001d41dc1d0b5a452d1f9201c780aa9568d4a818e74e90a8b01a3e4ba7a200d8434047d589d1c5c8821ef14fbc9b09d01ca6072e0f8da85794e900073256881a3c19e807d11c1c853e16854a018e54e70a8a87e59a52e25ee98a8184ba62a041a23072d4f819f9788e84006f43c3f40dba838050c8e8428b40a398006d06e070115f429bf661068dc7b0fac6fd4987c82a7e1f057c523063807d1990abd8cc6c08cc8c0ed12dc3aa15201531061bc1ae0d8eb75a05be81c382673701e73e70a38cfc028b042f001b56d5690b88aa94853b18915c471fa66a535081997b57c4ce8186d6325b606af8580ee07b0e818fc8e8006b06a067187e59a54d12d92e983e51f06605311e71d8f818ffb1946412383b637e0a7ac18d5982ea1060142b5743ec3674252e00a8c03068b0eb18a612994e8106b911cc00660671e363a068c41f21068cc1a350019818819533e057c5af2bc06a1eb3ee4783330a7c8d5e74281e23e96394220d99019e778dd8bf0eb01a2957108d90af42a2d0a6881a2c0a8b800650640661e1076a819e45760019018018d6b4ae913be57a0680a7c1098f9d080a3315e57e44e72c780025d490157b2a14e35fb568068cd2f07a129cbd481a96740ba74280548c029d5041081c732b93af33c695b000607c7d41a34068bbfb295241feca60905d52982c12aa3a433656801d61b71694ac893b65720600a7a0ff8efcfe02e9d4a010d97528046d98b4c9d6edee92f48ad78c85fa3b30a9a46fd8bd5a4194d068a4019509c1fe654190538529cba18d769f996c1543a62b0429fd20b90aecaf65b04a0688c1ef007bbc04d2515a95f4aa9856c3bc3d7d16d4e1b062700fec65056f0a4657b333d4b65aa224066e4032dd4c1210ecb92a2d94e814fafe6531904aa18b46e81c62ec7f65b051b429e407cad3c198029f60d9421804296ad9ec74a0429f5743c61b0402ca3069d7f98a419ac0ccecb84dc419e15360a59c29f2066a8a88ca402892c55ab106997f47e0ec91d46e11e58a3fb194241339375009721204cf54cd6f019be0a59029ef0669c9fcc98053d57027d2c19f94721b5476625337067a538c18fd0a7b8018753e2644a65be52b53c56f27c292ec998bcc7917acdd86d01aa00a8b1890cc95c0dc8ce87d17e46886981827069e000cfc400cee80101ca3003076f4008df000bc6989035f20a13b34f64b60a4c975109049d4fe55a00618894d02e82b41a263b94e334923846c0a794293a0a79885671a31ec1b62743af4b44b3007532504dfcf841a0192310ddc1b34 0x5bf52c539765798ec12e000953130654f186c1060f13d95b0cf9a541c7c06ddcf91b94da02ae00a80a35939d2a138599d52e9ca81370004898a5bd9b81afdeb8ef8af0d8cbd55a899118c01211220fe2403b65d4127d0ef6f063207998ad01ab5d74e62b05aa5899bcca95bd55a4ad55e434f53ad2f143a079c5af5afa175d0e813ba07a94988ce0af12edac11e52882a33003f83f43e83fc527a62f0798d59cacd5ddbc4bb1a9c2cca8dbcd29d2edeac1cfa082af32f84784e04a14ba2626bc33c060d55e01ca5003f03ec3f98b81e625662b257632c079b4b85bc024e60acac1e713a9079b8bb800fb0fd6e033c5a06a06a55eb6ef073f81afe073d899000f947e4e62650abd000f90f80fb27f6ef4a34b753e4a247f59bb5a8cba0cc41aab4686e6074b0ab418c19c9802903b4bad5f462be32906a6be079a835508601073d4ce41c7f078d357b25281074f82b260fed538041d3a4e053d971a041cf86b406823a470163003d03d83cc3c515396e82e306a9918c1d272a8788ed7ecab42a98896a4196627a6ea53d0ab8447a20d8543804021509813366b2078ac1de24bc073acbb51b45812bc1c7a003c43cc3b8e6e50a75ff5a65d82e253918547a2e006a8daf97e0aa82a774770731330658d1ed2bc71bf065881b640aca99c018f31316b20ac84cd76bb256810aab01d02aad54a972a04bcd59d2fd2c91cd2b18c94ee9ca8133b003b43bca5326e12bc069fd0f01d202a15c8d028d7ed689350af94d49cd9dc747306f12f064fdb8d6d11dd2ac65360aae81cb9072c81b255318ac177a6aa0aaa363b2568153ba61a04cb81b3d6ab84db53a0400e80ea26e159c8032984c10dba618051bdae8ad41a786b352b435073e49e9007122d00ca643051adaed1bd28d606e948a9581a90c9000e10e626a6ba46e26223d4670609094a123f073069d9ac8506e5a1482e252e9ca810d4b12e4aa01ce06a8d8eb94a04c8c1d26567072003802f838c99dadc623c070069cc206b57e06a916a1d63d46b23a46406085abc1851f91bc9942af10a591b4670775ef576063123064cc1cad22576f0aab9606006cd02a7d64bd57f005252666b6148ec1bc1a7242f63146a23946306081ab81d97b95d461e56e98a815395fd226249ce5ee992816eb643a72b0493ae5f2001c97a95c40365d5010d95218053fd0f8acce2b000da973041a6b0da95380509d8a451ff0d97428049aea5ed92c16e353c539642a04e997a800b30b643d43820aa81a666a147742f4a4233391888e02ae42c8d81a97895a4192643a795c5f00d97440429cac430aa8019cadcab89c577616322f720af59d01b2684da53a0400b327685db74a059d41cad2f1d8ea94a041cb2073cea12dcac1002bc2b10c52198a4ad90ec8c42abd1c18d6ed5893c828f20a490ec0322ed8ec65a041cbe73a3fb3b05fd072942aa607bc09c44b41cf16711f32ed073c01caf2ac002a02a82b50e48bc2abb0615b95600a3c02922176bb196810a4b418fc069f53bc1afd0729e1369ce810728c1b3066a6676282ed0a8b82a35356a4ec8296d0a9d87c1ad82a7723d002a829d0d88b02ab8796d94f56b898d98428ed3730a3fc00a70a90a6756d54f090fed758056d48b19f15b41a6f53e22422a4230aad845ac97ba63a058f98ed8fc880dc0cf818f84290a3f18c2a5ed86c1) (cond (Nat.blt j 18) 0x4409ea81ded3a907ccc1dee070a57b91d867773f80a1c81ba10d7894e801b20601b76323620dab98ddcc98d02a38336070a17b453305390828712734f93be77612d00ed52f14e42af8006cdea50910d3fb29424101e6780a38c1c2e0ade9dc93d4006063272d19e8c4005421305f85ef83f1952013667ad0acd82afe4266f901a7437a162f72a0adfd9c19bd8802afd08ca028be7bb0acd5bf8d81099ed5aed707ea9bf508005c6a5c62e72966f5ff0abf19b827a00a8bc1bb3530242b346fd4256ba3a94b15310acac0746ad66d8b5ca01de2314bc02ea5cc1082b326fb5ec5eb2f407c9d9b41bb15fd0abe908dae0e9d2bd4bc2b2901564a52d7b20da842805eed8a9c95081bcc2af86610abe456fa66a005410105eddee57bc1bab19cd948836e90a0142a951a042b3d0111a23dec598998d4a1899c842b760ace81bac06eac19e10a28d4a41ba20ace42b7b73a942a04fe40bac654a041ba54fc00d41af9889bf42b724f853918fe1eb9eb5eb1baccc42af00abc446ae7a10db8c297e3f63f563c62f4333367b2739542a04006edc28af7b066000b9001d509811828ad3ec6bf0082d3cd4d17f5be02b6d0ac8c031908016eb33232d00a964304032908c11b25b86235eb0aba0fc5a981f7575ba42a04fa9b9c0085e02ba60071743f30064fb00556e0045ae0035e700263f005c05bd3e16d0bd44959f58901dcbb1d8c03fb18c167548a33f32807ebd29dbb08e1c8c300fc64705de1dd02af906bc8016916d16c40acc4881d0ba5d80833d0095212059dd1a1291c819e58801fac2356723256e90b24f40abc4bc7b1fd92c1d9ec75a05d4f18ac106bbd38d4ad3b14941b3c22106cdc4b3b2bd92c13b775ca42a04016616524ab01b4b899b0bf83ed6a96fc1b360c2b7e09c8db902aea061f01eab2f900594590584553a201b0b859acbf5b804cdcd1ce0ba9ce98ac1d29073e0a953a0016416316006b2e066a2fc5bd06cd03e59c57e18e45114e472aa6bf1327337373322e97395a885dc62a051c41d2e2f607aa371908641075d02ae6471112c1bfd1d41cf507ba13949d4016116216010a9c1a0af599cbe5af1cd13ac3d99b97d56954e1fb81d3d0a746f3312f4075d18d81d7307398025d4481517640a04013e13f13c13a0652ba73132c0f32e37334e67569845357eb0d85418041a828ccb56911f46b4dfccbdca5bf0fec1e2c526074d6a16dcac14b60624f80738c013b13a13c682b275a30622b76e44e44f864800ba85704cf4262f5b35a107a91637306f06eb0fe5be8df01ea80bd3bd06a0ada401394e10ee6660602b572c0aaf94b0ca42af546f4716eda8b543a04300a8434041bb13776fc00bd2a2dd52816f5378004d04cc4d44c1b2b063a2ec6af0e96621227230a2bcae5af41b5aa04b1c9d9857a12b92b42b63356b4c901f7446a0abad8c12dd3c0af02e948601da5e62b04711bc8ffe12e9ce810a2a69cf18ac13b7004b84bcad162ab6b80680fd6fe7220e463c062b16c8dc950e986c106ebcef079b29798ac106bec012c12b1280e14caa1bfcbf01c8ac5c856d42bc1b24a54c62b04ecb67b29681feca7690401271281291244a10acdd288f2a40f66f75ec6fb2f66b162e0bd6355bc2ad (cond (Nat.blt j 19) 0x10050734f800406d4f6006060a4018194398287a00506342a0052367e000423573c0032342230020609c00650612347c3808c438578096f885ec63a041aa10e85208041e2d3b109d8028247a13e36018385a65a83ab5e937857f079894c14c528de800708b0185b0be23122e0ba0625bd19bd41a7f078b0ec108b57b18e810fed548053b9fc91bc1fe043c0aac028e93661a8d7ec63a05e9803b188816ea6e90b0bc286f0a4a0d3e00aa89698b622061f41839063cc1de14e15af07788022a0b70b922c5c2d48a5e0b8756e1ff5cddfc870a99c63f01a57ef073a51b140789ceac1fbd439116b924fb07ff8286e6b00aa842a7c0a49c3aea16010a9f1690ddc20619494273c1dbc733001835063c005da2272290b42260b6502d440a990fb5fb11a56d5cd1fbc1ce6441e243a807ee818b557d57f3a25e04bd36f0949c1876078e41ffb576778008988a02cc2d594c2d030a98cfb1fad1a16d1ccdfb81ce5401e233a707ee50d5eac036dd4811a07ee7fb4785bd5a8069a1dccee13d81ff92018331c5002c02c970af2264117317ed0c18b00738c1dfd3ea4f03e26710a9ed5fce941c770684e4cba932904fc169c1a6637e4a60a081fe402220b1224582c0884f5588dcbdfa9fd56c19ccf9df9de9d190c621077fc5f4e8c1fb543125cd1cc8183e0d7421805c95c85afc035d9101d7ec64a053c028630a3f190f28ac1079f403b28941d7eca6a05fc81ff93775a03fa0a9b81daf0a9bdc98dab5fae5281002a070c1fee3ad06088290237576a07fdd1b40307e1da95f4cb41e6c0afcd5a0fc41e2b007dc28daddad8182606094283c0a3d429290a9bd5ccdcc18e057c003287e0b10294ef1ef138418a44a54b37213ec85d943a041ef307bfc1ef5060c81fea0608c00c28d4c4011c88011e90021dc802158401debc019ea8015eb00141f4025d4c410030793fd00207842a001d81d41e41d07ad9b19ad9a19942bbb06fb1e891a1ee9a6fb6f90a391ba5a9c6142bb66f70a28c2aad56411ef4037188413690a8fc1de585da94a051d41bf53b256b068a8d891a81fe47bd001cc1d87907a170c015084816f30aec999ddf828e00aedd990edc2b6b473078b41de2001cc1c41d0791566677d0aed8fd0fa98cd9b82bac3c65680dee06cc97b47a50a58109909cdb42bad62c62b067b0ed428797e57bc43246e00ca9570469d59001e407106f0721159933f26310aea8d0aed0fa19b18f9185ecd991ded9855c0d8ccf403718981070d027a24234240aea98a428f37b746446b06891f88ea82876001c57e1989de41c2b63f070f5281ba1a9cfd9db5ed9da118c006f06c06e1e106b06a40fbd8b82ba7282bb13e566966177852263e3e619085e8047b3360070c8036a108184da93a052a82a34001a41b06f86e86f18f9dd53fdce42bae63b077ccebd1f01c2f077d01e247200ad89ba9ee90c7b27d96c16680019c6e06dc195df02ba33fd08287606f882a3d0abddeb8006406962172e3ba4e153e0c2a300da954804ec42b700a1b5edc01b73b853c7ab1b03a80adbc19f0006d81981846e01958e1dbd3e5ccd8cd8d42b266af3635e3 0x400837aa0036d90641161256828c9d81eaa0027d4c001032f50037c4882a81849d4ed8008181e1210a92743b80102703ce2715137dc0a44354a00a2d4296e426060cd7b19a01ef01d7997d57d0ecbfb2a5a4107085a421a075fb29281ba4c62b0690f186c107894021307e381dc3d81fc3e59349ad0819890bdfb91e978d0c93fc297885ba21a0428fa060d17b4037288c11018a50694346ed07aa250e98ac1d7ec94a04183c3bd001e43501c822c70f43fb63d5be0a5cc28f65e56b56b6061d01e340649cdc0018d0a78001520b1a0011c8400dc84009c84006d0ee26010923f143bddc028347b13f36a1061a01e780685b65b85f93a80e85af6a0079c95815852cdec00149846e80141bc1de400423f078e800c1b018ea)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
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
        exists_eq_left, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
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
