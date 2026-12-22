import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,true)],[(308,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1edca659040372994194a653a07b7194e41007987907b47a86c82d06e87c85e47cc7a06d83d42f45e85ec5f36e7a9ac11621350aa0a907965a1714803fa99413cc0b84003f99541070741d950a0117dfe5421905edc9e54b041fee1f29ac10fdb828041e7b7298641b8c942a06e32a5281942a61b0401e01b71e41bb1a81e50a71e61ac16c0ae16e12d12e16f12c13716906ab8c954a041c81cc1db6faa6281076078063542a84883ec3f801e11e21b41bd17c1a61a21a916916b12912a12b12c12d16e1340f816516ffe65439042bc4182c45006fc7806d06c86ec6e06d82885e869068069c59c4901e41e01a08245805a05a449c4a04a44a84ac5b04c82ac38c71baa550e410f516216c0ad0e10b85428042b83883f6e1e017b6e3996c10a4006d86bc6b46886e86cc6ac5e46c41f45f85886f03faa62010fe073072062edca86904032a600113800dc96507b7190e41edc9769044f44f83f43f83f049c2802e1c5836a60a010da9848053283b040665c18baa5d0e41b8c974a0401ab1371771b017317416813a0f70b875480402e1d1010a0875963b05d427531a0612594e810eb006945b85a85886a84c44d03c44e6e1f192c16c1cc4af9950c2410e80b95428042dbb6e54e410b700b8724060a54c681217430a042e084201005dc5945906840372a441a97e65b0448c36a5d201b8ca97a06df255281742961b04906d34016c17517216e16117013d17a12117b4803f729011210bd0624935151220e0edb96090418c1ec1802df72b996c10b200a954206df295281b8ca54a042b02dd0c6010fdb848042e10c60175a960a061d258ec1edb8769041982e1d42010ba8748043faa1201a87e65b04016816912913b16416116a13d1302c4b03c03c42b5200ba8620402a1d841edba769042e9d52010ee0ac0ad0ae0af0b020934a0a4da7e65b04a0fda74804487a954a041f41ec1e9d2a58e810000000fc113e13f13313113a0ff1231260e60e70e80a60a70a80a90aa0a30ba8548043f6a6201176a3996c10fda878041e840e50ad3c2f81f09721ea59681072004e04e44b44ac4d03c44803803cc3f43f04bc3e438438838c1f43f6ea20106c00654350438c3901f81fc2802842882a83f72e201642e00399514107500754220421d50a01008542206e1f196c10ba8428042e1d0a01736a550e410095433041b8e0650a96428061ea5928154a963a0612a58e81e642109042ea1ca010fba87804e728431a06ebf716810b7210807b7150e41b7c542a0400f20a70f40e70fb0f60e40e00b80b75428043f72de01b7ca95a042942982a419002ea588100ba95405eedca969042e950a01429631a043f729601a54c63b07b18c4241003cc3d090a95428061e550a81ba9c65b04f0b87218042ea5ca01729531a0400ec0a70ed0740b00a50b1eda976904025950010a96548041e7b6ea5a410874318042ea5d2010ba954805d2594e81009743307b6a54e41da9e65b07994c4241eda9439050a54c6810ba94280400ba0bc0a40bd07d0b10af0b80be0a10640650661051872019c1a106018c92837c1adcedba86904c002f02e82881ec1fc2bc2b42d82ec2c418818c190dedb963907b6e5da410b97548040261d5c1854963b04945cba8c65b042a150a015d0454987e65b057dbae98b0570fdba480400a40a20ab5c2c42c01dc1d0299867b6e586410fdcba8043fb692010feda78043fb6a20100edba504036e908100dba7204036ea081cba8769042a1d52012e61f196c1ba7c65b06eb1952810fdc9880429d50a01e6542190550a586c1dc9e65b06eb255281001bc1b41d8000027c1077681e8189e07000fdcb4043f6e6201edb965904026194c1db9ec6b07b1950e410a86548061e5952810a87428043ea1d201427651a06a3f71a81edc6519040181a4026190c100600000bf0400c841c1005062732e590e4100824010c8401006241d90c601004201d50c6010000003bc100000cf04010c85c100000037c1000002f0401d951810075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x10e60aad8ec65a041d43fb61e011ebedbfc6b07b7f1968154db63a043b550a0100e84aba16a592810780a100a9c49ea5b70ec1edfcbaa043b6a620100e8402ea1c812a600ba855076bf99681a54b63b0436950a0100288a8bb6bf26c10eda87804037837033f3b037c3b8372654ec3b04a8c7dc7fec31090403fb1941db8ec6b0403b190814990b0c6c148037f3a13753783a33383ac3b13a736f37133327e2a31f10a624a00fedb5046ff727f9ac127d06f18ce07ccbd8cecbe8cf07cae371968132bb8dc95a047e02c437260a01ec954390488803783713a236436e37f36a3663aa26c3a536232c27727c27806a07f00eb652047a403fad94165e964a0403fa59412a80075424049c6e5950e41db8fe6b042e036e1ca012b1879642a04180019084c12790db952804036e5501cb96219041d4842010db5428059328406f965c032ea1015ed5318ec1b54ca3b043fb2de01ec6321904a885879632a042c09e82c42cfb28c4241278952a31b04033437232c336879432a076ebfa6c10dba878072ea50e4126487a942a042bc9d8032c367361324cb8543904ad836e14a0100b96350614a4c6c1cb931090403262b31a92b200cb855044afb2d50e4100ca8d8cce0cb4cccc8c8972e550e4123000987550403b219417c1906a4032a6081c9854390403b2a141ca9543904aa41e2a36e56810761036a58a01221dafec9a047fc03262f800ecb65043f6a7fb1a81ba9ec6b0403ea55010feba58043e950a01cba54390403311f232d2fe2f02f42f73300f571b0e60b70b00a9842804c00985410661950e41cb6543904ae719508641dbfec6a047e036150a0123887db65a04036195010fd87280763fb1a8100bd8bb0bd0c94c8cc90bfcba03a4f0feb988044d8d00ec965061ffb1a81b9fec6a06e5fb1ac10fec978043fb262010fb97480725d086410f8742804aa661f152c1b96ec5b043cc02ba2f827e2bf2ed2e72bb2f21b92f62ec12a0bc00fecb4043fb2d20107c0750bb0fecb2804032e1d411290bacb87619046943b03b6e1f152c122a0bb7401d8c4010f12a026b0feba880403b6e9c15c3bb2e594e410fb0af2241370f90f10f70f31c4843ff6e7f9ac108734e3c3d104801f6ebf9ac1eca6539042e995201006a4aac7f870dba988076ffb2a811f9ca9e54b07b2a58e410da9428047ac02e02b6cba9769072ea58e410a974280439b2e5d0e410dc97280436e5ca01c97e54b076ffb268100ac89c0a90ab8a802dadd314ec1187203a49c74e53b04a2cc34e3d0511553009e4abca84aac9b49f47841c2dd318ec10765308042cc1bc29499436dd0a01dbfec7a076dff9ac10e20a1fe53109071d398ec10dc742806e31d0a8100dc7650771f94ec10db821804036e0901edc650904021c8481317650a0485d94281b2c731a0436c8420100a889a49949dc8e48f41a01943fae120100b874506e1fb1ac10087422048bc1f88c41bc6a43718ca010715cc994c681008849ec9848f48c88f81844b403b19481169087541804598021d50810054211047e036e15201cb8521905d00875260436e10a0100db84404021d08010db4318041c2d3194e8117a1aeb85c63b050a14c681009b08f47c89984b48bc8c904428520fe1f40fa1f73c194edcafe6b041d024c4e87b04e0023b2641f022926922c22d2211f21f51f31b01f61f81a24c7285c990063103045d1a00651070403194d410053101040194c101009887a86ac02e5d101edb9439045f8023f26022023223b2232611e71f82282241e91ec1ed0736c7a87bc5dc69c6a192cc1bb1291b71781741a371d785b0180187b194c241062063064065066067008c08e47f88988f88888848fc7943c43b72e1086411e61e7ecb8769043fb2ea01071cb876390403fb198107906b06c1701e8b8c654a041b0021d09813d0060182e508201086c43fc6b45b85a85e4d008c06f07f08d47f47e478469c6c47961d6586c11e6427510a045008b46e47d87a86f86f05e44ed0a594681fe6310907b1944241c65e31b0403994dc10053103040394c481008a48947a86c47b47887c87b81a9d71edb9e54b042e50c6011b400ec65707b150864116d16ea94c53b06a5318ec1ec5310907f18c424107653180509d8c681fe65309042e5d0a01421530b06a5f152c108721080436a5ca01729631a0400ba1ee0dca988051) (cond (Nat.blt j 3) 0x43fb2e2014c05304f653c52352452a4fc4f44fa4e336f2310054327041d94ca014281ba42f472075452cd25d806b0b746a0f44e70e20e30e446d360748cfb6d90e4116fa9b642a052b852770da9218047a88650c281014a53bd4d53f53f14a93d52f14c108cda06d50a91b41c0c4ae3524c1989dc2c87d10a42a07a09d044e24e1da9ec6b043e803b6a101067013c93e13e53b14c8fd13a86c81d41d81dc1e11f48a9080233a43e064166065066013ad4c53bd49d3c46c4cdd406487dba5a04defb718c2411ffbac642a055258c2815886950281014813fd3a54992c93954ad3c93ed3ad484fe46ad08118c19802a1c8814a300da87504036ea1811a700ba967058cba6439040299088106100ba9750402a5c881cba960904990032ea44100ca967041f503cfd150e582c134c94361c86010e87218061f72568187ec65a07b7250e41bac942a0436e8860100a9212048690c28153fb18c241219630a0404e74b34b94ba4ad4f33b54e34ab0c9542804032595c117151559743c1e93bf0dcba7804f9472f83fcdc631090448e1f7196810ed87280403ae4734ac2271bb6e98e411004aa4714ad00ca6330655298ec187ba95a04ffc36e9ca010dba42805ca90c681ba4c63b0404a847c4b04a04bd4b84a93a44e24b64a246947a4b246c829651a040190c9c146c427829631a04fac9911cc3c44fc01d90881007542604021d48010a985280509bfb6e5a412e900764240401d8c8014344680da872804ec42a1cca0146500ba984061e594e816c0194c8c14202f6a8dcb5a044e84e0a32f22a56d8ec10dcb82804efa0ad4c681954c63b076d798ec1a8dc95a049f43f8008dec04310f31292ef012911850c0cc8fa54c6582c1db9e65b042e54ca01010fd0b12811b51dd1ed1e91a0de802590881cb96509046dd0b6a5b716c11ff1f05436e50a01edc530905eb94c53b060a50c681010c91811ad1e11bd0d50911c90f429d0c6010a86428045c0d94019508c1427fc65439071950c241c65310904f9108ea3fb1a81da8ec6b04bcea36d968113a1c2fc3b69ca01442a44ca9f6552812ef0fed98807657b0ec1010d90f50dd1a91851911bd1c10bcfd8cc518ced836e60a012a10eb009653604ac04a72d50c24107a6c584ce8ce6d530c6c12c3b44a8de4dea0a5506810e92a033aca6543904fd9087ba65a0419868f2ea54e410dcba8805da8b652a04fd42a1c86010a82108072e1d0e412e0010a10a50850d8fa10f01bca903f6d4b0c6c10db5208043a00328c4c13a52710bb32c32bcb9520904025948810ea87db95a0594b0c6c118361d0a0106e1c380259d33e7c02fa3f21730ea17a32e00ffd094fcd0c90b0fecfdcef8fc50dcff8be450be0b306527a18c94c9c2d82dc3cc2fc9a84b0e90b0e20e361a0bc37e3660f60b927b0e00b4081c45c85e403bd4313ee37d4ccec5c85d038ee32a56810e300fb10901fc518700fed084fbd0b90a0fdcfccee8fb50ccfe8fad08c2bc1849d8036e15413203220b10b20ee0ba26512737f182f42f93542dcde4d843c43e02d003b18d413330600612c4a480ec37d07907cfec9639041ba54b0c6c1064d8ec95a0403b43f44233ed32f6dc2fb2fd7403b718c1a8dc65a04662a1ed96c137600ba85306ea150e410700e4120fcb543905b0657003fe3ed3e03e64263fb4213ea3ad3fc2e82f42f60730a50a60db871804ec4c9d35150e50a100dba95076ebb1ac132854ba63a049879631a072e58c241b96ca3b050858c2c10a30b30f6493edbfcab07fb728e41fca96390489403e13fa3f53b22bc3f03ba2e80bab96310907298c4241631a30b04d88032a59412392200b2edca309041f803ec3bb3b63f42b63ae3b83e23ac37b3b407b2e22e40610730a42f6edb543904036dd54100db87004af8b8c2c44b028c290b9c2942f44ccbe803aea10133bcb63109043ae15201 (cond (Nat.blt j 4) 0x59a06d9c4a636832a5ed96c13b51381395f32f21b61b71b81f81bc0fa8728045a1922e074217fbb71952411f91fa5fc1fc987dc6b048887f5032e57d00985430423b43b21f24ec108b089406636255a042a5770ec1654c31b043a8063263162466a63c62d62a66062263f2ea2271610a87208046cd7a825d50a0153647b1e5b97c65b04e00db98404798eb0b95ca50c681535b94c63b07b2e50e41daecb8a047c29f719681a7db95a0403718d411312fe0be729541a06e530c6c1541630b05ca504281013f18898858817d18d58e98b98b17e9784ae87dc02a1c90117c5e952746c17d17e17f4e25a05a44eb47c1af1aa385e07dd2dc4ed2c92cc6cc05ed5f25f65fe62862662d6386376336395ff62c62a5fc5bf5f01a01791a11b50a717b446fc019508410b81f23c032594c100cb65306e71952815e30a51f01b45265e40a40fa8428055ed2f15e939aa372de8122932a1ff9ac157a0bf3e0b7c654a045f9cc6582c13f837e0875328045fdd4e582c100b9822050c07aa0adcc68116ddb7e63b04fec05ef5ed5fe6245ff62962a0aa1b00054213045ad508cf10d96dc55b8017b57856f13a57ed89d7a98a17f57956b98997bd6fd7e57f07881d8be46905a8dd509c95b647d5605b70a843180558aa1f6dac1a87dc6b041d509c3b3b6d94641edb6509076dbb16c146c569066437650a04ff8a1b31a01a2305803ac6f805b95ff5f34e15a65fa5f15f55ed5e26205bd5f400da984046e49f93cc5ed15a817d3e41b117eedc5219045fad9314ec117e06117f1780ea8218046e2a1fb1ac1a8db97a04186e5f14ac1b9c642a04025c84810db92180405ba5a95ae5f45e85b85b75e257b5ef5bc5ac5e65e97c1801d46bc5ec1f89d13a45c418c4dc1904f81941854b5e3623f40bb3b0cb53109072d944241a74b53b04369d0a010ea742805016decb9659055e002a594c13693b31a016d14fc002ea5cc152900ea974045b6a5bb16c12405af5e45be5705a75e84ab0e3a64b53b0436990a0112a00cb97504ca8ca6a5ed4ec1829731a048a8b742a04832d0abfec5329049da6ec5b0488005a657a5b45b25b55675bf57e4a217b13d0621234fc3233e3ecb97690549ce945c84fc3fc032e51410da821806a2d90a810a400cb64106a5f6dac1fec6439047e369fb1ac1015f55b15c56dd6ad5e96b54f96c96955bd5ed6b16d91e5817200cb657072d5086412350ffa87b54b053b5e00ba871044e8021908810da842806a2d9528100da98005489f0f22e33bdecb653907f2d94e41edb65390402d94d417cdc4188036e59411bc3ae3b014bc0bb8bb4365d0a01a97dc6b0765fb1ac11e61371e5015815d15f14f836590a0147a3ad729651a06d970c6c1edc3109047b46fb65bb0ec1131015994e95fd4f968158d5d56855d95ed5915b94e149d0127291d52e01e83a03843a48803f429d90a010e238180b84b801e94b8b882a5cca0107a4b747052e0ba40b8b2e9d0e414b94304f84fc2300fa742804cdcea8036ea0012baa7fdc6a0515260672e04f00cdf8e80e886b0de436d8ca011af015993fcc34e1ae014f55c94d55ad4c55dd4e94bd4ed5953f91b12bc1c42fc2e03807dc3d02e802ea5dc10a70dba748041c82c13b83f6e9e013770b97328072ea596414cad01b41a41c01a93e81b81ac2b87c520f9549642a0552990a814ef4ff4a9009743104029d0cc14aa2210ac0f82ad15b21391284dd0dcb2d94c241fc653090436d952011a103fb194e4100ec65304c2390159d4855894f14ad4d53fd3b8390025508411e643b4f24c7a12f03b695201cb9530904da0da8db1ca94c681175362a5db63a045e005354e84fb5615285211e143647907c612e99687801cbb2ea5a410bd42e151b90d0c1f3b87c95b0402a50901 0x592b64636be4363af203a8eb9ae1adcab0abc3f06fd9a0553266c0ed1e642f4751ac2700af46aedba659042e98ca012796276a4105fc6a45336a65c31b04cc14d0ddcaf06b006f172c5ed6ff6fd6e572672b6ee7206b272a54ac90fdae9990aa042ab0f83ab0e63aa6b46b31bb0ab2776254666a2eda8769045f09b45b01851b8787f2994e411a132d1a32b901bb9b89c9dabdc8dca1badb81bb17a922af0a83a826b67066f6b253852b6b76616641402994d41ea6530904193a98c424152956c52b57452d63701af9b89c91b9dbfdc8dba9ba1799aac99d9b149dab8e2ab6b363d66026527227c26b5336b00a41b463f2a166743f3a4210f41c0552a5284e6953a60b06a71952810b95318054ac9ed2e148c07206e36fb6ff6e66be6ba5e26b86a76f406926106a0a006b43b28a9d0e41b24c6982c126266752297a654a058c0329952016a76ac63663926b27563a26452c6a96641ad63827a6606305256294b84fa5274b44eea95e63b076e798ec1dbea97a05cae4c6814680dcb728043a406be6bf6f267e6b76ec5b90771bd52a0b01be50f5710c8f949da8c9bd5c89c549996a462a537258a52baa5f196c152001abdbd56ddaf5af1b9dae1bd1ba9ad59f120ae5e35280754303750b0374082c50ecc0af2ad6a22ae2f301ac9af1aedb99ab9bd16d9b919edad1ab1ba4dd02bcdcc9c49d0c56e442b578949dd235781d1f42f0b1069093f87d4ab0ab4bc88a9a858801842b93f10e806ab6e96b36e8edca3190403728d4117000c6313045b9ca65a0772bb1ac1edca639059e9a0a74f543301ab1b85baca919528c6c1b97ca6b042b50c006a36e96af6b06bb6be6a95ab6a122c22d1801d484815b60683682653a75bc0c28c9a0da8d9dd2223ad3764f2dca31090406ac6a06e65a86ae6ad66d6e16a66ba5b44f906636622922a22b22c62d4f6672631219cd4a48f0372e1e011fa27e019f9b91aadab1ae5a916999adafc6a86ad6c8190d917d479c7f833a35261f92aa52b27d4f4fea65390406b66aa6a967c6e26a06b86bd6696a25a43621e55b04f5619bc7d54b57cd6c96b41888b96f2a1f196c10c87218053988f588d4e884f023aea65439054e13fe1f29968132a4750feca880539fb2a50e41a9c642a046982ea48601015eda85a819cdae59ddaad981abdab99e4ce46f169d3b0f6661ec5240e35ea4bf64fd18c0025909011f90096320042ea4ca0123363f2360e254626f1ec3ededba6090402a58c414f41e1dbae65b046956ec1c150e982c117d01ab19c5a9da98cb886594281eda6509069950c2412c037299811782b9b94ca3b04056d6736726656ab6a663266966b6ac6a166f6a032b1af1ae5bc4b15794be2cf998dcaa46c49c42e990a01263654ca3b04da002990cc126087dca6a07b7290e412b2421a30b059528c2c1b9ca42a04865502810ae0199d8eda859a59a19bda899d59859f18fd8a0c855d848c4ac1a92d15bd888dd8f0ef27853423c1275ff62e22936d3b3eb9fc6b0441a33791682b6a7b642a057d4369c86010e7019ad8d59959919c98f57f802e9d54136c0ea5428045845897e48952b888d8a0dc142b2e9c8641196a003aa5501338ea9fc6b069fae56810fea7280405fc22f5a847c162a9db65a057a8aa8062862d63a63b66163953566962b5fa66e673674665633))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10608dff5ebdfadfb018280a853c0aa00b95440425e53a17607a97b60018277f87ea7be06095fedeb5ba1fa5fb4e0691e107d607cd5098c6c142e30032e5cc123f1be00ca977042a5d52010d975480425d4ca0100a97630451bca75c63b06dd718ec16b96b8538078a9b754a0407e97b37fa42d7275fa27524eac07be7f57e87bd7ef7f07b27a16bc7fb7e1390b10880361d8c107953f1b51b694ba63a04ba9c917dccacfd9dd07ad4cc02a1d8c11ffa94b63b054d4476c23f2e30da754805d6a58e8101de9ee90a7b5ff1ac175db63a043b5d520101fa9f85f8dec5f91fbdec81f5ecdfc1f95e9dac41bd0452a5de1ddd20715234e572677e5280da654805c9cc0063105043614cc5657d7b190864143b4f31d3b09ad0dd0a4942b01f85fa9f81ebddc9ab57e48b50cb97639054b8a857acfa1352501eedeadf91fa5eb1eb5ef9dc1ef5eddefde85aad3f5de1c89c801a4a2d28ddc9dc402e61101009842305252d4dc917bc991ddc69402a58cc11ee27d2fc2360fec6480548149ce808d898c9910c108b69bb0ec142301ed5edde9dee5ef9dedee1f88db57c55f92e5db1dac194f90227a6ef2255eb52901ed1e91e95f8df89ef5ef1da5ea5a91e99ec1de9eddf84f8e61d8c2414f57706fa00943200436e4ca0147900db982041806dc290ef036dd52014f81ff2e5da411f7520cb752190445bc6303edcb97539048c02a5d4a017c8c93e007b767a4fb2304f92312323f73683f601ec9eb1edddede95dbdcf93add99bb836e5d2014fc742931b05ba16f5d94f9d6d06f48acc949ac36a552013ea2a172a01e94185ce9dddea1ec886ac3b62c944a1c6516dd01a0268421760b065d084241b9fc64a072e5d82414b401dd9dd5e91dc5e8d7859f059c81682e14f42a016a16b01b77f77177577477b7a37ad7a276d7707347a166f00b984605a976e3992c100db872048c64210904eb001d084c1156ed9d91f59d00319514136d2ba4662796b61646b23640a9431805ab8df43d0d85386ea7192c101dfd27767787687a477977277a73c72b7a566667ddb9e64b05cb1caf2e7992c1cb94219052d59508424123b00954230568dcb92e05b10848d88f08cc8a1299cbd6b4ca403194cc137c47e0a95318045e92e3fb14c2416f2a9b654a076a7b16c14b900477476e3fd00673c006421504011ce8fdc00dce5d8f2d90864101ce5dcd8d5cb5d95d9dbe9cd9cddda0ad87d4bc0fcc3cd2b8afd8b99b42e9d0a0107c2f922206b6fb12d2f26fa3f113f152ae1e99528136f4a86aa22a5a374a653a0569089f2e7952c101db9ca1cc9d8dcd9d91dbcbac19cbb81e0fb8c57427157211e0c8d5cca6530905c0e7018b9bcddb1cc1c99db5d89ca1ca9d84ba4194bb01d8fb0a572a54210905b26e0eb4a67838b94c84241c5321090492eb0e3edca5090772b94ec1321a50b0590e942c1b9ca32a048bc5c007297357636fd73862572b7216fb6ff6ea73d7260e347e582e81b4ba8b81c2e31303e30fe3e22a640f56322a3003299541a64c53b0729508241ca5310907b14c864100ec655076ebb16c1db7ec6b061ee952814a967374ba53a0406f27375fa6fb72d72e6ef2b544ae18b4d8c1bd5891f83d0ae82b40314c8c1067edc32090406fb6ef7307356f873672b72a2b238ad5f2bc2780764208051a002994cc16e266c2fb254d99c02a050adedca53904cfae7295281542a30b0405f16ed6f27237216e973072a72472f6f56b66e7272 0x11355ad513d13d95e16b0ab832b02b1061d16c865752b4061a025eb5274e34e04bd3b70018e4062c818e62ad5a95a8708b8ac509df4ef4eb4ad4bb005e418780638418a9063c418ec0639818b117f062d432ae061b925b15620a507464291f85bc15c13b53c418204f25b04f40695765e95a6005e018b7062c818b0063c018e5063ac5f818b47bd4b8077456c1091495681ffcab7f2e50e415b400b954104c57a4ef4f15735a709a0018e3063a018e2175063b45ec18b1062ec5e018740629c18e138b5794ee4f057220753cb62c31b0617719281060e11f538489d291097fb6e9a410df82a1ed8ac162b4a4015e94c055260018af062d418bd061fc18a7062ec186efedc6390403fb71416f85ba364530412d418324bb4b922147e3ff4e35217ac57752d00cba85054880062c4187a061a818a3cb63209041b93e53e13ed3e80062f018be062cc18a9062a05bc18a5062c418b70628c18e1062d818a1169061a1e8c18af061e5eb92a418626f416112212357b27c474068875962b05683299086415f3061a91a4186c13946752e13707200fcb650403f2994133c5625765742d5b5fb15f14fc9f86060a96d568c4553c948d3857e13e54a58c6814ee0e75fb570da9fc6b05e840062b018721620618d1feb9439054915dc0062a0183f061e018ac5b757b85ba64a041822854dc3b052d03b614a01069060a819436a14a014ad46f47d0018b3061e81877161061ec18a3061d818a8061cc186b6e643b06612d12b522061816c835d50a01655c803661cc13e55ac4c0361c90100ed984043608420143172b10036614415a507257056c5b10614f8444d7eb95a040061cc186f1390618c18a0061adaf84953e818385a55a74f6b94ec3b050ef63ae568106e5680018a3061b0187a062a0187d0e11280e20fd5bc0818372756726fb3ab0ba00186e061a41879062881875060fc18a7061ac186a061f049cd894a4032e55412f20fb0bf0e00085423041ec49c39839d4fc03661c410a42c4955e81826f654219041fc8f72e7996c1cb9f65b052a52cc2d52a83b179dbd43b435d4ca0146819a98ed00361c8813f523bedfcb8a043fb5ca0136123ad7ec65a04ea00060fc1862060f4187b061c01832061ac1822061b5cf4183e0d8754805bb829d4ca017f60b20f90b3529879532a054908d4287718c8241ec6320907f18c8241235574b9ec65a051c95c96bfaff196813e37320e02054a87e8d8eb54a076bb262810d8431804b81da00061bc183f0f77f600fc96505fafb7f262814b34a31d18c8180061a5fcc036a58c133800d9861052c9efd183b63f1ac147f0a85328043b61520185db63a040061801827060b1fb0183a060941865060a4183b5790b3159ac2f8021d09014f4008754405fc888188d0a5489dc94e5f376edc6319040060f01829060a03bc182f060d41861060cc18367f97237e8060855d5a6744bd72f1fa0065420054d45e61f72d6815383fb5950e41987d65b04f7e63f01f84230b44fc3f676b0d954280402a5950120f95fa0f8c031950c1421531438470fec5439052915d0fa76dbb0ec13a81e700ed95505da9ad3553b0ec163d3f40bda8d542a05eac07fc0608818267fb7f47f87f6060d0182a7f27f77ec7bb060a5bd818280b40750764ee872931b05c84fe53c87ba1f6e168166552752b00edb65047a8d90e9c7ac03b7184167b5760a31ec1f30641f51ee1ed6382f442006b47b3661f456b1f65721e83eb4270018217f77f6060b82f5fcc182f7ff060a9fa5ed9fbdfc9bf53bd988290dd9ddde85dd9eec2b57bd8f97ba1ca586c17790637bbfe64219042a07a6a5f192c100b854405ea0e851dd1f558002a5910173c2ee47f7624e73ad6f33e8a8b542a040) (cond (Nat.blt j 8) 0x10dc954804cf94cc6674060fc19a7065dc7d9fcdec418600619cc9cb064f42065c4193a28c014f53e802a10881da8e64b040067f819e10679419a5066f819f20638019f9066d81965062c018ac0e50f0061e568d5955c43d9352f00dba7004197211ce12a95b5cc818bc7ee6af0f2ba8c63b046b036a0c6010019ba067b819b2067d418bc06684cd8187556d061d1ecd5841829066981961065a42ea14a0111bf43b9fa9ec1cb81823060f48060f819340b8532804193085a963a040065f419ba062e019ec3effec953904e0e855149e902ea54a01542a61b06a5718ec1061fdff0187c0019a8066c419f10679419b4067b019a9066d419ad065e019e7062cc19380628d5d8197b53e67d006321505ea4197c17b6b0064ec187900532110559d5a0192ff653109041a15a0193c87b953a069ee55281328647881f41829060c4f9c5f4183000a854406a2e552816ff7bb2dccb63b25281fec61090650b186c1532c61b04032984c1952c61b054ca986c13653294e81dbaec9b04186b06491fadef40066d819a47fd06593b25486410a8c94e63b0437250a011dbe72a3996c1eca61090427f67f5000372a54140372a1e01061dc0061e5bc99a402ea54c187a952a040066a01977064ec19aa061d819af065b1394183d52d4fb7e306191d8dfc829cc00c985104193700ec953041ec1f003aa55c1075ea531090613294e81060e5ee4406282eb72628143b6e307a77fc84e63b040a84c63b04a2efca9e65b040065a4186b065f4196c064c0196100b84220418dcddf981838009543504194198192c06b73906cdbe954a04036e910100fe9550418f36f6061d6a1394ec184a953a0773faa281ea9f65b040065e8192606598193f065fc19670658c193712606399fcc192b064a4192c064b959c19317f4771774001965065e4196c064f8193606598193a065f8196e0658819720649419614e57ad064a0182712536a063ec1b137733018684eb064b4361cc6010d8732804c007310304c9d9468112b871960b0612d94e817ee1c372612010619d7a50ae1c681fe65109050dbe654a05c9dc980064e8192f064d41937065b8192a063e81967064d818e50612818f62c3e864ed14186306b0dcb848040361d10184b953a044840064bc1931064ac1927065a81926064d81963065bc1932063d819330f677994c8241062f3d94c824162d7f6005321505d86146582c1062f40150c801063b54ca586c10639818b0062d12c1de03985a57a197ae704fd0ae14681c97e65b05fdc372d0a0131fd1fe14b9fb03725d201dc9f65b0613254e81b4c953a05bd36fa61281dbe974a0610a586c1e97f65b0437210a01dcfe98a040064bc192206388193126400b754405efedf2152812fb27d96c1dc8e65b04b0dc8728076ffb2281c87e65b040063cc18fa063ec1933063d818ba0649c18f7064b818eb0ba062c11e82d42dd0d82918b8187a7a75f3061f818bd06294fe92ac2d02dd4ca017a74fa06385f91f808060892a15ed6c402e1c88100b985105dcf6df996c1dbec98a048dd2a418b112a0fdb72805ec998b25798ec16fd00192b063f418ef062c818ff0638c18eb064801926061c9ef418b5062e818b7061f5ed11f099c0372e0812ff4d8fdda92921ee55281062b10ad885e9c1f11ad1ec18356fa954e63b048b91f363fa568182b931a040372d5815abfe931090437150a015abc54e93b075fb2d681d8fec5a07fb2e5a410018f3063c018e50629418be1ac0638818e10638018fe063a018f96321730ba0a55be211941865062a85f1afae761d28172c061a04c83c61e50c6815ac062ac3c85db723f9ac16300fd8718051c00372e00100fdb84040063c869418bb062f818af063b018f7062e418ba0740f7177138658ac4e56c41c172b163d2025a72b33fa0018bd063ac18b6062b818b2063d81cc3d8ac18f01f56d8acc2061857b94a818225a16fe5a23f9005f418e7062dc18bd062f018f01a3062e418f5062b418ea2b30650670720f52af63b7e24bd7281751361375af2b007c596d53d92a53e15e96b96b03060902e8fe0361c820146a4a52b73b82b953f2ba2b80018ba0639418ee1a117b062dc18b5062ac18f3063a018b35b3173134 (cond (Nat.blt j 9) 0x49ac1909c8182173d26373e00ec01b2806bac1ae23b306bb01aef06c8c1afd06b801af80648429c36e50201009640205a981e4ab499df981e0495ea41a3c372e584241ecb961907f2e58641b96c31b04018840c100631010418b9006410105e90c718c2812fa0689c1d504201067a9e8ded5bfdb95eddeda1524c6c155fd1bbffb2586416e55bf001afa06bb01abd06ad01ae106ba81ae806bbc1af53a806af81aee06ae818f307906d0f9068c01b1df53992d41c4a85ee86f01a7d063901a7b7a01c1b81bde89706994193a00eb6500418a50699b2e7f9ac100ecb5205ecdef41cd0cc1dc1d58b030e06b273b06673c066f76bf2d681001ae54e0069cd6d97066f0037c06bd01ae606aec1ab706ba41aef3a206ae01ae4063b41cc19c3cc1a77069d69f72568106577677906a1b5062f59cd2b89e88d1eccf6f410b6f5009631705bd5dddeacb241a6709fa9b95b8daf16d8006bb01ae606b8c1ab137d37f06ad41abf06aa52b1ea3b2e58e41854ba3b047f802e990c1642a31b04032e9901cba310904006b941abf06b801abafcb9639048949b1ae9df9af1f84006abc1abe066a81ab84b326f6fd2346ed063c97a4032a54c100ca653047e8006ab01aa506aa41ae5069f49b1e941a30067b9dc5ef419f12236f96fa001ae406ad81aab06a9c1ab406ac81ab806ae81abf069f81aa637206aa01ab9069f01aa4062f418d67675c38c1a6776a06995b1a6062b80372550100dc650048c80372618166147c2687a1556769068b019ea061b437215201068b5df1e98ff116f51fc1e2381a3e00ba8700419b587a432a057f21ee90a811fe9908641697c6ea718ec1fcba969050aa4c68119dcdbc9536e4e81001aac06ac81a3e069df2e7e9ac1edbfa6b07b7f2d6816ec6ed001aa7069cc1f19b9bdea1ee52c16f76fadaecb5a040069b01a6e06a801ab006a881aa506aaccec1a7e069c0cf81a74069a01a6a06a90032e54c173200dcb91042b41a3173473646976e00c96330419f8060e5da4fa419fa7737a500cb6330403190d410db9848045b01839061d037254e0116127c67cd8ed65a041c3b58c4241ecb9609072e7a9ac1ecb621905698487ba64a056e1a801a018746e3065e46ed5918f80069a41a29069f41a62330069941a68068e41a70069dc1a7606a881a66068f88a5d887fd7a419f4067a41a2c062c81a2e6b7067b7a9908641123067f84909d1cb401cc84410074211048a82c048c365d06010d87418040261d1c1068ac192e13e62170029d91012ba98c824100a654504032e984100cba6606e9f29ac13a862f3b2b8ca65a05afae3299281062dc19e2067dc7c83844a4dd257298e8107100be8bf41a29068b81a72069881a6d320068d81934068c81a2a067e418fb0098735060c6582c1067e819ff067f019b76fc1fb4e74dcc019bb5b7061fc6c42804947e418eb3819f2062c0193c066f418b3063a9af1b8818277a5065a578c3fb256015e46e3061e418b36f4061b1687ba94a059f003f6d5010fd54280553724e81ec9310904600dba5507b6ea4e4187ba52a054aa4c6810003f6e901064b4192a17c00bb8bc41a31067fc1a26068a819fa0698c1a270688c19ea067ec1a33068f87b018be066a9bbf298c8241063d018f0129722066b402150981db9ed6b07b58c8241070067ac7a85f819b12322744b6edb621905694186d0639c19ac1300db721804181b067814fd5d94066a9cd418a063006289fb1308182e6af7725b206284192667d175001a3c067cc1a2a063f819e3068c41a37067f01a307776e817b07f20de21ed4ca8187b542a056b9b884d96a763b2d68113713b583064c19f53e8372e9601019f07dafec5a0418fc0019f8067d41a29067e4eb84c63b05af10bdae8036e9581a54d63b061e950a816e3ba8c64b055869ed50a810a7210805086582c1218430a0418657a4001a2b066c819ff0689819e3067adbac1972065d8186e061c1c8c32150a01378064c81921064d41962d8eca5a0558cd94186d5f500cb857072e3996c173cfeca96905ab9fddac1ab01926dbfec5a0715398ec1001a230679819ea067dc19f32b10679c19bb0639419aa062d418b10ea0f55a8060c83ed8 0x106fb01bed070941bfa4b306f941bf906eb01be906ef41c2007c735067f8691e957801bae3ac36606394182206ca8e0754208041a3706ccc18a106ec51f818e30f806088187347c642ca1b0418a6062a08062a402a5940100ca95205cec182000ca6520403f2a541ca9ec6b054e8182706088193a062cc1b27060cc1869063dae5bb0ec1375001bbc06af81bf200a95450418e0942a10b041a24edca10904006fa81bbb06ef01bf806f801baf06fb41bf306ed01b7f067c45ddfd41afd16f061067881bc18ee066060b41ba7064b01b5aff294c824112e5b14ec196ba53a052e12e8006f981bb606fa41bbc06dec1bf406ad81bac06f901bb706ee01bef7f106be58a139ce3c5add181c16bc19a377406df41afd0628050db931804221bd0f7fc064bc2e123a422b0b74c18fc50006fb41bba06ad01bae06fa01be730d6260670665819fc5c19fdb9ca63a04006ecc1bb206f881bb806fac1b7706f941ba806ac81be606eb01bb406f91fb41af56244e328b0655ab167640210c8010db832804197d00db94404197f76d06dd818a7610bc6067dc3f2a6201067df7294424135042ba91a06d3298e812a4001bbd06ec01ba006ee01bab06eb01be3cb96519041d94420106bafb2a59641ca9310904192084ba93a07fb2596413731fa0a6942c51b0418eafec510904006dec1bb3fca910907f2944241632a51b064ca946c187ba63a06e32a4e814f5001bb306dc01bad06df09e82a02d002e58541061c4024c40c10b700b96370646d8c281001b7706ce81bb006ecc18a95ac7b7181b3e879652a041b610d8654807f19486410ed874804d9c006e8c1ba9069c01ba4fca965906e5b296c1066dbfb729641001b7106df01b7a06de01b6206e941b6606ea81b6e06d841b7f06e801a6c06db41b310668c4a5ca848436e60e01330061a55d0288032e55c107906353b0625a1cb95219041d41ab0060cdee419600a3832961b049a0de5f008732604196f381b34068dccb8c8c195cab2d4c82413244b6067201b1ee7fb729a412419ad84db53a055f46e2a36e528111efc1aed0ddf9e94bca9f65b0400698418ba060c41aaf1eb001b6c06c941a6006dc95a81af57e6062e47a9dd41aae739001b7806dbc1b6d06df41b6106dc81b2406d8176fd615a01b2c2fb2fd5380f407923f064b002e55001101af166a2ffedbf65b06a36d5281167575001b7406dac1b3706da41b7906cf41b6e06cf136f9515901b28652ac1afb2f82f7b95c63b043b94cc3bc1d08e8192706c84400ba952041a36774060a425725e7164536001b3906ce87d459cc9c193c388fc6bc6b86c0006da81a3706da41b3806ce5ab4bd0196e00a9856041a395e42c2062bc1aa472f064e9a23d1ad3251ac1ae001afa06cd938473245fae7d96c1086b86e06ac18ae001af806cb41b6506cd52fc6bc19ac87ba53a052b03fae1e01066a479818ab2381a8b8ec94a046a0006bd01b244a12e94e814b8532a60b04006ca01b60068b01b2d06cf83811f763b19281065ccbe819661363d295c903f01a79001b3606ce81b6306da01b2f06cf81b2406ce01b2c06cf41b2006cac1aef068a81b3c0658439cb94da1488ecdba01a710648419019ee0bf22a77a5232ef060a13ec18f40db9548040255088106b8c1a723250659718c84241061919acbc83b195201b8ec65a04bd83a1d0a01a654219043ae10a0113347200a742405da0a8e9f6e528114bcb63ae528106ac8bb8bb612e98e815ac73a068d2a12d8ec1061d98a1bd8ea01a6b001b2106ca81b2806b841afd3e63e2067f09f4bb5494b843b610a0176e73d76f061d2136d8e81533a8db64a05df430699ea77196817747750019f43a277dfeda96904006cb81b2806bac1b3306bdf2e58c6417ea32e7ec06b8610a4c6c1063ec03b806c881af306cc01af706cac1b2606c941ae8067c81b2006bc0ef81af424adc1aad4fb064a42bdac13ac9c5fc1fbf255086416a200c954507f2550e417a3954ca3b05ebc19f906ab5ec81a325084241942c31b0403f2e541060b5bc53a9f85eb96a1dd1f8d0e5be5f8819337e062a7ee)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4197906ea486c5d0187d00d952304193b00dc95604193d3b5102063ac19af0708879c0072d81cb1072ac1ca63b8171601976088a879818a6066b818a3001c79071b41c75070801bbe066b41be127d064f40071e01ca9072bc1c74071b1de0794197106ffc1bbd066b363f2d6813b41bc2b006a900072c81ca4071d41cad071e41ca7071d81aab23166d60193143906e88efc898742190401d080814202231f037b4327e4060c0f410b81c320d74318046ac035d5101070c45a21f25528142d42c430771431376432d7ec94a04b94b980071f41c6e071c88883d01be4061cccec1b780ca001c71071f01c64072a81c6d071881c7f071b81aa32292210f3060a909d2a81be0070e4590187233a43b0d84208041aff301beb069f818331998c74f4001c7a071bd4c01c6b071881ca8071801c7d071b10bcfa4e3b5007520205eec1aa02261fe0f00609d09129ddd4036a1cc112677d6a10a8420804183306bec5a0182a18406eec1c34204fc186d06f9c1a7a060bf2e54424163e742951b053b80071a41c77071f41c3a072881c663ff4a2065e1509842c147d63b17d062a53b01b3306c9c1869001c67071d41c210095420059801863001c65070e01c7e070d81c7307188fed1f81bb4070b44e0186600b953505ce909d4c281064d938d3a139c0070f81c6d071a41b3d071881c7b529070fc1c6b071c548c1c3b071d81c70070cc1a741fa1f20e40697fb4223bc064ec3c9b981a65077066d92062e86070a819714f50608c1bfc06ea818ea4f342e064e81a9be8192063c06fc0306384196106fa0193e85db94a041be542e3e6064c81933064d00070801c3d0719c1c31070e418af42f062dbb67f1ac106e8403b65501062a418b0062bc0071a01c71070f81c6b070b81c76070e41c30522071a98c47b42fc1a257f6066a802e595410678c1a757326a3874953b05fe44dc1be90d9bc3d018bc06daaa1ed92c1722060b80070e81bf90719c1c6d070d81c60070a8afedb6590419a5069c5c13f14c424107bb84c53b041b783f2062844dc4e00071a41bf507182e5bf16c1edbfc5b07b7ee62810ea133001c3a070e01b2c071a81c32070881c2e070fc1c26070853c81c65070f13d81c2d066066941a631e91e10b3068d0385ad5de9fa97125065801bf9065f802e594c1069a5cc19dc906dc81d2a5ad4ec152bfc5320904192e2003b25541065bc03f25541063dcc0658c18ac6b5eb6fc5b041879a84b53b0763ad92813f3001b23070cc1c61070f01c36070bd3a41c31070941bf9070901a3a1e01b80aa068ac2e1f84e0fc064dc1bf067474197c5fc067c018732c192887a962a0418f20c1fc193fec9421905c8c1a2506dac322c63a001c21070c01c39070cc1c22241a371bd1b50a77be15ab84061cc187c06296ea3252c1fc9421904006ff81bff6ab1213ec109cc1ec0070b01c35070e81bfedaeb98a04fa41962065841a34001c2d070801bfb070cc1c81cdaa01afe0fe06480fa41e43f01961001c29070b01bff070ac1af90709c1bfa070c81bfb071072fcb9659059a41a2f1b51ad07f7b66e5eda965905fc019fb061cd8e01d0186a6a50fb3e60f926d064f81d41d8006fed2f01c34070901bf7070981af6070a41bee06fe01c2206fb01bbb06fd10065bc1a2d1b31ab07d067f82add90036e50817b33ba374063cc18f206da4d12500d95450449449818a8062d41bbf7ba128129062e018b7281b7d06cec1b7f064a81864063e066ff063faea7f1ac100da956041875061d363ae9681061901865edfba5a0418660619c04b506f941c2806fb418f406bd01b2406bcc1872063d76bae5681061dd6b6d53b0ec1dafeb5a04006fc01c2906fa41be306ff92c41be10709003b2e54112000965470418e63ae0639c18bf0638418e013706dd018ff063b42063b81aee061b41aed060f018ef37f061c8b001bfc06ef81c216a5061881968060ec19ec37e061c4a012b41bf706fa01bf5 0x15b3001e75060f80079d01be3001e3c3f4001e3d00c5435040078ec1b6b001e3a00a5435040078e01aee001e37079b01b36001e36ba95439040078d13b80078cc1d67001e32072c80078c41dfe001e30078f81b65001e2f7b1001e2e068980078b6e9950e41001e2b079981ae8001e2a0799c1b3e001e29074cc0078f019b9001e39067e80078e0183b001e3976e01bb01b2b01bac2ea58a01001e350dcb528040078cd3e80078956b40078901d3f001e23076f40078881d29001e21065f80078801d26001e20071ac06bf7a1001e2bcb95329040077f018fb001df50d94328040077cc2a50ca01001df1670001df00a84328040077b88f80077b429d0ca01001deb0874328040077a401d0c801001de5063ac0077992ec0077e41c3b001df8076d80077bfb2d94641001dfa077d08e406a7077d3b7190641001de30975418040077881d950601001de006fe00076e81ba9001db90da4318040076dc2e90c601001db50d94318040076cc1be9001db266a001db10094314040076bd5f40076b81c7b001dad7e5001dac13b001dab071d80076a8196c001da909743180400769c1cfd001db823d001da61a4001da5076d99840076932a508641001da2cb74219040076819a96c00075fd9a57c00075f99a0ce80075f599d3ec0075f01824001d7b535001d7a074e00075e41aab001d78274001d777ac001d7606cf40075b7298c8641001d6b3e0001d6afc53219040075a19bc00759f2d4c8641001d65c6532190400758d0f00075f3b7298241001d2b6f0001d73fec9609040075c41d77edc9609040075e81d26070a00075e41d732f9001d7c075c97bc0075ef2a5d8241001d790097603040075b98c40075b41af1001d71075ac18f4001d6b066840075a81866001d6e075a01974001d68063cc007598182e001d3e060900074dc1abd001d3516b001d2400a32050400748bf98c8241001d20123001cffec53209040073f478c0073f05bc0073ef254c8241001cf9c653209040073de994c8241001cf50053205040074cbb7184241001ce1edb61090400749bb2d84241001d31074ac8c80074a82c8007489d8c0073ac197e001cea074a1ec40073a7f28c4241001ce700a3105040073941d220679c0073901afd001ce306ca80073881c36001ce1060ec0073801cf6064e80072fd88c0072f8192f001cbd07480192d001cbc06af40072ec2d00072e81b20001cb972f001cb85e2001cb7c953109040072d65d4c4241001cb332e001cb2070e80072c418a3001cb0a653109040072b8014c4141001cac06ba40072ac1aaf001cb6562001cb557f06fa80072d15f95a00072cd5f699084241001cb1e542109040072bd5b00072b41cbc072f81cbf073941ca4072e81ae3269071cda941c72070065a4d6fd0e40c4a725b996c17ad066e80072815d81cba072b01cb00738c1cbd072ac1ca206b8499cb244881c7a062c018686a306e0659c48c84a913dca54219056b82072067ec1ae76f5182b8280183106ef4006ea01caa0cba988049e32e944241942a51b040570072f41cb7072a81ca6072941c7a072c01abb261061881beb063d050fc071d018aa061801a3e366cb965290528ae5b2d6c106606b0a70aa060aa1ea58e81001ca1072c01ca556656c072f81ca2072b81cb3071f81cb94653ff0643eb61f857dc1ab723d679064f5fc8183e065f9754019509c14cd384066cc1865071a818a4652ca1b05e17746f066ec38418a07f6064fc2d019620709c1c29066d019a2434060982c18f6a1ee56c10669c19ed001cac072855881cba071f41caf071e81ab32394504d184fec180f9d47bd5f343c00d7520059d01938066d1fb5ff8183922c) (cond (Nat.blt j 13) 0x52d000a2936fb29e810028a20688800a3b81ae90028fa87dba6a0400a3c828ecb9ca96a0400a1f36fb196810028e7062d400a39c1a24002878dbea74a0400a1d9ec00065eb67ad92810019784ab001977d7eb64a0400a1c1dd800a2f2a372d2810028ba87dcb4a040065c2a76d928100196e5ac00196da7db64a040065ae1f6d92810028b2b9ca74a0400a2c2e725d2810028aeb9ca64a0400a2b019a70028abb9c954a0400a1eeeb1d52810028790a29ee71d5281002877b8c754a0400a28c1a7b002874062c800a1cea2dd528100286407e8000a2a4283800287db9c653a0400a2852c800a1941f7c0028a406fc400a1e01a21002877064fc00a2853c000a2801d2c0028610a1fc1d2f002873b9ca31a0400a1810ae5468100283e42b751a0400a0f10ae8c68100283972b431a0400a0e10aa5868100283642a851a0400a0d10a9d468100283242a631a0400a0c10a94c68100282e429751a0400a0b01e3800282b07dc000a0a81fa80028280a195da800a09c1be7002826067fc00a0990a1d4681002824428731a0400a088282607fc000a0841e3e00282007ac4007ffc18e9426531a04007fc4c6a5828100282d77300282c00fedc10400a0a01fbc00282900edca70400a09c03b7294100282500edca304007ed01fa400282000dcba604007ff80372e881001faf00edb9504007fecffc007fe40372e581001ff8576001ff706c88007fdc03b72141001fa600edb8704007e9003b6e141001fef07b98007fb81bb5001feb073dc007fa81fa1001fe9066c8007fa01839001fe700db98004007fa0032e61c1001eb3078e0007ac81c2f001eb106984007ac108c007abc1df7001eae072b8007ab43aea6201001eab07490007aa8c90007aa41b33001fba00dcb7604007ee01af5001fb800cb97704007ed9ef8007ed018fc001fbf73c001fb406ecc007ec40372d981001fb1439001fa8563001fa9072e0007eb81fa8fedc96904007ec41f3d06bf4007ec01a2c001faf07ea5ad8007ea41eba001fa206acc007ce01ee9001fab06aa8007ea81eb4001fa60799c0079bc02a61981001fa507ccbfb6dda41001f7fedca76904007cb81e62001fa5fec976904007e8c1f2b07bb0007e881f787e8001fa107ddc19e4001fa007ad8007dfff2a5da41001f7deca976904007dec1cbd001f7a00a976504007de002a5d841001f78fed876904007dd9df4007dd41efb0789c007dd01d38001f73061a4007dcbb2a1da41001f7007ba8007dbdde0007db81e27001f6d07db3fa61da41001f6b07dabb261da41001eef00edb5304007ce94bc007ce8ef8007ce5afc007ce12d400789032a61601001f6007aa8007cfc0261d4c1001ee42ed001f2a064a0007cc41d66001ee1060b4007ca4de0007ca01923001f3207af81ee1001f3107cacc84007cc01f2a065a0007cbcbb0007bec029d9501001f250dcba4804007c90032e50c1001f23edca94904007acbb6ea5241001efd5b8001efa47f001ef977c001ef873f001de70ca9848040077942ea61201001ef50dcb74804007bfd290007bf80261d0c1001eb66f3001eb00da864804007bb4372d5201001db90a9854804007af09a0007aec371d5201001eb9736001eb85b8001eb76fc001eb6076ac007ad4029d5101001eb36ec001eb20c9754804007ac01e32001eaf6e7001eae009754404007ab0025d5001001eaa66a001ea9074d0007aa01e3d001ea767e01dac02d95001001e77077cc0079c402195001001ea20a7654804007ab81abd001ead5f2001eac7ea001e3c067ac007a901eaaedc963904007ab41e39077e4007ab01ea63e9001eab07a94f84007aa81b67001ead07a8db94007ab0025d8cc1001ea177a001e31074940079f9bc00079f81cb6001e2e063f0007a841e7b06ee80079b401d94d01001e79066a80078a41c62001e76 (cond (Nat.blt j 14) 0x56e092234204e1074f01f2333e3733ff0dc952804488dedba4fecdb42d92a56815fd5f968429d8f030a22b8101fbf07cd0207ad58cd2dc6fc1ee707ba005b61c884484fe92a15f82d568252e94e810a04be3fd074e41f2033b57e2b6a94b53b041f3107cbd5ecda8294a958e8290de1b98021d084100b9435055bc4f94985e0186e73d1bb07a08b8c286517e1b00a7c12c19898e41ceb016c421fc0fc0f53756e30a1915c45847b47c81b3e3f5579260016c12e4edc1d7c44a88a8d626607be0d0d3941afb20df07c423f4114ac1b3d541afe00ff03e82f88d81fbe00b3d0c56b91cd1811910b95fc19e500a38a801ef527f2635ad075e53067e01daa4b64e2074c41af807be051ee3f147f095d08075067e85e4000fec64041d380fe6548041f640063b05a94b2464281ab456613327c07bc41d7536d6bb078e819222350097421052997a51cc1fb70a39c283f06d06a8f299442410079e1ed952813e95204774fe06bcd5b03d41d92989d86918ac0149dc1eec065e81d70067bc1da15a44ad2af3a23ab1e00a40a4f41fb322b729420a0439cfb019ef067c025eb1334a4563378067c40067b4327507ba8ea4293b075fd6881d6e2ad3a00a207ec48a4fac19ee067bc38840a307dbccd10b81976067c12cc4a3b3f29a8153a0018eb063b002b0075ad5fcce8e989c49989c88d41ee7142074b04074a8fc40fec943904b848901fab003074a402e33e507ea888800a4cc1f34073f000a7a41e660029e80628400a79c29af0029e6edbfe6b0400a8b7b27f9ac1002a2b07ab400a8d41f6f002a340a8b9d8800a89371ff9ac1002a3007e9c00a8d81c250029bb079a800a8a41b660029b9078c000a8b029b80a6f400a8ac2a25cb9ec6b0400a8a029b506bd000a8b01ca7002a2b07cb800a8b361fb1ac1002a240a6c02839002a270728400a8a01c24002a270a8981bb8002a240a7e81b3c002a250a0e800a6a96e000a7f56d800a6a1a9c00a7d419a00029a606b9000a6976e7b16c10029a3db8ec5b0400a6841bfa0029f407c8800a7b828a200297e06d9400a7b0297a00297c075bc00a7a419730029e9dc7e65b0400a5e018e30029f00a4f800a79771b996c10029e2b97ca5b0400a79829e06600029bf06e9000a7a429660029bedcae64b0400a5b76eb992c10029badc9e64b0400a5a41a600029b60698000a59f6df992c100296507ed800a6cae5f192c10029b0b97c54b0400699559c00a6bb72b98ec100293ddbae63b0400a6ab72798ec100293906ae000a4e01ba80029a6dc6e63b0400a4d41d220029a30699c00a686e5728ec100297f06bfc00a5f98c800a5dad9718ec100297b06d8c00a5941e2d0029640a2bc00a58c1cf6002962654c63b0400a5ec29755ab0029740748400a4f81cb700297d07fc400a5f0282e00293b0a39800a5e949c00a5e82979876943b0400a4edd0b186c1002931532c51b0400a5a2e570c6c100293f06fbc00a4d019fe076fc00a4ad4cb0c6c1002931a42b61b0400a4bdd0ad86c100292d842a61b0400a4add0a986c1002929773002928067c99e000a49c1fe90029260a39400a3f5fe400a5821d64c6c100293e064b000a48419a9002920542931b0400a3f819360028f906aa000a3bd7b800a3bc1a390028ee531a60b0400a3e1086982c10028ea631a50b040066f990a8c2c10028ee070c000a395af800a3901afe0028e30729000a3b9bf800a394c86582c10028bf531760b0400a3a419740028e8066c9085942c10028e6066c01d250028b8532610b0400a38c1f230028f0 0x14b71b357862500653110652d94e8162c5ae06d945b43b5d0a010a1ec3940078841d7d07594bdc3914d8287a0a9ac5ad68000a64f33f026100b9522053e01ded0029054b207f9028f73ec06cf18a82d4e892c0ce8bf82dd8952c46b01b4cd41ba833d42c77a5a76314fe3d2b01a347304e5ba6530904186b00ba651052e93e0a9c365952014a823056b0a3e09ac293406d90cfc287406de01f6c076ac1ebe1be076b97f0006933133953f4bb06611e57216c33608be8c001fccc0ce01a1d57116b33553e0604ba0650cab81ba35743643660a1a02a26082a69569062a8fcc3ed6a41bbc287d52ed2cc4d81bf30019d4f4cbccddc5707c5a8cd028674303b33a556b4fd06db52e4190032a55c1539565270401841b283ab0e907ae83f8808017fb194641ec6fc5b04ba96fc1bb6a74c53b04052227427827e1ec56f2255fc30193ea74c63b04d06ecc6b804f0068981dbb060f800755671614bc2bf5624f406d90588a912c14c54d01b7932e37344ca428e8414f49a01b6d3603a05a634292807b807101d600a1b0306ce16d16c41ba700dc655041be506da805f52801a75314e72e22e356b5f806e9402d94dc15eb65b531a058a8006f56113b06d9cde8988ce80365d10113b0a384c889bcdb10809a89b81ae84aa1e256512b5f85f0ec7f65b04453da9db74a04ca81f3707aa43b767b1d281064c46880532074d428645ee16806d8000691f31f2089bc183106d90057ffec6509041b3d012b4ac09d42a3053013b072ec1eb007ac4ac58902839137012b0abd49128002a551013f627306db41da00a884dd93d14dd88880a3dc1eaf0a8b8abc1cb952e0a0dc3ac9a43981d7c53d071d400635223f50b8ca9fe6b042079fc2b82c4c9c8c48b14b0c802a2c07cb46374013f54808841f672f6117f97fc4b84b72a7992c1d9ec64a04bd41f380a2c8282806da0c90026d4fd0a3c4aa432f40a80a0c43814c41f3712f0a2c402a5d10106d98db4c882826009ac28ef4774fba9c954a04e901ae23b20a2983d01aba52553326000cc049028f652c0ad00192e3ba4644b60182e906cf14952dcbe47bccacead0c02cc28f14e356036d0a3d03fb60a010fed808054a4cec287a00db82204036e008122552617b1211200fa4a806c8ca138263140298c0010828e61bd1ad56a348f88e41da4073b01b2e448a86a00494903f89f41b320a0945ec48c8a53e83a10d41b700a3840294c081004d08fd3c0ac94883e13a83f03f548d6bd5c6e328c2811c8fc8ec1da00db9108041ce7009410204b0a3809e028200fe4f506dac1d7222d0f14694bf0e3541a30b0488c02cbb0ab53f43cd3943c4ea83d43dc3e13e12a832a4ca010709078448158c4ad6b15b40290c0c10ba6318049a08dae3290a81232075e01ce092a631a04032a48810c1f370a2e019f706c07cd14fb24a8143b47e075a08901a7e178006bc1d7b076f04ac008cec05e5588c04950b444aa47747b091843066e01ee32e23f70035605e4548bc490bf07d4b845f94e40091d51892a11e578d422e42b4f4067b019b701789322d455fd0a8498e99bd1281c9c28754eb3e9075981b2d07cb4da13d122f32ee2c88c8a1de53dc5c93e08b00258c58112f0e21b6068dd68d6806e41a234fa4e4a7db54a04ac41a37b9fc65a0419ec16856306ac7aebf1ac194eb53a05db4af03fa50a011a8068d09e9fc65a0429f94b90ea94280403aa54c1068c81921073c80))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x12a82fe01ba9ae0bdd1d5084f8919c32a5d2012f22aa069b41c7b0a58373fa9e811b4a74e63b05afc05281e63ef1e5521182e54c20175ca63a065d698ec14f32ec1af073adaec015499889384182e4a44028029736331e14fd3f9632529114d06f4c073801d23072fcb9c21d4c2013f46be0a7abaa5d4e410a7ac90105ff07d881c2d061f0dec2afe6206a36eb0cdf41c242376b6073c99b8a99ac44149c0600f1344a0318bc6f50a0fd4a3390a3e97f8607d841c2c07e9cde82afd5ff6a26ea009532004dec1c222356b4073c19b0a91abd9468c2c10874208049b10a544281012e0182547b1c53340a6997e508c28f51b852b1b42600c1cb66e5072dc1cfa6b63a12be3ec0a6fc29e20a8ac29e40ca972804066c0abd9ba029bdea6510904df0012b625623073ec900dc87204edc03fd57f57c094946b88f15a029f9065881f6f3f700312857b07cd41f7b061c14fc0097940090886bcbecf997e89c1b946ada8c28f922a3353710a6e401254a40ec18032995c12fb3240cf94f983b56bc2b3126d0a5a15dd58361f996c1004897bd2843a829a1f7296812f9574070c001205ed4a7490dc68c29bc5f3115e94a033e1601ab05fb560063a01c2f0718563255262af32d0a882e77192810a6c81e63169003f82578410d429ba0a6dc6d0296252453a2fe003f4f4340a6e468169d89045bc4af4320cef91c372bd96c1421076f57cdabcbb4c841c3a5a1003ecd17e0969450cf80062122222967e06a5fc06b06c0a68400f92d0c029b508ec4ec02dc29401e80bd6b900207e851e948d5d000f63771795e35753bd3f5290acff4463c2255b233f0ba8718050c4ed01af40b35e71e1d87e64b042d4ea81be35be0a2f45079003cd7815f41c2206de91e91edfa41afc06dd98f05d95c869468f61fb16c100eca5504680ea8e9c1be04bf0a2eb63b29e8112006bbd6e81d55ac00b80701fe1c83b4098e17c43fc5f800ee37f3a70b71873b306f00ba94207f2a50e4113807ca53e0e881cbe0a2d579c1bf05e15660774f4069f05a05b41c73070b729948641063d99cc9e8be16d4297e0828be4eb4fa33c077c0052a06a077d0297f071b01df7665015c94fd58d4a41a79003a16d418c19428b40694f41f71f00b14670af078c01bf70f6310dc800eda85051e8036a1c81427098c17a08941bfa6620a8c81d355b007a995070dc180053f4ed069d402a59481eda653904036a59410038455ae06fc1c781893b41f6b3bf37733b37206f94de82a96d86114ed3a41a71522a65b63b05e062a196a50a8120b919949b8bb18ed6a429721fd06e881ba4002f90b5f1ed1e65ab657958997816f87f47dd9e18e81d2d079f98a961726382ad32e5a80abec90ab8511691005aa61a0a2a5e4e907d9ceec7b07956c92a92ad69c81c2ae00eda648052cc58928836245bc1f53c59dd36d4e8101189ec0021508410a3d1a4e50a2533074e53841a694be5e99770ec10a2ac99d8d0296b070e81de20184e35a4077fc1fe61e61bf0a00d4bc2aa25314bf0699dd8c05c7946f93901fc2abd13d3f53a60749429290616321f50128d5fd288fd4f891ec025d4cc1074d021d4c6015b506f9dd2a54e81318d803b18cc10a4e00194c4c100e65340400ad1bd5ae10bf8031944811803f1954106da000aa5b2665 (cond (Nat.blt j 17) 0x400e91ee1ed5bd5a35e26ed6656a46685f777b0095323050f865675645632b000e96530403ad94410a007cc4aa803b194417780e96318054bdacc2c262703f12f712f2786e91624ae13e07294182f0afb18cc1ebf0aed41ea713800fb42bb166d014596b99edb8c029950015b763c6e55ee07f844dcfac2baa0794e10dca5480453717a1374ca5210905bfc2c21ca9530905c85c8002a549814290aea81929312fdbc48fc1fab0798c1f280afb84c11d828660100bc1e1570062dcf982a380ae94585d3a600db940056c42a73156fd6f96f56f01ca80a1cdd851d91dc1fed0a6cccc50e81ce44260aff41e7507af4407c987e424a50a6bd1d01ebe2fd73c73b0a2a41eed0c0356e08ac29a50fed948043d402c1ca552f066941ebb0a68d1c56d829ac4a2002dd5ac18b23e10a8cc2a6f0ae8185a36bb423759631a05d258ca810a9bc1fe70ace402a5c9010ade002e5c8812354f200a9420052d18801efd0a7cc1fa0078d42a2d0af8c29b35fd46b27482b751a06a2e50a810a080009aa40092bc00ad0ac1b247336942f4e70665255aa141c7a21ac4fe508cf801fbf0a8a864bc0ae802a6c5770a9881801fad1232e20c286f089ac1941b370aae41899f0d841c02a650a50a99c00ab0ac3684e64720655a9107422071e4fe01fbe4bb0a98549050a9adac0efd2902a6d0a7d57b42a6062707584d802902a640a99800aa0ab3674e54710645a80c6421071e0fdc1fbd4ba0a98148c40a9a9abcef928c2a6c0a7d1a889f99d81b828c2a650a98c25ec0a8fd898cfc00aa3664e44700635a700a76330443ff071d8fd41fbb4b80a8f92842a6a0a7c9a809f19d01b0d8432a50a0126aa9e654a057f4c80046c7d1f82a670a7bcd898d8b6b35a34e042d4b256a2456203fb2f62f206d0d2d55c01ce5d6986c13fc76432206b8c98099c2ab93be4675f93d984dbcd9da841a800a446a742a620cfe58d4d818d095fe2f51c891cb5ac52f90ad2c15a01fb67c18f026d2ae3ed3f1751a60b05d8800a214407ed1d00974220402e5d14100ced195862f1024770a98029e87264f767627266a4b94264ab073801ce23c9857d4bc1d23a6ac57c4ae23d0a8d0188cdc1d36074c4bf1cdd1065001f868d19174760a8fc29e733a4f6079919e10bc286008a66d5716019ae3a807d956fc1b2823c001f54f918d64750a8f829e67242780a8ed1cdcb1bd9bd0ce58b402a584c16a95f63f12ec2e42ed52e00db744059b75ca3b06dd7186c16353f07382f606ade546982c1233b4ca53a057ac02e508813ad3bf23423c071cc017a075523061c0283743b3fc391b42a360a6f9bf09ca1d2e8ec10a7c11847d1bf5a855c53b0cc12b9280fd90941cb50690a5d4297a072dc02e5d00174ba93a04297100e6535054f4bb76a798ec15be22b74ca53a04ba8bb072791022a40a9ec18bb3232700a89c1d29005ccca90d0767b10ffc2b3b1550a582c15e5005c4ca10c8567900a9603041df1073ec1df087da95a0400693b607dd81f7b227001a05b53d8186342e4611f615a957f15d53908c0bdcef5ab21f6e528100db97404293e00dca5505a818d029e10a599a9829fd149e029ff2e6012d41847c94b90f4c811f90a8fad1c14a165355371f36333fc481cfa3256612bd6606f36e12b50ca95480418af6771ed6ef74ca63a05d2e98e814f3b7ca65a05484a720751960b04de16cc18295fb165d298ec10a9c829f3420fea610907a9fd96c1 0x4ba9da5fe4d972df992c1cb5e63b0510a4c9af81ae84ad0a2fc006576c3e032e06ce0027316e5b70a5d5ae19844a21f7252810a091cf8df42f81b3632b676060982beb0adf0182f0a2f4006216b06516c271066009743705e80fc93e16d0df17fc19663bb6b50678c372a120100a8424041f6b07ba422e12e70a5c18ec2cab0a08048ce80de5cd41b30327672060882be70ade0182b0a2e4006326d73f7ef110d45e8021d0dc1213f61f6e0e811800b29c2be9078dcff9695af556b0060b41eed0a2d401646858df46e2cf0a1d83bd5cdde0b99ae1fb4972d197e0ed0193f0098437042ca50af9c1ee33e95a75a22e10db8318042aba7e900b8431072d398ec1004fda18a0a1c55b8b85fa047286290ea6b34694bb0ac803b41d17c52d140aadd0cbe974a052d65d798ec131f901bab2b502a2e5d28107cf81e4d980488fd8c14f14f52d82afb4f300dba840436ea120107eaf2e984241075801fad3a12750a6e82a7807e882ab200e452851812c82af72d6e02aae56776b6e87b107bf4efc1f3937c6ff00a84260428a509b842a6b0b1dc2bb907da81f3707ad55d4ef0fb8acda81ef01ebd14030a38f2b77bd5655fe7af76947f3a437c5e6152852ac025d4dc1369975c63b04ee588c1ba05722aa67d7b907aeb2df98ec1015857e92f55e5d95fbc3c84cbe654a072df996c16a246701fb1f981b6b0acd4a941b690066235e852e53257007ef57f82c6f0b1b8d8828694a37eb0aac01b740b0f42c2a07fe91b400dea00141f5edc011ee000decc009ed4022b3c762a6296277ac4e14e21244a5074bcdf4207df029a9008a84944656e419200a6198998a5eacdec2fc2c6707afc1f2712337e062942837627086a82bee4700a7e52f81f283677a67a50a3cc1f3706d008a44908a03158a1ea9894488dec193b5be065c180a537a0be0b1981ebe6f333763157f7686bf074edd99ed9ed01d7a061bc5f99cc20b0b0ad01ce516f1a2008a048d71189dea4de58902f42c655686f207bf81d3c07b985dc02271220760d8841afc6230a0d1bd5899ea0480de402a550010627613b2556d418fc0bb0a9f42ab937a0a20a7e418a14bc3344eb5250a7c41cee0a2e429ef06862e7656bc074e1ed0ad50b801200740ff25472446c4330a0c93f4a882ae16f80729c34e80af902bf50aae81df70aabc2be30aae003b2e9c17e13b00adf41fbd5f507dd429a2003f91a828304fb0aafca813f15e9272206a256c818f9099817d10a1c0b1802ba262a62907d9caa81f7107c812dc1f21003f484ff46900ba9430402a5088107fa4282d103099999a01fef0a1ac1b12d02b760b0b09d18f000fa0a566e0a0b15d83396b82a330abf428f5424003e55c1194282b57572d35bf419425e57bb0addd9d108d70b0a8eb42c3b16f4b2079fc28a216c001ac7f43e0c6fc398ed8f4dc59c99c19bd9b83d8aec3ecae93d528dcb17e49e8ad803b660c10a2e47982a58c60146242907d842b220a1840366088100b9424041fb9549631a04de01fba07f9c02ea48c14f406107dd41fe010ca424ab067cc18c28610a1882b22002c2162907ef840aaa4e89cc01fe1bac632a041fad07eac01f407dc81fb46be0b0c428784a80affd89c1f2d07ef01f3472a541a041fbe0aa99cb4dfc00918d7cd7c97b81cea003b02aa106c4fb07ff807c35f828fd72a5d0e41674)) (cond (Nat.blt j 19) 0x403fb25c10b39802a5d4010b2f8187f5fa7f43f50b1c41db7572071b54cc1f7d4bc76c46a7b4071a400d7d80095cc00ef0eb1695710aed8195d918b54d1b816655d403b6a5415018f65f996c163241b95dadb998e1191f882c657ef28ec081d7feeb65d2816b600ba42205d6a58681ca7e65b05d8d58080acc372bfa6c10aef41c630a1902c400e308d10ea8a76543e3916bf62f75cf41d1cbc1cd4b15d028bb0a40b4902cd69800e60e230357a3aa3a97096bf7bb0b0f9d910f4d41af98b98c54ada810f019e7078b432a10a015f706ed028b95a40b48800e40e513e0e01418716876bd7b90b0f0b39d6226b5281c3606f901c3800dc974043729d20143800eca75042aed0abb000e113a0e01390bc5836b97b50b0e1ae18ac72995fe6b1181c3206d061bd5882ba733e0acbc1c344360789d7c8e0700a0f15ffb2e9da4100ba4414856472c502c3d1e706fdaea87a0403b6a1c1002f0b982068061a91729074e54f42ba27227be3397390b28428783f1002e4b9500b2a5bb58fd8f98f002d94c010a9f0283557a57b0feb538041de70f90a9b400b82e2354e42b7e725064074d4186609bf9ee8cd5cd42c7d0a1d0fb400b21bc0b731cb018dbf8188186507ac95817d1a9d3ed4e02b7d1c472766657c48032ea0010a0c42a710687f00709c5a43c0285fd01c2966d4697a40a733384b973a04292a061851841f620aa002d02bc94f80a29c87290606fb7c18627b15f16a400a9612042a785f80b0e82be20acc1aa9e9d2dd7f02ab73780b0cc2428076d5d002c82ab80aaf42ab93340aaf0183e002c02c42b055f5060fdeb8707ab065ee6a14e472653f53c3280aa90dc8c00cba77041c210b1bd0982bbf0afd8036ea1417a30ae8898eeb725e81077d02bb542300adda8c1dbb1b5568002b06c049429cad94b42b725eb5b1395ed5e56f4660183a6f30ad8030b30a9fc3fb29e010a0995ad6fd9e81e6d0b1f10801df123f77f77b06bd59c829720a6acdc801ae1230a52b40acf82ca457900eca9504236a06edc2c7b3ff7260b1a06ccef402b26ee7aa325725067e828646e8006ac4808255dda882c7910032ea1c107a857801ea206ed3b2a54e410b1d82c7f4f70e80618c00a41a80fd199fc2c76158e419a45750b0b15cd4942b6a10cac18320ace01b6a0b1f93d93d018680acb663195281a8c654a042b22079f5dbc1bb007b00aac3e95855882a74076bc1baf0a8d400f9095bd88419735600a9cc00c2001818841fe40abec01a207a07d4fe0ad8c9060adb90b6701300b7066e58d1bf18f0186a77f219b01d7f5a07fb158914ec2afa3e806852f07506e76b06fb828f206fc0be818294c36ed62c0a29a12dd4e81060dc02a55e000ecb83059c14cc68800790762a35a11418271db804075ed5f1fdc02e984c16670b26f777a57f07fc02a3a07fcc20635e176666f06bf06802ab0531001901942bf73e60a9d82abd06fa02b7e016b0d902af36665b200bf03fb19601177777003b01b89f41cd8b019733e857a5786ad3a9094c41802bf307fac1da10aae42a3607fb829b447b0ae882ab17673380a9dc2a7e0a9e4bd42a7a7ff0a9f4006d27c0716ac3e7116ec036a1c010b2e02ca13adba7c64b05bf4006f2796b74f00acd558c2aec52125cf5cf067226ec4340a3f46d002a1d10143e00b8741045 (cond (Nat.blt j 20) 0x4319ac81ee72fa00ca95504193826507bfdbf91841ee8064f807837e30658c998025d44c1062dc192106bbc0705e0e9c19384f4064d94a828270a4e418b401c65766b7e0242061c02de31c31028640a5bcd064edfac6fdc81bf9bf48f0283b0ae882da92c02a03a50ac23a6fc4225aa0a9f9f843bd0f81d2a015682adbfd9a4193c14029d08810a184296c0b3b769fb16c10a1e09064d81eb47bf1bb974c53b05bd8e005d45d160b3b69d2d8ec12ee6690b4f028bb064d02d68005cd444f0a317473c7f073e5bc0619429674b00b6edaf85061dc19331b76f86f66f52340a0cc2b7a0c2da1daecb7a0428730addc1921005c0d37b1726ed74db63a04bd01e371418fe0add4027516f405c0b3794ac0b6ddae9ed01aac72f0649dbc02d63064b8192d142063f818fd5330a1c0b802d7d2f3078d8016e3ca4ab0b6da5d318ec1102d7b67067b42506afc2b742be4260adc8bc7b7f2de810071490b3d5ac02bb20b6cdec02d7d0a0ad0bc1c3a072d1fd80101f1ac76bb25e810a1c41cea6bf0b6981c386280031684a6006069a0019afc0185852ec0149a44800109a47a800dbf0009ccc013e16107217b7e05bb065257fc2d72181e636633e80b5b8bc41c31063bd28830a4d02d775650a4d818620608cbff6bb1d281001c04fc99018dcc98b85a459036e95201197f0307980f9418ecba5c63b05d0a2805dd6dcbb42d72061d99e5cb56956a48901921001b41818ac45fa6780b1d9cb02d6d1765b67f57bb42a76b060fcbb16e02d2a0a3801920063ec2d6906383f19442410db653804ef8006a758a05cd6cdfc9ee037ef060f0ba4f81ba41e3b66e09da16d418fd063e018bd0b19828617e300fa9ca1c919d0fa0f8d880297f0a8b403611715b17b672a2c2ad9ed7e826313be06aac292106aa01e39060e1cb8fbd095a81c9dc8cf9cf897fc297e0a8b0023b0671331361705b0282a99e9ca4b0ec9548043b25d2011e76eb0709018e21c6063b43422975c61b041e350fe061b0fd81821071ed10ade50896a401ab237722721061b999938db882969849753a055fdfff2dd4424153c005a5c8818605ab1ec12343e6fe06a8198c0168721063cc18f2062a16a87ac4890f5bf41a7f66201e12d0adb02a30062e41c701e2063c56a80129745996999e98ac186163e3a72bc06ff188dbe41c7f078b83ddfe8b00a9751044fec951904fb02a544201071b0022d1281236449c4998e97fc3cdfd8589e9c182d6f5752961b04183c061952e8e8818b3626062d5684add9d46e9af9be99f057e75a31bc4620097535041de107a6fd4b26eca8b752a059a6a1ed8ec157c42b0a5e42b6a07ec42bf87740137bc0639d2c03f07a81c6b0776b26670b2a82b695790089c481232c197c44b002a5d0010a1916b5f13b57b7baa75b63b040329d4c1215ed2b03e01ccf84f90f881c7400dc877041c66071e5ab55d02ca500e0d7b8dd4dd19a403fb2541005d0c1735a61355757b477a6b56250b19d9999858b1791b906141c6e076c18b4dc82cec6333710a588307af72a5d4e417fd2aa5763a0062f82aea362007f8a0f66e86e562d3a40a4c01be9567a75c61b0401701d6882c2f3743b90b389cf4016f1870f60f50f16206616276bf6b00b1896844c15c1ebddd5ba41bac0fc9548041ae6060b02c2d372 0x10020c186f0033159000cfe819829780020650b20023450b200206c6390020620a6fc008a1429e0007a8bbc21e515f5070690c61e8065e019774710a884bb58f15e15814f429f10b29c1eee0a4fc296e0a4f42df60a5811b8008878297f0065879c2d3f0055429310051e3686d4015b0b7d4011a0a6d800d90a498009ad803c1f0784a34fa86fc181a06d0a2a44065bc1970065b828e14720b7b81ea64650a75318069f6d968101b65d717286e42c300b227b4ed082a6c10183b063dd4d01b2f006eda07d4cb1b8078241c02c2f0690650a6c028a567b0b7b82df200cba75042df2060e02be0062f54c82be20726e90b7a40616681dd4646d81e81d03b021c6ec90765670b0b42bc9e13a82a69060e028655310a1981b2c072a55d118818a90a3885e02abe070fd5e42a300659c182b0aefc28680af853880081cc2c200046fd004722004072078ac00c1c42d3f0020700b7f00086cd3c002b8346b8390e1b33bd48c0629c18a47ab272657895e018ec43a52953d7fa062c02ab60658429c193f4e84e61270a4b03070c418234bd0a6f02164671079882a610a8a02a270b3a0030d1ad2b70e31b23bc4487aa0a4e89c50e42ab5064f95dc19604e587db54a052ec02e94cc159394296c4b45265bf7f70a4124070b818e953a87dba4a05a8c29a10a69029240b1b14f82971bac932a04296e0033b756c00267b00ac051a61ab06318890abced58d82061fc9a915ba4325217f2064e42daf07f0b0fc2d270ff2f006fd56e5ac801a90651a61aa1c2ec52482231a54e60b7c42d336f46bb07bc02d216b1082bb026f430064e028f907e267071c02d7c0a5ed4801827006a02e88886a42d20070ed0cd590193733d0051a60a2d4011ee40146980194c4010030619000818b4006847ec2cdd1a219f988061d82de96ec1076b307ba02cf9070d020aea10b14f4193033601c1fa17d15f947061d42de86eb)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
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
