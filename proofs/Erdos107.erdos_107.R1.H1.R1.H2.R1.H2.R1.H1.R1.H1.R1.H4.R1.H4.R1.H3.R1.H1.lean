import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,true)],[(2475,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x7fa994a41fea620905397a653a050c5882c1531620b0612e98e8185ba64a0616e98e8187ba65a044e0210c86010e008753180550dd8ac1a9753290438002372332381fc1ec22d22c221ecb9639046ebb2e596414fb2e5da410e816000b8731061ee98e81ecba62904e0e01a20943218042b65d298ec1ecb9439042e5d060100b974004372dd201cb7e63b07f98c82410a80854108042fc2c25d698ec10e10e2cb7e65b07f994ca41008808945807e87abb2e58a4112f0b1fe64329058cb9e64b061eea528187b943a0650e98ac1007fc7d079ee1f29ac1cb8763904f00dca65041d8c8601973a62b045f85803c001ec1ea1f31e11a81f71e81a61be1ee1330fb17817917a0fadb9ea6b045e83bc3e03a43a83f83ac3b100ed0f0343faa6201dbea98a07fa98ca410fdb838043f6e12010b3b8ca63a06e325d2810f8b87c64b07b7298a41974a62b0421d08601006fc6f47985e46c45ec7846d06d43b02f42f83c85ac5b04a83b81944c8312cea97329043cc3c801e81791af1b91bd1bb1e41bf1ae1b217f17d1771ea1a11b11241e91b316916a0eb0e10ea0bb0bc0f00bd0be0bf0e2edc97690449e0c6582c1742a44a81883a81c83f72d2010b9731804496d325ce81b5c973a06e325ce810b43218042d4c86010db8318042e0c8601843962b0614e58ac1edb8769060e594a813f99484241242d821508601101ec3af99508241317420a04017f0b87438041990c5d82c10b843180401ac13f1b016517b0f01cc202e1486012614a582c11cc5d48281ea975290401a71ab13a1760eb009760304607a282e14c6010b97538054c5d82c1006984dc5b45dc5ec5e46885f469c4ec5b04d45c049c4a04a44a82a01e41e82b81ec1f01f44b01a43a839bb6e5da410a9641f42c419c1982d924d4854963b04f741960b0505cc82810a90c1caa5f996c1289600000002f045a44b8039d9401e653209058085321807aa5d4e41edb8539042e5d52010b85418079d5042410049c4f459c5a45c85b45ac5dc5804945844b43f72d6010f60f70f80f907706806907d06a06b06c0fb0b90a107906d582e1d0a01007432104150c8601b54c63b0402e1d0810fdb7480402e1d10107b461e594e810720b54108042e104201547321a042e1d5201875963b0402dd4d01075321806df2a5681db7e65b07aa54ca41e653109061254c681003c449c4c44d44f05844a84dc1f04ac4cc3d43bc3843882901b01b419038c3901893501a155970e6603f6e1e0106206aedb96590418e1e5952810710ac0750aeb7ca94a07aa50ca41b7c943a07b7250a41dc9e64b042e508601859421a07990c424106f00b9846046e654329066150ca41db8e65b0402e15101001ac3803d84803e44984904884ac2f84c02c02c41cdb4c2c82cd10fda9880403f7290154032a60810fdc98804037259410b0b87c63b04c096421807b7190a410754318042150c601875964b06e17192c10b87518042e144201517320a0400f40f20fb0ff0e50ea0f60b00ad0b21206c3a42b828028428828fb6e59241062783f72e2010fdcb78041d190ba971805c0ba9748058715edca96906e32a5e810b87318061e590e81873962b042dcc8601b7ca93a041bdd24c8681879321a042e1d06016c2e1c420100b8712061d258ac1874a63b05c64c82810fdb718042dd086016b6df992c1e6432090400e60700770bb0b90e207507900000cf043982f01cc2bc2ac2c019819c1a01a4036a5941eda63290418c3f718e01edb96090590ba973805cc6582c10ba731807b6e58a410fdca48043f729e010fdca88051087321806a1f18ec10ba8708042ea1c6010ba8748061e588281879421a061d258ec13fb6a50a410743218042ea50e0100ba9440690f18ac1431960b042e90c601002a980a1070075eda9769042ea5ca010097321069cf18ac1eda932907b71882410ba931804c6588281001d81d01f5006b07806c06000fdcb4043f6e6201edb963904258c8601db9ec6b07b718ca41ec6310906ebf71a810ba63180400da1bb6e9da4100607500a976104058000027c100edba5040581b002ea58810145402ea61010124c2ea61601010442ea6120100e3c2ea60e0100c342ea60a0100a2c2ea60601008243eea62010061c3aea62010041436ea62010000003bc1000003f0432ea620100000037c100000bf0400c84081005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x13a63b31a736022300dcb86043721d2010f22e90f012507c1b2641b438c42750ed17a994ca4187ca65a047b003b33ad3b81a21b52700f912512300e80eb09c45806c849803763a83b73b53643b137806b00feba5043fae62011b81403b29941b97ec6b04cd9f0fdb97804033e3b137636036437937a3750651bb1b51b7587d8f2f7009732304798ad42e0adc8eca960907b2a58a41eca965904183b2a586410f40fe32823906a227331075b85c63b0403194d4122d0710ea16f12226712307200ea4ce0db8db4da8de8cd8e8cdc0cc4dc8dc5d1b31cbbc6fc2c4ab86b46bce0aa1ee4d454ca46dcb9cbac9a8ba43883c43ecba88d85b4c882e6e1318ec1ec62109042e9d520132b749621a040194c4c10ed488f45a5106b00e8ccc8de0da0cd8d9cd90dd0e84cc0df4e88dad71ad1a71a9206981f49e72e1cca413261801d0c8c11a622e0a81fc10a9bb2a5ce4130c807e89845c88c87f45dc8d4898892a5f196c12383002b832d36737337e36336232633f36f32b37837d3661a11a21a42743221a30a5ec6320904c882afaa58ca411b007dea9742905d258c6810a20e3759631a042a42e9d4601243fb29e010feca88076ffb2a812f52362270c8b829bb194ca416c0ca75329072a1d4e410bb0bd00cd3b2a50e41eca9329041a81b402f536d33233c36b2fc33536c33106e06f07007107200ec965041b018c18980642e32712ee5c3fc9cc606aca9e63b04b8c9e0584ac49d03cb87439041902cc1941a419803312b82fb190ca4117900bd8a84d94caccc1e26e4c8f81bc9b1ffea965905c7ffaa586414803faa5412e0009631007fa4c4241fe631090450c5805c90ec6420905100bb8cf49e4ca0c8d62b6305cc394025d08412b134ab8033d2ea2f03263213251a20af0a5c65e93b0403994d411e8b87c65b072a7996c11b40b20db8548042c216ea4e810fc1ba07700cd0b949c0cd8ca4bf8be8bfffaa5924122c30ab0dfea960907b2e1da410e420a88544abc3fea942904a884c4a942e0026b2fa3251f9319420a044b82c802f732332e0652a700943230402e50d0127312b23612a00ca8aeccacbc0bd0c83faa58e412adfea9769048bfaa7f9ac1fea962904025d0c4127406ffea9439043a82ea5060184ba93a07faa4ca41648c1706c0f9419320a0403212a92e62f62fb2ea2f42e43202e92e52f500ba8700403fb2901eca876904032a60010fec9880403b2a4410dca988042a49c47fc2ea5d601dcea97a047fc2ac1b83842b03882b72faa5e812372790ae1230dcb738043a8372dd6010dc731804c1fd1a60e187ba93a07b2e982410e00ed17f261754963b048f841aa0087534043a81e9e07b87b953a0402e82ed2e22b60b72700ea1a539a0c8cb9e63b047e838d65c02b52b4342e4c8601364ca982c14d40088cb8caf8ac8ac4ab4af41f82801f47802cc395f22f2610a3732960b07b2e4ca410a207373ca62a07b72982410ea1bd48021d4d41759643a05d6ea4e81753962b064c6982c174b931a04522e0075436042edd6ea52810bb0be75b943a0402a3008743505d0e58ac1087410804595054c8281754b93b0421d5060100ab89f0aa07b84d0acc9f41f85b49cb9e65b06e57192c1fe65209042ac25508601749653a07f9950a410765438045bd44c02a62a027027f1e62750601a3ecb960905cee54a81494c6582c10ba95380402e54c0174b953a0654a982c10dcb538047954a62b042d508601315420a072d7992c1fe6420904026787b954a042e550e010874318050c5482c1009848f44c9e0b95318061eea5681953a62b04026f26923d23823e787dca0a14418c2e994e015dd6e98e81498009949989b09c06b08d48ec8e81d0372e0e010dcb84804372e16010fecb8805906a5fb2e592415f2e7a9ac10097623047b458803fa9941076fea6429065e990e81406b9ce594a8106e) (cond (Nat.blt j 3) 0x7b6e8ca4131a620a0402e8c4810dcb31804b910c6982c10f40f53a93a20f00fb0fe1213e04d2c12b5d0a982c10f00f10f64b34612641ff0ec27c16512846313f2ef2afcbe653a04be869005214e94ed53a4fb52252e5234e23ba5384744fe4e70f237f0ed1b40f80fb0fe3bdfeca42907b2bf9ac156e7290e8100652030544b32bd4770db931804aa5ce9882813ae0b9730804ce88ec9cc3fc4d83f4a98af76e7996c12b02b7014c52e51ad3d92f93c93813e93d4390d9439c029d094100a76210401d0c9812b40e20e30eca98804dedba6090448802a580c1fec6429051f51e860eca73804032a5d4173a972a047a829c42e54a4a9c643a0528804ee4ad0a3fec620904c5d882812e1464a7c643a0404a94ae4fa4e80b70be0f90f82c3d81fc5ec043a4a84e94e15203a04e74ad4f92a6581c8a9c3a1d0e010b50b30b43330694d287eca6a043b29520100ca65307299482410765218072948424119d2e94a810efdbeca7a043b29d314ac100ec655046012852d52f7b6e94241dbaec5b04029940c1fec5209055a64c52b05b013b90a12bd1f52cd3b11ed3a12dd38938c9d018180ba654807d50c4241a543109049ca550c424107e07f0a42fe00feca507fb2a5a41feca6290501eeb97ca6b04bbc1d036e552010eccb9520904800a964006a50c4241066b94c52b06e7295281edc52090403729541012992c52dd2909550c5942c1060cb96509050e548681061a6521090404794654a1edba62907a9bd52c12720ba6438049cc043c3ee47d47b4b44a84ae006421004010c40c106887fec6a044afb1904241384e9a237654310907950c42410f2988424107e2b0262260010d0f992811c5284188a13607f242a508201373ca9e54b06e7299281b9c654a046bfb729964100c652505d2994a81010b11e10cd1a11b5aa74c62b044b6e5318ac10ea5318ac10f33f13f4011a11a51d11e8fbc33f32a11f6b8ca94a048c8046347c42b4784712a61a50db94380402e50c812f633d2a50dcb438049749652a04ab7a99482413a00e022c0afcbe654a047a0042a2f747146043e43b43c46b27f2210098751047a80319514113cb97c65b0489c2e5d0e011e922807a3e6064ea6542904f887c02e41ec7dc5e47802a0794046b46547142043c2794364244353fe4323f94393ab43a2f12a5dc7fe6b04371d0e010770a51762a217700a962304021d9141076421805f0ba743804029d08c1edba429041c0ee00250c8412b42ad1eecb96429050e58868143a621a042e988601859621a05d65886813b2edba6590570db8518043a652994a81068ca9420905285ba43a04019484c10e654afc5f087c4123ec6520907b1950a411e11ae0108821d4860108754380729d482411bd010d0ff9d5258ac132f1b41f901098f88fe90b0f80fd0db4ea9621090401908481ea62109040259094117700a642504700fec65076dfb1ac1dbaec6b0436dd0e0119d2e98a8123d00fecfacff1088fd48c0fb5098d88fc109cfc4fb0032ea1c10dcb878046e06e42c45f07c0c2e887ba64a0489156c4b3b2a5da410b734d8ce804c83b9ce5086810f40f8731804a944009754104bf3b2a552411791781281601e500ce41d50860100875440499a1ff9968100cd4f9088cefcf808bc684025d08c174ca62a04db0f369120eca94290403be3bf3e032407307e071ea631090442721ba0043101044f421d0c20100edcee0f807ec3c2a4f18ac11b20f900cba6104700efced0ed47e3727f9ac12f40dc974807b2a5d64197ca65a043cf72bf9ac100fa0f90ef8eb8fa4ec86ccdb06d06d442ef85b974a046ec7fea5f98ec132e1be27a2651bf27d26e26626c1e22a100c84f84ec0eb8ebceeceac6c46c078c4f43847ec1b44bc4e43bc9d06ac3dc393aa4c424110cb170ff1c806212f389fc7804d212e54e81009531304a806a45b803723bd2fd3aa3ab3a73b71f70690eb1bf00ea965045ea9320906a4f98ac1fe6210905b1281c9e03c06e45a44b49ec3c403be36b3b13b83b23a73a3 0x46fc59c052e5e35bb5f45b55b85e55a15ee5bd06213e07f37a460428285a0916400eca610471ae56309827f0d3e15cce4b437a16517a17b127017c16d87bc7ed5a4ad405eb5e55ba57952b5b25e05b85a45f157e5b95b543d4367c71651851af1b24251a71a81a93771ac56100ca94507290c42411b34721a31a41a9509e4bdf29d0824132e1ba015f15e979d6b96f89814bc9e55b405ec5265e65e05ad5b35bb46c5795e55b05eb57b5b568032a59c100ca623044f84d0dc10d85f85fc69048c3acd3ccf86fcbc87c643109044d4c9f299082410d38c6d0eb72a5882413673a60cdd0046652033a1e91b0ca6542904ea004645ad5b85be33822997192c10ec643804e94e806b32e58824175ba64a045fc36dd46010169c2d42ec032990c137b129013d95b56f15a16855915a56b56e95f4d885c949bb6a1da4100da980045b85bcfb890b3ca9762907f2a5da411660d9743807b6ff2ac14300fed988054d765fb1ac12600ab0b0013b55d15816c5690f9c70c6c32a5d0a410a216023e42c532016ad6956c55815d55d14f95c95e15e54e53ad0c55e851643e51671681693fd3f633716516616b5282b92741003b2e9410b00a03630a51701a6488e88f01d41d04b08a83f6e160117316e17443223823e17b1b2177276176175323336014f55dd5c88806dd4853f804e757257653c53a56e3333e10a12cf8020e526f1441a45201a50a30a2015c5399684f80a3bf0a02b370e00ca62205498ec005aa5a453253956f56e57f56b3b257e57d4e453742a5734fa3be20ef4ac86c41f8ac44f4cc03e4580fd84f84fc5936faa5e812b21a013b1a11b107e1690631bf06e941a60b04492dd318ac11260db941804ac8bac5c86a420752f92f62fa32d015994c94d15b95a45f41e81edd2e54a8132c2fc2fd322320327015f568d5a14ad2f54c16855e14c94e95b15dcedc4e44e8aa9f0770740753ef3e807632913713813d0a97438044c0025d0c813fb0bc125dcaec6b04af03e81d81941903f0ee41a8f841b1b2710670ff0159d2e549d5915fd5814b15e55a158d598e9d5a8ecc1c8a3254ee3eb4f64be4a400ba970049853d88c8ea21ffa9a81101c84e85d45d0036e5d014ba4ef4ec0fca94e62b052886f44b05a44b4057a52253b52952757453f56d5624b456353e56e3e64b922e3a43ae4f123d0f92a247f12d1301311323bf00874320436e10e010c87438043e1d0e012fc12a12b13006c6da4e94e60fa0f643727d47d0fd32832900a6525044e4fe0ad45845e020e713f2ff0e22f31252fa2e82e300fd14f4df0ba2a79952810ca654804be46a0b8805714ab5384f94fe53253a3f13a512712800a87400402a109c100a862105f0603ba3b306117b2f40062105041ac2e98820143a620a0402988101318620a052a84a4ea9ce994a810d318bbcaf0056153b5344a14ef4fe5675284f44f652e52b52c53c5303e72ed71d4ba4b73b33ac3a03a80fd37b1270e32cc13d1776190fe683ec3f0484784e092f88a85c09b8db1389214bb8aec04ee52b53b53a5640fc0fd16337926d0f4edca42904cc2e3290e812f7014f54dd3c93d958d4ad3ad4913c14d949d1f54b0ddc3e5458029cc841)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x43b5cc60173d962a0406a46b262d6a26b86ea6a06ed6f36bb6e86e75734a807c07d1d3d92981f879cfe8184bd8a9caa0ab48c53f018d8f41d42bd3e42d3fb28c241876a53b0480a1edca53904816b231541a30b05043b654a32b052c406e76e167e6796ac6e46276e26b267c56d6ed67a6ae6b56cbc01d81dccb13ddd2a10b50a36371331342a22a779f06006106220fd12c4fbc4e04e470714f30076534041c40194c8c11ab07164a321a042b01d9042010d964180484324ab43401af9885aa19e19cd9d9ab1ac1b9da99b859d1abd3c17489ec2bc1f699314ec107d7184aa3254f064fa18c04b04b49eda131132201c942e906f07066838db7298c824142eca641090440ea654805298019504c142e015859d83f41d95060142a18724a01af5a9dacdae59d32e5d8e4197ba65a072e5d4e414e25757bfb14ca41ca65329043658c601d96ec5b0612594e81017c199dad99899edaa9ad19dd98c46200fc0fd26a26b53c0d97548047c365fa9ac1204803fc066463f6726626aa5ed6a867c67867466067a6b26b36776b167b6a76ad66626726806726d1f106807b06906a00a764005b70bc52f003ae98c15fb0f70f80a65ac6372ba9ac1ca6432907b2990e410bcfca6429069930cac1ca6310904ec94e0eb43db2a484241ca65439043d61da486c10ba6518043d001d8c4010d973180483adca97439045f72a5cca41ca9763904365d06015364a7ca74109072e58ca414764fa018b59f98ad8fd998ebb2a58ca414a3876ba3b044f36ebb0ec17dd061060062019c59e58a59e19e98fd9b59bd6d18b59d189d8ed9899b88b88bc8d01bc02595141574346dce26cdb8ea6b0436e1d2014a042c7d2ac032a59411b147937d16a0db9748041c109d0a04c49f09d41a436e5460100965120452603bb4bb5204ee854ba3b04e13246528c8681b94c32b043ac066f5a96646386696635c025d0cc122222300a64230489c6ac02a509c100764320402990d4123db96c32b06e5b28ac1edca209058c6882c116e5b28ec1b94ca3b04bac2fceb6506882c1018dd8ab72bb0ec1feca32907fb0c824100a63210402a4c841516320a05d64c868108751080406395735fa5fe62e6376386325e662262d6331ed1ee1f346d3bf0a71a306636046b1741e72605d4d0c3e6136dfa9ac146122f4c6176645dcdd86f0ff72e5082413f6223077017dd78d8d98c18d58d17ed6f95c18ad8a97fd1a87b07b418ccf43c82911a05c47914236287a87ac7c14c4680ef069460bb45222d117ea6410904dcd4e5906813f9018981d2df29928133e017e57c98bd8958998c58916f98ad7e95ad7d97d4f47d07f78ce118d0d0f8c5b06fc5ecedd6811955cc3ea6432904fb8fc4fb11e10e87f4ad8ce0062f5f06295bc62462d6235695f45f346307d70cd91845a86f55b47571345e478c7907a45ecf9d0e4ad4cdcdb47ec062e62d62c5f35b65686236225bd5e15f65bb6285f74ae4621e41e56ccd43a81f11805a46f0c22eb95ca4b0478478879d4a001d950013b200a965704b3216590e814ad115a10cdd0a582c11b826f3a907653180405f00db97580436e54e01363a95310904fa405e45ab6235e85f862153d4a35b05fd5ec5f743707140ca90d44f86c48a91bd0986e46e82fc3dc5b4361d0e013a81b61b71bc22538d3b51233761ec1b100a6545050aa990c424187db95a072e550a411402590c81feca20904682e5328ac1017b978d0c6882c1654a20b04388c65502810e3017a97c11d96fcf80eac5f46945f8da8df405be3b8129 0x1117cc1e56d1db135eb477457972a4c42412652f14a193ba62a04de007fd7f77ec7e71a517913f4a00a54aa5e80ba9548055ac3bb2a54ca4156b01efdfe5f95fa5eb5f85ebc18207e80dca648054987a05bc980984794300a9637045d174a62be1a21a362401ef1ea5f95fc1eb1f99ef9ea9ff419cb16d00a9633057a54b1bd9aa56f6176992815635ad235fca9629072e1d8a412f72640d87318043fb616010f501ed5e89fbdee9fd9fa9fc1ef9ef5edde8defde946fdd2ea4e810db74180418003b698c11630ec0efb7ea65a054c43c16dd6c48c94e91b96d8d9a13698e8173ba62a043dc3adcc60123a72ffca96090407ac7b67e477a7b277977c7e27ed7e07277e17e742c5f71761771b5652857d9885a1e85c1884f586f313e5f057f5ae6356e7244ad6c021a94fd7c07b400ca63404032a4d011ab00a63230402a4c8c1546321a05d524cac153201e91ef1ea9bfddc5efddc9dd1ee9eb5ee4e5ee684d8cf498105f9cb9653904dad08d7b85b45b86b104781340ba6418046e49bc02a5514100a962704bf460ae1a11a20f01a41a5652a30b05bb54a5058c8281419520a04682e570cac101e95e91ec1ec42cc254c860107507606a5242a74ba419530a042f994e882c117301ec5bc9d9ddf5d91ee1ebdd95eadddde85e81eb5eb1ec98e1dac6825d0c4241127305805844a16e95a55e1ac5780cbc8c803b728413f55e00097435051a57a72e5d0a411af17d36836936e164745c13902b461b40616c02994d410f4009654004036614410730ed954804076e7a87a27af73c7707777a47a37a97781780a81205b80ff5720a90aa0ab4fb2eb1ab5a30ad442bdd2e98e810721690a1168743ba2b042c55c41f02cd8c02d028885722d49406e673d73876b7a57a373b7aa7ac7717747a17a67a07737797757391351365b55611750fc3601741626f61f21f33613662ea37f1630fa602943dc3804dcb9d6bd2cc4e0036e5c0153e13e0b972d16e505a0898036e50810664fc483fb6520100ed9840403b65d01fedca0907fb728a410690ed754806e5b282c113c295981f53bc19836e54a012be549620a05486582c1549631a06d8b282c1367fa6310905d76d8a81edbfa6b040729763162145c070714e6754fc194076176e77072873e7796b377776d7737265a20ad2b412516132d32e3332b736c1244a052e12212357c52c12c0a76fb13cedca329044d47cd44ea0db9738049ac38839401d50c810087540044ac4b01b424e15c073d77373c72376376873906b13c1271311ef62b62dfa6532906994c824100fa96507b27e9ac12435d4c601705c4aac3b61d20100d87420655328ec1edfa98a043fb5d201d7ec95a04073c73d749531a040254c4814af23246512406a12001795ce9cb1ce5cfcc6ceedca5090772bb16c1274621a50b06506942c1b96c52b04ef12a407386ec6ee73f7287277337395bf135128615a1b087540805c0ed854804d214891b946a33ae0d2bd4844437652a0406f07355bb72f0a5cb9652907fb6596410a2076520805f2697ae4f14ac101b8dbddcadca9bf8025d4cc1b95ca3b049c14954a20b0460ed2175b685db93a0406f96be6f272572b6fa07985d963a043ad8c6942c15b2edba20907fb294241753ba2b06e5b296c14f047da6531090406e86637226b86ee7277207236fc7296f06fd6f16ea6b66f24be0b20b3754b12f14c89902d42d07f50c01d03c81dc36dd52012bc2bd2fb0780f04eb0a2b9ca65a06df2996810d87548051c42dc9850c00361d8c1d87ea6b051ad52588681549321a05397e988424100a62130772884241b93ca2b061f6e4e8184db93a059843fb61201fedba0907b5fe9ac1ed9fa6b05cc6e82c1) (cond (Nat.blt j 7) 0x15aa060edc882e1c8601060d528569d5bea1f18ac1873a62b055b36fb2a281060d518c18360018ed0648c18e0063c418bc062f818f2063b818b60649dda1bb5ed8182e2b506d0619c186b062a9fa818ac77e762062ade909cd3f7fb18ca41a65c63b0403298cc1984c63b050e418ac6e5fe6543905790fcf6d398ec100db840048a4572ddbec98a057e01d01890e403b29c8100ca971040063c418e50639818fc062cc18e3063cc18e76be6affec653904a9dcf979836e102010b26e96be849620a042c8186177e3f846fb83c62b05c84360c860173473700d8534059d8ec95a0654f18ac167f76ef65310904cb8c753a055d81b17ecfa003b29dc162fd8ea73a05cc6982c100187f062d0187d063b818e10628c18b87700639018ea062e418b706295fd540f507c76a0a50a40a348d77d6b476b6b05b90a60db84280526b1340361d0017713ec0bb1a532e4340a5849652a051841da5ee98a8153ba62a06125d4e81849721a05d87b5c842417a60db53180654f5cac100db956040063901871062d418e2062e018be062b418792ac07973173e181dc1e0186b47827a27b0c1c9c9da90c901e8f8a125cc6810018a6061bc18b3062d818e000cb97307fb25da4173a00db98405f90300db84204400187e061a818b2062ec18a2328fedca6904c9578c0061b018670628018bb062e418af73b061fc1868061b818a40677e02a31a006400d8744041bdc9c1b91b89c018243203213260614ae57a6b72402e1504167adb5e64b051e4036e1401859431a06165cc6810bf3b3d8ec94a04ec650f18ac10018b006299cc9fb0183a061dc187b061d89e85ddc3b763f3e679b0676ff0666fa7ac0054321059dfd950ca4152b1fc00a975704c6b93e700ea97506a7b29681a9eca7a069d798ec100ca75104eec7f65b059a0e99d0f18ac1a75c62b06a7b1d281439752a05fd40060c49b3a9fd96c11367b29e813bc743a62b04710600182d061a4c268ca74329054bb6fa9d28109753180436d0c60163b43ba62a058dc0061e81878d87ec6b04b9828c794963f77300186c060f418761bc425633fec652905a86a5fb1ac1001826061d41821060901834061b0186f060e4186a060e81836060881873060f5bd41869060f88f5efcaecaf12d07947f99f99fc3a9977a2212893b06e21e62a300eca63055ed5d8db4af4afcb80b847d111c7c066380d84318044e363a9928107c85d974a05dad8dc6f72e5d4a411b46e237601fec18667fc061b4182e060e1bbc18690618c1837060881824060d86fe5ee98e811ea6ced32e5d8a4136b2ad1b06731ef3a8cb97609047d41e86d9abd8b01f02e9be436e106011721af6e6849621a0763a996810d97528054c4ef1485d82c185ba62a0436148601001862060f9fb8182d7f7060e0182c1a766a1e637f00a7637046e45ff29cc4241859631a046f508ae5f14ec1cb9732905881e95af0021d0c416351a06f31aa01fb8183d7e97fc7ec060d1fa818376bd060941822665060c018240608418320609818310b21e61e747c6676661ad2257a72a32a40a94f1388d85c96bd98c4904cc6fcd9048b294c4241620974a53b0475627621ac0f8dcafe5b057acecbf94842415365f92b4dcae52b064c6942c1129632a50b04c892f44e95fd4d407f47e1060bc18297fe6b506091f91fd9f88183537b317650a041886909abf2a5964127e27f0988018dc13a13100182c06099ac9fec3e43ec6d06a298f14ac117936217a01f85ef0182706090182a7f576a7bf6b0060c1ef5fc5fe11bd8e86e46e87e01f13918e59901f48ac295de89d89dc1b4edc1914dd2450cc2f0b22626ca65c53b07f2994a41a65c32b0402994cc107a17300a9537045b0365952012756e36ad276008543604362f7ab1aed96ec3b04ba07a81845a1cd55c407fb0608418261a915af807e57eb7607fd7ff7b37ee7ef7fa06081fb47bc7b86bc6c01ed8bd8e81cc885a1c3fc852d0721761645e9572060 0x17a81ff731001975066e419730679019e3066b419ac065dc1970066a41971066f419e2066a019b8066f818fe170317bc79c1edbac780433f20b0bf060a4192e42a42b5783ac37a06598691fc02f569457ee5b943016f1b3063a5bb1cd99ad9b1cb5098333672c7a5425424060b04d0cad3e1e9d505882c172f001973065b819e0066dc19a7065c419e20678419a6066ac19aa065d418fc16e297b42f47941e5ba46fa1da4c6c133c1480658c2e9fb5fac5b018e666872a3a9064ad09d0a003fb694142c1af73200c653105b9fa98c8241326061ade8818396ee06098bf9e846f1ca80066c819a2065b019a50746e4eca632907b2a58e41064f40065f4197b066ac1967066e0e890ad999db4193a624060d1fd40065a819b9066dc197a0659819b3065f819a1060e419a27fe56d3a136f0648cdc0196022c7a6063fd93dd14fb5dbc4336ca9760905084cd96d4d90182500feca605fc998c193a7e17e542921de1dec18b127c77d060f58e4182a57d060a40065e819a9065f8df818f5062ed881bf9d9dde9dd80066d41962065e819aa7bd064fc1964065f0196c065f819797fa6bc314bdf9dbc57add895a15c8029d80c14aa67467a5f606085fb597f50818b906a6fc00193d065f019a6065ec18ed31ba60a051d4029d88c17b87ec0e131d89d8dd9212e5ce81771cb3e62b05dcc18a900b432105ebddd032d08601cbea94a041832060a80064e01933065fc197c065b019ab066a41970064d419a07b3064e8197206588197406599dd8182542e0eb73e064ad8ddab96a1abdac9ac3b729da417bc6e65e000ec975055991fd7adf8b1cf98ac17e9b8ca93a06e329ce816e70b6732a60b051c6e31cc6811a10db810806064c82810019a15353693373380e5ee992810b100197f0659dffc1963065e41934065a01964065d0197d064b1db018e553336733533600ba644047c402e5d1812c988806288ca438418bb062fc19207f27337e01277ea12b063c42e50c6010da8d1c1eb92d0489df59cc4876faa52810019780649819290658c18f04b32f8ca94329057eded1ffd1ddcfd1d81873063ae176a5281d8eca4a0468407f6064e8196a065c01965065ac193b0649419370648c1969065d8193f23b23d7631e917b1e07666bec97432905b9d9f4ed54a018b715cd078de9cfe9ce19f1ce85f1c8cf809b9a94186f73685db74a05c985f85f0547217d00193b0659819370659c196d065881922064f019340648019737600a63218045ddedcce9ffdcd81a9cc887627230b567a17a6a214ecbfb258a4117846f3bc17a278d8ec97a043e25d318ec1068001923064d4192d7ee064dc18fd064bc18fb065b9ecc2c449019843361ba0fa6c61253f3b87ec6b05384f616e0913a062b7fa99424117f72f3b72682730f4001933064c01960064f9cbc18ba672edca63905ce9ca818716fb001969065a018a3064c419307e9064c81938063e0193c064a818f60658c190c86019876439053f10f8eac695f062d86cd72f150fb0d89dedcadfd0d5244935e184db73a0436dcc601a96310904aea5d318ac11300628d9cdc8ffb194241fec9609045d08e9bcae3b25e813ab6ee6270feb84804998361d4e01feb96090763ae5e810018750648818ff76f5620e74af3725b74386a4168419620a046b58d803a98cc152a530cac100ec6370502f91790018fe063fd3cc59c018c8401061ecaadc88006384192e063f418bc0649c18fc063a418e30628c681be3fb6e5a41061c418b4062d81873062d4c061d0e7236f37206e4601d8187913c060e9923a46c430d8eca7a0418ab0018e2061ac1922063d81931064a0192b063e81924063e018be063e418e0765009742504187a07273b775db8ec6b04186d061c4183e7be523721960b04186e))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x418e906ac03ac2a9b901967065dc1978065e81981a230668818ea06990192554e068c018a5068b90ac1a2b067c1c9ddbaa1f196c15f4987c65b046d86fc4060c8197c6f16f0064d4de6e3725681ec9532904006ad81a6d069a41aa0063901aa106a941ab10689818e7067e819aa064c2a1f996c1064c419fa060cc79c19fb060d3aa7d96c106789e8803aa5541dcfea8a05effa94c42416fcdcae65b061f294e8100193406ac81aae067b81a67069a41ab306984807d6b76419f6854962b0419f1064a018bc065d19668063d818fe065d59882066b01921065fc19a2066840068fc1a3e069ed8902e150e01065fee369968100e654507b6990a41065e17e8006a801a64064b41aa70679c1a75069d01a62069d81aac068e81d9366248036e59410a70a8067a818e5065b419ee6af6a743650196c0ac063b419f9065bb6e7e9ac1db9fc6b076e7f9ac1067d41c419f83aafc6210905fedbabb6e50a41063a88b552e98a8152f2019f95f8b8c943a061e550e810db54380725398ac1954c62b076fb25681001a2c0698c19f3124065e089019f10628150e58ac1dbeca4a057fc9f1d940069bc18fc066d81a6d069901a70069d81a2f069c41a61068ac1a6b068f41a29069ec1a65065064c81933064d401d9518163063567e676067ec6f5094036e1c810db8738041e419e6066881e819e8717f4036e5101492e18acce50c41836065c47f41965761cb8532904b3ed062a5df92ac9f849d3899216ac1824c654329041835879531a043614c60195ba63a0763b1968117c5ae067de55318ec1001a6f069901a6a063c01a37067f41a314ac00ca6550419313363385765a057757e43ba52a040067f01a32069b01a62068d01a610699c18ed3f8b8ca65a05dce9950ca4100dca2504192cedc210904cc0031484c156f0019a10699819fc068b819f6068b01a30068f019b33c18aa4f000cb845044621a20b056e4fc0c76c4663ff1eab43ca2b040065f41a2c067c81a24067c01a321e90619212e98a811e75e40d842180419b4c943109052cc9cdbb12ac4803fb61e011ac001978068bc1a27068c81a38068941a3d066a81929cb943290652e98a81879431a050f1fe6e329928147a5ae879621a040068b01a21068c81a37065c81a290c5e9f6019330669195f200b964505b4210019e0068ac1a30068d019ff068a419fb067a41a35067f819700678c183e2dcf42b41974065e01937060fc18ab064c4500b875204181c062b5d841860062ad0b030668819672419a4065ac18fd426423db9e64b059a818310019f8068c41a2d0678019e80679819f70689819fb068c819fc065d41934064b9e065c418a80b875380418aa062a01876061c99060f418e3061f41875062fc18ad76200b85400418b87390dcb5480418e51a3b5ca73a041939ea731090419360019f2068b019f50659c1a22060d419f4734065e8193f065f019633fe3fb063c0183f6634b35ea66f001a21066ec19f4067c019fd0688c1a26066e419e1068ac1966067cc1932680261d041065e0197a532a5d5241065a4916cedb864904036e19410fa065a819293421908601edb64290418690648402e9918106489d65086815e347767e065e01872065dae372928100193c0688419b1067ac90db87180418fc065b61e58c681ca964290402a59141316420a057800067d819e5066b419fb066a4193a063f4193c063dc19240ba87580436e1d6010648c3c5acea1f192c10019f7066f019a5067c81932066ac02e61c415a26ff3f2061b802e1d501465a97c64b0418f6065e14dd086816ad061a8fac00679019ea067b419f3066a019bb0669819a4066dc19f1066f019a0009763304ee8df1d6e1d2810075437044cbb6e182410e100b875604193000876030418380619418300618c187a061a1bf42ea15201061cdbd151d8c6815e8065c038aa1718ec1001923066f819ae066c81978061a419e70678819e9066f419e3066b41976066a819b1067a15f55f968c5d5ff511ec5f40a00b56f05a61e522924d90d40636d7ef006432104bf4d9ccafb6dd8e4136c061d02fc891bbd29d5b888018f43ad73042908ef018e242833f33c36136a0019ae0679819a7065cc192006199fb0dacdb0becbf17a424221ba3273a87300019ad4f9 0x42b8481df5cbdcd1937d00a6325040299084130b774065dc1ae577c06b9c193b2819a12148dacc187f66c422634111b81a3a12e06a069c5add5e5bf01aa106af9fa43664061a64c6882c157d531001b6a06cfc1b6b66047a57e530001b6906cf91a7fb294a4133e643a52b058fc1b18f50c6942c1001b7106d881b3906cc81afe06dc02944775064d05401c81af3066d81cd6b3f298ca414e85bb068c96f0cfc006dbc1afc06d801b3706aa41b3806bec1b6e0a309dcc19320ce77207006bc419b4071065edde9bf86c1a9d2dc1a315bb07433e001b3608d06f06bc0288be8698197a06b6a6001afa06cd41aa706cd81afc06db01b6b06db41b3206d801b6206d841b67065d41b3c31dc01ac1b81aef17c0a1066c895352f93f91a500eca600419780697771af060d53de61f29ac16a6065b819750076312041871061bc19f0063ec18fd06694fcc18e00659819347a177c1027e7064b5dec192f7f17b2062cc006ce01971067a41b3177b2f56f84aa7af0688818b3975ca3b0418b177b772001b6606cbc19f9062e41aad77aec97329040069fc1b3906cfc1b64768079769064a02063e0192f063e81a276f40019e4069f81b3e06ce01b6306cb01b6406cb41941ab106acc1e1d803a9be5bf81967195fd2db150c4241700067881b6106ca81aff06cd81b3c06307634b062d99d9864506abda068901ab1bafec5a04192bec543290418f3b87c54b04006cf01b3e066f81b3106cc81b3806c981b2306c9c76723ac076530804014c40411c1c0192906a89490ba05d0ebfa9944241676064f86fd0dd946810678018eb063b46fc18fa064d81924063f86950e594a816e1063d01963065bc19ac065d019ab0019b806b801a7206cd81b3806cac1b2c06cc81b2006bf41b2106b94306c065f5df0192511cedecc2f895202e43e41704ee3e36e7060859cc193b77f006543705aa418f9066f418e8063a819ba063dc1933063ec68818770688caa019b5063f01961063d8ad418f32bd2b72bc2ba0019b6069c01b2a06cd01b3606ca41afe06cc01ae306bfc1a8197b77a0648c3721ce010bb6ea2864fd2e13e116d44f80ea127fe670064e1df018e2561064a59b418f7066ec18e6430066e1da818f542e063e56eb6fb25e812a5069d803fb2541061cc187be97f65b0418f7dbe974a0418f02b6063b4adc0066c01a6a06af41b2a06be41b2406c942d9b95ba9ccd106472c7344e44e7063cc953437e6bfa654209055ac02594c01064dc37298e01214a5ac57a57e54c1ff94d14cd39c006cac1aed06ae41b26066b01b2006bd5b9818018a066000a65370402950d4119c9a1ee95281067ad3818dd8e0fc019ea0964318054b190a942c13f06ab634638b9ca63a059997c9fdc006c941af806bb419a5653b4ac44f4192800eca620418b563c0639018bf063a0fa4006bac406a942e8c860133a00ba63404006bc41ae8066801b2006bd01afa06b841aad068e81aff50196500db9800528418e8064950d019234a433c062c96fffb6e8e4156a11c844e90c419e02f52aa136fea65390767b29a81634001a3506a8c1afb06af01aaa06be41af506bd01aa806be81abf06b8c1aef47d064844d41a7c43e4f600a963504e47f5ba3334e053c7fb876a43b07b6e90e41876ba4b07b6e8c24100a4303041d90c201cb9643905aa00290c8c1065fd1e11f818bb063d818a56f2067b54cc1836cb95439052e190a8c2c14a047d56b519420a05464c828147f4b0001a7a06ad81abe065b41aed069f01ae706b841ae206ac81aec06ac41ab50f7372e58c64146e00b9635041a6c4a71b7063c72e4c424122c56f6a73ff876943b04024c84014720ef0e8328325875921b0419a9067d52ad4a4c872e4c824136f7ed0e61d50e41060a4197216d001964067f81ab806af81ae306a0754108059e0c959f61e5906810019fb06aec1a7406aa41a76069c81ae0069b81aaa) (cond (Nat.blt j 11) 0x106dc01bf2060901b78064c01bb506ae57b41aaa001bfb071a01c6c071b81c6106ea01c32070d81c37070cc3d45bc1bf027d1a206b711181bb0069dc1a24158d8a981a71067fc1a20081a2f06ad81b68060ec1a34065d81a32068b8afc1879069e8ac4a901a78069941aa40c1aeb069800071ac1c30071b41ba7071841c6706fe81c35070d81c32070801c31118d45069d9b401a839c5981b641a10e81770f416e27c63e624068941afa061e01a7706ba0197d2a3069901975639ea974390401d90481068f40070f81c6406fdc1c69070c82069cc19d80e416316b17e061981bb763b06ee40070b01c31071a41c3c070b41c32070f41c6306fd81c2a070f973019838c5885f43c03903945a9990e065e5cd4036e4c8106d881af50054312040250c48100d94350402e50d4100db94606176e52813e71ef3e8069d01a65067cc19f40688c192c6330ec067dcfb94d57f0a843ba2b047f83b61d6013eed8ecb4a040070f01c3206fcc5c9de6e5f292c1275233001bff070d81c24070c41c3c070941c2f070c19282d84d45c038c2dc2e04f57a18dc36e5ca01060ec196b62f06cd41ae85e811fd10e14fc1a6d5f5068f84d97d819ed0638c19fc6220d87518058ac73e6161f6e52811fd001bfb070c81c2006dc81c2d070b02fc4e4196806b955182c84c45b02cc2d00250c941063e88d01a6b5fe060cd4650c281a6432090590e882c11675ee538001bfb06f881bbd070801ab3070c41be0070b41b6d0709c1c28404c52f0aa81b390ba13406ed41afb72906416eeedca439040329d10100ca944041a1700a74130402a504c10ba4218041a40310c5010075413040250c4012ac225b64c41b040150c4016802990cc10064310057f9d803f81bac481b263819ea6206f14f1222417b16c84e04dd1064001bb106fb41a2c4c5dcafe4b046fe43109076e790ec1001be906fd41bfe06fd01bfa06ffc1be813406a7fc4dcecf00b9734058801e41b81b2806d94006f981be206ff01be7069f81bf206fcc4c81a1fe917395f90a500765420402995041edca54904ab9ca53a043d419f90f84a30fb06df126b64c03290dc1558ca902c1531a40b054061fd7c045be066f138ee5710ec15a3129128b93c42b054001bf306ef03d44a01aab066dc1aad653a42b04006ed81bf106fc01bf206f941ba5069c81b7f06cb01bba06de81bec06f9c1be606eedd841e5c00875410661504241005421005bd848dfafb7299241067c419a072998741090401d084010b972180419ea0ec4f2e5906417a406bac191ce1795ad91d3b72902416a500dca4505e940258c48100a9403058c6902c100a9423047a1cc6502c1066c019a51e0edc420904fac1a65061aee5b10ac1753a42b041b3d00a6203055e440668978594a902c114c6548281001af606ec1e9419a1009752104cb95ca2b056d8006e881bb706bcc1bae0ed0ded56e8025d90c106abd5b0367414006e801bab06ed41b6406ec43ad5fc7bd0841a246f2563068b01af5001baa06ed01b6306ec01bb506dfd5b1c895fb72990a416f043f067c01af7066f81ae72c19ff001bae06ea01b7d06ecc1b7c383a002e5cd41155edebd6d0206af01af9001b7606dec1b7506cfc1bac06e981aec6447607b25a60e657a066c5bc5eb96ccd38c2c032e88c11819ba5ac7355ad063bd6dc1976539421a04006dcc1b783f90074313041ab3a97310904006ce41bac06dbc1ba606e801ae606cfc1b7106dd41b70181aa30e04c7202d819f15626f85a357406593a99082410db853804e066d2152e8ac1066fc1929062c4196e0639c006cdc1b3206dac1ae206df41b7c06dc01b3506e881b3b06dc41b6d06db2e5b292c1069f82ece00cba43061d6e92c10ca4218047ec1aaa00ca924040329c90153c00a420304029c80c100a9203050c5c82c156672c77a008754605df55f95c55d01a20081abf066983ac1935063f419a70658819b3062f418a5001b65577578062e94c6482c1065800067e81ab406cf81b2706ca41b7806cfc1b7406de41b6206d8c1b6e06dbc1ec1afc 0x106dc002e1c081070fc1b39879420a04bd5ecc196f001881d2b071981a41c01cfd06fb89fb2a7992c108192e32a33046d001cbd072dc1b81cf1074a41a09e0025508c106ec018a906fdc19a33292f1001f1e06b0749c1cf0079073b01cfd060073c41881981c6206c06dd5bc01c3a06dc81bea7ec3c1c6e531072801b2f068c0307081d801a66063d0192b064b018ef87dc65a040701e81cef069074941cf9073b81c60073a81a81cc1dc1901801b736ee070e01b707ea354bc1be8061e1406cde1f71928106adc18e906ea01a65063c41928064a41aaf06a8c1aaa081a78063e418fe001981cb1062073b41cf9073e01c777f3069c818a806adc27f00728419f5071fc18a3001cf7073b019d3b93c62b041ae07ff001ce55c191f072d81959068072d01d20072b81ce2073a41d41c3b073d418c1cea06db9ba41c33070dc1be3071d01c71062bdf9610a582c12c19e1ed64209042e10860106f981be7071a88dbae64b076e3992c126e070ccba43c4bf018bddbae65b05bd96945ee1ee90e81062f87c8bdc1c3a5ed06df550a982c173b5225ee063f01a6a875d64b041abd0699c1a706f401906b070c41cf6072a1a3c1ceb6c1aff062072fc1901a15441cbc073d41cbb073801b646bf066e01c6a0719e50a982c1071881c3f2fe06195dbc025084010ba9218041c260c74218041bbd069d61e990e81b9c643a0418e50649c1a27065f018ea067e018eeeca9209041b21070bdcc6482c106fdc0401cb7072941b2700f072d01ca6821960b0405c1c7a00a9653040581c230a64218040501c7600a9643040501cad374013071cd3a40501c72061d804c1c6c332013071ac029d84c1013071b9ed40481c6832b012071f81c6a062cc0441c7d071a76eba5ac100f071dc3bafed6a040341c65071e7fb6e9a4100b0728c18e600a071d81c62061d40241c7507187b6e99241007071cc1c3fedba639040141c71070f5fe80101c70070f3b6e98641002071b81c3a7a2001c74071c41c7b072941ca6071f41caa072b01c70070e41c6d06cb01be61e01ad070b84cc2c1f066cdb88b901aab159d41ab5439070b0193808186151e1b62819b40619127b30e92a96ee3cb30d068e81a39069bc1a71380071f01c60071cc1c70071e81cab072941caa071b01c38072a41c74071fc406ad06fde066c9b84b8c18a71ac06fe01bfa5fd6c4c8a8418ab06bc06b57061958fd7fdb91806e9818636f67fa6bd6f75e85f809a067a41a70678068ada9dab80071f81c734f797ba43a041af3625001c3d0729c1c70071dc1c35070c01c7c071e41be2071a41c6d072986f1b066bdaf8b8018a41a906fd41bf75fa27e141b2272bcb97649041c27eca974904183b4c1932a64c62b041a3d6e806abd0c00070b01c6c071a41c73071a01ca4070cc1c31071941b2406ef86e17066adae8af01aa312b0a81a50709819a54d27293c183906decc246b88005421204192e060ec97aa0e02a06e51bfb108241a63c42b0699710ac1068b81a2d0698d4d908681069900070fc1c2b071b41c7d071981c7e070981bb8070b41c630719c1afe4419a506dd7b2a592411b1065f81832ca8764904192717d6b22b406fa41beb1a6dbaec4b07fb10ca41060c84841f8019508c1067e59c829a99710ec163f5f2516420a040070ac1c3e070ec1c65071d81c70071d41c3f071a841aa24197d6ac2ae061c85dc1be306f957a03f49b01876987642904182f6ae0764318041b6f066c9f8c1a39660661067d19c19dc0071c81c3b070e01c62070801c6d06eb469c6065e9aa4aac186f17406f801be25e50c40fa06ed41b7406fd81b6a066c41934060fc00709c1c37071841c36071c01bff071b01bac071c41c3a070ec6985065e5aa0aa8186e17306efc1be15e400ca6450403299041266065e19adaff2a5d9241)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x40077e01e3e075bc0077c81e3d4bf001e65077d01ce1001e64078e81c31001e6306cf00079881a61001e63077c01ca8001e3506fd00077a402e9d581001e2306d9c0077c419e900699d900078bc1bed001e2e070bc00778802e9d181001dfc074f40077a01da1001deb42c001df9634001dbc06abc0076ec02e9cd81001df5075c00077d01da0001e23cb97439040077c41da4001e21edca52904016e5b4001dfeedc6529040076d0e84013e16a063f4013d077e81cfd001df96ad0059c4fd3f0013e077dc1da6004f40318c9410058c1aac004e80194c9c1001df03e0004fc1ab4001dbe073f80076f42f80076f01af4001dbb075cc0129070dc0075f41d36004d1dbc012d2ec0049836e08601001d780ba721804012e0076210040074983bc0074943e400749025d08601001d2206ff000748401d08481001cff1fa001cfe070b00076ac328c8601001da92e0001da806bd800769d39c0076981ce9001da509732180400768c1d21001da20073210040076817f80075fc1c3a001d7e071bc0075f41ba4001d7c06de00075ec1d22001d7a070fc00f5062b80076941d2b003cc1975001da2778003941b2f003c03901a6d0038c019080c1003941b7f003903b01a2c001d70ec93109040075b81a65001d6d0e8074a40075a819e5001d690e9ed621090400759c39019fa001cb900421060400ba074c01d7d074a81cb70ee0f1075981d6206e943a01d705c1bb106ec1d95cc01be206fe01a662c02a50dc100a7437052ac1bb64c1aa2061bc1ca2066c41b2c081a76066c818b306cb800b0072d03ac1d3e0b7074fc3941ba20749c2fc1d6306fe82d81aa1066c08501bae06eb41aa206aa9d881aec7f26731003a595c147606dcc1c36068fc03aa54816b906db8d06b881ae1001d2a074f03882cc1d6c072c43a01d3b0b4074901d380eb075802d41d3f0bb074f81d6b075a9106eac1baa069fc1aa767073f72a069f81b7c073ec8071f81b28153dc1b3b06ae01bf207d18710206b801b6e067cc1ca43019f1076070c41ab906dac00ea0748c1d750b30e77ef541a60b05fc01ae1061901c2c06bf4006df02fc1d69075a01d35074f01d3d0e50e80b00748402a5d04173b4f306cdc1e612e94e81531a60b05c901b76073d6e5318ec10669802a551810ba541804306add5edf9dfa4183d066a81af906ae01aa306d936e798ec1002dc2a02a81d34075842c01d33075802f43801d3f06dc41cf074a321a0419e7071e18957d019e563806bd81a81af306a82dd718ec106cf800a50ad0c5065c8ec118aa5318ec1002901d6607d074bc2e01cf4074a01cb4070a41cb6070cd50e98ac106c23e001cf8071fc1d290a2075901ec1d2d073c81d2606f801bad068a1d06de55901cb20709c032a5541072cf2950ca41070bc8ec1a4007c073a81d26074a81c7c0a606da82b41d610780749c1cef0748c1a6323b063e89ac02e9d101072c819418f817e0a43218041b3d06dd019f9064d0197607088da019eb0699c300a5433041c2b237065001d3c071e01d3d07807488193b06998cec1c370954318041c38064f9c902ea5460126e001f81f41b81d3a0710738c1d24073b82a01d23073fc1d41e41c7507f074c01cc1ce8073f01d2006d8c2981ba8072b80210c441722063a01caa0087413041c6b06fec5b818ab16f641ba306dd04068e92063c5d1760708c1a2a06873006bc81cb556206ef01a61069e41925064f0193d06480029508c1482e950e01070bdd060c81aaa068f8196d002a81cfa06c079070073fc1cfe0780a106cf81d290690738c1cfb074d41d01cfd06e8dbf81c6806e801bf8062a01ca907299fe818a50043214041930070f41c3e070fcac81bfff643109041c3f541960b048068e81969dcaf64b06df290e817ee0dcb70804372dc601 0x42177197d01c7b06fdc7c06a81c732380c5a819af00ab59b07d41805f41de4068067881ab3065d1d650c6810a7066b48dc5a002ab1f31eb06d06df82174781de206606780197213d4f8066b00a95c64b057bc7ac6953d84ec19aa006801f41cab27c1fb066a84a42986901f89982c47ac8bc8171184ec1f3a13d7782280f87418041d2a073808e84239088b01cf20798c1be6001e418ac074b2a5718ec113b1ab008dc7fc1ca406e6c9b42e48a489c1dc1c81d2a06be84e80066942b08a818290e317b088f84c84cddcc1d260fc161071c08b589000e21e8066905e81beb0fa0fb2227e51a16ff07cd41c261a01736ab0019a30aa2281f407f17d127122173505c41ee21a00fa0ba245a43a418b4141d2413113623c23a23907c00e6525041aa6073f17606809a42edfcf28f58ac1b75ca3b04f003d82d86d84ec8a0323322f070d01cb607806a8c2222074841c01d230028c1db0354003d02d018c1c7b1f5489902d82072d01d81aa14cc06e0a2074841cff002b440af1f51ff1fd781b41a01d2006bc04c00065ec2888807b01dc5ac1eba1780f2304f9ffc1bea00ea935041d6506ba81cb012d073ec1cb122afea320905d1ef00c84bb94c802ec57d00bad6b402ea5bb00bdd9f002e52e92fc2f806e9002fb074c802ec077d002f3076c01bbe001f682fcdbafe6b04007dd01dad06edc007d941f312aa001f30069c8007dd81b2f001f6207cb8a94007cb55b4007dcc1d7d001f2b2a3001f71b97c64b04007dea61f192c1001f6d073a002b207ddc1e73001f24db9ea3b04007dab72b98ec1001f3407c836eb98ec1001efe225001f64060f4007d8ee5f18ec1001f61b95c63b04007cfc7f002b90758802b8074e402a507d9c1dff00a901f6607ad002a307be41de100a881c75001f38b97c62b04007cdae5718ac1001f3423f00ac25d698ac100ab81d7000ab41d6300ab01ce600aadd4e98ac100aa41d3900aa1adc027407cd41e60009cc1ee8075e40272071d0027107ba01d76009c01c7a009bd2d0026f073d802a1974a61b0402a1972a60b04027f0729c027e752a60b04027c070fc027b5a3009e94ca982c1009e10ca982c1001eeb2760718c007ba89d58c4007ba49d06c0007b989cdc86982c1008fc1eb21fe008f818f4001ee423d078ec007b848f17b4007b888f01d71001ee123b07594007b801cb6001eb706e88007a897b0007ae41ea1073fc007a80196b001ee6b9ca75a040073e373fa9281001e7b472001e7a573001ee0b9ca74a04007ab81ce9001e7185ba74a0401fd07b981da9001eba2ed001eb9b9c653a04007a9c1bf1001ea606efc0079a616e9ce81001e6784ba73a040079c97d001f207aec1d6e001e701f10609401f0070b00079850ee9ca810088e5e994a81007ac1a3c001d34779001eb2479001e655fd001e64859721a0400799179c01ec07ab51d801eb079801a6b007a81e61663007a41b27001de407aa41df6001de34a6001e70078f6124c8681001e6e076cc0079b5e9401e3547621a040079a81d37007ca52988281006f546588281006ed5900079946e81df9001e642bf006e505d88281001e611b7065d80079801ce9001e226e1001e66077d40079956d80078e01c7d001e3706de4007994032e5d41001df7063c80079841a69001df506db801b00698001b6071c00077e419a3) (cond (Nat.blt j 15) 0x46bc1b601f91fa2e513301454b80afc40c8888b08a4d272129073b01aee0db9408041e25247c8b88044f22e32a17c26f0103932bd1b62732be2622bf12b27900a974704025d048114bbc41fd0dca748048a85e09ac990af43b07d06c41e64a75c63b047a48e4020e30ae0bb078018211ad16b27e27c1b126e2ba12622126a2632bc0fd0ea1f22af1af079881b2a107a09a01ba72380fc1322b400d24b2b71b026d2b912526a06f943f03a4ab86badcf18ac12372a9107e088899831ab1a816916316806cd44a81d6807981525cc68106e905dc3e44bcac4010322c7fd346e45a401491832b31ac26906f843946a85b8998bf4898f0f82aa2b5121074bc1b3f22307efc6a0699ea4ac17cc8a8e340089d00147c40107bc0147c80107cc00c7e80087e80408c91d0a949e89c45809ac5904f84c0afcaec1987f09b49a60ee5ca8127f1cab0aa83e068c5fc1d26072d08881e6b7a085b973a06e329ca810b51ff2a57641f4078d47a82e07e01cbdd8eca5a045fa94f18ac11610ba53180402fd251b49c402e5c88100b742505ae5ae87f01fa92682b613722943b972a041fa6943a72b05ee059859c7c07bc7887b02b10f29ca812b00dc43180690f98ac116100bd492a52a41421342680e91662e9079809f43e01f282f311ad0fa82e0a8c2bc2c42c01fa3077881afb12c27f0f006b007dc99448801d080c10078422a12f223a1310fb2652621632e6078f43d41f252f00a2076fdac42d42b81a01f64004bc980a80a84ab4bc48e5307af113c3942c48c86e89e4407d8c1e280a70a51e007bac1d30b8dc64a048ec94109049e8842117723307ce41c3807cf4012c23d07ae43889d85886ed78c2a15e82ad8a01ec5fc5ec9ecaa44079004b8bb48d511ba6fb3cd22e1f71e912d07cbcb1b6203d48b41e750087436042b178458030788c2995e02a58981e45e45d0a9c8aed0f18ac1076003c81e720a007e1b91b007b901d29b8dc94a07b250ca411706a707cc87f1c6508281004981f280eb26316526f26e0bc0ba07ad87a88e41f2f07abc19aa0b917617b1ad07526b2a10ec6be070bdbd43fb25e0122912b279564077e41ec1e6df724e8107ab800c7b448c1f250e82601b5076083ac9ac2dc1f2c07ab019a71731781e312a27b07ca41c3e001d46d06bc8a89a41e6a077e41b7e07f0e55fc16a008a42cc02a5d1412680e82200e3079a18985a06a57e81cc1f41df7007907881c44fc21a806d07abc1e7f0b2071ec9907ec01e307013e0668849419a41e11b107106a07ab81e7e0b1079d898c1df200af46d4f1e21e022e0668cd077a45859f0c0b2206986c01c032640e80e707a8c3801e7d1e30bc0b9078c86841d670ed075079d50ee54a8112a77b006cc8804ec2666078c06e83d59c000b900a9735048e42079e45c81dea079c03b09ac8d028c00a900a9755048f02dc1deb0748c1bc013a1ae1ad1c9c4595e98323d1326610f0a97c63b058d87b400bf079e81e740b3071c32a5d4a41078a08fc5dc02b200b9744059c06d08e81ee50b90b40708c1e391aa06eb01b6d13fa97c62b049ac02af2a807cf45f47dc823807b88ab42e07bc010c80c1071070066c17c03fc9b42c439d9b44 0x1003081d01b2e003305a000c90640032af00335406500226400223c00206c06e94006b141a503c206e10e26423a2686c6d8ad0aa4beca888bc6d44a81ea2060bc8a01809e00147c00141b09ec01458c014bcc010bcc00cbcc008bcc0063061207066241904388c81b7c2601ae27e2a12f327a12713522c22812226e009732604ab81b6e265069aa9f194e8137f16b1ab1b9079981f7b585c89b8009d071840087cc00cbfc00dd1e70027c4e406d969e609188a81b742381a62762790ff2660698c6932dd0ca411641e726127107fb83e48f4426b1e900a9430041aaa070eaa7194e8107fa86c0ba01f721a2169078f4994d01755a5181422262341a22720fb262068fc7909b83d85846809d41b7027c7f36207fc1bf1791e7070e06bc1f7116826431fc5fecb9c7f06841b631b301365716406bfc8bc8b09c83e89841a3e17f1601e31abb8ca74a049b5be97f88d03d1fe86b5fc46f4ac81f6f00a752105f905945909a49841bb013b16b7f8175))))

theorem ok : empty (outer blk 16 700 17 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 16 700 17 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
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
