import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,false)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x43ac03a61d41282f802d0c901b4c983a041d81e7a61c86410be0e10fdc8580439e15318ac10e70e80a85408043a05bc3a7a5d502410e90b87548043a45d401e422e263321760b043d82edd008dc8cc6d889c8e49847e03a48907e88b05845f81842943e4298018c8541170006310307b71842410a106206b50f00a9866042dfb6ea1a41103bc3c02ea4ca01da9e63b04022f2252391ee2310fdcb78041a001c840810b72108044f02e1c42010b87408048a87c61b05d24842810e00a00beb7ca92a0401f81e91f50b81a52222282261e32301e51fb1fc07413016d0e8075160401cd45565d969b702b490fda878042ea0ca010ba8748076a398ec11320e07002211fd1e41f622312b07013b0eb1630fdba78043f6e8a0175a0bc0bd182fc01ed0b017d1fa1fe1f41f31e12282201eb06c1281650e006d138201acc34e3c580707a0bb0bc21a960a0661f98ec10bc0fda2180428eeb24ca8100dba220401b91ea1e71770aa1b12221f41f81bb1ed1fa13a1220fda988041921e594a8112fba8c65b0418c4f02e6ea318ec10b606312eb87c62b061ca582c10073201042e1cc201879653a040261d1c1879432a0402610dc1832960b061ca586c16830a70a8b4c932a042a401e81be1751a71b81a91ea12a601881d0842010a721080552a0ca8174a832a06e9f18ac10fda748041b41acaa7d985a05d6a58a81da7e65b041d48420106c852961b042a14c601b4c852a07b7214e41002e9d520100ba7540551c842810ba54080401bd1331b41a91b01a816d1771a31aa1b61bf1711a11a41731be0be0fdcb88043e81d4018c84c10ec0760bb07c0f40fdcb48041a81dc1d001d0c501009741504025d09410e4009743504025c8441721960b05cca582c1eda921907b7248641054210804210842010e50b4210806e1324ac10e1b4ca92a06d321ca810fdb848043f6e9201edc876905b0b8732804fedba9690552a58a8174a962a061ea58e813f6eba62c1bafdc8a043ee952010fba748076eb996c10a8edba75907994c42410a70a75318042aba61d4e410000000fc117417100ba9840402ea58810ba872807b72a5a41a87c63b043f72a201004d45cc4ac4f45a8021c84813821c84201edb876904c86582c1e6321090436e08601dc9e63b06e324ca81005a43f04d570b65401d08481185004b43b84c859c3e84cc2c42c9d258c681502cc01d08401442e1c8601b87c64b04013813a13f0e51251631280e912d1620f500fdcb407b7261a414d2501dc3f6ea201dbaec9b042ea5d2010ba97280450fdc638061ff71a810a40a50a60a70f872180401300ad1381241220eb0fd00c9875041d261f192c108742180421d0c601749632a065d318ec10750049c3c83d04c44c82d01a481c9183f72620100fdc9407b261da410fd98480419000ed0ef12d12b0fe0a10f60bb0e112412c0bf0f80f700edba5043fb6a20100dba82041883fb69e0100dba72043fb6960100dba52043fb6920100dba4207b725da4100dc96505eba5c64b06e9f192c10a542180429d086010a74318061d258ac10a8741806eb25d281bac975a05d5258ac1749652a05d2594e81749621a042a1d5201edc652907b7188641875963b06e9f196c1ba4c62b0429d4ca010a421080594c84241003ac380394389f0b60b407d0af0fdcba8072ea1da410fec978043fb262012ae7f71a81edc642906ea3192c10a84218042a10c601849632a0661318ec1dc632090400780a30640a80bd0700fb9728043ee5ce01c973219042a1cca01987c63b07b18c4241ec6321905ca58c681879632a042a1c86010077c1d7b6d90a4101f0ad00986530407c1e02590c60101d07809642180407429c02618cc101b0a700976330406c294025d88c101b0a300976130406c1fc026180c101907f00976030406c1fc1fbb661da4101e0777f6e7b5ac101c075776e7b1ac101a0736f6e7adac1018071676e7a9ac101606f00db965040501b55edb9659040481ad3edb9649040401a51edb96390403819cfedb962904030194dedb96190402818cbedb9609040201949edb976904018700edb9504010500edb9304000000ff05a000009f07fb6e5a4100700000bf0400c841c100414010c84c10000003bc100000cf04010c8441005400326184100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x510db8548043f85851126b8ca75a044c8381d1210690dc97480725f996c100fe90c50810850c8f9909d08d09829829c0372e9810dcb84804372e16010dcb878043fb2e2010a0587dc3f47e02dffa98424114a980210c90184b932a0612ea4e810f600fc0fe4fd90a0ec8fa8ef0ff0ff509cfb01f43e02c89dbfa988641ea63209043b41e802ea5d811ed2e1321650b07d8c842411360ba732805d2e4ca81fea650907a9fd8ec13f2faa5e810ea06234cf42a4fcb7e65b0552e4ca8112a0dcb548052cbea75a04e754a62b0403ac3e03b64212a93f937c3ed37a3b43bc3e73f7dcea98a04c983721d2010bc06a06b00dcba40401d8c8012eb33e12700b974204b8216e5d28126c0dcb7480421508601547632a055258ca810b97548042ea5520106c542e98ca01068975a63b0418885d4c28127b2e98241fe63109065ce982c1cbe632a072df98ec10dcb2180486dcc28100f88f843298c601edca60907b729964197a653a0654e982c1fe65309040194c4c10b953180419c03b93ac000002f04daffa98c2410a1ea6f53b07d4c84241076532807fa994e410ca6528061f299681521630b04190036237636637237a3a236a32c3b73683a33ae00eba910429803fa99412a10b31e526e521eea528187ba64a042e5c8601006542707b6e98a41edba63904dfe63219065e98ca8194a632a043aa5d60145d658ca813403990941fe6210904019484c14d4565698ca81582e548601fe6542904900db8cc8bd8de8de4cf0e8ccd0dbe1e5952810065437048d01eb2e798ec100e6535072e7992c1cb7e64b072e7996c10b9421804372dd60187b954a05d6e4ca81009542705486582c10875218061eea5681875964b0655298ac107542180403333622e51f833c32933b3682702ad783aa60a01cbea98a043fb2d2011025d0860117c2241ff821960b047fc880884888036932d1f233032333236a2ff36b3352fd33632f36200edca30560ea9838060c6582c15436e0c601b8ca93a049903aa612010074324049a436e1d201b87ca6b055edca61907b7298e41974a63b064ca986c10e40e600db844049f436d08601fe63209045a07c0032f2fc2e41e12ae33133832517d1f92290ba00fdba40403f7290100edca104d0fea9880403b2a4c1dbea98a07abf71a81fea642904032a60810fdb878046949b2e32992811ff1ecb8ca97a07b7298a4122b1f8974a62b042c803202ab2e52e32f02f527d32232b2f632a2bf2bd2ed1ea16e0f300eca97047f07e990e81bc4c1d080b51bd00e6435046fadf24ca811be0fdb728043f6e0a01db7e64b046d82dd0860106f0e12291a01a10f700be0c84b94be8bb8aed222116617c1ae082a491bb16e16b00bdc6a4bb4bacc84ad0ac0bb01a83a82a82e10c601249848c46d03849653a048d40849532a042dd4ca01a95e63b05e00be4bb09bcbc8b94be8b887e88dc7e4286e32a52811b11ad1a81c48c02ee2792b31a02e22ab2bb2f92e32ad2e40610b70b97328046dc1e402e6104107f16c0b94318048d869c6a42caa5f98ec1a94e63b0418ed72a52811fc07a00b9cbc0b8caf49b0ae4aa8adcbc8a80ba45e4a98af0bc4ad07c47c06c44d42e84dc01084081160120161225162076210807b7290a410a41fe62dd318ac1b84c62b0570fdb748045842e10420100edb85045ed50f1edc65390418c5885d110ba985804e854962b07aa4c86412c6882c060087521061d64cac1edb8529041fc2e15020112200a8ca98ae03e402dd4901b7ca95a076df996c150586df254a8151600ae89d09a858ca8cac4af09c0aec9c8a84acc4841c6d32a4e81ea93109042ea612011b7b4c973a05cc6582c10b87318042f6d325ca81872931b07aa5c86411270ba9758044a46ece00fdc84041b43f61ca01875961b0761f996c187ca95a0401d4840112fea95219061254c68184c952a07b7254e41009f09c88d48e49a4a9c8eca989b08f49f82b82d86b03e03dc3d86f83b0485512300ca840041e43f7212010a61220fc0f90b10b50b80e200a8750042e80261d541987e65b042e84942ec2f02f42f8027612827f27222f23526c2682392652782a12632662a02331701601b80e40fdcb58043941ffb6a5da4113d16f17d17e780261d0c1b5c974a0469002a5d08113fb8c974a042d5086010f00f30b84218043b83cc2a5882010a96308042a58ca010a96508042a594e0184a962a04493b7188241edc630907b71942410fda84807b6a1da4106107006f 0x12b52742262f526d26e00a6535047b465ceecded1c41d05c850ed76e329968122527022bb8ca53a049b54ca986c1014fd3f0fbd4a95a13a14814894b54c8ceca84a8b72b996c12321283f8342e14c2010e90053101041e03881dc2e5d4e010ba953806a1f996c1a97e65b0403aa5541ea9510905b074ea5310905cca546c113e3b587ca53a0404e53e253a4ed5325254ef4f52742752a30f6226985321905323c85ca73a0617298e814681f82f4732a61b05180980a9898c05214a84ff3bd4e44f74f84b64f04fb5204ee4ea5354e627e22122e0a826126323d2362371b7db9e65b04af610a582c126d1fb2f23e646923d2f90b95328049f48fc03aa4d412373f6225ea3210906e32a568137b27b84ca32a04f3eb0fec8480721798ec187ca32a0452660754208046e02b43721d601a87e63b045002b437215201a85e63b0773faa281013e53ed1d93953a12c93f54912913b92f92f139948d2d12d93bd2e07f01d86a43803a8d1eb0ca96080502ae2b007bdcafe9b0438068c1b8dfc1bc1c01c432e00f643722b0f707607c0a832a0a00a136d1b73b03b60a20a30a40b85328049fc6b82946c02988ec04fe4e44eb4ff4f54b24ae5204b44b84a04e53402a5d94136e32e3703909029c3ecbc86c8dec1982a0fcbe985a049a502382684428e16a5ce810a0011c12993e939d3ed2c138d3cd2f92d13812a93c53f12b91f138438859c7ac2ac1b019c1a0de5a22c36b32b36c43036d42122e2b12ef00ca64007faa1da415038402e1d0010a30ff1bfdbae63b042d36d398ec10db410804a31a960a04caa582812a16ed328c68154ba32a045cc6943b81ef2e3996c1cbea85a042e1d4e01073531760b041c404eb4b44e24af4e437447b4a14a54b24ec47f4a34b70b31c2d02e5d36637823523c0ba9738046fc7b4fd48d88dcaa0ff07b94ca586c1f653219061ea54e81ea9f65b0404714e74e64ae4ba47947b4ab4a94a80b349336413200b98420402ea10814252731ab33e202cc2cbfaa4ca41011b538538d2e12b52951d51c50dd3891cd2b92e42a41c8e3cd81312e342ac2b02b402ea14810c4d09b4cece948c4ebc4e0eb45804b84c4616716413913a13b16d16e16ffea9529045c04f04f459404be4784604bf4b94e04324a14a24ab4aa4722cc33d34e3c02ea1c0127d0b43713c6df6e798ec14058ffaa50a4108cd8e80a884a503a80b13aa011d11b11a929929d1b92c4db899c9a616a5928187a965a042b8fbc38421d4ca010b10b475a963a042d02d404614b54714374b04b74ac43d4294ae4784654a147c46f4794b64674694a246b07d06600fea9507fa61da4133200ba8620402a1d841edba769049c029c6ecd93faa5da410fc706a719398ec106cdb9e64b044d192f30a3127ea9f63b07a5fd8ec12720ca93280402a4c881324edba959040372a5410670a96528048d5cea5828100e652504eec2a54ca01531960b04a2ac009742704026109c12ed13733033687a962a076e3996c10ba8758042e14c6011fc12b85a963a044b02ea152011b6011e90f51990b51ec7fb6fa5d28126d13f2f6b4ca32a049fc4b3b2e1da41010a50e4888cb8bc0ce804284604383fc3ea0e800fe63504883f8c842412edc64e32b04cd8ca803e643443046c2f943747042a3fc43c47142443d46942c1610bd12913e12312a12e0ea9858044fae7aa5a8116012912a00a976104ea7b729da414c3f8e123322b8ca72a04700ea637042fbfa8c86413ab3b7247cc36e1ca01edca309044ec4f1c868c2c11290bb0b600fc50f90c403a98cc1dcae63b06e3298e81b8ca32a041ecc86982c1010b0eed180fd50a0fccfbcfad094fec2b0ac09c0ac45c85ec3f8d98d3a1)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100ba953049ac7e436e8ca014603ab3ec321860b0403ad8cc14f84a7c65e63b04c816d07ec5fc7f2a1ed8ec10645952a4ca810dba54804e0975318053fcdfc0261d5c13bd3b4853960b0436dcc6012a62e6009872704cb002a084810dba218044bac832a0569772398ec146916d5459c063363463d6671b50dcba7804ea7b854a04a8d5cc9d899805f55ef62963663063162766466e6215e76236395211b226a26b06d42d37800ec633053996d96a01a11a0cd55f801d50c41429874963b049d15d49815d0900ecb850429cf1bf26cdcfe98a0405bb5ef5f963e6685fd6343c6e8d84be15acfc0bd802a1d48100b87500436e9d6012ec1159a96e1d2810fecba8055a4b9cd8405b55e963862e6625f71b40dcba58043f6e9601cbae63b055876ffb22810fecb580558721f98ec1b5c874a05584063a5eb5ef6260db8758047ecee0b9cdd0ba4000dba840436ea16010db85280616a4ca81017d56d17b17897f97fd8cd7917d9799398fc85dc1a53d92b46acefcf84ad55a52d46c325798ec124b888e8b805e4372a160100ba8500423ee4a94ae4ad1b3017c98c13861ee4ca8100dba85043f6e16014b747b2a1da41015f57d98ad8a96ad7956c56e57d57c98897c178d6fd7b4ee1580ab12b02e94ca010a9621807b18842413e6331c97e63b053e4bff6eb992c10ba421805a00dcba0052d80150c90147d0ba54180437295201ca5e63b043fb292010feca88076ffb2a81a4c932a0693254a8100cba87052bfb24c42412a3badc97a0437261601badc98a043725520106f854931b042e948601954e63b053ec5dd4aa5828142fa85c62b042e148201425db8e95b049e4afee1f256c1011cd6fd7b16b55b16997895f15e96d96dd6b96815f9785690acc7b86c83c4adc19c372e0a011b21b31b400cba85040372e1011b300b98220449049c02ea1c8100a8763044d4d1292d0d8e911e0bbc406a43f0e537137312c12d1ba2674fb1ed12e13a4671e146012f1e2427424cbe975a05d52582c1014d56916955ed58d5f51a96b96b15c55dd6b56e0ab8e84bb0bbd1d4aec4d4bb8bc049a16ea528122e4a53311e94ad4ae4ed4eb1b82634f74201e800ecb75046ecb969d798ec1c75e63b0773fa9e810dc75480405a357057e5a01a836a1a9435ea93209046a405ad5a55a156c56457e5a90f540442a1a64fa1ab2a084ba63a041ac032e9841015bd6854bd5c55a56896d95955856b5a26c46a0dc8218054886f86fc0321c9011bf1834a24a023323cea65429048e07ec8c019805335655b21f35a453d56d57d4e33712bc1680a3591d86073207dc3641945d87eba994c2411e022024b13f2805311f157b56b36f2ba1061f513d1ed13e1bf207fc053056a57b56257a1ba36e2b90087544051e91f11caa5f94ec1ea975390794c842410f4014d56a94ed4f55d95955d55f0e16023a1b23fa208e06c10f81ec8d91e088518cbe87e6a5f8cac1137136dcafe3b04f97ca32a043725d601016816915f49b59250bc2138139010b16914d55bd4dd4fd5c15f082be308d06b0fd00150848123143722f859632a047e42e1486010b975180458ee17292c175a421a04ac4057357456053056f56316400cba9104fd83d42a58c601dc9fe6b046ac042152e56452c5285795305205652e22b32b4290b53992e8c8ae329d281187de1d2586c1008754607b1950a41431b87c65b050c4053f57456b43f00b874405d298ca81231233014f15c14954e148d3fd3ed4d54f95c53c54d8e80f851d84f52c49c85888dc6dc8fe6b0772bf9ac117006922e146d980a10f20a2013813e14bd5b0fd54994cd4dd3f14e55b548958d4c15954e01cc8e44d08d49984a44a83809e49ec1accc4480f9cfe4cc84842ea60e01 0x16fb76007c5ec5302a56af06812e7c1999dc1c96a9a810e4300ba8530458d5b57ccbf8b84bf4ab0ab407396ff76476077972d72b73e73176377873b77007a6ad06612c757a94b8a8c1919d41c01b19ad6a19f90dd7a4d957a06b85a2a1318ec100a8740043729d2013c3f59fd2c14c8beda98b231232851960b04caa1468114fd53cd7c43cd7aaeb214e81135dc8e65b0721f996c137201b81dbdbf9cc9c99ce9d9ddb82a194e015764705335e70dc9848043b5566cbac973a0406e2731008653006614c424150fad7b85b329f996c101bb9ccdcbdca9ca1c89ba1cb5cfdda1d9dcc81a56e53f49c99f150fb3136647c02ea5cc15b616517c0a97538040261d4c127800b875404b9df3859b29f98ec113800eca850455b9bac875a04916216119529cca8198732190407206fe6e472972573e73d6f26f472873573c7d9c8b0f1ba4c63b056b93c899c863951062f56c6623fb5ac13b17233e444851dd6d552a1ce81166bac985a05cca586c113a6380ba5318069725ce8101af5c89bf9be5bddcddcd9badcb9cd5bbdbf185a84ec26100dba40058c8d258a15958ecfd11982e90420166900a43240568c4c839e93260e813eca4c831a04380ccc646c854c63b044ec3fb2160162e0f4a4c973a051e91e406ef6f007e5f05a4016d1bbc2a6152012b1226985e63b047fd6a03b568406f16f57295b16e26ee6b86be6b06ec7286e46aa6ef2d4e58bcfa15e8bd95e42f44fcc1be4724635b253542b4644fc0ac3ab2af4fe2ab00dca8604ca855ececa976906a5f196c112a1e4a85c63b048e4aa406776ab5ac6f06ec6b36ea6b97246b76e76bd6e9195d4bc51b5098e994d18a96b53e002e1d0813e23e15732750b71391aa5f192c156c47246d62c46e4bf5af0e76331260e5ca9e65b050dc7811954ca582c1425019c9b85b89ba5a81ae1ae969da99ab9ba9bfdac1badad04d4372a62010b23f727142aa94c63b049852f16c109ea5f18ec13832ea52010dba948050d168d3816f91a802ea5181ca9e63b043d43ec3fb29e010fb0fca4c632a043f94ec3c040e856f4fe5a362c2791f73a43a643100feca4043faa1e011f027a019999e9af99d1ab9afdaa1bcda89ad8b992c899429c4ccbed7f54ca9d718ec1095acf913e89d0dd006bd6bb6a06bc5af5bd5be5fc5fd00c6525058985f48e406746626706b56f06e36e56b967e6ba6b16b26a86aa63e6a46bb4ae3f943a5a23e8262375233d64e63b0419a16e4ca8154372ea2010aa0694c9d82fc48cad0498ae8e898ac36a086010fa821806a2e5d281a8dcb4a0499f2d398ec153300b4314058d002d08401a87d64b06a372de812f85b02f72f65ef974e63b041b0adcd917e2a3fa5e811ae4251b0e95f63b06a2dd5281cbe952a04da42a148601a8b975a06a16d92c15e52e301ac1ae99a4a914cc7ad388cf0063a67b6726b96686606a467c455b07f552300a7651e01b41eca92e1718ec1154c5381b33a5ee23a0a85328049bd2e61ea4ca810dba87804063566f67a67766d62767e6b56766a066966363b67f2263159c7e1022b0a2501d89fee17192c12bb0fecb78051c4ef0ff4198b570315fd7ad5d036ea1201dbfec9a0612a4ca810aa438b8c975a050d56e16eae31d52814178c4e87dadd718ec10ef0db7548076ffb1e81018c19d18a99919bd9899ad9b19fdaa81dc7b454683b33f453c749c81c84233b87c63b041982a1cc6015e0018bd89589d9f19e99a18d58b59c59b19a58ed985a998fd9f87a94e402ea4cc107306ea8b932a0402e61581) (cond (Nat.blt j 6) 0x4d43106527a1675ad7a5594adbe05a576740ba9718056cd486dd318ec15780daec021cc9816f36f26b76ac0aa550b16440060ec1822060c818257e7060a1fcc182b060b1fd418606e87f906098182306185ba41856a5e85bd19c1d998d1ac1da90b527a277b5285272e74c9d858dbb42ac99080b684a952a04ef425fc69bc546b54c07f3060f9fc61d658ac176e676ec95219042dd4c601b7dc95a04006085fa1ff90994ed213953d4c06e006080182e7f37f17eb7e77bf0608df95fe818330609018387ed7fb7fd425649b84ec372dc6010dcb738050f52f4694032e9d4100b97120402e5cc8143800b97520403b2e94100ba742059f58e5dc54cbb18c82416744f66e37f6e7f9ac167e63e6250657346aa33712c6a884ba92a07b2a486416775fb6bd0f8740804021cc901152de1ff99681eca953907994c824152b00021d4d01087540804025d4cc1549210a06a5718ec142d01aa1f8df89fb018207b57e87bb7e57f67b97e62361233641225316306717263ed087410804181a3e73ed4b2a4c824166b3ed490c909431e00a474ba31a04ca807a57f07ab7be7e27777a97e47b77e17b57e87bf7f20fe66d5cf90fa4f669436df98ec100dcb76054b0a66a6d0b9285123f3364fc47c2e730de212594a81edb65290558c5e86a44b6a12d8ac1185c44d6a1ed96c15a9075a75b63b048e0369d5201dafec7a04077b7a77b87ad7e67a17b47ba7b77ab7be76d77f7b57f27a57e80f4524edb62190588468a9d2d8ac112545984ef4b3b832c4f24722bd84b953a043c212e5ce8163b84b732a05084fd1d2d4ca81cb5e63b058ed1c9d52d8ac13686f02233ec16c16e1af0da874805bdf6bfb22816f95fd66da7dcb5a0407b27ae7e77bc7ba77d7b11c3a1bec2d0dc32e398ec106a0dcba480692e0ca81a4b983a060ca586c101d9deb1ea1e8de89f81f85de5e99dd5dddeadee1efc3898c95d98c4eb58c05d0690eac5f91d090656721396361316b357747a47b14e8802e14d814fa548732a047a4299af6d725ce8101991e85df9ef1e91ea1d8def5dc5dfddd5e885e8184e9c2f98b98b4ea45c0566e63212d6af470572573476477704fc9a50f97a04d44ad8b07c82fc494b31611012f00dc97405499b948804d5bd071e00e41b10bb195a9163533969d6ea4e811fd13013101985dc9df1dedee5e85e95d81ce9dfddd1ee1ee85b4e904885dde0bb62b62a3a6b84c63b059a98b84a5aad1b15b95bd1c91cd813b26543a1ee0bb1b337d2762ec5f30fd00a87540431bc0b11ad24372a120101e858f5da82dd89836ea62011240958c077f77b7b47b377676c77873a73477976e0b56e80a11670780a76a606e619958955a5890e818b5912237e46712c0fc56a46d5bf46e00853260421484201444d10ceea7196c123d0c6acdd612a5ce8106b0ff2e30f45ea01dd9dcdd95ebdd9ddd0deee325ce811204f85fa2849db983f6129cca8184a953a06e9f18ec132800dba740480db7528043f4072e77376f7a677f73c73e76076d0a95f953d5f713b6a6dc9e65b043e6d3254e816af752961b04c8ad31d4a810875318043dc7943e03e403e276772873076c779076530806e3194e814a123cec65109052329651a058cd6ac073172376876473d77d73f77c72b73376777477b07e5ee5322a76b106a1300610686795ed3695ac6a243b07407066f0cbf8ff94a96911fbb2ea5a415f43d0bc18d9e9394072f77a72176676273b73d72d729 0x1063e018e8062acb13514182da4b972a04ad41864a4b632a05e9fb2d8c641061840063ac1875062b418ba062bc18e0061b418ea0639818f50628c18f40629c18bf1cac803b2e5417e62282b30f45bb6b27a75fd061818f847e14f800b9744048aa96e5d2814f8060c1fd018324fa0a91a54b937847b63d7ae6ae6f90608818275205f652e4ec0018bc060fdef1ea6a1ed92c1060f40063b818b10628418ba061d41863062e418ef062c018e90ef06973f7a267a060ece7681744b909ef1e99e9d1f4183c47c0609d1edec03840061b818b00628018af062e41866062e018a8103b81a1cf9e859e4d1734b87671a86ac5f7676060b19d0894ae1ebe16a5d28123d4f41d3d4d893dd0d7b25d4e4100186b062b418b5062d818ea06284187d0629418710639418ac52b062c03ac195ceddf99d8a1704b57646a95f4673060a5fec77a67a34f93747b83796712223777ac00ec653041cc2f08e81d94c60100fe6550725f94ec1fe53109040061ac18a7061d4187f0639418e4061cc18bf0629818b0061dc18af5725740e57dcd5de19c0416a4af73e060c45199b54cde8418323717fd654c32b05e955882d88d1ebd1c1ec51c59ab25f8cac101da41872061d0187a063841870061a018a4062b418ac0e2775060b803b18dc1ec3210904bd478969c4b0d56d56f4e94eb00ca955069530cac129e85e89eadca5ea5de94f14aa1ee95281368a94c32b05cf6eb7196810094212059538cac14660ba92180771bf8ec1a9c632a040061fc18350619c18b4061bd3d4183b7e51716735be2c31af5231138d3e5e00187e060d0186e73b061997b4cc99c96f44a97c53b04700c532304fe800618c187c77462077e52777c0074214054ecc8801d504c10054210040060b41825061e01867ca9753906a5f0cac10b97528052d13e1485d82c14b17643284b0ca97419052b4072e7ff06084183d061c4182d061ac1872061a018a1061e0186e061a418a7060d418a50618418a60609c186c0a720af06a55b91ccb9873209052a4816d0087437041d95adbd1ee42dc1dccaca8c5c9be887366fb15699f9803194d412ae2af854973b059d90a023b817c17d2a636013f17e3b616042600183c06190183006088186713c6fb3a63e93b413f3b542501fec1865061c9fe4186c061a0186b060dc183b7280628018a11680a100e7630079cc842417b316ca4b973a05595285590c917984c45c5dc00060dc18620619c183f724060adfe418357f1061f4183e061a1fd4182f061f0182307d5a65e76097306287e97bd6f612200a9842047ad4bded07d5fa5a8c01d884016e627400c642504476c1ea23a77a77c4a27a77aa987c65b0529fb194c24100186e061d41862204a8036e910177453b5e2001860061bc1836060fc183a061d41874061b018730609d00756e60819c79539d295d9d881f85ed44a03e9c95dcd4a1f8178406fb060ec1835060d8182e061cc18743c312e46057d40928aa45d883803b2a5410dd9400619c182643943c2a93ae0f7620001866060f81862060ec1c54e08bac984a04032610811224366e500c864704bd0fe13800060941827060d0182e060e0186d060c9fcc1837061b1ffc182f7a1210e55d89009843107b6e50e415b526d26e2721402e610016bf6fb5b50decded0bbded9b8e92e1ca816bf001867060b0183906852f1727b052e0fb2ee001821060b1ffdfec1866060c8182e7ed060ac1838060a418677f977b13467676c095c16c50cc19d4b9e9d852d7a812b0af2ed6bd6bc2726e06f863a5b26e300182006195ff9bb5fe1fb0182a060c01827061801831060b41828061995bc0261cdc1670))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x5ee14e81a81fc2cc024c84c1279062a3b6e48641edb6519041823060b29d2e4ac10b41fd063e3f994864136b6b04be87b953a0428d5b8bc418ed00feda4041874a4b532a043fa9d201a7ecb5a076d798ec1b52c61b06936d4a81002e4196f067a0197b066cc19ab065d58a45fec6319045ec6f53b058064c819330e5061dc7c58a82998ac0065e0196c0b60669c19a807d4b20e0245fec630907fb18ca41529630a058e429c0065f019a90669c19b10ac06698196e0668c19a4065e819ac066b419760668819b714abc1e52b8653f26034bd8594182e06500cb633043ac18256a71f05241e607d061cc1830060c418ea1ea063b8cd81d4cd43fb612012fd00da8420400669419b3065e0197e065801970065902a019a20668c197f0668019b5065d819a8066a4aac1d52aa92e54e812bd20bc458018290605e71ab66360c85f2cc98c803fb616016f300d985204036e14814381ab77a6a085dc63a05de93f06f9dec1d6176dca8150186a0625418277f8854b92b05dc40065f4298197a064f0a8c1ec9ebfb0c824100ec635040065e81978065ac196d066c81975064fc19655bd2a01366fd0bc2f728cb036a1d6011018fe0bc0b0edb630905ca58c281001976066881935079065cc193b065c019710659c1979065e819a407b065bc19ae065949f07b5ee87b0681fcd9d46f93cb6e398ec1d87e63b041a4dd0183f3257fc575060854b62b0418a8766a4d872a05fadedc00659019aa063e0197f065d41979065b8c2ee1786305b4063882ecda418750f2d8c82410ccb0006480193a065cc19625b0061d418aa0b700196e065841c4196b065b01968065a41dc192d064fc1971065c819a727412a7f317d28032dcd4176666c7674e91ab3818accb186c1060dc02e4c8417f3060d029484201a54b92b04790c4e976dca817340eda548040065981963064dc1974064e4196a063dc1933065b81a41964065f8193506494196106f064fcb8c5b58943d8ffc9b0489fae92dcca816e80a70f1527421a0549d8c68100752110418a0cb631090418e373b5aa7a6fec6109045f84c65cb186c1b72c61b043b25d601a4db72a0403fb2541061c3fa5c864114bdb6a3a5ec1548731a0436a1520101b1a62e8daecb8a04b98064361d52012e1d8ecb7a04afc0064c545aa064bc18f6064b0192b063e0192e2370a31c28a92d94e810a4edb6509076e794ec1329650a0692e4ca81016901926063c018ea064a4e501963063d81939064b818bc064bc18fe00e7650041b3b6d94e415e3e65fe3b0692d94a810a05b2570fe6520907fb0c8641062a818a9087520806e930cac17ec5b22fb2704e956600e9752041ad58e5d38cac1060f01a402418bf062b7fb190a41007062f403fb1941005064bc192bfecb9690400c18f300fedc6040064981927064c01931063f018ab063cc18bd063d41922063957e04c418c994bb9e0608dd7a0662160657dcedcced9acc7e11c2060f85e9dc5bac0064981930063ec18f7062f818aa062f01925063d019210639018f5064bc18f2063c57dc4c185f63b6153cc188991c66113f2df8066f90a8710805dfd3ecbb1c060847898c0186316b1eb0f200c9755053c9d983c9ec48879531a053001926063c018fd064b018f7063cc18ba0629818b806484192b0638018ee063b41922063c5e260618f44ec77bca87b62b05cedded3dcba187fd5f212b4d7c4ec46f98b1ce8aec4ecd80ca03f57cdcfd8ec183012c060fdde859fb25d0a413a4060cc18370ed76200a7524069f7256810eca4b952a04d5ab39ea800638019200628018b2063ec18ea063dc18f1063b418b4062f01926062e81925062f818e80639c18fc063ad27764f260b8d37f85ed126397b0eb06e589c8e98dc4d44bccecc8c3e17b9ae18d9cd4182b127162060e8f775732ec97219042f4dfd3a2a3725e817b5060b42a1c8201060c1de003f6e101875960b043f61d2010075200061f725681ec952090612e54a81edb9539055fdd254c68177d0018e4063b818b3 (cond (Nat.blt j 9) 0x167b065b90cc861942811720bb2e3740068d8193f069f41a701a2069f01aa2068a86a01a3e069e41aaf069c81a3006a8c1a7a06ae01aad0e2067b10e1d771065a82a02a432908601063eddf5aa9aaffb1886417ae5f90b8628dcae64b052c0ef0dbc2902801b91d0fa50c4372a0a0100a8216041a0525cd003995141007653006a31952815e2067b8196167d76a677331001a79068bc1a740699c1a70069c41aa617f06a901a7606ab81a63069e81a695f2061b5ee1fe41961065902d434a1106fd9d9db019b467c067b4f9802a1d101065f06ac006ab01a6f7f8474067d42c80068b01a2a064cc1a71069901a6e06ab05d01a75069d81a77069990b11765061a9ed5fd8193d424065a5d99094197832d1a906784197a5f41bb075066b8fc0bb8fd59b4fd00068ac1a7a068dc1a31069bc19fd069b01a751750699c5ec19f9069b41aab069d81a650698c1aa0063bdc8ddc5e8d7f5cc365398ac167d0ac5ed2b967e0ea061a1ecc193c0dc9328043b24ca011355fc4402ea1cc11b842a17d064e0197274c932a0436ad066a148ea17652c11b43e8063b4ee018f066d064cc0068901a6e068f01a79069bc1a7b068e0193606188b995324ca816641d9a99c019e1a8dc54a06a371d281dce975a0771f996c1066a2a31d52810019fd068dc19fb064901a620699c1a353fd0a9832805cd5cd8183a7a500c973504192d2fc064c4f8cfb419b0064bd78c8614c281753960b040069881a32068f41a30067e01a63068b01a6d068e818367a17e2064a8fc419a50a8752804b81bfc7bdbf4ee9dc0ea98fee1f24ec143ddb8e64b05ff45065dd9c0197e671dbe975a06d724ca810db5218040069901a70068941a29068f01a3342da5b984a061d2582c1065d14f001d0800176b0db720805da40068dc036a11813a084da81a04021084010019e6068b41a20130068fc1a32138068c41a28069a01a22068cc19e860fd0ca9086813e6065ec18257707b1063e4f9d8bac732a04fceeb194e81061841966ec7f63b04fc8197906a065a00369d1015ab14193900da874049065e819302d0b05d86e59a46e8029508411c36948601001a3f068f81a2100dca80041935465065d8edc19a63b60634250019ff5be00dba8004183d4733a53a40019f5daec97a076bb1d681975c63b05d5318ac16610019b6067b81a20066a019fa120067dc19f8068ac19ff0688456fc57972e5a833d3b1060190c4f88196a061e9abb6e798ac10639dfccf958a8fc002e9c9812f839d6a4ca81774063fdaf8fb52f52c01f40066c819ea067f019b8067b019a4067d83f01a310678819fd0689c19f2122067d019f3067edbe15d5ca9690ce4eb4bb1c00a4212050b0ef419656244d89418e37ef0da421805af5afd100a5423040369510124d88fe0de4192500ba82604bc6eb195281060a002a1d4413750648402e1c901654e63b04f064e93d76bb256815fd44029d0c416ae063cc00669819e0066c819ea0f0065e019f1066b019b4067c019e80679c19eb0689419be067ec19e60f65f9206b9bb1bf95e1aac2fd5a57e9f91cbddc018b83a223037f060b5a9c193b4f24f45a30cec056bb3b6063fccec1822063f8cdaec98a040067b819b60688c19be066f019ef0679819f9064d1e8818b60a97218056858c5e98ce8eac19615a65f05a45ea6e14af0019a8067ac19b2066d819b40668819bc0679c19b0067983b019e3067b01a21066e819e40f2067b419f7062d1ba15969ee4ca817bf72a76b37a060a1a881931064d9c95d9019344ed77f6ae6b073b0754318057cffb1942411a75f33a9061a9ad036dc8601065ac369c86013ef115fb6fb262813adec9f63b0418fe6f45f16210019ef067e419ae067c419e55e3062b9ae018b0063fc18af063f43ce9ee55281954c63b040066f819b1067a819ec066a419e60e7065f419a50678419a30678819f6066ac38419b8066f019af066ec19b70e3066e4b904805e88d5d84182223406232b3a7486e819273d71217b76bd 0x15a86b048036ea581a9dba4a0402a5d0010dba748046069f858ddc1f8c994029cc8014eb1280b26b40f477500a9540053c1cc9a981aab066ec2aee9718ec14f621a530a04006cf41b3b06be81b33067bc1af67a806cc88e01aee6c93b472f6a306aa019b816afec6519041b803b19541219650a041d9442017a8fec510905e9aea7146c117c00a9210042853b4006ccc1b3506cac1ab806be81b3f06bc81b2206b981aea23006ca88a819e772872931d95d9dda1da9ed9da5c9d9ec1aa0066c01aac5782418eb066e41a2376b181a7011ec5bee1ee9968127f00ea653048856b8aa8182946077d001ab706bdc89c1aff06bf9d8018667697b013b6e982417aa77676a0a277877762862a001ab506cb81b2606acc1af506bb41b3006bf41b257241c18e6066d019fe723760762763765722676069ec19ab73e061903767768edba65905a89dd01a6f001b3806cb01aeb06cb81af306c901ab106b8c19e006c8dc85c88573e760761720674069e419a95aa06091d8debc1aa55710dc872805ddfa9bf0ec1439fc3210904a8c006b9c1aef241b2006cd01ae51fd066f01af722506aa41abf06a8418e0068881a20067b5e8c361c860187dba4a0419ac11f89f80a8d0c5e983b2a62017a300feca505df81820001abe06cbc1ae21fa06bc81af17ae7397ac7b75fc00306be94ac0081b2336a001aa506bdddb47f41ab306c881b2c06af41abf06bbc1aee06be04dc1a61585a45a859c94c1a797706ba069e819e977151146112215ee802a1d4c17bb068f5cd49d002e9d1015f700a742305ec419f5001af3769069f41aaf1f906a841afe06b8c1abb06bd07c41aeb06bc04cc1a3d4859458ddb1db50350f43f9de1dc4f777062cc599ed1dfd6a5ccd6adcc5cc046f172e067d81a2c068a939019a2edba439049e25e90ca81001af006b881af106ab07d81ab806c941b2606ba07b81ae0069f8a3c58c1a72130068e8588c0678819b7774ec6fe3b05acb65f8cac100a42140419ba4700b9741806eb65d2810db85080505d8c2814e985a410a04006b9dcf41a7506bf01abf06a8c7b41a7306bf41ae806adc1aaf06bc849c1a31184e48618c281139069a085d8c281066dc19ac066bc4d5cf9cfffb194e410699dda01a3222a704c92e419e7173068e08a1c901a3a7702b17a56e1762b8c652a04006b881a7806ac81abd06b9c1aac06b8c197f06bb41aa606bdc1aaa1e206ac01aba122068b018b60608418620e9138061069911252dd0b08a1a067f45c41a3600da84405c84b632a04fadaf6e318ca81081860062c5ecc19b1063f01a257236dcc51f59d97d4006af81a7406ab81ab906ab01af4069901ab606a807901a7a06bac18b27fd060f819a546c066a11b4861cc2816c025cc0c11ab0f4edc930904bec1980069c01a3e06afc1a6806a881a641ba069881aba06ae41aaa069f81aef06a801abb06ac81ab1641a3c061ec29d8ca012d4e0c12f0f90688c18ad0bf34eccf47b63e065a13a9b9002e9d181fe6420904e0e774b632a0401d08081678066dc2e5c82010b8720805d9dcf08e5dd9dd5de1ddc8c5dc16d40068f01aa0069a01a3606adc1abd069e81a761b2068e81aa206ac81ae7069e01ab306aa81aa91284402d8c8810dcb32804187100ba646054b803298cc10ee067e018a27ed065d82d00299084106900cb9310456a96ab6af0688043f6bac632a0419e846d066b8193a4bc066b0197973fe64fe3b05cb99b5ccc8c1db5db1dbddb88a1d9d6b0006af81a79069c41a2b1ef3f6066b0006a8c1aa906aa01a3e1a606acc1a78069b01abd069c01a761a806a803a019f2061f1f9c1907068a81828065d42e5d0a010618019e447c3f11366e700875400518c30609c187877a065e018e3067b00194c8c16e94636f75bb63c001a3a069d01a7f06a901a7206ae81a2a069f01a661aa06980196c065c018787e306090196b432)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41bab06facbc42801be306acc19e6066fc192a065adfd5fd0398186e85ba64a041aeb0609dfd9fec18267fc3085220ef060e03c25f298e81b7ca63a06d7298e817707f45a60ba6538042fb6faa5e81181b307632a80db532804182776e1a7001e41b7906ecc1be30772e907106ec41bbb06aac19be066dc19227ed4fd00ca933041abb06af07fa5d318ac10698b6fb25e811f900afc1c81b7f06dd41baf07506decb941b81be006a06eb41bea06edc1bec06efc1a7c07307406ea41aa7061881ae07eb7fb7e81f7066cc18fe64186d00b7324076df98ac1b7c652a06df298a81b7c653a04029949410609c1b240b14f17374f375ba63a04193d56306bdc006dac1a7406ec818c1bb806dfdf06e941bb706ebc1b01a01be206e065d45e41aa156d1720629818a7069fdbd81a69541a663f2066c9476b068e07c10064f05ca3210905eac032a4d410b00dca97804f7a47b3001bb306e85f06eac1bb406fa01b79781bbe06f80191a067069c01971175069ec2061e1fc19981876061d16c01871561061bdec546287a54ec4eb001a01941b7206ecde06d981bad06e801ba906ea81b7606f9c1bb206ebc1b7c06ef418c1ba8069bcae019819ef06bf418696b46b656816d0628419701740628903ed069069f0361086012deec1a795e50085423041aef00d8544054e857ae00db87205df81a7a0fed878053947a763b256813e11eb7ed001b6f06f801ba206e8c1bac06ed81bb8701a687c19e806189ab4306ab1d2e8ca817e62d4d1df0eed388186c3bf019a41866061ac186d01b06da01b6c06ef41b7f41406cf01ba306dd8a981a6506ed59741ba006ea01bb306de1706ea54f858c1877065985a8187818f8dcf01a291e106794183f6aa7c1a72ea62109052ec18b24bf06aa1de5ddde9a1ee98e810618c285dec706188eaa5d6992c12c186a061a40401b3806dfc1b7206dec1b6806ee59601a6106df1506ec41ba406e94f06ebc1b7406ce819e106bbc183b6a66a853a13f061cc598187400b873104ef81977063881a6b0b9743805ef01a7b008743105ef52ed7fcffd2e41f1dfddcdda9dd9ef2df28ca817bd1b97b1721a60b05ec6d729ca810ccace88cb0036dd50116201100a975505ef9fb1efc00c1b79062ec0081b7a060d00101b6f06dc1c800101b3327d23500706db41b6e6ef00606bf418a300606dbc196b00606cbc9e43d001c1afa00a6435040181b6a270061b00141b6f065940101b6e067a000c1b6706ca4dd00081b6606cb1dcc006e809a41b3306db01b6306e841b2706be49c41b6b06cec1b78068a0192c2c1a38064903067e9cac18e906b841929067c40210848162e068c4183f068d02b06f07b429898dfb9fccbd818614a2001af906ce41b6406cdc99c1b6007306da81af7068981b7f06cb41b7e06cc49bc1b25072241a367a2062a018e94114930819ee067bde9c1abf3244ee06add3e01aac066981aaf0a60e506ac81ab0001af806ce01b6306dcc1b7806da41b3f07226606df41b3607106df88068d4f41148ca41863764b9dca6a05e8018a60639c60ba0bd3f30a952900b842004869cc28184a632a061ce582c14e84f206ac4006ddc98019ff06bb81b627b806b06ce81b7826806bf81b6306bc01b3206ca8f910c82068bc1ae41b41b207e07d7bb06b941a347bc06ac01a2907f562068b1890ab0281dfdf81e8018237a27ee001b6c06da81b6206bbc19fe06ce01ac1b3126706bf41b2906a73e73f7606b206adc19e706377c77e77f7a17ed60f8c8250c4a2d006aa09bc29d4860100a97260451b1219630a05ef002a48481bac652a053f8006d901b2306bac1b3206506ca41b6606cf01ae906cac191ce5ce9d77677877977b 0x41c65071b01c76070bc3f01c62072841c63070e41c66070cc1c35070dc1c6b141b3206be81a2e06489db4e06bc1ea9eb9ec0187d06bc612e8ca810619c1b62181aaf06e94c069cdf9c1afc7ed7ee7ef76e7e87fd7e906af81ba95f206184036e15014e10db5318055953840070bc1c2b071f01c7b36d070c43e01c68071c81c35071881bfd071841c33070fca06bb1e981af67aa7ac061e419ad06bdc2950420106cfbfb25da4106aa81ba01c1a6e7e206bdc506799eb419e5532760b04fe52f5ffc286152586c1dbe985a040071881c3e071d81c770f236706bf81c39101ae70618df8e61398ec1323066f81b38001afc070dc1c74071d4d941afd06bc81b377e1322003d01c74070d8266706bc41b25068c400f306fc41c38071b01c73071a01c21071c81c23070cc3a41c2b070f41c3c070d03b81afa363070d43c57cc7e0192c0619c1b2506da1f802ea0c6017e00699876ac069941afc15fd0036a1c81060e818ef0098725041a77063f42b86fc192506e949c5cf1cf825b87f140192a06c90182a06c995c89d91bc1b320af061ec9e4006fbc1bfd0e4070e41c2706ffc1c23071a01c6f071b81c3a070841c317bc7bd11fc419ed063f018fe066a5fd01b21061a82ea1ce01069d41ba3068b1ef4186300b854605db419f57f10c1ae6003b01c3606fb03841c6106ff81c2433c070b81c6c068a9eec1861061801afe3c1839060cc9081ae506cb81ae87e627206b905e81b2206bf41b20003ac3801c350708c1c600e306bc81c2d33b06bf41838060c8183f066cc1a30984c62b046064dc9bc03aa4cc17bc26f00ec930044e0032a4c4100eca3404006bb01bfd0e31018fa06be58acc5bd00390cb83841be2070a41c2b0b9070e4cb01c2d06ff01bf2070b81c25070982fc1c2406baccd03881af6060c4182b060c17907a418fd062f018385b15ac08543180450ba98280419aa063dd1a419637bd06dddcb9f8dcc03614ca01063ec1af500db84205fe81af62a156226607f43f269061ac03290bc070a42fc1be506fb4cbc2f41c21060c898418b7060cc1ab806c85ee1e98995ee878df80006fd82f81bf80b406fb01bee32e070a01bf0070a41bbe0b306fc81c330708019fc7ad060cc1967060c81af0067982fc7a81af2072141ab706c8019eb7a587a964a04ba898c1b7206ca1ec41af37a506ae018257a685ba74a042e9d4a01069e418623b3060d81b64060dc7a07a47a800ba06ee01c2406ee81bf406ffc1bf2070bc2d4c881bfa06b84ca81c230b8067e0196306690361cc60106ac56e46f818f2063cc182d06bac306084a81fcc1aef06bd89f94ec8fc1b25d8ec97a054f01b2606bec03210b406f842dc1ba906edc1bf106ff01c2106fe41abe070b82c81c2c0ac06f94c9c2a41bef070d81be70708819f50658019a10e8731804321cca0106ab4182900f6435041e018ac06b99cf547f32c18885367f007f94ca32a041839062e4182975ba32a041afd062c21fb2528100f654507b27d96c187c954a0418b7062e018b9062ec18ba062f418bc001bad06f9c2b41bb32fd06f942941fc1bf706fe02881be1070882ac1abf067c8182022f067ac193653116a7194e8106bbc197b061e19ac1b6106bdc183306089d254ca8106cd0183142a5a0062dd5fddcc006fd01be20a207c06fd41abc067bc3a94c62b051061d41af4001bae06fb42a01aaf06ffcbe01be006fc828c1e81bea06fa41bf307d06f881bfd06ea0372dca017e67fa00a65050419e4064bc19702287fa06ae14a03d5f883d9de5ff835af2295c1a7106cec18a70ca972805e8dbc4182a6f3060b01d0182037c3f306084df41cc31b4001bbc0a106eb81e81bee07f06fbc28c1e41bbe06fe41ba406f9819e2064b41a01ab6281920060f8192106ce418a5063e41967060a41928060ac18317ff37b060b8182037c0608ad728ca811b2dbea75a0400a106e841bbb06f981bb907a06fb01d81bf606aa01bf8) (cond (Nat.blt j 13) 0x10e35b16ac071d55d01ca4339072940074e90b01d250749c1d3b073b01c81cbc074981f41cf622f074f01cf4074841bc6e81c28070a838819eb0658c1bab067a51c01afa726069941c7406a98fb8ac00073cc1d3a07c074ec8b81d2006f1b0073d41d25072ec1d261b91b6074c81c4500a9752041c627b46f56bf06fbd6c0206ea5c06be01bec0698d9b5c881b3606a901c726e66b31e01e2001d2006f073bc1d237375fa54a973a057fc0073f81d3707206d06b073941cfb074841b909c1cbd074881d81ceb073bc1cfc1b50781af22a1ab0770648c1c225d2071bda9802a610015a76a706b914f41ba206fa028c2a56a81a6606e956996b14dc1c3f5ab1ea062ce9d318ac174a531a047adae695318ac11ee8b186c154a210a05d288428152c87dca5a04361d0201001b81ced074b01cbf74dba2a06136e8a810fed74804daf5fb29681d8eca7a0435d4c6013bc070dc0073ac1d25072f87e41cf00671401cc40c1069be1c6582c15b832a871a05a880546801d21072c05f41ce467b3b406ca419e00668c18a3001cea073a01d20073d85e45fc1cec072846841ceb541cb9505d4fc41887d1aa01bea063b41bed063a41a35060a4fa74c63b046d15d8706dbc0215080106af41bb1063cc026149410da732805b9419b22e4ba8c61b0402a084013216a706bdc0073cd6072b81cfa6c1cbc072c81cf9072b0fa81ca0072f87b402e195c100ba653059fc1c21068c818b906ea5b84bf41ab43f8070a03070a4be87fcca9942815a8001cba072b171e907380f981c2932a750a04182b6745a6bac953a04182b0e6001ce84c7072ac1cbd501cbe0729c18f906ef8032e9c4157d56957c74a932a06a36dd28106e88036ea18106cf818b0068a40181cae06fa80307805aeea718ec100a072956940281b715ec00a1bd06f980246f036e90201007106e85e00181cbf0729ae76e9a81004072905d000c1b6952e002072d818a7001cab072fc1cba071b81c66072d41ce0071d01ca23b013b06d9c1b41b2f06bbc1b3006f941b01ab3581a2806da539d325fa080639819ad06dc4406fa41a7ca87c65b076fb2a2811ae2dfc97800071c41cbc072c81ca4071ac1b64135072a01c7f3ad072eceac4e01a81b2d4c1a2507414b8818c18a9066f8193e060f819aa06bb01be219f9418e306906cb01bb2068b1cdc1a3f00ca97304032a5c41060ac0372a581773001c6d072e01b60072901c67070fcea41cae0818a006606ca4f06885380c06ba01bbe065ddd944001ca3071fc4b44dc1c7a07288e06506ca018a406295c8018a6edba61904197a001caf072d81cb0072d41b3d072844b81c76072d04d41c6a3a6134071e087fe06306c94c067bc19f0061dc1ae506eec197406cfc188182306090182506c9819ea5fe0770762f700d87540446d89c18e206ef819a806bccda7fb2a5a415e2dbeca7a040072ac1c79071804b41c73071d01cb2072c44981c66071f44a81c72071b04c01b39072a5f06c8819e60732f3101b212019eb067b018735fa072b85c62b054801ae006ed8196f065c05061f419f9066c8193277d77f75ff9ffdabc3c01e8ae89e818bc4284b0752a61b056c818720618c0070d41c76070f44a81c70071c41c7a0718c1cae071d01c67070ac1c65071a41ca4072bc1c6f12337f071e44b41ca606cd85763065a01969701abe06ed0196d06bfc187b067dc19b0064c1ded2dbfb194a41065ac77e47e576b4bf061d41bc196d73a34bbc032984c10d87538041f9d901d5d8c1b7a76606dbd6b96980126071d81c3f072a81ca4072941c63071bc1c39072801c6d072ac1c27071841c70071d4ded77f87f97fa601aba06ec01a7e06beded002ea59c106c8c1b6c16f7b7068ddfc4b061c4e06ceca0053215054c9d86c17be7bf0053103042e9d4e01751a60b04ca1d46810760db832806e3254e81001c7a072801c7f371 0x4008335ccc0103a1ccc0109e47faea318ac1003082e8394890888a37f0030e46ee00309cec0102d436eb0040e173b005075a41d37070c4014926b005270465071f80181d34081a31007075981baa007075941c350070b200a7402040187a418f600726a0b7264006074a41d74071e80141d2a075cdff40101d2b075c8c9400c1d7100987450401f00a4073d82c01d3a075b91809881d30264074ec2c47b898c1d28070ec8072b86a81be02e30708819630659018e60a03726ef0dca3280488c1ca032becaf63b0579098c1ca3062d840f437406da9dcdbeb63b292813b285dba4a04197351bc41c742232f4224001d250748c1fc7ac1cf1074d41d36074c01ceb43b0ac1e307e1e923e0c1bbb064f8db41bfd06385ba8c9c1ca0072a4af81c3607b1ff071f098018b3061f81b295e106f069d0193f332400325ccc148c9dbbccc08849001d32074c01d671e1066a41cff439073bc1fc1d21075a41d330aa075a07901d2e073a41d2d23c07c1e71bd06fc01c35064d4f0ef00c9871041c36fec8769041aec1fb5bd30f6ecba5c62b047f4a007321504c9d9468162b06c881807f96d4f88185acc1c7c57b0623606e34ec3200a875380419e4061d83a8c9c3694c601063976bb21681985c63b0614b186c10a98528040074ed0b41d2607307e230074f41c06ec1d3c070a43070ac1ae21f15b3))))

theorem ok : empty (outer blk 14 700 15 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 14 700 15 CC8.ok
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
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x15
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
