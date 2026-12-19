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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x107c1301221250a96438041f01ac21d0c6010b87438043e1d0e010a974380448d0c5942c1edb8769061ffb1a810a7cb96509048942e61ea59681b93c62b06e5318ac1974c62b05950c4241087543804906c075ecba7690616a586810740fecb880436e14601085421806e325d681754962b04023423a2262602252272331b86bb2e582416c389d0a582c10dcb82804372e0e0100b943006a2e50e8100b983004372d0e0113b0b400b8321043ea0c601a87fe6b07f9884241cb4e62b072cf98ac131b420a04372cc601007d07f000000bc12281f522222c22e22106f076cb621090438c02a1d8c1743b62b050dd94a810bdcb96529041d091ac3068402ea1cc10fecba807b2e5da41ecb876906a2e5d2810dcb8480469610ed8ac1007d47fc6987ec5f32e5d82411ad0db97480401fc1f11a31e30dcba880402a5910100a9765042a50c601683e90c601bac974a0402e9d18100fa74404ea7fec6a0436ea16011ab85a964a0650f18ac10854318043fb252010b4076c97e65b042a5d5201007806f879c7906c07b07b45c86c87ac78858c6cc6d02dd90fdcb88045c85cc5e45d85d0594385316712d0a03c02ea188144398f00a87610428d548fedba7690521344c4e1d00fdca407b729da41261ea58e8106f0873218041c1cea58a81072b4ca73a041d002e9d1010b51650ba4318050ea58a81006906c06e46c86885906fc6f86944d46986d05941cc3f6ea201dbaec9b07b261da41127edba949041d058b6e7b5ac11640b50a9621807b5884241c94d62b042b02a59520112f13e1630fdcb7804a30d00ca87004d127383b03b4f0fdc87804f4110ee493510ca582c10ef07583a962a0540c832080403214d014f723996c15001ac173123174502ea1ce010fda878042ea1d2010ba8758040261cd410fb874963b042fc3821d6592c1831960b042dcc86010743218042f81d5086010ba831806df250e810bd06300a8534050c6582c10a54318076a3996c1e65432904017a0f0160eda8769061ea592810fda8480421d0860184a962a0612a58e8174a962a042e1086010843218042e9d0e01b8c974a05d0e58ac1005a45ac5804f859c4f04c03c800000fc11330e216116c13216b0f20f30e50e60f60097623043e0026180c17c3841bd40e20a90b50ba0e7ba9c64b042a508601edc942904d062061edba85904f0620a984380403261001b5c984a041e90c6182c10fdc848042d5086010b5431805f06a54a962a0550dd8ac1bac875a041c8f07038c004ec4b81e82982c82cc3843f6e8e010fdba780429c013612712913212b0fb0bd0ae13712d1380ff0fe0af0be0bf0b10b20770a30a80b50b80b00e50b30e20fdcb4805244c6a582812bb6e9ce41edba7490428829829d086010fba31807a61cca41874962b0590b16c2ced321ce810b10b4321805f004a43c028c3f03d04803f849c2c84ac4b44884b03cc2cc2d02e82a02902941b01e01f7b6e596410a50a60a90ac0a842180612594a81edc652906ea3196c1dbae98b07b6ea5a410a9653805c0a87538054c5d82c100a8750042a1d5201edba869042a02a42e2ea318ec10a832180402618cc10a70fdcb580402e9d5010fba758042e94c601bafdc8a054ea58a81edc876907b7210a410b5321806d7210e81b5c873a06d7260e81e9843290418e0ca582c105432080551cc868154a863a042e950601003901bc3a42c02c41c81d00261d541875963b0661f996c1075321807994c4241853962b042a14c601002d42cc19c3883842dc2f81a01a4417b7261a4158d3800b30b10bf0650e006606700edb9507b661da41543fb68e010feda78043fb6a20100edba504036e8c8100dba7204036ea0813c50fdc9880403f72501283f661201002982902b580b10a20a80790b207a65a6dc74180aedc97690403725941069ba7c63b0429cc8601873962b06eb25ce810617c00aa07207d44000033c10ab07e0a50a00aa0720fdcba8072ea1da413d0edb964904259086013d050025d80c12ae7f71a8177b7190a41984c63b0661f192c1ba8c64b042a1d0e010a84318050c5d82c1001ec1e41c01b81dc000027c106206306107107b00fdcb4043f6e6201edb963904258c8601edb962904026188c1db9ec6b07b6e58241edb9769043ee5ca010fb973805c86582c1731960b042a1c86010a873180661f18ac1987c63b07b1884241edc6329061e5886810a8621806a3f71a810fa871804015300ca96704015c00ba9670400d400cba9104010000037c10000003bc100000bf0400c840810075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x1070ec9742904685b974a04ab48b4b8403a13fa3f03e23aa1301250db95480616a5d28184a973a048a4aa550e58ac100ef47a8cc830765318044e01841c8036b2aa3f33b83e93bb3bc330402a0dc112a0244a72e5d4a41b97c65b06e5fb16c11a100a974405cec5310904dcddb97c53b047d89fc2f90e594a8106006c00d8cfacec0ec8780ed04c2e3254e811c1fc9dc67c02e5d10100b9746046b41c8025d0cc1b74c62b041f05d0dfc6a01e01a019019419819c1fc027c3e53aa3ae1ba3ad322cba9769041e402a610812681713480875208041d430065325046e9027300e94edce9cea018399484241071ba9c65b07727996c1376149bc9c87b83b87c07c403a13a40097523072ea54a4184a953a049aca26e26d1bdec9752905300ee0dfcecc6b0e832e1d4a415003b194c1ec6532905d2594e81849653a061e594e811b52630b84318047b8a2c6a4993f9948241ec9732904c5d4828107e00eb0dc4c90ea0dcc684dd42e50860100ba94304c9c6cc36e50e01b8c943a04cb76e7f9ac1dbfec9a07b2508241c94e62b044d5a1733859961ae1f196c1ec6542907b1948241076543805900da04e9261600bd8de8d8cdf8e80d98dccdb4dd0d9c8ac5ec58bb2e58e410b9ecba9690492f93270dcba7804685f0b517a060a84b63b045e0025d09410097423044f5d2594a811b52290b6516748b17a8b654a042cc4904c07ec4c47402e8b304e0022c2ed37537137733a33d36436b36a33e449b42b88c02c0bbc5c17171605c84e42c45cd94802ea5cc11740b3652546ca10a582c126c6520b04ce843962b04bd836a10e012f61f60be12285b943a044cc019484c1087521807b2dd4a411c2c42a5d4e01315420a044b5d4a582c10b75438050c5482c100cc099d22a700ce4d987f4cecaf8d88cf0cd4da0cb8cbcb805882888f858459059802a61181220ecb94290402e6100123cecb652906a1ed96c113e84b972a06ea1d8e41076321807b2d8ca41a87b63b045e8025cc84107807a00b9852043f881ec248bc1e818a12d94e812ed077141f440b30a1279849621a049dc2d5054c828100bf82b81dc1e41e003312fe32b0f907a27307b07c00ab0bf4bf0ca8aeccc0be4cd82f82fc3807845a85f87901f81a02d44a0150c86011e50a432180489c78419420f62e112e0b12ac06b00498cb4c9ccc4c98be8cccbe44cc5ec1ec1947805b85bc5c04e5b0a9731804c5d942810e40e55d42c4b04b403b2e0c154b973a0419c4a100b875380402e1d48100eba8404372d5201348a402e9d58100ecba7045e48c46b5ca83a048c88d403212fc2ea3262ee2ac3272ed16f06f6458858c5903f04843fb2d20127e164745805a8372a120116aeca876906d3260e81dbfecaa045f83f6e12011a10b217100b8734042e0c860100bfbb2e10e4100ba842043d89d002ee2ef2f90f90b784b973a043d402bf2ed27e2f32f92e82e02be2ec1350610eecb97329041d0aa940fa00b974204e0b8731804a88372dd20126d2ac06c0ef973c62b0402dcc4810ef0dc97480438c3c3727f9ac106a782f81b018038018418802ee2bd2ea2f02b52e32b62b72e413862e58c424117c12a12b12c06f0700710720730e300b6325043d038f2e5d0a410097435041a036e9ce010dba8480402ea1c41ba87609049803882abb2e596413838fb2e4ca41278732960b047841e49f038c372e1601854b63b0550f626a16e4ec1085321805d4e58ac10875318054c6582c11fa84b953a072e7996c100a84ad4abcaeca88a80abb2e7b1ac127100632100436a152010fa8548044fea372de810a20feda4804cfe63109042869372ce81332d398ec10a134372d060141b320a0402a2754b63b05d5258ec10dcb75806a2e5d681b73c62b042a15060184b731a05505d82c10a8410804026822a27f26c00dba95042f08c42e9cc60123500a809a0a8889c9f099c9d89a49d47e03a8018c848100a9622040298c94100a9636042a4c86010a962080401884041cb9610904021d91410764218072e590a41) (cond (Nat.blt j 3) 0x156856e53b651c4fbc2fc8d43f8fb8fc92b12bc2f9b403cc2b0a006543704316754716846c220cb85329052c03d048c04e753856556b3f0501b03e4031951410f2469854962b042a150e01014d0c94584f4ef46600a854404056a53233e53f53c5650b51ea0e52fe36300b965504a90be81d9482010fdcb952090448610e54ac11d3a46ba8c54b04053952b56153633856453f4623e0582c08983bcefcf8d9ecb8759047802f6e1f152c1603ddb0fc107882f7b150ca41b96ec5b0404b652753f3bf1bdc6543290560754318043ea1ce01601d4032f53b5305360680690b60602e611800ba87204b00cba8504052a5305334af4ff4be5205380a30bddb8ec6b053893810a4ec91c5098ed802a1d4813af1e4101b064b7152e50c7990c4241987e64b04052e5285304aa5334b94fb4222be14d06c4354e80dba758041b2e9f192c10ad014ad4954b53dd3e14c152bb0098643042a72e1d0a41cb874390402e1d1410f03abcb84329043ea1d6010ea3fb1a810a57c18c1892f804f00a864380402a19101c643109052a005244ff4eb4f9073621e4c8681879641a050f0df82b402e58d41546321a072e4c8241075410805058c8281011cd2893d13dd38d3c53f13f4a98b477987643904b00b964504184190c8601cb9432904ad61d650ec10782c00780804b94ed47b4f646c4f04ea2e94db5cac801d94c81cb9653904527d0864218051b41cfb6e19241cba96490442a5013b93c13a91d52cd3952fd3bd2dd2d9390d54ab11a17444ae61d90a412793783ea0740a70ac0aa3323e036942836d0db87580419d1ac03b19141ec643290419d0f01d90c601759643a061e590e81317420a07b10c42410dc975804c886d6e5f10ec11360e713e012dd3910e92c4ba0afaea1d9241a87b64b049afb2d90a4100acd2992e92d138119528cb1a106a4381c527c08eec1949012cd1912e50d52c0da32e590641437006421004184c95b012c12d91ffb2e5924113e364001d003b2e8c106d00aad2c92b11f92e12dd0b91ed1f51fd0c01cc0261d1410076536045dc180cc0cd058c36e10e0100cb84504c0db87180436e1ca01461e50868146a87a421a061ea58a8107a06506c87a943a05194cc6e9318ac1b43c62b04036e91010db43180404a74a947d4a346c4a83ff0e413c26e1f192c12312323317c1961e595281ec64209042122321123325011b0021d51011e6264138011991dd1f4fe528c6208fccb0af88b436e1ce0122bcb876490403f642547147e4634a046627347447a46727522822922a4f2e588241ecb9629050a09e124c8e87ec036e61010b83f5cba9629056786ccaa489f2e1d8a41cb8763904aa10c5882c1317620a044e4aa089059f2e58ca4174a963a042a58c6012b03220dba74804ac0c92e9fb1ac117c26a33706a27500db974049a82f836dd5201225531620b06dd718ec11b100f90fcd1b90fd1b0c8d0d50d10c4be44e4da43e03bc9a003fb2d010fecb78048a029cf932ea58241cba9659072ea58e410feb988043faea20127400dba8404aa436ea0e013e0ba9ec6b04600a983204afc36e0c60106c14d8060f30c29c02a5d5010a500ed90f908d09d0d109836e1d201cb8753904ee4cf0014c84010ee3e60782e80a95218042a54c6015c5ee16a5ce813ec0073210042a5c86010097421072ea50a4185a943a04ae0316906213eb97c63b0436c99cda0c18500ea4ba0ee10a1088fe46fc5cd03bc2be182a5d0601234642afb6e54a411873e924e845801e12264365417320a042150420100e90fd0fd45b8edcae4b843ea15258ec10db854806e1718ec1ec6310907b18c8241749631a0421d042010ef0875418045e881e507f2402ba3ec3f900a98520401d4c8c1360164cb953290436e14e011e008e906c04d440c1e803fe3e62332b61436e5d601078 (cond (Nat.blt j 4) 0x439c4b006a467e6786715fa6a366a6776730a5421805480c958b0d943c93a089a9d6d8ec15bb00a8756056856d4fd0295042013f83f5271132281e3f98c82413af019959e19c99919f5180f848843b56e55ed6d96efb254ca41096ec066f66b663a8dcb5a07b2d4ca4174b531a06a37256813a43a8cb7e63b04f90067563c5af33f5763ee5aa019d59bd9a58ed8e19d18f19907e17a179c3912e8bdcbe09ecba7390488261f98ec12203e040e8c066c6666706656356716726336396384345ed0e14b73ac1f546d62662400b9734042d9033d33e54a873a0692e5ce810dcba4804bc72eba62c1ecba859055a3fa61da415a2dcafe9b0559c3729520132156713b2e94e41bac985a0575a4018ed99036e9520156dbadc98a069725ce815b2019898f19818d90d58c58d59858a50f50917d01a41a8ddd6f57947953e02c529d0e4bbc372612013715c32e96e5d2814e452456014ac8ac02884018e58cd888788b8b2eb992c147f47e018dd8c58f07821d658ac157643b752a072fa612810cb431804062c6326365bd6385ff62962b5fe6216276375ae1a20ae0dcba5804aed0ed0c42990c8fe46e8ae45f4dc51f16c94a12c56c46c5c4b52e4540372e0813e700ecb850495e933600b87320696e1ce815c5b002e60d8168294c86016818883610dc8738048853942b04b9d4b12ab21f996c14ad0610189d88568d7e98b57cd6c97d17d97f18b0ef85cd69c5b52ac1f11c86c05956815fd2aa9ee10e810a80f7fe6432907723f9ac133a0dc985806e3725281079879431a061650c6810dc871805900cb8700418c05f65fd5f75796225e95ea5a816d0793fd1a62a547d4a12b04f44f133d17d3e54272a716f066349dc7576575a7b943a051c529434a822b6e9ee55281015d97b57997e97d17fd7cc5a81d8fe868ca891e91f8ab56885995e858109038da47b4fd0741330f0a8dcb4a04cf01ca16d0c681017ed7dd7c57915cd7c17b02dd086011625763be3f706b5b00da8738044d16b4a9c9d402e5cc814f006c0dcb73804ca72df992c12405f55e45f15eb5ea5e85ba5bd5be57c5e65f656d16117a2794714752a4163684f55c44dccc45c53a0ee55c8fc819802a61c412b174598593b2e1d2413322ba859421a04b202fe16590e8112ba9b643a05698dd84ad693b6e4ca41fe6420904aa0c813b4a8c3725ce0146a42146ee6542090405b35ec46b09643180401d0c4814d5fc553e015bd50e50ac146f7b6e7996c1017982a8fdd18aa16d92c10a87518042a144201517320a0405a846000754310519c02dd4d01cb7e65b0405bc5b85a45bd5345a55b226043843c1243a03b90db97180436e5ce0156e5700f4249dfb2e50e41cb9e64b044a8297990c82410a87108040250c481719320a0436e4c6012f0015e96b95ed6cd69d6a00372e4410fd13623542d4312602ed12d0f937500ecb95048a0036e5101434ec943290449d4caa3725281ecb43290436a1d6010fa428441c10cc6d8bca1ee55281014856a95fd6ad5c95f16954c15b95c4df81c03d89b04d443350bb0b10f152433413736712f316420a044ab2e5082410f70f900ded5f15b93f95e55fd4b568969c1b43cc9a44c90890992953803c908d09c712c07153247d23568488894271285b015e16856995a93f55b94b04ad4c4ff080ba8438042f92850c90d76e3992c100b8544041bf6e3996c1066429015a15955d549d5f15a568559d5dc19d2f4f0ba872804fd836ea1e010ba8718041940261c9413f74792fb0dcb878043f6e1e015295264711f427b821960b04fdd4d12947a7f994ca413670ba8218044e2e3294e81ca8e62b0772b996c10dca87804036753a573 0x406fa77e76a7a376b7297a20e506e5fb2ccc41d9cc5bfdc95c9dc999e9cb1cb5cc1672e63a26b6a66a76f56f66f773832d736060b83c62b047984c62b0402610d415fd36000a8312076fb26281062fec976905bc8077c76477b7777227630677297276337257263c2f97d0432a6ee6ef6f073132665746aba4c63b04036e90810d39c073d6ff77977a5be67406313001cfdddd5b1dcdbf9d81de1c95cb51a4a071072317610a07fb1842417247294518c4a02e17b9bc9c94c904cc38296e5ce81ba5c61b045600294c40131a750a059c61d6582c166f01cd1ce1591dadbd9d99dbddc5cdddc0585bf5c95187fb1942416fd7226f86f9fec632906ea718ec14f217e6e96f86fc6e2bac873a04f6bcfec876904368c860112b00da534041bf6bb21681666853c62b05080076176572c6bd7666ec72a72e1720a800a974605bcdb85b9dba55b57c5bc17f1bc9bd02e9ae5be8bbffb1882415742caf10ee5ca812b96f500cba4505bd82e9086015a2872960b040290c8415a1ba3c62b058e836e8c6012eb31a720a06e9f18ac101b81ce9cef6fb25281dbe984a0403fb25410ee015ac984201be5aedcd9cd5bf5cd1cc1bf1c9dab03fc1ad2f97856b432a1d2010da874805ad41d460076432042943fb2d60152c2e642d4ee2eb0680660d93fe09b81afdaf1ab5795ad5ad16d97d0efc3cd7c15dcead5d81bc07227316f872572b0dac852b52f32b71876b46e56b32ba3be2b301bd9c85cc148dbddc91ca802a1d1016b00715a666a62c00875470450db984804ac4bbcc8b2e1d8241cb8732904e9c6e9ab9afc1e5ab4fecde12f806a06af7247286f16ff6f94fd6f06fb72972a1353bd6276206b7edb961905acd7f9ad5a90025d84c167b0ed6ab6bc00a873404de5aa401d8c4013f66b86292fd197ffb719424100c653504e899d0dc53ee0e594a810e33f0a4b983a0559cf01ba1beda99b9dbd9bfdc81c85b99ab98e614a582c167b6a36ac5f56aa6ae0a852180423ec5f20b128c66e5645310bf33f5f6013c5bf53d4ead0ea14a8137b53d987c65b06eb26128101bd1be1be5b859fdbe98cd7e947543109059eca6a76a66a36745af66c5f76ad0aa6376ab85b973a04ffc74a9096f006f167c6ec6f56f66f76bd6a16a53e45ea5e9622b4c973a042a00372a1416640ad094e83b42c18c838c39406796b736d5380fdba480406f16f200dba8504fc4b982b4da8b942ad4d806e16e46ee6b746420b2742f22e42e54f1b97ec6b0519d7b551d8c68162c2e52e40198dacce5780a8741804180c3b80c06bf6706e56b16bc6eb2756733ac26f2722ad01ba1ac1aedb919bdafdae5ba5ba98f0025d8cc167200a7634058857a06c802a1d5015fb43f2bb0db9858059c844fe63767e2be6362b70be06752bcba543904cf83f6e9601019a1a989c17a56f97e552a58e8101a9db81a91999ae18cc02a1d0810fa8748054d97e96f0029d4d015f61402ea1dc126a27f43a5b75785beedb8659057cc2a194e0101a81aa58b13dae9f14ec1ba7c65b0453231803b25941c985329043fb262010129dacd9edab8afcc88b945d006af67a986532904bf7194c42411a85ef00a86540406a96af6ad67c6ae6a26756a367667e0fe4712323313e94f462a63863237163179888bf58854b031cc8601007432104de59077331a54b63b0495e700c7534045a7b953a04fbc4c579b994c82413b927a069424849531a0406a167b67466d67a6760e85e23296303690f628b00c9757049fdd2d8c6813b43b13b5))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4ba8bbdc65082814a707f2e100db98204bc80372618127f4273f10db972805ca508681060d11adcb1ce85ac39cd3ee1f18ac1603a801d951816fe7e46280616290afb9c643a058cda8cba463f86313aba96dc5b050c9942c14a7dc5310905be61d314ec100186d061cc183f061e15098c2c16543209072e58c2416f46f00018741310aa54182e2be00183b7ea061a0eb512ec01998186d061c8183a7e90619dd91d844f42d81c02e53cb2e595241fec65490474ed6f000a7544042e9ed69f6e5281a7db95a072e550a41879543a0418203a524b9000619c18657e1061a81831060fdfd81a04d4e009875305b9661d50e41cb97549072e5902413aa5f10096427054c8aa8aacea8dd00250c9413b5739421a05ff8db4ab436a1c6017f7eda864905df5c65882817b44af7a6532640b043f1eca9f6e4e812aa5f400182f060f5ed0183206091cbdcb0029d50410087541041852645dc99c4989e1ce45d8ac14dd086817792855276b942fcb97439040258c9c143b759321a040060a01836060ddff4182b12bba743290538c9b1ee1496a36e528133d876943b05d650c6814f44350e54200018237f9060b1ea01826060c05b4010c40c114bf3f990424123e3745ba759621a056e10c72e5d92410018277fe060b1ff1fd1e8c182100ec961040261d0c11660f507100e96430403b190c1237b97c64b04e84ec10a81c8391d65086810feda58056f2976e528101ff818227eb7a97f777a0608c3b9ec9ec43f1eb9df5be5ec1dfddf819d45cdba1d2586c16f437d15edd9e001d0c40133b7b45ba4ae2331b26b1289f88ece842e550e0137a542960b054f59fc4a59ed2e1bf407e57f97f27a47e67fe7757a93697a767967d4ac6f43797ab062778779063edb642905eaccd9dc47d36e7992c1148d8c4a100ba87004336846b27a2e45b40b8543805be1ccd9d8ab59e807ed7f97707bd77f7e127e00e654505dcc92750db870804cae1e5882816720b3676b84c62b05bb1dd89ddbc76eb992c1dbae65b058d5add8d02e950e015ab01da1ee1dddee5fc5f95f8dd90cf11fdb8db81db3fb190a4100ba874047c07947bcfe49b19cd8fcacc8a9dc99ac990c8c7c8da54b52d47ce165886813641007ec7e87737b47b57e17bf7767770b877a0a045de1a91df02a1d020112266412e0bf07437a06a1b7142a7fb188641749620a04dd105d882811ab77e5651d2c57a0301f95f8df9dee9ef1ebd6f19f9fa1ec1db81986cc5f04a82cd9801c0dd87d0291dd9d91da9db17c1dc5dc9dd41ecc77377467f7772802e61081a5b984a057959ac477b4b77790781794b45be543862b05aa97d466e60ac1ab46233d4383a84360e726443b852a0407e07be7ab6797e37aa7690f976c76d6e86b976e63d73743235cd8e9835311663b51656f8548631a05b8c36fc6fe26a7202617c07e07bc7676777a87346390f776a76c76f77025d54981391e6f43b31636f66c2a61520116c6fe6fc01ed1ee9ef9eb5cd9efdd95e9decde98032d88c1706a45c84802a58d8198db02c5db1ce9d81d89d842b03d1d9dda1dac1c403fb194100db96507b6d8ca416b176676afecb969051a10a129d2a04c05b44e5db5dbdcb9cb50db9e63b0551f3a4b953a053f0b37bb87c63b056d93d76bb2e281854b62b0403fb69011600fea74805bbc3dd4ca582c1a7ecb5a04e8ed4f18ac152c84b531a0407a97347370e40a1118985db8e63b0402ea0cc101dc9dcdcd53e44b8437d52701ea5e95dc9dc5cc1bf5a801f5ce1c99cb1cb9cb4fe0b6220e073373573900a983105ab54b9af06e8dec4ad495afa1258c6810087540053d40261510113200e653505b84891b8e9ee14e81 (cond (Nat.blt j 7) 0x402e551412fb125a8db95a046e9cdc6ee6150ca410618800668c19b7066c4fc939138d39407af066e819bc065fc1961066b419af066ac19a2061c419a1066d819bb066c019660658c19627396f356667d67c2a77c3f50816f81d93a418003258cc14ba06000c9623059d02941cda99a1350ff286d418ff6c1881c803b1894100ec635054c85abfb084241fec3209041a2e5b086c10760a44b84b30773fe0075102041dc1801e0025944010db9518040064d819a27a4066ac19ad0669819b1065dc19b0066952894ed9c81ad2f8026194c108632180402194c414f94ad064e14c8ba53fcb962907fb70ca41876dc3b06a1b70ec1a85dc3b042a1906010a865480529d28dbfd4ba15370ec1edfcb8a043b6146010ed875806164c86817fd4a34a44a501dd0197b066801967065d5989b4ae26e13f3f54fb47e47f7fc4a14a24a34a4001965773065f819a00658c1925065c41973065bc197a065981835065d41974065fd4a9966c6610076431041a819290649819256fc6b663f26afec9629042fcf8968184abc987639051f1866e5b0cac14fe0f70e1177063844653d94062069007410207b70c824147d6dc74ed9e7f512d12b001977063f81979065e01973064fddb0196e06580196d499941911f8192363a0ba77b4d2986b4ab801d904810b4749651a04025d04c1477516320a05d2544281191dc5c0bd51d029d952010096540069db70ec15777ee570c6c101d8819690658c1934065901936064d58c0947ccb9410906e53086c177b70842416aa5b70ac1a54dc3b05ed4bad1a80064b9cf01967063b81963064bc18bf065a0193d060dc0190c8c16344c18f26290a93ac56a0076534051d002e58941cb921090539e1d2486c14be874932b0429d04201541620b05189191518c828143e759641a04ea0dedc65502817b9cb954390429d506010ef0018e07f0064a81921064e81935064c01922064bc02a1d1413a34370073101042a1cc2015f206390a881ec032591c12018b92d0f9ed72e590e41c98743905ebd0cc1e92fd0d0187a4360e7a74dc3b050dfb70c42410a9410806e530c6c100192f064c018f6063dc1924064a92e3250c42414670fc6b900a9645057bce952e12e80063f01927062c818fe0648418b92212770098433072610ca414330700bd061c00063e41921062bc18ff062801926064a818fb0649018ef062d418200732818b61fe3f327426b4ecb87ec6b0480eda748043f69d201da8ec6b04a06bdafeb8a0418bf1a4eb9fc6b07f18842410018f1063bc18f9063dc18fc0629c18f3064881920063a018e90648418ae1f606ba87dc6b0418a21cfa938c8d803b2d94126a1f69fb1ac1daec97a045a36bae62814a422f236362061bf25cc4241061bc18b00018e27ae5a86fb061f4187e0018f4061fc18eb063bc18fa063e018bf0638018ee0638418f90f5666063987dc6b043fb66201d97ec6b0478418a32321eb5e35e4a4db93a0693718e81a4d973a072e4c424100973130418a6061941864342e8fcee4f14ac14e5a7d963a0538402a1500100ed965049bd9a418225b51667ee73700c631304182600dc62607fb0c4241060988b80371494107d6a93714e814e826200ec535048e365bb16c15350018b7060f1ae418ba0638018e5062b018392211ba749321a06124c86816e6a5d974a058f89852d105d9428137467553009f887f1fd98e80062fc18bb0638018b50629f2e5d8e415a146a0777f94ee7fbc653209040062b418b3062f47228060f69f719281daec98a0418210018ac062dddc018b06ae062d41831062bc18ba0628418660b832069af4bfd2f58329650fc7d8694485dd14bd295d250868142a0b40777653230ea8718041dd09cad4bd4186d55427e4c03b718c12c01d95081007541305cc72e1d524106d064005421004fdd8f83f968148829d486013f73e17f83bb061b6a1bb12c1a7dc65a04eebfb1082417eb653c42b0407630609018ad0628818a86a1061d418a3061d15a2a3b192813dcb18d8cfc015080c16363616b13e4a8ec65a07195082414243b7392d50edc5209050643c52b05c980061e1cf1ff418a6061ec18a167a061b8186d0a42ec064060edfe9fe4fdc194036a6101 0x41ab26605f6666069a19899841938064f02f820eb064e56a14c97c53e96c8ab1798aa89c01a600b95b3328001ab206a801aae06ac01aac069881aa406adc1ab106af01aa3064dc193b63f0699cc07d07c66e6e3069901a633a8160060e94f8fe3b7258a411306b0c954329040150c8c10087546061f7256810b20608428aea14ca41ba8c95b07b7f2ea810d85318042ab63b2568100206954006a881a36069d01aaf0689c1aab069e01ab0069dc1aa5063298cc1a3a101a3b060b94c8fb0a91ee8183a060ed7a58e522032a7064ac02e5d141064b96e0006a881aad068941a75069c81aa9068d01aa0069d81aa306ab81a393ea060b14c18c41a3800632030418077b72a1060dc18385e66363da882f41a35068d0de4e8b2e58864137f3e237a1bf2e406b42e060a18f951d88681425066b1aac19e50753208040069f41a7b06aa01a20069c41aa4069c01aa9069dc1a7e068bd8b09f41833060d17898c82e402e61d810098733041a32068bc1a2e3730db98380402610c41094321804025d0d8147e0087436041a251419670097544049801a1ac0183b6d94e415632c0069981a7f069b41a745b876c235cb64329043812e569d1e80069bc1871069e01a6b069841933069901a72069f41a236a95ab009652604f0689d8857fd9fd384187f3419b867ccb65329040254c501661879531a05d254c681a95b42b048d9799384eb43f87ce1ed95281063c44dc18f50095410042d55f9c650c281543620b048a4286a576d2c106aedb4209047b80069c019e7068dc1a65068e019aa065c52b4025d50417e426a06f0b173c0735785a723e5f8001a69067d01a6e0698c1a3647a067e57c41a230a87328041ad2c92cc5009731105ce54c68117a00b9535040067bc183d069901a69067801a3e068c419f44af5ec5fb24a15ba40150c4810095430047dc8e1af9ad84a019fc225739541a052fc7edbec0068dc1a39067ac19bc060e41a3a069801a65068b419f0146061a19a019ed067b0cc57a1ee801950d411e77ee7ef303067e5cd5fe0019480416b05be6fb7f00018f8060d81a38068dc19e8068f41a62068d01a30068a81a291be067b402594c010db953804cd4a5e36af579060e402e594c15e84f81b8353e47936dbb16c14ff873952b057a858819b0069a7db63a0402d90d41135a8db64a0579819bd062e53d40066fc1a2b068b41a2006884182d068e419ff068b819fd068d0032e55410678c19e0066fcc90cb6e5b14ac15ba3250eda878050f47d4036a1c815b0062c15b8182e062d16f93b81d94860142ffec5209053b72d484241fc52109054e93c93b2a5ad4ac1b96fc5b043610c6010da964807b6bee6c1d8eb94a043fb61e010019af067c1ff41a24068a419fe458d55d5bad6d01927066d018a559ed0d4a2536420a0531e74720dc654c2816270019ec0689819ac067e019fa067d9fe81a21067ed8c8c5b1066c419ae066b4bc82a90c96acd8838838d6a41a419653f937216c2c19240649d3c54e918d8943b69d6010d8a1d52486c17790c00688819f8067ad372d5ad6f30019fd067d019f6067c819e9067c019f7067a819a806889bbc19ad066a819a92ee0a633e07771695d658c6813454305aa1f052a406d01816ac29d0c6017019b598743290532f60ed8748041ec0067e019e5067c9ea14911d51d807f00668819ee067a819fc067dc19f10679019a73383ef6280065323056995f86cc193500875370435d4c601506b43b69c60100a8712061e58c681cb6310904e0c187175db94a05dfd1b51b007e7065a819bb067a019ee067cc5d92dddf55f1df94b000679019e60678819f1067b419b90679c19f2065e019f3067a019ba065f72e5d8a41437c987629041978065dcaf01d150bc57500c96250419096bc4b30054314053dc186a35488a57506b06d87db63a061db70ac106687fb708241731920b04032480c10019bd0678c19ba067a0196e065cd5b4c91d00b9623056f1cf16f418e84770648429d4c60117a064b3fb6d8a4106285db63a043b6152010019b40db94180402550481)) (cond (Nat.blt j 9) 0x12fd4bb1f4723581a2b064b018b4437620a04b14186b773ca7543905dc0ed4025d048176c0d97418046ed5076065d90b81e4a985dca943a0006c801b6c06de41b6206dd41b6f6fd1aa72406c952d82f5a8c1a3f062906e88066ae165cc681009541706176e5281009751204361442010b4001afa06d981aeb06cf01b6f06cec1b6206ce01b6806dd41b6a06da5bddbf42d81aef0a406bfd2c03c4197c5700f7068e5d802550c6010669019785af0da8518056c09cd4650c28106bbc786e57192c1001b6a06bd41b3606ccc1b6406be819296ed0d875480418fb1018b1503ac025d0c41065d42d56cea6dd528106d70006d981af106cf41b3206ccc1b2f06cc4193f06d801b6106da81a2107806bd8ba529c781bbc025d89c16ed6fc9853109044a4021d4d81129066944c48178166061c9bcb2ea5ca41a97b52b04365cc601009731204193f1335b1131b9c653a07fb194a41068ec9b41849b01b82bc006b9c1b36064d41b2706ca01b2506cf01b6206bb01b84844884a81c418bf12b1b63819647ae064e84b81939130ec521090419f1131621067bb63ae5e81061dc036a10810eda848041ab60fed848042a4006cd81ae106ce81b3c06bfc1b3006c89ae4021d508173606706a06b9418b86ff061f5fb1f0ba754804477506ac9afc032e9d41065b0196685a963a05d9418786e71dba0006cac1b3106ab41b2a06c901afe06bf41abc6c369d5201067841941ae01aa6b916f064e8ca8db97a05cddb901937061f8025d4cc16e4204fea16d8ec1061cf2dd4ca41daecb7a041a7716cedfcb7a05d76d8e810ed754804006ac81af306c9c1b216af641ab60a006add5258c68172573272672b7f4001ab006bf01af206bf81b2b06c941aff6ad68192fba87629054dd882816b26ac0648c1ab33fd060f51009754004193b72e16e5318ec1b95c63b045165419530a04006c901aea06be41b22066e5006ab53063e41abc3b6a97dc6b04894e001af606b8ca064d4032e5d41a97c63b05aca125cc681a8b754a041879001aee06b8c1af706b801af006a881aea06b901af106bec19b267f241aa607006a9c9e85c5a81d6a58e816a17a0063d91eee9d4ca4136000cb63304495f88eb1bd1bcc18fccb9753904192c0d9754806a5f6dac12210eda988047fc1880069e81abc063a01af406bd41ae806ae01ae906bbc1abb1018ea069fc187267f5f47b62231af7b52e2622063e45139cba763905ab06fd78818a8064fdd6a592815f36ee001a7706b8c1ae506b841ab9063941af006bc81aec069a019a706b9c1ab806b981af1069f01a79069e05dd9d0ef45d4a67c5f17b31642201ac1762332bf5ff6f45360094313044d57d86f002190c411a9061e45c1ef0019080c126a23413f1342ea068d0f8402a1d1812baa84dc3b0599c5fc5d17b46b822a527e5ef2a05f01b15eb1b0536002a1d4201527759410a046b17b40069b81aaf06ba41a3f065f81abd06b8c1ae806ad81ab04f4069cd9ac1a727180a90a867a141871065d0eec1a6a3b6061c9e8cedc38c4ac18736717c18f00688819e952509bac3a09060f43d01a7d0f7672001ae2069b41ab906af01ae606ab81a7242366a0f70e5547620a050ec2a1502017b26ba001abf06ae41a3b06b9199c9093aca8d4e43c98d43bc19600e8001ab5069a41aa906b881a3a06aa81ab806af81ae306aac193e065885fc680684ae99981a6e4c29028d9d41a6d5d3bcffc2f8499a067f548036e60f32b70e15545d88281061b018ff5eb520061b57ed2f99ac00699c1ab306aa01abc06ad81ae1068e01aa9664069ad56019fb4fe060881a6c3fd2bc0e10e54f0099a81a762e1001aa606ac81a6606aec1ab506aa01ae006a9d98c1a6b402842819c81a6a51994ed45f05f5990025909815f86680da88186c42178eb42e960608019f9067813f02f018347ac007432304ebc6d4ca42f46e000698c1aaf06a941ab806a901abd (cond (Nat.blt j 10) 0x45841876069d41b740629c6f818a4fc65329061f6d9681da9ec6b07b6ff1ac106dec006ee41c2e06fe81bc1bfb759620a04906efd3f43c53955f2e9718ec100a8751052fd8853d01972bac653a0419727e1001bf406906a070801bb4070a5e521564466066a818f6523150b0006fcc1c2c068067070b81c22070a01bf406ecc1c2106906fd41a26066e8c61882817b6294701ba50689818ed5f7066f818ee7ec7b71a0063442e5cc6013bfb6e5a4106db51bc1bb74f54700e94bd063b9681f0699fb65cca410097323058e450608d6a8c548731a041a257fd0668e12e4c68106895ff6e3194e81062f9edc1968001c237de06ae81bec060769620a050ed061882810a80a984180436e10601061b402e150417b147a0658818b8063a41b3d065e018e8001be406f99a381821068841973061add25886817f97af7f80658018e6064fc006f881bfd06fdc1bf106fb81be306e89706fec1ab20714c183a062f418be7a7301bab3e4060a94e1fc43068e418e0462090d1fbc5c81a301261271c4a0006fe81ab10a17eb1849849c0541bfb06f841bec06f801bf906e801bf006f881ab0581bef281ba94ef06388c65882816660fa062e818bb7a31f70648c2d441251240f843f06bc81bb20b77ab064f1eb03062d0197506885065882810f3238001bbe48187d0fb06aa01abc001bbc06ef41beb06df01be8481bf706fd41be406ef9106e953ae125882810db9818060658828106db019ef067b83d3f2e5da41067b019a42818b3062d1df001884141069e84f836a042010da840804be6a2dcc6812f90ad4a12edf194e81b54c63b04187677ea8b541a04192e1612ac0eb001bb2141bbc06fac1bb806dc01bea06f941bb106efc1aa006fa418ab062b1dd419e4065f0036e600106d8819e277306c8c18a806c9418a7fcb652904516e2819e30a7060d4183742d067ac1a251e6063c83cc2903d0bcc4d4bc800c1be406dcc0081be5069f4006edc1be006f941b3c06f981bb306eb41bac06ee81ba906eac19b906dac1be4069edda01f1da48e81b703630f50f2281970441aff069841b2106994906cf82f418a406781dbc032d94c15c5a987f0061932d4c4241a87b53b0402d50d41067f9ca87b54b043065b42806f818ea07b07c1af1adedb6529041f83a8ba83acba44b0006ee41bb306ef81b3506eb01ba606e8819b206e903065a4a068e81a3e0ee08187d48183e45d85d9c1876065a931af1ab1ad001b6306ec41ba106ec81bb806e941ba4066c42065a090ea0ed06da0193b7600678818f57630699c1972065a41a6b066d9d981a6e065a819b5001b6206edc1b3306ec41bbb06ec01ba006e901bbd0e90ecb96c42b041b660659419646fa3af876a94b05b9819bf620cba940905cfdcc6502c1067d1d943a1cc60162f876ec4b04ca0006ec01b3b06e9c1b2c06ed41b7c06de41ba906ed81b7d06ea81bab06ed01a6b0e506d80ccc8a9ce5ce01b302dbb81961067c9cec19ba066c02b5cfc21b3062fc1c81c5888ce41b333e60b42e00e12bf122001b2b06ecc1b7806ea01bb506ebc1ba906ed01b3a06e881b7a066a01b7c29bb5cdc390196073a066e42b1cf8021cc4811a4009764305ba41b2d0e506cf41fded436a0c6016e9a8b643a0418f33b47620619436d94e0100cb655072d950a4117c060b45e81865006520304006e981b31065fc1b7306dc81b7906e801bac06dbc2e02ec1b36064a5cb9cd1d2f663a73d063b8a064e090787ae066b819207e4061e019bc0eec974329044b5acd40f8081b23730066e01d0006e901b7e06df41baa06de41b710b91fe72d72c066b819a40a15e5ba87329048b1cc83b6a16010d87318043cf63b25e810fed85804006de020ac0c006e881b6906d981b7006dd82bc2c819fd068b01a217281250669db88006c9c1b7306da41b6306df01af806da01b6506dd81ba00f61b10f700cb97304032a5dc17227280ac06ca41b2a 0x418ee06ee819f6066b81a6c066ec42c8120276063064b3f2d88241069f69d6d8ac11f3001d27073b41cfb072b01d210679c19e8062c4361c86011b8a87b62b041a79edb6209041926568001d23073a41cfd073dc4f81cea073c17c019e30679018ad06ecc19ef17f1e700da852047901a780669c1aff069d81a6332dcb632090418fc063e819e9063ec0073e81cf4074801ced073981cef5660678019e1d87ec6b059d8eca7a056e9582d8f18ac10668819e00b400da844041b38169069ce9cf18ac1068a05aa92dcc68106f3fda83b62b043690420151060c8281068cc0073d01ce90739c1cf6072f41cbc1310738c1cbb073a81cf00678c1ba606dd0197a6e06a906ea802a5d841ba53109041b81c7b5e8060531630b040194c4c1662f653109072d94c64147b2fba74b63b041974301a28066b419b206fb4361d4e0106caa92dd4e815f6dfd96c1063e86e19f828c1b761ae1af066cc1ae0a73b62b0460db731805fda7fc6b07fb69da413e65b21ac068fd4bb63b2de81001cad072e81ce0072d41c783eb06aa0806b808cbfb2582411a9160001caa072d41b790738c1cab072e01cbe071a418680629819b106dd019b06ef5af5f95b152a43f3261cc42410073103048cb97109049d59cc18e33ef071cc1a353ec00b960307f2e58241eda9609041bbe068abfb6d8241064e429cce43b61ce01001caf07288025d05416fe06ae818e806ee0196d001caa072e03d01c7f072b81cad5ad0075313041c6c849753a041bb4070a818e5064cc1c2906ae5484029d4d813f23af426478301a6b001ca8072981ca2072bc1c7c071e01c7a070ac1aa806da81cb40f0071ec1ca966806688f5a923106d941b33064e500648849c1a6806ab419ef0f206694019480012a006aba9d2d4ec15ea52d4ec12a006dac55e70ea8748055f81c653f000ea984050ac1c23068aea5bb16c1201c213ec27c3a83bf471001c7f072a01c75071d01aa1072b81ca3072881a61065f96883b01aeaa73b52b04369cc6010d1cc19b51ae0689c18cfaceb04c3b71882412ea069840071b4193517600da974045b3b6a59641001ca5072841c6d071b81c2c07d070d41c34070bc1b7c4eb4a4639067a81c304ec4ef065a9b801ae306f8cca4b653a0439c0071a02fc3801a78072941c78071e41c6c071ac1c760728c1c2a071fc1ba0060b8182d068c41dcf4c9c401d9488100652060402594801069e4186600532120401d4c941531650b040254c94106cb87e8196b7e9064fc706fd98c53989982ec2f2a12d4ec106ae43571070ac1b72072739652a040071801c20071d41c7b0b6071bc2a82981962063a03aa10201067d419b406dbea1fb1ac10a1069cd4acae05cc006ff41c6b070ec1b2d06dcc1a7c066bc182f062d018e5001c3e070f41c640b2071a81c3a071d5ffc196312406a9c1afb22f0064321046e07e01b29a95b64b04183b081a7906a8818b0061f00070ec2b81c6706fe41c72071942bc1c74071a41c687fd06fb1abd8f98d41c22065f56bc3edac448883742e3070b05bc0070e01c66071cc1c6d070e41c640ae0ad0719c1bf8071c41b28065067fc288d06606fac1a6c064cc2a4372d46010dcb53804196723963b06888193200b95120402e54c8100b954204295fe1465882810095431050061d421d4420106bed0f4353f5a6061b4193247d060fc1a660794326a8060f41a652ad0734a20da841804aa418390ef063bc5912bd3f05d0dd05d4dcc6d800719c1c6306fb81c3c0a27c1bf74ad06fd54cc19bf4ae4fb067856f819a75ea0669819ee1318ec1068001c2c070b81c3a071941afc070a82842881c3b070b41c3c06fb01c61068fdfc01d81b62069ac1a7406ec4197e06289ffc18640628c193606fc0183b064b83e86eb2ea50e41201b91f402a504810da941804361d0601060c836e9060106bd50a418ae064bd39c1bfa08191806fb94b13d00071801c27070b81be606dea1f71968106dec18ab24794b281ba6300070901c39070f41c2207a079070cc1c25070f81c2c06f91fdc1be8061e82cc1a3706e06ce81839060c436104201061549621a046c80361d10100a97420436a5d20100a9540041a6c7e65f5181a3b061981867236)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1078d81bb8001e35075f00078d0183e001e330953218040078c41bab001e30076940078bc1a2d001e2e06cd40078b4f8c0078b01cf6001e2b0738c0078a8196b001e2906cbc0078a02f80078dbfb718241001de41a3001e2d17a001e2c00c9603040078d41de0077a00078d01e2e17c001e3317a001dfb067b80078cc1cee001e34078a81c37001e33076c00078d36a1d8241001e3206dac0076d83980078a81e2406f8c007893fb710241001e22edc540904006ff81d950201001e23077f56d00077f45f80076b04900077972e988241008fc1ba9008f802588101008ec29d88201001df4577001df2062dc0077a83a00077c01874001de80bf001def4a1001de60f9001df8077de61d84241001dea4a9001dbc077a548c0076ef2dcc4241001db94f7001db8130001db7fc63109040076d41dbb3f9001db40779c1aff001db3229001db2b753109040076c1ce40076bf2d0c4241001dad4b8001dac9743109040076abd90c4241001da8062b000769f590c4241001da5062e4007691a001da36800768a550c4241001da006dc40075fd6a00075f10840075ef2dc84241001d7906e840075e12c40075dc1d7f06e980075d87800075d41b36001d7437d001d73f652109040075c4d001dab075c41d72071801da5074841d7e075c01d3006b91485d82c1005421205521d4a812f0070cc01d5094106d80021d95c106dfc1b3707a0043214041d28c54310906d50c424106ced0e1d4a81069e01c3e063b8dc151cd8c1a2b071e01a30071e612dd4a8106bb31948424106782df195281db7e65b0436dd0e01001cf2075881d76075c01d61075f01d690758c1ab5073fd00052105041a3b068f01925062e41b2406f06dc06dcd141c2347d0b400ec65505990d9d8aed9314ac106ca4c61942811e81e7001c2c073b41cfc075c41d3e075ac1d6c06c84a88563206c981c30b97c54b0419fe06ca41c6b06c98989606c841cbc067b13eae5314ac1fedc529040075c41cf8075a01b66074e81d6700ba971065e9d0e8127b26f073fc6073b81a6106c853d08b5ef40075c01b63073981d35074dc1d64075a81cf5074f41d6e070941901ce806d941a2e0661ac1e2065eca1ad1af1b006fec9cb6521904cf69d2d4ac1141afa0da7438041afd06c83b6d94241ecb65090419f306d941afa5fc27546d276001d3d075a81d30074b41ce0074ec1d3e075901b3d074c41d681a806e981975068a81a2b07389bf5e06d841bfa2e6068dc3b82e43901c600708d8f81c610f006bf41aa40bd068e81b6406dc01a39973b52b048d48b18001cbe075a01d390759c1d2e06cec1ced074d41d2f0758868c1d3c075981bfd781973068986e86946981ba400654300469869c1d94c2010053101072d9442411a072906cf41af517b062881aed072f0cc001948401386905ec1a2006eac19fa066d569c1b3d0bf06e06bbc8841bf606d941a6c068c87f89b51b49b91b0abc0074a01d62072e01d3c074d81ce7074941d6117d0749c1b35074a41d2f062801aeb06bb01a220688c18ec5818780096430041aec1b106ca3f2d90a4100cb6430402d90941cb6420907b6e50a4156c06cc0193e12743e061cc36a50e010da753806a52d4ac115bf819f787fcb5a0401d508011aa325066d8c8c19eecb65209040170074a41cfa073f01a77539621a0419e82f406bd0bf01aed322067ac19e5ba75209040074c81ca8073e05b4187006aec1839081ab70ae001d24074c41cf7073f81b24073e01d25074ac1be1577072a446e41260c19ef1c68c193c16e702d45bc1ae51f31abfcb965905127c1f4005a01d22074bc1d290748c5a81cf5073f01cf406efc19fb067bc19f0062e55d41ca700ecba405b8402ea1d410da8628041b63121063d060cd5c1b6706dd01bb906da01b201ee0621f00a1065001d2b074941cff074a81cf1073e019eb067b018b50719019e907198ac00073f41d2a073c01cfe072bc1d24073dd7dc19ea067ac18b46bd067ddaf018f2 0x14f10a2d12cc04f0839620a0404ee739620a0404ec061c404eb4640028764ea4b6002875319420a0400a1ccc61d42810028714e347e002870318520a0400a1b8c6108281001e78427650a0400a1a81e76075cc00a19c1e75217650a0404ba427620a0404b85bc0028644b70709800a1852d885d88281002861073b000a1801bb200283f074b000a1b003fb7141001ffa00fedb50400a1981fea00286500dcba60400a1901abe002832077b000a0c4036ea4c100282f00dba910400a0f40372e18100283b079b000a0e01c2000283706fa800a0d9f8800a0d51ec007be15b8007bddef4007bd8036a60810028320738c00a0c94f800a0c52f4007ff52f4007ff802ea5dc1001ffc0739000a0dc03261d4100282b77f00282800dcb660400a0800372d84100282000fc9650400a0a41fb4425002828061c800a09c2821061cc007fb7fb2a5a41001feb07fffb72a5a41001febfeba96904007fa41fab07c84007fa3f2ea5a41001fa807c90007adc02a61981001ff900eb76504007fdc1fa3fedb76904007e841e34001ff9061f8007fe01f7f07ea0007fdc1fed427001ff607fb01df3001ff5eda976904007fcc1fb8070c0007fc81dfa001ff12ff001ff2fed876904007fc01f7507684007fbc1e77001fee07d98007fb402a1d941001feb07780007fa81e21001fbc066cc007ef0032e55c1001fba5ae001fa800ba95704007ed81d20001fb3063f40079d836a61601001e7406ef0007ec41d33001fbc009875704007ee81ef3001fb9771001fa642b001fa53f4001fb107cf01eac001fb0577001f7806db000769c02dd9401001fa506594007e94032e5141001f7207090007e841dac001f7e0628400798436a61201001e3f07190007ea00261d1c1001fa677d001f2bfedb64904007dc4998007d80032990c1001f7000c964304007de41f2407be0007de002e591c1001f7600b964304007cf41aaa001f6400c764304007dd41f6b76a001f7606ad0007dd41cfd001f67071a8007cdb2ea55241001f6572a001f65edc654904007da01f626fd001d606ef001d3f0076544040074f5ad0007cf01d2e001f394e2001f3800b9832040077e836a60e01001f3046a001f31fec963904007ce81ee507ba0007ce41a3e001f2106bd8007cec1f3167e001f3c06ff0007cb8bac007bf72ea54e41001f2c460001f2cedc653904007cbc1f290698800749c1a7f001d265ed001ef52ed001de6077b4007c91bdc007cb97ec007ca01f225f9001f2d07cb01a32001ef9cb65439040073f41ba9001ef676b00d8c36a58a01001efb1b3001ef906cc8007aa4d94007bf41ef7073ec007b941aed001ef5070d4007bd41e7d001ea4722001eeb1bf001eea068f4007bd81ef00729803366b600ccc02190801001eec6ac001ee436a001e7b06498007ae32ea4ca41001ee706ff0007b9c1eaa001e76736001eafcba632904007ba01ee2069e003286b500c9c0258c801001ebe06ba4007ab2ea54ca41001eb446c001ebbedc432904007ae019ec001ea6ba9432904007ab918c007acc9bc007ae41eb3068880075cc2a60c601001eb607ac32e58c641001ea71eb001cac06b90007a972d90c64100bc41cfe00bb81e6f001ea1166001ca647f001e28771001e270d94218040078941b23001e240759c00788c36108601001e210768400788035d08601001dfe062b40077f41d75001dfc074c40077ec01d08401001df9077f40077e019b0001df7070a80077d819e4001df57fd001df4070f00077cc1cfc001df20f4001e6106ffc0079801b7c001e3f075f00078f81dea001e3d0973218040078ec1cb1001e3a068f00078e41dfc001e384e4001e3706cc80) (cond (Nat.blt j 14) 0x4fa802a191411a73e80087417046a4db0bc002190c8126e5f747500c9c5b8ad58b4ab4ac95b8ac18c5cf5cf0620036a1d815b206d8dcf49b763b2d6815b2daecb5a043614860124a4e5004dd5b8026151c14e31a100c8059cab9898ce108ce98a98aadcf80369d50107f983694c60100b975004acc34bf07e8e94ed8ac10d0941b7173d005ec5f44e0400cc8ff4e80a80a955a41fa0a85b62b041be107ed436950601548721a046ac1e3e4b5a83b72b04aa1ae10bc3e802f33e836d071f53e41ef953c4370054310043f5ffc83a832d2f42a25f800b7532057e552e54e81009531104032dd5411720ee0f646f1234b23fe42aa84b93b0428ec53bdafcb7a054a002eb3e0365071d53c50bc3d95cdfe01ef13ae2c9ccabc9d91d58cc23fb3f956b5e45ba26d13c07bcd49ccf1cb01ca572372257b57952f06ca800a0e09c0ba8efcd901c744f00087532041e3e0075437047e89c039c32662652642203390a0dcac4287076645d82dd718ac143506be0189d1fa06595ea000a0f428380b97538048b10808b573b00a6f01b2407bbd0d01af600843210428382ac06adee1718ac1077dc6c004aa4ac0f33bc4260ef4b13efba8743904b84ed8cec1c6b4e70a0bc99c7b49a4a9428ea00dca8005c42e0cfb95816bc989c842a5d4a01064012c9d0f18ac10a6d2a371d281a8c754a0771fd96c1019a41925019a019330199c1972019981ee3019941ef30029ec0a6b8286d0029ad5f4002a210649000a7ffadff1ac10029fe0a6a429b00029e60778000a7ec29a7db7ec6b0400a7f8192a0029fd06cc400a7f2a5fb1ac10029fc4fe0029f96f90029fa063e800a7ddc8c00a7e2a1f6dac100297b7b800297a0688800a5e41c2d0029784760029b5078cc00a7941dff002975edbf64b0400a5cc19fa002972067c400a782e5f2d2c10029ad0a28800a6f419e20029e70a59c00a6ed9dc00a6a6ea7152c10029b846f0029a6a97b64b0400a780283c0029a3069cc00a6cc1dac0029b26b90029b1077bc00a5fea5ed0ec10029b90a3cc00a6e028330029b80a6dc19a50029acdc9e62b0400a6a6e5718ac1002974a95c62b0400a6941f67002971a94c62b0400a6881f6300297a4b10029a0b97c52b0400a5f90d800a5d90c400a5f2e530cac1002969a94b62b0400a59ea4ed8ac1016f429a10a1cc05bc0a5f619258ac1016e81c31016e41f3e016e0297c0a3c005b70a5e218e58ac1016d428b7016d01eba016cc1e25016c8282a016c41d7f016bc2839002968b97c61b0400a4fed8b102c100293707fb000a4d8292100293507ac400a4d01ff00029330a0ac00a4c828690029310a3b400a4b8f8000a4bc1ef800292e073e000a4b41cee00292a521620b0400a4a81dfa0029330619800a4d01eac00293306b9800a4c29ee61681002930a9dcb4a0400a4ba1f72d28100292db9c654a0400a4a019710028f9a9b974a0400a4ce1e5d5281002931072b000a49418b40028f1a9c643a0400a3fc1a2d0028fe54b983a0400a3b81b3a0028eda9b543a0400a49c1c60002926062f00561071e0056075a962a04053e07ebc053d07ec0053c07dc4053b07cf4053a0a0a4053907cfc007bc01ef400287253a421a0400a381528c86810028f706bc805320a3d828b0014c41928014c018e7014bc1dbb014b93d8052d4b6014b20e588681014a90e5886810028630a3b01c3d00286206be400a18418e5002860539421a0400a2b828e706f9400a2b418b00028ac0608c00a2ac18210028aa549321a0400a2a10e4c86810028a6548321a0404f86330028330628c00a2881ff00028a231a520a0400a280c6908281013c828b6063840 (cond (Nat.blt j 15) 0x4aec28600a9ccfb52e50f1ac81f316e943797db63a052d14ed4c0021d4d014b807be0fc01ef90a4e89a8028afccc8cb4ae02a703b04a6150ace8069429af078c44f86107fd2c90d01ff50da973804ab5bc14aff19082410a9a81f83f401cf9d2cd0d85ad2fcdf4187446013b3ad4a30064207041e2dfec64090509829aa2ba32d3282b30a9ad59134610a4a01b81de4975b64b0466eb202a660f900252800256f015b53e9e5cddc5f01ae2512422060bd313d2a61b80a0fc73243ee3e6135061b8cf12e41e323c03190cc143922743c4370a48c4e836a5d6010a9751805b96a76d928127c0f2074d82a3fa85dc4b0404f42f2081d782c29ab00b3104f324ee44f92c90d973700629ce90fec4d85d51c01aba2f1566381e352220a981ab0361d460126687db64a0402a544810da95180436e94601ba5c64b041e25fc6432905ae83a02a350031082a727c082e41e2d4aa42e00753d1f7271074d82aa106ee08f41aef074c4053c1f64e946c46a37636e373074c0a948f0ddc1d3500c145a801d508c136426e3ef7fc12a1e32734760a9f81ff50a0b01df52fb07884a9c22f20639c488fe0bd8fac1afa7a50f00eb2a8067cc1836003077d05a118d398b90ac41eeb00a975204aec3941db63ea06be01e27076dca84021390dcd18919c9a0fb198c2065077f804614e33724666624a3070e89ac60b97218041fa923c06ecc28722f607a910a08c4b808c08dc1ee70ac2b72b80e206ebcf9c1af53f072e3190e810633220ba83080616d90e810b800db52f91858f41baf0a1b8bc89f89941df7750f11f81c352bc2382332ea2e92e83e1062f818c1d2d7662ed7301b10a2ec1801af10e70e227f067a8182d008dd2f4dd118030b97548046b028f22e663b50bac184f849e1cb9cbc052e1e84bb384f41e3b43700b75440434f3124007543604e951d0df4dfc1d2042a27522c6f20749402ccd4bfd0fd4ac7948952e0ea11c91ac588fb848d1dc52ae0cc8cf94ec86ab2d50ca413262736fa141d2327922a181cfe0f7001e3636d4393be23d2234b66a372a7331731b20639829f73f91aa36d96810c01ccc50ecbec4e4dad0dd2d0ac949c7848ec884ee461720a39c4074e036a1c201073fc2a6a0a5a89d48981ba106ae01cfa0f3083981d78012ac6901a394a9004fc1df387a954a049b0388bfc1d751a2008d8cb0d990c8ed03c01fa1220078bcedd0d92bcab48906ac6a0197b72c192076f41df106dd49ac29fc079b8bf93446841ae267367d0c29f80ab00d950c50d52b8ab08d52bc88d4850b1a8d8b41de706dfcd3063b31a714307d85c94eb81f3116f07dbcea029fb079b5067207cbbf1950a4167b0a90a7d802263f24ac2aa22108ec0e17f437073ec1bad2f90088069036a4c6012244aa0b40b36fc079f1bf41f352662f900d812a50b18a01b7a1c7f81de20094311053d10992ac9e451080dc643804eb89a199ce8402d951014ed1672f10e46fd26b0a28cfdc1ab94fb066ad4f14f403344284a56240db6438043fc9e81b750d87438048a81dbc0074311053b90811881bf97b73aa0ab079d018a207a9c1dbc0c237c1636f94a707cb41a29010a01964079fceb99b800e312607f948b0026e3a33a41736f200a9312048e81b64bac643a0401f16715fb073ac2985bce8003f43a54ed 0x49a85b74b06176dd281066a86cc1caaa8db74a041830d8eb74a04fa41922060c80cb754390402dd5141571cb7432904043b5314b63b83f03743fe4bb4a600b6545054d15b96d91813c0ce425d4c601076f4187e565001e01dd1c94f9384ed4da8ed9195108fdd3a11e075651f54770aab829e1062dcf846d06bcdb01ab7063e80415e0ed14a12b4e264341d828360acbc22751c19ec011c14f036d952014bb0740a0d0e5763b25264ab30988b43552b4b0068e81fb122b0086540051852f4ff91d025615601f1061e02aaa0a3cc6c40073fec6539052fddc41d211a173f17b002ad4fceb90c549d2b01a3607eb51ad4dcfed5c8371952011b657f4b56f01f21e9849521a054e40254c4810a3fd4c9d82c1077bd064c82811f5001a93a160a0a82b23011dc292c240150c4c107fd56dc99c00a20683a54284fe4a3068b41fa43b947530eb0df53e51f819c1f51894b92c4fc8d91398b227101c6b0a0b028270c292a1c292d5e723c5e207fd16896a53b17c17d18c58bd8c98a18b188c1aa073bba86509041f41c391ee2f926e2f00f10019559c8cca804d53a4007f0643a23ef42533a183071a49fc5bd2ec019481c10a08c196056a001f418d3d11e4188e810c8cf02afa0097432045fc1fee363571260060d81fb1071daa2dd0e814ff001e93c41cea4a4110813d8ce8ceccf159d1d0f841afa2f46e327a5780a1942922a74c52b0588c00784bc09d37b3e852f67f07f84f800077753b91cdc4375234a63a04be27207bfc29225e25a61029be56447143f3be2f22f16e000b65200402d94c0107ce828606281e647f1b5070f82b25064f93e81cbe23017c069a819350194345204a307bf168d3ac9bd1c0df428ff514ac1ff552e072bcddcebc1f6452907cfcfe93c11d428fb077f8a33b1721828b916322f0eda5480440aab47d948a976d8e81a5dc63a045995f803733e05372225a46b617c013991acde01f3a26a0a3e8f529524510bd3ed1f81ef757e52607fc053363723aa07cfd3b91d418340c2d2a371968113d0bb16301242d4f947c07bd55f13909a11a4dd828f8354901fee3f34e946e0a3d14d0dc41c36060b0182b37c5fa062d4182d16e00d8754059ec18b51fe001ac1a913fa00a965404fc1398019509c14bb4294f547836c3a407ce402a58d014ea37134ee01c2006fb818221b706f8c7c45d1aa8036e4c81069b84c01f13ec1f2900d95350418f800db9560436d4c601081ce00668818290e74f606ec00253dcd98be81f343233653670a2a01c610a9f41aa412885db93a0428aa066e8197b0018473e74bd4620a5894a07d0296436a3213631bd3643b126113147a26043b078dc1b290da43180429a737300da7440430a5ac29697b4daec94a041a3c0a5a41bf6007941dfb0a5b05a4008ff13a11accfcba948cbc41db90a594286f4cd912cd0e028e707cfc7bc29680c50a7953cc8f07910d8296b0a68c5a01dfa00b841c2100fe93981be800fec63045dc607cf53c004ff2ed3604af4340a38c7accecb98296107cec29646fb07c8c286b0a9f8fe139119cbfdbfc2a7a00eda840419351844ee6bc07cedbcc5d51840318c941fc63209052f55fc1f222c1f233fa2740a59004300a2fc1ca42341bc43e0a58c1fff42c1602b7fc652090402e733a42e6f500da963053e028bc1e43342bf0a4e81f340a4f41efc126ed9fc6b043b65d2010d3981c7f22f1b74390a4f81ffa42797db65a04ac54b802e2335330))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x122b005a44b81c51e11b45066c508d1a01dc9d53bd7942e04857814a57d55e11b12912e58c10a09b18f95d0287e2a70af6e95ef5bb2fc23922f0a6f01b81ce41fe6235fea4db73a06a76dce812280a0dd7a6a36dd6811242b5005944ac1b42d16f15851a0fccfc13ad7854957c52812d58b1090198c00dca82051c899c9a41c2c070ed0ad5858e55bd5c01ca30a1e4ac2a1318ec10a93745fa1c02615041a85c64b049dc1e7a06ab019fd3740adec1e2f0a45f0432760b06976e4e81519320a04ab4046007094aa44898916f01eeefe6542904be49990064ec1861542760b04cb8ea96f41ea32aa00481b43d3f206cfc1881a09996c54d83fd3e9798fe475ec1402150d8100854340428b94f2563073988d88d4fb818b9064f7fad8ca410a0434074004d83f17f50e51c56b54c835e80792e94bc5b2537079803ecfd90e13d978959529828265f02bb572068901e6d7f77310638018ae078b763b252812360a9801ced004d03e90dcfb01b395ab5300f946f3f32b70640cac81e00150c8010a1a01f81ceb065230004c83e02b744d0d4fa81b370f7691851f41808f82842f13c96f8efd7e56c4f2e473900975320428e00d975380437254e0143522c4640da9538041ce652227e278b54c62b0690ed8ac1199c01831f6543290429b30ec00cb75107b1fd96c11f4daec74a0403d523346a0ec42a4bc0a8cea2d50e81678061c60e548681004903a9223046742743f2a7062e16b14b853bc06ca55ed4803a57acf8c1c80214c481063b8186e0648822ab0a8bcad950a92200a0e01cbb003a039d3896b8f856f16e41827a84b73b052ed8a81caf062e07f801200e6381bd2bc394f810893816b14bd08d0ed1c047b30a2a818be17f2a50a1a42c418e00a4bd6e81d7507fc02965063a96c81969065ab63b19681953c62b041cb6003f5790b22942046d56f849752a04ac11bd5acea8e9c28f4103852f16a10dd0a87fc1bf30a5917c549c9a08e8286e068dc1bf40097430055e4ab86c07ac9e41a56c01b2226a3320a5c81d81d56b56aea1718ec12390a5b81ffc333003e42fc722543c0a33f44b95a55283fc4344695e03b80739c2b76073882af20abd42a1d4a01074b87a0aa8ab01cf65b25ad0acc81fe827b06c98296c5a73390a5b89e0296f0aea0cbd88431e7072c261718ac126606bf82d403f5feda86906976dce810a2002e4189f3f642e46306dfcb276081ce10adc01cbc1e31e25ad5aa07c342907a02b2d138002e03c0fd50b4a27547856e0610aa66306df91fde07c5694ee0b73aa5b93b13f64211f50a2b036a14e010a1f93a401d4c8414fa1dedc19380e806bd47bc7b4365d0e0100d97540418f306294a8468c3654c601541ce4064d94857f21765d281d8ea95a0429f7062adfc018a900e9018a91ec0a5d429f907fb41fee27d0a7d96849c800af601b754760ae4a95754f83ec3a13ed57c22c4ae082ae50a7e018ee3f81eb1e63a306bb81931002b9706dd0798df95e8afc65439046f802150c414a65724f53e942107ed94f538895792295754730703e10ab37e3a53ea3823f50c1fb10619c7a078ce801aeb064b80072cc1cae073ec1af31b406af029391ba073073d01d17d000a94a45704f33e737c4343e83f31e70a4a418ae5f35e8070e01cf37770d85418041fb1d8eb75a041faf0ed8418053ae1365ce8107f906f47881ae537a064a000a5381e6c3e23fa46553b4e0077a57f94d92ee165d0e8106da86f0dd06e428d0b8df4f895e029ea2630ec1ae (cond (Nat.blt j 18) 0x10abdc296b0dc9438041a6f37e564ec9f64b042c7406a72c37232c3e266d73b07e9042e83636ec076bc1c3787dc64a041c350b0dc1ae80a68018bdd8ec64a04fbd99403746794978cc861f6d0e81a7db43a04733e18fe1cf5cf12f8b9fb7f19681edfc98a043b550e0106da5536d8a8132a66e001ca706bc81c2e06bc4063b3fcda9f64b041af00fda7180401e91af0721d9fd8942aec3ee0094314041f2e3a83af1ec06dbcdb9af81ce30a9c0cfc42fba9dc64a051f1af028220a0e02c7707cb0ae0283a07394bd01f2707cbfd90c824133507cb401e51ab06e0d8847a5aeccf16d02ae6fec6439047c8af418ab2b92b50b09819ac00507bd01ff50864318043190c60106c85c5725de008654104009decfe97bc00651be1a467732366a78cfc2a6925353a538537402a653b31c1d764b54b1211340372a18107aa8563463322607fe16c11c81f6a6a20a0b4ba08e81fa8227075f01fa742175a643a041cb963c63a875c64b047a029f90dba53804eec00601b917f06253300a6432054d02a3f4af0dba43804bf198cce002190c010a58002ea104100dba860543a91c6075b14e029d90e010a8f8cb829360a8f4bfc29254a16750afd42a721159d5a4d8018fe76e4680a08c8c0fdc1d7201b17852e0a8e52952a4df8452b0afe01bd9ec197a0aa9c1fed6744bf6290a9c41ffa0d3b07b4a913e02936275065b08b2a1f196c17230a4b401761b00ec6438041d671e8072d8286a425002c2b0b0f8ca4247c0729c0581eee0a3fc1c3600b1890801ab5045e95ac52c5295ad628626065cc9f17cea1b712c15216780db621804cd0016e44bb4862237d5a5072d0aaca842c250b0e01ee90a3e8c8c1c31005b426210a8b81cb3061b805e4eda9649058897b00069a82be6063e5388c8989025e25a56216205eb52b52743900c4710a2857f41fb61fd6a517c1f92780091682cb9c01d90c010a8b18e988055295f80aff87e17f41df10a4916895f81cad0a8a0a909e818680af8c287f07b8828f33202f4578070841822095d02a361c183e0001950cc133900c6544059f85b03c09cc01858d7f18d8be01c3e067854b57e55f95e81ca90a890dc89d8186407af828ef070982c2d063cc18e206594183a0aefc35701e51e633787ec54a04bc01a65016847a0186127000343e004fd1a4013d2d3b8bccac4728807ecd7dc1c3997b754a04d8002e5d5c12a257b09ad95a4db01be90b098fe80088105070d8cf8a853ac19e25356215a42b962d5ae2ae4fb5f15760a9e02aa10a9d81f331bd004e470c607ebd3a819e15346205a32b862c5ad2a842f16c070ba5ed90e813786b2004e13e17b854e82a6071f95bd4c97f9684ad98a8a8cbb51d50a91d91e8ab09d19d16b90b0fd81fa4066e9a9c1b772b326f064a404744ac2ef5f14fd5315fd5a00a18444e7066f8ad58a56a8a94bb04d93dd7b55c829203b10c1fac07aa02bab079edac3190c824107a881e6707a982c202f0014bd7ed5f822b36272ea4f55eb5706715ab3f33640a4e97dd5e401334f45ea4725e556a07647d2819b64281818e3081ea50a1c55b09c8013207547c4712419b51418e242707b2795e456952d5f9634082909bd5dc28380a9f17d4eb8292c0a0ed9c4283a005b04c41d11ed1c08066d04064ad0991ac1e89e178d4b17e18cd0ad0d19855e028a10a3b6a76dd2816eb6222fe0a9b82a77439752a04186f 0x58dcc0a688d9cae5d99984df5db1cb8a801e3c078c81de34366b12ca73e73b739fe65439041e24195e82bac0aad8286d064fa15298ec10a6982cef43072700a7312042aaa0aae41e60bac975a041e3e07ce1068c82814a20a5b402645b00aed41eb90b09dc9802e950010aac11e9898dc4e942af557f0b286d725ce8147a72a0048908c1f6d0ae9d084297e0ae915c8ea91e82bb7002b2206dd82bff0a1955c42864009e48fc2dd9a0ed54b8c399a5bd49d093f85ed6f721ced8d95a0dc82ae976f275078c5ccca98ffcff82be40ac841b7506d9c2bfe0a1915c028632a51c28ea0a3b002d0c5010a3a802e904c116c00a431005d690c681078d01927078cd468c8281003ed0d4506fb400fb0fa2722383f16f10097545057942bd980eb54984193fc1a390ade82b7b6300ab85cadaa8fdcfd81fbd0abe41b3f0a3921f6e528106fa88eb63b2d281064d828e00789c02340f70c2b18f5ca5eb5acd1f0ff9ee5cc1cb454fc0a5b02b6c068d843ed3f46ed0948c2b777330ade00060f428a807e91b9019e206e071b1ff400f526c2320aa63b7226a80a47ab7a6073593e93e4296a0ada829be068d01d4fc96e01d9e8476f42466bb3b876d078903975c64b04b94fbdbf429330add019e00a2981c6a064c9b89fed19803ff737093fdcbc2afa0aec42aff7ae003c81ce47f67bb0abf829f67ab423009752104296a767003c02941fde981b910a6e56cddf026ef11cac1a2f7a36fd6a326b41c942ca902a1ed0ec10a2d13e8de000ed0a207c06b381fa53f21018b50a3bc18770a6d81cbf7a36fa6a046108ec0b6b3522377003b098c8a42858c8237f07b06a35e882b6106bc0de41aff3f20aa843738077ec1f4192a06906ce800eb2622280a007a069301fa33f00818b3068a829b40a580fddcbde843213dcdd5ac428b13ae6ea066e1cdc1dfa0638d0fc7064a418fe063fc2ca47f83fc762230064a0cdc00ea26107f0790682c28ec07e88fbc18740a6cd6b5dd81a29072f0293f4ef3f672e77b7a06f767d009643104036a1c410b29070b2848a419b436c06d06e6e785a731a0418bf06edc573385dc64a05af0ef020abb418f9063e9fccfddcf48ac1923332002af10a6e1e81eb508007e87ad0a6dc03a60aab42920067f9ac53bc2875008e47fc1dc1c418030a6ad5addd76a7992c1070d9a9c1df03a4002f8fb1c91dcddd1dd9df1bb59cd899495be5bfcfa82ae219abd41402a1d0c1a87d64b0769f992c10b1d801f92330ba6226e966f77276f3e87206f56fb3e67780aaf9d06582c16aa3cd89a80cac1dea5205646a90aaec2ae50abc54fc556100dba80042c73eda7429042bbd00a7412054c018ea2401f422e0b50b76f06f43bf6f63e10aadd4ec28760aae5a942aed76a33e00b943404c981de54fc7235fc5614e2a5b943a042aef7b96bb6b077e0a6e443e82ed081d335660cbf8bbca9829a8002d19f52841a2a0a3981da5565853b62b04bf0bb4a9000a6cc1974a84b62b051f801ed5360a1dc2c6d46b0b1a41de60709aeb250e81fec94290401ea2243345720a1cdab072fd076f13cdbe9ed0369c860100a732104467900a7423069d2d8ac13fb4be4f70a1c01a801e51ff32f56d00a943204286d2f7076d9b81ad02ba33e9a87c64b0499828384f44f0074840372a1014b106632507ba4286c07f9c1dba073e01fe6076edd6a50e8143f073e19ed9e41848a02a390623fc0024e8073cc00a21f91bf5d13ae6e67337386af4a65ae)) (cond (Nat.blt j 20) 0x13302f66f17bc73f0b0958f58fd9919ed9818a96edfedfa9f9419374ff07ef82b6e14db82a2e0ae89fc97fd0a4372a16014bc4bd73b07b9c1ebd079baa1f18ac1a87c63b0429e807df9ed41a210ad951f09199f01a29061d81ea756c064cc1faa00cb0bc9bb5ee1cec2c2163966c0adf12c029fc0a88def829fd09fb97ed0952e9ce01ee407ae82aeb0aab41af60a7f9ed02b7167b0ad913a02af00adfc2ba30ae8401b47bd6ec7b773a0b0a41af30adc01af5060e8182f0a8802aef0a88402f01b36eb7b67396390b2bc29b20aec818392c2aab099e82a280a1ac1af23fa06ba41ae87e4063d42b7a065841ab800ca4bbc6c8a6ea7b57380b181ec429b1060e0b89ead481dc02bfe63663863d6747f47eb42273007b841eb7079a018721cd9c24ae4b14ef0b2a401b13667e27bda54b93b053d81fb54b44b50acc02b3f0a789ec0293e46d0d9d81a230af8ae0f24ac10a7dc192c3b907e8c01ae0aa982b73066ea152e4ec163e00c8cba46b1b91ebcff01eb107aedcc8af1e95ca9f9429ab060c840aa902c3a7ab0afe18c18c99b9fb998c27bd7b80adcc29f307ec419790a7e829f44b10acec2b614a73f63f50ab9c2b680a7d42b7a4bf6720ade02b7600c8836316364a7521061f53a002950d813bf7b04a5006a5edc2d7e4a60afe401a61a82ff2e50b20b413d6ee5b407c77f0b0b98fd1f42ea152011dd942ca37ab0ae98182e06b8dec128830b29ded42a694fd4a400b8744042c390afed8a97acfd81eb50b0a03b42d3f2c02e27637a9060b02c337a44f962e0acbc2afd5aa3f05fd0add19adef99897f82e9d4e01b8c973a042baa75a960a05df15a93d42c75005fc684be0af82ac1d428b70b09d6b5fbc2b44d97bdef59802d3e21cd150e98ac10a898d801faf27a0adfd1f5d0e98ac10afd0297f5e43ef0b4e01eae07a8ee9718ac10b0801f3a0dd804fc1eb243a752a041eb20aa941eb353600ae72e90ca410afdcacd7d0ad402f11782b717a5a66b077b5e80ac902d377b60b081dc5fa1ea5ea1e990d4197671e944079c9bf0af01e7f3ea066e02bef0b4ccaec1bef066b429e80acbd1d5e803cba5429049f980aad029e64fa0a794183a7ff3e527f00ad41e7d3ea0a5ecfa189cc3c1d7e005d45dcbb8ad1ecd97a26ad7780063207040194c1c14305bd5e30afedf8c19a76829770a5e1162407e909075ec184c429062a74c63b05db47066cbfb6a5a4107a890e5d36e4e8184db93a043fb5d20106a9f5fb29681063941be9069d10a4016e0a5c0297100ba750057f01d7307df0ab8506f881ab31829bb0ac8952a4c68175db93a05fa802a75b807de4ab01e6f066a02d232ab00eda74041bbe06abe1f6e96810a6d82a6c54a621a041829060a1d76d8a813b200594a882bba5b3065dd9edd9802e9514100a541204343e76906694a941e68066842cfc268082a7e0a6c139029af06091fa4ebc9a402a57bd3ae268009f9df436777625af76b0abdb2e94ca410db881e65065cc197e06ed4a8404657ea0a7e0f840141eae3e007be829f70a4f9190fd070abcc196f87db95a04013a2b32796723f773d7785aa0af88eb01e6b079841e603be0a7d51886065f9d880294c481436077f06d41e7184a753a041e6fba7c95b0520a4e429a674a531a0401352ae27466d7383a7078f01e6657d6ba3f25a65a15a50aef57b81f6600dba5404029d5001a54c63b049a018b900dba7404293615cf42ae842d077da1f72968106bcb63f2d6810fd874804012d2a626c12e66573037f078d01e3e57457d0aed4fa50a82934068d0297d738062f12a419fe07992176e8e81004b4a909a84ad4e570e267472027f673 (cond (Nat.blt j 21) 0x44066562003065063cc0081902aee001a81981881bc187153e18a6616ae14187e5675840729c37b441d074ccdeb63ae92810e7001841b4180190188186f0dce84061f159540a8c01c647612aa5660afd429ea7f32018265e94ea3bf3e53e04ac001801b1f06306109ce4186e0c187b5644c2a2f0718dd80aa55942bf40a7a46063d418254e9001a98061b42199a81bfd73c0a7c018317b401e0667c188181a37a23d0695c1a01964061b0182b0b0f02c3e0acdc46726691b5063fd7816f01aff0da751804196e7ef16ba75b64b0407819c18767ac561065cc075908f359954f81875012682a2809991cd829ea060ac18b17eb7b04290a788075844dd196c190eb82a27070ec1db37316bd061cdce018282a13b953d0afb029e17ea1019704e17a907ae818ed23f7fa5e04a80a3d367ad9281068fc2a633fd270feb62090549407018503ab3716018700a891499ff94c1f954ee1f6a528139d76a5281071dcda81d230fed7580763b29281a43c62b042d41f3ed7eba4a051fc0687443639727061a5380206599ef54d1c8c29633ed010319098e1c992fc18236eb56e7fd112d9e805578060ac1af9069dc1a607ab077d8fcd7c8015ca4192f06afaea1d52410acec29b30638818217a77740037a277b4bc63506080192d06af02b3a0a2c418e17a677300231eec18be3e80a4f804543c630d9130a3ec28a0078e01f67071956cd6b9691eb9e8018e94e25734f5060d8036a5101064fd48829e50ac9df1762727ed33e062f14b418b40b7e41860060f01be5269071bc024d899b4021a9403888c2a2500d63000e1ff37000d1fe068e80307f4de002c7f019e900a76900962e00862e0076ad0066e10057270045fd0035fe002626019097e430a3a0c018e01e63007c87c4cbd7201fa607de81f3707cc9ae58802a670b19c28aa4390a89d6855cc182306081ff9de9de5fd82bb90b5945074f81eaf0c2df907ab81ef7061d90e3b6bf26c163400cb418734f5061cb2e1c4241060958ac5e801ee32b07dd82c6357d7754a85fc0a88c28a66b50c1d6c0788dfa93942df55bf4f3061c001d4c481060c418270609018230758c2aad0aeb01878060802abc068841cbc0718801ec36332907dd02c6157b77456d062b82b720a28c1f3107cb0186b4b206fcc1efb062b42df34324e34387e80708c03283621eb40681cc52f5299cc1ee018367a37717206ff7726fd006320005fb9fb5fb01cbd0a8fc28a15765777a972b072d028a61750a1e5ca41864077bd1f54b12d9f841de6076e401e8326383d5fe0b942dbd7796b44e52028720aaacd0b7c002ea11c1070941df90b2c41e3d5650a2ac18aa0a6c88d0c836bb2d281daeb94a0429ae0629c031884c14320628b6bfad281b43ec2b0402ff159ec5ddca11d5ee52dc3b9fc5dc870b6d93b93a4187006099ff1fedfe14903a8187d0a39402550c810a39c36150e0173c00c9545041c7406e801bfc070a01b7e00bec30b6c92c1eadfb43a8ae9aa52e9db85cc28a50a3ec2061d13951a9fddfd01de3075d81c2c00be82db10a1982db20b7901dfc078c801717220e65418e02827eb0aeeddbc296e00cc86e5bcdef9d859859991d930d2dc18ad4f83f07b00b2c80150c8414b94b50b18001b9 0x400830724c197c00207b5940710bd0026a2001bc1fd40773ce0760a207c0a00793ec3b26fb062c5eadb902bff069c54c02c3c1370c5981aa606de98901c7052f7f4061fe576a4e8156e18e9c1c344e53a816407e8c1f37012441f41b4c0770740a0062bdbe41a6f0aff44d5ed41aa37a952e0c187d0b0a21f6a56817fd4f4071b4d881e270aafd0e4d91fc400752c1cc1bc1c4a07e2703ae7a70b0e02a74061c94ac70aafc67ab21885fc2136a4e8106e9d3a019fd07dd42a7500e076079069201cc1c018ab6f5069ac2bf9131569070bde954a81ce406a9c1aa0d8eba5a046d04bc1aa484a531a040073181d8198507006c06e079062a1bc81a680afd84b9e882c330aacc1b710aae82c216ee0097531055981cfb7a5061d036a5520185da93a057e5fa00101876003061e000c4073f40)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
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
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
