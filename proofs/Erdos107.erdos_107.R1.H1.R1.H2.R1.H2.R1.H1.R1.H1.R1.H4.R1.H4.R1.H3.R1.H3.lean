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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x7b19082411270065427042a5c8601ec62109042a508201b97c32b04019484c11220a5759432a0421d48601cb87549043e55ec654290402290b7da9ec6b047a82a58ca01008c47f47d48982cc2945803883fae62016175830b3da8ec6b047982d001ea1ee22422323c2372312202223c3e801d0c4810fb06a1a21a41a61e200964300402590dc168788f321650b042d43fc03990d4106a0db8758061e595281879653a061d6592c1c65e64b0594c8424107542180419a15258ac106749d006f08bc7d87887d43cc49c3c83d04ac02ea11c10f70fc0feb848043d798c84241b87e63b0401e71f11ed1bb22922a1bf1b71ea13c1eb1fe2241bd1f00fda878041b836ea1e011280aa12d1af0842108040150c901007432407b6a10a410f2854963b0438002a1d001006321304018c85410db85480438c3f69d20107a00631030402ea15c1cb87619072e584241832961b0436e0ca0100ba837072e8c86413c4d02f2e9718ec1b85c63b042a1cc60100a532604c5d942810a52108072e594241849652a07b19486410a1ba8c65b042a1d4e010a85328054c9d86c1007986983e86b83fb19601b97ec6b0769fb1ac10db97580429d94e0100a765405d5258ac1c653219043b029d4ca01cb8753904017a13516a1a21bd16c1ac1721a31a400fdba50436ea62010bb743fb686010feda48043fb696010feda78043fb6a20100dba1204036e908100dba5204036e9c8107dbac431a044b9200fd9840403f6a1812002618c4106a0fec63805d0e0d8fec6a04f0a863280403618d010a8132a4d832a041e0016e1a71351a816f16917c1a20ba0a8281ec1f0c34e12b3d0876932b05d06b073581f460ac07607621080570b1cb962190570b1a4d962a058d9fec6a042c42c82e82f82cc2f401a2168441dc3d43aae1f0cac1005bc5e85845d068059c4b45982801ac3f43fb2e2010690fec98804e681c41c802e58d41b96c53b06e5bb0ec10fecb93109072e4c86413c2a1d0a01701901c0194706e074427630a0450a54208041ee976e12810e8b84c32b04016217312e1340a516716dcb876390403b25941cba5429041ec2950420107b87dc95a06e1f196c100ec955041e829c28c2981f0012913116a12e13f132874931b061d24cac10af0b00f00b10b20bc0b3b94c32b072ea50e410a9421804012a12c12b164221d258ec10a743180401d0c501ba7c64b0429c03190dc10a8ec632190439400eb13e0f10fe1211241250db8748055cb87609058281eae1f18ec1ba4c63b042a1cca0124c85d82c11c00e41370fc0ea1240fd0f70fe0f40fa5c036ea0010b30a207a0a8741804d0fd874805034e2c1f06849632a041c02ec1c42908420107200a432406936d8e81004bc3d03883d83804b83c048c4a4184828ecb96309072e58ca410b0217630a0505d8c2814124d655761c65a0620666c194012a0f00bf0ef0bd0f10bb1290eb0fe124701b802a1d1010a843180661318ec1984c53b042a108601984c32b07260c8641c987639043fb2ea010fecb3807261c8641008732105f004210204150842010a72108042a104201c98542904029cc901008541205307d547632a041e42a1d5201987c65b045ec654190403b1954124dcb9653904b002b42f43b03a800000bc10b0a8fec6a04e87db65a072d950a410a86548042a595201c98653906e5bb16c1076531807b14c4241002c829428b2d8c8241ec63209069f6d8e81dbfec6a0400a607dcb3210905287db32a054002901ec2802f028f261d064106100742100429d086010610a87218069f6e5281879432a047b94ec3b049001d81a81cc2d01f01ec1c915565c03ea1d01a8db93a058c9872090661f0cac100eb9350570fa720807b0c84241eb32109069f6cca81dbfec3a04006b7c2a82901f800000fc10a807006fc987649041d908601cb9642907260c4241cba87690403ea61010fa9648043ea0c6010fa8748043ea1ca01cba963906ea318ec1c987429061e58ca8107421080718c842410074c0372618101306900fdcb404048194036e610101006300db9820403818436e6160100c7c36e6120100a7436e60e010086c36e60a010066436e60601004680372e4410000003fc1503f6e620100700000bf0400c841c100414010c84c10000003bc100000cf04010c84410075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x14201f31312b33315976029803fb68010662765052e0ba9ec6b06a7fb1a812b10feba8804e9003fd3f342a42b3a43e33b93ed3f242c2725059c6a06a4ec86e4598bd46946846987b818449403b18cc11a93a837e0fd17a1c1e003f98d41da9fe6b0761ff9ac10da9728054729631a0404234243b83b63b23ec3e33f93eb337859632a0436e14a012f10d8421804ea05d46bc5c81b44a46c542bd1a11a6b94e32b04684cb363ee52811a11a7b97f53b046dc69c6a3d4c842411b31a41a91a800ef8fecfb8fdcdd4fc44d8eecff4ea8f88f90f8cbf49fc6fc03ae58c10fea9880403aa59c1409832ea582411351701a61332e217213b2a016e0964318045b83bc3e07e0e807b43f49b03f84ec4f46b836a4c6010ad178234721960b04b37387a931a044cc39c1d8361c86010f385a931a0468b63fa9e810db8518045c04de9d398ec1b85c64b044d84dc36e9d2011721381bdba7c65b048b48bc4e43fc01e51b000e80fa4ea0ea4eacd8cf80ec4e88de002a5d8419832109047c81881c803b299c137a98c82411bcb8ca63a047061dcae63b07b729824100a960304c86982c10fdb8ca32a044f403a6ca9e63b07b2a582410ba9328043e4037a3bb3693bc3a13a33793a206536212fcb8764905a335076431807b2990a411c4e21ee99281167dbafc6b071938cac1c64fe3b07f8c8424100d98de8ec8d80eccec4cacea0ce449922a10b84218044c82ea5d201eca976904bedca76904cb8ca74a05d298ca8100dc8af8e80e98da4c90e84eb0d8cce4eac9fca808c08c6e5b28ec123123360bf84c4194aed032e00a96330402a58d411efdbfecaa07b2a58e410dca98807b728c241edca6390402a4c0c1b87ca6b060864c2c10db8718043f21e588681b8ca62a07a988424100d88dd8dacdc0ce8bbd60ba96280436a58a015402a595015c036ea541dafec9a0562271c4b4824a4003253673332ee33c2a837036a3653763743343752761f80761380fed988046e81906ec6e418c9a09a47e47e87ecbe07f5dc53210904b9c3e8e009653104a8ceeda9539050442a548601b95c32b0436e5520100db9540471241fe87fec6a046a03fb25e011ef0db97280725c842412ba0f8721804032e36233c2f536832f3262bbb96c32b042a5886010064210072e5906410a96528054858c2c10ac1cafc1b81c540b50fd06f1f1b75c62b043949b002dd50810ac0097540065f6d528100db97604032233b3232e92ed2af1351bb1711260a85218044a2e170cac112a13c0c02f63202ea3382e63392fa32d33326b1b317e23d23e2e01331b4854932b047c06d0215042011fb84a962a05d2a58a811e4184e029d8c20123f2b11702601e826226326b26f26426e00bc0aaccc4cccbe8bd8cc8b80bd0b98c9cbc4be48cc5e05e43803f6a62011b4483ccabfb6a1da410dba8480436ea160100fda8404d2332b512812a0084324047ec7aa12a58e8184a973a044b07bf2ea58a410a0eda9619043a3b18c4241849653a041a803194d4116372ea7196c11b916584a953a041c14ca586c1541c402f33202e52fc2af2e93222e82f62e02220af1a40fecb78043fb2d6010e20be06f0064320040190c8810fe2a60f3321610b043949e05e42cc03190d41ba9c63b044884b6ea7192c11b5b94c62b051009650607b6a58241eda9509061ea58a8185a964a042a594e0187a965a041941d83841806ded5318ac10a9532806dd718ec11b8d95e63b0419c036e55814036d5060112900db97405d52586c15802e72a02762bd000009f04a98ab4abcab8025d80c1821960b04c86582c11ae0610fd821805b87a932a0616a4ca816c02e1c90100d85240402e5cc41b97c63b041b6176e5281db7e63b05d0f96c21d0c6017dd2594a81749653a06dd318ac10f800c6525042983fadd2010db7548045a6dd798ec108753280402b02b126523f2702792781e42a6009763305e2370710096322045f801d8c8810db8728043f61ca01cba9649072ea596410db932804021084810a97328042590860100ba9370436e086010b0b8c632a0403b18d411f63c21d08601749632a0436e5d20185a974a06e5f94ec15821508601e5321090511a70765328042a5d5201b97c65b072e5d4e41ec653090485d4c281009cc9d09a48cc8e08f32ea5da41874a32b06e1f192c187db94a05c00742120403190941) (cond (Nat.blt j 3) 0x53b54bd4f94f14954853f94912d93ad4cd3fd3f13c4c807a8b23e3e043e1e90a6064602a46f4d3003fa9941245d038081e61734e43370683b80a71ab23100b432407b2988641063479fe63219042986d42d829c6b05de5d298ac1b4ca73a042dcae42e6e5f98ec1012b94d14d94a93d138d3ed3f13f4ee05f05f4fed0d88d8df02e85acb8c4f88b4ab0ffc4ad2cc9c8abccd92f88a0bb08ec8f09e49d4b94adcdcc9b04d0ad49f09f49f85a0a80c94ae8fa8a90dd89a0a8805264e45335354f54f652952f4f34fa4fc4fb3b70fecb48048d10d06fc7801f0e17a4ae4af686cc03b2994100eca6304fdc03fb68812f300a976504d0be0bf1b93f91a51652a90e90ea2f04ad87a964a043ac8a0bdc3b48808849d43b89c8d848908f08b9d2a58e8136b23c23d0d8431804ac403fb6081d8fa74a04be8dac03fa9dc1278d8e754a079d7d8ec1013e12d148539403fae9812e812b1c600ba9600402ea588100ea960042c6ebfb1a811ab1771370e2013c92b939d1e53a14813d53ed3d836e1ce01987321904036e1d010db732804f8436e1c20100feca404af5700eba910403b2a4c133f17400ca98206df2a4e8137a211f82d084201879210a059b4ca92a0402a484c1b96ca2b07b7288641011f52ad2d93bd2b92dd3913a93945c4d263a932109049983724ca0100ec9350518069ce985bc036e51010db421804416106e167b4ca62a058868c2c10139d2b91b83fa98c84241b9ea63a0404b64bf4724e44aa4ac4ab166879421a04ea08dc03fb29812a50e800fea93043a7faa58e41fea942907faa58241fea9629042c4ded1921d258ac10b743180518edf2a52810f11f7079ca9f63b043bc7e004aa4b34314a047c4764774664b84793b933b1b927b0be0bf0e006f4602b5067744c85883c8337d376371131ea9320904047e47a4b746846a4774784ab4b146446c47d4b54750ee2b11ab43e2b33bccb87629044d4cc4cc8a9cae193a42b73f42bab84c63b04b88af036e106012bc008532604214842013448c3d44882ea5d60100ba97205d4a586c11e50db7528047803eca9659047d4046d1a7360087531807994c4241531960b072a7996c10ba95380404a64a047a46c43b4333fe47b4314674392aa2ad2ae2af125121b8ca97a043dc38b72bf9ac1b8ca73a05cc6982c1fe6310906125cc681a97e63b0403f64730f80f50f90fb01191180fd50b91f10c90f50c10a918d1b09dc5c50909e4e889e0df4bfc5f4b8d0802945d07cf2ea5864136a27a339832960b045d49f4cfc233d32b06d06e2fe06f3f2011850f4fc91e11b91810e0025d84c12bf22627316d37e1742a633f17532d00873260421c84201105a212a5ca81173cb97219045ccac86ac78cad478469c047443a3f12a92aa2ab2ac010e90c51890e50911c90811cd0d0e9519d1b473ee26d3fa3783772036a592010fb0fc32214d98bd8bdcbe8bb04ecca8bb44f0cd8bb8c844f4df458cfbc36a1d20137ddafeb8a04c92e1fb16c137d3aa3a63a937f010c50d50b1084ffd1b50b8fed1b8e810bd1891a10d0190842013e80ba9648043d4998580fcc9a0dc499cce89a8ca4584ea89b8cc04f49e49c8cc8fa49e89f09f85e859cc80a84a88a8ca9003e343c42042c42b43046546b43f3f8432431460429708b41c01c41c8dacbb45ac28c9d0381b0ba96380436a58e010a96308042a58c6012270f0225006310104018c8041006431004fb08e7d8c8424122b07826acb96209043fc9d0efe1ea58e8117016f0e90dba828044c802e1cd0122e17082a961a0616a58e8113c16a3220d85328046aae5718ec11b71bf32400d8754043b363ee5681b8c732a05525cca81d8fec7a06e5fd8ec1dc7e63b071d798ec12700dc7548049c8042b4223a9 (cond (Nat.blt j 4) 0x401cc84c1327610a05590cb489ffb18424157f569854972b047daeb98a06a36e56814bf0a85408042f552484281b92c61b0400da854804036a1081a85b63b043fb612010d853180763ae5681017ed9b0e957918a99a98fd9817fd8cc384be03e1d520187fed6a0403b58cc1a75d63b042e9d5201edba769052b0800cb975072e5d0a413ed3263eb0d9754804bd4fc365fb1ac10f5238228374849532a06a2dd528153c018e58cd8fd7f58942d05fecb96904efcdd1a3be3aa4a943f47adaecb7a07fb18c64136e00f0805f862d62062762e5fb5fa5fd6395f562163463800fecb40403fb2d810e90f40f80f70af0a5cb9eb6b042a83c963019cee11d0036e5c8136c0a253a53b5bd430525067731960b0403725d811384744301783b437b32822337c57143526e572069feb6529042d50dc2841a81acb06d3aa06e0650700a5341d039439839c1f033c2c02cc6a512210aedafec7a0405ba6300dc8748050f87814f321f98ec1dafec8a042bd0c42cc062c6205f35eb5fa6215ee5ed6275f05f462b0f00be0e90ed0ec0a407a0a074eb91a8d8de1310e8079314c54c96d109d3f1c46d4291713ad374321cb9fe6b07f2d94a4137356842c2655690600ad42f079062063b84e63b07f2d842410633a00646edd398ec106507a84ba93a041a02e42e82ec1c021b75331b80a842a0ac01792a36e5e810a20a517bdafeb7a069d6e4ec107e018817f17bd8857d57a55e97817d97a16b56fd8882f4372e1e01ecb964904debb2d90a410b03a02b50be0bb33b22a3765f2e7a8ec13f3ea3210904ef4df568cdf15948aaa1ed92c13ac00cba80042bbb2e506410feca88042980250840143e0db921806e728ca81cb9e32b049887b372bf8ec106387dca6a048f08ec05f05ec5b95b55b35bf5b25e65b05b85e55f15f20ad782b828c36e5ce01732960b04c983d02c01e90b4dc418dd0670af4f44f55773ea4bf46b3eb4303ec1343703372e44e006833852d3f122a52e0693f479600ba613041c4014c85414e12d4ca81fe63209072d798ec1cb7e63b072e798ec10dcb54804372dd20133e84db93a06936e4e81932a61b05642c54ba93a044076303068dafcb7a0418c1893b8ac805b40737052c4dc05ba5b40a0ecba429041b002e9d0012aa016c01bc1c01c5a3e016d074016ed5f16895f56a568d5fd6d95e54d16c15e96e96bd306d33d5633b8324781eccf0ef4f83b2d842413b52af0761c81f5241ec1950d9332250e4f94f80ff3f84e03fb4aa4bf27129084190594b074a4db92a04b4223051f106706c06da72b61b06a12d8ec15924c1be9d6d8ec116712d5005765b05a95795735b45aa57457d5b55b64ba3b006726c2aa0710dcb848072e7a9ac107333553b3341ee84ba63a076ebf9ac16c4f0025c84c106a84db92a043610420118eacbdd1cb9ec6b053b01b8fad2ccfb9d27972a961a049f8348b3802a1d8c14b8016a95e15c95b96a55a56955ffb2e596416ccad4c4e98bc8c06a51097b2d886412f000b6525043b0f952b4fa018c19c3f69ca010da754805d75a963a044d43eea1ed96c10168968f69ff9ac11c3f6a1201875963b049c12b0057956057353d6c3d83df2e7996c10db953804052f57053a849531a0429d4c601160a7db95a04057256c57653f4f05773be4ff60025d88c118747d00a7624044ecba76907b2ea5a411a7260014d94e95c55814cd4a15b55c959959d4c7b2e58641872961b051dcd0f70fa43b2e5da412f14f72f04ad402d0db0b0dcba7804372ea201a74b63b06a1ed8ec10fc0a87408076bf2e281749210a04db3b2e48641a7db92a04056053a5274fb5664f356552c52decb9609060c6582c10db831807b2e58e41ecb962907b2e1da41cb8e63b04ac908d39428ccd13980 0x1cb953090568c488682e5f296c1ca5310904e72e5f14ec197b653a065ee94e814a5ec53209072d94864177d5f0671dbaec5b046c98a19c58ef65bb16c1a97b53b0613658a810da97480468f6a7b16c106387a953a0429407207b47e87b57a17b11246b7b9651090579d39d384077b7ad77d7bd7ea7e06fe7b25250098751055c43c06c51dce00b9876045b6e5f29ac152c571204ec60fffec65190729944241dbaec6b061ee9968101dcddddf89eadbd9ea9ee1e886a91c03cc51681a35befec6509043d16ac3d43d87b407a77a37af6f47a87757e00e70e623fcb65109043dc365cca01164d97eb6b043ac077977f7ad6f07a377c7b27b87b17ab7b37a47a57a10e20eb007654405092d9318ec100c653004032d8cc1502fdcd1cd40259500146bcb9510904372552010be1e7538732951b0419ce5e80af101a01989a403b2d8410eb6328049a43e55f01a96b81b52a0598601e89eb5e9dea1de5de9ec9dd9d81ecde98f00ca53305790c0f326400ba87504a0f60ec6328055e1cdd6a8bd12919d213718e81161d87ec6b04192e1f14ec187ba53a047e32e94424100ba84204e01ea1db95d13c53bc077777b7a26ba76e7a777c76676376f23a52900c9633045b56e403259441b96ca5b05ad3fb14424100ca51306e5b146c12402a1d1c1155ec2c95a5485c9c2d1480eb86ae1f7252810094212065318ca8101ddddc5d81cc1d8dd91bd5df12d9cab2e594a415ae0bd47066a84a652a0519958c74f17225e12bf258fc7a4a0eb444b5401c9dd81dd1d85db92cdce16b13ec580369d0a0100a874304369d02013aa4f763b749610a04ffd4f98ca946c10fc27256f22d00a965304487b6e996411e487ba63a0449082c072f76476b7377380da7328053c6e9f14ec1a7b653a048841f84f003ad9541172222feb5219053ac361cca01a74b52b052c53a80369d101062569531d8eb97a07fad886415610f9a84b62b04036a100101ce1d91ccdd8dc95ca59d9ca91f5c89cf86e44a849c2a028419c03fb194100ec96104ce003ad8cc100e96330550a1875962b04e341d94c2016784e400e653004014c404106000e54350475a60a5eda760904dda7e54b07f99442415f606e0a5edba7590424b8391fd001ca91e41a82a018806e26f3735729620131da87609051dc1a0180072800a8753041d803b719c100e65350759798ec1da7e65b06a1f596c157801cb1ba9c99bc5bcdbc9b9c1c0c886843c81ac1b4e4ad569128577eda7649076bae5e81371feb960907fae596414f1da7e64b059b979529e5d318ec146edaec97a04313827b0ba56562a4612e3238ec9f63b0406e46be27bf6531090437254e01ec9f65b0406ff6f96fd6f36e46e06e66e56ac4380632f50e500fec6304385b1730a1461580150c4810053103054c5d82c1005321104014841c1467093cc55e25e406b5640b406306601aedaacfb0c849753a06e5d4824101af189daedba5acd7c53bd6f939001950d41a8b654a04025cc901feb65090485d942814b8009721206e718ca810f801a81b857fdace125d4a81070474327651a07f194424101ba5b8db9daf5ac1abc2bcdcb976490598bfb190a41b97c64b0425d086010a800ecb6607fad90a412c02e58cc10cae04dc3d48e090775401d509c101ad1ae9a809fc0258c90100632030406b26bd13200edc63053e2a1f71ac152601ae0fcda81a859ad9b5ab999cff5dfeb9769043b169149003b69cc12b69f98ec100edba1041c403fae9410ba732805957dfea7219056e12b52901ce12e9ca814b427800db8420616e9ce8106206306401a8989dab59d59c99d85893d4e810f10a0e955e0e8d2a4063d6a76ac67163f67567367466c6a23f14402dd8cc1073339383d8e8529d5d9485d82c1859732a04dc6a16d92c142e0854318056d09cdd5318ec14a826633afec6219049b6e5718ac10d953180402548481d9ec75a042b7b1fd8ec1b9c732a04067e63366066666763167163e6743e3cb97619072e5d82410b106457a7a125cca81263))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x5cd0bf8bed7e94cb9743904b919b4ea1a8cba59a763b2de8100192666e063d818f5063ec1933063f01924063981934064d41929063cdcd81b4bec181d00feb8405bdba98c424146d53e98c8641281836060dc18b900ca61607b27e9ac176d7217704745fa087410805519786553286c187ec95a04b0d8754804ae361fa9ac12b82bd37c001928063a018fe063aee5fa9ac16aa4efb9ea65a05d254c681a6531090400638d6de1f6e56812b00875408040063cc18e3063d818f70648018e0061e98ec18e2063a418fc0648418e806489c8dc99ca5a2e86e426773d4f4332768732961b044f0dbd0ef298c8241632a10b0418a6b9eca6a07fb284241461632ca1b043fa1d20116d87ec63a04ab06c05b40062f018f3063b418bf2bc5ed00ecb8206e13b0ec17a444062f063a418e7062dc18bc063c018bd063d418a3063d818a9062d018ea38af1ae018267294d18cd89ba9407532937c3402e6158100cb953052eae57b0ec1fec953907fb0c42412c0318c4c15a1849631a0612548681849520a05f8194b0c6c15ab070061cde4307b077b7a0073527630a058e4d22066c6740018bb0628418bd623062a0187f062e418ea061f418e90639018b1062c0187b061dc03fb6d412af3356bd0682fc1874116ab57b59485bc85779b8ec63a057061c1ac9ed9ad5db9ae3fb0c86416b8954c32b05ba1b00187c062ac18b8062d018e4061c818e5062b018780628c18b93310db840806125882810622f6415d50c0a2d4549fec6309061258c2816466b16ae6ab00b874505dbc19d8fded65d318ac1849721a058fee5f18ac100186d061a5ab4f6be440061c818aa061b818a1062e818a2061b01868009842104025909c11337a74771026a36a66a96aa31aece0018b8061f8186b061d818ac77d76c7de8589a5d718ec123b6f45fa0018a5061f01871fec9609046c97c4fa00061ec1865062cc1861062d018b20628c186f061c959836e54a017b8060e9a90fddad5ddee1fb1ac100cb87507fb194e41fec620905d8e55318ac1b85c62b057eee3b256813fbfec976907fb258641fec9639054a58c6810dc975804032e5c4126b3f85bc5b83f90018630db53180402e54cc153600183306288187c0618c1868060d41869060f418760619418a106180182f5763b194c42410065313045fd4c5842c10db853806e3b19681262987610905a8c032e154107d0dacd9a95e4694182217b6236773bf17c5fc17673fb8ec97a040060b0186d060dc8e436d4ca01cb95319054a80061c01827060dc183c060a4183d060c4186a060e4183417517d9853109055a48e09b0f843fae1e01bafeb8a076bb2e28136d0da8538043faa1201a8ecb5a041c6d4b186c12a26a663d56c532c61b045ddfd05b57d59a61d2d4ac116d5ed3fca8ec97a065d314ec1001863060f56883b81983803dc3bc07f7060b5fe41826060a5de8183c0618818350619c182f7f5060edf81684182e061a0183d16c1750ac4af7e25ee16f16d17012500da87505ac48b53cc1f41f10f771b98ec10645e70be67813f0e206c00a543504e63f7ed4f217600c543505ba6d9314ec10d9632805889789fa01bd8857856d51bffb14824126687ba54a061f6a528187dc64a04bc6ea7152c16a3078edba50905294c86942c1a64c52b059328ca8126747501f9dfb5f95da9ffdfe5fd9ff5fed5c5ff9fac182c060c84f05956e42c04f41f1ec9ecc2813a82849a028d0ba0ca546c166061913e596f538d4ae1250ca8100b84310765398ec1db4e63b04036590010fed648047a4b09ee52f9bfdad800608dfdc182f7bd569060c1fb5fd9fc5f8c1824060a8b8c2b16404d5eddaae1d254ac16ab6f3301a841e10a20e50a40be0a5dbafc5b042ebf14c42416fb6b201fbdfc9480036e100184d632a0613694e81277eda5109042d00a87b53b06a12d4ec10bb1b50be1b701df1fdd9a8add3d55e93bc07357e87e106089ec818217e47e97e37f07ea53c7b67f77fd77b0608d2bc7884a849c4c019ddf5df81ad2d72e548641876952b04032e5541cb5310904014c4141 (cond (Nat.blt j 7) 0x14bb1e6062912fc0068a9dc81a2d067e41a331713ff7fb6f337afec32090418be0019fa067b81a28067e01a35067d419af067a81a2b068c419fd77062b16f3fd7f90659c186a17e72b1622ae72213f0641e41240e100fec35045985c018ef0614c1871628135061cc187c064909c419296ac07a0640f40653c1876119fc4f0206f27206c06e06d0019e8067b01a24068cc1a26068b9db81a2f068a419f311fdc1870061c818757a17b6063945f018ee16d3fb3f8061a0d12707b215b4032a594113720a6e616f070128244a43fc4c0f9829529400679819ea068881a31068901a2c76c068b419fa068c81a27067c76dfb1ac17f4061b4186f061c9df9ecc18e217917a063add785a8fe0fd4186500a9640069930c6c1063a94c32b044c8700a62130559bfb288641066d15c43fc4cc36bf168069121b7ca95a044843dc4a0ef81f51f40068a419e9067fc18667acb9ec65a041f04fc1f400679d9683ec19dee40066fc19ef0679819ee066ec5bc5c1351eb0192d76c719d55803fb616016a12588681d84e32b051dc0067d419fb0689019bb067a819e5067f819f8066dc1a22065f1cf419eb13c3ea3e70ae00ecb34044cc032cc4c113c12d12a3c9e5bb45a4025908010e60e75f57e32bf1722c8e5ea5ee69930cac13355abeba97690418653ba081e850797a34c00678419fc067c819eb066f819e42366f2064ee98f0cac14e400b6316051a83810b80067e419ef066b88cf2e5d8e41063a0192557d3b4b9eca7a069d70cac10019ba067a819b8066b819aa067ac19f1066f5cc019b5066f84bcef45a0ad44f84fc2844c418b00db941804025904811251200fd0e21a20feb858049ad7a129c19240609dba1dd4183172a07606b46261752e0638818e766aa32c31b042c7b6e8c24152a749621a05d65886810db751804d77f0e1641a30b0616e9928175ba64a05dc050ba65480489d5058c2c108754180400669819bc00a96500594a8c2c1954a32b05065482816766750019e2066a8361d46010d87418061d6e52c11fc7ab7b0654a32b040066e01971066f1bdc19a5066f419ab065fc19ad066c8197c0e984ba62a043d4e8c3942a85a919c18ed7f00638418e20659018387fd521b62c31b04cda98b0c6c10ad0e100ca6210403b2990100feca507fa988641182b21d6d8ac11f20752108042c0afa65219042b80328c4c10a44829d9944980066b019656eb0668c19b2065c019a60669c19737740ea06389f942a0d9108e13718a81b92c31b042b02a6e5728ac10a6749521a0771ba8ec1652a31b07fa8c424100196d6e3065c01971064f4197e065a18cd9fae9b0cac1ba6c31b04197b6e98e4184a632a05e9cb46d00c6311049db6eb98ec106006206300ca3230578819018a83637e3b95ca3b058d255298ac187ba95a041d5bb81a40065881979065c818f7064c81973064fc1965064f41966065fae5b0c6c13ae07e2deed9a4d919c8d7e45f967a5a6eba963904d67a061ad9ed8cb0c6c13ee9f18ec16a17a75ae31035adc0324c8413b5061fc1921a74c92b04cadee69530cac14bc381f81b5000193a065a1ac0192a064e0197106590196a063bc196b064dc193d064d4193e065d82bccf42881fc1907b99895ad0a9ce59adff418657782ba006320505de9df41d439c3a0bf42d403b18dc13c998184f8ce9d93a57b207584a732a06e9f98ec1300372e9817b85a55ed66e67857afeca969059ba12a4ca8166ecb9320905aae1294ca813a9061cc18f577a3207ae4b2a74c62b0436e95201072d8eca7a0695318ac17e1fb29681001939064d5a841929064b8192f0648c18fb064ac196706498032d84c137907f32d06f51ca58ed7c36ebb0ec1dbae65b07b6e9824133e84ba32a0612e94e815a1931a60b054ca986c10619418e70dc931804bfdce9dfd28d1cc1b41957c655318ec14936ac1c0064801934064f41931064ec18f00648d9d802ea188100a8761058bcaf9094afcab5cca986c12f584ba73a040064c818ff063ec192c063d97a818bf 0x44e849049827720fc1611b53791bc472131531001ab3b9ca65a05dbc4cd3001ab7069f41aa306af01ab1b9632090418bd16153d1386a21b11a501fd01aac06ad41a7c06a881a6c069f81aba06ae41aaa069d81aaf069b81aa8069ec1aa1067ac18ee1f3061f52851f803fb2dc10a25641e50a41e22685b50600b81ea1f44419675d200cba85049a8f066f419be0698019340678018aa062d57f419e3077108bc8948c43725d2012320633b606699d258c681063dc19f413c1334f753c072479001a7d06aa81ab6069d01a3d47c19da1d9cb1eb0ad4300d99aea1d824126b107dc1836001aae069ec1aa806ac81a720668d1e91dc98c18fc4fb125769210a042060d12bd5ad5a40069d41ab0069c81a6506a99e982e4183a3bc3e77c34721e3678001aab069e01aa5069bc19a0066d91dd1d07b01a91810f09810f418f91224f8001a6e06a9151d8c681527631a04025d5081095210805cf9cf40069f01a78069881a69069b01aa57e406aa41a71069fc1a3e0730751e34711b61b32395a646e442a46eeccb0c6c1a84b32b048e87c078c19620b4064d82a6d930cac1175235061a819b8062ec187746828442b0af0638c02e5d141060fc19700097412050a9fa4794197b065f07a419ad001a720698c1a3806a941a6cb65c32b051a818251c36a1060107e08a4a806023906088ff47940069a41a3306a841a60069d81a3507d0e34ff061c98c81873061b50c419ac654c31b04198feda954c31b05cc8fed9986cc6fdcfc0069b81a32069947dc7a8196d63d001a65069e01a7d069c81a3c062edffd1911851e88b418e7063a070679c60679418be5e2066a8690196a360086cdcf5e065c46f53fd99018e0526001a71068ec3c029d4860172d524001a3e069b01a6f7b4069d41a2e069a01a3b069841a62068e418c1946cd18469868c8a55d88a1143e060f4999dbc1921067981969066e13908b177f95e7405061a98e4e7e91e6062e07948c419a70da87580418ba2290a542180418e2a5db94a040068e01a64069c41a687b0068e81a3e068a01a75068f41a37068a81a6b068d5f1a276b1af43d17f061224341839063f41965066d13808955c88a137f55e3061e0187b3fe061dcfc47a10e8197c0659818681c032e5cc13f929ff87b0fe8e81ccb186c1532760b0403b1cc01433b95e73b05c90794b4213fd2213fe062e8ffd2e40069c41a70069941a37068c81a31068f81a6b069881a247aa068d01a38068bc19f8065d86645f1d946a50dc5e5b1fe1c1833063dc193f066b92e87fd5b0888d7ef5bd061c818753f8061c4fac3f478818781f64347f2062b9e9cc1b3062c6a3b2de8146c2267bc062ed692dd724ec11fa5e5001a62069b01a3406884fc6e5fb0ec1064d8fc40068b41a2c068e41a66068f5e941a2f069ac1a60068cc19fd068c819ff068a941777601a4432174587e402ea1dc1060b418f1064e419a84b41f95661fc1dfa56dc1965061b0186f3f2061acf946f08d819b600eb96506d97b0ec127f0aa4e64ea7f1060e5fa8183a101838627429062ac6d05ddbed3c46f018b3a8ec95a076bb262813f601dfc1a60068b41a65068e81a24385f90b10a419ed064d56a97d93f07d53f818ae3f34ad01df81a36068941a32068fc1a390698c1a65068ac1a2c068a01a64068981a23061981869061b019a20609c18eb132345f418a0a87ec6b051d1f9418a1164064b05065a01969067ac196b0629018605a8008741204196f4f75f3169875ec3b061fb196815f21e1061904ed3a05bd3a40068e81a34067d41a26068fc19f1068841861061901867061a109908c182f067a213b18e8173a5aba8ec63a045943fa10601a8ec65a0436a0ca010fe87580418711e9)) (cond (Nat.blt j 9) 0x106e95eb4187a370061e43e91854a103e9305bc2950c60127b066dd5250ca81549632a04a9ca067c019e65c19e5063e419e8067ac706abcaa419bd068bcc2aa87a531a042e43b61c601065c8afc196173874a532a05fd0032e9d41cba76090418f1531064ac1922063d819fc02ea3256c1125067d019ea001bab06ee818f506cd01ba306dfc1b6d06eec1b7c06ec01ba206de83bc1a22065a418e2061bcca90d93f5335d841ae006b841b63066d819b7066b5172022d5318ec106294826d063f8aeea36d5281267067dc03b6a1011c18f00e620ad8381cbc9001ba706ed818f106cc01bab06dfc1b7b06da41bb706d941b7806eb01b7e06dd83ac19fe0659418be77e3264324f95f100cba55041a2500ba5420419ff3cd73b0a61c1aba06aec1b3d066c019b10669cb6fa54a973a0419b7061fc02a15001266063dcad0ce898419f10e0a7db93a0418ea0e000eda7404abc2e5ca1d76e4e81001bae06ca01b7506e901b7606ddc1baf06db81b3d06ec019f61c19257b9062d418b70a9431806e5318ec17b6063a018b4521960b0418e9069d952a4ca81065f01930065e418f0065d836148601063a8187d06ca03cc1a73069c4006de41b7106df81ba406ea41b3706ea81b704244eb0619552a58a81061941979064b41aae061981976062d81973061ec1b260f1069b81a6f069c81a71001b6d06da52b1c8152a58e817af001b6b06cdc1b7a06d901b7906bf818bf06db01b6d06d9ccc9dad2a8f76c6fe0095313041838068b0cb818fc54db93a04e994c6e82c15bcdaecb5a0763b2d6810da532806e94c424153a961a04372e96017a50678d6effb6e82416ae0fed548054b41975ed53109061354ca81001b2906cd81b2b06db01b3f06dac1b2706bc018b106ce4c9019afda8e65b057ed4dc18a80d95328040254c8813760b8063b76a7996c10da932804dd436a086012fba8b532a0596247fd537061dc19b722d0ba5328054c6982c1375feca6090767b29681001b3b06db01b2d06d981b2706ccc1b6b06cbc1b2c06bfc1b6006ca81b32062941ae406cf41b3f2ee065ccbc51adb8c99c18673e64ad06690186a064ed7c11b01af306598db5a0af065a1ac018600b2cb5320904a475532eb9f65b0418f246b395e818eb0da7538049a51906225066bc377c0eda74805df13c57ec285be0d88006cea9d2d4ec174a953a057dc186100187d0dba538045076001b3c06cd81afd06ca01b2306ae819690618118888cda37298424100ca95705eec006c941af406c981b2e06cf81b3206bb0ee52801ae66a30688c19673b41fe3f55ab4afd8ec97a041d13c0006bc01b2306bf81b2c06cf01b2406c801afb06cc81b31068b01a2d3b747e06b91a8418be068ac193e065850d040669419a85a4a4dc63a054e3b71842415f14e85f3001b2906bb41b2006bec1b3406cb81ae7061cc1af8067f8ed01a28064ec193e065855a88ebb6fd96c1a7db53a047941b14d01a20067fa1f6d4e81063064001b3006ba41af406bdc1b2afcb960907f2e596416ac060b96e10cf2e7d96c1001aaa06afc1ae506be01af3067d81978062a3f2ea5a41739060ac182c060b436a54e0100da95404182d6a70da531804187c064ea1f6e968106785a64006c94186506c981af306bfc1b2106bcbfb6dda41fedba3907fb6e9a4106500ba7300589090dcb758059e818730659c1a2c6616e5575975a63b06df298e81ca7f63b055c1a81b0dca75807f2a5824166975a932a04183d001aed06b981af406be8183906b9cd9c183275ba63a047b98e72e7e9ac1edbfa6b041a22edfcb7a05d76d8e81064ec3b5d5201001aac06bb41af3060c81ab706bb159419e784b632a07f2e58e41fedb63907b7f2e2810ed8748041a28068813c025a7341b08001ae606bb41ae706ba01a6b769fedca3905db54f9a08da5ef40069a4182a069d3f2a58e41064d8c0018280699c1ae200edba5043b6a1201064cc02ea10c17b757f069bc0069f01aeb06ac81aea069e01ae00698c1824069c98bc19af76afedca6905d948ebf2e1da41067b818ba063afb7f2ea81edaf65b059b8036e94c1edbfcab0402ea5401ca9f65b04006b841a6f06aa41ab5069d41abc068e9fec1ab606a81df0ce5eb55d419e7063fc1922069a589819a60962108047067c418f4066bc4f1cdffae58e410698c4f84b81926 (cond (Nat.blt j 10) 0x1072901c7f072ec1ca7072a01ce0071c81cb4072d41cb606a06ea54ed88818f906ba81bb900a8746041824069c41c28070a81c6613306a9dfe81aa8061faa36e5281070a01af10b50b226657006aac7e01aac36506ab81841aaf00ba870061e54ca8106ab9af418a300a85440418f70a91f3001caa072b81cb4070cc1cbb072881ca0071f81ca8072d419f4071e41ca1072bc1a3f6c6c4032ea58176d76c5345fb521063ba876490419204fe6be068e019ff76d172343b6a06011ec0eda82806a2d8c6816ffa8b632a04018c8441066a01a7c061c81cc1ae60b1101a3506bc419fb067f01af472d06a8d606881cc41a22749532a0419e5061e46e01942caa2d48681001caa071e01c76072c41c6f072bc1ca5067a87f58a41a351a73e966d067d0187b068a819632c1877fedb6590403b6d8c172c5bb0678019fda9db75a0419e0001ca0071ac1ca1071801c74a8dcb7a05aa02d819efa8db74a058bc1ba7001c79072901c71072a41c3b070dc1c70071f819e3071a019e600b96430548d2065c98801a7938196f069d818a65ff069cc1867067b0298193f6a5062d01b7106fc41b6f06fb06d51001c7b070801ca6071ac1c6e072881c75071f01c6f071981ca7070d41c6321cec4b13bd1501aea5f6dac1066a419aa06a9c1a41a200708819ac4ec066068067a81a77068ac1ae4069d17fa5d7192c1069c0b0a206db8d06db0e1b2001c3a071e01bb7071d019be071e81bfd071a01c6b071fc1c72071a81c79071b01ca4070c81ca506efdce04a53b0e062f41d45c4032580c1b96c40b042946f029bfb710241383b6a62010dc43180419a20668c1aa0060f81b6106fed395f00f653506a77192810f00f12697718e817de069b41a21069a97d01a670eda85806a1f6dac106d8e1f6d8e8106d803b61d6011a5001c36071d81c6c070f81b619732109057e9a9c0071941c6906ea01c6a0718c1c34070f41c270708d2f436d8ca011ae060ec1baf00dcba405c9d3b96d459c7f47f01a65069d8206106aac1aa10a91a00a6001c36071801c38065d92e12e802d94d416776ef066e019e007b080071941c640686ab62d00b9742040070d41c2d070f81c36070d01c200718c1c3c071a419a8071881c6f4e96f3009653004032a59c1a65c63b0525ad3ba00965200402e595c100b9655052c001508401005421205485842c1529621a07994842410b80054314041a34069ab2d88424148c064066c001d50c411672460e56f417aa54b62b046b03b6952015b4a5db63a043b5d4a01066162001c31070d81c3006fe81c226e0953210904ea403fb71415fd0740c2d45d01a6612d001bf7065c81c33063885d5cd84e002ed0a9001c31070ac1c2c070a8197006ebee5b282c1fedca090418b06b206591ba04d0183d171069ec00dca878044001bbf070b0196b068d01a69181a3f0a613e00b96030418d3066001bee065a56eb2a3d96c10eda878047d05a859c1bb20689c006ee81a2f0699018f3068ea176cca81138780070941bff06fc41be90f724196706688006fe41bfd06fbc1bf7070a41be506fc41963070901bfe06fc01be84715a2124754b63b04032e5dc15e44a26a900a753304021d518106cc9a8419a5a8dc97a0579c4e4ae019ff7e3edbf63b0431290f0cb9f63b04193f065e8006fbc1bf5064ec1bf706fa11a44a5d772ce8112775dc63a041b62fedb60907fb71824174db32a05d76cca81521b60b04c87182c10ed7418045f4006f9c1bbf06f941beb06ed81bec06fd81bb97be49aa90fdab02c5a801a3a065f11c94e6dd318ec1064a4300b7540041a36068cd5e434fc001bbc06f901bbb06fbc1be906fa01bb606ecd1bdeec18a7065e52067d819f9067f018a837e62e064a8fdc2068c8192b064b01961001be706e841be306ed41bee06fa01bb406ee81bbb06e941bf206ec80294c90146d7b90629419774019f4067dc19fa067d4d6a6fcb9769055d419357bccb73209041aba067ac1ae0068884dca9214a586c153812457a0689c19fd103b615201a4d852a043e81a36001bba064981be643485db63a0617718e8185db73a0403b6d94100edc61042f95a4006ed81bac06de01baa06eb41ba806f841b7406ef81be7064801be006eb81bbb 0x11f67aacadb92a041ae3621b94ca2b040075b01d2e075c41d2a074ec1d64068997dc4065e9ac2a718ca81065e9e98d5fe00a9425040075a41d61074e01d7806acc1d3d075801d6e075d01d79074fc1d2b0749c1a23061dc19b17355f46bb06dac4d01b6a3dd8048c1a7c069f41938073d41a7f4e506d9c1b6406cd48a97c64b06a5f18ec100ca9750425d0c6016eca74c63b04197385ba74a040075881d24074e81d6d075c41aac074d81d67074c41d66074d019fc061c019aa72e5ed6b406d901b6300ba9700418e206aa03b41b2c061d8796a5318ec106ad616ea528175ba94a04da41f09a48c81c35cb7310904361cc601001d3b073f41d32074cd799ab4306cf5a325421a040074bc1d6a075901d30074a01d3e074fc1ce206a8c1d6807a0f36e2581ce71c1b3206df0306ce59dd7881aeb6ed5a206ab4a85af01ae306794a9bf2a5da41001d2d075881c7a074f01d2606a841d3b074f41ce0074b85069b01b6f06cf418a22546e006bb81a630a40ea6392304f110192e12d067c4980a9152e98e817a0b5ca63a049f419e112e062b41aa2066a800748c1d39074e81cbd069f9fa47c41a762a8069849f01bab066a419e02a1062b00074c41d33074ac1d22074e41d37074e01d2a069f4506ba16f9a956ac0258c8011a06766952d8ca8106ae419f476c1c595dec1928209b53c60b041b300e34ea229001d2b074bc1d2d074e41d27074fc1ced073f81d35074d01d26069e41cb8301ae42365a75ba00c76330403e58c01063f3e4c8424117a0738c1c68670503a41ab4067bc1ab006aa5d9ffb719641544f81922219530a06e7194e81753b60b07e994c24106c9c1aa6069a55d01a3423006df80074981d35074c41cfd074d81cfe073d41d2b5b116622312d067b41ab8063d41962072f59a81ab706591d841ab676006b9ff2e50641001d24074a01d35073e81d22073f01d29074cc1cf3073ec1956bdfa01f4197c57a73a06ad0216412b06ad818f306ad4007a26d001d20074881c65073e81d26074cc1cf8073901cf906ae418d6b59d15e81b240ed0df981ec197a00b643505aa419f860192f128063c000718c1a6a072a41ab7068b0226416b06ddc1a62068b40074c01cf7073fc1ce1073d41ca85aa06cb98d19c41b210ea2b80607a50b9feda76907fb6952415bf22106ce8406dd05fc02ea55c10b95218040073e81a64073c41cbc073fc1cb8073a41d20073c96959b01afc2232418e9064a18f83718ca01064a1cd3fb719241edcfa6b04cf0025884810c6421807e988424100a6425040073a81a3c073a01cf7073f41d22071ec1ce9fedba49042e90c60123d0bb06bc47fb293d8ec1b96ca4b041aec06ae82065e87f439c18661ff068ec0073cc1cf8073f01cbc073c81ce40ea2350e9536068e81b3b069d5d658ca81b9ca63a041836001ce2073a81ce0072a01cac073841cef073d41cb9068d01cee073ec1cf057506be57fd8f01aec0b52c02a1d9410a300a86570402a6144100a87550419bd0a95318041ae0063cd9b018bc067e818b406bac1a3906bf41e179dbc81ec8bc1c730bb00ba852048c4372e1601fca87690419720dca858048a40072981c7e072e81ce0072d81cbe073ac1cf0072901ce5073901cb2072881cb8072bc1cb7068a95ad8c803218cc1079064a01af906ee10281bec06fa45881bbe0086430052ec5881ab7062b54d3fb6d0e4106c80390182406ae81abd0706ae062d077a107b2270bb06c951e8506afc9d82a002d508012760690eda5380418c194c86d82c10ed001cb70688c1ca8071fc1cb1072e41c7d073901cbe073a41c77072c01cbd07306ec9590a06f981bb806ac81afc06ad81ab90648818a80e006c6aa062c030770b706c850e039d4c41aec0b906bdc1c2c1f685dcb3a043ec0071f41c75072dc1ce20739c1cae072bc1cbc071ec1ca6068841cbb072f4800a9841041be307006ebd5841bb506abc1af906acc1ab66a7062b4197900a9545041abb5b7062901a0182000a65350661fd8ec1067a01aeb063f01aed0fe0a9edaf98b04196c1ff2a926a364ca8f63b05b882c018fd1f9001c76071b81cb0)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4007cec1cf4001f7607dc01e70001ead07484007cf40310c881001f3b068f4007ce81e67001f39071a8007ce01d71001f37075bc007cc436e5c601001efe06fc8007ca402618441001f2c0db951804007be41b7c001f29576001f280db9318040079e81ea2001f2c0a6431804007ca81b6e001f29086431804007c9c1ba9001f26006431404007c9018b7001f23075431804007be81966001f2f06b9c007cbfb7188641001c71edb621904007cc01f2a076c8007ca5cd0007c85cfc0079941d948601001ef80d9421804007bd81dea001ef57b0001ef4064d8007bcc1b2b001ef20789c007bc41ca2001ef0079c0007bbc1864001eee07298007bb401d08501001eeb072d4007ba81e69001ee9079f0007ba01bbd001ee74a8001ee6095421804007b901ca1001ee3073b0007b88ad4007b84acc007afd8cc007af81ea3fdc321904007af01eebedc321904007aebfacc8641001eb8070afb6cc8641001eb607b901d78001eb5ca9321904007acc024c8541001eb1009321304007abc024c8441001eadca7321904007aaee9cc8641001ea9066a8007aa3f18c8641001ea607ab72d8c8641001ea45ad001ea3ca6321904007a841cbc001ea0072e80079fc18ec001ead2a4001bf02b9001eab06bcc006fb95c8007a8d880007ab4a8c007ac01ea6060d4006fa99d8007a97b7194241001be7edb650904007a981ea0072f8007a83fb70c241001be24b8001e7dedc630904006effb6d8c241001e7e079e01d77001e70cb65309040076cdd900079d7b710c241001e72cb94309040079d81e70068ec0076b41d948201001e39462001e380788ff70c8241001e36079afb70c8241001e3406eb7b6cc8241001e32fe93209040078c01e64522001e2fca93209040078b49f40078b3b58c8241001e2afc63209040078a3718c8241001e26078cc1da3001e25078fcea80078919b800788f714c8241001e212f7001e20f653209040077fb194c8241001dfca653209040078bfb7284241001e2d2fe001e31078ac1c3e001e36078d56ec0078abb7144241001df4563001df30789fb70c4241001df1eda3109040077bf2e8c4241001ded00a3103040077ac1dfe072c40077ab29cc4241001de8077d32d8c4241001de6077fee58c4241001de40709c00778ff94c4241001de15f4001de0074e80076fd8800076f988c0076f71d4c4241001dbb6f9001dba065c00076e55e00076e13c80076ddaec0077a72e484241001df29872109040076f86c00076dc18fb001db6072f80076d41be8001db4075d00076cc19a0001db2073c00076c41cee001daf068d80076bbf0c84241001dac074e40076ac1d27001daa7e8001da9ca321090400769c29400769b24c84241001da4065f000768c1bb2001da20759000768418f5001da0066f40075fc1b3e001d7e069940075f694c84241001d7b06e9000768c1d7d075a41db4075941d7b0769c1db3076c81d6f075e81a5de819ec0e5008632604021d88c162c6f313b06e8c1ba216c201865085101b7f5284fd06db54b019700b6001d76076c41db0075d01d78067e01b770f90076427041cfa073e01b61001d7e075d81d7c076b81d72075801da3075b58a5bc01ba016933706dfd7d802590d4106acd7cc1b7b985c64b05c901a73859432a05c887fc1aef06bc0cd41be93a606fd449cd989bcccd9881861001d7a074f01d72075c41cbd0748c206fc5895bb01b7c06106cc41aa61653331fc06a9c1a3b001d79074881d6d075c01da4074d41da90759c1d71074dc1d7d074ec1d7e075a1891bac1b7b06de84cce06894b06ab01aad0639019680749402990d4100f64350772bd8ec106dd36ebd92c106dc02e9086010c19a30b26fb064841ae8975a64b041be1001abc075a41d77075841a2c50edd18019e200a942705eb6486982c17ab001d6f074c41d3e0759c1d745fa6e106dc44e8197d6b3 0x429f30a7b6e72a5a810029ea87dcb5a0400a6cc1b7f0029b2071f000a6c418f00029e67350029af5330029ae07e8000a6b5de000a6b01f320029ec07ee000a6ab2b6e4e810029a885db93a0400a6998e000a6941c230029a40708400a68d98800a6e13a400a6dd2a800a6f25ae94e810029ba96b653a0400a5c41ae80029bc07ea400a5bc1eb60029790708800a5e01c2b00297774db92a0400a6aee7194a810029a906f8000a6a01b340029a706b9800a5d429a6b9c432a0400a5cdd710ca810029a896ba32a0400a68e1ae8ca8100296d0a6925ad0ca8100296b75b432a0400a5a59690ca8100293706ae400a68a1e594a8100293407ed000a4cc1b2400297e0a49400a4bc1d7b0029300a1ac00a5ed38000a4b81b3b00293d0a5e428e400293c0a4b0196400292b06ff800a4a2165c8681002928062e000a5cc1df600292676e002971879521a0400a4dc296f072b400a4d82920859421a0400a4d1d6508681002931328531a0400a4bcc9d8c68100292d0a4b0c990c6810029250a1dcc9d942810029240a1d41f73002937529001e7a061e40079e59cc00a4c9fb800a4c40372e8810028fa00dba970400a3e01de300292c0dcba980400a3800372a0010028e20a08000a49c1be70028e2076fc00a38403b6610100292107bc800a29d2bc00a298036a61010028a40769c00a28c3aea62010028a107dbc00a28002ea61010028f906ee000a3801af20028e2078e800a3841aee0028f606af800a2b8036e1c810028f206bfc00a3f403661c410028fb00a98710400a3bc1a3f001e3246b0028e50659000a3b18b80078bd7b800a39003f259410028ed00db9610400a3ac28e506ad000a2fd29000a3a41bec0028e806fa800a3a40366184100286300a98660400a2f828b4fedc7690400a3801e205bd001dff06a8400a38c183b0028e2068b000a38428b74f20028e037a0028bf079b800a2f81bb10028bd00a97630400a2ec1cf40028bcfed87690400a2e80361d8c10028b800d87610400a2d81da60028b53e30028b40a0c400a2cc1b280028b27780028a6fedca590400a28def000a284eec00a0f80366144100283c3b40028650609000a19c1ee6002835079c800a0e018bd00287b36b001dbe3f600287100cb6550400a1bc032d94c100286ffec96590400a1b4032594c1002876065d400a1d4286f56800287400b96530400a1bc02e194c100282700986510400a0c81ba900283100db94204007ff819e100286306af000a088ea400a1841aa80028285b600282a077b4007fe01f2f00283700cb64304007687b6e992410028600a0ebf2e5924100283e0a0e01a6500283d00b964504007fd002619041002838075e3b6dd924100283b0a0c4197600283c0728800a0ec283a07ed0007fe01cec001fe6078ec00a0b32e5d52410028300a0ab2e595241001f66007654604007d901876001f6300765420400a09003b70cc100282253c00282000cb93304007e8802a60d81001fbd009873104007feffb718e41001d3d52f001ff000cb63704007fb81868001d3967a001fee777001fed00c963704007fac1876001ff553c001ff407fb9490007fcc02e58dc1001ff1079ec007fc01935001fe02b7001ff207fa17ec007fc41d63001ff207a84007fc6ea1d8e41001fef008763304007f8bfb714e41001fa9069bc007efbf2e54e41001fbc075c4007ef3b7194e41001cfeedb653904007ef41fb707bcc007bd001d94d81001ef2007653204007ecffb710e41001cf5edba43904007ed01faecb9643904007ee01fb7987643904007dc43725ca01001f72071a8007d801d26001facfeb962904007d9c02618841001fac07e8b2e5d8a41001facda8762904007eaaea1d8a41001f666f6001f3406e94007e801f7a060ac007adc01d94901001f7706580007df01f7607bf4007dd72e550a41001f6c07ad0007ce41ab1) (cond (Nat.blt j 14) 0x13ab72f192f91ad0f47cc78c1d2510ceca943ecdfc1be307dc02a6e0a51e436d3205f20fc0a3d018310a2e01d24073fc1d3b0a3c81e21a75c63b0469c1838ecaf63b045d87c000d2e52ecea01ce413133942f345ed3e13a96cd7a4e5f04a763866d3a34210a3a828eb2fb2a0077f17bc29e30a3bdbc43e5ffd0d86c41ef90095211042aae0759028b406290293d077f4cd41af2062881de20a2a09e82f53b8617400e981ce212f33742d2c5e53d93a16c579cc5d7b918d2958d99ace856b47a43fb5d20114cd4be09f89f428e70a3a029e027c0a3b01df95ec07dbdbb83d8fe4d9c6b81a630aab028eed7ec95a056901d610a2c418a100da75604cc41aee061c41dbe0a6a9d9c2e53a9d2e8ca8116f016a065e05e94a063107588e85c949ed3ac1b03c4dd41bb907d98025cc8810a98c1e8d88ffcbd43c402e549411b8660073dd7981cef3801d509410a2ac1d2e07bb01df4ca7530904d17a060ac0357911ed8b0df01cb83773a37201fb6357b40aa88794346d46c46e3fb33e43c0ed46a63d06fe841461c86e31a84710a3dccb139819c3b0906ed01ce9286d41d8ac938d78cb074c4c00c5e347a62b37637b3a26ff6395b95b61fa7b30aa8479029d8ca013f946b46a46c33c43a0eb46863b06fe252d8ca81a8ec94a0763b252810ea8218043fb61e016bc1a146a0a3c0c952fc18039403298cc106eb01ce10ba6328046b01b4aa52e96e825d4ca010749dd4e982c1018801d313702a74b806ad8ed8bfc5841f765ae0a3acfb87b46e51941e7f07de10c14e45f10fc4ac00a28c18a60028a2edbfc6b0400ac901fb1002b60eb9fc6b0400acf7adff1ac1002b60b97fc6b0400a1e41864002b39eb9fa6b0400accb72bb1ac100287406dd800accc2873064a400acdc1cf8002b36a97ec6b0400acd81ba9002b33a97dc6b0400accc1c79002b326b8002b2f0ac941b69002abbdc6fe5b0400a19fb6ff16c1002ae906bfc00ac96e5bf16c1002862db6ec5b0400ac842a6000283f0678800abfc2af9b96cb5b0400abf42af706dfc00abd828aa002afbb96fc4b0400abe6e5bb12c1002afd876ec4b0400abee1db712c1002af9876db4b0400abc42aeb5f9002aea070c400abd261f192c1002ae7b95c64b0400abc61dae92c1002aef876a94b0400abb028ba002825edbfc3b0400aa9f6ebf0ec1002ae2b96fc3b0400aa8f6ebd8ec1001ffd065fc00aae371bb0ec1001ffadb6ec3b0400aae42965001ff7db4ec3b0400aac41930002ab007bdc00aabf72b94ec1002aaddc6e53b04007fbf6db94ec1002ab4876dc3b0400aa9ae5f28ec1002aaa0aa901f26002aa3064b800aa8ae5328ec1002aa007fbc00a9fc1e71002a7e06ac400aa8c2a7d0a4b800a9f2e5314ec1002a390a68400a9c81a63002a7e0a9e2e5b10ec1002aa2876ba3b0400aa821daa4ec1002a7d073fc00a9f0293a002a700678000a9bc1fa3002a6e0a0c800a9cc2a6d07ccc00a9b01f29002a647f4002a6a0a4bc00a989fb800a9cc1b36002a72076dc00a88c2863002a710a9c028eb002a6f875932b0400a9b429260029fe07cd800a8c81971002a3f06fe000a8fae4b146c1002a2e632c51b0400a8eae5f0c6c1002a3e0a8e018e7002a30b65c31b0400a8d6e530c6c1002a33062c000a8901c7b002a2306ba400a88829f10a19000a8841f39002a39875931b0400a8dc28ef002a33862931b0400a7ec286d0029f4632ca0b0400a8b02a26b96c30b0400a7c41daf0029f5079b800a7d019f40029ed064bc00a7b41da40029f107d9c00a7ac1b300029ef07fc400a7a14c9842c10029e7066a000a7ac1f290029f5edfb98a0400a5ebb7ea62810029f106ea4007ce36fb29e810029bb06fe400a7f21fb29a810029fa070a00 (cond (Nat.blt j 15) 0x14652ab3a006ae82ae806bfc9fc1e2d54836b0b08405680654e41b15a222c4650e44a06be22e4e657c6ad00b6425041e6247a6b86e1070ed7e47d07b51f9b95ae94892e902802d951410a4e81a20402ae51c18f100854260419e04a027b85ba32a041e28421698ca8185a962a04d902bfa36f4785ef85ba62a041fae002f1ae81c341ed6be4fb4b300d9654057c436594a010a4c8365486012039c21fb06eb50e400b86b637f7fd070c1ab1aa86cc436200484dcccf984b70b74736b122046e6ac6b5241e4a0a1f4bc91ec7a0785ae5ab93d92b8bb82a293c7e01a382e36ab6a91ad0a7b90d86ec3b07adbf0ec13660d96548051fc1d451a11fe0a5f15c819f20a9988853be9f659681d8eb65a042ab5063842a2ea85b32b041df90114b036c0b046c6aa1f9007621204365c86016ac0a1d0ba46fdac13b529464656a31ef6a21b86a52ba1a433f06f3351c29e506cf0282e547621a042b710d85418055982972a5d964a0429360aab6a1eccac10a89819ea001e284645bf33030bbf65bb0ec107d00d8712055a03fb5c6011e64ed3f43b7069bc1a70069fc01d04081069f49c81a751720d75418055882fd5098c2c106dddc65082810095412047953c004f84f64f54f94283fd3f65394243b1413b002594481287812a5cc8365886012e4069a01853f139ca98ff02ab91cc9765bb12c1fec4309054590c28108751080401d4408126006e011d3fb619241136061bc00764326701bf4ef52f3d3b9a814b0ff8fe93ac4e4fa93b10b59ad6e92d99a99a01c003290dc1441f62484d1566c13213012e0a0ec194bfcad4a94a854ebafc3b045c05a8c8d50fa965806a53f0ec113d0a891851559d5dff82f01964013a4fe53a81a54c41c50b59ac6e94a835d886013ed3a14764e53e43e637b00b9756040325d44118e8029e23ec0097521049fc9dc2aa81af5ae169244bb5dbb12c17ad00d87520419300fed7580404e13f14e20615294f00694256631b25220a76218059c93f8fb12f4ef0efd2f9294ffd8f5999e0a0b8aa0a8c5d002e50c4100c9431056898f4185a5aa63a63806016116200ec435041f3200fc43506e53f0ec12ed120eb4fc3b0525a026e1322f32a9db712c1a96b32b04b982928182a1886010d8621806a1b6d2c1d86eb4b05fa0298192e00f8cefcdfceeaa1accac11819ad0a8f44a07c082402ea3e13bd37d3b43b8cba764904036e9c010a59428ff0a7a72ea192410da8658042a1882010669c2a371221ea86db32a043b619601012a93a929d0ec9dc3a1886010fe871807a1bf12c101294ea91d12993985b85bc9cc90d871080404a33b34a40d3ad2c91f8b903a83d022b124af10a4df48fc1c2001288ec928c019504c14e94b03a64704e23af632ba87549044f803710d415614eb526430a0459c5a1c654828126b0a8710804047b3a13ab3a747806490293100ba8720428ea001902274018991ec18c6c54b904b31ed073998954817a52f5952d8ac1654c63b05ec92d17ed7f59b0a958bc29a01c512d23c0a3a018624250abfc1fe4d9ec65a041fff078cc79c296c2a313c0a2c92a4ab91ec2c54881b771a8a54c63b048861f7296810fa01e62c746ad4a0a4ad1e700f6545057d8297b00e65450428b60bd5fe473072f97f57dd95298ec14b400754230529c029d51017a91aa578064376663075d0af8eb909cdd46f06ee55298ec1069c1e0a7df63b256810659b6bb25681060981d3e074e8187e074f029b82782ad0a6dc1a2c7742720141a24ff0605f746c4ae63f3af073adccc4e052ad071800361d10100d8742041be91ec47d243f57d08b8c803f829e836f069f41a6b12b2835d4ca010105ea5ec457cd1a12a98ec1d6c274 0x13ff4c2a2e27742a76f22d06dd01cf3075b95298ca81532001ef61dbf8bb4025884015f46372b70a7a83dd5e18b8aedc0ade818d15762635f24a942f1767745e85b500c531305de1dd9dd40314c8412a5073a7b1bd4ec10abac1d2a3d3842aac626073b61f6d92812764d08c7c59ec29742fe073c8ddccc89c805c2b7578c17152d76b2ba0e30f257123e62f3344a442a07bc0fe15cd8a5dbc2aa8296955a08a1ac17e178d6c32d484241ca52109041d2677100b542504029509414bb27e0aa981e67073942ae63a8620060801d330ab943a1c86010739aa1ed52c15e90739019b23f1ba9c53b04fec7a59cc296c2f6073a8dbcca003b28d41005a1491d88ac42e8fbc2a7f1e90bb062a81d62548fe1f719681342b6b00da8720439d5988cd789891d90e0a8b82fc2abe07981fe436a486010dcf07152cff1950a410a9f4cc57dc0654ca3b049a8cbd2c17d42a7b003895848b97fcfe8585cfc34af0a9e97d0cb95f01b3c0b0b81d3623a1b4a9b632a04fc400e053f22c5fd13f4f673473d97b632a065ee8ca812362330b0a8fb95e2a5eccac1329074957bc2a75004ed3ddcd4a902b483e273900da8770430a9c41e370b0ecdd49ac2cdcf21f65968157853000eec2e54e08957d8507adc4e01abc5f972912a1f196c11be23952a00e5323055d4027637b1354f172f27e0a77333f30b0d84c82aa337027566b26657c4a373706bf95d02bba52c3222ff0b32790b400eec2d54d04d13c1cb95c5b913adca5cc81989948f9cd9cad5cd4ad1e0953e008652404021949813602b527306acd4e82aa47260ab2283e30f3087fc9f029fa5f0069c02ae427f0a00a20acd41e7a2ec004c5cbc18c989ccd5c0600863240402194c41179539270723d85ec3b041e53a9ca09dd5adaf8ac42fc1aaf5360af52e4a706ef039028839428db27b07f5e80da86480482e70acbc012c72a788f5cb95ad9885d82b54b1294f3f90d8630804036191010d86208043b0036591010655b6666616c50e81a2700854200578539a976192810aca0b814069995194b050a3b02bb4721930b048f53b88fc293ceda930904eabfae8c2410a1ac2c3f3b2010d1bac8b1be4b28d0a79dbd8ea07e02c3e3b301ba8485bfd36374e71aa0aebf298842410a39a1ee98a812829e44b93a53b00b0ec00fe6fc418d01fd3f81a0e5bc1eb06bd8287e10da4dac3614420142e517630a05388007c4fb0652d6e47a02c42c96e8287b064a90b56d56e1b915fcff43edbe4d2256f26311653a21c2ba90a38440dbbc1d01987c41c41902b2a3ac0abf76a3adac1068e850a6fce802c36010ac88dbc21ee8ca816e157c079dcf843e1bd82b3123c4242e30abe81c60068e21e98ca81a87b62b0429bb37c0b0c8e9d2c189da07f9c0427079d0ef81d93d53812f48b75dbb0ec14205b52382bf0abd81c3c0da8628041a3300a8633052ecde1edc29b80b0b8e8d2b188d607f8c05750f14ad6eb52e6a16ef089c41b7f0aed42aea4b7422015d03c1bb8213a060c81d3f06ba0d28600cb0ca95f55fc28b500d8724043fc0361d0415a474d821a040135079a8dc98847f1298191bb43e56b14a81bbf4e20c2963006542504c8cadd5e03ec046922b3a5007521004cc1b0bd22852f43606bd01ae10642b506606ae019c1a08b14dc00684e71b45a522f4680e74a36e123107998db91f9af1b94fd00361510100d9655055ccb88c8819e42fe5fb1ef79290293d6bc5a60688cd063d089c2965))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x162b6e10ad801efc6ea5792ed00ca6430593686ba0add820b3b1b941f3806fd52b94852e53f1788186e0a8d400acb01fa14ad5204b84fb07de81be96cf8bfb298e4100181c060a82b2c157dc1fa44ac225097521804365d4a012a4073ec1d2d219630a042a7a6a042501c2217ff56f5320c18be0ace82b756b46b56e16801d504c100681885add50adb12d54c1895a07df97fdcd4ca42a777f60adcc6cc76e0364361319adaa91a91b00255084107e00a9644059ac1be81a40a8751805ae5abc2a2c314650828107ee52842d374ac72c5b5642a30b041be701417a5fb6b13c2b6672f0a9c42b6d3237f04af52a0e64a05f91f95b07ee5b57f30acc05c89f41bac85d964a05ad5d524cac10b2f02afc3b407bd070afec282b2eda75b32b041aaf4a74aada9ec3b042d310a4f405fa3c5d57d9ab0a0ad85ca82a6c0ada06a0bf9fac1f735af4aa5250e14bd1f47f2335975c32b04cd4cdc1a6f57306e98efdac02bec0b2e01be40abe0ec15258868175ba32a06dd70cac10afd1ee41f6d0a091d6a58a81a75b62b05d698ca814a10b4a51f9bf969c28be75ba62a0405395f109788607da91c85b17ac7adfa41dec1383b856b67e0ac902aeb7211640a98dab02b3f32d17f00507da51c45ac7a9fa18f18a579001950dc17eb7ea7e90aee15c8be8bac1dc9c0021d51012690afb19ec365d4e01075f82b20535002cd1fc1f6546d1675e867e5e61e67e4064a0acd988195ebc490362507ab1fa5fa1f981d3b2f70740acfd08499c1de02f6534077dc2aff67967c075802ce707e911b02af54772656ef0a7a1886942c1061ec01655e667c0637ad1225e42b16606a20b147d46b1e47e2064996ec2b0c7287b82470abec4f4a07e2650acf4ffc1dbe0a207c20394187a154c82afd67767a3b13ae0730a7982ce5c65420904af08d8e808a51d02be700942020428c2b3a0da92080404671e021ed02af72610ad7240c1e8585780ab59f95f1ee8ca97899e1ef820acb57ed10b2b4f2b91330a3011982b16d829c77b31bf7bd1605bf2ac63b72300dc635041e04dc19200abd48fc1db807c076d9eca6a05ed0fe99b02b36700318c801fc621090441474ee4743a8259b82bbf5f20accc1da407d12e0abfdbc93a97b65b041daf46b22d011802996c028403b659415c4e56e0a959d86e15d1ec8c893ad1c5ed8c5630abbcabf597b0ec113000ec322061d770ec123906f3f20acb910fed82805b66323d2f45aa35952810075212042af60aed8036a0881c65210905b9c7202b28a8b652a041da40a5890d488b2ea5d64143f01690c12e5ad27a66b4e007a46607cb10d06b5eac18ef06cc5cd1df8946557323626557f3213f2dc842414c1cb66620b0e82af0974b72b042c7b22c6e16e2fc65309072994c2410768c0365d1013e50b1d41d7d6316376bc1fb2ec3714390aeb2a5ed8ec10abfc36a5c60100db0b9c4996949c998c6957b0237236f20c2e97cfbdadc68848c490043a4f21a47a26370aaf42aa46ba2ae0a7f0b9ddec29ed06ec029e5142c290a6d07841fba42a0b3810d54f9ad5d2e98a810a1d001a25397771235a226f66006f3691d2d41f2153e77c2eb7a00f406875206c9998ddccb8cb9029f6315e45635116a13c10e0025d08410aae82aa106da8b95adcaac29b12e40db7418041c2b5ef77707ed86f44801b7642606dc02cbc43153a6b106dbc1b74001efe4262372bf072a43c888003610ff57e26b63cb54c32b045f54d1dc8d92552ccac143577a36987a954a051654c32b059538cac1 (cond (Nat.blt j 18) 0x13f40accd3e81b78061f01a7e85db62a04007b2b166806298dfce8c1a3f467069f00102bfe3e1062c99c01e88c5ac0ac199c18a5062b82bb715a8829b90afc029d4c0fc02d747f406289db6a5b70ec137d3a10add424650b6c019f00b6ac02ae0786623352000773b763a53b66d2ad6615a733206dd94e01b7f00ab018aa20ef418ae6eb6a307667066266c7e257f22d6ae764668062997e96f47061d47a830a9c82dad13b73f082bac142b247690b0802d81a02bb106db01b6a2c2b250f200ed58e19ac19730d6c0bec05bc07466e66066a060067ac1b6f4600b38cdf0187c011983001c8ec98d54d88a5aa02b6e07ee01b7152e0019e50acc81b795ad016dd7d0a9818a40d7632804ebc1bc899a958f0187a1c187700fc63504dc8dd803f28d41ed7fc6b050e0bc819e35330b5f82da343f0c2d6673f7610afd81a605c1c6c2630a7a82b68edafb9b0419bf00ec418a26bf6777b62a0637061d42e41b60733068f82ba00afd02af8014d96c17b4ec018a16be6760696636357b52206a17373e03e4071a41c68222071dc1984b803b65d01731074a530adf9d76d92813e0071b836d95201071b007b127b06562f4f44f31fc67d73367b061e54f42bb207db9cf0ef153680b4fdce1cda177192813616e61d6ac407bb7fad882410718d465882811ff01eb49dc1858ad3bcea018796b60768580abbc7e19dd13640afad9e5cbc1f6a75dc64a042bad73707cc98e98b036d88601202ec3017d8ed01852dc5e45e0074df58813b18c98cd59969070a4070f9380edcb064ed0c2a3ae5e81a87c62b055d819af008721204b801b622b90abeeea30cac1007bd9b8833b5a026e0ae95863262462e7a40b5bc2ca6101b33066bc057e57f5cddd7e98c588d8b41b2b075d83b5d460106cc52e419ad3b087db62a042d6c4280c1933066a4032ea1c106cf004cdcd7d93dc7a99a42b2fa85b94b041b314ee01df499d15fb4bf378061a5a981d71202abf0adf9ca0ea18ad7f589d4e988c18610adb1057810ec4025d48c1077070dcea01b245e606c981d5d76d8a81060b80392f0dd418666a3075b89902b7b72577a5f8142abc5370ada4d6ab620060f9c88ec4e958ec2bb80075216043f45ec2a2967c074dc307dd81d6e4a9719620a048dc07772612d7d52e4dc818636a0075ac37194a010aae02b777213a1620114b02b255240afc830aafea3719681068f019eb06cc405bf23e217c860aaf81a2906c8c01cd9d7a93ad7f48f57c41b264e306cbea1ee56c14e7067a0036a58c1420fed9639042ab94e285dc62a041a24013c0bc01a55006e18e5bbc8dc183507ed81c81b8183c0acf974ef5fd2e062927c1ddb42ce5182b6e07ca81d617be6f840eacddc025c84010ae911e51edad14c10e42a660aab82baa0749419c20b3e81b63416d96842cf63786e1070b0de9a9406a35a56f26f007088bf17bda85398025d448152d1394ba0a85108041f630125f809da02ce006d069060dc2b396240ff4b91b3632232060c0accad81fa91a506f942cf63726ef06099b1ab0115f77394e907ec08c4182f46d341f3f0698056e70b2fc2981d2900b74250402dd49412af85db74a042b336eb0b3c8006822d060ad1a4d735241f3b0aab002a1d5010ae94ad403298dc10608818818300acc97f52c978818200cab01f2817e0b0b8dac3bc2ba37ff3210da9758052ec3bc02290609d1949731141f370aaa18f1199ae17bc9b8ac93841fa81aa 0x1070bc1b2306ae2976dce8101784286606d5bb0ba973804079c4532d9a818a324a52d52c7650b5b5ef5285bfc2dfd062b4f884bf1bae4e81060c1498ee0ec179818a30d3b8606c8c0214c90106c9c06b70b4dc28a14f00a28c287e0aad216a5ce810a1fe16ea4e8162d5ba0163456643bc00fca6504ea802e5cd4100b973705bd82df40629018386276b976b3a14e63a00670a0ec1b200a4c82d2012507b63606ff41c2200c484e5d5258ec1061e1bc400d1076e00099ec0306477468061d5bb8021db0021db00215a401ddac01ddac01dcf401dda802018ed007063b401818ed005063b401018ed003063b400818ed00bf020018f94db88666962c0b0d019b87ae4380c54370075436042c6e0b6f9ee402f9063dd122b0e36ad1199c2c327ac079d49e818fb063e50bb193d4ec11a736900bdc18f53c26650b0c1ea88a4385aac9e1bddcd82bfe6ee3e41b14e47b57321b40b790da0024bd818f4388a02c6f079b8381aa9ab418eb068e075a137b0b0a02c644261b9436063e1b8dab018e8a96dc5b041c8f8fb67f1ac197db32a043b65d6010ed9748059cdb8c2c2a7af0afe1e902dbe4be72c002e8de56cd5f8bc039818e75e70c18ee208882c69068c81be21020b0882c3e0a7e839d0810c02bff6e2063c818e40afdc6c805e75e833f5a000bb818ec182c670b87a40b09d8f0ddd6c55f040ffb6a5a4107ad9795798cf55f802ec063a8452977b6a806399ca4187c7a346e0b5f425f27a20b0958e96905842d96fdacd4a07f97a830bd0bf7a90b6c02bf10be13b7f46a056657707fdcdc4ff02c2c063b9af8e91cac2c3013d0608c58d333d0036b22eb063a42d56f949c7f57a43b614a017a00b08d8e16884fc2ec2f5e9c2dae52777a67e7796a606391c9c187a7a146c0b5ecdc41b325e10b5e01a2c57006ef019ef5757fe36f0aff02c2a3fa6bc063b02bf10b0b9ca42db70608400b37ff6a90c18b00b5ddbc1abdac5bbc1bae0aab43b61ca014703ee7f700fe018e97266be0b13f16745756ab67d6a72e76a306384d6ad6355f81850f10a109106ec15b41bb95724193c182900b99a8818e031ab17dc40f04333f7063a1c95af58a8500a8654057b58cc2bcfbd9c95cdfec2daa069e41d736ae7783eb56b0af95ea41baecba7639042b3c4250a0dc2c380f6002242b4fb59c15c4991b8de85e80ec02ba90b806eb1ab15a4021aa0fcc18e47216b90ac53b6a17f82636e22e267e062f10ad7c580b78d3e42b3a0acac2b61150bde80ebc02a1d40107085847b062a83b69d601279062a76dc3b05e84067e0a82be675062cc2ea152010a094b28d56f569062bc9f8f3ff0a07ec63d621c30b043ac03c2c293ec062f5be9ac8294f959a15a59fd9c59edfc48f1aecaed9dc18b56f8061ad9c818b006130ea10edde50a0506e915854f01bad27c56634285dfc288fed58d8a41aa60c36d94a010b69c30acc87c82b39203a490628c06f43fc4a60aee5db000a3b830699002b7673062c48e1adce91dd5090fa018b96f66ae0a167b66d6775a30a7fc2b7f0b69ccd82c696f212a36d9681069881ba8edafc9b042ca357a17201fa8f9418b66f36ab0acac2b2c0b6918d41f99e19a99d019b20accc2a1506010728c2d730c18a5)) (cond (Nat.blt j 20) 0x41c79065fc29680a0a000f60fc065c1fd81cfb0a5f15a81d52802d740a59e136d8e8184da92a0613654a81061ec26aa478072d018f65a65b9065e400fda95b62b05807c0a4f000f00f60fb7f0073d429766bf7b95ea6330a5841cf3079e91e8197d0b3842d2d003ac3d43e83bc3a81881ea36f50bae9bf0e6347ef073d1b99ba1bcc2b7d0b3e81be0066cd1feb753905f7e65b100eb970048064f418e07b67b45e55e300963120428ec62f072c99842af9066a45c7b7fa5e810abe419740658419390abf02cbc071fc1caf6a2081a7c0a8942a260a7d01c7a6a5003c01cbd00eda7606129d4a81a75e93b0400f10ec0e6642eb162b5def96a41e7a7e67e36255350b8801870006521704e07a803081cb8501e35064fc29ed06067143c06ef8193b01bc43f81a754429fe7aa0a7fc00bf0ee0e95320b7f4186d7bb6a0008754005b981bb36bb0b3b59cc1c2f00da9760429fb099ec1cb90a7a9e9c18e1624003883983802ec2b2e00b753505b943622099d9aa41c73072804002ca31004ed072b1dc19c40062fd5a168818e4002f43843982b290bbf42affcba9219057f6176a4a81064cc18b70ab9d0c04f82aea071f81b3c00385fdd3b53a5eb9dad9b04669063072c3f2a54e41cba9539050b19b400e00bb5240b7bc183f578081ca8101e25064bc18b3410b000ba638072b3fb6a4e416bf0788c2c63002b82e17d41ca50728c2c3c12aa96db3b04193f061ec187f52e0b7f41c7801aa42cbb0b3d8800b9750050e9391da400b70b90b45f37ae072cc29340a66e566c062f1f81de985640b7a02e78060e019284fc0712da9ca66519515fb538c3aa552010a9540804b062a90d1967742a423060c43f95a02af606df41c7f06e82a36dd6810b684006491cc040c19200056606e06a663a1a607285aa000ab0ae6664bc078a97a01c818fb002c82c02b5ee42de1060c53d59c9094ff83e558ea76d8e8106ddc1df606de81c790b5f15c406bc43466e63962762b0bd0aad000a70af0ad0aa7e7064e81f1aeded82dbe060b93c9caddc02e6e4330629c96a05e90a4a9b00c632307fb18ca410628018e94284253fe070fc500dba750509a56e98e8197ba63a05f5bf061e000a50a10a70a40a90a362b5e3d95ec3b050901d5ad1ebc2db70609d3adda42e6742c06281d5298ec1063d9ee58cc36e9d601a95b63b0437b92818755ba1fa07da4256553a0a3902da11d07ff001fc2da31ab077a42c290a39800a10a307d07e6253ff0706af7aa0b6c818224e67640b98818f3636cb754290436a552010d954080551c842817f92a1365ca810b5e828e45330b3c763add6810a3802af60abd4007c07a0717a30b6adfed2fc187f11c9c02a5cc410a286a365ce810a5dc28bc001dc1d01e41cde802da87f84bc00a9322041dbd00a7326042bfc0a2e42e3152c7f10b5ce9365ca81001c01c419c1d41cc1b41a81d01a17dc189a85df02da47f44b80afcdbc5cd82e340639002d90dc13f8061b0187767f0a1a16b91f91f5bbc025cc58137b549731a04800ca9770418fd1840a1dc296e0a1e02e2c0a2cd8b0fb61365c6815f706fa6a765ce815405e763dbada97a0598c0061077a028716b00ab9428b20a2d0006b0690607720b5e9fa92b9b9cfbd7d149ee32a56815e0061a5989abd8e53bc1de6001901a419dc7818566757700b5e1fa12b1ca82e28062e168c1e790718d8e8fb418ae53900b9537054d94dd44db8cb076fc706e8828ae3b57ae4e81d8eb93a04182c4bd00d5312040360c5815edca6d81b0407418818177690b5c5f85295af8f9818655f563457c6306205eb0c293f06ce41b63 (cond (Nat.blt j 21) 0x117f17a0616da073dc19f9066901a3c068a018ef15211f9df9566a30ed8618069f6196810b9f82ae3067fc1d270bbc01d68006945e05ddedc18bd06fa82f72063d019b07e16f90b9a41be2075a18e01d675310a2bc1a3c005dc695d1a01791a11a6075067d8297b5e707a9819a0068e019f55c2f320bd842af072c6fb7280a8802ea20ba9da802f2b7622c70768003fad941065dc50a92108042af07ed53706984025484c1a9d952a05afc2d69006805c981a117407217b6f60b9f42ea248197b068cc29fb67b067c02f261a92d94e81722067c029755e107a810073b42f2c0bced7d97a81a220a6ec30aaedaf59843e41920a4d952a04017166c068a41a3b072b91f693654e81005b45f02ae6735061b019a3528063a5bb8019440010a2b01a310a97318057956942ae67e3005b85a8a0aef5d8c036a18c16fe2390679c47ab06eede9c19ac671068dc19a117ffed96590419f76e96fa5e40b8e41d3887dc63a04016a305981986141ce27b066e102f3da7db65a041d350b9a82aafed8fc6b041cbc065980171163245c859c5b418418c5b9a999ac19e20a59d6cc1e720c02a1d081072f82efd0bcb12f4196f101964065cd4902aaa7ba072e97e81b73005845945c0716b6e56fc6f6142e6f071b01d38074c58c846f13d9a5a902d330a90b3edaa16c419bf079c01bb3063c02f3884a952a052ec2cfffc6521904016216d168061e02a6a075e42e7c0658819ae063b1a942c82cec00316c1671666ec6ea061d58913b93bc2a7d3310b9ec1971060e93c418e777c6bc062e419ff5a56ee0b9a1a8765f94ec10f601b13f1650b5b02e34184663065cde85ae99fc33d5d42e69066f13b00371954101913d0b5a826614f8066f1e8c40b8c8777807fe13ac1d30018584f036ed0b8c42b710b5a44066f97d01cb04fa0679419b45ff5e1a9dc65a041d2e0b3dc0584e82b6f07390f0b8bc2d67181d32766118f80194c8c1066ed7c41cad07e06788193700ca632056f5c8c4b46a92b81ce86ef0b3cc016213d061c53d018727660b9c5bac18e107fcdaf52b5ca3f2a596410113c4ecb067fc2e2a0ada829ba0c19634f3067f4282707fc99d7b1bf16c156a067d003c4b44e44cc29b8202b680b581e9c7676074f019f0066f16e018280d8dc1d38066dc19b3066d41ca7621072a42c81cb10a2af6bb196810a68c1fe9004dc4acd13c132061f8021d4d017a4101d39067b419b95b40ade02b790097211059c8292f0a6d05067e4476f0829a04b9072c42b828e9004d029b36bb63407ff16901ffa0a1a802481381336ba0d875380421d4c2010b4e01967061bd5880194c0c100763240419a50096534042e624e107fd018b20a2801ff60a5e400c49d8a4008182400182508a5b05bd066bc012a12f1200ff060901d290a6a9bcc182166373d875b93b055942e25875ba3b061d6d8ec17f9063c5f9d5c15c42e3b078b018ab062b44141f6f0adc02cefba87539061d698ec16ab0bd8419b16b6078cdefc1ffa003e81ce97ba073a82ef1004883e44a1dc5aa82e240b89c2e396225e037c0a9c819aa0a9d15f8012266106f0bb9c1eb007ae4e6a9096fc40b89800f5122121126007541205fe81cff0a681f9818377f20b1ec29776367a04a152f0b4dc297e063841d2a003fc491c8da99fe41cfe0a5fdad42d242818e95680b8cc18a30d8f1ef828710a5a9da0296807f9f65bacec13770639019a5062fc1d2f073d800fe0f80fd1220f76b30b48880639d5982e317ab76b6a47f7073f0297d065c81971063f01cfa0a5e019b4066902a310aba81ec2a320a881ac420a2c54b01e7f 0x10020d0003082d02de00031ed0b18000c6444d000c1b1abc00cf06b0779800cc062c800818b20021f172e007d47a87c0794b0ac1e6069941a640a7a98d81ef50c2c391c46ee7290b6e1ed01c380a3941ef600fa965055a5a9c2fbc076d401819471e30aa1ee6a80a0d8182c5620bcedc9c29800641e70e30a92078ddf819ec06a901a700698446eb0b6d41c352210ac8ddcc1d75068f54faea7f1ac10bee7b7eea281076c400611418290ae076f1fc000dec800dd84009cfc01e00bc1bc1e61e31bb0a24c18266e40779510679ce7252c2c2f0abf02dae76c1018a40b5e97d5c8c2f3306199ab418304f80a3d94801f32402eab561d7eba5a0419e1feba969053c41efe006f46e41fc6e078c80b0b100608db841de20a98850a2e0372013c068ccaebafc6b05dc401bb1e11b707d3860b0a82af7767060842da96bf077802cf10bff7fae98e4176f002d479161bf2819e0141ee431ffdbe01eedca65219041a6c069a1ea1db01a3e00dca33058ad79dbe801b61bc0b21e14c6c41e07066f401d4c90107b8087fb6b9076e9bd02a3a7a46750a08d4bc2f28073006d02c111ba0761b01bd1419bb6f90d753180467f96b7076e02aef0b685cfc2e310bfd43f9bda1f6a568113d068a13a818f152c4f2d7eb95a0401ab1b6346b01c86c037f66b40a8d5dfc1ff0069e41a78069ac28ab0bc8dbcc182007ff82bff0abb02d7e73c0a398212f5357670b1dc2d6b6640b5b001af3027f56b3669068e01a75069d81a780a8d1df81d23073a401aa1af1a92c6d01c06b82a3324187806ff029ae6f1067b419266b2069e019e256b7ee7296ee197a17901e27060882bfd0a0901ff40a08c29690c28ea6260a3ac28b06310b9842abb0a097eea1d6410aad42b6707ff401a81ab1ae1ac246dc6c87061d9bbc45e47f90a0e8283b068802a3106fe9ac1fb17981e250afedfe019e07276ec5e20a6b0025949c10648c02d94dc17e85630bde028630a0e801a9186941ac406fddab41921067a02a2e141a69562739669eb6fc5b042bf700eb632041fff002841a06c46886b028031a67e27e40a8ac186d068fc19a6065d9bf5ba41f97d96f42ee007ac41930064c9b9418a35630679418fefec5309041a68069941a6753e0bdcda8d9954e42bf40a18428620a0f801aa07f1a91af06076819b9c1f02ebe064b837310a8a42a02eab0bb81aa508c1a31065ad8957a8c00a972404007d07e1ad1a817e102db30075326041eac6e45b8061add0bca0183d09ef4192d6e0061f818f9069841a63533536074a98f41d6d005f06981f026e371b073e1a8180680ba84017b07b)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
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
