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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x47a87ec7d06f44c06f82a1cc6010a873280402a1cc8100a8734044b87883f69ce01063cb7e65b07f9950241130131dc9fe6b044c69f7256810dc9838042a0c8601ec95409044b801ff1ae0fb1adecb8769043fb2ea01007b47d85d84b47c47846fc5e05e44cc5d04dc3dc4e018419081ad13da9c654a0771b952c1ca9e54b07b7194241350c5942c1a8c643a0401f11f31b31261e61ef1be1bd1f41b51ba1b81b71ea16f1711720f069d0a712c131ea94109041c05c85cc5d05d41c41c849849c1cc1d05dc5e4f13613c1aa138a97c65b042ec4c04cc4d86b83d3b190c241166431620b0580e7db8e64b072a7992c1edc6209076e3996c15c3fb2a20166a0f18ac1a85c64b043e41b81c01c41c801e51e71a71ba1e31b11e81ae1ab1bc1631ac07b16506516716616816916a06606716b0075436043e83ec19c1a03fc5b05b41a403f72dc10750740e31771780754328041bc372dce0100cb877043fb2de0198fcb7a0402e5cc810e70fec8780772be62c10098737045e42fc032ea041831960b044c3d90c4241541960b042ea0c601cb8e64b042b82e802e10d01cb8e65b0402e0c4810b8541804372cc601c85e64b072fa50e81303b03b42ea54e01ea9f64b054c6582c10b853180614e58ac107532180514e14a586c13837214a01a85e64b0773faa281006945a45ac6905906804805b85a3b6e58641123122124125126742961b0401d509810b97548040261d5c1126edb962904a83a962a0616a59281242b42ea14a01fe941090590c84241852941b041d484201005a45c85ac3c85dc5e060f40fc0fd0f50710ca96080419f72bfa6c10e7fe9876904016516e1670ee17400dcba6043bc3dc3e03c3b6e1da4100cb87504036ea141069060005a45805b43a45bc2804d04c85904dc3ac3b43b03b83bc3c124c03fb29015803b2a4c1601ac372a6201edca659040372994197a654a043e83fc2c42b4013b13916212d12b13f1661370e207916813d12a0fdcb78041fc38838c3903b03af6e7a9ac107d0bf0bb0b300ba862041d403f72901edca86904032a60010fdc98807b725da4100dc96504f6580fea988076faa628100fea65043f6e06010fdb838043f6e1e01b8c971a06e3250e81b87ca6b054dc9e64b07b7299241fe64109065e990681003cc3d83d04c04983e42ac1d82a590e0107741a960a042ea1c6010a20bf871960b0772b992c100e654504fb7ca41a0540db71080401260ea0f91220a20fd643c449c3b43ac29029429829c2a02a42a82b018fb72a5a410ba98380450680b60670b8741806a5f952c1b8ca97a0400f30fc07c0f70ea1210e70e507e0a70b30b806a1819adf2a5681102f21e550e81074a95e64b0400e30e10780e00bc0e60af0b75438041802e1cca0100b87320402e1cd010b40fdb73807aa550241db7e65b0799504241e65421904c9d50681839542a042e0c8601003b42b83903883ac00000fc10ee06a0b50b30b90b80ef0f00e506b06c06d0098603050c6182c10a984380610a582c1642ea10a01060431960b041b81bc3f72e2010fda98807b6a5da4140cedba969042ea50e010ba9738076a7952c1da9e64b05cc6582c1e543109054076543804707a0b87318041eae1f196c1076073001fc2842921ea596810a965480421d50e0106a002dc1f41ec2ea1ce010fda878041c76a3992c12400b00b20760a70a50ae382cc1e41dc93d04524d455664026190c1edba86907b6ea1e41dbae98b042a190e017a61f992c1e6431090400aa06e07f07d0a6182841c42b01d01bc2ac720928b30d38f411483f6e8e010fdba78043f6ea2015d865a6dc75e7c18018418818c19019400a606a07b0790a2000009f041f01b029c1bc1a829803f72d010fdb98807b6e58241edb976904025d80c1431760b042e5d0e01741960b076e7b1ac1edb965907b6e592410fdcba8043fb68e010feda78043fb6a20100edba504036e8c8100dba7204036ea081cba8769042a1d0601879654a05950c42410a7543806eb150e81ba7c65b04031951c1edc654907b1950241c643109061ff71a81317540a061e590e810f8731804018000033c1004210704018400431050401000002fc1004310304010000037c10000003bc1000002f0401d95181005480326184100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x132b2ab0700717801d9088100a98320498836e60e012a12e42e32ea0dba838042e5d0a012f41662e600cb0c98ca0cf4cdcd88a941a81ac23c1f9300bfccc4c94cf0d84c80cacc9cd889ccd80cd82bc0150c4410e5c65310904888a88a8419c38c015080412f71690fec648072e5942410bfec6520904a8cbb21e594e81427651a050dd94681439651a0419821d0ca0113a2220b413b1ee0a91ec0a80620605560a9742805761a6402f23222f3cb64209041a036d90e01069dbfec6a04032b3202fc2f62f42f83303312f326232f3250ad0dc872804021d89411f1597270007642004025908810a964280437190a010dc942804b8b250c424170b916cb87619044ac7cee1f152c112b1be0f87428046ee1ffb1a817001d904013c36ea6201cba9769042a5d0601b97c54b046c97e54b076ffb26810db97380436e5ca0165c06e75500af8b80bd4bbf150c4241b96c54b043725ce010dc97280545c1a58400dbfecaa041d83f48c400b874280436e1ce01c87e54b076ffb228100b809a4ba4bb4ad8ab4ac4ae0bb8ad0ac89ac9b49b09d09cc9c89b89bc9c09c468429570764328046fcaa437190e0100ec64507b1908641ec6410907b10c424110322b27922a0eb1e626106a20898918a6d50c8424100b94ae0b84b98ab0984abcaa8b9c7e0ac098c9b21e590a812690ab2642770af22e309f4a802e5cc6012280bb739642a046bc2b9617b23c179065a97c43b042ea5ca01729641a0421c84201e43210904c85502c1c65e43b041d94ca0100a8c6fc88c7fd900b8722042b002b727b2aa2b32332792b827e27c2a123523623723823923a23b1f023c23d0e84832302310a00a80bb0b326926a06426ba7dc65a04027f2b127c2a82b523127a2a02b627516923323523423623723822ba97e64b043bc4d44d88e84dce12c0032102044a880765418047ed82640054211054c65210904021d0d011ee739652a0421cc8601009f49b89fcaa08a09cc9d8ab49c48888a88c42f45c08ac8fd91f6b9dc65a041e07c42e550e01078174c95e64b0418037254e010fe0fd009aca9c9d09e09a49e8a8c88c9b89b09c4aa099c8948987808b02e2e77192810b94328047ec5a437250e0100dc865044dc48488c89089489848848c89c4904948a50c9946c112a12c0fb0fc188d4f1ec1a806f1e8b7dc65a041bd716b1abec9421904499cee50a8128e1bdba9dc6b04026826107654080437195201005410107b1944241008fc8f49888ac51e287dc65a0401f227826023d23b27723a1270b87548045cc5f089c8a0031951411772c2f45e038c2b43942ac2dc2a21f2a56810098c9b89949c88f07b88e48dc9d09cc8d87c07c83cc3d03c03ac4d87c47cc7d07d47d87dc7e07e42ea582011b80a96528046e76ebb26c1220068ec6521904887b261da41b87c64b045beeb7262811350b40f1b8dc65a043bc2e4026717c22826922923c26526023022e26a23322d1e51e70e71e91e81ea1eb1ec0e80e917d17e17f1a03c7b42903a83ac6887bc7c03b028ce1b00a965080402a595010a96408044e402a591011ae0a87548047d4372a1e0106eedc6409046e02a50ca011f41a7444e46d859c2a550e0112a16c0760a9073505a82bdcee10a81501e031b81b20e50ba8538042dc2d43a02d8398023b2222241701fc17117217317417638f4130e5008f08808e87ec8bc8e05bc8cc8988f488c8846e01d83cc6e86ec5c05c45c85ce106582c11bb1bc1bd1be1bf17400db965047807842f402a619810601aa1b200fdba405c0087544047a47abb6d952411ee0731ea13ca87b65b0661f196c117a1ea0fec988043f59287c21ce58ac11a8db9e64b044a41929ee50e8113ca7b842a0429cc86010fdb728042d5cae106810a721080401f11ef1ff1ee) (cond (Nat.blt j 3) 0x47c41b8cbc1f41e804be4394321eb4302cfd42e404a14a34a64b247c4bd4ad4384b84af00c9643042804b42844bccec4a91b90e85d02d02bc2c048831e913b298864100fb06e44942c42bc04b44ae12a1e60b2eca610904047d47b4ac4b20a3b7ca64a0442f532aecb96090403e647a47836a2712e70a90aa0b43ec011c92cd1f11dd1e45d10a01fc498cca1f299281b8ca65a04bccbfcc98c84c9cca8ca0ca4ce0ce8046f47947642b4ab4a24b04a53e24a64740fe0aa177ec631090403194d410dc63280530fe43f07012712032c3f60b40b54661e300c6437051a02d42e10c82e82ec2f8ac45904ec1c82fee5718ec10e80e914828d84d8fb7290241b5ca63a058c6902c1011f128919829038001884001ec4210904047947f3ff47642a13c0ad0ee0ea0e9b85c43b04be4394be8bec38ccb003fd47d4281af0e90ea0eb00ff119d1951cd1d91f12840190c44138843c1b64261b91380b7066879631a04046e4614744644621b100fdc630403f25841183b8018c40c10eb00c631404031905010b3dc6fe4b042b804364604674693a946f47243a43d4773f246b43b0e54293790ef00987350590f00e92f568488efc1f4dec1f8ac81ed812e00edb8504ce869f6e3f9ac13f22f63fa3ac2bc2392ba2624303e92bb006431304a94f9cda898b21f992c1fe6310904af36ffa628137b2a52bde95f64b0582bd2bed85e64b04af8c2622310dcba780482accbae98b072fa54e812bf0d8531804b80b84bc4bccb88bbe16a50e81a85e63b04aef6ffaa281010bd198ebc1b41b8a8adf214a81b7c853a04af0ae8bb4aecbac04374634390dcb72804cb7c843a049dc8e64b044c8043a43442f3fe42843f4353714254230ad3f10075432042e00261d141062842961b04e94fcc8a08a4cf82d161230af2bb0be0eb0db871804036e1d01872961b0436dcc6010db721805b3f3dc6431906990c42413aa266b8ca64a049f86ac9a0032988c100ca613049c48dedf254a81b7c953a04912fba9c64b047b85c64b042a150e0107307887a964a061ea50e81cba960904d8803f24293ed3ef4243fe23a18dc90449941ac82a127f2b22a02b000ff4fc50a0fb0fb8e8d08c2a8df49c899c1d8ee8dc4f409932e5952411342b933eca8e64b04236206d36c3a41e32f700fe9080facfa48db2e58824137906d149ec9ea54e98ac10db853804197b2a5824123433933e00f90f98dd4a9d0ca586c12a833c277952a61b048c418018403e63f13ed3783bc3e33e13f23f33fd3f800c9613041a8ecc0372d9813ad36400987550401d50d01cb96409072e59064100b964307b2e5924137b96fec4a06e5b292c1531640b0403190401db6fe4b043fb2d6011f4128879531a040310854100ca41307f90c4241b96c43b06e5710ec1b96c42b0771b90ec1879632a0436e54a0100db9540436d4c601b53c42b048e4c85902c126a239952a41b0436e14a01b8ca95a06e1718ec10a8531806ea3196c1143a0036ea541eca96490402ea588100ba42d836ea1e01cba9649061ea58a8100df4dd8ea4dc8ea0eb8de4ddceccbd82ecbd42f01c86eda006421504019040c1cb9610907b71842410cd8261d086411620730651b90be36a00ddcdb0e8cdd8dccdc4ca0ea0eb4d0074215041d08a801d0c441edc65190661cc42416c700b9871044cc2e1d0e010db9748050c5d42c1323875960b0402fe3a4369367233591324008743004037736b3673652e42e31a9602c0021d08810db842806e1f186c1406a0c5d942811a800873100510db831804033d37237536f36437036237a2ac37b36033e2bd2bc1a20a20a3b86c54b043f43fd30086422042d2e3190a810a9842806610c42413a0e590a812c36e10e010db87280436e086010db832806e3195281cb8760904488020c8481b8c643a07719442412ec583a4033c36b2e536536a00db984047e4bb81e0be8033033232c32e33d27a33a3672e3363368 0x56c16ac7cd2e5d70c8c2e4bec2b81b919d75795300a10a22025a233a324325016a96b16bd6b93e15e14bcc9d906810b973280433263250ca9728041941cd29c37828c05aa5ac2f60a732632807906306d0a200ba6430405bb5a45a65a95b557252941c3bd0a0cb9e65b07b2e98241334954a60b0405bb5b75b15a05a25a65a55aa1284f453ca8b942a06a2e50e810a8210804ee8bccc85d82c14fb5213b010e8c05b65ac57d5a15a55ab5a057b5b25320a175b07e1237bb2e502416d3e13e53ffb2d9524110372ea20137f3ab56f4f5009540304ae0ca42941b0ec005b15a657a5ad57c5715754e457b5785765a707c5974f44fb4f5cb9ea6b0403a991c1ea43109046ed491284b8c0372e101501d43721ce01510b403b2e941ecba96904195184e0ca6438061f299681ea6421907a9904241fea654907a99502414695602e22e32f85851bbdcafe4b076e7f92c1b9ca43a054015ae99790ec1a97e43b04b94afc1d8057957d56857456153c5645735725675620680fecb88072e7952c14be4e50dcb8780564beecb9769043993e93ed3f002e5d04100b7544053b5f466dcafe6b0656990e81067465fe64209046af2e790ec10c02e5cc012b03b052e36f370014e95b559d5c95985f8ab8a9a5e990e812af2b12e42b2329641a04ac836e4ca0100b93220530dcb328044532641b0418f2f994e81368014d1394ac02e54ca013f6e7996c1011e54c14dd4a949959d4c52c21eea56812654a900ca96705deca9549072a7996c1eca654905280a891b91be1ee99681729541a061e550a81739542a076ebf9ac127f2b033af43210904a83997d0ec12a1014d54e94bd4813f82991c859a1ee50e814f5cb9e64b052b404fb4fd46952d53852026a1a54e94a068ced08d1f32e1d464133b4ed3ee3ec543b87c43b041849b89014a93f54d53dd4a54d13f93e93e14bd39825d50e012c2a5cc6014e92be4eb1ff36e12c3294ef47822fc65e64b04526926a18726f26d2a4109dc9d859c9d003f99141272db9fe6b049c08d405244f152f4f24f45234eb22bc65ec4b0499ae5f10ec12b82644e44e34e51f91c3232010f42a85dc8a8052a26626827d26b26e26c010ef2ea5d641eca9759048988d004f64fc5274e95254a15215264ec4ea2b24e322323e4be4bd4bf1f33e922a4a54acdb9fc6b04988987197f92c126213a277c97e43b0499c8b899499004eb4e64f00075310052f078f2d9502414b80db6538047bc04e44fe4e74e24f04f64f947923116c4b0467125111888b92e46d82acbed1f0cce152582c10b854380404e44e74eb4fb4b94ba4e14bf4f04f642d4ef22e1694ad0be1750bf1a74641224204ae1233371733fd07e2783be0dc843804634371842010fe842c61b0433d022d74a9261f192c14110e346c2612762e40f4489b8c35326f0613af3ad6950ab2fc50d8404bc4ba4714eb4f14e84f6092bc8b019d2c88bd1f04b46b81e02f004e54e34f54e74bb4b94f01b900ec9650403b2d9414ac2e000fecb4052ba61f10ec10feb988048a6e5bb12c1012dd2e93b92f92b12b52d12c938d3a5081388ec49ac4f1280fc05983a06d42c45a02c85e90dc3d4fcd2843d8ca81b81d01804fe61f18ec10600b22ba23726c0da73180436dd0e0170371902010dc6418047f8e006420104019084410b343c0e400a6545048f437254a0123d3cdf4dec80c1e4baa9ee10e8132e012892b12f92e138cfd52a529c7890e04ec2b04d04d8d8829c5bc4c51d473fb23f00ca94707290c42410dba438042cb2eb992c10b52fe12a1250b30b20b7)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x16c18838c3ad6b97856f03b16cd6e56e11fd4b0032e61c14620fc5f7378ecb9619053c8021d09010e34710fd37a0ea0ed018d58e18d969058d584aa0ecc2c03d04894d82a4067066c66366563a6665ec5a363462f63763513b0f507f0a10a20f71380665ee0a01bd4b74d4556742f81e16f16dc39c3983903943849f43e188d6e95d84b0400ea653042c95ec4b84c03a0f9918d5e54982ccd00b9722052c03e42cc1a54f83ed7905983e849c066d66966363763262d1380f227a0f55653d8a4eac4007321504eaceeb99084241019998f58fd8d19a99818b98a58c58bd5f44d43bc3c8c6263a85625e007907b07c0f11320605e807a1b74b134e3d05c2e01c96d96c43857f56d04983802f82fc2ec9dcef870c4f14e83dca843f152d48429802e590010ed0e20e50ea52e018ed9918c99a18f98f58e55ed8a18b19a98bd8b44cc3bc3b44c053bc0f029890e982e55802e82ed6f95d57ed2941dc1e41e9e5e60781b54af2cc34e542d81c16d16bc2fc2f89d519d4bd4b441a41280e20e387dca6a043a09f8eac394eaa5f290e813a8372019858e18bd9958ed8e95e18a84c03b03a84b4021cc9013b80ec6203a2073075076697881d06c52ac72092910b206c5b05ab0bb5ae1204a10ba0b80b91250bdecba649043b83d13e8e90484494c65502813a50ba931804e972a790ec1018a58ed8d58c98d188d7fd8918998d95c98fd4dd6d55b55b04a83901b81c01c439849d55bd06f1ac4a60087316040372e08100fdb84043f61c601202a418d69d6882c97b96943dc2c42bc2c32e7b1ac10ab5f30065403042d81ecf8c3e82c8fe01f43901f93c3b2a5da41a9c643a055d82ea4ca010fa329541a04ea4062763463062a5fb6235f96295f85f45fe1a10bc0641579c2855f94e90821f72d68142e42b42c5ef575ecb5409051d11c10bd4fd5815860ed50a81433018b18998c17ed8c57d17dd7d56b18958c97c05f56c56c91dd5a583b537f5745e23b73a05730a8743804bef6e7952c14c1d940fa8318056a87fe6b0565c3105072017f97c17c988589d8817d97bd7ac3d82c82c03cc5e1591369b71d643d507ce9d10fe181e453b037a50ec8ded55a0e594a81429651a060a59468106e0189d88d7f57b97d97c57f17b05d02bd6e81d13fd5c54b4fcd090ffd1955a51a406225fc5ed5eb5f05fb5ea5e517353f0f03a26b2e7adac100eb643042ac3b01d4c00cba85055bd5a81e958475b64fba65e64b055b14a0ffc38c2f8789180198192506982c1942a60b05cae5068187b942a04e80d84dc8d89299e017e57cd7897917a17856f57c85a94d839c02e50c810dcb43804ddc02e50d01ecb965904df8da32f99528144dfcda3f994864136afe6510904da8dd4ca594681cbe643a042a02a405e65e95bc5ef5b75b25b35f45e85be5ba5b85260be07a0780bb16052c0642200dcb8380402e60c810dcb8280402e608815653244e26802e591c10db9438043802fd2f41e88920a590681429641a04ca09e51641841894a4652f52ef54310904fd0332933e32532d32c241b41ed2bfa9bd52c1017917a16f96bd6cd6b53ed4b14ac1c04d55a55a95ad932652726d4e74a24adfea65090405e65af5e75e25bc5ad 0x1532a61b050ca986c14ba2aeb1952812b86b3edba60905acdad05d6a799528157c732961b045d76faa5e816290db732804cc772b996c1b7ca53a040764763b9c654a04372e8e011baa32b61b06a2d952811b200a83260436a106011b1a8dcb7a060add0681b7c654a04072f72872972b76073a76531cddcedd91d99ccdb819dd5c10a9bd8efd7d4036e60010a11354e84ea6ac1c18ced5bf4cc02f02e428aa1f71ac10b36ed3654e1da9ec6b041cf2994424107b0ba654806a6d952810a743e01c9c572472273e57a4296f06ef004725007643604009c915d407206fe72f7396b57350b66bb6bacb9760905adced0072e6b373972d7337377216fe7386fc72a5f20b9542e803f991010af6bb6f05620733fc07407554365d5201355c83650ca010fe432805b980150c4c1431510b04ff10fb186816e20fe654804b00c651104feb994c424163fb144241749653a048f6e5fb16c13a601c89a95c95bfdc81cadca9ca5bc1bb9ba5bcd7902ac70a20660670685353ef24dedb8c2806111dc1e9af12c92d99508424106b06c0075424041b8c80bec06ff6a26f97226fd7287277266fc6e66f06ed6eb0d7842a0407f06306406518de076ab0666e007d5ae329312944e81ece3d69505a6456c15fcda4be826b94af4b306d06906a01bc1ba5bd12a964ac5c06e66a06f77207246fb7267256e96eb6fa6e46ee6ef6e86f36be5bf0a600fec65041f018018767b1928106152e3e8534320431610b04dce61d84241d643109043fb592016a378baf2d90c241b9643090585a42ff432761b051e84bc1c32e504241b9ec64a06e5f192c15770feb978055dc03fad94100feb67055fc03b6d84156d52d941a043fb54a01d5ec64a0444760eb6548051df2d94424101ba9b91b95ad5acdae19a9885b8c5d419d6a41c0f6a100b6545051d88a51e98dda843f550e01a7db65a04e3c6b003f6150167445358fa836a14a0100fda8405856dda9fb6b044d436a50e012b901b85ae1af1b9db99b95ab1abd985aedaa9ae85b1e987dc6b043fb66201d97ec6b0599c36e6160157c063fecb9690516734691fc46d2a42e962a6740d75438043fb61e01d8ec65a0767b196814276d4d05f75fb196810d854380436550e01663530dbaec6b043fb5ce01b95c64b076bb2e28126d00d8732061ee54e810da85380549ea16d92c10ff1f901ab18b1a8d9dd9d5ac59c19eda98ff98d4833d3ff66244031950013ff008743604ffd0890dd94a814200d9743804ec8ebc06a26a767e6a462767a6ab6a16a067267667066bdb8ec6b058bc36e6120133633800edc6304032e9841b97ca6b049d2e729928132112c0b99743109061ee992810d8743804db90ad0e594a812a43f00ec654804fb8fc0fc405b266466663e6636a066a67467267f67b67516a0b00ae1260631240b10af1ec0a70f06205b84e66211670620755fd06406506c0ed5eb0f55e60f65bd4109178d8c42e1098d8d788dad2a54d8607a0fe6438044a432995201ea6510907a99482413fa3ee3ef019959b59bd6b58e59d99c19858fd8e85943fc3ac4ea64209042a02a82ac4805841bd7dc2a4799381c75e7c19839c3bd6c82857957803c16dca5bd5bc4a35305effe64219043c048c063767867766263e67366d63c66a66c1620fc0a60a80a90fe13f06d5f50a71e44be69b71d0640e50ed5b007f5e35be0ee5b5216ed6e92857e17e58a4d8c50ff5fa4f6182b82c03a0a9033b63eb3b23ba081c87018d99859a59ad6a59dd9c99b19d98ed8f599d8e85843ec78d7dd7e01f8762836200643250429029829c3f04f41ad7cc2952f1865a) (cond (Nat.blt j 7) 0x106d0ef06b2c2ea54a0173b21bec006191efc4a81838776060e8182a060a18c36fb262810ec983805aa13a02f5de9ae598d4ee50a812a82ae7f63d6e657299281c95f64b0463272e57282dac6a57192c16f4734edca60906e3290e81431a60b0400608dff95a96b4be96edd8d08dfd5dec51c02ea5cc10dba7380402a5cc8101da1ec54d5aa03849e80060a4a8b6ebf26c142647f42a01fddeb9a9c1851c76fb2568101ffc182c7fa060c4182306099fc9fddfd418210f706095bac6c998907ea06e5bd7e377a5fd42e3df90ff4db1ca04d05918f13d83d04c12884d53a50a419cccb9430906a50c424152876743100954300402550c8100b9545061f6e528100c954507fb2582416a0345ad07b216fdaec98a0616ea5281351b89d0db807a17f87ef06085fa9fb1fe818267fb0ec0637b812547763742376f112f8ff876e01a714195bf5cadcc58c53ac3a59b5efd68880cab0036e1c015353f816772716b16f3124612936ae67c6ac01f95fc9f8dfb5ffdfa1fa9fe018247f90ea7bd1234750616354217b676d875962b05af4693fb188241235cb94219059a00372e44157cec9f64b04906433978fac5ea98b186c13ed1211316f53395aa51095ec58a538c3844f96c8af8626b5e95f6720168545ae9f6e568143913f7a61680d9d1a91a999d654b186c11330c5ac58807e47fb764422671245a763b25681169160007d8900ba8720407bd7e07f77bb7b67ec5a37a92e50684fc1387600075320061ce50ac10a25620ed2b813f3036e54e01160953c62b044f35fb2568101ed5eddee82ddfc5f99ce9ea826685646f33e713b3e313e2ac3ef01ed1ed9fadf95dadc897ed2d42cdea59dc1e4487ba43a04f976eb992c13e04ed01ed9f89bfdda1ec0aede4f37360d87328046a0352e1362ad5ac113ac507718801ea9ebdec5f99ed02c9f81efdbf5d99ea5eb8ae5c4f04f10ea43c76d6697345f64b00ae7a41691bc53c46517987db95a056d4aa84d08dd6aaea7196c14e8dbae65b041cc2e950e01542a60b05506982c12a82a653852766c01ea1ea9efdf91f95ed9ec9ee42adcfdf8d7bd2a438c2b59f8595dd40399500143d6730a012007ffec610907fb19424100cb613041cc4d97e54b05d84025d0c8173d1f101df1e9ddf9eade85e8def5ef9ebde98291ec9ce1ee1ec57a1289db90dd9b5e46b46f1eb1ec0700e07c1801854b94ad1f9c942800190c5412f60a713034e1ef678300194c54100652170435381b052d5bb52ca8b653a04622606301df1df978ce907c4032994c100feca5043b29920101dcdcbd0a99468166c0dba42805bc1bb8077b77407877a7a677277f7a50b44d4541f2e5f196c1084914d14d86e8701de5ebc1d9db9e91dd5ea9dcdca9e8db842b90816e91d1d8106e43741a04fd4fe6f70726e712e3b172d00a9603053eea36e5e81a6521090436a10a0106c061587e12a8e88077477077f7aa7ab7a576d76e76907177e7255b546f73b42463a2d0e10f06e1d4fb4f84f952e5306f21bd72866626372d12e06b663253dd3f5086582c1521960b05cee54a8183b942a0578d69c186a2dd0e810db7418047c523906e100a943205afcb90076c7617637707a376676877d7777a20697656fd6b477677800ba613056b1199cc8021d0c816b54c6cdbf9594fe98c10b90c86c028c02d950010dcb54804032d944107c3ee3620087426045b5f0765428040150c8416e2621 (cond (Nat.blt j 8) 0x4192a063d418f3061c818776375f463873a060840063bc18fe063d018f20648c19290ff62700b964504032591c1009643205addcd818735f00018fa063c018ee063d018ed063fc192500c965705a943aa50e0126200eda9707b6bf26c100fc9650403f2514100fc95507f10c42415390a9631807f18c42414730a96538057913e7fb65964172966c0d9643807f15042416250018be062e818e40639418f0063d818fb060fb195086411f3c6541090401d5050106185cd1e84014c8441007521004a0765318054b11a318c84241254bc6cc2a1c8601061f6a1f596c10018ba063c418e6063b0183a4f872d008532605de216590e817784f800a9645054bb10c842410a963280548c0062ec18e0063ac03b2584100ec6430403a590c1232062903fc3f40062d418a8062b418ab062c018e7062dc18bd062fc18e2062f018627f9062ec6c01f07ac7a92cc18a01e66f86f25384e45ac1aa124061e41f59cc1830061e81f93b8395acc89053f423f23d061ac8ad9bd8c52fc8b88a4187023122a0e00f422d85ba64a052e48b8885795db53a14ca586c176e0d8532805cf07ec8cd1f0cc52d80062e018a4062c418be062a5fd418a2060f818a6062b018a7062dc481ee818757e87ee77d0c7543805ca403d95141dc7f65b041829061e59b12b0fec78c7cdbad69468c6fd4c49842c0183e77c6af3797f8636542961b05c9c19438485be7bb7fc72500ca943043b2a6201128730fea610905e8650a986c15617a636137b3a33762bd1662ba2ff061d8371cc6014a373c942a05762c4787602ba5fb0018a117f062e01877062cc18ad061f818ac060cc187c7f01b75293a6129060e81cd1f5ef5f8df061ac18216e357d061c6a6e50e8119ff0dfcb9453240e0061b177fd7f30a06802a5cc017f706306406532a541a05ce950a81627001879061f01877061c9fad9f8be9aadf85881ad04ac4b80061cc18ad0629c187b061e05e01871062c81876062a018a66dfa9fed2e5b8d2bc6d8ce1df4e5ff7297e212a72883c942a060ea50a81255b402ea1cc12f51d0e99f5bd5a84020c84010dc8318059f402a0848146d4600dba21806eb210a810018a9060901872061b5fc92c16e5a81af818643ae3ad0018a8061c41823061b1fc457fa7e40e166a6f10e272c318540a0552a5828100186606280187a061ac186e062941869061e418207bd7aa7b06b64a27ee0a34ac987e65b05abd5a459c68d3d46a1cadec9cb44ccc6fcb7c943a05b9d189ba5cae0c6815286776b46b76733a7436bac943a0427f37bd72672501498036ea1010dba3280402ea0cc132a831a040060f01869061c01861060f81876060e81864060fdfd8187b061bc1adfe42e0182d7723345f16e37b366a7351fc6ac07a17a0ba060d189cda43b1e81e98036e5c017e31633d0446dd9991dc1e0182d4663b517d1ad6a553f13d4eb6e14984d1c945dc85ea0365cca017ba2d8a802ea50c110bf949d1ad1821ea50a8146b66c4e2a7b942a052f10a80061a4cf49dd9b0361cc6015b663f87dba5a04b82e97192c10609dca9506810dba728040060f4182e061bc1864061a81833060d418387ea060c9e8418650618c2b1d98182177477a7dfb4ca1795add0ec18286b63aa5fb7b806088cf4381ca47c1a801b98f84e041461ac1c5b82b9e9c824c77d0fe67a5341326f60b056e7ac0ccbc9c4ca83bc3e96c520f826e72527076542eb7ca43a040134060b1fa01836060c41833061a01862061b418610618ddfd9f91a82a9ffded81ad9e14c84c10e418266b43a85f906080cec2f9d91dc9de1c9c7b81b1d7eb63c3265e313600fed6407597992c1987d65b0469c03b724411680a87a10ec94380650b186c111bb9bc18cc519ab53b5fa40261d1c14f24f44b743e2ec0624334391a84351ac 0x419f80678c19e1067c819e02e30ef5f70658cfb99c0187c066bc19b0065983fdfa41ad4a8dd46f1e99d9c307e33f0669818ef3601f66260f162cb94310904c881816cc18735b40ae33312c0019f3067c419fb0678419e4065d8b8419eb067d819bf067c019be0ed5f506584a069363666066b419647e75281ba24197f3713730667c1872219b002e584c10755a000641010402d8c50152f7b200b9637043b03af2e4c42412fc832931b0500019f4066e019ba066f419e4067a819ec065bcae819b7067a419ef06236a065e3727b1ac10e55ed064e402ea580133a63d756061a41d4c82010668c193a7bd4fe1b03692b4832961b057c9db108cbd8bcb963090449090d8c420a806d0bd115b43802fc0067a419e3066d019b207b0b70638018350019b1066cc19ec067a019e22b4066b019ed066d82fd79c19333be660061b0ac02ac2b0186e065fc18750fd061d818740019e285dc43a0617718e81fedc409058cb102c10019e606788ab819a60679c19b02ad066f019ad066ac19620c4060f82e41979064c1ecd784192d3b863a0619852aa0a50a6061a03983ec3907061c03888060fc2c82e01942d82d402ad0669419e6066bcab019a7066ec19e1066b019aa06584032e51c1cb4310904183b0b65be064a8ed58dc18630da9658041975006430305c0f25f90e10bfedbfc4b042f3b7f2628196db43a042a82c2a36596810ad0ac0019bc0669819bd064e019a1066e019b2065f02bd6dddd8180b06585db4192307b07c060f85597618b9d1018f6bb196810a7a8db95a058801831604140065f819b5066bc19790ac5b476a00653210524d462a21d009621704025084c10019b5065fc19b6066901977065f0197a066ac19b10a8065a16c1dbddd82e018fc074075060de614c42415e45b45be0629cae0196e2ff1e2c95310904182814707e5fa0a007f0019b227a065c819b3065f09dc9e419a3066a419ab064b819a1065d01979066a019ae065dc2956b418f93a4626060c8196576c773071072060d17f1b2c182a30d3989120740750770780795fe2818a52b6065b1fe9f916acbf43cd6c06c8780182953a962a04780307c5f807d07eedaf65b0445c18250019740669419ab064ad6917d568c182400b960307f2e58241fedb609041f6176d92810ed8538040066a41973066a89c09b819a5065e8196e065fc19690668120763218072e58ca410a9630804018c40417fd1419c7941e16802a018ec0640650609d6bc1e93ac85b51a6fedc649041c214e50ac1a8dc65a057a00065a0196b063f4197d065981977074064d0193557c0a473b060f0c8c7843061d16ac1928116c4192b1469b2e54ca410019660659018f50ba00197a065bc1963065d0193e0715790a17385a85a90734d6b96bc5fc2a54c6015b253a942a0654f10ac10da5318076bb25681009801938065e41962064fc18f4065d0196f065ac1967064f4196e064f019690b006b064ac18e2765573062fcda97b1fe0192c07b7325e2003210705400e96470403b191c1063afa50c42416ae0619d6b15f96801a7f2e59241063ebb72592410730a8532640b056849e018ef62e62a5b9060cf2d8c42414e35b10a95328060ca506c13645ba7f84e507ffec410907fb2592411a41715a95af952c41b0422ae063d45cc59548ca8d49000639bfb6d92410d4616b9a85db63a05a0130da8328053ba8c43b040065908b0192406594192e064cc192b064a41935064ec1960064f418e0064e803b2d84107b594f818aa3355b77e3063d9bf5c9089c02a5d9410a9754805f8d6ac1e81ecab018347a926107c7e9edbf64b056c803fb7141fedc9690403fb6d41fedb96907fb6e1a41fedba9905f914f54cc5ebfad8424136d1675765a57b2432b61b072e7d92c107413d16a372568157d0eda87807b7f2ea81014a02a14ca0152685db43a07b7f2e2810ed8528040063e41924)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4187976f069bdd800361cd010d83218040241ab0069e0dbfb6a59241fec640905fa885d902810d87218040101aaa00a97610400819bb061c0006a9c1a7106aa01a7c0688c1aa3069e81a6c36e069f41a671666f117a1676a2064a439819ee061846a81848c6ea508641541862602e9bc9ac01a2d6b673f12a19fd018fecb421090449848db8da95badb9002ea15c10eba53b42b045bc19f012a4f6bf2d6815ff6e2001a77069f419fd6c183d6ad17467c067a038018860c4e7fb6a524106c16c001a72069c0d9c1a3f06a801a69069d019fb069ec1a66069901a63069d45c99e86899060edaa5abc506799ba4e6eb0be442f44a85b43b046f11c1bc818fe5c1928060e048819f542013306894036e60815e33bb0733e02a50763e17b47b71316b61336ba001a63067e01a61364068f01a60069e01a7c069981a7d069c84ec4f018fe6e659416f6770678d1b9bc018fc541926064945fc18386a66ac00532150418350ff068881a2e068bc5a823b320306895ad0a800069ac1a715018365e00f72c0068f81a600698c1a6a069d41a70068ec19f569b8d32019f03fb060d56fda945b01a2c068b7b710c241fec43090403719141db6ec4b0463ab067fc0067c01a65068f41a70069a81a75068ec1a3916766f066ece060c19f8c5d90281061adaf7b6ea5241067a4fd049c2c49b36a7b12c15a27ab0019a3069941a66338068c01a34069b01a70068e81a71068dc1a35067b04bc4c018f26ba28816366b066dd189b9018f02418fa063e42bea772d2810ad00da9450402a6118100da84104316c0aded8fc4b044ec4f40068bccc81a2a068b81a6a068d01a6b067981a3d069801a66101826067c5c8c4a44a818ec6b4ba94109044f199019b043b6bd063a42063cc18f26ac0f31f307d6a15e817f13a07f13b001a3e069902060919c84ed98ccb05f5aa5a805f800699ccbc1a27069a01a31068e01a36068b81a2c0698c1a3d068ac19e332e068f84e998819ae4396bb0639c19fa06084182816a7f8126127063a41b0580032d95c113a00c654305fc9ca0f00cb5470419fe00753120439c2841936060ed566f13836a404ec3ec4bcc062ec3d85d043c2a1482011594b102c107a001a3c068d8ca01a20069841a2a068bc4cd8ec19a74326b40638058dfc4c92d9710ec17c5d018e9001a2f066e81a250688c4b42a148601fc65219044e4212e12c07307d13c001a2e068dc1a3c068881a20edfb98a041f2e5bf12c156a139001a38068881a39067e019b4068a419fd067fc1a2f068d01a2e0689c4ad8cc197f7419eb7f27f9131edc9549044ac412f1237e4067c4192a6630ef12c23813a6fa0f60f7062e72d94ca410b4a8db65a059ec0067f819f9067ec19b00689c1a292fb068a819f3068c049d97e1067b81927066ec19b2066c50a98bdfb84ddbdc2e019e7067a05062b194f10ac107b0b4fec4209042e48dd5976bae5681066ec02f8067c01a30067e819ac068941a27068c81a31067dc19f50689819f4068b01a2312362b7ea13355bcc2d1ef419ea0648c19e836d36e18dcc19b7066b819ad4261253370ef0f0062c802614dc1123065d9085a8c18af0678819e37e00e21602179c361486015e73cd983886561a7d965a076bae6281066d80067d41a270669c1a21067c819f0066c819be065d589a1f659681262d96ec4b05989d8c02f0067a01a29067c819ed067bc19a4067ec19fd0689019fe068983ed88c026194c100d865405ecc19e0063e419ad0669019a33fcfec654905efc4a1ba02a4196c3f767906295ed8190ba419b800ed865043062b84adda359790ec100197e067dc19f10679819fe067d419f8067a419e7066a419a0065fcfe18bb2d948641652c41b0763ad96810b3532531d8eb95a07adbf12c16360fd00b9019bc0679819fd067b419f3 0x41b750087530042a614e01526146eda9609056a1aec1b687ab06da4006ba01bb712e12f47d06ed81b7f06de81a7053723700a985204700da98407b6a1da41da8e65b076a3b1ac1eda9659044896852b41b6c06d8419a7066b41b6b011cd1d41ae106e8c1baa12806ddc1b7806dd41b7306db81b2a06e901bae0689818fc227069a54c08c01a93b03a4036e5841edb63290402d90c015b11270667b5009764005ed89fc3f43b46884e0025d51013aa0f20638dc9803fb1141226fe42109076db90ac1099f0fe03b0689394046c06c841b6e06d941b7b06db01b6f06e841ab80ff06de81b6a06e98ae402a590417b0068fd49818138839c3b402995041062b418ac06bb402e594c1063c1ec7290842412763a27ab12f06ca019f900db97204036a5d816b524187f7ec0dcba5805ccd7b03f29ed94e81065a5eb436a1c601223879321a05ebc036a5581a93b62b06576a4e81010f81b6006da81af306de01b3c06db0a060c1ddc49419ef068c93e7b6e95241edba649047063a4183d7a5653a42b05cb02e94c601634a53c42b057e4dbdb8d2d7fb299241d8eca5a04006dc01aeb06d941b3400db97405ce018ac37b00973230418e073ba42a041ab12fab93c42b07b6e9024162b3a25d94a902c1b95c42b04c6548281010ac1b6206d901a7906d9c1b2506cbc1ae206d981b2d06cac1b3106cc01b3c00da9800528c79c6f86fc02618cc100864300436a10e01067f53901aff0da87380418b514019081410ee319640a04187e061f42941abf47e305ec6f54b055d41aa262d13a3b0001b2206c841afc06cf81b3f06ccc1b3406ae41b3906bf46fc1afa062c418ab067e12fc5999dfb6d9024143d7ae06c0b043a33c061cae7190e8140ba44245065981ae1421650b047061e4025cc481001aff06bf41b2206cb81b3406ad01af843606bad0c44d01aa2627068f8ea81876061dd7f138528c1a30370069901ab7064a1c88ec418ba001b3806c881af706cb81afc06acc1b371b906bd018ab0629818a7141962dc6521904c6594281062a036e4c601061c81ab400fe01b3406bf81af806ca41b3306cbcfec1af306abc1b2806284ee9e1b506bc018a71ac1ad06f067b92d4f9d59c1ab306ac81ab6061c4eb1d061c818b54bc6fd00b7312076f990e81dbec97a0419a00db321807b27d52c1b3c942a0403f106ca01af606bdc1af106c88fd01aa806cb019e74ae42a1ae1a51a6068061e801d8c40106b9dec1af0db01886d97ea6b0765f98ec120908ef5253d06ab01aa9001aef06bb41af206aec19265f7d97e65b0403eb06bc4fb81af006bac1aa206c881af706b981afc7ab06b886a05fc6801881874067852a11ee5d0842410669420699c1aa42fe5393263b933000fa41afa3eb06c801aeb06ba41aee3ec06be41aa007e3f03764791a617d17e060061c819bf4a600975300418290659419e006587a98c424100a643004a06ad018ff57e069ac1ab50689f69f996c15bab7ca65a0418eb0da743804187500ca643055aee9f192c156b0ba6438040250c1812e6cba9309041a362652e3001ae306ae01aed069d01c81a2b37f97c654a04ebbd50842410ec97380558c03fb254137fe97f54b058d41a30068c803aa5cc1066b019b752c001aec06bb41acee41ab106aec1abc06ad81ae706bc41a24069b76dfb1ac1069d50bc3b190e013af3bb464c64210905ced90a81060b1addfcc36a5ce0106aa1dc519ea5ed92c1edb650905faa5ed95281432ca65409065ee9968100eb4eac1ae106b881ae706ac01aaf06aac1ab506ac41ae606a98eb81abc16813f160009643004193d060cc19a046700db7650418ab00dcb6105ecd3ddfe522e41612c606a80183706089fa4032e5d410c1a7e0705e458da5087150842414367e4001ae0069fdaa86b73c42b04ff82b9fd803a506a9c1aa506a8c1aa906ad01aba06afc1abe069f81aad064d82a4032d94c1060adb9df9c1adf981a216b80b90d9653805e90fec2d018300d97318058e0182eb65c42b0403a006a801aa306abc1a7e069e01a7906ad41aac13b7a9064c41827065d10ecfe802d951015bb00db654041a6a068861f6d96813f911b81b999b9bd763b2d6810b76f50a4fc421090579c2e1798006abc1aa6069cc1aa206ad1e8f2d908641) (cond (Nat.blt j 12) 0x41ca5071b81c70071cc1c69072a81c78071f888c1bbc070941cab071fc1ca00054215041c3b06fc818a307100a9605053ec9077329066f00259504106ea5da59c80255018100954040402590101069ed0c41be873600a940105e901a6e1ed6f0167061ea5ed90e810668419a852d763762067906ea90c8424163a7207f8001ca0564071a01c7b071c81c741f906ec81bfb072841c76071981c64071a81c69071d41c6306f06ce9884c8418f8070070ec8b41924701826062a46ec18f140d223064e1acd6f419b006231ce59068106f814b13c92d0369cca0100a650106e9cc4241060c01873065ed49c68729904241634edca50906e7295281a543109041bbb06f852bdce01be99504241739541a04053c071a81c3e070e01c3b070e41c3f5e9560065e8ff5398197706e8cdf4197d06ee0053a538071cc1c6f53b070f41c3c070f81c37070e81c3806fbc7b441760647fa2311418c1b2e5f52f506fcc1bf206cc01bf806fd81bb55714b36b106e89ac0a06af1bb97e19f9badcb41863067aa9ee55281732a61b041c2443b06cac1bae06ec0053706e8d4d41c66071c01c6c070e81c39070ec1c34070dc1c3506fb07a81c7153807194185fdc18e22f2346b018e9063c01ba6063d4193622e0053103047f5f06ca97c769cc424100a74300511803b6e54106fb01beb068cc1bf106fbc1a3206eb868fb6d842415691bf4ac4ab06fbdaa419a106de9aa0c9d9468106acc1b3a675d97e64b05c8c3ac3067801ba806ff01ba606fec18be7ab63b67a4f44fc014b41c64070ed4c01c3e070c81c2c070bc1c2d070ccc2ea6451a4601b235ea1ec67c5a62d4d16f43a8036a5cc10c1ba9065b42a5cca014b8065a41b7536f065bc1baa001c66070e14a81c2a071846fc1c3b06c8179cb9d6b963109046819e07a168877eb062d801cc40c1062f1396a210a042b41bed0feda28068b65c681cb97109052d01965068e13b40070a01c23070a41c3e070d018e306fe95f54f11fc4dd3c80070994881c22070e46d01c280709c1c2c070f81c301b706ee41b70070c81c3300da76504d7e3062b818e1064881bf8062d4c2be065c4197706e801ba672b06fc1cfb6995024157100edb6507b59502413f15772018f243e065a916fa067e860096506052b13901938cba950905a941a23068c1394c85d42c1064f32e5d4241001bfd06fe41c2a070d040c7881aef5b62b606ed4c86582c106dd59f5b98ef03e55c869c006eb81c2e070c81bf706ec81bb106ecc1b7467c670001c324f606fe81bfc06fd81c27070b41c33070a01bfb06fc41c2606bb16ccacc197f07406ef1706eed82818aa0076312041bec1be062d5edc18f60628854ef4eada876090419ee068e818a2421760b041a3ba87c64b056068bc18d4993a418a206b63c013d01c2d06fcc1bf106fd81c28070841ba806fb0197a5fe0689c1bbe068b81bbf52506f80306eac1bb152a1a0068a9b98e9419a3067859ed8efb6e502414a74a4001bfd0708018e742f06ceb2e550241013bc1ba4070906881bfb06ffc1be806ff81c2906b06ed01bb206ed83fb6a601069fc1ae25a92a9007321004b00a98710419fd0a97218041be1060b8be41baba96dc4b0509069fb710864142f560b97c42b0419f41640db9718069f6e4e810a30b52af0a5719320a042a1c4201001be14e306ff81bf306ef01be706f805d81b7806cbc9f9f06e9c1ba806eace00edca5040372a081063e81a72065a01ab557ca87db5b052e019e5a87c65b050edb5329055c04b819e2ec6fb5b07b1bf96c1a87b53b042ec1963fb5410907f950424132a5ad52c1302a60c60130187e067c8006ed01bb606ee52d81be406fc41baf06f981b6b061981865007531604193c0b87518042a1d4e01087542804021d4d01069ed2a5292a1f6dac1e54210904021cc481db6e54b0419ef061b6a2d90e81b7c643a0419e67ae83b742a076df952c1001af406f882a6146017e8008751204006e941b7e06ea01bbf260284060d41834068f834f644021d48817e5001aef06ef84d81bbd28b12f066d01b79004d01ba54a206bb81bbd1354a306ef01ba206e8002a195c100a9653041832 (cond (Nat.blt j 13) 0x1001d662a0001d650649c007590fec00758c1a61001d6212f001d610758c19b3001d60075891ec0074fc1d6106ad00074f81d600e7001d3d074fced80074f01d3e062e00074ec1d3d069c00074e81d3c37b001d39074ec1bbc001d38074e81d2d001d37074e4193f001d36074e1ea00074d41d37072cc0074d01d36069e00074cc1d350f8001d32074d01d20001d3bcb62109040074a8adc0074a4b940074a3d9084241001d26279001d25a6421090400748d8f000749cfb00074981aaf001d33075801d27074941d2b074a81d362e467e0e206fedb88f881a7e2a622867f22d22622377707290182f33c5b2001d28074c989c1d2a074981d24074ec1d35075801d2e074d0ae41c72072ec1d23074d81d615b3067f04bcf8456663f20e16f4069d0025d0d010c1ca20e80699c1a790e7069a01a61073ec1a6506cd93b1bed6cc1aa13f906a801845e9eb01936068f97a8991906942c10e40e56f7001d32074e01d23074841d26074f41d2b074801d31072e0ad81c6f5b03be082f81937073bc4941ca60c1c3f0b90b406cd01ca1060f839c1b287fd7aa5e8064d01a3c001d3743076f432001d23621074b41d24073f81d21073fc1d30074d81d3b073b41cee072901935067cc4a82f1bbc2885b4ef01a6f00cb94505980ddd257153e567065d99f139c1ce300965320402594881073d05f019610659c206f8518d1b019782ad065bc1973017f41cfb073f4ac01c69074b01d32072c81cf8065941877126532941b042dc5a05d41bf06b706ef8197866d2c19a2068d4396ba43a04196c0782be001d24074bc1d29073e01cfa07198ab41caf5a7068cd6fc1962061d0187952c2d4a58c681142470331676001cad073da16e90e8185ba63a0479818a9001cf30748ceabfb18c24156d00c6417054c81962534065b818e47e8065c5ecc0073f01d202a5073c1491de4372ea6012ad111a00258c1015313283a552f66d569001cf1074901cf2073f81cfd073fc1cea073bc1ced2a2074a41d2a072ec1c720648c3c55f02a83e0ea81a3d06f8daa99cc481aa96b43b0418ffa97b43b040258c1817733cab8abd0950e8ac030da9728045bc4881caf0738578c1afc017a81cf9073a01ce3073c81ce727d074903cc295ae01ac1badcb9521904e907340254c0812a56d90e810fa9528049bb2d904241a96fc4b041a3f068e81a60001cfd073c81cf827637ecb9510904c072e01926a96ec4b0490ea951806a56d0ec1001cbe073841ced072f01cf8271072ec1caa0718439cde5fb41930067f81a4014c40410c7141cb3a964109040072f81cbf073d41ce3068e485d50281068e892b542206afc0073a01cee072dc1cf3063b4388dd03072bc19ba063f1ea0192221ca54c681068d00073b01ce6072d41cb7072e81cbf0728c1c3a063ac3801c9a941ae86ad06af01a33622067001ce2072d01cb6070881c6b073941cb32818300e763a27362d066a02fc1baa671371067bc02ea548157a1f44019f520192714e88031904c1099494001ced7ad14197c7a2879532a040073801bfd072ec1cae36c1f0143882e8600eca4504842e068b9e981c1077f0ba6538040072c01cbd072f81ca9072b81cac0718c1bfa072e01cabb95ca4b0418270b6368067ec1ba166826f2703e63fb4f657b12c126a57b12c106dee56e90e8106ea1e803654ca01ea6fc4b041a1ddc80ea6538040072d41ca1070eded65ee90e81268dbaec4b040072941ca70ac33e067c41a213f10688e99710ec1016841cbb071f82a9c66f0075326041b7463b06d8f299486410d9652804d067e8e067e6997106c12ae36a001ca6072d41be8071d41c7c071e81cac071e41cab072d81ca077263006db019bc060b4037291410b3dc4310907b710424116b063aee57106c10095204040254c10100951040459994e902c1651a40b061e594a81067c9ca594681067bc19ed001c72 0x4007e9c1b3c001fa5078a8007e941f22001fa4078d0007e8c1fa507bdc007e881fa4077a4007df128c007de9509902c1001f7e06fa4007df41f7f077a8007df01f7e062dc007dd9085842c1001f300618c007ed61fb29a81001fb3065ac007e98192c001fa5338001fa406188007eb81f3f001fa2b9ca63a04007e82e7194e81001f7e068a0007df51b4007e889cc007e981c6d001fa507d84007e901ea6001f78b9ca32a04007ddae718ca81001f7f2f4001f7e072e8007df41a3f001f7c06edc007decac0007dea1e50ca81001f3e439641a04007dd81af8001f3e07a8c04ed96a530a04007cd90cc007cd4192f001f70879630a04007dba1e584281001f3007cd81bf0001f2f07ccd3e0007cb81f3307c94007cc89d8007cf98a4007b898a8007ce819b3001f37069d8007cd81bfc001f354e6001f347ff001e73078940079c803aa6101001e700eda988040079b8ea40079b59fc0079b01df0001e6b0eba988040079a41c36001f2b474001f2b062b4007c897c4007c851c0007ca3fb729a41001eabfedba6904007bf98a8007ca01ea85f1001f27073c804a4feda9690404a200da96304007bdc19e3011fc1ea107988007bf41ea05ea001efe079fffb6dda41001f21079f41ea1001f2007bdbf2e5da41001efefca976904007bf01bfd001ef037e001ef000cb95504007bac1838001eeefedc659040079c7fb6d9641001ee2437001e6eedba65904007b857a4007b80032594c1001ee9079a41e73001ee800b965704007b98da40463cba965904046132f001ebd00edc4304007aeffb729241001eb81aa001eb4060e4007add4f40078ed5dc007ab4032d91c1001eab00cb643040078d8d98007aa95b8007aa419fe001eb3078cc1e3e001eb207ab1590007ac418e8001eb05a9001eaf06afc042cfca964904042a06bf404295e3010a002a590c1001e28fedb54904007898cd40079fff2e55241001e71064c40079c01c70001e7c078f40079cff2d95241001e7e079e01a7d001e7d4ac01d9c025d4d0101d94ad40765066d007647f101d8c2a5d0e0101d844f007607f7001e617b9001e60075f00078fc1e29001e3e0658c0078f41dbd001e3d076d800799818a2001e65068c00077affb6d8a41001e6900b9623040078d4a840078d01cea001e3fcb9732904072c007632604072c1ad001e2f06eac072b06cbc0078ac1b77001e2b071f80076f3fb6d8641001e3a466001e34edc6419040078dc1e3106998007891590072026c01bfcfd80077f81aae001e2ccb97219040078c01e2acb96219040078a04c40077c41e28230001df0078998c40077bc1aa5001dee0074213040077b3f1908641001dea069e80077a41964001de8f654219040077f32e4c864101bac1c7c001dfafedca09040077e3fb718241001d7b474001df55e3001d796a9001ded00c9603040077d81d76075e40077d41def46d001df446b00dc7f2a5824100dbc19ed001d70fedb509040077a45e80077b41de706adc00779d0a40077981967001d6a2a5001de406eb00077a01de2067d800778478c0076e418ec001db406db80076fb2e54c241001da8076f4dbc00769c0150c041001d3ffedb209040076f41db7066fc0075fc1daf06abc0075fbe9908241001d7cf654209040074dffb6c4241001d3516f001db4076b81a2a001da66e9001d7a46a001d79076b04900075e3b2904241001d76076a1ae40075d41ca1001d74fc64109040075c81d7d0b1001d71fa64109040075bc1826001d6e131001d6d3230b5001d6c0064105040075a819f7001d694ae001d6812f001d6706ca800759c1d783ae))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1011a4dec9d0a0a9078947d49d52dc1fa2069a5da4c8c1aaf2fc16407afc18752c282c07acc1e7187ec65a04688be819e4160bac643a041ee31cbb01e828d2cc1a77078f01b7906e9802e8c9810c6bc1ba0062c0ba254e982c10002ea49411bd00a9320041864012bce841b724ad00dc89b11812b9d809f41f7906981ae81b8dfc184e80f07ad8186c0e87318042822064c818f50a1a01b8943e7f24ab0bd06dc036a4ca011351c5e2ea710ec11a606a06df045f4654a40b044a3fb29024101ce89dd2a10e4de4de92981b6b131077f01dfd3fd2751282ea0b43d0b04dd04402ee0b8077f09d0036a26407a88f8cbb4036926343718186307dc01a376b1065601ead064a82860066152941a6a069c81dbc079887e0cf8cc41df806ddc41a0a95b64b072ea552413bc32616f3e33e2337001f6d068d1ab8188d989810d030618018ea541db932e06dd02948c50a41eaa0649c283d06387da95a041ff622d06a067bdccc1816dc1b723eb0b13e1335426065c8b8c484007dac1a326ac0604c1db77323762ff22c069067b81888bd2810c81a6526c2784f012d12c28b949d82881b660f817b33a7c507ce81f39073cc21331376b16a62fb067cc1e1abce841c68001d3f077c818e287ba63a041d8b84cd43b42b5ca58c681001f67068b9aa1c185ddb72e12907e3362e122b1283c1db336d36e228065067a9f36023a47c26b077c1f85c86582c1073b02a81c76131077d188418be06db1a84af8fc4c86902c13fe0fa219530a0429436e4860112701ca4490af0db4798cc11dd0a41a3c26326f0a91f81630c207cc5ecc1ce87b612d01ca0db0794cbc48c7dc58aa1ed0ec10a72ba2241210ed06fe51d49ac1b3b3391231b6201dac07d801a271c29832f0632c41b05ce84a81ce17b30a43b4010949ad38dc94da4bc81f2c1201f11e232c162067846f81b01b4efe1f710e810db65280458cf8019e40ea8528059fd88c1c380108499d2fdc84d94bb81f280fc2b41fe0fb0e746f26506cd4ccc3f48b46f8ca04f819bd2ba32606e6773bb1653e96763be066dc19e267e622070dc03321fd72036433f22606c9c7e07fc6f4c9c4f419bc46e420068cc8e88f41f39068801f0ff802e5d5c106d7cae0c91ec8bc0c9d9e47e41f273bf26c1683780c3e83e43ec1b01b333b90da952804eece94032f2291fa46b3fd068c01e73060a41a384d9c81dbe0a0999cc1dbd30de0007fdbb6ff2ac1001ff4edbfe6b04007fcbb6ff1ac1001ff0edbfa6b04007fb819bb00286d07fb41ff6017a8193000286807fac19e600286907fa95fc00a1b419ac00286807fa01f2900286ba97dc6b0400a1ac192800286a0a1a419a50028670a0f419e200283ccb9f65b04007f80187e001fbf06bf4007ef81f6e016eea5b6d6c1002835062c4007ee99fc007ee5bf800a0c9c98007edfb6fd52c1001fb537d001fb45e4016c4cf8007ec81e2600282cdc9e54b04007ebc1a26016b10c000a09ee5f292c100282b0a0941c3e002824369001ffcb65ca4b0400a086e57252c1001fff064c8007ff81973001ffd074a800a0881ffc074c0007ff372b90ec1001ff906be4007ff81ff8070e8007fdc1c3a001fef5e2015e4be40578a96db2b04007fad58c007faad8f10ac1015cea5b6c6c1001fedb92c61b04007f92d97106c1001ff406ef0007fce1ca506c1001fec07f9ae5b282c1001fea07f92e5b102c10159aa5ad42c101592a5ac82c10158aa5ac42c1001faa06798007eaa4c6982c1001fa72a7 0x11840096316047dc41ff43b00a64100418a8074e81aae066a801681e43f013100b2263fc2f62337ea5384ea06bf41c4907aac1b251e52bb2af32407fc8b9c7ad706fec622f2634b1070a436e1c2010072102048941aa40a91bd42537b7f61ed73c0d87108041aa81373ef1ad0a0801ae72ad32d5a542b3b407fb81da81bf1eb1f11f7150d656e98e81062881da106aa10dc07e55334e506be01b201e02b613507ff81ae55f33b0ecafc4b046dcfa18ca906c11601e70028cf0c1bf31b77e24263af1ff069f8fd0bb44881e671fe0694e216f08dd44c8acc6a0fa8a9d1c02c9cd818ee01f84e081bf21b93f32ec0a212107998bb53846f01ea1063b4c8c1ee90019d380fc8bac2844801e7c26c2ea2ec52e06bcdf80bf41ff906b80aa03cc3b86ec1a3c07cd828a306bec1f2a07a847e828f424edc1ea043b972a042e5c82011403a990c1070b4f802226079f0a881bbe06ff07f01bb7008d90d418ec00a972204006fa5ca990281079e018e923300fa8b901e49912e1ee0a806cc1f2e07c887c9f52606bac1af3079e4287b0c87318041ff006adc3941a330ea10b883dc1e732e02b46a91af07106fa41c81d01b2006fc41aff1fd1fc066841bb1fea6409041bad06f941be0337079d51905c12acee1cae4c68106cf8b903c95c01cfd012d0f98afc1d43d01e70694881ae72ec6cb2ff2602bd2be2e007fb41ab47b430866e0c9f039c3886bc7881be43a8068c01f2a063801aef6a63a263807bf81e750a0a83f47b83c43c028e8073f01ea956f1722e300ba722041b330638818e1063808b4cd4286f16c012c8be15c14801ae52ec641fba2ea24bf4a2cec4de41fa97b232b2b05a60733e42ba2bc2be3ef1ee075cc51fd06b069d83b194e0107ae41e7a6c3fb5ca01069c428b81ab00d8722041a715723620ff2a006995ef4edc186b6b01e9075e09d0ff404fc009321505406e2393bf2b94ad06b801fe606ab41a29092986a46f01af71bb07c8c287007ca4ea19fc1ef706fb019601e7013e8024c84c107f901aab4ab06af8b8d2076210804bd40258c9c1329631a04e9c196613006891ea0fb0dd4bb9598b881fb036f07dfc7901d693212a657c3e5329630a04ee4acca90183c7b137537006edcce89b83dc9dc9b41d3b00a9541064ca906c1101ae013287db92a045f81ef8069941bb816aa7db92a0480a2ac19273f4566064a49c81a39072e46f5a9004f006ec89cc3c86f89fc1b2c06322e3b42ae4a2076c0507bb06f09c47ae1eea4e8106eec9989d818ad00a95370402a54d414325ab065a0e845b51c8cbc04ec47e06ac4ae0507e98ec0aa09eddf81ef40da8728045dd5801bb10a2940254c801063fcba403203bb011e8eb0a95b0ba078d93a022f34e668bfc03ab2a56911b00927792b64e7060b03d88941fb2069e5066b141d38285f46cc182607b8c07782b54e6060ac3d51e01aab0e87328043a1c860117117a329074d401be4e3078e0ac06b1dd4ac818280f206ee41fae069d419f11d99c1bba074d02c05e45d02e94ca010b872180599c1bad0c192906a0f1069694e99028106ec48dc02ac06ed82901ba706a841b7b06ec08d803a227a4428a41cea52f88078cddc0ab4182306ed09f01fa9069c07a81927508fc287c7a04c287866007f061f7b1bd0ec1661ba5c43b054e590281074b08694c281bac632a04186000276a2a74b8078b11a8df09d4b0aa078987d89d81fa3069a88c48b57e858859419e6281b7c07b80282d07d07ad01b281a406e9041c5) (cond (Nat.blt j 17) 0x49c86e928803c180194207cd91bd0f48881ea410293a46732207b91cfd28471b90639407c190332132542836136033e0096544048e0cd1184ea1cf4884507a8818e30a4e0031f1d2941f7e46d37f47f3b84b7063f51808805081f334260caa0006147e46346107b805ec006033d33173a16f065f43b61ca017b37b42e20087834693b4063e4db1590c881b2136a1e14371f93bc46032a47143907cbcad53f4cf06f05d0ac45c8ae018bacba953904070642337a46947d1e607cb50f822f743507aed5888bcfec015b422468321115845d7f19442410160d94204663b307bb89f88a4fe0fc54fcfa90c836d9520101407bb4936c08780dd51e004d607bb08241f720c1cb53ae27d4683fcfc65409041ce716f00b45407ba864e02bc2af00cb745051ac7811a01ac697b67f1ac197db43a043b65ca0100f08ba042bf2e3174062aca8801402e5d1c117e22f36947000c1752ab2a32a600ba97204584af4018cf40189dc014b80010bd8018ac8014ac8010aa000c9b40089ac00a1ac183206cc8dbd6814c8de81b653a206033f079a11891851801eeb1ab22d0629d006db41e6207bccf2b016516007bb81aae67397c643a041e6533f18025cc9c106d841eba33f17a5eb82b731a041bf6a8b732a049a03a2eb25ca810ea0a3a41eec063bc1c3c06cec1c40060b14b0dd0df1a079895e8ce50f069489ca078f0286506cb10e8913a66d07980ce81ee006aa0aa81ee843b17813f2a02be36907b941b3f06d9c1eed008731404021d040126806b983a590e0100ed967041f7e009643404187c3bd4230f907b9d3f1099094fec1e3c3efed65109041baf3ec6a46aa070d41a37068bc1ce62a03a80a3886fc1fac068c41ba626c1f1335cad654a041d6d064dc01d5c8182436148cc41ebd52406cdd0d05f47fc1b3f07b941f7a328731a0418780a0f01b234674621f417f07aa019f607b8c292c060f0fd16f48f4326cba9c54b04ae01abb4f71310c006085484f32e43117a1fc064b50c91947c55bccf81eba06cd01b3c07b88446017d07a981ee10da947c8283a06c84ab84b8ae7fb1946414f500fd06ec7b4eb0056c7fe33b30cac1eb74fe06cc50b85dc7e41b3907afc192a07dd018a1061ccd98db81e3423c06ae8ed0fe8283706bf8edd08d0890cb146c1432ca1b0403190c8172407ac003f19141069b44c04a04b365bb16c1d9ec54a04292143c2fb1273e5b9ec54a045bc1ab0cad941a048c43ae5ca011e34ea068d0ef41a35068dbaebf1ac123b015853cc1b2632d4307f30b407a07fec181443707090ac07a0fe8614e981821107e11e821713603ac0f61600044c8bc1aae0b37c1c231e756042f3a50608031f776606acdfc90d8abcfe451721f6006321504fc0b808ac282a06bc4add3c4cdd6bc1b2432b07807fe4ef81ff84232fb065d01dac0a3e56d01aa76f2062b41ab3065dc19af065d404222fc0b127c0c22bf22a07ce9d441c211e53a31b62fb130079d41dcbe93c1fc01eb107447e2345b313d0a3e0fd8197316e001d94f53bc1b227ef1ea3c1b2a07ac003c8a93b8cd16b14f01b2132807507fd9fb90c8eec1ff5076bc2bdb06ffc78cfac8ac1aaa4202fa2eb42b0a09c1aee237341eaf1c1b291ef1e93a133213e2bf7fc3f62b31f376206abc8288cc99d2d41c2d (cond (Nat.blt j 18) 0x12fc0073213054e14c21f6d0a8123b23a53052e87b642a049ecee1f84007e0e20b00e30e65504243f4061b10d41aad0743b407ee14b54cce07084d0a61c64ab32d078fc547207fa41d6d07fa10b5ea4195bd8edc03b65d017bf0ed7318049e1cf6d0a81529235001e83881fb4310810c510669851bb3bf7bc3b3001e4908b3ff07ecd4b97ac1d34101fe4002f42a8380a3fe3c1f750b297b642a041d3e3b03267b94a5001d82ec2f82a083fc341aa507ec14ac642d06fe4507e006541304eb41ff62f9074c819a10097324046d5ed87d82a3197d0ec10758909c006e0ba0b726107d84988b8c1f6f469074b41cfc46e07ef58dc00b40b60710b9065dc1fab0cfdc806a80036e1c814a852252306dec1ff42600768c28330a0a01d2832333906a80cc8006b0b70b406e0b606f18194e953bd3e93e13d8ae49808b0dc1b9c36d0ca0187db43a04343b07507dea1f7192812a706fc91cc1aa407e981bb407df800670b006b4f423c07da08f4b981fa107e941fb607df403ea093d53ccad48f11c4bdca9419ef2be001a42c5ed9f3ef3bf1cd9c60c02e550412384752323b40702f737c436067b4c9cb8caeceb91d0a9c7981e7e32a3b0064b0c8c8b90bd39c1e7f23f2e60019c2a42bcfb5ed0026150412bb2e206e9194a1ed8f65b0403b31f62e04340018dd0a8652a5399ec0b89300b9755041a6707cfc9ec9e819e708e907f8ad939807c2902982a41a665d390b8043ea3f937a1e51e33ec3fb3a62bc2b547a42d4e5078c4aa4ca0c803061fcd3021bf078acc8c00a82f30649040648c00a70a07538c7e8dd52fd29418a80a2b50cc19240a2f828bf0a38000a30a607e07f701a633e1068e943744be4a4324190b0ae51a889cdc8bf4e906f0c808dce98aecbc41922a87b95b04be03b69c201063fc02a1c08132b221061e4b93fb65924136c421079dd2ccc076b08dc28a8063a90b81923079c828ba0a2ec05c1f0284efd2f0ae11fd0852a128c18402590441009642604aac1fbb4bd4bb0789c9fcbf8bd86062b43ca9f64b0431b42f8001f52e0ff41b67066dcc8c18f8001f2a7719281077f4bb818f7001e81cd0077f8187b077f470a28018fa063ed09828b20a2c428b30110710740760790723ddf8ec50c50c10b48ec8e50a90a10e5098bc10c86bcbcd0d09848fc8f4b9018f546e4664352ec23022b1e83211f727cfed960904aad2ec03b661014673fd0ed8738041ef5a87b64b0552a2077f418f01fd061ac1a32077e4187685dc64a04287a063d508028ac0a2ac28ad001a81b01b8b07307036f36e070d819d3a0994ab12c09b09ac9990ad0a88ccfe91ad1890c90910801ae62ea078941ba242c4e23ff1a94b70a1e4bb402d94941078850b41a7476c3272bd063b92d5dde94ed8ac1a87b62b0419f32ad063ad0e018710619801590097524040117009742404008ec4008fb004c198832a06af0607ce91cd184226b441c2c5f3077ec04818c1a0194507ce51c91808941ea71d2ace94293d081c2b4a223a067b0ffc7b418e8068bca0018819d1064101f3847143f22407a9864aa3a40a4f073243e107bf033f81a317f3ff46a46623716c074c828ee5f106eac1cb7081a2e1ef27407fb81a2b07f88ac8040198307cdd1c10f888c80668c18e6 0x1003084895e800c51094c48c1af800348c94010480b065e4010912006bc400c3fc1bad00237c0052c408d0c1bfe0054bc0060f972c0061d5940147381fe400510bb401032f20050ab2a00060ae07fa001c22418c01d18401d4d00194d401829c021d49010044210033f800242a0039c3a43b01e8ee9491b541ab3590a8fe832f72f9609d08f94a54861ed90e8127b3bc7e5003942883a944283f86530783b8141c36)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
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
        exists_eq_left, v308, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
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
