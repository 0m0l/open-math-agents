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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11770b700fedb1043fae620100743150401d0854113300ea94307aa50424100eb94707ad0c42410dcb4380511330650cb74180616dd0e8185b742a0403b2dd41302f04b71d7992c10bd12f753962b041d40190c4c106e076fe63109042ec21484201752941b042e9d4a010dc7528069d798ec1dcfea7a0401e917d1ed1ac1a81af1b01a0704dc68c18418818c49419019448019819c1a01a401ec1ed1af1b61ab1a713d13817412220a120754960b04a34b31f0613904524c01ea1e61bb1bf17a1ad1b41a91a51eb13a00b985005317c13a1341330e50a500b8743061f72d281854960b044acf0fd087532804021d4d010b97538043e7aa5d52410f60ba9728042ea5ce01a95e64b05355ca590681879642a05ce590a8108721080421cc8601321540b0401b41681b81a91ae17717317a17bdc9fe6b045a8612114032e5041cb9e64b07727f92c116a20a2c5a03b0c0e734e3d0006bc58c6cc6a05c85b85d45d8598025d90c10fd1240fc75b943a0616e50e810dcb758072df992c1164fe641090403f99141fe642190438ff90c4241537642a042f0214c8601a97e43b04c9d906810b973280401a41a016e1a51340e716616717b1370f50780e10ef0f60f00db875805b75e35f12b0600e80610b5137139f643109044eaa1f992c1ea9f64b0617250e81dcfea8a043fb216010dc87580721f992c1005bc5b45d84f04f44e45cc5f04a82f45c45e8e12b12c0e40e512d0e60e70e80b40e307020706e2428fb72a1a4124500ca980076faa62811300fdb87804d060004fc4d05a85a05c45b85d85dc5b05d44942e04c04dc4e01ac03f729011251261270bf0be0e00e10e20ae00fdba40419c02ea188107bedca769043882b803b728410e2edb962907b6e586410fdcb88043f72d60100eca97041a8493b725da41502e1d06010b87528042e1d4e0100b87540418a1ea592810ed0b85318042a42ea616010750f7853962b043c7aa5086410f70c9432806d7250e81b5c942a06a5f992c10720b532180436a5d601643210905d4a586c10b5210804012a1330e713912112e0e90eaedb876906e1f29ac10fdb85807b7299241b8c975a06e329d681975a64b05db8ca97a07b72a5a41002f7b6ea1e4106e06a003d44b03b44ac4803f849c2ec3a84b43b82f02f41d81d41dc1e01e41942f81f01f41f81fc280b0fd9438042dbb6504241183f6e86014aeb2506810a90650ac00a875404021d51810ad0b40af0038c49019c3e43dc4804943b839839c3a44982d02d42d81bc2dc506e0700710720731947b6ebb26c1068ec98769041a4f6c2e102512ce3400e01210640f60f40fd1220f80ea0e61230b10eb0e30e40b20b306c0b40fda988041a81b01b41b81bfb6a552413d900db963041cc2b367f71a81dc9876907b71952415002a19501ba8c65b0402a1d8410fdba8807b6e9da410ba741805a71d6a592810aa0fda7580769f992c1002ec3c83c42cc2d3b6a5da410610620ba9438042ea5d6010ba9538076a7992c1531960b0428421d4c601759643a0400b20e90aa0e80a70bd0bb0e40780a90ea0ab07907a4d251559d06582c107a619703f6a160106deda8769042ea1d6010a87418041a01ac1b450fdba38043f6e9601060bac985a041bc0000003f041b82fc28028402ea6101edba969076eba62c10a964380661f992c106f002e42d01e82e02b42ac1a02882e81e41ec2bc1a41abb6e5da41edb960904025d80c1431760b042e5d0e01009754107b6e55241064875964b050c6582c100edb9507b661da410fdcba8043fb68e010feda58043fb69e010feda880403b6e94100dba3204036e948100dba7204036ea081bac943a06eb21d681cba7549072ea1da41edc87690402a1d5810a87538043f7216010a85438054c5d82c10b95318042a14c60118032614010fd985807b7254e4100fdc9404006706506e000009f053501a003f72d010fdb98807b6e59241859643a07190c4241e64310906617192c1dc9e64b043f72620100600000cf04010841c10061c010c414100414010c40c10000003fc100000bf04765431090400da00986530400d6432e5952410000003bc1000002f0401d95081005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x47207c01a0037033e36732437436536b2b733633733332f3753693763262be1702e32e43271e32bf2e022b1be602cd55d665f0610a975380402e5d4812fa0a648ac89f07a8b975a04288bec53271e51e7325879643a047a06a090690b873280696e1ce811e906100ca0cdcc9cda4db4bf4dbcdb8d90cbccc0d88892eb25d68107d2b72b616800987470610a582c12fd2bb2bc16a0ed32207c0ee1bb687b296dd0a810dcb858047b01848821d2582c11ed2af31b740a047ac4eb723992c1dcfe98a043dacf210a811e213413d13c13b00b5321058548a4033d32432332b3343322a436133a3633202f13380a01f80dca98804032a5cc11a92f100dca9604aa04e8ab7b725524100ca9530472402a5d4810752a62ad2ee22f1b82a01ea22612426407b1af26600ba83204bc899aa3250e81ca7e64b043fb2a20100cc8b98ba4a8436ea56012652af00bbccc0cd4cd0c9ccacbf8b90bd8bdcca4cd8b989f84c0a8ca90b9ca949fca9879879c4d150b72ec975e64b041802dc8ff6eba5ec127127223c1e02b1a5b943a04190188198b06c26913c1a106e13d00a5322040294c9010a53218046804ec02a0c9811f4cb7e63b0580a52108060adcc6811f20dcb8280478bb2e1da4100ca0c8cba4be8ba8bf0adcca4bc4ae42a89c89e5a13d2ba278087530804588aac780014c40416c7c1d46582c1ecb7549045d8906382b751a06a2dd0a810a734b16900c84ba8bf0b88afcaecb8cac0c88bccac89ac4d8acc9c4ad85d05d899c8e1d6590a8126423613b1b90875218048a08d07a54a590681a8b953a043f6e0a016e0ee54a81a8b952a0402e608810a83218060a59068113e0a821080402b72b62e72f02be2f52eb2a42e92a62a726523f2660772ac2fb6e9d241ba7c94b0402e9d0c11fb17f0fecba8076df992c1162a8b943a043f6dd6010fda838044f2a372de8127000af4b98ab09e8ad0ab49f08d48f09f43f6e9e0126322e1f81f60da7538043729d6010097535069f250e81731960b042e9cc60100af8ad4b88accaecae4b90894aaca94adc9c8ab0a849f4b8c4b05e49d08b02f88c48c89d48cc8b48b818c2fc3802881f46d85c47ac7b45c87b84fc6b46b03f6e0e011ae0fecb88043e01e018003aea4412d39853109049987d0021d4d810f90fb00b9532043c8372d4e01246dbea97a043f6dd20100b7541072d7992c112b12d0fb0fc203f8027f2a0279fea6549046988414c5902c100abc98cacc9d89f499848941fd0b97318043ccc5d902811a23002ac2602b02630ff1fa0f8532641b044a83d44ac3ca5e994e810ee00aa4ab8ab49dc8f47c09bc9c09b09a0d1f70a91fc1fd0e52601fe0fc38790c26312112307643280498079049216590a81486f849149d906811250b8126f432109065e990e81ea6f43b07fa990241ecba64904c85902c10ba63280402652642a21e527e2a323227726c23d2351f31b90fea988043c07b07cf6e7a9ac11ea0a000ea643076e7992c10b94328043b43b83bc3c32faa5e810a483b742a045b02e5d4a012420c842010f20f153b742a07d908424100642130432d4c60127fa9886412dd4e98ac1008d08d499ccadd06810dcb328072f990e810ee431610b044d7a9fd92c1fea6109041e8191d4a986c1064cbea75a04022426923a26026226b23c2651f926a23f23322b22c22823e1fb1fc1ba13400fdb84043f61d60100dcba6044e83d45bc5c45c8029d5041edba549044c402ea14011a000edca5040372e9010ab1ab746c06b06cc6b7b6e58e410f27c1801dc21d0ca01008743404021d090160032ea441ecba9690772bfa6c10a96318042a59060117f16531a960a0616a58a8185a963a041882a42d019402e9d4810ba7538072eb98ec1da5e64b07a5fd92c10a21b800ba312043694c6010a10dcb318054ea58a81cbe943a04293fa5042410f1614add068160372d4a01cbe975a0401e12222271f72261f91b61e51fb1f01e81e91b81700b97418045d05d5d06f1b8176170) (cond (Nat.blt j 3) 0x4eb8ebf6e7f9ac123f3af2b73b21e60ed0773b344fec93eb37b75b643a04ad031f42b52361f300b5312043f07c47a83ecae8be4ac84e83e803f04620fecb58046805c0c84cb83d036d4c60100db85404036e95013272b900fad0f50950c0ff8dc8021d4c812f427837032527017f0db8538045fc517ab85c94b05a318540a0436e0c601010a8fe079c5fc8a4c6d5028100ff50d0fd8e901f41a0dacda4da8042543242e3e24333f53fc3753e437c37d3e51b30aa22e3a33a10bf0780623ac0600e334da49b89c0da09a0d9819ccd080dc9728042b81906a95c64b043c420641003ea4300064215049c49c89cc9d09d49d803ec50a8524403e73eb42d07907a27027126f27327227400f98fa8db90b0fd7b25d52410a50b007707806a26eca975490436a5ca010da9738049a89b09b49b89bc03f04263f94223b63e83e93e13e53690b306c2e43b83b950ee89d45ecdc0888dd4dd8dc4dc81f8eb8cf8ebc6b4ce41c1000ec64707b10c4241141c41c89f05e85ec9f48c89ff90c8424127fa97c43b0725f90ec10610a701085088f8cfa9080fccff0ec0d8ceecefcec81e0da87f02b4e36f37036b36c3a83a93b333806a28198cccdc4af8ed0d2eb2ed16026f1a1b8c643a05e97c643a044fc2fc9e86dcafe6b0432990e01ea6421907a990424127227527300cf0eecef0fd4ea4fe4d90d94e84d8c7d4daccac80cba988048b05b000700a195c643a043fb2560100edcab8abcdf0ac403ae3f43ef3e63f33bd3a33f53b53b63ea3363a533d1ef33e36564c9402a5d0413a536333632f0dba98804dac1a00325d04136336406627533f1f034e94e985cf71f992c12fe341a8b803fb25e01c95e64b041a837254e0112932232323c204808f44ccae403aa51412b6ea4310904a882e1cc601a87c64b061f290e810b1dcae64b04b0a700f94ebcf98ee0f84e9cea0ee8dd4ddccc0cdcdec5a05a4dea990c424137733533027627736c2342a12360f827f0f61ec1ef148f47c8aac03a63a53263793782f636a5f192c106c00ca9820419c03aa2b12a81f10da7528047a69d7192c11e70feca78043fb2a7992c12ae00eecef0eb8edced0e94dd8df4df8dacef4db4c98cb5236e32c3251b726d26e1cabcc83b6ea52412b82692f73212e72760a9432807b25086412e136e2702e313b0622a31a61e80dc975804a907889fe16e50a8122722f1e427d00ec4dfcea0ed4ddcd94edcde0ed8dc0dd0d9cbfc1846c4c90c94da0c98890c80c84d2f52bf28dac18019842a026d26f27006806733d272369718ec6421907b190424122b22e0a600eb8d88df0ecce94dd4ed0d90d94c8cbf43c89fc02e60c811e9831960b04d9042e82e73352e6a87fe6b042d03ea0c60100ea4cf4eb4dc0be0be4bddb74cd4cdc03663ac36f36e37f3a83ad33c3ae37636d23a2b62ec33e33f2fd2ff32000dc986048c0bd8bf437250e012f41a62f92fa0600612f6db9ec6b048ec03b190c112b12c0780bb0bd209ce1ee50e812741bf0d1975c64b04c58cf4cb403680dc973806a3725e810e00a873180403313a23643600cb8758047f88e08e48e88ef6e3992c1225987c64b04c988ee96e10a8122100ecb85043fb262010dc98580617190e810aaec941090725f992c1236306981a81b48f803723693763383353313773393263782a02b63282e000ba97304ca0790b80b84cac7a47ac1d860c52fd1ed2ff3291ad262260 (cond (Nat.blt j 4) 0x13b6016e56cd6f56896fd69d5e15fd6816c84f14a559559d3913994bd5cd0a50b50bcd84fa44b3a98c4241431620b072e58824136d0a2439975a63b04f90a9ccf90c8f4a0fe942190403fa51412e33e542ea8b942a051f849bb2e9da413e575a943a069d790ec1434dbfea7a04057a5615b35b15ad5a757257b5745a62d3a05e11ad1f05e4a2f212f130cb9e65b04fb93982e550e013e527d2f42f52f90db54080402dd50c117a00db75404e836ffa5e81cbe953a07a57d92c1015c56a94e15c95fd1cc0399514100cb875072e3996c1b85c64b044d03fb2ce01138dbfec7a04eb0371d4e01b8c753a046c8036e0d010db832806cf1d0a81328541a0436cc8601015b55ed5f14a95e92f55c15c55905a43b82e44f0aecaac03fb2d0112537706d48fa13a93808a82952c0ed53f90cca4fb464465272ea582414bd0a80dba838042a5d060122400a9832053932e5d52413aa0b613fb8c953a048dc3905a84c03cc36e5ca01164014852d15c54ed4e5906811a00ba98380528c2811e82c51ec4e8cac42300a1eca9549042ea5d2014bc0158fb7295241439b8ca53a054e990681013e14ed4a94f95912ad4fd5a95a54ade4fbb96ca4b05e7c3c83c4590184906d47906c071228435edca409050c802a500c10db8718060c6502c1879631a044b58c6902c1b8ca63a0404fa4ef53252253553b526529560653c83a42e55cb942190537c1802a594e010a96308042a58ca012a80063101051c72e58424187a965a04021d50c1875942b0436ea1e01cba8549052fae1710ec1853942b0436e14a0107532180614a586c12ac07521080404e84bd5204ef52e5294f052f523120632e59024100b9645052fae5bb12c1b943109042cc49a1d650ec13a6b96c43b06dd710ec1cb8764906e1f10ec13f037c2741a34a630fd82a5cc601782942e436dd4a01759632a049e0600dba95072ea592410dba85804ba8ddc0214c90127a32b010fd3e04b002ea588133b2a59241013c10f13e402a5d9412002a590c11273e5206e09012c52993b13a53d90e53b43a4d950b829d90e01537641a04db0a210fae5f29ac106d4a73b036c36e0a97328072ea5da41121dbfecaa07b2a5da411b037f3bd3bf75a643a0404ee4ef4e44ed33c06f3690aa3683ec3b2366b5c973a05280e8c5cc04a64eb4ec47b4ed4e14e74ad4ae4e217c33a0be31ce59068132f304883e1cc6013303b487fec6a04b0b30ea16100ec64504392e5f10ec126d06823d0a30a433b33d0e61303b5dc9e43b042a6d724ca810db521804047d4e24ac4b84be4e34a54724e44b70b50600613caf90b8cc50a42590ca011724303d307f291a4fe4ce49a08e070098737047f4c960e5906810f73263aa1b8329641a042a45dcbd91c88d11a0bb05b88d8edb9f43b04a8c02e4c8810e426d26e012ed2dd2c4ff92c0842232a64cdccd8cd06b91be96e5ce813780dcba58049fc04b84a24b44734b94ae47b4ba4ab4ad3fb182ac52fc4293275d63ef3722f63ee1b10dcb8380449e0e590a8108cc8cc47806ec627c2eb224236012d51c11fd2d92dd2a12c52ad2a8fe3b2e5924142536e1ad1ac1bd1bf0a748bc86d86dc6e132ea2f03ebecb954904bdf2e7a9ac12f70a42f92fa1be1ba0dcba88049dcb98bc48c47f000a012d0a2011e52c11c908110db953804f98f90f94047c4ae46c4a44a04ad4a94704774a307c068065006410304ff41941983e837190e01b9c643a07b718424106000dcb910530db98580510db93180663190e8143932312b06dec9310904decb976907b2e582410db97380436e5d2010db9758046f00325cd413ed3b60075316041aee57192c1087510807b25442410db951804046b47a46243b46e00db9840436e60e011b70fecb78041df2e1d8241b87c64b06e17186c1b75c64b05c0085310060e5d0681318740a04fdb2e5d02410db753804036e5d01010950e51991a90a50d0fe91850b51ad1b10fd9cb641090436d90e01dbfec6a042d6e5904241009643204ed89976ffb2681 0x41fc1d93e41dee58c424147f3294eb0770740db743804582df299281b7ea64a07298c4241682cfa98842412589189402a1d4816282740dba7580558ee9f18ec1edb8609043903e94c6182c1873962b04a92d721ce8101aedad5b85ad9a85a8869c02a1d8c1660307bdfeca610906df2a1281843a61b04574bdbb729824100a7603050c6982c16600b327b0199dab99e59e87a128e14e98ac15fb57b6ad7210e810fd37153a0b65335a72faeca96090579989805f66756762e30e41b6ba9c64b0436e1460185a961a05313962201a959b1aadac19e59c19c99c59a9ac5a9839d99184bb65a0085434052b839d9914b43a17fc3f91845da1d90c2410076416052ad4c9d86c10db532804e0a13e50f20a0009854505cca586c11e6842961b06d7210a8136252b0a7524b87c63b048cd5dc2a1cca01466626455998f00372a5410cdb46d2a17192c11a501a8fb2a1da412e50dca8580616a50e81018b59e58fd9819d11f025e8117bcb9d4fd8d4066f6721f61fe6ae5f192c1018a99e88dd790c911d8066f63667567a63466363b67463c6296796702681200b162e0fec64805293b18c4241b85c63b041fc3f88888983fadd6013a62374750ae62b4f40af5e60e542813d47410e9d7f5d643060432961b0512315be4702fe2be62c235019a59b98c19bd8f58b98d988d8d59d11c98a4e95a6d1cc2b18a13c82b579038fb6dd82415fadb7fe6b043c02dc2e00190c5410064211054dbf9884241063c73e62b04031d0c010fec43804522e530538742a054a661fd92c1dbf985a04062962a63e5f76673790e64664c03b1d0c11ba50c42415275fd2af088896bcbbd18406371be0a3859743a0402e5d0410188d8917c58f403a5d1c100ec9410403ae5c415201f45b05a9017e98f97e18cd89d7b58e57fd8810f17ccdbc543d0765f24bc0775ae0ad0a30a4451a0ae07cc9c16a16bd30c03b250c14fe5948549548c06315eb5f863763c5fe5fd6255f663d43b0745f05f14ba0755ac0ab3763c7c5698de0ca42c42842891990e8db402dd0d010b74328042e0fb048428c23895205bb6c05fb5f362f0073215053f000c84081b5c743a07f9084241266c73e42b04371cc6010189d8b57b18b17857ed7d17cd79cbfc29c1ed2a10f76dfa9ac107507837700ea94704999790aa898803b251c122b07710da72e5d4e411e357836a57f0730744380b732180444f3017b97b58857a189d7d58b16ed8b41955f00261d4013bd0f20fc4f20fa4e34f5018815b02e1486014f100b5324053aad7290e815be2612e70c19cd904df29f90ec126a33f07202eb725e81ba7c43b04496169cca81016c188874eb4a64b8016e9880ffc02dd09010b72108061ca586c153a0a87528050d138d1e53936ffb2281b5c872a051fc05b55e25f45ee5fa5f85ba5a85bb5b35ed5f91e707f40fe115ad5ae477495a41a0eac38003b2e5411751764632f000ecb83049ed3d4fc95895a1537a4664744ae4af22300edb870519d1ed4f4abf61f992c1467479dbfe98a04ab9100dc98404f8cf991bf2fa5ce813e700dba8405132d672eba62c1a7b943a04361cc601135873942b0696e50a8127f0a73218052c92c4b8005a65ea5b35a45bf5e95ab5e55ac5be3e90075413055f55f919ee590c2415385cfccafc4c4a80ca05990cd4cd4e4643743856f1a54393f443a2bc14fbe0add06810cc84a3233bc00b731204ee405ad5e457f5e05ba5a75a65a95e65745b916353657a43043556e4eb4ed3e43ec0db741804d9c36e50e011603be209711849c84c8ecbae65b053b4036e9d010ba531804cf928d3c94936ebfa6c13b33af4373b84a53b73ec))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4025cc841c43210905be4cb024e37791af2bb60e8800609c182d32600a9645056b4bd807f1060bc1825060ac18307f906090183112abadb97a04b1c1c98b4c0a7432804d3af06c00963200445a96f3987640904c80cddd8ddf32e9d82417af37a4007fa060a5ffc182b768320a0448cea1abc389dd0953223fa8db93a0725cc824177fdaec97a0407bf7f77f506091f99fac18267e77ee06095fe8182006862300a743404029d51410da7418043f0e84e8daa02eddb7fb258241c98760904ea81d97fe0e594a810098321060e9d0a812a6ba8760904036a1d01daec98a05dc169832109048bcd2e0204e11dc025cc4c1cb9310906976e4e814e862077a766875962b04ba429d48601521640b0407e77ed7ac7f27f323800962170401d881010094213061da50ac101fb5fb9fa1f8a1da482c100621010401d841010096202061da486c100b9625072e48424101ee9f81e8de9c00c840011aecb93209060ca586c1832941b0402e58d412a7419630a04a94077f7a07b37bd07d0e5d0c424172933d0b701eb9ef1df5ef5ed9de9e95ec5dadbf9eedec1df82c02c41d8f07b00db982043fb6620136466007306457b0fc0630ef1682cdbcf427163266384fc4f8c290a8355b90fa4ba4ca567c71a400832150407b77ad77607736d2e500db976051741a60b0767b29e813407a67a977633e4242836a0c60100a8324052f5233632459b9dcec07a37ac77277a7ab7b17b276f7606f37b07a57737a60a50a606b0e6db7ec6b04ff41bcd944d42a5d0e012b723b1330720a00064311044dee5f18ec12ba13b541760b0560ee56d0a24fb0a32733360db98280402a580c1feca609076fb29e81ca74109042e9d0e016b03b52b52f5a8b743a065aa0c281008310104816d0082102041d20a5506813252f3532961b042a14ca010da832806a36e568101db9cd9dc4c981b01a9295988c85d82c12f100973220436e4ca0101de5dcdde1db5cd9ce5ce9db1d841b02a1d0e0106c06d4e606e23e597f50fecb9690418c02dd05410dcb738057941812a402e5c48100b973205ba8025d04414addaecb7a072e5042410da7438046b2e9d0424174a961a06a50c42410dcba78047c9d6ea528101cf5c99d89ca9ca5ce9d8dda5da01a9c79d4b70076412048ec66f82c700e9640056e44843d46901ed300b741304bc3b2d0424100cb9450406f173d7617207237246ab6ac6ad67b6ae6af01cd9bc1cf1bfc50f2e5d06416792be6aa2eb2f5341d4072072173f76073a7346fd0d35154ae5889801d040c11daac42992c06fe6ff733729b74310905aa0f1006ea73c7317270b87438053624edc760904801ce1ce5b9dcb5cddca9bd9be5be9cb8c0b87428042e5d0a016202b367f00cb97504f4752bfcb7410905a820e5d0a81186d4d91c01bcdbb1bd1b85cc5c9dc919f8a421760b059f83ecab99eb2e5c42414702ba832971b0581b101cb9cbdbb1ba1bbdbc1c8dcb5af5ca661d0424100876450401d0c44147a0064101047c48742961b0440dc7438059d19cf2e5d82416712a701b81b9dba3b1d08641c74310904689901b8436dd0a010dc7428045ffb1d0424101ae5be9aedbfdb9dba1ab9c81afdbd1bf9985bd5b81b853f93f44dd509d06c12ec1a413733a6b26b357c66e00a6545045d85b04d04950b4aa0ab10396df6e3996c11782a808543280402150501008542405a80aa4b8ee31d0e813291ee329968114707c1a10097412048942ea506013242253393b532f6ee3290e817006b56b46ee6e81381394a51ba4fd5ba56b5205b901aec7c14885c13ec05bf27207701ac99fdba1bc56b0add9dcd00876030406e36aa6e96a86b76af67d6e66b06ee0f61751746a227927d0793fe2af2bc1254ed1266a356c12763e13d13313407e 0x11f34bb061c55d9ee0ba9c2eb7ab4ef4383aecb96219049b87139ec9f64b0418a95ae00192c063e018f997ba43a06e5f292c1ca43109040063d018f5063f05d9cc55bc18e773e97ba64a04a2684b30d8741805bc89a5ced6af63b25e81283fb6160120036e14010018ff064b01927064b418f7063d8192e064881928063b81921062f018ef4b617072b7b31e6061e089caee1da502c17274ad4ab3ba261061e82c44ec2b438c19478c2e9d9601060d89c9b99f6da7a84b75e358394ffca06189cd559c18bf736ba5c64b04677b42826014b87ba64a05ba8326185ba63a04042a2350018fa061a06f54d4984eb840018ee062d0186700ba75004675a963a0443ab5320018f60619018b10638c18e4063ac18f70648c18e01b973d73e0e87538052d5bb8182d3a95301b9edba609046d9d6e9928133d1b1214ca506c1470b95ca4b072e550241feca409053b21fb29a81ca64109040062e818b22e273ea64210905cec0063dc18a5060e21daa52c1876ba4b072ea50241114880063c418f30639c18ed060d018a1062ec18b8063ca1da902c10720620a8076120060f0ee418610ae3793e54d483b6e90241875ba4b0436e1ce010a30a722d0690613be0a90018e7061f018ec062f418b1063b818e1062d818ed0638818e8186907fc3b9dcc69818380ed27b00dba700418630f30da8658072ea1824106b0a106f0ba8738057060e4298ef4b640062c818e9062e018e70638c18aa063a018ae062f41a41fc1b43dc78919ddb868418330e80e90754cd3bc009643704920ac473bf0f35c01d481012625640da873805ce594a810eb0f2060ec3c5ce548681772e5482410018e20638418b10638018a3062d823090eb0660f01bb46276717a060b038438818653dbac3a16cc18370ec0018b20638418e0062c018bf0628818bb062d41945009641704ecc3b8a1c3a459c2cc6e50f9181d945e0182a0bf0e0468237698ec8ec1d1687db93a04e0e5875b93b0418332e207b7a45b20018bd062b018bb061f818bc0629418b1061d871039859018419d9dc3ac6d90f5d885d418270bc0bd060b018602e129fcdb99e8c38c1832a5db94a04398df56b56b00250c8017a05af0018a3062e818a9062e0187a061cc18ae062d018a2062e5a29e0671b343843a73f172060902e42e81983f06f00250c441703850c8a5362ec2c3d843ac060a15a052bd187759432a042f9df4182d0660790018b7062a87e02ec2b10940061fc18a5062d018b0062d418b6062a818ab061cc1bd606c686bd0d9cec5b818200b50b6062141c82a1d46012b90da875805d64c86817793b10b9358b818280615a70700760710720730018b20628418b0061cc186b061dc18b1062981a92007630104025085412e30073204041a57e86a0cf1cd059dfe42b82bc01d4c0810a7531804df070a872180436a1ca01729531a042c32e54c2417ffa7db95a0400629418a1061ec18a61dd2c025d84c10076106061e58ca81872941b057f801c840810018620628018a1061845006310505500963100510094313040061f0187d061dc1871060fa1da442c136200b961504d802c646d8c281876931b0402e58dc10a100186806180183f060dc1830061d41838060f01871061d81877061ac186c060d05c01a01c81b82e59d4029d09016730680730743f43f6007650604ff45ddbe84b43fdda5842810a2688f5d6484281768210a0429c842011fc1e882a741a049ce1da50ec10dba8280436e1ca010076304041c0fdf2e58c2410701e6daecb8a061e594e817be28cf001d90101532640b0429d4ca01875963b049a5cad4e69761ca811e1db712c1b92c41b07b7104241001828060fc1820060841834060d5ebd3bc991fcdc994d002950901a5db92a0697719281b92c61b04ec80060e418347e97fc7fb060bc1835060e8183b060b81f58e07a05bc02e9d1c1ba43109044c98cd19802a50d812802ea5d812e47a11c2a4c8601) (cond (Nat.blt j 8) 0x419fc068d81a30068bd28128419ef062e41ec2942ada0660ce3e05bc06195654b94195ff01c018660e35aa07e5c2854e42dc4d40067d01a2e068bc19f6068a01a35067f019fb068d019e90688c1bc19ee062e01e82902a990655547fb00dcb6104c3be5ba6f123fb6e9a417ea4ff33000cba850402ea14810e62b185a742a06169d0e8100cba7504d857894c40067d019f3068cc1a32067b019fb067c9f9261d84241542761b059b04ca16e9928152d3a133733d001a29068a01a23067a01a24068b419bd065c018c1b88363078065eca8002e5d00153aa97dc6b053bbfb729a416c36a50a016ea06dca9f64b054e3b6ff2ac16370019e8067a419fc068989ac19735a73210019f4067a019e7067f819b5067881a21067bc1a2643f065d81a818a3062901981c019ba0765b3381bc1b80067f41a25067e419ed0659c19e5067e819e1067cc1a20066d019ee0679819e7066fc1a26066e418a306506f0754802e580c1fedb60905d76d928134195200b654506a76d968165690ade9d6d92c10eda758069f6d928156c436065b4184187a4624637af4e4060a029402dd51415ab00b97570402e5d4012bf474355e818241ed06330bc81883d21f6d92810750a8742805ea87db6b040067c019a5066fcb5aa0ed75380569080019b0067d019ef067b819a3066d419b6067a419bd25442d0659019a8065950c835a8064a968c19292e056600b9744055dc19610019ec064d019f1067b419a10679c19b3066d019bb4819634302b04c193d061c1c543b6a620140606694197875db43a044393b83b5d4a0157eedfcb7a040066fc19ec0679c19e8065f019af066b819b6066ac19a6066b419e2061acc34193e42b2ab38ffedb769041937064e0c8559419a056d3702b837157b2b9cb7420906165d0a81a9db75a042a550e010a95318055ad4e5d0a810db952804183d529741a0418aa7f10019b1066e419b3066ec197f0678c19b7066f819b8065c819a50669019ac066841861edbf64b07fb6e5a41064c8ffc9ff2d0c42410db4328049edfcbaa054b4fdc192efedb86904183afedc96905085089f9c1901970598d9f982d818f5603b6a1601638636063e21f6d0e815670ed875807b7f2e2810019b2066b01978065e7f2e58241cb9f64b0419263f30019b4065f419a9066a01975065d819a27bf709ae9d6d8ec1065a10fc192308ee17d1806384192b00197b066c81974065cc19a00669819a7065b94872d90c24106484e9c025d50c1009854706610c4241207c8676f0a84328043dea1ed92c1cb94309043e6a36e52810019770658c196b065a8197d06690197e065ec1972066a418f95320609818fd2622344f85e50dba64805d88fb4fb9ec9b89ce91bcce0ce5ecd0064f18881826064f4025d51411eb9754219050c8282a16d8ec13260dd9cc494c8186b0a87508043c84cc4f059818fa00197e065841977065d41971065e0196552c060808e88dc18f723c22e18db59d5fa72d884241a73b62b042062f83bd7fd4b84e46a818f71ab1ac001962065c055b8063e06070062b81c8369cc6010706bb17f0019734f62f632a2fa0d87328057cea36e5e8106500da852041b01b40065a01975065e8193c064ec196c064e81929065b81970065bd48dfdc192e1bd77873c5276323bf3e02b97a47a5cb6310904192e7ff23222466b0d7321804eb802950d0100d7434045cc8dbae64b0454e4a87b63b043883844b038c18ea13917fedc620906e4f18ac100196c062cc1932064cd681df0a941925ba7c64b04af81acaacef018e100193d0658c1930064c418fe00cba6105fd089c372e920185ba43a05900a431304acf2e8c42411e206b75dba3a075fb292810fed75804006594192f064ec1927064a0192206598193406491ed0fcb2e5cca412ea47f063e4a5f56b9063e25ed90e81d97ec4b05ea4021cc8810085326053e0365d4a0112e6b676d001920064e818a1064d018fb063b8689cf4025d0d017e41f700ba967055b044771ffb10c241dbaec4b0400648c18f4064b8192f064d4192a063ec18fc4b217d7387e0 (cond (Nat.blt j 9) 0x1536062896dc18fa066ddf89f9419b6001aab06ae01af006b841a7e06ba81ab006bbc1ab11050a4065d4ea0cc94a01a3f065b41aa3069c05fc2e41a2c77167c065b19e36fb26281068e06dc1a3f7a7069b0c69d0281066001aad06b8020a132f063a98ed7b85f01a02e4006ab01aa706b981aeb068b41abf06ad01aad06295eadbe8280cb948c19713a4524068ec1a7f06884d13c7656bb2c463a069a01a63066064801a207c1847881e0029d50c106100da75404188b9018c184006ad81ae906a901ae806af41aa9069dc1ae306ac41abc06aa81a7c762139574521068e1ab819a1066c9abc19fe069b0192307d065b8e841a7d138483a818201d9dd9f0ea8b752a05fe19f01e81a317c18fc067f026306b15636b0001aa606a801aba07b3290639401950c01061a95c9fb9ef194c842414fe7ef001aa533111ab0e001abd06adc1ab6065a0decdb4dcdfdc1a3a001aaf06a8c1aa2069ec1ae2069f41abc06b841a23069c01ab506aa9bc034fa068c5a9c197a066adaa01a650763240638018730b10b2069d81a751314883e9063a0c7f20da8538059d1fd59bc0069ec1aba06a841aa006b801abf069e41a6e06ad01abe06ac41aa806acc18710af0b04f8068bc18fa0054320041ccc8418bd069c818fb76b0097534041a263a93b74625ec33366766c829741a04ea98aea2dd4e8132a3607e6001aa8069ec1a7606ad41aba06aec1a6906abc1aa3069f01ab006aa93cc1a2a065cc19a4067c01bc1960373061b16841a6f069b84a84adcd019a163e005321104b0a8521804900ba87706a16d92c10b87ee1419ebc95310907b72582412b4a8dc95a04ab81a2b001aad069841a7b069b01a746247b6067f018347bb0639c583b942a059e99ec0067c81a7106a941a6c06aac1ab006a901a79069a81a724e90688019e6061895dc1977315210a041a63061a5dbc4819fdca5af819019353685fe068b0ff41a272818e406791086582c100a953205d6a50a810dba53805f8c688a98c6950281fec95490436e8c601bac953a040069881aa1069d81a6f6c192c33f4bf2a652e2a1066c9ef80068fc1a7d06a981a6d0679c1aa4069981a6768ba018a36b45b42f70688819fd068e5b701933066b42ea14e010628c192a33d4e9060d84d0bfccdc9dc1c09eb69fb1ac1068abfb184241fec6209042ecf3af1818f953a742a0654f18ac14e0061c5ccf6bb25681fec9749040068f81a65068f512bf061e89bd2d01922335063e81a3006588ca9d0681062a0f52a741a05d4b186c1bac743a0436e94a01ec7f64b045b76bb1d6810da5418040068bc1a73069b81a68066d41a72068d41a34068f01a220689c82b6061c448cbb81858889989c1a8968818f932c060954e92b019e3063c5dd401d4c9c10a97528055bc014c840100a732205ba76fb25e813fa0dba328044d819eb001a28069b01a340699819fb0699c1a2d068981a62066b81a6b068b01a61069801a2e068d41a2000c65450529019bb063a5a9c2ac2802a8194c0690681819bc0780ad4a952d14185cac967aba9c65b055e4ee028caf17b8fbc35bc5eb72250197f5419a03ec85a942a043e4ddcb9159d75f8001a60068901a68068841a62068f41a3e066a819f70698c1a29068c41a69068a89066065066e41d419fc063982a1299a92e729928175c9c56763b5302990c6d82c10a807b06037b742b60b0402dd80c147d066d02a018e14be5f15f32ee5f85620679419eb0f45664503720780019f2fedba4905b00ba940059001a3a068e019fc069801a2e068d41a61068a41a20067bc1a3b068841a220a0691e419b00a4062f418be0aa0754a54a67f2527067d19f02c087db06b2ea0608533e55e1064c0186a1819e11d2e819315ef53e13a3b24bc3ad25900dba970402ea5801fca96090550da94380419ad001a35068f01a24067dc1a29067a819fd 0x106de44b819ff4323bc5b206ba4192b06cb81b2d0af0ab6e04303818a8062a8406b8dfc018fb06b901aea0f8063f019e806c801868074067a99dc3b250e01942c61b041856b01a3d0a8065067d01a2e0aa7f9001b3206dc41b2506da81b3706da01b3806cfc1b7506cc01b6b06cd84ac19fc42f067d019300a822a33f0dca43804a00ca741043fc1b2942b0628c18a5064bdaec2a42a8edc1972065cc192606ca16b5bb0fa9bb4ee89a0784eec1afb7bd6f54f8653e41afd72300cb7450419425d0ca010b71a9a8db75a059bc1901ae90da8218043bc193fb42c61b041961a53b42b0419e6068d0197b1ab0f6061d418dbc836550e01001b2606cb41afb06d9c1b3c06cf81b2e06d841b6b0a10a21213af065a8196b067c90956c419ea06c80ffccfcf06ad8db0ec8980ecc1af320fd82ac76ed4f04f1788bdf0ec10fc41a323e80679018069dd4f18ac10f60d9531805f001b3206ce41b6806d901af806cec1b2a06cac1b3e0fe067bd08818fb301ab33af3b03ac0659c1afd3fc36914fcc46ea4ee6dc0e83bf0ae4ed0a86f823d07e07f5a10679ce994cd966c329741a041975061ccfc069428ae71d0e81061b83bc3c9badc74006ca01b2706cec1b2f0fb06be97c9f807acd841abe001b3306c841b6606bfc1b3506c981b3706d801af406c9c1b6506ce81b2e07b0fa201aaf23906bb036e61201063d802584041067a4ff0d8ce98196133607813313462a57c06acc19e106bdc6cc0261d041008754105f8c6d93982b0abdb89b801aea3687bb06adc30689c79002484081322001afb06ca01b3f06c801b3a06cd01b215a45a5075065a5dec6e03d15e01aaf1e6060c5ef4da8da0da4006c801afa06ce41b2706bfc1aed06cf83cce84193c33157706ab81af2642066ec19f50717e0001b3106bfc1afe06ccc1b3e06cbc1af706cf01afd06cc81aec0f23a0064eccc18541cc1aa806b901aae33a06f6a4072064f019e33f65a206bc81af10689cc3a451e98032e5dc1281a220af5721818be6bd4e04e11f8066d0e1773e13c1ae4a8b543a042ec032e5541db5e64b06d4f18ac16fa001af906be01aff06cc81ae60ec066f4fc01aec5b057c57506099ebb6e7996c1060a02d81abe53b942a042ddbdf6fb25681001a7506bd01b3406c941af506b881b3206c9c3a019fd00db98004de41aa3069f41919e419c1a1d84dd41ae636f532760b04256f060801a7a06089ef018267a406685fa5881af94001af906bc41af206afc1aee06c881b2f06c953e81ae46bf0e5373568064b819b63e90638819ae06b9418b23e23a66ba6b14b43704b563337d0d97438041d0193c3abd97ec6b04183916b00cb743042b019c18340b80b56b1d9ec75a0436550601001ae606c941aff06cac1ae406bb01aeb06c801af306ca81ab900edc93041a7a0be36c064a0ad419272fc3263bc062ec3e43e95b95bd7c01abe06af5d9558819f97a300a972604c8c1a7e06a81e95e8d19de854f818aa067b8ba82a484201001ae206bbc1b2606c841a6806b9c1b2506bec1ae806be9c069c41aad069dd866d6c18e07e60bb066b0efcda55ad5b14fc1a7606690e1ef7e73159019757f5065dedf250e812819a20c0214c4817776ee060f8192e1fe181860065f1e7fb7fa067a8182f001abd06c801ae506b901af806bdc0372e181201a733019210668c19720dc852805ee6e1f252c1b8c943a052d54a1d06815a07f07ef7f3321860b04006ae01ae506bf01ab606bdc1af9068f81aba06bec1af106af81abd06bf41aab06bc0e663069b42c419a23b5065e8794032e50c17ea00fec9504cf7fb25da410c974180418e80098603050c6182c10a9843806106582c1062996ed1b4a068fc1a7b52d069901aa9066f9dd419ac777176fa5d6816b553b842a0419b37e4063a819b852b841a05f98006ac81ab106bac1ae5535)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x436a7061990e419f406cfc1b63241b2806ae41a7f7e00649c1b61068cc1b7d067d41a740fd0fe0679ae325ce81123062b5edc19fb065f41a6d001bf306ed41bae06fbc1bb606fa01ba306cf8f16706d941ba9065d8197706ae81f0a801b81bc6a50dc19f206cf41b61069e92b41a7206ce01af1066f43ecaf419e50679019e7dbe973a06cf250a81677001be606eb41be906fc81bb306fc01bb206eac1bec06e804065c5685688c52a06ce81e41b6a06e986990d18a81ae4069fc1af906bec1afc06bfd8d98dc193f273973a62b05cea58a8106c841b33001baa06f981bef06ebc1ba806fa41bb706ec01b7d06ce0916106cfc1ba3065c0197106ad068c1a744a7633061945b81d81b6743162706b841a7c06bd81af806be41afc069b0182a06af86064a0192a270117894a73c62b05cea50a81064c91941a6c5c006e9c1beb06ed01be606eb41bac06efc1b7a06cd41b3c06e80196d0609c1abb0c1a3a068f01b7f061950065b8606ac46801a714a4630061885ad8901b3b069a439edcf18ac12b3068c03f418630699c006fa41ba506f841bea06fa01bb106ea41bab06ea81ba306f901bbd06ec81b7806ccc413c06ce81b7e065ac196c06abd9882d18e85f81a6f4a206180506cc81c58890b01abc069dc1af106bcc1b3906df41a2506a881aff066d81a2f87b942a041af473b942a041b2b474067eddd8192d77b001be606eec1ba206ef81be706f941be106e9c1bae06e981ba806dd41bbc06ebc1bba06e901b7b63f0b163717b069b11fc183d00fec65041b2f06cd8196706cb81b57f90a01ab8069cc1aed06bbc19776ac06cd41b79060850896bc9068801a2106bec19b206889198c948428106bc01ab406aac1b280087524041af4067dc1af6068a01929dcea97a05ec9dd99843b2a5e0177075ca64a050e0372dca0106572b941a04006de41bb206ef01bb806df81ba606ef41b7f06ec41b6c5a73fa06c9c1b2e06dc8193f065801b281720698d1d9080196f6a45f606cb41a3b06dc41a2c0ad068b8c060dc18f700c98750418f85340d8c1ae836dcc6012b50b7068aca9018732ae0ee2ad068e0ab1da0aac006e8c1bb206ee81bb906dec1ba206df01b7606ed41b6906eec1bae5f316f3fd06206ab41b2406dbd8cc2941b2506d841b6200987570402614dc1060a02ea0c60106cc01a6506afc1ae106b881ae5063c418f323906dac18317f306a9c1b28064e4193a06c9c1af3068f51c01a35063f45a8a8018f243000feca5041a3606b9e1ea50e8162106be41866067920ea58281069f8ab836e0c2010688c2d4186b001b6e06dec1bb206dcc1bad06ec41b7406bd01bb306d84fbc1afc06bf42881b391673f5066c01afb06bfd7ac1b22681aa506bb81b672c2241a3b069f01a75069a41ae4069b41af6001bac06dcc1b7206ec01ba506d801afa064dc5981a3746a0658c18281303f4066bc1afe068bc4e419a8066a467730bfdbec75a0403a5d0c1065fc4e803b1d0010b57be00ec94404006e9c1b6e06db41b3b066dc192c5f006bd81afd505841a32465068a81a6db5ca63a049d0d06aa0006d901b6b06d981ba506dcc1baa06db01b7e06eac1b3913f3ed5745e306be81a2706788ca1d068162b06bcc1afa4419a8068bd1881a27069c419b65a2066c01861069d02acb27206a98006df41ba806d901ba006ea41ba706e8c1b6906dc41b3706d881b6a06df01af206be41b3d064a819f7067e41af306cbd023400b94320402e90d8113b3e95bf069e41a3406ab81ab006ac41af606b881a2c43f064e19b41a247e2063b818b74bc06e768201aea06a8d0aa58681065b9d2a58281068fc9b5cd8361d020106990036e1dc1065e9db14ae8c6810a3066b8183985ba42a04006df81b7a06d801b6106ce41b2e06b841b7506cf41b7306ba41af006cd01921064895a44d01a25438064c5fd83f8032984c1432a61b04f80197b06b981aea06cc58b81aaf06ab9fb5eec1a60942a61b04183c06895ed9389d992a55da506982c1060cc19737e552b941a0419a7001b3506d881b7406de01b3a06cec1b6d06ccc1b28 0x106eec1c362092e05cb95cf4dc5cc0183977953606ac94a58c6817a132b06077d1478818e4a75b43b04e814e5e8c18b1edba64904ec9d6e98e8173f001c7a071d01c2e4ca3cac902b1001c67070e01c74071b99071b01c60071cc1c79070b4025d4cc1b95c43b041bb3070b9483b7259241975c43b043f725e01532fec964905db5ce9d4e50ac1723060b0b00b9643072e590a4176e00a964105df5e9a16990e8185a642a05cd81a3906ba9ce0be9185ce41a7f06ce418b377046d76c06fa8a97fb6d92412a375db63a040071901c30070c41c6a06ff81c6107085fe01aecb96cb4b04abff2e592411bf10c4241b96fc4b07b6ff12c1edfb98a04ac0ac4076487dc43a04ac0abc0070881c66070e01c61070bc1c3b06fd41c27070a19fc1bfa06fec1ae46ab06ed9ab07ec1aec4ff0ee2f20627be7ef76606b8ddac76f22b706381fedf95fa8036e5501141a6f3273665ad4bc75ba43a041bb50668018ba0ba4328061ee90e8176067532b33c3332f7334335001bfd071841c3c070881c360708c1c2a06fc1d06fd422b27e57b36ed7f60e976176667a06ec4187d06dddfd41b763634b8362001c2106ff01c3b071801c6106fbc1ba2070fc1c2206fe81c35070a5c1f50e806ee59e41bb04a306ccc1b7c06dec18929c1a3e068fc1ae64f906af81bf47e15e476d5e51321d2b1a4b8653a03e58a81ab806827bb9ca42a05ec436e48601b9ca75a05f85d52982c1219540a04006fd01bf6070d41c32070ec1be906fec1c2f0708c1bfc06fb967bb5bf1ef47d068e16f8cb83899cc1b2d06ba01b6206d901a39061f01a2706f8434e27b40f30095312041ab1274001bf2070dc1c3806de81c2106fe41bfa06fd01c33070c01c3906f9c1c2d0e06711ed47b06cac1ae606d801b6251ee4cca73109042e9cca0106af13bc1ab406d840329d0c11e006fa41877068899e81bae06e941b7106dc1747c068cd6e849c4a06d56e41a342e4101aad0d93218049bc3a803654d01128001bec070901c3106fb81c2d06fec1c32070cc1be106dd01bf406fcc1bf20709c79c1ab84eb067902e81bab66b06e891d41b2506db81b6d511e41a301241251b139eac1a312690e106f981af8732c61b041a3e00c753506e7b1ce8126c1240eb952804389ec80070941be706ffc1c2c06fa41c28070b41c2e06ef01bef06fb81c2206dbc1bf606fb47881ab34e66720b506e999981b7d47006c801b6906da0f474068ac1be15b20ff1201ad066fc6b097a6068b09902f0bc1ce9cb41be206aec1b3506cdc1b3806cec1aab009731204ab9e983986dc50eca988051dc186d7c1a3a0973218041af0068dc99c6c82ea54a010fe7f90bd001bfd06fa41bea1bd06ab93841aa6ecaf64b051fee7290e8156e001be106fb81c24070801be606fe41be7070941bb41ba06aad2f98f81b75068c01aa306ee81b6e06dbc187c0669c1b765ae066a01801aeb6018b3069d860c1961541ac1a6b121987c63b04187d2ed06a844dc006efc1bfb070901c2206ef41bfe06f901bf706ec81b6506fe41be506ee019a506db41b7406699e06ba45d81b6e06db16069801baa062c446777e50ef069ec1a73062ec183f069d06e11999814e41a2106dc18f02ac1af606ac41b2b06edc197141ad01b35061cc186106b9818e306ab01ab25697edb8ca73a05cc6982c1001be806f801bbc06fa41c20070841bfb06ffc1baf06d881bf606f841be206ee81bf406da81b6b06da53068f41ba706dc41bb50668819a36c1ae61b50a806de58e41b7046306bcc1b3c06cec036a60014666780ea670d95e64b041a2906a912dc1875681a2a067f01b6b06ec8183a064bc95f238193a2dabc1b30061b8183c06b8418be06a9c18387e8203d83b25d60100dc956065f2992810dc531805581589086982c152653ca42a0418b0069c019fe001bb106ee01b3906ee41bf206fd81ba606fac1b6106da01bac065e4197a481abd068886b01a7d4b0061b930688f6df98ec15ea181932) (cond (Nat.blt j 13) 0x41ebc074e4007b9ccbc007b980261d4c1001eaa0da965804007aa02ea59601001ea600a965404007aa0035d9501001ea60da765804007ac3fb729241001eaefedc64904007994998007a8c032d91c1001ea100cb64304007a9c1d7e001e3f230001e7f238001e7e07a908d00079f4032591c1001e7b00c964304007a93fae59241001ea2078d81e39001ea1079ec8e8007a801e7a067c40079fc02e591c1001e7d065dc0079f08b00079f4026190c1001e6a00c7643040079d802dd90c1001e79079bf2e5d9241001e77ca97649040079d4025d91c1001e73073880079d0196e001e73ba87649040079c41e70c987649040079bc021d90c1001dfbfedb5490400798018ff001df8070940078f81b2b001df6076d80078bc1bae001e2eeda7549040078b0de80078ac1bfd001e2a078d818ed001e29071f80078a01a36001e27ba97549040078941daa001e24ba87549040078e41e22c987549040078801920001dfefec6549040077f01e2a074e40077ec1de2edb6549040077e41b7c001df40086546040078881977001dff066dc0078b0196c001df10d96538040077bc18ec001dee0096532040077c001d94d81001dee00765320401bd0fe64380401bb0fc64380401b90ec64380401b700c64300401b5066c801b4067f401b30ba64380401b10d964380401af074e801ae066b801ad0d764380401ab063ec01aa0076432040076d801d50dc1001dbf06b880076f19800076ec1af1001dbc22a001dbb06efc0074a02a614a01001dbf076e45c00076e11fc0076f41db7cb96329040076d72e54ca41001da80765328040177063ec017606cbc0076e41dafcb97619040076cc1dadcb96419040076801d94c601001daf076a51f00076872d948641001d6b127001d6a0769bb7108641001d68dca4219040075981da1061b80075953f40075901ba9001d63fc64219040075841d75cb64219040074ff29908641001d71cb63219040074ec010c8481001d2e37d001d746e4001d2c47e001d77074ac1ce6001d76378001d79075bd9d00075e01ce4001d6efedc40904007497fb6d0241001d6a060b80074892900075a3b7190241001cffedb6409040075a41d63061880075b81d6d562001d61471001d33fc65409040074c41d37cb65409040074bc019500c1001d60074e93f00074e52f40073fc1d39edc4309040073ebfb108241001cf8074d7b7108241001cf6373001cf5fe64209040073cfa9908241001d33074b5ffc0074b32e544241001d23cb65109040073c7fb104241001cef0749d3c80073bb72904241001ceccba4109040073a81d215be001ce95f8001ce806df400739ff1904241001ce5065d00073901cf4062f400738c192b001ce242c001ce1073f818bd001ce00064105040072f81874001ce1073d14a40073832dcc4241001cbec973109040072f01cfa9873109040072e801cc40c1001cb8fc63109040072d81ce237c001cb50063103040072cdedc0072caa54c4241001cb00053103040072b819e7001cad072b01b61001cac072ac1fc0072ac1caa063940072a81ca9dc43109040072a01ca7327001ca70729818fb001ca607294ec40072941ca4c9431090400728c1ca27b8001c7afc42109040071e32d084241001c76ca42109040071d325084241001c72e642109040071c319084241001c760032107040071d19f00071cd3b80072801ca6072c01cab071c81c7106b072901bf2071a81c3f072941be776937d06d7a47a577269ea51b419b27af2d65d856907189454183778cb01a7b29ffc3658c601009631205d658c6817aed96ec4b041826060c418bbfec421904b3bcb93c42b04b519320a058ca902c1001881ca2071f01c69071a01be9071ec1bbe7603740647a0283062d8c8c1a727f67a8001afe7a9068881ab3001c340719c53b619d900071881c6d07195f071fc1c79072901c72071e01be6070cc1c661ddf51841b7e (cond (Nat.blt j 14) 0x44081eb1062901e270e10ce980078a418e30789418f8a5dc43a043a908c0a7db93a04193c06d9c1e2207ab41e26010dc193906ab10c81aa8064ec1e2200aa8abcf889e9de1dde1f6d8e81076b06b43a81bcee402672ed4a1859631a0418790da851805ec000a2e5c8c00a2e028260028b7edbfc6b0400a3dbb27f1ac1002925a87fc6b0400a2c76ebb1ac10028fb0a2bc1d770028f70a2bb6e3b1ac10028f70a2b0196e0028fb5ef0028fcd87ec6b0400a3a428efdc9ea6b0400a3c828a6079dc00a3d5bac00a3daa1f71ac10028f2a97db6b0400a3c028e606ff800a1fd29c00a3a929400a1f5ed000a1f36dbb12c10028e606f8400a1e76dba92c1002877774002876079a400a398282d0028e60629000a2b69d7712c10028ab875dc4b0400a3861db6d2c10028b90a2cd1c400a2e028b206dd800a2c5f8000a2925d7292c10028a10a29ed97292c10028ac068f000a2d81d380028aa070e400a1f41c6300287c073d400a1ec1d2c0028b27be0028797e20028786b100287707df800a1da1d6992c10028740a2ac1ffb0028a0dcae43b0400a0df6e790ec1002835db7e43b0400a1eb71b90ec1002877b95c63b0400a1d41bba00287a0a1d01b7800287342300286bb65c43b0400a1f0287b060b800a1e81b7200286eb95c42b0400a196d9710ac100286a3ec002862b63c42b0400a1cc28720629400a1c41aa5002865b97c41b0400a1a42863b96c41b0400a186e57106c100283f060a800a1a61d6506c10028620a0f2e5b102c1002827731b40b0400a0b10a000a0813a000a08d184007fe91a000a0864c6902c1001fff06bf0007ff94c6902c100283a073cc00a0881e6e002838871960b04007fe01d72001ff707da8007fb969c007fd41af0001ff4731940b04007fa41ff9542760b04007fb01ff70628c007fbc1fb4001fee075e0007ff76bae6281001f6b07fff73aa6281001f6907ed81eb0001fb5075b000a099cb000a0961f729a81001fb1dbea95a04007ebf6fa61681001fe406b98007fe25aea5281001ff0b9ca63a04007fbae7294e81001fecb9c653a04007fa8fc003afbac643a0403ad07f9c1b6800eb01bf200eae9f190e81001fe996ba43a0403a7a8b643a0403a56a700e9296d90e8100e8a16d90e8100e801d3d00dfe56990e8100df4dc0037c06bcc007e981fe077900de81fbf071bc037907dc4037807bd0007ec6e7194a81001fafb9ca32a04007eb6e718ca81001f7c07eda1e594a81001f7a6f1001fb3731001fb2879532a04007dd9ca594681001fae069b0007eb61e54c681001f6d4bf001f6c521001f6b319640a04007da4c6550281001f67319520a04007d941b6c001f64073c4007ddc03fb7141001f7500fedc104007cb003fb6d41001f6f07cac007dc003b728c1001f2707bc4007dac1eeb001f6a074c0007c901ee7001f680dcba9804007d9c1d36001f6506b80007d881d6d001f6107c80007d801af7001f3f7b3001eae073ac007ab41e6b001eac57a001eab00da98404007aa4036a6081001ea733b001ea607090007a941b72001f367f9001f36060b4007cd0372e1e01001f3e00d987504007cf0e840079f402a61d81001f2700fcb6504007c953fc007cb14b0007c9403f25941001f2300ec96504007cb01ee0571001f2b00db96504007ca41f237b9001f23077fc007bf0032a59c1001eb9079b8007c917b4007c8c1a2d001eff07ad95ac007c801eb553b001efb076d0007acc1e2e001f22fed976904007c801ef7076dc007bfc1eaf079a4007bf81ef4fcb976904007bf3faa5da41001efa078ac007be7f2a5da41001ef70689c007bd819ff001ef500a976304007bcc02a5d841001ef307ba01e74001ef207a801dbb001ef1079c4007bc01831001ee2068d4007b841ba5001ebe069940078b41da8001e2c00a9852040 0x42891e53ccbe03dc3c41cf45304217819a97391b1066077f0186107fa5dcc1fe8001a018ac147f83f53d4b6c9e54e4cd09b81a2126c260069ccce53e85850bd5905a52bd1b4a111e0efd3c83dbfb18ca4152e3ea85d963a0428305336c1fe6736077e401c19418a90fed8780475c9987e8cd53d84f50ad5803e53c52accc11a41ef0376141fe453107e382a8183c00da850052dc183a00da877040258c441060c0192007f007d83d53b434c9c54c4180cc53c84e4dc8cb01d6706edc1cb0077cc1cac6f1007d43d13b02489c14c0cac995f067e0cc13c44e0dc41d66381cb052606ed81caf077c93a41cab6f001e1f432a262236069a4c88cbd3c04dc98c282d0f44ed07ba89b8aa46d07072e4c850313a14dcb43e071ac5fc20628418a2060d94b41eb2141caf00361d460106f8548a1ee98e81171007c10fccad0854d949cc988f88c81a6526a20ff04e54c13904bd5a03c11e8032904c12a4072d0bf08f8036ea1c123e6019f136a074fc187d060c2176e4e81062893e84d58ca906c10db75180418f6007a8c814a824be12956252d0ea4e319423822c068fcbe0c953984b48e428233fb530366074ed1ed0e43d958d5948941ca406ee41fb4072941877521061e0183b061e401e90e94e214bfc8e53067b0c913944b08e028223fa52f365074e91e8c950e02ec2e53e82e13dc3658ca010f45615634b1223072881bb707ecb63ae5e814fe061d6176d8e810048c6d12e42d001e42fa2343819e72ff4e01271263f512f4752f6072801ca12bd1d0f0efc48829d8c2010664b70b5072e13d026fd285d41beb0779818ed07780196d2b007eb41fac07285cdc043c33e0a3d828f50a3d01823a76dc4b041ba23e307eac196b0762108041e713e9a5d962a0401be071ec82f94ba1212f422d07fdcfbd4911bcbe90b41eb433a070fc1f614a74a84631028f20a3c0036ea0017fe06a76306df81df707e9c1c754b10ada5db63a041841e6907bd01e6d006ec1c78061d49070f0ad0bc41c772f64b70fe3ec52146c42a3370d2bc2b76a7b12c1145b01db7063901fa42a74f1071e01af8006e4bbc89c7ec1a2e2e74284fc06dcc19702ba7f7cba7649047cc01b72f24b30fa2ed22607fc0bb90981ead3331f72eb789daeb97a05ed5fd054a906dc020f41000b52b822e22f26a068fca96490402e9071bc1c7006aa8186d00ba5ec42c828003f29141edafb9b0418caa48a81c6d00cac6bcb941d2007a94ff8b98ba92ac3c87f81fe8596c4bacad8f813d5108fa4a741de90719d3f5290007a906b8ff4b94ba52a83c4b907f41fe754ba8ad4ca836d8ca0147609d7af0eb7ee4270779d3ec01ac2e74a80ee0d7632804ef13c43b8b9cac81ea13fa2e22e11fa07f91234d902a92887c08948fc7210f0af4307dd53911f803f191410772ddddde000799c18af0719039d1f0193307607dca9b6d0e8185a632a0403221a62bc7e77a833f0a547d1eb22023aa65b43b043b69960127200da76104af8ed13a51fc398afcaa81e793f22ba1f207ef0a14df8018c85413bc4ef092e4607ca47b81c3f00684af10c81f6b4ba76f362ed7fc6b0519c01e41f92ba47b0e107e4763b02b52fb0763218041fb23790defde82a16d0ec107c907a41c3a0018a5069c81db64ac73b0e8465a7db63a041b6d006d4484b903c1dfcefddf81c80181db30e5))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4006afc2d0506742936a17d1a119a80ec419701d6855fcafc9c0365cca010600630a582a5ed92c14f45750a3c428f40a3c800b108191099f14be003b133807c9800a3f41b3006ae81882bc5e05f0eb01df80d97418041e4193100c94cd0181089b381daeec6fe4b04e5ac5aa0a3ac1d6e1402ea5c413744aa3a807df4ad81fe80a3ac20a2801f7e07fa5eb404b7219640a041a18d006cac81ea73a03203a34b53f13fd0a8060801d6d07f9828b41f10a2d81df107bfc1db21e97b9a5b932a0616e4ca8107d8ce888619028107fa41fe40db821804192e318ca810154772f933e3610a3c01b234af2ac3f70a2373073c8292f00a9754041f2e7f94f107e881ba423d0628cb07b9c1d6637a0a7981d6b0a784e8122ac24ffec6419041da1fec642905ce59028107ef15f828aa539642a041fba5e00718c28ab0a1c8869cc28107eec36e886016eeb18ca81009b89c9ee8029cc48100a46c2ee33307736807c901f7800cba77041ce64e623233506de4292333606a852d428e406bdcfad1c0af55872e99024100b7535044fec6409049a018ec15ed0ac48881ae536c00a5312041d3c7bb2790a2c8046613d13ada9ec6b04db429b027b6e80a7840264063a1fadef4006e4e947f4733b03a92e846d36b2ea076dc1e7f2bc2f63bd16606bbd19cad428ad70f1b7074c01d330633606e7074fffb2992412f100ca977069d710ec1101a7a1568cc9d90281859732a04283e07e9c286076b32e2e12ef074c803ab3b037b0e013e3392e7061cc03a94e2076c0ed8ab86c0025cc501217640a04025c84015ef074a4cd81d352bf3617c1b7b3d1c8af8ac81ae513c3ab56c1b23b7063a84c51f030f30a29298f10ac17419242bb37c074b0ba4007e981fa1273ec6f43b0404bb0603a2076a4ebca9d1b90dce9d5a06b8af05acea0eccd8d3995814fc4f8ae7adbf12c11d5a819f50ee466101a6e063955f00365d481255e018e0464533062bf5fad8e8100de82fc3a56d84d43b5cc6010a1a5cf6d0a8100ddd4e02f14e52fc764dec1da23a84303a04761b016453c46a0a646e0c3984c82d018322b80619c1833a96dc4b041f7607fa8282d00df91d06b82911b0dd41d3833a065b52c8de41da03a627e16253a16353c2b353f3aa468069982977062f55d018e00d97318041f74063a4282b13185d962a04aec18efa97b43b0448828e1070bc29d9a004384cdd41d7c3a20a1c92b89e9184de94ec6851c06a8abcdc4e99190cd8acc64b953300dc64506a5f712c112f1257a91ef079dc1f6f5ab06980296f56e0819e707e07bb91981fc00bf07ba90de97658e8100dc0aa41f8ab90cce075dcdf4286d4a9537640a049d0ad50b0a9cfc87a8dd45d81cef073ca0a5cc6811220ffdb6fe4b04f814a45c050a5f0286b069dda8c1bbc17216e0ea2dcca8107bf41a200c8dd6d40073d15b01ffe23a5b4219530a0403693244a2075c0dd89b85c2165cc6811315293e20098531042d45c02a144201075cd45d90281009751204022d07c8d1f0da0d8c4b10f94a52f89ed4915cc5c09bc1aa233b077681a89e4e105ad5c1864ab818ba07fdc361d42016cb759630a0419354f7067b92c0293e0a4f42cc036552616c43b1751295214bb4793a64a44fe0fc06400d875204361d4a01061f81ff21c19321ba0a4ec293a181a35dbb12c10a7632806975d8e81a5d762a041eb207ad41f3c00ce49cc1a264f753433f0f333e43416e4b44723f023e0620a500db6a1ed0ec123c06fc002200ff4f735d27b53b33627006a0688cced3f058c5890c45ad2c4cc87062b834783fb13ea96b43b05d 0x41bee548d81d730778d8a81b7510b66b00ec4320403fb11410149c1b72488ccf901c01a350a28c1bd9941ea452a3735202775e7072b81c43a1cca010a5e01f2222e0a5d83ea0ca013a1a8b653a04efc1e303ed242e994e01ca6510905946902c1328068c800720a6c41be42c8b0ef48bd5b829662af2a15be32028036e1c0187db95a049e8ab0de01aa10a5b81a7fa87b65b04ee01ab6ebf1ac15b587ba65a04c86902c1a65c43b0594e902c132013427a6e636a001a429a806eec293d2784a21fd00fec630488c88852355ef5b42b94e906af4a8c5b0b2a4064f41a7b0a9e01b2806e90736f0a1f58cb106c1077caa3f18e81603ea14a01077b4a0019029382735b02b54e55602a106ae429a306ed89fd3a7db65a0459c2a7306c8c627f064e0236a0a1e01dee541deb1080018829360087527045077a436a14a01007521004401e53a0a4c89b56a8bb0d981a6f0d8721804070293026b2396325385a82ea4bf277143614c601066a46f028bf07784e90ed579c1df5952a41b061eea568103617b12c1d8ec95a056f654b106c1013509bc1dfb007532604ed0ee01f794264ac06cf92c4db0ef079479c1d2a075e9784952f0a49c9c12d098a1f6d9681edfc98a055f43b61ca013375670a1941dbb852941b045e03b614a011bf1661c1b69377064aaa36d96814ac0eda87804000532150419e60a0d17d81e35324115e0021cc9015ae0a4a4ccc292700837f0c28fc0a3f428324b90db6538041de157807ac4018df4da88d41de007680b88032ea1c10dca8780400d2dc0093bc00f20a54674ff1cd98fbcdb81e3b2fd06c854845070bc1dbd0c186a086cd3856d428300a4d028e7077a01aa823b0020c40f118d941e3a0a44665b11740a4cd7c01de723a00536436c06bfc24210f0078e47a0e8cdd4ee878cefcdbc6bc18fb3763e10020ef0600a24644e910d8cdac1afe3b206fb16b41e382e622106cfddc000ee0cd881e3753d2aa36a06bf428518d3a0ec41beb47146b079e1f57a3eb2f96250a4b8292d6212e522000b95300418f0001fd1853992fc3b033343a43b2ed9fc6b04fa01e347a52f61fd065b96ad4ad90a4a8292d0a4ac00ea6c1f50fd03703e82f50c6d86cdc1b1078cd6d52ec78836dcca0152d5ae0a4ac29280a4a4007b38f98bcd0f5384db8eb4ce43a029e20a4d81b694f56ec101d81a41de907ca1d06a32f5e85e60a49c282507fb769f90ec10a49c23b01b90a388283507ff4d9028252eb62a0a2f1080282c0a0982828001e50eccb43981e2f746f88bc28bb0b10a0901eef2ee07c07a06be8007843a06bc01c215240a4cc1b660e52bc081e2e066841b350789c7dca85d999d42925063a000774394be0e43ad5311b60a7e4353407ba8a80da02a346f73b0097ec29242790a48d5cd5c4ba4798aadde01e6e00ebc1d90e12f12f429f807ba4da0e9c38c02e5d50127e0a8c8283006ffc1dad152c8b98b9d4b41ff80a494aa56cc9a81b30079b25c6982c1b5ca73a0428b552b971a053840076a53ad0cc032990c15a107ffc1ffb6200a2c83298ca0107fec1ffd001b90c01ae606fdd3e8292906cf0b942eda3b633321afcb3f12bb2b81ce914a01f2e52b07bd89dcb98606fe01f740caf41eba008731204ed8ec8ac81e6c012f14a56a89b09a81daf85b973a04ed028fa06c995dc1f757a31eb078b46ec1f2652b871a04a80dfd2e41e61076cc00692e152352627242b5ed07dc09ac28f5070d158c6e46e09fdda81e6000ab0fac1ae00684e20b5077f8197106c9479cad1cd81b225ec) (cond (Nat.blt j 18) 0x42aee37c00fa41932064d41ab3433004844881c2d5a03cc9d4c57a4cc429f6396f12ac2a61071d003fb19c10dac4bd02a734ea0a2d1bbc286763f0a2d84078f0fa97c0e882a217271467f80a7fc1c790abc179cff15e98c20ae506817fc0a3917c81e2332646907db4ed029ed4b01a3077e400fe0ff314b8cb82a714e80a2c9bb42865070a95f4c9179829f32d8f428b4328751a041e393e75ed5ef37f0a7f9c90014c80c1752960b05fcc29fa532960b05784fd8c8d4894dc2a2e07c9028be0a7d9cad9068107b855b028be0a7c832a5ca0100a9722057a8df2df254e811bf4a74a40dca728045bd0fc0077b01f206a306ac400f40a0e939d5b53e5ba01889a1b91b0a8cc1c6635b8cc66052d52c5274ff6a25a146007cb01e3b06fb418c38885f00a7a01b690b13a22e167b3601c3079fc1e7e08cc0ff01b250a7c800f343f079ec29e757406da02a320719429019e806c987dc2e02b230b406ecc00f263e3a02ef6e852543e0a8c41c6447e32d06de829277383f906d801ea776a0c3b50ed5c41b2206c841b63217530a041b220ac8599c1b24010f01b3e4fa6370a40799029429829dc86502c147d0b34650a02ff32b3ef1b976b00cac1d230a0e01a2b0cbec280be01fd0dcca83a41aff4f86350a7b028828c290294e906e0bf9da8fb800ec0ed154959ec283356652007c95c07cec3d95e81be6078d18e5980ba949940a8b01c3f6d9f81bf856b0e40a3dc38c29ed6b957e3e75742ba07abc1d220087326059cc1a2a0a7a87ec1c283f6077fc65109050d1007a956f5189cae906814f4631076078003a03a5723d402a28070ec03fb11c16b76790a0b95841bf356652e5222f73e35ae759641a040259050107b8429f9328641a0429b90a8dc1f2306ffc1eac0a3bd2b81e202d88c9fcbdd4e0d995a459002e4c90107dc429e497c653a06e3194e81519640a0402e5c8010a6e2a6e5ca8107d9d6b96c51bc02a4c80153082b951a06df194e81064a418ef0a28109469000ba0bb2ea0a6bced8282153406f994e41e2207b981f65629002e8866b0a0814cd18d2f01ef20788432e93b50a6b828e407d9037194e01628002dc2e1395abd1841daf66607ff94c41ef01c2981dff46b3f1188b1aa0bcd9a52ac1be35366244f14ec2214e34bc2690ae0b15b40a6b01b2d421066d0bd4d981d94dc3b69c6010eda728042ac02a1c48100a8722042a0f80eec2af667a67b0a3a47b18d81e3f078f81e3c0a7078e819b6002c82cd2e1a9d381aa81ff94a652c06ef94c50e0a418813fd3f53e53c54f53ad3992fd9841eeb077e82b24732941b041c240a05da6296a36a25ae0a6981b270d7532804a989f8cfca9d2b4035d90c114f27a0a01fced6fc4b05976d0e81066a4284ff83b594a0106cd0b167078e01be83695b40a10a2021650ca8107d06cc81e36002a42a81ff052306ed54a19858f99918f4031904c12b856f56962b2636320a5f4361d4e010ab94283b23a06f88fcc19e667607acc2ab962b2a612a0da95180403729141a95b64b04cecff18ed85670028c29168d0a52a59e12c59ec1fea4774fd06ebd48829b7072079ac95fb67567406cac1e76078bc8f8fbc1d7b077acf8d8c81bf6301d9680297806be549549cacc9f09e97c12f4cc89c4326e0741f00750773f43a885db43a044f56a81bbe33f077078009fd9e01e7423d078a88f0fb52bc03b251414a66756781a50aac41ac1b610670fd85280418419ee072ec88403f6a101dbafc4b076a7f12c13e63f4473078dc007b07c0798d4a81a92859c12a59cc1fe246f4f506e9d3e81a429bb (cond (Nat.blt j 19) 0x55a13c01cff4f6093f53f81aa9072a41cad36b22c5b43b047b07fdc1cb40061ac1d4907cd5993c98a0025d4c8107ed98e01baf4354374f436f3726f36f54733b0479073b20e550a81329541a04296b00356c0025260069828ec5790a17ae07cbc1cd6cd6ade99e881f2d06a6f25bb5b94f14e5073e16c4657e6375a0337434069e42b7506ed02be86a04625fd7fb0738c1f2a0a0845ec02ea1541063c42a30daecb5a07697b12c1b53c42b05aac01a10656ed0a39d5d01f01f2a7a906e5ae7a107ca1699df5dd5438347b0a5f50bc207b895b53a818ed6200a8b1c00191bb0247a42e07d896cd3ad2fc1cf25ab07b7a837d77e4ec4f72e95aa069005fcc4f006307d841e9e9cdf1df56c93adbac1f2806dac1b740c1a50b401d4c4810adb41e6a5fd1323764e75a8770179001e02a7c293b81b720615b04e906da53b41f3f4e84bc073bd3a9e958b026f67777ab2e9071f4017c0605af62e07e9dba01dde9028e25f507ed12881c630097323053992e81ced5a607b898a1ad00310c941973c42b04ef0ef8eeaa3b25e8107eac025d4841839521a052ac3aa0c6010a4c0480dfd2f85c15fdaf04a5d005c85d01bcbd19b07009630604f9828b95ec5d6981fab5ab7216bf77b28036a594122c45ad02ba30ae881ab00aebcf8c30a2a42a710075310051dcffc1c3862306da01f7c3b2005c145a36bc06b778755f5dc01ef946a3b906f901e3f009320404be0ed0016e0a2d179d25a10db971805ae55801a01ef6775695e9db41ef4572769761492c539138c032a51c176a07c994e12d418b8351989a41be058fe82bae0a7dc03699501286eda9649048904fdbcc1ca73b86640095310051d81f7c0a8710804eb5c64c8281012dc036a55010da871806a56d0ec147000607c91d76a6bd73c1fcda6fc4b052c00160152dc407be92a52e028a65b957307de0025901c13e75ec3e66ab69d9cc56473b0a1d82a3e5be069f51969ced0ac10acb41c65069e4fb110e91f83a16b9004f5876529d8428a35b65a34380a8f02a3a0a5901f754754e62f70a9f06f01caf01776425d813b02a35090dc2a390a8ec013b47d5214f10a7856c0036a5c014b64ea0a8ccef82a3255d8828a05b36a656d3372a307bf12981fa87380a9e41c3a564060e41cac5650cefcfa01f655e94340e67680a8e598c1be046024dfcdeda841f6d46f652a40b0401380a9dc1caa0a1f94ad307b85d80556573807afd8f02b270fe653a42b056e83ac036e1c8107aac8e918c4804858fe54f10ac1004cc4d0f73c0a1e96b41c3f5b256336342f5fa0aa982b230a8cc44e40a8b41af60a8c57d9cd99c57b0c981c643ae87ba42a05cee90a810a7fced8f981831004c435605f7301eba7390a1dd2a01e72074e0ec8edd4ea50a8138012f53e33e0adb14d97bd7d428755a84a747833a0a480036a5d010cebd9b59b3b6a58241668069ac2b3e004b075333fa0a3b828724ff53b42833b0a9f93d41fac0c87538053cc2b687335a4064881a6915cb60f190a8183b642a043720c6015b443f078f4012612709cbd994eb54d8cd82af63ac52e3f50a3a4286d4fa4230a9e53c01fa7070c9694cb0be8192f064c01e3c5b3004944981c315a40a1b1353552d5e232b3355ed5ec0a7e82a780ad8c28b94ef6f4492bd990ba42a653a70a2ec1c780a898907984fbd7d486e06bb064f979d7a01862532a61b04408347d46e3303f30a3d81c2d063f428e932b0a2f004b4661 0x10020d80adb80082fc1bc2d83201d818c1994541cc68001445760040c254c86010034529c0101c5c13400506d0601fa00606c47200606106b87ca65a0401900d8710804011c07ee000da0dc871804008a56c0023d2f000984fd004502870009060ac028182d00a592d40282d0d972a41b0402829cdc002c2c46971a40b04028f7f72bf92c1008346b401cc7770062dee8014a73b00406090010f07dd000ce0e000942800863d0084ba0074bb007098c001d5f00201a802a54dc100743200707d67c00607c42d00507b67b00467800606207be00147f42bec0041fc097531804009bf8079f8c30804a62800c18418819c7dc1c8456d6725b7481ace9cff81cf72763b5002531014b81d670acd00534063e0473c27300dca6504eb4ef1ad01ffe0a0b0029900c167006ec4fc00712e425ab3ba07ff0282472d3f6468524007bc7c01ac2bf60ab999b8ff0fd42a2307fececc01ef06a09595590362b5fe4b75275200a0895e16a4ec82b2e0ab9429f60758429f2063cc0069796b8837e01c52d094ec18f10acc41d3f01563c0d8953f4273246a4ad07ffcb5a6007adcf9e8d395b9c33b4102ae16743ea3ac07fd007a2342b29074f0b3ba7bf115814fc7063b8f9c032991c14ae4fa0ca6538041ffb6713ab0110621e7542b26074e41ce762966200ca975053f9a0a6f0e929f194e8166900d1c2b23074d9df053b176b52463472a063a1189294357e62442e07fdd3f0025cc401007892742ab83ee5ec16e66b3a507fd41ffa43d00a9735040286fc781b0c2aff074c81ce05f676e4ba6bc56a5631ba1283e166437e065ad463e63963b07fe01f275366ec973a42b042abe1b500e64db97895f86e14d0efd6f8018d62e0075c02a5d5c10065402a5d1c100463000452a0041b60a8f000c6d01ce90033d5cc00cc5690024f40025280022d5c80246bca5274f84f54f21f662e5f762b074855a95a42b7e0c19ac4fc0939d0f4183d07f891c98d58ccdccdb53fc1caf06aac01ae254987d55a13ed8ed3d18a8365d4e01)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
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
        exists_eq_left, v308, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert x15
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 1 3 4 <;> decide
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
