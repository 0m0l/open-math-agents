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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x49848fc9987e48c88a80372e58100db96507b72592411faedb643904c1ea16d92c11ed130003e1b105007f87f48e029d90a96318043d990a85218044faa2e5d681ecba96904372ea201008c08f458c7b07f87f07e07dc8c87f7fa990e411b01b1edb97690402e6148100eba910432ea62010dba9880419c48848c4ba16e5d28185ba64a0616ea5281edb9549041afb2e98241ecba619041fa50a986c10094320042ea4ca01931a60b04c0875218047fe63209042fdd658ca810797c18019e5e98ca810630af0b97218046217430a04c007f07ec7982bd575b932a05fcbea97a072df992c10600a9008887887dc6f47a84f54852931b04021d49812e54a986c100b9522041932d7992c10a6fe64309041801a90975a64b048550c2810ea97280421c84201729631a0401eb1b11ec0ea9528054529631a05a614ae4c681cb9e63b0401f11b91e81b21e61ac009760304025d8cc10075431045d82945dc2e5d4a010ea97580402e5d48100b9754043fb2e201008542404372dd6010b95428050954a63b065d298ec1dcea95a072faa56810b974280437150a01427631a05085d82c1fe6310904ccb7e63b04372d4a0154c973a054adcc681731960b040178fea630907fa98c641ecba6390549d8c6810a30852108050858c2c10069468c6b05e05c44fc2d869c6c05c02984a45805844844a058b6e7a9ac11211621220fe06b00fdba40403f7290100edca10470fea9880403b2a4c1dbea98a07abf71a8100ca982042844f438c1f84cc1c9e005ec5e46886985dc5b859c6a059469c4d458c5985f44d84dc3dc3e03e44e04e43d83f83fc1f018c2b803b2a5c10bf0e113100dc965044eadd7192c10fdb75805906d1290bd079edca549042f83881ec2fc3901f401d0c8010b87528042e1d0a010b87328061d258ec10b743180438b6df992c10b852180403990d4120600dba91042ac1a82c21ea58e8100ca850042dc2803f7216010bd0a40bf0a50e1001e45bc4c85a84c04d0e00ba962045181c070b40740bb108005985905b44805c41dc4c84c05a04b84844883a43a81e4b00a974504bea94219061650ca81859632a07b7250e410aeb5c942a042d0013216a0700f20f4b8c975a041f02e150a01643c72ea5da410ba985804016613a13816112606b1651281670f412d0f50f60b60b70b80f70b50bd0be0fdcb7804b381a43ea196010e700a8761043907edba769044cb7543905100ba756041c8013e06413313113a12613f1600fe0ed1350ff0ee0ef0f00ae0630e20680fda858042d82fc3f6ea20100db963043f6a620100da967043b3b6990e41eda9769043b02150c601095431804d23b6a552410680ea0eb0fba95806ebf71a810ba64280400f80bf54a963a042dc18cc0048c4844a83d84bd40bd1301250ee0e900a9852042f42f82fc1f76e7b5ac10a40fdcb88053b85c64b0616a592810b2a85c64b043f6e16016c1883f72a201edb8769042ea5d601edca969042e1d4601759631a05d650c681b5ca94a07b58c4241a94d63b0400fa0f10ef0f80e4000003f042a83f43ec2e02f03f02ec3c82ac2b01b01b41b82b41ac1cc02618cc10730fdcb580403f6a0810a6eda8769042ea1d6010a875280402a1d48100a87540402ea6101ba8c64b041d82a10c601783f6e96010ba542807b6ea5a41edba869076eba62c1dbaec9b0552a18e810a9632807b261da410b54318043f726201b5c984a041c210a586c1984e63b07a610c241b5c974a0798c84241742961b042a1d0a01e9874390429d0c201527431a06e9f192c10b52108043ee9d601b5c842a06ebf72281edc84390400af0a80a60620b50b407307b0aa0b306306424a2cc65a6dc75e7c18000730710a70a50ae0b30610b407207a0a90b2062063064875964b07b6e58641009761305509d86c100543200421d4ca0100edb9507b661da41edb9639043f72ea010feda58043fb69e010feda880403b6e94100dba5204036e9c8100dba82072e9d4e41cba87690402a1d5810fa8758042a150a012ae97192c10a5431805d5258ec1854963b06eb25d6810fd985807b725da4100fdc9404007106806606f000009f0520694c03f72d010fdb98807b6e59241096431804026190c1db9ec6b07b7190e41ec6421906a3f71a810a864280401000002fc10032107040105004321004000000ff04000033c100432170400dc00986530400d84b2e5952410000003bc1000002f0401d950810075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x41ac6e41b87d47ac8c07b0c147b47bd4ae1c6810073103061c6582c100de8e8cd90dacdfcde4d8ce90e941accd88b01b0bd4bd9d787d003b2d5411a6cbe985a04af3fa61da41954e63b0715398ec1dcfe95a046f8037837233c3710600653250be2b71c680788037b36c37237d37737136337c2a133c33b3700632eb50a0f81fd315587b02e8c9df06406226f00ba8530616a6128127132200cba8404ad8acc4e850b85208047fc02e14881752960b04af06ec9c8ad9100dacccccbcdd8dc0da8cf0da49e8cc4cd0dd4cd4dd09a1c2e400b8750046b4372e160100ecb85072faa62810ed5c68592e22e32e42e50790b853180492878132233ff98c864136a1798ec1cb8e64b045a82e10c6011f11211f00eb1eedcfea8a04ab438c2ea5d20100da0ce4d90cf8cfccec9b8c9ccf4ca0ca4c97fb2e5a4100fedc5046dc294e2f928f404b42904c521bc2a917a17c1e71a0243f48f84a44a098faa5d0e41a97e64b04aaf993f8ec1fe642190459e16590a811b0fe32109044eaa5f8cac113800ce8cd0cf8cc4990be4497b2e58e4116f1c3a89b002ea5cc1086803e86a802fc2fa32333c2f633733133b330ecb9609045afb2e592412a9ecb961904aa8aacab0ab41841941a3b2e5da4107c1a017c06d85b732a045f03d85f8032832a2e43352f632632c2fd33623b2f40731ab0a716d0ef2a50ad2a72a82a92aa0ed0fb1a60740fc6da12a0f30c1c19083d403362f53342e332723a32532b2fc2f33293352f40720ee2a40a616c1aa1a5073644a5d650ca810fa0eb0f90ab2a52a62a72a8643c41b9700a8750043fa9d6010bd2e41ba0fc2742ba2b80ab22d0ac0dc87580616d0ca8185b742a072d398ec112ba5dcb4a04a9880da8758049bc6c321f992c10a74318076bfb2281da7e64b043f69d60100be8b940372dd010dc742806a1f2d2c14d41e6a74e63b071d398ec10da7428076bfb1e8100bb8bd0bc82dc2d02a038002bc2f82ef2ab2fc2bd2bb2ed2f32e42fd2f12b70b626c07426e26f270271ea97539042cc384398388a901b4372e0a0100b9822041b44a94c5d82c10b12ab0b31752ae69e0f9224102bd00bb0fa97280428934baa50c24113a0fd1200ff00ad4af4ba8ac02882a14c6017402a14901a87b64b0402e14cc1a8dcb7a0421d0c60116d743960b0402dd48810f41330a82108072d798ec1829631a044b802a92bc2ba2e02b12ea2be2a40a32390b00612c3a89c89f02807842b01d02ac2ea5ca0113ea50c241a94e63b043b44a83bc3c002a52bb069729431a0419c3b43a43ac02722e42b42ba2b62e32a42a227e2ab2b82a3541841883edb23523607d27616027923307b0a965a134dc9fe6b057589b82a43d003fb69010a56803faa5414e14a586c138026150410a9fea9549048804f82e5cca0112521d4a586c1fe975490479b6a3a5ec10da8528041bc6c01ec18c1e9d0ba9528054a50c681009d49c0aa83a43ac7f048c3bffa5d0e410f8cbe975a043e03e43ec02a32a92b227327227527a2b42a7288908948f88dc5f402a1950106823917007400a9752048e976878c68402af2a02a627726f06926212c26523b1671a623717a009d48f4ab89fca94abca849bca90aa8ac0a8c9b89d81a07f828c1988ebb7258241dc9ea6b0403b7254100edb91048f449c983b72586411fb1fc06dfea97690402e1d5011a300dcb860401950dc106b06cecb876904372e120100b98420478037210a017c4a803994d4100ea633072e7992c10b9431807faa50e4136e72a1a8113a1d27bb2e9da41cbae65b046b0416416a754a63b0436e9d6010018c5b98009a802ea14810dca85804032ea0c100dcba404023000feca60403fb2901cafec8a072a3992c1c84e63b045f0026a23b) (cond (Nat.blt j 3) 0x4fd42ac1d459c1e4ee01d8ef07f85990c45a0c9c264f849a44b44b84cc8d04d0046c42c47f47e4794733a343d4724650770c03fa99412f216442f3251ff2201b70770603b60a9705801d5094edca80fb01c41c8fcc1cc5b5d1361ae174173184141b81a81ac8fca1ab177172175010a91dd1f51f11c50ed0d91a90f11c118c1d8ed42a1b13f0744243b61633eb0700713f207216c42e701d44d541ad17328c9299398ec11fd17127e1fe0fec85804032e140170991da7dc94a04c006310307b2d8424100ba6130499419818818c8de9d6d92c11a216e16916c011c91b91a11d10b50b11cd0c90e8b06d3ac07f484d84f0ad89a0c9880c9ecb849f0ee4c2a6ec9754904046c430470466244e8190ac01f44e108c1ac3269289ab25f992c1274010d90b91c10a11bd0a50bd1a91910ac03f98d4112e07a1312b1429631a051262879632a04198e94b0643f41333fe3bbc97e32b041989848fc9c469bb250c241010c10a51911a91a10f91a508d0884c9c2a80633a2075204b0184fc44c4180e984c0ee04bcbb4706517b0dc97280418c22ab23d27123e27023c26e010f50d518919d1a11990f109d0990ec1cc1844c0a9818c03725d011631292ea2e81e20f4009743304361d0a013a712c37d6ce84021d09810dc985805a3ea37c1293f4ecb6439043e83ef2e7adac164498ba078403ad8cc1c94e63b044f89849e837250a0185dc94a043fb1ca0100ecb7505086582c10fed85804032dc88123fd8ea97a05cad0c68116f12818032e95410dcba78047d69d2d8ec11ed0ea7428046f04b0042b425424203dc1e002ea14011b9010b50a508cef10bd0b8fb8fa1088fb4600ecb930403b6e5c13a260037261810f314d90372612013671a90ed23b0640650f306626b36c0e826d1f40b80b90be1bf0bf010a5090ff8facfa10a8ff4fa4fc10a0cb8ffcf8d50f137a37b0e20e32790f03780ec23acb9ea6b043c403b2e5413ab2bf50bc45d86804e0eb8b9468c8f08f43725d6011e6260ec9743904032ea0011e6ec95439049883fb2a2011a800dc95404988b88987a98c424133254ca63a0469c6a0bbfb2a5da410dca9880772bf9ac1edca76907b729824123d54ca73a0725f98ec1731a60b042e5cc60100fc0fa8facfd0f94ed0ef0be8ed4ebc2f4d98d9c2b82bc9942e08982f8e804cc72ad008754104af85884c4494dec02ea5c412682282b40ae325232234236a97e63b0695398ec1237dcfea5a048c003ad3a93bf3ea3e43e53f02f43ab3ae3ef3af3e33b63ee0a80a923f12d0b51ff0b633e0b73603613623630f70b20a707d0a007c16b07f22807406727620ddc026151412a10ad37432b0a00ac985e63b042847a82889c89c49be96e1d28132e50025d51410610625ea1398ec11ab0fea85804b9458403e73a73e93b83e33bd3be2ed3a83e83bc0a10a22381260a00600761640af37aecb962904025d88c10a92a0182907a801d908010a96428061e590a812651a40b8721804998a1bb20600f80ea0ec4ef0ed8edcb98dece80ed4f84f88dbce8432a6160127a07907a2300fe0786029ccbc1b47e41b84f0dac2a0cc4cc828c7c42987c01d06f41d499499098801d084c1220321221872961b048842948420100a54240696e1ca81a5c974a04372e96010feca58045e72eb992c142a961a0612a58e810ba43180402e90881ca4e63b050ea582810dcb4280437290a010a2dcafe9b0436d0c201376fa61281cbae98b04ba02ea10a0100da0decea0da4ea8e90df8dc0df4d8cea41c0be1712522a587881c4be8bec02e615811e233a 0x15795b55af5a856807b0a00a20b807d0691f70a91c1b4ecff190c241cb6430907b190c2410db6428076a7b1ac10ae530015c96a55c15d158a5ed0ca81068b97c42b04eec4210907f1084241db4ec3b076a7b12c1067529069ed9fc4b04056c5ac5ad5ab56b5a25a05a156806d0720aa06f56106a4b92db06e2bd0087546072e50c24120e8c736ccba9749072ea50e416d697b642a05cb64ec3b07b0c84241015896916955e558d5e94c82b55d92a568c19802e50cc10640690665380614b0a87dc6b0418419ff2e5d24100b432004cef2ea152413390a3fec6439041ac1bbfad90e412c8a97db6b06a5eccac10eda98804365c8601edfcbaa0765fadac1071015ad4c8ea89a94ec3b04afec321904053357253256e56852f5215196d6c6421090436590a011ae00c64350508036a50a010a97218076a7adac1b97c32b0539ff0c84241fedb4390403f18d4197db42a07b67f1ac10ed975804056546a52452353a56053352552c56453b06e4ff5374f323c065edba54904cb41889d40261d4c11a73b1060edb97490402ea5dc1cb976490402e5d141b97c64b0436e6160100db982041d90c601cb9421904fb32e590e411f8cb64219053bbf1908641642c31b06a5ed92c10e2b97ec6b07b70c42410da9758043fae6201a94dc3b0403fb2d0185a942a07fb0c424100ba854048e88876bae62810eda758069f6d9281edbfc6b043fb662014a0d94ec3b0697650a81013ad3fd38d4913e0d4e24e04b24be4e43721680974318043f80325d1411f900a7541048c836e5d6014774b12b84b44b22baa5b642a052d529261f192c12e00fecba8042f0ae4ebc018c8541edb943904294183fb184241942c61b0404f74f94f84e64f34ec4bf4b74b44b64b84ed0f21e11bb1bf4314674aa0b81240b70f04a047e07dcb9fe6b041e41808a07b93ecb854904306b0e42b80a32b12241eb421dafcb8a050ecac47bcad10d81f8e9c4e560686804f34a24f54bb4f44ef4e94b33f94ea4b441d2250ed0790783691bb4630e80e946a1200ea1e40ee42d0b31ad1ae3644a61bd0e500ea94504b0f70f887ca64a041b4800a6433046c3b7290e4110b90cf81b0ba7a90842410ea2e797ca42a0404ec4ab4b44ee4ad4ed4a74e84e24ac0e61b447f00a6435043b419c4aba990c241503950903dc2a86b838d1cd0e86cd0f10f50f90fc6d10c4bc4bf8bcfb25d4e412f30a3013912c13a93a53a12f92f52a129c4c450baecba94905c1b14450f30e24210f40bf0e022a1af437eca954907b2a5ce41708bcf888c06ccae804bb4734e04ac4e54e64bd4a44a34a54ba47e4a13ea4b93801d0c4813691f50660691ab4330b80b943a0f00ba1b40be3fd0a317d17e334cb9ec6b042f06985c45c08fcd3640b8731804e428360369b7dc94a04dccdd3b25086414fa98c8241ec6320904ffe1f298e811210e2a5b942a04380490fb6a5318ec1202ea50a013e427b87a964a04047f4ae4664b34ad4b84b04784774ac4724b93bd4b7742c8fc43901dc5ec2c11810f82b02b50b82b86802bcfd48dc5c45c8ca05fd09cba42c4cf091662340db875804ce402e1d1010ebdb8fe6b04bd8fdc5a83f4f982d89badc98a0613298e813bd0b8eca8769042d88fc2d616a5d281012bd1dd0f91bd1f12992c52c12ad294ed51c11a85e02a8fa42f029cfb45cccd01b82a5550c945a45a8c8371ff9ac106e0a74374350a30a44250a51763fe1751782793f10ab1e106b1ac0680aaecb943904b00ecba507b2e9524107d33deca94390616e50a810ae0dc8528042ba1729928174ca63a07a99086410a7759642a04ab89e4ab4aac04634a546447f4a447947847243d0b007e0a016732816c3e63e7a8dc97a0402a1d8c11c1e8eec1845a50d01881c09908f4d947ab69ff9ac13341a2cb63209041bc047e47a47442d4a047f43f47343e077073074)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x17c5ed59eeb190a8101badad9ba9bd57eda91af4c06b5383802a5d8c1112dd6b92f86c96d0029d50c100ba7540406e46f16a06e76f31fb6b24b73419c853438ad8f1b60680085212046069634289065206d8b0a66721f571b1436a08601a8b742a06a2d90a810e453d5406ac6ee6ec6bf1f667b6e26ad6e36b44b20db9848041841932e5d824152d62e66c1ef7c01d90c0107f1af0a9742804365d0a01485ac032e5d411ab752980372e441009742204aa4032e51c13d1fd6b9692a36dd681a8db95a07b6dd0e4195b742a04025484810db921806e7190a81b9c742a054afb71d0e41fec630906a371d681754c63b0406ad6b65bc503f43f06c44f858001bf6645bb6b51ba47000cb641044e84e04f03ec4f86bc06706a85b96626b36a666e6a96af674005421304014c84c12f652000a532404bdbb6e94a4100853240539c2800372e98147707e2a90bd07a473cb97639072e5d0e41170859742a053b32dd086412347979c29550c0261d041019999f5a8d9d99a19e19f98d99e9989a9da8999daa41e48c9c5e5cb63109051b05ad4e5c0087645045b05b8d945bd900ec9650403b718c1171db7ec6b045ce976dd28185db74a04dfc6310906e5ff1ac1eb7fc6b050e455ae06800a874406a36dd281d8eb74a057f018c990490066c628a84b63b041805bd7cbb7ee628117176136d8e81019a99d50e05ad4bc798066766a669634139985c63b06e9718ec12d0d50b908024845a34c063165a6c3edc23bd8eb94a04062f3d15a05e984dc63a0525005fc62c66966063c62866366217766d62a62e62d63a6641377c7e32e5842415aa4321314fffcb97690588818d7c6617192c1b97c63b06e5318ec142b16d859732a0436e50a0185db94a06976e5281420fec9769045adccb186c13f016b26a36e5281572b84c63b076bb262815b9fedc76907b7f2e28184dc73a043b610a01017e836a10a010eda85806a1318ec10e10d843180488363b25281018c178d7bd7d44da96e5ce81216ad7a0025d0c41974c63b044e091771e60188d89d8856fd8c18c58957c57ae96e612813e73a727727b1ac13f456c4b3464a5b972a0696e5d2811eb46656f435a5b742a050d6dd318ec1ec631090406296286245e85f95fd5e75e31325ff5b75e90e733a5ce58d3e05b43a0edc963904f852911e0fb4f816c55956e8d990f4f88fa9184ef8cd983e72fd2c9b296d0ca81a5b842a044a0b9018f727992c1385a85bc6e6e1f252c11ae467daecb8a07b7184241db4e63b055ead0b186c1a5db42a0405fe5fd5f45ee5bd5f25acfedc969051b4ceced96bd1e56c8ed0f88dc0cb80261d1414a118fd5c86582c1843960b04ffa16e5ca812ae2a7db8e64b0521620179d6d57dd7b56dd694da86fcec154c8d52acdb7c942a051f036dc8601016ed3e57a57bd6cd6896d17d0bac3d02c4ef431d0c6010f13240b11ee00cb977043c4032dd1c10ad172d084241483c5684ea1691688ea8b0f620fa4fa0307f00ec643048b4e34bf405b55ad5ee5ae5e257c0ec0edc94210904b903b4bfa5f190a815710efe64210904eb45f0be44244d61ee50a81016a16c17a55dd6f4b803a4be9f4c6815b83b36fb262813aa1323a3b87c64b04e989d44f805e15a55a45745a25e657757837e3a057a53d2f7369879432a076e7992c146c5250cbc8e802a1c86011a23bc0e63405a95705a15b65bd57e5735745762b90e207f3a44a6567db9fe6b04b06427e3badbfec9a04a80ee05d805bf57d56d5b15b557f5b45ba5e057e5ad0e84e45be0600bd07d7c1f828028828c2902955d01b829c9f8df93b1e502a50c6010d943180440630a956a5f71ac11438018ced5f0650640b6d97ec6b04057a5b9 0x43f6e5e010ee53533fa7db94a04cb8af8432f3e3009642604cbdad4cf92a81d5c67ddbfec6a049fdfec00608018640608c186536d060e4183f060e818240a5243a0ca83b99ec7cb9620906e5b10ac10a7620807b7108641a76dc4b040060e5fb018307b53230f30ea4a206d5007f9060f418337eb060bc182b7fd060c818387fc060f81fb2e4c86410e10fd7b30a37680e33a6b96c43b0419819403fb6d41381abfae58e4132f3303313223b53212ff0e3387f01bc07f67ff73d060b1f99fddfe0182a060e0182d060ccd84182e060e44bd1b82814943e46982e00148408147b6a547c1a866f1aa6200ac5e422c17700dcb7604036e5c0153200d987504031d0cc130bec2eff2e592417e3009643704bdcbe02e03921da50ac10af37a525781d8842010b97b2e58864166522c13fb710e411f0876dc4b04188006081f94c95e9297658a816f65bb0ec16cbf40060a1fbdfd8cc5fa018297fd7b60608dfe10f81c07f42a1442012fc0e10e20e30e87763a3859641a0421d442014f32ee0064213044c81d0ca1b7611ff2dd9cf84e8c900da852047ac539de8f069fec621904aae5d718ac13ead8ec97a0407e67ed7b83287b94350675f56fe3a03ee520da7ec6b076bb2de811f41f301fc5fc1ff5ea9fddee02f418d4b09eddcc7cb718c86415f101fe9fd5fa9ea1ed1fbf261d0e4167d00874330549802e58cc1fcb963905db7fb258e41edb8439053a42a1d420133d1b4759210a041985fedb63905176a2e5a5db92a06e4b0c6c102976d928187db64a05d943b61d6011ae00bcdee1ef1f81de1f95efde91fa8bb92e05f802e584c1fcb961905ce2e5b0c6c1371006410306db18c68106c2b32b90096314065ad8c68132d00ec635076dbb0ec100b963506176d92812854ed4e1d24c6c14b30a7410804ba69d370ec14b601ef1bf8de2a36e5e8148688e8c98c07b47737ae7796fb742931b045b002e58541cb9310904024c40c100631010402e58dc191b630a04073f7a97b277176b7a67ac00cba8505cc5cd5d9b6e3b1ac12f9cb87639072e1d0e416f05ee6ef33716101dcdda9e81eb1de9d95e85db1e9deb5ce91e4f88a2743286a327556756ecba963904891cc32ea5864162e5a027d7602746ec36732b27173ed87ec6b06ea7f1ac185a742a04588dc0ddbb7ee9e8127f0ed742805d36d8e8101d89df9de1d8de8de91ddc9a5cd4b26a875942b049d5abc7ed156401cfdcf5e85d85dcddf1d81dd9d9caa9cbddc5a99e89dd41e11b9a00c96370718c84241c932109055d21da4cac1875932b072e58c2416f25ea00db98404bd8b9098802e5914123f0a64318042bc7bf2e1d924100a6541048590c2815ac2320a7621807fb2592410e653c11a82ea1d9241876a94b054cc7a8077077176576b766729c987649050f53f32a1d92414630a87518044b9d6588681263b96c32b069db70ec1edc320904072672873473873673d76872f72772476973c6f67637c025d50c1009875704026151c1984210904dea5d084241009752304026149c142ecb9752904014c844100c763304d00cb633043d44b01d1785b914cc02d90d411ed5be31899b8bd8c842416361f86e00ae4fd4f64674e84fa0cfa4c244c418ce821960b04e5007392626f972e6e773472972d23d216f59f0ac10ac5b4025084c132012ecb9210907f2e5824143fb25824146585db92a043e807237337346e172e6f300c9633056d96d18b4321d0a0100cb87706e1718ec11256280db742804036e5d01dbfc97a046c94f63b04bccf00488201bfdbf48c9ca9addba5b95ba1ca5c99ca1c901d940eb9758048a4bf7b6e5824167e6b86bb537009860304bb98b16a9ae0c85d82c1567421860b051a158d69999c3c90dbb65d0e415fe229bad975a0436e10a0126600a52120436e88601212fda812f888c9d8688eb440660ee0bf2fa218430a056c86b8c942a0406bc56b218630a06e3190a810db82180406f36a66b76ec6b86a96aa6ac4ba5bc6a12f40e7139) (cond (Nat.blt j 7) 0x4db8db0eb8e9d4990c2811bb44532d425eda864906e53b0ec11cea6e1b0cac10018f30648018ea0648418eb0649818fd062e418ed3f348fc418bc00a76540470eb37b0eca86dc4b06e5bf12c1062882a1886012b03be0ed8658061b6d0a810018f9063fc1924b95c42b0438a9f6e5681443b69c60100a8712040063fe1e548681719520a042a1c42010018bd062e818fb063c018f6062ec2190c6017c036a1c810eda8780436a1c601a86b42b072ea19241879431a04df4dac3fb61e0117f879621a04361886010b0d86ec4b04d800063bc18b6062cc18e3060faea1d524187a965a05abf2ea592410018a7062a418aa7f0063ac18bf061e418e60638018ab062c88e87896e02d17f178913eb3a86b47041f908e060e919d7817e4d6ad3e06e1364061c0de818a152f739061fc8ecef8ec8b0a53cf880062b018b8062a818ea062fc18e5062a418eb062f8f7a810eccec51985a4ec96fcec05e72e9d92416ab0018a6061d9fb418b6062a018e8062f418e30629c18bc063a4e95ac56d4300b964704ec0eb918c59853af5bc3603ad6a917601fac18e6062e818e7062ec18a6061d018ad06384029d48c13a26ae20f9d1c8183475a964a052c96e4186533d061a5d6a50a81061e4eb4ea81877ba9ec6b044edd76e528187db94a04d0f607338f400062e818b300b9643057b1099a804d00061f018a4061adf88187f062f818ab061ec18bd062c41879061d818b2061f418b83836a1960177a0a55b33bc3796a50d74318057b06c96a08a8192e58c824143b00643220418c2a45faa52d8ec15ad4205e667a3ad26613a3fb06a726324ba7ec6b06e9ff1ac13a987da94a043faea20137b0ea067edfba8a075fae52810fed758040061b8186f061dc18af062c0187e061a4186c060f818a83b90795a73b036d5e14bd1a74e60f873057d1ff64182f0646e169a9976d0c4ed41945d59ad6f95f9817fb6e1a413f908e98ab5f0018a9060f018a3061a3fb6e5a413a50673a626522e001865061e81873061ac18ac3b5061a818a00619818a1061a0183a0629c186c1fb5468c1d56f568c18163ac369060ad2e55e536a242d17166757a66b3b143660953a00cb987040372e1016e12a857b00dc98004e8018225e83a3a7dcb4a055dc327f3af00fec65048fcaa14e498cff8a9c6851bcaa53ac0060d018a1061ec186606180183aa7ec64a05f33437036c4e93793a13a00018a4061c81863061ac1862060f41832061fc187906190186017b4ba0ec72406d5b557b3a43610608d5c582d9e90945a56c8c1f334e4b163f57216528dedff4df003b6d941ed63209065d758ec10fed978043444880318c8c13e24e3060cd865b36632c37b37a001837061b0183c060f4183a061e41873061f81865061d81872060e0e9c186e060f8182c17513813913a0675af575499d0e8d0a08c9eecdf8cedff52ad5ac53ff16363963d1605aa5ac287b4720fa002e1d4810ef6b6274060cc8a818222b63a12bfb250e4153a4252a527f2774e000187a060d01869060e4183a060dc1876061c0187b061881873060d4e90186b060ec18291721351361370645ac5723d9c4e810948bdee12c438dbecdecce1fe95a002590c013fb13f5a80a87328047a001d4c901875963b052918c95944e568daa001d90d412c0190c80114efc39c9b0182b2227fa236379ec9fe6b054c89f7697992c126e0da52180400618c182a061c8186c367b87c63b04ecff18c8241141cbae7f1ac1155a007fb060a4186d376060fc182c061881868060b4186e12e0ae7e4483d02d03c8edc1ec485de51149acd8c3dca9d533300a764404cd0fa01822b87ec6b041bb6bfae2815640018277f7060ec1825061a4183e061901837372060a42a8e0ee7e00f03b332e12a 0x17f81616f3063e500f6060bcb5fd7f106b2beba876390419294f4061ec2cc186111dd9cec9d5cf92b419a50678d3064b41924062ac0190c0c1733060ce0add46817600019ea067fd4d01a20067ac19b9068941a26067e41a21067953cd4bdfb418f57e6064893d3f2d90e417e44734ba00db76505f84182f1f50e3060c5ca590681060c6d930c6c14f54fb0ea1ff0eda9780469d2bc00679019b3064a81a26066ad389fb8606d0ec0669819aa4fa0669018e9080067a019e30819b60bd1390e00019e2067e019f9067cc1a22066c419fe067a818eecba95490418ec4ea066dc18f9061f89e01833060b8186f38183508182a060ac2f16ec19b65b14a54630019e1067bc19af0609d2c11a91ad1a51b11b53e8197c0019ee067d419e60688019e0066f819f6066e819fb067c819250679c1a21067d019ae066fc1a039c290de82e115aa006310504b902d81c0ecc02d95141065b4197000ba656041970065c4aedc630904fccdf51ec19b0dbaec6b052fd3f1f91cf01ec025d4cc106686a56d8ec17610d875280418e27b3063bc9c1ee83b614a012394f0065c918e176a52810da9528051b9cfc0066b819ef067a419e6066d019a2067d419b3067a15f8ea05702ed294a062fc197ab95c64b04f901978064c1784f063b8bcc3734528431a0573b26a00019af066fc19b0067c819e5067b019ab065fc0190c48136a2b5612846065d819757b26fe7215be3018eb3e4238061c1cd018ba7ab0b70757380fa852805bf018e52366ffa87fe6b05bd0ba0f901831720060d8b85fd36df98ec172182b731a040066e419eb066ac19b2065e419ec066fc19e60678419a5067a95d5c064f4d941bd356a065ca952d8ec1333754b63b05ffd3a832950a010da5428040329d5810629c182013a064ecb817b002ea1c4106293b6550e413418bf18196c065a1e91e98036ea0010629c196c5b0064f908c196e6f6bb2568106094037255815cdf81821dbfec5a05988006390197900ba9510460a52002a6140100b985005da4036e1501a87c63b050213060880066801979066e019b4065e018be066e819b90659c19730a006506f0639418e40639819818ff65806099d563060f4a063f0192b221064f41ad777e065b4eb4ec0193f0658655318ec10a98528047063c003261d41987c63b076fb25681528731a049c97310904b0019a6066c01970065c41978066b12e819a1066c419b20668c196b06694196d064fc1e019c18bc4507fe5418be53b9876109041922064d018f6060d018f31f839dd4e901936064e1de98f819643a712406080aa8d92eb26168156e0ec9858052c9bb003fb25417f062ddbe985a0436d50a0154b983a06d5318ec154b973a060c6582c17ec732961b054ae0c68112ddb8e63b044d53b806418ae0c64a4001977066841930065f5eccbd818f94a300197c064ec19766e6752931b04cd06e07ad4a802d8c5011ed00197e06594193e065cc1979064f41970065f4193821ba08951894062a418e4062acc67328cccae0ad0e2f22f36a6063c1facad9aa81922b9631090549cbd019253310648daf836e14a0100a85220440fda528043b694a014a546f26b466370001926065c8196d064c8bdccd0bd8cc0dbc0065dc1969064f81965064dc196c064c41936064941971065d8ab036e60a013018a1062f002a61c410628402a5d5810a8753804187d00985210502317a82ac2a8cb9761904b94b999e418e37be2e92a90a95318042a550a01008542004ba0bc8b96e5718ec1cb9543904187c3632ed063c90e4ba8bb8bacbcc0064c818f906598196b064bc192a061c01961064941960429062e99cb96419050c87c818fb0064310054990c6810db972804025948810a96528061e594a810db952804e842a1c82010da872805ca59468167c76900da98404edaa5b70ec1516430a050adca544281b95c31b04006488192e0648418fa064d418e8063e4183f064e818f8064bd18c192c063d819320765218041bdcb425d486010a752180435d4860107521080401d484810628f2e5d524126075dcb4a04d8cfe86e848418e33ef6436e5c6016fa0630dba878056))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x11a41a3068ec3f5198ec41a6d4737e1067f2a36d92815e15e4069900081abe732001a7706ba01ab006aec1ae906af81ae406a8c6c01e818ae43d1b75ad5a70c1bc021d4881060a4193547c672001ae606ae41a75067b17c01aad06a8c1ae806af41aae06af01e018ac5ac1721b543b3fd42147c12f6661ae3419a7390f019a80669818b0065069a17ad107906f070071a8b752a050890c0691283fb19524117a297a951d8c681829541a05fdcfd158860e8547630a054858c2c1219540a06e7194a81422001ab3476b9c632a046420001aae06af01a7a069a81abb069f01aaa069d81aa306ac45b01a2e062846a81985e85c45b801d50cc143006d3f74753f1543760b041a2d578068b9f885950d12c438908d1c87b9c752a05fb4ff08650c281001a6506aa41ab7069dc1a7506ad81a7e06ae01aa5069c41aac0ff541a380683f1065dd63ed167068a41a2a1a5575068adefc187c57c16242b46c17e06491485d82c14300ed0f05cd190812b4500cb955045a44b60a54c681a8b542a05f9c05bb06ab419b706acc1aa0069c81a79069801aa406a9c1ab1069f81aa8069b018d19c18775773ec065c91162068910b03a43b1324036a5c410f93c1a323fb4a8630065c81970061eaa5ed8ec1574134068e01a347d6d11b45dc36e552010f216d44fb83e0036a5501529731a0448c3b13c84941a28fedc609051b88731c60b0443c006aad6cc1aa5068e01a7c069e01aa9069a81a71069901a7f069981a7606a81b13a067f1090384390186f56e12e068c81a2e634643c88068ad6b919c5e10fca13c13f30fa448044a15b14610f31220a97328043a119c1a2446b155371ce8130006aa01a7506a881a79068d41aa6069f01a67069b81a7d069858137067e4186c243f55ac4ac1a2f068acf98f841967190842f8384843c0ef6264242aa0688844280ff54dc63a07b7f2d681240069e41a64069ac1aa3068c84d019f642657d1c92000698c1a6a06a9019a8069dc1a71069e01a3d06a881a310eb62250ef41963065901962061b002e9d441132067d05c0fd81867169061901a2166f064ec1bcb00a9754042ec18ee13300da75404fe84d4036e55010f50f74764202a2421067ebb7ee56815770ed542805536d8e81001a62068a419a0069bc1a70068e8c169162065941a21538061902060f50993ccfc04067840069841a28069b01a79068e41a7b5a3069bc19652d4ed580183f53f16842f0e2161067ed5f8506a0d97528042a5d4a013e24fb0097522042944d40069d41a6b068d41a64068c01a771019601d4dd4f02f8fc11b4ceea1fb1ac1060c03aa14a01001a650688419780698c1a61069a15f01a32069c819f9530060f0193e064f44060e0be83e14d14e54dceb4032e5cc1139361523b64c63b054d01fc196742756f3fc12f062a119c182c7bb061f50b83e9ee43dd0c83e40068b01a36068c01a2e068dc1a60068f81975069c01a710699419fe069ac1a64068bc2e04dc1c55d490678c18001d509c10628818ae32a0601c1939067d41854b0cf8cccf881838061ed890196e1a106b065b419e3060c4196a0762fea8b631a06a2d8ca810f21215330dca818044a93f4d981962a87c64b05dc5df20ad8c68177c77e061c00068a41a2f0689c1a31069a41a25069901a3e0688d5c81a39068f41a37067dc1a3013006a56e64187c32468c8d5098c6c1066ec1d94ca010af00654310419edd9754390725d50e410f952c26e2a526f066ec036e5d811212ae2aa0db7528054a590681754931b05ea019200fecb78049acb62d06086e9d50e41ba8543904369d4a010854108076bb25e81cb641090419b4269edfcb7a05d76d92810ed7528040067f32e950e4100cba7704d82eb29d681002c4187e0b0001a25067a81a2b060bc18e327b271001934067b81a30066f41a2a0689419f60688c1dc19b54ec 0x1065c58c802a5910100a984407b6ea524100d98410402a5d84106a8c1aa8069ec1d9634c064cc19bd068dc1a70062d9c06afe16e9d28100b97500419fe06880d841a2a498936eb992c16e7060cc3b5aa7299042416e3066c16ee9d318ec1edba6090558d086982c1743a60b076fb29e81129060bd48ee7290a81001b7d06ee41b6c06b8c1b7806ecc7b07bc192727c1ccc81a2f5fb7e2068b9efc1a666f306884a7e3001b7b06df01bb806dac1ae206ec81a7706a069bc196006aa07b8d66e1eb275005431404361486010d851080419240054102041922277a95c64b04cb01a295f57bc068a3a9904241fe6410906e72992817ba001baa531d8ec64a061771928178006dfc1b7806ea41bac06ec41bb206e8c1b7106db41b3f0e906ec01b6b06e981b6f06dc09a49a01b2052b2350054312041a7b069e969d4c5f0b542206d901800310c40106cfd9cc19900042103050c01ae60db6328041a606a63692326a7fec41090429b657b12c106ad47a43654c60106c957d870ba0ba6328042c40298c4c1dbfca6a042bbf28c42410646a7b95ca3b041872263065e418ef001b7f06de41b6b06e901aa90bc0bb06e8c1b6306d888f08ec1af3065b436e94a0107100ba955041a3b00a9522059c018eb061b81975001b6e06d9c1ba006df41b7006cf01b7206d801b3a06dec1b7506cb81b3f0b706e85ca94d15dc1b344b506af436e60e01832961b059893fdd58018c8441862961b048d08cc1aeb1ad4f6461062c03608420100a84240402a1890100d83240403618901159c018bb63f1ac13b80ac0ed851804186a859431a041af5063062069ac006cc81b6806ce81b6e06c841b2d06dcc1b720ab0aa06dd3718c4241987dc6b055a01b2522922806b819ad6dc3141aee06bab6a3b1ac1061941af17de0699c006d841b6f06cb41b2e06d901b366335b35ab068840365d101065d819bc72a062a81ab42280f623c001b6506cfc1afb06cb01b6806d881b3406db41a7206cf41b2706db88948901abc56406c841a01a7706bf53b81f4efdadcb24a07507f87ba63a0549c0361cd017343e3001b6206cc41b6a06dac1af806cf01b2a06cfc2841a6f06ce81b2406ca41b656f44fe56106bf91fc1aa722222106ae4ef1ad0c801b87d41afa4eb258c7282c117a06a8c1a33829431a05fcba8219060aa58681069c140764440fca98804032a59c106c679076077064bd3fd4b8181cb53d0bdc006c881b2a06d8c1b3e06bc41b2f06ccc1afd06ce41a6806d881b3806bfc1b640686314e400fc9650403f1d94153806bd52f47e47e01ab01636eb1e5ca8fc7b04d06900ca98005d8c3b2a620106563ca60a043fb2620100dca35058f002984041b94ca3b07fb2842414f3632ca1b05c80192d3af160001b2c06b901a3bfedca0904191ce403f2a541001b2106bb41a3806cc81a81ac1b2e06ccc1b3406b852d14a92b46dc18fc06ac036ea1601067ad6ac9c4eada883fae96013792e41419b56ee00d876304ea03629ed7fc6b04eb0eac006a9dbdd5e84e4006b9c1aec06bd01b2206bb52b9490183e2730c1aa65795bf75da94a057cc9f09ec006b941af906ba81b2606c801af206cac1ab91e31e2069e84f1294fc09e5890d84d80006be01b2406c881ab806bfc1af106b901841b2b06206c941afc06ca81ae95211e21e1069e4df19d0b801abe4a84ab13b4a43ef1ae3436e5d2013713fc1802ea154100ba857041aa8badb98a05fd03fae16017fa069a01aa22b85fb066a57f01a7e7fc278001af206bf01af906bac1b2406bfc1ab206bd81af806c941abe06b8d3ec1ab806ad06f06ec1a7337666e4a513547e3e945250182a00ba64606e1f29ac176f2802990dc174ba63a061ee99281060c0006bd81ae506bf81aff06af81af906bcc1afd06bc189c1ab8581aac06af5aa12c93d41ab2433068ec6d86d41a6d3706682b40eb8428041aad00c6313051f44b403190c41b97ca6b0579d1f3298c424100fca65057a17a97b003b10d41db5ec4b04036e94012836ea0a0100ba82207b6ff2ac1dbafc6b04036e088194ba63a0612e98e810fed828052dd1f4006ae81ab306bb01aac06a981ae706b84306bb41aab06af81a7a6764a04e306a810841a2946d) (cond (Nat.blt j 11) 0x41a380638c03fae9410ef1bb7e667c7e7b8ec94a04006f881c7d071f03aa61201d8ea94a041bf86a55bb67b001c6806efc1cb00608019f4062f81b31063816eae329d281001cb3072b41c7f072e01c76071c81c66071dc2a0637036f0709c1c2c128381afb073089dc186266c067e41bfe140071d81cac072dc1c75072c87bc1cab1ee071941c7e071cc1c710a706ca018b80ea12714dbcdb81c26070ac186133b00ba750050e8d07c2090aa0f406fa4a0b907506aa5b06ac61ee4ca81281aa906af41abb001cb3071cc1caf072a41cb4071c81c7b072a01c62071b82900150c88136b36a070881c27123241af606e2e406cec036e9dc100db977041b22062c9f98183b069a7b6d842415aa069d509038d9a0cd01b7a06ac0806a909889bc9d57a4707675a963a0419e10dcb728043b01be106ad1d6ea4e8106ad41aa072b931a040070e41ca67b4070fd095bac9b41b29b75c63b040070dc1bae072a0bcc1c25985e64b041bbd0ba8528041b7ea85e64b041bb90d00ec326752b61b041ba106c8c1ae1069bcca81afc06e067f40070c81c64071e05061b4685da64a0588c1a6f1d9e41a7306af1f001c7d071dc1c69072881c61070c1eac1c62070f01ba7071e01c76070f8ce8ce41bf1069d8acc1af30628dedcfd81af2070d98e81bfe733060b019b334b00eda850403b6e1414b6061a419757ea00db852061f6992817e61a06b8eda6109041bb00bb06ad01fcfddf8c1a6d943a60b041abf0628187f3dcae63b041ab406ba4c86982c1069cedf28ca816a5001c6d070fc1c78070c81c37071cc1c26070e1e84fb01ae82a906ba418797ad0ccc0cbc1be7069b01c2c7291c1ae606bfc2f83ac1b6ed85e64b043881aae3f1001c71071ac1c3d071d81c35071a81c6c070c01c6606dec1c3607090a9dc9c19a777906beccb8cb41be5060800372dc81b7dc64a041afab7ca64a059c81afb06ad819b1061e1f81ecc187706df5dedee5eedee81ba6001c6d070801c31070b1dec19a307098a8dc8c4d87e64b04036e1c0106be1aa81ab306a9cfa80071901c36071bc1c6a070a41c2e070f46981bfd7ac0db7318041abf061bc1bea27f6ff32632506ef5fe03f61d6010d8731804f00cba6105f1003f6e10106ba3b6e15241063d80070f41c270718c1c22071a01c6906fd81c3c070bc1aed065e58801be42796f93202ff06eddfc9aa01aab987e63b076e798ec106dec1b7006dbdeb87f01b791c3069fdd6e50a81068076001c2006fc81b69070e2df2a4e81364ca986c1065f216e4ca8106ae018ef7ab3f2001c3606fb81b3d7a63018819307aac87e63b04630a001c2c070cc1c25070f81c3906ff41c32070fc1b6306fb01c3606fe01c3406ff81ae3065bcbd8bd41bad26f5b852300ba8670402ea580113a0f175ba63a041b65062a1e941a7406ae41b641f106acb6fb2a2817a6069f6a1f98ec1065cc18a8dbfea8a06df2a528106cd3fb2a5a4100dca860418a7dbfec8a041924fea42190721fa92c1001bff070c41c2306fe01b36168070c81c300709c1c2573a06fc41beb070981c2c070841bf00a10645e92626e22e92e806e81eed6acad42881bb706bed2e17b4dc57ad7b1dec3614c6014250a8c6c1775067fc180028c40c1060cb2e98424112c134edca1090418ba0698c49148250b286c185ba63a051cbe98c42414fccb9fa6b07b27e9ac10c193836d368d7ec94a050f0dd97a4007095cb81c2606ecc1aa95fb7e2d8ecb7a043d5fb7b5fe9ac1edbfa6b051f91fc006ff01bf606fcc1be806fd41be0070801be14a85b553606cf9484036ea54106ec019ec87ba94a05d6ea5281062b0192f068dd6fae32a52815f35e71c57e60c032a5cc17ff31c8d6e5c9179c000ba9720418b14ee4624ed001bf306e9c1bf8fedb7690449d3ac3460062bc006fc81bf106e941bf606a955d41953a83a90fc49818aefca976904006e8fb2984241fca610904032984c1dbfecaa04481be1ee9f001bb006bd5cd819e07f4dca610904006fa41bb506fb81af306eb1bdc1be206ea01bed06eb41bae06df01be306ae47fde67f1fc2a62a506cf41ab8631 0x10a706efc1af413706ee41841bbc3f2065f8fd019a306f841b6f06ea40074e41d3a075d81d6b075f01d7b074ecacc1d7a074d41d62075c01ca0075c419253ec073b41cad6d9a81d22433432073a81cee073bc187c6b12a206a8c03298cc106c8867347320095431050a82e54c60100ca95506e729d681065e8197c001d3300943240469400758c1d74075ccaac1d6e071e01d21074c81d3a075c81d68074cc187c074b41b3c070846ac1c32063f4f901ce50729598802a55001062e656ea5281201c3b341cf807184bcc187200a974704f989ddc9cfa152e9ce81429731a041f729cc4241065dc3b29d201feca609040074e81d2a074901d69071bc1cf8074a41d65074fc1d31075a81d3e422421072e418b416c06ccc1bf81a2070a418f46fe0a50729d9a81c2463906cd81cf2067e04e9ca91001d29073dc1b27063f41c7c062c000758c1cf6074bc1d68074f01d27074a01c6d067f41ae5073e41cb7072e018b26687a20087422050a18c6810728d6b82841c80074d41d2c27d075801d24074941d64071a81cf3074e81cff06ed81966072d41cb6072dc1c774b906ed58fd8d01c2f0085422041b7c070d41c34664071dc18ab064b01bb20c19671c19680ffb9ca63a04196806e980074f41d61074881d2927a0719c1cf0072c81cb3072d01c74a54c63b041b26224dbeca5a06a5f18ec13b53b8009d81c630619c1d3d073b01d34073e01d32071c002a551c106580196116106dd01a01ab506deb6faa568106df0ec8193e54ca93a04ecc196206cb81ba006da00074d49c81ce8073ac2064b01b26070c41c6d001d29074801d390739c1cf8074b41d34073cc1d2f073e41cea073ac1baa064e8186e0638dc8c0361d101069a41ca70628819ed7e94ac627067982e81c31b8ca64a04032e1d4113a063fc589dd9cb01b7900ba74604774a963a045c41c3100dca7405d0a986c1d8eca7a041a2e6240fc068c76ffb1e81001cf6074bc1d2a072f528c2c418f8073801c7e0738d8a42e9d0a01064576001ce7073b41ceb074a01d22073d01cff072ec1d2e264074b41cec77033e7be3e53e4071f018b737e071fc1ca007284ec56d01c2806eb82070f419e2070f01878101bb1071cc2b00073e81d21073cc1d24073f81cba0749c9901ce6074b01c31073b098c1ceb074b56cd8995f91f8cf5ef418b637d071f8f90f8c1c7b6e06a63b0541c3d072a4036e950100dba8405da81ca33a0223072adac81b6d067e01ab3071c6e9f18ec1068801bad302a610a0128182f842c61b04636e9318ec1343690c601fec8769076bb21281001ce2074881cbc42a871a050a9cc681065f0197b001828073fc1d2039d801c3b070e00236072f81cac235073d01cff073f41bf906e815981c2f070ee61318ec100a842205cd436e90a01bac874a048edc876905ad81a780e606ab80072c81cb8072d81cea073e41ca6073cc1ced072fc1cf8072dcec0ebc1c6706fcc1b7957f73b06288da41c6a071ac1c6c37c095801b7a06df01c3e077001cb1073c81cec073a41bfc072dc1cb6072941cf6060801b6e57e06285aacdec3481bb10709419ae070d01c7f069bc196e070c5b802f803fb2941063e4506fdc0073c01cea072bc1cbc22d0728c1cf5073d81cb4073ac1cf4072d4187f3660719c1c276a93794c1c2b070a01be5070b81961065801c2f182072801862063b0196c070c8022b7fd073d01cf5072881cb4bac974a041c33065843fb2d6010fdb42804d941971070981966065a01c2e001ce5072dc1ceb073c01cf1073901cb0072a81c7e072bc1ce6073bd7a81c2331a960a041c25070a0e9ce981c3e061e5a8cdcdcbf6ebfa6c106cc4196edbae63b041c2242ba31a041bf60658c193d06dd85070a41b340658418e3181c77200073981ce0072b41caa072941bf0071e41ceb073b01cab073841cea072fc197967f060d4036ea1c106f8d1ed0bc19bf06ea0e1d7a8036e1101428731a041c250db4318041b2f0ba9848041bfc06fe41bff064c418bd064d01c71064ded325ce81001cb8072e81c720738c1ce5065c843018ea0f6ea5da4106fe418336a0069c03cc1832001c70072d81ce10728819700e6b8c974a0403b6e8c10609c1977)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x40078e41dec73800dd01a00078d81deaedb7609040077a3b6e90241001e2eedca309040078b10ec0078c01e2a6bb001e2aedc43090400789c18a9001deb064940077a81e26063f80077a4aa80077a3b28c4241001de6078859dc007795eb00077901821001de3077dde8c0077881a29001de132f001de0078852a80077941875001de4060d400778f29084241001dbd06b840076f0187c001dbb6a2001dba6a0001ded077c81dfd077901df8076f41dfc074881dfe076ac1df5076dc1dbc06499bb12d50b819a74b446e7b1075b01d6f141be6138072dc1cab078074e88d41c74073e36e3a9ac106dd419fd072d019310f0076901e01d3622f0eca63806d729928106df84a44940077a41dfa077e4cc41df8076e01de0076cccc01db90668d1a81d6b074adba01cb21850738c1cea073a552a5ce8107b754a93b072ea58241070f83c41b7f0fc0ee0f7001de5077c01dbc077d01db40779ccb418fe32c076d41dea076bc1df5426062981b018387adba9c63b041cad352b12ac1d63065f9ea1b8c3a0193e29ca47d41d312726f40612e3073ac1964fcba969058ec18b575b9c1c2a6e61be1c36e9d20106ded00ed0f842a931a058f03071d5f9dd36e4e81066b59b173b9001db6063e01dae076bc1c2652f06c814d54c1895ec94ff5fb192812c18f5280324076b0032e9d41074cdf881ae300c881daa076b41dec3fc061f01882fc2122061530072a40076e81deb077a41dbe076fc1d78322077941da4063cc1dea076a4c841db1076a81d7e53e4a24a1074e4fec187b0610be06d901aba064d0182d065d002ea59c11bd07288032ea441439074e9adc9981cf90be060a10f81c2b6965582b7064e18c1206ffc18ef1b3241c6c00a8741054b41d2e06dc050e20ed75dba4a0690b186c1535d7eca4a040076841da275a432a054a90c68106ed402f8075e81dbb075b81d7f07680bddae8025d0dc10709d89d4cc1d3c074e08f41af0065f01af17ae182c98e4029d088106afc2d8390e954a9cc6810b8066801c2b066948690c281bac942a05af402f11f700a7433042a42d019a285dba4a040075d81cad7f10a243c06ba18c5eb402e9d0c16a900dba740402eb075cd8941ce3774073900076a0bac1dae075841da7075b41db4075cc1d722ea527074c01d2c073901d6776706cc1acd5901cf00ec842a61b042d01a2d0dba848042b818b8cb87109041d310aa0b00ae0b60ac0ab001d69076901d76076bc1daa074f41da32e6075b8b9c1db0075bd48c1d2c074a01ce00758d19d1981cfe06ca41a7f063e419397633e0061801ca6067e819a127e0b5068f41cbe0aa072fc2addbf6bae12816aefeb8769041cea27d0af0aa062d2ebb212810a6001d75075ec1da6076801d72076acb881d6a074e4ef0183cba9c64b041f91891841cf967900c863304380036ea141072ec1841c67069f418f000ba842041b819f3001d76075941d7b075b41da6072ac1d66076941d34076841d60075d01da7075e90f90f41cf5063c0193073a3b767506dbc3841c60070d01ce31be508074b85d81bf70669c18bb084f0a941b71068d00076981d650758c1d64075e81d6c076941da4072a81d75076801d3f075e41d336741c1d2d17506fd819a64f906fd46e018eb268066a41b6a43d43c073d0192f3f6073dc1cf8073e46c819aa06fa05801abf0ef06ef865ed125d698ec1dbea97a043b19d8489de400768c1d62075801d77075a41da2076841d7d074c01d3c075841bf30668c1b6743a439073c4192c3f3073d01cf5073d832a5d60106ed01bbd0739c4800075801d7406efc1b6a06f068b839c0075bc1da0075fcadc1d3e075981d7a072901d3f062a01d7e074b41d75075cc1d39064a4fc01cf1072c59b81c37066b01c6906edc1ab0074981c6f00a54330402a50dc10c1b6267706fb81d31701bb306eb4197e066801bb706ee419a106ee01bbcb8ca95a041bbe06ecc1bea4f6 0x166907be805af6750028255a600287106ad800a08d9ec00a1bc28220a0a000a1b42821067c400a1c41ab800287006cf800a1c418e800286a07ff41ee000286807ff36dfa9ac100286d06bac00a1a8286057200286b569001ff7dbaec4b04007fd41aa40028610a0eee5b2d2c100283f0a0e6e5b292c1002837b95ca4b0405772b7015d81fa600283306c8400a0c99ac00a08e5d7192c100283b876ba4b04007ffe1d6e92c100283706398007ff01e3a001ffb875a64b04007fe4283207e8400a0b02826b96ca3b04056623c01596e9b18ec10028216e001588c98007ffc19e200282407ff9fbc007ff6e5710ec1001fed63e001fec076b400a0901ea8001fea07ea8007fddc80007fd81ab6001ffb07fd418b6001fff06290007fcee530c6c1001fbc642a31b04007ee81f37001fe05ba001fb807efc1f6a001fb707ef56c0007ef54f4007ed41e64001fe606ba8007fd21fb29a81001ff287dca6a04052787dba5a04007f861772d281001fe576ba94a04007ec1d6e99281001fae724001fe196ba93a0404fc07efe5ae94e81001fb7b9ca52a0404f7226013d818e9001fb30648804f4bac632a04007ec13fc007de01fafb9c432a04007ece5ae90a81001f7495a432a04007dc99690ca81001f7607ec99bc007ec41b66001f6e07ec019ec001f6d071f0007db86f8007eb61e58c681001f6b06cfc007da41faa6b7001fa96b8001f68263001f67077a0007d88c9d8c681001f6363d001f7900edca504007cbc1efd001aa9076dc04b67f0001f7007cb8007dbc1824001f6e06984007a801df0001e7f00da982040079f50d00079f10e80079ec1b7a001e7a074f8007da418ae001f69063c0007d8818ee001f61077b4007d810b4007bf41ea2001f691a6001f68077ec007be81ea0001f6300ba86204007bdc1e28001f6707bd81d2d001f66078c0007d94dc4007d901b68001f6347b077f4007d901ef1078f8007d8d1e41ee3001f62077fc007d841f60079e40477079c0047607aec047500ba9570404733ba001f2e06fa00471433011c01b2a001f29067ec0078ec1df0001f29075b8007cd019f2001ef507288007c9c032e5141001f22061940078d032a61201001f23edca64904007ae7b6e99241001f2407adc1eba001f2307bf5bdc007c89ebc043d63b001f2407be819e6001f257ae001f2407c8ded4007c8c021d90c1001eae2b8001ee607bd17b4007b97aa5d5241001ee37b6001ee2009754104007b80021d50c1001ebe06c90007af10c8007aec02995141001eb90086541040079fdc84007af9ed0007b97b7298e41001e7bedba63904007aedbdc007ae9dac007ae5ee0007b8c1e76078fc007b89ca0007b85bc003fc73b001eae13c001eaf7a600fe72e9d8e41001ebf073c4007b81cc8007ad019ef001e6bedba43904007ac41d6f00fc4193300fc32e9d0e41001eac060b0007ab01e6b00fb32e990e41001eae07aa0197b001ea7567001e78075c40079df29d50e41001e753f4001e73ca65439040079c401950cc1001dae0ba98280403bf325001e6a562001e69560001da917d00eec1db5001e6a43c001e3f071c80078f81df3001e7a078b41def001e7d079cd4b80079f01dee00ed036e94601001e3e0096512040079cc1e6dcb96319040078d41bf9001e3406db00078cc1972001e3206e900078c43190c601001e2f6f9001e2e078840078b55d40078b01933001e2b47d001e2a074d40078c94c80078a41e3e064c00078a01dfe001e27078d41930001e26ca642190400789261508641001dfeec63219040077f01965001ded27d) (cond (Nat.blt j 15) 0x4bc44c400680658cc94beca1a81ee1a77a3070945f82e8490025d080106af47c8c802143981a797a85690c0529068e81b6426c00190194c8c71a41be1ad07bcc407bb08d435702ec12d1640699002a58c41060006f06ac9a81ba2554bc6a86ec0eca643904032990c152c06dfc07c6d0af89f48d07cc2b42a09fc8f03a8ab4ae8bc9d0a0cc5ac5d45bc1d2607ce9317b1ad3b31e607eb828a30a37a0073101ae9078b7b6a50e41081f2007bb81ef007fd81f36076d48b86801ee507af8007d9c1f216e907c881f2c107f03945fc1ebd01c2310a52b70a0c101aa1e307eac5e06c48e4bbc5c81f371fe1681f02aa0e70aa2a6181ff707bb8361d460107bac1f23079801fe30c1efd07bfc1f200da9728047e43885f01eba0191ed2a70a26e906cfcb821f7192810172ea16d07cc81f2607fbc1f600f85218041f6000f8754045068e01b74217630a043f2a5f192c107b9c5e65e990a813f907ac8027b16e87fec4a041b260a32e823706cd80372994107b905d81ee3a97c42b040341d803b18cc12bf2a71e027a0b72211a11742621aa1ae56807307bd01c7b07af01ebe0c1e71089d02a88cc1b6b06cc85e01b290738c6a41ca707dec1f3607b84ba01ee0071f802c5cc6b41d0a988806fc2d8af898559c1ef307aec1ebd00a9750041e6f1a817f22716007c95d258c6812672691c1cf013b0e206acc8b4282822c00a74120468c02a505815b206ed81f311019e500a9210048658c2812ac068a05c41b22072f01cbd0041f906d2b716c1a623a56007bb04d85e498899001d8c401073a81aad2262201390bc0a0885f96b81bb207cb49f86dc2b81eb307ad46841efe271120225072e81cbb06c801a2606d883ac4840087d401fb1f51ee2e127e137079ec0258c4811320db6318043fc52c59c8d4036e9901066f05dc2b06d49f94aa4c6816819f112c0a826b07ab5d698ca813be06da41e610ae07907a2640b5077a81ffb2fd17707c9969c1bab00aec3848d47bc4b47d44c87849b49942d4ce82b44170077ec1aa50ccdc1fa706ff4ef402a5088100ae42fc1f6d1ed26b0b31bf2631f312f085b81ef406a901f6c13607bb41ee807c881f231e60b01a106aac19a80681e326837407bc4f802a01eff079e41fa40e1009a87c8ae04b86f89887942bc6801aaa0669c9e42fc2f88c8cdc2a87b02c81eec12a489d41a6e06ed57dc02ea51c106907c844fcce9a8c5ac2bc2e9d4a01007a4ad49c81e6f16317c07d904947b82a18c6011650ba8718042e48c08b83d571c617c07e07c07887ba95a046c0698187e1a42751f20f92019f187ba65a05dad4fd94e902c10a1219530a0401e22ae0fe26b079a04f05d41f3d4836e1c6013610b322a07ff4623d23b00c643004182f1a406f1a006ea4036e5c8126e6ae0f953900a9403041fc1e7a521940b05d8c01e12a80fd221077986f09941e6213616f07cdc7883f829d8c60113b3760e90f906cd019c3761068f419e607abc1e81e7707bc43d57b01ba464198ca88c02e98c6014e226400a9442621b9078fc4cc7e41db716c07cd09066a451227fb1873391bf0fb0fc1b213a4c1de507b803079d41eef079dc1f7d36312b3ac079941e6c00ba633049881ebc079dc1e78079e50941ea422b680444e01b302a30ec6318048fc6d81e3c1301f6076d05a41f311819a6b8c632a043f9fde1658c6810db85180428231b80f41f8076f4ccc3ad9ac1ea707ab81de44e41253a6078fc1e6606723d0ca9728041ea307a881ea03ff079f88954003f44dc5e85c41f20068 (cond (Nat.blt j 16) 0x1496a48f1522c60bd85dc1cf2689c88ac5e0194af0407fd81e670c1f736aa26f52a2ea13f2222ba06bf81d6523397ba64a04a2c1ca85b71312bd075c04e019a8070a85b003611ab23737822f00f0ab5a62390622b954bcc02590d811bf07d17444d945cd627507b988a08a49b889ddd5dd0182907e91eb4407dbc1fac341c340c186207bb458cb9c8bc6d01cbefca9549042996cc4b41c7d132065edcacdcca948060f5df000a848bc05c85c4f7720e8752804b5a223578ad4894d889addc8182607db0a0096422041b3a070c021d482017a822422273f148a86bfb2a58e41fca9639069930c6c15ac12636c071d8197401984d90db19068c2c117d529410a04033317d1a636b0043381cb941f498488cbc48f57dc27f576807e8c8d93c4acc286e00bec888333707c1fa18b905941ce0209801fe4078d428292b21b00a1b48fd99402a1448123c23410adc1e6a0c00b807a23e36f5e40a3f0032d1ff2302360f81ed2ae06aacaf44d8bfccb048c6801c6a0a3b01c6b2a3002d822e01610799c4060f81e07d81cbc23c071cd9a819ba0a2d419e62fe2e5064997883dc00c1dc7d4c94c8c9b49ac3acca588cbc421fd26c2b82ec13c1ee06188183d1f317326e072ec032226a3282f007608c909b03a98881c711f45711a624a060f0ad07b44dc6fdd002c81d48e4cb0bc0bb87cc7c8dc55364647f87f4a3232fe2e532426d26b63409fb41f6e1ec07dd48b84913a4bac6f83e0182d707ec4d83ec49ccd9d7c3906d85a01ab20e5002c82c4c889a81828071bcc8cbfcdc143711f2325086063d41f6407ddc1f62062002c0c84dbc7e4216f1bf072dcad09a84e07bc2877007e08c82a5486013222fd1263682642652ff2692fc07cfc1835060e0187d7c183c061c4ce802e50c4106cac19f60618000ac3202fb1263672fd265071a8be8dac7b55a85fc207cf4183675f0c6c8ab4016a1ba072c802a50cc112e2ab01006c1ea1eb2302b41352c1f3a14cc85c81da30ec6428041e2407384a8402a58cc17e97e3071947c062780750fa2a807cbc4fca643904d843b47070f41beb0f200298ac04c4707cd8c1f03650681e61e722c2a30a3a81ff507ce16c9f9d6a01c631bc1b81765b10f833f00ca6470403b299417ccf87a87f47ec7b03a83b01c3a0bf07cac3bc02990c411e1765d2812a22a897ba42a041f3606f94007f0a02aa12b66218188cf836e4ca0133022c079f46fc8941f3a7e010c9c28e35ab07d85cac1f673287647f91ff0fa1e700dca45043985a81f25ca64309040788a41e7a72c67807cf8ad0a9dfd80748a01e7924308c8dcad9dc1f3d2b32a67f5001e9c20232d227079e088028be07d881f3c7f406e803e800791b92e92e72e62e42ab1b2201f3b2b01a42300db8728047803ec8c48a8bec6d42e994a01521a40b048f41a79fec4309040329944116f128069cc1c00073065b8cc04c151b32e62cb8cb84b80af803b1914132a201f227fb0818fe1001a417e0a50d87218043cc4f88889c02805e402bd2252bf2fa066dc68c2a5886010a226600a9635043c06d402a50c4126c001a8aec88c1c282b922132912917906798bd849819b30db95180419bb2ad06489fa800693282730f407be4207bec1ca1 0x1003082b4282c0030a73c1db300307011dd80081bc98406df0a42c1b4420a44283c0a288182d060902edfcc9b0008ebc00c1a418f00030a97f70050c7bc01c1888dc018ccc018188fd8015c36f00506206bfc01018418e4003060074a800d02380021bd00407a0c80607d13382b1081a81ccddc28f51752327f60a1d0021c5c1dc909f41e62c101af91280a3d08f48c5f9028737f500220ce0011e0e0001d8519c0720770a3f8dd86b83c0222e762075f81ff6004501e4520c071686b46bc28fd2297e707ce428290a1bdfe9fc58f5f808e400cad000c52b7002557fc0601b570d620aa4ddcce48dc1e3a07e98029d488122833b0a1a4286a0052bb006070076e00181b80361d5010062e500a06e0a0b80241b52c80201b036150a0100606a0a5d801c19402950c410062720063e30061f70071bc0062280053230043230033710023b301e5c4a9a3271e42c9a81ce720da4cc0ab87bc18243640a2dc25ed072d41afe2aa2603be3bd3bc070c9d8c2961004a591e3281ce63681ee2723352ca889c443bc3bf17317100db7540552e98e81060e406935941261c99842aa2782a227f26e27a2621e00738cd947ac1ffa26520c8c8f12d450c5846f85b9e9c390282f0a0c023ad06ca43e17c89b49f80187b44848901b2401845412427d26c2601499036e152012a727527f2773202394b2eda7439046f01cbf32806bdcd8479c1ff626326110a2f22f00a2b49a49e89e4032a5d415ed16732e072dde885b0282a06c90282b1e90048103422fd27533e1690f43603b31e523633a07fec28ac2c1ff82672ee00f453343fc72e71b926c1710dca6480403298c810ca642804aa90e01cb923633a16a16527233c1bf3b11e10085426041d750a1bc2fee32996811e223706bf40247186ccbd81cea3212680a2c4216b072d859c1f793ae23b22f079c01ff400714632026726023426e23b36f2a80720076422048f84f72a5d0e41072b01ff106bac9ac5848d42d400cbfc018cf8018d88014ab4014d8c010ad000cad4008ae000af22c27a27322e22d07badb65636a4d6a820a0f07e4182e07fdc1fb177907ed41fb20619c186307b845b44fcaac2adcc44d44e01f740728c19c4cc00ae)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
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
