import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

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

The `CC8` compact linear-resolution verifier is adapted from the merged Erdős 107
proofs by @fastnormal1 (commit 011febd09c).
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,true)],[(1930,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400ea0eb0ec0ed0ee0ef0f00f10a84218043d03d43d83deea3192c10aa0eba878041ac2ac482ebb7268107e0af0b10b000dc963044802e9d4601a7c965a043b729e01ca8d96b042ea14e01b5ca83a042d4c8601538421a042dd4c601077002ec2f000000fc10bcb84c62b040261d8c10eb843804afdc9769043b726201984c62b042a610e01002d02dc2e02e6ebb722810bd0bf0feba58043ae9ce01071ebfdc8a0403190941ba7c64b0429d08601874d92b042a1d0e01dc7f96b043b71d201743c62b0400a50a60a70a80a90aa0ab0ac00fedc4042b42b83fb716010ab0ae0af0b00b10b30659862109042d40219094100a6425042bc3fb60e010b0d8e965a042c81f402ea1d010b50610b60098755041dc2bb2f6596810b10b20fecb58042fc2e990e010bb06506298754390661d50a4100964330431508601009643704036194010fed65807b5884241c5d864a0403618d41758632a042ec150c86010b50ba743804b0610a8c5da84a0432dd4601758421a0610e98ac10cb75380661d4ca41d84e62b04314c8601c5d843a04006206306406506606706806906c06e070cbfedaa072ebb66c10064212041c261d90a410720ba87580540fcb758069d358ac13402dd9101272df65ac1875964b0765884241009642504059761a6dc0a87548042e9d520100b7544041c61f65968175fa7d965a042dd0860106bcbed87a0772ea1a41da8e96b04036a18c10630feda78061d258ac1ed8f96b07e588424100930015084819852109040215094100000003c1000001f04000017c1000007f04000023c100000af0400002fc100000cf043fa596010fedc78043fb72e01009876504000013c1009865304000027c100fed940772ea4241ed987690403b658c1621a90b072eb662c10d96528071f659681cbad96b042ea1d2010ba8658042ea15201a8d965a072f6a1e810087541071f6152810cb75480431d08601b7d965a05d6e98a8174ba62a043b6dd2010c752180432dd0e01521630b0661d0ca41874963b0618ea42c1748632a040298c9419632109043fb7120175ba63a041d4c8601dbe965a04310c860153ba62a07136d4e81 (cond (Nat.blt j 2) 0x10069869c6a06a46a86ac6b06b44b038002ea1c811690ab1b01b21b300edcb2042fc5b44b86f459848c3b2e1e010bf16e5448d787c965a045f1db5c864a041d82ea10e010edc87805cdc8f96b042fa10f64ac1ebfdcaa06dfb612810feb75804017917a17b17c17e17f1a00760771a41a51a71ac00da9670403e619411390f60f8b7da62a041f0c1b7edaf98b044e0c3459036a18a0113b0b035f382ea1ca0113700dca610661c842410fb0cb7218042d508601137b5ca64a04190016e16f170172173174004321305e07200d9654044bc5e469803b7250100dc953044c84ac032594011330edc65804025884c1dc6210907b64842410b8603f01eea0f64ac10ba8518042dd442010b8321805460c8281b8c643a06590c8241004f44f84fc58058458c01d0c841a74d92b0661f18ac116500cba93045982900372a441073ba8c96b042ea1ce010087421069d318ac107207300873230760fa4ac10fed87804c0eda878076a3e5ac1a84d92b06d72a12810edcb5804032dd40113a1610edc758044f05b31d364ac116e0ec7438043ebb3f69e810ad004a04abfb6a4241edaf96b044c44da0f698a810048448848c49049449870a712c12d12e12f132131244d44d04ead7698a810cb5218043e85984e45a46cb8da6b04a2cd16b3ce4000fd0fe0ff120121122854962b043b6596011261271280cb8548044ac4ab72ea5a4112d13213385a962a042e14860113e161cb8d96b042e18ca0174b863a040258c94107432180616a58e816532109042e14ca01003cc2d0c86010fb006321206d3298e81137 0x1007c47c87cc7d07d47d87dc7e03dc1941b48a47f07f42e87fc2a00261d1412381b216f0ba12c00da963054b7c965a043b72de012331fd17322422043ba62a048bc5b48b1d6e99281075421804031d510154ba62a047f832d50e0100cb544047bcf0cb421805a1ff0edb878043b6d0e011feb8d965a06d3698a810b300b8544042f82e1086011b984a962a0610e58ac17801bd1bf1e11e21e31a01ea17e0c69469fa58842411e32401ba1bb1bc1bd1be1bf1e01e11a91f90b75438042fc7c479079428879c6ac1c08844e06c428d50e18ac11b21f21f3a8f965a042a47cc787b7ea1e810b30b40ed7438047a1d3698a81006cc6d06d46d86dc6e06e46e81a03b44dc1847ac5dc2e41a46f87807843a03b87ec68c5f04f41ac7b05d44c80218c94116717d06406b1751ac06d06c06ffe92109041b403618d010751a21f01770c6e82845e059c281d60c8681006b86bc6c06c46c86cc6d06d436ea1e010e71710b31b90761bbfedba990439c5d45b83b6dd60107517616e1a50661721a40684c1f460a10a21731620ecb7580458bfb2ea64107d28d0fec758071fb61281)) (cond (Nat.blt j 4) 0x402aa2acca4d62b047884b0714918800aa0aa4aa8aac784ad3aebd96c1baed65a043fae1e01233b8ed94a0725358ac1943d62b06df250e8100a80b302b04a54d62b042982aaebb71681009f89fca80aa48acf42ea7b5ac1441f829d425048027b27c27d27e27f006542304019509c12a32a526217f07b0ba0b900dcb87041f02dee3659281402a550e010a1954c62b06ebb25681bac965a04283fb594a41073231baed95a0655358ac1fd6210904035884c1ec9fd6b07fb484241bafec5a043fb2de01c54ed2b041d4026826ad654329041c512715438c89bb67d96c14c026426526626726826926a26dbafed9a044d002a1d10106426d26f879654a047c088372ea1241221229a84d62b04f2222290a01e322707516307f3818c023f26026126226326426926b00edca40403b69941060ca8d65b0540bc4498c9905881a50ea58a81741f019802e9510100ba542041e5de6543290550e58ac10ba42180402e15181c8d954a072e3596c10fcb878072ebf66c1c7da43a0767f99681fe621090769398ac1008ac8b08b48b88bc8c08c41fc2fc8d83cc8e019ffb6a1a4100dca8104032a1c8100cba830403261c4113f0f11e9543b725e0100eba93061ce58ac11a70ec00eda97042dcc8601125feda9690403b6594154a962a041806b7b5950a417832108601c8d854a04037215c1c54d62b06e3695281edaf65b07d950ca410ba543806df150e81cbad65b046 (cond (Nat.blt j 5) 0x402f52f62f72f82f92fa2fb2fc16a1aa07e07f2303203211be32313222a1bf2741b11645803618c0106300d6535041ec49c4988bc40c1d951e50f50f712000dba530400fd0bd0ae506a402f02f12f22f32f42f52f62f7baed98a042bc3b48a8be8bf46ecb9c3bc03661841009873504afc6fc03618dc100d983104d06e0f70b7a54d63b04d38036a0cc142df2a0e810af16d06606f278a84c62b0419c4a41a403650d4106500b94b98b9cba0ba4ba8bacbb04e47fd61610ba8718045c86c0bf0aa05e4bbcbc06b4bc4bc87fe1e508681879652a043cc28c99c6b0beca903c8ab0c0e12ba1262ad17e0e30c7321804acc588aa8031949410f73c794be85a42906c81f8036a15411340fc0670f33c1881ec3ac2aedf255281176dc9f65b041eb6950ca410c18c9b1c7bfaea5a41641f83f5a7002bb2bc2bd2be2bf2e02e10a96548042950860116d0780b61f32e41a12e60611ed0b800dc967049e0a843b69520117200dc6530403b72d812ac27f22800c632506ea7196c10ef2a4b7c964a047a83eea1e012ea4d81a6b54c63b041dc3c83c6df290e8107c241dc1ec723e062b8ed65a0403f659412803fb2d01130ecafd9b041c43b2a1e01 0x100c9cca0ca4ca8caccb0cb4cb84ec5ecaac6d47cccfcbac6f018c93323333343353371b728dbc8f0bc45b4c84788d80ba4a98ce86e0af05d8ab4cf8cbc5dcaa0db4da8d9d454317c13c084f85805945885845c0d84d887e489459c58c032632732832932a32b32c32d13c1bb062205e8980aa87c8cf8ba8cc4cc87bcccccd08ecbc05b0c80784984936e33f2a517532e1761f02bb4d4085ec5f05e4bf07e088c890ce46c4032532632732832932a32b32c2a232e32f2a32b42aa2f533033133333b3352ab2b51f633c2e72a43382ac2a82a632416e32013f36a13e3672b1c5da64a0403b6984127f2e20f82f833f00fea65043faa1e012b72b8a84e92b04ae002ff32032132232332432532617323907017b1eb3372e31b46cca8caccb48ea1e594e810fd12f0bf2f62a32332e027d0ff1622f033e16d22c2e92cb9e61f58ec12c4d0bb0888cdda4530d832180403724cc16c5f04cd900c9630043b718e0114c88c8ccbc8844a03f44982de0ea58a810e3c7da83a076a3996c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4033633733833933b33c326328287ac8f0d84d88d907b4d9cad49c8da88843988b1d2a18a810087547046cc6d8df06dc3add0e012e8baed87a043ae94e012a253a862a049cfaff71e81b5c743a0489c032d32e32f3303313323333342672b11f93652f133833a33b26840dd4d98bbcb881a4f1c22f71733271e82232332fd2693351ea3691602242253232202f00626c5f4bd4bd0bfc89893261f42273202b422800cb0cb4cb8cbccc0cc4cc8ccc9986a0ac0d90bc0e1853373381f533933a2673742f63261e73652ee2ab1f62e12321e22682b21e92ac1e413f1a93361e51aa1e61742b61be1ac00dc86104c9031a62fd1f20eda758049a09a49a86f87fc032932a32b32c32e32f33022622733433733c1b81b32eb2aa1b53651ff1bc00ca0ca4ca8caccb0cb4cb8cbc190a2622ac3602ec08ccccd07c4cd4cd8bc85b8c8878c98c3a4dc0ac4d84a9c990cc05e07c8390af44ecbdcbe841713623631721fa17322522633b175174 (cond (Nat.blt j 8) 0x403b93ba000002f04ee8eecef4ef89bcfa42b10dd94a810f85cc80f8cf94faeea3196c13a037fb65da410720edcb4805d0e58ac100dc97306eb25d28117eb43c62b0440a8521806e1718ac12403af3b03b1f65210907194842412cedc5a03ebfb658241521960b050ea54a81a4d952a05000ac10dd48681852960b042d0c4201317520a0403a13a23a33a43a63a73a82a70752363ac3ad3ae3af2383b22b6876210904bfcaf0ed07bc9ac4c06d02a19520143a862a048ac6c4a543762b0552a18e811a836936b0eba5480661fd96c136a36c2260660eda748043b690e01369366067161165a4d862a0693658a8136f37000dd4dd8ddcde0de8dec1a48a89ec8ace80e84e8c8b0e988b4cdcbd0ac4ea48baea3256c12f423f12426a1a822e0a85438042a190e0117f1a522e54a862a04b946a088caa901f12a933c06736b621930b048ac7e8da7fb64c24122c75a864a04be42a4ab74c62b04b8cb883ae9d6012bc0ba7538054dd086810ba531805a2acebaf98b0721364ac1b5c843a047b47a87b0036536636736836a36b337647e89ac7ecdc0dc4dcc8ac032ea1412791fb3751fc3262e32a03781fd2e40f400edcb4048e47f478ed72592811fe32d2b60b033c1fd27bba8c63b047f89e4aa43b6e12012c3b61d601873d92b0402a1cc01876d94b06e1f65ac10eb875806d71d92812b0b5c874a0721f65ac12a6 0x4043143243343443633643c43d43f1cec03848f8043043107943243343443543643707736b07654380518261f71ac143a43c3be60cd0ba9088fc261358ac1987d62b04fd8c886d9816d2be077182e88e4cc6eb261681010a90ad0b10b50bd0c10c4b850ec3f801d50c810a937243543743d3f31730a00752ff0772e50780097545053548d4ae952a1ca81009872506086582c1872960b069765d281ba8c62b042d50c60100b5434050c5c82c10b53108043b694e0153a821a0403fb3fc3623fd3fe3ff4204214221bb3730da8748043aa1d2013624244252e24272a500ea98404ee8a887e0fc8abd0a4190f8f7261da412e142b0661f92edbac975a0488c7e8aa02d6d7261281b5c974a04cc018bfb658e413a70a84328042a58ca01f63210906613d8ec100fb8fbd73353f13f33f506e3fc3b871800da984041b81c4ee920912791ef1351f907400fb4fb8fbcfc4fcc3ae9d2010a8752804fd8fe081ea3b71a812a512a2ae9f196c13340a752180759484241250e9d4a811151c03e43e53e63e73e93ea3eb2793ef3f03f13f200a987104be0190d888c819c1981a0ec03ae90e01068485c81931950ca4117d987c65b04cb0bf325f596c13a90a9752804300ef4ef863bf3e03e13e23e42f80b11dd3e83ea3eb1273a7789e4184ea8d8a1d658ac1103ba61f596c116c177ba8ed6b05c)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x101298fc150128d29129529929d2a12a52a8ce098cfecfb12b92bd54b04b10e13b83bb0075430041e918d600a86540518d0811acebe1d658ec112e46b1230ee00a8752041e002a5d5810ed9758048a87a83b6e62010bb0ec6d83e8343b71920106eb97dc6b04fb83b6612010ed9858043ae5d601fc6210904ae8deee7b71a81d97fc6b046f612e58a813bdebfd98a04f8e96e59281011c11c51c91cd1d11d51d91dc1e85908c11f0032ea54147d0edc958049ace984af2e61da4142f3292693e13ba0eb9848047e8032550c11b420ef3aff72681fdc8769043b7216013ae00c85470610f18ac10119519919d1a11a91ac1bc6bc4e4be8eb91c11c51ccec048909cf90c850bc3a0ee4eb429082a93af546bae97192c13b51343b7244d4a3a71f80ffc84d62b0404624634644654664674684693381362223ab46e470cbadc9b051d4de43f8032e954106adcb876904ec2eb2612810eb874807aff262814325ff5ac11ef010e90ed0f10f50f90fd180dd44b8d80e8d195198c8d1a0192ebb2628116b4233fa3b8fd98769049202ecba8632e3bf00dcba507fb25da411ad0a60eca4380488a93258a811ea1e81ae010cd0d10d90e1f06037c4611f25fb5ac13e2 0x404ed4ee4ef4f04f14f24f34f40634f84f907f4fa4fb2ae2e80a14af46c4b74b80610783a9237d9edc6a042fc2b01d46a81c40321888100c621304032a19c1452c8c80fb85dea2e596814f29950a4106700ba85506ea371ac10fdcba5429043b6e9e011e30ea873804b8429cc86010ea5438069ed50e8100ea65407abf6d681b54dc2b07abf71a81fdc21090404b94ba4bb4bc4bd4be4bf4e06d1f43aa1d6010ab4214e34e406a4e616d4ec06c47a437a7b964a045d50ddcdb9fc6b04025d90c1a7b864a06e3b71a8100a7644069fb71a81178b87dc6b07abf6e2810fea7580404ae4af4b24b34b41ee4b94bb0f846f13b4784214221623d0c91d8ec8b9004ac4ad4ae4af4b04b14b24b31a036112c4b84ba0ea3e147646e3ba4a400a8742049ad08c2ccf8cdc4aa82a1cc6010b10f80bd24288b3002a1d501304dc2888d82bc2811a81c070e137447d36537f3fd182cc23ae481fcfe84bc7fc28c323f23d07e012a12a52a92ad2b52b92bc7c4ce85f0cf49a1080fd0fc52d12d81942d0ef4f803d8594fe4bb07d8fc02d47f8fc85a0fcc1cc1b4fec3b26160106d23b0651623ea853962b0402a14c01175) (cond (Nat.blt j 12) 0x10148948d49149549949d4a14a47d94b54b94c06fd3912846881dd14ec4784f40074212053b01dc2a1c860123f3b5331364510ed1c04a89a83a0ef11d2e1f18ac126043847416a4371ad3428402e1d4810fba758042a1d4e0100ba754046c86cc51ec43e112f08b4dc83bc9acabcac0ac4acaebfb22814a1c84ed2b046d004f84f94fa4fb4fd5292fb52452652c4a83ee0b61b3013e13e53e93ed3f13f53f84f91b50c919d48d49529c1b49853ad2e538719358ac13273ec32a42f42e0b40ea1b122816d24bdcbd43e610a582c106c317420a0404f44f84f94785213f84b532a4be4bc013cd3d13d53dd3e13e4798e9c5c819d3f948109d1a13912f10801a14ecc8cacc33364bf1322ae2fe2be13313843e5263262353aa2af2240804f24f34f44f64f74f842b3a60674fd4ff1ae4264b34bb3ff27b53a1401d50cc11302ac2fc2bc4bd3aa1311363ac43c52446423e3244294651b02334280feba78048cd0dd1850e41f91886ccbb8bc2df210e810ac2a2263 0x4057457557657757957a4e40043211055f95fd6850f969d4d53c91a55f53cc8c8894fcd4fb21b64ec1629431a0564fe5be015c15c55c95d15d55d95dc180b312ad5ed5f15f94c94ed4e54d020654ac5a422f466015bd5c15c55c95cd5d15d55d9f4aa28b5234b857b57d1792b953142b53a4e35380f15334bf36a4a83684a72568168d1955e45ec7985f4025d80c1321960b061258ca8130e17d3721f58ec1ed9f63b0661fd8ec12323f55614bf0694be5a9f64ca8123f0159d5a15a55a95ad5b15b55b9746d0754328042d50ca010054324053e11fd5bd5c10b55c8ab45b8ab949549938d0814bd2e14b44843994a04b09db661d8241d987639044acc85d82c10a873280499358c842410a763280402e9d4013b412e0a86328076618c241217630a05b879632a0661f4cac1ed321090725bb4ec11f52a6ba7c96b052f149c2e9c86012ab220a7c962a043b29d201014c54c94cd4d14d54d94dd4e11e94f14f54fd3cd2c089504ae0fedc98054e84e94910e159372ea16412f10fec988049d94fc48403661d4100d986505190bacfa13d92813dc6bc3ee90e01bac964a043b43fb6610ca414b9c9fed6a043dc2a10c2010a84318052d43f25d201d974309075950c64147b4fb4794781c29511b1)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x405b75b85ba5bb5bc5a45e15e35a73b05ed5b00b7541805f118857ffe4c842416aa1be4ec14a43fd4af4b0197947016c56c96d16d96e02853955f96f16fc2fd4c13995ed081686d3218e812a65a93ad32a0e8100ed874043b5d520146b47f4aa4ab5e075da62a0405ab5ac5ad5ae5af5b05b15b24a152f56f5b65b75b85b95bb5e253053457b5e45be3e23e40ecb548055d97ad7b025b347b5e05ef5a552d5a9016a56a96ad6b16b56b96bd6c01e48ed6f836594e013fc42456c52e5b35b45b55b63fd52d5315b85bf5e13e55ec3bf5bb3e73e10edb548052ad18919129d2951e5788e5e1854963b0432d50601548632a057c52cd520c868146174ba83a0405a15a25a35a45a55a65a75a8071714d52f16b16b56b96bcf563743150ca01755f1156a3e623143b412990d92f01d50f50e10e50eb19364ac130fcd0b558d6e10bd69d5a14b17b094755af5b65b20ba6328053fced09475875932b054c11d7b64c8641fe9321906a1b64ec146c5b6da6e93b050a89db1f6992815b84234f63ed5bc5bb015dd5e15e55e95f15f53f51f5689694ead6850b94e53d88a52cd3dcea8fdc2dd48601529161d7192c13f7 (cond (Nat.blt j 15) 0x1017d97dd7e17e57ed8812f6a3259681b8c965a04da93f0da58e7f658c241017c57c97cd7d17d97dc2cb98c842415205fb2fd4f70e13fe3bf4f85296270ba5328054813e0fb179aa1758ec15e962d4bf3f13edda5e63b044c7da54a057d005ec5f61ab0613b4017a97ad7b17b57b97bd7c02e528148d1951dd2d58856b57d52c97dc1a4ca0bb15c9080d3335b31f72603ec4a50f75e10b163237a6235bb3374f8ba9c63b053e41f07e552a4ca8107e43b4b11e21e300f653504bb10ec2ea0860154c932a05086a364ca814b53ee0edc54806e364ca813e300dca5106df2952813f30cb821804eb93c13b805be5e05e15e25e45f2590c53dd0e56857ad0c9d5625663fa3fc0d58c25f85f70eb4235b726e4c05bc5bd5be5bf5e15e25e30ac5623f30774e25e85ea5ed5f05f85fb5fd6204e04225b626d4805bb5bc5bd5be5bf5e05e15e20ab2283ef4715f0513d54fd7cd5fd1c979979d2917a17a51cdb5605644a54f74745a93ee4755aa5ad5b35b526c47626d4785f44f90b743280588e1d24cac14f84f9157cd7d12ad2dd1a108d2d97b13b1d3298a816254e90b75328050894c5888bc75d93b058817f4b5fb 0x1018c98cd8d18d58d83f0756d63d63f3f25fb5f2443ed854e9cebc528e95784dd0f90063063163263363463563663700edc960469c2bd0b55a98ed3e18f54d49d56e10bc8e57c17c4de57e4d85199484488ded7e92f53ed99cdb8cc8fc0f627560621879532a04f46237e0c3d9150e98fd52cceb1a1ce8985be58f872574cac1370018b58b98bd8c18c58c98cd9e43b88f54f469002e1d0815310ab5666391ac3395f507562312b36dc95d63b05e36d36153c954d63b06e3b656813a606acaed95a06dfb6568137e0eb721804fb12ab727d8ec1fdc960906df24ca810b6018898983c54c18bd9a94d94bc062062162262362462562662753b3a962c62e22a5280f25ea5294ae6385f85eb5f247e443a023b90f33700eb143a999c752a3f00188588988d8918994e8da58ad3a18b52ed49c7a57a4d814a0c00c963307fb258e41dc963090403b2a5416623735253e2654d32b07f4c84241c96fd3b07b1bf4ec1ebafc9b06e3b19681373)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4066366466566666766866966a5af57d66f1f5671c987639047d98913f96d94a87fd5ec58d6cd5e84a56bff718c2411f61f80198198d99c58858449f2e1d8e41018f98fd98198598998d9919955e4a66a66c2683a83702266204fa6280fc0fd5b26290fe5770ff576361362155bc4802a14ca010d8a951d8ca814ee2fb2680f106112712312613d125018ed8f18f58f98fd98198978062a10f90fa66c1d5d99999a43ed5849958943f088c6d8cf8cfc29440fd46e2a212012112213c123124126125018ed8f18f58f98fd9846c95d466666682a52e74f24f03a44f63a6dc6530904debfb594e4137743b13936a217530a07661d4e41018d58d98dd8e18e58e98ed8f15bd2c59b57e598598c2d55c17dd6f88fd1b138d484dd0ce01b54ed7d8dfd7fd3c588058d562d37666f5666274333f620e910d564693a5527283f72ea58e41fdc9639058594f19e94f42a54860108494365a6dc75e3b0 0x101a8da95a99a9c46ad6af2ec06e6633e23e942b01a81a85a89a8da95a99a9c5c16e9aadab1ab95ad0c19897fcc999accc12dd4c8cfd5d9ad04f84ff661d524122133416b1624ee32463313f1611603a3019f99fda81a85a89a8da91a95badaa88c1ab0cec1ac8c99819a0f9888d0a0e197a9d06366b2e31ac2bf3bf2f453a2f0007521204adc9c05fa61f0cac14d5a7b965a0616e58a811ac0c8a5250067967a67b67c67d67e67f6a02a33e36e65b36a56a753506663b6635ed3e147d5b24232ff3ba26f57e07e06719b81998bacaf8bb0acc3ae152012b12ae1aa00a8740057a88f19bc2819a41fedf215281c85d32b04067467567665d5258ac15bc67f27edc976390406716726736746766776783ba52366d0a8542804b899f19f8cb58c98e85f87c8c941cc427a0753ba794b17908b57957857999a0ce512345e3235079078dc87639044d85c321f4cac1019b59b99bd9c19c59c99cd9d16e4c89ae99e47fd9ecc22d22162f63713032b1f26382c9806f47da6170cac1c9852090770c84241fc3210906e5b70ec1d96fc3b046c56f58fd09d5fc03a9d5010ea52080696e58a811f25b53251f31b5228) (cond (Nat.blt j 19) 0x101ae5ae9aedaf5af9afc6e48e88c0bbda94db5b91b98bd86e99e98b18b58b9ac09f0a0075213045e02a5cca013283bac97d63b048f835ba3fe56727237e62616b26e6280b20b385c932a045a006b56b900a854005af8fecce0180af406b26b36b46b66b76b82f61bf2326eb1732e2c63210905af1af8db59c95b18917a461b1007321304fb85c0fc0ec9780c0732e82e51e100eba740580aa6a66a06721758ec1b85c63b0555ff0a90aa0ab16001ab1ab5ab9ac1ac5ac86acf5b16b76b96755676a32212e10cfb0b98b90bc485bc233849653a0406a96aa6ab6ac6ad6ae6af6b06be3e85f26b56b76731aa66b1a94336a13f14695b15e16b300653270473ab16916813b1662ff23001a9daa1aa5aa9aadab1ab5ab8adc5bd6b57cd7c1acdad56bc6a19c4fc4025d8cc15bb57c1a667e1fc2bc0076322044e8598ac4ea14dd6d81a99c88981bc29d4ca0106c2bd01a8da91a95a99aa1aa5aa87ed7bd6fd7b1abdac4890fb45d4bb9995ab4f917dcf896f06916ec1b612594a8106a3a51631621351602f922a 0x101bc5bc9bcdbd1bd5bd9bddbe02f5bf4a8dbfca95acdaec9d82d01c8763dc987609046c06c4fce61f18ec1060082f01c90dc99cce91e4cd0d941cc7c08a01d02a029806ee6ef6356f06f16f26f36f46f52fe1b65a563a6376fa2a06fc1ef5f40692a26b06b81b50ea872804bdaa7b71a815a81ec6e44ac6240ac6606392a12a363d2a94350b16b932d26d0b60b401badbb1bb5bb9bc1bc5bc86ecbd50d42b82dd8d1bddbe4ca569d398ea1ab5ad58fc1b189188cbe81ac1a41946b4bf1c15b26d6b83a06606616e32af0c1e5457b2e53712f6dc97609046a965406e96ea6eb6ef43257b6e52f36f52a60ba5218058e4bd0ec4be8563b1c06e76ea6eecb876090469869ee1f18ec101b91b9dbaf721d82411791a31a401b89b8db91b95b99b9dba1ba43817f90b18adbb9bc05d45d9ab15f9a906898d868cf9403fb700100fedc207f72ea641fdc6539042ef71bd8ec10a95b33280f65f600a852207b2be62c1229724ca812730eca548049c480f31e756b23b3a242b6b113962f36e62e))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x4073a73b73c73d73f76122a6ee7d9b9d99da0fddc919bc2ec4e99a0ac13e8dc0b364b4c983a0528d7d529cfe4194d06306627906453847a3ad321ce813713be3a332e386ccf2b3b4c853a04637c3713723acb87c65b0721f596c12f90edc83805a9d1e20f254a813ab13101cc9ccdcd1cd5cddce4da5bfccf19edcf9d8028438cee0380cf59f41a453a43a50bb2f76a52f8c85d62b0539407307317327337347357372206776e4544c1cf0b89cf8a99994d998f8b8d4b59f102b23676fd754963b04db54ac181485d82c12a63a02b10fd311f2e9f18ec1649b5a52c54a873a04ecae9718ec10a5321806e5718ac1953c62b0661718ac10eb9538042a614e012bc853c62b04af0af4072372472572672866c7315bf2ae2a72f62aa2b02ac17e2ad2afa4b963a042a4f0ab2b101c85c89c8dc91c99ca0da8d999b4485cb1cbc9dccdcd89cb8ca452224605e92ac5bd37733b00a76540429a9ee1968126f26a26d2e30fea748049bc9c006fd6fe3666646ff7207217227237241ed6b10a4321804ccd6cdca0ab9ca9a95888ac1b998c54cc01cc848107f217650a053e4dc00195094146132200a8734042a0c8601839652a04b5b2464ba4c63b043fae92010eb983804aabf7194241 (cond (Nat.blt j 22) 0x101de1de5de9deddf4ea1e8c8bd88c3a06c13a58a48b86c538a9764ca8101dd5dd9dddde1de9deddf1be8bd8a8c8a58bc585af9e85e8e14e582c122773672413e23427f2752356ad23c4772363a56a522b22c0f16203ad2610e822d3fc0fe76c7660ff01dcddd1dd5dd9dddde1de5de898da9c5cd8a9e904fdaf1dfde84df5e9d0c0efdcd5c8daa1b4313e227ec63d62b06d325ce816aa1aa4314e30fb0a93218041e8025cc9c107a721960b049bc9c321f58ac1163591c15b0ab41848e8e8c4d15b82a1d0601832960b05ebd05cc82810b541080487366ee2ea7b92e42e54edf694e8160ee8ef4f814955ccfc29f654a8101d99d9dda1da5da9daddb48d84c9abddc5dc9dd1b95cc01d9be99e99ed6d59d06ded3258e812f72f92ea31ad5a811dcdbcd32d00dc865058812c90901b81bc66f44f83334fa4a54f93ab3e94fb15cc5636f0ba54180551cc86815612c3ee95201189a007607617627637647652306e53a53a612b66f6747715fa76b76c76e37b7b07215fc6bf67537a2bb4b64ae5af379289c90819ec1a8da88983d62b05bbce99d2a18e810fba748053f099321fb5ac1150fc48cebb217b4ac1 0x101e91e95e99e9dea1ea5ea9eac9d0fc59e96e05c1bb5ec1ec9185d99db9885189f63b3ae3f02b95a73fb3b27343f36602af6bd3049447380a96b81a46b9501b04b8ee931bd4640b04f60780b1636542b83b6e92012e3542b96881b162a45340784293ae1317703e82a55cd9ee9f596c13bc06f6f53f73fa4e607001e85e89e8de91e99ea18e1aedba9eb5ebcead8f48d43fc8d09849885cd2921ce582c16b11641690cc853b1c943f4d3b92b216a2a10f34f62683b117cec9f63b045f8077e77f7a07a17a37a47a526e32076b7626356e77aa7ac43357943b6b73ea3ed321730b04c8c0258c9810fd6b857f72c6f13ab6f27740cb23e3ad0700b63600b412a3a742254a732a04077a77b7a06e30c3d44fd8b0e9c077977a77b77c77e77f7a01f96301656e27a57a75746e90f43e522c73b6357293e82a46b25721c8b48e48e91f1aa85893945804f453b076606c2aa06b3a40b27e21236ef0dd258ca8113d3a562a)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x101ee9eedef1ef5ef9efdf81f84699f95f99fa1df1ce5e91e9576e27ee5222782797eb77b289e89eda8d1dc018840c15633797ad37b3e33a2d986109052f09e8fa09ec9f772e9da41dcb8639049f1ff43ae1860127c2b62a227e27f1bd08cdde891a85e999cae0df4a811d18b1494a8de9d285cf0a914b007b47b57b67b87b97ba1367e57e05eb6ba45af16e0243a5642e61bd37901ecded1ed5ed9eddee1f90df05f85fdefd9f1f85dd1ae4deddf5027e6bb5630a96538043adb8c7f17955ad4a4a0fa01ec5ec9ecded1ed5ed9edca85d95b805f4e6fa7bc7bd67a7bf46e6b97e53717a537377373077b6e64f926f7e237a3bb1b162053b7724360740b600dcba304deb6ebb66c11a53734f81e6dcba439043b2dd2011cdd41a03fb2d2015230f43770c23f23e70e553c1d58807ad7ae7b27787b73e213907e0e43b601eb5ebe97258a8153f7b7ca5d62b054f007a77a87a97aa7ab7ac7ad7ae42d4f06f07b37b55b66af3677694ef3b1531fd6543904f84ef02cf72e9d64136a3bf3ea7721333b036b 0x101fa5fa9fadfb1fb9fbc6d507f47f57f76ef2be7686a07fd7255796b411ee5ff8989be9afd7f57f19d88cfe61d4e41369674060d4ab422687715ff7b74787ba5334b44707b97b64b72b42ab24c060bc484a01f9dfa1fa5fa9fb1fb5bb59f5fc9fcdfd59f99fdd99c8da815dda851b51dd7f85a11e1a89a91ea59e5f8c9c49a407e67e77e87e97eb7ec7ed3687aa35fc5fc9fd1bb19f0aedea1d959f59f9fe9c899fdaf15d9ac5a80216746c7e047747667827447b2b27662764784a56664bc7bf4a8773060ccaa4601f95f99f9dfa1fa9fb0995ea4c7f07f123e7f36eb6f676467c7215756b01f8672118d0183246a3f6a5d963a054bd9c3e61d824127b2a32a401f89f8df91f95f9dfa1fa5ebde9897ed7ee7f77f07326e82b77a47616797f67626fe6b85726ad66f2a715ef11cd1d09c59899d11c99b19b94b469c6876d93b0418284a30fafed86390697618a8101ef9efdf81f85f8df906a857e97ea7f37ec6e42b37a073d6757f27a96fa6b447d56e6a967066b46e1a398763090418240f6f987639059a149e97658a81) (cond (Nat.blt j 26) 0x407ff06080182106088182306090182550c281828060a9c99599888842e56f67a060d969c498cb018275bd7f67e9060e0183e727234c7d964a07b658c241d96ed3b04b94888186262a7251345eb5ec5ed7bbd96fe3b076978cac1fe321090407f87f97fa7fb7fc7fd7fe3453250c18200608418236ff0662b922972852543d626060ad9cc182f060c5fbc183722d22a2285e87b722c01fd9fddfe1fe5fecc0608018220608418247e063c7f04a72eb6fc77c060a89b007f57f67f77f87f97fa7fb7fc2e52c37ff06085bf54f4182372a7a97241f577e060b58b018290fd060990ed6d10e9c8dd2a58e8142f0b842e07001fcdfd1fd5fd9fddfe1fe8b8c97fe7702e47fd7ff06084dd5f81cf1edc182706090ba16c9ef4ff4b98bdcac4ac8b9dd2b621a760a043ee88601bac962a072eb58ac177f0fed63804ef4b9cac1e883f25d601d9754390407eb7ec7ed7ee7f07f22bb7f67f77f91b74832e06f172077f6fa7ff76a5e66a16ff6a263a4386a323c7276a432357b0a76b66f97e56a567a0ae4706a64e16e94734710a96a87e47bc73b09ee12d52b42a82d12b807eb7ef7737ba7b84b9 0x40060901825060a8bcd9442060b4182f2be2a31a573d060dc00608c1824610060881825060981827060a0182c060b9eacd77f2f3dc9875905ca41c15a58e0d2f4625101835003210304a060c47ad19b594c424142f7e07642265b86322e92ea)))))

theorem ok : empty (outer blk 27 500 28 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 500 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert p0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert p1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert p2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert p3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert p4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert p5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert p6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert p7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert p8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert p9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert p11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert p11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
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
