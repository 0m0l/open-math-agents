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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004bf7190c2410064325044c506000fc0fd12c13912d0fe12e12f0ed9858043b6612010b506212012e121859643a0616590a81cba854904025d80c1cba8769072ebb66c1cbad98b0403d90d4112a07f421610b041fc02a1d4010a87528041eaea3192c1987c64b0429d485d82c10afba7c64b0772584241064874963b0429d0c601843961b042a10ca011260a5321804498018c8481b5c843a040318c941ba5c63b042e9486010feba580403fb2d0113b23d92c10ec87580400eb0f80edc87d64b04021d5181b87c64b06a17192c100a8522043b7216010eb875807aff72281dc9f64b07f72582410e785c942a0400b00bf0ec0e00b10e10e20a965480576021d50a010e10e56c0261d54100c654506ea7196c1987c65b042a550a0106bdc96309061d658ec10a96328041d4c86010e4d632109041d50ca01954d63b0615258ec154a963a042a150a014aea3196c1baed95a043aea1e01001e81ec2dc2b1765858007907a0a90b607b0ab0ac0a96428042a590e010edcb58043b72de010a9d642109050858c2c1b5c964a06df259681bac965a0661d8c2410ab0b75428042e950a0154a763a061d6592c175a964a06e9f25ac10ba8758043ae9d601baed98a07661d8241987d64b05085d82c10a87428040061062071072074c987609041981d0032ea4c10edc988040372a441dc97609076a1d8241876a90b0772ea42410edcb88043fb72e01b8c975a042e150a0185a964a043b6a1601feda9090400610624c1931f659281cbd965a043fb71e01243b6d4e010cb542806d765928100a69b772df65ac1c87d96b043fb72201fedba990432dd0a010edb75806df65928100000003c1000001f05075100000af043b725e01ebfdc9a043b719201009876304f000009f065d7192c1dc62109072ea5da410a9753805d4f18ac10edc7580771fd92c100000017c138000023c100000cf04000037c1000004f072ea58241421960b043a590a01c64210906ea7192c100ea963043aa50a010000001fc10b543280402d50d016432109042d4c8601 0x401ab1ac0691bb1e81bc1ad1bd1be1e1346c41ac6fc5b42d81d02dc2d45a41d45a83b6a1e01075879654a05950842412402ea58c106d00ca96304b13117000edb9607fb590e41b9edc6a04037190c1242d42c4867fb65864128b442f01d82ec1d02e82dce3d00b20f613712212000680685e1b01bd1b21b312912a12300edc9404695f1b31b712cf642109042b802618cc11a20b01240ab00edcb40449c5997ed9f64b042c80372584147fb6582411af0a4062b5c942a044d81883b6d4a011360621c2be61fd92c10b1edaf98b041a82bc1a02b82ac2e9c8601a7d942a043b69d6010a31290e70f10f3005c45c86846b868868c6c41d40250c941b5d942a0468c214c86011af00532120469432d48601b5c943a04690037250c185a943a044b2ebb7268112907c0eba858044941cc49801761681790f517a1a20f7243e952a18e810059059400000fc11731a01741651751760f90fc00a9866045a00261d94117500cba950459c025d90c1071ba8c96b04032ea0c100cba850772ea5a41170cba9639072e61da410e41230640098603043d81b5086182c10f60a98428041b81f81803aa1d601a8edc6a044f4014c85810a85218042a14c601582e02fa1e590a810a872180485d0c281217640a0610e582c13bfb590241879643a06ea7b5ac10a8732804c85d82c1063168064066ba8c63b041982a0c8601067839642a043ae60e01b5c983a077261da4154497f7190241) (cond (Nat.blt j 3) 0x4023223326226f2632342642652351f50eb1a51bb1b82382660f31f30feba88042a89a46fe1ea5968123a1ee1a4235181988e1b974c63b04183f718c241232008b48b88f49a88f88fc981b2332610ef2371380764328047a85842a5d0a0113d743960b044d821d0ca0187a964a043b82b43b6ea201ba9dc6b044a42e1d4a0116e00890895e0e22342612352362372271e70bd22922a2381e51380eba828042f48b72eb726c123b1e006000a98220402a614811ed1e998c642a0726150e41233b85c64b046a81d950e01232c65d64b041d216a50a815c5b82e14860122112e0a975280401f71f82272342282291fd22b0b8221b97c64b048b8324a0e92001f51f622523222622800c6420047e88a02d47f89215430a0421d48601759642a043ae5d601cb9743906e5f10ac10e10a97218040007543305d5258ec1dc97439046d001e81e9000002f047dc8907e07e47e85f45887f41d950a011ec1fa1630f12261a4165dc65439044f2e1f196c113d0b87428043ed50e582c10b50b87218042c87e47ea1ea50a81006fc7807bc7f07c07c47c81e45b07947cc6842841e02dc2c029468c6a7fb6a5a410b41ac0b2321640b04021c84810ba821807b5bd0ec1a8d632a0401b91e81f51e91ba1ea1eb0043212047e04d05842b86e87ac6f9d6590e810873218047a81eeeb25d6810ec9758047a403b72c8113d17c063b5c973a0419dce590a810674fb27d92c1543c83b65d6010f0973d62b04297b5884241 (cond (Nat.blt j 4) 0x402a92aa0e32b92e62ba2ab2bb2bced6f54b047ecab85a0af05a849caf45c45c8021d0981141f150c84241b8c643a0492071851180eb0ea217650a0402a32a42b32e02b42b52a92b72ad079283b44d069d085942c1fed650906a35952810eda838060ea50a810b8321806e3250e81c9d654a0402b727c2ba6532109041c5d2594e81009dc9e04d4a9cad0aa0aa4aa89f44dcaac8e44e4a84ab04f84f48ec5806883ec2b89809845848d42e9b06d0640ad547643a0550dd0ac10ad0054320048fc2e14ca0123f1f407412d26116b0f0008543106a1358ec1fed6309048618c2811fd0b5a8d642a04026d26e27d2aa27e26f27f2a01e01f6708989cc4b4a849d03987e87ec1989de618842411e00ba862804889600a876104180321d0a010a70f25f592c107f1ea0b51fc0099c9a09dca909e09a49e49e878402e1d8c126c27a2280e1b87c96b047d87f49bc7b88b84a802e9d4010ba74280591f000dcba3048e40261d1c1ed9630907f658c2419842109045ac2ea10a010fecb8806a3259281ecafd9b043b72a201ca7d64b043b29d601009cc9a25d0842411f3754210904025d51411f3 0x100bc8bcc6c0c88cbcc8cbd0c9152f83262f92f52b51ab2fc0f12b30e20f00c1886b05dcaecac0f0f30ec0e80e10f53271b90ed2fb1018ca0f223a18cc81e43a9d0e90fc0e4089984a448cbd850e52a00f400bc4bc84ac6bcc84cb8c88bccc8c5a972f73252f80f62641696cbec7f06e06dcabc9b05d8ae839cac07f540eb2f42b41aa0ec0e10ef00eba8404180be43c0d983c62b0418070ccbc39c3983843e4480bcff7190e410e10f027c00bb8bf4ca8bf8bbcbfc4dc2b4ac0c846b8bd07c480b02f63251660084325043dc021d0d8113706a1c180188c2effdc65090402e92ea1a72f93262fa2eb2fb2fc1e000b873404aac6842a02d372e1da412ed2fb1a82ee1a916c2f00bc0054325041844fca2c4c84fa631952812a4687c5c5402a60c8198c643a046ac3b6e6201b97d54b043ae5ce012e4dc6f54b0402be2bf2ee2fb2ef2e02f02e417e2f22a02e52e82a20722f31a42f41a71e91632a72a81a827c0b81210a20b40b92e7068232137d54210907d5084241421530b044cf25f552c10f8ba9c62b04025d5101753960b0421d4ca01ba9d54b0402a50801008753404b1abb87ed6b043aea0e01503ae0ca01b8c973a043ae90a01bac654a0403194941dc6530905ce594a814c3d82885))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x403633643662bd3671f92fc07e0e117e2fe00cc8cccd88dbcd8cd94c80af0ce07c8d987d0d9c49c7ec7321860b045cc2ea0ca01a8d643a04032e32f1681ec33e36b33f3303603612f11e73343621ef3351f02ef0fe07e1e833812d06b12f1b312833150ae089448c8d84a4cddd133581b0d984ec0310c9413489fd0c842410a9732806e5f10ec1101d45d44eccb88ac7f84fb71bd0ec116d97c632a04032732833736433833a321540b04af0cb0ce8cc1d4c842413300a8753807725d5241754960b048b883372ac00c84c88cc4cf8cc8c8cccccd06d05b4ce4c9ccd4788ca078d4dd90a8117132a23d32932b23f130284bcc1f2e5d5241060323220fdc654905485902c193c652a0402fb2fc13532b33832c2fd32d283b724e012fd2bd1b332032e1bb3210ff087543804ae83a4c8c3e05c8adcb883bc72e5085432804ce07f08d4cc05ecbf4c848deea718ec1b85c63b042a4c86011a893c742a043fcbf0494bcc02f32f43233303242f532532608ad86b0be4c9cbe8ad038c6b4bf43c8ac4b805e03a43b43b8bf03c0cac7d848448848c62f71240fd 0x100eb4e887ccbf8484480c1b65c7d878c300dbcdc0dfceb0e80dc4e84e88be0be44e85805a0cf0337522f3a310dd8e9c7c8bf459c6b449cde4490dd05944944bc4984c84a44ccbac5184b473273391f62ed974d63b047847d07d8e908165286d1533c2c900db4db8df4ea8dbcdfce80180c982c08b4e84010840c137307407512113a12212c13812312f13028bd4594ce4c8ce90be47bcbe85906a8490898dc4e12684a963a05d2a58e81128dcba76904c86ebb65e813321ef1ee1f037e741960b044f8369d0601218430a07fb69da411aa3322c03733a037437537600987500552fb0a537632406a06b3772283261303781e732b32c12e13c1a513d2cdec5984d85c45a85c8025d48c11682ee1e40098527047e8cba5d7592c1821960b07faea5a41a87d64b046883fae1601179a8d942a06e3b65e811bf00dd4da8dacdc08ec5a059c59803373381711f536737436836936a2e128cf4dacbe47e4bec1e8d84db07f44f1f2623203211b023117a12c1b50c84241304df25f50ec123d0d052152582c12ff320) (cond (Nat.blt j 8) 0x100ea4ea8ee4f98ee8eaceecef0efcc86582c106b1f93ae2683bc3af0096426040250c801873942b047acef4cccebcac04e88d82ea1ce0106b3bd3af34d884e88e81a48a85e801d0c94113a1e113b1f62b00075436047d8ce07dc1d43c4613b13c1ef00ba532054ea58a8123385a963a0402ea14810642e11f000df4df8eb4ee8eb8dfcebc79ce8cec4cfce90e9cec898cd84698eccaa0ca0d98d9c7808b8cecaca1ea50e811721e81353671a41a32360ba853804da49cc1807c14e1d0a813bb2301ea2311ee2201ed00de4de8ea4ed8ea8eac1b0cc82f0dfceb4cec284e8ccf418cee4288d00a97520468402a5d50124eb08f4eb4a88d80d84ab06e8700a98500423ae3af17a17d17e00dd4dd8e94ec8e98ddce9cea09e41a02e07bcdecea4df0bd0dfcea88f08ec5f8a807e8cf8cfccccaa85bc5ac5c0df89f85f4d805e44b87c89b45946b49e09a06a725f58ac1fd6210907ae7f5ac117e00dc4dc8e84eb8e88e8c8accfcddc8c4e949a4dece988e08dce9c9f08e8ceccbc8ec7b859c4d561691f5168084906dcd123122121 (cond (Nat.blt j 9) 0x403f03f122a42042d4213f242242323a1f52f03f62b04243f72693fa1a53691a6c95d64b046981e07e00325d40100b9750041c4dd8798deceb46e0c8878c8ac6946b46986a069c6c048848c8e4c0fedc5804ed86ac290498f8c6a965c03fb71013e51b02f83f2365d6810c8542804ed81be16e9ce810fcb858072ffb6a81da7e64b071769ce810c53218041a803e23e31fc3f23ff3f33e43f43f522017a1e736b3e83f63e917d23be64210904fac8b86dcdd493ae3ad063a8c975a049cceacea45fcedceeca0611a8ca5d64b05f0eca53804ec84d97e64b0498c994fcc9bf2f65d68127100facfb0fbcdf4ba06806888bb65fd92c100ee4ee8fa4fd8fa8eecfadf2231f73bf2793ed3e00603e316e3fa1af16f17917017c0ee0ef2250dba85805b3b328cd96210905cea58a811cdfc3b2e160106d2e217323b23d3ebb8d942a0432e0860174a960a04861d028100ec0ec4f80fb4ec83a85b0dec9c0edc7fc8d4cec3b6e1601164b5ca73a04ab6e1f65ac11631643ba1fb1fd00dca71041a4de80260c9c10c8cc7fbfb2582412ed0701fe1ff0f9 0x4046d4324624634712e33a33b93ba22113b2a93bd1231733fc0f600dc973051acff2d725d2812e81fa0e7207b02847dc042d42e43d46a42f43f46046312c0ef3e42773b62261f94340a72be46526b36a0b24321672794363b873a942a04dac03661d413cac43cc3b660a010ed0eb821806e3250a813770d1a4aec1ec4ccb803b8b88387aff72a811e51f00109c9810d918d0dd0a10e10e4dd4ef03a07c83b65960143942c1680ad06f00dc967048a542a3483add4e0140ce42f07cc5cfaff71e8183a742a071d7592c11a4b8c753a04fa0b94e0a00eba5380403fd3fe43a3ff42f4302b43702bd4242b31a22761b243e1a10a75428046c8c17f3b21b30bb853942b04284fa0861502812600e117c0da7538042d803f83f94284354293fa42a42b3e12623fe42c3ff2be1b71d088af4fcc7b82ea1ca011b71e81f01ba0b612c12d2630af106d02e9d4a013ed06006118aa42d8f0680b706232327c27e42c0b906306400fd4fd90950c9098fdd09d0a0efc8fc78d0a4ff0aec6d02b46d4da07b8eb02e9d4e011b21b700d6545048c46ac4a32eb596c11ad12c1281af23e3e971d753962b04a90a18f2cc38d)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x404602792fd46f47c4704714721321839d1cd08508cfa0aa51d0c94d8d1d50a10a4cd8a88aacac03f89bcaa8ef01943946889909b859c4f44f86c478ccf05f06bc784cdffb59524108cd0a1f12a4065010f50f91e91bd1c118cbfccc5085902c116032d2a12a2a8d652a04043a43b27446a47746b43c46c4723e707a2bd12d17d0e22fa46e3fc2fb46143f3fe23f1622a43771ef4632b33b00683791f03b11643b31663f3473b95c64b041a889c8947c03ec194746e2ff27c46f3e43e54222ea24247a2ec2ef2f02bf1642f12f30fd0ff4270fe277121011d51a84ac5ec3811b83dcfc4581e0bd1370be2a4343b69ce01a75d64b0432bc2ed1bb1ba1b91b8a85d64b05c27b0fc010d51911c51950d919919d046a3ea0f646843b07e442f0190acc9f91b4b941843b46906dc6e06e4f010cd0d118d1c11910d5195198fa89f50e03d47cc7fcbcd19d0e90f07d91b07a0dc0dc85a07a47a88b09c47ac6b45a49fc7b9c00cb875045b07badd7192c13bc2b807b14e84ae43e41f0206178d9c3a8884684f4111b5493 0x4047f2b72fe1320f21ef1a61f01f1011b4a992a51b91f8c2a92722a72712e41b11e4011b51f46ecfc4ad4b1ee2fc1ef0f01a42a81bd2b71e01e2011a91aca911e929d1ed1b11f10b4c8ca47047e42b3e223a1ba3f047426942823b2ef26047f2644a0265ba9d64b047b0ba09bc7b4df49b86845f404684692a23264784a547946a47a47b3f52b2211b91f0ca51bcfc4ce4db0ff91c8b891f4cb8cfcdccbb4ad10989888f898c64713602381791b80eb872804a906f06f89d0690d907ac6e4217f26c0c416a46b27b1a827a0119919ca811d928d1dd1a11e11b11e8c9d1b51c06b46a8a8771950241217540a049e09dc6943c43cc3c8046346427d4a04754763f04693253343391bc3371a827e2a32a018037194c1011851891c51f91c918d1cd1d119d1d51a0c8d1ac4d080cfa91d8c9cdb10acffc8dc3a4aacd94ce0ab51b0588aa87e8ac8bd216a5ce812fa3383362b53340ed274) (cond (Nat.blt j 13) 0x404ab4ac4bb4e84bc4ad4bd4be06b4b14bf4614b52a14693b64e03fe4343244e342142242400975400404aa4b94e64ba4ab4bb4bc2f306926927543f26c26d06206026212754ff10c89e8c882dd3850f031d50a011e34ad3fe2e5127425352f836ea1e014a20edb878076508424118cb6e3659281c7d965a04ca90cd0bd4ee10a810edc748051c404a14b04bd4b14a24b24b307c0603f342942a2714b44624a70ea07d3f54362f942d4260fd4643a14e58ac11202a53fe4321253f62bc4bf3f83803b6a5412f506a46a150a90b8fb80365514140a150890c41dc2fc047d4ac4b94ad47e4ae4af2e655370fbd0949b52c0cb4fc4bd42a92d0bfd0883e4288fc803d951411213f22b83f40f50f70fc291a119f2e3596c14262adf294e813303e82ff0ab283181cc2ed0b7aebd96c1012d11e4a47eb8ed65a04bac8011d92952c92991dd29d2a1538c2bf0f34a943747c3ea42b4390f44aa33b2b83f24ab2fa42107b0ef32626f0fb2702f447e34b36d1392ea28acc3fae1e012ec2ed3ea3eb3ed0a6201f83c4bacd961ce58ac17cbd82dcc860143eb7c943a06df254e81327953d62b04bd6e3b65681 (cond (Nat.blt j 14) 0x10138d3c93fd3913d13d4e0a2613d90d51ad1b0acd1e0a88cec3c11c1488a95b46126f2a60854b54ac0600f12a3476464013c53f93c938d3cd3d02f50d11a93d528cce91bcfb91d10cd1c91c51d518ca9c3fb2de012a20eca87804a9804be4bf4ee4fb4e04f04f107e43146746837e4e54743374f64fe2734714e343d27408d94d993d07013b53e93b92fd3bd3c11b50c11993c51a4cd91ad1b91c50fc9f929658c84241cb8d96b0618ea42c10b863280404b94e84f54ba4ea4eb42b4610783314f033b4662a91f34bd4320e232233f43a1853601c5ec91337836950a012fd1ccbbb6bd96c1012d52d93953c93992dd39d3a01d4b4bb4e947742a46b2a14ea37c37b3e033a47f2af34ac0ebd1e4be04b881cbc88f50b0bcca32d3ac32e4f54344364a142e2ee43b0bf32c3ad009872504e961e58ca81176461f63210904be2a364ca81ed9f63b045d0985d43006300ba53b1384ad4894ba87d404af2e84eb4b0237879653a042e1cca012e92b22b13242272a4 0x404f752753452852952a094ad08cef50952811f929004f75265335274f852852952a4fd0b606c252b0ad8ae52fc32e10a013bb46847e47f36e52d4a24a346b0fa06eba7c65b04accb944884d002ea1c010fd1701224a7103f2e1e0110ffc4f1f0a02b346d091d11c54c91bc5cd3944b4d40f014854b948948d4912e83b2e1e015243b62af3fd4793783735263764eb1b306b13e13d013fd4813c54881b01b41a93893a804ef3284fe52b4ff4f05205210ae0645224a4112c4e9c3fb726012ec3724652bd1fe23d4732be0652e7a83210904b9c8f43328224364327273108c898804ec3254fb5284fc4ed4fd4fe0ab0614ff4a1151e11d0ef0ec4dc12d4b9418cb982a4f8c7f0294ca023273263632312612662e327400c9149d1a4bbc2986d47941d94ca01c65d43b0404e84f75244e94f94fa0a7753ed3b90f11f53190e91c0ae1f3600f512747516446e4ba4b10600f606547b1310750c73218043fb662012a6460462067166c7da53a07697992c106a16933a4af0af))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1014d95995cd4e15a15a41841812a52fd5a8feceecebd5b91892b12e92e4ce86a093b7014d54d95955c94dd59d5a0181f4a84be3f556953c3fa3ba4ff3ae56d3b84ab53a112e52e0ce469c83e140eecfb0ba863bc4e64e9a5d964a04b3f753a862a04053253356256f564755990fbe61d82413bc4ef4f0014c14c4fb95815b54c958958db6803b659414a24b84b93793b15353ef5631e45363f43b44bb4f93ac3a85673b212c43b46c3354623b55384b346e4b242a33342b1a100dba8104ed90e4fdd5913b0fe173bf4ed3f953a842a0550bd3b8841960b051cc2ecee0021504c1383b694e010f4a5d942a04edc247e4bf1f61c39963b6014a14e1595353c43443a43d469bac875a040526527536563528538539444891e52bd4e86ed4b4fac5c0dfd4f92ccea50c91f10e52b454aa4e142c42d4a932a1a71294b737398541090429c3ae14e012e71110a75418052e48804cc052252353253f5335342bb52853652c2f84e04e7014854894c54f94cd4d0c2d4d52b50b43ae9ce010feba7805cea10a813f73f542800854370402a14d0143753c0ab3f8b7c853a07217592c10edc8380519d1a11a60f250a8152e 0x1015b15b50a95f16a55f55b95f95fc1dc552f57242c5a057342e42b5a143347847743552a43652b4374a44a05a443d43e43f46142542dcb98749043aa1ca0143757346c4614634644a60963218052a11912a51952ad1990f51a95b519c05685695785a557a57b07357c474093c54ad6811f149d4994a405675685775a456957957a0720714f042757b42c3ec4f24f353157f3ea2ce4ba4f13e05a72f44f54bd56c4eb4ea36b58c253e46e4fb9a4f74f8b7c964a053d5084fc93e53e82dd0ca015a198631090618e4c2c14fa4f8427631a07fb64c2413f04f9a74d93b04bf8056f069529fed9639049014f54f95b55e94fd5bd5c01a019c44b04e64e75714e80032103055f0ed55d13a53a91a0ba52c91bd3811dd2fd38db4f74624e44634ae4b64f34bd5789843109053d44b91c4c9d3e91cd1d0053a53b56a57753c56c56d0650643a44ad4e34e456e5613fe3ff4e53b35724e73bd4e846653f4e16558c60043210051d8014c85010053210051cd5e12d11d91dd1e0e989c95cd3984a92c4c8c24b24f64f243e47947a47d47c47b47546747146e) (cond (Nat.blt j 18) 0x1015cd5d10c568d6c16915d56956981f8c115e50cd69c8a15e96a11fd1f90f16a54c50f54c90f8fac1a0fb05bd4d50e0fb95f4da45c15f031cfd929819d480de53dd3d81a54c0cb0ddd4b91e45d85e4f802a14c20106f2bc07207f07052826f015c55c96856b96895cd68d6901f0a5775a55a647d47c52f5303e93ea46246343327226e4e652712e23e4f44f512d015c15c50b96816b56855c968968c1ec916c5764305a45a543747c47b43952e43a52f43b4a814216d4fd4614624634650d1a91a519d1c8056f5703a942d57f5ac5a05715a15a207a2029c416b095d50bd68d6910d85b11ed1e90e0fb83854b51a50e52893cd4b91a10e8f9d29d4b1198fa11d56bd3c92a91911891842f42f93c13b90b0056e56f57e5ab57f5705a05a10790781cee16bc5a8357442e5a25305754324334f93e95a343516b47a47943757752c43852d4aa190893ad1eca8d2b11b92b53a51b51a52b91a92bd1ac031909414fa3f052a5284af4b04b34b14b2 (cond (Nat.blt j 19) 0x4057f5a05af5bc5b00a960b5b1116956cd5a56d14a9084fa5783fb65da415b442f1704343e74354a2424421015f55f96b56e96b96bd6c02a029d62423b743b57f5a35b14225673f75b25ac3f94a93fb4a85b30d1dd1d91d0fe8543d4640b546653b5bd0ef2119d4f12e1484f811a0fd52d51c8fd91c14811bc3ac3b0fcc057c57d43a5ac5b95ad57e5ae5af0a70a65485a243c5b04215663f65b15ab3f83fe4a83fa4a74655b200ed967054e51954e8fccfd0ca0b42c3fe4214325a243f5275a43f03c035909414ad00a98460443bc129a8c943a041b01bc1c024725b847146f015dd5e10d569d6d16a15e56a56a828828500d5f50dd6acff1584fc56b0fccfe528cfd52891816b50b8fd94d518436a50a014a95354613b93ee3ef12547237c4fa4f922b06b07907f06c16007e4244bd06f4eb52c2630741330a3423015d55d90cd6956c96995dd69d6a0280e57b5a95aa4a14a05335343ed3ee1833224345384a95ad151e51b11883aa1ce01 0x1016816856c16f56c56cc2ac2a993025a65b442556a3fa5b55af3fc112b0ff92ac64b347a3ff4793fd477)))))

theorem ok : empty (outer blk 20 500 21 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 500 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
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
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert p12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert p13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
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
