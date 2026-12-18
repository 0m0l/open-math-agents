import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, false), (3038, false)],
   [(1385, true)]]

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

def blocks : Nat → Nat
  | 0 => 0x43dc6a83e01c43ec1b43f41d43e45b41ac1bc28d013bf9643190460fe0fd074310807fb6d8e411c5f45f05ec5945f85fc58d486a42c11610dba528043a8012e12617f1a11a20874318041dc907e07c283bc3c068c4c03c41a42883d04cc3d87134136743b90b04513e13d5590e72be58c424170150c420179d52d8ec1164004805e45e85ec5f090eb17e0ec13c0bf0f1fedb909041e82fc907f0a10a0721b90b04a2cc34e004943f45d85dc5e05e41d818bfb7242410790730e60e717a1270e80600eb12a0ed0ec0770bc06512d3c2a83a6d8f246c1b63c90b044ec0190c0c160a0eb1331350b80a8742805d6e4ca81077079078217630a04c87242c1f932109042a1c860187dc32a07b73e4ec1003e05a45ac5b04a402ea1c81876b93b0429d8c60116bba6c93b06e9f25ac10ae87a632a0428036e9d6010dba54805ca98c68175a632a055298ca8113b13a128215430a05d5298ec1003884ec4f802e590810ab0ac0ec0ad0b00efedbfc9b06d9324ec1fc9643907fb724e415800e40bc1351361371380064323041ac2942984e44ec39829c2e590e0106b0a900653230439d4fedb949041e05861dae4ac1432b91b044f5c007632005dc9432190650c8424177b6fe52c100c96450492880a7382941a61f6d0e810eb0630ea1260e9064065066067002dc2bc4a04a44a84ae58c84241c963219043ad8ca506c100b875706df2596810740751280b5076b87c96b0437259601edb9419041d82d419ffb6e4a41fedc94907fb7246410b40b5cb63219058cb246c10b874499d52e4ac1054210805d0ae46c138361d4e0107f00d8754041c401d4c8c175b943a0460d85328041c14f9432190616d90e81cb6f94b0400f27418802d90d4106500643220436d8ca01001e81c83ac3b03b81d402ea59810736dc07c741dbfb6ea6417c1f818100760a087db63a041cc2942a8021cc9010a80e40a700cba7506e9b252c10dba72805ca990681b64c91b0436d90e016a590c86410ab001b800000fc10650be0bf0e00e10dba98804198e3c38904c361d52010a8754807fb6e464106407b00ba913041941e43b5d5201bac965a05d7718e810dba538043954caa46c100189a0b30b50b600b9646042d803fb71410cb96580436e596010b400000af061dae52c10fa965807fb72e641edbf96b07fb6e4e415e1f6d9281874b93b043b61d6010a7432807b7f2e281a7db64a072ebe5ac10ecba88043b2e9e01061a7b965a0436a1d6010eda758076bb2e28100a000005f04194361d0a01edcf96b040361d8c174dc63a07b5fe5ac10ed7428040000000f041c81cc1d01d4372e5a0100b8763041d402e59481fecb91907fb2dda410dcb65804372dca010dcb73804372dd2010dcb75807fb2d8e41fecb64907b2fe5ac1732b91b04a87ba96a07fb2ea6410dcba8806a1ee5ac10a87328042a1d4a0187b963a057f9632190406dc75e00fa96505979f060076432804c06487b964a0421d50a01087432805d2e98e8174b963a07e98c8641fa9631905d2d8ca81542631b0421d0860100e3d045b0096435040190c5c1442e594a01a96321907ea58c24172b631a05d6d8ca8187b632a0421d486010872108054858c2c10000001bc1000008f04000027c100000bf0402ea584187b965a042e5952010b9653805950c8641087543805d6e9928175b964a06990c8641fa9641905d6d90e81532641b0421d4ca01
  | 1 => 0x117823e179005f86905fc68402702682e12e22e32e407b0670f00f20ef2722322332e62341f90f72371a90f61e322823927a07e0a10a01b20a2682941d8842011bf1e0a62b91b046a878c78880a407527f076ba6c91b047e85e85ec36e9d20117c17f75a964a05d5298ac175a643a049fc7807ec788981d0a986c10099c8fcae0ae4ae8aec2802b4a2c1c89a48a8af48ac9e47802a150a010dcb848041aca1fd22e07c07d166842b91b042dc5bc01d90c8100764220511f412416007d23c248a88c07a08b86e761fe5ac184dc63a043f610a01008f88d8abcac0ac4acbfb72de4123f22022106300cb765046bc896152e4ac1166206c49c72dfe5ac122222885db63a043b615201008dc7acaa0aa4aa87b05883ec3f068c3f725bd0ec10be527631a0551d8ca810fc121ee4ca81079265134139427631a044d46ac02312a22a32a42a585a932a047d01f9cf4321090436e14a012671690b96428042810858c2c1085421804022a06f22227b27c27d27e0b96328048f930cb9638042a029c7bc1cc8a87b01dc5846c42b84887818661dae42c165d6a58e816c4d8b0ba3cc85902c1321760b07d8c84241fc96409042e5cca01234c97f63b044fc8c81f990c84241065754963b0616a59281074007f09b49bc9c05b09c8372e16015544402a1d50122b00a87630449c01f8747c09a49a89ac9b02b08b436e58e010087645041d81d47e06e85ffb6e1da4112e07b1adfc987690436dd4a0100db7540436dd52010db7538061dae46c10dc98580437261201532761b0501fea8b965a0402a1d1010a87438047f02a14ca0106285b963a042a10ca010db85480612e58e81854963b0436e10a01005432604150c8201139327610a0610a586c1076006f4000007c122d22e0a30dba858042a58ca0185a963a04214c82010085324040261d8c10063213042e14ca0108521080402e5d941fc962190549d9068184a962a041881e616e592810ed542761b0436d50a0154b963a042150ca01432610b07d90c8641432761b05f0b9743805d4a586c1c97f64b043725d601006885e87cc7d07d47d82ea596010a965380402a594810a96548046805805847d002e5950116112616400b9750042d7fb6dda411640751330dba6580402ea4cc100ba903044c5375b963a047e02a1d4e01653210907d94c86411f41321a6c97f65b044c1a1a40dba8380612a58e8112c832a91b040210c981fc9641907fb725a415c7a469c3725d2011e61e508432080469d4c9842c11a8fc961090436dd0a01742961b04016613e1b71b81b91ba0096534042cc2bc81271281bb1681290a20a51310d87528043e83804ac5a81f44b42dc3f02946bc1987802f002dd51410e21282ee1724ec117b130079cb6f93b05d6d90a810650b9f964219042e43f84e0013e1af1b01b11b22c4846d04886d46946e85e01dc49c3d45e49170fc9631907f258c24100c96350436ea120117cfc932190612a4ca8168210842011a41a6004b869c6a829490a00f80f90fa0730fd0ee17213f743b91b04013412c1a51a71a807e0f6
  | 2 => 0x4db0db402fd2b12f536e36f37037124af81b8bfcafcb80dd4b84df6994c86411a90643712e30671a22b406637ab8764190419c4b4ccccd48ccbe84c0ce84b0daccdcce03b2dd201b7ca65a04a252ca9f65b054ca586c10ba95380402f52a92ed3663673683691610662f72b72b836b2b933d74da8af0180dd85ecab5f06117f12732dfa9621904bf848c490ccc36d4ca0164cb48c8b00a643504372a6201fedca6906df299281b5ca63a06e1f29ac10db743804372d52010f116554ba63a044f458402e912e33a33bfca961905033dfca9609044c89fca976904c882ea5d6010ba974804c85d5258ac117c17d23c321960b043802ea4ca01ca9f63b040331432961b044dc2ea50e01ca9f64b0402bb2b332c32d32e32f27c30af49f49f8cc4ccc9fc02a58cc100ba9630402a590c127f1f9edbfa9b044f4036ea50127b334edbfcab04cd4cfca964904cd56dbeca9a044f7fb2992412bcb7ca63a0402b02a832132232332413013112f6480cac89cc9d08e4b2eaedc9649047ec7a099c7c04d45882b83849d02f42f8cbc2ac50f32e100ab8a98bfcc80c84c887f87fc4b84c04b5718ac09c09c4c909c88888dc4d4ba09d49984d0ae03802fc38c20e40b52bf0b623b1bc1be0660a91e52602e426d00ab4a94bf8bfcc80c843cc1c4b9cabc9c0c8c9c4afc02ea1dc10711e51ed222271087f07f42c4884b888bc1cc9d08f89e88f49e08f08d832bf00bf0bf4bf84f87dcc9d906812bf2bd00aa4a84be8becbf0bf42842a594a0112812a12744aa89a89ac9b00194c84123012e87b754a04b809b46fc4b07e479c9bcac02d07a09ac6c44b841ea07316a07116c16b1e107216e2bf0760094323043ae1ee50e812b62b700a8c9ecbd0bd4bd8bdc7cc7d0990032e1d810662a42652f82661be1f6876c93b0429c198a9849c8e401d8c8812c36dcca013edf250e8126f2702b00b42712b12720b7274273086f07847f87fc79488079c9b09a8027d2752ee2f02f12b723f2602612641be2660a32620b943280499cad432691b326b23b16c16a2d49d0c6810e9009e8bacbb0bb4bb87808f48f899fb6e50e4117323e0732b20c6c06268205a402782702e92ea2eb2ec0a306f0f80fa23e0f7248e49e88e88ecbb89ec8f08843fc78c8fc9f86c43f85c89849dc2982a01c868c189485d82c10a763280479879c3b2e16011b1172145e4998a9c2ac2a14860185b932a0616d8ca8117717113217a175260
  | 3 => 0x10b94a907a22c00b876504fd8fdc02ea19c112712c33c1623c2e43b03ffb728c641165876a32b0658e8c6c1876a31b047a88d078258a8c6c106884b962a049e8bd87e0a803c8a846d0fc49f65928c6c11ff27e642a31b04c13cb5ca64a04b88372d4a01427610a054ae58681961a30b040424000002f04fed1d11d82851e02a07ec01d948810a30f717c0763208047b801d8c9011a10a73791a213418898cfd0e89cccf82150820143b0790a107e2b8427630a0509cc4281963a10b0534803fb3af3f346c46e46f164a9642190402a59141161077241e81986acef0ff0ef7b72992410ba985804eb0ff4ac0412b0791fd650c0ef02dc5ffb6e90641859432a0472631e100fd0ea0fb119519919d1a0010c8541a943209044e7b72dce413b43b50781251f7281c3aa58c641963a41b04fedca41904293fa90c641432a10b04bedca109045a2dcf286c1087310804037c43943c1b40bf3ab3ac2360043103048c616e58a8185b943a07aa588641962a41b076e7a92c10fea98807fa90424102a590c641b64ca3b0616d90a8122a16200eec880dbcecd0b10b50b90bd71b31230b112258898dfc025d8dc10b464dbc1882ee5cc842410e90630076212044eaa58842411c1ec025909413258e902c100764200428419c1a09b41d01a9606b217430a04fb2a590c24100ec4ea50890910942e5906011a43ea5d500dcb7104fd80190c4412a20e200dca75046cc880707a721a30b040298c0c13fa1a00db521804682d729ca8154b962a042f803a73fa149209805d05d85f403a633a37e3f73f83f92800c840c1003210504032e1c4117b2060eb07d241e43aaa58c42413370b21242892c2d81b06a3728c82414a1db28ec12bf3ba1f316d2be3bc176b74ca3b045b88e0037e1e33323763ef3f03f13f206dcb7210904fc83945d40372dcc10763600073213041c0cc01c42ac3f7b7298e41a932109042b6df24ca81876932b045f4716b3b11ea0064213045b0ee458dbdbaec3b05cec321090418add30cac10db74180403253693e20b932609e2803703683e23e33e4070334321a40b041bbb6e90241edca40907727e8ec132df290e812bca4321090659328ec13a200da0bf0d80ee4ee8eecef3f28c8641dcaf43b042b8caa5928cac11372fa96a432a07b6e90e41edca439061dae92c1b7ca42a041d908601421a30b04033d1a22f13ae3b03b12600a5320321876ba3b061da50ec12f0edba3090438a5928c2c12fe217640a04032fb7ca62a056621a30b07b728c24100e902e588601547621a0658a8c2c108541080505d8828100cb4b84c94df8dfce80e84bb81f9132f2ef2f03a33a52f13a20751252f426d1b30772f60ba632804b84dd4db002a58d413ac236077076310807ea4c864100fa93507f2a58e41fa931090480745bfb298e41fedca39058b75ca3b044a44c42c43bc5c7e8c84241225b7ca32a0436dc860100dc0dc8dccca4c983b4dd4d98885cae4c68136b
  | 4 => 0x1fe3210904053d4f15ae5b05b13ab13e5b24b65b35212ef32a369008754204de05de16e98a81178185ec053a37f4ee5325ab5ad5ae2d6bda3323a553c5b2313f96c5685022f00875220421d482013a707a47836432b0053202041f5f5b85a6751d8cacea91d4eb8517707a064fea6219041ea5d6992c13802a588c156f2645761bb3fe2681292f0014ccde139d4ad69169569969c1d003aa59411633ee57a00db871056989e49e190b7521805037b5320b96518053cd5d91bc01950c4187dba6a0402e9d9c157b006521104de9b3375ac5c2e9d4a012459c1c1590032a58411b0239ca97539041f49976fb29e81115a8fc43f03f6e120107d07e0bedbec97a042f805755775780a757a57ba75c64b055954f8052257357557623600b8753055e172bd84b752a04faba990864156153aea7543905d7299281dcfea7a05b013ed5b95bc94fd4bfedb764905c5331404adea96309048fc4e3fa98c241012abaa590e4123e135fea64390404f34a756456556656712156823c0fb4a54f50e15694b70e2122576dfa5ac1db7ec6b07b6dd8e4157100ea6450403a58cc16003b18dc100e6434043f72e2012f100cba8004a444a87e83eea5b90ec11221e0fe4320907a90c424100fe6450772bf92c1dc7fe6b05d7290e810dc75280404e1326532534535fea9639043d069889ccad3894d9290cbf6dfa9ac1560dbea97a07fa98c641975a43b043d42e5d4a01014b0e3c3fb2a20100c4323041ec04b746b4af52952a0761eb4274ff1fe482dc4f961e7ec4320904a012d4be91a549949d4a14a46a4b8c3f6dd6012e31fc2ac1392e447747800fdcb4042811a06a43f2a6201ca9321904032a58c1ca96319072a58c241a96c43b07b2a58e4113600c9633041d36ffb2a813ee068fec9639049d868102f723b422ca96219049dc38cab96cb87649056242bc032590c106e076431806a50c4241ec431090403b19141db9ec4b0571fe0d8732804047f2e44f04f23be2734b94784e22ea3bd4bb556ec6421904bb65d7192c10b97428046e32a5d0e41011e93ad3b13b53b85b87882e58c201c43210904025d8c0137a43a43b47b6e5ce412a24af0b9721805d2694af489a8036e150100db850052d83fb616010d55ea5f0cac1106b804704e14e34e400ec635050c90cc540423d011b92fd3861ee58a8113c0d872180761fb1ac1d8ec97a07fb188641974c62b0404672ac4b84ba4bb42c2b242a42b1efca9764905d650ca811a1012d48e0adc8e48e804632a84b44b54b64b7cb8763904db44a261d8c2411a92ac424425267db9ec3b07b6e4c2411e727fb0c86410094303050885e6a5b0cac1076430805d524cac1075ca9643904a9c8b4ab08b88bc043827d4a94ab4ac2242a33fb3fc363ca9763907b6e4c641172752931b0404342793e842c4a54a64a74a8
  | 5 => 0x13e61a84b05f43b13bb1a6c96310904299653f269ee5928163f00dba82051cc3fb6a201430da7ec6b048b4369cca010da7428048b72e9cc6410189d1b19e19e99ecbed8e50f4f89986e1fb1ac19876319047cd9ed7a57e54991e003b6e0c13a542a0ab637472e18c6411b22270a86328046e029508201da8ec6b069761d2810feda580405fd66e6706713f547d47f0725ff5e112c12e12d5fa58c4241fe9631904306cfec6319041b05c005f966a66c66d37a3f10db96480432e592011d9b56efb258c64142206300ecb950418d89d0ac2bc2858a16b32e1cc641467547310a042a150201017c598999199558449cfdd99c2ad44640dca6580426216224265a73ab3bd01981988dc0de94b98a53f403b2e94152c0ba732807b298c6416284ff0dca758041ffb29cc641eca743904ed82e9d0a011ea1ec018e18e98ec2e58c6012bd4f21e73b24666d8810d0de0268ecd4fc05e55bd6366376386390087540058e96a00215098157957a3ef5f53ff5f400ba852047f61698ca81fe9621905037b258864152f5304ed0f537b079073dcafe9b07b2ea4e41ecba63905d6a4ca8187dca6a0612e98a8100932150698b246c1009310307b7244241018958a15dd5e36ffb2681283f6ea2010189403fb25c11680fc965804032588c1016b56957f9881884df10b432a5960142f5e65704ad5ee3b85be008542404ff8ebcec573f14fbdbaec9b07b7258e4112100dca95043fc372a1601eca87690405a53ea53957d5f65f85f95fa37d2230f13f05a75fd56927a58fd02d970e70b54e51a51a606c34314dc4fcc1a4cdc7943a0dd02ac1c04a8de41ac4a0eaea5f192c12b82b422b0168d4dd7d17d57d97dcc5f80d69559cbb09e078c3942a82c3a9bd0ec15bb374016855e57c97cd7d17d41c07fcde568d5952242e42c930a836d0f90c84241256e42b0057f5335775f05f15f25f32733ed06e5f42e70053213041d48420137557f561272532142b8ea45f45f8184cbc015084c136b0a21b90075424046d8e84700db85204ab93a84a4884aa83bc3f03c43c8052d1aa2e01b90bd015e0ef55c17a57a97ad7b17b4dc0f8d5e94f09b4f9c2a4a0ba00ea635041fca08d904342e0e0ba015d94a95b979d7a17a57a8af49b0af84cd4e87f94acdf0e88aa93983f6e16011fc0eb2a50e90ea0ec0ed0fc015d0ee54a15b179579979d7a06d07c97a6a5bb0ec13be575537a96ea3b06a5b98ec100c8763041947f4effb72dda41ea32109042e9d5201a75c32b042e5d5201065975a32b042fc03fb2941b8ca97a049e01f83fb2e2011c03b2dd410dc7548071d78cac175ca32a046dcafe3b0405b306607ea75e32b0403f98d41
  | 6 => 0x5cd97b5bd17c53ac06e27357366e46a61f30a300dba750429002ea1c0101afdcc1cc9ccd2ddb85a8c7b87c054ac27c01af948dcbdcc1cc5cc93b86f94a5b81a89c959d54b47b5bc13985d003a58d416ee13a4c84241308d3fa58c2415e972a16f31ca01f048406ba72b72c72d72e0a36bc73067e7212301ea1b6fec6309049adca09f1c9a5d70cac101addabdca1ca9cac1857d9bc46dd3944cc6a12bdae5cbc6a59edcb97d45fdbad4dc6b45a479d7dd38d2a9ba5ce14a9ba14b960b7542804212307f12d26e22c57d1290bd5286f85a001ad5c99ca1ca54d44a86d538d9b1b9d2f5b98257f346d88b51c589406b47257277280f16b672a67872b1e366b6ef4e06e66f6e654219053bc2f82e42e03c988d786a325968100fec950479c594036e9d011f80f3ca7e65b041843729d201753a91b05d0aa46c1425310a0421d0820101aa5a85be9bf1bf436a596011a81a91716bc0b96508059ad18c019480416b84b25f6ec96209046803f53dc0372a5c10dca848055a83f87e806a24e767a6f36f6376438987543904369d4a016b41775204eb6646b24a85aeedba76906a5ee5ac10720f60ed0a97528041cb25d50e41daec97a0403725d011f21b9dbfec7a07b1d50e41019dd9bdba1ba82803cd9e44a41ed29c79080e50c8dbb2dd8e41130019b5b982dd8ca01461157b51b04981e024600e84e2019cd2e09c5b91b99b9c1bc36dd96012f76ee46a07d0ee4a05e24f24f40e712ccb7e96b041dc1d81e406704b56686e16e36e45954684f0426259c98d17803899281b174760e13f13fb43d0744e30763f227242b5294a62736a157e5a0edba91907b6ea4241dbae96b04d898c6a42c163a910a049bffb244241b73c91b0406682666606b96bb6bc33c38d481c59a9af98b16e2df259281399b11b41ad2e948096a94340a42108055c4622767847c63a07563c547210a0500feda48051a4db72a06dcb0c6c101985ad1ad55ad04e162513b6ea4e41018fdac1ac9acd6e12fdaec18cfe9ad50b86b11d5198e876a93b07f6ea4e41018f18d1ab5abdac003fb70414334bb63d5ff1b30b2fdcb76905198b789470092b51810b47e42b909d6cc063947e2376aa6ab6ac6ad0ec965804af401d950810663f25f95fa5fb546310a0508d9e07d5585480fcb2e4c86411f622a2bffec310904f9a58b0c6c1018c9a954f198d1e0fa15890e90db2e9d8e413fe3fd0a747f018c11d5a85a90c90c4283fd
  | 7 => 0x58a8ef8dd590a442c11281bc01dbdf89f8c0258c4c153a79dc1cc95f3fa590e4127c01db1d91ef9efdf819f02f402a595015ed6bb6bc26b00a87500402a5d4010db7518055d95e17bd9edd6a58a814f71ac53f724c24100ec93504fedc9319047f8caccc0c9ee9b0cac12ac75a621a04bf81fffb250e416ba5af6ee642931b0616990a8101cf9cd9ebdec1ec5ec8032e588100ec9650725b90ec12b34ad2b662107c5bb5bd1b006100cba7405a98597b2590e4100dcb95046c4adfb24c864133733842e33b24c42411751889c46665bd4ee669ecba64906e9b10ec11ee27f2ae76d01ccde95e9dbdc60f4876a94b0548ddad6806cc07a27a54fd6f577853f228526431a042840250c4c1edba94905d6a50e8101cb1df9dfde818d94c9bc0a994e1d953fc6e06b52f85ba16a58a811a55711a62a201ca9c89deddf1df5df84cd4881d0698245cb1bb85fc6f14d94c15986d99e94b85e0688a817c0a1a34869141a573c2a157001ca5c85de9deddf1df55f04c9d8c8a41cc695485072b6ed7a03a55a917e3c6ec7285d88240258c0c16782ea23e1e25b00b806c12d06e06d16b11d8c6f1daa9f25968176a07a74a932a0404bb4f213b4fba7c964a053cc4f407237747767777355394be4f07796ba005bc183b258c24101c81be1dc5dc9dcddd0aa0af48802b52ad3b5de1b91d9dadc02e5d9c152f63f76e7311b522e7a076c73016cec97539041888c418c362c0a017616d0a5db7fe6b042946e46fc6e878007701b006d6e01620bd01beddb8ae9bf46d429806fa53f6f276b76c76d76e0e07344f21760641fa6fc6be7610e157a376752c0e0e31710ec2705e03324c8424172b52f3a36ed5fa14376856c4a654cd0fa72588424101bddda5da9dacfad3f5aecad948d7e85f97f4a9ae1f0cac12a73a301bd54e9d99da1da4fa4ad5d4e42e36b94e20a54218054813aa96e5928100dba8705594036e94814f70f4cb86309043c43bc06ef7607623e35f97200e35354a55ff13e4f70bf0e44f33438bf6e1da414bb52a0bf2ab4e4592f439039806ed5326e573e73f7607614e50b3265754e1bbdd8dac42d18f429ccd13cccd4f56046f5a600cb735072cc84241876b32b0442aa4b74a54e05204f1421760b047876a90b057e01ec06e773873a73b6370c96528053b03bd4e5aa9cd4a8d2cd7c452a85f6113f02a1506014723b5320621930b0406e3
  | 8 => 0x16746767ba26956e23d0be4ec1e0009632704a943984c818745af3293f45745a52277c4401d18f59859901e01e69f250e815750eca758055cc1c4c8007f03ee7e806188186306190d0e726c6fb19fc9ed0029d940166f3f05703ef00643260418272a01a05a0e9432090573d7cde2392fc1a156f0674a3587fa993246c123663d2b263a01fadf8c183e060fc80e22676f67ed7af27f66b2603ec27d5b817e17d5f1321764093804386818e56dc07ea62f060f0183e9876439055ec182e7ad06517d65f22a0612295a813922c63722233106701fa1f80183b060f1bcc2fc99027ea7ac3e95b566a23d2f727a57a761788a4bf81888adb1f901f9cf94183a060ec5d91b0cd1bc82f898dc95ead6b17b55a0fa12f96d199dc855a4182d760179dbafe9b07fa59064117527f06c07263306f42a4007e43e27bc060dc18384620bb2602e43e36f77e67a856466453e0605a92760b73e40d7632804f905d469018645e92f90b70626315721874baecb631907b6d8c6416bf27b00db767048b17c10ca442c15ac69fe01b1ad81a41ac07b6060bc1830060c88a4a915b45ac8e8efde81e888a802dd8dc15a263f23256f00cb933048995a87b47fc7f7fa4c86412ea00e94350772ba4ec15e9dcae94b056951b9cc48b90caa46c10617f0642a91b04fe8fec07b50609c1828060a4ad8ab178c32dd4a017240ef22617d2b45297b677867e06b0a80ae2e32eb00875240402ea1081e9632190403a59141187c447fee9432190461f26777e80fa1e03299324ec118921a94a1b36e001eb57c9e95ff81820060850dd6942908a4ab5bf43a1bf9ebddc5bc58b58bc88949c8fc2807844fc5b8182e5b32e357e6760087526057e99d9fe8f2662f413c33a59086415270065421055a5f8c3d478dee964319047b06e87eca6439049fc2e990a010a1754a93b07b6e98e410dca728059edad86a40752a91b046e14a06e807a15e67f27f47f507546785a943a05fd89dc021d4d8156b1a41a53b71e21b61b501df978ddd9fbdfc5fc83b82950a15d87e89f9e81d85fd9d89b897f9af81c42f5ffd0369fec93190447b64f90712745695ee1a3009641304aafb72506414fd4fe01de96fdfb5fb9ae1a941c83a87d849d3ecdedcf8efe98769057e4aa04b76eba62c112b12a1395a84fa5a646d1b756556412d1616e99281854a93b0590ea46c166c01db1fa0dd97affb259241007543305b8edd324ec1
  | 9 => 0x1061d018ed063bc18f05700fe96580418e04ab1c187d060f4187e060fdd8418a13aa22b0e07eb7ec7b5061c589c9f89284ac66e90a852080588149d0c2811990e442c1527310a04b8c8bc0063a018ea624625060e82f06001875061b418e60639c18e8063a55a53c53cd7d59b6590c4241061d81836060e1ce98e4c982e5f91eb99e853a3224061a89de976dd281a5db64a044897e17fd8858836dba4ec11b60018e21b44ec1b52755fe63c5fd00186f46d0619c18e00638418e20638c6c17901984d8dbc02e9d5816661652ea061c018e6360060c818b5009654605bb4b88bfdeb418ee1307bd7bea87c96b059c98a0e88aac2ec4847fc4fc4ec1e4936367a062e4580dedcf5485902c1361062e9ec7fa5902410731630628cab4eedc93090470dca52804025508c177c0ba54280695324ec10018646a9062d418b6062e13818f04ecb8076af060a1b90ae43807e12ac8944dc68dddc6a09a52b04cd1958c06a49e060f8e96430904a989e430fe44d3265a5938cac1524001a52b01bd2b81b09e81ae9d324ec14ae00183f060dc18b0062c418b377e1a30608c6904c84b44b8c061e16ed8c41aca889d41b81a9a06906552800183e43c062bc18b0062c418b25332554ba1366362ba0618018223f20096427043dc1ad2a156bd6bf2b21f01300087625052a42da9cc8424117a1f012a627153904061d16dd8b4336a06727e26c271a6c943a04195506406052301e5bb5bc500060e018ab062b140ab060e9ff09a49ec3b0d9d4e5bc52983a00060dc182f062a418aa062ac3c84145d818397fb1301252fa73a1c18482d4e0d983ac69c9e8dfc9b4c00183667b060b818a8062a418aa12e2b26a1060e1fe9ad8aac025d89c11281741e81f612416e2d6fc3c03ff72790ec1dc9fe3b05c864c2c12781202f570b9802590cc15fefdc943905364a932a053c50864c2c1b7c942a054b8cf03845f49c0dd498f29f8cac100182b4290608c187c061f4187e061fc2e9d96016221212a64ff4a84a6060b1fb1fb9aa9ab09fc029d8dc15a906e1bc6b11bb732a91b050a4c86a42c11bc3ccd8c5a9637fdc9409057cd6a4976c060fd90ea42c107800a6431048d53886525727721a90b051c51e42cd3c1af11f57ca16e9d2810ba421804029d09c101fdc18714ff4a8067164002a01e17d25908424100186e009640304c86502c14a34e34fb00186b13d13ee962109048f91842e9c8601a7c932a048b08e42aba5bd0ec1060b979c07f47ec0619418660619c18685ec0eb2702f476412f7650687f67b67b8
  | 10 => 0x15fb5ed267642930b04832a382e0bb74c92b0545d0828100192776c525063fc1978065ecad96c5ad02adb063adbb1ae418041e80764208055ad0a4c42812018c1d870018fc2bf061f4b8a1524cac13322bf3312e20610018fa065d819671b50e66af6ef063987ed7e545d8c2817c2a14420111ac82901879b62c31b047801c1593b6d90e4100196f065c4f808e83c018e185b621a056f88a76db8cac1b64c32b042a40063e418f1065a8196b065b0196d5771ff6f16cdf018fb065bd3e9a919e878daf8eac7064adcbc18b0064b1a99b984061a4186a42f6ff3b30e60e72a90c1932ecb6439054f45b82dc18713bb001969673241d01cc00659c1968065a46ec6f11c46f91d4192fec4321904ddae1f10ec16a66fa33652f0018eb06594196723106490da06e06e59951b86ec183f2e3ecba76904dad1c4192b4f23ac1e743d373b85c43b05cfdcec0063c018e80658419620658c19643f04418f2062d033a26fe06490ffc19226f842322e2721b61b833f064a50947d3f90c864142a0018ee7334ec06398193f0658419625e24ed73f739063c261ee5ac10658c18b1ec9641904025d91c137d060ec183c2294216f11a600dc93507f724c641063edbfc02e614811e1641930b045ea14a4c6c1062e819356b213b06d3f7271064d1498c4281527410a0418baedc3109061d24c6c127f2a17e32a0742931b049f0006381c941931064cc1934062950e818e20628c18a46683e77d699bb8de9ab05905cc0062fdc9018b7064c01932064cd6cd4f5adc18e10628418a2064d418a363f7a56a43711244e066a6604bf060bc18301fd7ed6e5063c5bd46f4372e9601063c818b2061d418f1854b93b05aa9579406326d0fecba80418b22bf1daa0606287b6e50241060b58c6502c1873941b0418c18199d9a0db63c41b040062dc18af064a0192a064adca018f0418a43061e8192d061ec186713c0609c4e4c8c18296bd0f94f30018b6062b81927064a01929064a998dfd4f27c628edcb64904180192b66306094500dcb84042ec3721d6010ae876c94b04f063adfe00062c418a90648819230649198d56ff7f02988c18bda5db62a04ccdbe8182063cb62c41b06d8b246c108be818734ea0f00639c0063f81921061c018717ff42d329410a07fb1042410018a2063ec18fc063f402e1ccc187b643a0418bd5262354a8183e52e07b19b58d4ef9ab98d98dc3b87e0d8839c7cb7e43b055f818e0423fe43109042eb727f92c187c943a040063d018f766f67b2300619caa59a07cccf438bb2dd9241060a1bcfb6d906410018a0061e018f1063cc18f47be063942950ca014af4fd117fcb7f80628818a50f50f77b9a5b642a05dd4294842012a266900187c
  | 11 => 0x4dc10e418e7063bc186d06a7e006506013261d8e41565062c59b1ee5eb0dc959d5c5cb818eb07b6305690e14c019508c10a04428400669019f5067d819f7067e09a08c9df1c94a8969569019b67ba5720659c19fa065a0ec13e8186a066dd1a41978066e1dc4a7300b1214806c964309072e190e4137476e08aa8ab09ed591dc018a85eb5f02ab157b418a37610019f2675063e93f113c4950a5b962a0562b03a13a30019f1067c97ec186e063e32e1d0e4134187f73d0019ee067bc19f0067c5dfec43190418e4064fc1960066d53f018e16f90019ec067b419ef0618418e318193e064fdc8c18e0070066d046c18f4942c31b049081d41d818715650be01b060fc50019e9067a819ec5f45b31019bf2a10065213040065d9eec19e7067a419ea6f3060f019390aa064e82f1e0af17c7280600019e60679c19e9066b96c03064e0193916527d6fd72306a536537168538637964c32b040065cc19e40679819e7667063b1c953b83dd5841936064df25908641360fec64390403b6e54133ded96439054c003659481864b93b043fb596010a8642807593b0ec136ba5d642a04db00065a159819b9066e819bb066f09b802dd940123e4dcfc1969064a4192a064ad59dcd0dcccc003fb25013b47724204e10ec4b33f20fdb658041d6e170cac14774744784e35f14af062f4197d1ba0675a9001963066d019b5066d819b7065d5de5cec18ab0649819b9066ec19276f00ea065dc18a376f7b477c7361e8964c31b0418b457e0629c197bc9643190423330dcb499c006581e9419b1066d1ce018370648c19240669c1f0cf07cc8f94ac2900064fc19b0066c819b333132c06488192372b520061a80064f9e8c1936066bc19b1066cae1d902410648b261d92414b673400edc9304c903fb26201063f419b0063f9d81db418206e2062b0196e620114edaed4e9bb0196d08289ea0385c98390cb00064e5df819aa066b55d0c9e58b106c1063ec18fc0ac6e06e65fe4f95233251eb62f0019a8066a419ab23f063e818fb065f83b5b9158db94ee36e790ec100193577a064b419a60669c19a8066a5cb439c8b16ccec41937063e01a418f90773e70660c18fa4af0a40b46bd3ef73bec9fe4b052b01b418a527212176a0666e1560001933778064ac19a40669419a60669d89d6c5b0751ef72b064d418f6067066a418f72f94f62a300fec350419374aafec9329046d7fb24c2411e36f53e20628018a126e5ba876931b05cd43f01981961765061cc01d8c4010670a875180419210639019606ba0648d75685392ea33006599ad478616e50a8143b18fbc9a43ff7278cac1
  | 12 => 0x45fec61090418b20b961080418a2fec961904186d534156f00068dc187c067ac1aa806aa4032584c1752c61b0419ea0628018b177d3b80a97538054aa5868132a961a0418670649036e8ca01a5b963a06eb1d0e810da532807b1fd92c1daec75a040068ac19bf069f01a7d069f81a7f0618419e007e0c1801a2d064d5dcc183753a53b53237c061dc183327b5e3064e4187347e5a60db853805994a1c187b060981878001a29066f41a7a069ec1a7c069f4183f066f9e060e81839064cddc61d8c8641301830076064db2e9d8641065cd688183ca7b963a041a6b061b801d90c01061b8186f0ddf018763fc061ccfec1821fec6409040064c55fb25904241fec641904fdcfe0369d0e01327410a072e9d0641017ec19b1067d41a6e069bc1a716f17b2064b4eb019b200dcba10418687e1764065c8187e2b67f700b96360418a242c0096321041966065941967068c018a2cba6219051ac196aecaf96b049cdebc18e027e065c419a57b0066a8183975a432a058ca442c1ba4c93b051872ea4424175dba4a0436e90a01065a4d9c3fb5d601a42c91b0418a9d7eca4a06dd318ec10d74328040067b01831068f41a3f06981b811a0194b8c2e01837067b819af066c0186c061b818f643900a97650419f07f74627f3066f0036ea001061c418303bf1019af613c5dc95a818fa7f82a300a97520418fc759431a04ad41b400679c1a38068e41a3a068ecec01867061a42067a419aa066ac18f27cc993e0edd6a0186e7f5063dd6a9d0745c0068dc1a38068e8dcd79dd9cebdcfc1866061a0cfdef8192e561066a8ba1d814f10f42dd4ca01061b094019fe5ab5613b718192a004310105dd83060c9ec1fc94a93d138158e5d710ec1561001a362b8060b02accec98c4e36a7b12c10019e0068c81a334dec95a419e2ec6f43b04ab13bced5fb4ed818f2ba7c43b0418ee0019bd060881a2e068c47d41a221ad6d336a5be5380649418a340806681d941b4ebd3b4ecdfb5fadea9ea4435df19fc9fc18ed3b5060acec942109058aa9ee50a81100068ac1a2c068b989419c1a4d065f55f4193357bda9ec3b04b84b88ffd88818e90da7218069ee4ca810019b60689c1a28068a41a2a6320c97ec065e45061f418c1955e418a057784a632a0418e031ab00066d1fe41a250689c1a28065e72e9d9241065d8197773b0638cc919e5f85aa818e6280066c81a23068901a257714b2158b94b418fa7aa1c19b4528227060805dc18f6101c8188806285388ea1f80ea9d6990a81cba74390418e00019af068801a21068881a23063b819e81c03b6e901066c01971063cda9453b54be3a47bc3a506385ffc18be233a7b943a0418ff009b8fb32e990e41cba63190401d90d016a00019a87ed064f019a0067e419fa067ec19fc066e802ea61017bd77f4a727e073066a41969065a819ff065ac19fe3fe065ec193e06d
  | 13 => 0x106095006fdc9e65b07b27d96c112800dc976057d292e54e810dc7538065d314ec106aec7f65b059e76bb1d281742c61b04006a941b6206d901b6506a981b67065d41ab5060e41b720b95328042a57b01fc2e725798ec11019b9521960b04282eb254a810a0001aa006cf41aa1542961b041833bac954a05e0f9001ae906ce81b3b06cf01b3d141aeb06cfc1b6106ab41b600ae5f906d881a28ec6fc4b043a01b62376fc43219041b67edb7549057884904880069e41b3606cdc1b3806ce59801a7a06cec1aa906cf01a24060b41b3e064f81b3f6695e10aeec9f64b0418270b3bac943a042cc006b881b3306cd01b3506cd81af322506ce01af4063e01ab6065b41a7906ae0b63c301a32063dc1a2e063ec1af70b3063f01af50b50a532080418be64c9d90281592ec80bd064e87063e0006afc1b3006cc41b320e47d6fc3d1cf5ab54e41925fec876904032ea1c106bbc66371c1a2d06ac41968069d01a29063c81af2063d81af0063dc1834062e93cb864190440043213041935063cc1af5b87c64b045a42e85c12ec006ae41b2a06cac1b2c062c41aee12ccb87619072e1d82410689c1ae900543240418f76a4068ec18e20da8738041ae806be818b2063dea2e59281068b72e184241063b818f0063c8407a4ae4b4daeb84a050aa1868118380c001a6406c841ec1a65842c61b05fdf6bb2128142a961a043690ca010bb1c006aac1a3f06bf01afd06bf8192100543230418a2068fc3f5fc818b6061063998dc19bb063fc1ec18fe07d465daeb85a040290c9014a3feb87690692e58e81ec63219043fae9201854c63b06ebb21681001a3506bc81a360b60777e908fc819b1062c41837001aa0068d01af106bc81af306bd01a73473062d802a1d581068d00372e8c1066f41ab83bc0659418a67e6067a8192ecba7609041dc18e5062848062b818ac062b418b20639c18e608187f063d018a05019ae06e601c06001aee0818ea063cc18f6063d418f407d066472063001aec06bb418f175432190418ef00843240418ed0658c0069e018bd06ba41aea061d81875c6321090418790638818ee063984061dc1b032c0069d818bb068a81ae706ba01ae906ba81a2b0e90638819e2062b018e1069e01aee7be06289a5fe064f418e55a6062f818b23be064998b93a5ac418e8301874064881878061cc2c818ed061d8d0669c19c1a4457200c973304e254ac1a9d5318ec1001a2706b901ae5fec960907b27d8ec106899ec1ee5d724ca8121a960a0419036e88601ec7f63b06eb1cca81001a6b067fc1abc06af41abe062e41a200be381935069b5ecc18e557b0648418e23152a58e81061fc197bba5c63b05c0c18e5975c63b051564001a67062b01ab806aeeeb25d681062c41a69fec97690418b400ba656076bb256814f906ae255318ec1062d8be02a550a01001a60062941ab106acc1ab4062ac1ab606ae018af06b842e5d4e01063d818bb18a001a3e0628c19f206abc1ab006ac41ab2067cc2c41a7a062a41a6006ad4f87b6dd4a41c643219041ab5062d55b02dd50e01
  | 14 => 0x419be0f106fd8006ee819ff06db81bb2070ac1c2c070b41c2e062b96801be406806c982ac6881a2506ef01b7e06efc7d802590dc1068a019e506fcc1a3473e0a906fdc1ae3067854ecdb055418f6067f11067e019e8067a419f6068b57068b80361d101068b81a2f85db74a0616e5d28176506589db018ea585f42dc5c976196c18e6701d9d065bc006ed419fa06eb41c26070a01c29063f42bc2981bef06fa8be01a2006de419b01290b006fc41be5067858b02902945c45901abfbac974a0419bc0ba4328054d50ea5868166606898db45a41a2906aa4ec4193e4819f100db844050a1cc6810ae73a961a05cc6582c1b4ca73a069325ce81edca7690437290a01001ba9067b81b3d06e841bfa06fec1bfc06ff4187d00dcb720402a5d9c156d0a907816f067c81ba9068ac1b6b06eb01bfc063bc19f66b76e9edb76090419b20ba984805ca85b02981a5a9c19e84bd975a63b0419e363a0678419f80d84328042e550a0133d2819f942c064b98b98a6e325d2814a573013d0a4d8ec94a0650b186c10ba942806a5398ec1a94c63b05ef018ac062fdca769041934b8ca74a04006de419be06fb695318ec1954a63b043f419e206cef6fb29681dbea95a058b7faa5da41001b73066e01b2706dac1be406f941be606f9d7d99cd4e419bf06afc1af8066f81b7506fac1b37381bb8067881878c65321907994c8641067f819fd065f419a606eac4cc19a2067f01bad6b36a1065e5e541c9ca53cc18b92579130ba9838044e019ec061ea0ca586c1136061e81981d46062b1bd0e50187f7afdcaf65b054554ca986c1b8ca53a041928761068d8198192506752d3294e81069001bbe0764c1b2e666068d01c99ac1881926001bba06ef418b100a9613044c41b2c664974c63b04406290006d9819ab06edc1bb906eea61d842410ae06ef419fc0648419fb06688006be01b3c97ca65a06a5f196c1edca619041871001b60066941af406ec41bb206ecc1bb4444a1a6c1975061a8e066ac1b6206ee01b2406eddd0ba75380401d50dc1065bc18694ac066b59b9a8019eb717d1fea63219046061e9b8aa5f996c177cfea610907a9fd96c1063cf6fa9d281001bac974a63b0419f106bed9e95c3aa7d96c1a74c63b057b58bc006cd0197906e941ba606e9c1ba8062b419b4066d419e05b7067840150c80163374a963a04197d06bd86f01f419a1064f96a4036ea1410fa4a1573641a3b876961b04183a6e4064e0196506df92c83c801d50d4172a961a0578959fa5fd96c175a961a04ca1d46810db832806e3254e810639612e9ca81067c90ae5868106784372d0a01dbe974a06d3254e810db432804006c88196706ad81afa06dcc1b7406dd41b7606adc5d58884dde80196d06c901ae506de819a6061a8192e065b819419715b406c9c6cc184190193006dbd7a81b36668473edb7619058c18c418f406ccc1929068bcdc7fb18ca416b80679d5bd8573066c01972424006432005da819b5fe63219041b38065c403994d4106ce41974d97e65b0418ff06cdcc066a019a9064c419b30679838c39d4cb186c1
  | 15 => 0x1070bc1ca8072a41caa072ac032dd50100a987604406a801c37072b41bf9068f41aa46e706b841a35068c8fec5fc2c32a5d824176a0698c1964065882ead729ce81001be6070aaa5f18ec197ca63a041960edca609040070b81a7306f881c7f072801ca1072881ca3065d81a79070c01ca4072981bf2723181a7d06ae81caf06ae040ab6e406ab01b64fdc960906d7258e81064e81a3b2829c1a29660068b0920186c001c2b071f01c7e071fc1ab5072801973070b41bef7200659c1a2e068edafddb8406afea960905c91b89cbdb91b99b944001c29069b81c7a071ec1c7c071f4a068981968071fc1ca106fb58f41969101ab50f3072a8196506acc1a2c068e5af5db29d798ec10670687226e072d6e26e46e3c75e63b040070981a6b06ee81bfe071dc1c78071e41c7a3ec06aec1963069c41c7c071f81bea381a7506ac81841a260729ea5f98ec10a206195aeddafa9fd8ec106ce819aedbea75a04187a001c220699c1c73071d01c75071d8196a0043211041a6d06db41ba6069b01c7706f952071988dc1ca2068b59e019fc0f11b01bd57106cae1da582c106ad41a285a215ad1bdc1a26066f0025d5141069c9fd02150c60106ba01a74067f0193d067ec19a8064d06b82a5cca01619061d1a001bfc06fd01c6d071b81c6f06db01c312e2069a0263e06dd459c18753c1932001bfb06fcc1c6d071b81c6fe632109041939dc9e63b0419f606ef4462d068945187001bf8071a41c6a071ac1c6c063b01a6406d901b7d070882981bfa06ef09070b41c3d06ff41a24070c83a01c3406c887068802c8857a068e01a6f06dc41a6b067d92066919fc388589e9dac419f562c7797af1a81a700ca933041936064dee324ca81064f836e0860173a960a04861cc281001bf20718c1c64071941c6617c16e06fd01bb606dac1abc4b77227e76690688819ae064c01926064b840bc001bf1071881c63071901c657670ab0699c8b41a3d0649c1bb500962150419fc20380192406beb298c8641067dc2e55c5aa0e882064dd2064ac19f2067fda8dba4e001bee070fc1c60071841c621a50708c1c6406ec8ea41c6f067e819e96a2064b2e325d68177a068a418fb548732a06d725ce81732961b04006fa41a2e070e81c3b070f01c3d067bc19a573f0a36e9068fe5d0c8641063f81a3306eb01a3b06889ef41d81a37066f81a2106ac819ef0679a98c84241067bc2c55a45064bd8f95e819e253717617752067b6be0649819e4064941971b5c932a0419e6060f7a5fd8ec1dbe975a040070d41c37063fc19e606e9c19f36777266bfa75c63b045c5af0192167a0648baa7d8ec1001be0070c41c32070cc1c34632961b05afc1b4606f841a6306e8c70f0069e41bf906b801bfb0679c1bfd561069e17e1c85bbc2b828c38019270a90ab722063edae7fb2a5a4167667700fea650419e30e0068c2a5798ec1068cc32a55201
  | 16 => 0x4369d5201060d96fc1aec6282f76b66b5001cbf06c901d30074c41d32074cc19b324193b1c1ca2074d41d370728c1d26073cc1b7c401b6b475073c41bf4075801bd3941cf0425070f41c2506cd81cf846c47d18cf761fa5ac1672071e4186d06ec2176e928152a431a072e90c241001d2e06d841d35071f99b52d80072e41d2a074ac1d2c074b402595101b752109041d2d074bdea41c7b073f81ceb0087544041d30073c5eb01d25073a01abe7a93326542109041ce6073e81920073e01c205ae5be070941c26071c01be307091fad5c01cbe00ba74205d2e94a8174a632a041ba306efd9941b39001d220748c1d24074941d26060601d277a3074a01aa906699c0669df9c19391c306ecc1cfe6de9dd52e4ec1063e81ceb063eccb00072bc1d20074841d220748c02e58d01062d81c71074901b32071c81cf5379061c0806ccdcbd69dd841cfd065a81cfb061a81a36071cdd6e50a81065bea5084241001c3f073f01cfd073f81cff6b4073941d270649c19f3581b67074841c6f074881cf20739821d50601064a41c3f06cd81cec074ac1cededb753904d00dcb76076e7a8ec1061a0186976373a064d16815058c2c1073d421d04201073c9d6e58a8175ba92a05d6e8ca81760b75c32b041866065a01caa066c64868c2c173f74b921a05d8b6e78cac1001c31071d41cee073bc1cf0073c41973201cf307390192574b932a041b7e072941ce9a652109041cea0668dfb81922066ac0071e81c2e071c81ceb073b01ced073b819e2241c3c501a722af2019707bb72e5241685064841c3e7b17ba7a206e901a676fa5c1b7c069981cb20c8721805e914060d55440073a01ce9073a81ceb063cc4070e81ced073bc1c3b072f81bb656806c8d0b4187f073e11f5fd0ef41bf5001c6e0739c1ce8073a41cea065b01c38073b01cbd063fbb72e4e41581b7777e073881ce4001ce5073981ce7069d81be206ea41aeb0638c1ae7001c7d2a8001c7206adc1c26071a81ce3073901ce5073982b01cba1fc069b81a70079063b89071d01c34073a01cea070da61d90241072db2a590241ea964090419b806bec02990c01060d0197e3c18ae00a640307fa990241073b4aa419207ae06bdaa5904241071d419e20648419ed001cbb072f01cbd06ea41ca4071fc2069b01ca606af4906b840071a41bfd071841cba072ec1cbc072f4032e1481069b819b0070a882432ea6201069841a640c8732807b721da410fdc8580772ffaac16828c19a20668c0071881aa7070e81cb3072d01cb5072d81ab8068e81a3b066a8706ab41c64072e01cba06abbb72e4241dcbea9b041aaf6f206bb059018aa068e81ce1dcbe65b041a3c06ba432d50a01068f832dd520164197b065e40070f01aa106fc01c34072b41cae072bc1cb006ac81cb1066901c7977206a9c1c3e072c81cb4070801972731071941aab06ba0f072f43d81ae61f5065e466f27a200a960304c86982c106dc1b068dc19e4068e99b8a58196a061eb72b98ec15ad728ca815818af001c37069f01beb
  | 17 => 0x400087541041b3c076899f9673e001d65074f41db6076dc1db8076e41a391216e600edcb30772fa5ac1066fc1d6507495bcc32d8ca010ee122631b90b041c6ca64b93b04c86e42c106cac83a83a96a4dcbe93b061f2cca81a7cb32a0418f177207fdcae96b0418ea85ca64a0403721481001d38076ac1c330718c1c3ba63b90b05ddc3214860185cb74a06172d928100b74250590ee42c172a066829d2e4ec1001da206c881c763a453c727200074bc1d27076801da1076881da30688c1b27075901b28177075d003b72d410b65f70ee06eb81baf076901b2a06ce81cf306a801b28edcba99041bb90a76438041b29076b41d3f06c9c1d3e4e10cba75804d88dfdc80329cca017211a0da7e96b043f72a2014bfdcbfe9b040074981b6b075dc1d78075e41d7a067e8183c0762c1b2c201b71074a01d7c075f81cea06e981d300b406dd41bb206cc81b2206c901c710769c2d81b6006c841b3f06cf01b2d074dccf41b2e6fb29df5ae5aa0ad8b899d98fdee9ff41b2306ac01b26162103ec96409052f05b41c76060d13b40075d41d760718c1b7706c981b7b001cfb075d01d75075dc1b2606de4014c8441073981ba013f068e036d4c601065e03d84f3b7258241068fc0073fc1b64073dc1d70075c41d72075cc19f37b906c94406f060d41b6a074841d75075dc1ce30ad074a41b7f77406db81bab06cac1afb06bf44981c6a6af076801afa06ce41b3806cd41b26074c0cd81b2742e7326f40decdfd9ac93e58e01afc06aa41aff733ca7e63b05cd1d843992d44e81c3d06dc41b2006dd41b7406c841a3413b0e7065d401fc070b5edd0b00073f01cf4075b41d6e075bc1d70067c01cfd4c183206c072fc1d7206e801cff073801d6306fb9321090558018bc062f4f981b7b06df5dc01ba0074840258c8c10669d7cddec1d690759c1dc1e818b663706a881cbf06e4ed066f0e074b01d2b00cba77041ca500ba752041c2b00a752305cf6e970cac16b7edca93905ce41c260dba518041b7b7257ae5b2067c16cd52988681087510804361d4601068d8eca7a041d6c062dc187f3e706b99469082814ee930cac1001d3e074fc1d600758419e13f40758c1b71072c41ca43e1073841b72075a418b475b621a04de57e41c3d4ba7af3f2cb6e32b051e81ce16ee001cea074ec1d3c074f41d3e066f81bf5070e1a072b41d60075881ced072b81b6a06db0506dd81cf0074dc1d6b06fb01b7462f5f24f1070d4306ec10c01a75074d41b71072bc1c6847acb6e93b041a79070bc1cfa074881cfb5e70708c1cbd42d072fd1adbb11e00074e81d3c072b19ef6eba4ec14e1066001ce6074dc1d38074e41d3a401a3f06d981b6706da01b6906dc81d3c072a81cfa074d41b6e201d67073e01aee074801d6206dc06073dc1d21070c45481d29557872e98c241064ed7b41b6c066b2dd724ec1677073b52f9d2e8ca81001d36069dcf07299ce41ceb5e2070c40073841d32074d01d35066d41cb45ff06dac1ca5
  | 18 => 0x5ee5f9c1e3a2e97659281075e9bc01bb0001de2078cc1e35078d81ab67ba0738c1cc1da60ba077d1efdedcfe40077841db9078c81e33078d01e3506ad428c1b6c072073c5ed01bb76ee066bc1e37076941be56efdbe965a041c2600dba50041df17e2076cc1c42dc1c81cdef9cc81d02901ce2428001dbe078bc1e31078c81ab20eb9638041df23b80768403b6e5c1077bdecc03b658c106f8c2cea1f65ac17af001db9076c41e2a078ac1e2c078b41dac06cc81c39070ec1c3c0c1d7b078bc2b41cf8077cc1b6f17916510706eec1df5077d0321d520107a07180a9c49018690748c1dfb1276b30a26fd0789c1edbf01e257c9061d00076dc1daf078a01e29078a81e2b06cc01c37070e01c390a9075e41e2d0ab0718c1d2213f4c5dc58c32e99601441e37075ec02ea50c100ba923041d81c3d072fc1c3c0769daa180cba7480432e9ca01073e16c01deb301cc1c19296d84754a92b04186d0fc077d0481ab01edbd81e20074077f9d72cca81001daf0769c1e20078841e220788c1aa30a2076880150848106e901e247626ef06c8c1dfba8dba7a05fcc1ce07a26f2ba6e93b0769ba4ec106485da64a053e01939503b4193f001dfa077f01dfd3f90cb6428041dfe077fc1df5077424072f41de3623001df8077e41dfa077edbac3c15941dfd061e5bb1fb41df4072f0187d6225b00778819f2423001da606fac1d7e077dc1df8077e41dfa07c06888806fc41d6852c0a0067b44c84bbb72e4a4166e6e97aa067b41cb0075a81ce706bddba81cb13ef06dcc21fb07e53a076e01cab06c8819ee073ad6b81dbe067c158c1b64067cc1ca6075c00076901df6077dc1ed7d41d690ca721804fdd7d419ec076f16b158419ee067c41b620730ca7428040076841d79077c81df4077d4329d52011f6077d81e41d37535001d7f075dc1df0077c81df3069cc1c82070ec1df506eac1df9074d83801872076c41ba76333b6077774001d7e06f8c1d76077bc1df0077c41df2069c8e626071073a41be907680196c075801df47a177306ea819e512a12613e3b5067981ca90758c1b78076c01b6b0c7632804f076c372ba62c106be403729481073841db462f42fdc7e96b058062a45101ca0071d42071ec1a1ac94a1a9c0077b21f2d92810758c19c19e6001d6f077a01de9077a81deb074e448c4dc1b6565af1b680075b81de7077a41dea00dc870041deb074ad38f723a5ac1a5c864a053d5a81889aac1d3e0c87428040075c41bb6075a41de20778c1de4077941901cbc06ef0193f074cc1de7066e03f43e44c419b9071f01d3606dad306cf81afc0626f3076a9896e1fa5ac106828606ed81da20759032a1d601da8e96b0772bae2c176c7a3863b90b041c6f071c8ed41b3a45ac4f0019690758c1dbc076f81dbf06e84369d9601181de0ba7e96b052df73aea281
  | 19 => 0x1070e01de106db01c29108cc9981c2c066e418b806a8c187a0668c99c84c8d018e507384bd80078ac1c70079f01e7d079f81e7f072ac1cac5d3071d81ea1077bc1cb7375ecb8769041d7a070881e3f071e41c3607aac1c270fecb58041c75070948c09078f01c29070901cb3732078ec187614494a075a01e63070ac1e6510be16f01d39060f48f04982d50ca01062d2d729d281065f84a80078981c6b077f81e77079e01e79079e81bfe078ec1cb0072981c71077a81c72078e5ea41c32237078e01c2e22a061cdea325f98ec11c1874071ac86fb070a48c41bf8071f2e31cca812380709f71f98ec1070cc18bf7ab1fd001e220719c1dfa079cc1e74079d41e7606bd8738a071b41e78079e81de64382c1d72341bfa175079bc1e36072b81c2e7a6229321610b04eac4f01e33070a41ea23ba070bd0e01bfc063f5fd818f8ec9610905e8836ea0a01061b8bfa0aa586817a622a1f8b8c752a040077f01c61079b41e6e079bc1e70079c41b6416c101c67077f81e72079d01de0063c41b3c1c1bf4071ac1ca8063cc88ce988d81962079f48eedd718ec1278070a418b4063d72a798ec1001df9076b41df1079a81e6b079b01e6d075905076f01e6f076f41e60edcb879041b2c075a06981cbe720081e650799dbc419ba13306cfc196b069fc1b28001e68079a41e6a079ac1cf90c1dba076ec19b800cb875041aa3176001df5077b41e660799c1e68079a43c05941df7076dc1e6b078f01c757dd4018a71a10e9078bc1d200eb25fa01e2706ff432ea160100cba82041bf7085074f9cdc406f81ce01e621b7079801cf5001df2070dc1dea0798c1e64079941e6606b981bea06fac3903941c72071cda070f41df4079a01bf01b2074c41bfe0e6071f81c61062902901bec06fd03a01e73078901bfa06fbddd0fb41c7c429070e01bf20e91b67e706fd89a01c690eb06fd4ea43b01d2322e3e3dae975a04f900077c01c35077a01e61079881e64074edcd819b00ad076c81bbd0ea7fc0706f0001def0779c1e60079841e627f9074b81be3078a41be5077c46bc1bf10c1be4062841be9078ac1bf772706e0cb7428049901e2c0e77340e8001ded077941e3e078fc1e60079841cf7073b83801def066ec1daf0fb9658041e62070881bf8061f86b05e01e200768c1f81be6073dc1be9724077fc1e21074dd5f5cc01bb9061e1cc5be403f6e5c117006ee6972dd281073c01ced73007ffd963090438dfa03f729601ca8d96b040077981dbe078dc1e38078e41e3a06ae95b02e42901a62071990381de8066d01da8078f003fb65010b9077fc18f41a51712c2edc941bbf073c1ee01be2201d3006dc029040a506ed020bd12606ec81bbb141be90a8070adca81df742f076e50b81e01ce87e407a001de4078d41e37078e01ab8
  | 20 => 0x4192c072fc02a5d98107b9c1bba079d01cf6078d81ee90668819b5067ac806ebcfb8cd003190d4117990c864107ba41eea0b9543804196da95e64b04e06de4506de00079b41e2107af81ebf07b801ee107aa41ba107b881bb5079bc1ee5078c402e9d80100ba765041e20076ac1c77109f47eca9619041d21067841d200659612e98e81001e68077f01eb907ae81ebb07af0506dc81dfd07b801e2c06dccbe01c74ca9e65b0419be1c1962333068f018a0074c41d21001e6607adc1eb807ae41ebb2a5071ec1e68064ec18fa064f41caf071a41ce2072f7aa584241072f40079901ca9077e01e3c07ad41eb607adc1eb807006c185072bc1e6607ae81ebc078a0eb81b78076d01c3c06e8da072cc1cf0071c01c6127607180fb81eb906eb08a81c6407b957064e436e98e0123506dcfb2a58241232066e43fb29e0106df418ed2a013e063d41c64001e60072941df4078e01eb107ac81eb307ad01b3406c068081cab0788c1eb607ae01e240693aa06dd01db006b070e01e7506dfd99c1caf073b01c6c070f41c3c0603ea079ccfbd6981c6007b841981e72477060d4cfc18b7079bc8988c81b702301f1075fc1c6206f94e001e3f072901df3078dc1eb007ac41eb207acc1b3378f101ac19c1caa078841eb507adc1e230693fb00cb9770419cea01b72070d81e73072b41cea071a81c3b2702653e8079c41c3e07afc1e703f7079bd1d418333a0062d48079b41b7a22d22e22422506db8922626ab8ca32a040078f01e3407ab41eae07abc1eb006cc036cc06806407ac81eb4078801ea1066065066d8e981dac067070d01e71073a01c68079d41c396ea070e01e6f07af41af30ec9758041e6d066801e6c472063d018301ec37d072ec18b2001e3a077b81e3207aac1eac07ab41eae075e402e59101079cc1941858241dfd070ec1bbe079d41b6d076a41c310637ff07194626b649801eae06e841b680dba648042ea60a010cc841cec23f22b262821960b049880078b41ea8063b819a6783001e34078b01ea507a981ea707aa01b28072d01cb5060701eaa077e01ce074df81da47c1c2c079a4c8c1c6007ad41c31501e67072f81e66070f11ac18293337b6062ad79c186d55db08cc8f4007a901b7b06dc32a58424123b273001e31071d81de507a881ea307a901ea51d0759071f01e3307a9c1ea9077d41ea606de5b37b076841c29072801cbd070f41926068ec1b71070b81c2d23826b3bb070c41eb2101d70079ac6070cc1e6d071bc2071b53e0d265070d0ab81c610639418ea27060192b001c7507790400c9875047fcba41b6c001de212a1bf4f500ca982040078b01c71077801e24079f41e7e079fc1ea0060d41d6b079984a426142c1c77077c01c2e079a01b743760c1c2406ed81c7b
  | 21 => 0x1075adcf1a073f419a1cb7ea6b041a3106890ec8675ca63a041a2c067c81a2a2e63f0001eec07b901f3d07cfc1f6000b875504a901cf163907d801ead2a82ac87cba6a04aa3faa59241001ee8079f01ee007ce41f3a07cec29418f20789c1f22070c01d3407cc01c2507090907584a88c8418fb0c874380562a306fdc4073d41bfc081c2a2f80758c1c2b074d41b22073b4a80aa0a9132a5001ee607af81f3707ce01f3937f072fc1f6307cece98906fe01ef02a7edcb9190430a1073dca8c1d3d073e8a881d2e27e073fc007b901f3507cd81f3707ce01f61074f41f39070b01d3007cb01cc1c2007b981ea81c1e8f91fa01a27073e4f9c1b210ffaa5864107f074ec1d2c073f41ce927c2a12a0001e7607ccc1f3407f070949f01c263b6ffa9e812ba066e01d3d074bc1afc0739c9e89fc9f8007b801eb807cc41f3207ccc1f3407d07cf41c50c98c6c1077f41d38066fc1a2c07cd01c2706e06ff01bfb07b841ea307cd832e9920100632110419ff00edb730419ff3bc0722f5073a01f35063bc1af93a000ecb77041cf00ba743804196607cd01981af585ba63a065d7992c1c75e64b041d25074801d2f07306fe81d3306fedc90329d4a01067d7aa7d92c1dcbe97b069d7992c1066e019e9001f2306906fe83681df1001eb1079941ea907c881f2307c901f2506e0ba068ac2f0196a0601c1f2606fe41a79eca9649072a59064107ac41f2507c9c1eb2079cc1ee8065079901bc1a2607cbc1cbb064ed5ac1f30088f419fc073ec19bf068a10ac1aea2ee073f419a607480007c801f22b75c43b041f2c079c56e76dbb12c1001eab078fc1efc07bf81eff06807b941a6a0b6065901bf3101f2107c8c1e6f07c881e600728c192706ab01deb0688019fe07c9c1c3d07cb01a2207b981a242231d5098c2c174b962a041820001ea807be41efa07bec1efc073d018b107b881efd06fc01bbc077e01961141be507bf81f20079b01eff06884ae9d6e98e8107c8c1f2807c84cdc1f20db7e65b041ee207b8c3f6dd201063cdda8742164007a901ef507bd81ef707be018ad0778c1ebe06fb0fb41df4064f41be0481be107a981e6809081da419b4063c819f1001ea3073a01e7b07bd01ef507bd81ef706043c072e01cef0668c1de207af4197c06fafb72a5a4107ba81ea4074981e660743b3067ec02ea5d01072b55a2a5718ec17e100eca91042ea552012d5063e46063e0800dca7404207ae01cad064e4ecc1d67069c8197806095e849dce800079f01eed07bb81eef07bc1906ee81eb607ae01c7f079f81e60077d41eba073cc1ca8074d81d35073bc371d0a010649c182377fc74e63b04df4007baca06ef32a7992c106ef0007ba542b6064ac196e06ed41cf3077c01ce5074c6169d0a81ca7e64b0418ad181eb1001e74078a01ee507b9c1ee845406ef01db3078e01e290728019eb064801cae0739c1aaf3c1ce2001e7307b901ee507b981ee74af065cc1ca4
  | 22 => 0x106dc01c6f071b4180025905417eb07db99872fa9968107adc372d4e01532b91b054ee58a81edb910904025840c1077dc21cc8201732ba1b07b6e84241962a10b0650a842c1062d8abc1a24001eee07eac1fac07eb41fae0f7077909b753219041b67072841f6007bf01faf07cf01efd07e840150c84107bb41f3e07dcc62c1eb606ddc03fa914106dad9a5d6e90e81cb6e43b041b6007e841b6707e8c1f7f001f34075e41ee807cb01fa507e981fa707ea03c41a2306d881fa9071f01ea207bd81faa07eb01fab2ee07eb4196707eb828dd6ea528107ebc1fae0718c6060069941bf907ecc1fb4076f41eb1ecb7539041f7a06d8c1a6a2ba06cc81b33070a41a6b069a00372dd010738c1a6b069b41b6a069bc1a70001f3007ca01fa107e881fa307e903b41c781c2801f3207bc81c6c071b47b419e21ac2f12b87ddf4bd032dd4e01079c4407384306db01b3772a50c8641072941d7f072ac1d7c2e906da4ba818c007df81e6c066079ac007cb01ee007c901f7d07dfc1fa00e907d944d41c7407bb8b98ae06a0bb41e37079b81a38072f81f6606da41f68071a8207a941b3d069b41cf8073ecba81d7a1bb06d9cba0b94ba4007cac1ebf07c8c1f7c07df41f7e0e80748c1f60074901c732ec0673ee07da41d2e07cb41d772e506da01d3d401d6b076881d6c066f41ea41f713e077941a439cba41d6d2e82e62e7001f2a07af81f7b07df01f7d07df839cae01f3407dfc1c7207dc81c6607a07cb01eee075d81ba8073bc19e4069801d300739819bb00ecb6505806791c4a53ed0c1b69069b019f4074dc1d3a074e419ef074b01d77075ebfa990641071c5ec81841d7f001f7807de41f7a0e4075cc1a2707df01c6f06d901c63071901dc2fc1afc067841df10c195f081fa80602c007ddc1f7807de81c3007df81c31076ccfc4007ae41efd07dd81f7707de01f79075c4807de81c6d06d882d01c6256107df42eced41fa53e7481e6407cfc707d841dbb3f3076f03841dbf43b0be064f82a01c3500ea9550772b996c1ea5321905d3294e810a7068981a3ea74e63b0508c007dc01f7107dc81f730b007dd41f7607de01f7906d069068910a8007ac81ef607dbc1f73071981b81c3b070e87066e05064c4206d5c1c2e0719ce06c9c007bf41d6207ac41f6e07dbc1f7007dc41ea2071901d69067b01b3a3ee067f41c65076841a28753962b041d6f07a42d075cc1c2c073fc1f3743207f3613ff068e772bf9ac1066dcf001eae07bc81f6b07db02d8018c854107d841d3307db81c61202a01c350cba63804018c40c1064a8ad4214c42010ad07c814dd906810709419b0ea9641904dabb1d4c641301d66075a81cf6174066bc19f8068c0bb0fd8007bc81eea07d8c1f6507d981eb707bd01eb427a67107bf0007bc41ee907d881f6307d901f650ae333074f41c390a00ba9738041c2c07bc81eb407c94c840329d9413262aa2ab06680406ca81d3d
  | 23 => 0x402ea4d813ae077b95062edcba3904cd019ad06ec81bb300dcb86041fe60096536042827074981cb50095323041d7072c36c0a0fc1bb20798c1ab706c8c1cee00a4313041c6406fac1cf1068069dc1af3075e41bfd0ac06ec81fe407a9d606f901fff0a0e41ff8001fbc07dc01fb40a0b4282e0a0bc2830072c05e42b4283100a9866041d2312b07df4283107ef81f7f0a0c802ea194107dbcdd01cf7069d019e607b9019ed07306c079902a5d6ea4e810a0841b2e073a41901bf937a075d41fbf72606bbc1fe207f81c9d2281ff30a0d41f6f07fd363aa5e8110f7f70c1ffa632e8c864107a841ba806eb01d6906eac007ed82829173071ec1bb7141d683000a09828270a0a02829172078fc1f7807de4282c07ff4282107fd82823064b1e07ffd509842c1070cc1d4192a074753b91b0400a08c28240a0985bdfc41f760a0a41ff4079f0a84ba32a0540c007ec01f6407ea028210a08828230a0901ca416d06fc01cf87e3071b01bb707dc8282607ecc1f7407d941abbfea321907b6e8ca4107c9c1e78074210804db81c72075e81fee07ecc1bae07d8d0074ff61fa9ac1ecb6219043fb6120184db62a04007ea01f3c07fe41ffb07ff05941d7c0c1cf007ff81f6c07ffc1c6507cf58901c6607f8c1c6807f841beb6b187b642a04576c07fd41d3906dec7201e7e241c26281ff1001f3a07fdc1ff907fe858c36e58a0106ce4c89da41ced73907fec1f6907fcc1a29069b9cfc1f3a341fe00096431041be76ad074b036d90a0172b941a046edba31905d52e8ec1079dffa8c424106ffb6dba8ec107fa0007cc41fee07fc5cae8c68106dc81ba4073901f6007f8c1f31526410a041c62941a30b04007de41dbe07cb41fea07fb01fed07ec9cae5868107fb41ce00af07ce81f3c07efc1f3d070e0507cb419ab061a7b2e50e4106e884b81c3d06ea41ca7071b81fe106acc18dbc8007dd81dbb07f9c1fe807fa41fea133069941ee4ea93219041ab606e981aad07fac1fec07ef01bff0749c1bb206ec0bc830778c1a3e141d3106aadac41b6a078fc1fb707ec01ff106a801fae0619a1db292c16ef06ac0007dcc1f2707dac1fe407f981fe713017c066b832e58a012ef072e81a6107fa01fe97a02fe2fa0c8752804cac1f3632d32f07ea85069f0607fb612e4ca8107eac1e3a07ec8007dbc1f2307d9c1fe007f841fe207f8c4b01cb707dc41f3107f941fe732907fc14c98c6c107ab90f02c81fb607bcd2e46141fb3079981a2032f07ea06dc1bab101faa32a32c07eb03f7212011a000cb842041da906d841e22078d81e23078984a0007ef02a41cb3066001fbb07ef01fbd07ef849c1d2643800b9632041da607efc1fe107cb52d01dff4f13f9079841e20078cc390ad01fa507e9c1f72078881eb80788c5a8007da01efc07d801fb907ee81fbb07ef12b81fbd072c1507ca81f2b07ef818e207f801f2c07efc1efd32906ea0197407f84f0ea07f88021d4d0107fa01c77541fe307f881c6c07f9c1b6e
  | 24 => 0x428781e10a1e41af356a181e6f0a0981fe6201b26070b41e73ea97649041df7070ac4c03d81d7a0788cffc206ad49fceac187007d941da0079d01db53be079c41c603bf070f84e000a0881e670a1cc28740a1d428761bf3b0078a01c7300ca965054901b21079b01fe40a1e41fe54e50a1a41e3b075a81d6f465079c028a1079ac02990dc106ae028a1079b81941b65079c41b66001fff079901ff70a1c028710a1c82873075a01aff0a1d01aee56500ea975041e690a0801fe00a1d41f3d077c82079b41af30a1dc1f3c1af072a428784e20c1c3b16c079e53801e78078c12e84e81e7607890f0799c598007ff41e6207fd4286e0a1bc2870566074c41e68079dc1c26079b01e7822a5f992c11ad001ffb07ebc1ff30a1b0286d0a1b8286f0a1c01d6310307efd2b05a81d2f0789c1d2b070912ec6212d06b12b474f2b8ca43a04007fe41e3e07eb41ff10a1a8286b0a1b0286d1b60a1b9e00feca404b06ac81e6307fe81fba0a1b828700a1bc59c49c1e674a50a1c41d283b95be0a088e981dfe12b07990286006b8c1e3206af81e660828795ba0a1e01ae40f1001ff7078f01fef0a1a028690a1a8286b0a1b01e6207fe41fb906ba41fbb0a1b86b06b41e664a406bb428703b806b88e941ae44bb47406cf41e680f0202e990e01078fc1e6f1a7079bb72b992c14b14bb079bd0ca986c14ad752a61b044e81beeea7f64b041beb3f0b5ca43a041cff001ff0078d41fe80a18428620a18c2864078942bc1ff207ed13853c02b52a41dff4b00db5438041be7001fee0a0fc28600a18428620a18ca0c1ff00a19028651a31a45340a19cbde9d5086410a19c007fb01fa007f90283d0a0f8283f0a1802861074d110828620a1901e70070b01e714b147c0a1b41e7606b945994073f01c7307707480007fac1e3007dfc1fe30a0f0283d0a0f8283f4091c03fb2981074c81e3507eb028600a1881e6e07eb91dc1d2547b079bc1df63ab073e8206a901cfe071c52a919d28c286b47c47a47e4e10e847f001fe90a0e8283b0a0f0283d1a61e006bfc283e5340a0fc286107eb41da506a07dfccd0282510286a07ca41cee079d91e4283147c164078981e3f0a09c1e7f571073fc036dd101079fc1eb20a44e64ae42ba61a051ed3891f4007f9828370a0e028390a0e81cba1a3079c02d46f41cab0a0ec1fed07fa4283d0a0b81fef07689207fb01be7060951075e02828741eb06c1a2e06ac4007f941f7907ef428360a0e028391a207cf81d2d281fa70a0ec1e6907fa01fa90a0801e6a077c4f9c1ab10a1872a5d524106fac6e01cf46ab06fb41cf8069f81f41d81e6e302cc1bc1c243a5141fea06be81feb73274007f8c1f7707eec28340a0d428360a0dc6801d2b201fa50a0e41e6707f981fa70a0e81f7837d
  | 25 => 0x41b231ad432234079f428b643c43516307a8c1b60072b93f828ab07a994d41c2542f0a2fc6ea97219041fe907ce96ee1325ca8107ab448c1eab42b07aa40321d5010c853280400a1b028200a19028bd0a2fc28e007b8028e1076d028a80a284283042f4e80a2a81e780768c1ead07b8cce10a50a109c0321d10107ab43210ca0122607a9c1ead07aa400a1a41eae07ff428610a2e828bb0a2f028bd2260ae0637c30af076c428b107ad0282d07fb81e6f141c7307ae01e750a2b89801d7d4bf66007a9428a326147b5299853219041ea60a2914c81ea826106fb41fe12620788400a19c1eac07fec283f0a2e028b90a2e828bb224301eb30a2f02b428af0ac06107a741eb20a2fc282b0729c3aa60e0100a8761041fea312ec1eb4079c41f028aa0a1fc1eb80a2841ebc191dd49403b29941fca6219054b53f003b2984106f9d4cd3d12994e5595598580207de0d077f81e7f06aa97a01f2c1800a1841ea60a2c828b30a2d028b51fe07ab028630a2dc28b90a0941eb006cd81af706bd52f828e207bb93d54a13d81dfd06aa41f2b077e81ed4a54f14fd3dc00a1801ea507fd028380a2c428b20a2cc28b41fd075d0286a07ad81fe5072801b6007aac28620a2e0282406be81dfc075d828a507abc1b35173079f4287a5244a407bd97a0287c075cff98c824107ca54a4256306f901af506bcc4f52f028e007bb01ef6526525079077e13cd4e949d3d54f401fb5e607ca025e4075b13e400a0f428ae0a2c028b1079b0283f07b84282153d4e907ac539d2f000a0f01ea10a0d028ad0a2b828af0a2c07e41ea80a2c41c7900ea963041b2a0a28c281506e44286507a98283d0a0f81fff1f0071d93fde401fe000edca3041cb807aa539d7dd2c01ea8075a41af006e8003b2a5c106ba818e3ea752190403b259c107abae329d6815b2075b41af006db01df25e3075b003b2d541070a81eff141d6854ca63a04207aa14d13bc1e630758800a29457ee00dc75404606dbc5535002831079d828290a28828a30a2944dc28a64f10a0d14d13a97bb15398ec152107a91fac37150a01a54e63b0773fa968100287d0a1f8287f0a2813c52a428a20a2912f028ad00282b079c01fbf0a1f0287d0a1f8287f1e8074ec28a0075cc1c05781e760a0b41fed0a0b81fef0a1cbb2a5da41181be500ca973041fbe0a1881e785e6078d5206e807b01bf1071a41ab506c901b7606a941e7c06be01b39079d53b4287107a816941c661e106ff81c6407bcc1e77ec652190539c1abe079f16b9f8d2cd2c400a09c1e6c07eec28780a1e4287a0a1ec7901d6f06c35a079c8287d07fac287e07ef01c67079d85078cc28a01028a1074dc0372e9c1175ca9761904188ecc1b7c079fc1b6b079c41ab107a801c62281c601b6079cc1f64079d85dc00a0901e6907ff028750a1d82877
  | 26 => 0x52b019610a5b4cc828b10a4e87e01f3d0798c193907ea45f029200a1a90bd2a01b7d333fe94319041c7a37206b8183b3070a8f8e172d0e811c1ae11f53aaa7cb43a041ffb0659800a3a028e00a4e4293a0a4ec293c2a50ca632805d06be03a594e013773a43b91ef0a2a0293c37a069e88891b8de0a632b91b0428aa0a3dc296507cac30a5981f3375cb63a041f351740708c1b7536b0028e30a2ec29340a4d429360a4dc1db785a942a041fec061a0e80286a3b56e8066c428a40a4e3fa50864100cba6504e847f0d3032ea0e010cb6438042877a64b91b04dd81f6edb6e94b041e33060a80214c98107a8cd071a81c3c3fe0028ba07bfc28b20a4ac292c0a4b4292e076b89dc1a4e0a1f0293007ce81f3c4661f64623363ae00a6536041fe40a1c81ffc07fecc90287700a763004d062c41922079a95a6b943a04293807fd4cec1cb700a6436041e69063a81e3207fd6e9ba52c1dcbe94b041925a6cb43a06972d0e816c1838dce965a04ce01ae200dca5004cd57063e41ab336232606fb828e206fbcda41e7c7fe07bfa1f2d0e8185da62a041c2f070f4fc400a2b428a50a3f828ff0a48029213a07028af0a1bc29230a4901f2d07cbc906cfd0e47a419764353a107ee01f350a19828722f8632a91b0428e5064a0907a901e3733036d0768c28ee079e01b240a39c18f90a3802928061841bf40c1bb00ca6428041bea06484cc800a28828fb0a3f428fe075f899c1d3162d3a3ca6e93b04286b0a3fc0372a0813a2063d81a7dfe9310904193b0a3d4dfdcaa4c6810689cbd428790028a50a1f428f60a3e028f9075e49881ef3060a41b2a37807c941f27071cc28670a1a028fb06becde50c4784196e42d4657362f007ec01f2d0a1a8dbe98ee46c10a2f41c2c079ccd95ce01afc40f00c96520428bd0a1b828b57350a1c002a1d4813340a1d9cd4a73773814af0193637c2bb0fdc6580697190a81edc64390400a1f828f10a3c81d72060901fa90064327041c6b0a1841c7d7312be73333006a80afdcd696e4ca81d64e93b07fa4c824100287907af828710a3a828ed063bc283b987e96b04cd86d0bf4506aba9f2d928100286e0a39c28e80a3a428ea2a30a2c028380a3b019380799c6c83063b1ff0cd018bc2ff2eb7e432f0028750a1b428e60a3a41d6932407dd8286e07bd428374310a29cda46c4a881e79064dd90ae46c1063a8cc8edcd841c2333c0028730a39028e50a39828e72303e4064885ec1f7e0638018ee0a0dc283e077f81e3f36907dd01ee1067d4d8c28a507ae47f800a1c81eb70a098286a0a38c28e40a39428e622f076e82dc2c01b0294207af4283442c074dc1e6a42006bb90cc1d6827b3fe062fc1ca306d841bb30700fe078f81b364300a2ac1ee0079841b7d0788028ac42b32142f42e00287107ad828250a1a428e20a38c28e40a3948b81ebd076e428b90b606b0a4241ebc0a1cc28330a39c2835071ed0ac1ff6
  | 27 => 0x1066bc29a830287d201abb47b43007c981fae7353f2684b019ed3f31019f7062a01ee0874c93b050a4de020a2ccfe4d501cba07ec11f168c1ce8001d3c0a0bc1d3a0678c00a4dc29a90a6a90c6e42c11818e007da028790c852080550dd86c142107eac00a4cc292b0a69029a60a69c292606a9e1d6e4ec13a03a106a8c19b106a9c286407fac7881be33b9071c41bcfc83643b91b041ffd3ba0a5b400a68429a30a690282707ffc29a6066ac28fb0a5ac1aa706a9800a4bc29270a68029a20a68c1e231018b53ed0829a5066b81fec1bf4724eb06f801cbe3b63f72000a4b829260a5fc29a00a68429a206abd0904421062d0fb029300a3c029a407be8f981c3d26a4ee4ba4b63e707aac187c0a087cb63a041e81a4fb4197f065d018c1d2d62b0b407ff05992c8ff41b2500292c0a490297d0a5f8297f0a6801e20876b43b0418b107b3e90a4f81cac4e61ed06c8828ed876a91b051b53981bbb2664ea072e4ec4fc8306aad1ad080407bd81f7e2950fc07588fdcfa8507e86590c824107e8c1afc72a0029200a5e4297b0a5f028fb067f019a7069f028ea0a5f828b6067bc1ebd065d41c674e84b40a0e81a7d0653e82337c1d5e07fdc1fff0a3cd1e41a7f0a58c1a7e0029270a5e81aa84683fd07ce41ef307dec70f9074fcf9c1d610a2ad532d8e815293f30029250a3f429760a5dc29780a5e41df9060062acf8cfe01fa507e9c28e70a5ec1bf83610683f93702614ad4e50a5fcdac2c81ab907cdc28be0a3a8dc41f790728429d90a0107b8c293d07b88286774fa962d93c1d3e28293636b33106be616990e813fb06695c904074ec29a407db01ebb0a0ce9d2e46c1a73b91b05c8c1af80029710a5c8297407cd4369d4e010a3c9d52a46c10cba73804c9504281063d46f800a5b0296e0a5bc282507ff0297107cc440a4bc18a2060e000a3e828f20a5ac296d0a5b8adc1866062801b700a2f0297000cb960042948d52852e41be1874b91b0429428bd066e9da01b7206cb818ad181fa3537642a04a637061ec1f68641b90b041d306f80a4a61cee46c1079c829cc420128c0610028f30a3ac29640a59429660a59c1de73e61028f50738428b50a5a41c2222f47b0a39c29210a2e2976dce81079a41af5864b91b04e91e9c00a3a029610a58c29640779018760600a48c28b2478079b4675f201841ae706bccfa000a3bc28e70a58029610a58829630778cab0a061d5f0a2c4296522b4774c28b40a5bc4079981bb70c1f600a484187306e0a4880294c90106c901e6b11b7467c1ae506bc4f9800a394293e0a4fc29612fa06cb4b0a2bc92290028ec0a390293d0a4f8293f0a5801de02a907ce8ea47061c8ea828ee0a2b82962069f0296c328474
  | 28 => 0x429ae0a69829ff0a8842a220a78c1fa70a0b81d7c0a89029e156e2ea4a246007f801ff01155fd7292032e90a014a76fd3e6edca8690400a6ac1ff00a68c29fc0a7f829ff7200ca4328051f4ecc32e10a010a5ac1fb5cadb84a04f852881a30fe96109076ba6128107fa400a694297d0a7d829f70a7e029f9079e50d91891e118c28540a69c1d730a59c29fb06e881b35072d14c5594b84293c1240a5e429b943706ad028b007edd0e5307fe41bbb4029700a2981fbc07dd028ff07f809186f8192707f9846a3064ce10ee46c106f06e9d0ddbcc1ba36f90e0329f2d8e815fa0b06f30af2829b607f9400a688297a0a7cc29f40a7d429f6079d81db006dd819242028794330f2075c01ef73b90a1e0ab03cc1fbf3e5241ba50a6c10d5bc5bc9bdd7e6932dce810029a00a5e029f10a7c829f30a7d01e7433d09654280428f84300ef06b8028a90a6a029a1075b429610a7d429630a7e001950cc106dec5c0297107ed19b81cad863b91b054a429710a6c50bc1e1532dce811c1f375e60b843c0a6a82967074ac1b7b0a6bd2fd0bc2a01b7f076801b7e06df000a5ec29730a7b829ef079bc18fd0a1c90b03ac297d075a4ec90eca943b0ed12861b90b041b7d42d6ea5f1a4cb63a05bb9ba36badd28107cd7adfe5ac13580029760a5b829e70a7a429ea079a8ccd09c39828a642a43400dcb570429620a4dc297806da01bab00db65005480ac03f03f818290f7064063e01efa0029e40a79429e607fb4292507eac29ad0029720a5a829e30a79029e50a7981e660a6901f7a0ad4230e96548041b51910bc1ff107fcc29330a79c1b6e4653bc2ad7a806c941fa30a4a81b66469101bf407e9828b10730ad0a59019f00a3d41f2622106b981c223fa3f82f7072c1d32d8e8175cb64a0429ab0a7a429e800296e0a59829bf0a78029e10a7882f9506a46142c07fb81ff02029700a4c029e407bbd188ee41c7d2aa0a7bc2a81b2207e8029270a5f002dd4d410a3c42834065981f7d3036e9ce0107f810904f909419c18ba0dc842804fd2132d8e810828fc07f901b3d76b0029690a6ec29bc0a6f41e3d0a69579c1fe00a5dc296b0a4b56c802dd0d41071dd2ad6c81cf700296707eb0293f0a6e029b90a6e829bb32406343a07f9c1fe94250a4a429bd065fd0ecec93cd49d3bca8c29e837406bec1fef3b30a480207ed419bc3029b5076e01fb80a3e41ae85400a598293e0a6dc29b80a6e429ba078e81fb006e9829428ee3f7063b02d829bc0a4a8021d4c8107eb4284297b0a50a3f81af90a285cb63a04282b00dc8500610aa46c1073c41ba04a507d981ce30a3d16062c0fecfebaebe5ac107bdb73fae28106ad43f71d6013eedc7e94b0429290c743280400a4f029340a6b429ae0a6bc29b0078c0be41faa06ccc036e9d810a194da0029d8cc1442a8fe028fc0a6c13993e81a23276
  | 29 => 0x10a1814f41beb5b7068f16bc28620029eb0a78c2a3c0a8f42a3e0a8fc29fd07fcc1bae0a6f81ffd0a59473f866146c0a2a4283f0b85b65ae0a1841a3b06fc01f6c0b44e20eb0029ea0a8ec2a3c0a8f42a3e3fd06fcc2a240a98029ae0a8c428b60a8a0187b0a3ac1a3aed96319041bee07fc41f63442a6a46806ef12fc1b3d0ba0029e80a0b429e00a8e42a3a0a8ec2a3c531068f92952ec03ae5881069ec19ff0a5e429a90a8f418630e407e9803b2e5c142b4e006cd95c82a2106ab8187813a0a3f01a754bc0a6c52d828e7465065ece4bf0029e50a8d82a380a8e428f00a8ec2a3c07ed02a271730a88000a79029bc0a8d42a370a8e018050a698206ab55b01f360a6a458829fd201a78452f819794bd0029e30a6ec2a340a8d81eb706fb41fb70a7f46f8fb028240a0e8196500ea960055b81ce47650a0d41fe606bc028ed0cb852804fb81af116d72e441be407ec01ffc0a2e01be63c1ffe0029e00a6e02a310a8cc2a3407ad12cc28210a0dc19620a181c181dae0a6882a3607fb12d3b72d8e4156b57f567876b63b0429a30a7dc18720c206bb01fe20a0c4fac9075ac29f072b6ae390811c01ff90a2d41be14cba01be306507fedcb9449ce400a8881a3506f8828b40029bc0a6d02a2d0a8b82a2f0a8c0de4b9028e807ead8c82a280a8c829a043b0a8a828ee42b0a6bc1b3e06ebcc9c1a3207ea018720a0a9106ff11b828220a7b800a6ec29b30a8b02a2e0a8bcde038c28324ae0a0ed70a5f4297e0a8c52bc4567563061b029af0a39829a00a7b41fe3065c029f43e807ba81fbf068cc2a20068c4186d069bc28b206f801a7d87a642a052d028280a8a12cc1fa60a3b329f65ac14283240a6b000a6e029b00a8a42a2b0a8b01eac0e04ab0a0bc193a07fe41da60a5e82a2e13607f915915801ae77ef0a5f480a7a829f10a2bd1a8186c081bbb06ba01ae60a7f41a2e06ef4186e14d0029b70a6bc2a280a8a82a2b060a9ce829e90c1da50a5e42a2d07f8d58d5dd4fd1a428e20a5f0c0a7c0186b061b41a2d0a7c5c90282a0a2e01ff2cadb85a041fa506eecb801ff374c7267312800a6d429ad0a8982a280a8a429e70bd0c297713353d0a5e81f3a0a7b8206ee81ff25fd07fc1c8800a6d029ac0a8942a270a8a0dc429760a8a958029e80a2fc1fa007e8c19380a2d429ee068a81a684ae3ed1341351360029b30a6ac2a240a8982a2700b8747046b429b40a5d1cd41c6453e3e53e90a2f41fa13eb06edcaf12b0831cb5c9860029b10a6a42a220a8902a2507a9429e30a6cc1d7f0a5cc2a270718d4e4bb518c29760a7a80190c4c1068a140a7a9bf41abe0a7b01feb06b80287c341bb33e70fa58c824106ed41bae4a910fa00
  | 30 => 0x143e061a028f80a4f029730a18c1c260a28e129d4e8107f8860a1941fe34ee5284e8854a62b055c13a03721520107fec5a83ac39429ad00dc8420763a596812a3002a2b0a88c2a7c0a9f42a7e0a9fcfa01a7b0a7b56dc1af44a70a4d81ca30a5b41ff807ef52ac1c6c525002a7e6f90a2e829ee4780a3c41bac002a290a8842a7a0a9ec2a7c0a9f4f993f10c86e05c02a2b0a7ac2a7f0aa842aa00a2a550a5072ed6c41af24a53650aa893f429e20a7b91d4296b0a0ec2aa34c1fbb0a8f8b523142aa57640a2cc2a6e07dec21d4c6010aaa428b34fd5270aaa019bd752b91b04852012867d00dba7004dc429f9002a250a7f42a760a9dc2a780a9e41d25069c8bdd1a42a3a063ac2837077cc29e90a0e8282046a0a1fd3ec1820244d440a0f52dc2a380a8fc4b86ed96419041a7a064e41826062e9d910fa97258e8143c002a220a7e82a730a8d0282a7fd074e50bd3ec286a6780a1ac329d0e014f806fd0483a59042410608800a7fc2a700a9c42a720a9cc1ef33bc0a8d028a20a9e02879071802a750a78c2a790a0ac4069b01ab94f57fa0c1a3b0a4f81bf20ad0a8c42827060d90b01ba106fd2169d0e8106bd040a1b000a7f42a6e0a9bcee81f740a1b82a300a1ac2a2f210a800a9b42a6e0a9bc2a700a9e028a60a9c82a74068e02a7d0a9f000a7ec28600a6bc2a6c0a9b41a685bf2ed0a6c0286c7610a1d428660a1bc283006df81a370a974380428630a4e428730a1cba5fd92c10730a1d5f9d0a428eb0da5428041b260029f70a7bc2a680a9a42a6a0a9aced01a670a4d429f90a6e42a6d0a8f81f710a4d81ca95a357f06b802a78069a01f690a4881a6907e881f780a5d41aeb07dd02a2a069913b42a29066b0186b4244ee85a732a059b028644ef07f893c01bfc0029f50a7b42a660a9a02a690a1d428760714829f70a6dd3a41ce8081ca75a1331390a0287d0a6b82a2f442a310a3d8c0a8cc2a2706fed08d3bd3b800a7d029ec0a9942a670a9a01ee80a1d028754e73fd4e80a7d829b60739c2820341ca65a03300a8b828ff0a1f028260a6b42a3007f8c91ef202a26421422060ac28bb069fd3b41be90b30a0c13b81b01bfa0a0c41d7c0a1a8282e10018c404106d7670a2b419ddb9da060828675645b65be002a630a9902a650a9996d82a680a9a828760a1f028770a9cdb98287f0029f10a9882a630a9902a650a1c828232fc0a29c210c42010a6c82a660bd3b30c97548056cc8f42a700a1f028a66e30690a2a58fb6ba5d2817630029ed0a0c829e50a8f82a3f0a9802a6106fa429ef0a6bc2a63071fd5e4ca429a407ffc29670a1854f96e16c02863068f41bf306fc81f6e4e70a8810983e50901df106fb400a7b029e40a8f42a3e0a8fc2a60201ffe0c1dba0a9881b6107043a091f829a3061
  | 31 => 0x41888dc2aaa0a9a82a6b0abf82aab0a9b01ca507ef02aae2e90a19028ae0a4a0292a00cb761041d6100cba610419f44f100ba65404292c00ca767041c34075e50f3b2ea52410739c02ea1401070d01c3506f84032a1c010aaac2aaa0aaa16a97b87a41b701f607a882a3f0a0cc2b2206dd41bf50c1cea06abc1ae7071b5ac96e41ae80abb42ae2502aef0ac8051720fe06cb4d842afc87ba64a04d842abb06fdcbb400a9fc2a770abc02af10abc82af343c07fec1b7a0a1c01fbf4371f40a2f01f750a2d42aa10a9882af50abdc2a630aae028ed06bd029210a6a41d740a6fc2aed4ea0718865a80ac807e83573072c81afe06fcd7dc1e6a07dd8cbd7e05c01cb4076f81b2b87ca64a041da206fd42ab906fd00070c87dc2ae75b5002a7c0abb42aee0abbc2af0439588ad4b41a221c2af20a9fc2a600aa8828fc071e4193762a2bd00ec9630429e9067a429eb0a7b029ea074d41db10a0dc2aa20c2aad068c02aac06ee41cba0778ca072fc02e9c881432070f47c81caf07dc41ae01f40a1ac7d41aef0aba000a9e42aea0abac2aec0abb50d82a3c0abbc28fd0a8f42a300aab42a1d42010a3f42af40ab8dd64842813635af06506af429b90a7bc29790a6ec29f0079882aaa06ce019a10a4e01e33066801fff0aac02a3c002a760a9b82ae70aba02ae90aba81f6a43337e0a389aa10527067f00258c54106ca029e157c0a7882a770a8e02aeb0a9e02a390a9ec1c7206aec02588441078fc29e40a79429e62b5062074b8287a0a0c019e2070910b321fa5ac10a9f42a7ccbae96b04372e9e010aa882a640aa8c28a70a8a02a650a3f02aa55e20abb429e9dafec8a0429ee3380a7a43f69d60106ad828a8cb6e94b0429ef0a88028af067c0187932e072e81a029e80a2f019f20a5be16d0ca810a8e36d3a4ec10a8e769fa52c1071ba976d0a81a5dcb4a06d0b246c1002a670a2b02a3f0aae02ab90aae82abb07ced0907d9f078d42a290aaf5eb429e00a4c4aec1c225f34e33a37b23dfbdf8029720a6a428790a7f82a3b0a1b828f24f907fe428340a1f218ae46c11a20a1fc706ad87bd4913ac3b803729081070893e36ba5968154a862a0418360dca54806972d8e81002a600a2942a380aac42ab30aad01f340a0e5eedfdc287d5330a1e828e00a1b0287c5346b00a1f832e9520100cba4204036e9001060b81bfa0ca532804182f0a7dae985a043f72920106b894d000a8e42a310aaa82aab0aab02aad3f60a9ac28617e14620a2e428bb7a40a7ec2aaf075c14b57952d4dd529119828e10a5ed2981ae407fac021d518107fac2a743c852e4a64a806ccdd2a58a810a7b52817cc306a9c1c785a65315302eb07afa13298a81002a350a8b42aa60aa9c2aa80aaa41f293f24e6066ed3cc024c84c15775270a7d829f7070c41a7aedb921904aa81be736f061a829751c28fa070a01fe50ea07f985be13698a81061f92a000a8c42a290aa882aa30aa902aa507c94fb82a243e74ee5240a7cc19600a0f41bb35bd4ad36d
  | 32 => 0x4206cc043ae0abc41d220ab982af0073c02a6b0748dd073c97a01981ca206eb81bb30a2b01af30a8e02af806cd41b3812606ce42b2d0749029f1002abe0acbc2b300acc42b3247b0ace83e01b2f0aa842b340a5882aa20f9066c82af20670a58d8ec2b290683aa0ac0a8802a360a1c02a220a8dc1d200abc41b340a8bc20a5fc286606cc019e70aa8c2af70018f6068e81a38068e400aaf029210acb42b2e0acbc2b3047906cb01b2d070881c2006dc029780a9fd3c42b320aa802b2366a0a7f01b222360acf41f663ab0a1b81fbe073f419a7639075801bad068dc7c803fa51c10a8e403ee50c1002ab90a3f82ab10aca82b2b0acb02b2d07eb51d95a81a3f481cc9a01974282abb0a9f02b2f0a4f42abc0a9f41cb60a4e4293b7c40aafcbe82a290a8a81a27075cc28bf077bc19c1c69202ae30ab8830a4f82aeb0a3bc8e029640abb42aad0620613a106a0633e10a89978018e40a3c81ac29cf8c2a2b06e8c1aff379074941ef50a8c5dd41b200b30a8c81b02927068f42a330a8e8029509010a6e45986801b02aa506d06e072ec1bc1c01c400aadc2b280aca42b2a0acad1d02ae806fd400c841c1068f02ab80a9e42b2c0aae42a7a065501cfa071982abc0a4f42ae00aaf41c68071a7b6ea4a410acc16f9c214942b360a8b90bc1ba906c8030a0f42b2387b942a04cb87d019c022e5c00aac82b230ac902b250ac991bc1a381620aad02b280aad42a76071882b2c5fd0abb42a680a9a42ab80aaec2ab90acac2ae40abb8183a0ab8c2af00a5f0021d09810600abcc2aff076942aee06d9150719000aac02b210ac882b230ac915841a36160241a88fc196b0aac82b260a9d01cad0e12f10a4c029325819fe0a8802a21781d6a0a2d81de60718070aae82ab90aae050ab881bee0ab856e402e9cc81791b42aec3f7429071841c6206cc42b3006aa0dc425fa0aca42aeb0aca000abfc2b200ac886c42b290ac986cd906a42c10acb400aab02aa40abf42afe0abfc2b2007e811a41bed0a6d82f528c1982a6f0ac8829300aabc2a700a9fc28e26ac067e42ae05429370aa802a630a4c42ab2067e8dd1d0aca1d64c42814c28e4741e7606da029f85b25fc0a7f41af10a8a41af2782a2c0a8f429610a3981a2d062d828e236b073dc5cc2942a780a3e41a2f0617c1cae060062063064002aaa0abec2afc0abf42afe4a1068c019f70778020a7ec2aac0ac802aad067e0a070e82ab0074ec2ab41d26bc002aa90abe82afb0abf02afd0aaec7c5aa52801a2f0a2bc2aab0abfc2aac0a9b41be70aae81c390aabd81c2ab30aac829305b25f6070ec1bfe0a99c2b2a06df41bfd1bf3b4702a2a06cd42b24282ae4070801bff002aa80abe42afa0abec2afc465539068b84e0d
  | 33 => 0x113807b0a4dc1d3c0a4e81bec42812e25bf4b201ab07bf0a8b50a41caf1f40a4c87a829660ba5328054ea58681081d31074f81b371750a8e828ff0a5cc2972001ef80aab82af20adb02b6d0a1bc1af1074e41d31770074b8282a0a4f024b14fb0a3f81bf70a5c51842974002af90a4f82b3e0fa876963b0418f4063e90ffb29d0641002b670ada02b690ada82ae90a3c428ac0acac19320a49c29760a5dc2978075ac2aba06db1e982b760719c1c6806cc83dc1ca8074e47e41d27207ec728ee000ad982b670ada02b69076a5bd42976075a829780adac28f00adbd9802b300add82b6e0718c29ab0acc41c670a6b1f902b33071a002e9d181074ddd885b9d8c00ad902b650ad982b676f30a5cc297406ea41d680a5d8297d078a428af5fc0ada4306eac2b740a4c02b6d63e7a30adb325f996c10a6a0ea42b2e0a6a5cfc2b307600abedd842a614f3002af10ad882b630ad902b650adb4283906d9c2b260a3b03d82b670ada42ab50adc82a6c074d1e842b71074e01c630f20689bb29906410dca738042aaa53a642a05ce990a810aaa8ebc1c7f1f21f0002aec0acf82b3f0ad8140a627b24206cf0296c07f8c707aac29f60abf41da6072bc1d30002aeb0acf02b3d0acf82b3f07700963110520a42791c2aad0ad802aed0aab82b610acc41eb506ce81cf06780a5a8296c074fc2af00a1905182b6b0a7d02afb073d42a3a0a8ec2a39069fc1c28076901e200abcc1e325f306ca41a01d2d06ef82b2b073ec1abb073fc1fbf0a9dc28a2118d42b2507184cdc1c60cba610905d4e986c1002b380ad8c4ad8e000ab982b370ace02b390ace82af80a3f028020aaa42b3c0acf8296a0aba42aaa06f0abe99d02a260abb02b310a8d0296b0a3fdc07ac429f10a7a01fbd06ec01b250a6941da0002ae50a4a82b360ace02b39066b01fc9d02aa80acec2ae80aaa419606730a5941d3307ef01d32066842af706c942af90acc000ab902abc0acd42b360acdc2b384a10a680c073a41f89cc2aa70ace82ae70aaa0ddc1b340a5902966070f41d390ad959c850a8c81d7e07a8c1e3e0a8d13bc1ee5074f10e028760718440ad8028b1082a3d074c41d3206ce819a2066801f290679c2afd437002b350a8ac1bab00ec945042afb067b800ab842b320accc2b340acd51f81ec9c0fa42b370ace42aa50ace0296166f0a9e02afc62c0a8842af30ac8c2b62074b82b240a6ad8e41d230a4cd0e41c3f0a6a10f41d3c078e000ab802ab80acc42b320accc2b3447d4b7070901ce50ab84206cc02b360acdc1df60a1f01cec0a9dc2afb0abc82b220abc41b2f0a6a81d240a6a4192c0728c1d2906ea81b26074941ee1074ac29a60748c1d280a1c82a31073c41d2a074b000aafc2b300acc42b320accd1f12d81b2f28297b073902b350ab881a2c077d59b429ff0ab941a2d0acec2b60
  | 34 => 0x123d13b23f002baa065982af23fa00b96140400acdc297c0aea02ba90aead3d029b70a6e01dac7f37e70a7902af50a5b029e80a6881cba06491fe429e9072a42a210818819c00acb82ba70aea02ba90aea81881dab0aeb02afa07d91a842b72060941d6f072a50d01d79060a86c029f0060c01832060c418347ec002b350a5e82ba60ae9c2ba80aea41abb1e507d0ef2e40a6802b370aeac2af9067c02b6a0ad9829b50a6dc196b0bb0aa941c73077bc3901ce50a6f02b3f0acf82b3d073a01ce70a6fd8f82b730a70aed84f01b2e3ec3f70aeb82a02baf002b340acb02ba50ae982ba70aea02a3e0ee2e3069082baa0aeb02af80a4f02b650a6d01da90a5818076841dee07ab82aa4069a428a60aed01dad0aed51810fc296e0a5f01de0076b8297a07aac1daf002b330acac2ba40ae982ba70ed2e20680a8f42ba90abdc2b640a6cc293b0a4fc1da05c1ded52b061f02aa3241cb51420aed0be81eaa0a4b84076fc1de750590296d220610f83654d000acc91076b400ae88296b0a69029a80a5e82a700a6a400acc02ba10ae8c2ba42bf0650abd029e00a5b4293c072b81e2b076ac1ea7002b2f0ac9c2ba00ae842ba20ae8caf819018780a9fc2b690ae942ba70abcc2ba60769029270a5901bf47bf0a4edfc418ab0a3942ba90aea02b6b7fe0adb5c77d0d2530076a029e60728829e507286e1318ec107a941e29002b2d0adf82b7f0ae802ba12bc06277c0ae8c2af1060882b6213e0a4e4182307d94296a06091dfc1e28b8ca73a041ea3071f800acac29700aafc2b230adf02b7d0adf82b7f0ab8029710a7c81d7a074d02a6a0ad954d0187407ba82a7b2ba060075e029760abbc1cae0a5cc29bb070f819bc0acf028220a4bd0d84f0192246f72b075b4297d0a5a870ae9c7e029a24bc0a6944cb25f992c1d97e64b05cf430a4f8293a072c51cc1834060cb71f992c12c18fa063dc18f8002b780ade82b7b0a5c0297f0adf54a02ba8753961b0400ac94296a0abf42b760addc2b780ade5a00edc97042a7452f0a5bc2b7a0adf02b7b0a3f01be90a5cc2b3f0adf818a0076e81c720adf418294c2b600a6e9e91d0e586c119490182c0a6e81dbf0ae910c54a41cab0a4cc00ac882afa0adcc2b740add42b760a9c829a20a68c1d770a69420acf02b780ab981db60adf0292e0a3f42b7b0ae8c2b3e7b27f1071d028b7071d41cb4075ed0802ae015eddfddfe5fe000ac842af90adc82b730add02b750acd81f39061a81f720a2dc2ae500ba75405f88292c0a4d4215dd81c7e075e829b00a5a04c418f742b0a5a47b461c00abfc2af70adc82b73074d41d740a9bcba82ae3075e0292bedc9619041eab7700a0b1bb000abf42b6e0adbc2b700adc53d01d30068b04dc2b320a5f41d720acbc1f350ab842923078cc28b9
  | 35 => 0x42a2b57c065c829e50a7c829e9181e317af0a7bc1921edc976904193a0a6a76ffb1681ed95439041c7c00dc95604187a369368002b760af9c2be80afa42bea3250ab3030a7c82b780afb029fa0a5b818a7078fc2bf70097537041e3f0a7fdeb029a3570071e4cdc00add029b90af942be60af9c2be85310053215041df63220a82460a6f82b750afa42beb079942b370065311041e680a7c8296a062ec2ae20a78418220afc8297e0a69c19340a7f42ba40a5e9e076fc1cf47c2841db406a9d5d02a39077851f029e40aac41d655730a8f029b15750a7b9fc9df82a2c576b8c742a0420acf82baf0a8a81cf9071d53e01874002b700af842be20af8c2be4194841935062e55ec2be60acd02be71fe0afa42ba20a5e02bea073cadd7192c14b9076f829a0073dc00adb82bbf0af802be10af881e281280a3102b700af902be60af9430a5d02bee0a5d429f90a1d029a30a7e09e018290ade018b40af9c1cfe06f902a150e010a78000adb02bbd0adf82974069ec2b7d002bbc0aef42bbe0aefc1cac0a38041252fa0a00af842be30af897077fc2be56b60fb0a7ac1c210769980a5982be40ae9c1db80708d1d42bec060e930aca5fec1da40a4801e8207a8429271c1ea20a6a0807acd5002b6a0ad882bbb0aef02bbd0aef949c2aba2f900a7533042bbf0af842b2d56a0afa82975060f9fe42873060fc186006185ff818704670a7f9a0a88c18f10a8cc00ada029ad07d982b600aee42bba0aeec2bbc525072a41b3f1222f707d5150c2bbe0acb03e029e87e20a5801da30b332f07ac02974076d429b4472079ff2a1d924106bf0cc418233c1da95680638ce0afa02962078f82a7706807af81df3079881fa207cf029b50a8c429b8064d429e30a6ec1a7c06c81dec1b220aa9829ba7f076a0a6f890a785e16e002b660a6ac1f640aedc2bb80aee42bba5230729c1b3d1202f507b4930aef02b2a077843d829e6076edf801da10b1076cd1c0182238d0af9c2961078f42a76067073e41c39070d4c0aa9470a5b01e7c0a488372e0e010a5fc29b80a68802ea0c810a6b829f50a6c829f60a8b829b806bfc18fb7670a6ec6f6431090429bd432a90b052a45a53b81d78dcaf64b041da41691bb0a6f41f3c77e07ce8286f371002b600ace02bb10aec82bb30aed13f418a95370a1d02ab056b0a9fc2bbc07d2ef53807aa02b242fd073a81d7b0add428f6062f029ac46a076895841ef40aeb818330ded81dba072f82964070d829b20a6b82a2a064b829b406be42a3206bedfa41ce27630a6df990c42410a6e53ad29800acf82bb10aec93ec180ca41fb60ac882d4842010a5a54a1cc6810a4bc00acec2b330aeb02bae0aebd3e02ba0076c01f21065e04f029ac0a6a429a50a5d429a30a5841db50aaac1db40a2b400aeb02bae0a5bc29bb7fc0aee828f0
  | 36 => 0x4296c068b9c981d2e074b50901d2b07f002c270b0a02c290b0a910abf830a9c82b220ade42c2c0ade81f7c0afbc2af60abec2c370acd14a81f36fec43090400aed02b680aeb02c250b0982c270b0a028a85713c1a74071f1bf41f2f0ac802be60a6f02b220b0a82b7806990cd81fb5077ccdc6a1f71ac10a5943b2a62010769c1f7a076a02a320a8d01d2b078a42a390a9e419ba068a060ae942b60082b680afb41f68068b90a41a61068fc2a7c07dd468419fe1400aec42c220b08c2c240b09428a556e302b3907ca42afd0af8c2c270add42bf8078a0297e076942b2a076981a600688436990a011f7079e42bfe0acfc1a6f081aec0aa9c1a270ab980281da1075f02ae1da6ec3b04007eac2ba50aff82bff0b0855a880a9cc2af96b60a78d9901d2e6ee074e81e3f07eb8297a0aef819fb067d0296c071bc1da50a7ec19fe0a4cc00aeb02b600ae902bfd0aff82bff0b0815a47073b42ab6096d41f6b07c982afc5b70aeb82c220adc01ea1068981f240abe02b630af802c210788c1d3d069a81a29002bab0aff02bfd0aff82bff0a1fd5a060af802ab50aef818f407c956d82c210adbc29e1cb73219042a350ad8429b623e0a6fc187a0a78c18a90a7901d67076b41f3700dba42041cb906490197a063a42064882be2075902bee0a7f41cb70a7f81b2b0a7fc00aea02bf90afe82bfb063c41f220abe02a222360a3fc29e00ab9f2e1d06410669819a9002ba60afdc2bf90afe8cd42ed3082b690ada82a260c29b2077d01df3078c829bc0a78029bf002bf60afe02bf9078fd813f0ba6c2bfb0a6ada0a6fc29ac0a6f800ae902bf50afd82bf7063b41efe0abd02e44082bb90aedc8c828fb0ab8c1ab9002ba30a7a02b7b0afd02bf50afd82bf75600aed429ab5ac063b01efd0abcccc82e194031290a7b82ba50afe42b670aed01c01d250a5ec1dbe0b09029fd0a7c829af4ad077c829e95a50a8b429fe5a40a7ad69829ed7af0a7c419710a9d420a7fc29b15a7074ac1ca777d0629800ae8829e70afcc2bf4064f429ed0790a7c54cc1ee80ab8429f306adc00ae8429e60afc82bf40afd54f95e0cc02d97384142b6506b982afa0a9ac18ec064a419380a8c420aecc29a90a9a01d23002ba00afc42bf30afd02aaa0aed42b640a6d818ec0a6b029b9072bc29ba0aac429bcbac985a0429bd002b7e0a78c2bef0afc42bf2ec9876904cb02c8a0c18e607bdd5d02aed0afcc2b610aec82aa70a6902b340aec02bb606b8829a9061b429b60a7c42be20a6dc18ea07ca829b80a7c829ba0a7cc29bc0a6f829bf57e063c429e0066b2eb261281002b7b0a7802b730afb02bed0afb82bef5380aeb429a332a0b0448063901ef50abac2bb40781210a7982b7d0afc42b3f073f41c310a5cc1db60af801a029ea0aff029a70a7842a62077a92942a250a78c297f
  | 37 => 0x10a2f169418d7c41fa707d8828fc0ace17cdd082c3e0b1802bac0b0fcc0afe829f00adf42aaf076f02c230b09829300a9e01dbd062dc2a7e065c018e70a5f42ab20a9c82bbb074d82c692ea5630a9d42a7f076f9d842aa1066bc1ea4066cc18f7063d4193c063d819f7064f41963002be70a8b02bbf0b0e02c3a0b0ec1897c01fa607d8428fb0acdd7c9c0a8c82be90b0f42bab2c29ef0a8d82c220875408042b7c0a6f81e21075a01e7c079e86084061d029f60b19c1ef607b88197f077b400af942bbd0b0d82c370b0e02c390a2e56882b6d0afd17b81fa407cfc28f90acd57c1a0b0ec2c3d0a9a42ba9242a6a0a7c429bd0b08c2a6f7f70b1981874061d4656043c0a9f8a57d0a9ec196d0a9f02aaf0818af0a9fc1e7e5b4002be40a8a42c350b0dc2c387e60a48418640adb02a2f0af982ba70b0e82ba80b0ec2bff0628418a307ae42a33074c82932079e01f69074d8297d061ac00af8c2a280aeec2c340b0d42c360b0dc28b75a0797b01fa207cf428f70accd7b980afc82a2e0ae9c2c3a1c19ac072a0197f0a7bfb19502410a6e82c20066a830a8b9fd10e5fcc7061881fb7062b02aac5ae074c02a7c53d0a9ec00af842bb90b0c82c330b0d02c35702929074817a81f3b0a3d42b315ec582c370b0e42ba51429ed078e029bc066a82c62062d828eb0a9b818b7063a418b8062e400af802b740aee02c310b0c82c330b0d1b0ada02bef0add57a41f7f07ce828f40acc17ad507dd82c361029b87f2064f02066a030b184183d53a079e56b800aefc2c326819a80afb81f76061e01879061f028fc002bbe0a88c2b720aed82c2f0b0c02c310b0c99062bc1e610a3a179c2b2e061bc2b730a8e01f740b0d82ba20b0941da4069a1080187007dd82afe061b82a6b0a7a82bfc062d4186c5390a9dc18b6063981f7507ddc28fb061ec187d061c828ee061cc1871002bbd0adc42c2e0b0bc2c300b0c428b157a602a7907cd42b290afbc29e5067c82c330a9842ba10b0d02afd07ef82bee202a620a7a42c3e0a5bc2afc0afdc2c39067d02bf80adcc1db2183078d02b650afb14dc28b9301f2f07ad81f360affc28fa0aa9d0c41fb200db842050cc1f7307dc81f7507dd000aeec2b6f0b0b02c2d0b0b82c2f0a2bd5e160adc02aa20ac9c1daf0b0c42c320a48c1fbc076c02b710afd8296d081eaf0678c1a320a2c82bfd0aa942a2d078b81da907dcc1da807dc4e4321aa002b6e0b0ac2c2c0b0b42c2e5775402a58c410adb81a2c0a9d41f2f0ac942b7c0b0bc2c300abe41a250afd02c3a0aa8c2bfb077801dab071b01daf07e91be82bac0a5b9ca01d302aa426074b428400adb02c290b0a82c2b0b0b137b80a9d01f3007cb82b242290b0b82b7c0b0bc2af8076fc1daa0afcc2c39375076ba9950864119be01f290aea82a37078b82a3e
  | 38 => 0x56e02c790aad800affc2a640b1c02c710b1c82c7307a063c018b10acf82c39483f42a6a0b1d42be30b1d82a340b0ec2a6e0a8ac19e10b1e019e40a5882a78063d82c79102c7b07e8c193c0a8c01efb002bfe0afd82c6f0b1c02c710b1c81e429320b1d82be20779018be0aaac2a2a062c818b7062c418b0062cc18f5002bfd0aec42bf50b1b82c6f0b1c02c710780ae9418ae626065981fbc07ddc29310adb58a01c82be00b1cc2be10b1d01de30610b1f82a290a7d41fa50b0c82aa70a9a4d0b1d82a7720b060b818af063d2e3250e8108296a0a4b0296b062f109d0a42a754230bc002bfb0a9802c6c0b1b42c6e0b1bc28ef5b80760b0a81faf0075431042a650aef860b1a019e00a9a434a30a9d42b390a9cc19bf064dc1e771029360a9d81f7e0a9a01fb107bd81fa985db72a0400afe02a3d0b1a42c6a0b1ac2c6c0a3b16d41cc1ca60b09c2a630aef0256a0a99c2a240a5bc2a690a7e02a660a0cc1e7f07e9c1faf07eb81d60066c5fa02934002bf70a8f02c680b1a82c6b0720a8942a620afe42bbb07c9c1ef30a9981d3f07cf419b0002bf60a8ec2baa0afb82c670b1a42c6a0a3a81c419bf07df82c2b0b0942a610b1b02bba062bc2a650b1dc2a22062d82a710a49979422240a0b8307e941e7d0a8c03994855a148800b1982c670b1a01f7610296c0b0bd59c00afd02a390b1942c6606f07eac1faa0a8fc1d3c0a98c19ad0a4c05079c429f4067d0296b002bf30a8e02ba70afac2c640b1942c660b19c28e706e060ec2c220a4d8196a0a8f82c690aedc2b320b0b419bc062b02c6d0a98829ff066e0361d0e01062c82a6d0a4881e6f5e10a4b83881f76079e41fa907e8400afc42a360ae942be90b1882c630b1902c650a3941b17e8193a07ec01f6b0a4942b615fc066102b790b0802ba60a8f02bb50b1a1dfd50b0a9fc41ab10a98029fd0608c1f790b0996e42c2b0a48029760b0b45060c8b066e818aa2be062c42a320a9a02921071ed7801e781ff0a8cc1fa00a0a429f107dc81fa8ca973190725d0c6410a4b000afb82ba20af982c3f0b1802c610b18828e206907ff17dc193707eb41f680a4882b3e5f90630aec82c65481f6a0b08029f60a7e829e607dd82c330689418205b60b0a01de30a3f429730b0a8029951410b0ac60aaac18ec061ec1d6f06e80507fdc2bfc0c2a61060b818a6062b428fd5bc1fb0ab907f82a2b0a8a81fef0a8b01fe700874220400afac2a300adfc2be30b0f02c3d0b0f82c3f0a2fd6a019819310ad902ab507fd42b735f407ea81f650a3fc2b3b5f60600a6e02a360afb42c610a9bc2baf076c41936065cd680f7fd4f3063f029f70a8a42a280a7b82b210a89d07ff0a894ed918819a70ada81871d8ec95a042b660a3e81fa0077c55ac19a956d002c3d0640aeb41e60066c8182a7f27e8002be80adf02be00b0e42c3a0b0ec2c3c
  | 39 => 0x157143d060801823060981caf5e1063bc32a5d2010a5f54d800b1802aa50b0e02cb10b2c82cb30b2d029345fd0bb0a6a01f601c1db0079a8282e0aee42b2a4b4077ec1ce8066ac19e8066e426fd2286bc57c7ec0a99c2c346f20afdc2ba20adac2a796e50a8b429f222137c1fb0b1d81cb00b1b4ba07f01dfd6f31fd1fe068cc7fc88000b0fc2c370b2c02cb10b2c82cb30a4cd7f02e970a9942c690a7edfb44f02a7c0b1842c230aac959c9dc1caf07db850a9bc193e077f01e34077f6936dce81a8d965a042d01e6c381df9069a2dcb246c1077cc00b2b42caf0affc1ded077bcec17cc00b0e82cab0b2b02cad0b2b920a6898882c740aff9a9829bf0b1d802a590013043c3077ac1d7a06fb02a3f7e73300aab0eb82ab0081ca9067c02a3406fd01eed0aab400b0e02cab0b2b02c3a0aff01f67077b19e42a680a5bc2aac0aab400b0bc2ca80b2adca9cac297f0aae498da881cb3002c360b0b82ca70b2a42079817fc2c387e207ba15c89882b610728cec8ecc2a22002c350b2982ca70b2a02ca90a4a42c0d0a8ec2c3f00dcba605f881f34078f42c360afe02aa7064cc2aa0078a41e370feda7804eb0036e9c81076841be70a8dc29ed079842be9061d01ca20aa986fc1f610a993fb2486414f1068f01971547320a04cfedcf24ac1002c2e0b1fc2ca10a4897ac2a46067dc297607e981cbc063f42c30067d83dc2a26079a4507c8c018840013aa0c1da9088e42c370a7a4192c0a9a81e220a9a01e21065e800b1f42c7e0b2817a44065c82ba50abd81de70a9b019b40a0842a7e0669429e80abcc7b42a620a99400b0ac2c7c0b1f82c7f0b2842bef0a8dc1dad074e82a330affc00b0881bbd6780a6fc189bf800b0a42c210b1e82c7b0b1f02c7d0a463207fa01fa30a4f42b7963407e7091420afb42a3106d060a41dab07a801a41cfc202a21067c9cc8186a002c280b1e42c7a0b1ec2c7c0a3065c42b7807d2040afb02aa20a8c02970076a81e7f0a8d15bc19f1072d8296b74a961a042b660b184ca1d06810a9fc18fd0658cb002c250aee42bfd0b1d82c770b1e02c790a3e42802bba62e07f901f7f0a4e42b7563007a602c7b0b1f42c6c0a5b42c370a8b41a418250aa9c2c36077e42c3a0aab01dfa064902aaf0c2ca607e801ab40b2941a25071f32e9906410688c1dfa0b0fcc982bf72b91384e63290aaecc9c3b000b1d02c750b1d82c775eb0b0f42c7f5830b1e42c7a0b1f42c3e0608d9bc2c7c06d0a94328042c3e6c00b0842a660aed42c720b1cc2c740b1d428f507c0a0ac2ba90b0c018b214196a0a4d42b710a9b02c770b1e42be50b1e0ee840a8d82a700ad842ca1062c02a2d0728c29310678c2b7c060cd5cc18e05320a4f83067a97c02ab84e3c973219041efc07edc2a314770b1f01942c7a
  | 40 => 0x41c2a23453c078cc1d2c23500743220430b2b82a21852b91b04e981c27070841c24002ced6360ab9c1bfd0b0f48b48c08b800b1e02ce90b3a82ceb0b3b01ce80a8f820b1e82c3b0b0f01fa707a9c2aec0aaa94e01aa3481a5b0ef002c770b3a42cea0b3ad8d03c819bd0afc01e320af8c1ce70a8f42c790b0ec19f0079801fa607a99a078d41e330ee701a01e2e06a8800b1d82abb0b1b82ce70b3a02ce90b3a8296a6330f1733541f761d6942c780a1902c38078f030b1e82c7b0b29829be0b2bdbc9dc02ba10aaa01ce3568060e82af8074a82bb8073f82aab6e17340a8a022310afbc2b604ea078c42a6323e067bcec82c6a7282fe6fb232078cdca48cc8d01a69235236002c750b1b42ce60b3a02ce90f02a17320b0dcfc7fb2e4e410b1e02b7f3f10a98000b1cc2c6b0b3902ce60b39d8c03b830b0d41e3906aa01821060dff72e4e41442b7d702a3f0afac00b1c42c690b38c2ce40b3958b83b01a42bf6067082c35076c82cb60b2e41ce10abc42af3078941e236bc3e63680b285d9429a00a7f42a2d073ed70aba019f9682b3b002c700aad42c240b1a02ce10b3882ce30b390296462d0eb068079e98e080aaec3ae596010b0cc29f406cd41e382aa0a9ec1d380ecb7580429fa0a8a9ff02ae15760aee82ae50aaac2ae40aaa419f60ac9029a4066ec2b3806a941e63065b418fc062bc1ee506aa81a390b1f450649c40a9c42a7d0a6a819f40a5f11aa1dae86c10a5f54c4192d632a10b04297f002c6b0b2f82cbf0e60b1b42c2f065ac1f7b338068c89f15d400b1a82aaf0b2ec2cbc0b2f42cbe060b82a7a0aad42c6c0b0b81a7f07de82ab907d9819e607c801a23002c690b1842cba0b2ec2cbc0b2f4293d6260e4061076e42ca307da420b1ac2ce107cec2c2d078bc2ca52620abd02cea53b0a9e82a757680b1ec2ba90abd81efb07de01f3f0b1e81aa0065c44942a25072e41eaa078f84982aa60a0f819680abfc2b337c18f70ac80192b2e30758c4c8192a07d8c2c220a6c44cc00b1a02aad0b1802cb90b2e82cbb0b2f0293c0e3060079c830b1a82ce00b0b02a7d0aea02be50a9e81924065a16902aff0b1c82a240648c2afe0a43208042f82caf072dca0ab9cd078901966002c660aaac2bfa0b0f82cb70b2e02cb90b2e988c385e1c5079bd8b82ab10b1a02aea0b0a82c750afec2a6c0a889fd029eb0aad419770aae42cae0aaf42aa30aaf019ee0abf0297c0acc0407cf81fb7060ec29b40a5d01efe0a9d41fa8062a8192a4280d5e81db107bf01f220638f73aa5e815a3062a8197b5e8002c640aaa42cb50b2ddc0afb02c730a88029ab0aabd7f02a674270a68018f1002f81a2c7f10629000b1882aa70afd82c3a0b2cc2cb50b2d82f5bfc2c710afddff02aad0b1902c24078a02c67
  | 41 => 0x42aed0aba41a7a065e81fa40a9b81fb607fec1fb256e07dc000b2dc2afc0b2bc2d280b4a42d2b6741320af06bcc1cef0ad0670acbe990c82410c80ac842c7a079f01d7d071a42c680acbc1a7b065c829fe7aa079a01f2d0ac946ec2b300aac42abc074801e26067cc2b3107eb42af02be0ac802b241ccc029f90acc828b106a9297250e81063c828ae071b829e34e5175002cb40abe42d250b4982d270b4a19c44bc2b02c3c0b38c1af0073b175bc1819700abfc2cb60b1e02c660acb59941a790b4c42b2e0ac8c2cb90acbc2a600abb81d3e0abf82b22101fe407fd81ebb0829f007fdd9bd9c01fae0a7dc1f6c0a7e188000b19c2d274b807cc160a3cc3aa596010a7892f000b2c428af0b1942d220b4902d250a9079802ae20aafc29360a7982ce00aaec2e01882c75076cc2ab7079ac29e30bc0acb02aeb0acb429ed07cb92d829ff0a78428f146e4bb470002cb00abd42c640b2a02d210b48c2d2406bb02dc2afb0b2c82c740abfc1fbf0acac2abe0a7941e6a0a7888d9dd81f270a7802ec1f2d0acb029ec002caf0b29c2d200b4842d220b48c29a312a0a7073fc2bfb0b3dc1faf4820b2c42c720b1cc2d26078fc1fbe0acbc1f6106d802d280a8ec2ae007ff02abd6f51630ab942ab60730b3801ea4067c41e6319090e997dc2b290ab9029e40abe01e69382c61002cae0abcc2cff0b4802d210b4884a42980258c941073f42bf90b3d41fad402af90afe82af80b2bc2c700b1c51078f41fbc079d82b2d0affc2afc0a9c81b3e07d0a8e42abe07fe82c720b08dbcc18f80ac8018e60b0fc29e2281ba556d06ae0025040c107641080430b28419aa0b1fc1e3ffdba91904e84ffc2abf5f20abcc00b3ec2cfd0a5f41e7e07ab0506d3b3b853219042a14c201074e14dd08281002cf9067942aee0b1a430b0981c25002ca40b3d42cf60b3dc2cf80a5e03fc1f02ab63e00afc42cec7ab073d02ca60b19c2c680afd82b24070a81e3407ecc2c3d073a82a300aad4fe42ab90c2aed067902c250a3817b01ceb078e0fa419a3a5db63a041ea6002ca20b3cc2cf40b3d42cf663f0fd07a0a7a450abb818e406ab42bef2f47a90afb82ca40b1942c660ac8819e822f0afd0df81fb1079ac2bf30a99c1b332700b19c2aa807fbc2ab0078e5ba02be4b74c91b043066801e35fdba909052ad7a02aea0abb82af11f4072d41aa20a7c02a22002c7f0b1dc2cf10b3c82cf30a5cd8f03e81e7407a881b650a8c41bf20b1902c63063077bc2ab8073942c200a2ec1ce63e40b0bc1bf00abc01c23002c7e0a1f02cef0b3c02cf10b3c829720f907606ce01f7e3cc242ca00b1842c620aa902ca8060b02ca406cbc197d0aba82c23066802bf406cc01e3b079cc1ea10b38c28e96e5062073b82bea7a50096213042c340b2c41c2307eb01eef079981ce30ad949ac7182a38854b63b042abd06ff81aa7
  | 42 => 0x5fac2cb907af5d88187f6337f17630aca51d0dccbe4c8400b3d82b3b0b59c2d680b5a42d6a0a7a85c43b8297406807fd81e430ad842cf80b2e42d6e0b2e82d6d5ae068f01eeb0ad942cfb06e9c2b220b5bc2aa206cb42b300b4a02b2c0ae846a82b2f0acac19610ada42d760aca0192f78bcc2ca80a7f16d82b2e06ec8742190400b3d02b390b3b02d650b5982d670b5a05bc3b019f30a5c81981ff40770ad802b3f0b3d82cb80b5ac3a818b00ad8c2cf907e982d6d078d42aa00b5b890acb82b3d1c2c33182b6706ae42d7108543080420ac901ab5066d41fbf07fc4283607fb56a41fab002cf20acdc2ca60b58c2d640b5942d660ea0ac9c2a3a0abf019ad06adc2b3d0b3d02cb60a60678c19f20b5bc2b615b627f2e00b0d020a89c2b6d62d0a8881f6f0a1ac2a2e5f7002cf10acd82ca50b5882d630b5942b260740a8e50dd882810acec2d67064a56d42d690a8b54853b02a20002cef0b5842d630adbc3942aa50b2cc1ea1066c4f982b24002cee0b4fc2d600b5842d62169082cf00b5982cb20adb82d6e07a801f653e5078f82b23074a82aff07ff400b3b42ca10b4f82d3f0b5802d610a8d81c02cef0b5942cb1068cc2d6d0a3d029f35fa3f70a4b42afe5e60a0bc00b3b02b310b3902d3d0b4fc2d606a91670e407c541fec25e0acdc2cee0b2bc2cb00b0ac28670a8f81d7a0a1d02d21064d02b3b07df9407d8c2a300abc82d6d0b3ec02a590410ac943d42b350ace440b2c029ab07fc82c3d0a5f82afa752941b058ca902c10a7dc2a250ad9c28a40a8dc2a38062e829fc0aba428e22c28e4002ce80b1f02ce00b4e42d3a0b4ec2d3c163068b828f60ace42c270b3a82cac0a3bc1ae8061f98ea592906c10aa981ff70a48429f70a3e82ba00a3fc30a3f428feb74ca1b042a6806ba000a3e8297b142a670689800b3902cbc0b4d42d360b4dc2d386a113f0bc07cd81ead0ba5adf258e8107f8c1abc302ce50b29c1f3406afc2c2207dd4b0aba42d640abf42b2d0acc490fdb738042a640a7dc2af00abc429f0062dc28bb0a2f44182b330688c1e764ed0c1ae4062079e568c2b240763b95a666592842c10b3c000b4d018762340b2902b60079cc00b2fc2b240b4c02d320b4cc2ca40a5fc1dae0b2882ca30b0c42972076c840b3b82b21961a40b0400b2f42b220b4b82d300b4c41c743370b2802ca1067f82aff0b28a1da506c10b0b800b2ec2b200b4b02d2d0b4b82d2f13607cb42bfa0ac982cbd0b1fc1f2c0aca81fe207ff41fea065fc1cf7061b82a320acb01eef0a0841fb2a7c963a041fff0aad41fb407ff41f725f2002cb90abf82d2a0b4ac2d2c0b4b44d02cbb0b4c42c7d0adc02d39065d55d02aee0aba81fe907fa01aa0073d41aa407ca81f2b002cb80abf42d290b4a82d2b0b4b04cc2b81a01fb8082b230b1f02d2f0b1a82b300c1a7d0ac9c2d31065d02d32
  | 43 => 0x41c270b1f840b4d17b97bc35f05f25f1062801ea707fd400b4ac2d7c0b5f42d7e0b5fd02050b6802a730a9c82cee0b6841ea50b68c2cef0b6881a710b691a95ba42d600b6942dac0b69c2da65f90b6ac2a3006384293267d0a8c41db00c1c260a9e42c7d5ed23c0a8cc2d335ee73b962a057b97c17bc187e07a941ff3002d7a0b5f4e42e0b3b02da10b3b5d52e46c10aefd7a07c57a400b2ec2d780b5e42d7a0b5edb903fcc102d7c0a9bc2a6e0b5f42d7f0b3ac2ae30a7f1a85afc2cac0b6a02bbd06abc2a360a8b019b70aef82bf10b688aa1a882d630b5942be00b4c02a2f082a640af85bd819e00a1d83002cba0b3f82d770b5e02d790b5e86843f8b0c29fb6a00b5f02d7e0aea81eec0aeac7882ae20adc82da74fb6be0aecc19b50a5982bbc067942bbd0a8d82875fca61090419b84e34e5002cb80b3f02d750b5dc2d7817f2420b3982d7a07ba82a6c3018e5062f82bae063882da55ba002cfb0b5d02d750b5d82d776e02020b3942d79069a42c7c0afb55dddfc2c7b2eb0b2e800b4882cfa0b5cc2d740b5d42d766bf1c2ba20ae8c2ba41050b3902d787f676d0a4c01ca837e062b818aa63e063891b1fb11fc29754380b0b42ce70b2ec2c650065303058a56d02a7846e075ac21d4c2017a4191b9e9c2b6a07cc42b6e075a4be8283e0a0fc00b3fc2cf70b5c02d720b5cc29f36bc10cadef1fc82b7f0ae8420b4842ce10b3882d7547b7f30e976a072941eaf062ac18a763b06ec0be51f02c2a0ae9c2ce47650aef02d33075b429f633b0b0ac2d38766061882d6d0add9f801ef40a2b9fdddd81ea07750b3c91e42cad47a002cfe0b3d82d6f0b5c42d721790c2b7e0ae8020b4802ce00b5d01ee47f276932a07ec018aa062998e9fe11ec2ba60b38cce82d370b5e01db20b5e800b3d42d6e0b5bc2d700b5c45e020adf42ba00b2fc2d7307b8dfc42d7606295fdc2d77769322327002cfc0b3d02d6d0b5b82d6f0b5c1ae41fc506cc42cbe0b58c1a620abd018aa0a9d81d69062a018a41030b09c2b7c0aba02a7d7f07680ada8c982b660800b3ec2b600b3cc2d6c0b5b42d6e0b5bc29ef4a4072851ac1a610adec2b7d0b2f42d713777ef7660628d8dd1942c3e075b42a77468075851a50c9dc01f2c3b97a00a2a9eb4183e0b4b4287c7b446d071a400b3c82d6b0b5b85d5edc20b2f01ee00ade82b7c6367f40b4a9d941f20477376002cad0b3c42d6a0b5b45d02a610b2ec1ebf062cc18ba062dc283a002cac0b3c02d690b5b05cc3c01ec30b2e81ebe0ab0b4897a818b9627082a600b2b418b24f3062d93d58c18c400b3dc2cef0b5a02d690b5a82d6b1720addc2b79068f57fc2b63
  | 44 => 0x106cc02afe07cfc2d3c07ba800b6e42dba0b6ec2dbc06d06579a082dbe0b7802de9068d82ca80a9b41ab30b6c0197a0a9c01a3a0b5c418b30b6982da4002d670b3ec2d3f0b6e02dba0b6ec2a3b7241e206c0640afc453020b4a82dbd07b8428390b5a82d2b0b6f82dae0b5b41feb0b0902830062c82da20a0d0283d07b8840a4ec29a462c0aad42a775429a70a5f42a650a0c8a0b5b82d705bc5b35be2c2da90728c2c315e95bf5ea002db70b6e42dba7231e113e06b0635e20a8d42bf02dc0b6f02d690b4a82dbd0ac882d6c062c42da10a4ec30b0c02ab40b6a06c02a620a9b82d6d0b5bd6c9af8a07af7fb2842416bc0a5a800b6d42db872113c0610a2d828bd0b6ec2b200b69829390b0b800b58c2ba80b3dc2db40b6d5c801a018e00afb420a8e42a730a2cc28bc0a7b42af5002d620b4e82db30b6d02db50b6d82a366ff1bd0677d4a418bf0afb07602d250b6e02d650b4982db90b5a01ffa0b6a82a380b3e1eac5f401d5098106c942dac546320a0418b9301ffc0a7842a3e07ff829610b5a56c82af2062e81fea5e3063956d64ca842c15b60a5d6d8b286c1b63ca1b056d42b2c0b09c00b4f02cf00b6b42dae0b6bc2db00610b6e02be6082aa4382cff0b4802a321cc0b3c4a9c2b7d0b48495bd062b418b05af0a49c29f8070e01c37002d3b0b6b02dae0b6bdbe06d818180b58802dd49410b6d8c0b3f42cfe0b686dd7292c16ad07ef420b5c81e2a0b3f81bbe0a2e400b3b02d30964a43b0428ff0a7d82a67002d360b3a82da70b6a02da90b6a9bcc4b9b4c2db2202d7e182dac0b4e41ca30b4f02cfb0c1ca40b5bc18b30a3f82a660829b70a5e82b230afdc2caf0a4f400b4d42ce90b4b42da60b6a02da96f20a6d4292557b3aa0b6ac29297e70ab9c2926002d340b3a02da50b69c2da80a8a1bc46bd9442a7c182db00b3e42cf70b6a82d370b3e02d3a0b3a42d6d0afc41da207ff428fc0a180283f0a5dc2da20aa8829745a95b30a38d6e16d3fb28c6415b40a5dc2baa0b0aa176d92815b40a6c56d42d7c002d310add82ce50b4a42da20b6902da56ee1ac12939be42a790c2cf40b69c2cf50b5e01ef7071f8293b0b3982ab90a2c41c7f0a7dc1d210a4f61e50ca810b5a42b7e0b5f829f05bd07884293b0a78c1bb50a58828a40a89c2a6010286c0a8cc1cab06fec00b4bc2b740b38c2da00b6842da20b68c6a94301a750a4f42a770b3c82da50b3cc2da60b3902da80b6a42dab5fd0a4d988840a7d42db00aee42cad5770a5b828af06ed028a36a30a9f41fe70a58d7e57e81c610a4e829e206fe82961932a41b04297a0a8942a30931a40b0400b4b02d7d0b5f82d7f0b6811257d02da80b68420b3bc2da207a982da40b3c02ca75e60a4d028200b1b02dac0a8c4193e0a8c81db1063882a34
  | 45 => 0x1181fef08ba050b5802df30b0842da00b5842ceb0b0882da36650b09c1fee0b6bc2df906af42be60b6c42d713263272f336b0a5a02cf50b2a018ee0b3d8297d0aef82cf30b3a82db30b4bc2cef0b6a82cfe063c42d734bd07e813883ec00b5f02be10b5d02ded0b7b82def0b7c07dc2841e450b6b42ced07ae82d37102df207d882cea6640b09818a52fb0b7e028660af942865082bbd0b4b91e82d29075b41e220a9882ce90a5f000a5e42dec0b7b42def7380a0501f650b7dc1df60b48c2bff0b0803a8ffb2ea4c64162606fc0296106fa82cf3078ec00b5e42dea0b7ac2dec0b7b42a6d17107e0764820b7bc2df00acd42bf96610b08c2db41b40b4c02d2f662682dab0b0bc1de90b3942daa13f062f02d340b2a97c051978c00b5e02de90b7a82deb0b7b02a6c07d0754470b4ec2dee0b7c02d3c0b7bc2bf85ba0b3cc2df90790b08d8c82cb80aa882daa0af901de80b390c942da9062ec2ce707ad82d333665ef0b6802da12ea0830b2a42d350b7d02d360b7c86cc9802df10b0bc2c2e1055e2002de80b7a42dea0b7ac1f1016d4b24270b7b42d3b0afdc18a00b2dc1f2b07ca41f2a4ec075c02db46392ea0b7c418e20b7c02db3002d2a0b79c2de80b7a42dea0730b4ac18bf0b69c2c320b7b02cb60b3882d310b4cc2ca70b4d08f82c2d638102df01b10b7bd528c82810b0ad6fe136e8e81002de57300780b3ac2cec0698430b49400b5c82de30b7902de50b7982a6672f1ed07706f2c2b6a0b69c2de80b7a82d360afc82bf40aef82df30730aff42df20affc1a220adf82da40ade9bb41ba90b68c18eb07d9c1a7d069fc80b3ac2dad0b7b870b6dd8d020788028ed070841fe906dc82bf907da05bd1d0a982d65427002d690b7882de30b7947b01d81b8a07ab02ce00abac2da207abc2d340b7a42d3507cdc2bf10afcc1fe60b5e42d2c2e30b7c42d7f075a98c7f72a464107c881fa10afdc2d2d066885b419232a30dba438041e20cba4219054e908281002dbd0b6f82de0071069141902de80b5f42de40b4c02bec0b7b02c2306dacdb48d02d270b4a82d290ad07c802de7002dbc0b6f42dbe0b6fdca079858c1c01a040afd430b7842de30afbc2d2f0b7882bf00ac9c2beb0aaa429600b79418b60afe019fb0aea02c350b791b982da70b0842da9068e82c225a40b0902d74069a42cba082a7506afc1a65069981a68069cc1fe20ac801b7a0b4f81a7546d06b801f61069e41b32069e800b6ec2dbe1e50c1b3506ccc2d2e0afa81b3107f841f600abfc18ab0b4f400b6e82dbb0b6f02dbd1e416106e06608197a0ed07fb02b730b6fc2de10b4b42de00b2dc2b250afa4cdc2ba60acbc2ce13320b78c2de20b6942bff0b69c1a380b0802d7262a0b2e18a41fab06cd0d8c1fe0
  | 46 => 0x42ab306face07ea400b8b02e2f0e006f9c2d7d063fc1e200b0c8192c002db22350728018ff52a430a041d66075894a8c428107dbee8f246c1002e2a0bb0b8842c770b5e81e77077d81d660aab54c000b6d42e260b8a02e290aaa48c06b42e82c970b4ec44ad07df82d260b5dc2e2b0b6e02d230b6ec2de0062f81ef30b79c2beb07acc2de90b6a41ca90b6ac1fb8081dfa0b3bc1cf9075901d37002db40afe42dac0b8942e260b89c2e2822f0b90b1075b01e70078e01ceb076901dec0a6d40372e5810b0dc2db60b5dc2d210b0e02db90a5d81ca20acec297f0649c1cb2002daa0b88c2e250b899dbc8b42dc2bc1adb502da50aeb42b7f0a0901f7b0b48c2d214aa0b1c02d750b8a02d7607de02c320a09c1ef33620b4ac28230b6e42d6d07998ce48181f66070a02c3a6419bc0b2902974079941e73073a42aa907088029908813f8fdc310904287906efc2dfeba4c31b042d3e52a410a041ce8002dad0b7f82e200b8842aa176a2280b20aa0b6801f760b3f02078a02e230b6c02db30b6d01dfb0b1a82c243340b7ec18f05280a4f01e3107c0b39c00b7f42dfe0b8802a41ff207dd42d7f0b2fc1e7633c0b2e400b6ac2da30b7f02dfd0b7f82dff7682261a30b00a806450d242afd07bec2ba30b8842dae0b5bc2db10b0ac2c2d06bbc032ea14107ff01ee80c2c31060f018b30b7d41f6b07ba41e7d07cf01ff00a6ac1e79079f81e29077c02c720acf090afe01eee074e818e40b3901929628181f61073f420addc2e250b48c1df5002da90b7e82dfc0b7f42a7d0b7fc2d3f0a1b818ec07f9d88188400b6a02da00b7e42dfa0b7ec2dfc0a9f1d9488c2b429418510a0b1c881c6e063c42daa0b7f82dab0b5b02def0b6b82c280b0a81c320a1f42dbc0b1941df60b0bc18b1063d4cbc2df607da41e7b07cec9523079dc1e7c078b070b3882d3a078f05063ac20a4dd7fc1ff307cf54881f3f0b7c81d38073ec1dd8802bff0b1c818f90b7a82de3002da70b5fc2df80b7e82dfb2220a4060409071b42cb20b6a82d6b0b6b42c270a9f81f6807ce40298c4c107be98991dc2de7063902ca432a910a041f3c002df50b7d82df70b7e02a4285d3419a4074c41c640dcba68042df90b59c2c230b0942cf20b4bc2c2a062b01f3507bdc1e2f07be02dfe3240b6f81efa07be400b7d829db2c40a3f82dbb0b5982c224b807cd76eba52c126066c002df10b7c82df30b7d1cf42d620b58c2df60b5901f6c0a5ac1fe64fb077b82dee002df10b7cc29182020b58c2bff0b08436f90b0981f3107af93d0297f002d7e0af8c2def0b7c02df10b7c87e428c72e9182d610b7d02d626660b0a02dfa0a1a02cea0a19c297e0b2a42a640a5a4293f0ac9829610b58c18f2070ac1c7a071e400b5f42dee0b7bc2df00b7c42a7173a1f81750a207a
  | 47 => 0x480b2f6e8b246c12400b7c42e620b98c2e640b995eb89b07a43d83b82a81e8286307ee82d620b58090b6cc2e670b6d42bad0b1c428660a1882dfa0b7e02e2c064f02da80b69c183a22c0b88c2e2207cbc1e600b6b018fa064f8de05101e360adc419fb07e901fa30c29f207d95dac2ba3081fa607d9c1ac1f68067c41f66002df00b7a02e610b9882e640ab91eb49ac3b42a41c9be01cb60b7cc2db40b99c2df607eec2e320b2e99902c620b2e42e310a0c42839577064cc283b0768199c1fa76680758c00b9802e637ac0b3f02be70b6cc2e66070ec1fa30b2e41ff50b8c400b98829c2cff0b1c02d220b1d42cfb002ded0b0c82de50b8f82e600b9842ae17aa2680f20ea0a6076076941e71074901cbd0b7802be80b7d81f3d0b98c2c710b6c42e6407ecc2c720b1b41ee607a802aef0a9dc29b4064e9d901fb80b8bc1b82b7f064e01f64782cb707eb8edc2cfe0a0b952884281064bee8b0c6c166284dba2a0400b8e83b82e65282002de80b8e42e3b0b8f1e9498c3b43941c42d270af801f2307ec42d390b4dc2e3e0b6b02df10b7bc678286c0b7f028b1078d81c720b7e94990c2810b8d42df807c942da206fbc18f036e302b7fedba649042d731e306ed82cb8325fec9409059ac8c41d3b07acae8f106c10b3d8d074ac00b78c2e340b8d82e370aadde808f86ec3a03801942a82e2e441df607ccc2dec0b6942e390b19c2de60b69c2d310b1a02de9642dee0c2db40b7d42bf90b6dc1cb736c0b6e4db41fe63b10b4942d270b7d82078a01d2e074b43e82da80b4d400b7882dba0b8cc2e350b8d88f46e839c2fc1e66072c81daf402e380b1982da607ea02c67074bcce01d30326073b02b6a0b7ec2da7002db90b8c82e330b8d42ab523c0e60be07a0b5b41ca70aed41a3a0b1942c6607ce818ea3bc079bc2cf4581c311af07ab81c290b5b829a407a84292a0a5f400b7802c250b6e02e310b8c82e330b8d02ab477d23b1b80e50bd079077e02e2563d0c2d310b6882da30b8d82c640b78c2da407e982d2e0b1942de60b1802c620b6982dbf0ada01db107ef02ceb07bfc29ab07eb029a20a6842c670a9a829a70adc82d3907a842072ec29ac064d02ca10b0b81d64072f01ce307eb41ce2074c41fe30b6d82db40b7c82df107ffc2d6d07a8800b6fc2e300b8c82e3377c23a0bc07be82e35078b428a80b7cc2e2d073ec2df107eb02df007bf42d7a0b5b02d6d0b2c4f0b5b81bee073e514800b6f82db60b8bc2e310b8c82ab277b2390e30bb0600aeac29bf0b88d2d82c7c28283007e9c2d2f0b4b42e340b6882d370adc01ce10a0bc2de5241e725028620b7c828a7078b02c7b07dc82df00054202042e2b064802dee07bec296c0b5e01be5070cc2d6b0b2bc0298c8010b5ac1bac0c2075d01e78079801cb3073d81e6f30f
  | 48 => 0x400b8902e750b9d82e770b9e09fc4a44842f42b4a242065b41eb2102de70b7a02ca40b2b82d2e0b8d41ca006dbc287b142c2c072c48ac1ce40a79c29e50b4bc19750b7bc9a800b88c2c680b9d02e760b9dc2af77e027e1281200bc0ac2480b5f02e790b79c2d710b28c2ca50b2b4297b0b4b42e340a1882e3e0b0bc287a0b0ac2e7f070e82caa0a5f83072c81ff8101e3b072cc1c790738c2be207fe49d11a81ee507fec2e710b1c42071cc2ba9064b01c74002e220b19c2e730b9d42e760abd89f449c3fc2ec2ac81c2e7e0b9e02de60b9a42ca20b2b0297a0b4b02e330a5f420b2fc28eb0b0b828790b0a830a3d81c39072c81c78073881ff707fe01fa30b7d42db02720b6c41ffe073841d3e274002e210b1982e720b9cc2e740b9d5ef89f04983f82e82a828c7181eaf0b5a42de40b9dc2ca50b7942e680b5bc2ca60b2842ca30b2ac2d6d0b8c828780b5982ca80ab9c2d7f0a88829a10b5cc2bb3074b41ea6073a5dd41eee0b1bc1e760b8a02dad1380b9bcea028ea0b4cda9c5075dc00b8802c650b9c42e730b9d1ef49ec4943f42e42a46142e390b1ac2de30b9d82ca40b7902e670b2942ca00b2881c360b2a829780b4a82e310b7942b260a1dc2c28071b82ba80a6802ca70b6b83c429bc00a9722042e6d0a3a1ca50c6816a40728c1d7407bae58f106c10b4bc00b7f02e6d0b9b82e6f0b9c1ee49dc4843e42941f820b8b82c320b6fc2e720b2802de00b5a82ca10b2982d680a5d02e300b7c0e942db3072fc19793a60b9e0fa82d3e0b5d02bae0b5802bb707fa82e2f072882c6a0768c4cc1cbe3f60b5b81cbd6bc0b5e81cbc078f82e35002dfb0b7cc2e6c0b9b42e6e0b9bc2aef7b82761f31200f80a407d0a1b41fe40b5b0b2020b6f82e710b7f82dbf0b5a41d680b885b8c2ca50a1b0be1c8c2c67079ac1a3d0b5a02e31064881c260b5d02e360790b8b01d694333a80b5b42e285a26bb07ec82e7707ebc2e2d06cf8fa41b3a0b8bc2d3d07ff8fd45f41d7f0b6b4d9068cecced000b7c82e6b0b9b02e6d0b9b82aee7b72751f20ff0f70b30a307c0710b6d41fe30b5ac2d692870b6f42e700b7f42dbe07f802e200b1e82ca407ce02e23064882d70079a82d67632931b042e2f070902d720b8d0192206ffff7250641079f1ae01faf070942d720b9d15b5dc8032e98c107eac2da4070802ce90aebc2da9081c23741c260709429a6070a01c27064a01c290b7c01c2b0b78800b99c2e680b9a42e6a7b30b6a02e6c06dbc1c2000a43200428790a2f81be57000b7d02e650b9982e670b9a02ae87b126f0f90f10ad07d07607ef440b6dc2e6a0b7dc2db80b7e82c746bc0b1f82d6a079901bff0b0d02cec6b407eac2dab0b6a88bc2dad0b89819375690b8959addb82daf07ea02ba80b49550a986c1
  | 49 => 0x1002e260b9dc2e780b9e42e7a0abe9f8ca847f84ac48c2fc2bcc2c40c2de90b9f02dea0b9f42be20b2982ca80b2c0032a58010a5f42d2f0b8d81e740b5902e3f0ba842c310a1f02c2d260070f02cac07fe89b89b09ac1961071f02aea0b4c01ff577c07fc19bc29e60aee81f7c0a7d81ff23ef0aedc1ff3
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 50 500 50 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 assumption11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 50 500 50 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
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
