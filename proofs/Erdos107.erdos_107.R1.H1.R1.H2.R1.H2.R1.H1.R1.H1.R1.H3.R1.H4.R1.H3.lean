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
   [(1385, false)],
   [(1930, true)]]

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

/- ## Clauses as bit masks -/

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

/- ## Resolution on masks -/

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

/- ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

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

/- ## The certificate stream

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
  | 0 => 0x429c7082d02c02a85dc5c450a20730a6123004c04a04c45ec4d04ac48c3e450ee1700f10c5d83d9c0f787b954a04012e12617913212913812b864b93b0500fc004b04905dc4c049c4d850f91210fb1220fe120004ac48c4b04b44b85d84c3b7ee5a8107116b0e10a00ed6548043904a04903a0407a98653190597724e81303e41f03ec2a83f43e819401260fe12717112a1720e40765318045944804bc026195c10e5005321106614c86410dc85380614b2c6c1081fc1ec59828000ff0f716a0a20fa0e8285943f00254c8c1b953219064cb2c6c1a8cb95a0593724e8174a852a043b590a0113d98642190401619543219042ec37255201951cb0b0400f20ea0f30f413d0f60f70076526043b03ec3f661950e41402841b8488188f162073ba652190438829035d94a01ed7f96b043b5d4a01142a84b02b41d00150c80107f941cb0b0444437250e01003a03803a84cc1c438cf072b943219044e1d7725281943cb1b0403250d41070931cb0b0400e20ba0e30e412d0e60e7123702f43b03ba61950a411210f3a65b93b041aae4c8424138f0054212051b9421090650f2c2c14037250a01edcfb9b0400b90b10ba0bb0bc1240bd1250be0f4681d01d42d00261d8c10e20b700976370403e58d41075973210907e4c842410770a873280418cc865932b043c81d94860107d986530905a07e0a00a2143fe196e52c1215430a07ee50c241002b418c01d951010764218050854c2c1002a02802a42a83cc2b0c85502c10e9b53210904021d94010a00af0bab87540906619502412910e4073543210906192d4ec10e7002801e028428828c3ac2903b02942ec029d948165a6c1d8842010790a80aa07d6cb0b0743729d601007654204b7c02a1d4810ea2c2b8cedcfb8b041ac1b4f0ce602e9b325410a04007807007c0730a2865943b04193ee50c64106b054310804007406c0750760770780790076546042b8e241b81f41fc1c82952a65b94b05500a86520661950641f986549041d50420173ee5042417a18a506c1001ac18c1b01b41b82d82dc1c02b01d950a010a7654804321952010a40a3a7cb96a0432e592010cb963804180f064f9632190401d94d010a30dca878043729d201076320807e54c864100ca8630402a1d0810cb95380530a2432510b041ffee544241987f54b0618a546c11890173d968289b0a3f965319041c51060f98653906196e4ec1edcf98b07ee4c86410dc86480437218a01864932b0618a4c6c1076420807ee4c4241425310a04028000007c1074874953b06590c864100987650401d0c901864953b041a42a190a0106a00000003c1000002f04000017c1000006f041a4000027c106900000cf07b73eeac1fedca6907fb729e41fedca890402e1d94100ba8700402ea1c8100fba8504329d96010ca87380432a1d2010ca87580402ea19c1fb8754906e1fd0ec1b87f53b06e1fe5ac1fba764907ee1d0a41b87f54b07ee1d4a414403ee588100f965507ee994e41fba65490403ee55c10765328041d950e01f53210907ed4c8641f543219041d084201076432807e5908641a64b53b0432990a0100000023c100000bf04329952010ca652807e5950e41f965219041d50ca01075210807d0c84241
  | 1 => 0x41f160637c6a0af0184026126b2b41ae1a51a6605b84b0aed9321cb0b05a86dc32a05aedcfb3b057008f4ac0ac4620484010c84410a6659431a040190c88100b9435043e88c0c124008e098caac990ab0025949411fb86cb94a061932c6c10f907b875942b0470f50096321058ca506c12291ee875b93b04c990428107532080402a12a206886cb43a042bc03ee4d41219650ca811a71be526431a04a908590c281fb32109042a18860186cb32a04022d225278279b432109047ec9f80250c8c1652931b061da50ec11fe076310804022722822922a27222b27322c0cb9628043c07842a889499819c7942903a07d01a82ac8907d81ac3c81b088190b2c6c1642931b049ac025908410b400b875506e1d0864100c9641041b0286595086410a8542805185dc64a069f7192810eda758041f89b01d508201854b93b065950c6410c7b41d0c4201201ac9007d87b87e07e49844f5906400ed854043b550a0154dc93a0553718e81130632cb1b05098c42810a9863cb1b0401ee1e61ef1f01f12391f21f30da74280429d0ca010a87428043b2e5a011335c03b72dc10aafedb939069f6e5a8100a76540429d50a01875b94b07ee50864112a0a70fe0ed7428043ddd3724e810a40e6007806e078478878c8ac7908b0794010c84c11ff0a917a128987b96b046f41fc5f5c0a01ac0da8648042a43721d6010a91acedaf98b041a41b1c0a865280510a11ffb875429040150c9014fe5950a4106b654cb3b042efb73e5ac1874b93b0468c3ec1e3b7ee62810ed7548043b61920175dc93a061b724e810a7532805d2a18e81a7dc65a043b69d201006886b47d47da594842411659632109041861b2e4e810e9654932b041a41d5086010a752180470068c5ec6987b87bc6a3e61d8e4106d16113e17d13f06416e0a76328045fc2a19520113a0064321047b848c7c1d6a19281005f45d45f85fc6807a06847a468851381c5f04dc4f04f5f161205ec2a190e010c5d85b05a848c19c6d078c01d0c8011e00e90f4005e85c85ec5f05f47947985fc7965321904014c84c11331341730750a76538045d81d84c44d84dc1dd90780a86538041f8518c07a244f42902f4b005d45b45d85dc5e07805e45e9f130131505d3fb721a411330600615ae1cc864112386cb95a061972c6c1865cb3b061972d2c10765108046b86bc3901c8916716c007432604313407b0b40dc95380401b6632951b0590a546c10a86328046b61b2d4e810e2006c61932cec186cb54a046aad50c8641005884e858c5905946b459859c390b0fd13d0ab16c16e0fc00765220458002e5d9411720e40720ff0e67aa32e5a81875932b045e1a0ee0630e50e807f07b12e0a012d54297b7ee5e815c3b5d960151db7252810ea07b075054210804682e1908641060062004e04c04e44e84ec68c4f01a02821f2e5a810f21360b9132161987f96b043c04903d83721d2011250dc873804372196010dc86380448e618c86410601720e8
  | 2 => 0x12b41b700a8656043b8d2ccd49a87246bcb8878cb94790318ce87a079c52e33342e6b865309049a002f22ea2f32f42f533d2391e92aa14ab4ab01e4bc44d47a8ac81e87a170076324047d8abc7ac02f02e82f133b2f41e32eb2fa3301e41e52bf2e3549cc02ef2f02f12f233a14cc0a98a9c994021951012a91702ed0c9b4aa001d909012bb2702ad1e31be00bb0b90cdc184021d91c12e62b368cbccc402ea2e22ec3361340792e500f9865048a4adc6dc02e82e02e92ea2eb3332ec2ed27f0e31b22a30772e32f22e74c2b8d2c32e4ca010bf00b943404598a9ca803729ca0126900a8722049aa1e50ca811a60cad06c4986e195064126c06d32222923c26a26527627700b84ae4b8cb90cb0cb4abc5b8af04909cde0c8652807ae7d0ec13c2d8cc8cc402be2b62e00b408ae4ab1334c9002bd2b52be2bf2e02e11222ae1ab1a00b3876932b04adcb988aee1950e4122d0054322048a87b7fae50e412f9d7eb96a047b47c4aac8ec8ae6190c24122b1fc2fd1fe17d00ad8ab8adcae0ae4c84ae8024c85411ba26c17f2b01fe385d8600754240421f10f90f10741ee2a31f61fb1ab17817b1791be17a1bd2fa1bb00accaacad4ad8a84ab83dbe6190e413d4feb93190402b02a82b12b22b32fb2b42b50093211049ac9a85bc3c8ae802590c412ad185f0b27cfeb921907e61d9241a75b92b0429d90e0122e26400aa4a84aa8bd0a908cd71a51a700aa0a80aa4aa8bccab0bd0ab46e1838a8cac8a9c9dc99c5f21dae4ec126a2432e50e01088908e08dc9cc9d0b985d49dc8805d88a499c8ec8b88e802a527d2a72a82f02f11730ec0e8dceb98a07fae50641feb94090594a506c1321940b04bc8027f2772a12ea2a32eb7caa47c61dae52c116c2e426cf943219045a2597e52c1009ec9cc9f09f49f8b989fc7885c86ad200fedc3049d478ca902f44ef73ee628113d16826a16713e1ae1691f722a1eb0ea1401d94d810065427048e0680217e1b11b42bd13d009d89b89dcb846b89c4880ad87f87c06b47e48ac027526d2762e02790065321049bc9f8ad2619486412602e51b5009c89a89d09d4af4af89dc025951411230fe270544b48b41b04ec2d02d88c04cc2e03f02a1946010f8306dc2f83b61960186dc94a0467019a1d650ec10075324056085c42f849535468c02b62b7443724ca01123
  | 3 => 0x41d001d8c881101d0ed01d433ab471010c50c90cd1ed0d11f10d42b501381240ee07a37e1e116312506f2e70f4381c846d806b07312d074c96540904fb51bc01d8c9813a83b1010b50951e10c51e50c803f2e54170497f2e50a4100a8761050d7f25952410e0a7dc96a041aceac01d88481446a0369c8601164a7b932a051e32e7d0ec10108cfed0910950991b909d1bd0a03dc01d9448112a0cba8780403fb7141feb8769050a50a8db42a1d46010bc06800eba85050bc6b84c2ea190a416d60bb006421207fb2e52410af0eda87804036a1d010da8728046f3b7f2ea8100edba6043861ee58a8187b632a042e02e83b32e7f92c1fcb940905886502c10bb12efe43219051842e32d0c8641db6e43b045b50b6996d0ec10db651807f2d94e410da6528076bb2da8100f9cefcfa0fa4fa8fad0ccfb03b6a1b712c100da86304fc428cffedc409042c83861b72d281a86b94b043d6e53102c100cb941042e81fffb7252411b7a8dc96a04dfe59710ec1962c41b04ff03ae58a01532940b07fae5524187b953a0403b73af3b83b93ba4223bb4233330ed0753b23e10b70780673f836e32d34fdc02594cc10ad2af006543604e8802d94cc10b900cb935043e0e94032d4c413353293a6fedc53904e9c2b150a4c6c13a32a2fcb9539042ac2b96864dc3b0550b0c6c1fedc3190403ab3a33ac3ad3ae3f63af3f73b02332340e1069987521904ed8da172ba3f032d24fb8ad89a0aedcf54b049ec372d5201a86b54b04032e54c100cb65104b0c025944c1181e0bc803a337b3ee3a747150c86412ae37d363b87c54b049cc9c7f2e54641701f0037f3773ea3a3432951b061ee50e81378cb9f54b04d941e01ec037c37d37e3e637f3a086dc54a07fb71464100c651304032544c1432c51b041aa1b710e812e322e06a22c00dd0db0efcde0dbcdf8dc49a09dc1e403be37733927fcb951090499003713693723733743bc375008654504e36b37a2b03212e200b864305123600cb94505200cb641072e50864100c6541061da50ac1865942b07fb7152412eb0a7652805d3253a710bf32e5042412d62ee06250c9c1908d83b618e0100d90cf0d94d9cebcda0ec0da4b80372e5a01009654304cf4db0db6e1f716c12b300b8653072e19524100dcb8604032e50c132e29c67f2e50641fcb654907f2e55241865941b054ca506c1a7dcb6a069ee54e8128369cca0100cd4cd8cdcdfcce0ce52360fedc41906ea19524100c9413054cb106c1865c41b061b714e81327651a047989ec3d21ee58e8100cacc8ccb4cbcc98cd4ad48f09f4be32e194e41cb9431907f2e50e41b94c43b04acf2e4c4241edfcb8a07fb710e412f7865dc4b043b618a0100c84be4c88db0c9442fc32b273067b865409049e8d80bb4aa85cb94309049b89c89bc02fe2f62ff36932233f27427d2f93283642fb1f29532109072e4c864133c2ee289c402fb2f32fc2fd2fe3662ff320fedcb0907fb72d241fedcb9907fb72ce41fedcb1907fb72d6412f02ff2b01a12f4
  | 4 => 0x12ac2fa33206e75a862a055f4052a52c52d57552e57652f2ad86db94a048bc8fd4cd4d459c5cc1b46ec5a06f42b8ed110a23b1b87dc6b041c4806bed8f96b0403b6e10100f964504cf8aa4fe55ac056f52857052900fecb1047fc422952f0ecb858045845b029ceb4a0653aa85b943a041a8052152252356b52456c52514352c1b31e4cba8649045843c04a849c5884e87b47f01807bc58cec87cd4fc6b91b47a05a004fe52052156956a0a300b96440488c3f2e5a011f813a0b10dcb858045946fde2ac3620ea86580402a195013a413b009643304ad8ae8b9babf2e28137f44ad1912a1ac5c7950fc43219047eb9fc4b0402a1d4010a80fea758061db712c1a7eb96a049a004f04e84f24f453c875b43b072e61da412b32b8560432c10b049b4c00b94130469cab94dc1b04ad02cce93fb6d064186db43a0404e84e04ea53353412c1e21ac1743700096535044a4e801e0ab81ec68802e5054127a40ac18ca442c12ae00c910306193706c1fedc1090404e14b952d965c41b046c01c49801d14c8a9404e152a0aa0f03380ff3780fc16b012f92d93854a53894a938c7d0790542787b964a045ec49c1c81d402590dc142633542842a0f632327e06208ab14886f88fc04bb4bd4bf12e4e507b3af7c04ba4bc4bd5254be5264bf1781244e44e6401903e5223d34d941a04b4d89964842814ff0a8532805523c26b59700cb913057b92c91b06192e46c185dc43a04c9d906810ed85280508214ae46c187dc43a054881921d6e4ac1012b92c12c53e52c92cc1b848c1bc0372cd012301e316b0eb0f74b74b900cb323040219518113d0ea874b32b06a16e52c113d2f04eefedc64904900dc63404dec0318c4c14ec0a8631807250c8641228237edcf94b07fb72464112e432c91b0404a24ecb93c31b0402ea14810bd2601a726e4f0c2c127400da862051258864c2c10852108048b616e50a81942c31b04047746f4794e24e316f2371ad00cb933045c05ee1d24cac1fedc939045c52e42bc4a42a1942012ba1530e8965c30b040324c4c187dc96a0499c44e2235011bd19d1c83888f954e187db96a04cc43b61d601011b11911bd2dd1c1b0b617f12a687f4accc948f9686dcb3a0423ee1b017b1701e5011a91891b12d51ba50c842410087627072cc8424146247187b432a061b6cca8100cb431045861b710a81087992a4cdc2d8e94343514ee804644ae1ffb70c241fedc329050870c2c1b94c32b0596508681010f10d10fd29c7dae5370ec127efc32109043b6e6201edbfc3b04043742f4394a24a322f18894728eeb10c842414a90e2edcf43b041c87bcc87102c1010cd0ad0d10d51f90dd1fd0e0018c84c106d43e12f07112c0f622a
  | 5 => 0x15ef63a5f45f6157f0a4fc017a57a97ad7b18d17b58d57b91847a87c47ccd0da8748046817c97d1398af58e57e9390987b654a047f83528247534edaf96b054c405e56305e95ea233fecb939057b97c3f2cc86411fc5f5a65b32b0436995201017918b17947a8343b87b932a050ec1bc1c005b65e16295e25e352b2e31e81e70da8738057a1952e4ec13e49872109046d8ac036a15201433a8cb65a069ed8ca81cb6f93b0406216224f3c9421090724c8424143042f016ad6d16d57fc78c6a49e09de1e5086813773743321f400542130588d5a078869405b05b35fb5b45fc5b52b60695bc26e1fa00d87650436194e013600d86528040361950100db873050cc3942983614ca01101c87a4a98a8c9bc8f4de0dc46f43618ca01a86b43b0405a70615aa5f25ab5f342f2bd1f10eb4419d910192e1f2dac168194032d91c1016915f169d7bd6a17c16a4a80372e1a010a92611ed32657e5ae2350a32b60f90ab344c510eb42152e4ac146946a0a7642804a0764318057980250c4c13232cc932dbe52c12b60dcb6580499cf8ce8cbce9d6e4ec15ee366652b91b050ca442c1fcb910904057857057b57c5e457d2361e25735a25a30da865804494b988a51acef42fff2d90e41fcb931907f2e4864123e36b37a5e62ea015cd5ad6f95dd6fcfacbd84ad5b95f42a1486015b80fa466277fcb93090558d0864c2c14e7015bd59c95715725ba5735bb5743c5c08b46e42a55e85d88888cca8831b126b06416423426816517f1672ef33636733d3ef1680eda72804dd13d0ccd780bbd7845a85ac056d5705b85715b95725f2e1d8e412093429bf2594e411af5755763cdedbfc9b0483ea6ce916c0dc05f44d4f5bc0075326040568000003f055a55a96c95ad6cd5b09f543c9b55c55c82aee1f252c1432e1d8a41b87c96b043a46886bb2e190e4100c964304ae4036a61010f62740683a83ec5a70ba139323c96521904fa01e86905cc2f59edafc9b07258842415b0c963219041a0bc8ea75b43b052a8d88780dd81a36e7f12c106beafdb8a041a0053953b5a453d53efcb8769072e1d924156366ea1906411610a413e4a4171b87c43b048c8053452c53553653757f5385a053913523a454f95807c85c9a17e12956600cba8504a26612b12417422c13a1f81631291b417532b1ea0dc96280437258e012f83b10076320053c44a51f841791241731771611380da8758044e55bcbd09b5684588abc5921ed94a81166165167014b54954bd4c15e42c84b87ac5dd4a03884d0dd138b6bb2e281
  | 6 => 0x45f12e5a885901fcf37221398dec02e4c541220370450ed3c08896e0ae08999cd4b88a51ccca92c91f190a442c14a500b9103046c218f6c6c11b1fedb10906e4f706c1238019c5ae9aed9d0ffc4c1afd39d198c812ed94f710ac87b8ac4188ccc1986e090a875380538564c5005432304066c66e6b76706b86714f13e66bc4e43fc12d2fd6761756664b817442c0c6d47f47adf1b6506f01c06ecb3218ee46c135490066e6b60ed8748047f52d9299995ae9ab91c51ad1b0066b6b36b432643f2f90f44944f00199d9a5ac99ad9b0a8caa8ee52cc587fb7242411e51b1b93c91b046be1dae4ac13be42c1b40681b30a852080549d8c68185dc63a058c7242c1632c91b0549cc428112f873b91b056ac06a80fd6ac089fc9e0313601a993812f98d5ab0063c6a563e6a663f1b927c5e01a46aa66534bf86a929a1f719681401846a03b61ce011a16a92bc1b83bc1a51b6018e5a8d3883e1a9c9e928c6d837194e012406356386a06396a163a2f334ed5a950b0f95066022a0702fa44e9d20e218443b0ba7401d4c8816a55a262e0692b84b93b8a8dcb6a042d8063263363467d63667e637083ccec99c8eb0bdc5b11bd65c2e85f06c49d48ad2dd2c98b05b99018cd9f18d59f58d900f26a16a23f947d62b4a44b64a6274106c0063062863163263467c635c965439059f90dd29cd62a36747b391d4fdc34a24a446a652c91b0489c6b406786316796324a30e0638348a59cbf24c864142e654c93b050baa3719681018a58858a98b19d18b59d58b8036a194100da8670599cedce843a0b94e9d9dd1fcff92b0ae188802e1d8c16316325b61602eb33ecb7f96b04ddd7fd2591ac372dd6010b1282bc661d52e4ec1582a1d52014243ea667475a74b92b069f6196814760188588d8919c0662a875b64b0460a875280508dd4ae46c10a416613817b47c1f5017ed7f97fd99d8801fcfa4ae4dd5898284180bd028d9b0150c8201136a75b94b051e4ffcb8c05f05fb6635fc6645fd2200ea2222217110da871804ad47dc0372e90122143a62113a06400ba8650402ea15c15b343127887b942a04b2598cfa8a26a52538d941fc369d4a010da6538040369950107d075478874b92b04ee58d0fc436950a01a54b93b058f81d179cdc41d61ed90e8106f0720700178d8d97bd1d18f4e812b8eccbc005ea5ee636
  | 7 => 0x177e1247a1177128b632109041c88dd5f46d44a14e45ec7810b419938e1770ca810740eb5a23735e901cbdcc1cc9de9ccddedcd1ad42803884b8884c4bf42b0761a043512a3c1bd04a90a20ba3ed2352692781be3244cc9c024c84c106c286ec80d5e1d52e4ac112912a01cb1c91cb9cbdcc1cc54bd7cd298fa9dcc49d4d15e17dc4a04cd5c8372dd2015310caa8c90029d91015aa53f2665771b25600c072d72e061273742b91b054b54f94f55d4077256972176e0d86438048800725727728770723401e0f8c3ccda06c06a0d9ddad2a4fa4894072472572672776f72877072900edc8704addaa41d02d84881d47d43b21d6010694b2173428009765004ad01865d4c86415ea47a0732260dcb848061f72da810a92382671ad85b932a05b14ab8284d846cc032591411e0c965429042846c8bc1af15ed7888942808a4622ba7edb6a041ddd801e89dc8987e806f96fb7646fd7656fe0b4278fedc92904a94ce81ad1c92a0988032e48c13bb287dc585b642a06d93246c1b64c93b04989ce99889d11e09949c806f573e6f85ba272d90864129ce616d90e8153d6eb342a10ca0100a87440406f073973a53816d547632a054e43b6152010ae0ac01badbb5bbdbc13ba10ee46c14645b14f2676642c91b0610ae46c172f0ed8428054ce13718e8187dc64a042993ed09d8c68101b8daedb91b95cb9cbdba14f19a41d958c7a616d8ca8162f12f0076532058b3b73e4ec1965c93b056a9495394ea4ae04a41e8eeed8f242c1321c90b049c485d8c28187dc32a04901ae9ac9af1af5c95af9c99afd1a84ad1f0aecf81b98de07801940372e0811a72643be0f60e22663fe5341ae0dadda0621b43b563f4f21651694bf4b64f35a00a76218048f806af6b86b96ba7226bb7236bca8db96a04bc96d05bd1993bcef1b876e4c86415b13735302602622f864be429db115e03ad4c801d4848127f0a8721804fc5c909e42ec06b26b36b46b56fd6b66fe6b70ba87580402a1d5010ea875804685b80ac4021d90c10bb514dd7f95c2a3b6da81a8eb96a06a1b70ec100fedb40403b6e1811f246b2343ae47fae4c2410087633048ed1b48d09b99a08e15b8294842012e96d90a81b64dc3b041d90c2016e9009430307f10c82411a11ad01a81a89a8dbadbb14943aa1920167d46142f3303a40065437051906993e471ab23222f965c32b044cf25908641edc3219049c158a1db70ec11a42614fa1a8eb9fc3b046a4067053b6764f50ae4fb9642109053cc067666e6786796e167a6e267b13742643846d334
  | 8 => 0x41867060812818e4de4186d01fcc186632756353932601fedff0186506199ffdda03aa1ce014ed16d33ab65dc4b0539807f87f97fa06189fec18637fc2ea6b70ea8728043b61ca011f916a119f61ed94e817624e8327541a04cd044e101fcdfd0183d7f6060f9fdc18320075320050d47d5cfd3ba1d7712c106184becdb4bf11d007ef7f07f17f27f3060edfd1e99dd13d4fc42a83c44e9fec7b92b46f50381b9dc90eaea194e4143125e2a4c9653190452a46230b21650c5846951882d61d770ec10790a407a01fb1fb81837265970c6c140f07801fb5d2194a816ba060b72550864101fa1fa6e5770ec1feb9539050e50aa58b0c6c101f89f8df91f94182d7e6060b9f9c1d94c201060841ac18223e312c007652405399d8d1f86b9f42343254c864106efedb9590451365f40a31761336cbfc53219050e92c509d9468172a06a06284b962a0518c501ec9ef1ef418257be2fe00b8745042f8491af5ec88438b84321904cd5ff043fe12d962c51b043aa10e0143e7807b606081ee418217bafeb951907ae7d52c14304374a772101ec9ecded1ed5ff5ed9ff9edc88c0325954100cb962072594c2417ab7b97bb086432804032e55c16a97f27bfc9643190659314ec1cb53219044bd6d00314c0c1fc5310905fc03a990a01367eb6fc5b076e7f16c1eb9fc5b043ad90a010f812006906a01e89e8de91fb5e99fb9e9c2accbfb7259641fedc95905f85cddc94bfc2a8cac8f4fec5fcba95a0f31f80a762532c91b072dbe56c1b65c91b07b73e56c14784706ea87dc53a044cc6b59b5f81a9c2d150b246c10b4a8dc54a0613714e810a901de1deddf06c612d94e810a82429ca01f84b652a042108420120077377677700954350612e54e8177c662a8b954a042a1d0e0107f437652a0407b77707b87715f413959de1ae869aa2d9528112f5a10a842080509d4c681427310a06594c424101d99d9dda1da5da9ec9dad346c1b77707726eb42426c23416516f105f089ee19486417b55e65b13a80dc654804b8c4dc076373b7647657667ae7677af7685bb46973e76d76f66142131dd58fda94ec4bb9ac8bf4bc1790688e982b83a9952010e600db9330439cca3b67f0ec1965dc3b076e7f0ec1a8ed96a043aa1d2010fea878045d7abf6da81b65dc3b0407387397a373c7a473d6bd6365e17621376345202727254ed5b15b90a51260a617a3661a56a5b65c93b07adbe4ec10eb654804073573673777f7387a07394e407b1a543a19cfdd802fcf94fc88e85a93f08898c96f53a448569c4f58c0285a889b82896b45d8d88685a8403258d41083e4dd8dd4fdc4ecedde90bac073477d
  | 9 => 0x61e550e810db94380418f15320018ac062c018b1337062d818b84e5062f836990a01063cc0062a818ab062b418f5062b818af2fb5b0165077062d95a06b1591cbc18a80740dbc550766341bb061b9406d58021d8dc157376212836d4a20018a9062a818ab063cc18ac3ec0f056632672d06298c6ef569062898c80195080121de47061d1bd018e73418a30e9061a54ca442c1063ac35a26f6062261125b91c90b0440c00629d588cb049d90ae46c10dcb648040061e418a30629018ec062950b1698f950b90b418e60bb67e74cb5bc55f40061e018a10628818a3063ac18a43e400b953505e8d3c569018bf57b42b6ef06391e7374f4b95c31b040061d4187e061fc18a0063a018a1063a418764e83e1722061ec19db9018bd00964350418761ad061e01d0c820112c063813d9ccee57246c14fb52452957652272d6ea865dc1b04ee0ed94cb042c13b456b731001877061e0187a06388187b061f16b4183b12a211e55f44c818a10628c4adb9cbac7bd4d45e54c54e002ea11c1095c9ac15802e43e52b52fc1838062d80061d4186d061d8187706380187906385bac0369d101475061bfb6bee2c13686b90da43280418a850183ea4b953a0418ad062c41833001870061c41872061cc18bb061d018bc061d4021d9141060cda955d5c12a00dcb84048061e001d9088152b16f6b45f77393fa0ee3ec0ec876c93b04fde1f254e813b516e0dcb638041837632b91b0488418a9060a8d8fe54c82410629000619c183f061a01869061a818b2061ad1a15b541221daa85a5ab82a14852c0032e600186dc95a05fa029ffb254e41062936bb26281865dc3b05ae12dd0ec1e000618818630619018ac062b4186600a874605184ac5598d0fb4fe1626e51e20a14fa33fb2e56417e217033484b963a05ad19e10dc1e4c892a5bdc187e11290dbbf25886410fea748050c4d980060f0183d060f818a6060fc18a70618003ae55410a70b72ab0619bad4c86414b607da86b53b041f54ac02a191010a84218052f81f02800060d81838062801839060e83a4182f0e8379001835060d8183706280183917f22d47053a0ef0dcb838041953c48841d16f53c9ed801d908016680d1d4f47ab95dc4b051dd3fd1d80060c41832061ec1834061f018353bd4723af6f0b65c94b053ccde49233322874b91b060cae46c166a061f8600a873405de82a0c820164c9d042819654109040060b044ac001829061cc18761fd6730dc65280400609c1870061c56a4e956a8e8cbfcdd910018247fc060941826061bc1828061c018290743fcc96541906597252c11f44240ef2b917a076520805b84b22520646a06306184014c80814644fda65dc4b0480ea6528045c890e40e52e4fdb9439045f54ec0
  | 10 => 0x1061bd7818b418ec0793d5b15b418775fb56e0ea76f56f1650be4bf4a3521c30b052921b714a816ef0018fe063fc1920065a0192156736d6221b70611fe1019285ba315dc4e4fa949c5f43ae5920152353e26616d53f1375f84bc0eb964c32b056e4186f0018fa063ec18fc063f41965063f8da97fc6d1e1fb0c19255b7061a5ee493e72fd5246e15214a42642f24a653c16916b0f61418b03402550941061c038c6a80063dc18f8063e41962063ec1963063f0da17f46c9c1f90648c9a818675073e5086c548854ff061b8b954e9a852907846906b43880063e81962063ec5985a325484241217530a04a2620018f4063d818f7063e06acd917e46b987ef063fdca56c47d4384498f85f9433679542109053f418a94fa23d2eb2e00ef0e35350018f1063c818f3063d0193c063d4193d063d9ec56bc99018fd2f54e640d0096537057d019301203a6060f8a24a9001950c41062984094c8af51f11b94991e90e45f0695adc2e86900063b818e6063bc1939063c82e1cd4d060f818e9063e0a5f2064b8183f062ec186637e0b91612e54a810018ec063b418ef064dc18f0063c53d13d8cc0c94183c3b55aa36a63f063e0efcb063f979548e1ee54a81581a94864c2c106184de992e4ca81060a81836521060d0c900063a018ea063b01934063b59c838819370639818f2063d11d418fa52b513c1480c8c00639c18e8063ac1933063b019287a767123a063959dcbac2064b419383f07245e00018e8064c418ea063ad1f8193956a4e34f65aa6675283285294f00018e6064c018e9064c418ea53052e17400321030418347a40649018320649418372e8060f8010c4041061802ec3c400638c192d06398192e0639d4d3f2e54241321950b054ac025940c1063fc85d94281064808b32e7d4ec12ff0018bc062d018bd062f818bf0649c18e00638534bd4be32d5e2177063a1391398c80bd53808bd5e83f4ea939d3a4ebd0813a0183f30025884c1064857e4da16d0bb41920183f8032e554153b52c07c00db96405dc61e54ca810db642804c12e0018b6062dc18b9062e818bb4ff7a837f5743347760638818e82ba6f30649c42f14eeba6543904186c11498d85fda992e4ec1721063d0a68f440062d018ff063bc1922f9542190418690018b1062c818b3063f018b5063f418b64b20c18bb062f5e8d3e818e37bd063c95dc2061814d53a58d4bb18d80062c018b1063ec18b4062d52dd58d5d53a418ba062f138d5e53a018e2063c139400629c18fa0f2530576532
  | 11 => 0x1065cc1974065d41976066f81977066fc19783e4066547cb87619050bcac8186e066c90c9d86c11e1324061bc6cc8901810c97c4213d5f07f6066c8af18c05bc5fc18bf43d5ba66e161001970065c41973066ec1974065d55e15e8ed0ea4b8c6c418f343942d065e8197c57b57d7fe4b45f0384d019a2060910c9b066d5c2f50e65a8cba6439072e995241066d019af5ed00196d065c01971066e41972099cc180f065dc197957543f62b43642a065fd5e0e8d08d87d0b90bd695900196c065b4196e065bc19b7065c019b8065c5fd129846727ce065d819ad0648c18f162a421428429063bd98cc80dac6f051a04227ed6533a218adc1d4c420142c4644220641a30edb84805e808bca9c680af87e16fc8c87dc0065a4196b065b019b4065b419b5065b9be55acee99bdc2d28caf189cff909509818ec42d00c9653055809b859859cce96b01929439fedc65904182e664062d5180bb019653602b21693fe2c22bf47b2e74e44a65eb47d47342d5ad2bc1a522d2b95bc37d6e716a17122e22f0019660659c1968065a819b2065ac19b7066b19e84d508d09551bb77cedc643904ad82a1d42013682b6cb87439050f001d940812b6527431a043fb6e2014ef3ef52026b2bd00193f06580fe419610658819aa0658c19ab065901f0449bbcfd053fc3fe1d4dd4c4cc52e018ad062e50e18d10aee1f24ec1065f9edd75293ab21ef819af3fe3508018e42af3622b07647fe2fd7782e23ed3f55250edb85804984b948811b50911ac0064f0193d0669c196006584197d06384f0659818bb33bcb8760904fe32e1d4e41321760b0418a7b87c53b04d065e18bc27b91f61418a8063001937064e8193b0668c193c53f4294203f406584196356218fb419692419a83f900ba96104ca0036a5901375001934064d81937065fc193806680193957f64e94193e065805c4ff4fc469c19662a9684fca986a6e1f0cac1cb87549041d50c6012b732316d27c539daeb96a054ecdc32e994e4100192e064bc1930064c41979064c8197a064ccdfd8d07a41cd0064e8a857b08c04b81ac18ec065b8ff1e0052101058c4196fc5321090418a6628537068edcf53b05ded4cc02e594415a55b91ab5a75fe061e17fde8c72f856dcb6540907258c42411f6065a4dd418a7065b85f91b2a2e5928135cf7ae7d4ec126384b932a043c000649419260649c196f064a01970064a5ef57dffb71424100c950304c87142c10636bb0646f326f621950b054b40063fc19200648419220648c43706251ba064064a43a5d9818fd5bd221
  | 12 => 0x488c0067c419e9067c819f3067d01a3c067d41a3d067d83a01e42a818b1060d019fd06b06d06c0ab3f50684ea3111bd2a5482e590e010dc643804a88ad4bd0436356c6e46734b319b83b14c86416bcb9ec54a046f59b05800067b019ed067b81a37067c01a38067c4193a0740a56e00680670a60611f34e5674068b5866b3b587dc54a040067a819eb067b019ed068d419ee067bc1e158d6e819938c19385803f6e1010d9c5a888cd9d19fd7d81a2a0fd8728041a2c5396600019eb3c9b57d47cc00679819be0679c19e8067a41a31067a81a32067ac18fc06e23607f220061bee1d48641067c41841fe1da552c1063d12f41a2a4110c8e94a02f9fe8df0bd4c8469e58f146c14a766b4b4269064c400678819e30679019e5068b419e6068b819e723a22606a07b067b9689e07c652ed13eebf6e28106100feba604a98a9259370ec15230b97f52f02241a263c4a35c19a04fe1680019be066d819bf0678019e1068a419e2068a819e33c182026c0688c18670661c8b81dc7fd9e01821067a5c940210c901066e576581ff0770658019b6512d880fa874804968aa8fdb6a049a88845f9a28b22547f663065f292d8ca81b6dc53a047f458994f8700066e019b0066e419ba066ec1a23066f01a24066f5ffc18610602282290711f96727fb0678d2edcfebb053487e41c4193a621667392c2e9f71ac11a0060ec19b4067dfb7f6e2810fdb8480520edba48045fc182326248b90036e54c1eb95219045d11d41972061a8a1357e71029084201a4b962a047e58dda887cc4e0f4ee480066b819af066c019b1067e419b2067e96bd61fe4727ae1f3066e0a00fecb7047bc196e6e362a5a597146c186b953a043f6e5a01b95dc1b05a958c53a1fe59f04c80066a019a0066a419aa066ac19f3066b019f4066b50f47e07e41850060c018311ea1200668c19b27eb066d07f01883fae620100fedb50403fb6dc11e546606e5ee061d72e18c6411fb47d6c03f6e08172d1e706591df05b003fae1810608fb67f16c112a00531010494bfeb951090421e4060dded538c0065f81976066848b019e31e4874952b0658b706c10fe8748061fb65a81001979065c4197a065ec197c06790197d06794197e3ea67f06c6cd1419740668def18dd0d50d818fc0608c19b97bd0609019772fb1e9486ef2e19464148182b66c471063981857846f189c7d4196107e4a8daeb98a04bf019bc74a862a05fb04edec10f47c80065d41976065dc197806780197906784197a3e60685c90d0c81871066d418ab1e53818731b727b3d0d91b861b42e0310b06e3f25946415bd668063880
  | 13 => 0x41aa0068e419b03a54383e74335266350bc08cd018f4335066e41f82a13c55f5bc94e8cd9cc17a1f99794cdd7859d96fdbe14d15ecf98cf16ec0068cc1a34068d41a36069f81a37069fc1a382a40ec2030bb068fc3b53d0edd6e82bc2b94b019314693b90aa0730f706b0b1064bc19b94320fd8758041cc2c55b19d8bd158019b73b9193d9cbdf88ce08c588818b2067cc2e558418f906680ce4edccf4ebc1a783b25af0606b6780068c41a29068c81a33068d01a7c068d41a7d068d83cc3a86632068b0197a061d01a3d0ab0ad0eb7f33b5062a42a14a93d0edffb0c86415f7064b81c02b97fc192c0710af0b9632804dc59ccbc4bd4197947c5fa065eddd0197e7fd065f58a6e53b0ec137c4702ee2ef2f20b5062bc3fa1d6013ff22c232001a2c068901a2d068b81a2f069dc1a30069e01a3122c065f018ec349f09f43942d04804e10c03982a3259442415240a26ff0a9065e42a9c80b4ef2f9638639161111e01e97ad7b17dc4851b56bc4b81a7e069b5da41a6b1743aa27d43fb654e41065f59e8ff25b714a81065f82c04c02bd5b40068a01a20068a41a2a068ac1a73068b01a74068b43aae1c842412f700cb960042fc3f428801cc84410bf07c0a87318053f49801c05b4197e0f90fc06994197a0668c1a6a27ab64c53b0559c3f6d92013ba70da04804880068841a220688c1a6c068941a6d06898dbc59038c9c42e858d6c01f42ec4817853e83fc1b48b4a9c8d83d84b81a61273001a20068841a22068901a252613c26210a8068a819a30619c1a81d1bdd9a8c89bf01864061c05e46fc18366752360019ff068801a210688c1a6b068917d82ac980e0b8068a81a2b07b07a066888c82e434f806a070069901b01b692d94a812372340636730642e60019fd067f819ff068801a21069a41a220a523e062f4c26d0b6079066810859a08c42dc03194cc10730c24f566c3ee5019b323423867123a6706294950019fc067f419ff0699c1a20060c57f028cacc9801bc3888c9bdd9c0ecc8c00067e819fb067f019fd0699419fe0699819ff068ec18a25340ae63e1fa062e9ad09ac2cc1a250689bb71952416ef1f81fa0756f63fd2294f2064061801c2597712c106599800fdba4047f180fda87804036e50c12bb6302b9fed943907b67f12c17663732660019f2067cc19f4068f419f6068f819f7332066c08c81a326c9882ac8cd507a3a52340ac065d41b93ac279f63b2a106580eec1a336e61f05332206e0
  | 14 => 0x568c19aa068d818e27767fb063a819224f836d33c4b63a7cb921090418ba0daa9cb000699c1a68069a41a6a06ac81a6b06acc1a6c63e0f366854b101a72069ccf0b10bb524062fd9c9c955b4196566f0658d0d5aa96849e9088dc17d1aa4eacdc57c8cc5cadf84308ee13d8dace940069981a67069a01a6906ac41a6a06ac81a6b5b8203b942818a3069c818be0b00e25230659018ef3b37244019622763b45f10705a0066d12a01c418bf6ea066cd9d17f8cd41ab7001a65069981a6706ac01a6906ac41a6a067f019ea299983b53091fd1902bc2e548818bd3775b73677614b53b23fd2303b33ab1613a6066c80069901a65069981a6706abc1a68069a419246fe199099943b08069bc1a70468314842b82e19bcd99c899b1a9d0c978d7c4b956b97bdafc182c1a076806a90cb8be8bc48bcbe400698c1a3b069901a65069981aae0699c19b36018aa6640eb1c1a6d520102b42ddc90d95cfd4c94cd7d0372592017206ac062ec9b818b222c0698018fb1fe3ec062d0ad85b88b52bdaf85e04f821ab06a904dc4e04fc0069881a63069901aac06ab43a45062e419650ab062a01aa16ff0662206b16215e51645e7165060cc0069801a61069881a6306aac1a6406ab17b4b80b843a04069a93f42a8d89bf9aed7ac5f01a2d76406a80006985fa420e7062981a3d0a96a9001a3e068fc1a60069841a620698d8d43a9fa18fcc27f069a41a6a182a02c88b53edcb59a5bf0187422c73a7f06666a142c22f001a3d068f81a3f069801a61069882118f8394b069a1f9c9f9bdc29c2c53e88b056fb6ed22b739061cd9a018a47ef66542b6a022e001a3c068f41a3e068fc1a600698419f40c263d0e4281a671018a30a60b04f96676a66fa33e7386641b53f45ed33f2bb001a3b068f41a3e068fc1a606320e7098f090699830a50af4f86666f933d66367e4292ba001a3a068c81a3b068f01a3d068f81aa6068fc70d8ec3888068d41a65067c82902bae9f25ac16f766446f6617e706aa418ba062959f0bd96e10b00068e01a30068e81a3b06a8c1a3c06a901a3d7e86390e0185069902882d02b13d418376f66e80afbadcb8a05ccd1b4185fa4f89edc1895f99d508558018257eb062fc01950cc1061e19a508c18a93fd06690196e67923b726db9421905599c8d5b80068d01a35068d81a37069fc1a38
  | 15 => 0x46dae1fa5ac10a5064b8c063eb6bfae28117d47b001af206bcc1af506cf41af606cf81af75f82a57b0061d59e81a784636f55e4064ddbc44070064b01eca52fdafcb8a04bcb9fe3b04b3d0001aef06bc81b3a06cec29419b9062c57d50dc1c99c99e8036ea1411af07f06d06567457f651930b041a640a54218042a14420185b621a046063c03f69d6015be0f3526db9fe3b076bfb22811b21fa5ac118006cc01b3107b7af469b64c32b05af7727f8ec1fe32109065978cac1db6e32b0769fa5ac1a5db64a043fb69601001abc06ad01abf06c9c1b2806b841c8187e073067f9de81a25062881a2606085e06e068a844245b117d06c0818b4062a8193c071063d818c006aec1ab306af9ef5b063d509018ab2219876439041cd4e8d38006ae41ab106aec1abc06c901abd06c955b95d969418fc064e50f5a910fd00629d9fc2b018f3163062fc006ae01ab006ae41abb06c8c1abc06c901abd641bc19fa066d81a2806885abc1a2268197b066d01a26425426095d569069d2a9a8c1b29001aba06c881abb06c8c1abc06d3ff5f1067e5dd41867064c81ae3178064c1c9598969546713ea1accac17690680fecba805e00da87204d0c18a267f6e706c9dbe14b7b27d0ec1394ac006ad81afe06added1dd8187406afbfb250e411836188601062807daea190e410682402e50941009642304006abc1af706be363ae5a81181f90bfb0c84241001aa906bd01aad06bd41aae7c18e64b77e4067ad8d018391e606ad53d019247a46e83ae064958e818a653a0fed8780436190a015363b25a8157fb24c241001aef06aa01af000dcb9604aedb9309057061c3b6e50e414af062f94c818fd001aa0069e01aa106a881aa306bac1aa406bb01aa558187f73e060c177a5067c01a7b067a58ac19ea00973230419ee063e90a01962067b54a569ded41a71063f0752e062e83f72e2013e6284fc81dd880372e441dc9fe4b07b7250e41db9e43b05ab01868001a7906b901a7d56356506a8d9914dc1abf00e3e0184e40069dc1a7906b881a7b06b8cd7fa6fb061d818b4067b98bd7fc1ae85284e2469edc9309054c59bd5ac6001a75069e7b2e4c24119fdd7f019eb525001a7606af81abf243fb2e2015670feda780418ab66adb9ec3b04fd0184006ae81abbcb9e43b07b2e50e41e43210904183a001a6b0698c1a6d069b81ab6069bc1ab766c0f364f2050c1a660b50e70bf528060b418e300b96340419ac7280e13b2766066e57d4289ff018eb4f45f77fa063957ec9d993f35ff7fd068f17c19c17b92d98a91e18c16b01838001a69069a81a6b069b01ab4069b41ab5069b9f8d9a83c573460c1a73069d42cc3942f549818e1069edc9d5bd37650659c1cc1965074
  | 16 => 0x41be607e06efc1bf23bf1f3062d81b2c47800b953404aa6a3b2da81ecb95490419e7069e41a7113606db819e960187b0a407c0a5001bae06e981baf06ec01bb106fe41bb206fe81bb306bf82d4e064f81af006ea41afd068edcb939041928068a3b6e1da4119d9029c1f81b66102e41ac3b01b320eb0a30fca758043932bf6e281001ba906e841bab06eb01bad06eb84fc407b633067b01bb40a907706cb403729c815b0138068908c94c98e54841ba60aa065ac1a76001ba706ea41baa06fc81bab06fcc1bac13d77e069a41ae9064dc1a220cb9428041a7006ec83b2a1e0106d901bb6009432105f8c03b729c1067801881bf4067fde9c1914b58d03943f4912200da87004b0fb0770f80784fb001ba106de41ba206e8c1ba406fb01ba506fb41ba61376a5069fc1af10a813806b8c19fc06df01aea067901bad069f4196306bc1a6dc06bad307b069ac1f01b3b06bb402ea4dc1733066e81dee8c842410f812f061ac1b2506906988196d7802e50c417a2edcb439055068fc1b3c101a6b063e828596c3a032188601065b0b883b81f432190a010ee065e4006de81b7c06df41b7e06dfc4c1cb72b6e5a81c8db96a041ba206e903c41b403721d0106ea41b4371d4a01062f8a0ecdcaeb9b043985ba621090419f077a75ca64a0402990941001b7106da41b7406dd41b764fb06ad432a50a010ea066cc1b7c0e200ba98604193fba9430904006dbc1bb806dc41b7286ca32a041b78dcaeb3b042dbfacc8641001b6906d841b6b06db01bb406db803b72cc100edcb507b72e5241443981aa806d8419a906ad585f0063ddf1f05018ae06a00eb9350419c03fb2d41eb32109041a31485001b6206d981bae06feb8754907a5950e4106ec4006ea81bab00eb945047ec8643904192d064bc193086cb42a0772ff8ec1eb42109041e5bfae538cac1001b3b066bc1b3606bcd388006cdc1b2f06ce41b3a06e881b3b06e8c1b3c064b01baa065bdf00ca870058ec3ac197906d850982f659790ec1ba7e43b041845067d8d5be067b43f729e011bd061d551a7068843fb21e01c86e43b04006cc81b3306cd01b3506bbc32a1960106ced6a03218ca015a6dc8e96b0428c3f721e01061bb73faea81001b2a06c881b2d06cbc329d4a0106ab4196c067b32b6e628106ce4006dc81b730ae0a70bc063d4006c981afe06c9c1b2806ca41b7106ca81b2b06cd0196106b8832e586010648019ef0699c19a2065a0032a1d01065f418690679c19a446d065a418fceb8763904025884416a8061ff72bae2c1eb92109051e773fae2810fdca58043eb94309041c018ed07106457d001afc06c80187f57ca5cb94a052950001afa06bc81afb06bf41b6506bf81b6606bfc2c1ee019f8069a802e58d81068ec18a9062065d019f5062ecfa4183e069fd1a97ade5a8061f03065e51895e56b99fd28d184298e1ba5ee07876976e5281001af706bbc1af906be81b6206bec1b6306bf02b46069f57a4193a5b41b047bedc653905af41b57be597b0ec1
  | 17 => 0x1695fc3bc1c7137aedb653907b6e54e410cb9548041981b7e06df59b41aaf071ec1af00fca878041beccafdb6a0772ba5ac116416b16a001c2a070881c2b070b41c75070b81c2f1e07bd0c1b6c501c25070d01c361a306de81c3c06de41aab0d86548041aeb17f06fa03942c439c1c76668001c28070a41c2b071cc1c2c071d01c2d1be06a81eec36e58e0106b141af10d1070c81c33063846801aa006ba50071a41ba2071a01b7d06f98fc01ba60fa67f071b42c05f4b0fc322ba7e96b043f00070941c26070a01c29071c41c2a1bb071941a7d06bbdee03070c4187017e63143806b9c196667906f902b85ec2b43e86071cc3efae994e41001c2306fec1c24070981c6e0709c1c6f070a06e41a7b068e81bbf06bb41bbe06d94d070b41a66062f41a6a069f0806ef41a3d06af032a19201069986c83ecab03c0193e14193f07188dafae194e41082f848c3c01bf11c043d5790cb952804cd8006ff81bff071a41c221c1c6006d8082f9070fc30bb06df51c43b659394ec10c4a81bed0ff001bfc06fd01bfd0719c1c20070f41b7206fdc1c2606dec1bee071881b7106fe4192a06bfc1c3c001bfc0719bb2194e41c86e53b041c39e53210904006fdc1bef06fe01bf906fe81c6206fec1c6306ff06b41b3906a1c1bf2070841a3a06bd01c23069c81a6f068f82a66148424106ce418b006da018a7064f018f706ce818f60086541041b6806dbc1a2c062cc1c35068b41b7f865b43b0429c5d03e01e02941a2e0a01a406ecc9faa172d2c10da852804006fc41be906fc81bf306fd01bf5070f41bf61a7062c019131a84f141f0655f52bb721da4114ac45bc80096303059524c2c153c217540a054c81a2a067945b4006fb01bee06fc1b940372e0011f3b87c65b04006fb45a0a3202ff001bec17e154c0decaa43721ca0116620bf8bf4006fa81beb00ca872041ba406fc4032e1cc100dcba6046b4006f901be506f981be7067e41aa4067e832a1ca01160edb954904bdcbd8006efc1bb706f881c2a06f8c1c2b06f905d5dc83b6e5a010db9648054a10081aff281a2006fa44d9abdf9c1a3506a9c1a7f5c1a3806a81f841bc18ac6b006df1e063f9f0660641818fb001bbc06ed01bbf0709c1be0070a01be117276f16000dcb93054981afd381be76311346ad7e55f4068d81a33062a8187e06bf9ab98bc4063e425e9133627676005b818bc101b2dcb6543904006ee41bbb0708c1bbc06ef419ad070ade8c5b4380506f918c52a1ef18c04b818fa105af63b2da812afb65c43b041b3006fd8006ed41bb806ee81a7f069dc2a81b740ab001bb406ed41bb606edc1bff06ee01c2006ee5ed82c838418730bc1c1bbe4b406efc1be04a4068b25d484241eb86549041a327a2067e418f35b606c801c41c25167
  | 18 => 0x1072bc1cf7072c0984de41c6306c8c3bc8bc1ae5072deebb2e28123923a50f570103ec23b1588991181cec3f3001ca1072a81cf4072b61ed90a81073a41c3f06ff81c2706ffc1cee3b72a606ed4df41ce83f10d1954001aeb06bb82b00073c93e0eb41bfb001ca5071f41ca93bc0095303041c7f3ba06fe418ff071d8ead1841ae8400072901cee0729c1cef072a0df97f10073941ccee81ce35f13b9063b93800072881c7a072941ced0729c8e018691f93d8a8efc41aa2390ac06c060b41bebcb9ec3b04197c060d15c41beb0097313047e4427d001ca0072841ca2073a81ca3072908d47d818069c1a41cab230070f41cbf56f0f30fedba804186e37326806fb0d9c0071f41c75071f81ca0073a41ca22330e1070d41ab406bd41c7806de81ab70a822d0818a70ac0de941ae1065f40071f01c7d071fc1ce707281dc579c1ca636506b8cdc41973072f00071f01ce6071fc1ca0072f01bf10c1ca706fe81cbb07384dc01cbd06fd93c4d911908a9bcfb27d4ec11f5001c79071e81c7d073941c7e06390187006ff8696e57b0ec10728d9dc1cceb803fae9013ae3a353d4e7b87c95b06a3b25a812241f1001c74071b01c75071d81c77072fc1c78071e48a81b7206f9039c4c01bb6781c6f071f81ca006dc01bf913206f8c3a01ca66731dacc1af55e16b45e21818273bc5bf1ed34927f53111c060ec7ad7f2d97b0ec1dafeb6a040071c41c69072f01c75071d81bb307b6c18bf071b01c7b071f41be0060ac1ca30696b00bb6b16aedafcb6a0471a1186bc0071bc1c67071c01c71072e81c73072ec1c74225068c41bb1079658062f5fe90071a81c79071ec1bbe06fd038c182933d072841af006766e5b7875b32b05ab55c0cbdab87b5fd194a4c2c11c79911a61ac15e540372d9810b663a5296a9277c65e32b076bfb1a81001c6d071b9a8c36d9520157a146a47188001c67072c81c6b071b07f55a839829d482013345ae241c72395a0c9c6969f6d968167f4fb1a60a874180612d88681417520a042a104201001c60071881cab071901cac1f65e61b75221f1b87d96b04c800070f81c62072a9788cb1fbc7845f00070f41c35070fc1ca8071841c621c1b7f06716ad87e96b041c37071a02c16d1ac81babdbaeb8b047b09cc1abc2651b20fd8748049959d18a2d970cac1001c38070c01c3a0728c1c3c072901c3d1781645a4062081c33071905dc6bc2b1f8c1ba71715bc3262221bb06ae49885d898c187b001c37070bc1c38070e41c3a072881c3b0728c1c3c069b8032e5901068c4d06de01801c3106dfc1c60071881a6e0097627046d003b6e4c1db9e53b0432d9520107191c864c2c10ed
  | 19 => 0x1065bdd653b90b04281bedcb90904ab4ac819ec5ec001d23074941d2673b0f063306cdf72fa5ac15b86224eb5ad001cff073dc1d20074841d6a0748c1d6b0749018f6067641c6f06efc1cfa074a41bfc074a81d2b12a723074c41afe06b9d600b872505d81fc41a7fe932109041c6a76a3e04819660688403a54d41074f003a595415e5070f03d88f53064cc1d690649cc99cd04a819340ac0f1edb9409041b67061c81cb9728065f81b370da7438072a3a5ac1062c02150ca0173823b2fe4ec1fecb90906086e42c1321b90b0436a08601a8cb32a0400a70feca7807197a4ec1a7c654a040073b81cf0073c4a89cedcb959041cf706e2b5001ceb074d41cee074d81cef063d18e04da8e96b04fdba594c241074a0ef419ec3b1064c5ef4c001ce8074c81ceb074cc1cec4294283d0a9ca58d40073981cbe0739c1ce9074c41cea073ac9f10b818790e006dc18981ca407498e073841cf1073c88fc1b3f06c819e418b6067a83bc1d28071801a73249d81c34066c8192f073ec1c630db6528041a66426073c81c732ffae5424110c941d2a5aa061f09e41c63a7b943a046c01d2407184eec1b6e104d3b2e50241001ce10738c1ce4074b01ce5073989dc2ec4941afb241ceb073b01b3a0e527106ed47b82f01ad69c3071ec206de83801b3b1e1072c46bc78c00738c1ce4073944b01cec1691c6cc0072fc1ce2074a81ce30739070b90db9328041939068e01b3772b3ff062b96b3b2e54241070adde81889b01b21fec9509041a00072ec1cb3072f01cbe074981cbf073803231072d81ce506bf81ce772f733365070e6a1ae4ec1073ec1afe070e41bae074800072e41cb1072e81cbb072f01d24072f41cbe26f1e106fec38c28c4b43072d01afc073956a41c710f43336300a6061b01af323226922f3637310b1070a13a86cb5b052853ad4bc1cf8001cb8072e41d23072f09b560640a112b1035b7204948d9aecde02001cb6072e01cba7af5fe1e10ed001cb5072b41cb6072dc1cb8074801cb9072e89ac1cf5506f41bf707f12907384ea82f865a5067e828de9980708c9fcdf80072d01cac072d41cb6072dc1cff072e01cb926a4c1849ac1bf60be07e12814fac39819f9071ac26223a23ea5fc3750a60a23fd0bd001cb3072ac1cb4072d81cb7073fc1cb82693f65f8062b4ef01cbf3f5876953b05d9c18383d7e96d13e04070a8dcd1f7b6e54241563001cb0072a01cb1072cc1cfb073f01cb52660aa0db9628042e41e5c06fe01bf907b0719c1b2706fecd06ba41bfd088fc18b95fd501fc8f00072981cf9072c81cb32a806fc02e01e018392aa2ab108ef2e794ec13e40b63e33f6ecb95390400728c1cac072b81cf6
  | 20 => 0x1060d81c77060f01c75065cdaedb9df99eec0075e01d79075e81d7b0778c1d7c077901d7d32e065bc380f061076881da3076902fcdd1b981bf0076a8dd41edee81c76070841a6d66b07395f941f01af9071d01bf1331068072e419a626b7f017326c1ae439581fc4067f01a41dc19300a60a506a06b06ef49b41c642f106ddc1b6006ed41be506c06fac1de906eb41b41ba0082c0ca04d01b9ef40075e41d7b075f1ef82981da33029dfb81d3616d26d07791989ef363ad9681001d75075e01de0075e41de1075e8cac1a331b07f3061ec2f5994194196c081da107e0769c1aef0bc06595d8c1a3f7f9678072d9fb41ce33a00619deb8bb819f906ec81be21bf064b41de607d7ba7b50a60a00a10a30a20a50a4001d74075d81d77076fc1d78077801d7932a13f00cb86404032e184163c00cb6330418fc72e06bd19841872dba4ec1075f09901aea061841c4bfc6981cbeec6f93b050c019f3341927124128076d41aff67c4b96f915a8dfb81bb876e76506cde1f6d968106f84b9c1be3d8ec65a04bf5f90296a16e4ec17b3001d6f075c0c84a801be72ae06ea0abc183d0a3001d6a075881d6b075b01db5075b81db6075bcc80d9019614c2c81cb366a075d819741aa06cb01be206b901838074b7b72a1a411350719c1bf26b6604e41c6506bf8021d49410eb06288025d4d416b876606f801cb37f667b069dc1cb506da81961065e3a5884241060a41b48e81f819a906ba419ea06eacbd8aa8bc418fe00dca52041dab10186b068bd9a5a901b6d6720690a54328076dba4ec12a6001d62075901dad075981d670631b647f0cb632807b72e4a417c1aba6fd631b90b041939621b90b04406dd01bab87cb64a056643b90b04067852a27000b642506972d9281001d38074e41d3a074ec1da3074f01da4074f54e0442c0065320041bb0068ec1a2c072941a2b3ff066d21dae42c13fc067955638472001d36076801d39076841d3a57607d06f07584182607c0728c8a1eb424b706a06680ff81d7542a001d34074d41d36075fc1d38076801d392ea065f41f01ca406fd019ee581d3f068e1ce003b72941064ecb8c1d7306bed0f9fc0bec192c00dcba0042d4a075cc96e66a006095dd1677f965e93b057ec895bff72fa4ec13de87cb32a0403721c8106fe8a9c1b7b00ed865041b62d65e93b069f595281001d2b075d41d2e075d81d2f072bd19c1c9ca57901af24371c18ca001d2a075d01d2d075d41d2e13906ec55a81be92c1ab3074d1cb419314f806bc4506cfc1b7c7fc06dd99dc85d0c28143596543090594e502c135cb819aa075dc18be001d70074a41d71074a84d5da81aed06eb41d3006de0267376706a98c72d066a41d76062f40074901d26075c0ae90c418fb
  | 21 => 0x48f8acc1d693752e7075adac01b646c1a697ed70197d078d8182a7f9060743694ca01a5cb93a040077901de5078b41e2e071a81ae60fc103f41bf90769c1bfa132001de1077881de3077901e2c077941e2d07798ddc1e21066e04a43077ac1dec077b418fb1281ac0728c1afb077cc1c3a2b4060e42841df023d076801df206d881d2e0e5074888fc1be00b13231bc1b72b5260078b88b4ce9ab0cdc1b60069941bfe065e41e3206fa418260ca8548041ac1d41837001dbf077881e2a0778c1e2b07790dd449c40c1deb527065c86e43e8488894499ca8ce01c380719dac81b60074b038c182c060dc19e90608c180de1289c84ce83881ac1aa30fefec940904db40076f41de0078a01de1078a4dcc7064125081de7062ac1b375251b72210f8120223070d81c65076a81b3e074a8384182a7e8070f41c76781c24070f818670ad06fdd4d41c3536d062c81b83f01b600698419750788c6072c5d076edd9c0076f01dbd076f81e27077801e28077841903d840779818c1cb8077f01c670f1072e81ae0070d01a254f8074a9af81ab0edcb91906196e46c1001db9076ec1e24076f41e25076f8dbc1c61063cc1844841de3077941c32071c81801b3307698d0629d4c4aac1c20063841c3a0618c1c31061a01b69781d260bd060981b3a0a92e62b90a813c0770e006cf01a3d065c41dff072b41db7763642741a82e81d8bb818ae16e7af6ed369070b9ee01c2c06e840076e01db0076e81e23076f01e24076f4db8183306cec1dfe06da07881d7787ba86a041c707f97fd060901de106cc418a50086431041caa070d8296a1324ec1076cd173f26e0a60b45a00e384cb32a0429873642f822d00dba52041bc4070a5c864a06977212812a5001db0076d01db57f506ca9f929f2d96812e407089b8c1b777ae001dae076c81dfa076ccbc01b3e2bb076e01db9066a402e18cc1a7cb32a041d3027a074c9dc802e1d4c17f000ba75705ef837295201a5cb32a0436948601daeb65a059c4aa098c1d76275200076941da8077c01da9077c41daa33b0698c1820524069bc1829070a81b351af6f353800b643306d90c86413337e8075cc02e50dc1061dc1df3768101bbf2ba6a12bc0ad0ae0740b0001da10768c1da507698cdc19ab064e81abe6ef0db6328043a1bb41daa06be996e507081dfc66b407f2b5533101d71069ab21ba4ec132f0fda7280418732b80aa00ccdaa8e2e0061c8b840075f01d7e076801da10e46a0076981af67be06289ba81edb8618ee42c1001d7a075ec1de5075f81de6075fd18018370e2076911881ce843d4637e746f7bc076e819330759c1b6c06f84183d06cf00075e41d7a077901d7d077941d7e0620e1081b3b06fc41835
  | 22 => 0x41eae0799c1f81ab306f941dfd079b01e6d077e41c3f076d018e2072a41dfc070e41de607ad01bb8001e61079901eac077f41d2b096e41d2e073e81dfe06e3c0079801e38079841e620798c1eab079901eac079941f01b3506ee81ea0071dc1dfb281e6a0728c1e6b078b41c7832c06d00e9645041ca63312b4072ffa5948641077e01eb006fcc18e3070981de22b4060f4cdf72ba62c133d2b4771e987649041d23e964219041e39eb86439041ea0069b3a50c8641db9fe4b041bb3001e37078bc1e38078e41e3a07a881e3b07a8c1e3c3ed073364073941df2081e77079841c7a079881df1078901c7e06384193f072e0ca4cdc3076ecac01df732506ec8183f076f418bc3e70650ad070d81c21063bd3841ceb0ae07aa41e7c070e41c3a070fdff41ea806ba41bfa062f81bbb07494ce41c81a018bd0660b2067074075001e36078b81e37078e41ea1078e81c71077c81d2006ec01e31072a41cb606ff81df3074984071ec0078d41e2d078d81e38078e41ea1078e8fac1c4c801db93232ae0690b4071b01e75078fc1c780798018ba3e52620b206ffc18ed071f018bf072e81ea74bf06ed41ac1bb30672f20748cc901cafec86419041ced06ff40078cc1e34078d41e36079f81e37079fc1e3806f00edc8504c9832a18e01077b01e7133e078edcc47d8cc41dfe1419393340fdca4804bf818ccd9b077a8806ecc1ba70728c1e2a06fe03b40290c901060b953218e8147f381c313c1c36400078b41e25078b81e2f078c01e78078c41e79078c8f8c1a4cbc1de91f8077a01b67079b419fc06fd01e37060a1cb41c70720077eae1d886417badfe5ac106ea0193306eb81ba65c1b7f077969f2e5281a7c865a04029d890106dfc1c7b0a72108041e2106fbde070f018260658c1c74062070f56fe1cae46c124da83fb69201a5d874a069361ca810e047454cb63a065d5086410709037150a01070a373ae168101a101ce56f20719f6badd68154a863a059074680077ec1dff876b91b05bcd0a9d8681daeb74a0437290a015a6a4cb93a040077d41ded077d81df7077e01e60077e41e61077e8ead1075e41db526e078d41db1076c02ffa58c86412e8077f81c37077fc1d7a061e69d2e4ec13a3077801dac06dc1fec1a41bf27e0062ac1ca7063ecd06a079941e38061e694ae46c106fd037294a0106fd0f06fe4e07989edc1b01b7506a8fadbe52c1001def0779c1df1077c8bc41c3206db41b6c001dee077981df0077c41e392f12bc00b9646041b01da9072dc1c302c1da706a06ed0b88506d901b6a987641907ae50424106ed00077a81dee0a53208041b637f01d529d8e81060001de8077ac1e33077b01d6b2b50789c1df2061b0ba4192106ec7fae44241064880077941dbd077981de7077a01e30077a41e31077a8dec4b47101def070a01df006cfc1da11b006bfc1e25141c3e0a506d981d320e9076c8adc1c66071941c7e0b5075fd4f41c3f2f2072ccb941b62
  | 23 => 0x107bdc1f3f07be01ef94aa130072d01e2e079c01860077e41eae07bbc1d3707c801d2e078d32bae62814a3076e88955f7b3ee62813212aea10864113d0084320058a10c681758432a0436a0ca01b943109041c78a83cb1b05bad4a0c4281011fc36a10a0165da84a0610b2c6c10fed658075bb21281001ee307aec1ee64790d76428041f28065881d25070ac02190cc1073ec3fb5d601a84cb3b051bdd76a1281568001ebd07ad41ebe065dc1ebf07b801f2807b843e46ace36912707ae01e2607b9c1d20341db60799c1d7e567dceb97a05b07480371d9601241dfb070841da207cb0607794e0dc64280402a50d4164ca93a05db2a528107bf4007ad81eae07adc1eb907ae81ebb0f206fec1e3207ac41cf907b881e39075e41e2507980da01ea93616b175ca94a047ba9431904807980007acc1eab07ad01eb607bf81eb707ae03bc1e6a078a5dc01eae073d81ebf14d94606fe01ea5078d81ea707a981ea91c007ac81eaa07acc196c07ad01eb507bf41eb60ee070d4cb43f01e6d2c1ead07af01cf500ba98404617fdceb96a04cf14e8193a3c1cf4076a41e220799ddb5972a4e81ba93219041bf307a801e3107a881ea107a92ea4c4241001eac07a901eae07bdc1eb00e806a0f607a9c1eb606fc4ca41e2f07bc832ac3ac06ac032a18a013a1079f81bfb001eaa07a881eac07ab81ef60e6074acdf01b81eb407494eaa61fa5ac1075c01c01bc1ea7001ea807a801eaa07aac1ef307ab01ef407ab4c8c1e64081af307ac81ceb07094194198e98aa0c94d074a01d2907988d9c1e2c078b8007a9c1e7f07aa01ea907aa81eab07bcc1eac43d0e307998f43e06d941d71070a81ea207ac41cea076901d73073b0cc41ca70739001d90981341e290798003729c01435241e3c0749a61508641008653304552d0da86280418e9862b31b055edcb319040079fc1e7707ba82edd081e7a06f901e70079bc1d78078881e71079c81e73141e75001e7e07a841eea2a5074b41ae90668c1d6836d6bb4f2001e7d079d41e7f07a801ee807a841ee90b9070b41c7f06cec1d6707a9c1ce0073881def072e81ce40649c1d6b072901bea527071801eef6c1e7b071d00258c8c1060a7ae4c42410609c1d34060a41cac501cad001e7b07b981cb5078c81cb6071f00079e41e71079e81e7b079f01ee4079f41ee542f0b5072ec1d6007af93a8197e06cdc1d63077881ea3073881e7516c072f81d65074e8fc81c78b875439041a24067bdf916932b91b0418b524fb4369d9601072c41e2edaeb97a0429d502010779951884281654910b041b81d600608293618a812a18b2c6c1001e6f0799c1e70079c41e72079d10942ac1e29078b81ca906cb41e6a072c81e2f3ff0738d3e402194c41063e2a172cec1075f818b407654080435d95201548210a06152c42c106ecbb72c42410fed74806a0b2c6c174da82a040079901e3c079941e660799c1eaf079a01eb0079a4280d98d801ca7079bc1be16a106ed3ae4c864123606ea01de636206edc2074a81ea8072f81863077ec1e23077f40079881e63079941e66
  | 24 => 0x10fb077a848c1d30063e01c03e419710f720007da41f6107ed06941cb507d901cae07cf01eec001f6007da81fb307ed069018f406d07a883a41d3b3ff08a225183d43d83dc3e418f6121001f3f07da41fb207dac68c1e2307a859e4a081b8196e062078a81e968c2901b41c818e21200730a2006881fb8321074d4b07b001f6507cf41f6607d9c1f6807ec01f6907ec46841e7f3ff3b9a5d862a041d7f0f44e4078b818bf5b53ed06eec1ce4074ec3ade2ff069fc1a661d50e4187b210a0594a442c10e21feedcb2190418eea5d864a061932cac10f7077e80190c801074b01df6072075bd498c4281001f3b07ccc1f3d07cf81fa607e9c5dc3e41bf9074d81e250aa4c1d21076881dbc42d077d01db6078897074e41f39242078a41da0077f81fad072ec1d32069c0180384d0bc40007ce81f3e07e98207d901d28072890f90f0d121062e0007ce41f3107cec1f3c07e901fa51750043215041e720f6075bc1bf6074c01cb0075c003f72d41076dc1ae507bc44074b9964c428107ea01a2c42d4bd0fffe4310904007cd01f7f07ce01fa0170141ca44360f246142b0f7068a81fa6001f3307cac1f3507cd81f7e07cdc1f7f07ce05bc1d6a06fc402619481eb9876904fd03bc1f3b07cf01d69071d81f2307ad02c41f2407b982cbb6e4c6410b6069950a7b72d0641101dfd161eb87649050ec3d419ae07dd3a594c64107b9c45e307ac419f2001f7707de01cf8077a0fbc190c4201eb43219043073e0007ca41f2107ca81f2c07dd01f2d165077cc1e01f2407ccc707acc1e223290e7eb94319041c700ab071b50a81ef807be41eab0dc8708041ef907be8190842010aceb94219041eb1879420a041c6a07be81ebb001f2307bec1f2407c941f2607db81f2707dbc1f284b913f0eb963804b079f82801be0077b0507bf41f2c075941dff061e41d210719c1e710098637041eab071f92841ea4721078d01bbb0098323041e3a077b01c69074e81901aac0614b007afc1f655aa501fc2802842d0196732f07d852b10b041eb60b8078c1507dc16062501851001efe07bd81eff07c801f2107da41f2207da81f234b413a071a81f01bbc079e8186a07be41d61077ec307f073f41ea8071ec1daf078e01ded07bb81eef062077b81ebd0b2081f3f07ad41eb6074e12b96a0196507b07d8c1efa0b0001efd07bd41efe07bfc1f2007da12cc4e41e37079e41c6906eec186907bb01ef80758002e4c4c107d06abc1e2d078f0a4750648c6e41f6d0778e4cac42c1078942d19078803462074d41eb50d64328052a88b075a4241e7d481e2a16634007be41ef107be81efb07bf01f6407bf41efe4af1350a406ecc3fae5a01079d01f22074ec1b217b407292196ccac1071d1684187228eb90ef613acec1166a5d842a050001ef407bb01ef5
  | 25 => 0x1072cc7077c819d5a01faa776077f0007edc1faf07ee95b41bc1fb21361c1aac2959cea41df1001fb607eb81fb907eed5b07c8186407fed5941cfb06d881f39067bc1aab56606ebc1df07ec0a75673a839ba88001fb507eb41fb756b1f100edc93054e11b43b2e1201562063ec1b3e07ebbfb24c64176f67306a865931b041c2c562130101aa6060fd8895846b5b96936d8a81071e94a4c4281187001faf07ec81fb37f306ffc1de407a80007eb41fa507ebc1fb107fe41fb25631e9077d01a37078b81b3b1f7079981ab5074c01ff3073c81fb7074f41e2807cc01e74076c0f21084d076901e01daa0678c192807eac1f33069ac1c3f577760330079efb6d90e41470154ec1aa153a53c4f0530071da976d8a8153cb62c31b07fb0c4241001faa06794ff3b2d90e414e1071c52fc007e981fa807ea81fab53c1e20748019e8074a41fec07ec01fb10738c1e7a073881fa416c064adaf81a6356e27532910193c075fc18e39643109041dbb077c81dbaa7cb64a04a941aaa062a01dac06cad9d019630669c19a8001fa507fbc7a4b981aa9edb91090418a606206580007e841fa307e94fd41b2c101c7cedc9319041faa529068d57f41d79001f7f07ddc1fa107e8d4d46ec1dff079981d22073e56068d019ff3f3075f018e7ecb9319041c7963f069cc1daf06f4e23d29c007df41f7e07e801fe807e841fe91b907ce1007ef44f4a0c1ce9541d20073e03cc1d7307f8c246b07cdc1f35067f41df8075e81e64001f7c07df81fa047c0f307e98df0007dec1f7307df41f7e07f981f7f07f9c6dd4c88076c81f76076f80258c4c1632931b041ce5441db10ef3ee081d7107c8c1df9075c81de0074a81f33075c01d3746707fad1c81a6f5203ef0653f0162001f7807dc01f7907de81f7b07f906d01daf363079881dbb076c261f2dac146c4f7073d00372610146f4fc47946407cc01c3007cb81d6d077c418f1078f697250a81071001f7407db01f7507dd81f7707efc1f78076ac1f30078f81f6f07df81db7076b11a41941cf10fa1320f912e194c64107b881efd373070b41f2d46147337207d94206c07bfc1a41cb94ba07ca81f6707da4007dc81f7307dd81cf507d981f7c07da01ee407ca4007dc41f6907dcc1f7407dd41fbd1ad077c918c1e3b077b01db4466078e11a81cee47443f07cac1df1075a480c1cf4477067c42950820107684007dbc1f6707dc01fbb070a41a01ac1d31065075b52d819ef001f6e07d981f6f07dc01f7107ee41f7207ee94906a81da5070b01d69078e04b81fae066076c41da6502f41db5077bc19f8077073acced7e01e3c076cc1a09853f92c85ab23ae5a81313981da73938c1da800d8652041dbf0a8074801ea6204063e0500632110661d8c641
  | 26 => 0x10a0b828300a0c828335e453b32f07990283852e079ec1fb2115c15c8ba820a1d01e6307c882ac282c7ac00282f0a1e07d441a972d0e8100282b0a0b428760a0bc1cf7078fc28350a87a90a0a41eff0a1c50cae46c11f2a7cb43a0772fa52c10028270a0a028290a1c8282b0a1cc282c0768479c2867066ec283126d73907fd01efb07aa13e41b2f0a0953a01e297a5534328078a949c1e2f078988a41fad22807eac898291efc1e3c07b801e74066f41e3d0659000a09828270a0a028710a0a828720a0ad6f09881e6807bb59dc2a89c08068841e6f1f8074ac6c4283407ea01e6107ef81da0070bd48c1d33079e4192c4e70a1d41ea623f06dbc1dee06b8d4cc1bf5068941af45261fb06890bd49f87fcea4880532726c7be85cb63a041a418c98991f6221daeb85a048a01e2c1fa0dc85480549400a08828240a098286e5b806afd38c19ff067f41b281da078a81af7187f86c48a4db93a04280d1fcedc9109047f81bb1001fff0a08028210a1a828230a1ac28245b523b0798418ad07b999c0283f0a3382829067e81e68074912e01fec06aa41b2707a8019f14e006af0192106c94196706bd16ba12d4ca8107899afd6b87e82a150201db7e96b041bf5a4db72a046a81a3fb24424100fec95055db5e93b06936d4a811019f6067d551c84281067cedcb246c1001ff8230076f01a2ab52c91b041e6630007fc81ff307fd0283d07fd8283e07fdd6a08b81e2aecb8769042831075078cc1eb80a0d99881cf607fec1ffc00ecb95041e3907fb07881fbdedba76907b24c8641078ec7f13801e6f06790d4af4fb5304ee5321ea46723c00dca4204036e9081a4b532a0422ec208f0007fa8283507fb81fef56d067972dfa5ac10679819e7067a01db1078f01e3ea7dcb5a0773fa5a81cb5e93b07fa4c8641001fe60a0be932d8e81072b5dec8a4007f881fba07f8c1fe40a0b41fe60a0b81fe75785722828221a207fc819fb074f01fbd07fb019bd07ebc1e630a0c528c1a274ef4e24f007e886e054b607ab93f53f3b2fe5ac1fecb919061f2d9681066f818f3066f41eaf7771e31e41fc2370c007ef81fb607efc1fe00a0a41fe20a0a81fe307ff85f81d384bb07ee41fe826d07eac1a39078fc6d81eac47f078c5dc53ac1da62244be066f418f2066f01eae7761e21e31fb236a5cb63a04007ef01fb407f80282807f841d3f081af607c952b81e3d07c985841d6c53e07ca81c60076c8282240184007eec1fb307ef01fbd07efc28275711f7070981fb607f941eb407ca81fa807cb41c7c072c81c7542f07dc9db8192367c3ac1019f83307bb2d94e41072281ca413907eacd3e107ffd3d19943f69d201001fb807ec01fb907ee81fbb56e1f4077bd1c46567073f41b63068d8192007ecc1dfb07cec1f2a67907c9ddcc1f6f07dc1ee040c20a9
  | 27 => 0x10609c1ef50e807af5788197f5e05ea00c06f8c283307c9c19be5e90e85bf5e10028a60a3c428aa63c6365eab876429069772d2815ad077c01da906d841a7f077f989c1872067b01baa0669802e10c417640a8a5db74a042181bbe5e507c8819b1075b000a3b028a50a298af41da6120066e0197a07adc1eee07ad9d841978067f01c7a601979b42c91b042ea976d0a810bbdb4e93b0400a3a4024c40c113c06ee01e75068e819bbedb63190400a1e828720a1ec28e50a1f828e60a1fd8c0ad81ebc077f428ba0fe005432104b8d507f8828a306ecc2f828300a2ac1d7e078a4282807fac1df3682873076981b2307b81b077c01efe06f88192c074ac1f61101dad5fc067841b7f07ff1ce81b79209841bf606f8c64c1878158a56f41c72401b202b10a0ea976d8e81cb632190400a1d828e10a1e8287b06cac1b3306cc41b3a06fcc1c66073e81fe40028e006dec1b6a06dd5023d0028740a1d428bf0a1e0287962a06bbc1d3e0a2d01df70a1f8287f0609c1b7a6240a1841f6206dd01b69182d7b2e44241181afa101e3d26006be16b56ac00a1c828bd0a1d828be0a1dd8a0ab89e41df507888286c7220690a1f01de907bdc19250dcb438041d2306ef41d90420106ef81fbe073d08e10ca506c106fb01df3231009410304186d06ca41821066d8772f06a9019e9201ff407acc35a9074e17f96981b635a8ecbf94b0400a1b988bb72d9241197b81b605fb5af07190387f7244241b62c91b0400a1a028b30a1b028b40a1b57f81e3f077ac19b0301bb606bb819f4729069b01fb606bb01875db6e94b041e2fcb6e94b041eee07ae41b3b4225f60028650a19828670a2c028690a2c4286a5fb2a10a2943a440a1bc28700aa2ab4b92bb079901e2d069ec1ea20607c28322bc068c81eb806ed428a60a2d94dc1b6d07ab09d01fb3077d5c0a0fc1bae06bac8a01ce9069e95c8d988b41de95652b7789d54cd2fa172d0e81617d037214a012a05652be2740028620a0e828630a19028ad0a19828ae0a19c9f81fbe07fa01a660a1cc28a20e60779429c1fab0a1b01a3d07b8d306df0aa0d852d9dedcb769041df17f907ff89b9b0097647055b4d855801fe4165d0c86410a0e418f207b901db69874219041baa527641a041bab066e01fab3c1ce14000a0f028600a1857c81a63263a7cb63a055a0be028a10a1941a3600b6435041f2e3220b706090bd94f41e6f14196b57e07a9e132d8e8157b079bc98419322630777e8daeb84a04984197122e0dc8428054e400a0d828a10a0e88f5f8c1d220a181f94c9d84281732b91b06186e42c1a4cb73a050aa1868123b0028300a0c428320a1ec28340a1f0283526c07ba428700b407a8c1db30a0e9ea01d41d35276077e01ebe072d0b076a8a06798286107ac02871065b419ef0778019ab00a53240421f11f51f70a0b4287507c8c0
  | 28 => 0x106fc59b81da007b8deb01da21c286e081eb22700709d3077c0c8cf0028ec0a4d4293632607da81db40738c1a2966f4003725141073ed96504281079a01cfcfdc4109041a62b62c41b044f000a3a029300a4c41d295c1bff641ba907bfc1f650028e40a2f028e50a39c292f0a3a028e967a320674101be80a2fc28ee6d9e01ea4076f01de90c1bb90da8708041afc06db49881c6f07ef05ec2928076f81d780a1bc7801e290a2e4287a0028e20a398292e2fe06eb01b7f0a4a028ec06e801db90a3801f630699c1f3d07ea400a38428b90a38c292c0a394292d0a3999dcbf41ffb56067106fd15f01bfb0a2f01eb9078d01b370a1ac01d90c010768c1f2706da8197307eb8276a06df41d2406e85206fac1af6541bec0a1997b97e000a4a8292b0a3919d4bed9bc1bb4341ce6078fc1ea606bd41f780a1957dd7e57bd6bc1cee073c400a2f828b60a2fc28e00a4a428e20a4a99d0be8ca160a3f858828b906fe01da257929888807ad95078c4286807c801f25075cc1d750a184307cf81e3507a9498cbcc1ba8075e41de36a807a9d184bd86a5db93a0400a2f829270a4a01bf60c1f7506e801ea3072d7b72506410028ba0a2f028bd0a49428be0a49828bf6702f6060c81ef40769030a39028e66a463d32e43dedb941904d078e4b068d01cfd072c98f82e81ceb071073b44bc00a2e028ba0a48c28bc0a4919b81b7506e90a7713178dde41bb10028b90a2e829220a2ec29230a2f19b41e7706fc41d7b0a3881dbc63d23c081ef1072c18dddc10e9789c8800a2d828ae0a2dc28b80a2e429210a2e829220a2ed9b0bc81d700a1b81e7666a076b81bba57107cd828e2076ec1b6b077ec1f316a06650a0e41f7d439075ad8d98a9ff81c6906cd98bd7f46b01ea5076c41a3116e17312c52062c12d6a912e0028b50a48028b90a48428ba072f81bef102301e75669076e81baa23a06da81f350028b40a2b028ff0a2e01fee07ab01e2707cd01e2b079ec1b7eecb9419041ba80028b20a2a828b40a2d428fd0a2d828fe0a2dc1bec06ed88072ec1eec5f456d075d81ffb07307aa8025d0cc12003b6a14157c2bd072801963073881ffe0fb10c8641073cc1b7b072a18c98d000a2cb6e7b12c1b87ec4b041a240028ab0a2b428ae0a3d828af0a3dc28b0072d01ee563f0a2d41c7106e801a3106da01da2068bc1ef20028aa0a28828f6079e028a507bc428340028a90a2a828f40a2b428f50a2b81e2c0652f312d4028e90a2cc1aa40a3bc1be30ee0a2ec1df5076b82901fea0788c28767f607df41db607ca81b3307bc002a191810a2981e3807aa819b9068b49b828ef07aac1b65066a81bae060ec1eb00a3e4d941aaf069b81ee506ab01eed0d78c1b7d083816065f819a1060981ebe
  | 29 => 0x16b04ba0a2944075bc8060a0187f06a891cdd881d610c1d7b0a9064f6d97b12c14e50029350a68029390a4e81df9077a01ba94710c293f0a5841d686b00759c2967075a84075901d6d0a74e65a00029a007ad0c0029330a4d4297e0a4dc293806e9c1df75ee077993a11bc293d0a4fdab81d66064b8296500ec945041d67c65e43b0428c1d694e857c074e15ec00a4c029280a4c8297b0a4d0297c0a4d5b98db01df45eb0778c1c6a54286a181e4293a0a4ec293c0758d6bdb80706d981ee40636b30a5881ba907595aa42901e0289d07bdc1eb0075d1f981ba8075a05075897f1add1a1cec1d3a06ceb6bfa5a81074f41c2287b931a07fa4c4241075855e13895dc1928074d118139000a4c5ac4bd41d6f73673700292e0a5d8292f0a5dc29306e10a2c41bfd402936663069d9aec036e9cc17342f3462074f17d800a4a4292c0a5d0292d0a5d4292e365071781ded076f01de407707bdc2935069d01d3c06fec1c3b06cfc1ef306fa81be66b8fec941905a8c1a2306e801bf307bc400a49c28ff0a4a029290a4a829720a4ac29730a4b1af4d8c1f3e0a3886ac1fe933b0a18429210a59c29220a4c41f6a0a4cc1f3f5674fb0a4d828e60a4e002e191c12c28b05b807ed01eba062c56941ef006efae90c864167e0a5dc907a94ba0707a899ed6c41ff30688032a50e0106fbc02a504c1ba94109041eebedca419041b7986ca43a0400a3fc29210a5a829230a4917898b01e7d3350a4ac7d81d2356b06de17cc32190e015f106fa41ee70028fd0a3fc29200a5a029210a5a4292206dc41bf06730a49c29294ee5e00a4bc7d01d320a5ad3cd6953c97a4b981d2f0028fc0a3d028fe0a3fc29670a48029680a484ce01d25330070d9007cf81cf30699c28f70a498292806ee5ba071fc0a4b8f076cc2c96dc1913a4287f5f807efa0ca506c15be5fa4ef5770a4b032a0ca011f1edb9219055dc1c6b074b98ef6a390ec10a5a81d2a2bb2e10cb65280429654ec4e80028f60a3b828f70a3e028f90a58428fa0a58828fb6ac332076d01f38077801f30070c0a0a4881dba076ac1bb3073bc1dad259e4372e0a0167a6c28783fc0690749d94e506c107aec1997819ed4fd8d98e0607ed2a2d94a8142f06bdc2a084201074981eba82b631a05e9d8c6502c10028ef0a39c28f00a3c8293a0a3cc293b0a3d0cac282906eb01dad079bc1ee7099c81bf5076cc1b25071d867ac7ae0028f06a45a87af068d800a3b428e50a3bc29380a3c429396a37a60a09d7e01ee506f9897ae0028ec0a39028ed0a3b828f00a4e1a88292c1700640a39c960f630581ee40630a1d81bf4071e81f331ac06aa8206ea5e9485f77ad06f9400a3ac28e30a3b028ed0a4d829376a13270a4ac1daf5a607cb42825070941a33
  | 30 => 0x41f7a1252f50ad0a3f430638028e80a2075a819aa073a0e9c1ef0073b3b6d9064166d581fbe43d073891e81aa9071fc00a78c297c077f01bad3601320029780a5e429e20a5ec29e30a5f1cb4ecd70610ff242b029a3076d8292e071a41da16e406eec1f2707dd81bad06e95bc1a077ec2971070e0ce97d01efb33f06eb1d6190e81079069c6ea3a5ac1079e81f3f6696f006ff023bb16e065a41bfb073945b192a95a466a750a8293406fb19ad080e9800a5d429770a5e029e00a5e4ec01e325af5290a6d02a41c6606ee3b2594e417a406ea1e94297f06ea41f3bba8c96b04cd0207f951edaf92904b4480f901bf80029750a5d9c9ceb41c636be178ec6f94b04297c07dbc1ba66e906d8c1cba073810915fc1be742500296f0a59c29700a5c429ba0a5cc29bb0a5d023d90a6bc2907072a4b073b01f67077cc28bd074fc1f36070cc2d41db200296e0a5bc29700a6e429720a6e829737243aa62946d42f3b407ec05943d43d8297a07bc41dad06cacdd429257fe07bf81a211429680658432d90e010700828bb077c4cd481664a5661450edbf569d798da0594d9d200296d0a6dc29b8722070f41cba0a6b0285906e42c10648c1ca506588de0e8d28c3d1abc00a5b04811ac18b43300029690a5a829b40a5b429b50a5b85e41f930f10a5d01c6f06cdc2920ecb6549041ef80a5882330077b01c6807a8c28b6072c41b35141bed0029b30a5b1bf6597a52c107b12147e069d9bd81caf5220c00a594293d0a59829670a5a029b00a5a429b10a5a9bece841f7c5fe078a42f41fa70ed06ac028ae0a5c53e81ee8074f01b330a3f0193707bd419641260a4fc1c22076a049dddc1c64070e819f806f85bd5aa44a01d785212e006ef802a1d5810a39c1cad069d01c6432c0c1beb37c0863208043b03b4037e0756e50f70f91e106af41a6e0fb0029610a58829630a59029ac0a59429ad0a59819610a08419f5064b4b06bd429a142b0760a5ac296d065881b65065c419f4772076b40190c981075fc1c7a0a5c828ae5e60eb0a3bc1b750779019650730a6b81d7806f9c1ee43283220fa63453647c064c825f9075e41b2e075a000a58429aa0a58c29646f537b0a2b428fe0ed00b8735044d4193211da41b2c4761376ee87cb43a056d95dc4d4ce0029cc90133600293c0a4f4293e0a698293f0a69c29606f100feda2041da507ff11c92bc1d6406dcc9b8282c073d6a32d0e810a1944c83b4297a4ee4f0064d3197a52c10029370a4bc29380a4e829a20a4ec29a30a4f1bb4dccdac1f790a1c41aeb0a5dd106c0a4c829610a58829633b5077b028e10a5e01dea70d0a5a41efc075a96d9b9ce06db4196706ec01d6c
  | 31 => 0x400a8ac7ce4cb0c6c1237dbfec9a0400a6f429be0a6fc29e00a8a029e10a8a429e23f91429fd0f20620a79c29e80a7a41e280a1fc29ef064fc29ec0a5f029ed0a7b828fe0a2bc286b0a0a90cc1ffa0a1c50d02a2e0a8881bf1096cd9f938c29742800a8a0032995010a8a032950a0107ef000a6e429b10a6e829bb0a6f02a240a6f42a250a6f8fd5dc030a7e43b9e07ff029e50789019ec0a1ec1f360a7a429ea37707fd8cf81d650a1f02a2a0a7f82a2b09ab41efa6ac34db000a6e429ba0a6ec2a246794be07fbc296f0a5c41ff0159856ad6a800a6dc29af0a6e029b90a6e82a220a6ec2a230a6f1db4fcc1fee0a2848ec29f77029e10a78c1fef0a28d2a81ffc0a1e41e220a7a5cc01ff40a5d880a8a0a3750a8a41d631429fc4bdfe96539059dcde403fae5410a5b1887a55086415b15a70a8896998f000a6cc29ab0a6d029b50a6d829fe0a6dc29ff0a6e0fbdb80dc428b606d9c28750a1f40372a0016a70a1f97b029bc0a6f429be076d81d3e07bc02971076edaa029e40a7dc1fe65a807c881efa067be9ee5528107ea01e220a7fc29680a58000a6c429b30a6d029b53ec00eb96205c948cc29ef0a6ec1deb0a1c419e207284296e0708c1c2407fb01c260830a88400a6b829a60a6c029b10a7e429b20a6cc1f630a1c428f707fc429ba07dd8db0286f66063a2f332134f0029ad0a69429ae0a6bc29b00a7e029b10a7e429b276307e91ae829ed0e24829690a1bc29b707fc029b9076c419e0077b18a4296c0a6f829bf63f62b5a307eb1fa41fea0a2fd39429fe0a7e9be877263ee07ed4a07ed065f907bf4bf98e5c8c989c9c037195813ad54ca63a05532a4e81ba6321904bf41c2107ee850029a80a68029aa0a6ac29f30a6b029ad67c07fac29b462e07c94d98cb8cb41fb967b1000a69c29a80a6a429aa0a7c829ab0a6b1cf41af807ef8296322b6b40a79c1fe40a6cc1fbf077982869066e81dab43c073fc2966109e036150a0107eb41d3906fedbfdbf0d90cb01ef632b5f267a62c67907edeea18c6410029a40a5f029a50a69829a70a7bc29a80a7c029a973a3e007ffc1ea936206ea0907e981fe70a6c0286e07c858c261d50a410a7a18d58b4297f2f60dc754805d32a4e8175ca93a040371d0810d7532804ce0035d950107b9800a5f0297d0a5f8297f0a79c29a00a685cc8ee01982c4206cc049029a60a6a01dbb5670a198293707bdc283e0a6f429ae0a5d81f7236407c817e0293b0a6b4292b07f069dd033e5fa57207dec1fb91c86704b40a7a81ee907d997a11bc29ee0708ceb5bd5bc8ce8edc1c22073b109d6ac1bf343100297b0a5f0297d0a5f829e60a5fc29e70a680edc1fbd0650a6ec2c056c1b2f0a69829a707bf81cb5076e818e307cf429bc07cac29750076434041f42ec1a2d
  | 32 => 0x42a310a8c9f8d1a4297d0718c1ba87740cb6428041a41901cfe07d8019e021606fe959029af0a189a811c9dc02879643b91b04a8697590a810a0d18ae4c681d64e93b043f000a89c2a280a8a42a720a8ac2a2c7bd4631a3082a6713c0ac06b0a9b41c3d4c7b8a8429ad070981cf90a8e040a6b01bf553f4bf67b46d76b0a6ac19a5066fd1d51e000a8982a270a8a9ef06882a6613b0ab06a0a9b1230a1ed2a0a8fed6a0420c00a8982a280a8a5180286d0a9d428eb0a18419a2073d91a81bf2002a240a8942a260a9b82a6f0a8a1ee56982a631380829a90709c1c22073d42a340a38c29a806db81bf153b4bb07fe8bd11a5d9c29a70668419bb4714740029fa0a88c2a240a8942a6d0a8982a277b843e079e517760a8b8293200964270429a40659cc0d9d519d5a01939065fc19b96f423d0a99818726f54f6070cc1c3a0a3b54e498cff41ca7a4d652a0400a8882a6a0a88c2a2443b63a0728c1bed382528060a81e29078a01c38070c42a640a0cc1ffc2a2071841c6423b5300029fe0a8802a210a8882a2343a06fdcd0a8a02a2a070dc2a30070c02a63065f01ffb4642a1072881c630a4fc1c3e0029fd0a7f829ff0a8802a680a8842a224390618950fa8728041df32c42020a8982a280a0e41838078a49d82a2e0a9b4292c0a5fc19621c1c2e0a984197a07fe51889fd8dc1ca006fa81ee6070f81c610a4f549418270a0c08e01c3c52d0029fb0a7f029fd0a7f829ff0a8810dc03b2e4c1240190c9014e0142a230a8941949cc02e58881a8fe96a042a29060f0f0a0d018330a9a029270a5e8193decb9219041c280a8ec1974201ff343c279071e81be4070ec2937060841c365a50029f50a7d829f70a7e029f90a98429fa431060721077b01f78142a200a8842a3b0a2f02a3a2f0061981a280a0f9ad8297a06fd01c2b3b8068b82a25060e81c2e4ad06d8037bd39076126f06f8cf50f99c8293194a810029f50a7d82a3e0a8fc28402e59081063e41b787e306dbd5060e000a7c429f20a7cc29f40a7d42a3d0a7d9e9d0b403ae58014f66dbf0b901e3b07dcc2a360a7e829fceb642190419a30a78c1f237610a88440a0942972769062e9ac029a60a5d1c0a7941bee0a3854955914e818b05e1076895841b3a7687fa0c1f41a2d26773bdafec9a0418e0062e81c2e0029ed0a7c41caa77c7681f50029ec0a7b429ee0a7bc29f00a8e029f14280a8f42e590a016f7581f6e0a8c429f70a0a01effe964319041bee0fa8758041cbb0a7e8296c0a5d428a906cd12841fab18eb0182f06d9051c1e2a3f25a81dcbfe9b0403fb25c106ed1cc898000a8c41cc1a23208f400a79029e60a8bc29e80a8c01b6123906da83dc1b680728400a796a3f71a816e5061fa97190a81
  | 33 => 0x107988c27d0a7c41c6a06ef41d3d0a9f08c9f0a7c1af168d48c1a0ab1ebc29ef067a41a234b94bc002a6a0a9ac2a6c0aad42a6e0a9bc1820073942aaa17f0ef4c1fed0ae082a7517d07607984b0aac029f0071a41bbc074f02a7b749f08c429ef6bb5a25220a280aadeb829ee067f81a224b8067a019d2ec00a9a42a6a0a9ac2a6d0aad42a6e4a50a1a018a5073902aa917e0ee481fec0ad0a2982a730a9d4297917c07ad01d4a0aabc2aba0a9ec1ea8067ac28312428712302be066d828bc0a0cc02d94c411419be363068dc021908810aac0287d63d0a2d029390a898287c0c1872079bc1e713a0072b84e41ea0072a41caf54aa01cac2a20a7faa32d52815800a9982a677fb57d070cdfd52adaf98841caa0a7f150b25d6002a640a9982a670aabc2a680aac02a697fa4a0065f029ea0a3b01cbf0c1b37009432204282b0a0b45d81bae070c55ec282316b6fc4a97f343f069067857fd10aaa018b4073a41c75064062a14e1f002aad0a9982a677f847e7af072981c7b7bb0a3c028af6ac0a3d8a8c2aa70678000a9842a620a9942a660a50aa845d83982a6b0a9b42a2e079f41ea0072d81d337bb072e02860793d82869072a000a9802a620a98c2aab0a9902aac0a9951f1fdc1f656b4071f41fe306c073f42a6c3e50aa985cc1a732b50c2070b88074c81cb8072d18e01c760a1f42f028bb0a0dc286707cec2871002a370a9882aaa0a9911eddf01b6e060c02aa47f0077ac1baa071e000a8f82a360a8fc2a600a9842aa90a9882aaa0a98dfd11e8ce5ac81c7b077a41f6307aa41cfb07f842a6a07e8c5c42a32067c81e7d0a78428747b81840a4c02063ec1c6206ec01d30063f428fe5ea06ea55d8ab5fbde8828353292b606ee4ad4ad000a8f82a3f0a9851e41c736b1071e81de810287a142aaecb6531905a9029f307ab42a3207cdc00a8ec2a3d7f107ad819f82a87b6077b1ed000aa99fc15d93b428317b32a97b5002a397ef6a306cf1ec800a8e02a390a8f02aa40a8f51d05adf9c2a7816d0bd07eec1f02a620a991ab41ea3064078bc2a7e5ad0a9a9dacac9230ccc19ec0a1b8b0a4a828750aaa47673072f01c2600dcb64041f21560061881e610a1ac32ba0a0b81ea8068c829ee0668fb1950e41079b97b400a8d42a390a8e81faf006432504be01c76071e42a3e0a98029f50a99819a1066a8499597fa4c8241002a320a8cc2a340a9f42a360a8dd1b9a991e0293e16732d0a8f02a3e07fe8287f0a99028a50a19c197f0a9ed8a029f153b5644a4071dc29e907f542b91b0772fa56c1a7cb54a0400a8c02a320a8cc1c32074801bfc6a24740a1ec4063b800a8b42a250a8b82a2f
  | 34 => 0x41f3b06085fe81820002aa50aa9c2aa80abc02aa90abc4183b06bd8193e084cdec01c29075982873075f81c2b065981e6b4419ed002aa40aa942aa60aa9c2aef0aaa02af00aaa4183a4e00a5901af406bd4193d06ae04c9ebc2ab0072a01fa92b5075f41ab7065941cf82c4081c76066d82a3b0a7e81abc3c1cbd06fbc00aa8c2a7b0aa942aa60aa9c2af406bd1cf040a39819721af060c802e608811000aa842a790aa902aa6060dc1832078d01bec7fa07aadfdc1fbf061d000a9e019360a8b0283407de000aa882aa30aa912ec183606bc0bdc1f7a3370862108041abc07aad7c002a1c9010a206091ff46b01ff0829431a041aef368a86fe4b0400a9e82a720a9f02a7d0a9f82ae60a9fc18304b6065c41aeb061d41ee54ae73507efcb8579429fd064ed9b01e2d5ec06f95fcc1ab8062941ea41b8072cdfc01fb80789988cdcc2abf07cbc1ba9377082aeb0a89819692f2060a400a9e42a7a0a9f02a7d0ab942a7e4b5071acdd01aea06ab449c2aa30aa942a30073a4aa82aab0a9bc1d3a06590bc5f942b0196b065941eb1002a780a9c02a790a9e82a7b0ab8c2a7c0ab902a7d060b92d01ffb0bc2829c2ab81ad0fd0a7842aa20aa902abe061cc193106df7b2590e41067f01ee206aac28c2aa906aa8bc5e8829e1141962075c01f7c064e01fbc7f92ec0a7e829e50c1d380a4dc1ceb071ec1a7c071a42a2e081e2a5e906f89fc01ab5062881cb021fb41e236200aaf01bfc0a9ac2a6d2ef7e30aa065a4196307abc00a9d82a780a9e82ae20a9ec182c4b206b98192f07b842aa27a106aa41d6f064dc182766806ab828ac062ec1a2a0a4002a760a9dc2a780ab802ae10a9e92c429e5072ac182c06fe42b41d67074e41bfb062ec1be006fac2e01826133fec32090400a9cc2a6b0a9d02a750a9d82abe0a9dc2abf0a9e018294af07fb5ee88e8186e064b01dad07af82882a7d1fd77e067d41b7806ba02a6007e8c1e63075b040a7d829e1064d01bbe5ab2e87b746f0c1c6506de429ff069e0293a065b01c770ab06e882933070c81bc18b90a0d41bee0af06ad64ec3b0400a9c42a720aaf02a750aaf42a760609d2b42a280a7d81dab07af01aa507fac1ae10a9ec1c70074d419f30a8f81ca70a0e42a32074c8192706aa4196a0a29c18b606eb81a2506d07b0638819a97c1c959800a9c42abc0a9d52b01d62072d01ca906b801a75072981c62074c42a2706aa000a9bc2a700a9c42aba0a9cc2a74060941d2c07fc82cc50aabc6903d180a9ec2ab522506df1023617b5b61f9081ce7078801eb27e8079e5fa81cb12a2002a700aae42a720a9cd2a8aecbbca842a7a82b931a06a2e4ca8117b002a6b0a9b02a6d0aad82a6f0a9c018214a707398207fb82bc2aab1a00f0502a7617e072842ab1077
  | 35 => 0x41cee0a2b828220acdc60a0c81cbb26b10d94330d8c28fb0a4cc28fc06df81937084c44804952ddfc43cc0061ed7f43bc3853846e43996e80520072c81be606dc000acbc18790a1b5e90a0065423043b17e87b86d818720cbacbec51000ab882ae40ab942b2d0ab9818774fd0a99c28fc06ded3d42aec0a3f828a92f30acc8506f8c7b41caf066f41d41d20ad4c68106db8994cfc1b757a10a4ed7e03a818701b42f92e9b54c93b0436d50a01002abe0aafc2ae10aca42ae2061cd3e5de0297d0738428fa0a2942b2e10333a0a3c8292a0a3cc1b75064ba92e4ca812f14b85f41270f60fb4ad7e70e9002abd0aafc2b270ab813dddd16f0c884981cf50f50a3c43e92b01b737e6064b03a000aaf02b260a191ded6ec2bc00aae42ab10aae82abb0aaf02abd0ac942abe4f50620abe47b84f8406ee428fc077cd4e02879536079d1d650ca810a2981d819ea0abf81b2b07b89c0bd072f01ff25fb0768879de7731eb1e4072988816fd71e57593a41e91e807bb17d018fe723075fbf10c4241002ab60aab82ab70aae02ab90aae82abb4f2061b5f0abd87ac4ec28f9481d73087a4183d060d8e9c28ae0a0a41ff433d06ca5a0bb6f60a2bc795c0a5e0e89dc5b1e25400aad42aad0aad82ab70aae02b200aae42aba061ad3c41e686f90abd47a84e8d0a7f828f80ab84182e06ba01c200a3f82b260a5d9d9c1da707afc1cee0a5f1dd41ff30a2d41eb9301d292c29770a9d1cf470ac9c29783e84284733fd7610a0c8fea132a4e814200a688371d0a0100dc75204d984c8fcc35d0ca01d7ec84a0400aabc2aa70aac42ab20aacc2afb0aad01d2307c9829f80aae42abb0a1c430a5c02ae1060a428adba6421904ea9cf0fcdce400aab42aa50aabc2ab00aac42ab20a3c02ab973f7ff0a1f0fe8e99ce4282a86ca94a04297a002aaf0aac139c1ce107e8c60a1e82ab77fd002aaa0aa882aad0abd42aae0abd82aaf0618139829e406fd41e3d0a3cc1d670aad81d7c0608c2971075e0182006094e98e8c1ff20a1bc2a360abf10c028a107fadccdbd81f6e060f9fe9fd800aaa42aa10aaa82aac0abd02aad0aab8183f4e5078f02ae91be0aacc2ab50608819bb06fd02abb076c9fec1d7b07388d9c40a5ac2a687310fc0dffd19c1ff1078d42aee3a57fd0abc9cbfae990e417316f4002aa70a9fc2aa80aaa42aaa0abc82aab0abcc2aac4e30a8d42af90ab9c6f04b02ab10a3a82ab30abb41aba0aae5ce5fe4cf19fc1cfb0608449028690a1f828a50a5b828ae3a33f87330fc4a80fe0fd3fb0ff0a2e01cff123002aa60a9f82af10aaa93881f6a07eac1d63060e81e32060d42aeb7f6
  | 36 => 0x4ccc197832d002b260ac9c2b280aca42b2a0adc82b2b5620a3b82b660a280da189c29f00a5e41cf30a3c01e600a3fc1c28062a41d3c6e233f0a9d0ab01cea06efc1bbd070fc506888ca41977079883d0af4cbccd0cc000ac942b260ac9c2b280aca42b710aca9584e90287f282b651aa06d0a3f81e3f653910b054e0eac5a15a81aa31060749c28ec074e82b750a5dc28ee07794c6e0079801de1070d8293a2aa0709909d4c28184b632a041bb9002b210ac882b250adb42b26071c81d20402b670a1ec2aa6092c01dbe3250789c2929074a16f8a941864002b6c06dd41cf20aab000ac802b2453b00b6545072d9486410aa881d33073f000abf02afd0abf82aff0ac802b680ac8418b20a6f028760acf08c46841901d20078d94c0b073fc90a3905802b6d0a5bc6201c676342818ac0a3d419b210e8c1b30070b82932076e41f3f06ac0df4306f9994ee46c1069e958400abf02afd2240a2901c6522d5fb06ff1706e9cde41bb10729c00abf42b650abf829660a48c2b240a4b82922469ed952816e9002af70abe02af90ad882afb0ad8c2afc062b54cc192207bfc1f21061901d3b074c01af70a5fc1f620c2b210ac8c1dea074e59c018700a6941b3f0a5901af85e1069e42b290ab918f81f64301a710a6ac1d6f06cbc2a380acf01b6707cbc2b65061c87a5bb7b24c82410e40aad41be007cbc1a7533153c0b1070bd0bc00abd42af80abe42b610abe94c4fa42a7b0abfc20a2f42ae2066ac3068f41c60068fc1d2e4bb06cb82b3a002af6062a9eb819b563f002af30abd02af60abdc2b3f0abe14bdda01e2d07cf949e1dad92c106ccc286c102afc0abf42afe06095b901cfa0a9d41b62076c4032591c1067a82abe0ad882881ce30aaa01b290a49c193606a941c2e061941b7f065883c427fd12d064dc193e6e206df800acec18a6628313b0283c3255400abbc2b3a0abcc2b3b0abd018a5076b0a0a5dc2afb077881d316685b96366e00a0ec1d6727436e0c1872069b81bb9fdc931904c841e7f061a41867002aed0abbc2af10abc94a5e9988c1a67181f3a00b6547042af60abe0ccc60a4d420abf819310a8b41b340a4e41b250a6f82b3a0a4842b311396e2070942a02f42aab4250a7002aeb0abb42aef0acdc2af05270f5081f36069b42af50abdc6fc1d24142afd32606ccc1b240a8b02b300ace41c246e14240aaa829800abac2aee0acd82aef0628149829aa06e918886073b8187a064ec28b2a7db64a041ba10a3f828ff0a4d800aba82aec0acd02aed5241334ae5fe0abd04882b2d064e6a1ae56c106c802af7064b15fc4992e1fc83d000ab982ae80aba42b310aba82b320abad4881ef00a08c1a83adc981da307ca43fc1ba04fa0a9b02af11f557e
  | 37 => 0x41cba075d45d82ae2074f85dc2b700ab901c735f7060802a260abad4941c6a17d0fdb858045e05e81e64077ec00acf42b3e0acfc2b600ad842ba9063cd5e42b7d2721e20a506214d07cd19d41ca857107580292506fdd8ac18ed5391a10aeb829b07b6075cc1dfe0a4d01dfa07cd8b88ef8ef0cf90074c16bc29b263e269070fc18e036a37637707f2310c206fac19ae360367366002ba80a4f81c7506fc400acfc2b6057707e0ad9cd92a2d50a8107b269002b390ace82b3b0acf02b3d0ae942b3e063bd5d41caa067d81d3d074e05c42b6a0619890a2cc9b86f8285e074d01c39759210a042abd0a7e8183807cbd9c01ca30abec58819ccf498018e8061f14d0182c0adf8db0297d3b408292f077e41cf7067e0af41df51829a53b70a4e8296e0a4ec1c312b75f50a5801e3e53a6396375395fa537002b370ace02b390ace82ba20acec2b3c063b55cc1de6072c9da02a210619070a2c42abc00dca87049ac6ec1f8ca02b626fc07cb59b818e6061e94c97c9690daa96e4ca81072c428a137110ae81df20c1f2e336076942938098d98d17e4de57dc296b071c80078e890a4f0add7c4ad8ac4ad400accc2b340acd42b3756f0a7e819a4077c02ab80709c28ad0a5f01c67525370634332078e4cf8293b337002b7e56e072dc1c380a7e400acc42b320acd02b350adf42b3656d086d81e5606e881df20600759c2b77074c120aad800acc02b310acc82b330adec2b340adf02b35063981ded0a2a82b702651b5078541c7b07dcd9a02929079a95917f818e0061d14b0edc5d02aef3647a95ec3028a20abcc300b92150418230c5002b2f0accd5a91076d02ab3075901d2d002b2f0acc02b780acc42b790acc95a4297a074fc28fb5610799d50ace429620a4dc29b30adc82b7e5ea6373aa076bc2a7b074c01ea562e073c41d31165341e332aa073c04dccb81ceb2ae079f616d0ca81070c01ca73682ae2af002b2b0acb02b2d0acbc2b770acc159c1c3d0a58419700a7dc28a50adac9806c01cd0074981c3c0a4901e651353303b2182071f01d2a62c079d17cc3101ca636f2fd002b2b0acb02b760acbd5981c2c281e30071ec1d29070a81c6132b0aad82932074a0292d32e0749d4a8cd4197b336330002b290ac842b2b0acb42b750acb959418360a28c1d280ac901d240a898cb8362a5f109798d9cc954a13ecb9cc9c197a079e52994ad4a800adcc2b2c0acb41ae0070f01ef83b90a9d81be1073b000aca02b290adc82b730acb158c1c29071e01d2b074987078b41c27070f81d2c328079dc2ab3074901ce50a4bc1cea0a4a81923527
  | 38 => 0x5edc297922e09dc41c2d0668c19ed3b51e357c0dae041eb147b000adfc2ba20ae8c2beb064d4197e22d1e21bbfec65390469c1be4b87ec6b04fb83fae12015781e86b41e7002b7c064c4ab81c7d06dec1aaf070a0fb5db0f88192a079c0fcd5dcfc8fb000ade82b720adf42b7e842931b041cb60a6f002e61081078b41c7a002b780af8d6cc1c25070b909d4428106eec18aa002b750add82b770ade02be00ade42be10ade8192b5b10aed4aa87e82f42ba107abd6a42906e42bbb4110a1e9fa41f202d3e81af4078c8a841c77079ec70c1dc20a7c02a3c0a5c828704663f807ca01ce00649018ee0799cf9029b2063c0297c077b429a61f1002b750addc2be00ade56c02af972d075cc1abc076a9194296b002b730adac2b740add82b770aefc2b78064a56bc1b7306ed01fbe078c028fd0aaf02b7f0abd8cd01ba60779c40729429a9076b01cbe7650649018f2464642930b05d0a4c6c1070a019e206ff81aa57623b83e3064801e663e956d3e83e2002b700ada02b730add02b75064996b01efc078b41daa0adf02bb5078f8edc296d062f1184efc1f23063ac18e9002b6f0adc02b720adcc2bbb0add16ac6941ab96e8071e81f81ab77600f307bd81b23063b91809f829660a6960ad906810a8b81da8641930b041d71654931b041d6f0abfc00adac2b630adb02b6d0adb82bb60adbc2bb70adc169c1a24071c01922061d95fc60a1c02ab40aad41e640828b0063b42b220abb82ab9681d3d06c06ad41b7006acc1d6f063f02a2b0a4b41e2c1a707bc8e071d800ada82b620adac2bb50adb82bb60adbd6981c701f80a1bc2b760abbc437b0a2bc1b7d075a42aed076801e2b083063e41a31002b6c0aed02b6e5a50aeb91901ba2069c01da2064e81cb4063e800ada02b6b0adb02bb40adb5691ef41b7c082b74067f81bf60aeb518c1b7b06e8418bc066b41da1168072cc18f91a4066b819b573906fd400ad9c2b6b0adb01d81cec0a1ec1ab106cd9ce0297d0768400ad982b680ada818fc0689c9e41e3f0788c1a220789400ad942b660ad9c2b680aec02b690aec42b6a063ed6841a82ba527a1ea0ad1c2b6f0adc02b7106de15e41970078dc1f6f062c81da9075f81d6f0addc6a56ec2964075a01d7b0769c18be0a7cc29b22380aa996f02bb60aed41e265280a7e41d790a5b42baa1aa076b1ced7e82b24076f19b81dba06380de020a59c1d7f077ac19d6ac1ae4002b650ada02bb05a00abed99daf4fd41d770670a5b41cf1075d41dac0a5b88d81bfe2382829b63b2d6812f13a353e675dafec5a054f3153a4ec1a7c542a0400acfc2b600ad842b620aea82b630aeac2b6457b7b40adfc9d079029c28b90c1901e79072a95cc1b86a8186b56c0a48548868c2ba50a1bc1ee6
  | 39 => 0x1db9ec5b04b2f0067d190e546c106aa41c360a7a8bb019630a08d8c6542c12efdc9fe5b076db94ec1fe531090400aecc2bbc0b0982bbf0b09c2be05f7301c69072ec2a63072f01c2037e075b82838073b41c6e241c72070901c660043202045065cb87519061d6e46c12eb437edb9519041b32071a000aee32d944241651b90b041b336b3002bb30aed02bfe0aedc2bff0aee040a84308041ce3072c82a3b072cc1a62071981d655b90698419ee2e5437520a050c11c400aec02bb10aec82bb30afec2bb40aff02bb55ec0afc0b948d43e1c082bbc07ba81ef406ad9fd029600adac28fc43706aa82be00a79819f5077a42b35668076bd00a4a82978073b42a23070f8c06ab000aebc2ba70aec02bb10aec82bfa0aecc2bfb0aed019655eb0afbcb908d03ddb0aeec1ef306ad5fcc293f0ada81be206aa42bbf0a79419f4077a02b340ada199c6ac1dae0bc0779428263c1bbf0a4a429776f60abf42a220a5e4b286e5b9c18a3064fd6ac2a7b181e70079b0196e430101c3d06880206aacec8288facfc42a8ee1ac0cd0ee4ec0ef000aebc2bb00afe82bb35f40accc1ee806cb41dad071e02edd9d0b4ccc1eea0863108042b0ccc00ae902bad0aeb82bf70aec02bf80aec41962073a4dbc1a6f07cdc2a3407b982b630a7fc1c64433067c41de52bf06e2e1077f01c664a01a86e4086d8193c5a80718c306aa01ce53e842b5f207ba01d7a0ab0b066a768002baf0afdc1c640a9075bc2a10a800aeac2bac0aeb42bf50aeb82bf60aebc2a6a0a8c8407bb87d41dae2bf0aee81cbc0a78029720adb41c62061f81c6406ef82a76065a50ac3071841c630a8873c91b04298ea800aea81c35071c81ce106c9d7b800aea02bf20afcd78c1c35067e01ba70a8bc6a01aa306ea19f05d400ae982ba70aea02baa0afc82bab5e26bf1f1062c91e81f7d0acac2bb1076942cc1dbc0a5b8ee15a42901c3e068f01c3d067dccac1c3306a89095ddc19a51079c1e630e31e01e5577062c46cc00ae942ba70aea42bf10aea97841f7c0acac2bb00b2076ec296d3b77fa1019f20c1e620729cfcc21f04795681bf070f47915d819f6062c06c800ae942ba60ae9c2bef0aea02bf00aea42a2c0a6f02b296a55ea401da37730770aa07ba0296c775076f41a3a0bb002bef5bf06edc8c41ce5070ec1a3907ccc1e641e6067d02d0fec18af002ba20afb42ba60afb82ba75be0a3b81ebc0a3f01de47f70a5e42bae429072fc297b062d419ef067cc2f42cc1a3b2301ed1e51ee1471800ae842b790ae8c2ba40afb02ba50afb42ba6064dd6f41938073b5fd41fec07de01b200ae076dc2bac0a399bb0ecddcd1c81920064c829780ac910a21d64c6c1287067c46078d41e3d
  | 40 => 0x1074c42ab90aae81d32072841db4071c41ef2077901c730b1c81bfd073801a75064edc5309041a630a3c01c01af1002c320b1e81a60237076d02a71002c2f0b0c02c310b1e42c320b1e82c33067901fc1d03074b82c390aad81d2f0a991ec4d842ab8077841f72069e418650e9edc6519041e620a4842b7b002c240b0b42c2f0b1dc2c300b1e02c3166807d072e81c950b0e02a6206c9820acc01d81b02c250a2a42ae4068fc29207a50ade828360a4841e6106bd41b41a42a36002c2b0b0b02c2e0b1d82c2f0b1dc2c3007c0abf58fc1f6f0b0d41d2b0b0dc2ab3074b028bd076f81bf50a9a05945079f832194e01748653a044082c6a0acd41cb906ebc1ba4002c290b0a82c2b0b1cc2c2c0b1d02c2d0790a8a98f04ac1d280aac01d29070d4e076ec1bfd0add82a65070d82a2f51572906fd800b09c2c280b1c82c2b0b1cc2c2c07807b901c77071a41c610a1c02bbe0add41c25070d400b09c2c280b1c42c2a0b1c82c2b066f01dd2942c3206fe572c2c670aef41e60342b3200b5435049c81b74070fc2876a8db64a041b6e72a071d13d41971063e2a12e4ec1065f03610ca01065f763ad928174506e80032d94c16019afec6f95b0509b63b19281074d800aff42bff0b0842c690b0881bbe12c7231ee0b0a01cf47f86fe1b86e10aef018f2063cc00aff42bfe0affc2c670b0802c680b0841b43fd8c01cfc0aa901cfd070a432d94e01075f81dae0ada430a8e01bef070a41be91dbf000afec2bfe0aec41e342674400afe42bfa0aff02c640aff42c650aff81a81e2e62d128073e41cfa06fb82b670b0fc1dac06fbc2b250a8d81bf00b0e81c2706fc400afe02bf90afe82bfb0b18c2bfc0b1902bfd069531072bc32a10a0162b747073dc2c23073e02a2d074a01daa07cec2bf10a8d0aac1e2ca8b643a042b640a3a81c240a1cc1802ae80ac882c3706fbba595064106fcdbd81eb206f8c247406fa01be906fb01beb002bf50afdc2c3f0afe02c600afe41941da162883b642a056881cf3073d01be9327540a041da50a8bc00afc82c3c0afd42c3d0afd98b41881c3a071fd7073c42bfd073c82a270a9dc1b7c076902b3f3d4cae46c10749e90ae46c11029f90ee1314ec1779068841c30382837002bed0afbc2bf00b0e02bf10b0e42bf20668d8a5e071ed30fc06ec01c360a9d42a230b0cc1c7807cc61d2d4ec1242a2106dc81c7d06e97a54c86416f1db6e95b0418f7122063a8197a5f407aff2dba56c106da11986e818b7a4cb53a06132d4e8106dd8ec76bad9281063a3adbe56c1002be50af982c2f0afa02c300afa588156f93840a0fdbe828710afc02a6c182a7c067dc19672f00af882ae006cb83070e8bcc28272f41c82400aeec2be40af942be60b0b82be70b0bc2be85ff518a428b8077e11881f27070b0a0afbc2a6b0a1c01b3e075c02abf071d02bbc06cb6a2d90a810af80283d732
  | 41 => 0x10abec193e4ef0abfc2882c6067a065c99ec2b01bff0ab002c6f0b19c2c700b1c42c720b2e82c730b2ec2c746ab0e00aa982a6a0b0a82c6a075bc2c7a0abdc2af8075c02aa70b1a42af90788818e40a6d82c2906aac2b7f0afc81bb537707a841e6f0b1fc2c2f0fca748042b30065b818e50abe4197b0a7f1dd018720a4681cfd6400b1b42c650b1b82c6f0b1c02cb80b1c42cb90b1c82f81da60aa902c2806ac42c780abd42aa56330ac942a6a0abdd3b14f82dd7942c27073f81be806fcc2aba67b0b1f42c2d631002c6c0b1b42c6e0b1bc2cb70b1c02c7117b7c30b1d81a7d0b2c801d90c8107a8028fd0aab41cfe07abc8942af00ac8c1da46dd07ed4df828ae46c0b50640acf42cac0addc00b1b42cb50b1b82c6f7420b1d82aac0b1901cb357a07eb82e01cfd002c6b0b1b02cb40b2d5a942e9c0abc41aad070b01cf4301cfa07f09ca9abc4076898ec1aba002c680b2cc2c6c0b2d02c6d6a40b906f9c1caa0adac5dc4072e01d3b076d02cae12307c94dc0207a841e7a0aad42cad06fb81da106f8d39c00b1a02cb20b2cc19fd0b8072a41f41aab142aef072dc1cf20abc41fc286007cf019f7002c660b19c2c680b2c42c6a0b2c82c6b067f1a882dc8ddab1db02c700b1c42aee0abbc1dc1eec075fc19730abc01fc2cab079981e780b1d81e7f065982c2647a0d98819a877e0a4c82aad0a4e9ab400b1942c660b19c2c680b2c02c690b2c42c6a067eda842d81fa9062a429f527b0b0801ca707b602c6f0abb42aee0b1d42c29079f82bfd072d5dac1aa9541a24065c81cf00c196506f902c252366ab076075f81eeba7cb53a041ab563607d47866006699df029300aaac29386ab002c640b2b82caf067e59fc2d01e41aa73760abac1cee0b0841e81ec1f3863f0c1ab4075f13881bbe0a43208042c230cfb000b1842c620b18c2cac0b1942cad0b1999f42c98cc1ce10774b20b1b42ae9a4db63a041efd76607cb82bfe3ea7610fdcba8042c200a5bc1bba0af88fd8fdc00b0f82c360b0fc2c600b1842ca90b1882caa0b18d9e82bc1b350ad89dd028b907dc428eb442ae77ad06ef41ca41f838588dc41bf9067841c7f07e0a80af8428bb0abd41ba413d0affcd98507e882a74079dc1ca306abc80a21828403fb1541067f03fb26201ec962190400b0e82c320b0ec2c3c0b2942c3e0b2982c3f6760ab0f506efc2b3e7700a2d42902c650ab881e9ea41bb9066f42af10abc82ae4069b42bfb0b1fc1aab072c01e6c078e81e73101fbf94c8241cb9fe5b041ec19680a0c528000b0e02ca20b28c19ed6730a836a3e10a1068d81dc29e40a2d36e7f96c1071dc2ae9fe53219042bb8cb6e53b041f290678d8c3fb1442414a4b62c51b0400b0c42c320b0cc2c7c0b0d42c7d0b0d819e70a207bb83
  | 42 => 0x10b2942cb40acc8ef42b350a5c82bfc3f2002caa0b2ac2cf40b2b42cf50b2b83e90fdbbc1964076a42b31076a82bc5078f01cb70ab9800b2a02ca90b2a82cf30b2b02cf40b2b43e42971073a82f82c6a0b2c81da80b2d02b30076a41cf87ae0b2e801950d41078e81f640a7b8ee82ae93ef0aaa42a2a0afe42ae40b0d82ae30acc81f9414197b061f42c66081eeb36a072b0292b071e59bc64a06ed47e071ecdbd6ec00b2982ca80b3c42caa0b3c82cab068f1b883ddeb028e90a1f5ef8fb01a36071e018ff0a5c09ddbb02dd952e46c1062072ccda82bf367f87cb53a059fc18be002cee0b29c2cef0b2a01a390f40acac1cb00afc41ee707fc5eeccac1a33060fc00b2882ced0b2982cee0b29c1a380f326c076942a250b2b02cae0aca81e6d067ec2cb40afd01e250b0c41ef50acb42ce807ac818ec079c01aad07b98292666a36b060e4a4e3142cc00b2842c790b2882ca40b3b02ced0f20b38900afa8ac118821430b77a7002ceb0b2902ca54620aeb01d330adc800b1fc2ca00b2882cea0b28c2ca4068d5aec3c02bb50a798e2830b0dc2c240afd42caa2ae073842ba20b50b1841e7e0b3944e81d72060a84063d0e9d3d01d2d0b3901af0060e01e7f07ac59c41eb86990a58829690adac1a2f4e7066e81f74066e474e00dcb538042bc00b2842ca2074b41d2e0b2a41d2f076b800b1f02c7d0b1f82c7f0b39c2ca00b3a02ca1068c83b41cbe0adfc2c82c3e0a9f944630b2982ca70b2a02b24073b01de80b0d0aac2cae0b0e81f3913706fa418f1093edb881bf70a4fc1c220b0f42ae96aa42607ad42b680a59819b7068b13901f71066d92f400b1f42c7e0b3982ca0068c43b09ac2b0aa829e70a4a01bf9076d04d82c79067d42ce4064841bf14f0061c4196f0b0e91945060c040a3d17881aa6067a0db419f44b7067db193a4ec14ad060c41da7ecbf95b0418e3002c7a0a2ed3e41e660769400b1e42ce26f52682320b1076a000b1d82c770b1e02c790b3842c7a0b3882c7b6b20e70aab418690b0ec50aab8293f0ade42b0ef81de277c0a7e420b2dc2ba20b2f080aab02cbb0ab8c4002c750b1dc2c780b3802c790b3842c7a0e60b1fc2ca10abf42ca70af9c2c240ac8032994e010acd8186a0b0cc00b1cc2c740b1d42c760b2f82c770b2fc2c780e40aea42aaa0add82a41bf90b1f41d730b1fd9cc2aab076fdde41bee0b2942c214f20b2e41bf10ad9c1be00b2f02c71061a42b350b0c800b1c82c730b1d02c750b2f42c760b2f82c77068a1ab838c70b1f02c7e0abe82aa9060f42c2d0a4901bfd0abf031d94e010aaa41dc998c942c6b0b0ac30ae9c2aa70b2d856370aca42a6e065fb71fa5ac10ba5615ec0ad881981a2006efd6a41e81d277a8065c01dfd
  | 43 => 0x1101de872c0f7082c340a4bc3f1fb0adc19f3062ac18c19e60aec82ca6066e828c2f429b23ab72d068a1b801d2b6e26e106cddb9000b3942ce60b39c2ce80b4c02ce90b4c42cea069ec4d829b90adcc2b6b0a8b12c82cef07b801de50adb41de672c0b3d02ce17c02dd8dc14a40b2881e770adbd0952ac28b412d0ae99df1bc5ff1f95b8018b34f812f4b36028c00b38c2d2e0b39c2d2f0b3a04d01f7f07e801d3307e9c1d2507ed0292c0b0c400b3882ce30b3902d2d0b3982d2e0b39c4cc4884b03064dc1af50a4fc1b2f0a6d820b0c1fe01bab0779000b3842ce20b38c2ce40b4b02ce50b4b42ce6132062b02c7c082ceb0ada41d293bc0adac2cf10b294dd42c7b0b28419e1067b9f9c18e50f70ad0b2982b000b3802cb80b3842ce20b38c2d2b0b3902d2c0b395bf04c41bc90b2ec2cea0b3b0bbc20af902cf2065e9fd818ad12a064841ca706bf4297f072a02d21142d260720b4a14d42cbd0b4942b780b4a42cbe0ae8818b40b1fc18b5062d82ac18e40ac002cbf0b2dc2ce00b3882d2a0b38c2d2b0b3901a756fb1300a5f41bb62ee0b3a41dbf0b3a82ceb0ad9c2b68077801c260b3c42b69079c81d360a4ec1afb1c2bef062b04a419200ff4f10b1881b2f0a4f01afc0a5f81af20a6cc2d200b0b440a6d02d250add8296c53406af44802d27061d01de20dcb628042068dc1ae907bdc2b2206ba01b620f30729c2a42d230aba01f360aa0add81928062b018e2070d18941ca02b63b0061d4ec819400b2f42cb50b2f82ce00b4a02ce10b4a42ce2069cdbe44b81f3807aac297b0b2e02ce90ad942b663f0071c01aa70ada02b67127063f82a6b0a69c293a06be8297c073f81a6d0a6c42cfe0b1801fb20b0ac20b2981c7f0a6c82d230b2b82b740a5a82b760b2ec2b750b4881b6852506b9c19f70a8063942a400b2f42d270b3802d280b387950c86410a4e0293edb9e54b0429ae0a4f82c28002cb90b2e82cbb0b4902cbd0b2f81a6f06de8fb05d01fb207e8c1f6e3fa06b842cff075b02cfa0a4e42938002cb90b48c2cbc0b4902cbd129063067601db80b3902b60076e510a5dd2079aea2e54e810a48029fe0b0941efb0abe429ab3ce08fa81ba60b1002cb60b2dc2d210b2e82d220b2ec49c2a660840b3801db60acf81db70a8e42c28078e41e690b3f02b610abcc2af8073902ab80e20abc94002cb50b2b42cb60b4802cb90b4842cba126068d5ef0ff460a6a44076d41db60aab5946502c1181e670a290282207df81ca21cee81caa0a9f4824a002cb30b2ac2cb40b3f82cb70b3fc2cb81240a69f6e61da41cb65419042a61076c42b39076c83f41cbf0b1bc1e640abb81ba00a284fe4036e5141071f8025904c100b983204ed01ca40a9dcc9d44281edb4109061d6d06c1002caa0b2882cf50b2b82cf60fb07c941e78
  | 44 => 0x41e2806ff81bb70b2c01f3d0da85380436a10e010b380a0b3d002e54441009510306ea544241edcb519041eb50db802d686b80b2d819330a9982bf60a0f02c610afdff72d06410b39c19340b2b82ce5425066c908c00b49c2d2a121076d432a552012bf066c02ce3002d230b3ec2d240b4942d260b5b82d270b5bc2d2873f174342c390b09c1881ff507d9c1f3c0b3f82d2d0b4bc2bab3a1061c818fd0aec44e01f760b2c428f6072a42d690b2982d20862b91b042ceb0b3c82b666b3073aeea19464107de42bb40a0f429b007abc29bf6ba002d200b3e02d210b48c2d6b0b4902d6c06ad9cf05c4a07fa41fbc07ef429f5082cfb0b4a82ba92c28250b28c1d7007f841fe47828b3075d01a79075dc1a76141f740b3a41ba90a6bc2bb3002d200b4882d6a0b48c2d6b0b4905c0906fa029f4077fc2ba70aea01e20281d6306cc9d0aea41b6f07ac81d7cb87ec5b042b38082ce207cdd5981a2c002cfd0b3d42d200b5a02d2173916e1c28610a5f41ba16260a7c81fe707ee41fba07fa5b202d620b2802c2107390186f07a881ce50e30c00b3f02cf40b3f42cff0b4802d2106ac85b46063a42aa90acfc2d280a2bc29b6069d42b36069c81aac07dd01ba6073959ec00b3ec2cf30b3f82cff0b4801ab173716c15890cc57d81caf6830b3d82d250b49c2b310718c28ae0b0c42d610b4b44c01c65069d0296f0b3e02d6306f981a750b3e41c71069d81e6606f9c1d7006c98cb82b25062a95ced93b0ec1002cf10b5911ac2978b95ec4b041c6b002cf70b3e02cf90b5882cfb0b58c2cfc06ab45a01bb842a077dc2b7f077e01ff007ed01d3707aa81bb00a6dc3ac3a029eb06f802c65002cf60b3b82cf90b3e82cfb06ab0196b3d50655c18e300db98004f0a0e42cb006d883fb662013c7077d82482c620a7a400b3cc2cf40b4f82cf70b4fc2cf806aa459029e70ae85407ea01fb00b3f41df30adec2b7c077d3b659464106dec1f36074e828e206eac1ae807ecfb259464107a902b7c076901fb507694cd04e7fb1946410641740af175a4d963a04cedbac40609c00b3b82cef0b3c02d390b3c82d3a0b3cc4fdcd018247ed0b3f81da107c9c60b3e01ee9077b82b76077bdbd52ec29e24ae07a841b7e735137282b7911e9ba5944241fe9651904180c982adaf52ec00b3b02ced0b3b82d360b4dc1aa17ec0a6fc2ca70a0941abd0608c19a57310f1edb6519044dc1ca26e6782ac2a400b3a42cea0b3ac2d340b3b42d350b3b81a7f72513a0b0dc3e82cf90b2b42aff0b3cc2b710a4c82b730ff7ef2ba067d818ae066067a42bb50b2a419bd0a60e00a6d4eb9cc01a2b6e3074b9b95b901b3a6e7002ce80b3802ce90b3a82d330b3b02d340b3b41a7e724139064f491c2c310b3c82b7006cd41d3000db842052a02b711c2cf70b2ac2afd075e81f200fed848050d92a0282b
  | 45 => 0x44dc2a730ada81db3067a41db537706aec193b066b029bb10506ab000b4fc2d370b5802d620b6a82d630b6ac2d6406bd46c01a42942d250b18c1f82bf20a8d01802d6a0b5ac2be7ba7e54b0418ad0a3c429bb78282c0b3fc1ab707ec44d4282206ae419e7066a829b9ecb951907fb25464106aa000b4ec2d330b6982b7f301deb062a82d360b4e02c2b06de02da10b3f02d21002d3a0b4c82d3b0b4f02d3d0b6942d3e0b6982d3f06bc1dd86ac19019270b0f870b4d42b7d0b5982be20a3b418a9076c42ab70af901ab30728450add01ab00a7e02c240b3ec1aea07eb42c26081be40b4cc1dea102bee06ddc2d7f0c2bed0b481a0b68019390b4dc00b4e42d310b4e82d3b0b4f02da40b4f42da50b4f81aef7751aa0630b5e82aa03ab06498197f0b4d01e390adf02c360b5942be10af882c38078e81ebc0e50a3b02c23067ac2ab60af8c1eec0b1cc1ab2068b82b7306dd41aaf06ba42c6907eb01e3406f8c2cbc0b3a82a2806594e0b385ae02cee0a1b90e144360659c19e50b3e000b4e02d300b4e42d3a0b4ec2da30b4f02da40b4f41aee774062077a018a70a68c1c3e0649430b4cc2b7b0b5901b750af8828eb0a9a019ea0adc81ab10b2ec1ae806ab81be2082cf7067915442bf00b4841ab26ae0b4d429b20b5f82bf6002d370b4bc2d3a0b6882bf90779c2cf20b4c82b7b06dd0a0b4d02d7d2c2bf534bc800b4d82d2e0b4dc2d380b4e42da10b4e82da20b4ec1aec0606350648c29a10db9538041c7c0b4c02b780b5842bec0a3a02bbf0b09419e706ab82b6f06aac1ae507ea01bbf182a24542bf70b5d82be80b3d01de53819e14800b4d02d2c0b4d42d360b4dc2d7f0b4e02da00b4e41aea1a5798cc1921082c380addc2d600aef028e76419e60aef81aad0afac2b6e06aa81ae407e9c1bbe6b30a88d40b5d42be70779029e33510afd819e00b3cc00b4cc2d2b0b4d02d350b4d82d7e0b4dc2d7f0b4e01ae976f1a47419200b0dc2d2e0b4f41e330add82d3f0aeec2bbc078d028e6062882d650aac02bbd07b981aac0adb41b6f06aa41ae30b18c1fa6070901bbd0b2d81f63442ce80b3f020a7882be64c40b08c2cf40b3e42d740b3882a720a7b82cbb002d320b4a82d330b4d02d350b5f42d360b5f82d3706ba068dc0a7c02bfc0b3b42d2c063fc406284297d0b4b42d3c0add42c2f0b4f82bbb0b0c428e50af942bbc0b59019e40aabc1aab0065211042b6b068981aa70b3981ae107e901e2c070881bbb441f611836a18e010b0802cf10b3d82d710b2fc193c0a9bc28650b1a82cb82d0bc193e42d0b3bc19bc002d2f0b49c2d300b4c42d320b5e82d330b5ec2d3406b95dac68190a7b42bf90b3a82d29063f0187e0a5e82d2a0b4e41e2f0adc82c2c0b4ec2bb80b0b81e3000986470428e10aee02d60067802aab07b86610c864106a982b67068881b6906a8c1abd0b0f41fa0
  | 46 => 0x10a50a2b829f6066f019ed2fe071c82da70b08c1d36063b41b2a063c82c25fec95490419240aed01e6006ca81d386f9067ac19260ea0a6fc2d22fec41090400b5e02d700b5e42d7a0b5ec2de30b5f02de406cb9ed07a4288d1030b1f02dc2c260790b5cc2c2007b8c29e03e40779418e7066f02c2206ed4296b0aec82dbe0b3ec1b28fe96439042d740b580286c6ef065d82d7573b0b0bc2dbc070882d375bf0b4c44074e400b7842dba077881de30a7e400b5d42d6d0b5d82d780b7802d790b7841b2b7b11e607f67e0ca0b08c1d82c790b40b5c01e750aff41e7607b80282d0789419b90affc2ca506ec82baf0b3e01b250a1a81a326420b4f96f41c200b6e82c2d0b5cc2a220b6ec2ec29f83029f9002d740b5b02d760b5dc2dbf7b01e507e06ab81aa4062a84f42c780b307afc2d6f0a7d41d271600638c196e0b0ac2aa40b0b42cf7065f02d3d0b59400b5cc2d6b0b5d02d760b6f82d770b6fc2d787af1e407d0a1e02c3d0b4b82c770b2663202d6e0afec2bfc06f9c1ebe0aff43b41be3069882bf40b4b430b5c019720b5c41a6c069842d330b4dc1bf70b6e02c2b73906fd41aa00b0981a75ec86519042d62002d710b5a42d720b5cc2d740b6f02d750b5d81b277ad07b07e981b3c0728c2d7f0b0182bff0b5b02d7b0b39c2d2f0aeac1ebc0a5911b02db712706c842bf60b3d02dc1dba0789321b952c1da8e54b06e1f952c10ca8438041a6d068ec1a6f0b4f82c3c0b4d82c3d06fbc2d2e0b4cc00b5b02d640b5b42d6f0b6dc2d700b5c5ea06f41d81b770a0f8297507ec01fa5341d330b1c02ac2d670b5d82d770b5e02bf506ea18a82a610afe828b00b5941bee074d02d7e0b1f02cfa061d02c200b08c2cef0b6c42d350b091bac1d35081a3f0b0b819f50b4ac19f40b6d42db40b6c82db00b20a7bcf076e019b8002d6b0b58c2d6d0b5b82db60b5bc2d707a71bc075062841bed06d0b1bc2a82bf9077ec2d7606ba44062e818bd0a4f81ba80b6c42cee0b6bc2c429ea0a7b8e0a7bc1db70b28f2e7952c106df818f406be44e01e30ec9f54b041db3063d400b5a02d600b5a82d6b0b6cc2d6c0b5b41afe7a41b907206abc187e0a7d50bc2c6c0a7072bc03ae54c107f94df40190c9c1073e82a7a3330b5902d72062d41cae076f42d780a4d82b7c0b3a42aad07ac41cb0063ec2dae0b2d02d3f1dab41cbc06fa031a70778cec82b70076a803fa554106d8c4c42a0297e062e41d2733d063f10e43b000b5902d3c0b59c2daf1b506e063cc2c680a33730818b3064f96f880688418f50afec18fb12d0b4943ac4c018b8065a018a7436332002dae1b406bc803b2d88106906d801b3300c53230400b4e02d610b58c2dab0b5902dac0b5941af61b106a0afcc1aad0a5a41f790610b1901fc2d6b0b5b02be80a6f41ab96eb0a2902d390a0b86076802e81dad061a01801be1081fb3
  | 47 => 0x11b65711029f90b0fcba82c3a0b7c42d260b2cc7982d720afa82d6a13176e062d8e841b600b7d82ca406af419af0b6b82da006ac01a7e0b5c01ab27be00ba745047ac2c63074d42df4074a9fa87801d2d1e11ea7b9074f87a000b6b82da60b6bc2db00b6c42df90b6c82dfa0b6cc1b647ea1ff0b8072d1bfc197b0750b5cc2cfc0b6a42cf70b6e02bf10b2ac2dba0b0d82cad56f0a5842cb1082c6f069802c3806c9dc842def7640b491bcc2be806c904bc2af706cf828210b7d1da01c382e84300a30afc82cb40b5b41a3a42e6f70b189bd42df30b1d800b6b42da50b6b82daf0b6c02df80b6c42df91fe0b70a7d82b82da80afc02c350b80a9d81def1e30b5bc2c370b5ac1dfd062cc506ae840b5b82c7d0c20b59c2b2a7bf0acac1a7b441aa677d002dac0b6bc2df70b6c02df80b6c41b621fd0b1ec2c760b5c42c3b0b6e02c34061fc2a751e20b0dc1fff06c9418b2438067e01b220aca800b6ac2da30b6b02dae0b7d82daf0b7dc2db006d847f02d428be4f3102db70b0cc1d660a4f81b2f0b0d41b240a6901b2606cec1ffe075a42a7a07c002dab0b7d42dae0b7d82daf1fb0b413607aa82c3207aac2d419f0124076dc1f3d129076bc1d7c002da90b6a82dac0b7d02dad0b7d42dae06cfc7e82cc40aa0c1ea90b0c41eaa0b407ff019ef123076d81f3c0a4f01b2206c902128076b81d7b002a6c4f64a106cdc00b6a82df20b7cc7e02a65133082c2f0b0c8484b06f0ac9400b6982d7e0b6a42daa1f70b6842db00b4dc2cb70b3e02d2e7bc0a9841b82a64002da50b5f42da60b6a02df00b6a42df10b6a81b3b1f60af0b2a43902cf306c0b6802db10b0b418f40a4e0298e0b0bc1afe0a1cc2de60abb01cf80aefc29ed00b9545042b41b34181c260b0dc40a7fc2a6b067d803f2e88106cc8287806f902068079a41afe064bc1ff60740b4d02a6b0b1cdee42d640b4ac00b68c2da50b7b42dee7be1f30ac076802c2a0b0ac2b42d600a18c197c063d01de30a1982d250b58c29e70b4a8a002da10b6882da40b7b02ded1f20a2982c6b142c2906fd41a70082c2b0b4ec00b6802d780b6842da20b68c2deb0b6902dec1f10aa0b5ec2daa0b0a02ac2d3e0b0ac197a3c19ef0b4c42a680abf9ed82d280b585eb42c706f87700b1bdd901aa2069b800b5fc2d770b6802da10b6882dea0b68c2deb7bb1f00a90a7f02a22067802d7a0b6a42c270a9cc2b77065e42c290a5c82c360b4882d600b5a050a2902a3d0b1a42d390c1bf3069b82c2a6f50b0e019ee069fc1a6d06a842d700b0c41a6fdcbfe4b0429b0002d7d0b6802de80b6842de90b6887b829c2c3f0b69c2da90b0942a02d3c0b6bc2a6c068945d04a81a26eba65490419e8002d7b0b5cc2d7c0b5f82de60b5fc2de70b6801b317b71ec
  | 48 => 0x400b6e02db00b6e42dba0b6ec2e230b6f02e240b6f48a43883082d210b7882bfb0b78c2c600e30aab02c660b5d02ca20b1882d760a8d42de70b4882ca50b5c829a80b1e81ab106ce82b3506a982d780adfdf942c637767e606b95ffc1aba7ea7f3078942d2a0a3d019ab0b7e41d3e0b39000b6dc2daf0b6e02dba0b8882dbb0b88c2dbc06db48a038420b4802de10b7882c3f068b03882aab0b1942c610b5d419b1067ec19fd0a8d01ffb0afc429a75780a9e81f2206d9c287b73c0adf9f902ca40b18828740aaf01af27fe0a2b17e15941ed4941af10a3cc2d295ff0b7e1f944e01d3d002db60b6b82db70b6e42e210b6e82e220b6ec1b6c7f22270e00b49121830b3fc2de00afe42de10b7882c3e0e10b72829ff2f00a9dc1d710b18019fa06ce819fc0b7dc2d6d0b4b02cb91ec0b5e02bf057766107ae04dc1ea90aaec18bc06d982dfc0b2a82db40afe82da60a2acf847b81d35082dfb07ed81fe85fe0b2881af106bc04f97dc4cc79c00b6d82db80b8802db90b8842dba2260aedc2cb83e40f6074cc2c6d0b7802d6d0aae97d958c2bef074c02b41d3b0b1a1f8c1917f41aef002db40b6b02db50b6dc2dff0b6e02e200b6e41b6a7f02250be0b4890102cfd0b6f82de00b0f02fc2d480a7f42de6077842c3f0a09c2967067e019fa0b7d42d6b0ab9c1df60b2dc7a82d7607bfc1b2d57507ad84d41e27078902ab9062e81fed06ca81d2106cbd1802c215e70b1a01d3a0b7e41d2f0c2064f84e81ee1079e95881a25002dfe0b6dc2dff0b6e01b692240bd0a6f41b2007fb0293e1ea0b6fc2c3b0be064b01b2c077ec19f9065a01d3207df87ac1b625ba1b50a3f41eeb1b607bb06c9bb06c400b6c82dfd0b6d82dfe0b6dc1b682231ee06bfc18b87707ed0b6f02dbe06cac78c1eeb0b7902dfa6eb1381b01b21b1002db10b6a42db20b6d02dfc0b6d42dfd0b6d81b677ed2220bb065f02c7b0b5b040b3fcd082cfa0b6ec2dbc0b6f42c390bc1b75721429fa0b0f06a02de30b0ec29640b7c82d270b2d079c2d7307bf02c73068e81b2a13276f062dc1fea0b5c01aa60b7dc1cfe066b01df90aff81a3906a9c2c65074dc2dfa1ed0b7d81d2c7ec07ba81d2f6ea1b11af1b0002db00b6a02db10b6c82db30b7ec2db40b7f02db506d99fb08842e82a6e065ec2d6b0c2cfe302cf90b6e82dbb0b6f02c380bb
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 49 500 49 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 assumption11 assumption12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 49 500 49 CC8.checked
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
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · revert assumption12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
