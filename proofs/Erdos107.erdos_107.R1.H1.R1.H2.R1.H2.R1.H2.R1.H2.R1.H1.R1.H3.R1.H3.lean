import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656, true)],
   [(1929, true)],
   [(18, true), (291, true), (564, true)],
   [(3021, true), (3294, true), (3567, true)],
   [(1110, false)],
   [(2475, false)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(564, true)],
   [(567, false), (1931, false)],
   [(567, false)],
   [(1690, true)]]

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
  | 0 => 0x489c8a02b5d22922a22d402a18ca010be07296dc73a065b6e0e810db86280436e19601fedc709059521cac1b83c70b047d7dcc84241321c70b058860c2c1edcf73b065b70ca810a96218040225226228229632871b0401cc80c10db8718040372e0410a10dc8638072e1c8241763210907dd8c824100cb867047955cb63219055261ca8195db63a046e801f81f91fa1fb12f1fc1e300edcb4047fc78c7907940261d9010750b01fc16f1701e01e80ea9658044b87a05b41eea7b2e2810fa07d7c5805c45c8372e9601a5b874a059fedb87904186e131cec1a9db84a069b6e128113c160649873a042a590a013fdd908641642871b041d90e61c681edbf76b0402e190010db8648041c0150c42010ecb648072e3ddac1b86c73b041a42618c6011a0cb6310904682536d8e81006f86fc7807886a402e1c4c106afcb8719042e0573fb6dc641162141996063505e801ba1bb0f11be1a530032e1cc100cb875072dcc82411a911707528c44e125413485dc18818c4f819001b61b71b80ec1b90ed1ba1a15130098732043661da011a24d4541c83d40325cc8100c873207f1cc864112b4d400cb97707b6ff1ec100fc87504021d4d411b3cb74219072dcc86416bb67f22c117c17d0db8758043b659601a9db74a04d96db73a043d0f46536dce8112212c165491006906946982e82ec6a05bc032ea54116f171098764804261d8e010076541043843e43e801d50dc10e40087435044beea71d2c11a3ba9c75b043a83d02a550a01b94c73b06e5b1cec10f0549873a0436e50a010a96328043cd0a61c6810fccb8710907f21c424117eedbfc8b0401711721730a71740a817513c738432a061cc84241a873219045e321cc8641d87321907a1cc8641168732821b05cca0c6c1000003f0403fb71410c98768044cc0261d88100732130401d0c8010a40ca87680402a1d8810dcb8780402e1d88116a0ec8768041e03b61da01dce876a07b73e1ec107afed821907fb20c641123ecf876a07fb726241007421707fb72a2410dca768044c3fb720641fedc80904036e08c1b74c83b043725da01974c81b04372a5a01ecaf87b042ec032e04c1a98c81b065cb206c1541b9e0eca658059771d281654972b0402595141965b74b043b594a010ec0ecb9680590a606c10ec6428041d4032991c1072a42c81b041c02d90ca0106db6dc74a041a0cfeda9890402e9d1810da97280402ea5c4107bcb9f87b07b7f2ea81003dcb65a974a06996dd2c10760dcba680401c36e90a0165ba42a07fb6ea6410edb6580400ec0ed0ee000005f043b8000023c10ee0b50dc9658042ec02a594810bb0bc0dc876804321d960100c876204321d8e01073732b81b07b7e1da81c9f876a042b401d0c8810b6c8dc73a040325d9810fdc76804031d0d4165dc73a04372dce0100ed65407b6bf26c10b100fedc706a771d2810b40eda658065771ce810a94328069b71ce81a6dc74a065371ce810a64328059371ce81964c83b043b590a01070cbf876a041a2e721da810db965807fb6e624151d9508641642c81b043b550a015c150c82010a543280696e592810ecba58043b6e9601bac876a06ea721ec1badc64a042e98ca010ba4328058c9c42c1a4dc73a065c7202c10eda428050aa5c681001dc1e01e4180290842017401d4c881732c81b040150c98100c7535055371ce810ed54080551884281962c81b0552a58a81a4b962a043b6952010edba48069771ce81badc75a042e94ca0100372e520153b7f2e6810ed9428043b655201942b81b06552e0ac11c07c372d96010dcb6480590ae06c1654b82b041508420101761969b00000bf042e61da010a9876804261d9601fecb98904372e5a010dcb95804f0da96580402a595010a9653806a772e281765321907b2e10e41fecb879042a54ca01765b84b0656e1ce810dcb76807e1cc8641ecbf87b040000000f04000007c1000004f0400001fc100000af0403b72c01659874a06596e12c1008743707b6e10e41b8732190436e1da01
  | 1 => 0x100a96460696e1928127a26900db86506e371da8100db961043afb67ddac1632c70b04ada53718e8100bd0bd4bd88acbe0afcf0c6b46901acb84b885d08d45fc3aa58e012f81761202f91a02e627a07127007017c00bc8bcc8a08a4bd8af42e1d8e011cc0641aa1a10681ac2be1ad23217a17c0da963804bd46e85cc9b9526d1f61e20ff2b9277270271697edcfd8b046f89caeb21d281fd87109049d89e09ce9361ce8127600bacbb0bb4884bb8888ad81982e1d96010cb8768045e5c1a42b52b62bc2bd0621b316f0662bf2098c19cb88a27617740bdb9fc8b0522c3f6e920100b98b9cba07f07f4ac4a645fc5d9d1a12b32b40065433041845b8ba86bc3e402594c41659873a04372552010ea964804ad25721ce810ed16674723a78a26d16d27900a43240692e1ce8100af4af8afc7cc7d0b84aa08ec0150c90123917516c4cf1291772a917a1fd2a51a613f2e21f42ae0e844ac6a7b6e281fedc87904032e1dc100c871306ea7722c112cfedc719048dc3b6dd2010e400db87106e1f706c1fed871907fb70424100ed98505ccb042c112807e00ab8abcac0ac4794ac89e4580e643ec5a44b87bc021c41411770b01301382b31e596c873a040321c0c113907e12207a12400aa8aacab0ab4784ab89d4b16313a2762772781eb22312d2b00098744049ec9f48841d89f89fc80b2089c84c88e402a82a92aa2ab1bf273061095432804025950c12740065435049e09ec2a55020127d654710b049f84c002a22a32a52a626d321710b044844b8290812c00a80a84a886d8a8c6dca909ac84c4e49b09b83fc4804844f44f8784aac7e41a801d509c1122fedb84904021d49412a30b8432806a6e1d68126f1f30a427196b873a049cc4949d41f532630a1009e49e89ec9f06c09f4990a8c2a4ca61c6811310e52652661351b9009873404188c0610fa0631b127d06426926a26b0a026c26d0e0109c03b49c732109043988fc3a03a41f6576dce810ec236009dc260c82010a93208072e0c8641a9db83a04026f2702712721a627323a732871b041f849c4a02ec8ec8f03b84ac6bd600db987040372e1810e33560ef649c88d81d41e08fc9807901e4726206906f07026506d0db8638048d003f219410a8071fc63209048a036e55201b95c63b04026626726826917d26a2310f100dcb8304c9d086810d9872804021d094106d0098632043a7fb66124126607f1fe1ff348c92fcb843907f2e1c241481c089c2a5086014cc861c2c194b832a072e3dcec1008e48e88ec8f05c08f48903c83a489889c3d85e802a619c1008721505d261ce810b90098746048ec2610ca01226
  | 2 => 0x122b3e42212760edcba80401950dc10065427047d80372e5417653109041e89f01ff25b5cec10ec9648048d86e73b04ecbd865a0432d486010cb531806d760ca81b5d873a046b8800fa0fa4194a8ced361bdcec1cb9ed8b07b27f62c10fecba80403e63e7fed8709046e069fb63dcec196d832a0403bf3e03e12f53e22f63e33aa27926f1360ec44727a3ac23e23f27c27d1a91681b51e22a917e0dc932807b27dcec12683e30ec9658044c448c1bc4987c0cf47c47add90842410a54218047846b8185200ee4ee8eecbbcef0bc0ef4e909a44c0398b2743a63a723823a2762771a32a313b178144f4efea6e1d28112213e3ac3260ff3ae94c873a04ec037250a010f72620f537f1bd00ed4ed8edcbb0ee4e803b6ea20133536d0eb27200ba8730692e1ca8117165a874a04cf878002a5958132a32e23623900ebcec0ec4b94ec8b98eccde8ee49a04982f0df0df4bc08c8ed4e846ece88e8ce903d4e947e07dc036e1cc13a72240f56c3e04a08d04acd9d9521cec1f765439071d950e41654b73b04c90372196010ad2bd40cf4cd98a61c68133f0a96208042c02c4da257718e81142b8bccc1f6862c10b041bc3d43b619601862dc1b0403a23a33a43a53a636ddc73219045d03b3fb71d241865c74b0618b1c2c123736b1a9632c71b0402619481a4b862a04936d1ba37000de8decdf0df4df8d945c04943d479cda06947e85ccdb41a85f40194c84176521090463710a952180721bdcec11ed33795dc32a04b885b05a003743753762aa3772ab37833f0bb22822d0eb36117f1f42b51fd0be1f72f20b92f150bd4de93545a83fc5dc736916d1ff09863280469c6c86a0bc81e402190941b96dc3b0403b6e5011e913f1630e6167621870b045a45a8036e36f3702a43712a53723390aa2e022097321090458c3e2dcc842410e30dc8738046e0ce0ab0394025d0d411632af874c73b0402dd0d410b2a95b74b044ccdb4700a9650044ccac882b6c84f73b044e06f210f1c2c113b1bd216430a044f44f8036236336427827936632d1fb1f20b906f0a932b32f16d2202a33870ac3d02a700edba404b884b4d9c3b6a5a01704b49e503351201712ac17f0661771751742b22b0a6dc84a042aa10b1c6c1843c71b05759800cf0cf4cf89c8cfc9ccd80c9ff1cc82410ad732c30b042c419c03661c010a03261641f7ed9fc7b07b63f1ec11aa0a7fedc309040261c48107f742971b05d0a1c6c1732dc1b04acc3f8ce0e0ff13e26b0a96528046a83c41dfaa7f22c1b86dc3b06e135cec10fea658053164162964d73b049fa9bb61281843dc1b0610b706c1526431a0696e10a810a5210804032532632823c2f01b000a963205207b44bc46931d8c82410064320040190c881f7632190402990d410650098714046a84d47fbb73ddac1
  | 3 => 0x403fb61c100edb84044e8036e14c1ed9f74b07fb6602410a200edb960469fa13dcec10ae00b8650043650ca01321980b04036a4cc1cbd932a06a764ca81b96e73b06e764ca810e442100a932206db64ca810cba3280462af41c5402e48481583b2c86016d1a519cbf0fb069b2dba12c10cb62180403fc4e91c49109aeb61ce813674652f30138d390fe5398fe939d2b883750ed0685d2bd2c0bb8d8d090ab0a36c2c5a0b98d98ac51842d50ca016cbb8db72d75d2c12270aa07a1200b8ca9ed8b0772e1c2412ee26600cba50050f960feca58052b004bc4bd3f24bf3f34e04a72a1219870a04db4ac43945c0180f4a84a92e633b3fc2a400d7435045cc5d0d8f72ea624113e098652804aeca990d8b90584d8c7f85882841c42bc1caa6e0ca810b000a9212043b6e56010cba218040372e5c1b96d73b0438ca0f7cb9d74b043a82e50ca010f00ee439870a06eb60ca812a942f16c42d2e2012b52b92bcf8d2c0f912c51e0890cfc584a8c2dc8e058922fa47947a47b32d3ee2b7164503b71ce011651663354252af32f27800dcb33050a40372e4c13354b02770cb96580432a596012b417822f0741312b81322a8ca9db8b043b729601a5cb84a06972dd281b84f73b040372dc410750602fb843b70b04e95cb32a065b6cca810edc958049e42bc4f2972592812b1011f11f51f91fcecd28119c7dc7d8a32e2721312c2f8ba51a51a8becbf0bf49951bc5b03c1d53dcec1edbf73b07b6fdd6c12a327c26712200dcb530448818c03660dc10b7ed9f73b043cd0dcd95db32a053321b70b0404734744754763aa47743e1ee0c7b4c941f420b54604612f323c27f4661630e72381b92762617cbe450fc30606f0fd06a1c1fcd06c06d381b81e804724734744753a947643d1ed0096541047acc8c99c1ec4982cc3a61da0143d43e2f023927c4631600e40e727323e7002a550810f8c86d73b041a83e2eb219681079442b003b661c10e942d00d8635061b6dce81d8321090461afb86d73b05fcb8d73b0418032e5520100db950041b00fedb7090403b6dd4100edb870402e1c0c100ed8760403ae1c81010f50f90fcdd10a32f61da8100d8764046d86d4b983618ca012a74260cb6328042b65b61ce81b6d873a04ac0daca3b030ebc8a46f82a8043643743843936d43a4211fb1b11b00782e822c7ca8d08908d090984ad89890a44982aaa7b722812382bb0be00dc833043882f81a55320ca8195d832a054a61c2810680edc54804fc71760ca81ed9fb8b043b148201b86f73b0403b2d5010cb8658072e39cec195b832a0552e0ca811e00edb54804dfc042542642733b4284290ba5438042e950a0100ba955043ae952012b31f73ee3ef17d2aa00654250436a55201ba9ed8b04fd029cc91e3ba0ba521804ed69761ce81a5d832a05a1e000fe8fecff0ff4ff8f95c003210304aac7bf9cc84241d732109042a590e01
  | 4 => 0x4cbd59c59a9721d28116d3b65b22bc60ff72135cec132e0fec658043190ca011a4c6ed84a05181ccac42c1fedb1090610b6c6c1843db1b0697210a812b92bb016fd78048c4e82b56b04e42a005be5bf4f44f55e25a91bd4a21374f72205aa5ab4ff00d8733047811806f43ae9960154cd05b833a91e853c00cba52047d84d84cc4d4d88ab828c05ba5bb4f05bd5be5a54383e653c4755a71a600dc87507b2ea6241188e003fb2d0143f18f1d61fc1e8016d96dd6e13b16e53b56e96851a0780d8471f813b12a0684715a34364f743f4fb12b1e224a2cee50e54d03d41811856f2d721d28153643d00dc87104bf8c1f3fdc8709046d8c392fec87090478c03b261411f6016c16c56c93996cd39d6d15ec288dd43d828d188e986e8cec7c84d41895f50c11b53c4c865c2c10a64384f41241bb0edcb98043b72d601fcba98904ebf71c842415b15290ea550bd0daea71cac157c3b64e34f84320f54b01760fc0eb9658053d491e91ac0feba58043ae8860100fecb606eb20ca81bac932a07723dcec11e7ebfdc9a0479c6cc05a15a24b75a44b85a556c0d83208069b60ca81074327430a050c06a0ca6d531cec100da964055a4ff003b721010e24e04f92f5215430a0438b2ea6124137c166a95d74b06e971d2c122117b0fedcb804d8d0865720ca81a5c832a07fb610e410f60ee1a4b5c964a04e993908c329b612c10ca621804056f5705714a55724a657353a4213651792240e3070303d10a94ed4f0fbd2c0fe08a0021950c116b4ef00ba987042d4dc0fc2a16dd2c100dba9506ea75cec1dba9809053a432e94a013f356e0b707700a8522042fc1f0021949c100cb987046801f028469560159159559959d1ed5a14bc6983a4fd87e0ce85b87e42e01954c14c4f91294fb47ec7f43b6dce01865b74b04d94f942a5380cb83b6e1a013ec56737032e2340ba2312ae00865250481f232544cec68028444bf0b800b965204dcc5e918c3b2d960174053e4745615280ac47660021cc8c14350f6db8f73b069b2e1281142d92b02f41f8db85ac816c014e54e9493f6e1c24107a0b117752452500fdcb506572e12810b200cb985041d83f7256010ac0781650a3179ecfdb9a040532bad876a049f92c8d8005305315324665334675344fb009870204bd01d44dcc85d02c13e01e04fb3ec0097405043b60ca0174d832a04021d01413250722f6454c18a61c2812f600db833047e10c61c2c196b832a041c196e0ca81070439072b6d832a041dc32d882014a4cb6d74b052842d90c601335014814850d948d0dd4913acec86d0bd84a44a82941d1e36d4ed32b3a04611b700f743504ea0036618010661a33212ea47c0fd8658045e8036195014ee3753a70e32e9
  | 5 => 0x16e96bc34f402e12654b83b041c07954c73b048972ea6064163e23f07e0770b90bf661c96d83b042e9502012b807a06866e6340a8073071533b4c962a042a006b86b96ba6bb5ef6bc6a32fa1234e45f100d87360590fd8768058d1a89a8cb88a8832e99601654d83b04a846e94f49e54654c83b045e1af5ac0032d95810bc0abfe8321905af03ae1da015ef00cba420403ae0cc15f6954b83b0481f9b96d83b048932e761ec1dcb98190419692e5ce8154b973a04fa832d50a0163462101a99a9daa16f1aa5aa87ebfb6e06410770f87658059c6a62e06c15e154db73a041c81fd7f828d7f18bc06a16a26a36a45b86a566c0a10096534047e59c8361d960106600a6541057f32eb5dac166a65ca64a04032995810eca648043f29920166f1f352200fcba40432e9520157ddca981904329502010ca532804b9d9c58b0f549810a04eae96e5ce81dcb8109055ed6bc7a6976dce811bf0624c066f6706715a567267363a1ff1f42b11e866147b6620712ae63c63d00a9642048e8fad3d15d03b69920100dc87305880fa9798190021c40410b42108057dd9d199eea604241fed810904e8373e1da81732981b0418d3a62d81b054eca5a30fdca480419018c3b298a01b4ca62a069b65ce81a6db73a043b72d2013511a74b8caedb9a0432e99201306b04b57d17d8063c57263f66000ca42505c00d87620488318b606c127b00dc7660403721981c6d973a05100ca62104288037204c163e63136ced9f87b054a52b15c658b606c1c6db73a0693258a81edbf87b072761da81562baedc9a06d8b606c10eba62806932d8a815ac1ef236018a58a98ad8b15818b57d1590df87c89ac1d17ed5897f11d97d95a9e4a252f4ac0edc65807fb660641573c6d873a071b61d281632981b069b61ce81783298ca01436cad876a045f0b1a5a4c632a055f96b52a55e929805ff6206215366235ea4e3062110ad4e09857b10a958018c02e995015a01ea3be1650661b100dc743046c429c9c55ec05fc5fd5fe5336205e74e07d7bc8f819d2dd7a17a94f41808a11fc31740b823713e0ecba48050a8cf95e4cf52916a12855d405fa5fb5fc5fd5315e5b963219045a02ad2f45c90957b08ed79979d090a9dd1e53a01ac1ba13b195dd2889b4dd91fc7c09d96b4ddd5cc6c802dc40415a533e172583b729201862db1b0693218a81017d17d57dd4ad7e16fc8d9f5fe1d0814b579cb90695784ffd2c54d4894da47806986a4ed11dc5df721c86410611a647c46c36b0be95c864a04fe7abf7268156e3be2e45ba2e528cdc6b91b0e3f21f6c6c14274254245622e640f2e995c842a049e405ee5ef5f15255f25b92330c96528040325948152422e5d7d86b4594fe16fc5f50e56e54b4037261c117d1a000ec987044ad1b51cd18cc362
  | 6 => 0x11a71a96ee1eb0fc0fd7630b872c00b754704b1bf07116e535cec10ca6428042e990a011ea2ba76c36576b3f60a40a316001fa5fa9bfc0325d00142a06c11ed41c9bb95a6b974a06e9b1d2c113c3f2001a42881fe9b2e52811878c07e56fa36264db73a05972dd2811fc1bac6db74a0407bf7e07e16f57e26f67e306342107c0edb75805eac1a0ce76dcc86416e31bd2a996e12c12ac0eea64b73b05ad00329948173bdb9f87b04036e5c411f3ecfdbaa047c696e50a811a40ebc6ed94a0407b47b57b66ea6eb70fd9e85b64a973a05b81addbfc7e002e994810fea6d974a07faea62412f817e0feb6580488edbb652810e50e301eb5eb9ebdb8dec1b91ec5ecd4a0fbdde99a99adbb9d210ca810087423055a8bc9862e008721304021cc84166d0f37b37a6ba98219059beea60ca4122dc84d83b05ec5b9595260ac1b84d82b0595260ec1965c84b04015084817a86ff6fe0edc968041a44e04e42b994a606c10ae67d06965db74a045c03b6e5a01b95d74b0452f717c0ca652805aa1aa6ea761ec10edba6804077877977a6ae6af77c06300dba9104ee425d0ca015e376363400dc97504184af21d35cec11aa67ac874219041b4036e5dc1ca5d74b042ec4fadd35cec10edca680694b206c12eba65c74b043b694a010ba6528042994820123a6ec00dba5204dd696e5d2810be067a5cb94a0432e54a01942b71b06e5360ec1529431a040250c8010630cb9328054a4c4281b93d81b04073e73f6747616757627292b756a67773142e0087606044fc1f0dfc6a1ca97ed9f8ca7fb61824137b2ee2a300dc863043c02940361d18100c8760044c41edd8dcd8ee5d901c91f89e1ad9c89cca042c10f00f10f3135066067125062742b81b04ac8ad05be9725d2812b500dc9710449c48d6b89344a04a4ae05e9adcd872d7612c12f94f72fe1ec100cb95006572d9281642b71b04581595090b6a2a6edb4a04c4d0a254b206c13d04406637306647316f816237216100dc962040361d1416696fec9edc7a0658f606c1ec9f87b04ab17999a41c8f8771d08641161964d83b05a2a31616f1bb6d28136d0b606c16722755a8330cb9d84b072df606c127a27126e18fee54adc6c18743109042a548201526310a0406343a73f895b432a06972d0a81cb4d73b0402a97250a8138fccfc406f76f862d6fa62e6fb6e20f75bb0612706e96303e73391625646e45b50f600ca960045f09c1300dca95057b8036604c15fa742981b042a0036e04c100a9744058f43a58bd8fc2c42c9bbb2535cec10e20be0b35690650c9a05908e0199ca6b973a04017d00d964504f8a50b606c1943d81b04f92d7250a810b521080406e86e96eb6eca54c73b05ad098840721428806e66e76e95fd6ea42ba54c82b05ac89801c32a761ec107f54a973a0406e26e36e45f86e55f96e66ad66000a654305acd3b4c8c4b038dab9abcab403fb61412ff5e6336075298b03b71da010b72ac33f1a4
  | 7 => 0x418a87bc062a418700608c7948a074e72f00af645a01871061c818736b05e162172e4f94f65aa7fe3fe6b16657c02194c4162172a7fc470c85d73b0418376217fd62a2ab43600c8650057d8182f6b227b4fb00d8714059ccfed3ecaacab4a881e218ac42c143e2be2702ab07a4fd07900187f0628018a106289ed818a3061a9ff46fd384ba82a53162061b0186d6aa5bb4f57284f34f03f86ab5e563f6b31e15fc72546b4384ff060cd7f5fe50c802e194814755f2235060ad3dc02d0c901412a469044af26e08fd41834060d818c06233eb72423f00ecb94041a8187300187c061965972d2c14aa00c96330403258dc1fedcb8904b84a1397aa061a00372a5c14a400cb9320401c84001240372e9c127c00b9631052f5e334268cb8ed7b055fed7109040061b8186f7a4422060ed1b8ed89888c11fc6d80061b4186e061bc18707a4061c41838008732505c81c85bf01d84bc183a008720505e9cf90183e060fc1c9951c82c11ac06181f9c294c82015e64e91a21b21b0ba5c73b0400619c1868061a5df4186a77e061ac183206207112a4a92b26b4060d47f9fd018303e0060e85d16b31d950a412212631a84e6654c73b048f852b217e23d06c008730505518c82810a97308056fdf946ac00618418620618dddc186406194182c6f606b654d73b05288aadc452d0182d060b99adba4ee59b0183300d765306dd950e415fe5bb3f042a2277f23f14be4b7383b6dda015a30a13f64b4434771b62d71b0443b47f37f508e90fc07f90f06908c11b40060ec183c2611e50609d1daeb6196817c076f00ba967056fc02e58cc13a66bf00ba623047e4aa402990801cb6d73b0402d9094167022a060ac3fb29201001831060c81834060d5ff16a00361c5c131b949ef18b5c6c14a83a87fb7fc00c8626052a00258c9417a60c8210805e90036085415b263b5fd3a523523722c862b70b04036189413e74a61f9ed8fb7b07edcc86410018260609c182873c060a5cf4182a7f146841dd1fc9fcdfd18c4dfd8c9fe43a5e81798fc9ab07ccee5ed4decc26a00d871505ab98e5ac5e8cd918e802a5088163bb5c864a069721928127637d36a37c0cba42804eea56e192815267a00dde58c1aaa52e1ce8101ff9ffc836a77f7ea62936dbad864a056f4dd7fb618e4143701ff9cc9ffdf990f4dd11ec9a07cdcca1c2c1004320205dd82950820113101fddfe1fe5cb5fe9cb9fedbcdff41ad0e4989991f91ad5ce01b0291ffc014c84c112e4f1065210804581ae44fcae9ffdaa5fc9ab00194c901659432a04be49e403660cc1dc8321904585ff0589cb5cc01aa59720ec106e163b84e83b044c41ac1c1db4cb9db2596e0ec17b70ff0b71a6
  | 8 => 0x147f0642108051b5bc93c8187f060e9bcedb61d28133e00c87400443b26737b00c8891b11d49c1cf2e9b5d2c15fc062917f85b800648c1838060e54b8dd818747a613d061c0d9dce8bd97ec8cc8e88e40064841922060dc18ed063b94f1490f90d990804f14b40064801921060d818370649018eb1c1f02d04a9588dac18ed72b06184de1e8dcd1cb018f34ec6e07352b3061fd2c92cc37a946866543f374063a43f8db0ebdcdff721c6415302f337e3780018fe063fc1834060d53f4187e2a80b212815580da4b8818ea063b1ca52c07851d8187676cba5a05af5e994e0187623f662122061f848c18e6ba6d73b059acf73342a631a043fc3ec0063e818fb063f41831063f818e54693220760ae12453c3650639dc94183b5a86a16e5473726060cc18ed4e661b992b1198af5981b9de8dfcd2cd7b4ccd8fc3eee57212c106388db0372d72e730fdb87190494743e343c47b3e652953d0018f7063e018f9060b818fb063895190ca81061a14e0d8540720aa1200638c1837062fdde5c88182f063a57986e58f10f59b8036e1d41ca6d74b05b84036dd0c146e5e6a6cb74a051bbf72e1e41dcb871904261c4201639871a05deb72dc42411d7a07c47d83060ec7f8bf57869bb5d2811be07e140a9ed74a041f2a7b6d281b42d71b0405e01e73e11e91ea01ff002ea55c15bf95b842a056fc7996f479cef800638c18e406399fe818e7062b98e818ed6f37c50ed32e77e062c018246ed6ae7665282f843c062d96cf27b7228143c67e6ae2bb47443d43e6af76b1ad4662fa2fb627060fdbd89dc18ab2fd0848dca17616ecc8d6f407f806394bf0cb1dfc18224d5e82ebb27edec12fd2fa2fe2fc3202ff5b93215bb0018bf0638018e17f60638c18aa4f0218d9b32a0e90731c18ac29188b6e96eb7f8062c96bc6898d002195141532658432a0594a1c2c17356784a8271621060e4bd46f90e018a52ee4bee108641721ea9fb8b05cd56b922f70b32f82f92eb5b06f1060b1bbdbb80062e418ba062f1fc018bd06291aac1893a8032a5881c963219058b8c883841ad306291b89dd1dd5fe003b7250143900ca9570558dafdb85fb818a85a562a6a046700eda970402194d81dcb8639051f8b8099d9f9cedae4df5ff9046567f060bc187b442c4bacaaee19086416e66e50608c5a6db74a04a83edd086412ec182a0bb5aa94b25b210a8120bb406f318be210edc6c1842b71b05690bb16980062b418aefb7320904b994f8032a54010a12e652500d864504ac8b9e97218a8157f5a10018a50629818a7
  | 9 => 0x41a21068899c818a77a86604690f7062e419eb067b0187d061fddec18a40098630057a5c0b31e0d7654390419b077a1ba76542090419750a50a942080419a71be76023edb75429076e1c4241671408146a57bf6e188641b8fd76a0508851e576bec9fb8b058e80067d019f586cb73a0550be067802ec01cff83a07840067c419f20fecb98043b2dd6010ecb9480419bb00cb87105fe838c182c0ec86580652e18a81dc86219040067a419ea061c419a0066d4fbd8900067a019e9067a818ff067b1bfddbc32e59201066cc1928622061a8fb419677f672a06595ca41870065d0186d0658400679819e7067a018fc067a418fd067a819b13ad3680d8764804cc018a95aa6d89d0c02f819b1066c81866062881d819264eb00edc8604193600a6545041ebb5cc864107806473d872a041d01881854a4186300fec810723b5da815ec63032bfed32190403f61c013762352340679c794193a00d753107f20c86412a3066c403b60d410087103048cc18a06f1067908ddd5360ec132600ed53504032e0cc12f816e73452f3af2f96367332ef4790fcb6580655320ec13281bd36000a5402054d8192dcafd75a06972d8e810fca40804bd8193d32b3a1063913f2e5b60ac1b63d82b05498298c82010a0fcb981904af8d9c0066ac19ac066b418e1066b818e2066bc197633e0a4141977065e1efd0fd3cd1c019b506182ea0c86416e229ce81927a64b83b05952a0ec12f40019a7066a019a9062f418be066ac19720a15d7a4fc828019740619401cc814118287b5cc824144f4edd87421905d4c19aaba9fd8b05ebc18bc0fba658055b9ba1f1850019a10669019a5061940361cc81732d81b04ce09a00065f8197f0668019a1062d419a2065a419a85f1065ac18bf06085606691c4f7062dc18774bf00197d065f8197f062cc18b4066841968dc8730904cbccc7721c4241065a018bc7667fe7af4c01cc40414e276606680190c42017664f2062cb6e10c6414b92e4061c5543f0a900197a065ec03fb6cc1fd7320904a00fdb7504ec8036dcc813b0001972065cc1974065d418a9065d8193d0a472506c064320804ef02901a8193e00732150418b1098730805ce9fc81a9cf61c681fed730905ccb6c6c1fd7321904035cc8c1736065c003b61d4100fd87507fb4c82417344e07730fa965804187f064e58d929faa7f62c12b1060f98e45fe9ae1d281a6c874a058e4463c529871a07610c42412632640019600658419620658c187706590192b5ea7f55a23ab2f34f17fb064b5ff818a17e363b00ea987054ac196532a13b4ec138e995c84db3b07213b4ec15bc0a842080403b6cd41a9fec8a04ea59fd5f81976dd0824196cb74a07b2ff5ec10ecb95805d881c9d980064d01935064d8c2b706484a4785713750e54b0db84219042a59e402dc40c1370001932dc8fd7b06e7261e81cb9ed7b043f72ea013e9062b55ab72e10e41626ec8fd7b0772108641a6ec84a040064a01929060f8183f064b018f3242f04c8f56a373063d018f5061a40190c901060ac18796f27aa733061817dc187f3e9
  | 10 => 0x10ca963804196c7be0fa963805fb9885b8dab35d8c8641b76321904196100fdc8505ef5efc3ae98e0106b0b806b89ba418f07e11660698dcf01aaf068a8a801822320541a3a060841aa5486c02068ec1fc006aec1abc06af819f206afd099eedee8193a065e44e02e72e75dac1b9ed76a042062d84fc3893c5fc4aed7f480ec001ab806ae41aba067b81abb064d83b5d96011db9002190d41065c4ad653218e8106aad1897e5bc43b250a01065802f5fb296e1ce81ecbfd8b041a32001ab106ac83cf23f5da81076065ac1a7d17800fc985044d4193b0fc942804694cb73a0652e18e811775818b9001aab06ab019e106ab819e206abc1929068b45844b029eebb5da81069d81968064c44c058ce9019365340eb9428054881e8006aa01aa906aa819be06aac19bf06090193106094192e63a6fc0658c1a74069d41a76069fb5d950241060941a215ab1636736aa06a801a34d86321904037219c10fea54805f98fdc63219041a4032619c10e4128c9fd76a045a43f255201ecfd76a06572dce81a5ec63a045a00294c901062a44777063eae9318ec113a060d41b43ae54a0106b011fda9692e18e81cb8d76b040069d81a77a4c863a0657218e81064bc98c3b2552016af001a72069cc1a74069d419a9068f419ef00a9634041a3f7ed654963b047063e5ffc1a660698c3b2952017ec7f82277eda5c873a043d00069b41a6e069bc1a70066901a71068e019210648819240608018fd0ef1c1a3b0669c19310ed76a064d10989d419ea654a63b04037208c10b37e754a963a05aedfa01a602737e73f6222954c82b0697258e815eb43b001a67069a01a69065f41a6a065f81a6b1606a94b2741a34066a03f99cd2e83b72da010edcb88042a0032ea4c13a925184cb173a66e4066a418ec063a2d971d2c14ed066c402a550010095437054ca606c10b65328042063d0de02fc19bc001a3e068fc1974069841a620bf00ed73505dec3cc1a29068a83d43d92d5980e4b6001a3c068f41a3e065c81a3f065cc1a600689c0321d9010f10689c1a28068a41866065f018ef4efcba982905fe82ec18bd09821080721bb4ec100c8635043c01a3dcba821906ea7b22c106184196e068a18851e912656b500a8320041979062f01873ba6c73b040298c9814aa0a6210807ae7f62c10674a90feba4805ad52e419bc066b419a9062e018b5001a2e068c01a31068c8db820638818e3066c02b90c47b0dd40068b41a2e068bc1963068c01964068c419ab0e30ae067e9a843997842ac3ee95201001a2b068b01a2d065841a2e065881a2f067d82841999b51d849019f8060d818aa065f41a5cc1bcc18e006a0e15737eb638060fd9f3b67f5ec17680e20e30ca964804183e0fa964805da03b6592010605685f3d9632190403721dc16a52019a376a0668819ee0af1edd908641d76421905da46d079c99c34159c8895fc021908c10f0001a21068883b018bc96cb73a058f19940067fc1a20064d419ec567060b0197f060f84c1c9418360019fe067fc1a20
  | 11 => 0x127c001b6706da01b69069f41a7e06dac1b327dea44841b3306cd01b350688c19e706aa029c19f2061901878061d5ccc1ae1067a81867069b41b6d061a41b3a067b419f006b95a981ae406bb8be46c87d71b06e1f5c6c100d8713055f16c1afd6e01d5285ab01d94a018790629d8d01aee06bf41aef07806af41e436e5da01001b6206d8c1b65069e41b6606cb4182e063ac18f5067b9e903f0281a06cbc1b300678819ff06880182f3028819ed061cc18700f9fed765905cb41862064ac192d38186106180193e3c1a67062ed9261ca81064b510abb84d63b0402a5910106ba0606ab044509293618e8133c06f6b8cad864a04006cec1b3c07876706ca02899f032e50a010af36f7c391891ad98959f989d8a11ac29c006ce41b3a069bc1b3c069c01b3d06c9019b73f877b5a40f30770864328041b250658c19b8067d419f600963260419e2060d01865060e5c8d6819fc1838c76321904035c854100a9624058cb5c6c1060e003b72d815a6474c74d72b0402a50801069f8cb9ec16e819b73f6c86d71b04e06ac029fb63ddac1439861a05cc03ae90a0125696e9358ec152a431a056a51890ed184006ca41b2a06cac1a3f06cb01a6006cb41af454784197576b5740e30676ba06bd81af7066a419e7069a9af9cb1f801a419b40609818376f506a8c035d8d41060a41ac6959bc3b658e0106c063cd9a018270609848d106cb48f9ff018f40b606be81a7506ab819ad066c01aa5666a5ed74a05c45efc189fe4606ea5b963a041895f83ae94a014a806a9802a548815771a91e2064e819af43b32143adc8f76b050cd684006c841b2206c901a3806c946e41a7f069f81821060801aee0668019a17ff064941aa8764d73b05bb118887a0129064dc18fd066b03b61920107700db8670419a5073333db63209055c36e3ddac10a6064a59e32fb5da8163f94cb63a057a019c006be41afa06bec1a3006bf41830060c4bec19b7069cc1c697ae528117500543200419a30ea5328041925060a85f02a41a7863a069d8194006bd41af606bdc1a2b068b01af906b811dc4c4361d8e01066e003b61c017350ad06b8019af065d01a34069b44c13065f9fc01824065d4197600ec87305fc9fd019f80659aa721d68112f065dc197a069bd8c01a6e52953d069e19b15959ad0bb2b61d2816387630ca4328050ec9063f818245bf00b9764041a6f069e3fb6e0241069e25c6e02c1001aeb06bb01aee068881aef00b873204cb81ab7066a2e1d086411f5c8db76a0598998d480b9c5b818ff001ae706ba01ae9067f81ab206bb5ca54c82841f81ab306ad41a2076b965a058f81a3e6f2065c4182b43243d068fdf941aaf06798aa835b517e001ae506b981ab2060ad8fda91981991988006b901ae50fe0698c1ab06ff06990006b8c1ae406b9419f906b9819fa06b9c1aae17a6ed12217907716472507ded8fd7b041aaf065881a2312517b
  | 12 => 0x13a936dce8100b6535041f01b725f2cadb65a054915d15e03f69520117d52106d8c1baf06db41b710fb001be506fa01afc06fa41bb006df83fb6ea0106fb81a79069f0021d8d01123069b818e006c901b848418fb06a95ea372e0c6412d4b0e99695cbadd360ec11d4d57841b3f06cf802950c0173b73d06d9c8c0bd18cadc6c1001bbe06f801be106bd41ba9064e419380fe069a418bb5607ea06bdc1bb106ec85d5e8c193b06ed15a01b76064f08995b98cae06c10715e75bd00ca654043b298e01568a5db63a042d803b6d941b9d876a055ec006edc1bb806ee41bba06bb81bbb06e88b241b5fe58885c41ba406e941af856e06d901ba00698818e57a3068e8cec18f9063f01bbd069801baa064d0193523d066d0235f8dd001bb606edc1bb806bb01bb906bb41bba06e841a34064c419307f81700f406e8c1ba4067881ba906ea8182b060b1e898adbf81bac4f857806ebc1836b4c863a06d3258e81b95c73b06e931cec14780b10eb954804291ed068d8b18c3b27ddac12c4f8006ebc1bb006b941ae60dfc57e81941b7c56606cf0ccc18f1b4c873a05857011bd8006eb41bae06ebc1ae306ec01ae406de01924066dc03fb6d41497dc5981881b7806de41b7a5b63fd0ec068dc18a906dd41b250f1726062b018f111c8c19bc7b9068d5ff5d9c1ba206e941ba7001bab06eb01bad06eb81ae206ebc1b760bd7ed5f61650e906106de01b79068ad6d41a36062a018bc062e41b74063c43b818ab0cba638041ab0063bee9950a4136d7b6068c9ff4581fe8fb41b7f06d854cc192606080192706af6d935cec10848c19a5186c54d43d8006e9c1ba806ea41baa06af81b7206aac19220648597e90e573806dd01b7506899ed02a1c801b7a7fc5b106df52cc1ba0132575cec10791346e7196f4dd7b23ddac1032b619681a5d863a054bc006e841ba206e8c4b802d9514106db01b6d12e6e136f0d98c1b6f73b3ee575cec10a466d03b2fddac100cb86604490006dec1b7c06df41ab106df81ab206dfc1b667bd5e61350b90679d106da01b69067e819fb067f01a3806af01a26062a4183206ca01b647676e3074067f8187b00975450418bc062fd3b01ba07a700987560418bcca4d73b069321ce8106881fae92e58e8106da41b6c3569018f3202f41b6f0985328044900261c901063c819a417db85d73b05cb84ec19706a095b863a041aa60fc076065fe932e0a8116e0b5c6c1076322001b6f06dc01b7206dcc1b3a06de9ec44a4196106cf019ef06de42bc19fa061f6e18c864173a061bc2c5ba018b40648c55780669c3f43e860a7a4cb63a05cad8cadc2c1001b6b06db01b6d06db81aa206dbc1b3615eb44941b3806ce419eb06ab02ac19f6061e5cdc1ae5061b02b819ee6e5061a818b1064801b7100edca205b9419a306cf43e40372d8c1067bc1af0067c81ae707fa5cb64a0418214396e5
  | 13 => 0x41cb9781ca006dc02e3b61c864100e7435041bea07b17206b941c23da6e74b04db43f699601edb871907b6e1c24100fdba404ef8dadffbf6dc42411a9ae0ca81a62b71b041a6e0c6210804e8f1b650a8106ccc00da62180717698a81065896001ca3072901ca506ee41ca606ee81ca7071b82b1ce418a200cba5405262c181c6e071bc1be3060d01b3706c06cac1b2500fedb4043fb6d6010a707299be40372d40106ee018a25eb3370602be7e67ee37d7f706fc41c81cc1ab30750a4076d96e73b040071f41c7e071fc1bb3072801bb407285491db41c6a06ef97a76ea6064106ea58dc1933001c7b071f01c7d06ec41c7e06ec81c7f07198290197a58197b1f906cd81c67071a01c6906a981afb06ef018a800c6535041a7d1bce763219041c6f5cae32635cec17bf074c98d74b041afa066d41aab06991fc0cc81c6a13a7f16224c1be5065a99d1106fd419bc07e06fd149c1c60c5d874a041bfd62359706c881aad06ab81a7306ac31761928106ac41b7176d928100ed86507b58c424165cac3f2e9601645bd4a6186810c521080717650a810dc92e5358ec11340600611818c190006e881c6f071c01d4ea0036e95010fdba58041826603fb65601060d94e73b0400719c1c68071a41b7d071a81b7e071ac1c320700678c7e01af00063215047d869c7f41c33070d01ae6070f01c39a9fed8a057bf9d950e412690699c1c3d067841aea0fed7680419e106ef4a881bf006b066941a71361ce81ed871090403b61cc1067a54e61c681068f002a4c9015b13618e810a9210804784294c420113e064d8018c40c12f9ed861090713654a811fb6ea62414a4ae186811bfc4db92a04196f00edb95076ff9da8120a001c32070cc1c35070d9b06f0fedb98041bfdba4d73b042c83f2e92017eacbfed9a072e7fa2c1d95e73b0403fa1d41fe732190404ae975cec1a5b863a041936e39dac1001c25070981c2706cec1c2806cf01c2906fc01ab706ae81abb625064941bf206fcd6ac183206fed6c826225bd5b04ee77e06e8928c0070901c2606cec1bef34590192100a6530043a1d960165ca63a043f298e015a62b2bfb6681d9e876a0713658e81c5d964a040310c9010c5432804310842011b006dcc4001bf806fe41bfa06cb81bfb06cbc1bfc06f8c183a6631b2062101be506f981aa3063d41aac06ab5d8018f8063e81b7a66c5ba0609402590d4123513c5fa06fb57ac1bb35ea1b00646a637b7365ae1ae06dc432950a01001bf506fd81bf706fe01b2c06fe41be02818376601af7c1be3064dc290c8201126060801a7f063c41bfe06aa41bf106e852f418f4063cc18f6064b01ab87b906ccc1b6e5ad5a4060848c803299101632d81b041bb95818635f200d6535041a2e069dddb32fb5968106ce02a55a81b6c06db952e58e81954b63b05536d8e8159ce55001bec06fb41bee06fbc1b2306fc01bb7060b98dc699606ee01bb906ee81aa8069b1fe04b01a77063a418fd063e81bf606a841be906a8c197f7b8063b018ed06306bc8192406fdc1ab07b106cadfe5af03b698e01381ab206f847daf876a046801b630688d5983f96f02a01b28
  | 14 => 0x117b133067b019edc4d962a043d45a45a160fca548046ac7bc4ffb618824106aa819f6001d70072981ced06ad01b7e074e03881bfb001d6e075bc1d70072901d71072941d72074e45dc2bdfe41b01b41b81bc1aca074ec1d3c070b01caf06cdc1c23062d8025d08c106fc03cc1b39075cc1bf806cec1b3a063990a01ca6068f402594d81063984a04b5090eac18b3064941a3f1e70b3072e81b303730739832550a0106fd01ce95fb06deae975d2c1069c069c2f82f418bc642870b041ba106df81b7d072ed4990c281069851d432948201281a612c5a50861c2c113c0f813d0f90ff001d65075981d67071ec1d68071f01d69074c05b9cb1b9d890299fc018c29419003fb7101064065061074c41ca512200973230419280678c3fb2da01762062a8e843a0399ab018a906fb4c76117fc65d74b0418ba071e9b9c2a018bbca9d73b059f429802994d810fca658041b22060dc19b106bb53f59c0ab32a7fa2c113f072dc1a75626fe87309072e7a1ec1060801bed6abd96e83b04595ba818b2073a54b83b041c77072ac582592dcec113d001d37074e01d39071b41d3a071b81d3b160074f41ab20f98768041d2306fd01c775ab06ee4187e071ec19ee7fb06fa01d6006fac1bec06fb40321d181f983219041a6c6fb67f0b8734756b56c8032e10c10f1fd83219045bdcc5a896b81cb00054322044e01caea95b84b0403610d41dbe876a075d3a0ec1073d96f5ae97db197612c1965d84b042e1b8daec3fb65a01073c5b95581ae41841943c5db94a041ceb001d29074a81c3e074ac1c3f074b032a54a01074b41c655e60ca9428041c6706ea432a4ca01601bb76d4cd4c5a5e35e6626001d24074941c3a0749c1c3b074a01cef12d0648c195ebc3fb726010fedc68043fb712010fedca8041bbb073b41cee06ef41bbe0718402a615c10619c2942bdee1aa41baa1fd062c41f44f1db6e9681c6dba5a056d42d02ec036a140100da950043fb696013390fed858042c418600a271761be5b068f84801c766f87be06eac1d2306ebd7881ce2068c43fa1da01dae876a05abff2e04241624666c5da64a05ac01c33c5d974a04ded9721904a0ca9728076a7a1ec1c5da94a06ea508641a94b73b056b53f036a4ca014f90c6520806a4ee06c15a95ac5ec001cec073b41c21073b916a53f762706e0d74328041c3753706680372406fd8f56f5fb56b101ec507c072ac0073ac1bff073b01cb3061841c21066e01c263d8d01c365fa52ed94e83b076e7a1ec1721c6db94a0650ee06c10729819bd077076001ce5073981ce7072b83b15843060f019635fc001ce3073901ce506fe41ce6072b43ac1ce80fedc78043fb71601060e4196006b5f90e7001ce006fd81ce306da01c200e606d881a80072f81cbf073801bf4073841bf5073881ca906dcc0361d0c106d981f81ca9072a81ce30e4fdba98904183506fd436e99601060d72a75d2c100db877041c27102c02bf6e3f9ec1db9fe8b041a3e070bc0072d81cb7072e01bec072e41bed072e81ca106f676e39cec100edb850421d0ca01
  | 15 => 0x41deb063731a6fba5a041c757ff7403f29981078075981da4078a03f190a010a90aa0ab001e64079941e66075e81d7b079a02ac02ea5cc1078bc1e30073fc1d2122d3210cb9768047e7f6e60641db9ec8b07b72e624176d36e071b41d6c077846940078f81e3f079801d74079841d75079881e6e5cc86411786b6eba1ec1073e81d7d06bcc1db407988a07e062d6eba1da81ba9e87b046801d67001e39078e81e3b075bc1e3c075c01e3d2620a006316b00ba541041ce41a5078953a41cf6075e46ac021cc44100a9845041c65edb83190402610881072dfe1d08641e87421905b803ebb610864113a075ac1dae00dc84307fa1086416f8ba5c84b06e97a12c17e5edc810907b6e042417e6739942c81b041d68541dec6e300b954704592976e528165db94a044b83fb596011307837290a013019ee7a1da810feba680403fae88100feba60436e58e0156996e52c106bcdff01cff0dca658043698ca01529b25ce81639a6ec94a04385bd01a38001dfa074c01dfd074c41dfe06100eba95076bae52817002e951410bf074c41d35a42b81b0448003b6e98100dca43043690ca01641d700fda428044b403f72901a4cb73a049e9ae772fa1ec1fdc8109041dbf073f41d65b97c81b058cc36e59201642971b0436990a01001de9077a81deb073fc1d20076d10dcae87b0402e5d14100ba9770402a5d001076c81caa00cba71059729d281edca989043f7196013b9dcfebaa041ce0eb9f87b0437190a01d6eb94a05932dce810d64328040076e81dbb073c01dbd073c41dbe0769478c3ec18650b80fa0b90ba0bb0b706d0769c1922068e85801c650a4401933073cc1c7e7ba6f713e064d1d95ef403b6e0417b81fe07c1f6068b1dd29ae1ce816ea07c1ba061f41c6a071b81c6f06dadcb9ca06ec3cfb6e08641064bee5ba0ec1172bfae6816f3a54b82b046ec1d31075f42b19f41d76feb8109040076c81db3076d01ce9074c2e5950e4100db963043f65960173b1ba075f403f6e501075881b2c074a0fd86dbf6e042417258ae06c1001dab076b01dad076b81ce2076bc1d761b4071801924466073901d7e075fc1c36341d7806ed81c6916706ba06b43fb65201162064901b6aed87429051845a81b03c4fa329b5cec15ec20196100a63240403b6e5c11737fe00db942041b2c3bb0f910dd57ed862190419f8a54b73b048853001da50769819ab06d9c3b81b68001da20768c1da4072e01da51aa1be0738818e8601cff067d41c2a5680709c5c3b618c641066cc806b8819a9074b40075fc1da0076841da2072d81da3075a86a01a67070d01c2a063e10e81cb8075c81a6f51bac1d6b075b01baa0738003b65d4143013a0689818f806cf8ef403b61c410639019361c6e85b528aeb6596814c5d418eb1feed96319043f81cf9320063cc298c42011710668c1c23421170069d41c2013a16e439542631b045ae92e54a81074940075dc1d78075e81d7b0758868018f0432075a81a67070b01d64075944cc5063c419a0068803e838f2b6596817230ca521804b8e96e0ca810e806ce40075cc1d74075d41ca9075d81caa075dc1d3e070a04d01d60075841cb406fd84f418ed1419e706ff04c13d81bf906bc01925073b41af10749c1d20
  | 16 => 0x51a9dc84a041bfb06fe81c30070c41c32001e6c07ce41e6d07ce81f2133f00dcb94041f26076cc18e8ec73219041d7c07c997bc1e6d07c9c1c24079b25931cec166d66e0952108041c2d060dc807cabfb1c424100fec75076bb2e681326079ec8db6d39cec11a976d0a81b42c71b04007cac1f2c07cb81f2f07bd818be06da17fc1ef8197cc9f7b210864106fb29b72d281dc8fe7b072d39cec12fe001f2607c9f6bfb268107bcb25ba12c1da9fe8b043d4007c881f23078e01e3907bb41c27079d01dae076ac1da1079c14a41d3607a81c901da9074dc9d81da0e764209046e41d2f2fc0709c007c801f2107c881f23078dc1f2407bac59c18003b6e0c107bac1eec07bb41dbd0e1079e46ccf981ceb073b01f282c03ae1dc1076d03b7adcc864107c8c8069d96e01e36069d49c7b72e1e4113ba9fcb8a06a72e1281069d83f418d48419e100fdcb7041e6b2621e2fe76549041d2d2f31b00cb8648040078b01e2d06cfdbe01e64001ef507bd81ef7078ac1ef8078b01ef92fe13c076e803ae1cc112607b801ee1076c81c2c0b607aedcb83904ee81e317bd00ba947041a6f7320fd0dc6528040371950100dca50041b07d81f07e41c69147801deb6fd1e8009642306a52e0ec112c12465a942a043bd7ec007bac1eec078881eb6132069901e2407ae04a839c3b83f17e83e403699101001ee907ba81eeb07bb01e2007bb41eb42f2070b81d3607ad81eb74eea76543904a9836e9da01526ba73219069535cec1654a73b047ac1b35069d87a81ceb075b49f1cf01d7aed98329047b5d848d41eb5fda9819047c8187d06080007b841ee207b8c1df707b901df807b941eac2ea128075b47cc2a48d01ead07ab81d7d075fc1bf92019752ab00cba8107b72a06410fe27600dcba60402a604c1068d8032ea4410ca9768041841ee107a077e41e7d0a90aa7230a20b50f30b6001eba07aec1ebc077c01ebd077c41ebe07a94b8c4841bea06fc97d93075981ea607a9c1d78065b8a901b28271772487841d700a956c54a873a05aec1ebf06ca41e3607aacb1ff70488407b068c5dcc1c600fdca58041d63dcbfe8b041e3e38007ad81eb707a843f41ce40748c1d36078e3b721c641ec8710907fb21c641063a54e81e3a077ac4e81d3eeb9631907b258c641078a76ffb2681001eaf07acc1e7ae873209041bbe0fb87680419250feb958041c3300feb87041d36fe87109041e31001ea907aa81eab076fc1eac077801ead079d0ac83c0aa01981d7d5e500943240478c1e75078881b01af73ae5681dbeb95a04025d0dc1064ec37150a0100dba500531aa00ba6570402e9954100db6500428c1ec5079c41caecb94219041e210e3074cceb83941cb3da9ec8b0436a59201001e7c079f41e7f076cc1ea00799c38fb72e06410adedcb809043a1d8e011a30eb9878072ba1da81076d41e3900b9803069b2dce8154cb73a041f41e01df10a2077ed8ca602c10a43a806e903b290a011a2077f40079c41e72079cc1da7079d01da8079d41e3c27a0b800dba6205be06d8dca9421905be8025d0881078ec3fb69a01075e81da665a964a041abc40f17c654973b041cee64e8dbe5976a52810779f2a7e1ec1ba9f87b041e73
  | 17 => 0x41cfa075e4ca4684edd0f05131001fbf07f801ef507f881fe3226dc8e76b041fb9074841faa07eac1d28075dc1cf817f073dd0eb23f9da8112e3b4c95e73b04007eec1fbc07ef41ef107ef81ef207efc1901bc307e9c1fa8079e41efc079f41b23069bce94192007edc1c290f3065d81e3107e901c72071d02321070ac1ee7061a4007ee81ef107ef99dc1f3c079e01868001fb907ee81fbb07bbc1fbc07bc01fbd07e90f881881b41fa507e981e75079dc196c079ec1a6d3a300a9760041b68070983c03c93881fa1ba74219042e03dc02a1d18107b95aa81fb2061d43a49a82a10ca01672078ac1e2a072d1fbc1fbe07ef4182b1a31a40618c02e1cd817fa071b81ee2078fc032e5c41069e3727e1ec12bb2ed079d41eec66207eadf06ff7fa0c82411a3078ec36e4ca01061e478c6981f3f341efe101fa007edc1fa2a9dcb4a076a7a12c150ad45001fad07ec01ee407ec6e4f206c107c8c1f3b07bb41f243fa7ba0db952805edc1862061b01869062b0007eb01ee007b841fae07dd6eb72e68107de81f79963b81b041ee9061801faf071e03a5b432a0418ac0728818a90728018aa062a00241ead0f206c1072801c7e001fa607ae81fa707aec1fa807dbceb47ac2e01e2bc94e83b041db107ac81d2800a942404d00b943304af803210d4107af89a17e01ee10dcb928041f6f7e4364db4e83b041dba070de4ae0c681079e840083103041c6c07d981c7506e071dc1ee82a3070f81d01c05c6d0b206c1001bb7076cb4e83b04bac1c4007de01f7907de81eae07dec1eaf07df01f633a1071f41eea5b6301f65078d81eb907b9858c1e3a3620b02be07d841e42e01f74009842605dd15f88ac36a50a01077b14f81ea777e1e01c1da407694182f077e45941824742810b041a3a2b0268078e05afb20c8241077fae5320ec107d8c8f01da807ce81f37a5db64a072fa1da81278063001f7007dc41f7207a981f7307a9c1f7407cec6dfb72e924107bc5ddc2e1d920106dec1f3a07cec1e2c07889ff17a41cac338770076886dc1d7d4e6077e01da318c944bc1b81da41cae02e51f41bb936407694d94520fa82fc007db41f6e07dbc1ea307dc01ea407dc41f381b4281f7724b30b80b841f3907ce81dec07ab81f7300ba943041abd641c0cd81ea5070f01da407ac4290ac81f3506d0ac0b94208041df5768184b01e7c07af41d7f076801ac88c1da1366071c4c881d792b4bac864a06eb2592813603e5dc9e76b042e41bb3c94e73b0407a17ac070fc1d7407185ec4007d941f6607d9c1e7b07da01e7c07da41f301ac074edb8749041f6edb8ec7b076e3adec166edb8ed7b04ad0ad41f2e077fc1ea212a07d9c1cb9381956819cccac1aba07ccc1e7a07cd01c31074b81ea6070d3b6dc42410782a617f06bc802e151c107ca058818290adc6c174372e160100a64230418ef7a27775fa070ec1d6a6300779d9bc70778ee5b1d2c107aa41eb307a9b6e79d2c1fdc710907f9d08641
  | 18 => 0x400a1d828772bd068cc2863a9fdc8a042e1606a84eeb862190400a1cc28740a1d8287747cdcbf76b041f2600c987004283e1d0b51a003a1cc81466dcbfe7b07727f9ec116716c076b41ce63e05f1732b71b045c5cf08daeb76a0480a624b00286b0a1b0286e07e891d0acb72f9cec1076b1d0a0dd3426a4cb32a053f4e5ea7fae2810a2feb321904814b736d8eb76a07f72c42411218b2c6c10028630a19028660a0b929460a0c01e2c078c693618a81d86eb3b0402a7072e01a6cdc8eb7b0618adc6c1feb71090400a0f0283d0a0fee1b9cec100eb86507ad8c8641079901ce70028380a0e5185a00ca94704282407114600fecb50470fec948041d7407a0028340a0d428360a0dc1f6b0a0e01fff43d07dbc283e076bc1dae4be07bbc28210a09828270a0a0fc419f158282a06e0a0b76a7ae2c1075d3ae3ddac1075c7727ee2c1dcfeb9a06e3f9da81b95e73b0509400a0b4282e0a0bc283007d9028310737c207fec1fab0a0dc1e753ea072850a01c2400282c0a0b4282e07d88282f07d8c283007fdc9cc1d630bf075901c9e07fe01ff907ab41faa065b0029d504106afcfd41da7071f0dc436e9d201071e028200a08c1fac1655925c18a806e8c1ffc26908282507acc1be50028290a0a8282b07cfc282c07d80282d07fd10c89c01aee07af41ebf0a0981ee1076f01ea7341bc3729520112a07fd8d07bac1f6207bb4befb720c64107e941967065d41da3065a81c7826707ff4407fe01fec065ec2dc1da407ab43e41c6407eec1da507e841859bc1fb4063fec810906d8b206c10028240a09c282842d26b1aa063c85b80329944107d86972dce8123300fe873043694ca0100dca42040369950160ca0007ff41ffe07ffc282007cd0282107fa10989901d3f42a0ff0633c1feb07ea81f7b064f41ee007ddd8881c6e07a8ceec1ea663c06b881eb307fe818e67beeb8321907b20c864107b807c4196f065a40371958107ce01feb23a1771a7063a0007fe41ffa07fec1ffc07cc01ffd42226007dc01d30074c57f84c8032ea18100ca873041fe307f90ed432e9da011b86351312dedc02a1cd8100a983304187207db051019af074d81fa107db81e7a079f41eaa2e732f00db65604196c0db542804007fc41ff207fd01ff5074d01fbd07a9fb6e6064132b066ac1968001fef07fc01ff107c941ff207c981ff307ee88d81ea3541fbb07ef01fbd075e41f6d064bcee41d6b0718c1e78061b4eb01c640718036e9520107f901d6b079d01fe06a93e907f9c1fa2075b01f6877107dec1d30382074c41fe90c1ba91b0001fee07fc01f2407fc41fb83f62345f60ab074bc1be4071982e83c8372e92016e007ec41c7257507e8c1de9079de92d8ca81079cc807f8c03fb1cc100fec77042e42ecf82d8b1c6c10feda48076db9cec1a4db62a04007f901fe507f9c1fe8070841fb1cb6e73b05aaceebb21886410bb070e8007f841fe207bdc1fe407f948a01e3f06dd6eb25968107eb01fad0793aa073fc207e0ad42f42e
  | 19 => 0x10789c1f6c33a652871b041f6a078c428a806ff418ac0c3a14b41e6e139cec10ad12343c0029340a4d4dec9f41b750a48450e00029330a4d029350a4d8286a0a4dc28fe53c37a7449c2d1c07e80292007fc428740a4f41ee70a2c41e780a2c10e81efe07ed828fc07bfc2939481f20072b029257ee0a1b029283721213360a0b8e876a04a23607d07ef8707ef0527b3620be072b83f694a01edc843907ae10864106dc000a4b8292f0a4c029310a19429323750e00a3ec28fc07ce41fae07fb14948dc7dc3f03d03cc1cf6a79d2c1076ec287b078b98d0b0fc075e03f800a4b0292d0a4b828630a3dc1beb0a0801ca90a3e41f3707eac1ef5076c402a19481a9cb74a049cc28fc32d0a1e03e0183967e0a1f19dc1f3e141f3f0f907d8000a4a4292a0a4b0292d0a3d0dc01f6deb87109041d5e8c28f507ea01ef10647af0a2bc8b01ef62b4eb8631904eb800a49829270a4a4292a07ec0307f853f53f02e3727fa2c1679075c001beb94e73b041d6e0f40029220a48c29240a0e029250a0e429260a3b6e321da81cb86549041e6800cb86304907db028ec07ca81f7f07ef41da407dd01eb30a3c6a62dd2c12a107bac03b21d4100ec865047a41f2d07cec1f2e076a8286a077f428a3e76320907b18c864157607e9c1f5cac1fa6b94c63b041fa30028f80a3e428fa0a3ec282f0a3f028e352133f00b8764041e028e40a3941fb50a0e029210a1d41e3c0a1d01f7aa5db84a0428bf0a3f01e6e071bc28e87b1077981ee33354b2a9fdb8a04037294812c28e907cf72e108641cb84319041f2307da01f6707d886fc031cc8c1a5db74a076ffb1e81fec320907613b0ec1064065077a31d9486410779763f1da81441a400a3a828eb0a3b028ed0a08428ee0a2d53cccc7b72e1a4100b98700428f20a2d428b607e982829b974219041f6a07acc28eda5d874a041afe07acde841db6392887b01c6377e07cf3b72dc64100fcb7305c8c1839060e8607600feb77041bc1f01afc06c903f210a01076f79d948641076e8497ae190e41062fc00a2fc28e00a38828e30a2a8c992d828ac07cfc1ea8d84e73b04039d8d415772f9dac1076dd5d41db5066b6192dcec10a864280400a2e428ba0a2ec28bc07fc028bd0a291388c8003b72d4107db01a028a50a299da41f7607fe46e41f3b00b7425041829eb74219041d6f5c28bc078b802dcc84107700eb87507727adec106bc1db81da307a8297721281781ac1fea06e46e843cb1b041add0b2c6c1842cb1b05ccb2c6c107bab613acec1c84eb3b069771d2810fd84280697610a810073103041da3edc710906dd948641075fee1948641d8fb76a045c9ae6976192810a96418061931c6c10028a00a28428a20a28c1fb70a290286b4a92e7077f028ab07bb4286d0a1b81e690a1d828aa078d0186343d073d41cf6076f81cf407ca41bf90a1c81eac73b07ee42873079c81e39077f41f262bf43c0a1e41dfe0a0d01ffa0a0b41de206d28bcb86219072e39dac198a862a0456650b7a4db82a05bb82c71b0763b1da811621670a08800a1e4287a0a1f0287d16b0a19939c19c59ae3b1da810028770a1e020a190286c07a905
  | 20 => 0x17be081e670610a4ec2866078c41efc07ebc1ffc0a6c85d16074f81d6a0029bc0a6f429be0a6fc28f30a78029a75e542384b432a040210c901b84210904286b077881f64079b829a50a69829a70a0e4287600b84370429e00a407fa41fbbb8721090402e60dc10a6f02861b9321090429a70a6a01ea50a6a428ed07bc81df81a30a6a81e3e7b6c96e73b0403254c414ba16a078f4cdc5e73b041d3f842b70b04c074c8032cc90107eadcf803725401216420a041fb5566964cb2b041df4530a5d964a0400a6ac29ac0a6b429ae0a38829af0a5d8fc874028660a5dc29780a0a8286936d0a0f41db4077c48b74210904916107efc1f760a6c01fbe07ddc1d230a38c1d220a3f0fa4eb65ae1d281062e0abbb72dc241071bc1d35074a01d01e66dc9eb8b041fa20a2fe5b2cca810029a50a69829a70a2ec29a80a2f029a90a5c0a0a5c429720a5cc28240a094286307db82837076b81f30077ae5d084241e742109061d08424107e955b03a41fb707db829a80a0b41d3207ed81f6f0a5d028bb0a5d41e720a0ac28a60a3d029774e8078ac2920db6e74b04183e07ec81e2b14c4f54ed07d990f01c7d075e829660a5c828290a3e4d889a32139cec1073c6db210a81073c436d88601078f000a5f4297e0a5fc29685a606bb8f27f0a5a829a30a80a5bd2905ac00a5f0297d0a5f8297f0a2cc29a00a59d694f8c1a85c01fe90a5a428bd06507edc1f6e0a69c3f41f300660a69828fa07b8428f907ffc29650a6881ef4073d4296e079b028f407da4eed50dcb868046705a403b2e0c14a106f902941fab00b8435042a029c2a41fb5232e0c42410ac652831b043bc1e720029760a5dc29780a5e428ad0a5e8296107dd829a12829630a0d028b04c28e8096432804297b07bb45060c01f620db8428041fa5b84ec3b0498028c1dffb0c8641060e800a5c429720a5cc293c57a0630dcb848041f250a5ec1fbd0a4f41fa300b8745041ba507c8cc8c29750a29c29610a2a028e72f24e126626ab96c84b04296626000296d0a5b829700a29029710a4e15d9921d8e810a5dc28ea0a3a41fb90a5d9f9c1f2007e80bc01fa10eb3a107e8ddac197b2e1c6410797f20a3c81d81fa707fd91c80190c441cb96319048ec00a1fc296c3af26d3c032e18810a094367f2b00fdc868041b7e0738c4a02c400a59429660a59c287b0a5a0287c0a5a429307e00a5bc192e101fe50a08c2cbae1d0a410af2680a5a828723672f0061cc28b607de01f7907deffae1c64171fa828ea3ea07fb8ac9d904d0287b0029620a58c29640a59428790a598292d56b3a9dceb86a043fae1a0106ac42a41facdbeb86a04036e18010a4ac1ffc0a1fc1df5219d81f2a0a5901f2b0a4c01e2e12c46506ba5dc64a041b75072e81df60a800b7323041b790fe0f60f80ab0b00ac0ae642cb1b042cc1f70078d81f6f078d000a4e8293b0a4f028700a4f428710a4f829255633a136c076edcb749042888f84b470a58c292607fdcca01f7d70036e18810a4f81f6f07c943fb61a010a4a5fc82870
  | 21 => 0x4282c0a3d42839079b18b428660a39828ee0a0c42a694f807fa81f330a8f829bb07bb02e5486014232d80a7809d41eb60a3ad52e1ce81077d41eb9076064d59101d003a18d4106fe832109044ec1ceb07df800a8f82a3f0a9802a610a5d42a620a8a529428f00799d60a8b028bd0a2fc297f0a38428e00a991d4c8424107cb436d4ca0107b96d721ce8106fedc870906d720ca8107ff800a8e02a390a8e8296e0a8ec296f0a8f02a233700a3aa9cc842410a0b41e6007d9c2a240a5e02d5086010a2e436e9ce010a0e02a3b07eb4286400ba8710428bf0a5b428215eb0a1881fbb57a0b5ba6c84b041c7c0a6ac29b50a69428670d4072881ff821a870a041cae7800fecb5804e841cbf07d002a2f0a8c02a310a5942a320a5982a330a7e98e02a390c2d01c8198287c0a7f029fd0a2bc297007fe028b2078e01fba07f8c28320a8d41fa70a69c28ba07ff42a2107bfc1ffc0a2dc7d42a2407ae03ec28ad0a084283d07a8c29ad13a53638c841e27ecb8709052ec1ff3002a2d0a8b82a2f0a58c2a300a5902a310a7e11d0ba82a375a02eb5a10b20a30640a7e429fa0a7ec28ad0a5b81ff60a8cc1fa507ed8be81d730a08c1e3607fc97dc283057d0a8801efd07fe95e428b807fec1eb63c1d7707adc2965075e01e2607a6429fe00ecb950428b40a690fb4bcc2b721b9cec10b942180430a6a01e7e0a2cc1ea207da77239cec1072d400a8a02a290a8a829f363146f06a9d994800edc930429f507bdc2b25320ca810728a5b20ca8107aba977252810a0ca96e58a810da5218040ec8f73b041e3d3713f35b70029ff0a8802a210a4d42a220a4d82a230a7a91982901d564bd0dcb8380428b90a7ac287e0a4fc1fe7073c428b007fd01e27075901fe32ea00dcb96040261cd81edc9849057941ffe13f56b073cb7279cec107592e724ca81db9e76b0403260c016cce81fe52b00a7f6e1b24ec1075841cb80dba2180429ba071c6db24ca81063a028220f0a5b921a07a1bdcec10dca51804307bdc1d75008642704282407a8828f40730700029ef0a7c029f10a49829f30a6e8296d4ad074065181cb40a6f4e941e63078d81ebfdbe865a041de8079dc36d486010dcb54806d724ca810029ea0a7ac29ec0a7b429210a7b829b543106f3429b60a1a8292b0a1f01df308eb01fed0a1b54d828750a7c01d6207dc4bbd4f8807ebc00a7a429ea0a7ac28ff0a7b029200a7b429b44300a7d01fa5136072f0287b07efc1df2079f828a40a6d828690a4a81fb207296dd39cec1eb87409045f81fea0ea0a7b4287207ed41fb4075802920074fc6b42cd098fa81cfa0cb8628041dbd072b41e3a0a4e0296407fe81d6232f15f7e70dc9648046d87feb87090432e0ca0107ea000a78c29e40a79428f90a79829ad075bc1da307ee01e740a2821d2ccac107e981fbc0a79c36e0ca016fae3dcec10a3dc6c000a6f829bf0a78029e10a3d429e20a6a50941b2f2e00635028790a6ac29ac0a0f828ff07e9c29e80779c1f69079cd807f8428610a1a41fac0a7901f360a6c029b107ab828f60984218041e66
  | 22 => 0x1ba9c85b042a3206298296a301ec19c1c345fe0828220a5b4296707ed01e23074c01ae24300a3ec29700a3f028f92c28f806ff01fbd002ae30ab902ae50a7e42ae60a7e82ae76ec52a0a10a5dc29780a5e41df10aab1b982ab00a685991c803fb6da0122b0a7f19981db206da41c199ed97652c1061f802e99581071ec1bee4ff07af829ed4e306ff81b76077fc2a3db5c974a041dc1ba8dc9e87b0429be4b3b5dc94a041af40a9b250f206c14b3a64c73b041fb4b5d942a041bf2002ab90aae829ef0aaf029f00aaf42aa46e2520077182aa60a5ddbd83fb6de012210a3b76dd0864107363c081be50a5ac29e30a8e41936002ab60aadc29ec0a7b42aa16bf4fd074101ff40a3a82aa36f31ff00843220429ee0a89c1c41fff1a6064d028c00aad02ab50aad829ea0aadc29eb0aae02a7f6bd4fb0720aa858d5bc47f41881c01ffe6390a6d11a41933076902a360a5a5080293d0a3ac1df306ac800aacc2ab40aad429e90aad829ea0aadc2a7e6bc4fa07106cac1d7868f0aa8029700a7d1bc07f0283d0a4d9aa81ebc500321cd0106e07ff02ab86a8dc8ed7b041cf93fd00dc83504aa829e94c18efedc721904260c4201064b49077d419b3edc31090419abba6c72b0403218d8100c63130429fc061e828be07c8c28bf102a73066c190a0c6c10fba42804cfc00aaa42a726b04ee0650a1ec2a3d6e41f0061f018c1e3b002aa60aa9c29bc0aaa5abd3b41902a730a2c429266e307fc0ba41e3962e07cd000aa942aa60aa9c29bb0aaa029bc0aaa42a706ae4ec06373c832a043720ca0100c8324041afa0759c90a9bc2a700a48429230a58029e32988dafc7ac29e700c872004286067807aa9cfa1ca8124e70031d5141073d82aa56752c19c183c073ec29240a6e01f6fba9fe8b041c3506ed92f418fd0fba2080429f71bd06ae029ff00a92020429222bf0a7b8fa018cdd429250a2c029283e50a7e828b10094202041a7a533002a7a0a9ec2a7c0a6c029b10a9f82a656a34e1601af2074fc70a99c2a680a3e829380a6ec3fb6d2015fa6b61e20a0e06f57a40372d08119407f882a7edc8e74b06ea7212c106e2b90a9a41f660a792d320ca81741c2c06eb429ef0a3ec28fe076d01ce1069ccf8428ad0a2b01f6e0a2a828a9002a740a9d42a760a6a82a770a6ac2a780a8fd9f52ed20a4981e7e0a9802a610a98828f40a6d4283d5f45f56b11bd0a3dc1dbb074a028775e400dcb5204fba8d74b041fbcba9d74b042a770a3f0283f060b8af403b721410680788c29be0a6a41f604af1b3073b1807be51cc3fae8a010fb5218049a6c832a06e97612c1060ac03ee95010a3d2ebfb6681076a57b41cb6b5d964a0500a1f41dbb0a6ec1f27ba6e74b042e988601002a660a99c2a680a5f42a6a0a8c59bd2b440a7901ba6074ac2a336a31af07ae828ef07adc0372e8810ca9548041df84a3079a08f41cf1002a630a9902a650a5e42a660a5e82a670a8b92a83a02e41e950a3f82a2f0a8c02a310a38c29a4
  | 23 => 0x400abe42afa0a8bc2afc0abf5c895802dc20ab99cd860a18c18bf074069064e000abe02af90abe82a2e0abec2a2f0abf02ae372153f0b606607c8029aa0a2f42ae50a5e02a397352610a5ec28fb0b40a1881db00abf829a3062d42fd8c6602c10a8c14d82a790ba6318053e69b21ce81002af40abd42af60a8a82af70a8ac2af86fd53b0b20622445bf0ab802ae10ab881f1cc53148f465e10a0e76d950a410a69c29a90769c2a6d07c0af0a0f59e06065b01b710a9d42a76072a81cae50197206ac81c31069dc2a81ab0070ead325ce816f50a1c02aa6546072a02a2a4e70aa9c00abc42af20abcc2a270abd02a280aaf1be94e02bdf182abd0aaf82abf07972e0fedb88048e76e0c86410a0d01da30a9a41e02ac283900ba83304196707d882977072941f3f07a881ea00a1ac1a720638c286c0aa89d85ce82941c4197407d9c1c3e0a3aed3658a810a5e16d000abb02aed0abb82a220abbc2a230abc02ab76f55330aa69fd82ab50aae42a2d66d7292c8d40210c8010083213040214c8010770a50a0cc0372d881066ffb720864100c8525041c6d97212c1
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 24 500 24 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 24 500 24 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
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
        exists_eq_left, exists_eq_or_imp, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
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
