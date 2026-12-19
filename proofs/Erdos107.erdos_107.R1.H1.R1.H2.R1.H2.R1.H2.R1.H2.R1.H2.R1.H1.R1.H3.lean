import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
   [(1110, true), (2475, true)],
   [(1110, false)],
   [(291, true)],
   [(3021, true)],
   [(632, false), (1674, false)],
   [(632, false)],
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
  | 0 => 0x4499d1c036e1901306e4ecb654290401761771bb17817917a1bc00ca872045ec5f05f45c448848c68436ea5201144a049c4983932e1c8241146007421304709542180480a11a824a2cc34e005c05c46d45c85d06d84945b83a85da56a1d28109874380401d080c1653721b0425508201654732b0459c68652a1ce81095310804250c8601431720b05d950ca4109543180401631641a81651661a90b98768045a45a83b44f85ac5b3fb6e62410ee0ef16f16c00dba640469c6a04a83b06a4029950c100a8652072e19524107b703bc1f03c04b25969d2c10f0fedb82907fb6e0e410640db96580402ea08c100ba833043b6e721da81653a82b04483fb7206410ecedfcb9a0414c842010feba7c82b043b6596018742109043f1d0f20ac1643a82b07b73e1ec10eeedf876a059771d28196dc74a043b590e010ed6518042590860165a721a05936dca81b72c81b04012212316712412516812812912a0ad0fe12c242c04c0b12d0ae0c2e0190032a10c10610e9581d0012012116512212416606509874280596a1ce8100987620448c4903e40321d1c100cb7470594dd0ac10ba976804014c8481142ac2b01803d7f21d0e41061097321804f97a843a0418000f40f51390f60f713a00b8735043661da0106e0f80f906f0fa07d0ee0fc07f0a0120061cb8732906e1f10ec10fb0987518041bd95cc8681061096510805969d0a81517320a072e9d0e41cb83209041d0c8601098321807f10c8241cb4320905b98db43a0400e31280e60e7129444903a81803ac1b82fc3b41ac1c01c43c72e9d0a41ba7c84b072e9d0241fedc84904032a11c107400cba47061f1d0a810c1bcb24021d4901002e83fc2f04801bbfb6e12410065435042fc2d038802ea10c10a30650e5fc84329043865aa10e813800b40f90b70b80fa0087644042e900bb782bc1801872e1d5241cb8721906e1f10ac10bb411007521305f0a109652180504b2d0842414ae1ff12c1edbfc4b07b7ee1a8165db42a0419c00a80a90ed0ab0ac0eefc872190403f21d410987648042b001d950410ac00fc74507f21d524196a875a042a1d4e01401c94dc84281531740b054dd08681077fc42109058e9c8681ba7c42b0400790be07b07c0bf00a87460596e9d28107e07f0ca8768041c8032e9d4100cba8707fb6ea24107e6c02594d010965308042a42ed8ea10a81cb874290436e1da01edbfc8b07f21d0a410dc876807b7210a41fedc82906d97212c1ba5c84b06dd320ac1edfcb6a0436e94e010ed653805976e928165db74a06e9320ac1edbf87b054e90828150074289f0600a30627019019419ff2ea1241dbe876a0419819ff2ea0e41068965a84b041a81a72ebe1ec106b4c36e9920107f07e0a0654a83b04150c8601f87432904029d0c0165a743a065a9d0e810dba438042594c601067fcba429041e0029908c1f87421907e1d082410065423058e908681315420a04258c42010061c1ac9281b0c34e0ba87680520610607ff21cca41fc8720904181a5c191c06100000003c1000001f0419400001bc1000007f04000027c10630dba87804261d9601000004f04372ea60100a87640402a1d8810dba9680436ea5601cbafc8b0436e9da0100fec8707f2e9d241fcba73907fa1c82410a732180401cc80c1fe87329065aa1ce8195a873a04258c8601095320804c00cba65072ebddac1bac876a07f2d95241f76532907fb21ca410a865380436d94e01dbec86a07f219524100000017c100000af0436e996010dba6380596a1d28163a742a07fa1d0a41
  | 1 => 0x4894898a94b84021d50c1a63c42b04bc72ea152410edca6804763a852a07fb710641852c41b0402a12e62a32e718aa09f4aac8c0e2b92eb0d1edc4209041802c1f009fca80b901947ec7f02e9d4e01a75dc4b04027c2e12e206e089e01801ac1d49901cc027b2e02e12a20f827700dca87042a83b72a6010a3ca965490402772782bc27927b2bd1230780e52b627e0f42732a10620a900eca85041881b06a0036e99c10eda768043b698e016c60651f30fba968041a41aff7108241dc4210906ebf7228107b247009b8acc9c09c8ad07842e82e594e011fc00db965040195094127226727500542120401d4844106f2a10edb938054dc872190721c84241872c10b04abc24c84201181d03ae9da010feba98048ebfdc8a07f710864103fb704241fedc429069cb706c1ba7dc4b064ee9ca81008e49f88ec8f49fc0321c941648fc8d0984032108410075325041c01a03b6ea60100a86320451e30a026c6a18f10ac11e438fba8dc4b043b721a0138027523323427600965430402a594411ae0da8758042ea1d601edafc8b048c88cc1f935150eda96805857aebf22c1a95dc4b043fae5a0115637721c8241872c40b055fedc409040223227269078b95ed4b05f1fe68181d48022122226622322422526717c1ff26a17b0761662600653218041b86e45f089c5f48a07f03aa1da0117dc87fd4b0403b2a1c117c07007516300753230401d480c116d1f80660a87318048c45e83b2a5a0100ba960043aea5a010edb968057065210805470617afd4210906a5710ac134e0b9520804fbaedc8a04f007c07d08d85d019721d4ca410b95318042a1086011e900a8754056ba8ed4b042a14c6014bfb508241853c42b05d4f10ac1c87d42b043b721601b9dc75a07fb71ca41004004210504416500780898d1bc18c5d0828106531080458bfb108641fc842190461401bb221fc8420907fb1082411b565a842a06ea3b12c100259482011a7165b65c42b044e04d84e401b31b41f81b51b61b71f900edcb405912e1b81b912f1ba13d1ae1bcfedca89044fc3729da011bc1bb17400cba77041b72e9952411e81ea00a9653040321c8c11eb402b8031d090100c8745042c0613e0f21241290b40f40987538043bc3883ec3d03f256a10e811c2bc5e84e1012c12a1ebc842109047a596e10a811e7006946987a869c6a07ac4e08302d04846ac6b04886b436a1da0112f0ab00dba87044c0254c86011ae0f11b90b40b30b00b20b50b60986518042dc1942e4a0bb0db6518072d950e4116b0ba0bb0f50bc005f85fc78c68468879028050fa1a50fb1a6129184ac1883b43ac390017d1e21a01e32421a41a517912a12b1a93c4c84bc4c44c0017c17d1e11a01c30841300f61bf2c6f8c1bd18017b17c1e017e17f1e112e00987640468468849426194e01
  | 2 => 0x12620f01e7b65dc4b0449479c3ad94e0193a742a06197712c10f9ebfd86a04b8361ff12c100ce4ce8df8cf43cc50c9f8ad4ad80371d14132a2e807a1b02bc2ba0e900cdcce0df0ce4cecdf44a59661d28113117100dc87507f721ca411e01ab1a2373135cb9654904abcce8ac0cbc2f84f81d46ac9e4acc4e371d4ca4113813a13c2f72a55241ca9532907aff72a811361290c59c4b418c5944fa56a10a81005b0c1cd244b0032c32d37132e33037236d584b46e05e8dac1fcaa0cccaa46a4ca0b942dd8dd082810f70b70610da6538042e98c2011290ff185901ac6844b88dc8732904ae04bcaa059c4c81d084201063210807fb50864170ad84ec036932632732836a12517900a653404ca8cac5d83bc4128537420a044d0ac82a029ca885801a44f04acce44b42e54c20113e00c80c84d94c88c8cc90d981d4c86012a02641488c9ecc989f0c9cbecca41e018818089c2b01e821c2942902841944e018c19019c8a819802fe2ff3633642f00a9653804ab0036a1d011a6097420804bd07fc1b802a5d9010a100a974304bcc1ec7085981c000b90bc4002f72f833c2fa2fb33d338307e48f0a0a7421804032a1c01163feca7490419c9c0bec9c4bf05c4bc05f94558dd086810bf0aa06e0db631804800ba63204e0f10839cb8c9909d44f81c402f02f13352f23360f10761f42f716d587e02f03981d43710860113c0b72704931285d4587e802ee2ef3332f23341291f026a2f526b2ea12616543721082411651212711232bf0f726d00bb0bb4cc4bc0cc8cb44e89a0bcc9a45a4ba0a942e0036e9941203aca0e1220138104bc1ec2bc1f03dc8421904c0a413316226c13427a0f426a00ba4cb8cbc2a4bc0b942a03e402e82e932d2ea32e32900dc8450498cbb8b8cbc4029d90410b20b5073ba6dc4b041a82ac19c02e994812740780a212d0790f413e842c10b041f099428029402e22e33272e42e52e632813716e1e41380e306c1303211e623e2e923f2ea13f2be2ec008754104031d50412610ac06b1e8dc87549042d41b1a00c8755041a81941b1e543de1d710ac10af06397a853a07fb7152411e6873c42b042702cc5fc2c402b92ba2fe2bd2ff0e00b65c6f48d4b808d8b872c41b04780bb83802bf2a5d5241a97c42b0425d48601097210804025c8481521c40b042ea48601a9dc52a0402af2b02b12e730261d8e01852c40b04c317520a058dd486812a500aa8aacbbcab0bc08e40372e80122a1fc
  | 3 => 0x4cd8cdc316436d36e26e0a616713237016f1ee1371e713a17f1c824580a00fc0fc50d4fc8fccfd10d8dfcd8c9949f0cd4dc4021d890116236b3f636c3f726c3f942737c13013200c875304db4cf44c028d01e40eb8768045d0917a1640edc768045e83904c87a45a84d401d884c1637210a042e988601138a6dc52a0403e73e842c3e942d284e8fb8900ba96404ff8ff003e53e642a2230fd361362fdc75490403e33e44283e53e7346d88e07908c4b942e10889a84d8fa82994c6010790a65308042fc6b06b41909a4d94298c860121d8f10ac112eb71da8122a1fc1e41b9fdc7209043d403bc3bd4212292633e307f26443aff21a81baec86a045e403fe3bd1bc33333b3fc1e6badc86a047cc03b73fc3b93ba3bb3fd1b81068098cfd82b0ef8efcecc688ed4cc46dc589a286f418c190189f531720b0523381ff208424111200ed0ed4fe4ed8edcee0fe88886d49802a4fcc49ceecef08c46e45fd713f2271aa0fb086ec2a82cc7cc2b1f2210b11e016e32600eccfe0ed4ed8edcfe48fcff0fc86d0884ee8eecebc4f87b47945f889921a4143b298e010eba6380699710ac13233220f916a12e1e000ebcec0fd0ec4ec8eccfd42b47f45e08ecfb86c08d8ed8edceac5e44e87a47845e88deea310ac117f1763a033e1fb865c42b047d81c1acba8419072ea1024100eba6404021d04c10087403047c86f94dd0428132a1bffec4109042d8c42011e00ee63a821a045d0c98686087102c100e88e8cf9ce98fa05ada0a9876804ea07f8df45ac5b45dc5c07a84bc02a610c1168098420804037e37f3e33a03a23e417f1ec3bd2a05cbe8e947ecde8ea05a87d403b720c116116c19f0b816324a202e44ecc51254c841f05a0417317512a12b12232e1311f70bbb9eda6a044e4bf83fae4e0113d00df8de07806802d94820100de0de4ef4de8df028c5e49e9a1ff37f0043212042d94c2010b653180402d94d011fcc874329042d8c86015c2e9d0e013bb184f04207fed872906ebb61a81384b84bd000db8eccdc8ed062a30b65218047a83ecafc58cb9c036c36d3b13b22ed2e82e91e93762eb3058aeb61da810f80ba6538043b2997712c13b30f700da0da4eb4daceb83b72e6011b6087653804e0b92e236d2e3362370132654742b0403b721010ea07c1740ed876804cd4bccbc83aea4e011211200cb8e1d7712c106a0f106f33a33b00d80d84e94d88b91f
  | 4 => 0x49e81a86e06dcf0ec87680573e04e3439467008421304c80f8ceeffb2086414736459450c1982cce96e5f20ac10a926d22624a012e12e53f52ed3f85c874344bf4354e04634e232800ba93204ca05ec1d0fdc8e804b64fb4b84b94fc1b53a50631b11b043846c1c7b52f52f91852c9380021080c13b54f10eca768072ea0824116a07e4c28c48834fd2673f337e0dcb938045b01ecdfc04f62a34792b9072012c12c53d52d13d83f21da014651e63b34b643a4b94be3af3b7ecafd8b057fe8721907f61086416f2ba1da8108becbf019c6e13d404aa4ef4ad2c59184b137523e965c84b051c4d3944004a84a94ed4aa4ab4ee43e00c876204321d92013a82f43aa0c98768052b10892b50c12846fdd3ad4e1ba8c84b04032610c143c765d6a12c113912e12f12da65c84b044c180edcb38044e87f02d4daf2a761ec11682332aa965c74b051983b725a010ba963804a918e610a81639742a058e5d4a81feca81904a074974a80b0725f612c10b9753804fe450b3210804fdacf25ca81972a81b0404714b75d5125ecaf84b04fed7feca80907b3e1da81421a80b043b194e0165ca42a04046a46b4af46c4b026b36c2b83ac00dc84707fb7202414203353e446f3e53f347236800d874504032a08c12322b62b70dca638069d7212c14ae63a752a04fd2e9f612c116fa74c80b04790c3e5443233429a95c84b049a0043f1f3b9d876a047dc7f84210905087202c1521740b0403e1d1413ad33065dc42a04fdc043a1f51ff3baa72c81b04043643747b2e54ea0ac133943c2ccf6a5f212c1010cd0d11e10d50dd1e4afc8d0cd5e4722a13372f243a2b042f2aa0ba9528042ea54e010eba9580402ea54811ba0edb95804cd80254c841494e5d0a810eca9580402a5d541dca9749046c8025d4c8122d332a5cca412371ae63712c1b97dc4b06a5f712c1342e5cc6011fa1f926826a0fd2620108908d19d0986807987fcc990a45aea4f10ac11fd3290ba9318045acc65c8281539721a0498403fe3ff4204214632381fe009653204bf83a43a0372e56012202720ed0eab96c75b043cc7d088420f412d23900fe4fe84c03d4ae14e610a81b98ed4b0403f63f743b3f83f93fa43c26b2a233b2f80b11f7503ad0d4990be8dc8ff4dccff89ccfc84dc4d8ddc1e4684788bf85c44e4937513813a22f487b04ecc844f500ad100194c841765c42b041942a4906313a13c00fccfd10e0fd4fd8fdd0e443382f50f53742f736f3fa3703fb2703ef1e51341331363721351372fb16e22c1e9179084e04e4bf84e84ec7887b0eec7a803f23f34373f43f64380ea4c2e98c601
  | 5 => 0x14bdb87dc4b04f90cc0dc51f0dcc310998ae53b8ec25ea10a814fb3b54eb37500ea4bacbec9f53b8bc14f0008bbca809f498cea0053a4f84ec4ea3e20159d6b15a55a96b53f43881d0380356e4e456f4f25715394f62fb5a357f4321fe2214a93b7edcf84b05198398edc48848d6c13dd2984a8ba53a805655665aa5675685ab0aa0e00661d1a55b13895b53c15841a72ea10a4146c4f14fd00cb843054ac3887c2596e12c10e70ee1f10dcb968043a2e5f212c1014fd69158558958d694021d09813300a34f40b80b90c8763805e06a33e5644ba5654e853956727d579fec8549047cd3482a50f06c9947e721840b047d45c064262e42e3dca6549041e46a65a9d4e810b96318049992f8d9729f50ac1014d94dd5ed4e54e95f0cf803b729814374b61ae06b1674392a84b153c4b232c278621740b055c10f02e41b41e45b025d4c60112c1230f42230642afa6c852a05127e105889818e548681ec4210904cf80a6c753a069b214e81354e108681339014ad4b15c14b53cccfd0bd29c6ad4c92a02c06b10cc2a84d02c43ec6e81ec5188251b4733828580b277014a94ad5bd4b15c08b10b92986a94c529d2d7fb2a6241431653c46a82a0cf42b8372a5a010ae3781b713db6c853a046d2db1d4e810085325052fbb23f52c1fec840904cc1486102c1c75d42b049b4052052156552252334194c8468149d4a14f06dc74e80c684294228298b1af1ad013fd48159148559433204212ea4b84235264aa1ab1ac4270b14a31ae0af0a60a9013f93fd58d398bc018d0885f9494c985fd0983fec8429042f83a83b43c805611aa721d6811245220eb013e93ed4fd3f558002a1d1012e44af3673fd5205214a44f52e542124fe76ea10a4116e43a753842b045c11dedb21d681242f0bf89c86a83b9965d0a81013d13d54e53d93dd4e800c840812b01ee612a47b5733654fdd3e93ecdc11f93bc1c05a3fb6a12413fa52efeca8490403b211414321a73341aa3bb2a411d4e106c146fa6c875a041ccbd89a81d439804ed4ee5324ef4f053346e07321080479c3b72ea010663ef4f24684e74f53f313e625cea0ac114025d4c0106e2e02f10b9da9754904bd81c0254842012004e652b4e826fda96549049b4a8a596a0ac17d1843b6a4e01dca754904bba4e9d4a81752841b0404bf4e05244e293a842a044f9394813f34190ea418c9c929804bd4be5224bf523
  | 6 => 0x42dc64b75b95ba43053e33e4ba4bb0ba965804ee92850b025d08601ca97439053a77210ca414fa3353a53733a61ac016b96bd7cd6c56c97d064b02873fc0625ed4b252a5b552b5b642b5395aa3774257f72bb22c12314b537906a37737157512c58298ee0252e1a652c17d3a3332016b16b57c56b97c8eb4df92c16cd0a4ec574b41a60c5f06846a46a03b6a56011a93a13f23f03ea2a5016a97c09eccbd09caa8e80aa4fc405a95aa5ee5ab5ac5ad5ef53953833d08fdc5752ad6c16c50996cd784dc908185e329a3753732b933e36d5f336223e0622a83645232e736637f36b336016a17b56a96ad7b83b54f848cea44716bd4956c14cd6916c82b0195700cba670578582b73f747408fe15e54dd4d8cec5916fd1c97c44f83d939c188ca85c14ac5ac05a65a75eb37856e4aa5ad07f4ae17316717b176016956997a969d6a16a57acd4ee3a6104848956b16b54c1957153b5e1516008432505398ad0fd12904894d46b56f05d002594d814ef0f307c07b0168968d79d6916956997a10b819564e73a31cfc17853f96a53fd6a95f94bcb8910dcb658056ec0372d88144b85484cacdb13fd3bcbecac196ea52812e51b30c8d0db86ac02a610413b21a722016e2bd015f55f97895fd78cd84b84b812853e56913e8fe8ed92953f0b88dcd2a0b94b90057c5e157e57f5a05e27cfa902968d69149d5e0b5b63423682ac56e52b5b452d47c1f236b4be1f53793605324ff1ef3655761fa1f9015ed5f17815f55fd784db403fb7141008742104de87e568149028cd94fa53e402ea58810713a3081c14b81ed2e91e005775785bc57957b5bd3783620ccc90d95f95cee57712c11713654e80c5fc9a459805ba5775792f33393ea37636057c2be3af3b34e73b20b95218045a0e885cc59005735745b85755765775b946226e26d33e3e11d1dd5e95ecfc13f95bccfc372d8e01badcb6a043b72da014782a052147007f33f4b22ee33400edc4505494ae07889ad3c4af13853fea5f50ac137a0ab365015b55b96c95bd5c15c56ccdb8eec746f4714e95744ea5753ea4f856933913b3e44754fa3eb1a14be4bc
  | 7 => 0x16bc67967a6bd5790b0643bd3957cd9f59f97d19fd8899cda845ed5f918d8904d06f0014c85015654f53a24f04e80e60770b7421804e832dd952415a80a20a600531020428d3b1aa803210cc1c8731090460d6a838ce4a142f437fdc432904ea0a916fd681689698066f6706b46b54fbdc87439055c99d40372a1415753f50be019b19b5ac59b9ac82e8de17a17a50c10c82e9cc6011c2dedd370ec1636fedc3090729d50e41842c30b041f145d0828101995999aa999daad5fb210c82415e05e14e166e5af43a3f13e807957a517430a069cf70ac1843c20b07fb708241018fd981a9198598998da955841e12b42dc9c599599999d7a99a52d8e566765c84b042b54f868d7d040aa52d0784bd0655f6487dd2b8bbd2bc372a560195a743a055f07f0e0681290ac56f2200600f7018ed8f1a818f58f9a84bd5107c171642b94f41d14fd9892e18dd995499588a5630aa00b9654041a558d4a41d018439db56d3e21fe1a0488872ea086411f317007fec9f87b043b259601c9d876a043b72560100ca95206569d0a8120c3e01a04879079d65406326336776346356782bc56b5e8414d98e58e98b8289353a072061ba8c83b053f3fb720e412ea018bd8c58cd9d41ec5d1794d06847d0a2133309856e98e4afd4d94bcef13f81a52b845e700edca50403b721c11e647e2be1ed643e8e5601f14c3a0062c67162e62f6722e60fedcb8041b002a1d081218c53d41e5944b53d3b2170d8421090729f612c11e2b5ca73a04b969cf60ac1fed821904062462566962662762866a1761690c87658051c449c1d9c06f52a23552762a4a05ae5232b34f2752894affb6a024100eda85046acac83b8d534657421a047905986d09b00290c9410c2e81803aed7290e811af018803788cad71d0e812e5017ed9817f99856c58896998946d01a91ac782a721da8146b3b29fe12c133b7f2a6811fe4e94e396dc42a042e588601017d58e97dd7e18ec361d92015aa5280096512042e5946015f956f57d5fc0ba9518052f002e9d8814692aa1f60edb7680418569d0fc6a256e9ce8143f1aba73c82b042e9d46010b73218054850cb202c14adf710e810a4017a17a58b57a97ad8b9b493b15917b89a17bd5957c15cd7913bd3c02942d4c86012ef5af26816600a9747041bd96610e810a5482984f46c82e5d46013ec0bd137feca83907fb2a0a41432974a83b043b72d6010711644f9579943a82b07f610ca41b5c943a045a03b25d601b5c973a07b27e12c10f1f843209053b13bc2d944201016e5965d0e811801d0c94123f016d16d57e56d97e8032108c1
  | 8 => 0x194ba73a05058c8281732c80b07e1cc82415f86ec94dc73a057c03b65060101c81c85d95c89c8dd998882a857277286fc743842b04021d0cc13a8cba8439054c406fc6fd7616fe7626356c2995a85bdc89c8da9c5e588d3a15b17ad5ed5085adac848d8f83817f15d406fb6fc7606ff7615705a74b61a353956973a32d7217226f73314a616a4e7213a9d97712c152e57306d2eb2ec1252ed2bd3a1f5d0a8187dc42a07f1d9524167c672ed7fc4b053bae7b5da8107301bd1bd5ce5bd9bddbe1ce904b84f10eca878055a14c4261d82014656f86f96fa6ee59d9710ec14ed67e0076531044fd60076201059821d710ec1620101a9c94b84b92e771da8106a0b962080406eb6ec6ed00c8735050c5bc20cb102c15fc5ff5fd01ba1ba5cb5ba9badcb9e1245ec2643686ef6f06736e43692665f053800ba845052d98a72e90ca41fedc439052a59ee59690ec142b1bd5efa97c43b0406e26e37276e46e56e672837c0b81231f85755fb06c008762605795b9cd85ba14f99b1af44d04f97a17a56c03ed58039ad7210e81408956adbf06f86f47c4ce4699886102c1fec4329043a6ea310ec1b95c43b042a0c86011ffb20ca410f6124965a83b04ce87a07a52c1384ac50d699720ec10ba6518042e1965c86814e316901ad5be9ae1becaec2cdaf1981afd6804903902f080b6651740b050f07913842e5442012202a995a721a045f006b16b26f66b36b46f7520083f4491addae1ab5aed1f50dd3856e0a891bd6814c01d91dca01ac1ac5bd5ac9ad1bd93ad1a8df1a1235b22e262c6b66b762d6ac6ba2e628de44b56dcfc8557f52f5e20ff48946e102c578fb50842414bc3a84e54b228b96a842a052982e4c3406ad6f26f35e10bb6b46a90680bd4e55264e301ab1ab5bc5bc99661ce814310e762732b6b26286a7c87d43b04cacfb3fb50ca414bf6294b301aa1aa5bb5aa9ab1bb9b9d4d118d6a8d2ba6ae6af6a44332be4e337420a0f7dc76549042a16e92d10e0e812abb1ff52c195b873a05af09d89ed1f6a5b10ac10feb958042bae7b1da8101a85a89b99a8da91b9c2bd6d57f5aa17f9aa42c4f8dae16ccde9ad16dee9f10ec120067f6a06e46a26a36e500dcb86057e9a91a957ec0372e0813bf5ee5af42e07e5b10ab0ad6b45ad5ae5b314067c67d6e167f6e20edcb88057dda85a897e13e19dd0892ad08c9b2a5710ec16b12f710c824100c432504ec10a4ab01e579d6a16b16a96b80677678
  | 9 => 0x5f06007a681f6e721d68168ce5c6c07e9060b9fb0182f1e73647f07f16a567e06094267b75a981ec2a007e87e97ea7be7b553b0781ad7b807a6a1060802c02fc1a0fe007e7060b1fa9fac182d3a30ad0707ee7ef7f1060c01a4e898e1ef5ed1ef01a81cd1ddedded916b77b90b67e076d7e101f98182b7e87e9060b1906f1e43a17ed7ee6b56a2235060887b46a8f942c81b05d0b206c16bb1420aa060b5ac1ee5e89ae807e3060a1f95f9818295a02f877933d0065433041cdfa5fa9db401d0c9c13f62307fd6317791e80731a554a7b60b11ea6b26b907e11ab063304d201f81f8418257e20609801950dc10a21a30706ae57c068009642605f9194f20ac13780962108059e0ea1ac01a4e355d6e771968106a66d95dc74a05e9c3b654e010a91e201ee1ee5ff5ee9eedef1ff95d4150842010642108055fdf43637100a982306552a0ac15d95260ac10620954308041e05e41e99f4190c850d88428193ba62a0698b206c101eb9fcdec5ec9fd06b0ca0ca5ed5caded9ee19a87f5fa97fc6d5a172583899e4e84f32e4654eb647660a6c874a04021d51416690ba642805d7642109041a58e81e01e47edf875a04401ea1ea5fb5bd99e867ae67b77566467f799f818003b5950106f0ed54380656e992815d8d59881915371ca8107201e8de91e9541687734f659eed307a54ecc1ad4d908681316420a058e807a07e57a37e633c06634e9897a77a87aa7e900a965204ce97c19c59cd952a0ac1298ba56e9d28166d0ddb5db0e76f00c742504f77506a77672201dedf81df9f859b9f91e89e8d9c9da19ad9c5d919d19d59a59dd9b01a59cd9371ca8167501de5de9ef9efd690372a1e0113c709c54b04fc02e5948177d7a13320edb658058c979c6e05a74c82b0589d99c30dca64805a6687634599cf28c01dcddd1ee1ee51f9399de58bc2e550e016241c01d90c411360dc7438042e990e0146f742c80b056536420a04076c7b263f7396ba6f7b6dc74a06e771d28168c942d9086010b94318042e508601170964a82b043b650e010b96438065371ca81643721b05001d85e99d8dd91d95e9cfac10c842015fa72c064321805bd44f5d99d9dba9cec4c1bdcbe06b9ded6bc4bc59a592a0ec17290dca948044858e029c2e994a014790dca658057ce552a0ec1a64c82b059b1d94842410ba641804a62200b96560478c2e550601654721b05c87202c1f8721090589f2be1da8195dc72a044e43b65520101cb9dcdcc1cc5dd0fa0372e520194ba63a07fb729a41732733735a63c82b055ed518c868113d00954120425504201
  | 10 => 0x46cc3ae596012e02786654507b5062dc18bb0f016e1605c5b16e1d983803f85a41c5b901a81ad1f49e8bac9ec93fe0a40badcaf87b0596a0868165a421a049cc2e95b09e52ebfdc9a0729360ac10feb65806dbb292810018a9062a818ef1aa0a8062bc18340074321056d2d729d2813fab5c873a04191d0ea0ac107a0642aa657430a05588a9c1a41a01a800628c18a4063a018a50629818a7063a4690b90cd002a595016362690b9650805ff418a7060b018ab73d130733061d8186e0076433044f4516f7356b32650a93ed3f32bf602ad1b09b14f8aea571d0e8172d7298e810633674fbed82109040061f0187d06384187f0628018e20e70628818a3062901878137657210a0498c021c84c1001879061e818be061ec187c061f418bf26600a9650051b85e4fe4ae4ca432a5960177b061f4182226300ca65204ffcfa4ad4e57d732425fd87219049808fcb1320b9642806d7259281142d50c2011613ff0e2b3c962a0658aa06c100186f061c0187123842200ec65405fa8ff03b150e013fa54c972a0438c500186b061b018b0061b418b107a12676f0618825722342c53f910fe1cf40061b8183f0b5139001869061a818ae062bc5a97f5db4186f061c1fd1be1bf9dc4ae0ef0aa10244981e04901d018605272340b54218048cad725d281230060d0183d10cc2d7258e810e60b531080400619018650619818aa165060d1da1fbc029d08c156a2a2feca42905e974a82b053c025d0c201b6ca43a06db1d0e8143a820a071d360ac1fed8209040060e8183b061fdcb9ed81860b5ca64a043e1bd42d50c601001837060e0187c060e4183a060ec187d0043214043dc2d0c8601060843dc3b72d2014ee27536a2e5b4ca63a04de08c4ebad321ce81736060e5ef4182e6b46fd73a2a10fd2612397650087321072ea0ca411777fb0f3b54c83b043b2996010b9641804a3a03bf26c0fafd87329043e02d5042010f2641720b04010c40811f6972a80b058c6a02c11f30c9721804bbc7c658ea0ac11ef1211ee123001824060981828061a801cc84810f27aeecaf87b04ed2d329ce81721a80b04029cc94101ff9ffc1863060801822144060902fdfab61c84241f765439043a4d0e83f20e301fedff01860061872b61da8156d06081e9418246b600ca764042a3729d0a411b61d08641fd874290761d0ca413680a53eb0a71badca64290589c1cc07f37f4060e65aa1d2810af6a476ef76432904f9fb2bddac101fbc18347f27f3060d5e947b42bc33a86bc7f67f777a7f97a76abdce876a048f4182a63e63f362060e47d41e99f418371b25c2d129418466e301fb5fb818327ef7f07f1060cde8c7acda02b46f8e99ae8da5fd1da9fd5de1fa5fdde95aa46f7fb72624123b060a0e9d8f18f47cc2c01e06c08b837250e0119b80536b4a20c2e96a147e067d
  | 11 => 0x41831631720b046e10954bc9c00064ec193c06680193d064fc19a13b17b072406690a9402e9950109876180418b5064fdfac1d82e950601061adfd48c84a152a1ce8112f00c832104b9b21cc8241fedc3290401d8c441a64dc3b055887f04a48b88a63dc2b04bc80064c01931065d41934065d85bc7b42590c6017a45fb065e0181f887843ee996012780625e5064d4192a6e015cf8989485481f8089c02550d010ba941805f95ef5f9dc88031c80c10682ec06a00192a064ac196f065c129019307a7188d3f7084241062901a1bfc1980064a01929065b4192a064b0196e5be56b7af06290192e064bc19245b9064c76543905589edc18f31367b95018223374f8098643804cd1cd96e1d97086c1063864dc2b0400648c1924065a01925064981927065a5af9af467787af061f7fb1c8641770223061f81929064a9dfc18fe6bf062062bdbb9be1c061c84065ac65377324895e15a4e990a81a6b874a040063fc192006590192106488192306595aea1cb086c17737aa061e0187a06494192677b6bb1bf71cf018ab6f460186e0659c4b596e1d28168d1c5872dc1b05afdae1ec025908201c76421905953d1ac0018f95afa6d874a046a80063dc18f8064f018f9063ec193d7eb0658080043210041872063f018f26ec7654319071d90ca4176542190505361471bd3696eb006421105e91ea0685e986f5ab89c5ad55e0b1630018f1063c81936063cc18f5064dc4f04edab86c8193a0da874804186c063d818ec31eb1b994cd496a771da81302e9942010eba65804b3630736e5ba8dc2b04b1390087215045f45e84e84ed90dc42c11b5871c10b049a1ab15be98b706c11390018e7063a0192c063a418351a8c8742190418ec574131130067c765429045a14a13e83b699601176fedc2190699370ac10018e10639018e5fdc721907b71c86410fdcb88057d8182e4f20018bd0648818bf0638018e10648d0bd088aed0ddcac6f818e4063941868062e418ec36532c063e4f84b903bd0f95dcdb99953c9ea01876759c4a90bb1fc02b42b838029dde41945b1b11dbdeb11a818c190a944a92a5ea449d6f42c039d4d8842810bb46506d742a81b041ac32a62a70018ba062ec18ff062f018bd062f819201a51bb6582fb3f028ba59b9a7be0638018b65e177616976c7ac0c1842f8a895e049c1e9e07307407f0a22a37ae2a41772a51752a61721396ed4a670bd164a5729d2810ac28c34e3d00018b8062e418fd062ec18fe1b91cb9c9fd9b018be062fc18e00618c18b40638912a04262f777476d4250ab6eb0e1dca732904192065a731a05ee49edcc6082c1743821b04150c42010018b2062cc18f7062d018f8079
  | 12 => 0x41a20066f819bf068844d0d851b018300619c186a5818620678419e2066dc186e1ea061df71d0ca41062d6d971d2c10064321046d0b18db1ea1fa1d816a5ddc3aea5201ca9432904186800954360418720619721950a41060f01869061b4186f061897e17a1dd00066cc19b4066dc19f97ae6a06ac060e9c98192f066f035fa20b0ae0a86318049c41dc4800066c419b2067d819f7066dc19b85a27700618cb061841866566674dc6542907aff71a810019ae066bc19f3066c819f4067dc3aa1d201060d1c801929066cc19b4066a4385991ec5ef418621a07a867a6a61d5fc30720fb26c0a823f26adc86429046e4567e32a0019ab067c56ed1d37298ca41066cdddd9f37218ca41327b9ec86a040066a019ed066f8183a060e418600618818640019a6067ac19a9067b0cb3721d0a4100c87430419ab0668019367b4fdc7429056ddd89d8c00668819a30679c19a4067a01959b819371d40629818fe066a019a97ff065f819ac26f062a9db8fc5de0589cbd35e50b45b73f806f1880e0062142fd8e42060dd8c048c1972367234066e8183b0e10722225b20019a10668819a3065b498c1a49a01c09ec9af21d0424100764110400678c19a0065a48850459065a98b00065f4197e06788197f0668019a10678c84253c1932874c32b04f7f30fb0628019a306691fe41978066990e5dc81a5d81a8eea370ec172813b147f819666330659dca58a5059233c0639d4064ac196d065d0197563a741a058ea106816fb841c20b057c80065dc1978065e4197b0b462e874c21b05fadfb418e4065f194dd06c10076413048f818c8d988892c18e07ed066b0182d08cd42cc1907d16900065cc1974069431c20b05b969b710e81596840065c01971066d41972065cc1974066d93a8fe02adb8c1976065dc19787ed065b321d08241064921d310ac17e542b0aa0683bd7ec7641b8064eb6e1d0a415fb5a1097431804229888d183101a018b806598de8196537c064f9f94b7eb00196b065b019b0065b8196f066c47b5fe8fcdaf81971065c819730659d0a029c61b51610f086c1763c21b0418b565a843a041962064e8196100295f67f001966066ac19ac00dc4250479d7f4196f6f36f21419345f5064d41937ba7dc2b04193d063a8193e001963065901965066a57e962ad065a4193f065b5bd5fc76532905bbda7e1a74dc2b061d370ac1325a9d876a04ed40064f8193f0668c19600669019a7061818a9fb418ba06590196522b72a3ad5c5b57d41c418397f30e43c7f42601ac192a00193d064f819a2064fc19610668d5c81bc19a606e6b00658c310a9c187073318193a064ec7065cc19290ab7fa
  | 13 => 0x41a6d061f018b5068d01a35068d818ab068a8fd95f018a34b60627fafeda829055cc6d181626cbe840818849c18e9499c018e706f064001a2c068b41a71068c01a720edba680418a026a4b344192f77e068c41a320689d4d0aec494193347a382c02f53061a45a5fbc3e04f42c528419f646b0b5001a2a068ac1a6f068b01a2d068b81a70067d8187f4b2415576066981a30068c419a7068c81a26068d139d1e5fd9edce3418a16b84818683eb1687ee0b57ae2438450849818bf13c312800068a41a6e069bc19b96e065a741a040194c581068c5afded1ed5ea42bda842c00068981a27069ac1a6c006541504193943436f066841a2c06688015040814ad0bd6bc0ad065c019f67b20ac067f99bc19fd0669721d50a41001a220688c1a67068941a26069a02dd2a81926068a01a29068a819fe4bf657431a0419290a843180419347283e0064fcef90d400b60b8061e04f018b80ad0019fe067fc1a63068881a640699c192022d1321316b5368061cc197a0689019fa063e4182e1a4062ccbac183c13c0ef0fa2bd1300e40019fd069881a210698d99929419b35690689019f9061c84081a85060b418b35ee062bc0067f019fd06984183a00c74210418ff065dc1a2263e0f47bf0648c2b1cddc8dcd80067e819fb067f8186f062841a20061e818a2062bc408183813863d0f60019f9067e81a3e067f01a3f3ef07406294eb418fd068818b9e8419210aaca97429040067dc19f8068f019fb068f418aa0087203043bc19fd067c818340609979c18a80700ea062cc021d0c41062b90c6082c10019f3067d01a38067d419f7068e456e006f061e819f9067e8b8118888818ee0dbb04068a4187b401a2b062a1206d0665e506100b9650040067c419f2068d819f3068dc5a81a3a067dc18ab066f419242ccec0067c41a35067c819f3067d01a366e9edc872905aec18a21fe06894d4a0063a81a27066ec18967570019ee067bc1a33067c019f1067c81a34060f04c8bbc1a2d061d419f4067d418630098656050f03acae8187c06c098541804182a47d067481a351fb0629819b80639c3061b8e1802e995813350b4063f82d5b900067a819eb068bc19ec067b9adc1871067c018267ba854c73b04dfdc7329041868063ec00679c19e8068b01a2d242a1d02012c19ec067b401d08041118b03b2196015b5654873b0418756bc061e4187a0019e20678c1a270679065c1869064f819e80618826190601063d06e1ae8aed5261ce810019bf067801a240678419e2068943f721a011216f6c8654390418640678c19e4066e57c4183d7ed063c07063b418750019bc066fc19e07b70ff6f4061a97c00066ec19bc
  | 14 => 0x41aad06ab81af206abc1ab006ac41af33ae076063ec19b1068a41ab4068a81ab5068e01aa9535778061e419b54ec6685fb4755b662c5f3234069d4190f6e8062d57c81a635b1069957f54f92f41a6600975120441f72a5ca41069dc182722462b6a53f5762659731a053d50807dc7d87e0006aa80261c9813f34f1519820a04006a981aa706bac1aa8062654973b04192c066a5c941aacca983290402619481066ad960c8681758321a0772a5ce413ea5b37fc001a7f06a801ae406b9419a306a981a2a0669c2a08fc18a74be001a7e06b8c1aa106a881ae437f067064b41ae70b97438041aa406a941a79525517896843fec8209057a842ff069c81a75001a7b069f01ae0069fc1ae10a65e7067dc1aa2067e01a266e6069d0025d5141065e99ccbf59a92e57a80069e41abe069f01a7d06afc186206237a0639c1ae206a801aa1068916f81a2f061ad4841a2663457d5372fc5f1538069c818a4539d8742090402108141156fdcd7fb6102415fa679271c95d84b050f83b254e01001a73069d01ab8069d41a76069dc1ab94fb06195cf81a2b62c464065dd7bc1a7a069ec19fe069bd4c003260cc1065e818e262d068e8e23256b068f98cea5f20ac11ea6613bc67466b1460097430052ece061c6a5320ac13aa4f20ac166f44c841a642ff0658c0069b41ab2065801a3a0658c19620659c1964001a6d06ac4fe9cdd2d418af069cd3b92dc2dc193f068e596e50e8106580c880069a81a6b06abc1a6c069b81ab0062fcdac18b84c196e6ea069c43ea1da01063981a6506f4f1734065c41835572067f83b83ec3941a3100fca8704183e7ee0fca96804183e7ec060ac4d01c18dc3b402a60cc1654983b041a316f34b00fa0097432041865202ea50e01009532306a5370ac1a93dc2b054e50868166006288c6508281001aa23fe17b069921d3082c10e7539741a04187e319740a043a58eea7710e81001a38069f41a3b068f01a7e17c339069dc18a62c1a3f0698018b5068d018ad00ec864052981823185084061d5c0b65a516c2ce300068d81a37069ec1a38068e81a7c060c42c899418bd7a9066c81a3c068fc19313230ab07513106888bd40190c8c11a30ad0fa0a4001a34069e41a37069e819ea0628dbc45102cdc068ec18b1068c10d05a528d7001a33069e01a36068dc1a791ba131068e81a3b068bcfec0068c81a77068d41a36069e0ccc1a39068e81a2e4ba063855e04c0fe80068c41a32069d81a35081a3767412a16d649edfb00068c01a31069d41a34069d818a57b60ab062dc1a36068dc1a2c1700638c19018602fd6210650638820638049018ed07d062e018e5063a418eb674075001a2f068c01a74068c41981a35071063ac18e9001a2e068bc1a73068c01a31068c81a7406117232f
  | 15 => 0x41b3c06bec1b3d0a057f065d1ed4aa95d84b0418ed4f5edaf87b05d0aa02c165da74a040539821a05bd01918e4006bc01af106cd41af206bcc1af406cd962819070b93f1067d1dc01af7069ec1afa52e620061eda8998cbbc18e27bb57833c5e8067e02ac1ab85f42fb0658419e233e00ca96204abc2adeb4193f2a806aeffb610a4152f57f67226807a2a86c1aa700a7425052d94e02a8bb81e83b250e01778582b8acb25360ac1001aea06bac1b2f06bb01aed06bb81b30404782ccfac19ee76a06bc41a753b95285fa061d58f5ed55c8cd978819f25019790a506ac81b2906f5ee2f53380ca963805788aa4a882955c9c9198de9c193906ad56a4abd4a95e9bf81ab62ae5c1aa253406d2ac43377563106c639721a05d90006b9c1ae806cb01ae906ba81aeb06cb4235b0b0064d4fa019eb0698c1aee069901aef06b8ced9ec95bc19ef4419765a46662a707e06abd8b01a7d06c8d5c018ef5eb06c063c98dc1dc1d5add3dd5e1ba9c06a81dcc1894c81ab306ad0006b981ae706cac1ae806ba41aea06cb02bc19343e731a067a81a6206bb1d981aed0698c1aee06b881af029ec55b8cc819ee633066e168d994a98032a5c4107c06ab52b98a81b21063bc18ed5e96356b54f56872b842f77c0608819f8659421a05652f36f6be62b06007606ac028892f0943c82b04dd5994eacdeedb725281b6ec94a07727e1ec12367b2001abf06b801b2406b841ae206b8c1b2506ca0186863f069d419e306b99be820679da570060ec1aab069e198552e32eb6e252a76b001abe06c8c1ae006b841b24066cc1a766774af06c9c1867066d00259514106b901ae506ae52b419af56606aa018e806aa41ad90e60ac13aa066d4d84d8cdccdd0dd8dc81b8d9d4f8006aec1abc06c801abd06afc1b21066a829019293bc3c19bf73b06b881ab77a60629d58cc9c19e35e4329653982b041aa23246f506abc7d4b91dc419b066d62c069c01a7866f063fc263a063898f01836066bc19a7066c4bdc006ae41afe06bfcae01a6465ca74a059847f8006adc1ab806bf01ab906ae81abb06bf4b0a006494ee019bb06af5cdc1abe06afc1a6206acde8818a353f06598e90c8c19bf5e006e325277069fd7f01a6d06bcc9c15818f16ec18e20654f8568141a704215200b445d06082c14e6639741a058953cc1aa006a84252076176261cc4023006a84acc8b8006acc1ab406be01ab506ad81ab73fe659741a05df41af1066d9cc81ab9007421105d20c868106998bf019b85393f72fe659821a055bca84be772084241069e97d9e4818b6069ec8a8ab48a00
  | 16 => 0x12ee43da62d81b05d0a042c1fed810904006e941beb74bac1a2206ebffb6a0641064c4006e8c1ba406fa01ba506e981be9069d42d0706c06a9c1baa068801bad0aa62a6c19305f2062a81b42ac836100feda3059b81a05d803f7290106368d86e729da8100ca76206d97292c133f233064c9b11850182d001b7d06df81be206e801be30ae06bac1a6f0a906606e8c1ba406e941b280a46242fe5ec06ca829403f72d0106cb9ec018b41f80699d58d0e50996ac19300fdb658045ec2543001b7a06dec1bbf06df41b7e06f80fe41ba006e841ba206dd90d41a2f562321001b7906ef81b7b06df01bbf066b02a81ae7060a1dfc1ba006e841b2406e8c281880be81b2606499406cadeb418b11f56f35a006991506484800b9636050d57bb6a58ca41239da96429058fc3fcfd8cc82e4c420157ab5ca93a054a93d21b041cc006dc81b7406dd41b7606ee14dc182100ba963057e40372e98137906de01b6c6790819e97ec63917d36c6be001b6f06dc01bb406dc41b7206ed41ba623706dd81b7706dac021d8d8123c0d6a0ca9ce98c6082c16bb001b6f07d0731d5c5598c441b0006dac1b6e06ec41dc1a600f876380419e70da7438056a8fe55a55a04f4c9d0981d8d95090f6323e800dca4304fa0c915ad5b4cb0cb4cb8006d9c1b6806eb01b6a06dac1bad0785e85ef06db41b6e06dbc19e406bc81b6306dc41b97b8ca81af46240fdcb58041b81af806cb9de8187e1e26e0068c55b43fb1da010fdc76804b90fb802e58c810feca98071d3b4ac132600b6536041b3006ab3b29d0a417d4e4bf610f486c16f87fc3242e216b657310a069cf486c1063a7fb690a4112fb6da43a050ea08681001b3806ce41b7d06ce81b3b06cf01b7e06906a98c5e0066fc1a3c06cfc1ab506d801b347d6fc2d81a605f50fdcb680418bddc8654905ad41afe067801aef1b20fec86804a6ba061a7213b4ac100dc843058f8025d0d0157d4819419337f0d8753290565ff07d06ca9eb425cc4201b6c873a061cf486c1001b2d06dc81b3006cc41b730688d6d41b3406cd41b295ea06bd425787b97ba7b806bac4001b2c06cb41b7106dc81a3006ccc19a9068d0bb36a5d0a410ff06488006ca81b6f06cb41b2e06dc1b5b2067f018fc0ae0e706cc41b3206c9910e85e74803f72c8106bc5fdc03fb2d810648863763818bf721820b04cadeedf94368bb418fe4aa5360ac16f60e8001b2506dad1066899769ca81523325001b2306c901b6806c981b6907c7a306ca81b2b066801affb97ed2b04db9a9ffb4842410f566f063e19b6a53486c10dbc14e5042810e506a001afeda9542904806bd907797bb069874d21b04006bec1b6006bf81aff06d84da568cc06c881b2306bdd6e003fb71c15a106b883f72e601061fd9f886e90c1af2775639821a05106b660001af7
  | 17 => 0x761d0424100d8743053bffb5d0a413f75cebc0070801c21071941c220708c1c240719819f206ac02131070981c27070a01bfc66f1276a706adccf04a033f00bd3f127b62706bac2fd79d2bd3b01abc06fad3b53e0fb0cf43e84424776062f8fb8f985001bff070801c64070841c220708c1c65063a81c68144c0cf01b7b070941c2606df19b98984991d02f849c3f72d2014354ad4ea06ae93ad3d8fa83e3a1c84241421773062ecfacf8e98f60ac1001bfb06ff01c6006ff41bfe06ffc1c61063981c6406bf41aae12c06a881c21070881bf766a1226a206ac8cdcca42ea552010f223f0b70f300dc8710419b8062a81a29063c819b31e44e60e54f24f3c87ed2b04bb450f806ac01ab206ad09c81ab506ab5d0f486c1062b81a7f865d74b0418a8001bf506fd81c3a06fdc1bf806fe41c3b4b613b43f004210205f06dc01bfa06fec1b7106fc01ab00fb67b651a43f03b018bf070f57ac3b598c19b342306890d0928d3b90ad38419ae001bf306fd01c3806fd41bf606fdc1c3906b89e812d04e418be06a959a41b6f06fe41bfa06fec1bef06abc3e99e9989f8c2ea542017e32b40ad0fa0684217f70096502041a2100d8723075d94ca41375066a7fb5c864132495c874a06d721d28106add537b4a9c9ed76a050ecc88dec021c40c137bcba810904006fa01be9070b41bea06fac1bec070b819c03fb69410f3774063892a04b41f81bed17f069936bfb228100fea870403fb290100da870041a7f0ea66a0601b700edc820403b7288107c0e95cef403721cc13e700dca73041aaab9ca65a042e58c20133747a46c7f436c32573142d18db8736d001bbc06ef41c2106ef81bbf07089ba9da51f4488186a3e84bfe874329041be1069e81be206f8c1a3806edc1a770e272d06fdc1b262e93290760a50e3441801b7432806a983f6e5a014a55a2db98219051a10990f109cbb18a0cf89ed7811d98bc1e16981aad59cbc3fb256013a0c9e876a04d98d9d09cda0006ed81bb706fec1bfc069a4b501bbd068cc2adfc58945cc19a8621174061b42066b43886a92439420001bb506ed81bfa06ee03ec5069d01bbc0bc3ff07f0bd068fc2e508c18607a5cb98219054e5d0281748210a04006ec41bb206fd81bb306ed01bb52ec06980eec3898e5cf81ab506ee01bb972306fb4ce0186f0b863806ae419f6061a03916b41ec706da9cc42f02b0183c064b5e85ccd4e508281539210a06cf2a4a8122a4b606c120006eb01bad06fc41bae06ebc1bb006fc98d01afa282f41bb206ecc1bb406cdc1ba866932d069edce42cd8cc1b3906dd02d03f72ce0106cf5efc18e32275b2069d83f72a60157146732a064f8cc0cbccc4ed06572061a09b0ec42d81a76465b3ca62a057fcb99dd418a9
  | 18 => 0x41b6a7273f5062a03eea560100ba95405b9818a84e52a1062eeebfb22816e363306da82f81be80ba5318046d019ad073a8bd4857306dbd5c41cae4702e98f486c1863d21b050d697218e815a10feca58043f2a5601ca9ed8b040072b41cae072bcdfc1c793fb47606880dcad7219281775d86432906e7b61a81001ca9072a81cee072ac1cac072b41cef6a70c876180418231b90b4101caf072c06bc2a41973073c41b3a0739058c6c1bdcdbd7c9bf82f41b734b706eecda91f15952b159d5d51c4dc51f8dc928361cc8241d87310905688dd04c1dbc0072941ca6073a81ca7072a01ca9073adfddffc2c43c02981d46d9cb41ba9064941cac072b41ca15a8066071c46b1d880210c84106eb01ce006fbd2c03a8ff45b86b05841c3d065881b6f2ebfed8329046d926aa061f4182500ca973072a7a1ec1069e02ea592016ef0fdca680403725c410bba65c74b07b67e1ec10fea658057947c86e033e81ed3e9da9820904f980071e41c7a072f8ff403fb61411a906e9c1c7f00d98230403fb21011bbec821090549c89e9bb65281232943d82b040071c81c73072dc1c74071d41c76072e15070f868c1c3a6f253d00ba96504182b071dc1c79071b42dd51781306a0068972fa1da813327e612b0e700fecb405b94f9465bd516320a05945c82c12787bb4694ba73642643506d854a80190c4810f38743109057e40071a81c6c071b41cb063d0fa72a070d95b41c7206fd41c66071d1aaf2bb722810af475067d9aedefccaf69d0ca41b95c84b05af4795a421a04eed9848118b92ccffd0b81b3a5235210ed4fe069e6dbb69281060c690f60ac167e667001c63072a01c66072a4ec256a086810c1c69071a81c3e3b07b03ae001c610718c1c64070b4021d0d4117146c1676e7063f83ec2810998f0e3ad3ef3ae3ba3ac3aa95a731a040070f81c3f0728c1c60071841a350699cfa09070a85a5fe18c41afd07195bfa1d0c8241060b59b418fb67e0943f64264ab3aa0aa001c3c072841c3e070fc1c60072887063b6a5360ec1071881c6306f981c3746206aac30ca6518059eda8c41cf858898d891350e71fc674063981b26005d99650c6811333a5634001c37071f01c39070e81c7d00dca92041af0519430a05464c8281070ec1c3c06efc1c3006a91a81d0e082c11f167406b89e84fe6a4f60ac112d0bf1f466c062f81afe001c31070c81c76070cc1c34071dc1b7f62f162481b35062c41af0070e01bae070e41c2d1386b8301b39a975439041c6c0eb0fa1286b967f0689c1ab2129068a86b07b36a550e41da9732906e63b4ec11e863d06b901b60cba830904684f959d5d0a0c2c11a606d86d72a5281519420a07fb4c8241a94d32b040070981c6b070a01c29070a81c6c465a965439044d81b7362362c070b01c2d070844b35d950e410bf12c06bbd8cc1b373f43f54eb4e767a5f13f82e606d2b1428
  | 19 => 0x44cc4d04d41bb41ff77f645d55b44dc4e06cc8805b819a91394ff06f8c4b54bc329942015b44a65a647d56712b061ad2a058058529c0073d81cf7074ec1cf8073e41cfa074f01ba50c89c1c72073f01cfd071cc1cfe06dcc1ca106be17941ceb1fd77d4240728c18a3067855ac7f85b01c66765064a94941a2e06ac01be152d4ea490944904a971730fdc9580419a64a66e04a5001cf4074e41cf6073dc1cf8074e9313f3c409df08941cfb073f01cf0065f948dec4183a1fb066881be64fe072f1af06bc7f01bbf6fb06f8ced9aec1aa84705af16b291b84d96a088019f476a063800073cc1cf4074e01cf5073d81cf7074e47a01be9484f8e0ddec8901bf7073e41973073e81cfb073bc197d1818391fa06fec1aa2064b9d89aec6b9f066f91bd4ffb210864106f9096b506f846bc8e4ce419a9072c01d888071fe07206ba43a44f80073c41cf2074d81cf3073d01cf5074dc02d9504106f98f13b2c885de01bf4073d81baf073dc1cf8073b002d95141065e4ff4025950411f5775060d01bf606ea8c1f61646b600b5434041ba113a4697273320c1867074a5cf06a819b823433406efd3dc4167066901978072ac187a066ac5a01c47ec7dc3fb29a011f8062f01b01ae313e13f160001ceb074c01ced073b81cef074c4a136187f1dcc1b7f060dc1cf2073cc1ce7065d53e87c9dc9ea0cc0183906ef53d7a1d086411641f2160072c81bb56f14665a5061dc19a83ac165069f9ac46a6cf190a8106ed4183f4741610fdc658071b69d2811f342473d160062cd0b019e7001ce60739c1d2b073a01ce9073a81d2c22a144c5db87dc1c62073b01ced073b81c7107389cd4197006dd4fd0182c1ed76d071cc1c366ae1a11ee13c063e918819fe06a801bb16ed4ba4735a36ad13d3f553d06ee82e550a01061c8029951410fd0f24214ee066893ad2b04f02d50820113c13d13e001ce20738c1d27073901ce5074a01bb80ee12d2c7cc1ce8065881ce906cfc1ae4073b05847bbfb6a0e4100eda8704ad1afc79dd9c5803f98989ede065f45ec6a87a038c48939c03720cc11601444fe072a81b7b27b4b1b64c83b042952a9cb55d81bf14be4ac579732a80b052fd2c52f96a92cd2d56e52dd2e5e980072f81ca84384a5436001cbb072f01d20072f52990dc7a6db29d281070d81ce0064e81ce106dd90d14d15c94994d51cd4a15369ca817284ba574578576001cb8072e41cfd072e81cbb072f01cfe1e90e4123401c34072f81938072fc1cb41bf73f0b92fd069cc5cc6c06c41a7706ba03e4cd019690668c1d21
  | 20 => 0x41b2822c001d2d074b81d72074bc1d30075cc19b906cb88f81ce3062a01c31074d01caa074d41d29234070d5fa87dc18ac0739818387fb1fb1fd260067ac0074b01d2d075c41d2f074c01d7223d7b464522106efc7ed7ec1d33074a08cdecc2b418b106aeddec19677b52b0074887f47d88d08901b7b7c1e01abe77706cdc894a0678c1b6f06c9818a60c8ec7a01b23063f022374ef1fe23f1ec067a88b07fc00669c8b89908ac8a80074a81d2b075bc1d2d075c08ec1cb9066a81ba72317b106ac1ca8bf87d08f55d96b47e01ce3066d819b70748c19a6263233b97d82b05c940074a01d29075b41d2b074b01d6e25ec154c8e41d2e074bc1d30072cc1d247e522f7af072d41cf0230072e8193c06980e901bf34a809bbd7dc35f55f4001d27074a57a01c754ac073d17912a00074981d27075ac1d28074a41d2a075b057ae4d1087237074b01d2d074b81cb107489f8c8b5eb41cb3073b88b81b75072e0193a068f8e881bf10f673506ae9bb56c01cf21ad5b1073ccc987806b80074941d26075a81d27074a01d29075ac6904fdeb52406236074ac1d2c074b4af41ba20748458003f6a1c11617e1073e88adeac191c90be3b21d0a4152e163073ac6f88ac1b725e65be061f41bee52a5e51e073206add6b41cf05a25ae3231bd066c93fdfb168d2fdca12993a019a04a7001d220748c1d67074901d25074981d68266757c48cc1a75074a01d29074a81b7f072b41cfe06c91dc57bc8a5ea41caf0c6f48a84941cb4064d81a3a37e72906fb56fdcc53d96c81c350e3073bd3c98813b81cee4f30fd5e90632f66ef066cc280e0646ed4f4b4c963a053dd3f57f40074801d21075941d220748c1d240759819eb431070881bb352f231071f01d26066801d27073f0d2c89de9c81bb2281f85ef1f95ed06afc706cc01bb2063c01a81adcc018f2064941b0fa5cb99f81bb5070cc1b43365161067e44a4bac19b1074d8fa8881c801d1dd81bbb5bf073e92f16f41dc1bc1c2e7218e810701ab0721ad1ac001cfe0758c1d2207591bf01dc187972552d06ec17ac4cc032ea58100cba91041be7073e019d3c96e53c0f956ed3cd3d1394c9cf98186af873109057e4fa57ddf913dc0073e81d3f073f41aec06ea84817988adb848841be5222001cf9073e81d3e073ec1cfc5ba23f0958c1c75073fc1c7606ed488049d5b88843fd6a14c00073e01cf9074f41cfa073ec1cfc074f85dc4c818a55b923e07584db10a549c1c74073f81c752b0
  | 21 => 0x41c7177aedaf84b041d38064b997690a81001d78075e41dbd075e81d7b075f01dbe4ff681b792a90670c1c7c073d01d7f073d41da006fd41d74068d89fdffd99c183e072801a35233262071b819ee3232eb074d81d60063dc99ad4f20ac1063f01d302380689818ff063f9406db9dd89cc1921068ac193d001d76075dc1dbb075e01d79076f01c650648c1a7128a9c1941ae9075f01d7d075f81bf3075c81d7f076801c7d07727d7fd069c01db627e26e1ec1fb26f0fdba98041b3406e949809846071801b29073d41d3d0629019ea06eac1b22067b41a71ba8d42b055c018af1b8b3ca72a0419aa637410a069cb506c16c0075c41d74076bfb21c864106ff9fd81c711aec87ed4b041ba9069a80075b41d6e076c81d6f075c01db3070f018fa069a0b27e701c71073a41d73075d01cea075d41bea073e01d69071d09d1fd01a67071d5ef018f22372751e306bcc18f4063cf2a10864106a8c18eb063901d25060b43fb25a01067d818f7069a81ced2f518bd8036108c176a069981b61c97ed4b076a5d0641063d819e2063dc0210404117f001d660759c1dab076b09dd5071a81d6d06f8dfb41c68071b818eb00da843041bbc063b018bca97d84b0418f306cec78400758c1d64076a01d65075981d67076a40261d181061c01c31068f49cd1071981cbe075a019e2075a41cbf075a81bbf074f80261d081071a09a1fa01a3b067881c69075b0197c7b006dac18e622b061c0186a066d81b77067e01ae706ce019b9068f41b7c7f4061e818bb06ab818e9065d82061847066f419ee060f0186c061ac0075801d61076941d63075901da6067c61cb506c1875d42b049bc1d65075981d3acbaed8b04706ed5f903fb2da010ee066d81afb0679c1b6c0619c1af6001d3b074f01da0074f41d3e074fc1da10d8765805d9c19f83fc0063214049a880e2070a018e6068cc1da25bb068d41c3d075801cb62607e00718019b106afc1c61061c888c6bc0194c4811797eb063801aa51018ac064a01931061a81863061ac19e306d066c86a82e3fb5042411aaa92d41b040a95d42b06a761d6810608c1874001d32074cc1d77075e1d2c89c2066c81d3906ebd5f02cde8568019419fd57e1773262ef77d06ca4bc05f80074c41d32075d81d33075dc279c2898819b1074e01bae7b87a006adc19fc3ad073f81cfd2ed1212ec071001d30074c41d75074cc1d3406f8c985ee1d248941d372377b7074987fcad0bb5ee5dfc7e88a01ab62ee77b2293ac06ca840c1d291422212a9066f48888bc1ce92301fe223263067b80074bc1d30075d01d327be068cc98019ab2a8074d81b21067e88d9ed9ee018b422706ad46e09ec8a019b522e22d22f066e88d01ce8067b47f49880074bc1d73074c48fc1a32074d48d41b20067e55f1edc7e08981bb8227066e419bb
  | 22 => 0x4a9c18ad06687b2a5d24133212e068a41b73001df8077e41e3d077ec1dfc078f8ca439cf077fc1e20077d0bfc187f08b88bc01c2c2f1069b81bb70c1c28071c01c33075f0192306a900077dc1df8078f01dfa078f42b8ca03981cfb075cc1dfe075d01c740b32fe061f81cf90619c1cff065d8bfc19b106ad41ab42e5238062e03ac19a3075ec0077d81df7078ec1df8077e41dfa078f018b9061f81c2a008765404c981bf606da01d71077f01d72077f41c72077c41b3506ac41b230074212041db9ecba8490419222fa061e818fd06ea8bb03fb2e60127706ec41f81c2207f06cd01cbd101b3e00975340418bf79f0b4063981be807006abc1a6d07506da9d853a0419f1001def077c01e34077c81e3500987520418ae0bd073c92d81b61075a81df5075ac1df6071ac1dea06d9f2e5d524106bec1cf5065b0192606da018b6063f01a620698c18aa06f900210840107888c59ce108681394067a53064880077a81deb078bc1dec077b41dee078c03d41beb2fb0754b206cf41d66077c41d67077c81c67077981df4073b0bc418710042103041b292b32f12e126e0b306d90b881d41ba807606fe41c24072d01e2506df41aa0072007621105e55fcdfbc1d68076c002a595c196a852a048f418f5068f002a109c1063901b7206cc41b3b00a97510418ad00da755041922963a42b065aa14e81a53d42b041a6f853d42b054ca102c1b6ca53a06db29ce8100d8755069cf50ac1069e185cc82810b96108065aa0868196a521a05ecb29760ac1001db4076d41df9076d81db7076e01dfa07498b942d41bb5072e01b27076ec1dbc070c41d3f076c01dbe2bb060ec01d4c84106ae89f4aecaac8e0ab1f06dc81801be3975a82b041bed071f5ee41b66229063b81d32075e818efdca8429041d018e00689c1a65401a6f06cf818ef068a81a6023a5ad061e98c5d02c123c93a721a064ea08681061e1eaadb29d681a75d82b040076ac1dac077c01dad076b81daf077c41aaf2bc06eb01a35341caf0749c1db2074a01db3070a01da7069d8ac8183200d43250418b9068801867072c82ea58a01064b81a2227306cbc1ba0060f01be4a97d43b0418e12e1072cc7068dc1a24064c00258c841a93d42b0419a7081bfe062c41d29068c80077a818af752840b041dab062f0c6548281065cc1c00076881da30779c1da4076941da6077a01a2f009875604ac8c073a81ba2076a01d7d098543804a9c182726a27827906cfc1bb006eec18fa272062ac19b50c18aa068f8187b1018a0141aec061e8187f061f00075fc1da0077901da1076881da34c1aa3141a2906e80ac01ca3073ec1da6073f01a6a068b8a9818260729c18fe06afc1a2c26906c941d3806ee89b41ab67f1063e49c418aa062a41cab066d0187a072a8187f873d42b041aea068f3fb61524132800dc85304187b061d81878001d7b075f01de0075f81de12ac06a181a7f071fc1cf7067ec1da2073e01bf82a2060881c7d067f01ca30648018fa26506c8419210648c192206ac9dcc193f073b58074d01962068bc1b72
  | 23 => 0x1071801a0ca4d9ccdcce01bfe071bc1c75071e81ae0066e41d2a2fb06fcf1d7b52c10789819e3067901aed06bac1939065a41968001e3d078f81ea2078fc1e6007a8c3d0236e12c0e8364075841db9079901dba072e83e419c1d3f3273650759419bc072dc1a21077d81cb4068901aea074a01d3306bb01bf1077ec1e25067882cc19e5067903e81c34060f0ce419e706bc41a23001e3c078f41ea1078f81e3f07a88b48436d12b3630638c1d60076e01e620798c1db9079901cb9078e018e50799c18ab303cc18f92f73262e107590a8c3a418a606f88caae5f612c10f8066e81df477c066cc1878070c8b8419bf060e85ec19e6061ec18a1075d01972075b818a4075c50caa02c106288c843840078e41e3a079f81e3b079fc8081ab9079801cb6062a01c30179065a1dfc1aba581875001e38078e41e7d078e81e3b078f01e7e06380da438ccfce1c1d3c078f81ab8078fc1e60078d0bccc888069cc18a7074fc1d6006289eb802594cc10758018ea068d36a5d0e416c1d6f7bf0ad062ced9710ec10aea95d43b04187006ba01d3f061901ab50b706aa81af2063e9cca102c177e3ab77d061f17e41aa42202221682e06c0078c81e33079dc1e34078d41e36079e04ac83630bd339062e44cc1e38078e41e3a078b81e3c00b653104bb0becce4ca4ad8ca82f41bf00be071841c6c060e0c8c1cfc06ee4bbd8b4018c8481060ec596a742a041bbc0de89ccc1aa57690843218041aa7063d1da5dadfd4183d07585dec2c41d5df13c018280629018f877d001e2d079c81e30079cc18220658c1e29077d418ea001e2c078b41e2f078c01e722ab33d0fb0b7333062cc1e32072a499cac4182c060ac5b0193b26b06af5dd1dfc9b5ad8183b7fb2b2060b419e0067c0182e0b32f3001e2b078b01e70078b41e2e078bc1e7106ae8cf03e82d8cc818b2068f41d2f078c41e32078cc1ca80789c1e352e63333232b01c1d32074ccc902dd9ac01d0c801061901be90b7060bc1c3a065841c65061c019a4073d4b98acce0b9321804e0c38018e6061dc2060c01df12a02b6060e01aed060a9ff819ed06ed82c018282e2066f4182c060ac0079b41e2f066b41877066bc19a0066cc19ac001e27078a01e6c078a81e2b079b418af3380b232e062b9d9c1a39074ac1e2e072901e232e22ff00863210401d8c841074b4bf80210c9c106f8dd941c342f2070fd5fc29c1ae21ad3af078e418ea0818f0064cc69019672b1001e23079a01e26079a43a1d8e010fe8768043a1d8a0106ae9fd81861071bc19360789c1dfc078a801d8c8c11aa068d4c981beb06eb18fc19803b21cc10ab0608dfe01978073a41e3a2ba068db1fb7128100dc4230430608d7e09cc18e5ca6d42b0418e557e076840077e81dfb078fc1bf1073f81e2107507488197f
  | 24 => 0x1081c2e063dc187606198007a801ea207a8c1ee606ca8ec44ace9c1881cfd33b7f2061fc03b69141068ccce018a1062880079f81e7f07b8c1ea007a841ea207b9019610649922c43af1293a5064941801ab007a901ea5079e8606ca01cab06de8ce4e98dd85063ecddc1da5070f418b8073f41cae072d1efcdb1fc41cf700fd8450479c3f61da011e86a012f06ac81d670629c0079ec1e7c07b801e7d079f81e7f07b841caf0648cf20eb0e881922741df707a841ea2077e01ea3079dc1e6077f0ce8c187c3740818aa075981c3a076881cab073e81bbd7ef076b40079e81e7b07afc1e7d07b801b26070b8eac5a4e841921074841df607a841df7079d8e88dc81d2207594dcc1c39072a81bbc365073c8d981dfe12b001e79079e81ebe079ec1ebf0708aa5950a4127407980ea459c48c18ff681beb0788c1c2033707990032a1141dca4329072a3b52c17b2072b5f9c1b2206c841ba306bc41e6e001e74079d41eb9079d81e77079e01eba064dc18fc20e943fcdec18fb594f01be7077c01e7a079ec1df1079f01e7006ed0cf8df0db0be41b3006fbc1e2d073d8db44801e60070cc1ca41c1bae072a81cac7e67ec617420a041ba1ba8d43b04778406d802ec193b96a831a042c4c6108281065941cb3001e61077f81e68079a40079b81e6f07acc1e72072881e27078d81dea077ac1ba86f806ffc1d39072ec1bb0071a41cba076d01c74001e6d079b81eb2079bc1e7007acc90cdf8dd018f4074b01e74079a4cdcd9418f6071dc18bc078999073bcd981c67071f41ba700dc433041e38063a5f9018a8069d80079ac1e6c07ac01e6d079b81e6f07ac4737c13a0f637234192e0779c1e7106bac1d2a079c81de8079cc1ce80799cdccd8c1bab075c818f4062e8d901be6075d01cea071942a14860106bfb2e614a41659842a041ae9069c9db0197707281ee9b070fc18697e0062c55518420a0418770098512040079941e6607aa81e67079a01e6907aac1dae06c801c6606da42063b4dd83c0db018ec1c1d6906ee01de106b941d24079b01de2073881e3106c841beb063d01af433d075b419ea063b819eb33e070fc1ae6069bc1974071f5eddef41c3c06dcc197e06b841e3e0729c193306bc41c6c065bdef01970001e64079941ea9079981e67079a01eaa06bc41dad06bfc1c65063b0dd43bcdac18eb181b68075a01de00748c1e6b077841ce1079801e3006c80cb8db0cf01bea06cc81d6c06fcccf41c3e1b01426108601071dc1a6d065c81c7b7bb070e8197c0bc0fb21d52417b9072e81c69072840065b0ccc1dc196b332064bc1e3a001e60079841ea50798cdc4d9c20f1076f01dbd32a06cf019ba065acbf0196a0c193b001e3f079801ea4079841e620798c1ea5103370366063981dbb06afc1e66076f01e3b
  | 25 => 0x41f3a07bdc1ef807cec1a481c1e63077e41efc079c81efd4ad075c81ef1063ac1b6aedc8419041962074e488c1d6e077f01eff065f47c41a73071ef6ebf22c132edbaec8b041a7f0699c19eb339074d9d3470b830b069f81b7dd97ec4b041e737f2a5c8641001eef07bc01f3407bc41ef207cd418c1d66068d402108541073bc1e3c069981df207bd41e6b07bd81e7907ba818e4068cc18b606d8c1df6065dc18e2069b5ab81bf6066bbb6108641065a01928066ba597612c1456942a81b042e5d4a01069d836e5da010fed968041a722c7e81ea1b65d84b047e019763b10fedb680595ccdb5e84b076e7a12c153b942a058ee50a810dcb538041bbc069d41aa7b5ca42a0436d48601001ebe07afc1f2307b841f24481eff06da47077881ee5079a418b4e842109041de5edca8090772ba12c100e8745041a64069b9bb41aa00dc6538041b6d069bc007ae01eb907bf41eba07aec1ebc07bf8c069941e3a076f01ebf0798c18ae07783b72a06410699830fedb38041e7c068a8932c201a6418007ad41eb807bec900dcb3206cf65ca81078f818a90698765fa12c1edc974907fa1086410fdc9680772bfa2c1001ead07ab81ef207abc1eb007bccef85f04e0ed102c3081db1078a41eb4078a81eb5074a81ea9076bcddc196a079d418a50749c1a71076d41a2c068c81e66069d01b3a0768c1b3c079ac1a34133068d45a81ca4062b0ea41a3706d841a73001eac07ab41ef107ab81eaf07bc8ef45ec4dc19333ca081db007ac81eb307ad01ea8065a41e74063d818a4074981db3076d05a41a79063981ca3070d0d001eab07ab01ef007ab41eae07bc51085e89076bc1eb207acc1d2807a9c19680779018fb079cc1db3063ac1d87ac1ca2001eaa07aac1eef07ab01ead07bc103bb1793b106c201dae06ff41e2607ac01b2a07ac41e2707ac81d2707a98196706ee018fa3653743b232f079c818ab076c81b2b068a440798c196b06888cc018f3068d818e7160078b8186506cd81ce2067d81db10639858819f80639018f00678418e00778002dd8c41d843209045941c7f0629ca06f36f001ea707aa01eec07aa81eed3b81761323ae064b8a143076ac1ead075981eae07abc1ea33713af065932e610a41070b019eb06d881dae37406ee818f83733b9063881db23a606d905e81e7f37706c88de4de0007a941ea607ba81ea707aa41eeb073e81c6e3b6174130064b080c1d2c078841e22073ec1c6f0769d08c1c2b076a8dc0183806f9c1bbf371076f81cfd138ec8432905fe5ff0193b7fb072ac007a8c1ea407ba01ea607ba433b41723aa064a860769c1dff07aa41eaa078801e7f0629018f33ab37b076dc18b237c00b9764041d6d071841963072c81bb606f90183d076d0007a841ea207b981ea307a901ee706cac6b0ec84b0ea01928101ea707aa01eab063b41da336b061e41cfb063c01a3b078e81cf85632018a8076a01c29062ec1d20
  | 26 => 0x107dd819701390a90b5070f018c1f81ce1001f7907de81fbe07dec1f7c07df41fbf0ed0780fda968041e01d6f075e41d6a07b98021d91810a3079ec1f7e07bd01df407e84196d065dc02195041067f81d01dc1d2507e8419ff072071f818c1ce0edca989045f72a5d0241681b6107794fd0788c06ce81eb91c2bd7081a7e072e01b2007806dc0007dcc1f7407ee01f7507ddc1fb90e7077ac1d68075d01db3bafed8a041e7606fc81e3107de43079e81bf306db6ea3f92c107484c072f01cb8412a9a07806fb41bfd07bd0007dc41fb507dd04a41bf206de41de807ad81f77070901b60077070cbb61c8241381cff075d4a076a41d7d181d7e076b0007db81f6f07ecc1f7107dc81fb4076f419f607acd6801eea07dd01bee07dd41eeb07da81f77079d41f41c01fae12dc87e42b041fac069f81beeec86549041de41f6ffb2a81068f01b745ae0769771ff92c13b106ce81da7070f419f7001f6907da81fae07dac1f6c07db41faf0bd06ab81eff075a81a7a00fedc207723f92c1079ac1be707db81f6f07d8c193b064068e3f9084241079b8032ea40106ee372390ac1d75e42b0761f90ac1072b5eba9d720ac1511e82076e41a67069981b3106f891c018c1bed07c068001f6007d841fa507d882d06f41a6a079901ebc07d9c1ebd0738c1e68072abb6e9d24106ce01e83fb6e60106cbadb5d4e81b9d753a041d6a06ee04d06e81b3c06cf4007cec1f3c07e801f3d07cfc1ea1074981e3f07adc1f6207ae3b61d5241079881ca406c9c1ca606b881c45a81be9079942069fc1ef0069ac4068ac1caa072941ca8001f3907df81f3c07dfc2b4196607ad81f35064bc1eb80f80670683a007406cd6db61ce81701c7f001f3a0ab064b54edc8549041a35a9c852a04007cd01f3507de41f3607cdc1f3807de82a032a61e0146b068b11941e3707abc1f3a07ac01ebe064a41e16edca5490432a5da01066e81ab006ec94ea10a81070e019e6067c01b3906adbb729d2410b97218041c7c72906bf81bbd07e070845c82807066bc2841e74071e81a7fa1d5241521a80b076e7a1ec1b9ca52a0436e4860101d6a10a81b9ca75a041e78066cc007c941f2607da81f2807ca41f6b079067ac1ce0066b41e2907a841ba507cb01ea207cb41eb007c8418fb06dec1ebb078b41974066b81ba606a93b7210241067901b2d065fc19e52be06bd01a5b06fdc1aae066c41aea001f2307c901f6807c941f2607c9c1f6907706ac01bfe0da98780436a58e01073e01e6f078941f28079f81f29075f81eac07bf418f706a9c19210da97680419a907cac1ba106dd41cefedba84907b72a124106ddbb71086410686019f6b3da92a04197d071981c6706a901c6913b61c8641075a2db61d681074981a3b001ef907be81f3e07bec1efc07cfdf901ba406e981a27077a01bf47ba072b41dfd06de41f2007c841ef506dd418a2072881e21060dc1a7e071901a7f43206de8206dbc1e7a068c45d81ae9074a01d27001f3d07bec1efc06c06dc81a2207bfc18eeedc4109041c60a92c41b0419fc36806b98007bd41ef6
  | 27 => 0x48b88bedb729681071f48c694f20ac1b6da73a06db694e81067ff69790ac1232235233001fe90a0b81feb07fb01fed0a0bc4f41ef206cb81b64067c08064a41ff007d981ff107f9419bf066f428210a0942c01ca0141d66224081d7d067d01fb1064ac1c3f001fe80a0b41feb0a0b84f01eb306ce81b6307d941f734f000dcb92042a81fad0bb13a07fd81ba34a6eca654904007f94282a07fa0282b139e852109041ae307fac1fec07f8003a1d541070e41fa907eac2981d7706e98007f88282707f94282807cb88881fe907fa81fbe070e01abe06b84007f841fe20a0981fe307f902827135073941c6b077881ee307b941f3d07fa01f3e07ef419b7076cce07ba41bfc075c01b6607fb01d21076e003b6e941066cc3fb69a01071d81b8036ea40106bdcea43e403729881071d4d84cf01b3dedc43290438018fa070b41a2a07b9c506eb044e7077a81ae60a306aa80361d8811602c4fc20749c1b63071a86b01cb6071a01881bf307dc42982e01aaa06ae8007ee81fbc07ef44b81a28073f819b007dc01b340a50e706bec1af406aa81bea06ab01d34477071a41d01f81d41e0007ee81ffe07ef01fbd07ffc4b41eeb076b8506806afc1c71066bc2fc1ad7ac2f41d71075ac1de706bcc1df90675f5001fb907eec1fbc12c06eb41bb1953c42b0419ad12706b86db72568107ba29b61d681071a41d6d0bb001fb407ed41ff907ed81ffa128076981db507ae01fbb07ef81ebc06fbc1c6beda6549040369d8010fed768044eda974907b6a5524106e901b7f001fae07ebc1ff307ec01fb107fd04883fb6a601582b41d7f071e1fbc1dae070dc1f2907ed01f2a07ce01daf0668cbb819f9068d81fb806fa01a6d060fc02995041509ac1ba10b97428054c91e81b3206dec1eb6070e81ca6070e0906a902b81e820e6068b03947bc2fc1f0007ea81fef07eb41ff0077e4307be0507c9c1f35067f82b4407b0ef073d87b81fd1d02843f41f82832e7a1ec10a1189b8c36306a9c0078883b0d883bc507e001fa707ea01fec07ea81fed077d81ab107c8c1f2407cc82a81e02847ac1d2a4712c3e81ec007fac1fa907ea81fec075e832a1d60107bac1df40a8074b01fac5b706dd5ef01ab00db9538051b81e83dc3ac1fb60f5076a81c77076cc007e8c1fa407fa01fa507e9c1fe9075d4d076901f7f071cc1b643908c1dfd141eb506aa41d3e620074ec20c2941a30071d800f60650bd4c007e841fa207f981fa507f9c6065a01f7d3e8071b02c02bd5c87fe4b05b001f7f07e801fe407e841fa307f943cc1c2c07681806d801c6f07bec1fa607bf01f7b07ea41df9077c01981aa9181ae407cd41ab007c641a700699486610281641dac073b81a01a2b073a96701c2e0620b9dbae87b07b6e552410703e3dbafe8b04007de81fbf07df41fe00ee0669c1ef7
  | 28 => 0x10a1b428af1bd0a284021d958106bc0707ed81dab071ec1dbb0a1bc1fe50a1c01ee50a1901a3e00865430429c4cbb71d5241225077841ded175129105a81daa072a148c197a077e81b2f0604aa0a0b81def076f08f81cbb06393a852a041cbd07790bd3f71042410028630a19028a80a2a41fbf07f80283f0748c1e3207098282b077dc00a18828630a29c28650a2a06d82867101fbe0a1a41fbf0a1a81ebf14bb8622107ec42d81ff51c1ea6875ec4b05ddae876a041ff1074dc28a807acc00a0fc28600a29028620a2946cc28640768c1c72076c81fbb0a1981fbc0a19c032ea14106307280ba8036ea4811fc07eb01eb00b107fc01d34dbfec8a076bb1da81fec75490400a0e4287e0a0ec283c0a0f4287f1ad07fbc1bb406b84187b078e8286007ed828610a0d42863068bc1b630a1d403b72141063a83fc2b5be930ac343fb6ea010a1fc286575e0640a1bc1f220da753804029d4c810a1fc1fe600a6323041ff1da7ec4b07b2e9d2410729c1ca826106dccabc1e76ba5c42b06e8f10ac163a521a0436e8c6010a0a0c694828100282c0a1c4282e0a0bc28721a007f881a33101e2d0a0cc283407edc28280a0d81a2207de01b3612f07cb01dfb06bd01e7d4a31300ec0e6071ffb72086410e80a821080439400a0a4286e0a0ac282c17d0a1841b6e07efc1a30078a828300a0c419ff06ccc2865081ce007fc41fba079c81dbd074e41f7c06206ae01b6a0a1a81fe21360028280a0a4286d0a0ac282c0a1b85f01f76075ec282f07e94283007ecc28240a0c819fe07ca01df7071f81c7d12a12b067f04b01ca106da43ac1e79151fc3bc1c7b06fac3881dbc00b9634041af006d909e01e334b306bb43889e43901ef70e7076a800a098286b0a0a028290a1b05e81b6b07ef01ba106ba81a2d0b00a0b41fa30a0b81ea307ec428220a0c019fc067e82c428620ed076843c5ba0707a0778c1bb3074841b682c1c7b129077d76a3b12c1127071f41e760dca938044a039c5bc1b64071dc1be74bb29d52417ff467b3da72a05384ac41c39071f69cb106c10028200a08428650a08828230a0902866174078841fb606dec1a2728196007c90282707df4282807ff019f6077ac3c0286113b0a0f060a0e05122edba809041b7e07ec01d6b074bc3d01aae07ee03f01afe065841c370db6218041aedb6ca52a041bb90ec001ffc07ff4286107ffc28620a1901bba07de0282307de428240a09890a0a8007fec1ffc0a1801ffe0a1841ae307d9c1f770a0881f780a08c1ff70a09480fd0a0a4007fe81ffb0a0fc1ffd0a1812a81dae07dd81f770a0881ff60a0901fe20fc00dba940428270db963804506b80007fdc1ff80a0f01ff907fe8283d16b077e01fad37006dc81abb067f8f07bec1ffe07dd01fff5af07e881ff30a08419ed0758c1d6d0e70a0cc025d958106cbc02a5d4c106dd01eb6069cba754907b69d524117d071a43daa3fb52810f40fba76807290842410798419620b30a027db9da76a042a81b2c06ae02b01ca3
  | 29 => 0x12e0070f41c32070941ae74e40a2a028ef06ad01dbb079d15fc798f07eac1ca3070bd7a068c1c2a233076901f311a2eca7219041ea60028be0a2fc29230a38028e10a388292423200fed84041fbf1e3070c43f41d670a39028e50a2e41ab307cd0d070e82873fe842090428a4079c0286b341fa7071fc28f4d9e876a041c2a17e2900a287b6ea0641dbae84b0428fa93ba42a04287142a810a041b66edc8109058edd0a8107ecf6dfa12c193db72a0400a2c828b30a3dc28b50a3e01fb40a2e428ba0a2f01f290a38028ee07fc828fa0a3f000a2c428b20a3d828b30a2d028b50a3dc8941b7406cb828b80a2e41f2e0a0f028ad0a2ec1a01f2907fdc28310799428a30d965380428606890740a2f9e07deeeb21d6810a3ac48c1d2407494af42ac286c075981d272be07bcc1be2074a41bbf074a82836d9eca6a054e9c86810fed938041b72079a54e88428193dba2a06e8b106c10028a80a2a428ed0a2a828ab0a2b028ee07cd028370a0e01f2f0a2bc28b00a0d428e007cc0cd07101ff913d64ce84f0283b07ab8282a16307bd04a76e3f92c1dbfc86a041f210a39c00a29428a60a3a828a70a2a028a90a3ac7e41bea0a0d028aa53607cb028ac0a2b428af0a2f41a01f2d0693311828b307fd83e4283806a08283606fa028ed079881ef8079801d7c07fdc307fe01cf90028a40a29428e90a29c28a80a3a8282d06eb028330a1d8283407cac28ab0a2b01f210a2801fe507cb0282b0a0073e42827073f0287e073f81cff077b41ff60a0a81ff7071801cf5073e01d7bdaec86a0400a28828e70a29428a60a3a07d81f2e07be423c28a90a2a81eff0a0bc198cb83d81f81ee606dcc19c28240a0d41ff20028a10a28828e60a28c28a41f50a0c9007ca028a80a2a428e90a0b81f290dba93804190cb01ef307d901be30f4075dc3a994e01078f36bae1a817c282306dbfa1ff12c1865ec4b076ffa1a8100feb850428bb078e6d97b12c100eba670400a1dc28780a2f028790a1e8287b0a2f47ac1e2b0a09c282607bbc1fbd079b01aff07bf81a6d0a2bc1d7607bfcb14282807bb87101df81a6074f04e83fb61a01070e761fb12c117b06d981ff700287806e94c981b6507fd800a1cc28b80a1d428760a1dc79c32a10a0107ee01e260a08428790a1e81f3d0a2a828ae57a0ac0a08c1d29076884d41ba507aec1b21070b81ebe06df47941e780a2cc28a40a0e000a1c428720a2d828730a1d028750a2dc7941ee6078941cb207be01de407bb8286d0699c1cb307be5a8c1df80c1c2d1341a0ec87209044941e76072e41ebc0749c1ce10028721e31419a3069941ce3edc7209041eba079d000a1b428b20a1c028710a2cc7841b750a1d028750a1a41a63073885bc1e3c073944c05c41ce70a717707ce01db6edc8749041fbeb9dc86a041fbe072fc00a1a828af0a1b0286d0a1b828b01be0c1b2d079ac28710a1c82866069804481b74077941dad08aa81c01ea312d505b880028690a1a828ae0a1ac286c
  | 30 => 0x48c829313af1300e80ee07dac3c400a48829670a490292527607c8c908e0a4a41af807c9c1b700a2e4cbc28a60a2e01bbb076b81f6507cd0c0a4b41eb11400a48429220a59829230a490296727507c8883428250a4a029290a2b028fd06bdc1f26078b01b71077ec28a50a0a41bbe0a2b828f3076b41b3c06efc1b7c0a2e81be0266edca829041ba15ea06f801c3723b27306f848e01cfe07cfc19650aa02c123c066e400a3f829210a5909c81ef31ad06bd028b50a2d01eb0108e48b7b2108241ec87329041f3e07c8c00a580296126f076f48886d01e7c0c1f3d07c8800a3e8293f0a3f028fd0a3f8296026e06ef41ba207bec1d2c0a48428f606bc0607bfc1c241c287e065941f2e07cbc28ec07cc41da610292507aa47f01ee91a923506dec8841c25ed87329042b81f20b6dc85a041eaa07cdc1f3107aa000a3dc293c0a3e8293dba965490428be0a1d828fe0a3c81bb30708000a3d428f60a4e828f70a3e028f90a4ec9a41d7f2891350749c28710a3f028720a3f428a00a3fc29230b93a107606500764210428a11211683a90a2f028a30a290194292c06307db908c1eb17f4076e070a1d82864cba72190428a60b807cdc38769bb12c1ba7ec4b064f69ca810779c1941f63d9eba6a0400a3b828ef0a4cc28f10a4d0286f0b90a1a828f50a1ac28f60a1e42f0287b07cc8283d0b30a28400a3b428ee0a4c828ef0a3c02933261075dc207fbc4b41f740a1a428f40a1a828f507da828780a3a41ae31f1741f7507dace881ba2076c81c330a2d4307807a8442210729c1cb01b01fc3fc07d9092828a31880e317107ef48d052310028ec0a3b429310a3b828ef0a3c02932260075d81fee12c0a1a028f30a1a428f40a1ddc0a1e4e841b3a07ad8283d0a2d01f6300b8762041e7f0a1e81fb60dcb768042922124187646b43145b81fba2310a72108048b400a3a028ea0a4b81ee90a1e028e407acc286a0ea0a0e88b01c7c0a0ec8bd065ba42a0428ad0a4a000a39828e70a4ac28e80a3a4292c23a0a19c1e69101fe8126075c160a18828ed0a18c28ee0a1c428e20a3c01abc0728c1f3d06e8c3d81f370a2b85d41e7a0a1d46b41fb1072a428fe5ee1a92391ba2370a2b08b130a49d5a5206dd400a39428e60a4a828e70a3a028e90a4ac8e418e307f9c494af150a18428ec0a18828ed0a1c028e10a3bc1abb07cf01ba2b75c84b041c290a2b01ab8079e028730a1d07a81faf0729c28fc070cd7b069d30c1c2e07a841da8146981de30a19436dd4e01079981ca007cd08d86dc8d028a92294029245663c1b720028e20a49c28e50a39829284e60a2f828a81660e40a48c18e30a1ed8ee9ca8106dc000a38028e10a49428e20a38c28e40a4988d01fe21200c28e70a3a0286b0a2f028ea06ad81f37
  | 31 => 0x4adbfa10ca410029610a58829a60a58c29640a59429a72b50a5982a1d46011c1aa0075c828bc0a59829670a2f429680a5a8286733b33c0a5ac5a0fb0490296e0a532180419303361b316c12e06a9c369d460100a751204282512b0dba51806e9710ec1069f8480da8be8282600293a0a4ec297f0a4f0293d0a68028a3077d41f3b066641df606b981baa07994182207ab428b60a58428b70a58829360a5902926078d01e680854218041ef0441eb406ed8607db452eb2e70c8ec4fc29670a4cc59829320a753180400a4dc29380a5f0293a0a4ec297d2ab1fa06efcbd41881eaa07fd8293f0a4cc1b2d074cb6e595241078b05ed5e8dfc1a7a3762e6070acb9c1f790029350a4d8297a0a4dc29390a5ecaa4197f201bbd07da41e370a2d828390a2c4293c0a2c8293106e94d88283d0a5801ee42222371e4079fc9c07f0d941c230a4b81db16261fe36b0029340a4d429790a4dc297a2a80c8421804bc41f6700842120428367fa0a2b81ff10a4e428af0a4e828bd0a4b81b281c283a23507ab41da81f526d16c074b41bb307acc2076941e7e13d079f0d981e20070ac1bfb37c0a5a0dc8decda0dd4de81d30071a400a4c429320a5d829330a4d029350a5dca943108420106ee01f64078c828b10a0d028ac0a4dc28ad0a4e0292c06c9801d508c106dfccf0df41e730a0dc1eaa076881da50a542180428e407fe41c6537d3ab1f906fdc1c6606ff01cfe0708cdb81c281fb076a81f3ca9c853a04eac1d2e00292c0a4b429710a4b8292f0a5c8a801f7b0a2b428a80a4cc28a90a4d01fa90a4a0293622e07688293a0a4dc3c0ee029381391321a03690f80a5902926128079e028e908ea428e20a5a01e66074f01ead0f90fc0fd1200ff00292b0a4b029700a4b8297107edc1e6fec87529041f720a29829310a29c29320a2dc3bc28790a2f400a4a4292a0a5b8292c0a5bc9f428aa0c1db5076d8282d0a29429300a29829310a2d029250a4cc296a07694283106f9828b60a4881ca80a1e01cb57c20600a1a41bea06607ab18c458c19c1ce61ec07607de81b89f000a4a029290a5b4292b0a5b89f01b763028a40a4bc28a50a4c028b30a4901afe0a2d41ea90a1dc1d240a2ec7ac8dc28ee3b40e80ed07dc000a49c29280a5b0292a0a5b49ec28a810282b0a28c292e0a290292f0a48c1afd2b90a0bc1be40a3bc1ca60a4c81bb007ad81cb333706fd41be71b60a4801be81ee0768d7e01b750a2f828bd0a298b988d48d95b89881d231f07e3873c21b07b70842410029240a49429690a49c296a2780828a00a4ac28a10a4b028af0a4b828bd0a1901ba55ee07a9c1b3523f07385b07dd41849dc1881a41c400a48c29240a5a029260a5a49dc1b711c28a40a09c287f0a4a828a00a4ac28ae0a3fc292d06be4282b0a2c01ea40a1c81d200779428b617723e
  | 32 => 0x107fe0cdc1dff077d01fe8071901c6f06ba41ee900297d0a5f829e20a78c1ae70828a10a69029792ac27f0a2941836075a8be800a5f0297d0a784bc08fc598adc3fb6d6010a1fc28f70a68828f81428a307b941a66078bc1be4075a01c28081b29075dc406ee000a5e8297b0a6fc297c0a5f429e02ee0a1f829a10a688297606dc028a207bec6fc1d67077ac1be807ea01ab81be07f8c1baa0a2946f01df03681eb567b5da93a041d790029780a5e429bd0a5ec29be075d01eb20a1f0297f0a68029740a4b828a007d9c1b2807f841831075d81ce406cd41ce60a2b81caf0029bc0a5e8bac1bf8078e41b6d3631bc0029760a5dc29bb0a5e429bc2ea0a1e8297d0a4841b6c0a1f81be706ed81c6f0c00a5d429760a6e829770a5e029bb2e9079edc2430a1e4297c0a4801b6b2028ae0a1f41bb506f9bb72a0e41071b400a5cc29740a6e029750a5d829b92e7141e7968b1c28770a3bc2979077cc297a0a3c028fe0a5bc293b077d0287a0a1ec1bfc07c881baf0a1881e7b06eb81cf2070cc88bb610ca4107ec8306dcfb6ea0a412a006eccbb81d3e070c81c6a06eb8aa41b2c06ee8292a72763b2ae2e44000a5c029710a6d429722e42332ab079d972aa3360a5d81bad0a1dc1b2b0a0fc1bb907ec01b7100296f0a5c029b40a5c429720a6d4b8c1c775870c28eb0a5d4282e0a5d828ec0a5dc28fa0a5ac1b65071e09c41f3e08ce4287607abc9c86d08c8aa81c680a1e0283e07ba86a41bf006bd8c981faf32733b06dfc1b7006ee0ca8ca400a5b829b30a5c029710a6d0293607906aad5a829760a5a81aa80a4e81aa900296d0a5b829b20a5bc29700a6ccb841e7350507b8028e90a5cc29740a3a81b630097641042873069f41bbb0a0ec607eb08bc1b6d1a60a2801b7b0a0dc1b27b96dc4b041d2e3361d50e41069f429361af0029690a5a829ae0a5ac296c0a6bcaf4296e079bd00a1b428e50a5bc29700a39829710a5cc4b028700a1c429740a5d4fd44b429770a1c828382c1e711bd1760a28002e9d14113707ea0e9428a106a8c1b6907ad01aa50a1f01b7706c8c930b0a2dcd1360a3ece06aac4b4dddf0a0cc00a59c29680a6b029690a5a829ad0a1a4e0c1e6d0a1ac28e30a5b428e40a3c829630a5c4286e079bbb6ea0e412752680a0d41e6e06ab81ba60a2c81fa62280a1fcb8c1af206d9c1b7707ef4287a06dd41f4283106c8428d9b81b7b101d230b307edc52b90029650a59829aa0a59c29680a5a429ab0a5f4c079ac1d770a1a41eb80a384296b0a5b028e20a5b428f00a584296f0a1b0d841e3b0a1b428f20a0d01fe433c5a9079b41fa50096537041af006d941b720a1e01b7406bfc297b14287407a0a3dc1ec422626627306de41fbd3232e10a0bc2841d2166c0db7518041fb40b0
  | 33 => 0x41bfc077fc28740a7d029e90a7dc1be30a2a41bfd06dec286d063841bb258283e08ac06dc89c1db00a2e1dd81da77ff0fa1a3079841f6e071e028c1eb207ef01c7a0a3a05e01ee03210029ec0a8c429ee0a7bc2a323600a88d110293a0a7cc29690a7d029f60834781b00a7e829ff2601f9182bc28651ba3693000a7ac2a310a79cbe8bb4da028640029ea0a7ac2a2f0a7b42a3033e0ab0a59829f10a59c29f20a7d01be01ae4760a7e08f81b6b1f722f0ad07c906e029a00e00029e90a8b829eb0a7b02a2f33d0a88029f00a7c428660a79429f32828622eb0c6b429f70a7f028ff23d06dabb10c82411e40029e70a8b029e90a7a829eb0a8b4cec19b70a7b19e0297006c8429ee0a7bc28640a7c41bbd0a0e32e9082414721aa0a7c8fd01aea078f254e90ac12393b83b30a71e1143a8297b0a88428b007bfde0a8b0fd08a81f6606cb81ef20ab1380aa0fed95805468c828195dba3a046cc00a7842a260a7902a270749829e80a7a4296c07ca0296e0a0a428f11a60a5d000a78029e10a89429e30a898cd01b6f06df4292b33d0a1fc29e70a7a0296b0a6f029ea0a3d81d32db9ec8b04bb8296c0a3bc1b6f22246b0a7b429722331a4cba7329041b210da7318046ac00a6f02a210a6fc2a220a0cc282b00ca874040329d1410a4a029e10a4dc29e20a79029700a29428ba075dc28fa07780283306fbc29e806fb41c3707498706fba90f20ac10a3bc85848400a6e029b90a7f429bb0a7f8cb19a76ea54e4106df029330a4d029bf0a0d029620a7841bad2a907cf8ae8bf0032e9cc16370a0bc1be7076f1af87c01c33070a03b656dd0e8106fa0ca09e01d210f2241d3b72082411210fc0720db73180656e90e81b73c82b04de028e70029b00a6c429f50a6c829b30a7d8c9120a2c81ddc0a2d01f230a4b029b6078c029b70a4b5da0293b06e9998428b723c0a2e10a01c3906ffcacdd2f50b106cec287f06fa9da81d2f071c01b2606fe81e3106bd802a600c1768681eb706faceb1886602c107fd428e706fa4a80c071bc1bf006fac32e9501c2f60e06fdc1ba806cf1cc6a02c1076ac1ce406f8c28e332537428196f2f30029ac0a6b429f10a6bc29f207fec0210c8c100876340428ae0a6c429b20a09c29350a6982ac197b06aecb8828b207cc65d6a0ec1edc8329041be50ed9720ec173d6712e42fa0660029a60a69c29eb0a09c1bef0a2a829ad0a5b01b340a2b8bb7a1cc4241e843209041da20a2e81cbb0029a30a69029a50a69829e92f700652160428a40690a6a0292d06de028a906e8cb9c287106ef01d362e606e90ba4ba01ba500dcb520470a59c3a46902eedb290a810708000a5fc29a00a79029a10a68829a30a7941c780662c28a30a6941dff0a69829a70a5ec28a60a29c29aa076e81c2806fb81fa906ca828a80a1b81bb906bd41be9281d6c0a2e0306e8001948501
  | 34 => 0x52d9280bb02bc9b81faa26306db81b770d5cc1bed2b82b9070c0b901f702e8b5d873a0400a89c2a6d37b0a8f81f6e06dd97981bae3f40a8c429bd77a67e27b0a1e0b841c3b2e25769f90ac1002a250a8982a6a0a89c2a280a8a42a6b3790a8a82a2b0a8b02a2d0a2882a2f0a4e02a311e9079ec2a330a8f09e41ceb221073d829ac07db029210a9842a6c002a240a8942a690a8982a270a9a829260eb0b0075071c020a4a029a00a8a82a2b0a6842a2c0a8b829ec07cac2a300a8c8292b0768c1baf0a4b428f30a28c1f700a5dc287d06fa5507284296407094287e002a230a8902a680a8942a260a89c2a693840a4943a81d01e3506cc829270a8a42a2a0a6b829ff077cc1c33077d429eb07ca8292a225070c41e290a3c81c3d070908070a870a3b81be70a3ac2072801b7606d901b38070b9af81b35073c0dd82a35076b4be49e400a8882a230a99c2a240a8942a260a9a15fc28710a4903a42b81cc1c6e078d029260a8a02a290a8a829ad0a7f819f30076533041b6907ca0292836607906eb0292a0a3c028a007db42974481c2207f365073b8da01dab2f7277002a200a8842a650a8882a230a8902a660a48839c2b01c41c6c2c1e320a490297c0a8982a270a5f42a280a7f02a2a0a7a01f270a2f02927075fc8882ec1bab0a4a428ef0a1fc1b6607db029730a1e418f4581be53fd442877077842960401c21070ccd901e263670a3ac28e8dbeca9a04bd729fa12c12740a1bc1da807c073ac00a9882a204c28770a8901def06dc01e232400a7f029fd0a98429fe0a7fc2a200a98818790a1cc1fb70a1ac2876078b81f6f0a88c29f8078c8182e071e41b6f0709c28750a5a15982a28077b82a3407eb8cac03b210c12af00ec87504ad7b1d8ca4100fe84504abc9f81b2c0fdb9580400a7d829f70a8ec29f80a7e429fa0a8f0da8ae47801f028f80bd067071881e280a7f01e760a7f429f206fb08c01d829be0a3f41e770c28ff0a3941c300a1d41c733b406da4296906fec286f06cdc2560060a01fb12a507ea01e2c070841db92b51a22b10739cab41e2306ca800a7d429f80a7e4da429ab0a3801c2006cd41beb2f206cdc00a7d029f50a8e429f60a7dc2a3a3685710740a3d82ec2801941c601028f80a7e829fb0a7f029f006fa819e506cf029e21ff0a2c028fb06dfc28fd0a38c1c2e0a1cc296707d82d769ce8106fd818e7101bf40a1b41beb3370a1a96b41dad33906fe81ca0062d41bb706f8499f69fa12c10029f10a7c82a360a7cc29f40a8dcd955b828f30b807d062070f428f5062e429f70a7e029f90a5f029ed0a7ec1be7067881b391fc0a3e01b7c0a3e828e00a1c0296407cf420a4901bf2067cc1d370a1ac28680758c1e3d07094286206f33642a067c800a7c029f10a8d429f20a7cc29f40a8d8d9021d946010d9651804014c840106fec2921
  | 35 => 0x41a71db9832904183b073b84065841b620718d4069cc28263e41a006a982f03e03069b41a71069d41a77069e41d68069ec1f2e06ded78fa1cc82414e3064002a7d0a9f82ae20a9fc2aa106dd42aa3069e41b6a59a8478c00a9f02a7d0ab842aa00728c2aa20a0dc706da400a9ec2a7c0ab802a7d0a9f82ae13ef06e0a790297f0a7dc2aa107bec2aa20a7e02aa30a3e02a260a9dc1c710a6b829320a68cd072ad9b01ce4072a81be5068d1fc029b107d984b81837071202a662bd6701282bb6a60e41670075ced76a528167116a530cac15ad1800a9dc2a780aaf02a79078e85882a7d17f0729429aa002a760a9dc2abb0a9e02a790a9e82abc3ea06918297a0a7c82a7c07bd82a7d0a7cc2a7e0a3cc2a720699c297e201ca66670a6c01a667ebeca98390429a8072f81ca406efc29ab07d801af69950e41063e56a4adbfb0c8241da8ec3b0400a9c42a720aad82a730a9d02ab73e506edc2a3c074c42a770a4c02a780a9b72e60ca41065a802ea59816765b9060ac1bb9062c0bf81cbe0fb96580429a1176705cc193a06cc41930b9fec8a041a6100da95207fb1cca410a8d9ec76a06d7659281b4d963a041a3eca96329041b63002a660a99c2aab0a9a02a690a9a82aac3ba00dcb42049fc1a310a3fc2a310a5f829e10a9ac2a6c0a7882a6d0a9841c3b0a6b8a0075437079d950e410a38802594c410a19c0150c801561068c41ff7dc9e76b041a3106ca437254e0106c982201a2e0a3dc1ffa064d01b2c06ce000a8f82a3f0a9842a620aa90ec82a640a2ec29e9070d01fe53a3061c0292906ca42871073ac28f3662068fc495ca72a0400a8f02a3d0aa842a3e0a8fc2a600aa88ec02a73149d82a620a2e429e7070c81fe30e93a1061b81b230a49c1b2706ca01b2906cd19801a3d069bf72ba1ec1b4dc63a058f29ca81002a380a8e42a7d0a8e82a3b0a8f0eb0b0a68452720a8f81c2e073801daa075f429ee0a48c1c2c0a7bc1b230828ef0a5ac28e80719c1df90eb074c400a8dc2a380a9f02a390a8e82a3b0a9f4eac1a270a8d04fc2a3d0a8f82a3f0a8cc1a280a7b41afe0a8881b2300a9656041afc06c8c1b2e063e019bd63a2aa7a91f706cb6d3698e81002a340a8d42a790a8d82a370a8e02a7a3a800c8733041fee0a8e42a3a0a8ec2a2f070a41b20064b418650c29660688fb71cca410688c1b6606be41afd06bf800a8c42a320a9d8019505c10a5e428b70a2c018741e6068901c3f5630e3ca95439041d28002a2e0a8bc2a730a8c02a310a8c82a743a20f507f181e600a4c82a340a8d42a360a6e42a2a0a8e01c240e107cd41eb80a7e81af00a59c4ec1f390a64218041c2e071f72e990e410a58c1b76070ec1c6c0a8eb29950e410b80e6b9dca6a04bb400a8a42a2a0a9b82a2b0a8b02a2d0a9bcdf4292b0f00b507a071d460a4b42a2f0a8c02a317e10a6d02a2506ffc29300bc079fc1da623832c06ed029320a3e01c630a2a08d01cef07a881f750a5f1a070a850a4f01b7606deccac1ff8
  | 36 => 0x10a3904863c21b04cbd1f01bfa002ae90acb82aec0abb42b2f43d0bc2470abc02af10a9d02ae50abcc1cbf075c41a62075c81cbd076987b82afe0aac47c429b4073c02b25501eac07bbdfc5ea0eb10f05e440a4e82b3206db0c91eadcbfa1d0824106cc81ea407de02ab76ecedba729051e42a6d002ae60ab9c2ae90aba82b2c0b90a08c1a3f07df44f41b6f06eb02aec0abc01bb10a1c5206bb87ac1ef67a80a6c418c1bba16206eec2064c81be00a5fdbcc297b6ea002ae50ab982b2a0acac1b61202aeb0abb01b640a6841eb70a5f81a33072a82977e8743190400ab8c2ae40aca02ae50ab982ae70aca50dc2d81fbe0abec36e70a79c2aea0abac2a6e0aafc2aed072e41d6b064b01a3c0a5c829eb075b02a700768029be0abe42aab06bc82af80a7cc1d617293691f90aacc7e82a2206a84bccdc87ac1ea63a60ededba42904fc45c84b84c479c1aa20a9f42a78065dcae1ea800ab842ae20ac982ae30ac9c1f6b06ab01ba20a5ec2aad06e8c1842ae707d842ae80a4f82abd0a4fcfc0b8c5c45f01c27061f02aac44187d654b83b041d2f06e8c29bb55414d1020a7cc2977073b82970073c01ba7002abf0ac902ae20ac941882af41e40ab982ae70a9a8a0a6a81ce60abeddf81ee57e7410c81bb906e941bbbeca6429041ba8002abd0ab843081eef1e24b9002abd0ac842b220a5d018fd0ab8c19b106ed400aaec2b200aaf82abf0ac841e200a9c41e36075fc29a64bd0ab882a380ab8c2a6606ebdf8c1aabe875439042af600ba942041baefdc8329048a82970066842aeda54c83b050a803fb214106df189fb298ca41002ab40abe42ab60aadc2ab80abe83a1d92010e8765804cd82a780a484292f0aab81fe80a4c0f845b4ad12d41bf80a9f42a680a5f7b6e0ca4107fb81bfb12a06e941eb7074c429e45f406eb01ba6954b83b0436d906015f306ea41aa706eac1aa606aa418ba07ef83f2d8f20ac1002aad0aab82af20aabc2ab00aac42af306e9428200aacc2aa94af06de8abdac4286806ab8cc4297806abc1ba806e8400aab02aad0abc42aae0aabc2ab00a3ec2a777f006a802ab20aacc2974073ec4781ba406de41b7106aa1ac0286706ab41b75202a72072cc372d5201282b4fb41e21b5ca72a041b70070002aa90aaa82aee0aaac2aac07a0a3e01d69101b7406fbc29ad0aabc29680aac029bc681b750a6c4186506dc018ea077801cf80a5c46b81cb006a942a3f071b4488337f0a9bd52e5ce811c6002aa70aaa82aed0aaf0a06e8c2a323fa069f5d881a79002aa60aa9c1d6f54b963a041b7007fe001d8c4c1069e836d5060106dbc1a7b00db6540418e30a9a03f800aa842aa20ab982aa30aa902aa50ab9cfd4d903fb6d2013bb126069ac1a6c0a9b01b620a4fc2aa70aaa028fd0a8ac2a7c071d9c0748448029226d7a9a9c1cb032f06384a181a701a8
  | 37 => 0x1123070102b370ace02abb0acb02b3a074981db8081db9077b41ea20ab9829fb0adb01d370abe02ae7060e0da81fe73f30ade41eb01e00adeddd81a41bb34a30acfc1b7a4e20a6841eec7ef7340aad9fc81a81fe0002b2f0acc02b740acc82b330add528c48829b60a2882b360acdc2b2b074941db70a6dc1db8065841dec0abdc1f3407bfc2067858b419ac43e0633f22e507bc81c63065f019f006de53848ac19e7002b2e0acbc2b730add02b770a7801fe50a6d429be07ddc29b6065ec00acb42b2e0adc82b300acc42b734a112006d0620aaa42b330acd02b290748c29e90a8c066600709c29ea7340a6f42a2873a069a5cc429e206fb020a688543c3f007184b8018419a7066a800acb02b710acbc2b720ff079f83dd10a7dc2b330acd01d33060d02b6806ef820addc2b3b47f7eb06fc81bc00acbc2b710ca8748041b7e066901bf00acf11f400acb43f189cae819a3002b280aca42b6d0acac2b2c0adb91f01a01c7e0a8acc0a6bc2aa40acbc29a50ac901cfe075dcb00653170419392428ae201bed06cd829b90a889cd99c41ceb73710fa84c50d82b663bdca9e76b041a79d90ca4106edc1a2007db83002b240ac942b690aca02b6a4782ba07b9c29ab0a1dc2aa00aca829e30acac2b2032c3b306448ed90a829e0067a41aaa0a6e41ae0069c81be3067ffb2190a41ed86429059b859121a866d7618e81002b200ac842b650ac8c2b664740f30adac197d0ac982afc073d8e99412a07b8c1c34067841a3c067f01b6a1fc002aff0ad902b654730f27c2b260abed207bc4f8829b142e5fd002afe0ad8c2b210ad903c41e700a7a42b250ac982aa90aca01f2406098ee82b3a06de81ef00a6c170ada42b2d4717bd0a5bc1be47e0061681b7e002afd0abf82b620ac802b630f06c32a1ce01071c829ff00653130429a20ac882b23075a840acc42af51830a7982b3707c84182307cac1eeda6c873a0429ac06f802b6546d002af90abe82b3e0abf02afd0acfd1b43b17dc2b380a6802b200a5d81cef0a6ac2618c601064a81eeaec8632904287e07d80ab41bbd07c9c48418ceb400abd82af70acec2af80abe42afa0acf11a83a41e3b0789028fd071b01937582afc0abf42af2073b001cc85010759109019273b817b2ab07ae080a4a02b2c63f07494e919841d23ed863290761fb0ac13a5ed8742907fb0842410a6901b20067b429ac070941aba0678c382d7619281864c73b0400abb82aef0accc2af10acd11883841d790abd02af507390ccc1ee006ff829a007088196bedc74290400abb02aed0acc42aef0abc02b324600bf77f28c101efe0abc82af30abd029690aba01ce2075d13a01e313fb07dc01d75076a42e8ebc2ab40bb07abca881c201f4873dc2b041a27073acde8297b06cd4cfd8d4297d1e7
  | 38 => 0x13c1aee067a59ac1c2a0a3d11f1a812a07cc1dee1c6079981dbc0a3f01ef2341f673fc6b9081f029f706edc2b6607d060f819f8268110d800adb02b6d0aec44fc1ff707fe429470aae82a700adcc2ae90c2a74067dc1f01bb6065a99525cac10a78d1f02aed002b6a0adac2baf13d0a9b82b710a9c81973062d8193007f981f3a0ad8f2a550a41002b680aeb42b6b0adb02bae13b7f87ef0adc02b64077c028fc078942b30002b670ada02bac0ada82b6b0aeb52ec4e887ad1f10aec92b82821d3b0ac10aad02b6c0a8942b6d0adb829e30ad881d3c077b88070c41ae70788c19780678d99029bd0a5e41c230a3b41e860acb81d7506b983e4196606bac3e81dbfb1d0a41067f01a61067f82ab10a6f81a77070ac1e2e074a4ee698f086c1ca9642904ca41be3b5da63a041afe002b610ad882ba6134078e82a650ada02a69076c0196a076b000ad802b610ae942b620ad8c2b640ae992d04cc2aa90a3d01fec0a0882bab6774a70790aab82a640ad9c2abd0ada02b3c074d81de80acb0e942a68077f5e981ebf0aca02078b828ef071ccfbd19c1bc00acfc2b600ae902b620ad8c2ba54b313207ac42af507ae81dff202a6307efc2b660aba81d350779c2b6e0abd81ae0078a02a670f10a8fc1bfc07dbc66720a0f42aee07afc50ac9d9d01e3807cb01f203819f4063f018e307cbc1bad063f41ba9763061b829a2e84310906a7210e8107cf81920319820a0418ee1a9002b3b0ae802b3e0ae852bc2ae6074c52b88f0182506ef82af407f9c1fe80acd01fb7002b3a0acec2b7f0acf02b3d0acf82ba04ae12d101eac0abc01eb40a8f82b610ab941d30077882b690abc4642a7f90a1dc2076e92b48edfdc1afa06e076941afd076a41fe906cd800ace42b7f12c078c82b290ad8dfec29aa002b380adf42b3b0acf02b7e4ac12b079f42aee07ac81eb30a3077e02b62074b81de00abbc1ab9141bf5099ac37f76f20a6a41e31073f1fe9efc1cfd0a5ac00acdc2b380adf02b3a0aced2ac4a81d3e0abb42a3b0acf81d2d076fc1da60abb82a3f076881f24002b360acdc2b7b0ace42b7c4aa1290a8e82b3d0ab841d2c0a8f92a48ddfc5fcc1af606a076841d3b07695ef41bf106bc81bb6002b350ade82b370ace02b7b4a912807ad42b240ab802b3f074ad9a9fdc29a64a82367f07f20a8841a41d6f074e800acd02b350ade42b370ade92a028e807f0a79c29ab2220a8e01fb40acec2b3c0acc01d2a0aba82b70077c42a3c07fac2afc07ad01eb9669639421a043078b3b2a60a4153a060ec18ef328063c018e4002b310acc82b760acd02b350addd294491f882b7a0a8d41fb10ace02abc0749c1c5ddc2a394a423207694183906df41af106ed0183a062d41b7b6bd735079e4186a002b300add42b330acd02b764a4
  | 39 => 0x41fbb070e440a9941caf0a9a8189f881bb6036ffb26811b506ec8006a982a6f0a9adda000aec42bf60aecc2bb40aed42bf75251a46af0f11205b12429290aeb42bbb0769c1e39076e02a6d00fed86042a21079b42b6777b06eec2b78424371b5da64a050902b69111c8607dc81b36075d81dbe075dce941c3e0aa8c1bfc070ec7dc1c6c06fe41a130a7881d7407deddcc1de906eb5da43a07693a0ac10ae95da01e76073ec1ba9760002bac0afc42baf0aec02bf217f0a7ed3a10c028300ec5ac0adc85c96bc2bb30aea01e342f126b12b077ec8f12b82b630acd802e99401076c8186d070dc1c2e07cac1a64061a81ef207d9d4f42828002baa0afbc2bac0aeb42bae0afc13f85f51b53942bf50ea6710a1801a6c0aec42bb20ae981da0078c81f6d17006c8c2a663fe0799c9b5dca4a042b7106bdc19aa075c01db807adc021d0dc1066a329d0ca4176bb5da74a07b69cca410c7c81ef31ed0a9e59690c681069d9ce41c6a07ed01c7b737073c81cf31800ae8c2ba40ae9c19ae06bbc2ba9737765073c400ae882ba30af9c2ba50ae982be84f61750abc018320aea02baa0adf81d78078a81c61078fc1c3f0ada9b075a41b220a6d41b27241d30061981b3e073c01cf1101d6a06adc1aef27e0759e9cf086c1eda7429046b8017273e00fec81041c39fe82109041fe9070d769fa0ac1070a2db69d281002b7a0aefc2b7d0adf82be04ee16d730074fc2ba10ae882b76075c01e22070981e371e70a7cc19a7002b790aef82b7c0adf42bbf4ed16c6aa6ad06d881b320f706dbc3a15e42ba00ae842b7507885aac3e1e98af41e360acfc843c07cf01d600a4b41c6506f981ee7061cc2a2e0a6b01b350a7c819a6002b780ade42bbd0aef93b02be1075bc1ba70b80dca7480428ef070f470abcc2b7d0abd050a8cc1df157706fb01ea20aecc1beb075f8aec1c29074ec60a8a42a270a8d01c26071c41c36b9d875a05e8f29c842414380acecfe43d152e9ca810f2002b730add02bb80addc2bb94e70c2cc2aef0ade42b6f5735760a8bcadd28803b61cc14351f807cd45070bc1b3b06da01c3177f0a4b400adc42b720aed82b750aedd39418830b10a3902aed0addc2b780adb450a8b448c283c0aee81a64077801d3842006e801c3d070b82a23064f41c3006afc1b3a081d35075e04ac1e3a068d8c8908d28041f7002b700adc42bb50adcc2b740aed9390283b06a8419c28e30addc1d66076fc28f727106db019a2078e5e941a35060ac2ba24e3002b6f0adc02bb40adc82b730aed538c1af607b8ddcc1802b760addc2afa0adac1d3706ee5df0312106fc81b65071a4283a069881bbc076f8ff91d6d761d2811f447d6207a3075d41829074c938400adb42b6e0aec82b700aecd3845802abb0aee12d029880ad0a9c42b740a7a82b6906b99ecc2a75
  | 40 => 0x41fee061b019e00679019b026b00dc82507f72086410659c186b063f81af4a94c21b0400afe82bfb0b0fc2bfc0aff55b81da50a39470abf8287a0b0841df0073f428a80054312042b2107dac2baf06d99de02b6438fbcd07ee81c67065801fe906ec819bb066ac1e7b066dc2c3a064dc2bbf5c9fc00afe02bf90b0f42bfb0aff02c3e56c1eb5c2a04e02afc0aff82ab70affc2bf40b0881dee07a801ef12829a75f80aad02b200a0cdde41e674b40a9a529ddddcac28e35732029cc53327e1c1e340b82a22b77ae0a299ef01be107da82bae582b6307ee41e28109955064d9f9419f5066d819abca94109041ff800943100400afd42bf60b0e95a47a01b6e9654329041d6a0a2fdea828a2073dc2af80afec1b607e206ef41f395710abf01fee065ac1d3e078f41f747e0438068fd0d85f36a7a1ec1002bf20afcc2c370afd02bf50afd82c385661e50acec287e079cc28b44f9077fc2af60afe42b6f0afe82bee077a01e7a0aef82bab4370abe81eaf0aea41f710aea01ee00749400afc42bf20b0d82bf40afd42c371e40a9811d42bb71310abd428710afe02bed079e42af92a1520771067e81c3d5f4064d82ba71c2ba8081aa60a2841c7d23e0b6067f81ff20b5002bf00afc42c350afc82bf35640a2ec4c01efe7a606a0abd02bf70a1f82bbd0ade82af80ae981e70202a71061d8192c29ee419624a60658c1db924192e2cc002bef0afc02c340afc82c355631e20a8c81bab075f44bc4f97bc1ee80af27a0abcc286f0afd82bf9077941b680aaadab82af7078f9dc02a6006cf5c8c1e2b064addbc28ba06cf3fa10c641dc9e87b04287b0aeeb2a6086410ae8819313e2241e202720aec91c036d90e0165ba73a041e6a00db652042a6a061bed9320ac10fed65804192447d0d64218041978076bf5bb252810668c1923002c29538520b5dc94a042bea4fe064849b419a1078b019750648000af882be30b09c2be60b0a14d86d471220720a4e81ac29350afa02bbe079a9b802870069d02a395e2071c93c41e7f76d4d2949a02baa06fb41fa542806a901da9077c41b62071fd0c819e207b06d9c29f50c2b2e0a8ec1eab076985dc2807fc1c6232806dfad7658e81006cc1a77c843109043bc1b7bd74ec2b06d75d0e81002bbc0aef42c210aef82bbf0af802c225301af07c842b72076e81f3707a801de30fc06c0650a4d02ae00ace42bb80af981db2079912b00372a501075fc2a770afdc2a2c079e02b720ae8c1f780dc9658041881824289809a82ba043e3bc06de8293d181b3606de0187c071981a6f0f9061e46f01f2122706289de419e574a820a0436e546012270a8dc1e360c2baa0a9c42aa4629067941c7e07fa29b210e81002bb60aedc2bfb0aee8282106cf42bbc0aec02a6b0a0cc286d07dc81f36002bb50afe82bb80acfc2865076cc2a710ae88183b0afd820a9f42aa0
  | 41 => 0x10689851800b1882c630b29c2c650b1982ca85b62350ad9828e20b1a42abf0afb41e380ada829e95653632af070890e02c2a072b81be9066d01eeb0ba7218042ae207c84029d08410afa9506ef01af507aac19280aa8ee7290e811240db93180400b0f42c3e0b2882c3f0b1802c610b28c8c02bb00b0bc5f42aac0a5a42b250ad8429b00aee42c640aee82c650afa02c6707b941fa20afcc2b280ad94aa1688cf969c02e9d8010afcc286206ff01ce006e88dcc282e072e0029d504106edc196806fe41ca80acbc2bf506bc1017a072941c427e72a80648c28caa82aba0abd02b276ac0b10a5a81ebb06ff400b0f02c3d22d0afd4a9996dd0e810aae02af207ae428651ac0720a5a01cb9002c380b0e42c7d0b0e82c3b0b0f02c7e5ac0778cb1a70acf028b80b0fc2c62078b994ea06c10abb01ca30acfc1c6a00da652041bbd07f94197d00dc656050ac371506010c1c35071f81861070a81d2eb54c82b041ca05732b30a09442b90a0e54a418b40abec00b0c82c770b0d42c785a622554ca72a0419650b0e02c390b0ec2ae106fa829e806eac1ea027c0ae915c4ac41cb50a0f54ee5ca812b60a0da58e9cac1525062c10e000b0b82c2f0b1cc2c310b1d16888841c700a3942b320a2b82c350b0e01e24072c41c7a0acd81f7b0a9fc1c61071e02abe06fb803b729c17ad575065d81ba9064e8196106fac2b819b10b0981c2eedca429042062bc2c6d0a2e42bf20a2a13bd1990f81ce90e5065901965064d41f74422002c2b0b0b02c700b0b82c2f57f1fe07ae81ebc07ab01dae0aaf98ac1c3e0acbc28ab0b0c82c3307acd5981daf06afd5cc1c770accc2c6507a942be236106ed81beb0a4ec1ee9362072b819af094856f41eea07bac193a7e54a8002c2d1fd63b721a0428a60a9e0ffc2b42be4db7e82b0436dd0e01002c260b09c2c6b0b0a42c2a0b1b15e87e4f0b60651660aca82c2d0b0881dfc07ab81eff07eac28617a7079d41b7f0acb9389ce428f1342820068bde9819b70e6066a819e41428bd0c1f6b0aef090aef5f801fa60aefc292673b07a9c19ec067a158419b84aa2b607db42bb074a821a0400b0902c250b1a42c270b1a95e07dd89c1ab606adc5918902b280b0ac2c20077e94cc1b7d0750acb14fc1ffe070bc28e6db65429041abf071b42bfc2ff063d0bf81aae4ec0ba002c220b08c2c670b0942c265761f50b18c28ad0a2bc2bb10b2142b260b0a41df80afa029ab0aee02b2a0a0f53941ab4068ac28b90b906ab41aa3067fc1e6b081ff20ba071b0bf829bd0c1d6d002c210b1982c240b0942c67575061bc2c280b0a42bfd077dc3077a41ca4071acbf429bcb97dc2b042823002bff0b0882c65573061b81b710afec1df52fb06cd000aff82bff0b18c2c210b0895c87c41a7a0ac882c25077d01ea6078942b26079b42bb50b0a41ea70689ddf41f7607efc2c92570
  | 42 => 0x1073d8fd01cf8063801be0002ca80b2a42ced0b2a82cab0b2b02cee5fc0a6d0606ef81c2f0b1fc2c240b2b82caf0b2c02c330b2902cb2079f82c3e0b39019290aac41e700ad902af947e0a2b819b04e2631074acc0a1e97ed5ac29e50a9941cf507ff01f280d95438041cf60b1b4380036595010bc3ec073d81bbd3fb062f64f6d8a813f0b62c81b0400b28c2ca40b3a02ca50b2982ca70b3a57dc1f630a6bc1c2a0b1e82ba70affc2ca90a48c2b620b2a82cab0b0b82c7f0b2b41e79063c01fe80b0e41e6b0acfc2bab072ac2af4073c41e77479074987063994bd7b41d2d0adac1ef25a907ec42830074c82832074f81b6506fc41cf0075808e01e70643a81b04afc29bd081ff65f5064f418f87ae070079b41c31070c81cf2070cc00b2842ca40b2942ce75f56a10a7b84acf9c2c2c079dcf9569c1e745eb072a024620f3071a4c9d7855dc1c800b2802ca25f4070bc36d50e010a0b01cef1fe070c02c65b3d962a057a400b1f42ce20b2802ca10b38d7c41c24062842ca40b2942c280b1e42ca7079cc1e65072c02aee072941d2000dca600578419c1c7d06806c0dc54380400b1e82c7b0b2fc2c7d0b1f82ce05ee26d1ba075244a82b7e0afd82ca00b2842ca20abdc2c250b2901e7007c881e6d07bbb72bb62c15e337a5be53c5b42ff67943a23f0acd42ba10a8802c3067c12807be8be53a07070e42c320b2d4283c4e90621429250a6d1d0ea06c1070d819a507b8c2b6c06d07b9c1bf8074d41bfd074cc3070d01e7b0bc065835d3a0ac10fb002c78501cf6070e01f3f0a4941c72002c750b1d82cba0b2ec329d0e01081bee0afc028f40b1edea01c2d073801c3007388d060a81ee3074c41ca3002c730b1d02cb82667b80addc2c7a06ca02b7b070cc00b1c82c730b2dc2c750b2e09942ae1244886c81b42b760a7942bee0b1e028f20b1e42bfd5680b0e08e16f0dcd6dd7c42b2e0ade81cbe070c996e5d281067d41ef11f006fb47bc1beb7b85b1074a429c036d910106ae419b50db421805fc02071ac1d2e56207ce01bbd071a01b34002c6e0b1bc2cb30b1c02c710adc82c750add81ffd7d0ee5ca810acf0372d0e01071b6d329ca81002c6a0b1ac2caf0b1b42cb023d0aae4015084011a90644aa0f90a6f02be50b1bc2c700ab982bf4071f02b2542a0b0bd3b48bc29f05ae36a5b30a5fd20cd77c06cf42b26061c02af90ad902b221c3c43d81cec76431090490a6941f9d07ba1ebc2841c2a2b50a5dc2c1ae400b19c2c680b2b02c6a0b2b56ec8e819ab0adac28e70b1b82c6f0afc81e3d0adbcac95a8da01c27182c2f072cc1ef0066b01f2707d081eb206f8deb82bf107b9c00b1982c670b2ac2c690b2b16e88e42aa90a3c96b819af0ada82c6d0afc41e3c07ba01c240adb96acd9c1ea86c1c26065cc1be20db9438041afab94c82b050c6a02c1
  | 43 => 0x10b3b02c620b3b42b6200ca86704c9c9cc19b0272c875439042bf60afd42bf70afe400b3882d270b3902ce50b3982d286362b50b1e0283d0b39c19730b3a42c3f0b3a82b3f0b3ac2cec07ae01f6a0b1e42b334ea0b3b52982cfe0b3c01f7f0a1fc2c220b2a94d82d290b2b02baa0b4ac2ba40ae9428620aeb42c7c3a73a6202cad654a73b0418b6072c89c0c93b2e9ce41062d81a31068fdbbc029d04810afcc36e906010afd146908281ba4c32b049a800b2ec2cbc0b4802cbd0b2f82d2162f2ae0b29c2ce00b4901f7b073f42a2e0b3882ce30b1982ce5070d02baf07d902bbe075ac2ce90a0a41ea336e06484bf818a9070a32eba1ec1074a41c286e9070981ef9070942bee2ed51a430a050b01df42f695dba4a0400b2dc2cb80b3f02cb90b2e82cbb0b3f58ac7dde0b2f429370b2f82cbf0b2cc1ead0adccc0769001508501c765419041e60070f02cac382079f418b90a9c01d38074841ce827b0a09c2cf10748c1d7b0a484296c07c90282b075f41cf907af01d670a2acd074895e01d64073ec00b2d02cb50b3e42cb60b2dc2cb80b3e98a02861075d41c3b202cab2fa0b2e829340adcc2cbb0b2f02cb00adc01e7c0a0a01be2074dc1d200c1d22266079ec99c5a01f2306e9c1d630738d58c1d21196e8206dd82b297662690a8fd78c9a0bc428aa5ff33a06ecc59c9ac1c635c1d242c00b2cc2cb50b2d82cb70b3e589c1ff80a0b81eba07f842860070846a81ea007aa41ea7079dc1d725b95fd072e98992065b819297bf071ec1e7e071881c630748c1c64002cb20b2cc2cf70b2d02cb50b2d82cf86266b2075cc2ca906fa01c390c2c2e0b2e02cb90b0bc2cba0b0f42cae07aa02b6e57506f801f3be875429041e795375e0075b01d342bb7630c28a3073a02c670b3b41cfe066e529c1d20624073e81be83fc063a000b2c02cb30b2d18913a81de407a982b7b06fc82b25002caf0b2c82cb30b3d588c1d6c0b2ac1ea5082b2476106fc56f81de3572002cae0b3cc2cb10b3d01ff30ade47e42cb50b2d82c39066d95a82cea621065b41d60075d07c400b2b42cae0b3c82caf0b2c02cb10b3cd8847f1ab41d6e0c1c340b290292d0b2d02cb50b2a41ea30ada41bbb0fe079d49cd4070e41d30073e40150c5810a5881b7f06efc2963075c81cfa1b2074f81efb075d01d674a2075a42c621a96af56f5bb002cab0b2b02cf00b2b42cae0b2bc2cf15ff1fa6ab0a0e01d6c070c830a4ac2cb20b2cc2ca707a842b670fc079cd5b97d9798cc49c41c370adfc1cf70a1b82a41cf9075d81efa074e81b6d073e13fc9801e6f46c2e80fd3f1070e8e073ef2a588641002ca90b2a82cee0b2b02cad0b3bc2af852d06efc1c3026f1f71f80b1bc7a429290b2c02cb10b2941e710ad9429bf5b8074b01cf56ac0a7981d6f073dc2c3f22807ffc1ef82c1eb01360a1fc2873
  | 44 => 0x10b391fb0406e065b7a1d042410b3d040b3dc50b39c4ac4a81975422002d250b4982d6a0b49c2d280b4a42d6b6792f87ed181bca0a9e02d2c0b4b42d210b4bc1fad7270a1dc286a0b2ec2d610b4cc2d6e0af9d3a428293680b4d02d6d0b1915e42cbf0b5c02cfd06eb02ce246b53a740a04d844072ac1973071c429a10b2a82cf2066f02872202cf5069bc8d14e904281ba4c21b0400b4842d660b4902d6767506b182d280b4a42cfd07bdc1ee94f7076902ce20aec41a800b4802d210b5942d220b48c2d666742f30aeb01a90142c7c0b49c2c7d0b4a02d2a0b2b5eb02d2e077882d694e40adcc2cb20b0fc29ae7fe5740b5a02cb3066e01ba74e506eac3075a81afe0768c2b7800a8726042ca142d002d220aae42ca422eda7ec2b0400b3f02cfd0b5842cfe0b3fc2d200b5899c0bbc3066302a6f0b4882d230b4902ca70b3e02d2607e90036e98817a70b4a42d26076f42d274bf0b4dc2ca807ee030b0e82ce30a6a55bc1bad7f906de02cad07b812f02cae0ade86d93806dd3841c3706ee81d656ad22b06ecc00b3e82d3f0b3f02cfd0b580bb429f1064282d210b4882d240b4a02d250b5841dbc102d260b4d82c390829a80c1bac07afc2cea075e42d320aecd1075e90002cf90b3e82d3e0b3ec2cfc0b3f42d3f66d2ec0a7901b6d0aeb018c90ae802cff0b4802d2107bbc1f687a5076ec1d3806fd02d254bd0b4d42d3306cac1d28071c870aead5b41beb0afd01bed0aea4183acba6429042ba21f70da64380403721981152ecfedea07b82bab0b4dd8fb6ffb1a81ec654290400b3cc2cf40b4e02cf60b3dc2d392e60b2987a82ba50b3e42cfa0b3ec2ca00ade42c230ae842c6306db42ba8002cf20b3cc2d370b3d02cf62e50b4c41cbd4700ad9c2b790b3e02cf9071ac2bae0a6801b3f070b828e20ade92e01bf114aa02ba706db0b8000b3c42cf20b4d82cf30b3d02cf50b4dd994b91b182a640b1b42cf80b3e42c7c0b3b41f79402cbd07685df42cfc4b50b3f42c7e07eb82b6606ff8297f0b2e55942d3a0ae8c2d3806b0aeb81d6006c076c190dc82c10b1802aab7a20b28c2aad075812d72e988641fec7209052d0a964f698a81462002cec0b3b42d310b3b82cef0b3c02d326602bf582a3f0b3c82cf30b3d02c770b3a02cf607dd0b0aea01be606fe1de02cf74b00ade42cf80b1e42cfa07ea41dad0ae982cb45600aa9c2ba4201db92ba0b4ccb8440adf82b7c077982ba307390fc42bfc06ee01e7c0b1fc9a52c4a892c850da6318041de7cba63290400b3a42cea0b4b82ceb0b3b02ced0b4bcaf02b757e706d981bb10b3bc2cf00b3c42c760ae941be30b1ec1daa0b1f02aa44ae076d86952bc369906010da6518041b690afe81b6832a077865529cec1002ce50b3982d2a0b39c2ce80b4acae02d2e2bb142cb00adc5f8c1b6a0b1842ceb
  | 45 => 0x42d6d07ce42bb46ad002d620b69c2d640b5942d660b6a1ad8cd4b0ef0a7c82cb05a40a8e41bbe0b5a42d6a0aefc1f3807fa82c34061e428a83280738fb6a086410b5f42c300a3b81d7453707c941e2706b0a4b42da8076941e295e56246ac0769ecf698a810a9801ca5077d01db2066e92ac00b4fc2da40b5842d620b58c2da56b3332202c2106eec2d660b59c2d3b07f9c2bee0a9d82c31061d828a50a2e42cf90b0b81f270b0ac2af30b3bd2c02c12958892d02d250b68040929978c1ca50b3a400b4f82da30b5802d610b5882da46b23311c19ef0b3ec01d0c9810b5902d650b59c1f3307f942c2f0a28c2bae4b30abe94cc1f714b40b4ac50b4b92a02cfe066dc2d20002d3c0b4f42da10b4f82d3f0b5802da232f142bab0b5882d630b5902d3807f9029e60b0b818730a2882bf80abe41f240054302041cb7743810b042ce44a55be0b3dd2c52c2e8b206c1002d380b5f42d3a0b4ec2d7e6ac32b0a206874c1c2d3f0b5802d340b58819e90b5995801dfa075dc2da10b0ec1e723f10b4a42cf70b58c2ba9072c490b49c5c82d2037b065f82d250a7982c2007f0b3b82c23767141d37ba8c82b04dfc1dbad6eca4a042be617107f077c4dcc36590e0147b002d340b5e42d370b5e9aa02d7d0b4f41f2a0afdd4a8e841ca1654821b041a7e072841b30071fc2c67071f800b4c82d770b4d02d350b4d82d786a632507c0625c6082d390b4e82d2e0b4f01f2807ee81df40b5ec2bf40b4f42d6007fbc1e6d0b3e82c7106fac2d210a78019200a2902ce80b1f42cec3f707a0b1986bc1ca5071fc2cf3528002d310b5d82d330b4d02d350b5dda94c901ec1856142d380b4e42d2d0b4ec1fb9077cc2d7a0afcd4e42d3c0a1fc2d3f07fb82cf90aff42c7006fa82bf90aec02d20065dc18f50a6fc1e028a30a1d82bfc7600b1f01ab60b3ac2cf23f6072902c6536436f47710db8dc000b4c02d310b5d42d320b4cc2d340b5d9a90c8c261d06010b4d02bf10b4d82d370b4e41f2507edc2d3a0b4f41fec0b3dc2c6e06fa01c41b280b3f81c82c63362065d418f30a6f41e6a4750a2842ce536c0b1e82ce93f436d077063f4287d37c0afeee8f20ac10aeb4db400b4b42d720b4bc2d300b4c42d733200b1d81dd20b4d02d350b4a42d3707ed42cf90b5d82bef0ae802d380b4ec1fea072982bee0b3d42c6c3700b5b82cbc47e0b2f42cff1351c2d2700431030418e20b3e82cfd0c2ce206eb41bbe102d250b3a72e950a41002d2a0b5bc2d2d0b4b82d7067e2fd0743c2d310b4c82d3407c801fb20b5cc2bec0b4e02ce10b1a42ce40b39d4e9d068153a421a041a730b3a4dd400b49c2d280b5b02d290b4a82d2b0b5b59ecbe9fbc8073c81c4c0c2a7a0b4b82d2f0b4c41efd07ebdca42cbd0b58decc2d350b5c02be936a0b2f82d6f066b02c660b3842ce00b3fc1bae
  | 46 => 0x42db407d80cf82ab507fe0bdedb21d2810f92e91ad073c41ca60064325042c6a6b60f3077b42c650accc59c3c99b13ac2c3ed9e875a042c600ef0a5ec1df1002d740b5d42db90b5d82d770b5e02dba6e83677511fe2e22e30c2d7b0b3c42d7c07da829fe0b08c2c300a8fc2dbd077a41ba60769c1caa07f8c1e3a0b6c01de865c874a041f7a0b6e81de9078941f37077a82c250acc01de2078881caa076e41daa066a98d828e24be5f70ace8293d002d720b5cc2db70b5d02d750b5d82db86e63656c206fb8b1890b5e02c310b5e42d7a0b5b81f6807fe829fc075f028b80b19018a9078e02dae6356bd0a8a42aaf0b0b81f3a0b18428ff0a4d419ba06ae41e3d07f841f79070d01f365e60a4f94cc2a724d8072dd9077912f400b5c42d720b6d82d730b5d02db76e536468e0b1d42d770a7c42d780afb82cfc07d9c29fb0b0801d7b0b18c18a80b0b42c790abe01f643374726bb075e02c600a3f81da4285205fc1aba076f42920198d1af0bc9ab0fdc1ab8076ddaf8cb41ff23f107f801e200a3fc18b8073ac1cb91a507480ccd80a4f52f0c9ad0b206c13ad00b6426052d42d8842010f1073fc00b5b42d6e0b6c82d6f0b5c02db36e136058a0aef040c1be9182c710b5cc29ed0b5d02d750b3e029f70aff01d770b0fc18a4067f9add1b81d743330b6a42c290b1d42c3c0aca82d335f10a3f01db90ca6538042aa906acc1fec2eb062cc3b8af81ce6071edab04f59882c340b0dc2972077c01dbb0e64c39d2dd2c83a53843a000b5ac2d6c0b6c02d6d0b5b82d6f0b6c4cf94207d42bba081be7102d710a7ac2d720b5cc2d6707fcc29f50afe828b10b0f418a2078c42da70b09c1f330b0e82b280a3842a220b6c81db706ac97bc1fba07dc81f2f36d0a4dc2c335e80b0d81def0a2e81dba0acc920a4d52d800b5a82d6b0b6bc2d6c0b5b42d6e0b6c1af8cf531cc0b1b82d710b5c82d6607d801ff267d0a2c02c3c062842b3c0b0bc2c7267707cc82c39075f42d750a3a82c366b20ef06acd6b0cc05e028630a4ac293a082d305ee0b6ac2cf4002dae0b5ac2d6c0b5b5af4cf126b46a4082cb207cfc1ff167c0b0ec1fea6760a3d82d2266e0a7d0f066ed0112d000b5a02d690b6b42d6a0b5ac2d6c0b6b9af0ced1142bfb102c6c0b5bc2cf307cf81ff07fd67b0a2b82c3a061fc3d429f80b4dca0b1c19d54f828f5075eccb82b3a0b4c02a700a3a02d730a1841b250ed5ec0a4a41b265aa6b36a30a4e01afa17666db6da95a0429f2066e419b8a92c81b0419e04b1002d650b6a82d686b933838206f842d6c0b5b41f3b075bc187c0f20b684cac29fc22522f0709c45b9526002d640b59c2daa6b83373729d08641072a42cee
  | 47 => 0x1002da60b69c2deb0b6a02daa0b7b1be8de41bc9082dac0b6b42d310b6882a300b0d42d3c0b1882bfb060e02b61073842d20073982b310b1d429330a9c42c3807fd42db20a5f029760a5e018f0076d5ad1ad429ab3b0635063c9bc50b01c6515ab01ca5239072e01e63074d4cec1df63e30fd33d129002da50b6982dea0b69c2da80b6a42deb6f937806e202b770b4842dab0b6b02d220b6b42d300b6842a2f0b0d01cb30b4ec2c610b4c82cf5063842c3b060dc2b60073803fc3ee1da0107dac2c380ad842ded077e436675e76b35f8142deb0ad8c1ca500feb870428f73d5913e02f02dc1cb20b5002da20b68c2de70b6902da50b6982de86f637506b0a5942cfe0b6a42daa0b4b42d7e0b0c41da66a8076b02d2f0b3c83cc2b3f6310b7ac1ca90fba938041c74072841ca2002da00b6842de50b6882da30b6902de63730690c2da50b3f02da70b6a02c2f0b4d958c182c5210b3c02bf50acec1cbb5310b4cc2b3d0b7a55942de70b307286ebb1da81071fc1ca6002d7e0b5fc2de30b6802da10b6882de46f23710673440b3e82da40b6942cfb0b6982d290b5e81f740a8a02c2d072b02a690b79c2c3a077cc1bb0567072d028f206689a901fed0b6e820acec1dad0b7941ded078b42c34229076d598428ed079c81aa65a0077bcb99bc52801e64077841df20778c1e30077c01cb54e9066d400b5f42d7e0b7882d7f0b78cdc01982c2f0a9a02de607dec28f70b1b01e3e0b6902c2c0b6a4296d07fb02c39076b03ad4e590a810ee002d7b0b5f02de00b5f42d7e0b5fc2de16ef36e06460ba4ba9deca202c7f0b6882da30b4982da507dc428230a8942c2a0a3842c371ec0a9981a2c3616e547c0b28cf981bad072c41d270a8c419fd0a4a82d250c1ffb0b5844146c4be93982c6f0fd00821030419b1073d02c69072c5ae81de916b077d99c029a00b1882c65002d790b5e82dbe0b5ec2d7c0b6fdbb4db0189663c3ff2e72e80aa9488c2a642700b1f42da00b3d81f6f0a88c2c285b30ea22c0b0d41f6c47a07fa02ca1077b81db00788c18ad1a7076a01e2807ecc1e36074982c2b0b1b41df032e0f93b6002d780b5e42dbd0b5e82d7b0b5f02dbe6ec061542be70b4f8b98b9c2d2e0a98c2de10a0ec2d7f0b3d42da00b5d02a220a2f82c34141ded
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 48 500 48 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 48 500 48 CC8.checked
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
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        exists_eq_left, exists_eq_or_imp, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert assumption9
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
