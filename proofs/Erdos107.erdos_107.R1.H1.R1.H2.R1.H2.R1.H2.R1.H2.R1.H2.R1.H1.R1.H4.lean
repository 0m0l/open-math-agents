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
   [(1930, false)]]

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
  | 0 => 0x47985c879c5d05d46bc2d82dc4cc01d084c11e81e9166176178179442e43b43b890f00dcb858043c86a65ae1d2810b207a0b5fa86429042ec2619060117a641720b0656e1d281095410804016a6dc0a42001bb1bc1681691bd16a16b1be30021d89811be1bf16c16e16f300219490130d1e00b00e207565ba42a0438c5d061761a20aa1a34c69150ad00fa745046bc6983c84c56781941fe1d2e8ac1fa7432904261d0e01006cc6d05805846d458858c3f7b73ea2c10dc865804021d95811b40b71b51321621641651760098754042619420109865180402619481ed9fa8b042882d02d43882e85b83b6596011660dcb84807fb6dca4116667f2dc8641fcb732905951c82c1657210a042615020142152dcec185ba74a069d084241fcb74290419c36dd0e0100b8743065b6dd2812c0261d1014ffb6e8a41843ba2b042610c20109843180590dc82c1743a21b04a24b005d05d4e1793d95d086810ed005c85cc3fc5d048448a5b6e92811751760f312312512612d07a07b12f0acfcb720905d96886c1a76432907f288424109864380619328ac10964208042590860100742030438802dd0901cb7fa4b0401651660f21670f40f507d16a0f70f90fa06e07c0a0765a42b0401630f01650f20f30620f50f70f93c40ad1290720741c1de19690ec1fcba4390401600ed0ee1620ef0f01330f80f20f40f60dba868043aea1a0100ba862044dbfb6e8e410740a906d654ba3b0596e90e81069054321807fa90ca410fe0a9db8ea4b0596e10e81004d44d838838c4dc390395513b00fdcb204021d94816c39039439c3a019003fb71c10a270185e0f807cdbeca8a043efea1c824100fa8750448bfb29ca41653721b07e9d952413836d94601657321a043d59661ce810db965806e729da810f40e10f70f5fcb632904254c42010db6318058c5c82c1002bc600b86530436d94e01dbea86a04036e19010f1068003f43f82a82ac3fc2b02b41fbf2d95241658764a043fc1903661da010987638042ac1f02b42b83bbf2e9ca4100fcba50596e9d281fca872904029d504163f2e95241fcb8729061ee94a810dcb8680767b2e28100b986006196e92c186ba75a043b65da01fcba42907fb6e9241fcba40905d4e90ac10dba768040372e98106b763a42b061d690ac16c2cd486902c196ba53a0425d48601fca5329065f729681002f42f81a81ac1b01b402ea1cc10a20a300654370403fb714107265b874a042c80261d881069edbfa8b0428003aea10106432180403fae941fa8742906a1fe92c1fedb989041ec293ea10ca41fea872904e0db976804372a1a01642e1086010a397b842a07fb7292410632108041e4025c8481fa42109065ae10e810db921806e7290a810ecb9680400a20a33d0452fa84219041f4194c860109876480401d95041fa8754904021d490109875380401d4c841537421a04190194c4201098731804c5d08281001d41d8000017c1000006f041d4000027c100000af041d42e61da01075000004f0403b72c010dcba980402a1c8c1cba872907fb2e624100fedb507fb2e92410dcb95804372e5a01765ba4b06596e92c10dcb7680402619581fecb72907fb2dce4100ba7210402e1c8c10b7321804372e1e010db8768043ae1da01ecbfa8b07fb6e1241fa8721907ea1cca41654721b065ae1ce8195b873a0426150601096321804254c8601feb854904efa86549072faa1a810dcb63805263b721a058ee10a8165b873a0596ea1281654ba2b04258c4201fa84209042594c601315420a040000000f04000007c1000007f0402e19401009876404261d96010dcb6580426194e01ecbf76b07dd94ca41
  | 1 => 0x126626727bfedb87905a2bb2bc23913006b17012b2c5b86b85f04fbfb6e8641873ba2b044821cae86c11212a00c5f1d0ee8ac111a0784002b22b32b4068854ba3b04ad48cc3d43bc3cc1a03c802b02b123d3218ee8ac12b31b72b43dd950ca411ac3002ad2ae23a23b2af23c23d1e81662b11b52b222f23f261262263cba742904032e9d41cba7219045843f81a41a002a1d0411a00f6cba732906169cc681854a73b045b81a80190c841302590c2010690543108046872dcc42410986318072e18ca4186db73a04824022b2a022d22e872ba0b048bc8c48cbfb6e8241cba7209046d8027a27b13327e1fc13112512f461b6dd281edfcb8a043b619601009d89dc88c8909e08948989805a02cc7901f5e27a17d27b1f822822a22b22c26216b0610fc0e3239edb8729048d003eea0012630ed00fcb8204032e1d41b87ca2b041a18066249905903b2a1601d9eca8a04372a12010e20db865807ea150a410e3163648dd5261ce811333c6f03c03d448d0cb86429043fc026926a1f61f726b1f81f96f2a1c8641174ca8654905a26b16e26c1e91f91fb1fc1fdca76549048c90009865404261d060123317f0dba8580436ea1201007421107fae9ca41ca854390767aea2811260b5cb74329046b838839c3d590dc86c1ca86429043c001e723c1e91ea1ae1ec1ee1f01660fc10023923a1e623b1e81e961917e1ff2201a31ea1ee00dba840468c8884a44a86a3b6ff2ac11a422312c1631a912712a20c0741a5399661d28117e12f23c0751300ee1f0b64ca2b041e025508601078f765429041d7b6fddac10db64180402302311bd1be1bf1e03901f617717a00ca875046ec5e0781c1f81f9121fa87439045f848c1d0c86011a00dca768045f65ee10e81fedca2904e0973218047f07d04ac51a70db963804486e5f28ac1639721a043f848c49c5a802251b21b32271b41b5965b84b04021d09011ed0f50b87648042e1d96011a4383d86943ec6986ec01d484c11ee0965218047c0b17e12065b842a0401fd1fe1ab1ff075b8ca76a048808842e194e010701c3d07b03d4b1b5007e87ec69c6a07f06a46a81847f86ac7fc6b06b86bc5a803f2e8c112300feba7044905a86902d9e06006b06d1ff06c442d03c43bd3008732104a0742c261d0a010a4653742b04600a874506a10842411e41b90084327044f03886ec39039656e10e810e60eb1ab007c07c45f47c85fc6ce1ee90a811f407c1ab1ad007b85f45f81a06e06c44e06d001ed1ee17a17b1ef17c17da87210904021d084145c1ef17c1f017d17f00a8725046806d802a1084100b765105a71d1380bf0ba8658046d8372dd6010bf061084c141ac103d401e5
  | 2 => 0x1098531804c98cb8cdcce614e90ac132fcba42090403a23a332f3303a433116c2ba2a80bd1a03252b6875ba4b046cc9a4ac8c9cbfca421907f2908241fca432904c988f61ee90e8132632732800df0df4ca8df8caccb0cfc3985e903878ce80e848d84c07c0e8c8a86a01d48edba74904acc3861ae90a81338ca4210904bcc032dd141b87ca4b07b6fe92c1383fd307a00dd4c88ddcc90c94ac4ac05a80329d0c100ca74504c94c9cca03a6e9f10ac1243b6ea60128900fca4504b07f341d0036f3702fc3712fe2ff161384a2a1f10ac127a87a742a04031d08813703712fe32032200cba77044984c84d4032dd1c11242a51bd1be1e71f8cb4210907f1084241ba7fc4b07b6ff12c1edfba8a061f6d0a8106800d8cd90bc0bc8bcc3b85a84ac9a8da0b94b986e45135dca8729072a1d5241ca87429043ec49c6c84ac1e46dc02ec3612ee2ef08bc4bccbd449888c4d89c03bc033e33f2eb2ec3602ed2ee1740a83cd88b80bc0b84bc81c84a46cc1cc2986a5d780321d1410787c2c87901cc9b8398032108c12240dba7580436e9ce0106826e790065874dc2b05e865dc4b047dffb7082412bd0ed861806e93082c16e1a90c6812bd731a40b050c7082c12bc87dc43a0403303312bd2be3322bf2e01662f307a1a91a73343352b22e22e40642ef06506900c872504a2e9d950a4100c84210402a1d1c11f4fedc429046f9d1e0142fccc85fdd9690ec1a765329046ed40532108046e04d961e0602fcc0b100c9cca0ad0ad4ca4adc1847d48765a74b04ae0aea9d950e411ed06234c085c8e0e940b8cb8403243252b12b23262b4008764406a1d08641cb874290402a1d9c11ee2b22a32b42310a9a86542905a00a7655048c83b61da014c7948875dc4b04a1bb2a2753a21b04be002fb16506816700a98becaa05f85f0aacab41d9700a74330401d0c8c11a3cba4329048a889c29b2e1c8641cb873290531a8cba210907b7f2a28187dba2a043b61ce0100bbcbc09f0bc49f82e489c5d81d1a2b200edcb40582f22f32aa1390726c59c8d40372e1811a22ab13a1a612a0dc8768042c015084201fec8729045bc81a117617e07a1a01fb0ec8658047f402752762ea2772ab209e89f058402195141a865439061969d2c11ad68aa864329047fc5a459c2b87f0f0610964318045bc7dd0437210a045d87cc1c802e12e226e26f2e32702710642a42e52e627327513d13a13513f1b8651720b042614420120590025950410c6981d002a1ccc12561641f800af4af8300ba762047d89e45881fc4984a002bb2672bc26a26c26e40f07e00a87430449802b82b9265
  | 3 => 0x195dc43a0448edf729281277fedca3907fb728241b74ca3b049c50cb282c106c873ca2b051986c0ba8047a47b42742842942a26c12d07f0b87628049e09e51809dc4b5a007642104a90fec8cc4985b8a972a1d0e41170468137a87dc4b049a8187aff6a281ca8432904a0fc32232c07aca86539043b6a1a01feda4290457c2e594601b96dc4b041b90f486f290c824178046d46e3018cff81b6e63692c1011ad1b0fec0290c94113f0ba42180656e90e813f900a84330448019aa1ff12c1da7fc4b05deb9fa8b06e769da81659843a043ae5960101181184fb4fb9188fbcfc08fc980e9509c8f8fc4fc8f8cfd002ea11813aa26c00cba4307ae3f12c1feba43907fae90a41feba4190402a108c13b00a43218061ca906c1403a83dc4b4261d46011c9884bd09c3bcb90839559090cca8732906a1f10ec1096510807f10c8241517320a0404304313b60cf843a4ee02610860142c1c53c042e42f3bd3b33b43bf22f537210a042982594c20196b875a0596610a812ae63712c1010a10a4ed4ed8edcee0372a160137b0b876380489402ea1c413ec2233b63a8ebfca8a06e772a2815c3b6e56010edb96804fcc52e007b3a207e96b853a04fc0cf47d7f29d524107696ba75a047fc88003fd3ab3ad00b8764047f08882e1946012272f23ec873a42b04fa003f93fa3a63a83a9b87c42b044907d82b08fcff0ff4ea83b82882a2e1f712c1ba7dc4b043b6e1a01cb86549048f09a099ca889c42b41f0ac41ec3ae9da01ebafc4b04037e3f33a03a11240af1b91f83a33a53a7086e0ad47a0c8868403f03f137d3f237f0c1885f07b8fd0fd46e8ca01bdc1243ac2222641253ae2a227e00c874304298a8c29cda45fc1e85e02b03cc03ee3ef37b37c3f037d37e1ec34cdcbd4fccdc0e80dc4e88e901f8021d50411b61ab07f7c4843c0b8990e91222bf2b50b126360032150413220f7fedc54904388db141740ef0fb87dc52a043e0732437087dba5a043b82fffb710241ba5c42b05487102c176a521a0403e43e53713e600ba42104f9c261d8601364374365376fedb42904032e91417ae9310ac1617420a042d026184201975dc4b043842a40261d5813610e158d90d972d0c424187db43a0403b83b93653663ba36733933a36a33b36ccb8754904cf0cf48a4cf8bc4390f36133f4803b61850ba13f0e50606403b53b63623633b73640ae32d0742108046c8198ee0af0ee4d98da02b0010c84013ba2f048b2e70dba438061f6e92812e20b56c383f290c64100ebcec0cf0cf4ec4cf8cfd40630613313613323633640ea00a865504d2762e9cba75490449002e9d14100a8753061e9d4a811ab0b53301fc26932b3311230ee33414cc96cba42190419484201865a42b0403333343a8
  | 4 => 0x10876538055b47105acdbd4dd3cd951d0ac11f7637421a053d95a53d15b08b87c05ac056d4fa4fb4fc4fd0dca42804490010841410096534045bc594da54c47f888d3b54e8dc129c7ec49859c3b69da01ca8720904c888a3b6bf12c1007420107b7ea1a814ea521740b05c36665da42a0405624ef4f05644f14f21f51675290ad0754f5742b803fb2d0112213e3670065435054f42e594e0100feca7040150c481592bc3b6e4e01112cc6b4032908c113493ba42a04dbc6014e54e939939d3a14d8cdc2854f52f92fd581384d18ea09b8c2bfb7286410b965dca4a064edd0a813824c84201312bca014d14d538d3913f928c4a4cd44a14e0cd92b94ed97290a811ad0dc65380773aa1a81014c14c52f52fe1cb286c112487ca42a041d94c92cd2d14d4cbc48a197292c132f4a707ec87fa4b0597710a81edfc86a043b594e01014a14a52d54a8b3f6b9ca86a052e13e84941ad1f81a805265274b34b45284b54b62f10096543044a8c9184b80e67d2d92a0cc8cad29938818449528cd183893bd1d054a94a44f81b84aa47932647c0b9521805a583ec3d837254e0117c95ca42a051f005214ae4b11f73204a42129405205214ae5220eb9638040372e4810eb9538051983ae5da011c8639742a051cc04a94aa4e42f83270b54790eb013e53e92a12a6e57712c1b95ca4b052a07b51b86a83d404f74a54a6183151b47b03d06a404f64a44a52f30c432246c0f31a81ebb97dc4b043b0518c8804f44a24a32f100b987406e5f292c12fe1c25d08601539842a04bf404ee4ef47b47c4f047d47e2ee0754a12ec0af47f2fa2fb0053212047992f864aa0ed46b0eb2e406f464b98ca3b06e63292c1654983b042a4eca10f28ac143a1ad3381fe013a13a51d91dd1e01c0ba02a482fd2ea0c98768051f0e901fc01d884c1fedc98905b0dc9658041ec2f41f4543b0e31a5b290a810a10b962180404e14e246e4704712bf2e14a84724760be282fc03b72941437feda72905d97292c108ec10b4ecd0e01f0db01bc04bd4be46c32c46e1f207a00c8723041f3fb71ca41b9dc76a0404b94ba46646943b43c1d0f47b8ca004b84b94654664ba46800edb94042d8ad91f51f802e1d8810774394a44740edb768041b840a0a875439050e0df0c8c4dc7a61d7292c1012c92cd18118874b71a8fedc43907b73e92c100ca42104310c8601428fa4320904cec1ec1f534781e22fc012b10e90ed0f0aa872b9004321204ae50940210c9412ba06e00db8430458bb63e92c187dc42a046ac04a64a74344360b74218052a8ccc025944810720ed95180545d08281
  | 5 => 0x4c94bb1380c98bb969cc9d6a8bc1cc6882c12f05aa017fd8816b16b56bd4ccee4cecc84ce928149d6c08ad39cfb07f47f87fca5bcdb87429061d328ac1a8742090578c7e52c3f29d0a41865a21b04fbc5ddd8e886c117795dca4a049ed2de5ae90e815f45f25f5017dd18d7439b8dca7a0405f45f55a15a25f65a35a44c380b32e4e242a5a55a65a842b3672f343142c3bf4615be3ad26c4631b15283291b45250e60ed3200bd1f30b953c5684370edb65804cbea1908641095430805d0e842c193b642a04032840c1b6d874a07fb704241872dc1b0405ea5775ec57957a3204b857c57e57f5a02ec3b82bd4adedcf76b04ea840b23e0654ca2b04371942014645b10b94362fc0179d5cd5d15d55d8eed4e82e9d92010ba76580400c84081043210804deca8ccd50fceb50bcd802e594201320ca7432904e94cf65ae9d281016f96fd5ad5b17815b55b95c419d78939978d5c15c95d1687fae1ca411e526d00edb860403b2e1813f94ec0ec8768051f892b35322273e65e14ee17d2325314f7863a42b04eb82618c2010ed8638049b58dc8428127f1a0b72ca1b07fb71064100ca4110405b25b353f5605b45615623b026629284ad8790fe56d96dd4d15914d55995a0789900c75410402ea14811b81e60dcb8380479862a52b41ba4210cfdd08d2990f4ee49a08de0ee90a811bd46b1bc016b56b94e94ed6bd4f14f52cee1950e414e02752602b053e52f5605624742b72771b72b147046b2794e153252d4e6ba4dc2b0488c9d54cc8994d14d49e89ec05aa5ab5375385ac53953a23d12423e00fedc3051e14801bd6b47a12c54ad4ed4b14f54f94fc0372a1010f81e14b51b84fc3ba2372bd0fb1e30edba88076e90ca41212ed19549d3814b21d710ac187dca5a058dd48681a53c42b04c8a1ae94e81feba549046e86b86f0057f5a052c52d5a152e52f0dca43804f9568968d4c14c94cc190f99694fc88b50ecea91d4dcc214c8601a73c42b0616e9ce81015e95ed49d5f14a41b4de15f95fd4b14ba1f72928113c0fc4ad3ed427153cc3cc3a8057857952552717d3780e30ab5c1ccdd88b4390df85b41e09b86695d41b0f9c0371d1410bf00ca422042e42f4aad3f1b4fe0d3c1087282c106a0f806c7c1b405755225230600bc7d3e83d45a1d066015cd48148548948d3a85e0dcd4e82981cc9a44d0dc4506e3791680fe543fc37caa4217006c1f461a015c95cd3fd485488cad3d13d45988c93e005715724fe521
  | 6 => 0x16a83e52eb3a90edb85804ea81b690f082c1872c21b0616e90e815b133901af1af59a59a99ad9b0ffdb81b858f9d950c64142e3290fa5734f06a74ff6aa0043102042245cd2813f13ec06b96ba6666676bb6686696204e36be66b66d4f024ed50b16cc3b29da014ad094321804372e5201feca329052b0032e8cc14244f246494b873a059f88e5488fa006b26b363f6b46616624bc6b76646664e966700a8321051b3f729ca412aa42bfca7329050a329cc42412ab2bc638675feba32904ee8ff53ac06ac6ad63963a6ae63b63c06c0764fd3ef6b06b163e66066167d4fe15acc26150e016754644223a34fa3e017d1744a0ca7431907f29c86415292a64e76703b501aa1aa58d5aa98dd8e1395ab1ab58a98e98f18f58f9581abd5f11b538875a453d073a7431090539d0b53da1ae9d2814f60eb8658061b29d2812a1fca72090406a26a363163243b13b06d6a757e57601a85a898b9a8d8c18c55bc1d42b818d8cd8d58d98dce892d97d51d959402ea19015634bda87c72b04cc84e16acd80aad180794dd50f11a93b14149f8f46c74197aff29a8126aca65429041982e994e01701995c15e019c067b67c62862967d62a62bb9da86a048b07859fd7f18b18b98c2a1f70ac100c8760071d950e4100c7645042ea19201fedc219054f1d0f086c1c86432904ec006726204b495ba74a04261d0201b87dc2b069d3082c1337019b19b57e57e97ed7f07f48b14e95c8032a1cc11245775735fc5fd562eb9fc8b07aff2a6810ba9658048d003f21d41414bff1d0ca41a96c74b053f553e142aca9632904f8975620198d7c17c97cd0c14c43f0962f22f4a73329d04241009543404b56c303ad94e0153c534018fd7b17b97bd0d878bfb729e412fd5b552c481ac6851cd1ec20625ac3734ad018f58f97a98fd7b17b50a12a94ad6c495ef5f15f3edcfeab054816b95b44b0fb11fd0a5951ccac107412a52f0d2a8dc21cb282c11e06280d4d841405e65e85e952a624627654873b054d02550c601431720b0406356365e25e35e45e52340ca8658054f05b98e56d84b45e05c18807954954985c42e55060152a5fe3e94fb47f96ca74a042e590e013f6006432304eba58f28ac152d0b9631804062d62e5ba62f5bcba8654904da0cb97fd3e994624ad5335be5e00a600a7423051e9284fe0e80d80bf4bfcc84353f354f3b7290a4142116d3ba38fd51b45b88a4062962a5b65b762b07f00dba430402e909412f0da8654904d854b07b14b96e16a56e8bc06d8032e88c13334ed2330eba75804032880c100eda8404cb4029d8d41
  | 7 => 0x16ed17c649d55bc2e56b41d96b98c070732765bf5a6621252dd78c5dc45306b013527c5e15b14e957c3386f327d62a62b72463762e6e3633fa73109044ae5b29ce8101cd9cddb8dce1b983729d20152a5276e673a6e76e95e73334633345bd1600edb8480407337346e06e33f44326a167a7377385a23f14680b31375a652a528426765a20b057911a04c1798ff1184fe90d807317326be6bf7336e06e10d48cd84273526b6e27366b33306eb5a626d32f26e6a82742756fb6234f662657d62b12012101cc1cc5af5af9cc9afdb80010c850133f7336b16e16e36e5a87432905b85cd568e56ea12815701711731721744654b7272273097893c97807fd4887d8072c72d6ba6bc4fe0a90610e9876805cc16dd0d02e5d0f28ac1edca219042d93fa1b729281743dc2b0619370ac13fe3a93ffedfca7a07a7f2a2815320fe9658056ee5bb5d28101c85c89ab9abdc8dac1ac580e41640a179c95c99acdad5ad9adcfcd4dd5d55d94ec85f83b13f53e26cfdd69d5b97a431625b600a864504418ab4bfd6a82c42b8e0ad01bfdc81ab5ab9abd2e06e179dc8d89da853903c11f72a18ca415fc47e01bf5bf9ab1ab401d0c9414b5a86c74b05385ab14e02d96cc2d4ab42c8aec06fa6fb6a76a86fc6a96aa441e8bd1bf9aadbfdab1ab9abd5bd5b8be17c4ec142f9157883266471741c82ac29cbdc4eedd370ac16e056657d01be1be5a95a99be9a9daa01e0f6fc6206fd6aa6ac6ad56d4b46ff56c23d5ef3a83ae497b0031cc84123dcb76549056f8dcbfb70ca412612cbc51ed1aae9f70ec1ba7dc2b04036e1c4185a743a050d4eec1fbfb61ca4167a47a111b9cc7082c15ed86dc73a051b806ed6ee07b6f166f86dc74a052c568406eb6ec67867a67b6325213a900ca871041edbbd485488ef04ac3c0de1294ef995d0c6815362e63f82f73bf6b03ed2af2f33b1281d8da43c21b0406e76e86746e967747d6ec67967b42b6b2873a32b041c0f890fc8a8bd0b95a954ba3b0406e46e56716726e66736741e00dba1ba59d99e19e9a8d4e10dd3f96ec48c94f900b965405abc2c406e26e366f6706e46716720a21be5c3c98a53e0e81b99b9d9d19d93e5acda854bd3e9ba4ee90a8e8d8c10dd4c4bc0fdcaa0ed0398bd0ed92e4ee12dc0329d1c10e72be3f0
  | 8 => 0x101ed1d8dd90a99df93a588c07b37b47614ac3a77b85bf3a801ec9ecdcfdd81ed1d85d89c84c8d2c47d5ae5eddd91d998858a0184bd4dd539ddb9dbcbdcbf8be0be418c9dc223e4ab23f5be3a701ec5ec9cfdd80a8adf710a811b42a23267b55bc95b721a040310c94177f32c32e01eb5eb9ce9cedebdcf1da0bd52ad36b42e773e7b22e37322e9497f188d3891c45d09fc6c61d328ec14d6b401d908c157f502e590a012e24ed2b42a70d433b1ea6212fb63862796dc42a048d407a9735736737367965ca4b07fb72124100c9872049e0bb5c980372614172972a0dc963805ca8332972b37572d72c842ca0b05cb4072f842ca1b058e610a812b16f70ed953805be08a8bbe57710a8101df1df5ca5ca9df9cadcb1d999b55bdcdd5f56a5ba9bac021d89016a372c00762030401d90c4156d2af0b96208045a1ba424bb3372a26f96f727536f2aa36a3f12766f227701dddde06dcca0ad1df17d1894ad5bc407767777237247257265615e330ac1be01a03101b422b376066853b5e216616501dd5dd9c917919f1bdd2a97acae899d7b0aed4e8516501dd1dd5c85c89dd9c8d4c54fd5fd785aec7b01996edde19ecab9de5bd9c581af727aa2c100fedb704abc45e85e15e94a74642b71392f82643cae04f54dd4c9096dc74a04ae18998a43f6e56016265e06a46a152073e5b366c53d6641a923f01dbddc1bf1bf5dc5bf9bfdce59819841844e96b1dcddd1bc5c85c8d699c954d19916ed14fc62466965ca74a044f5ce53f1ca18993ad3f96b92b5cf16a08fbea08424166923c653821b04076b76c6f86f976d6fa6fb53657631dc1bf5bfc6a98cc2e16808b195328ec1765ba3b05cd5c9dce0500cb871051f56dd8e436210b02c4b9c88255082015aa01d99d9dbd1bd8290bdddac4d18f53f1cc407657666f26f36f44375ac76a00c862105183fb718a415380dc651804b958e44a4ba02a96f93e02802e55020101d81d85bb5bb9d89bbceb94ad7995ac9e9d95bc9bd17a801d0c84127b4b213b2775e727c1294bd5b74ef5a26a733e6f916d0ca9ae721da812a42a301cf5cf9bb046655ac472b6dc84a0448c2d9086016394b712e12d01ce9cedba5ba98ad8b1c959898e1b904b4310073973a6e66e773b6e86e936973d66127373e6eb
  | 9 => 0x478fb67f22c11bd1636acb9eda8a05cfcdd8988fcadb69d2812230f9964dc2b040060c418327be7b37e31bc1ea3782210e11ed6a82807bd060c9efdf80190c42010b64318046c1ae1f81f89f90dd0eec182723cb6dc74a06db6a128100c7435046cc4f53d40060a8182b7b71fb732060bdeb1ef15f57bf1d90ca411e25a73707271fc1e6edfca9a059fe5b71ce81963dc2b044e13c000609418267b27b37b47b537b6ed7715f9005421005dac9f02a818287b5060a5ee58983b1f8d4806b801d9484149fc97e0413a6f61f10feb95805084d9d6e2e7b2a2813673ed3686f83b20018217ad06089ebdec057b27b47b6a87c32b0435e14e012b5b5662270b87dc3b044fc07fd7fe7aa7ff7ac7ad5605ea6612b606084182277f7af7b17b36b51e363f3e963e1e65e363701ff1ff5ea5ea9ff9eadeb03f72a20176f3f52745767627ff06081eb5ebdec54d94c038d3ddd950c24166e33f0feba88057b9bc3ae9cca4112216a1245274fc5a2874dc3b0619370ec11a86370d38117a05ac16963a00431000407f47f57a37a412b1a87763391a500c7203058dd8d407f27f377f7a07a17a25f038c8dfd9cedfdd06a0009765104e89994db8efd096dca4a04ad939833a20db95180446b75e352a37976301fb9fbddeddf1df9efc02594d816f57f276f7705f92a027f7ea7e87757eb77346f4ad4f24fc4f101fb1fb5de5df1bc8ac84009753205db9384ed92ad3c21d690ec14ee46d4f901fa5dd9fadde1de4da0029080c146a00ca42505de5dec7951952c4e81becde8fccedc5e9ed4ece1cf70ac14f54ea01f95f99dc9dcdf9ddd1dd578c8a0369086012f57227e872d7757e97767785fb77a073009764604eb9da59c57eddad8dcd80ec4365946013b47bf43cfed9649057b5a95cd4cfdec8fb51d0dad2dd6d4db0ee4d84facdc01c9ebc9eceb4ec0ec407e07e176d76e7e276f7701a52a93635b71a3362737edcfcab05c988ddf91dc5dcdcc4c3270a73223a23aa76563106e77b06a0fdb76805211decc8c788ac53324316c8c94206f3287660deedebd7a8031cdc07bc7bd7697be76b37543f5ba7e07e166a7786303aa77a6f06ed4667aa33736232d3ac33001eedef1da1da5ef5dac321d96014ef5e707d72376c76e629540372e1010dcb93805dc80372e50137a5aa7254610dc976805dc9dcd6a8c89c9e5f210e815ad7a07a37a65e127d2b5
  | 10 => 0x46b932a45ad00182c060b71d0c4241267060c46c47e98996ac0061f01828061f4182a060ad5f1fbc182d060bc1830060c59c07f5e9d4f07f0f85ba07e87c88807fc18cdcc1859769d2812283bc227429222001879061e818260609c187b060a018296ae128060c403fb2dc1060a4187d7fa060a9fec182c061902e42a01d41d1ee59e829dab84e9c7ec62b2f1476216b4f884a40150c4015693bc6ee061d15acef4656d5a2060ccf8c55b15b37aba865329056cd28818675b42a10a71694f91ae95b743a0569118c5f55e54fd5e86dd18145d0c281001873061d018200608418750608818236e47ba2eb6a84e16ba061dddec1878060941827060a1fe04edaedb9dba179948c2886ad7c571662ec6f96b65a86fd1a23b813e1a417d2b45fd17f2245f91a01a17715b753d5f37fd1a61a5001872061cc1820060890ed0b1cc41876061ddbf1b99be06a85940061c418727fe7ff0608018211637e52ea0776a66a762400dca80044e018747780608418757f26a75a56356a80ff46e3b572500fdb9404ee4480ed43f65960144f6bb5b62732720c9b55f4ff89d1c8998d585c809d9b88facfb09dd3c5cb65b690e81061a81868061ac0061b0186d7f9061b9fedff15c16d21d290ac12f35332706a03bd3b1061bddcc18707fd7ff5e05351f8561079a21c20b0468c419ca5cf89b5af57d027685395ea53a17d7f417c0018697f9669765201837873a21b0400619c18687f42fe06190186b061b95a54c018652b10618a18e886c100186506199fc86991c418697e77e8060915a827eb061b0186277a56b00186406195c8c1868061a5add4edce18e5380baa9cf086c17ed657310a054c94c400618418627ee7751a5061941866061a12f5cd400618018617ed7ef7f01651332b86751ee137fdc74290418637e17f17f46a26241ec4ef6f41f216d2b546b1f07731b66eb06199abdbcc4d15b97a40060f8183f7eb7ed1734700618dfc1a853b857fa3aa16d16f5e857a77226946a00183d060f9fa8183f7ec7ed62f1bf7690ec4fe0ff06185efdfbdfc5fc9fcce8c86e36aa42927e7e71c4c47b8032a11413e916a6e66e55261e962117e1ea6f165dc74a04586eb71d2811bb3f31b93321bfedfca6a069971d2c1001837060e1f9018397e67e7598a47b46e4bc1d8c399fbdcf9fa0183c7e97eb7ec7ed5f227837d0fdba880439cd1871f11e41f0
  | 11 => 0x1061b4dc83063f54e018ab062b4187f62e5fd375376530378534377679361063a41a018e6060e54801a94cc1b14d61a9486813b053c06c06806a0018f7063e018a40629418a74f26f63ac0753704f162600a9872054d418792f562b4f85a700a9857041a1baa54e90ac1065060c41d0186c063916b418e1060d21cf10ac13726eb060d830018f2063cc187f0628018a1062896062bd69819d7060ec1874061d53f59ec18284f553753b00975360418be6e94f80018f0063c4187d061fc18a06e25a36bb3ec3a6368063d1fdc18a1061c818a2061cdc9c7c179885a96386fda87ca4b041add915fd6bf2a0842414794f94a95766a80087526041873008521305d891ec18263a64ef193b053f53fe3e916f95da42a040063a818eb061dc1878061e4187a6b54605e918187b061f1bdccb55f42bd1dfb10842415714a8b98ec4b051fc3fae5a012002ea58810018e50639818720639c1839063a41876061dc18793d38c64e55f00628800639018e5061c41872061d0187c06d065063a049426af7397ac6b85ff46e060e000638c18e4061c018e5061c8187365ab8491b0639c6e41874061941875061981877061e0183733c4bd4e15e77383403b661c15725f74e22d3d2596dd2c1061f97b259690ec118029d084162600c742305698ae13856d16a17b2597712c15e25a62bb0ed96380418625a72d7896a418655ab2bd5ac061980062ec18bc061a01869062f4186a061ad5bc1878db965490431d08601060e96f4e062f53e1f84183b061ac183c061b4186e7e67f142332987dca2a056b93c402a6180136a4ed56642963796a421a061a90868154bf43b6586014f86a9062925b72968196ba73a04cc4cddfc985cc828100dba53054cb102c1feda549069f714e813650018ac062b41839062b8183b060f15816c01869062c0182e060bd2dd6c5c852bdbf9288c813d5ef40062ac18ac060e01839062b4183a060ed4f99d818af060f0182d060f4182e060fd685ae15b1c815ac032ea1c14374b7060bc18304b6060c92d12812a92891f11a46060ac1833060d41831060d11d80062a418aa060d81837060e018391ba6740ea632060e818ae060ac182c00da87305ad40372a1815bc00cb877046c4fc86d5288353956656743357c060ac182c47c060b92991f91e11972a10824106098182e060c0182c060bd1c400629018a5060c4183400dca820402ea1d412fc2a15b14e1060cc182406095281288183f4a527b4a443267776a421a0400628018a1060b4182f060c086b5060e090629018a5060881823060d578d9b4186c0e1060fdce001d508c157226d07b6745f21b600ca725048f89a0f8c46633e45a073306295991dc91e13e9de826eb
  | 12 => 0x4af0bf40064f0193d063a418ea063ac18ec63a7695fd6356f55660658418bf5a97685fcca84219054b80064e8193b0639c18e8064f018e9063a8de18cc7102064f8193f062f018ec062f418ee771060d9bcd7b42c57e9dc8182e63048196152d567564566001939064e818e7063a018e9062b4d062c5094193d0618418ea3a15373a23fe3a4420523332feda419040064dc19380639018e50639818e7630062bc193b060fc193c76e063b0187476f07972c3ef3dd8c9b8036a1c41064f499c2062a8df8dfce80e857fd4810a0e8ce9000638818e4063957a1bbd8ad3913800064d019350638419360638c18e40613ac061edf064e418e6063a1dac18e9063a81807f1db01d94b802a1d5413a408b73f6ec5e627462953d526001932064cc18bf0638019340638418e276706f1e1063a82ec6e018390638c1937062d018e4062d418e6769063a1bc9dbd2a0fa03f581736ef5e625cfdc90ba1794fac3dd7c8195bb58a0f5eb1b95ba0660674bd53d5fcc87fc4b053b13a1ccc3f477a873d06488210fad50fe3e91304500018bf063803b690a011018e40d1c46e0ca13b53a14b804bd1bd06398fa003b6e90132696da42a053946d46f4acc0064ac192c064bc19325a53e74ba4233e53e900192a064ac18b7062e0192c062e418ba3a36bd4a03e00dcfc192e062ec192f062f018be63f738062916a16c9d9d4a0021d09813fe06394fcc8b94a11d52a82d418fa735064c1084ff50800064a01929062d418b6064a818b7062e0187c3a147e73d062e4192d062a818ba062ac18bc062f58f52fdd954996e21f1d0a812d498ddd4f487e65fe73352b6fc063e018ea7395bd320232473097f56d8eb060018b5062d85df690842413bb062e8031080c15bd00a7426057b4ef54b8eee56e9ce81a73dc2b040064801921062b418ae062bc18b03b7735061d13e9d9c1924060a018a20628c18f00649c183d57a6f5722a85210905c81386a752a054818b588988d4d54dd4e40063f418fe062adbd41921060941922009763105fccecddc1eec0063ec18fc062a018a9063f418aa062adb997e8ec44f06063fd4e818640608c18ac061f418ad061f818af062c198d25ab060a0187c30186f3744f54f96301d3ed1954b418b8060c4dad5e54c48297c54d16a93f818350c18a1564377060b1a917fcde14c8de94d8de59ee1ae9ce8137a06b53406d5360cec9bbd4f81b8dfc1a81b00063e418fa0629818a7063ec18a8062a53d13d41833
  | 13 => 0x1066e819660659c19bb065a019697ef3595c19bd065a819be064edfc0196e7f17767a477932a7c74fcfdc872905f0edc86806e7b72281178865c74b055d41829b96c74b0418ae061b1ac01866061f190619c186a061a40066cc19b40658019b50658819631fa0edcb580527ffb5c874a04197d4eb2742ef47337f06295c512062889b002d50d010b54318042d4c42013790019ad066b8193a064ec19af064f61d28cac1162063ebf728ca41443b72da012884e4066bcb1ed97292c1065d53b0c405ad6ec9b002e5958146a376061f255328ec10b9531804186e95c743a049e000669019a5064c4193476f1fe4be063c881400668c19a4064c01931066941932064ce1ca886c17b7065b1cedee03b72e6014bb06699ee0f83727ea2c10edca8805eddbc83b7256010edc96807f7288641fdca429047d52f83b71da01fdc7219052f88f0adc2e550e01954ca2b065721d2816ac675001975065d819220648c197706490192523d0fe065e41926065e818f70649c1929064a8192b224064b419191b657316070ed018e90f33ee728185250e95d4899ba1aa9eac789bb0ae0dd0c899e4fad8f4eac19327e24d13aa6ffda7432904e9cc94eda10a842c1872a10b04e8818297fd26d0609c0542063954001970065c418fd063f818ff76e5bd669064a14101921065d418f20648818f377c5c3b8fa44f4dbd5b83faea601eba421905a8c2a19c90cc192a064ac2dd2e958d3806562664063d19cc0065b4196e063e8196f063f018fdeda8729047ec19244018fd065c418ee063f818ef064801921064883984dd4063815a92b9a853f10c55b0d9419292019284b8102dc84201386e418255b8063c53b0037290415eb66f67966e001969065a818f6063dc18f8063e54cddf9c886d8ab199c196d063b198818bd3b72f63b610197053e66b67f6683f65ea67866d66e37f063bcdf94dd08281a42c10b040065981967063d418f6065ac18fb77263e62e73b66a2be6750019650659818f2063cc1967063d018f57307707b2062e58f8e910c482a8065a418f6065a818e7063dc18f9063e9ae10ddaf0bc958d0a95903065b18f5ce8e98af418702f66743733756696ef13337b37737a260a72c10b05fe5fbc00658c1964063c018f10659418f267d061a41877a865419059f9991db5ebc4f98ed0b85063941873678007543704e883b19b4dc03729d601535062a0dc9d4e842c136d37237337437500193e064fc18eb77b0658819636747bb6607b100193d064f818ea063ac193f063b018ed6f65f03ec063d4decdf018b50658418650658818ef063c4ea18cdac02d0e99aedaf95a426fa7287687aa6fd532121
  | 14 => 0x419e4067941879067ddbd818b7061e8ecc196f40506500dca45041942a819829c2b02ac19a056686ca75a041bf2e5d52410678019a0065e4197d067940068f81a3f067ac1a6044321d86010c87648042cc2f0e0076211055d419be0e22fe57afdc75490441a5b21d6816300bdfdc9849040068dc1a380679019e7065d55c419b9066ea5b1d4a81066e82e82dc00679019bab6c875a043060d40068cc1a34067801a350678c2a82cc556d0679019b5066d82ad5a4ab58a82dc2d9486010b3060cc19b60987528040068c01a31066f419bf06781ae019aa078095a8182e2aa065fc2d02c40068bc1a30066f41a31066fd707e0af064181a345a500c876204bc4ccc2d53c16fc183a06495c9c2d4c8601b5c873a06d71d0e816321419a5001a2a068ac19b7066e01a2c066e419ba56f0734890aa7c1871068b819bb068bc19bf00c7424041d15fc1871068c17a41835722067e840ab00fdca304de4192206395aa419a256bdc7fa4b042b80068981a27066cc1a28066d419b67f86e56b97390676f710842416be061b01a2a066edf8019c3b72920147e06089ae18bd6bd8c92f1ab16ceebb712815bf5ba6aa7bd5bc37f2225af0019af066c419b25c32818206e16b57bc064fdc4219056c16b00068801a21066b41a22066bc19b00a2063b81a480a05419b1066d4dc52c81ac1aa1e950a815bf4f3fdca5490418f8105fdca409061f294a81062e4193b7fe0019fb067f019a9067f419aa066adbd0197307b4030648c1a20066c018275f04aa07d36cdca42190418f4064dc0067e419fa0669819a7067ec19a80793819fd0648419fe065ec197c2951d086814ab529062992a818e01f50097641056a0186b0e9651805fe0ae65bb7128179b7ee5b10ec1865c42b0619710ec1067b7f7108241067b819ef0019f0067c4197d065f8197f0065433049d418f7067d09dd5e1d8801d0c9c15640639418a657fcb96439040067b019ed065e4197a067b8197b065f018226ff06c06a50e067c0197d067c72e610a41060a0e06d066dcc89ab147b6060e165431efc86543905e80183e5b6063840067a419ea065d81977065e418b17bb42a0c19ed065ed9e477b63a93b3c86542904d9c19ef001974067a41976065dd7999ec18f31e6065e4197b065f47063c4c00fecb6041c818a9575064cff6a1ca4100feda6040065c019e5065c81973374b95c74b041974065d81977065e0bc0ad95bc186b061b1c84dc060019e106788196e065bc19e3065c019716f40edcba804800edca40418a7065c019e4065d019755be0610edca7804dd19fdde477a9060ac824ffd5f86f4306285fe0da95b5dfca36d3664203f9fdc210905becdac0066f019bd065a8af818a40678018712e02e2fdc432904031d0cc10019b9
  | 15 => 0x1062c3aff72a81066e0006bd01af506a841aa206bd8be9f060dca4209077290ca410eca868046a819b06e6069c81a7a0a74c1a7c069edffb721cca4106adc1d0006bbc1af0069f01a7d06bc41a7f075062e801d085015ff068dc19f6628069fc1af306a8159986418fb654741b05680197b0a32ea4e000ba9660540ba651805ad81a71201a7319d2eb06e1636210b65318042d9442016bb6a866806b9565f725d0e416c18bceda42090472b4001ae606b9c1a73069d01a75069d9e95de41a6e062c41a771280edca680418f266f2b22c18b9149187f9a901a66069b87069c08069bc006b901ae5069c41a72069cc1a7433e062bc19c1a6a06d069d56a818f12e400edca6041a6b25e899b4ac03f729a01062db6a10ca4117fb10ca411f967f069841a690075323041a6ada87329041a68001abe069b5aaa99710ec1069981a650699c006aec1abc237fec4209041a6b6ac1f3001ab906ae81a6606aec1a69064a9f068897cc1a6a068ec1a3c0086543054c03f72da010fdcb98043f72e201775341a3906b6ffec9fa8b041a7b0ec9768057dc87549053e403b2a101fec8549052116d5327d32a6600fdc9680725f692c1001aad06ab81a3a068ec1a3d17b72375a421a04ba419f55e6068f41a2e068bc2e5d46010fb976805dab6a1d52415f6dc9754906e7f6a28100ca98704196e12afda432904032a58812bb963a42b041d4c86010b6321805bfadb214e81001a7f06a801a2c068bd6bffb290a41068801a21066f018019bf001a7d069fbaff72281068b46d839c0069ec1a7c068a01a7d068ac49dae819fd067f83ec2c01b4e111007421204b6f073a0600fe0fc5b92f4dca7549043fc7e418d0060120001a78069e41a25068981a7a0689c19fe063a9eac3bc3e02b41a8b069f019e1068a41a7d0688123895a9064999e03f0bc818038438838c2bd5f403ae59010eb961804193e5a30eb651804026184810bab65c43b0419fc0c3d4032a18810f81be001a72068801a2172463e0a1067ec19fc001a70069c419fd067f81a20060ed6a8187dfdc98390580f05a6661064dc19ee067818b80069b81a6f067ec19fc069c019fd067f9e843b72e2010a27cb069c569c1a72061ac18e2766061e99e81879679283bc19826ee2e70f10ee068dc19ec6c0069b01a6d067e419fa069b819fb067f03b1e06790bc819745a6067b819ef068872e595241066a0ef00329d8810c3c419ee443ad40ee2f32e42f106e872a40b040069a01a69067d81a6a067dc19f8067b818ba0bf07d69d856881a6d00986500419a1061cc8b6ca75a042c02d94c2010ae639341a2f0e90e60019f3067d1bdc4a419000698c1a64067c019f2067cc18780608d5081a670608018b80e50a56f67fd0635f25ee001a620698c19ef067c01a64067c419f20aa061dd30e2516e01a66066ac19f3
  | 16 => 0x12b50ba963805c98ff45dc1af3001b7a06dec1b2706ca01b7c06ca41b2a065e04801c81ae36b406cac19a75f20e40e53a018684fd07c9ac07f83169771da84219041af90669cd983981af17290e70630ec67f001b7806de41b2606c9c1b286ac0fe06b85ac81b2906df419a40ea483e0306bf41979da87219041b613640e47270e50610ea67d001b7606ddc1b2306c983f01abf6b006c9c1af806be43a01afa0ee0e33630e406072667c0e9001b7506dd81b2206c8c1b7706c901b250fb06581bacfeded01a7d6af06c981af706be01b2a5ed0bf3838018bd7a9375069a07801804ac1aa240a13bfeca549044bc7b2db2a16816b20640717c2d04841af47f006ab41af906ac41af70e20e05ba0e40f40f3007632105de41afc0d7619716f65b294a8106ac0006dc01b710985218041a77852a40b057b0c5d482812c006db01b6d081a746c28c188006dac1b6c06be01af906db41afa06bec014c850100b9651041b6f781934061a03bda8c1afa06db81aeb06bb019a0065d41b23062c5df43f72ce010668419a000b65340448c1a74cb985490510e63d70644990fe26e6310ac106ba81aeb065994c5c82c17381330b6310806086902c1739965c42b058e608681fec9849049001b3e06cfc1aeb06bb41aee22c069f03d8f901a65069981aef06b801ae10b7521804f901ae10b5852a41b04f9419b2329639852a04a80ab82e58c20196da52a056901a78001b3806ce41ae506b9c1ae862b3b267206ba41aba06aec196f66e065c1cbcee84903b258e0106aec290006b901ae506b99c80196bfeca419042cc84201b3ca42a04006cc81b3306afc1ae006cd01ae106b8818fd0b86a806b8c1ae7064fc1f01a25843a42b04326a00eca4505bbc6a019c006af41b310b56a5fec4219041e01bc20e90bc069a01aaf001b2d06cb81aba06aec1b2f06af01abd06400b965305efcdfc18f76e3068d01abd06cc401d94c410688c1ae6b98c43b0419373616e432a31cc4b6f56e90688598018886fa34006ca41b2a06ad81ab706cac1ab806ae530b063a0af068c41aba06cb8196006af83290860106bd01cbb7f72e810725ba066d4193f3240bd6f97274facb98439041b8210c86016f006aac1e81aad289325b98ed4b0419f7feca40907fb50ca410bdb98d43b05864260c8601067e002a1cd41726832a40b05bb8006bf41afe06ab01aad0a80a706c841ab20aa0a92690b83419f0001afc06bf41aa906bf81aab06ab1eec03fb718157306606c801aad0edca98042c019a8ca9654904e0eba96804e113232001af706be01aa406a941af906a981aa7298a01f4906bec1a60067fc1afc06aa41aab06ab4b56f0610625fc065b16a819a52f40adcb97439058993a42808c018ea079782881a7c0e3069f837b5
  | 17 => 0x106ef41bbe75e0621b4768070cc1be344e6a606b801b2577024029cc8411ffb68ca411321f68ec106fd85e0dc9da76a04ab4ad4a913f41af2001c2a06ecc19bf62a27b00a7435044001c27070a01bb7066941c2c066f4f98f800070981c2706ecc1bb44f85f106ac81c2b065e49e6d729d281276001c24070941c2606ecc1bb4069c41a3906dc981aa069cda7825d0c60106db01b2a06cadcf41c2806e941a30067a1f8c2e594a016e40fdcb58059a01a7716e5f1b9edc7a041af45c1a7716e0ec96580475f210e3d0872a20b06d7210e8106bec9c0006ff41bac1c1a69964da2b058807c4c590828126d001bfa06e9c1ba90699a5b21ce8196ca43a041a24171d368ac1963da2b047ac0194c8411e8001ba3eda210907fb688241843a21b04ea50c6882c143b097310804006fb41bee06de81b7b06fbc1b7c06df419b86e9445cc1b3672706df8e8c18ae063b36a1d0a41068889841b3a138137136664139063b06884e81bb3170dc87429058c84effb210a4116d536b65c84b0518dbf84edc801ab14bc2ced9de44f3257692c10670b97438043b254e010fd539741a061d2886c1feca21906e6328ac1066f195260ac1539721a0418f6067d4006efc1be00b406ca05a5b916832e5d0a4174006ef41bbe06da81bbf06db01b6d066ec58c03fb70410610b406f801b2506cf81b6e06cfc1b7006dc819e91271266e1068c45c8bd8599af9a7a426a1f50ac1065da87209056d44c81a7d06cfc39801d480c1061e040e90aaecafd4b042ad53825c84201001bb606edc1b6322e06d9c2d9482016eb7ac001bb406ed41b6106d881bb672a0ff0fe0639c1afd06aec1b3606cdddac5a9ed1ae4036e61c130bb5ad44f4313316db290e81001bb106ec81b3f06ecc1b6006d844bd8e5d4a81628069f43e90d81bb406d94be81aee1eb7dcfc1b367b70ee06aa01aa306cc55c45ac1aea001baf06ec01b3c06cf41bb106cf81b3f12f06c9dc94197a6ab0fb0fa0f94dd98bd8ba44e41af806cc41b3206d9431dad0806dd8f941afa1343e60bb10037290c1001b3c7b67b71a9001bac06cec1b3c326067845b06a2e5f10ac17b4659721a041b711367361771851c006ea41baa06cd81b3706eac1b3806ce5ab44f4880b8c1af206cac1b2c6b26aedb97549048fc690ae1ec419a006dbdebc4b5cd2db21ce81c87d42b0403f69141fd4210904006e8c1ba406cc01b3106e941b3206ccdbe419a1062d888c7e81ba7476066c04e419f815e8c3659743a05aa158c1afa1fa060a8006cb84d1ac6e5f692c11a77303a672f064e8006dfc1ba006cb01b2d06e841b2e06cbd5e8036a1141189e83a43f72ea0106cb81b33069801af50a93ff1a46b3001b7c06df41b2906ca81b2b06cb0197a0c4881d01b2d06cb819a9060ec182f2625f40a31be06f0a4369
  | 18 => 0x1070ac1c2c242c08894895c81c2d072841bfe06ffc1c3112600da875041ec79896f31f31dec4193a2e607085db819b247b741b6e07d0c2181ae80b14d3a4182437706ccc1b2948182c001b240c0071e41c7a070981c27071ec1c28070a4380cb81a6b071f81af53f742a065d5ee81b732e85b7060a8553906dc06a81a2f001c2606d806e0baad72a1281001c76071dc1c23070915a0c8c1c7b06fe01971665068ec1b70666001c75071d81c220708c1c24070952f14e03fc2f16cc1826737071841b6906db198c6e09a81a2b2692e806a842a81ae2067660001c74071d41c21070881c760708c1c241fa0fdca480429c1c24071e01c281be6eb064c9181ed4af91cc03729cc10970679418236b106da41aa7066070f96f818c0071c41c7206ff81bff071cc1c20070841b390a51f75018b07ab071d81c260711bc1bb6e91c1b647b32e958ba8182273364be81b6815ae06061e01c3c1be0730c1a7e065c01a7d065a81aa606fac1a7f2372dec25b210a81001c6f06ff4be9f965b21d2812332f163e06506c84006ff1d81a253001c6c071b41bfa06fec1bfc4b32617a6260069e0196406aa4196b070d8bdc6e4bbc1b818c0071ac1c6c071b41bfa3c1fc7c41bb406ff06d92a6e5b292c17a077a72c5a87fb0dcf721f692c17f9001c68071a41bf6071a81bf706fe1abd2bcc06cfc1f07b81bb106ff41a750686e07aa246d81a86061bc30a61c1a7406bd8196123c069d81be27bfec8fa4b041ac006fd81dc029084c13fe060dc2e5cc60107b4b0001c6306fc41bf206fcc8e12a88dc1a6f064ee5d328ac164280b94b865721ce8106cd4af00071801c6106fb81bef06fc14d9de81c6500ec987046b0197606eb41c2a069ac8d08cc0070f81c3f06fb01c6006fb41bee062b01c87901c6306fcc6a41b310c67ef0098742055d54c00070f01c3d06fa41beb4ff06cd81c6106ef81bbf7aa24193f0609c1b3fb688641751a20b041aec060a00070e41c3a06f981be706fa01be9009874605da41b06f9dc81be9070f41bed060a83ee596016776f97e85756af06cb9de41b2a1b12d68c2064c19d8196d06ad0192f066a8ad81c212e00751a42e164ae8e001c36070dc1be306f901c3806f941be6069ac1a86f003f7290149dbc1c3a06edc1bea070841a726756f77e6573545fdab5ddc1b2962318806bf721f68ac100dca230549852a3b6c874a0419f72a34f86222a5964ca2b057f1306c885f80070c01c3106ef53ad5b9da81c3517d5fe064b122aa1cacc006ef41bbf06bdca854889fc0070b81c2f06ef01c30
  | 19 => 0x10719c1c68071ec1a7e065e019a54b006a801aa506c881c6a071ac1aa2065e41ae653306b9c196d2e1063c01870063cc18744b21f12e3ca865290538c1af6063a000738c1ce4071c01c71073941c72071cc19a206eac8bc8b871f22a3181b2a071d01c65071981c787bd065dc1bbd6c1bb626bca7d42b053881938064e41c6806b8c453006b90ba44fcaf8193cca7fd4b06e1b10ac1063a418e463c4bf062f40072fc1ce00719c1ce3073901cbc06db41b7e06ccc0072f81cbf071ac1c6c06f981ce3066d419b1775072ec1cae06fec7b0b941cbc771072e40072f41cbe071a81c6b072fc1c6c071b41af3065f08a01ba51ec00ca84404032a1181070901be3071b01ce006bc8bc41af3061d43c802e5d9014f41e82e123d06d903f52e9106bbdc081bb4066b5b8819b1771072dc1cb5072e00072e41cba071981c67072ec1c68071a7729d0a4100dca750488c8881b7f065d81cbb072f01c39071b019ff7b1069f1706c9019f306db1a8b71d0ca41072f419eeb86c74b04c881ba963106db01bb1659d48e8bd12d00072d01cb5071841cb60718c1c64643a08e9cb01cb8072e418741ff0621c1c7357706b06ba419eb0728060728c1af1081b6c344001cb3072d01c60071841c620718c1972072dc1cb8071a1eb419af067b81bad06c9c1ba606ea81a64dca7329041a2d001cb1072c81c3e070fc1cb3071801c6106de41a2f67b065c01a2d1fd1fc072d41bb9070cc1c667bb7ab0684b0067bc1b64067b81bab067ad1067a41baf068c41a32dc86329058b08d40072bc1cb0070f41cb1070f87e8186f535072ccb801982060e01c6e06d9c8063f40072b81caf070f019a70650caac1bf74ec0f814025d090106ba80072b01cad070e41c3b070f01a6556f32e072c01cb107187721c86410cbd41ba577f0668c1cb2001caa072ac1c37070e41c3a7bb067801969072bc1c3f065f5e901ba436ddca7219040072a01ca9070d41c36072a81c37070e01abd6ef1f41f3585072b01bf106ec01c2a77b7c1967075069b539802590d017a106cf01c772801d8c8c11dedc1b3e0bc281af3066f819e2066a01b32069cc8fda210905ebc1a354a4071b01831001ca4072941c31070c81ca6070cc1c34066e4bb81ab91f01ef481ca8072a41c26070e5de1b0658c1a69072ac1af806ce41b7806deee1b292c1063fc45ff06cec8a01b394a216e72a16817ac06cd19881b7c06df81930dca7209059b16c40072801ca1070b41c2e072881c2f070c07b07ace77306ad41ca4072941c3537c701a60dca2109041a3c422068bc18255c1c662e922422377347e06de41ca6071b41977071c00071f81c7f070ac1c2d070b84a19e50bc1ca20728c1c2006bc419b60698c1afb06ccf72190a4157e06cd4480de40071f01c7d070a41c7e
  | 20 => 0x1072fc1d34073841ce20b72f706d9c1c390738c1cb5071e4ec8ea418683aa064a56d0c84bf8aa81cb64ff06ea12951dc71fafeda409041c70001d30074c41cbd074c81ce042cba421090419b7072a41b3c070d81ce0101cec071f81b3d073a81ba5061951d16c40074b81d2f072ec1cbc074c01cbe073e4193516206291f9018a5070d41cbf06e93b2908241429071d2597692c13ac3a347106188e916b818eb2ac1e6001d2b074b01cb9074b41cba072ec3d5fb418bc2418a106ca41ce6072f01d300708ae7fb228106fe58bc1b37141b3612a06ce0bf42d8bf818a10fdc76804a8cbf8bfc4b419307b30e50728c037210410a4062861cf68ac1068ac0072d468721fb52c1fed42190400748c1d24072c01cb1074941cb2072cc4dc1c062a977b072d01d28072d598418b47e50638c48cdb9af01bfa081bb106cbdd067f0bdc19e232a523064a85b0be06805f80074881d23072bc1cb0072c41cb206ce01c2a072cc1d27072901b3906ce8db4a949814893bc19e16b806aedeec18ee0678ccf88a52073b81b6f6f006ae01bea06d6bea95c74b05bc43f6a560106b95bc41a7eda96329041bfd6f2001cfe073fc1cab072b01d20072b41cae104c8a91dd81d220748c1cb0072c81cb466426a269072f41a71065b1cf41b33073a81ced06c3a023d522ca65439041ab3063a41bf406dc48cc192a00ba866040073ec1cfc072a01ca9073f41caa072ac1be312f0682a1773071901d20072b41caf072c4999923754cf81896f8df5133d06ad84f81a321419bc7b30e406da0ea0611006ef99f036a0299e819f4cb95329040072993899f41901ae629aa80073e01cf9072941ca7072a01ab206ac41a60073f01cff3bb06df81b651c0073dc1cf8072901cf9072981ca7068c41cfb072a41cab072b41b3106eb17e40073d81cf7073e01cb00edcb78053ec1c3e072981ab97034f43600f6b9ec86a041e1f06eb0d840073cc1cf4073d41ca20728c7fc5ddaa57a41ca906ed81ab95f906eade0c61475f1001cf2073cc1ca0073d01ca1072881b2706b91aa08f45d84dc1bba1c1cf65e8071d01ca8066a01ab667106addac81ba76a33317403721d41baedc7a07a7f7228106ec93dd7b41ab5ebfdc7a041ba696eb74a040071e41c7a073b81c7b071f1ad81bb406dd81c7e072801ca2061e57800073ac1cec071e01c79073b41c7a071ec1ae9065fc5bd3c4722a1307fc1fe073bc1cf0071b41c6e072841af8065f819ab2f51ff06de418b6071c53a01b3f062e4bd81c7306bb4800531020418692f60739c1bad66b23023106bd87d8882e9fb12c1072e93a08b8fa3710c824163b062e01c72062d000739c1ce8071d01ce9071d81c7736932900fdcb4045a83f729e01071d81cea
  | 21 => 0x11750668f2d950a411bf36a065880076b41dae074e81d3b076bc1d3c074f5fb4186f06a99fb09e82ac1cb4074f81db2074bc1d62070a81aa506c801cf4071f10b08dc1d773fc26657a0708c18ef173070905ec6ced5328ac143677c0b54308050b90d884281070d46850e4a40b001da9076a81d36074dc1dab074e01d39067dc1d630a7072c01d3a076b81d3e6ef073c01c787654219050c41abb00edcb204fd8ff898019a60619d698fc894e906a981be4eca4219041b7173806eec8c01d700fc2730f957306ff0fd85d418e806ff402d508810b542080402d90981135060f82d884201b3c962a050c258b686c1180075fc1da0074b01da1074b81d2f06df41a330c1f418a206f981d30076901d2107488cd41ce66623ea1370f51fa07a2ee07c0620749729fb52c10605ec071e01be647a070ec0075f41d7e074a81d2b075fc1d2c074b41b7b07b341da1073981ca4074b81da206ea81ce4071b01a76073d49a853f43e823606ea41d2307690183f7c1801e0d94da9084ce50d819710659c89c1d6756a06fcd1981cb3072064c938818a35ff2f042bb3c972a07fb684241972da1b040075e41d7a074981d27075ec1d28074a4021d950106fa51981d33069c41cf0067941c7f072801d29073e81cfb2e1a875329041ba32ef073ec8c8183956406fb44eda4219050fc1cb4065801d4842017e023a23c23b001d74075d41d21069072f41cf6073dd2e41caa975da4b0418790b97538047cc0075c41d72073f81cff075cc1d20074841d2c0639c1bc1b6f075d41c79074881cf3073d01cb806df819a53e83bc06dfc8b019c18e806f98e4c19140ec06c2f130ba54f803fb6941091b019f806494fa0192f22a001d6f073f01cfd075c41cff063941b41be043d064981cb62b800a854305694f95384bb46f4037294c1067a878003b290c1b6ca53a04bb1b00fea45040294c941fe42109041ca7c85e42b047e40075981d67073d01d68073d41cf6073ac193106ee09a019018bc06dec1ced061a56b41cf7320072b418bd0739c1c3d3bd06494ccccc8187c063ec98c9f819ee265064d819e0266a87d43b0418f4266549a00075901d65073c41cf2075981cf3073d02e61ce01073b41c3b17706de003ae6141069801aaa06dbc021d9181073f01a205e7075941cf3073901b78075a01ca8070c0187c2e5071b81b6f008654104edc187fdc86549047e83fb21a01643f21da011b700fca8404af0d2c19ed1af067d481f8cb98409048e0021d00c1ed42109045fd4992b09107e01cbf325326965a42b049bc6f94c5d02c11f81f5001d36074dc1ce3073901ce6424071d079c1c752b6070f41cb8072e50e07f81cba1fc47b06eb00074d41d36073881d37073901ce55b7064b01b6a0c8763804be56e81c3b073941cb700b963205c98186e074a018722ff2ab072dc1c7152006ea5ec52983478071c87ec0074c81d33
  | 22 => 0x133d069d8fc98f00076c41e26076b44894e9086812bd075a819b347a27647b001e220788c1daf078901db1076c81c3806fb44801a61076cc1c39070e81c2f237075a57bd2891e419b21e84382755bb23347a6019e12bc2e0001e21078881dae0788c1db0076c42fc1cf9071b818fd0ff0ee3e6075a81d28076901c2e075a12851e09ecafc18b4070dc8d81d6f5b74375ee071dc19b1074dc3d89d02bd598192b47906ff18e61068106a3bc148bc8c08f6106882c1639741a054dd04281064b42b001ea974da2b041bf5235001dfa077ec1da7076a49d43e01be5077f81d7c075f48c01c6f3690bc076802f41da20f62f9fed42090721f50ec1076881cf00768c1da1001df7077e01da5077e41da60769c1c2c0f5063e9d076a01dfc074f818b9066a07841ca5466462073ac1cee0ee070b48070850b57932e60ca4123d1a222b339c87ed2b041c6206eaffb48424117b7bf467098310806d72a0e81a83d21b040077c01df1075f41d7e077c81d7f0768019a1061a43b81cf7077d41da50739c1d37071f81dbc1e4064c90fd4c87945fc19a000dca3304988193247635c9ca081c66071941dba6aa1e71e11ff1bc001dee077bc1d7b077c01d7d075f81bf80ec068b41c2573e074d478d0f46247f86ec781080b06e9072aa1cc8241a873109046007631105058c82817bd1f6001de9077a81d76075e01d791ec107841d6b2fa1bb3fb1a59368ec1102e590601070a4072d06d902d504201b54ca3b0400778c1de4075c41de5075cdad47883841823065d018a50ca7218041ce90779c1d64074a41cb6071c01ba74315247b2065c84074c1ad47e01c38070e431a81f2096850d55ecedc0077841de2075c01d711e41f3073a41cbf5757b4001d6e1e51eb3b67b33b41ec1ed001dbf077801d6c075b41de1075b81d6f070b02f5ac42073981de4074981b3242e43642f1ae4306a54327aa072c07881c351ef070d87940077801d6dedc8729046ab721c824142b1a21b7001dbb076f01dbd075a81d6b062f82e419fa074901d6c075c01d22122066e50a86f109825a8063f44065e54ec0076e81dbb0759c1d68075a41d6a264221062d19f41dbe075ac1dbf074f1ed41c2e072c41c682fd06fc07c01c7306dc0fc01c27072885844941b7f427071bc1c71da86429040076e81d67075a019680b6075b48ac1cff063e90e059c5f40076dc1db8075901d65076e5fd81aed0642108041a230a42108042cc1d6f073f81dba06ca01cfc43e06ba0f066d018755b40890fc12c1f8001db4076d41d61075881db60758c1d6406dfc7d1fc9fcc2c818b7063b81d65076e41d36074dc1be11e9b98da2b072e60864106c941cf900cb987041d21a875429055f4021c84c106cb50981aaf074d4193f
  | 23 => 0x1001e69079a81df6077dc1e6b077e01df90788c59c1dfa079b81deb077ec1dec077f41ca0077fc1db00feca880402e615c106de83852f93a402ea15810699419260be6650b0071ec1e326630ba54180418330b85218041b87070bc19b1065ec1bb7654743b041c70068b81bae6368ec133eda87439041c6b33c62e074e01a33feda309048d41c78842a30b052d019ef066f8ac8ddd2dc0078f81e3f077ac1dec079801ded077b81d26065844f01c296e4077bc1e63077801de1076941a72068f01e2a4a92f9418ec194e42d63c101d3614dd4362b081863078f02bc9f81de40ac2fb26e261001e3d078f81dea077b41de5075901dbf077801de3077841d7b072cc19ed0ea001e3c078f41de9077ac1dec2a32f9076f81dbf07788ed00078ec1e3c077a01deb401c260c1dec071a18a03dcdf8decce86d8ce00194c981067e40078e41e3a0779c1de8077a4cec1b88077a81e3e071c0dc050739cdc42129067a41c71075dc1a60068ac1a24336068a4ce0cf0ce4ce80078e01e39077941de7077a19d41c36065a4ae41da1074fc1de9076e81dbb071947d419ed067dc1da9a843209041cad075b4394eb41a27066da5cf68ac166f266001e35078d81de2078dc1de4077941c6b6f732a070801d2d728075f81d3c077981e3a076dc1db8071b01c6d078801df007188ad019e5072ad1ac9e01d6b067d038dba84310904ea8991db210e882c136b5e0001e32078cc1dbf077801de22e906ff419c1db923f074e41db4076d4c068e41dfd067f419e2072a02f028c2fc1e30060dc0078c41e32076f81dbf078cc1de112f4240f57680fe3f6077881db4075e12e03d803729d014a72be0d2a0ff418ba4e706accea199d7f4ebd68c19e012006ab43901d6e2e306ab0b90e076e83981a373b01ab001e2f078c01dbc076f41e31076f81dbf073dc1bad12d06fe8706bb81e33074dc1de0075d9c881ca44a647a0f159ee03ccf192d83d17f168830e33fc4a7b65c74b041a7f23966506384c90bb0390b001e2d078b81dba076ec1e2f076f4b944ac021d8d01075d41d33078c41de6075cc1c65077e11ed8a422f02e3074801db32e6068cc1df72ea066f01ca2062fc4841d62455c41c27001e2b078b11f85881e30421363236072e40078a81e2b076dc1db8076e8db4fbd9c41dad0c1d213a2067d4fdc4362161001e29078a81db6076dc1e2b076e41bf4127074c41dba078b81dab076b1bf01d704a04744092018bc072dcb9c45f63a136c067d0fd801cc8501007531104cfc4f80078981e27076cc1e28076d41db60876518041ae40e90f206fc048c7ad5e01db60ea070c81d6c2360b94a547c0bb08bec1cf9067904f0193b
  | 24 => 0x41e3e07ac81e3f079806d01c6607ad01eb5079881e64079981a7c0769c1d243e6071a81831001eaf07ac01e3c078f41eb1078f81e3f075dc1ce41ad30a141bb94e207ad01e610798c1e65077d81d7e072841b6e061946e41cec129071a93c4fb86e8196f0659c2ec03b21d416ad5790bb6defded19dee7b61a810739c182e3e3865d21b04007aac1eac078e01e39078e81e3b1a9206076cc1e3c07ac01e2d078f41df2075e81b6aeca87290418600718c19637e80618c1a6a063a89d01a3b4ec3b1276238781d2676a4f56770749c686e7faa2810768078c6e42d7aa1cca41074d82d41c3e2bd075c01c65c74d21b0418631a7061dc6a01c6c061e06a41c25061e81da5001ea607a9c1e33078d01ea8078d81c711a40c1eaa078e01e3a077b41d75060f01a305fd073ec4814981c7a06acc196643c0feb868050a459c2b05a0680007a901ea5078c41ea6078cc1e3408689c4c1e35078981e27071bc19a0077add06fb01bb70fe524526076c4196443a656f81aa467132e2b93fc1285b8067001e3107a941e32078cc685b481e38077a81d7271f8548d4945101af1072841b370fb290c6411e5075f07844945fc007a841ea2078b81e2f07a8c1e30078c4fb01cae06bbc1ea5078c81ea67641f47e707980197457d32423966e1fe001ea2078bc1e30072d94801cbd072dc1cb8072d43ec7cc0079fc1ea007a85ef53fd4841de8065e47f8798d1e4087d81aec2e2001e7e079fc1e2b078b01e2e7bc081e20078852bc1d66187807841e24075e01af4426001e7d079f81e2a078b01e2d072cc1cb27bb07a841ea2072d01cb5079a41e3c1716b7079b07fc2184001e7c079f41e29078a81bf706edc1ea007a841cf006de01d73075dbb29cca41001e28075881e77eca4329043628001e78079e41e25079f01da0079f41d6c079fc192f06ed01b7a0c1e76075c81e73062800079dc1e78078941e260789c1e74074fded41e7b079f01e2c078d81b6e06bcc1d71eca7429047d803b29d417a506183b1d0ca41075c12cc1834001e73079d01e20079d41e220788d1c1ec53cc1e77076f01e78078a07986e8197d0668c1e32072a01c60066901e3f060e41b6606dd41e62075b41e7a1bc1f31e20759c1bbb06fb81ce0060f41833060f81d6f001e72079cc1dff078801e74078841e22285170079d81ab1075e81e770789dec01db9066d13c93d08841d6c76a321a0499828ee5728ec1b96ca3b041e60078fc1b67076b01e76067fc2e0b892e41963001e6e079bc1dfb079c01dfd077f81c39065a83fc616c077fc1df0077c41bb606a8803fb2901325076d01d3c075e839d3b53913bc6a0192d423cb954390419763270bf0fdb96805694af819fb534061841a350ef38015084812fc
  | 25 => 0x41ea707aa818e40739c18ba07bfc19ac061e41bbb0759c007be41efa07a981efb07aa01ea9066e81ef6073ac1c018af07bf41e7b07aac1e7c07ab41eae07abc5066f41f2006ee4032ea5c1072c81e7e0feca98041db9079fc1c2e181bb807590186e0788818a8077e01ce4dbec86a054bc007bd41ef607a881ea307bdc1ea407a95c0739c1b018ab066b81dbd1ff07be41a2f07a9c1ea907aa81eab484e4d165073801d7b0629c1d62060cc8a819b0061b05070e01ce2062d41dac061d01cac072ec1efc1fa076dd4b8187ab9dc86a041878536fb29a81edba729041df3077f4007bc41ef2079f81ef307a801ea1601ce30629c1caa254c01df8079cc1ea307a941ea607a9ce06e9c1cb6072f01d3e074d0187f53807e060bc1cb5061a01eb440191f0628819faedc21090507fe076c9aec1cb6076a05fec2109076ffb1e81d9fec8a041d726a0001eec07bb41e7907bb81e7b079f13db7ec2b041df2079f41e7f07a801ea1075c2e9fb0ac12c1cad001ee907ba81e76079dc1e78079e41be7070c41cf606ea97ec1eee079b01a76075dc1ba9079b81ab4079bc1e71081abb665069a01ab706aa01e6a079c81e70079d01ab5079cc007ba01ee9079d41eea079dc1e78101eec079e81e7c079f82074f01daa07288007b9c1ee8079d01e7507ba41e76079dce079a1e06de81ee4079c01dee079e01e69079a8447d06e9c1e6c079b81ab3079c41e72edc4209058a81abe1c1f09210b4007b941ee6079c81e7307b9c1e74079d4c703841cf107ba41dec079d81e77079e41e7b0fedcb8041eb5074e2e5710ec1071f7b710ca41076901aba06bb43fb6e6015e0151dd8941dc3fb65a01dbfecaa07663b12c13ff001ebd07af81e6a079ac1ebf079b01e6d7fb072bc1aab07b841de5078fc1e6f079801e71079cc7d01d3106df41830071dc1aa80799c1d7f06aa41cb506ab57881a70ec432090418e6dbaec4b04007ae81ebb0799c1e6807af01e69079a86e1754507af81e6b07afc1e3c079b01e3d079b81e70078841da9072b01b79072e1cc01b7a1342683f9edfdcaa041ce60698c1aa4078fc19791f3072b55ac1e610759c1d7107ad81d2d06a9d3901ce5071cc7c01a384e507aa8183a069a18d4fbcbfc1aaba65c73b04ff43807c4ed41aa86b706a901e62dc7310904182a1e85b6001eb607adc1e6307ae01e65079986d1307aec1e68077f41da506dd41c6f06ddc1ea21303f5073cc1d3c0748c1976155a026ba1c0079881e6307adc1e64079941d7d1bf0729c1b74065b87a91a53d81e6b7ba063d8fc41d6e086f41bf8061d41d6c060d01c6c060e86e8007ad94d018654f31e51ff001bf20fe070c03001eb207acc1e3f079801eb4079841e62079b01a81a3c1b0201eb7078d01b71071ac1c6f07684fc41e7e071c818a00c4063c03f41bf1070c32e590a41070b81c76001eb007ac41e3d
  | 26 => 0x41bed06d881eb106fb3b726124106516d7ba22597ca53a04ffccac007db41f6e07be81efb07dbc1efc07bf42d01d6b07bb90079d01eef07bfc1ef007c841f233c3074d81f3306fdc1bb707bc81ef3076fc1ef407bd41be9071e81ef6cb85329041ef612707bdc42600ad073f8007dac1f6c07be01ef907db41efa07bec2c81da9079f13fc1bb807bb01f6f079c81e7307bb41efd07bb81eff07c8419bc079f8d067f81f2806fa7b2e90a4106eb01e7c0ab6ae96dba5a0403710941cba5329041e0207a881bbb06ef41b3207bb41db906b981eef1c1ca906f881ce1001f6607d9c1ef307da0261d820106e901f6a07bdc1ef9181c3807d8dda8c428107cfee8f086c196dba3a04007d841f6207bb81f6307ba528c1ba007bcc1ef5072e9da94c681079ec007cfc1f6007bb01f6107bb81eef06df81ee107bc41ee207bcc1ef56bf073f41e7a06ecc1bb506ed81db13c007cf81f3f07bac1eec07d801eed07bb91c41d29068e819ef07afc1bf207d881b7d07a9c1e6607b801ee147206dc91641e6b06f901f6507ac419f173bedba549041cbd381bb0101efa519541e6e6a9664066f41ba173a421a054ca902c16ab07b941b62001f3a07cec1ee707cf01ee907ba82841ef50f000db962051b036e61e0107a841e3f069c81f3d07ae81eea07aec1a621a83f327307946c07aac036ea401073a5cd13e43fb6a601079dd7ac607af48a92e56f1ac01c6b0c1ee007b841e3207af81ebc06e83b21d524107bec4001f34ec87329041c60dbfec8a041ef8001f3207b841bae079bc1bad07adc1eb9001f3007cc41ebd07af81f3207afc1ee007a901c63068b01eb106f901e7907ac81ee207acc1ee407b9bb729d241edb9549041e3b077c81ea1edca549041e3e101ee80e3b9ca75a06e5f296c1068d49981e6c5b1079a41e6507ac4007ca81f2b07adc1eb807cb01eb907ae81ee7073d41eab06ef81eac07af01ead07af81ee01bb6e9024106cf41baf1c1ba606cb01b7207bbc1affedb8549041e660e597b853a041b283ba073fc1f2206cb8eec1eb1001f2707acc1f2807ad41eb622d63107ae01eba07af01ee1101ee3632edba429058c8007c901f2507ac41eb207c981eb307ad01ac1dec40307ca01ea607ad81ea707ae01eb907ae81ebf0689c1cef075e41ee196ba85a041be367a63e06306f901cbd070b81af9077959901b6c481b26001f2307abc1eb007c901eb107ac81a41cf4079072ec19bb077a88b0e07ad01eb607adc1eb806ee0b06894c0622897f66e706abc506f8df901da8075bc1d6506bb88dc1dab063b41ce6061e418a1071841ee500987340418b295ba83a044b8fa83c21b041de1441ce5501db7001efe07bfc1eab07ab01f2007ab41eae0654a5068bc6070c41bb107c881e6707c8c1ea007ac01ea107ac81eb307ad01df2074a81dac06ef81eef075c81aec73d06ba41cb8069f40365d901076fd84643365fb12c15fb0fed95805f069ec007be81efb
  | 27 => 0x1067d01de1672301881ae0fdca20904207bb03d8e06d341d20064001fea07ddc1fec07de41f7a662078801fb007effb6e10a4163b741a058ee1c681edb7429061c6882c10db750805b00751010479c1bb11e565b841a04007f841fe207db81fe307dc419e5181ee907dcc1f75073d819e9066f5a63ba21a07fa9d0a4107ed36fa9da8163607afc007ef41f6a07efc1f6c07db4bea87429041df106782dd328ac17f5073c01e3e53fa884241db7ea2b061d3a8ac107ebb6fa1da8107eb01eb862f001f6507d981ae0077ac18f47f006ac0413f001fb507ed81fb707d901f650fc07b981cb507af01f6a075941e22181d790fedb880438c1965067d41e60eca2109041d65dbeca7a042e2576dd281001fb207cfc3dc1d3c0658c3b43c03841ab3064f97bc007cf81f3f079a019b4cb87209041df1001fad07eb81f3a07ebc1f3d0f407cd41abe06ca41b65063ac1ef607ad41fb207cbc1f3007ccd6dcbd01a60068fc1f69525ea87549041c2c073bc1fa707da9007dc81faa4e642d0ec079f0a801ab6b75ca4b041af94f60db7538041cbfdb7ea4b0773faa281fea420904007e981e7411ed8c08007e941fa607cc81f3407cd40290848107ea41f396236e607dc01f2c7a107ca81ee507b88007e8c1fa407cc01fa507cc81f3307aac1f3507cdc1f39079941ca5072fc1cb913a076941bfd065f41c21072c41fa107df819ab068d81ebe073e0007e881fa307cbc1f3007e901f3107cc83a41d6d07ba01f23401fa607aa41eaa07cd01f3607ce01cea0669dce01eee077dc1cf706190314197c201be4641ebe241e64075ac1ebd071a5ea01ca407da0029cc4c1072dc1f7f072841caf07acc19a90e207df1b94181a7d794007e801fa107cb41fa207cbc1f300e707ad01f3d076d81d6b069f01f31076dc2f41eb107cec1db8072801aaa07d98b981977141b7e072d43804dbb21d0a41079bc1b9488007df81f7f07cac1fa007cb41f2e0e507ca03dc1ba5076d01d69069e81ee706ae01f2f07cc01f320bb07389384182c0668c1cf70feda8805fa0610307ce81eb107ce01eae06a9c1caa2e3065d01f63edc8429041b7a072c42f04c81a41e6c4ff001f7b07df01f2807df43881dc1f2c07cb41f2f0b80bb06cf81b79065c8007de81f7b07c9c1f7c07ca83841d657303af06ee41ea107cb01f2e07388036ea181073b81f3f07ad01c79681eaa4c1ead4500ba07aac007de01f7907c941f2607de81f280bf42f172501bb707b841e7f07ca41efa07ca81efb07cb02d41b631ae1e922207dd81cae3ab07dcc025d4d01975ca4b04196d06dd02d81ee953807cc41f33072341eb10fecb980524f80749c1eab0b622353693b0ac148298007dcc1f7407c801f2107dd41f2207c8c2e81d710709c1a6f068901ef41c1ebc06ab41f2407bd41ef6076a82c01ba707a801a250b30fedb68044a41a7506dc00372d881069ecbc10b3b72902410659c1901da8060
  | 28 => 0x419fd07bd41e22074c01f39078a41a280db643807fa9c824107e00283a0a0ec1fe80a0f01fe907fa86841ffd063cc1dea0a007c881941f610a0fc1fef068f81eb2079e002e9c94107afc1ea607b841eb907b8c1ee2066cc1a6aedba109041da56fb07cb01fc1f344c28019f807da82a04f800a0dc283807f901fe50a0e41fe607f9c5f8018c850100a3212042c81d6820283907cf0283a07edc1fea07dc7b728ca41064b04c058dfb65ca3b041fef07cf8282d653ba2b04282757c07fc01d680a08c1e01e677be0a0a01925064a7a9d0ca4107adc1f79076f41de1075941ea907d881eb907d941ebb07a841df607b981ee707ba42078301e41f6307ad85c800a0c0283107f80adcfea7a041f363018bf7e200282e0a0bc1fbb07ef01aa7063c0283207cd428330758c037261c107fb01da006da819a3081ff30a0944981efd06ecc283007b7b80749800a0b01aa5081d61068c01e772d700282b0a0b01fb80a0b41fba07eec5c81e7807fb82a01aa424282f07cc81f330a0c01fad07ef41fbf07f81eb81a27067f41dbbba4ca2b0419217731fb077fc2824763ba2b041d7707ce8193807af3a9d95241074f81df507f981f3c07807af403aa1d41079dc4b41ebd07ce41ebfcb7ea2b0418b606d0fd96380767faa2810028230a0901fb007ec81fb316a081f2a07ee04c8e07cb81ffd075c41a64074e41df0071076d41c84a41cc007ebc2824081fc1fb407ed81d38101d30067f000a084282207eb8282307ec01fb10065423041ffa0a0941fa207ec81fb407ed41876073cc1d2e07cedb8c1d77001fff0a0805981d35077b01b41f260c1db1125001ffe07ffc1fab07eb0282007eb41fae16507b983ec282207c941fb007ec81fb407d0a0941ffb06ad41e41f3206b881c81f2f0c1de707b801fe4074e81d20073f81dae074d01deb079ae576e928107aa448c1ac1daf001ffc07ff41fa907ff81fab07eb058c1aad07b38282007df81fae07dfc1fb007ec41fb213906af81ff906acc1aae0a08c9b5cf81dc1f30073f81fa207ee0c841f7006bd81fba06684b067cc1aff567ea6542904032e9c4107013a10607fd52dfaa1c82413fc07befb6e8824107be41ff2001ff707fe01fa407e981fa767cedba219041a2f07fe81ff006b941ffd07bdc6073e01ef807da0007fd81fa207fdc1fa407c982076841cf507be01e6207bd81ea107c80007fd41fa107e8c1fa413b00fedc204407ea01e6007cefb729ca41079f81ef3062941ef406b841f64dcfea6a04007e801d38077f5506f95007bc90b4607bc47001fef07fc01f7c07fc41f7f136074941dbc06e06a801fec06a981ff307e81ffc1ff606b06a07c8c1fab06307c801fad0616c1fed078c81fea424063881cc312f06bc81bed6803b72841001fed07de81fef07df41fea06f881bf206fa01dec06fa41f3207ecc1e300ba7438041f6f077c818e007af111775d4dd0429
  | 29 => 0x41f03a01aa10a1841fa20a18c3ac18310a1d80194c8c1073b63ca2b0428a90028a20a0bc28300a2901b7e077941a6207680d882941f3a07da828340a0d819e00a1cc1dbf063e01a7e0715028a80e4079b839419c00a2881eee07b901a6b0698419fb07df400a28028a10a0b4282e0a288282f0a0c0286607da028c3f5d8c28320a0d02835076b81a01a7a07bac1da707eec1e6b07bb443819c00a1fc28a00a0b0282d0a284282e0a0bc1eb40a20a29028310a0cc283406af41d78076d41df60a1e81d77062cc1fba068fc2a9900287e0a1fc282b0a0b028a00a0b4282e076c41f660a117b1c28a20a28c28300a0c82833068065d840a0f41eb707bac19f407ae41e62081d77761075d81df5079cc606afc1f6e07bf8286407af01daa00287d0a1f8282a0a0ac287f0a0b0282d1e407ac81db007d945e83ac197507e9028a20a0bc28310a0c81f6d078bc1dab1a3065081abe079c83b01d700ed079a800a1f0287d0a0a41db8068b41e300a2801ffe0699819f7079841f3100287b0a0a0287d076b8282d0a0bc197309cf83a41da907dac1ee60a18400a1e8287b0a09c28280a1f028290a0a81eaf07788287f0a0b0282e0a0bc1d73077bc1d7207ed41e6f0a5eca7219041ee407da4283f0028780a1e428250a1e828270a0a06fc3d41f7f0a1f4282a0a0b0282d0a0b81bc2834069d0283606009007ecc1e61075ac283e079941dae0a0ec1e2807c0bf17e07307ea800a1dc28780a09028250a1e428260a09c1f3f07a066d4907af8287b0a1f028290a0ac282c07b9050a0d9fe81eac077b819ed075c01d6f0fea7680419bf0729019803fb294107f881ef5241eb31f1b86ca2b0400a1cc28740a08028210a1d428220a08c6e81c2b07cec1d81ef907b8019b10a1dc1ff50a09428270a0a06c00290c841065a450a0c41a6e00ca32504192a0788419e76419be2b55bd07ba41eaf07e881ef907bc6196e8ec107be81801ee0078d41841f2507ca01f2600286f0a1c41fff069cc2d01da4064c83a16e800a1b8286f07fec287007ff41ffe07aec1ead07ac41c41e6d079b828720a08c1f26068e01e3b068b81f627f1078cc1d61075c01f6a07c8c1f68068e41f245b907607af839c00a1b4286e07fec286f07ff01ffd07a8baa1c86410a1c41d65075901f665b70f80e500ecb87041da0ec872190400a1a4286a07fdc286b07fe01ff91b007407cc6a1f28ac1066981ad30a1b01f700a1b41fea07ff520600a09dfac286e0a09819be0ae3cb075841b34075f8acdcac1d60954ba2b041e33fea7219041e3b07d8036550e01069d42a16c0036595012767a9da8107bb8ae83fb64e016f193db62a07f7284241b62ca1b0400a0f81fec07fb41fee079cc1841f26078f820a507cc8bf81a63064c429c1d7b7ea0a807ce83465078a800a0f4283e07fa81fec07fb41eaa060078f01e3d07a801e7c07fc81f310689c1e2a
  | 30 => 0x10a2a028aa0a2ac49436d8860108192f0ec06ffc28b20a2c000a3d028a20a3d828a423b0bf073bc52317e20a0c81b727f663b852a0428e8b6ca42a06db294a811a20a0c000a3c428f20a1d81ce60a0a828ab1e50028ef0a3c0287c0a1f428f10a1f8287f2360a2c81fff079fc372dce010a3c81ff507fd828a00a28828a30e913607ffc19a706ba87f42820064c428220a08c8bf6ebf12c13bf1e50a09e5b6dce8107694282b0a1c828bc06da01e3e06da81e6c0028eb0a3b028780a1e428ed0a1e8287b2320732108041ee22e30a1ac1dfd0a0f028ee074a4283307fc41ff207090287b0a1b0286d7ef0076313058ac2870065df6e7aa2c106dfc5c819330a0ec5cdaa85ecdf4032909c11780a288dfcdf86b428263a0060dc6f96ac1d2b07fe3b2dd524186b521a041ff7db5e42b041ffa22596db53a065f72d681b53c42b0400a38028e10a1b4286e0a388286f0a1c02832077cc1b7607bf428e40a0a41fe806fe828e50a1c828740a1d8196e067941eec5b6068b4192b0a2c4186c07bc09c481e1075a4287b62b07ae01fb7075e01f3400b4325041c2596d0ec107fbc1cac079b828a407ea0dd41fa797ca43a0418f46e1072a01cadfe43209056ff6e390ec10b832180400a2e428ba0a1a088140c1fe00a1f01e690b412107fae576dce811be0028b70a19c287d07e8428a5131072f800a2d828b70a18c28640a2e028650a1986cc2e41f7e133141fbe0a2ec28680a1a8286c07ea818f00ad07bc01f7a0a1c81ab207f9c28740799960819a91370fc06aec3ec193e067d0186207ee01a028a707ec81ed20a54bd0a2f01ea20028b50a18828630a2dc28650758c1de8076a81c6d07ad01eb50a1ec1c20070c41ee10a0e01eaa06407d8c28730a2982884ac99828a3071b828706200a1c81ca308fb01f7e2ea07dfc4b41ee538f27f401ca50028b40a2d428610a18828640758827c28b80a2e428360a0dc19fd07eac706007ca0906ea01ca4377071fc4a46804b41de90028b30a18c1c3922c077a04b000a2c828b30a0fc28b40a1842d44bc28b60a2dc28340a19028350a19818ec0a907e98286e0c28700a1e04a002e1d4c1079841f2307f881a2707f95207c941f3f0028b00a2c4283d0a0f828b20a0fc286000dcb82041e3b0b207ddc4b028b307edc28b40a0c428610a0c828630a1901bfa3c19a2063a429969418320a1b4e06ee41ea40a1a97e8286c6a819906dc9a07aec1f3d3f113b00ea74504287f07c881c7c00ecb8507a90c82410a1ebaa195241124077801c31177071ec1c760028aa0a2ac28370a0e028ac0a0e4283a079f81d7f0ad127078d8282c0a0b418e406fd428681200931800a2a428aa0a0dc28380a0e58c01c25078d41fb10a2b81f7d57f07ad41f373eb0a1e81c7707dc828773e007dcc484af81eb90db75180436dcc601271b73ca2b041c760028a50a29828320a0cc28a7069ec39c28aa0a0dc2839
  | 31 => 0x428250a4b42826063a01f6c1a2072cc2d01f6a00293b0a4f028e80a3a4293d06fc84f81901f690a2f428be0a4ae1d7a92c10a09069029310a0ec292f7b20029390a4e828e7073c028610a4f82876078c0292906fc000a4e029390a39428e60a4e828e70a3a1d079ac28c1e2d07ee449028200a2e828ea0a2ec28ec0a3b41c7307d981f360e84828650799818bb075b038c4801aa107cb42ac1e7e0a1cc3908b018428f6301cef074f028fe0a3fc9069d828326a31e4203b994e10ac1086b088c6c01e6c0029370a39428e627d0a2ec28bc07bd85901bed0a4cc1f3707bcc1f38076c04070901c250709b73ea1a8112a1ff92c13ed0029350a38828e325cdcfb01f6a6eb5f2a87e42b0535ef0a498292d0a49d40029310a4c828be0a2fc29330a385ac02922073a01f310a1d828f70a38c28e5065a01cea0a3fc8c81cfc229073d01d381c2828073fc1d210766340770780028be0a4c828bf0a3801e630828e513f0749818428eb0a484b8400a4bc28bc0a2f428be0a2fdff41da50659979c3a01d2a07cb828f50a2cbb29d52416ad6246489c66028fe0a0acb00292f0a2f028f0067981ebd070819e43fb2e201dcafe4b072df90ac13e30029290a2d828b907ca028ef681c250a2b0889fdc5f87f01da6dbfea8a041d292be0029270a4a028b40a2d429290a2d828b7078e81dfc07ea03cc5b8292b0a2a428b90a2a828bb0a2f01f3507c942dc283406c8c18aa071f81d3b0ef069c01efc079b428621fb0a3947ac1a028a874292e0a26428ed1c8802076bd03c1ff10a3dc28a206ef828e20708c1c310029260a49c28b30a2d029280a2d428b6072b81f25074882fc28a70a1e0286f0a2dc28a90a2ec28617c18a90a1e41efb15fd01d7c0a1901da33419241690a08c40c1c220a3d81d270a384af01c306e807c81185ca828670a1fc28650a28ae7294a810029240a49520a4a0182607a907d41b6c0028b106ee81f250a3cc18254400a48c28b00a49028b10a2c828a70a2a01e350a28c1ef707c8d307c901bb90a3fcba428fd196fc6cdae800a48429220a2b828af0a48c28b00a2c43b0286706ec828a2078d060a1ccde82e81d260a39c292507ce028b607ed81c3c72307c9c907fc418a43e2141ef61fa3b61b21f52cee1780eeb6e390ac163b821a0428f40818330a29418340a0e41f216ba075e428200a08400a3f828ff0a2ac28ae075d0283c0a09828a00a284506df0584283d28e0028fd0a3f828aa0a3fc28ac0a2b41bf00a1be1e9d8a810a480287e0a2b8287f0a2c01c370a48c1cbf63ba42a0428f028707ff44f81d75fea754905b981d700028a60a3ec28a907687a9084241077b41ac1fe207c984ec28ef07fe428ed7700028a40a3e428a60a29c1bf35af078abb6d95241
  | 32 => 0x1072e028f5068902efaa1086410029a00a684292d0a4b829a20a4ec1f3a0f60a3a429310a1c02e4fec28f307de41caa072c036e54e01072941cad0a3dc00a5f8297f0a4ac292c0a680292d0a4b8286616a0671375829200a4c029210a4c84b81f69071e828ab541aeb076c828ff1a1079f450a1b821753f90a4ec1ca80a4e400a5f4297e0a4a8292b0a5fc292c0a4b43bc4d81f2d635071e49d81e7e0a39828a50a68828ff0a480286d0a6809c028ba07ce01df00a3c0296d0ae077e81d428bb075f87902938333081ca707dddcfd2e028f60a2f828f90790a2f19ede849b01bf60c1eb200297c0a5f8292b6294b726b77fc87ea2b041bf407ac000a5e8297b0a49c29280a5f029290a4a8b841eae0a5801c2b0a3ec1e7d0a5f828a2072d028fc0a4b028fd0a4b81eaf07ca829a13ea06dd9b9828ab0a2b8293506dd01d3d0a2dc28b40b40a5a829200a2e09983a8238aec8e42bc8f870a2e8293806fe42d4c063a0899dcc1c3d0029790a5e829260a5ec29280a38828a00a3ec292b0a3f0292d0a2afb2e952410a4c7b2e902410a29caac28b60fd97680428b7ed975490400a5d029750a48429760a48c292446996dcb5a048c81fba0a5dc1db20a1ec29780a4942927061bc2cc8dc292f0b176ba53a061ae94a81074d09a41bf02370a2c018bf06742a0ae73b521a042b028fa076d01d770638000a5bc29700a3f028fd0a5c428fe0a3fcad81ea20a3c028a00a5cc28b80a1d828f10a48428f20a48c2924009863204793b6dd52410a806da429c19a70a1fc4d428a32ae00ba752042848ac28a60e723007d901bec1f606fac28af00edca30428400a5a8296b0a3dc28f80a5b0296f0a3f028fe079841e62079d4293b0a49cbec29250029690a5a828f60a3dc296b0a3e028f92b006a9c2831135481e3e0a5b428700a5b828eb0a3ec28ec0a3f510f9079a81e3c1620a4a019a316006ad858c1abf0a494d0a49c28ee074d06fc1f6a07dac407cd85b01c730a0f41e6107980293a0c292f0a4b01ef90a1e8287d07ef41ff70f31301b095dba3a0458c9b8287a0029670a5a028f50a5a428f60a3dc1ef36b212016a0a4d41e3c0a0bc39c296c0a0dc1a3a063cc6b42fc1ff50f30b5074d47cc1d37282f000a59829670a3cc29680a3d41fa307dd01dee06f4380a3801e790a5a8296b07d901a6b072f429220a49080a5b6197a92c10a1e41c390a1d81ef50a4ac282f07da028662701afc87ea4b07a1fe92c1079e01a26dc8ea4b05ab597210a81dcfe86a041c2f00293f0a58028ec0a3b429610a3b8a998ec29630a19829640a3c428f3078d81e37079a8293007dbc18eb0a0a46df2dfa92c10a4901eee0a1bc28700a1c89901fb20a70a0d42e400a4f4293e0a3a828eb0a4fc28ed3e607eb81a7b065dc28250a2fc28ef0a38028f10087545041caa073fc1a2f079c419ff0a3e01e706a70a3e821b51b207fec18e7
  | 33 => 0x44901de9075889e81d370a12bf27b201e7327c4a03730a4a4706888292c67d76a7ad079a1d8ae7fb6281362ed875490528128b61790ac1b7d853a0429ab077b82971b6d873a059dc00a5cc29740a5d41cf90a4901ffc47d6a447b063e9d95aac00a79029e50a5c42972060f02975073e81da3069999f9d9000a78c29e40a5c029710a79429720a5ccca802594d4107eb47064a41e21073f029730a59029740a594bfc296307ca81ff706ed52c19a110a3bdea029b76ea4ab074842077805068f01cb506981eb81a702370029e10a788296e0a5c0297132807a80ce01e74071e9ba029630a5936fb2a681441ea026f0a596d97712c162762b0029be0a6fc296b0a780296d0a5b8c9428e6073e029600a5841ff52fb2b026f2b277667d0a2f029670818f30a3f418f266e233068f01a6c0029bd0a6f8296b0a5b5eb19d028e5778070ec28f70a3ec29630029bc0a6f429690a5a829be0a5ac296c32307ad41ca807e9c1ebb2c28e40a5b429e10a4f8296e0a4fc29700a5c8be41df007fa01fa5159892941e3508192351a8c1a360709c1da607dd49076e800a6ec29bc0a5a029bd0a5a8296b3222fb07e981fb40a4f4296d0a4f8296f0a5c41def0a5e1dc4ae41fa42b4edba419041a2367f93b852a0400a6e029b90a59429660a6e829670a5a0bfc29300a6f029210a2fc29690a5a81fef2f573607fc01922063cc1a3a0a5cc1cee67367e0c292b36e2a02f92fb081e6b62e0a4b188850768800a6e429660a59daa93c8be5edccb9ddc292b0029b60a6dc29b80a59429662fd0a0f029672f307bfbb6e61241076b49906265079a01db32a7edca419041d7e08293a0628828f2679460001da70a3b5dbddb800a6c829b30a4fc29b40a588be41f7d3029630a6dcbbc1eb10fedb3804bc49801fbd2610c1e39071dc1ba8edc4219041dae061d400a6bc29b00a4f0293d0a6c4293f2f6068a41f7a072c818f60609c28f8073a429600a4c429322ec07ef01eae063841ce576b669076b5cbc1cf0210e99f074a4072d41a312f06303dc981a3d327067ebfa908641239d97ea4b050f2cf65ca81076801865972ca1b041839edca1090400a6a429aa0a6ac29380a4e4bc19c01a270a2c41ce32e606fd01a3713e0029a80a6a429aa0a4e0bbc2c41fb507388b94307ed81a36068a81a260029a70a6a029340a6a429360a4dcbb81f720728c29ab0a4e029390a4ec293d07ed01ea607ff01dff07dc02964102962210c91f0ba030b0078bc1fb5a87ea4b041cbc072c02fc1cb82000a69429a60a4cc29a70a3f429600c03b6e9410c28ab0a4d50bd7dc1c6a3ff0a3e0186a068981d392e733a6772e60029a30a69029320a4cd9a81f7c0a2ac293406fb82f04e000a68829a3072a028eb0a4cc1cb2
  | 34 => 0x1519fc607fd01eb90a0e429ac0a6c01e2107acc282c0a798f84bcc936c074f42b420658c1ebe0a3eca300d95ec4b04dbc3654860195ba42a0400a8982a270a6cc29b6079f029a80a6a43e41ee60a3d800a8942a260a6c829b30a89c29b40a6d4db01ff707fc13075ec5dc1a8296e0a69c29b70a6a0d881f6d0a0c81f243652ef0a5e0283a399e429320a0cc28f52f00a6981d7c062e81fd209bd9eedf9c193d3bb159ec92f92b60a5f829630a68429661210a59000a8902a250a6c429b20a89829b30a6d029be0a6fc18a40a0e428220a6941dff0a08c1e200a5a41e630a69daf0c881e27077e9fa81e3807fb44bc1ea107b904c0bf428f4078943dc29f40a5841ff92f81310a48448400a88c2a240a6c029b10a89429b20a6ccda9ee428a906844c0a5b0292a0a6d029a50a6d429a63603b92eb07dac28383632ed0a5d829a4074e429307e53642ee07d366062e0193b07ad99e41fb5dbfca8a04297b0c297e0862f62b30a5803f829630a58400a8842a220a6b829b00a6c418e2065ec29a30a690293b07cd829a70a4fcbb429622f06ae6ff0609829600029af0a6c329ff92c10a6d12e329f90ac10029fd0a7f829ab0a7fc29ac0a6b4d9029a20a68c297e0a0c829660a6c8ce81ffe0a4dc29702ae22c2f26737b507f073e98f80254c8410a696e4f10ac1319720a0436e4c6010029f80a7e429a50a69829fa0a69c29a833f0a3c01d6e181fe30a7f029610a6a829ac0a6b8ce028250a1b4296b0a0981d6f14032e91c1079fc1eaf076b81dfe1390a2d81fef13a0a2e65ee90e810a6c4cf2e5f10ec1064b41a680029f40a7d429a10a68829f60a68c18ec0a0a81cf06f00a7e0293d0a69829a806be428690a59c1db70a4a029b10a49429af079f81d24073f829ba074959cc1d990a5d41d220029f30a7d029a00a68429f50a68829a333a064e81fbe073bc1d690a4f028fa074b429a400b9760041fff6605d00a09c80a0802977076f42978075a41ff309cf0a88a85e2e512b076c41cef0e106d0c29734ab0fb064a81d240bf07a941873077c01cf00e8073c400a7c429f20a5f829f30a68029a1338073d01fbc0c29a232e07ff81def07ffc1ea4062064a41de9a87ec4b041de71297bf27f4800a7bc29f00a5f0297d0a7c4297e0a5fccd81fba0759429a00a09829a432c07ff01eee1fe07ff41d66301e777af2a07eb32e7a76ae6ab6e66b0659821a05bbc306cf821bb0a5bc28e61bc6f0077d5c99bc41dbe0029ed0a7b829270a7c9ea01ff96a70029ec0a7b4297a0a7b8297b0a5f029e176c6aa069c99edaa41df30a390296d7230a499e9c00a7ac29ec0a5e029790a7b4297b3320a0f018b9075841fb6073b829340a5f0296d0a5b8ca1cd11f81ff826007aada981ff9
  | 35 => 0x165807e8d3c018f622c381b25066e41f76076d01c292829bf07dbc2a7d0a1b0706dbc1d32071a419260ee075a4207eb19983d42971302a317e223c0a2e8bc08cc1ca72322344ee235239236237002a760a9dc2a230a8902a780a8942a263bd70398ed8b8c2833072d5d8c29fb0a7f01db00a89c2a7b0a8acecc0372d481075e0283507fa174ee0a5bc8a81d6706ecd8fc1b236640639418fe0ac3ed076c93c472304f395d874a053ccdea58b286c1231b3d962a0400a9c42a720a7fc2a730a8802a213b806cad3b818f02260a7a42866076ac2a223ae0a2d01aff06da42a2b076b81c630a5ac3bd8ed70a8b5d874a07b61c8641002a6e0a9bc29fb0a9c029fd0a7f8ed428601e0064078e02a720a7fceac1f7a074c02a750a6d82a740a5bc34b222508eb81e6c37b0bb0758800a7e8293d3784e80758400a9b02a6e0a7ec29fc3b3060c41fa106cbc8858ec2a2106ad41d6f7b7071f8eb0b969d9086412262ae002a6a0a9ac29f70a9b029f90a7e8ec41e340600a5c82a6f0a7f029fe3a70a1d81e3f074b019230829a40a69c192b0a5902dc1ab3078b41d31002a690a9a829f60a9ac29f80a7e4ec1bcc28227c2a6d0a7e8e98bb42074ac2a707a33a9075b01e6706cb1af12b41d3d376002a680a7d42a6a0a7dc29f83af07dec29384e31fd781ff40a1981aee074a836594e01076c82874077c02a25187f81f7c06ca81ce006ac1ec81d32071e4b802e82931db6ea4b044a4afa4ee10a810a59818f3062f42f367b2da81072c088e4f6dca81002a620a98c29ef0a99029f1072a54d82a66074d02a69074d9494db7fb2842411ed0a58818ef0b4062e4292b0a8d82a3800287d06ab800840c290287c06ab400a8f82a3f0a98029ed0a7b8e941ff70a7bc29f337b26d1e6078f0292e37e0029ec0a7b4287207b94287a07bac1ef1002a3c0a8f429ea0a8f829eb0a7b0e8c1db24860a7b42a610a1cc29f13791240fedb5804dec287326a064e4197d078e4193307fd01eee06aa42b0197307798aff69fb12c1077e01cfc077ad89028660a4c41c4182e0798761fb12c1b5d873a0400a8dc2a380a79029e50a8e429e60a79c1fe3076b4d06db81e760a68029e80a7a429eb0a1b829ec0a7b4b077b83fc1d2a00a842604286e064d0197807ffc292600ca84104192d07fb81ee87fb0a0d81aa3065b41eee0a0dcdec03b211410650a1f76e7b22c10a4b029a696ba42a05d0d96218042829081e380a7fc1e350a8881feb0fb0a4cc293200ddc1ae100db952044a0cd7a9ff12c11ec002a2d0a8b82a2f0a6f029bd3743a40c296b0a6f829e236a077e08f0192b065bc6d401d48441078a829a0069e8282e341ea62c1e3006af400a8b029b80a6e42a2d0a6e829bb37207fd81d27641c0717d0a6f429bf0a7841f730a0e0dac2860
  | 36 => 0x428e11bc077b85c99901df206dd82a6d076d84d8fcc00aac82a3f0a9802ab40a988fe41fab075f95fc187707f9c2a3553c3271777a832907ec41d7406dd41afb076d5ff41d7d3f232b32a125002ab10aac82a3e0a8fc2ab30a9802a613f8079a05e54e8197f07c9c29ef06ba01b370a6e42a330a98c2a340a9941ae11429f206abde9c18203266b0075a01b740aa841db47fc3f132a3aa1b82f40829b2079d019291b70aa9800aac02ab20a8fc2a603f706cd8fb4d843f41e7a775077adbe86f86f029ef0aa9478000aabc2ab00a8f02ab10a8f82a3f3f60a8c42a323ec875a54b041dfc33f3a25290fb062cc29ec079e029ef00975240429ec6f7002aac0aab42a390a8e82a3b0a8f108c1e2207c882a2e0a8bc1d2517f07f8428a1077e85d149c00aaac2aac0aab4fc8297b0a8f0fa0fac5841ea9002aaa0aaac2a370aab02a390a8e8fc42a2f0a8c14202802a3b0aabcf9c1b028bf0703ea0a1f028e7076b41ea80a2a051600a2dd9994946cc28b82f8077b4306db41df10669371fa92c1002aa80aaa42a360aaa8fbc2a63078e41d6a6725018b90a8e42aad3e50a5fc28b40bf0a5c0187cd87ea4b041dfe6ab070166078b41fbc002aa60aa9c2a340aaa02a350a8d8fb428bb077f120a8dc2aab3e30a38c5b81e3d0a6801d68670078dc28b20bd0a5f4187a07ab41bc187bb5ca43a0761f90ac14e853d0c5e800aa8c2aa40a8c42aa50a8c82a3307ed82a280a8a4d101e41b290a8d02aa80650a2e01d6566d078d0297c0a1d41dbe0a38028af0a5e86f01ea10778828a1061dc5c83f8ff14f06b05c036a3b9fdc8a0418774e6002aa10aa885dc1dbb076fc1922076f800aa802aa10a8b42a2e0aa882a2f0a8c02a25079ac2a26281eee077d81d8282c0aa942a320a8d02a360620a2d41be60a1a428720c28bd0750a5c01f340a28821d8f0293d07a9028750a5e81efa7eb061e45c028ac0a6e85ac183b32c0a6841d630a68829f2002a2e0a8bcbb428b4122002a7e0a9fc2a2b0a8b02aa00a8b42a2e3e50a8e01d028b307bb01df40a1c02a2f0aa8c2a200a5e01b610a2ec28630a5b89dc59819780a1f09e13e469c29f81b7077858d44ec1b2f0700d9643804db0e8f67b1da81ec7fa4b0400a9e82a7b0a89c2a7c0a8a42a2a0aa802a7f0a8b02a2e0a8c02a730a2a0287d0a59068c29370a1bc2974082a34002a790a9e82a260a89c2a7b0a8a02a290a9b82a7f7e30a6d41bc28ae077bc282506edc2a7e0a8ac2a2d0a2c02a2f0a7842a720a2d819b407f8428a70a1f029631a21690a389a9828a5078f0dc5fdc2a7616f00a740305cdd5894c42a7317917a002a770a9e02a240a8942a790a8982a273be07dc01cb60a7bc1d630a7f029fd1e906d076c42a7c0a8b0ed01fea
  | 37 => 0x43b01cf307c84b1483073c19b83ee002b220ac8c2b240aac42ab24690a8a41e3c43f2f606ec1598ca818f76f4065d41ced002b210ac882aae0aabc2b230aac02ab14680a4d9bac2b41de3070fd6fd084021d0d410ac942aa20aac82ab543d0a7d04dc29a60abb01cb9073b828b60a7a060a1f94b819730a39418f50e9073c159072361fb0ac1d87ea2b041f4728fa419b3b5da83a04207bec1c6e741cec6f806fd0bb4d90bb800abf02afd0aaac2aac473072c8ff82aad42e4265f3072e11bd2a400abec2afc0aaa02aa90abf42aaa0aaad18829c28e60a78c90a88c2aac4386e56ed0a694196d53f0ac07aed872090403b61d410a7dfb5d0ca41073ac3073a01ce9073a97e8cb8f8c1ef6066b41ea5b5da84a0400abd82af70abe02aa50aa990f6a5b5d2c1a964329042aa54313bf06b9c19a906ba41bb907a841e2c07bc94002af30abd02aa20aa8c1cbe071b42a750aaa01dac0a2e01a41ce3eca7209041ce1002af10abc82a7f0abcc2aa00aa850e0293e0a499d0a7e41e2b0aa882af642e0a0e428fe501b7907a881db36bb074c41ce1070a429e80a5fc29e51280a49c1fb2336073dbb61d0a4107bb81b7e46800d8762041ce6638078b03fb5da01342823373082dd006584e1daf800abb42aee0abbc2a7d4344e20a4e81b75202a3642a0a3e81cf2072f4d00c976405af25cf28ac111bf8193e06a92d75d0e81331d74ea2b0400a9d9bbd2d41cbbb6c843a041cb90619c00ab982ae70a9da1ce882c100a210504e802ae90076301041a7c7aa06a89bb5bd400ab882ae30ab902a72429073982ae73ff06eebb72882410e1f290e81069e5bc81a7f002abf0ab802a6e0a9bc2a690a86e20a79c19320a6f41ce0072c81ba9002abe0aafc2a6b0a9b02ae00a9b42a6e4250a3cc1de10a9bc2ae33fb0aaa81ba152206aec93eb0a3801ea9201ebc07dc475e80a6986071b4192a5fb071941c663ef0830a4ac1eac07dfc1e69078f4fe400aafd0901c6b06490fe81ffb3fc079bc00aaf02abd0aaf908c2ae13f9765c21b0429690788bb71d0a41002ab90aae82a660aaec2a680a9a50802abd0aaf82a6b0a9b42a6f3f60a4b428f30a59c1bbf0a1fc1f7a0a5c42926079ac19203f8002ab80aae42a650a9982a6806af018ef0aaf02abd0a1b8292c07a9029af002ab70aae02a640a9942ab90a9982a673fe0aaec2abc0a8e42a6c3f4072b8b999b81dab0a6c4296f0a4ac1fb30a5a4297f06ebc296a0a5b4296c002ab60aadc2a630aae02a663fd0a99c2a380a8e4fcc1f76078901eb4072b400aad42ab60a9882a630aadc2a640a994ff01f23078acc0ab06cec1def0aae82a370a8e0fc81bfb06b941f75db8754904021d50c118ca05e09077f81b6107fec28e0202a71077c0e9c557707fa15e0307cd19bcca41bab0828e8
  | 38 => 0x1101f37081ffa07fe42abf0ab8430ab8800ace02b390ab942b3a0aba11fc2a300a48c2ae947507c94296547707b941f3007bdc00ace02ae40ab942b390ab982ae747e0a9f41fea061b91d02aa317947647207c902ae20ab8400acd82b370ab8c2b380ab942ae647d07fd5b8060a4842ae70aae02ab9473074b419ae079b0352307bd4186d081d3b0acd169d6ac2abc0767f3739002b350acd82ae20acdc2ae547c079982abd0a9f81e6f0aadc2ab8472079942abb5e43aa3e006f8c1ba0002b340acd42ae10ab882ae40a3fc1bae0709830a8f02b390709c20779c29e27f2061b1fb99ac2a28002b330acd02b350ab8d1e829a00a9f01e6d47037806f841b7e06ec5bc9ec9db5fb4292d7f10a4b800acc82b330aafc2b340ab891e41bac0a3f5ad02a7b0a8e81e6c0ab8c2ab40aad51bc293f76376f079a01c81ef1063b9fb1fc01de537706f801b7d06ec0ef54cd4d54d1dd54d978400acc42b320aaf82abf0accc2ae00ab851e01d6f075c028fc57c0a19c1f7e0a5e02ae20acd82ab30ab8c2ab40ab951b828a40a1e4293e00864210568c28235a15a5067cc28ae0a29419660aad81d6b07c901c28063b1d841eef002b2f0acc02abc0acc42abe0aafd1d8707b0bb101e320ab802b3446c08286507df0297c0a089690287707fc02941f2d4ba0709c2a29066b81d6f0a6b000acb82b2f0aaec2abc0aaf81d6c075b41e82b330aac028a10708428640a2b02fc2821082a280f147c0a3cc00acb42b2e0aaf11d1bdc1d6d0aaf82b321640a6a82fc00acb02b2d0aae42aba0acb82abb0aaf11cc1d6b7f9078bc1e02a34079982abd0acc42aae0ab851a4287f0a188010840815765a107ff959c2af7066a8b8028e40ee06ee41f290a8941e680708dbd41c696fb1624a3066d01cfb0bd2e6066d41bb30a6d96883f72560106ff419b90b72eb4300b82e80b9002b290aca82ab60aadc2b2b0aae02ab94700a4f82d41d4ee41e630aae82b2e0aaf91982af506c65bcc607ae81deb1600a88029fded87329041ef46fc4a153c07c981bb62f5079944096071b8197b065e400ac9c2b280aad02b290aad82ab746e5624fc53c563065e42aa946423f064e41cfa964ca3b055814f42968073e1ca419800aacc2b270aad42c42d95881bf80a7b400ac902b250aac42ab20ac982ab30aad11ad78909056ee0b00a4e41de6071881d640a8b02b290aad82ab94610a6a84ec2af00a7e01cbd073c828ba0a7b030798447270610829ae065d9bf82d42a226fc301cf7333341f2207ac4e066e4fbd0626073d01cf5002b230ac902ab10ac942ab20aacd1a81bf5073b97842bc4e829386fe0aa942ab8460531065d828e8332
  | 39 => 0x41eeb061c42a3d0ab842973142b790aaf82b7a0abdc2af80a88c1ea6edb8439041ee10a68429e806ec82ae907cfc28af06f07bcc2ae8654d800adcc2b740ac802b210add42b220ac8c1f6e0a5cc1f2b0ac9029aa0aca01869edba4390429aa06ad01f3b6b407d902a200a5f828e51be07c8c1eef06e911bc1e6c0ab9818bd262002b710adc82aff0adcc2b200ac852e04dc7852c50802f42b750ac882b760a6a02b264ae1c1e744210a6a41ab3081f630a7fc19a207c881ba107da429e50a8e41c343ed4b05b50adb91f819a0002b700adc42afd0adc82aff0ac80293b079cc20a9dc2af20ac882af30ac9029a70ac981b260a0c167be0a6a02af60a4e41f620abe12a800adbc2b700abf02afd0adc42afe0abfd2d8293a061a01bac079c82ab807aa42b200abc42af20a6992b028b706c941f6d07e8c29a70a9f0197842000dca470518bb7290e41060a01f3f06da81f363ff4ac06ee01864061b82063edfec2aee07fa90f41fe90aab95ad18d88d081ff9ca800adb02b6d0abe42afc0a4dc2b710abb82aef06c8829a5065d429fa06da418a4060c02aaa07cdc2af20abd018a30a990186e07dcc186f07cf000adac2b6c0abe02b6d0abe82afb079b82dc3ddd0abf020a6816f428a15ba7ab002b6a0adac2af70adb02afa4b10a4d41e6d1780abec2b6f0abb02aed4a7282b36196981805078ad1066f03075bc282b5e707da16edea81d610abc1ea576340aa874a20b0400ada02b690abd42b6a0abe12bc18fe0b4102af90adb42aea0abad2942af05029f60abb81d3f0a8f8282800db964041f65002b660ad9c2af30abd02b680abd42af64ad3002d950c10a4c01e6806fac1e7f0abd82b6a4a207d8c2b6b0a5c81d3c06efc1e7b07cdc1f24101eee077dc2971070ad7881939ea842090549819b506fc81976062dad9328ec12000ad882b630abbc2b640abc92a4292d0abcd1fc296f0759c19b75bf32f7a2079dde841e796e4066d1dcc00ad842b620abb82aef0ad8c2af14a80a4b0907990fc42aaa079ec2af20ad982ae30ab911f8296e0acb41aeb202a391c1f3f074e01bbb066e41e7707ccc29eb0819b63a632e06fbd5f81bac0a8a4fb01c347e0071e41e71720061e418b70a106bb94bc00ad802b610abb42b620abbc2af04a70a4f81e710aaa41e7a0ad942ae20ab8d1f4296d0a7b81d37061e01e700d9dfaa10ca4152957406fb5bf01baa3ea062d41f2f07af81d41b7807f002b3e0acfc2aeb0abb02b600abb92942a260a4c8283c0a5ac1e780ab851ec1eab57bea87439041f2806fac1ebc062bd3fff728c241002b3c0aba02ae90abac40a498292f07b9400ace82b3b0ab9c2b3c0aba92842ae3061c4fa82aeb477066c81d3107ce01ffb1000ace42b3a0ab982ae70acec2ae9070ac1e3c0a490fa42aea0aaec2abc
  | 40 => 0x17bd0aaa5fe82aa8002baa0aeb02b3a3363ef063d50d908cd8028bf42c002ba90aea82b360acdc2bab0ace55f828ed0a9c428bc5c29a80a6a41fa50abb82b7007bd02b3a0acb0187f071ac2b6752f5222e20aa8860ad8c18f4301c7d074e829ec3eb071f050a5f823ec076803a41a2e3ff06d8842e10c2aa607385ee82b240a9d02ba40aebdeedfe000aea02ba90acd42b360aea82b370ace02a700abe81fe70ace42b3a0acf01c6a2e10769050ad88d88c9028be5be12a06d8400acd42ba907dd428ba0a9f41b340a9c95d439cec0fb4dd81b330ade000ae9c2b340acd81f712ff6303e10addc1b32002ba50ae982b320accc2ba70acd428b80a5e429f20aea82b270aca02a380a3b4287c0a1f428a852d0a1f82b763fb1270a6d41b310a8dded8f80fac1f7306f9028e32fe76c06ed839400ae902ba50acc42b340a9f428e80aea41c6752a07ca82a7e0a1dc287b0a2e94b0fc81eae0a8d81bb607c8400ae8c2ba40acc02b310ae942b320accc3bd30a4bc2ba70acd02ba80acd42b370ace02b39282b620a3d8287f0a5b02a730778870a6e02a7a0adbdddc2b72242a690829392028e74fc0acf54a4af02a7d0a9f000ae882b2f0acc02ba40acc42b32079f819b40a6882ae70ada42ba80a3d41ce80a1f81de1073b029b70adb829e6075c01ce9073802075ac1cf00a6f01ced527721002ba10ae882ba30acc02b315760a394029cc8c15b45260a9e96d42b220a5d418eb0cae019f6fea732905d3e20a9f0296f5b60a784bf5e88ed400adf82ba00acb8ca93dc18e942a3f73340a2cd1b000adf42b2a0acac2b7f0acb02b2d57907cb81efa078f8407e882b3253b0a3c01fa3076f028b80a6c83801e770abc42a7106ebc18e808296a0758ddc41d65067cc9a41c34070f000acb01cb80a6ffb6e8ca41067c000ade82b7b0ac9c2b280aca42b2a4f10a4cc297a0a0ec2b660ab881b7e0a4c13ac1f664a80a9c42a70002b790ade82b260adec2b280aca429770e5242925082b7e0acac2b2d0acbc2a2707f981f230a5881f2a07bd94dc70bc47606eac00ade02b790ac9820ee0e40ab842aa00adf419a90a8981ea906ed8186e0a9801f29079c9cbdae948000addc2b780ac902b250ade42b260ac9c2b3106f8418e20ed0e31c29230adf02af90aca42afa0acac2b2d07ad02a2507bcc1ee20a68c296007d942b350ada054730c1f304ff08fb41f622f007b94fb0fbc28ac0a980fc000add82b770ac8c2b240ade02b250ac982b30067d838860a488186f071ec282a0aafc2b7b0abe02b280abe42b2a0a8901ea7063f41ee153406ed029a207ce41f6406ed42a6a0acd02b6707cbc1ef506e9cfb01baf0b62e22300a1dc00add42b760ac882b230ac902b25
  | 41 => 0x4207780ffdfb1fec1db40aac02a360afbc181f110b000afa02be90add42b760afa82b770ade02ba20ae8c1e260a7f81cbab965429042bec0ada42b790adec29fe0a7f029ff0a4e828ba6600778c29ac3be0a4b42be10ae942bed0a6cceb10a82371782ae90a8d0fbc1db2002b750add90a02b7b3fb3ac076c400af942be60adc82b730af9c2b740add54b04c41d41b42bb606fe42ae10afa82b670addc2b790aded48828bd0af802ab906fb029ae0699029fa37a1a83683f007ac429ba0ab9f67aa1a813b3072f0e8c2bea0a6c0e90ea42a6f63b069cce988ec00af8c2be40adc02b710af942b720adcccd44bc1cc296f06b0add02be80add42b770ade02b7907efc29f906c9429ac3fb0616d50adb42bbb0adf42be92c60acd4bf02abc071d01bf50aec01f600aecc2102a7b62e078950c55b82a750aaf400af882be30adc02be40adc42b72529078814e41ca50af982aea0af9c2b774ff43007af18981de90a9d02a320aaf02ab50f14b10ab83b218ca410a58400af802be10adb42be20adbc2b705270a4f81ca312c5370aeec2ae80af953f58906fc1eba082aba077a028b30a9d028f6002bbf0af802b6c0adb82b6f1a256a0a3ec2be30ad842b740a8bc29a40aac82a744ae1000aef82bbf0adac2b6c0af802b6d0adb94942b78344a81b8296a5b706653536a0af882b6f0af8c2b600adcd3ecdccee01fba0a7d108c1b200aac8edcfd82a2b7050aa98293c3ae0a68c40a9cc1cf53ed56462207ef02b320aadc1c6f865a73b041dff4ac0a8b42a75ec864290400aad441c1ca1002bba0aeec2b670ada02bbc0ada42b6a5213e23b40aa882b2f3aa0ab882b6b0aefc2b6c0adbd3dc1da50aae043b3067c01d73068b02a6407c0a5b5d90fa5ee830aad01ca0076b42936141ca4201ef7002bb90aee82b660ad9c2bbb0ada02b690610adcc4941a42ae10aef82b6b0adb81d7206bec1b3c06fcd70aa84920db8f84eccff82aad3b20a8982ab33a9b6ca74a041c7e1029340768fa9cc42410aad41a29076a9ecfaa58ca4107281ed8407bcc00aed42bb60ad882bb70a4cc1a280acdc2b6706898297a075b9ec41da57b507693aa590a4107bc773faa681002bb20aeccaac1882b630718cbac00aec42bb20acf82bb30ad802b614f80ac8c2b6b0aed42b620aed82b330ad98ba81b340aaa81be31a3071d02aab76807cb92dc2a640a2902a691350a98c2a660a39c2a673f8d9ec86a048d800aebc2bb00acf42bb10acfc1ced4210ace42ba70adf428e20a9dc29ae0a6bc2b760758029f20aed42ba053a0728828a700764330401d0c4810a6882aa70769043ef3f00cdc82979329536421a05ecc2aa8002bab0aeb02bad0ace82b3b4f20aacc2bb04e80eb0728deb81a2a0a9fc2aa7
  | 42 => 0x10b0882bae0b08c2bb00aec55a0f5780a8e14f829ec7670a8e529819a40a4d93c128c00b0802c210aeb41f3107cc02ba20ae8dbd019e20aeac1c360aea42ba8002bff0b0802bac0aeb42c210aeb82baf0aa941ee00ae813a029fe0acac19b50ada02ba20a0cd0881a3507cd56d42b72062e82a3573a067841a280a1b002e5d401070d01bfb06389aa02ba60ae9c2ba90a2813b81c3b07fe08882c41a2e002bfd0aff82baa0aeac2bff0aeb02bad1731692c8082b7f0aebc2ba00aec42bb30a2f429e80aedc2b7e0a7982ba20a8a828be0ae902ba507fa42ba65370ae9c1fef0aea01b79002bfc0aff42ba90aea82bfe0aeac2bac5631680ac2870ac8c2bae0aec02bb20a79c2af40aed829e50a8a419b2085c81fe90e207e993916c829f053d53e07ea4193d07eed4fc00afec2bfc0aea02ba90aff42baa0aead5c8292e0a7982bb6082bff0ad902bac0ab8c29ef07f902a7007cc829360bf0aa07cc02b6f33407ecc1df23e80adb81a7007cac1f2c002bfa0afec2ba70aff02ba90aea95c429e50abc82bb50aff82bab0a89c1ced0a9bc18790d3d823332660bc07ee400afe42bfa0afec2ba80aea55801fb15700aed02af20aff42b625360a9b82b6c07ca41df05a10adb42ab8002bf80afe42ba60afe82ba807ffc1faf063c4292b0ab982ab7063e82b610aea429f00abbc2b6c07bc802a10c4107ea019b707ed94d898c88c2b6a002bf60afdc2ba30ae902bf80ae942ba653d1620a6102bfa0abf82ba80aea82bab0aeb14cc1ef2062b82a6b0a6fd3a420aec56b16ad4881f200aaf8fe47d42879063b02ab50aaf41c2d0ada93c81fe1425065ad3ac00ae882ba30afdc19abb965439042bb10ae982bae0aaf01e6f06cbcfdc1b35002bf30afd02ba00afd42ba20ae8c413f0a30a5fc2bf70ae902ba50ae9c2ba907ad01eb53f60096532042bf90aee42b3d27400edba704ca81aa6367075e000afc02bf10adf42b7e0afc82b7f0ae814dc1e0713c0a00a5f05982b720ae882ba40ae942ba60769829a907aa41dc28b106cc829b90aae13b5be82a3d072c82baa07ef040a5b829b50c2a2f53e0aaa05d04cc29b61e2072842a2a4f6532342927a87ec2b041814841a3b075f400afb82bef0adec2ae7076f82b7f0ae806f08bc1da7561076a95ec00afb42bee0ade82b7b078ac1fe80a8e9aac2aeb076e02b7f081da60ab981de022e1bb076a95801dbe57a0a4ac1da9002b7b5330aee43658c60112e0a8a86f41c7c0a4a53c54b41d7a702922002bea0addc2bec0ade42b7a07213607a0a5d880adf02b7e0adfc2ba007f982bb10a4b429b706cb029b30aa881a13981db4077e8e981daa069cce9c6074a025750f93ff076d400afa42bea0add82beb0ade02b790a3f02bee0a2f02ae30a6f81934
  | 43 => 0x10a6902a690798460b1802bee0aefc2bf00b0882ba80ada480669c2c6343f081fff0a3982b700adb400b0ec2c3c0afa02be90b0f42bea0afad688c079e42b610b0fc287a0ad8c2bed0aef82bef0afc02bf10a5bd2a02c211028e30a3a829700a9b428640adb02b700abfc2b750a2d42be152707adcb8d5f024ff5330adac19f30ade82b390a8f429bb2e907aec1ea306d88dec1eba5210b0ac292937906ea42be53310a189bd01bab3780a1fcddc00b0e82c3b0af9c2be80b0f02be90afa828790ad882bec0afb82bef0a3a42b750addd7a82c2aba3c42b053e000b0e02c390af942c3a0af9c2be857f242b3e0a9b41a340a3801b700acfc2bea0aeec2bec0afb92942bfe0a9a8192957e0abe828b20a7c829ea57906df02a3a3200a8e42b730a2bc28ac002c370b0e02be40af942c390af982be7201ef80aee01e751829350a991bdc2c3b07dc42be80afa42bba0afac2bed0aff41e3c6f80b0f9a9c3063c828e10a28428604aa0a1910e82bbd063d03f6e1a010a2f828ef0a2c82a680a2ccda829f4002c350b0d82be30b0dc2be457c182bef0a8cc2bb60acf01f6f0afec18a36a522707398adc28bf0a0f94eddc01a65067d420a98c1b6d07d9d5e000b0d02c350af842c360af8c2be4063082c380aed82be60aedc2be80afa82aa90a3d01bb00a7b82bba0a0982af60aef15b800b0cc2c340af802be10af882be3102bb40a0b41b3e0ace81f6d0aed42bb60afe41b3f0a795a8c306d80287d502bb80aef42bba0a58000b0c82c330aefc2be00b0d0307bcc2bb30a4c01e700ace41f6c0aed42bf8062801ee800b9870050d02beb2b3067cda841c670a4c419730aef0293e0aeec00b0c02c310aef42bbe0aefc2be017c0e0795082be10aec82bb30a7ec2bb136927c0a8f52951d428220aed42bb60aee03b42bb70aee42bbb5a90aee800b0bc2c300aef02bbd0b0c42bbe0aefd5d8e85d6940c2c330ade02bb10aec95b029fa0aa902be92b1073802bb00aee42ba2067c41c654dae419715a607fe828366290aee020789819b207aa13f02964002c2e0b0bc2bbb0aef02bbe079b02b740aebcac02b770ade82ba1074841f3e07cf0182c0c1e33002c2d0b0b82bba0aeec2c2f0aef02bbd57456d1790a6e5b6120b0c42b760aebc2bbf0aec02be10af8c29f80aa882be72af072f82b730ae8029f60a8e819e30ade419ef0e7074801c630acb828515a422c3c1fff07fd4e341e32061c020aed81869061a90e02c270a58c2a6247b061b82a27002c2c0aee42bba0aeec2bbc079a81ebd0aeb41cfe0a9841ee2073fc2bf80097432041c280db9438041f2722f0c2b7e07bd0292c0d65318042c27002c2a56f115948c2e7290e81b93ca2b041838166002c270aed55b0c6508281319740a05582e5328ac10ba162002c21
  | 44 => 0x42ba506fac1f2b0b1c48b82ba10aea02b384ef0b19028ec07af02bb10a3b81ebd0a9d8207afc283e0a7acaec2baf002c730b0802c750b0896e8191d942c250b09d3802c390a0d9c694dd5ac2ba30aec800b1c82c730affc2c210630ade020c2b7a0afd42c3807ca428fc0a5f829720a1ec28bc0b1b42bf807c941ce06c00b1c42c720b1cc2c200620acfcc082b790b0dc2ba20659c28fb0a1e829710a5f41cbf0ad95a7a80abfc283f002c700b1c42bfd0aff82c720affc2c205b706154c34296e0a9f41cf60addc2c750afcc2c36062f8b0ae85b0adcc036e18810a3e428b90a1e32e1d0e410a5b83fb61a010a0e02a6162b07fd82a79102afb0ac942c3e0ad8c2b340a0817d43072b0283b07fa82afd0a0f41fec071fd6bc297a56a066d029ff23557395d873a0400b1ac2c6c0afe02bf90b1b42bfa0afed6c9c0ad8c60b0a02b720aff42bff0b0842c31062e42b7c582c265336c29785ac0a98c29fd2770a8941ff80acb4282a5ad5ae066b000b1a82c6b0afdc2bf80b1b02bf90afe96c5b0a3f82b380adc050aff02bed0aff82c204b70b0c02af80a9d82b7b542975682c3b0a2d028730aca428350acb028f05665625b01028710a98820760b0941c09d96b019ab002c690b1a82bf70b1ad6c02a610a0dc1ca80aec9698283907fa15b56b96925f710e81002c670b1a180afc42b3f07f902b6e062d42935071e41b66002bf30afd02c680afd42bf607aec2b7a0afe02bfa0aff02b2e0a5c42b2a0ac9400b1942c660afc82bf30b19c2bf40afd56b160aad829f907a8c20a6b5c94a0b1a42c6a0afdc2bf90afec29794b20b0ac2ab70aca42a7a7260aae4297a0abcc1aba06fec29650a6e82926079a42ab00aa8cfac2af70ae813ad1b83ac1c250a6d418770acb41d7d074e000b1902c650afc42bf20b1982bf30afd16ad50a2c81fba07a8829ac2429630adac2c690afd82bf80afe92c42c2a00dba80041da90a9e02b3726c0a9bd39c014c84010b0cc2a640788860a3a8307fe42a740abfc286b2c1b7a0a9f08a56a01b660adf429bb77a95da73a042a24567002c600b1842bed0afb82c620afbc2bf00a9f82b71067d01e7e07ed82bf10b1942bf20afd02bf50afd82b240ab8428e85fa06edc28ba07fdc2afd06d9028670afa82064c41b780a3bc1ee206cfd3c4292e002c3f0b1802bec0afb42c610afb82bef5a6417e01e7d076a02b660afc42bf30afd15f12b02c250ab8028f546e0a7c42c220a6f81ee15653a800c4213055d15c000b0f42c3e0afa82beb0b0fc2bec0afb5690e0a2ac29a50ad902bee0b1882bef0afc55e92a82c230768c28200ab8428e70afe42a6f0a9ec2bfb3667f95f73201bf0adbcbcd58c1e66002c3c0b0f42be90afa82c3e0afb0d0ae881efd0aef41e7a2c293a
  | 45 => 0x42c380b2b42c3b5f207c0a5b029f32420b2bc2cb00b0f42c3f0a6fd3e01e780a8802cb20abfc2be60a7802b3d07abd0c400b2a82cab0b0dc2cac0b0e42c3a5f107b6c5202cae0aec42caf0b0f02c3e0b18029be4f70b1c02cb10abf42afe0ab9029bf0acb81c690ace0296b06bfc1eae0a6a82af54e5130430dbaec2b041d6106ca02c6706db02b7decb7429042ba40aee8df56b96e8fc6dcf086c1002ca60b29c2c330b0d02ca80b0d42c365ed0770a3d01ffc1029a50b2a82bad0b2ac2c3b4f30b1b01dec0b2b42afa0b1a42ab20adf4297f0b1dc187a079984b01a81d3e0a4b82c640a0f42ab85ec06ef828afb73c42b0419f10ab8c1f2737b73e37cdb7e42b042bb63ed5aa002ca30b2902c300b0c42ca50b0c82c335ea0740aea429eb0aac143cb0a6882baa0b0d42c260b0dc2c394f00b1a418f10aec10282c24082bb70b1802ab50aed15ac28ac0a4b57901b1bf82a350a8f42b652ff002ca20b28c2c2f0b2917a41cc6082ba90b0d02c364ef067b81bf95e80a3e82865065cc2a345e306f981a41aa2002ca10b2882c2e0b28c2c300b0c57a01c85082ca50aea02ba90b0cc2c350b0d96f829b54ee0aec81bf833763a0a8cc28f90a6d82bb4065d1788293006fbc1a028a407c81594ba02bbb07c84286b0b09c2a2107ba81efd07bfc1eec3c00b2802ca10b0b42ca20b0bc2c305e7071102ba60b29028bf0aea02c320b08c2c340b0d42c360a6d13b42c66067b02bb10a3e028630a6d42bb30ad9030a4bc28a33730aee820b0981efc56c3f03283345e138cb819c1efe3e05785640a8802c7b3be07c80ed41eff56606fb8dd9ce4ef4cc4ef02c2a0a39028a706fc000b1fc2ca00b0b42ca10b0b82c2f5e60afdc2ca30ae9d6f01ee70aef01ee80a9d01eea2ec0a1a400b1f82c7f0b0b02ca00b0b42c2e5e506ed82ca20ae982c335bb0afd8bbc2bbb07b981a3e07b9c2a7307ba509800b1f42c7e0b0a82c2b0b1fc2c2c06e0a2a81ff30a9a02c2f0b0c42c630db86380419c29260a3d028a5065082bf407b9000b0a02c7d0b0a82c2b5e206c0b0b42c2f0b0c53a0283e0acf4b9578400b1e82c7b0b0a0a8c2c7f0a5cc2aa6002c790b1e82c260b1ec2c280b0a57801a82b670adfc2aa6285182c2b0aff02c2d0b0bd3982c3f0a7b040a29828e30a5e429230640adf02bff0ac9c2c210adbc2c22082b710a6902b3806ee82b3b06ed16fc307f0a1996ec19ba002b3f3988000b1e02c795be0680adbc28d3f53902c320a0002c760b1dc2c780aad02ba70b09d8c11479002c750b0882c230b1dc1982b3d0a9a42c3b07ba880ae9800b1d02c750b0842c220b1d82c230b0916ec1943102b7a0a6f02c780adf02c260afdc2c280b0a42c2a4e1
  | 46 => 0x42ce30b1bc2ce40b1c42c726290b35c20b3982be90b39c2c640b1dc29f652f064c02aad0acbd7c429b90aa9c29f70aeed20a7ac1f240a3c02b7706f841e3d0a8fc9982c7c2b4075cc2a760a8857a029fe0ff07ef03d02c346390b0bd8901ce10a7e57d1fbc1e7006cb800b3842ce20b1b82c6f0b38c2c700b1c58a02c964143c30b3942be80b3982c730b1d42c760b1dc2ca70aab01e730abb02b2e0abd82a370a8d82a6728032e1cc10b2b02a7e0ae881cab0b28c2c7f07dec29fc0b2bc2a740acd02bb70a8842a390a8882a3b0aea0d0aa9029eb0add46060b02a7766d079b82b776335f55f25f45f3071cc2b65002cbf0b3802c6c0b1b42ce10b1b82c6f62650372e06010abf02bef0b28cd44c0b3882be50b38c2c700b1c82c730b1d02aa90aba42b2b00ba812041f2e0ae842ca00abcbb2e9ca410a8c82a310a9882ca80b1ec2bee3b10a7e02cab5e20b38c2b300aec02bb30a7f42a350a7f82a200a8dd6f02ba4102aa04e052c0a79d7ca1690c6815ed07a99ba42bb700a831104dcd5e000b2e8e079e41ea30ac982bb507a9000b2e02cb90b1942c660b2e82c670b1a17fc2a4d0a49cc2c6082cbc0aefc2cbd0b1a82c6c0b1b42c6e0aa8c1e6a0abb4292d0a8f82ca40a9d82b7a0b1dc1f730a7d02ca70a9b02b2c0aebc2a310a8cc2ba0156dc2b6d0a9bc18360adbd9802b680a9a97e400b2dc2cb80b1902c650b2e42c660b19d7f82a0c0b1c429262850b2ec2bbe07fc42cbc0b1a42c6b0b1b02c6d0a7ac2c7d064942aa20acf41e690ac91c9c2aec0a4b02a3d0b28c2b790a7b01ce92a907dc829f307a9428345bd0a9ac2bae0a9e829e45ee0a9b42b7f102b6c00b86450418220a9b41834cb84329059882b6c0acfd8a02b65077b81c685e75e9002cb40b2d42c620adf02cb80aef02c3607a942a790a8d42a320a8d02bb2002cb30b2d02c600b1842cb50b1882c635fa0a4202bee0a5e83fb6ea011850b18c2cb70b1902c660b1e02aff00a7431042ae60a6b429a40a6b02a6c0ade42aa30a6f024b33340a9859ac2aef002cb00b2c42c3d0b0f850b2d42c320a9ec2afd0a6b029ab0ad882b780acf01cef0ad8c29ee0ad8000b2bc2cb00b0f028044b20aed818fd0a9e8cc42f800b2b82caf0b0ec2cb00b0f42c3e0c20b2cc2c600b1882c630b1902ab90a7902b700a6841b710afa42a25002cad0b2b82c3a0b0ec2caf0b0f02c3d07e082cb10b2c82c3f0b1842c620b18c2c730a9a82ab806e942a6c0a9b41bef0aaec2a240a6e429250a6982be80aef82be10a6942cb4002cac0b2b42c390b0e82cae0b0ec2c3c5f307d0a7d022830b2c02bb30b2c42c3e0b1802c610b1881a82cb30ac802b215300aae02b3a0ae8c29a50b1f428fa0a0881df2079b01c029343740af9c2a250a4ec1be42737e406c0a9bd6c800b2ac2cac
  | 47 => 0x14bf0a98c2b3306ee4de51e800b3d42cf60b2882ca30b3dc2ca40b2958f03981a9507fc420b3e42ca60b3e82ca70b2a42caa0b2ad5882ab207a9c2b200ad898902cb40accc2c260adc41fb06af0aee42b73076bc29f70add5db82cfc105ec2a6507afdd0ae842be9478477002cf40b3d42ca10b2882ca30e5069102cf80b3e42c760b2e81ea60aef02a2007ebc20b3802a37076b82b380aeac1eba0acd82a210acd41ebd0aaac2aa8002cf30b3d02ca00b2842ca20b28d8e83901a130aaa42bfa0b3e02ca85600b2e419610aac02abe6220a8802bea0a1c01d25078bc1ea417974a321a0400b3c42cf20b1f82cf30b2802ca10e20662420afe02ca30b2942ca70b2dc193f0aaf02b770abf02b7b201ce30a8bc2aa10afa81db33c29fe0a2ac2c7b1400b3c02cf10b1f42c7e0b3c82c7f0b2818dc384195007b8480afdc2bf80b3d42ca50a8914f42cb6064f82abb5ff061ac293e0a98c2a250aa8029fc0afa429fd07ae82a6e742c7a0afb82ec2aa40a8a81e7f0a8b420ab8999d7bc1e636322e2070fc2a275f6126161002cef0b3c02c7c0b3c42c7e0b1fd8d8380190f0a7c01a7e0b18c2bf60b2918b02a2353c064f42aba0acf17f83f721a01078fc8b82be707bbc2be80639c2ca8079fc00b3b42cee0b1e82cef0b1f02c7d6340be062342a300afd02cf20b1fc2ca10b2882ca362a53a064ec2ab80ace97f02be607cbcb00a7437041f2d0a1e41eed22c0ab8425f20a9f99d14e81cfd0adf81d2b002ceb0b3b02c780b3b58c82f0180b07d981ef40b3c14e02b380b29d9cc2ca953a0aabd4ec00b3a82ceb0b1dc2c7807ca01f290b3bc2a680a8f400b3a42cea0b1d82c770b3ac2c780b1e58c02e9e241dbb0afc02cee0b1ac2c7e5360b2bc19370aa982ab40abd02b365f80a8f02a790a7d42aa90af881eb46c2aae0aef42be54480829e206eb02a286370a7841f240a9981a3406db81f2b0add400b3a02ce90b1dc2c7862f0b97480abf42cec0b1a82c7d5350b2b82aa5079e82b355f70aab42a770a9e14ec2aa80adf420aab01fa30798c18660a9fc4078fd9c02b7f6295370adb400b39c2ce80b1d02ce962e0b87070afe01af9082bee0b2b419350aac82af20a9d97b4ae57994cc00b3982ce70b1cc2ce80b1d42c7662d0b76c60afdc2c42a7a082bed0b1ed4cc2cac064d02ab15f51c2a22079dc2bbf0b2801f2807f809a98f448d8a03e029fd5f80c00b3942ce60b1d5a0afb02b320adc41f265330aadc2a77002ce40b3942c710b3982c730b1d18ac2d59102bf50a9e01dfd0afac2c760b1e02c790b1e94c42caa064c82aaf0acc57cc2a7407ee02bbd7a713526807c9a5aea12810adbc1ca8064842a75002ce2
  | 48 => 0x1002cfc0b3f42ca90b2a82cfe0b2ac2cac6630ed0717020b4802cad0b4842cae0b2c02cb10b2c95a42ce20ab9c2ba20ada58ac1ab4063fc1bab56f0b2ed7d14953942b740ace82c2d0b0c02a696b60af802b700b3a02bf30b3ac18f00adf06882a6c0af9070ae902ba80ae9800b3ec2cfc0b2a02ca90b3f42caa0b2ad9883b01c1b2070b3fc2c220b2b02d200b2b42caf0b2c02cb15680b3842ab80ae842b260ada18a82b730ace42c2c071c802615001070f1ad02bbe0ade96809063cc2cb60b0b86802cb80adb42b6e0a9a82bf10af8850aaf82ba60ae9018f40ae8948c1efb0b29002e1ccc1ecb732907b6dcca410b0a559d7f400b3d82cf70b2902ca563d0e706b582bbe5630b2f02b7c0ac842b635210adf829fd0adfc1f27
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 49 500 49 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 49 500 49 CC8.checked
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
