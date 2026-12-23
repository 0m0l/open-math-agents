import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
   [(291, true)],
   [(292, false), (1147, false)],
   [(292, false)],
   [(18, true)]]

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
  | 0 => 0x116812b16906106a1301310bc1340be0b206b06c06f0700b93c36e1da010a833fb6e1241edbfc8b042968ee10a81965b84b0428bf21086410ecb9680436e58e01b97c84b072e7e1ec1639742a044c4013813913a13b13c0ff13d07d07712512912a069106653b42b04406c06a07706d06b13212f12d134004d84dc4e04e44e83f44eca0a113e12313f0ad0ae1270b01280b2a98b42b042dc2e02c07653982b0419594dd0ac1009865604a00b7421051681a01a41a81ac5844be14ed0ac10f006d06c004bc4c04c421370fc0ef0f112d105075072073004b84bc4c04c44c83d44cc02e61c811350fa0a40a70a90ef502bc2e170a8192cb8654907f2e1d2410720987428041cb2dd086415c1cd60720ec004b04b43b2e1a010630a10da86380618ed0ac10049049449849c4a03ac4a42c01bc1e83c44b43c83cc1f03d43d81dcb975cb4b041dce0098756041dc26150a01141f003b2dd0107d07f0a1db8ec7b0428c2b829c3f767b2e2810b10ab0b40af0bc003f43f83fc4804843904881b41a003f2dd410a800987620439c3a04901cc3ac3b01dff2ea6241fedb98906a16dd2c10dcba6804372e8e010db976806996dd2c10e9065fc7421904189400b97230594e5cac1f7653290594edcac10db9658072e7ddac10dcb6580438b2fe1da810e3241b802e1c8c1653872b0436e19601cb8f76b043943dc29e14edcac1daecb8a0436a14e010038c3903943982a838080b876580450b40bd00a96540400e00e10e20e30e40a706f0a30e863b7e1da810a10b70f3659874a042a594e01a9b876a05fa9db86a04036e190107a0db6538076bb2da81b65c74b0400b90ba07d0bb00ba93504294382a4ed0ac10e3fcb42190453bf2dc864100cb7450401d084c10a5002bc2c02c42c82cc1d82d0c35b0b707b07c0b807d07e1c80a00ba48bedba98904f34e580372e98106f71d4da601c418577db06606206806407006506e06706a069002b02b42b82bc2c01cc2c41c82d03661da010770780b40790987638041e42d000001bc10043212041e418c842010b20dcb7680402ea61c10b300b87620402e1d801fb7654906dd90ca41b76532905d8ed0ac1fedb87904032e1d4100fb8750426190e0177fb2d0a4100dcb86041dfb67ee2c1b86421906ea195241699772d2810dc876804372a1a010ed6538043594c201ec8fb7b061d72d2c100ed96407b7f21a81098753804036a5881537210a048fc87219064e990a8193a872a069b72d281ca8fb7b048edfca6a0450018c1901941d8032a59410eda938041a69972d2c109865380436994e01865cb4b076bb21a8101b71d79f000009f05ffecb72907b2fe1ec1fecb71907fb2dd2410b98768042a61da0174261d920100765410428c84201053210805d9508641fecb9890402dd5141a3b742a04372e5601a98b75b07e1d08641953b72b04021d5141182a550a010da95380656e1d281a9dcb8a04f00000003c1000001f04000013c1000005f0400001fc100000af06a6e1d681a95b72b040261d901098765807fb2ea641093210807fb2e1e410952108040372e901a93b72b04372e16010dcb8680614adc6c10dca93806196dd2c109852080426194a01652b71b07dd948241a9cb65a07b2fddac1
  | 1 => 0x461b2639872a065b6dd6811310ed9638072e5952410fb009a49a89b48c09bae1f10ac10b72351bf1e2edc4219058dc84281a98dc4b042a58c2010fc0099899c8a89a06ec9baa4f6cac11affedb2190402d084c1008fc98098498898c99036a61e010feda9804021d91010eda968047ec98c8a86cc99802ea6141ba96549046987ef2e1d524147fb6d0a411e21ec1ee4429aa1f6d2c11f0008d48d88dc8e08e47f08e82ac8f48886bcccba9849047db6a7ae2c1cb842190449c3a9b0da9638047d002ea5941cba654904022e22f2302312321f523317f0b26032362371a623968d1f01b11710720b026217223dfc76549045cc7b428428c022c22d22e22f2301f323112417d0b0588d07e07e46908dc6c180065435047b469c1a2ea72e2c122816d5c6d43b61da0107f0965308047a03b6a1a01005430206a372de81743b10b046f81821cb6c6c10088888c8908948987a489c2f4036e1d410f53401950dc10876538046b889c5dc8a8036e614116106b0b81e00a413116200db764048c402ea59c10791640db6438044a059418c6f84a69b6dd281eb8fc7b046cb6bae1a811b8007dc7e07e47e87ec6f87f05a01ec7fc78c8805bc010c84011e72211e8b874219045c45d85e04e0261d0e010fcb7680438b2dd0c64100cb871043c5a0fa0a200cba9504798199306842a36dd2811ea0600610954208044b818401d080c106806a0621ad164ea10a811241250630dcb848048842b10b049188007ac7b41b4372dd2011600ff872b10b056ecb720907fb6c42410bfedfcb8a0618b6c6c11f70ed86580401e11e21e41e51e6a95b74b041c06b46c43b6a56010711bd06b3801be1bf1e01e11e21a51e312f1e61ab1e71361af1e91b0edb7219043b8581f1ec0ef0f41b6343ac5f43c83d41bc6ed70f6b86c74b046dc26190a0195db64a072d908641006e06e46e86ec6f05fc6f402e1d0c100c98720449c2a86f86fc4b869c7846a03e4032e61c1131765b74b043971d94ca411360a2cb8721907b6fddac10b1743a42e900ea1ac009654104025508810ef009642606ea71dac1096210807b7f2ea81cb86219043b6a160113fb6dca411b70ba168a9db65a0401aa1aba8db76a06a76dda811af16493a862a0401a21a31a61690f816e0fa0aa32e571d2c10af00fc87507b6ff1ec1ed9fc8b04e40017d17e17f1a01a11641a26c3e83882f05a45a83d45b85bdcfedb82905c0f700fedb50428cf0b821080403fb2c41067ba98219043a41c01942ac2e05cc50b60db9538043b2e5601539872a04412d005d05e04ec5e45b321d086410eb1643ee721da8195db74a07b7f2e6811660ed95380654ee0ac1005b45b85bc5c44d05c82c41cc4e439439c2c0f00b9843041d03f2e5a0140036e5901076639842a042c4cb65c84b04eedfcb6a04f0f67c4fd976dd281edbf87b040164165166167
  | 2 => 0x122212aca9db8b06ea5d52410ca943804dbc1d432a58e01271ba94219044e426150e01156123fedb719046cca806c194edc6c137d1be4b276d96815c29c036c36d36e36f37033337113406a0ed7920edca6804ca8dd0cf0dd81a8bb08e4a8c1c8c0a30a506254c941c01fc40742fc07b0ec8658061729d28124800da0da4da8dacdb0db6a5add2c13333702bf3721ba2e31b40af1bc00dcb7306ea18864185cb74a064f218a810edc85807236dda8100d80d84d88d8cd90c9c1d80325950116b0e13682b8331ec9fb8b0432550a0116a2e217efb7432904033b33c33d33e33f27f0c96538042eca0ac2f93622602b227f12b00a976404ad4bec6fcaf002ea5d412e318032a4c81071c9db86a04bfb8654907b6bee2c100cd0cd4cd8cdcbe8ce29950864112423f0b9872804261c86010701a600edca604a9cce8aac9e8cf89f0ba4aebfadc86410a6078da8eb7b04bc7276a1a810780660edc958064f21ca81c87db4b048810499565729d28193c652a0402550901ba6521904cc803243253263273282eb3291f800b987004290b8c5943a4cacbc49e8bc89ecbd09f4cb82c49fc02ea5dc126f331ba95329043c83a47c01a8a92e9d8ca410e10781790953108041a83b69da01a75db4b041a9b06b2b7ca8db7b04d2be2a70f60eca8680439891f206dba74219069976d2c1226fb74219076a3edec11fb3f69a8165ca74a043b194e0100bccbd0bd40329d90160befb2bedec127000bc0bc4bc8bccbd0adcbd47901c8be49a03ecb84becb889b09c5d950c6411bd4489c7bd50fb0eda6580432a196010fa169c9eda8a045903b259601ba85329047cf276dda810985308043b724e01536210a043864f298a810e2a62db1b0448002e32e42e62e71fa1b700532140403fb710120ba88e48f41fd94dc86c1261ba653290470da965804d5772dc86415aa72dda8158a732b6dda8100ae8aecaf0af4af8a84afc2ec2cc6b8b88aa08c8b949808d89f003b72d0100edcb60489772d0864107827bfecb219043b721a01a93cb2b043b72a6011bee1c864124726b0076423048ec2f72b6e1a813832994e0100ac4ac89d4acc9947fc329d4e012252b8287e891402ac2ad2ae2af2b02732b11a0dc872190488cad889c7e2ea1c8641edb42190432a1da01ecafb8b043b29da01ca7db4b064e9d0a810b065a874a069b21d2810eca6580402a02a12a22a32a42a534aa06983261da0126b26c2a826d26e1f72702aafedc989047e84903725da0113a244841c05ac5d08fcc388a05c81a41dc2e89ec1d418c8f41947a81d819e1976d2c1875db4b0419803b6190122f234229537420a048c21cb706c1224b42c10b07fb704241009d49d89dc9e48f09e87cc00000fc126027d2622631ec2651ee0032102042843dc198a91c17b0f916116a228feb874904194c42010bb00b8745072dd4c6416ffb6dd2417500eb
  | 3 => 0x13b94313bb2abedb8749046a4542b6c7d03bcf0ec40281607e0c043f4604614634264640681478119cd950ad0b0edd0bcee42b86a069d08449c1dcf890c8a3a30eb3a207f26b1f02a907d34b42a3020ba542ec1c8f1a906338043e43f4624633c2f80261d0811bf3b542d3b7fedb4190571f044e40f010ed0f10f4190288d8421448c7b0dfcdf8043d43e4210adba9721904ec46c4eaaa5f6d2c10aa010dd0e10e50ecff90f06e01810fccf46e5090eb8ebd09c4d4fe43fc1bcbd8680d98021950c137a0e23fe00b854104de01d7fb6d52412600a974280501f00ea9638047b6a7b722811f25b6d6c10ec96380403b261410f1fec8749045f28f21ca81010b10b50bcfc90c0594298ebce8cff10da5b2dd6810a60edcb88045c85cffb2d0641753b42b061cad06c13bb0fdc87db5b0404244254264283eb4292c694ca8df0df83b25da0116b0caec02e108c117a16c0a207e07d01085089094fa10986881a0fb4fb8de4dec5aaa636d2c1ecb9849047a403b6d141963b42b07fb5086413f25f50ac107600fe8fecff8f84ffc5f0dd3fb2612410bc2b107e00fe0fe4fe8fecff0efcff43ae1da012b533c0b8764804ce85dcbf0f88f8cf94db8dc003b6e1c100a976004cdc4f4bf1c2792b3fed87490403b721813e52fe2792b4975b84b06a62e12c1fed821904ad0032e58812a6441a7b2108641ed842190562b4061c97d84b042a5d4e010ca9768055185925cae06c158dff29f60ac10a65308041f2997212c100f90fa0fa4ed0cfa8f25ca8163a972a043b728e010eca638072b61da8100ef8f80f88e94f8c02e5d0c13372a53b53a6ecf876a05972dd2810e800ee8eecef0ef4ef8e84efc52e03323ab3342782ff06427923ffedb819043f06a4ea97b82b04becba0a81d0ae06c13af2732f927236600ed8edcee0ee4ee8df4eec2d05e42cc4dcef8af0efccb4cb8e9ccc0f84ea02d42a0180ce42dffb2a62410848db26174ec438c4985a07e47d8fa4f901e4ddc1fcb98b9c3bc8941a403b43b53b63b73b837b3b90a721080425c842013231332a607b3bb3a03293a132a3a332c073210804029d0901009742406a5ed0ac127c0f632a0af6c8d2ea5cca41a97b84b044903dbfad0864100975240769fad2c100752130419484201183b725a01965cb4b045f8cf0ceaea1d5241fb8754904a07000e88e8cda725f6d2c1c9da76a044883b25ce01066c98db4b0418596610a81fb8421904037b37c37e0ea26f0682f70da8768043c4037937a37b37c37d36037e06a0a98728043e41d49f8e84d98d9cbc068cbc4da4bc8e8cda8498e0da976804be82a50e61ca81
  | 4 => 0x142bed7431904dc93cc2b06103a072332404f74f84f94fb4be4fc27813e0a24e34e452046f4704e74e84e9590a0f951e09808fd8437401c94c51a13a88c47b53c839c032a4dc195cb64a04032e54813cc814811dcc84a381c5642c3a006042d0a95308041c594dc42c122d2b20710e8f2dca813cda87e86c52886a004f04f14f44b74f5dcb7109053dd3e990adc6c1862b71b04ccc6af21b5d2c1013ad3b13b53bd2c8021c854100b8713052d93c91852ec5ecd983aa596014280b84e323e95c874a0404e64e84e94ad42b4250cb87680509508d2dffb2e06414bf4bc12e4ad95cb74a0404e24e34e44e54e64a94e74254af4eb4b33af3b036b742821b0404e04e14e44e50c1ad2b13a50e12c40261c9013ad3e72d76404be4bf4e14e24a54e3141a41908fcf912a92ad39d0d92b92bc3d8eb06227431009765104f944a50b861c36e5d6013ef23c00872130550e53790e7123203d03f490f80fb287c4b38c352ccf4124404ba4bb4bd4be4a14bf06506023b1214a64a74e34324aa4ab3a85402a594812220a042c3e142a1250dba65807b2ea6241009872604fa48d8260842013c2fcdccd0e10fded87219043db2761da810f30edca48047a28f258a810ef00cba420658ae06c1ec9f87b0690ae06c10a621080529002990981a6b874a0404aa4ad4ae0087425051e4f98cd0cc804a74a84ab0cd2284743ff0e70ca9658050a44c804a54a64a74a946c4aa40898b2274ae3fd3fe4754764773731ee3e54283f62b14b14a02b2a3cb82a0402e084c1263743db2b072575d2c118032619c11b6a3c862a045887b8cacedc3254c2013b71b9fb8621904047c47d4a04634a11d294fd11b4da8ff4eb4fb46d052e00ceccca0047b47c47e47f4624a03e018389290fcd1b0da4ff0eb0fb0be0bacafceb4ec84bcbd4c9c3b254e010ca953807b27ddac100ca96304047647747847a43d47b27807f7181f70bd23447e4633ed3ee4663f04681bf4383f906154ee802594c81a9d876a04ee8036a59414a72262f03f53f21ebecb421907b63edec11f6179765cb4b050d2a7b61a810ea6538047806e83aa54e010fea938040329d981a95db4b045e85943b2a4e014760f5a9c876a06e19486410a7dc8fb7b068f194a81eafdc6a071976d2c10118918d1911951990a519c8a8e9478c2c47910bcee90c8ef09b87ccab031ab390b4f08ca83c510ee4828984d45449561b15c0461462463464465466142b07888a42c0a42e
  | 5 => 0x55d5390ddd5dd3a0de4abd0ec9f9498cf49c49f54b8d9444f72f13672753663693a8a82db1b064f2a0a812a4682e190fa015a55ad1d8dacaeced8abc056856956a56b56c52f56d4ad4b937406e501a95c52fd3853895cc9987b8dd41b0190a887cc99d48803f725010da94380499c9b49ac8e83f654e011f50d24e422adaeb76a047f51c4b52747c0158d59159559959d4a95a003729c4126500da76404ae88c48c87a8788c56a4b953256c53393ca72a049b25b29d2811f74bb00ca985043fb72601238009654304f886b48d8ebc7ec2dd5a4ec4f238b765219048b93f87ec8bd1cc7e436a196011f6014e54e94ed4f14f54814f87e87ec8810b48dd2a8d951e55852bd5894a94add1fd4b523832a42823937a95a874a048fc9848f4abd2f49a538453ea0c053753853953a53b4fe53c588d4cddd2fa4f74ad5605285292366d323723e5078c8849c431f91fb3782604bc113825769d2813e8014d54d94dd4e14e54e89b54f92b12bd2c92d08cfb6bedec12331b5235014cd4d14d54dd3e94e0bc4ec038038590ea53b53c52453e5254b14b24b423b3c8b838c7e93d4399580ae03b439727b61a810e70fec938043b88ac3bc053053153253353453547553853952108eb42f52bd2c43802f13c8390ad4388053053353437152b5201b53bb014b94bd4c54c94cc02dd09414724d3e93f8246444ee4e0e10fd014b14b54b94bd4c13cd4c4db54cd25345354fa4fb4a44fc5374fe1f053940fed4809d14ec7b841be1e7c9db75a05b26500ca93004052952a52b52c52d4f03c336a46e5314f65324a14fb347b52b06d47cc98f276e16811f353a53c53d53e56053f3781bc0149d4a14a54a94ad4e8014c8481311ad4b94bd1f803fb71c1252a09b403f7290100dcb83043f6a4e01a9cb86a054d54dd38d4e10c8decdc405205215225235244e7525382a0254c86014fb15190036a58c15264eb5274763294ee4f000fedc504ca5280da93e0ca918c6a4de94c44f46bc54bf190b88e0db7b67ddac140eb81f8d8d13cd8804fb4fc4fd4fe4ff4e2520149f05882993a14911ccc993b13b4b8d1802850b0fa51f099098cc9d1f88d47c40372a40153436a46b377327411808fccf803b6dd413a5
  | 6 => 0x10f25335f75665f95714383364743a12a9209e8518d98990dcc03add141c87eb4b04b8c2f0c9b27adda810ba13956a17b017a97ad7b57b97bd5855917d55b14dcc88ad0c9005e95ea5eb5ec5ed5b05ee0fec86804da97cd6b06eccc82e14d4ac805e75e85e95ea5eb5ae5ec0fedca804cd14accad5a94f54f95803b05fd5a03fb2e2010e133d1742bd5a90fdc8680405e35e45e55e75aa5e85343c3a5206f5eb5af5b05ec53b5b35b45b50e70bfedbfd7b049d03a91f84f5252252632a4eafd7421907fb5c86415b8a9fec8a0505ba4f0210bd1ad3dc4dc0372d8c10ec5610f62f926a4f71fe743c85803cd0903c43aa972d9281a3c952a0402950901529871a0429484201016e3b21c864100d8723043c0490ab005b55b65b75b85b957c5ba2eb414981842ed3e43f444bb3375a15a25be52d5a65a71a81bf4732f81300b90634e668fe51c54a12f47847f470ff4254e75ad0fe4e14e81221ee12c3f2a761ec124a2cca5d874a0405b25b35b45b55b65795b7523782e03ea596014f50f94b757d57e5ba5295a25a32f412c0b57c2b6a7f722815314b82f8feda989043e49bcecd2ed3889a8b8972e7291b47dd0d07e47a194ee0ac13b5232a76dec1cadb65a054ea5ca810ca5428043b694e01a5db74a0405ab56e5ac0f61e75770f80f70fb0f90fd0fc0169969d6a16a95b56acec89b53dd20ac0fc965804aec3e61da014fa3265715ad4fc5745760ff0a80a000fc987045d9498822f2f253b1e32390fdca58054acc843ca9721d2810ed9658042950820100a542204ec83d0ee03cceea58b6c6c1015f15f56816849b08942ec2896953d15b15b48f82812910a03fc3d02acadd3fc8a06f03b05c58a61c681ec8710904057957a57b57d56057e4ea141fd6893c4e915a96915ad2e52f4af01f41d4aad5d0f9d3e8b84acc9bc2dc92371e3742b21b04a84780ce10d873a4953cb2b04e902b42c42952bc03721c413712b11263733b53b23b4015d55d95dd5e15e54f15e8cf52e8d981a1398e841ed5f51ed5855f93b559968159cfb919402dc84c1078edfecba041bd1888ed3bcfe4bac488cccaed1cc4ec9981904900372c8c10bd0602720fdc768042f5b2be2bf64a143b6a52012e72202ee665aa1d28193a652a04a84e849a4f84e895ecf8cea143aa2a62b42ab2a82aa015b55b95bd5c15c54d15c88f41ccde403b7294132a574
  | 7 => 0x46cc0372e4c1574489dd4a93f49e09ec02e5d1c152c4ff2e274fed4bc9ec9f130cb9caf0b27f5fe2a22a370bf5e0607c066666766866a62d0a45d6f96a4ab91c9490066566666866962c66a53c06a44b16b16906e56b3e76316325bd5bf1e62e052d0f31a44eb56d07e2e82e51af5713d3f4036dd14127810fd4ae49b94889f112ac00db87707fa1c864127b509fced120198598998d9919958a19990c0a2e60087420045985901a55996d98b58b98bd6e18c05f17a50a05fcb983b65da01425975db4b0489c325d4e012752e92f327d27927b278972db1b04f911e11cc063b63c63d63f6600601c1916c589d6c96cc3258c201965db4b05584fd0fbd3f97893ecea0036e11414f6018dd8e18e58ed8f2596dd2c153c5b04fb5624fe27a018d58d98dd8e18e57f18e9a13b139794ecedd88588988d8916b56bc6d8ac038d5e05d12ed4f4ffc7e81b85fd584f23f4f326100feb85049f13cc98854f64e92644f94ec4fc268269fe8421904aa09a403a1d14126a269149ac426f3a4cae876a0406306316326345f706e27a5a857316f6285724ec5bf4eb018c58cd8d09ac45a92e5181f09b8062e62f6306316325f563327d57f5e55345a82a02a126900b974504996996e12c1268942b81b0432e98e012e063a942a072a7612c10189d8a18a58a98ad8b04b44ad053e00b8725048854b17cd7d15f57d55f97dd680fb95a45951fd2ac9d4f84021d504136d2e02783e2ba98549048f18e614a812af0cae56e16e87f48fa9b2dd6810189802e1d541875b42b0614ad06c107521080405fc5fd5fe5ff6205e3621122120155cd5d15d82a8f93b259524127736300ecb95040372d0c136322c1be1fd4bb3b64b83b44b71f4017e17e57ed7f17f560fe0fc6205e56215705e94ef3604e65ba3f12bf53c2d4f7b6e1ca4152e091c0a8cac91017d97dd7e17e57e96f57ec32a61e012f352c0fb0f10f94ec5fd5fe5e356c5e456d5e656f6203bc2f446e0fdca9804b4e22f536c5b637914af8dc4dc02d423675ab2f85a92f72712722e127b017cd7d17d57d97dd7e09e53a939cbc4e917855a97895ad5b57f95bcbc8da8bd0db0bdb2a36d2c1a72db1b04bd50990b4d950a0de405f00f60ec0e00fdc938042f84f47f405ee5ef5f05f15f25b55f32770f4
  | 8 => 0x16bf6fd0a00707206e567207f009863205bd5ca12ed7cd8cca9806f66f76f86f96fa6bd6fb07e0fedc38044c06e43fb71a015b25fa6e06e16e26e30c32108059ad9b4dfd9bc1d929c9b8cac3f2a5a012ed4690646352312ba37f46b4fec3d972a058e5d4a81cafed8a072bfae2815b623b082c9a8cdb83c119806f06b40750c66a306a06b363feb4109043b8824a01bb9bbdac8194c8601a97d84b04acaea5d06416602fdedb410905d4e10ac1537410a071b61d6810c653080406e26e36e56e66e706a5a00646af63c081943f4db88f41988850d006e16e26e36e46e56a86e60694118dab9ba9ac5ac98edacd3b41911d58901b57e14c21cac86c14908d8904c1aedafbb72c86414ad4c19402594c4163f006532706a7fb6281483fb696013ae0dc96580459089c3f72560195d874a044983fb656011390fdd9eb76a053a802994841a3d962a053b88a658b2c6c14c06b26b36b46b56b66796b7696a569918d6e10d19fdaeda81a85a89a8d8b18b9681557a466009653404bb108c3e994e016734ff427eb8721904aa9300fa9640576ac42747ca9feb8a0772bae2c14930feda38050bcc9ea632d2c1a97cb4b0403728c815a60fdc968040372588153ea3cb42a04af03fb65a012fa42cd97eb4b052ea8f65ca81fdcb109065cb2c6c1019fda81a85a89a8d999a9072ee497c14f56950859b1aa19b59b99c17e5307b56dba96329041ecae4fc19841f18d4032a5901198c8ca4993ae1d52414650b72b367adc9eb8b04ffd5e4f97b72d064107a019e59e99ed9f19f59819f85fc5f428944090d5fd7bd99999d9a17cd1856f06e14dcad18f01f8195f550a8036a59012f327956062f5302f870bf5b62168067767867967a67b63e67c32017d17b0a048e1c3a61da016646655ee6666675f043e5b95d4d002a595810715214290db8428052f87f08a098109cc80990984ad09a403721d4126f36b0fe6283eb2a126d00ed9870509d0a006716726736746756386760c5dc5b45d41e8c218f98fd9817a59859897acd3b94395b452f06d4254224bb3200fa9638048f108cbf03848f4cacc98ac18c41bc994ee89b09a9894066f6706716726736366743602be0074211045d05c81dc55743f063a63b5e65e8073694098741804ed50d54ad7a4ba01d4ff8bc18b9494c8eea1086412f12f800a874504a8cbc88c8ce10c4066a66b66c66d66e63166f17016e073155c18d98dd8e18e57897903e0ec86a55c803b6e1415282b1
  | 9 => 0x13b40dc653805b9d96e5d281db9e87b0589ee57212c12372fa1ec1edcb81904f80f90077977a77c77d76077e0098744041a5d91d95bc1bc8ce58b7b6e6124118acc583b72e1241620493b9e8cde900dcb96805dc6e5710ac153052e01dcddd1dd5dd9dddce9de03ec1fc6b828018dd81d85d89badbb5712b4205270f64eb0a417d3e63e22e01e03b51cbb9ad8ac93943118ad1ba9841904be8c01dc5dc9dcddd1dd5ce1dd83e4dc1cf9ba5bac598f99b9046390785d901dc1dc5dcddd1dd43e0181cf5ba1d85ba9b8c2ad4918a05e81969ae1d68107600dba6204076d76e76f77077173477200dba9305c73a73b07a6e473d6e600dba460448cfe144e34ff0ee00da944041ecef45d0b94fe8ee4aa4a2b70a33bfedb8419076e10864108bc051829828c294076a76ca95b42b05db1d4a106c177201d9dda1da4b0097532041fdaeea4ad06c107c01d89d8dd91d95ca1d980261d18141ae1ae97e03e038d8a0dd4aec02dd08c1c65d84b0488da849f55fc1f0b98530828901cf5cf9cfdd81d85c91d88394becd76606b6b55686b70f512646f4f10e03b26256ae2aa37f1aa2b82226a027ca95b84b07a1d086414ad0792e3463536539210a041876a7a1ec1c3da92a06a4ae06c1edb810905d0a042c1743810b054e508281009743204f88f8007317327337347356f87360b95426376fe73a6ff7206a97223a06a216c1f578e8d7fcef4da4ef8e912a4bbcec41bc3d5ba007307317327337346f77350b85ee501bd8d9bf5ce5bf9bfdaa1c85aa9084dfc38c2dc84201657210a042c43882a5942014be12914412a2f44a512b36532c3b95e54e5eda98490428dca930b3edcb72905312b12a6e032501ca9cadcb1cb9bc5cbc2c90c9bdda91132b4f85e214072972a72b72c72d6f072e0b14f166c62f4ab6f76f86a16a36bf4ba5353b30a65f1cba974904ed4defaea5ca412ef19847f07f3a33a03033a14b6eb8421904ea833a90a001c95c99ca1ca5bb1ca81e99ed29dbc59fd1f82ada842ec1fc2eb73faea815bc37ad98eb4b0407227237266e972700cb42304ac19dd9ec3fb2ea01623fec4219053bb663b12c15b601bf5bf9bfdc81c85b91c896ec87188dba59dd9e52c4280be15b01bd1d0e911d91ec1c94a430dca96805790e98501bedbf1bf428dba1be53a42883fb69a016bb00dca620406f86f96fc
  | 10 => 0x418237ad1eb4bd18036e580173e346bc64691026bc6ea0e35ff0e113512746d133306a03e45b829944c0060c41832060cc18357f8060d86e5199bddff81821465189cc71331381a722997612c11af46b21f9c0060bc1830060c41832060cdfd818341b70ff342d05997d1cd5fedff1ff9e9dffdea52e43ea5da0173a27b2e5d24146419b883c9b942a0032108c14600a826eda9ec8b05af84b4684ce765fb12c17e11a9cb97219040060a01829060a8182b060b1fbc182d1b05ed0f819cb9fd5fdde81fe1e8838480e01f13e94b27346e00087413055fc3f178f2e5d52415f317c5e013712707a0b30e0282a5482012149d042811850018230609018260609dfa818281ab0f30b10a021fbdfc0182c77b7f37f477d13e6bb1a65b70e46b80ad5f00087421048b04ec7af6e3b12c16ef33d0609d5e42b10942b5cad08c2cc489f910f048c6a84f43dbfb104241176074b92c41b043982a4842016a800a9524042a807fc7fd7fe7ff06081f8c18211a40770ec0aa7e87e906095dd1fb1fb5dd9fb81e02d403b6e0c117e5af1f646447033746a6e307506a6ae4fb539542a04ce79d94ca4166700a965004dcd4eceedca98907b72e624107d0dca6580432e5960132143edb9e76b044702ec1e44f45a69b2dd281704fcd90d9c1800299090101fc1fd1eddfd46bccb02d9f801df72ffa2c1684dc3f728e010a96428077279dac168cf0cf807eb7ec7ed7ee7ef7b27f07e123b72a45cf02c4ccd5b5eddee1d8deedef46a9cf86e0cd03fae560136131bf76e7b22c1db9fe8b0403fb21412310fdba38056320a3b962a0570dcba58043fb25601dc9fe8b0696e1d281128264ec9621904cd8cd407bf7e066eb9ec76a05eac8a00321c8c1fec7219047f807bb7bc7be7bf7a27e01634fe7a87337ab0a372e13100dba32068ee5ca8175bb0036e5481667122666d9e876a065ae1d2811230096424072e58864100642130407b27b37b47b57b67797b713a5b433e42772a7a27a46f567466007873fba9c87b0514bb720864149be094dc6ba0fdcba80531a43ea772076dae876a044903d28f6e4a81b92c81b07f720424107707922db94c82b06976e528101ea9dbcf38fc8fb807a77a87a97ab76e7ac0ea078008421305f6fe7200f6edb82190599d4e59b49a9ba06801ad8ccb8451841dbb4ee48258bca44b30facfbc07a47a57a67a77a876b7a973907449eb5dc9dcdbf1bf9df801d94cc14303640f30b40612bf2682d8ed5c9994fe19ad8c41a43b21da01dce876a076fa1da81
  | 11 => 0x15294f700b9764043a17c13dc3a8cd03b482436950e01360daeb95a050c88c90c48a50b80062ec18bc062f418be062fc18a20638098c6ac2e517e10629c18a8063901833062ac18ac060d418ad30182c2d59568c2b93cc280182e66f421eda98190532e40b91361e12302202f51e23f66a913476d12e00dba52047122a53b82b04fdc381c9888837294e017ea0cf9018ad0e813d13e1215212240e6a5cb74a050a0ce50ad0b00062d418b6062e4187c062e9d9018260628818a52ff0f97632f71200fa0e9d9ec76a044888844840062cc18b4062d4187a062e1ad50fd3b82e994e0106291fd5dd05e45e1d804c8183f07113412312b13e12412712817e1a033412912a0018b1062c818b5061e0319edc187d060a5ef41d80062c018b1062c818b4061dc47b6061f01828b9742190447bb0740018ae062bc18b0061d53c1ed0187b6204e665a974a046742981b040062ac18ac062b418af061c818b0085ec18b40608c187c060952bdde588c7ec9d1db40062a818ab062b018ad062b81871062bc8c9c7a117a0a87b0061dc18b3061e018791b806088187b060909891ad1e1f4e27fd7783e6060306d8b946df72a61241dca981905d812f59dc5acd2a1a75b84b047943f194e014e85f800fca64041d89eb2a7fa2c11ab489c89f1dca7d84b0769fa12c15f6c3da72a041838629a72b81b041ac5ac0061fc18a00628418a20628c18660629089c03b72d4166316e07c7a4061a8186b061b4186e7f823643f4b65280a96323ba0a80cb9768052c04a04912b49c52b92d09cdcd52c8900d8745052dc183fcbd876a0418320cb6538052cfb6d952410c1a02ac7d899c8e365fa12c10eb1f71ee00187b061f07c42a81867edc9749052d00061d41876061dc1878061e4183c061e87f419999018627ed7ef17c26a7e8dcba9890436e98e0100cba62049a83f729a01da9e84b042888f80061bc1870061c41872061cc1836061d07dcb0fb13f06d76643d775060ec183c061e0183d7e706181fa4032ea44142f00976410402a5d8817bf73a0767e96bd0dba768046ed97e60a30f572312447f965c84b05cc054a623f0dca63805dcd8e9d0a81ba7c84b040061981867061a01869061a8182d061ac7b9cf43fb72e01060c41832061b81833060d1ef41835060d81f5ee1ccd1e4eb92801828b75c84b040321d141bac876a05fbddb42d02a82230188c46e02d400618418620618c186607b7675e3060bc18300fec968041fd7925d7212c1ec97219051d5fd40060f4183e061841862060a5ed4182dedb9819076e7a12c1060c28ee50a81db7e84b068f6dca810db7538056fdfb90a604281b72c81b07b7204241001833060d01835060d81837060e06ed7e048d16ea7397a90608018227ab
  | 12 => 0x14f72f54818610f552aedc8749076ffb268100dc98504ce437258e01001931064c81933064d01935064d8ae4e0b963080402e58c811418fb063f019380629818a7063fc19207f419ba9ff459dcc86e418a22e71b01b3061dc18f26a14471a2571062f0a94da85d84e85dc372d8e01729841a05f98797b7210a417ed00192b064b0192d064b8192f063c819302b320187c07b063dc19342390628dcd9fc032e58e0172d0ef2e21ab1ae63c0bd1403b61cc16271ac2353643ed061c70f61ca813755bc46e0c954380468c60019260649c1928064a4192a063b4192b0761c18f2063cc187e063d84f83ac4c418791aa211bd8906a418b30e53818310eca3b872a04bcc4900064901925064981928063ac19292ac1f412207a06a4c182a063c4192d061f1cbc18f4061f81d418750745ec0f726912a6366b846a4712b02760a95438044885fd0fc20619c1d94f818e606198cf87a5ec45f468c6905d818b00631ea1a5061ac9e43c05f06986bc69c5e05dc00648819230649019250649818e90649caa91841cdf80186706184183512f121061cc1c818ee063bc8c0187a063cc18f447d41613a00edb950469418741a23740fe876805500ec873051a0bb55062b02f880e51c8ad633a37460dd890cba538041999374264685c5b0da6418070f698a816801908441a62b81b043947940063e418fa063ec18fd0638018fe2a1063941922061c5c9018e9063ac4905e98ac18240608c4d8182e0e0a6b974a0696e5d2816cde4de8036995010e146c1690e346b26cb62c81b068f6d8a810018f3063d018f5063d818f7062e818f827b1b9060c84801826061919d418bf06380186b0638c18e512b2b206198cf44b44b01c10f02c90b44c44b8446a12f53532e0fe13016513313237623a4691344680018f2063cc18f4063d818b9063dc9e87883c01a187f8062fc18fb061a818e3061b0186357c5ba0e50f86a64382640f116e1ab7b4060d9d803e88d448027a513b7a123c33c783a09a00063c418f2063cc18f5062e018f62790f006188189fdc18be063e81869063885b06a83914a48d8bec5b5ecd0f90b5e911f418e73fe0f93640cac01b83f29960153232b1210018ef063c018f1063cc18b6063d09dd106006181f7f5063e07f418670638018e100edb93054991d765329045b84d83fb5da01236ed74219044d4c1f70fedc5804c970f658a8133eca9d74b0470ca5308054ea50a8133c4ffed97219046c31765d2810af0c542080400639818e75fd539810a0418394331ac0018e00638418e20639018a7063949a01831b9e876a04598595f9418ac063a1ba818af062c018b1
  | 13 => 0x1067c019f1067c819b5067cc19eea79dac14a2064f80329950106381ba93bb6a79dac1067d019f6066f419676ea6f268183c6af28183e6ad00d965404183f1ff43add4ca41eb742190418f100ca850044eb8f76b07ae1886412e224fdca6a30019e40679419e60679c19e8066ac19e936c3390ca85380419ec066d019ee066d5bdc36550a011018fd067c767ae168100da93204801ac8af003fb2d410fdc858050dc8e76b040066f019be066fc19e036330ddceb76a04c959c91bc18ae06794cbc3fb64e01476064d5bb40369948167400dc656064f618a8100dc8500763adda810fed858040066c819b3066d419b6065e5fcdcd0192beb743290403ae1d41dcaeb7b04cd5aa01880066b819af066c019b1066c81975066cdffc1821065e819b70649819b9066801823064a9fc99c99a92919c19b0f811f8aacf91a840066b419ae066c019b1066c93bd3a419b606494197e066e13e418392295352ea56e0ac14419bf066e441b4063936e39dac1a9b865a040066a419aa066ac19ad066b9eadbef72b9dac1066c01920065e05065a962594a1c6c1341c44bc00669819a7066a019a9066a8196d066ac187a4401d08541066b41972066b818fd065d819b07a81bd063e06cc88418a77a5fe76549046b2a4ee0ac1ec7654907b6dd0641db8fe7b0419626f20639019b400fdba407b21952417f247da9dc86a045066c03f2a4e01063c32bf6da811448c032e1901121001979532479dc8fe7b07b72e1e411e9001976065dc1978065e4197a064f4197b2fe07306d581b0c065881963065fc18ee065981967065a0183b23c06089de418e9062e402e595015802ea54c117c06294b062b0196f31288a80d6af17f0c1c06c3b6e1c6413f9001972065cc1974065d41976064e48e0187d064f8193f063a9df418b577fbac965a06eb2196811a80638c697b23ddac11aa0dc95380469db00fe875072579d2c1240065ac196c065b4196e065bc1932065c01a1c2c185bb41937065d018e20638c193d060c0189c988c5edc68ddb8c8c3f92e0ed418ae7ba524062ac1e4196600196a065ac196c065b4196e064c4196f06763a5f34e3065cc9e018e2775064e8193b064f0182f76d062f5ddc5c818cc881a9fd8196547800a953205a911e036e94e01ed8710904fb468c1fe96e58a811a11353aedbfe76a04eb3f9d0c641c3d952a076579d2c100196106588196306590196506598ba5e060e124d1064b4192e065a818b826f062e41931064c8182661bf0cc1d907ac18b42f9061060bd4892a82e594e016b223b659524126b37a0775a14aced8741904bfda637410a057845e0029949011754b1fe84109058a610681001939064e8193b064f0193d064f966bb064941926062c4192917173c1e3164062b13e841740fdb6380540e02f73a2a3b652a0418e40f65bb1a9305d83b86001936064dc1938064e8193b4dae01922062b8192616e73916f
  | 14 => 0x4a8819ab063a1ed56a418f10f0cb8e76b0443efdaecb9a049b818f812a1c3fb1da01001a7a068f41a7b0699a8f6e0a81060b82c71b0763b1da81ec7421907fb1c4241063c43fb2e601001a6f069c01a71069cc1a36069d0fdc5b01c57a1be01a777f1069e01a3d068f819e8068fc1a600698419b2061f01a69064f85ac18fb068901a03e5140800ecb73042fc1a303f4067bc485ecc183e3ff066b8183c3b3069a55f0f902ed6b16a1ea55f68f61ca81613d891273af07f4f3743cb2b0618b1c6c13b8edc710904ed65771d2813b3001a68069a41a6a069b01a2f069b47ac1a97841a7c6f1069c419e1068e41a73061d5cb5d0ed0ac14f0271061b86532905ef97d4ea01a29066a9fac1a2a7b35265ffdc8eb7b043a40372198156306888b9b6bfade81067d1ae76bfb1a81c65eb4b040069901a65560101a31066901978001a60069841a63068981a640785a15b80610e9401a305ab0668818eb0ba063a42065dc1a730668d4fc0068f81a3f069801a62068941a633e6560061a83a01a66068ac1a67061a419b7068b81a30061ac32e19601067fc99c196e265065bf72f9dac1069d41a37068e15a83ea54e012ddd8e83b72dc64156e5724e01c60ed255983dd90edcac1066fee1b9d2c1d86e74b041825a3d862a04eb00068d41a36068e41a3a467068881a606f34a607a001a34068d41a38067ec1a39064b002e1d9012687b5060f81a23061f568cee4186026606e2772ff9ec1283bc0068c41a32068cc1a35067e01a3656f06994bdd4cc1a397b3068e8183c0688439019f3060f9584edc8e49901b061c8243b80068c01a31068c81a34067dc1a3512d0692f60987208055c5c81ae02e819a57b1068e019a7060e819ff068801a21061f0fe8183c061abb6dc824157a721238062e9dcc182e0a9062e019723bf3ba23606598e881a2953c0659d5b1da41a8384037261c10725af260dc9fb8b0773fae681b8fe76a06e579d2c10e6001a28068a41a2a068ac1a2c067bc1a2d1254346b76f9068c0192e068c41a33067e9fbc196d00a7653042c41ec8779067a802994c81067a1bb5cd419b100c976404036a19010dd068e1dd41a3716e93a542a041a3216e767001a260689cea81d3727adec1068b01a34528066edf95bd40068801a21068881a230689019e706894ea03f50b1abc03b72cc1065c01975068a0182a065e019f0068a819f17e6227064c019a07316aa062ac1937063fdab569c19386af481a3242c00dca94048a81a2d066e1494825f8b2badda816f14ba0feca980538c92367b2a2817320649018dcd24f698a817f5735a62cb1b05fdbfb2c42410019f7067e019f9067e819fb066f819fc4019680678c1a200688819e9060e1ac4197306898182a061a81920ecb721905ba4186b0dca85805ac88918a8cb76a0419ad0fec858041871006420304eec862090773fae2810dc8658040067b819ef
  | 15 => 0x1a9dcb6a041a3e1a6067e990a1c6c100fec75042968ed90a8106f068ff6db9d2c1068f0006bcc1af406bd41af606bdc1aba06be11ec7c018e3062dc1a7106c91f901a6e17e067e41afc06b901afe06b941a3800cb8730419ea2350ec065f9fc41aee7f9064cc5a61969d2c17ec068a41afe06ad0e5b10ee117c32ea4ca4106bfc1aaa3f1072da8ec7b04cd0006bb81aef06bc01af206ad41af3068dc18f7241a65069981a681819fc07d063d819f0daec76a076bfada81068cdd8f10ac1068ccfb6d97b12c1001aeb06bb41aee865c74b041a3206ae01aad1b2fec871904584006b981ae706ba01ae9dafec7a04f981aee164064e4006b981ae706ba01aab06ba7b2e1c64106bbc1a340ee068ec1ab306bb84f41af21ad5e226becb6549076bf2da810a000dcb66072e3f9ec1361671979d2c1001abd06af81abf06b801ae106a901ae24650ab7ad5ff766636068d41a3606ab81ae8068e58a41a30768065a44e01a310659c8066c81e3ae1952410699c1af0b865419041ab900dcb84041a7d067f82dddfc1d019b2061f81ab60699c19f600b4215041831062d59a0183e5a2069cc1d825504201069d96dcce81a69dafeb8a041d8fb01dc006ad81ab706ae81a7d06aed6e01abe06a8c1abf068b81aa6069e0af8192412c068f83a1d148a9dc76a041ab3061dc7421904185406ba9db85a05789784006ac81ab306ad01ab506ad81a7906adc1a235b406ab95b4406ae81abb068a81aa206a91d881a74068ccae81920068b44a01926066a81a3a79db018f30e40649418e50649cffc18e60853b3063b4006ac41ab206ad01ab506ad90e46b818a1061d56cc18ea06ae41aba068a41aa1069dc1a73063fccb41aa6081925068e4e0e32f6113001ab006ac41ab30649c1a7c067b01a2c57776c001aaf06ac01ab106ac81ab3069d81ab443742507d5b1068801ab7069ec1ab80689c18ba06a8418bb069c41a2b068c0adc18fd062f01a2a0e51250648c18be06aad5a81a37769063c1cfc38418e20ee0648818e30e6064902063a913b02f430192676b067ad5d8006ab81aaf06ac41ab2069d41ab34365a226a0dcba880418e65af0688c1ab606ae019b6066fcad418fb06af019e20f20ee5ac0f51fa2019b006af41a73067a019ea0dc8538076bf2e281dafec8a072ff9da81c85e74b07f9d08641001aa606a9c1aaa5a806abcab819b738e9c5138001aa506a981aa806aa41aaa42d0f3430067f41ab00d0d018e90ed06ad0398006a9c1aa806aa50b07c419fc06abc3b03943bc1ab34818e80f285db74a04006a881aa306a901aa506a981a6906a9d0a91069f8197a067cc1aab069c81aad069d2e171d2c106388b9a8ee14a8177b0bf00cb723041aac06ab838036a4c2010e600953020767b216815ab852c71b04b001a7a069ec1a7c069f81a61069fd0885dc186a42b42657c0699c1aa3067c81a6c3bf069d56a01a78
  | 16 => 0x5bcc3bc2e419e506dc99e81aa606de3b6dc42411a806df11f32bf6e281c3d852a048936179d2c10e1001b6606d9c1b6806da41b6a06dad3b81a7f1bd0c1b6e06ccc1b6f06af81b37064b81aab6f306ca01ab927a36e4fe068d0dbd5c08f85f019f24bc6ee3adca9d76b05e5a0001b6406d941b6606d9c1b6806cac1b694ec2614f57f30648520087656041a7c1ba12706dac1b3006db01aba47106aec1abc06cd01b355a5063f80261d5010098652041b2306ad1aacda419af367068bc1b3c06985aa43ac7b03c0dbc38402e194010dae0c067b01bc1f86c4dece9c1a6b66e067a8988784036a4c01121061e818c2e469d1ad7950277454001b3e06cfc1b6206d8d3988eda907d13bdfb419ad675641b2b06d9c1ab606cbcee928d6a0d981a2c6ab067b440cb9538041b3366a095e16a8ad89b4006cf01b3d06d801b612393e31e737a7eb069881b2906cb09fcd99dd4da0db54b09f863e214dcc8adde99b04f0182f001b3b06cf01b3d06cfc1b2206d807981a7a069e41b2806acc1b2b06cb01b2d068a419ee06cd90859a72fa1da81669061d41a6f008710305091e8daac43633bf3656775296e00feca380727a1da816a7001b3606ce81b3b4be46257146426e7783a026734006cd41b3606cdc1b3806ce41afc06ce92f48c99ddef9399f9002a58c8100a9634041a6c1aa0f7381b3b06cf11841aab06ab01b2306c901b2567f06a991e0b84ebc1b2e06da41af522f066fe996e0ac106880ce89981841c01a3400a9530058fc6f0cfc9988cc380186c066ec99ca066c56dd543d56c5f5643872b049a1ac02a590e010fc95380403f2e50106f0a70f7d96e74b072b619681cafed9a043f294e01001b2806ca41b2a06cac1b2c06bbc1b2d0fa66a7b16a10ba06cc01b31064cc1af806be41afa674069ac1935067dc89019b41a3068a019b206c06a9a8ee18a81541b3806a88a58806500ecb8504196167010de05f41ae806c843b18d0cb81861068e0a5ac068ed04861e3a9fe76a046b82a588201136134001b2406c941b2606c9c1aea06ca0b066c4d0a9871804694192d06bc81af3064bce66c068e8dd01a662c69b2db9d2c11aa1be001b2006c841b2206c8c1b2406c942c50841b29069e01af1081a38069901a66065d01a2217f001aff06c801b2106c881b2306b981a3817606ca01a7706bc41a2106be82b8197f001afe06bfc1b2006c841b2206b941b234a6069f0566067706c981b27069d81aee06bbc1af0069e41a3717506b819a81a3c066a81ae41ac06880de81af962c62d060e490ad571065fa56e192810ad0770ecb658042946b62c71b051c4722820006bf01afe06b841aff0086545041a7106ba41aea1f5068c41a3d
  | 17 => 0x41b665018b6069c89ecca0eb01ab54771bd066a4ec81bbe061dc18e606acc206ad9eb81ae96fc06ae55c41833065d158ceb90a9ad13f53e91b0fdd7e8abcbb8ba0bbc006e8c1ba406e941ba606e9c1b6a06ea14aca801a77067b41aba061081bab064941bac06bec1b7406dd41ae6069e819b0068bc1b380620638c1b7606ebc7981b6506ad419c9e859ceac1ab4066a07e41bbd1be063941ab85291a423616606ef10a41b7e6e1001ba206e8c1ba406e941ba606da41ba752a27f40c06006ea81b6e06ead2c01afa06dcc1bad06dd01972065992b96f59981b3706106206d91206bf81a7006b9c197300dca91041aa13a906c891d019ad0638c7068b5ca421f81ba1b91f7067883f41aaa061f0186506eb99dd9e819e506af01bb006acc18ba1bf226060d5ac1923d603ec1bb36da001ba006e841ba206e8c1ba406d9c1ba5528781ae306e99a881ba8064881b6c06ea52b81af8066ac7c41b6206bf003b6dcc1062c54941b20062dc18715fb0618727fb62812787211eb667062e70f618a81ca8eb7b041838062c0006dec1b7c06df41b7e06dfc1b6206e8148c1ae006d9c1ba44a906bcc19a606ac93b41af7062b419bf063c818e1062cc1822063d18b4ab0183d0c964180403b6a1414ac27327f6e6061b138aea5886414e22b04e3001b7706de01b7906de81b7b06cf81b7c2745450c1b7f06d8c1ba006bbc1b6806da560659c706ce41af3069941a7706af0196846a06be019a35a106ab93a418b9063b81ab01a2063c018bc4ec17c5a40dca958041ba93a217a63f1a0067a0006dd41b7606ddc1b7806de41b3c06de89c818667fe4c306df41b7e06bb81b6606d9dafc1b2a501965541b37060801a63068841a7506ae8196637d06a981af6630066841b71062dc1825066887b06a0e842565705e81bae062e81aa71a0001b7706d3a006b805069fc1ba7744d85e0006dcc1b7406dd41b7606ddc1b3a06de09c11381b7b06cfc1b6006df01aeb06d901b654858402e619c1481b34098650805aec1a3f069c4197637906bc9190197d062cc3e479c1b6f185522060801ab15b37fd06db0df43101a84cc032e8c8117464006dbc1b7026c06a9938418f106cf138d3d56c4186223e5b95a56a93ad001b6e06dbc1b7206dcc9ad4f89c018f006cf976a87633ac4e0613d08f4006db41b6e06dc01b7106dc93d41ab2067a8bc068c1b3a06cf419b14e362206b801aa43b44e60ff67d3f3001b6c06db41b6f06dc01b3306dc53d09a51e169c1a6006ce41b7547a06b901b3d06dddfe01ae806bb4dd01a3a7fb1e8067a47b019b0069d41a7e06a8c1b7b067e07c432a4c201
  | 18 => 0x106cc81bab06eb01e419232c1e81b7c06cb41a2806aa01a6606ae8f8cf89ccc1bb61a02723e80679d3fc9cc1a640c206b952ec3f82f4006ee41bba06eec1bbc06ef41bbe26a067a8b14306f841be206cc41baa29bec19be065c01b7b06a9c1a65725066acf8443e70698c5802ec006ee01bbb068b1d941ae32b00b1001bb706ee01bba26206efc1ba30770663e022e001bb606ee41bba06bedcb81b2e6fe3e4261001bb506ed81bb706ee01bb906df01bba53d2b20731c1bbd06e841ba206ef81b2d06e981ba707406ddc1941d41b31181aa306ad52a0192c3b46ec6fb060f05066901a2400b854505ef81a7206be41bba0757e043006691bf01ae972123f094a84f4ea81a635fe001bb306ed41bb706de81bb853b33906bc81b2b06e8c1ba406e94dbc1a2106a841bae091e41a6143406d801a622e0068f81a666e16e2063b81ecafce80006ec81bb306ed54e8abc1aa906bdc1af04fb56306ea13f0bf8006ec41bb206ed54e41aed06df81b29065d403b72c4106eb8006ebc1bb006ec81bb306dd81bb45372ac06d38c06edc1ab506dec1b7c06ee01b2706e801b6406e063bc1ba216206f06dc41be57c1b2b06cc11069f4a98ccd2881b2a066d018f1242066ec88019af3b9524066f06c0192806498006eb81baf06ec01bb106ec81b7506ecd4d8aad7a451ff06dec1bb706c981b7f06e801b2106cbc1a7c0ecb768041b28066e42063c94f8197d4f2065ed48d3ccfd02995b1be8f9d7ed0b18bc3067846d819e7001bac06eb41bae06ebc1bb006dcc1bb15345b806efd7063b06b81bb506df41b7e065cc1af8069e829419b80648d5ad9d4f9819bf42b067821cb2c6c1067946d0006ea81bab06eb01bad06eb81b7106ebd4c8a9ced87ec1a7e064b01b7706ecc1b2206dec1bb506df0ec14c01b263b206cac1a7827906c9419b60819b73fd065e0197a063bd51ab064859cd8f019fc066f47a419fd066f878419ff06790fd031f21b21b1001ba906ea81bab06eb41b7006eb94c4a98196d4ff4ef066d5d06dd81bb206de41b7b06bb14e81ae94ee06e90a853c84f57dd3cd8ad7bcfcc19bd4f54f60678dbf93dfb72c4241001ba706ea01ba906ea81bab06db81bac52f2a406bb01ae66e306eb4ca803ae1c01201b7306dd81b78060d4197642d06e84ec1fc1efcec82068d8ed53f13b13c17fcfc18a53cdbf1be1bec006e941ba606e9c1ba906db01baa3f846d06eb819b006dd8ac17ec18b72e92ef2f0001ba406e941ba606e9c1ba806dac1ba952c2a10c1bac06aa81b7006dc41bad06bf019af06dd01b75063901b771e7
  | 19 => 0x49e49a45070849b84d65e74b04ac09d10b89e4af4dec006fc81bf306fd01bf506fd81bb906fdd5e980709818e2389289b81af806fed4801b6a06f8c1bfd22b2724b406db8193c4fe62d6b6066e818ba1ad069f8196a06df5e8d99818b90659018e77a877a181bff7ac6a5c3d652a049db2bfb5a81cafeb7a07597ad2c106190006fb41bee06fbc1bb457595a872a041bf506ef818e00639c19b07a3001beb06fb01bed06fb81bef06fc11061d1d9070c206fd01bb906ee81b6306ef1ed81b3e06cb819f806f941b3006c8d7a01ba0275064f46b07901b3742606ff8990193c26826c001bea06fac1bec06fb41bee06ec41bef401bfe12f062e9d8c606bc0196c06fcc1bbb22357006d981b2d1e41a5065b81b751a306eb4193c1e7063e47a4006fa81beb06fb41bee3c206ee9d881b2106cb01b2d001be806fa41bea06ebcf9c9cc206cb01b2b06aa819f44e37f2001be706fa01be906fac1bae06fb0b90d726578061d819b75730c1b3806fbc1bb406fc01b3f06ee01b6106ee5ec81ab606f89bf91941b6852b09c8c19f327506bf94e41f01873064ad4ec1e5a062e8006f981be706fa01bea06eb41beb56e2e327108f941b37061d419b657206bb01bb306fbc1b3e06ed81bb706ee0ca576e446106f843851898e42a41926420060c9c8c8a4fc16941966060c1ffd1b0fd41894f14b14fdbd81a2a062e58fc1a7666953073c53173b533738001be506f981be706fa41bac06fa95b4b88b0c1b3627006ec81b3d06ed95d819b557152a06f8c1aba06d8c1b6006af56c01b2906bf5bf1cac1a3473206a8d1858e01afa09353b16e3bb069d18bc006f901be506f981be806fa4a12357006fb41bb506bd41afc06ff81a330a706a88006f8c1be406f941be606f9c1baa06fa15ac906ca01b340c1baf06ec01bb43e2068c96f81b3f06fd01be112a00b842104193917d066981b6f061a41ba506bf98b1dc41ba706e98006f841be206f8c1be406f941ba806f995a47061a81b26081bea06ce01b3906ec81b3b06fb01af972b068d419b80f21bb06e9098019b50f706ad9a841ae306c9c1b2806695b801b29067a83f019e94e30f60f8001be006f841be206f8c1be406f955a0606bac19a873937c06ce01bb106fadeac1af80b9067b436594e0146042912300db860048983fb61a0193d872a04ad0006eec1bbc06ef41bbe06efc1ba206f801e4d1c5081be306f901b3306cd01bac06eb41e8192431bf419e0268232062ec1ec1b7d068a4186606aa41abb72706bec18fd068bc4981ae6001bba06eec1bbc06ef41bbe06e841bbf562078306101be206e9c1be3
  | 20 => 0x4193806f90193a236065a080aa0ad0a91c1aa806bdc1b7e067d81a2906df419f006becd069a87a87893c58890e41b6453b5af433066c68f710a812fc3bb7104241062c6dcb106c14f23ffa3b752a07b6dd5241001c33070d01c35070d81c3833006fa81c2106ea81c2206fa019ee067f019f006de00070c81c33070d81c37301c3b0708c506c800070c41c32070cc1c34070d41c36061cf72995241066841c3906ff81bff06ea01c212bb658e97a01afe06dd7b61d524106dcc3001c2e070bc1c30070c41c3206fd41c335b66691c1bfc06ff41ba6070e41aec06dcdda81b72067941af096b875a053957d92e019a506ea0372e4e01965b42b07b2dd524193b752a0418a34e5001c28070a41c2d5b0325663070ec5066a81b7f5ef2f70678d6b95e800709c1c28070a41c2a070b0c903d4a52f06bf8306fd41bf606db3b2e1d2417261d5e16ac1bbd06eec0070941c260709c1c28070a41bec070a96b4c881ac7cc1afa16a0669c1bf106fc81c2e06fcc1b7d06fd81c3042b06e84197506bcc1bb02220751818b16605ab2f4081b7206ef8197206799ed159c1be0001c24070941c29321081b2a06dec1873066fc19e11818ec1a77eb001c23070901c250709c1c285ab7fe63e081b3a06de81b7d06e948b8196806df81b675aa061fc0070881c2406fa56a81a1ec5ce58f4187e06f981b667bbedc8719059aca941bbf001c20070841c23070901c255a82fd3b362c06c981bee06ddc1b7a3a40679c1970063fc4064841862064bc32a50b600963020419ba065d9db01978531001c21070881be50708c1b76070a4197b06dac197a065d8006ff41bfe06ffc1c20070841be40708969418c8818a81c3006fac1bec070a1c901bb606da819e1da6eb4b05eac187206f808b41be106ea41bae66606ec41bb3001bfb06ff01bfd06ff81bff06f881c205a32f806106db171d3101c2406fa41bea06dcc1bec070981bed06d801c2f1b60689d2f402594c01065b01bbd1f506fd0197206590197f06ef9e7677a7060f019be06fd8d901bbf664a9c875a059e41c2c1f7001bf806fe41bfa06fec1bfc06efd6801b7606da5411006f901b7072f067801b3d06dd01a58884d81a2456a065bc1b3e6f8065c5aa819bc06884242456d5246bc07e001bf706fe01bf906fe81bfb06ef81bfc57f3f65f206bac1a2306da01c2006dbc1c2206fa51c91cc1b73569065a0196e6320a26e0069a41a2a236069a81a2b22e069b01a31d9eb86a041bc8f87f87f4006fd41bf606fdc1bf806fe41bbc06fe95f5b737061f9db8b34406ff948c1b6d068801be506f981c2076106da01b38068894858c1ae41b3a06dcc1aa106cb418bc0659c18e0064b51c4a8dbf49cfb5d952410b077c
  | 21 => 0x57060e05001c7e071fc1ca0072841ca20728d898dec39093290a4071a81ca706fd81c6f069b81a6206dd41bfa0ef06db01be3070a42941c61067c018b906ba01e4183f071e89ec19851266b9070b06582101cb11e377e001ca0072841c64072881ca8070dc1beaa87cb4b04182b001c7b071f01c7f071881ca077a072b81bf206fd479419e006ff4182a063c41c396b0001c7a071ec1c7c071f41c7e071841c7f6220e0062f019eb068f41a3e06dc41ac1ca35a806fd06fc1a6112227407094e33d1c19a95b607d7791e4063c16bc1b762cc06bbd7bcd5a60fe001c79071e81c7b071f01c7d071f98842fc321d960132307e3002a5944106edd6941bef071a01ca227106db81b65069c01bbc060c019e9070e9f060e019a60c19f0070c42b01caa2fc0729019e8062e418311bc10ce8cf16a97b16cdfb168d6b03eca001c76071dc1c78071e41c7a070f41c7b5fe0bc32107c06fb01c63071fd6901bee071981c6706db41b642700e7067a018b1070e419a57917b2301ae0060dc182306ef06ec1a642d7b1cac19220795a2066d9ce9ab8bec9a8500ca8710419ee5a75a824ce361fad2c1063a88fd6c30f6d0a81116b41ae8180071c81c73071d01c75071d81c39071dd7e82e3b21d0641065a41c3d57f06fa41beb5ad067a41bed5ab06db6a5ad0ac106fec32a18e0106b9168618ad06c1ed86549043c40071b01c6d071b81c70070cc1c715f40b26a7063d41a3a067b81be3070f01be6117897c9795dcc1861066c4ce01bee2f07fb070c00071ac1c6c071b41c6f071c17ccda17f018fa068ec1baf063d18dbae5952417a6071a01be0067b01be2070e96bc4060ac1bff063d9a97b72dd24108ce08f57bccd419f8060f88fd1f00071a81c6c070bc1c6d06390183f070e419b20618800719c1c68071a41c6b071b17bc18f0070d41c36070dd95ec1fb068d56f40071981c68071a41c6a5ee068ac1841c3506ef8187006eacc061c81baa06ca1a4f161a8418a8001c65071981c67071a01c69071a97b42ac1a2a064d41936070d01bbd071c01be10b606fc0b00a87600498418257240b406ce45cc1a2dcb874190436e18e0106fdd5f8506ea01a26069aee1fb12c1095885f05c9d800071801c61071901c2707195588183406edc1bba176070945d218f1cac14a4001c3f071801c620718d798ced7bc1a2e06e89e8018e706ed81c2e5a3067d5ea82bc7bc79c45b47ff1f21ead87ec4b06e0b106c143d001c3b070f41c3e070fc1c6006e801c6606dfe4ee1ca81067c4f001c39070e81c3b070f01c3d070801c3e5e133607f06cc15241b3f070941c620709c1bb0070a01bb1070a41c2a06ecc1bb767437c06ed41b27
  | 22 => 0x1068fc4901871072981ca3072843068f05d9eca6a04ca40073801ca72e56f9ca7eb4b05ca41935071b0bc00072f81cbf073801ce1073881ca50738d998eedd067f83841bb51ac321fecb849041ce6072ac1cac072b81ce806a941c22069b01bab073b01c2a068e81ab676a225061b01933068a178e9d72d2c193dcb2a041a7f064cf6a3ad2c10da7538064f69ca8106bb41a60a72cb1b041aee130001cb6072dc1cb8072e81c7d072ed8f83f16dc1a7b1260ecba88041c2b072901c2d07380193c071801bb8126068b419322fd0738c1a3a071a81c630f9071b1a068b16d43e96dc1e40072d01cb5072d81cb7072e01c7b072e58f0ec43e81ba9062f83069e41ae0072f41ca3070b01ca5072fee1f2d2c10ae1a11e4070801a7c06e856d01a7b068ad6cc1c680f506ab01a385b5071a82f83dc1dc1b222fb0f8001cb2072cc1cb4072d81c79072dd8e8ebd1062f0406af81a34071f81c7f072ec1c29070a81ca3663065841a6f062841aa2061cc1ba05f7064f81aa006ad5bb56e41b776384a33a10639c3a9ecb8a041a6906f074375001cb0072c41cb53ad3c2ac193f069b5fe01c27069adfbc2b81980072bc1cb0072c41cb2072cc1c76072d18dceb03d4e06fd01aa000a9630043071e81c7b070941c26071f81c2806eedec41a7c060f01c2a061bcb624066d81c3906e8c1a2606aa1f070c01baa0fe06c8c1b2b06028cb81fc193a0fca6380458d6fc5942bc184dc49e05060001cac072b41cae072bc1cb0071cc1cb16340f22c1a6f561069d01bf1069f41a717ab2ed637070881c7b5ba071f41a73067b8cb8bd01c370ee06a94197363bd9ea86a042d9f06e800361d80106eb46166065d035b676e12e065fdfe07d01f1736d064801c3f5e66d8fdb4109041afe700072a01ca9072a81cab072b01c6f072b43b875fd068a81c74070881a2162e070904dea1fad2c16b9070c81aac67ae99524106e8968c18fc001ca762d11b801cb8071903071980072a18b02bc1bfc2ec4aa2e506fa800728c1ca4072941ca60729c1c6a072a03a4183c060c81b7706bb41f81c7006fe81bfd36f070941bff7a3067a01c2e06dfdb071b81b7e0c1ca13267a21fa001ca20728c1ca4072941ca6071a41ca70e832d0a80c1c6e071bc1cab06fe81c7306ff01b7906ff81bf506dc01c2d06fd81c65067d018bd070c09fc1a9e0687467ec06bb181e9072cc1ca006eb41c2f1e77a1201c6806fc87e4183132506df837218e01001ca0072841ca20728c1ca462832b0a60c1c6c071b41ca9071b81c6f06fe01b77070d53f81bfc0f1063f41c63067c818bb0649c19f906811b7bc581aea06185894206388192c0723255b2001c7f6276ba501cb2
  | 23 => 0x419ea066881abe483141ce8071c41d24071b08f9cd01cb306c074b12c529c1cba06badbb82062e99f82e42e0a244070fc18b25fa1c0073e01cfc073f41834073a168cfd01c23001cf7073e01cf9073e81cfb073f19fcfd01d819a0061c0306af10074801ce6625071bc1ce8074881c6a06f941cb10648c1c6b06a2d2943a59f1bb0fc018336235a2001cf6073e41cfa073ec6081d21070ec1cb0072001cf5073d81cf7073e01cf9073e84ec1d002a61c010679019e506ae4d071ac1ce3071b01c6e066f41c70239065c419f5071fc7481ca21440a0079070e41ae5062d42d01ae60b3070e825f5070078001cf3073d01cf6073dc1cba073e19ec18e75f5071a81c6d073f88a57cc1c6033433bd9ec86a050fc2d14dc0073c41cf2073cc1cf5073d99e4fb81c1a886f81aae060e4197a071a01c69073f18d92a418303b33f133906ed84d829c2b0ed02d0ed40073c01cf1073c81cf3073d01cf53ed06f0d963080419bf065e01868073e01c660719c1ce0071881bbd13106adc6f129d1f568418b006bc81bb40a50aa0ad0b23b3001cee073bc1cf0073c41cf2073ccfac18671c1cf7071981cbf073e41bbc063e821bc070ec1ca806ad83130200073b41cee073bc1cf0073c4fa84cc1b0181c072e81c65232071811ec1a15fc1a7c062b97a81979065f019b706ad5bfc19b4066e00073b01ced073b81cef073c01cb3073c4fa44c81ac19622be065d418650087427044073d01c63072f01cf6070f81bb900b74200402e1088122e069841c3d2bc6b26f173d072b4197806ac41aba066c019019b45e66fb7260678019e1001ce8073a41cea073ac1cec072bc1ced6703e512e067063c8555706bd01bee072d01cb5073c41c60072e41cf306afc6d81c3506ed81c64073d81ab006ae41a60071cc1a32066bc4a81ae1063069b41cac2e412c10307288206acc193e066f5795be9c9419bf067800073a01ce9073a81ceb073b19bc4b41d019b7061073c84b01c6332f071c9d001ce60739c1ce966e060cc1cb2060d01c627aa068f58ec1a3f001ce5073981ce7073a01cac073a99b41934070d81c7c072c41cb3072d01937071e81c610659419627a9068f98e80073901ce5073981ce7073a01cab073a59b0f844a818dbfc18ee06aa53441a7506bc01cb0072c41ced070ec1cb3072d41c3e073bc19e21b206aec1c6006ec81c310698419e306ab01c6f06af48b019e5071c8f5ea0dca7680419c187206a9c1ca4201a11cc196a081c7a071e0b071d4193b071c019392f4001ce20738c1ce4073941ce6072a41ce766a3bf1280611b0063b01ceb072cc1ced06aa81a3106ec01c2f
  | 24 => 0x1001d2c074b41d2e074bc1d30073cc1d316b41720ab382072881cf8073e81cfb072901d376e0071bc1c23074981aaa073b41ca86bf535061d01aa3074c81afd070e57b81c2406a9018bb072c01ab1070bc5c0dd04171001d2b074b01d2d074b81d2f073c81d306b34281710aa3471138c1cf70728c1ca4073f01d366bf071b81c2206ce01aa91f807e0729daf81afc074e81c78072d81aa2069b41c387b806a8c1cb916d37b0708c1ab01b016f06b0feca6804dc85bc1c363b2de81069d00074a01d29074a81d2b074b01cef074b5ac05b829ca101cf4074c41cf6073dc1b33072841cf9074cdaf01c6b06ffc1b35074881aa6763072901a3a6bb531061c01cb3069fc1d2e06be41cb6061a81c603b2070d4187416a06c84de17a81b231ad379270069c81b2562e073a46841aec068a82cb1b0419fb36f93da82a040074941d260749c1d28074a41cec074a9ab45ac2907073c41d2e073cc1cf4071f41c7e073d81d30073ddae41c6806ff01b32073fc1aa307285ae14b8186d00ba875041caf069ec1a24074a81af5068ac1c3c07f070c419eb374068b57981a7c068b18ac19f8067e5fa0dd8dcc1a30067fd6981d31dcea86a0419ffea8fb7b0419fc7345ffdcfea6a041977a65eb4b040073fc1d20074841d220748c1ce607491a9cff01f81ae4607181cec071d81cee62d071dc1cf0064ac1bbd071f01c64060ec1c72066b87b01abc06bbd2b41aba06bc5bd16c4183606194186c5fa5b74ff63a0087411055e8f887b419785ba0d6a58a9ce43bddad1d81c819353f21f5ed97549058b40073f01cfd073f81d2007485a901c770709c1ce9073a81ceb071d01cec0e80e90f35fd4fd872c41b043995e93914d59c5ae8a917c178cfbc19325634f6001cfa073ec1cfc073f41cfe073841cff3f706c981abf4c20748c1c71073a41ceb06fa19b19fc1ab5072bc1ab7072c41ae206bcc0073e41cfa073ec1cfc073f41cfe6a13f613f078
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 25 500 25 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 25 500 25 CC8.checked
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
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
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
        exists_eq_left, exists_eq_or_imp, v292, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
