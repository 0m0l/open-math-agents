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
   [(292, true)]]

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
  | 0 => 0x11731be07afed64290403b72cc117617817913217a17b0fa1bf1a212b06f00da6420403b69941185cadd90824117a1a1cb76549045e06886944d84dc68469c6ac4e06b4c07c1601ba16200da864044e84a038256a1d2810f60f81281231260059459859c5a05a45a81fc1c42fc5bc4a85cc3cc4b44c41d7fb6dd2410a70a8cb7420904284280a00cb423042843dffb710a410076431043d825d0c60109743080402590d010a96438041a6a76dda810f21330e50f81350fb0f30fd0a16c3ac28028d907b0a20a60a50ae0b10e6004e84ec4f04f84fc10c842011730743218045983984801dadd320ac1b74c32b041e72dc84241fedc82907fb70ca41654721b043721da01654dc3b043b594601657321a0480ee0eb14397f21d0a410db876807b6ff22c1004ac4bc60f21c02e1d081232e1cca4124012812c874dc3b043b8261d0601cb7410906dd3086c1095410807fb708641549873a061cf70ac1003f83fc48048448848c960712c12d0ac0e6304e0190c86010bc0a0a64b32b044b6e9950e41fedb3290439a9936cec17029828000f80f90fa0fb0fd00643210402a590810096545042e84902f6a6e1da8100ba96506ea58ca410097646042c01cc0261d1810d96438042590c2010964318042610860100ed965044fb874290449c283edd0c641003a03a43a83ac3b03b400000fc106aba64209043c02b03d03d41d02b819c1a8295d0ec86c100b74230402dd0941079fedb4290402dc84c107812b874b21b040372d1810af0691261210b70ba0b1602aff2dd0a4100cb745041e81f41fc1d7fb6c8241fedc209061d2c82c1b43c20b06a56d0ec10d94dd06c128d062002d82dd4095310804f0bf865b43b050c7082c1631740b043b61960186dc43a042618c601002b82bc2c0b0b80bc2994dc86c1863b21b0426194e010ed8638061976d2c1002a02a42a82b4261d8e010b5763b21b042d8258c42010be315420a043942594c601cb4310905d96d0ec100280284288290296e990ca41cba6429042a0c0660e30dcba8804d00b8747043ba9936cac11fb7f2ea810bc33f2e10a410da86580419c372e1a01b86542904007507607707807907a0eda6580428428c00001bc16ee9950a410a847fb6c86410600e300dcb26041b7f2c842410eda8680470ecb768072dd0ca410987438072e1d0a41874dc2b04624006806906a00b8760072e190a410065427041cc1d3b7f2e281cb765290401d908c10ed876806a372de81874db2b0596a1d28101d79f06006106206400987620419c1a01a42a61da0106906a007654104000023c1fedb98907fb2dd24100dcb9604372dda010dc976805c06406506706c00cb875041508420106b06c06e06fa9dcb8a041c01ca5d72d2c10730ed9518043b654e010ed9758065f72d281097421804a0eda968043b6a5601ba965490656990e81a95b21b041ca9b72d281ecb2109041c803b6990107307907600000003c1000001f04000013c1000005f0400001fc1000009f0403b72c8100edcb00402e1d88100b9870040261d9010987618043661da010b9876804261d9601098764806dd950a41b76543907fb6ea64176b421a0403fb714100ba9770402ea61c1ba7654907edd95241095421804150c860100dcba607fb2d0a4100fb87507b6bedec1b764329043729da0195dcb4a07b6bee2c1ed9fb8b040369d901098643807b2bedec10da8768043b6542010da643806ea1d0a41659874a043b6596010096502065b72d281765b20b0425908601fecb20906ea190a4164dcb2a069932cac10eca868043b590e01edfca6a072a3edec1
  | 1 => 0x12281b80f306c383aa5da010b2ba97439046bc4ac2ad11e11ff0074312048841861d76d2c11545d082813c031080c11601a4008f48f88fc9809849885dc2b81dde26b26c2241eb2250740782ad643e87883d86841f8261d46016b2e10ca411f20683418cfb87c42b043e8b2331201b807d00965120594dd0ac100531020436a54601095321806a56dcec117dcb73109072d0c82414945cc828112a008c08c48d428801d0848123d00b874504261c860157f2e1ca415831617b2e10824114022a22b22d1f0cba984906a63712c11af1ff0089c8a08a48ac8b0194c86012351edcb8754904261d4a0109875380401d4c8413c3ed609873180570088088488888c8908942e1d92010b87658043cc4ac78c8ac7946b07983d3fb6e12411e60f500b9843042e108601602ae5d6e12c11f0657421a06a5ee12c10a96518042a5d4e01965b84b054dd086810ecb96806e5f212c1fc8432907f2108241659843a065ee10e810653108042a5cc601317420a0401ea1b61b81f2007a47bae1d0ca411b01f017d1b40079c7a07a47a87ac7b03ac2c01f181ac1f4175546421a048d86bc7ba964390436e5da01cb87439041cc2e06e7fb6e0e41974b83b0401e01e11e21e41e50bc22b176107b86a02e06b82f45d4015040811f90965108042d42c401bd1be1bf1e01e11e20b92281731e70e98768047a07a46887a85a8690f00b7433041807c6ea72e2c10e1226964db3b0489c2f7f2d0ca4116d13fe9fcb8a0468d5503fa5960116996ed74a06ea195241743db2b0426194601162765b21b0401b01b11b21b41b53c195c1be1bf13e1780ac1660987428043b5d2cc8681582d4300dcb36043c02a85885a970751e716d601e429c1f001ac1ad1ae1af1b01b11781f716228035951411b51b71b81711b91ba1391731bc1e31bb1f200da98704035d94c11bfedba989047885dc36a596011e21e6507b07f42ec7e403b5d9010e20dca86805fedfcb7a047f07b44d87ec7e001a31a41a51a816f164545a46c46cc5cc6f05ede0068868c69069469869c021d910158d1ad1ae1af16916000d7641046d87a90200361d0c11e6a9d876a042acb17700dcb840767b2e281384f05d2e1d0824106b138874cb2b042f45986ac6a86d05a42906e44b02a42b83cc5d45b0017917c17e1610b70891300a6005e05e45e85f05f41d04b869869c5801c05981d44b4359042017c6c591cc868106206d065005d45d85dc5e05e89204ec6904f6ea590a41133106fc4a81b03aa59601a9ecb8a045819127005c45c85d05d45d8617e0ff1391a71bb1b8084a01985e419c494195b061780170171daecb8a045984d44fc016e16f170171172
  | 2 => 0x43b2196017f236dda81a9edc8a043b7216011f3a9cb76a042b5e00ca654042f0032a14013a8ba85429041942615060100a7325048bae9c8424100cf8d881ac1a8c94aa4010c40c106bb87410904bc4033a33b33e38f37706f072077181fd1602cd45428d60a55c2982b4033933a33b33c33d33e3620690b43672e732136e23506007200edcb6047d7fb6e5e411aa2751ff3713c36e596010cd9c1df276dda8123b07a0a955f0601403343353380c96518041c01a0d848981acdc3ee1cca41488cc03313323333353360c8765804032e1cc100c9654047d8da0250c86010a43218041888a182ba2f406e33d00edcb1045f8d90b0edc94807fb2cca41654732b0460a1cadb76a043b72920106fa4c873a041c0021cc94107007700c8cc90c98d80633006926f33906695c873a04700c84c88c8cc9bedc8424132e2e81effb74109047f802fe2ff32133b06436432b06194ca73a04cceea1cca41ba73109043ec02fa2fb2fc2ff2b00753cca0b8bedd0ca4149d950ca41335ed8fb7b07b23edec139361b95c874a0402550d010954318048fedd0c424100bc4bc8bccbd0bd439002e1d0c1ed87429048b01c0a98021d08c1874b32b04890bd89ac1a03261da012f92fa27a0edcb8804032e61c11f1ec9fb8b04bf803b721812fe22700dcb430432e5960100dcb33043b2596012fbfec842907b21d0a4132c765cb4b0402ea59c1c9d876a0432a1da010edc768043b725601ecafb8b043b29da01403b729a010edca98069972d2c1a9c876a0438002a59581202a54c6010ed95c743a0657210e81657431a071d36cac1843b21b048fc02ae2af2b02b21762e844af25532cec117c0a954180402ab2ad2afcad876a0729f6d2c10eca65805969d0e811ad0e02e100a98a9caa0aa4aa8aac7809a89acac8acc9b0ad09b8c0f706a2bc276064210804c2f51c8bc3a44a8bbc36a5da01144d0baeea5d0a41189f02fc4d4bbc31a727b2f11f70bc166165089807983b09bc88c02a22a52a6262185848c08e89905887a079c7a87a47b47ac02a12a500874250432e1da011232291fd648b6e1c84241124874b42b045b47e86f04907e4223a23d1f023f22d009f09f4a848b87d89907dc6fc9a0027b27c27d27e27f2a006d2711300ec7c980a9caa0984aa4aa89885a8894019508c10ff2b012926a0e10a200542100402e619c10ed97680550dcba68049aeea5d524150a0975218044f49b4494036a59010da9618049a4ae43699460196b421a047deea1d4a410b8281b6a1ed0ec1a65b43b041e81b428428c026c26d2702710965218041d5086011a41e42742781f81f4637421a041c42e02b2196d0ac11a71271aa1402594d011e51e30741e4065fcb4209061d7712c12222250099099499899c9a09a45f89e1623a1ee26e22922a27227322b
  | 3 => 0x50c90cd0d10d50e43846ac3e0eb90e89d45950f4ef8fe1194cdcfc018802e618014650f82ec74b421a042dd1e85bd1a82e0db4f9028d1a03c84d801d0c8c10a336246a4859402995141176a65db4b04fb85a0eb45cc4c01f11c08ac2b09471dcafb7b0403b2a10147e0eca828049d51e802a108410e0477ca4db2b0418a5bb29281e9fdc8a049bc042342442542642865ca74a041e41c85f50b10bc3b71960116647146643706b4730ec643807276a1a81ecfda6a076a3edec100ff0ff4ff8ffd081084ec8ef10d90941c10a90acf8cea8f90491600db877046f10c002dd954142ab765329050e10d86f81bc295086011e40a532180433a733c267751b20b048e403f53f63fa17018ffc4a8eed08e9721d28112043912c3df139131ca9db8b053c96db4b050c1188dfe1936cac137740facf6003f03f13f43f50fb16b0653fa2353fc12537e32543500ed9870449c1f50ec4b01b0184600dc987043b721a01132864cb2b0418d0f01ad0c9b165135ca6db4b0403ea3eb3ec3ed3ee3efdc8fb7b0403b7214137e0f33f23f53f63763b0edb7439050b0ff4029d94c1c86db4b041f88c8cf52a9ed86a050d0542acaed86a05a0ca64380449cda32769da8136e3ff00f80f84f90f9403b72981087643804e8cdb0e98dacdf45f3b6dd0a413633b70ea6438043faa56010eca95807abf71a81ca9db7b071936cac10edca580697190e81025aa1d281a96cb4b065b29d2810fa3f7ca8db7b0509403af3b03b423d2743751c1aa5936cac120a34c00eb4eb8ebcec0ec4ec8f9ced84a0d8c0261d1010e137233a3740b43e168b849a4e3613e9ba743290438c3a01dc3c02de5729d2810b53f01230a40f3067238065ea9fb8b0418f721cca410fea65806572192817c698cc47375c84db2b040372c8c11e9bb212812680a64218065932cac100e90e94cb8da0cc0b9402dd0d412bb18700df8dfce88ee0eb4cb190e1cac1c87db2b043fcb8590dc86c1731b20b04150c420100df0ae4ce8c98ca0037737837937b37c0065433049f06f8e90c90cf81fce9c42b423e082c818c1882ec3a8807600dd4dd8de0de4de89c4e80e88c8ccf4ab001d904413aa00edcb4042a5906013bcdcb742904e0b40ba0b706b0ea00dc4dd0dd4290ce09b078c036f3703713733743a83ac2fa2fe37d2fd3370680d82ad07800b7321048d8198500db4db8dbcdc0dc4dc82a550e013a540de4de8be8cd002a5950137b2673a150ed4cd42b880b10b40e406500da8dacdb0db4db8dbce8ce9cdd01fcddccc0de0be0cc8de818c2880261958137f0724900a674ccc1d15
  | 4 => 0x11603ba012cd2d12d92dd2e11a48b90c540d0b53811851ed1b4dd13a4dc0fc0de13f4fc8f807d802a1d88117a3e91f84721f913b078012c52c92d12d52d8922c42f491d92f90fd1e4ef8efcbb51ac02a5d9014e61793edecb74290402e9d8413b222c4ea3ed007432104ef8f8824634f73e41f01f31f4072012b12b52b92bd2c12c41b489cee4ba03ed2d8bc47852e50e91d12d44dcec13c47d53885d4da538471221b40fa4e91b10fd1e42ac1e912d1780f90fc1f12f90a34f295ca84a0428c02a108c11630a50e60a60a72f5012a52a92ad2b52b84fc1c41acacc1d0cdc1a8890a2ee1be46f4b74374711f637c4c59118c5c8d98f98f9c4f0889394ec05a98cb4b0423bd3a01700ba4f42f01333ac1b04e51e01e51741ed1b41b31210fa2a81290129d2a12ac888bb12d10d45c11c021723ab4cbbcb4f32290b916f012992acafd1b88a132404a54a64a74a94aa43b2201819b721d0a414694b14b243246c43e787d05b51b4d84f84f885f87a0b845bd380f8c3bc317006e1e91f21f54343e41f6657210a049d8894de0625b0128928d29529929c6fd0e06dd1a86e8ee4890ebc51e592e0ac130a3d04524d45565d80128128528d291295e1fb4aa4654664ae4af42e4682223754a83ad37807216933d3bd00ecb8507fb2e0a41fecb83907fb2e0241edbfd8b044c418ca94198021d904100b9764052d46e1d0ae02c11e5feca989050ca5d2e0ac11ef1f24e6170964b83b04380de5d0ee0ac11e40c9743804b1b813f1b000ec97507fb1d0a41a5c743a069b1d0e810a5310804298c8601316420a0658ee0ac10a963180404691b795cb43a040321d88143b821a046abf6084241c74d82b04046346446546646746846c1be005321004f8130f312a46c2a717746f4704714293f042a4771f833e369422074511e03c0bfcdfcf9ee9d94a414233784ad1a24ab0f10eb3a03f13a61791a447b22217e1a727a2261a8284b471a600965410450a9650804a657430a04a843b20b04043f4612e90f90bb1a50721b41b51b6010f10f4d9c36dd0e013f00e63f100a9652046cc5bc6c43a46883d804384394662a87c9ec18c043a43c06617c0c32a5960117f2e306c0b5010d50d90e50e803fb71011673fa3e23fc0fd3714703730a3a95cb4b04b846803b868b21f6d2c11700ec8768040430431
  | 5 => 0x548caf4ae8bb49b8057357457557657757857c2f752a4aa2ee48bd01b0aa16816854856a12c8aa4aad6a48f16a8ab4ac16f4accf2b62b72b82b92ba1d2d07f148ffb2c864100dc871065532cac117953f2f34e41caecae729f6cac1294e9c868120056d56e56f5705720074210055d95e938002594c814e10a96538042b05f84e4ad4acdf2e2ba95429054e9d06811710eca538072976d2c10159559959d5a4f949dbae1d0a412e84fb2a627952b4f21a8dc9eb8b052889e4c914948bc9f4ca13cd2a04b01cc05625635645655665675ad0636caf549c9dd5bd4a15c54a53c14a8b8c014c85010075427048a54a4ff51f4cfd1fd5f0021cc84106fba98329041c19c95db4b055dc2e082bf47427506e0ec9538041bd4e5d0681539421a04025d0c8147a0ec9438053a32536cac1014d94dd4e14e54e94ed3b03f436e61e01593e938c9a13b11c91ccdc87fbb2e10a4100db870055bc2e02d8cfd70bc00b9823042f436e58e01654982b0419564ff4ada97b82b041d94e5c8681639721a0432a54e010a63108072a761ec100a6534049c49cc052852952a52c06020a8c8f54d52d95887c53c46dae5950e41654983b040372e4c100cb9620402e60cc15429f2636cec12a44291b30148548948d491495499927c4e652e4af4e90096543055ac7a53a4ef50f41eccf54f0d00b974704a87fb2e12410a10a3a95b84b0650ee0ac10a70a5269442a5d0e012f644cbc0254c8c1264a93b82b0498458832a4c6010ca943804c6508281a94b82b0404f44f54f64f74f84aa06226f4fe4b92295214ba4a2227278edb8749050a93b0026194815281bb43152e22a514f25972d2c10ec9768044908cc3b725a0106c235c97db4b042f83b2a5a01659743a048a83e82994c601233a65c84b0404e94ea4eb4ec4ed4ee5c1a89919353cc7f93d93dd3e11dd2c528d4e4f9402e1d0013e04fe346c4e95095099a33b2ec00ba8770402e590815221be22719a13c1ef1ee1aa5231fe2231b222b13d1f2154b068c8bc032a5481cadb86a04dfe572992811344655385285350138938d39139939cdc0e9d2a13c11c12a85f47acdfc5f04ec4f4b8859858c59c04e34e54e63a94fb0db765804f986b46b08948d13e47806e45dc69e1972d2c1654873b044dc3c804bd4be4bf4e04e14e233d2c8e1e3484a34eb46b4a500b7641051d88f8fa4694de4fe8180184290b9829c5ad73af066641b80b04e8d3d45b88d1c86e02c11b21b43a900cb8300449029504201a54c83b0404b64b74b84b94ba4bf1e6874b72b041cc8c031518c5fd1d7fb6dca4146e2ed17f13d4ee1f5
  | 6 => 0x1432b80b065cee0ac13ec017ed7f17f57f97fd881890184dd8e6255e062862963006e46d5f1258c508d8c94ad5e4ba50f90951a8f908a80325d9015c9a50d84f0f98cfcefcd8d3f88b86ccdc87a4d847a8be4436033d97ca84a04bfaea10ca413e83670c5017f0b996fcf9d5f3ed0c8241b84320907b23ed2c1363017cd7d17d57dd7e18f8f997a448d6e0ca18896e849449b2636d2c1123527fec983904ca43b3ee108241498a8fb7ee10ca414213ea4233ee4252be3ef017b97bd7c17c97cd43695685b33235fb5fc5fd5b557c5b65e4547421a04e94fd4fe8ad802dd50415b53743eafecb549050a0808fd4688fbc54e00fd34332352a0fc0fe017a97ad7b17b4fccfd57e56c4fc405e95ea5eb356b8bf97e16c0dd8bdc9754904c803e405e95ec96cb53a043d94ed086816210179179579979d7a17a56f53c4021d950133e256a17c17c96a95c4025d94412ab556e1951d0ac11325f7ba8754907ee1d5241005421204c844b4dacc921d6d0ac13244fc5f9335a97cb4b04c9405bb5bc5bd5be5bf5e00b406607a3365e55a02f05e85e95ea5a25695a307b4210075437049c8a8d7c168d1dd3dd3e3fb6d0e41007532305c0603f52a35f44b44b05ed2f92f8748b8bf0b84b808e426150e015f42ef2f45c80c1b54b57c01f10914bcb8c8b819d7f4b858b07d03aa54e014711a42272ff016d56dd9536cac10876538043b594e015e2edfb76a0405b05b15b25b35b45b5ba6531905b0a74218041b96ed6f14f15d86d97914889dc4809ebb3edda8126a2f22a42f62a732600ca652049a97c8bc86b003b195012222ee1f50ec54380578c2550c201ba87219046a55329ca81267389a899832a196010942108050d884281260ba86219048f653218a810168568968d6956988dd847d4fb5af52f569007653106dd94c6412fb6dd06412a722c0075313049a48c87f8b88aa47e82f07f4057c57d57e5a05a1151916d89c09c49a5289c5625aa52a564196b49a00150c80126456546a2722fe23e27c654872b049dc8f09f9780bcc9d09d4b8c9d88dca950a08cc8d48d0057957a57b57d57e2fa0f45a75610043214051812d80150c4014662fa0be2f90fc015d95dd5e55e95ed4b01bcbc554f05a352443723f53f0c984be128c3e50ecd0f6536421a0405745755765775785792a552b4ab2ef4c22a95a15a25221b82ab2aa5ad1355aa2af2245a44395be2b52312b7
  | 7 => 0x10c742180403261c016f56ad6746fa2a0290a8325d46014a7842b30b0610ac82c1fedb3090589f1d36cec1973db2b056a52c03b006bf6e06e16e26e33701256b872a6a46eb3f46ec6a56ed6ee6a666d5e60744b25f6db87429043b5bd06f41d1c853c1ca06e4fe11a1c95be25d76d2c16ff4f66b41f26e5d36cac10bc0bb66c6212ea42e2a00fdca68050ad45d0c2814240bb01ae5ae9aedaf1af401950d414b31ee4ec53823f4ab06f27767d6e567e67f6666f20086541041b1badbb5e4f007206d060076617d8fc45ed084325486010613fe0095321041842d51851892d2ea5cca4114025d0c015ea5396fd4311bd6fa57515bd50c6c82c16a95f7a93db2b04c1ba1bc01ac1ac5ad5a98f9478c2fc55e53006af6b06b44a23e467500db845042f4af178c40ca973805a8c91e00c973180406ab6ac6ae6af5e25310ca9878059bd8e002ea61410a96f34276f06eb6a0a9db43a046c46ccc65d0281a94db2b057b57ac06a56a66a86aa4f767b4bba9b987a06a5f6d2c10b46b967aba8420905b9002a1d1416e801a81a85a8da91a941c802d08501063599919958b599ffb6d024100b74130402e1d54147fb6e1e4153800fedb5055d84bd1dd000dcb8307fae1d24146c477761cad02c10640feca68051db2a7ae2c1731b40b041d3276dce81a97b42b04324c8601319720a06a4ed0ac1178019b99bd9c19c59c85f999dae453a363467d6355fc00ca96004700fedc704e8c7edfdcba045a0a3a55aa0b339198684f40066a66b66c66d66e66f065642c0f941f59d59dd8c19e19e58c57e18c9ca9b421a052ed0eccc8bdc8a19f19fd1c45dd8c94997b803b6d1410b00087541050ec5a98c458ce72ea615241a87b42b042a108601fed4329042614c6016a93a5feca84907fb6a12410eda918054951a45cc9b4e9c517113c965b43b050e45d214ed0ac1a6cb85a04063b63c63d63f6606a607342e62037042000b842305d6d0868156ea6cb75a07fb26124116d168659873a0725f50ec1873b42b0425cc8601018c98cd8d18d58d98dd0d10d549d4fcd0783ad0655f763f5f85f95e05fa17743a43600edb85050ec02a5d8010db421804289894af4b5f843843543b368fed842907b6fe12c1075291a84a4d36b12a0b43218050cc6d84f8b373c97d84b0729f612c12753721611602cfcd96e10e81233f84320904b3f8973b42b04062662762862962a62b06c3a1657ad8cd7b18d18d57b56d17b81e57f0bbd0b85ad597fb6d92415ee6610db651805184a6393a653163b1a61271a71a81a942e42d42a42b654b83b044cc2a5d46010ca976804cfd8ec4cc6ac4d0da0de49b0da44e04dc299442013e922aa5cb43a069725ce81
  | 8 => 0x52c4076776b227150e1d94c4241006532305b8658f6cac101d8dd953f47e9afd2b9b812b1bc92e8a01d89d8dd91d95d99d9c3e4276b2ddbddc1bc1ca83dd0b1de17fda819fc3e10b5a89a84efd28d8c5ad87b13f07e59f9be19e5eb17a57a1c91ea52b5e904192e5af896bf6f101d85d89d8dd91d95d983e1da8a76b76e76f7707286ef7290f677542b7775fe6a66f167f67e0f742c00b420305a819fd1e92858bdad07a93e87ddad99f0a89bd8dd19ddea9a9ccbde9d2ade883f72a6010daedaf14c5d02c1354f0073d73e73fa63b21b05ad83b698e016b63314350ca653804073973a73b4256b37676b47696b56b601ce1ce5ce9cedcf1cf5cc5e8c8e41843bdbf5d911b5d95bf9d9dbfdb99c803c83b5db82fc3cc3b8385512a06b47200b74270499c3f725a01165441a16f1e819b52dc1fddf5de5dc1de13803b658e0106956e72c0791a4a95db4b0470899c41fc22a22c47e0bf0e022923e1fb1fa0af6756e401ccdcd1cd5cddac1d89be9b84682e1d50a416775301c801ccdcd5cd98e5d06816be6716e0c97db2b045f088dbf92c8072e72f730731732069077285854859941c5bcdce9bd1af1da06c838ddc559d2e0af01cd2b1af99cc4b99be1cec86c100b720304ce94c5c82c10714d1d48842994c201639841a054dd04281841b20b04072672772872b6fc5332396eb7327356ed5240c975380459c1a5da12bc07247257267277287290bb67e6e97306ea7336eb6b26ec0b973813900edb8307fb6d52416610a56a70b800dcb530402d508c10e713c63d163538421a052dd4b0261486010db853804ad13ee14ad02c113713e16022e73f4a94a64a813597db53a043ed60e95303290e8317520a041829b21ce811ef01be1be5be9bedbf1bf5bc5d8c7e42bd9c9af5af9c99a99b802b5cb08996d42b80372dcc1dcb8749042a48a1e0e1205dc02e1cd4163407813d0e2875b43b06a62d0ec10e15e64b8098321806a5ed0ec10b9832b40b043c1380bf83c560b901bbdbc1bc5bc9bcdbd116e873a965db4b05acdbe908dbedbf19f1b913843f5c913d92dc7f01d488588d480be01dc573147800ed9640435bf0ed4ac06b5b66e40f672f65da84a0406eb6ec6ed6ef6f00a26b16f96790a06ff0772f94f30a10763364254350ee0ec1006eefb87439052f16c83ec06e86e96ea6ec6ed07f
  | 9 => 0x658b6c6c101ff9ffc18200608418220608ca957c81e15261ca811b4060c432550e010ac5610609439418285317e2060a9ea9f917b802594d81524060c1ae0689e81b8c210c86014ef4e6feb742905d94842414f94bbfeb84390693258e81161060cc3fb29201060e06843b6552010ca9548065769ca8195a872a04182fca8eb7b041d49ac1dc07ef7f07f17f27f37f41a61a40608d5d9fe02e08f1bade9403ae5d417f87fc77c7b61a40608d2993849c43ae596017617fd46a4b952ec9eb76a049f538ddec3fb24e01350b403b729012b2badda814a70dac52f53a92b018274ab00dca73053b007e77e87e97ea7eb7ec27c5b917e17c7fb7f17f47f57757af26a74b872a043f7296017fb4ee4ed2ff22f288f48d418234a54403b595014a3060d83b550e0147f060a15369ca8147c4a523e23f26126001f85f89f93ee1c864106089fb418277f623901efdf81f85f89f8df91fa15985d85d02a1aeddd49fdfa5fb1fb5db5e9d2a45d51dc9881edfd5cccf9d2a90f14809c1db9db1d9698f6cac1312e0ff51f253298e814b14e62270ca5438048d11f1d0ec42c10eda85807fb6c4241060154f024c8420123593ca62a0698b6c6c101edc8f08c152a1ca8142501ecded1ed5eddee10c8ea1abdff9da49cc5a85a1f9dde5f85d85dec8d8e992990d4eec1bc5a41d52b9c9c4ebfadcca410bc42fcb4db2b051b90c4a4fd2310fa96480402a591812606774a4522a9fec8a042a5086014ad234c8eb76a065321ca81a4c863a048ea18f6cac14b36f901ea1ea5eadeb1eb4ec5dddf848b9a91cf84fdef1ec54acbbded1cd9dc19d12a48adef54e61ca81649872a07fb6e02417e21f53fb7e877849f8dcc9cac24293e466a47f4624ee01e91e9487ae00edca2053b1fa003fb2901370643db2b0402a54c81a5ed64a043fa94e0101df5df91dd2c9d8caeceacd272c9eda8a0656a19281a8db76a04077977a77b77c77d77e0e21e76757e472f1307a27a37a57a67277617b31fc0c96538048b88bd6f9799281eb3b7fb2e817ac6ed7adecb4329061975d2c17b21e13eb5e24b511ee1eb92e5da12865769d2812247b247e7273b1a84db2b046f8ba58b8d84f912f007721291270fec958043f725601c9ed86a052c51e4076e76f77077177277347f4ef39aadc95a957d1cc1ddc495777a4a377b77c6fc3b200db42505291cb5e89e85ec1e8d2a1299e91ee5edd2b92b1ed077af0eda768045a74db2b042d0889e952d96912d0329d0e014e11fc44d81be5073963a721a053b0076876976c76d1f41ba4396f56e23bb6bc1ea6ee4eb6305a16293a762d4624b3
  | 10 => 0x110ba419002a59401061e19a0182d723a96db4b05d9418ef6ef062c018b7060bc18b95a90609418be4be063912f52bc0061f8187f0628018a10628818a306c2c8d41ac18a7167062a16cc18ab062b0182c4b8062e01d91a418b3b9743290418b36b64713169418b47ae7381327b25a20ae00da871059f16993f4a12c12112aa87db2b05972a12816860fec6580610f6cac1062f71bb612810c6421805c8d2981d04940061d41876061e01879ba954390418a3062b93e018b30fa0fb001873061d01876061dc187822a7a83e9061f56a018a0062881821060ec484fa818a9060f3add0ca410f7060951b49ed4f403fb250107d95ca43a05f0984308056c1ae82d42de90f6c6c196eda4a0418bd062fc18b2062b1fbc294eac0061b0186d061b8186f061c0187106089cd488c18a01e3437381876060c4187a061ec18337fa1e47793bd7b524e9802d0c9412978c18a21201c18818616730ca751804df5ae5ab56bdadd8b25729ce817fc12aa87db4b05eb56ae9cf6cac1ca8db4b058d86272001865061981867061a018697ae7fb72e95a743a0402ea5d415e11e0061c5fc7b6d0ca415755ba0f8061e5c9418785a97a7062b109969656a10e81eca8429040060fc18600618c18640ca9518050a41836061b1fb018266266e127d6fb66606080025d44817237a27ed42600183c060f4183f061801861061d4b88595ee87cded81821571061a41822061a9fa818240f86254641e306095be478819149d4d91a95f509c8f2e994ca4176a7215b97e8060ceea54ca417a6183a82fc1bc3843258c6010bf0896fa478001838060e4183b67119ec818656f356724186e006431206ea1c82414ba001835060d81838060e772a55241a95b74b047a8dc5fe018607e12c8cc18691ba5b16dd90366c5626ee09843180418c8ecea00060c41832060d5f9dbcdadcdf56d5eadefc47707761261a0631720b069b6d0e810c00717b40ca631804f880060b0182d060b8182f060c018312ec1c18350f51e31e17a67f1060e4183a060edfcdee89fc18226392605e4634061849ac788186226c5f51b373c62a5b46360618d6e57989b49b89c1ea0187376b7a9061b959bfad082410e047aa75db4b043fb2a6010ca75380729fad2c10018260609c1828060a4182a060ad2dcb982e4394398182f0ef1bd1bb060e81832060cdfb01834060d5fb5ed1fb9cb5ef11ec02d084814ef1bb060ec9b1b886ac6b1d8d585ce93c01d49b8d0ad5665652b10e177942d2775697e107e5c80b556a0665a806527e690e018686ed0a42108052a4187052d4770e12432590e016be7fb6e90ca9638050c1e4fd42fa4c962a042950c20106627d068
  | 11 => 0x418f9063ec187b062d71d950e41064bdea58c01938096983c17a4dcc58d9857a0188df05917d8183c0018ed063bdecd7810b19b98f95c1ee98c179d0d16dc1903d818c6a00063a818eb063b018ee063bc18f8062c97c97b1ec90cd7adee40063a418ea063ac18ec063b418ee53c1644f22a0063f46c9dd818f5062bc18f7062c41935b87db2b05785dd92cc25a3064ad3d95b419255b75e35e45f05bd0018e7063a0187d1b00618418f3063d9ea018a67ac7fe53a064a819330018e60639c18ea063ad3bc18ff27d27b063e86bc18f4063d41874062b89f1bc1e8c7c158dee5bb8032dd88157662910315ea9fc018ff0076433045904d9bf57b04e13c4cd15a508c598b62916734eb800638c18e40639c18e827a2781ac6ed063bc18f1061c49e5bad5815d18d0032cc941a54cb3b0418fb0818774724737f876747447506490192d53417e4764780018e10639018e56f92771a9062a13b57a1594dc04e875ea4ea24406920a72b0700018bf0638018e10638c18e40639c9d89d018f31a8063a818eb0629418ed063b8186d2753018f257a063dc18ef063c139c4bc5cc18fc4e8063e53a57fea636d2c106484de418fd6227f3064a98994a94e89a5c843a05e89b9c1994c1b954f18b91b9bda9b21d28196d874a055817950e61ca8196ed84a0697250e81723c9ed84a0419c0062ed8a9edc6a0419254ff0018b4062d418b6062e018b9062fc18e20638c187b0618818e706191fe5fcd1f5c919e5af99d5cdc0062cc18b4062d418b7062e15a49a89a018be063841861061ec9a5dc06f55c018e60638dfc818ec5ed4a10018b2062cc18b4062d418b6062dd217b0a7061dc18bf061e018e0063841860061e98e452f2063888e1dbc187b7f706188036dc9015625ab4bf57c1a67f17b847c2b15f27a077762f0618018a9060f8da5ec1905c82c1741b20b0447ab7b753a7b35bc6e87b97fb07f0018ae062bc18b0062c418b2062cc03b7294163426417646c062dc18b8062e81873062ec18bc060ec1875061b159418e3062f56988cdda818762345a74bb5780b52384785ee773060f018a5060e95acd9418330ca6418054e55c16d5dd1680757f5785a30f00ef546321a055b0329506017a956a416320a043c2e1cc824112f3eb54a873a04c882e000629818a7062a018a9062ac7c44d8cf8036e1d415ba061ac18b3061b6a56d0ac11290c95418052c418b316d77207b12aeb7210905894ca42c8bf42cc00628418a20628c18a50629818ba23816a076062ac1867062bc18b0060bc186906622773e060999b52bc1e51b166e7
  | 12 => 0x1176001968065a4196a065ac196c065b418fe060c4bfc197c065c48c419720987628041974065d41976064b818f5064bcc17e065f18c4197d066b802e9d1c1065f58c402a1d0c13a6066bda9bfb69d24172973676c72d17d066a1ce1ecd8c9e9c19dcc00329d9016f32ff7b05a36f706288032a18016a7576531661667007632105cc4258c8601ba4320904daa5b690e81edafb4b040064f0193d064f8196006584197e2fd66d2f3065c0196a063a89cc1873065e45cdfe596a10e81763065cc663500193a064ec193d0c1967060d81970272ba8743904197b066800064e01939064e8193b064f0193d14bbc196c06584985a5e94f7105bc19650659818e606481888183f065c8196e2bf7f5061d988c1969feb7419059e18c4e060f432994601060a58958ec1978065f40064d41936064dc1938064e4193a007421404bac1968064f48f5616b063e819620658c18e2063f0196963d2ba63c065ad6a97e15881972065c47853fc5b65b69d281065d43654c6015a9066881979677060f15c8186113000c9644043e419700c94218046d9fb76a045bc6a41d814c842010fd9438057c25369ca8100192b064b0192e6ff062941938064e819615b10f65b30fc00192a064ac192c064b4192e064bdfc81964060b9fcd7f8261cca01008743504afc193c13f56a064c81935064d81937063c02881939060a51addc01820064f84e767adda81065806627065dd184e884d0dd0ddc1965065e458026190601097a5be9fd43c418250770179d8a44d03fb2520126fc9ed65a0400648819230649019260649c1930062c018ea0619c18b200b7415041cc02dc84417ff7ef0018ff064801923064907a0192b064b418e7065ac36594601060f019617f1060d4193b5ed7fa6267e6064e17f9ffc0063f418fe063fc1921064881b0ad0ac819311e60f2064a418e3064ac18ab063957e05ed9959984e403f729012b2061e9ee45ec1a83f6a56012255615b6756e1c95c8dfb81839060e0183a7818302c2062ac1967060ec193e7ea060c97a99c018b17fc6fb57c0018fa063ec18fc063f818ff2b12af1e37244bc064a018a806388ac1c88183f062a81838060dd6ac183a1ef060e418217e9198d9a064d04657310a052b15e87b418afa5c873a0539c0063dc18f8063ec18fc2e9061c41925062fc785fa87b03a12b8600b7437049955f5999bd9cbd5bd48c0063d418f6063dc0299504143d061b819230655a373c57f0a643180454a62620e496db43a052a40063c418f2063cc18f5063d8aa0a9819251ba63e77f6fb063f018b7063fc187f062e4a9d6b1f91be4182f56e56d5a240c678a54cb2b048295fd5f47117e402950d010a54318052857f40063b418ee063bc18f1063c819275e2064a8a9019211b6
  | 13 => 0x4186b065dccd418eb063b14800372e1415335b37b137d22938021d08410e8061c5fa46d018eb53537f0fdc768055b12b54d86f9b94037210c14ae4af4b0061b0947cca9eb7b05280cd079538061bd46056b5297254350d4f95814fd4f69b2d0e8153a5635655640019a7066a14e819b5538a5cb73a042b958dcee086815610019a6066a52e59525cac147b7af4b9065c91cc19204ea4794770019a50669819a756d4774ac4b74ae77d4694a97b64aa4ad4ab0019a10668819a30669019a506698ce0cd819b5141966066b819af066c0192f065a4cdc1876062b9398196a060f8ca188df9df83fb6e0a411fc7bd58fa11f94b46ccdc81868066e818a426a47b4e77aa1b456b061bc187352c00b732304e918b818a64e56bb4e80bf54a973a057a579c0065f4197e065fc19a00668419a22661ccd019b1485c8a1019620658c19ab064ac19652b83a41b6dd0ca417b57e26a5322061e16a4f9198179d6a959c2065d03fd0d1da05840065ec197c0fd0618419aa179066e80065e8197b065f4197e065fc193026308cc4cbcf16f064fc19a60658019a8064a0ad4e854a0c80186a6687a2062c5be019bd4eb37a7245a82bf1b60a1001979065e8197e2620669419a707c06795e8419bc07b062c0192f001978065e4197a065f4216d0669819606a10ab0aa6a752b001977065e01979065e8197b065f0183f17e066c4186026010cb8cb019ab07b16c064f0193d066941925064feea610e415b032c2b137d5350669cbf018ab2a0061999919a5df820786711f46be6bf1b21f50e463307d0a6001975065d81977065e0197a064ec19a35a306699580183b065b43c048819ae001974065d41976065e0197923d169242064e419a206488193c063c8dec19ac2fb35988a67c6ddf0c060f0b062c99d440618c3001973065d01975065d819b110197c23c168066841862066a018f1066a8c066dda283695060100da654040065c01971065d0197542500732120419ad238164066b06bcc9819a3065ec18fd064dc1bc18ed066c99b06981c081a8063fdb080065b8196f065c01971065c81973060d819a8060dd988c9419d2c4186f065e0197b065f01936065fc186609865280419a617a0668cef45d8ee929c1a58c00065b0196d065b8196f065c01971070065d48d4584c8c19a0065dc197a063e81934066854ac18ea1a32f3060a454ffadd0e4100a6543041dd5ccea998c197a06c062a19901936badda810be6277ff5f60e07bf542801838060c58f419a73b91a962c1a216d065
  | 14 => 0x100da9620490fed968041a2c32a1849418717f663ad2c17a17f1eba872907fad0ca41dcfebaa040068e81a3b068f450699f72bae2c1069bd1851880068e01a3976dedc9849053d41869eb84329040068d41a36068dc1a38068e41a3a07b0690fedc98041a2a067e5da41a620698c19fb06788025d90414337fc060edefc183c7f27ff063f0311084d8c7c918b1976d2c1565061901c4db90f81822001a34068d5bfc6c819bf660065e87c00068c01a31068c81a33068d41d81a293fb00743200463a6060841a25066a419f4068f43f2a5a010648ce992bd0b819a2060d8fedcccdeddc51504ba9842904183f0674230693a206cb87310905fd80068ac1a2c068b81a2f068c0196037f760066e4193c43a7a9207a8ce1fc147ed06a001a2a068ac1a2c068b41a2e068bc021cc8c1067fc19ee068dc1a38067c019b7edb8329050a1fc418303f8a97b83b05ecc18307f33402e10dc1edb840904de1d065b8a247a0d1e952e30e0647e73fb6d082413b6001a23068901a25068981a27068a01a5fd419f93819e8068c019e9068c41a32067a9fdd08c1a397ec060adebdf88182c7ef063b002e109c13e91b83be3bf064dccc8196b765edca84906ea6102413ee0fca9580468078b2bfb628148fa4789ce108681732840b07b61cca41758421a04025cc481c6d875a0548573aa519320a040067d819f7067e019f9067e819fb711a419ecdca97490419ba066ec1a230689019bc0668c02a61c010fa976805590186c621edca9890772a60241dca98390772a612417b87f753ea9fed8a056d83fb71a010fedc580539c19210c532180436e9da017fc06893b6e10a41a75b84b07b610ca41a65d84b04ef53c65d84b043fb69a010fca768045e910c65108072a7fa2c1432980b05e8bfa1082417afda7e84b069cee0ac1c5da73a040066ec19bc066f419be066fc19e0372370067bdf6ce0668019e8067a419ea0668819690668cdc5cf418b0062910b819b17e306690f7bf3ab2377067e47f87e27e17e63bb4bd3ae4e04821589872029890019ba066ec19bc066f819bf7b50b74218052edf98197e4224ef7ed3b93be4f07ee7217ef1a50ae02c122c0019b7066e019b9066e819bb066f0db8db1b5ca065f019e40679419e606594197f36d062b018e4062810a819ad7bf7a04fc3b3066812cdeece9d800a764105efcecdf81781fcdef0ed8eb9f892e0ea52cd2eca84eb0ee4eec5ca6d84b072a7612c167265a943a040066c819b3066d019b5066d819b7369367067996485065dc1b019bf065e019e006784197906580da0be07a418a7061ec19a87ba072065ef72ea624100cba6205ed08b1ee5591fb6996e12c17b63ae064f0ec1dfceccea0684e8c0066b819af066c019b1066c819b336536348e064a01973066ec193c065d88e0d91cc018a31e9066d818bb061dc186f
  | 15 => 0x41abd06af81abf1202c1bc18ac06ac01a7f06b99fbc1ae706a801ae806ba41aa1069a12e89062d41a818ae066a41af0064cc186622e061881af50619c1ebb72e1241062e0183b1818b70639818ed068dc306ac832a10e017fb0770797bd47407c07a062e018ee0b5437067b539c1ece8cab81f8006adc1ab806aec1abc07f0b7069951d03bfae108241066ac18eceb873290418b5001ab406ad41ab606adc1ae106b8c1a7b06ba93d7ae1d52417f607b001ab60f80fedcb8043941f83068fde9c006ac01ab106ad01ab5069d81a3e0e26be067943a0006abc1ab006ac41ab206acc1ab40f54260648418a13f8062a9a069d01abe069d81a3d4274690628c1ae907e4af46a26e060ecefd1f4c0975318041a2c063891b4406a9ceefb6e1ca410a00b6c6db85a051c02a418e2062b02c8183f0af7ef001aab06ab01aae06abc1ab00f1060b41a71068e55e0192406781d4e10ac1a9b875a069ae1d681c6da95a04036e9881eda984904388006a901aa506a981aa706aa01aa93f807421080418f5061d418b0067f41ab106ac81a6a068c4182f43d065c818a1060ed38d1060ad5e018300c1825065e15c01fc8752840b04006a841aa206a901aa506a9839d394fe01838068bccd41f8fe7b6c84241067f538425cc4201067ecc7e2373a96b43b047071ed87549042800069fc1aa006a84df81a2aedb8549051aea6e14e81ed87529056882841f71b61ce811419f5319520a041d07d00069d81a77069e01a79069e81a7b2803194d010619c1a6b4e3067bc1a3a06a901a3c0688c18a2065912d4182d475061cdff4318c42010608019f106084dc0025d4c815a65680701f04b73be0668003259441529001a71069c81a73069d01a75069d82dcee840638c1a67069ec1a36069f81a3706a801a38067fc1aab00b84330419e606a99b22f47936e067a0fc19f83fb61a017b246f0a95dfec28dc79194336b061f00069b81a6f069c01a71069c81a730b43b74e1063801a64068cc1a34069f41a35067f01aa80618418770639c1963065ed1b90f90fc1f42a02942891942a829c99c3194c601061e80069b01a6d069b81a6f069c01a710b24bf06988406a068c41a32069e81a7b068cc19fa07867a07e07d063941ec18740795bd43cedb82090419a007f5ba6330a3008420304285594187c0a306a902911842988842a4182c001a69069a81a6b069b01a6d069b8f80032ea441512ec2c0183a068f81a2d069d81a77068bc19f63e00cb976804183b066ec1977467061bc1830069f05061c01826060cc48818aa735060bc7a01930060c51b819b05ce2260dc9518044b1ef88847f9ea5db129c1866060addac1836eb432090449f72bad2c11f5001a63069901a65069981a670a9068f10b86dcee8032a58810689c1a6e3ba462061ac1821eda974904192a
  | 16 => 0x106ce41b3a06cede47f06d801afb06d841ae406bf81b700c1aac53677a062d0ac9a0818657fb06acc1aec7fc49f8d7f01a647e562b6f75ee001b3506cd81b3706ce01b3906ce85ed44ac47e740150c48106be41b6306bec1ae21234ac094d140e006ba818b20e15f10619818b506df9b891061dc19320fc42312106c8c1876062dcef41b2d333628425426069d42d4006ccc1b3406cd41b3606cdc1b38179b8743190401950dc14a806ce96e81b3b06afc1af906df12a419aa06d98b8018397a706a9c1977069b579d7a0ee8197e06db003ae9d41dcb4329058901a3d6712c0372190106bf41b67067a4fedbda8eb7b05cbc19e70fa06ddb73aa1a81dc8eb7b0772badec1ea8fb7b0418357793ba06de43bf73fa9a81feb210906993acac1001b2506c9c1b2906ca81ab4355cc1ab306bb4fb01b357697ff001b2406c941b2606c9c1b2816a06ae91ecc06ba41ab25e1060d818a547c52406db818a20619dac83b03c418663ad06bf423230629cfd57e01a653f60a5001b2506c981b2806bc841a114006c881b2306c901b2506c981b2716846b479281ae706cc41ae906ac01aea06cf11e99d948978c1a3f2e146f06280ed8196806ae16fc1b6c060d018650ea0ef06190eac1afb32114192012b0c65308042b42b8fc81a620a206bc14dc8428117eba9721904006bf81aff06c801b2206c8d0ac1b2d06b941aac5653ed06ad01aed07e07f3ef068fc006bf41afe06bfc1b2006c841b221630af474060c81aab06b941a75475c9fed8a041a397602bb3b0065881ab206d98183f1c3fc80ef241af507fa9db86a04b0fc9658041aa53e206ba41ec006be41afa06bec1afc06bf41afe13f56c077063acd06c8c1abe06c981abf06c9c1b2806b801aa7164067a0029d944106cb819200628180659d3e478c2994860172d163061b89062e418bc062a41fc3aa1da014e612900eda870419ea7231230feda9806e1d50e4153700b8753040372a40110187d06cace97b6dd524106ba4abc1c5ef81ccff4ee018c006bbc1af006bc81af306bd01a7d06adc3b018a8068b18b019614bf5fd5419fc063d4032a59017c006bb41aee06bbc1af006bc41af21330a2560062fc1ae307d501ab206acc1afb06bf01ab4069ec18e8066f018f313f063d98f83ed3b419660fc061d41a12f848372a60a4112000da960044882b69ee10e811232818e93c1c83f61da010883d380494b881f418f6001ae806ba41aea06bb418fc0660a73108041a6106bd81aae063d0187f063c81d3b65d5241072c6d973a04485ce60868100d8425059fc006b881ae406b981ae7063e018bd530063dd4894941a3f0a752180429d4c601074062fdd4e60ac1c6d975a07b65cca41001abd06af81ae1062e818e9063c01c03e0397b61082410e1063c418bb001aba06aec1abc
  | 17 => 0x773adda810fedc48046a018a7062b8388ce4380cc41b6ea18ca41c4d863a04006ee01bb906ee81bbb06ef01bbd1fe1ec30037299c10bf06f81e8818ec06f941b6506dfc1a7f06fc41abb062ac1bec06b9419f306fa01af57fb06af41c27062c436994a012a1061d0efc1aa91ccd41939061e500ad062cc187867406adc18ba0dc9548040372508195ca72a043fb652010d9521804aac180006ec01bb106ec819a432406ef81a7f08c9c18f332a1780fc001baf06ec01bb106ecbb6a1ca4106ee01bbb06ef41be4062ccde41aaf6f106ab41b372ff07080aa4006eb41bae06ebc1bb006ec87cc785de01bb632106dc818e206eec1b756fe06f8818b606f9018b533c07e0608c70a4da9eb7b05eac5d19a89a83f719601063b8717107f7fb06fec1ab506ae8432c6a000da952049d4908b38a901bba067e81b790a4001ba906ea81bab06eb01bae06ed81bb706efc18b2622062d8eb4bc01b7824186c3c006ea01ba906ea81bab06eb47b86f1e9c03ae1d41062f01bb406ed59940371950106ef018af0dc96580437150e017f44018687fb63c13f00dc952041b7206df83fb6560107c0d7ec18652e92037250e01001ba006e841ba206e8c1ba5065d01bf006ea81bad06eb81bafa87eb2b041bb5062a03279d9ea86a041bbd06fc01be3003658c60106ab89c8006dec1b7c06e825329ca8106fa81ba90d94218059329ca8100d96440437190e0127006ed4006dd41b7606ddc1b7806de41b7a1bb63533c62106dfc1ba206e8c182d06eac187e77d06ba56fcea97b98e994e1cac12bb7eb06bf41bad0d95438057ac1be5060cd7b40365950106edc036a1481060d098d7b83fb616015ec2645eed8eb76a0653618a81001b6d06db81b6f06dc01b7106dc86cd2d874e412607506cc81afb06cd41ba70dc65380468019e512656c06e9c1ba1063a83081b222fb7e206376b001b6b06db01b6e07362806de04cc1ba1062b81bb5001b6a06db01b6d06dbc18ec069dc2cbb72e0a4106cc432a592016f572963066c1e7001b6706da01b6906da81b6b1ad065892f8506f06cb01b7606cb81af54bf067801ae50fb67d56706e881b6006ec99a018f3060f44e81bb10ba062a85a81879170e87532906e1d4ca410bb6691b70bf0e0da9e87b04684006d8c1b6406d941b6606d9c1b684ac4ba381ac1b2806bc41b2b06df50066f018e5069c01a3b5637a706df818e163109bc0a20006d881b6406d941b6606d9d9a18a92067893a81a2406ce01a2772d06ca41af0063b99b0187572317a6661e1637187218a03c0a0dd4e086c106cc05a8388184b28006d801b6106d881b6306d901b65dc65429041b355e86606301bd06c901b6c06bb5f6b30097547057d98b54f98cf2e36cac1dcb82190772e082414a8743a5d0e086c1741820b05a4a7539410a042e598aa52c86c1001b3606cdc1b38
  | 18 => 0x44bc18f6065064f41c35070d81bf012d070f81afb06622e12206ca41b6407188fdc1baa631426064061d81ec00709c1c28070a41c2c070d41a77070dd806fd81844841940070981c27070a01c29070a81c2b26c1e557d06c881c7106ef07070c01beb070d01c3506ed01bee06ccdddd5f819fa62d06bd403b6dcc1069ac1b81fcf8c40c18f1dc9eb7b041c35070d08e41c3e06fccf8c1c63060cc1c69071d01b38071d81b6006098694ea81be706afc898c001c23070901c250709c1c282691f00f4070c41c3206fac1a03e87ac1c34070cc1966070f41bf2071881879061cc187a06cdc1ae74b40a106cfc7a42883f42900070881c23070901c27268070edc8ce801b21070c01bea070c818f5eb741090419818ed1ee001c20070841c22070901c252666b52b2067c8f071ac1bb6081c2e06eb81be87eb06ba01c3a06cf8186406be0186e0668cdfc1c31069071c018fd06506ef01b211ed42942e063b10c018f356b001bff070801c21070881c2307090995ad019f1395d81c6a06ed41c2d070b81bad06f9cbfc196206f881a787ea06994eb819280618c1af73200dba65804186c3bd078071b87988cc1907ac1801ab922018a90ff04ac1d41c3d06e801f4ad8be1b3c3150c2014210668031084201679c4d962a06ea588641001bf906fe81bfb06ff01bfd06ff818e5064ec1c23070981c27070a01ba7070e01c29060841c3e070bc1be822f071ac5e8b7fb101829383cf6bfae281383f6996012c1b7d060d8006fd81bf723c0fed65804806eec03659401060cc1ac1b7ada9eb8b048c0006fc81bf306fd01bf506fd81bf71ff6a72a4067915a41c3d06ea0186706ff01927070801c2106e801bba3b02f256a06cc0183606ba81c292f3063dd9ac18636d5070b02061a018fa3a10e906c0e35cac1ac01c3107088183106e070dc1be1070ac1862061a41c624a3071906e039c3b03a83b43ac006fc41bf206fcc1bf406fd41bf62372261be5681aa06c981c3c06e9c1c2b4c1bfb06ffc1c2006dfc1bb9569064b1ef01a373f53a006ba419323b00c54218041bbf06a289171070bdfe01c352261f17590e817fe070fdffc1c617f10e322c0fc06dd52f0182e1f1cafed6a072bf61a81d64eb2b0763fade810e5001bea06fac1bed2300f1270063fc1bf70ef0f7c9feb8a041bff0bd0e31485f224006fa01be906fac1bed22e062d01af506ab81a2106bf71761d281063f01bf406ebc3b83d01bfd3760ec0bb0feb768049fb176a12810bfc5da64a057b761facac1d84eb2b041b643b1c5d843a04efc18f043c0c53108059b0006efc1be006f841be406fe1b80f901bed06fbc18b2062ac006ef81bbf06f801be106f888901abf721063cc1beb06fb18e41bf406fbc18e706a98310c860133c
  | 19 => 0x1071ec1c7c071f41c7f07281e841ca9070a41c6306edcdd01828066901c81923231c5d974a0551be06abc0071e41c7a071ec1c7c071f4afc4b441a106a0728c1c3e0729c1c2706fe418a1072844bd9e41caa36c2af7362ae266067dc1cb306ac90e1eb8a765db4b047282066e819aa070e88a87e41bf006ba01ae7001c77071e01c7b065945f948019ac072942bc187f06b9cda85c40071d81c77071e01c79071e81c7b2bc12a0c5f819c1ca4070901c3e072bdddc19f7062e81861065c01ba306e904b01c252636eb065882e003259581065f8fcc1b3d06d9019f8001c74071d41c77071e01c792ba517ac8b44a1317c065070e419a90728c1c22070f17b018611e42a82a92617e80669d9d018b8072f91b019605e1067c8196e00db7620419b6243fb5da0143306fddcbc1aab7a706cd0ebc5e419ad060f51c05dc2a819b306bfc1b38066911e819ee15bf85fc7d02cccab17698e81c5d743a075d3acac11695635341f81fc001823b843109050d65aa10e81001c6b071b01c6d071b81c6f071c0ac41a6e067b41b6006de01c735bf06df01c6106fe41c33065d18ec183606e801a7d063ec1b637a0636dcb842904a903f2dda0106abcfe1fd9db4a950a04bff2e0864142b743820b044b81ac18ef731820b05965cc6813302a4060ed4650c2812a1ba94329042e0c001c620718c1c65071996e43d9316a0709c1bf006aec3e19881c7d0f9067800071841c620718c1c64071941c662a706ca41c7b06d94fb96e03d52169071ac1c26065d81c6e071bc1bef070a5077d42406ae998418a5069f4032615410098512041c7a064e4182a73a654973b05db5c85cf16ad960c8681064d8ca01b81b631b827aeda97390430f2edcb8390419bd001c3a070ec1c3c070f41c3e2a026e26f227dc6543907176a52810da987804196c06f949d9be9cd946508281518320a06a52ccac1edb3209040070c81c33070d01c35070d81c3727806cf8fd44e819b35a97fd071801be006fe819fa5aa06cfc187606c941c7c066d43a1bbc1af8071e499c1e07fc2a4ce1b063f82c50e8cb06c5d964a040070c01c31070c81c33070d01c3506cb01c7b06f981aa25a77fb443070f81bbe06fe16a01b3deb7654904f3be06bf818732e506bd41b2e069c41c69069c8ef01b3006c88cd4193417b071d98001c2e070bc1c30070c41c32070cc9d01c790628dfe4f241963070f01bbc06cec1b3c068884d418fc0aa064841afd06c84a0a81330666ec3ac263074201af413b08b98706b066a81af606aec1bb042c001c2d070b81c2f070c01c31070c89cde070ec1c3c066d1b941afc06ae8290315042010c96418050a42a818b13250c5431804193306cac1b8e8f13658e813a106ce00070a01c29070a81c2b070b01c2d26e062071cc1bbe
  | 20 => 0x172b33b001d2a074ac1d2c074b41d2e074bcdc08c82c81d37073c01d38074e41cf1072e01cf233c33a27b075801ba323f064e0cecce5be8196e0618c1caf0a0075d01d6563933e33f170065cc1aab06ab01c370a1341a24061e4de9e3617fb060941b36363073e41d643c187e30bb0b801a07b9c86082c13ff6c842410a9721804fc82b4025d0841378075077dca94290552a034d881e4306c80226836126733f26623c07288e00ac0ae0ac41ca1001d2506cd4dc41a7d33d439820a07b69d0a4133d0da751804cfd99c0073fc1d20074841d220748c1d24365073e1fc01b2b06c061cc1ce4073941d2d074b81ce6072b41ce76f0073b81b78075061901963062b0cd81a8036dd90106090cdcd8a9d2e0ac1064f0036e5801781b018a724af9f06ce41b46601ed966086816f83e665b943a04db01af52802a58c8106d081c762ad23a23c23b008c8a948d48d00073dc1cf8073e41cfa073ec1cfc33d0084212041ce50da74380429d0c601072a8187f072e41d21072e81ca2072f01b3100b9762041b6c6e3064dc1a2506a0a122bdb9fe8b0428418ae07223007432e0760a31436e98e010cba658049ac1a6a32d2a4da7e82b041c6c5a727c001cee073bc1cf0073c41cf336006bdde06b072cc1cb45b50dde9bb8cb84bc18c0073b41cee073bc1cf0073c41cf2333072c81cb3073ec1cfc071ec1cb5060f81b66063060c81931062d43c01903f299601cafed9a04cac40699c2608420106ecbf6e08641501981928001ce8073a41ceb073b01ced072b41cf306cb41cae073d81c76072c01839063e81b612e1060841c6d062c1dfc18aa06bc819fa0eb069a56069a819a606eed2220684b01d2206fb0382992e0ec143c539065d0753b00b974007b6e50a4106c8819b0061c420b543c0ba3681ad6ea1ab001ce4073941ce6073a10e81cf2071c8187a06ecfb6e086410087213040073841ce20738cc9c0261d0810097425041ca4073a81ced35c86602c106fb8196b06eb5906602c1749821a050cc2c418780f900d8325076ba1da81a54d83b043fb69601001cb7072e01cb9072ec1cbc2fd103071f01ce5073981c65071fc8e0d7fc063ec1c3c7f0381941a39141985ec90619190ee0ac17bc0689818f518186145306bcdd8920f72419d85952944aa001cb5072d81cb7072e41cba2fb060a4010c80c1073881c62071f0a06fc818f87ed06206fd1afe87429041881c27743982b04025d08c1ed974290767a1da81067fc43b70f0c5d963a05f40e639821a047a88e87a40072b01cad072b81cb0072c4bc81c26072e81c3a071d1d96e12c1063bc3f6dda01619149810c6082c1749820a069ae10e8106fd91ec0072981ca7072a81831070801c6b070d01ae306d9ff6e50a4106392992e0ac1060e51e29ae50e81439821a07fa084241db9e82b075d3a0ac1a63b92b071b5d0e810c63208040
  | 21 => 0x1076ac1ae7066e01de107d53a06da419a54355a500eb74504b071b01c2306aefb72c8241687073881cbb073bc1ce7eb43109041ce986cb43a041ceb001d78075e41d7a075ec1d7d3be79b85f9833c1981da2075801db106a98a941ca6073b81da80748c1d27490c1f5a0074b83fae1a01060d00075d81d77075e01d79075e81d7b3bc71afc9981b717e4075fdbb4c06afd8e0d064073c01da0074f81db0076adbb8182e53d2a3075bc1ca4073b01cb3076b41d6557c3c1cf406f8cb076d9a074b01cf306bdc1d2d060cc1de0073c81af9076f41c280c963b073c562018b806b81042edaec86a055f41ab4101c65001d74075d41d76075e1a075c41d2a074881bfba74cb2b04bd01c6307f067bf73fae28126c874eb2b0769facac10b76282837298e01062980075b81d6f0dcb878041bf1069f818bf0739c1c3d074e41bf4073a01d6a001d6c075b41d6e075bc1d70075c4ec926b56e30dca958040372a481601d73075d01d3207691b8818222770758c1d7f073801bb006e8c19e04f9073fc015085010d96538041ce606ed41c23074d9fc81be457923c072901c220da65380440c7997d01da8daecb7a057c40075941d660759c8075c41aaf06fa97c0007598ea8a0fedca807b72c8641edcb42906a132cac106aaa576a1281d9eca6a046f40074f41d3e074fc1d60075881be3075a81d6b074941cf3075cd14ec6bc075d81bf823106fde5b6a1281076941dac071dc0074f01d3d074f81d3f07580e8498d2103073a41d236a4301d6406f841ce0071e01d750678c1d70073c4ab0ce3add0c641066c08a0db87bc8c41939001d39074ec1d3c074f41d3e06cf01abb0758498503820739c1d21574341bf76a228197d0743ae075c81b70075cc1b6d068ccbc03c18807fc183d14183e06688182e0618c1820061940074e01d39074e81d3c074f4df872603cd201d66073981d2006ae81d60573301bf62a836d065f01c30068c8eb45a41961075c43c1d0a0c2c12ee0befcb8309047f03065fc183c65a974a0418e242006a075bc1c2806b3b8279001d34074d41d36074dc1d38074e41ab6071841d3c071941d61073f0372a5a01063f83801c68060c4182e061a0ba81d6d063807e40074dc8e89073e81bb8072dc48ca8c0074c41d32074d01d35074d88e48073dc1cbf073e418ba06ea8d801d6c1220c1bb706acc0074c01d31074c81d33074d01d353766792381c1cf6072f81cf80c18b906ea41c6d2e4072b81d6b32d2ff075ecd901bb6edcb809041ab1001d2e074bc1d30074c41d32074cc7ec8d850c1cf4074f01cbc073d81a3d7654209041c3e7f506e9819710738c1833075981c62075a01bb3065d8b901a2306abc18371f37fa060e418317f4060880074b01d2d074bc8d03073c41cf206aa9d0a602c1
  | 22 => 0x437219601119a09c93b580fd9658041e38d9fec8a0400b6107180077bc1df0077c81df44350b507491d982942981dfb076ddd9cbf01af757e4a76275e706be874c19e80605019e97f826eda4eb2b056f65772928195da64a041afba43cb2b041e3f95da43a041876074d80077ac1ded077b90bc2bc1c650da8648041d710a9069b09d5bf41e3106ed07d01e3c5a80d642180610f2cac1d6ec84a040077901de5077981de7077a50a82a81dfd063957ec183c27206aa01d73077b81df1077c81dac06dac1a7c62a273061981d38601dfa078e0182e4be076c11f01e2d06a908cfb72c42414732436950e0118462f06d94183e060fe53698a81a62cb1b040076fc1de0077841de22b3077b01d68077d41866060e00076f81dbf077801de1077881de34240a40619c1ca6077e01ce206ac81db7073b01bfa077a01dea077ac1dec56b069d81ce4078b81df4077bc1df7481daa06adca078c8606d854f41abb061951d97d872b20759ea32dda81d9eca8a04372a160122a069ee53698e81069eda530001db9076e81dbb076f81bad077c81d330779c1da1077a41ab2072a08ac1cb894a873a04010c40811b75303ac46f007631304f514b96001db5076d81db7076e8fec1ef72c84241077881d7c072073d1a0728d4981cb3001db3076d01db5076d81db7076e01de1075ec1d68072c01c7b077b41c7f560072881cb2001db2076cc1db4076d41db6076dcfe01dba076f81de0076ec1c6b0778c1de20779c1da0077b01da1077ac1a28076bc1b41c3763f231001db1076c81db3076d01db63f70770dca84805c9c1f81997841c81868076f01dbf075ddca01da95a822f075fdfc41c35076b41b75078841979001daf076c01db1076c81db3076d01ba206b801ce0076942076f01dbd073901d66070cc1de5071fc1df9070d81df6281c61064841d7b076fc1de0066dc1d7e077a41b7b076b01be856f06c841c71001dae076bc1db0076c41db2076ccfd01d01ba1072fc1da4076dc3481cbc076ec1dbc0738c1de30dca658041de3077901cb3077dc1ded0779c1df406f988071c01b27473065c5b4c0076b01dad076b81daf076c01db13f206af50076886076dc1dba068f41b2d061a41be5edcb329041c73077941caf874cb3b041b2d076ed4de9932cec1071e41c78072a18069bd6c41a364610da64180400769c1da8076a41daa076ac1dac3ed06d0709c1ab806de81db02c1cb8075f41c69076d01db54e4073919c41dbc067072f01c2d201dbd076f81df0077c41de7077bbb6a10a410c1954077e958e5a9d0e81060c51981cf110193a0c0076901da5076a0fa81a81ce406bd81cfe076c81881cf8564139073c119430da6318055d01938678077dc900fa01a298f2cac13fa7c76f0001da0076841da207690f981980372988106ac0183c063ac1b23fdcb4290403fb7081073dc1da7
  | 23 => 0x41e7906ffa9d72d2c1875cb4b04e944e01d27da7eb4b04394fec0078d41e36078e01e3a0fb063b59b04076bc1e620798c1bed079ac1c3d071e03076cc1bef071881db1070cc1db2061e41be76f6079f02ec1ce7079dbb2d08241001e33078d01e36078dc1e384790f9063a01e610f10769c1bfc06ff41bff075f01db27a2079d02e40078c81e33078d01e35078d81e3707881db01e60079841df900cb747041c39070b41c74070bc1c3e06fec1daf076c01bfa075e81bfd001e30078c41e32078cc1e35073883b2e1a01078e41e3c078f41e3e077d81e76079941c37061c01c72071f81c2d070f01bf9076b41dae075f00078b81e2f078c01e31078cd1d03d01d3f078903f0372a52010e306dd8391bbc1e36078ec1df5075881d6a075ac1e2633a079882d81fc1d290778c1ec1c01dfb066841b36141aa3103081e6606cec1e3d075a41df90ec001e2c078b41e2f078c41ce7063917e9ae41de2078e41dfb5bb0e7079881e29320075a03b97ec1835001e2b078b01e2d078b81e304712aa077841e37078e01e39077cc1de0079841b345ba071c41d23077e4ae54941cb0073981e9ad8bfc1d67067e57e81ec1834001e2a078ac1e2d078bd1c03c14b4fb0ae41de0078d81e37078e01df20e8072bcae01e6006ab01ce5063881b2f077e41c2a0789c1c7a075981df606ac82c01ab1001e29078a81e2b078b01e2e46f0ef00cb425041d3d77f0f60be06dc42fdba81d24079cc1dbe078c41e32078d01e36078dc1df0075b1e801d36335101e3d06cc56dc1b30071b81941e3f2a20738c18e0079a03481df706ff01d7c2fea87cb2b041ca3078501830065f955f606cd81d6306ab41d73281e6c2a6079e41b01e77079b465971053ec001e260789c1e28078a41e2a078ad1b03b01d66074eddf43d02f01b6f0bd6e841d0f2cac1078bc1e31078cc1e34077b5df41dfe062f4cc96d01b2d071ac187e077d0bece079901a2d079a81bf1312079dd37c1e752c1d8182e065f17d082a406a101e6b515d9feb8a0721bad2c13e8025b71d281d96eb4b045feb431904095dc74a04edcfeb7a04f2f6001dfd4610e10bc62c0b10b25bb5f3328581b262ef5dcc089c0077ec1dfc077f41dff4600e0071d8021d080106de82bc2c01de10ba62a634076bc1d62326076b96e57c41de72ed501b24072cdcb82ed122527806d542d53074ad9d00077e41dfa077ec1dfc077f50f82f81de40e606d842bc032a1c41074b17ec1dbf077c01d25324077996981aff2eb2322ed2f1241ac372992015bc075e01be2081c720b762772b4bc5ee0b3222441b21074a120728d0001df5077d81df843b0bb6418ab078841e22066078ac196cba86539047
  | 24 => 0x52f44a53812f81a6706291fa8007a8c1ea407a94182d066c81bec0fec9680419b7ec9732904186b066d51d41bfe072d40079fc1ea007a841ea44e5165073c41e75072b10061c41e6406ed01e6507ab44f41c720639019f80729c193d00cb845041bfb079acab01e6e4bb069d0187f066d01c68071801cb0061a5cfc18aa473124071b81cb3973cb2b040079f01e7d079f81ea12f6341eaa079904849b98ac1e2106ce41e32467064e59ac1ca4072a448c1ca6072c01cae001e7b079f01e7d079fc1ea0079801e61078a41827a9feb8a052a03062fc2079c1bac5068ec807aecf06dc00079e41e7a079ec1e7d079f81ae807a8c1ea707aa01e27079841ee9076f41b3607aa41eb8079a01eb207af81a6707ae8bc01b6f1419bb06ab81ce8079d81ce9001e78079e41e7a079f52f8bdc1ea2078f41cbd07a901ea607a9c1e6006aa81cfd4a606e841dbc3418bd3260608c1e6e0699860fa9538043ea59601064b0506b941b33063e01ee626807a981eb5071801e6507aec1cb9073981e7307ba81aab07afea7721a8107ae55ef6bfade81001e73079d01e7507af81e7d06ec819a22819b5001e72079cc1e75079dc1ae1079fc1ea1078e81ea8076d81b2f07ac41da606e841e2807af01ba406ec41eb9073d76bfb2281577001e70079c41e72079cc1e74079d52d84d84f849849dcc818c1e7a078d41e7c079f81e7f078dc1e6906784df41c2fba97419041d7f0097541041bec062b41d370075413057e81925071d4706fd41cbc072c15c0bb01bfa06e190a50c85070c81c6b070f41c7a070dc3d01c2d071b41d663b9073c83f003fb2d416f7074f019aeec87329043fb21a01001e69079a81e6b381e75079e01e30073b8eddbd03e13074e40079a01e69079a81e6b079b52b81db13eb062ac1bff2e72b8079841de2079d14dd7941c20071d4cd41de407199707794ed81ced63e543dd2074e000799c1e68079a41e6a079ac1e6c12d079c01e60062e818ff074c01de1079d41e76078b81e7c062a81bff071bc1e7e06fd01caa07a9cb0c18abb87510904ed1f3d0167074d910f563c42b3e977307788ee41de3001e65079981e67079a01e69079a84ac1c2a0718c1e6e078f818b8072dc1c37079bc1e72079cc1c72079e81c38070e41e7b071b41de3079f01cb4072a01c2e07a941cb20709c1c31073841dae7d7ec1eac95a873a045873cb2b04ebe9cf2cac1074ca5769ce810f0318dc0079801e6107990182e070c01e25061b0ff019b1da8eb4b065ea10e81001e3d078f81e60079857a89074981e6b06eb41bfd32a072801c3d076ec1c26070a41da611ba01c2c0c1ea4073bf2e1d4a41074d41c21070b00078ec1e3c078f41e3e079a01e6a078881e71061f01b60070801c2b001e3a078ec1e3c078f41e3f4a01200cb4218041e7a0bd0798818ac0799c1e68078802fc1e6e6fa079c01bfb
  | 25 => 0x5a981e6c5f2068ec506a101d2006fd835fa075841c81eb72f54fa16d23006dba9761d281073993b0007b941ee607ba81b3407bd01ead077e41e2907c901ba2001ee407b941ee607b9c1ee807ba54a86a81e7a076b41da6060cc1eba07bc41eaa07bc81eac1a216a07be81e28581eb407ac01f2e076d0fc41d3e07bd01f2b3ef3f0075d81efd07cd41ab2073001ee307b901ee507ba14a46a41d01eb906dac1eed06fe01eab1a1079a01e2706684198cfc300ca967041e780c1c2c17c065e41e38070b41a2406ac41c2116e06e3ef001ee107b881ee65271a707a9c1ea917f077f46801eb107ab4fb84c0007b801ee107b881ee307b954981e7607107ad8025d0d01078e41eec07bb41ea7079d91841da007bd41e2307ca4207c98fb01d39075c41b2e06df01da307bbc1e3b07ab81e3a07af0007af81ebf5241a417507a901eec17c07ab8bb05f459089dec81dff06a9c1e2806dec1a71069153c41bf0001ebd07af81ebf07b801ee25231a31fe07b981b81cf607a881ea307bac5ec1cb007bc81922063f01801ef400a9766053a836a5d601065c81a7d073953b8ba41eab0738c1c2b06fb48905e8584182a077f178c1e257af069ba9761ce81001eb907ae81ebb07af01ebd07af93fc5fc1f24073c81a81e7e06fb81e7f07b9c1e6707a845dc1cac068c81be2678077f5c79b065dc1a2d07a98f06d842073ac19ee070ac1c37301c3617807aa4007ae01eb907ae81ebb07af53f85f81926073b01a5fac1e6e067a019b9079f41ee406fb41e7e07a805d8186447a070e41e6f06a981a31077f01976074f41ea50dc963804e36c204065981df8753b21b04206af41c3407a881c332e44f306ab1eb419ae2c19ac7ae001eb507ad81eb74fb073a4197b7a6079ec5066acb8c19ad4f206aac007ad01eb607ae53e85e87074ecc073a05a819ba0fc8768041ea21c03fb21c1070d419a52200669836a54e0136e0669d3b819a906a9c007ac01eb107ac81eb307ad4183b781841e66070c41be37f3079d81bfa07681291e9c19a800dcb860419a57a7125d32cac11819b4079f6a5f2cac1070c019a1013c85c81c7f16a16b132077b5e99e94007aac1eac07ab41eb04f117107985ef8406f801eb9079cc5a41d31378766077bc1969078a1fe80372598107ae8cfc1e76654cb2b044bc007aa01ea907aa81eac4ee16e078f9eec19a9641e6d07ad01bbd079b85981c7b078fc1d2e46a069d81a21060d01966074b41bf5079d47181ca3066f819af069f9394ad81c25063b41970075a836a50e017f607be2a4f2cac1a94cb2b0436a4c601066bc007a8c1ea407a941ea607a9d3a45a41cb5066e01a70075b1ed819a6079f01e68073a01e6907ac48dc1c21465061d01bf31b0070801ab507b8c4c4ac41e73
  | 26 => 0x41bef428076b01d3c281be8360074e81e2507e881be127b441be307bb81a99c5ced9c82a54860106ce84072d01ca407880df4ebc1a7a078c8ec1aa98adaa693658e81963cb2b04007cbe5721ca81731379001f2c07cb41f2e07cc55c87c81f7706898bbc2f41ef107ce41ef21ea073fc1cb506a942bc1eb6079843072a41971a97cb3b041f211a1070fc007ca81f2b07cb15c07c01f7507bbc1c3f07bc07a01cfd338067a018f156727307bdc48c6b01881c7410007ca41f2a07cb55bce941d334f607cde5932cec1077ec5f81bbb001f2707ca01f2907cac1f2c56d1ed07dc8ba81f351e5073e82ac1c20077e81b30064a199c4666061901c3b073a4007c981f2707ca01f2a07cad5b07b01df607bb01f3407cd41eed07bb87901861069fc1f37079a81ef7078ec1be307bc84649873a0438c1df8074bc1f70076b05f01efbedcb309041969061841a81ce6332064955841c6e1a6001f2307c901f2507c9d5a41e2f077cc1d7d074b41bb90ae07ba41f31331077d94d81f340feda4804380ed293618e81069901e2212f071da18f2cac1676001eff07c801f2107c881f2307c9159468c1f280b006707ca41c3407b941f2d07cb81ead07b9c1f34069e1af81ea40798c1f362a80a20a42ae6419bd10dec1b6e071a9b06ef1e07dbcbc41f3707cbc1f3e07af81f733f507bb81f3807d901da607da02941aed06cd01eb50ab3f2078ed0b1894ea8fe46af193acac1070a76bfb1a81001efc07bf41efe07c801f215621e2066cc1e310a706ec81ae4074981d7607b841c3107b881f2a07cac1ee41ba0a352f06cdc1d24077bc1eec32a070941ea1724066e81f3c2650feda38041bb007ba0ddc6a41fc622807ac58e01da1076881de0077ac1b7bedc8429041c7606698306abcab81ab196c843a0401be401aab47aa5d743a05880aa5facfc4007bd81ef707be01efa07bed4f06f01d2f062a824e3381f2407af8d3ec06ffc1c2506c8c1c2263b06bfdbdd8a0dd01b7507c99be9cf01aa937506dd84d01e6a5f0076ec1c79141973187001ef507bd81ef707be41efa53b1bb0779721d0ca4136e078a4a070a41f2207af06c8b066c9d950c241739070881e2f131158801afc62506dc81f2306691bdc1aa606dccdc41e67076e0dc81c765ed0a3210804196fa3d962a0658b2c6c1001eef07bc01ef307bd14d46d48076fc6f476eb07ad41efd1ad12a6200e8069a01d2107af81cf93e9073dccb81d76a5d843a04906be01aa132c06bd8197a769333076ce97719281643cb2b04007bac1eec07bb59f44981ef9101bf46ec001eea07bac1eec5301b06b912500dca52041ef71a706fc97f29772128106bd4ef8007b9c1ee807ba41eeb07bb14b46b41e0b07ab41ef5079d41eaf1a507af41bf07e5
  | 27 => 0x41f7307dd01f7507ddc1f785b9075981ca410490307ce01f3907e841f210f607adc206bb03e1cc82b4bf0c881e01cbe06b901dfa066e01f69001f7207dcc1f7407dd81fac078ec1ca3123701eb607ce01fa007e8db0f9070bc3f4007dd420b96c1fab078e99001f7007dc41f7207dcc1f7407dd56d88d8907df41f3607ce08b81fbb081ef577707ea81e395fb069a81dae07a941cf9064dc1efa230001f6f07dc01f7107dc81f7307dd16d5fe9c941fba075881f7b07cd41efd078b9cb818a2531077d01f26074d41d7c1c1d67d98ec4b043fb2ea01fec420907fb10ca4107596e1f10ec1064d40075edce01d7d07ba0007da01f6907db01f6d5ae07cb81f7607bd81f3007bb59cca07e89fcd0e9c9c1d376fe062ec9161381d68101d70091d41f3807bfc1f3607bf81efd001f6707da01f6a07db0207dd01f7507cbc1efc07df41d6f07bf41efe07ec41df907eb8007d981f6707da41f6b07cd01f3207dcc1f74077e01f7c075b81db607eb41fb01b507bf0007d941f6607d9c1f6807da41f6a5ab0876518041da7075b8607db43d41f6e07dc01f7107df81f79076cc1f7a0d1c4207cc81c211ff077a41df607dd0f8c1fab07df5fc41bba07be81d2407eb84d4007d8c1f6407d981f68074c41f7007cac1d2d07de41ef8075c01ef907be81fad077d41faa001f6207d8c1f6446807ca32e19524107cc4007d801f6107d901d3007db81da3078cc007cfc1f6007d841f6207d8c1f645a522506fa81eb907c941f6d07bb41f271fd078801c6807dc01ee406de41e277665ea079d01926060a47fc1f2b078afb2dd0e41078b42101c37078c41f77075a01d266eb078901d29001f3d07cf81f3f074f41e3e07dac1d2b078f1d950c6411a6001f3b07cf01f3e5a1078d01f6807c841f2b07dc51a01c60077b41fa2001f3a07cec1f3c07cf81f3f1220eb701f2007da01f22060901e2207dd01e23101f6b079f8237506fdc3941d6406fc1ae43841e2d078a52981caf078ec007ce41f3a07cec1fa4068cc1f66eb87439041ce11e2001f3707ce01f3907ce81f3b07cf15f47f43fc3a1cf81f71078ec1e2007d841efc07bf41f6507bfc7d418215e2062817b41f6807af01e7b079b0ec41f2306fd061f61bd10187507e88be81a32069981922067e94bcbec1c3006d802365072d0197c341f2d1ad06fa0007ce15f07f15cc9fc0372e9411f31b706d5a6675078ec6ac1936071a41cf7001f3407cd41f3607ce55e87e81e74076b81d3e071a41efa07d881f6307bf07c81e23362074f01a79067c89f41be5301b06a81be3674641b20b041a7c001f3207ccc1f3407cd81f375781f80e3077e81f6c078d81dfb0709c3e81c6707be01f6007be87c077fc07d8c1eb7079d819f03ae341efe
  | 28 => 0x107cac3532001fae07ebc1fb007ec41fb207ecd7d0d21107ee01fba07eec1f7407cf01fa707fe41da907f901abc1419f712007ce01f7e079f81ba056f0fda968041d3c074f95bc1e3217a07fa43076b42073b01ff713d07fd0007ec41db9077881de0001fab07eb01fae16113b07ee01ff207f841d3e001faa07eac1fac07eb41faf5f0270069841fb607dc01f7226807fd41f2f07d841d7c076901d7e07683b2e1ca41075c01ebeedc4209041da007685c569755a9b001fa707ea01fa907ea81fab07eb17b41ff2065c81fb0281fb307ed01f6d07cd41f6f075e8197c077b4196a53806af01d300dcb968041db8edb9749041f2fecb9849041d7c00db96205a5d595958007e881fa307e941fa607e9c2141fac07ec01f3007da81de807ce01f3906ac01daf076a81f20077c41dac075a81d6b061075b41d6e07bac007e841fa207e9979c1d23078941f2b081fab07d9c1faf07da44079c41eee07dc41de7077c12b81f37076a43078a0007e801fa107e881fa307e957981efe074e81f2a0c1faa07eb41f6607da01dad077981ef607ed81f7007cd81f2b4ad078981fea07dbc1efd07f9c1efc078c88cc007dfc1fa007e8c1fa4081fa907eb41f67065d01eec07bfc1dee07dac1da7641af1001f7e07dfc1fa007e841fa25e424207eac1f6407eb41f65075e92b01fb407ee019bf060a51c01fe507db81e304ab001f7d07df81f7f07e841fa25e326320312e07d881cb207d8c1fab07eb01f6407cac1f6523b061b01d791674ab4eb06bd81f22067801f6c07ed81e6d073a01fb7068ec187b07ac81b6b0ef0a473c07da81b44326761065f0cb01d6853806788eac1ca90715ba076d81d2006dcc1e3f090e41d78075a41ab2073b02881cef1ea001f7c07df41f7e07dfc1fa007e844b41f6b074cc1ce807bd81f2a067841d28067f41f724ef52a068cc1a74078881ef90ec06ab01a720e6061b41a7007af464fd001f7b07df01f7d07df81f7f07e817849841fa412c181ef507d801cb007d841fa907ea81f6207ca48e41fb01654a95a24e9061a84d81fb2079ac1ce607ed41a3907da81fb407eec288873a07da01b69164975c84b041da5067ec19e15284bb066fc1a3107cc03a8014c40c107dbc1aa9073e8e9c38c1cfc5b60e506dbc1eba065e93e9965c8681a97db2b04007dd81f7707de01f7a07ded6f08f01d3b075d0407e901f2407cf88d070dd079c81de8072d81e3e07ec0181ec81de9067e41eb45ec07e9c0372dd813b01eb6f43756b5079901abe001f7407dd41f7607de01f795ba23a14212511b07df81fa207e8c1f2207cf08c81eb807ca81be967973307d883e5c8cbf42b8c8c1e41cbf070c41be346a07e901fb307f901fad07ee41ba906d884819e80
  | 29 => 0x10a18254ec86c107cd41e22065a0007fb41fee07fbc1ff007fc98ccacc317e07034b101fb207ed4aac1f6b078841e33a9cb43a041d691690a0dc18fc068c4193a07f881966166079c81f3306bdc9c85a0007fac1fec07fb41fee07fc18c4ac45f01b8b24206ac81aa107ec01fb32a9078c41d680a0d818fb068c0193906ac45941f2c1672aa001fea07fac1fec07fbd8c0ac0a841b4a0c1faf073fc1fb007fe41fb107ec8aa01e3006d8c1de807e801eff062e54e06d0021d09c107ee01aa73f707ae41d34075b01fb66260f007ee89ac1b20077d01b8007fa01fe907fa81fed2ae089fc1ac8181ff207ec03078b81f3e069fc1f7e06ca81d3317406d94007f9c1fe807fa41feb07fb18b4ab41e39077d05e07141fad076e81afd06d801de2074c41efc068c09a5890fd54cd4c81de770007f981fe707fa01fe962c2ac07efc2831069184073ec1fac2a4741aa3079b01af607ed81aa43f40d88d1ec9a18fc1d3006bf018bd0818a907d8c1f2d13e26c001fe507f981fe707fa41fea62b2ab06aec5d81a050c283006bd41faa073e81fab07dcc1fad2a3078ac6b41b3e06a881aa312e07ec80372590112e061e11e418bc13913c13707ecc18b556507c94007f8c1fe407f9c1fe86292a91740660c1f3d073e01fa907fc41f7107eaca8419b8078a41f6306cf01f27069901f6807de41ca007ebc1fb1063c15d01da8077d41ded078f41deb0709c1aa037106a84dc90fc3a25b2d0e8126806de41f2922d07cc4494007f841fe207f8c1fe407f941fe66272a7445c81901fa607fb01fa707fbc1ff007ea01f6f07ea49fca87b72dd241edcb409041e2507fc818ed067d01f6406ec81efc07dd41c7c063b818e0066981a740779c197906bb41de9068881ef42ea076cc197a0db82180419680638402e14841edcb529048063a41de90768419a40819a7066a418e8066a818ed063b01dac074e419bd538066957e48f8007eec1fbc07ef41fbe07efc1fe06212a14ab076d81a2916c0987208041be1077b81af007f901f7f07e801fa207ffcdc81c770668c1f3f07bdc192423c066841fb0065d57dd3c01eef065e54d95f0197e074dc1969eca974904196a065904d803fb2dc1065abfae1ca4106afb67ae16816a5001fb507ed81fb707ee01fb907ee97ec9ec1db3067e41f2f07de81cea07dec1fe407df01f7d2730629148c193a069d81a3607ce819f80854218041a72075b01daf065ec1d61065bc1fa1065e01ee90758018b7065cc1d31062e419f053097cb53a057c01de8235062ea9b2d4e8106aa0007ec41fb207ecc1fb407ed97dc4501f2b07dd81fbe07ddc1fe007de01daf07f9d38018a0076b419f2067d01fa0078d41fa107fe01ea1074b92f81e63ec87549041d3cecb7549054881d3c07dec19f31a817c07fac1fac07cb04fc1f2a
  | 30 => 0x41d4932657c4ec070f81e3e068d4029944815ed078e01e3a079941dfd0dca518041a31fe8432905ab372fa12c1731b80b041a31079901a33068d01dff00282e0a0bc28300a0c428320a0cd9d0bd1d0a0901b3407bc02e5d0e0107f8c1fa70a0e81fbb07fd4bac1daf07ce8283528b07bb81f6b071c41cbd07dabb72e62412fe5744e47682ae07bc4ee8036e5d412eb06ed01afd3ba6a806b881d6606eac1e660769c1ab7076cc353506f881be10065321041bbe070d01bbc6a3181be56a024de0ea8dc4eb0dcc4d000a0a4282a0a0b4282e66f2ef600194c401076901fbe07e88283607ed81ff02e6076a82830078c09cc1c6c072e0be938053b606ec4edc1bbd06eec31cdd8dbcdc6976dce811316a33a93a700282666c2ec54186206ee4b90282e06eddd8bb71d0a4167b0028240a0a59a8ba9311984207fb01da607bf13850b8dc9ca430028230a09028250a09828270a0a19a4ba520c1fe907ec41feb2e1076941efb079f01f6056b2e3675075b55f81969660dcbfe8b052fcdc000a08428220a08c28240a09428266672e740036ea44130207f94282d07fa0af81da207cb41e3d5684b83e62f2075f41e7a06c881e2906bbc1af25fa07fd81af13e307cf81ba907fbc283a06d9c1bad06c941af306cd45e81dfb078d01b2c06c9c1b2b06ca05f4007ffc28200a08428220a08c282438b0c1fe40a0b4282e07f981fad07bd01f2c07fd41e27075f01dad076f81e28cba9749041dae076a81ee7065c58d81da95ac7bd577076c95d41df9001ffd07ff81fff0a08028210a088c3e70a09c1fe207eac1fe5075fc1ef207ca81ef5075e81e34076ac1e77074c01d7b07aec1b2c6350c1e350a0dc1af83e006b832ea5ce413e00769c1dac07c88007fec1ffd07ff81fff0a080a06b8c7101ff107f8c1d7d07ca05d41e32076a41e7506db41b30077d8ad41e2f06c899b43b2e9a01cba932904417606c90007fe01ff907fe81ffb07ff01ffd1c1ab83e2101fbd0a09c1fbf07e981fe0075e81eed07c941ef006afc1d75078bc1da6079c819b20769019b35a60098532041a600789018f9065901d7562f3ba0a0c41fac065941b2c1712b1cba9429059a01da1001ff507fd81ff707fe01ff907fe98ecaec4165077841f6f07ee8282407ef01fa307ef4acc1d7707ba81f2207bb55b41d72072ac1da3066bc1da106bd95ec1af9cba9549054f18b01d7f0749d5ac1dac567272063da9ae14e81001ff207fcc1ff407fdc68d22420a0801fba07cd85881be00a0ac1af30a0881e6c072bc007fc41ff207fcc1ff407fd98dc6881d113c8141ffb07ed81ffd07ffc1fb9078dc1f3a07cd4606a9c1d6e16e07ef41fa746807efc1a3607eac282100b7653051bc1e7407f981be207efc02e595c1079d01ebf079d85f41fec
  | 31 => 0x1062fc1db75ff00dba52041e5aedbd41def641ebb076b07941f65074e0906ee01eaf06ee4197a06dec3f81b7318306de41f6f06ddc1974cba9729041b7407e804d8f4000a28428a20a28c28a60a10620a1c1957f0a2c02868cb754290436dd4e0100287e0a28c2b5f0758c1ffbcb95429042865077fc36e54e0107acc1b6207de400a1ec287c0a1f8287f0a2802a81edc0a0c524c1df907fd428a90a0a4286307dc01fa8077f01dae07ce41f6507cf41f3c072fc1b32070f4899acc1f600712c1d66141936382401c32070c0186c06fecf63101b80d80fcb210c4241337edc8209046c400a1dc28780a1e8287b0a1f1af429985f90a0b41ff10a094283f077e41fa40a1fc1df807ce01cbb07ab90941f3c0d0981bf7077cc1b23070a81c46846d74ec2b0440028750a1d828790a45828a30a08c1df707dab6e3b0ac107aacec8ecc1fe806fc81c27fec2109041b6dcf086c10028710a1c828740a1d82801c522428370a0e41f69063901be3076c0496ea721ec100286f0a1c0287207e3e707fa41f7c1018600709800a1b8286f0a1c028710a1c8287307d77b7a007fa01ffc07d8c1f7b073b41c2106fb9890021c80c13e5060fa5ae10e810708c00a1ac286c0a1b4286e0a1bc287007a06b301f330a2941f6f00ba97306a772de8107cd428770a1e0283007fdc283107cf81f767f2dd50e4107cdc1bad0db7518045074c81e7107ce81b29660a54b83b041a6406fc81baf0dcb658041cf4cb641090400a18c28640a19428660a19daa41b3d42606cf8286f0a1c43841a019b06250f707cdb663b0ec1fec3209041a62078c400a18028610a18828630a19028656a632606f0601428250a1b4286e0a1bc1fee0a0a0bf81de207db4286807ce01c7a06e9553324264f806cb8d8d7e81b3e07a801bed57800dcb6304196e0a0d41f270a1e41f6307df41ba6068f41b3a07cb832d94601075e41f3106fa81cf10698c1ced2b464b821a041ba306fe41ba63a377d6e03a5061e4e99c4fa3ab00283c0a0f4283e0a0fc28600a185a88c881ac1f253c28216f60a1a4286a0a1ac282307fa8be81dbe07cc41f6944cb96913d1ac01a2c5f6079881e61079941e63163069cc1be7068ec1e69101e646c1e66061e019a2965c84b041b72064981b71068f01e24079b41c65675068c41a3e06981bec1e2b06fbc1a3fe84320905accb0028390a0e8283b0a0f0283d0a0f99fcbfc1a1999a841e6612507ff8286607ffc28680a0801fe72f7076ec1f6606ea01bf8181eb238cad6853c432e9da01070817c81e3e671078f5aa81b3a5785b306cf59d420c1e330ad078dc1e6d068f405da941e690c700283b599e19ff6a7a12c1062a400a0d028350a0d828370a0e0283967a2fa06367c06da81ff90a18428620a18c1ffb2f2076d81f61077f41e3c
  | 32 => 0x428f00a3c428f20a3cc28f40fe0b03074300a2d028fc0a2d428fd0a3f828b60a1f428b7079c41fe407ff028f707cb01fb83fc078fc1e2207da01d3307c981ae0466edb98490418c1891a9c99c9418bd00ba943072e9d0a413f007bf02a50c601079d9a86dd7212c13e973c0a4068c41aeb0028e90a3a828ed0a3b9cbcebc3e02a90a828ae0a3d828770a2c4e9c1e6b07c841f2006dcadd320ec1141f252d00789c19f707ee3b720ca410028e60a39c28e80a3a828eb0f50a70a2f0f06fb050a3d028ae079a01fbe341efe003210204282307bf028ff07ec41fe2401fb4070b800a39028e50a39828e70a3a03cc29509570a3c8287207ee41ff1079941df713f6fc07bc01eee07edc1e3406e981f246bd0028e30a39c28e80f20a406db020a1c428ab079941fb807eec1efb063f81efa077d81be9070d5bec1c6e599e41ef10770750028e20a38c28e50a39828e77280f10e20a32110a29c28a80a3c028700a2a81e6407fbc1fba06dac1ef6071d41f3b0749818fd07be41efa070d01be84321c1ca4072a81ca57ea4e5101eff541c6d00cba95076bb2e68117442906c0028bf0a38028e30a391c94e943b828028ec0a1b428a737d0798428e707edf6e7b22c13fa074881ef5435077f41fa84c1fae2c19ca3bda5b943a0400a2f028bd0a2f828e00a3843ac1f4292742c0a28428e90a1a828a4078f81fb10a3901def074801ef33bf4336f407e98e07ba04dcf07be503f8441fb007eb1243b3e23e306ae400a2ec28bc0a2f428be0a2fc28e00ea07c0758cc9428a00a3a028e90a3a828690a28c1e3d07ec01fe807ecc1d66077901ff907bc81dee7f807e8c1c2d6f37b407e9c1faa070906067a9d20c86816b2edb9839042a5d060107eac1ef507b8b2e5d0e4107b8c1ee50028b60a2dc28b80a2e428ba0a2edbf03942d81dc287c0a190287e07eac1fe307eb81f2f06de5abc1bb1071071f8372e96014d2e2eb21da813fd077cf6a7b22c10028b20a2cc28b40a2d828b70e10730828e00a1e81e3407ea81eea07fc01ee906cec1f7a06cf01f7e07e8400a2c428b20a2cc28b40a2d428b60e00720a19c1f7a06edc28760a2f828bf0a0fc2879078cc1fa607ef828b9078c81dba073d41ee842857e07dec3081b680a094fc0fa47070f01fa107bb81fa51400a2c028b10a2c828b30a2d028b56f63760bf0710a3ec1bb14200a1d428bd0a1d8283e0a1e0db81e3207e9428b80778c1f29073d01ee73b34276e807de803f72d0106ecc1ebb12acb97429041eebdb9fc8b04fa7f6e60a4107e801b7d07df01cb51b3fdc8219050a8ec54e60868106a9c192bb65c84b0436e94e010dcb63806e97212c100b9632041e303f942306dec00a29028a50a29828a70a2a028a96ea0b30a40656dc07889584286a0a2c828320a1b01f7907ec41f7c06fd81f6207dbdb84fb41efd07f881ce8
  | 33 => 0x10a58829637a442416d13e0ff07ec1e981f30060ac28b80a48c29240a5b0296d0a49428ec3fc0a0cc286b06be0bc81ef607dec1f6677606ac5ce81cf56e407b981c600a1cc1f3707cd9fa41ee90659418fd3dcec6dc02e508c114a068fc1f6a070925ae14e816e316a07ce83846dc2a4c8601070c52b95c42b04607b9c56b96e40029390a4e8293c0a4f4293e77f3ff1681390fa0a1b81b2e0a3f828ff3f70a1981f3207cc41f7607d8cc07b901afc0096533041b2307bb06cdcf01b3952e5f10ac1510c41a6706c95cfdcf036e4c601760b93c42b0400a4d029350a4d829370a4e029391630f507cbc1c6a0a1a4293f0a3e829630a3ec28fc0a184282c07cb01aee07afc1aef6ad06bcdaad4ca102c16a607afca1ae96b873a041ee3736181f67617320a041b2b0029300a4c429320a4cc29340a4d5dd8fd84fc4c03c4286506c9428aa0a3d4293b0a3d8293e0a4fc28f70a2f8fb828250a0f41f2907ca01ee807db585d08281068f41b6fedc4329041eb90a96108041a3c14772607d841f280718cc61082816a596b831a05a886999fb2e5d52410029290a4a8292c0a4b4292e1380ea0a2985d8283e068ac28ef0a2dc1ffe06ffdabc1f2113707ad00070801c3e06ff828a50029270a4a0292a0a4b04d83a01ef907aec28a10a3b029350a0d0287b079cc1ba807d901f2f079d25d6d0ec107cc01b2706ba41ee81a1063aae5710ec10db95180400a48c29240a49429260a49c29283e91321230e407ca428f90a3a429310a0c0eeb2a610a4107ca81f2c07cb85f41f3106c101feb2c00a48429220a48c29240a49429267673e71300e23428e60a4b828e70a4bc29300a3a028af0a3a4efc1ea307fd8282e0a4a41ff906dd01914edb9809041a01f7907ca01f3706bc4283573707ca9ce01bfb0a4e866b7ec8420905d840321d141545db9e84b04507fb41ea842007f0b70a676f06be81f2a06bf81ead070cc296107b99091d801d2773e46607bb43dedcf20ac10028fb0a3f028fd0a3f828ff0a4804a82f028301c28750a38028e10a4a4292a0a38828a90a38c1e7d07fc0282873306db8407acc1f7407c8c1b3b07cc81aec49cc81f25ba7c84b041ea576c06bec1ebc0b4db7e84b043a41f2b473070bc1bef0a1d800a3e028f90a3e828fb0a3f028fd73e3be127ec8432904282c4640a2f028bd0a49429260a2f828a53b507fb0282472f1fe07dc01eff06ba01fe772e07c845a18b81f2907bd429cc820116b2ac07bd800a3d428f60a3dc28f80a3e428fa73b3bb1240b60a1bc28ba0a48828bb0a49028bc0a28c28bd3b3079dc1fea0a08828fd07fb41f6e074e4193007cb01ae63f846c078a118dcb01c6707efdcb41c944119474c1f32601a81e3407f947f01f8c0a946e46d0770639819eb0db631806db210e810af06bac1c297650fa22eb210e8131a740a0436e8c6010028ef
  | 34 => 0x43e02861071ac1c69069983d01c670a1cc8a448848c00a5d029750a5d829770a5e029797ba1a31741355460c29390a684293a0a488293c07bd828690a284297c0a1b01db807eadeb01d3c4eb47707399f981fa04a300dba60041fa107bf81fb07b00e60e10ae07ac849000a5c829730a5d029750a5d829777b84381a1172133101be50829370a5fc29380a48028670a1fd0a41d3a07fac1c5ea81b637a97e407bf5bb41e5ebc3801c01d01faf07b0ba0a6b01c6d0029710a5c829730a5d029750a5d86804c920c1be40a59c28eb0a4d81ea60a5f829370a5fc29a00a4e028ff0a199ef01f2907fa81bb17a9061f95d01f7a101ca706a071a41f7e00a6530041ba707dec3a41fad0b30720eb1f714293d1800a5bc29700a5cc297417e07dd428a40a5f028fd0a4dc28670a207a89200296e0a5bc29700a5c429720a5cd0d05f45b84bcf0a4cc1ea30a5ec29340a5f0297d0a4d428fc0a4d828630a1ec297642507f9c1b5e981b3f7a57e0184941fab47d0b14e500fec85041db10769c1d41be007cd81f750a0d81d7706db81f7707dfc4d01dc1d04cc3f72ea010b82ecdc9fe8b0696e5ce810a4dc7c4bac1b6907ce800a5a4296a0a5ac296c0a5b4296e7af17816912a0c29770a3dc293107bac283e0a1d828610a91e407e81e846842d41f7507dcc1f71072ec2a92c820a70a40a60029680a5a4296a0a5ac296c0a5b45dc5a04a44801f710a5d828f60a4c028750a4f81f72076b028a6072e828330a0ec3f81ab5079c428fd0ee0029670a5a029690a5a8296b0a5b1eb45d859c4a030a4b429750a3d4292f07ba4283c0a1d0283f0ba101dab0a2941fe0066881f7e77f0a207dcee721da810a0c41cb807dc01ea50a0e42d01ab34af0e40fc079bc28fb0ec0029650a59829670a5a4296a17407cdc29730a5d0292c0a3cc283a0a2e5c77d1030029640a59429660a5a029691731250b70a5cc292b0a3c8292c07b98283c07f076a01f7b13a0a0bc1cb6078bc1c7907df0297e0fd1220fe0029630a59029660a5a029390a5c41f6c07dac1b6206d901f250029620a58c29640a59829677a81711621236f90a4a029700a5c429290a3c0292a07b9028376f8641f7907ce01b320a080181aa0293807cac1f6a0b0a97d84b042ac1f70075ac1b624aa06d80282a27407cac3a4307c841f3107dd81b660029600a58429620a58c29640a595e985bc5804841b018029250a5b429260a5b8296f0a49c28ee0a4a028350a1b428380a4d8307df41fb907da01f6a07d99e06ddc1f6907d941f6707db01d300ae07db41b3f1bb06377d0aa6bb0a0a5ec81b61071d81f2a07c881f726f7c8432090439dbd41f2f07bfc1b6407dd000a4f8293f0a5802961
  | 35 => 0x400a5d429760a5dc29780a5e4297a1a41365871020a4e829a20a4ec29230a4f41ef70a1a828a20a5f41db90a2cc1ee107fb81fac7ad4ec5780739c28334a4201fb206af81c2c072ac1a6c071b41e2a07e859887c01c650b30e80f5
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 36 500 36 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 36 500 36 CC8.checked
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
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
