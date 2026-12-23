import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
   [(291, false), (3021, false)],
   [(291, true)],
   [(2219, false), (1146, false)],
   [(2219, false)],
   [(1144, false)]]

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
  | 0 => 0x42d82e01d801a91aa166098721806a1ed0ac10075213044b85e02c01d801a51611a71621a800f87450459c5a03d85a43b718e010ee63ca42a043bf72be12c1006806844f06884f468d907e162163164505944a03affb2a0a41ecafd8b07b2bee2c10eafd87549045a0194598394594a4c2a4017b17c13717d13817e0bb16c0742108041e00261d90117d13b13c13d0076423045fc4f426194e010e212513eba865490438c5924e990a8100a876007f729d241fdca649041e42b8032a18010edc86807f721d24193c872a0491aea1d52410f50770f707893a842a0428fee1086410a5a75b84b041dc016a0987538065b21d68107e0a1005985a048eea1c86410a01290edfdcb819043b84bbee1c86410058858c3f85903fc5941941805984904944983a81a03aa1da010da87680449400000fc106600eda8707fb6a1241feda82907b6bee2c10a60e90a8063fed87490419403b72841cad876a042982854feca7490570600640630c1dc4f832594e0106d0674c1a801351360f11371381c80d876480450f60f70fe0e30e20a412100b8745043fde2048fee10ca41125204904ec4e43c03c596a10a81069074004c03b04c8032e9cc10d87658041f43c43cb72e0ca410bc0bb0f60e10a26080743218044cc4d656a10e8106c06e0700ca651804025944810c965180419590dc95180400e21280e40ee0e90ec0b445c0e50fb79f0690049449c4a1a0f00e90b90ef0049038049849c3d4021d91010e57cbfba721904f7001210bd1230be1240f87648041c803fb7081fba874906ebe1da810bf0e00e107000fedc70429002a1d8810e00cba768041942a01983802b7ee9d5241ba7f84b04197f72a12410a20a1065965a84b04329d46010ca75380403ee1cc106207100c965004032594810bb06cc9d876a07fb2e0641fecb829043b724e01a74b82b0490096534042594c2010a90bf537421a058ea10a812d4dc842810b8a72b81b064f29ca810039039439828402ea08c107565a843a0439814c842010ea008432707e10c8241f842109065729ce81657421a069cee0ac109651080545cc8281002e01d02e81d42ec1ec1f002a1d0c107c7c032ea4810ecba98043b72a601fdca83905d642a0c8601fb87439041efb2e0ca411773e1da81683b71960165ca74a0400ac0ad0680ae0af0b8321807e1d0ca41008743504261d86010ac06b043210804150c8601064321804021cc9c14c285952a0ec1954a83b05951c86c15025504201a64b83b07e1d042410ca64180401d90441001ec1f1707d601f8329d0e010ca876805afdca7290772bee2c107b69bdcaf87b0401d90cc16832990e010cba9680432ea5601965a74b065a9d0e810780652c1e594ea0ac10760cba6580419819d963f72e0a41a63b82b06992e0ac10ca631804c5908281536421a04254c42010019819c000017c1067000009f0419c32994e010965318059529cac10a876480401d95041000004f0400001bc147f72ea2410cba6380432ea4e01a65b84b07f72e12410cb876807ee1d0a41fb8754907ee1d024193a742a05969d0a8109875280424c84201096521805485d02c100f40258c860163a872a058e9d0a81f87420907e1d08641315420a0415084201096310807e1c8424163a721a040000000f04000007c1000007f0400002bc1098765807fa1d0a41fe874390594dd0ac195a743a04254c8601
  | 1 => 0x11e22a40ea2a606b07d009f09f48e09f88e49fdca86b42b043b6a1a01dba8749045f03cc5dc9f48ec8f06f40372a1c100dba92044aca804a43fb6a60127d130edcfbab048cc99c39839c3a07a002742752302762312771be0670fc0b62782372381fc06906a0b713606c00a974304b187801bc4f07f41d44eb61d0ca4100edb85049e72b6e1a81279fb86549049d83e4026e22a27022b2711b71b8188c48c86b372ea0a411f5448846e08d08dc6e88ec7df2a350ac123db87fd4b07f5084241009a48949ac8989b0522c22d1f122e1b41b51b61f323423317cecbfd8b0469bf61d0a411b0130009988889a088c9a43644948a48aaea1d0a416849c5ac494499d0ac12812b12a1b216112c1ae12e0099099488099888499d606e12326822722824a1ae26b302a04986bc1cc6909b5d0a91b107606400ca7620469de0d1382c25972d2c11002622631fe0bb1c2e819801cc8481008fc9807ec9847f098818001d084810a74218072ea1d24100ba87506ea1d0e411380e223e1fc1fd1fe0b306a1a512fba76549045f83b42cc69868026194601098751807f72d0a410e5865cb4b06572d0e8138394f0e6dc7fb4b065721ce81fb4320906ea1cca41178008bc8c07ac8c47b08c86dc4d43c07c3fb6ea2410f36003b6a1410ec06f2311ef1f01f10740f10f3cbdba9a0436ea56010dba968043c41b88c41b43b04d4032ea4010edc958045a08c45d480fe0f10f017617100ca760043c45d83b71da011673c5a45ac25d086010fc974a83b043e43cc2ef1f6e128112ffedb829044fc02230c74218048004321204c007f87fc6e88808869d6d0ac1161129221a73b42b0595cc86810f21621791631768743209044f2571d0e81dc7f84b0401f71f81b31f91b41fa0065435042d41f86e46e85c42803eea5a011ba0b70074325041fc4fc2845843ec2f01d4213e1a417b1a517c0b417f17d17e0b71af0bb0bd007cc7d06bc7d46c07d81a3fb69d241483c01e86d46d8029d904107b546d82cc1f0495613c07707e13e00da76405700dca73041f836994e0106500ba7450561231ac1e2125ba42109041a0b12f176174706fc6f870ed65380597690a8165da72a07b6bed2c1ba721090547c01e9edfa86a07b7ee9a81a87fb4b0544001e21e317e1e417f1e55c01d4c94100fb847045f81a00261d8811a21a30690ba97680773eea68107f0680f10edc968041883b729e0106806b0fba768041ad106c00a9753065b29d6810096532045d8025d4d810ee009873607ed0842410f7098321804ba83b42b04606eba874090469068e996d0ac165c872a0773ee9a81121006b46bc5a84d42cc194c860100da870045bc2d45c02982c85d2e9d4ca41174
  | 2 => 0x4b98232423d3261f323e2600f90e10fa0c7c81cc02b82fe2c32bf2ed1a32e32ea1b1ba7d84b041b002fa2fb2b62fc2fd16f1f51a22bd13a1e3dca65490468c994a9c783f61d024100a965307f61952412e92b5cbed86a04b9c8b432d94e0165b842a048d802f22af0b81f91f800bc4bc8ab4bccab8bd08403901f9c0ac17906e2f52b42b51660e61255d91b31310e900ba42305700b7655048f32b6dda8117c089d87c44f84c81bcb8439c4cc1c01cc02ed2a92ef2aa2f01622ab2b02b112d2b223827b27c23a953a42b049d87d87dc02594d812aa2e022316722e1e61bb2b42bd2b52be2b800ba8baca98bb0a9cbb550bd0770a51e812c2ee2ad2ae0bf0e10fa0b22f112d1ac0e2064005321204bc88d8717817706412d0e222d0a90ee2710973218048d87ca5ea10e81975a83b06596a0ec10e809752180402e327f2e52a02e61e61a2082d9f0701e12a52a62a726b1e90b81eb1a5742ec8c05c48c49b47b5e0631ef1665802e22e327e2e427f222063210804c0b4741b81f05a4261d8e012e42a32a42e7763b42b041a42d0b0b61a116900eda94042da58ea0ac116822a0ed9638045a45a878dc00ba743044f3fb6dd241753b42b065b6dd6811a313ec9db76a047ac02b62b72722b82732b9642a520630711b42ba27827927a0ab00dcba30436ea4e010ab13d1760ac348848f06e858b2a36d2c122123d1ba3531be3a9d76d2c11331351be107c8a8c190842012b816617cfd84219044d841e41e100abcac09acac49b038c20a22b32722732b80a61712b61ba26e1e51e72a40fc0e412b0f000ab89a8ac09acac450a11ac2712720a30a40a50be1700a61a41b90a71fb1bd0f213d13c2211b722017a00d874507f61d0e41fd843290468002aa2ab2662ac2672ad0aa07d1f91a80ec2ae26d26e0b307f0a00a10ba0ed16c0a2953a82b045fc6d07d83f87a84e04dc7b02947b82986805f87985e02a029c02a82a92642aa2652ab06d1ab06e304c0ab09ac7cc3b01c0f1f51bc0a10ed0eda768044c84b403729dc106f1301eb2ad0f32af0740a600a94a98984a9c988aa078c1e018121a312d098762804aa099899c9a028c1e42d059836e1da0107b00ba877047bc1a84c44c01f03b29da0107c1232291a40f11350e52711b507a0e6127274621740b042618860113fb6d0a41a87db4b044128066127
  | 3 => 0x12757c1d403b83b93743ba3753bb3601c9803e4ef0decdf0aec8a08c8be03e0ea49e828c0261c9013be347dc3fc3e4260842012600a30710e91202612ea26626993ca82a04999ba82b41b07fb6d064100ec8eccdb8ed0dbced4ce8ac08e84bced8dd0dd4dd8ad48888b05c84cc9989d01f48ac1981944d0e885d41a04e0e947f8190032a19011ff2201833a3865b42b041a06a41a4ee4edcdb81a8036b00a9651043a85b41e003f2d0c100eb0eb4eb88944a44b470c90e8221539872a043cc1e0198096db42a065b6dca8107f07e00e9cea0d8cea4d90ea84a8aa87dc4901a0eacda8dac4ac1c8eb89a4b9c7b04a01c032588601659843a043b65960127d0ec965804ba327b6a2811b71ef96da42a046e803a03a133c3a233d3a33282280fd3a43641f03a72622e03a91211224448f29f6d2c106412313e0c5e1e2b022ad87fb4b0459c7acb8c037d37e33937f33a3a02e12a016412027b2251bf3a133f3603610681292720621212310ed9768045a451662e11652e322716812322dc87db4b045a85b02d0b8c5aee90c82411b397da43a04037837933437a33500421050402d080c11e31ab1fe37afedb209040290c94195ca43a04037290c11ab0ec0f9a73db2b047f05dc4e8037037137232d3732f80f61371301ea0ca86580499029cc860100987220402d0c941009732506196d0ec11b6c9db86a046dc5886e2572a0e8100d9cda0c8cc90da9a3391b726532933a1fb33700d9cda08c46fc2bcca82ac8a031ab0a654ce565d875c00d94d98c84c887e18e61ca811ec2780a91ee965db4b047b88bb276a1a8100d84d88bf4d8cbf84906d89e43261da013241b9007532304bf8194c42012201b812f0e10987318040372d0c1317420a043eaea10824117f0984218072636d2c100ce0bccce4bd0ce86906b0a23a1a717707f0682fa2fb1b1edfba9a04ca41ac7e00372dcc11ae0ed953804c9a5b2dd681178c9db75a043254860195db42a06576dca8118500cbcbaccc46a05fc8c469c5ac591976dca8165db42a05c86d02c1fedb40904032932a2e52e632c0c89cbacbb0032ea0c12b05c2c03906f071e16003273282e33292e432a22532b2e92ea2eb2ec1e9589cc9c83bc9d08c49d4ac49d820c7806a0bcc29cbc46d43802e86b07c003263282e33290e20be2ea22c2222eb22d00c94c98b84c9cb88ca002a1d1411663282e72e82ac22a1672e900fdcb5047948a89b8ac932700edba980772a0ca4100dba85076ebe1ec100fdb8507f6e1d24117a2e7
  | 4 => 0x12b74794374384391bc26a26b26c47c2b833726d3a01ad3b547e975a84b04f846c4da89e082370cb421804ee02a1086012eb13736b701ac1a5d765b84b047bc6906effb6e0e412203672693e6a74b83b07fb610e4136368de8eac046d46e42946f42a47026f874210904ad88fc2880210c9413691e81ac46f42d42e42f0076531048fc59c0210c841008421307610842413aab842109048b8bf4ca08f8fb8c9f6a0842411b970db8cccec83f61da0132d12912f1e20fb876804f16323d0e058dbc8f95146d87903e02ec2f88c0dd03f72560101185188ff518cff9190f2341392469c9d4ba50910948a48d86b46b88dc8e101e41a82eb448e523ae7038c4f8db07fc784fa4cb0de10808f0b94de47cc02e1d8011aa37414ab5086e02c100fb74505100fb875046ec043e42d37893c742a04bc0dd4dd8bc7fb6e0641238010e4fd50ecfd90f0ab87185fc9b48b06844c4ff0ff48850a8b806808b86946988bc8c05ac8248c4a3a6504d8d90bba4ea1ca8132336f00b842104684dc402e1c94136a4201ef3681a7371ca7d84b04dc404343f04363f143717a2682a90876538048984ac5ec9ccfd8fdc5e87ec8a05fc8a48a803fb704116400edcb1048a43f2ea60137d2c58c4b4cecfb863b83ef0b23681b010ad108908e9d2e02c13fcfedb809046b0042d4302fd1223702632aaedf876a0403e742d3e842eedbf84b044846b449c9fcfa07f4fb4c9402e100c100b8423049a1d4e10ac11fe20bdcfe8f3f90109909d0a0f8d0a585c03fb6cc1fecb849045950a372a1d241dca8409045c3fb2a12413eb00874030468c03b6d14106d17fdca743904bcff6d0ca41fed4329061d6d0ec1ca7d43b065aa1d6810ac873b42b0656a1ce8196a873a04ffcfacff44e0ed44a54c5d02c132d0eca63804fc3fb5086413e9ca7d42b061cad06c13ef00fc0fc4eb0fc8eb4fccde002ea10c10e72ed2770b03b13b22f2ba87419048f86d7fb6e12411fd2a10b8007641304b8553bcba84329045b8b16fca6db4b041903f725a010c9641804acc8f42a0e989c82c4025950410a5ba84219049c54e610a81c95db4b044a45ac2c58e610a811233b60ad1f80b31fc95da42a0403e13e237d3e337e3e41642e423106316d2bf2690a23e53a33a43a51650ac00ca764049d0294ec05fc83b33b21cf9cfa41906e403726141c9da76a041f41909a43b21da011a6ecfda8a04c8769fed2c122800ee8eecdd8ddcef41e87bcaf44f489cde09884f89909945847d47cc7c07c403b93ba3753bb3763bc2f90f93aa13d2613bd37d3e007e2632f01a52f326a
  | 5 => 0x106f0a023d27226327722f231073db8740904052e52f4eac65db4b04ed41d0edfb3f61a81865db4b04052a52b4e652d3f300b87430509c9a93b08c86b0188dd81a09ac8d88f01b09c08a005285294e452a52b37d3682204e743e20180ec13ad3b11813f402a1d0414713b100dcb85053f52bb721952414444f34704714eb4f60fdca9804484af53b08ad38b61fe12c13ec012f94912fd4947ed0e02e594e012e54e54f600dcba5072eb61ec14f62d3b53c02593b889d3c44b13c8e888a004fe4ff4ba52052100cba6506eb21da8123d4bf4e0dcb6549072eb5dac10eb653804d1272b03b21ff52c13baff21a810feba980404f54f64b14f74b24f837d2364b84b937f4bc2620eba9380402ea4c8100dcba70419c3b2e4e01cb9d76b06e721da8100d876005d8f50ac11f80fb370c87ed4b043e6ebb21a811f30ba65380404e94a54eb4a64ec22f2fd0723e74ac4ad00b76410479f72e9d24126f1e8dba7439047b0036e9d41dba7409050bd0c11c92ad1ccee4036dd141fecb649076e90ca415503361ee0833f8452c894ab27a0be2320f3376011f11f538cfac9a1b0e80ba012fd3851f0cd022ff4a92780bc2300f11ed3744b14b04b2012f92fd1e93811ed384cccfd49986fcd98bf863684b1236e1952414af27357b3ee1a8165cb42a043b194e01012ed2a8fcc28b6e1c8641011d12e89b88fc6e12aae1f50ac14a865a872a06d9750ac12e700dba670404b24b346e4b446f4b53c743a3b81f34b64754b93f24bb06cdb42109042ec19c598e9c38c2c42b803b2a50123047a12eedb87490571ae1621e8142d9000d43250522651804ad4ae4694af46a4b03e52351aefecba8904ea92c11b864343b200dcba004fc12c880cb65180464b320fc580b4ecbfd4b04e37f202a42988a51cd0449cc4f0fc42c3f50c82410118d2a51912a8bf11988bcec82bf6ea10a410a00129529918529d19a59690ec11e54a846646800b965004fa8df12a92b02b4895b843a041fd1b09289b06ed45d082813e900976310772d08241db43209065b2d0e81011f11f50e11ff610c82411f137943d234465db87549076e1cca412633e1011e11e50d11e90d51ec9ac6f8ab05c1837632047c43a43b43c26d1e426e26f1bf0672a847f2600682700693b84a13e507317510e8cdb90807ecc13d0fa0af2793bd2361f836f2613713bf2732fcfeca83904fd48a4fc983661e132e2752703a306a2763bb2643bd432b80b04ef804754764314774324781bb268373
  | 6 => 0x10e65363b03140752e44ea32d5f05ae5af765a84b055cc010c84014a31a11b9d874319051b8b46c139094d14d55dd4d8e895e81996cd6f83845c0cacba8bf0ba0cc005e85e95a45ea5a55eb0b70e23ac0ba7428050f12f13950a56a56a96ac3890a8ccc3a43a0b375dba75490761d4ca410ea0097422041d43ec0250c9410752eb0615b8009643604f1fc078076017857895f578d5f9790c856c8906a4bf4233225a35a45a5ba76329051e51d108e1d76d2c146456746233f172eb722c10f8dc8754904dad6ac1a83b2a4e0106707f016ed5dd5e16f8acd2e55f55f86a968949d498dd14a169418458a4e9d4a812bb7cae4cf405b95755bb0ed8768052acac01855ed5f0e8069c2e948d4915fd495284e556a569940805b75b85735b95745ba1e4337003210204bd969cab91bc3f729a014b35775782376c685d46957c56352196a753a04029d4c81ed8421907fb61064100ed845056996b032e94e01464752841b046f18e9486811bf1bcba5d42b046a56a8aad5d87e86f005ab5ac5675ae36f50db92a56bd5b5190752b37332b005421005017622c0a7521807fb610a410b84218046915c44b8c00edb8404ca405a55a65615a75625a846c43e46f4a35675685690a74394b24f152d43c4291a257156f0169169558169958569d0f5288b956a159959d0e04ecdb14c93c14b158834af4ba579090a15c15b86850ed5b12c55a91b95ec01b032357a4bc16f13d0168968d4f96914fd6946d10ed280021d91812e20086541055885f50d04dd5a94a0fd402e1d541dca854904bb05f83b86acbfa14ed0ac1875b42b07729d524196a853a058e9d4a8156e015e15e54d15e94d55ecf0b03ba53b53c009654305384ced49cee93fcde42ea58e0152400ba96204c8ce898e5d0a810e90750760ecb96805965d0e812b2dcb954904f98ec54e5d0a810ba953806569d0a81dca9549042e5486010eca968054f8fb89d0056a56b52656c52756d602891a0aad5b94b54b95c52d0cb82ea596014a95724f136b96a742a0590dd0ac137456f0da7438053dc02ea54814f40eba958054e42e41941983b2e56012be3771d95241ebafd8b04f903fae56010eca95806a721da81dca9649072a75dac100c8743042e590e0106eb9ec76a04bc3b1ff52c1014dd4e13cd4e54e803f61d4123f2b353a4fafd7654904ad81982e588601014cd3bd4d53c14d8ea13c91a4c37346b22b06b4f652800cba85053f11f14a51f51f93e52e8f520523094848e94904fd494ed93fc05315324ed4ee5343644ef24842f2724f400dca67041a43
  | 7 => 0x59a02996e07b87db4b041dcea4e9c56680a807adca8209041e8021c80c1077531720b041d5a8406a767f07167e6a00746a207507607701a8d8fda95981a999b4284288ded99999cc2726315ef5ee2b55f043c5b65ae43d5e10650ec07d67e0054212043ec9dd9d029c1d8e8406a163d6a363e6a43796642705ed5ec5ee099ac85b45b367a2360665bf0aa5e10616331e801a818f1a898f5a8c2ca1d2ccac106d4666623a05fa62737e5fdfedb329072a36cec1019f18e19f99fcdd13495e98f98fc9ad1d19c4ef18a97a48c41dd8b43b875439041a57d8067a63667c63767d6643f800ba873041dc1e0dc58f18f772e10a4162000a87640499989578d788032ea5012a800a8652057896810b96a10bd6cc2f96981d43b88d01d8032e548107b0765ef5f2954b83b04dcf72a0c241223658321a05d0a0c2c136f5b70760cba518054690828151a820a041effb608241019ad9b189d9b58a19b8d8c032e59c15683e762c62d2394620076321057dd6d56d81903bf729cca410f0654a73b05788234ead7e1695557a631019998899a188d9a42c5781699088762a0543108057b56f13743821b041b58bb72e08641dca8219041a97d1972dd2811a8019817f198c306353e62263b36d31952e0ac1629572018f9986e1d0864163662706656f4dd0ae06c1018ed7dd7e18f87c1a333661d4842415385fc5fd2290e55a65a55a75575eaa65db4b041ed8ac03b699010a15690b11f708cdc2cc1a98895ad5d9865f69b757dc06375f363a48021d0941294d17e2e1d50a41b87210906e1d0ca41b8742090555f162c62e63a741a058be1d2c86c1ca7db2b07fb6c8641018b57a57a98c0eac8810b081e256b34e5105ec4631d6edbf87b0432dd0e012ff742b80b05c86e02c1623625627645ed821090405e462a5ffdca742904f898817e988b29f60ac15540189178178589d50087423043f4029950c12fa5e55ec0ad56e3bb53552d3bc56006b533654a82b041e87802550860195cba4a04665a743a056f432fd3a144cbc863a421a0465f95f55f7007ba5d84b041b405fd571743b82b07b2fe1ec195cb74a04053a421a076e908241ba4d82b057b7fb6086415ee63a821a0405ac5ad5f30e8db874290402dd08c15b12ef3712ed017b57b96a57bd6a97c02541d8b953accb97c56bd6c16c4ccc49d2986f0ed52854e14e55ed1c8f57553a3a64705b736d1740732ee68bb1788cd0dc0cbc1c8c801d47e805ec5ed5a85ee5a95ef
  | 8 => 0x5e91cfde9559d1eda81e99d99aa16c8a8f72e992410ba651805b945ed4e948188c077f7a073b7a173c7a25644782f41a267d5e17a37617627636a565a873a04ae178403b72cc1dcba849054c09f403fb710132a6ba72d213c4c84014c85015fd4fa1752205766bf0ba75180772a5d24122e6a36bf005310205aff61cc424112f0ba731804077473077673177700d8762046f0989cd9cdc7b372e1d241279689d149802e1d8810ecb658043b2dda0100ba6520596e9d28165ba94a072df612c16fd07d07f77465b943a0656dd0e81cb9d84b04898076776872376972476a47617b43f76b72a72b52f5236b30f26f56b20b66ef2645eb3675e92f15ea7326726b60665217314e50cb9658058e9dad8bea761da81677678b9d876a059e5500a654505b8458daf8d643a82b0458c91656b716a0e93e06720c9643807b3f6e6810fdc65806592a0ac14600c64218050f31b69d281131edaf87b041c91f8ee0073a6f673c73d7241382346fd6fe0e36e8cbd876a05c85991199bfd9bd68d891be19a838037254e016bf0b613a01cddbcdce5ce9cc0bb001d084c10f90fb17f42e13f32b6767276e856c62166d0676670054302041cdd0e042c193cb72a07fb604241b72d81b0407306ec7326ed7336e300ba8130509d3ad88aeba1da816f12d8d07ac32ea520142c07c3a0dbe876a04bfcd0ca652805889ba54c4752d7242e00f0942a81b05f62e0ff66a6fb3f5653b82b05284e98fd8182576dd2810096426041a8258842015019c19019807256e1727728bad876a06996e0ac12e05f63fb00fed87050c5b9436ea52014204f74f83742f07264e966d070cae876a041b99d44a5890bd43d4facdf476b56f5546321a065b6dce8111ccae02c167867967c67f67e6a1416320a0401233c4e9201be9ad9bf0a5ed6740943218059d1d948424194ca63a059d9952e0ec10edc948043b655201c9db65a04f8c325506013e46720ea01bc5ab5bcc3e5976dd2815e3743a82b0403b5950136b943a82b05d950ca416350ed5438065b6dd2810ed9438042590860167e675283c9200c9654042550c2010e7653721b057d9536dca810fdc938042edad10d88428193ca62a0698ae06c101afdb8832550e014b7c9db74a056ee552a0ac10c94218043250c6016b594db72a0590dc86c10b001ae838657298e810954318059be1d0c424101acdad5ad9aed9916c5aa18fd9a19819a99a59b19b59adaac2a82f02a406b26b366e6b466f6b543214ea9ad99d4a857f97f59857fc2b55e95ecee91b03b69960146a1a267b1a90e30e24c7bcec8690f90ec2dd94ca414dae61d36cec16b701ab9abd9a9ac19adac4032e99814690783a52ba00eca64043b29960166e6330f76395f75f60a657363b1fc32940b5645a006e00a7432042b58ec32e90e011f03b6
  | 9 => 0x5e33e0ed3ec0b40ef7fc0720f37750630ba753805afcb896f00060ec183c7f7060f5fe0183e2e506226f4c3d5ce59f5ff5ff9ffd6e89d43a4a9048c380298ec19f81c83acd883b1d983b4fa002ea58012e82ea07a0751470c42b30b74218043bc0060e018397f4060e8fb9d8c291fed62e34b44766ad578474060acba8bb57001837060e1fcc18397f44720e53f472a7240e46797f97fa7fb33e5a826d6ac67a2e307e4270ff06e5eb06f3e42e50e80710e90770f00ec0ed0720b9752805912d63b742a065d2a02c1a97d84b05d4ea0ac153b942a055c43b6a5a010edb53805086a02c1771060858f7b6be12c1cbda75a06d7690a810cb5218040060a4182a7e5060adf98182c57d2b341bc038c1d4182d7ec7edcbaed8b054841cd6f01d82b4ca467777332b42b608182f4a407f7687693e2001827060a1f8c1829060a99f15edc959a42e61da017e87e97eadcb9849059a0ac0ad4ec850959518cac95d82b9aa0aec00609018257e00609d5e1c881c1f99f9cef802a610c143f2b52b795a842a04ae0adda95a9d4adfc9fd400608418227bd0608d9d8fbd951d0ac15fc4e86627e37e417fdcb9749059894f02e5d4e010a7007532105cd4acc64e06a00b973180538bf610824101fe9feded9ff1eddff56d87e07942d018d8f1ef5ef9e89c80dbcba41959bd8f48f4bec1fd6b818101a30074321041ca5cea0ac15a70725b22fd0097430059e8cb82ea50e015761f64fe1f1095420805fc05d10882e9d0e01068dcba72905fc4855bf8a84aa4a8ca9f72a50a412a72a40095321054e508681dca9329052c82ea4c601319420a0407227ab7e87e601fadfb1e9dfb5ea1fb81e48d115a71e92ba62d7ae7af2f26f117462edcba809055f8bb02c8c8402e9d801974a82b041e43b2d8e011e707907b65b974a0402e98c817e0dcb7429043d9d0aa02c100a7425072e761ec1721a80b049ba596e12c196b743a05df5ee1ee87b98edc86811eccb7d82b0407bb7777bd7787be15dfcaf428f72ea064106b742a81b041b407757bb1b607232d0cf065d8742190407b67b77727b87737b95b87307317326ab32b4af2a572f0a9876805ee5de1de75d950e412af2b56772ea0e412badc8743904d8402a60cc172f06400874270595260ec1060267077964a83b049c761c842415220e672d63012326f25cb02e99060172d731d8741090407aa7ab7667ac7677ad0645ec4eb76d76e2ff4a35ed1ed2ab3cce574fe539007643104b215b54df721d0a41562d874209048d8ab18a88fc2e990e010fc737269dca642905de899dcfb7298ca417ac0ba631805cf5cec07a27a3
  | 10 => 0x1061e418bf0638047f37bb061fc18a0062c818a47f67720628c18ae09e986e8187b556f018a57ad153c418af7a363b062a818a9062c018ad0018bc062f41878062f818bf00d874305e881c402d950c16637f065d897ec187d6ae062bcd94df5d91fcc1ac3b698e0145c3af00d86550431d9062a0fb1a2c18aafed74090418aa0018b6062dc1872061cc18b9292e003b5d1411b65f6061e0a5b420f816d8fa4fe59b32bae1a81e87fd4b0490018b2062cc186e061bc18b51b300d875105ebd7c81873061d3fa1d5241fed7549072bb5da813e24bcb65ed4b052bc03ae99415ab3b75ad00feb85050c83ae1da010018a9062a81865062b01867626061b01871779dba6549049c0187a5a74bcfedb549055f9895486d02c1874b40b069b6d4a816250ca62180400628818a3060f818a4060fc18a5528dc87409051bdedd777f7290618c18643f12b7061d9cacb9467ba37d061c41e8a061d1fb018673b6061cd26f2ed4210904183e865d42b072bb61a8100187f060e818a007606185d90dfc0061f0187d060e0187e060e4187f27a499f9c901dc183f061803fb2da010fecb98043fb2d60142f0757e50fe37f14ecc331c8c3fb21a01374001877061e01833061e41834061e93ccdc58ecac5a90d5b8061ec183a060eccbcde43bc1828061f97ac186c7b70628054317b076d1870fba958051ec33ab37b3390f11c8001875061d81831061dc1832061e1af09ccb677773070061e41838060e4abeebfb228142a0706a41c187b4f00b5321804caf2d750ec1351dc18673a77ab335b5ca63a043fb2a601ca6ed4b040061b8186f060a81870061c402d94d010685ae060c018310b63218041a12a8bddddcdb0df4df8e80e851e80061ac186c0609c186d060a0186e38495107221da5bcdab4186f060b4182e060bd9b43c18c1590f809fd084c94a85ab8c8cab8db0600ba764056925aa10a81060f9689e89cea10a810a40a21306be5e332708186f3686f237f364570738374475060e9bf5bac18396ed571060ec1838001867061a01823061a41824061a9e9c187096a843a0569c182995ba73a05cec183a32332232f3256e832632732832932a32b32c37932d5fc32e0018640619418200619818210619c1ac72780fe281868060a19991fd78d4f4ee49e8a9cd943d03d82061ac3c5e916e0ff800618c186506199de5de8d8c20609c18385b70f912b3c1f4006189ff8186406194ff16cc2cdd801824060cdb95788ba0777cdc8721907729c864137293ba72a04dbc0060f8183f7fa06181fec1861065272103e1cf15fc1862060801822196f438d4dc2a4ecd8dd08681273
  | 11 => 0x72a3b52c100b6541055ddc6fe67f0c193e064e4247d0649c18320bc060c02ec3b02e42c80064919c1ea018c00659c1923065a41924065a8187e060c95d4186d060a0192a064ad06f0064e03b01c12461579676064b94c0f666668dba74190544b10a7210804192f14032e11416b72d0864109652080530019610658819637fa064c83dd4dd0428106197fb504241872d41b06eb61d681061b8ebc9ed4e88428193cba2a06e8b506c1001939064e9af169d5b5add5a4ef818737f2001938064e418f4063d4193b4a82e2060f9fe5b854e5e899b818f7063ec2a194e010bc064a81801929ecba849055a169c77ef562064c8363562d56a6b46e7063d1e9d28818fc521366821b40b040064d01935063c018f1064ddaf198c3a9ef018f7ba7d42b05ef4187e082d439018e6063c48c02d9fe807a347e063e1c86102c1064bc0064c018ec064c9e958fced5cd05063cd4a9ab8df9fe5590e8818ee62f00a652304e900064b818ea064c18f418f1062f14d98e259690ac1527635221d750ac1752840b04dd0decdf8947b72f4cec0de419206a937d53f62a0a43a0063c40298c8c137eba3d42b0419250cba31804c69482810019260649c18e2064a01929063d98d4606091a8c18e8063a418f700765210418ec36c93a852a041948420133e622571537852b41b05a80e900064841922062f41923064918c14891c5ffd9f818e306391a8818af07f2418f609880cf01e8ea418e70019200648419225f707a534063d59f5984667e2b8637521a042a1486013a0527063ea14ad02c15e1317520a040701d98ea14a810770620018f9062d418fc3a03667f7062ec18bc37d33437b5f867752d0018f8063e418b4063e818b5063ecd76d6fa7f637873a164379062e818bb062f0e8818230f673b6ef3a33a4062994d1295bad4d81f03c43b6e5a016377be489b9d875a06e57612c13a54ef542e9d6a1028175a842a04865d428162f0cb9218052b9d852a040063bc18f0062ac18f1062b018f20cb953804bb1eedcc018b0062c418b212e2796fb7310b97438044911e82e82e02d80063b018ed062a018ee062a418ef0a2060886774062bc18b0063857e5dd86d127b35f80e55418b34bd060dc981e841f47b418bd0c18bc093e9a8c56840018eb063b01b58b018bd3ff062f9e540063a818eb0629818ed687adfa18ac18ac71b772ffa1a813fd865ed4b053d800639c18e80628c18e90629018ea7fd2d791ec8d9dca5990da018aa062ac18bc06b0e0062b18cdfb5ca8fb418207aefed854905ae41f5fdf2a761ec11781212237b50edb63804032a4c81062d6d97612c1777fed84090418b24e2521840b05986db614a810cb6218040062f418be
  | 12 => 0x10678c19e4065fc19e50668019e60648c19b42b57b61792bb065d419e70669819a72e37b9063a01976067a8ae9cec19bc3a860ee0bc4bf5abcc85a3232bd3242be0019e2065f819e4065fc19e5060dded418e80628c19a36f157b5fd0669019a572f7b87b9064b83063b419ac7600668418f8063e7b2e10a41771066d81878062a0fc018aa065fc19a90669d1a59066c8d063ec1f418ee3bd0019e0065f019e2065f419e33a4062b96f1ecc5dae1d4ca41062f419a106688187557a5b800fedb704e0629019af761feb4219045b9cdc19ab72cca7eb4b0418e90019bb066f01977066f41978066f81874066ac5c48b018e1061f0197c6ea7ae065f9ca1ec5ec978d34266fb066b0d67e6ff0629818f2063d47739062a4dfc18790a3061914dd08281066a018a00619a10ac42c163b7335f0fedb109041976a72db1b04dfc18f30660fec938040066d41971065c819b87655e9edbfe8b055ed689e9c5a9b8d7bc1977061effa108641063b9d95086417a9172b6ea681061e818bc162065bc187c065e418e2065dc18e5063b729fa12c10669c19a43753a55a52e17e60019af066c0196b066c4196c066c818ef06681e8859419b3065c81973066d819612af7a500fedc50594dd02c1066987dcdc419607253a2061d9cac3254c201678573c9d875a04b949f4dc018bf2a296cb74a04ba8a90baca940066a419aa066ac1966066b18cc197c7ab53e065ed59018ec670066b5ed8187706099681c9d5f95f15ad9f9efd4d419b0066c419b20019a8066a41964066a81965066ace99b5a613e7aa066b0196b066bded418ae061a54f818e8066c4294c860173012c1c18f2341936064d44e1dc56bd6c4187d5b96f55a6793dd6d56b0f063d8192407711a999f96edc956c002e1cd417ac832b40b0418ec063b4006690196006699acce3c1967072336637064ce569c8681873d42b04e27f064d4f061ec18e9062cd2061f01e940019a106688193d0668c193e06691d984945ebb2ea024106b37e7e26fd1ec0669019630659018a60dba76804186617d06699f89281dc82ed7ec18bf066a032a59601061d04d84e50e83b6e560123a0cb9638051a46f1bf42c05a40065ec197c064dc197d064e0197e6aa13157977d6bc064f8183c532064a8192906399694187112c00ba845056b1ba15e4183e45ebd3a96a15fd89d8bf2a350ec1875d43b053d55f818e76f6063d56b01a19dee9750ec1ba7d43b041909ccca18a41929732840b05969c8681a65d43b04186c062eb27b69a8151a320a043fb2560106895cba3a040065b8196f064a81970064ac19717e312456c061b0fb9fd9abcfbc1930064c41874060bdfe0fc5bdc3cc1dd94685a06bc56d00ca845072a3612c1060c19ec18fb062ddacb729086416a00fc4a4
  | 13 => 0x16207418341e866d6c1825064c01874067d019f5067d94849a49e4183f4687b1061e51b018753bb2e21bf5bf0edb76804406899dc47981967224065d17ac7952ec9cc193c7a52e613b1fb32813d0cc1652341fc2ea1fe1ff220068908872fb6a681222060fc89089489889c0068c41a3235e8c19f34e026f162001a2e068bc19ea068c019eb068c41830061c1eac19f1067c8183b3e6061c49d49948dc8e08e4c9425e82217a21462f616b73b16d001a2d068b819e9068bc19ea068c019fe1e3313f19a0192b061bc19ef067c019f1064c9e872e3612c1b75d84b04186e272cbad84b051ccbc96ddcdc5a459c7d98ee90a8163b942a04af8b8432dd4e010cb9758043063c4193d064dc196006d36442a810a04bccbd0bd4006780998192f0679c4b92bee5f612c14b0001a220688c19be0689019bf06894e4710b32108046dd8f018ff0618c19e30679019e562f1fa061909a14d869c3fb2ce011a75ad53252600dcb95053fc2d94c201064a7725952414a80fec968052a47fb25fb52c11feb3c972a041934972a81b040067e019f9066d019fa066d419fb1b563317c0628019bb066f05f85fc18a200ba976053e53f47e53cddac6ac68031ac6254a452c4a2529064893dc0067d819b2067e019b3067e5c94186b1ac631063d019b8066e4187f4310658419a5066f419a41a776e06485cb018e1064b419eb1c036108c15af6230679819e306286e9fb52c1ca7ed4b046941920066c4192d16cdba72190727ae9a81064b5c0019f0067cdd91bfcbb5bd819b60679c0067bc19f0066ac19f1067c86b1fc418f5067cc19b2066cc1c43f6ea6016ed7e47e579ce85fc42168fa1084241064c16a1fe803a1d141061a578c18ba2ed76a5bf5be4a7067d0197d2b2067d419e1067cc19e3066a84d0ed00067ac19ec0669c19ed066a019ee436064adcac19bc7be1a15a4626063c418ac066b1be85066b9ce1f85f89dd05add8c18f672f0669430648818b6081874066e418775bd5be769062e459cc066e1b8818a40628c18b162266d49d9419a94cecd407a5560649c0067a819ed2b53ae59da00067a419ea0669419eb0669819ec0658c1929066e9ef05fc19ed066b0bf8197b067c1efc18ee5ba065f019e22333ad761063b4ef85062c819b37676b4116c1ad8b84eb872e2536210a04cacca4bd8ca0c9800679c19e80668c19e90669019ea7ba6f635fa56815fc196f063b418a819ca019eb066a9cd1ef5ef9b9dc8d5f9b5b81019272019ee423066c5d9419e0062c3f2e086415addbf876a0430019e40679419e60679d5e5c761067a038019eb066d9bf00
  | 14 => 0x5ab04c018247a56ba001aa5069841aa7184881a68069a5e9189dae5ab81823001aa406a941aa6069848e9f941a680f763b204b49061b81867624063f45626123063f8c9c006a8c1aa406a941aa66e4239064ac1aa70f61c8065b019e80619c196a061b1a982c489819782256a8104b188c186d001aa206a8c1aa406a948e0192a06391f8c1aa60669c3d44cc0325d9016386601419b26e4181968061f419e60619429c186a062c04c03065e0891b8888da93fb508241065d5881a94186a129001a3b06a8769950e4112c067e5a8c0068e41a7f067a81a600698419e857e001a7c069f41a38069f81a39069fc187e208c8197a73d06a801a3e068fddd41a240ef064c1eac1a2a068ad9b41824eba874904197e77842306794183716a1edd2c1064cc18620ad7795a57656b56b0062a9df9f85b8dff42f9bf1ff856b1062bc18e77270c18ef06a8dbd17ddbf84ac18736f96bdda7eb4b040069e01a79068d01a35069edeb48b8183d06080197b063a1dd41834a87ba4b041975063fc1a7b068e41a3a0ea668776762069f8192b6eb7fa7640648419300699dfec19226be069a9ff81a69062c148418366b6062f1d9dad00069d81a77068c81a78068cc1a797b6474065d1cdc1a38068e8192a73b064bdaf81835734062edeedcfdad00069d41a76068c41a77068c81a78673061dc3b88ac18b72e1069e41a38068e419363aa62e065e818b87fe4340a700a982305d0619db44aecaf81a6d33f6290622ba2bc4bd33c57607c066d01a6550032d950150a8194e60ac10cb5438054a4cb4a32c32e0edb938043d08ca56e9d2813aa3b233c00c965604cf4197fa72d81b04eaedb69d28193cb62a0432d90e01b62d81b04ea0000edcb00582a732d53b972a06d769d281237001a64069941a20069981a210699c186606299f85e941a680689c1a28061c57ec1a6b0629cac89eddfddf019a4069b48dc19a75fe6f17b86cbc4cb196e90e8195ba43a043b6d960100cb65204390319486012fc0d965d0a8122b708b1efd93c6848c84001a3d068f819f9068fc361d8a012f7061f819ff068809f0187f4f43241702f822935ef48c05fedb690a81001a3a068ec19f6068f1da4183c081a3e067f418670698419e9065e81a635f406989d800068e41a3b068f0a8d7b8cd81979067b019eb001a38067d01a3a067d41a3b0618c75b31ee5f1067ec19fc5ed2a2064f41a295f54a106484c81ea519c19f6765437190f9d9c19e64aadba742904196206488196e065a0c8c3f0dd43f6e8b606c1325323742810b04eb14e9082813ac4620019ef068d419f0068d89f419f753527a2e727b001a32068cc19ee068d019ef068d418a7
  | 15 => 0x106ac819fe6fbdca842905bb0006bc41af206ab41af306ab81af4066a9fa1bcc18742a7571060c95c82164723066d41d5c95ba55d0186f1f957606b987c8183326f06090006bc01af106ab019fb2a6325064c8025d958116207007307446e67e060b03ec18f36bb067f0006bb81aef06aa81af16bc08a9019ec060bc1ab02ef062d9fac19f9161066bc1aad0720730689818b22b267d770323067ec19a5060f5d061a019b4001aed06bb81aa906aa81af02a3067ac1aaf160071072060ec1a757ad0668419a6001aec06bb41aa806bb81aa9068b0196106bd4599fec32a27ad06bc01aaf067c44fc1a7a7240700712b4068c402e9d1c10679019f66680c406999c858add9c3f9ed1bbc006a981aec2a0101aad06ab84f55d018a90ee069e1ebc18e3a965439059993ac1a6400ba433058a1bb03ec006b9c1ae806a8c1ae906a901aea27d7f61819e506bac1aa906aa84e818e90843218041a610698819bb065bc18ae068c41a7406a068acffc18aa0639cce418ad678277068b5ba58841a6eeca84390418a37e4469674063819dbfb6cc2410618818e246a842b30b0418ad663001ae206b8c1a7e06b901ae5278063bdfc43a61da01060881ae506a904d19e018a906ba01a70068b0195fe41ae927206606acc18f5068981a28066e41816068947181835066a01a696eb00ed987043643cdefd300edb87058fd0236304e9b84b7b66e46e81670689c1a2e13b001abe06afc1a7a06b801ae1169dba73290419bb063fc1a7f06a81b89fd93e019201747f7067a598c1a25001a78069e41abf061904068801a7f7bb760061f0006aec1a77678524066b8361d8e01067ac9c018e7671069841a7d062884b418ee0dca7680403b7250145209af54a5ef83adedcb6ba6382456ec739001ab706ae01a7306ae4588021d8d0126c0638d9b41a3d06ae81a790e97b5129063a8187e25a6361dba8183473713113e0c1a25fdb420905eb04c5af819fd001ab406ad81ab726a069e049dde58a87cb4b058060841974661662066a5cfbee108241b84320905cf41977067e4182b761001ab0069b01a6d06acc197e6e20628c18bd069cc182e062981ab86a3062bd8f019f6060cc19f895db43a058e8006ab81aaf069a81a6b06ac41878066e819ac06ac81a70065881965a75b43b041875065b9b85ac4182b7fc069e41827065cc006ab01aad069a01aae06abc18b97bb262066a9fb41ab0069b81a6f061d03fd98c1ab3068ec19f743741f901ab423d439454c818be069f9cb82e99e0186f067c418bb6b100d84330419f20668dac8036d0cc1a95d43b058a0773c061d9fb019a0183b6546014f195d873a0479c362700a7512041870438
  | 16 => 0x41ab8063f5d80196c061c01a7866a068d01aab06a890d41a3606bd0187a06cad4bc1b354ec06406cfd59d5f5d8958819419a3569061841b6b565001b6c06ca01b6e06ca41b6f00b874105dfc192753632106cb81b2f57e063a72eb6e2c106bc81a2b069bc18ed53706cd41ab5667062e01a302b2063901b6830b22b53b53da74db2b054ec1af0001b6806da41b2406da81b2506dacabbb61d0a41874db2b0419390a82fc067064895901a640629c1b6a06ca01b2906ca9fc94e418b22bd069ac1aee0689bb2a10a4106ac01a3363d5364e7576662068a01a706a300b74250539d69802dc80c14b5064b41aef281a392fe06db06763b21b04d061d594dd06c1069e01aff222529841b20b04aa18ea10681001b3e06cfc1b3a06d892e81afdd765329041a7c2b04ad068d01af4a6db43a045431b20b04006ce81b3b1e10ec82c106cf595d0c681517430a041a7e001b3606cdc0190c481061da10ec86c1631720b041a2906bb4006cc81b3306bb81b35067ace6c2068c01af406bd459418ec574060d558c18b0001b3106cc81aed06ccc1aee06cd15e81a24067f819ea34b9c186068197306bcc1af406bd401d94cc10649c182f1a3063e018ec52e4fb6e5065ccfe0193b060f42d01ab8067c5f5a918b067e5af41a3b241aee0975318041a6512997612c1062b01afa067d018a8276a75d84b041a3a5284aa001b2c06cb41ae806ba41b2f067ccb88183b548068a8186d06bb81aef6e917f063a14a9b841923060adb8c2c01ab46d2ac1a37760064adbfc193706bf81a6206bac19e306bd01a6a0075430041a380dba6380549036ff4ff33f065814e9ffbf608424152152506c9c006ca01b2b4f706c8018a64fd6fb0db7438053f8006c981ae206ca53a01a2406ba019254f206290006c941b2606b841b28066f81834381a23061981ae706ba03bd581af01ab306ad41a323d5cd5c95dcd141b2133a0f6e950a4142152363b001b2306afc1b2637d06bf41a2106b9761d50a41001b2106c881abd06c90adc5299dc186206b901abf069b019ea2b2267422fed7429061d3b4ac127215d8f486c1001afd06ae41b204fc2762b3060b0606b8c1ae05230e74fb4e8069a15d93b4ab959a1d3486c1370fed2109041af9ca7ed2b04006be41ab506bf13dcdcdad8fd8bfd8c13fd3e0006be01af906ad01afa06becab818273419f6060e41afc06ae81abb16b06bfcbe41aa60698c1f042a907d7f70d1dc18bc2bc7fe533066c559829d4c601564068915bd5a41aec06bcc4941af10781ec56c5603f423706af47b47b87c47bc7c00068b99c0006bd41af606ac41af706ac81af82ab067cc183606be45a0197e06bf0bd81e4807a061e0af42d908601062e0ae018b7060ec6b0018c8401065b0196d069ec19b40c1a2b
  | 17 => 0x41bb206db41bb306db81bb455406690d9c18e00ba0a0063c81bb506dd0014c84010669819a706ad41978065b16b81afb6ad06ce01a713610bf06906aec1a7906dbc1ba21d0a01b3d096cc18f606b941b419af064b81a7e06dec6069d81a0192a001baf06dac1b6c0a80668818be06d881b72066942064b419ae06b901b6506edc1b6706da4006eb81baf06da81bb006dac1bb157d069f1a99c801b795bf065a8d901aac06ec81b7106dc81ac1941b36069bc1ab306ce8029d944106be01a736aa0604fd063ec3065a64db2b041bb406d901b6600183757e069076001baa06eac1b6606eb01b6706eb419713600b3079065f41b230649c1bae06db41b32069ac1aaf5a85750668019a156206bd5a9cf33b0b9062a818c1ab57675f3069cd2a7fb60ca4106eb91f8457606dd14a95dc1b29069bc1b2406c953e41b28a64d83b041b2906cb2e1d0424106cb0006e981ba706d881ba806d8c1ba906dc0192416b33c062d54f9e881979067a01b6906da81a7a779066947cddb41aab1f97380074327047a0197b065f129419e806bc01ae306ea9a88cd818e94a612a06be95ebaebe1ec114187006cdc32e9920106c8568c1afe5a44625ab5ad56323406bd86cd18d1992e919c18e8468ed9f87b04036a5c41001ba006cf01ba206cf41ba306a901b3500dba65041af706af4cd5dd01b6206d8c186a063ac7e81aa41f206ba8186b42f67c062c8491298006df81b7f06ce81ba006cec1ba14250063214042981b07065c0ccc1ba106d801b61060fc19395687324b9065cc197447d06a887c01ae906ba0021cc84106c90ce872109055a01b783ef721820b06a594ca4167632a53847a46e06d8c18f776e56eecb820904187806ca81a6c73f76b061911b81b2b57006cb41a7c54186356e47f001b7706ccc1b7906cd01b7a06688196a0c206ce81af2065b9eb41a6506a8818f506ab419762c1aee57f76c56c4a8066b4006dd81b3206de01b3306de4c7aa06684196907f081b395a9063d01af1065b5eb018f956406a84706ab0006dd41b3106cc81b78008743304ca8196707d063069c81b37069e4196a065ac193057206c801abf67106bf0c9428cd32f5bd068f57b41b210c814036e1041001b7206dcc1b2e06cbc1b7532807b06dd81b35069dc192e57053d7274ae76306af59bc1afa06cac021c84c153e0a006cec1ab01ac06c901b27001b7006cb01b7206cb41b7306795cf802594c0132506588187e07878306cc819e6621069d01966064dc192b56d53a7a306ae99b01af7068c018ed32007e53c06ce88069e81a35068e01aa60eda758041b2c5362b60c1b6c7fa195801af5001b6d06ca41b6f06ca81b70068eddfdda41960323061f01d81b3006cc418eb065901a72722
  | 18 => 0x4eb12d196a086812684b46241794b5a43d82b045e52df1bb692814b7001bf206eb81bf406fd51e57c5da0dacea0192107f06da81bb5062d05dc18fa06ee0036e9cc10087323041b7f06cf01b7e134063c01b617315aa06d941b6b352d8197f5ad7ad6395af0659819685f006e8838c19265f106aec9fd7d4a857c8006eac1bf23a50f87a4063f8a06ec81af4063b81b3a06df5bb06e4da018f706dfc1b7656606e817c81bb556306eb959c40818fc5b14240f75fc6615fb001bee06ea81bab06fc5e0f77a33a40c1bb1063b56e57c81b2c06ce57f17f8dfd7f4036084c16360f34610f406fac006fb01ba806fb81ba906fbc3d42ece8818fb1c1a6100a6534041bae5b6063a81b3706cd81b79063b1d95cb06d4df36e0842415fc06c841e81bb407356556606f996e83b81be8741820b058ec3c14e9042810eeba4d21b04006f981be706e881ba306fa419b90ef0b558df0406fa81ba9066f019bd066897916c41aeb06cc41b6e6e33770f507f06bc41aaf06df420679419645b55b35223fb06bf01ba406f89799589581584006f941be606e841be706e881be806c8c19b846c063d01ae30689c1ba706ea019bb066f0193d06be81a286bf06dd5dc818fb068c01bba06f8418fe06de81b2b06de15fd7940150c48106ef94c42f4006f8c1b7f06f941ba006f994066d8de418f20ec0b24c1ba606e9c196d066e419ba4e306ba0197f5e106cb9b801b6b3740f207c06bb81aac06e881bb506de8b68318c860106edc456306581dcc19e100ba833041b3606bfc1b3f5b606cf018ad3e95e94e706c9d684183e4a3064931b69ce814a6001bbf06f801b7b06f841b7c06f8819a606c06ad83f2996015345a94e0066c41b3706f881ba106d981a7f0fa0679018c19b4066d41ae9fca83290435ab06ea14fc1b3806ce41aa356006cf14b69936cec106cf41b60581b61001bbb06ddc1bbd06de02e1d960106e90193806ac41baf4bc06db419ad06df41b7e06ab9eb419b90678019b04ba06cbc1af85af06af818a5060dd2f53812f81b3506cd81b3906cf01b3b06cf92fc006ee41bba06dd41bbb06dd81bbc065d56dc19ac36f063a01bbd06df01b61066bc19b006af81b246b636a0e807206b901aa206de080ca6508041aaf0dba6580595d0c28107f081934066d41aeb06dac1b6706eac006ed41bb606dc41bb706dc81bb806a8dc9c1ba05e6065c56ccdac1bb906de01b7906c06cf41a7606ae8906c801a7b6b20685250e407a0c186106da63db2b041b6506ea4007907b06db41aa9001bb206db81bb406dbc1bb55b506a9deb8da0196e5b006dd41b766ec06b9c1ab706ce81ab8069cc1afd066c5abc19300e15ad06a801b7d06bc44941a78064b01a8183e5a5079001bb1
  | 19 => 0x40071881c6306ff81c6406ffc1c65067a9ab41bbc065c5ee19801b60071981c24070941bea088b05c55dd9f41bf006fd57f81b6d661070899884fc9c5885ad17fdac19941b7c06de40071841c6453e067c0706cfc1bed06fb80071801c635613b3071945854fce99ff40070fc1c6006fec1c6106ff01c62065b881683f507a066801c63070881bf263d62a064f81bed06fb81baa53c7ba065808a41b6a3f03a54b94b367116006efc1c291819ee4b70719c1bf0071a01c34dba632904353f3b1160d7654290448458d1c85800070f01c3d06fa41bfa06fcc1c60dba6429055dc1bf306fd40070e81c3b06fd81c3c070f41bb506ed81b2f53706ecc1c3e06ff929c1bb23ad06cc41a6006b17e06cba5529cec106eec1bba06ef52bc1bbe001c38070e41bf4070e81bf5070ec58449c1cc1a819673ee06cd81bfa06fec1bfc067d18d8193706f981ba376706f81789ecc1b633e95b95e40708819c1bf748196e11a861d34cac1067981bb206ed57c761d50e41064d8917a06881798b06df41b7e001c3506fc41c3706fc81c3806bf18d019fc0e2633064d9eacfac1bf87f206ef5fa1ec199c6e81be306f914d18ec1bff06d801c3b5e7158d58d84081b2e06df145e92e65ea2e76635d7a0b957981a3c5e406ec01bb4001c3606006fe198dd8d9886e596908681001c32070d01bef070d46f18d019613e87a806c941afb06fd96f01881b375be7f106d8c1b2b5e2068e0193206c985d81ba7613e00070c41bed070cc1bee070d03a1d9201066e1e98f98193f1d8b81bf206fcc1bb85ba1b566b06eac1b7b06ef96a96f06ac5a01bae5ea3e1008420304192fca8ed3b045c96f99520cac106c981b7462e301b755e02befed3209058bae934cac1001c2a070ac1be606f9c1c2d00743230419b100dba8305df82d41937070b01beb16c06ec01aed060f94f41bb60c1b3338b768001c27070a01be3070a41c2a06ff02d01b7f626064d9df419a406fa81beb5bf617762064bdac85ac192706bec1bb75e106df01ba24ed066d9f90197d62d5b90cd5730095434055cc1be0001c25070981be10709c1c2806fe8193477b37e3bb1aa066896f41beb1692fc5bf06e8019b4e87432905d919b4706ed81c2d118cc66322b66282b50c963180727a1da81001c2106ef41c2306ef81c24067d0de81ae8341bf606f9403b72d4106f981af906d9cbdc1b315b4067e56d4acae8f60ac1001bba070856f55e16e01b765bb743820b056e54690c281181b6314006fec1bb706ff41bfe5735fd65cba4a04ec16d01b7206ef43fb1960106bf89b01b746b17b817d066a01b2a66206bc8465a731a055c96ddcc6082c15b45b3001bb2
  | 20 => 0x58903c17c97b41a99b41be95e0732a80b05d5e30cb641806532d8e815bab63d82b040072cc1cb4071bc1cb5071c01cb656e46906b1fa06e801af5071d81c774f34ea0699c1af676b57b0b972180552e5ce8156d437972a80b041c2b2a15e20709d5d899499d7e40190c8c166b067cc5f42e58c601001cad072bc1c6a072c19e118c1941c717ae6f0067e54981aa07b25607e426d081915d41b7626e5a30b5140072b01cad071a01cae071a41caf0d1881919dc1baa4f8071bc1c70520ed87219053d5bb81a3f070dc1beb067ed2914908e08e90c9d8def55b9dc80072a81cac0719c1cad6f31f1522069999d41881c6e070c84e9385ead5c9eb08d9ae49852dd04e9067e93ac0072a41caa071941cab071981cac069c01a6a06167406bac1cad071b01c6d070c53c1381ea81a3d067d41804e41aec5717ab2352b106dc81a7c5a606199bc9ae00329948106dfd4ed69c032d9581267072b565b906ff96f092371b6ba1da8156c23b23d0939d01d58da9cca88e00072941ca6071841ca7072a01bff06f941c7606ae10edd5f52e11326ee06b9c1c68071a42881baa06284183b06ba15b5e9d4cb6a7a1ec123d53f5613282365bf5e75715e3c9da65a055c88ed7848e40072881c3e072901c3f072941a69438681bfd071941c66070a81ba87a3067b81a3173a56a22e067f003b6e9416ea7a353d42727253c53e3252336a25bc54ba72a055b48d15bc0071fc1ca0070ec1ca1070f002595141581c2e06b813a81c6107188197777f068c81ae122a22b659421a0590e60ac1233231b64d82b043ed5854fc3e91b31bb65281a94d82b0650f60ac14a3001c77070cc1c79071e8acc1be142d3d4c81c3a070ec187306ffdde12ddcbd4fc88d0ee5ca815323fc0edb438049994ec8aad369ca8100cb644041821001c72071cc1c2e071d01c2f071d41bec57a06fb41b6706d950a0a0ee3fa06ad12f81c35070d95efb2ea0e414a8772066f5dcd8f01ab44684e14b2069901c6e3ad4e300a732504bcd52e9ce8194ba73a054a83b6d52010edb94806d769ca8152853152623c001c6c071b52f819f906f900071a41c6a070941c6b070981c6c065e0b3ff06d9c1c6d070b01be3066a4af01bf706fe01bb41ed3fa1ee066e41af0071901a25667006542504c06fc0182017724196806dcc70659c406fec1c260b1139144842060941bf556706fd01c6e63653d0e3001c67070901c6a0688d8c81bfd06ca01a66067941c32872b21b041b2c6395b60bb001c65071981c210719c1c22071a0fedac01bbf06d8c1c690709cae15e87a58847a81aec071801a2163066506fb41b2606e8d89019ee069918883d52f819e3657210a058c03259420106bf01afb0b2
  | 21 => 0x11c1c78539001d2f074c01ceb074c41d3206a8d3dc1b2b070b41b71074cc1cf1073c81cf35f75e532d071d0c941b7253a00dcb970418a5328329c97d84b041c655e60b942180578e50aa02c106e8019ee067c419ed0c97318054cc0074a41d2a073941d2b073981d2c4bf0e1241c27575074b41ceb073b01ced37c06bb95dd580182a069d56bb2e995241072981bb17e0070b8ab41afb5265600728c19f0071b59853c0be01c6f070842e594601dcb9649052b53fc1bed77f5ee070dcbf4bf16f0187d06bfc32dd46012ff062948c03dcb8c1d2c6ba432a80b041d2d071b2572dce81b73d82b040074841d220748c1d240c2e41bff074941ce506ea818222a607198299086015a15a0001cff074801cbb074841cbc074881abb073552d42dc1bfd071e15ac1d23073841ce20738d1941a735791b9874d82b041b7456c7ff761071f87fd3dc1a7956e5774a64a57bd0608c3fb1da01060d0806ab01c78071e55a83a15bee721d6817b40b95418055b9ef81c7a00ca95204eaf27b5da81064cad7259281071f42d50420156d001cf6073dc1cb2073e01cb3073e41beb4ac0ae06fd01b38073e81cb9072e9fddce41aaa072898c81b3956f52f7fb060a1e950a95c5ef5ebb72e5ca415b87b90972108052943067072b02d4c42011d2888063e07e529449d28dc8c0073c81cf3072b81cf4072bc1cf506f9dbc1af42a9dac1b34068cc1cb5072d93e81aa657773b062a41b350075327054a95941b6c097431805dfc1ce27a8068d12ac0194c841843d21b051f07d2d71d0e81c74ed2b040073ac1cec0729c1ced072a01cee579062a1cd01bbe23206a9dba5ad928428dd91f06cb41cae072bc1bf15227ec069fc1a372e27ed7f2071ac1b2e5b306ed14901abe52356c060895f81904d0aed89caac9e43cc2a032d50601206ccff93ddde54a94a169569cdb851e267f43a821a05990aa01ca31b7431820b045b6d843a040073981ce8073a6dd360ac152857d06f8c1cba071fc1c71489f032d8c60106a071f000738c1ce4071fc1ce5072801ce607b72c06ed81b2552f072981ca7069dc1ae906c996ac9c13b04659821a059525cec16f0070f17cc1c38063001ce0073841c7c073881c7d0738c4f01e0187d06ecc3071801b220728c1ca45ab7e1069d01a2c070f01b237e25a806ea53a41ab35f2277129381f55f65ae9d2813635f81c1959f06dc0072f81cbf071e81ce0071ec1ce1076070d84e9c9c1bb106eac1c3e070dc1b20072841ca27ad52c4f5069c81a2a0ef5a962706c85dd9f8169939c1ab106ec84d94c4c5f757b073362181aee5f01375e6070e58b81c59b0029cc8c1070fbfb68ca41741a80b06d9368ec1070fc5001cb9071d41cbb071d81cbc46f07172206eb01c7d32c4f07bb5a126b0ba7418041c395e7
  | 22 => 0x16a7001da4076941d60076981d610769dd23106acfb610ca410769c1d67edcba89057a56e41b3663b6b70fedc38043fb7160109cf572516b4001d7f076801d3b076841da2076906381be10768c1d626b406f88cbce9c554314c8601339203064cd6fc315086010fe001d7e1ced48240075ec1d7d075f8c0768367a1da816aec5d964a042e50c60163b6e5197fc1d31333064b432d4c2010c3210804ebf0f658a81962a81b040075d41d762c284732e072cc19280c1a05001d72075cc1d2e075d58f419c1d766a712f6ae1ffa084241c5da94a07653a0ac16a30d943180717650e816ba140075bc03150d010c5431804314c42016b6001d68075a41d24075a81d25075ad3f84801a15485101baa074ac1d2c5b606ad01afc62607399ec41bab061a98c01b3b0738d684fb15c189d8955c4bfc20d0819e81cbf1745fc7773283292fd17062e0ea0b60e7001d6947b7f6074ad69d88800748818bd0605fa7f5678001d65075981d210759c1d22075a03f419523c206e9c1d28074a41b2a5b3061981af906ac5d95e0738dd8deb8186706ea01c6b2ea073dc1b3876657d07381ef8bdd5f81d6e33533c6773245fd07607d0a1774001d64074801d66074841d6706dbc24fa0fc06444e074a01cbf3b7060cc1b2957b061941af806ac15e9d91d7627ad061998b01c6a2e906cdce91d955f1ef41a71074fd1b8cd17e128d69968d6892855e41c2f5a55a05a8774071d5dcc1b3d0a05a976e001d63075901cff075941d20075981b6e06ee03ec18d0341ba55af074981d27072f95e8186406bddd8dd85eb18ac18652f006e9962e86e27647bc069c15f3257612c146e5f65f757d068c99d16819d96895c81cc32e50e014741c1a240dbdae4f60ac120457400c66082810770cb931806e7610e81001d3b074f01cf7074f41cf80f320506df41cfe073fd6881aef7a406df968d5d15b14e5d0681b94d82b05d2a08681767001d37074e01cf3074e41cf4074e81aab06ff93b43bd7101b79073e81cfb53006bf1694183877a06bad6f1cdc1a3f072d5c896856c1a5b106de92f52fd2f81c3d06cc41cb2074c81869570060f5b06b996ad1ac18818c84eb060dc1d31071882d8c42017e1639721a040074d01d35073c01d36073c41d374ea0ec50c070c81b765a0074e01cf6073dc1cf806be56895ac183506ba01aa05b9341cb2070fc1b77070e8ae41b2753256c072bdf8018e1067f01b30071e4c910f802a5d1411999ccdc53387ac33f77c52c4b94ba060e54d42d9442010b97518054d018b1071a4ac82d94c6015ba336066b16cd6ec18b6
  | 23 => 0x48ac80256a08681061ac7239141b7f001e3c0ea077f9fe290ee0ac1077bb17690e81516320a07693a0ac10c951080656908681001def078d41e36075cc2f81df6077dc1de5c3da62a041de1077941baa4a76fe46b6ff773dcb8109040078c01dec078c81ded0e907781bb01dc1cfb6be077d01bbb765065859dc19326671ab63d1723e26f05636efc5da64a043903150c2016b576a06e982182e5db440bb0b50ba001e30067882c59b86b80078b01e2d077a01e2e077a41e2f0e5070b81da60a77340769c1da8074841881e30077bc1df00a2679062e1bd08064f5ba01c2406edcb064b819330ab67a6636bf06a0a30a4074f4295d981e3106b1a70fed9580713698e8100da952041da873872b076a40298c941669621a80b065ae9ca8106a840078941de10789c1de2078a02f818253a80768dfc01cf8077a418260feda680499019caa41c2a073f01cfd074d41cfe062954cb3b058281ded7a5001e220788c1dbe078901dbf078942ec1db5073d41cef7ed4a5075ec1de4077941de6b76543905af41db006eb0b077ac18f97a37a7eb8742905fb403aea141075fc192afeb7429076badda810da6518041c222a17c1d7b075f5cac9d91c81da168bdcaeb8b07b72cca410dca658069932cec1001df7076cc1df9076d01dfa0b06f47e2073a81dba076ec1ba12dafc1ba2237075e5c888075d8196e7c1d7872606ff580dcc41f85c81d28255061edcb829044001df5077d81df7077e01dfa141d6e076e772ffa2c1075e418f1075e01cbd001df3077d01df5077d860da6418041d6b076d81da7075ddbdc1de7e87410905bd41b27683bc0077c01df1076b01df2077cc2a5bc9eec1df4076d01d702a02767ae3c5ac1da50fed9480653698e81001ded077bc1ce0076c7b72e0e4107380dc09c41cb506fc81ce3001deb077b01da7077b41da8077b82903fb61a0106efaebfb6281077b41dac076b4036a180106dcd8d4dac1b720fba658041ae8063b9fe419b8076c72ffb6281001de5076841de707e076a5ab4dcc4fd4b01cf5edcb549041cf50fedc98040077881de3075f81de4077941ec1a490d9651805eb0c841da4076940365950162d06f98c841878ed87329049919eda9c1b6a13aeda8329041d3c6310da652805b98365486010818be0638ca66f36a001dbb075dc1dbd0740e87658041d38075f41d7e075b41d696ad074e436550601074e5aede981afd0768d54372fa1ec1edcb8090773aea6817ae0dc954806572dca81001db3075bc1db5075c01b01ae22eb0fd9658041d76441d775e900fdc94048481ce2359067a81af56b30e80c5410804589ad43e80076bc1db0075ac1db1075b01db20680fb9658059a42a01bf05a9076c81d71075cae7fb628173806ecc1bf006197b72e62413aeed87439041b3f062b489d6d03fb71201072ed9c99997a85a01cba5e51240fcb658072ebfa2c1cbfed9a041dac10e0c43218041d21c4d963a043d41ae90bc
  | 24 => 0x41aed069b41a6f06ed03e81d78001eb607adc1e7207ae01e7307ae45bc1c7d363078b86076d01cf807ae81e78079e41e7a075d81d770097541041cf80718c1cb22f572306f901e640618019f04c1c3f072dc1e30071809eda8439041d770f776f0698c4a8b94b725071d41cba078d01dfb076b50077942c83cbb72cc2410e8079f6572e1281060e0fc01c7c068c8007ac41eb2079b41eb3079b81eb416a1c633e073cdbf41e74079d45073d01e2c07180ab81ae7069b9de41c01dbc0709c1e3f064f6597612c10719019b212f16b0fed96805f850f1d8c4c07b90f849dcd81def132cbfedaa0458c1a6313e22b13f2327e2160162001ead07ab81e6907abc1e6a6ff3e56f9079c01e716fd078edbec00fe083001ead072e01ca7072b4007aa81eab079981eac0799c1ead16307198187538192a07ab81e6d079b81e32060d01d6b077a002a1c841070f41961301bb8078e01df5068f81a650738c1866078a46078901e250bf0a936315d95f8c1c34076ebb6a082410e60b3edca829041e71065fc18290a80ae0a90a5066c81e28062a02a9906082c10aa0b50af0ae0789018320e927a001ea5079841ea713e7b4075e01e6807890193d761070c03a0ca81cab075f41d7e075fc1db6001ea407a941e6007a981ea713d070cc9f01872331077f2e9d0ca4107a9c1e660799c1a60079b5ee0193b06fe42b8cb0183f13a7ef73f1240e17fe2ad070bb1769d281076cc587b69cca41075ea569cc681651720b041ac0079f81e7f078e81ea007a8418e9077e01ea207989ecc186c060e81e68060ec183c001e7d079f81e39079fc1e3a07a804d81c396c1df507a841e60079841e250609c1d3e064a43f01c81e2c7717b2061ac9e81c2c077d1ec41e670e6b9e876a04c738edcb819043942981c2676d0628c7d8183b00dc65405cf160dc9658053c09e03b250e011c1db8079a41e2a06fc1dc01e2b76176b0628819a30d9543805ecbafe1da81d9eb65a043fb64e0193da62a05ed1ec9db8676d078a5da9eb00079c81e2e079d44ac1a27061a018320f32630b97ab7a72c1e35077a773a1da810dc5438041d7407899d91cc81cb400da6420436990e017a210036591810f4063201877061b9ee5532dca817b5061900079ac1e6e0d94218043f6532dca810759c18617b2001e68078901e6b1212e6077ec183e06fddc9c18687280d96438041868075e03b8187100dc95205c001e210799c1e22dcfeb9a041e27078a02bc1e292e106dcc00798c1e64077fc1e65078801e660fc0e40a10e306ffc1dbb0799c1e260789c1deb7ed0749018ef61de0183177506fc81c6a260078b41d7407f7206ff0fe8768041d3b77c3f20fedb98041bec7a41bc481b703c1df0dbae87b0419f57a50e4c5dba4a0516fe6ff722077e03254c60106ed838717698e8109fec3b4414a9c6
  | 25 => 0x106d881c2f06d8c1db2076cc007ce01f3a07bd47c41f2206380207bf05cc1b6217a060801e6906abc5d81ac6881c6606be95b01bed5c1d25001f3707ce01ef307ce41ef41f0071c01d6b075b01dbf071e01efa07bec1ab8074801a71077881ee506388362b7ff079a1fc81aae17506a071965ae10e8156a69506ae8007ce07b81ca948a173001f3407cd41ef007bc41f371ed072fc1e3207bd81ef7072f92b1fc01cbc070d4ad01b3e00fedb4041a3e5602c207bf45b85d49079ec1cfd001f3207ccc1eee07cd41aba078c01ef4079e81ab9073f0007cc41f3207bb41f3307bb81f341ea073d01dbc071c81ef5076a8f281ca50987328041c69141ab116e34cc41efa0640c1d803b6d0c1281a25166001f2e07cc01eeb06acaa1ed0ec1063077b81e7c06c001f2c07cb41ee807cb81f2f06fac1c65072801e2a071b41eee074801aad065f7b61d5241c96d43b041cf4ed43209041e71001ee407b941f2b1e1076cc216606f9c1cfc06916a06cc8007c9c1ee307ca41ee407ca87801c7b3ac07ba81eeb10ca01ef16c1a790c1c28073d14e81b2b067f44f85a761fad2c106cc01b52b01a31001f2707b89b07ba41b2f7c1d7f001f261bd13f07ba0689706a8c007c8c1f2407c946f01ae007399c078d01ee7075f01e7206ef0585b077901b2d541c79101be8dcbe84b05c3b0e843209048074941c04b819fe06bb41e2d079941e6907498007c801f2107af01f2207c8c1ced46e071075a81aae077f81f2407b881e260097651041f26101c370c1c3c07ba41b81951bd29c1e67073a4deb8752904b124466001efd07ae41eff07c801ab3077ec1ebf07b8418a6167076d01aa807994b078a460c4067e84a8007bf01efe07ae46d41ced073a41ee007888707b9849c1e6207983b729d241067e04a3fa10ca41fe873290769fa12c117f95da73a043b4007bd81eb207be01eb307be4b0fcb873109041df307adc1eb807ae43dd0f5de41a20a75cb4b05b47c5390da751804369cc6016a3069ca9cf2cac106df3fb2c8241001eef07aac1ef107ab01de5481a6e07ac81eb3edcb849041eb895cb83a043072e944c19f8eb87329043b8007bb01eed07abfb72d0241115981af3065bc1e32072d0007bac1ea607bb01d6343707ab43001ee807ba41ea407ba81ea507bac6841dbb076d41df9078b41cab07aa81eab07ab04981d611c1da946e075881d7c067cfb72d0a41072c50d41ca6072d0372a1a011263772bad2c1a87eb4b041b72d9ea86a041b6a0b9078ad0f41cb4001ee207b8c1ee4079fc1ee5da8e43b04493b6a1d241320281aea070f41ea42f1079a01db6061e03d7b72a1241da8eb4b041eb307aa019bb101a6206b9372ff92c10729ff90c824107890007aec1ebc079dc1e7807afbfad0ca41eb43209041db7079ec1e7c067901e210bb0728fae1d5241001eb7079d01eba
  | 26 => 0x56f81ab61f6074b01caf075cc1841d36074b41bee06ea41c3c533feb420904007ea41faa07d941f6607a841ea2078c41ea3075c81c68078d0007ea01fa907d901faa07d949841f30064c81eae079a43cc1dea074941ce907eb01f6b07db01e7d4ba06cfc1faf077ac1a6007380182f07ba01fb122b073941f7a06ec81fb0641c78587061c01864072dd8074cc1f6d7bf074f0182d22757f06d9de9c8a41eb907a841eed076b96f1dedec42c596e90a81c5d973a0521fe3377e70076213041c2096ba42a048f8183fd97e84b047f4007e881f3e07e901f3f23b079d5107d941f66065068e85060f87804f44a81e7c074b45e01e7a07b9c27a106ed03942d41a41f6c06eac007e841fa207e8c1fa45b506cf01cfe07d956d81e6f0a022807dac7ac1b6306dce5b2d0a810748436588601001f7e07ce81fa007e848dc1e7107abc1f6107d881e77a9c965a043f259601068d01ab607b85200fca9404183706db01d260dde81b3406cd96bc1e690a4ba7e84b041f641e55b51fb07b806001f7907de81f7c23206de01ce706ba72a3f92c10ba07df01b79668075f7f90842411f8651740b071769ce81da7e42b045817c8007dcc1f2f07dd41f3007dd88b01ce70c1f3607cdc206ab46d41b640759c6b81cfe07cf41cfd06bec1c74001f7207dcc1f2e07dd01f7607cd41f36075e01a2a06ab01e6a079ac1eb906d8c1e6c7d3001f7307cb88a81ca0076e01f351a97f61ef0799c007dc01f7107cb01f7207cb41f732290799418aa141f7407ccc1f34062941d35068a07bdfd41a7136b079d86b81ea122f081f78079981aaa1ee076dc6a0007dbc1f7007cac1f2c22827607dcc1f32068d1bebb5d952411a600ed87504007db01f6d07ca01f6e07ca41f6f225071ec18a6079841dae07dc01f2f074d13b018a106cf418f707adc1efb367063e41f74065b818242c1d7207ac41da106fe41bfa141e7d00dca94041ba806aec1d7007abc1c47b1fc5bf15e5bb01abe5ea4e3c97d43b041b74073d41db60ab076e3176a0e81076e0007da01f6907c901f6a07dac8846981bf20d98768041f2a07cacc23a26500dba9004c073c44074cc1bfb06ca0d06fc46c02893bbb72c82410b44ad07506c816a81bc1afb13b078ef67b2a2810a74b207894007d8c1f652c1f2707cb41885e01d95dc1eb906b881ea4001f6207d8c1efe07d901eff07d947ec6881e3b07aa41ca87ec5e5077a81ca307c98f074ac1ded481979075dcb06fbc1e307f106fc2e10c4241075078dc3481c7a081ae217f501bf60a707b07d0a407c078892bc007d801e7154007cfc1efb07bf01f621f8077a8317d079c01bfe60280021cc94106da0007cf41f3f07d801f21edcb749048e802dcc9410c1d2806fc3ad08424107607d075077ed2a0007ce81f3b07bd81efd073070
  | 27 => 0x14b9064e07f88884d81b2706be55907fc4a45eda7429069d32cac1078ac4a372c84241212dd381391ed01f38281ff52211fe113892fc007fe01ff907fe858c1d3907ff01fbc061c019fb0a08029d0c60107ea07fc282007ec41fec065a07ec6a84229b2d0e81a63cb2b052ec4001ff407fd41ff607eb01d3507ee29932cac14e1fdcb209052c0007fc41ff307eb81ff42aa13c06e994e018ad07ed41869075f09c08ec7f01d2007c981fa207fe419f407f981fa407e98306bb87f81ff036c23a1a40da63180419e607e9819e707ea41fa807ea8007fbc1ff107eb01ff207ae01ff813a07cb41ba453607ecc1fa607e84186726e07e881f7c073f81fa507c901fa807dd81fa9dcae87b041fa6e87420904007fb01fa807fb81fa907fbca941faf07ec01f7b77726b22422a4a607bf4007fac1fec07e9c1fed07ea01fee2a43002a59401184d41e2c0759c1d2b07fb81fad07eb90f81ebf06e841ff1078b41aa2069f01f7906a99dd41d22061c41f2a26d076bc9a4186f22207ef01a6207bc09ac187022807b070b41efb67b46a074f8707e3e9268075ac1f5e941af107efc186b0ba6218041f2e201ba306ad81f2206be86b43f2e560126113be87fe4b0769b90ac1070001fe507f981fa107f9c1fa207fa09f81ebe06a130181e27075881ca607fa41fa807ea41f2a077ac807fb01e28069f41f7407c949a09901d797fc2667ee060101c60061075981826ed8740904dd418a006b981c01d6f7f1eda740904007f881f7e07f901f7f07f949ec4b41c6c07e941fa607dc5db5fe418671fa7b577aed84209057d41d355b8061f5e1b927b1b77c007f801fe107df01fe207df41fe327912b641ebe079a01d3d072841d2107f901fa207e8c1da5075a15981bf3078c0196806ddd2801fe7079d01d6a06bad0c41f2007fa498c1fb0075aca07ec81d6112107507589807c941de6076c45168065dc9eb8b0727fb628123f076c5d873a042e02901d63078b05065b4007ef01fbd07de01fbe07de41fbf275075915881e2c065901f26563079901d3907dfc1fa0075981ae7074f520759c6074f87e81b7b1770fd0a11b2154ab2d0842410a3075865b2dca810da865805b070a84001fb807ee41f7407dd41fbb072c41f60074d41c81f7b0739d4f81e28065801d41ae3074e47feb8749043c84071a42f41e31070a01e30d9eb86a041df0625b29ca81001fb407ed41f7107edc1ec1e21078914fb72bed2c1074c03c01d34077a040f154007ec81fb307db81f6f07ed49ac193c078f41eb4070f01e3a074bc1fb607dd54e01e22075e14f01abd074cc1d7a0779c1d34074e09077fd7dc3bd3e83ba1b290a8196ca42a04372196014773faa281d9ea76a07a9fed2c1001fab07eb01f6707da01fae264070d41d70074cd4c41dfb064cc1d71078cc1d2807ebc1f6e07bd81d35
  | 28 => 0x107fe4be9f2232e32f8076e01ff807fbc1877231061f800a0fc286007fec286107ff028622f807ee4ba8c0751aa07cf41ea10a18c28220a08c1974077ec1a2a06107fac1ea206bdc1f204f927b063ed7bc1dea18b809f4afc1f70065e4ff418ff06688ff13bcd061e019222f9076bc1a231c28293ba22e0818a62300629c00a0f8283f07fe828600a1841f7e07fc028620a084282207fc41fed076d9acdac994dc42c1676008740504021c4041065f08ac00a0e8283b07fd8283c07fdc283d06a941f7a077d81a381a5701f38060d4283e07ff41ffe066ac1fe207bed3d01fe62af062f8ae5e078c81d6907fa4607f842862068f41ff407fb419760c1f2306d26007f9fa1d0864123a076a4282307fbc99000a0e0283a0a0ec1fa506cd41a2326007cd81ffc07f9030a08898c997fa1c8641064e0ec9fa07a819fa07fb41da7001ff20a0e01ff30a0e41b2e067e88dc1a2107698fc41ff907fe88e0506d841908e47a48e800a0d428360a0dc2838074c86801d7b07da81d760a0e41ff907ef41f3b062b53c89801fff07c8c8d88ed5f5c0f1113cc1a265204f50028340a0d41ff00a0d81ff10a0dcbb55075a81a8417f0a0e01ff707fe01df0068c819ff581a7f07eb81d7406bb01fbc07ce81ef54ee065a41d78063c01fe5067c01f72077a01dbf07f8d8eda8219041f294e33f03f107d909c46b48f95ec1ffd681f21edcb219053fc00a0c4283207fb428342ea485f019c1cf20a0d41ff44c1ae94eb063b41fe2062fd4076f01870301f2a0b61b93ef5d3e81c73062a81af40e72c318c4201657310a046074fbae9d0a41079a01b39279065a8abc62e646f369cec86c1d74eb2b07fac8424100282a0a0ac1fe60a0b01fe70a0b4b8c1def17507a801e6c075ac282e07fb41fee07cc018a2062e01e6d2a9061841dbe14aac9a03fb71a01061a81862071b11a819652e3063a5cea086812e03231c520a84ae000a09c282807f8c282907f90282a2e00778c1a2524197407ee01e69075a0282b07fa81feb07ebc1ee84e107bf0187f079a94d818b506f9018e307cc9f883fb5da01076c49075f0cfc39832594a01063945f81ef306ed41d69060f81fef3372bf2a8061a0c8018bb00fcb940418b64ad07ce41d332a327d5fb2a596ba43a07175d0e8133ad74e82b04ac400a08828233fe07ff16069ac20d2e8007ffc1fbb0a0841fbc0a088ae08dc1dbb16a07f881fe307c941ebf07b801e6607b881daa076a41d2006cb97a41a31076a01a2207fa4187823923a06c901bf0001ffe07ee8282007eec28212b707bc55941eeb07cbd416907f801fe107f888f1880bc41dba067f019e94c187606ad81df60b907e981f2407afce076a7b6a10a4107f9c1eeb06bd419ea067b07fa1d2d0ac1
  | 29 => 0x4b941fa10a1941d67179075a41f3c075981fbb0028a20a28c283e0a290283f0a294ced007a901e6706cb01c3c07e801ee4063b828640a194286607bdc1c3807ea01ee53210649d4ea10a81076ec1ee8079061fc1dba2b9072fc183a4e04e2c6da53a0461760a1c02873061a42e94860106cbc6cbafd8b047c761ff92c1da5e42b0449800a1ec287c0a0dc287d0a0e0cd0907da01b251ef07af418e70a0f4283e0a0fc1ef007fd81ebe2fa064801c312b9061e41db5072dc1db406cb5eb4187a06cac3f2e5a011ededa754904183e3a9071cc286c6ef075a400a1e028790a0d0287a0a0d4287b331181dec07dd81eba0a0e8283b0a0f0196007aed9bcbdc18af063f41da52b60700709490c653180403194d014b506c8d8e5d4a813690618828680c97538058d81fac0ee0619c00a1cc28740a0bc28750a0c0287632c1be3470c1eb5062fc28770a0d8283707da01b2206d881e27063e0bc81eb62c1922061f01f7e061c4bd0287a0648c1e7f073bc1fb32f62ab070a43b8bc47907943c5a9c5e8183b2ec064a43f2dda010028710a1c8282d0a1cc282e0a1d0ca81daa1bc2c507dbc1eb30a1d428330a0d0283507d981b20063d818a82f0079dc1eb407df01bfe076acabc1a41e7d2a92ef07797197612c1667364064e0319442010c97518041be507ed98b0dac00a1b4286e0a0a4286f0a0a82870326075f06e0707abc49c283007d881afc07ac01ffb077ec1f78181bea07a841ca3077e16981badeda4329041ce867f00da845041c6f07cb01d295f11bd06ddb663ad2c11b10028690a1a828250a1ac28260a1b0c881e250699c1eab0a0b0282d07ca81eac062881dfd07fdc1f74da96549041b01df30028670a1a028230a1a428240a1a8c801f495c6c81a41f65074a0286b0a0a81e23069941a3207cf14841ff306bfc1f28065f018f50648c1a8a8d4cc1881df2066850943b07bd7dc1ac1ca9063801b2a081b360a0c41ff607cd49a01a342690a90668c1b722e822a07cf54d049dd2ff7019800a08828680a08c28690680828290a0a94801d8b941ff50028650a19828210a19c28682fe2e62e5186c019c1f630a1a428280a0a419a14ff07fc48a018f3064841925060077c020a1b4187207fd01b670028640a19428200a19828210a19c1a81e20069881f6207a9828270a0a01f6a07c941eba07fc01ea7079d41a0192c530084077e0af0184187d061fc18a40028630a1901fff0a1941d720a19c28260a09c1f7807fc81faf00cb825053ac1f3806a37b2fa503b9600286307ff8ae82825061e01df5061fc192407fe4be48941801a710612f10028600a1841ffc0a1881ffd0a18cbe41dfc068ac6ac1bf5062d13981f3e07a8828640a08c282407c853c01f35063b87fc1fec07a8c1bfc065d5b2f0064801923061e419a3060
  | 30 => 0x106fac19b10a1901c20069c819226763270e1071d81df6063c41ae9064901ffa065f418f20a390192907ed01927064a019fb064ac192a0c97438041bddb4323b083b81e419418018b706b856e828e20b90625290e1001d41c81c428e10b8018e6086813b106afb25f60ac10028e30a39428e60710828a7064b5ac419ab077c000a38828e30a1f828e40a1fc28e537b07038c07f801f24064b828a40a29428a607888db41f692fa07c94d841967064a463200ba362063801c6f07fb41b6d06dbc1d2006cc41e362333b6073066a88d01bde0fc653805ca01ffb00fcb6405ba0ce70f65ca81fe84209044f000a2f428be0a1e428bf0a1e828e037606b07c9c1df307ea01ff406ef428ae36807eec1f650a1fc28a00a2841f6706da0cf0196238beccf41bf03c1fee06fb81bf4078c46cfb61d064106cac1f7507dc4187477d06fa819b7ed84109043f2e4e0162a841a048b0aa3b69952410028b70a1cc28b90a1d028ba0c1e7c0a1e8287b0a2a01fbd0fba938041efd0a2901bf00028b50a2d828710a2dc28720a2e0db818c8081ba407ecc28770a1e0287906bbc28a506ec0cd01bb706be46ac193b2ed062b81ee1060f0286506f9c1bb50028b40a2d428700a2d828710a2dcdb41887081ef60a1dc287807afc1f2906eb81aee079e01b3e0a1901ef73330a0bc1bb606cfc907b801b60079882b01e2806facbb01b61071b81ab30f14f3061f542828a7541b6459b5c89d8644f800a2cc28b40a1bc28b50a1c028b636c06107bf41de906e883181f3b077d0287707cf428a806eb8bac1e770a2a8cc81baf0fba63804193806ee41bb7060ec1be606f9c18330028b10a2c8286d0a2cc28b47c407ce4287507cec1bab06bac1e75ed86549041bb2074eb2eb61ac10788c3b03bc1be60a2881f7f0a28400a2b828af0a1a828b00a1ac28b1367702079cc1fac0a1c0287207ed0cb4193306fa01ef506194bb01fb92e606f941fe507de41fbf078883ac6901f670a1f9bd428a10ee0a2801f7e0028ad0a2b828690a2bc286a0a2c0d99b07bbc28700a1c41eb807bc01b3806d941b3907ae4283b00ba964041e6032b064c4282754b901be606f8c29019be32a06aac1de6dcba549041de4081ea706ce1efc1afa293a818640e84ec063ac3a521fe0028aa0a2ac28660a2b028670a2b4d8d8079bc7f9307ea01eec063d8286c0a1b4286e07ec0282507bb4ca418e1064bc1e3e07bc418770a2062a01c372e2241d7232800d8425043a41de306a881de20871fc4018e9062b818ac075bc1fe1075b000a2a028a90a19028aa0a2ac1de107e981de90a2b0286a0c186c062a55e8186d0a28900973108041e02813a000a2a146ed07ef81efb0c65308041d68061d01d6bc6da75a0419302240028a30a290283f0a2991
  | 31 => 0x400a4d029350a3c029360a3c429370e207d9c1e620a3dc28f80a09099c28fe09ae81fae070fc1fad17e29c2c1c7a078a89ac00a4cc29340a3bc29350a4d83841a828bb07fd09d41f6607ac028f60a3dc287eeda8409041c2f181c7e07e8c182e074cda073f428f806edc1c7807fac9a49d81d3e7fe1bc0a4b81b62da8e42b0400a4c029310a3b029320a3b429333e90be06706207a905b41d48add07de828ef079981ffb0a19c282e07ee028f20a3cc28f407ee8287b22607fa429207770a1a1fc41d3c0a48c5c018b11f70760a4b0292207684f07589798c078f41c7d0fedb6807b6ea12410dd841fa83028b61b80b2078c41de636c189c01c2b00dca66049c55071cc00a4b0292d0a3a0292e0a3a4292f3e50ba78197d07e948227181fb40a3bc28f007ed81e391f336a078ac1d7d107c48fc1f3f0a3d81c786b2070dc5db73ae1a814d972dca81071c01e202610029290a4a828e53e20b700dba62041f7907ec028eb07ec828e607ac81d79301eb32400a49c29280a38c29290a390292a3e00b5799222c9dba6a041fae0a3a41fb00a3b47b41eb007ec41f7707ac41de507ce499cf073bc60029250a49828e10a49c28e20a4a0ef82cdc5c1a795bb0a08c1fad0a4a428e80a3a41faf0a1c41cf60a1c028ec076070f819ed07ec14541c64075d42a418b61afeca8749047d87e42b054141cec3610d10029220a48c28be0a49029253bb0b0654079d87f57901faa0a49828e50a3981fac073cc28e906dc41cc7a428e8075cc1fb707fc8324c86010a2fc1f3434a07ab0cff6bae1a81521101e2d4372f9dac10a3765e42b046a000a3f428fe0a2e428ff0a4802ad4078ac1fa50a38028e107e9c2868230075b828e7071bc59c1eae070a01bfa061cad9790ac11a6260b87fe4b041c61dcfb86a0437194e010028f80a3e428b40a3ecec4298f286101fa00a2ec1fa2073a451f306907a8c18791bf00eda63041d6800eda67041dae1c6801e86077e41e237290718c1c640028f50a3d828b10a3dc28f83ae0a330707df428b80a2e41f7f0739b61fb52c1065079f86bc187507188f9c1c61c9d653a041e20cbfed6a072ff61a81d65e42b041d05e800a3bc28f00a2ac28f10a2b028f23a807d18c98c9c1fed07ddc28b10a2c81f790738028b607bec1f7a32a00da8620428b807b881e79079e029c1e76077bd1b81f380a2b41e240a0941c3206c801c751bc0a38c32e18e0107e981bf8863d42b042824070d0bb8186db87ed4b0400a3a828a60a3b028a70a3b4e8c1e01bb92420a2b428ae06f9419635a4369065bcc8818e3065c01ef6061c41ff506ff01bea0028e90a3a828a50a3ac28a60a3b0e881dc197706cc81fb606ee081c1f2b064d428ab0a2b028ad07bd01f3e06fc01ae707cb01e7d36806480196e
  | 32 => 0x10bc07ca4297b0a0c4b0a2a029ae0a5b0296d0a5b8297107dc82978072d42938061a01fba1f47ee2a50a2ec1a663e807cd4c73207ef419c20a18c194283e2b70a4c9bc8ec000a59429ab0a6b11883802ec28e37f02a40a1dc28e90a5e8a0a5b029380a5c1fac29770c1cb4a9d875a047c81f331000a69c29a80a58c29640a6a91804d42e428632a22e40a0bc283193d872a0428313332e40029a50a58429a743e0bc0a4b428ab0a198eacba1cb429680a5a4296c6ed0a0e9fa9fb767b29a81edcb10904cc29cb2c6c193da72a0400a68029a10a4f029a20a4f429a30b73a27260a5c4287e0a58829630a59cba41d690a0e440a2e800a5fc29a00a4ec29a10a4f029a212d0b60e80a5c369bad2c10a09829a20a58429620a0a029655f20a4f01be57e2060f02829077b81ca96ec3a00759ca87ae1c86410a0d828b700297c0a5f429380a5f8297f43512a0b307f981eb20a19c1c7c06d0a090293f0a58028260a39c29710a2b41c28068e41a64068e0ee8cf01ea907c9d5613dc395ec41cb30a4e9ec01a790a1941c794c296600db87104a38296d0732b526207fa01f67865eb4b07a1fed2c1daec86a0773fa1a81c87eb4b041f83721da0165c842a07723ed2c10029720a5cc292e0a4bc29750a58836dd4a014ec0a1bc1eb20a4cc2934875eb4b04ae48dcdc81eb2071ecdd3fadd524100296e0a5bc292a0a4ac2971b7521090429600719429710a4c01e7feb8740904dc0dbbfadd0241071d800a5a8296b0a498296c0a5b428680a4b0292e27d377079e3fa1d0241062e8293b0a4e4293c0029680a5a429240a5a8296b0f607f07cb01f2b0a49c286607ea81ea90a5b0292a0a4ac292c079dc28b30a3a028a067a064b0196906efc197d07a9420a4c89ec1fff06f8828750c9b89c41c650ab3750029670a5a029230a5a429240a5a81ee60a08028650a5ac29290a4a8292b07cbc1bec26a07feca84da428ef071c8db46f9abdbbc9d0369d4e010029650a59829210a59c29683fe0f307c36207de01faf0a4901e7b0a0c163a107b8829280a4a428b00a4e82876068b4e8c1e7234293718c074809e0292f1c1e6da65cb4b041c61fdcb4090418bf062f81ee4a6cb52a04369886010029600a58428fc0a3f4296307ec0283e0a488293307fd0293000293f0a3ec29620a39c28200c1bbf06f802878eda854904d06194187f0028f90a5801d029230dca63804d8869828ffeba6549041c6600293a0a3d8293c0a4f41c428280a48828380a3f028fe079a429240a4801ff13a406f882931074b0292d0029390a4e8293b0e707007db0292807f8428fd07f8c1e6807db41e7f07db87f82076a850029380a4e428f40a4e828f50a4ec3985f81cfa1ff07f8028fc07f88e881fe30a4882826073cc282827b07fe49d5a9b73aa1a812727c9cd97290a810029350a4dc29380e30828f976976a2342e5071edd
  | 33 => 0x10029bb0a8852e019420a78c182307ef90f4ce400a7f829ba0a6ec2a214b71ac1350a3a481028fc0a78029e1fdb421907b6d086410a6a8182f101fa40768c1e240029fc0a6dc29fd0a6e06a41fbf0a28828e60829be0a1c05bc28b40788dc98293307af41fec060b81ebe07afdd9c1ee10029fa0a7ec29b60a7f029b70a7f52cc6a04c41fbe0a28428e50a3e01c7a0a5cc1f3b071ec29bc0a6f4286f0a7845b819be0a2b81da10a4946cd7e028bb0fedb88041fa4edb4209042ec7f08063d41c7f4851d0ec1ebb2890029f70a7e029b30a7e429b40a7e92c06944b98f829e107dd41b7f7419f80a3d41c770a5c01f38071e029b90a6e829bb0a1b01f26077a029be00dba810429a40a79029211af077f8282a078a06b01fa1062ccca41b7fcb8fe4b043902e10cc7b41def063c9fe40214c841550dc19352419b85f2077fc1c7b07185ce108681254e10868117a321141eb5075d185d08281318420a04a96a831a0400a7b829ef0a6a84941eff0a59c29b107bf4297c07fce5a9086811870029ec0a7b429a80a7b829a90a7bd2945e848c3f828a5276074f028ea071b02965071b429ae0a6bc286107becb88297a06aa028f707ddc18730bb0bc0af07bf41ded0638087ae071cc1c3907cc14ca102c1070985cd8ab1b6e968162ba53b42b041fee16a617320a045b43258420196a521a0400a79429e60a6843f178c03258d0107c9429a707bcc29ab631740b04324c4201063901fe693a721a041f09b800a78029e10a5f029e20f707c8029bb07c8429a3eda4219058dc842810a5b258e90ac10c963080400a6ec29bc0a5dc29bd0a5e029be4741690f20ed0a0941ef10a29828f20d96538041cba7c28610a2e01ffc0a5f0297d0a5f81ee90a49429a10a6bc1c660a6adbb029a81829a406d881da31028f4061d939c2873009752404abc283406a8428ea069d429ab07b98fdc1f642ec0a1c01ee70a3981d3b729ca412e1072d418263e50029b70a5cc29b90a5d11c03b83a54b428e80a5e8297b07b9829220a5f8fd4cf4ba828f2077a4286c08f901cb406bd4af428f30029b60a5c91bc3b43a0680182407094297907b950f41ebc36307d81607d84afc00a6d429b60a5c429b70a5c829b846e1630a69963028b30a0f429770a5e0283f0738050a1807fc1f3d077a028690a0bc1f3f0a1b81dff0a0b81f60061d81e203cbd890da8638041e21863b42b064f6a0a811fd33f0029b10a6c8296d0a6cc296e0a6d11a83a038c29390a2dc28720a5c8287f076a920a6881c31070c829730a5d029780a1981cbc075e89fc7ec2901f3b07cf0bd3b6a1064107300874130418ac0828682a50a380fb443b56f700296a0a3a01dbe3c186f0a5c7fad04241072e000a6b029680a6b829af0e3070b81c310a2a8296e0a5bc29700a5cc1bf307ba4ae418abedcb4190400a6a829ab0a59829ac0a59c29ad4631380e1
  | 34 => 0x10a48028a20a7b56d5bbc296a06bec1e671f507fa8284e882c04888b419330a30b1064f01a68064f46e41cb20729879fae9d5241101d6947c4be07a870f69ca810a2a72b41b0450b0002a3b0a7dc2a3d1720a7f829ff06f9929818e0641a7d70db81cbd0a89400a8e82a3b0a7d82a3c0a7dc2a3d4f307f89f801e6d06f89f84297a07de939440a3d8293807bec29fc0a7f429fe07f901f3907594a901ef732c7c1ea40a3b81fe507a9428f337b07e88227c2ff601f28002a390a8e829f50a7d93c879d1dd2e450a3841f7a0a38c1ea60a3902b41ef8637410a041f400a8dc2a380a7cc2a390a7d02a3a4f01e507bd41ce14829350a2fc1ef80a7e429fa0a7ec28ac0a384ea5ef41e6a06efc29a17e107eec28f30a3ac1efc07ab428e207588a841ea1659872a0428ef07fd5e909371061e81eb80c9e01e7322e4b6062ac1d2a063ddfe02a83dd3841ea1c3da82a041ea2002a340a8d429f00a8d829f10a8dc78920a2b8293707fe829320a7d829f70a2a41ef10a18028e807aa81f740098754041afc0f40a1b42614860195ca72a06a16d0ac1475072df67ae1681072cc00a8b82a2f0a7a82a300a7ac2a311bc16032915ed028b60a7c429f20a28c28b8081ef307a9028b947977c30da41eeb07db860ef4730029e90a8bd3988952b41d21c3d872a05fb92dc3b400a8ac2a2c0a79c2a2d0a7a02a2e4e41b91620a290a0710a4a428b32e507bb01f6c0a7b429ee0a7bc28a00a2d48072d4607ba429b907bc028b67b107ca01bb37b57790a2fcdf41fea074d872753660a39028a6068bc1ffc07bbc507998186f1e2d95eb4b041e6646f081e68201bc9b01b4888283f073f818fe7ec0029e50a8ad3886dd9a01f690a0f829ec1b4073f48851d0d941af295ca42a0400a89c2a280a78c29e41b507fac28ae06d0a4fcb845ec1eea0a4c81eed27e07bb86f81eef002a260a7882a284bf1b413d0a6b8292c0a39c29e70a7a029e90a7a8287b0a5c429b407bac2931078b86fc1fe507dd01fb12bc76e22a10ccc1e20071cc00a8942a260a7842a270a7882a2813c0a7d429230a8a429e70a7a029e907cd029ec0a2e41eea07fb41c6c0a6b4cc81f7376d002a240a7802a260a7842a271b213b0a1f829220a79829e70a7a028790a5bc29ac0a4a829b207ba4292f078b01db207f8c1f72078fcae9db01dfe0dc963804cc01c70002a220a88c29be0a89029bf0a8952ec6c04e44301a0292007288286407d8c2a260728c29e40a794287707cc429e90a1f01a230a19429b00a38c1e2a0a4b46ec6e01ca40729c1fad072981c690f10e597a853a046a418fe072a01f3a0a098cc020625ff065881923002a200a88429bc0a8892e4182407efc1f610a7910f81d8cdc18ff0649019220649429fc
  | 35 => 0x10a8b82a7452a1ff1a80b73830a5bc1cf107fb82a75073c82a340a8d428e607e802a200a9884c81a720a7fc1ee40a4c81b01e7906fc0297c0a8848a81eac077841ea307edc1ffc076a86e85804d01929079c819b207fca5aa14a8113007bac18740a0bd2b8e9d2b4e8c19eb0a8e84bc1cf2132073d02a65073dc00a9bc2a700a8ac2a710a8b02a725281fd1a61c2d4c0a5b41cef0a7a01cf00a8c42a320a3901f7e0a6e9fcc1af54ad267073e418730a9805bc1a7f0a7f41a200ac07cfc297a07ab018220c2076fc2928072f02923072a829f706289cac1cf27bb065c81cf607f07c07e0a907dbc1f320a10a0002a6e0a9bc2a2a0a9c02a2b1fc1a51a00b42c2a310a38c29b9073e02a3f0a7f01f3032407aac1dbe0a5e41daf0a69818a107cc5ee81f341ec07cc818e40a0fc1e680a7d9df400a9b82a290a9bc2a2a0a9c14987ec69020a8c028e20a7ec2978226079fc1ff8079981e676c1e7570eb9e3400a9b02a6d0a8a02a6e0a8a42a6f5251fa1a317e0a494296a073b02a70073b42a2e0a8bc28e107decd8829200a7e8283406ca029f40a4b41e770a5dc1cb907fdc1cef079ac18f31f4065bc1cf307df43f69da010780a10af00fdca10429e76a92f3064e9aac1fc1f400a9a42a6a0a8942a6b0a8982a6c5221f71a00af0c2967073a428ab073a82a2b0a8b02a2d0a2f829b40a7c4296f0a4a828ac0a7dc2974222079c41e7b3ab07fd0df0bfdec44b09b42a33065b01e633b2073ac246b3a3073b41cee069073c01fa23c1e7207cb400a9a02a240a9ac5fc28270a5982a2a0a8ac198dd429f6072d400a99c2a680a88c2a690a8902a6a5201f507fbdfb41bef7ee0ad1029650a8a42a2a0a8ac28bc07fc41f664b2075c8ac42a38069dc28fb32c07fc92b150a480ea1607ca430a0e0207cac297f06107ca8ee41f2d07c941c000a8893fc18aa073c01db6741f243b8002a210a99c2a224fe1f317c582a280a2e830a7cc1fad3b707ccd7063073a41cec002a640a9942a200a9982a210a99d3f47c85eda0aa0a09c29620a3b02a260a89c2a280a2e428ee07dcc29f30a8ace1829f20a3bc2a32076d0296f1fd07ea82878079d81fef07dd41f79064e033773290a8b81c31078b5fa8494e9428f84af075bd20a3f41b2d2ae4c1fac541f3296da85a041e7b0613b5073a900739c28f154df92a1ec52c0de81f39002a620a98c29fe0a7fc2a654fb7e623a0c29600a89048ce8c28f6060910c6da85a0504800a98029fc1770a7a01e3f064c02a230a89c1e29002a3f0a98029fb0a9842a624f8176171072a81f7f0a8c13a8282018293d072fc28a107e801ce00a8842a2207db82a26078a02965
  | 36 => 0x4286407299d882976071b12a42a360a88c28700a5a494d2a81b6407ac01c760a5841da57f0076cc28330a6fc1abd2ac39da81d632af2b72b0769071e41969002aa70aaa02a630aaa42a640aaa95808d46f86e5750610228292f0aaac2a6a0a9ac28b20a4c41fb60a8d829f20a18c1ca5071c9d842975071ad2a029601200a8d42a220c286f0a5a124a90a0c81eaf071d46a0182b07691fbc1db22ab0a3c42a6607ef429be0a2e8f845901ca716c420070881c230aa8cd76907588ab8ad8abdda01c78065a000aa982aa70a9882a630aaa54fc8d06f46e161430a4b82a690a4c02862071c5d801c6a4a70a8d029671c2aa106d88293f07abae1950a410a0c029bc1a60a6fc28b8735072949cc00aa902a600aa982a610aa9d4f48c86ec6d940a9b820a99c2a680a7c01ca273e063902a3206db01eb607ec429af0a5bc29b54e242a4af071982a7f071a49b13002aa64c2078e0e2c00aa882a3e0aa902aa553b2301b9481afc071c440a9942a6607ec42a6c0a8c2e9d082414eb0a8c52fc296c0a6c802c3102a7b002aa23cacc1c763800a9f82a7f0a8e82aa00aa848b06d46c0e0a5f02aa20a9802a610a98829ea071f1ce018ed071a81b660a9a01fab071812a5c9c18226702400a9f42a7e0a8e42a7f0a8e82aa053622b1b434a077cc182114297b07ef82aa10a8fc2a600a98428f207eb029e80a09cedc1d7547e071a418bf0a194ccc282806ae91fc18777e5076a0ea9612f13806ac8316213a0a2c17e12861d3acac173b272002a7b0a8dc2a7e5341b21ad2c2a3e07199cd42a29071a01b370a9e42826da7eb2b04a809c01c6a071ac00a9e42a350a9ec2a360a9f14c889c6c06ac90a98c1def7fd0a8f02a3d0a2901fa80a79429e4071ddccc18b94a43ff4e30a08c2a27075d81b6107aac29b70a6b828244a607e9829a40a9f81c3b0a8e085f406ab9ad9cd9d0ee06c10a2ac1c70074cc2a600a8f81ca80a9d94a369fa0ac1002a760a8c82a780a8cc2a7952f2241ad1a8182a390a8e81fa50a0c81c7407185cc02a240a7f8293f7a50a8d029a10a38029610a69d2d01b3f3f047c071d91dc1bf5071dc1aab0a9c42a600a9a12841b740a6ac2a3c95ca74a042f8aa02a736fb002a740a8c02a760a9dc8886ac69840a8dc2a380a1fc1fa30a6fc1c722790729dcb82a220a7bc1fba078f82a3e0c1b3c069f02a240a6e8aa19c48f02a7907e84029d0c014a0070d41beb075c01bf206aa01fa40a4f02a65071dc2a3106dc42a39002a720a8b82a740a8bc2a7552b2201a91a409ca02a350a8d9cb01ea40a880297d0a4f429a34b04bb422070c85e800a9c42a720a8b42a73
  | 37 => 0x400aaa42aaa0a9942aab0a9982aac5622371e01bb656206103081fea0a9b02a6d0a195d8c1da1071b52a82a372944ab06d941eb1060b45b81db40a0d01abe3e34ac1660a2f18912b4e76827f002aa80aaa42a640aaa82a650aaad5848d86fc6e981c50c20aab02a6b0a9b028b307edc29f3
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 38 500 38 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 38 500 38 CC8.checked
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
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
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
        exists_eq_left, exists_eq_or_imp, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v2219, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
