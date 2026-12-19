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
   [(2219, true)],
   [(1146, true)]]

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
  | 0 => 0x46f45f46f85f82cc2c24f29ca810cba8380432ea1e0100a8731041846f05f82cc4ec3a40261cd01129098742805b1b212d09832180594e9cac183a642a06e9bdd2c10cba6580401b01b11b2172dba72190402e9c8c1cba72190403fb700100b721307ee9c86410a98768043b6ea201a9cba8a0403fb7101fedb21904a0edca980729f6cac107e07a0068868c58858c69059069402ea1d811321a506a1281a7167060dcb8729044f82b1e0ab00cba80041803b72a20157f729ca41071074078dcfba8a07ee9c8241fba7329061529cec195ca73a041c02982940177178137138179139fedba7907fb6e8a41fedba1907fb6e8e416c3e43e85e44e42e8c86010fb00dcba7044ebf728ca410c4803725960144016e16f12e12f1701301330b52c03fb71c10fe171583d05cc4cd7654ca3b043d0480a6de0e90f70f63403b729810600fd0f70ef12016e1290a7098541807fb29ca41060064fdc8729065321ce810fe873ba2b0418c32e1d201005905944904945984984a42aca0ad303a85a0d0eb16a875a74b043b1200a872307fb6a1e410098754041bd3dc9fa8b05c85ba74a041d0032e150107100cb650041b8e06d682d41d42a1c74013b13c0fb0fc0fd1200a2feda7290428c3261da010ea13d0076541042fdd969d2c10a200dca73072f69da81c9da76a04029d5141fedcba9066329d68165ca74a042841982bc3b7196010985438065729d281dcfa76a071b69d28185ca74a042550c6010095434042550c2010edc858041e32369da812372fea2c1dcfa86a06a194ca410cb8658061ae9d28106c1280fb4491a18ae86c1003f83fc2fc4801c080671241210720e60f90ba865804e93c642a064f218a81fa8642907ea188641065436210a0400f70f80f90b90a80fd0bd0ed0fe09874380594dc86c1431720b04254c4201003c83cc2c82cc2d1035b0a30794400c840810932108043a42be4ee9ca8153ba72a04032e4c810b53108043b724e01076c9da86a07dd94c641865a74b0426194e010039839c29829c2a02e9c86010da876804c0b9872804c07406a0a9068cb9da8b042ac1bc2842b65ae9ce81682b8258c8601318ee9ca8115d97dd2c1553461929cac1372f6a1a81002ec2f01ec1f02f41f419828032e9d2010ba7428040261d9017c2f81f80372e5c1580372e941098643805207e0db965806572d8e81fdca8790432d90e010cb6538041f4254c860164ba72a0594e1cac109642180432a19601f74210906a1bdd2c1002a02a41a01a41a81b41ac2b0f00643250590ee8ac1f7643290772fddac10a03c032d95010edc9580432d50e0195cb64a0552e9ca81095421804007d07e75e0073212042e61da013000001bc13bdd950e41fdcb98904e094321807727ddac10710edc94804029cc94100cb9420652e9ce81001c41c91481cd355640261d96010760cb65180432d94a0155d950ca415595cc86815810c84201fa8732905d9484241549873a04325486010cb9548043255060195ba72a05951c86c1780062063000005f0400001fc1062000009f04150c860100cb9660596e9d28106006200a874304032d948100fa875059661d28100c96560432e596010c95438065ae9d28195ba74a04032591010c964280432590e010cb9538040190c841963ba2b043258c6012fea1c8641539872a050e61ca8105321080432e50e01fa7210905d908424194ba72a043250860100000003c1000001f04000023c1098721804261d92010987638042ea1da01fa872090590dc86c1631720b04150c4201
  | 1 => 0x44a02844af6ebddac100ae4ae89e49e8aec9ec1808886848fc9a8af4688000013c123f2be27e00edba70403b6e9410eda748048f85cc03b72c4106a0b11bf0eba748043aea12010eba86805b71e00cba90045c47a48f08bc7984b419c7a81f09941fbf69cca4112efda72190442a72641bf0b90740fb0672620f40e00e30fe0681a106a653710b043a03a41b83abee9886410e51310701a700aacab09acab49b41802947907d08f04b829c18c2e8ab898c1e81cc51a62ca0670720ab00ba70306172dca81fecb7090402a72a82672a926912c702843bc7807c08e09b42e04a828c7842d83c8aa8035d09410072103042943788e45e01f8293729c42410e900a8ca9098c9909988b45ac8d08ad412b0b8243cc4e9259500a88a8c98898ca90991707c1bb1251eb23307e682c4a948e81aa1729ca81c85d72b05c0edc848041fc20c9882d089c027e27f23e2600671b71e722f07d0ad232171009f49f88f48f89801e213298e8112434592632996810eb13238d009e89ec8e88ec9f08f049078c5888ac9f858c884a8036e9d2010dba84807276ea2810dba8580436ea1a0100dcba3044c8a2201f31ad244d46a83dcb1ae208a47f08a03cc2a48a87fae9c8424194ca63a047fc3ea5329ce81654a73b0449cc0e0546321a041be98edcac1009b49b88b48b89bc8bc8c01e8032ea0810660b41a5000003f044846d07f08c42619460109865280468c1e03b01985d07f84f03a02e81a210e9cac10641f5098431804261c82010ab131dcafb7b07b2bf5ec100eda7507fb69c241feda71907edd0c641fd7432907fb5c824106e5c1c44e6172dd281fdcb729041d450c8d45b419fdd94ca410a806d0700ab076077078008e88ec7e88f07f101eb23e1232601f20f80985218043e802382391f823a1fa0854218046e81508420116f06200fdca5041885f82b47987ee6169d2c112b5c5b83cd10ff648dda00fda7507f5c8424100a8423072935cac185ca43a042614c6011660681ab17285cb64a045e590edcac1008ac8b08b47b50869c2c12301f085ca42a041d111a0008a08a47a07a48a87a832ea0a0106f0843218044fc5bc7b002a1c841500261d10106f1fc0f7c85d74b061529cac12c7ec5d3edc8424100954360657210e8195cba4a072135cac1a43b72b042610860195ca43a045c772bdd2c1007e07e46e06e47e86e80150c801853a72b044bc02a1d9010dcba88044ec1e44f46946e83214c60112d00986540402a1c4c100fba75043ec4a1d098530804261c4201fb743290772bddac1dc8f76b05b265721928195cb74a044b772dc4241536421a04a0f8536210a064f298a81a62b71b0401a400954240459450952108043ca14a9c6c193c852a0401be1bf1e01a01e21e41a41ba2432990a011343001bc
  | 2 => 0x13733213740b937633687a742a04cb4ce1e0ba9658041a02d908601329da9642904c94cf4dd8dd0036b36c32b32c36d32d3302b22332f12fc2f237133123500da87504ccc8d8aa42b12ec9fa8b07fb2e8a412f800d9cda0c9cca0da4ca42bc8bcbb4be0bb8db4cb4780807c2f033032a2f13322ef0ae2e406a0edb94804408cacab4be0194becbcc52f61f822800d94d98c98d9f6e9cca410aa36a2e922336700c8cc903d0bc8ba86cc18c03623633223233242f32e90771f20780a83272a92f12f40614cbdc029cc8410b31f20ad1f400d80d84c80c84d88c886e502a92e62f13642292e736632622a1f034bd07f8ba403b72d4107412b1e30772200700a5230232790324231222208d03b6e1601339361fda872907f6e1ca411f82392ec1f90a8cbeda8a043b6a1a010ac0ecb65805b2720692b62732ab0ff00ce0ce4be0be4ce8be8bf49fcaf8ba4afccf8bf8a8cb841b4c84490c8c42b56c32d94201066657210a04c902a4c8828901fc00cd4cd8bd4bd8bdccb8029d09012e52bb1fe0faf76542904a903f87fc01d084c10a500cc4cc8bc4bc8cccbcc6a8adcb88ae0cdcbdc7ec784ae8b9419839c7c0be88f05f03f4bf0188cd01a50452fdcba1904d2bd2f532727061a32227100dcb6705a2fd2716cbec3c491ec0eda85804623e23f23c2600ecb938043b6e4e013c9909f42e994e014bf699524100ca4ca8ba4cacbacbd4025950c12702642712b932e00c96540452a0273a86d74b048a88919521cac126b2a826827c00c90c94b90b94c98b98bf49d85f47b0aa8ad4ca0aacca8ba87baa1c842411b32ac2b7602e4bb05b83bcbb87f14fdcba2907f72e9e41fdcba6904b94bb8bb4a0ecb95804e289a76e7ddac128be47809849e83b48e49d42e990e011bd272fdb6429069935cac126bcbeda6a0402f92fa2b92ba2fb2bb2be2600ba743804aec780aa4bf07849fcbf87883b6d96012621b5306db6fe9da810e21b700fda77047a02dea175d2c11b72231b61f123e0cb8538043b6e56010fd95ba73a0498c02f02f12b02b12f22b20fd00cba84043a48d832ea12010cba858044d521662361b527e2f12b300fdcb50489403f6e94144036e9cc1389f8acc39c4d43e42e06a428cb8c8f06f401d0c8412ec0cb8438042de1ce9cac113113300a832106e8f5cac195cba3a0498c69aa17dd2c123a0e90b3b84d72b06e935cac1c9edb8a043b25960126a96cba4a048e88cc8a879402bd2be27d2bf27f2240cba86807f6e9ca4122426c1f41f5
  | 3 => 0x45a82f43ec198fc9194ca8fa119ccacbc41f1190df44c0ffcbfc02e9d90130c8508cccc5e0c8c384cc42d4a3371b20fdc8580530e30e607f0e82e04694670b96438042d45810b256e1ce813e036bd76542904da04c83b194e01ecfd76a07b3f69a811fba65d74b0404374383f73f83f90ca7438050e4ac4f9cef4c803c0c8cc881903f8e9cca8180d88cb8cbcd80d90194d8c199a010d50d8fd4fd90dcfdcfe8c3e64392fe3bc43b3fb2ff1a20fd3cbccff8c84bd862ec2f80f800dcb87044654732b04fa0ed82e5946014200bc1340051a3010c10c4fc02dcfa4f842e4c765430904010c4001010b50bf721cca41432070da87329042b8042a42b3ea3eb42c3ec3ef3712a50a63b03bb4302f45038c2b803b2e9410e3fecb989075d950e413bb3af2bf3b1ecbf76b04ee0eec5e0bccec943b42fa095410804613fb2e1e414e52e1ce813ba01088f8923222bd654873b0404204213e13e23213694243a70986418041bd905c82c13a1cae82c100ff0ff4ef0ef4ef8e84ea42d8f84d8c1e053ad3a32e65cec0ec8e98fdda2e82e90e43a81bb2fe9ec13e532dce8100b73250403f83f93b83b93fa3ba37d0b23bd33f07448e94d84ea4ff0b84dfcff8b8933630e03693bf50ad8b9bfb2e824107bfecba19043f7196012b61682e82e22eb2b82ec0fdc938043f7256012ee2e72ef2ed2eb2ec2f6365ecbfa8b0432e1da01872ba1b04d90bc0bc6e369da81098642804ce82c473e9721ba0b04fa7b7e9d681edbfa7b04db83b550e0154db72a0403a92f92ee2f12ea00f9cfa0e9cea0fa4ea4db0cb818c284dd0de0facac0db8fb4eb4ac4cc803fb70c1dca721904a8ceb8ac41c0a980369ccc1136da7210904adbfb5cca410663bb2f32a52b9583b2e16012bc2b52bb07000b96540570b493b642a04406cdc87219041843b21da0100ef0ef4df4ed4bb64ee1ca8132436c362dcb870904532e25374a0ec865804bdc8642907721886413232e000ed8edcdd801950dc12fe3212ef642870b042c02550820100ec8eccdcced0eacb8cc98becd8cce4b2b6cb8d76b076a190a4193b862a04bef6a1886412b700eb4eb8db4db8ebcdbe5b29d28137833233d3333b2276009654504de42b4baae729da815c2e594e013a0d765329043b254e01c9ed76a0403a53a63653663a736736a2ec0ae6c9b4cd83b8cb0eacdacbc0036a1c4136d0c9651804394ce3b27f62c100ec98505932edca7329043c803f61d41ecfda8a04d98cd7b2ff6ac1ecfda9a07f5d9524109873180403b2e501061da73109072e75dac1b6ca74a0402e5958118dc36a1c864136d32a36b3281360ba9538042e550e01a95d74b040370371330372332
  | 4 => 0x15290ada86c72b051c0261d8a01d76210904261886010148d49138d3914953950f0021951415544605254764e74693ea26b4a95284e8643872b0518372e612414f946b17f1b74e930c984f803729dc12611b20eb965804384293ae7f62c1964a72b045c43fad96011af2b8b6c874a05946a131cac1b6ec84a042ea10e01dc843290404f54b64f74b7281b08e802ea19014e147b4fa2c1b10fc7e11a4adca64290772d90a410feb958043ad90e0106a013bd3c12bd3c52c50e13d52d50a52e3721952410096532045949b9c876a06e7b21a81ec8fd7b0404e94ea4a94aa4eb4ab4e230ad11e91c13bd2bcecc0372e5410987418052c0fc801d084410a44bd0eb95380431bb13ddca654904181d13b2a62a10138d39128d3952950dd0852e91d08b13a52a4f9c5c44f0fb8406813db9eca8a04edb2575d2c127e2a301381385288594bb03f69d2013a74a516f13c13e3ea2a1161012f92fd1f91fd3812815261ca8146e4644e34a307b0a24a61a81670b965080404bb4bc47b47c4bd47d1b43b316a3b53b447e1ed4a046c4623a50fc4261a300dcb85041ecf0734bd2750c3e08b7729c82413ea1641301ad0fb0fe012e12e51e11e52e91e86c459cec4980036e9dc142046843e5c3e10a40372ddc13a906720a904f05806a8fa0f9c34391b21a43bada8f76b0404b44b54b64764ba47afda870904bf90861c2c14290ba8428076a3dd2c1012bd2c11bd1c12c51c51d0fdc6e0d1a84723f84604364b53794200eb65380771d0ca411253e706e00dcb6504f946a06890be9971d2c11c9b5f3bc3bd17f122b9ca86a0499f2a3f5ec1b9eca6a07aff29a810feb938040465c65d74b041a81b41b004a34a44634644a54653bf17c13237c00dba8204fad0cd298dad0a4026195810e23f333136f1ee3740fa3b43f500ba754043b6d4e011293a30ba5438040372d5c1171ca8d76b04eb8eb771c842412d94f1cac13fd189e43b150e010eca858071535cac154ca72a049948cc000ec65407b3f696816a9535cac1261011c51c90cc9f4ee91d50dd1b4af0290516c011c11c50c10c50c8e8d0d4ee04e0ee4fd90851d0fdcce83b2d4e013b43ae432f6a16813a716226d2793a83a03f12bb37f3e5d742109051a72f69968126a0ba6428043b214e01da6f74b043b0046846942846a42a191b90b83e8c9cdcc4dccbcfaf71950a4118dd4dd36a1c8241dc8720907f69c82410a80e70118d1942991a429cc883c06d839804624634224644243ab3f346842836e0f436d20df04e04c4decf944a4712624a2242c04614624214224634234263a81e93a9
  | 5 => 0x46a88d504fa5625773691d827757c06c4f13d3c86b3b6bddac14f252e155995cd4e95a0d855a6532d8e8156a0fdc9480656e1ca811559c05ac5ad56c56d56e5a44f35a64e53b84f553d5335724f75a94e60098652054fd1e8037298c157552a06552c0d68d2ed684fdd2f15f12f95e13815db27699681016a16a454f15ac1bb4f45a4643a72b054a969657299281c9da64a0549005a45a55664e83b04fc56a4f93ef4fb0168d69158d5915952f0ebd3b14d169d5a52f54ad398fb8da55995f13fd3e93bd3e139c05a25a35625630ee27d4eb5335a652a4ee5654fe0168568958558968d58cdbd59845325a72272672655a4370fed7219055e72fb5da814f04f33654a30eb00cf1194d842e9c8201015f15f54f14f55f94f83b2ea201560348d44ec6d939118d4854b148968558539948d4bc5d402a1ccc100edcb6047d95894bd48d4c85e54a0cc51f48d03b2e52015300fd4e24b72220e422407b0b95418042e5486010b55340c6d0d947e0ccc7d65729ca81100534c95d72b04af03b2552010ba9548047daa575cac1015bd5c14bd4c15c54c54c94d09e02d53d54815cd3d95d54d48dd4f54e09c52b8623333d1f53311f9cb6d74b0479821314ea06e0ba5c056d56e52e56f4b65730098642048c099d9261ca8146f1ff4bf0b8564015a95ad4a94ad5b14b14b49f09cd4e10c93c13ed3c55c14c10d12d52a72e7722c10a20be3d4c84a8284dd8721090509cfa772a1ca411220e5ae1d281481a4ca02947a0ff87946ecaa0056556652652768c814a12b93ad5a53b07dd2901f801d080c10964208054d84082e87b46d164af0158958c4942e58c60156556656a56956b0158158548158948b7258ca412a85655255281f22a1da963290478c053d53e4fd4fe53f4ff56017b5354a44ee5612a64e40ba94380529c1d72f61da8174384c1f2e75d2c1765d74b0478c90fc5356500ba864805118c9ea535cac1c94d72b046ec8014d54d93d54dd3dc427e53b4fb4fe1e8277a96d74b046e405335344f34f51b520fed4dd3e46c93f09d45c96d74b0460b96428054b405305314f04f15324f25284774782394793f85344b75364f647b0e42f24f91b2386bd0d09c83b250e012034fc1b94a4d764329051c91e8052d52e4ed4ef0ca8768052c93c93d4f06b2e994ca72a046802e50860100b9644040528
  | 6 => 0x143e4a152956a415b01a13f005f75f85b75b85f95b95bc53e37f0c6dcac55816a17ed3815f97f538529cab48c92d539538d3913892e0afd5a16f95d94b568c8888853a52813ace9d3b55a56856ac21e14ea4ef4f156b4ba4ee4f24f34fa2264f74f822922a5632ba2305f35f222b57a22c22d22e22f017d97dd6d96dd7e16e0d8969d5f57f13812b12d53892b8af87808857b089c89489805f55f65b55b65f75b77d653c37d286d54f92f56997e57e92f97ed6ec8944fd2d002e1c8c1b8721090554b15bc4bafedb729056c12cd6f52a54c92d54cd2d88c8ad432d50601275db872090552e9ce812b32b65284ef4f0db86329054e82618c6015f55f65f7017b17b56b16b57b96b94a97bd6347c4a994cd2d17c96c8622a101cc89ce5b55b752c5b952d52e0c5f01a8fc84e082700ecb8480405ea5eb5aa5ab5ec5ac0b34ee32f412c97c16c07a9148c5b35ad4c9b96d43a96dd6ed9017a57a96a56a97ad6ad4994954c149c7b8a8c25705af5280702240b24ed3d4b96c87a515b45ac26d5295b60e952a5ba52b6005e85e95a85a95aa5213f45245264e81ed2a25315795ec56f3a078fde62e9d2815264e806e57f5b23af07c1fa52785ba72a0419178949d2a8bd0898fb14a041e184ba72a054dcbf94ccbd47cd6815f96a16f4df96ff276a12815e15e20178d79168d6916954a8fb93d96e95d15a96d52c96c56815995f5597276a168156256e57694cb53a055ac05e05e15a05a15e25a25b95764f15a5527289e94a52a15c57912a57995d051fb00cb987051f53e1280261942014f84b12a93a44a12ec00cb852047f52e09845ec4a4cc16d0fa13bd0a96bcac13c56ace4f35a95405bc5bd57d5be4e032100ba862056d07ac032e18810ecb86804032e19815691e35292a252c2a31e9016dd6e15dd5e16e55e4ba5c4ff1772711e61b423bfecba69049bd4f14f56f15f1d1f1586bc8cd5fc0369c8c133000d8723055915fc406f4f407d4b84f51b44f65770b40cae13e51d0aec5f7f6990a412a95285271205ac015c95cd6d15d12d95dd48948d49549949d6ad4903fd4813a54c405b15b25715725734ea3bd4ef5764f817126b1e01ae
  | 7 => 0x59a19a41f48c57c58e77298c6414a600a86510474b563057963a01a95a99995999a9d99cdec03729d416356a856d6aa653742b040194c8c12fb5605612363fd5636a55f64712285a643f22707722ba63c72b052b252e98e8147362a4ba6341ae57395ba64a051f9888067e67f63e63f6a06606776345af70299b62f6256a46644fe3cec14f599d6a49ef2e369ec13235e879d43f0622ed060cb8d74b0483785f04e1975d2c14662f300a6545072e761ac106136d93b842a04aea10a9c6c112a65ba84a04cf8067567663563667757966e62b5a65be62667953e5fc67b6295af00d754504f854cd0e9837e33c3661270cda0b98ad81856e0019084c15bf43e57c1b756d019c99cd8c98cd8a17e188d7e58996c44ab2e75d6c11bd1a9320019c19c58c18c59c98c818c842016685a03a14ef5b85f56206735385f66755ba381a93c14b50b00261c901639872a054b826084201106a435a65702e5447c47d46ad1dc3ae58e0147d2f54a633f512018a99b18b16f968cd805dc066966a62966b62b796c99bd8bd2d98c968cb85688788ee43b2a1a01ebafd7b0772a086411e193ba82a0406646656246256666264e663d5fa5750a7210804d2fd27e06b5ac52b5f466752c5ea6696294e60e92a30ab0a55f752156e00cba7304032e9d41dcba7190402ea14810a5333520dcb7219051a55dd4c51c15e10f51e52acadd94edcac1428cbad76b04c9216e9928193ba62a0590a9c6c1dca6219049e8d0eb3f53fa018dd8e17dd7e18e57e52e559d8c17b55a020c842012f0271795fd3f979d8e93fd8f17f12e515ea4f44f517047d36a37b4f762d46156f52956436446857043556e3aa471b765329052890808c1294e3bf4ae56b47b3b2862a71b054ebb23ddac11ea42710a470fed7419051b803b6dd411006306315f05f16325f2fedb719053dd7816d98d57d72b6dda8100dcb73057854e0ecc3b2996014ffecafb7b04fbd0fc02919d1e119b29b5d2c1018a18a57a17a58a97a84d4010c8401fecba7904036e9d4156e5b65ac62b5eb53e7654319051acda14bd4f90cd3df6dd0ca413e927c4351fe14ddc6e8fdcf9fb2ff5ec143b3e4642b71b06e9b5d2c146e017fd8816fd885787b3eea281ecfdb8a044a95996b988d78eebf5da815355b05273be42b4efb85d74b0405fa5fb5ba5bc4e55ab4e44604e7530017e57e96e56e97ed6ed6f8e843146e4acd6a96817fd38d2a4abc0369d0812332af4b74e44e54e32e056957752e
  | 8 => 0x114eb13a0395b843a0534be01c91c95b91b95c99b99099aadca9ba8eb9bb4b9c02e594011b93eb3b71b601c89c8db89b8dc91b907ad1c919c5a1aa5ca1ba08882f03f43845a93fd2fc9a54a02ef72a10a410ac3c8acfa489c8c48b023b51b722f2e427a01c81c89b888a5c99b988dc89c06ff7206bf6e07216e11c657f5e76a56a67250a74218045806d8bdd6f50c0289c85406b0bd2201a50ca911e53b52ec26226722fe3fa2306e12806fd6fe6bd6be6bf6361f66666a36ae6a417363723c3762203a701bf1bf5af1af5bf9af98e9bfdbcdab5c81795195a8dc89b898ecea87902a48d5b94e982b07fcdd00194c94166f6b35ff1a62a017a23a4b84ea1ac1a93a037501be9bedae9aedbf1af1a81aadbf9a85c81b818e5bd88cd59499cab87987887a8e9006f96fa6b96ba6fb6bb35989a81bfdafd9529cac15656325b76e15635226316fb6ef1d0f5ba98e43cc1942dc400a870304aad3b99b89981958ee90a81266209ad8ec9c899c06f56f66b56b66f76b70726780b54218058f59edbe9ae89ea56ea128162d6bc4f05fe62c0096534042594c6014f71376321f91390aa4ae4e04b3a84d72b04199c6352a20ecb6380419d8eea0a814806ed6ee6ae6ef53d0dba65804f883a02ad8d59cdbc839d906b237dcba739056a85d0fb471726ee63f6e2004321205ab4190c860167326f5ed6a206a1e2240298c94100a8627058869c2c12878d601b95b99a95a99b9da9c5ac18963bb06162e6766e95ae42e66c6eb3ad4ab0646795a307200ba9520568c5dd6972eb5d6c1953a72b05b958d96d49949a179871bb3218e9cac13756645b90f56254e0698b428d1f983214b05ef2705c300dcb55049cc9a88b09a09b806e163f2715d52ea0a81821a70b0406bc6bd67c67d6be67e0b64b30087656056fd4acc3b162466c6bf6620b800a7426055ec9a8e8986b62109d6b45b58c4bb49c0900b8641049ac3b6e120126d26b2a52704e34b633b26f01addae19e1ae59e402e550416a4604f17fd8f72d75d2c112fdcba709072eb5d2c12655ff53ba42a057d92a4d9806b16b26716726733aa6345ea4bd00ba652057e5985ad18dc8c15bcde0391acc946d47fcb6d72b06a1b5cac100b86230652e18e815ac636cb8d72b058fd5f968d2a9d90c424123d5b823c53b821a0406a86a9
  | 9 => 0x5f8de8c195cc99f1e9898d2fdf805f1bf372e592410ed2bf5ab2fb57901eedef1deddf1ef5df478c4f91d5c901bdd89f85e842f4fd99e9e916e1899cb40261c8817bddcb9539042c41f5245cf9bc81856fc025cc94156f23e2614600098736072eb69ec11234f86222b800a832304cec0298c9c12ad0ef2cac568d4bc755c8256d90e816f700a864504995c9d5ad1e8a8596d08681730cb4d72b056ca5bb2d2815b306506401eb9ebddb9dbddc1dc5ce1b9dbddcfdcd5595d8dcec035cc94153e0fe4750ffcb6d73b044802d8c86011200eb01ea9eadda9dadeb1db256e98e8195ba83a05b856d32ebf5ec11666f072e76d5b65640f40bd5a40eca84804cbc8b56b15d97c372e90a415f195ba43a060ca9c2c115be1b9dbbc476653462b178098540804489518c828101e81e85d807e9cc4489cd19e4077f7a073f7607a17610096541043f2ea20176b07d6e645c91e8dd8c2cc4d88c9d9a1929cec10b4535dca4329041dd507647a7f2e28101de5de9ce5ce9dedcec6843f01edb89985ca9df5989dfdcfd98c5d0214c86016ea6366377615756a300ba760052a92ad2f032e992015e663777957c6af07f6fb098542805c897f5ce14b87bd4bc2610c2016e06b86e91c5f5d0f6cac1743d21b054d0fbcb3f417134fc43b6dda014b3db74309065b2dd28101db9dbddc1cc10a05d85a49e1adc3a61da013a847f53d1e366d4d05ff6ec3e24b056f28d7979ba7f722816670fe965804253c53d155c05855ac053900d72130549bfb48424196eca4a0403b6c941ca4db2b0403ac0dc86580723b5d2815661e301d8c4f44f36dc8424147384cb72a054bc4f91fd4b8073e73f6fe76072022d6267647244e87275e94a047f01cf5cf9bf5bf9cfdbfc4dc1d156a66256ee7616e476372313a6767395a86364f556c3702f16b406b6f500d7645053d5490b8580e163c4ae1b5d2c113628e8c03b2a10113eecaf74b044ba42109054bd4eff6e9c2416b64e101cd9cddce00290c9410cba428054ef6ebdd2c15fb6b24bd01cc9ccdcd1bd19edcd9ce1be1cb95f4d94b99aa6dd084241c86d74b061b2dd281ecbf74b058a529e172d0a81421b70b04072b72c6ec72d6ed1b136b6b27316f10785765222bf85ba42a041e0072972a6e96ea72b6eb1f262d23646e16f5a96b072f6ef1241713707d7a15d06c0ca5bb08a50b43409e0af50ac0210c9410ad1007277286e76e87296e962b46c16d6b86ae72d6ed12216f757994918c86b908d4b4c9daab72e10a416e91a0
  | 10 => 0x58d08c51d8a0f00ef221c8db76a061729928172700182b060b1fb0182d338774060bdec87c372e992412fd00a864305dd40060a018297e87e9060a9fa81913886addc5bc0182c5717af060b9fb8cd4d4637f1625673312ed68c3b471ed47832d76c060914ecab8a99dd18b978508edd90ca412a1560115990d4032615c15b03e856d62a22a0ec84380400609018257e406099f99cf4753876d7b563300db72305eddbd87d98889f9e9800608818237e27e306091f9021d90a010e6752ec691da9ba9ea018277e732e43c4346bf1e66e05fe66c73a141c1b899a0a9d4d41a0182473b5395ba06a06b66d098eddd989d7d18b02d1dcc00608018217e006089f88cb60e9d0a817687b00608dce1dd9fed8b96dd9b5edd9b979c8883b919c07fe7ff7be7bf06081f81cdd8a94c54c9d9debdf91ce18b5ec97edbc58917f57b9e857bd885dfd88d7cd895da9dc1d898a58e17c407fd7fe7bd7be7ff7bf7b37e05f87a732a00ba86605d95b91eb5e8c18227a43f6b76543905cd11ac781ae8e818a96cd6c8a854bc189ff9ecdec003fb2d413f50635e2008732505e9baebddac10627b15a96a0c9eba8a0598ca9900cb854805ab57956a0ab85d72b0457a194cb83a0499969002e0c8c100b6327047a17c8fe9694fe56855ac72882ef01fc5fc9ec5ec9fcc9a4b73a6b962057b6a800dba67054dd68ad8f5cac11f384cb63a04957056f01fb5fb9eb5ebc2d0789c9b29b5cac173577d1c6fd7ed69002a188c10ac7a32e85b385cb62a05589886dc2c156201fa1fa5ea1ea5fa8021950c11ec73077876e7ed5f657f1ea1ac6a677f0ec8548049b1fa56b959879568d4f86ec29c6e407e57e67a57a67e72c7b45a050dcb9daddd9fa5db1facf9c427a2e42ae0fc7a86a4647321a049895f01b0ef9f9d3f9df09a9398da5df49bc68dc8cbf51b8cc0b9c9c4c8d6cd68407e37e47a37a47e5247ac598372c7697e752c76a7e9659864a049ddcb8aacfd5a84980ad48f1ef9f95ee8d9c1b41a8a9c685391c84bed1b0cb8b94ae8c84ae55fd6c4ab0ab519cad007e17e27a17a27e37a31e916447b1daa5d9df9de9c38c02e615c15bd62b7320b86f97243c35e60e73747374e200cb95205cdcfb8fb5afd5a42959a928807be7bf77e77f7e07a01e6161102faa1084241763764
  | 11 => 0x5d818fc0062d018b5061d01875062d818762ae1eb6e15e66696ae7fb5e75e86fc5f955ff5df01865062e0187a2b166d66a7376b07ed009864405ffd398e98261d020113f0a3265062d5b84cb190dc42c1062b48fc3fb2a2017a3062a5f8499506bb00a821304cc3fb5d02416c45bc2b4739ba2d71b057ba4f2e8a81480062ac18ac061ac186c062b4186d7241340a14f73257e47f4773060f0183200fedb5049d99c18fdae58d0183e660edbf76b05cb1df1efc1e9bbd8989d9ebc532027c00da8610429bb63ddac167c06085db64a0406e107a6e20fec85807fadc4241c8eb76a0400628418a20618818a306919a801d9da418a50ab06b1cbf018246e0061f5b85ec9b8db9db897f800628018a106180186106288186274eb56c98d5b9d6cd6d1ba107e97686f8060c4186666d7b97d8e59fdec018797b122366b67d7ab6eb7ba5b912d004310405bb13e1aa818079dac57cdae882a8fed7429044b13ec03b61d41caed76a04190f0a60fec93805adf6e9886416b76f326c6f63dd0ec86c1001878061e41838060e4187a060e9ec5a91ef01c01b9f85d81ffc183e2ee27962d218b9e8d889bec98c7edca9eb89c09bc9fdaf9df5ad0032994816b05f40fec6580498f1bb5d28177bfed71090459a98b5c6c16a70eda658055001871061c81831060c81873060cce37e67e5a56b931ee9ce5ba41822060dd8f9ea81a589daf18a5094585fa018292726e06395fb6eaedfba8a05fbfb6fdd2c10ed8658040372d0c186db74a07fb6dc24116085db42a0402d0c9410ed853806572d0e816727b90018660619c18260609c1868060a19cd7ed9815e55e9ab96ac021d908100865410402a190417a77ac0f772b6bb060a57e4032a61416e563e5fb77b62f00ba645053d5ed8182a63e48186477b5fb6676f50feca98059e98c18cd9adec851252f32611d7a98c5bc9efd2d418d98999dcad98199290f5cac1edafb7b043ce5bb692810f300183c060f4183e7fe7240618818227670eb0ea0f50f716e93b4ac16b40651c566200183a060ec183c7fc0f22bb7220618018200f3baed76a05d93293b4ac10620fec958058e58fb213b4ac1dba43290403fb21016ad0fe8658043ba1bb5d2810e001fc818336b47b85e677c001830060c5fc1fc418327f2246cc8e13a81b1de5be018367f600da722051a8cf1bb9fe1ce99e92b13076060c959c50780e75fe6762b50790e8092c48b99edded2b907735717a4383842f48b43a88adaa00060b8182f7ee060c1fc1233b060c818347f411ea0c84aa1d9c86ed62b5612b4060a88cc6d419c18315e722d
  | 12 => 0x156a0019210648818e20648c18e36a94dde8b85fa418a80639dad9aadadc182c7a406281fd5ce5dfd689560ea195a80019200648418e10648818e271ab9ddddd16e9dc81869062c418f93236b553b779060e8bb15a1e8cbc83d14f1fedfdc0063fc1920062fc1921063856e57b0183872b061a1f9c18b00648c18e553a5ee062cc1927060a83bc3061ac27786a9061f9cddfcc29ddf5dec0063f818ff062f818e02fa63516d0bc060ddca818e42ff060a5b80bf1bb06c07c0187356656f5a10018fd063f818ff062fdfd967700619818ae0648c18e332c060dc1828776060a4b060ac182a0018fc063f418bc063f818be4296b10618d8bd8c1d9018c1865062b418e2060d41b418b00609cc060d8cfddb8a633060a179df8c20e619fd1fd41829060a80063ec18fc062ec18fd062f5f8c18ac063fdf9019210638727b6a281124062b9ee1bdc1825da8432906e9fb4ac17b96b21b17eb1a76250018f7063e018b7063e418b96fa7eb0e3060f98a9cfd8f1e0618018a8063ec18bdca7ed2b07b29c864100a8433076e9c8241060b0cd9bc1ff96f8681ab46b190dc82c11a1060f8bcc3a80063c418f2062c418b2063cc18b367900dba840436ea1e017680fdba88051b5a656edd8418377b6061d0187f637061d418b40be6262fd331678060b418a22e27f9061b58fc90af1d6e5c99f8802dd0d41eca732905da8dcff6c84241fedb209055c41c9cc6c82c1063cc0063a018e9063a818aa7e07e1060c41879063b018ee062b81822063c1fcdfd018347f67f5b74310905db41f01e01e800639818e70629818a7063a018a8a72b71b059cdcf1ce1122b060b81876063a418eb062ac18be7f607673b0b57a67ff061e5fc14f81e1d85485ee041737b67bc7b93660700627bfc8ed76a041c1fa9fa45060c147ed00b71030461c00638818e30628818a30639018a4edba72904cb5cd089c182a739061c818687ab66e7a27fb73b6777b473e7ac7b27b87b57b37bc7b97ba7bb7b77bd19cdd9bdce1cf5fc81c9f99f9c7074864db2b04cb4182c67b7e9a72b10b0618b6c6c1fedb109040062f018bd062f8187e062fc186d0638818a23297e87e70ed876805fa41b1fa1d840062e818bb061e818bc1db3e76e75ec66f5ed5ee6730608de89cc8186b062f8219086010f81c182566f07873c5f2166673061b418350b34396bf3332418e13ac0aa7ac6a907a6b864183c33a5f80dcc998d1060e00372d8c10b50018b7062e018797fe5f777f7626ba5f80a10018b6062dc18b87003fb714177d5f67eb
  | 13 => 0x100b7203057a41e61cf6cac100196006584192006588192276d6f50629cf99ea1a942688062a41828063c419266f67e3061e45f9ee5ba818f4061adeaddbdecc18bf678060ccdbdb061079778060060d0196a7be0e87bc00193f0658018ff064801961064842adfcdbd1ce59c9e9da901907062a07cc18277b7064944bc2c002a611c1061dc7a5eb9eddba0192773b7a9061e01b8ee11edeac18bd6766f7943a72b05ce418a900cba660419351e5062b818e973e6f673d064fc18a00df95cfdd8818b10609dcb04847e48b47c403b72081060d87c44a04a44a8ef1cb04f9cb5cec3f43f83fc0064e8193b063e818fb064f018fc334271063ac18e10658019203377a5060cc8a818b17720ec32e0ee0f00f422f0f2001939064e818f9063e8193b063edd999adccde8018a066c7a167e2024c18a20608418ea063fdfa5f9018721756f27351e47a96f0061cde9018391a0064f0ecde9818ee1a2062941932062ac68d3b5e947fc6959e848d9d9ced9d4ee84a07e049c4980064e01939063e0193a063e9266a732061fd9ade819f47062841820063f878dea1f8c18713b27346f13ae7350618c984183806290193b67173e723061f1ca018ad199e83f2596011616786761ef7261f02f1743ed2b0727fae281b86e74b040064cc1934063cc18f4064d418f5359d9d81995ba1cb4187a66677b67808187c063e5e8c3fd9cdf8dba4186c16f72f6ec061b4fa1cc1e8018330a4064d9bb4192c062947ac3e07b07e47d83f018b273a001932064cc18f2064d018f4061e59dc20638de90186b063996060a80064c41932063c41933063cd7f998db99de018786643b76657796762ccb59a19dc187a0638818f76697a47de8c186a1bc7f83746e8760061ace9c183c5ee651720b057fd7ec183c060c1667232e3b70985108047779182803e5cc818230fb6a1690c6811e7060ec183c0983108059a802a0c4c1ba3d21b040064a8192b063a818ec1418637361bc1fc063c0187f572060d55eccb96b47c1be1bb00064a4192a063a4192b063ad0a18ec18703af7716e4325061c818ba064b4192e060a56ed4f01875062f598418fc064c402990cc15e5064c83d0ebc193172b5af33c0f218cec31ccb15c000649c19280639c1929063a50d04b0c06e061b8eb5dbc18707ef062e0192c063b418605f477a12e73637d062ed1858fffb2dca41feba72905fe04bc66671d181ff4192f14c859ad35e220192e3ac061c4ce56b00190c8c1337db7310904c9e1b2dce81
  | 14 => 0x1066d41974065d5ab42064f9ed41965064ec19680649998d7d58f8e4360c0066cc19b4065cc19b5065d41964066e4197957847b7fe064d959c0066c819b3065c819b4065d019776ab063ec1923064c14c81926064c818a5062d81934061d419355626786a56e07bd0019b1066c81971065c819b3065cfa9c8424173e5ee064d81961066d01879064dc19b6065d8187a065d599c187c06590186e6ae065e5ae818ef678064b81871b6da74a04197a064bc18a20cb64280418feb9da76a041870066a52b5af19c12b0197b5bf064c018ad54b872a072e3a9ec10019aa066ac196a065ac19ac641823064bc1822064ec1931066c0183a6a81b206688196d0d6a96901963062b8dbd052f2c5a479820019a9066a81969065a819ab28192e16a064e81930066bdb8c1936061a019a1065b02d0c86015a85a206585ce418ac12d22b0d2801937632583fb2e6010019a60669c19660659c032e5001064cd9f8192b064b018e4b9ca65a058b90b83ee59601735b9fec8a076a18ca410be3000668019a106580196106688196272e00a7213056f41924064c019a3061a01926066941869065932769d2816ea061a8183c67c6a8063a3b68842413ef060f86941975638b63da2b04193f57a72e57c320060cc187c060fd6b98fc0065ec197c064ec193c065f4193d061fdfd0a00721050418e3061881920064ac197e0618c1921066801864061a5cc81868678064981932102a16e0193f3a46310619b2769d6812418b8661064cdae819345ab3ed061e72e3b5ec1001977065e01937064e1e8d9c05a46060fc18fd063f97d018e20fb1681d7dd7c82d19c41933064c5ca4aded3218e810fecb48072e7b62c1cbaed7b04192e064c00065c81973064c81933065d0193477f6a476c062e5a99add30c18bb060e81923728062ac1928064d4aa818fe1622dca5e85ca95b1bf058ddb81927064a98bdff43fb25201065d1ce5c89fe45edac9f845f04e45f4fc80065c01971064c01931065c8193277d6a272576a7b7062dda91ad51062e41921726062a41926064ccaa018fa17616025c9ddfd5a818f894cba3a04581dac19240e0065c85dc18fc7b97207f77bb7bf060986edc844dba632905aa9bf7b5c842410f200196c065b4192d065b9be1f95fb839018b5060d1f9018f312b0b56f67227e9063e0ef9bf002d8c8c1060d85e826fe6fa0f033e3ec1211a01a31a146800192b37976a7e0063c44b5f99c803e44ea98f6cac133c6f8001968065a41928064a4196a064a9eecab9bd818b1060c018f9065b018ef060a419266ff53a16e6fe7ff063f44e1fc002dcc8417ee5e86240f8060f9f81bc43e82b41862376fedb3290418e513a864db3b0418390c86418055814dd59ee9cc4241
  | 15 => 0x41a2e067b81a2f06090d901a332f93372aa219870a05cec32e48601b9da42a040068a41a2a067a870b8360081972066e81a2d0658df841a257ef061d8fb419e10668d1e9ccc45be0d0001a28068a419e8067a419ea6ee6fb42236e065c419b9066bc1833425063a5f81cd818fb0678018eb7f03752ff7ff001a27068a01a29067a5f981a2d067b5ff818720c197e3c0068981a270679819e7067a01e019b7066b418f0065d818f200e3745a7001a240689419e4067941a2606798a9d2e82cc03b72c0133a065b01a29067a4197d636371067ec186e3c197a268067c2e5b5d2c1067f0dbdcc4db5fe4db8bba0ee90a8127e96ba43a043b6e0e01065c419602e536e32a5a10edb63806d975d2c1207064da1929c2c17b4063f1485902c16e10cb521807b6bdd2c1b5da42a040066e019f9063ec197e065ac193c065a00067d819b6067e1bc419fc063e818b63ad065a96fc19676fd0019f5067d819b5066d819f7066dd6e0197b73e065f019fb066ec19be6a8067813881934cbeda9a0418b40019f3067d019b3066d019f5066d5506d1af2b8064c4197a067e419b9064c99f72d75cec1066edbb59a96063d819660019f1067c819b1066c819f3066cd1c9f80aa42801a019f5065e019f7066dcaa8193c065edbbc183c1e70611e322f66e7af175181fc3067b5694019508c12b5440067bc19f0066c019f1069081938067cc1976067d48d19e419644e2064edbcc19334fd5662160019ee067bc19ae066bc19f0066c0192c401a04065fc19f2737065d419f4066d13bc192ddcb65490419a1066d9fcd9e5a819941ad9f01b14c46e0e4e06665b04528d261a846b83d54100067b019ed066b019ad067b819ae064cc1934064a81976641935065f419f0735065cc19f2066c87890994c019ba066d4c67f2b14bf5a0064e1bc1fc86101e4192b06a6645af383fb2da0106a6644a1406d8f67f1ac5920f3b6ca84a040067a419eb066ac19b6067bc193e4f7064b43fb29a0153f3c00679c19e80669c19e9066a43f2e5601228064bc19ec066b06c01932066bc19b1066cc193b066dc1939064aa993b4ac1064d727aa1a81cbfea6a07aa3f5ec10019e10678819a10668819e30668c196b063fc19e50679c19a70819aa06e066b019bb223066b819be1ab63c066c419b0066f419bf0019e00678419a00668419e2066883fb2d6016418fd005432505c9c19650679019a4063f52fd9a019a7060a5c636671743ec64a7063892f819325a10b532180772a5924100b5434045f0c9f2a3b5ec156e11f81dcc69450019b9066e8197a065edf954f95a41960065fcb99ed818e4b5c864a04c92d72a12817bd063eddc0689fc5dc6d7210e81063af5d0c42410019b4
  | 16 => 0x4036e98c10678cea01a2c067a0196706898bacbdda84fc2e76996817ae2eb7a87393eb2fc3b9095ecef8ac0fccfc903f07bf067b09a00068f41a3e060bd058c8281678001a7b069f01a3c068f8197407912a066e1d7f7067901a21069fc3ac9c4193a066e83069cc19e7069d4bf13d419f77aab9da64a053ac0069e41a7a068ec4a0df019b6068fdfd0187608187f7a8101a67226127001a78069e41a38068e41a3a066d419fe067fc1a3e066dc1a610698ee76a1a81076066ec19ec001a76069dc1a36068dc1a78068e018ef06990e90193e067f41a7c068f0182f06198af81935061cc19a10638418303720f0069e5fc4a7b52c3fb6e2011bf7b60edb86804b944888f92e88b85061d819ad2ca33130d262261001a73069d01a33068d01a75068d5efc18ec5448819f839fbc19bc064ec19f90689019fa069e41a396b10648cdd8b9deb419b20eda838045e5d95ce4186f065f498c19ff7edcbad73b0418bb0eb23b066a818775390648018bd7372b3436065c4ba5e84af8ef83fceb0bbc03fb5d411fd56db86d72b04f8cee0f8402ea108100b84250419bb00b84210462bd068bc89818252edfe74329041825061b419b7b43d71b04c9e1bb6d281c86e74b048d88d400699c1a680689dfe018ef066c0f88ee018767712e62792e7001a660699c1a260689c1a68068a17948067ac3b419f77af067b41a6c068b018f636963c62106499bf41a2f7e1062c1a91be54b818b2237302a0afddd4d230114b5bc01cd4f41cb6a590e4152f066e94a8019509c1068f019fc0689d3bc19fd4f54f4001a63069901a23068901a65068943c8d9819fe067d01a67067a81a69068a5ef819fc0648c1a2c061814ac1a26068b81869428068ec188dd01a3d066e15b6e535cac1843d72b041a3fc9ed84a041a2f25d99d9158019bc5291ba1b9001a3f0698019ff068801a6106884dd83b818b8066a019f00698c19e6069941a25064a48d418ef068ed5e418aa2e9066e59c97d55e9ddc19b65f32ef4370af73d3202672b33ad52727d068dc18a906d062ac1adc6e90096436041a2e3c197f065882ea18a0134f8cc06800da8730418fca83d72b0419ad07f2b406a00cb9500489327b61a81c9eda6a07fb61c241ed8f74b056958861c2c1a6d842a0432988601001a33067cc197071be419b9065c419a4140067c419f2067cc19f65419b837e50dfc182833c001a30068c419f0067c419f2065a4183c5e0382fc18ef065e419e1068d019f621f9c9dc1a2c064ec19a2067949e598c035d0d41089e5bd4187b064bcbd4193044df0f060980068b81a2f067b819ef068c019f00bd365068c819b5068d019f4068a81879066a019a55827ed37b2419f3738001a2d
  | 17 => 0x5717c069b01a7a06a819069d8006bac1aec06aac1aaccbed85a041a7b06bb819b3069c45d85911dd0db2d35cec14793f616262d069f5de0006aa41ae1068e84b03069b41a6f0a333c0f7001ae706ba01aa706aa01ae906aa56c019eb5f4082a41a6c069b81aed06ab4185dd0fa8cec18e47e3061883d418ed3f43f84334720630f2068e4006b981ae706a981aa706ba01aa80688d5069adf905d42a01a2f069b01aea069b41aac2ee33a0689418c1aaf0638c19f1064c01d82e01a74063b01932065d4ead0d12ac02e9d0017c3b6dd20170e941a71301a7d42f62806a9d0c01801a3606ad81ab24663f243153e842a70b04187c068bc51c19e70ed070068dc39c18223f23f30e67fc06890c55082813f54380963108050958ee08681001abf06b801a7f06a801aa1067e01a23068c41a28067e418f943e067b4ffcc59082814f2001abd06af81a7d06afc1a7f52327a864ba2b04e881a2506b881aa2067d61661d28177e067d614edcac1063d018ad001ab906ae81a79069e81abb7b233c12716807b067dc1a22069a81abd069818e51f81a2e068f019f80767a73e27b50699c1a7142a066f5f8c19fd6bb0689460698c18ba069b54cc1a2b066b019b147f062e10c1df02ea14e017ab66b067993d94a41a38425b5da64a0552e98a813f96383f13fa42e5b342c0680cb864804006ad01ab5069d41ab60698e52ea0e81121067f01a3a4204783314345cc80b94fccfb94950a16c109509c006ac81ab3069c81a73069d019ef161074068ddec019fb065e81a380698c1ab6068e4ed41ab02ba067c41868060b41a3e37747730a162068fdfcc6e43068e81a660618c1a6b523068f01a6d55db652e98a8106ab883fe0633ec5ae001ab006ac41a71069cc4fc1c819ed10481eb819f9068d81a61068dca9819fb2a9067bcd12a5802e9c801068841aa14730b9061d418fc520527143254c601430063a14a019f2067e8006ab41aae069b41a6f067a819f6069cc19e7069d819e60c965380419e3001a6b068b81a773b4523001aab069a81a6b06ab0ffc1aa2069b4183b0698daa948819ae06998fa8183c001aa906aa81a69069a81aab069ac4adb9c3e41922068b81971068bc1a3a068c01aaf069bc1973dba210905cfc1a6b068c9e981a710679c4a4ac01a731380fc7e97636ba6a66a742c001a684af136068bb72e9ca41067c4b88006a941aa6069941a6606a9c1a67068a81804d019d30e7065b41a2b068d81a2c06aac1a6b065bcbe4b067932eb5cac17a2069b5400654330402550c41068a81a6d2aa964ba3b053c818eb068e9a8419f6063b41a3c0689019a5665083c9afc4883dc4c5a81f89acc006a801aa1069801a6106a8818f92f9
  | 18 => 0x106bf9c958d41a720659dfbc19a37b1063f8f9169018b32b2061941936060cc794284ad41aa406ca81ad6c92e81a3206c90aa01b4af81a6c068f93fc9d4b98b94006cdc1b3806bdc1af806be45a11135069c0190446006a801ae806cec196606bb7dd90864106ba81a2906ada1535cac16ea06c2ae2af001b3406cd41af406bd41b3606bd878c1841ae506ce019fd06aec1b3a06be81aea063fc190842016f8067c53e01afc06b9c8060846067d02b41a266777e27747bd1ad241ab3110f019324a46e800ba854041ab05a36b55b4cbeda5a056c9b80006cc01b3106bc01af106bc8029c85411be06ccc19f806ad93c019fd06bd0306ab55ed6c56c0006cb81b2f06bb81aef06cc01af01bd6c306ad01abf06cc819f706ad41b3406b9019fc6e9067b4906b881a6d066894e0a1a873f11cf81aae7f4cbda75a046001b2c06cb41aec06bb41b2e06bb81a30061c5906ac81abd06cc019f506acc1b3206bc8182806b881a3d067e9fb81af57b91c19eb06b801a6b7f3069c419a006bdc5281af10b6060d8183b12706be81af8068986d01a3506988c34006cac1b2c06bac1aec06bb41a64146e98063b81a7406af0193a5a172306b841a3c1b96f006afd4cc1aad5ad067f88dc3067b81a2266f1a07ee2a806bdc1a251b4268060941a2b7a6068b0ac41a77068c41a34db8621904006ca41b2a06ba41aea06cac1aeb06afc1a3a1b81273818ec06abc1aba06cb419f206cbc1aef067cc1abd1b7067dc46e4067a01af206bb85069a018337f306bd1fd1ce9ce5fbfb69c82411848c5f018371c1a2206bd01a311b0201a3e24006c9c1b2806b9c1ae806ca41ae90698019331b6511a89125301a7006ab41ab806cac19f006bb419f106af41a385740648ded21ca842c157c067d01aba26c5ec7a3065e81a65dcba1090403b6a10106ba41aef735feda10904182d1770fe060ca56e1d281067f01aee068ac6aad8b686c1068de4f2d8a81001aff06c801abf06b812c998dfec5d06b81ab5068c12d01a6806ac01b2306acc192e067c81aeb067e420698c1a6b068a09bc3001afe06bfc1abe06afc1ae0065c95a81aaf06a9419e806785289f8419fe730001afd06bf81abd06bfc18fc069fd1806b003b72dc106ab52fbb2e9c6411a9e76542905ef539ca9d52e18a81a82d71b06e0b5c6c1cb8e76b054d64f2e0a81068ac006bd01af506ad01ab506bd81ab6124069e468c2d8196d3c1a3d069e81aa506be019bd069ec1afa06ae8d38da01a3f0a47a17ab6ea066c819ff06bac1a2d00da86504036a18c14650e406685cbdcc0193c066cc1a2c062a8c8d7bdfb56e8bac193e062e01aaa006421207698842416f24b526a062e1fdaa175cac16214f5cac1104c05ec1ae095ba62a051bc1aa7069c327b61681
  | 19 => 0x41b61069a418a01f0068e41a6d5f8060e4bccacc307106e5e35e22bc063887a87a0bc01d018a5061adee01b6452406d881db2761968107606aac006dd01b7506cd81b6b0c86538041b651ed06af01b247ec06d857a41b3f061b5fb8be41a7906a9dee47f01a73069d01a9e99484006dc81b7306cc81b3306cd01aab065f81b6b06ca03221067981abb06be01b2306be41aac066841b2606cdd5e81ab106af5fac193806994182972d0a16ba7fc2ec5be06da41a697fe1ff5f32ef1842af066b477e5001b7106dc81b3106cc81b7306ccc19ea07e201aba06bdc1b2206be01b7706cdc1a2106da82cc842014f31ea1a60fecb38041aae068b81b381a3cb3d72b041b655ef101aa706aa1f9dfe1fe87b02e54c2011ec066a0aa9f82cf218a81001b6b06db01b2b06db41b2d069bc1abf06dc41b3152206cd1aa1f8c691b886c8006da81b6b06ca81b2b06db01b2c1f90678c1dd706f1682c1b7006cc019fa06d8c1b20069ed8cc1a6e6775b0068a41b33069d419b566a5210f74fd06af9f882fc186e4ff155c5f9c3069f81a7c0701f8065e94c83ecbb4197d7ac1202f75fd07406aec1d93d72e39d2c14f34f2001b6806da41b2806ca41aee06be41aef1f57f22eced7654904006d981b6706c981b2706da01b28673062ac1aed06db01b2c0e073e068d41b2f069c4bb01a7c7be0bb0ba1a3068984bdcbc192800d743307b5d0ca411a3fed4329047c46aa997b52c106c9c1a746b906acc3f2e4e0117f001b6006d841b2006c841b22069e4196c067fc7bc1b4206aa41ae606bc41a7a5b606ce41af6069c538d784cc9ee41b3706bd07b9ef41a722e41ed06cc81a7406cb8b981b2c7bb060e8006cfc1b6006bfc1b2006c841e09069e0196b06c301904f47b819fe06b901aa806b941af006c941969181a79069c138819b40bc4f206cd8ecc1a6a06bcccd419ff7b8066b019250b14f4131069f92c16c01b31061a43881834069c41947b4196f081972068fcbb030a6060881a50941ac1aab76c5b95b74e106cac006cf81b3f06bfc1aa706b95eb938dec139d4ad3a13b0eb5dc4006cf41b3e06bf41afe06cfc1aff0a63e65374741ec069d81a6e06a981ae306bb81ae453a333069dc196c4fe0b7e765329041a2f065b81869065dc1a7b529b62d71b046d5eb419818695615212a652371df57b8006ce81b3b06be81afb06bf01b3306bc01a6b4bd1e9069cc196606a8c1a2206b801aeb06b841aee330069d01969067e419a72e9081a79261060b4b801965069b8196c521069b018ae065d4ba07a0b9c006ce41b3a06be41afa06cec1afb00dba80052ac19c2c81afb069c41964069d81b2f06a841ae906cf01abf
  | 20 => 0x47bc1b2337c06afa5721ce8106afc006ec01bb106dc01b7106ec81b7212e065adaf4193c06cd81b6106cdc1bb606dd84a818b4069808f41a6f06de41abb6be66a1f21e61e97276bf060a1bd42d90c60106aec187a06af01ae41f50d3ecae90f91a0006eb81baf06db81b6f06dc06fc1f01b2323d6a306cd01b3506dd12ec4a57a01b7706ae56e01b7b2ff06de48ec7c07e2d729d2814f92b52b80659d1990f0006eb01bad06db01b6d06db81ae5066e1d9c8ed2bc2ee1b69d2810629b6a190e413f97fb06bcc1b3006cc41b7062006b901a691256675b64e2668078067917901ab5008742604ac41b760658c1b7422743806ad88d88a11881abe1eb3741f4001ba806ea41b6806da41baa6716a706eac1af16a306ce41bac06eb41bae064fdd8deec1af40076213041b6506cf01baf53509df41b6006da81bb12a406ec089d6ec006e981ba706d990a5e881afb06bbc1baa7a97f77a8001ba506e981b6506d981b67061b01aee069b41b2b06ea41b2c06af8ab01ae436f1ff3e7061ac1b737b506a95e856d81aa67a87a7001ba406e941b6406d941ba606d9870b1067f48cc1aed06ca81b3506ea01b2b06ea8193f0072107041b39068cc1a62060c0de41b377bf067dc1ae20fd10306da07f41abc069f418ad2b206bbc5f81aa4eda7219041aa2061a0006e841ba206d841b6206d8c1b6f069d41abe5ab069a41b2706cc81b2806d9c1a6b062c0dac1ae006da8aa01b6c069a07d4006e801ba106d801b6106d8802a1d80106d901abc061981b2506e8c1b2606d9418a9069981abe06da05e81b6a2ef1f3069e418ae06db4006df81b7f06cf81b3f06e801b603870ab067dc206c901b2f06c941ba406d901a6806a881b77068b81abd06d9db99ce5fd41af27f6001b7d06df81b3d06cf81b7f06cfc8b019f606a3460aa06cb81b2406e8c1b630699c1a2d4b46e5067c569d9981aa106dd81aae06d981aa886ca74a041b611f606d9c406bc14cc6981aed1a75e5cbea76a05760893fa9c864161f819686e0006de41b7a06ce41b3a06dec1b3b573060e81b3e06b841b2a06df41a6206c801b7f5767b40628c18680699c1a38734074061dc1abe0618048c1dd4ac1c818a817406d9c306d9549c8841e41aaf07a001b7806de41b3806ce41b3a06ac419a42270a506520306b841b2906df01a6106bfc1a6252a06cb81aa91c19ec064ed7b819a706998183a06cb01b3d5e406d8c1a6b0628818e4069907b05cc1ec18a7061b40190c9c106d95ef54941b630721ff07506ab41dc1e0006dd81b7706cd81b3706de01b3806abc19a2225067bc28c18c606afc1b2706bf41a60068981b6f06cb01aa715af819ea06ac17b019a5060e01b2a06ced5f9fbc193c
  | 21 => 0x40070981c2706f981be7070a01be82018722b5641bac06edc1c2a06bbc1bad070b01af006e8019b3065c5006ac41bba06e881ae406bd019bc441ab306ac81beb37e06b9c1b3c06e941ba136f06be41ba70c1bed067e81b2006bf81aff06bb41af806c841c2e06bf01b2206ca57600372e0c1060a5c945c4183e070801c21060e4183b060e81ba8060f4183c001c24070941be406f941c2606f981be9066b10d4036d950106ed01c2706ea81c2906edcf36c06b8836d50e0106dc81bfa06e919f01bfc06ffc267e06e841b3806e8c1b3606e941b3406ff81b33001c21070881be106f881be306eb41be606ffc1c2506ea3276d968106ff0c06fb01bf906fb81bf706fc8006ffc1c2006efc1be006f854d81bb506f881ba92ae481ba506ec01ba606e9c19ac06aa89065a819b567037706f90b36806ec41bb206ed01bb73c1bb806e8850fb69cca4106b941bad066bc1bbb06eb01bb806ea99d8006ff41bfe06ef41bbe06efcab100d98768041ba206eb41c2006b941ba306b9819a9467181aa81c1aea06d9c19b22036e5520106b988101ba72a306ba01bb706eac1bb9ed9fa8b04182e06fd43b65520106084182f1c006fe01bf906ee4aa4b201b7e06dfc19a5fedb98907fb6e824100dcb93041ba37f37f906fe0182906fc1ff4182b7fc5e9001bb44fd06e841bb1066901bae06e819b0006fcc1bf406ecc1bb406ed6576dca8106fd81abb06de41bac06b817989e9fe41b7e001bf106ec81bf32a0101b7806fdc197e069f41ba806ab3b6fea2c10db876804006fb81bef06eb81baf06fc01bb006b27d06dfc1bf206adc1b7506fd01ab806fc41bac06ab01abc06ab41aaf16906a941bb300ba742057dc1ab0063dc4a818b073829ee8193906ba403729c410628c1ab823e1e74c1b01b7e0cb6418041bf37e70095412041ba606b881b7f7ed27206dfa1ca882c1ec87209043725060106dc7fb68824106a818e2a1cc824126a169001be406f941ba406e941be606e981be72732f506dd41be806dac1bea06ea81a7406e881aa3061841bad067859f84fc1aabfed8729057b5f25c69df8bc81beb06b9d1c0322523d73a7b206de1ee5f8c1ba60b5431804ba88b0006f841be206e841ba206f8c1ba30087652056e81b6606f981ba626d06ea447b67ae06dd41b630096512041bad0cb951804006ef41bbe06df41b7e06efc1b7f06190de4bb1ef41be206f8c1ba306adc1ba006f9c1ba606eaf6190ca41061941be506e9cff81afc3a606ec4690006eec1bbc06dec1b7c06ef41b7d1394f306ef89a9ce8291406db01b6206f841ba13b1069adea01a7a061b5dd81ba406b984d59d44d818f3062a8e06e81ec50060901abf303fb21a0123406e941ba70964308041baa0964318050dc8428106b90347046653d17fcbed86a04e801b273f806b881ba406b901aaf001bb506ed81bb706ee01b6606eef21fb4ac1a87ed2b072faa1a81
  | 22 => 0x1071fc1c3e072801c6006506b9419b106b981bb70c1b7e06f9c1ca2071901a37241a7b06ea41a38066dc1a3c332ed743190419bc56306a8c18b0071e40071f01c7d063262060b01be507280cc083d4b9dbc1bf106fa01be0001c7b071f01c3b070f01c7d070f418ae575d2c15a8071a01be306d881c7e070841ca007181a8d9db72e55241071881a7606e901ae4063d99dcbcc4d8182dbafed7a04ff0b326068d81a7e0fba86804876a4fb0feda8804d801be2cbfed7a076a10824106395499cc80071cc1c74070cc1c34071d5a065b01bb1071d832550a01070f83f255201070b41bba06ce41c22066e81bf8c9fed8a05fc001950941065ac5d81a210708c18696ff06dcc1c25343fb5da0107098c881a36070a1bfc3fb6a601da8e76b041bab0709c18f400fcb9405afc8574070a061f70fedb98051dae76a16811ec069a11d0197bcbae76b04c17c3769b9cac1007dbae76b040071901c65070901c250709838cb981be906fd41beb06cb97a01bf806fe8310c86012b41bcd8ea76a0418611218ee8ac1001c60071841c205695a006ac01bfd17406ea713618e81edba709072ebf9ec1578fe7210905ce761b9cac1001c3a070ec1bfa06fec1c3c06ff0ba41b403fb6cc130806e881bbf06fa81be0070fc1bff0679819a406306b90196f1b706e9419ef06be41c2206d901aa406506ce81ba6070982881c2a1c1b7206ce41b730db865805dfc03b6e14106806ffc1baf06cf8196306eb002590901fd74319041bac0962108054941c2d06d941b3c070ac19fa06ce81c263ae06da81c220e007080006fcc1bf406fd41b6a06fe01bb223d47506e941c2106cb00070c81bf3070d0b84194206ee41c38066fc1c397418c1836064001c31070c81bf106fc81c3306fcc19ec2e0064101b7a06edc1be2070d41afa06ee01c3706fdc1afb06bc019be065f1b06af01b7d06bfc19e706fe81b3c06be01abe06fd81b3212506df81afd00cb860041af506ff41ba106c881e41c2107806c981b3d06bf41b6606ebe57190e8106cc81b3d06006cec1841860001c2e070bc1bef070c0508af41841bb5070d019e90709019bb7c1abb060060fc0070b41c2e06fb41bee070bc1bef070c042bc06006ecc1bbe070c41af606ed01c3306fcc1af706bb019ba1a8065e1706faccf01c3506bec1b780678c1bf606bd01ab9601bf212106be01b7a63606be41bbf63d4f206f89d0c1b2106c9c182900b9540041be0060b41bb6060ac182a06ab40070ac1c2c06fac1bec070b41bed06ea98941be706bcc1bbc070c01af5066d54b81be406be019626e806fb81c3506fe1ba41bfe070d01bff070800070a81c2b06fa81beb070b01bec30574f06bc81bb006eec1c2e06ec41af406e9019b4065d5406ad41bbe06e9819e059506ad81bef3a206e97276d928128606fd41af006fdc1af606fec1bb96906c182d070b01c210708090ed9438041c210708c183c060fa536dca81
  | 23 => 0x1061881d21074901ce40600728cb8c19b5341ce706bed498193c3b206c901cb762f07385aa58b020c1ce9071ccf001cbe581ca4069129001cfc073f41cbd073f81cee3377b20699c1cff071941d20074881cf300986460432e592017019b1241b41b20064e0eb84299068b41a304f00fdb958076e79dac10673c19fc067f80073dc1cf8072dc1cf90be073e81ca80bcfe765490490ab2defdfd8807198a300073dc2f01b6e26d2a1080073d01cf5072d01cb5073d81cb60bb0ab073e81cba06ecc1cbd06bc41cf7060e002615001071e01a2d072b01cb60795f165ef01820068e187f3067dd42b806be4c072f8cb81ce5071073ab6a3b5ec1eda842904190e965aea1281c5d643a041c64067d460b4da8e72b075939cac164ba82a072ffb5a81070ec0073a81cec0ae073c01c3d241c3acbfda6a040073a01ce9072a01ca9073a9ec41bec7f507099fa01c79071bc1cee067b01c2709df9fd818ab321065c8183f1a232f001ce7073a01ca7072a01ce9072a42b8197b070f01c25073a81cbf068c01c6e073b41cad52c072c01bf2064fcd94197a070ec191a46bc5d943a0468decdeb5de5ef43f2d9601cbfda9a072ffb6681da8fe7b076539cac10a6001ce0073841ca0072841ce20728829c2073901a290719c1ce6072981d1e072f01ca906cacbec1973061d1695eb4196a7b0001cbf073801ce1072841ce507297b6a1c24106ca4182d1c182eda8e74b040072f01cbd071f01c7d071f81bf9266071881c63072881bfb072941ca7001cbb072f01c7b071f01c7d06fd01ae706fe41cbe072cc1c2406ccc1cbf071881ca173100a9877041c3f06c965ce9cac152306c95314186d072d79d084241061a018ebd86e74b041bf6072881ca92b6072b89e8a06fe317618e815f6001cb5072d81c770c54218041ae0141cb7071e8193106ac41bbf43806ae8da05c419f308ff019af23d001cb3072d01c73071d01c7507a06fdc1abf101bf1072d81cab06ff01cb7067f01c3a071e41bff064c1de01bbe72de764329050d8236616f06fc5de419dea4199df00072c41cb2071c41c72072cc1c730782ec06fa81abdc5da74a041cb3072a12a01ca2071ac1bf9071d81abf064b41caa3fe0729c0261508106ee90cc8d81ab50c53218045ac2063066ecc067880c5da84a041a650679717610e81cbfda8a076139cac1dafe76a041b400729c1ca80719c1c6906e203fb6160106efc1ab206fbc1c2c072a81c6c85da74a05beee7fb628106a841baf7ee3226a20cafc4181beb06e932ffb6a8106e901a61062d8cdc1c7f26306aa419bc067880072881ca30718c1beb070a01ca6070a41be1064b139c183277506fdc1bee06f980072841ca2071841c6306806ee81aad0fed848072ffb628106fa01b670728c1c656f506dfd0069f01baa369093e41a6e069848fd59419b8062c819be071ec1aa5001c7e
  | 24 => 0x106ab01d69074a41aed0f1073a01b60071b8956b071071cc1d3c073e430c84201073ec1d6c074e419f07c3254c2010f2183dc1d33074bd9bc1a7806ecc1afa066f97b93947f83a019f10f80f56842b5226072d41b7c06eb83f41c6572e06ec5b8f0f618a811246ff9d0c641072ac2a40074f81d3f075801d20069ac2881d64074901a72071a448bf9d0c241001d3c074f41cfc073f41d3e073f848c1d33071e818a0073b41aa50738c1d620748819ea06d981c7b074941c673214e01f61f90679819ec066d03c08841cb00f1071800074ec1d3c073ec1cfc074f41cfd122071e41d3e067781c23073b01d3f073881d61074841c2507380398c2af06b941d37071e81d24672241d2d074981d320ae081bad1ba074a01c28074ac0074e81d3b073e81cfb073f01c77081ce70728c1ce0074f81ce1074801ca2074d81c790748c28c196d074941c3b071e81d27071ec1d2a071c41c7367a1230a51240a4001d39074e81cf9073e81d3b073ec4801c76072897b41c21072fc1cea074f41ce0073fc1ae3074d41c78074881ba40fc065b0dd01d240a266306cc0862562696ba42a04ce43f01c7906306100db952043fb6560100ed987041fc2819d4be41c6c3210c96218040074cc1d34073d01d35073d41d21073901d39073e43d81b7e06ca81f17ff6eb9d2c15af95ba42a041ca3073ad8dc1ce9001d30074c41cf1074c81cf20f7181c6d0bb2a4071b81d33061d01bf8074d01cb7073d81cb507d06ae81c6f06cb41c3b5380a10a506cd81ce9065b81aee073ccf907b41ae94047e609ea81fdac83b00074bc1d30074801c78071981c7b071cc0074b81d2f5af074c83a81f40074b41d2e073b81d2f0f4073fcda1f8c1c6b074c01c76074c41cb407491456e1290a000db852041a650a20a77680a40f10f0341a71501c70541c7807b001d2b074b01ceb073b01d2d073b43c90f03d41c69074b8186f27f071a02d81cbc072c81cf1072c01e01c6a06ca01c3653307c0a006cc41ce4065a41ae9073b8efc7a01ae4069a8b06990765b843a04b9c1a3c081ce27b5073f01d2107d0a00a20ef203b80074a41d2a073a41cea074ac1ceb073dc1c66074b01c72069c81cef0ecedba719041cad66506c941cb5954a73b041b2d073a89941ae0623069801ae1071e41a393314fd2696a9071cd90e9c6c1002ecd803f254e01620001d23074901ce4073801cfb071d9ee41c61071b01d27072a81c62073f41d20074841cf20fb070e81bc1c672c1c6fdbfe76a041c40074841d22073841ce20748c1ce30e8071d81b3b074901be90749c1ce77f027406aac1cea06bf8fac1cf8073b01b270b2074320073b81dc1e439b6ebf9ec1c9fdb8a047068f97ec0073f81cff072f81cbf074801ce0061f479c1a690e8
  | 25 => 0x1074880077a01de9077a81daa077b81daefea8709041c32064d81d3e064dfaa3dd2c1001de5077981cfc072b41f01ec0077901de5076901da5076981d21074881dbc07e074adff81de8075ac1daa06fa8f076b41820076bc1dbe076c41de1074e436508601077841d36076c830b5dc9e76b044c40077841de2076841da20778c1da31a807d7419ef075c81de5075a01de70769c2b01ae1dcbfeab041cebd9ea74a050ee9ca8100fea7504dcc3a372f9d2c12432d0c201074ac7062ec18a4ea8f76b0772faa2c1d9ea84a041af106dc40076dc1db8075dc1d78076e41d7917e070dc1c41cf4162073d41dba411074806f01c7f076ec1d3e075f41ac1d3c06bc41b3b72e6241069e01d7f06ecc1c2006ff41ae906e076841b6f076bd98c1aef06dc040748819e9060c3dd90c24172c124076c59812a772f9dac10bd06ee85c01f81b3e07f067891496f546c5e5a065070e59d81800076cc1db4075cc1d74076d41d7517a570073c021b8071ec1d3a075e56b81a0e06ff81ae706be03f01d2a073b0b0693c1f90295671001db2076cc1d72075cc1db4075d05e41c32073bc6dc1c7a074e01d39075e01997cc19cd069d01baf072f41ae506bdc1bb806dac1ceb073d81ba206db01cb20749fb6e1924100db85404036e540107a30d00ecb7707add0ca4100edc7704213006cd8188cd418c2d0d882b40076b01d6b076b41d6d066e5b06fcc1d71070f41d74001daa076ac1d6a075ac1dac075b01c2a071c81d31076c01d7079f06fd41abe06bbc1d210f30738ea179d2c1072a5f476066dd228d06e819d80076a01da9075a41daa076ac1c7006cd81bfa076841b32075fc18400769c1da80759c1d68076a41d6916e0709c1857b81daa073c06b01c6f076ac1d2e076b41d6d6c03b72cc1074ad685b075bc1ba3072c41bf15ef06ae41aeb797c01b3f072fc1d7f073e1a881b6007299906cc01c38066d003725481070d9eba8a0403ae9d41eb7431907adc84241181d7d0ea073e019b40d1b98fcafeba70904406ddd9b4033886cba4a07aebdd2c14fa5a4001d7c075f41d7e074f8cbc1b355f506ea41be406b841ce5076801d6206de41b3606e881b6c301cf17fa073801cf9073a17f5bcc3ad6951c0316136ebf9da8163d07080702e139cac1dcfeb8a0403ae9941ba6e72b0437210e0183a621a06132d8a81eb62109040075cd88c1ab406dfb72ff9ec1ba4e72b044d00075b81d6f074b81d2f075c01d3006fb81aa577c06cb01d6606dbc1cb7070d81cf5075d01d34edcb879050859ec1a2fedcba79041d3506da41c7706c944bda7c1ab106a941b72072e01b3c2aa06aac1cb006ab0182a06abc1bfe436dc9ea8b041b6a1b9d2c106b320001d69075a81d6b0758030dc9538041bb506dd41c30073e41a2a06bc81bb822d124001d67075a01d27074a01d69074a44b94dc3fb7120106f843fb726010fedc38043fb7160152d075981cac070ac1cf4
  | 26 => 0x10fcb8680419f6072a0ba8b8cbb529c1a734b6001e2c078b41dec077b41e2e077b87cc1d3c074f43ac01950d41069dc9eda8219041d73076c41e30077c01e347e6075d81d64139eda8719041df2074d06b5798b8cdf81aa1065a419f206acc1c680748cba41c691994a1c6c10e5c3d652a042076e81dec7b20ea001e260789c1de6078a01de81ed13c13e078b01decd65e74b045901d300e9001e24077901de5078981de63320876538041881daa078a41b6812e0b8162077a04ec1d74001e220788c1de20778c1e24077907a42f819a12eb075801e25101d6b076cc1e26073ac1da9078a01de806b901b41b6d067bc1da7076d81ce0075b04c45941ab9077ac1d2d077b59901ce32bf225073d41b2f06cd82dc1de7077bc1df006cc81d740c1d3c069b41d73064d41d7706f061ac5904b42d81d33161069a01b380fdb938040078801e21078881d74076c41d242e51b5001dff078801dbf077801e21077847981d3d078882e426b32240739c1da6078941de5076901ae106a0b5077a01bfc074a989c1dea0b807b068b4b077d819330ea06cd01df8383ac1f0197e3e406da41b355a31caf12cc1c25061f9cc018e85c4c018ff580077f81dff076f81dbf078801de000eba82041d3b078802dc1da40788c1de3076881abf068381de606fe98941b67077a003b69dc1202077d02d41df6077cc1930101df52c1c224b046d2e572d1c1b3b12d0b1075c41df9075bda700077ec1dfc076f01dfd081dfe0b5078849e81da006ac988cdbc7280077e81dfb076e81dbb077f01dbc0758c1da0076ac1da1078801cb90b410195fd1cc427f7077b01de6077a01d02bc1d3406cfc1d33001dfa076e81df0730077c8194c860113a1c0077dc1df8076dc1db8077e41db9074d41dfa0b1076a01dfb075f81dfd076f41d7c06206cc41de0077883076ac1def0778c1df1064ec1be24ab097b42b01de5077d14077910c81df5075b01de6584885981afb12e06bf40077d81df7076d81db7077e01db8070f41d3d070f81b3b0b0077e41d3f071b81bc4f41d2f075ec4f81b30074c1980207188180ef00077d41df6076d41db6077dc1dab076e01d3e072f41d7b076981d7c077ec19f5076bb9d950e4106ad9f06eb0372552011a2076b81dab06df42a41dad1af111901db06fc0a80718c0077c81df3076c81db3076d06e41d30077d41dea0ac074bdc072e81da3075e41d39076981d31edcba09041dbd076fc1de3077a01dea1c1a25391881a2f00ea8750772fa9ec195da74a042902e437250e013e532dca81280077ac1dec076ac1dac076b46c9c881d28074c81d33074d01d71077bc1d72076c44d01de7581db4067f81d65076d81cec076e036590e01076ec6066067e02d4b0d2d9ea86a041ce9
  | 27 => 0x7b72c8641d8eb76a076badda81dcaeb7b047ec372996011698f2cac1001e77079e01e3823e06fbc1c2a077801dfeedcb7090449dab88ec197323c6ac1f723084da63a040078d43c81df9ba3e72b041dfa0f3238069ec4901a7a001e72079cc1e33079d08e41dfe2018e5076ec9dc1df90bf543bc3f19ec3c030f20dc854805aa01be9120122065b88d9a9c3f00079c81cf50f90f6b85e72b048d00079b81e6f078b81e2f23512a077cc1dff077d41df607e12306a881a76092fc1dfb077f53a83063842d82bc2d40079b41e6e078b41e2e078bc8d04a41e71074d81df4074ec1fc6069d080c5400079b01e6d078b01e2d078b88cd3a01df14f3128077f41e70074d41df300dc9420418be07b120077cc1d39382b01a7f0b217fa9c824107cd9ea75a06572dca810c00799c1e680789c1e28078a41e24077d01e35076c03654860106dd81b3fd9ea85a041db7067941c70070b41b73062800079901e65078901e25079981e2622b0628c1de94eb076847bc7dd1d5be01d2c077a81e68074b41deb078a81b624f8063e81bee074c81da3078b419a86b816b4ec06cf802550c8106a832575cec133b0a106fcc1db40fd062e9f841c6deda63290713614e8118406db99b0187b3ec1fc169072c1f84036e50812230fed9480488c4a83008906fc6d36179cac11b5221001dfc078f5afc30778818207bc001e3a078ec1dfa077ec1e3c077f08841e3d0c1da3077ac1e3e0748c1ba3077841e60078801dbf077c01dfd077901ca5662068e81df3067068d01ca4074f81bf2063a87b41ca61ef077c93b87b81bb5420063adf9cea01ca1063946e1fa83f2e5201001e38078e41df8077e41e3a077e9a5c6081de9078f81dfe6459c1dec0758c1daa2f5074c41978001e37078e01df7077e01e39077e47f83fb696016151019b52ff075fc1de7078e81cff076f41e3c077f01ba1077a81cf4075843073dc1e2f074a41aaf076a87a41d3a2f306cc5f8c1b63060f01976069a41b6a074c01ae51b47e60fcb85804bd41aa4001e34078d41df4077d41e36077d87ec19b3078dc2077941e38073f41dbb078e81dfa077a01cf2073901af6074fc1cf5072bc3c81d271604a2074b479c1da62f14e8076a01b61074e0c8c19e4066dc1db70678c0078cc1e34077cc1df4078d47e9c1019b22fc078d95481d7c076e81e39075b41aea06cbdfa81a71081b7e06bd41cae0f10c0078c81e33078d01df4174078e01df8076d45841d3d065c8bbc0078c41e32077c41df2078cc1df31f806df04076e01e37077dc19fa073841c7c067944f81db4001e30078c41df0077c41e32077c87dc1e29077981d61066bcbe5f8d23c1d79076dc1e36077d81ce07e5075a81d3b075a76e19524106cadf981b74101b7a1ad0feda68041af0
  | 28 => 0x41ebc079f01ebd079f4a885dc1e6207b841ea1edcb719041de5073dc18ba074a0217e16b06b9d9062c4007ae41eba07aeca8125a4f698a812bd1350fed93804007ad81eb7079d81e7707ae01e780c1def073889077fc1e6707ae81e3d079f01e28071b81ce5077c01c6416b07ac81d210748c1e6e06fa41bea06ba5e987fc1d26071f99d01ce10fb4d87740dc853805e9dea4181ea8007ad01eb5079d01e7507ad81e76062b81e65078ec1eba079e818b1073fc1dad7a41fd073b03e5f66e7a966c001eb307ad01e73079d01eb5079d49e81db706fe01df107ad82d41e81e3a07ae41e79078e01df2079f1aedbd41bad06acc1dea16f168079e01ea14bd076b01e25001eb207acc1e72079cc1e74279077ac7077ec1e380798c1eb6075ec1e39075f01dec079dc1e66076801df1069cc66f416e07a805078d4ee43fc1e30078c81e345230e4dcea75a05532dca810dc543804007ab81eaf079b81e6f079c01de7077d81df707ac81e351f707aa81ae1165076bc3d81dae001ead07ab81e6d079bc9d0523807ac41d7632c075ed4d4007ab01ead079b01e6d07ab81e6e273070e81de5072e01e31237077d41e3206fd41e33079c81de606ad01deb073dc1bfd2c6105a0585cc1cdc1cfcedca649041cf8570077f6572dce81548d94f9ab47cddfc3bd989990007aa41eaa079a41e6a079ac9c018e8078b81de6234078e81ead075c81e6f078f41d67075dc1db4073d01d6a531075f01c67072a14f4d99bf419e9068078b01dfb07a947c81cf6068fc1921da6e74b04007a9c1ea80799c1e6807aa41e6926e078b19f41de0072cc2077c01d6f07aac1d70079b41aaf06ee41cee72b06ee818fd06e9458c1d75072901db25bb071801ba106e070c54bc1c6122a071950cc8ac98c18a8065d87d81cf5179001ea607a9c1e660799c1ea8079a09b59f01dbf072c81e2b077bc1e37078b41e6c073b5ca81bb906ee81cb5077801aae078e81ca3076c42075e56e81cac072941c76078a41ca9072f81cab23253a6a9071dc3cc1cad36b077e0007a941ea6079941e6607a9c1e67066c9a9c1dee07aa41e2c076f9dd47b81ea10ea06ae01cf3ba6e74b04676206999dd9de0f779001ea307a901e63079901ea5079949a9ee81e39261079981c7e078b53f01e2822e077b01e29078d01bec078a81e41e3c6a9078ac1a7d0b006a8c1de2078f81e262360769c1c3b072c81bf4537078ec1c6b6f70603bb13f583c01bb5071f41dea06edc1bbe070c41ca2078c1eb1ab81d3a073cc1c35494d418f5070cd4e5ac840fdca98049dcae76b044841c30070d0007a801ea1079801e6107a881e62267078941db9341c2e077a4a941e27072bc3f773aea281078b01d360623c1c2f070c5efe53618e81201cf40fe
  | 29 => 0x173f0759c1eeb075a41df607b07ac4007bf01efd07af01ebd07bf81ebe2e307bcc6e01e3a07bfc1cb70fe0e306a141e6532107ab41f20077941ea307a84a9c1e35078d81ce2077a859dc90fd418e8301eee075981dfc075a01e81eb0085e510798c1eea13d1c2cc2d0007bec1efc07aec1ebc07bf41ebd2e21e6065061841e6407a884b81dbc77e079f81df5077b81e702772760c1ca9075b98f41da1401d71601da0441fdee53864cb2b041fc1e664c1e2350007be41efa07ae41eba07aec1e60077e81e6207aa81efd077881ea00778c3129079941de713a0b02b806912b481ac1dfb06a078881b2d001ef807be41eb807ae41eba2bf063c8182f1b4078d81efb072cc3e82fc1981e6107aa41e7f0778818f5063078c458c1e6207bc41e290638c1d27078c9ce89077ac1cbe3bd078fc1ee6076ec8edcba190436550e01077c01c24064e81df6077dc1e62077fc1df8141c2b137db8f76b044f07a832707c036e4c81341e262b337b001ef307bd01eb307ad42bc1cfe37a07bdc1dbc0ab0778402b906ad01aff1ae077e15001ef207ac81ef32b80708c6b41e2f7c1e781a513913c06cdc4e01e2513206bf8007bc01ef107ac01eb107bc81eb22b707ba41e211ac078a41cfc27b063a81e3907a841e7707ad818ed078a81cff3b5062f06941ced077ec1de3101c23070901d3d072a41cfb07581df41d22401c64074ac316eeba71090458c18bc072cdb481df506bf01d74285d46cc007bb81eef07ab81eaf07bc01eb02b5070f81c1a078dcbcc1e7f079d41ef407ad01e27073f45ac1ea2077e41de1601de5072c8a1622c1d01d5707630007bb41eee07ab41eae07bbc1eaf2b436c071ec1d6062feba72190418e6078d4bc41e7d079cc9a090feba88045a01b418e8266a72cb1b07fadc86411b44de9c1b8db83f24f618a81078d01de2862cb1b041df0001ee607b9c1ea607a9c1ee807aa0ab5af019f307afc1df7078bcbac1e77079b41eec07ab01bf806fe41bfa077fc1cac074cc1e7a062c81ce3077c41c7f073c41cf577306fd01db9073e0a074845163068412076f41caa13a743b10b041b01afb72c424106c3698b2c6c1001ee207b8c1ea207b901ea46eb16016b067bc1e2b079cc1ee807aa0e077ec1e76077b41cf1136076d41ca6001ee107b881ea107a881ee307a8caa05f5adc1dfe26c062ec1dfa07ae81df207584032e9c41078a41d38079c41e6707a981bf20749dd901bf306fd01d3a062f41cef077e81ca6060f8e9418a3062d01cbd077ac9b01db312d063b41d33068acdf41cbf0e2071e41ceb2f576d073c81bee070d01cfbeda7109045062b01e60072cc1b2d2f7239dac106007791b9c1aeb16716fb85e74b07f9d08241001ebb
  | 30 => 0x44842a0307c941ebf77c2e5079cc1c74073c81da407bc81da6074882e02a4207bb81c3a07bfc1f2707ca019b807af41eb707af01eb807ae8007ce41f3a07be41f3b07becc801d6607a801c6c071b41da1071f8183c6c1cf207a88cf81eea07bfc1e7207bb41d36075a01e2c074fc1d38074a41ebc075c41d3c1ea0e42fe264072c07ac6991dc2ec6d81eba1e5224074b9707a951ec007ce01f3907be01ef907ce81efa2ff4aa07cec4e83fc2981ea133d07cf01ebf07cf81efeedcba29041ebc076b41d371b72e2381f20074d01e62079f81c6a071c41ee4075a06d44074f41da1d9fba8a041b06cc1ea8074981da20fd965804d220076f82cce0bc07cb41cee501d367e2073bc1d6d0710723d007aa81e7907a851066bc2ed2001f3407cd41ef407bd41f3607bd8bec1c68075f01c7907cdc4d83ec1e7d076b01ee5074fc9ec1e6d07ae4afc9f01d63079b81c6e77e0749c1920076801d6e00cb764042c45001f3207ccc1ef207bcc1f3407bd0be47b9b079c1de41f351340f90a00c1e7b07b8c1c7b07ae41eb7079ac1b3f17d77b73a073a81d610728c1e6677c0b106de01d7e1e60b0078c8207b981d78079901e250b91e7071981d31073f41eea1b2073e829c007cc41f3207bc41ef207ccc1ef32f8079a8af01e7a07adc1ee2071e81eb8077ec1d603b007b945f01e24072882c01dfc078a01e25075cc1af3078ac1e2d0b3066079e01e321616c1e7d06da81b650a0001f3007cc41ef007bc41f3207bc8bdc41ec51907ccc4c83dc1f81e7907b841eb707cd91e5ee41eb52bb079a41c6a074fc1e6a075e81d233f5073d81d7c075a85f41802b81e74081c3e07b901e7c070c41e23066a818f6001f2f07cc01eef07cc41ef12f6071881e68079cc1e7833407b801ce8074f81e69079ed9f41ee3073a41d7c063ec19a9078881d7f074b81cfa07ac81eb0eb64319041d231b81ae1ab0b41f92c007cb41f2e07bb41eee07cbc1eef2f41e9456079ac1f3012f0f407b079d8cc81ebe07cc41eb407ccc1ef317807ac8ae01e66079dc1c6707bd81d2a078e1dbc1eba074f01e7a075dc1c27074cc1d790ab07b841e20401dad070b7f72e1e41070fc1c60073941cfc074dc1d2b7b9071941ce607c941e7e07abc1ca8341d2e076d41d2f0621a91f70ed9658044f8906d07687b72dca41074a86abfac84241075841ce5da4eb2b041907065a43cb1b065b729281079ec1e6a079cadd90c6412200ab95da64a04007b901d287e507aaa57690e811b3da4e72b04b98007b88182317e1a000b742504690007afc1ee02e5079941eeb07bb09078c0197c07a944fc1df72c5941e7006830007bf41efe07af41ebe07afcb906e41e3b07c803fc390207ab81ea407a881ef6079bc5a1c941cab
  | 31 => 0x1001f7d07df81f3d07cf81f7f07cfcd91b3c1f2e073981f2407e8c1f63070bc1e3c07cc41ee807d981c6c4f8068dc1c3010fd958bb6a1ca4106cdccc0be96dc207bc41f6f06fb41a3f06bcc1a3b001f7b07df01f3b07cf01f7d07cf4d881f21073901f2207e841f617e007d901ea65f9070b8be01a686ff438001f7a07dec1f3a07cec1f3c361601eb73254ee07b881ca3301ee307c801f2b07c841f60078e41ea6071a41cb27bb07cb81eb907d8c1f655b507d9ca07bbd1ccdf40369c94107db01eb9141ee507da8f88f841e7a07ac01ea63e307ac92e4314c42015fc079e218e886c12f92e2ed8642904007dd41f7607cd41f3733c1cc801ebe069c01f2607de41f7a07df401d8c84107ca01f7e141f7d2e5066a01f6937707aadfe41eadc5d864a07b618ca412ed2f4267079c819a5001f7107dc81f3107cccb881f2207dd41e3b0c54318041e3d07de01f61001f6f07dc01f2f07cc01f7107cc4cd8d241e3707bd41f2007dcc1ef607dd41f35078e41e2e1c1f23201c6d06ff01f380778c8ac8b08b48b8be81eae4e33ee07ce8e078f0b801f3c07ced8e41f600c543080468727faa28167c079d88e0fd11a367a9da81468c3d962a0658ae86c1001f6907ca81f6b1c1ef007dbc1cfaa1c864106de46c01b78001f6707da01f2707ca01f6907ca4cb85075d01c7907ab81daf072b01bf4071941eb036c078bc1ef807cb41e26076f81dba07c076e41ea02f207d801e78064c81efb07cc0f992076f47901cf1075d81ea10799c1933078e932320b122396da74a047885e403724c810e90e7078fd50608c207906b001f6407d941f6607c98207ab41f6807da81bf6673068841eb0068881ac007d8c1f6407c8c1f2407d941f2532a07d985944a82c4807ab01e2b07bd01f67078b01f6907ca41ee82ee079f12dc19a2073b41e31079b9dac1d725eb076b4f881d21076bc3850801f3b081ef706a8c1d64071d41e3607ad41db0428075b81db3071c4bfc19694ef001f6207d8c1f2207c8c1f24329738079fcbb419a10b607ba01ef307d981e2b07ba41f2807cec1e7322107bd81e20078c01ea107cac1e6d06eed09c1e235ea070f0bd46841e353e13ff1ff076bc1d6d075841aa2066e81d74076841cb6075f41da20a4eda6219041da2064a30f614a81420081c6e0788c19263240b94f6001f3f07d801eff07c84c98ad8b84036a19012b7079ec1ea707bbc1f24079dc1ef2079a41d6d078c53d36179d2c1001f3c07cf41efc07bf41efe3231f80652de8c1f3f13e12307bb41f60078941ee3079b41ee1078a837a5764ca72109056b01ce97a5078bc2ac5b41ea20769c1ebe16b0b906dbc1eef0ac0ad001f3a07cec1efa07bec1f3c07bf0c841ea307b801eeb07cf81e2307b841f6007c801df81a5077e41f23077ec1f3d13c
  | 32 => 0x41c96081f2907aa01f7107f901fe507f981fa6079fc1cf207c9c1d2527c07dd01eeb07be41d6a07b81c801cf756c067cc19f407fa41fea07fa01f2c062981c3147d36b075f8007efc1fe007dfc1fa007f841fa13a607d071541f283e407a9c1f7007f901f6607f941fa5071c41e7e073c41e2607c981d2407dcc1ca107ea01cf7069f01e3207be1bfc2d81ebf07be41d6907bac1e7150c07fa41fe8067cc5077dc187106fb48ec1a7d2aa07ec88f3ae18ca4123c6baeba7329049981e26061ec1c646bceb7310904007eec1fbc07dec1f7c07ef41f7d3a20793ef44807c90f801f6c07d881fe107e841c6d078ec1e220748029d0c60107db81c7c076dc1cf2edb8729041ef26ed22d07f8c1d734a223736423613b2a4061dc7b0ef01e2207181bc7b72c8241863cb2b0610f2cac16b300c8645041f21001fb407ed41f7407dd41fb607dd8dec1c8010c85013b8079ec1f3a07ee41f79071941e72065243071d41f7c07af81ca207be81f284a16f3078981b32074f42a8cf81e65061941de722773b077908c41f83a41fc2ac1bb69facac1001fb107ec81f7107dc81fb307dcc1bc18c707be81e7907ed41f3807edc1f77079c01fb90738c1ef8073d81ebc07bf41e2407ba900a807ac499fae190a41101de895c874a05cdfb721ca41132061b02d4007eb41fae07db41faf07dbcdd01ac1bbb0c8a4ec81fb307dcc1e6c07bd01cf227807ae01ee622a22b6a9221236061fc186b001fac07eb41fae07db81ea407a941eba07ec81f7207ae41eb7001fab07eb01f6b07db01fad07db41a5d2c1ef407cf01f3207ec49806ec1c6d074e01f70081cf611007adc1ee507bf01ee407bc0007ea81f6b07eb01a01bae07cc41fb006eebaa1c82411f1001fa807ea41f6807da41faa07da82201f3907cbc1fae07db81f3c23d07acc1f7607a841ea007ad81eb5001fa707ea01f6707da01fa907da4db819591c1ef007cb41f3807eac1fac07cb81fad07db41c3907cec1c41c691f223c07dc01c7607dc9fa41f7407bf01f7a0c1f7b07ebcbd81fb12b007ec09c419bb0d96318041f7b2713661e506ed079c31ee1be07a981ebf001fa507e981f6507d981fa707d9cdb018c1eee07cac1f2c07eac1f6b07bc41d3206f0719c7c08e81f6e4ea073c01f70281f721bc07dd8322106ecc9c079bfaa1ca411ec1bc07a901ebd001fa307e901eba079afaa190a41238001fa107e881f6107d881fa307d8cda1f23d23f4c1f3207ca01fa707d9c1c3307980507cd41f6a07ab01c704fc06f881f6f07db81f24079e81e79441b6633443e08cb13d51e81ead07ab81eaf001fa007e841f6007d841fa207d88d9de06bfd1a4fe41f3107c9c1fa607d981e3006db41b3b141eab068e8187107ab45cc032a198107ab41b680ca6538041eaa
  | 33 => 0x4007fe01ff907ee01fb907fe81fba3bf0b654b081f6107b801fa907ff01ee107dfc1ffe07adc1fae07eecad15cc1eb6073d81da2074b01d3d07ae41fb607cc41eaf076bc1ea007eb41cb5001ff707fe01fb707ee01ff907ee4ef82d5428207d801fa807fec1ee007ff4192e07eb41fba064bcacc1cf007de81ee5073d41be906ddc1be507ed4307ab81bf307ecc1c7e06fdc1bea67f07bec1ca0079fc187c068d91c0007fd81ff707ed81fb707fe01fb84c1fe407e9c1f7d07ff01fbc07ee41fbf06fc01faf081fab43806f950e41ca0001ff507fd81fb507ed81ff707edcef02cd2201fba07cf0261d860107de81fa507fe01f7b07fe81fba07af81881faa2b02b206fa90c01a7b07ef41cf237f07ccc1fb23f707efc1ee036507b841fe13300c541080432590601577381bf5a873109050a401d8c441fcba209041fe407f8c007fb81fef07eb81faf07fc01fb02c4081f7407dfc1f7507fd01fb407ec41f3507ef01fa723907edc2e10c50c01fa30c1ea923606ff8007fb41fee07eb41fae07fbc1faf0ab28307df81f7407fcc192407e8c1fb007ddc1fb207cd01f70073ad8ec7e82dc7f41bbb07eac8e81be907dac1bee067f41bec3e2079b88d41bebea8732904007fac1fec07eac1fac07fb41fad3b20a9201e6b101f343f007df01fef07ad01f7207fc41eaa07e841fae0648c19f807aa41cad2a0073a41eac72b073fc1d3007ea41ea206da81f24079ccdd81da207e81a94f3eeedcb3290499c5b0ad418a81fd864cb3b041be506fac1bec001fe807fa41fa807ea41fea07ea8ebc29857c1f313ed07de41fec07ac41f6f07fb81ea7581f7e07eac7e01ea606e8c1ce6073e81f2f073f01d2d07aa4dcc1fa606fe0607c841e7f4e11c9945a81d7f079c112b3062981f7d1fb00c8764041be3873cb2b04010c4081071b1a8c007f901fe507e901fa507f981fa63ab0a207668407cb4fa41eac07dd41fe807dac1fea07ea81c7607a8c1cb3073d81f2b074a41e6a06dffae9c82416f107ddc1fac06fcc1efc0ae36e260075b61cac82c10ae4bb2ad27e2c1f47d45901f3707ae818a007fa83a41f2e001fe107f881fa107f8c1fa33a807f0735c3081f2a07aa41fe707e9c1c7307a801cb0073cc186507ca01d2627d06fd01f3607ea81eec07be81d6b07b85c841cf8066f55b41c3e066fc18a747e76536d372061cdaac007f801fe107e801fe207e88e9c1f81fb3
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 34 500 34 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 34 500 34 CC8.checked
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
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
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
