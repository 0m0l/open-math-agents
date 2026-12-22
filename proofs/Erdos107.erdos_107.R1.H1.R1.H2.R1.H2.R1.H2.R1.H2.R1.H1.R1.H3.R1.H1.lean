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
   [(567, true)],
   [(1931, true)]]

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
  | 0 => 0x11281720dc7328042950ca01731c80b069771d2810ab743c81b040122215430a07e1d0c241005432405d0f202c1edcf87b04015084810dc7428061d084241004fc5845883ce96e5d28100ba973043b6e960165a974a06eb61da810eba65804013813913a13b0f213c13d0a60a74328042dc3210ca01ba7c84b042d83d03d41f032e1da011610fb00cb843045943725da010a20ae0a65208065d7212c10a80a97528065cf206c107d527310a050c7202c1f843109043710ca01edcf84b04012812912a12b0e212c12d0610c2a02a44bc3a43ac4cc3b1c162302a82b03c02b42b821d0ca010610ae06a07b0b70ba0049849c4a04a42fc3804adf0a612d0e71301310ea282a02a44d03b82ac2b040ae0f50f70b406a0b80b70c2cd913713613c3858656e0ca810b00bd0b4004904944a140a52c2ac2e82e001231241251261271286c1e44a438c3903984b04b8a2c2a594201131313657320a043d0c13246e5b20ec130dfc83209043ce5ae0ca810f30f90f6003f43f83fc4802dc484489b00b8736041f41c848848c2f02f42fc49c381b07e0e40a20a300b9733041cc1ac1a4f0b10db96580402a5950196b732a046243ce5ae1d28195b874a043a449c6fc8731907f21cc2410e80ec0e9003cc3d03d43dc021d0d4107a4ae721da810b20b41220a95428044a2552e0ec112a41949cc6c14000ed0ee0ef0f00f20db6528043df6fa1da81125fe87439059661d281003a03a43a83ac2883b03b419419c1a1d069783bc2a42ac3cc2b01a81b04881b81b42c01bc025950c10fd30398a071077781ec03210d410b30797ae5f212c1b95c84b0587927436dcca010f0edbf87b043d3e1d0c64174150c42016fe1cc4241002f82fc3803841dc1e3fb720e410b843280429c021d91010076541042a65ee0ca81fc87549040321d1417c261d4a01fc8431907f210c24109743280549d0c681a97b84b04194842010a972180485d0c281002b42b82bc2c02c42c8d00fedc504d0987328042d42d82a920780b90e507a0e1643b2e5a016de7c2a5cca010db952806ea721ec1529731a042cc299486010b70029029429829dd782a02a596dcca8165b874a0400000fc100987620429c18418c2a8193fb6e6241657432a040150c8010abfedb83907fb6e12410630db976807f21d0e4165b832a05952e0ec1062066fe83219042550ca01b74c83b07fb720641064db7e83b06a56e12c1b73c81b06dcf202c11c2a54ca01b97c83b06e5720ec1659732a0402e59401001a41a81ac1b000001fc1000008f041ac1b0032ea541076098731806596dd2c10edcba8043261da01068098764804261d96010a9876805951ccac10680690db87680402a594810da965807fb726241068edbfc8b07fb6a62410dc965807f20c86410eda658040321cd41a6db74a043721da010a6432807fb720241964c83b042a590a01642731b0415084201f83210904c87202c1621730b072dfe0ec1edcf83b042a588601edfcb9a065b70ca810ed9658040000000f04000007c1000004f04000017c1000009f0400002bc10987628042e61da01fecba990401d8c84100b876206a6e1da81fecb98904372e9a010dcb768042a58ca010dcb96804372e5601a65b84b07fb2dce41fecb7190402e58cc1965b84b0402a5958195b732a07fb2d8e410a96528042a5486010dcb6580594adc6c1
  | 1 => 0x127c69b1f4feba98905d1690f30eda968043120a6b432a043f0a2a006d78714026d26e270227549cc8bd89d0c6810084313042610ca01fed984906a63712c10ed9628041998a60c68100cb43106a62d0ec10098c9909947f499c9a2597712c11b826806107087c432a07fb71ce41a6b872a065b71d6810ef75c432a0589d4c6811a7875c43b04023a23b23c23d1f423e23f17e0d98768047e87ec7f098c9903ee1da010eb87680489aea7722c11352700a965180403fae1c117e1b712d4321d0c6411bb0edb768043dffae10e41ed9fc8b048b8a225c874219047657420a059063842c30b061d30c6c1a5b842a05949d06c10a5008a48a88b078c8b88bc7a88d02a86b07f2dd370ec17029019828c022722822a1e022c008764604021d0cc1c832109045a01d88bc03210c411f2fedc4390721d0c2412e1d370ec10ed87680451fa075076c8721090520087427047c0021908c1006d25b60ca81ed8fc3b047dbf0c84241007dc7e07e86c07ec7f3fb70c241edc3219045ac7ec6d88821d30cac100c87330595d0868100c7303050870c2c11e896dc42a047a801ee1ef1f11f31ec1af1f9964dc3b0489ffb70c6410ff00c73130401ea1eb1ec1ed1a41ee1ef245a81b05806a47c06ac6b47cc7d07d47e05b46dc1b86c47e45dc6e41cc5e06ec1d520a807e181fc2950820100a542404d06f0631b20fb963c81b046e41f46e9098c42810079479879c7a05fc7a47a935160681661a81f01b20b41ba0f50710a713d17b606bc6a82a86c451b71b51c1f5d0b206c1526431a05f7801e21e31e517b17c1e61e70601620640651631381a11a31ec1ed1f01651af1a916f1b10f20b106b1b306e06d1b920a13a1780a0546b069c1d829c6b81e06a5b964a046cc6c69b65d281a6dc74a07b67e1ec107b1bc546e46ed31b81b4006f46f86fc7805dc7847881c85f45f86807a001950cc1206b86c06bc01bb1bd1bf16f07d0b9742804b17d181ec01b91ba1bb1bc1731bd28032ea44118513917ba97c83b0429818c1e42a5d0a010a54218055006d06d46dc5b45b86e06e44b05a82dd0ca010d8732804361d8a010d8765804261d86011baba9d87b045e01a43b803e1cd41072283bc38071a396c832a0469c01d88441216430a07e1c8424117b0087425045ec90069c6a06a46ac29484201167169a5b742a045e850069069469869c4f46a06a400c840c10643108046a058c5946b45dc5d3e1d08641174007642104017f1a01a11a21391a31a40ff00edba6043fc3d04f46a41ac5ac03260cc116400a9760046d85ac1ac3ae9da01654983b045affb72124100edc8504498d061066965c84b07fb61ce41974c83b0437258a01583b03b8684698029949010ef00a652204b0eda5280429884201629731a042342c42bc2c00
  | 2 => 0x132d3352232e727e22c2a822d088b843362f23331f72ad2f12f32f42f52f62f72f82f900be8becad0bf8bfc9e89ec9c0ae4aecc90ca0b9cb849f4ba47a4a9c68caa0bac6947b4aac59e96dcca811b71a91ac00be0be4be8becac8bf0bf48f8ae4aecc8c8acbb45c85ccbb06d85d0bac4d6592e0ec11392e700bd8bdcbe0be4ac0be8bec8e82f5a489dc9b02f8adcae0ae4c80c842fc380b9438429cbac38c9803a07bc5e4395c1bb0a82930af0b517d0ad0e6328143909f83bc8dc39c5cb21cc424107e0af170974dc3b0489c4fc68aa5f70ec11a41a500bc8bccbd0ab0bd8981b2730ba2f82b22b32b423926a2750ab1a01e20a91a30a723e5438c1ec1f079079949d0c281973dc1b0610f042c1fedc1090402ed2ee2ef2f02a72f12f20ec6bfb7106412302322622f22ad2ae2332af0ea2bb06c2700087431061cf106c10aa06c0ac06e17b0c1a160b0853c41b042b802e82e92a22ed0ac2a422c2680e62a92f22b72f6758432a049a83d41a121b70a81bb0aa831c40b041e802e52e62e72e827e27f2e92ea1630e22290ac22b24a98a9c8b0aa0bc02b8ad02c01d81949a42c88bc19c6f81a45a0b3c1dcca98dc3b04c16b659832a048fc5f438c50e20e10a907a061ba9840905485d02c100874030402bf2e02e127922d2600a727f2a1226201e01db210c424122b22d0af1b006706800af4af8afcb809d89dcb84b883a03c83a488429088c8f88cc2949f89fc890a80ba02980320c4c12ab0a70ea06d709802a43b1e1b506013f0edba68041b5a14c00a7651048a08f429d4ca0123555722207f0aa0b8062a97dc4b041886a802b72b82b92ba2712bc2e9a6b875a049e0b842809e82988f00321d54106606c13806706e0b4fedc409041d01ea14f102c109872180485d4c28100ac0ac4ac8accad42c02b21d31cec10bc1f51f92702711f62b9079581fc2fc02e9d981a75b84b04afc82290a75218054875c32b041ff2108424109875180545d082810b70a651080402a62a72a82ab160521730b049947b321d50e410b875280402a22a32a42a523c2a62a72221e81ec0772231f806a2632641e92652ac06c2b00b00087541048949d8032dcdc1ba985490610b0c6c10985328040214c4c168c078874c43b0488eea610e4106a07906b659842a04aac3b65da01485a049a5d7712c1128629841a058a5d0681841c30b06ea5d0e41527410a04590027127227327422b276232233
  | 3 => 0x113032932a37333713360bac2b892f0083e84e42942984d0d98588036736836936a32032136b36c1721732ad2b117460af44bcca0ca4ab8dc4dc971750f91361771852448042e3007652304ba42f0bb82f84dc20ee13236417000d94d982f04e4c985d02f82fc03663690af242e8b3003633643653662fd3673681620b02a93243252aa3260e91230e32e72e60b20e52bf0e70ae0af1290b10b300d88d8cd90d94becbf0d98d9caa0ab07802f82f4c8cc90aa4c94380588388b982b82903905842bc3984884a02c02c42c8036136236336436536648a94b884a4c84c88c8caa0c90dacdb1133012c3361300a722600edba404f0f21322aa2c1d03fedd7712c10f820ac0306e1ed22f2e71f01300e80f90e91f10ea085a85d03b04d03b83ac8c43b4006c06b1a900cfcd882a2997712c1c875219043b698a01a6b752a0403383392f233d07421080480bf2f83611c2e8ae89a84985b06c84c06cc03363373392f033b1cbdcd80d846235370125657210a04ae09a06c06c696e1ca8112d872c31b045a0033233333433533633726a3c32f32f533d36c16b00fedb504990a1ac00cc0cc4cc8cccba8cd0cd542b02ef2f12f22f333b0f92682f70e10fd36a2382f52fa2292611f824223b3098cd84c806ad1169274343ec7d4032f3303313322e93333342672c62a50f73352ef2f02f12f233833a2ff273008731304cf4bf43e41cc8e9a1f31630ff2ccb0598588c85909cc2c1168873c10b0658f706c178032a32b32c32d32e32f2aa2622a02e93302eb2ed3333352f72f13392f930bd0ae0becd96c874a0458c62fc16116426b1bf1e71bd00ca0ca4b84cb0698227e509a8bdc798be46f06f8032732832932a2e132b32c2e323f0987428069ae1d2812a50ed2e42e52e62e72e833022d2f52ec2362ef230336189a4bd03c04cc7a839a96e1d2811702f8421730b071d0842412f522f96dc74a043c8bfc03203212bc1642f22edbac876a048bc372e960113e00bf4bf8bfcc80ad8adcc84c88827d2733232be2bf2e03273280e61ea32b2ea0ae0ea00cb83304bac7d4690aa8bb45fc4cc7aaeb72e68132c32b0611e0331
  | 4 => 0x137f3a12a127f22a00ef4ef8f80dd8f84928833206733e33337c3e337f2c036ea5411a73a93a32c036ea4413ac3352aa30e90ec8ccce9e5cf202c13b20ba6218069b20ca81a6dc32a04eb4ec403b63b73b83b93703ba28cac180cdccb0dd4dd8ddcde0de41b032e996010dba65804e84decea4cdc032ea4c132d17e2a223ffeca98904ca836a5da0133f1fc0eca65804a8cde47b4e90df02e990a01a6c874a047c08b89b003ad3ae3b13b232d5cc8cedcde84802bc20b00c1f029003ac3ad3663b058c88db4de4cbcdec8d0df4ce89d403ab3ac3ad3653b02ba32b542bccb0da8ed4de01ecdc88bcee42b49e8ce00372e9010ad108d83729960106a34c20226c23e1ed23037300ea0ea4ea8d88eb0eb4d901a07d8ca02b0bb8690d9cda4dac9d4dd41e0b8cdbcdf42b4ddc2a8537c3360ab00dcba204ae81a0888dcc88c2c079296e58a813b61e833a00a6424048dc8d803a43a63a73a92320dcb878049c4eb88d0ef4ee48b4ecc8c0cdc8d403a23a33a43a53a63a7260edc7439041845f4c84c88d80d88d90eaceb09b8af0ebcda0dd8298cb89c08847ec8b69b1d0a811eb2b3231a97b83b04ee48c48a48b0037e37f3a22f40aa2e036d23c36f23223400df4df8dfccdce88ab02ccbf41b8733c3a736a3ab06d36436c32a32b2261502322beba5d84b0401d0c4c12bb2330e10a2239232a65b74b048a48a8037937a37b37c37d37e1be33837f33a33c3a23a42661fd3a807e220a54b83b04d886c06c8da86ccdac037737837937a33033137b37c2bb1c1a0bb44fccdcce0ce4ce8e84e88d985881a82b8a8c19c28c6942f48f18ba98319042ec2ac59c5941a07d04a06ac4bcb80dac4b45a03007642304290da058c5b8ad87d07c47f07c06a003743763793a6ba6543904ad09832e10c64100dc4dc8dccdd0cacdd4dd912b50623313323332b833437c33536013c0612f50b7481a848c3c460f33a30bc0f500db843044129875dc4b044985c7fb610e4100db8c9c5b02e82e44cc4b42ec2f02f4036c36d36e36f3253263703711ea14ac02a0cb4cb8cbcddce982e994a012e70da652804ce44d5a0b12ee00da96404acca0b10c2987c088c5a42ac5a04bc59c39c4802a42a02a8036836936b32132236d2ac0a4165
  | 5 => 0x1973b80b048a804ad4ae4af4664674b20be2fb32b0bf42e46c4b446d46e3f44b746b00dcb9705951d0ec127a3654c988f0b92cfe870b97528044f42eb725d52410b40ec9768043fb2ea01ec9fd8b0404a54a64a7cb7d84b05190fac32dd4a01b75d84b0404a14a243b212a32e7612c1dcb9809042e50ca0107a012810dc2f0fae5d6e0ec13ecb97d84b04db7610c42413e9011e51e91ed1f00261d18147f43843a3bf0098742049a98ed4b046d47d92447e14009852204a011d11d51d91dd0b91e11e5736e0a53f547a47b4344353bb43747f438361cba6549052946f84847ccfdc5e10c4fe772e10a410b1dcb8409040210c8012271aa1b1dcb984905885d02c107c4693b63710097520041fcf9032e54a01db97549072e3b52c109753280425d48601753840b04c85486102c1fed4309061d750ec1b95d43b049948654c281fed85490432e48601b9d852a04043e43f4613f73f846306044eb0ca01bcefd1950808a1088b8c03b72d8100edb8707fb6e02413e03bdedba98904f83b2ea6241321b80b04efc36e9da0137c3a700cba620402e5d1410e86c294cca9d84b0523fd06906a943b80b04e98329c8601a7db32a069ee0ca81edbf83b05094042e42f4304313e73e843300ba96704f17378aacbdceb8fb4fb8fbcdd0be9f2b23b04b6ea602411310721e33f5367062a65c84b04c0edca6804bdb72ea6241ba9c84b04ab83b72da01701a6d97212c1431980b042e02d948601ca7d84b069d7612c13710ca75280404204214233b93ba42536e2ea00ba965043b2e9a0137f4253e02ebdba974904a8b6ea612410ca97680432e9da011b1ba7d84b042b003610d41ca9ed8b072e7b62c1d832109043fb29a010cb976804cefb2ff62c1364fd8430904d9003f03f13f23f33a93aa3f43f537007a34384dc4d98ebcec0ec4ec8cdcfe8fecaf4ed4380ef4edc9d46fcefcafc9e09e4f84df8b84aecaf89ec28d0990890803b6e5a011352385498aea7612c100ca97704ed8accafc2a50ca010eda768049dc8e4180dbadf725281943c81b0650f202c13373393bf33b0ba7218069f20ca81a7dc32a04eecefc03e43e53e63e737d37e3e83e93c810d901b82d4ce8fa8e94fb8fbcac4d9dd94842413f10b33b03fa0e80f93fe3b20e500b843504ecdc3b90a33ae0cfccfc8fe8af8fe0dd0ee0ee8eecef0ef4ef8efcf8003e13e23e33e43e53e607733d301ac2c8cdce80facfb02c4eb89944d0fec2e8ec162683b227a00f80f84f8cde4de8f90f948a42c48f8d801a818cd84cd8dfce84e88fa8fac2c0fb8eb4e9cd8c2e47dcdb4ebc388abeea7b62c13b00e226b26a3b6088b0dd49f4ea4380ebc8808848889f0ef48d8ee88d0ef0ed4ee403be3bf3e03e2372228229
  | 6 => 0x15332603af1c98432d90a01008730306d9360ec10ab014fd5815855893e558d590d853ed3813f95993fd4814895a85b45a83b2e96010b8161191d88e48ec8e8ea94b9d908424123b530fd873090772590e410b60ec965804053953a53b53c53dfd8743904ff12e53dd3e53ec2cc2c7725d0e413fa3a23a3d87421904053553653753853a4f656046856f46d3bcd87430904fb805335345355364ed53753842d4a13fd0a1078385912d13cd3d13d51e93d94f8bf13dd080acc025d91810a84b54b63b7009654104fad5ac61e407dfb84309045c8e4a04e05663b60684e32a4589e17fdc830904fec3f72ea010a2dcb830904052c52d52e52f4e65312e34710085433044f11c52b14c54c93b51c94d93bcfe1026a00cb845052c00150c8812ab4e726a0e4dcb4309042e82ec9a02d04d948ca982f65ad0ca8113947e0bd0be0bf0e30e10e50e40e63290e80e70e90149949d4a14a52fd3814ac60744a752d4e64e74e846d5314ea3234a94a212300652120445200fd42808af11a82dc4a92ac4cc9ac4dc2ec9c02f88fc05245265291630694e85361b70ef00edb85044909a405225235245254bb4bc4700671334a35294e4103f034e00fd1870b068ae4812b1b524a1644752cc27147434e3d04524d45405215225235244ba4bb52646f066544c92894a138938d3952fc3b72e6010fa00edcb205288036e0cc1cba9749072ea612414780f950acc2a83dea7b722811aedc843090403720dc113b46cdc32109043fae9a0126646900fecb406e5f0cac1fec8439043ae5da010ec876807ae7f62c1c87d32b0403f60d41fd321090404ed4ee4ef4f04a64a74f243b491b8cfd3d12b52b92bd0d13dd3e12c4ee91c11cb2e350ec146838a8c1f83c43e88c88dc898296ea5d52410a100b9753043aa5da010fbdcb7549041cc3b2dda010a3cb8ed3b0585d0c281218430a07fb4c86410a96108072e34cac196b821a0404bf4e04e14e24e41724604a13ac0b7dcb8439050b93c03902a43843a3fb2e0e410ea012f12f52f92fd1d51d93843610ca013b54293a5243b10f11ed1f11f50893991fc0361d1412b7410f4cfc5acaf10a803b7210112900dc8430403720cc14a0fed8309043b00210c0c10b442836f4310b24e70ab0b00ac0af0b30ad0a40cba758042942f10e47e804b34b44b54b646d4b74b80604214344294ba4744764be4773a04ea1fa4a04364371b84661fb4ed42f0ea6528045a02994ca0100ea964046ca596e0ec10c1d50c50d50d8ffd44273a1
  | 7 => 0x578d8b58ba9721d28100cba52051d8361d92012374f10ea4e70f406b5e46314f32af47a1695f91402ea5dc1152fd1c0365d0a010ad2a6467716e9062232e5d1ed7fc06236246256265bc5bd6276280ab2344ee0654ed5a45796295e45e55e662e5e74f0166974b83b041991d97dd3851b9acb9d87b04a5792272714e70645275ea557b471f31e71ea174a6db32a057e17ec329886014873a9725d2812f25f60ec14600edc968057e929805fb5fc5ff620caedb9a055c18909ade3e9cad876a041e083805f85f95fb5b25fc5fd27a0a42295ae56e6226230c973280432a596014fe0cb965805946900dc97105062fb9d876a050d83b7296015f00cf843b6e5601070629185017c17c57cd6a57d17d47888851895997ed6d0036e0dc11b34631b50f152e1b852d96db32a072df60ec15e8a5cb74a0518802dd0941721b80b0405e95eb5ec5a25ed5ee583594860156443743c1f965da74a057c96ad2b46f57e7b6be1ec11bd32c378ca9d87b046ac6dd972a52811ada9db32a06a52e0ec10ca9218048650c2810178178978c892e5f60ec153453600d8735050c005bc5bd5be5bf5755e05e10b97328051fc7b02a50e54f14c578979861e15795621e92f153d1e213013d06a06b731980b041f09b41d931a53202261b11e24a057f61184447406206b06c3b2a760ec11d96a4ca811405b75b85b95ba5bc4781bb0a53b35385e200a9762049a55ec6f50f46f91c1969d0a810c6521805972e92811c50fe61d260c281bad842a04869d02811c0bad832a043144016b56b959968dfba4d83b041e94b5f21a430a04cd032e88601060bad932a0405a85a95aa5ab5ad0763a4554a56bd6c96cd1d43ac1991bd4bc6d8bed6e94a84a9746d1178949032d94a0142e65b974a051804016956994f96a9007300fed83041b54956a96ad6b9094fac189252b1b20635261264cdcd4743980b04a115579b74d83b05565b742a04ca9e5c18983f86405a15a42be06e4f600b965204ad5c2320c3a8182db60ca813f558057d57e5a1421830b053c968adb610a816d3573015e95ed5f54cd5fc29d0860153a5a4466a74b83b04e9f2e0c86413632b5015d95dd5e14bd4c15e801d0c901ed87439050d53d55ed4d54dd23e01a200b9764053e90d8ecc3d772e60e414f4321980b05d260ca81ed83219055965d360ec1cb9d83b04bd996e4ca81ed9f83b048b6d932a0432d88601006421205886602c100964250405655665675684ff56956a47d2604e41764bb52552652857052a0edb65805488fbc6c32f61da8142a23f428
  | 8 => 0x10b51e44f24b5651730b06dd34cac10a95108042e256dc8681cb7d32b0406a06a16a26a36a46a52b116e4f25f66a66a76606616636ab46a6643b662226507162526633352b07f1e913e102ad69d68d9ed3d99e13dc2dc5807ccea87ad7e19cc2f14845902bc2d93b2972d92810b464b732a042c8067d67e67f6a0a9b832a05a8c02e60cc13b95225355f70e85612712720b70bb0b80bc0ba019e99ed9f19f58d19f99fc5a02fcaad7c1a858ed8f1a958f959c1901d98e0ec019c1ac4e911bd62652fdc8730906ea60c24116c6281d48c78c1e0b188f829c7ac02e600c15ef0b30ca95280432a592010a0521980b041a0ec94bc2b59019cd9d19d58b59dd9e17a58d18dc2dc1801908e54a01941881b02a14b829d6c96c4067267367467562c6766774740c8732804321d960169d63267b53d13d1355255a836d06907b13327a27f0feca5804066e66f6706716276726734ec13c0b327f62c5e462f53b06a0b0142c8e90ed14cc1b86c49dda80dad7f8d08ab0eb1aa41e95a81f01f8066d66e66f6706716725e90ca6528057899dc2c1a981d1a881ec9fa972e52812cd22030066a66b66c66d62362466e66f1fb0083215051980210c88163e2740aa2794e61365be62962a62b6735351f7dcb831904bc96889c02ac1992ec3c1d97212c1066edf876a043b71da015112d7c19f83b594a0157b679221d0c42412743a8b95d84b059cc7d96f54814a50c681521b94d83b04025d08810cb942804063c63e66157b65db74a057fca221018e98ed8f98fc4a031198198d7f97c00194c98107c1ac1ab1ff26b018e18e58e98ed7c98f18f49a449801d0c0c15ad5f85f96625fb4ab07b109d57f57f14fc18974ec620672063623081941816bd4f46a81ac7f5d018d98dd8e18e57c18e98eccc499c8a98f17dd984ffd0ca1d360ec14354b676543090449418959189d3a59a99984d4cf9f62408191a66c068018cd8e15c97dd8847e5d0ee02c1018c58c98cd8d17a97ad8d58d83fc9881ccf4fc5a75f15f363c5f54fe405d01d43d48a40372e1c115062300dc8730434f018507b6da78ce5d5ff4a600a6541058a54dc18942201f4187dc062e62f63256553764062c62e62f6310646374e66664b3018ad8b98c1965d0a8147506663554062962c
  | 9 => 0x15a8ba9c83b04488598485ba4417b1b04a61b3a6d932a04d906d95cc6de99360ec136d01be9bec3f6d725d2816bb1280fecb5804480d9cda406f76f86f96fa6fb6fc30ca07944f01f9c66d6b76b963e6bb5e46b542d0f363162f0e80ae23a1e047706707872d4f90f74792263293aa409802dc1ec32e546012ab1ea06b2a2b97d32b054860c2c109c996e90e959c06f36f46f56f756256462b1b366f6b60ea659872a04fc1d0a0c2c106c53d659721a04329946014690f7519420a043f6e534cac10a301bb1bb5bb9bbdbc1bc43f61da011682fc1b913007241985aad8c92d12d5abd6e1aa508439cd62300fdb8704abc2ec2848b48c5a7201f96610fdb96804be36e5d0e41206f1d1a8642fc25d0860166a6e10a810dbe198968118b61d50e4146301b91b95b9d0a8abda9b6ea60e412f0219830a04bb048806e16e26e36e467a6e506653f6376e86a3d873109041986b0ff98f04b5bc8aacbb4ba84803f44843fc06bf6e06e16e36e4dcb9739057d99525cec16e45aa6734b91aa5772e82206392e06ef01af1af5af9afd9d9b81b8542ed1aa12106363267b6e367c67d67f6e74a66a067a0b85675e42a10ad073117b55c54a148431a009abcb5ee3e60ec0e82312e71a22361a323701aedaf1af9afdb80ed98c59e9b899edb98ee45fc18dab82bceccb986888d48d806bb6be1a36303b517f3b801ae5ae9af1af870edb878054a9af9afdb8c53610a95e03b55721a121bcd6d03a08b432322e30e45bb6b352e52fd87210904f854c1aa94e006b66b76b966f6bb1e56756e15a32312e517d0ecb958057953d45ed4b1ac14a89307a006b46b56b76b86b91770ae62a6ba6bb6766bf5a12bf0bf0e02be5b70666af2e36ac17901acdad1ad9ae026756be5a03b00be0ad1762bd0651f701ac9acdad5add2b97847e45ed9c5ae1ae59cdaf51f19d95fc7d51f89dc28c69b721d0e411711e06a919ab21d34cac14bfd842109065ae10a812e00ba2232b9c96d32b0489c5d08a006ac6656b11bfed32109055e0798ec0897b23f4ec101aa5aadab1989ab5ab93e12ad3e8ae85dd06670ee66c6b36b466d5763bf0a50a96e366e5b10b44751ec0600b52e7282ddb911e02e42c059569656e10a812f91ab17c4ac0b000ed835044b059dc860c2c1
  | 10 => 0x5a89ad9ddd1bd7f9d3f5729831a05121d0a0c6c15ecc97d84b069725ca81b6c972a046b42d8842011a55383eeb5c962a04fac294077b77c3ee06a73d3ec0a43ea01de9deddf1df5cd1df8f990c1988f9c02e995013aa69bbddfdce5ce9cedcf1e88dc4f9cd872ea606410783ba786e958c1946f02e98ca0137100dca91046f05a1cfc5e947622dd0a606c1b6c974a041ec1882d50820100b5424041e0c3e46a5642710b04021cc5411b70087103056abfb604241a63d81b04076c76d76f7265bc56e5bd00dba6204edd085cb57b0acc6b76ea606413b83326ed3bc13c5b107000c876205d0e606c15a61255e30b52108071d360ec1b5c742a06971d0a8106d1733b316c3b501d8dd91d99bf1da01b5e3052310c876480519036e372476d0627287273af2266231f272b1a43b45a972e0681e01f55b94eb3aa067a6d832a047ddcdc07607617627636f97647653716e172172272376b417fd6b1cd48ec1a926c23ae32806006156272672552c1f02a872956f13272c4626ba6286b81859019c8bc7c47cdcd93a47d8194ea07e87e47ec073f7607617626f876376436b06945a20dc08b5ad5d95c81c85c89da8cdceb4c9c1801d5585c95c914ad4ecce49c4a9cfc8aabb63f8ec17272711302a71fefe3210905ca50fdadcce1cd402e995816247373a426ebb726810afa6d842a048854f86fc2d4a5696ac1ebc97e32b04180073873973a73b6f273c73d67043306228da5ab9be1be5be99fdbedd8dbf9bf4b16333032053a008754505c808f4cc5c8c4a6eb21d681b6c874a042e950a010b64328044b05884ece90e89cb5c874a042d5086011f542f0ca6428047c1627b01cbdcc1cc5cc9ba1ccdcd1928d807f5a95bb9cd5cd9bc1bc5bc9ce9ba8bddbd03aa596011725b92342363702375f6430fdc8739042d41f5c950a1ca10aee5b0cac15780eb9658050a03fae960123523aebfdc9a07fb21ce4123a00ec985048e87b81ec07267277287296bf72a63e5a44033371f467c6e85222fe2ee1c5a819ffb61d2412ff2e93311f13674633226a13202b346b22f4f023007523223401c91c95c99c9d4998f0cd47c8e09b989b1480bf04141d0edcbf96ad0999f89b4ee8bfd7a8c846896f807237247257266bc6bd7276b95725253341f1340259514163a6a36e426a4383702eacba9809072ea60e41cba9739041bcec86bd0f5698dbd0849a13f1bd4cad6d02d50ca016e7
  | 11 => 0x5ec9ff1ff53cd0a4ad8fb199d9a19a4899de5ee818210608818237bc00cb760059e0a94fbc6fcbe86d1fa87d8484da6996e0ec10b15201ec7bc7e62257bf0b37e26717296340a71b5736182a5482010d0734743b81b05f8807f37f82237fd95b742a057849c407f17f27f47f57f6526310a05fd9ec5fe5fedaf5949c42c17fe0a1963b81b0772e0424101fb1fb5fbdfc1fc456f31f83fd0ad63c5ee7019dfcdeb9fd89b9db8bb8ed1accaa5ac56ecaa87b0db81883d8d26b23208a6af66d6680a52ab6672ad62a01fadfb1fb5e95fbda81d85fc5eadeb1eb9fd18c189188c32d8ca012ab6652a96fd07a07b23107c62507db63d81b0407e87e97ea7eb7a27ec7ed7200e377e3f90a95ea1e306361da56c1fbdea9eb1790ba8cc11edabcec0cc4967200d983304ba861ec66e4696671eb67c43715ec1da7fb6e06417257b276d742b81b05ecc7925cee06c11e77b81f30b51ec01f8df90fd5aa1d91fa8898fc5a99906f01f89f8df9c6e5d8dfa5fb1e98b94784fc1da58764652981b056c1a998f09818f407e07e17e27e37797e47e53f10a162f0f65e277e7617e77a27a46ad4f671d13aecb84390436f74fd7f57ea62e0ec126d1b57633ec0f73f001ef5ef9f81f85f88488fb81f98b18b86e1ded2c1cf9f9dfa1e85aa9ec5bc07a1af1ec18e195cc42814a823fb4c42411e92696e56c6637a5b832a07b2dd0e412fd73e5a81e0b72d31b045aa972dca8101ed9eed9ec6c0f9dde9cec7946d46b007b57b67b800ba96304781aedde5acd89441b47bb776736ecb983904dec7e19e11fe96e5ca814407b17b376b7b57b66205b36223023e20727bb2f97342eb1a34e74b346476f32e26f0dcc08c5cbd11e53807b07b17b27b37b47b54663f063e5b27b77ba7bb2f82ea7ea1a20ab4b266176e26e203b2d96010ecb6280772dd0e4176a00b962205c8ccbb72e6064123a1ab5666321f1226201906fdbb18adcc6811f101ea5ea9eadeb1d8deb5eb97ddebdec1da9db1ecded19d9cb1cb4b8df8d8dcbe4c998e803b6114143b53d53ffed431904ce4af1bf8be407a67a77a87a973f7607aa3a83f243c66e3f35f50bc5a85f71a15f93b706735da1da4aacdf8fd0db829c1b15c41a3f60c8641fed8319054ecdfb2761da811754e1476436
  | 12 => 0x1627b97d43b056b9c85cc6102c100186d061b818273ed061d1890ffc0061b0186d06099ee827ed061cd57ee7f300186b061b01825061bc18707b96b947d7ec061c81875158e9ec13f8f9cfa0fc55edcfc32dcca01478b73d81b042fcfa83f0fb10e604281001867061a01821061b002e1d1011277e7061b4182a733cb842190402e611c1db8431904feb72e106413393f35f90bc00874130772d086413f23753fe00b9423051b5e9cfd00250c8013f23525edb93d41b07fb50424100183b060f41860965b43b041870727dcb431904cc00060e0183b060f0183d7fc0737bd7be3bd7a87b072a07572c001837060e01839060e9fc4183b060f029db6a66394687f906189fedc90ffcce5b99b953b9c9c7b0187156d061b8584bd5ba13bc8fddc5dbd3a8de802a615412b07ff26560186c6e63c34680717bb7e06eb777063776a5db74a05dd00060d01835060d9fb818397b3636060edc858c139c7d0a1ee0b17be6e9775082a88d03b4abc0060dcfa07a54a4c42811f40097431054a50c281009732205d0e042c10cb932804382e4f606c100182b060b14a0c428109831080418303b52b83be001828060a4182a060ac182c6240750e9060fc67a9060bdfa5fad2edce4688294dcc1b850a843a2c7a01f578cadcef50d85856d07add060c2c11eb529410a06e534c6c1001824060941829060adfa1e99ea431aa5bf00182306090182506099ef41827060a10d1e91de57ac182a7e47e57e6060b9f9d4e499dd7a732642c6250731cdccdacfacc95ac46e0183d36c12d6b422b3756ad6aa0c8c88a1ae0fa5e95ea836e58a012212252266b429d91d81d8400608418220608c18247bb06094182616a3242bf0065427046d49e92c41827060a8182b7f322877f7aab65d84b057b8bbc8b86f9ad03b6d8a0127d2331b22323a01fe07526526401ff5ff9ffc18207b706084182206d07866c66e490b9efdf8018287e16ea3e52ff6e453322b060d049de2bb36019cb8c8018337e32287e67e909b888b4891cbdca11b9ac889488c8b08c45fd494183577b67824ae9cc0af82b98ecd1bc01ff1ff5ff9ffc1820060859ad9b19b47dd0b42f4ae9df5efc18250609df80aa8182b3e25cf60273b67c7267ef0dfc1973e77463723863422b17e01fedff1ff5ff9ed5ffc18207397e966b66c1f62b977c7be0609018267bf7eb2a9060a8bf9494e7ee642b81b05fb97731b80b05dc58d08d58c48a05ec07f87f97fb
  | 13 => 0x54c86e14d1fa549d4982e9cca010ba7528053d69cf606c14f61af4f70b50b65208058ac0063e818fb063f418b4063f818ff0b526352b061ec1870064801921062f019257e75ab0b85ed1736b12b31773ff0703fd062e02e92b14a36e5cc64113652bcb8d41b05fec2f41d81e00063dc18f9063e818b1063ec18fc00ba975055e149c1a5be1d9cbc4285da4183d062e419217e300ba871050f418ba42b061e596a1d2812e6062a92b0186e1018b263a064998fc3fc2cdd4e106c10653108040063c418f3063d018ab063d818b512c061dc1861060fc18310fe2ad060c0abcadc0063c018f1063c818f3063d018f51418dcfcbad4841ec1871063dc18b2060dc18fb062d01875061d92d018724b6062d419224b8061dc182a1ed4bb975b84b04187f4e6083060c43dc182e060b40063b818ef063c018a87b47e0062bcbb41871060f4183f0018f0063c4ca55bc9e018a3061a0183e0018ec063b418ee063bc18a50629818f0063c48d5f4fd1ad6ee73d2e7077009876404186c062b41832063d90cc18b07700608c026194811e566a615f50ce997612c157a063ec18ff62f4fb73c1a02274be52f06185ebc5d418b2330253fd6c034e116d4e34e400b652405898186b33437a1400639c18e8063a818ec62a731a0418ec062a018f167b22400a962205a8058a9d360ec1ba7d83b042e9d0a010018e10638818e306390187b06398187d33e76c00a6543055953cdccc0372e8010618018a00628418ea00ba9550432e94a01765a94b05389e8b72a60641dca983904187f00a952205381d81385e8c329d0a01324171060a5fe54a9cc681529831a0729f60ec1fd83109040062cc18b4062d418b6061b418b7062e19a9fe13919610ca81060a018b8061c818747f9062f0187677f3b74b7060e018235e8061c17e14a10c68106081999d8a9ae14a81578ecb854904fa0fa40062b818af062c018b1061a018b2062cc010c41415dbf1bf5abdbf984be060b818b4061bc1870062dc18b877a27a67c581831061c82150ca016637f13f27e41a762e3b1ba98419052c17a8e884918bc186906b5f1794c6102c107200fed4505a36743b63c5f4a9b432a07f90c42413bc4b57385e10a92108059ad0aedd750ec177700b752205089499cd900a96208076e595241627410a043b6e4a0106592b731a072df90ec10f10ecb528058add4681cb5d41b05d46102c162b510a040061e01879061e8187b060c8187d52b08183a060f14a418aa5be46d4ab4744ad001877060c4187c060edff50f5ef0476d146001876061dc1878061e41830061e8187b0e60606e66786e74a77f7060e418a1060e8de1f90d916f5fe5fe818ad5be724062c1d98f98182972762b70b2929032e58a011529d0edfed0c6e02c17b90db432805da7b6fe12c1001871061c81874060ac18753f77e7060cc3a9493b50c4241
  | 14 => 0x1063f16a94892e050638844b94ae062b018e14b7065e04915c018b54b34f0dc9731905bd018b50fb062b40064f0193d064f8193f063d8196006585a56d1c18bd062c81963063f418fe0659dc99f9d5f948559c182456a086062a818bf062b01976062d0197206456e00193b064f0193d064f818f5064fc19601d78418b1063f018fd065981828061cff61cc6417654319048b0d91fb90fd58d8db721cc64163a3313fb2ea567001937064e01939064e818f1064ec193c0f2568348a42062b4193e063e018f9063e81962721063ec8cc3065b818bb4fc0f5062e818ea4a76ee065c418274a67e567643c4a87e8063d53893a43f46c55a418ae0e30e90f17e90ea001936064dc1938064e418f0064e8193b5673018ac064f418f6063dc18f8061f418f906585c8018fa0608df8418ba063ed3ec186ed874319051f018a3190b03cdbb02ad4e90e83d59ec18f36a04e70fd66f0d1ad3b53c86bd3813b03aa58a01062ad0b80064cc1934064d41936063b41937064e018ab0b874180558c82240087654041823062c81937064e018f1063cc1878063d0193c6fb7fe6b122d4696b84bc436670536062d53d9accba86ac18ef6776b54664ee4e36e453f7e24e76f65630a8060d02bcc0b116e0f6680064c01931064c81933063a81935061d419620628018b1064dc18f27fdfd843190548c3ea5da01534466570a9fed8a054dd0dd4f90f50cd0ef7210c641061a148818a353953b00192b064b0192d064b818e406394193072d702d89114f018ac064c818ed064d818ef7a94ef062b418b0166062c596a59281063bd3c818b116d061bc193c3fa4f57b15bd062e9484186b79fc14c13d93de50ee06c153e001928064a4192a064ac192d642cc2063a81933061a418ed5b67af66e266001927064a0192a0638018e1064ac192c270538777729602c85062a0192e063a419327f4627310a05e9030a40e45b76bd2bf17f42b1a0063910ed2e100b83108041828533061f46894dcda00064901925064981927062f81929061a419365aa5351418a50639018e506398186b064bd6dc64f866a7ee3b00629dea54d94b01915a93f018ed4fe53a4ff5232887f80019230649019250649818bd0649c1928772725774502b818a406394192e0639d7d818e87a81a05ae7aa42606190d7e9061ed5cc22818ec064d54e59a431ba062986f000648819230649c18a3064a418e6062904f418a913f0019210648819230649018bb0649419265322018a20638418e3061a0192c00edc86041865064c9e956cfb210c6416654fe1b6
  | 15 => 0x419a132e5ad23d07226e708e59dc193e7662785be56148193a3763d9a48d21cb4c6c10fec768047831d3b4ec1001978065e4197a065ec197c065f418ee065f81939064e8193b0668419a3762061959acae5f0669d4f588ccc9fdc18b9062a9ffcea0b90e8ce9169d689a8b6e58c641329065a8dc5ec9881ebc0065d81977065e01979064c0197a065ec45e22418ec064d4197c065f41937064e4197f0668019a14eb4a55a1066952c13c10e47a887f10c18ae673672066c1eb81966062a59a5d2b7153c50f77258c6410659dec01968001974065d41976065dc19797700628d2850fd0f40372e4c1064c81979065e8197e7f44ee4e8422065990ecad836662b4fec831905fc418b306591fe50e40065c41972065cc1974065d81932065f018a4066adffdfec18220ec962804182200196f065c01971065cc19747eb064c0193243a7a866c00196e065bc1970065c41972065cc18e4065d4192e064bc1930065e4193200ba987056bccf802ea1cc154af01960062901e4193f061ac1834360061d86c55dcfec700196b065b0196d065b81925065bc197006498a0c18e1064ac192c064b419762ac060cc193f66d064f85cb96549041874066908f418ed4702ba001969065a8196b065b01923065b93ddabc18ea064a4192b062c0197447356e7345317ee720091d1fbc18331c18356e7476151e00065a01969065a8196b065b0196d0648c18e9062f8196f064a8197367e530064b51cc18a02b8431477063891e11d4182e4760629000659c1968065a8196b060bc6d06063a0192966926852f091b48e91fd2e09a52d818fd0019660659c1968065a41920065ac6cc1922064e41925064981927062b48e81933dc8754907720c42416e208ad0187c660065f88e819345e0061ddfd5efdbfd6fc8ed1bc8f08f50a88f90ac00658c1964063f418b20649018b40639800658819630659019650659819670628c18b80648c1924065b498dfa4192723506184182a4681a76642c00658419620659018fb0659425725cc0638818b70648d199fb1be168c18291d98c183b062bc18ab465591e519c0065801961065881963063e8196406594357158b0638418b60659c19200648418a70648c196b72a5e6063f9fac18e4525060e818ae0638d2c129c197a060c04995c92d4256b56e293d818a5062c139c1832060d00064fc1960065841962063e419644b9062d818e0063f81966063fc18a60648c3cd3c418336f6443f52e818af4b8060c52dc0064f8193f065801961063e019620658dc56f243062fc18b4063f41965063fc1921065a419227e9
  | 16 => 0x1065a019e45189589d1b15dccfd7e589819a5337063a3b72a6241054320805899ed81ededba75490589989d306e76657b60c8241377074310805ec470640ba0c621080418ed00a7524056c029c84201627278171b65ca81ed97539040067d819f7067e019af066c01b8db019692ba065dc19b7065a0197956c322062c189118ddaf2ffb6681759832a0765f8cac1c6d975a040067c419f2067d019f60696819b3067f003fb71014c3917a03ea596015690630019ee067bc19f0067c419a7066a019f2067cc1990063a0193c065bc1964067d419ae066bc19b0064d419f97b7535432ed873090419706cd9c1a2771dad136376943a5ea065a5ce0aed8430904193f73bd87e32b04abf613f8ec13213220fdba68056c1ed17b43fb6da014f9064e83f21da012f3c84fe3b057d178418c0372d8810615bd0019e40679419e7065f819e971dec19290669818b14e95e9067c49e950feda68043fb71a01eda9849071b6a56810019bf0678019e10678819790678c19e45c18b924193506798197f0668019a10649819ea0668d4983fb72e01422065847067e0b31cf25ae1d68107b35dd019225e24e200db845047067a7b6d0c641edb984905c95db5ddc6e418aa061ac18ae775ed83109040066e019b9066ec19bd401861065e9e89e8d5f430019b7066e019ba065c419bc3c19250c1938065e4197b4b50ab0fedba8042a56e80066d419b6066dc19b8065bc19b9066e8d062bc1936064ac1975065d81977063f018a24fced87319041937ed87549041924a9b875a05cc01c3b610c641768063dbb72e12414a70fedca8045df72a6124176b3395b4064a43e58c0da00066b419ae066bc19b21419b4777061eb2ffb62815b75710fcb968043fb6e6011290019a9066a819ab066b01963066b419ae5ba26a07f27b069102fc192a063fc19af065a4196a065ac18f0773061d818a3063dc19dcf8192c060d17ad5b9ca5c9c183a09865280418367bf61d52410f5065953a819b9063dd6a95c96b56d96d16c400669819a7066a019a9066a819ab196dc99c1f09e01981927063f019ad065a019b1770061cc1f5af018315e8060ac196b56b47670182c062f8196447146f4e9066e019360fcba68056a1bad5c32e7f62c15b3dba7439056c0c3ef5ad063d0cb96a418fedba97390400668419a20668c19a40669419a616b5b22622730610648818f70658819630659019ac76b061b9adc182c5e3066e1599716c062c8193f31390a156bc18b9066dd1b04b418f85b32ba7ec378061c4182f060c9cb41833874d31b0588bb2e0c6414ba1e5063805d76e550e4100197d065f819a00668819385ae23e07326f064e4193d064f8193f0669c19a8061a8193b060a01971066dcea0187c065c018b05a76691e23717f8468466096b12dd1807c4f00197c065f4197f
  | 17 => 0x4b067d81a29069a41a6a069b019754c181be1ab81a2b4795156b60a90a27b8674065e19f878029039990c598683fa10c6416bc5c006a981aa7068fc1a6006aac00c84141067e01c8196f068981aac0699c1972067dc1cdaade25a0a66b366e07e067b7fa0c824100e84350772fa0ec1da7e84b069f2cca810da7218040069f81a7f068dc1aa30ae0b30ee6a7683067fc1aa5065ac4f14c3b72e0e415819f06ab067bc19e5001a7c069f41a7e069fc1a35068d81aa006a843d02b02ec2fc3b81d02bc1a419f4067f41a3c068f41a3e0678c1aa7065a5290ec81a9bb1a897c819ff6745bf4316661e3101f81ab606ab9fc1eb01ab20f85d616e0b36a513a3600a03f6067bc2a429c19ee0ab00db962042a43fb65a01001a79069e81a7c068cc1a7d069f83c42a42b819630711819fa068ec1aa4065984063f83ad98d9dc6fd998329cca016ada73b81b048c0aac0069d81a77069ec19f7069f419633fb72e06416a32b2001a74069d41a2e069e42902a419e2067d41a35068d8196128c067dc90756a26606626a90819f00659019e3065a06001a73069d41a76069e03ac6ac394183c065802c7b72ea641563da9e84b041aa3498f372ffa2c106c001a6f068a41a743b72fa12c1064ec32d0ca01edcb809047e40069ac1a6c069b41a250e30aa0bd068b01a2d1772a60241637067b52dc567f066e4193e666001a69069a81a6b0688c3841a70068abb72e6241067ac29f197612c14b40c652080419b5064e97980069941a660699c1a68067fc1a69069a82f42a11064fc19b3062cdd066f419e6069b01a26069bc1a70068a41a725380b0067a01a73edb8439041a76069f81a7a067801934069d019b37743c19eb4fb6e602415818ed066b41a320c193763fe84310905794a001a61069887067881a20069a3fa10c2413f727fa2c100fec8504192d0fec96807b25cc641001a3b068f019f5068ff6dfa12c1db9e84b041a60065dd6f3b6e60641067a47c7b720424100197219de4192a001a35068d81a37068e019ef068e42b419f0063fcd00a98700419ac066d41a3b067d41fc02a1d881066d97f418ff341a221178419af0648c19a2135776db9ec8b041926066e72e5cc641001a30068c419e9068d02a08066c419a6068dc19f22e60686a006eda9ec8b044c7b210c241c87ec3b043afb0c84241065fddec197ec87e32b054dcbbc19b2066db9fc8b040068a41a2a068ac1a2c0678c1a2d0a1641977063cc8066a819e9067a819eb065c1c62d06c6a362f474066b17f97c0b818b9fd018f028189f81afc3729da01064edc8439069d7212c15fc621063c97fc3f729a0162212b12812963a735065d06f9887f7204241063e29cf206c1001a220688c1a240689419bc068981e9200dcba705998196f063ac19a20689c19e10678819e3
  | 18 => 0x41b23062d41a634b7ba9654904187b0698c1a7e06c8c1b2406af81abf069901ae006c9c1ae1067a89cc5905885b81aa12bd06a9058c18ba2f506506995ac41a76181b2d2e4068808b09ec8ac7e09f5ad42dd4ca01632edb7549041a730fdb768065ced06c1060001af806be41afa06bec1ab206bf01afd061d81ab806ae41aba068fc1abb06af32e5d5241069edabc19e92250699d55c2d036a54a01069062b418af06e001af506bd81af706be01aaf06be41afa16d1251341381670698c19bf0ed1285c1a7606ad41ab606adc1a3c06ae01b2006ae419e2160061cd9adbb41a79065e9ae5afc6118069958ac2c97b086ac6ad29ab888d28019af066d0ad8b3025c842010920f9062c4af0006bcc1af4123267126341af9062a03e4006bc81af306bd01aac06bd81af716a1220bf066f03a84941a13e80372e981069c81af706ac41ab206acc1a3806ad019be0bf4270678dbdc1a74667069d5aec5908e129818a86340619488c1b23060e5bc43e018666ff16d6ef066ac3f5be85843e43ec3d818a623e0f73700fa001af006bc41af206aa81af54264eb081a7106ac81a37066f5bd858c18a763372006191bb9bc0006bbc1af006bc41af206aa41af306bd019604ea061b52068fc1ab1068d81ab206be81ab3066f130ac1345e6edb841905d624069c9a97b6d0c2416a5009752205a9499418a96a61fa477066ad4b0a2cab402d0c801a97b32b04025c84810c2456f418a44280ef001aeb25da9a9c197a0ee001aa1c6d872a071b50ca81728431a049d4006b8c1ae606ba032bb06a9c42c006b881ae306b941ae606b9c1a3806a989d5ed4254c420126a56e0ec1001abf06b801ae106b881a7906b8c1ae41370ef066e41a2d0b70f254a068d41aa006a841aa206ba81aa3066b04a819a3068bcb0fe12213106989aacc07c1245b63b72a5d24106be1fe1ffc32a58a0112112cc6d875a04fd119d4a403194901076068a9fec197a0e1061a8a8c9f3f6d04241061dc9f0187527dedb83190432a4ca011eca93b41b049a8a98006ad81ab706ae01ab9069c01aba06aec4b819b0068902b8c068b01a77069e01a7906b841a7a0668c484197a5ba0689aea5d0641068e01a39126edb9749041c76e3b12c1edb8409041aec06afc18697ec7f30f67fd1212b106b881a2e06581da419a206997b2e5d2417f106589da5f84186062b061abb710c241fec410906e5710ec1141a272a00658036e4ca01260b93c41b049ec006aac1aac06ab81a6506abc1ab01230688c28c4068b01ab2069b01a6d06ad819780f60618819f07e56fb6b1068b83c818640eb0fe06b941a320e90fd0ef3610fc7f606aec1a27b97c43b0419f9edc431904006aa01aa906aa81a6206ab01aad12006880190d
  | 19 => 0x1001b6a06dac1b6c06c901b6e06dbc78ae5cc424106afc1b2a06cb01b7306cb41ae1060f3a1cc4241061d01a7906ddb6a7a1ec10af1af069f41b36cb7310904a069e1ac01b7e06b9019fb06e841ba2a5db64a0419a3b64c83b04006d8c1b6406d9c1b6806a901ab906c901b27069d4ea02ac1836001b6206d8c1b6406d941afc06d981b671ba25fa32dd0c64106adc1b2206db01afe3f222906dec1b27069a41aed067d81a6c520064bc1b3018fccdccdb41b79edb731907b2dcc64132bdaecb9a043fb69601001b3c06cf41b3e06cfc1b6006d84312673006ac81b6206d941b6706c80187206bb41b6bedb810905fa03e01b7336e06dc81b7136706dd4db0006ce81b3b06cf01b3d06bd01b3e06cfc6c81a3406aa04c81f0198e241ab006d801afa06bec1afc06a841afd06d901b6506bf81a271a5062e019fe06aa98f81abd062e99c01abe0a70f717f0a81ab0a906dd1bc81bdbcc18f1746801b6706da0bb4187b06accab8acc18ed1c1b6a0dcb928058cc36a58a010fa9628041b3206282a63f92c16e90a72b02b150ae18db7e43b04006cd01b360a41eb6ee6ae333fec4309042a829818f9067941b220679056ee6f2184001b3206ccc1b3406cd41aec06cd81b371aa068b01aa012a07478606ce01af206bcc1a7906bd41b3d06bd819ff17d062c019f606a898d818e76a8062c99a01ab607f0ef1a30a106cb4b6ea0676eb2a206cfdbb01aab2a33036988601067881b617e9067ac187a0a20a4063ddbc01b200db921807b7215241b9c852a04006cb41b2e06cbc1b3006b9c1b3106cc86943e81aa50a3067fc1a27069ec197b067dc495906ab81b3306cd01aed06bb81aef069d01af0067e83ec5e1df4025d94416a2062b01ab06f63018ae062c0906384217d0e523e73a001b2b06cb01b2d06cc03062a41aac06ba81b3206bac1a7206cd41aef0e806ce4187f23d062801ab20faec87549041af9124067ec19f62c19f95fd06cddfc8c0ec066ec3c419e40eb001b2906ca81b2b06cb01ae206b8c1b2d06cb868418e0069b93881aaa065ec1a7f06cbc1b3006ba41aea06bac1a7006ccc1b3406bb5cb8b905b8183f062a45d01aac062fbb6e1524116f06c8c1aaf498fc1b38398881a2b96b852a04e6f6e3f8ec1276662069dd99598cfa999f6e38cac1001b2406c941b2706af81b292780c1aa506ca81b2b06b981b2e06cbc1ae8067c418bb069a4186316b062f45a45d49ec1aab07516a06cc81ed8ec1b34b75c43b057f418e806bf8006c881b2306c901b270e1061942d01ae2069a41b2c0e906cc040c006c841b2206c8c1b2406c981a62101a6706a881ae006ca01a6806cac1ae50be069c419f323306aa1cbc3c02e888c1b2f067b6dd7212c1067c57cc36dd4a01067b83983841e4006bf81aff06c801b2106ae01b22
  | 20 => 0x106fdd7a41870061065a4eb81be106dcc1bf906ed01b2e7b906de421b0001bf106fc81baa06fd82e05b5ded9bda87a108424167506dc41bf606fe803a1d14106f069c01bfd0a4069ec36d90a0106dec1abd119b8192c070a85ac2ac706996db24ca810db621804006fac1bec06fb41ba406e958901b677e816706cc01baa1c1bfd06c981bf87e62c86611ad2aeb20ca81bac932a0459b727a0ec1001be706fa01be906fa81ba10ae77806ed81b2c06bfc1ba906494784196e7e406d8c1b386207e20984218041bf806a9d976e92810fdcb68041bf106cf9392eb210a81068b998436e88601633638631ba4c83b05acc006f801be106f881be306f901be52380a706da019e053048183e06ca81b6106cd81be706e881ba4063d803f2e141066a86b85f01b66cb97439056d56841b3a06cbc1bf0064d51d08e93e47f06c036a486010da9428057f72ea50e41001bba06ef01bbd06efc1b6a06f941af406b88006dc965c19e6064f13cc006ee01bb906ee81bbb06ef01bbd07f06ccd4a5d0681241b7806de81b7b06a9019ac00ecb85041a75066a01a21060e12e1273050006ed41bb606edc1bb806ee41bba06cd81b7706f80197fba9ec8b04800ecb8704794a99cb5af92d5af41b6976106cbc006ec81bb306ed01bb506db01bb606edc8a87881e41be306db4182c00dcb92041be106ef81b3206c9c1b7206dd01bbb06ef01b750639da907f01b3806efc5b81c01be306f9c1be806fac1b7706ac0197d1e306b881bc1a01ae406fb0252a0699819fd067a81ae3068b1a636001bb006ec41bb306da41bb406ed48a07801dd306facf06c981b72062b41b7f63dec87439041b7c00d876206a7fb228117f0fed768041c033bb3819b9061261d3b0ec1001baa06eac1bac06d8c1bae06ebc1c5806f941b6b06db41bb406db82c450f2063bc020c40c106a94706f0669b5d3b0ec106df41a233e4a5d742a04006e981ba706ea41b3f06ea81bab53e06f84906bf01b6706da81aa20628f6e3b0ec138283fb0c8641fec31090598cf4ff521001ba206e8c1ba506cec1ba606e9c7e81a41bbd141b3d06be01b6320187f4760656fc6b1066165101b2f33b720c2412306eb6616a94fd066b7f70c42414fe30006dfc1ba006e881ba306e90eb8dac02ea55c1061ec1bb606bd01b3f06d881b2d4403fa0d41fe83109041a78158f0d4f84fa001b7b06df01b7d06cd01b7f06e80188f8c1bb306bc41b3c06cf81b3f069a0eab2dfa0ec10095424041aa43019f2069d47efb6e0c241061f4fe18e3723f8ec106db13cd0ed3c93d72df8cac14f5001b7506dd81b7906de9c181aeb06cd81b39062aedd30cac1edb7439044c019a24ec5f8060fc19eeb72c31b06976dca81001b7006dc41b7206ca41b7437f33c3f006cc41b33067a41b654344ebdb7e32b053b8006db81b6f06dc01b2706dcba0c8424106be01b2e06cc01b620fe876807a1d08641
  | 21 => 0x1123067dd2cfb720c6410e006fa81be80db7428040070e41c3a070ec1c3c070f41c3e06dc41b3706ebc1c6006fe81c64071cc7dc1b6c0f26a006567f001c38070e41c3a070ec1c3c070f41bf906fec1c63061d81af7071c81af906dc00070dc1c38070e41c3a070ec1c3c0a606eb41c3e06fdc1bf806fe41bfa0718cbadff862ec064c81bb610d901c732715230629003fb21c1064e01939064cc1aa2069bc1ab1064d1bebfa1cc24106806dac0070d01c35070d81c37070e01c392ac06db01baa070ec1bf406fd41bf606fdc1c3f06fe8196052d7fb2262230f806cec036e948106cf41930070981a7f0709c0070c81c33070d01c3506fac1c36070dcaa89883e5afc2a01bb306ea01c38070e41bf306fd01bf5070f41bf6065a02941b687f906adc2b87bc29dff1aed1d42aca6ba0709c506aae1d320ec10a3068d01a2e2200076213056d41bb7070ac1b7806ccc5a01ba206cdc1d03a8196e26e06eb0036e9801071840070b81c2f070c01c3106f9c1c32070cc3d56f89a0206ebc1bf006fc8196406dfc1baa7f51eb1aa07180183106ea14b81af46be6ac6bf06cc01aba06406bf40070b41c2f06f981c315be07c081bf006cf41b3406ca81c22065ac1a2a001c2c070b41c2e070bc1be5070c03cd82665bd06d881bad070cc1bee06fbc7a9fcc1c21069e031a86bc6fb6bd06cb83801ab8db9e83b041afa6e006447d7c181b91b95b980070a81c2c070b41aed06bb9bb41af0064b01877001c29070a81c2b070b01c2d0e87658041dc406fa81beb067e81ae94a87ef73706a8c1b79ec83109041fc1a6006c92ea604241492c81aea06ba41aec6e9061cc1928001c25070981c27070a01bbf070a89f43b01d01b6b181ba606f9c1c2f070c018b106a801b767ec070cc1aaa07f7ef0e96ae176ba1da8167023e0da6428041870a64b83b0419240699c1925224069f91a41baf06c900070841c22070901c260e807306206f8c1c2c1f306f9c0070801c210708c1bba070901c250e706cd81b660e87328041b81ba0070981be1070a81935062ad695f981aa4066981bf27e96a83497b00669c1ba80fdb658041c3a081ba6067f87d41b2506c84192806fe41a75001bfd06ff81c20070841c220e45ad06fb12f0321d8a0106cb32fa1da8106cc41b22070881bbd0709819311f50629c03b72cc11b8edb98390457e006efadb210a812c1a3f06194d676063e9eac1a6f6eb6670b56ea001bf706fe01bb00be67c065b81981b2d0e87628041b7706ff41b60069dc1be506c985241d81afd6781b4db9e87b041c316a5068f02c81aa1673069b01ae42adb20ca81202a0d001bf306fd01bf506fd81bf706fe02e81b6f06206da41bb506ff81bb7064a41bb87ba1b0501c2506f88d070801b6d4f3068f83001bf206fcc1bf5
  | 22 => 0x12212ee6f7099f01cb30709c3901ae847c1032c4d81b373b1001c7c071f81ca113206da44148a061d2e00071ec1c7d071f81c35072805881be0081c3f06da01bb266c1ff22c275063f49dc7061c41b29001c7a071f01c7d071f81c7f161dce876a0772fa1ec106d9437194a0142e65cb74a047e88ac18f866547e06cc10001c76071e44f0306cbc1beb06c984b81b27001c74071d41c76071dc1c78071e44ec18f20e347514406fd41bea070d81c7f068f41c38066a81c6706ccfa1d0c24112c06ea83a44a41bfa072b48c1d8c1a600b632a63606af91c86081bec06ec0826d06cb41c620e50be0e077d072941b2106c9019ff06c941a685750f17ed001c72071cc1c74071d41c771390bb06fb01c2e06fb41c36066a01c61765071fc18f422f072903eddd41b6221de860f3001c71071c81c73071d01c2b071d41c762e91380730e00c0195094106fc41c32071ec1c34066981b2f06fdc1caa22d069893c01c3f063ed606bdc1c2406c941be806fa87071f4f072884d0192706d001c6f071c01c71071c81c73071d04d81c51c02f81bf0071d81c31071e81c33066941c6206fd81ca922c73f0b232606ae98c91b836e50a01157dd5bd2c52f1ee81c7b0ea7e8072803b01b3e06bf2e530c6c10c1be6cb95439041ba906c989981afd070ec19f80698400b5466465001c6a071b01c6d071b81c6f13146b0b906c629071d419a0070f41ca473a321469081c3926406e9c1be33b562b408001c69071a81c6b071b01c6d071b84c16e41a690bb00965240418e606a070a81c2c065f81a330b306bbc197422506c882063a95a86c0186b0688c1c7a06be41af6001c692bf06be41be20ae06be05c81af5121071e4a953f40071981c67071a01c69071a81c6b2be27612d402d4306f9c1bbc071b41c27070a01c29071c41c2a065f08e9306998197206c9438888c8d5bcc1b79068e12a42b41bed0b9072819942ecbf41aed0af06ac42fd1941b20171063a08e01af82a406bde9b5d0a81001c64071941c660719c1bfe071a01c692bc12b5f427e070cd7d4e0b33c1be5071ac1c260709c1c6e070a0197a06dd01c70071c83808848f8c4a70ab62306dec1b75101ba106fac1bbd06dacebd8941aeb281af906fe01bf1b94c83b041b6006eee976e528106ef049818657c18e9063e40071841c620718c1c6406fec1c65071984a01b52b818da06f881c680708c1c24071ac1c25065dda9c1ae61ff22a060a01b20071bc7f88edaa0182b0a806dd01c7b06dd41ae86bc060f01af66bf4ed0dcb628041afa4b5141af106bb81c72071b6e97212c10dba52804e98ea0ea6e9f20ec10c0
  | 23 => 0x41bfb069fc3c1cfc18f22f009e070d4ba88a8bb48a558c194bb0bac00738c1ce5073981c7c073a01cee06ab01cfdfb83219041b6906df1cbc1c3e068dd22ef001ce1073881ce3073901ce507398ce4bc46a019260709ddb93070f41c62070dc1c28073b01ca506eb819f7070c9cb81ca6071a09f84a01cf73f3073cd7e499c187a5772682ff30ccc206e9c491b804c09940073801ce20738c1c7907394ce069c1a6e1e40dca96804cc490728c1bac0898c4ec4b81cec2b4070e41aec1205f9001cbe072fc1ce1071dccd86941a6c06fd419230728018675742fc178084b41ceb070e018a6070a04c02b44a8acc4981aeb0f90be001cbd072fc1ce0071d81ce21a406636b06ea81a1972e52812716ab0629441206fd921b80b05be802e509c10ff47c001cbc071caa72cca8163d2370718c0072dc1cb8072e81cbc17e071e41aa006e901aa47e1124129070c41ce4062889a0acc0072e01cb9071bccb85f4799ac866b573f06df19729d28111bc4bd1bcb72ba1ec16f3874e83b04185bd059dbcd8e00072c81cb4071ac1cb617926c2f31f716c06c857a019e82e90d5d80072c41cb3071a81cb6329178071d41b7e1ac2355752f02f22e01f62e1d78cac106dd85a80072bc1cb0072c41cb2072cc1cb43272bf1764c1bf573c070c01c25071c41bf6072e81c73067943fb716012ed2f13206b6070d41ce826b76c66307390f81ca12b48d09235081b741c18b406e81ab419ee3f51376fd001cad072bc1cb00719c1cb1072c8c94af45d1ce9e66c0af071c419e36b506c81ba49a99883d01cbf63856366e2eb1672ee2680054202044070d9bac3150ca01c5da94a040072a41cae071b44c87c56e4fd07001ca8072a41caa072b01cad16f06db81c2906ff81c68071a81bef071b019be6a7ed974390418ad2641ef3ee3b906988ad8ab47b40072981ca7072a01ca9072a81cab2b616d53a1d0c64179606fadcc81bfb0719c1bec071a41b72066ec1b646ad13e061b01a2526213b63a1b50689c3b01cbb3b70da94806ff023b806ddcc9c6069807a8aac7ac0072901ca60729c1ca8072a45adb801af306bd5ab01bb7071a01b71066e818f2639261072d83ac18a762f3b83ef326001ca3072901ca60729c1ca82b316a730070901bf9069ac1c650719c19b94bd62c3ea064b8981ad418a90eaedb3109041a3062d6651b70ca942805d4a0c6c1a94b31b04791523a001c7e071fc1ca0072841b38071801b256273e55ab629060a80071f41c7e071fc1ca0072841ca22ad16472a3818e2281bfe06fcc1ca806da9cec1b3c070901cb7
  | 24 => 0x12e30b84ec0b74ea001cf8073e41cfa073ec1cfd1bf081cff0748c4801d3206dfc1c390741ad124070b1dcc0073dc1cf8073e41cfa073ec1cfc3271be2d74f821e901c6d073f81cb9072ec1a2d0642108041c677240fe2e5062f4acc21681ab0c6b05001cf5073d8db46f01c2c338073f03f4b902d459c1ce4001cf4073d41cf6072b8db06eccdc58c1ce3070901c39071d41cb3073ecbb82e594a01401b7d32b0749419f506e85f981ba42b506f881ba006dfc1aae3b0001cf2073cc1cf4073d41cf6073dcda8c886e41b3906cf4649dfc1c68072c41cf9073f41cb6068a3b6e5ce410fd06d90cd022e0074acab98d41c282210718858db073801c6b0748cbadf901b7f06decacc1f41b7e001cf0073c41cf2073cc1ca9073d4da0c806dc1b6e77d333081cf7073edbf83e0afc1d2a16206ddc1cbf06ea81f86942c00073bc1cf0073c41cf2073cc1cf43671b6063b01c6b332071c01c65073d81cb1073e81cb3068941cb40f72ad2be062d81b742ac161062e41d21072f81cfc3272e9071a418b7301bbb063a81bb5070984a4cac206ec038803667763310fe001ced073b81cef073c01cf1073c8bf46d01c3377a348101c6e0718c1cf4072bc1c34073e01a237ab064b14c0aac18e5062d01b720749dd9c18f406dd01a61083e41ec1c2406e9ca071a4c941cff001cec073b41cee073bc1ca5072981cf13641b3767070c41c6d073cc1cae073ddda818fa063901d262a506dcccac1ba6739071a01a612a6073fb613a0ec136717f2f72f80652fa001cea073ac1cec073b41cee073bcd88be86c5ddc1ec32818ae071ac1c60073c41cac073d41bb706881881ea0cf0552c062c83c8aa018b106dbdd91bc818f167f773101cfc2302a518c88bc1f4261c1aa5070850dc3d9cc1d95cc5d0a602c1424432435001ce8073a41cea073ac1cec073b4be06bc3bc1c39079775201c69070f81cef072a81cf306ed419fe52a06e9dbd830f02a1062bc1d2206d474063d81b6f0f46e71a106ccc1b819400739c1ce8073a41cea072801ca1073ac1cec33f1ae32633922c2a106cd97f5b881c2c12e078070e01cbc071a01c2e073c9bbd6c418f0071ac1a3b074859f1de50d01a2f073e418b8066e81a159cd8c32ef3fb06ee41b32423566061b01aa2063d4bb4bccbc01840073981ce7073a01ce9073a81ceb33e2f61ad070b1dcc1c67070f01ced072a01c2d073c41caa06ecc19fc7a40ee062b418be06dac5bc8b89a81829760063b4183232533812d068e9bb99ec1cf857c2fe0cba62804d84c8f6e7fa2c1420
  | 25 => 0x106fa81c2d1770c19a67f87f77f9001d3d074f81cf6224072f81d63073f81bbe06db019af0c19a5a6c932a0441f006ce45d41be8070ac0074ec1d3c074fc1bb2072c41d61a64c83b041d321ba7fa001d3a074f488019a2072bc1a6f1b93337bea6c842a040074dc1d38074e41d3a073c01d3b3af1fe064e41caf381cf8073e81c6a074b17c436ef5b7069d41ba2070d81cfc0688cb5b612d765ca810b0001d35074d81d37074e01d393ad1fc37d3f2064ddf881cb6072ac1cf6073dc1cf8069ac193e06ee86a1790cb86a8e0c1cfa24bbafed9a046e452441d7800074d41ced3ab965d84b041bb924ae58d41a70116f8796d765d281d97e83b040074bc1d30074c81ce81f677bb5d742a041cf00fba658075d3a0ec1ba9fe8b041cb6001d2a074ac1d2c074b41d2e074bce88ce87c42ededc6101cab072801cec074d41a6036337536d17906ebc1d64366668063fc1af55e1066901b7d06fc4c901b7306ec41ca206780192532b064801bf00649d18cc8c37298a015e27a706fa01be35ad465071a96d41ae47703e6464a74c83b043b119c00749c1d28074a41d2a074ac1d2c37f3371ee071b5ed03072a01c7d073a41c6e074c81bf4068f58f5f94d80df8dc803b72d41063f81bab0758018697a0528664063ec1b7906fb4d94192d376064bc1bad066f0188e881a7a0719c1bec46247363f06b8419346ccb0cc81c7726c0a026b32f0a75a532d32e001d25074981d27074a01cbe074a41d2a37d3351ec3c2071adec88072981c7b074b01ce7071b01ce906fc81a3b06e8c19b06ab072b0b881c76067e10dc5b092a936437746c6b023a06fe4298b809a80074901d25074981d27072f41cbe074a01d2937c3341eb52539ec47072941c7a074bc1ce806fc41a3a06e893f01cab074f8b84f26c074e81bab16b21c8caa81e81c652ab066a82805374077363376c5d974a04af5cafb65cc6412bd6b7071e93d10e9cf8d81ab49ac6f13c6a4ee06c10785357604f44f2001d200749479c1f02942a41bed0cb742804aad4b00073f81cff074801d210748c7947201d25074a4498b9c1d3806e956dc1c3f001cfd073f81cff074801d221e4164072fc1d284e8074dc20c1ba4079070f80073f01cfd073f81cff072d8dd02b41c6116333f16b0748c1cbe070b55a97f419a7063fc1ab2074b81c3d06fb02c53cc1c75062a00073ec1cfc073f41cfe072d41cff07480dcc7893cc6c0dc82b01c6016233e16a071f01cbf26300fed86041c2e070ac1ca1072901baf070ec19a006ba0fb0ba81ce90618c1c724ec0e0070dc1c7426e071cc1d27074b01bea066c53a43dee4f206c11bd
  | 26 => 0x49906a01cb31a906ff81da41b006f90d988e98d81bfc001d7c075f41d7f076801da1341cd4073c81d3d0769c1aba07588eb8c081ca30a8072bc8c48d40075ec1d7c075f41d7e075fc1da0262078101ab95e80c1da2074f01d3e074fc1962072881d60071e81d700699c1bf636a067a07b41a7d069f9788b8d7ed7e81bf75ea22900db975040075e41d7a075ec1d7c074c81d7d2600705e60a98328041ab6074dc1d7f074e41d3b074f41b64064fc1c7f7fa06794d9c1db41ea0c1d67069e81ba706f90186b069ec1829070ec1bb81a4681caf874e32b04183033963b075c81d6122106fb00075d81d77075e41d7a075ecfb88f41c371e83b91e5141cec074d41d7c074e01da106ab01bf7075944901cad1a8064f41d3b075a4dc0ce469c19e3069e01869063c0ce003b2e541074ffb2590e4196c842a041bea075b803ea06f070cced47845d85f00075c41d72075d01d2a075d41d763e93a1238065941ec1b6c7fe3b41e0073c81ce7075dc1d32074cc1d7c074d41aa7070e01ca17ff32e06dc41cbb1e3069f46d0794d8c1ca412c1ee2351b966613f06dd81d6c06d9c1d6406fb01d6906fa01831069ec7e80075c01d71074a41d2a075d01d753e823706485ca019c19ee3b3202073c41ce6075dc1d311c4d85a81d3f1bb33f072e81a7c073dc1ca376f13f1bc1b8001d6f075c01d71075c81d28075cc1d743e723613f7271419800c841c1067b0ec46f46073901d75074bc1d30074c41d78074f41c6b141d63071f81935075f03073ec884bac88c2ac89c3f6e9601072801be906fa00075b01d6d075b8f90df08cc2e9fe4ebc4178075cc8844b06fccd47841845a05917e05c9f9c1da8001d6b075b01d6e074901d6f075c0f8cdec8c9c8c7fc1b68067a4eb86e837f8062073b01ce1075c81d2c074b41d76cb83109046074dc19311bd066a01bef0719c19341bf1603287dfe9ffc1da617016213d7f1001d69075a81d6b075b01d220748c1d6d3e13792300fedb5804e84ecdfd5f3ab1b7073a41cbe074a41d2a069f80372d4813a3064f01b325fe067841bba070b86e81bb0361065881cbf1bc36862c7ae445071e9fdd9981bee06a942e9486016697f81fa06d8c196f00e873505a66951eb8bb019bd595201bf10da6518041c3316117d228246f819ac07095ff9ff5ffc00758c1d64075941d66073f01d673bb22a072ec1965074901d25074981b2f074a019bb5c665006eb81c7ad9e876a041c2306eed8c9266ab5d964a052dc9e87b047d07901d2a649832a0588dfe0db41d3a072c41bb46ba1bf001d3e074fc1cf7225063a1fb9ef02072fc1bff7ef1f1060b41b3b
  | 27 => 0x41de2075ec1aed6b806989cf5d81bd58941aaa0779019314222333741bf2341fe077a41d3e073a021fa7ae072f81d7d072d8fa419d7f00076d81db7076e01dba42e27d070bc1be36e6636074dc1d2c075dc1d7906bb0fc018e5073981bee076ac1d3d1a10638c1cbd731063881ced073cdb9c36e5460107206cbc6c9ba09e6e530cac1173001db3076d01db5076d81d6c076dd0acf8c9e8fd88881bae061802a98074a41db9075d01d75075d81dbc06ff01c315ab3b4076a08119b41c2eedc8739045e19841beb072bc2268141dbf63c63b074b18f81d2a071e02981a2a067fc1fc197907106b3eb241c82c48068e04070c40076c41db2076d01db6278670075cc1dbb068f41dbf141d3e070c01c2d06ad18e81d2b66a06ff00076c01db1076c81db3076d50a0f809dc1d7f063e01db7075c81d7422206df81b7b068ede841cf13fb1ff070dcbe0dfcd072dc0076bc1db0076c41db2076cd09c31b11a83f21fe075c41d72075f01bf8072b01be83b0081dbc068858e01d2907663b0689c1c75001dae076bd0981ab0071d41db506ac4fe46e8ddc1c7163a001dad076b81db0076c90949d01aa817d3f01fc074b81d6f076dc1db806fd81dbb070c8eb81d3a3a6070a42981ab07f906abc1a25067fc1d00076b01dad076b81daf075941db0076c5090ef09cc1c2a06e9c18390a31cfbc7ec1d2d074881db2075b41d6e075bc1db5076dc1ae207684194f94fdc1bf5072fcfa01b7766306ffc1c733ad3a61725ec074918d819a7075c59c41a240a06790a20790738c2ac3665061ec1c2b642981b041c819fd001daa076b01d64076b908868e9765d281b6d974a041e01d6b26c6766361a506f1a606f8c9a63c81b04dc40076981da7076a01da9074fc1d60076a81dab3fe26d0a206e84fa47d41c24076b01dad0759c1d68075a41daf076c41d6a075ec1cb9065b41a312ee0c210dd4dbc7e1798f801d75060a01d6b075c41de2067cc1aa8061e41aa9258c88f01cbc1b2141c69181bbe075d898c6e41be11c8370001da5076981da9072b01d26074ec1d2c375001da4076941da60769c1d3d076a01da926b070881cea072d01d650759c1daf075e41b7606dc81a300708c1d7706ab800768c1da4076941da6074f01d3d0769c1da83fb3b326a0a6301ae106df81830215ecf981da9076a81d64075981dac076b8196a7b107084dc81d68060941d781f5067c01dbf075c81aa5169061d81aa6181834239072e46bc36d8ca01071969ae5d28106ee41d7123e1b406ef190a042c1b63c81b04da40075f81d7f076841da3265069e42074f41da4076a43e81cb506ffc1bfd360075c41d70075a00075f41d7e
  | 28 => 0x137c3a43ad63462b101de806c881deb077b0e8cae58801d70070ccac81c302bc5e4001df7077e01df9077e81db1077ec1dfc46f2be181d2f076b47f8ab59dc1d78077f81db7076e41ce43a21a047906a88ec0e8c1deb069e41c7e068958cc19fd072b1fd8182c3f81003729481a6cb74a04ae47cc7c80077d01df5077d81df7077e02075d41db6076a81a76067e81cba3f5069b00077cc1df4077d81df8076d41dfe076e1ff81a6b3f4001df2077cc1df5077d81df746a4222b906bb4a248075cc1df8077f41cbf061fc3a5c302068801c732652dfb9fc41de5267072e41879070f5fa1fa41a744647fe076e1ff0df85ec1afc2ac0f418ad97fc51e0070c18e41c6d001df1077c81df4077d41df64694212b817f16d074a09201d37061f83a1b2c1d72077ec1dfc072f8e881a7d062bc1dac067fc1c76077917ec19f87f00fdc768041877070edf99f9c1a724620fdca5805fedfe41a6f06be5ab01c2d0c1c6a001dee0769c1df34662b52a3177075e4aa01cbb0f00e32b237a5fb268070b01c69001ded077c01da6077c81c645c1df8072e81de843e3a2760073c019b61fe2a11ff36c0ae96cb32a041db6001deb077b01df04632b2179062e020e2545075b01cb8067e5fa9f850f4e805d1ee83b40077a81deb077b01ded0768c1dee077bd188fe8ac42061dc3854101d6b075801df0077d41bb3072dc1b20062f81da50c1c6f129064b4db9e9019f1077f01b2813d43c061c5fd5fd81ce97f27e01c183924590c065f4186f07795cf40077a41dea077b01dee4613f92b0061d83813075a81df0076ac1cb676f36d43b7bf53006ddc19ef001de8077a41deb076841ded4602af066f01d69076a81bb1072d5fd019f67bf06dd9f9c19ee12736c06c990e94bc00779c1de8077a81da0077ac1dec43f3f72ae070c018740be441d68074f41dee076a41df2072d01afd3a0066fc192a065a51d418767e763d071b04e90e419ee060b41c2e7ef061b96dda802068cc1dac060cc1b25061c01871001de60779c1de8077ad0f8ab41ae106191bfc1df8239070d81cad0759c1ded076a01cb34019f40ca6508043f299601239071950bcdf72a7fa2c1cafed9a05acfb6e50e41066944ec40d18c7801bff071806266c5d742a042d40076fc1de00778c3074d41da0073c81ab2001dbe076fc1de20778c1aba146074d01cab20187e1c18b27e01bd070d40076f41dbe0c52108071765ca81075f18e81aa7001dba076ed086602c1a6b942a041dbe7ba076c00076dc1db8076e41dba075c01dbb076f10bc9f8fe889850ae074e01d2d076f81d78075e41d7a
  | 29 => 0x40078c41e33078d41e364a94610605df89bc133c1df4076c01aa4079b48ddbf4207895c8489460ea001e304a806a8898c1cf7075991ec0078bc1e30078c41e32078cc1e344a743f548c48e88a0b9114cd078d81def077c81e38078e81837076b8c078901df4079ac26fc0719c1c686b7072a81cf6075891e9b801b2207594ff8ad02b88077f9bec1b3126206489afc1c6a6e10b142c001e2e078bc1e30078c41e32078cd2990f92308c08e489d0077b81df0077c41e37078e41b2b201836077cc1df406cc4bcbb6a602413ff2e722a076943077f01aa0060981b2f22b7dadc1a7a0788419f46be061d039ad761d2816ba6bc0719daf82990a40078ac1e2c078b81e2f078c01da1077ac1ded101e81dff06fd88a41a7806c9c0078a81e2b078b01e2d078b81e2f4a2074d01c79071e81c7b060941838074b41d3a077b01ded078cc1e35077f52841e25078e45cb96319041dfe077f7b21cc64106cd0fe81c632ec071829761d281001e260789c1dbf078a95072907bc1d7c078b07cc1dfe272ec87309040078901e25078981e27076f41e28078a51f0a3b32d0901da5075e81e2a078ac1de50779c1e2f073c41c70077e4ef41dea3a83b906c84ae01a32060c07c9ff81d272e8581dff3b5077f07c019772be075f000788c1e24078941e260789c1e2848906d071f031c1d79078a41e2a077901de6078b81cf0282fcef0e9c1df82b6060bfa1c84241074947cc1dfd001e21078881e23078901dba078941e2647943140722c1fa0c6a82205078a01de4078b01cee060a41d79060ac1c6d077d81de73ba3a53b62bb0e2067a8182d2e5077acc060d81837060e07c81dfc0749162b43a0001e20078841e220788c1db9078901e254784302e73c622b1f900ed873043181e26077881e2a073b018272f4071ac1df43b83a33b40cb97580419e7060a819717fd077d81df907484ac4df434cbb81de81fb0bf2e2060849001dfd077f81dff078801db6078841e224752e4303074d41db3075f81e23078901dbe076fc1de0078981cea7e50673b63a13b2065bc3e04068ad9801970071a41df27fc12d06cec1df506798e8cac0e905acdf03ba9b2cca810742ec2e01f9001dfb077f01dfd077f81e200f2078981d33078d40077e81dfb077f01dfd077f81dff244075c01e20078841dba076ec1dbc076f41e23078941dbe0739c8060941de03b3078a5face98fec182606962d0cac1fb81ded077bbfa1cc6412b23aa070d0b070c5fc80077e01df9077e81dfb076c81dfc077f51c072231f11a10f3076e01dbb078841e23073956bc1e27
  | 30 => 0x52dc1de2078c0ed0ba0bd4d9c1b3f064b07001e6b079b01e6d079b81e24079bc1e704e306f069077841e72078ac1e2c078b41e2e079d81e2f074e049c1e302453ef1612ba13f0d2d823b32e72f406cf8192b078fc7072dc1e6006da01991803fc1e667601a8075c80079a81e6b079b41e6f079c41e2c079d45801e2f078f44f81d7406d981d714069c3001e69079a81e6c079b41ae3076fc1e2b06dac1c340b8001e68079a41e6a079b01e6d4e007706e4b30fc076f81e29078ac1e2c3b02f106d941b3b064a01ca1075ec1b660738c00799c1e68079a41e6a078841e6b079b12fccb8bac1d7e06b141dbd070bc1e28078a41e2a079c81e2b074d0fac1bc8cc1e2c07598ad836ac0b6301c32078c52c81ab42e323406d8c2078dc1e3a343d01d71281d6e07281606d903ec0079981e67079a01e69077fc1e6a079ad2f92c41e260789c1e29079c41b3a078e81d65071f81e3b6ab06d8c185ca90ec8cc3e81e6173b441d6d540079941e660799c1e68079a52f5fd9c900321d10106adc3078981e27068e81b6606ad81ab106ce01a2b6f20fd7330fe001e63079901e65079981e67079a12ecf061067076e41e23078901e25078981e6e078a0186e4640602b21c206ad81b6506ad41ab0137068a84e43f08bc3f41b377326f1001e620798c1e64079941dfc079981e67079bc1b65064d57f5fc91f1fcdc8499c1e21078941e6b079b41b3e06cfcaa41e71078c81cae071e81c7b075cc595c874a048b108c3fb25601078a83b7b258c641078c81c7a078ccbe00078f81e3f079881b41901db4077fc8a81981b3c075c41cb9001e3d078f81e60077d81df7079841e624b506c063076cc1c25079901dfe077fc1e68078a82b01e22074f0037261c10709c1aa90789929c306ce01e2f0a64218041e2b06d943a01d6242a517734075b9a801b39288d41cb60ef7f36a2001e3a078ec1e3c078f41df3078f81e3f4b24a50c1db0077e81dfb077f41e650708c1e2e101e27074e41ca6078bd9fc1b37070dd52270ee078d5dc41d3dd87fe3b041d606fd204001e38078e41e3a078ec1e3c078f41dae078f81e3f077e41dfa077ec1e610798c1c21060441b640799c1c252a542772f074fc1b35401c70071cc0078dc1e38078e41e3a077c01e3b078f12bc1df3072a018324a2078901e2b078f81dfa079881ca3078b01dfd06cd01cb5070d12383ac8901e32074f85d062bbc96e32b05be80078d41e36078dc1e38077b81e39078e92b51948dcba97653077801e3c077dc1e60060f41db449eec1dfb2a4301d3c1c1cb32ba06ca0500c98700428c3d41bff077f91ff27a1da81075a48808db6ffb2681
  | 31 => 0x10e7078801dbf167c5d964a043062a44065ec79803ae0cc106084193732a077e0691da92d0007a941ea607a9c1ea9064f81e66079a01960079e8193f001ea407a953f0dac2ccc60b078947dccdc9e85d41e2b1a20628c007a8c1ea407a941ea607a9ce9de881e640799831508601079dc2201e7d064f4193b001ea107a881ea307a901e3a07a941ea64f94b13680b00a725ec01de7064b83ac1e22077dc1ea8079881e63077a01c6a079941d6e06edc1b3c1f44f3067901975069a0780032e0d412e707ad9ec1fec1bbecb3210905798a9c1aa50ca9518041e257b6424066d0ed4de5095ebdd89ec04a01eb0076d09c12f07a4ce0319442011f47b0a94b32b040079ec1e7c079f41e7e078d01e7f4f34ab3620aa0a10c1e310e5077f01df107a881e3d06ec47b93b41afd069cc182106a841bb9432064b4cb81935064ac1aa40638c187d16a063910881ae716ca6b932a045e0192e061e41aa8001e79079e81e7b078c81e7d079f82a01fc3077e81ea0078e81e3c0759829c1db10e30a042e3fd432079b81a620a606a9e5d2ccac1001e77079e01e79079e81e7b079f13bd29cd075081e38078e41e3a079077d81a3e074f84c05c9cf01b1d91d9c1a80079d81e77079e01e79079e81e7b4ee0a507c4e108c07a074077b01e7d078dc1e3907a841e69076b01df5078ec186a076809e4aa41ae342f075f41b7207ac91951b5c762069072076881caf06dd01da9073c40079d41e76079dc1e78079e41e7a4ed4e0181e41cc1deb078d41e36078e01ea0078e41d62078e81ae206ddc23bd3f906da01b78079a41b72073840079d01e75079d81e2d079e01e794ec4a407a48a07206095ccc9e41e7b078dc1d610767fa081b68072b01b81b7133806ddc9c41ed0a4fcc1e69068f41e41e6c364001e73079d41e76079dc1e784eb4a30790608c1824089077071078d81e7e0758129cda0b881d81e3907a428072fc19e606d077accdccb40079c81e73079d01e76079dc1e610608c9dc1da2201d81c01e79078d41e7b075e418f4076a10ad0ed0c09f83c41881eae06dd41965062e018b906dbdce604281072a51b81cac0f3001e70079c41e72079cc1e74079d53a1281d181d01b92ec1de6079d81e77078c41e32078cc1e79079ec1d3d131072076981def078f42fc1e7f078d41e364a2078e89cc0372e14106af0af84081d7c06b4664612e3075d8ccc8f019c1a41caa0729c0079b81e6f079c01e27079c81e734e647e07d07418406c079d41e2e078bc1e314b9070077b5fd01b6207aa81ca62740680613320798c9889ac1c6b06933ea6b832a040079b01e6d079c01e714e4
  | 32 => 0x4007b881ee307b901ee507b981ee753a06a40207ba01ea207a8c1ea407a941eeb07bb41daf235525534077e818ea341aba063b41ea7541853628479063f81b2e078e81bbe7b307ad81bb6064a41c81cfd6f658007b841ee207b8c1ee4079e81ee507b994e53c43c01a4f0e3181e3707b9c1ea207a8c1ea407bb01ea5234524533077e45f4dd419254f506ae418ec07a98183b2c1bbf07ae58a01b2d060dc1d2d06007af01bbd06ef829cd1a36c4063b65ae1ca81b96d32b053d41b247a31733ba001ebe07afc1e775364ea2c1ee57a2cb9fe8b04d84007af01ebd07af81ebf079d81ee007b854d13b0388190a078c81e7c079f41e7e079fc1ee722f4ff52e5ab077d14a41920077bc1eb106ad018e707a841dbb721524121074dc1eb00074211058881b27073d01eaeed87219041bb606edc18ae071f01eaa193981d6bed96439041c74c5d962a04007adc1eb807ae41eba079c01ebb07af14bc399f141bb5078b41ebd07af81e78079e41e7a07b888a93e81def0748c1eaf060f5606abc1e7c06ed01eb2c5d874a041b220fcba58041db806ec418e107b5324e117707d3dde765b8cac1001eb352b4e337a6c19600949418bb001eb207acc1eb507ad81eb752a4e23790e1681cad064fc3f08732368079cc1e7407af41d7f225524075cc7061b0d9c9062f41e77076c57e11a418ee0ef06bfdcf81e2a0f1086c06c468dbdccdc007ac41eb207acc1e6b07ad41eb65290b76489c1eb7079c81e7407ae81d7e4f4073d83150820100c5424043298ca012ad0f377f077844bc18f56e2073a698ee06c1001eac07ab41eae07abc1e65079981eb007ac54912f0dcc2ec2c9407989cb03d81e2d078881e6e075e41be21ff4fe061981b3706cb81d3306fa81ab2222064f8cfd7c81ab573817b1aa43317d001eab07ab01ead07ab81eaf07ac148d2ecdc84064e03d41e6c079b41e6e07ad93d81d7206a8ca07a8030879d15e7001eaa07aac1ead07abd2e8dc419370f4079b01eb5075c41aa2079bc1af6001ea907aa81eac079881eae4b93700af064d83cc1e6b07ad01c72075c01aa17e71e806bd41be7079b8007aa01ea907aa81eab079841eac07ab54812e0dbc2dd0064d43c81d21181e69079a81e6b07acc1c71071c81d751fb4fa079b418b3069bc7079f43941af543f5ef0639019380e6
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 33 500 33 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 33 500 33 CC8.checked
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v567]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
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
