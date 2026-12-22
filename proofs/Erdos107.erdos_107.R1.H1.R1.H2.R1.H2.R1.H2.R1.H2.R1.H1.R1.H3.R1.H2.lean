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
   [(567, true)]]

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
  | 0 => 0x4032e1d410ab1afcb74219042a594a01067a9db86a0436a54a01004dc4e04e44e84f403b72d0100fedc50403fb2cc1cb8654905613b13c161a9ecb8a050edfcb8a0402dd0cc11640ea952804e0fdfedb43906ea1952413a1976d2c10eda8680500ed86280618acc6c1fedb31906a1f6cec1874db3b0656a1d2810049049449849c4a04a44a84ac4b44c04c84cc4d9d7ea772e2810f90600e60b2503ec3e83b6a5a010fc0772aea595241a96b32b045ac26194a010a30ad865b74b0458058c1f81f48550c2810ad0962108042b589d0c681762b31b042944d800f90fa0fb0fc0fe0ff06e0db7328044884ac5c02844d028ff2dcc641fcb73090436dd0a01a95b74b05949cc6c1095421804195085cc2c1003c03c43c83cc3d03d43d803fb68c100fdcb0041f403fb69c100fedb7043cc3d03d43d83dc3e03e43e83f03f83fffae1ce410ffda9eb8b0448802e1cd41fcb87390448c02e0c8c10dcb86804372e1601d9ecb8a042d80261d5810da8328044ad609854280402a1cc41fea8739044b04b44abfb69ce41654731b048009654104255042010fd0ab641730b041a2ea150e410986418043aa19601501d800b60b70b80b90bc00a9870043ea5769d2810bc0e10e20e40a9a74b32b0439c261d0a0130dba875490448d140f0987528051527431a0425484201002b42b82bc2c02c42cc3d9c0720b40b90bb0bca95b32b041d2a62ccac198da95a0402a614010dca95806a1ed0ec1a87b32b043d0026148010dca85805a098721807f2d0c641fcb4309046217430a06e1484241061ca8743905f0f178259486016d9001f01f41f8280284288397f2e14a412880a50a70a80a90ae00cba8004021948815d10ff0f1657432a043f2a32dda810f9fcb743906a1add2c1001d81e2e1950e41fcb321904150c420137f2cc424106521080614acc6c1001b41b81bc1c01c9d0096545041d038428080ec28006b06c06d06e0710b442a1f2d2c107407607707807907dca873190510087434042ef2a1cc2410bc0da9658042de196ccac1a96cb4b042fc36a19601ca8643906a1accac10e3098621804391885cc2c10e501e7c18018418818c190372cca010da98780419819c1a01a41a81b81bc02d0c88100b73220402ea61410ed9768042d402ea1dc1b87cb3b04032d0d4100cb735043b61da0106d0a206f0700a3072874cb3b041d02941dc2a01f42ac50964328076bb2de81daecb8a041d41e01f02ac2b42c02bc2c82c42d02cc2d4038f4115050eda97804a5c02ea5d4128198700b30d39044a55971d0eda958043b6a4a0100eda9405e7ea6d0ca810600610680630eda768041941a01ac1c01c6a56cc2c195a732a041fa9f72ce8100000003c1000001f04000013c1000005f0400001fc1000008f0400002bc10d98768042e61da010a9876804261d96010098762040261d901098764804261cca0109876280401d95041fecba9904000027c1654732b0402ea61c1feda9890402e1ccc10dcba780436a5da01fecb73906e9d95241ba9754904372dda010dca76805dad0ca81b76543907edd95241fecb439042550ca01edafb7b0403ee1d4195dcb4a04369cca01edafb8b07b67ee2c10da8768043b6542010ed9528043b65d601ba8731906ea1cc24197dcb4a0425d0ca01007430306ea1d0e41659874a04025940810096522043b659601765b30b05d96ccac196dcb4a07fb2cc241096430806a1f2cec187dcb3a04372a1a010ed874806ea190e41edfca8a0426190a01ca7fb3b05909cc6c1fb321090415084201
  | 1 => 0x12c5a83f45805ac3ec026426526626726826926a0ad12722a26d2702712722740e91290ea22f1661b51c4c87d8ba820e70e81281b60ed0fa0ee0fc0ef0f00f6124164163009909949a03c46c84944a4a942a82942a429c0262263266268229109b09c09d002e1cdc100cb83504398316e1b3008fc98098c9942c04bc3b89a49ac9b48b4af32cc842411b1b865219045ac26194201873dc1b0595cc8281fedc10906ccb042c1008dc8e08e48e88f08f43983e81c48f898098498c9909949a8abc78001d948c126c272621d6ccac107312806b0a61250a80f61f10ed8758042a83d03b6196014825508201161146843e21b6dd2812b3642730b04ad21cec42c10e90eb008b88bc8cc8d3fb61d2410087646042ec8d88e08e88ec8f803b7214186dcb4a046cc9801e0c874dc3b061d31cec10fbfedc30907fb70c64100c730306d0b0c2c100c73130521311e41761e50088888c89489c8a02c4025948c126622922a22b22c22d22f2302330098656048d06a49e08d802dd0c4123b743ca576dd281532dd0c6410fb2350e6ba9743904d1acb873109044a42614860116da85b32b043b6a1601221d2ccac10f2097421807fb6cc241cb421090402dcc0c186db42a046d06cc01f21f41f61f71600ed0feba95439047fadd30cac1054320806a1f70ec1edc32090401eb1ec1ed1ee1f01f11f31f51f91fd1fe1ff1740710670af0f913a06913e0fb0fa0db4218043dc39802dd09c1164cb721090459801e71e81e91ec1ed0876528041d42a4e1f21f31f41f600975410489c39c7ec8d48935d950e41172fedb739043f2dda0100db766043f036d94a010660a4cb654390448c261d0601edfcb6a0448f2dd042410ed652805976dd281006e46e86ec6f06f46f86fc0195094100fedb5041980372e1810795c3a61da011bc1be1e11e21e31e500fecb1043721da01003210304d0b400c8733043f2e1a010a00aee9fcb8a0767f2e28106ffedc739044ec5ec3fa54a010fd9528041ae5771d28195ecb4a042a06842a468c4b41f1f0680ad771d0842410f90f70fab8743090401a61a71a81a91ac1b31b41b61b82f2e1cc241303d9485cc2c1304a02a5486010a3cba954906a57712c10a00610068068468868c6946984cbb73f2ec1701886a06b06b46bcd3002e1d141b87cb4b072e1d5241cb8731906e1f10ec10ebfedc439043af2e10c6410984328072ea61241a98dc4b05507416d07516f1cb34017417517617717917a06409874380478c00000fc117a17b17d17e17f1a01a11a21600701a64c1d21f72d2811a906546ea5d064106f16806607007116a0965208041d01881d6a1f6d2c1875db4b0402d0c541cb43109042a1d4a01527310a0549d04281873db1b0402d040c1fedb1090401641651661670b70095425045b05bc0150848106410c43b7f2ea81ba9cb8b04013f16016116207a0db8768072e1d0e41
  | 2 => 0x44a42e4bfa19370ec13b33af3b100cb0cb4cb8cbccc4cc8f1bb345e0cd0cd4cd8ce0ce4ce8cf102672b01be3a122e36022a3a917a1f522f2ba22032436e22232600cb431046cc3989f082280600edb758045f32dd95241752b31b045f6a372de8100cb3130657b6d281221120143f4400f00db7450549d0c281fdb43090403203213223233243253260cb876804400edca5046b4c9cca0cb0cc40372e1011fb2a633337a16b2f42f52ac1fa2722061c922a22b22c27022d00bf0bf4bf8bfcc84c8803f72c410fcb83804598c8cc90ca0cb402e1cc4116b1f72a237650bc0bc460bb3713bf6dcc641fdb730907f6dd0e41224a9b742a048889a089089402f42f52f62f72f82f92fadba95290402ea54c12670edba8804becbf4bf8bfcc9256dcca810b3fdb3219061fb6ce810673740a41e996e874a043b6dda011e82bcb76421904794db4784dac02ea2eb2ec2ed2ee2ef2f01791351ad1362f12f22f32f42f62f72f82f907e2fd13800db98704bf4bfcd1271e61b607a06a06227200653260481b80781e61a922513a2b6ba965390469caa83fa596012bd23b0f70a9edb3219043e0dac7802b88d07842b5d3321bf742dc1b07b7f2de813671b996ed74a04d90d88ac802e12e22e32e62e712b00cb8770436e61e012e92ec2ed2f12f21f5cb765290499cbd00321cd411632a800eb985046803e8cbc8ac90eb96580532b230236133f1a12402ba2bb2be2e078ba0ba4bb01f4bc05fc4d83e09f02a58860110192e5b0cac10623c8d8cb83c65b6dca8100ad8adc18c188af41965b6cca8132b00ad0ad4ad8c9ce2bd26f2e900ae002a594012a90eda65806a76dda81a6db74a042a590a010a64328065b6dd281cb9643904c87b7f2e68100aa4aa8aacab0ab4abc7f8accaf01b00255090132e1b516e00a9caa0aa4aa8ab459cabcac4ad6ea71dac12bafc76549072ea1ce4100fc8750436a1d201edafc8b0402a02a12a22a32a52a61222f52ab2ae2b22f31a01234059049cbc04a032b817fcba9749044fc027e27f2a02a22a32a400cb83704bb4a90a98aa8ab4abea5f712c11281211e81260098752047b32e10c2411231ec22c747ec2a5c86010a8721806e1f0cac1fc3210907b6ff0ec100fc835065f6cca81ed9fc8b04af8027127227427a13216f131170009c09c49c89cc9d09d49d803b72cc1642ebfb6cca410ba27527627727a27b27c27d27e0076321048d0c2330bb00db43504036dcd4100dcb36049f85b002d8c80100b6524040372d18113b102e04dc5942e46904a07d48d44c02f08a849c1e8aa61d7712c1245944f0f0be1b716607a38025949810f7161
  | 3 => 0x50c90cc1ed0d50dd0e50e90ed0f10f51811851b04952a91ac9811bc48cad47a0df86765b42b052902d07bc7d489d2c87d089058ad0b706c1b32dc1b04c992b25bb6d2813233f92ff4a9010a10a50a90ad0b8ae8a9caddd4acc2c14334350dcba8804ca128cbe8032cc0c12fb1ff0ff1fd3210109109509909d0a50a86d829003b2e1810a142c42d42f43043143343600dcb7204036e1c410a2681991f81a0cf0bfc6c41a83f6a5e013f73f83203fa2210f63602a836dd7712c13a32b1321009652406a6dd4a812bc320865dc4b04eab6dd0864100cb745043e0bc4da44b74dc3b0761d0c2411f32fc0f32fd2f000da43dad0f706c1b43c10b046f403f43f53f73f93fafedcb7904f86a6e61e813fc42046f42637b2621f70098746046360445a47e83b6a12011afa85b74b06a12ccac12b409842180403ec3ed3ef3f03f143c00edc8704ee402e1d90106c3f43f63f91e2874b73b043b21da011e21e306f874c32b061d30c6c1b73c30b041b47c1949d06c13393a03371b23a6421c30b04e921b710a8100f84f88f8cf98f9ccc11807c4facfb4fb8fbcfd0c986c0bc108c8c4ec4dbc8d46bc34634651b21a7873c10b046a000b386dc74a046e1d0b0c2c100ef0ef4ef8efcf84f89870f94f98fa0fa4fa8fb1d263b87c73b048dc980e98986ea7722c126222e00987540403f6e90107344a98ae8d84298b989f02a100fda95804036a61410c1e81e19b8dc76a05c1403b43b53b73b83b93ba07b00edcb506a5b712c17ceecef0ef8f80f84598e89d970cac12af098632807b70c8641cb8643906a1b70ec1403aa1920106eeafdb8a043faa560100ea4ea8eaceb0ebcbe0ec4eccef0484ef4bf05a0ae46c4ae06c86e403a83a93aa3ab3ac3ae00eb864043ae1920100ecb8104371cca0106d00edb860403b6d9810eb876804ea0ea8eaceb8ebc03b720c100cb73706e1f70ec1db87309076e1cc64100ed985048885d45dbfb70ca41222b32c31b0448d550bbcbdcba0fbcc1ab06c20aa50098210804031d914165dc74a06e0b0c6c1a9dc76a046e8daca8aa56e0ac12e600dc8dccdd0dd4de0b842590860137b3a41a3864c32b049fc9f6a7721a8136600db8dbcdc0dd0437837d3a13f4330721c30b042d65b71ca8100dacdb1d0b0c6c137796dc74a04fb42f003bd22f23aa9eb86a04036636736836c3b9372378b87dc4b04a388cc036436536636736a1f336d370372376fdba98907faea6241280372e9810782803b6e101a9edb8a0403b6e981103aa5960123c0098652048e88a8033b33c33d33e33f36036123ba9b876a04ca0d90d98d9cda0db4f13b370fdb8739046fc6d47f83b6e1a010edb85804f22506c0986518048e04936dff0ec1651730b05949cc2c12bc0985108042614820172e170c6c1b85c32b06a5add2c1
  | 4 => 0x7fb2a1241228fb84309042a10ca010149949d4a14a54ad4b140db752804032dd4810c74328042e402ea5541a9db75a054ac18c3b71d601dc7fb4b07f729d24100ba75104ff13d5298d0ca7328043b69d6013fb4f5fda7319051f8eb11b0ecbed0c4241013e13e53e93ed3f9961d9281fdba959048ac6e54914994a089bf6dd52411bd3e900b875306a72dd6811bc3e957ee19524100fdca50772bee2c1fda87390432a1d601013b53b93bd3c13c93cc3ac5b53d53d93dd3e13ec1d04981e948c03b2e981fdc87490402ea5dc1a9edc8a0548c3aa5da010eca7680460ecb76807f72dce410edcba8043b72e2012653a75330138938d39139d3b13c54886e948548372bedec10edcb78054883b72a601fdcb43906a572d2c1012f12f52f92fd38829c1cc1d0dacc98ca13953b81a113f108e80198df4cb89b0eb0df0ef12a82e47dc2ac7c42c004bb4bc4bd4be52e3253f03274e41bb7fae281e9feb8a06ea7ae2c14a61f3edfebaa042d02987b02ac04b64b74b84b94bb4bc4d14253654be4e04e44e84e913913a00db87306e372de8152e1f20ec147e0f94e72ad2ae07622b32700dba81040320c4c12e10f12a03e04f3a9b865a043d0f83a1950e4113a42200ed8660594a0c6c12f3012b12b52b92bd2c12cbb73faec15cbd418818d2c92d12d52dd2e52f5435384f8d3f8feae1fb0ec1eb8730907ae1cc641b8ecb3a0403b2e081b8edb7a0403b6e0812a6fec321904032dcc4117800cb873048ac284490bd4ca418c7b8ffc1909ec9f08478127493dc3e04d04baa7b61a810f00a53a2011fd28128803fae08100feb8404bfc1ecda4b9cec803fb61c121296ea7ee2c112ea7b22c113d0fd87480550760690f013b011e11e51ed1f92812852a92b3ae1d0e4133b4e93754e00e1dafeb8a04047547647847a47b3232ca30d3aa2bf47d47e4a71c02e61dc100db97504036e1d41baedb9a044cc03fae9010e7011bd1c11c91d4bf8ced1dd1f52841b928c1bd043949100dba7107fb69d24106a4521292f42f5011b11b51b91bd1c51c8be829d0ca014bb2fa3a02b500fecb70403fb2d4147147347647747947b2a547ddba954907eea5524143100edba4042bc03fae98147f0fda768043fa9da01a7dcb4a069fb6d2811c032e1c41138fec8739045d1f73fb61ce4100edb800403b2e0010f82e32e4010ed0f10f50f91811849e803b2dc81fedcb490518d1991a11a51ad1dc03ae1d413e12fd00cb43304ca82d479cafd094cdc7c8eecba4ea0184043643743843943b43c0f32e52a243f46046146346446546646800fedb10403f72dc100edcb0043c8da43d82c504210fdb7580459c036e1dc14ae12946fe9fdb8a04498bd43fa5da012b732d1bf1ea42632f3a016a0caf51fcee0afe5fb6d2813b22e060042d42e42f430431
  | 5 => 0x405f85f95fa5fb5fe13d06a0b162062262662762a3ac62c47b419a81cd2f01d03b82cc4d84ec4a428c18d413a0750bffdc7439040321d0c126a721da814730a95208042a58ca014ba652710b05483f71c42413f7963c71b05498c4281017b97bd7c17c97d2571cca8195c742a057d97f97ff71fecec13f5b874219059bd9c005e95ea5eb5ee5ef639197cd7d57d97dd7e17e57ecdf590b223a52112a0b000b863107f72d8e4100cb76005d972d2c1623128017917957997a57a98d01f57b97c17c57cd7dd40097641055b13942ac4902b8300b8760058803c44941f4d06d41f57f4a90178578979179579979c2d11bd8c55a801d50d815e70795e95eb5ee5f228037261c107b07a0790f546907e07306f0b807f2be5310a65208055c29b21d68153e6620edca6804325c8601fdca98906a5eccac10ca97680405b75b85b95ba5bc5bd0edc958041843fb7260100fedc7043bd6f1789798032a54815e70a447a425b2dd6815f307f0a052c469016c56c96d16dc0261d0815b95bb5be5e25e61710ec0e60ed0e83320e9016bd6c16c56c96d46143d16f56fd785396e3b71e814e307700fdcb506ea71d6c10e9016ad6b16b56b96c16c48ac021d91010ef0635b25b35b45b85b95ba1370be5be0f35e00e11623f75e35e4177103a57a97a03b729e0100ca762057b17a42e41bc18c1f935fa5f54f8142994c53e42a94b10e91813e82c005a75a85a95aa5ad5e30ec0605af5b95bb42a197e7ee1d0e41874b43b041ec1803a02d90965cb4b0439802a595010740168968d69169569d6a10c02804e019c1d01d439d6a96ad6b56b96c96d4029d904100a7541054a419d6d01a002a551c14a10a10684730a806a06157fb6a5241feda6490403b7298100edca4056cc037298c1feca989056d0032a1801403b721a010edc968043b724a010ab00ca96204032a488147356d4f7425116f2ea1d4e410c87528050a538c1e40570571572575576feda8490403b6a1415b557b57c57e5a0068131fb8754904198361d4a0126b015ad5b15b95c55cd5e55f55fd6e3ee1cc6415b35b1015a55a95b15b55b95bd6e43261da0157257657afdc974907727ee2c1fdc9849053b80325d5010c9752806e1fecec13ec6fee10c6412604b30c95208053c92d5794053f560561562564565a9b765a0428c2dd0ca015ad00cb76204e56456856a56c56e56f4e5fedb74904ddc3b71da0156e0054320050ed40f3fdc75490773ee9e8142b0c75328055c10b14c45435a95db4b050a1d6d0ca81875b43b052b4fa8053253353453553753800ba96506a72dda814300e60cb76480432dd960153c53e00ba761041bd04b67419cefdffda75490432a1da010ca752805b
  | 6 => 0x5ad9addae1ae5aedaf07e4df59cdb81b89b8db901e9a99bb11ec7c91f469dcb8fb372cc8241737864cb3b0406b36b46b56b86b9fdc73090401d0c9016bb6bf6e31786e752d0ed4b31ef1f401ac1ac5ac9ad9c8d7fc1a856b96ba6be6e26e37250653741670b85be0f71e80640b660029509010a5421804294842015bd01ab1ab5ab9abdac8dcd7ec19856b66ba6f00b416b0786eb6e2654730b041910987a101e70ca5408045ec032a550101aa1aa5aa9aadab1ab5ab80150c9014ba0a5432805be4180b6af6b06b26b36b46b86fb1e31e45710aeb87fc3b072ea54a412243720aa1bc2eb00ea95404d9c3b6e96010ea5208072ea592413fbba5c32b059bff70c8241429321724367c76421904bc1bfc067c67d67e6a06a20f06ef5eb59a95a99aa9aadab9abcd91bc5ac9b802901dc4ecfd46e3edd94a4150c72163d72007816dd34cac10c3845ace33ea5c874a046c41fc067b0e63438d5e4614067767867967a67d28953a6bb0cb7328059f99fda81a89a90384a6aa6b66371a60bd6362c3b2a56015760c9621807276dda81c9da86a052c06932bb6e281167019c19c59cd9d59d94cdad19e59f19f59f8d127a5cb74a06572dd2816f20edca58042e1bbc2d032a5960133f63c0c9642807ee190e41c9db86a04066866966a66b66c66e5bd67267b6ed3e16ee57514066766866966a66c66d06a49ae96d99c59cd9d59e59eaa6e596810e45685ea00ba9670475246a9fb7421906996dd2c15700ca652805a909f865439043af72be1ac10661a206c018fd9819859899919943ee1d2010d3b03dd9b1a803e59d12f42a51805ec1946841921972d2c10e7018f99521cec1c865439057a039373ee1a817c3b71960165c874a04063663763863963b63c4365a564463e6606646686690b43d5959e19a99b19d71d950e413b01721711261771660ca874805a85a8958959169c063363463663763955384261d0201558e98f18f9981984f99952e53f4b16662a36128802a1cd4167e67f00b7403045b42e8031d0c4100a8631054f3f72d02410e95218055fc5c257b712815ed16ddc4fb3b057aff7298e416ae5e90b2018a18a58a98ad8b18b95dc0261d10162f63163563963a63b0e63d9aee1ff4ec10bd2f45340d95208055e14d7f4c842416a953323823753152095da84a0402dd0941a87d32b07edc8424157e017fd8818941a83802e18a58b58c42e8bb47017f97fd881890b4f00ca9528059c02d989989d8ad8bd8c04d42a550a01fdc8739065721d281181953842d4ba3ee1cc241
  | 7 => 0x52c9adc07a87a97ae7b67ba7be07842c4b23e12007a77a87aa7ad6b7ba4210906dd0842417ad7b37b706a4297b97bb0eca42805fcb2b6dd2812794ad00dca8507b3f6e2810713ba01e81e85e89e8de95e982e03c01a81b5ea9eb9ec9ecc1b1da0021d0c4106095ab98faea610e413b20670fdc868040321d8012634045a66f13af6780c952180428a572a128101de5de9deddf1df5df9dfdd81cfc299ffaa56e52c12317a07a27a67aa5380aa4403ee0d414402e50dc17aa0723af45295ec74a06e4c8424173eec8fb3b0510ec93280459deb003260c4195c832a04f95a832a05db06e8f00ca833050264459a0f01db5db9dbddc1dc5dc9dcc3e46ed7852ecfdbaa04032ea4410bb22477577677977a77d1b672d4330cb976805a88e2a106647c7ef7a407cc98db3b071d36cec122707fec7fb3b04e8197b1d281ec9fb8b04b00ca7300439948601239659832a058f03b259601ecfda8a072769da81da7fb3b04073d73e73f6201615677b07b210073c73d73f76276476a76e7707aa164232ecafb8b04073a73b73d7605fd0ef103986a1d91d99da18edc88695ec9beddc039dbe83a03c95e1bd83a832a1960101ce1ce5cedcf1cf8b0ca98780403fb718100fedc3043f72a60119cedd81d89d8d3a1bf06883821b2a56813a42f517e00eca87045d19f3721cc241c86db3b05bc9d6f16f001cbdcc1cc5cc9ccdcd1cd40321d901dca954906a56e12c1a95ba4b040210c90100fedc105cc5ccdcdd56612d0ca8100b84350402e90dc13dce8ba1beee0c84241683e5486010f900edc8605cf43b60ca0195fdc4a0657b2128100d84310403710dc184ca32a0770c842413365f800a87330772a1ce4100ca84204cb1df8640c23301be1be5be9bedbf1bf5bf909c7df72a54a4195a432a05bcd9ac03261c01db3210905de5bf9c89c9e56d50a8100ba54704032a5c8100ba4350721f6cec1ca7db3b04021508016e2ba3210904572685ca32a04897b2becec101ba5ba9badbb1bb5bbc8b83c8689bc5bc9bcdbd5bddbedbf1cf15dd8e028da6fd4ea6ff4621a46b36294eb1340fd0f00ef2213301730edc85804722a13600cba93040372e90163b6e3229fdca739044861729d2811abba74219043e5da5da006e56e6737158ddfa95cb2b0402cc84c11fdfdcb2190406be6bf6e06e26e430e89c33500eca93043aa542016e66ea6ee6ef3aa1617306f271acd28c6762087fc7e03e06b4da5cd03c9d8406bb6bc6bd6be6bf6e11f81fc5a61ab3a26e56e9cba6549050d4ec8fa9bc00299488132942a436711903aa1da0133b3a432e01addae1ae9af1af4df8509b85b8db91b94e947d07d5689743261665b6a769ce4ce8ca95fc0
  | 8 => 0x1061901865061986c10184a85e0186a061b8186f061c818730e16ff76f336060a04b1de08c2a1ee8ec1062b418e519abc18b113b00ca831045cc18201c18b12650eca32804aa038c3c825257b212100183c060f4183e060fc1860061881823063845a5ea0bd41866061a8186e5fc0e6060c5cd85883e018760fd0fc0ff0fe00183b060f0183d060f8183f0618018612c6ac9173061941869061b4186e0bc6fa76a128773162063840321cc4100a876205cd44d43b20ca01db8743904ac99842dc3f55a43b2a5a01370731736169cad876a05ee5969cca810a0001833060d01835060dc18397ac1bf0c183d061841862061941866fedca890439c3dc3e018b84fa2f17f4062dc3d80060c41832060cc1834060d41836060dc5a45ac188183b060f8183f0618c18640fd0fdcba8043f499cbe372cc8641062882594ca01765cb3b047883f71da01dc74219043088bc6dc9e418a00e00600f12764f3062bc186f786c40060a8182b060b0183006c060d01838060f0183d5a3131261726001829060a8182b060b0182f2ff007421304be1ca19d01830060c81834060d41836774a87421904183b12d7fc1f6ba87219041873061d01860164007430104261c8201062a1cd001cc80015418a51ccf5e1360628debff6cc8241061f50a32bf6de81ecfdb7a07a7f2a28196ec74a054e407fd7fe7ff0608018210608818230b248021cc80100a87430403fb710100edca2061a61d281feca879054a5ffc18210609418265ab72c12f4680ca832805bc0182a0fcfeb3219047a04a329bacec186ca74a065b29d2810767e2124061c86848f65721ca811f8764060cdbfcf1b001fc1fc5fc9fcdfd84a02e9fe9ff1ff5ff818220bc0bd7b85fa1818631f417c23e1a506194294523b061a12e018740c2061c86a05f9eb0fd82e1df007ef7f07f17f21a56ef4b62a84e20af1ac0ab060cc07ee7ef7f17f417e4b57fc060903d58b25aa1d28117b1a301fb1fb5fbdfc9fd1fe9ff81820060e4a8cb882c807eb7ec7ed7ee7f07f17600a10b57f57f67f77f97fd34289ecc8886e0c88183e0f1060e018391290cb965805be8699cf5be032594a016eb6bd0fca86804032a19010eca8680403fb29c11a4feca73905c9ae9950e41c9ea86a0418240ec9528065729d28101efdf81f85f89f91f95e7e97ed7f17f20e61f600954200596a1d2816b90ca942805c856adff802ea51417abf76543905472d0c283b2bddac11b217801ee1ee5ee83b2a4a0100edca1054983b2996017bf7e17e200dca6705fcf71950e41cadb76a0442cee0a5a325ad418340ec86580772190e4101ebdec1ec5ec9ed5ee5ef5f851dd0d1af6a6d94a810ec6528076d950e41ecfdb6a0407aa7ab7ac7b066d2b2b6e1a817b37b57b76ac7bf6ab
  | 9 => 0x1063ac18ed063b818ef063c08906d088828cf063d418fc062c86d82ec6dc183900b432004cc9f0600b3142ec18b8064ecd91bb9488efc25d0820100974240459c6b41ebf6d082415f10b13e50620613b60018e50639818e8063a418ea063ac183417b0818ef063dc35f71f20b7061dc186e062d02bd3f859400639018e50639818e7063a4183317a426062a818ee063bc5ec3b72e601678cb4db3b04fe43063f02b4ff1f88198186647865a742a05ef04b42b400638018e10638c18e5063982063a018ea063c81864063d0186933b064c8698ed80062fc18e00638418e30639018e533c062959d018e9063b418f136a08df8ce81964061a018710018be062fc18e10638c690ddc18e6063a4ed05e818f2064c03b25da01064b41d40062f018bd062f818bf0638418e2387d86981d47d0dd418e6063a018e9063a818ec3b206290182b1a8060d8192edba8749041928060ac02a1d141060d41863060ac18387bc7ae00ca862043d04f403b2e90116d0c18f9060a8183c061a8cd418390695b8ba843090477610018b6062dc18b9062ec184dbc18bec87db4b0418e94eeba8431905cf83210ca01758432a072636d2c1ec8fb4b04cecee0181da1d880062bc18b0062c418b2062d018b51e7068062e418ba062f018bd062fc18e1063885f1ff8be0ddc4b818ea2f754188eb81824701e83e4dfdebdec018a9114d01e76e1d4e41b87db4b0418367fe060c5cfdd95ffd60018ac062b418ae062bddbc02e1d0c1062cc18b54383e206394f94eb87431905c93721d0e414e21295b4103060b41921a65b32b043dc3d000c80018a60629c18a80e4062c03c818e50f50018a50629818a7062a018aa062ac8801835ca5db4b0418ac062b818b2062d9aa83b294a01062dd4a9cc681a52b31b04186b0c18bb1b43bb0018a00628418a2635773062a818af5b5062fde9018307a5fdb310905e980061f8187f0628018a3062910d329f6d2c10629c18ab062c01826009765104d91cb8182009753280450fb4b4dc8731907721d4e417ea7317ebdb43109040061dc1878061e55dff6d0c6410628018a577c654743b05de9de40061d01875061d81877061e4187a00eca85044e46acbabfb21d24136a061f0187e0628018a206290c98db1ea9bd4bb5f8c836b06389fed5c5ab897743337241273a196c875a054e43f725a01539c95db4b05d880061b8186f061c01871061cc18747e72721fa2bc36600975200432a5ca01141876061e0187a061f9b1322b73667bb7a400b843104b99bb818bb7f436432bdba974905db1ef03fcde5ff14c9fad4ccac1cf725f6d2c1001868061a4186a061ac186d061b84c89061c81876061e8183000dba85076ea1ce41db8742904ec4cec18b81faba9d76b07f5d952416a000fd8750418a4ecafd8b04fe87b40061801861061881863
  | 10 => 0x42e418a42fa0f5673513a8197d067c81ff72d08641a97b42b0772cc424100ecb840418b15e609721080418b1dc87549061cacc6c196a872a041f81f40066a019a9066a819ad066b86bd18419b3066d019b5066e019ba2e0065a61ed0ca814754b4060b10edd86b432a0419240975318042b4986a72e1a8166d72b431a0772dd52410e66eafedb539065b2dca81c97db5b050a80065f8197f066802a019ab066b82a82a40065f4197e065fc19a00668419a20668c192f08652180401948481063fc1c88e42a0acd0d019a40669819ad008654304187a7fdba9854904036e104177f3032d0ca01074a98cb4b0597b2d28100db43305ca507fe00d843704a801bd213d063d019e3063c41f6e1f4cac16fa36fecbfd3b0403f60d4197cb32a07b27f62c10b200196d065b8196f065c41972065cc1e91dca941976065ec197d065fc8e418a57f00e300cb84105b317bf6e1d5241db86549049bc18bb1c3b2e1a01fecb7490419a90fe4357f2a6cb75a0772a612410fdca68040065901965065981967065a4196a7f2065b4196e065c01976dcb87490418ec6ed4a0060b8186506385fb8183106391fb58b36e10c241001961065881965065981b89e4fe8196a748b543a6240372e0417aba6cb85a0616d0ca816f3060c72d370ec12c197e4ba5ff262062f94ed1062ed5daa1f0cac1c87d32b04a90ce16c403f6cd41001939064e8193c064f4193e272066a4196106588196485c432a04196c47000cb437051c162dbe9ae43a9886012d1cc032e9881a6b432a049f772d0c241062b818b4062c40064c81933064e01a4021d0d41008743307fb210e412673e8064e019610619c3955a0032a61c10f80608429818b15f02770fea96807abf7228100192b064b0192d064c46263601934064f4299486010f65218047d41f597f71281100372d04136c100064981927064a0192c23e76f4cefc192f064c41932064e07c9f94182807a34cf72a76e2c17e93a036a34784e0692e9a65cb4b046a0d9c3a994a0106f32f7ea00ea96404025950c137e5e33ac0b30b9161529740a04025d0881529431a061d2cc2c10ec9428072536cec17270018fa063ec18fc063fc1920065a8484186c3b3064941927064a8192c232061addfceb83f72e2011b500dcb4305ca97cb4b065d72d2c10a97528040063d018f5063d818f7063e018f9063e88b86f8b648b02b418fe063fc19200648419240649c18bc7a206590c062e8780394784187d33d7f6064bcef02ad00e607a7b306380ae05e081a9fdb4219043061941864009752204e841fcfa00063c418f2063cc18f4063d83a97b84b048a0ea4db46f0dec181377a3b00018ef063c018f1063c849c196436632d0a62274fe1241a407c063ec18ff1bb0648cf965b2a12817f0060f8ac8183f172640063b418ee063bc18f0063c818f30b80eca97805289cd5c9deac18f9063e818fb063f018fe7ec0638419273b477e4ef064981c90981c01bf6d08424157079fc0183c7f17a30740018ea
  | 11 => 0x10621a347f52f069fc1aa006a841aa406a941aa8060a81aa9362067fc1aac066b87b47b0980be0193a4f117e332743806e9291879400edcb60418b3492c53cdce42a5946010a9650804ccd4e91e16ac183a1eb6ac165109c899725b6cec132b4bd954cb3b041a21061dc197f063bd2992a01af706bd8db4bfcc880069c01a71069c81a75069da597212c1276069d81a78069e41a7e06a85ccc19f806b9c18f25fe063a418797314ea3fd00764210595d0868106ad52e1f80606b8c1966fecb319065936cec195cb32a054990c281476001a68069a41a6e842b31b041a71069d41a7995c842a061cecc6c10638c1973001a64069941a66069a01a69069a8900fedb3053801a6d069d53b819ecdc974390725f6cec1659742a05dc8186a001a3f069801a6306995ca01a67069a01a6a00b986705c815ddc8a596ccac1659732a048baa5f2cec1001a3a068ec1a3d068f81a3f721466069906c019e30a4068a54ac8b01ab2001a39068e81a3d068f8032dd10100cb746041a6106780031d0cc10649c4801a7722857106ab80068d41a36068dc1a38068e81a3b061f81e0182a4ac43e162068f81a610698c1a674fd079321064dc196d062e06b02f41cc1aa507adcba9890772e1ce4147107213cdcb4319042d87a018bcba9840906ea6106410eb008740304021d04c14730fa0fb0c192e0ab221865b43b040068b01a2d068b81a31068c9872e3fb139063cc1a35068e01a39068e81a3c6402e1d041152cdbc018b5b87d43b043803843b298a0174197a0e1cb7ed4b0594f51270e2126001a27068a01a2c063a88068cc28419e80a621080419a40a1521740b05bb81976fedb4090402e1d5414f1853b40b0485d4c281001a20068841a23068941a260638c02a58981289068a81a2d068b803aea4c15370fea928043f03aa58a01a97b43b056b03a9882015589d0428133fad042410019f7067e019fc067f43ad0ca0100cb84405bdccb52b819fe068801a230689002e10cc12e00638c187e52c00ecb4707fb2d0641fec984906a63b52c1fec4319061ced06c1132fed43190721f50ec1183b258a0117b96cb85a052e214ed06c1627531a040067b18a5cc68196c432a0725f50ec146f0019e30679019e6067a148148419ec061b8186c061b400678819e30679019e706c2fa0ef065fd1ec19eb067b4ab81b43b018a9061b03ea5da0143edb8431905282a7f6e28146a27b16a1231770019be066fc19e00678419e3067902d018270627b32f60eb0679c19ea067b019f04a6061f4021950412a9062fc18f506509853280402e14c411d0dc18351a5062b82dda919f50801969067f4196b062fc40b84ff0b9062b403aa5981068be5baa56810019b8066e419bb066f8bc03bc2a02a419e7067a818f016e060ec4b8187c066901b4380b0a7dcb7439048a96b42b0529c18bb062f40066d419b6066dc19b8066e819bb0689401d0c48106498384bb01d0c420146c066f019bd066f819e00678819e30679419e6063dc192427f0a613f062e41a519c1838061c80150c4012f2a1d524126d
  | 12 => 0x14682ed069c01ab7772069947c0006be81afb06bf01afd06bfc1b207e15265b306c901b2606c9c1b2806cb4a850b01b87b54801ba0068a01b7edc7652904bbc1a6c06dec1874a96c74b0418712e906ba025908201009642406a571d2c10e3366427310a0419f9171a9ec86a043b218a01067ab6e18864176827316476706db50e8006bc01af106bc81af67c1ec7f50a01af906be81afd06bf81aff06c8818a406c8c1b63068fcef01b6806c993f95b81e174f50623b007a2070e5b21d28166f4f606189fcd4e81b7347d774064b42c4006bb81aef06bc01af106bd01f1ec81af706be01afb06bf01b2006c858981b246b027506267506a067f01b722e44620618518040bc066f41b27077742b31b05bcc9bc3f6dda01001aeb06bb01af1628229060064dc1af906bf48060c49781a21001aea06bac1aec06bc0b2f106cf41a3906bcc1af8422072067e9c3ba001ae906ba81aeb06bb01aed06bbc21d086012ef06cec193406bc41af206bd81af706be81afb4200707ac06d801afe43b06db9a25c3b86aac87dc3b041aa966e3ec060bcc181b20066d82d41871624225069941830dc7210904182c00c7425058ba5c74b0419fa0feba5804006b8c1ae65fd17206cf058d2fdc86cc2c11a7068fc006b801ae106b881ae406b983b721e010c8765804321d8a0106cc01aef06bc14ed9f93897e13914a11accd81a7f060965b2cca81c96d32b045ad2e0006ae81abb06af01abe06b80b841b2d068a4192657306b881ae306b901ae806ba41aec061b81aed3f24cdd999d3a19f13895c52d7fb258e4167a0679d12f00d0b01b3f461069ed2d9e4661b5b96d32b05e81e001ab706ae01abd00742150401d084412bc064855b81abe06b881ae306b9cfb4e168371677fb87219052f15ace067901b38450a018275a9721ca815d8646bddec006ac81ab306ad01ab8069e5d3ea56b06af01ae006b901b2506884df82201a7f06781956937236e001ab106ac81ab306ad41ab7061d0032cc8c12a22b73e86018fc06ae41aba06af41abe06b881ae306cd98b87b97baa7f72281626064d58bc03ae61c106cc803721d417f306080a8ee5b1d2c1001aab06ab01aad06abc1ab11b858f8c1a72063dd5901ab306ad01ab506ae01ab906af41abea98cb3b041afd064e019f9376061a81a7763761100cb97504da4b8003b261c113b36466a4b053f00fb8730559aa721d28106bdd95cc428100fd877041b290a9430807ee0c424106ca0fdbfb250e41429831a041b24fd742190697250a817f1b96d74b043f729601ecfdb9a045ddd8c0069e81a7b069f01a7e06a801aed067a41aa306a901aa706aa01aa906ab0182e06ab53e1cf83ea596014a747e5b10deace982ec1aff6fe62806bf59fdfb25b2dd281001a78069f4606a95388ea51f80069d81a77069e01a7a069ec1a7c
  | 13 => 0x1ca7eb3b04eed2e01c207ae4af06ffd29d1fa9d36cec100dca31041b73edafb3b04006dd81b7706de01b7906de81b7c3a2eb32109041b7d06dfc1ba706ea019bf06ea41bfb06cfd2cddecedb2bb6de81001b7306dd01b7506dd81b7806de4183a06500fdc82041b7b06df01b7f06e801ba2ca9fd8b0403fb21816a800feca6043fa1da0117287edc3a041b67101abc061e42066a41baf06ef41bac068c58f9aac6dc006db01b6d06db81b6f06dc019ebca9543905abc1a6b06de9aa01b3723913a33d13206bec1a6c06bbc6f81a6f069c01a72069c58f06d4006da81b6b06db01b6d06db81b6f06dc12e81a6a576081b7406de01b7d066e81a29069e41bf053c06bb819e9069ddab91bda9c1988d02ed8ec1be2001b6906da81b6b06db01b6e06dbc1a69060c0fb4206dc81b7306ddd6801aae06eada841b7f101b3953506ea018e463a6a6069060069e4006dac19e7069d5ab1a9402dd08c11b8001b6606d9c1b6806da41b6b066bc19f806db81b720054202041b790699c1a39194b0bdc74209041ba6241a60001b6306d901b6506d981b6806da49c0e0ee47b066bd7f01b6b06db01b6d06dbc1b7106dd41b76069941bb606ac90bc8d81b7706ee01a2a06b9f2a19524106cb15b81a214a072424f9ba7f722810b3528865c74b0419b50fa9528041ba133595ea74a041a3aeafdc7a06a3b71e810fea86804006ce81b3b06cf01b3d06cfc1b60dc86549041820565c874219041b66ba9c86b041942ad3c4ca01a2932d1250631b406de41ae5001b3606cdc1b3806ce41b3a06cf098c19c3851b97bc1b3f06d801b6206d901b6506da01b6956206a94622906db1be0187a4403720d414670a942543a462741a6506bdc1bad062c01a6406bd9898c98d0659c1b6e123069881a241b27ac068e0e941a7fc86d32b07abf2e281530cb7fd3b04006cc41b3206ccc1b3406cd81b3708ff10a41b3906ce81b3b06cfd9b82f19a41b65062b018ae4fd47a06dcc8981a2d7a8001b3006cc41b3206ccc1b3406cd9100fdc8404829fd909d7a01b3806ce41b3b06cf41b3e06d886b03f61da0100dcb7504966522006d8c0361ccc100dc737041a2edcb7309050bc1a3a06bb01a3906bac1a37a86c32b05e801a731fe001b2806ca41b2a06cb41b2e0f05f93ac4205e106cc41b3206cd01b37062f13b01b6706e819807edde4193b06da91d19b2a1b2cec177e069c47f0006c981b2706ca41b2b06cb0ff94c81b2f06cd1ba0d3aa0d8f8606bd81ae37f90eedcb742904006c901b2506c981b2706ca99859881b2c06cb41b2e06cc81b3606cdc19aa06ce18f01baa068c818a12fd069dd1b72e1c864195a872a047ddde4006c841b2206c8c1b2406c9c0372e1417e700cb862041b2906cb01b2d101b35dcb73190419245ef06cf6dd90c64106ab4006bf01afd06bf81aff06c801b220ea9878041b2506c9c1b2806cb81ae3068a41ba1069b81b7f06df41b7b
  | 14 => 0x1071801c620718c193f004210305950842410b66b2071881c64071941c69071a81abeb87410905c88193e07d071c2e108424100764130429d4ca0144a32e06f807f8ca1ac9085acc2a5906014b9071f87e01b29659842a041cab101a610698d086cc2c106fda5b6d0a81065ec0070c81c3806cb47a0c8c1c64070801aacfed8439048590c28196d842a041977001c2e070bc1c30070c41c32070cc1930069f54860c2c1521840b041bae070d41c36070e01aafba98309047ec8a4290706ad41b7c06cb4c22706df402e19541eb87409041aa3063881b2d654983b0400709c1c28070a41c2a070b419fc67e070b81c30070c41c33070dc1c3926b06aa8abc02614881068b4915d9484241069fcfbda801b2706ca41c6db875439041bb2071bc1b75063b65536cec11ff068bcc9c0070881c23070901c25070981c27071c83801a71070a41c2b070b01c2d070bc1c321ef3ae07706c9bb2d0c2412ac32b06aac986e10c42416f92bf26206dc81c6806480cb01be9975db4b04006ff81bff070841c23070901c260709c1c2c070c01c3206cd81b7867a6ec3b47b406dbc1aa81fa1ee008740105d2a1c281001bfb06ff01bfd06ff81c20070869971d2c138bdf29950a41ca65439042d81cc1c21070901c26070a8d2f26e00854328041ae3069eb7108424127e00c43200699710ac123906bd860bc067ed1e41af80fec76807b1d0c241dc8430904ab81a7b063d4acc784888afc78ffb50c24126a1ec1e706db81b61062c9af87b47c07bc006fd01bf5082b41c2166b2b206aec1a722ac2b1001bee06fbc1bf006fd02b01a6997212c12ea06fd81bff06ae4037211412e6069bc1abf062b8ed8a8caa4a91f001beb06fb01bed06fb81bef06fc01bf10a906606ce801d08481241bf306fd01bf606fdc1bfa06ff01bfd06ad8021d504106d9f69d9524117c06a9c9c0989e9818b3067be9fb712810af6c3fb21a01060f432e37b000dc435053a8196f23960006f901be506f981be706fa01be906fa82dd086010a106cc819ee0a7421805dd81bea06fac1bec06fb41bee06fd01bf500b8747041aad7403b6a48106fd0029d94c100a7651045c81a7d06ea029d486010fa65180418a70a6510804329946012b100fa764059610ca8100ca764041b60a74fb3b050e7729d0e41da97439072e9d0e4137d6c1c387e74a000a976405bbc5d0197e066f8261d4601842b30b0545d08281001bae06ebc1bb006ec8aac9c01bb72a8101aa118187020006eb41bae06ec01bb106ecc1a2c06b06ae9bc41bb606eec1bbf0fecba8041a782a6cb4ed3b07b2e1ce417c1a7dfed321906a72e168127cb85d32b041869001ba606e9c406463f06ebc9e41a7200fedc00486bd00feca4049e1fed2001ba306e901ba506e981ba706ea01ba94394bd46d2b0067c41baa06eb41bae06ebc1bb006ec41bb206ecc193706ed90ea1f2e8e8106da81a6e0feca980578d7a9fc9ae03b72120100edc82052e18a72bb722815e906ee41bb800fec8404032a148186ca83a04b8d9c41ab9381abc069bc1be806aecf069f5eb41ae306c901aa906ef4ff41bed06688ff81aea0668c6
  | 15 => 0x41d22074981d274be074a81860065e018a3065e419770759c1b376ee00dc8770418b6ba9ed8b0502bf2e0167241c22063e08f999b6e1c8641663a5cb82a040261c90121a841978db84219049b82d31b0426108201fed3109047e00073a81ceb073b01cee073c018fe1a8067b01d3d073cc1cf4073e01cfd061e41d2063ddb7654906972e1281670b84d32b044ff2dfb4ec1c87ed3b05edaa7fb228126c001ce3073901ce5073981ce7073a4261cc201071980372dd8117f073a81ceb073cc1cf4073dc7a41aff06eb418af7fe00fecb4041a3b1fe268a9feb8a06e1fb4ec1136c74d32b040370c8c11f963e62f63006fb00072ec1cbc072f41ce0073841c2a085e44d81ce5073a01ce9073ac1ced06dfc1b6006e9caa41b3e071901c2c07e2f9071b41c2d001cba072ec1cbc072f41cbf0738019bc070a41bee178135073881ce3073901ce7073a01ce9073a81ced0619d0c01b3d0fecb880419bd2a60f17a17f03a5361073ccbf8187607a0761ced8decf8bb2d08641a65b42b041c69081cb12e43a406ea0aec1b612b22e806ef4bacbb0ab9bec19797a54cbc0bbc0072d81cb7072f3b72d0e413be2a4072f81ce706ea0242b065dcea4192c16a001cb4072d41cb6072e9cac1ce407398da91f81c25070980072cc1cb4072d41cb8072e5b066d44b81c22072e9db01cbc072f41cbe072fc1ce0073841ce2073981d23070f019b706cd8032e61c10f506ed01bea77a6f06f5703e994a0107b0a6532804aac1bb63803ea59013a306eb81b763aa7f2e281a98db3b04036e0d41065b86070accdced81b360a97328042b1dac1cf3071d25d76cec13b6066a41b62843b10b065cf6c6c106d900072a01cac072b436d0ca01fedb41904a886241cb72b806ef4b773301bf6831b40b041b3c00c801c60277272001ca20728c1ca7072a01b69376072ac1cb0072d0206dec19642792e32b606cb0acc0072841ca2072901ca7659873a0402d0c4c1072a01cb106edea62d0ec1965b43b0402e0c4c10cb9628058a60c681001c79071e81c7b071f01c7f06fa03d01ca0072881ca4072981ca9072ad18dbd0da81afc6f53f1007642304fbc1ce04fb6a4067ac1c6136c06ddc193a501b6b401e81b3f00a652405aea5976d2c12710ed96280403b65901629751a058a61068106ae05069f81b6b841b30b061d6cc6c1874b31b041be006ca00071bc1c70071d25d36cec106ef19536cec1071e81c7e0a9742804f8aa5f6cec106fe8a941a70001c69071a81c6b071b01c6f526431a041c71071c81c76071e81b76069b8021cc4c122306fdeea60c64106cfdf1fc072f00071941c66071a01c6b06fdd6e448c3801bb40742108041c6d071b81c76a5c742a041b2f3bb33406b986c40321d8814e57294fb06cecae47f195c84281347bc0071801c61071981baf076082ec1c723b806c919b04334066001c6207191c8c3f42e81b2b083065333263062d81c390f4001c3f071881c642ff071b01c70063850a01ae15632fb001c3d070f81c3f
  | 16 => 0x40075cc1d74075d41d76075e01d797ea075f41d7e076841da307695ef02bd4f50a419f836a4e7073f01ce42440fec928043fb25a017ff521075ac1cf50708c1ce3070a53e80075c01d71075c81d73075d01d75075d9f9c1829075e81d7e076801da2c98ed4b054e5094c06fc81bf9076fc1cf807380ec10bb25fb52c1073801d20073bd9eded1ed80075b41d6e075bc1d70075c41d72075cdaf5122b701d75075dc1d7b075f01d7f076801c2c077cdb81a0768419f1537063f0d90a074bc1de00a567a722073c41c6e6fa1ddb1bd36dc842411e4073a803b50d41b74ed3b041ce5ca5ed4b04807194032a54014000759c1d68075a41d6a075ac1d6d225581c74075bc1d71075cc1d75075d81d79503f2a56017b4075e9d96dd2c1075ec18b1b87db3b0419e867e00fcba404bc9eb76a04192566f074901c7b341d23141d222d8aae1b4cac11b973e0a4eb7fd3b072bfae281001d3f075801d62075901c6120a075b01d700a11b6001d3d074f81d3f075801d61075881d632a8307ec1d69075a81d6b075bf6e1d0641241c28062a018eb067841daf5f26f1063fc1962077811e81a2f071a41dbe26732a074b1bc9ea9d8002594801db86439043fb256010cb86580727ae1a81c9ed86a041e61974cac11ad001d34074d41d3a1f2074f41d62075981c20ca9ed8b054ec18f642f061fc0074c81d33074d01d37074e07c06b41d39074ec1d3c074fc1d60075841d6406b981d6506ff83fb29601edfecaa046c03fb29a011ac075941d4a201bee06de9d987a01da20669819f106db5b19cf41bf6070f52d9f981b352eb6b7a6c874a041d760709c2950820106a841da32e306a801afe426310a041afe963db1b041be7001d2a074ac1d307361a57fb074dc1d3863c00b7645041c2223d001d28074a41d2a074ac1d2d074b99e01d32074d01d36074e81d3b4f2061d019ad06f9c1d7b581c36075f41befdc76549041c291ee73306a88ef818e917c3a417e001d260749c1d28074a81d2b074b131e41a16762c1d2d074bc1d300987618041d37074e0f99e85cf0021d0941874b83b07721d0a4177d06cb01a81da8b872109057f5cb41d69ecb3219041da562d0076211041a67073ac9d81bfa3fc073b4fdbb63ecec15bd96d832a041d73001cfc073f41cfe073fc1d20074881d6f247072803177074941d26074a81d2f06d9d9bda90262e066f8af98a41973075d01c297ed1f8001cfc073fc1d212b9176074a41d2d62d074c4f881b2706ce5be073e16ad071e5be88ec0073e81cfb074805d41bbd06dcd5d81c2a074841d230749c1d282267225ea873b70b05d9084241065bc1d60724066e81d6e069affb6dc241069b00073d81cf7073e01cfc66a1b41710c1cff074801d24074a01d2966806f881b61074b01d7c67e1af628065b419b806cd01bef00dcb73048a5a9c0073d01cf5073d81cf7073e41cfa1b216f664073f41cfe
  | 17 => 0x1077942063e462dad40078881e23078901e25078a01d6e062ec1e2c078c01df7073f1ca01e3cc9eda8a0769facec12aa6e296da32a05eb00077f81e210789018f40799c2a1cca0106b9018bc141e6496a832a041df37a91882f1ed7fb3b040077e81dfb077f41e20078881e28078b81e68063c01e63ca8eb3b041e606ab077c2a5b6cec1a9d876a043258c6012ebc9ed76a07fb5cc241001df3077d01df6077e5ea1af54801cb6072fc1d68077f41e21078881dbb6ba079ac1db506d91fec1e61077a81e3c078e80077c81df3077d01df5077d81df7077e1bfcac09b41cbe0e1078077f01dfd077fc1e20078841e22078901e255fa0bf070f52cc1e2860183b00dcb37056075e81e69078b1bd81bf6074bc1a61074c418b81ff4c032e15810cb542804036d5141301c2c00edb35041bf900dcb71058ec9921cecc2c1076b4329886010c03b7248157b66f074f9ac1ab4ea80077a01de9077a81deb077b41dee2a6263060d42dc1b8d0fdcb78041def077c41df90af0770fec978042cd3bc1dfa075bdde4186377b6f606fac3062d81e38061841bf053f078bc1e2d06fc41b361b3a6db42a040077941d337e37eb3244aa0758800778c1de4077941de60779c1de8077a5dcc3fb6d6010afc7edb4a041abd070b4187a077a41deb077bc1df4062dc8f018bf00e985505ed4c077d01e32074802a32176d2c1060b5f983fb21601074cf21facec1269001dbc076f41dbf077801de1077881c7f077901de6077a01dea077ac1df0075941df206ef81caf06dc5db01aa56e9062c81d78078a9a901d7e075f01d7d001dbb076f01dbd076f81de04b20c65218041d6c074f89e08d41ca647b23a061cc1de5eca654905972a528165cb84a041cb7078a8182000ca960041981861c9edb8a046081ca80c1daf1c0076d01db5076e01db90708c186d524070f901b5001db4076d81db907298ec0ee41de1077961ced02c1219730a040076c01db1076cc1db667a076ec1de2075e1fe4182b070a8182c078881bb50728c1df9077dc1caf1832a48601219740a048650c2814b1a94db3b041bb8001dae076bc1db1a9b732a06a76d0a81076ec1b696a5a9d832a04306ecaa76cca8106ec81bb3174001da6076a9acc1e2b0a9072841d74001da5076981da8076a41daa061a41df5007431404ec41d7967e00a976506a5f6d2c153a076a402dd0dc100ba737041c7f6b50df99fa01e2562a22a077a25f68ca81075a00075f81d7f0768401d085c11b4165073f81da5061d81db10779139c36a10a01001d7b075f01d7d075f81d7f076801da106a3c8e47d81da5076981da7076a01da9076ac1dad068073a9f901db6565372631072e41d240fecb98041c7c1f12621b5207c824290e7073e01ba1073f81d2c1f4073ecec46aca2c0075e41d7a075ec1d7c075f41d7e075fc7c48ddfc01d6e0768c1da7076a41dab7654319055890b81927067f4dbc1dba064b81d21073a4192b00d431304eac19b29fb52c1a75d32b042ac6070b450709e5b29d681
  | 18 => 0x41eb807ae41ebd74b432a041ebeb874209041c3e079cc1efc076941975ba74209041e6307bd81881c79001ea707aa01ea907aa81ead077dbfb6ea641076841ead064fc1eb307ae3276ea28106a22e064817f01ef7060ec1eed07bb88f41eec6bd076901da5001ea407a941ea607a9c1ea807aa41eaa362063c45cd212a064f41eac07ab81eaf07ac41eb207ad01eb607adc5b01fc5c41eb807ae8196c0758c3c018ed0c95328041ced06efc1caf075f01ebe063ac1db900b7313041db03c1df12343018a600c9524041cb2a95b43b06a56cc6c1075c802d0c0c10c95108044065a41da107bbc18f80c92108041ee507b8ea4acc6c1079cc0079fc1eea632517430a04325d4601001e78079e81e7d529741a058a81ea407aa01c7b432077a14a5cc6811f747b001e74079d41e76079dcefc1af43a822607a801da107b9c1d7606cb41d77001e73079d01e75079d81e77079e01e79065077981e251620f9331064b01e7b079f41ea007a841ea507a981ef9077f1316007a9c1ea9eca8739041ebf77807bd81ee4078f01ee507785ec01827302184e82f81cb006eb81eea0779c1be3079a40079d01e7516032f062f9ac83f72a20113dca7ed3b05e8818bd2e707790036cc8c1001e6d079b81e6f079c01d7ffeda969041daf32a062e41e76079dc03f7290100dba93041ea200dba760403729cc10688c1e3d07585e98df1aa44901b3b0637f67fe001e67079a01e69079a81e6c079b421d90a0100a76450419fb3232e0062c81d31063f81e6d079cdddc1e7907acc1d3f76b061b0182f07ad81804b4182e065076a1c9f1b69d2817fa0c6430806ea590e41001e61079881e660799c193707aa9ea81942a1d96010a8764804bf4ae818ac074ac4b8394a077a01e6a079c41e7577166712c06fd52062a25d2a0ec12dfcc7061941d3a672644981e2e101e35063d003b6a1c107b841a207f3c9d876a040078ec1e3c079841941901bac0799c1e68079a41e6a06fbc19fe0c96328041b7012507af21936cec1001e38078e41e3a078ec1e3eda87439041d3206bf81e61079a97fc18418b206ec01e7e078c81e2e2bf1c0078d81e37078e41e3b078f0036e0d01073e1f94bcc18a2074858f44881e3f079801e620798c1b3d071cc1d2e06fa01dbe061f8fc41ead076a81c3a07ae418a30907ea66806e9818b0078b01e7c001e35078d81e3a07a9cfd41e66061ac0078d186fd7e800a983305bc40078dc1d2d95a742a041e620619c0078bc1e30078c81e33078d01e35783f82d4bb4aa81cfb078dc1e39078f41e610fc6370798c1e650759dd841d41be572b076e08060d81ea1062a81ca9074a81925079e17ef2a36cec1079d65729928165a832a041b7ca64db3b047f018a9b60ca81a6db32a042900078a01e29078a81e2b078b01e2e6ae2e6061d43d41c77073ac1d3106e078bc18e1078c01e320987638041e35078d83bc3f725601070b01be606b6be078e801d8c4c172100ba83705d976d2c16e27387b844abc1ea8063881e6b281e79
  | 19 => 0x54c419b407cc81967074bc19ab066b0192507ab89e81ee8077f81ef8675feb4319041f3706acc1f6d07a9b29fad2c107bdc1dad076b81a21269cf6c6c1067c81db7076d01db6001efa07bec1efc07bf41eff07c8080a81e97554cee01de607c881f2407c981f2707ca81f2c076a01ea37221e7065a019a5066981f2e075f41dfc7f00669c19a8077b81dfa07bd01dac077b45079a81dad079ac1df0079b01db20688ae90c4241edafb4b043690ca01001ef607be01efb067b01f3f6be0b806ab01f26ca8db4b0419a6679067bc1ef0a75db4b0419eb079981dac2f5001ef307bd01ef507bd81ef9098731804280785534b3b036d076f81efa07bf01f2407c941f2877407881be86fc197d07c981cf406580197f07af1f077fc1d23067881df207cb01cae0769053ae060901a018f907d90196d075b01ded07cec1df607b81af81f39077dcb8818b107bb6997612c137924329d0a0162a731a041822001eee07bbc1ef007bc41ef307bd0186807cc05b81d38077841cfa0779c1ef607be01efd07c801dad1bd07106d27042207c881df2077f01e3d077cc1df4a62b31b041df4065a3fadd0e4107cfb2badda8107cd018aa07cca9976d2c10eda62804007ba01ee907ba81eeb07bb81d86dc5b8b0ce98d8c1db4066841ef007bc41ef207bd01ef507bd81ef707be06d45134061e01bb1065cc1efc064d81aa300fec940419bd065d14074f01e6107cd41e3707cd01de706f8c1c7c078e01df50728c1d64077a41d79077b0ebc1dbb075fcc886076f59c01dbf077b470b11fd063b888c007b981ee707ba01ee907bac1eec0741b516c2772550a413a3360065f81eed07bb81eef07bc01ef107bc81ef307bd01ef5446caea76e2c1676066b01ef8064b41eff66a14187406eb44c01a7f066e85d01e3e07cc81e3407cc772595241071e01e34077c41c7f075801de5075d41de83ab076dc1d7b2fe0ca8628041db866b076e81de800db313042ac7dc18e81fd001ee107b941ee6076cc1eee07bc819ae07bd81e31073f819adc9db75a04007af81ebf07b801ee107b91b3c6b4590df0192b076a81b0197707b981ee807bb01ef007bc4b1ab1a60b907bc9db2a5681075f04a419a40818f407cc01f32077ac1f41f2a001ebc07af41ebf07b881e2b07b9c1eee074fc1925081ce1598cd6f96fdc844c4007af01ebe07b801ee1066e41f2b201ee907bb402a5d5415e9078b0207ac49c44e41988d93b4007ae41eba07af01ebe065bffb6a5e41c7da94a06ea50c6414772548641ba9521904196d06000a9544043250ca0138f4b80719d8881d3c5ff065cb276a128107be0007ac01eb107ac81eb307ad41eb6736075b8d065c5bc037254a0117e135065a01eba07af01ebf065dcdac3ec5f0d063e018b3a95db3b04f07ba5e8c40718c85fe07bf81d38666065b0325cca01077feea5cc6412ad07590007aac1eac07ab41eae07ac01eb1076e01eb3
  | 20 => 0x107db8193a06f06594186f0c193b0a09418ba43907a9c6b83fb6a201001fab07eb01fad07eb81faf07ec7b6dd0e4107ab61adcca81db7eb3b041fb0061c10d01fbc07da0007e9c1fa807ea81fab07eb41e01ea8069801fb507ed81d3b062d10cc0258c9015350630fc96580727fb6281001fa307e901fa707ea41d07068f01fac07ec41fb207ed54afb72a624167e07aeaa7fb62812018c036e0cc10709003b60d4156d0fedb98041f6024bb41ce67b54e7001f7d07df81fa007e841fa207e8c1b81c64dca964907b72a5a4107207e941fa607ea01fa907dade883fb72e01765d32b05d936cec13e707ebb72ea5e41ed321090418a33eb2b107fb81a67001f7507dd81f7707de01f7907dec19818af069ac2a1d8a0117813506107f9c1fa607e9c1faa07ab01ea30c54218041928061bc1e6f7a722e0678418ff0708cf6bc701f353803b72dc1edca83904181317607a9ee1fa0ec106ce53063f402588481eb765490478045403fa0d414b72bfa2c1063e859c007dac1f6c07dbaea78cac1dcfebaa041f73164765e32b077279dac1001f6607d9c1f6807da41f6a07db17066c9222107ee41f7007dc81f7307dd01f78472bfb6281063e81f2607def61facec100ed87504fbfb5d95241764b32b041e626fe063a818ee0fedba807b6e1ce41063df2bf6e281864b32b076dff8ec1c5d864a07f8c84241d86e32b04007ce41f3e241f6607dabb61cc24106abf1761d281143fb71601001f3407cd41f3607ce85068a84e03d43d81fa707a8c1f3d07d981f6a23d07991ec01bb806ab07c03fb6e20162fdcaeb8b07b6dcc24106398197d765062fc18e7001f3007cc41f3207ccc1f3507cd8fb8eac1dfc4cf07ce81f3c07cf41f3e07d881f63072a41e75064d41e3f07dc81fb46bc07c80b0728c18fc07ec9e8418ec072addb8e94e9c3069c89078f81ea3081a2607de45072801f77066ac1929001f2f07cc01f3207cd41f3707cf41f6307df41fa1078fc1e7e001f305aba9c865a041ebb001f2c07cb41f2e07cc41f321443ea3cb07cd81f3a07cf81f3f07ad596550a81072901930078e81f6d078e419a9075a01e7eca9d76b04ea818ba06eb9bd01e3a079e4007ca41f2a07cac1f2e07cbc230807ccc1f3607cdc1f3807cec1f3c07ac81ca2079b81e3807dac1fad078dc1f3f074ac1ef907da01e7c0759c1dfc778283fc1d3513f2f607bac594580007ca01f2907ca81f2b07cb41f2e006542704f94a07ccc1f35079b01f69078a42e590a01071e761950e41063872a761ac17623a40638f2bb61a816ef06b98007c881f2307c901f2507c9c1f28066e0f80df41dee141f2a07cb01f2f07cc01f3107cd01cb607cd41e676220649c1cf107d901f3607ce12f81d286a906e9c1ef2062f419a007d841f6f06b8c18be067cc19f876006990e881c72062c81d60077eddc43e03298ca010ca6428047d41cf1a63db1b041cf1076ec007bf81eff07c801f2107c8c1f241ed06165714ef0de41dea07c981f2807ca41f2b07cb01f2e07cc07ac196c066a419aa075a1a941d24
  | 21 => 0x10a39c0372e9c107db96236e5086410fa9428041c6407ec402550981a9cb74a048b0bdc00a0ec283c0a0f4283e0a180286112c074f41b3123f1fc1fdeb874290428660a1b4e06ecc1c2300a87420428bf060d81f670ec0680a2f41fac0679d78828bb076b01db22290640a0a7ae190e4106ca4bcc3e4c843d2ea761ac1ed865290400a0d428360a0dc283b1fa062d372bb62c11230a0f828620a19bb61c8641181bfc060c01bf40e606fe819e10e27800a0c828330a0d028350a0dc2838123069f80372a54100dca900428a307dfc60a0e8283d0a0f828620a18c1d330679479c1b260a2d81beb06c801864062bc3fc1829edb7219041fffedc8739041f6406e9c1bf7eb872190428b107cec3801fa0061f0183d12e228eba64390439000a0ac282c0a0b4282e0a0bc28300a0c43f01f770a1f81f7a0a0cc28340a0d428370a0e028390a0f4283e0a080283f0a1e01932064c428b1065a5f981a028af07ce4032a61410eb0a2b01f7d0c521080419be0eb07688a13b729ce41074ac1837061a41901ff81840a2a019b700dc952048881cc2fc1d4183306b0028260a09c28297819bc073b41abf06b073e41bef5400a09428260a09c28280a0a8282b0f6060d01f7a07ba0019508c10a0ac282c0a0c0283207fd036590a01068a0036a61c10a0d828a40a288186300da952041fb5066c01b47f01802e41f370028200a08428220a08c28260f1069b03fb722010eb0a1c81f6e06ae028270a0a4282b0a0b0282d0a0c428327f86f20a0cc286c00c542405fe419b37b90a28867fb0bf0a283176cca8107dc82fc32a542010a1c15e3b6cc424152f073b8807e9c19b11818e3066ce196dcac1001ff907fe81ffb07ff01ffd07ff81fff0ea07f8002dcc9c17300a1ac1f6707d901ab10a08028240a09428260a0a9fc41fed0a0b028650a19818fe7f3064d9ecc287c7f5c5da74a042e028797f5edb7209041d32edb421907176dd28107bbb1536cec106497add086410670a0d019f906eec7cc03725501feb32090727fae281dafeb7a041a83f6a1a01c96db4b04286c07ef0007fac1fec07fb41fee07fbc1ff10a0f819e506906a901ff307fd41ff707fe41ffd07ff81dc19a007ffcf9c1dec07d9418f20bd7ad077c9f07be81e41bff06480407bb11dcd31096ca32a0437259601001fe807fa41feb07fb82e40259494106500edca3041ce907fb81ff007fc81ff407fd41ff8072175eda8739041ff90a0cfaea1ce4107e981cb207e9419710d9621804306fd81fa3061a819e1065c818ab1be3c1f7f07bd9eb86a041ef8001fe107f881fe307f901fe507f9c2c81fa80a1991b41e6f07cb42cf72bacec1069e41fe807fa81fec07fb81fef07fc81da0b87eb3b0403ad0d41a87eb3b041fb207fc4282b0638c6eb727ae2c1dc5eb4b041ff507df418f007df018f186ca32a04037214010fed858041d65b61d28195d874a041c66066c83fb6560195ca32a0767aa1a81d9ea76a046b6ea190a41ea7fb3b0437219201dcfea8a04007eb41fae07ebc1fb007ec41fb307e067e41e41ef907f07ab41c7407ed41fb707ee41fbb07ef01fe007e89b07f841ffb062cc1fe707876807dbc706e
  | 22 => 0x10028e10a38828e30a39028e71b27b10828e90a3b428f00a3cc68c1fe30a3d41c6b060e018370a4cc4e01bb71b006cb41a792a6069bc286f07ef01fe80a1c439c00a38028e10a38c28e40a3986c418420a3a028ea0a3c81836062a828f4071a86b8293213706ed86bc1b2c2a5069b81fbb0a4e01dfc0028bf0a38028e20a3946c0181ec01b780a39c28e80a3a428ea0a3c418a90a3cdeec1b2807d881c6906ce8183607ce46b4293107b901bb506fc372a10e411ad061bc6a9440d2ab06bd432594201139069c8325d0a011390ee27bc9fed7a07b61d0e4106431080464724790b1c5d872a07175d0a8172ed74eb3b07facc4241012951f01a6196a842a0400a2cc28b60a2e01ebd064210804019084810a2f828e207ae819bd068f41fe82a3066b09f800a2bc28b00a2c428b30a2d028b50064324059261ce8106c901b660a2dc28bf0a3801fe543606b901eb70a4cc1de9066a41965649832a0400a2ac28ac0a2b428af0a2c45f01a610c9641804032591010ca9648043f25920100ca986041afd0a2c0e8828b40a2e028b942f0076411044881fbd06af01eafed8741904292a1320c94218041dbf2ad065fc9db176a528194a832a0400a28028a10a28828a30a2985c428f307fbc2d81b390a2a828ad0a2b828af0a2c81e340a2cc1d862670a4982e03f050fd068d418b4ba96319041a350a48c1ea506fe3b61cc6413730e30c54208045a45a000a1f0287d0a2885b43e01b350a29428a90a2a828ae0f90fb77813e0748448c1be80ff0a4819a84e81a323eb1818b362000287b0a1f0287d0a1f828a00a2845b028ee07fa81c4b0a29028a50a2a028a90a2b428ae13c605a41d200a4848c81c7b07ea428ff00dca97041fed076a070f912166814286ac96d74b076ea59241ed74219057fc4d43dc00a1d82877dc96439041de80a285bc828f733c0028740a1d428760a1dc594192a00dba950428e606da48d0cb818aab9d876a041a2712e130060bc4c400a1c428720a1cc28740a1d8287707f8019ca062d4287a0a1ec287d0a1f8287f0a28c28a406d9fb6ea62411320a3d818ef0dba65805dac186806bf01f700628c1f740a0fc206213e06fa01fa506307df428f307f8828f1061fd80689c18e726a17012706400286e0a1bc28700a1cc287413f06ae84e82ea1da0106d8c9c48b88bc28e50a1e4287f0a28028370a28c4bc1ff6067ec28f3068943901e23edb731904282800ba743041f790a3bc1e3007ef818c28ed5e7077908ec1c4c981f63127c5d862a07b6190e410028680a1a4286a0a1b0286d0a1b84e4282f07107edde5c28710a1c828740a1d428760a1e8287b06cf88b428ee0618540ef636dcb721904d5ee0c187b129641da30a0ddd8c19f50a2981d7d0a2a428e907d8c8bcc883fb61a01328123061c800a19428660a19c286a0a1ac4d84983fb6de010e713200fedb40419b30738c3fae120107380286a0a1ac286c0a1c02875071841ce7060b0c9002e611c10e1
  | 23 => 0x41ba10a289a060f41cf406f98282e063841934061b148028ed0a3e88e029b307dc067654f414c0da9428054a60c6812f4061aea532cec14ec3c00a59829670a5a08dc1b8296f0a1f428640644b21c18630029650a5a81c81e670a6d418354f707dade81cacd0029640a59429660a59c296a2350098736041901fac0a18c18630a7a428f538296b0a5b029754c1ac1b7a0a5df6ea60e414e50a09818b96b9061f13e029b42230a3c829ab293d0bb01bc473d0a183b6a5ce414eb4ad7c183e00dca620400a4fc29600a58829652300a490900da962042827060bdf0a59429700a498bd0f381bba0a08829b00a1eea57212c10728429a6fdc843904297d07eab6bfb2281ec874390400a3a84ff6bf2e2814ef0fda9680400a4d829370a4e029390a4f089ee5950e4152ec965439042834060d365950e41501baa0a3941bec0a4ec293c0a4fc29630a59402e618010dca968041f620fed96805852d072f41fb307fd0286b6a7ed9543907b7260e4107ad0287fedcb30907b72cc6410dc96280401d484c14bc972b31b04358ad1c901ff2a6d952a0451800a49c29280a4a87e01b7807cb0025d89c1ed9743904292e7f60a4f419a8eda9839043fb69a01a6d975a069b65ca8106d91bf01fba4b04b10029200a48429220a48c29261f15818829280a4a4292b0a4b4292e0a4c02932064e029340a4d828200a5cc297207c881b7b072a81877063a81f7a06fd87b9ff01c311ef06da432a58a010fca9680418af0fedc68041f223bf1b90642c30a2b4196b453e8319482012710a1b41fb40028fb0a3f028fd0a4847b02e5fac197d0d87658041bb30a4b0292d0a0c82830062c04fc29a00fedca8041b3069e060cc576e0c621080403194901c6d872a04876d07aac3f000a3d828fb629741a0429220a4992981efa0fa72f6b40028f30a3d428f60a3dc28f90d876480450a488292407fd8292d3390975218071b61d681c65db4b041ebb07a901e2b0028ee0a3bc28f00a3c428f4064f19525cec10a3e828fd0a3fccd2ea5cc2414e907da4283d0028eb0a3b028ed0a3b828f11bc3030a3cc28f40a3dc28fd07fb420a3fc1c7507d9418b50a4f5f9c1be106de06e81feb06cdc286f06a8c1fef0a1e400a3a828eb0a3b028f00a4f41ac28f40a3f4286e07ea46dc6f000a3a428ea0a3ac28ec0a3b828ef1ba2850a3c428f20a3cc28f50a3dc28fb0a3f078c1feb1aa0a61b70a70a3f4296f07ef4a801d300629108418b300a8760041bd6c0192c0feb76804293a0a0d8196c06a983d81fae079894c41dba062901a220a2dc6981f246b5cafed7a0429280713a107f8800a39428e60a39c28e80a3a828eb1828ed0a3b828ef0a3c428f30a3dc28f807f9c28f91a70a5ac1fb90a2bdf841b7206ed41fe5073a01f770a4e81fea5a106ba450a0d0223e0a4c819ec067ad7c818ff06a90192306a8c29275f90eb07efc19f8069d019262370028e40a39828e900a8764042a194a01064981fbe06a842924064e82870
  | 24 => 0x42a730a8a8292d0a6e880a8a42a3a06bcc2a6900743130428fa00ca7330429680a4f81dfd0a4cc1f641fa0a5ec49402cc40c11364b71facec1670742cb1b04283fd9eca8a048cc00a79829e80a7a429eb0a7b0adc2a2f3ea3a7068a803fb70810a3841eac067e429f80a7ecf07cf81fb40a89c29b00a6d429b20a4e21532cec10a6d900a88028f207fa81d3d10187fadcc641075ec1c50982831ec873190400a78429e20a79c369902013429ed0a7b829ef0a7c81f74647310a05909c42c14b30da632804021cc541871b10b0698f2c6c1edcb1090400a6e029b90a6e829bb0a6f8aa41c2f44c202e429e00a78829e30a7a829eb4c38029ec0a7c0192e0a1f01d62064bc2a3e0a6882a2a07ef41bef0a7c82a213a55610a7d429aa1d406a94293119a0a69cea418f80a098292b0dca65804196dd94864156f2eba64cb3b0520da64280400a6cc29b40a6dc2a029ef4b40a6f42a2b0029b20a6cc29b50a6d829b82a30a5dc296d3429bc0a790297a06ef819280a1d82a240a68429fb0a690a4b30a8a800a6c429b20a6cc29b72a2060070a0a142c81c6a0a6e829bb0a6f029e30a7902e42875074ec19280a8dc28af1f60a3a01be80a60631d4e81901f2437e5671e9739964cb3b053caa7fb5e810f75680fb06c8c3ea975d0a810029ad0a6b829af0a6c029b10a6cc9f802cc8541061f0187d0ad1429b40a6d429b60a6f829bf768068bc2a240a2e829e00648828700a0bc1d360a8c81b200a3fc29fe7660a48429f55780a49446c28e373473a0feda58048ad5ac3c81822a5d872a04027a0a5904071e8297b1400a6a029a90a6a829ab0a6b429ae27907fc42a42a2e6429b00a6d029b70a6e81c700b006efc29fd0b96528041daa0a1b829bb0a2a418fd0708c286b074c4197a06d8c28ac5829f90feda9804286f0a7bc50a5e028ad2baecb7439041c760a7848069c93c418a206da45476badda810a1f0ae437218a014400a68829a30a69029a50a6a028c187207ef429aa0a6b829b40a6d828a40a1981d2c063e4296c0a7d070a6f029eb0da65280429be0a5cc19bf0a4c41fa73a9972cec10a5be9d32cec1060ec37298a0107fb0369d0a012af2cdf83a400a5f0297e0a68429a207ddae876a07b69952410a6b21d3acec1e8743190402a194c106fcc283b07484036a19010a5a36bae1a810a48c29b70a494387b2cc42410a5802963072e01fe20698773fae2810029720a5cc29740a5d498c1cc1e3937c0a5ec297e07a00dca92041bed0a0d42e0286f73807d9d2f428730788c1b350029700a5c429720a5cc29762610a1c1b071061841c290a5e029790a5ec29a2060078067cc1cfd06fb0283407fcc1cfa0639c6d42920143725da01181f74974cb3b05eb829a64e10a1b090a3fd2e81893e01bb1974b31b05fc1da028264fc4fd00296c0a5b4296e0a5bc188286c0a5d41be90da9628052dc286900296a0a5ac296c0a5b4297023b06b07ecc29f00a3f151c183a0a1a8186a0708c297c
  | 25 => 0x107391fd0b982a7c071d02aec6bd071ac50a5901fb913b07df02aea0a1b01dbf1e92ab0a5f56a09f82f02929761d28152406f814e5fd54e8283652d963cb1b042836fecb1090400a9882a630a9902a670a9a0ccc2ab50a6c43c85a81cfb0a9a82a6b0a9b02a700a9d0a064d4b882a786b900b731704032e61410a4f81a77edcb719044d02abb06a8c2a432a40a5d96849dc4f42c01fb3a6d874a04784bedee86a800a8f42a3e0a8fc2a620a98c2a670a9ac2a6f0a9c02973076d81e260ab8c296b26c06ec5f9a9b2dd28106eb89d01fb006fbbae590e417e0dcfeb9a0400a8e42a3a0a8ec2a3c0a8fcca81feb0a9802a620a98c2a650a9982a670a9ac2a6c0a4dc2a6f0a5c42a240a2fc2abf076e428fe07cd02abd0a59c8b028ff0aaec1bad07a801bab2fa2fb301f717e707eb036e596017b4cb8310907b70c424123ca98dc3b041feb7b6a5db74a06a76dd2810a90a94208076bb2e681da9ec8b05e9403b21d416400a8c42a330a3d81f2107a8429fe002a2d0a8b82a2f0a8c02a332fe3e40a807612e0a8dc2a3b0a8fc2a602ee0aa80297c1350a98c2ab32ef0a7a0282f3c032a5941281f270c94028f222c079d836a5420107bf89dc2a7f0c00a8a82a2b0a8b42a302c1ef10ff0a8e029656a1002a290a8a82a2b0a8b02a2e0a8bc1ef00a7e42a300a8c42a330a8d42a360a8dc01950dc10a5942a3c0a2b9e902aac0aaa88981e7b2670db8658041d7efec3109059ec1fa36f00a9bfb2194e410eb002a240a8942a2a2f507f0720a8ac2a362028e92240a5849c000a88c2a240a8942a260a89c2a280a8a4bd029ef0a7a01f81eea1fa070bc29e00a8b42a2f0a8c02a310a8d82a7f0a1cc29f30aaa42a6c07a941bc1cf42b606e0a9ec1f39077b029760aa9656990a8106f06dbc1e6cdaec86a041dac465068b400a8802a210a8902a265210ad06e078dc2a2a0a8b02a2e0a6f02a3607f94377c0029ff0a8802a220a894bc04801a01ee60a8a42a2d12706bb029780a5b82a3514306d07ddfb2dcc6410a5c4292c0029fd0a7f829ff0a8802a230a8942a270a8ac2a2f0a8c02a310aa8c29e706cec20a5c0292b0a28c2a6a0a7bc2a660029fc0a7f429fe0a888bb41f740a88c2a260a8b82a2f0a7b428e107dd429690a4e49a000a7ec29fc0a7f429fe0a8802a212ec3d70fc0640a3ec2a220a88c2a250a8982a270a8a02a290a8a82a2e2ae0a8e802e5d8810a8e0194296906fa41bf40a8b82aa00a8f01d310a798296d07cc028f60a8d029f70a9f02a680a99c2a760a8dc19f63c372a12010a9dc29a9ba84219042a783d4b42a7317b1d082414003b29d41fdcb10904f0a9b839800a7d029f50a7e850a7ec2a26160076f767fae281dcfeb7a043f65960107aa400a7c029f12e167700ca735040329cc410a7d48188e828650029ed0a7b829ef0a7c029f32be0ee589072c01cbd0a3b41eb40a7d029f50a7e429fb0a880293c073841fee0a8842a23
  | 26 => 0x5d9d68c43a2c96e32b06e5b8cac12f10a0002ab80aae772ff8ec136b075c1ff3727fa2c12ee002ab50aad82abb0aaf82ae30ab9c2aeb078b440a7b01da60a9c000aad02ab50aad82ab80aae42aba3a50abd81d781bc3630a48c2abe0ab802ae10ab882ae40ab982ae70abcc28ba0aba802dd5141068a429e2072e02b370a78ce942b35078ace8fb2dcc24106bd81db2077821b2dd2810fb12c06df81d83f84b84f7fadcc2410a6cc4f819c00aabc2ab00aac42ab20aad02ab53a0484a02a611b00aadc2ab90aaec2abd0ab842ae20ac8829fe0a5b86dc2ae30a6c42ae51290ac9029610a5d829a30a2c41c6b76b442b2d46612a0a5e0dc0dc4c2860a6c81c6d0a6f029ea064b0f12f0abc5f06df028f013beb6543905972dd2810a78f73fada810dc65280400aaa82aab0aab02aad0aabc28f30a3941fb90abf429f92b900b965404293b76307195d957c9d0acc2c1082aea06b982ae7128125002aa80aab429a3077ac2ab54367270ac8c2b21002aa60aa9c2aa80aaa42aab3770a7d41fa8064f82aad0aab81e330a6a42a340a78c1dbdcb74209042ae72f13fe0a9d829f2002aa40aa942aa60aaa42aaa00dcb830428ec0a5981cba0aabc2ab1075ac29680abd829a56fa069d82969cb86539041c6000db8640429631210a3882ae3daecb6a0428e2002a7f0aa802aa10aa882aa537012f07d981cab1a70aaa02aad27207b981f313600718cd857ac29670a5f4296d002a7e0a9fc2aa00aa842aa20aa90dbd80e717f074dc2aa60aa9c2aa80aaac2aac0aac02ab10f3060e82af10a7b46982ab40ac9029f40a6b02b227b207c9c29f106fc829f30a7dc1fed343a01f710a8e4182c7fa09bd5f0a5f01ab53818818272e32b6002a7d0a9f82a7f0aa802aa20aa8cdb8282f0dcb748041f6f0abbc29eb0aa902aa50aaa82aae078f42a3700a965204182326e0a5e4bec1ee233c33d00db9850460637ef07fc3f1d0864107cc3b1d0864107fb01ff606ada9fc8b056d03f699601071644002a750a9d82a770a9ecd993f01942a7f0aa8c2aa80eb06f9d1a5db82a0761fb0ec107bfc1b800a9c82a730a9d42a770a9e0d8c2a620a79c7890b49c1df41fe50a9e42a7b0a9f82aa00aa842aa456a0a5dc1c7e0abd02aa80758c997b72dce4107ae0cc8ccca27107aec19caf460ab9429ae06907b91d8b0c6c10db8628041fea862c31b05b8f67b21a81078bc00a9b02a6d0a9b82a6f0a9c42a720a8f01f330a9d91982a7a0076431042ae30aa85b881d3c063a039c2aa40a5b829ff0dc8658044c3b2190e41002a680a9a5b0a9c42966002a670a9a02a690a9b02a6d3386c5a02c02a710a9cc2a740a9d42a790a9e83dc5bc20aae829b60a9f42aed071ccf0a1a428b723a781ee907be42a33074e02a2407df42a370aba41bb4002a660a99c2a680a9ac2a6c3370aae429b516e073fc2a6f0a9c02a730a9d02a750a9e01ffa0a9e4e7ee
  | 27 => 0x165a842a045dc3221a6cb32a042afb0a5e86e91846a45e441786fd002b2b0acb02b3107d067ec2b370ace82b3d6f856106a841eb5a6cb42a042aec0da6218042aea1a686cb42a050f44a06d87bc2976002b270aca02b290aaac2b330a8ac2a2906d942ab51a71b3002b260ac9c2b280acc02b7e0ad942aaa0a8a800ac942b260ac9c2b2a079a42b2f0ad9c1a250ad905f400ac902b250ac9c2b2a3f53240a7b41f6e2250763c2b2b076f42b2f0acd8036615416fe22b0a9f3b2e1d2410a5f02b3a075f8292c31bd59c429270a4b41a244ef1ba0d652180480c51f50cb9218041a24573002aff0ac802b210ac882b2507bb4a65dcb4a042b260acb02b303e00acc81d7a0a5a42b700acfc296c0ad9c79079401f1669921b30b05ba45a9cb42a040a9cb32a046cc36a4860156c002b6c166002af60abdc2af80abec2afc3e70ada42a65073c081f70680ac802b240aca02b290a6802a6f1fe582a2e76d73606ab0e945c81cf5edb7429041b7124a07ca41c680a9e50082b6d0acc41de6342ab0002af40abd42af60abe02af90abe8f942aba5f51f50660a9b42afd0abf82b220ac8c2b260a2a02ae00ade5e80bac1b76734074c2e13acec10adbc2a2a0acf02aae2f307cf6a5b2cec1073f8cf83658ca010a5854d767b1da811b606ea800abbc2af00abc42af20abcc2af40abd4f802b620a8f81cbe073a47c01842af60abdc2af90abf42b210ac8829793c2b230a89dd981aa5073bbb2dd024106da82ab80054214040150840107c801c3f0a7ec2b260a9c070a7a02b2932806fc825ed77816e0ada1dcd3b44982a39338002aeb0abb02aee0a9802af30d95218042afe073a01efd002ae90aba82aeb0abb42aef3ba1791f10acf17d402e1d1010abc42af20abd82af70a7fcde4ca81e6007ac6e138cac17730aaa4de8eb81db8061bc282f40186c060e41c6f2ba002ae60ab9c2ae80aba82aec3b716113c0a20ace47b82aef0abc02af41760a7907632071b81d220a4d8ae69772128108186d076d81f720acf43f5dc400ab902ae50aba02aea3b50abb42af2364060d8e85dc2132cca811b73418233aa0a98761f8cac1002ae10ab882ae30ab902ae50ab9cec8e0a4c07a43075e82aea0abac2aee0abbc2af30abd029ee0a39c2ab813757d0abddce02a3a0a6fc03729481070076c41c72070cc2b640a7c02833078e018693252f8002abf0ab802ae10ab882ae30ab94ec0c1e70ab9c2ae80aba42aeb0abb42aee0abc42af20a7b0db82af357b0abd5cd82a383a12c29ef0aa841c320aa80406f0aab02af80a4a829bd0a7e828a207ca429e20a9fc1d82a7d1a81a5cb7fe3b0721b8cac13a4002abc0aaf42abe0aafc2ae00ab881841c6e071bc29e90ab902ae50ab982aea0abac2aee061842a35fdcb989055dc1dac06bc870a9d82a7d0a7c828230a7c4db0bf41e73
  | 28 => 0x10a8882af6002ba40ae942ba60ae9c2ba80aea42baa4752340aa90286b42b0aeb42bae0aec02bb20aecc2bb7076c02aa20aee81e6c3770a3942a2006ddc1febcb76539042b654640a3d02b64465db7ec3b042a6a14d002ba10ae882ba40ae9d1c82b665381fc0f34428680aeb02baf4627f00aedc1c2300edcb10429a50a6881c23091c82be90adc82a640a7f02aef0aac000adfc2ba00ae842ba20ae8c2ba54700a6a81fb30ad914d87e828660aea42bab0aeb42bae0aec82b674600aab9184e0a7a829620a7b42aa00a6a41fb23429fb0ad842b604313bd0a81c1ef6ec3210906ea70cac122e130cac17f117695db84a041f3d865c32b04f984b800ade42b7a0adec2b7c0adf42b7f46a07fe403b2e0c10a8f42b3d52f0ae882ba40ae982ba70a1c02b604390aeb829f4064902b3a0ace42b381429a837807f88f901f233b7d9eb76a06e1b0cac1eb7fc3b042920011941d720acc8f802b303b3002b730add11902b650ade81d710aac0efc00adc82b730ade118c2b3e0aedc2b790ae802ba43be0acf42aaf002b710adc82b730add02b750addd1881f09c838c1a62681e2a0ade42b7a0adec2b7c66d0adfc2ba3077b429f407bec9e429e0071ac1bf46d9c9ff42bf63b60ae9488c29eb0a5dc1c6d0ad808907e42be30aad43f21da010a6f81e66c84fb3b07723acec1a84cb3b041c2097c832a0470a107e80021d09c166b66d00972120423a20abb9153f0a2c86d07e501e50621f0002b690ada82b6b0adb02b6d0adbc2a6907fa41e220addc8e403260cc10aa81d841c640a9b01c27a9c832a041a3e070222002b660ad9c2b680ada50ddcb89b81dffdce876a04ea860bb654c83b042a68068ec2ae80641ff0a991976a5281233a9c842a06a5320ec106a5b5002b600ad942b66431500210c8010e87648043a1cca010ec84280428a00aeb14a59942b6e1a607af0dd29b20ca81066be5b20ca81065087a46d478069d21a672b0028a10a2b1ca86a800ace02b390acf90a418c8e42a81a29241df10ad842b620ad8c2b670ada81db40a6ec2962260ecb84390479818ea0a6c41ee10a8d428aa37c1f26a31e91801d948410a489e98436e0638c18ea088a869c187b7270a1f800acd42b360acedc882b630ad902b6796cb42a055a8287c0abd800accc2b340acd42b364240ae988d02941a24063d02b3c0acf48ec1bb61e66ff2276fb7a40639de95de400acc82b330acd02b350ace01a290a7e42b3b0acfc2b600ad882b640a8d9cbdcac2aa37280a6bc021cc0c1002b310acc82b330acd8d0a26c2b3e0ad882aa57a706a9829aa086b02b6c2c2a30068c07c800acbc2b300acc42b324200abd06a81da6067fc1a201782300a0c42b3a0abdc2a6706b948dc293906a9429b207ae429a90ad9c2ba167b6b80a4d02b782c293aeda8439047f81bfb6f6077f82a2e209
  | 29 => 0x10b0bc2c304fb07e0adf0fa0021d95010087525042c3a0aec59bc2bba06a8829f433a062d36d3acec1002c260b09c2c280b0a82c2b4f707a0addc03fb6c810b0bc2bae0addd9b02bb7336337edb4309076d3f8ec10ae913a82ba1162002c220b08c2c240b0942c270b0a13cc1d82b220a3a401d4c8c10a9902c290b0ac2c2c0b0b42c710aea82ba5070e41bf4edb8749042c340ac888ba86539044079ac1bb7076b81db75e407ac819f3ed8753907b6d0c6410adb82b6f002bfc0aff42bfe0affc2c2107000ba963042afb0a3881e3c0a8f870b0942c260b0a81fb10b1ac2ba406e9c02e5d9010adf81c3207ff42b2007cc42b6c00c9764042afe0b0cc2b6a7fc0abf4eeb8753905fe02c35875cb4b041a7a442a6507390194a958feb43090400afd42bf60afdc2bf80afe82bfb06907b942af50affc2c210b0882c280b1942b7e0d96528042aa607af01e320abd81be7064772102bee067a2996d0ec10dca928041c6a076c400afc42bf20afd02bf7072ec70affc2c230aee46082b620aaa42c3e07da81ee74e0002bf00afc42bf30afd42bf6064542bf80b0882a7edcaeb4b042c230a9c83290ca0100ba847053d400afb02bed0afb82bef0afc82bf40afe42bfc0aff82c200acf0907b892ec00afac2bec0afb42bee0afc02bf17caec1cb80dca9780419b976c072d0afc2bf40afd82bf70afe02bfa0aff02bfd0b0e82b730aba82bbfba97409042bb107ac42aeb06ef02c230aaf41dad653740b042c250b19a9d72d2c10b18c2c3038b00531000460a75108053a41f7d0608040a9f42b36eb8754907b21d46412710a8c400af882be30afa02bf00afd08841f3b0a8c09c000af982be7541f77da7eb4b053942c263818600a9e42a78fec4109069cf106c1002bbe0af882be347ad0c42410afb82a6ada8eb4b042a3e07ad5ef000aee82bbb0aef02bbf0af80e0ec43280772fb12c10a5a90f1d06810a7eb6a3b12c10af802be807db003b1d1410a8e01eaf077c769fb12c17b57e20afe8369d4a010a2c82a6b72ba73cb1b045c000aec42bb20aed850abb02bbb0aef02bbd0b0842b3a00d9764042bff0aacbb2d0c6410668c00aeb82baf0aec02bb10aecc2bb447f09bd82b732290aed42bb80aee42bbb0aef02bbe0aff82b3706ed42b760ae802aeb0a5802bf70addc9fc2bfd0abf82b280afec9c42aff0aab82a600acc82a660ac802a64002bad0aeb82baf0aec02bb347e2ae7420aed02bb60aefcad42aad0b080293f0a9c42aea0aaac9f89c000aeb02bad0aeb82baf0aec02bb247d2ad0fe7080aecc2bb50aed82bba0aeec2bbe0aefcad02b670a1c01934070b82a7b42c070bc2a7007cb02a280abecdfc2b6e0aaf01ff30a3d01fe0073fd1b51b828e41750c8885a2976e128113940e002baa0aeac2bae0aec25adcca8100eda95045e02baf0aec42bba0a5a02ae50a3c45e4032e0cc12803b20d41002ba50ae982ba70aea02bab4760a1b0a983dd50aebc2bb20aecc2bb50aee0ab429370888050aca42a644770afb82b770a8842a2a
  | 30 => 0x42caf07d842cb20b2cc2cb40b2d42cb80b2ec2cf80b0c42c705697f70b3802ce307dc02b396c2baa0adf01c2e0a70adbcdc8cf81bcdac036a18013784620667d21fd64d06ec41f243770bc0afe02bf90b0e4807df5d082c250b0a02901bf10acc41bf7701c380b253f002ca60b29c2ca90b2a82cab0b2b03e82bf287a732a041f3e0b2b42cb00b2cc2cb70b3d42c7a00ba735042cb8076e42bffba8720904192f4e54e64e44e80793350d97208065f28ca81002ca10b28c2ca40b2942ca60f4414c15bc2cae0b2c82b2e0b3c01f7a0aed94c42b234fae10c241537e832109042bff070be5ea0ca8107b8fb725d241002c7b0b1f02c7e0b1fc2ca00ef07af02c67061ec2cbc7e70b28c2ca50b091df0297f0b2bc2ae90c2c2d0afb42bec0afafb21d52410b38cd8000b1e42c7a0b1f02c7d0ed0afe82ca10afdc2cad0afd02ce233f362c87e32b072d3f8ec153e002c760b1dc2c780b1e42c7b0b1f03a81b200b1c190b0ec2ca00b2842ca30b2902ca60b2a02ca90affc5fc372e5a010b0f5fe02cad0b2ac2bad0afbc2cb007cf4897b72d0641edcb409041a79070a41f6906fe41aa66e207db41f61097310805b8bb72a12410af89fb82c230a0752b41b04ca41f7e0ace400b1bc2c700b1c42c720b1d02c750e30e118287e0b1d82c790b1f42ca10b2fc2bf806de42ca3eba974904cf81efb06ffc037259015251e35710ae8f663ad2c153b0abd9972a128106ee000b1a82c6b0b1bc2c700be07c8c2c7c0abe12bc70abb480abd000b1a42c6a0b1b02c6e0b1bc2f588373b65a8144037259810aacc1f200b1e42af50a2c003b661c1400372a4c1edc9849052a42ae7442aeeeb843190400b1882c630b1902c650b19c2c685330b607ab8d98da97e4c0a2ac2c6c0b1b42c6f0b1c82c740b1d42cb20d48c2c7a07ca8f0b1f4206fa02bb307c801f3006fe819800b1842c620b18c2c640b1982c675320b500dca91057dc207be42c6a0b1ac2c720abb82cb00afa41ea95210640ab8c1bf806ec0dc96d02aea3655b5061842af8002c3f0b1802c620b1902c655300b3069a82c250b0e41f2c0ad825ad0ca810b08d7d4036ea441c6da92a043f6a4a010b1942c660b1a42c6d0b2ac2be400da964043f6e5a010b0853e82c710b1bc29210aecc037299810aba41c01a3e101f2e00fdca1041a33360069c8fb01fb0069ab1b6dd6816f8068fccec2aef002c350b0d82c370b0e02c3a0a90b0f82c3f0b1882c650ab8c2bbe061b59f01abd182a3c06be000b0d02c350b0d82c370b0e42c3a0a80afe42c3c0b0f82c3f0b1842c620b1902c660b19c2ae20aef42c6c0a3f01efc061b02c6f06ee81abc182c2e07c89a982ba592b431a042ba500b9827042a3967900b8525071b6e1681002c2f0b0c02c310b0c82c340b0d428c1a7d282c370b0e42c3c0b0f82c3f0b1842c7f06eec2c630acd7b61d52410adf81ac1f246f014025d49010d9752804cf365fad2c146e58ddc2b2f06a80cd01aa2336002c2a0b0b02c2e
  | 31 => 0x11690632450b3f82cff0b4802d230b49c2ba30b5942c7e0b0b42b780097646041caa0b20adf41b35063d42c2b0afc9788fc85d41ae3183e01bfe0b2c41bf062b06cd0186a0aeecff01f37060d81f710ab5f83a6c97eb4b041b767a30aeac29f2973cb1b04186a2b0002cf10b3c82cf60b3dd788595f142cfa0b3ec2cff0b4802d230adfc2c7a0b0a42bf70b28c1ca706bb1e08183e061ed6fceb0306fb400b3c02cf10b3c82cf61640b3f42d200b4882b7e12d0adcc2c610ae0b18800b3bc2cf00b3c42cf20b3d02cf55e01637430b3d82cf90b3e82cfc0b3f42cfe0b3fc2d210b4882d3f0b1e13b81f380b09c1fb70b5d42ca10b4abb6a5d24176d072913e81c743ec0f20aa8c1c2606d801b3c0afd02c6006d8d3d01ae90afcc2c3f06d942bef1093f107f903c56a800b3b42cee0b3bc2cf00b3c82cf35be1616c1de40addc2cf40b3d82cf70b3e02cfa0b3f02cfd0b3fc2b7b0b1d93b0210842012cc34e064902c7e0b0f4fa96b50676a1d524106e844a13dc1fe11c1c230ef0afc54a10c68106b942bef061d02beb3a5dca8549041ba407cc8fb25ea14a815a406cf42edca10c681a6d872a0400b3942ce60b39c2ce80b3a82ceb5b64c186006dbc1bb20aea0036e11010087656042ec1fb106b842cec0b3b82cf00b3c82cf30b3d81abe06bc01b6a06bf02b6807eac2b6d06dac2be1071a41b280b3f81afb07cb01c01b7e3eb002ce20b38c2ce50b39c2ce85b3136401ebc0b3ac2cec0b3c02cf407e982c6beda984906a636d2c1dba9849042bf70b1c403fb69013bc57f00dba6204a0b0bc2f82bbb0e1241b6707ea8186006ea82ba406ae03fa98a01141cc03b729c1069068edcb7490403b2988106bb01f2806dccebc1efc061802b71060d800b2e02cb90b2ec2cbd0b2f96a44b0f802ce10b3882ce30b3982cea0b1842cee57a101bb400ca964041f203b9079d81abd06bca9b6dd68146b002cb50b2d82cb70b2e02cba0b2ec4a430aed42b7d0b2fc2ce10b3a02c3e07df42bb7072a01aa9002cb40b2d42cb60b2e42cba5a5128082cbd0b3842ce20b3902ce60ad881aa20ace42b3b0acdd4ec2c250b0982b3d0c2b3e0ad8000b2cc2cb40b2d42cb60b2e02cb95a41270b1e0cb8c102cba0b2f42cbe0b3802ce10b38c2ce50ad842d230b0f02c7b0b1942ceb06a84192a0ace02b370ace82b390acd82a3553a0b09019280b0942b3c06b97b710c6410acf01fac0fd282cfb3a30b0b2597712c10ad9c2b630ada400b2c02cb10b2c82cb30b2d02cb50b2d968449090b2e82cbb0b2f42cbe0b3802ce20acf82d200b0e42ce80649c2b350acdc2c7bcb87409042a310b0802a72064901aab07bdc2c330aebcdc8e8050b0c02c2d0d97218042a38d97ec4b042a38ec4fc3b0400b2ac2cac0b2c02cb10ff0b2c82cb90b2f42b390acc82b2efec4309042a31d98ec4b042b33002ca80b2a42caa0b2ac2cad0b2b95e43f03ec2c6d63f323
  | 32 => 0x400b4a82d2b0b4b02d2d0b4b82d2f0b4c17ec5f960c2d330b4d02d360b4e02d3c0aee02cb35ec0aeb42c2c5eb4e806f841b03fae1a010aecc186c06fa16d02caa06ee02ca7002d280b4a42d2a0b4ac2d2d0b4b97e45f01d940afad7d860b4c42d320b4d02d350b4d82d370b4e02d3b0aed81ba24b906ec850b1801ff0065802ca6072f81bb00aec81b6d068da98409050941af906ba6db85a05885d02c106fc81be80b399cf02b2c06e801d7d072064a10b42c2306c942cc1b24002d240b4942d260b4a42d2a178402d2e0b4dc2bb20b2b4196707fb01bfb063b81927002d230b4902d250b4a17d05dc1c4f38a2c407ef02d2c0b4b42d2e0b4bc2d730b2b01caf657431a041bfe0ea6518041bf80b08d0a4a8c1c2006e482c250b1cc2bf0566064841ba43b3002d200b4842d220b4902d250b4997c45d01b8c0af8c720307ee42d290b4ac2d2e0aeb82d7006ff18dddfc2ba34283fe0b0dd58828770a2066b068c2ca10b1f82aa80aaa850aff979c186cb87fe3b041bfc06eec1fba2693b106ec400b3f82cff0b4802d220b48d7bc5c81b0a0af857b050b49c2d280b4a82ca7203ec1bfa0b0806842c7f0b1f02aa83b9eb8654906e1f8cac10fdb868057883e400b3e82cfb0b3f02cfd0b3f82cff5eb16e068181de43aa142bbd5e80b4902d250b49c2d2a0b5a82ca3072982ce207d8c2d3535de4fe02aaf0f70759c1e270b1ec2bfe0b1e02c7e42a0b1d42bfa0ab981ff03fd5b65bd0f5002cf90b3e82cfb0b3f02cfd0b3f97a85b419c50ae8c40aef179c20b4842d220b48c2d240b4982d290b2881ca53a907d882d2d65a0a7f02d340aab83d8ff41e260b1e82bfd0b1dc2c7d4290b1d02bf90ab941fef3fc5b55bc0f4002cf80b3e42cfc5e916c066102bbb5e60b4841bf406e8d94200f5db4ec3b0418630b1e05e82bf50b1d42aa1002cf60b3dc2cfa0b3ec2cfc16a064082cff0b4a02ba40ad942b79071fc18f75c2ba0002cf50b3d82cf70b3e82cfb5e6
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 33 500 33 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9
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
        exists_eq_left, exists_eq_or_imp, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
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
