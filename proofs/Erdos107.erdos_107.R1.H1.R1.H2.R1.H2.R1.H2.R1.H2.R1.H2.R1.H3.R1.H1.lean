import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,true)],[(2221,true)]]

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

/-! ## Clauses as bit masks -/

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

/-! ## Resolution on masks -/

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

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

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

/-! ## The certificate stream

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

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1098740804261d0a011bbba76549076e9d0241fba7409069d2ccac1a74ba3b06e9c8424163b7eea281edb320906e8c842410987218043b61da01a74db3b061f68ca810e8feda3090401e51e61a71a81e71e81a90a86c4982ec1ec6a87a41c46b06b41f00261958100a7645041e002e9c0c106d13d0e20a60eb0eda858044d03b6a56010e10a61af0a700a8431043bc3a44a026194a0100dca7705d9484241098521805012f0f612600dcb7106169cca81fedb709043dc3ac3b83b6ea6015c031d0d41ba4d73b06572e92815c3b72e2010edcb9806e1b1cec1b95c74b043ae196010fe00eba8407fae9c241006b06b46b86bc5c00261d9010ec1641af0098744041943fc3b254a010ab00ec952041901c003ae5581070071072344f01d826190a010a0098421804417784a732a045876e9cc2411610068868c5946946983842e2a12dcec10b813f0af12afdba709045d7b3f6e281dcba70906e1b5cec100cba86044b4017c13e17d16296ca74a0725b5d2c10e400d743506569cca810ad005d85dc4e04e45e05e44e84bc5e8000013c113d0ae1200ad00dca83044cc3a03a44c85844c45943e059ae9cc4241f732109044b83cbb7eea681fba870906ea3dcec1321870b0432a0ca01005b05b44b85bc4c02b41882a61da0116f00da9850432e9da0113565ba74a044a02f9d90c424106c00c9857042ec3b72160100dca9604654010c41817654309042d50ca010c5432804280013f16012112216112300987620448c5884982e5e0eda838042c1e0b600eb954043b25da0176a0c84241064dc97309040261cd81549832a043ad50a011440a166e729da81ecbfdab0438401331340f61360f70f80a10680e40690e206a0e00bc1291280372190e414001301310f20f31321330f40e90f50f80bb0680fd12116a1cc82410fd549873a043882d50c2011240e8123122004b04b43b84b84bc3c01b4261d96010e40f00aa0f30fd654732b042b42ac2aa5b69d2810c9642805d90842410b54218043843ec3f03f43f8484483b6fea2c1873ba0b0436e1da010048848c39039849b27b6a2810740eda768043fb2560124e37f69cc241ecfda8a0400fc0fd0be0ff0e00e107000cb952043c403b72c81481d403b6a0810eda848041ac19e1969d2c100fecb407fb29c24100eca86043b2196010dc787864a73b0400f10f20b40b50aaca8730906a131cec10e1c7321090400b06586c2e9cca01735cc842417321b5cec1003b003b7290107300dca730400e60e70a90e80aa07f0ad6a572dd2814002dd0d4100a873306dcc842410b40038438828c38c390294261d92010a57c2a16c764309040190c0c10edc76804f00865450436a19201ca8630907ea18c2410edca8805961e36572192812dfdca730907f729c241b9edc8a061ae9ce810feb958043ae19201ebfdc8a0400b20730650eda868059068325729d2810edc9580400ab0ac06d0ad06f0700730600b6432805d0db9658043ae59601fedb98906e7b6a2810edb658050b6da74a0400a30a40650a50a6067701a03661da0106a71a743b659601076ed9fa8b041d803ea1d41fa87309041d4261cc6013fe9cc4241001ec1f01f9f06007f00dc985077218c2416ad721928185ba74a0573c1b3fb69c24106c00edba5043b2e56010edb858072fb6a281db863090432e1960101396ba74a065ae9ce81096432805da86430907276a1a81001a41a8b301ac1b0d0da876804d06c4003729c4152d729d2815db96da73a05b4dc5dd7aea1cc241c9dba8a04036e9cc17256e9d281700060061000005f0400001fc106006100000af042e61da01060098741804261d0e01659874a06e9d04241da7410904029d0d410dba768072769da81a732109043b2596010fc9658043258ca01098732807721cc241b5c874a043b72d601cb9da8b0432e59601b9da76a0658ee82c11ffb6e82410edb9580727b6e28195b874a076e1cc24100000003c1000001f04000023c1000009f043261da010fedc580727fb6281c5d874a07b61cc241 0x6572d928107000b84330418a10ee86c10ac642ba1b072d35cec10ac1f40ad0601bc32e526431a042d02a82f41b42ec2dc2e82e0037737833933a37937a33b1ed0987628043a4adc9b0cbccecbd42b07b468ccf4cfa9d950a41ca7654904497e9d95241765a74b04029d894100a763504150842010edca7804bc0029d08c1a74321904029cc841dba4219042d8baf7290864105432080438c3eb6e8c8241765ba4b046cc784b984a9cca842c116e2a9db742190403721c41dc742190771cc864127ded8fa7b041d7723e9ec13cae83db23b69e812b7206bccec6b429b72e8424106a06c0ecb8680610ae86c1864ba3b043b210a012ee383d7a7f6a2810a207807900ce0be4ce4bfcd23d0602a60ecb658041c4f2ebb64ca3b05300eb764053ebfda7a0719368ec10ee00cc4cc8bccbd0ccc89c4f8be43c7fb69024116b742da1b05ccb686c1c95da4b0721368ec16002e594012312a7469d9482410b952080657190a816a10b686c100d864504627f2750612bbb64da3b071935cec10eb642807aff71a8103aff726812c3fad96010b9642806dbb61281964da3b049cc02fb2fc2bd2fd1712e30096522044f42e594a010eb9528061975d2c1b9ed86a0402f52f62b72f72f816b1eb1662f2164cb8da7b072df686c195cb84a0610adc6c1b84da3b0657210a810edb86804a865b74b04713000bb0bb4ab8bb8bbc588788ac43a61da012b30edc868048de197292c1864c73b049844ac9f69d948641b96c74b04254842011341ebdcbfa7b0656d0ca81e9fdc8a043fa5960196ec74a065bb6d281141fc3ead0b686c1cb4da3b06572d0a81001ca5bb692810fecb9807f6908641ecfda7a0402b62b72782b812c1f71ac1620e31202a27c1f29d908641a32b10b041984bffb6c4241864ca3b05d0b6c6c126696ed74a0402af2b02712722b12b22731250987638047bc69099c9ccac801d950411240b92730ba27427500754370400000bc100321030400c84141753210905d8c84241098432804028c404100a3201042594ca010986328042f802a1d00100a741304029d094100a7433049a69d0842411ad26b0f91e626f174dca7409048e47fc0150848117609652180429591f517a00eda84047c89a02c5307f26c0640c8949961f6e8e81782b8027823a27927a23e1c4bc58c5e039a9d368ec100dcb870772e8c2411c3b6e120184ba32a040271272233234273274167236238da76549056dca32090429768c84241765ca3b0551b1076671d368ec1b74da3b0469d9cbeda7a041806e43b2e16011bacb873090550099c9a08a89a49a88ac4f49ac1cc4886f05a448c8948e9e645aff69d024116733f68c824107b765da3b04c53276dda810098898c8908949909944e09988a3fb684241feda209047ac1ef293686c1765da2b05d97292c11a1c74da1b05d765a32b041c402e90d41765ba3b04300dcba1047d82946b4023723823923a1fc1fd381801847745cc8a80321ccc11a3fdc73090432c69078c6988cc3ae1da01008d48d82908c0289adcb73090402312321f32332341f51f62351f90ec0c95218043b088c3b21d201223224225226108b256dcca8122c4bf6dcc24112f0af008b08b47c402e615c11b80c022a224126127128008a48ac6dc89089ee5b68ec1b9d876a0432e1d2011f700d873307f61cc241ecbfd8b07fb5cc241124c9ed76a0402202211e22222231e41e52241e800ba762047ac40ba1740bb1ec1f21ee1f31f41f51f61f70c36e1d2011fb0fa1f9007f47f88843e87ec7dc7e401fc1fd1be1fe1ff1e11e21e495c874a047b85a05d039c1a84847e03e002e1ccc11f4cb7da3b043b6dda01134b74da1b0401f61f71b81b91f80ec0a2) (cond (Nat.blt j 3) 0x10003b6dd41fedb71904ba402e9c4c1372935cec1852a71b043b088c04e64e74e84aa47f2f3feda71904cfeda4390402a1c4c1843a71b07edd0864100dca4304261c42011683fb1fbdcb71090438e90adc6c1011fd2810bc32ea1a01edafb7b04cebedcc8641012e12e51e91ed2e91f11c47b8b951fd2808e88ed28c5b45b89fee9cc864113946cfba32190488c02ea1d41167e9fba8a07b7ee9e812211f3224223012c92cd1d11d52d12d51d8dd4ca0fcd1dc898afd1e51e9d661d28113b0a02a71a700b975004032e54013b54aa42b0edb75804032dd50100cb85405288284eccfa480650640730065425046c8259482011b243f1b300542020402e5d9011e3b9edc7a0771d082410129529919d1a129d2a0f98ded1a8bf11b401950c010b5649873a041ec4f07f84942e54ca011343c642d3ba47a95ca73a04fe86904f4fb89872369da81c87da1b04fa590a1c6c1011f51f90fd1811fd281184bcc7c0ef9188aa9194fe0e98af4fc0df8fd8698fb01c0da612e9ce813ab2f73e60e2f76421904efc4e84ec1e0f90f9c63ebebfda8a04fac03f69d41fd73219072135cec13ae1a91f634e0f2011d91dcbb07a4b9bae3ddac11f428c2c3c004744754364374774382ea1e742d32a43932b4802e9d0c14322f400cba7104ff4fb4de8decf94accf84df02c6a571d2c12e50edc748043b72a60100eba86044b8b82e131cec12bd0eb8428047ae10a9c6c1632710b04394046946a42b42c46b42d2bf42242e2e0431098643804f0054322044807883a4ff0ef87943e6db6a1281b6d874a0453b93bb37dca732190402ea1c412e43be3b6865a73b04eec2845f404614624234244634644253fa42626e4284291e342cda7421907e9d086410f50fb3600fda768050d8f803fff68c86411fd3b63aaeb9fa8b044c44f858210f686c11350e416d177010e90ecff0ff50f10f4ff8ffd0843bc1edcf74321904eb6e1b1d2c13703b33612783ab0eb953804e9aa10c86414cd8257210e8136037e2a7ec8f74b04e80e94d8b21b5d2c1010c90ccfd0fd50d10d4fd8aa0ca0af8fe4fe89bc02e5950142e95ba84a042bceec036e9dc1da73219043b6a0a0126d3a0db7321904fdcda4e80cd8fb0da09bc26194e0126a2acdba721905d94c8641854a72b04029c81810985328042e002884101064a85c74b049d49cca9c3b2ea6012a8270fecb70904ecc2e43fb2a20100a842105007a375d0c864107b07d14028c81010771c607bcaed74a044e657290a8100efb6e8c864106c036e9c4241fed7109041d2e8b5c6c113295cba2a0403f53f626b0ad16f1c980d30e07d0fec85804e12fc84ed3b0449003f13f23b43f3267332268764321906192dcec116a26a00a843304029908c1d764219048e2572992811eacaed76a040235dba431904035cc8c1070fed32090421484201ca4ed3b0617290a8100f88f8ce90e94f90f948e0c8c3e08e47bcea4ea8031d08c10a0c7432190403721d4100dca7504c8ae3b71e81baedc7a04c971d90864122d0feba88072a1086412340984208072a190e4136c1bf7108241b86dc4b065bb71281e9fdb8a043cc03b23b33743b40e837aebfdc7a043c25badd2810f000ebcec0ec4bc0dd80372e9c12311fb95cba3a045d00254c9010953208040290c8810e67643209050c9c42c185a643a07729c4241ba6d74b0594a9c6c10cba6580403a23a33643653a43a51f80b81f936936a3612a31a423a3621bd2ba1ab36d5c036e8cc113726dfa732190590fb005432404aec7b9b4418c2f02b32f69da8113e0ad (cond (Nat.blt j 4) 0x10760da6528043c489c4a44ac49c4b8217b7c4c04b5978684063e63f6206216606225f762617c590ca1c6c1532871b0432a10e013b912612d12912c018e98ed7f17f58f17f94c119d887dd948641b76521904700b7425043a45dc02dcc84106c0a0feb321905a654eb3b0403b5958147306617a067018c98cd7d17d58d17d92a15cd4a0e997e402dd51415019c02550d012611f81e90f2301daa194864100a86430489329b6d2c12252a32a610ed44cc1ad1d90cadc2c1a71b70b0449c062a5ed5ee5e30f20c5a10ca9c6c10fc03ee9c424116343b86da74a044b006256265e75e86275e94fb5be5ec0fe0fc57800ca864043e058aea1c4241fba8719044f89ed9769d2812771f90f60ed653806e99486410ed017f97fd7817857891d19521cec1854a73b059529cec10f200da854050e836ea16010ef0da542807b6bddac1ba8f76b04713ea54b73b06a1adcec1edfba5a04dc86ba632190553698e8103b7edd6811360ed5428055369ce81017b17b56b97b96c11894b5389694fe41816f938c2550ca015293f227d00954240425508201a76543906dd950e4170c8d6cc1d0f65db74a0474e1cedc6c1240361d90186db74a05243e331642710b0402dc40c1017817856896910d95e508c2a42c47ba65439044942b7eea1ce41016f55fd6855d8bfba73190436ea1a013efa8654390438005b95ba57b5bb57d4af5723e60f90e5742b10b07b7edda8100fba7504394c919536cec10a6652731b06ea1cc641873db1b04f983b61d201016c16c55c96c96cd5d10992995a4b9909cef55e0026150013b52be3fc95ca84a0490074321055fd290ca13aced08fc8c8783fb6dce410af601bd3a0d0b84f00bb26a00dcb33042ef21f6cec1ca7db3b065532cec12bf4fc2612e023c3cfafee9086410f30f50f42f22e70169969d5a15a56a16a55a8ff139d1f14fcff6a1cc86410073213040261cd010987308051d511b323b2fd2242271b52340a5feba43904191d972d2c14e4260183ae9da010eba73807236e9e812e900ca73104accfdcbac057b57c53e57d3f14bc3a85620e5ba74219053b92d02fd2a4fd6dd9086410ffedbf76b040372d8c11fb642b71b042b40372dcc1cadb76a052c06a92c590a9c6c10a00a52e1015c95cd4d14d55d15d4fa14e54e84ac02a19041308a8260c8201225b743219046c05c44dcb4ab120c95d74b0503b50730a54ee4c02e1c4c10a596db43a060ca9c6c109632080432ea0e01632871b0418432a18e010159959d4a14a55a14a8ef13fd4b54b82bd2e836e9d20147fdca72190469e5529cac11f5064b743209045904a86eee90c824147dca6d74b07b6fdd2c11ba3a60a200dcb43041f24ca9c6c13a6432b71b06572d0e810095326049d96edaf74b04c37c0ca65280518a996dd2c107dba8f74b06a16dd2c1a84b70b07b7ee9a810ca8538054ca102c10ed652804ab997690e81014b94bd3c13c54c13c8e910913d8dac6ad94a1c6c10ca65380436e996010da86580448ae9bdd2c1a86b74b0448ccf03eea160185da43a0418040149549939d3a149d3a4ded3b4d88ab4d951e1f42f864a71b043b614a010f9532641b06176d0e810fc0148148538948948d390dd8fd8ddd3a0cf49ed2d46944cc02190c01fedb439072576d2c100edc94051f0185098cfd72a433c0ed8658047d84098520804d81949c42c11a21746004f84f94ba4bb4fa22e3254e0365b6dd28186db73a056742b31b05ccac42c1dcafb7b07fb6cc641260ca4db3b05ccb6c6c1ca7db1b0610b6c6c1208a83cc88290b6c6c107723422c22d 0x5da0ebea1908641a86c74b050adbf90b89d8d6245613a36e31447644fd6b9da6f74b07f69c4241163430006f09e8bb84010d1cb832d90a0101dc869d0b14ae9c681cbda65a043b6d4a010cb532806d7690e81019d5942442601ea1ea5da9dadea9eaddb17f99f97fddc179401950d416660a41e01e1c765439042906a99e4df82610c2015ae6e927c3a037a465654b73b05c801802c216e9ce811a91858858c1c82ba1531cec11a763ecbda85a040372a0415efb9ca85a04077e77f7627630eb0b42108043c402d0c9010a40edb94804677100dcb97043b2e5201133c9da85a046885f5c9c32e1520101dd9dddce5de5ce9ced9f43b72d2015e4b4ca73a05cb8a6ef67d5b4383fae52016a5178b9c865a06e729968167c6ba0eb85480772bddac1ec8f76b04bd5afc3b2152012f5c85d73b04bd4076b76c72d72e76e5e17306a41752a700eda750448c492e76996810efb4ca63a0448c3ae552012d8ca9c6c16b30fb4e567d0e20e401d95d99c9dca1d9dda18edca9cb5cca9c6c133732100a732304f91cca886c172f663eda321907fb6886410fb00dba2304d0fe0ac0b394c873a04ff0ffc99045ad62a6b732e6ab0b9540804af82e03c82ec9862da1b053f0073b73c6fd73d6ff5b16317207235787313be76532d8a810b494b873a06d8f68ac14654b76e9b86da3b05b96152e8ac10ea0b10eb00a710306d8b686c14f401ccdcd1bd5cd5cd96a5bed5c03cc2e550a01854b73b04c85afd7f6e369da8157f6e13b343d00cb6540552e1ce8164072d72e6ef6f072f7306f166e6235e36f24a16f4070071fedba79076fb72a81fedba3907fb6e9641723fedba1905bfb2a76a2c1732ba1b058b0032a548166251d950ca4113df76543905952e8ec11abcbdb65a07276d96810bb00cb94204607306c0be289feb543907e9d50e4100eb65005aedfa76a0490e912e01af652e9ce8194cb73a04de4691601ae832d50a0154ba73a04dd93edfa75a05536dce8112601bc9bcdad1ad5bd1ad95a18cd7a1aadae42e950e0100a954704d3213a52b86ea50c86412a86af5a800f7645042b402550d8186ba74a0448c5d50a036d94a010db653804b88d80d8c45e6a86f74b07ea1c42411bf1bc01b9d79436e19601871ba0b046e406e56e64f10fa3666206a43761702a6edbfa7b0406e26e36a46a56e46e56a65b867b6a756e6a952c00dba860436ea4e010dba9580403b72d0100fedb5056ec0372e0c16b200dcba304032ea40126c56712b0096541043b84d44d84dc26a51750f236e0ef01ae1ae59e99edae9aed9f14b96b9af14bd9fda813d4889a8c1d8010c8441004321304da0210842010942108042610c6010964318042550c601b765429071d950a41f765429040250c9010065437042c02c97c04d4a9068c688db04d8a9d9531cec10edc6580566680b20dba8480436ea0e010630ad06494cb63a05b5e1654710b05b321862a71b044ec2618820194c862a044d003721841ed8f76b043b615201157a62b71b0491b63e176dce811e5fb732090401291b24e5fed7329058cadc2c1ca6d73b061298ca8100da62b10b04f9006756766376386776786394eb62e63d4b2ba87219040261c901098210804a26653657b4b20eda65806a0adc6c1ba83219053beea150e411a50ff17b0985408050ac3e8eed518842811e98b6c6c194ca62a04066966a62c66c4bf07300dca6307276996810edc948065329ce8194ca63a055f81cc6acf8c6b01c406636646256266656274b95395fc62a62b4a076542190426150a0107837d212915ac194036a19015b31a6))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x17af2aa23a7fc6fb00dba63048e08e93f5412f6ee1a1cbad72b072eb5cec10f1288f08f4ad0ad46a05b56e552ea0e81b54d73b0552e98e81060a03bc4d54ae8c6815f8feda3190618e9c6c1161426310a04182706706952b831a040061d01875060d81837061d9ba8183c6b15261e11e894ba32a0652ea0e8194ba63a050d4c9c4b252e0ca815ef94b632a0418b2db5cec17ff135138b62d71b05fec8884e08840061b0186d060b9d8818316623be0619c4ec02e551010bf7654209048a42e5082010ed0f40ee001868061a4186b6be73e060b4c98aecbed3e8e9cff91ecdb72939cec16b36b419ad5ad8fedae0ff047b43f15795a30ed9528048b93bc9c1dd6576992816e02f300186406194182606199ae9e94182c7bd56d7b3b96ca4b05fe1dc9af8fa41c8006188186306090186406099ae01827578060a81838fdcba79072eb5dac176695ba64a04bb5ae9db9fd13a15ed5f55c539cfa56915fad0b5c6c157e5a000183d060f9ffc1820060fc186006085fd9ad19a59a81825008654305d989815c19521cac179eb9fc95b93b5dd36bb71e813767e50f133f6e74f9378fed7409046fdee4032a1881329871a059521c6c12efb85d74b055b0a5b026b3bfb84d73b04a9d58cdccfa802a10d410543108041b15925b210a81831a70b05ea15b08652831b041d19f81d72e35cec107662b831a046200060b5fb9fbc182e060bdfc1fcdfd0fd08907c0bd07c8db4036e90c13d340b880258c9812f106f0962108055959e0bf41bc1c6d975d2c165ba43a043b6d8a015a41eb325410a0432e14e01841a70b072e35d2c162b841a0400608018217e27e30608818237e46767617b97e57e77e863d079098543805f6256d8f5efdea5dccdc5c95fe8ef0dd1fd5c98a4304604213e73b83b02b21347b932477f15ca436a18e0177164ce8b98cf07da5b690e812b60b963280407fb7fc7be7fe7bf6716f17e03f12f266d3f300a864504198de4f95d8cf9841f295ca43a04ceb72bdd2c12e07737677237693e53e672601fddfe1eedef0ccc57727667227683e43e572501fd9fddee1ee5fe1fe5ee99b15a5cddab1eed9b5ef9ab55c4ec11e12bdad8decdd52a067716ff7696376f776f4ff7657207a97ab72537a67176043c37c73a4b6a95c73b04e9ce8199cdf0df4df8400a710507f729c6413aa76457272a00ea0a814910a0df0291d8c07f17f27f37f47b56676e77aa6685fe72a00edca605ca19f50cdca898d2bccb029ccb8cbce985d90e4a6332e718dead7210a810640b52108046d91dc7e1bf6d7699281668642a70b0407eb7ec7ad7ed7ee66172c7b07b300edc8405cdcbc1d8dce5df5bd5dfe1935cec166436f277ecaf76b04ff807e87a97e97ea7ab7af6f12ee76a1a814fd4ee3702ba4f852201f99f9d7c4029d00c100a740504029cc04133101f85f89e8de91f8df91e958ddc89addea1ea47dc2e550e011b13f14754213e23a812b3b03795fe67976a0f317f0f500ba76405ceddb47d82e990e014fa21ba21971d2c17304f47ae72a1a8162bcbda86a0432d94e010cb65280432d90e013b07351c07b77b877a7b97ba77b62d6ad77e5fa3ad2ae (cond (Nat.blt j 7) 0x55c55d0d5a24b5fdba7190401cc40414b947f2f2063c8183b06281edd1f8cacdf15c05998a46dcba7190435ef4275ec00a8323057a55f003aa85a432a05f816b00065c81973064d419757e86e5062ccb7e07e152100cb871056c14898c4306383fae1c6417e25397e05296ef5a1527629001970065c419367e0b95c73b04e9179179c0065b4196e064bc1930065bc1970064c5f8c18ae064981934064d52ad2bc4ddd57e5ae56fe743219054d0d90cc00150c84152427e0da84380519ccf46d8019504415e5062c90a83061c03b72de017b67b74f753116e5387b91e037f6a4001967065a0192b064b0193d061b4437e095410805a8978d791fa4c1643418f46f23d4d018f7061d0595108b063d46f0dc06e80064a5ab45061a46e46c800649819277f00628002e550c14a6cb5d74b0509c6e045600ecb52804713b258b10a32db5d2c167c3001032ea06015bc416ed5999eb2fb5d2815b24230019207bfcbad74b0616e90e8113495ba43a0418e7062d50816bee1b5d2c1674063a418e7137420b6da43a046b86b14ae1068152b641a044cf2db9d2c1326410a0432d8ca01001931064c818f4064cc1934063d5f9c18f6064d5ea1fa1ab02b018ac060c43b6a06017f4060e5dc1dc402a084413e577146e3e040e85cd418220628cfb4186b5e14e52d3814b17bc1878281925472060d43062f818e009deddf03bc8014541c9977b52e47253e53b00192d064b818ef064bc18f17a3061b998dee418f552b675ba4c73b043b054d2d1b5f566c08183b7a75613ba0ed0ee0018e05b496eca4a0599978a56e90a81001928064a418ea064a9df99ed8f818ef063c1ec4035d8d410e60e85310e93b57a2060d818bc5b06786636676396664b1001929774775140064981927732fc742190558f6ebf1ec100192306394192472f5655e25e14b67734b7061c7ae3f5ec14aa43a0be0019200648418e20638c19220648ddd9fd9ddc18e873d2683361ba062d45ef5d950e411fd32517c3240618cabc187b2b32bf5bf2b40b62bea85c73b049e959c9ac688186727b2721a30ddb1db41dee531cec11a31a80018fc063f418e00638418f257fb5cc641fd73209054d12894d4d2a31de578dba62090434f906bca6ed3b04abc0062edfefb2ff5ec11aa85cb73a040062d9e813c98f05f0032e9cc10b4ecafd7b0652e98a810eca65807729886410018b0062c5de8a2c02990d41093ac5d42b81f4031026685cb63a04185d17fbafd76a07b3eea2810018e8063a418aa062ac18eb063b1dd29935cec130186e0edc84804a847a07db6321907698c824184cb63a041cc291386132e8a81cbed76a053b13ac0269072268ba6d73b041c89d94f56aa98b5c6c1cbaed7b0539c0062f018bd061fc18bf73217117030fd97e14c65720ca8195c862a072575cec1b95d73b0723b68e81c8ed73a05fb49c44f13818d53868cb5c6c1632d71b06532e8a81061cbad63b04094c852a043fb252011c03b2e101138fecba7906e175cec10cba64805cb76ebddac100186db85c73b04183794b852a044bc00629818a7061a01869062a018a9061a9bf0261d820177b73b6b1061b0186d6e27be0b600feda3041ac182f13bedafe7b05cc05f558ffb5d824106afed72090489d2aff9cc864117c6eb647a0ad8183517e2a60fd 0x1b86c32b0418b75ec066d803f68d41c86d32b07f4c84241001a61069881a24069901a25068993801a33061f41974065dc18f0321a70b0418b0a86c73b065728ca81062c019a700dca330772bdcec1edaf73b0419b6066a81966066b3b23dcec1065c41968001a39068e819fb068ec1a3c067f418af6e4065e8192f067c819fe062c01865067fc186606884187637800dba83042ed2b001d8c841068a4192e7b2065d402a1cd413f66e8061e001d08441062064f0de01a2a0ee0628c18a40edcba8072dd95241cb74219043060e055f0061842b419f1160281941f94a418ad066b4193b12e5fb0628c18a406687fae1ce41001a30068c419f2068c81a33067d018a60649819f84662ff4674692ab62076c065d018fc067a81f018700668f2a150e41476065e018722d1f00068b81a2f067c01a30068c419f2065bc1924060ec19f6060d18068a47065cc66e2697bc289b8566e60669dcdc3ae542011eb26806895cd002594081067851ccff89de9d90c641657320a048f47e4f0019eb067b4193330197c075001a28068a419ea068a81a2b067b0187e065a419e1067b41835067c0186b4ff197a41d0197c0668c19a1065dc19bb064cc19bd2419360c1971ca87319059c5a062880068981a27061f01967dca731907f729ce415c187f339063d01876065d400688c1a240679419e6068941a260679c18790659018f9066f019e8060c019eb19adcf5e50776b606694b6bbcb9fa8b04197b065c419fa1e000fecb605db5f9c19b6fec873904187bdca321905db8192d001a21065c83b69d201064dc19360019fc067f419be067f819ff063c8182906791ac085be0706af6b4dca310905efed728ca81064f9ae42065cdb906e1af019af7317690019f9067e819fc066f419be065981974c87da3b046840067e019f9067e81824b95ca4b0419b66aaca7421905ab5aa00067d019f5066d819f6066e0186a064d418ea066e5ca819ba0608419bc067a818fa06e06cdcba43905ab81a180ecb76805ce803b2e50100dcb7505abc6067b419b07f74d6c4190a7f86b56401d0c441642731b06552e8ec1061a06f1ad3f68c424106685ad5cd9cb1cb40067ac19ec066b419ed066bc18610638419a4421009542205085d950c6414220ec942805c90a060ad0d4fdcb731904250c420165b732a0402e1cc4194cb83a05ab80372e141665dc8731907f69cc6417b20639000668419e10668d099bcc895a91aab72e1ce4165b874a040066f019bd065f819be066801832062c9fa4f3243f23f33f4065c4fd4ae9be0c090a5ffd08c88889018752bb4050019bb066f0197d066f4197f063f01974a873109061ce8c6c1dcba31904ade152e8ec1064cc1965db8731905ec41965feda739044f98e1ac4290899909cc2c113f873a10b06d8f686c17720019b1066c81973066cc19750629c196a2a82aa43a2b02e73fefa87319061cee86c1062adec80066bc19b07bb066ac196e063a9ed55bdd0a8c6c1100066b419ae7b9669742ba1b05ed0a9007b27611330019a9066a8196b066ac187f7b60618432e9d2013e163c3be63f7f50019a7066a01969066a4196b7fd061f41960060cdecded1ed8c57edba73190772e9ce4100ba73305984a5a24ea067332062b8ccc261942017e6075657310a04fbdaf8ee56b818beba2d31b072dfb4ec1fed3109040065f8197f0658019610668019627f4061d019370658dea8196506599eecfe8fec01cc85413fb3fc27117e7ab53b7ac00dba75055cd398193b57100a87230418b8329098720804ca44f8261946017bc56f470)) (cond (Nat.blt j 9) 0x41af9067c81970062a819a706bf41a22068981b019e606a8018fc0679c1959a1d97692c14418fc06bf81aff06c801b2130800edcb604506c9818fc00cb873055f41ab909ea0193e06b9818ee06b95906bd438419b806006aa1b001b2706ca01ae906ca419fd06cac1aef00ba8350418ee06b9018e406bd5a001b2506c981ae706c9c19fb06ba81aed063edfecd00b765304006c8c1b2406b9419f906ba019af065b6e9368ec17a27bd064ac2063e01aaf28006c841b2206b901b2306c941afe95ba32a05f0a906bf1e06888006bfc1b2006b841ae206c8419f506c8c1ae7062c8193a06a07a063958868c2c107a06b07b06bd81aeb064d6a12ccac106bb1506aee5ae8ca813f306bdc1af806be6e1f4cac1001afb06af448c1935075076077064c41e0006be41afa06aec1abc06af5e9019ef06ac8943ecb8da3b065ae0ca811018ec06bc82c018f106bbcf063cde9418bd069e4283b2fea2c1ed7fa3b0419f7063d4006bd01af506ae1dfc1aad067c003b6e141069d81b42b32761da8128006bc41af206acc1ab406bcc1ab577c06aa81af5065f41ab9381aa2063e10069fd59818af06b80506abc1aaefba863906a12e8ec10a8065fc19251c1a6f96da32a04006bb41aee06abc1ab006bbc1963778069b01ab576d06b9c18f1542982a0586ba32a041d403ea0d41481a6c101a6b001aea06bac1aac06ab41aec06ab9dd419e006a8c1aee069a41ab2063e1de018b0071636069b01cc3258860106a9c1a6a401ae3069a65b6cca8140006b9c1ae806aa41aaa06ba41aab066a819bd06ab01aeb06abc1a620679c19e80698019ad067a418f5062b7276e9e81063f0187906f069c818ae0ef063bc18b8b9c876a043062ec1a72069cc1a741032e1da01001ae506b8018b6b87da3b076dfe8ec10658c006b801ae106a8c1ae206b8c1aa4064d9dac19b606a9c18e6062ad906af418e70c186806786e3b69e81063dc19418a5066064c419c18f5061c81e81a818680629c192d069ac18e7063a019fb061d4006af81abf06a801aa106b801ae1064d1da419b406a957ed7fc18a20e906888192d77c12161fb579002e109414070a10e6063947e019f984ca32a041872063c8028c81410640619018a3060b418e407406ad7b6fe8ec1075321ba0b061b6cca81001ab706ae01a7a06ae419ad06390186a063cbb6becec147b6bf8ec1061ec186447ecc8424147f8c84241063a9d96ccac10638c02e1c841069f72df8cac13a7067b018b9b74d32b04006ab81aaf069c01a7106ac0192406690193a069d818eb6ac0619b2eb692c17680bc061f018b5651730b0418e71c261442011c885b721a072df4cac1001aa806aa41a6a069ac1aab069b0197e069b4187e5fa066b97f41a7e3419af3eb2b95e506a8d7a4186c067b1d9bfb61ce415ad1819f40b00638803b68d41721a30b07fb4c8641062ef21f4cac1001aa206a8c1a64069941aa4063e1cb41978069a819fb067c4196eb96da4b0419ac1dd968c2c1061987068d4287fb288641360062e886a19368ec1066b09c86da2b04a067b419ee001a7c069f41a3f069fc1a60063c9c9c19720698419f7065f5cfc19eb765a21b041861a7621090419a8dca210904182cfa32109053765ca2b06e1b28ac1c86da3b0419b90639f71fe8ec1067940069cc1a74068d41a75068dc1969068e01a3b06093fb69d241064f819ed067ac0069c41a72068d01a73069d01a35068a81a36067941d11066bc2f40369cd41067ac18b0066fc197b071065f87066e6a170cac127f0c84241b87dc3b0769ff0ec10eb8748057c80069a81a6b068b41a2e06381bd419b5ca7dc3b04199885cc2c1dc321090426188601 (cond (Nat.blt j 10) 0x1062cc306fac032e5441063e81be2001bed06eb81bee06ed018e206cec18b7ebfc86a0418b7063a4006fa81beb06eb01bad06fb01bae064f41ae006fb81bb106ec82c818bfc65da4b05e00c9867041bb700c965404325942010c965180432594a010c96538041ae306f7bb0700c9532804652006af81bbc4bb06b812f61cae86c106bfa576dce8106f0700ed9548041bb007006ac95261ca81070061dc18700717750724fa001bbd06ef81b7f06f801ba106acc1ba206f8419e606ee418ee35ad0b060fd5f0186906ac14a918767e9da814ad0fd9548043255020195d873a054d15b8187a00a710105af8197847d94b862a06d3218a8143c462b95da3b041bab0cb954804006ecc1bb406dd41bb5068a41b7b067c15cc32550a0158006ec81b7306dd01bb306ed01b7906bd96d432550e01601869069c01862061b019700628c1ac19819ff06e9c1ba806eac1bad062f6e1f686c100db8710432e10a01730061b818a706a981b41ac1b0006eb01bad06db81b6f06eb81a22063fc1aed06a881b7306dd02ec1b79065a85d325b68ec107c061b29d950641060d819819604e80c95418041b3e060ec19283ae061e01ac18f51350ec64280418bc865da4b0403b21901062e727b61a8106a9c19fdec8fa7b043803061e81b3106c832fb61a81061fcfd0006e901b7f95b642a076e3e9ec1061f3b3f6da81001b7e06dfc1b6006e841a7406adc1831069fc182b001b7d06df81b3f06d801b7f06e801b61063c01a7306cd81ba106bf019a9066a81b65064881cd95c8428106f06c8c1817ec1b2006db81a6f00a7313050e5b97a9cc86417fb0054326041832068e45edb9403aa1d4106be8182a060d0192c06cd81af906af0182f06be01838060dc183300dc967047b1a7c186cc65da3b05806d941a76ec9fa8b0419350fec65804036e84c1061991b89067881b6a212c41a6f06db65b6dce81c9db74a041a6f06d883250ca0172794db73a052ac3b650a01429871a04006db01b6d06db81b7006da0187d1d0f41b6406bf41b67061e41b69001b6b06db01b6d06db81b2f06cc01b61cb9ea8b041b3f00ecb66041b3db5c964a0403721cc114182806af8186b72d06185fc0de4de8006d981b6706ca01b2906da01b6906ca818b906a9c1a3c06cac1b2ea76321904187f062c41b3606284de01a3e96d873a065935cec1060903190ca01c6ed84a04183b95b842a04dc81b3b06cd43801b3606cdc006cfc1b60066d41aa006e06cb100608018ab06bd199419ba0e2001b3e06cfc1b2006d801b22066d01a7f06d88187406c98b9c18fa068f81a3f06ba8182706cb418aa33f061f819b9069801a62062a01a6c061fc187706bcc006cf41b3e06bfc1b2006cfc1b6006c8419b3069f81a3306bd81b6106af01873065a81b250087636056e2a18c8641068c84c9fb5fcdbf46bd78818ff06af5a9c1a7f06af01af97fa06aec22e4068ec1a3c06ca819210629c48c4f418f7066d81a3d0609018a5068fc187b069a4187c062a81af0001b3a06cec1afc06cf01b3d06bf81a3006bcc1aff06cf8196706c8803690d411627b92c906cd81b34201b2806ca81a39064c81b3006cbc1b2e0edcb68041b2cb6c874a0402d509010b54208041aac368742a10b0418395a1063d01a2d17b963da1b04af8006cc81b33066a01a7306106bfc30ac061f81ae7638066b42d4006cc41b3206bcc1b330669c1a7206cd41af9281c01ae206cb41b2006bfb25b692c1061f01ae5066adfdc006cbd1b41a2b101a2d001b3106a8c3b725a010f5001b2c06cb41aee06cb81a6d068881b30064e41aea2d095f9c5f868818ea13f63606894006cac1b2c06bb41aee06cb41b2e06bbc19a17b6061f81a2106b901af006cbc19b706688193806bcc18a30629418af 0x41bb82fc147a41be91ea08187206b84f380071d01c75071d81aa0ba7c32b04bba169c868106b80906b888001c70071c41c33071c81c73070d01ae6063ec1b26071d01ae7069f41b2706cb41bf700dc9770403724dc106bec8a0c070b81aecfdba73905085cc2c122506ba089c186d141aba06aeee1f0cac106af01aa200c74250771c84241001c2a06bd0aacb901bf9061983226ba4d32b04606dd41ab406ba41b69001c291e32252230c186606da329fb4ec106ee40070a01b68141b721800718c1c64070981c2706ae418ee070a01a3906ec81bf1233071841ab51fc1fe1ffb86d32b04032e6141067e48801b671fe06d8c1b65ecbfd3b041b6e86cb32a040070f81c3f070801c21071801b7f06cd01aea06ad41a6a069ac1c25066f8029d904147b063c419bf067801c28063c8029909c100a84370419b63019ec7fc1ea069d29d34cac1067969d370ec1060b06d81b3000edb350418ea281aa2da72109047d819ea1f1069981a6ea74c32b041aee1e40eca76804554032e8cc1cbaed3b07b2bf4ec1065e80070cc1bf5068b01c2e06f801bbe001c30070c41bf206fcc1c32070cc1bf406a9819a306dc41b2606fd419a406a9c1a3d06fdc1bf8066941a6d0b306af52066a419aa066d01bfe06bdc19ae06ab01c2206c9d7c019b606cac25508601066d8a0819e2067d41b3076c069a86a9dc06ac6b040699819661ad068d41c2306e901c24131070941c26001c2e070bc1bf006fc41c30070c41bf206c901be706fcf29368ec1067a85081964236067fc1a33070841ba2067f81c2213c06fe830708c1a29062ec19f306ebd5ac6d81a6312d1390688c1bba068b41bbb06cbc5b04e01a28001c2c070b41bee06a88fd419642aa2b40b0001c2b070b01bee06c841bf8067a419f1067cc1a61001c2a070ac1bec070b01c2d06c801bf206481df049c1b7f067a00070a41c2a06fac1bec070ac1c2c06fb41bee070b41bf10620dc9658041bf706fe4580193f06ca04bc1bfc06ff41bfe06ffc1a21132244c44fc594406ea04ec6c41a3e16f96dba3a045801c2116f001c260709c18b11bf129065e00070941c2606f9c1be80709c1be906ef81ba406ac41a3106e981ab506e9ea13e8ec1068d3e9c842411ac06aec1a3acbada3b061ee8ca81001c20070841c22070901bfc06fec4fc1bfd001bff070801be106f881c21070881be3062a81b6006bd41bb806f901c2306df81973068b01be70075427043c41ba5299e801d4c8411e706bd0197b062bc18b57bf2716a4067841b7f76906d841b7e06eec18bc06df418b40a7062e09c820e50722260ef06fb17681bee06bf41bf906c13c06fe81bf8067d81bf406fcc1bf20e606fc439c3a43a01b740ea4300648819bd66a06bd83ac990ea0006ff01bfd06ef81bbf06ff81be006cf41af206f841c20064c81be43a506ddc1afc06dbc1afd06fae9d9502410659c78c1883b25460106bf03b254201069c4025944811ed063fc19819be064b10f07e9ffdef018e106bf01962064e09064e4a87cba3a041bac06b90c062f01bf4b87ca3b04006fd41bf606edc1bb806fdc1bf806ee41b3606bac1bae06ee81bf906dd0192b068881bbc06ef59d01b7906f9c01cc844107a4b273e07b061d47d9d801f41b7600ca435041bb106dd019b77fa06dcc1b37066e81f418b3062b81a3e28df1edc1b6e06bcc1af406dff27f6a281062ec1be1061f98ac19fb3f30fc95480419310628c18aa062b81af30b4064f41af5064ec19254350ec8768041ac1931c8fda7a041a01ba464cba3a041abb)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41bba06ec01b31073b01bbb00da83404036a0d8100da936041ab406d8c02a18c4106f9d273657b42207190a06da86073b8e073c81bf70f25ef3370b506fe818f007106df81aff070c41b7b06ced8d6e7b5da81071a01c72070803ae50a01071a41c2807086e729d28186ca74a041cad070a81cab070801a64001cfb073f01cbd072f81cfd073f81cbf06dc41bf1072d01ce00738c1b38070e5c841c7f073b5bff71cc4241070c01ba906cf5fc4af10f0b801b3f0718c1978071d41b3a6aa06d81a896d1bff69bdcec15a906da11f5d0db8548056881aa40729c1c2f069801c2606ff00073dc1cf8072e41cba073e41cbb06db41bed072c01cbf06cd04070d5bf41ce96fb070d81ba606ce8af5006106cf01b376a706cf5bf29b6dce8167706cfe176cca81060001cf4073d41cb6072dc1cf6072e01b6a070d41bea072b41b21073880369cc41073941bea0e50a806fb6dd084241071d4021cc0c1072b81ae806bc01b6cfed830905cd8182606fe9cb9fd80073bc1cf0072c41cb2073c41cf2072cc197a06f941ca8072d01b6606bf01cb7761181c2d76b741be6062b41aea06bc81cec072ec3070a0cec1c2907806f90290aa01bea227072a81ce4073941ce60739c7e41ceafedb839040073b41cee072bc1cef073c01cb106d8c1ba3072c81cb506e901b2a071a01c600bd071f01c66067d81c3c06fdc8a41bb906fe00261488100c873504bb09ec1bf907180a881ba8001cea073ac1cac072b41cec073b41cae06d801ca3072bc1cee06dd81cb1072c81b27769072f01bbd06c996a01c29070801b7906ea802a1c0c106dc8abfb63dcec1219870a041c6206f9c1bf0070e81c600eb9218041bf6843a70b041b6506fbc1c2e215430a05fa9ff41b2a7ef341b2e06cc0406ae81c33072fc1c72b96d74b041b67071e01c7406cd41bf2071c81c70072e6e728ca81072dca9c1c6b070cc1bf9001ce1073881ce407394bb01b303a0101b7c06ce41be306df656e0ca811e106fdd2cf6ebdcec106fb41c7006d841b63001ce1072881b2b4621bf85ba32a043a54860100cb850041c6995eda4a041b764a7da4f73b041bf0067a01be7071a01bbd068840072e01cb9071ec1cbb06cb81cbc5fbedbf73b041c6306c81cb41c75321b70b06172cca81070a87f81b7127006fb08590c28106ff81be3001cb3072d01c75071d81cb5072d81c77064f81ba9071b01b69071e01cb706cfc1ae0071e81c7b06da81bf172f06ae81baa00b743104700edc92041bb106db8bf41aec1fc071f81beb00a7303047f41949a41bab1e8071ac1ca5072981ca7072a06d445a776c071b9bcea1eccac106cfc1ae6070bc1ae296da72a040071bc1b3906bdc1ca8071b01c6d001cac072b41c6e071bc1cae072bc1c7006dbc1b2206e881c7106ce01c7406ba403b72581071e83b65da014cbd81c2506ba81bfd06ed0cc81aed06bbc1af038206bd11512001ca9072a81c6b071b01cac071b41c6e072b41b355ec6fe070d5eb01c7f7355f0060ec906d901bfe06eac1b650719f25b6d2c1a85b32b041c3cedb3219047ceea190e41c86db3b0769fecec10ec8648041ba6001ca1072881c63071901ca306bdc1b7706ab81c6906af81bf506ef41bbc6f966b1f606afedb309047d87f5c86cc2c1ca7d32b04e001c7d071f81ca0071881a730c5d5bcb2fae5681073001c3d070f81b2706b941c2900dba37048bb6cc842412335c0071ec9ec1c6506fb40071dc1c78070e41c3a071e41c7a070ec1aed064881bb806db41c3c06c8c19eb06bb81aa4070fc1e81ab4070dc1c3606bd6e9f70ec12e22d485cc2c122e22f06fc0186906ad41be806bc419fc06aec8c1d970cac122606df81875 (cond (Nat.blt j 13) 0x1176072ec1d7e072e81d7f964ba3b041a60001dbf077801da1076881de10768c1cb5075e01de3076981daa073f40369d001076c01cfde73210904039d0d410dfc88a5f89f81df99d1dd818b30708551fb7e906eb656e9ce81075e4c068ecdf0af00076e81dbb075f41d7e076f8186d072b47e41c7a071ef176a1281070e6a139cec1075d81a38436d79d2c1081d7720de03ccae03d01ba8001db6076dc1d78075e41db8075ec1c62075f82ea5960106eac036e540100db850043fb656010fed85804f386edba70904dc43b0ad44964a73b041cbec5d964a045001d620fa27e2e5001d60074fc3658ca010758367aa1a81072e40075ac1d6d0fedb98043fb6e2011f35e20e56710fcb958041cb0074ec1d37072d72ffb6281c5d864a0761b9cec1001da20768c1d64075941da4076941d660738c1d3b070b81af606fe41d69075a8594029d514106efc1f8191fcc1801cbf060801d73071d01bbd073801c30071842e4d881cbe00f7435042e81c330eda3280436a0ca01072dc186606f801c2b362172441be8367067f86064f41ab2641ab1681aaf0ca8d6e578cad81d7906fb41d35065bd7901cf30ba401aad0bb24a9c1b25073e996e0ca81001d7c075f41d3e075f81d7f075801d61073ec1d64075cc2e588601075c4ab81d70073ec9073f2a13dcec1001d79075e81d3b075ec1d7c074f41bef071bc1d3e073e01d6106ed81bbc061c01bbe65ba32a041981bbe073d01cf985ca32a042eedb68ca81073d81c3207490aa4c899805067075c4ce6e768ca81073a832e48601075a81d69b5ca84a041cfc0af072881d280e02642ab001d750658cdf656e192810ad06f801ca0073a02fb2db692c10cb6218040075b81d6f074c01d70075c41d3206f901d3306a901be5074d9ac41ce8075901ce62d98dad080738cdc5f841bbb33106fb82a818b3ba4f73b0402548581062e41ba0071d83fa54601061c657b6128186da32a061368ca8132306f902d5fb800759c1d68074a41d69074ac1d6b06fcc1d2f07495dd01bf90da8628041cfd06fd98861c2c1073949f49e000759c1d28074901cf8072c81c6a074d41cb9073ef276e1a81441c3f001d620758c1d24074941d64075941d26067b41c38073ec1d27073841b6f074a802a1cdc1074bcbc81d33070e0d907901c7b0ea072d82067841d20074841c360f62fa070f09e41cfc074d81d37074e01d392660b52ea074ec9dcaa0aa41ce227a073840075801d61074881d23075881d24067ac1cf9075901bec074a1ff01cfe00ba735041cfc7a206dd4be01bef277072fc9c80074f81d3f074801d21075801d61074881bb4071fc1c34073dc1b6b6a6774073cd6e58f01ca225f9c36d8ca010c1d2b074bc1c3412f0f2070dc1cfa073801bb806cd0b81fe5e8fee9cc241071981b70061880074ec1d3c073f41cfe074f41cff06ec41c31073d01d2306de01c79761074b5cfc1c7a06fa81b7e060c8906e80a768071a81c3706e8436e19201072a18bdd88183073f00ba63706e9bdcec106db81b6c85da32a05ae00074d81d37073e01cf9074e41cfa06eb01c77070b01cef072d41be206e8019b6635072c91071d00369cc0173b0749dce40371ccc106f8c1b77060acbdaa1bdcec106de002a18cc1071841c7b072cc03698d416b906eb05cdb841c2b123141ba05e1062c02e54860195da73a065768ca81072e4bbc0073c168432d48601141cb72edb5da32a0552e8ca810edb548040b6da73a0419aa3f6001d260749c1ce8073a41d290719c1bfc073d0adc1bfd1a9071803e17d6e729d68106ffc1b74575001d24074941ce60739c1d260749c1ce806de81c6506fe81cbd 0x403b69dc106f076f03841d260700818b3074f81e3d064c03941cfd078ec1a83b8df86e41c6e1ba001e7c079f41e3e079801cf2075c81ea00628018a2072fc1973060d81ce1062a41c6d078e8df41a40079ec1e7c078f41e3e079f41dbc075c41bef072a01e69079b41d721c3ec326d2ea230c9da75a041f40079e41e7a078ec1e3c079ec1e3d078c81e7d074941cf0072981e76078e41ca06402e9cdc1078d9deba8739048b03faea601073c82d82f82d0de94061880079d41e76078dc1e38079dc1d6b079e41cec072841ca2078f41bf506fdc1bf9070073c41bfb0b526706ff01e7c079c81c3bedb8739041e61c5db84a041e63070881e79c9fdb8a04c44dd81e306053ee3e0072a46001e71079c81e33078d01e7306bf01d67078d81e75073a01c7d071f81e390719caf81c41c83b002e54d8106ddc1cb5070d8595a078f81e620759c506fc01bf206fd01ac1cec0b0079a01e3d079dc3f6e5601078fc1e75079b8942838e9cdccdd01e2d576ebf8ec13ea3bc0729761f8cac1001e6c079b41e2e079b81e30076b41e3424036a18810fda868041e210fed868041e39081e68382a44ac1d63077f01d62001e68079a41e2b079a81e2c06bcc1e6c072fc1c751fd421073902a0e801e6f0b00a6d87eb3b041b863b536bda7e32b041e2496ba72a045001e64079941e27079981e28072e81aef079a01cbb071c4b247e4ff41ce00a43ff0ac0a2da7eb3b07acc84241366078808edba7390610a8c2c14b9077cc25908201cbafe3b0419ceb02ef6d78cac10670ab0ad001e3c078f41e20077d41e601ad077e7b6e8c241077e40078e81e3b075eccfc3f01ded081e078c1e81d33074d00078e41e3a077f01e3b077f41caf06b901c66707b8fc81841e4fd0dc4188db83dc32e192010b536674189f3a6001e37078e01dfa078e41dfb077c01e3b077f81e22075d41e29074a81d7607b073e36d79cec1da4e73b041f41f81cb5077cf6eb9cec107f001e33078d01df6078d41df7072a41d74077b01dfa0ac0ad06766e281d71b9da73a04029cc981067c01db50788c021cc9816e7ed73109041cc1cb8072cf69b9cec116c076fc1de3074f41ca9074a0227b3c2a49c5ce42a990ac001defb95d74b05b907f99529cac1001e2a078ac1dec077b41e2c074801c36070dc1df2077e01dfc074849b95d32b04025508010cb942804306eafb69d024106eb01dfe06eb41bec001e25078981de70789c1c7b073ec1c7c070c81d2fb9da74a041c671c1c691b906fd41ca01f6b84d32b041e2006cc91980078881e23077901de5078901de6071e01aad073e01c2f077a832e54a0100cb954041ec1b2772b06f9a1968cac1077dfb69cc2411b33b73b91bd076bc1ebb2e1ce41cbfda8a065ae1d281da7fe3b0425908601367864a32b0761b8cac1b5d864a040077d41df6076dc1db8077dc1ceb071b01c22076f41aea3a100ca846043fb2120100ca866043290ca010ca632804ae03812076f8e841de20739cd06dc81b74071b01b761e2401ceb0085420041b7606b8c1df6cb5da4b041bbf6640e30c1bb6101a01bf70fedb5804bb4cb038c1a01be81c1a48001dec077b41daf076c01da5077c01a6c070881daa0709819380708c1bff001deb077b01dae069d81ce1076c01bb3101be108506ec4bc02d41db83236ce901df3005db5ea3b0595c0077a01de9076a81dab077a81dec076c01bbb2e9ea321090761fa8ec1db7ea3b041deb06e8c1db5001de4077941de6076a01d25075f41de806fc41c22c5da74a071b69d281076bc315086012a0)) (cond (Nat.blt j 15) 0x12bb001fa207e8c1f6407e901f6607e981e2e07da802ea548106a741f3f081eab76707ce0fc0eec007e801fa107d881f6307e881f64077d81ee1079d81f6707da01dbd06dd81b7806dec6064fc19603ef060a7276196810669019b506ec18d00290c8c106cdc38b61b9d2c16644abc9db85a04007dec1f7c07cf41f3e07df41f3f079c41df20f2077dcdb418e8675d950a415d9528cac1c4da72a043fb5da01db9e76b042f82d81bf46fa724477074943f6e520100db94204036e51010db9408041caec4d952a04036e100100fdba5043fb652010095402043fb612010639fb69c424114ea9fd0192506a976bf9da81c4d852a05bab6179cec1001f2a1add95e73b042a1b9c007d941f6607c9c1f2807ca41dbb072e01e3b077c42f0d0649018b6e76542905ca83108420106ce41a3ac4da82a041b3aba8e76b0418f2583b0400b732507136dca81065b01d81cbe06bd8007cf81f3f07c801f6007d881f260b5edb721907fadc8241073e81f2c37607d88e8c1c018f1c4d862a06ea188641001f3907ce81efb07bf01f3b07bf41daf07c801f21075d818f93a87e206894193e067ac196f001f3807ce41efa07bec1f3a07bf01e2e077901daf07c802bc02a550c1954a32b065529cec107bd41be70a206e4fe0fdba9804f0ea1ef068ac1eeb0ec37137206cb0c5802190841078b01ab1205072bbaea10e41781db20bd72106eedccacc6c1feb31090530627c007cbc1f3007bc81f3107bcc1ee807bd829819e1181ba8c5db74a04192cfdb7109041a21062f9074007bbc1ef0066f46062fb176a0e81001f2a07cac1f2c07bb81ee307bc42843604341ba3067f81928001f2907ca81eec07cac1eed07b881ef0063bc5c41dea00c54340418ec0c5320804192506e80007c981f2707ba01ee907ba81d7c0799c1dfc078c002ea1941075a01afb06bf4695da84a045b002a191c10d95328041de395a643a041b32001f2107c881d77074b41deea10864106da050c52108071769ca8129ed3b5d08241001efb07bf01ebe07bf41d71078f01df1075c818e4181d7606ad2e990864106cac1c75076ec6075eb176992816e8eb73109076badda81001ef707ae41ef8075b41ebd272067bc1b7f066a2ea10c641071c0007bd01ef507ad81eb707bd81eb807be01da0075ac1d2107aec1ebc00c54240717610a81c5da82a07aea08641062841ec607b801ef60c19e9062e819a2062ec1c6b062f3613acec1001eee07bbc1d64078bc1d6916b065d8192dd8eb76a07fadc4241001eeb07bb01d61078b01d730c1d66065cc192a072a7b6dc4241001eea07ab01eeb07ac099419e2079f8197b001ee807ba41eaa07aac1eea074f81eec074fc1cf507abc1eb007a981ab900ba836042d3b6e95241edba719076ebb5ec10aaedba3190599002e94d01069e3b5cc8641500294c0c1dbafe7b041b286636b2065c83254c201068901de8079bc706d07ab81d660c1d39077b41e73573062db6eb9d2c15a5001ebc07af41dfd642a31b079d90864167cdbae76b04007ae01eb9074b81df9db8e76b07b6e19241e764209041d30001eb407ad41e7607ad81e78074a81daa079b41d2b073841e7c2c32e8ca013b40ba320804032ea0c15f5ecba709054ec1bec06a87b5d95241ed742190419ec069919bc196157406bdd9c1b8c1d290819a50799419a22eb001ead07ab81e6f079c01eaf0748c1d24076dc1dbc864a70b041cef06a881b35532640b0419ea2ea070995cc18a3001eaa07aac1e6c079b41eac07ab41e6e074801bfd077ac1e63075801e6f07ab81bfe074841e71079c81d6106ffc1c20070841c220708c1c24070941c28070a44a403fb710107ab83fb71a010fedc88043fb726010fedcb8043fb6a201725079e81e7b06fb02c0688036a4d01070d803b68cc13fd0739068c1d69a93210907b4c842410cb9328041b4f141e6a076f403a9cd01078881e70 (cond (Nat.blt j 16) 0x41ffd0a0f428210a0a0307ce400a0e0283907fec283a07ab81f7907ffc1c6906ba81bf106cc400a0dc283807fe8283907fec1ead07de01fb607ab81db228f060f8e4e807ac803b6614106cf01bbc06980706df41b7206dfa50a9c6c1943a71b041a614e70608c2618c60194da63a06e98c42410028300a0c41ff407a981da307fa61b69ce81201dae4e206f9938c1a2d001ff007aebeea10e4107ab44bc1ebd066c40261080106dcd2ff2769d281112f000a0a8282b07fb01fed0a0b01fee07a801f6b07ad81ff2c9da84a0418304ba07a901baf068d019a907ae41fa9112f52f25369ce8194d863a041b6e068d01b6f0028260a09c1fea075e41fbf06893fb61c64106ef13881ff60028240a0941fe607f9c282607fa01e7a07be8282807ac01fec17b181cb6065d419774677ea06ab51c41bfa06bec1bfc141fe2068bc3e41eb44660c1ff343e07c9118c1a2e2f695da63a041b6a07c06dac1da2068c000a0882823079e05e41de0065841a77079ad1841a2f95db63a041da0066a00177063d418f426643f001fff0a0801fe107f88282107f8c1e7507d801ef50a08c1fe6176066f880054325041c2f06ac01be60a1581bb7064c41ae006a9c407ef0036e91c1063c81ff7063d317690a8107ebc1eb5064c45ac3fc1e01932071d4193607ecc1ef8064d0007fec1ffc07ef41fbe07ff41fbf07bc41fe306bd01af207db81fb206b8d0e10e403690d0106fc8368c82010eb001ff807fe41fba07fe81fbc07ff01e6f078941fe0075cc0150c8010c193d07ed42fc3b01eea07ae03bc8d41e7706cf03e4197b00b7315041b23070fc1b3d075901ef6075981fe512c001ff507fd81fb9079ac1f3616c063a818e907ea002e9cc8100cb956041fa8063f5d07ad1e063069f01faa06de41f22079b8007fc81ff307ed01fb507fd01ff507ed81fb7079f81e6907ee85a43fb7120107fd85b81c01de70cb9538050f47c07c49ad4e61ca8107b890c81cf6063e81ca1184fc036ea0410e30e60cba95805c00db852043b839c8f0a9c1ae307e8c2e82f81ee50759c1b6a0bb0f8079b05dc1c7500b7323043b819b70fa0fd001fea07fac1fac07eb41fec07eb81e6007cac1fa307fb81fb116107ea1f07bd0b06fed9fc1b40290c84106e884b48cc02e90d0196ba42a048d08d44d9efc8d88dc1c6006b1418c1f7ad96e74b048df17658a81871a70b0439c6001fe307f904e8db13c81e7b61c4241064f84c5d862a04390007f801fe107f881fa4078d81d3307ad81f79078dc1ded137074ec1c7907a848a07f818771332038d4a61c681e765219041afc0690740fa1d066806dd41f7107dc818e622c7ad0963108041d3c07dc91b88b6a190c641ed863190727619281001fb907ee81f7c078bc1d2c07be87079841f6e07ba01e3423612006412116b00db954048988a0564ba73a07176d9281dbfe76a05cd8f2330e4074d01b6b06db01ac00f01c1a6272a001fb307ed01f7507dd81fb507edc1e2a07dec1fa307ee430ef181b69078e04841bfc07d906803f1cd03f6e16010f4001fb107ec81ef207d901eaa00c9644043dd185b062e3176e5281001f710eacbafe7b041b6372e0bc1c007eb01fad07dbc1fae07dc01f650788c1db9123162065b5ebc1aa307d8df9c1af200d87600458c4f550eb0fe72f6710fa181d26079b02e90ca011f20b200a6437040298c8c107de41f3c0e40ea06b981b3e729069f36139cec10aa0b6001fa607e9c1f6907da81ee707cfc1bb72432590e0196ba43a041f3707dd47d58ca1c2c1 0x7f618c64100fdb850400a38828e30a29028a50a39028a607ce0282307ee0287b0a39828a92396543219041cf2776068b01c7a00e7645041a7f072b85acbbc32990e01da6e74b04c0a2ac287507d994d3b69c864107f9c29819280096424041cb20a1e818b4072d0880406ff81d3506fe81b6d1b606dcc7e20ee9ca81c5db83a056817a0913e0028b90a2e8287c0a1f41f2f0a1c85bc1bf706ac44065d01e3886ba43a04dd97984f04e94a53dc3d9e8036e54a010028b722d00a65350717698e81069b844f31b777c0f62b40028b30a2d028750a1d828b50a1dc1fa90a1b028b70a1ec8a828a34ed4f04f112f0a2e41cab0a1984dd3c840a1c47dc7bc1bf106aac4c1dec28a42b306db03d717618e811b500c53240400a2c028b10a1d028690a2d089c38c1a3d0791a523f068f81ba71a2068fc00a2bc28b00a1c428720a2c4287307fc028680a2cc1f3b0a1d82877181ce0072c41c7714287e12b07ebc286206ddc19a40a1b41e018b2081bed06ab81beb07cfc1fa70a0bc00a2bc28700a1c428b00a1c81f3a0a1d81a7206d9dd94287f00ba845041b78ba43219041f3c062c0282c0028ab0a2b0286f0a2bc286207ccc1d018028690668000a2a828ab0a1b0286d0a2b4286e07db41f2007e8028ae22107484c00c9764041a828760a1819c7725c864107ec80261c981071f41c7f4e6201d394f60b007de930758170828650a0cc197c0a0e9a0a0f000a29828a70a1a028690a1a81efc077e41f321f666f0cba948042e418c1e6c5a0a86ba3b07276e928107d9c1e2253406effdd8c864194dba3a041b41954d000a28028a10a188286307dd819f1067cc1d22078f81901f7306edd3893b460a11400a1fc28a00a18428620a28428a20a18c1f750a28c1f2b0a19c7d8286e00c9652052e12f01f7e067d41c76064fd2f726368ac1101d2f067c01cff06a9c1f7006a841aa34ea06dd01f8283b06dcc1aa807cb41ffd4bf95dba3a04db81ea8cadc6c106f881aaa06ec81be30a1b14a800a1e8287b0a0f0287c0a0f81f700a1f81f260a188b981a394e907db41d330910a0e155cbb01f7306ff41fbf07f805d818800a1e4287a0a1ec283d077b02832065b828730a0b0282d0ea0a1a94a81c30066849cd4b419b5066c81e7c07dd400a1e028790a0e8287a0a1ec283c077ac28310a1807bc9a1bf81a266ff0689c29c03fb6cc10740edc508043b714a010edc548040372554100c9502040325488100c96500403255081067981f624b207484507fec19640a1a419660a08828231be102824083802860520070981977269523066ac19a8079c81f6b00286e0a1bc283207b901faf0a09c283b0a0941baa07df41bac07ba54881bf406bf09a01a78c9da64a0419754fe00286c0a1b4282f0a1b8283007b881fad0a0cc1c7d070d01c250e806684282332a066901f6800286b0a1b0282d0a0b8286d0a0bc286f07bdc28320a0cc36ea5201066b036e8ca010a09e568c828118186b0ca8648041fba07ff8406c801bea0a0e01f6006f942070bc3a81a2b06cbc186b6fe07f9c1b3207bdc00a19c28680a0a81ebd077859525c6da84a0400a19028650a09828660a0a01db707ff41ef00a0b01ba20698c1a6206e801ef406fec1fe40a0d428200028630a19028250a194282707ae41fa407ff01eba07db44fcc076fa5690ca8100ba431041b6424037258c13b91780986418041eba0064211041ae606f904941dfced9f76b0419ba06ac81ea606dd01ebd069aa98adc2c1a87b71b041f644c1dba00a6325053b81a644eb253b400a0e4283a07fec283b))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x10a3f428f20a3ac28ac0c1fac52d0a3a9e81ea3fb2e8e410a3b5dbc1e2307edc00a4ec293c0a3fc1ff107fc8f07fe0282767773673c0a1a400a4e8293b0a4f0293d0a3f81fb00a1ec28f307d981cf87b77b507ee13b9db401d0c04107ed020a4b81fa756d0748828a807eadca400a3e81fe47b477b074d828e9fecb739061b2dd28196cb74a0428630964308041fb6db864390400a4c829330a3d029340a4d428f607ea028730a0a028eb0a3dc293607ef828fa2a9181a7562a0a2b029280a2a850a49028290a1c01de41028f006e82a1ed0ec106dd1d901c3407f841fac0a2c420a3a12a89a400a4c029310a3c829320a3d029340a3e028ff0a0a428300a0a1df000a4bc29300a4c428f30a1c028e80c28bb2ef068a1dec28e20a3f028287627a07a10a0ac1f3200292e0a4bc28f00a3c429300a3c81ea10a09028e707f9028ad0a3d81fe52a5081feb07eec1baa06eadec81bac06eb43074841c78076bc490ad428fb06fa828e10a2c01a6c56c0a4a01a270e30a2bc282a074981a295bf0a2b8282c56d5e05bd56f56e5e10a3fd5c028215710779c1de0073957881a6a0029302a42a862000292c0a4b428ee0a3bc292e0a4bc28f007e8828220a4c01fb807e8c28f30a3d01f692a30a2cc2d4028c84c107d13b0a4c0aa019eb3f707ed01a81ea6076897cd50a3ed5955a15a403f2e5010a4c01d22074940294c881568181c2006cb41dab07fa81de2076ecdc45e418f71428e722b63b1f823500ba32304acc18f7feb320906ea0c4241238063e08d48a400a49428e90a2f89f1bb89841c6b0718c5e01bf92280029240a49428e60a39c1f7a07fe8292807ec09ec282e281b3e441ff706ca9c0095431046b82ea5520156f56906b8402a54dc1367069f1951c82c106ad46f8ec4da73a071361ce811b4141be2069e81aac1e406ab48c86ebadcc86410a2ef136dce81264233075e8f170079ec187d37a0028fb0a3f028bd0a3f428bf07fc428b407e9c1f720a38cd9c9c81d7d06cc41fbc076b4d8c292233916bed8721905e06aa01aa90c8d81c38072c01c390758c21fd13d0768c4f0694988db01901ff3062f01ba80028f90a3e828bc0a3f48a05b05cc1f7e061e828aa23b2622a80028f80a3e428ba0a3f01fa4068e828b61f30028f70a3e028b90a2e828f90a2ec1fba07db41fed0a2c028fb07e8c28bf07cd09b81bc28e40a2b81f7f56d0706c28210a2b01c5df41ced0a0981aa677e073bc1f72073c82068e428b51b307fa94e87c81da90028f60a3dc28b80a2e81fec0a2bc9b7b6e90e410739cee765439041fe706be85fc8f1584c06acc1a611b2069a00310c9010c1c311a922f069ba52e9ca811a61a10028f10a3c828b407d9c28f5268070cc18bb2281a7063a018e9069b46dc4079c02e98ca013e006aa948028f6c9fe76a04db418700028ee0a3bc28b10a2c8286d265066a58cadc6c1061f656e98e81c4db63a045dc5e14a81bb213700d984704197307898186b17f0709068c68800a3a428ea0a2ac28eb0a2b41f3f0a2c41f2606aa54e01aee065c800a3a028e90a2a828ab0a3a828ac07cf828290a28428b007c948fc18ea075a81afe07ea41da1075e81dbc33036522f527173230101c2606dd81c7e00ba6400616e99281062a04c4b984bc9e04c84a0cd018671e93361f51600028e50a3981f3b078e05ec885dbc1c7c32b071a84a41e64277273 (cond (Nat.blt j 19) 0x429a15f8063d03801a31069997d41f2a0a0bc00a6a829ab0a5b0296d0a6b029ad0a5b8286d0a08028a00a58c296f0a6b8297132107e0a4c44885ac29770a585dc803725d41075ec28b30609c1fec075fd8b81da15e806c0a39c1c280a5ec1e69075f81ff40a398306bd01e3b06bd81a2d23006bf01e2b16d0a1f17c16e41b57ac1b2406cf96e327f5da810a2a029a4067d81d3106ec81b241a60698c1f270a2fc282c5f35f2068d01a2e0a5f818f15f50029a70a6a029690a5a829a90a6a8296b07ff428e80a1f429600a0f4296c0a6ac1ffe0a5bc283e07f901ec28640a4b81b6606d9d7d8287a701d656429220a29c28b007f9c1fe80a48028a90a0801fff0a0852f0199307c881e6016618297d56707fe01ee200cb9770428726e20a5ec1d3a0a3d4293b074cc28b5852a70b0428200eb5208041d2a074bc1ff607fdc18a4feba719041d2c074e41d2d066d400a68829a30a59429a50a5981ff80a38c296707fc4c0a2c41ffd076dc1d280c1f780a4bc29300a4c42933081d385f628196f074ac00a68429a207fdc1ef4072e41daa10182b074e051e507c8070029a00a684296207fd81ef30a690282c0740a49d0c32e35dac1181828060a81cb7076a01d7dfecb719041828074d65b2dce811e107bf37218c641db863190428a907ff400a5e8297b0a4f0293d0a5f8282606e0a4841d30070a17b8193c064ec18f1075e020748c1d240659c1e6207ff000a4f41d2106290287d84cb73a041e600029770a5e029390a5e4293b0a0b41ead0a08c1fa40a4fc282e2ee06b0a0d0292c07ffc18c1ffefd74219041cfe0629418a1078fc1d740a48c1eb6061ac1821061b01cb50029750a5d829380a5dc29780a4e41feb0a2d8293a0a5e4293c0690a3f01da6075dc1d3d075801d2e0758c28a30758950a5a8296b10032e10c10a48e56e10e810a48000a4d418e50a48c18e6060ec1ff47fbdbaf74b041b690cba4380400a5bc29700a4c829710a4cc292807df029362e6063068981cab2e2141cad07fdc6064e588c196706bac2074dc1b67201c370a5a81965060dc00a5b8296f0a5c4293207f9028af0a09029330a094188282b0a0b829230a1f41fe9073d01bfc06de01b27063c06064c029630a5a42964b9da64a04d9c00a5b0296d0a4bc296e0a5bc293007f8828ad0a49428220a4c41f790a08cb8c18028290a09028f60a4b02967281a23072a0afffb5c8641072a41ff3c96d72b041934065881ae60c282a0a3fc3f428790a5801fe50a4fc1cf006fe01b74b5ca64a041b220029680a5a4292b0a5a8296b0a4b01fbe0a2a4292d0a5b0292f2bf7028ef075e41d3006d801d21069ec1c3095da43a041d35071904aee7690e81064854a5906812e7065e0293bb5c862a0429390029630a59029250a49829650a598292707ee428a40a4a029670a4a8292b5c28ea0a2f828630a1b028bc0a2c828280a19428f60eb532804282d0c1d73075901d2a074b41cfb069dc1d300a3cc28700a3c41d2f0a3bed7210e810a4dc29360029600a58429230a58829630a4901fb607acc28a107fd829250a5901fb707fdd407ff428e707aec1df90a3d41ce50a1bc1fbb07398207be028ed0a4d8282c0a4d41ceb0a3a41fb2067cc1ce7073a01ce9073a82877078a01ebf073d81cf7066b800a4fc29600a48c1fb507ac828ee0a0b028f05b30a2b41cf507af819ad073d800a4f8293f0a48029210a58029610a4881fb40a1fc28340a48c296207dac292607decad5ea81d310a2e4283e06ec829300a0d428b70ec954804283f06bf41def077f01dfa101ff50a3c028e7 0x10a58c29bb0a2e029e70a1e4282f0a7a429ea0a2e43d828bf0a2bde37a37e0a7e029f907da81c76078cc1e24432731b041be5071f401cc81c100a7325049ec02610d0153c0f34770029fd0a7f829bf0a7fc2a200a78429b60a2cc29e20a1d0282a0a79428b40f10a2e828aa64dd4de429f30a7d01f6507de090a6f4400fdba106ebfb5e8136e3f04743bb0a4e41c79071e8297f0a7b43c000a7e829fb0a6f029fc0a7f429be0a2c029bf0a7f828a60a78828b10ee0a2dc28a758dc829ff3763770a7c029f107d8828640a6e030a2ecbc82a21438074e4ba419e93a5081c78071e4297e0a7b0ff43bc00a7e429fa0a7f029bd0a3bc29b23705429fe2cecc1c662ea2fc20ca400a7e029f90a7ec29bc0a3b829b136f5029fd0a3aca061dc1c652fb326328c54db3b046edb31090400a7d429f60a6dc29f70a7e029b90a6e829f90a284286c0a088db03a510a7e8dc429eb3f52372f8323c5d872a04c910f003b61d41076a41d32366078f0c889b4c9431829b12e2a82b31b04df4b8c00a7c429f20a7cc29b50a6a81ffe427310a0419bf873a71b0428e20029f12829f32119ce83176e4a8110eb4cbe0a9cc681fe731090400a7a829eb0a6b029ec0a7b429ae0a6bc29b236118d9829e00a784e9a4ae9c68100c962404a0029e70a7a029a90a7a429ea0a6ac29280a6b029af0cd8c29bd0a6f94948e028e06787fab94d73b04ee000a79429e60a69c29a80a79c29e80a6a429260a2ec297e0a1ec29aa0a7a4287107ce4283c07fc429ad0a1f0cf02e428a20a5b028725a84650a08c2d0282f7ae717f829b45ff6206226230a39429e166a076f5891306e918d0a0a6901831069f02970074842923066b41ec1d230a6dc28b800d73250419ae6782829b90a6e829bb201f3f075b819b13f13f40748420a6fc19ff76407700cea56ea0e81064ac1db30edb928041d77074818d5a8819b0066d003254901066c43248420192b831a0400a6f429be0a68029bf0a3f829a4077b81da506ed48e41ca54fb066cc29b80629400a6f029bd0a5f8297f0a6f829bf0a68028fd0a5d429a10a690297c0a6dc6060a01a73073e028fa0a3c4bf01cfa0a2bc19a66700829b10a6c829b30a5bc19f723806f077b400a6ec29bc0a5f829bd0a5fc28310a3f0293a0a688cc82bc4077b01da306ecc1d740728f27690e81074b5c932a0419ec1fb072b41974072c0293a06bc400a6e029b90a6e8297c0a1b829bc0a0bc286f32f0ac0a1d4293f0a1941f330a1e01d62671466074d81d6e073dc19ea0798419eb0029b70a6e029790a5e829b90a6e8297b0798828f80a2b429700a1b4297c0a4d8297f0a1b8cb82ac28740a3c429af0a6b829ad0a6b029726a36a2067a81c240828aa0a3d41c337fe060a1e842938066f029370a806090196206095a941f770029b60a6dc29780a5e429b80a5e8282c0a3dc296f0a4d4297d0a5f8287600b5434041de6075f42d4c8201075b48c01e2d0a2b029340a4d41aec06bb41cab072a000a6cc29b40a5d429760a6d829770a2a4296c0a5e0ca81afe079941b20068dc1b260a2a81e35068e01bbd070bc28a606edc19355fa072a81b2e06da09201cef06a9029640c1a3f0a6a41ee062095b873a0400a6c429b20a6d42942938b4c873a06d3258a81dc87109058a61c6810029ac0a6b4296f0a6bc29700a5c41a6906ca0fc97dd7e41a380a68800a6ac29ac0a5b829ae0a5bc28210a5c0296a076d01a6206c9cbad7d81a37)) (cond (Nat.blt j 21) 0x42a660ba3fa3fb0a9d02a751018b0062c46069b428f94f74f84b2302a76b5da74a04607cc418f17261d0b95da4b05eed3dc2877253e084b7002a7b0a9f02a7d0a8fc29bc0a8d02a7f16f0a8882dcfe018e24818bb069a82a6896c874a0418700a8bc00a9e42a7a0a8ec2a7b0a9f02a3d0a3bc29ba0a5bc2a320a8f82a3f0a2985b42d42a7e3f53f60a9bc18ab062b01a680a3d070a9992dc28a7ea76549041f2c063b1ecdc87b690864128ed5da02a2c7fa07cf90bd4d52cb6e3a9ec1fea31090428700a9cb2ffaa2814ef002a740a9d42a370a1fc28a01670af3f0441b2a32906090f9851828fb1c8002a720a9cc2a340a9d02a360a3a029b30a5a0287e1660ae3ef4001950cc1072a81cb8dc96439042a3d063b8c9870608418ef00741010418a2eda310904259042010a3a21928c6c1002a6b0a9b02a2d0a9b42a2f0a38429610a1dc2a333e213f0a73e807285ae81ca20729068da941fa70a8e02a22466eda7319042974072dc28ad002a690a9a82a2b0a8b02a6b0a9b02a2d0a4fc2a220a8b82a6d0a8c4f804f42949e4f942a3f0a980707becc9c1ef50a5801eeb177073941ae30a4f01c6d07985ad860a8d82a6116b0a8e5a8d389bc01db307ba82a6f1606a86b0d8ea76a042a340b706f8c1bfd32ecb8fa7b041b330a7e3b6e84241862ba1b0400a9902a650a8982a270a9982a280a2e8293a0a8b028a11380a03e108be81e3706efc1bf86ab071a41aed002a630a9902a250a8982a650a9982a270a2e4261d86010a68c29380a7ec28f80a89c1fb60a8a02a290a8a828f9007541704287e3b81350a3f828ee07d3b93bd3be0a8dc2a3807ea4029d054100a751504029d8541075f01da0068a001c84001007210204ef8029c8541872a71b041be806fa560a89c29f106bc429640a1f41e30078c81e35401cb8072e429be0a8b10f4de84bc28e3c96d73b052c92cd1b43fb6d2010a3801a2fb9da83a0419ac068bc1ced06ecc96a406682e76a1681073f614e9c6c107dc4254c420127707ac41d6e06bb032e14a01068984071a45ac1bf206e801ab706792d3614a810fcb948052b50d8ba8ba019c00a8c02a310a7cc2a320a7d029710a7dc1b0eb41e61063941eaa173002a2f0a8c029f20a8c42a320a7cc28a50a5c029f40a7d8e9848c1ac2a343ab0a8959c82922073890901ee123d42f4aa6e306ce89c50a6d76a128106984cc41a41de4b5d862a04cf02078f818e20779882b1002a2c0a8b42a2e0a7c028a20a5b428a312006807e9c29e16bd067e41d6b0a4eda8019fb0a29d2a10c4dcc1cba2a61e00622e3002a2b0a8b029ed0a7b82a2d0a8b829ef0a284296c0a48429e40a8bc29aa0a0dc28383a20ff0670a8c0ea029690729dd42e0a4881c780f307af41f6732e6bf060f8df81c620a29828b33630096426043dc29e8068881ba626aed86439047d11e0400edb9504fa0036e54810a79c00a8982a270a8a429ea0a7ac188e8829fc47f4a03fb063bd28429b74a2002a250a89829e70a7a02a270a8a029e90a3ec29be0a7a82a290a7b4df0184e8429fb0a7d58fd98198998d8d02a2b077f59904081ca10a3f01eb76746b924ffc00a8902a250a79829e70a8982a270a7a028ba0a7a429eb0a7b028bb37b0f80a38428b106037c3a00a7e829fb07db01ca20728c29a80a7d8029cc5410f847c07ff513630a2b0196c5616702746666b407ad5e6b73fd002a220a88c29e40a7942a240a89429e6 (cond (Nat.blt j 22) 0x42abc0abec2afc0aaf4296f0a8e829ef0aac829af0aaf8286d0a4982ae00ab8429b01ed0a6d829a61354714754760abbc2af00a1842dc5075b48e41f2a07eb81efb066b90c9c86c10f8075d01eb15780a4d83fb5d201075d41d764370aab82ae40bf0a884eb41eea07bb41f701ec07bbc1f6d164076b94ac1ce87bd0f2b5d863a04de800abd42af60aadc2ab80abdc2af80aae4296b0a1a02a360a7ac2aae0a6ac2aba0a1a4296c0aaec29220aaf02abd0a6b0286a1e90a6c829a213146d0abe91c51c82aeb0abb0283d0b300a741104286f0ac063801cb300a421104bf428710a9142abe00a7535041fa30a8c0029cc501075bc1d700ab8c29e41e607ea829b10a6c95a95ad4954bc1b2c06ea0e9c29fb46443107aa0197b4e662fb96d73b04286f06afd5ac2aa53341763350aa853ed5b0cd800abbc2af00aac42ab20abc42af20aacc1f7a0a8c029e50aaa02ab40abcc28fc0aadc78c4ad19c2af446b0ab942ae60ad0600aafc9c9ca9cb02af51e677c1c1fc1d28067c429e2379075ad18818b90ab80656810196e061241d3d0abd82aad0c54208050b14bc29e7064ec1a79064f258ee86c10a8002aec0abb42aae0abb82aef0aac02a2d0a7882aa50aac42af00aad118c7804a02af14684690ab882ae30aa064cc18ff074e429e53ef52d3fa283d94a82a7f0f73a24ac078b82aaaa87b31b0400aba82aeb0aab02aec0abb42aae0a8ac2aaf0aac84991982ae00ab8428e46281029e3063f400aba42aea0aaac2aeb0abb02aad0a8a82aae0a3d82ab14601250abb91951982abf0ab801fa20a6a82af01f00f7071dd0f01c780958989c29e20a0d418fc0ab8428000aba02ae90aaa82aea0abac2aac0a8a429be0aa842aad0abb029740aac10fc6f04902aed4644650aaf82abf0a623b61cc6415224a1063e81966074d029e03ea3f70d4942a7a37d4a7078a42aa5eba8719043d51c4edc00ab942ae60ab9c2aa90a9f82ae90a3c81939ea74219041c1db47002ae40ab9428f0075a819370aabf6e8c4241002ae10ab882aa40ab8c2ae40aa9429a40a6dc2a7a0aa982ae54381b50fd0ab990f42ab70cb9768041d3f0a9902ab2767078a81f6106df81f7c769db9ea7b041e2bc9fea8a04cc02a7cfea320907b6e88641077d84ea3b0650ae86c1102ab707406546807d801fa006aa4fa401cc40c13bc2f807fcc1f62076b41c81e370a9a94d829b2864ba2b0400aadc2ab80a9e42ab90aae82a7b0a6b42a7c0a9fd0b83cc2abc4330aab42aae4b70b152614ee81ff12f9b9ea76a0767a9da812f40a8914a0193f078cd2ec1aa4774065981f3bc6eb84a0400aacc2ab40a9d42ab50aad82a770a9e02a7b0ef0aae10bc2aa90aaab17650a813e1d94ea3b041f7776243f322712dc00aac02ab10a9cc2ab20aacc2a740a5cc29260a08c29f10a6982a690a9d428bd4271a40ec0aad50b10b42aa606e2280a99defdf0a5c029714c1d2f0a8d02aa24b300a731105cd81df90b106db42a7c7387ea00a7421041b6e07ad5da81ffa60286b7240a1d8282d0a4a5dfcce02a633ee07dd418a456c069f6a18c42411f6e7aa2c15c28a70aaa592e1ce814ab52643d0db64280475f6ffb5a813ac5717590a812800aa9c2aa80aaa82a6b0a9b0ff838d08c2a7d5204bb0fedb6804bb64d73b052954801af6529631a04032dd901cbfed6a041ab5cbfea7a06d7590a8133593a8ec1002a7e0a9fc2a600aa802aa10a98828f40a6fc29740a8dc2a630a99028ab 0x1002afa0abec2abc0aaf42afc0abf42abe0a5c02a3b0a7c02ab30aafc29270ab842ae21ee1360abfd1d82af00abc46075b88e81f2b07ebc1efc066bc1c650c1d7607acc1cb9075e02376268638573002af90abe82abb)))))

theorem ok : empty (outer blk 23 620 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 620 24 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · have hx := x9.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · have hx := x9.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2221]
      cases h 8 10 13 <;> decide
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
