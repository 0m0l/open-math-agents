import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,true)],[(1691,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41c41b801d94c41142ea59601962a81b047bc02a041c12402282292332351b10e7137606ed9661ca810b521080471aa00a87070402a1c4c1872a41b04029c41c100a41030402202211f622b22c22d2222231e217c22517deda8219040372a1c106d965a82b04390036a58810af0e40fed968043865caa06c10fb0fd2210e50f20ed0f3d97e84b043cd96e5ca81b5d972a04372d96010fedb5806db290e81dbe876a0436d8ca01007c47f07f47f820600b80a40b90b70f20e8007c07c47ec7f07f47c87cc6c87d1a1f517400dca83045ec02a1cd4165a1a07e58b106c16c7d01800290c141701847d41a84fa0c6a02c10fdc9680772bf92c10973108044eff90c8641b97c43b0549cc4281d87e43b06a1f90ec10780b6520806db61d6810671bb007ac7b478c1fc4fc0194c98107d0652108047003fb61a0100eda850618b506c141da80a0401b81b91ae1e31e41ba1bb17a17b1bc0c98768045ec6f01a5072a028143ca80a041f2e63106c1b98c43b044fc1e3b6a1d241629831a0402a101c1841a80b041c8029041410b1008310307b72612410653108043725da01494ca906c1174532841b065f294e810987538042ebaa1d5241875a41b061ce906c141ea80a0425d44201098732807617906c1cb9754904c9d44281482d8c8201db9ea8b06db614e81174005e45e85bc6945ec5f04f05f44f45f8394398194c82010e6161329810a0614e906c1b9ca85a045c42e54420116e009531107b6e61241b93c41b0436e4ca01005bc5c05945e85c45c84c44c83ac4cc5d03b3b72a064159706f601c7b61042416018036e5da011390b97528044d9d4aa06c11330bfb65d84b05e0fdcb68045898ae50681dcafe8b076e7a12c1fe8410904016316413916e1701251260ec0bf127000002f042fc01484001008510305949d02c100871070402a0414100a8705050caa06c10ca876807b72a124100dca85059975a84b05a381bfb72106410075103047971a80b04013e13f160161e874109041cb72ba1ec10ca743804012513a1311321340e3b97c84b058ae5c6810fa0dcb628043ded97212c10f4004a84d44d84dc4c7a10c864100e87450772ba12c1dce876a0597290e810dc6528040edba849076ebb22c100a984107b2104241629841a0400fd0f312812912a12b00874130721d04241643bb72104241a65c84b043b729a01edcf87b07fb7202410dc743805d07202c1003cc3d03a43f84803d43d82d43dc1bc3e01c19661ce810f965a843a072e610241ba8ed4b05cc6102c1067629731a06a5f50ec1003ac3b03843d83e03b82b42b819c2bc60681c8da97549053629751a042ef61d44241341b400e70e80bd0f20f30f40ea0a90aa0637643219043d018c2e590e01009654104197e1d04241065741840b05d06a02c1dc7410904195965d0e810da743806d971d2c1fed840904297b6be1ec1532981b041d42ea54e01a95d84b0400b70b80ad0e20e30e40b90ba0987628041e42e81e82ec021d5041cb98549042614ca0107c07ab6ca85a042e81e2a14c4241627531a061d690ec1098752805d4a906c1b6ca75a06db69d681ca7ed4b07fb69d241ed43219041d2a1750ec10029829c1f02c42c82cc2a41a0f000004f042cc2ea5da0100b965405b0b96538055765321904ed87410906a5d042410b953280436a1da010ed876806a761da810b9743804290007907a06f0a40a50a607c6dc0987658042a61da0107b0d9876805a00a874506a1d04241ca87109076a1c4241fa87109061c6902c1a84321905949d06c1629741a04032a614100da98507b67ea2c10b96528043b65da0124032a58810eda968043b725a014c037290c1c97da4b06e63692c14490690c9753804a300060061581ac18818c0261d88109876480418801d950410627258a906c1dca410906d97292c1b97ca4b042d94ca010eb9768054c9d06c1b9eda8a042e5d4e01feda409065d7692c1011c87510905d46102c10dc876807b721024100c34000017c159760fb9dca8a07b2a1d241dbeca9a043fb6da01b65dc4b06db6a1681dc4321906a1710ec100000003c1000001f04b3400002fc100000cf042e61da010dcb9680659690ec1659843a07290c8641b98ca4b040000007f04000023c100000af061d0c8641feda80907fb604241b9eda7a043b6a5601a74d81b06569d0e81 0x1062135752841b0428eea310ec1ba8c41b04289192a831a05296a853a05f1f318bac25d4ca01531840b047ed89cc4281132973a81b04037536b3772f1461d710ec1753841b069d710ec13651e80ba752807b720c6412a3ba7c83b064a9cc68100db4db8d8cde0de4de8dc04fccc0bd88b02b8aa0dec1c4aa4bacc94bb0bb4bc01981c8c801cc018c808100952120459a5aa1ce8107600b542404417526807a5c986a5b212c1ca7e84b04d80033c3713733682e20dcba9806d7658a81401d6ea3b12c1ba8dc4b06ea3f52c1ba8fe4b072ea10241ec43219043d3f50c8641177732840b06a5b10ec1a72c41b06a5b50ec156d769ca812e569cca81da7e43b0403353363603623382f8270271ed8430907210c864122b432810b06a5b612c1b5dc84a0765ba12c10feda9807b72042410fed9580769fa12c1a72c81b065769ca8100ca0ccccd0cd4cd88bb29d04241a9c876a04ce8372a560100c90c94be8cbccc0cc4c9cb9ca808fc02ea59810ba6438040299504100edca507b729524108ab07b47982b402fe2ff2f432932a32b3203210f02a732227a1bd7ccb1d9508641632741b042e58ca0107f00b9622042e5882010ba96280436e58a010fb9628047ae5a9d0e81b9fed8a042841b89d01b4ab0a9c3bc3148420100b53240403150901186e06906e46de5aa10e811e81e91eadc5e84b043f2d7290e810fd00dcb50043ec3e402ec2ed2f72f82f92f013627827e303b0ac82e080bc172b9fea8a042e43dffa90424196c843a0761fa92c1dc8ea4b0592ba872ca1b0402e52e62f02f12f212fea87219049a87ea4b04947a90c86412c180a389343f002e12e22ec2ed2ee2e512b004321304010c854100a4215040290c5410bb343a458ea1fa12c1fea8749049143d403fa11410f2dc9fe8b065b290e810a600ae0b8aa5b90ec10f4dcfea9a044d828cb96ca73a0402b32b42bf2b52b72c3f72d60124700ac4ac8af0af4af8accad40372d481b5d872a06d729ce81b5ca42a06d721ca81732a41b07b721d24112bb9fdc8a0439838438c027e2b32b50ca9c8e802a72a827d2b22b32a92aa1f226a2ab0f126b2ac1f31f42260e9965a84b040194808116d16c1c48189d4c281120701d037258a01965ca4b065b294e810682670f9853a40b047b802a02752aa2ac26a2682661f42a7066752a40b047c07c4027d27e2732a82a92aa27f2a023f0098764048fca803987e09804eca847e47a07a402618881629871a058a61468122d00862130402a5d0c100a974507b6a5d241edca74904197b72a024113a1ff00a871504891d00986500550b30b4185d018002a10441060236eda4109043988de5d7292c1865da4b044888e82c83cc8e048499c8d8494026c26d26227727827926e26f22e1b722f2700b62302711b81b90e12750e32744d42321fd269edc4109048c01fc1c0037259010701c3946ec02a1d5410e6851a40b043cc3a06d83afb65d52410bf0fc0e10f60b97328049803aadb65ce810ea009909949bc99899c8989a09a48bc6d83b48b46dc6e2e729d6811b81e600dcb60048f03c43dc1f6e5f106c1175329710a0401cc40c10f00b50ef009531304023d23e26826a23f2601ff3c9843e61da01261445ac98c1bc99663fb5281263edca40904037291411ff1b21ab2365c2dc6b029d316d0a9074831a40b043b41d039c1dc8cad9750ec1008d88dc8b08e08e48e82806c88ecc1fb587f3b728424123e962ca1b044dc37259601ea8410907727aa2c1008c08c48987c8261d8e011ab1ac941a80b065d2a02c1) (cond (Nat.blt j 3) 0x4ffd2e950b20b30b40b50d18c8f11851986f07a07a4217c1a91b1787d068801be1804e14e24b74ec4ee4e442c2b343d1bf4600e823c965c84b044f4f905f8e4079468c288021d49c14b21e516c0dc8528045950bc3e804bd4be4e84e94ea4e02af4664eb43d23643b4754601b64f11e24701e30095210045ca56a1ca812656a1068195a843a043e469fe10c864100c87450729fe12c1edcf84b052a0b1a9590cb206c13004b300ca843045c3fb7212410734a4872c41b0404af4b04ba4bb4bc4b22a143cfca8749041aaa1f1d2c15c6c92d7fb71d2411b2185c81dfb7f2a68132c325b71ce8196dc43a05ccb106c123e0129d2a12c92cd2d12ad0cbb710c241fc4321906a1f712c100fc845051bfb67f22c1edafc4b043b658a0196da43a04047e47f4744a94aa4ab4a04a12230987608049bd181099284fe5184cf1288fa4fa83fb72e0117906a42842942e1a11a244026189811a31a41a51a609821080401d880414701a6ca87209051c2a1f212c1ca8754904bc5184f9091ef42e429271104f04e403b211411b6e7b22c11e62a0011fc0372a4814d1ac5949f8b84792d76a0a81d87ec4b06a0b106c144046447a4713ed437da96549043ad188580af0046c46d46246f42e3f64703f73e83e91f34203cfac715406006357b2a5d24155122136e5c1a49c43f6e5a015f6ffb2a812c043e42dca96219045107f49b530119919d1c91a11a50a11a91aea1f292c142d43c2fa01191194fbc032904c1eca41090767b2a2810feca98046fec410904d88c010f90fd1851885423da96219046d84c036e596011ee4333fbca8410904cf8043a43b4304654673e43e53b600a9867048bc372a1a0143f367a87c41b06a1f10ec11ec0f9965dc4b07663b12c123a010cd0d10a50f90fd1810d50d8fd46e0fd90dcebcfdd1850e0ec03bcdfce802ea1da0100a8762072ea152410dca768042906dc1f82ea58e012240dba968043aea5a010fba96804372a5a01009863206ebfb6281ca97549072a5c864133e30da0cd402594cc11b00710f332342c0723ff336cb9841906e63712c139cca106c13ff1b8b65c43b04025cc801a97c43b0594cccd965cca815ea4f106c133023c529310a0403fb3fc3f14264274283fd3fe3a53ff2653772ba0f94200ba65380592ff2fd632841b0402a610c100c9843049b08e4bd82d42d88e8190fc42e86b40372d881263a75c41b04b33c3e026e33d2700ba753806a57106c1875c41b04f8aeb721e81edc851906db214e81a9c853a049cc2ea4ca01329510a0403eb3ec3e13f73ed3ee3ae3ef3673af3f03373383393b4073b6dc95a0654b106c10ba952806a5710ec1629531a04da41d214f106c1b9dc85a06e721d68113a00f88f8cee0fb4fb8fbcf90f94e90e94f98cf8bf4fc0f9ccfcbf8bfc021040c1275cb9810906997612c1432981b043fb69a010ba94380472e22ab0b63afda9e87b042e9d0e012e1dbae87b06a57212c13b2320b6da95a04bf8e8003b63b73ac3e13b937833233336aa97c84b04acc3b6e5a013aeb97d84b049ace80df0df803a83b432e06e1a9377cba8109072e90424122300841010402ea114100a84020403ac3ad3a23b73b93ae3af36e2f717e36f3b032837026b3b132906800b9624042cc2d02d43ae58a010b50b9210804036ea50100eba940403eea5010b368484025949c10fe96a875a072a595241965a74b041801841932ea10641095210804372a4a01079 0x43b6a1a0157f0b800c984704ac7250c8641227ca94109058ca506c10ba632804e1ae0ba8438055ac032a1cc116800da873044e46890dc1c16e569c6f94a81996e8ff82ea14a013fe183b721601b9edc8a0614b106c17bf71042414c05b65b75ac5e15e25e35b95795324f14f24f34527031ef1f0539b9ed85a0520670a2016d16d56e01ecd0a3b98ed4b0428005b25b35a85bd5be5bf5b557457553c52e5764712b052f4febaedc8a07721952414b7dc84209040372114100c8760052c96a83b71da011ae0760a62108042d884201506c4fb183ed386ce5ea10a81529841a0511e11e22425734214230650660670680169d6a15f56c96cd6d16a56a95a96ad5ad3896b13cd38d3d13913d48bd4a85fdc8749041b3aff72a812ee57b52c106c4fd0660168d6b96c018c1a3b23f52c1225266b6c752a0419005a05a15765ab5ad5a35634bb4bc4bd00fecb404e14fa95ed4b053dc1acb015f55f95cd6a16a96814fd3e50f0af93ebfaea124123c4ae0feb968048fffb508641067a97d42b046097210804057856d5a257a4f32754a6a65c43b045d42e994a01178015d15d55a95fd6816855d95dd4dd5e13c14e10cc9c95e53813845ecedbf29952413b63c03fb29810fea9680474bf1f94d4a6c852a054852d41b047c947803721cc157fb61d2411a6a9ed85a04056b56c56157657752d52e4e752f4e84b75363e43e620900dc853069b21ca81fed8549061cb506c1a9ed87a04056556653b5705715285294b1194c0ef8f829b214e81dc8754907fb2152410ec876804056056153656c5625635235644bc5245654ac4ad4ae1e8c85d43b071d750ec1a6c752a047829b21d6812ffb21d241529871a06e7b216811724bca95d43b04053753852d56253953a4f90987618053814e92c88d14ed2cc01d884412bc43846913013e466467fed410904037104c1c87d41b0698b106c1a6c873a042e98820112e462629310a044bc4c8588052d52e52353853953a5304ef4a953b22b4aa17943546f134014b14b54894dd4e14e54bd3b8ac53bd2d8dd92a13c14e88a92a403fb7141fedc98905f2b02b1443e4fc52b83e85e41843f0c803f83fc484491188713342d091b12f84c50b8052952a4ff4eb4a54a6175fc8410904032104c1edafc8b04af1386a5f712c1014914953e94bd4c549939928128478002a1d181ba8c74b06ea3212c11bf1e0feda849047e81d41c078c38bfb7102414ba4f2121a97c41b044b61c7102c1431378873c41b0539cdf50ace941d4af6a771ce8112f013e93ed3c149549949d3f52f13f91d91dd29929d2b12b890b5522152fc02a104c1862a41b043b03bcfec387f2a5d2410e114ab45903d404f64f74ec4f84f94fa4721b2167fca4109042cc36e90e01edbfcab04aa45803c53a8fd82e404f24f34f44f54f64f723fb7282414fa3f4fa8410906107282c1edcfa8b0437210e01013b13b53893dd3e13e53bcaf92bd1dd1a0ead09d0a05887d47d858c9a8590594598afedca4907fb72a241fedca1904ec25b2a1281432ca1b051d07b07b48c3e90c864100fa84507b73e92c147b7019404e34e44b94ee4ef4f04e54e62b54a646c4e743f4a73fe17f42f)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x16e76e86e96be6bf67e67f6386a05f76e16395f85f96685a66606a95af67063d5f66616eb62167762501aedaf1ac5b99b9dba1af99f59f99958dd9fd5e8ff0ff57d8ee58e189d7dcee97e0eec021085410084315056f8b842a85e41c13ed3f0a2e213152a841a056ec4c4ca61068116012e2f00e4076342e1a0670bb0bcb6ca92a058339ca5fd4b07297b52c192a841a059b8ddc680cac1a45b402e4c90152b637b9d853a045a806b06b16a66bb6bc6bd6b26b36726736b462c67456f3f15eb6b562d5fc5ec5fd5ed7c014c854167a52852a0098532057d82bc2cce27d6325e01af13517b076669136a95d41b044da9cb506c11c48d2b6c872a06db29ca81b6ca93a0458f2bb61e81a9d853a0458006a66a767c6b26a86a96696aa62266a6ab5f25f342e5bcc85d41b04014c40c12b6b9c853a042e4c420152706c2b72b601a85a899ddab1ab5ab9a8da9198d991a958b17f59955816f0dfda997b4e817b8e84d439fa87549042f58dffb69524163800dca530430f54265a16a763d66466c4f64fb43797da53a0445b5522520521438019c9a9c02d8c9016adb294e816614f2660019e59e99bda91a998f18f403610c8107133c00ed845056a57f099a1d7692c1da875490403f691410fda86804067267366867d67e67f6746756356766366775be5bf5e063b639b6c875a059e58dcbd0306a5a3c85ed4b048fc4019bd9c19958c58c97ad8cd7b04c435f317062a5a614025d48812a7019b59b99e19e96e14b16fd09614a906c14f70a15bd0e3019ad9b19859d99e18b58b979d8bd4a97a16884d0bccbe44b8a983ac388066a66b66067567766c66d62c43c5f466e5f55e666f5e743f0096531055e19c09a09c99cbfb66124126662767062e621665975a43b052d499c526a659832a052860ca906c162f97da83a042c85956f57fd5e4066366463966e6706666255ae6675bf5223615e00ef00b6524052843ad94a0100b7621042dc03ae59010b72108055d92b82b25ca906c15b612a23e965d43b049c003b659010ed6528047143b69da015f400da87104486a4f506c122627056523c018d98dc4dd8916e9976a0e814b24b33fe5a8471018d18d58a97d96c16c61cf506c1875d41b0559969559d1b97b44cd8821f6a0e813fa018c18c58998ed8f18f58c98cd7cd6e98d16b17d18d55f15f438c3bb21f692c1c87d94b043896852a7690c8641d943219057dc9c55e8853b63387ca43a0721f50ec1dca984907fb50c2412ec354ecafd4b043fb21a01018958997ed8c18c98a179d7a1685391580c8d6895855888b119d7bb729952414675eb00ca960057a55dd5e003729cc11772a5d241dca9549054a5d0681238018a58a98ad2f43f2a5a010eca96806db2a56812802a1d04100a9741054a9d06810ea8418056ac03b2a1c106dc87ed4b06db294a8156d0e1caed85a042d42948017cd7f57fd2c7fb29d241569ca7fd4b0559c3fb25a015aa2b30bc0b80b10be0c9532804dd727b6168106407fb6c852a0400edc868052cc032a1881017a17a56f97cd7d17d57a97ad6a96ad7b10c95916b129cb997b55954d14d43b72a60100edca4053bc3b72a2011bf 0x17e07b67b7672dca874906db2a0a812c352a5f30bc5f47787207771667251e60777262731aa4757281e217aff2a28123601ebdec1ee9eedef1ec9ecd9b82a83ee59601b9eca8a05de76a1c864100da845040261c90112017e3315b7a82d41b05dbc9d86d5c82e7fb22810c6893f91b18a45fc06ff1a6b6ca73a043f4401e95e99ec1ec9ea1cb999001d484410a15e707e393f407a47ae7b04e400a721307fb688641113915fd3dc036908010f662100d4325045d8077e7a97aa7ab57e7645300e05ab1702b90f4321cb686c172201df1df5dc9e9dea5df9dfdcfdc95e81be1d818ed0e08e88f2db21ce8137a96a732a06e9f10ec1282d56f01d48420100653240595d4ca814ef0700710733f01448a1d690ac16e7761eda420904abc3ffb63e92c16f801dc8d85bd8d8876a427313a0fa23fca7d43b043983a0077077176677b77c77d7727737336f97747347756bc6bd7233f312f96a752a05cdb729d52417767342daf25a94ca81244858d1bc4cf402a1d90126d0eca768043ae9da011320f2ca8ed4b040369d541ca5d43b048d294b506c117301d95d99ceddc1dc5dc9ca1ca5ac43d889daf8076476573a76f7707717667677277686e072867f4624206b04634640e95bd0e73eb3760e63352233331e60f01ea73001d8dd91ce5db9dc1d95d99c95c99d9d6b5afdc9d8899f9185da0b46246300dc98505cd46a46a98adbf8032a14811e712371cad64ba4e05e45a306c7275295a472673e0f61b8132e1d52413ed2cfa100e5fdca54904073e73f73476976a76076172176272276319aa9aadac56e5ac9ca5acdab3f729d241b85c43b04c0eb852804073a73b73076576676773c73d6fc52c6e373e6e573f00cb985072e10424137800b8745043ae1da0131ba0bf01d099c8f96a2106902c11715fc6ec6fb6e26ee765ca4b050e46a4500c8741058e88b40371d14117a17c1b8ebfdc8a04073b73d7335efb5c843a06db210e8100b6322042cc3ad8ca010641a30ee5276e06a76ed01cadcb1c85cd9cddce1cb5cb9ad1cbda9d7a9ce4f9daddd96a12c14a52f996a872a0402e594810b96508043ae596013753760edb6580595c8428116c006321104018c84c11795e8dc87219042e58c6010a63fb42c431b6da43a044e4e2684cfca7d84b04399a8c1d5cba9cb606c101bf1bf5bc9c9dca1ca5bf9bfdaf9285afda99c819e1b816edc859e59a19a402a5d9c12e32ee4f12f02f12f34ab13413116c16f170061008741706a61042413390084105057fcce48e57b98ca606c16b3154e5b8002d94d015390b563d3d5ec5b58f95c54c9c42c16e067d67662f679a9d875a05c8dabc06f36f46e96fe6ff7206f56b567c66f5b27216703af6fa6356a5d843219048ed9d19f80361d141a97d84b0403e1d1412be6746aaedf876a04cf9bfbb6be12c15b300dc81305aa597690e81b32c81b04ff42c402d4c98167c4e401ba1ba5af9bcdbd1bd5aa9aad9cd991ab169c0194c841006532304014c84c18753219058ac28d8b04ec92aada84109047d07ae106842c15a90700ff679fda4109059baa1d48641feda109059e1ab96c4325d4a01c97da1b0406bc6bd6b2) (cond (Nat.blt j 7) 0x4832f37b6e400ec98504b8418330ec952805faa57290e813a13a23a37fd95dc43a043b654a01001863061901839061b818700619818267ec0619c1827722060a85060da1d7292c16bd060b4182b061a44f109d8c04fffb6e62415aa33613d37c2b837e1e7b6dc43a040061a8186c6fe3af3721325773701e55bd2b676200183e060fc1834061a4186a061ac18600618418205e33e27a963006085f9c18627ba6fd779061b018637bb4fa77a77b00edcb20403b72d010edcb38043b72d6010edcb68052981e0025d88413be53f4ae5600b96218055812b9588b80ef83b6d8a014ae3be4b027e074270171d8c864153a2aa7e27b67737b7741810b05dcddd508dee1ee5ee9eed3dae571d2c15ae7b27b37b6060f5dcddd81867779061940060c81833060a0183d060f8183f060d018357bb7ae6f1061813b94e139d4f847be1295ad5634217b67ea16137b52116c1621354a27b76f80618831fada74109044d5f901b98b00060c01831060ec183d7b96ef060fc591dc1fb5f8d58d8ad4fc0060bc183006094183a060ec183c060c9fc818337ba7ab7f376a52d52e52f7e10637bc07e0a361fede9c6c48b90105a5fe9f9daa86c1f98ec25b694e81965da4b05a956fc0060b0182d060881837060e01839060b8182f7ef060c1fc1bac183177877977a096952a1fd52b5fcddeddd9fc9adda880060ac182c060d81837060e0182e7b46ea7e37be62653ab5c962a043f15f725b50ec107500edc920403b725013a80cbd0257c1f91fe5b96a857d001826060c418332e06247ab7ec0b4539361001825060c01831060c8a96ed43a047d8e983fa596012e333e00fec9407b23e92c100182b060b0182d060b8035d0c011f8432da1b040350c8c100eda45044f8035cc9c172da40a040290404101fe1fe5fb818230609018257fa7fb7bb7a17fc7bc6b77fd76476500da843041b41b0036a1d411a21ea6717e1764187bd2e803f61141eb9fd8b043fad8a01b65ed4b05eed5adea9e957b548559d4947f87b01ac07f17f27fc7fe7f477a6b076ba87d43b05cfd9c5ee769cc82415687a77a25ea4feb5ca82a05584199d94aec07ed7ee7e37f87f97fa7ef7f07387b07767697b14a97393bc7713bd4a43be46d4af6ff2ee1b53ec4746f2532840b05d94ae52d0585ff83b6a4a011ddf9e8d5911a1ed057600ca7328069d750ec1a73d41b05ce51c91c407e77e87bd7aa7ab07a0770a75328051e51d1be58f007f07f26a44665e04afb5ca72a041d007e37e47ee7ef7f07e65b57a66fe6ff47c4be2366e97e04e84a94e901f89f8dee1fb5fb9fbdf956d1f9948d49039c2a44a44a9b9dd0a106c196a842a053965a9d0a814e5207e50f6a5b10ac1a96c82b0528c2e0031084c100c821705ee088f2361068100dc8470407b87b97e37e57ba7bb7bc6777bd076088bdaeddf5f85df807b77b87ad7e27e37e47b97ba77a7bb73377b7bc07f72372413db6c842a04037210c12287b268261d460172762f77f7220794023a37383a443146b2b517c0af3b342e6db99cb4a841904a44ac07b37b47a97be7bf (cond (Nat.blt j 8) 0x10ba0018fc063f418f2063f818ff0648018785b8063cd3947569fa8654907b6fea2c10db852804ab95a909509909c0063e018f9063b81924063e818fb063f018a3061d16d11d803f291414762418ee0dca85807b7f2a281562061e908fb6ff12c1d87fc4b05976e928185db43a043f614a015612a50018ef063c018e5063e818fc063c818b2063cc182a060ac182c4b5ca8654904cac36ea1a0146d3fb53ab95dc4b053a8186f365582a40063ac18ec0638418f6063e018ee061d018ef0619dea87907952c07987a15902ac18e23e01e700ca8470425884201360b6dc72a0418f026e00c721306db71ce811e8fedc21906e6370ac146b0930a5062c118119000639018ee063c003b71141678060ed1d10cd0eedb6a0a811b97620f20018e00638418b6063ac18ed0638c18a20628c186a06390183c06291dfd884183d1e64a86b64b44b74b24a94ba00ca947052972a10864106398f56638183115c845a196610a817ecfca98490721cc86413e94be5284bd4b9062e00062e818bb062c018e50639818e7062f41863062f81865060d96e0186dca7521904d945060c4ee8183d42c3e7526b9da75a04183b0d2d8cc53c53c90d10d90e10de57690e810740018b7062b018e10638c1832062cd9b13c12813bcdf40062d418b6062ac18e0063881877060c418322f2061c04062c99acedd2dd43b84d3b8df14a5cc68147e3b83b973565a873a050b1cf0ee59d139c0062c818be57142f4a10018b1062c818a7062f018be061d0187543c53e4a0062b95c00062c018b10629818bb061cc182c061d0187b72b43b47f060d15bcec5998186b4bf1cca5d46811d38c0062b818af0629018b9062ec18b1061c01871060e0182a061c9db5fa4182b7ea7eb4b77780ea843804bc036a10e015bd6a24a04a3062cffb6ea2412eb6ed4f86ee116061d9fcdc98d3a6061985187d59852fd4cb106c1a9dc53a040062a018a9061f818b3062d418ab061ac18247e37e47e553020186308c853843062954d447fb0018a7062a0187d062c818b4062a8186a0608df89f8df90dfce84aa58f5382a57712c100187b062c018211ef2fe4b94bea9dc43a06a771d681639752c41b0400628418a2061dc18ac062b418ae06191ff4186500eda8704deccd3f21d5241c87fc4b04ddee761d6813f92f6060812dd2d80061f0187d061c818a7062a4187f06095b99fe1cecfb1e9ffb72064100dca8404032604c13e63e800ca803052ed2f59ac676e085c85d4db45d85dc5e44001877061e0186d0628818a4061e8183a7f37b27b37b45f2111b818604e0532941b05ef80061d41876061ac18a00628818787fe061e5fc5cd05bd9ad0e85c9699536a3be1712ec3e11fb580061d01875061a8187f0628018a1060d9fc018a27f15ef7b646b4e0001873061d01869061f818a0061d41876060d418367ef7325b47ae061e1fc14bdebdec0800cba6705980372996015ec7754680074215052e52f12a5965d0a812716b200186e061bc1864061e4187a061ec1870061c59801831061c8183272d7a9061cdea9eace90df8e94e9ae57292c1061d9cd0e9dfe5fe9ffd5c95ccb00cb967058e818736ae6af10ef0dfcdf47b4b95b9c37254a01060da57210e817ed001869061a8183f061d01875061d8182c6b37f4060b4183c37d 0x15f00658c182f527410a040067bc19f00619019b7061dcc9d04281061b842801d4c4c137cfa87319046cd3f80067a819eb0678019ec067b419ac066b419ee066b819ef0a20a3061959c82dd4ca017a1061b2dd7292c1061cc19b20669419b44c00679c19e8066f419f2067cc19e9067a819a97b9066a81970067ac1972066ac19ec07f064cc28019340659cce4196606700cb8710419b94a600c87620439418c197c4f80ec065f86a46b50e98c9306632677da8753190419802a61401a85321906a54c864106606515b981866b6ca83a06db1d4e815f137bc75da4b051f49460066a91900066f419be066cc19e8067a419ea066fc19e00668019e1063e019e2063e418fa0638a1d2906c11851c19a84620eb9538050f6e57212c1fec8419040066e019b9066b819e4065ec197c064906b04317a930019b7066e019ad0678c197a064cc197b0648d6a81972feda41907217692c10669179d8e5d4a81060e40066cc19b4066f819bf066d419b6066dc19b8060b8d8c197e0640b6530804af43ad94e01062d8021d0541537420a04dc56b0197b0649e5b69d6810ed9638045060c8add8e610a81b98da1b0610a842c12ec0019a9066a8197f066ac19ac066b419ae2cad5952606c10087103057a00065f019b1a96541906a58c86411818290019a3066901979066b819af065981967324fa8741905ff4196d0019a1066881977066b019ad0668c19a40659019a50659419a6063b418ee7477fca875419041dcc325410a07214c864109832080402614d0100197b065f019a60669c197d065f81924065fc19a02630659b1d4c86412b2e1d0641874ca1b07f21d064100c7655049941d8fac1dd2b978c196d001975065d8196b066801977065e01938065e41939065e88f48d90cc3dc4d01d49801d9788196c4ab0edc83804ef0032a0c813f932f263fdca419040065c41972065f0197d7bb064f29d4c8641dc87419061d3106c122dfedc4190419293a796ca75a07729d064100196a065ac1960065d41976065dc196c065b4192c73c064b4196e7b406398192e060a5aadab0196f00b9760048c589418b50dcb7680418b5004210004010c41c112943c43d7bd0f90eb064e40321d0c14af061ac032dd1c100c7541040325d1c14b7630667cb4321907fb71524137f6665a50b33670a10766f0064fd3d16f802a595417a17a260193cedc4219041f5bd118003729101b98c42b0418b54364faa43c40b0538a54a906c12818be643064c5f5a7edb8549047f990629c7e819247b4001938064e4192e0658c1964064ec18fb063f0032a1dc106a4e94aa4e252237406b00a8727052b0261d42017b07b6062b518c029cc9410f1a75c40b0418fe95da73a055fc18b507b001931064c81927064f0193d064cc18f4062b418f55ed061f40372a00143100eda94043b02063e9ea1ea96d92e94813f80064b8192f064901939064e81930064c418f1064c818aa063c819335ea061e8187b061f018a8116acd13f4a100dba8204dcdeb90ecdd92995e95aa5771ce81062bc0064ac192c064d81938061d9fa80321d5415b7566373061ee5aa14a81061001928064a418fe064d0192a064ac18eb064b018a4063b1898192d1f0181dd2943b6e9a01a8dba4a0568c02ea10411e6fedb8490440019230649018f9064b8192f064941926063981927061fc18e7064a07ad6fc18a7cba8749044063b5df478c2912b436e1da01edbfc8b0418f756d0018ff0648018f5064a8192b064b019210648818e20648c18e3060e819241e7061ac183b061b0183c061b43594ca0165dca4a041925191e478824e3411c1147342b56a493ec18a03760b9)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1068d00069b818ee069841a4196e001a7706a881aa306a90193e0688f6a1d0641068a01a7d0a6063b0014c8441001a7406a816ad69c193b0f3001a73069d01a69069fc1a75069d81a36069dc1a37069e0ced400754170419770fa172443ca87419043c01a681786be001a70069c41a66069ec1a7c069f41a72069cc1a32068cc19ec066ac1a7e76e069d419ed72c066b019ad63f067d1bc1fad99199599c79b2a5d06416bc00974320419b06b3675063901a37063dc406985f0b5065d819f1065dc18311f4a93c81b06a53206c16a0180069ac1a6c069841a76069dc1a78069b81a2e0679c19a60669c19a80f50fd0fe5664bb0ff0689868019ee060b8467f1e8a93dc1b050cb042c11c0069d0ca504281329740a06a53706c1874c10b07fb704241001a620698c1a38069901a65068901a250699819be068981a670fa066fc3edba81e98f018e5b75c41b051ec18f60f522130a001a60069841a36069ac1a6d069881a630688819ab0688c19e90699019bc0689018ff73e069943e019bd0f909741080431d04201627410a0595d042817640ba6508047062d9b8c01d4c901072658d018bd2e3b75c84b051cd8c018ee5a91f9068c01a2c0edb768072a14c64112eb75dc4b044b91fc3a80068d41a2b069801a62445a002a1d80162600ca7470470689825a34a6064f01a304be062a419fc100068c81a33068a019f4066b819af00ca841059f5eb18a00068c01a325a027c1f83e0d87531905af419b4fed8419040068b41a2e0688c1a38068e41a3a068c019ef066a419aa5776fb197f050628c18b6c87531904184181aa418ad620621623394c468b2a5cc64147b6787e60bfb97dc4b040068a41a2a067fc1a34068d819eb0669419a6064e5e8819385fd6206e8068992d18ac1932061882f54b80068a01a29067f81a33068d01a35068a81a2b068b019a46e412757b13c536675081a2f064dd8997cc1a25001a28061f418b071bca873190418a7001a25068981a30068c819af066e8372a12013019b6001a230689019f9068941a260679419e60689c19e7068a1aac1d4c4201062959062dc19f9001a210688819f7068b01a2d068b81a230679019e52447784bfc87dc4b047a01973067f52060fd8801876062a5553721cc641062800067f819ff067d01a29068a81a2b068801a21067841a22061a019e20688c196a065acaf43068994d1f981970435067ec1971865c43b04f0679831070019fc067f419f2068a019fe067fc19bf0688019e0068841968065a41a257af067901a23062c819e50e6532804d14261482010019f9067e819ef067ec19fc067f419fe2e1067c17897c19983fc19f8120061bc18a20f938dcb873190418790019f7067e019f9067e819fb067f0352f52d0688019fe061b418a030b873ca1b0418770019f5067d819eb068801a22067dc19f8067e419fa2bd1bd43d066c597b71281066ec196347a066b819f13a9067cc28c187d2e420afc1875b87c43b040067c819f3067a019fe067d019f5067d819f72ba063dc1e81ec1f029175ef0f22bd0f3067e58fc19bb067a54a86e90e819b94780a12e20019f1067c819fd067cc19f4067d419f6067905e02063d81c17b949019f81b90619c19ba20e3a10019f0067c419fb067f419f2067cdf881979067d0183a067d419a30df9419f75fa067e558118c19f81b8067b41962 0x5dd0b65ba74a04006ca81b2b06c801b3506cd81b3706cb41ab306a981b3842406481bbc182506ac018267fd06cfbb69d0641eca741904706c85ff019347f706872d769ce81ca7321904006c941b2606bec1b3006cc41b3206c9c1b2806ab81b2906a8418660619c1b337e11bc00431030419cff41aa23fe063e9ba4ffc1aa70e92e4068a508002108441141afa0b36f206a9dbcde8dbd4306bd9ff94f5ffcaa41b37a74c81b04006c841b2206cb01b2d06cb81b2406b901b25068f01a3d66b1b31ab1b47ef5695fc6691b506ccea5b712c1001aff06c801b2a06cac1b2c06c881ae206aa01b2306aa81a3a068ef72a592413419e506aa82a45f458c1ab006ba81ab51690ed9658044751a8732190424ee1a5564634001afb06bf41aee582a0b88006be81afb06c941b2606c9c1afd063b01abd068d41a36141820718c9d02c1964da1b061d2842c1439001af606c881b2396d843a059dc3a10ca842c1069e50da1d3686c1001af206bcc1afd06bf81aff06bd01af506ad41a2d068b98a419bb06490d841dcae4691b88842163b4227e2069dffb608641101e509419b7481aae3f3060902d8c42014258ea06c145fd4006bb81aef06be41afa06bec1a7706bf12d81b2006c886901b2106bf9ef4e657320a041860a73d82b04006bac1aec06bd81af706be01aee068d81aae068981a277fc6337f100ca9520401d8c8410edc95804557cd87321904192db5c873a041af81b6a5906411c006b901ae506bbc1af106b9c1aa7067fc1a20069ab2761da8106bd6d7258e8106a0b5320806592a06c1326410a04006af81abf06ad01aea06b801ae106a801a2906a841ae2068e81aa206b8c1a3b068a81a2b061b81b08064e5d982f41d4c8201067d019a70085313045063b818772a0c6415bc06780ca104281069d41fa5aa0ca817e1001ab806ae41aae069ec1a7c065fc2d9190006adc1ab806ab41ae206b901ab906ae81a795a2062a41a60068cded45bc1a341706801d904410780a74108042dd04201077637410a041e0359042014b20b96308041dcc06a903b45065e2df2a12810698830649819390e30e50e4da87319041930001aae06abc1ab906aec1ab006ac41a3806ac818f806acd1981827066f41ab567606385ae01ab75fe52106ad81a6b27606aac1a20063f1ab81a210c3811c018ed191a53ad1a83e4006ab41aae06a8c1ab806ae81aaf06ac01a6f068a41a2a5e4062fc9d5489637c4650609819bc06aa9ab43ad9420146e10eed7d4ef7b5be12c1069983b59420148ef819703e0001aa906aa81a7f06ad01ab606aac1aac069ac1aad068941aae068981ab0066e5a993dd6a9ce1042816a7068841a63066f55c5aadb8418e7529730a04006a981aa7069f01ab106ac81ab306aa01aa9069a41aaa069a81aab00c9870057bddcc25bc065b8bd05bc9b558c299c8819f806a892a82dc18f3067f04067f8192e47c0b906498006a901aa5069e81aaf06ac01ab106a981aa70699c1aa8069a01aa9065ac65627fb0a5067dc9b01aa10b6063c83063e8cb8014c85810a3001aa306ab419b16a200c87350418e0dc83219050ec0069fc1aa006aa81aa106a881a2906a8c1aa40a22c18f57f806a9999c1aa84b55b5001a7e069fc1aa906aa81aab06a801aa106a881aa30668d9ec25e813076c0659c2b41965001a7d069f81a7306aa01aa906aa81a7f068fc19f906aac19fa069c0a2651c18afdca841905fdc5066fa5d2a06c1da9741907fb6a0641) (cond (Nat.blt j 12) 0x106e9c1b6106a90192606d881bae2e80f65328051b8ba197fb5281068981b3c181bbd7ee069ec1bbe06ae55cc1a772a60619aa5f10ac166b765639662b6d752a05a935d790ec10fdc7680419f920006ef81bbf06ed01be906fac1be106e801ba106da01b3a06be418bc06cec1afa062f41afb062fbb6e9524106af1f99d6a10e810fb6e5524106cf9c8dfd16f58d0182706a98006ec01be506f9c1bbc06ef41b3677100fdcb404706a901baddc8fe4b058c548419f27f10ba520806a721d681752840b061d790ec106191ff0006ecc1bb406ea41bbe06f801bb506ed81b7606bb81bb806bbc1af01fa1a20db9528056d0006ec41bb206e9c1bbc06ef41bbe06ecc1bb406dcc1bb506cb41a70063c818f306efc1bb606cb91e4186d06ad88888e401d084417ad2b01c9ac1b3d06cc41a7f06cc81aef73377f00d8762041b36061c52b98983fb5da01534ed7410906db5d0e8106e981c9dc41aee0649c1b757a07f4edba809042841aeb001baa06eac1ba006ed41bb606edc1bac06eb41b6d06eb819f406c9818ec06b94186606b9829d52666f423cec87419048cbb71d0641061d919d124306ebc1b26065f9db41b2b06dfc4e1ddc1828062e5bc018ae062903ab2a590641001ba606e9c1b7c06ec81ba806ea41b6806da41b2206da81b230618819fc06dbcaa40194c8812a9062ac2135774060941a6f062d8182d77977b17a06a95df81b7f4c19e5001ba406e941bb006e9c1ba8069ac1b7b1e97f173bdbeca8a076ffb2281feca41904006e801ba106dd81bac06eb41ba206e8c1b62065c81b6306e901b6406e948e08e41a6900dca1304196b00dca77041a6500da71404029c40c10a60a91e163b7290641062846d0e571063906cc19fc065a5cca842c106e84029d4d4106d881aef06dcdc981a2e068a99134001b7806de41ba306e901b7b06c841b7c068842e01b7f47273d3eb0ac72506294af819a41ad761ce81001b7606ddc1b6c06e841ba206e8c1b7806de41b3806ce41b2006bc81ab106e90187406dec1af3060c81ab2061d41ab3061d81b696360698403b721411bcba5c84b07b61d064106bd82e94ca01700372e981241b23069a41afd069a81a6b068e01a6c0689037190e01061068d83d8031950417b2b9ca43a04ca41af50c9743804187f2f727a1ec100dc950041aad064e4186006585cc018b4060f42b11061c42b419770abb5d963a04006da41b6a06cfc1b7406dd41b7606dac1b6c06cac1b6d06b941b7706db81ae652e7210e81181b6f064f9cb420a843a062e418b7065d019ee1dcdc1a2f601a230ee301aef38006d9c1b6806cf41b7206dcc1b7406da41b6a06ca819b106b8c1aa20608c1aa3081935064dc6736068b9f9c19fa061e02a0186d0a9001b6606d9c1b7106dcc1b69064e01b2906a841aa2061f8186c0a8632710b06593206c11be060e0006d8c1b6406ce41b6f06d941b6606c941b6706da01b2c067b01a3976e067f01b3d181a2aea874190419e8067dca067cf2e5d06410fb0fcb94ca1b041abf7284241001b3e06cfc1b3406da41b6a06dac1b6006d841b2006ba01aba06db01b6306aec19f1067e4f0e4fe87419041ae4cb9e87b076e7a1ec10fecb680436e50e01067a83cc19e3b94c81b04d001b3706ce01b2d06d881b6306d901af906b841ab306d941ab42be0e76a67267277292402610c8167ea5c843a05de836ea5601060c0182f0e6a9c843a041929069d5d9c1afc066f03b6db7296810e706cb01826edba8190419bb00a981304006cbc1b3006c941b3a06cec1b3c06bc41aab06ab10f81a27068a06062a8af1c8dc981af8066e32a7a1ec162206799ff43fb29a0106c9ffb204241 (cond (Nat.blt j 13) 0x1062c01aaa669062800071981c67070f01c71071c81c73071a01c69070a01c2906ac01be2070a81b25071d01964071ac1922070070e5de8c89a9130719419e1065c8ca1fe8da53c0193936a06aa41c6e143f6e9a01062f8706be81a6b06ba018ed08d901bb737906ee0de08001c64071bc1c7106fa018e1da8ec4b0418f0064980071881c63070e01c6d071b81c6f071901c2506ef81c26063f81bae00edba1042360060c81920062f81c3e067dccdc0071801c61070d81c620718c1c220708c1c2407194182f7f3062b5fdc036e588106bd01a6506b8818e706ec41bb2081825200070f81c3f071a41c6b071801c61071881be90718d498da5ff9ff403b291415f206ec419207a00dca758054859b0d902ef6ff2a281c85e43b0729ff92c1069cc0071901c3a070ec1c3d070c04070d99f8eb95c43b04298bf8c067a403729181001c35070d81c2b071801c62070e01bf806dc01b7106dc81c32063e0a1cc0a4408001c34070d41c2a070fc1c60071841bf606fdc1bbe06efc19f906ec01bf806ec5ff01828060a4182a060adff4182e376062f01c3c441823677070b1fe82070ec1b63067e9ffc1bad063dd7e41821068e80070a41c3e071801af206ff12f41a76081c2d070b98070c019e967c070c59e40070c81c33070a01c3d070fc1c3506fd41c3606eb81b6d06db81b6fedb654904036e5801068d8a1418691018f37bcdbaec4b0467bc281fa56e90e81001c2b0619d9cc3001c2c070b41c2f070c01bb76f36a57f6060a9fe5fb9f8df900070ac1c2c070841c36070dc1c38070b81bee06d981b6706da0606ebb657b12c1d9ea85a041bc196f7e000feba505f81ab9bb9fa9bc19c400709c1c2806ff41c32070cc1c34070a81bea06d881b6306d901c24066f4dc81c250d95328041ba966c06c66f7bdd9ec85a05ef5bac0070901c2506fe81c2f070c01c310709c1be706eb81ba006b8c1b3f06d801b617fdbafdc8a04b06fb12b41a661c182c101bfd06c8dba721fb12c106c9018e567b060ec183ceca9549041ba47b90677b8001c2106fd81c2b070b41bfb141bfd066d99a418ad1c1b7318dfc1a3ab6dc75a0771ff92c1001c28070a81afc062f018be06fdc19b3068dedb721681d85e43b05992db614a81001bf906fe81bef070901c2606fec1bfc06eec1ba306ff419be06dd41bfe06dd81c2006ca018227f6066fdfe01af8062e01b7206fcc1bf60678dfed6e1ff0006fe01bf906fb81c23070941bfa06fec1bba06e881bfc06dd01bfd06dd41aa106ffc1b2706085fd5fdc18b7201bf57fa001bf706fe01bed070881c23070901bf906fe81bb906e841bfb06dcc021d918106fec1b73edc864904196c0a137c66900ca86307b61952416371e000d876005f85f9019437e67e9341a7b06fe41b217fb7ef7f1062c425cc820106fb9fcc006fc01be606fec1bfd06fc81b6c06abc18ac06fbc18eb065ac18a7061b5e901a7947a0fdca9804186f73e062c418b4063881a3263723f12c1661475061c41a2876a066911d928036e9da0100ca755041aeba52c41b041be50c006fa81beb6b56b676d001bf406fd81aa832166047db6da52a0769790ec1001be606f9c1bbc06fc41bf306fa01be906ea01ba906dc01bea066ac1b6206ea81aa50649c1beb06d8dee9ef5f80186e081bed06bd5fbc1af7066b018ab06b9418a506cfc1be006f8caa419b07e815fa59bd695da58f4006f941be606eec1bf006fc81be7 0x1073c41c69072c41bac073c81c6a066a41c39070e933e400c985004dbf254c8641070cc9181876062e818bc501beb065c8014c80c10739018e0063872a5482410739018e20638c025d4981069f93771b6d872a041838001ce60739c1cbc073c41cf3073a41ca9073a81c620708419e40679419e6072f41933061f459059418a5feca549041b3d0dca5380400738c1ce4072e41cef073941ca6070fc1ca7065fc1c2f062dc1a0196a062d00073881ce3072e01ced073b81ce4073941ca5073981c3e072981ce7065f81c2e070bc015040812a33630985108041b650d63208040214c44100d6534072e60c6413e03602ab27b21d52413b233e081866062a818ac101962062bc0072e81cbb073941cbd072f81cb10dca838041926061c19d44dc4e04e40072e01cb9072b81ce3073901cba071e81c7b070d01c7c070d419740709018a906ee0193f97a853a041cb1062b439c18b03fded8754906db61ce81001cb4072d41caa072fc1ce0072d81c77070c01c78070801ca7edc8549050e81b7e00ca85305bd8806cac18a1064e418e40629818bd06ec41cac001cb1072c81ca7072f01cbd072f81cb3072d01c73068d81bfc071d01c3a072d41c2d071d419f3066bc1cb6070b81bfd06ff81bff786b89cc7f435d04201274275066e0261942015a92751c1ca200c8764050d40372a1810ba6f127a061f0187f00ca745049ec197a06dddbfcb0a84108041ca8061fc18a206ea818ad062942d01ca5064ccafc18b606cb018ae2240998c18ab063941aea063908940071cc1b2063a064e00072a41caa071fc1cb4072d41cb6071ac1c6c070941c6d07099fcc197734187806dc01c2d061e4a20187f0628018a20628c2c82dc19312bd0b806ca83f003b5d14107086ea350ec1125ea10e8106ed81abf071bc1afc4bb61cc64127a06e941ae5071fc0072941c7a072bc1cb1072981c2006580192406e8c19653f41eb071f81abe06fdd96a0ca8106b80ad41ae206b8c0071e01ca406ff8193e0728419fd060d81b2b06be01922065d479c7a7b6a0c6411e9001ca0072841c76072881c6306ff01c64064f0036ea481061cc2cc1972067eb2e9d52416d2e40071f41c7e071cc1ca8072a41caa071fc1ca0070fc1c60072841bf9071841ca2565064e4df01838072943071f0406c98183006bcc036ea1012b006cc4df01afd06bfca9419242b1001c7b071f01c71072981ca8070f41c3e070941c2606fdc1c3f06fe01863061c81864061d4192327506ea81ca2061981c78064f81867061a01aa1001c7a071ec1c70071f01c7d070f01c3d070941c3e071fc1c7906c8c182d06bc0ab818317036e5820106cb81afa069fe5a90428106beff6e90641063fe1ee90e812702ab376060dbb21cc6410f40f5001c74071d41c6a071fc1ca0072841c76071dc1bfd071e01bf006ccc19b607288cbc2aceb1bac018840815f90b9610804c56b56c069a018374e5069f402d9498156e065f418ea071a018ec065f847bb064fc19a20f2a1c8641071a139dfddff81936064cdff018217fd067881a7c001c6f060f959c192e7e0068940071b81c64071e41c7b071c01bea064a81c61a8c876a05ac53cc196823a060f1ff0183f065802063b41b6c064b0192e061b01a790688c1aa74f4064d01938064d80071dc1c7996a841a04197c062ac1b63064fc1961064941962071901934069dc0071d41c770719d0cb106c17b66bc41c840a04193c062e800719c1c68070f41c72071cc1c74071a41c6a070a41c2a071ac1be3070ac1b2606e881c6c06f901bb306e8c1bb406e9019f7081bf9064d419e23f4060f93c418b3))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x5bc5ee81bfa065e81b7906dedf741aad4f7001d60075841d36075ac1d6c075b41d620758c1d23075901baa072f01bff071ec1d65071f01c7d4f4075a41ce310196b06dac1bf9074e98e41be60759c1a7e06a981b2f5ea069fc1ba34fb7b9065e53db727ea2c106aaea1ff92c1701b78001d68075a98c01b6a069dc1a7c001d3c074f41d320759c1d68075a41d3f073941d6006e981cb806fecfe018a606acc1a2a5fb070941c2387ca84a0402a1d0c106b9cc0d8cd8d01b305ad06ca03a8e6370699c1a7a1e006ce81aa306c981a79069d403aa1141069c81bbf06aac1b65001d38074e41d2e0758c1d64075941d3a074ec1cfa073ec1d3c073f01bf7071cc1d3d3f0072901c743f1072941c7506ba043714ec075841ab7865ca4b04dbc1cba074f81aee06db8037218015e066106dec1b79137074c01bbc069d01b25069d5ebd3c53b00074d41d36074ac1d60075841d62074dc1d38073dc1cf8074e41cf906fd01a76074e81ca1072886ec1afddca421904183c074c41aea06e885074b8193fb6dc83a060cb106c16ed06dd5bc4193207285b9cce44e41ab4066e81bb50fb9768041a3e06aa44dc1b6906dac0074c01d31074981cf3074d01cf4341bb60c1bac001d32063d0e001d2e074bc1d31074c95ec1ca15aa1189c18f35a10be00b6536076e7b62c1069b00074ac1d2c074841d36074dc1d38074b41d2e073b81d2f073bc1bea071981d30071dc1c67071e01c6806aeca965a42b041bb906ec018b717006db403aa1d41ec8654905fb81cab7a1ea75219043f721a014bc3bb06cf9ce01b60c95e43b040074901d25073e81d2f074c01d310749c1ce7074a01ca006f8c1c3f071801c6106be81cbe06cec306ecc1baa16a074ac1a62069a81af30729d6b81a637b406d9ddf4193d4baa95e43b052f81b3d06cec0074881d23073e01d2d074bc1d24074941ce4073941ce606f841c3d0749c1c3e070fc1bb706e9419aa1c1c75092d81cea1714b472406d940074841d22074b01d2e0748c1d24074941be0069881d265e91a706ba01ae9073f8f901ab706cf2e5f10ac106b81ea4187106be81b636bf071d01abe16f46d7e706df81cb1b87c41b041ba065b873a041a7406e9ee729ce8106af81bae001cfc073f41cf20749c1d29072fc1ce04bb071b81d24001cfb073f01cf1074981d27073f41cfe072f41cbe073fc1cbf074801ce66356a006dd8192606ed01cf5081a720614ba06f9018a81a106f881bb006dcc1b7806df8746d06eb00073e81cfb073c01d25074981d27073f01cfd072f01cbd073f81cbe070d41cff071981c360719c1c37073b5ee81a02063a41b7606ac81ba033833906ebcce99e01b7d1c1bab4ae46c1a006ddc0073e41cfa073bc1d24074981cfb073f01cbb072f01ca3073f41c75072f41c34073f81c765e1070d41c3600cba81041bf71e806ecc192106f894caa06c1fe875490490738ee7294e811bb0db9538041ba533b63e06fd80073cc1cf4073a41cfe073fc1d20073d41cf6072d81c7c073dc1c6f072dc1bb2068d41cf85bb070fc18c1c73665072f98b41c7206db96d0fcd23ae12a76a0d62108059e1ac4035949013f5141ce47b17d1e0181cd418e00818e5063a03001ce6073ec1a6b065dc18b606da40073bc1cf0073941cfa073f01cf1073c81cb1072c81c79071ac1cb3070a81c6c070ac1c2c063a4025d4c81070d8193706fc01b67064801921063e41922073a18e01bed063dc0073b41cee0738c1cf8073e41cfa073bc1cf0072bc1cb0 0x41de5076e81def06ed81da7076a1f0075413041ae8465071a00076e01d3e7fc060c81a60066dc0077841de2076dc1dec077b41da407694187f473070f01dac001de0077841db6077ac1ded077881da206ec81da3074f01da406c841d3d6c1db33fc2ca5a8060d5fe81ce9066e81abb062d29971d2c10629329950641066c58ab71d086416fa43f0097534047b0566296c873a041c60075dc1ae0639742a07725d0641001db80778c19b72f23ab074f40076dc1db8076b41de2077901dba075e81c21074cc1cf2073cc1cf40649d4f4192653f06cc81cfe066b81cff068800076d81db7076b01de10778c1db8076e41d79074c81cf1076ec1cf2073cd1064ec63db84e12365ba94a041a223fc06492a50c86410e106cbc9f14fc1cfb066a252ea468100a981104a880076c41db20769c1dbc076f41db306e8c1d74075d41cfd30372d8e010c021504c1072d10c41ab4070d00076b81daf076901db9076e81dbb076c01db1075c41d2a06bbc1ce9076f01a6a073a81ceb068b81c7906ca41ca437d066954e0ff4d8419f7067cc1cf6ca9421904d894e508281539742a041a7f742810b040076a41daa075fc1db4076d41db6076ac1dac075b01d25073901db7073941ce61002e58c816b30f5063dc1c7e37706c8c19b3074bc197f0768819f1edb9719041cef2c0076981da7075f01db1076c81db3076a01da9075a01d69074bc1d22075a81c6506b9c1ae8073841db4076ad0f81d23073c81ce243f0738d185d950424143c1bc064a9a8da90019084c17fb6a572a00b64240402d95041201d220748470b0074bc1ca8074932dd042410074103041cbf065bc1c67075cc1d27a85b74b072e5c4241075c82bd4ca5c6c1065d01ce5067980075f01d7d075c81da7076a01da9075f81d7f074fc1cf8072dc1a7a069ec1a7c22c069f82881d29071a81c6306ca80075ec1d7c075c41da60769c1da8075f41d7e074f41d3e074941d7f073dc1d3f070e81abc072d81da0433073e01ce7072dd0d01ce8072e01ce91eb12852c069f003b728c1edca97905e3b4075b039c8944c01be7341c60071841b27070b019a20718c9a81c3f0688419bc066f81b6c101c73071c41aaa1be06dbc1d330768188da901bbc0c18e1073f1eb019b706cdfb7255241071a01baf0a3070cc0075b41d79073cc19b077d7f0070c01c34070c80075d81d77075b01da10768c1d78075e41d39073c81c35072c41d7b068c81cb2072cc032e90c152906e881cf8066801ba0070b81d6f65ba43a041c2f5fe06edc7081c6c070c418bc7ed066b40075d76d7a12c1070b836d4ca0152b941a041aa30dcb528040075b81d6f075c01d71074c01d730708c6f41d36770001d6d075b81d63075e01d79075e81d6f075c01d2f074c01d71070b01ca8075c81ca9072a81cf906ef0032a1c41073f82520075d4d1bb064c41c21075cc1d345f676e06ebc0075d81d78075b81aac075cc7c41b3206ccc1873842a41b050b41b2008192f200075a41d6a074fc1d74075d81d6b075b01d2b074b01d2d070a01d6e0c1d63141bfe06fb01ba406a06ca419f17f2072ec1b670669c1b631b806eb1ca018304b6073e81be706cb9c873a041bf106fe41b29001d72075d01d69070981972b6da83a05c89c841ba97256fa6f6001d65075981d3b075c01d71075c81d68074a01d69074a41ca0072841ca206fd01beb1ab06f841aab073a003fb29410c00758c1d64074e41d6e075c01d66073b01cbf070898f18f41b395b60f35d9801aa3001d38075b41d6f075901cbe070841d694a696c875a059b01ba4773) (cond (Nat.blt j 17) 0x4edcee01deb001e2f078c01e25078e81e3c078c81df2076ac1d6a075ac1d6c0aa0760a5072d01d774b1da95419048077a4ed80078b41e2e078e01e39078e81db706db82a018343b2077881cf470ee01de3467001e2c078b41e22078dc1e38078e41e2e078bc1dee077bc1db5078c01c76076a01df006db41d6706ca81e31076a41d6806cac1d6906cb029c1b2d0b30b406cb8e074c51f41a293446eb077fc1cf50728d3a01883c8a90a9419342af2b26f95e006eac3d97ac1bbf26e30900dc862041d7e0729819b8071c001d4c8414bb4a207890ae15c01da0176479072bc8071001e29078a81dff078d01e35078d81e2b078b01deb077b01db3076941d64078dc1e2e076981d65075982901cf4470065a84eca8419041cbb06e8cbe44c9952a06c13ad067e81d6e7314a9076b84d01cac7ae068c81ce0078841ce22ed2eb001e260789c1dfc078c41e32078cc1e28077a01de9078a81c70077a81b670a1073b4032a1181076c542e4076dc1bf5071f037258e01070ec1bb7101caa077f81a2f077ac3a11cc206b072a52991f12941c7f001e25078981e2807e2e3974ca1b041def2e447447a4790729d1dc0078841e220788c1e240778c1e26072d84b8b841dc0078801e2c064e0eb52a41df3001dff078801df5078a81e2b078b01e21078881de106fc41de20788c1d7b0778c1b60078901d7c075ac1d6c07a5b0741b24077a8f84dadc13f4a10c63208041c7906ea81bab13f00c653404329d4e0113f00a9757045810ed1fc4064c81ce265ca84a07fb6a1e41433001df8077e41dee0788c1e24078941dfa077ec1dbb077f01dbc074cc1dfd075901d34074d44077ac5982073801cbf071d01bb0437068a81a23077c83071f89f84956b00077dc1df8077b41df9077e81db9076e81d73076ec1dfc075d01c81ce116d077901ce2073a80077d81df7077b01df8077e41db8076e41dfa076e81dfb071c81c73071f01c76072ac1c79001df5077d81deb078801df7077e01db7076e01df9076e41dfa544ed6d0032a1c0106fdc9e81c717b0071d02bc1c77077b81ca9066840077cc1df4077a41dfe077fc1e20077d41df606f941db6075f41df7076dc1b34077e1aec1b840ba075fea1d0864109006bdc1dbd06be01c6d6b377e065f53c81da80769d0b0182e131001df1077c81de7077f01dfd077f81df3077d01db4075ec1df5074b01df66b9074b41d2e4793a14f1076995e01de806bb41de44312690fe26e5a5001df0077c41de6077ec1dfc077f41df2076c81db3075b01db4077f81d6d06ab01d3c066fc1cb7075d019e00678419e200ca9710444037290e0116300a7432040077b01ded077881df7077e01df9077b81def076b81daf075a01b2d0749c1d6906aa01d28074a419d2a01936c874219041ab92ca103073c098c1a6b06d9859819be066fc19e1067881ceb06790df41de5279481841d33ca95419051b01c6f1fa136530001de9077a81dbf077d01dec06eec1dac076b4706bb81aef0f7001de8077a41dbe077cc1deb076a81bba076ac1d64076b01d6506308606bb41db33aa12806bb81c6356a4bf0638d1ac1a6f066fc1da30678818e4071a11f019f7001de7077a01dbd077c81df3077d01de9077a81da9076a81d63074881d6406a8c1d23074901cec00c7413051c01a6647a00fca850418e006d81fa41da03775606c1d2d001de4 (cond (Nat.blt j 18) 0x4ba90f0f9d0fc2c918021f03eb0758c1d65075b47d41daa070d41d234ae001e79079e81e6f07a901ea507a981e7b079f01e3c078881e7d0738c1e3d079f81de5077983d170779cdd419fe2e943e0b1773078ac1d6107580a081d2207a801da806a8c1ea2072b052ff06cf018350739d3f40079e01e79079b81ea307a901ea5079e81e7b078e81c6a078ec1e21079f01ce2077d01e3c06ee81b76079f54c01de4531077943ccdd5607798dd019fd2e83e443d0b077243e061d41b7907094032e9c414ab073e02e9cca010c1c6b079f41bef06a801a73079fc1ceb061d3723b12c13bc079f4bec1cac06ce01de7073cc1cad0738d5841de8072b81caf060c0d4a7072c01b60072cc1cb4077ac1d2a073ec1e6f001e74079d41e6a079fc1ea007a841e76079dc1e36078dc1e78072f81e3806ed81e79077801de10ef371481de2370067e4b902b01cea078f4fc832fa065f090984108041cea073a00079c81e73079a01e7d079f81e7f079d01e75078d01e35079d81e36076b41e7752a076f81dae52b076fc1daf0ed401de036e067dcb882c06c92ad8981e39144941a7d181e6cea87319041cf7001e70079c41e66079ec1e7c079f41e72079cc1e32078cc1e74072e81e3406ec81e75528076f14a41dbd0eb36d381dbe36c067d4b802b82a06c1cbc1e630739cc4a4073c40321ccc1181ce510bd52a018650b7510804dec01d4c441070e51e00079b01e6d079881e77079e01e79079b81e6f078bc1e70078c01bae079c41db8076e439cda4a076e81cea073dc1ca54a197ca85a042c00079a81e6b079801e75079d81e77079b01e6d078b01c3c078b41df3079b81de6078b81bac076941b68079bc1db606da41db706da8394d9c8076e0d9819ef2ba42f0a27644300619c1b6c070fc1e7106f8c5bc1a67079cc1868536076f4ec41c322f0072851f01e6775a410a041ce7072841cb700ca750041ca10728818230728f21f90ec1dc7e43b041ca5073ec9a019f3079800079941e66078ec1e70079c41e720799c1e68078a01dee079a41e29079a81db1076c83803076ccd8419ea2b542a07d73f073b81e6c075d01e6e87ca83a041c2c2ea079841820072c93a000798c1e64078e41e6e079bc1e70079941e66078941be8078981dec0799c1dbf0789c1ba406d841e68077801daf076c02f81de377f7b50986538041de1069a41c0183f5c19e762a1d7cc2801e2d4243ae07f1a24e4072f4186276d1a3078a41d381a5070a81b301a700dc841053945089c42a9b9c2853b41d2a001e60079841e36078881e23076f01e24076f42ec2941d77081d277ec47a001e3f079801e35079a81e6b078841e22076ec1e23076f01dabdca854904f8c6a01cb7001e3d078f81e33079a41dff076e49a01dba0c6e0187326d07d0a66e3001e3c078f41e320799c1e68079a41de5076e099c1e6a0b707585000a8645041de773206ed81871076fc0329d801068b41e818af2cfb4025d0d01069f837646bf074bf2d9506416a44ba0a1268001e37078e01e2d079881e63079901e39078e81dfa077841e3b076cc1b78075c81e3c075cc1d7424021d08c1d874219041e41dba075e7fb610a414a30c1cb973e325069d4ef02ac1defda94219041d7c0a8075ec0078c81e33078a01e3e078fc1e34078d41e36078dc2b4010c80c14b30a84aa069c80078c01e31078981df2076b01dad3b6 0x4007a801ea1079d81eab07ab01ead07a881ea307988196b0798c1e2907a901dfc079901be207a954e01dfd077b14e41ded0fb37d781dee37c06894bc0fad188fb51942e0319042011c7d4fc01d68074c81d6a075941d72181d77dc6e84b041d780dc650806df290e81075e02dcc4201074901b264af070d80079e81e7b079c01ea6079f01e7d078f01e3d0788c1e7e077d81e3e06de01e7f532077dc1de65330779c3d58077a0dd819ff)))))

theorem ok : empty (outer blk 19 620 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 620 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v564]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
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
