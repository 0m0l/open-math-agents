import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4: CC8 linear-resolution certificate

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x45c07cc7d06987d45c85cc7805d85dcf875a43b044506bc48d51a286ba53a0555d4ca906c11001fc1fd1ef1f11aa177175975db4b0570975328065b294e8196cba5a06e94c8641007d87dc7a47a85f07ac5f42e0682e5f696c1646cc59c6d481a316e1a14402e95141fba540906e90c8641e9fba8a065b290e8117f00dca430500ab007b87bc00001bc113c1731e21740edba98045f03c0036e94c11ef0ec97680772d5024197cba5a041bf72e84241fdcba09043b725a01625b2d4a8196c872a0721f696c1e9fdc8a045c25fb69681171feda10906d4b686c1002983bc3c03ec3b6e5a01006ec6f04ac6b86c02e82ec3fb71a01133c6d752a071b610e813c71760ea97b843a043d545565fb61042415cac6d873a05cca106c15d80c97328042a580ab65a13d006c86cc4844e059869c490036e61412f1b6e4a810b5edba109043dc4961cae86c10a4138c6d872a04294d5327fb62810fc97680401aa0f917d17e4d5580325c9011459c3ef1b6e0a810fedb88042b20ae906810fc07c13007e3401a50f50b70e30fcb968072ffaa2810f0cbfed8a07b61d024100d8762072761ca810fed768061ca906c10e8fea4109041d35d7a92c1c97da5b04490017917a16c16d173000002f057009621304025c84c10c9210804364842010e92108040325890100d97240403a58901081bc1c01c82ac1e81a03d0198016f1700be0bf1690e0304b41f81fc0372e1410a1dc87409042843b21da010828c60a40f50e1005ac5b059428418c4f04efb3f6a281fda7409042d03b69da010ec0059c2da5bb696814ffb6902415504535160a85d86401641650b30b413e0b50b60b71240e90b90ed0ba0bb0e60bc0bf29227ee9d02411c58039c01620b10b27c0150404100751020401d50081875a41b053143f02c42d0387ee9042410b5edfba8a042dca875db4b04013a0a9dcb8609040372e0c100b8760041a81d81ac4a0d06d875da4b06dd7692c1cb6da5b043b61da010cb75280432d8ca01fed8409041cedb610e8162b741a043b6d8a01004b04b41ec484b33b69042410a400dba43040369514107f975ba4b0418c398325d4a0106467725d0241064629741a0418401241250730740fe0f9075a87510904f0feda88043fb7260100fedc407b69d024107821c0fec9680450bc070c9edb8a07b6e902410720a5071103ff263696c1003e83ec1a41a83d01acc6165130a306fda541090514000f80f90f24f2769da81eda5109043d000f50f606406507b0ef0f7066ed9fa8b043b65da010610b10db87680402e1d88100cba840772e10241edbfa8b041943b6dda0100dcb7704b0bdfeda549072e3696c10b8543805e072975b84b04c629751a0725b696c10cb9628043258ca0196b843a0400ecb928043b2dda0192b741a0772dd0241000372e5c1603b6e4a01664add468192ba41a071d7692c1dcb754907f69042410fcb768072ff6a281002cc2d000001fc1000008f042ac29802a1d541db87409061d2d02c106e874b10b052a854109055875ba4b0772e90241303b6ea201c9dba8a07fb6c4241fedb409043b724a0100dcb13064b1d4681762cb1b071d76d2c10edc76804007f0a007907adba4109041edd8a906c1001f01f40261d8810750e9876804021d504107c627541a0425d50e0106efa54109065f6e9681e98fa5b07fb6e82410fe9768043b6e1a0197edb5a041d36d504241001b81bc1a02e61da01edca50906e772a2810fedb98076fb2a281eca740907b29442410dca7680419000650666197f72faa2c10cb8768061d2d42c1874ba0b061ee95281edcb50907b72e82410cba868061a950e81b543219061f2d52810dc87680773aea281eba740907ae9442414d400037294c1feca50907fb6942410fecb98072fb6a28100f4000002bc100000bf043261da01a54321906e950424136632e968100824261d8a01dba7409076e9442410cba76805d8a946c100000003c1000001f043661da010985438061ad50e8198dcb5a072d504241 (cond (Nat.blt j 2) 0x13b312e3213223a53a6338009876404590e98eccc8819c32e5da01342618ca0106f163632751b044bc021d0541008751104cd98dd50a81975ba1b06a1508241ca5421906e95086413aa985ca1b066372968137d0e41bf12300e90e946e0ddcde0ca8df8de4e98cac8b43ff727aa2c10dc9768040372e4010e60dcba98043f72e6010dcb96804372e4e01cba740905b2a9edcfa8b04aa4d8e1d3102c1874ca0b061d3042c1fedc40907fb728241fedc10904a2372ff0740ec00ca54507f29502410ade9fca8a049321260874dc1b0449b295042412f912f12813c96ba52a061f690e81a52dc1b048a46b8036c36d0e82bb2bc33f3603661f50043213043b110660eb239edfca8a07f29d0241fca421907f29042413221eb2eb0ff96ba42a065ae1ca81fcba409041dbb7f2e28100d882f8ac4ac8cd4cd87acbe418038c388c99506810e0008410105526f0eb8768049bc1b4bdfb6e0424106227c932b81b040258c9810f414c901c61d7292c100ecb8707fb29024132900ce0ce4ccbb7210241061b75c84b07fa9d02410db752807b6dd02412260dcb62806db210e810db6328076dba96c1dbea76a0403a951412b11b200cb0cb49ec9f0bfcc80c98cb86d5e2a2ecba409072e90424122f06c1ae0dba768041ecab43865b61ca8196dba2a061d7712c1ba2c41b07b710424100794ab42972e9502413c2dc450b882c3b2e8424117300ecb8404ab018002ff22e22f00dba8404ad8372dda0116feca540904288365d0a010726a1d3286c1b74ca1b04b8436dd0a01dcfea8a076dfa96c1fea54090402f42f52632642e72e82ee0a726517d0730a81488fb6e102412310ad0ab27c268ea54109048ab6e3a96c100bc0bc4b8cb90ba8bc85e72e1d02412af00dcb8404372e1a012b52f1ec8740907b6d502412c9de5f72d6811ef2f0ecb5409061ae90e812712b290c864107f640259090196db52a065b729281b52ca1b07b728424100b84b8899cb8c7bc3f65da01d9ecb8a0767fb2281fecba090402bc279000003f049e46ebae1d024122d27a22eedcb409049f3b72c4241401b4217a21b00adcae089889caa8aacac45808b61d72d2c127e27f2a0eba410907fae902412b1138dcfeb8a048dc3f725a0106a0f000ac4ac8a90a948dcaacacc4e85cc8ec3a8aa02f8b23a0700e0d9eba8a049e41a01f06f83fb65a0127796da52a061f290e81a52cb1b07b729024197dca5a0402a9147e07e48874cb1b048270249c45a88cbae9502410e000a98a9c000017c11f41f527a0edca88043b72e60156a1d04241065410806a1d5064116222a0b7543804417e17feda5409047dc4942a8325d0e012340c3bc027c27d0b022227e1a91aa2c2c5e248e86b06b44bc6c02d84c25d2e86c11300e974280431b0fda5419049a84c09a40cb7da5b042e032dd0e010b8b74da1b0402742751fa2691e6874ba1b045dc2b42a82b002721a51a12321e62201ec1fe874db1b07ee95064113e135009bc9c098898c7d4261d8e012632700f7632741b0401d041010074106043cc02188481096210804318842010096324040318c9010ac17317406116e17c13ec9eda8a0403b6a101da43219041e84c5d2211b51b61b7204947b4c9d50681dca540904d87ba43a046dc1e76e9502411b71b81b907ba52db1b065b294a81008f41c06ac6b08bc8c04886cb6d0c86411b61b20701eb0ecba88048d7f6e902411bc86ba73a0403f72d41732a41b042e8261cca01343a61f2e968187cb43a043f721a01dba520907fb2d024186cba2a061b294a810feca8806e8b506c1ca5ed4b07fb504241008a42f819fb3f6e28112b004e47e05944008985d47e47cd11c7904e01a85936e5d02410ecb96804ca5d06811f40cb9328042fae7610e810ec0f20ef00880885416f 0x4b946fdd4f71e06ff29482414360da543805385d2144281763a52b052f10c9442c1b85dc1b04d9c258c820196b853a0404ff52033346e46f4f24f34a516f0987618053e0ac428d2c93cc02a61c013a61b3007410104ef001c840813f9432751b045b5909d46c10aa16b00a87430402a1d1410aa0ab0ac0ae0af0b0874a50b049d402a5d1c10a20a3173007641106a50c8641172288e45e403fb71411734ba874c50b045e49fedc509045ed2f929894b52a1f7152813bd1a61a7fca5109052a61ca946c14eb2a508ff06a5294cc801fe4ad1aafcba5090404ea4eb4bd4be47e587fe1f29528147e47f0dca868051fd2b52bb150c86410054323052b7294c8641140372e9414a6a5cba0a0402e9404101385388bd52d12d51d4da8588598a27927b1fc0c29ae5b152c11f20b13ef0af4784ae012fd38138458a5ae94e81ecba5090474ad4abd9eca8a048ba5b7152811b5edc510906e8b146c1012e12e52c91acf9d1e7b6e94241cba5109046b92d004b54b62e94a84a94af47d00dca84051f403b7214117d1f24683330ca5438065f295281e54321904b3ac46c07a13107900cba13042a5d8ae86c10a7b9d876a046c44bd192df2952811b637f17817bb6ca54a0436d90601dbe876a045f21fa952814a6fea51090404a64a747947a43a32f23e0ea23f2600a700c6424041b85d771b952c11f300dcb600439038836e50e01b9ca54a04343e43f1e84621effeba5090401b212200cb84304ef0047d47e1f92b13ec3ed4704714230ed4770987648050c11c402a1d4c13ec32413176432190426190e0100a75470402a151c146da74321904029d00c174a210a06a10c86410965438042d950e01098743806a1d08641008740306ea1d0241ca87409076a1d0241ea8740907ea1d0241874a10b05d208428100764210401d08101007420604021901c100654260401c84101065210806a1d486410075202042b4032ea50100cb985072e76a2c116d36a0fd06c3e31bc1bb0fb1ba381e42e42e88423504955975c84b06e7210e8196c843a04c0dc962804c33323507b0db932805707512607700dcb620404344353a33a442742842e3e83a52bd1690fa1aa3ea3eb3ecedb854904fb03edf3eedbfec8a0614a906c13b50fdb968047a25ae14a81010b90bced0f890c0cecd84cf1c0b97528072e5d0241082c8fd02cc2d02d82dcf883849c4042b42c37a3bf1a877729d024128c983b658a0116e721da810b9632804596d843a05b2f72e22f42f101095098dd0ffcee4ae43adbdca4109043ae58a013a7b9ca76a0404214223703f43f53b52aa1b90651bb00b632406db1d4a8120acc3955fdca4090403729141ebfdc8a07710c86410feb96806e5b10ec100fe0da0facfb0ab40321d8813c03b2a10137727a33feca4109046cedb290e8100fccfd0de4e9e5d7692c1cb9754904ab451803f03f133f3603e33e43763ea3a43f23612792b237a34bf4c8cbf8b16d0edcb68046bdab98ca5b043ae5da0168fc2e7b6a281b9edc8a048b49fe5d3686c117f33f3731a938fb6c872a065f610e81872da1b04ae0ad403e63e73b93ba3e037a26f06c3ae06e06f07107237c13d22b07407d2b4076872dc1b045e82841d85f4db803e43e53333343b73b836a3be3783b933526d2e30fedcb804598184188cdb9ea8b04de2e63696c11ed343fb6da010ff3e30fb9768045d2e7fb628133323e36717d0b62108042e5cca01b6d872a065f210e81872ca1b0428ce8403b83b933e0db976804dbae5f296c136e0bb00ed4ed8da4dac7843d02e5d0e01974ca1b0403b2)) (cond (Nat.blt j 4) 0x54a4652dcbda76a07fb6946410cb643806db695281016f96fc7d7fb69c241fda7519058f94918f4066c66d63f6601f16201f31230eb9638065b69528127f639018f0192a58c864197da54a043b6a5a01635019959998e17acfe17e4a8d2b12fd7f0a995908ad6dd59cad832e50e01622460b9da54a055d3b694824100eda530403b69541eda53090772e942410ba5328042e950e01ed53219043075583b832e58e01018e58e98b18b58cd38830ecb96d53b04ba84e0fc04d98d958c05a762a62b4e000cb964052cd5c94992d52d12d83ac1d801cc81011331af16912c4a95313ee018d18d4ec168d69189d8a16e98b86e57a18a44e0ba8010c85411ba0065436044d0010c40c13e63b106531080401508441a875319047c03c01a84dc4e21d0c86411bf1e01e11e21e41e6138874a21b0448c4e06e879c7a4aa84e8aac50bc5e326d0bd5e21f80e217b17c1641a227922500b6434042d9042012750e1649751a0438d49c39449c40e2018a18a50f17ed6b8eed6f099c9c869db2a92ad18188c81c47a97ba54a057a02a58e5d0a815350a70db9638056f56f97808902eca9c4f45ed7b5732f2f8fea74190406236245735f65f72731a85b76251aa275385c04f0372952015ea5e700ca51504cd84ec4f04f45843fc01cc808174a320a043fdfcba32190402590d011402e619c11ed00db96204cbcdb4cb45814abfb2842411e9017e57e97ec7073ecba51904c32a96dba3a04ce4da405f65f75655665ea17b0ac33516512e00cba53045d56f5dae952812762772be2f82fe96ba54a045d4bec259042010f20db7438043bd3bc5acbf05a992dd46811680db64280405ee5ef5e15e25e83a15ab5ac5af3355ad56237cedba519056bccd8d996d44e96d828d6dd6e3fae84241eba53190403ae95411392e20e833876a532a07ad4c8641a76321904cda5b2d4e810e6017957994d14d56e16e55ac8d45a95e56e979c5ac5b05b4261d0a011750074321042985badd0c86410e9a87321904029d9141008751304029d44c14bcba875190428b6a1d4641ea87519042e52e88e7b69d464186da74a043fb61a01ed87519040361d1010651f52202d5cc03b72cc157300b8753061d6e86c1ecb751907b72e864186cb74a055d16b432ea1201eba7519044f0bfd5dcc8037218e011a80a20ad016b16b4f813ed3f15fd6807f04c44c93f44cc4d08b41cc36e9d2010732bf076079563edb851907b29d464107a86ca74a05322a22b96b873a065ae9d2810a609643080418080dc874807b72146412adfea7519049d49b6c854a04372d8e01632ba1b0483f17c057e57f4ed4ee5715721234ef125ec875190419f6fb21a8100ecb8505c0db643805ab6ca74a058ee14a810ecb63804056acb9751906e729d281439752a043c805725734e14e25655660f75264e30f900edcb5054a06c80372e481526db9851906e769da81b6da74a06db61ce81edca519042e590e010b64308042d8c820196ca54a050dd482812b50dc9638058ca606c1639852a06e63286c1852a10b07f7284241014fd580dcd2b92bd4c94cc6bc3913cc39439839ca941b878150f00075430043a71d0c864106443bca8751907ea1d4641cba75190581e086ba74a054849b40321d4c1875ca1b072e1d4641fedc75907fb7286410db87480402e1d10186dc74a0539c1a83729d2010dca8480518bf29d46410bc3731e546c0ed863804da86321904052b52c47b4fe4ff2be4bf1e15150bd0e00e10e35a1d2946c10b80e61b0008543604015080414f01b00601b11b34f61b44be1b83f6 (cond (Nat.blt j 5) 0x17606ae6af7327336e52e46f37342e56b03f52e630bc0d38ba89984c46806858f468c690694c877261464123c6b732463d37dedba75904eb869199f1b69d2810c964380403190d010c64308046d0318c82011f3134639752a047d4eb87dd6a4073673756a6a56a672972a3a62bb2bc3ec2bd2be56bdba87590590987418045c4b9401d50481171007543204af48e44905c85cc5d0029d454162f1f61761f7dba751904bc9cb48b92b47e3729d46416bf1a8db87519041b5bb3721d46415e208dacdb98b0f17401cb1cb59ed9f1bfdc80ac5b81cb8ac99f4acd8e4a1e35711be18bc8cf86d2db21ce810eb64380478878c1c0794cfc696da74a042d479879ee63686c11e856a01c9dca19d99ddbedab4ab4de14936e5d46416f71b4feda7590438ae769d28101c8dc919c99cdbd9bdcaa0aa4aaa5ae1d28132117c17e4a02221bddcb85190440ae0ffb69c6410b46f15b76f001bfdc81bc9bcca90a982b46cc2bc066d66e6f166f1a01a75381be01bf5bf94c59b5bc1bc5a8cdb5bdca882a61da016b06f16fe2205a53b22a32252260f02ae2af2b12b22b32b42b5227874a70b04ad489caa1bd8aa401d0c101007430604ad0ad4ad801d5098147500da985048940150c0411ef2b6075210804bb02c588988c1fcd9c1b43e562bb0b25402ea588163212296a543a058942dbf6e94241528d54321905abd2e032e9ca016bf6624ac336e8c864100dba33040290c8c100a732105ca8c828100da434052d81987a0036e91c14a04a16e54af1fd4e157d4b7232fb552814bafed510906e8b546c101b961b2e8e8196cba3a043b721a015e55764bb57701b85b899d43994992f99c41fd8cdac19fdac806e06e162f6306b36b426556926743e00edcb204bc43b72e2013f03a05148ca1cc896c8206d1b907807506f32b2b60b44ea1775f81bc5bc01af5af9ac59c4bc83b6a1a014003ae59016a023b0eb62080540063202046dc06b86b966c2b934ea08b876a56a72ed2bf00fecb404af3fb21024156a56b01ad5ad9895aa1aa59a54f8029485411e81ab10be2db294a812ebfdca50905598ba0adcae406b16b26650da80b981b0abe58a946c1001a41996aca9c06ae6af6a16a2662537208b88903ae50e0100b642404b84bc1b0660632f92a42f75e6019f99fd7a4acee3b712812b001aa5aa99f19f5a8d0f14c8a8c6a518d18451109ca88aa0785da950e816a61a6dca51090406a66a763a26c1006796690cba548059f59a468806a36a45f25f36766772f367d22822a22b4bd0661f606886ba54a0598c2c16d86818c99816800372e1c15355361426706720d9c59fd4e14e94e406a06a16736742252271c8255cd05744400eda548059bc366e535017b4ff05d02b0366cfda5109059b54cd9b0067b67c66e66f22022287da54a06df695281cbd876a0508c84220a9019dd9e179d9a99ad0a87f07f82c50acba99d03b29da0116d383b658e01289d0fcd2bd08c3dd8cc3b6d8e016601ac 0x418220608d8d9dc9fd5fd849ded9fddfa0cf01950c9506c172a1f152c1b87c54b05b77800ca98504f8c847f532ba7c54b0579821ac0661a44bb6eb01ff1ff5fbdfc0c732a51b0436e90e015e6cbaf54b052b12ddb9c07f87f97eb7ec7f26a12f85b22f65b03637f601fa9fada814f42958cc032e588140bd96c045ae01fd5d95fa1fa46e9ed98724a87f54b05c9c07f37f47637e67e77ed0a840b1a2edafb5b050ca946c12e87ef7ee161e950e817b55bc7b4327410a04afb5410904073d7e07e17b34082460a486da43a05ac618a946c10ed86280407e97ea7397bc7bd7e32e41707af30b9dadc46aeba7f54b04289381f9807e77e87377ba7bb36c7bc36e1eb0f51f57ad281f2a1ed52c1edaf54b05cf80372e8c15f662096cba4a057d17c807e27e37317327b57b67683677b77e4368369007541604891afc894a98a9e1d68c6c116f6edfeda31904ae8599bb4be4cc3d50c86412bc6ac1782be2770da320805a88025d0d011e01b2ba6f54b07ee8c86410973208047e4717617711bb1ba0822777a477069fcba51905cc4372e9a010f55f34fd0003b6e1815fab87e54b048b807b37b47673783792f4cb8741905b85b957ddda1dfcba8ca1de8f910e007b17b25e57207217a47a57375643360b67b33373381eb565424427ba87419072a1d0641da8741907ea1d06412a41ef0b76ba6bb3d7881f9ea89114a94af729d06413ab263084ec59858c69c4e007ab7ac77e73f3e016616116401ea9eadbe5be9df4fe94f4cc10c1dc8b8a1d3146c1fedca5907fb7146412e076227c27a310f8d6752b9437542c10b050c807a57a66f477877972b3f532a73932c32d36bdcba51904fd45a42e95020112217d7642f4733097420805d804889ec2881d82958dc4bc3da7e54b044c04bc4c84c406ef6f032677163977013463701dfde81bb9bbddc8fbd4c8c95ac9ab87b61d6d46c13bfb6d4641511d49c8f0986308059858dd082816694d4ad50ac42c16f401de5de96b5ba1ba5db1db4fa4bf9cb5db8bfdba8c80c84bf58ec02a150c116506300edcb4052fedb989040372e4c100cba90043b72a6011c6c0c906c4188bf86c89e86cd9c46dc8e41949c5a987b1a882c878078419ffb6dd641fedba19061b6dd2816e91c7996b3ee9d464196c873a058cc9b898898c076d76e6bd7607613bd7675207624232762ff3213233252783286a067c72e72c6e1fedba59044bffb6d42416e56e40dba86805698373952763887db54a053e5cbd3f5cb8eec076876973b73c7624fb2ed5f12ef2637350ef22263616c4a362d5206267651a2766268fba51090499407667676b56b673973a6ec7602eb6fa73b5ef3fc2ed6665ad204e8be0be8bf0bf49c4c84c8dafccb1994e94ac0c98edc4ac581c9d3a99d403b6e1415e5c9d876a04a1721600db9628044f84261661099b89dc8e96dd8fd3f007357365ebc6da54a057a0af59ed3e806b0733161246816b0073f))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x106380a900064841922063d018f571190183f063f7f6e9464117d0e73fe063f418be76a320a043908c48f48f0182223e6f80797b40018fe063fc18b23236fb062b818ef0e3062f001291a100ba513040063ec18fc063b818ef063c1e916c44ae10a946c1863a51b064ca946c10eda438043ae4ca013403b6e94117900edb7507b6fd52c1061b10cad46c132286db43a061f6d0e811276bc1260f6732b51b05a9c36e9ce016a80f20dcba88058cf2df6d2c172896cb73a040063a818eb6fe062f418be061f9dcdbfee9f552c12216af518bd2bce086210805a81a8822ed6e5061e018b90ad0629800639c18e8062e818bb098760805dbd5f25ae10a810774c2b36ebd52c1dba42190490e906285aa818e06af0a876a210a05da94428109dd9b6af2201fa6b31fb1fc013adae5f8e5b290a8196cba2a072bb552811f81f70018bc062f418af062c14b018b6461463464062e83c818b9775cbad54b0769fd52c15f3061a832e18a01239062ab21b552c1062a03b218a0176e0018b7062a418aa73f54c158d09130432c51b04987dc43a043ada803a82e99b25ae9ce8166d0018b2062cc18a50629818ac73b2a03f3b96c53b057b0258c4201668062b83992bc39f29f552c162cedcf54b04efe1b710e81431c50b040062ac18ac060fcac1aa1bc12c8183b473b9ca43a0418601f406fdcaf54b07b23d52c156a4ad73dc87d54b0400629818a76ba7f57f6061e4187a060b10ac183a062a1cbd0b7fb69d2410e40a06ba00edba6045c0188186a3be1b40e70edb548042902c02fdec1de9ec5200edcb004a0b237997da43a042d862a596da43a05247867d6e5b98c54b0418356b10d2c52b0ce128138c7bc1d5dec1d2e5f152c10b04e300187d5230f606194ed40061f0187d061bc1870061d9c958d91d98d0187a081bd1ed7e94883d418643b400ed018360b1ca7f54b042c54c40061e4186d2282202337670b97408054bfb63d52c100edb8404036e10c108dd51bcdccfa4ea0fd0eb4fd4183d5f34fb001874061d41867061a0fe418283fb2787b26716b9060a9a801861097510804eac798183b4a54f9001872061cc186506199fe0fdc18263f94384e322f189d8322100dba51048bc9fdad807e00618c18640a036796ba43a05ad1bb9da43a059b19b40061b4186e7bd0618018613f26f60d9632804db1898da98903007410504d887e8183622227827a77f1f100186a061acfbc21f9060d47ac9dddf80061a4186a7b9060f0183d0618d7f01e4186776ba43a056847d9df1fe1ce2df690e811e832db690e81060d4182473a358adcc6813a1ce946c1658c01d800618c18647b3060d818377e95f67f76ec2283b233e1bc074061981828baedb5a047c41831223edafc5b04261cc60162c00ba86204cd801cc84415fd0647ee372fed541906e1f552c100db54305fe48421cb8d54b047a12adcaadb69ce8172d0d9f8acd3d4ce57c41ad8ae10681340060aae7550e81b97d54b058d18cc0060d018356687a40609c18287e86bd2c58a5ad50e810ba9628059dee63552c1b98dc5b04037150c140da003729cc10a7460b6ca73a04b990b9f471841a50b058a61068101de8ca90900258c8816caf0fd3f150424126e7150e813605a50a00018260609d8e9dd5dd9fe5ddd200ba851042ebfb6e16410dba96805cc822fe13151fa06c923235ef0ba2fa5e255e580 (cond (Nat.blt j 8) 0x10678819e36f2060f87b9ec05ebf72e9241dcba41904d060f81865ad4ca81142ff2ebf52c10e4e9fcb8a065fb29681067940068d41a36066ec19bc0b5cb5d43b04187497ecb5a0419e2001a32068cdeb819a1066881a250689819b80689dba08060d07905c3fb2e9241ecba419072ebb52c100a542104029504c107151eb5006091fa694b506c120186d066ec0068ac1a2c065e819fe067fc19b1cba430905fa019a000da745072fb692810648019b2c9eda7a0418ae061a01863066da5b2d0e8100fec94050cae86c1fecba19040068881a23065c41972067d419f6067dc19736b87c19fa067801a25a854219042060e892019770608c1830001a20068841970067cc19f40669819f5060dc18760aa7bca87da4b06a1f50ec17bc0a30a41b0b87ed4b07aebf52c1c9feb8a040776065a4196a067b425d50a0106081de8196f7fd779065f00067e019f9774060b019eb067b019ed4f6e950641060903e36e948641060b019ee97506c1452066e5dd418240eca52805ee0192a7eb066c81ec1bc1f81e818f707d0a00a1768062a40067cc19f476f0609c19e60679d98c19ed7a6061f1aa5ecc19e0dca5419059ad2dca521907297506c1637540a0589d5028106491db819777ad7b47e5273098620805e95ee463df8c767f060897e02e419c80ee7818a224a7bb066066ac1cc1a00067b019ed76806080193b064f019bf067818f019e6061d5a88ce4029505411fb542a51b04029509c17696a9065c9ea18ec489e85ed65a9cca817a296b542a05a899e469372e952410ecba9804032ea1810668927f9fedb549041dc0372d4c121ff9e98ff419afca5db4b0418f7fedb4190403b6d141324532b41b07b50c86414b29750ec10019bb066f1fbc192a064ac19ae066bc1961066c01934c97db5b07eea1d641a87b43b05fbc325cc601edfba9a07ed0c86417710638fb6bed2c11340019b3066d019220648c19a60669c19a827f00dba4507f6e952417e700dba5504197477606398037295c1294540350c8c14955ffb4c86410a35e1a94ca81097770062bd865c80186102972d0e81ca5ed3b07b2ff52c10feca980400669819a7065e4197a0e1065ec182fa86d43b06e9f50ec1b87d43b06e9750ec173e065fd20e14c40c18375321f50ec124b81de1dcddd805ab7797760628dddc38ddd40065fdd8e1f294e8106284183377700197d065f81970065c41972fed430907f50c8641ba5ed4b072d7b52c1ba5fd4b0727aea281143b29460173a061e7b2bf52c1ecfba8a05ba018290019730659803294cc176896a532a055f36d4c8641060961f2d4e8100196e065bde8818bd062f819610658818f45be064893d018bf1f71be5e07ea1f6d6c1a87dc5b04036a1d411bea87d54b049e8cbd2e45ec18f4065b4192f736007532005ca369cc8641784b019403b6d541b98ed5b05ded5e88c8192a0eba868072ebb56c1ba7ed5b045dcb975904185cfc1932dca8759042bcd461ecafd5b045c85001960062b818af4e56bd57135598a97aebf56c10eb632807f5504241b6c543a044bc01d04081fdc54190729fb56c1098710807aff72a810eca8680772a1c6410018a3b9ca86a042884cd0cb71504241163001930064c5d9018a00648c1924062d88d418e4064948e82ad595bb1bb49d43b6a4e012b25632a37fd063d00361d0c1063d11a08f85c51a7b5fd52c11681e512e43fda53219044bf714c864144036944c139cfc18885ab0a9190a10a8f8c432f72776f531062eae5f14ec14a9062fc3b85c4efff72946415ea36853a52d1fe0a2001dd1a9a96e97146c11a0008fc03b715411b26a227e4a40019230649018f7062dd9a53a40372e9c114242242027c063f90e818e37b7 0x402e1d441067ec19fc96db85a041a3e1038019ee064bd8add4681b6da53a0419fd00b8f2df692c1067ec19fa001b26069d41a76230541ae4068d819b9dcb8549041af6dc87549058941af40699419b906f069b819bb066fd2a41a6f0b751080419e6001b2206c8c1a71069c81af506bd81afc4f000b9751041801923627531a0513c1abe068c019b31468e5ee94e810eda5380419b3081aef38b06a9c1bc1a264ee001afd06bf81a6d06bc01af106bdd3ac1aed068f81a6706a981a25062953b419b406e28006bf01afd069b01af61c1aec068f41a6600cb7550418a506a9372d50641fda531904797b543a041a45dc873190419ae066b00069941a6606b9ea1f696c1da87319043df694c42410641780720e5001af206bcc1a6106989d881aec1018b3069a42e500e63c5069ec49b6a1d5241150d8006bc01af1068fc1a6076006ba91fc187a50587ba53a041ac18b00a1069982d81a7f34c2b1627310a0618a906c1121001aec068ec1a3c068f41aaa067ec19fc0688c1a241019ff06880a9870a197b853a0614e906c1001ae906ba81a38068e41ae3068ebea1d5241fa85419041a70001a362a0b7da53a041e819a1873a41b054c6902c150006b881ae306ad41ab6069a01abc06b9002950c010b8061ffa90c864107f3f4066e4036a1141066ddecc1800294c9c10699c1868067ac32dcca01067ac5069ec19ec067b41d019f4067c019f1067f81927067d6df610e8106ab4c90a06706997ed85a0418fd854da1b04006ae41aba068a01a3f07787b543a0540786c18ef0ec962804e0c19720a60e9632804006ad41ab606aa01aa9061a128c80097631056d03a5cca01060063d418edb54da1b061cee86c10698825cc4201068f9281506e82c1001aae06abc182a06a841aa2068d18cd8d51f53a556770c2a81a3d59dc54da1b059063bda001aac069fc1aa0ec8fa4b042a4d065802a01879001aaa06aac19f9068c01aa4068c5eac19eb078064fd7f41a39063a41b418ea001aa906aa819f8069f01a7d068bdbe41a300098622041862276067982c5ce97ade00feda5050dbfa948641681a64b87da5b042141a757a6064e818e406a07c0618c19019fb065068bc1cc1a340639419c1a01a4288006a901aa5067cc19f4069dc1a78069e419f573a069f01aa70a4082b02ac19fa0629818b3001aa306a901a76069dc1a29069e01aa5062f018ba063c419a7565ee90e810610c5066bc19b0001aa106a8819f0069d01a750689c1aa3481e0183f060067dc18403ea1141068a819ad066b83062dc60649c1fbb2fe92c1062ec1f01e80069f81a7f069c41a72069cc19a2c97ea5b04b32d063ac1ea5f6d0e81001a7b069f1fdc1a6e069bc1a2162062246a065f81dd2da5b150e81663062dc1a2997edc5a040371514100dc84107b63e92c10659050653208050ca842c1062d818ae062dc1c41a251a5edbfa4b0400699448d4cae86c106888c840069c01a717ec066fc19e00698c1a64067d81a65726061c88886bbfb6e924159f061062065cc18c1873065c81ac2cc1d9fbd7067f9c061981a20062b2d4b506c10019bc066f419be1019a4feda419058f98f00069ac19ba066ec1a3e068fc19bc06a201a2972dcb8da4b0418281fc00cba43050639832a41b058ea5ae0ca81b8eca5a072e350ec10ea0eb5c3c41a35001a640699419b3068dc1a38067a819ebdcb8749041912068cdd9018f821a06087e90c8641066e32d7692c1c87da4b0419ea3819ef0628372fe92c1fdcba19043b2d0e01680068f01a3d066ac19ac068bc1a30)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10659c1826060a509d0d41b6333e37506a85e001bb206ecc18220609030019e5065c858c19f64be0751e6001bb006ec41aff06c801ba306e901ba506ec81a392685f0007321304196e1a31641760678418e886ca43a041b3e4ed43e067b4193c069068841bb1fed9859041ab3067a4ee118019eb6ad06594efc1801b38001bac06eb41afb06bf01b7f06e801b32064fc1afd061881b6a06aec1ae306b906b03981b21060881abf6ac0f706b80c9d502813bd00e976406152842c1064c8006ea01ba9064901af706be01b7b06df1fe01af9068c4192906a841928061a04e81b2b06bfdfe81a78069ac19ac6eb0a0066adaa01962069f01b38327510a04193f123141b65181abe001ba606e9c192206bd41af606de5fd81b300649ea1d50a410be06494186506491fdc1a75084841afb1ac137066a01b35001ba406bcc1af406ddc1b7806bd41a2d06d881ab306ad17f81abb06adc1ab8064f8193c104e41a600699c19a833207c851a40b041a7762b851a040069b41e81a70001ba006e8418fc06bbc1af006dcc1b7406c981ba206bc41a29060d83801bc193e13fea5321907e94c86410ff06aac1aac101b3c06ab41aae5f806ad44d41ab106ac81ab617e0c1b28063fc1a6a069a418fe060f81a6d96b752a0418fc069b41dc1935632069c01a71001b7c06df41aeb06bb01b6f06dc0192f06bb41f01ab506498193b7f20649c1af167c1293ae066f81928001b7b06df01aea06db81b6f06c841b70068917a002e1d5411380f606bc0192406c90193910018c84c1064c419333671390819b5069fc1a2006df019b0501a7d429001b7806de41ae706dac1afe06bfd6cd0ac49c4a019b706c9c4ec19b8001b7706de01ae606b9c1b6a06dac1afd7e706db01ae8565281b27069ecc88ce419ae0699419fe066cc27e9141b7b5670e906bb01afc001b7606ddc1b697e6064a4192a7ec66b874da1b04fe819b73fb542a10b04006dcc1b7406b881b6606be5f8c1afa7e506ddc4cc3a845ae426122123c87ea5b041b21170e9fec8a04006d919c0b843f618ee86c1066a4006db81b6f06af41b61064841afc3feedbfa5b056ee58ae86c1063e83f036d50e017be7630bd96db53a04df19a8006da41b6a06ae01ab906cf01b3d06bbc1b3e06ae9ffc6981b270cb85380442e44f754197e0e40cba73804706cfc193206da83f059c1a3e16e06af419a006498197e854ba1b041a6a3f6001b6506d981ab406ce01b3906bac1b3a0c19720cba438041aba064881aee0a6065f41920065ec006d8c1b6406ac81ab306cd81b3706ba41b3806ad1fe4a84029508c11032e94e01168236065e8036a1541065dc18fc0018bb06ab81aaf06cc9b945a45ac18bf063f81ae2064d88064a87983ae9ce01001b3d06cf818b906ab01aad06cc01b3106cddb8c19e600876360402a1ccc100a8735055e801d8c8410b1063c4a17606bdc7064ec18fa681a3014306b163062e41ae206af36e9d524106af01b35036e94c641064fc4d41a73001b3506cd81b2f2b10ea00dba73041ab806cc4006c981b27073dba43090418f0073064fee1f692c1060942b8006cc01b31062b01a7f06a801b2306c901b3216b3c0261d44106ae41b32062c1f068062bc1a3c062b9c9c2126063b43b81aa50689c19fa068f81a3f067f019fd069881a63067fc2e819fb0688419fe0688c906888006cb81b2f069f41a7e06c841b28069fc19303c1935a8532190484bc7819fa 0x41c2c06de418b906f070981f030b40b866d06e901ab83b02e62ed2ee26c0feb868049b0bc41a7e06a809c49c89c019e72b5001c660719c19e2070e41c3a062d81c6006bbc1a2627527600cba52049e019e506fb8ad49e419fd2e02ea2eb2b82ed2f32b933b2bb2ba001c64071941bb4070dc1c3806fa81c3e070e41aed27f5c1bed067f018a81418b5078109d018f646f0698403b2e941068e7fb2952412a606d9499419fe001c61071881c34070d41bf5402b41bff666068f81a2206fc48ccafca940071801c6106ebc1bb0070cc1c3406f981bf406ec4182670bfc036a1cc1da85219049841c61061c818a00628ffb61d6412e22e3b9eca8a072e7b62c1a87fd4b04307a2e61ee7fb22811c5001c38070e41bbe070b403261dc1069b81aecec9fa8b07217b52c10fecb6806db214a81001c32070cc1ba106e881bb80628c1981f90f41a2f0708ff6a1d64123448ad81b3400ed5450488b25fb56c11ae069f40070b81c2f06df81c21070881bb45fc23d22206cd891f55fe061fc6b419ef06207a17f06fb01a2b13b06ffc0070b41c2e06df01b7d07080021d4dc1067e0b9019eb32123b2202623f006cd019b423686ca53a0438c1a2e56a1f206eec611cad0f51fb6e1d0641dc87419041be706af81bfa06b801bf9001c2806ddc1b7806de4ee81a3006894606f981bf9cb8ed5b04406cfc0070981c2706dd41b7606ee81b777ecdcb9859076a1506410709c00708c1c2406dc81bf80aa1e1db85419043b2e1a0107093b2ff6ac1c98ed5b041b22001bfe06ffc1a3206db41b6e06e901bf3068ccff10ed0972f6ea68100dba5204032ea48100ba541052a08e0ae8ab819b6066dc1a3106ba09841a3642522f2282802d504c1a54db1b048e41b7274509873080419e30075302041b294ec42c16f5067f4006fd01bf5065c01b6406f9c1be877977b5e3634325432b10b045fd0ec19fd97ca53a04006fc41bf2065b41be406f941beb069e8197106de819a9066d419b4341b6b00b410304006fbc1bf00688c1b3e06cfc1be206f8c1b7506fa41ba306f901b7677506d800369d5410af7b447b060fd1f002e5d541067e4ab41bba581a2242a00dba560403b72c41342cc19b71819a706a983b694a01068ac1a2113506de44e01a23069c479818312860689bfb2d06411e4235dcafb4b07b23ed2c10689c1a7c06898006f981be7065881bb906ee81b6c06f801bbb069bc5065981b6f065f819a0101b3f061941a22067fc19f7066a819f8a52b41b048cb72d042412301bf001b3306ed81bb7108b08a48bc19ff230067d019f5001be206f8c1b3206ed41bb606da16c06d881770618419f4061d419fb97ca43a041aaf065c81bb806a996c6ea1cc641131001bbf06f801b2e06cbc1bb206ecc182f065c818752775ff065f86cc7174067c5db290e8106cff1f6e9681060dc196e06ed01833060bd04fc067f03067e51c1af533efa54b10b050b41b3606a84196c06aa8006eec1bbc06ca81b2b06ec01b2c06cd01ae1ba85419041bbd001bb906ee81bac06cfc1bae065d42f019f00678c19f2001bb806ee41b2706ca01bab065ac1b294a40c9c019770ac1ac1ee07017f3710862e4069c41a73067f57c848cda8006edc1b7506b981aee101aef001bb7066882067ecf845a019f2135068f41a240019e94e20791ea001b2306c901ba706c957d01973243b98b81ae7067e4006ecc1bb406c881b2306e981966684bc3065fc25ed) (cond (Nat.blt j 12) 0x4d80d841c7a1cd884ee1ced06c1362088c8dcc1ab636306b880073f41cfe065b41cf73310986218048bc7f54c6d02c1001cfa071a41ced073b81ba33b206c90506adc1be806f80cec02e904c1732b41b050ba1b6dce8106ac54b81aaf22b001c65071981ce9073a8187c06dfc1c2c0738e1b694e8106bf41aaf06ab4306b808a46bd4b3ee9d524106ee40073cc1c6206edcaa01bb806ef81be1001cf2073cc1c61071881ce50729818781bb06106fb0025d488100975240432e54a013c021d4d410e306ae81af52076f34f906bac1b2a181c24141bfd070841b330ca8c1bb907cb9d873a041aeb06bb00070ec1c3c072fc1baf06bc0ca5d4681401aea001c39071801ac9f01c7a001ce9070e0fd41cba071e41ca706a0070c0072e8c881af41a1071a81ab200206ff01bb3161001ce5073981c34072e01a783f10cee81ae876ba53a041c746640651e1072881b793801e606df8ba88b9cf40073881c31072d41cb622206a813c8edc1bad17a06ebc1bb0163069fc0073841af5070c01c31072d01cb51a77210097320041abf34bec206bbc19fa069f89fd3c01c36065b41bab06fbc1bae06fcc9ac1ae006c957b46900072fc1c2e070bc1cb206b84025d4d0106b9425d4c601241c7b06fb01bed06dc01bf006fc46e81b721c1bf306ea81caa1f806eb4306c8ae7694e8146f06b809c4006bbc1cae072bc1b645e896b732a045f81a72532a51b058ae946811b006eb00072dc1cb8070981c27072a81cab072c4183d06d80f841ca806fe01ab40729c1c2106db84eff69d5241070841a6e06dbc1c3a0079caf00072d01cb506ba01c23070901ca7072a01cae06cf4bc01b41be5072c41c72070a951a2875b54b049941c360718c1ab506dd81c372ba4613ec069ac1ab6072bcaf8c840072c81cb306b981c21070881ca5072981c38072b01ca7070e41b3b00b9753041baadb97549065d6d52c10e306fe41abe261070c81ab106bd16f0b069ec329cca011f210ba81c7206efc1cab071b01c323cf9c1a6606ec81ae506b9cbf81ae42ff2b9e9fdb8a041be3070f0ca25d7b52c1331001cab072b01c7e071fdeb81ca506cd0b9835f8185064f41bbf06f841a631e71ac00a5315040072a41caa0728c5b4ae4ae9dae94a81069fc1be927a001ca7072a01c7a071edea81ca106cc17d1dae94681064e01be7068f81c771a71b5071900072941ca606fd01c78068e0cf41a7000ba732044f81a6d76ba73a043b2dce012bd070c8032dd9010fadb87549041bb6070f81c71001c7f0728019fb06fb81bef071c81c73070941c79068c81824070cc1c7407285e8c1b28064d549c261d02017a77a8672060c1ea8029d9041060ac01d50d81060dd695ea96a0cbc1c72065430804182a060ac1c25067f431d50e01341aa9066d01a382394aa00ba845041aa600ca84504032a5141064903b72920126e1b806db803e951411f6060ec1b6206e8818e606e8c2a41aa107084706a06984cb41a3412d103d81b2e068c41b3006ad9abc1aac1e00e974380725f692c146106abc8cc3f00071c81c7306f841c6700b9767041ab647c0bb52112506ab43e04b32636d6c1071cc006efc1c620718dabc2ec1ab447a4ff1fd12306aac9b07d0ad81abd001c6e071bc19ea06a881bbd06ef81c61071881bf4062f81a21070881c63772064902836950864100da543041ba206d9018e2062f81bd4e0dacde1690036e95c132bdca975904af01a30784c1aa872a6b9cba8a0432ea5a01125 0x41dec075fdfc01c30122073f81cfa001dbd069f0192d06fb81bf1975dc4b041b6006b9a94b106c1001de7077a01d36074dc1dba076ec1de1075ec196d074e01c707b50bf06872972a06d9419f96710ab06506aa5000a43150419b607a32306fa0273c067941ba0075a81b7e001de5077981d34074d41db8075e41d36066fc1c2a28ae41be9181cfb067e819ec4f072fb9ca53a06e7214e81fdca54907fb215241067981c762be001db3076d01c6997da53a041dac66db294e81066d819bf629731a041a21001dbc076f41d2b074b01daf076c01d62076d81d70074b41c6506f8c2614ca0112c067a8bc819ef2bc067c019f1067fc03b691411a83fec85d43b040076e01db90749c1dab076b01d6c2c19b5067981a65069f819ac0e94419e2403e419b2074e4206dd81c7452f067b538c0076dc1d26076a81dab071801ca2074801ca5066e419fb072cc19af066c94e0d88dd80076d81db7074941da9076a81c3f1ab57706e895e51b8706ee92ac18f2241d39074b01ce5073a445c19b306cd019e8069f019e43dab019aa066c11e819b73adbb69681067e4da81cb10728019ad96d873a040076cc1db40759c1d69b8dca5a065b72968106fd818b273d001db0073fc02950dc106ec83981cbe069c41ce2280290414114f0dca438041a6700ca413041a63fedc419041c7906a980076a81dab075f41d7e074f81c3306ca019bc06c9c19b80669c197e068dc19b7b97ca4b06e5b296c146c066a419a26ee067b019bd072901cbe066825b694e81001da60769c1cf5073d81d79075e81b39074e8192c073dc1c2f071a41b71070a8029d8d41294861b69ce811c1f0506c8819b6cb985490419a2577065f4183c066925b69ce811fc06798197a629851a041cbb1ff066bc0076801cef0689bfb7292410759c1a65001d7e075fc1ced073b81d71075c81d32064901c27062dc1d34074e41be3fca7549041a39068d01b355b42b1001d7c075f41ceb073b01d6f075c01d30064881c256e1066c41b3946e27f0eda73804f00da751069d7712c10e44a4fed754907aff6a281065f81a3306cbcaad6b8500edc75041a7386dc73a05ccb106c1001ce20738c18f906bc41af0301ac0075c81d73073841ce2075941d66073e01d26063e01ce306fed5b81b7fba5c54b041ba7ba5dc4b041b7f0699c036a144107294197506dc41b5ad019a40eda838051816070f019a2327932a41b051e0706ce4021cc98142406cdc8bc1b35feba54904fc8288197206d881a2700dc413041b222c9f96861b714e81201ae706b9ae729ce81060001d67075a01cb6072dc1d3a074ec1d61063b41bf02a415aa81ae506b92e1f10ec1065d9e068a01dffae15241097210804196b06fa01a200658c1afc073a000758c1d64074d819b3074f7fb715241068fc19ec87dc53a054cb106c13b5374065273261531c40b040074f81d3f06dc81cad072b81d31074c81d3806dcc1a61068d91c41c6dcb87549041cb30ab06db01a3437b06cfc1b2806ca4600cba5507f2e95241067e41c29068d9d065872d4c8641ba5c43b05dc40074ac36e94e010738c1b3b06cf80074d81d3706ac81b6a072941ca6074a41d2a072f019a6074c18ec1cea074ac18bc0729c1bbf067b01a7c0b8008754304021d514100a754304029d5141a875409041ab21ada87543906ea1d5241ca87549048f899e1d6a12c1721062fc259502010b65408041aab067ac019509010b052d06a9c18f0062e01aa9065f018ebdca754904197a063ad806cf83f6ea601565cbdba8a056f81ca000cba76041ce406d881bf5071f01d01b2ffdb7549041b3436306c9cc06bc4606fcc1ae206fa803b72101fed854905140037214c1063c819fa96c852a041ca506ae40071bc1cf3073d01ba906f9a1f6d4e81)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x126e06af81c7f4ac4ed001ea807aa41df8079ec1e7c078f01d3197ba52a045901d2b06afc3ca5fd4b054b12a54981abb06aac1aad001ea507a981e390fca86807aff2a28106aa81ab8b97ed5b06a1b54ac1fed5219040079fc1ea0077bc1e72079cc1e330ab0f300ca841040329504100cba47072d0c86415018a006bf81baf281bf80740edca58056901d47071981e41aa006da87dc4b041da1fb7128100fc8450470fe87680403fb2181001e74079d41de3077901e67078a01dfb077954b01c33066c01b01b98e03ae94e01079d81bd4b94ec1a7a53e001e72079cc1de1077881e65077e01e260778c19a1131527081c3e070c41a81d01da006fa41dfe076141cb7078a198c1b01e75001e71079c81de0077841e64079941df70789418b11c1be82301bf2a1d64106f00fcba5041a75062481dfbedbfcab041cb3b97dc5b041aa106ac81aa25ed6c0079b01e6d078fc1e60078801e22072c41e24481d7b7c49c0079ac1e6c076ec1e3e078fc1df1077fc1e6d075e4365cca01075dc8741a6e5f10ec1077fc1ab3001e68079a41be4071f01db7076e01e3b078f01dee079881e6a076e41cf106bf802e5d901774780290854143a542a41b041a3506f941b25070901dee070c41bfd32c3a206ffc1b2047f068dcff8ffd600fedc3041973123434143223341d72075c419a9a87fc4b041896001e620798c1db1077a01e640b106ee41d71075c2e1f296c106e8c0079801db0078cc1e341260c1a6606cf44a1f4f0065e44843fae3714e81074b41d6e06bf43e80078f81c72078c41e320ef071cc1b61075b4346e97f12c1141d2256e074ac0078f16a43dc1d2a06be80078ec03f29141edbfc4b041af056a0749c0078e01da8078ac1e2c12106ba81d2ffca5219041c3f710424100c4103041ae106ba422145a206bb01d23001e34078d41dba076ecaedafc4b041c7498eda5a041de1078d469ae17712c1001e30078c41c640788c1e24076d81db706eb9ae9e981a38071943b6d0e0106bc41a35fc4321904036d5041b87dc4b049dbafc4b045fcecc1dba001e2a078ac1ba6075e41d7a077f41dfe076c01bbd076c41d7b06b81fe01fd57fa06eab2e9506412c1d3706e801aa2341a7f241ba66b700edca4059eb2a150641531078a80369504198edc5a04037151c1068aaa5b10ec1a87c43b04192206fb98d00078841e22075c41dc406590c8c1921372201bed277633a54c10b059c81aac06adc1ab0073b80077fc1e20075b81d6f078841d70074b09ccce41e22001dfe077fc1b7a077c41df20668c19a57ed076a81b75064ebf29506414b53a906fa4436e97dc43a04dec6ba4dc1b041aa7001dfa075a81deeca87319041ab00739d59a1cf706c1432c10b041aa3001df6077dc1d66077a41dea077c01ba9071fc1b7506bb41baa5a85ab06ec01981bae06a9c1d7f001df5077d81de8077a41d7b077dc1b2f3b406a88dd81b6c074881d23001df4077d41b700758c1d640779c1de8075e81a646f9076a01df6065e818f8071f438038438838c3901b752700e732432d0e8cba7549043a03a41b7306acc3a9bf41d20066841b720699419b40748419b50b60a278ae4183300a973704c06dbc192b076a0193f068f01dba875c54b041ab706cac1bf31c206aac1981aa8067072fc1aec001df0077c41d3f075801de3077901dea071e4cb44322064ccbc81cff06ea8025cc901074881ba70ac075cc1c7307200d8764041ae90ac001ded077b81de0077841de7071d81bf106fd0506d901aeaa53c41b0452ed069f81ba4001deb (cond (Nat.blt j 15) 0x41eccd9707ac81e38481d65079d01de007bc01e76076bfb6e90641079d81dad5dbabb6e106412d8c6db85a0563f1072a01da82d38d0a9388007cd41f3607a941f2807ca41f2a117068b41f38078ec52ea38c981e3457953833f07484d817b43001f3407cd41ea307a901f2707ca01ce707ca41ea506fa81ba706ea819765347f707cdc007ccc1f3407a8c1f2607ca03e61da0150407cd41e3898fed5a04a078e418f7078c0b7a4a96d53b05d881a30001f2f07cc01e7e079fc1eb507c901ea044dd8cb0d07aa01e2e539201e6a076d81e6c076941a7207690efea530907b6150641365b614e81071f8007cac1f2c079e81e7b07bf81eff072f81f20079f01be1341da80cdc41d37078c41db2201ee207cb81cafc6d973a054a81e7f06e81fcce81cf0e881cb0075f00074f41efc2fb69506415fd0feda98072ffb6a8100dba9204f954bc007c901f25079cc1e7407aa81ef9079d46074c01e2a076ac192a07c9c1d7a071dbaa150641c9fea8a0765fa96c1fea541904007bfc1f20071ec1d33079b81e6f07bc81ef307a941ef9072c81aa407acc1e700688c1da806ed47a81ba0cba8759044ade98a841a27068a018f206ac01a2a2a206ab0a8c1ab90609c1a2c060a96c41ef42a406ab41ea8072802816f89073a81cbd52d120078b01c35141ba106da41b3106cc81b6b07c853f81e734382fb06dd01b33078d0206cc01b34074f5fd019b737473037606cd41d600019ea06e8e153286c197dc85a04007be81efb079a81eed07a801cad173071e00372e501067981ba406de25d7286c1141b6b6e6067e0272a76c06ffc1b7e07b80007a88b24a001ef607bdc1e6607ba41eea07bc01d7f064d8ef91081c7416f06c52506bf01e7f06bf81cae072c0007bd41ef6079901e6507ba01ee9079ec1ca80799819e206e805dd34ad343dc1e23070b2d53286c176b543a04ea444b20719c1ebb06de7fb72164142c0c8543804007bc01ee307b9018be27c4713fb73e96c13a306dd437150e01078881eb6541ca0b06df710e81873ca1b0418bb0b7310804007ba41eea07af01ebd079bc1ee307bac1d7206dfc01508541079c41ca0072894881e2667a4a74691c1df5635077d81db606ffd1cf2d7e92c16730ac077d8007b981ee707ae41eba079b01e7a07aec1ee8063ac02e5d80106da01bf917fb726241066c4599cf41b63432ca1b041b2e06ca0c8d289193b73e92c1077bc39c1df0001ee107b881c3d078c01e3107ad01eb50799c1a66079d41e32069a018b006bcd606cb01af406bd41b2306c981ee42a606bdd506bd81df7074801d7606bac1e62441cf3c85da4b04e20388021504c13f9077b7ae7ea2c106bdd8f83fadda01fed841906dfb61681422073f51a119c19743afb6c853a04007ae41eba070d41e2807ab01ead07acc1d62070e41e6200a4103041afc073e81ab9b6c732a04a941ae4c7d843a0614b686c147400d8755050fc1da2001eb307ad01ea607a9c1ead074f01b6906e4a7b6ca42a041e3b06bd8007ac41eb2078801e2107a901ea507aac1e22074e919bb6bf92c14a406a83f90c8641078e01af306ac09f43cb21790ec1072c83d0007ab41eae077f01dfd07a801ea107a9c1e61077f81d362704af4b02aa071ad4c94cc1e3606bc41aae27b06ae89e54e49d4007ab01ead070a01e7f07a801e3206bf01ea6074d41b390eb4bc079e7297712c1071ad2e81de106ac52f81c2b078d05992fc1aa806bbc1b6d00eba8404206af81ab10c580007aa41eaa077e41e7c079f41e3d 0x100ecba7072fae868107fb50e908c02e9044146a5c1de007788007fcc1ff40789c1f6207d8c1da607fa1acd8881849b174d580c4361c1f2a07ec464b007f941feb3fa0a2079078dc7eb5b07723ad6c10fdc768041fb8075901dbc060891981d69435fdcb10904007fbd6981a3e07ec41daf075f01dba060801cfd5602cd001fed07fb81e2107cf01f3d07f801fe1066ec1c6e071bc3c16941d26074846b41efc073f41a64073f03b81a2f066f54f84076e5ffd18d19faa1d0641073b8029440c1001fea07cebaa1cc641074f41cf307ec4007fa01f3707eec1fbc077dd4a55d41df5072f01d2707887723a96c1073dc1b3907ebc1ef65e4073b869c396dcb5a041cfa0f307fa8007f9b72fa96c107e9f72fa92c10cb5438054d01db07f4076b8007f841fe207ed01fb506d981b68067941df27af077c15b8fa4696dba4a041cff078c91ded4f286c15bc073d96ebb72d0641001fbd07ef81d3907ec01fb106d881b64066b15a41abd067841dee7ab077b3b6d506417fa4732a356c073cc1a2c001fbb07ef01f2a07eb81faf070ac1d6e07ef41c71070b81c31067f41c320e4070d01c35068c81c37077d01eea073e81a2b17b468073bc1861b86321904183f001fb907ee81f2807ca41fac07eb41f3f075b01f6d07ca81c6f0f5081c2c070bc19fb5b907ef13069ac19b5001fb807ee41d3407c9c1f2807eac1fac07cf81b3d07db01fad07ca419a606cfc19a70ba06ec9207eecffc1f2d0fa3b50b61b2066a01eb7070d82c41c37101ee6074a819be00dc962041f6d0778c036e5dc106dfc406fe060779c1bf91c2a82ec2ac1cf54aa563562001fb507ed81d3107c901f2507ea01fa907cec1b3a07da41fb707c981b3c066902dc03b66141074941af90a8063741ded301c3706ffc1bfe07da81bf3edca419041ee706fd0600875300529819f253e06fdcfc81bf953fedc8419041cf0b7dc85a0614f286c1001fa2b7d853a06db614e810e306994306fc4fb25cf286c1538073a8007be41efa07bedef10801bf64220019f907d991925f2e1681001fa707ea01dbb07de81f7b07cb41f3b07df01fa90a9edc9859041c25601fc1be606ddc19ac073e3663a96c1d98eb5b07663b16c100ea543041c760a300eb5470403b151c14e1eb4321907b10c86412d08057a598dba5a04e90cfeb5419043faea601016901db318032950c1eca541907fb150641dbfecaa04007dd41f7607ca41ba8075f41bf8073906001f7407dd41ee407ca01f7662c0da5328041d3f5bc172073901ab8eba541907b294c641076a81ba406fd1df372ffaac1072fc007dc01ebe07afc1a73071079b81a43fb696016237e100dca90041e75edc54190425d04201a97c54b04007da41f6a075f41eb807ae41eef07cf81eba06b06e9c3fb72a01079a01daf0fedc7804d895d81bb85070779030640607c1e660610620ca532804d8c1890c41f6907cf8007d941f6607ad41eeb07ce81f67069a419c61c03725c41079c88078c8929d3aa079a8d07d9c29980c2076c97f1a001f37076b5388d4f0381db53fe001f6207d8c1cbe07ac41eb207cd41f3606b9c1eb306ba419314ee060ad0d89001f6107d881cbd075d41eb007ac41f3407cd41ee706b981f3607d8c1eb2069941ae8064c018c186e2403661dc100da971041e6d00d976404036e5cc1078ac3fb69e0100edb9405bc14079e4e841e61101f3e6ed07d3c518fd81dad4e84e7060910bf1b614e81001f3907ce81cb507aa01ea907cb01f2d07afc1abe07cb81eaa06b8019286c53a0)) (cond (Nat.blt j 17) 0x428200a28c28a407ce46c8e8873ac213b41df8dcbfe4b0494eb221078843e65b6dce8106ba4eddbc41e7a5eb3b25e27230799b69790ec10788000a2b028ad07fec1ffc0a1fc28a00a2981f351aeedca54904837d975cb4b07ae1d524122f4e60c1dfb0f3541eb10798694ed06c15a90028a70a2a0282d0a2a7b65d5241077dc1de733cd9feb8a0400a29028a507fd028770a1e0287e07cb41e630a0b41e707bd078f178450028a30a2901eb707fc81ff30a1e373aea68107fefaea1d6410028a00a2841ff00a1cc28740a28868bb725d64134485ba0b077c41df0335eba52190403fb2d41079841e700fec868041deb147bae97f92c1dcafe4b0773eea281077b42861002878b87e43b0721f90ec107790283e002fe5b6d0e81078e0e4b0005d403ad5141dcaeb4b052c41ea20d97318042eb65fad6c10778400a1b8286f077a81fbd07ef828610a1881bf307efc1bf5068f57e81b6e2558846272c00a1b81fbc07ef428605340cba838041e3833e078ac00a1ac286c0a0f828600a1b402614d0198cb53a066176d2c16abedb41090400a19828670a0e42868168076c81f3c7e798da43a041db70983208041db5ba832190400a1882863076f81fb107ec828350a0d81fe8072c81df506f9c28370a1901fb3073e01a3006fa41a311640778c0150c4416356770075434041fea07788f9c35d50e010f70a71f9758fd2981fb41a143c13d239072d41a2f07cf81cbd072c44e01cbe7c1ff6197ac1b3f53307df4182d06d804a429154fa0dfc42079e03b81e69076c0ae41db1008d9100283d0a0c0283113f57d57e4bf0799c1e760b500dcb860428242c2075cc4f0c8c1dae4f300283b0a0f01fe10a0f41f69075f01d7d075f98e400a0e8283b076d81fa90a0b4282e072a826195201281e68075cd5e97981e66073981d2d079c8ac81d640b1072ec500dcba6041d7707aa84f53cc600b8655052f81fff07c8520a7074ed1b7c843a0400a0d4283607e901fbb06ee828371376ddb729281076ac1ffc07adc1d7500c87550721fa92c1d7eca5a041d74136068e000a0c41e6407dfcc072c48a080fdca88042075a060758c1dfb14a4b600282e0a0bc1f7d0a0c04c002ea10410f65fe0f796dba5a041f3b075f92cc1d6ecb854190407bc5a97bf57b27a4c2cc00a0a4282a07de01dbc6380772a24695e1072ad5e9d7e24b0074b6df290e810c1df40db732805e074c84a0007dd41f7607ddc183847c47e074a000a094282607fe41fab0a09c1f53881e3e32d0b4068075d81fee07ccc1fed12b854cb1b041d6d46943247a077c81df00028230a0901e3707dc81f7307fd81ff707ea41c7307fe028250f2067c4494282607cec4cc1f81ca20b5eda8759043eee5b696c198fda5a041fb7066071c8407c07d074bc1cf4067c1584309b818bc1b89e5181407cdc1fbe4d2f41ff84270af0a50a6001fff0a0802821101c7b1460a807f9c7001ffe07ffc1d7a078c81ff107fc81ba306e9419ed5aa06bf9281fb01b610a30ad0a4001ffd07ff81d7907fc01ff107e8c1ba207ffc19eb06e9019ec0ff07cac1d6f0672c03f72901071e00372a181072a29532c6c10a3072ac1fe2074d019ea096981afa06cd89d0007fe41ffa078b41f6907fec3071e87c41f43881d32578074b55a8207794182b061ac186807ec41f28001ff807da08801db907ec01f27001ff707fe01feb07fb01a6306cd09 (cond (Nat.blt j 18) 0x1077d7727fa2c10029740a5d428e40a59c29680a3e82976076f81d65076fce6f340cac293c274d97ec5b047c87d07d8dc81cb8dbfca8a054c7297f92c107580b8c3f000a5c029710a38029630a5902924076bcda87ec4b04db87c800a5b8296f0a3d0292200fdcb4044074f94ec1e49076bc500296c0a5b428bc0a4fc29600a3c829200a5b8581c90a0a1ec1d3adb8ec4b041d3d1ee077b8da81cb0101dc8076b43f72da01b9fdc8a054dc50029680a5a4293b0a4f028ee076c81d39076cee5f216c1db8fe4b05497b72152412b7074d0292d0f00029640a59428b40a4dc29380a3e028fa0768c3ac1ecad800a58c29640a2c829360a59402e61c015e907367412707d98292a3a800b85330433fc0fdcb88041ea21800a4fc29600a4c829330a39429611e2332dbaec4b06e1fb12c1ebafc4b0428e80b8079f400a4ec293c0a4b8292f0a387b2e5d6414f8ecb854905ca41dbc077afb29482410c1e79079bc1eafcb5e43b042f8aa400a4d829370a4a4292a0a4e367f2e281079e32ebf92c10bf2a60029330a4d028a20a28c29260a49c28b90a4b428e70a4a029350a2901fbc426ea87549041db0075c41db1075f25d7292c14a107584282aedb7549041e27edcba49041cff07fc81db2076c46ed98549042a41c73079bc7c403b29141063886c01c7007cc4dcd9918b81ee5073fc1cfbb85c43b043c41e6e0a3d1bf3b21d5241079b800a4a8292b0a1e4287a0a3f428fe0a2c029240a1ec1fb322c0a0e01e7c0798428b636207cc0282f0789c392d4b106c1241ee162a762b41b058fc1e2c00db76407b2dd5241077dc28f6101e3a3ea0a0d428be073d13942e14ca0107ca6df294e813670fe077cd5f968d68800a48c29240a1cc28f6075cc28fd07c981eec862b41b059801eed73607bb98d58fc00a3d028f507aec1e3d338071902a01f252736e9db5e43b0400a3fc292007ccc286e0a1bc28f20a3cc28a5060e828f907294287007ea088418fb07cb19ecba549072e948641073ac1df41f90a0b07dc60a0ac1e6f08cd4cac1dfa077d4183c0a2841df907ad41df70028fc0a3f4286c0a3bc28f0060dc28f607e941ebb0a2941ee807ad17881eb6079bc1df6da5ec4b045fa5b710e81ba7c43b041df6077c41df5060e000a3e028f90a19c28eb0a3b028fa078e81e693bcba5ec4b041eb617a07b8cec800a3d828f707ca828650a19828e90a3a8287c0a3c028f807dfc7e01d77732072e96cc1d670ea4fd466edb975907b72e1241edcb54904036ea4010a2c2a1f2d6c11ebedb8749043bc30a1cc1e3c07f9a906d02c13f706d175078dc1d6e6c1981f81eae0a1e01ea707aa41870079841c340a1073eca994bc00a3b828ef0a0f4283e0a38428e20a1d028e3071d0283f072f8700ba7550402ea154107c956981d6b07d881eb7075a82865c9fdb8a041eb7a87e43b076ebf92c123b0028e80a3a41efc0a0dc28380a2ec28bc0a1b828e2071b81f71edba54904f801941d66181ea1079fc28705e80a1acee5e0a39028ab078bfae9d5241863a41b057e428ae060d837218a013ea86cb53a0400a38828e30a2d428b60a2f028e407dad70e80dca418042cc1bfa0a2a437214a01441e7f0a1a41eac7f9079e1dc88070945a86b43b041ead078c13f110627222310dca52805ccf29790ec10028bc0a2f428af0a2c028620a2f84f9ca01af217ad2c1ecafb4b041b01dfd077ec00a2e428ba07bb428ac0a2b4283f1bb07f9c1e2b078c048c30fc101ea713f13b00eba450400a2a9be8572c0139ffad04241077fb697ad2c1078a41e270028a60a29c1d6900b4215053ba5b2d0a810789031488c00a2c41fff 0x15250a5f94dc1ffb0098526052c1395399c8c389b9c260842010a3c41e70078c7b69d52414819b207ef4b00ba7410490e2edcb7490468c29b3081f3b1210a6e01f370a6dc1f3a0029ee0a7bc293d0a4f829e10a78829f0075d028772f007ee5e9c4a9aa11ac4a41c3707cfc29b7ed87549041f3f0a6d40361cd0143996d832a041f36064f01fa307ccdbfdcc6d02c112786cb73a0400a7a029e907ff029370a4e029bb0a6f01f7b075b829390a1c41e693f607afc1db80a2ac1fec07ecd3f81976464063ec1fb1076cc28ed07bf19992b028f7076d829a05da152841dba079a81fa066707adc19bc07ae41ebb071b590be07bc829b00029e70a7a029360a4dc29ba0a6ec1f7a075b42870079f4293d0a69428f600b87320429a30a5f8372dce015033a00a2a01fe907ec13ed1861b29ce81076bd647d079fc1e6607df0f07acc19b807ad41eb7071a550ba07bb829ac0029e30a4c829b60a6dc286c077bc607aa41eb00a6ac2079981e6566707bb41f7b0a1a01eb7241eb50a2d81eb407ac81ab900193943a076b4ca5d02810029e00a7841ff40a4bc29300a6cc1f7307599a9c1c20521076ad807984fb8c065e41fa107b9028ef076b829783c207de81ce1076c41e63481bc193707f901e7a0029bf0a6c829b30a1a01f77069f49077aedd7292c1064d46dc1f3207aac1e6000b73220429a50dcb328041ee60a1841eb0db7ea4b072fa90e81dc8ea4b041eab0a2b03b2d8a0107aa01ea90029b70a6e029260a49c29aa0a6c41d3d07eec293b62ba41a041db50a5c41ea5078e04b018393f90a5f81ea707b801ea91c00a6d429b60a49029250a6a029a90a6bc1d3b0a498283e07ab01da50a1e1bc81fb90658dc9886e747f0a39028ba0768c296d831a40b0402e14d01eca7549044076901f6a0a4d98ae0c681076c0296c07a801e33127060d0fd0297907a881ebb07a93fa9d52410029af0a3f81da0078c8fb4fb01ad5b82977075f829400a6b829af0a3f428fe0a68429a20a6a028ff0a0dcac019aa0e80b1073e41d7c0dba818041ea50a6ac28bc00a8211041f644700b507d983fb2e20107bf50941ea50b107a9ffb1042410029a90a3e0297c0a59829676f20a3fc4842dc1ec30829720a5c41ef4060ed799fb000a6a029a90a3dc28f80a5ec297c0a6881d2e0a0c41ef40e343e06efc282c0a6941be10a4b0183a07d80297007f981ef607bdc00a69c28f60a5e9ae41f7407eac296f07bcc29700029a60a69c28f50a3d829790a5e829a0074b0282f2a80b12a90a80ba07407d94292f07dc81f3e077a81f60101e7d064e019ad07d9c18b20a59028b50a1f0192707be023029631be0029a50a69828f40a3d429780a5e4292b0a4e4297a0a3d81e28481de40b1ea8521904e0bb077a572f654f5e4401e230029a30a69028f20a3cc29760a5dc29290a3d0a941d736e024473b0828b107bd480c292f06ea41e25066076ac89800a68829a30a6901d41ef32c60029a10a68829740a5d429272a30a2bc1ef30a4b41eb806e9c1901e33073908901fa50a8769079f81e4ee81ebd07be02884a0bcc00a68029a10a4d0a8a616e92c1064c43ae90e01098520804607bbc03b6e54106e8800a5ec297c0a3a828eb0a484292fedcb989041b01deb064b01f3b6f90669429387e40a4dc3f3faa1d64107ba08a800a5e029790a3a0296b0a5b028fe0a4b0296d34192a07ce41dfb0a29cb141db70a426a1fa12c10ae076f0ba56dc03fa1141))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x429e60a9a42a6a0a8a828ff3780a0ddfd41a280a8d029a54a80799c1b3207e9b6e3f96c1db8ec5b054c4bcc03f951412f4728541a04f90bd46a418d1c428e60a8a828b90a8bc1ef507a947a18c49e01e610a8e87f400a9c42a720a78029e10a9902a650a7dc2a6b0a8942a660a78828fa37300a8541041df406b07ab829700a2df72615241181a76065ec9b81e3507b81fb85072bc28304a10a2f42a2d0a5f94b1dac1b2b102965078fc28f37ac081e610688428270a6b029f806cb028c00a6f42a610a98828f70a6a828eb4b20a6ec28270a388289f0a7e0f8028f5da5fe4b0400a8fc2a600a3d429645fa1c29a70a09c29a90a09419fe0a5a029a8002a6b0a9b029ba0a6ec2a3e0a8fc28f40a0dc282a0a78429640a5e8296506c9c1fc1b280a2dc29a80a09819fd0a09029a70a69429670a4b97e42961002a6a0a9ac29b90a6e82a3d0a8f81ffd0a7f82a3f077c029bb0a3ccdb19c440a4b4363f0a0d92c028290a0d4286e53c77a4e60a78c2969078c0690296f07ac6da73a04297306cc828240a699b8c2822076b1b9d3a429a50029b80a8ec1ca81000a99c2a680a1ec29b60a6dc2a3a0a8ec2a610a8f028f03690a7a8d8c29e03615390a4f429f0c6da43a041fff0a08400a9942a660a6d029b50a8e02a390a7ac2a3f0a7e42a3a0a6d828ee07becd9d0801e357a20098524041cd60a7b829ed07ff01ffd07ffdec6da42a044a87eb4b06a1fb52c11782e306294ecc18aa0619029ba0a5801e2717b17907ac85b41e32078cc1ef3078bc51770a3a028b7002a600a9841fbc0a1d029af0a6c02a330a8d029e60779429f40a8d429b10779c1c2f362079fc5bc1eaa33a23f4a700eda43071b6a0a8106288b078c01e2c0a5b490a189291dd41c2f0c29b7178541ef00a397b6948641002a3c0a8f428700a6ac29ac0a7882a3133e1bca82b41b06a0acc6c12e01f4feb310904036d5141d85eb3b04187e0a2b028ad002a360a8dc29a60a8a42a2a0a8adda31b694e8116f1a20a6b8adc187e002a340a8d429a40a89c2a280a7a02a290a2f4cd81c3907894036e590100db860041c7bd85eb4b04acc187a0a6a85ac5a483a31f61f90ec14620a2913b428b4002a2f0a8c0297e0a5fc2a220a88c29b50a78c2a240a2e1485cfc3f829a8077d45a76ebb52c1dbaea4b041e7e061c44dc975490725f50ec153c0a0c95dd3a0282f0a4e828af06b9df06ba0287f0a5a01fe4075b91bc2967002a2a0a8ac29790a5e829fd0a7f829b00a89029ff0a5ec28b332c0a28028780a1fcca5cb003fa91410a0b4ded1bdd8361790ec1729c6d852a041fe0002a260a89c1fa20a0e829750a5d829f90a7e81dab0a6e82977076b41bf54dec81d266fa441ea73291c1efd0a0a836ed07199efc1a6e1e356998ba53a0449c00a8902a250a5cc29740a7dc29aa0a6e00261cd0107fbc7801fe27bc4f60f20dca838065aea0e81079805dc1ea4079ada079b000a8802a210a5bc29700a7cc29a60a6d01da698ba43a0419b11bc07a88807fac1fbe4f20ee0a5d41e3e0a4b81e69077c029b7dbfea8a041bc5078a81fe932ba41a076fa9ce810db32080400a7b419714720b93208041ff70029f80a7e429680a7ac297e0a6b1afc1c38ea83219041a3f078d9dd81e610029f60a7dc29e90a5f029aa07d0799c20a6801fb5121068f83a1dd400a7d429640a594bddc9439028f40a6c829b30a5ad58c39c48c6a46a000a7d029f50a58c29640a79c29e80a6a029e9075e829650a1f4bd81bdb981de8524 (cond (Nat.blt j 21) 0x1001ee935ad8f002a370aae82abb0a5c0186697ba42a0568c296a082a703828f267b002ae50ab982a340a8d42ab80aae42a790a5b96e029be0a9ec28ec23b0a3a54f8196807afc1efd0a3b41f2907abd4a400ab902ae50a3e02a330a8d02ab70aae02a6a0a9e02a350a5b41f7a3e600ba94604addba82a6600eba43041aa807ac829a57ff3c1f6307c801d7307ab8187a341f61196b96d46c55802a7807b988e3b710864153a07aec307cb2e5f10ac10a39d5f428e40a59019630a3a01ef807aa81f240a7e800aafc2ae00a8b82a2f0aac82ab30a9942ab90a9cc2a300a5a0f841f2107c901f22b9fea8a05bb42d828e24305247f50b77bf0c1f22002abd0aaf82a2d0aac02ab10a98c2ab70a9c429663bf0a99c2a6607c841ebeb6d852a05aa8407bfae7fb5281063fc18be0a6e820aaf81efb07bb87848c4cf82a714ba002aba0aaec2a6e5381760c00aae42aba0a8a42aac0aab42a6d46d07c912d88bc1ebf0a9bd2e000aae02ab90a8a02aab0aab02a6c3ba07bec5c3617b12c133a4b60a9b48b48f93e90a428bb0b04fd002ab60aadc2a250a8982aa90aaa82ab00aaac293f00dc98504cc01f330aae06905c42a3e6a307be400aad02ab50a8902aa70aaa02a683b60759029f900dcb67040372d1c10a6cc1eb8101e77079e15b418b50fb87680418f5b8fed4a0400aabc2ab00a7f829ff0aa882aa30a8d41f200a9fc60aac83082a6d064b58c018f30a8e41bc18a1064d829828e8002aae0aabc29fd0a7f82aa10aa882aa8078d029373b07aa0c1ea0063c82866062c490a8dc2a320a6b429eb0be0a6e000aab42aae0aa802aa10a9841cb20a4a999c3063c72e3b52c1062c02a6a002aab0a7ec2a7e0a9fc29343ad062b81929142a694bd0a3e4292a56878292f002aaa0aaac29fa0a9f42a7e0aa902a3e3790a4cceb00261d581379db98549057e59e42a31063b02860062ac1926b97d43b0428610a9952e428f5b96d43b0558c29235429256400aa942aa60a2e429f40a7d42a780a9e42a2b0a9fc2a390aa9c292e3a7542a2d0aaa029bd0a8bc28640a8bbb6e616410a1c019bd0a0f0283d1b307bb81ab50a0f8df8a8cf2786ab081ff00a5e96b0ca81a251f007fd88ccc8400aa8c2aa40a2dc29f20a7cc2a760a9dc2a290aa94e94806ec0707c8829a3141f240aaa0e98183b10c9c1de607cd459828a7326061ad2881eab07c9448cbfc1de87feeca52190403fb294107bf42a7122816b3f3002aa03a21ba1a31a407e8c69429af07fc86a400a9fc2aa00a2cc29ee0a7bc2a720a9cc2a330a9d02aa16b567b171206b41b2c0a9dc2a3d1af1f42a507bec1db80fdca98042a66064c0798bec1de310bf81cb7320064b8286c1e21f03f0002a7d0a9f829ed0a9c02a710a9c98b829a30660610a18c1f2f063986dc29f6002a7c0a9f429ec0a9bc2a700a8c02a710a9f8292537e072841e6d06a072881ac1fee07394be4be803ad50c12fb2fc2fd2fe063911e81fec0778050a1e01efe06a98362c0a684bd829f4db5fe4b05e0a3846d0fb0fd01ad4dc28ee2400a9e42a7a0a9b02a6d0a7fc2a6e37b07be0297907fa05afb72e16410a9c02a361ed52e27e6320a98088828663ea1ea002a770a9e02a6a0a9ac2a2b379078f01e3d07aa94c81eb51ed6360a6989f41e661320a8fcfa488800a9d82a77 0x10a5dc2ab20acd82b370a7b01fe407f981fe50a0e82ab90a9c82a730abec286707dbc28291a60acac28307e70a1b428fb0a7a028371ab1a90a0d42a360a0d028320a0cc00acd42b362b92324e80a1f25d6d0ec10bd002b600ad842aaf0accc2b340ab982b3a0ad8829e93210aba82ae90bc0a3e0296f0a1e818a1063fc28fa0a5b41fed2c28340a5e4507f8c2a7e06cb8ddb5ea4b042a6e3244ff0ac9c37210e017ed082a6c0a1fc28a00a28418b3010fc28b443d0a1d0287c0a2bc287b0a1e400acf02b2f0acc10f82af937a0a5d82aff0abe81939873ba0b065f2d0e81064d4365cc2013a34390a2ac00ace02b390acac2b2c0aaf82b320acb429e143a00dcb96042a3d0a9c82b3a0a9d072f80ab85af82ae00b30a6f828f00a59818780a6b429a56bf00ea8450429ab0a6802aaf07ed3617a92c1db8ea4b0429a60a5ecfbb1f6e168112d852ba1b0400acc42b320aa802aa10ac902b250ac9829ba4336232200a7f02aaa07ebc29b20a8d829780a6d02a2a0aa9c2a2b0abbdafc39818e8061c82a6f0a6dc2a6d0a5e42a2d0a3a800acc02b310a5902a7f0aa802b230ac902ae443200dba9404297f00db945041dbf06fe860a3b0186f0a8990db9ea4b04cb429fa0a4e41f6e0a9a42ab7629740a0429f70cb62080429acb6d752a0429ad0a6c000a4f42a780a9e50ac292b0a507da83fb6d60100fedb40433ad002b270a9d42a760abe41eac5f406cdc28e50a3c800ac942b260a9d02a750abe02aab0aae41eab4272028f10a3917c57e018356a607e0aaec2a240ab8d7f44d42a36101f76076d81fa56760730a7fc207ff029fb0ba002a730a9d02af70a79c28ef63ab9da73a042922002b220ac8c2a710a9c82af50abd82aa80aad82a730a6ad0901ee807d801eee209e01fa157b07bf030a79428ed06baa5b29ce81076e81f2207baddec1f650a8ed6847c5dfc2877002af30abd029a907bf429f607cb47c0293107c841ef407ba81f64b97da4b0429fb002afe0abfc2a6d0a9b82af10abc82aa40abe02ab20a69d081f941d3e6deec28bf0aaf0815107cf01eea101f7d081f3207d8dcf81f2a5736e307fed7c52982aa70a7f41f620a7d01eff06ae400abf42afe0a9b02a6d0abc02af10aac429a6082aa75f00aacc1efa27357507ca95d81efe07bdc1f610a4b829f907b9c00a4a0191ac400abec2afc0a9a82a6b0abc02a6c441f79178002afa0abec2a690a9a82aed0abb82aa00abd029a33fc07dac1dab07de81879067e41a0296807bdc2bee3290e810a7bc29f83f4060a76a0c86410a5d42aa1062c828b0002af70abe02a660a99c2aea0abac2a7d0abc42a680a6801fad3f94b207b9c18341c1f68076a01f7706b8418760650f973280430aa802a7f97fed5a0428ad6e607ec019390a5c81ac00abd02af50a98c2a640ab9c2ae80abb81e7a0a5f4fd818240a7b429f30a3ed8a7697b52c1123064dc207eb81da60a2ac2a7700296f068002af10abc82a600ab902ae50a9dc2aeb0aa94297a3f3101f2f07af4707dc0b07ccc1f36731081f350a9e96f55bc8002af00abc42a600ab8c2ae40aa92db550a81202af206b801f224ec26507bd42aa54ee002aee0abbc2a3d0a8f82ae10ab882a740aa88fc01eb47fea87d84b0418f00a9dc1931066b003b6114107cb81f2f001d7b581eb7002aea0abac2a390a8e82abd0aaf82a700ab902a7e0a5ccfb01f690a7a82a2f07ad8407cb01f2f72a0c1f2e0a9cd6f46e42aa0260dcaea4b04b)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1002be10af8829f50acc02b310aed02bb50ad9c1ce64b00acc828774e30690a5881db3071a41fa3764067071a81da607cc01bf298a543a0402950c810ae902be20a6ad2bc1a770769580a0c080c29f40add82820072ac1e700ae8c1c3c07ad81bf107afc1e7837c076a070a8f2db6a0e814b93bd002bbd0aef829f10acb02b2d0adc52fc194293e07195d8018c4e8bb12dcef03081ceb07af41bef070b81eb4071d01df10029f0073a5dd4283f2c00aeec2bbc0aca82b2b0aeb82bb04bd0630a4f01c6373e0aaec2a2276c42006fd81c72077bc1eb206fb41ca4378c6da83a060ca946c1002bb80aee429ec0ac9c2b280aeac2bac0aeb42a614ba0600a4e41c6073b07b89eed54109041b6d069b81ba10adb850aadc29fe768c9da86a07263552c1c6d543a042b660abc4296f06fbc1ce20a5b41c6b06e8c1efe06ea81ba9002bb40ac882b236c2934070edcd85edcba59042b7606fb42bb8eb5410904b8772bad6c107ba400aebc2bb00a78c2afe0abfc2ba20ae8c2bb10ac802a385c2930070ddcc81eb9541c380a0c02bb40a0c828310aeb92c82bb506df428e3071982969341ef90a59d306e901bb006ec41ee80aafb72bf96c1fe5410906a1f952c1db8e54b0772b952c1dbea86a041b720a1e8287807ed800aea02ba90a6f02af70abe02b7b0adf02b3c0adf41f2e0a8c52a900a4a41c3072b07ac81f6c7a3ecb9859052a81fe5070f908819f8102b3e07fa01b7807dcd0f01ba806ca41a6d07b801a76079801fa8078f42b3cedca759041fa0732a50b041fe9079f02941bb707dbc1b7a06dec00ae902ba50abcc2af40addc2b780aca82b380a0e8c0a4941c2c7272b6ebb16c112007bb41db73e807fb41e7a190e41bb506c981ea3078f0d810b7b150864106dc20e950a8176e07dcadb2a0e8142beca87590400adf82b7f0abb42aee0adc42b321828ff07099c841ea8ec54109041b7206ddc1aff329841a041f67002b7c0a3dc2aea0abac2b6e0adbc28310c28fc075b41c2307cf5bf81ea5075bc1f2d07ca42b7107ca831950e01339002b790ade828f50a6b42ae80aba42b6c0adb42aff07fa42b730acb41e7d0a888282f0759d1ed2c80150c5410a3e0259506010b65418042836426541a059b01fe707cd81f370075420041db1079f41e7e0a3cc1ea007c881ea206f07be0e07ce01f39477202afe0a3d829330abf4296007ee029c1f75073a41fb208d0a2b818b50a085f07efc1fb307ef800adcc2b740a69c2b660ad9c2af90ac9d1d429a80a7b42b2a0fedb78041fb3201a81dc1f3e0a2b018b3432a41b041fa507ecc2861b6dca4a0428644b9b98ea5b041fb21b70a2b82b726cf802d214b286c1002b6d0adb82abc0aaf42b600ad842af30ac842b620a7d91bd980187d23c63107ccc2a7c07eac036ea18107fa81feb102b2307eb43fb6d2010630ac841f370a2942929062b3297692c123a0a0c178c1f3e0acc81f645e21b207ccc283a07cd01f6b0a9981fae002b690ada82ab80acf02b3d0abbc2afd07ea01fb30828a3062a9784282f0a59c2b3107cd06c41f31002ab70aae0296a0e4002b670ada0297b0aad82ab70ace82b3b0abb41d3546907ee01d24609d82afe4610968829690e3002b660ad9c2ab50aad82b390ace91a16e52bc2a3c0a8f836790a4c838829250a5d58e48d42abc0ac90207e902a660aa8560aa8c00c2b22002b640ad942ab30aad02b370ace02aea0a7b51981da4341fe30a99056366372330d9d588420ac846f02b220a5ac2aba0a5982973002b63 0x10b1802c610aebc2bb00b0cc2c340b1882ae95620e80a7841ce87e307da42bfd0600af0aff82c24063f41cad2c29f80a7e870b0a00321d0c10b0989dc7e54b040372d5410a8a41fa4732c51b041c6296dc73a0418f50a6b470a6b000b0ec2ba90aea82c2d0b0b838829bb07389ef41f6407fa3723952c10b0882822ebaf54b0429a70a69800b0e02ba60ae9c2c2a0b0ac2fc29b8072fdee82bfe0a8941b81b66002c360b0dc2ba50ae982c290b0a82c300be0a6dc1cbe7b907cfc2c34071b02c33ba7e54b042bfe0aff4dc82bfc86cb43a041ac1b63002c330b0d02a670ae882ba30bb0a6d01cbb7b607df82bfea51b50b0428b30afec2bf40afe82bf9002c310b0c82ba00ae842c240b0942c2b07ed82aba0a39c1fb80b90a6c81cb97b407ce81fe307fb02dc1e3e0afc82bef0ad802bee0afa428b40a2cc2935ca7e54b041e3e0a5ac29e8082bea07e941f680ac8c2bf80a3fc293a07e981faa07adc1fa907ea000b0bc2c300adf82b7f0b0882c230b0a42dc29b0072ddec81f38070fc2c2d7780afa828fe0a606288283c0a4801eb40a48b21f952c1ea7f54b042bf50a4dc00b0b02c2d0adec2b7c0affc2c2007ec42c210aad428e207ecd4b82d029ad077f81cb47af0b20acb02a730650780ae941d79070f10063a42965066ac2078982bed5a60acedba41ce807d8019c1ce90aa801cf20a7941e3a0aca02b68002c2c0ade82b7b0aff82bff0aad02cc29ac072cdeb81f3507dd41c200b0009732605b9c1f3e081bbc0ad9c1c330acd000b0a82b780ade42bfc0aff42ab252b0b10a6a81cb17ac1f70ad947e01bff079c829e20640a9f400b0a02c290addc2b780afec2bfc0aeb82bfd077d94a82c029a9072c1eac2b81df800741000419114bd0788450ac9c2a6e0600ae8325f552c1070d8a0a9f0325c4201066902a7a0097314042a727c1be1070d82a70073b400b08c2c240adcc2bf60afdc2ba90afe028a10a28a5f2d52811372f952c107060ed81b3006c981a43a2632d0e81065c4ef41bbd070c829ec002bff0b0802a330adb82b6f0afc82bf306ce829c29a00729de881f2807ca41fad0a28028a20708d1070bc80acf41bb1075cbae54b076eb952c1066d42b2c0afb428f55a006ffdda90428106cf01b75ba4c51b0402e905413e007d865f715281002bf80afe42b680a6ac196507be01969070a81bb50a79000afdc2bf80a8ac2b660ad9c2bea0afac2bf107df02bec0ada028ad07df81fc2978071fdde81f2007c841deb07ea41fa507ec81f41ca007bb900a1d4b0a1e0287a0a1e41bfb242bb8078942b26077ec1b42baf07bdc02e10c8107bd0372d0e010aebd0ac1df407cb41e200aef4021501810a3f80214414107db76fa9528142c0db410806d3214681002bef0afc02be20af8c1b2a0afc53c41df80788c1dfb07ce82bbf0a39c1eedfeca519041bf706bc01f33077c42960077e000afb42bee0acf02b3d0af802be10750a5b81c757700730aea82bab0aebbae1d0641874b51b07b72d46410aec42bb20aecc2bb5feba519041e2007b9c2937078881ee90a4e01e24002be80afa42b370ace02bbb0aef01f6d0aef41f6f4ea0700a5a41c7076b076f01b82ae80a8bc2b61077f01de20aea4325d0201070b02af60728f61f952c10728c1cac077d02b22081ee4072bc1c2e0a8c81e26002be50af982b340acd42bb80aee42bbf0a1ec1b42966071b5da01f7707e801ac2ae30abc01ca4002be40af942b330acd02bb70aee13981b02965071b1d9c1a82a3e0adec282506ea41e7506ec2e5f54ec1076844c42ba147907ae82aee07b841ee3072b01c2b076b01e230a9802a2f0a98bb61d0641) (cond (Nat.blt j 25) 0x1079b828275a21280a8851801d28079cc182307ea428321264c196807aeb5d8c86410a8cc28f50ac881cf0073c81f76ed73219042b7d00d753004e0fed53807b55086410828b90adec28610afd02ba50a3b01bb3075842c78073e01e7507aa41e760798800b1e82c7b0aab82be90afa82c6d0b1b82c200a3a82a2d0b1bc293057c1220a7ec1d227fd07e8c282c120341eb40a8b828ed0a3c01ceb4af07dc428f80a3e480a3e82c310c2c24078fe5d72c6c107ab41d300a5c42c3e101cfe0a3e81cff1829e20748000b1e02c790aab02be70afa02c6b0b1b02a2b07ff4292e07ffc48029f907481fec1fa10a0a83f8b07acadd8c86410a8ac1ce94ac07db82c3d07fa01cba1028f80a5ec28f9cba741904296e07aa82c370ae942c2e0670b0c41f2c07fac1fae63b742a042c3d07bd8297f07fac1a41efc0a5a000b1d02c750af8c2be40b19c2a2707fe83f029f5073f1fdc3e8707ab82a280a39c1ce54a907dac2c310b0c82c350aa073c42ac2c710b0ec1ee70b0f02c3d002c730b1d02be20af8c2c660b19c2a2607fe02c270a4a41ffa0fb0a7d01cfb7f60a0943e460a89c1ce507da82838073882ba20c1f2a082c2907ca41fe307cb41e6e07cbc00b1c82c730af842be20b1942c660afe02a250a4a03e81e640a0d050a39428bc079b81efe074f000b1c42c720af802be10b1902a245730f90a7c81cf97f407de8407aac2a250738c1ce40adc3b69d064107c8c286f0b09fb29d06410b09c00b1b82c6f0aef42bbe0b1842c620afd028be0b1a02c220b18c1f720abdc29245700f60a7bc1cf67f107ddc1f7807de81ffc07df03d028e00ae0b0d01fa8075f81fbf072c41fa9072a41c6f06c943fb552010e20adb01e33073b470a0c8283306fbc1c6f0a2ac2b7c0a3ac28ec1428ac0e30b09428b707fb1e06fc01fed00eca5507b14c8641081c7b06dc81f625210a9a428360a0cc1be24c38828772c2c330b099e0afbc283a0a88c283c06e9c00b1a82c6b0aee42bba0b0f83c829eb073c9fb41f200b0901f41fb707da02c3207da9d06ee828390a0ec00b1a42c6a0aee02bb90b0f02c3d0b18c1fee0aff42af20a3fc1ff056b0f10a7a81cf17ec07dcc1ffb07fdc28240ef0b08028aa0affc28350e0081eff07ee41fa107efc1bf20b0c42862078fc1dbe0a2d110a18c1f220a2b4283207d9c28330ad9c2ba3002c680b1a42bb70aee02c3b0b0f02c620abc43c029e9073c1fac1f720ee071e01f3f0a1d418a807c8428690a2b02c6607bec28620a9e428320ad901c3e6e007ee028ad0aff41c7a070f400b19c2c680aed82bb70b0e82c3b0afb42c6107dac2af00a3f55a43bc29e8073bdfa81f7007dc41ff907dcc1f750ed0a2e01e240600054103041bfc102ae00aff428a7070ac1ef7070c81e240b0906d0025d09010a98c2b70070b1c882a64071d41b6c07de41bf80acec207be01ba10afa429fd002c650aecc2bb40b0dc2c380abb55983b029e5073b1f9c2ae10ae802ae30ad801fc29fd0aae000b18c2c640a9dc2bb20aecc2c360b0dc2bf70b0e02aec0eb0a7901ceb7e607db01f6d0a28980a3853441c731028e40a39828e50719c20a7f41c6c0a7ec293b06707eb4297c070e02977071942b720b90afec1c2c5029320aff82e818b60a1c0293407ba029365970b0ac296d002c620b18c2c350b0d81b7d0b0f01fe70b1902aeb07fa55901e6606fd01941982939067e82c320a4ebb2bd52c106e802be507e9829f90a6cc293b07e9c1fa907ea00 0x1002ca00b2842bef0afc02c730b1d02c260b1e82a330a0942c340b1d42936)))))

theorem ok : empty (outer blk 26 620 27 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 620 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
