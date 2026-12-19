import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4: CC8 linear-resolution certificate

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,false),(2493,false)],[(1418,false)],[(3021,false)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x116e00421010580a7284bc706b1641a81ab1ac1ad1af0885401b8178008740504c661c2810987418042b97da74109041a9716c060686e46b46b001b317d07b12813f0a90087401045a9a329870a0459da0a416e0a60a5006c04cc5c029c1bc1d82a6dd084241006b46b83dc5e05e45b86bc4d44d84dc3e43e84fc2f84a04f83ac4f43b2a5b5d6c117cb96d75b042c4212112212312412a1ba127128129006a86ac3d05d45d85ac6b04c84cc4d03d83dc2c83b6e52010fedb98042c4036e9cc11a194ba83a058da832090401a516e0ee12816f1651b012a12b004310104010c8041782a82adc134136137a854209041fc1c1412d1711741751761783c32550e01319540a0432e4c601b9d853a0441770869c590588d1761361a30327b5d681180cbfedaa044d04c82e9d0a0117ee742109045cc1b00176177137178170fed7409047a85d74b0401731740f713417506bb95d74b0418c912dfda7409041ac4e36a1d024117ac9eda8a04016e16f13913a1700f60f70f80ba0bb0e200cba86041e45c76e9d024117283a742a075d084241b85d74b072175d2c11700a11721710059c5a04c44c84cc4d05a44d43bc3c03c43e03dc2982ac5bee1b5d6c1005945982bc3a44c04c449859c3ac3b03b5d0ee0ef0b10b2db9e75b04036ea4013036e9d6010b90680bbba8740904261d0e0119e0f50f40f20bb64ca83a050f1942810bd0edc648045b31b6dd681003f051c9a85b74b06dd0c42410048848c2b839570bb005410504015081410085402043195020100543100419508601243ac2e9d0e0195ba74a0439f9d0c4241329540a043b0324c8601d85e74b0727614e81004a84ac2b83ac02a1d5010e4a74210904390261d0a01122fa87409043803961d2e82c10db87680401231240e412507d69b07a703b01e429832e9da01004881ac2943b03b43884b429c2a02a42a82ac1b41b80372e5410edc948043b725a0112e00cb962065b2dd6810ec1290a800ba703065b2e96811290edba98076ea14241dba54090432ea12010cba8380402a1504100a8323042a36e8c82410a694cba3a04250c8601003bc3c01cc2e82ec2c03ec2a61da01073074641d41d802a615c10760776f725942416dc7aa54c8241181fc2836a150241dc85409041e03b214e010cb9538042c000e60e70b0402c42c829c3c82cc1ac3a02d01b81bc1c01e02d0c8601076dcb4309042ea592010ec96480570eadb8650904507107006f0a6cbeda9a07b3f6a6810fecb480400610e90ad96b875a041a038432ea1a010cb864806a190c241002e02e400001bc16c28828c1e02e5d098753805d79f060009873404260c8601659873a04194c8601a75320906dd4c8241a8532090520cba9680432e9d601da9650907b6e9c241c9dba8a07eea14241ba8320906ea15024171b64310c86015c50b5edfba9a065b6dd6810ed96480400630feda98043fb712013b136a0e81001f81fc00001fc1068069782a42e61da01009875404261d520109872180401cc84810087325040372e8c1dcba7090403b6e941064eda8509072e76a2c10640cb96480419d9261ce8106806432180403194d0175432090426150e01fa854090480db853806152e82c185ba74a07fb6e8241eda7409041871b69d6810003b6e141edbfa8b04181d7c000000bf0432a18e010eda86807618c8241fda85090727b61a81ecbfdab043fb2520101864000017c1000008f04000027c1009876404261952014a1ae9d68196ba75a043b6e1a010cb9638043b2e5a010fcb968043b6e5a014d8e61ca81b9da75a0500c63218072fb6a281feda709043fb71a01cbfed8a071b614e81ed85409040000000f04000007c1303261da0100ba87607f6e9c241dcb87090432e14e01db854090727b6e281ecfdb8a043fb25a0100000033c100dcb7307b72dc241fedb709043fb72601 0x403b72cc100edcb507b72e624112e2251a81a926b0f006508e1ef1f02bb2f91f100ba8bac8d09b8ad4ad8aacbb09c49c87889cc9d08d88df7279d6c1dceba9a07727aa2c100dca94041a403aa1d41ea8320907aa1d0241edca70907a9c842411ed1bb00cba7304029d09412af1b026f16027027327100af8afcaa0988aa4aa89fcba83661da0126326426526626706c0dc9628043f725a0100dc962049ac1909b09b84809bc4e86a44b367aea28100ecba7072a39d6c11c6dbb72e8241dcbfeab07aa3dd6c1dcbea8b0432e1da012b81ae26b1ac1ab007ecaf48f7ae9d02411b6feba7090403ae9d4122116296a742a04ae3add082412b213685cb74a06e179d2c10dc85380773fae28100a9caa09c47c48ac9c89cc9a0acc9d09d48b48b88bc5fc8c08c47cc7d1a6c3e32f6a0e8117a0d932180432cc860106500d953404cae1c28132ba70a07b72e1e41edcba7904a946aeea39d6c1a86b75b043faea6010da863807ae3dd6c1632870b042b65b6a0e810fed9680767add681d9eb83a07fadd0241832b70b044e89f88a05e089c37259201224223009c86ec7d48f08f48c89f4261c82011f81681f91fa1bc1bd4c029c814100a8703060ca9c2c1874a70b042f45995160597602bc2c1900ca83404328c8601145b490642d806f17200dba9207276e8e811e8a32b70b049d802672301ea2312271ec1ed0a096ca83a0459c1e6532a0e81076175854a70b047dc7e002631e622d22e1e81e91ea1eb1ec16500c963407276a0e8196ba83a041fc7bc7d07c07cc7c4023e23f2281a81e222922a1ff26a2601e409875080479079401cc84011e51e600a740104184021d4041329850a042902e4c860112c0f900b95340403254d01cb9d75b041e01e72a35d6c12c4f2ea35d6c1181b01b4c071da731090421be2222271e22252261e31e41e60781e707b07307c121008c87ec6d47f07c86dc6e03945dc21e31e51e60720e4120008c08c47e87ec7f07f48c87f86e06e46e87861929cec116e1762370ea008bc7e06c87e47e88e86d06d46d86dc6e05e85ec0372e5c112f1302221fd1b913913b13c96cba3a044f01804f5e1e000854050478001740e70e8084b44b84bc7e88d44c0022a1ad1f41f51af1b01b11b21b31751760630ffc9da75a07276dd68100c96360419091f653ba72a060ee9ca811b40fdb96807276d4e81c9db83a046cb6ff9d6811be1b2fe74329046cc3d06d001fe1ff1e91ea1bf2201a61a71a816a16b12417422d1751f917e177c6da83a076a39d6c1007ec7f07947f485154c0194c1810065404059661c281085ec5845b03f801f71f81611e21e31b822317c17f1a01a11631640ff00dcba7043fdb128740190c0811310691a61a41331341a31ba07106a137504d84e001be13e1bf2200f50f72240f45c032a58810f796ca75a043dc015041c100a540204c99502814c6ff729d02411fb0bc0963218045e43cc7f25a9d0e810f30f4d74310906e975d2c1007a47a84cc5b46d06d46a87d45b87ac5bc5c05c43845c85cc4d44d803726141c96d75b04900cba94045d40372e9411731aa00da875041801d49da72109042f431781771750ff174b4ca83a044804857123124125006ac68a1529cac106d0af077006fc7806a44a458c6807ac784594598032ea4010f80edca980772a14241405c0010c80c100432050431950e01) (cond (Nat.blt j 3) 0x4e88ef8efc7f0e3e400edb75043e7b5d90a41c96da3b0725368ec13499c325086010610f4e76320905edb9e76b049b87fdc42a94ba72a04c3fe3b00fdb948043cc1b803f6e941dbfed8a044e04e76a3dd6c125328b010a90acfd0eb8fd4fd8fad0d8fdc3a04d0fe0dd4ec87bd513a3f95cfec9a07e49ac2925ae9ce8123dd763209072e75dac1581b03b2e52010fcb9480656e9ce810e912f1301311f12453a52ac420229d86e75b04bc4d863a06a18c824101081084fa8f84fb4fb8fe8fe4036a14c1a86d75b0480ba863804ef4300e80ef4bd0d8c2d03b03e58ca142c11a300db85307276a1a81eda870904a80ee3b63dd6c100fd8fdcf80de8f84f89088f8c2d0f903c0d84df4df8dfce80d88d8f69d50241079365c9da76a072e769ec10f10b80b50cb9548041d656e1ce812253e207096cb83a041c403ef3f03ba0ad2ee0620b11e422300fb8fbcee0ce0dc8ee8fe8eecfc0ef03a0dd8de82f032ea52011cbd4fc4180bf4500cba8404cc839c3a43a8ccc19321b5d6c12a60ec864804fc8fccec803ea36d3aa36f0e31b7dba852904181f00f9cfa0ec4dacec8eccea0ed03c4fa4ed4db4cc8dbcdc0dc4ccccd0cf4cf802ea14c133f0b70b80f70e50b90ba1fa00b7655045a76e39d6c1c9db76a0652a18e81c9db86a076dc84241863b72b0403be3bf3a83283623a93aa37f3ea3ab3ac1a20b83662b61a336736832a32b2bf1b20dc9548048809ec198fb4884afc032e508194c873a0652e1ce814cd982a02a4b80baa5329ce8100b75010403729cc100da8710492befedb50904f80f932a36d6c194cb73a045c3edcc424132bed8fb7b04bdc2b02b82bc3b6192010b086db75a0403af33237937a36f3340a83363373382fa2fb2bd00a83210402a149410cba8280426148601178d7521090403a83a937232c3733743b43753760a233016d3313322f42f594ba73a04029cc4c100a7315045d3728c424100a7211072e369ec194cb83a076e0c82412c5dba210904ce4dc0dba196e8ac1a752109041ec037c37d36632036936a2e723bc8dba7a05c0edc86805e865ca3b0403783793623633643393a436536632013d3213222e42e50ab0ad2f80645438dcc6e82c1832ba0b04f3650c19cba02cdb0e495cb83a04037437533e2f833f3353a036107e3622fa2bf0660a500b8530041c819c1a069c039d9541dcbe75b058cae82c1dcbe76b06532d4e810cb6318041d4037250810b80630b9d9ea86a042e6a18c42410cb86380403692ec3333742b32efea7540904adf72fa9ec12e572dce8100d90d94cb8ba0cbccc0cc4261d8e01331098751804ab4ba8bacbb0ad8985d68c8681a75310904ac29d8c8241eda3209042594c6010953218045c219768ec195cba3a065b61ce810fed86807ae8c8241d8eba7a0403353362ff27f2b93203212f63613223232bb2a02bd22d0fa2be2bf2a12a22e100ba87106e9c84241ba73109048e02cc5cccf432e1520128aa802a14d41008653304180eb753109079d4c4241f753109045802c04c42bc2ca536a0e810b03c3fb652010b1d9eb86a0403283292f22ac2f32f52f60987528049b61969cac1865a73b061929cac109652180402594d01269b752109079d484241134b86e75b061b2dd681b863209043721920194c863a0773aea2810fdc948041ac1c802f82f926227c2e32e42b93240987658048a89f09f49889fc8aca80a8499499899c9a35d4c8241e75320907dd4c824126622a0053203054c9d02c100a7655042614c6010052101041fc00000fc1 (cond (Nat.blt j 4) 0x41f58861c2c1365b2d4a8100b5425043658860196cb53a04dd96e75b04e944849a02a01d499c250c4201079643851b04056f4f253953a52f57a4f42684f54f64f74f84ba4bb4713b257e47037d1b82802dd49410bc0b74721e457a5781e507d521740b07b6dd0241071338550c802d4c94132700dcb530426150a014fd00b5435051e03da5b2d5281343d805664e95315265714eb23f2f64ed07225f46a2982655281bca85db2b04056452d4ad4e752e52f5244ea2f44eb4ec4ed4af4b00e40e90ea0ec0965418043b43b83883c42a83c8b972e39d6c12e670e955c518c807c1a91e11ab00b832307fb6cca41754db3b04cacbec2b402dc80c15ffb6c82413ea0f6cac14fe014e94ed4912f94993ed49c9914a13813853883bdbd75432905b1750f0326ba8f75b07b6fdd6c10ca8648041c032990e012c3b590e0164db52a059369ca810d3d6a36dd68117256007b5c6a005314b44fc4f14b64b8edaf75b054a7b6bedec164da52a047521a70b041d868c052c4f74b3edfba6a07b7edda81a64b72b07edc842410149949d3c12a93c53c939d4c93cc8c13d12b12b52b82ed2bd2c11c88e46d9298cac1ccab036a1920100da760043fb5da01ed721090418ccd9909831080501f81b6310cadd50ca41f75432905913b2a6181a45845db73ae1a811d932d4a8164cb72a05486dc2c1529013ed3992ed498aad28877cfdceb76a041bc37190e0107064ca72a0404f74e14e25222a747e47f4a04624631ec13e065a83b21b0772dc82416772c8424106b1c1a404f34764be4b34781ec47a1a80c1c17704d05a47abdd484241278013c51d12c51d87a91dc7c1d52c86c1166062a85eb2b0404ee4714ae4731e7a8cb75a06a172cac11eb162013ad1b92d91c41add50c424109643180590e1cac10943208052631870b06e18c4241008631307fae1c2411baba83109046e06dc04e14ab4ac4a14ec46846946a42c42d1bf26996ca73a0402194c4136a0eccac1eb7210907b72cca414ea172cec14004ba42343d4a547a43f1b34604611ba754eb2b044bea16dcac1eba852904723b2404b54b647f3ff4a04a14764e14a24a326643d06a43e43f4214222382bada6e75b048e43698c6013aa0edcac100db72105000b7213040372c8c1feb210906a0f2cac1a83eb2b04372a1a01dcea86a0772badec10dc6318058f29ca810129d0a91c919d0b0fc48dc5dc5f06dc5f45e767ae9a8113ba63b72b06a3add681feb72090404a14a246b42546e46f17b22517c1a117f012812851a8fa90911ad1b11852b00261d88146c46d4253ea4264273774284293eb3ec00321040400c841811a60b9654804325952010d9654804025950810096544042595020109654280425950e0100b9764040325d901754210905098259086013a23ec38890894b885888e8d947b458c02614c011a123a16f163d7531090458c8eca8cac98ca9c2c11f62898820a237a0ad1f2011b51b90dd0b91e50e90ec02a194412a8dcba8590729b5d6c12e506e94ca63a04036e5081a86e75b04da767aa0e8117913d011951990bd0990c90cc8986801a08c909c04644653e842f430425470122391987d4fb0cf0fb401cc81c100a720104029cc0410a427a07400ba87507276e9e8126a071dcba2090772e8c241764ba2b042e8c8601079137279dac1edc963904926d010e10e5088ef108d090fe51910943d8261d9201425 0x47dffb5d4241fed731904c891e325b5cec11b066c4be863b52b0406a967262c67367466962e3a25f362f63063163222e5f65f706f0703b92403b6a50166a1772e8272fedb74905ad47c3b5d4c64156c12f2fc47213e1b51ab0ca8628048cc5b84c44bf276d5281289ca5b6d4a8194db52a057fcf63212163301a857a98919ad9b1985898de989d8a15e18a58a8887fb6a16410f93c6bc4d2e948424116717053e5fa57864f8080fa56513722d00a5425072769528126b2ca0fc0ab62d5fa5f996da52a05aa832588601a85b70b05886142c1019e17ed98998d7f90a17fd88188491714715f416a5f5c9da74a065769d2816260c954280589888c3d098c3b650e0194da52a0406725bb5f563d6325f74225f92e81bbfba852907b6dc82411695eb46916228e34066e66f6385f263963a62f3b25f44323683ff5f65f75f81c488db881682e513300fb875044abb67ee2c127462f1f213f5ba4655bb2d3287019ad9b18d56d57bd8d98dd8b18e18e57c50bcd956d8ff17ccfbcd9feea196411ea00b75030402dd41410fc3685b75e42b400b720104584af8e3c2c83b654e01c96db5b06a1b6d6c112906757d104dd0f65769ca810c9521804066166262b5e562c62d62262e6635e75e85e95ea5eb0eda758053c95fc3b2582016695f007decfda8a057c04fd7cd1fd4b52c02ac1ff69fed2c1018f18f589969978189d8a17f59a18a43a61da016295e13355a65e25e35e45e51bc0f95a95aa539872a0614e9cac10dc9538042614c20136800c9651041eceebaea1964100b75330402dd5141333eb7530907edd4c241753b10b05d4ec86c107a3b4dcb532907fad4ca412a413bedb210904036d094117ea86cb5b06a1bad6c100a852305d4f2cac1753eb2b0403ad094134ce3fb6c4241527468526433ca5db2b049b772bedec1ca7db4b043d0e4744f03d6d8489013c5b294c853a0653294e81c85db2b0694f6c6c1e9fdc8a065bb696810fe96480405fa5e357d5e45e55ba57f5a05a15a25a317a629579da5eb2b05442796c875a045bf723adec136ec85eb2b04e85a742a0519d38eea150a415a80f40643208044b568c70a296dc75a065b7296812e7dc721090694f1cac194da53a0405ec5ed3303760fd964804ad9fec8a07b2bedec1017a17a4cb369fad2c1265b69d68114dc005e55e65af5695b05b15a65b232956b56c56d56e56f37432b32c0dc9608055d4db802618081575d9eca8a0438d5dd08d2c6a50842414333a1a9d0281ca7eb4b04785ca72a04e3362373faa2813005bd5a65265605a75a857d5e85622b652756336d5644b456556606f2ef53c443a42804b4487b72c8241ba8eb7b043b8cfc4c04b44c8fa65729ca8136832056a36356b65b94ca72a048d9ea75a04d88addd4ed0ac10b722d56b0e93f70fea8680529109fed0842410ca740807a9fed2c1016c94d55c8aad4e12a4365486010654704aa2f295ca74a0436550a0100d9544044f12016b53d94c15dd5e15b56e14c8a994cd4d12914d54d93e13e41803ec3d8261482012222bd2232ac0bb060ba85109043fb5d60132cdc6e75b048e0eb51a029ccb4cb829036a18a01009874405280cb402dd094146c794e84d026108601a84b72b0436a10e012ccc4ba54cccb14d10e61ca81843b72b0437250e01d9eb84a0727ae12810d942180569a532d4a8194cb72a07fb2dc24107f0158d1f568c02e1c0c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101eb1dd5cbddd9ddddb1cc5cc9ccdcd1cd4039d514115de81be56e9ca8173977d7af16873acbfda8a05685ce81a9cf57a59ddb632da7fe4b046d007a67a777072a7717727677b27a872c72e67e72f730473528dbafe7b07b6e9d24152506b1b17aa62eb85d72b059cb27f6e2815e30e273773306373401e85e89dadc95db1db5d89eb5395ca59e5ca9cadbb55d5a9139d4c037258e014e75f94b47310098630054a5cc539d3a3b2a14a4106b00b732504646a4ff4fe6e37a376152dcac1854b73b0419508201669065431804401ce5e91d07977e4e44e6fea85290406fa7377a266e4634e94f84f777c2bb72dd241eb74319041821a9d0e814ebfeba7490773eea2814eaba7fe4b06e1790ac1fe4210904076e77900b87430616dd0a810987408057d3dd0842414b9dcbe74b052fd0869c2c10cba42807aebdd2c100eba45052f7ad0842414bb85cb42a04076176272b6e572d76d72e72f6e76e86e96f6263543a72b079d50ca41a86f75b04be372fea2c142d85ba72a052f803ae9cc10cba54806e979cac1fe721090403fa9d41dcbfe7b045ea172dca814ad01cd5c81af09e402e9c8814a601cc9ccdbf1ad9bf5bf9cf9cd11d9ae13d8fc50b19f5ae5ae9aedaf19f99fc02e1d481dcb75090419819c7903f90c1d6ea0e8175ba82a04032e1d4106536e272721ba0b04e8d8e802a1484100cba80048e0036e1d410fedb7804036ea0010fc0feda880418452ac674675753ba2b043fc032e894100dba25059e98991a854ad111ad1d807227236ec66c6a66ed6ee6e372e4666a83fc66d6a96aa6ab6ac31cc91b59a0667062967100ba527045b03ec35432e9ca0152f4732784a54682733f74aa0fc12913013113913213312d1345736315ef2215616b501bfdc81bad18da9c63ed1f73ae9e8146612e4a801bf5bf9b9da85ba1ba5ba9185bada91a95a99a9c9f8aa0aa4fedd52e8ac11fd3f7865db2b048d8029c84c13e83e3eba210904f911865361ce813ef01bddbe1b859edbe59f99b82cfb6e8ca412a2754ba3b0406f46f563e6786bf6e06b5720098762805bd59e4ec8fb59e99ed7ad9f0aa6a2e1d68132d00ba85504ac8ca43b2ea60100cba9204c8cef57dd29c029cc94100a752504029d89410b15254277d9b1d3c02dd454100b7523045f82e0fa802dc844122e3600be00eb875044bea16d0ac100db52507727ae2c146a6666e02380e108bb428499406e46e56ae6686af6b06a56e666a66b66c66d66e26526a218c896336a00ac0fe0f15375b30f26791e50f30c43208059d313614e810fc964807617acac1c9fed8a0406be6bf6a86286626a96aa67f6ab6ac66446f6666676684622e61ba264659872a058ad8b033340c652180489889c1b8fd5685adc06bc6a562563f6a66a767c3b566246c6635b33bc170790f95ec0294c9413f31355b463b6b5181b07fd5ff6badd68100c65440431950a01c4da53a049958c451f010301ad98e5a81a859d98ed8f18f58f98fd8858888904c58dd5f18c05b87bc99032590e01131649872a044c431908601c6da84a0406b16346716363aaeda8529052d0c98ec006ae6af63267967a66f3b8634472636473fedb8590418c180ba462eb2ed2ee2786bc (cond (Nat.blt j 7) 0x4ab86f4183062e1bf5b91e1c9fea8a05ffffa8842411bcd85ea2b040061ec187c0619c18a7061f418237ef2b6060dd89418762e55b55365e62ec2641704c0061e8187b7fe06194186606298187c854da2b042062a418747f0061d93ec18710c186f061fc186b4f87be0018a45e6533061f85854ba2b045e40061d818777fa0628818787fc7e17fd425004210504cb961c1870316bd78d4c17fd6ec8f8187b00cb75204182d17676d12a11fa2172e8a8195cba2a0585ea2e364d5fd3905eb00187ddcba4090460018707f37ba7f6734060ace3d500edb8705d9d50eb85380448f6dfa92c100186b061b01837061dc186d7f306198037258015a45b55b85255f45b023313f061c04da572dca815b50608a16e90a815e02b9fea420905d83e90842415f1b85ea4b0432dd0a01eb7fa4b056f000618df99eb5fa5ff8d00a754504773a21cec90018617e47ab6b9381837b9d875a06e769d281b96da2b06e1768ac1753a42b05cd0182f06187a9084241734060db61fa92c1001838060e418227bc0608c18247f906191ef4183a7be5327bf7e07e17e216c2200b87af6630a57b9060cc03fb71016fc7f3c6d875a043fb21a01060ff27aea2810606ad0fedb88043fb6da0128182213321f8df9071a446a1750ac16b93300609482a9cb9ed8b04be03fb2da017e4b6c875a059bd9b9bf5ca14c87ed4b040060b0182d060e1ec5eec1c40060ac182c7f77ec060ddec0182d7b316b7bb16d7ba00ed875049329001829060a9fcdeb5fd5fa818357ae060adebdec5c853d8b6f866a7be145a727eea281bafed7a04c986b96d72b05ed5ed800609418267a97f07f17e6060c5fc9ea9eb1eb5eb9ebdd1737b61747b72ed0e627d67bc6da54a04c8e94f5cac1a85d72b06e975cac107f7b00cba5380418267f40617fc01ffc18207a37e0060acfa5e95e98eb8e2b800964240466f822bdcb874906e9fb52c10608bb5084241b85d42b0407f97fa7e506095df8de9ac1a8d8e5ac6e5b5d2c17a77fe7ea7ec7f47ee6ed0b6320806db614e8101fd5fd9de5f85ed818213bf77a77b76077c77d3760667a23e01662f4ed7532905e8f2db5d6c161da41c088083a27642109042b19f0aac32d90a01db6e74b076eb9d2c186ba42a065ae90a811defd2d9f8db8937ea01fb1fb5ed9dc1eddee1eb5fb9dc9dd1dd5dd8db5aed8b5e8424210b37f20ad06a1fb12a77d12b12c12e06b501a02d407eb7ec76f7b77b8772289ac2b02b76db9d6c114026190812a1ae952814b100db86004000c9644044c83250c601436521a0407e27e37ad7ae7e476a76b76c3631f112077312112200fcb940448c5242a807e17ac7680a12fa12d12e96ba54a044b9ecf1b615281cbafe7b0450a601ef5e99d81e9dea1df5d89d8dd91d95d98cf5eb02842f5db1eb9ec1f89db5ec9ee1576e0c63208048edee032e50e01d85e72b0761790ac13aa0a10da9ce9d7e5db41e41e84f76bf9d68101eddce9cf1cf4d941a49bd063d0ba74080407b47b577e7387a07757e07a17397b67a2009875205ced3a13a53b403b7294100edc9507b6e94a416eaa8e975a06a1790ac1a85e72b043f803b65dc10752ab08d99391bc85ad4b84 0x419a1064f81835064fcbf803b6a1c1540066ac19ac063d41976065dc196c066dc1930064cc1934064d4193acb9d74b05ebc2e508601064a5ffaa535cac1063982ea50e01064e109c19390019a60669c1967066c8192b066a01a41ec18fd6e00649d45bb00dcb83072e35d6c1501930851a70b051e0ba8c9c5064c9dbc03b6a0410fb953806e7fb62810019a0065a8196b0649c1928064a418b900b96510427f77f4064b81972064bc1826065e819302ef1c0065f81968065a419250649819274fe1b4064a8193b2ee18eb0aec192ec4db63a04192c63b851a065ae94e810c96318040065e41964064813e4fe06fd15671b4c9da84a046e610e94ac1065a0196a065b06e86f08ff1b610e81d84e72b040065cc1974063dc193e064fc1934065fc18f8063ec186b063f018fd062fc18e000cb985041978472eb5d6c1063f5c911988661c28184ba52a060ee94a810cb92180520fcb84805fd0af47db9ea8b056a3276e1281c4db83a054e018e494ba52a04fa036e50e01001967064c41932063b818ef063c1efc4d5ef018f600b962604acc18f600b64240418f6b6da84a04700192d061b418a80c4c1ccee135cac1063cc6140062db6eb9d6c1434440064f8193f064a4192a065a819606a20639818e7063a019390f55ee6786ac6e06e86a46ed061a5a9818ef063c07fe10e9cac12240cb843807aebdd6c100eba530403ae9541eb5210906132d4a810dc843804de9abfabf9d681b84e72b047f40064cc1934063f4187d062dc18ff063d0193f064d59dc18b9062e818bb4e20042103042f82d950a0127b3ea13f00a8543055497f8406e064ac39c3fd9a99f9ac9ae99d99d489c18a36786a16a06a44257ba0cba52806e979d2c100192d064b818f7062c418f8063e418ee064e418b2064bc182500dc96404e9418a30f67e1064d83f802a1d0c139de01825ed7410905da9ed08976979d2c11432e14a0153d062d32eb5d2c11e16e53fc1c9b8abb1b694e8113a063f818f8063f00064941926063bc18f0063c418e60649c02e150c17bc064b0187a136db5e74b046f5b854ee90a81216540a071b6d4e812a7063e04d018f6063c80063fc1920063ac18a44a0063bc18730c18fa0e9062ec3c72e7aa2c1063c018f2063d1e9459018fb00192966b668100063f418a0062f5fd2a179d2c16397a57f50018fa063ed9a419207f6062cdfd1fcc0063e418fa0638c187d0639418ba0649418e6061f818fb0639c187f0619018a006285fc55c02d94860123d006521204021949c12ef27d0bf1fd5e4734636fa7210905c86902c17310feda78058bc18a2eda210904182c753da2b04da4fc01dc029d50c10b00b6070853d72b043fb6160121f9c2d42b5fa003a95141063a029372fa96c162062663a5a767600cb75004ad18e87b6e1fa92c128dc9eb85a04ce818f30a1078fecba09046f400639c18e8062c4186b062c818b3063cc18e9061b8186f061c01871007421205ed4021d0941549872a05e94f00dcb670418be07a0b25fd63157e66d629672632070061d1f1e5061d4036e1581853ba2b0418836d50e010d95438059ab67ae1681423eb8fa7b05532dca810dc5438040371d501dcfeb5a0773fa9e81b54ea2b05b0018b7060e818a106288183e060fc186043700dc86405deb21768ac14f5853b72b071b6e168108b84186306189fddca0e72b0018b2061ec1835061f418bd060e0cc520f8139a74310904a52f7f594b872a0552e1ca810628018a2639421a04acbfea8a04318c4201cbfed5a04ec6d543a07553a8ac10018a75f600cb856076e3a9ec10cb5438043fb6d601b54d72b04006288186b06094186d0609c18280cc869d50ca410e7060d4b1ddbc0061fc18a0061a8186b062841827060a01829420)) (cond (Nat.blt j 9) 0x1519cdb95db8325042015476996b465b872a05a227768599fe9d94ca41cbfed6a0713594e81d65ea2b040069f81a687ed407e9126d480069f41a7e0699c1a21069a01a69068f81aa9069a81a6b0688dddc1a24068941975068981a27067a419ea5fe00ec75205df5d53a8ac1fe7540904cf1bc5de003fb1d415b46ee0b4dc8652906196dcac16eb6b744f37e062d5edc7ec695a95ecf27fa9e811a50fecb98040368c941754da2b0619768ac16604ea73b0fc9418055c3b61c424115efc032e19811eb0cb6548048f6d975cac1032e3a9ec11e094b871a059980069a41a6a068cc1a34068d41a36068dc19f1067c8df1d90da9b8d9c6e72a1a813b9664063c000699c1a68068c41a33068a01a34068d419ef73576266f0fba868049949815940069981a2f066bc19e9068c01a31068981a71067adcfc19b07f6067b4193d067b819ef3a9066cc19b442c0a8065a91bc032594c100dcb75055c372dc424100dc871051cc28cdd0dd50a4187042b07672e00ba7130419401d08401064ba1d29c6c1061fd2e419f34bb24187806e6b626b0706b5cbfed7a06e3fb5e810fcba98043ee14e01cbaed7b0772e14a410fecb88040068dc19a0066e81a210688819f70698819bc0668419be066fc19e05b7064dc182a069981879063d1da9ee01a647b7066d81961065f0032ea081064f294edcac14118d5bc19e506098197b35aad0b45fe7530904bf83f72a60173aedca529050cc0068c01a31067e819fc068f019fd067f819b873215c9db951910cb6979cac1dcae75b04bdc3f72a2012f8001a2c068b419f8770066d1dd032f400fe75204bd00068a81a2b76e7724ba0f0460d9feb8a040068a01a29066b01a3476c72272953852ec96e75b05add2f9ae819ef6bc00fecb505bf43b1db80068941a26067bc19a9067981a31067c819f3066b16e8b9d49d50edcac10e847d6b40984318052f96cdc8026190e01260643a71b0590f1cac15260cba648043f7192010e8ba6f75b04ab43a00067f019fd0679819a00679c19bd068a019e90668819a30043212056a92d03b0a068addf4a9c1a290658419222b0421b70b06952dc2c1063cc02d0c9410f806288261886010ea2b086cb42a05bf65b2d0e810dc8638041828863a72b040067c819f3065d819b3067f819f4065e1bb0193d065e41969060b3f72596417fc00d7545059a0800fedc60772a15241062959947d03fb2a2013fa380067b019ed065c019b7066e019ad067e15b81971065c9b981937065cc1974065d41976cbdba7a043ae9ca01066e9fd418ee063ac197906090ced9887ddd4f50ac1ebfedaa058fc6fc3fae5a01dca85290419ee7b2a2810fb9768043ee59201dcb9749041973065d12a819770608825d086013ee1e7ca7ed4b040067801963066ac19eb064a819672e67fd6ff0ed67a0ee067bc3bdfe40066f819bf066a01962066a419aa065fc19ea0678019646b80659818b60659c196853f00c9867043959858d5af93b6a14842410052103051c10cc0214c9414b90a80f5062a43d8035d09410f60085425050cc196d435388066a0192c065a019aa066b0c981969066b81860327065a87f8ca4c850e07fc6066cc5bd9a1c8dd89486e82c109bddbcd085bc50ad0e50f10f40065dc19e2156a16950ec032551016ed6fb721722d9ea84a05c881e01e40066d0197f064ecc8c196f7f184ba72a049cc1d86bc1dde066b88adf1fc27b0019b1066c8197b064d4197c065f41972066f4197e065fc1939062a4193a064ed9fcb90c00ea855055aba9484241063d42ea18a0133279cc0193a066f819a976143933596ba52a04193d (cond (Nat.blt j 10) 0x5bac02615181007542105ba96e1bac1a01a3c064bc1b6b77f76a067e419b406aed2b13462060a4187b26772a321a049a418767f5062a1db2dd68100cb7640418a70eb1c1aac7bc2b9060d99cc39c18211918002e8c9417ba65cba2a041a660dc654804183d00dc764058dc9f49e0ae0b20006ccc1b3406bf81aff061dc1abb06af01abd061edff8182a43c001b3206ccc1afc06ad81afd06bf81b3e06bfc183c06c801ab906ae81abb061f509ced98ddfb9fdd94e1cac10ddfc1a622b2061841b20dcea76a041a7763966a001b2f06cc01af906acc1b3b06bf0183906bf41829060ddf90187b06098acf67a9da81060f9ec8182c0b8b65ea2b05972dca810609037194e0126fdcfeb6a04006ca41b2a06bcc1aad06bd01af506ba81b3506bd81af70608c1ab106ac90f10f4c0dba728050a592e9ca8106bd9bfdc901932064edfb3b72a164163ba72a0419210c18260608c1820172f6a1a810b7001b2306c901aed06a9c1aee06bbc1b2f06bc0182d06bc5ff5ec9ecded42d832d90e0165ba72a04ce1ffd8c42068c98ed7b01a686bb061bc006b841b2c7b394db63a0418277f6061ac186c061b5ed41a667fc001afe06bfc1ae8069a01aa206ba41abf06ca81aeb06c80186206bb1fe019f667f7eb06280187f0e4068a41a647f97fb7fa7fc069941a6d7fd7ff62e1bf0608019327ae12c258e4800c98470418257b27f40619431e3061bc36e94a015f1001afb06bf01ae506ba01ae900fecb70418730fec84805ffb21b9d6c1001af706be01ae106c8c1ae406b95ff5ea9fe96b81b255fd001af606bdc1ae006adc1b2206b8c1ae46ab446eae9b9d6c17fc7fa1e07f81bf06c8d7ec006bd01af506af81a7806afc1ae006ad41b2006b85ff81af606b89fb81a7b069f019ec6a9069f4192d069adcc803725d41c9d876a0418fd733dc75429041d4dd55b5e81ae01a722bb4deff6e9c424100a8713050005321005d984cd94e9c6c14d59418baba6d75b05fadb997ac192000d7325072135cac100ca8460432908601ba4d72b04356732e081a731775bc1a06b66cf8924dba9559761968006b981ae706acc1a2c0e87e370394006b941ae606abc1ab206acd99988108f2535cec16b30c2068a8695f84ac81a2b065fc006b8c1ae406ab41aae06abc1aef06ac01ab1069ac1a6c069b41a2f068c01a6f1732d6e0197e17617b001ae206b8c1aac06bb81aaf06ac1bdc4fe52e14a816bd065a41abd4326bf6e96e00ef001ae1069901a667377be07a001abf06b801aa90698c1aaa06aac1aa006bac1aac7e906ab41a657b9069981a67069a198002e9d98100ba7360402e9d1816a250fbcfc0ef5ad01aab063c040dad8035d95417335a37327b95f60f60730044400fcb86805dc019600e64296e0001ab706ae01aa1068ec1aa3069e01aa406a941a3e068fc19af53757f2fe52f6a95b66a62cec83fb69a010feda48076a1c42416b7a64d72b0690f5cac10ba8648042e990e010ba43180590e1c6c1001aad06ab81a77069b81a7a069ed988ff97e9ad7276992817a9643a72b042a8006aa81aab069d01a77069e18ad794fa1c91a98193206a98fedaa1ac9aa42e0006aa41aaa069cc1a2d069d01a75069a81ab5069d9ecc1a777a3068c01a31066841a32068cd8a8ec018e77e91b76b66b77e500ea756046ddee1add400eda5305455cac8a29d504241c86da5b053f5e8d780f8d690f 0x1821a70b0461f772e00fed75052b07893dc18fe0edb638072e39cac163b821a040070ac1bf6070d81bb23fc0ecb548047cb5d72b05a001c2806fc41bf306fa01c3306ebc491099c999cbed76a06a3f5d6811b1ecfa86a07b2bf5ec10ec6548059729ca81001c20070841bea06e901beb06fb01c2c06fb54b81bee063e81ba806ea7fb6e9e4106ee41bac4f45704a36b300b7625042070ac432a53206fb818fc063e43f83ec6c4006ff41bfe06f9c1ba106fa01be90649c1ba406e941b220e6061adea418fb1b006cb8df83f4192d329edfa76a07b6fe9ec10ed654805976dca81001bf806fe41be206d881b7c06f8c1be406ee41be55be06f981b7e063c81b6306e801ba106e881b6406d95de54a41b2406c8c1b3e060b41b260a152b52c4f9063cc18f406d9d781788192906ff9962773306ea419ea061801b285f906cfc18620e23c186f063d97c41aff181b20141afdfb75329057a1d4ec82c100fba7505ba17c9ae82d57cd7f17dd7ed7e4006fd41be00708019a506df01c217217bf1e16f35f6077001bf406efc1b7b00dba7504bdba530904183200d721307f5c842415f14bbfed210907b2ff5ec1ca5ed2b043fb2a601001bea06fac1bb406cd01b6e06ed41bb606edc1bb8063901b7206dcc1b7406cd81b37063a818626fa06a94906bc8036e8d41ba3d72b04186a00db83605b98029484c183da52a041a4036e95c1061df6d48424167a001be206f8c1bac06fb81baf06ec1ab19e818756796e806fb41bf106397236dd681061a0006f801be106ea81b2a06d901bac06e841bad06eb81b66062e81b687752a44018e0060e1bc19d482fb06abcbf01a2163b06dd58f402a108c1081ae476876f062f03e83d078c1ae765aa46060c05060c5b941bee001bbe06efc1ba806ca01baa06dfc1bea06eac1bac065bc1b667736eb1bb0c1ae60f30f976e96cba4a059e03dc185af0006ef01bbd06e981b7d06fa01ba906ea9dc5a981be76746e267784db52a05dac3b610e010f5506f8006ee41bba06e8c1b2306cf41ba406e941ba606d801b6106d881b6306c941b2676876483a542a0419e706afc1abd00ba5450419ea53a06c069b53f81a6e46f067bb2975d2c1381abe96ca53a04f06f80e067a46f46f218e90ac12b40ed8638046f61b6d0a81001bb106ec81b7b06bec1b3506dc81bbd06df81b7f06cdc1828062bcaf16a819e006ae16381b662a2067c90e01aa0181ab606ef8806ae419e8ba5d42b041a67fed42090696dd0a81cb7ed4b04006eb41b3006db41af706ccd5e97dc19ffdb42109056e16ac006ed54946c518118ae97dd2c1edbf74b07b7eea28185db42a043b614e01001ba506ca01b6f06dc01bb006ca81b2b06cb01b2d06cb95261ce8166b005432505a8ee950ca4106673006a985fdcc458150edc6c196ca54a058eb2975cac1cbed75a059f0006df01b7d06da01b6900987240402190841061dc026109411781773b7001b7906d881afc06d8c1b6406bf8187206b8c1aff06c80029d484147e06197728842410cba738041ae900ca325040329494100a753105fd8032e958124bc801950d016fc06c94bb41abf57a069dc02e951c1753ca2b04cd36e94ca41ba421090487f2068ed5f83b721601854c72b04006da41b6a06ccc1ab306bb41b3406cd41b3652f06cdc1af006bc41af206bcdba8150c82015776a3214320a05d5328ec106bddeb01a76068d43b71d6013d5dfee8842417e600ba21307b7ee9e81e9fba8a041a697e75365687e8754db2b061971cac196ed75a04183c001b3d06cf81b2706a9c1ae106ca01b2906bf81b696bf06ca8186706cac1ae3060dc1ae406b941a356be42c0f97796e26e36e46e56e66e75fc6e86e96ea)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x1074801d21073a81ca4073ac1cec073841d2c073b41cee072981ca7072a01ca9072a81c6c071b419776f9065d4cef72e94a41065cf72e8ca410ff38032e9d4100cba70044062a019fa6280edb75804193c57f0692a5065a41b39073b01c2c06347cb8da75a040073e81c7d073901ce5074941abd071901aaa072841ca20728c1c6706ca01bfe071a0029d41415f4062dc18bb001cf7073e01c7b073881ce30748c1a21067c41c6206aa03b2dd6010ecb76805d6e9ca81765ba3b04029c80c10718418b55ee001cf2072ec1c75072f01cbd072c81cfd071dc19eb070f01c7806a881c7906fa41c7a071ec1cfe2af7fe72300c752505e5f7ca72109041b2d3fb00ba721041b2bdcbfa7b052070ec1c3206bf01c3c065b12b52cc2a81a50b4c27900ecb84041c250c1c7d071f91b41ca147606eec1be5da4210905684d001ceb071b81cb6070d41c7206f7e90fc00fdb750446f096ec75a046afb3f69e813f7140073981ce76ace9fda8a07a7f6e281fda2109052a000738c1cac071981cad072b81cee071a01c69071a81c6b071b0186323b2fe9ec1feda42904fbdecb7da4b072d768ac157406edc1bad563071cd0fdbb5fe41c6f065c5b96d4f68ac1700072f01cbd072981ca7072a01ce8072a41caa071901c65071981c28070a4183d0619c1868066e89981cad1f2fb69e813ea4a0b83da2b0427f506484193a064e40072e41cba0728c1c3d072941c7a0739419e307182a150ca41439066a019e8064df2f69da8123526a001cb7070e81ca1072881ce2070f41c3e070fc1c600ecb868041934428063f02b41be6cbda75a050d40072cc1cb4071f41c37071f81c7f071d01cbf072801ca1070e419ad070ec1c3c070f418345e65e7685b1b89fba1529cec10718c18fa064b252e94e8109854180418fafdcba79041c3b0a12019ad239066a81ca007e0c03b69d41276071c48e92b42b03800072b41cae071dc1c31071e41c6e072e4261d8201069c01c34060b5eaffb5d82416205290a5065ec623e06a67323f415320a043b6d9201073069001ca9071cc1c74071a41cb4070c01c31070c81bf606fdd9c37294ca4194b853a05a9c9bc02e148c11bfb2e9e4126c00fec9405e89aa81f25bb6d681064d6d4f5cac1001ca0072841c6c666070a08b050b2cbafd7b041f7a7f2e28196eca5a05a900071f01c7d072a19881d5796ecb5a05a81a880071ec1bfe071941c66070ec1ca6070841c2206dc81c2307091be819d6f81be800b9653041aa8071a4e8c1be80709772e9d24166006a852a70b04db5a914b87081b2e5312a837131294d101aab380071d81c77071801bfa070dc1ca20718c1bfc06ff41b6506adc1c2b73e2735374a44b80ecb648043b2d8e010620609190edcac12727ac065c1eac18818c1a98ed48681001c71071c81c3b06fd41c3c070f41c32071f41c3e06fdc1a3506fe48e5dc17981afd47047f36b0cb6218048101b3f06ac41c255314b278182006a90196d27e26f0986318052b4c59482816ff001c3852552700a4325050965ae90e81201a7f071918ee90a8131e380070cc1c34070d41c751b900ca8620402ea1881070a9e8418ee070e059b2175cac14e496c853a065b2e1681069e32e35d2c1cb8d72b0592e08681181b304f90084213053ebb6bdd2c163b842a06db690a81440070f41be006ff41be206f8c1a7d0054203042615020106fbe5ae15281096420805dc425904201b64d72b05db8015040412452b32bb001c34070d41bfe06ee01c2006fd41c6007084193e070881bbb06ef1ef5efdf8019320096436041a746fb2301bd064b85e41c241a30eca86805db1dadda8258c42012c7904c402d948c106ef01971 (cond (Nat.blt j 13) 0x1066a01d79076f327b61281070dc18b0a84d72b0610f5cac10ca8438040076b81d31075b81d33074d01ca5064f06061981db7ecbfa8b041ca7381ca6664003b250e011019790c0076a41daa075a81db5074b81d3857a066ac19b3001da8076a41d2c075a41d2d074b81d2f072801937061852b52ac1ce2070d9cd41c2e070b41c3406cec187d070d50e41da143c061e9c001da7076a01d2b074b01d2d074b90d81af64a05eedb87409041978072801975070f41935070f8183f001da5076981d29075981db1074a81c7d06f881d7c074d01cbf001da4076941cee074a01d6f075c01db0074a41da606ba01d2b074b01d2d074b81925fedb98904186d00dcb93041be506f985072941cf91a4074f01d2f075c8fb01d32075d01d33075e01d345e8060881d355e90c1931060bdc801971065d0b89c892bae3e9d68172f736001da1075a81d24075841dac074981c6f060e41c774a7070a4ff18e01d3fa85f74b040076a81bb8072881ca0075b869c6801d29001d7d075f81d670739c1d21075a01d3e076a41d7f0748c1d24064881923064941926064a01929069f01977262066b0192c06ec41be07fa064b41be106da8e0619fb6fddac1060d00372d8c1081d26073c86901c7d001d7a075ec1d64073f81d65075981d3b0759c1d68074881c7217c074d01d27075a4f91bac032e1801060c0186706880506edd29419a6c8da75a0403ea1d4117c071e41d3606191de036e192010729c18b0001d75063d89bc36d90e010c1ae3064fedb8790418ae066cc1a26071d40075c81d73074f01d3e075f81d3f0758018f33ee00cb857041d306342e1065e418ab071cc18ac772001d70075c41d3a072e81cf4074ec1d3c074c41d7c074f41d3e073e01c68064941cf9063c41c7806e2a56a371dfc18ab1819a53ed0eb0cb94180419b406f9c02590481075943060e419710759c1860075a01b210618cffee7694a81421001d2d06cf84065b81962065d81d33074d05074c861c0075ac1d6c074d41d36074dc1d2c075dc1d38074e41cf3073d01cf5072dc1cb8464615e47074e81b68265067941cbf074f01cb2067ac32d9060106f88197106cf01974b9da86a04193f074c01d31c9ed76a041d2efed7109061935c6c1001d712002d90d410cfd01cf063ba52a041838001d620758c1d2c074bc1d64074c01ca8370068fd92e18e8106ff01d690c9dbaf75b041d64432060d40074fc1d60074a41d2c075841d2d168069941b78065d40074f81d3f074a01d2b075801d2c00b6547042d43b6d5201db6f75b04036e144106590407280da01a37067c81bf5075882163069801b73065c00074e41d3a0748c1d26074ec1d2723d074843b72120107584196e065bc0074dc1d38074841d220748c1d63074901d25072fc1afc073801ce10728c1ca43e70738c2d0bfc182c6ad3e93ea1819b706fc81cff071f81cfd864d73b040074d41d36073fc1d21075841d220748c9c17d8f94600b865104ec558840738018293e664ba52a043b6e120123106fb4186c071e40074c41d32073ec1cfd073f81cff074808ac1c78230061ac0073e81d3c43b852a050a18ee14a81383b6d0e01121081dcc2e0001d2c074b41cf6073e01ced073e41cfa072d06127060ac407494192e064bc1936064c32fb61a81863d72b040074d5fec1d23cbda54a05ff441400749c1d28073c41cf3073d01cf522600cb6440418600cb421805fc01928073f9fdc1cffb4da52a05fe400748c1d24073b41cef074bc1cf0073c41cab067c41b61073c81b41cf42b62adb69d68164b852a041e40 0x402e55101067912b47061902d0c82010779592e14e81075c41d721bf072a19841d7500b6534041d750b6321806d3258e81078980078bc1e30077e41d79077ec1df0078ec1e31076dc18af065a52a42e590e0177c0b642180402d9510163a5fe2653294a810a2ec9fa8b041d6c2264a323c001e29078a81df3076b41df4077d41dea078d41df6077dc1db0076c41a2334ed41a24070f46903f01d3a1b60fb6370fd0ecb438065ad952814f70b654380419b546f6e7066d83f83ff694842412019fb068a0dd47d0193fecaf75b04dd593294a810ec643807b3f5da81ecfda6a048c8db80077a41e2b0748c19a4074801c39001dfe077fc1de8077a41dbf078a81deb0768c1dec066cc1dad07784ea81df196b853a047941c31066b50ac1afa0ec863804fedefd90e94ac1da6f75b043b699201001df8077e41de20778c1de4078901de5077981da0076841da2075901d651640ecb838041de64aa0768c18ec001df6077dc1de0075801d7a077841de2076dc1e22065e01de3074a41de4075f01d7d075f81cee074a81d7f076801d620758c1e81cc1cfe0fc070841a3706f8f2a75d6c106d0cb9768041d2e477622486070b81c23073e01cf6126068f81c27077907f53a92901da03bc073b818e907281ced29c5911ec3b6e0e01074901c27072b890b10e71e7093b01d3a072ac192d062b0bc819a27770e10668d8d40077cc1dbc075d81db3077f81d78075e51bc30668418ab070c81bb0077ad3c818e41a3b6da52a040076e81cbf0ea4390be1b8066800077bc1df0075cc1dba076ec1db0077ec1df1075d41d76075dc1ce706ed10cc1cf2601a7606af01abddba7319041c680728d3901869073a0d0688d1ac1df3cb8ed7b07fb2e1e4147c075e059ccb11f418eb077d818e1073f52810ee94a810bf1440629327615281065e5db819f40619c389a071f1c6c2ea10e01001db2076a41c2806e981de14e8062e9dbc1f10f01dbd001de8075ac1db2075b41d6e00c94340419b5072e8197593ba52a04187e0edb938041c24078076f418b6001de4076b81daf075ac1d6c075b4196462a070ec1863070e5fc81d73075d00077881de3076b01d66076b41dae0768c1dee076bc1de4076c01d68075a41d6a072e81d6b075b019634bb143472075b84fcea81b75062dc1dec071b81dea071e81c7d061ec32e18a01065c0186c066c1da11e90d58a01d71061841d727f0001de0077841daa076ac1dac076b41de2076b81d260678c1bb1075c818605c1c72062c81dba00dba530418b44b1001dbe076fc1da8075881da9076a81dab076b01d64075941d660759c1d68074a81d2b5fa075bc1d70181cea073a41d244a20678528c2065b41c75061dc89c1c7106fd418b34b0001dbd076f81da7075841da9076fc1d63075941cac060e90981d723ba67e0a26a47621fb07e062bc1c6f0779fb2fdd6c14a60ec8438041de477e47b00fda75047b00076e41dba074f41da5077941dbb074fc1d60075851a41d651363a1062b81de3062e01c65077841c710678018720678c19682418362d1ad1f80076e01db9076881d3c0768c1da4075e41da5076981d3e074fc1d60075841d62076a01da7074b01dad075a01da9536e5d0241075a01bf50098746041d68060d90ee9ca815fc0a90669cb0c1b244ae4019bc072bc19bf06bdc1d6e07298186e075a90841964676060c82b50911e91e43b6a1201066a81d7b076f84070e86062cc0076d01d7d074dc1d7f075d01d39074ec70728818304f03fc3ff075a2e7615281673066f02a81dab)) (cond (Nat.blt j 15) 0x41ebf07b801e790728c1a7d069f99cc8ee1b29d68107b801b7823cdc8521904c074062cc007bbc1ef007ae41e7307aec1eb007bec1ebc07af41e76072801948420108521080401950901006542604182f06d814981839069c01a7700a8213041bf5d50c641435210a0772e8864147306b882590c20106da41a20232231066c42b01ae906f851bff69c824106bf018a8001ee407b941eae079a01eaf07ac01ea507bc01df7079a41e6a078bc1e6b071d41e6c076f01e6d079b81e30078c401c840413a70a3062f01b385284fe1e506cdc032a61411e5493a01a7106588d841a6d5b2065ecdcc1e31062a4d00b9867041eb422d079c12a81c41cfe6e06b106b075b99d41cffda7532904bcbfb508641fd42109041d75070063ac22f46b04ff069001ebd07af81e6207afc1c03b254e0117fb29d241ca7fd4b053dbaff2a2814f3001920b9ca75a041a0007ad81eb7078e81ea2079dc1ee207ae01e3e6c1dfb07006ac44b46dd3e81df50ec9638041b3c081ba323e07984187d06389dbc2e41d6c66e5af001eb5078e01dff1be07a925ae9d281559e41dac1e9076b721f692c1001eb107ac81e7b078d41e7c079f41e7207af41e7e078d81877079fc1b70078e01c62078e41da9078e81da05ee06000d751507f5d50a4143d00d721104b8403b68941246f1ed01b7b073ad6e41a703381eb1b7073a8186e1e1754ca2b072ff69e8107ae11a419b8078e879c1aa7079fc18bd4370fe954804031cc9411e3061b257b1ce8106db426320de1f306c9c1a34077b4007a9c1ea8079c41e2b079c81e73079d01e75078b41e2e078bc1e30078c41a28078f0b6281f2062d802e19541430078dc8881ba41bd001ea507a981e6f078a41e70079c41e6607ac41e72079cc1e2b06dfc1e2c078b41e2e078bc1a267b87b975da72a041ce500ba7300403729dc1078dc3b2dce0100fdc75041968062bc19bb06d078c48150b1a069ec1dbf1b01f006b9c1afa6c032e1c4106f81bec8fd7b049f03b21520126c06de41b78077b01b7b061947dc7f87e11980079f01e7d079981ea8079a41e21079a81e2bdcb9659050d01b79da86529040079e41e7a0798c1e64079941e3a07a941dfe078841e220788c19fe079b12dc3ae592015def01de60789d2d08916841de7da8532906db29d681274076e6e7fb2281b4c853a07217b4ac1001e72079cc1e3c077d81e3e078cc1e7e078fc1b7c077dc1e74079801dfa075a8ee0b063c87067dc1e657b6078841c3e57ba8d875a041cae670069d02e54860167e072b8a888fd98803f61d4126dec9fd8b0418b60ec9548040079b41e36077c01e38079e01df2077cc1df40699860699c38c5b419f2076ac1db16ae103b2e1601081e205ec72c078ec1b39001e6b078d81e2b079d81bfb072ad7d05e41a2d001e6a078d41e2a079d41df143206ba08c41ca7072a80079a01e69078c81dec078cc1e34078a41e74078d41e36077bc1bf9077c01df1077c819e9321061dddd01df9173065d460698803b2e501069881da6177075a41a360ec9418041ca094b521a041b633ef1b11b042e0728c1ca6068dc1b6000b8542041ba523323b23e001e64078b41e2f079bc19e800b964205e987b95ad9c00079841e62078ac1dab077941e2c078b41e22079b41e2e06dac1de6078bc1de706cec1de8077a41d39067d81dea077ac1dad076b819e20085327041ab70085320041b31067c01ae306cfc1ab7065bc18f406dbce9403dd954106900edcb105db81c79dcba659053b01c2906500dcb850772e0ca414b7069c01ae80ecb538046981c774419be078b1bdcb9849041de707090036a1541073a01a2d068e93074c4e9c8981c7700985400418ef (cond (Nat.blt j 16) 0x52cc18c3e0ddc007fc81ff307fd04f8187307fe81f693f40109c03fb71c10c007fbc1ff007eec1ff10768039038c1f66077f81ef2001fee07fbc1fb807eec1fbc5fc072981ea90c1c3807ea81b680fdc63804007fb01fed07dc01fee07398240f074fc1dfb7b9138001feb07fb01fed17fb69524133d0cfb01f6100edc94041eec69407bb81ef0101f6624007fa01fe907cc81fea07bc01ff022a13407bbc007f9c1fe807ec41f3107fa41e79065844cce365481e2107bb01eee00cb932064f2e8a810ea07d892a0507bb76e950641077eee8b506c10a100ed745042840064f01fec93b742a0694adc2c175242a001fbe07efc1f6207f8019a4072e3add4864124036dd4c124a074bcfa01aafcaedb7a04a066e1ea11ecb0fec938042fcd06780f001fb907ee81f2307cf41f7a07eec197f072cc036ea0c1fba8549041e7e07afc1f33064c83b658e0107ccc19f1fb7521905d4ad06c1752b10b041aa6fedb4190419af079932976d2c10fd077801deb066c03b724e0193c852a064f294a81c85db4b0694b6c6c1066c419b20b1001fab07eb01f7507bd41f2f07db01f7807de41f3107bd85d42d81bae2c1ee2078e2a176d2c100da7510419ff07ca43b6a4e010054200041f770c1eed075d41e6e07abc1922edb4209041a76067c4007ec4732e56d93a742a07fb5d0a41001fa207e8c1f2607d8c1fae07c9c1f2807ca4407cc41ee30769fb6a152410618c1f36001fa107db01f6107eb01d310be062b51917941cb3160001f7f07e801f6907ba41f2307da81f6b07d801fab07c901eea425074c01e7706c8058c1cb3062c01ea7076ec1b350bc00321000410c8420105321080418c8420109321080428c842010b321080426084201067dc1f6d27a068a02ea58e013660a8681afb07da43ee58e010eb96380402e58c8107c88c8048c1db007e0b44c3fb2ce010fecb08043f72cf5cac1cb3d42b06cf214a81cbd210a04035085c1181d390778723b5d681b3ca82a07fb5c8241eda8219041ee8001f6707da01f3107bac1f2807bb01eed071841eeeed75219041f9cf41efb5e7da8541907217b52c1065410807fb504241001f6207cac1ee507ba02079104f03b0007d841f2a07b901f2107db01ee7162076d5db82b04ec1ea2f754319041b35001f3e07cfc1ee207bfc1ee307b901c3807b94807633c07bcd5e95c4007cf41f3e07c9c1ee107ca01f2907bf81f6906afc192307b8c1c3707aa01cee07b941e3507b981aea401870061c42ec2f53ec1a6a4ca06ba41ef207cb6e5b1d6c162d075f4b2e52ae071f53a16dcba549064ed50a81298c1c905d967f1dca52190772e152412a426d06de84f43fd7521904cd4ae4aecae9c001f3607cdc1f2007d881f23063f01f2406db0193b6caf0fe72d75d2c107784007cd01f3507bf81eb807bd41f6007c841c3e07c881ebb06ba41b1fd51e97901b2e3a4ee9ca81dcba7190614a9c6c1652a71b04c93b652a056b1cf49ecaedda0af54b8007cb81f2f07ac81efa07ce81bec079e41cbfdca7209076e9c82412364ea068e771d4ca4112e729da8106ce369d8ca41001f2807ca41ef207ab01ef407bd41ef607ab81eaf4b406c8c3b2e4e0193b872a042a10065f24ee14a810c1ab16a607bd2e329d681270001f2307c901eed07a9c1ee407cbc1ef0063a41ef107aa41bfd079b81eaa077ec1ef300a75330418fe9d4ca416e7a75431905d4a842c1074f01b7e233ec8fa7b041eb32c9a959d7ee18ee86c1077b048840fe9638048e01921fda5329051dc007c98a808cf2d7692c1233fda421904007be01e7b07ae01f23079f41e62da8521904507b99706dd42b199214ae86c1062ff72e84241753a10b04007bc81ef307af01e7607af81eb3 0x10028f20a3cc28bc0a2f828bf0a3d028e007a8fee9c82411dbfc1970076a41fac0028ba0a0e828b13eea15064107aa82b41b041e731ac27fad04241d85eb4b0400a2d428acedba71907b6e952410659819651b9854a71b05ee94a9d0681c3d852a04693f9d0424107ee800a39028e50a2b8282e0a1a028a50a2c428e60a2c81dbe066077f81dfdea8532907aea152410a3a028280a0e49071f01961fe7521904193d0028e00a384282a0a19028a10a388282b162062a9bc8bd5aeffae5964100eba900418c1801f4322a064ffb3faa681077dc19000a2f028bd0a180287d0a3a01e20076d81eeb07bd81fe3479feba54907b6e15241101e2207e84196607efc49849c1af2edcb419041af8a85cb4b0400a2e028a10a0ec28a30a1e028e30a0f42822079a04883fb64e0100fed94041af093db82a04036e4c8100dc932046dfb69c824100b8213041a7807bc54069e8193706aa8fa58e0e06b84407ed7f72dc6412214adc6c106c9000a2b8283107fe04bc1af8069fbfad08241fecb10907697ad2c1a52cb1b0450028b4fdcb70907f72dd2410e80e793da52a07f9d0824177c0028a40a09c28af07fbbb729524106a843d41a72a52b71b041fa6edcb7190400a1fc28a00a08c28600a2ac28a10778c1e63075e41fea07ddc1c600a1bc1d01d47076ec1db9064801fa60a2eba521907b72c8641066801de5069dc1aad0e800287c0a1f428200a0f428a80a1f81e6007f9c3f81eb8ecbfeab04fe3faa152410a1a81db4065ea753290418fa074d0e8400a1e0287907ff028640a0e428a40a1e81dbc078f01fe3078a43e81dab07af01e65741a71168852a21b06ea148641fa85219041b83825b61d6814828647cdf46d45d0183a0ec070cc1cf3ed8fa7b04029081c13fee9486410723022683b11bd07de0de400a1c41ff40a1f01ff607eec41aa086f10b45f1ec05f41a3a17e00286f0a1c0287100edc90041f2006007aa060a1d042051c00a1b4286e0a1bc2981f74db85219046e003258c810a1c41efd0fec63807fb688641c6ed85a0614f68ac100286707fa81fb146c06607f8dd4ee86c10028640a1941a2a5245231695270028630a1901fad07f9c28240a1bc286507fa41faeba75329044c588c1d01a7d068abfb69c641068ac1ef300eda84046b12f01f67852db1b076e94864107d9bfb6dc641068e81fba068b800a0f0283d07e981fe00a09c282807ff428680a0f81fe207f901f3407f941fe607ea01fa90be1fd06ac9a94021509c13c1fe614282b43d12a3b862327856d00ba932044d8484261c42010b52f312507bc428610a03b7244fad4b5c6c13b70028370a0e01fbb07fe02863075ec1dfb074c41fa207cbc2e7729d424117713639d4a902c1137072d0afc5bc32e10a010a0e8d064c002e1504107e07ec10e4517f33b079b4dccde4290ec46feda109044dc4e8ec64f2d4a81b52da1b0400a0bc28300a0c41ee10a0dffb6902412000a0b4282e07ec41fee075c41df10749c1f7807c941ee10a0cd400a750304029d48c112bba7521905d4a886c17ef12b0a12b306fabb67ea2c107328406106482e17692c1db7521904d9c18000a094282607ea42827073fc03fb6d4142a07e85d4ae86c1feba10907fb6e86417ee96dba5a04df841254bf4e3001fff0a0801fa30a08419e507da82847d85ac1f26a5b210a07ee948241fecb21907b3ee9e814bb067d4cd0480007fe81ffb07f901f6407f9c19e007fa01fea06207d8032ea060100a821104a626072c01eb32070789ffb259641078c41efe00edc960419c185148307bf93078b7f6e952414c2cccc82d03e944b800207be41f7106efd4001ff307fd01f77066e41ced7c180ffc1a2b062))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x400a6bc29320a6e81f7207aa028f92301af0a2d41fb97760af0a5f829be1791a42efc96da5b052d53cfb69486410029ab0a6b029750a3d4292f0a5d829770a5b029b70a5e029ad0a5e429310a4c829330a28c1d600a4d0293522d0a0808a81fee0a394297d060b828f00a08419b907c629072b0192c069b53d01cad6700a5ec19c1fef07de01d62582936060ec9e829374af5287736bd27b543a71b041f3d17200ba5420419eb7681029b90b307f8c2b419e506bd81aeb28b06d0769c1c74862a71b070f618a810029a60a69c29700a6c829730a6a029745a84603e346b3e22a216fa52d71b0418220eda5480403fb6941fea52190451e977cc9ea54a0429a906bb83250c2010a0ed90e1c2c10a39800a5f8297f0a6a8296b93cb82a064f2d8a8116cb82d71b072d75c6c14690a5ae10ed46c1066c9a778643b71b05c4f0b62d71b0400a5dc28e00a58829370a6881f270a0a81901a3d34907ec0287b07e9479c29a30728c9a9e1b293ca62a05dc8ab0207d8de0a1f44e400a5d029750a4f828be0a3e029350a68029610a58828fb0a2e8287f7a2060e01e2c54282f3dccc3d079c037294c100da851041d7c5e00c287a070f21b6d528151dc1ab155800a5c0297106cd90c6e8b5c6c14ac42927463200296e0a5bc29380a4ec29700a4f0ae819ef0730828e50a2d0ec01d7107180282000296d0a5b829370a2dc29390a4b8293a0a4ec1f3b07bc41c360a1d41c380a3a41c370729c6e01aba07de428ea96db54a04297b543b70b0400a5a8296b0a4d028b40a3b829360a4ac29370a5b029380a3c41fe30a3a8297a074060b01f6f07e9028e107506e06feba8219043d01eed481aab07bb82901c65d8eb75a041ca2feb7109041f73543710b0400a59429660a4bc29310a49829710a4c8293307bd81cfa1e7079e01e7a07b981df507b9c28e5078d41f6a072c93068b018274819e60a1a9cfc1c720e676200ba723042dc3901bff29cfc1eeb060a84341ee893da82a041c3f0ae071f41bf30d964380400a58429620a4b828a70a1b1ce01e6876f060942b1db82610c20193da62a04b098642805cf59e50d884281a62b71b0400a4ec293c0a49428fc0a4a02929073c15c46881ea5ca6e75b064f2a0a811ab1aca82b71b077239d6c172a0a1f4372992017646ac76373586cb54a0400a4d029350a1f828f50a4d81e6d0a2ac1eb70029330a4d028ff0a3d0293507b92e950c641067cc1a620a0e7ae9c8241063f89f400a4c029310a3e8287a0a2d028fc0a3c4293c079d028b6078a8287b07b8401950c0107ddc28e4060806942e01fa80a2bc1c1597b2a15241441b3807da0293e07abd3acf0b00a0d43b41f3deca72090403b29cc106bd01f6d066cc60a0c45c01b77072901b3700eba77041ea307ac0283297ad2c1c85eb4b041b3a06d803f658e010029280a3c42933066cc2a019bc854b71b042981f731e411be837294a01067c32979d2c10600029240a29c1dfd0a217616a0fdc93805bf372bf9ec10610029210a290292c0a1ac1ea2edcba290428ef067ec29c2824076e800a3f828ff0a3a028a20a3a828bf0a4a8292007fd8197f0fc9638043258c201069a4193c068f80194c081069a4190842010c28a50828ea079f11065dc193e107a937f0546e01f6707fbd60028f90a3e8287d0a2e829250a3ec286407fc428418bf227078d41875226078cc187c0c28f41818681c89540028f80a3e4287c0a2e428fa0a18c1ff007eb150fedc380428f2c3da82a0470a0f018ef0a1b450a3981f818bc224078c81872edba10904187806190887fa9086413f617a92c1 (cond (Nat.blt j 19) 0x4af41f6e0a1fc1df20a0a1500ba8510402e9d581cbae75b0402e1d501062d0500c983704a9c3b720e01079cc1e6b08293d0a6b138c1be707ee41e75079dc29f7002a340a8d429fe0a88029f50a8842a360a8881fe50a088ca51d93d4297a061881d26078dc1eec4390a39828ef0a8f49ec00a8cc2a340a7f4297d0a6dc29ff0a7d02a200a88429ba07f901de82b50fb26f0bf36a14293b7680a084ca0394036e954176d0a5e36d50ca410f4068d17e88542710b05d853a82a5ad090fc002a2f0a8c029f90a7c02a3b0a7f029fd073e41ce70c1c281ba1bf0a5d5aa41a8d06b1f1852b10b041c2b002a2d0a8b829f70a7e42a390a7e829fb07ef8021948c127e009652404258842010978cce81f2d07eb8bf82a37074dc7b818270ef0f67650ed001eb093c862a059a07b1fa43c4284296e002a270a8a029f10a5c429f30a7a029f40a8a429f507ee01b37181aee86cba5a04292506b9c1ead2fb136a72b10b04292d0a5f3236e968167e070849d43b6152011e5275002a220a88c29ec0a69829ee0a78c2a2e0a7bc2a240a7c01fb30a3e81db72a40a6b403b2e8c111fa43c4bc149588d5f8ae41ae27332f12f20791e94e64bb7e01ea0c283a3c1e372680a8a428bc08187e2fd43e470501e2b073ccd0a7e829e307890007bc01eb84e7301e2a002a2b07fcc9c10f0bc4bec1a2d061f028800a7f829ff0a7a029ea0a6fc2a2a0a7ac29ec07ebc29ed1128c29ab1fe4a406e812981ea50c9bc8e4be4bb12b05b836e152014a632926f0029fc0a7f429e60a7a429ea078f01e240a6ec1abf0029fb0a7f029e50a5fc29bc0a89c29e80a7a429a227d0a7b00372e1c1078c0e301dc2a41e241018770a7ccc941dfd077c0bd829bc0a7850dc32e4c20107fb40250c081102cc00a7e0297b0a78c29b80a5f89e41ee707abc293e1ac074c4cc82c870c29be077b480a6ea18e94ac10029f60a7841fa60678444af2ad863d71b0724f5cac10a6e48e804ab2a82392640029fd27307f949890b81d498d0b41dff69486414aa0a6dca9819bc0029f00a6ec29fb07e801ce1b9da54a050acba4af04f81e6d4f507af800a7b829b90a6b829f907dfb6950c64106ab418ced81f7e141fe023d4292e7086b01e6b4f307af000a7b029b707df09b429e40eda768041eba32617f0a6c48f019b6c8eda5a0400a7a029e90a6c829b40a6d429ea0a6d81f7926a077d41df03240a7880369c8c1a8652190429ad0a6fc287827e0965208048b019b107ad76e14824123627a0029e30a790292d0a59c29a40a7bc1d650a5a029e50a5a41ea207af4292e0a5a828bb265640361d48133327d2ac2fa7fa063c9d4f6cac175d963a0419b70b20a5d419b1062c428233ed0a6c829253f438b0a3a36ea152411827a70a6bcc806dc1ffc2f917706aec287152532b0a39000a6f829bf0a58829aa0a5fc29e00a4a428b60a394798ca83881b2b1e7066ac1b2c1760e50a1c0c801ffb3682ff0a79029aeb85ed4b07aebf5ec1c9feb8a0400a6e829bb0a690293e0a79829bc07ad08f0a836e950a4117c0698198d8ac1ababa5ed4b0579c19a51b33240a2f57b17b87ff297b52c122a0029b70a688293e07687fb6c864100db712041aec0029b30a6d028fd0a4dc29bf07af429b507ab428fe072c41af50b7189e5de5ddc28b806bab6dd4c64100db975041aaa0a1bfb6d486410a4c01b6c5230a781db69d6811311a6 0x41f2b1c30a7f01be3078841eef07880ce8fa4283b0a1b8fb01bfa078d42a36070901e62da8eb7b04fb81db13f0077bc00aad02ab50a9f82a380a9fc2aa00ab802aa107ef82aa20a8ec2865078d4220cdcce0f9c1d343ea06fe10ec1faf075941c22078e81e6006ebc890ed41db53ed07f902a283ef07b846905c41dee0ab901fbb077841fb907edc00aacc2ab40a9f42aa00aa841be0ba8652904f9400a9c82abd07b98187a07bb000aac02ab10a9e82a7b0a9f02a710aaf02a7d0a9f9cd828610a3b01e66063ac433433a3e30952108041d2f3e63e43e506fcc025508413e806ff01e33078e81f314333e706bd4fa41a20077a01d790a7d50d41fa907cb41ba91fe002aae0a9e4283e3eb771002aac0aab42a760a7d82a300a9dc2a780a9b42ab80a9e41fb60a9e82a337320a0f41e2d7bf005321204cb1dec1c7232e32f3310c3210804cd01d2a0aa801d3b33567a0e8078bc1e30078c41e33078d8f881dab068ac1b6c5f3076b1fc01ee607ee81ea40a3b429e45828e607980193a3c28770a9e4e06e9470e507990280284307fe02aba1b407adc7e81b6b378482cbb69c42410b2164002aa80aaa42a720a9d02ab40a9d42a760a0e41f7807d80032e1881062d47de1b69d68107acc1f6f0aad843b208507fc81806945c0be00778147c018800aa942a700a9942ab00a0d58f41eac0600aad01f6d07cd3b72e8641141f733af10af8bd4dc45b5d07fbc1ff0fea7209041f38d8ea75a047b1e002a610aab05fc7bc1fec1eb07fb41f36002a600aaac1fed52fea85219041feb2f007fa85f400a8f82aa93a80a28829257e62018fa379002a7c0a9f42a3d0aaa029af0a6c0dac1ffe36c952a71b043c82aab1a50096526041c4207a898d0287f0a489f8c5063dcdd800a9e42a7a0a98c2a3a0a9982a7b0a99c1e2e079f03ca18e9c6c106dcc3c81de5079d81bba0fc9438041bfc7ec0ec061dd2cc18760fcb938041aaf0a9c81f2e002a750a9d82a3f0a6fc2a610a8d82a620a98c28260a5d020a5f41a630a18cda829300a6ec1eaa0628c1f2d002a740a9d42a3e0a6f82a600a8d42aa00a9841fb80a9882825078a429310a4c829f40a1e41de1101ba406cec1b35369164070661b6e968107eec2aa307cf06f81f7a2763ae96812893c00a9c42a720a8ec2a3d0a8c82a7d0a8f82a730a8fc2822601933063b960aa841f2140c0ac07fd42b419e4f194a81067073a450c1f73779075f47c403b26141061b04b07bc4ec4d44c818a17aa484d06e84c4006700dc860043981f36060b86002a2d0a9e01c657c7bfb72c424107dca14b2c6c10dc85480400a9a429b20a7b02a340a7bc1ff92ba1320fdc868041f6c061d0a0768418751b23a2137104881fec120121002a670a6c029ea0a8c82a270a7b429ac075881fec00da862047c01fe8075fc1f2e07fa8e801fec1200c3fc3f8693d852a046bc012c144841f3b1ae002a630a6b029e60a88c29e91610dc9308046c01a86b03f367adda810c29a607f981fe307f941fe70fa07ce218edc6c1002a3e0a8fc2a280a8a829ff0a8ac1fa20a8b01fef077cc1fe207e99da8784192412e06499de41a7ad50ca4112007bd44a41f3f061a81fb6002a3c0a8f42a260a8a42a3e0a8a81e640a6cc1fe0002a3b0a8f02a250a69429bf0a89c29fc0a99c2a280a8f42a2907fb01df0)) (cond (Nat.blt j 21) 0x57a81fe22f8537070f1294293a07e84c7660a8bc1aea06a94b1c80702800acfc2b600aca42ae30acac2b610aaa82ae70abb029f10ada5290f0aacc32e9d2010cba71804032e9d0147d43c06c881fba00cb756041fbd06ae01c370a4d41f7c1c2a2a06b941aa00edb858043b150e0106900ec75407b3f6d681671b54da2b059d000acd82b210a8b99ac1af00a8bc1af24a4b87da4b076dfe92c10ec8728042b3b002b320abec2ab50abf42af20aadc2ab907a07ea01d2a07ffc29ab760073e4297207dc82b370a880576306ebdbb01b310a9a81b320ace82b35fdba749041bea53a742a041bea06f9f6ebdd2c1002b2e0aac42ab33af07607e915d1d841cf006fe42a66002b2c0acb42af60aac02af80abb42af90acb82afa0aac82a770aad02a243ae07607507e8c1a370a5a52d81f2f3e8da8542906a1b50ac146b0a5a0194283b0acc0fa029f90a9f8296a07dadd4f506c13e846c074d81bbf06cbae9ff52c177c06bd41bf40acc82a6106d002b270aca02af10aaac2af20abcc2ae80accc2af40aca42af50a9c82aae0aabc29ff0aac02ab10a9cc2a7407aa01c4283a0700690084322041d3507984192c0aadc29f5481eac0c96418043259020100c9642042a620718c1c670a9c40195048100654020429e506bb81c660a9c01aec14293e07c92a1354ec1da86419051811c590a9982a73164b86ed5b0459000abf42afe0aa842ae80aba42abe0abfc2aa30aa9028ae0aa942aa60aa9c1ebb0a9a42a6a06706607dd01f7207dc429af78036e8cc1070a029e10c2a706fedba730905a002afa0abec2a7e0aaec2afc0aa802a650aa8429f206406307dc4fe9d52886c1754a10b05688a99bf8ac0b9d3bc2b2006af43fb1920107f9cac2153686c1002af50abd82abf0a9e42ae00ab842ab60ac841e770ab881fff0abdc2ae30a9ec2a7d07aa82a7e0a9fc2a610a989f0a0a1e07db01f6a07da41ea30608c1d272c1ff3dca6529051ec1fef7b600cba66041bfa77c067fc18a607dd5d96e8ac107dd5ef41f3007cc9bc5be36e3e9ec100ec8640430aae029a2c9edb6a04a9c4001cb1ecfdb6a058aed9768ac1002aeb0abb02a6f0aad82ab70aab01eb50a9c42a360a9c82a730a9d02a7536d55407d881ce40a8e429f213f0a4942a3a06baddfffb694a4100d7533050edbe9d9294ec10fffed532905be8036e9dc1c96ed5b076dd4ca410a7a5be1be82aac6f90739800abbcd07fd829e60a795bb000ab882ae30a9982aad0aab82aa30ab902a680a9a42a6a0a9ac2a6c0a8b82a2f30b07ce41f3707cd82a210a2cc2974754da3b07fb68ca41002abf0ab802aa90a98c2aab0aa802aeb0aab02ae10aab42a650a9982a67361241ff2201f36067a81cb80054323041de0076981a3f07b842a3207eb01ca606dfc1fb9066881ba507ef1d8dcec29e10a8d41abe5206ed6f0076c01effbafd75a04296f0ab9fb3eea2816f00a7d41ba8002abb0aaf02aa50a8942a3f0aa982aa70aaa02aa90a988286c0a98c510cfcfb8fc41bff07ed81c290799c1dbc068f0fd02a2f3f63b01eba72b71b041df40a789cd09f81f2b07cb000aae82aa30aa902aa50829ff076901be633d3ec077ccfbc1bfd0709c1e653f43f2002ab80aae42aa20a8882a3c0aa8c2aa40a9e42aa507f882aa60a8f82a3f73e078e4ce827eb38ce5ea01c7f33b33c33e33f3cd881d380aab81d693630f66a8078f81e60079841e6307991df41db906de81dba076801a3962107bd11ed4c1ff81fe80a3ec1aff07e002aa208ce0c33e002ab70aa802a200a8e82aa10aa882a770a8f028670a6b81f2d (cond (Nat.blt j 22) 0x10f10f007ff9d0acc826dea4196f0aebd0fc1c25002ba60ae9c2b2a0adc82b670aec82ba80a3a82b2c0a4dc2b2e0a9f83c03bc1ffd702b316b506ac9663006dacdfc2bae075842b607ac071ec29a00630759400ae982b290adc02b710acb02b2d0acb82b2f4276d3a8d0a5fc1fe6070a420ab902baf0acd9c882b37641b260a78c297e002ba40ae942b6e0aca02b700ad942b710adc82b2a0a4d42b2c0ee0ed07fec1d7d00dc965041fab14287367006bc426b206abc37a90ba4c7dc1b680a2842b74064b400ae882ba30adb02b260adbc2b700a5990903b03ad80a1f560a280196a0a6f01cf7002ba10ae882b6b0ac942b6d0aeb42b6e0adbc2b270aca029320aca41f224230ea07fe170a6f41ca84750a6fc297a6e706c89aa41c6d07af0287f52507688192b061d82b6907f85e83f6e14a410b3002b7f0ae802b690adac2b600adb02b6d0a4c02b2707c810843a1ba01c250a7801eba4fa86cb85a05cef276e16816ac0729029bb06aa4032e19010a1e82b0192f09b881fea061c42b6477b0ad0af002b7c0ad942aff0ad982b670acf02b210ac8c2b240ac942ae70aba03943901ff207fc01fef0bc2c1f69c65da2b042bc2b627790ae002b3a0ae9438c28ac0e23c2b240a6d41f2f0a9f02a7b0a9f41fbe67a002b790ad882afc0ad8c2b640ace42ba40abf838828ab0e107fbc1d71382b230a6d01f2e67a00654320418280654328041f220acac2e950e010ab901df5074f01bbc0c2a780a9dc03b724810a9e19d400adcc2b740abdc2b3f0acd02b7f07bd42b750abe42abe0abecfd42f428a60bc07fa890abf829ac20b07380c469142a250828617756fc064ec1d3b0adec1da03f10ade42a2b002b720adcc2af60acf82b330adf828b60aaf429230abe82a6a0bc0bb202afd19a8429b0069f81a7f07cd7fb6882415fb364071b4da81d2c099dc296b0acac1d3007198e002e8e7764be06ccc2b65002b700ace42af30acec2aba0abdcfc42e454b45e60ade5bb3fb2e8a4106a9c2b35071a81c630a5a02071d429ac069e9ab01cf90a59dab9dd01b3451a06bac2a3d06be01ab3655581f98002b6e0abc42b2e0abcc2d81fe4074d41c320adcc00adb02b6d0acb42b780adb82d8287f0b5082af70a6a01f220a9c0780e8c29fe5e366d002b6b0adb02b350aad42aef0acd82b370acb02b770adb42af10aad828fc3ed0b50a1f82d01fe2075901c7d0bb0a6bc28ba066982cc2e42a760b14a90a90a6902ae20657fc07bdc2b200aae81a3c074c820a9c9ca1ffdef06cc29a246a06fc82a3a0a5e9ef42a227e0070842a707bf002b6a0adac2b340abb82b360acac2b7607bb02b6c0abc02ab50abc82d0287d0b307f841d6300c9760043b71da0143e74a07f1f65aa7f806da41ae5242b7210283676a0a7881d300a6a42b70feda74905ae82b6d06fb99ed742090429fe002b650ad982ae90acc42b260a2a42ab00abb42a3d0af0ae0aae48241c6646506cac1fe3069c97bda981fe72fd33e071841d200d9ac293f0abfc1d24070ea576dca81002b630ad902b2d0acbc2b650ad00db87105da0bc0cd02b6a0ada0f2fc0a8f327b616810a8e829e20a8c01a7e002b600ad842b2a0ab902b2c0ac842b620aaac2ae80a8e02a900aad0310546006c981fbe 0x400afc82bf30aef02b760aef42bbe0aecc2bfe0aefc2be00ade02b79061e029a347413b0a1a428670a80a8b81a2d091d91f14945901e72529527528074d85954b01d6007ddc1f7e0a1d55dc1eba52b070e54b41b6407cb01ebd0ace41ff50a3b428710afacd8800afc42bf20aeec2b750aef02bbd0aec82b760addc28eb0ade02b790aba42b7a0aded1cc4ec4e828680a7201ff30a8b81bf0fda8529041be0fed8529042a2d060801eee0aed81be00748c1822066dea17b4ac10c28ec0acf02bbe0acf42b7e0abc82be2076d42882b7f0afe01b630aca02ba0071981dad202a7407ad82ba30a8bc2a2e0aaf41dfb531ea7fd4b0400afb02bed0aed82bb90aee91b95cc18eccbea86a04197e002bea0afac2bb40adb82bb60aeac2bf60aedc2b6f0aee02b700a5ec2b7246c1340a3f44cc28610778c2b79541a66066cc2be3121481dc223e07fc818f90a3a028e56f906bd81e8de019790aec000afa82bb30adb42bb40aed42baa0afd42b6f0acd02b700a5e82b710ab842b720adcc4cc4c81f6f074b42b3706bcc1d2e0ace01d70076c02b2319be02a270a4a41af506bd81e428686733bc06be42b2e342ba80ade4e076a189c2bbe0ade81a7dc9d875a0727a9d6810a9b41baa382b7937506da029c2b7c06dbc2ab606e882ae0ed7fa4b06e75d0a81002be50ada02baf0aec02ba50ada828be0adb02b6d0adb84b84b4283b073e01dac00da7500450a891ea82b78102b281c2b73076882b740a6f02b750aef41e6307291db41c2a075a00150804106cd032508201002be10ad902bab0ad984a84a4283766e5fe73b0abc41bfb072855e07cc2bb5002be00aea42beb4611290750aab8206f8d7cc2be40a0f99b41c760aae41a700aee42a6b071dc1a73071e41ab97a106fcc60aed000aefc2b620aea82b7f0afa82b640aad84a028f11270a0d41d02b690a2ac2b2395b872a0402548481075ec1a700a6d41d82bb6077a41c2800ba704041c75071cd8f1df42bb0b9da42a0400aee82ba30acf42ba40ae942b7a0acfc2b240ad842ab10ad882b6343b1231220a0c0184207cfc2af80af8c2b270ada98b82b280adad98c1da0078e41ae54b94fe6300a6c81d3e073071e81de60adb829fa63b0aaa01c71002bb80aee42ba20ade42be40ae942ba643a1220a3ac4841b82b630a7d01f6e0aaf08b01fe00a2dbea194a4162c0adfc1ffc6b8002bb60aedc2ba00ace82ba10ae882b770af882ba30ae902b3c0acf42b3e0acfc2b600ac882b2307cdd0e04803fc282d0a0ac282a06c6b90a495f060d01ce224194c8201095320804014c80810ac86196e8ec11ee07ce170abe53a019650d599a0a6b325768ec107ee41ff20f20a2b81c350a7bc286d6f7002bb00aec42b340adec2b7c0adc42bbc0aec82b360ace02b390ace82afc0abf43e828e30f90a09c28250a091d0a9881ff00f163eb65da3b0438400aeb82baf0ade02b320ade42b7a0adbc2bba0adec2bb00a3c82b7c0acd02b360a5cc2b370ace02afa0abec1f2f0f80a3843dc28250a08c28220640ace41d750054327049682a3f0ee1c287d6f66fcfa854390429ed854da3b041dba07b996f8e901ab700d8655042b3b07de02b3a0aca003259001082b6f062e0cdc00aea42b720acb02b740f107cb82902941cec0ade0cd42b250a70a8073b42bc00ae9c2ba80acac2b730aecc2ba90acb42938429)))))

theorem ok : empty (outer blk 23 620 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 620 24 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1418 : CC8.value h 1418 = h 5 8 10 := CC8.value_turn h 5 8 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · have hx := x8.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · have hx := x8.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418, v2493]
      cases h 5 8 10 <;> cases h 9 11 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418]
      cases h 5 8 10 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
