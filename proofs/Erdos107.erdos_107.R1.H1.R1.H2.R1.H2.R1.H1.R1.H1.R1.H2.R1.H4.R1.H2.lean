import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1644ba12e58e811740ba743804210c8601743962b075950ca41f654329043b65d201ca7d65b0765fd96c11691ac008c48ccb5c02e9d081007ec8bc8c06cc7f48c4032ea5411fe00321030594c842410a953280421d4ca0100954310401d50c4106400cba75043b72de01dcba909043dc0372e8c1dcb960905886a42c1876a90b061daa4ec1874a93b045fdf0cb732804a1320cb7548044c82c4407a1e774b962a045d43b2dd201007e87a07f2df659681cbad96b043b6dd20174ba62a0401e11f51f61791f712700ba752043b6dd6010ecb758045affb650e411bbb87d96b06df658e810edb858043bc3903c03943c5085d82c10cb742806dd364ec1fed9309040258c041421930b041e2df650a810cb72180401b11b21e51e61691b316a1e71b516b7c037259c10611aedc62109044f0b084cdc0c2c05006b86bc78878c59859c7905a10131061321760b054c5d82c10630a97328043a1b0eba858044805b403fb2d01fec96090420bd06b0be0e40bf004882803b25d601065006946986e46e84f44f86ec4fdd0eddc9753904025d4dc19753109043ad52a58a81973210904ccb8760904488f543d03d43dc2e1086010fa142fc3801842a58c6010aadc63109042aedd718ec10ee006bc5f05fadd718ac10f6eb7fd6b043dff5884241c75d62b0401a90f9076dcb76090401731a700dc963043d03d43d801711721a51a612917312a1a717512b0fe0f7d962109041c772e1da410f2cb87639072e1d0e410edcb5807f7258241dc964390429c80a97548044302ac2a82a42dc6ba7ed6b065d758ac170017b0730ad0750b4975d63b06ebb65e81005dc5e45741c42f9cdc9730905e0bb1280ba542805f548732a04180013f1601731740f71610f81751630f9074dc96309041d085d8c2810790a97218042d5086010a54218041c421d08601cb85439043ec292d729d2811b72a1da410eca858072bb65e81ca7ed6b04824a126004c859859c4d04d83b729601ebfdcaa043fae1601b87ed6b06e3b65e81ed62109065d358ac1c97d62b069725d281004f04f44f9587a963a0550a25b25f58ec1b8c975a041f83ac2e95020185a963a05521cc2810ba85480401341350b81360ab00cba870428c3fb2e2010ecb858043b72a201dcba9390772e9da41dcb76390772dd0e4100ba85204496152a4ec100a75310584c18c90a963280552a58e8106ed63210907d8c84241063ca5d63b0765fd8ec10eca548041f001211220a512307896321090551d8ca81085421805085cc2c10ba742807729d0e41581d58fd96439050858c2c10a964280400f70f807b0f906e24adca753905d6a58a812421d48601254858c2c12502c1b4a003c83cc1d83d01a401d8c001dca7309049754a93b05d6a58e81087542804a6542109041982dd086010eca74805d2a58a81003a01b03a9f0ba7548043b29d601060fd9730907f658c2410ed975804a0038839003aea1010eba848043faea2010eba5480612a58a81bac975a043ae10a01754963b06e31d52810eb7548071d758ec1ebfdc7a0400a10b500dc961072df65ac1b87c96b043b72e20101407e411183b659601cb8d96b042b032e0c601b8d943a0400ab3c2b4032ea4c1074fd96409072ebb66c1ecafd9b043fb2de010029429c29d90e010a96438041f01e00181c3fb6ea64106b0edb87806e3659681001a81ac1f81fc000023c10098763041fb2ea5da4100b8754042e1d4e010ba8758042e150e01537642a076a1d82410eda8580616a5d28185a964a06a14c824197432090580b85318042e1d0e01537421a0661d08241017000003f041a81ac1b32ea1da4106c06d75a872a043b69d601141b82d50c60184321090500a984380403d0063064481941b2d725d2819742109042e1d0a01987430904a07643180429d0c6019864309072e9d02410a864280559642109056a7d964a07fb65824100000003c1000001f0545400002bc10098765054000009f06618842413da009864104021909419864109055dc964090429d90a01327641a0650c84241ba7c96b042e9cca010eba758069f650e81baed98a07fb65024100000017c1000007f04000013c1cba8409072ea182410a864380590c842410b54328042a10ca01b5c984a06610c4241 0x10a0786707060879632a041f83aa1ca011ea3b71a811403b03b13e43e53683b23e61b73b406830c98e37c2220a50776a1e594e8107a6cb941ed7cb87539077194c241217530a0403ab3ac3bf3e03633ad3e11b20630a96528042a594e010a9654804019508411b02f000964250450feb98804becdc41e8f44aec1c4d3b71950a41b9edc6a0403a23a33b63b733a33b3b81a933c202a5d4e012391ae2b734ac5d5318ec1974c63b06e5f18ec10edc758052dc7f63b05700df0ec0df5d524cac1241981be61f196c187b965a0661f18ec1654c32b0718c84241dc3210904a86e5b70ec100dc8e98e9cca8dd0ea05e4dd81f61ea5928117c0e8239975c63b072e5d4e410e91e1974c62b065d718ac10eb974804ab472aefdc630904036a36b37e37f32236c3a017136ecb98769048c82d86c03ae61601b87dc6b07aff726811b8fdc87690615318ac10edc8580403623633763773642fb378366067129dc9876904190032ea14132c1e200cb875047c4b887c87b438803725941c962109047d0cec6bf71950e4127900c642506e1f18ac1b87c65b06ea3196c1b87c64b042a1c86010a87548042a1d4a010a87428047dc1981c85ec7d82a14860123f2602adb85c62b042b07e0a8eea318ec1b87c63b0403725dc1d972109042a1cca01dc7210904025cc94117e00c732504290c86010fe0a8321806e931cec10670e2101d03c47e725fb5ac11c3b26160107100c8ccd01c83fae9201854963b07fae1da410eb85480402fe2ff3323332b63203213343220098653061d88424100621030438a61d842410ba86580402ea1c8100a8761061ea596810fc006321004018c84810063107044ff2ea4c2410a932180419c01d50cc1543761b0550dd8ac12341240043210043a838c6d401d509c11b7258824117c26e2f813026f0dba758043e849c9f83f4700a63250612e98e8100b9cbecbf09fcbf41907847d41d81946b836ea120100ba842048e81949e43b6e1201db87609044a1485d82c12e00a95218049b82ec5cc9901905ded3260e810b54f25758ac1b4c953a04e0ad106f802ea1501202e9506010216a58a811b80b85218058b8ed95a0654f58ac101520c8681854962b0660f58ac10ed98580402b11291a2feca769045ec3b2a120100ab8b8c998ac0ac81d41e44e068403f6594107cebafd9b0402ab2ac2bf2e02632ad2642e12af2650e8754804588021d50811f10087544061fb71a811a71f00f916f00c63250422a42260b50be0b60b70e30e20b923a0e50e400a94a98ae4ae88f4a9c8f8aecaa48fc8c88ac4d80258c9c11f017e1a2087321804214c860173a962a054ea58a810a4b74c62b041e04c48883b72d2011344c70a97438043add0e01084d44e45c45c802b027d27f207c491241fa2c496e31d0e81c74d62b040084d41e47b41d87075009dcab09e49ede0f725cca417c1845a44bc7ac7b851f0073281d0048712e0eba838047a60ea58a8184a963a042e0c860106eb8c973a041bca00a909c49cc593fb59424112820ab8c974a0418c3c019079419402a02a11ba0680eba7480402e9d1011aa0ba4218046ab59484241c97d65b05a0690edca48045ac4dc716d325ce81009743505aa8c974a05a6c02772642662452eebb596813001340613deb84c63b05c008f89cc98098850c71090eb8538044c0013074b68d64027023d23f0062105040365d541973d62b0765484241fed62090693254a81b8ed65a0727b596810feb848043b25d20184ba53a0765d0ca41300b8ca74a06d329ce810af0b432180468d0e1d4a810ba843804023c1e023e1b33c4a86b04ac3b2e120112c) (cond (Nat.blt j 3) 0x7fb594e41507ad5464a8d652a0519005215221695355364b95234ba5245372254bb287a40319494100dc65305d2594a812b10a9741804ac505d942811c865942811390b84108041a612a486810cb013e13e54b53e93ec7f0537b24a2c4a8d632a041988619428130aa4b28c84bfc052a42513314aa005285294f62a84701352fd2ffa75d63b051c5186ebb71e8101498dd0b8212a4ca810eda84806a1758ec1a8d653a04bd8be1d4e582c13a8218530a04efdaed9f63b06a364ca81013a13f13f52813f801d50d41007542504ff1d5258ac133a2240096325045c0fcd71b63bf3a51b93e04b04aa22c3e43e285a932a072ea58241321960b0404e04e11284f44f54784794f647a0a61a50b51a80b64280095433047c0dcda18ee8fb81801cc3fb26201c97ed3b046e7fb4c82414f25f4cac137f3a0012e93bd2f12f81b002150cc13a23ab3ac3aefed64390423a037e552ac590eb8184eb018c04b74eb4ec46f4ed2ff0087422046912882ea10a011803718cc12cde0fc0021c84813f00ba8218042f072c6c91cc02a61401013913951a139803218cc1ba9c63b04aa84c63b04ee08f3fb6a5a4146da84d63b07fb58c2413e6218630a06a3590a810ca82180404a62fe1a7185e003258cc1b54c63b045e4ffc3ad50a0100a876304658df804a14b54b64394a34b74a512d3260a763280551d8c6814d13680eb85280403ae15010087522043ad506011ba46e0eb5218046006421204d85d258ca810a2fdc963904cebfb658e411bd33a1614623382ed012a852f02eefec943905086582c1b5c942a0404a63ec759642a04ccceb004a34a44274a53a60b8542804da8fa41e0cc4eacea8046d46e4a14a242546f4264a3471427172fec973907f725ce41dc974390403b7244116606b007642004ac0dfc5a10a81c8caccb04cd0d0ca8afc04674680af47b47c3ff46947d3f226e00dca950403b725010edc938043b7252010edc958043b725e010edc98806ebb72681364c932109040325cc410eba6280418c1d950a013c3b7192010edc658046ce61f71ac1c6543090469b26150e4136d0e85428049f71908424100e8754043a1d0a010bb2e6cb964390485d0c281879642a043a1c8601010b50b9185188f950bcf9918d0c4f9c9fc3c83d2ea7196c10f40a9542804dce55318ec113bc975439040318c9c1c987439042a5d4a0116510df03fae96013f1cba5439043c8bac9b004234244374383bb43922a0bb0cfbc3b03b83c8b9e6170cac10b80bb0bd010850890d50d8ee4ee90dc8a0eece278ca8543904cdc9a02a5d0a01cb97439043ae5d6010b8fdc6439042caa3190a8133700f950b90bcec90c08841c002a6198100ba961072ea58e410680ae084a0cb428cc9c1e01e41e81ec2b01f02c803f63f73e142a42b3ae3f83af42c1fd3fa3b02ae0633e20edba88043aea0a01369ba9dc6b0402a6088100a98420498c294a008754604cc4c009743104698c652a0653194e8198c654a06e5f196c132d1f43341f62b307c07e0a10a00a600ff8e890807c4a0910a507f07c3403fd3fe3a13ff1f0201b0707e1829003e93fd3ea070ca87539041921e5952810874328048141e8283f71942412cc85942c1a8c632a0403f63e3074749653a04aa14421530b0403be3bf18fc8fccdd8ddcfd0794de2e5f18ac1b97c53b04a8714c842414063c0000002f04fbbf7194e41dc6f53b041d94ca01f5321090403b53e83e93b60a9 0x4a90a94cdd4cd2801f50d58e92890dd4e10e772e94e4100a54310518372e90e41255c91c5086a42c14e85700c87428055803ee90a0153456c5604675750d14c1b01b7b6590e41561562018e18e56f18e96bcb8d6e064664e8560561086bd4fd6c56c949c04b1b7d962a051c406216356365b96236376251a94e927c56d0fba74804a2bf5b41600d4d40258c14156156053f56d5355365d48d1996b11906a806326335b66345a952b56552c52d314b95b0d00ba540054b95e0cf03b6d520152f08d52e5a95aa4ff015b72f65d6811310cb521806d764ca81018ad8b16bd8b6ebfb66810fedc58043fb72201294854ed4893b948f98c842415610ba7528052cb2eb58ec1d97e63b055accbd2c72365d6810cb8548043214860185ba32a0405ff6205a35ed6215ef5203d4854883150860185ba74a071769d281c5d964a043f2e1601372ebf66c1cbafe9b072ffb6a814a700fd9630403fa59c10ba721807f9884241da7e62b0405bd5f20c87548054ab21f65ac14fbed96309053ed3f005b95ba2215ed5ee5715bb5725ef3e05bd57327143b00cb873049e91abb2e1da41b87c86b054e6e1f29ac1468cb87649050a003b72d014680fedcb807298842410764328050983b6e6201009873704036ea4419832109045989b09bd18d0e8ffaea718ac12720ec0e4463009875704bdcac97d53b05099290d8f54c842414b77c7ccecca909c08c43ac3b2612012240a81fb1ea7488078a12594a811e81fbba9ec6b046bc2a10860146c46912da8b974a051e88e13e50b7ae7f5ac1016856d56d94e568d6dda22d0ee1223c5d89a403194d8100c653404be09ac7955acea824e81e11f80b40be016c96cd4d96816d119891a81284611291f54624e04bf4be4ecba7c62b045113c93cd3c6129c86814230eb8418053dc05af57c57e43743347046f00da4deb25bb4ec1975d32b042f005aa5ab52e5ac0098631052881c43f82d03a92d8ca5a3f884a952a042993a41b01c83ac3b12d838c1cc05735741bb5a75a852b5755a91f00740751ec1ae17d1af2d0ec1d8c9cd8c0325d1013f500ec965061258ca8100c9840046c87ed6b043fb21201ec6f53b07fb194e411b71b6006c95fc1a01946d46d8056956a57d57e52156b52257f5233b11ab16b1bd1aa015a15a55f15f54815a94855f94882e82ec03190d412390e300ca633048c08ec6894c83942ea0ca01465092b8eb469c6f859c2906981e8db8188dc08b405645785794fc56657a42c50994222c26f0650a34819c2912e4be01d4f9c052e405c12e05c830ec84a632a04bd8f9405755764f956357747047117f24280286086582c10710eb821804f8ae324ca812f24ba285fcf94d9d1fdd254ca81521960b0725758ec1b8c952a04056d56e53b56f286c06c46c87e0ee486a582813610780eba21804d8aeb24ca813bc4a9dc9f63b0405694ec536feba96907fae9da411aa4a033b47933d015994cd29c800a9654042a5942011a61a71a81ee43c23a33806f43e33a4763ea0da75480403b658c100ed96707fb69da41617005c94f94fd3895801a41feea7b5ac106974a932a043b69d2011d0d81fbb5bd4ec10af759632a041f45c4ae41d05c0ea003194d41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x17636e66a062a1d1da16a50a815a46ee2252a42766692a601d81d85b91d897c1c86582c10ed97280472e1d974309065d358ec1b5c972a042849f8ab919c7fc03ae95010097527059f807393602f53ee2807237246ee7377386bb7256bc7396ae52a7276bd2be00dcb9504af83b725a012e12e22e362616f6a56a73e5c987609055d15a0c88b3280dbb0cb15dd9d8cbaa17192c157114c901e4ee9980eccc8cd8cc89790bc006ff7327333f30ea875804facfbcdb661f192c15b03a8dc6430904bb0da4f9806fa6fb72e72f6b26fc6b37305216fe3b2009653404025d8dc132262d521579415e96a99ec595580598ef09d05a8807016908ad0367e01cb16b96e98d18cc06f672a72b6ae72c2b8098cdae4b8d5b4f81b88f9006f572972a6ad6f772b4fc58032590c12e4261ee58a8108b9169cb88f851b5afcbe19a4eb806f27267283bd2e56be46c6682f73ad01bc5c95c99aa5bcdc9cdc43210904dc96d43b06e5b50ec1b87c43b04abc3ae596010e8732804f81195adf71bd0ec16603a501ba5ba9bf5bf9a85badbb1bfd9d13c1bb4fb42e4ea97ad9b4aa8fc4fc97b93e57bc2e93eb72e58e413f23f30bd4fc4fb0e167c00b9652057b93c94bc3b6d96016f45ff255dc9c59cd7a97a461376f2d43210907d0c842415f29f50ec1d96f43b058c59c006f56f66796f766c6fb6495785fcd964309059b9a62162062f5faa7c962a04ac048006be6f26f36e06f46e266452356c4fb5254f55270ba632804e07f621940b0549dbbb2eb652c125bd6d9364ec14a16e5928149ad418299364ec10cb6428051cb6d93b057ddd6d8ca814f74ffb7da62a04a9548c06e86aa124431a90b05af9d6e90e81153cc06e542d184859880250c8c175a943a053bd3c02b2df650e8125afc025900c101afdb81b85b9402990c4108543280428616e992813c8550c2815e875ba42a053a029085d9028127664a930a053b93bc06a36a46b76b863b6a56a66b96a73a700fedc4042b82bc3c52c96a01cc1d54d12d4be4be8d8d6952acea8ead8bc0150c9813ab3ac4b60764b55a84ac4f56af5ad07740010840c14e85b9741a90b04a1c3952f01ac321d060187ba62a061ea50e814d2c8321c86016a726c0ec643a90b0406ae0e0d96e43b056d390c842415b40e8073019d9aad68d5c1d2a58e81321640b041802ebb65902416253236ad2af01a99a9d9d1aa19d87e8010c84c15a80a800643240402990941114801acbfd8c94dc02ea14015ba0a90a40a70ac57bda7e63b041ec066c6a06a24b10b24a9c5db84a061ee9928184ba62a040321d1010c8421804066667a67b5fe66867c46d66a42d543210905400965240402594981ba96209072e5882413254f2e962109058864c2c1621960b058a594281cba952904ad0ad4b94372596015be4a036a464006543104bed6f9194be4d8d1a91df72e4c2414660650660fedb88051b51ad1b21d2e4ec107ddb7e96b052a8321cca0107a3e1ee98e8147c47336cc5db74a055a41a806326336666675ea6345eb6356684393365ec07a00cb98704bc94cd6d47c8ce4ce94d91854df72ea5241dcba9590772ea5a4143f338462321a90b0518a1daa52c10fe2a3 0x51b9ed9bf5bdd8e9e80df9fc5c81bb4ccdcea58281722218730a04ca032e08601b8d932a0407ee06088182463362b63516701fb5fb8182106089e95fbde9818235f47f17a74a566f4af67f7706a0cb87549059808e9a852c1cb59888f919dcb1ebc02a591014ba0a9421804b4aa6784ad0609d8f0026109c14b04af4b94b34256b17356b325ed4da198026f63746ac3736ad6ae6b86b46b56b66b76be6e06bf7bc01ff5bddbe1b8deec025d09c10e015f94bf8c9c2f4aa003724cc1335a7c932a04bf4369c86017a52ba01f8dfe1ac1addabcd9dab8da9ac99e4abcc8ed724ca8101fd92d92b12cda951b5a91bb807e07f47f57787f63a13a26377ac4b50e44b246c6ed3611d1ea9fb71a816260fea7580616e58a81eafdb8a07f6e58e4101ee9eedfb9fbddc9ef1fc1785ef91c98b128528261718ac14a406f47267d3b546f47401ee1ee5e8dfb1fb5dc1ee9dc5eedfb96fddc91c0010841410be00976330402618cc106300964300402190c017a4718d51d5995cd888189c8848918a48943bc3903c089889ee5f50ec10e6ba9c43b0489839d2994addf5cc49b4d47908754380426bd762604f5b0bd3721c395c991ac07af7b07e37e47677687e573a7692eecba964904c8cbb9ed123a93b24ed1f25f50ec197c643a04d9cdb9ac5c88ee5c832a08424146626d0e2fdc640906e318ca8113601ef5a9074f0ed9f43b041a8b95da2a3590e812be1cbd4900fb5eeb71950241c65d43b04a3ee01e89e8ded9eddce9cedee1cf0df5bd19f93865f590e814e92bf5f8762279fed640907b5bd0ec1218640a044acbb4aa007b2754960b05d6590e81321540b0569407ae6a672b1267a201de1de5eb1eb5cc1de9dedeb9c8d5fd1f05a10e59e9bf0ce52812859f56a05a45ad6a528928d6b1e3f06a572a72c67f5ec0b45a11250096405072e5902417a40b45a175b963a043a16ddb902773721722723678018896e96ac07737747a77a872b7757767a96fe4777ad0096435042550ca010754328043a02950ca01cba9549061d6592c106b00dca910466796a972f3f867b67c339ba5c64b043f8342c6ef66f00cb852051c91cd5e9bdd0a11d15f99c56f96c9a8c3d4076976a77d77e72172277f7235eb42b43b4335bd5b15f743e3a52b436b7352e80f50622b55e06a20da7428053dd8948f9d989fdca4aa172a040adc076776877b77c6ff76972076a77d6f276b72100ba9630402ea594100ca96304036a58c12a21362b8cba643905094025d80c1009860304bb97d5b916c96d16a1086182c14265b53612003b659412a722ea7192c1427b85c64b042a50ca0137742957f29c9c2d4a9d28cf6fca8d942a04aa48610c2812b12af2b001ce1ce5db1db5bc1ce9bc5db94fdcf1bc8d4235fd2a672437c2a718dd1089e00dc64307719082410b027f67762922e2e71f85ad6ac33a85a642a046d002e149015be63062b01d9dda1badda4d94ba9d0e582c1cba9439042ad9c8422d660c94d63b049b8c942a0588c7c40) (cond (Nat.blt j 7) 0x113d0e87438044ee1d2d8ac100a76440429d08601014f41929063dc192b875b62b044a55f57fc29d486010e6571db9fc6b0402ea1c0100a76540402e9d54163c0e41311039438de8f2e9d0e410be0fea748044c800648019210629019226f30660a854380438f2e550a41a8eb95a0403a9950100eb954043faa1e01eafdc6a043ad50e01eafdb5a07f7084241b54dc2b040063d018f5063884a92b418ea7fd122155a54ccb07532180771084241653c42b0400e87528052a5fec3a1486010fdb85c42b043f7abf72681fdc420906e5b712c10018b50628018e9063a818b7063ac18b97276303b65a7155f58cd8d061c82825f45a206284182b4e2060a9391395991ac89500062d018b5063a018e9061b018b6061b418ea6bb062e0186e5b90a25f47f5060a818292d5a198cc53476c6b156f3418735e753857a385aa55318ac177a6fb3d0440062c818b3061f418e60639c186a062d0186b063a1ae418b6061b16dd2e85b44941cd2f818284bf0609d381385389c918b5095692e1718ec14255e162f6306ae973c62b0694f18ac1953c62b0650f18ac10eba538043b654e01281e0eb12815cd7adfb2e5718ac153e0eb9538054a5d85590ca1d4f18ac10619d6edcc94b15b82a550e01954d62b044f1db5bbbd908424193c742a0771fd92c10018a20628d3a818b6062dc183a06290183b062e1aa418a6060f169c014840c15e047ca8c752a05043907642180663190a814a014a56664453975388c76300c54250485d502814620f90138c18b014a461200062b818af060c818b06a10076540072e5d52415d4cff71952410ee4aa521640b040062a418aa060b418ab67c0e67bd27d5084241b97c54b0771bd52c1454b40061c418720629418a6060a4182a0629d9e0182b53713553b975c64b042a50c601254dd289295290381edfd948424135edd50f18ac15287350edc54807f7144241dc7f65b053f43b71d2015ed743c51b0400619c18684af061ec187c7ff06080187d66e06084a00c6527050dd94a815e9b97c64b065d314ac10eb973805ca93f5085942c147e001860061852a01874061d5fe01862061d999c18644f8060b002ea15c12d5f94b149f19484241879652a040194c9c14ab5274ae4ac217650a0402a1cd016ac33c4775345ed839652a06e0f18ac172b0eb9838043fae0e014f1001836061a4186a060dc183900652120426a64a40d28d09800619c186933407b4fc5220018330619818677ea060d018683f93fa61288ffc4d83aa1d2010ea8718041951adb921e5486810754218041d0c86011f2a54b62b071950ca4100ea954043a950e01001828060a51c0183c060f5f80182a7e1060f9ecd8bc182c7e24e06300032105047881d950e011a406f006421004eb4010c84411b40064314041d50c6017f10054314042150c6010a5431804015084013002a5d9810b80ba33c4270701f00bd33d0680b126b6b27a167173e26f67300db9630463b73bd3be72110384ad93892a19b8be2a7b71a810ea97580407f9060b4182e7fb060bdff59815852cd9aea1718ac166f7e44ed7d3a807f77f8060ac182c7af7f97b0060b5fedec52dd2e818346694bd4be0bb4e10bc390cdafd4fcf11fa9bc9c9a1658ca814f333a4f2ed3210904db0cedae5ae807f4060a018297ac060a8e37d0ea4a04bf3677e02ed3326be66b3407f37f40609c18287ab7f57f6060a5fdd3dc74b47774fb4fc6236244fd6276267a76fa6671a50608466a4 0x41cc50a44c00688c1b019a906d06e73607c985c42b0616590a812480019ec067fc1a20067b429d50a0100754240401d50d01441b04a81f72614ca41987c42b056e04a7f1084241130d96fc4b04be4c072b9edc4a05ac9e9e16e50a810019e10678819f50678c19e4067dc19e56e51bd5690086415058ecc0781b306372d0ee0640751019ac146d16e802a1d0810eb874805dd02f490019750675e90645eb0019bc066f419a7067c01974066f819f2066a035e42775ea62c63a0eb0edba58046ac6b06c17d86b46c4e803c00067b819bc4ab633060e86c03c2a2e596816370e80ee0019b8066e419ec066e819bb6bc0feb8780418c2da9ee196810019b5066d819e9067a8196d066dc196e067adef019b966d6ba48197051bf41b02d01929cba8529058c802e18d0100a875005d8819e1c983209069ee592810bbc9874290419760db89eb4395ec1bf06061d9da5b864a056a80066b419ae06598150c82016a55a4a4b963a0418fd6aad97fc6b0580019a9066a819bd066f819ac7b17fd6352bf0b76328054a4186dfb71a811e92b83f8c98643907190c4241515c86c9875490402e1d481064f83ae1d6010feb75805ba4f5a01ac1c60019a1066d019b5064e019a2066d980ea7548045c85fa1d658ac16eb0075212052397ad8abf0c842415a662ad96fc3b057d21ea58a81a7b965a0595370ec10eba878043b6e9e010feba7806ea3596c1ebfd98a059899d46dc0065cc19a60669c2e190a010701e61f0cac15625fd964dc3b040065b8196f064e419a20668c1926065c019a4775065c9899f8261f18ac146e0b87218043ae1ca015605f3060bc03ae6101062f819260b875480419351377847bd63e987c43b057c89e57d17f8ee4187e623564089b47f8193d060bdec000659c1968065f01969065ad9b09b58b54e1481584193c001968065a99cc01cc84816e00b618362b341d908201001963065901977065e018fb065e5da97ec9a002e1d101064dc02e611817a95c0065801974065d819d8e615318ec14d7f58f97ed7e80064f8193f064a41972065cc18f60658018f7065d1d941962063e002e1d8c100b8765044d59a51e587ae6236b743d4af62e53162466c6ba061f42b57c16f1fd03905093918888805ccf48bb418dce58d54c12c10062c58ec4a97cd100193b065bc1970063cc19711a57a3c9421090421fe62462806499ec52a88b82a5a880064e4193a065b4196e063c418f2065bdd8018f35f1224063e046b81461d4d57c9ec17d019251b06242b5001938064e4196c065b418f0063c4196e73f063c97c08005421305dfc6262063a41933264063d8294c86016b5ba5c63b0661718ec185a973a054bd7b1ea97b818ff1aa5fe2af0018fd1d3941f80063f01965063a419330659dce0193512d4b9cba6419056ad7d802a591810638459ae5318ac111572b6275226bdba4c63b0418a262c0fb5e40a98548040064ac18f6064fc1960064b41961064bd8c18f81fc2943ae50e010787f1061847808b1499e85796ea3192c15e53a60edc8480661318ac1843c62b0418f7001925064981939064e81927062f8193b064a43b7186010edc628053a93ad9f6e3b71a814eb5bcb97dc6b0403188441fc62109059b9d981b83aa596013ef5765777ca0644ec6750fe875804183d06400feb840458198fae7f1ac12818255b04ff0639d3cc7fc150c860113f6f8))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x152a761a04006bcc1b2606c9c1af406ca01af67f80e70098755041801843c018f72584241197842b1d9dda02b41a32062a418f97b9066cc2bc18fa0a85328047067f018fe853961b048061a419fd0ac1ba23e5b40a907517a72a531a059c01b01b41bb21758ec15b10b006688006bac1aec06bfc1b2006a8c1aed06a901b2162a6f54be3ab5b0851960b061d658ec1063e0193d0b8732805ce818f10a753280422aa73b2ab73c17c001ae706be81afb069f81afc0bb6bb7af0a4063c02841b402a1c80172a851a0418dcc819419f35aa001ae406bdc1af806b941af9064ac1ab86fe068b1ea0181eb0006b8dca81af606bdc1a7a06be02dc1afc47247e3fe2bd3f433e068acda9eadf621335854960b04dd61e590e81327540a05ed0006bc81a7606b801af406b89fa9fac014c8481060e18c057ed001abd06bc01af1069d01abe06bc8599ba01a3017213b2a07e7061d57eeea7596c15a087a952a04006ae41aba06a901aed06bb81abb06af01aef06af41abe0ae77906a96ea318ac17a97b20a8182a614a01bac985a05486182c122a06bb54ea18a81001ab406b9c1ae8069ac1ab506ba41ab70a898521090402a148010085325042beeb259681068a1dcc193edc96319065d4842410ad08d84c801ab6724238001aac06ab41ae006b841a6406ab81ae20a176c0639872109049bc186426e23623e06a987d65b059fddcc1ab3060b418b967c7701a2360641c01bc1c41a71ba4c62b06eb261281bac654a041a210e58ac12419efd642109042f02a150a0167a062369c95d64b04a12f6260eb721806df214a81b7c952a07217592c1564063064d4006ac81ab306a801ab406a881cc19651a94fb7ebba7c64b06e1318ac11b20eba7380403ae9d011260eb84380550e58ac173a421a04496eb2552810eb731805fa4bb7c843a0418fe6321358ac1001a7306a981aa706aa019c998010c848176a0619e1d258ec1164b4c853a042c8182776e0639fb23d96c10ec874805016644032a1001dc9f65b041921060dd4c00069ac1a7e069fc1a6c06a81f0ff12000a872204021cc9c10087320043ae9ca013c2a5946016bc6bedc6510905ff6e9f196c172ccbad65b041e5f9419ab0074212061d258ac10689c5739060d84d1ff2d321ce8173e736c87d65b04cd3aff72281063cc0069c01a7243a852a0418390eba43806eb25d281001a6c069b419f0069b95dd0accb83b72ce01009732706cf25ca81bac973a043acc860100eba34040068c41a32679069941a66067a41a33067a81a340699dcd419eb19bc7725d824176f62b7ea7e90a86528047cc7df72ea1a410e30ec9838051f07cdca5f800068b01a2d674069801a61067901a2e067941a2f0698819b7060cc1a3006799b91cc979ccad7a17a57a97accb17b17b43fb726015ed063ec3b729a01064bd1e03b72da01066b419af6ed00c987104ca7261d8e41c9876490726184241475477cb62109057a4e763ca52109057f83ae94a014792418740b6142e1d4a010b60b707ec98753905aa07986959d42dc19741e363d67427d067b1aed9c98edbfdbd692e1ce810679818736f81bb0019fe068c819b6068801a34068883887ddcad4edde55c5cb836eb067a802ea158116c4ee6741690019fd068c419fe6a400b8755046f85a99c80067e819fb068b81a2f066c819fc066cc1a30066d1789dd06f59c46f88817b43aa5ca01c972109040067dc19f8068ac1a2c067e419fa068b419fb00652100478f2e9946410b80a80f20f30edc638056ed6f1db96f43d43d9d8c3b660e0106b6ff720c986319054bd27260bc0b90054211056f80150c5410b76428041a4207206c 0x47a87d418fd001c20070841c34070d41bb9070d87d4193f174207c41b7917637528006ffc1c20070cc1c34070841bb8070d41c23064907d003aea141baedc8a040372e04100dca8104a069b41976063b018f52418e80a875380418e60e8064e45b801d484c13a44b90ec0ed1eadc87609041b7116e0f00f1070a54ea1ca811b006ed8197a6661b90f406fd419ed0eda5380419290ba5438043e6976592810fa06fc0006fd01c2812307c16216414006fc81bf3070981bf406fd418f600dc86505ee403219481001bef060dc1c23070901ba706fc41c2506fcc1a61065a9d8818e0063fc18e900a8530043062d6e1f596c106b801a7f062e18f0ecc19a0001bec06fb41c20070841bee070887846f1f1a80618c18651a906694ddcdfc18b51630e407b0e506ff58e8196f067ed8ec1f83a5c0a1c8d965a061f65968100ba53406df214e8117a0ba32180418419bda3c852a05cea14a811ab0edca3805f06bcad965a069f6596810eca538041e8329d4601caed87a041b6fed8f65b040190c9c10086435068f614a81a4d852a043b68c60100a431204506ed3e590c641065bfb63e5ac1bad864a04006ed41be9468cad964a047a83290860106bec006ec41bb206f981bb306da81bb5062dffb65924106eb91cd1911c19d41aa510614006ec01be44390ef463334001bae06ebdfd81be206f8c1b6606ec01b6706f901b3906ec818b41a34636ed4215a16a646e6734625fc064c419bd5fd06a8ffb584241009532705e72108dbdab8dc0193f261372001bac06efc1be006d8c1bad06f84681e8018742019f306e81f9bfb59524106bcc48449c785e801bbb0ea168fed954904cb945eab7c953a041c42dcc86010eda73805cea54a81001ba57ec06ee01bb906e981bba06ea0e802ab193586c1349ed88060c8e0021d09c136847806da4193516d0f9064f81bb3065e0433e335001ba206ed81ba3365987d62b04ccc1bb1ed9f65b04017326eb655281063801935065ce93654a8143a952a043b690e01001b7906de81bad06eb81b3106dec1b3206ebc1b2416e42e06684dcc1902a661d442410e70e8190d5adde88fad5ad9c02dd0e18f42c10b179819a75e7067b10a4a6ed0b1061e1fa82d819a167607e0b267a0ef0be2250095425044d41ba8066842a4874037254c17ebb7c954a056d81abf79d2a54a8166e001b7306dd01ba706ea01b7506dd81ba906ddc1b7816866412f7ea7eb7ec13006ad4192c2fe326065f0183c06a0ea06b987f65b04197c0a406b06e8d78019a15e100fed9507fb654e4100edba2041b01c1206a91be81a32571fe96309040258c0c16eebad965a06ea365ac14002590041ba7e96b0419b4063341b7b0ba75180697650e81a75d93b041b726605b774a862a04506ab82dd50a01987543905d6a192814bc06cec0364547421a041aaa00b754404006cfc1b7206dcc1b6006dd04cc1d81a6b0780b75328041a6c0fbb7c965a041c419eb06d941ec1b3a3f0372422621853960b04fb10c6582c17af060e95eedf215281a7d952a042dd0c6016314e3001b3606cdc1b6a06dac1aee06ce01aef06ce41b6c06ce8183b12b7f60b87518044d41af100752110401d94801061c829d485d02c175321090429c1a732bc008760304021d81413efd98760907e61d8241876940b043f41aa500874010661d8c2419876409041b61668cbad98b041b390ba53280549d8c681062a419bb5759863109041b23edaf98b042a18ca01066c81a38b4c963a0697658e810eda528043b695201521a90b041a2c54a872a06a6d0c281005421204010c404106b90006be41afa06cb41b2e06bec1ab206cbc1afd7ff060803b803b2e8c100edcb6043b2e1e016c1ae27d9143d802a1d481060d01a41b240e6069bb2e9d82410f3) (cond (Nat.blt j 11) 0x1068e1ec1195fd1ff80072e49e5f07e06fb028000728c1ca4063ac1cb7072e01c3b072941c3c072e41c2e0729c1c3d2785380a106bd4182b1a9065a5ef959c196d4f44ba06dac97e27f877b77176806de03e0ac93d62b0403254c01081a3b06de01a3406d9919c0072d41c38081a394331e612d1230c4880071fc1ca00639c1cb3070dc1ca1070e01cb5070e41dde881a3b0688c1a7543b00206c841a6d72b06dc81a760699c1a75068e81a7402e1314ec1068c01a79069e9c8c1a78001c7b071f01caf072c01c33071f41c34072c41c3527076c76d063c818f4067ec19fc06f9c19f1068d10b81a6e760068d43c0025509c1180261c9c173a09cedd804908bc3ec1a2e7200688819fd001c78072b01cad071e81c7c26db8edc7a041b6a00dca71041b6b76c0f90f806da81b6c068fc1a28009812bc1a31068a41a6b06be01a6c06fb41a6d001c74072a01caa00cba83041934070fc1d40071c81ca60729c1c2a071d01ca8071d8197807006b905ec5e85f0cd91ac197e065fc014c84011b5065fc19ec005310705f8c19a0066081c3c071064f40071bc1c70062dc1c3a0728c1ca40709c1c71070a01c72072941c73065cc1c29065d49901b41ae16e5065dcbe4187b06b981be5061f01be306f9019fc065e614ea4ac1a8521090403fb6d01063008753604021d4981067a0a430201bee06bb01bed6b7066a45ed7981865108a8223373b0638418e30688cff52001c69071a818b1071f41c7e070841c6b070881c7f071b41c2323e06706aec1a23067d018fc0688a12a5ce81067b01a65424001c67071a01c7b071f01bff070801c7d070848f01aaf061a43230dc97549041801bae062001c7a0719dcd818be82a961a041bad72606eb07001c77071e01bfb071e41a7306da9c86a42c11fd001c61071881c75071d81bf90718c1bfa071dc1a68071941bfb068a08d9f06acc1b2612e0697af062942a5d460172250019481c1067e1088fa8fc819f91a53018b81c1ba806e9c206f8c1a6f1fe16223e001c3e071cc8cc192006f86e31d4a81071981bef06de9bdc6e50b75c64b071d7592c17220eb752805bfc1bb906bc00071b41c6e070ec1c6f070f41a2022e5c1aab13f774066c92a819af06c840258814163a6fd52a960a05c803908d9c841a3b067b47daeb254a81bad952a0419b7066e01bb91eb0b7066f819ba066ec0071a01c6906fb01c36071a81c38229481aa67734a76276f90698c1bb80a96e183a952a042bdbea12a54e8106eb019e21b81e8068bee31952810679419e2743952b05ce590a81066d818f51b308ce819b1066d01bae06ae019b706ae400718c88c6a81b771ac060900071841c6206f941c2f0718c1c31222062902e594a013f4117fc19bc3eb06ec019bd6ab06c8c1ab6001c2b070b0187306fd81c3f071801be3070b41be4071841a32070bc1be5220241a7d062d082b506e841ba0066e01936060ec02a60c8147d5fd4be06eb818fc063c819a83ed061f8f94fc9ce594a81849653a0419b80689419b93e4066b0f9b25f552c1081aec061ac1afe3e606ac5a980061b81c3b10eac79928f550842417eb001c24070e01c3a0818e506fc04001c37070947e018e67eb00c9652040070841c22061a41c35070d81bb90708c1bba070dc1c251f6063841a73065f0591dd018f2063a01ab3063a41931063ec18ec6703e47233e7061e0fa419b4 0x41d7c001ded10196b075ec1db4766468074fc0077ac1dec075bc1db9077b4f060981be77aa068b81a3006b881b70562074802ea1ce01cb8d65b04a4c196806c075e1d8c0076d41de8077a41d6c076d81dea076e01cb6074e032e14a0106f8de95e981be4072e802e1d4412b5068a41a2b06af40294c94106da94f01d559032a1ce010ba8748042ea1ca014be36dcb7d65b06192a42c1009872504ad83f2e1e01074ddf9c1ac29c3fb71e010a77e7071fb6a3996c10fda87805441ca01abb073c0197d0719c5781c38735061ec9074e403fa5941d95e64b07f990c641001da4076e031d50a0100c7534058d5d075f5ce190a81001da006bf21ce58ac16b1f658e816b1f654e8172ada5e64b059539641a07f9904241001dac076b41d7a076b81d7c064809f803590941062c802950941cbad64b046841b2d14d06cfc0075d41d7607e568c4da53a04c936ba59681225001da6075cc1d75743852b0432dd0e0174ba52a0431d0860100c7544071f655281c7d965a04bcc1bfb001d6a075f81d6b075b4025948411bd873952b061d254ec10c73218054e71f694e817f6bf99681c7da43a05e9369398ac1001d75073e01cf41e2073cc1cf5060941821b8d952a055c00074f81d3f075c81d73073d81d60073dc1d74073a41b65075881cf806c94ccd7cc1cfb0754220a3071801ce20718c1b6e73106dbc1c6526106dc81830066d419b7069f41af74e9e652109053c01938007532504321d4a0176a2facb9d65b04021d4d0106cec3ee94a0100ba522041ab573ba52a0419c19e607e071f969c02d50941071f802e9518106ff01aec401ce806aa83f5cd9fe5d6a5828106acc1c7f1a8218750a041981b2e0628558ca00eda95058edaf65b046cb2f69d281b8da52a0432d08601069aad3654a81143b6d0e0106ca10ee94a81001d3d073841d3f0c1b2606ae212e54e81060e81b2207b072d46a80074ec1cbf074f41cb243a962a041b241ad1ab1a8072cc1b27070a41b29072d00074941d39074e81cbd0749c1d3b06cb01d296a40fedc4805cc43fb5960172e07099da41bf8d97e65b07b658c64106ec80358c94106a801c6c06bf06ecb960905f90318d73d6e83ae1358ec1381afb06bf001466b71e12e54a8106bcc8008da7e65b072369d281c4da73a05ac8310c860184b962a041aed0cb8438040074a01d2a00edba505cc5af03f2e120106bb6e365d28106bb81aef001cf0074901ca857a09bf5bedcd99f800748c1d240729c1cf1074941c7a073cc1ca30edb73804306dfc1cec071e81a6e071ec3b29ce0106fc01c7b001cee071b81b280cb7528040073a81ceb064c81cfe073fc1ca2073b01ca3074801c75073b819ef2bf57f1b62ea3a21b71b8068a69d48424100753210401d950814725a7ca87609041afa1be060941beb06bdb729d82412af069a1cd3fb6a4241072cb69c8424100a732506d329ca81b3ca72a041ab5a9b420a06a6cc828106ad01c756543209040072f01cbd073c01cf1071d01cbe071d41cf2073801c762b13a006cf8197e06db81c3f066b819fb06da9ca81a3f72b066801b7f068e818b7061854e1d4a8116d0ba852805826a06c881ab1062f01ab25c47ab064c419334650708c1ce30708818b006fddd6a592812350da752805b9c77ae06dc41b75072d9df54f44b46001cb7072e018ff073ac1cec071bc1cba073b41c622ac56c0b57f652a060b1ebddf018650098643044acb061f01bfe12d0097543054e9edc7ec4c44c0347ab8c653a041a640a231ecc1823537214d46001ce82a843e466534231975d64b069d7592c1b8c953a05afc1a6006db41f84c88a85d64b06a3654a81218540a05ff00073841c64072b81bf50a8439ba9d54b07b5bd52c1143b6a0e0183a942a041a3800b8434041a3807707f46a001ca60729c1cbb072a01ca9066aaa3595281)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x769798ac1071c45c41c2f071901de3071881de1001ee207b8c1ef607b901ee507be01be6075d01ec2c0eec1bea0b106fb01d1d079f81e7d56057a079fd3981c2a307b17a45070fc1c29076f01de200b8734042cc1be1071c42d41c6f0b4c4da83a0418feeda876904007af81ef207bcc1e7607b801ef407b88af01d30064d01d6f061fc3a41cfb54ba63a042c032d506015151cc8681d87e96b061cea4ac1c4d873a04007adc1eeb07bb01eb907bb41ebb06ef01bea2e3401d68061e02c42b43881cf4078f97601b83fb2d6010cb5438042e990e0154ba62a056643e92b0769fa5ac1063a01d34063a818eb71d0e98ac1843a62b041e760b84318061d298ac19643109041df6079d0314c4201cb7e64b0540a63b2ffb6281004074a01b38062fd59f17661281074a90881dff071fc007a9c1ea806ec54c03e02c9314025909c1528420078dd4071f44f01dfd768074a3b590ca41cb8d64b04007ad81eb707a901eb807a981d330618c1f0ae44e41cbf078a43fa59601fe92109043fb61e013802e191013c1d21d84e92b0443418bb4cbebfedaa05400dba77041a00079ec1eae07abc1e32079f01eb0079f89e01cec063c02cc32dd4e01072c4e07a0c532180418afc5d843a07176a1281843a92b040079d41ea807aa41e7607aa81e7857b6683324250778819b1062ec18352b312b072c43fb69e010c75218076a3a5ac175ba62a042a41ca8001e7007a8c1ea407a957bc014841411fd3b213137e98752090661d4ca413bb1b307a062a83fb696010feda8804036e95c1070001e68079a41e7c079f41e20079a81e7e079b01dee061cc3fb65e010fed988041cf733908da41bff12f425001e65079981e79079e81e67077f81e7b079a4b076993f41da50fba758041d6b3e821a760a055b83ee88601423bac962a072eb58ac10789c1d3506cf327fb5a810fc9758043f25d201d975439041c3a563001e3c079bc1e3d079c4dac1b663b2d98754907661d4a410fba878058ad5990ac1b21d9854290772e9d64156c060dc1c3574a863a058a40078d01e35079a01e36078dc1e6a06ce3b661da4132c06cec02ea1d81076a01b3c647539626081b3d2f00a407680f8c9c41879001e31079981e33078d41dee077b01cfc1c1b79073884c41b78074ac32a1520154b873a041b2f0fcb548072f661681001e2c079841e2e078c01b31101de90779d392a1f65ac142f06cf81cbc7b96ee23706aec1d20a5d984a053a4e941cad070897001e2a078f81e2b078b4ce41b3407b9874329041c24217edaf01aa37b60096213041c63ed92109043f2dd60100d9425069d364ac1cb7d94b041d6c001e22078d81e230789661d50a410054321041d6d23e072c1b8a14e58ac1073cfb594ca410ba8538041a2a1758ac106d8c0077ec1e2f077f01dfe33e32006ecf6d4842410bc0f70650e50fcb528041b23073b402e15181cbd965a041a01c790729c3d80261d1413a6a84d62b057a01bec36f001e27076ac1e29075f8fa1aa003b729010e200dcba10542f709f901966061800078901e25076a01df2078981df40699c1afb06ea42d168c189b06906a143b41a0183f0ee0708093af07394bcd52e94a817c2f01e01ba70f907c0a707ddafe95a07a5484241001ded078801e21076901dee078881d773e16a1076804a42f4bbc036e94c145b076156fc1be137c74ba53a06d3294e81060c01c2706db01c25cbda87a043f80077a01dfb077f01de9077ac1e02f82f6d3694a810bacbda54a041bf432df29528123e074b819dd3694a81f962109043b5d0e01a8f965a07b7ea1e81001df2077cc1d76077801df4075a4ecd9cc8feda859043e8193200dca8304afc1a33068d41ae734c06dd559d5bc1d25442b4037294c1101beab7ca53a048d1b738542a041db5 0x50ee18a81643d92b049fca78507d9989c3b21d60117e7c3cc1debecfda8a04fda7f96b041ef006a803e83dc1f6d001fa507e981fb907ee81fa707ea01fa907ea92d41cb03bc1f74d517e0f1a85d92b06a1364ac1075fd52e18a81075e9dd41ec1d9d72a1281141c2502d3698a81cbda64a049c800eda628041f3d00da861076a3e5ac13e51b2df592c1481ee30e4c74d92b045dbb3f69e810ec743804007dd41f7607ea41faa07cb41f7707de01fab07de41f7a227076e1d2e18a8106622806a06c001f750b7066065e01e731ea36596811c3b6a1e01001f7007dc41fa507dc81f7307dd01f756777640b4341e36065d43b2d520107ae6d7618a81b5da62a041da83b8edaf96b042dd48601cbeda8a045801f27875d92b045ab2fb61e8107680007d9c1f6807dec1f7c07bfc1f6907da81f7d07dac1c6b53c0709c1c2807bac32e19601071b81d76075dc02e1d841071bc1d7807be41e6c071f418f71c8066d99b1ce41d62070f8193d0c1df6064a01da207b9c1c680a974ba63a041e41e2a07ab85941d7f075f0007d8c1f6407ddc1f7807bec1f6507bf01f795380708c1ce0079c53d01cf20659c6d54071fc1968071b97a81c66074f41ca007a901ef007a8cb07ac41fc1ebe072a2e365d681065a41975065a9521c8681b5d972a041836001f746bf0f22ee06f001f3e07cfc1f7207dcc1ef607d801ef707dd01d6507d881c6333c076c01c7e6b500b965004187800db86104c072e42e08dc8079f41c41ef9079f01e3606fb178c1eaa078072e81e24071bc1cbc07aa0da002e9cd01074dc1cf2076ec02e90c01074e1d079c48c0197276d078f81da107b9ffb65da4107cdf2f65d28126822c264b4d972a050e1c8681060b0007cd81f6907bb41f3707dac1c607e96651a772807ba91805841db507b892c3fb654a41260cbad95b06e365528133e4bb001f3207d941f6607ba41f3307d9c1f35077885c04ac18f407adc4f01d6e07accdf04b01f8b0cb8748041941ee543b07b8c4a5183fb2ea641065887866150ca41075b41e87881f1c85d6e992816c032dd4016c3fb1d601b84d92b071fb61281235843d92b04007c9c1f284fc06f9c1c2a73a073078f81d4007c981f2707ce81f3b07af81f2807ca41f3c07ca81c2a070ad3ec1be6324075e018a5223064c85f819330fedca8041974069a04d41d35063e01d3806df01b7d06df81c3d062dc1a2606406f981e28070b41eb242e070bc3cc1e2c54f07999a07b881d39185076d8196b33b075881d6a062e8196a064e616e98a8100db85404193a070d836d50e01070001f41e6106ec41e6f741de9079b41cfd072e03072e4022a627073f53001eff07c801f3307cd01eb707c841eb807cd41f23070901cfd1fa070c82e90c60132a431760b041d7d064d01e34077c5d974a0419344770cb8538041936073cc1937064e41e73d97fe6b054e108681064ec1bc6e717690e81001ef807cac1f2c07abc1ef907cb41efb0708989c5a4588032e1d0116d0a3064cc19340c1c7307257917942e7aa0a51b26386e91ad071dc19ea7b91b3171ed654290419374b44d2001f2807ca41ef607ca81ef80769418b50ee1ab074c4cac2901d428c2941d81ec32dd4601077758421a04007bc81f262a14351b487521090508261d4c64143e23613c00207aac5801ec007bb41f2107c881eef07c8c1ef106fe01e2e0cb8758046075f41d31064c81d29c4db83a0418b883ba62a040321cd010c8321804007b9c1efb07bf01e7f07ba41efd07bac1c640789f13658e81077d01c7500ba754041c2a070842e9486011f3064801921064881923064906064985) (cond (Nat.blt j 15) 0x1b8ed94a041dfe6b0ca4d62b041f3600287907ff028660a1a01f3907bb81e31076e1ab81db90028770a1e028650a19d1841eb57bd46f0b57b10b0baedc5a04907bb02b02c42b42cb153b4ac10028600a18428740a1d4286207fe428760a1901d6563543e07ac81ffd073c01f3a07ca01dbe341ee8301b7c075cdee91b1df5eb802e9950107ee1300eb7540402e9d84148707ecc1eb507b9baff71681fec9769041ee5c54d62b0403b255010ec54380400a1b028390a0ec1ef0baed95a041f2b7b10028350a0d8286907fb41fee0a1ac1fef07bb418a66ed078d56f9be4400286907dd421d482017b33e22f60028320a0cc28660a19c1fea0a0d01feb0a1a0283607fb189d0c01ea407ae81f7207ebc1fa0076ec1db606ae57e41db85bd5e80028310a0c828650a1981fe90a0cc286707ef02835626073c418e642f738060941e2e0789c1baeb74c63b041df2075c5e07bd81f7a079b81eb3075b5f401ee1076b41eb05f107ea0a881fa5074edadc1f2a076b81db007894932006d881ff009ba0b0768c00a0bc28300a1901fe862400b7545041b6906da81d6d07e801d6e1802e9d581075c85a8307cb41d74075d41fe807ca41da0fdc9769041d6e075f01d6f077ec1d7200282b0a0b028600a0b41fe40a0bd8801ceb075e01d760eb074a01f20073fc1ef90749e9725ca8107cf405fe1f806be01d7c077e01d6b075b01d6f075b41f29075b81d740028280a0a4283c0a0f4282a07f84283e0a0b17f43c02826063ac03725cc107bf01de35f2063f4206d881b6342f07e803981d6c075bc39c1d6e07c9c00a09828270a0e8283b07ef8282807efc283c0a0a81fe0424079e01ebe075f81f2607c901da52e9753962b041f66b4c753a069d718ac107ab82e9d4e0106cc400a08428220a0d428360a08c28255f607ac01fa7ba7d96b041fb6078f01e654ff06cf48fc7e82d47ec6074ad2f82c01f6e0b75418042ba9f25968107bf83b729e01075a41caa0f64ac148007fec282f0a0c01fb307ff4283107ffcfe41e6d069c41fb86b3a87c96b047c1d52a4ac1181efe077bb29f65ac100282b0a0b01faf07fe4282d07e881ffb5ec062b369884241078a43b69960133200fc81d2cb4ca63a04037298410a707f801fb3a73d92b0615298ac11360b8541804007fb81fef0a088282307e981ff00a0901ff2077f81dff00dcba5041e7f00dcb85041ef3077fc1fa007490197e7c1d6916807df905ec07ea41fa7078801eb7673071f01ee65f0074ada85aac4b01d34079bc1d7c074cc1f64075e81eec07ae01de41dbcc1de21be073b2d32a0e81067c031b9146fed7658a81067c8007fa41fea07ff41fa107ffc1f7407dd81d380fecb4804b07dd8007f9c1fe807ff01fa01b50af07f946ec18bd067bc2a0007f981fe707fec1fe807dfc1fe907fa81feb543862b055810ee1ca813f0009854504ae41e6307aa6d72a1281106c02ab2f6612812b5b4d962a042a81fbe062d8007efc1fe007fcc1f7707fd41f6a07db01d2e12afd98769041f6c001fbe07fc81fbf07f84eec1e2f4ed073a018711a666722f2287b01e956e260078f41d2a7b1437538076d41f35079805804eee325928100b854404183c643d62b07f590ca41225cb8ed6b04035884c1076dbfb4842417303e2654ed2b05c8eebb25681bafe65a07b27f5ac1067d01f61bafec5a0715398ac1b7c543a04007eb81faf07f881fe307ec01fe407ec81c72078fc7b46a2e325968107ccf2a365ac11b7077a41f33067c869c1b710f912f078bc24f04b226f0bd4bc072dd3ecbcc6f5b70007eac1fac07f801fad07eb81faf07ec01cf3066cdc 0x419e50a5b1cb5c764a05dd1c301fbf2aa6a90ab6b611bbc18390a3d9ac82f0bac293d07abd4c850bd0626bc07ee05e05f45e6ebfb2281c84ed2b0400a4ac292c0a580292d0a390292f720077acf401f290a3f84804947cc40749c293cbaec98a0661358ac1078941ffe0029280a4a4293d0a4a828e10a4b1bf41de807e81bb3aff26281fec87690725ff5ac10ec8438041fae6b20029230a4dc29380a494292707ba9be14841f7507ec828a95b907da0280293c7a2066b7e590ca410096201055b3fb6482410ed8758047874d92b042a1d0e01b5c874a05d0f18ac106d8418b34ffdc7f96b041cf66be0028f90a3e8292d0a4b828fb0a3f0292f0a3f428fe0779c18240a3840361d14167c0a61f10a49d9953f029d33000a3dc28f80a4ac292c0a2bc28f90a3e8292d0a3ec1dfb4f507da41b6d077fc1d230788439c1c81dbb07ea0cd8bc4287a0a4905ad6f0287dedf965a04bc41a818e907ef01ced7299281b5c864a0448c037218411a853e5028b05bf0a2bddc8ba43e81c250a2d01ff82650fcdcaf96b041fbc2630a2e61d2a4ac10a0ec28b90a2de14e98ac185a643a041f9db5ca73a06d7210e811c1f70b8eda4a04b07c261690868175a421a042e1442010a2dd45cc82810f80028fbc84d92b0402a108c10768daa729364ac185ca43a05d8e90f64ac1b7eda4a0400a38428f40a3881deb87c965a04021d514176816e0edc87804ad85b3723e5ac107ae02ea146012e0302825104e41eb3b7ca84a046cc4bedfb6128107ea9ce400a2e428ec1e71e05710b75108042dd4c601a75c64b049a9d6190e810b80639643209044a1460c8281b5ca83a042d800a39028e50a2c828b44ae07c88021d08c1a74c62b044b02c83b448c00a2b428ae0a38828af0a2c028b10a2c92ac1eff06100b7546041ff60c1db72ad2fe40a943a01fac13b2ed13c2ee1612ec74da62a0400a2a828be0a2fc28620a2b028e00a2b81daf4a807bf01b200a19dd88a801dbd0a1a03b550e01854a92b0553698a810a1a04f000a29828a70a2a0283f67b0788c888e84400d9765041f340a0a1ab5c964a041fee07da99941f242f6281daf73c0028a30a29028b80a294283c0a29d9e0f16b0a284196607d07de02076b81d6b064dc9b1cb4bd4bb82838061d8abd990c981f235fe07fb53f41e7b601ffb06107c981ea362c5251720028b60a2dc28a40a2e028a64a007bd0283f074c9ca41f6a07fb8507be41ff66690a1941fa0076919a81fb9078841f7e07a801bc1bbe00975230421d0c20107ca0416d543960b0548c00a1f8287f0a2c828b30a0d828a00a0dc28b40a288283867347c07bc062a007bf81acd841f26076f85ac1de0101f360b75438041979626065cee325528152007bfc5fc1ff4167079d000a1ec28b00a1f4287f076801dae06edd29eeb65d6810028ad0a2b828af07ec01f6007cfc283c064bc286c27e0097425041e76065b81e74538721a041ba6141dff077e2d71d0e811400a1d428760a2a428aa0a0b428770a2ac287966a074d51cc1ee720186807eb01f3c07cec1929064e82838064ac28b20a0c81eec27a5f0074941e6d07cf41fed077dc1fe107be05f402e1d1810ba5318041df40b5321806d7290e81081f6607bec1f64077941f630779800a1c028710a0a59947b5c943a04824a0789c1f612c1b3e07d801e6b064079b4286200286f0a28c28700a1c998d1b01ee0b54c62b049bc1eed395f41d78074d41dba2366f72bf2b827962e2f05e807edd39c1e65b7c964a06df290e8107f8c1eee0b1241e6a079ad7d13dd8848c94d62b06df250e81943d62b06ebb65281)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x107307db293258a81101bea0a1e553258e8112f062e4bf41d429600eca4380400a6c029b10a79429b20a6cc29b40a6d552e58a8107f2615bb10dddc981f6807eb899419a367474b963a043f2dd2010029e00a78429640a7882937079e41e81eeb07e88ba5aae97258a811e40a2f829390029aa0a6ac29be0a6fc29ac0a6b429e00a6b829af77f079a96a01ffc00edcb2041bf707cb0283e07ee02cd4dc2975079e818a1079c81ea307098197272e0edb83804036ea041061062b8197b07a801f7d074905e0187bb4c863a041ee71b40a1b028f00b41b5501e72079cd15aa07d0c1e6a0a0dcf94e81be01d4292c06fb17c41d8e85da02a01eeb873d92b04bac00a69429b80a6e429a60a6e829a807aa9de41f210a0901ce06a30a0cdad4241d981ee94272ea0029a30a6dc29b80a69429b90a69d6b003721cc107b87fb61da41079c003b6a1416a20c186b061b042bd0828750a0a81c331ef07400297f0a68029b40a4e0407bb41e6a0a6c099c297d141a7500297e0a5fc29690a6cc293707bfc80fba548041ee22ba12b19cbdac01872101ee8c87d62b04990297a0799e9765ca81069c400a5e829af0a5f0297e0a1bc2824070b47a43fb216010029780a6b4297a0a5f0f382822070ac79c1b000a5dc29780a6ac29300a6b5db01e376e20a3c0de81e737293400a5d829770a6a829ab0a5e0292f0a6b0297a76b078d95d01fe8079d4507fb81e3a07fd81cb20a3b5b8418620a3beeb21d68107b88186016a0703785760ec8548041e63079901f3806e7380702c1ffe0029740a69c29a80a5d429a90a5ddda1a8c1e3b6310c2078dc28367f60a2fdaac1f29062d5cc4dd818a107cb019267220029720a5cc29a60a69c29740a5d429a80a5d829776e40610a3a418800a5c429720a69429a60a5cc29740a69c29750a5d9d981e31575068081e350a088ec01816a16f08998b5e071ac28bf5b00029710a69029a50a699d941eed7f30a2f1aa19bc18b207ffcdcc2a14c601721141a320a681b981f28653d21b07f594ca41078f0187b1b81bcc85ed2b05ca81801b6d0029a00a5b4296f079c428605bfc85d62b07217586c1078e02a14420156a00296873c565540261d4c1676078b862e24617e9067e8193907acc1fe6061f01f6507d99bbdaf41f205f56635ed117e029775e85f15ea5f207bf89a428b0a4d962a05c996d41a50dd486810029630a59029770a5e029650a5e429677380788d5841fb572a72bbac964a05ae9aec1f6007fc5af429296e57230029610a58829750a5d829630a59029770a59429660799d4fc1fb3078941ff23a0621920b05ac8f6250a20a3995dc03e6194143a862a04289f63b0795e51c19310a0902857f41accdc1b3721842410a25a8101d390a5b018b2068e1b854ea186810eb53180418660e607af47901ee00a2e800a4e8293b0a5bc293c0a4f4293e0a4ffaebe62c119ee41f351385f52ee0a28c3a02841b48c800a4e029390a5b4293a0a4ec293c0a4f54d81faa0ec33a202b5094bb58e828af0a2881ef0daf965a057ce93618a810fda748056815d2ebb61e811330029330a4d029670a5a029350a4d829690a4dc1e380a4e01dff53a63f079981869144077dda96ea325ac153e54a862a0400a4c029310a5902966725077c01fb0079f54f19ec00a4bc29300a58c29640a4c429650a4cdc901def52d07fd81ff5 0x42a260aa9029f90618c1b235abfeda949061d2a42c106fc457a5002aa0da8740906a1f50ec1321740b05e8400a99c2a680a9ec2a7c0a7fc2a200a9f41b22076981aba1c1b277a80698028bb7a0002a660a99c2a7a0a9ec29fe0a9a029ff0a9a42a7c0a7c4286d0a9a8183b06bec0372e4416630a2dc1cbb77507dc21d6a4ac106bfc1b200768f2ea58a41079b41ab6070d802a589c1076dc02e5d841fedb969041b2006c85de01af40a3d429e4079b02068e428b40a9e9de5e8400a9802a730a9d029f70a9842a750a98d8f428b107db01fba076c81f6f19f901b2107df01a3207eb05074dc2934067066e81af27e8549652a049b87d95b05600754300429fa063802a23063c5ff4a0029af0a6c1f8ceb400a9b82a6f0a7c82a3c0a9c02a3e6380a2b01da60084325057074e81e2e07c852062f418ee008742604021d0841441901de57e0068a828ba07e907ad50a582c127c065cc40a6a81b310eb871804987a521a0400a99c2a680a7ac2a350a9a42a376310a2941d2b074842928061f6a1f58ac1b8edc5a06e3b696815a81f7065b8c543a058ee1e950e81ba5c62b042e1cc60183a521a04c5d082810b831080400a8f41ced07f8445168000a8a02a3b0a8f029bf0a8a42a3d0a8ad894287987a942a041df806ba81eec019e97ce1ea54e8107ed0d9000a88c2a24079ac2a370a8e029bb0a89429bc0a8e42a270a6f58841d94820107652180419e6066f4f0052101056bc1e7207e901cf807df828f500d6520044077972e99524167507480a56b57607eba0e994a810029fd0a8c429fe7f100654250403550941078d57d028e256f076a000a7e82a2e0a7ec29fd5f70a1addf83066f4700874200400a8ac2a2c0a6bc29f90a8b429fb5f50a1a41cf8fed6529041deb07afaa1f596c187a954a0429bb07498d981ca1367072e42c400a7cc29f4078ec2a270a6ac29f50a6b02a290a6b41cf6066bc1f770029f30a8982a270a6a829f40a8a029f67e70a6bceec187c46443d2a207bedc881aa6ba9fc6b06ea7f5ac1072f8ff01e2b7a147300dba800419e2fc65429042878060e019e266807cec1de31a57691a60a3b81fe61a700da85504fea95358ac10a1bc6a869ddd41fec2bb66e0029eb0a7b029ff0a88029a30a7b429ee0a88429ef07bbd7a4283d00a9652041cbb072f01e61079881e63073aca907d01f2206df01841ffb1fe0a1f00372e0c11fe0a5f4207bc47f01ef30029e80a7a429fc0a7f429a00a7a829a10a7ac29fe0a7b1ef41ea85e60a0e95d829b407ae418e007ac5eedb872eb6a2c107b841c640a883fb661a416b9229987d96b0403661d417690a5c41c200a1d41f613604051019b70a3ec28ab3da8ceac1a7a0a3c81ee10a7cc18630778018eb985d64b05d9c2f48ac18ee0bfd987429041fb20e607f8000a78429e20a7d429f60a78c29e40a7dc29e50a7982c4b0a4e1e801f7a07f8019b507ae8eb418b507ddddfc18ef3a907ab41b000a78029e10a7d429e20a78c29e40a795ed41ea00b72c2c0a19bc3661d4e41736064841f7800d652507f5950a4107ef36614ca4107aace888988ac1fb22271f50b076e0710029bb0a6f029ef0a7c029730a6f429740a7c429660a6fc1ee007a9c1ea8d975429041eed07be41fb00c7cc29681a02290a3b429330a190bdf29758ac10029b80a6e5eb41e78541ef90018ed0a80029b60a6dc29ea0a7ac296e0a6e029b90a7b029610a6e829bb066a4287d67537d0a3916f418bd0a80793210a59089460a1807f85c91881f6e0029b50a6d829e90a7a8296d0a6dc29b80a7ac296007ef029b90a6e8032e58c1726) (cond (Nat.blt j 19) 0x42ab90abd800a1d82a390a7cc29f72f80a1dc28780a1e463458400abe02b2c0acb42ab00acb8293f0a7f0293d0aa942af676907a99d2a5828107e9c2a34218740a041a7206c9c1a2e3650a81002b290a1d4bc02ab300ba53205ccc1f6e069bc3b6d4e01102a64073e41910f81cfab5d964a06d7650a810abb81e7e002aef0abc02b230aa9c2aa80ac942a7a3b7d97f64b042a7b0a9f029f1002b210ac882aa50abbc2b230a9e02af100d96220429e10a5d81baf0a1802a790a7c029ef85ba73a042a790a1a97fc2aaa06b0619c00aba82aeb0abf82aff0aa882aec0aa8c2b200abb82aa407fc018bf6e80a4f0297c074dc1fac0a9b41fbc0a5b0297f0a5e01fae7fb0a6b428680a1a8b0a8cc29320054325041eeb0829710a8a440a6f8297306d0a6f029600a8fc29e70a5c828ad38800ad401d4c801002afa0abec2a7e0aba02afc0a9c42aea062ec1b7b6e40a4e0296e0a0942a260a098606c113d56d81dbc73700dca7306e329d6811f70aa889cc2aa74d3a4073e2800abdc18b7068c819428610670aa84183e00293807bb82a350a1b82a370a6fd9f828a50768c286f0a18028711000ab802ae10abd42ae20ab8c2ae407f99af8293206af01e6862192586c1541fa50f5066c41af6002abe0aafc2af20abcc2a760a9dc2af40a9e018b30a4981ee01020a9f41855a018c00eb75380480a8ec2967002af0062c018829710a7e01e69068dc1bad7000aae82abb0abb82aef0a9c82abc0a9cc2af00aaf82a7407f8003aea5417c021d91c170f72c341c390a4801eba007432504407cdcad81881d2e07799ca02ab5009852704296106bb029f3079901d77b8c753a041a310789028651c1b7c62e62d002ae9062a420689170a0cd90a9cc1830002ab30aad02ae8062a01f7307fec1ffa4b80a9d14e1d0a81261b5c983a047900260c9c11030a98829ed2f7068b156428790a6902aaeed9f64b041e3d075c01b76077f800aab82aaf0ab882ae30a9982a670ab902a680628c2ab755bfc1c2a0a5cd600297f075f028a920929bf800ab842aae0aac01fb26aa06aa01e341192a586817290e1065f41ae2002aaa0aafc2aac0aab81fb06a80a3f01b6d0a5f4296354506a981e320064107041f6f5330bfb9ed64a042e508601002aa60aa9c2aba0aaec2a3e0a8fc2abc0a980187b0709c28ee07aa029bfda741090420aa842aae302a64070848d028240a5a86e019f53400aae02ab9061e42a360a784bac1a202470a5d82868078a14e1d0681078a85a6d71d0a811b5ca7d64b0429720a4dc19ffdc9f64b041e2e07c91d7250a810019ee0a5e81ffd27a002a7d0a9f82ab10aac82a350a9fc2a360aacc2aa10a8dc1fa2061c99ec28ef0a5c8292706d8029700a4d81ff1209c429eb07fc81fb00a5bdaa419ed0a3f41ffc0a8f09e41f630a5e41b620a6d028e57f9079ff25f592c1002a7b0a9f02aaf0aac02a330a9f42a340aac42a7f0a8d418706790a3b41f6507cac1f610aa93f72592416eb06fd8293f142a3922907fe46b419ea08296f0a490296d07fb8296c07fbc0061b82970b5c973a0428610a4d4296c072e4296aca7d62b042968002a760a9dc2aaa0aaac2a2e0a9e02a2f0aab02a7a0a8c01ef62750a4bc29330a5ac2930002a750aaa42aaa0a8b42a770aaac2aaf7432109041ba50aa801bb006b90e07bac1eec0a898287d081938069b400aa9c2aa80a8ac2aa90a8b82a3a0b85328048142a3385a943a072ea5024106f94c86502c1067e81dad07edc00aa882aa3 0x1b43c62b0428650a1c028fc0b7061b028bd0a8981e7f07dcc28be06bd4f0a7981f2c07e800250c9c130707ff41df4481f2e0e8071cc286306be41e3e071841eec75a942a04dec1e2000a72120440abbc29280abc41e6506ebac942a043ae0c6010fa0bd002bac12307a9c3a82a23070fc391bc029286f1002b770ade02bab0aeb02b2f0acc02bad0acc4196c0b60a2fc50a7b95f01e6f079942a690cc98ca4037250c10c3fc2a6d0fb0a8ec1bf7073c800aea82b770ade5dcc29e70e40acd0283f0a0ec00aea4293d7660a9a01af00e6002b3e0ae9c2ba80acac2b750aea42b777710a79430719c19a8070dc2839002b3d0ae982ba70aca82b740aea02b767700a7902a670a7f01e6a0a7a42ae800a98520429fa0b60b00a2e41c65066981c350a0dc00adc02b710ae902ba50aca02b720aca42ba60add02b2a06595db829e207be02836070d0283a06e9c2a380a3c9507fc0021d4c810875318042cf725d4a41009752505d4a582c15700718420a98029f50798c29f40ab8400adf82b7f0ac882b6c0ae802b6e064fdda029bc0a2b02a2420283a070bc2aa107a981bbb063ccbbc02e10d8112f0a7b028f9078dc29383c2a3d250d8da01ded185a8d954a05e0a5801810ccc61482810b43108040079ddaf52dd8244f400ad9550a58818bf14293c1d5c44f1af17002b770ade02b650ade42b677610a6d428ab0a49c02e14d01568201e746baa75d62b052ccd801de5504e450a4fd3087431804c5508281431520b041e7a06ebc00acf42b3e0adc42af50abd82b730abdc28e10a3c51852c000acf02b3d0adc02af40abd42b720abd8193107ff1a0658028a464bcd5078a82a2e6e6b8eda7a0428e3a74d62b04a0a2f8253c2e90a9c42a202ec0abf02b770acb4bcc2afb062d4cd029324225672f50a6f400ace42b3a0adb42b6e0abc42b3b0abc82b6f0acf42af30a0f8192e7370a6aed4f18ac13340670a7c0286b0abd9d902afa53d0abe54ec34200a29c2070b82a2f2e20acacd0ac9d0f000acdc2b380adac2aef0abc02b6d0abc4192c07fdc65cb9429fd43f0add08bc00acd82b370ada82b6b0abb82aef0adb02af0a5d974a06d765d281a8d974a05cf82b220a4ad4ea5ca813fd070a000acc82b650ad982b330ad9c2b3572f0a68c0261d1c10a4b81b6a742960b0418aa0a4acae828b6070942927076ccaf828bf0d4d02af55350a691a9c49e0e9c8681008f8adc2aee0b53108054e6a0f58ac1318420a042ea0c601002b280aca42b3c0acf42ae00aca82ae10acf82b2c0ab89c98297a0a5fc2a7c85a972a043ae146010a0a01bfc0aba2169c86810a48c1da90a2a818ac002b240ac942b380ace42abc0ac982abd0ace82b280aaf829f90a6b81dfc0a7dc297b0a9e828260a6b42ae60a2a42922002b230ac902b370ace02abb0ac942abc0ace42b270aaf42828063e1c8429750a606fa0be0bf429a00a8e8fac29bb2b70a0d81a60069f41a3d0829f80a6b41dfb076882a79002b220ac8c2b360aae82abb0ace02abc063dc29f9069f552a5ca8172d2ec0a2b82a7783a972a04b9428b02e70f2002aff0accc2ab70ac842b350ac8c4d81df0077c41f7607ddc1f783290a0dd60a8842aa33e10a890292f073c029300a8982a600a4cc1cf40aacc207a9cee41b36002afe0abfc2b320accc2ab60ac802ab70acd02b220aae018f30a99c29660a999607c801a02a3700a75410772e95241439142a261029ad0a6a829395ae4ad85ba63a04293d4a30a1eadf659281)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x17fc0a3ac1f20002c220b08c286a0b0d82c370aee82c240aeec2c380b0982bbc060802a74079e001d94c81064e42aa707bf81ff64428e80a3cc297f13a0a5802961082af60a5d02af40a9e02b7637a7ba0a48c1b721a4002c200b0842c340aee02bb90b0d82bba067d429620a58c306dc068c297f00ca97004fd0fe429aa0a5a539dee029680add0296f0a7b800aff82bff0b0c82c330aed82c200aedc2c340b0882bb8067cdff02a70079d01a220a5994ec50f83776240709c2af5073d10c0292007cc02b230a6e839099880726360a7cc6a01ea354a721a041f24063fd054c8281a53d62b0400b0bc19ef0abe802a1d5c10aee82be762606d0ba84180429ed1c2aef073b829b44b8732960b042d504201004310205060c8281831960b043a43ac00afc82bf30b0982baa0aeac2c280aeb03c880a4dd2e8fa000afc42bf20b0942c260aea42bf30aea82c270afd42bab5e006aa419f10fb8758041a6f0aeacf91d5298ec10a4b803eea1010ad882bbc0a4d94ac7fc1ee60a9e3fb58c641102aed0aeb86f2a1f58ec106a84296a073881803b2a365ca810a78029304b33e1002bea0afac2bfe0affc2ba20afb02ba30b0802bee0ae91fa02a3c07980390d8c1bf307380ff02aef078ad4c05d1e0a6fc00afa42bea0aff42bfe0ae842beb0afb02bff0afb428ee0afb828ef0a3c1f9c2a3b1a41750a3d428f60a3dc0218c9410a58c1f3b0a3e01a436e1d6015b64fc069fc19e7062cc2ba3069982ba206996a6e1d68100dba8404ee428f80ace42ba300a9650042b783ee0a89828fc1429614db0aae50b98b50868106efc1f6b07aed0b803b50941484e82be90a2a2ea7b52c11f706fe000af802bf40afd42b780af882bf60adac2be40a69c19b5071d5ef81d7f0a2902a715ff621910b041d243e60ad956d72ea44241fed9109045b82ae20afbc1db2201d3e15be91c829f13ec074a82a250aec8286d0aee419ef0adf036990a0136b641a90b0440a9c02b620acf42e1906010a8a58bc1d36002bed0afb91c02b7a0a7f02b7c0aed5ff419eb0ade02b3b3680a4e02a6e2ebb5ca63a0729b652c1002beb0aee02bba0a2f1ed01bb207cf98a50868112d864a91b07193646c11e9002bb20aecc2be60af9c2b6a0aed02b6b0aed42be80acf42bb60aedc28b80a2e419a70719dec02a24078a0292f241bae07ce801d905411290aee0287763b071d41be81e707bc01da407c981e7f071c42a66068c460a6bc1beb0ade01ca7065caa1f192c1401df10ade02afa0aad42b7113a0add8bc1d8c58290f58ac133e432960b04b84cf8da8b90b94b982b7c2e7a73d62b0400aeb02bad0af802b640ad942be20ad9819a10a1b00261d0c10a4bc2b6d069a82b6c0a8b85e96e01cc29a35ad064982a710afa000aea82bab0aef82bbf0ad882b630af802b350ad90197f070fc20adfc29f20adf82b6a0a6f82b6c6e70adac00aea42bbd0aef82b610aefc2b34065f81c3e201a300aa8c2839068f93a42ba5643962b0429380a4d837205b76786e513c0a9cdfe41d7d074902b675fd3370b8643804bdc2b2e0a8f000ae982bba0aeec2b3e0aef02b31065ef6a1d924157b074842b647f60aeb82b313340acc8eb2d7258e810eca838053b82b31002ba20ae8c2bb60aedc2b3a0acec2bb80acb41977070dc1ee106fd41ef7079e81c6207cc040a3845f028ea068dd0073f82b630708ea1f592c1002ba00ae842bb40aed42b380ae882b390aed82b2b0a69c2ba40ace828a5065d41c3513c77e0a7c81df6069902881c3b07afc4f81bf3075cc4fc1ef516107180025d90c10a4882a340a6b82b23 0x10b2bc2cb00b0cc2c7d0b0d02cb10b1fc2c350acb01e3d077802c216710a6a88b02ae60b0f01e700b0f82c3d07bb02c770b1bd7c01de40b1c01d670aac429e3527431a0400b1e42cad0b2b82c310b2bc3d5a07ba82b3d427631a04192c0b1b429a70aab829280a1a41db9002c770b2b02b710add419b00b0e02aeb0b0dc00b2a82c2e0b1e02cac0afe96ac1e690a68400b1d41b39071b800b1d02c750b2a02ca90b0b02c760b1dc2caa0b1e029780b1e4297a0a5ec18720ab981c7007ff0010c85810e31eb0b1e82939074dc1caa102bf752e0aa8c2b79079994be186a42c10a5f569c1c6b0a5f8297f0a68829a000863150429ec2a7002c7064206cd01c69002c6f0b28c2ca40b09c2c710b2942bfa0b1cc1a64061b42ae107b94500a96200428e92468c036988810ad882af700eda65041d2f0a78100afe4297706bcc28fc06c901b2106cac2aef0af901f7e342c2c0acc02ae0066942b660ae842b2f0ae891cc2b320a6f8fa42bfa5b7002c6b0b1b02c7f0b2802c230b1b42c6e0b2842c6f0a8c81e2a0a4bc2afc6aa078b4a8828e30a5d92fd1c82bf166132d0a5e82ab64750a9d01b2306ba42947e82b70edbf98b042a7f077f02aac114842c2b0aab42b680adfc1ae30ae802bec065c02b300abfc29b237685a632a0729b64ec1002c670b1ec2c7c0affc2c7d0afc81a3c073f018657a44fc0a9ed1d81db40aaec19a00ad842b7c06b802b7d0acb4dcc2afc0afb82be9182ab6142b2b002c660b1e82c7b0aff82c680b1f02bf1068ec1cfb0a3846675736feda93905e881fba07cec2a7a0a9e4297006bb028f51a10aae41afd069942c2006be8197e0a69018240aca42b3f0a6b61729ca81863a90b042b7807aa829210ade42e18ca0107aa02be90aca0d9c2af7002c610b1d42c760afe42c630b1dc2bec068d850a5b01ae80a3c41a610aff01af606c802ae40aee41f73637da87639042c200ac902ab40a5ff6a18c241065e029a70ace59942b740ac881ea60aec02b3f548632a051942beb0ac9029b047d0afb16a400b0f42c3e0b1c42c720afd42bf60b1cc1f7c0a19c1e30073f41f7d072a02a6c0aac41976081af306bc82bb1101f35002c3d0b1c02c710afd02c3e0b1c82c60060e82aae0a2aa1ea4ca810a6d81fae002c3a0b0ec2c6e0b1bc2bf20b0f02bf30b1c02c3e0afd018380aab02afe067e81d3007ec429bc06f3e707db02abd84a972a0400b0e02c390b08c2c6c0b1b42bf00b0e82bf10b0ec2c6e0af8c2a3f0b0f02c3d0a4f81a2d0a3e01ced1f4060d82aaa07ab829640a5941b3f070b02a350a8b829660710a6cc29fa07eac2abb0a5a02a6e26e0ac8002e1d001073c81f761f50a1841e2aecba96907f2ea5a41073cc1faa00a963704aa07d07d41cf40a6dc2ae90a5c4297507ec46942afa07bd41fa34c1b760075437050c10358881aeb069d82e1d06010ae807bc2ba607ca81f200feb74804407d8c2861141eac00ca955059a08a564e6b7eda5a0400a1d82c631fd23a06b8c29e106fd000afe02c610af942c2f0b18c283d07e84182607aa02b3207ca994f58ac12740a0842a2e7fb2250a8854ca582c184a521a05d294868107cc01f23417320a041f000b09c2c280a1bc2c3b0b0f02bbf0b0a42be00b0f42c2b0af8419fc060942a790a3e429a5081eff07bd429f67b10aac8fd028ef060ec1f280a6e9ea41bed0abf82aec002bf10b0e82c3b0aef82c280b0f02bb10b0a818240a9e02b7b0adf0283607de9ffc2b2b07c8ff72a5a410a3b42aac3f2002bef0b0e42bbc0b0982c28060882a760abe42aae07bf003f719410addc2b780ade42aaa0699828333f0) (cond (Nat.blt j 23) 0x7725c4241007521004025d454175b971a042be5a8b975a0402e1d5811029fa002d2a0b4ac2d3e0b5801aff0a7a82bf00afc552e5ce810b5981dbf070c0ffc1aa4002d280b4a42d3c0b4f42ce00b4a82ce10b4f82d2c0b3882a2d06bf429e8064982b7a228754c62b041a290a6ac29fd0a7fc60b1f81af0069c81bf34fc0a9d214a582c106fc42ce47290053203042a380a43208042afa0a7fc1ab60a88fae3f5ac106b9c2bad3ba002d220b48c2d360b4dc2cba0b4902cbb0b4e02d260a89c1af70a789507fe82bf70d7a82d33985d62b042a6f069b02a62064b42af70a8d003a64a763d002cff0b4802d330b4d02cb70b4842cb80b4d42d230b2e418fd0adc42b272b90a0fc2b730b4e42b75068e029710aca019c28a70a7941de3074d8b069d401c840c10af881df4771074e01bf607dec90af907f81a200d107fd8192207ff0287506eac1ad2068c02d2f5e63a408ea819e963b002cfe0b4c81a2d068d419e30a5c800b3f02cfd0b4c02d310b2d02cb50b4c82cb60b1cc50aed029e81b1875960b041b7f217520a0401d44001062a000b4b02d2d0b4b81aed0097545042c2d0b1c02c260afc800b3d82cf70b4ac1aeb0a6d82d330b3a41fa70afc42c25002cf60b4a42d2a0b2b42cf70b4ac2cf906ba818f30ad9c1baa76b072e42963879532a061ca582c107ed01ff40a9b82c220b08d4c6582c107ee0286500d6435042bec7930630a8c01902cae06ea41b700b2fc1a3a06fa402a084813c207ee82cff07eec1a7407ef01d2b06fec2827282a3f4c2bb60aedcfd41da61028ec06ad000b3c02d230b29c2d2506b9003b6e80107ef02cff063c82825c87d63b041d28461f64ca81378074ac1f2d3ee6290feb52806e9f592c100fed8504a06fd3a1fd8ec1067aa1d24cac1007420306d7a1d28154a932a042d508201002cf60b3e02bf900a8540041ffd0678c2c3a5fe0b0e29764ca810b3c41ff7002cbf0b3802cf30b1dc2c780b3d42c790a2e81abf07cd81d73067dc1cb2067e61524cac1069f01eff141bb60a69c1f3b370070b829e00c19f3066982c2807edc1fb80a9d29f64ca810b3b81ff4002cf006ac41bb5063821324ca8106d9c1fa7069fc00b2ec2cef0b1c82cbc0b2f9a8c1b6472c0a0a42bba2eb07ea01a7b07fc81fed0ad901b240b0901ff1269065982a23070d400b2e42cba0b2902ced0b3b82c710b2ec2c720b3bc2cbd0b1cc1aae062dc2b2b0a19c2b21075ec2cae0a984280428f3069a42c210a7432804c06db1cb429250a2a61e50ca81879542a041f760a8c02be40a5ec197c076982828987d63b041a38b7c942a041ef4068c81a3a1028ae06acc1f2a0759c1970072ca55358ec10a6cadfb65681067bc2af50a0801d78002cb1875932b05d6a4ca810b1ac2c7c0b2fe9f650a810abc400b2b42ce00b3842ce2062a81a220a1f5bfe10e582c1076c41ba30b39c00b2a82cab0b2f82cbf0b1882cac0b18c2ce00aac41a7f266062a02c760a0a402a1d9410e1581a390aac55503075901fe80a2cc98c9a81d6907fa428b50abc42afd06e0b1f819e206cfc1b3e068e828fb0aff4287a07e841daf07e9c1d6d067bcad90ac1d3a078861d6a52c1075b41aa8127002ca70b2ec2cbc0b0fc2ca90b2f42c320b2ac1a7c074f0af828fe0a3fc29200a6c92c42ab00afc01aa70b188283a2362418df908ec2abb079f02aef07be02c7c864a93b0429360aaf02ca20d864280450a1d81b3a06cb21e990a816e3feda6490418ee87da62a04e900078a3e590c2410e5535002c7f52424506c981b340c2c60675d963109046002c7d0b1f82cb10b2c82c350b0d82cb30b0dc2c600b0fc29e40b1c429e50b1c81c28065b21d24c2c1065d029ab07bb42ab25f10c00b1ec2c7c 0x12230ac902c360aec02d256310a30aab82afc0a3d02ab158292f0afa41e632250a68c2d760a6f0b070ac1881aea075b828a20a5d82a6a0ab842a700a9c470b4f41c2006ab42db00a095c741824081c360c29730b0ac2a6706bf41fc1e653260a5f46071b41c6c002da00b6842db50b4e41b750a9801efc06da4c941afc078841bb50a9f02a7d002d7f0b6802db30b6d02d370b6842d380b6d42da30b4e41b74065f42bf1070d02c642250a5c42c760a1a42a6506bec1cfb2260798cc804071a94b81c6bb5c873a04297ac87d64b041b61002db00b6c95e100b3d41cf1002d7c0b6bc2db00b5f42db10b5fc1b7006aac1bfe06accb981bb0072a41cbd0a0f01cf706ce5df82b01c270acfc28650afcc1e6eb210a81221ec8f64b042c232fa0ec8538041b3c42f002d780b6ac2dac0b4bc2d790b6b42d7b06db019750aa0a1bc28650b1b019ee06f84287906af420b4d1f89fa81aa706abdfe81ab80a5a41cb9067c42831073cc196a77a52f067c01e3b77c222067b02ae1079acba4283c0ab802abf002d770b6a82dab0b4b82d780b6b02d7a06dac19740afa01924065e81c230d0c41aa606fe41aae06bb42b30067a41ca406fe81cb80b69c2a6506cd10b1de41bab07edc19af0a8f01cf2067c01e3a2e873a942a043a419f0002da80b6a42daa06dd02ab3081c293f919081ac400b5cc2d740b6a02d2c06da01eef079a41df406cf88a0be261f592c1ba8d64b04be82da252063953a842a041c4197b002d700b68c2da40b49c2d710b6942d7306d90196d0af842961067c02a35073ac2da0078ccb847ea97650a81520065e53f54ea50a81002d6c0b5b42da00b6842d240b5b82d250b6882d700b4982a7206d842a2c065a82bbe075a028f42e40a8c81e300768cdec18fa06ad41c640a8f41fe90a9997070842c317e2074c0282d0a1b429610a8d450b0c82c33074fc2da90a3a41e220788210a582c1071c82d2706fa81a7706b982d3946106cb02d33071d93e41aef0b5e82863065bc2c60077b01af9a5c843a051f81af70b0e88fc19e42ea3611be0ca73180400b5a02d690b5f02d7d0b5a82d7e0b5b02a6d06cf419660aee93f0b242a370a8e07077f1d52a0ac10a28c1be60b5dae9f18ec10a7321805fa030a9e152a1ce810a8f42cbb06d982cbd0a98c2c3b0620afb800b58c2d640b5dc2d7906ce02a230b4841ca00aac01e3e06ab800b5882d630b5d82cfa0b3ec2d780b3f02bfa0a8b81fb906f941a7a0aabc1c70072901c7806c81d942af874a853a041d3506ba83002d7507381bcc18ef002d730b5d02d610b5d42d6306cd0193d0aec41c6d0a9fc2a2e06bf42a2f0abd41beb06b982a616b0742ae40afa419eb0aa8400b4f82d3f0b5c82d730b3d82d600b3dc2d740b5882cf806ccc193c0710a0d819620b0cc2c353e3066fc2d6f6260c2bf60a8a81fb506f841a760aaac19b1072802a2d3f4761641a26065dc1af00b2a019b806bfdf842d253333fb317520a047e000b4f02d3d06cc429fc0075423041afc0b4884a830acc41afd0a9f1efa0ca582c16a0133165002d390b5b82d3b0b4f42a3e064dc2bab1bc4bf0a9b002d50d8136d0b49c196363c53a821a048b000b4d82d370a5f82d6a0b5ac2cee0b4e02cef0b5b02d3a0b3c02a3b06ab01cfc641bf2078b01af606fb0021d094106c801d6f308d4506bf81afd0abc4282d0abb42b2b0aba10ea5ca81066ee9365ca815fb0b5901aaa0b3bc1beb0097535042a650b2ac193e002d310b4c82d650b3a42cea0b59c2ceb06c981b21))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x10b6f02e390b6f41bf80b4c02d320b4cc28330b2e0207ae42cea0a4fc2d7c06fd02cfe0b1dc2c79002e220b8dc29fe0b5e402e94d810b4bc02d50d01525084d01a2906ce42c74002e330b8d01bf40aaf41be30b2d428eb0a4fe1724ca81002dfd0b7f82e310b8c82e334ac7bd0b38c1df00a39d5e819650b2c82e2c06bd82e2a06bc1eec00b8c02e310b6d02dfe0b8c82e20067e82c6e0b5941c2c06de551c2ae20a9dc1b7807b801cf40b6b81b02e3607b882e38081b6e4bb07bdc40a68c1ff52c2c2c0b2c400b7ec2dfc0b8bc2e300b7f42e310b7fc2b2106fc02abb06cb01f2542a961a042d270eba428042d2806dc81be107ba82e370b7b42dee06ea858ee9f252c10b89c02a5d401064fc286e077d82af7002df60b7dc2e2b0b7e02dfa06fac2ab60b4cc606c882e2510b0b2b41e7e301f283bfb50c24107cc725bb52c12c2af1002df30b7d02e270b7d42e2906d942e2007bb82dfd0a5e81aad7258a8106bac2ca7002df20b8942e260b89c1b21071d0cf01cff071d41baf06de01b7011ec6df258a810a2e82bff12106ba766084241001be30b2942079d800b8882def0b7c41be2067ac1ef700c9645041b2b216430a061650ca81dc943090400b7f02dfd0b7a82dfe0b7b01bbd067982aac0b1e41faa07cb41b3a0b5b82c25070b81ee30b7e82c330b1f4296f0a5b83ad4ca01272ba6d94b0558d5e02de20b7c890a643280719364ec1002de30b7902df70b7e02de50b7982df90b79c2de80aba41bb8067842c350abbc2af00abc40298c5411fb0acf402a58d810aac82af10aaeca06fc490aa942c7207c981b334b00b59c2bfe0a6f41ebc0b7cc2c760a5a0296726cb5c862a054f4296f0b6f3e5084241b5c642a042db9dc6f94b0721b652c1b86d94b041b7f0eb86280400a3d84002db80b6e42ded0b6e82dbb0b6f02dbd0aaf82abf066d82c2a076d0296022833000a6415042dbe0a9f41ca93ed077b800b6d82db70b7a82deb0b6e02dec0b6e81bab06d982cff062c41b3306df4a5f906abc2c6b0af9480b5c81c3506b882de5071072060e47072855941ca2648cc29b20b1942b2a0b18030b3cc2d6233d06de90ef721d9241071a81f31002de80b7a42dea06ea41b30074c0406df02da80b6a580edc838041b770b1a4cd0296183c942a0400b6c42db20b7942de60b5a42d6a0b79c2d6b06e981ba23360afe429b3002db00b6c42de40b7942d680b5a42de60b5a81ba55ac0acc49074941b2c0b4a41ba13350afe029b2002db00b78c2de40b6c42de50b6cc1ba4066b42c2106afc1c3206b9c1cbd665073c41b6d069d02b307b2070ec1b350b0f81d240adcc2b2f0ac8ce8c1a290b0e4029484810679c287846506dc8cd42c640b3ac293c074a88d4cbc00b6b82de10b7882daf0b78c206af41c3006b941cbb073bc1b6b0acb9ec01c39074882b71070ec1aff3eb201b290b3a800b6b02dad0b7802de10b5902d650b7882d6606e842d68070ac1ab80b6ec20a6a01c78071dd6a050b4941b2806df4cc42bf40a6b800b6ac2dac0b6fc2de00b7841ba00a9ac1c394a5069fb661d92410afc82d7f641b26067b82ce70b6d02d3a0b6dc1f261c1c3f2261f50ac1002da80b6a42dbc0b5842dbe06df56902d670aca7725d9241073f02d20002da60b69c2dba0b6ec2dbc06dec2a6606ad81c2906af81cb4073a01b647a9070c82b6a070d128261750ac1c96fd4b07f5084241002da20b68c2db60b6dc2d3a0b6902d3b0b6942db80b4b42ba90b6982d3c0a8e81b77078dc19a00afd01ff8078f41e3f0a384d8029ac077d41f7516d3610a3dc02e61981079841e62077b01ded 0x10a7cc2d271f406fb01bb5987f63b041baf002eb10bac82ee606e907f82d2506fa800bac42ee40bb942e680bac82ee606f801d335f207d90fa97d01ea306fa54882d300aff440c2dbd06fa02dbf0b7801b741fd06dd5f0b2ff72ea16410b6b4192243e064942e6572306ee82e3c0bab429e60a5c029ef07b841ee0002ee30b78c2c2b1c3062e02e260b4c400bab42eae0bb842ee20b9942eaf0bac02ee30b8e01bfc0afd1fa9d8c2dad52306dc82de00b2f01ba64e86f00b8e82e3b0b8f000bab42ee00bb842eae0bb882eb006aa82cfe0afd01e2c0b1942dee0708c30b2ec1b7106db079818fe0da8748041bf406ccc00baa82eab0baf82e620bab02ead0bb802bae0b2e81ba30aec818fc0b6a81c6b302df40eca878057c03002ebc0b9802eaa0baf82e3e6fc0a8cc1bb30b8d400baec2e3f0baa42ebd0b8c899428a906cec99820b3c82e340b8b42e360b7e02e35003b64ca0100d9635042e370b8ac18f2002ea30ba902eb70bae02e3b0ba942ea60bae42e2e0ba9c2ba7071e01f380b4d028640638828650a198036619410b8a003a619415630b3b01ebc340214c801242db5702ba80b8f418f24819e75e20b8cea325968172e5e30af9c18ed0b691cbc1ab506e942de1ca5d93b0419bb0ec8528048ec1ba00c86328048edd218ca810649bb23e5ac1cb8e96b042de3062d82e28002eac0bab81f27a5c963a042d670629c2e2a0aefd0982d751836a14a01066f41b61002e750b9d82ea90baa82e770b9e02eab0b9e42e7a00853240440b5c81f2306dd030b8c436a1d60156206db01b700b4a01b755f05630b4e400b9cc2ea60b9d02ea806e881baa07c981b36079c41b370adc82ca10b5c81b6b002e710b9c82ea50ba982e290b9cc2e740ba9c2b750098637042da50a394c0ade02e2d0638c36ea1e0106dfd6c41be50b88c1bbe5b31c187009c941b340b1f82cac061e9ef428770a1d1c8dc91bfdbf8a0b5bc8c800b9bc2ea31e023e4c8424122a1be4ec16fc062b9c843b5d520175da62a0400b9f42e6b0b4bc1e3c082cfe0b1e15d81b2e51bfc3002e7c0b9f82ca573c0b2a9bf9d618ca81a86d93b05bd8187f6fb0b2d41fb3002e650b9982e790b9e82e670b9a02e7b0b9a42e6a067cf2eba62c1069a14cc1b3dba8c93b041b6d069a41b610b3e02c7206bd41b60381b28570b7c864a041b260b4a02dac54a832a05d2a0ca8106d88293a06bec46611c29e1fed8639041b36a5d862a042da077b002aa50ba7658042daaa76d93b042d71002e3a63b5270a6ee1db64ec1002e380b8e42e6c0b9b42e3a0b8ec2e6e0b8f02e3d0acf81c2d068d82caa06d841ce20a7f43e41b6206d8c1ba10ac872e9842410addc2dec0ac982b270750b0fc1e310b1801b697029bf0b8f82afd102afb0b3a01ff906ea54993982dbd0b1d01c7d07cc82cfd078a82ca20b3b01c41af6079c9590ad02e660b5b18e01b350a6e321b64ec1876c93b055e400b8d02e350b9a02e690b8d82e6a0b8e02b3a070a42af4068c82ca60aabd806d94caa586810eba32806eb260e810a298606d841cb407b941d3f078901bef0adf82cb1072f42b330b6a02ca952b4250a40a3eeeb20ca810c2d3d0b4fc2d604bb23d8ec106d912f000b8b82e2f0b98c1c230abb829b810506fc861d2ef2174cac1002e2c0b8b42e600b9842e62070842aec073901cab06ce02e3b06ec01d3706fb4a0b5842cef0a6d880a8a02ca452606fc3fb258e41c96fd3b0403b26101fd3210905a8721f4cac1dc87639041cbb0b3a800b8942e260b8e42dbe0b8ec1bfa07aec2cec0a5842d3b0b5fb725d8e41002e230b8902e370b8e02dbb) (cond (Nat.blt j 27) 0x42de107294f0bbbc197d066943901c62071a819b5066a01ca80bb981e7406eb02ee70b2cc193500b75340419360b1e020bcbc1ba20aafc29f20b9b8ed41ead4a33bc43d6e907d882d600c00bd902f650bba02f66074942ebd070ec30b4fc20bce4283d07aec2c78065f09002f640b9b02ef2072ac2ae20c197b002f630748c1975102e6b0bbc41caa07aa81b210ab840359514106e99ba82c770b1d89f5be01d77072b02dedca5d64b042dfd0b7892b42aba27a002f60074802f270bcd028384b207ad82c6b0b1cc46e80b1b40359080106e8c2c740b1c1bd41d740619c2dfbca5d42b0400bca02f290bcf42ee0073f42be85bc653d42b042c7b1a5fed4219042c7b133075c02a69069ec6fd4b0400bc902f250bce02f390bce81cf90af901ab20afb41b285fb06ca81ca10c2f3506fdc5ec2d6c0bbe46cc1ca00b9842f2d1310a283b5084241076e05ec00bc882f230bcd82f370bae82f240baec2f250bce02f260baf01cf706c8018f07ea0bc801fe506dcc1bfb6fc07f881fe30aac02df706de4e901f380b8fc2a5902010a5bc2ca40b6d82d300b5a41fe33a5079f41bb30ac8c2ef6473987f64b04eaeeb650e8106ff1adc1b391ac06de68f250a81070b81da106dc06a81b3b06db81e2c06de42d202720ca72180400bbf02efd0bcc02f310bad02efe0bbfc2f320bc802f210b0882c2306be82d6e07be02aa436c4740bc8c2be20a2b81fe007ccc20b0a02c290b0a8cd42c775320a9bc2c2c002efb0bbf02f2f0bcc02efd0bad02efe0bcc42eff073c02d2307bd42d2407be02d250bbc81882bbf0b6ab72590641502e270b8a429280b8a803594d410a6fc1a403990d4100f653504a06a942be006bec1def0bca01bf006bf41c290a5d01ba80bbd42a2e0b6b02d26070b01fb707ee02a3707cc82d6b321860b061364ca8107cd01c2e0642295bd06fc88ac60b6ec1ee85fab5ed84a041a3c072d7b63d8ec10bb841cb3077fa9f60ca81ba7e64b042932002f240bc982d7078257c06eec182d002ef00bc8c2f2506bb41bff075c87cc1bb20b0f01dfd06edc1cad0b8e429300b8ec8cc29e9002eef0bc882f230ba982f240baac1960065842801bfe07e881c26072bc1964071902ea207b841bb20b8e02ea30b5b82c3b0b7b82dec47d6ab082cfd064e81bf90b9ec2eec0a8942a2e0a6bc1f2007bfc00bc881ce2064a81b79069d01e68102eeb0a8902a2d0a6c829ae07ca29724ca810a8ec369486010a88c19bc77b002eff072fc823a0b0cc1881c69074d32a3596c10b6e82d7f0a6d42a29b7c932a0400bba02efb0bbf02e7f0bbf41cbc0b7f02daa0a98c2a710a9c82e290b9d02c2706fc8c0ba90193906fdc1f7b072a01eba0b8c42d670b0d02de70b0b82c2f0085212042a351819326a30b3d42c2800d632004192206dc65534cac1caed95a042c2c6c1d2dca8d62b042db3002ee10bb882ef60b9e41cb60ae854959534cac10b0d02e7fb4c86410b0d02968074a42a22b8ec65a07b1bf4ec1002ebc0baf42ef1072c42b7c5b30bbb42965181ee80b68261f4cac1075c000bae82ebb0bbb82eef0b9c82ebc0baf42ef00b9942ce1527070b01bb4602b355790b1c94a02c75063a82e6e0b9bcb0b9dc1d7206806f996a41ba57f7182de706ee030b6818dc2d6f06ecd3d446fdd986309042e660a8e82d7d060902ee60a3e82e6707fec2e28002eb80bae42d380b7bb661d8e41f987639042ee706ecc2a6106ee03002eb50bad82ee90bba82eeb0b7902de5142ee606eb829ec0b5a98c82d7b0b4d430bace97658a8106ed81bb106ea030b4a01bed002eb30bad02ee80b9b01f73 0x428f7002fea0bb8aa3258e810a5844b0283e0bcf800becc2fb40bf9c2fe80bdac2fb50bed82fe90bcf82fb70bee02cb906ec42e250b2fc2ce00758c2ce13ec0b4b93ac2b260b38c2881d250b9cc80bd802f39072f82e640609c2af00ad9820bdc019fe0738c1ceb068d81ef5070b419b6073066e02f620b3e84d42f760b3ec4ac1f3e0bd842f3f002fb20becc2fe60bf9c2fb50bfa01b600bf8da841ca52297f50b7e82fa7261074b82fad0bef3661902410bef81f3c0a4b418ee0799829f26272290a3cc8be61ff52c111cfc1ef242d75a863a0418fa0bbfbb2be62c1002fad0beb82fe10bf882f650bebc2fb00bf8c2f380bec42fb2073e82f6c06fb41bb40bcec1e300bcf01863071c800beb02fad0bf802fe10beb82faf0bf882fb00bec4197a00fed9304e0aba3b658ca410a6b019e90a3bd9b02fbc181b3806eb81ca367906ec02e3f0b6e41ca7071bc573906e073dc18e7061802e94c20106ed1d6a18a8116b06ed41bf30be901901bbf9875309059d1e9800beec69c47231eb0be882fa1002fa50be982fb90bee82f3d0be9c2fa80b2a42cad0bd8819f0067e0b1370b2bc1cb56e7073ec2f390bce1ba42f3a0ace26150424111ccc1ee6076f428380be801be86f11e9647a9ab5c863a04183375b863a04c802e370b79028ef066ec2df1002fa20bed42fb60bce42fa30bedc2f2c075d82836064d9e81e91e9420b6c01c66071070f81bfb0a0d530bdf478d0068881831541abe060d819e3067d9907cb04e01837002fb40bed42fa20bed819ab0b6f418e5392bd2c02f7c3c2e990a01060bcbf418330a69c1cee062bc19e206b9800bdf82f7f0bec82fb30bcd82fa00be842fb40be882ca2bac963a041bb76c2e2e066f019770a3898fff64842410beb950b2902f39067b819e700ba874044b42ca5072ac1cb36bd0669c2f2f07af5de9afe610842410bcbddf42ae677e1ee36592810a0b6a365928153b842a041c340609d2981c3c060b129c2da6cbda65a0432d50a01002fa80bea42f760bea82f700a08c5065fc2db1063854ee98a814a20818232f10609c297b0738818a3066d81aba002f74060847065dd4e190a81002f700bdc42fa40be942f280bdc82f730bdd02f75074e82d7f070d5006faa1ce50ac1067c261cc82411b0a86f94b046caa1b652c100a86430419adb3c862a05fe83b5d4e0106ab0b9c19be12007bd1ffc00bda02f690bdf02f7d0bda82f6b0bdf82f6c0bdb41af606db01c6163706db82dfd0b5dc1c653e5070b486f706f881cb531cea18a8106dc9ff418a406f884a81b74a75d92b041bb10bd882071f9ff9d958cc00bd942f216670bc921db652c1002f630bd902f770bde02efb0bd942f79a3c962a041b7f065c82ef60bbdc80bcf81bb30bbe07070ec2df70b5c4efedf258e816f006eedcf258a810edc7380419f60c18ee061f01de20ac0bbec70bbfbe61d9241002f7207af41aea002f3c0bcf42f3e0bcfc2c600b1902ef9071b01c74079f8193f0658418620b28dfac2ca47ec065fc00bcf02f700bcf42e7800c9644041eb64ac142ef006d9c2aed0bbf44082ef7064fc1c6a071c8193d079f000bdb42f6f00dba83041c31070d42ded06d8ced42cb96e7002f370bce02f6c070ad80b5fc2c25002f360bcdc2f6a0bdac2f380bbbc2f3407fd82ae40b5f8ee91882f2b87c964a059e430b5902eb96ed7a906ebc2ae8066e019a00da8738053002f340bd9c2f680bda41c2c0bbc019a60718c1c6b066a41e750a7d0193607d9019381400bccc2f660bd9c2eea0bcd02f360749c2bf6)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x10bedc38750e1bcf8db2b0006543304386f181d770eb0a898c990c681075c029ed008640504021900c1f9864090438ac075c838740e18c00e1d038750e2a038a90e1d838770e2a838780e1e4021d8dc14ac075be1cc84241102eb60e29080b00a6de18e502c10afc81d7d0bcd4387e07c982ab23bca7d962a0429ad0e0f88075b400e1bc38700e28c38a40e09c38a50bfe81e640a490036a50c14f9ba8d94b0470e0f438790a6a9d6a10e81876943b061b650e81987f43b042beaba7d86b041d650e1d838360e1e000e19c38680b2bc387c0e1a4386a0e1ac386c0a4b438a30aae0ec7fa50c24106bf9843090438a3b76c94b06e9fa52c10bab81d60526431a042dd8c601226063dc89c2e8382f0038600e18438740e1d438620e18c38760e1903865987643907e6190e4100964330772190e410e0d43866074e42ea00e1a42f750c1cfa0a6d81979063c843ae0b50bcb364c842410e0a418641400e0e8383b0e1b8386f0e0f0383d0e0f8383f075981d250e0a01977a5c862a042f290618830ba902ea6864930b04eb029b413c0038370e0e0386c0e0e4383a0e0ec383c864d93b069d364ec1a7d862a042c251380038330e0d038670e1a038350e0d838690e0dc38380e0e8382f07ebc2f6f0e1b01cf27b00fd074a8386d074c0386e0e085529d8e810c382f0e0fc1d2e0bdaceec00e0c438320e19838330e0d038350e0d830e0e0382d0bdb4386a7ae0e1ac386c0bcfd52a18e810aeec5e0386100382f0e0c038640e0c82f6c0e0a81ca00e1801d222a6102ea30aa801d680a5ac300382e0e0bc38620e18c38310e1901d2707484a945f82e760ba882f3d0e08c1d67074b0af661f50ec106e076a4296907af42a7ed9864390400e0ac382c0e0fc38600bf8c382d0e0b838610bed82d2f0b4cc2fe8069f41a76069f82c46f41d3b76d068dc0261cd4106a801da00bef9db82c42a7f0a9ac2fbf0add82ae61438260bd982fbc0a2faa32592810e18c1ce61a10a2e81cee0bcdc2e380bcf82e393e73e8082bb40bde82fb60bedc2fb8002c02faf0cb84280400e0e8383b0bef838280e0f02f63061071dc2fbc5b50636c2e67073ac18290b8d4182a0b8d82f2c0a7dc2e63061ee106a42c1831a90b042985f11a830bce429b100964370428ad0a5e02fa8069e01eb30038370a5998c6a42c122e3658a810c2e640e0c818a086502c13be0a0c02fa600383308ef42fa51c282f0b9a440038320bffc38217c3829302e680094303060864c2c12310a0b0dd82fa207aac00e0bc2ffc0bff829bc0a4fc2e650e0b030b8631805b20382500382d0bdfc8f832e0ca010cb8418042f7fb84d93b043821086432804293d0a5eee3698a810a2ec2824002ff20bfcc38270bfd02ff50bfd82ff71bdb86d93b04321906010cb862804dab2e3652c12240b84328046002fed0e08038210be902fee0e0882f770bfc01de10a2841ca9737072a8a0bfe02e301818a2758642a04cf5d610ca8107fcba932904187936406c987fe10ea42c1002fe70bfa02ffb0bff02f7f0bfa42ffd0bdc81dbc0a1f01d3607dc8296106cb81cbf061d82a38061dc1b24367002fe60bf9c2ffa0bfec2f7e0bfa02ffc0bfa82f730bdb01cf10b9dc03659141060e41e680a49d5d1fa6614c42410c1ca907284187a72f072881f6f875943b04293d072ec2fef0a4902a34002ff60bfdc2f7a0bf902ff80bdb42fe60b7c42f710b7c82ee80a6cce0bbdc71b72a18e41dcb8639061aa50e81137079bc2f6d33afd94309047d000bfc42ff20bdd42ff30bda0df02b35102b2c1461350bdac28fc0bbe028fa0a8b800bfc02ff10bdd02ff20bd9cde81c700bcb4deffb24c2410bda772e19241132008764106a3258a81ca8d43b06a1324ec10ac9428f20a1f82a27 0x153107df82dd90e010e2f94c81aa80acab17698e81142f3b06bd038a50e2801a6b06ad7176a0e8107dac1af9da6e94b042eac0ace7fa508241071d000e4bc38fc0e3f82fab0aaa01fa10a9d81faf0038f90e3e8392d0e4b838b10e3ec38fc0e4bc38fd07bb01df20e4c8dc01ae77351690e2a838a60ac902faa0a9d438200e2a003ee9d0107eb43edc860136f3281f53240038f60e3dc392a0e4ac38ae0e3e038f90e4b02dfa0b7f838b306afc1b61078982b21201bad0bccc1d2d069e0706dac28a106a941aa7875942b0765084241e942109046a361ba52c106caf17618e81069e41a7a06a980060f41b6e0038f00e48c39240e29c38f10e49438f30be801bef0a9f765bb52c106dc41e260a1e47b01baa0a0c07a02e6f06bc41ead06eac1af3068ac2e350b8d81b3a06d942b2a0acb365bf92c1da5e42b07f90842410038ec46136935c8418f40038e90e3a838fd0e3f838a10e3ac38ec0e3fc38ed0739c2f3b0acfc0190c941643a92b066190ca4100643070438e107987990842413050e2841aad06cd81b2f077d029780b3fc1abd00a654504382c1b70075436041b610a0902063b050038e20e3d438f60e1e438e30e3dc38e506ce42b300abb01b780aad01ea00bdc82e620be841b6406b901b7d06b981b7e06ca81b6706ce02aff0038e00e38438f40e3d438780e38838e30e3d838e40e3941cbe0bcc81e2900a86200420acb82eef076e01b6b0aae01aad0aae82aea0038f30e38038e2072f02f3033d6f50aebc2d350b4d82d370aefc38272a712c0038bd0e2f838f10e3c838750e2fc38760e38038f30e1a038e107ac81cbb0bcbc2ee546900b987104a00ca967042f6a0acac80e3d42f720c4082b290bba82b2a0e1c0ce9cd42bac0b4c82d330b4d029e50bfe02fe80aef028370bfa8a906948ac38ec076e038b90a5ec297c0afec2f2f423077d000e3b838f0781ead0038b90e3b438ee0e1c438ef4300aca02ee90aab02eed0b5a42f210e2b800e2e038b90e3b038ed0e2e838710e2ec38ee07ab4387507d881b2a06c8c1b2b0a5b02cf30b2a829690e0841e340a0d02ff44241ac00f6545042f7a0b4942fe64260ccd82fe50da5428042f7606e9c18a1079d419660e2d02ee50a5d829770afd8ff800e3a4386d0e3ac2b240bb942aa80668cf0bdd400e2d038b50e3a438b60e2e01ea92ea66e0a4f038660bddc29e62e90a7c0bb01a8ffc2f7807da400e39c38e80e1ac38b50e3a4383e0e2dc29700ec965806a72596810788c1cb00c965280432594e010c9654805b942eb70bfdc1da80bdb9406c982afd0baf82fb40a9fd506a42c1531a90b05077b2062e20e0fb659042410e70c1a740aad82a39ed94309042a370a5c02fb70a8d02a330038a90a9f838a00e2d3650c4241077842a2d0038a70e2a038bc0e0fc38a90690e38420b6c82ebb4b80bbbd2e8387c0aac82d370aa8c00e29c383e0e18c1a6f0aac42aa20a8b8293a0bed029370038a60e2e438ba0e29c38bb06cf02ee20c753180431d506010cff820e1801d610a4dc387f1250b90a8a81a320a7f400e28838b742d0bad838290bba81f320e1dc387e0b4c800e28438a20e2d838a30e0e838a52b70e0cc19ee00976470402a191c10e1cc2e0387408383c6340a9d18e02af0076e038ab0a89000e1fc38b30bc7eb0e2a81af30b50a0a41a2d00387d0e1f838b10e2c8387f0e28038b30e28438a20ba8628041bc2d3d00387b0e1f038660e2bc38b00e1f4387e0e2c4387f0b68038a0079c02d3b3f2062949901c41c290b4f01c7f76a072841b82ae90bcc02eaa074b41d60074e01d3f06b1fa0e0841d2b0690b0d002190801) (cond (Nat.blt j 31) 0x530af842fa20ad942de9342e7a06c84031d4881079dc38b30a3d54bc031d51812f60709000e5bc39700e68c39a40e49c39710e5c839a50e5cc3974742cf70e5d91402b7b0aef82f7f0be89384ca41b20e932109042fa6d86e93b041b6ec5d864a042ba300396c0e5fc39a00e48c396d0e684396f642cf3353dcc06f8c2bba0acf82de20b78c2de40bdd060b7981f2c0a7fc1bff0a4fb1f6592810bfa82eb70b0f82a2dc7da54a043869069d42eb007ca01e630c1bb506f802ba60ae9c1be4da5e63b042baa0add81aa60e1d41aa50aebc38aa00397b0e5f038ff0e5a4397d2480aed82b3a0b6f82dbf0bdc1bd82eaf0e19438a90aeb800e59839670e5e8397b0e3f839680e5a4397c0bdb4396a07cec2e26213c870ab942bb50b2a42b380ace403b2e4415a207ce01e3e2af06ccde84ad42b70ebfed9a042ff50e1cc3ee996010e1c02ce40798772e98e410e1a4aa81fee21a630a04a981b2006c8400e58439750e5883964074f82fb23824ec0a54b73bf7770b0c42db70b6e02db9065a82c6126532900393f0e58039730e5d038f70e58438f80e58839750e3a82f660e58c2df70e5902e650b9981f340a7d01d3d0bec4d0a4ec2ce75af6b70e5982e250a88c29760b9ac2e6c0b9b55e02eba0b2c82e6f068e92d9dd429fa0a7f02c7e6fd0b5a429b20acc94a82cb43bf0a7fc2ee20bfd02f6e0e38ddb82e300a0dc2e390aef01ee40c2c600b8a020a43be00393e0e4fc39720e5cc38f60e58038f70e5d0396207ccc1d3c0bec0c0b3982e240a88829750b8a02e250b8c02e26142e2907be02e2a0b8ac3825079802a340b1e82e7d0a5e02e2d110f41a2607c9c1938002da573d006532004ff488000e5bc39700e4f439710e4fc1d390beb42e240b88c2e270b8a01d624650b9e82e2a0b8ac40c28260a09c0078f8fdc70a18401c38200e2c10c81d3c0039380e4e4396c0e5b81f2d0b7e14c9d82c1075841d620c1fac434005432004fcc282a42f4350e2b42e340bbe81ea177b0039350e5a839370e4e42e3a074cc2fa70b9a02063a41e393f34340039340e4d439680e5a439360e5a8393807ca42df4074c82fa6082cbc0b7e82ffa0bfec39710a7a81eaf060a81ebc0039330e4d039670e5a038eb0e4d438ec0e4d839690e4dc39380b8e42e3a07ca02df3074c42fa50aad0297d0770b8fc2e6007b8c01d8c5410b9815ac2ead0b2942e624844a90b8ec2df30b88c2fe40b7e438b50adfc2fb40b8b02ba00b7f42f7a0a3edeac2aae0b880393b0b7f2e1f592c10b7dc29b20e1ba0e590a810b0a01f2407be42e2c00392f0e4c039630e59038e70e4c438e80e4c839650e4cc2e330e3a42aae0acec2b3c0adf82f3f0ac802b220bf842f620b7c038320b99c2e370b8e038bc078e02e390b8e82f630ac901a3f0e0d838700bddc38680b4c4a0bf801c2f0e1bc3829064b82ead0babc50b6fc386c06cd97e64b042064a99f42b6006ccc2b620b9d400e584396306ad82eac1598f69f992c10ad9c2b6a00393f0e58038e30e5842f320e49f72e592410aae038e90aa981ab30baa42b6bc5da73a0616e58e810ad8c2b640ad99cda7e42b05d0039260e4e8393b0e2f8393c0bcb41efb6e20a4ac2f6b0adb02f630c87538042aff0abc82aa987b964a041a3c0aaa83920068f41ce30e38e0ee9ca8106ab3176e0e810039210e48839350e4d838b90e48c39370e4941ef60b784199900764300438e70b4ec38695c2a7f0acb01b780adbc2c630bcc02af10abcc2f330b5dc2d780e2c82e380e3f082d2ac2e2b0abd438bc 0x400e5ec39af0e6c039330e5f439b10e5fdd527702bea0beac38a10adb96202ea60bebc2fb05ac0bfbd6b81eb40ae98387508382c0af8828220e0fc283000397a0e6b839af0e4c8397c0e6c0397e0680b489c0a5d1499b0ae982be90bea838a00adb42fad0acb070ba942fae0bebc283207fe02fee07acc38740e2bc1ff30e2c02bb11030a0e42ffd0bedc1b700e3f02abe06cc41b2506dd860b2ac2bb7fe932090400e5e039ac0e6b439300e5e839ae0e5f01d760bfa82bee0660b481a524642ba40af9c2fa80e1f82b6b0beac2b2a4c50ba8c2fac0beb428305a90bfb16ac1eb10ae8c38720e2b438ae0aebf176992810b89c18a7ed96429041f360becc1b6c0a0ac2aba06cb54f369ba4ec12000e5d039750e6a039a90e4b039760e5dc39aa0e5e02e7859506fb02be30ad9c2dec0bdf4f0b9f0393106cf41be607a902b7f283825070ac2fb1076ac31d4ca0106bd41eab0e2a024e532d144e41bac32e0039720e5cc39a60e69c392a0e5d039750e6a02e76060)))))

theorem ok : empty (outer blk 32 620 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 620 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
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
