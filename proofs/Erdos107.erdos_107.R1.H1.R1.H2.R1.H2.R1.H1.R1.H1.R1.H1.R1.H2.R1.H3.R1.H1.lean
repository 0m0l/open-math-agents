import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,true)],[(567,true)]]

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
  (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x122c22f127965d43b0469002262272282201f92291ad00dba910403b6a5410cba878043b6a1e010801fa1e216e22116f2222231fb1370a92242251a8987b96b042a6a5ee5ac10074321042a5d0a010098747043b2e5a0187cb96a04032e59010cb96280432e58e010cb96480432e5960100cb9840432e60a010cb985804032e5d010edc8780479832e10e010cb76580432d90e013c02e50d810cb943805972e5281d94321907e50c86419432109040366114100d96450403e591410f9432910b044bc036a19411261b7127a65d94b0449c68c4a05904a401d4c9811731740aa1e5177178006e06804b47844b86e43d44bc78c598036e5041db94219076e50ca410098421061da50ac1876943b0430f10f800a7634044bc906f1a112c301d01a43943a43f06b45e84ec01b01781241b91b112713e1832e18a0112b9865409042b219650ec11310b30e00b50bf862941b0401731b41ac13913a17f6595241d9632190403f6e541785e01c01941e81f911603c4f500a50a87401a716f1b01a10fe1b200d986504cc8ed96a07b3f662810c864380403f65141fd4321904fa8ed96a045f2ea1952410ea87580403b2a1810c865380441dc0058c6905f04a43b21d601875942b04300dba85045d05c540ae12d06a5565c2a800eb1a0178125077301d04b040fba65b43b05613f0e1174dc864190419d24d40a7005f45d44883981cc2f170bf0fe13d005cc4ec3a05f05d05b42c00261d8c117d12000b9765042e5cca01009873704a127452070632940b060ca502c10cb95380429d8ca0106813b0c86528043f43b729e01343cb2a350ec113675a832a045ccc17634e005bc59c3d36e190641702a18ca01632941b04c9904281074005a85884ec5b03bc3af2bb65a81fdb940907f6e506413d94a506c1169f432109045af6e7d0ec10cb932804016016116213a16316400ba9630428ea1ad0ec10a4120008632205d618ca810bf4032a0ca01dba654904032a5901ba8d43b0432994a0113e244f0013813a86cb43a0721b50ec1ecbfd4b044004c84d04d8186e1b50ec10bd0be0bffd43209044dc18b65948641ec8fd4b07b2bf66c113200ca843043cc3c401240ec07812d12507b0b298654190530a7594ca506c15001210e907512a1220780affdb9549076e550241db95419042a039c1a484ce343b218a010a1076510804c85502c1db95109041d884201862951b0401200f81220a57c2ac02594c41009652106e5750ec1db95219044843fc00f20ba0660fb0f30690a0865b43b06196506c1074db9410904c95042810372195241db86549043b218e010a2003c038d044032a61010716b72a506410b55dd6a50e81003942b590ee0bf00000cf05b0ef00743230429cc82010c73208069f2e4e8100c7434071fb652810ec765805db2e4e810763208059581a81ac1b450ca8638042a194e010620a32c29dd6a10e812000b8a8cb96a06a1ae52c10ca8758041f5d6190e81ecaf96b041d4c82010ca653806594c8641002b81d800000bc1000004f042d4000027c10a50098765042a321b652c1986421904021950415032e18e010cb8658043b6e1a01986321906e17652c1db84219076e3e52c10cb853806614c8241076532805f9865219042a001d4c90175cb93a043b71d601060caed98a07b3f6ea810ca843806ea3652c1001d01f41d43b6e5a0100ba86706196e52c1b86d94b06996e52c10ca8658042a194a010ec8658043b6e1e01caedb8a07b3f6e281876b94b055db6f94b07f6e442410a764380540edb638043b6d9601652b91b052632b91b041b4f75a632a0400cb6528043b194a01b65d94b07b3f6da8101a000001f05a0eca87806a32e528165a843a05d6a10a810eca658043b29d601a6cb93a069f2e5a8100a63240429d90a010a6210806ddb652c1c76d94b0661d88641ecfdb7a043b1d8a0101100000bf0520ed964806ea365ac19643219042a190e0100000003c12092800002bc12aa1ee5ac187a943a043b6ea201ba9d54b040000003f04000017c1000007f0432ea6201000006f041d48420100752120750c84241321940b043a1c8601ba9d43b061ea4ca81 (cond (Nat.blt j 2) 0x10edba7804c829f2d0e81a7b643a05b1f81ef1f11f5072cb6d94b04eef72e442410f137336deafdb6a0439403743b33213b43b53223ad3a62e93b617e3b72750ed1750ed9658043b7659086411ed0065423041e21ee50e8133e0a8187c001d4c841758642a04b843c432e9d6010ae402a4f00a5324044cc4b04bc4ac684ec89a44f44f83ac8848ac03ab3a41762f1085b85b45a45a0513e3af13b00ea4ea8eace8ceb0eb49ac4a80194c841185ba16e50e8116a1661650a91320e70aa26510eb003a83aa1640a813a131d96fd4b041b14a1906811fd0a853280429ae1750ec100bb8e88e8cadce947c46f403659541178d965419044f419c1f04fa96e50e81a7b943a043a9cca0100a7322043c42ac0294c981fec9549045b0594b805c83c0624bd829c5cf6594c6412690753108044cc3f21f250e81728631a04900cd4dd8de07abb23e5ac1125965fd4b0498c027dd953219044e61f254e81728641a043b21ca0100d94ae8db4db8cfca88dc05bcd821fb65a81cbed96a04d803a1cca010e87428061e990e8136317f1a01a1cbed94a06e9b652c1dbaf94b061f2d0e810cba658045cc037219c1c65d94b04bed94aa46c1364875a42b042886fae1f652c12ee00cf8cd8d81d6e592810ef177532640b07650c8241087532805d6e50e8100cd8cdcce0a94cc0ce4ce87e03a85cbf650864185a942a041ec7c83941d02d4032c2f43332a133433532d3262691bb3360fe337135136137006432306590c8241d6432090576432109050c9886c1580259514132187b964a0661f592c106617c2ba0ed9858042a150e0100dcb8706e17592c1c87d64b045167875963b041a4694717b0ecba5807f658864134c07707f0f93802e33232fc0ee327875964b0429d50e010e30bf0befecb8690490cb85280614a586c100bd4af4bf0bf4bf8bd8bbc8c8690bfcc806f83f83fc48029429c2a590e01f643209050c9842c1d97f64b07f6584241073752961b0402ee2b62632f62f72ef2650e02f927c0ab1621790bd37725952410eb0096535043b47d05905b058468b2e7f52c10aea7ec96a042ec5c8bd86b89f83a994a010bf0fea8780403fae901eafcb6a07adbf52c1dcb6549043ad94a0100aa8ba48dcba8bacb8cbb02d0bb46ac02e594010a9652806a2e596810a90ecb658042ac2942c480762ec1a3003210504bb1485902c1064075cb9d43b0765bd0ec10a85218041f616e4ca8107210b00ae06fc90cb8758043b2e160187b963a044b01c0214842010a85208059527310a058c6502c100abc890adcae0ac0284ae88f41b00372e141dcb87690402e1d4810ecb75804700ba731069edd8e81cb7d43b0772dd92411275c1a82901a696e58a8106600a949b4ab89fc7884d0ac0029cc9011e30a7210804010c8141872941b0696e1ca8107d15d4a506c13c3b65d601fd9764904027c2642a32a427d2a616598752190549d8c681142a58ca0123661d9241dc87649043d03f8023ed96310907f658c64124adc87319043c03e8023a1e727a27b2730642203c3a8906f527641a0772590641fd9641905f87c963a04010c40410f40a73108043a7661cc641008c89cc9d49e0c85902c1987d43b0721f50ec1fd96409043b438c01ba26d26e2665c9c07cc0372e5c185b962a0616d8ca81dc96219072db50ec10ec9658042ffb27f52c100894997b2ff66c10b90ecba780438a1d650ec108026026123a2631220a96538069ee596810801fe0a754280429d4ca019875419054c9906c1165d9641090401a52380edcba8042a1d4a0100a8752042c070fea75806a3b25a81a5b862a07abf2e281227dcb864904023016423206f00765200401d94c010fe1829484201232003d96540904017522a 0x43a994e01a8ecb6a047d47cc04b94a14e14e242f4ba4b300653270461fa1b7404d09f849c02a5d4012ab27c3600098757049f42d0cd470a74a14e50ac1437b85d42b041b87f09bc7e4047b4284bb4bc4294b42a54612701e732ad9653290659750ac1389d81d4c86010a5321804b5c6cc9d49da96e18e811e4271a75b43b04cc0792e3b25a812a10eb875804a8f72e1ce4100ff92c52c8ffd2a89ed0dc99a9ee58e81133dc963290658f50ac1389a3f5084241268012b04bc32e50a01269268011a8fd92a4fdd2a92acfe128cefd2b09d12b4010c85c136a42f2ab23e00cba960532a50ac0ad0b0dcb954905600ecba2043b2e8e011a10ecba6804989700b96440402e591812e500cb9430772e50641dcb9409076590c641009641304025508c1873941b04025500c1009640304690fd429d94e0123937636f1a42e7a7b953a043ec7b06987b48c83f87bcbbc4a08a04a8bb0046e47547646f3ab47800a87630402a1d94146e067108241851bc21cc8201011a90c91c51c91ad1911d0ccffb2e524122e1460e20672e01c59da2321ab1ad1b416837123016e3b9853962b048dcfa87ea16e59281011b51b8e8d1c002ea50c10b94308043bc23a30118d0ad1a8ee11ad1b0ee51910f4e80bc91b48d51b8cb09b09b49b89bc813e0097641040261904116e13d1a30086436044e04e44d4fd84fceec4f4581113e16216422698542190696e5928122800a5424048a48e85908c0b905a4ae8043c4244633b14644653b243d37946622e4673250b327f0b412b2ab0b506f3f213c091a8c847d47d88e88807dc68c7d0790043b4233af4633783b2363148804fc88439439839c3a03a48e07808b888888ccd029d94a013cfbb6619524136e2b6a7ec86a0404373ff43e3ac43f3ad4384312e646122932054ab87a44a84f04d4026194411ff1782250bb0b715d6e58a812bd1a0184e46ae96e50a812311601b81ae1b70b76328046d4bc8700fe8e990e90cd0b10f88947e47f4029d95011fb187df2fb662813ac13a86b943a0614a506c12ebfd9410904bb0042c3f44334344353a242d4263694364372f5236654321906196a52c1550b21daa52c100cba840432ea16010ecba88050a8e881a87ac02e1d84100ba91307f661da41fecb769050caa46c100ed9840432e90e010ed8658076e9086410b92741e687a965a0421d50e0100754230439832dd4a011250eb12685a964a043c40215090116500ef8da8ff4dacff8ffcfdcfc0ccd0807a1084afce908806cc7ec2a1cca010a874280402ea18c12bd00ba86504cfa1e550e81008763104e88021d9041007632604e3b700ca863043883e9906200fdb4505712007326c6d926d68a909bc4941e0ce9da7c643a041da9ed50e81688c88a48a88ac8bc03650c41db5f94b0772fe52c13f30a9671bb65281643b6d4e01128532b91b04e8cda03f0ea3abf71a81c65d93b0403e93ea3e22fe3ec00ecba407fb29da41feca86904ae7fb2e46410ca732804d9cca6a2e592813b832922300a75340443643b63661750a9328640a06a2e50e812a500f80ee0ec4f8bf6ea1a411418471a01f61f722d3703e22773743752a700ef0ca8ef4ef8ed8ebcbc8efc69cf809f8d8c5c8388a0e9732a365ac1235a7ed96a04ebc9ac8d83b1f)) (cond (Nat.blt j 4) 0x50e95c151fe1ab5d5aa192e46c14b056d47647d4781ad016e14b57817856c93d4ea978c037250410ed943805b3f63fb22911c2cdf1960032e10410ed8758041a5c260570222016cd4a16ed6f16b4e9425302b307843a546909d440149d6b158ae1b252c15660605292733e9276016c15e14916e549c32e1920152c00cb862054a94a14b403b2190153252f5715300a1531016985f49a8f94f9c2016ad5cd3fd6d169548b23b656814109832150a014274f50d4994954a94a14b94ad5ad4b197210e8152c016c14dd4e14ed4fd59958559405a656e5ae5a04e336c208c4de48c8ca07d05e95890f261d90641464016915b13e13ecfd9480fdd288fe14a12a92dd2b05e0fe405a356b4f85ab5ac4f957d4fa3755ae2722764223f21fc3f74235390c5d0a9c51702f83a02f9132df65ac1170015a4bb13f50a51e16b50fa58c84241015fd59d3cd3d169d6a13d55e52f13d8dc56a8a8cd943b2d0e015372d086413bc3bd3be3e200d95450491ef5a82d538f43b23e52c14089c7a69fb6568116112b5364ff4ec876d94b045f0d9b61be52c175c843a07b3f61e810ec752804053c4e957c57d4b136657f3bc1ee2fa5ccecdc543b31f11e96e10e81015c939d5e8d9120ecb868054aa1ed90e8152052c1e21652b352452f015bd4dd38d3915dd2b1398d84b888cb8d94b042e190e01a7b843a053907e04d54844cd3c405334bf5654a81f63321f71b913b0fc3384bd014c92fd5c95cd590cf15d4fac5e10d06dca8cfb43aa1ca01cb8d96b050d1080ba080ea721804342b5735755762ad87b932a04056e57027da7c652a0468babf65a814cf890ec05620ecb878052f403b2e101195b29d6d0ac1875b42b04cccf97abf72281c87d96b0404b056356432d566569621940b055a4a802a18860186b932a0405374ff4ab53e4ac53f5604ad5384ae561562376da43219054e44e1fdba940907f6ea5241dba9419044dc3ad0c8d852dcdace9c4d87e823f75391fd27e3ba253ac053b53d4f510ecb19750ec1b65d43b053d13d803ae424ecfd96a05972d0e814f1014b09dcecee1f65ac14e30319750ac1b65d42b0418d3b805274ef52e47c52f53047d52846447e5312f95320073212041cc8420108732180429cc8601db421090765084241654210907690842410094325040150c9410cba42804dac4b01d8c860136b863942b04407c00ba9530574fb4fc0f400ba941042c004f74bf46c4ff52046d4f84a52ff32432532732832a32b4e732f0c872180765884241fd96329041bc5f11bcdb41c10a003f611413e81a90cbe128900620642ba2e74604e1ecafd8b0404f14b94654f84f94fa4f24fb4f387a942a053d2ea7f52c1dba954907b3eea28187a952a04dcc3b21c60134aca1e98868135ba6cb42a05972d0a81653942b050e03b194e013b4ecfba6a0404e542c42f4ad43346e4353b20138d2ad0dd3a90e13ad0e53910e93b4ad4eb0ba0b2ac16b33a0602a80682a9701d69ed94e81740258c8c10095327047f5cd952109047d41d948601865942b06996d0ac1424 (cond (Nat.blt j 5) 0x13c95794fb4a066262a5fc492a94a98ed6e0afd7c19c16a721b552c1019dd7959e19e59c59a96b59e99ed4e54a0ad452d0d8afc9850d7f654864120766863f659464137b432651b04066c63467566d5e36775fa47447e4a04a90cb9548059a12a87fdb9519055c52b4a5b05e85e5b86d54b0599cad99958c97cc06686306715bf6734ba5e35711ff65442415ad1c05bb66e66f4386712f11f8432951b0772e546410198d8ad9b19916e99b97c52d56f95b218e54ac15695a8432510b0406606286675b56686695b666157d4ef5b766a43266b5295ee46946a57e46b46c13c13d13e1669842109044f84ff55084241f54210904021d0d0100a7434040210c94113d161987d54b047366d96f54b052c52d55bc6d4d46546800fecb507b2fd52c1162eb9f54b061b2d0a810fc398d98dd8e18e4063b63c5a963463e0064325076590ca41421650b0518a9ee59281fd9650904fd0fcc05a26356273ffcb9d54b04adc1c4fc93907f7fb2e56415a6080a8b954a061ae552815b3626275018bd0b020189ea3ae5a815700ea8438057b6ea3552c15ad018897a95d98a55dd8a98ad5e188d7f14fd2c55e58b18b40365d94147c0ed9628043b658e015fa2752bc3a22202fd009654106595086412bc147d90887e1884aec4c21ea54e810e60f70f862c0fb0fc0fe1310ff12d12146b1250e80e91221b45848d0a84fc3b618e014332e20f03e216c1350cb6538043c45d91e53bc3b44cc4d405f95e156d62056e62162256f5fa5f35364a85706233eb6244224234244255fb22610c86414373fa5f546717917a22b646846c0032e5141386852d48e05f0ef41ed4f47952b57801d8994db4a8c6a53d95ed2891ac2b83aa196015aa4ba0b536a0af36ba7b865a061d6506c10ea75180405f25ba5f95675fa5fb5685ec52f5695fc3e45fd0ed0ee0f00f10f20f54610f84620f92600ac085d081ae27d26e3b826152d1e35ee16356d12c5a253a017c56e55997e57c8fe4ffd0945bd7850a55b12a56803ba7d96b051e57b09b14994e0e12a161016dd7e17a48f821291601633b65bd53c578017b96d95897dd7bd7a15955f034b04ef0cb952804713013213153e5354ae23a5b6014815d94d16d48e405eb5b353f5605f35615e55623bd1a3fdcb949045d08ac5bcec16ce9ee18e81a7b952a04285486502c10a812a12c12b0d1fc646832046a3ae13812112da7c653a048902902f91945880ca7d96b048c56c94b1d6a18e810fd134017896a83aa18e015290fb1321353a83b64680a50a60178179d4d57a17a56e97a8ec85f08e45f55d8b8029424615bc46322f076016fd3f16f4307526a0087657051953f54990ec57005bd5a55325e55b753400cba7204e891d06b4e84253a1ae52264047853647956b4771af4f347a016e968978d4c16d179432a92ad439429233428 0x5aa9b8d9a5ba806a673972b53618fbcfcd5b0fd8e85db2d0e815685e823663cb42a043b718e013f6204fcc00875340418406a17344fe2b14f21af1bc1ec11af8df4d99af03a1d4a0137d311b89f1a653b42b045949c19c8fc89c4da118c072967e7314fb4ef1ac1e91ea38d8e1d6e4ac14fd5af5ab1ec1ed01c9dbbdcbdcc19f8e8cdd9c8dacd6c1c959c18ea10a816b72770cba63805a84036e99412dba44ac00c9005321204072a1321c9ca1d6d0ec12746b60a7521805a802004ec2029d6e4ac112d6ea6a601bedb8dc919c8367867767c9865329048e48d5afdb80072209abd9e9aa9a8dbddb88d9807213e300b8755046853b92b05ad1ac1a81ab9afc3b214e01ca8d95b07217652c13f20199d6a8201a84201bc1bc5bc99fc02ea1dc16a11098194ee4ac163663f33b63d6b701bb5bd53844e898cda45d426a912a021d6e4ec1a75b93b058ddae3b2be62c101bbdbc18f9bcbf6ea42413ab421a90b047ac043056c3b067d01b91ab1badbb1bb5b958855cdbb9bbd6b53b53b98893bd3c2597652c1103b0ae54ec787a963a045278087430804901b81aa1b9dba1ba58d9b857f55bdba9bad6a53a53a97f93ad3b06f06f46f82887b078429429c0258c9411e387a964a04ee854e36744294203e13bd22f63d27766001a95b95b99af97e9ba139d388ba4ba8c8cffd0a82a10c2013bb67227a63b5fb0d09d8f8efe614c864162b018bdb89ad12b0aac5b52805bc06b926d26e2ae01ae1a81afdb81b85ae57d559db89b8d38538938d3903841b0a06b2b347d01add9fd8adaf98b1afdb818b5ae1ac57d15998b9b85b896819952fd3813857d538938cb34e412106cc6d06d46f41e01e46de5508424107907a5310b807d1b91bd009643105ad12e82a538938d3a48cc1fd3b58c1a0a10af6b306506d5ec66d01ad19f1aedaf1af5ad57c558daf9afd2f52f92fd3802f464f34d2e5ae1ae5adc321cca012694e10806b26266b96ba6bb6b36ac5ef6bc6bd57b4bc24b4120725044b72ad0a84771ba06c87a954a04025944c137006436d3bd07901abdae1ac17b1ae92e5ac4aecaf0201ab99d9889ad588dad9add891abdaa17ad895ae1281ae55dd8f12d92e17b001d951010765418041d950a0107654380429d952010a965480401d9098100764360401508441005432106550c8641d54321907d50c86415432109056a03b6552010673371802e5510122400b9846041cb6e7d52c15aa679cb8d54b052a12a41952cc19c1d99e4b65363357f5b25a469689785b01a857bda89a8d7c19ed9d16dda911b1a9558c763037ac87d54b04a0be66950c94fd96e0b9cfdd9d96510904c3a50612ef4f543d333261138728651a047dcb8659042e190a01019d18f17a59f19f59d57ad1999fd888bb4dc21ee55281b87d54b052c4e4b566f))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x162b0a96418042a590a014f30ca9648057dc019084410064321044804f04b0afcb846d06a46d86d56a16a407e27aa7367e97377ea7eb7387e37bc6ff6717ec7ed7705eb5ec7205ed5ee7bd43847f4a14a228af4af8b8031cc86017f11a32e0964210907e5084241421950b06ea484241db9210904689bf868c6ac56202dbfc48cc2767205f50750a59654329046f89802adef41c51f0ed9efcb851e51f51f82b52812842b928c3d03dc284cb194ea4ac11e12f577f7a001ee5e85cb5f81f85f89ee9bd99a1f8df9178978d7917947897e57e85d5ed803e611410c4bc4a84d96f5ef04a36ea5464101ca9cadef9efdcb1ec1bcd6a1f85bd06e46e87003210705bd02dcc82016f417a00b743405bd69fb6528125bd43a9d96015eb6f5741e01983e17a81a41a847bd4620a94734210716697390e507601ec1de1eddee1ee5c99ec5ee9eed6e14bd7d42696f57916c8d95ec8e9ded0ecde3b03b246c3b401c8dc91eddea5bb1684014c8441005321305ee56a81d94c6015f44292179402e1d041064cb7d94b05790700cb94407b2fe52c132906f4c3c002e1904120fe7f64c82413406fa7ad77f5773762384a923301e91eadbe5eb1eb5e95eb9ebd1a4192972d0e8172b0edca580419cbe18a42d91b5e91ce9e982f11990caa42c13a301bd5ea1ea5bd95c9ead5957f529159888c89022365e1108b5eb0077f7676f47a76f57796f6571573622626620eafd98a0498ddf15cd3c5bdcfb08f9dc1cdc077d6f27a57a656f7a85bc5e2cbfd94a04fbc8b88f08b1cd48b5cb1ce0fb8dc43f2d960172f73a01de9bbde89e8d5b15807f47f08ec8e92f41fced17f5885cced9764ec123e735a7edb6a048f15b4077f2f8082fc7815f003a877473236b01dd5cf5df1df5df9dd9dbddfd5f568d6916a56cd5ddae96c1ddd0d9aeedbb652817784370702f6ea44241fdba9190402504041092f17e10f1ca40875a94b05549afdb843ad94e012a9db6541905ccc076c77377477576d77676e876a93b050b0d99dbdac4ebd0b8da019d8caa46c101da5af9dc5d8d4ed68ae3b652811cbb54b87ac8a47e08a1bea9dad0ec13b83a100cb64105bd9ab0ee0e843b2d8e01632b41b0772d04241117a94dd7988a14e089c072a6b776b73c4204243a63b24d7e9aa1c89bfdc9c5a5ad1ac9d72d0e810751ed4e7021d6e52c1060075410805ab9ac1a98a909e4a977195064147637b01ac1d8dac5d91d95ac9cf5cd9d994b9ba94fd581d875a93b05bc5581585589af1aec3dcb921905d6f672e72f73167e01d85d88ed4ea1c95b9407387206ac6ad7607616ae7397326756af52a7636760ac0ad0ae0b30b40a30fb23e0ba27a0f76b30d4f454fe565171dcb950904073673d73e73f73776073826b73adba95090406a973d73572e6e20fe3f63f93a456c5ec12bfdb950907fae5424112812d730 (cond (Nat.blt j 8) 0x56f41878ba93219076e4c86412380760b1766062fc186c1ef6e34ea5b9720721062e94cc02d90c010b3061e0032d8d410b35295670a70b423223923a2692782727e26e9062ac1873061949edbcddcc3b210e010628c1820527c8fdb4a041837062dc3f218e012680018b7061fc182b062f8182c062fc18e0060b418b8062c5fd1d9818e16a90638818656e06e17f56e26e33b23b33b43b50f70042103049e0ed7ed084241dcb210905086e42c12782797f500b84200402e1088100db94504036e51c1987db4b0661fed2c187edb4a069fb6d28106b00cb82504036e114100fb940050ae5068143b942a0418b63600608c183c0bd0be0e95a2060fc3a83adba5ba839c88402a4c94100b93250402d9080100b642204ea0032d8941079863b92b04183e11a061407d87ac8b85a882c1cc1c5bf018290c8642805f99fae1aa55281062885a80061f5fc5fc818a57f3061f99bc3726061fc182c1af1bf72e42410c598cf41f08a879c7c8182c060b81f46bcfb46c86cdbfdc8d9c4d80d8407ef0628818a306291fc418a56a0476061fffb2e424106f16687cb92a04df87a46d07906cc7bc183f060c5adced1c806b04fcfa807ec7ed06285fb81879060998f2e4a81a7cb92a045a5cb86987b07848b0590183c060b818200ec642805eb0183edc64109061b2e52817be0a86418040061e4187a061adeb8187c7af060845061d419a1f2e928175cba4a0418801d50d816ea3bf6f31a100186d061b81867061bdff05fdffc3780329d48172d1a37bd3bd17f001874629f190a8161963f1c1ac68594f2cac13ba00186f061c01871061a418627a5061c818737a600fedc704a7f748186b70db11a5972e928100a4321051943fb19601dba3219043c526a83f97a37a92285b087cba3a05e91ae94f95c7edb4a052dc183e6bd0fec75805d7190e816e47af7b100183e06099ec9ecc18660619c183f060e1deded58c018697ec6681b41b51b61bb1bca543219046fc32e952014f410183e46846987b953a054dc7e1d899f8183887cb93a04182a1fa34b7a06b67e37b86b87a17a60018600618418627760618c186463e060f4e0a343b23e432a51b04fbb6e9442411f70018367ab060f8183f060dc18307736280618598018387e51684637e8532679060ccd7f239291fd13883a9d0a011403b29cc106346a00feca4052983eb1bb6d2816276774c5a5e885940060ac3fb29e0100ca87005ee03fb21e017e16aa77a6ac00182d7a1060d01835060d8182e76a060dc1838637632428060c51c4036e914107663a63e63f42e0c8742804182842b17b00b6432042e02e46a0036d914166e7e11a07ef6b06670ef36477977b01df418305fa7b822b7ba00b95450422d650601dec182e060bd7e1de05b1db9ddea3b6da817740ea853805fb6a32e5681467fdcb9190403b2d90108077533b768366c65db4b06a3b71a8143c53701dc8182506099dcdff97bc18287ab6b513200dca8705db19850cac42c146e7b60ecb93805ec9e91f83fb2c42417ae7e20ec64380590b2c6c1c86db4b05d842a190a0101da5ff1ff5799ffe9f210e81a7cb94a0723b6d2814646367611271286746785e6c87db4b04ad007ef7b77f67f77f87657f07e972c67e7f97fa6b877d5f85f25f972d5fa5fb63100da943058e03b6502010ed9418043b650a012363ec4e96270094211040250c84100ba933047 0x50858bd9840365d04156b5fa85a732a0729fb5ac106d4a5f590e81975d64b05aabd90c86416bf542a5d4e016fded7f64b07fb58424100d9613050cb586c1752d61b065cf586c152a961a072bb5d68100753130432e94a010ca531806e9750ec10019a2065a819a9066a819ab0668c1831066b019ad7ab00ed64507fb590241fed641907b50c864166c66e975d43b042a5d4a0172c6ea0618485d90281733ed6f43b042a5c860197d632a040065dc197e065fc1971066842994cdecc6c0206e35b881a01a4193006b06c581a98138001976064f818ea065f8197f065c018ed06684294eed79459c18ff060dc192144668197977b5bf374dba8419041971065b8594bd0021904c1062edfa0bac019504c1063c40194c9810c0065c4196b0a0062f818818d5a41941990064484c80065c019380639018e7060f4ca150681a85b94b041e432a14a012b300865220418f07e0001973065d01965062a0197607a41085ea9eb0c9d8b48918c04f9f9f23b652817e80c3fb2960113a1e75b95f55f65b75f74dd980065a01930062f01971062f819690658818a5062fc1973063d9dc81dc18f1060a72bb65e81063c832990e010ca765804329d0a01207fa9dae52c10659c31d90e0106592ea108641131062b71fb65a810629c48418be75c842a0418a5065ac18e4060c018f12b62bd2ffa7b954a0418650018b10659019650659819370659c196806c0fecba805ded0ca486c177c2f75fd0639d7fb6ea486411a45ff0cba86805cf97fcaa44b07fe1d6a4ac12b67b406590abd4bdfbdef588418aa1e6062a1df40064dc18ff062ac1960062b93f818f3062f018f00eb86580418ec0639c0064d418fd064f81936061c818e300c76340431d90a010c763280418723ae7f07f10619000600fe87580403a1d50100c87500403fb210100ec853040064ac18f3061fc1934064b019250628819366802e9d9c11818b37eb00ca76004ce8192d064ac032a1c810fb7a47a62818ac7ad061e4d061bc32a18a0106294186d3c182f2a8060b49fae9950241001925063b4187a064b418ff061f1bdd40f60feca88043caa1f10ec163c7a409ddc18750c187f060b5bc0192f10fa52b40063a81876061dc192a064ac1923063f0183f6f4064b418a64b3570063c96b92acbdc18212a14b45324a4001921063a41876064a418786f3775061cc182b062d5bb9f969f2e56814a90018ff0639c1928064801876062b5dcc1871062c8186f7e9ba86419043218ca017bb7bc060bc0061c019250649ea1ad52c177db543219049c40063e418e1061b41922063e818700649018a706089db8182b060b2e995064126e26f4a52b827b7ff0018bf063f818ff064801921064888f432a14e0109bec18f9063d4f909d5fd5498bed0a40061a418fe064803063bb6ea15241273061b89ac0063ec18fc063b423385620e42f1061f0187e0018f2062e81866063e41867063e818fb061a018f3060bde8418fc6e4063f418a06fb6f56fc6fd6fe00fedc40470edb438040372d1c112100da94704036610412372ec3e72f64e372c73c52046c6fa6fb6ff72072a23b2f06eb7386ef063bc18f0063c4eed080bc9fb018716ee76d7e23ff3e14215a8774775063e5ec61e994a81062c1ee90a00063ac18b3060fc18f20618018f3063d01861063b018e5060a1de81862063d5af418f6061e5bcdbd1bb9bd418296ef6f66f700b43230402d0c94100b42130522f1db4321907ed0c8641dcb3219050cae46c100b84320545402e505016803ee114169c00b943205c883dc183d061d803ee60010f727b)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1060941835664d986219041a6d064772e3b5ac10e852e0b86528044c721bb52c1065c697218a81061d00068f819ea066cdf8432e1ca01060f1ca150681062f049c1aa0065b58ee9f2e1a81db86219041a220086520041a2577b066f5bc9cadbd81861066900069c01a38069e41a71066b41a7b061e1be4025950c11c02e9d9413c19670fd069e8186f062d818f65c18ee5e2066edee500fca758072bae6281b87ed6b05dcafeb8a040068c419bd069c41a72069a81a636e56b8060f418f1069d419621aebb66281067c48067cc3d18067b14ca106c16ff172063f05d3fae552410086543056063f00069901a2c069b41a65066ec1a6f7fd62c3418e4067e018fb965ed4b06ea3a5ac14c3fae9e014c0069801a28069a41a61066dc1a6b0688c77f96282418e0067d018f7d65ed4b049ba7ed4b072a3b5ac13853c8777064b9dda997b52c100ea865040066b81a63068d01a653c19e30fca878045066f4183a2418e4ed43209041929b65ed4b072bfada81001a35067f41a3e068d819ac0678dbb76d4c86410659c18e9065981eee57b52c1062a0412d137a86b53b040068c419f9068e81a32066a01a3c062941832063a018b1c8eb96a07ae7f52c1001a350668c1a36068dc1a2f068a0196b068e01820068e418f713d73b6743e2066e4edcdfc19b73ee3eb1ff065b57811cc0068b419f5066881a35068d81a2e0689c196a7ff068e0183713c0f2068bddbd8e58e9cb04061b0187c196cd6d819d6dd6ed6e42c1ff1f99dcdac83fb662015fd721ee596817f206785fe1ac5fd4367a1fc062001a2a067c81a31068c81a33068ac1a240659c18b9068d01a35060cc1834060d418361390ef061b0186d5fb7266705e4775066d5cc419b37321fba7cb85a040068a019f0068bc1a30068c41a290659418b7068c81a33063c418b8062e418ba1376715e56a121ec5f85c97660c86417bd0aa0629c1a35d6432190661fb52c10a573206784b6b07ef66a7a27ba72d0737a37b9d987549042f3661c86417f37f600cba5205e8dec9ffc00688419e9068a419770688819fb064f818b0062c418b2062cc4c0399bfd7c978c197d76c5f37e8061a43184466068b47ca60c84241066a418ed001a27067e4193c12e064f8196f6aa36546412a1f0066a00068981a27067fc19f812d0d18d9b47bc19a7066a418eb0b2065959902a8ca104281065a5fb5a8400679019fd7e67e47247230019e30688c4a91819dc3f2e9e011eb5647ee062d159661f596c10689766148641d6532190402a1488167b0726776a07200ca5328072ffa6281cae965a07a5bf52c10019fa067c9f91cf1cfae1f50ec1061a003658d410edb85804193409cddcf5cd9cf9dd5cfc0932d41b04ca504281480067a819b2064fc19f2067cc19eb067901927061e5ef019f5061e8187b061f03e42bc457306d832941b05e8818b9065c818b60019e8066c019ef064f419f0067c419e9067881925061dc19f27ba067cdfc43dc2b55b95c72e7b52c157157306a5777b6ba6d43b05ad84ba7d43b076e9d924162945207e068069774732062a41a9df01ac1b01b40067a819eb0679019ed062b032e9ce0163e00a753105d6a58e817818387019a108752180421d4820152a631a0549904281963d41b07fb5042410019b90668419e00678419e2066e819b3063d818680678c19e47e27e37e411fe00365d141ba7d94b041c41d00066d8197e066f419be066fc19b7066c018f30619419e006784187f06199efdf8018677e1 0x48b6a1b6d6c1da86549076d504241479001b2306bac1b2c069e41a60069e81b2e097fc1aff06abc1a6a62362662a065c98a4006c881aea069d81b29069dc1b2a06cac1a7806c8c1afc068fc19b1069e41b2c063d01b2d06ac0192b064b0192d064b88c479d4ac6522065f548d4901afd7780fed96805efb2fb65e817fe6f106bf48d9efdf80193a064e48c48cb710c86411a9065a8196b065b402590841065b47a86fcafc7b819a6063947d158ddb4bbc1aa7066fc8a01aa2065c81ab106be8192306c857a97b01b240678819ef066d419a9065e9c2f1001afd06b941b2406c941b2606bf81af7068e81a7406c9c1b28067988b0036e580128026194c100a96520402a59501060e818e2472064b1efdbbc3b4d6f26f31e1063f8e06bf47d802a1d8416fd0756fe0618c4c5ad01ab116077475a964a04193a064d9dc01a326ad7e7063994c9842c10639b6e984241068a1d52986c1001af306aec1a6706be81afb06bf01af4068c019a2069a81afd06bf818fc063f418fe063fc026195c100d965305de4036d95c1083063d5bf1bf4198192f064c8193342e0648919919d1b438dea000698c1af806be818ed470466001aee06bd81af706bbc1ae806be47f5a881af010032ea0816e60fcba88041af00c192b1e966d069200068fc1af206bcc1af406bb01a2806bd41af6066d01a29064b90a5fe10b91891fd2c11d1a852ac006ba81ab2068f81af106bc81af306bac1a27069841af406bd41a781f9063e018fb063f10e0af41962064b48f01929224064e4192706ba41aed6fd068c06e51a56e1185be818e85fd067c93bc193f067a4193c069b819e7063ac2cc196aba9ed4b043faea2010bac7eb96a042e0aa0197e75c862a0419bf06bc8006b941a3906bb01a3a06bb41aee06b981a2206bbc18b706bc019ae2d0cc021cc90167a87cba6a0421c842012d0e518418bd50c82414a1ba6d54b052d51a51d1fb45ec036590c1ed6f54b044b1c8d1e4f450ca6ed5b06593546c158006a8c1a2f06b881ae306b901ae506b981aba06af90e96a72a7b52c16eafed4329057b018ba4be068f419b8001ab8068b41ae006b8419f5062a81ae31e717d7b376106a5819a663a126c87ed6b05bf03fb2160100cb8520457657ea062d81f83be9ae50e8173f73514214c420172a631a04183e001a2506ae41a3506889da419e46630628432e9ca0172a641a05ca994681ca6ed4b06597506c10f3001aab069cc19ff06ad01a2106ab01aa5067a01a2206ad81a39062cc18b51ba4f6063e87f5af879419b31c18b9062e818bb062f018bf063a09fa58b506c1962d51b041921063d0193f067bc1a7916627a68ffd0836550864142746842b470066bc1f41a31066c7fb5442411a1b9ed54a0419700771aa001aa5069b419fa06ab41aae067ec1a7f0678819fc061dc1ab06251b411e81cb976fc630627213a9c842b1bd09d81879cbfed9a04186bfed65490418eb06abc197c0ba6ec134068b019d9ac1a37001a6a067d819f706aa81aab067e01a7c066fc187406ab46c459cfe4fe908402550c414764696fa672068dcd0746f81af72c6e67fe06780f7ff461439872951b050a4ab10f50aaa1ae56c1001a66067c819f306a981aa7069e019bb061c01aa91ad163082e189c4841837061fd9bc1a2273626463029fedff9ff00069f41a6506a941aa6069dc19ba067d01aa81ac1626f6728068cdb89fe819bc7fb219b803b2e141) (cond (Nat.blt j 12) 0x57c018271b237c00a975204197e06ccc03b2a1416f4d9875390419ea5700629501b06f96a856bd642109041b5c8dbcd4ea50a814fc3e11a222600ed5450432e94e01d65410905dac59f2a3b56c176f0a85418041ae906cd7217b52c16bad65210904329486010c85218046ae16e50a811ab06bf86a4006dec1b6306bbc1ba306e901af106df01b7506ae01af206e99bec1b2906ae4aa89801e99d99dd9e19e5580199906df42a1c86017202eb0679419e60bc725679067a5a8019ea6a10df5bf7f636b065b81b230658558a61f50ac16ea53c7d3bc7e46cdd844f419ac06b85ba0006de01b6006bb01b7f06e801ba106bb81b7906ad41a2706e881ba30668419a20668c19a42a707767367467653a53f063581b7a06c8c1ae516027100ca874041abe009875504193d3690ca721805e92a1ad0ac16e5a63b42b05afc9f818b56e22a9ee58a816eb6b167e6ed963d52b043218860100d42130556eb1602c58418a90fea63804b0fedba807fb48424100ed525043994b93844d44c04d81abc001abe06dcc1ae006dac1aa70696665487b9dba86490559c9d819e752c13a4bf065a0861502810ca821806ea350ac131b8aea3b52c1137125001ab806ae81aa10636600958949d2e81a3212e06ad44bc006d8c1b2b06adc1b6a06dac1b6c06ae41b6406a801aba06db41b6e068b01af1065981aa127206263f6603a3528381dc196806d9c98128929819a62762b5663665662666668066c81b6606d899a48c19b18bd499a8daf99a98e550a81a93b42b0476bd6740a807987ca93a0432a596010ca9528041dccc55e04c1a841e04bda88bfdd7218e8106789ab99dc006cf01b2406ac01b6406d941ab206cf41a79065909ac885b63863a1dad55d1adfb50842416b7175065b81b2b06a98cb01b3906bc83c13cee1bf52c1b86ed4b044ad3f003fae1810ef4ae2c3b2197b52c1575069fdaa19c4006cd81afe06aa81b3d06cf81b3f06ab01b3706cc01a73067941aad06d801b61064fc1960069d01961065889947ed56316326334f84fb4fd536066c41b317ac59fcd772737726c06d98197052526763515bc8197200b942604db802ea48c1355e5e8cc941abd067d41abf1e41ef487f019393ea3fa66563a6a5634377863a92b05fd5fd8ffc1aae7f87f94a332637a47e066bd2a419b806b8c006cc81afa06ce41aa706ce81b3b06aa01b3306cb01a6f06aa41b3c064901b3d06b801935064d89847dd162e62f630372065f4197e066858e019a21ff6391f32f3222063e5a8d9b0856306cd81b34064e0c06aecc8cc801b22a7c863a04186a16b526066b419b2fed4219053ccc8c8901a781c032e1c010fe863805ac0bd21bb65681953d42b04006cac1af3069fc1b3206ccc1b3406a841b25069a01aa206cd48e8a62762857077a2fc06ad019ec069c81a7c06c9c193006cb81b2a5f74ee4a1879542a0419f863d42606863a952a04bf158c19a566c066b99b4006ca01af0069f01b2f06cc01b31069f81b2906c881a65069fc1b3206ccc1ab6064ac1a66064b08dc7b476246263684ee069a87fdecd8ad8a1fa81a6b172778069b0ba41b2c2f93f93e806ca8be01ab1067a58b99e4192e42f069e4206ae99b539d1f99ac1a364731eb001a7b069f41b21069908d86623272069b8880be819a30669419ac 0x1001bae06dd81b2206ed41bb606edc1b2406ebc1aeb068f41bb806ee419b7066e019b9066e82b5aa95c15d41e41b1476a0c182a7fd10506ce5be56b01b3a5716ae5246b1a8b942a041ae80676fe6f92b8063bcae819ac066001bb506c881bad06ba41bb706ba82adaa1aa95c81dd257e060dc19ef6af6ac001bab06dcc1aff06ec81bb306ed01b2106eb01ba506ba01a3a06c881bb506ed81a74066d019b506ba419b6066dcae82a9a99a9daa0bd95c01a41bad491767))))

set_option maxHeartbeats 2000000 in
theorem ok : empty (outer blk 13 620 14 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 13 620 14 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · have hx := x4.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · have hx := x4.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · have hx := x10.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
    · have hx := x10.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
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
