import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Combined decision-list proof for Erdős 107, assembled from the two merged compact-resolution cases. Credits to the original authors. -/

/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  ¬ (h 4 5 6 = false) →
  ¬ (h 9 10 11 = false) →
  ¬ (h 5 7 8 = true) →
  ¬ (h 7 8 10 = true) →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 2 3 4 = true →
  ¬ (h 4 6 9 = true ∧ h 3 5 10 = true) →
  ¬ (h 4 6 9 = true) →
  h 11 12 13 = true →
  h 5 10 12 = true →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  ¬ (h 4 5 6 = false) →
  ¬ (h 9 10 11 = false) →
  ¬ (h 5 7 8 = true) →
  ¬ (h 7 8 10 = true) →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 2 3 4 = true →
  ¬ (h 4 6 9 = true ∧ h 3 5 10 = true) →
  ¬ (h 4 6 9 = true) →
  h 11 12 13 = true →
  ¬ (h 5 10 12 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  by_cases c0 : g 5 10 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1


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

namespace CC8A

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,true)],[(1452,true)]]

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

end CC8A

namespace CC8A

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40081e400e10fd00a987004000000ef040372d881001fc032e98c1001f4032a5801001ec032a180101800d98600405802e61801001d40329d80101500d97600404c02e5d90101100b97600400a100d876204007f00c876204007d00c876004007b00b876204007900b876004008288007607f009876404008284007307c00987620400aa00cba530400a800ca9550405c03ea154101500ea8550404c036a15410110a000ca8550404c03a9d54101107c00ca7550403c02a5d5c1001fc0321d541001f40321d4c1001ec0321d441001e402e1d441001dc1f002a1d5410021c0090001cc1e002a1d4c1001c40261d441001a00329954101e00c96510407002e594c100700c86550401402e1954100400a765104008500188000003c100876540407c021d94410060098746040100261d10100000007c10098742040200261908100600976420407002d9510101a00000df040259510101200a87350401003294d810000003fc100ca53404018021d4dc10040087535040000007f04021d4cc100400a8725040000008f0402a1c8c10040065426040000005f040195088101800a4322040580290c8010140074322040480190c9010100064320040380150c80101100a32130403c024c844100d00532150402c014c84c1009005321104000000bf04010c8081004003210504000000af0400c840c1 (cond (Nat.blt j 2) 0x10dcb76804017d0fe976804017b0fd97680401790ed97680401770dc97680401750fb97680401730eb97680401710db976804016f0cb97680401bf0fe87680401bd0fd87680401bb0ed87680401b90ec87680401b70dc87680401b50eb87680401b30db87680401b10cb87680401af1b80f987680401ad1b60d987680401ab1b40c987680401a91b20b987680401e00feca580401be0fdca580401bc0edca580400ed0dcb9580400eb0dcb8480400e90dcb7480400e70dcb5480401b20eca5480401b00dca54804017517e09876380401ac0dca5380400bd0dcb72804016f17809876280401a60dca5280400a20ba942804017209874280401b10b654280400b10dcb32804016c09873280400ec09863280401e20ba43280401e00d943280401be0b943280401bc09843280401ba0d743280401b80b743280401b609743280401b40f643280401b20b643280401b0177065432804012b1340987618040132098741804013009872180400b0098621804016d065421804012a09872080400aa0986208040167065420804017e074320804017c06432080400a2098610804013f06541080407c03f72d0101d00edcb40406c0372e48101400dca90040000006f04036ea40101400dcb840400a000dca8404007e00cba830401c036a6141001f8032e9cc10048c03ea1d410039448402a61c8100206c 0x1cb543190401f7fa543190401f5ea543190401f32e9a8543190402e7fa852190402e5da8521904033933ea87521904033ca87421904027fc86421904023ba9542190402bba854219040377fed3219040375fec3219040373fea3219040371eda321904036ffca321904036deca321904036bdca32190403690e3cba3219040367ec83219040365ea83219040363320a873219040361fa5321904033fea5321904033d27fa85321904033b2f387532190400b3fecba090402efed875090402ed2f2fa875090402eb2f0ea875090400abfcba3090400a9ecba3090402eada8730904026dfa8530904026bea853090402bf2e4a8753090402e2a87430904016ffa5430904016dea5430904016b261a8543090402b52baa875209040075fcba109040073ecba109040239fa85109040237ea851090402ab2b0a8751090402aea873109040231a853109040139a5431090402a8a87210904022ba8521090402e7fe321090402e5fd321090402e3fc321090402e1ec321090402bffa321090402bdea321090402bbda321090402b9a8321090402b7f5321090402b5e5321090402b3a5321090401750fedcb80401730fdcb980401710edcb980401458001058c00c5bc0086c0013616b0dcba980401690edcb880401670edcb780401650fdcb680401630edcb680401610dcb96804013f0dcb86804013d)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40475875ca0b040235ba3ca0b040325543ca0b040231ba1ca0b0404b5321ca0b0404b3321ba0b04046946e875a30b0403f1854a30b04046a872a30b0402b5762a30b0403eb852a30b0403e9851a30b04043d462875a10b0403e5853a10b0402ed543a10b04043c872a10b04047d321a10b04047b321750b0402a3621730b0400ab2a1627540a0400a9217540a0402e1617530a04027b627430a0402bd617430a0402bb617420a040275627410a040273627310a040235fedc989040235fedb989040233fecb9890403f9fed87590403f73fcfea87590403f53faeda87590401b5fecba39040225fed9839040223ed985390403eded875390403ebec875390403e9dc875390403e73ecfa875390403e53eaea875390403e33e8da875390403e6fa874390403e4ea874390403e2da8743904026fedb543904026decb543904026bfea5439040269fda5439040267eda5439040265ed85439040263ec85439040261dc8543904023f335fa8543904023d333ea8543904023b331da854390402393a53aaa875439040165fecba290403a13a6fa8752904037f3a4ea8752904013ffecba190401b1edc9819040379ed8751904037737cfa8751904037537aea87519040135fcba319040133ecba319040374ea873190402f7fa853190402f5ea853190402f3da8531904036736ca8753190401f9 0x1016a61d768ec1015e659368ec1010e715368ec1010de15368ec100ee6e6328ec1015fe1d728ec1015be59328ec10139619328ec1010b6d5328ec1010ae55328ec1010a615328ec1013b6e72a0e81015aae7294e81015a25f294e810159a1f294e8101592db294e810158a5b294e810158253294e81014fa13294e810158e1d6e8ec1014ce592e8ec100fce152e8ec1014be592d4ec100be65aea0e81014fa1d294ec100fad38615290ec1013f949d9261ce810149592614e810148d925d4e81014d2a1f8cac1014caa1f4cac101492e7294a810148adb294a81014825b294a81013f8ddddb294a81013d6592e8ac100b88dcddae94a8100dc5dae90a8100dbddad50a8100db5dae8ca8100daddad4ca81014ea1ad0ca81014e0d9ddad0ca81013cd3e21d68cac100fea5d28cac1013d21d28cac1012fe5928cac1010d61928cac1010d9d928cac1011c61528cac1014a11be1690ca81012b12d59261ca81012cd92614a81012c5925d4a81012bd9260ca81012b5925cca810108d9214ca810109191d4ca81012d61d7286c100d9d50f286c1013e54cb286c100c85d8ae86c100d8ddad48681012ad2c21d68c6c1012ba1d28c6c1010c61528c6c100ce550e8c6c1010b614a8c6c1011cd90a606c10139cca5d4681003e4bbd89d5068100bb589d4c68100bad89d0c68100f9191d48681) (cond (Nat.blt j 6) 0x53b66372d6810178e5f72d68101785a9a5b72d68101ab2e372968101aa93966372968101aa25f72968101a99ab61f72968101a919f25b729681011aa5f6e9681011a19e25b6e9681019da5b721681019f12eee63296c1019eae5f296c1019e19fee1f296c1019d99bae5b296c1019d18e6e1b296c1019c98e2ddb296c1019f2a1f952c10199ee5b692c1015fe5f72d281015f598e5b72d281019865b721281018fe5b6a1281018f65b71d281018ee5b6dd281018e65b61d281011e663715281018d65b715281018ce5b6d5281018c65b695281018be5b61528100adedb5d5281011c6e63292c1016c6db2a1281016bd89e5b2a1281016c6e729d281016bd88e5b29d281018a2e72952810189adf295281018925f2952810188adb295281018817e65b295281017f95be1b295281017d65b215281009f6db1d5281009ed7c65b1d528100eed7be5aea128100ee97b65ae9d281017ae5ae1d28100ee17a65ae9528100ed9589dae95281017965ae15281009b578e5add528100ec72ebf8ec1017caa1ff8ec1011fe953f8ec1017baa1ff0ec1017b2a1fe8ec1011e6953e8ec1017a2a1fd4ec100fe6e63b4ec1011cf553b0ec10178aa1fa8ec1016ee1d7a8ec1011b7553a8ec1011af153a8ec1011a6953a8ec1016e2a1f94ec10119695394ec100f9ee6370ec10118615370ec100f8ee6368ec1 0x100fb964043ed90a017bd0b963280429962601a24787dbb6d854a056af63fa9681014fc895edcba49c48a5de534a90a301781df1288f0cae8bb83faa1a013bf014f0481de96f9280d0985328041880294c0c1300294c4c1567243fd5e41e41ccfdceefb7214e41098542804c8edb21528100b6424042d9086010b62108050854c2c100fcd6cd1d4a95dbc0294c8c15fb728c64152f0f92d1097521804ec01c81b83f725a010fb9628045b09b150a8c6c1521a30b041908420100fa94dad9328ec163516d1650097544057e825d50a015a7ea542190771fa96c10fdc7480403721c011e9874ca3b0425d4ca015bd532a10b05d0b286c1edca1090405f11e743fedca309049e150a8c2c10f642080404ffecbfeab04056fed9fb8b04056ded9fa8b04056ddc9fa8b04056deb9fa8b04056bb9fed8a040565d9fec8a040567b9fec8a040565b9fdc8a04053fd9fcb8a04053dd9fea8a04053fb9fea8a04067fedfca8a040539dc9ea8b040539db9ea8b040537cb9ea8b040535b9edc8a04052fd9ecb8a040531b9eda8a04067152bd9eca8a04066f52db9eca8a0405ff52bb9dcb8a04066b529b9dca8a0406ef6f4a87fe5b0406edb87fa5b0404fd98fed5a0404fdd98ea5b0406e7d87ea5b0406e5c87ea5b0406b4d96ea5b0406ba97eca5a0404f7b98da5b0406bdc87da5b0406acb96da5b0405e5))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x7fa8c424101ddd0f518d4ad9e428509d4c6814b6018ddacd3bcf1a162d1a35b763951b071fa54219042d5dc9dd03a0480d0828cc544b98a1b13a5805f506090194842014e417a6ae0b6420804284b9cba49fc28d49c3fb25a010dc96280725fa96c10b97528042cee5f28ec14b0629731a05094c428156c018ad6c5da43d43fb2da0176e00cb985045bc02615101678b84ca3b0402ea118167000ca435045bd7ec5c569589c03b729c1207b02801c771fe96c16b3dc8ea5b057d04989b02f36ffb22815e31b6e7a9ec1168b97ca4b0490a3675b6dc74a0428c2842958f8290067957d6b36215ad57f1691630fdb96805300a543107b7290e411aa66a1df41e0fdb628043f6d92010fedb6806db28ca811b61a80bea84ea3b05ccd0d55a41841bc1d004382d5d85817e0f982e83f72560106976f1bd1b5425073dc6ea5b043f71da016fd6fb6f12b56eb00dc8650403f721010ab5bb5b1384dc1b41dc03ed90810ca9825d4c2010717e7595ac1d819c1a0043006a22c2364ac0600752e22ea06406106606500256d13157b40f19ca50acfbd7104cd6b429d2f53593cd1a5833965a6dc01999cf15b04c15e8400a8533046a49fd98c06643ec7262a006c6624ba1a800a54350405681322ca7e21c2b02a003faa1016d69dc5af26596ca32a044b02795894e01a07c804275650a55a512b06120712f (cond (Nat.blt j 9) 0x162373b37301988032e8cc14f736132b060e418217e76a966fdcfea8a0444e801cc59a4cf5d94a9c3bcab43fb2e6016346b60b10b856c1332aacb7ea5b072e3a96c16be66a7736aa3a63a06a43381b616a66e15ca21d2e8ec16f107a742ba1b057a04d4e804d3b2d4c6411e1013c84ac89078365fa96c1cb4ea3b0403b2d5410fed96807fa8c8241ec54219048bb73fa9681018987b1011691399085d42c10f16e5e542109047d8062c062c87a45b45a41e83fb2d6016622f200ba54605bac1f48c5bc43a542109043c49808f96a9be8cd8ce17887a01a4e0138dfc479401d508810fc0ea1e600a8545056bcbc4ba84210905f98b66e217430a07b7210e410b97218065f210a81012ed8806f478c18665f70645273801d508010f40c75428043842e950a011bc5a64fe4b42e86360b97428044e5fcc4d58cddfd2965d328ec10fec768041890cd0c41d0c420100ec75505e0b96108042e58820196ca31a065b150a81489f407bc5f31b05ea66c06706e50891ae0b0a20ba532804bacbfdbe5b8c8a41804cd2f50ec50fbdcfea9a0458bf94c8241a94e53b049f1a91ab051968807b74b907d2fb6f56250dc942804af90a5cc681429851a052f15f9aa0c9d4428101ec86b1d997e07f1ad0888aa069802a14dc11c4a449563c7fc1fcd0ad2c1f82bc03a94d41120629831a07fa94c64100a8313050 0x13bb07c16d00a542504192c3281ac61ac1ed8e1b6007532404a6e907f00cb75504da0d929538cac1ea5210904032e14416a167700752120403f94d417addc8fe5b061f28ca816fb01a9818383f63f8ecb8629059edfa03ab2d7a8ec16f823822a6e21be01abc1bedd728ec13aa6bc060c80567202e5d52010f5187b03e42063f10c0ed97c0056577d17e0974218045e85bcba0b804e99f8690da8182ab6c874a042bcfe71d7a8ec1672017ed59d48509c6845dd9e52ccccdd8c02622683c5d85ac019084810b9621804b09ae87806b17e12c1d80cc0bd99d9990588ed1889df0400a26123f117dd2bdcfccbcc959d59b45865f28ca816200a0217530a04067f00c975504032e55c136407473e23c6b61ae1be1b60eb2b42a652600a8437043907dd9ac389b944c25b20ca81666dc8ea3b0404f4975ca3b046d5abc0336234063a0fe8e88e90ce818aa5e20bd5ba4201b4ec9753905ab4066c148c8cd019c18e6062f4fe16810d0e88015084c10fec868054e16f95e96d1aa8ff0fd25d720ec1019c9d914b126686ea0e50ec6b067c54b80ae8dc002950cc11210e34c1a8595c9e5d6e8ec13c32150a011311f53353b196b542a059f124f656c5f400ea54504190c4201ea53109050bdd942588420186b542a07a908424167400ecb850446afec87439061f290a8106173d005dc8fa5b0538caddf)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1063cdc9d68c57a166319f9c9a5e9dd9c02e5d4410b9ecb7539059fd7d5cd418ad191947523060f8182776f0639d5ec92351f57391f72b72af1f60694b96e7200063c1c9003298d0177d63f00a632305f88193a1ed4ac1dcc83fb2de01062a4187f00ba76005180db119bb2e18e416795ef060e07813f5da418210638431ef1f11c7c09ed2cc8bdcccac4aa418f2d78cac16e0002dd694a9ca95cc47848b56bc06fd064d1dd98e079d94a60652dca038583660e25a400ba536059d57afb2d4c2410e44e0087b02cc7a82bc03635a377300eca3505b804060cdeb0aa0aa9d887a5cb018ba0985218048bc89d6a52365369b85c32b048b007e90777ef57f064b45cd9fdca43905ad8f782ddfc9cf90868c2c10b101f98192a76c62e1bd3d1f11805c0ad8ac0ac9cc1cb0988893f728c6415151b300a4303046c52d94983ec913f19ac81c8b7ea0f022e064c95728821a30b05ce725f8cac1dc8e32b044d25b208681006f41d4842011b24a81b0b6c852a04c855ec6e46b402a622a0ae5a01ac0c6e84a06fc2dd0c2012fb01aa01a0fe1f800063f5cfd8846c02dd4ca01063e9bc02a4cb8f925ae8ca81cb7ec5b042a15b17881e7b14c42414a77bd07a0d96218061ae8ca812756edfdca3090772bf8ec107917e67f7dedcfbf21f8cac107f72601af5ebdacdcd44c04dc1f41a1ee516e70a032b325 0x76e3a96c1db7ea5b05f84cd5e84ae4588cb4ca4bfcdafb6e8c64100edca1042850e51c51bd0371061e4f7a1b74ca3b043080192e41871061ad6bd4ddcac00618819be060b0cc1df08821cee86c1007531204eedb5319049a15cc65a3061b40060f91a818721fc082a02b048c186c5325aa72600bfc028c814167e2091099c028c40412645a786b532a04186800cd49b43ca1b04952c0fd0003fb29412fc3324ae4a8678db4ea3b076d7a8ec14a823dedba10907fb2842414f0b42ca1b043da5b6d0a810085ff5f95a95a123f7673ab3a547919795dac18e34a7064d7fb2d0e4143c32a1292b21fe108b150ae86c117c7bfecbfa5b0405a557d7633a7fecb75905d991f1a994b1c81fcbb2fe8ec1017c1cb1eb86a46c01e8196c6701ff4a21c8a88c12d88856c022767603a437e401edd911e9ab989089489089805ef065adeb59bc7f8622f5af2716b54a14b52291a20def4db4dac18c5ec7e47e93a47f18a5d46811fa017b43fb2e2012f277e0f52f417f7aa66c0c8992a819681fb064807c11f87f52c88b01dc277a5a61a81ad2a006007322022122200186a1f20721f42311750018ec5ea00ca73405e9d9a4029cc8c17ea2401d50d81065a969c021d0c412687620b6171061e8d90cd91f840ef2ee2ea76876427a23c06d5a07741291ed3684a4524060b94f210a8c2c113596c842a040) (cond (Nat.blt j 13) 0x12270680018ed0a62b22e46fd0aa06906a06bb6d842a056b8ab80062e4ad42c9bd4af08a01b41b9ef5bcc197b3231019b926c06b7f13a31418ad746d0cbc6064e43fb61a0133e064e9fc8e9818327fc2761eb0952dcc018ec4f2019fcacc2c1bccae88981ac1b1eedbc419793210dc95480419b62690687ee3a000985460418a9646c0caffb28c6417f8062c8898a993b13b929150a842c12a772572b2270a2144d82e5cca011e4167973ca1b047f909cc428177600dec898adc89dad5dcc8a00324065c029cb7262b707d1819a057b1fe96c106084ad1594187154adc8ef67b1d2812f8065061f1fda52e14e813772d0a5d468102e7214e81279063fc8d8bd1fc870db932804dcee57286c1574329510a05d9c036e7a82701dfe89cc9d6e7215281063e88c4bbdfb436e552010db942804db6e5728ec12a8429531a05a94046c2a52a618da88b1fa0ba80061f5ed48ec4ec1d947a100db960040372580133d3ab3e93e55c2dc2d09ffb23e96c11fd46a37c7ee378062b818784680ca84183eb6d874a04a8cbfca90acca89efca84d9400710637b0362061c87f9ef8ac85264d85ea3b07b614c6411e107531080407c9ac9f5ad818f613a8ec1843ca1b0610b286c196d842a055903ec0061bc029508c1da54219043fb69601eda4219049b899da9c8a5d06400fedc605db8f98d88f903fb6e601 0x4484ee8ed862f8061b88e8d888edb901d57b97c97e191b301bbdb329063b4480182b6403b72541388841966061903fb6a6013b16bf0f06bb136dba96c10bc3b2b97da5b04bcc186933d3a94819af6c1880062e9ba83ecc9142818603ae0ed06190ee0f987f550609829cac0900edb85043fb61601069061e8036e1801147897cca0649c03b6d5413a086db52a04bb4b4bdedc3109040063edc064ac1aa95e37230b6142e42e80063e818b26e22a8307d41fc3ccbf003fb6501060dce94391abc183b3af3bd31a064a41aa735ff4dfc19a5611202e150a010b1061c8f9818320c6ed781c802cc36d50a010b50b601ef97a818fe1bb1bc19aa12925b6d4a81fec310906d4b0c6c10018aa15c81ab86d57986de5b550a8196d852a052916e88ec0063bdadc18a7061bc01d90c410d75428042dd50a012ee1aa0be0e500ed98504d84cf42d8b3bd6616a1065fcdbcdd418272bb065c4581e85be6e17292c16a6258b86b56f803b5d5410d9620804af03276334060c8ed0182096b852a046a16c52ed402db614a81b6d542a056b91e08bc00638ca846842f1f9dbfdbf41dcafcb988c81e019a532d0609ce0678c9d81d4196d7fb3ad3c18b7067065a419631be0fed76804b3380adfeca43904900754310418ba062e018b626697c854a04182906632bd7ec84a043b6dda0126bb7d854a0422a8066067)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1065c0d916a96b0d99fa839004e7062a52bc19250f10db9528050429750a04183167f429510a044f43a403819211660c2e818711386e33b7062c52bd2cc54e3062950dd0e488818b727f3b92ba2fb192c4196b2bf5a55a7427530a05ef8183267e0bb0bd13b0bc001a61312c4186f164063fc4d9b84ed403725881265062b92b0037259012bd4bf062850cd8ac93b52f700dcb60052b0ae8ce8cf18a61468116200a851304300a5311047e98dc062606aa0d332636672ed975390509d442811004b7061e51fc18ab0e142d0b800196072806accac44c84e418641fe07e26736207406491a6ee7f03aa0629040679819e023b07f0a93b63b207812b0a06f62383e40d9742804cbc9c9bec1d82b18a5894197762f004310004cc888c1e41e0bb018763aa42a062a00068cc193d725061ac99019215dbb566f777106afc01d4c801064984fc1c4196c1fa00a8547044d03c8ff4fcc3dc5d0498032e90c16f0483c8036e58810f343d402985bbfb28c241842a31b057ecc6e9141871425062c7b6e10e4100b8540065ae10a815fa1f962400183f3eb00ba860044064e87de1ae90a81750a8c428179d017fe18a8c6c1cb5410904193b67701bd08cc18f05f01ed1f15fc5f2541a30b0546750e4064e418a51f13f90619404fe0e757a0619806f1230063b5ae43fb6a2013ea0e4060b1ad8dc8186c32a (cond (Nat.blt j 16) 0x1025ae0ca81532db8ea3b058f4acc0062e9242c4782b101808077c4cae4ed8f067d82c0217042a472063d80066cddec18e1385ad22b80e818727100a7437041b65061e86ac5f43c9da01e45b07102ece885ad198192c4a0063b0307b00a7303047adbb428419b90029d691a909d819b801ddce00a7540069d08424120594ac83886985e1d8c59c36dd0a01061883065a036dc86016eb2b56b1168074001aa0066a818b81c68c92680ea0702b3062b831e40732785a25b8069e01ab0064801a3e2b50639adf210a810018b606f5f6b7ca42a0418e301db819a614aacea09905fc4f418aa067910891c11c803b728c11be375008543305da0fb818e82aa06d6aa1be6e497ca42a04abc0062bc010840c106cd05e818a50ba540804ac419344f64e6005410104dd05a818b706184182d6f54697cfa4fac18e35ccb538584e3065f56e56ec186546b2ec2b1001a74067c81af117706288bbdec9f00a85430402a550c1064c819304f44f24e44e2167062e018b46f24bc4ba3e6065d0196e50037218010e4443a0f2892ed0b94208052f83c419f1060f1db8ca03dcf981b22007532504a0053103056d08ec19ac00943130430f1329750a043c9a983c45940571b93ca1b04df4dfc006281cec1ae62e47a71c025d48811f54c192616b202fd2e0187613d6e83bc28b993a018aa43c2a308ef8c80b4b6 0x1064adefc1a33eda542904fec1b632b212500fedb4046fd2e52d4ac83fae5a013f22b92ba065f2db7216815f35fd42d3ebb97ea5b046b8196a43e001a2306f3f606cf908419271fc06e1ee77946d0659fb3fb6a8177a06aa01aa22fd4c5845ad6069811b803b6e4414eb3af0bab6dc95a054cadb6a12815632bd3bd7b513f2b1064852954cc18fb3eb1a7098421804021d09c10639cd5f3b6d954a049060f818f2d95ea3b075d7a8ec11a40b9532805084efee5f616c15f0324b9ec85a065f20ca81ec8fa3b0406722a184ca32a049e0bfee5f212c101d067ecf9018f51ea706f1d9d0ec03725981110f0df82a54d098c1a2e4ba069c04e4fb818380b9ecafe3b059d4fb018bd3b5225d85e32b0401bf2e843f4bb0659d927723a06db43658ca013ea067d879571b71a40958857a21a5006f4b990f52e41965069ac4d173e90648cdd0a1403f6e141063801868d87fa3b05c8c19b3001b79417e818e401ebc19314cee8f9478121b273d063ad2ccb3e8166067846060bdbfc18291681b6162101b6d3836e4c6015e25e0063a018e2169b9c832a04193b27900192e4b02886544281061c418a53eb6b1063944f56fc0064b12b8d1bb63c3bb0c2adb98efc865d42816232007a8064a92b18e825d4820100521010418a06ac1385ba06380f98186c0097542044f04fae728ca81219530a0436e48601)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x4ef8197f00c06f908fc2c4195ef81ab100da962058adb9418a90031fc00db966044ac5801b65001a20060a88ec2b418403b694c11c01d9084106ef819644ee6ec67a062e1bd8506698b8d1e8bd539818a81ad1296ba6bc6be76c0b974180479d05d482810b6410805c9dccc0069e8206ee99d018ae6ee0a713a3b36ea06291ad8006bc4193f2340a62267b14a56829c1a6543942e06dd990f25a15772ae51fc4c0628c491ad50e10d056b76b906dac1a3f561741a30b0538026104201473008641704197e144d84d47c002300a25828c1a61064ec889eb528550ee57d1ea435201a41925da4e32b04187e6bc5660ff4642a94337ec3d0a41b712bb77e069b031331ee4e4b97da4b049ac197b06846f0124ec0a0068f88b41fc5269061d2d530cac153f4310650648419371fe7a947d0ea5792a60fc430061edae5fa46e0f856b76d78cac11eb86b521a0419ab065ad3fc038193422907b1fb7a647a0e757e5767e643453207c068e836b674ca32a055e453b2068d419a52ab001a2e313998894e81e90b089c1e4d7a652e064c87e5e911e03955d0bb0b80192a3ec064c1f90ae01a3606ec81870feca2190451b23bb5a91fa1e76a11f4531065a41967b74ca2b053e801d0848106694284792df20ca815a42be6224f2001a2907542722207421e847529064b47d1dfd1cc3815bcb9caec19253e7 0x147f060336067ed4bc798e6a332f068a4b065fddf418e30639539fb73ea2c1526067d019e80edc9680570624b1460c97da5b049974da3b065d768ec14204a20c9720804325d0a0177e7e2065cbfb6842411fc973da1b04006985d72330c9419ff1bc067c4c88ed4cd819ed7f7066fd2a51f0d8d1e4186f061ad3f52f419eb97da32a0403b68cc124006df1a7202402a149414c021cc981067b13f019ea4c03b28cc100dca330419b84f2113d81832064a9b8818b40699818e02e5065c8decafd3b0721fb4ec14be001b754dbe4021d480106fb8029cc9817254bfb690e41feda5290403b68dc128b52a062e03a9e89d932174cac10b9720804aec3068f018244ac066ea5f690a812b106a851a9bf51a006f4421730b04bed1a00068c88066f01ab253e4f06ee06fc956fe7206ae6f006f8818ec5802a0c8417297237fd63f5ff6356314e7fedca390418b0feda30907fb68c64100dc3230419a577b739b64c32b051764480068ac1b63065c49982e08e1f8d2dc19b14c1beb39a9418bf6ff66b201aed3681b61418233b40638d78c18af72172306695b9dbadfadfb5bec1a716f953900a85230419b6fea520907fa9486414b635d80fe0e1f2008ec43644bb5370678cf06ef89882d08d1efc63f74b5066cd3b5bd7b6e14a4109b89bb9bd97894d019a000d06f959fc18b96f90b2062cc18af673) (cond (Nat.blt j 20) 0x65d7286c1288069b99193bd39003214cc1853ca1b07fb714e41462b7dc54a041ab806bb13ec006bcd6f52c5bc58c49881ae54376f9851ca0b0484350018b90a500fedc504dcc183e068d3fb25d6415b9fedc85905d26c23006b810810ec18ee94c853a065f214e810ec9428048e90b90bc19a9001aea07e4ba068814e98b92ed2a09f93993841bae4b653e381ec0062c41f4db01a311418f7062bc18ab76753d4fd3fb068ac2067fd4e418a932d4bd7b97bd7af6c1e8007c062a93f01a2a0775db825f7216810018ae07a068b83008754004197b062ac18a76fb39d8d4e53e4fc4fdc1a2706094fbdfad70750018ac07806c896b8a2fa367068b15806060cbfb728241072378201a27975ca0b04fb9ff0dc08c5b812e52b8196c853ca0b0500dc854804006afc1cd2bc19f552f6234b047d3324b64bcda52109052a81ba2c85da3b054c41b40070060a81ac1a20369001bb106f0680688c1af95a55377350707632529c706ae452fe3343e7102060a41a819ff368001b81a225320688019f052a4ab0621418f8066ab217b4ec1653dc006c061f8187a73e52c4ec06b89d067e818912f2068001adcc5a067fc19a37a10639c18e94b54eb52b067e41a1633385ca32a041a2c1419ec46533c4a74aa063b018e47aa3e8200061f41bab069b41a5cbd807094029cc84122306bc95f81a40294c841 0x1060a01fc1aa60018f706cbc1c290e306db475fb5317b57a97bd5f95ab52d0d3b4029d4cc166c76a06c801b2c734065061f01b11bc78019ae060981f41aa40018f50709c385e9c1b6b157e5eed4ad6954bdecd7dd6a4029d4dc152334cb54d01af60c18c1b2a4fe52008f6f263a0bd5280018f35f752d533064c5290c989f5fb44002f818b00b90796f806a800063c41bff0bd06d9d7cd695e8c1a713ac5a10b6381b2747b4fb4fc761763071a4197b4e5278102a03438349066dc192f062cc18a54fe4a257d4fdeca31090490b87ea5241e7636060d8b1e2001be0068cc1bfd0bb5a3082981b655f1301b257614e30b40c406bd4506bfd1e41b41a6f06bad0e418b3062dd4ed5ec1a69202dc65354f77c182d0700619d0cc006efc1a3206ff02e818ee2c1b2473e065e09d41b645f07604e2071982cc2e990a0100ba641041af200b7641041afb4f64f54750693a6069ad5fddf5bbc306b9d0d418af062cd4dd5dc1a65125f6952810740b24ef5302374f23a268ec01ad0b8006fdc2d52f50c05066bc1927062ac18a74f647a5755354f5feda539041a620730b052e831a30b058b519c3b658a01002c51a86c81921063f419e3060bd5c54c49b81cc1a3f0740018e40b00620a937f06990186c06ce97b01ba62605e65785d3e944ec4cd061a9a0abfedca1904ec01a3f0ca3208055328ca81))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x1b9d854a055a3fb614e41fda3109041abc72e003f4193106e9c1858d55a837e73ee56b06d8ddf55815c419f753e063d55f425d08201063e16f1a00192f06e95f6335697ed7e15607f5631252e45081f82a5594006d983e9f801ba4798c9fd17882901b1d56e53d5246a41ed0caf55901a64081abc0b506799bc018a006cc00765060f41b2f061fc00f8064e9ff02cc1aba00192b0f706e85b62f1a75bf302069e43c81a5a06a2be56b53a73f3418312bf068940064a9ef01ba0698b9fc040064202058c440eb6208041ce0104ed2c94e55896e98b81ab85bc6a43e67624ef7a453756806390737c3af53c53d53e0019277b906df5762b7ed072fd5856e58b41ab762f5bb2c4e803ae59010eb6328043ad90a01114cd59018e64faff6a281069c59fcf855a5ca418f35eb3aaebfdc8a040064841b390ed17d0eb9548053d9cd1ce99d83ae4ca01069b43ae50a0106091c067e0ac47a40063f41b73358854ddeedebdf8d7fd6c455330c700edca5056a01ac18be06cc9dc00063ec1ab30e77ad06dc4b5ff7e10d4c54d5ee57f49a559c18a7066cc18b9b9d874a047914e9db81b2452906cc1ce01a51cc18a00018f906dbc95fd5337b77ab52a7bf5fb5ad094a14e419bf214981cd4900063e01b30070a83901b6e217f14c9ed9ea94a57e96b13b8366e76c06c881b2e736072061f81b91c478819b0 (cond (Nat.blt j 23) 0x4183872c065312810ba16e8ca8106c9c321486010e3001881af967b7c19a5064d4187d5b73295a67ab00184806be090042104041d60101ae5679747b81c6d064cc1cf1fa531090425d4c601004f9d10506ed018307207245b8501c6a5be0c3a19b19a99902b41afc06c90fd19e01a2eedfcb8a04013c6c20c1bb26fe481c685bc4d6d9406289ac8fc82ac006f8c1aaf619dc0065b84e81ba6641820281b6a4b5501cba009754004c9109d4828106bb82d4306af19c32e5482415ab23357a561001ba2136181b6655ff12c502374ef072d01b766f86f656030bc19c18895e4d06cc16d16a83714ca0106b8d8fd8dc2fed4f282c1061f94c7282c17af843ba1b051840065941aaa06aac4c5006b9c557f4ae66906ad41aa5115b50f58e42c02ec4b028c1af346b5a43f93e706e8c32037150a01060d81878061c12991840068b419a54a5061bd180012e064f16b82cc1abc638001961301ae31c257a5a106dcd5c1eb4012c66406ac01aa06eefa54209041c37edcfa5b056a83941ab806bb18d02d049550b282c157c97dc54a041b6e0049c1979063e53b0306aac1a7b6ef6e906a3f356f633fca3109041ae45ba001af51254ed66163f0edb968041aeaedbfa8b040064d84881bac5e863e63863c06b981998e95bd5c01b687f421e89fb018fe5653f31c025d0881539575065cd39851686136ab 0x106e9f2dfe96c14e10ae86c106f532ca0b043b610a0184dc53a040066ec69dda41c7b4fa5e306edda9d7e9f9d2d25ed50a814b709721080418e5077062ac1f01d8049650691ff81ae6fa4210904d19d95d85cfdddd3d098c707a5bf0d85428041bb213d0736aaed8fa5b041b6312b06cfd7d018ed063a4a4f706fcc048f06fb06801ce046c341bf65ea47606b8803e90d41edcfa3b04876073a5a877200fa845041aeb0745fd13806cac1b3f6a767f127521ca0b0418e800c542505bc41d10d01be196b532a057b419f2d7e8ec17394736b306fadd87dc32a041b36005dc1c6506bec1afd6ad6af00cb85306e1728ec106cac3d16b58f41b3706b8c3fc1f40081d3e061d9fb01a3806be1fe9aa80141a2b004074d800c1d3700207580006b9c5bc1ae906e54e341af320183b07b144a81b31072affb71d6410c5a52a10d90901be62f3007420205aec6ac006b905b025ec06be8b281af014183807806fa1cb90ac183e732060c99e99e19d99c8bc41b2a5b106cc9089a990066c81a3c5b45b55b6001ae306edc5ac906bbdca5cb51d4898ee01ba15755ae281be742a101837060f5cc41a910e8071dc193d73b5265bf5b53ad181aa9085999cd9d4fb41af93ee629001ae206b905a81830241be6201aee72c42900a7520041c2400ba960041834071d148d6cbe9c8424106ee7e9484241)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41c2e3ab79681d16b57f007bc1ba56b716106acc1d4c820116a17b1641651665a70e756c001fc7b41ba36b51770669c1b7d06cbc1939065cc1c01c233a87bf060dd9b46a01b3b06dec5e82e14ca0197dc32a045dd58d394007b07c074b07a81d2a4b6077281da9441de20778169c0294840100a53140401d4c50106ca55e401d4840106900fa5350403ea0d41070d99901b726ee6e616e064c01b41ba20640d853280402e14cc106e06a0a600785106e8c1d214ad06e635098ac1b2f06f9c3a45ac0067d01c2c1e0401ba262d070998cc1bf0074812b01868071818d18b827a27a05ea53157b6fa63545bb01b7e0a4541ae606ef1484006ebc6fcf06e841cfb0721c1979072b41b656f906e97fb6e164100db85505b8c2e8036e544116612e4c3958c8dfee771d28156806fe4182d069ec2c86248001baa0681ba060d0a16700b985704197306da44d84dda201ca706cf41b3f6ef6f10655f506dbc183f5f16a100db953041c3816212a3c4b4bb85ca1b044c55981a770aeed9fa5b06e77152810ed9428041bf294dc53a0400601b23c206dd0182c7740dae9af1ae17b81b6006de15b58c19f801b1071884c1c01e06ca86c0488032e84c11390609c1c2f771073bd1ec1829255a950b286c13ee072e8295c881bac62e72406fb81b3c0fd0a706fd18841bbe76e4ef5676e806eaad4f286c1 0x57e90fc2fdcec1bfd06ffd4c723b69681874da3b041aed00734c44a2505560edc848043b72160106ff03b721a016f5062b41d77061f418737ed061dc1bed2a06750e6072e5dc58ac5b1a8dab41c7f5f46ae6ac627fdca109041c680edc74805ab40081c7600329ed40181bf80070e25ff00718186a00676700576c00576900576e0060bf06b8c0181ba000506e9c0101ba800306eac0081bfe002e489c306ae7b728ca416ba73206f900225712101ba90c21211e06ed06f9c5a06bd9e44b41b73002d81b6606bc1fd819aa070e80223690081ba7066f4b100071b9fa9fa13b802150d4167506b94014b0052100041b23063e59a42002067c05843e9b980068c423e066b671062943071f401fc068f84943e05b9b9001fb066d56a01a0206aec1d270f20f76e31a516d07206e069067070e4007199890186c7a4070e0006fa41a2d1f9666070fc365d5201219e3b67e9ec10748c1a39068bc1a25067a419ef09751080418f07bc66a070981b2066006de81ab6fa7421905691ded6881c330619c006f907d0b1019ae06e905c45c839d3d9ee8da42841b7872c06ea9af05f85985fc5a4863e0d9d01d205af7a25725ad069809061e81ab4071d05b85c037214e01001be21f206ea1ae8590d9c1945f1ee01b7600b98530419ab06e841b7f0c6061dc18f9071c45b45f85ac1ab10e8765f714e81) (cond (Nat.blt j 27) 0x12f2141bb8ed8fa3b057e65f60ca8100a07906f0741c1c81de120b27f06a15bcdedc1c3372361addcec8bc1bb1534638557f57cc1ba1062d48f57d2dfb616815f4fed8439057d65f610a81002070a40089e9be80141d80104a81bbe00312906ee40081e75001b41942076841aa30699dac4489afd8c01825072fdacc18fb6b506b8419b3001a41901ce01262747c1b196f40708907ac070a01c263c485af87079881b3806bf018fa073d01cbe6b106091667e62f6e34740f46e9076881da4770070c9c99cd01c3456600d8745041b2106c8c8d610f686c1c84ea3b055842da1b0419b0b6c842a05abc006306126e781a04801aa20666ee06ff0a243edae1e981c226f21d36a6523b7edc5a04506bf47f418a10c7d41ae706bd41aefb6c542a057a9ab08a819ac0018c1881dfe06ca50983e01bff6a8b7c854a058a01cae1ba2285e801e709a590616e906fdc5113f9a843d9acde841bfd6ed0feb76805ca2dfb69681069e41ab76a30669519da9dfdda9406c3e1df81bfa068f0895c981af6001a795566990f75346b362819ae59f41dfa068ec1b230658dabc1aed081caf1766236a31746a572542306bd46d0187701879c0f6264061f81d3e0edc768041c237fb6a0c75da3b047d80368c8c106bac0069d01cac260603c9ab41ca66ae141b2606c903b418e80606aa072a99f5fc0037214c1 0x10020c2ac186b0036cd07100311bc00102a81b8011b21bc00101f419aa0040769c0101ae06fa0055c1bf300507e0639001123c9a000c1ba2003077a58e400c400206ff98b40401d01cf007c06da01bf2064a9ab81cee060d0006ff01cc1de507807d2c1d81bc1ecc3ca8cd244c18adbddaed4e18d5eec1e3606fac1c3773f727c87da3b048c9b10bc5b85afd5d018b8)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8A
theorem erdos107CaseOneProof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8A.refute (g := h) ?_ CC8A.blk 28 700 29 CC8A.ok
  apply CC8A.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8A.value h 18 = h 0 1 2 := CC8A.value_turn h 0 1 2
    have v291 : CC8A.value h 291 = h 1 2 3 := CC8A.value_turn h 1 2 3
    have v564 : CC8A.value h 564 = h 2 3 4 := CC8A.value_turn h 2 3 4
    have v858 : CC8A.value h 858 = h 3 5 10 := CC8A.value_turn h 3 5 10
    have v1110 : CC8A.value h 1110 = h 4 5 6 := CC8A.value_turn h 4 5 6
    have v1129 : CC8A.value h 1129 = h 4 6 9 := CC8A.value_turn h 4 6 9
    have v1400 : CC8A.value h 1400 = h 5 7 8 := CC8A.value_turn h 5 7 8
    have v1452 : CC8A.value h 1452 = h 5 10 12 := CC8A.value_turn h 5 10 12
    have v1656 : CC8A.value h 1656 = h 6 7 8 := CC8A.value_turn h 6 7 8
    have v1929 : CC8A.value h 1929 = h 7 8 9 := CC8A.value_turn h 7 8 9
    have v1930 : CC8A.value h 1930 = h 7 8 10 := CC8A.value_turn h 7 8 10
    have v2475 : CC8A.value h 2475 = h 9 10 11 := CC8A.value_turn h 9 10 11
    have v3021 : CC8A.value h 3021 = h 11 12 13 := CC8A.value_turn h 11 12 13
    have v3294 : CC8A.value h 3294 = h 12 13 14 := CC8A.value_turn h 12 13 14
    have v3567 : CC8A.value h 3567 = h 13 14 15 := CC8A.value_turn h 13 14 15
    simp only [CC8A.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c7
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c8
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129, v858]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
    · revert c9
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
    · revert c10
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c11
      simp only [CC8A.Sat, CC8A.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1452]
      cases h 5 10 12 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,true)],[(1452,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40082d000a10ec0098764040082cc007e0e9009876204000000ef040372d581004bc03f29541004b403b29541004ac03b294c1004a403b294410049c0372954100494037294c10048c0372944100484032e95c10000001bc100ba9560401c03f2154100500ec8550400c037215410110f600ca8510403c02ea144100300dc755040383c00329d44100c00ba7550402802e9d44100800a97570400eb00b87550400e907000a875504008a003981b402a1d4c1003900261d4410018c02e5944100500d865504010029d94410021400bb000000f04021d9501002e0021d944101d00a87470406c02a1d14101900a8743040062009874604006000987440403802e590c100c00b9641040280261908100800976420400a100ca54504007f00ca5430405c000037c100965440401002a1cd4100000023c100a873304007500ca53704007300ca53504007100ca5330400720087533040000001f040261c881001a8032948c100000017c100654260404002d0c90100e00843200403001d0c90100a00743220402001d0c8010060064324040100190c8810000002fc10054320040500329454101200ca5130404c021d44c101600c32130405001cc8441012005321504040014c84c100e005321104030010c84410000003fc100ca503040000007f04021d40c1004003210704000000af0400c840c1 0x11b92240e987680401b72220d987680401b52200c987680401b31fe0b987680401370edcb480401350dcb8480401ad1f809876380401640ba96280401a91f409876280401600ba94280401f009874280401ee098732804012109863280402200dc43280401fe0ca43280401fc0ba43280401fa0d943280401f80b943280401f60b843280401f409843280401f20b743280401f009743280401ee08743280401ec0b643280401ea1b906543280401671b209876180401b009874180401ae09873180401ac09872180400bf09862180401ad065421804013b1a609876080401a409874080401a209873080401a009872080400b309862080401a106542080401b007432080401ae064320804017609871080400a9098610804017706541080400ab00fdcb40400a900fdcb20400a700edcb40400a500edcb20400a300edcb00400a100dcba604007f00dcb920400b000eba940400ae00dba940400ac00dba9004007700dcb8404034036a614100b00ca98504012b00ea87504012900da87504012700ca87504012500ca87304012e12300a9872040082b8012b12000a987004006400dcb6204007500ba96604007300ba9620406002e6180101600a98600405c0365d90101500c97600404c02e5d90101100b97620403c02e5d801002a80361d801002a00321d8010029802e1d8810029002e1d801) (cond (Nat.blt j 3) 0x403a6eca53090403a4dca53090400e2cba53090402abdc853090402b9ca8530904017efe5430904017ced5430904017afc54309040178ec54309040176dc54309040174372ca54309040370ca54209040172cb7610904036cfca510904036aeca5109040368dca51090400a6cba510904027fca851090403652eca875109040360ca5410904007ecba310904007bcb5310904033aca53109040273a853109040138f543109040136e543109040134c543109040330ca52109040336fe32109040334fd32109040332ed32109040330fc3210904032eec3210904032cdc3210904032acb32109040328fa32109040326da32109040324ca32109040322a832109040320a7321090402fef5321090402fce5321090402fad5321090402f8c5321090401be0fedcb80401bc0fdcb980401ba0edcb980401eb0feba980401e90fdba980401e70edba980400878801e41b10dcba980401af0edcb880401ad0fdcb680401ab0edcb680401a90dcb9680401ba0eba9680401b80dba9680401a30dcb8680401a10dcb76804017c0fe976804017a0fd97680401780ed97680401760dc97680401740fb97680401720eb97680401700db976804016e0cb97680401e90ed87680401e70ec87680401e50dc87680401e30fb87680401e10eb87680401bf0db87680401bd0cb87680401bb2260f98768040 (cond (Nat.blt j 4) 0x1007e3b2e94641009bb2e61464100f97b71d464100fc3b29d464100fb87c32e9d4641012c7b21d4641012bf721d4641012b72e1d4641012ad0cbaa1d4641012a50c36a1d46410129d0bb2a1d46410078b2e9cc641010abaa1cc641010a32a1cc641011f3f294c641011ebb294c641011e37294c641006db2e94c64100ebf2a14c641011d4ff2a1d4c641006c32e90c641009c3f950c641009bbf150c641009b3b150c641009ab7150c641009a119b2950c64100fbb2a1c86410118bb2948641011837294864100de72a148641010fcf9aa1d48641005eb2e90864100b8ea5d0864100f82a1d0864100bf6a1908641005c72d508641010c329508641010dbfb4c8641010d3fb0c8641010cbf70c8641010c3b70c8641010bbb68c8641010b3b28c8641010a858b2e8c8641010a36a0c86410109b2a0c8641010932dcc86410108b29cc864101083f94c864100ffbb54c864100ff3f14c864100febb14c864100fe3714c864100fd84b72d4c864100fd0fb3294c864100fc89d2a54c864100fc0c8ea14c864100fb8fa61d4c864100f93fb29424100f8bf729424100f83b7294241003fbf2e94241003f3b2e94241005cbae614241005c36e614241005bb2e61424100bcbf29d424100bc3b29d424100bbb729d424100bb03bb2e9d424100ebccdb6a1d424100eb4cd32a1d424100ea3f294c241 0x7fb71d64101493fb69d6410148bfb29d64101483f729d641013fbb729d641013f3f6e9d641013ebb6e9d641013e0bebf2e9d641013d8be3b2e9d641016e7fb61d641016dffb21d641016d7f721d641016cfb721d641016c7fae1d641016bff6e1d641016b7b6e1d641016afb2e1d641016a54c3faa1d6410169d4bbf6a1d641016954b3b6a1d6410168d4abf2a1d641016854a3b2a1d641015fd49b72a1d641015f5490aeb2ea1d641012d7b729964100cbbb6e61241013e7f6e59241013dfb6e59241015c3fb294e41015bbf7294e41015b3b7294e4100aabf2e94e4100aa3b2e94e4100bebf6614e4100be3b6614e4100beb2e614e41011fbb29d4e41011f09fb2e9d4e41014ffb21d4e41014f7721d4e41014ef2e1d4e41014e53836a1d4e41014dd2fb2a1d4e4100babae610e4100ba32e610e41009bb2e9d0e41012dbaa1d0e41012d32a1d0e41012b72e590e4100fbf6a190e4100fb72a190e4100c93fb550e4100c8bfb150e4100c83f7150e4100bfbb7150e4100bf3f6d50e4100bebb6d50e4100be13dbf2950e4100bd93d3b2950e4100bd13cb72950e4100bc88c32e950e4100bc0de32a550e4100bb909f2a150e4100bb13b51d2a1d50e41013a3b7294a41013a51c32a1d4a41011bb2a1d0a4100eaf2a190a4101383fb294641012fbf7294641012f3b7294641007ebf2e94641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x406e996a432a0406e786a432a0406e54bc76a432a0406ad749872a0406ab67b649872a040679649852a040677649752a040675649832a0406b95b7648432a040635657532a0405b6647532a0406eb875dc1b0406ee532dc1b04066ea87c51b0406ea732c51b0404e4b76c31b0403feba5c31b0406bca54c31b0405e5854c31b0403f8ba2c31b0406b6a52c31b0404b876ba51a0404b676b531a040579864a51b040638873a51b040636872a51b04046c762a51b0406b0832a51b0406ae732a51b0406a762e875a31b0405bd854a31b040462762a31b0405b9852a31b0404a076a521a04047e76a421a04062d429871a04053f642851b040560642751b04067a430632751b0401a7432627541a040430627531a040674327531a04042c627431a040670321c50b040476b76c30b0403a4ba5c30b040662a54c30b040660a53c30b040460543c10b0405e6873a50b0405e4872a50b0403fa762a50b0405e0871a50b04063c321a50b04046276a420a04046076a210a0403f0621750b040634321750b040161217540a0403ea627530a04042a617530a0403e6627430a040426617430a040424617420a0403e0627510a0403be627410a0403bc627310a040620321510b0405f6fedca59040334fecba590404fdfedc8590403a6edc98590403a6fdb98590403a4edb98590403a2ecb98590404f9 (cond (Nat.blt j 7) 0x40574cbae53b0407bca87e53b0407baa87dc3b040060bb29770ec10178261770ec100182d875dc3b0405bc984dc3b040628b54dc3b040626a54dc3b040624854dc3b0400608e1d76cec101ea2a1f54ec101e9aa1f2cec101e92a1f28ec1017e9fe295328ec101e82a1f20ec1014d2e931cec101aee1931cec1016a2e6314ec1014bae9f14ec101ddaa1f14ec1014aae9314ec1017a9fa295310ec101fa61d6e8ec1015f2612e8ec101d9e592e8ec10178a152e8ec101d8e592d4ec10098e5aea0e81015ca62e94e81015d9dae94e81018fa61294ec1018fe5d294ec101cf21d294ec101cd659294ec1019de19294ec1019e1d9294ec1016b1b9615294ec101cf5cb59261ce8101cad92614e8101cbaa1f54ac1014eae634cac101e832974cac101ca2a1f0cac1014faddb0cac1014f29db0cac1012e2e970cac101de61d70cac1012d2e930cac1018ee1930cac1018f1d930cac1012b6d530cac101db29530cac101bbe592d4ac1007be5aea0a81014a1dae90a8101499dad50a8101491dae8ca8101cae5ad0ca8101ca61ad0ca8101c9d3f9dad0ca8101b921d294ac101af659294ac1017fe19294ac101881d9294ac101cd5af21d68cac101aea1d28cac1017de1928cac10199e1528cac101ad21e950a81013a9da950a81016ba6294ca8101aba1e94ca8101391da94ca81018f9d694ca81 0x1001965063b2a1fb16c1001960dcaea5b040064fb2bb7168101bba63b7168101bb263b6d68101baa63b6968101ba263ae968101bb2e63716c1001870ba7dc5b040064cee1f716c1001931062e2a1f716c10018b0b96dc5b040062baa5b716c101b82e63696c101aea636e96810018a896dba5a0406b6d98e54b040062aaa1f952c10018a3d96e54b0407e5a86e54b0406ac98eda4a0406aa98eba4a040061ee5bae928100187996eb84a040061de5bb1528101aa2e63552c1001878a87d54b040061c6e5b552c101eea5f72d28101ee0186d96dcb4a04067a98dca4a040061a65b729281019da636e928100186596dba4a0400618e5b6e128100186196da84a040060fe5b6dd28100183d96d874a04066a98dc54a040060e65b71528101dee1b71528101992636d528100183396db54a040060c65b69528100f84182f96d754a040060b6e5b292c1018fae63152c101792e9f152c100182ca87c54b04006096e5b152c101d9ea1b152c100182196ca84a0407ff96ca74a04076476ca74a0402fd7fb96ba84a0407f996ba74a04073b86ba74a0407f596b874a04062698ba54a0407f196ba54a04073386ba54a0407ed96b854a04037d7eb96b754a04006193297f8ec1001862ca5fd3b0405a0cbaf53b040060fb297b4ec1018fad53b4ec101f92a1fb0ec1018eb553b0ec1018e3153b0ec1)) (cond (Nat.blt j 9) 0x15701ea060c54d83f71ce010fdc76804723a27e662edc530907b714c6412ea427531a041870217530a04bd819084201004d96f8182b2bc3a206287b7144241327510a0407f4ed9fc8b0407f6db9fc8b0407f0ed9fa8b0407f2eb9fa8b0407f0b9fed8a0407ead9fec8a0407ecb9fec8a0407e4e9fdc8a0407e8b9fdc8a0407e2d9feb8a0407bee9fdb8a0407bce9fcb8a0407bcd9fcb8a0407bad9fea8a0407bcb9fea8a0407b4e9fda8a0407b8b9fda8a0407b0e9fca8a0404a3edfba8a0404a17ace9fba8a0407b0db9ec8b0407acdc9ea8b0407acdb9ea8b0407aacb9ea8b0407a8b9edc8a0407a2d9ecb8a0407a4b9eda8a04077ed9eca8a0407a0b9eca8a04046ddbeba8a04046b778d9eba8a04077ab9dca8a040061a2a772a2810019beecafe5b040066f372bf96c101beb2ebf96c10018e9dc7fe5b040063d329ff96c10019b4ecafd5b04076ab98fd5b040063bb29ff56c101d8b663f16c10018eaea7fc5b040063a369ff16c10018e6ba7fc5b040066a41930a87fc5b04073498fed5a04073298fec5a04073098fdc5a0400648a5bf7168101cb263fad68101caa63f6d681001978dcaed5b04072eb98ed5b040062cb29fb56c1001975c87ed5b040065cee1fb56c1001971063e2a1fb56c101c83663b16c10018a8da7ec5b0400629ae9fb16c1001969d87ec5b0400659ee1fb16c1 (cond (Nat.blt j 10) 0x58a6146813f7063a8321fdc29cc34e00ce8ec818e9b6da84a0480681465bd4e547f0b96208041a1fd0290928b0019af2dfec19e05eb261062f97fd8ad5edc9c182a00a864504197a3383b0065843a51b05d063903842d6a1394ec1534edc843906db21d2815b64be478063e61a94ca817ed07d0b6210807aa108641b6c842a040067e9884029d44c146a0629419b55e0564241cc197e065d0032a1801edc863904032a58010a9380062e57b94d819330fda868042dc3f6a12010fda96804182e343f71d20106b2403150d415b7066b2e5f716c1743f729e010097544055f17b818ab097532805695af5efc187416506b0fda7480729d086410018257e022c22e1475c18a76ec5604ec5f05e42fa308d0dd81871481a1ee11e372b94ec174ca32a040065c818227bd7ec066dd7d56b50dc8a488c8aee5f152c100fb964043ee58a01061f51062843ed8ca01009862205b914e13917a16f0bca18a942c1843a50b065a94ca812f3b6ca73a04da818650fb6208042d90c2013f8b6ca74a06db1cca81742a51b0771f94ec159e9804ff7ad7ab00edca5043fb6a2010fdca8805ba97c05a018fb57a4e61f01f80fdc848043f721a01061ac2ea18a0120686c732a04a82a131cec1465068d818ae0ba842804c3e10b146c13401605721ec060cd4e0b00dc73504a85994518becbbc7061d8920013e 0x4032a0c41777069d4bdc36e9da0166e203fb29e0167562d3e73c2cdcc65f6e96810fc062cc183a12a00ec835040436ffb2a812f166901dc01c41b2106ba4187638bc1bd99a01843fb2a201060859bd89d3b4bcc90659bb6e14e4172a3ee283d8183e060d0d380064e8186b065f818730e15b75d30fdca380438c3f72a60161acd9ad88d9a428028428939526756332b906480bbc2958ef2a18c241b8fdc5a046dc6d43e58c201062ec26150a010098546056a019290fdb868072a10c6415457f6edba53905384b94193a6ff3e30eb060cc182986ba32a076ebb0ec1001a667a5ae94e810985318076ebb16c1ec5310904006984183b061a8196c068816ed6bd6ad8fd8ad95ca9ca843f6e5a01063f54e84c8e81b4325a0064941815b6ca84a041ac3f6d8a010610b1060c018838019c1980069802ad68418370619818350fedb68043fb6e60106a00fdca40419f97605b45a85a45601e06646240652a027a4ae0b963280418f60633803fa954157812848198a8a5b29ce812a336d07c651dc18fc06431080418e310da819216dd294c68100c87330480a10018fa0c74308053db71f952c10b961080403950d4196a531a07f94c4241001a2c0609819eb5f626c063a49c98a802a148c163500a85130569002a14cc157772f060c89543faa1a0107b53e3055818ad0fdc968053f4d9c2614ca01)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41b3d3d03836e95201101a3e6a763d33d3397e100feca4041f83b419bf065fc19a10b573a0074311042f8187f173175062cd0ec19e2174060ec5c42c0a94006d9cb301a6a0649418ff06d941f87d80372a10173d064d02c8193c384c3b28c4241066c431721c197b47b21d0e41065804001e8182e068064ff6ff2a281dbfec8a04db99d818a416dc87e32b0419ba005a88670240066c01b3e0fec5480403b14d412c1a3f063e801950c4106dc418be66000ba53505cd4194c4201061b0716610196f164742a31b059d43729d20106e668018b41a39063d0c96e1f152c11e4064c43b6e5a014c1dc062a0608818b6638061f98064bd20760a41e267042613f066b40081b24323337318ec062806d9c18b46366a62760a23c1ae1220060b1ce0db029c1868254d02644f8187c43633663a074060813416064b406b7066b001d5088106594a096210804187910372a1a0106486a542a05aa406723fe217430a0419a4001a34666cb9753905f0fecb9805a918c0cb000689e5a950a8196b542a05a95a859f49bc7ed9017e81aae06ce5ea02a595c036ea101063f81aab3da8d8adfc402a150c100fecb4043fb2e2017818a8638ba5ec3b043843cb85319044a84018d44a01867065dae1f0cac100497b1508641738069c25ffb1681dbfec5a044c83e5d0a01062ea5f6d5281001a7f06bc802a14dc1 (cond (Nat.blt j 13) 0x1001b3d101bf61261ba5361a40b6421804006ceda901b38066ec4151b019e313047827c470611d8029d4cc10e5064bd9fd0c4384182b0f84f953314ba41a261b7fdc5309046e06dc0066e0193a6a1064b41baa060bdabc90076431051c836e667c6f66f053048185412d066fc28c2f8f81bc83d421b41b6063d11f01a231b5061f06c83c4b9807a51b212e2e50019b506e941a7507b0be2360621c1aeb7247f421df8197d4ea0c1aaa0f3065941944061007653105aedafc19819a201bb8ea81fdab8072b1b10ac0975428041fc507607b5a60019256a706e801bb807106a9419605dbdc1afb065e05069c02e48c4372a5a0106b95bf803b28d410ec0db9628041edd0a71ac00192e0648536f306d06ed018237236bb6711611c1fc8186ac506a8c4ca862090449c20bc0a506bd0d1ba0659c02b926b0e80a40b10782e76fd001b29441a6f7f2066cddb9ae01a23067dd7c95f818b2019c52143f82bcaa4398288adc2e40064a59c1ff9ad84f01a19b003b2e9410790feb9680463dbf0183e063e8c6ec2ba172069e819355ba067cc18e2065251a880dba8680419f000c5425042a96f02d02e950a010e0eda540904af0006bf41b700a00a106dc970a5b97ec5b046b8193b0018375b3067b1cf6a1b0cac14620f3067a49f801d48401ec5210904006be819be6d206e8818ef67106db0029d4dc1 0x1061eb21394ec1c87e53b0437210a01068d8422e064940067e59b87c53b0610a946c1068cc192222b01bb42c84bc5f836e9d2013ec32212100197b2a72756eb1680b0b6da74a045ecfa9db03fcce8bf87c806ed065e418317c1a6607184182b1d750180699adc182f06ee81a3e06a91efcc943f8658dac2843a9ba4812b16216a1314ec147a207dc1a79068b41b74edc73090489088d6847dd7b6e77212810689c1a37300061c41ac06e8070f01826007542004bfc3e1ee51060a41bb4068e19069f819c4a419732ab2a929b8cf8c3fb2a60107a12413b08186e068011cc1a261fe063ec41fdb9dc54a04ca81a3146a5314ec1068800578742c51b055e578ee771d281067f41a2da94c73b0402f606ba819a506ad49d8372a12010661320681791b70a50619436e10a01b84c53b040065cc1ae606684197b06c2626ac6b606acc19bf0b7272ea7421904cdc4b82b3f95086410a027c001b6b241a30065e171630f90658d9c49d5dcc5886dcedc6d6e729d2810fec968048068888f5995aa45910a614681060d819f1a94e53b0725394ec1dcfea9a0437250a01001b630679819703c4ec3c4193b412851ed1e528d1dc1baf067a0187363f068b819ee070a83fb2da012c2ac1b21061a19a1da96815e891e1b64c53b050dd4dc2d90820100b6424047427310a05085d42c1831a50b0458d8a60c681)) (cond (Nat.blt j 15) 0x5f8c196d061e53b97ed5b059d86b83162083e4d068a4ea85adfc0006dbc316a3637ef30ea40163066e80b96d32b045a3fb4c824147f01fb86a1cf86ec3b6a1a012b7a86c31b043e44f01a2900dc3130419b37e7fed3109044e25fae9681ebfdcaa04ce03b51e0580006dbc1a2e2c31a133d37f7b100dc543040fc542190418a0dc5421904a3a1edafc5b04b880069a9f8de8c1aa600b7544041aa71fd0b306fef2a1086414297bf066f5ebcdfcdf4ddc7e81b691790098544041a230fdb7680458150b0c6c1c542109041877069f8a9c9bedf695281db7ec5b045db6bfb16811a31a963afec310904793613b0ec1b6d842a0407b6066fc2985069953b81a7b1f10718c1a670780679d3d85a003fb6c81082dc59458c4bd2cc1af4067a82e019fc0b01ff0be062b40069fc1b717200819fb1f71ec060d05dc68c02bb6af2a92e116b37d06c001c76061801d01a7b06ae41b2e067a419e30a2701864061981bef06ab41a7306c0690751bb281aff0f513c2ba06622274a530a05d294ca8106db419f7175064c018a8005310104196e5f14ec109731080420027ec7e8068843940234201a3c0e4ec8731904006cf019a5060f41ac1a72071b418374c18c1801b06c9b8c48c19ab060ec1be6069a81ab006c9419e00791e734b16e0a41f0243d84e5d1b306da01b667e106285f1b6ffaa2810e1175 (cond (Nat.blt j 16) 0x107806bdd5914c83101f4ee85a407b5241af46418690ef06ec8a8dfecba418bb7d2c4a06e812bc1ca406c99ecc18ab2c1a137797690771442ee06bd958d4c7f714c641fed5319041e8edc5980354381e4ed859407b17af0edca68041baf00c5315069b1442810e32b92ba15dd81d458463b21ca01eb41aec4418610e706ea89edfccb8418b35d2a43aea1a0106ddd2981c7b06bf5ea818a206eac8ec19360e153a2b706bb4b9419e20f9301af9b9d874a05dbc914adc3b72120177207113d1ee7b612813b5842d51b04400037144c123fb54424106c3b1138b9ea84a040735fedc5190438c388006af94bc1ae277b77f0bf1e50edca98048fdc510905cc4d63794dc73a04006da018310b706de89adf8cac418a31d1ddddc187306df01c250edc548042e4f881ae957022b06ccc1af5064aadb715281106064854a42de53714e8106aefb7f2a6811cac839819af001dc7c5cf8be80061b46a018818c1bf73e53e33bd2f956b22606cb81af006494712a32508e9c7c02a803e23e4061b061293243bc06fd0ac01a6572a063265f694e8106b8a53694e810ed94280470e023c066a42e5cca012ab001aa200db98504ee81a733bc3642b0ebfda8a041a6433f238b9da74a050a5d46810eb942804006b99fedda5fe5eed18d906c801ae006af803150cc1488d6e5f712c1b97d54b048c403710d417bf 0x7b63f16c187da42a041afd001d4842011fc22696ba52a055cdb8ffb70c641001b700709c3c94ac40f10f00e91f900c3105041c7e2f6391fdc310904c36306b98006dfc7e19a87fc1b7d1f61fa0688019fc4660e70bc001ab2060fccb41b384f1341d6960f00fedb30403b6e48126c06fd0e06aac036e9d4100dba77043b6dda0106fbc1c3200ba76205c9c036e1d4166a36006af65fb6d68110193b0bd4ff97edc5a06e9770ec110006a9c1beb1419fa06ea57b1c8818346fa06dcc25d4c60119fad88d587fb70c241064f170ad001aa4289813fc1be800cba7705fa01830061e01a7e2647a84f02b806ca4183a4e2143808f060bc4f80ba5318041d4c42016a26b0064c85a03808c36d7b0ec13e70018f611bd804f9069e42ec8dc2dd3cd69c18f9068941d0c420100183d1f40679d49c8ac6f407e2060a01876062e01bbf06f841bad078072c41b6106c841b330074211043ecbd4abc18f70639c1ad2ec1943181a6d22306a7ab2f40f656f2ec06c896ccbe81b3a063b6dc84a04bb0006db81b760073202056c0021cc94101ef01afb060061c03d81bb92aa06088bc018e20664b8441ba74b606f901cab06cb5ee819ac06eed018e6720f156a06dd5af8b9d6b801d440016cb9c1b3406ca03c911de8ddfc02e980810a10feb608045b2dbb612813bc45401edcc7b5062b561803b729012ef))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x402a10d4106a881c3906bf97f8db85f402e9d0015730fdb74804182a5f800db87104b9402a1cc41060b9ff3fb71424106fa83b610a01731c50b061371ce810018f5260066bc206be41cb84ad3fd2ba57356b069e4d94006be01c610a32b9071b95a17515c8196862e081d3306e8c1bb53322af17956a2e34ac20006ef818f30a22b8071b564d5c4196762d06fe81af7101e418f1575567062cd4ec1bb832b32e3c70ee3b7168107306d941b2d4ac3b0001bbc0a02b6565131062c54e41dd4455bc196506bd4036e94c1071a98a81bf7301aa877006713423c96b842a041be4327fc53109044af714c42414a90ff6bb531c10b040314c4c106ec1e2ae9370ec196ba42a0690b706c197eda4a052dc1b2206ea0e96e1370ec1001bb0063ac1d7206dd8193152d2fd0629418e30727b50659c19632a006f992844881ba60f71264b56b32ef473a43dc1b054cb042c1fedc109040063841bac070b8029d500100a54350419632fd069bc1b6e06c061fc006406d2a353200ca8450403f6e50106be5580182a061c818ba063801ae0075f1ce0194d80181ce81b6b06db4187c5245ba06e865f6152814c036dd5413818b4065d09c91b832c898a230311a01d3a0629b14b4c6c10f00ee427567001ba3062d81972270068c002950cc1061dc89f290842410e322506ea55f01a7846800fc53507fb690e41 (cond (Nat.blt j 19) 0x14700fd001cb8641ce306df81a01af9076981c2806fd81d2a062d41ae907b3b71e6687f581fc24ab47060ec1b7619aac1c303b578186f061ac1c78111a403b2a101269064ebfca8a041811fc1901880061a92e803fb2d8170999b461001be30c183e30006f881bf006206b8cec41af306cf46b4ca8186b2c1cb700b985304eb9a901c290018ad06dc01c72dbeca8a041868060c87e46b436e50a01250cc18a10018ac3b7464741ae47b206bb01aee060c01b6b322070943ad90a0122167d67f67500eb964041daa069b12b81be3421850b0523646252230eda84804884d001ca8074f81be66019172fc43f06ae4e9c18c1ac1b68631075d81bf825a1b628706cccba469803b728c106980186046400feca504029d40c11fd1ef5a432c061e07f0842a4283e62fd0dc96280761394ec11fc17c33d001ca206f812741941d7006fc91072b41b681e778bd90e41ab31b00eb84280402a611c1942a51b05137e06cfd8a01cf506ad9e901abe06b8029c1c65101d7106fdc7d04cc3ee50a01671667465068fc1bb6281df8147d50acce3fb6942411f61f501ffc1b3a075a81bec33437900dca73041832060b8422d42c4284a0a84d53b07b54c424100a87aff72281eb8fd5b04183bfd53109043b210a01c84d53b040064841bb0005310304c509ac4f019ba074fc1be106c915d15e95f95a802a10cc1 0x109781799ad87f0de40063958e41d2f06d8da0ed962807fb6dd64196b532a0430bb065edfcb8a04006ee4032e9d4106784db73a041941a7c06a925a9cca816a900cf0bfd1806062f803b2e14106fa0c621070881c703fb874b53b041c3900bd81d6a37600fec55051b0ce0bec1be5062e97f8fe01c376e0071b41828241c7d2329394ec13b10bf06df4bcc0071c57eaa10c42410a606cd439d88c1b29224063a403b2a0813ab07037c2f74b24b4062d8bc57e95c8fd01c336bc071a41824071e4bcb950842412ef0b50bbecb843907b290864146397dca4a041bbd011d4187d063cd49cdf81c60069dce988901a714a74ad001fc1b2e06f94d8c036e58811e80fed968052884076e41c61070f4026108816b37c1c2a181e33066941afffec5109051e861d4881ce71ff22f070d4ee02b47cc84b8001979071901baa06ca42eced0ef25ee952813b0065882aca87aebf16c127a011f01b26076d41c25401c373e62b9061f11d87ecce42a53f93e07dcce212e94e8194ba53a048a41c2f1edd9ea74a052c40065c81c212bd308a41cee06ea41b2007306c881e60076c41c332cae3b7fb2e811823e11f02b4061dd410898922720290006bb81af41836e94e01001dc88fb7f2a281223074a0280006be81dab070b41bfb072e418b61ac1f13aaedbfcab041f87b3b6ff16c14ac84db53a050dc1c80)) (cond (Nat.blt j 21) 0x16b2200121f70ca8112e062a0007bb41b3112d07587dc53a041c6f002062e41b3106ca4dd8096ba32a061f28ca816b6ecaf53b04dc80073a41d31759c84801bae73206eb1ca81ead16067c7d8e8e0f768f80d3cf84a8cb4a40984218042e908601062ca1294ca8100a7427041bf0721a50b04fbf6eb94ec1073ae12e8ca8177f87ba32a058881c2f6700b972e070072e57f0a4362edf28ca81001cbf0f506e904d99c99a03d9343fb6e96413a53b53b642b6291e5278edba509050ec1ba04d8b803b6d5410eaba4d53b041b01b74460071fdca01cb3061c0733c360421a50b041ce27737af7b587ba42a041c2706c06f901c63db7e54b042c036dc8601066b7ca42a0405ecb42c51b05dcc4865b6d0a81a42c51b076d394ec15ec3be4f4001cb0064d41b7319884193d07499bc41e740e606dd449d98c1b690fdba8804db57b818247ac6e406ef83e8e9c3dd1a8cc0d9c1ec1a7422c28bda4ec3b040072b419326360e400a743705d06dbdbb41e70074ec02d50d4106dc0197c00ba74505aec1ca4060fc3cce883c81cb457f57756152128b8c3faea2014e44ae3e806ff41bf906ee0d8e5fad528146332907400feb55041a6c0feda9804180ece5b690a81da4e53b0400728c1be1064a18b02e82e41b680fa63606cf08dd8f01c676320b8428063d98b8beca0639018becb74219043b6ea2014b6 (cond (Nat.blt j 22) 0x41d27cb8731904006fd84955f0ee800678c1efa0ba8328041ca3110ecaf11f58a5cc681063c4cecb91e9cce82e5d0a013370019bf4214ea072803c43c81cb62e32e2001e72074e41ceb0788c1cf9073d55e81b6000ed9850518d8d41d2e13c639069dc1b7307cbc1af5078a81b6507cb4f4693ff0698d5cc029d914100a762504029d8d417a80608018fc062a81ea1062b81d330d96208051bc1cfa438d87e53b0424ee4732e72b24310ea0eb6e617a064f8bf95900071c01c63133066ad4ec1ca806db41f27241c3b063f41bc1a41d3a00cba33065f28ca81063d41942e5c86010097202041c740ebb9ca32a041d270db920805de54dedb61d28142900cbc19b9001e65070c018fc12b06df81b6853e201b76001d300e20aa064c46072a04073b81eaf73b69ce55945941f250652e5ae9ca810dba7280483a10f1001ee5070b018f800a743504306de41b756af2ba06dbd584dfc3bc0064b03073a41c2a063d83729ce0106ddc1b6d0eb0003fb7141064a41d2807a9dccd4f43a729fd4ec10dca72805b06ce42076bcde41c6a0f62b1072a006b096b872a04d2af001cfb06cb85c9ab8192206ed01daa76a07b840258c90173d061c65ae0ca81070a11999e01c2e070881ef0008732605cad4b42cbb73d4ec1181c770e0ed8f53b041de600db83307f1484241071fae1f14ac1101e018be 0x10bc01ef57941984fa5f6e9281136ca4f53b0403290d41072a024a417d0e3074bc39400ae16d0b3074900076a41d690074312041ca9065d41fc1bf372d001da10dca838041ca5072a41caf5bd781bb31f7139081d660a9078079001e30073ad6f0ebcfe91e41caa072a01cae06ec9085fc01d7d3e80748cccb21fd4ec132e074a0fb003b6e1415b6175edbfc8b0419b706a07f06b001a2006eb01bae07dc81b3c094d81f3f062b01ab806299ef06cccd4ed01b7c06ea81ba8062a99998b9f80fd84d04d42f8006fbc1ca9065b5eb41d600019fe0dba848046e803f6e941067c9ae81ee5075ec8f01b3223e077ec19f843a067881af2064881baa07db0be04c55f81cf300db964065ee94e810db64280592e94e81086a44bc1c2e6306260cd941d6316c135001aed4762fb06bcc1d3853012e070b58bd89767aa1281439851a041d60001e20072ef2e10864107d8cc8802a108c12e2da8421907ea108641081c7c06ab96a1194490bac4941aaa5a0001dfb072d81cb006df41f3f52d072f8c1a01c1e64079881aad06aaf72908641feda519041b77072b15ecabc1ce21643a07b906ccee5f292c12ef1620768c1d612f07b44a5081d2d52506af01aba073bc5dc0dc8731904be05d41ced006077d41cb00edca8804f95680191ed0ef81aa2075fd19c4ec1ced97db84a041ab7074f148001d0c4c1))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x152f7f537c73f060e55c9c941dfe077813e4243d1ad06a17c063f55cc1969186ec1db21c0076941e652ab2ef001a6522206cec1e6407ed49077981da6060dc1fb307e881dfc076f81b7b0639c021d094157d07cc41db514de55bc1a01a41a3a7224f608aa4bb40079881a3f2204a1068a41d244391214b517817a063e55bc1965d9ec84a046d81dadb94c53b040073e41a60101de107eb81b76076841f7d063881f2d076c41b36060c81df7579071d01e3d06f809dc1bbe07bb87f41fb006fa81be62e42b6dff16c14350630dba73804584cb93d18c07dd2f56f05c40076e01a3d07ae01ee3079a47e81be912e06fac1fad06ce5fac1be306f976e7f16c11b6e3f16c143116f7c1d606710feb868045d17c01d2916f1a146f97db53a041dae33d060845f80068e01be607ea8306dd1a655b9c73c07ddc18be060a81f387e606ed01be206ef818e267e7f84addbafc5b040076c41fac06f908a01fa643306f3fa5ee060881d3507dd52d55b001908481072fc1cb9072ec1dba062cdf943a90763381f377e173b0ec19ff4021d0c4173e362081db70ec06fc83817812b85a439c0076b81cbd07cd5efdce53edcb41be1225761072e41cb707e8c308399bd52b42f42e00142cc013b0bf6e7100076ac1fa6253e1ca90b41db5062b8fd01d2f07da41da50074212041db20c1e3f073f8365886015be 0x41866077cc19ce636075d51ec186a5a3070a85bc1c30441fe107fb81d3f4f347457137b36962e1e5075b52cc0070ac198d47a061a58d5184f841fed07db01dee101ea90aa4731bc07590ea53f32e10c641fc8431904f801ec0077d41f69077ac1df9063295fc03fb71c10709d1d81865078c01fba0b23bd26b07fa5e9de8c5c93e14bd0ec1fe107efc1cad06ce4be0756173f0d96328042075cc5e01b680b45b1076e40124076e16c01b61064a65ae9ce81265732a10b04032840c1001c21703470060fc1e2a0ac06fe49841ebe2621b7075b81925873dc1b056ac1db3001dec069c41bfd16206ffc98c1fe122e29dd4182d77f081bf70d995b5af16c075806e1299cec1de60778818394bc1b64f0001deb5383a5768077841f3f001dea069bc1aff22c201a75079805941bfd26177d0708402150d417a07a2070079ac1bfa13f06fd01bf600c53230573d3421075c9da5a8c507ea81dac076b8183506da41de25380c1d3c1a20624a206eb52801bbb0818eb077f81df2067b4197d072d4006dd84e8197c1634680188765fb16c11a4074dd6d8007488a8058d4ddca5dbc5f99ed7fc00778c1b3e065b88941a6206fd88e81fb8106a9dd01db908ae81bee07b996901b90f81c06b81c41acce12cc5ed39c0077881a67079981a6322406fd431a94a5068b41b01a3d239773076e01d28069841fb7) (cond (Nat.blt j 26) 0x7fae94641001abc07fdc1dfd078c41e3300a74320419eb06f946b434e34f47730b00778019ab078b01daa00b8745041b7c6667c0185e019a5450c6942c1079a41a38001e320a006766f1d4c41eae4600b34b407194aa41c6906a00a8431041dff064d81934064c81e2700ba544041e66078e91801fa407e801bf9061f41ff2067941df607edc47ab4eeedba519076eb952c1065fc1cf9068cc02ed073e94901a324eb06ea80078b01c3f07a0614ae061f41e68669076a03a81c3d1a22a30718c1901ff4541bf5061e41fee078981df21ea494381d67183b6d5201271075fc036e14410cd57737a3a327d07be8df0ab49f98ac1daa0658c1d7a789e49e02064b41e60078d01a2f066fc1cf7005bc9ec9d819be4aa001c3b441875078881d9d6652803b6e501075ec6f4f06fc01fe9077b51c01dab0e54a9070d8cac993b73f96c107fcc5d61cf146c1070b04064a218a946c1060e690f142c12704a4074b12a01f01e2b001e38078b01a27066dc1ceb431c50b07b73d52c1077a80077fc1b545a9301c3227663c075ec8061b01df91bd068a81c365c507dbc5886076a4347977a6304bd075cc192497dc54a041e01c2d060cc006cc81dfd00fedb5041a91639075e01c33501c2f141869077da5ee15281fedb859041da4069ac22711b856a070ac5c01fe22ba36a547981d6e4b4001df9070b02 (cond (Nat.blt j 27) 0x4283b0a1a0aa435290818261f17f2074b13ed7e01aba7fe0038029dabc19d5c50ec286712422a01ab95c01f63db6ec5b05a954d48a87b8036e5801001af3072848062ec1e32742f028daac18d5b53c018bf0dca828050d81ca60a18818a2061e292dd4e81241c3106fec1c77071e42946f802a1084100a7421055b82c4031cc9c122100ca722042940582d41f1a99c1e2071e93a418b80a0f0856b08187c070b0ac81c74075d81f3967c52c2213e40a1001e6606bac21b80b40a0ec1eda8db56542f071e53a018b71d5a8af41de2079808909f01cff3fa1fe0a0981e2c079895452bc1dea5f0071f41f86f5e8c3814901e3c076e81db867b07ce0fa04b87d98bc7ccfd81c6d001e650b30a0e81e9a89a56442e071e139c18b6195a4af01de1078fc88c9ec1cfe3f91fd50f0a0941e2b0798504ae077a57bc48c1c760a0b7b6e90e4153b071c53e96f0217c1f41fe0bc1f12ab071ad0bcfd07b99d41a6f001e6d078e41e3777c7ac6201b22b086ba42a0538c1dae1f54bcdb8e54b041deb001e600ae0754e267d554fcf071ccadc1dbc078e87f8a0a0801e26078f018b1079f03f90a41c770a0a0283500a4313041bee1911a3536edba31904fc819af579301c6b4f4078d000c840411247767a64bea43c51b057e45c4ca944281001abf4e77770b4077901e30076b81dac195d7ae10c64167462a 0x4197100cb865072d394ec107c91f841e30077f90f19d4007aad55726ee072c96d81fa32c1cb4301dbc06fb81cba5f8072f81df1060901ea110a47a079bc1ff9063e1ea90fd7981ea56b406980fa41e21441e23c97e54b059d51ed0e65b210a81001ea807f91206fad7b01ae70739c1fa0072dd7d41cbb078918810c01ea2063d41eac079b0db58b419fb47836f2a1068bd0a5cc681069c019f8079b59941a20664b9ca73a06e5f146c10db932804ca5c4281001de007a881e3e076ccc2a22a306bedaac1f7a072c57bc1de87fb079e018b15696e5072a56b773fb5681072a803550d4106afc032e9cc107bb773fb6a8100edba1041cbc06f801cb0072d028726a857b07ca060a0fc1e610798c1feb063a819ee4315b85fb4a3079dc261082015a0068c41e7a3ba0b96218041df366227fd87e54b044f53fc5a42e9c8601001fb45bc0688c9e97f51d57edff41e7647247327b063bd6e01ffd067a51dd1d91d00079dc1caa2ee0a1b03942b11813e5ad018e806c5764418e2063901fe9078ec1e6d0d5ed6c82060a88e04a4fed1841bb626f001afb072a50063841fe8079b03902ad0fd3e018e7095e96c44d896b306b57507ac92fc1dfa074bc1bbd0681e87b52306ab6a707da01bb50a04200728c0079d41ca83c18e007f9c1e6b063881e3906a072a802550d410e20a96b10db9548041fb32ea))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x5ad81e670749879e5b28ca812280eb9218043b725a0162e723064f7b6bd4ec107ba65f68ca81c97d54b04325c820100282707bac1fb207507f8c1cfa6380a3881caa073f81dfc5b206b070b81d2a45cb81cf42ed073c81b17d998133c1e310619018fa22400864270481da953ac3190860106ad01abcdc6e54b061b28ca8107ab403721801062cc3fb61a016ee6f01b3078ed78c6d86ec1932066a81ebf13c4231b70028a8067cc193b068ec2869001e3f46bb97c52b04367d09721080419ea068d0007ff0b881aab06acc6d01ea60db9218041aa2219730a040077e81dfb07af41dee0675a4720073917a0614329086010a2dd8c46b01fb4701ce57428b3edc521904032d48c106be5c073e41ceb0a2bc18fb065bc18657ed5be67512b1f65b906a947dc7bc1ee21321fa1f2079901eae07a001ff5077dc1eb9077a818d681bf01ce05e4dcae54b041ea400cba43058b069c1bfa5fb069901faf5c1ce0601af6641cf6073998901cea32e073a028ac34282d0618018f8061a8183606189fa91ac1ef363c5b60a1e41e7bdb6e54b041e7c0648c36d8ca0107abc1ead1fe0db732804506afc3b87ca4b041e3d07307a9cbe97b96dc1a681eb12b001b3707ab01de3077f9b8c02ea1881078949ac1edf981ebb065c81c168c8847e01dd4c99b87fc7f80538cb6e53b072df94ec1077f01f73 (cond (Nat.blt j 30) 0x1066bc1efa3fb6f2001ffa66d070b36a10c641636001f31142ec19c1b3a079c42829075819f81e66062a81f274fc062c01e75075911e0cbdd9019a21e332d5696353370eb620804d819cb7210c641002867082e01901b370798c2925073b58f41ab7068e41c77002dc2825074f018c1b3607988193c07b942924073b01bb00a09c46e80b421080419f5068ec1a428e61e5b4ca83a051c81d2a001baf07ca82d02822074e59dc1801b33078fc18a3263079a81f204f52c9901939079b81bad07e981b310778419d4ac5eedb2a528100a942704307bb8021d0c01078b81afa224075d9aa8007c981bab0b006cb41dbd701b2f079981ffe074d59cc1e3b061fc1efc4f11c1ef406ea41e6a621201a7d078ccccc18a507dc028204b907ab860789c1e2506bc403690d4107588cbdce2dbb6928153c256cccd2db20ca81ec8fa3b04e07a90007fa01f2106e981e2e078a82ad706ca81e6107fe41d3066e078d8187a07bdd3b002ea118107bb81ba3079917ec02a10dc132c1c187e0a50a0581ff966db28ca810edc868043ad8860120be18e9cbc021d09c132506b82486942c11c007be428cf06c881e3907fc41d284ac07a859981e2e061e01f635b6dcaf53b0403728cc125ca94bd698c9fb23d4ec1c87d53b041e77001ef4281f81fec0748d9841afd078a4186d07ba81b77078e17bea13d4ec1 0x41e780638818bc065c96f81f395c20a5a01e70079b0cf4c9cdc01c419b072607cf41eb76bb07af5dd8db41d41b2e6e10765e8235001f6206f9d60ec07806dac1ea20a0e81d716af079dc18bb07ce14b418c1f30063841ea607eb01be50a0f01d792019bb07d818f45477290c64167cfa84319047e47dddcc3b290a01577071f97b8007cf83a02836075b5aac1d01b67079cc18bd481be107a881d751019b707cf18e47c018b707cd01d710a4cd988cb419ab07ce01af36b667e07ae01eb66a077576d37237000d531305ea129dca3213b4ec1001f3b3c3942833075a9aa01c41b64079c018b407cc41e7f06ef81d6e1857e407590476e76a36f06dd0d9c26366be4ef6766e067d07bfd9ec19a806bc000a090390283407011f8c1d630ddb4d905342832075a41b63079bc1969075b402dd904107cdd4cd4d01f31066c019a86790669828be06aa81ef753807bf54dd4d4007ce038828300759da941b81b61079b418b107cb81e7c06eec1939365066bd8cc1f36001f3708a2c384282f07599a901b41b60079b018b007cb41f7f062d96c81e7b06ee81d6a0a4b01eb13336af33207cc58c94c019a467232b63b001f360e006c06cfc1e6b071fc29250a0b81d656a3062bc1f2c062d41fa006ee42830075a4292b0a4b47e01c771ef36c06cdc6103b2a1a01071d17915b5ef81d3efed5219041935)) (cond (Nat.blt j 32) 0x1ba4ec3b04bac196506bf402950541a54dc2b04029505c10feb7680401d5040109854180436150601061cadd7b0ec107eb81ba3069e41fea0b74218061ae906811f4b87ec3b041f3137f6a642aedafc3b06dfb6128184da32a04007ae8293107ebc1a36064d98d17fc1a2a636fedc5390469fb7fae681064c01ebc07bd41a664380974218050e868d6e950b0c2c1521c30b041b7d86a521a041fbd01a07ea1007fe01fe607af01eb107ab48e81c6b0a1d01ca92b52b7230077dc1c2d065b41e7738db03b2a5a0107bf49101e6e064e0307ac96cee97b4ec1064b4018da9ccc1f2107e858b400a1c019f72018ef5b00eb9618065a948681dc5210904272f07df462a33a507bf40070ec1c3907bf0e90007a901ea807acc03b70d810758d8972934cac107be418e85a93a1070db21f4cac172a07de0006ff819305fe0758169f1534cac1063b402de901c3a0ca98aa01bfc064b89909b81d3e060baa134cac10a1a1dfc70028a425e882079f09899f01a6667f07dcc1db00a5ac1b3c56807dd41f2f6aa066e17b57c01daa6e90028a37a1071d57e0e84422826bfeca439041da40dca42804abc014286106dc01e7c7760c1db07f00a59c1c6456407cac187877a371feda53905b901a61066cd7ac1f6e003632679421530b041de3001f630a4e01d760ed0a0f4283b06f981d726b007906db01fab (cond (Nat.blt j 33) 0x41d2a0fc06bf018a607da838490f427a3fa52f07ec01ff500ca303052e8196112f067fe1ae9ca81721a30b04287a87dc52a043d03d41bf40a2c43b6186010eda7680419bca74d32b043c01c6d01db109dcf819ac06be01bf286a421a05ca828ac074b41c65004a6e714ca810049edb14ca8100494fac012475b532a04012206cf4012106cf801207e1003fde8000fe06cf400fd06cf800fc379003ed78c00fa06dbc00f906dc00072fceb00072f8ee40072f54c80072f19c00072edf980075a99840072e4be000f10dc53280400ef0da53280400ed0ba53280400eb761003a82dd4ca01003a1dec00e70b6532804007d958f80072ac03aea101001ca96b1001f614bf001f601a4001ca6171001fb200d98530400a395ce000a4d9aac007ce4032d4dc1001f3700cb5330400a4c5ca400a498031d4cc10029316390029305f7001faf5fc001ff273f001ff100c543104007fbd1b8007fb802950c41001fec00854310400a2c9d980073f801d50981001cfc667002900214c8810028801d4c8810028001d4c8010028ef00c7517040073cc01d504810028f500a85030400a3a4031d40c10028f43ba001fb70054303040070e819ac46c2ee3352691ba06980dbc18f40028f007bac196d07f80296007adc1aa75f806cb41f7a0719dfc429626f80a6941eaf07aac1eadedc21090419aa4345e2664 0x106ea070a5b1cd91d1bcf2fae5a810a099da41d69063bd2c91d0286407684507ec5db828e2007521204187300a5215041f3507cbc36e94a014a2002a640bb07ecc2a62152847781f33002a630ba07ec8293113a075a1b8c18f200dca8205cd82a6007edda5530778ffae94e41063b8c3ec3671c1fae07ea81fac56a00fca35041e83060ed1b3697b0ec1068900479edbfc3b04282f06aba1f6cca81061a028b6002a02835063a01d620a8ec1b3406106ce04b019b60c20a0b50c9d841d740a2d41867001aa13bc0619828b40003b70cc156473d071942864061fd0bcf0a0a84d44b5a0a2c818643e7075ae12e9ca810018e300ba533042a350b70a2cc29fb069f819ae0a7dc1e7e06cc81b386c1c2c067dbfb710e41fedb539043ae9da0107efee9f712c10028ae068d44141dab06cd418a347307df41f791c19ad069e7aebf0ec13e03ba001efd1c1ef70eba518065ae94681feba30904187e46e0fe9618041ab70669ced4eec00a29c2a2707df81b6e0a706fd02861120074b818b84b2181ef407be00294c0c107bc41a2d0dba518041b2c07ca03a43ac1f7407dc82f03b81a70069d1394287d3b2065801b6817f071e028b90f22e50f30a08d1c5de3fb68c24146187da32a041ff7001fad0fb074a5be01be5006421004287f062c82a210a88c28a11294ac0e206ca03cc1a2807f841d2c)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x4292b00dca90041c270e047b0a9c9e881d7d4390a7e01f3d0e3062dc1ce306aa418370a199ff82d81d332620a1f098daa000a0c033f6076c87ac193406c064f12e418a84b8069c81bc1ab2eda5309041ff70b2002a7b12f078b01e2a078a01b24064e819320a08090a49427fc4b74f5067e028a7510f55f5fc0292907fd81bb00080a4901b2307ffc1be90789418fd0a1b01e293ba0a9e9394287c0a60d5f0d0a4a01feb06ebc25d4860107fd81ff206bd85d86001b3107587dc42a044ac029508c157c0a4903915e90870c2c197eda5a056c01af1001afc07fe01be20788819323b3077f81e20078901fa2073a9d217520a05de402950141072c01fe200a5201040295094100a5427040290808112900421010428b207eb41c7d0a3e21ae94a810a0e72e1d0e410a1d9391fad2d5698286c874dc3b0402a74e24320a1d00077e01f6676c1a601da87075e41ffb00c17b0abb11e13f829630a80a50b70b90a3bc811e941a72061b028ab06cd01c7c76c0a3c76a10c241061902998b50aae76a1a814ef7e40040f11210a2a82a6b0a20a3b0187e07cd41d2b06bd4197b072d7fb14c2410a3b5dac28ee72a1a81002882a9e0a107cc828eb072c800ed0b70a0e828264bc6f80eb9628046cb97509041f5db41caf16417607be478edb290a8142400207f06c94fd4016016f0a99c1d6e07ef818f8 (cond (Nat.blt j 36) 0x10a09c000421030531cfd90e5ee9c0ab981de71b7065b428ac14287e06bac1fb50701f50a5b829621240dc5428041d2e0739a5d770ec1541c30b057bc00c19713d809ab47c41ab307ec41fab7af7794ff002065c028af7b55c3fded81d8293d074900356136074ec28671c1fad087bc1c277ff0a4e81def063b02ae200606c88282c302a2b1ec074e828660a1c428750a8a550a4f430a4e5f9428b912c0829271b6060b14bdcc81dfa0f7001ae106aa46dc78c2825002b34102abbdca3109041ca913a0a0d428f407ea45e090a8a07a41d370a1c818e87b3217510a041df637f07f914ac1c801c1d350a1c04e43a85a43c829340a3c840ac9dcb401d084010609801d0c5011af37c003ec3ac39c293d0075202040148404107f802074c0283c1300fb07dc02b270a4bc286b0a7fd491c903c828eb06106dd028fd7ac06a801fb20028377ed1820a7f81db90758c1f63066b41969078a43904945bc5ac292e073ddc8d48d18c29300a3a83c42d01b730a1c9eade8018a407eac1fa90a2c028fc0a3e81a352e60609401497a70720658818ae0609023fc064e92fd2f81a7806ae0875fd8788293b06ff01cfc7e30779800a681cc819617a60e50e20f60e40e30dca76804292b0a4b5ccf29c84241073cdf3fd16b46601fa028320a5f4312e12a0bf13e0e70f50a4a428e7722372074c0de018bb 0x41abd0a08dfe803c29f977a07780197c0a7ad3c028f130807fa81d680a4ec1b7a0a1e01ba80798068c5b41d660a5fc1ea80a1b0286eec5fc3b0418670e43250619a5ee8ca8100db86004ab81a2b0d4b14ac1ae506ae41b2907ffc1e67db8ec5b05fd828fb0a5e52c40281e3b1670688ceb0590365c860107fc0192900807f8c1d610a4d01b730a1c41d3f0a5e01e3916507a845ac4e0182e0699c36e8ca010db854805eb028e00a2f858028630a19419a7b85ec3b043ac193c00407efc1d3d0a4c01b6d0a19c1e35079e41fe706490297206fac28650a184286306ce5886e97f0ec17fa131066902063c948c2e41abc00196b0ba0a3a02ec006b06259cc1094c0abd4f1e60a5cc406be860dc521805e80014840c106ab81ffe0a4ec2c4025306685f0687bf081fe107eedea54bc00a7d028af792421464201df206681ef94ec28ed078a85063f4283a0a5adfdc01ca0a5b9d4508118c1df1065dc29be770065fdf901981af507efc2f055f912a3670be0b010283906fcc1ab306ac43b65860147a96a421a042d00102aed1640a0f02aeb682b82c000c1881af107eec6a0664d43a0a490ff1f81c9c2b6307cd7b70c42415f706f901c7e1e00a91e13af0a5f41d3a0029b82dda819793fa7be5c2b610fd643f01bad0fb69edccd829664be079074b48590c28106b9868b29d0c241577073bc1aa5)) (cond (Nat.blt j 38) 0x41d7d0a6d85b06b06d46803b01d7f0a5c81bbf078bc19637b00a2f429f06f8157b8fe01a35423068edf901ee706cec00650a0801d7e0a5c41bbe078b81e7607b902a2d0620aaf0f203cc19650aa0a1e8282c075a83ae9ca0117e1199003714c41069b3fb54c2417ac068c429ec6f45ea7e00a6d01b3b0b8001841e262de695c81ffc075e029b10aae02a29102984d43b6e1a01079c419600a09c5e81d790a5b01bb932e1f70ec1069c0182006ce01b340a0c81e7a060a80781e2321b5d5bc1ff9075dc296a06ea428a706eb41bb7079bc5ec1eb70a6b01c250a1fc287b281b736251019630a3e07063c9ffc1b3706cec1b7f0c3a5c86016380ae37a1fe62612d0a48c07029aa0708c287d641e2119556d079b45e41ff7075d4296806ed4806e9c28a50a1e41b7106eac03f20d410658028f51018ef7fc06cd01b7c07ad01b382b43c7f36ebf0ec10ab0699c28f0174065cee1770ec10028f8470066c4ac47e405c1ff2075c0296306ec01e6816317407ac028ae18187c6fe061ed6fddfadb6152811019360a6901bfd0a1dc287500dc535041a66063a45bc28f3d85ec3b04196101307fb81d6c0a4fc1bac07fe8193016d0699004829fc77d0778c1fed075ac293e06eac1d690a6881e63065fc29ee4f3077d4406fe5ee02b2a0a68018e100da862041931fda530904ac82d01a2f1d4c01ae9 (cond (Nat.blt j 39) 0x41b71060fc29a22c1c7506cec1eb31a6a82c31b05cb41873061c829b773a069e19f0fe018770a4c402c1ea71a2065dd7f850c1fab086c01f67065d429a006ce41eb172c0a6d82abf57a065f4293800a07a986841976081faa078f17f440c187e078e86a41aa60a4dc18365745795a60a6d55d41eb0069b8297f241974009078ec1ea51a0065d57f0308187d078e41eed0629c2901aa507ae41835573069b56955d00201ea417f065d01eec7fe06ac81fa80629801c2a6907a8c5f819735fa1af07b9c40a8b029221a01b51a27e80a58836e18a010db8618041b37060e5bf85d5c98186c07e8c1f3f130069c59d0196f061acfc5ccc297a0a4a99d41eab061c029b000407a805ec19705f7078d868ff6e94e41061dc6f46a01a7f060bc18abfec5319041eb2065b01b300a5dc006c0a09c1e7d078cc1da30769429bc0a5e01be5206ec5c06905c869829ba17c065b04601a7d08182d062b018a9061d43c0006b0a0981da20a6ec717117b0769029770ace03ba7dc3b041be3582a3216e0a6e02bc6881b3b4aa1744280a5d109c1afb07a957c818353ff0a0dc00690a0901da20a5d41be2079e8516d0a6dc196900c5303041ee70f6075fc29b816e1781b71a20ee1a0078bc6a060eebb71681069e199c18ac062903adfbc1870060d57bc18a70a6e41b2c7e7001981e77085a829b4065982821 0x41da60e3001942b340abb8f068cc2972066802afd0a5e87a01ba906bbc8a41f21068ac18bb0a5a89343865d6e8ec107fa81c7e67b09a801d3e074e19f01da4061d800abb0d065f81fe90729c2a2c07bfc1fad068c52c81876005310204010c40810a8d01d3567a063c57a8ebced41d6d42a310a061a8c4281077c436e182010a894eb8006e841fa706b9c7802ae61c1a2b4ac1bc63900a53130428b2063c41c2a3b000dba330418ebfeda319059cc1ab206f980641b7d1b0066941fb91af0652108041ef206b89a9c1d7a061a99c01874074c99d1d981be206ab96d01a645a306ec030171b607c841eb3079a41e6766e1ae0668d8a8d1c3401b7b062ac2b6863d07edc1ee76a6075e41a7b061a59bc1873074c41eed76506ab56cc1a635a206ebe5b550a81015141eb11ac066841b6f73b0a9d58a01eff2250a6b01f671bb0a9a079030ace829aa36b065fd595f881f6f62e1a542d068dc1b2b0fd96280404c30a9cc1eaf1aa065fd8981efd2230a6a81f6506d841eb90a6f8207db468c1865075e428b107ddc1de94330a7e86b86900481ef20a9c86a4197e1ba6a1075d018641a217d061b5007ec1cedccc18781ab760068d1a882935061f40441ef506de41ead1a8065f58901efb66807e8c6e46d818af0098524047a81f6c00b853307f6e14e4107eb81fac0982108059f01d6f065dc2968))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x419eb062a41ef306ef406c18ab0a6c56d8007f0aca01a419ba062c9fe5b07cfce1f6067ac8181fb9062941ee707b941de1067a428f10a8e818b10a7d210a8c6c1062c99d8306de81bae66e3715281062d829ae0a6e01ebd062a01a635b35e8001f07cc19e807fe81fb60679829f107b8869de9418e36b806b801aaa6e47aa1f51f422a6ec06b0a6dc1b7e87db54a042a261615e60a6b16c4007a0c91f1067989a029f10ac8c1902aa7060e4efc7e47a07a81b818ac82a531a059c81922069ec1aa706606dd428f7076fc1c7747c5a80072660a7bc2bb0502b210620aa9418370699939c18ab1f76e707ec87a87a01c781e9127064b42a3f078b81d7a07e9bf29cc641eca7319041bb2063941a28063b329d0c6413f8ba5dc1b043fa58a01072077fc192367806cc41de5001c8e07cc88902b610abedc06980297f4e1062942bb323007ec01ee43c1ebe07af01bf606eb82820073d019be2510dc51080498c36aa064856f018f306d8418e007f9c1cf9077bd094c4281002af8642a7c060b818a21ee0aea8031cc44100ca313041e2396a310a042a330fd960804187f06d9ddd0006a0abcd4061f41ff8073b019b607ca81a3806695a9828bc061c829bf0818fa5b5063b01b66062e5dcc1cf2002b210a5fa1d30c6c10abc524b7061effb614e416b20a5e21f71528176f061e82a2d0a8841dfa (cond (Nat.blt j 42) 0x41dad42b0659d8c5bc110719400b6608ec9c02b3f0a0067c418e90a4b964828320aff81fc718192c141f7607dc02836064d02076c01dac6ee077d818e8002d41fc1a670a6d88c81bbb0abec2b3e067c1bc5f8c1c631310aea0f077dc2b2562f0639c3fb5da0107f00ed755041c2b008dc9b099c1bf6064c06f428307bb06ed1bb9f81be9c88297e002c42b3a07b0aaf81870069fc2b3407db41ef1061b400ace41e818e3488d42928382bb1276060a97c82abd061bc80a4884962a31b041dbf077d57884fbb29d0e41069d000ad3c8c899c500ba531042b35076062fc292420a3019e70a99c18be081f6c06380282a7b57ad063cdba02b2d0acbdbd01a722255f71b96264829bd002ac2b34075062f8d2300a48c70a09c2bf30740c28fd076f419e606fbdb8c1f6707d94282b076941a71064a5b9d7d81c396250ed85280400a90acc81cc18bc2c8b829211c50a08c9c898c1a770a6d93e018af06fb41f6507d8c2829069bc1a3b2260649c29ae5f40a6a81981c79623077ae5f6e168197ed85a05af4036e15c10029419f10742108042bf90c1c720028c29f806f8c2071b47e819ed067bc00a20a0c028f40749019ee067b018aa07bd01bbe0028432260a3e48ec2b2a06b062d1fec2bb206df41bb106f9418a707ba41ee70a0bc28f3062e81d2307b8419ed0699c45b45ec6791429bc0829f6 0x1061d9a901878003a029ae2a806fc82a6f0a6f48c419b92a62b60a8fc1cac53706fe0a889b41fe20b1a09f02b2c073a88e48e02a770aabc6ec1e70079e81b2206aa03c829303a5066d019b7078b81ce60062a52b50a8f82bff23907a841ea52f76b577c1760a7f01cab072a51d018fa06ad48e018f34770708e9d314ec1002102ba90aaf87c96e4bd47c08c48dcad419340a8f01ca70aff400c2b620020adc000e20adac2b02aef06ac018a1182b24063b98b018a30a6fc8c8506aa19ac29e762d0a7f41f3a239068b84068b02a371a80a9b4207e887b418fd1ef0a180192d0038450ac8c29be0ab0ada81aaf063b4466a0a7f01f39238068b43068ac2a3626962b06a9d8b029e6064ca1ee9528163c07de800c2b210a6f02a42b6806ab418eb099a029fa07cdc99d8a41aa562a0a7902aec061f818a022f07fe41ff3064c18ec00ad9c2a02aeb061f41aac08187f22e52d07bf95995c000ad9829d4b018f07c9889dc808306a8c1efd56556f002f02c68068a01971074f81caa0a1a800a7806749809d42b640a506aa54a81835109c01bff0708c19397e207fd41f2106c72a07a3f1060814801dad0a0c436f41370ee0718425d442010a7d429eb07f817c00065a5890193b06ea400da0ad842881aa65270a3d8282207de01f720a0e0010c4001065b01a69234064d42aaa0729429b8064a01de5)) (cond (Nat.blt j 44) 0x5bcc1f6056f37d6a107ef8283807d8819340a8cd9bc1a6a060882aab0a9d4192bdc87439042a386e001c7422a10b0f4cb829e40a7bc2af936a07de8856d27b07ef01f60361071899fc18e70a8c4cf006c3f5c0aee480b0f0da4192332d0a2ac29ee0a78c1d7b0c2c3e07ddc1f751c1ae10a8d89e81dbbfeb8539041a6806395ff81c2c019683ec60b0e8cac29e10a7b029f05c29e70f90a0d4d9c9c9da81e3d0699c2ab6067b01a656ee2c2a700c2afe73b06afcccc287d7f6074a6a0b4c6c10ee01807ee427fb064b49cc78c7e018e2001923070a02a3106384a907dc007dc4192f06aec2a2201548ad100a7ac29bc2020e2070981f7e0c283e078e019ab6f0003d540cf0a7a8acc9b01a612af27a0abc8192107addba02b22081e3777906cbc18be1e8064d49943d0cb02b780130f400dc5330498439c9882aae06790992db21ca81b6ca82a04536e0790add1dd43c01b2f0fec8680400ef34aa49d0b2429b507fa42c6f0a790ab4af42a660aeacabc1cb3238236072bc1bff06fe54f819e00edb928042a7507ac0700ca86204e8820afb01ceb0a9e01e33067d8db419b90a7e01ab1537003b0aa81e2e263068e0ae82a630a9842065e019bb26067c539422061e4024a94adc9a4aa4ae42a622702620a9e99dc1876073ad9e109d4c281427510a042a3806c8c3cc2931061e41c7b077ac1aad (cond (Nat.blt j 45) 0x1078f41e7596dba2a0419760020b1ec0082ab90023310020a2d000c4fc4a000c4f81aaa0020b294007a581df62b32ab07ee01fb600da5350578c1a750a394ee01dbd0020a994013908ac0306a94048bd81fb45e006c800076404dd138c942aae28bc4a94af04ac906bfc03b729c107d9070aaac2c35074d02ae10c1a7f0be079e019680689c1d7eb6da82a042a2c067901a3e07be42a62004d0c0aafcadcbb8bb040a98c2a2b00ecb9206e5f952c127d0a0a81964078d01e780a6b8287407ba01b260abe419652a300824b284c42abc070ec1a3a0aae02a3e67906bfc19e00a0942b6d067f49e81e7706888006f24a2ea2b507bc0a88bf82aa70b1a0a941a7a069e41cf2071b01c6e0a89c18650a8b41cf00a3f0282007bf01874078c86fd1a82a6b0adb019bf07bd1ae02a3d43b061a40181b882fd0aa981cf3070f41a780aa901a7900806d1c50b1b56d81a7706bd81a78070f02aa30040b0f80141ac03b714c100306907ef800c19a10020a7a800650661272caa860b198dcccdc306bac1fa107ccc9f95881a736fa57606bbc1fe50a0fc1c79063cddd81a71060882a7c542d31b041be8004948089f01a710018c82a70b18ccd029ea081c34071a01fb607f882af9068fdbdc006106218aac2a2e1ca982c623330a7d02afe00dba5204db803b6e941064b418ea1f4fdb97590419602e8 0x400830aabc00cd8800cd06f063d000cd0646143c1b94b400c2ae90030aca800c7453f400840a44a50022028ec0020a106df400627c18195862419bb2372f9ca7e54b042b6e0a88c1f3d0020acac00c8481a7100307d0e306bb400cf07ba4009d07b9000c68419b30037c1ea20035cbbc00d31d48400c2bbd003076068b000c2a720020adec00c1c01801aa20033c19e70030ac880101b41ca2004341d730030b1cc0082c740020ab9c008931406200810194a0af06906a38714fb43b2a0a0106cd419e57200eca76804afc3d9ae5ab41b3c0aca41ab76b8067f81d30072a819bd0a907ad13a428b00abb53c800c5b4584010bbc00cae4008af000a80cc1018c188181d1690b2a17c41fad1a006ac41ab23e606cbc1b3707bc5ee01eab06acdad019f90acc06f8197b86a742a05ac81c74072b019ea066dc507ba01e6000229900290294180969f1663243210a2901fe207f801fb8317b81faa17d06a801b2c06cd1ac419f66b0072a82b819e80a2f019b507b901dee07b983dc6efb68c4241))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem erdos107CaseTwoProof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v858 : CC8.value h 858 = h 3 5 10 := CC8.value_turn h 3 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1452 : CC8.value h 1452 = h 5 10 12 := CC8.value_turn h 5 10 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129, v858]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1452]
      cases h 5 10 12 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.main erdos107CaseOneProof erdos107CaseTwoProof
