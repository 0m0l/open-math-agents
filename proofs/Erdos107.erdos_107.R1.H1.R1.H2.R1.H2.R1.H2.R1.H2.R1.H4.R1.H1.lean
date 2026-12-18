import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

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
  h 1 2 3 = true ∧ h 11 12 13 = true →
  h 1 2 5 = true ∧ h 5 10 12 = true →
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
  h 1 2 3 = true ∧ h 11 12 13 = true →
  ¬ (h 1 2 5 = true ∧ h 5 10 12 = true) →
  h 1 2 5 = true →
  cupCap6 h

/-- Part 3 of the decision list. -/
def H3 : Prop :=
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
  h 1 2 3 = true ∧ h 11 12 13 = true →
  ¬ (h 1 2 5 = true ∧ h 5 10 12 = true) →
  ¬ (h 1 2 5 = true) →
  h 2 5 10 = true →
  cupCap6 h

/-- Part 4 of the decision list. -/
def H4 : Prop :=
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
  h 1 2 3 = true ∧ h 11 12 13 = true →
  ¬ (h 1 2 5 = true ∧ h 5 10 12 = true) →
  ¬ (h 1 2 5 = true) →
  ¬ (h 2 5 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 1 2 5 = true ∧ g 5 10 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 1 2 5 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 2 5 10 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1


namespace OMACombCase1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,true)],[(1452,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003ac03261c01003a402e61c010020690020740039438802a61c01002ec0372d881001fc032e98c101900c986004007b00ca7600405c0365d90101500c97640404c0325d80101100b97640400a600d87620400a400c87620400a200c87600400a000b876204007e00b876004007c00a876004007a0a700987640400780a5009876204006600eca5204006400cba5304006200ca9550406403ea154101700ea85504054036a154101368032a1541015600329d54101300a97570400a800c87550400a600c87530400a400c87510400a200b87550400a000b875304007e00b875104007c06200a87550400850023c00787802a1d4c100000033c100ca655040340321954100b00b86550402402e1944100800b765104018029d9441004009765104008500198000003c10087654040063008765104000000af040372d08100400a8745040000008f0402a1d0c100000007c1009874604058021d51c101900b65440405c02595101010008753704038021d4d4101100654360403c01950d0100d006543204018021d49c10040087525040000007f04021d48c10040065424040000005f040195048101600952120405001d485010120075212040400194848100e005421604030015084c100d00a32120402c014c850100900432120401c010c84010000002fc10052104040000009f0400c84081 0x10079837294601007e4372d0601007fc261d0601005dc26190601008dc25950601007e4261cc601005c42618c601008c41950c601007cc261c8601005ac261886010098836d486010071a900a8527040146ac029d49c10031a800a652704023a1aa0ca52180402380d852180402360b8521804023409852180402320d752180402300c7521804022e0b7521804022c097521804022a0c652180402280b6521804022609652180401ed06542180402250ba321804022309832180402210b732180401ff09732180401fd0b632180401fb09632180401f90b532180401f709532180401f508532180401f307532180401f106532180401ef0b432180401ed09432180401eb07432180401e9064321804016417109876080400e909864080400e709863080401a706543080401a5065420804016709871080400bf09861080401b609521080401b407521080401b206521080401b306321080401b105321080401af043210804012f00edcb404012d00edcb204012b00edcb004012900dcba604012700dcb9404012500dcb9204006500dca9004012100dcb860400ff00dcb840400fd00dcb820400ad00fca820400ab00eca840400a900dca840400a700cba830400f300dcb740400a500dca740400a300cba7304044036a5cc1003c003ea1d41003b803aa1d41003b003aa1cc1003b403661c01) (cond (Nat.blt j 3) 0x403f2e88424100ccea1c8424100cb03fb72e0100ca83f72e60100ca03b72e60100523200423700326c0022ab0143220dcba980403200fdcb880402fe0edcb880402fc0fdcb780402fa0edcb780402f80dcb8780402f60fdcb680402f40edcb680402f20dcb968040000006f043eea5a0100bb4372e1a0100bac372dda01009f43729da01009ac3fa5da01009a43f65da010099c3b65da01009943f25da010098c3b25da01009843725da01008fc3ee5da01008f43ae5da01008ec36e5da01008e432e5da0100ab83fa1da0100ab03b61da0100aa83b21da0100aa03721da0100a983ae1da0100a9036e1da0100a8832e1da0100a80ab43e61da01009f8aac3a61da01009f0aa43661da01009e8a9c3261da01009e0a942e61da01009983fb29601009903f729601009883b729601009d4372e5601009cc372e1601009c43b72d201009bc372e5201009b4372e1201009ac372d9201009909c4261d92010099c372d5201008c03729520100a9c36d9520100a943259520100a8c2e595201008f4372e0e01008ec372d8e01008d0984261d8e01008dc372d4e010088037294e01008ec261d0e01006cc26190e01009cc2d950e01009c425950e01008ac372d8a01008908c4261d8a010089c372d0a01008b4261d0a010099c31950a01009942d950a010098c25950a01007e0894261d8601 (cond (Nat.blt j 4) 0x528d1a7ea1d4e410128519faa1d4e41011fd1976a1d4e410118fea1d0e4101187aa1d0e41007cba9d90e41011dd0f6a1d50e41004d7fb2e8a41010e7faa1ca41009d3fb694a41006d36e614a4100fdbfa9d4a4100fd3f69d4a4100fcbb69d4a410119ffa1d4a4101197b61d4a410118fb21d4a4101187721d4a41010ff2e1d4a41010f508fea1d4a41010ed087aa1d4a41010e4fff6a1d4a41003dfb2e90a4100fefea1d0a4100fe7aa1d0a41006aba9d90a4100ed3ea150a4100ecbaa150a4100ec36a150a41010a4fbea1d50a410039ff2e8ca4100397b2e8ca41005a32e60ca4100f9fea1cca4100f97aa1cca4100f8f6a1cca4100693a9d8ca4100dfbea14ca4100df3aa14ca4100deb6a14ca4100fccee6a1d4ca41002c72e90ca4100ed6a1d0ca410059add90ca41005929d90ca4100dbaa150ca4100f9ceb6a1d4c64100eaea1d0c641004f29d90c64100287f2e88641001ffb2e88641001f7fb2e8241001efb2e9024100ee4dfea1d4c241001dff2e88241001d7b2e88241006dbfa948241006d3b694824100cd3ea14824100ccbaa14824100cc36a14824100ea4dbea1d482410019f2e90824100caaa15082410018f2e8c824100a9aa5cc824100d96a1cc824100c8aa14c824100decd86a1d4424100cfea1d04241003c29d90424100beaa150424100ce6a1cc424100bdaa14c4241 0x176b521a0405f173b521a0405b3579875a21b040577874a21b040328764a21b040532854a21b0404b0973a21b04056f873a21b040330763a21b04052a853a21b0405e256987a321a0405e086a321a0405be36476a321a0405bc52285a321a0405ba74a321a0405b854a321a0405b3639521a0405b1439521a0402ec643721b0402fa637541a0402e8647531a0405a92e6647521a0405a72f4637521a0405a5437521a0402f0637421a0405a42be647321a04057f436521a0403ba76ba20a0404e4852a40b04033c721a40b0404e0852a30b0405394ff875a20b0404fd874a20b0402ae764a20b040437954a20b0404b6854a20b0404f5873a20b0402b6763a20b0404b0853a20b0402ee761a20b0404ac851a20b04037e76a210a04027c643720b0402aa631720b0402a8637540a0402e2617430a0402e0617520a0402be617420a0402bc617320a04027e637410a04026c647310a04026a647210a04052b435210a040230fedc989040230fedb98904022afed985904022aedc985904022aecb98590404e3edc87590404e14a7fea87590404bf4a5fda8759040477edc865904017bfecba490401feedb98490404b747dfa875490404b547bea875490404b3479da875490401f4edc98390401f4db98539040436fea75390404abfe875390404a9ed875390404a7ec875390404a5dc87539040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1b98ca4b0406eb875ca4b040675b9ca54a040673b7ca54a04067197ca54a04066f87ca54a04066db6ca54a04066b96ca54a04066986ca54a04066743476ca54a0403fe985ba4b0406b7875ba4b04037296ba74a04037086ba74a04037096ba54a04036e86ba54a04036c42676ba54a0403f0b98ca3b0406a9875ca3b040662765ca3b0403fe764ca3b0405f6b6ca83a04062db9ca53a04062bb7ca53a04062997ca53a040627b6ca53a04062596ca53a04062342076ca53a040621b4ca53a0405ff94ca53a0405fd64ca53a04062a765ba3b0403e6764b53b04032a96ba53a04032886ba53a0403263f076ba53a04032494ba53a04032284ba53a04032064ba53a040625874a53b04063d623875a43b040624659873a040622649873a040637875ea2b0402f5cbae42b0405f9a87e42b040434da5e42b04062f875da2b0405f3a87d42b04036e985ca2b040629875ca2b04036a984ca2b0402e5ba3ca2b040366983ca2b040366985ba2b0405ff875ba2b0403a6763b42b0403b476ba42a0403b276b542a0405f75bd875a42b0405bb873a42b04037c763a42b040576853a42b0405ef5b5875a32b0405b3874a32b040570854a32b040362643752b040370637542a040621b6c521a0405ff93c521a040620b6c321a0403a476b541a0403a276ba21a0405f796b521a0405f586b521a0405f337c 0x122bedca329043f72160152c7741ef16f12dedc752907b7288241edca2190425d4c6010975438043f71da0117b13716d531a20b0550e886c10643108040530dc9fe8b04052ced9fa8b04052cdc9fa8b04052ceb9fa8b04052adb9fa8b040528b9fed8a040522d9fec8a040524b9fec8a040522b9fdc8a0404fae9fcb8a0404fad9fcb8a0404f8d9fea8a0404fab9fea8a040726edfca8a0404f4dc9ea8b0404f4db9ea8b0404f2cb9ea8b0404f0b9edc8a0404ead9ecb8a0404ecb9eda8a0406f8dbeca8a0406f64e4d9eca8a0406f44e6b9eca8a0407604e4b9dcb8a0406f04e2b9dca8a040722d9eca6a040735dbe876a040733cbe876a0406eab9ca76a04072fb9c876a0404b2d98fa5b0404ac98fea5a0404aed98ea5b0406f4da7ea5b040769d87ea5b040767c87ea5b04076587ecb5a0406efd8eca5a0406ed4a098eca5a0404a4b98da5b04073dc87da5b0406fc47c98dcb5a0406fa97dcb5a0406f896dcb5a0406f66f076dcb5a0406bfb8dca5a0406bd47298dca5a0406bbb7dca5a0406b997dca5a0406b772b87dca5a0406b596dca5a0406b346cb98ca5b0406b1b97ca5b0406af723b87ca5b0406adb96ca5b0406ab6b9b86ca5b0406a96b8b76ca5b0403bbcbafe4b0406bfa87ed4b04067ca85ea4b0406f5875ea4b0406f3875da4b0406b297dcb4a04043098dc54a040432) (cond (Nat.blt j 8) 0x5ab025d506015af2acc75ea2b05d9090a2701b0032e8cc170b98e495a130ecb64ca3b04f01291b94186d4203f60e657b6bd6bf72579d9dd95f7f100c975304032dd4c16a14803721d01009754204f2a4dcfea8a04372552015eb0793e400cb53504032e8c41297bc372592010fec96806596e8ec1c95ea3b054e8c342f9d383fb2da012b7b6c754a05925d46810b641080406b4060f0fbc02dd50815bf6712760c7541805ef9aa9bca5b1d52810675e50f00fecb98072d7a8ec100ea32507fa8c824145054c82812ab096410804ab992dd4681cbea76a056c405a25254ff4f11336626c1f4df4ddd27740e7069596f02a5c0d19fb71d4e416a7665749a818405234fd4ef131660641ed05029da0fdc93804288dd03916e4de9dc41995fda8ce061b9c753a04031d4c810fdc5380470b93108064f1d468126f27f7a59728ac16bbdc5ea2b07fa88424101394f07136b0bb4f94f312763618a07d40dc5da1d67a1584c84a55b032d316520a07b71c8241965c72b0404f54ef4e11236322c1b7b7214a41141e0b07436c76360d982d98d4afb71fa96c10b9631807fa94ca411ad00fa8e911e0ae99c50badb214e81b7c853a042d8c4201660317520a050897c404b75685260fb6303e523106f203f725a0114d88cf1ce42b0e0fb9638056808965ca3b065b1d4e8166a4290158d8ac893b7290a41 (cond (Nat.blt j 9) 0x15a10696e43711295d5eca31090619328ec100480484d99b842e48e1506882c1016c01b85f97a42c8aecb73290403b2e141061c402e1cd81674019ddac418a66ff5660054203052cc01d94c410096534042e594e0167f6b9062e57fc5e1eb41e98f42a87b11f818295e1ecb75290652dd4e8173b28019504410ac0965108040108400156b082b19b18f063450c4014f13e82590c601431520b04258c420163b751a04ce999c2cc5a8aa80061ddbc11cd9d040a6169ecb6419053d0cc0aa02d90c2010b03ef0002dd4c816666706f2062a99c98c802d9484164b753a041ff2d7a8ac1096430804c94fa42a805765fd07e4e4436765725062b518018581818a5061b9a958e5b9cba040bf7c8b88c09a17ac591a5ad066076c75ea3b05db75ca3b050a01dc29c1e0c881e4c981e81ed8ac02e54e176277e5ac5e82ab22b17b28c82413240760770124bf72006299d817e02d8a0ba00ca32505ded6a46a04d3b28842415e43210d96418050a0357e06e964ba3b052a405f100cb9850491a90fdb9680578f6ffb228101a9d5993892d9bdc187f00543130418e06e000a732104ca0af0ae0d8802e9d8016b457cecb7539041905fb2e594e410985418042e5906013291e3015810803c16952b9bbc187742a2c371d520100c97570418736e772d0667b17a95ff4930fec768043fb21a01ec975390523f5 0x41fc2c15fffb2882410ae17e22e1f65a66200ed941804250c820194d853a0406f56e578029d8d4136337506bfdca329045d8185cc6882c173473a874ca3b061f290e810974318041a006be5db88a8c5c45c9cc1c3b712a0018792601f277552401dc81f16eded82895e428406bb6217655018a30670ad7af12a28029509010ba543805af4ad0197116c16d637096421804029480c142a3b03b827852e7b90b9640804488183623d503f5ca002dd048127a725671cbea54a043ac4dcbc619294ec107a07807901b89ac960be28b78291e981b9a8048476001950c0157656e4e000543270419707e8060c025d086010a83a80fb0b60a923696b753a048b47fc3d4587b2d4ca412cba1bfd8ace3d9a500e40100b86037fe22b6680d96318053c0fa006aa776537060a8cfce0b6009764104029d9141503dc4ec4f0029080c14223a07af0974208042e58c2010d96308043c148c8ac7d59741a20b042dd506010e9ecb542905bccdabb21d0a415fe63ccb7ea5b042dbfa950a410090ec1c18836590e010096434047e9d9c4b84bccc0fd8df3f7290a4177e06186ca43a050c6882c101c84306976b00a5321059914cdeb81bcdbdba81c091f512601a9419d16630e4063ac18b46eb6bf6b14d2096531805cb15cc01d4c98138d2f24b807f2476e167700a53110420020bd36a06a7a942a52e062013)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x12f2309d89907fb72b90ac1065816dd9947b97ec187a060892947a8bb45c403726141649853a05bd018661578c1a7a950ca4132a32e0b97418046a105d4828100186c060902fbf908424100ca4240772bf92c1003b0b9c6bc19667207ee6f20db9638044f4036e59012e113d7f6097530805689be418affdc8529047bd2ad2e58e5d42811e00db6308040064fdbe48f018730b8531804212a060b07b57a4aec8c5ba8000feca5041b93f52948bdba0ae5fb8025d40811ea3ee0db9508057a7fb28ca410608ee5728ec100ae09902f50a8401ca85de52e14e81feca219050c4067467272d06384187166e6adfedca2904184192e6a357166b3e506a32b0ba0e2fec7529076fb1da810db6418044b1a9c03b2dd417fc00cb75704ee06e8284182f5a677b1370ae00cba430589419ac6fa2db9bb6e14a4100b985104607c170103a419992e14e810634a0775417530a0400e70aa0985438041851ddde04003ea5ae152817fc5bd47577a317540a04299dd5e0198de88029c80c14a277512b0648d593b6dd4a416761f92f3339864ba3b061ae90e810fed968046bc281dcc2f150e882c1b54ca3b065b6dd28196db54a06dd328ec1edb5329051f21ad4c6817fc03f72886410e7fca2109058989a8dd9a95ab47887c03fb6e60101bacda8e4418d7a818a10096412044d862692672657607266a2135 0x15dca9d9deb418ed222067a81979731066e5dcdea418611a51fa16f0629c5ac0214c841edb832904524486592e0ec15e10f625cc00190c4c12634b20a1302b418a909431080418767ac46d447f17cd7a5da879406f37a31650628419e4065cdcac2e94c6010750b75318058f3b214ca4112c066a88b5d98784077f347c058418e317b061f5c8019af7692ac06780196f727144123062c58a021700fc1c5a12b018b91a2007dd3957d459d7b65add52817630ed063e46f88ed7891f07d45bded4043d4371138c5b40771060bc3bc96fc7390639c18bf1f4066f0196b7236c1a6a6bc23d97b853a065ae14e817b7061ac37258e0165f00a5421058804a040d47fd0b7543804280489cf048c6dc06e50e7368165164017ad89c899fd80769062dc7b019a373d2a0066d019636fb060ac19ff4c1941a39104a523242785ea3f267862e062b418354b81763201a472f58aa0187b230681a355f807e3ccf82dd086015f1007432105ec58912e9fcc8d488c0060818ec18b406506d0b25610a027372c2fd2454ff649753a04010c40010db96480478c19c015ca0be4182e4270f0061f97d48b11ac25d442014f61c8bccd10e6146810db94380407242f54e122a319750a04de036e4c601008a002950d4122822600de8cd089489889c0738736518b41a28062986ec19a3064c9ba9fe802e614c10f71aa) (cond (Nat.blt j 13) 0x41903ecad5fed0a807e8062992b45d8192467b637166068cc19e277a0b2069e1f2018c1e821e32b41e24250fd07d57312312006401f9de4ac1750648d9e93c01a3206785de42c54c93f13db6fa9da810fb0fd0db643804ac87a8ee8f8018271e163b851a043fd5e436dd0e01437510a0400688418eb6aa069b434f84f427806b15e17e75501cdc1a20067e9ed0bdc18839c1e1dadea0a601a6c00a8533053d93c85069bd6063a52abb6e90a410653108045e8b96ba43a0407327347ff52a0ba64180419f47ae10f643a21b041aad062b421e80f0112a8072f061d9fb149c18a20629019f27ac2ef0b713600dba84041a22066c5da458c8dc4f429c183d4a653cedba329042e25d6e8ec10f8062f436dd020126b440061c41827066c4186f7f7522061f4c067b5e9cba82c84c419fe066b5d94025d8c4100986360418b1062b418a900a6321040194c8014764c2c499bfb290a412cab7ca43a045a8400764310510ef22c0db7418041ec0060e818bc1a367d0e101ea5ff41867127007652104259482014f8061c418eb06785decaf890a67dcc9ed418fd063d48a819f206685ce41c42614c6010ac6018b4646844c11e49c9c2623393e30db7318041c01db6dfa96c113b013d1cb9dad6f018ab666515061fc5f98f88fc182f0019ed065f1cd1eb3b2fea2c1fecb759057fc186a00183d7e30fd (cond (Nat.blt j 14) 0x100c06ca81a21069f01a2b6524d8063f53f9d901a6b0608c18377a67a200dca2307f728824130fa8dd869ffb6882410fdc86807aff7228153906ad818b6061f0cf43fadda010feb9480418b22aa2243fdda5410904282dfb696811ef1a1dca320905bc0a980061a819f6069c41a2038720d18f84db41ab0061d84060b021f61f722153b0c19725f36f722b01ca1bb89065bc3977288424152d0019f3069b819fd2c414a063bca98ba8ed0d88ec1fbc5b060edb94804cac77256eb18196c0e216852b0019f1069b019fb243b6dda0100db971046063ac1977060b5dd1dc85a003b6e5012e53af3ab7ea3270dc85b9c014c40010659c2f458d49807b01f01a3064a87dc3b658e016ec5303ae16306a94186b5e822000ec4ea5dbcb840068cdfb418230659ccc09f02c5e9041652e01ff274065fc18610a11e57e9068b59c8dbbb214c641569ea53109042a47c8076d062c01a61067c1ea02b8032e5d817a00608c1a2f7e932c7c1dc3d03f0029c84c14fd073553852e598df0f6067354f488c507b0f9075310804014c4081975ca3b042c40062a81aa44b517e064b1a8d2f4028c80c11295aa1068826b81681f20792818212bb190c004f7063e09b49b93ec9bc9060801828b65ca3b040060c018a61265a7068dc19e677e06112f1271f400db7640418436d8c601094855ed4dc3f49a807e90b3 0x450bd0a70a80adb75da3b04261442015b633bfeda32905f9c0061d418e95e63305e40ee0659c1f419e7210c0ac01ae0069bc1d8193f422195066e4e064dc4fd6b0588d8d21c18650618ccb84f4ca721750ac11a97e5ec8542907217b52c1066bbfb508241001a327f9105e40061bd78818b9064ec1dc19e100ecb92050941830181ab9069a01bc19383fb3819b21c4e119ccec68c52f113917713f0fedb6804d9adb614e81ed854290407bb37b6b53e90018690649c18bd06ad01a6307106a064ccfd89066b4028841410e1064e96dd6e419341e67fa064a81afe13200edca505fc1ef1ee1088ff8a88182b060a4e88df1a913d8196f72e0e200b8534044ccb0b8310804c8002d90d012fd47d12c1c5e486f51819a0064e0d847cbf5084241136ecafd4b040061841a41aac068edfcc192312b31fb093a048ca1fa9ec9420df0dd86b5b919f9dc8192d065a4fe0391ca018236fa0bc33e1819a55b2098310804becbe51e7217b4ac1a83d21b07fb48424101afc1a682f8063a1bec1936da53109051e00062143b6e5a013782df9019ab069cc182b7fd0feb96804fbc03fb2d013019231a36b2066ec1825001aa1068c1e5c1a2661d064893ed152306cbc62b92fd066f1fa8f9cdd4f8c1826060885fd9545f0cfd4fd58c029084c196b751a0419280ed961805b98bf43846b05f519bf28c8241))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1068b02a09981a3a061e819aa07b47f062a81c0e91f6cdac6cc7c46e41f0f845f1deceada3b41e5284f0a941978081aa2062a018b83f337c3a00019a567806377a066cd1f819b1474265066a470c25b862a06d0019b247d0f83aa4d3dc19be00da019af472062d4e081ac6628237016d4e3a80018f763200b764104ce05ec1946c819682365b1234018c12e12f0cdc6c06c4062f066b03c019e81cb3018ccd88d06c01966001837065f59c08f4ded60ba73180419a846b62d06dd002dd4d4100ba7310419b60679019b2008732105fd85cbb614ca4137e3e5061ea5f290e81276065a551818a9b7dc85a0615328ec1b7d854a06db61528160cac8a4694193b001972623232edc832904d9c3525f2152813281a11a200e7a46363d0974c83b0404ee4ec061bc19a93ba1660018ae065b08b0da85064e81af906aa018601787ff3bf6f94c19b60c4a4de93ae5f694e810669c186776837e00196a26b5c8a8014c80c13670b9731804197663bdc8532905db15d0debfb690a410618a5d7692c197da43a0498c19360054303045008754005ddd8a41d0c82010b97408046017c2db215281b7c854a04bd42dd0c20116e974da3b045b00064e9b9d7ac19661fa6b54fb14db48e47060d81b70065c15b42e1506015be97da54a051d45a4bc05a80061e418ed0a106b901a7307a0658d098a443c81969163 (cond (Nat.blt j 17) 0x4567a3764802e5918136b2af0b94318059f25321ce815776613fa6f700192d06bf47dc1a3f714a82066f58060807cc2b88a8294006bf1b5296352863f96633e226196c853a07217692c10019290679c196d1310ba0e90615ee2b706995ef17d9ea8a9c7cc8c90d0fb4fb0fc4f0bd063a58c8d06be418eb0b97548050844e0be01a302c92061423e33222e523d0706b307f260018c018e767263623c3f45244fe5221ba0b9743804c958e6146811646ba018ec2e43842e87b08e40167007531004afc1e41a80068cc19b131fd13f01b479c1a07f80065905d4d965d328ec11ee1ec6366b066c2323750018be33927d66b2d8bd4f5b9cfa80063f419bb55df90a04948989980372e4013e46250fedb48042d5db9780ef97a0efc2b02ecaa41a377ae12d279066f47952cae5f28ec133c3e46293819381018ea3ae07b0c508da4cd473ba66706891f8c01b536e7e236f3780019b26211256612f23e51c2d53d4ecc6ac40019b55bc2a5068cdea8f858809d54a8f8041b31bd4f44f21aa0b64318042cd8e5d46812293b00019ae12122e3630fb9648042e590e013eb63b76909ab4ef8ea14d400973108042d0c4201622b4d873a040b96ca4b06e769da812632b3b9dc86a04006cd01ae30f10ea066d419b34760818ad4a006984183e2321f20019a60f006ccc1ae20e9066c91d41e428019b4 0x152f097540805c89184ee5fd818e84686641a97fa06ec419692616a03474ac18587aff6a2817e70eda76805bf01aab0cbb5fc060658c9881f7fb214e410f500a16833a2e5005a44ed5952e4aa4ced9fcfc80068ac5f9fd1fc018e2462063994a18d8bfc1aad060910ec76ba67a3b3065f58f868def03f0d0783b60796434a2203ae592013374b706a99bdc0068a4aa4b9dfa819ad965da3b041a78060dd0dc272943a4245c007f07eb4c873a059fc0068a59d018bc06380ba41bfb066dc1a75060d10d08c55a95983b721a010eb6438041d0498b84d8d09003ae590107707447d16e7b32000659c19ab7e6062e10e01921065cd8b0bd41aa37fa6347ea231064ac1811f11e3fb6886417b10f10bf66f00dca3305200dca4304cd01a6c40920767b1433ff3fd121dc85429048ac9e0006cc81c59ac18fc6ad67127742f0e953d96da54a05c3601671a075bd80067f8af8ce8bf49d42edbac325cc60127700689d2fb0b50b9001a6f067b41a018305380be2230b523a0019f6066805a41b2c063d86c5a94e843808ac22296736ed6a926f3b20019f506c9c9d4325906012b90ed964805a9836f44253ef96da53a040069720b4c973a0599c0064d419ef065e5ed018a6426063bd7e8b8c1a717e839889ee018f946a0e0975da3b041a3c3241610ad0eb46506c907fb725d4a410edc968043b725201)) (cond (Nat.blt j 19) 0x52888f5dfc7200064b819304c037289410639c1c687f934e8da841837071b9606fc81b2006b881ae00043206046c0b3ea06594e987064903fb6a201479476edc21090418243f53b9113e039c19bf2fa6282e12ec06694182e06585391294db73a06dcf086c12eb06b941a377786fc47b00182f063fd2e49b02c52ec2d0006498f06facf90193f00cb75504032e144117c2b4066dc19205f25604f270ca93812f05f84d858b21768ec17c895af51d9dcc0066f4cd41c3d7ee0075424059d41c6206f99ad41a303e342826510192b0649c18fd063e559d5872e150a4153c2ff065e4f85efeb852904db56945f01885f85fc4c40672070fd0a0bd4197506c8d0e4032e14c10018fe670141b29066a419a7064dd4d13894b01973061d0196f065dc1aef06ac418202e9064cdab1ac01a2b2bf3e7060e818bc060e03fb2e2014b5edfcb8a04a8c193b2bf0fed948053e54bd4ccbbc9801c2a6b72ea1af001bea06de469c6804fc2dd990cb41abb060c82066dc19335304be52c065acba059c8b4cc88d12a0da0af8ffce91ab018702e706bac00b613e66332c06ae801d50841060c018201a506bbc1bb7065bc5b84b81d418f2063b97534cb9742904646672714b8c5e57071d41ae87694b11780974308041868085c0591388ac8186c3a000bc9fd4b4edb21d281235440065e18f4c981ab4060ac18ed (cond (Nat.blt j 20) 0x16774eb5654a72be4f5325061fc1b2c06b90df8b8a0ee90a815b0001a620703899c1aba73d06b802066894b55dd5f5685cac19b40678819a83fc5a55a7065e5484ff418a5001a31069841a2106aacd6e006bec1cbf26606afdcf01ab926206f0cde50a02d0fed1b4dcc1bbd5a806edd5c819fb0658819601f406366436b2bd069cdaf0187633f4ad36106bdc19bd438dc8ea5b0528c006aa41aa306590b6be072f41abf73a06adc1b4d0a7192c8bd12bcda4ea802a0c8416bb7ab06bc81af006b881b2a7f5725066a802ea1801065e568819bdedb853904cc45e5fd76e5d4e4112742172a001b34065bc1965064ec19375a357f06057b57d0edb8680419b706aa4ffcac819a9b85d32b04ab85ed3b041aebfed320905ffd1853dd0e05b56f5c940063071ec18646ae7c60c1f4ccd294193e064d0193257acb96439045ac19b24f56c6a4006ef4193a009864205088fb4be81969065b95cee1728ec12aa001a76686b41c700608556a9060ec183f7881018ad0cb952b4193b064c42932e14ca4157052223606c4f0060981d86b87a0f2f57240ed7764a74710a4001bb8069d1c06fe06062a4196c3ad071b9ffd300543210418a2062a802619181585060ec1c72064a4747f4a0060acbc8b1e57710ee721098430804c80b9cbc819ab060d019e70659d3a98c2e190ca415c1aec068f9e85c8c6 0x452f54ad2fb3333a8227741cba06cd178c1c029019fe2a533f33a2f03731bb06e885a9784006b9c43a706db5722677a701cb906ccc2ac1b77066c819a8065f8197a5e65e206f5be065067ec1aed2a4b85d42b0461ec00d4213041afb0a133c2ed6221321e44214e2005507ddddc1af206da99072d81b300a822d4ed06f8819ee067a819af066a419a5065dc19f85bb06c1f906ba8a8402614d0153acb8520906e17b4ac11e81e71e44be1e663c0101f306ec819bc00eda940424e81f4065c8006af819fe0a2316e419f400db8530419f1481caf06ca41941f01bb7067ac1b63347f0df4506b8c9e8cbee1790ac1fed852904d986b8196e00db973051fd2c0bb4ba01d819bc33113c2e2002066d54d1da81be5429241b3f7ee5b056a065b019a6065b91d8b99898bb0be8ec8007c18032e154176a06f8ce8dda109c706cf4c06cac1b69cb8ea5b07b2e14a4147a4be2e206aecba1fb8eac19a296b543a05884b90006acc19ad066bc1b390c7c9d981aa3201a6106c9c1b73066941974065c94a019e56224bc2e02e6070a4dcded81b3518183c4f056a1a32e332a86b543a055d4ea0006afc1b37181d41b79068ec1a2b0669d5f95f168819e306adc19e7066b419ab0709d6b14b01a330668d4993d90803063e8cfc44ee06ccfb21482417b3001ca106bec1ab527406c8de901b3186ba21a041837))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x172d3f606e901d2207b073e01b72064c41ab406de83a81bb63784eb06f901a3c068e018e572547906aa019f80a0675864a20b04cb8e9802950cc10064300051a8193006df41cef22192886c1863a21b04ca435d4c6012a652b074ecda9fd41ba2102bcdac2c915e95e55e30fed7680419f9d7ecb5a0558c1c0006aac19ef66c069fd7a97b819f9067dd5c95881bc03a5064ec19395ef5f1571068a8df02f8006bec19b8070073b41b670bf074841ba106ca5eb81ac2a88e9c5e060eedff81b7d55380ca0d982b4cb8bc5480db0d5f2060c81bb50689419e83a6317d81a3100db855076e3a96c137f4040cc8599832590e013f42f04350019b37aa06ba4ed419063f0150d01b354f51cbc01ae53ae4a4068a40066c81ce806d881b6a2e113727c96b531a053b81ae30dc961804bb0c9003a9514106b965ed50e81ea43109041b2f3a82ea0688d1f8006b801ce206cf01b6406788436f2763773ef3763ba06b890ad5943370374001aef7c906dd4c2fc4b43222e54f4063901f8284ce8ebdfc81b710b306bf505b40a722e7a2064073841b3b06d8c1af54e506884806ec419e11032753763653753b906b850a95932d50ca4136e372001a7b066fd8f01abd6a206ebc3fb6e201b53c21b053e4bcd0a1aedb542904f825b6d4e8153e369001ae8068a02b01af6256b4280206bb92f8bd819ea601b6e 0x10019fe06a881b24067f41a1da41d3e0b7074d01bae065b44990c81be0064dcf06ef908001d50c0106bb4c06fdc3c0700c9853058dd88dcf59067dc19f523b6e886413b12e45357ac069d41a7100764110418fd068c02e033a82ae09fade46906ee01867001a2f06cb41c4ef03bc6001831060d5ecc1bbe181b40067dc19f6183a81bf106176242b06ee419302035d50e015663f806bb01b2c06ed819af0af074b01ba6065943f81cba3b10f60609c606fe81abc068b019fb067e54060e7fb6e8a41781a6b0b353e2be06ecd93af3b86ee2a943a210a07f708424106b0ee6205fc068ad9068c52c1a57c0a901c73d42606ed0192b0d5883e81bfe623627069a0eb41a32068c018f10f2854ba2b055c96a818be003e0f0d89d7fc1a6200edb840403429c1d2406df81ba60f6265318b42e81a662cbbc54f7067944da5432904ce6e3b6968112d015063c024f40678958819e42880f3074ac962a0698c3b0889cd8ffc1bad0649018f4066902919b19905f11c08b89a11ac183e5a652c22a062f04844c000f20a3074801b7a2480b61cbac1cae072f4884032d954100cb751043912063b419a1074a3f71d4a413665603b4068f5dd8ccd9b99999a03b71da0106ad85dd1ac8a4dd5198aaced549c1821b9dc76a0459c5e8bf99a00381d245ff062dc19bf3b3373001be9067a1c372001a6806784c) (cond (Nat.blt j 24) 0x41db206ee01bb606dfbb2dd52417e006faccc01a765faecb975905dcc2e5c86013bb00fe84504ef16de5f290a8106a9c006e901d26070e118402a151c1076881c2b06ee6a1084241076b01b6200ea845076e3a92c10ae5f1d96ea5b041a6c2a5ae10a81001b7d0748d0e86075f01c2506ecc706cdc1da706dcc1c3d069bc1aaf10c280075ec1da606dc81c2406ec8cf7fb2e1641066f01a6d321ae90a8106cc8828006de41cff481da5075e81baf076bcc075ac1be543600a7547041d77070829d08424106cc41da106cdc1c3f6645f866c06aa41b7d069fc36588601073b1daca06e90182966f6674620698c1a72069c0da8b5eb225ae90a81ea4210907e9084241c87ea4b056bc19b3ecbfa4b05086e82c106ca00201c3706a85d901b7d660069a58f01b755f0069dd9a01a3c075ec1d7006e941da50064315041d6006ee81ce4853ca2b041b2d662060810e4d86e1728ac15b1069a17841d6b06fd018af66f5a93a0c85e42b0400c1a2700cba2304012c06e07591dbc50759c1be606df80215090112206fbc19beca4210906e17292c16ac068b000c1a82e44a01939081abe06aa98dd7958bc1a72069e81923763066b419ab5b912606980f918d58e55c01d304ab47f061cd5ccfb00081a41928074fc2e01bb712727656c06fcc1a24067e819f6718f83fc9e01a773ba5ba120509f13678 (cond (Nat.blt j 25) 0x5185e8ddcc1abd073d01abb6e9381af82e663f001bef075c41aac0a80a606e9402e9094135fd418a106ef81bfc43f00ca4270500754aa06b077b01c750708c1b001d8c841963a42b058e610a81281821963b42b05fc81ab8064d0193206ad81bb700fba43043f6a1a0121b8003f691c1068c41aee2e65e4064ad78ed8f50ac1b63c42b04ae81aaffedca4904006da1fa4187506ec8dcc1c244ff0708218e90ac17f87ea064a81baf0fea868056f81a2b001a7c076067077ac1de006fd41df5072076c41c2b076f81c67071c569074300688819a60648802e909c13f4061fdfadf94fc81bb206fb01bea7a962f62b06aac1ae00e94f90ac177477006ac41bff55fd00c97ea5b052cd5b41aaf06089ef32d790ac106ff19fd9f47c81ab406f801c17dc006ee41d3b07006fbc1ded4765c1db80718580084325041b762419580e6629cb6ea5b041aa406cec506f95ed81aefcb8ea4b065ae10e8163b842a041bf6001bb3074d51c1106fa41db2070ec40604d8901abd0e1181aad00b9753059dd2ab2d7a92c106a95ed80071895d4300fdc97041aad5c1be50778c1dae070dc67b67b2076dc1bbd06eec1aa306e8c77e606fc4cd81a7c62021de893e32cf94006eb81d3007181300fedc5055c9506f8c1de146a2c1dac070d57a803fb648141aada9c1ce806b881aa02403aa1041600290c9417b1 0x41bbe0b0072f81e34078a41c3e078f82ec1dfa071d1b00dba43041834060b81c35062e8706bc81abe06ae9bf9c801c2d06cb436220719d890183e065c99fbfb6902416c18e5060bd8901bf4001ae20bc06af81c3b078901cad141ae672006ce403aea10100eba4305158182a070c41aba6fc06c9d9b003fa914143606ca19d59fdbe41c284730b82f1661322323001abe06e9c2e0f454060a018b406fc41e2d078881c37078dc2d01df3071b4182e4720a9078801ca95e611f66e43706c8d0d4a072ed2b033b20718d4f81c3f863ba2b04182906bc81bee6fb5fe06cd818bf12807090006af02d82e12060981c2b34f0a7470741e2b078801c35078d42c81df1071ac182cedca409059ac1b20077f41ca65e34344321c1cb84a93bd06bac1c2c0603f27b1126532a40b041cbb06ccc1b2f6f806bbd9c81af947d6e296db73a06d4f28ac1133db5e42b041863060fc1be8071f21cf28ac10648007ff062ac1c266ef00cb97705bc01bfd6f806bfc1afb062d99998c8ce8bb761790ac12edb7d853a057c81c315f37fe06f8c043563d5b106be1bb4006fcc1d7906ac02a867fa077ec1be746407b4b007c077c81c7b070a41f41bad7be6f842700fed45050a01aa55b7002a03070c44401d357f806ffd3079077f41df20709c1e270a40778c1c3d097a90c98e96b81af56ea001aad0a70dfdc1bfe))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1072941ea5122079841cbb069e81ea352c0ed079b81cf70ee0b80f80f9066e019b67b66bc076a41ba70dc9538041b62381c7c06b8c18750618edd728ac10fa0fb06dfd777648032e10c175c842a0657210a81b6c843a041b750b60dc7538041e6c0b95208041d6be85fa4b041ca8dc7ea4b04cef6e7a16c152d0db9218041b30b9c742a040066a9ab81b63626683a41e60073a41c7740e06dad9981901fd1dc1a91d4006f983e43a16072801c7c061dce098d81b72060d41a0c070b80070fc1de1341c7f061d819a606f8d80a14fc0bd078f81ce7071d42f81e690ec85380437214e01edcfa8b045073d81b665f94e72c03fb2141071a419f206189b803a036d8860112db210a81001c38076e83c41c78061bc19a119a943813d42d81e37073801c6e0b7079881bf873524d10183f40395da7723a92c106e96c842a050ac0065f9a881b370718c18e8975ca4b058c57632063cc0070cc1db5071cc186a065e8197e313c02c41e32072ec1c690b206fcc1aea06b99cc19981b2f203060e81c6106398bbe5d6e92c162f06ce18c1aa418f1340070c41db30ea078c01e3b06fc41ae872e0b96218041867065dc1ae36634ed0ae072e01c660af23690842410bd76073a06606cf4ddfb63e92c196d842a04006ec81bee0e500b7631041c67071ac01d8c44106fe1888183306100ca42505ce800bf (cond (Nat.blt j 28) 0x106db1ad030739dec81bbf06ef5cd9cb0bc8ea02aceacee617290a813a93b96f7005c01eb6074fc1ced062f818ac0a906fa4bc0016f1700af0f813e07b881eb7073b01eec16907aa01d220054315041ee907ad01d3d3b10662818ec073dc90628877ae481ba243c4a9222a43ca2b044ac5c1316200ea42105ca01baf7780b9cb5fa4b0456f5749d1e06ea9f97ed85a0617710a81001ea7501bb107ab81d3706d801bb9129616014e54b8f1e6001cad078bc5983bc4d507825d50a0107a905981b4e0b90638c1cee67100fdca5041eb707ab01ce107b844f81e7d073dd5a04a41eaa074cc4a92fc03a108811250a94e0da5fe4b041bb50fe8538050ba9068100ea42205cfc02908441382ad9d5dfae5f696c106dc59851e003fb114113f00b85230617b10a816f638c52c521db5ea2b046e0012700edca30598c3801cb407ac81e7d074981a29061a5e952fd2c84ad8cd2d03d6db290e81001c7c078899854e44941e7b074901cb2126070d9ba5ab41d740619fa1ff92c14af00488263f079e41d22072c03d81f52c12b818650a3002dc19aa0f506dec0071e01dfa079dc1d20079c01b290f206df01ba0644c84814d43d81cae1251260f800fa84505b986fedca0907b73e92c16a8421ca0b041b7097dc42a0406ad368d85ea4b04da00077d81c70077c84a510618c02614c81129068079ec1e70 0x1070bc1c2d243881be80eb0b5b6c753a07b23e92c1c8eda4a04037210c167aeda2109043ae14f68ac1c7ed85a040079dc6b81e7b073d46b01f2107bd81d2b07cac6a01ee707585574b07a881e3106fa56c81ef4075f419221a222317e00ea745046a01e6a070981e7f078b10881afb07bb01ba51ae06bfc5c85cc1cb006e9dae41e42f88dc6ea5b05a801bf520a0a300dc76005b885b0a1f4435d7a8ac1101dabdb9ea7b042e4f9adb5d4e81001e741a51a7073b81e7006e841d2407bb41d7607be81eef07c906841ee0074e8e5818fb17b06be56ac5b05b46881e64070802e07f06a003b7214107d07b941b7e07206fbe5f210a81166853ba2b041e780789c1bbfb7c842a0436dc86011c1fc2882941c3507e53b842a041c70b5c842a041cbf009721205216f17007bc01ca40a45710a5db6ea5b04706ec82b08c82b41d27071a58ed50a81001cf1073bee5f616c14a156d005e82e848c1eed07b881cf707bdc5d01eb3074b4d07bd41ebd0739c19747b87a477e060981cb1075ec1bae67e0e7154881d23468061d08bbfa90ca416b97710d5ad5836d7a92c11f7001cbe57b073d01ebd075981ef207391ed41bab0b707ae81971072b81823638542a041cff46413416b00fa545041b7307b901cb0072f859019fb63e96c106706806fa61f710a81001eb8075841cef074dc5cc1e8406e901b70)) (cond (Nat.blt j 30) 0x7fb60ca4106dc4ebc7076c81da4659721a06d9720ec1965d83b041be20b6510804db0eb01be5007e81c6733c334b97ca2b043ad90601649721a0400611f6077dd7ddef018340758c7c81a70077c4cf721768ac1491c4306c8419317b3071b119ffb214a41467007cc1831075a019eb060cdadc1c607b107aa01ab9076907b95a41dae43922a061dc01f2077cc1830074fdee81c6b0edc84806db72128107ab4192c00c87450438419e7073fa14b282c16ed5670145c1cea1ed078e1ecc1dee060ac1d3a1e90619507b500c842504032148413481c60719019274ed0758019e307598182b060bc1c386af7a5fedca3907fb714a41062941d7a1e453f076910bd50f28ac1b6dc54a040350071b4798800c854405eac1de60608c1d321e10b8543804183c1c1a3e076fc9dc85209057910fc32403b26141070e41c29063f81aa27ea074dc19ba075cc18226a61bd3ab5381f9075f401e17ff43443377f079d81aed06a9c1d36066e41d7206085a946f01c2c537767075f323a952811f700624a1bf0778018370984218041a38076e41af8854ca2b041e7a070d81c347afc84da2b07fb210a4143742e77942d0031ba0f900406bd400c1cff4f500207cb00073f41e7f1b607ca41efc5ba074cc1efe076945ec1f3307cc45f06c05981eef075a41b28741946c41b22064a81ea8079cc3bc6ad0ac1e35 (cond (Nat.blt j 31) 0x1462068f9e9dee402610798819e5067840328c9c172e081db5062801cad0c023f065ed8072e0023e0a60a90609018a407b841e3f061f01dab23a063881df91def12f5ee01ca13e0101b780a206ee9ff25f72168157b512e45a53b7edc5a040073882948ec1821078f01879076a08dc18bf077d847b5071f818230784650740665b0072d1fd41ca4065dc4b41cc1ba5f7152816693be57d068da5cf28ac17b043977e0028c1ee906dbbe950ca41074008d8281ff0187c07ae41c71078dc18740768c1f7507a8520789c1c2e06a06506107ca01ef377807ad503c1dab0769c1a2e061d81ca3291811851f1cd55e01a280043102041c27435081ba115ebc1c78001d31234536076b41e7f0779c1de54f1b65da3b041af96e87f1066affb68c241075841a3c5ab001c7e06e841bf97ef4ad974da2b065cf68ac15a7417320a040075078071e81e7843306d9c19a706d8dfade9c4e52a51841c7026b00dc7550715368ac1b6c543a041ba6077941de3b64da3b050d9ca16841bf5008a01c1307b96db21ce8107be41ea67ed061b41eaa071881e2806cbc197d1221336bc66356526509bd50c41de206e8c006e226065f1aec18e00769c1b2e132072ede801c6906cc989c1ced061901d7307d96d8f28ac1077d81bfd46b00b643604b7e24a0064eb20f68ac1c75da2b065d768ac1071dad31d4e813a2 0x100754360400fb0075432040077e003a94941001dac5b1001df100a74240400f700854210400f200754260402a806900a9dcf000768c8880077b1bb400ef375003ac01d50481001de86a8003a801084081001d6b075ec9f81d331bb078841d690789418bc077ad6801df3069e01df9062f9f8818e2073adef41838963ca2b04fd470c0261cc0106f801be47f6060e81cbf4f806e003981ce83ef3e6078c1f8019f7070c42e41c357f5060e41cbe4f712db25d2814a406b070e8c5d08281001d350e246042c5ba069d01a4ff0027707f988e01ce47f25f68ac14764f27bb060d01c30001d622751b2077e01aef060f41e76060a459c1cbe2dd1c1dea077981a6f069b418b537fb71d6417b800b6412051cc19ef731ca0b043b6d06010789ad371ce81009bc1b77066ac5ec1ce8001f2106ba190edb648043b6d8601301c7e060801cb508026b081de006dcc19a717707390026a060c82841ae4060c018b007bb53d01e6b062a01db7266523141dfb076f4262526506ed90f05d80269101e6a062a4183113b06b8c182f062bc1eec4f30629c1db62650c032148c11428002670b2975ca2b041db9060b81f53fc1df70799c18a606b80182c062b01ee94f0062901db343817206ff01bb206df25f214e8143d4653e97aa06985ef000af0ae264077fc2a01dc2841f6df7152815a55a6974ca2b04a3e6)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x403bdb95ca2b0403bb3b700ee8ad403b917400ee01af400eded9728ac100ed418ea00ed01af200ecedd328ac100ec45c003b0874ca2b0403aeb64ca2b0403ac1f7b54ca2b0403aa1f5954ca2b0403a81f31ec00e9c1ae700e9ae4f28ac100e901ae600e8edcf28ac100e845a403a02ef00dfc5ec037e2eb00df654f28ac100decdd8037ab43ca2b040378943ca2b040376843ca2b0403741ad00dc41ab900dc21d2e8ac100dba192e8ac100db06e4e84036b873ba2b0403692b300da210ee8ac100d9950ee8ac1006c41ae000d965f28868100d8e1f28868100d86db28868100cfe5b28868100cee5ae8868100ce4fd4033806b88033763ba21a0401a186b421a04017f06ccc017f542ca0b040332b6ca20a04033084ca20a04032c06cc80178542a30b04017676b005d7b6950a41005cd59c0172070fc0171fa5420904016fea5420904016d0738801690db75480401674a1001cff0ba7438040073fdc84016363900588186d001cfa0ba741804013f733004f9f8402f50dca21804013d0b9421804013b633004e9bfc01390b642180401376f3004d02dd5020100ba837288201004c81d084201004c019084201001ce45b7001d6a638001d6b77c001ce33a2001d69633001d7c4a7001d7b6f4001d7a6f2001fa92ac0048deb80072f9e9c0076987d8007e8568c007691cc000768d6d000fd 0x41e2500cb966048f4a52cfedc859041e7e0e307fb0806ae65ae1d281964ca3b041c3107ef801d04001061d041ec0afedcfa5b0437150601001f74068fc1e3307dc83c81e3a4fd07417f06fe51d52cc1fa40628c280196407cd0006fd8588192712f77706f07cb40101f72068f41dfb078c45bc1f7606fd5c90ca41e76b6dc85a041d65ee152817bb12c064901b1dd01f2a00293d074981d220a81ac065d01e7907fcc1ea9078b01e26077e01e3d06006112f181c2c14252c066e18f1107f95e006ac1df7074841973078f0511c07fc01e2b0e80edb608041e247c3f81841e717f90a1d50d81ea707ab41db40a4e54c58e94f0297a07fa44cc7dc1ead9368ac1064ec40029390a4079d5c078a01ea50f85391f60069c1e21703ec3fc1fec077cde079b9fd999828724330789c1eaa073f4196f074841db10a4d86dc4f41f7c07de0f0f713b60b066cd9c47d13081939064d02977061e09077b56a5599ce81b211ff0759c1dbb063d018fd004981ebb18182d009653505a880194c081964da2b0659768ac1075f16a019291f106fc96ac0639721a0658f68ac1077954f81fe20718d90e5cac1061d000eb9548054b03ae58e01343ad8c60106ed80073bc1961078a85e41de5073cc1a271e7078d198c19a5008b48c50dc02305a8008b96ac022b06380022a6f9008a1efc022bd54ea2b0403be1e6) (cond (Nat.blt j 35) 0x15c1eb40f979d0a0881aef6018f3071a41ff6688943a018ad6dc001846e81ca40a09d9f01faf0c1ef5079b01cb207a8c7c01ea9069e81e6e0fe0d961080428ac76036507ac87f5c0b27f901f0a0959e86e01ca20a0843f81e7112b079cc1c32441ea907a941a7607e941f8615ef84065f026a6067d80781c310a0919e5007aa01a751441b70728428200fd079c01fa407d7bd0c197b07a901ea612a0f745bd803fb6941072e87898c8067b7a6065ddfcc2b8008296d07f9cb6c28216761b4071f81ffd0fa079b4d07a941a7207e841e81ea11270f439bcc1bf4101da0721067c8d818c0029a0a0819d46cc1c7d07ff03e41e6c301ea4069c41fa0079070ac28ac063dc1ea01260f335bc86941fac06cfdea41bef06fcc4079f01cab0c19f162f007310205bfc1ff96ef06fd06b00073dc1da107f880070a028a9063d01b3c071981ea1069b9e98296d07ff59c86c01c7a07fe43d81e6907df41d848c3c0a6ef0ec0b971080401cc400108aa41a8007fe99bc6b41c7707fd83cc1e66079f81a6b07de81cc28a60b96108043b81e790ff0ec19bac1fa15a4628dc975390419e907ef01d7b003079d41e77079e511aa071d01ff766c0ea105841c2207cec1f7f16807a8c8e419e4066c81e730fb1e01e2643840b0419803c6a01c7207fd59a83a036d8420107fc03b41e60069a44f81f7c0699c1e3b (cond (Nat.blt j 36) 0x107eac1fe907aa01e724c1eed50607ab46d01b2a12512a1a807ff450c1f33094fc282f408f82925067b81eb76eb06ab01bfe3662401ed2aa0a7a85fc0079071a81fa307f9c39c4ac1a7e0a0b41eb5fa864390419eb00182e524069e83940079b4e3c1ee807a8c1ee0076071a41ab10b552007bb01fbc0e406a841ceb361101bf96e60cb1741bd4e552307d881ff4063cc3803c01fa41f716a13c06f0dc54380400b307ee81ce907a853f81e6b30d06abc1eea069fccfed4b282c106fd9b8c1cc1fe10a1ac1eb52a372507ff41ee5071906f81fe3fedc659043719060107c8428250a08c282153506cf8186794b873a04197207de03a87908f01ff2fa53209054cb282c106796dc53a04006c06f8421a90639c5d81c610b607ce000f1079881e7806be25b71528122d063002869795a00078fc1e750f406807ae81901af50c29b81bb52c07ff0222b0ee0a3c818419bb07a908a05c82c9e901f340e2070f41f76066e019a6001e7407ac41c3a7fe069a82d52d93d01fe50639038419a507dd40079cc1981eb806206bcc1ca9078f41eb0070e41fb216b126123276079e8752a53d96dc84a041ff90b30e9092d13c81fe3063882fc19a307dcc0066cc89c3a82610c601701ab2001881fb00a0a06ec5c99f41ca50a0904841e74069f4407bd81e6d072cc9c81ea41a21f107aa81a7b079bc2561 0x41ef6065bc1a73069841a2d068efb728c2416396e7201e3c76367f96d854a04283a066a18f4187007095fff65fa96c10a0f41e70b4d973a049e849c0188079887e0282107de41ca2071f81ffb07fc41e3e072c01fb50a5a41f231e30a5e8292907b8428a707cf41ef707ae818780a37a600edb8507b6e8c241064ec19ad07083b614824177826f0a0e828346c1832079d44a41e6b96dc85a049d41976120078d1e9cc9c00819ad002079e800a607fd0b0a5881fea101eb3079f42067e4eac307b881ef826307c06adc288dc4ac800ca07fa42941e347a5002079ec1eee242901ff2067dcea41ee007bd89843b83d86b828c0206f418828c7b81ff7071d01ff106af01ae007bac1ee90658057f21e506c068e819c1d20081cf4288a01ee573522f0a0b419bc002881ff006aec1ee8071cc7b41ff606afc193f1c6f047f106b068e41981eea073d4296f0a3f81eb607f981841ff407ab430a0b802d94d4173722d1f317006ff81af806bf88bc6a81979267002801fee06ae41ee6071c47ac1ff406af4193d146e827ef069068dc1907881ee807f91f7a5066e43d88b07f0007f07fb41ab807b8c1ee507b9c40a5b028fb07acc1fe31ed7829b10a0cc282b0084321043d0207aa41a311fa22a2a206d8419b7066e01a27001f41feb073b88b81ebf0021b406acc2ec1fe20049c1ec1c6c07e941c6e))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x429ba0a5a41f210a0c42a250a2e4287707af81975061b8307ea4fcc1ab2076800072f4183e067b800a1d429fb0a1dc1c3a12b23e1e47a107dfc307aa819eb0a19f6dfa8ec1007882873075e828b5067a9df819eb067e592dc8681db7ea2b0407c1801841a3b07ca152200a7b802615081066cdbb4bec28290a7f4e077a01c3412712623807cdc1ab01e0339067ec1fa566e121076f828630c28b10a1c4286b07ad81be80689c186a07a9019b60db95480419e52e7069cc19bc6fa44075e12507cd4cdc1dbc07c944906f83fc1c3223666c06ab81fa3181de6078b85801a2e144060841823066d01a7212866b0a2ac1cbe0819f507ac019fb63b01b71d0a6fc4901f34336076ec29365240779419af5f8676067cad35d4e8133101b67114b8c1a6f07ac5bd81d2f34196101a1ba0fbb9c874a041aa9065ee5b21d2817fb7f2081a6c6f32819b566a6fc237064e41eae067e83a401e30a1c00250c84112f0db953805ff818210f70728cc6548281068a40453068b41efa1c1fa407ec81fe00a78029a50a4d07c828260a0901ca9072b4182a06bc419b0066e81f2007bf01a31068cc3f6dda010828611418260a1ac1a277f3067d44c1ac0047b6dd4e41075a9baedb61d28100e077e99f01a626a16e900c341f7e07ee829ba07fd87b01e67072d41e631fd0a0801ca30729c2826181aeb06bbc1efa (cond (Nat.blt j 39) 0x4df01a3d269072dc1a30001f674ae263060f41e6e060fc28af06cf0197507ebc0077088e489c1e2916807dc019eb0a2a029eb0a5e81f3213e0c1cef262062b01bfd37a068dc00760780a29c9c85c09c029b907dcc1c829ea0a5e41f31144f4286b089841bfa062c418e20778018f36e606ab01f6f07d9419ea06cd81a3607ca8dec19ae7f54800a7a4297807cc04f0286a0a6e01f720710a2c01e6b0c207ca41b3507d901aab1ef3326790a6a01b75061b000740760a7a0297707cbd7c85a44ec1cee0a5b418b4079c07b56a04bd5a819783790a1e41a397f9172001cd7c45a04e81ced2376ab065d41936224677065dc58419767ba12e7f9001cc1c8283d0a8c428651f8065f81dfc13b26913a0a2b41aa807dac588025d4d010799c1e6d068b819e5620009743005be81d66060ec1ee8b9c854a041f23062bc6001c01b829e20a5c41f290a0e42a2d0a6c41a6a07cdc29fd07ff41fe132b6fd0644028ef07e941f7f07c8818e00eb222284dc4d41f67241df8067881e600779818fe065ac28771c207ea45065e81ee6065f01d640028a416013716f0a2f037b13702300799c8f5fb41a24743a21b0407b0073b5eadfec1a240018fa1ea07ed41fa5065d9fa81978065b41d60065b86c98edc868106880a001a44c41f3f07eac02e5944106acc193007794fd0006712f07cf429a907d8c1aa6 0x107ca01eb40b9541806e7fb56810d0d65f210e81069e5cd41a7a02a10c4241843a21b041a76069a6db550e81172002c00325d1411b82a417c0a1a03d1aa81eab1ba727b9dc84a0418b0009e019fb6b8068b018a507be400ad0a9ac61760a29c1b700a3ec1f240a8c01f751752a317407e945e88b81a7e701a6916f0db909dc1cfe07a881c828e107c82d3214e81008c4186f0a3941ea007a986c42dd0c60196c854a05cc8c9419ab061901a6c13b009c41f700a8e029ff0a2801ffe00b653404287916f16e06be08a01fed169172067f81862061adae819ae066a41d7c069a81efe13900a10200b0a7f02877078b85b1d06ae8025d4c810710028829070a2cc9f85f029e507dfc1f829f60a6941f3d0a1b41ebe07ae82802877073e81ab807dc41b6207cd8217317007dec19f607ad0e9dfa4182107a881eee060881a2b066e800a10a20a307af4287606d841f350a7d429a407cf028745ff176073ec286c0085203041eb8231126974ba3b045e07f828b80a6f01e7b07de16cd5d419f3edc82090419a20a28c1eb0b73c82b04a94e8818220029f00a5fc1f37077801ab207dac2066b49d86dc1c7412222d001dbf06ac41f6a079b428a80a1b88952c41c71589849d44e9f0629c1f2f001e82a23148f01fb522a16416b078b028e90a1d41f7306ac019eefea74290431ff09ab5ef9cfc197c7bd)) (cond (Nat.blt j 41) 0x10699c00f40a2a4292b2a950c824133b063a01b6506da41b675e007ec8193807fb81be506ecc7e01faa2270a3ea5b6d0e811001d0c48186b431a0428a30a4dc8881dbc02950c424106b88018c408106a882934db4ea2b048d000eb2e61fc0a2d802615101064986b90b818bf1f52210a0841fa106cb828271ff1fe1eb12d0a3c41abe081a7f067d50881b240039c29fa06bd773fa968107e9ccb400e50e70e606b8429680feda98041fad2a50a2bc2aa32b90770a9ac180293f064d9e8460a5941b2c0a6bd0b830a3d452e00ab8c1f2007bf01ef82be2b60a2e428b3074f81d3c4280a2f52e01faf601ef606b9828ff06d801eba0a6fdba16b41be41b45403b5d541273246f09881ebf16840c4623c1aa77632eb001fab0a9e41eb42ae0a4d428f507ce82a7b089cc6cc1cba06cd0af028297fb068c01aab26426d068e9bc869428e736c07ca01a61069a806ec06f84aec1d2d1fc0689000e10e207ea5c064c81b2842a77d0a6ac29610fedb7805bb8293a0a9982a330a7881f7a0a2a8ad02a7e0a3c0aecae59b6dc95a046a06d4292d4c28b3074e01d3606df81fa972706b8120a3e41eb46e21ae26e3c41b723807ae858d2c829210b95438046148004310104906a810ec00a298de1cbc18b206ac7617a8ac10a7b41a714ae002e82ec1fa4074cc28ae0a690ab81a76edc8429041a797304ac (cond (Nat.blt j 42) 0x41fe406fb828fd064981f660a5ac1b27063cc1af507bd028e50052c6454281c6107fa01bf12b2076acadc1a7306ae01a3106fcc1d2b0a1982966167072bc1ef354e8800cca0021207be401cca001c28bc0080a4940204ac03fb6881006078b401c2937007075f401828f90052f500512200fdca7040141e6200407a9c00c29a90020a6e000fe0fc602a63101c3407edc78c1d740a2b41c3207ed41bbe1e207fe428e906ee8297d0a0cc1fb0065b81c305eb63e06a94292b0c28ab0a1bc2e01d7807cb819fe073e02933134071f3a94c824136e1fc07b841ff4069bc00fc0960a9841c3207ed47841d720a2ac1c3007ecc1bbc07fdc78028e706ee0297b065b18f029295e907eb81c2e1caac506ae81f2c07280b942a000f90fb18aa9506bd4297c58af89c0506eec6fc1ff60aaf028e6075c41bb707eb4206dfd7a0196b009b830a29c5d4bd81aa1ea541090400f61e707aa01fef069a8008a982aa144282e07fd01fae223224075b428a40a1a028a6074fc1d712262ef13a2a966022c0a4c000f40f50f6401af00a5dd107ef41bf41e426b0946ff06ea01b7a2ee0eb065982aeb2f02680a48c1de06360a4f41ff123a06ed81fad003d43cc8fc28aa2ac0a4b0b06ec41b7d06de41fe407e9c7a019650828ac6276295e9067dc1fac0a3e01bb507fc17889a57a09c17a8bec28a81b307ae41fec 0x100308283c0033c1ba2003068070ac00c5b0182700407ff4010a4edb69d281003441c7600329de4008906998006865f06531a74d165243405cc1aa70ff0709ee76a1a8113d066d18c4008283e00407088015706ee40102a7100407fd8011e076e0018c005401c6c0042bc0032e00020ab8006d26840a5c4296f079f830a3941abffa7410904020767f064a8bd402d85fe9d0ca410a2941ee22e32e208decaa41800071a41c2f07fb0011254c8cacc1dac081c60))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1452]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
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

end OMACombCase1


namespace OMACombCase2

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,false),(1452,false)],[(293,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10000002bc100dcb620401802ea598100400ba964040000006f0402ea588100d00b98600402c02a6180100b00b97640402402e5d88100700b97600400b500b87600400b30b000987640400b10ae009876204012500fca5504012300eca5504012100dca550400ff00dca530400fd00cba570401c03f2154100500ec8550400c037215410110f500ca8510403c02ea144100300ec755040383bc0329d44100c00ba7550400af00d87550400ad00b87550400ab00b87530400a90a000a8755040084002981f402a1d4c100400a76510400840028419c021d9501001fc021d9441001d002a1d1c1001c802a1d141001c002a1d0c101a0098746040600261d10101900876460400ad00ca5470400ab00ca5450400a900ca54304006b008754504007000a654004006e00965440407002a1cd4101a00a8733040100261cd0100000007c10098732040000000f04021d8d81001d403294d41001cc03294cc101500875370404c021d4d4101800654360405801950d0100400a8725040000008f0402a1c8c100190032949c1001880329494100180032948c10000001fc1008752304018019509810040065424040000005f040195048101500852120404c01d4848101100752100403c015084c100d00542110402001cc8481006007321004010010c850100000027c1004321204000000cf0400002fc1 0x10b987680401380dcb9480401360dcb8480401fb1f809876480401f91f609876380401f40987438040163098643804023409654380401f11ee09876280401ec09874280401ed1ea09876180401e80987418040137098641804022809654180401e20987318040131098631804022206543180401bc098721804012b09862180402320dc52180402300da521804022e0ba521804022c0d8521804022a0b852180402280985218040226097521804022409652180401ec06542180401fd0b832180401fb09832180401f90b732180401f709732180401f508732180401f30b632180401f109632180401ef0a532180401ed08532180401eb07532180401e906532180401e709432180401e507432180401e306432180401e1054321804016b168098760804016609874080400b5098640804016209873080400b109863080401a2065430804013c098720804017e06542080400a909861080401b007521080401ae06521080401a907321080401a7043210804006a00fdcb404006800edcb404006600edcb204006400dcb9204006900dba9404006700dba9204006500dba9004006300cba90040680372e18101300da98504044032a6141004b003ea1d41004a8036a1cc1004a0036a1c4100498032a1d4100490032a1cc100488032a1c41003b003661c01003a83f802a61c81003a03f002a61c01) (cond (Nat.blt j 3) 0x403aadca53290400e0cba53290402e2ca8532904036833fa8753290402e5a8653290400b8cba4329040339a87432904012ca7643290400b1cb54329040378ca543290402b2a8543290402b30accba751904033632dda8751904033432bca87519040329a874319040327a87421904036aedca50904032ccb8750904032a321ca875090402ffca87409040362eca5409040360dca5409040076cba5409040074cba7309040071cb54309040338ca543090402f1ca87209040334fca5209040332eca5209040330dca5209040066cba5209040268ca852090402ee2e5a875209040060cba4209040326ca54209040732e8c824100af6a1cc824100c83294c824100b88ae6a1d44241002ba9d8c424100beb294c4241010cba21090401b90fedcb80401b70fdcb980401b50edcb980401ba0feba980401b80fdba980401b60edba98040087b801b31ac0dcba980401aa0edcb880401a80edcb680401a60dcb9680401ab0eba9680401a90dba9680401a00dcb86804017e0dcb7680401b30fe97680401b10fd97680401af0ed97680401ad0dc97680401ab0fb97680401a90eb97680401a70db97680402350fd87680402330ed87680402310ec876804022f0dc876804022d0eb876804022b0db87680402292260f987680402272240e987680402252220d987680402232200c987680402211fe 0x101283b6e1d641011fbb2e1d641011f11cffaa1d641011e91c7b6a1d641011e11bff2a1d641011d91b7b2a1d641011d11af72a1d641011c91a479b2ea1d64100fabb729964100fa3b6e996410118f72a1d2410129bfb29524101293b7295241008b32e61524100effb29d524100ef46db2e9d5241011810df2a1d5241010d772a1ce41011e3fb294e41011dbf7294e41011d3b7294e41007f32e614e4100ebff29d4e4100eb7b29d4e4100eac6932e9d4e41010bbf61d4e41010b3b21d4e41010ab721d4e41010a32e1d4e4101098ff76a1d4e4101090fef2a1d4e41005db2e9d0e4100fdf2a1d0e41010ebf2950e41010e3b2950e41005bb2e950e4100fe0fbea1d50e41010cbfb294a41010c3f7294a41010bbb7294a4100593f2e94a410058bb2e94a4100cd3fb214a41006c36e614a4100d8ff29d4a4100d87b29d4a4100cff729d4a4100cf44db2e9d4a4100f83b21d4a4100efb721d4a4100ef32e1d4a4100ee8ec76a1d4a4100ee0ebf2a1d4a41004ab2e9d0a4100eaf6a1d0a4100ea72a1d0a4100fb3f2950a4100fabb2950a4100fa372950a41003fb2e950a4100c832a150a4100e98df6a1d50a41003e3f2e8ca41003dbb2e8ca410059b2e60ca41003cb2e9cca4100dcfea1cca4100dc76a1cca4100dbf2a1cca4100593e9d8ca410058b29d8ca4100ebbf294ca4100eb3b294ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ec29db086c100ca2e93086c1017ba953086c100c92e8f086c1017aa94f086c1017a6e7148681016861d2886c100dd1d92886c1015f61ce886c100dc9d8e886c1011fa5ca886c100de9da95068100de1da94c68100dd9da90c681016dd5c61e948681016d65a948681016ce1a948681016c4db9da948681016bdd2948681016b60e948681016adce948681016a50e948681016921a8c868101688d89da8c86810168d92148681016850e14868100cb990dc86c100cb98dd5068100ca991d4c681015e4ca191d48681015dcca18dd48681015d50dd48681015cccb189d48681015b8c8191cc8681015ba94f102c1015b2953082c1015aa94f082c1015a294b082c10159a94f042c1013fe1ca942c100e89da90c28100e81da90428100df9da8c428100bb190dc82c100bb18c5c82c100bd985d5028100b9991d4c28100bc985d4c28100bc185d0c28100b898dd4828100bb185d4828100ba985d0828100ba185cc828100ae98dd0428100ad991cc428100ad191c8428100ad18dc84281014850d48428100aa3fb6e6241013f3fb729641008cbfb2e964101093fb721641009f3fb661641009f3b7261641009f3b6e61641009ebb2e6164101083fb71d641010affb69d641010a7fb29d6410109fb729d64101097b6e9d64100e93b6a5d6410129bfb61d64101293fb21d6410128bb721d641 0x1012ba63b6d681012b263b69681012aa63ae9681012bae63716c101986e9f716c101782a5f716c101b8ae1f716c101b81adea1f716c101292e63696c1011fa636e968101aea1f6e968101bd3297f92c101bcb297f52c101bc3297f12c101bbb297b52c101bb3297b12c101bab297712c101ab21d7712c1011c2e63552c1019fea1f552c1016965f72d281019eea1f2d2c1019e6a1f292c10119ae63152c100fcae9f152c1019cea1f152c1019ea1d6e92c10089e5aea1281019da1d770ec1010eae6354ec1019a6a1f54ec1010dae6314ec101996a1f14ec1010ea9db14ec1010c2e6310ec1018fea1f10ec10199a1d6e8ec1010aa62e94e81018e61d294ec1010b1d9294ec1018d61e950e81010a9da950e81017f5d261ce81017ed9261ce81019cb297b4ac1019c329790ac1018a6a1f70ac1018c21d770ac101896a1f54ac1019a329750ac1018aa1d728ac100df2e9f14ac1017f6a1f14ac100de2e9f10ac1017e6a1f10ac100fda9db10ac100dcae9710ac1015d2a1710ac1017ea1d710ac1018d294f10ac100daae970cac1018c29530cac1017ca1d6e8ac10179e1d294ac1017961ce94ac1017b178e1d690ac1015a619690ac1016fe1ce90ac100ed1d8e90ac1017916ee1d68cac1016e61e950a8100eb190dd4ac100ea990dccac100ea98dd50a81016ea1d7106c100cb2e930c6c1) (cond (Nat.blt j 7) 0x101d81cf54b9c852e0fd0eb8dd8dc8ce8029d48c100a8523049c18bcc2aa5f9542e58c60132b1730fdc96805884032a580196ca83a065b29ce81832a50b049989c02e5842015be2ef1ef01a8d4901983f6a1a010fda96805594428fa0cb899898ae729da810fb96180403ff3b35ee27d626b97dc5b056e47a86c53b0404fa00edca5043fb6a2010fdca88051ecfdceac3c5a91ef58f89d5883b714ca4132e5b75ad1620fdc868045f46b46a56c219314ec1edc210907b714824100c421304c5d482815e5064310807b7150a4127012c577015a3b67f22c10159bb67ea2c1015a2e7fb62810158b67fb228101592e7fb2281014f3a7f72281014f367fae281014e3a7f6e281014f2e7f6a281014d3a7f2a28100c87b7eea281014db6e7b22c1014cb727aa2c1014cae7b72281014b367b2e281014b327b6a281014b2e7b6a2810149b67b2a281014a2e7b2a28100bbd48b67aea28101492e772a281019cae765da8101c82e721da8101dd372bf96c1013d263fb5681013ca63fb1681013c263f71681013ba63fad681013b263f6d681013aa63f69681013bb263b56c1013bae63b56c101a8729fb56c101c9321fb56c101cfb72bb16c10138b663b16c101392e63b16c1019df69fb16c1019d6e9fb16c101be361fb16c101bdae1fb16c101bd1baea1fb16c1019b2e9bb16c1012c263b71681 0x14646b74b06f506e5ae20900dc525047e699314ec10ba6670bc0bd6a10be0bf32e1ea635018e9ef12b4ca5988cad9a01bd9f8fbc3fb2a60142406a7680c91a420b0aa0a16712ee072541cd9e5bbdab5aec4c0da0feda5409050014b8186e66923c43e6b14aa328fdc532907f71482411f2a96c53b05980258c42010b5018c9d854a4186966423b4a532163a3236600676766ea5a3a96dc5b06e5b716c117b0feda980419403f6a1010fda848041f97a419890676a16afca8432904612312bec543290403b1514196a543a041b3b6950a4166e016950b9a853a11e8be18d41819ee5ae14e812f562e060061a86c54b04ee8c355f1af5995580cf9aeea1b086c10a32929c026151010640984308054c54bfb150c241437520a041804e57eae9770ac187db54a043f6e9a01dbfec5a0405793b000ecba50403fb2d015704f0060c18ac8883fb2d2010feca48051a9abd8f49832d08424161987db42a0616e90a81ba5ec4b076ffb12815c3f6e9601017c1585ac15a41a0e8560fdca48041a803f729014e54613f5783f6a0a01781824007652105a90b84af4aed9983fb6e6010fdb968057f18b97f97e17c87cf2a188241ca8632905fca86439058ec18d9a402590d0196fdc5a042f83e58820162400a852107b6e94a4196ba54a052c026150e01463626ca4210907b108424196ba42a076ebb12c1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x5b998f82a1066a4b63fb168196d853a0404600737ba4fe2f65968818e26bd2b47630a20a10ee0a396b543a05bc14afb6d50a4152c0ea1f81a6066018990f41c167b74fb2f34de912bc2bc2c17fcf6a2060e01f4d52157f062fdae8ac5d80507f0ebec4310905bb49abb15082416b2317420a0406a40624ab6fe5654f70b96e83756e67f296fec5a045eb6bfb168112d0f96318042614c6016305edd97ec5b065b694e810fed9680406ac0984318055b01c41e45c802e5007543004db329d0ca4106e125ae9d2811a8013a4d9d5dc82250b10964318059bc18d0c5d42c1010a124e636277e51719bd441b66b35ae0c8899d59b401d0c8413655250f567e0f4017bc46f3426078079455a018a86a327a4e46b372920b0b46b7017b90941dc1e104e333f1159c18a76a227961ac9ca029cd5f8a96c54b04b19ad42c804274e133d0b96418051d1b9d4b99d508829d92614e810dba868046b880a201ef0032151c106000ec84504a0f55fe012e9aa4ff13a8207e0c45ef002f06a57f029c3cdc7b40178d3a0fe81b01b454b83360ae6a75ff07c1f6ffb2a8169c0a54e51b3017854e8187a67526c3f806a06b4b633266b0feca6804ccda91be96cc976d0ab0feb968042e990601106ac69c3d530b10b25f65fc0b5701eae5fb16c107659b8403f6e9410a1506bda9164bf014d0187466f262266 0x61a950e81072125b97c54b040063a56a8aa1f85dcfb290824116f36b3393fd96ba53a05ce5dfe18e90ac1013883fb2a2011f50dca86805fec372a5a0100dca8405b9da6bf0dca83804183613b0db96180436e58e0160ed6a590ca416362f8063eddf56f0e6e700dba84076ff2a2815ff6e94a4156997ba53a04b91ed5dafb21cca4172817e17f098310804fb9bd7b21d0a41101935fe42109060e95068126b01cf425d0860157397ba54a04067e5f35634a10075200043ede943fae1a01b87c42b0436f36eb0a03e4cb87329045cdbf05c8053e7a7060cee1f152c1b87ec4b0438c4c0395ccd5a8076e15ff848c36e59201675964a53b05695d913a53b76ffb22816af01db13ddda9e98732f52d2e933b28842412b237236a062e568bb28c8241415320a04fcb9643906592e8ec1195b006e20f73b17266ea864a53b055f1cf5cef2e594e41965ba3b052e03fb2e6010dca76805598e8006bc4750ed00cba80054b93891c03c0ea9cd428cd07a6ff6e30697ea0a50ac31cf5cedce43d72e190e41ca964390539002ea190106e2c25904201009641205af01dc1cc7b436e5060107b0fdb86807b14c82411fc417320a0652e1ce81564018b9ac1e5230e56f40e14650787bf07a0a10e606e0b70b86274b772a57100feca404e81bc5ead880be9a59aa4183f0a4201f457fd1e61a6384e83faa1a01) (cond (Nat.blt j 11) 0x17e73324fe12d20196db2a128101c8c1927064a818eb5685be1ec066e9edcfb88a419be1ed7e54f8739476560410d91e1191dfcf802c1400ba86005cb82dc8543fb25a0196b871a0725f952c17254484f836e0fecb6805eb2db150e810fb0b63108040064894e16d90f0c00ca860043fb21a011e246e7753b6063854f819b07ad3e41ff46c10bfe54209065b150e813661677a50f501bd818fd53b5b11bf066b5ea8f8419b13b30b74218054c8032e98c142d00ba76005c8519b2df952c11f21f952c10b6149906f00063dc18f45ab1ba7b24e51b94637a05350629930644257e6fe54329043725860196ca43a0772b952c1002c819818b1061848e81a4372a12010660677261a272e0a10642c192c06489db9d9801d5088100754320579c5807065bd9fc51120f64b116b0a45af743a21b043729d201018c8ec82ad6b001a6b96c54b056882a00063a46ae10e94ac14360e90018e70629818f41c6a4fe4fdcdf419774330a67f8774770529ca7e54b051c11f218e94ac16657b43a9482ef950c82412ec47c96ba73a07b29cca410018f4a8643290419357b75f6063b41960670218dbb29d0a417a007e5b7329105e900964308043950c5482c147f1260723bf013c15d05d83fb2e2015f2e1d0a416fb01cd018b9061e001d90841064fdfb4700a7543040295090100754260419694216da73e56d 0x1065e16b08e9389fec1a2806094029948c1060d8182c381872061d01a3579d8c192806484512fcb97439042590860113a0fb864a52b050a86943a5fd4fd06149bc41e0225001973065c169dcfc8d8182e5612350688c18204bd060a0a061b818706818bc4c0372a4812231bf1468c39c7dbaec5b057dcfc448dfcbfb148241135417520a040065b88c12e1fc528018210608d1f84a4187feda530907b6e94e414fa0dba768057840065a81967763762061941867447d9cd803b728c16e15fd5b757b5632ed2b700feca5048a88ac18393ac655c92c81823fec532905fa09fdfa8f47b1224373aa1a8176b0dc641805932a0e8164ca73a051edfa8feee1f14ec17a3100372e4017601f216612612b22a401824db8e53b040060a0dd6e5f14ec10608ddcc89d4b84a03fb6da01200372d801b64c53b040064e819377337321e67260fa069063edac97b96a15c14d0aa07f07f51b0182b0602d291fd4184681ef5d84032d4cc1241836060d018320f4864b53b04df1cf5ee51b0473716752a36e3a651ff419793f0b6ca74a048802d9042011200019354691f747fb9ca86a044e5e843c83e54f03fcfb1fec3fb2df94ec1fe5320904072a064c418f256f5e51f306785ef8fd48c159d746361ce14ac032e9cc13f61deec4ddb11cbc3b84d58743a52b042dd0c60100192a064b47bcfcc2d90c6011ef)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x418651701ae001e9824ae02a818fc063881accac9d19ccc9478840609018e0138061985f81a323cdb41a818be068885f25b69d28166609c6fc7450019e10785872b6062f82a01a59c4c8c780824a2cca41a05e81a20272dbeca8a04182113500a7527041a7d0628018b463d7e411096dba5a051c1940029cc8414f9575063b80073440372a0812b0062e028818d9acbf46ea59368ec100eda350659370ec100edc3104bfc9a018b6063c1e8c9c519d98c1b4b240370c9414bc2b016d4a8538001838068dffb150e4106e00ec5250403b14d41067ac18a7fec21090589d8bcfc5ed929e1ae9528126a460066fec3209052d54cc59bfb0c424117353047c96dba4a0405e0063062a41cc192567a62e5ae4f606284182f6e82611701e814b8803fb6d01086e8798fe46eccccf8c1940060959e08e81869b9dca6a047d47a005bc062959d93c8182b23d1b9418a8187d00a532105b8c18a262d060a01a29062801b818ee2381f4edba329049816c8036a18810fed86804a13d16916a585adce9500a52030652e14e8194ba53a04183c327db8ec5b04cbbb6e882417610fed94805efe5361ce81167873ba2b0405fd061c1add9a53941886a8036e58813e81aa1793b2320500065e419765ad40187606076523b23c060b938c18347fc09de06a17a4f9c186c6b31341aa0ee3b12704ccdc922a001977 0x1fec420904193f003d9fec18e46e300edba5058e80372a181061a98bcd8c186206046b73bfec4329048d818f52ec0087424065ee90e8142e3f290c4241773062d00068a01a210ef069dc3892d8029d4dc169fbd3fc37796f506ae4193a5734ed062d01dc9c0c95c255d4b9c187c2d0acc2e4771063a2152e8ac12e23763ac38894d00f062a1fc418ba6b9605e86064e819384e16ef4b9edba429041829441d5ce88428176d064a8192e87ba43a050e88428100a0628d37ec062d5ad05d4584bf839dac0d887fc19f90702fa5403b10941853ba2b052c8af81aae56a56c062ac99c187387ba42a04acc7b61ee9528196dca4a05d94ae25b550e81062ef553b0ac1854dc2b04da0ad00067dc19b00be062b1a9df8daad9281aa256106ab4015085016e40054321045a96733060d94f5afd2a41864edba219041d8900a721306192886c100a72030402619101063d418675765ae26a06084ba53a0539c0067b82d419270639c2941d9067e06333633027f0713c036e5081060b8353f53745ac5285edd3ac28ca9c1a36ebb0ac106c42c714d139000b207367b0600a233327c30182c32d1ea16006aa418ac0639818e806a9c186e1a6241dc6c21928cac1004310205ec42062f98fd0a4191e9c1fc680186e4ef31b9401a37267287aa7220075312042594c60124186d061864ba3b061d2e8ec17e9) (cond (Nat.blt j 15) 0x109fb8d06cb819290019301620619dcbc1b9a9c1bc18b867d3b1062c02b947b9587e81964101ab43c18bc27e063c1cac7c0ef403fb65012790628c4847ac1969081dd4d07b179819230019680ba54380402950c014a30975438055801832117896f1d814aa5d7b0ac10097525055a018790a10e4578198d0197d021ee94e81063e418fb2bb86ba53a049a018761b80018f7062c41aa90a325eb89cc18e5060f1c9018d9f019018ad13773e7644f40668d6f1f063e61ae90e8107300db86205b0eb76c060a8532a2653fc3f42b7389b400a019eac9c018e2134060e5c841819e418418aa66f3a306289bf42b897bf73b6b377b06bfc19a0064a818fa7f94f1703065f14dda7902bfd87ec4b04d269064ecc26b01da7fb150a410b85438043a80005432304193e06af8006ad44b41832063edbe996726818a366837c061edbd81e4193b4f412054b0629c29c03b6e1410e67337a13f3063fa5ee14e810b85318041976064816bd4a4021d4801064ac182a2ab3607ee7705b096d873a0418b62607bf23e0d9720804365d020197ba42a065ee1528129cec0062bc48c18f1064c53a8b3fb694ca4100765310419018bd6ea06099bb81b530653108041cc1af30638018e62c6b8dec5e88e180d106390981e8e5b695281001a6e7402950d0123d0054313040063d61f150a812f0069a003cbc802950841 (cond (Nat.blt j 16) 0x56a0b9819b701bec1ae71ae777129263064a01a2c3342f80edba88043e41fc19d4b8182000ba5250418790cbbc19fc066b98dcb00a74240500659cced3b04d10985e818f12e31c006c983d9fc5fad0945e418f02e2060a426a52266631370609400f506c95fa85e04226062b818ac5e20973108065cf70ac10cee8006094b997a44cc1821001a7906090025d8d8197dba3a04dc96c84c1981ff888179806ef0ee074061bc014c80c11a176a0054325041b6d2ea7f32e3067c019a267123f067a85129331543c21b04fea1a90c68106391fe65f6e928102e97b0ac1da5ec2b04fe65f694e81062fc06e506becb8836ea1201062cd7887a57815a07b0598021d0c4106780197e96a743a059992db150c8241001aac0649c18f735ac819f7063a42fc1945cdb91aa0d984f3b6e9424136d00fec55045901b3a570064dd5b81848064c55885a61f150e81007632104032e6141062b06c81976062985ff6eb952c196ba43a056d50ca942c1066d58f0006a8cd957bc192c06ccc19305bb86ba73a0418a7b87c52b048bc4c818f637e5ef37f0018eb6a600db985041a780b261ef459819340dba5480428c1b200a86418f306484d0ef0649418a37685645ec2a537c33937b125cb85209044b89f019384230058c1868064c5cc01bdaa01c018b967e3b2062c42bd57ba5c7ec196518506ad50062f4b 0x17251b907f0a01ba181b321fb065f96ffb6e952410a82ff5ec065a48aa10a942c106eef6e3952c10b842180400ba743804ca19c4ca8072e1e9063b8faa5b6a0e8117b729ca414aa1b1a83c52b055f519c8f469807321311e50698ccbcdacd28bf461b4061b1f881bb066a066ac19a706de55f0362e23a06e068bc19ed06895ac818a41af96da73a0529c0730106c9f8082fb12f0b5278064f572c186607d060d81a613690dba838047895062bc1b6006688fe09f0500a831304072d14be04b02c89d4193a5080618c1e81833068f8d987818ac183f6d5062b48f426bb23c67916d060ec067c62a063897e8d8432f65ee066168001a2a66336096dba3a04bd17b01905980729065a06f09c41936404a04060fc1d9af50ec943100a763505899ef9e90e0610689d0d8197b164069ae9cf086c101c9818eb1c036ea0810e5064b89b41932068d019261240aa1b81cbc10dc56237a1433069a018637bf5e152b57706e8c1a24066b85846ac197eb87ec2b04bb51d8187c063ec2c4eb0ff1fb819b10bdfc42109042cbaebf12c10018e67214332fe00dcba1043fc2946cc688aadec11e1b918e06990b819753be01bfc1964068c0ce0bf03f82906c84b818250750dba4380421a0060e1eb9cb81b7c636065cc8ddf9819f95b4066e4ba019770c1b650bb56c017ed4cd5c5f9419f80ba0628f697b12c1))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x146c2205efb97c52b052c0c65c82817650db931806e729ce81001b6a06d9ddf88c45f448d0b41a253d33694f02245a0776064d9ce0197906fe02ea0860142b06fe419f662f3f573952700edb91048b01aeb2c93af5e84b04ac06381e998b01bfc0ff56e09842180402a10841feca4290445fd067b030ba8438048e9a988e4027b7419b833a5f9001b6242406fc819ef36c068ac4e25f290e8106db19ec9e8d88006d801b3d2271730f9423067ec524cfd3987e92c10881bf0067b4192c43d0679d7e15e0da92a04d9df81b6b5a8279ed5432904a8d4ecd80006cf9081aa8afc8f19d2db6a0e81001b3c06ce419283ff067ddca8ff9a99f3e812f4300feda68050c0ea0fb128c0372988152000dca9004de0df8dd41ae1001b383fa6a4067d5d91cd8036a5881665081b7c066f8b4342b83a066d5c006cccfe419f11690ef3e2064881b775ee0819352af4204f46ee37c56e56c47e067ec18ae3ff001b32066c01b351683f706f9419e25ed33f12b06d809b801d0c8c1067f4025d0d010ac0688818ff3f6067b9c8419e806b925ae10e8114f8c7cae5f712c1b96c43b07b710ca410111611f51c6f95d828c2948e4196f24006cb41b2a761739063e4fc019e86fb00dc96204fb81bbc066e41ba7678066d44fd7c819e13c7cc19b300873260598ca067e8fbcdd099ee76a1a8100ba86204ee8192e 0x418e1061c418b1069801a6c47443443d13e322009a44e41b6b1d1060c86d5398f52a061c018b00628001d48081068f0fe81ab4068f8eac1a6843d06ab8021509813bd176066d419b106ead2d9290fc03fb6de013a0b7d843a0439f613b0ac11ed0019682c18301af2630688ca4e406bd418ee77e070b92c81a291f2620101bb906ed418e61f33b7085b41aab061e84cd0e1490006dec1a2224988196728182f4e306bd1df52c48fc18696e71f10c1bb81f23b6211e09e4706bc86b8029d51c137e067bc1bb3068dcfb04bcedd1f819ab001a201c980196520182d4e106bc9ded2bc8f46b0186763f6e506ab01bbe07c2e40c192d3f64764734772fa277a83c21b05b99c067b54f96891dc006dd819fe148f8196318182b4bf06bc1de52b48ec7b46a8186563d6e16e3068d002e995410ff3b21ed3b10d1cd1d09d1b92db61ce81067a95fcf98ec948c19a647900306fd88ec192a225068bd3f0023a08182306fd41d869819a842442d0f8062f42ec3d0be81c27066d0be46d018670618419e86396e1471470064a48901a2c1f4001b7206dbc1d4193e4344350689daf81a2d7605db0d96318043231065c1089d06a96b873a04394006dbc1b6c2361a2128432068a9460db93d48a50c41bff067f18d41a240721819a44202320680e5068e18cdbb589c1c23126067d8af5a9cbd589419e46bd46d) (cond (Nat.blt j 20) 0x4c68d06ab0e063a418e74a75a75613c0062e1cd01ae706b94e8818703af069aced000627fd062ddccc1a6c061ac1abe6211d89c8063dc1ab206a98183106ca8f4bab97d53b050bb714c82414ae5fb56c10c1ae306b851ec186c0eba868041a6624ebd080ea8df40757f0186606ae418b206a8418f200c5323058840310c9c1212cd0a01934071d01a6f06aac1af5060a8fb02bc6e02c17b02c92441a6d62a97b543a041aa2c43d21b0418be062f3fb48424147bb54ed2b055e94d3aff72a810018aa6a230f88006ee02579301a7647e013062a1c901b6b3e9067ac19ed060f01aaf063d8192c071b01a6700c5325041aec06ccbfb714a4100dc533053c7fb54ca4100dc875054dd4cd2f4f949bc1ab206e98efc2883b1d0e011aa00dc745056f771084241dc54329041a7246d062bc0241a77060c81aa5063b1dd01b630edb76806df614e81061f1be01b3f3bd067841920071801a3b06b841b2757456c4ee069a4efbfb694a41fed8529041aa906794ed868a1f695281063d519c18a9069b05e02f61f690a81edafc4b0400688c197426f1bb16134506c8418fa0639178018b65e67aa070e91fcec84845f41a35185f81a75066f419bb066e56c95992f874ac0985428049af617b12c1b6d853a040249ad3060d01970060e029c6dc4f418e24ec43543e1e513f067944cc02120a61b613c 0x1065d819381ab06bf53885ba976d0a81edbfc4b0400b20649de8c1abc06db0182553b4f5a86fc4b04193616a06be400b0065fc506ffbb6ff16c153697db54a041a62002b419a6073981ae1065890f88a98f81afd1211220655fa06c069a41a2a201a611c197efc5432904eea5f695281edafc5b043b6a1a017604a84adfedc2190400a7064f01af7062c01b23065a819803b6e501068ea5f614e81068899abfb710e41069807a0197d072f41ab866306906a063e41b3e06e901ab667306bba5dc4b04ea4b5e216d5370ac11d48d0c7082c1720075310804007f06cd41ae71f300c4203044dc0290c941fedc209065f690e81a53dc2b041e56ec0079067d818a206bd4193c063b9dc01aaf065c81cb206ab41abd06ccc1b7906aec2614c2013fb4bb07477b063f6e17712c1068dffb70424106af87a8ba53dc1b044b8b073301d14aa5fb69681068900069d41ba406f9418e8764069f5da81aa94aa06ae4196c072b01aa706adc1b2d06dcc1b3796edc5a065fb716815aeb8edc5a0419ed0e961080419ff068d5c92e5b086c14ff5b9fdc2109043b6e1a01521470264064f52bc18f106ad07804961ae90a81dbafc4b040069201a2506cdc187206b958a0e62e3c18fe06ae58062f81b23060e19436281b2d067803b72a60100edca4043b6e5a010eda9680436b244fc81a776343003715141)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1501abd873dc2b0460a157d06e981b247fb77b1d05d4c2817ea7f846753d003e9b06e80192f06df01b7e7f306c910f01cee30183906ec9ef40328c8c1254ba5dc3b045066ccf06ae21d370ec106e841aff00754020519d1890d94e2e8f70ac17f207a003d0192906dc1aae5d770ec106acc25d50601250c0192143e53401fa81afb0c183006ea41b75490cc1d3606ce41a68110c019b0065c90f61a95068142e001b73410c41ce3073941d34068e01b6b101a660edca88050b7728c82413202ab003b0d060e7fb714e41101aabedfca8a0418e3fca3209050bdeb800e8060d418e506cc018e767ffedc30907fb70ca41a32c30b05ea9ea0a8d0ac1b7d0fd861804bde1b71528146f542c30b069d30cac17fe00380cd0ef01a37060b40061e82fd09c1934063a0187467e065d1ec01b3b06ba41f81dd8b0606d8c1b6106cfd3ed0a018ec4775c1ae7281e9a07462a96b874a050a90ad0bc3b6506010689bf14c824194da53a052001e4206dc83101d40066c81cf206bb4196e46a23666a078069d41b29063881b3506299fe1fa81a221b43bf6a8067900070065b41b28063841b34065ec1dc1a741fc67707d67d07e06dc02301a2f0660018720b7066c01cf006bac196c46823466066806c9c4ac4b018e006ccd9d81f19f01f4192c06bec1b71061b3b6ff2ac146e76d1da945069aa5f6e9681 0x1164441be80a6401cae0d3e83ae59201060f019f67a262a13e001ce607288588f0a406f98e062bc1c260fd06b981cac06f91cb41bba00a8533041c370098642051e53dd288032a58810eca9680419a100ca862041ca3060903b721a01104b99858fc03ae59013bb0eb641804dece9c013906d841d216f46f2c87d53b042c01ba4b6c874a044cbfb6942413a87755a64a7001c2b62443246d46e004d01bb8076073f81d4606fe018a109c851d91e81b3e060b419e350dc41fc0133141bf700fedc5041d01d280648c1a17ecbe81b6a06b981afa074dd10c1bae064bc19376f936f7f75819bb06dedfcb8a05ba01af1004c019eb067c419da8c1af0001d7406ddc1bb306fbc1c41cf906ab0406fdd7f98836e590e41621066bd5873ca2b041a741055a26fa7ba7b2067b11ad1e4006aa41d7106dd01bb006fb01b81cf60edb948042981abf49da81a72074c8406a89e46a066b3729cca41dca2109055f9bd9ed9eb819e8467475001caf12806a3dd9c1d3106906ea01bac06fa01cf2061d43e0700a753304cb9bd11a54ac036e94c146c06ec81b300ab5a71211bb061a5fd43b69da01531c20b069f714e81004881909761074a41cec14674186f069a41ba806f88b101b7e3dae41ae267f29cca41fca210905199e9400ff73e074981ce900a7323040328c841601ba3064c81b7f06ef5f0678819b8) (cond (Nat.blt j 24) 0x1603b81deb071a81bfc06fe94f48801be0329221074f897f777b0779c68dce52847b41b660084321059d99b01a3811e886985d19c9cc36a10ca41543d21b054c40074b06a14075c17c8186546806fa92c2df210e8152f6ac472c84d52b07fb548241006901bf4071889073b81b2a403981d6c06897fb69524172206fac5e4bb97c43b05d941b3c06fb99b59a6a0f50ac16fcfed421904017f072cc4063b01c631340739c1b2b2f6e1cca41101dbd070f14bc606ec8bed2cee1f712c117417376c06f9419fe005f07072c01b28072e01b2a202f81c7266b47947647c137060c419b366536406cc01b64073fae1f10ec12b14aefedb759040310c941076e01c3706fa54a87b436dd0e0106eb09b8bd47b4032dd1414ac0e8766067e81bbf5a42300e40e5005d822b60b8068d41a310676650e1131005d42dc1bf9062072a41b2148e06dfc3401cbf664471130fa8643904e06cf0197906fc01a2f0650bf00263e63a068c0197a06fbc0072c85c81d66072981afe06be14d03ae5860100ecb93055e802618481065803b2a1a0100eca840403b2a081060bc1b2e00eda86041cc1b2b081f98e8298499c88b941be7700064f41a2906f98196f065b41b30ebfdc8a040168155071f01af4070a02a81861067ede9c19f947b070f01d6f06cc3b6fea2c1122636072c5ffeda539058b44884964a21b040 0x41df71be380372a00106007494b8d3cc7a01a7000eda8405eec1bacfd873290440e824aec01d0c44187dc54a041bf1007a01df1586e0196312a6c4a41d0ca01aad3018b7072804941bf20064102044961b71d281741c20b0550f082c106fb018fb06abc0125584901bd9a019264ab071bc01e2124402c419f96ab06dd81deb1b25448c1cfa06e322072801c32236060c65f714e8123697dc54a045fedc429065f710e8111eb53b04bcae41a7f06cec18fd5e2071d858d8fe1a94c6810ba2ad66200f073d01a0bf1fc5fad38801bb0fd242a819f26a406dbc1928070ac19c8bc8c25f7292817612fa069fc6077e41bee071e0192b06df8d073c81884dc5071c01c2232e13d5e727313e13f00b43250403f2914113e97db43a059c06d84941b6716406cd04f84d52f401b6241cee070981881aa717d06fa0bd81a7b0097534041c730f70c29019ec67e06da41a38068c92ec4859b84801b6597edb5a044cc4e58d44d01833135001dba181ceb7c3d41b2a0e6073ec1aec081c710708c89d22286d2a05c06a86a5e881bfb068d007f70de841d70068cf729082410719c0703075e829d8941a7d073a32e5cca41073dc6991b51e54f418f847a0a7276060d801ae0f04c1cf8063ec1c74401b740c1a617ed0679c6a59d55c16e019819e5dc87329041841b6f006b11063e41cf4073d81ce806ce81b32))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41ba506fbbb73d52c1fedc50905b432c50b04022a07d0b616c077d01e310780f9065ec1977069841bee79bcc1bbe0696872f1062c5d1a312f06fa9f161feda219044a44a95bc1ce50738c1af6078e401d50841975da2b05ab01aae06a925d370ac1338065bc25d0c2014ef06c8199c5a01a625380f50089018c021cc94106da81868071065d01be7078b07cc594637744306a981aa00ba5318044e41be22849c3fc69c02213c18058c1bc3c01a386ea06ed4197254196e0740ad077adfc031a612606f8561381fc075944841b36345dd59d3b3f14c4241241aed06bad6b998858c1a3d4660f0007fdfb8d781b660032100045801b03b41a356e706ec81e271ee065ac1e250710aa077a0031480c100ca20306887082c14e6183e003150d4187dc53a05a06ee425d0c60112f06b8c3e01c204b353e741a20b04187c56363913a068d10f439c01f6544e01901967281de0062943694c601387c17a83c7f69cca41007cc184196406edd215513506613407f33306ae01aae06ad01b6212a063881bb306ff43e21f710e814ba177172070916801ae3634001d331f17c196206ed500d31330e0068a1ae81ba506413207d33106ad8af0ae5417616a081ab2063c01870064905c81c7d1714b90708d8b81ae2633007c1e065841bb43e1cf10ac11310be06899ae01ba32b7174172072945a21cf086c1 0x5a981eb0072b4e6a73321e7009e1fe4ea81e38062075f0790406bb41a2d1e3081afd06eedaedef5edc8cc7009dd8481b7007ac01cab062881d7b7f83a91e3068b07881aec074c5f9019f200dc870041df4074b01cbe0639cfa87e4cbc1cec2741fb27573d070c1bb88c55b99cc7f47f9edc07f63a7081ea51c1d31009d0c4019e1763075e0e987801af106eddcb46fc1c2422f0e10c18711f91ed065cc1971063bd5b0c5d502810658198c050e272072b97f01c6e06594356a6625f06f6874dc2b0419721f600727006efc18ef6601e95e91ef001bee26f1819bc73e7f0078bc032d51c1078b01cb600754240418be6b167a07a901ce3072861f710a8126a67a325421c10b042d06e49a87d9c908981bfb5631f81f7006310ac01cb0075302040181cb3008073880201c73007072d80181cf1005078b80101e2f003078e00081e39001de5077888f81e2f1a00ea37e0b1075d85fd56a76a8071e8187d063d41e75072881ca0071f17bc1cf6071c819b13bb065f41bf22c182d077f81b69065bc021d5041cb97549065d7712c1fed8549041bb1fedc409043b618601fedc549054cb102c186dc53a040076ec19ef076e08d0b061cc1ca467e071d819a706fa19f419251760a7175063ac021904010ba8418042f81cea065c6a10c824197d843a04a90a941d6832bf543209041c1493b63d52c1) (cond (Nat.blt j 28) 0x1075b41ce70dcdc1c22518f41caf0879818be06cb8aa58c41cfb06fd8006907406e078d81c214d8f01cae06eec1beb0606fc076073d01a79001c0ac41ee80739419a2066901d6b301c28070cc1c355b96a15362861e4b6ca83a041b31065b41d66073e018b1fed420904a97f5084241060a44d97801825779326071d19c3aff2a281001b8ab0197d141b7d636072a01cbe065fd9f01ee3073801d66181e6c1c03715041070881a6c062d8a841cf306cbbfb550a41fdc5429041b2e6ec7ec7ae27466b7a6321622271273272001ac1eeb074b119c187d5f40018c1a01bfe075ac1df9077bdfd1f91da06e89841ce9071841afc1ff06f9018b8073ac197a065e1cac19e26ff072c59dc989b8da908d41d2b001dfa06206706ff41d6a079999801e6400dc84504037291410edc42804981d906d88f5fc1f801c3d06be07ec1ce50739c1976065d01be06fb072b5c9c19be23e6bf6736a02310749c02a2068a41e62067f41b0d072e81ea714200a841918241b7200a5435041bb1074901bef063fc010c4001061d07e17ac187c065c0027e5819eb066fedc419042fc1978063c003290841062bc1eb5065bc1cb0072b01e7e0629c18a5075c9dad5e15e55d41cf20c18ab3b3574070a08dd6b803b6e1c1071840581939064bd4fd5e8006fe01a34279078e4c7fa081afc1f707aa41ce134cec1d35 0x10c186c777061903ae5ce0107581f95cf8be402fd55200dc54304bcc1d01cdbd9cfc182107291af8b9c04c1e2c5e06f50618b7150c24100be42f01aa0077d403721cc10eda7380403b72101edfecaa042fd0cc6079ac03b6e1810c182b32c00bccb23e264071f5bb402f240ab4036e14c1060d8bb41d3300bc08079b01d2c3fa00ba73204ba88e83b6dce01b7da54a040101e7000a8543040081e715bb00ba41ea9582cd3066f019ba481a7e201b6c06db826b9062101bba72c060e8182e2342a4001e6f0a41c1c2b441de62f615998029d0d4106d881ce3002a4288b98506da41e623c1b6b069ec1de44019b74c19512fe5ab00db8730729cc424100edb8405c22e06ed01834726001e66078d8294b88c07be41cf62c1bf5063b41a7706abc19b9074981d7c3c184d77d07a882b0182f0f7068cc1ca667c00a8547041d77074a50d41932ca8420904de41d3600fc84507b63f12c12bdba5fc4b05091d9036588601071c25f610a812270b9720804894036e90c17312746ff001ecae01cc1d02066ac1ce807bbc1cec075c81e781428818255c30ed136073c869c1a7b06895e9c7bc1b7306fb4183106cd5cf01d206a83710639cfbd6c01c642735ea4a007280007a2b71160ed8738041e7406cac18f71edfca4209041b32075ac0079c8206ca418f51e712406cd41d6a001a81d41bce070a81eea)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x4182563222562a06db5ffc1cea082849b45ac1bf133154ab0db98b998d8901b73226003c41b4cd43c02068982b81c242019f407cf8c9419a27ba068a81d3116d33273a2aa4252a72ae072c8bc0af1ce58b400f03340f21c19f307cec1f3d06ea462673240c1cf4064c4ae69cf082c16795ee0c0079c83b83b43d4cc85067c4406e9ca26906fb5136a62a06e8c1b6f222001a4cc43a41922064b8ad8aa81a3000ca2130418fd7b54205ea168074b0032f0f206e881f3a079e41a7c06da0ca81df5072c5fd81ba0073d4d9dbc5ce479c1b7006df81cf100cb81eb5143729ce010eca73805dec1e76069e41cb0b6ca73a056c019fe77406df81b623267f05ab001e6a0e407ac41883a01ae54ab0098632040218c9c1078a89101e392695ed72286a542a041b7207d8819f8074c42821929cec17ab067ec8420062d41b7d27b318cc1e6a3e85000e3325741cab101e6d06db81f3c067d81d3907e065c0197207d81ea819fa07484707ae729f552c1dca7429041e98c0182a1b67ee5f7072f4a5f8003842f1a078d81cae62a6217f15fe5fc1ee066fe0e950a812bc5f506ce01da57a607cf13a41ce906dc819f6073f57bd8d98b89c800be60380c801bf906dd41ab906adc1ab507ce41d64067c41d3407907c80196b065b41f3b7a5067d41cfc00743020418b006de98b16acd071f07072fcbf052ba 0x1b96c53b04007bc8db877b8076c01daa0c18b332966efedba59041a22073dc007ab01ef312807bc049048cdb01b2730014c4041072d81fa4075fc197206c9047b5076b5ed1fbc18c037148c1dc5310905cdc795f88186e32c72b334003fc490280da08072dc1f7110506ef41afd7ec0728c1ca54720eba548041da92b263f322062d818ac00da52305cd0788cc4186b728004845071f977e9003ec49c480d901f6b101cb32770cdf18f01ba1071fdfa01baf06ed58a48d1cc6882c10748c5a019602e8003f8d881e89d48c41b79060c41e762fd073b94a81d2a06ecdf981c77071f4ab51b0007a844803f43f8d844901e5966950706880c07df0e077ec1a34068c97982e819ae7e677e068d81d3d181eab07aa41afa06ab81b7a33c073941ce3072e2db21ce810cae01827634073e8cdd8d57f99d59b5c881d26dc87429047dc033e07606edea0f486c166a326064d07c01828631073dccd18c80079f03ec3fc3e03e4cf01d09068b42d419a97e1068c41d38068bd784f1c1f77067ec02a1cc016634c506bc0dac18ec06ed99a179c1a41cb80c1cfb3383360818a83327dcd41e6c001c8ce8ac8182162e073d0cc59a02d1cf8acc00fc33907106b801981e3336cb8edb6a045b41e7633333106c001e770f30f40f206f0fa337101a280b006691ef01a2c074cca73a542a041f71067d4e269523) (cond (Nat.blt j 32) 0x41dab06bc01a3200d07cd4eb85a85943981fb737e57700ca723049f01b2c061d83b658e0106c9c183006fc4b8c1d6c066a4cc4031c80c1731c20b04a9c1ab9076e99fa1b71ce816741b00ed8648065b7152810a273500510588e982f826a72e7075881ce5069e41a77076d9dd81db06690e30a106a9c1cbb07384cacaf41f226b4075990a9acc3804d81da200207f800082ec19f5002077e403a26c1dbe2c206bb566a2074b01a37002e04e42e41f2507ca0590e844f41b3c69fa81a7229cdc197607894c7eb0778c1841825069d01a60076ed7073b01fba076d419ec07ef04bccf0187006bb81d251c1eb7181dc3b6d8e010eb63180499418a4fed5409047e81921065f4efcbd89a4f8cf8adb6a1281069997e4013407c8c4e0df07079c8223f7157e50608120739c1fb5076c01f7e1018a31f8004cc1f2213707bfcdec1ae8073fc451f941dbd6df91ffc1a3a441ce607ed01daf07df658e94ac1068bc1dee22a070061ff29f54ac11f5004c01efc13b073e04d0de04bd17e2076e81aeb068dd8381ce307ec41dac07de81ea93b063d068b4600cba7504197c1841c8073d018be3673c1cee24012e07be81cf613213937612d3df801db806ba41a3558c073841faf076a81e74065f4032e9dc1cb7310904707a94eb18e41a2900b8723043b65860196db73a07fb6dca41073b418b7360201ce7 (cond (Nat.blt j 33) 0x403fd3ed001e81837001e41cb200fe8dfc0076fc54209040074dc542090401b1132006ac2b001aa0758801b513d001c0198006f6f1001b9098006d060e400696fa001adef0006e99cd8007788025d9041001dea7ff001980258c5010068401d0c481003ec184188698f8c5f83e090dca41c7a07aec186c60bd81a7c07fb0ecc1fea066d19f81ab6069b01d3007fb82cc4b8be8efc1c7e2e496d854a0419af06cadab003e117c0f90600db88707ca41b2e072801ea5074e03b6e4601060d41a61069e419b1066b41fe5073e41e643b767e6aa76e06ca5aacae1ec01a69001f6678507a9c18ae081828069e01ab2060d0182a005e4ef83cdd071f41f2607ca01ea607f941cf73b90c1fe9070c41c210629418210eb9638041832066a81e613b467b6a776b06c99aa0ad5eb41a66005e1b06abc18607ac019177682062a81c2406ab81deb06099eacbf0183f67e073d006581766bb2fb081c2306ab41dea7aa67d060f81cf301807d8176ba2fa2ec5020c182267c06bc81e69005d05d85d573b80f50a62b87a833d2ef06aac19b5075e00541f3e176583bcedcba81fe03a75a02c1fbe481b326b66b82f8071c0a6bf7a76e206aa81c2206ff17d0bb8c881d772ad066d252e9ce8133b32f094310804031c84c10a5069fe18e886c1076c41e630ed8638040190c0811ec2ef743c20b05507082c1 0x100211034183d0040630edca680400d607f002481d400819bd0023cf9c0081bc00ca2e5369ce8100207bac009a06adc06cd741eed08281fdc1f5fe01ce40799403ce69c308067f418c183f09fdc1e640738c19f9068072070066d4188f8000a37ef06507ff40091060a40141ec01833a8007581bc020b0640095419802940699c02840096410040241c80201d801c1b40181b40141e69005079f80141e6b00606c9c0141b2800406d0040a1b00181beb005072980101d29003074c80081f2c001cc1bde06d77312136006b9930a0d01f2515d06b0626cc067e88c81eb15027bb4f6241831001a81841b0cfc1c9dc81ae50a0d5025b9dbdf150c4241a743109041d3f078983262640429062c8042833f0109cdf8013e576004f41867004f019f50079819f6006f838001bd77f010801b7d00ffffb659641))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293, v1452]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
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

end OMACombCase2


namespace OMACombCase3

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,false),(1452,false)],[(293,false)],[(602,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100900b976004007600c876004007400b87620400720b000987640400700ae009876204007500dcb560404c03aa14c101100da8510403c032a144100d00ba851040480329d54101000ca7510403802a5d5c1003f80321d54100306e0020a1003e81d402a1d5410042c01d94cc10041800c1a40081f000f306e00a875304010029d94410021000ee38021d9501003b0021d94410019402a1d1410018c02a1d0c1001900261d181001880261d10100000003c100876460400bf00875450400bd008754304000000af040372cc810000001bc100ba9320404002a1ccc1011009873404006700a953304006500a853304006300a753304006100a54350401002a1c94100000023c100a8723040000001f040261c90101800ea5220405802e9488101400a95230404802a148c101000a7523040380295094100c00a542004006a00e532504006800d532504006600c532504006400b532504006200000df040294c94101f0054327040740150c80101d00c53150406c0150c40100194035484c10018c0314854100184031484c101f00c521104074015085c101b0054212040640150840101a00732120406001cc8401016006321404050018c84810123c014c848101034014c840100e004321204030010c84010000001fc10087503040100148414100000033c10052103040000009f0400c84081 0x4372d4a010089c3fa94a01008943f694a010088c3b694a010088437294a01007fc3ae94a01007f436e94a01003fc36e54a01005a037214a010059836e14a01006f0261d0a010028025950a01004a42618ca01005e06d8261d8601006d0261d06010048c26190601006c0261cc601003fc2618c601006b0261c8601003ec26188601008c83acc8601008c02e8c8601008b82e4c8601008b02e0c8601008a8260c8601008a02dcc86010089829cc86010089025cc8601008882d8c860100880258c8601007f82d0c8601007f0250c8601007e81d0c8601007e0190c8601004b85b0261d8201005a8261d0201005a0261cc201002dc2618c20100590261c8201002cc2618820100580261c4201002bc2618420100000017c106541080401e30b321080401e10a321080401bf09321080401bd08321080401bb07321080401b906321080401b704321080400f400fdcb40400f200edcb40400f000edcb20400ee00dcba60400ec00dcb960400ea00dcb920400eb00dba940400e900dba900400e400dcb860404c036a614101100ca9850400f200ea8750400f000da8730400ee00da8710400ec00ca8750400ea00ca8730400e800ca8710400e600ba8710400e70e400a98720400c2dc0083a800819800e20bf00a98700400a900dcb620400aa00ba9620403402e6180100b00a98600402c02e5d901) (cond (Nat.blt j 3) 0x40077cba54090402abfa854090402a9ea854090402a7ca8540904037e2f9a87540904006dcba72090402f5ca872090400ebc764209040067cba510904027bea85109040279ca851090403702eba875109040367ec531090402e7a8721090400f7c76210904036dfe5210904036bfd52109040369ed52109040367fc52109040365ec52109040363dc52109040361cb521090402a10fedcb804027f0fdcb9804027d0edcb9804027e0fdba9804027c0edba9804027a2770dcba980402750edcb880402730fdcb680402710edcb6804026f0dcb9680402700eba96804026e0dba9680402690dcb8680402670dcb7680401ef0fe97680401ed0fd97680401eb0ed97680401e90dc97680401e70fb97680401e50eb97680401e30db97680402300ed876804022e0ec876804022c0dc876804022a0eb87680402280db87680402262640f987680402242620e987680402222600d9876804022023e0c987680401fe23c0b987680402230fdcb480402210edcb480401ff0dcb9480401fd0dcb8480401fb0dcb7480401f90dcb6480401fa0ba96480401ee22c09876480401f30fdcb380401f10edcb380401ef0dcb9380401ed0dcb8380401eb0dcb6380401ec0ba96380401e01fe09876380401a30dc85380401e30dcb4380401e40ba94380401f6098743804016509864380401b41f209876280401b9 (cond (Nat.blt j 4) 0x1012dbfb61d641012d3fb21d641012cbf721d641012c3b721d641012bbb6e1d641012b3f2e1d641012abb2e1d641012a108ffaa1d64101299087b6a1d64101290ffff2a1d64101288ff7b2a1d64101280fef72a1d641011f8fe45bf2ea1d64100e9fb729964100e97fae9964100e8fb6e99641006e7b6e6124100597f2e952410058fb2e95241006cf6e615241006c72e61524100debfa9d524100de3f29d524100ddbb29d524100dd3729d524100dc84d72e9d52410118bb21d524101183721d5241010fb2e1d5241010f0edfea1d5241010e8ed7aa1d5241010e0ecf6a1d5241010d8ec72a1d5241005dfb6e60e41005d7b6e60a4100487b2e90a41003ff2e9d0a41003f72e9cca4100e97aa1cca41003e72e90ca41005a72e61464100ccb729d464100cc03cf2e9d464101083721d464100ff8de7aa1d464100ff0ddf2a1d464100fe8dd6a1d5064100fc7b714c6410039f2e9c864100dbfaa1c864100db76a1c864100daf2a1c864100fcffb54864100fc7fb14864100fbff714864100fb7b7148641002dff2e94241002d7b2e94241004976e6142410048f2e61424100bb3fa9d424100babf29d424100ba3b29d424100b9b729d424100b9029f2e9d424100ed3b21d424100ecb721d424100ec32e1d424100eb8ca7ea1d424100eb0c9faa1d424100ea8c976a1d424100ea0c8f2a1d4241 0x1015fd92e94a81015f64ee94a81015ee0ee94a81015e58ee94a81013b64edd4a81015d51ee5d294ac1015cd4de1d294ac1015c659294ac1015be19294ac1015b4ca5d9294ac1015ad1c65ce94ac1015a54b61ce94ac10159e58e94ac10159618e94ac10158ccb5d8e94ac10158650e94ac1014fe10e94ac1014f5d0e94ac1013fe1e950a81014819261ca81013f98e61ca81013f10e61ca81012898e614a81012810e614a8101294bad90dd4ac100bdd8dd50a8100996e8b146c100ceddad08681015e0ce5dacc8681013a61d2946c1011ce152946c1013961ce946c10138e1ca946c100cbdda90c68100cb5da908681015aa1a8c8681015a0ca5da8c868100ac590dd46c100abd909d46c100aed8dd0868101580aad91cc8681014da1d7282c1014b54c7102c1014dd487102c1014d5487042c1012a61d2942c10129e1ca942c1014a92961d6902c1012f8cedda94c28100a9d8c5d42c100ac5885d42c100a8d8dd5028100ab589d5028100b9d85d50281010a49f58dd482810109d0dd48281009e58dd08281009a591cc828100af585cc8281009cd8dd44281009c58dc8428100cc885950281006f7fb2e9641008afb7261641008afb6e61641008a7b2e6164100fcbfb69d64100fc3fb29d64100fbbf729d64100fb3b729d64100fabb6e9d64100fa06aff2e9d64100f986a7b2e9d641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101adadb694e8101ad25b694e81010fee6314ec1016caa6314ec100fa6e9f14ec1019c6a1f14ec1019bea1f10ec1011ce9db10ec101a9ae7294e8101a92db294e8101a8a5b294e8101a82d3294e81019fa53294e81010e5d92e8ec1010ddd92d4ec1009965aea0e810098e52ea0e810098592ea0e81019c8ffe62e94e81019c25ee94e81019ba5ae94e81019b252e94e81019a992e94e81015b25ae54e81016d65ae14e81016ea5add4e810198989e1d294ec10198259294ec1018fa19294ec1018f0fe5d9294ec1017fe1e950e81018819261ce810169592614e81016a9925d4e8100db72eb94ac100ef6e6394ac1017cea1f94ac100ee6e6354ac1017bea1f54ac1017b6a1f50ac10199d4f714a81018961f694a810188e5b694a810188653694a81017fd93694a8100ea6e6314ac100cd6e9f14ac1016f6a1f14ac100cc6e9314ac100cbee8f14ac100ef5d8f14ac1016d6a1f10ac100ca6e8f10ac1017b6e7294a81017ae5f294a81017a61f294a810179edb294a81017965b294a810178e1b294a810178653294a81016fd93294a81016f6cf294a81016ee4f294a81014be4f1d4a8100bc6eb150a8100dc5d92e8ac100df5d8ed4ac1005f65aea0a81005ee52ea0a81005e64eea0a81016ae5ee94a81016a61ee94a810169e5ae94a81016961ae94a810168e52e94a810168612e94a81 (cond (Nat.blt j 7) 0x1015e72e7aa2c1015dee7b72281015c767b2e281015cee7b6a281015b767b2a281015bee7b2a28100eb55a767aea28101dbd5aee772e281015a6e772a28101d92e761da81013ceeb29da8101d82e721da81013bf2ebf96c1014fee63f96c101ca329ff96c101fe1dcea1ff96c101c9329ff56c101c8ba9ff16c101c8369ff16c101bfae9ff16c101fb9da6a1ff16c10149e63f71681014b6e63b56c101bdb29fb56c101f9b61fb56c101f9321fb56c101f8ae1fb56c101f81ceea1fb56c1013f7663b16c1013fee63b16c101ba369fb16c101b9b29fb16c101b92e9fb16c101ed361fb16c101ecb21fb16c101ec2e1fb16c101eb9ca6a1fb16c1013a663b7168101eaa1fb71681013aee63716c101ad2e9f716c101e92e1f716c101e89bf6a1f716c101acae1b716c101386e63296c101a9d1b6e9b296c1011af2ebd52c101bcea1fd52c10119f2eb952c1012cf663952c101bb6a1f952c1012b663b69281012c6e63712c101db21d7712c1012b6e63552c101b8ea1f552c101ab65b72d2810128e6371528101286636d528101aeea1f292c101cfa1d7292c1011fee63152c1017caa63152c1010a6e9f152c101ac6a1f152c101096e9b152c101cca1d6e92c101cc21d6d52c100ac65aea1281011be62e9d28100fef2eb94ec10119f66394ec1011a6e6354ec1019ae5b72ce8101ae2df694e81 0x15f16af0bb061627550fc037295c1524b97c53b047fdbfdbe4da5cc5076a723721b96c53b048b2db21ce81b6ca73a04183b7295241edca5090519bb69cc24173a540a049a9ce950a810fdc83805b06b722b97c54b04dad9e4cd58e54210905086942c1dcae54b060f290a8100d80cf2e729da810fb96380407f44630a75f30fda86805a6d2c930fdc528043f715201b97dc5b04584025d4d0100975440425d50a01097543805b94cbc43350fda76804499683b150ca41730010e1d8c3f6a5a0107b72c6e557dc542109065ae1ce811210974218043ee592010fda74804bf32a590e4163f6e733100032a18c147f52d4bd56a1b14ec167a010d55e403b729410feda88043f729e010fdca88043f72a60152447612c7614e64b63fe26c1b40fdc848043f721a0167e6aa300218c8016fa4085d502810ba864807b7150241864c53b045c45b5add9a610f14ac1421750b042ea10e01098421806a1314ac10108d2e4cae18f14ac1edc5429042ea18e01a86c54b06a1b14ac16266703243786ed016ef727fa2c1016dfb67f22c1016d7b67ea2c1016d7727ea2c1016d6e7fb6281016bf67fb2281016c6e7fb2281016bee7f72281016a767fae28101697a7f6e2810169767f2e2810169ee7faa28101696e7f6a281015ff67f2a28100f87b7eea281015ff6e7b22c1015ef727aa2c1015ef6e7aa2c1)) (cond (Nat.blt j 9) 0x548d84fb16906d34c009863204fc8ada5b2a0e817f07a70ab0acdcaea5b0403729541dcaed5b058ea5a950e8139694192c327edc5439058d0a8028c1cc192977a12e130c86e53b041a13ac18650a358fa771f94ec10c732080404fc4f013e06200ca960043f724e014b863e77e3ea0ab402b04a9155600b963405395dbe4f21ca81372370edc75090771fa96c1edca519051ac03fa95414280b93108051fe4f1c8681626dc7e52b0406f8061dd2b93c003b728414e563363f6af6bf6fb00eda570403b295c15001d8c8413bc3b600ca760041f43f71da01edc732904031d4c010fdc538055ecb0b96308042e58c6016bf0780fd0f55b55635274b143b3ebb4c873a042d0c42014210b9643804e9037a346eb3c872a055a405b00dbf8f0b80b6421804037e1e842006b00ef658f14ac146e0fdc9680404784b65fe62a7a573e73c5f25f62687ce06394b801c0180186e5b54ec122f733412832a50b04029cc9c10b5721a50b047d9c9090ee0e62ba4a25ea684d94a10f02e5902012b176100b643406db6a1281b6c874a07aa10ca411bbb6c843a05dedc8429042a405fe23c552aadb2a0e8122372700a832506086942c100a832307b728ca413e0e950a814665ec62e06c00fb96406e5f54ec149926086817250fb641804dbad9328ec1b6ca74a04672e46e37835a98d88194f4114804777a25e5 (cond (Nat.blt j 10) 0x5788eca7e54b052cc19a283ba72a07f9508241ec5421905e808b2e1f152c12836e1ca0100192e567061d12adeb4186c4770dca76805f91eab29d086410075430061ae9d281183fb2a2015bb29c864146f717176ff2a2814888bf950ca41015e18a910fdb9380419a4ee1ca8156a015e4186847f7a10642108041d0842010942108050f10e90e10a002ea18812c2590c20177aedba519055bd0dc842814a81e52e1ca8171584057000dba840436ea1a01190f80dbfecaa055a0372a1a0143b0dc86380436e18e01c86e54b076ffb228101ad003b2e94152b56193ba72a046f1ce836e50e01cb9e54b040062b418e46a56a712d53964b009863605f99ef10c861be0f452e520133130718d96a03f6a0e010fe46713da83c52b04888021509410f61ef67b098543804182b0fc00182c061ec36e58e0100b963204417f0bb0fdb638054b9406b0018286a167d6a929d941b07061dcd0fdb868056896814f93b05f02e1ec90e0183d2264818237ba5344f60696706742e60ac0fdb648041962065903b42f6d9314ec10b5b6ca84a042b9f87a9d0ca410a41327380a50a723e1640e10a612e002db2e58ca412f6064fdff76ebb16c166d019d1ffc03fb298152300fdca2045c05c93b01d03f6e5a012bd0bf0b02d287b714c2410018750f566f67b66d0fedb68043fb6e2010fedb98042a003f72901527 0x10064326054a01882c84a1eb82d6e1314ac10db8438040425423061e436e59201574069a73c52b040eca7419042a148d08c18b9001870069c9d060f81a7471898a89ed838001d90441061c401d08401061c93a8fe818784ee1ed062d06da5ee1528197ba54a05df0a9967a800fdb94048f76e3f96c129ee8006d5fb06e0dca848053e037210e01733060d428803b2954173e068bc372a0e017b15e1c84210904188021d09810ba7418047062888064f1dc9de0dfae1f14ac1061ddec42d41fb21f90ac1c87e54b07f90842411a7ca5fe4b045c804e807362c06c4fe1a500eec193b6e942414ee1a41a300a4325076eb952c1300060941a3b068e425908601eca5419040315094196ba74a06e5b152c14e40fecb9805fc52b54bc6c0183997dca4a052ea1a950e81eca432904186e96ba43a065ae9ce816342ee73a421a061a908681e54320904182f062852bd5b4076e062bc80872108055bc01c840810972108041875061ed1a52bce0b10754b95bb0740fdb948042d018fc0660074211056008741404c9005bb0628820670710600178018a74ac00ba760056061fbb6e8ca41061fc18a100edba5056bc0372a181578062a52991f0186c7d247853c2c3f6dda016c02ea4c0146c47207193b742a07b6e952410a4edb7519069cb146c193a542a054efb71442411edf7152810019620615a8272)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x40076060b819fa060d9fb01b265a606a9419363418c03ae59010eb9638056d81b2a064f03ad8860146722d108cb72950241fdca54904aa9bd5bcc41807e6069a839d212eca7d54b0470eb872806db29ca81ebfdc8a047f7f7294241001a2e7f22f86ecc87d54b04a8bfb5502412b7215024133f3006aa06ae43b714e0106bd55d41a7406495eed6a418ad066e1dfdbc5a9c5b19cc9f803b729010edca98043aea0e017a40eda83806a5314ac120a84627e06390ee8fb355084241fdc540907fb15024109854280483622400074212049e94f81a36019f41a31278062f49d89dc3b7212010b942180599ee7b21281ebfdcaa043fae5a0100187f00c864505ee85bd992db721281b9dc86a046e06d55c00d9ec84a04ad03650860112f94ba72a040a64c52b0592e9ca81dbeca6a0436d90e010182c01d0c841755bc18710e97e50ba743805d0f14ac13b9067f4187b0678c19a900a8645054b0653c2be0edca8804c118d76fb2a28162072823e07596b874a044a84e54c4b02a1b1d2c15270ba7428044ec3b6e5a01fedc759041e41ca1b71d2810638c1b94b48dc3b618e016feedfca8a0407f02dca0a234236000372a101601ab9061b02e7b29442416fb2312330c776d2321394ac10f00018bb069fd59d8c4193a0dca9680530ea2ac2d59019ee060e88c090dca74804adc9c5ed4506384183b 0x5ef9fa9c99ba01b3637e09821080454a33322bf150864143642a00fc85504e9cdcd1edafc5b04cf81dc1cc01fe06999c84de49d1ee5b8c1a646b9005420704bac1fc1bae63c277064c81976064f06d07a96c74b06a5b152c1fc7421904cabfb150a4100fc875050b5084dfcdacfd491ccdc1b001f7068fdbe8dc89b5ec9af1ca9cb8b940372a4810c3fb6a60133a49c99520fe0928007663326e0f0edfca9a0419e5b69d28196dc74a05b90390de1f81098000feda404cd0c7203ecf6a0a813f1a82c51b07fb1442410003fb704137b375fedca59048c1b8b72bf96c100feca504cb18dbf95086416f52b0365363b3ca42a043fb6ce010dc963807fa908641b3d872a065b29d281d87ea4b05d0a946c1064dc0061a8186c06dbbfb29524109cecfc57f41835065e41b24279065dd7849ec753106c06594000edca60419e60b5068cc186f00eda82043b6a1a0100eca860418a01cab4aa8183008bcc0068bc186b0ab59b064fc3d418a3ebfca8a05fca5fd4b0721f50ac1fd4210904073272a7280a6061f966c0060b4183d062f4183f069fc9bee721ce8122a065b0193c5e600eb93404c2ef0ed96380445ee00a754105f95cad9d4ccc9feda549053d80069b81b3b5e922406ba8906196da54a04fe0cc3fb694241edaf54b04029d40c126f63996da42a042e58860101bf8f89793d5084241) (cond (Nat.blt j 14) 0x100fec550418e3062fc47a10eda96d52b041ec026e14ffc187d068b41a9abc1b0da8e853bc19e7001af27a626d068b19e088c1ab77703e81ccecec89b863fe26706888e8834702018382693a3b4da83a04e801a2d37e6ab12f0019a22e26e8666281a2667006680720ba01a2c6686aa2e50019a106cb8ab49acce0b849a89068959bc197f00edca305e80285d88cad33ae0e46e66fa6642b249bf039870a3063778062e0fa0f983b6d8e010fedb4804294a2ed067c361f94ac1b6d874a06d361ce812e106895985a8caf80065e8c95cf01edde8025d8c41067f599c19773ab23b07b062c6a5b94ac1241fe5b2a0a81c96e52b065b29ca812ef38b9019e7c87e52b064f2086810dc87380772394ac100ed8b768001a601fa6776352b2001afb2373e827e00a751304be1cbc1b819f5499dcc90ab018e5065adac42e590a0138df88b81b81c2a5b952c12fe301a306fb6a31c032e4dc10fecb38043fb24e013b2c96e54b05cfc1bb73faa68100196300a96450650a946c1b3c942a07727952c12a506816b06b0668c1b4006bb429019e82f26bc33c0a60668840a706736c001aec2283b92ea0a30600aa3b30679c4669062ecafe5b05cd8188e98e90bc41901941b2314bc1aea5b290a810a3001ae900a754305e94b94ed402796ea6be2f10a522306ed19889f41ab206ae019ff06d8c7641a6b (cond (Nat.blt j 15) 0x41a781443ec068c84a836ec6fa12f060e1180006df04cc18e513143f004e41a7613512e3f812b0018bb060b52a4fa5bdcb068bc58c006d904dd14381803729441064c419e132a069cc1ab077b08cbc182b11bd40061e1c890ebfb6946410019a63419be06ab41b6013343400dc855041c616ef32a2acf2a0a813257762af460064b3721c864100dc8730418644a006f81eb9dcbfb550a41fed5109042a803b66141dca5109044daa0b546c10fc068850bc3addec2dc0066f01a66060a1ef9ba04eb715086410ac00dcca941a646b0066e8285b99c23b43606bbc18b47ba103fb2a6013ed4a9081aac06d6e32362fe0aa01cd818fa120340370066dc406ee0206b063c4ba933f54ab00192806cf512a1610c9ed0183c06981ab08dc1f5b889f8bddcd819b6101b36070c9bf1406d1425220a7067e819e00ae23800ec054af27e00192606cec1b343c5ec9fd6430068f9aa88d41edb809f0bd5cd048419b400cba57056ec4069e9d941f419c18650a1453fc032d4dc13ad00c5435052ac9e807ae062a83f419b072e0f86c642276e103be5b69ca815e5ca72109041ec1a22063b97b803b90a6461a96c52b0418ec01e9d2ac03b6a58106193fb7142410e85e996dc72a0419fc721c50b040272271068c19f0822706aeddd0fb0a42206280cfcba019a63b62c2b81b6d11bb9a1d9b1c911d11881b64 0x403729c417fb06cd01c70b94c53b043b6e52014bd066bc1b3400fecb4041828192d947fc06491c91ee03b21920106abee1b14ac10eb8648045b86b138f21b54ac1065c80060e41979071a01cba068d41abf064bc1837a84c53b05ec901b20eba848041aa9a63c52b06a5314ec1060e46f50e02e98c6010eda94805ffff7144241433a9dc86a0618f146c100182f065cc1977065fc1a372bc6f5cb8642905ec802ea19010eba86806e72a1a810ba64380418281a30edca68044e46f14941969062f4037148c106bbcadc6c07062d83fae1a014e54e32aeb9ea86a043fae4e01001a220aa06a99bc01a2006de85b4d88bb019fe067067a0196846e71850d7680b46e606591df85a01d45f8182228236337506ab0da1ca9ba0d94006dbc19bf3617676e506ef4ffc5b13067fc2cddf459cbac19fd3607a52e4069fde4bd7ebfed520904180a13d069c850707bc470a84d52b06a0f54ac12eeb4ca83a04d8c1aa76e372536000daf69c8424113dc8eda7a040066e4591e067dc1b714654c40ab064ec193f3cb77513f06c1757f946d3b01419ab42b1877b7feca509042901932367c87d52b041a690019b606db8585b46240eb41a7e071c1bf8ce5946a1c03b261410669d09c3b258e01060d3b2bf56c17b1feca519043f1bf3f55086410fd167068cc0067c04ed5064d81b6843c286081e01a746be))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1dbea86a0419b0067983fb61a0126f0db6318041832060c190e146c15a10d9621804250c420194d873a0767aa1a810fed94804056106cdde8c3b6d4a01195d2e769da810713aa17800dba5105b919d81b387b406ad83b590e01773edfa86a04006aa569c1b3177d13106cb5e4f91bb537a73dc2b05dc01ab27b0581b3484ba73a0652e9ce810edb84804181695d06d016881cee00b5425041cb6072b01b2b777964b53b04bb96dc4b041b31115ac36e9da012b600dba5304dcdde4df01aa716a7631b17e577106bbc0062815f01b267720754f445dc06ed5e01aee96db54a043b6ea2017e2edbfc5b0418ed46b173561001ce40728c1e41b2276e06dbc19e4067a04cb96429065ae952812af3232ad066e95c8e2c0070841a77069a41be506db019e50760ff06bedd941aff76b06fd403299441009764104026191812a743b472738069f01a1df00210c90106d901aff300371954100dc75504dcc3b714a0156e56a566b9edc6a0501ea066b46843ae9da0194e873a0419a3065d43b69da014fa734baedc5a043a50820106af9bf9bf054baff6a28100186a073a419c19b24e806bc1cf0ff819ae07e066a81c796ac2c92803721c410608c18311c3fae5201b9ed86a052d41ddf841ab90d1a91a018a18f54ac15240668004b76d3eea1b54ac10630019a706ba5cd419ab3f70668da943b71da01 (cond (Nat.blt j 18) 0x106ae8e95d074ddda8cecbf2e771da816615235c298b0064320042c81bb007e07f681aee06bb03a0da6e5b14ac1181d035263bb524067ec1921061fcee81c018efd9ec86a0407f37e93ba0819f9526061f41b75015c819e6062f8187c06dd039c190e94ef169b21b94ac1068dc0fedba5905e00fedc50418f80678018ba0f42bb061e1f901801b707ae00d00ba766041d6432f06e89fb8de418220f31c3b6dda013f600edb9404db88d42dd0860130632a2b064dc52a04aaceb81b018f2edfca6a04006df1fa06075074f8ca58c13c8dcc1cfd14c9c1f5998932a3230d96308069d314ac1842a50b041879001afa7b83a8063b9cb8a901b621610018f1074e4c901d2006ddc19b9062dc18b55e9061ace90e881b637e10b686dc52a054f0ad48afb7f2e28196dc54a05d2ff94dc53a05ecc1b7706bd5fcc006ba81a3a070e018ec5e8136068b81c41d340e917206db81d2e068a01a2a00c542107b708424100fca5504ba8037109410630732f94e41819b05e05b0576064e8186206b37b53c06ce9eb81af07ee06dc8406c52886db52a043b619201012cd45a994da73a04006b856cd6fc5a41b657af06da5ed41893edbfcab054a0ed1dc1de1df867a806ba9fa01b6c6aa32500db942050531066dc183b06cccc771d9ea76a0436e19201569dbfea8a040062f56b41d3e4b30eca86804036a1881 0x5098186006ef818b4060c81f41d2a32e3a456c065801936064c8cdd6f0aac02a108c196dba4a05eb007a956a06ef4bbc006889eb8183e0719c1994817a91e0192c064e9790be55a80072dc1ab906da41b75073d8196b007642104182c06dc01b66060b87c01bec06fc06d01aac7ec06ba01a20b73c52b04598183b42a06f9519190718019294f2064ac196f4fd2ab06cbc1aaf269069ff72b94ac140fd01ae4341bf2061b8186013f09643180699394ac1431750b04258c4201181bb44b164ca72a0437190e01dcea86a0773fa9a81064d80064fcfac1abb074d0d95d952dc1af50a6db8e52b04bd18ee086814be06cdc0060a02d652e1ce8116e1f28ac14a706ea80072941b37073909ec1bbf060ac6fc1bbb3fa060a5ffc1ba706d8418b1060fc260c420106f882c4c00a732506e329da814a306cba0edc8681cb7e52b076df94ac157f94db73a042840070c0890192942c0679c18233ae37c3251d3e818217f733306ce52a8183777106eec20aa1019f906e8c18ab001af000b984704dc81bc1af7341f8094b863a042983c818f3063bd5e6536e8e8107b00192b7fd3a8070f10983fd4b0ef8f854a818ed068841927767062941b7b17a96ba72a041d420a306ed0183012164036c0693be078063cc6001b26069d8192806eb85c81a6a7aa0ad075c0495fe86b81baa071f81ca40b6160428)) (cond (Nat.blt j 20) 0x50fd0f118c44b06ac6a842d466b9da86a041a31068f51b4e43f06184d81aa50803b6e1a013ed4a02aa0019ad074e0d436071f018b306ed4187343906ca50dc186f06ecc1ba9061c50e90f036590e010096430050d81c72130077d41a2f1a8070c41d270698418219314ac10728d1a037250e01060bee5314ac106df8643e2a74b64a323a062f87076890be5321ca813fa26d065ec1977b82c51b04ef2536e0a81065bc3b650e010a1001a3906895efd0dd44281075f0fd49a09f4006bbc1ced06dfc19a1126077ac1a2517e2270708c186d070d41c27061cd1881bfd1eb073f41ae3076c81e81a3758b2a03640a41f53fe064f4031d40c1a73c50b0483b00c19795687bb46217343206fbc2f87d45859371ca8173c070a018a41750f23310a80018f706fbc186f3fa43337f061b4186306fac1ba5063d418a30660709c5072c019617b783a721a047ca1b71ca810b60ad0658c580036e1cc10bc003e03c81b3f13b07a001bfe0f56e807098c42e5e8061a0acc1be626f062f0cc8183a06df8006dd41ae5073cc1bfd1740778419fb0fc070301c7027cedc5419041a2c1e006ae01dbe1fc06fe0186206f891c4c0713a76e63ab061b01abc1c19364ff27627e06ab0186e00e5425041b7b060dc18b906f8d2863b52b04c5d0828106bbc284fb42e10860106ca36e3952c101b80406fd818623ed (cond (Nat.blt j 21) 0x419c1e6e063f01c7c4f62601f3075b08b81ba81d2b018e6072b00190c0810668c1bfda864219059b01cbb063981dfb191b4aecfd44b0248b3b1072b01baa077ac18a0069f13985cc0743c10b0550b042c106fdc1977062cc006ec01cb76ec079a018f606fe01c76063881a72068e019ea064c818f8077df2d5086414018bf5f10729550b146c14672b5065e8197c00c5103041a7b07294400db985044f9ba9b99ac19e03ae18e014726391a11e701ae9b981ced2062bd6ae105a52f05c418a286ba54a05146f00db93205281812b129672001ae96af93da72a058e96005a44921b6d52811633a9672624001b2f4be41aec187b4a0174177163fedc10904aae9cb706c11740019e0070981c66068a018e8079901f5af01d24062c91cd22f0101a6e007621104196d4214230962108043a8186807099fc1c990dca952c0a9d2e40066f5ae448cf470469077901a3f063fc19b7072901e350638c1be524ff03f019a71250c1be37254362a46ad6a74af0fea86804b1636663040fd0019bb46e0728919dadcd1c3e9acc4856f018e106f8c01d0c941062c8fb836590a0109642080509d44281141df71a893dc52a042cc6003b6e4e011d0edab80066cd1981c7a3f20f22af0fb6a367d12193d872a043fb64e010019b01ad070d818a206eb10071fd0e50e90ec18b6061d0187206ee0643d06ed81876 0x4f07390193053e4bb0af07ad81964071993fc1cba6b63fa4f4460064b802a190c1194e0506595881e9c41bc0dba638041b247a263663a742a040076981ce053a4f0064a90f0b0ab4fb072d9cc85200064ac1a73069bc6e04001eb0064f81c603fe06f98ff595fb065801b3876a067a3fb710241072a419a316800fcc1bec4ee08193e5b1069d92941c2e063c00078f17e2eb7152810c0114cc2901eab072e50f90d0fa81b71001eaa064e01c3a06a510fc1c2a5e283ba42a04006df81d7c072d819225304ad076989a01be20a107aa019360a6070e08b53c41cac27a073dc185aa13990c81920741ce6066f95078dda44fd43f618e0148966d3f50fd96380458402590901070111b019e967d3ea07d4e500fdb84045064fdba5190430018fa0738018fc071886a52ec1aa6067c0c066d99d81b3207a862a51b064f618a81012f418f7079fc192d070bc83ec00d8632041cbc066d13073b418f84a36aa28ca138461a54b7067a881386720fecb88041d43fb58e0106f93d642a075bb1528106ad00073a19e41cb7066be1b7152813e50dbe10fd1dc19bc06fe0ef6e1b152c14b7001b6a4f906b6f63e44bbfca7219040075a01ca2063b92f41c78064915dc1aa0068d81a32068c01cbc1ad17b47d66c141a418b44b9ba5ec4b069cb106c1fec4109040467137062c01a11001b65075cc031d51c1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14e03b40fa069d12f869c3c8006fdc032e9cc1141c2607c8019ae072c14fd5821b29d2811723b14f51c86f393db72a043d80078c0cdc1d2b065dc02e9d881070881d6b0787f44b8842a51b04eb64ee10a81073893c04cb2df952c1db7e54b041c36b87ca4b041bfb6eb12c3ba074d65b6dca81068b01a2ab72c51b053c000789db0ed27907488196e077e1e1419a436006df0031d50c1068ac1ced098bd3e01be3623001e25065b01ab41f933e06ac81ab06f2436530fedc5490419695744364e8531064a4007791706ee01cfe0e968196a539073d01df4079fcae8fd8ef989ca0fca768043f2a1a010fca8380419651957bb3e34eb1f46ed431155c0ba50efb73d52c10f5421c50b050e019ed86dc42a041ce4010b92814a4180007ba19a93b81b3806cd909c0077e81ef00e026c073d41961fca51090426683783b006cc10f1888f801bb4001bbb071ac1df80be5fc3b32f3073bcc06eb41cf32b706ebc18ef06fac4941ee526a064fc2d01cad00b7430041e22778071b8d6204e90759c1bb406ec8dad7d772bd52c15663ad5fb00cba410419e463ba42a041cbb0718e1b290a81b6ca42a0436d88601dbea76a046b3a9fd52c1064d373faa2814fa001dae0b3073a01934523072f95892fd311190506c901a7663c065aa0e9d0a813a7ca7f54b04006cd41aa76390659c1c7f6227a7001daa 0x1076c41ce0065c81de54fe06d981ab0064901a7652007b854f41aa607b91ce8ec109402a084c13e0067cd2b17904e41aab93dba2a040067b4182f07a841ced1655740984308041836066f00072941ae5077d81dac07cf419eb073b4b4fa0e713a5725762819b52ba57b06d9c182d0689c1d77073ac4b801d08041069a01be808196c2d5ac5881b782bd070a11b0b8caf9e80006b8c19b35792b81c1db60709c4c1cf41aab085101aaf77d46b2e22bf27e27d001ae2066c8adf7218ca416e072b06dd4af51a400edc86806e7b21a8106aa8ae91980074954841ab706ecc5c81aab6bb12a0f65391fc06a9c4b46e80071f01abc00cb985042f41da26bc5736bd73347706dc6e4f14ac11274f9477069d8007812a2fb07bfc9781d7c076801f31066fc1ce12b6074fc1ab7069e41a7700dca73041b32072b01c28070801bfc069c819fa0ba4ed2ae0ac066a03ec1d6e0ee06990bdc2c2cf218a8193b862a043fed541904b8ddadcf5c9cfa0ac40a86d54b0721b552c17204232ae001bff072ec1dfd581d7807012207ca419b72ae074dc19a32fb29cb59954b8e2a8076b01ca706fe41bf75bf070bd90a946c1079d95b41b663af6383b000cb523056a9484bc4ec5980b009762104026189814ef3730678c1d6553472a510a04032e1c41069ed3f81a793c31386aa0709d4944981a7f073ae4f6e0a81) (cond (Nat.blt j 25) 0x57b01a26b9ca74a040067e81ca6068b81a2a06c98196807db81c6c071a898c18227ec963dc2b053b43fb65a01269001e75458981df8077d81a2f0689c1a2b067dc19f9074c41e670728c26297ff5bf072d53ac196506edd5a15ac1bbb066cd7ec0079d01d6e077d50625068a819f6079981c7e06ce18e150a8106dfc1abb068941efc077d81a2d074bc1df2067c419f706ef5c9d9b59b8193f0658c186900dc96404fb16f18e610a8177f7294641423edca219041a391655650b6210806e5f28ac10db9738041ab65f900dcb600445a85a9b64c52b0419e00b64308041d235ac0190a146c107900b6424057a0007a901e75075fc19eb0b807e077801a4206884ef41b6106ccc1fc1b3106cbc1b2d7714b52787691220a15f4001ea206807d076fc2dc5a41f702f5075f819ea079d001d509413397d3077c81ced070fc19af065fd15ad0679c1dad06a94407ab4183d2765b456800a7215055a4706a897c4029d44415a3001dbb073a81f6c067e81cfc0b8060fa4ee98a81075e419e3076a44801c3b065ecd06ea419ab077b81d33073e55c52b4a0e713600a6213048097b41ab45a05720ea740078881abf5a8066a52d3fb7146411f21f34b4862c51b0698b146c106aa92cd9b8eca6a0403b6e181001da1066f49a95f01b6706ac41aaf0ed069ddcdd4f819f5104ed2b87f52bd2c00070c81ba0 (cond (Nat.blt j 26) 0x147f728072e99e4197a543d52b041ebb062cc7431a50b05fb6ca43a05cb8007c941d3c1b1069a01dfe737077e81f30069c819240649818e4070881cacedc4329041877061d5cd403b21541062a81ee4074901d227aa0984318049fdf9ffb10ca415018f4da5ec4b04197100196807788e099c59bcd43907ac81c324137ee062f81c74498ec00659c1de1351d025374387ed3c18bd071cddb11061ad8e80077801ce007c738103b61ce011fa00edb840404700658c907c9c1a41e61f729281ca43109056a4313c062d4f8d6a8032940c1300064cc1eab0f5261f714a8166e06ae2e97712c113500193c076d801d0c481301ded06166466242c07a96db61ce81317540a040215014115dc81cee0def819a2062b81ca6c54310905bfdc8c01c1de806c91bb5badcc6942c100182cd87e54b041c71e54310904ea2db150e81001eaa072b01d68073e8ea16072801998ed9d40258c8c1068ec1a3f068ac1a2d963b52b041a2807cc41af0074a81cb2076a0193806db01bfa581fb8441e615f200ca962058ec1afb63c6e443a00dc96205a881bf073a071d1ac81aac450e82841972061f0de01c70639821a0553bb421850b04606bb98c6d8f54ac10b6310804207ba819f82641e4001d3b3b81f10b64318040065ac1de1072fc36e4c601b97c52b05afcc65c82816f506431080419f1439821a041d34 0x440a0fc28207b45d0066f56e5ec41da10b9720804186497da42a04f0018f0075801ffb7b77b97b097da54a052f01861075f5eb57b96d76ebf16c196b843a058ae90f706c106597eda4a05fac1d6fb84dc2b041824001f63581d7f4ec074e43943d4500da8410490a0b81d2c074a0c8c18e81b93247c8068c0307fcdebeeb6952816284b44fb00036e90c10a0c49fc42109041dfe066bbb6bf12c1ebafc4b04183456f001d31060f59ed6ad69d8881d73066adea0a001d30068801a22060f19e80372a0816205a5066a435291bb63d52c1075c0036106aec64fe075bc03b6a10101f9cb98186f060dc1cfb067ec07a15241ab16b43287dc42a045ac006ada1f150a810711631a507006c9c007db81ab0066b01d260b207cc01941aa6078f0025d0d01681d656b42e0065f52e3fb721641074f0ce01d6a5ef4900a0c8180d0da4318042e90c60106bb8347ffeda429053d81cf10c19f106cfd9ac1e735f200282e36707afc5067c01a419f266a4285f1079c81b3ef543209050cb142c113f0dc431804007fc81cf02e7062b25f715281ba4dc2b052fb150c82415ea06cdc1e6b0290f14ac107fb41ce72e2474a43dc2b0418b801b1a5ee90e81001a73078a419a187c543a05c12e17097dc53a041aef00183d50c42411701303f797dc43a050c7142c1001f34069d818c1e2407807bd857f86a1729))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x402614d01001fe90096534040078fc01d90c41001f7900a972704007dd402550941001fbe008542004007f8c58c007f8801d50801001e7c278004f41d6706ccc1eb9070c58d83561eca5409041829071e01c6a061f1eec4001fbe07edd3dc02a150c17ad0609d6cdea16c81bea0fecb680400a2c57e8287e06d901ffb07ab0287c631075b8283f0042105044dc19f5067aded0377c10be7b15082416697a9071a01d260608c00739d0d198c007edc19e80a1e15b9de418262f61ec667065c80133074f4025c84810c19f07ee630061d81ce4070d9ee81b2496ba42a05ee01931001c280709028a007da01d7e076918b81dbe6ba1018a06fe62653442f06c89ee15b837290a01ecaf54b0407ae7ad5257b506bfc1d3b56b068ac6ec186bb9ca42a0436e486010365fb16c1061c41c69065a5ef9f900070c86f41b28566018cc1f3d1274fe009643405da1ad17b17c0007e9c4953f018755bf637083d41d6907dcc1981daf6c19e37449dacd7f1f076841fb906afc19ef067cdf881ea963406bcc1901cc3bc283f074f41d3906daccd01bc8f0a003d0287d1244fb061d16f819e2074917ec2fc286c0a1d8287417a843a51b057fcb0620063102041eb8398d18a3290842410aab8dca4a041da60a7001fab06bb41ab90758c1c3f068cc1cfb068ec193f064d42839074dc1d3306d94cb818f3236 (cond (Nat.blt j 29) 0x4aa90d43bc1bbe2ac7a50028ae381ea329fa3b6e15241074079e01f261c1f20301d30064c01dec06ac81a7e06fb81e62060d01fb9cb97549041b330e9219750a0486550281070f6e57292c1fdca409040187079f01e828a70a0f07b96a7b721524106aac1e777bb441d2177f5f1004074981d2c0783e7edcfa8b041e750688ffb72924107bd8193a1ea5ee381aa8002079ddd0a90a4a41d290750677301e95a47bc0e66a307cc418a50a4b41bad001cfa077801d01d20068b01a2e07ae01e3c06c06a00cb541046065073a46dc5071bc99cfc4a07cc41e6d00ca403041c2a86ba72a05c86902c117107cb0006f07acc20739c1927064c41d21062a5ed831b2001a7c06dd01f36002842921073cc1b5f7281e11b196dba3a050dc1a3806fd85881afeec421090402a03e8067a01e64001cfd07fd59dc1e31672073d41e6b001cb40fdba88040072c9d940072c436ea1201001caf0dba838040072b418a8001cac0dba828040072a82ea10a01001df6764001df500dcba104007295cdc007290032ea001001e3e4e0001e3f00dc985040077b4032e9d41001deb1f6001dea4e6001de900cba53040078e402e614c1001de500cba450400778c032e90c1001c7300ba84604007ef402619081001ffa00a754504007fe14c40071b002ea0d81001f7f00a983704007ed1d9400799402dd8c41001fe7 0x41fe10a6a0a0a5c42b01e690a19c1ea3079f423c707ac4c6b06a84ea6322af0688c19fd1686e907ad4e1bc4ab0798c04c29a55f1063ec1f76070803b01f4807ee01ca607f90293e0a69c90a588297022e0a1f198d4e9406cd94f99fc1eb407ae10a41966632081ebc145a04ac4e81eaa1300120a6917c018fa07dd41bff0a69880a5bee1f10ac106ec04f6e97f12c1001f9afd1841cfc00e0a6817b018f607dc41bfb00ca5430401d5008107ec41c7d07ee429a000541070429680975408042881e3f079cc1f2f14287107a9c03b2e4c16a5fed8549052f81ea962687db52a04a8818b41af6bc078d91f800819670050a5dd78c18ed07da01bf200542000419f306c8c1e37fed4209041b32ca5ed4b0419670028b50a2cc2a02f01d3c074e8293c141fe9078f01e386b0074902c01f70107f1fd0037294c10ac06fd58c00218c9c107efc1960078c81e7c0a484187767b4b55fd001d33081e35063e428b2078e41d21079941ee50b907ccc1d37077c42941b6906a844069fc1fb407d941f75072858ac1bf3635064fd8b01b2362e002e01f32074d01df00a2c4193434b081feb064d81cfe0dfa57d0282c0a2cc1aa006da01f7407ecc1bf2072817d58d01b6000a30f0b707cc42937074cc1def0a17ea0c1f757b606f841babb96ca5b041ee807b901e3406cf01ba607ed41c7e07d80aa41b60)) (cond (Nat.blt j 31) 0x1065d81cb0070d818f0223edc8729057ac197b079fd9a40063981b64070d02d90420144007fd018b5070f818e70029740a1d01ba1060a0fe41aed0b908183e2c1d3d6385be07ccc1b6107fcdbbc193e00297306bb0fe01ba0075802861dbeca9a05eb6a5b14ec1074e81f30b9da84a041b3d6e707fbdaf81c6107d94007a901a3000edc530419a5b6dc53a041837001ea122007f84f0a2cc297f079f41e7b474068e4183d068cc1a2d1e4064ac19b50f90668c1a210a1a81e3b07ee418366be009854406db6a0e81b6da73a051c32a0c8241062c818a54725a807ea4a064d4507cfc20688c2e01965448c018ff06ce58bc1fe7070c4007e807c56ec1c240629c1c7e417320a041b3509641080400620a3a41bf706c9c18fa07f8418f1b97dc4b041c2a301ebcb6d843a041963d84ec2b07fb084241001e26064a818f307dc01a7801c0a6b829b00a29525fa064913442979070dc1f7f07f841fb3070a49079cc18b71c6079bc1e6b079b41a2b1b67301700819710669c182806dcc1aad0791b9001eba1ee5fb16c12246b6066844b3aebf16c10d97218041bb50170a6a57d418ff07de81c24101e6e062c829620a6acd0a5d0286a07a981b66730066881ee00609418200a66e7728636002a0193522007ac4036e58810638819a0079a01b640140a6997c818fc07ddc1c2120907ee41ca5 (cond (Nat.blt j 32) 0x41ff40f6fdba509045bc1cf3064c6e7150a811c680016a07f841d7d061901e7f06ba43cdc88183606985c8401ddcc1ef607cb029af064902822071b01b7c0a0b89c01e49dc18760a1c4187b07b9098c29f26e47b30716e6064bc19f017607fc01ca0060f8183f0c1fe0a7421090419792730798c007bd0507ca8192c07b8898429f000db96404ce018730a08428bd07be5fdc1f330c5b56905e0192d073b45e85ec865d02810029317f16eb0648418e87a35a2060d4007af81b1e0a6a43081873074c019e0079b01e76065d1bec1fba064a41aa60029f123c07ff428b570197023b0a6bc1a81928067c4192a064887f419297a7001ebc23b07ff1c0a69d9301eb207bb81afa07fd029ea6bc0a2e01ef42a00a781eac1aba065d1da04982e9086014c19efedca429044061bc28b224292a070e01b68064ec2822b97ca4b041c6b07bf418c18e80668761394ac1063a01eaa066999d0007adc19eb063f17c81d330a6ec8d81ff7066e41d69674060cd9cc1ea906de6a0f94ac13fe07f8818e8db9e54b0418be07cf5bdc1b3194ca72a041ffe071c01f743e8a94e52b058a0007dd01fb607ac8193b0759818f7074b88c41ff248297d3c03b715c107a9c297a0a2b41ee907b8c1aef07fa6e0f14ac112107f881ba40a2a12063cc18e3062dc18b80639018b907ef07b64d53b044064c42e590601 0x1072f829e10ab061e019b60c29320afdb8ec5b056cc1f6f06a9c07b3071a81c6c065f5da01c7ad9ea84a041fbd072b41caf7a8d9ea74a053e41a6001c0ae2ac7a8062ac18b007d8428f507cc41f2b0a79019390a0dc1ca106ec428634429fd7e806bdc1963066c4197a7a5071dc1fbb072b430dba7480430a38c28e1076c01bf0468061a42824072d04a01d7e623066b5d8800a3981d750768c48de901ca90028f207cb81f280a7841b340a0b819c59c282807bd997a507cf819360a0d01c7e06eb8e305a402a4c9c1064a02a8aa01a210a0fc29f97e4064fc1976071cc1fb7072a49d02064e81867768001f2607cf029f87e3064f8197506bc9e8c29bf064d02832071f01bac0a0f818a60a3c01f2c064a2486942c11ad0c1fff072bc18fc061b6e729ca810c1d6a075b81ca47760028b27a007c8c1f390a6f019310a0bc1c7906ea4283b0a7d5f80193b065c81c6f07ecc1ca506bbc18a30a3b41f290a6901cff12e72a12812a00728bb729ca410759ddcc00a7c9ef42838730061a00250c841071f4bc0372a5201276075a000a0d41f330a7bdee81935065b01c6907eb41c7f7a9b9ca83a041d66064bc9e8186407298297b073e018fe274001efb301f310a6d019290a09c1c7106c9c282127507e27c061ec2876062801ee92680a7ddba41dc616e07f945067d45c85ec1931064802e950a01)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1073f05b4287a0a2894f418e17e04428ac073f8282221f8446665ee77152810ee7a377a94dc52a05bc51e4007ffc1c370a1ac1df507bc4e8d9bc1b636710a0ec19f500c742506e771d28177f77694dc72a05bb51d40070cc1cf707fec293707dcc1f6d0a8981b790a1cc2b06b0286d062e8286707bb41d710a1a419fa077cc1df57707710edca3805db5dc82d403fb29010a3f90e83faa5a01076f01ab2a9edc4a06a7b6128107a89d9e10f54ac100dc541045928f150a814a30e00029fd06fa81bae07ef03b6d920163d63e0b011d9d985ec198d988007b881d6673007ba81de607cb01f2806ba01a7c067d050bd1c80a1e8406b881bea0eb9648043b659201068e01b6a6b301eadef14a01bbd07d8c076906af9ea949c282007d881ee096a542a0400a8b819e20a7b5588297e06c88656a7a8001f21069d419ed07c941ae1076fc29251ab0a7b02d867a743806aec1abf073a41f794621419aa0729c1feb072f430eda748041a32069c1db55e80075f5ab2e769d28106fd9da000ee069c419e907d941abd065f47bc197b6aa07dac1a2f006994f01a70067a01f644ff56413084db52a065f6d5281072d03b610e010668819fd071fc1a6b07f8ca072d400ae07cc828fc06307fd81f68062dc18b20b57afcb9540904ac81a2f1c1ef707be41aab7bc069ec1a2b0098546041bb807ae0286873b 0x106b9c1aed63f070c43fb21a01069883b4e841fba0a0e1ec019e0073d019f70020a28419f70e8075dc1cfd066dd8e41f6b07da41aeb63d0698404c29350753380a9f01f62073f01d2e0a7ec28b40a2b0807e91ea819b606698193013e066a41f700c28be070b019819f606a882066dc197c065f58cd8dc1a6000de01ae5077a41ebf069f58c000a4cdea01fa20a5b81faa074d0197d063f01d240668457b17b0073c1ff828340eb8438043a01deb09ed9df9d80306ad41f65001a76069fb21354ac106b841f65002a76073d81f7e066c0292f7a47710a1a82830068903941ef000cc41f3b0749c2a7b76d0a9d41cf5301b83ec6b81f6b0a5a41fa572806a8418287eb7fc0709428b7073fc407da41f6506ae55856b7b6fea2c17ee0a1981fbe07ed81b0707bd81a818418d6901a2287db54a042867002a72073c8906b725069f9fe41c220a2d1fa0292b0dca928041827062ed4a0cb41f370748c2a777690a7c028a10f70a5941fa107dec71828650c02950141076065c4197f222077060dc1de0061f9f841fba006068722069edf9429287f05260f50a58c1f7f2b662a6777e00a1841fb9cb8540904187c06795b73f295024100288ec5fb807a27a107385fbc282506d073dded800630f01a307d801f743260a5e81ef4077f01df807bf01d780a1c1d8930a8b41c3a068841ba006e98286e) (cond (Nat.blt j 36) 0x136e063c818f3b64d52b041d2a36c0a1b818f70029a707f8c1fbd1ec07ea42b01a980a2dc2a3e0a8f08a4432a76656a00fedc3041abe07fc81828081fa2061b01ca033607ff0182366d23d23f0b7015f57a4182b16c07fcc05428b40a8ec19c29690a91360a6901fe007ee8db1ef9ebc1964172074f81fa4061dc186a06e981ff80c8ca7d52b041f7d07dec1af906bac1ab57767ec001fb8071e81fb60a2c82a371fb1fc0a39828e0075901d3033e069841d2e07c8028303a40a2b81c3e0aaf8306bd81ef266a071b01ab07a2066e8ca8cb420a7d81d245704f0002867066c93f4cb8007ed81fea7a83300eb6318058e5c868100297d07ee4e0a2b418029627b7064f41f7d0618c1ff10a9b04bdea01d37061c01fb122807ecc407f9c1cdf99e94cb419e1067ade9d925c86810a2f83ad906010749c1928067843d82861073f41a207b97a17af7ac7ad3f1067acfd4007eb9d066c01fb00a4fded0193a07de82a6906ef028b62c28aa12c7a5074d0186d06df01c721680a680292d5600a8bc1fc1aa406ab0a2019e00749828b8118ec1aa877a0669419b2087e81927070b03cc28a20028e7066a01927074bc19ac3c1a3577f067a5de81867b7da43a04007f9c2a7507dc7fb48424100eda55041ae906a8c1c330a38c19a40648c19a6074ac1b6b066a1ecf213b4ac1068c001e363b07db41f6b (cond (Nat.blt j 37) 0x1071ac8901fe15f000db951041fbaed9fc5b0428210a7cdad4282f0718d7f5d981b790eda8480420a3b0b8cac0db8a98a8001a83a3401c692200a6e41d690a5a01fbd5ec00db851041fe6071802afb07e881c360aba01a6f076b81f720a994197c0a3d82ab0067cc307ee81fb6065e81b72ed8fc5b0418b40a09c19e56e80619c18f6071c42927075c4287f074ec47fc068f001a53a0341c34070f829b60759829650abe41fa00ab981dac0a98c28f4067c41a6d07dc0197a0aab81a3c07f902aa7064ec1cb8062ac19fd0a5cc1fe057f11bb01ca696dc53a041b6f06dc42b89e4c98b0a094292587dc54a041d6e0a1f001a237d281c31070ec29b30758c29620abd81f7d0ab8c1da90a98028f1064e02aa4067e81fbd774061d029f1060e0297057c069a81f6d065dc2aab062a019ee072d41a390ab847e8032d40c13276ea721b50b049a0031cc9410edb72805fce5b71ce8100db871061371ca810a5078d82ca592e8ec10758c28fb00dd08941fe2182939364075b81d6a074f0293f07f801fb006cf9a8020c1ef807689df1a880373142938074e41fe3363075b41b3d07ebc2960224074ec1eff66407bec1aff7f462e7f307bf41e69061b16c00177235369062b02937075b01ee20a4e41d700a1c888c1d3a075a01d7207298ce8187db63c52b041ff306eadba41afd36507be41c7377967f 0x10c4881dad0a2ec36e9ca010ab8c1ca20c286a0a69c29f20768829a106aa41a2107eb0d9c19b67287207c192e0a18979801e03bb068071e4b5b52231c2961076a42ae2068e01ca1fedb859041ca21c29f007680297f23407de81e76070e01cec2029320aaa55a82922241aa7cb72109043b658a0107ea03a818e306fd82a6696a742a042a6906aa4187606aad786136dca810f200188ed42abc068c81c73156bc7f01c7dfedb759048c429ea075e8297907fb82abd072901c66629072898ac282a0a3d81e70077cbb7f2e6815630e296db73a0407829e73b13c28f90aa8030aae01ce50738c1a2e0a6901ff17a8064fc20a4dc1ca1061ec192600e0a3e0207391d3b00aadc1a2d07fc1e9c193e0629c2a7f0738829e6075d829750abe0183f0768028ae2ef2ac2af2bc0a59803af701c6d07fcd89c29e5075d429740aba41fe707f8c1b7f7700c5103b715201001ba17b568eb418e00a78c1d730a5c81c6b071f41c7b6366380a3bd8e41deb5bc5fc006c41ff03ac641c6a0a7881d720a5c41fe02b307f901b7c071c829322a7062e01d7c0a2a81d66083069801a61069a41a6700293107fbcead80a7841d710a5c01fe306deca9818b7075ec28a92428f30abccba852aa0a5840b8edc5a065fb716810a0d0282006de81ab600292d07face9d40a6f41d6d0a5b01fbf06ddca8818b3075dc28a5))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x10a0b02afb072c02b6b07fc82b3c0a4f02a3a285067a8f858d48e41b3e1bf1840a0a003fb14c100fec51041aeb5e4063f8196907ab81fa2062d01a78069dd006fc0026c3ef07c0a8941db50a6d028290d98c50abe073be06cec1cb510287d072b4036e95410639c1bae06ed01b3666513306be86dc1cbe0a1a02974129076f81aab0a3b01da8007c8326a3ed07a0a88c1db30a6c828270abd853bc06ce41cb300db85504287a0acd98bc1caa0acb03f81fbc07bc13a81ab906cc08b829341e1007c09a0fac1e02a21076c429b00a0942af4072a41cb16d20a1e4507ffc1b7366706bac35020fd07eec1ab80a4cc1fc7a898028711bf06c8c00772673ea0a8801db00a6bc28240abcc407ff81b7206ba9a66696db53a043e18f8296f5f90a0841ca75e363d06ff421b206a9018a70a1bc1b0292116306aec4b81fa9004841abc00f9c1d01ca55c29b25e2079c57848b81cad3828750a7f41dad0acc429310a6b130a5b4d63e12c077f41db7073fc28e522807684807ac41f7707ba41b2b0a18e1a950a810ed961804496a421a041aa1073ea5f6e9281001a6a0608036e90a0106ef403029663e006d071f905ba184941db00a2f98dc1ca61c286e0a6ac29f60769829a5102928062f97a8286636d87dba2a061f6e928143e72a074d01cf4077c1191ff0be918c01e22429633bd06a071ecd5b7 (cond (Nat.blt j 40) 0x1073997673082b680acd81a2207fe0196f07cb0ea81af507a809f09bc9a829700a6f828b61fd078f01b6c07598fdc9a407509c2d02a3d077b429ec0ae80282d2cfd820ade41ae2078fcc8819346320a194301c28fd50982cc2a3c0ac941a2054af040a7f5fc4a8c1dec0a7ac28600739112770c2864064d003f714c15429c19ef06f842b3726c102b611ed199f050798c2967073cc29ab3205b063007dccdc4807a9c70a6ec193a01a0b14242baedb96590429fa7ee2a00a8e41de90a7a0283d06a8019eb0acd42b2a26826a0acfc283906efc896da73a047a83679a73b52b041e3f0a58c1dbf073bc192a0a69c192e5ac36d07dbc1ea31029b70c1936001de0073c01e32064a429a6da4ec2b056aa5b690e8107db002b930ff42a82a330778c29e228826e0dce4192b1b4067942b242620a0cf6ffb168100606d8c2a2026c06cfcfec2a01cb906d9c7a01ce12c4ec1bbb067941bb30a2a59c85804e81be1073ac1c7f06bbc3fae120106c9829a037bcb84209042873077a765fb12c109742080428f5076c4062630fd828c1cb40a8b01dbc0a6ec2b6f07fd818ef10282c1c19ae0abf403f728c1069c818b90648c1eb300fd02842a2a076e829b90adb41ffa072c82b660ad906f41a7b06abc1e2c06cf0bbfb2bf16c12bc06480293b06484afc18f706fcc1a7b4c0209bcfc81fc2a28076e029b7 0x10ad901d3b5e5381cad0718da901b3563006a9829a9241f2900b87230402e1c9410a8e189002e108410a3a029200a2d32d394ac17e0073b4293706d8c29e3b43e52b0428b6743ba2b0765fad2c10a4e01af7077d000e64390a9ec1af50a2bc1dfdcb7e53b0429ae010dc3901cf507b841ef52a81c2a6d077f429fc40286b0acf81ab40a1d42bb00a0dc18fb060bc00e34360a9b01dfc0a7ecf0a1a82b3d06acc2ba0073d01cea065901b7a00fec570428630ace365b94ec1072899dc29a8076c019ef06df0c801ee806a901a772b0623069e4297c064c828e206bc17bc1df896b821a041eb50d961080402364310be0a99c1df70a7d8a0a19419c2b7b073bc44206740881630a084197807cd41afe2a506dd429790a2fc89800660cffd0c02f42ba2073b82a66077d829f50aea428300a0d81e6832b071e0cb8ce090a1902b3706ab47e41ab706de16e0be4bf028be0a5e01ab887ba42a04192d070bc1b73002b7e42e0bb0a9901df40a7cc70a1881cec10193906ad42064cc193506ad81960064d0042d0ba0a98c1df30addc29770a7c89fc9d09b849a1a9d0a81075901c6a07989a8c023042b0b80a9841df10a7c040a0fc2b320ad2e12429fc3ea06aa02869073a42b3900c5420065b150e810688c18a0065c01ea127026a0a6fc1d67078f4022d782d50a0af860a7fdfcc2a3e077b829ed)) (cond (Nat.blt j 42) 0x42aef0768c03fa15410a2c800829a70040ade40141c7b0040a6b000cbf40082af0011f4ccc4a82cc28b90c1a700a9c2e5b716c106be41ffa002c4be11ec4a02ab1079842a600a2d42ba4074e41d2f3310790a9b028f90740a2bc2ba206be0293906b0aeedb46a6419a90670a2a42b7e5ff2819ae5019a02029e91c1abf0a3c41ae03029e30a4a41b37076bf6e394ec1622078f829ec3a20a7d01eb806af420a88029fe6ef075908f429ba23c0250ed4ac107998025d0d8197ca84a0400ade043b6eb94ec1dbae52b041deb0748c1e77065f029f9241ca3207002b79073c01f2c0acccafcacc2b35076a829e600a83210400600aec11c03f42aa6078d82a350690a2902b7706bb4e065f9c0a1f97d0299043f2ed0a2a82b79074b819a32829b8065b910a3918d82fd8801eae0a6ca192d4ac1864b53b0419770a7d01c7eb43c52b065b6d0e81db4e52b061ad086810a8801eec0c196f065c50ca942c1065ec02a96bf076801e7e003d119c2a7d078b42a2c0600a1ec2b6e06b905065d42be007d0a28c74360e9066c82bad0aeae9cf146c1b73c51b0589c2d01aaadbeca7a05d8c04630790d0c81cb50f00a9e41e290a8a01d2107c841ff53419760a1c42b66cb3e52b041cae281e680a6c028b806a9989c1aa70c29aa0110ae851843b82a770789c2a260aeac1cff301eff07bac1ff32c286f (cond (Nat.blt j 43) 0x10acac28ab0a0e41f650a38d0a614681061a01afc07cc81e7c063f01af9078a01ebe062f42a60075b0297c0a5e81bbc0619dd060fc28ee0031018edb2952810030a6bc00c2bbb005741e6f0042bf07ae800c1ea30030a6b00082a35018681d740a4901cae08065707abc2a7a0a8c41d3d0a5e429210a3fc1d770a8ec1eb10a6c42078858941bf106ec4183c0abfd223f0a38c058ae58075c82922072b01eae0a9e4c0a7f01ba108287e0a2a0192d0aeccf064c81ba606cec29ec072e0054ae17501d710a4841cab07ab42a782c29fb06e802a2f074ec28ff0ab9c2382bb20afcc1b68064b0d0a4dc1bf106a9081030a6ac050add3581d700a4801caa07ab02a772829fa06dfc2a2e074e82976075d02a3807ab828fe0ab981930069a01bf006a8c7181ba40a7a830a798293c854ca0b048069b82b7c00ad5250e075b828fe072a01eaa0a9d42a2c074e028fc101ba20a7a080a7e01b7d3f12e600cb8510428a1072b42e150a01063b003bfb7282410a1d01eec2e20a4d803e1f295281072a029342e000b2ae341d670a3dc1ca107a8c2a25074c4296d075ac2a2f07a9428f50aaf42a6e077a428b3077b429331429275f9077ac1df50b9721804ddee5f296c137d06cf41b3c0adcae72952810649019e2063901b2d0a7981ca4072a8af01be4069dc0242a21074b428ef0a3c42a6a06f841ba1 0x10020c1c01938003241a4193b003301c230032c8060a800828e900260406fc80082a370020690651961c182700460197b004201b35003066064f0011f07e07500307c06106e9400c29340020a4dc008500207bcc03c1e02c640a9d832508601076840072681d540762829f27e1241b7e0a4c0306cb81e6007ac1aa5aab73ea1a8107efc1c6f6aa0a3fda9004950740732181c1b7c0a4b82ae30a7c21b295281065f450c1be106306b8b6fb21a815a20a2c028a60a5e169003c5501c01c52543064ac406de4292b0ab80197b0a894329d0a010630620a5d81abf5a25a05a10120c1b720a2d41cef06ef42a23001b8f4d5382441b2006c8c407a9818e7362070981fb006c94006b441b0406d3944900aac02aa80aa901ee7079e41e390a6dc29b50a6cc1b7506406c882e50820196ca54a0418e40708c186e06f8c2b31061cc1901a37001a01a81e32079c029a4072f86082aad0aa841ee2078d98d829b2070880067068341a4e1c1e6f0a68c1b71072f430a6841d710a9941ee307b841afe0a7841ea1a942109041b2000194198b3819c1e6d0a6841b6f06a883070841d690a8cc1e35072ec1e2f06ffc18e0633078ac1ebf063fc2a6307cd6d3724e8158183b0018c19090cc065281e6b0a5fc1b6d06bd81cb9))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v602 : CC8.value h 602 = h 2 5 10 := CC8.value_turn h 2 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293, v1452]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v602]
      cases h 2 5 10 <;> decide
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

end OMACombCase3


namespace OMACombCase4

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,false),(1452,false)],[(293,false)],[(602,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400a500c87600400a300b87640400a100b876204007f00b876004007d100261d901001ec000007c1009876204006500fa85504006300ea85504006100da8550407c036a144101d00ca85504006100fa7550407c03a9d54101d00da7550406c0329d54101900ba7550405c02a5d5c1001ac03a1d4c1001a40361d5410019c0321d541001940321d4c10018c0321d4410018402e1d54101f00b875104074800a8755040082a4010b00306d0020a4017000008f0402a1d4c100900c86550401c02e1954100600a765104010025d94410021402c000003c1008765404020021d944101000dcb4204010021d51410000001fc10087543040180319500100400b6544040000005f04025951010000002bc100dcb320400a200da5230400a000ca52504007e00ca52304007c00ca52104007a00a752704007800a542104006300da32504006100ca3250407c02e8c941001ac0314c941001a402d4c9410019c0254c941001940214c9410018c01d4c941001840150c80100f00da51304034029d45c100b00a6517040240295050100700a541104024032884c101b00c521304065600a52150400c900228055200a52130404c01508481011005421004048028c848101000a321004038018c848100c24014c848100a004321204000000df04029480c100000033c10052103040000009f0400c84081 (cond (Nat.blt j 2) 0x1006f4590261d9201007b8372d5201007a4365952010079c2e595201007a03f72ce01007983b72ce0100790372e4e0100788372e0e0100780372dce01006f8372d8e01003802ea58e010069c4b8261d8e01006e0372d4e01006d8372d0e01004a0261d0e010048c26190e01006b425950e01005ec488261d8a01006b0372d4a01003f8261d0a010069431950a010068c2d950a010068425950a01005bc3d8261d860100680372d4601003c8261d0601003b426190601003b8261cc601003a42618c601003a8261c86010039426188601007ec2e4c8601007e4260c8601007dc2dcc8601007d425cc8601007cc21cc8601007c42d8c8601007bc258c8601007b4218c8601007ac2d0c8601007a4250c86010079c190c8601002b42618c201004dc19508201002a426184201004cc19504201006f42cc84201006ec24c84201006e41cc84201006dc18c84201006d410c84201004a803f72d01004a003b72d010049803b72c01004900372e501004880372e48100400dba90040000006f04032ea401003ec0372e101003e40372dd81002e003ea1d41002d803aa1d41002d0032a1d41002c8032a1cc1002c0032a1c41001842b802a61c8100207501e0ab00a98700400e800dcb620405c0366180101500b9860040540365d90101300b97640404402e5d801002a40361d8810029c0321d881 0x13a72bbda852190403a52b9ca852190403a3231a9852190401458801d94c4100416c007652104008ccc037c2ec2b7a8752190400a3cba42190402b3a874219040226a9542190402a8a85421904007bfecba09040079fcba409040077ecba4090402bc2a7a875409040073fcba209040129a76320904027aca851090402b427fa875109040276a85410904032cfea210904032afda2109040328eda2109040326fca2109040324eca2109040322dca2109040320772e884241003fedd88424100cc3f148424100cbbb148424100cb32d48424100ca8c9fe948424100ca0c97a948424100c98c8f6948424100c90c872948424100c886caa548424100c808d2a1484241009e03fb72e01009d83f72e601009d03b72e601005d89c8372ea601009c03b72e201009b83b72de01009b03f72da01009a83b72da01009a0372e5a0100998372e1a0100990372dda01006d43f65da01006cc3b65da01006c43725da01006bc3ee5da01006b43ae5da01006ac36e5da01006a432e5da01008843fa1da01007fc3f61da01007f43b61da01007ec3b21da01007e43721da01007dc3ae1da01007d436e1da01007cc32e1da01007c45e03a61da01007bc5d83661da01007b45d03261da01007ac5c82e61da01007f03b72d601007e8372e1601007e03b72d201007d8372e5201007d0372e1201007c8372dd201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x401bfba4ca0b0404b4521ca0b0404afa52c10b040420875ba0b0404ae521ba0b0404ac4a9521a40b0403be852a10b040275621750b04012b437520a040265637420a04027b617320a040261637510a04023f637210a0403f3216540a0401f5fedc9890403e8fed87590403e6edc87590403e4ecb87590403e23adfea87590403e03abeda87590403be3a9eca87590403bcdc875490403ba3a5fa875490403b83a3ea875490403b63a1da875490403b437fca8754904037dfa8742904037bea87429040379ca87429040370ca854290401fbcb763290401f9fa763290401f7ea763290401f5ca7632904036da874329040364a854329040367edca719040362edca61904037adc87519040378363ca87519040376361a8754190403efedca3190403eefeda2190403ecfeca2190403eafdca2190403e8edca2190403e6edba2190403e4121fcba2190403e20ffecba21904032ffa8721904032dea8721904032bda87219040329ca872190403ecfed52190403eafec52190403e8fdc52190403e6edc52190403e4ecb52190403e23bffea52190403e03bdfda52190403be3bbeda52190403bc3b9fca52190403ba3b7eca52190403b83b5dca521904008ae003b53b20becba52190403b3ed852190403b1ec852190403afdc852190403adcb852190403ab2bffa852190403a92bdea85219040 0x54f21f6e9681008da5b6e968100d96e63296c1014dae1f296c1014a6e1b296c1014ca1d7b12c1014c21d7712c100ceee63692c1014b21d7692c1014d25b72d28100cc66371528100d85db715281014921d7292c1013b6a1f152c100ceddb295281013fa1d6e92c1007e21ee95281007da5ae95281007d21ae95281007c8cc5dae95281013fa5b72ce8100bee63714e8100cadd9328ec10088ae71d4e8100882db1d4e81007fa5b1d4e81007f2d31d4e8100c85d92e8ec100bfdd92d4ec1007da5add4e81007d252dd4e81010f19261ce81015a697b28a810158a14f70ac10159697714a81007aecf5d4a81007a64f5d4a8100bb5d9328ac100c85d8f28ac100bfdd8f14ac100786e71d4a81006fecf1d4a81006f64f1d4a81006ed8f1d4a81006dacf194a8100bcdd8ee8ac1006d65add4a81006ce52dd4a81006c64edd4a81006bd8edd4a81006b50edd4a81006a24ed94a8100b95d8e90ac100fc18e61ca8100fb90e61ca81013d94e614a8100685925d4a81005fd8e5d4a81005f50e5d4a81005eca8590dd4ac100ad58dd50a81013c93be94b706c1013c214b706c1012eb28b686c1013b2d4b286c1013aa14b286c1013a139694b106c10139938e94b086c10139caf5dacc868100ff61ca906c101380fd214a906c1009fd8dd50681009f58dd08681012f499591cc8681010a21d7282c1) (cond (Nat.blt j 6) 0x109754280538a95084241874ca2b0425d08601003f7296010fdca7804fc8b8958803f700edca5043fb6a2010fdca28043b19cccb00469ed9fa8b040469ec9fa8b040467dc9fa8b040467b9fed8a040461d9fec8a040463b9fec8a040461b9fdc8a04043bd9fea8a04043db9fea8a040439c9fda8a040439b9fda8a040435dc9ea8b040435db9ea8b040433cb9ea8b040431b9edc8a04042bd9ecb8a04042db9eda8a040427d9eca8a040429b9eca8a040624427b9dcb8a040425b9dca8a0405e1a8eca7a0405ebdbe876a0405e9cbe876a0405e7d9e876a0405e5b9d876a0405e3b9c876a0405ea5b5a87fe5b0405e85b3a87fc5b0405e6e87fa5b0405e4d87fa5b0405e2c87fa5b0403edb98ed5b0405bec87ed5b0405bc5a7a87ed5b0403e3d98ec5b0405b8d87ec5b0405b6b87ec5b0405b457fa87ec5b0403bbd98ea5b0403bdb98ea5b040578da7ea5b0405acd87ea5b0405aac87ea5b0405a8b87ea5b04057bc86ea5b0403ab98edc5a0405a287edc5a0405a087eca5a04027a3a598eba5a04027857c87eba5a0403a7b98dc5b040578b87dc5b040576561a87dc5b0403a1b98da5b040572c87da5b040570b87da5b04057837798dcb5a04057697dcb5a04057456a87dcb5a04037198dca5a04056687dca5a04053986dca5a04053876dca5a04023c36998dba5a04023a97dba5a040238 0x14a35f14a50ad3e367e34437d0d7b56d51e41ed9c83f6e5a010e800f859f021c30018029c1b004a14ab5ed36f3a1064b63ca2b0580fdb63804036e590150047d5e900feca604ed8c9803f728810bf37b0fdb928048d88e81a41d400a14794770fedb68043fb6e60179536737734ec4c842e43f724e010fdc958041c470c8c50a41901c08e47cc2e4c820101a44edcec51f56ed68d6851bc7d5c881badb214e81061dc8ea5b046f403f721010a84b44aa0626c066647900ca7600773a9da81703f718e010672321ec57a01224ce4ea458d1ad3e48383fa9da01b9ca76a059810f56ac50a50a13bc2ef639852a06cf21ca810b9630804dc0b90047f4d026700b00fdca404e844ed1b56ad5c50fd0ddbc89858c03fa95201b6d853a06db254e8107cd8fea5a051e528ca44033e3a243e3241fa5bf342801e9a963ca2b04b0bd35990b8d48d80fdc868050c1698988d52086ca54a0403ba3786332e643a0fda548041e41dc03f6a1010fda768051c51eee5f696c100975220480fc952805cad93782062361f00fb9638043f71da010b2b96ca5b058e13dcc425ea54329055e803ae3af327097520805c97b72882410097534054d91990b10d95d14f14e90809f0fb2e5b28ec11abdc9ea5b07b7290241873da2b043ee59201dc7ea5b043f725a01b97ca4b046ca5b21ce810fdc748054e85a9d0f28ac1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x129cc09c47ac49003b1d5413300fec868044f42893d43d42a5ec2e771da810b00fdb948076dba96c1b9ca54a06e5314ec177112463844ca219328ac15e5015a86802c16b002e58d81c96ea5b058883fb24e0193c852a0405e347a4f3512fc01d8c8414e22e452cb73ca2b0402dd4c015b64ec6e54ea4f45786de7252ea2a400cb854056bd8b403b2e141cb6ea5b045bcbecba46ddd917945ed6e56d54ff2fa95281dcfea8a0428c3d52bc2d90860164c852a06193a8ac10dc64380773fa1a8100394032909410dca76804b8c04e86324e233a6bd083884f8184d311e004644ed53f6314e10feca58052b1db52f1ad5391ddd7e01812f97d9398032e90c1242dc4b5e06112b2670760700e207753122f1a900ec985043f03fb25a014ff0bf00fb9640659328ec196ca54a042b43ed90e015f942db71d2810e30e05a2010e989d29dd992eddb97bd74b37b06d3b43fb2e60126896b853a065ae90e81cb7ea5b072e3a96c153e4ec63552a2f22302605242285f217c743ba2b043b55ed3b61d2e8ac1265bfa9681dcfea5a043e58860110a1b52403b2d54196dc52a0528400b30097544042cc2d405f84a45e046cfea4329072cfa8ac12260fed9680765fa96c1d97ea4b042b02bc2b404255225f247e6774a67395ba0096534052856dc032e61410780ee1be143fb2da014f5dbfec8a055168593c00 0x10fdb868042590c201a86c54b04bd49fc3faa1a0166c93b872a050dc842814b200eb72e58ca41009643005ced2fde805d44f59ad1ac5dae7fa9e810a20fb94380405f8612f1b99bb1ce8e00dc985057adea1e98b1938c400c8523053ad2d819c0371d54101ba0e9184b8137345b01d81806e82f50cba95086413a501b98e8960feca88043fb2a6014f143213324e898d05a1ca96c54b046d7b150864123000a8caadfc92e52b76ffb2a812680f300decf4af3fb0a36fc4e84291eb37d4b7008542504aa026150e0112c649852a0458d8b002e58c810b0629069b6ca54a0468373faa6810b64208047c2a5b952c1fe542090406b53716ad6af7627381ad1b15a30fecb78043fb2ce0142b32b1645d2acfdd022f22b7275b31e906000dca84041d83e02e590e01465b3c852a04e8bb7290641b3ca42a045975ca4b0725fa96c136a07e964ca2b0440d3a406aa362360601908420196c854a07fa908641429c75ea4b0425d50e01018896c92e42cc9c16a01845c15d32e5cca410097530043ee54e01210dee77296810b10fdb76804ab7dca5a04c90000feca4043fb29e010e83f9016a16981ac1b0598a0a97a92ecb93ca2b0618f28ac10f22660db8638043ec2a080fdb9380405a30620a75295275234ff37b7260646f84ef16d2e70fec76805e4028c8f85c098038c2915e037258e010aa) (cond (Nat.blt j 10) 0x729508641dbeca7a05db8398d42aca5432905b9dba4b3355250156205f653c063fddb1da8d4283b2060061fd4e14d0be0ae88b08f95818f0c061110a83a02dd50e01087b06ac056753a2b823a63430d181b09014e4a3af061f14c4adc03faa10166000eca52050c53cccddcf7fb104241015ed7bc18f876542165a6bf0075425041f83802f0ca2192e8ac14fb00ac1ef070e42ae25998053e5f5294c403fb29413a6061cd4b0bb08814d14a0ab88c97a9d80ff1ae803ae948100feba505ce1cf0da8da21b6952810feb868043fb61a012a72a563fdbfea8a042f0217a0e570f80026d1ab005a849439018eb7387323f46b251d99d81a818b97f04c41d4ef93d14c0ee258ee8ac15ff0963108043904cbb2dd524100cb75505490fc90a1488733e1b0b7ca54a044a17e438e4edd0a81751c018036aa0614f2ec87219043d58c404a287ca54a043cd8bc05634fe4ea06385cb8fa8190c42016a7ea543190419ba9504241007543004288f6a2864b52b065d2e8ac147a5ee0974108043ac3a3b21d0641626014842c5bfdc943c84dd6e41c53d5a77158032e5d4147c5018354fc4f00aa0600a82b04a24721e40dba76804f853dc191ec8296e769da811620ad00fdb9404e9c3f658e01db7ec5b04500a7540058ea74329041d084201674470013e1becedd9d5bd42e950e0132496da54a07b150ca41 0x10fed6380550e842c1d6ec54a064f590a810fed93804ce4bb4ba5206d3b50d96438052c1bb08dc184a2c000cb75106db1d528146d733017dc1e418672be0ad67667467227c064a449c36e54a01061b106a93af6e7736fb2a28100b9851058ee14a8157222f4320db9638065ae152815192e14a811c36d90e014787a894b853a06536d8e816f028980bc036594a01061db67b1da8116700b976fb1da81061b403b1d5c101cc81f58f0183f63243467cecbfa7b059845c003fb71810628818283a06018752b27660b407f0fed948046ed29d8dc6c0456516f42536dce8196db74a05dec546b0a772900db0daa53618e8196d874a05de0259086014670a3725017816fc19df0a10ec543805f7210ab118ed8dd89c9843b03b4b33ddb8ea5b058b9ab21d2d4ac137347d66d73b3405bc5bb66007d0db743804188485a060a09fd9e41b81938315f54dee5f296c100cba230599d08c1b59ac4941badd328ac14785e0fc542190550b286c10b85438076e3f16c1feca10905a8550a842c13684aa66276c863ba2b0405b05af0716f25c3d8f62e24366633e18453257031fd01fc3f13b85e76ff2a28167d00ba09f02f13b805ad5a8006543005bc130f233a97dca5a054b474c3b4025fdc1821758a151e9ecfea5a0478099498cc00edca3053c19898f19ab67b29e81b9dca7a04bd8bc85e86c135fe)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1060f13f9ef04984a0eb0726c07a16a00db932064f61ca8116b0dd901ff6e3b16c166c4c0060f93e9ee11a1c911932e1c86417b516c01ba8183c4f8060e98d018e93ac360061d59a56e8aaf67a9da8107d0744630003fb71411220018fd4f47b24626fe42473c4647201263c02a150c10f86275770b033106343f16207000964320436e50e011e977d2d7f42060bc84bb4e1248c47a18f05b01e8198e601b404f07ae43e6fa4207380ad86ea54a076fa952816e46ba07343b852a05dfc3f6d0e0117707533edbfe86a04dac00ef5fe060a12d24ee14a81db7ea5b042a1053813b514d02c006280eca548043ad5a8c9164320631357a44346f03f672e5fa0a34366f20f842c00ba54205d9c8b01cc1b85c1ddcc4b106a12b6bb6300a50608fb6fea2c1534137060530302b10018f43903c1aec1f81901827060842ec18b00d6f56e4f9ccac87f5fb2968147401afc2e818a82ff060942e51fa543290418af5a64e07fe6b800edc53043b01c82851d550f28ac14a2543ba2b041acff5ba5cfc1983fb5da0106ed7ec54a0591ae3129c8d84843a4812a614d9ecb6a05693db72a064f5d0a8193dca2a041ebf7284241076b72ca1b044a0096dc54a05a0ed9638041bcbd9be8f8806e96b95c1c92b40466799dbec54a04187c0a8061d8bb42f1d8402d90c0100db63206db215281b64ca2b0436d0c201 0x418341eb01b999f4ca97bccb007a676e7724a4062995d818ddf08849b802e50c8100b643604187c2c18b02ad0edc96804c7fd0eda548046fb2769528197da54a0403fb69410be0ec943805a895a8c844bc89c9b3c972a056f47816e65cb686c1feda10904076073a7362fd1b6064bc2e4dc00592d5dc4984a882901d0716e6a15ed1b53a577b23b1850790b9430804e982062a818707344c192d3572eb001c85b17ace8dde59ed1d558cbe84a1cf5ac82e5d0e01062886e555b628ad16c8ad44b8c3800a007016a5e93a177797ca54a059e003b729c167b558f504af76b471061d4025d0c81560439852a0650f28ac11217366ab00dc9420436e5d201061e8d0f237c2e10fedb3804ab2db695281b3d972a042d90c2015aa1ad5a6972ca1b04484015291d808c0186a288d002e50d0100b6434040250c8c11e022173b62f019d418660707b640f060f818a27e07307c184ae05778fedc85907b73ea2c100cb8510418f667c0696fd061bc02dcb037295201061f4b060e4186169c2b3fedca0907fb7286417b917c7eb47b73743d2ed16356b7f31dbe55bd085d42c1edcfa5b04ebc397b7f21a8164dc52a043b590e01001865185e40009643404182f506e5f8cb94183717937f1fd3e10eb943806e7b21a81021cb286c11371747bd003e418e733e061c03fb6a6016376f163b00eca51041862) (cond (Nat.blt j 14) 0x5ea9eb149019e13683b3ec7fa5b04182118d843fb6d2012b13b00b9641804f9d7dd1d61cf28ac1b4d873a0406f939eb81a6177a068e4b216e018e806a9c3d0183a7a41e5ecbfa5b05e94197e4fd3f50db964804416a0d9421804fe458939418397fd37f172060be52e14a810097a1065e8fc5ea41a3c0ee7715237bf00db942044f14e05bc3adfe859d388ad1ef17b948018a602592e8ec1649853a05edd2f4011df019757a63ea77e7a4063801ec1dcb9c7e8183a2a02fc4bc2a6361d9ea54a041b418b50bdb6d943a04fa8cbc0066d1fec3982e418ef063b56ac1e01d0b9018374b90de8c6e3b3fb6a810620b76e22247ee0ccb49f07801bccf418660715b65fa1725f60019b2063b56a41c818354b70762e24f5063ac2dcb4c80dc854804181eb8b588cd698b883ad90e0106e2be00eb96404f80fb1af325f696c108182f0018e02396ef3aa7b45580c97438057cc7d97bd8640063996881ac182e4b006f2bb06180d8818e40740c50edc86804185ba000745fc5ac2723330018e357f06c2b8063855d55cc22715fb01fb9de89d92b1e908a5dd81828062b81eca57e3e02c1ac18a64ea2b75418ba115c8cc8ccc3b258e014716695f32b2068b3fb54424142401dcdddd2a418ab57b0687a12262731c80628d2062dd39d41f34e10edc76804182410ed1ac31f69528112cf1d0a8137e62c67a 0x42898565b614a810019b500a954304295fec19f406c4350ed9548047ed8fa5b0403661441060881ab500ca5420418a30edc548042b4037214410e9069064dc006507e7f80b77e27ea06aa5ff81ab17f456e0fa061a17061b8f3e80818240ab0a85363204fc0e84a2064e81936078441b8fed9900061d43e55b41f5fdc2d9f84191638f9dfcc18674a900fd985061f695281063ad8067a90adf9c1aa67fb06ab83e03d03ed99c186987dc52a041aa766287dc53a043e19c456235f90ec0fd94380418ae94dc52a04be42e508601001931064bc1bc70ed9648043b6e5201365b9dc86a042e588601001860060e9f9819bf7ea063b818b8598d97e8fb4192a064a252e1ce81083b03a07060f418f563766700187007f576b4c873a0771fe96c14ea438ebfdc8a043fae520101efc3983a58d450053c1a1ef9f88391589ff8032e1c414e75210edb86805fc14f838c398c63262e86dc52a058f418eb01cbdda0b0647ba066cc19bd12a061c1ee14f9fe836e95201edbfa7b07b6fe96c1128fedba090436dd4a01060c58bf2dfe96c14f86367f2edfcb8a0418e353586db52a043b61920101c95a7a606995ec819ab7ba069b448018667bcdcea54a04ffd65e3063cc18f14c694c853a0419e10b2b4c853a0437250a01340372d001060e444393fd28051ed01a677a0068fd1396f818ec1eb7b60f977c)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x106bcdeb95a8036614c1061bc19e167d064ed7adedc2c4ba170ae0edb968055a97a05e0bac42c76e0543c10b05bae1f715281064d807ba79ecc2b53061ac19bd2e4062e455061d6f4193501ee5d06bb5ea15a0186a066f19e019365e6066e9ec82b0b8c2614820142a6bb064acd2d1fedc1090429d9e95b05062dbb63f16c143f150ca415b8064c023282e02f61e35c0601865066dd9cc19b15bf4eb2e20602e62e577b01ecc18e05c1864066d99c8193067627a5e07ac0a63028d5a019b006e6f0064b803b661411e02bd3252e0b9ed86a04b8c5b61cb706c1b9da54a04b81b012060fc19b166d064ac19a9066bdeac9985b91c5494fc44c5e952ec9d419ea27772f5272b0b3d872a05085dd1b90040183d0669c3085b04bc07ab3c183c0669acf614a810ed8528041a330699419aa3fb063f019ac66806699e881f06901afdedbfcab07b7f2a2810edb548043b6cc20173200db851047a05ec3b6d8e0100b630204e1266b74b97f12f52ad649851a046bc2d904201465edfca9a052f0b83f1504241001a65067856b0e16a12e5a20b2060c818287fe06b941a2b068841abd079462061b0f06f0edb7680546b93c036e1c413e5f614e81064f4a12c128edcfa7b059e8187c26e676873c52b0418fd12c6a51819670ed9438058da53614a810fe583b6e4e01b9d854a04006aeda0f2581964327 0x111ba892830630a3874dc2b04192700b46a22400182152d3650608d4062dc1a236f37ff7b5067fcb93b71042415fa069e0192407f260229676d75ec4b04014706abc1a3f774ca7431905b8c197dca5420905de025d0820100306bb4029d51c10028418ae7fa0688019fa6bc065e98a9106890b283b4182d16b7f2116b16a94881922b8edc5a07aff6a2811f23407fa07e7f7388060a818ab067ec546c065b461c5a01b2a7e35630edca980419fc6b8065d989819f606cb4832325f98ca17f0ce8a0eda86804ca0197336b3262e07ebb9ea86a04ca55d097bc32801fd81e9fcca0fedca80403b7290116206c91ef54f43b72a2010629019f66b2065c188019f006c9c3ae952012fc537573dc5432905ef8c817d3aff72a81320065acae03fae4e010feb96805f855acbfd7e5ed4bf0c8007ed071061f819f06ac7e606c843806ddef1ee03538578386ed7e0036e588140fe41940081bc187c067b85a93001ab206e061ec19ed6a90659d7dc18b30679dae5f8df95f9d7e46ddfe9fc93dc50db8548043ae1520122a190ac1d07fedc219041859c0763201f981a9f8dfd93cc1877067a5a9419635f3062bdfb81afa7b50678defdf857d4bc036e14e010eb85380489baff2a2814261c1bc3fadda01717b59aedfb6168106380bbda98b6e419bc07064f0006406bd1ebd5ac21a042301efc18ec063) (cond (Nat.blt j 18) 0x5c94eb45d19ac19651753250ed8638040062cc19374c18650698c1c920075420041a2473a00974240419d4865bb71681b96dc5b0765bb16c1008754104182d066fcbd5bdc193f0ffb7292414b62ae180673b75ca4b0419746faedc8549041a6d00c852204192401ff41a674ffdcaec4b05dd8cac1a6a097210806dcb106c16f4272edb7549040062882060d0e3a4068c850648018d5d8ff418226be008c8192300edc54057a96816b8196200fec84040061ec187e325068b9d28e800319488100dc655057c8182e5b44070658803721c0100dc8770429c2061f93f418e07fa7f87f65019220648037bc6301fd06599ba04b040a0001913f41853ecb90ba01a3d1f326a2e70648418ffb9edc6a05ee98b8196412a07e071b7eca5a05b9c0061d8184031d48813770689403b6a1817787ee57200dca2305abc6807b47b1cec1bf0068dcca04733fa5421904af41ae72837150e010e434301ea93cc794193a01a23623806aeadf7152811e3327064e13c40601ae806a857cc0372a18156096dca5a04b850841931064d488419b17af232543a20b043439068b820bd19ae8edc0061a41a6822c124064dc49d7fc4a5fb44a1acc18fb017b8192e0a9061b13ac18aa7e4094210805ad4ed03270064d72e1d0a4142f126061e000b100edb8606e3b6de8106a940341ba3060981824060894d973687f4 0x1b6c852a054936dba16c10db62180400e2065a41b62301bf427906a9c1a3b0b857926c337067849d51dd8849d89d0006ea4197a067f018f50e12ab68025d0d81069fc9dc1aa506fc8cf5cfc19a7b73c52b051f41a3200ca72504bd81b2797dc52a05cc01bed068d81ab606e76876293dc52a04032d944100cb753041d11a1284c88580bc43b64c2011740a8099d02912910ec19b406980183213a07d0a60019710b873d06fa8cd5cdc197f0edc528041be72660612652be642ca1b0418a4edc8281096420805dc7e950824100c5425041b32448f13066c61cb282c10019eb0638818e40b024b267069d42a89e8a2e83ba069f41941a41a818774c1a273a6da5431904d8821c196c065a8196616106d060999e9790ab419b063e064a81862061805d81aa80ea0bd73406e0019e90638c2b018e20ae069ec1a253a42aa3613b8289941a7306eaddac1bc7242a19a56dc19a90a412407b13607f43073573312806a9edb61d28156406490192e4716fe00fc7550593728a81edfc76a048f80062f818bd0a90679029c1962066d8ecc1a760097641048fcb803a590e012710964318041a6b0a02419fdfa74309041ab937b2a1338743a10b041ba176164186b0653bb067f41839edca10904c81bd0a850ce1b71528107823022c77f066841a7b3b023d0c02e60dc1129067a89e59b019a401bfc1967)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x60ed50a810765be7200984218040068c84941a7e0ba2bc06ba81d81c37070d5de02066d819ae066b120a5069b01a6e5aa63a6f006ab01be1068a16f10f0de92d52e86b5500490aec1ae907577733c06bc42e41afd06910ee0cecdb365ba96c1634069f818a42ff22263e06f8550ec8548040066e84841be807206be8198ce41b6a0650b2070ccdf8ae01ae677406b070c4bad0ac1a7a06bb8a1c1a462fd543c52b0403e9954106ea41fbb73e9ac11a24e50891a64ae001b7d06e9c3a8bd41fc1a203a26e806788006d941802b41af5070b01a770e10e75a106ff81a63065003ed6f3fb65964106de81a75fa543090400f6062070a8ff039c2f86cc1a6f17e074ed9fa7b040066bc1aef6ddec1c34401c283737750709803b6e50117617b751dc6c1e0e4001bbc066b43d01c2437b3f2968100feca70418e1070c0c2a906adc1c2436f771066e55701a6b0668c19797f706dc92ec55a93672a54a73af2a6066ddaf419f5094c49f0a9019f163100da4cd0cd76fb21a815fd00fec85058a80065d41b6e071b01a730dc542805eabfb150241ec5fa4b041ddba01820fa4210905dc419e9068dc9d2db290a815281d1ec006ec019a1063f41c26b9dc53a049f81aac06fe4d91d9819ae2911c1978065b9fb01b674b0181ac1a6c7a4069a01c0192c0736e47fc76e0679819e4068d01d09c403b215c1 0x6dd314ac1072a02e0f9cf98fac1b6152b060c41aef0019a9068e81a7a46b101aec06ca15cc186a001a2f33a559cd9ec1a39069e4c067e41cb4061e41a21072f0806bec757d5b373b13fedba40905085dd90cc183006ce81b3886b543a061ae90e8196db53a055df6d7a92c1001a7b06bd41cb60054325041ceb068a0ccce66c57b068c01a72069f819fa2fb728726138069a026150a010ed96280402e150c1380065f819e60729419fa072b41cf8066d819f806bd01ae806a981a7872000b75120402e1488100b952204186932c069850c8032e154100cb9550419a3068ac1a696630689f63b2d6817e206789df81a2e06ca01b306f896d853a04d852f43658860156a3fd141cbf0019e7065fc994186306afc0071bdca82a43068e9c91bd9be87dffb6e92412ec06bcdd857580067901bbd5fe068a0010840c1061847ac8c436150e01065f019aa96ba42a05cf425d506010706eecb5fa4b040067c04dc1c693b4069b8c066f8284bf42997b83f1cc0cd92069d0e00cb523048ecc635068854fe5f71528122a5ee229874c52b041a6d06aadd0ed4ac10019eb132066e41bb2071c1d841aed07190ebddec1f01c6257178af019fd068c65f714e8106bc06da5ae1ce816e100edb84043b6e0e010edb848041a28843ba2b05b8db9c7903b610e010b52b906b8213714a81727217540a06d53282c1) (cond (Nat.blt j 22) 0x41cf86ad42c1e55ad001ac1a38073cc18b806f8c1a78069b9ae81ab23790746b2305062b818ac7b0062f01b6a86ba42a0435bb5f1341d30061bc5ea42109041b76063062001abd201be006abc9062a418b906d9c18ad073b818b500ca40505eb01a6a3750706ae069e96f41a726b6069d01ab4068d8d806074b418c186c66586b542a041b73d97fa5b041f25b714e810fd9628041b4006adc2061956e01a6d0a60c18a706aec1c6c06ee81aa90f90743b3001bb906aa020628818b206d8018a606ae81c6b069901a6e061068b81ce9068981ce5068c01cf106dd847e640ce81a7027627d2a027e001d2406ad419bd1a80698cdb81a5a9c1a7306ae41c6a06ee01aa75b606af41a6d060068b41a35070c01a2f00a210505446308cd5d890c81aa25ab1fd27c175067f89ec1afe06bc81ae0341d41b740019b61a60688d8f5e068ac02d50941441a6036b0666a406ad81c676ac069a81aaa073941a2e068c96b9790de4d42a06da96c9696db73a045bf6fb29681067f918c19f4241b7033aa54320905de6d0f28ac196db43a076d3a8ac173b421a061ad0868106cb81b70873ba2b0418ab013068801cbb067e01cb77b8864ba3b041a6106ca54dc1871001aea068881aaa070eda816e0db41a3433f699e0fa16881a3e06ea419f60087631041b3f06cac37218e0106ce1fd8f8c186c068f8193e 0x5fa03c01a70633070e01a7e071ddbb00372e4014b0074b11881a71074c01aa5074e01a7bb63da2b058dc182806ee18e0ae6e5b68ec1108f41aed6b95fb06b85a851b8bf65b71d2815f506ef9a9a1d368ac106d9c006bb81a6c074ac1aa0074cc1a78069f1d93613a8ac1b6d873a06db610e812ee0638cbb4bdc1bb9372843ca2b06db721281012c50dd7069c81c6b069d81c71069e81d2d063b81a70074c41b6cdc6fa5b04d070b57c52b5cddbac1f52a0c14b6365e106eac1aab119f91901abb6e162600dcb60058f2db290e81497b404d2b418ea069c81c6d297b9ba09069b9cd01eae17292c1069d41d281d6f41aa763206e9c1a77071981a73074981a297e106b8c5c58a2e7214a8107099885af036e54e010db921806e57292c1219540a0404a60638c1a6b0719835e76e1feca409041a6672c072069901c3d6a0069c01a6e06e88bf0187a06889ee818f206af01f45a830019f116006cf41b6106d8c1a65070f81a6f6b3069a4a7a9070d41aa3069b41d20063841a671869d9a45165068845a1ee418f106aec5a65b214a8196c853a049ec1b7fb96da5b0418605f806c995ac3d43dc04a0069ac1a6506cfc68d1991e018bd665069841c3a6af00dc962041cff069a01cfb06988187466d06df25b290e810755bd0d7d5d8d8d81ac1aa5d85ea4b059f0006984277f06adc1a3d070d81a65))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x106094022706ad01caf0757f206ca81aae0729c43ff26773006a881aea7f006ca01ab2072ac1ab80769c1da5066c95a55a8ac1094adae771528106c84eddc8c1af72356a62ed22862a2ec069e57b9dc74a041b7c6ba001a3922406cc41ab10727ef06c9c1aa1075801aad072981cac06ad41d6806aac1ab74ec71381aed598a6fd47c46206bdc02e614c197b854a0419b36bb181ae532823332d62b06fbcdf4fb6e7215281b9c754a06e5328ac16642fe32606bfb67b1d2816b66b306dd401fd06aa81adfa01b2006a98347506ab9553f6b44e5075841aa443f47208bf01cbb072e41cea73212d06cc818b846206fa001fc068b81aad06aa41a9f9c1aff06a94247451acd4f90f91c50fc1d605f506f850f13901ca443a066b4186d466460062dc1be746146206cc51ada8519118c006a901c7d06ab9bc81aa80728d8e88724069d8606ef8186c09cc16ac1cb76ab001b6b06aac1aa56397a7141bbd66800b7631041bb606a981ca1722069d0be41cf406ab01d3d06a899f1b81db82568062d01be22f42fc63e2fb06be001f806a841aa906a8d8dde94306eed9999edafddb506af0b963180418ec069f81c774bf6ba33606a901c7f720069c98d54e41aaa53b56f5bb63c16b06bd9abc0068ac1aff1f64be06aa41aa3071f98d5bfd2912d81a6739ab41aa1071e9ad41a6b074b003690941 0x106b8c1da272906b941da406bcc1cec06be41dac0648c1879373070c5bdc3ae5920136800b964404c91cec193d06ae4206d95d8cfdcfd01963064fd9a4196f327001881af20b3060c01b6606bb01ce506bd81da906bc0fbc1b783293606f31c1b602f4009901af106c9c182d0b2060bc1b6706bac1ce406143c2a4071a41aef073a0196906bd41c315b33bf5a84d0a99cc03fb2d012727607647f206ae3fb690241072cc18353a4c75da4b04fc85da4b04037214c15a22ee06ce880f4a54310905bd58884e6db21d281c84da2b040361d14106c201930b6c843a042d8c4201002610c6010b9431806e7b61281843da2b04023306b901d7767706fd818f06ea5755f7463008c81ab9072c8f6f306b8c1abf06bd5feceb4ae01cba0a07fd06cd50a89c9cec1afd064dc1abd081cec7e11cfa9cddcbc1d8f8cf80182f064bc5d8bb4bb9ba439dba084ae12a24006ae01cb16f406af81af47fa06dc8e06b881d7506af01b3006cb8eefb23e96c106bc6e7214e8167306fa01bf25e967d0edc93804db725b696c1008b01ab9072d01e9fdc1b2f06acc1cac250909b1cd41aef7f56ed06bdc193106adc1ce67bb19b8c38038447317290703bd3ba060a41929854ca0b05b845bc48d29c2e5c8601001ab47b806ad81cb10777f406cb01ab0072a4642126973206ca8192e06be88e1aa4bc1693f7290241) (cond (Nat.blt j 26) 0x1db96429072e590a41068e89dfb7f2e6812b606dae5d370ac152a279ca54319049c95d01bf5001b36141dab4fa46592e8ac1178003255b80081bf3006064d001c1c6f006071c00141c71004071c800c1c7300207894006bfc1af9073e81cf20e0060fc183d073ac1b7506f46a2f314192d070f4277b5f4331062cc006be01cf106e08fec1b70073ecbd50881afe06c881db506bb81dad10df0192c077ed3981c3c21cc81b3c0bf060f01b7446906bb0ffc18e0065b98841daf330161334070c0bd8006a901afd06c841db406bb41dac0cdec192b077e93941c39070ec7072ec2f8183b06dc41cf806bdc1afb06c9c9e9e953b01aeb6fa076a818bf070bee5328ec1371333009b8506b06bd41af906bec1c3b06f9c316a00dca5404ff81ae806c91bc9e881bf47fc7243a84e262200306be42e8183907394183706dbc1af3073b01a5190bb5cb41af7075c82d1bc41b233fd084891d818ed13b5ee065a4fe8006bc81ceb06806be02075c5bc01b223f506da8ff01af60b30b9060d81b6e4632364741f53f9061a0196813a1ba070c01928001af70b8060d41b6d06bc41cea067462071bdcac1af5073b8196f06bec1b2d060cc35b91d6b81d2807499a67920187f609e41c2d075a41aaf76b6b8065fc947432b060fcbd41b65fed854904006bd41cf00b6060cc1b6b06bbc1ce80654602a8771 0x41ba0064a959d1fc1ceb0dc7528043076f81dab4ff070cd7886d0025d49014b34eb4682683b653a4ff4be4ee4ba001b6f06bac18018818c1951f0c56457606a94506ee54b819f57af295c81a6b533064d41b7d06abdcec1bfd4a906af12b8ab01a7d0c021d500106bc81a345b9530160001b6d06079c063281aad73906fed29d1e88562574067cdeb4aa81a7b5ea069a54c4193306dec1aa34f6b7c854a053ad6f52946c53a8006b9c1b6b7990612b271a478201a6752f064c41b793a528656057206a855ec1aab075c8187d854ba2b041b767b053656e072818a019e4275094d14c52e12d13a11886b52e4060ac0ab80190c08153322c066f14ab2dd08641001b66657703069894a8192c06dd11cd4ed5b41a7c76b06a801aa6070d0196a7320f5076b01a3806fd01ca2064c852395fe23723d065f9bb159d281287b6e1524106ebc187706dc5ead4c538c1c7b4af066fc8f806935d54711d8886074ec1d337c18666761a706e981a24064e01db106b889d9cc01bf2064c18b49f025f9101baa0142aa06d8d6141db072f06fc4192f26e06b9d78c9dd3b128dacd4881a7106eb41dbc061d549dea41929fecb759041b70014071e4196500a42050418aa062901baa0eb4e50122a65370658c19f327d001ab707088d2a52d106ae51ac019508010076421047077dc1db5069a81a6e17f201938)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x40181be000606f840182859a00141bbb004070e000c1d3d002075880441bab080060a050800a12f206c981f81fc18a1068df6950ca41066b979cb071a17d7721d0a4100bbcc06e98206a774071d8acc7001f41d41d81e8bb81d0b06e957f97fdfad2990a41bab069941ba106ea41d396655f22bd6a3864c52b041b72e5d0a41065bc7a0b981ab500dc52504bd40372884106b8c1a79062d5dbc1beb07194ec48f0c945001d41c4ba41cc600edc84041be37e506e941a3f06dec1b7f06e8c18c1b25da542190418a2062c818b076c06fa18a81ded5f14fb0c1a7a066a8eb90e0c88bd6dfb69681065ac006e07106f7e2070a8193c06df0193666c4272f33ab3ac001b7d07006f06be01b01cd2a9a069e55c958419355a40658d6b41ab306eada85a881c3760a251cc19a921dd19d07c0db13b8706f8c34751e0964b52b053b18e958c00682e206bd81c7e950c6412a55b75e5070e1de402e006d2be06f075801cf42a4fa743290578c1c36777001a11a119c1ae44694b10019c1d794f77f2065881c24001a019424a2495a95f01aab069c4192d6fb43b66c07795db01933001b7406706bc019418caec1a0f577441a705385a45ec4a156957b067e81aaa064b1ed129834af96b754a04193f56f4f21b6070851e52d91ac2ed3c4ee5488006dc81941aeb06106bb8198ae41a018cf069b94d81938 0x4006b33e0660ea0670e66c1b41d786ac06cdd5a41c3b78c881b7b677076f81de0060dc34e87a3060d5df1ad81c2b6eb1a8076865f2152814b256d4bf003943901943a4cf03a03ac1a41ac1d766aa06cd41925641b7967f06ddc02615181075076fcbfc1dbb076b01ca006fb91f419b8066c9ea9ff19c81c2600dc65104d9bb5be96c14ed1c8b97c54b065f615281070a0f981838070c81ae60fd1240984308055a929e10b686c1258e610a810699de9006c1881da447506f981bf4071e12211f000bf0bb0be3320e17c1ab106dac25d0c2012b6475639742a05590b871f6152810eb963804ef4182f070a51fe1cb686c10160b464ca82d42ec482cf258a81066881daf21a072e01ca20ef0074211050fd2b1180a9c182b47bc75da1b0590b686c147800b6424051d82d88420143d629751a040342c4c0ac0ad3220b34c1d3e67206bf418ed67b668066e41b2e06ca96801bf5060941af7191e81aa30c2071a41be506edd1b43a1f950ed2981bef4732a16324754740100b20b02c2bcc0ab481d3d67106bf19e819b857f151e41aa296c874a0418eb66606ca81bf17f306bc54b5fec1b2806ffc03b2a1014ab00edc8505fddcf818756ad16a2744754a2002b87201af8063a19d998c1b29066d15ec1bf0060801b2506c9d88c306ec81ab47f6974ca2b041beb01ef81aac06fa25d368ac1) (cond (Nat.blt j 30) 0x4dcd4ec01281250a912912b12448df04281d7106c9c1a3962800feda6041b6c62f077f598daf418747ec064a13e8e06189fa5af8fb9fad8b81aae0edd8eca5a054d56b97f401250ff37906eb44a07075b81b24068d82159b5ac8366f67d06ba81cf000294490ee16e568df981b6d064e4fb4006dccddc4983f82918e01b666b04e46a36396eeda8642904e941877004841f82883075a81b20068c9adc27e3063e0193e063f018e607a941b6e3a406cf8e8800a130dd04841f019c18e5061c5add89d5c01dfc077d1494187d060d41b2957e57257d001f0a0a02c4883fcdcc907b004210004010840810ec077e4193a57c6a97bf061e81df30647e117b7f4061a8186e06a901b2614029040c1dca410904bb4196c52a068b0af42c17bc2060c14815e55e000f74ed060d4ef818e30030f607afc1a3c06980196a2f74ec060d0ef418e20020789800c1c6a002071d59fc00720f20f50f80760780768dadc1b62064c85072b9ee02068e81a387b7069f1ee4006f0f10f40752c1a25101cad066fc1dc1db94aa12806bcc1d3d06acd0cc1c69eda410907f69042410619cda0dd400f10720f206e0ee074075fdacc1b3e570201a2206ab8183e06bc01d3a06ab0192e1fa073a01c62076d94ac03fb70414ee2f16a5dc6ea5b07b3faa2814e100dc760041e6a066b1585ac75d7a92c1068c7fa904241 0x1003084fc1a6a003242ed8b800c2f82900081ca1002067062b0018b094f40382e8718c2854418c4e418903ad13507180186c06e81ff9fac187406d89bf8cac1bab066a81a6a854ca2b05bbedb6152815bf52d00206e8c00cb062c800880628400b41332423e75b25e506df80081ca9003079940219069ac01c2a41ba7006069cc0141ba900406ea800c1bab00206eb000aa1292c1d7206ca01a3a158c425a8)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v602 : CC8.value h 602 = h 2 5 10 := CC8.value_turn h 2 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293, v1452]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v602]
      cases h 2 5 10 <;> decide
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

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_case4Proof
