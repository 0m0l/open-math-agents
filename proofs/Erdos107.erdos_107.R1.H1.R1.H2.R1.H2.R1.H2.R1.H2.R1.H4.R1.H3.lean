import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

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
  h 4 6 9 = true ∧ h 3 5 10 = true →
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
  h 4 6 9 = true →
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
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 2 3 4 = true →
  ¬ (h 4 6 9 = true ∧ h 3 5 10 = true) →
  ¬ (h 4 6 9 = true) →
  h 11 12 13 = true →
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
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 2 3 4 = true →
  ¬ (h 4 6 9 = true ∧ h 3 5 10 = true) →
  ¬ (h 4 6 9 = true) →
  ¬ (h 11 12 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 4 6 9 = true ∧ g 3 5 10 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  by_cases c1 : g 4 6 9 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1
  by_cases c2 : g 11 12 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,true)],[(858,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4036a1cc1003e4036a1c41003dc032a1d41003d4032a1cc1003cc032a1c41003c402ea1d41003bc02ea1c41003c03b402a61c810020bf002066003b03a402a61c01002b40361d901002ac02e1d901002a43980261d90100207800207d002943880261d88100180032a14c101e00ca8510407002ea14410018003e9d54101e00ea755040700369d54101a00da751040600329d54101600ca753040500329d44101200ba7550404002e9d44100e00a97570400e500c87510400e300b8751040081d400e007e00a875504010c00765330400c7002071002e81e002a1d4c100600c765104010029d94410021000b35c021d9501002c4021d94410000001bc100ba94204006d00987460400ad00c96440400ab00b96440400a9009764604006200a873504006000a87330400610098734040000000f04021d8d8101600fa5340405003a94c8101200da5320404003294c8100e00ba5320403002e94c0100a00a95330402002a14cc100600a753304006c009643604000000df0402950d4100000023c100a8723040000001f040261c901001840259098100600c43240401002d0c9010000002fc1009432404054021d45410130087513040500259048100c00732150402801cc84c1008007321104018014c8541004005321304000000af04014c84410000001fc1008750304000000cf0402590081 0x12760fc96480402740ec96480402720dc96480402700fb964804026e0eb964804026c0db964804026a0cb96480402681b80ba96480401e722409876480401e522209876380401fa0eda5380401f80eca5380401f60dca5380401f40dba5380401f20cba5380401750dc85380401730db85380401710cb85380401720db65380401700cb653804016e0d9653804016c0c9653804016a0b965380401a91e609876280401e409874280402240c964280402220b964280400f909864280401bc09873280400f509863280401b20da53280401b00ca53280401ae0ba532804013109853280401350b753280401b70fa43280401b50ea43280401b30c943280401b10b943280401af0e309843280401ad0e209743280401ab1e40964328040105e400c49001d50d4100698000017c1065432804017a09874180401ba0c964180401b80b964180400af098641804017209873180400ab09862180400ab09842180401ae09642180401ac0d964080401aa0c964080401a80b9640804007f09864080401620987308040160098720804007b098420804017e09642080400bc06532080401610c4320804013f0b4320804013d094320804006f098410804017209641080400e000dba940400be00dba920400bc00cba920400ba00cba900405c036a614101500ca9850400ff00ea8750400fd00da8750400fb) (cond (Nat.blt j 3) 0x1fa85219040163d764219040161b76421904037eedc321904037cca8321904037afc73219040378db73219040376ea73219040374da73219040372ca73219040370ba7321904036e32fa87321904036cb86321904036aa863219040368fe53219040366fd53219040364ed53219040362fc53219040360ec5321904033edc5321904033cfb5321904033aeb53219040338db53219040336cb5321904027efea750904027cfda750904027aeda7509040278fca7509040276eca7509040274dca7509040272fba7509040270eba750904026edba750904026ccba7509040323ed875090403212bffa875090402ff2bdea875090402fd2bbda875090402fb2b9ca875090402f92b7ba875090402b5ea87209040236ea85109040234ca851090402f12afa8751090400ad76421090402eaa8321090402e8c7321090402e6b7321090402e4a7321090402e20a576321090402e0f5321090402bee5321090402bcd5321090402bac5321090402b8b53210904022c0feba9804022a0edba980402280fcba980402260ecba980402240dcba980402330ed87680402310ec876804022f0dc876804022d0eb876804022b0db87680402290cb87680402272640f987680402252620e987680402232600d9876804022123e0c987680401ff23c0b987680401ec0cba94804027a0fd96480402780ed9648040 (cond (Nat.blt j 4) 0x13fefeca7590403fcfdca7590403faedca7590403f8feba7590403f6fdba7590403f4edba7590403f2fcba7590403f0ecba7590403eedcba7590404a5fed87590404a3fec87590404a1fdc875904047fedc875904047dfeb875904047bedb8759040479ecb8759040477dcb8759040475433fea8759040473431fda875904047142feda875904046f42dfca875904046d42beca875904046b429dca8759040469427fba8759040467425eba8759040465423dba8759040463421cba87590403a6edca6590403a4edba6590403a2dcba6590403a8edb8659040275edb8439040275edc7439040273edb7439040273da86439040271ca8643904026fba8643904026d1ebed7643904026b1e9db764390402691e7cb7643904036eeda75290404253e3da875290404233e1ca87529040368fea7519040366fda7519040364eda7519040362fca7519040360eca751904033edca751904033cfba751904033aeba7519040338dba7519040336cba75190403eded875190403ebec875190403e9dc875190403e7eb875190403e5db875190403e3cb875190403e137ffa875190403bf37dea875190403bd37bda875190403bb379ca875190403b9377ba87519040375ea87319040373da87319040371ca8731904036fba8731904036dea8721904036bda87219040369ca87219040367ba872190402e8 0x194b853a04052f96b753a04052d94b753a04052b42564b753a0400cf840090a8057c3ff57f874a53b04057a3ff864a53b0405783fd37b764a53b04057637796a532a0404ff377647532a0405b7875dc1b0405b2532dc1b0405b3875db1b0405ae532db1b0404f6a75cb1b0405ad875cb1b0405a8532cb1b0405a9875ca1b0404eea75c51b0405a2a32c51b0405a0932c51b04057e732c51b0404e6a75c31b04057d875ba1b04057b875b51b040576a32b51b040574732b51b040572532b51b0404baa75b31b04057152f875a81b04052d873a51b04052b872a51b040327962a51b040566832a51b040564732a51b040323642751b040560323632751b0402ff642731b0404a52fd647531a0404a3339627531a0404a1427531a040539875ca0b040534321c50b04047ca75c10b040530321c10b040531875ba0b040476a75b50b04052a321b50b04052b875b10b0404e7873a50b040524321a50b0405254e3875a10b0402e1642750b0402e1632750b0402bd641750b0402f9621750b0404f8321750b0402f5621730b0402b7632710b04043b2b3647530a040439427530a040437417530a0402ad647320a0402ab647510a0402a9647310a0402a7647210a0404e4321510b040269fedc989040269fedb989040267edcb989040263edc9859040263ecb9859040261dcb9859040420feda759040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4053b84fc53a0406bba87e53b0404b7a96e53b040539c64e53b040537a64e53b04047598ed53a04053364ed53a0406acc6ea53a0406ada87d53b0404a9a96d53b04052bc64d53b040529b64d53b040527a64d53b040525864d53b0405234a1764d53b04052164dc73a0404ff64db73a0404f984da73a0404fb64da73a0404f964dc53a0404f764db53a040670bada53a04066eb9da53a04066cc7da53a04066ab7da53a04066887da53a040666c6da53a040664b6da53a04066296da53a04066086da53a04063e94da53a04063c4e164da53a0405bfc4d853a0405e3b9d753a040639a87cb3b040637a87c53b040433a96c53b0404b1b84c53b0404afa84c53b0404b1b64c53b0404afa64c53b0404ad864c53b0404ab429764c53b0404a964ca83a0404a764cb73a0404a184ca73a0404a364ca73a04047d84cb53a0405fa87ca53a0405f8b6ca53a0405f696ca53a0405f486ca53a0405f2b4ca53a0405f094ca53a0405ee46f84ca53a0405ec47164ca53a04056fb6c853a04056d96c853a04057196c753a04056f94c753a04056d46764c753a0405e3a87b53b040463a64b53b040461864b53b04043f3bd764b53b04043984ba73a04043b64ba73a0405b487ba53a0405b296ba53a0405b086ba53a0405ae94ba53a0405ac42d84ba53a0405aa42f64ba53a04052d96b853a04052b 0x1009df27a9da81009d6e7a9da8101ecf2fa1da81017a6a7721a81009bf2f69da81009b72769da81009aee769da8101ea72761da8101e9ee761da8100996e729da810098ee329da8101e86e721da8101d8ba9ff96c101d8369ff96c101cfb29ff96c101cf2e9ff96c101fcf61ff96c101fc5ebea1ff96c101cf3a1bf96c101cd3a9ff56c101ccb29ff56c101cc2e9ff56c101f9fa1ff56c101f96e1ff56c101f8de86a1ff56c101ca3a9ff16c101c9b69ff16c101c92e9ff16c101eef61ff16c101ee5ddea1ff16c101bfba9fed6c101bf369fed6c101ecddc6a1fed6c1014be63fb1681014b663f7168101bd329fb56c101bcae9fb56c101ea721fb56c101e9ee1fb56c101e95d8ea1fb56c101bc321bb56c101bbae1bb56c101b9b69fb16c101b92e9fb16c101def61fb16c101de6e1fb16c101dddcd6a1fb16c101af369fad6c101aeb29fad6c101dc761fad6c101dbdcb6a1fad6c101db761fa96c1013ae63b7168101ac29fb7168101ad21bb6d68101ab329f716c101aaae9f716c101d86e1f716c101cfdbf6a1f716c101a8ae9b716c101a8b29f6d6c101ce721f6d6c101cddbd6a1f6d6c101a8b21b6d6c101a82a1b6d6c101cc5bbea1f2d6c101cbee1f296c1019d2e9f216c101caee1f216c1019c2e9f1d6c101c9db96a1f1d6c100596e721d28101596e729528101afea1fd4ec1) (cond (Nat.blt j 8) 0x4aac9d5ad480feda8807276a1a8100eda55057c94a13f8d990728b9d532a04c3bf063b0e663429da7e53b042e9cca01013913f12c120feda680472c03b5d54117acb7ed5b043fb5da010fea86805cb652dd4a814e863c15bf95d8053d5fd23322bb94d53b042e990a016fd06380eccff42508420100ccd6bc01d4c80172233c6fadcba51905de5da4e94ee509cc4281ed531090404360aa7205344a03ae00feda40431c20ef6a3181a488c5ad6a400a847e0feda98054c4ead0cdbf45872bfb5e815a64e0220cb9d76b042e58ca0100cb54b4e9dbc43f29da010fca868044eea1b54ec15a0001838edfba9a040060db73aea68101997727fa2c10198fb27f62c1018ffb67f22c1018f7b67ee2c1018efb67ea2c1018ef727ea2c1018e727fb6281018e6e7fb6281018cf67fb2281018d6e7fb2281018cee7f72281018bf27fae281018b727f6e281018b6e7faa2810189f67f2a2810189767eea2810189f2e7b62c10188f727aa2c10188f6e7aa2c1018872e7aa2c1017fee7b72281017ef27b6e281017df67b2e281017df27b6a281017dee7b6a281017c767b2a281017cee7b2a281017b767aea281017b727aea281017b72e76a2c1017aee772a28101cd6a772a28101797276ea28100a8f73e9da81017e6a7b21a81009ff73a9da81009f76fa9da81009ef2fa9da81009e767a9da81 (cond (Nat.blt j 9) 0x402e9d8017740fdb7680569402dd50010feb5480403b6d5c1069cbad53b0583f7060cc18233c6b725b54ec106381a896e12c92d91c91c13a018647bc0096322041c402a18d410cb9328051a41c01cc40fdb848055d870740a95c1db6e794ec11b766500eca12e8c68100da73507b68c4241015c003b6e14106d519682d3276192816e807100fa5d8418fe00cb96105df9cd1efbb6e5964107f0fd315b55acecc02e1900194b863a072ebf96c10fdb648058d58df6db94ec10cb63280403e23be404f93c970ba86480402ea1881078603f6e1a01063c9fd43f6e52015207b20cb87480652e1ce813a63ae94ba83a072e354ec1626dcba5090772e142414a6832a50b0590a142c194b832a043250820101dcddbcec41ac0062d01e98a001d4c90100ec1499c983fb6d2010fedb8805e7455ae4fa428cbfedaa05dc432e9da010cba868042886f54d5885dacebc0160061c8186e76a1a8106263356900eda7304e99089f89da1db11e0eb118bb69442415fd863a51b06e5b54ec1b86d53b04258c420100963240432e1920100cba84072ff6a281cbfed8a052d05897c19a86e53b0761b94ec10ba7308057cbfea8a072f6192810073101050e832d08201fea71090425884201b4d862a0618a9c6c1003fb6e6016e71270fedb78054899e03f2dda014a50fcb928043f2e4e010fcb9480403f2e501 0x428f61f94ec10d4e94c0f96ba32a04056c0764e8c4d872a0404764720eb0ea5e20e447a0648003fb6d8100fedb40403b6e0c15b50a706300feb85042d920fed538041b82e02a018a706094b00ed8510403fa15416e11c1802b50fd0d41901942b372e146410b6138067e14893892f139a5ae0ca8153f0c96218041954c18ae0c681069c4db62a04006085b4e36b5067c5cd58e71361ce81062b94b851071807fb00db85304e910d818ac5d4b138019ee732008710304c9944281fcb810906596e06c100193d00d853205ad003f61541010f819607b47625b41ba0af0605bc56e0610b30feb7680403b6ddc17403f72d8100fdba504324035d4c810a80f8016902990f1db841ecc9db86a057dc7ed2c5aa5fec3ca1ae9ce81010d42a9dfc59d8ad2bc63fb96ba73a043f81bd2a9a99fdae1f94ec1010c90b9fa9cd9457e0a04365a81ae5620a757406600fdb85041d41e0e065901867060dc1825143258ca010076321052a59ed8b41d36ffaa281257a86e804290717315a33fd3f396ba83a065ae1ce81074cb8fe5b041c83d11e019e567c4fc4e8b96e53b060c6942c10c94108043fae520194b831a0405700724281bc1b80bc35af97d07b818ec42247e47c676060f9fa028c2fc2a53d03801f9398310842010afc4d862a0618a946c101081ffdc9003b6e9c156b06d42357517b52f07457d)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x13419b653b72e1641168060ac97f700eba82058c850804ecfeb530907fad4c6415bb56d064f404a6069062c0191ce12a91a373ae1a810fdc6480404eb1606611614e90649418ab5bf563eba7219046c65329ca81012d92c81a6d1af560062a032d90a014e5cbda86a0400609539485e32231bf623062c419616e362d63b065b54fc03fae9412602018a8258c05183f72d20100edcb5056f97c818380e31370a80a9edcba59042a929c2c42c89e45e4aac595ccc077e7bc5a23a00628807ff1fd6bd064ec037261415fc0659803b29c8100edca7058a04a94d02d0842011a2edc942904032e5181b4c872a049e1b9818f05ac003fb712010fedc98043fb72a010fedcb8058943fb2a20117f060a03fb2e60107478d5e10648c8b4685ad57f43fd2d54a4b0639dfec6e4500edb5304bf027b25a40ae6e4680773467c4db53a041870068bd5c02b006b157d527061c5dc5cb7fad442414641c186e0ca8648055b5920842810a8a82b51b07136a0a81017cc3d52adaad484186b23b13f2efa86b53b05c9804a54403fb2c410f90dba768043dc1a97bc3c529ce7b9088dc1b598c99d3f5bd4186713e06e01288183a066943ddfb06a850730744fc6ee00a7515059c5385adcba1090418e600a710305594047e0668418b44a20f346406b0e6168cbaed5b042e0029d40c100a7513053c43a9bb53cc183d 0x65320ca81001971dcbe54b042bc03950d41064e0186a015b43f72a2016e865a6760cca0800cb9440418c056a6e65d80a6077069fc19a2064a018ba065818f89e93c93f9aa080715ba62430a015a59cdb9565dbbc0329d1810a407500ca840072f6a128106c0fdcb9805a8cff4c94193b065f4196d0648e5321ce814ec4f8568edca519041a96c58857f42e5042010b9420806531cc68194c872a0505af060ed8cc0064d86066c8032e9181209edca43905ab002a10cc100ca84404053953307506600cb947041d8032e5001066b43fb2a6010fdca98041e9a95ac58fda840329d8010fdc76804b1819f50730611a820186b060dd9cc30659418f3421750b054c1fd86a005357ff060b418330658771f94ec16d5592a2131cca81779001826063c81b018f84fc4f606f00cb6400470621ad354ac052c6a21a11a27e052a5ee063b0329cca0152fba7e53b041826014a4195654306184b17e08182d6f37c00649d4a05f772faa2c1062cc1a21060fdab4031d50010fdc548041852665258c55dc7eb5b0403add541067ed2e52dc037215015c1aa71f73aa1a81dceb76a0479dab9ce818e001fedcba1905753e013f45c98a48dceba8a045c818a40fdc848053e419f3477064d418bbedc750907b72d46415ed5b3a72b51b04193884ca72a0406fa255c018ba013d510fdc94805bc8d895b818b8) (cond (Nat.blt j 13) 0x5990994b732a047cb7e53b044060f805eb06a72f068a41b705b506e844e90e4186b3169c5849bc598183d1c032e94c16fedcafe5b0652e9ca810dca76807b29c82410179418f123adcbfe5b04eb21b2d4e81dcfba8a043721920101780a0dcb868048fc3fd6f48d08d4372a1a017345766e606388ae019a06fefeb521904192ba73b52b0727ae1a8194ca73a043fb252010018fa6c03fb7001068f5ee5c9c189bd58c4e0feca6804284197a068b01a2a00cb98505cbc94ff4fb4f94fdb86c53b05489c0dba848043faa12012a509632080419ed00ba866049dae7721a812c01cc80416261f123e1bb061d09d5bc0d016b4d6fd0780688403b2e94100fecb40418af7ad625065bc03fb2901551801a685018244003b1d54100ec85504fb8fa36bfb16812b526912500dba530418f6732dbfecaa055b4cec19bf0659436e192011e72346785fcdb8ec7b05ed49aa52e1ca81001aa357b007532204196c5a406588eb019e2066c9ea93909ad88bb14c4241015e15f83a0185be0a06891bc1af003f729010fdc868043f69da010c50659d5fcea419bdedc530905990077b5f3064f53a6a1b14ec11b801fc5fcced4fd48b80570060e18e01941938066a12e95e8187600196d61d0b10a20e4282e99fdb84d00a843504806190540cc01aa9064c818e457806188a9018700b942180772394ec1 (cond (Nat.blt j 14) 0x44c01d4cb40067f59841a61062c48dc1b7e07d123062ddae5acd4948cf2faa1a812a82a213ecb8e53b0402d90c410750dcb6480592e0ca81cb4e53b041d01a710dcb428050adcc6810003b2e041065bc1f45ec4f7f72e82415fe6e6067f1bf006396372ae2af06b9418fd060f5ebc193d3337791025f55f116d067edbec18a35b30a00c1bbe6b13200018b8064e9299f1385e45e00dc6428041bbc6af2fe0019a46340dc9408043725060107c06fc81be007a4dc92192d46c14a11a8001bb762806d818d86841f01bae069c02c42608420177506736f065fc180193dedcb7590462b062e2a63cbc81cc03aea0c107700feba405cda532a0a815b51651a5503adca9442811a1018ac5e98bc19375c1d4187994a632a0729b94ec11818c1b140dca648052ca7e53b0589419c4bd929cca8186cb73a059ac0173064c10b86e53b041b4d84197106ea036215bfc9ea86a0418a206a256a80621729170064b4d27606b33f065bc1a3b1770c185cfcfdcfeb8a04389cb01a0494ea85ed098187e017fc1b22dcae53b049cd68a1b2e8e81c86e53b061b29ce81dcaeb5b042e03fb212010f017f84ca32a0418fc6e863c16d017dd1680372a1014605f4061d965005f506ce4186700fea55051dcfea8a04ad57c5357744b061ccd43d017c81b775bc132ecba51904872500ba7620652e9ce8120372dda01 0x419a3062e418b30629cfcd50688c3d038c187d061c4ca90fc3b03f5a8d8f41aab56f22543b0751af1b7067b4006ed59801a7c00ca655041a7307d6b11b30677fb001bb56ae6ac1c3ec3d5ef08a01e8b31b1350ea17024192423754fc01a20195d98998b03fb18a01725727069cdbfd0445819320ca8196c832a041af106b84de85f8aa0ced8b20c68101ab41bb06a900fedc5044bc3d550ef7b622207416a0e4063f8f3ea067e82ac3d08c9c986b03718ca01edca509048bc032e98c12ac0608cba87e07b9fd4032a18810fec868043fb192010700dc64080437190601c6ea83a05bedd84506995bc721f94ec17740dc8748049e84c25320c68113f065538707c006f57610e636607090006e84891be0032e9cc17e51be53d5c1a3f6f35f763f45d6f5b6ca73a04d8c894b632a0492dbb50dcdba5b29ce8153c30d001b7b068ec3e81aa5070acbbc3b86f9f95fa42f1e8c494032a19010ba863804add88cf1b25f75018757bf1b806295bc42d8c820100b632404c9d442810b6210804193b1c021908c16ea3390610dcb948050b5dc4d918a6146815f20dc962804dd773faa68143a5300638000ca6428056dcfa86a0773fa9a81436530062f0006dac2818dd7d41a2b0ea069d41bfb0be7b90f500cb6460481a216bdcbfeab04e7af3a5161066d4197f0666a7872ba1b05bc82b9af81aa4728))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x51ad2e4e8c324707295f9c2e9cc601067b83b0006df41825060cc616e13e01bc01944e48fcc00eca55045c818ed53d76906acc96ed37306ca41aaf6f3767065a48c0196f065841aff3b67e326a12712b12946700dcba5052d3b29c864137d0c1b7906084182f0fecb88045a44e4084ba72a0448c372e120132c136dbfca8a04594006fa5b843704c05a84a960ff1686eb06aa41b2906be569c18ed7693b2fe53109040684b85a01bb106ab41a6749106bd440638c182d22673f22b3ac071a01c6a66b40223b0ad060fc3f01fc1b5abd6941d419374a14b13b83eb667068cc006389cf81aa806ab14c81964225060b01bb012d1676e236800ea863048f81afd064d52c5edc3fcefc18f107d068c42c99941cced91fc066c0ea5c59420f03a4067d1b8018b412273c66606a9803ff068bcd06bc41a6306aa41bad584a8590600cba86042a01afa2363600ce9ded01c6566812846a061f3fa9c8641739070e01aa30bc00032e958106a941ba9066d46c819bf06a848e03ec7883f403fa068a98f99a1706a901ba80600f36aa1819b4066d9ec8ebd1e08b0443e462481f16a31ba9ce811b5fea510905cc019f2069f19f80064ffa9fd4ec177a37400fd41a250c7f4df81c3a070f18f58fda843fb2d2010fe3f84600b5066061c9ad06c1cc0cd81a7a67e01ac5ad4a138098fc2f43f88907e8182172d (cond (Nat.blt j 17) 0x100feda50403faa10151586eb53a05d8c19b95e15ad4a1fedb109045f94cac42c117c0608c197f001af84c2a4211501ccdcc41af37370628c6f06a819af0fea76805698072f06bc422a0064cc6f1ea4fe0072e06bc1cd13f0f434069e003fb55c1681af353f20599bf5bdcebc6b3b6fea2c10edb6480437a53f41bb068ad79d090a27d24b523edafd5b052e9980da80070b8ac4192b0939c1a7d3fe4776610c0070b4192a2b0507989e88060bbfb6946414bb63d3670074d4e01ae872c56006bb01be851a00ec8510403b695c11332b843c0fe8648041a7586ed53a053801a222743eb2a877c6ec06490e932fb6a28101c881ae61a516b16c27179413a13c47a165066c018e656c3b272000feb55041ae106895c95de41877065ec19a113d0913e8067f5f8c3ecef4026f0729494c22c68c5a84e1c0003b2e84106b89bf01abe72252e0c4ac03ae94c125b95b9da94337d165067ec43f426d473014d10c81a6c4b826c2a06e46e637c3b13a3001abf06aec4c9a8db8db9458cdec206626b6a1471071f818fb261773014c90f32e3b56c1069bceb9ba4e80ba92ed28c006af139099dbd81ab86fc1403fb71c100fed5504fe88d06c94b94981a3e4b2069a01a663e942c62c1233af00eca53051859ec18f53ec071e1db419f323b001bae6f40098422049881ab36f706cb45d8984f144ac196d12d 0x48abfb6e8641fedba090418fb77b7731f0b9ca86a0419850609836d8ca0137c46372b16b6de00cb94204b8c206998183607d1007a506a8c186b06daddb5994307c01e9019a47e807b0db874804062c0da864805d84a6e100da864041a68066a018fe063e0036ea04173b7fd06abd1ef2f6e1a8106eb81b640da632805100dcb53041ae800cb860041d31061869b2d4e816b40edc8680419b136e621435408fd191fd44c91737480071fd8883b6a1a01071941cffb69424154036e95c100db75704bf436ea1a01063c41beb06a8c7232b6a1a8108076f071dc41f67790db5328041b3606ed81ba606681fd90ffed4c4241001c75063b01be6069f800000fc10edca98057c818e446806ae0bd9fa819ee19cb99d9ca0d87276dda8106cc43b7252010f07e61230ed642805c9fb7ee9a81025b6d4e816a0067a0501bc6532d4e8100dca530419e5edafb5b0407657610640700ba06ca5d8c1b7f06c95da532b4575481aeb3ba52d2c1cea06ebc1b39201a6bedbfe5b04306999042b3def0196876e143b61d20101d80af61b6d4e81edfba8a043b61920101d88192a067d0182e7b6dba5109050902fc1a3b233ba7d53b04073b6819883b056d068fdb06bfc2c092aa73906bedcfd49d0fc1aa3085a13f419db8c68d2bd394ad8cb019bd6715e53f44a5002bc82a956a73806be9cf81b74572)) (cond (Nat.blt j 19) 0x134db41aa1ba7f53b0418b02e40080619c1bb159fac1bad0619497418e706d841bf7061ac1da57f116207d06be457c1d49a0193b7b526adbeca8a042fffb6e1641063c41aa70688569c18c1892ca52e14a8101fa527e71440618c1bad0a90ab0a806ea5fb59bcd9c036ea1815e8063e89941a60edfcb8a048d007e60963c19ea06789f0b9641afc364562066d019ae06bc829429c1d819c1baa06bd01e5fc01fc2c41c30061e018a2001c757e539f8c1ba57e906ffcb074bc1a63069a4334c441aeb363070ec1af10750766670819e90a656106bcc1e1fbc2c02c41c2f062cc8b01a2f001c747e428d7e206e91fa01a682c1c3a074b9006bc01d01d5998036e954106ba41bfd06b9418b7060ac1a61669060ec18b306fcd2a802d440c10ad1c1f43b69da0152b5e9a72db1b0403f729412e92f72e5227667ecfda8a043b219201001cb8071b01b7c7e006af818344a307584183606e8002e54c81068fc032e5541070c01d24181ae606a06b101a38152f01b2200fba55041b376f16ef07107b3aa06c07a333001cb463e741b7e6f41c02e14c810748c1d2106ae41a35068edafc03ee15415e000cba5505985f4b7edfa86a041ae012d066e01afc0680ed64080418c182d060adba418a75ce911e819e763746b27506601eb9706de18e1807a063e83b6d4e01062af6faa1a8106c90b6bb6ff2ac1 (cond (Nat.blt j 20) 0x1061981c2206180b8c1c24070a01a6a062c03a04e80060ec1d630c1abd2e2061941c230728c1c73069ac18e352cdc531090400698418b90708c19f92ea07521080419b007391ec0b9d8531303b71da010ee0edca680403721c41072c41caf7a9065cc19b52e30eba86804e47a0be520065d818b2ebfdcaa054801dbeb94c53b050cee7aa1a81b9ed86a059ba19354ac1fed5219040068d418ad34a8d498af9ddc1c3f077941a65076bc88c1bf506fdcaf1e95ba419a10e3fedc50904d381b3e732c50b06a0b146c1b9dc76a0419a972b0dba8280402ea190107f0ba6328053a6dc73a0652ea0a814f10628836990a010bd777edfca6a04076b06fa5af41975065e5db4a0b806dbffb714641fedc759065b71ce810618006a10a9101a7b00fc85507b6bf16c152173706da4076696dc53a07b7f2a68106d980063d41b6bfedca590403b7294123277d063fdf953b83b6e52015b00018f306bfedba59041b6c06599f88d1a8063f96d000607f54c19c4063c41b6b48187106eec2d82dc50b9064fc6063ec306fac206907f27206595efdef5f849d0fa0c5ab0aa16c0a7063f469d6cc00927d1061c01bba371572382a41b220a601fd5106500fedb505d3c186e06ee02cc03fae9c1064edfc42cc2d403b6a18106ec8186a7f61803b72d0100edca4041c59c82a41d754b706baaa1bd4ec10e226c7b7 0x10b1edcfa8b04182906ef40071881dad06a681e3e2ffb54c641404bc2cc1b2b061853fc888bb01af547b06c95fec3f97fc1dbe073841c6706ff55f01c7f0668c2b41b44b4ec87d53b04706480612f42d141ba2065a0193eedaf53b05d8c2e5886015aa96da32a041bed0019783ea10006bbdee5ebc1beb2569cfa5cfc1b7d001da5428069f85e9699ee01bea0073ea7ad063c45e40070e0180712606bb11c9006bf1fc82a803b7154100edb55054dc188036e94417a9061ac5c5ec52ecee120edcb48043c6d31cca81070e55b9ec41be357f069ddcdc18f306dd4f840070c8290a06bf018324f01f3341ae646c073e81a7a06791da019b206bc01aee06de10e86063c8f815841dff0c3bd6d81cb256d065b81aaa0945787fc06f9801f31e46ad3e201ac01bee1c1862060f83b2e52010ee468ecbfdab049d4af8066f6ad201c330ea1018633af2323e53fb3ea1a81060803b190a0100aa4fd8c3e2001d73075b41d74061ac1ecbc80214c881070e81c38070d81874061c81c320ca8328041cb1072841c2f070b41939063c4186d0e42b20eca8680432a18a010720edcb9804b537db53109061ad4ca81060893803d12c81ccfbd18c3b6e1a013384f511cdc5fd5310904fb3b2bf56c13b7001860061881c26061901ca8064c03b0e853fce83fb54c241739b87d53b043b6d8a014a73f94aa001d64))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x721b54ec1139001e79071e81de806ffa532e8a812ae8b546c15b2fed5109040063c032ea1201564075ec1c750778c18f30f906fd59acbedbfd5b07fb6d4641fedb759045fca06d80192e3f500dcb710419a50658c1d2b5b2079c108e532dce8110193084a732a040063a018e6072a01d220f206f881be606ed83eb29f54ec10c94218048076e8653b1a90f906fb069ffb6d4241edbf53b04698197400b7503061b6cca81066881cf0001bbf00dcba1053a14a030018ad0629c353f33c1bd1b2646cd1001de106ee01c7e463065d0e065f8f073b120ecb648061ae8ca813d4f161ba001c73062d41dbe06c9d2b43941ec1ac1b3d061cc1e6f2fe5314fc1650621617134860cb94280443f54f8088073b0fd0ea418a843f522001dbc062cc1e38077c968159423340e25a352107143f0649c1931073ec1d16912c80062d01dbb06298187c3f113243e06ad06c06adfb06b0006c3730bc308901ab314192f57e001c6e070b14b84f01b224a8078ec20628032663f10018b1077b8cc0bb02f86b42e81b42f0192906a0725214f94fc001c2a06288187a061f89d12944ac5915b059c0071ac18af1390bd06cd4186b13d52906bfd2941bad35dbc036e8cc11c19cfb53c04093e818a0061d86984b06940076d10d8196764ba32a046902e44a00076c9f8c4d90d01965065bedb68ca810cb6218040 0x1074841bb907bcc193b075dc7fc1a2d1cea83ee192010eb864805ccddc41a7b06ebc4a01ad8c8037148c100dc51305a9419755341ee5314ac11340ed003f72e2010edcb8807f7144241130065c21b71ce8100193206ab04f01cb6070e12c06f0036ea10137f07897b6ff16c106406506bf81a62064b819aa073c0eb41cf4064d019a806ea01d60ba7c53b04df019c5a419751f186db73a040064b44dc1da1072cc1c395a2078846f49076e46f83b42f41baf06ea418eb061fc3c48070cc184188196f063cadb76a0419a6181aa0063918901cee071d0197296db73a041829062853f03b7192011bcc6db73a046f25318ca815ef06680af46f018e21bd002070cc6dc4c430e70b706e8c18790eb075ec6e15f41925075841ce7067ed8001926130070c80372d5c10e50b506e9c1cab077e55e81c2f069f41af13432ea0a0157a065f81922073a01d3e0739019f8065f36e9c86415ea079f01ea8079fcbcc02a084c1141b7806dd8243a1bb7320d1c4006dddccd9d41b756f5181b630738cda7b2ff56c11a1f2d4e81070bc0063f81c2a573076a81a64069d95d018fc57e06ba8197807388036e9cc106884f1ad5f41199c006dc81b705bc72e6f02f8670160364ecfba8a040063e81c3a072e95bc1ae6065c81d2a074d019ea00dba75041a271be576441b3b18032611c13600edc84807b3f6e281) (cond (Nat.blt j 24) 0x10738dffc5844c41bfd00dca82041ba0067e81d64078801ab8065f99dc1dba075801bf606fd01c7e560069d018419f807406ec199d3981f2510fb05a5af0fb419827b07726f0755ec0065fc573b073bd9c8213967d064841ceb00499ab1ee00065f41f2210ed81967dca7219044ac3b29da01001cf006de819f4074f81ae41241f13ef1254fe7aa3e227f06581da95adc9001ff277065dd7e40067c86881d04e04a02074d84067c12f80072e419733e306af43ae1d201732668061c01bec06fa9e99da1b993571001ef86eb077d41aad6b106afc5fc1c44d44941f2b0739d9a1b9437a5069ec588b832d354ac100e2fa2be072fd9c7b3f6a6815320618803a3064ec19e763b001bbc07ab419ea06ba81a602fd076a0260c82013bf564064d419e3639001d6f00c5435043b71520112c0edca88041eee067941d2f00edcb2043fd60ef1333b7302068e81da40768819681bf0018ef06ed6d321ce8107be372944241066dc19bd07b8ed329ce8133600dca73041a6d069a450658cb0c1bbb06ee5dd5cddad7aff2a28153f00196163a6af53e3b9ebfdc8a041a7c06e1a6003d079ddc4407100196450f077b01b2e069d8b91fd1ee819019b812006ef01de20699189d2992069e01e7b075b01d2207bc9e07ae41ebc33010e8c3cc7981a6a7700f50e51b5b4ca82a041d77a82d51b041a2e06e0019b7 (cond (Nat.blt j 25) 0x41dfd06adc2dc1c371c7b459819eb077cdaa81f68195a4345ab41e79066bc1bbb0edb848040067841cbf481f27070dd9e899c19bf076842881dfb221067a45d8dc458c63f3a7dc53a041c26532c10b041aad00f07c919dc99019bc077e01aa600fda55041aad145c84fffb70424153dc50a04031440410019b9068cc1d7d23f066dc1df306aa43ae9da012eb1819a07f4eba510907aebf56c1165068983fae12016c1df32ecdca7209040239066c41e18cdb7ab00dcb85054884f07d50c41ce2dc872190401ba078c01e2e071c01bb006be8182e06ba01a2a170160381c323d0526163329339137065b01dbc075c81f62069c81bf606f80290d074985941ae6065c95f5684b15f80192a081c2413c139068a01f356770018a7093fcca4fdc97e34e94710689d9d801390ecb868044dc1af342c67406894d884ec18a3140078b01ae4060a85b04f0c52206eb01a26241d22078a84cc1d6e06fc81c6c069b8280a2c5841ae257957d1c1af807b00edba504196d27f00dcb6705b076d81f3c06ee81f2637a06c90ccc1af45f90ba061f018a206d0c4d44d06859c41a2233f13806283b3f69a81013e0fc32fb61a8137b4e166e067fc0c9ed86a04e90187d7bd06fec0078881822164104ac1d6606fa81c64069981e2406af00372a00100edc85044c81bfe06e887dc1eb7075801d782c19fa553a00 0x112f66bdcb7509072db54ec166d26506afc2d8c42016e7263079b17e41cfa06b88584a731a04021cc4c1077800067f4a8c19fb23d07cc9ee41a770778419e953606795c073dc295956d1292612600729769fd4ec106af93c8022517e06bfdad1eb45fd8e419e9064bcbbc0067e81df8074f01e742ab341832069d01dbe2f700ea8660418e300ea646041deaca4d53b04032950010ab0ea63280729b54ec14e11b81fe1771a4065187ed367114406be1ab5ea803729441076c41d696e6065fc1a6b769064a43a85e01d3b064945c5bded318ca81076d01cae53806ad0073d0790758c5edeb40074c831fa17300b984704e66c060079dc2adffc1af706bcc6881dc19ed0ad0b5001d3017e079a1f07cd019f6071901c62073b1a9d227473a067b01d60078a01dae06b882bc743a7aa101a6806af81a66076c9ad4327f061981cc1c6a42743b5e90b4ebfda8a040741f326a5272067a81e2606ad05b91493001d2d701f3117b07185a91cdc1d3d11e9d0dc9c419e9078947d45b819f306f941bb1068a5d8c287fb70c6411f13c03714c012c1e3306add8b81c3501907cb81c3e6a126e067981da8073982f01c3c307c85ac19f0181a600c5f4816a341e3200dc532049001ee9067895b1ac019b2140372e1c106ef41bb9079ec3b21d20106c227534001ee607385407ca41c3967c269067841da30a4))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1068982e41e2a53e068806b819241c1b7e32d00ba73304032e9981075b1f8802dd8d811a11a22f817e06bd40372ccc194cb32a040069881a60078881aba079c81f777fe06af01e260751f20b36b766a142068a92fccd41981b667f46a017b001a610746b666900ba764056f87c01d3a0b12696a85c1af67f206084ba32a041b630644c1f839c1ed6bc5aca88a8c007f8e52e8ca810689c1af36a5001b2c06f2661ec072f819fa0ad13006cc15d44acf80994c803b6dda0106aaedcb546c1141dfc1a0068e01dfa06ac9c852e51b87dcf7a00ecb72806532dca81fecba59051fc006ab039819f807eedbf41aae077d95c01a34571002983c45bc1ce5ca7d52b041b3807dbcae81df6068c81af6077d03d41aac46d6fb001b2307ab4b901aad077dc198186b063eccc1b7c181a141eff0618c5b41ce30ed1e60eca838043b29920107db01aa5068bd929cc281077c83881df04a306bc81aa807d6f70f146901607d901888e46c81d3506aa41867077cccb176ee9b54ec107aa0afc6f81cb0067b01fdfa878d42b4201a2c077b81aa648bc9aa41aa21c02e18cc13441216f40ee5b107ec8a1710bdcb7d53b0592dcca81001a2a077a9d1ba07b16a67f0cba648041cbf2ee42406bac0068a01efc2ae068981e320eda838043b6a120126600b8642052882b43ac1841d2f0ecb768045a15d2e3b54e81 (cond (Nat.blt j 28) 0x41aa024cd01db017306ff8fe41afe4e76e52a92a84e6064c8ab0bf800e8075f4030840c106cb3b73d4ec100dc214040370c901001eb8069f1384a8fb73faac1068a41be53f957d001f7f0ed2a60c1eb607ad01a7a3222f106e808c4182e1780cb6408047841a69078f47fcdccc881af1620068f41b3d06ec45bc0076f01ef432b06bd01e3e0ad0eb302b0716e169182e4a85bdc57f000edcb00422ff0a9069dc1f2106e844fc4dc0076e83a4a06bc8516c167109fc1e3c0ab0aa0b76f50dfb87f41e6e0662c8a0282e265c53d52b0419e923b06dec182d078d41de906bbdeed6f44a81e391f41f00039c1dec220060b03f81b7a001b6f2a50eb27e077a4306de41a3b53f666328060a4007bb8c9429c9f88901cf6075b84078d81faf068b019301ae778076f0306db8a909cbdb94a04bad4f49f0c99fbc0076d01f750a4078d838c2c49e5bbc2881b761ec060a1d9419a82f95f706ca01b321ee1ed001e350e206ccc1d67074b41d2120677563c278076e42841b750609e5b69ce81763001f72069bc1b3f745fc03b715011fe0a0908ec1ee82ff06ba02842fc1fa368182a2234c606cc01d645f315b8c1a306b60c1c8d881b72b6da73a05ffdaac0074a028272761a833f00b8503041df5009d01d2006be01d701a6001a691f90758c1f7e060947f80329d90107b88be41ae2078b01ec9c81cea 0x40081d7b072b41b731a13c4c01df906bc4006ba89e81b6407ab81bcde81df6501b6207be9206ba11079c94a81fe2069b8b98bbd490372a12011c1de91827a506eac1dbb075d46dcd3ab001ae806d278181de2068077a01b6207ab1006b98f528069b0bb54881e7007f801dbeca7f53b041ea92c1df53a930ad8031d40c106db01ba686dc32a041ef3001d7c1b606e987f0006b8c1a01b3d07a9cb06b84a5230699cba0183b4fd341b3b3c1981bb3373077bd0e09ccbb41bb71a47aa0a1a092ea06ab53f13d499f2e944241a72c51b07f29c8641a72dc1b041b3500dc51507b7f2a2812fd079fc1deb2bd87dc53a041d34001de71aa2e42e306a8d4e0009f101b3206cd01e7e26a23048bb0283f076d1e84006ad5e0c1b3126912a4fc58afbfb7282410a0f41eae77f065c88981e7a06de81d7406cf08b90e0000fedc3041e7642306ad0aed3e4006ad41ab16982654c1ba906df43e81ba50fc00c530504031440c1363076fc6890a01b2d079dc1ee507b8dde85d02838401ab12c1e3b077953cc1fab872c51b041a362ae07bc082b700dc71404030c404100c3103053a41827a72c30b04031cc4413e44e607ae4f94ad2e1f14ec12b4326010381b7d873c51b044079b0038ce41db51783fe06c8d2d00372e1812ac2b000c06c841e6b068ae18f146c100ca51304aa9c8c1afb7fd672077e40)) (cond (Nat.blt j 30) 0x1074d81b761ac43a77386dc53a0426d137d32c002b41d3c06eb08b0dc400ac1c01d441c1101c3a07ce01d70071e0bcc186786da73a0423282e907a941ba71175b6074d41b710b7435002a4f9c192e06dc01d344340b6002a01d6d3210a49c1e3d109941d3f06cc52a41d6b6d1901fbb07ee568cde018e9074dc8b0bd8b9ffb72864107a881ba400298bfc2925078ec014840c1262074f01b2e071075a8187207ad86fc2841c261231ad0759828240a4487071c8bb4fd7fb68424142700dca13041ba050b8833212f1064a01af207c88183f07ed2597686c1728001b2c43e0fe0638018fc07b801efa7a806482d97686c137072657b07ecc030917836e077c2e729d2812fc1a2001b60742a51b04006cf81be6001b3d632001b3c070b0006cec182c001b603a0001b3f060d0006cf8790006cf55dc006cf0694006cedae4006ce9ebc006cd52e4006cd078c006cccec4006cc9de80079cc03b66141001e7300ec985040079cd5f4006cc00369d881001b2e00ca76204006cb1cbc0079b44f4007f8802618c81001b2800a763604007a88025d8c4100282600c75300400a08402594d01001efa00c743104007be0029d0d41001ef800c643104007bd802990c41001ef4008643504007bdc6a8007eb402618981001eab6e5001ff4573001ff4677001ff2007531604007fc59cc007fbc01d4c081 (cond (Nat.blt j 31) 0x107bd4607284406eac1f6d070941fbd061d029320ceb41b818f9066ac3bd3917987b1ea2e1f70ec11e007b800181cf963627f27a3fd076b41c253b532f06b841abb06dd4187e06594ec80066b850a0b98d49f8032e9dc1074f41cf72783fb16f076ac1c233690a19c7e90bcfd8e9c1cad3a9061f0193f06b941ab73b043d5bd0708418700019ac1f907f881ba642e3f53a83f606b900081da907084d9c1cf50a1941feb071d57dc1fe13a506e9403b03360bd1028ee078881dfe2a200dca550403f2954106823a0e812707ac81baa1e91e6071c94077b00242e81d7f0629c1eeb079bc2cc7d0807c0c1e4ea878818fb075ec1d690a0e46cc4b8c891ec18f9064fd0f41f39061d8232806ca41feb7601d95c0075f8be1307ad01bb60060a2d8240193d0a0d4c077a43981f630050b7075f0207798784707d88b3352f5064001e050b6075ec1e6b0af3a906047732306db41b6947307fa41ab30819313342f507ac41bb34018c1d610779c38c1f6107ab41aaf001f2e7bc73b632a10b055440082cccb02932079a0f270075a87b41b3e384063c81ef20c1932064b91c0e8c4c16b9ee81fe6070e0032b0a4c42c81e67389bc9a8fb8fd001eb063c0ca829300b107998d26e269071f81d381f01b5002c0b18ca4292f07994c26d0759c1b3907c1ea4b1075cc1889070fc1f3d15a00eda8404ff818e4 0x107ad43c8192943a07cf41f7743e57906ecd0fc2833632810b05e96d97286c1fdca1090402a040c1001de26e76be070902bc0251801fa1060c4eec183b72f06cc4187308011894dd41cec09b896b01b6e06cf1a801c38001d294f200feca50400a18c1d31074bc1a6b0789c03729981dbeca6a0569c36d90a0106ed01b7e073b11981d3607ba1b916b41c2206cc8022c581dbd074a5998dec1c352af07dfcaa8032ea1c142c068e8206bf998c1abe3bb62707f9918018ad3720a5b01cbe065c01a36077b0f858e418a1070c818a046e06ca0ecc050de5990ab4aa01a3307e076ec1c3307df48a80372a041074a8507de893e9063f01a2abaedc5a041e10f41f2907e8c1b7d06dec1b7f06ed41e2f060d82801f77066d41863070bc7af2a188641061f5ec652e18a81002c4f37463f2a82a3068b81d22426076d828380a0e889429640e3078801dfc077d01de6078b01b7400fc8750419b71f2062cc1a2f07bec1f002e1cd01081cb6066c10e06b018fe1e606ec01df07ad07dc9ff81c2a061e4030dc41cff63c2a52a0423068ac1b711f0068b41db3070ac1ab31620629019673b8630061e01c2907dc51941baf3fe00b22107dc81dba0c1f7606ed01ff207f881f7007006d06ebbf14c42414353af00807dc0936e6392a227d068a01cfc420076c07fc1e2600c5323047bc19b1077a47c818b1)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x7f72dd641075881f3e4bc076b000770c1e7d0a5b9896da83a058079b832e24215bd300075072a5567f596f172e536a0a813ff01e073065ac1f7b074dd97654c037250814d401c07172b072956844c0196907de418ed13a2c1a7b07b941a6d638073b41e7d063c9dc771394ec10a6bc29ad0c1d3459067a456dd257100dc940056ac0641b8196607dd81ca213707ea83b19ad5dc1e7006ad09b4da73a065369ce81061e0e06598907de8283a301cf67f3fec5109041d3500dba7104032d44c14ad071a41d7d1c1f2f00dcb7304006748193f07dbc29b138196107dd460e5664079a41aad6ac078cc03b2a0410639e5361ca811f67b21a81101bf27eb074b92a01d7807ca97bdc9a5b2dce810718c0062351b51c8193a07da818be079a01d26203658ca01d9ea86a043fb6520194d873a04297d062fc1cba07bb81ebc079f95f4186e4a2dbaea7b041bb95b76f1edcba09041f2e072880181cff06ddd5f1acc1c6b01a079801866062909066a829770639dce99fc1cb607ba98dc1ea457b019101d3f06fc4036a18810fed868041db107784501600fedc20403fb710167101306fac1def630077ac1eb90fd064adaac1f3b06dbc5060fc187db4d873a0419a20a0d01fa2062fc1ca87a9965ca1b041ca3edca10904006f9c1deb62c0f96a7077b4183f62006edc65a906da41de76e906dd5bf81c35 0x15f15bd5fe061941c3c063e98e9dd0007406ecc1cef063cc00a90be781cf20a0f180a2c81d680a0e01cf0077913d120a8981bea4c1ff813b6419e60eca818043b2a1201dceca8a04296507af419ed00dca46041f1ad0192406c4a907ff9bc4296e060fc1da42003b71c410c1f65072bc193a3600a7e253714e81002882831073a428a1073ac283586ec73a065371ce8156b0a7d14e01936074c41f631ac07bd59ac1f7bdcbea7b04007e17cfec750905b93b1fed6c1074b419c1ee9064c98edaa429f094dba2a0402a08441067ba2c51b041cae07dd0dfd8e40079a5bc01ce10a0ac0077079915dea3b1da810a5072fffb1cc64100eca82042827a86c73b0400720a707ab45c029f1076b428b9070fc1bb107f06f072ec1cb92828bd076a41aa75727a2079bc2841ea5064a1e9c29bd1243f400edca10429e56300a3a00372a581075e41fad066fc3faa5201a94c53b0420636ad0605ea06565042e00288fbc03fb718107a9c2978097074ad7a0286f2ed301e7900280fb41ae642b6080728018ac7b6fb2a68107eb41c2d060988075a41f654e3076cc006907e072c81da40670680fda8680459829e50a79c197507e94d0a2e41ee1069d7b69c8641eda731907b61c8641073d829b0063edde9890807ed99ddae168c1ae01840a1a01d24410952b4da82a041c79062957065cc1fa70709c1820) (cond (Nat.blt j 35) 0x1727066a81a6d0659c40a4fc1ce5079ec1eff07aad3b1bdc286173400b85130418a107a901fe27beedcb10905bcd68400fa0e507a07ae07902a3e1781777720f5070e01e706f4068e3f72146416f2529071841e7b17a0f06ea6730728400e31e277d5ee079d9dc05d800e21e007ca41dfd07152d06b0a4ac2a3f0708c1b028710a3ac2a61074ac1d290768428750b7064c019a40a3846f4977c5ed56deca5109041f22074981d20081977075c878c1f3e627174003d4381cc8292977a0a1bc2a34102937076e41f3d077ac1a27075c5bbdad05f5bdc317f4786fc063c9cb36ffb2281003cdcc1ff54919f000f20bd0a8c5cbc286c069a1ac8d6ec0a4e18c0032e9c41077a4032e1cc107fb9a80192a002e83bc1df51b807c841a54941d230a1b402a18cc11af0a3881d780a1a01d200a8d81bfa063067981ef40a3901b803fb15c100fdc57041ef807beb69394ec106dfc1966381dab0e6169069840372e401064d0718196b0a8a43fea7309041bc1a2b2c2ac00e80b306781ba5aa01ddb882a81a2a06aa01f207fd7a70d8981dae07eb003fb2d41002c4186b6b2064818c1de800b00a18c1d6107dd46c81f25517d81a230a5dd7893d41b2f070b4186a0718418ff63f779003902bc58828620a8b01dea4fa6403b29dc1dbec76a0767b1da8100eda71053c028820a7fc1961074f01f701ad5ff (cond (Nat.blt j 36) 0x47d43ac3b018637a922c073e00329cd412210a2dc1d6b0778c29233e0074ac7066e81ff5072c5cc418f7142921076dc1da7873b50b07f6e94241fecb509046d81ffa3e2004810d051b53e107fec61e1b2cca81075f800fe94da72a04ac08b36eb94ec1076fc6c41fed22872907fdf72f94ec1edcb50904a9c1d79004b803fb15415e6003dc1e320a9d82a741f507cc81f3e0a88c1c380a60a48028a65620a10689028340a0206f41c7800c9635065b21ce810f0078886a1de41a3c72407cb02838141d3c076d028f4113989d4ec41f6e073f81d20233076980260c9814e0066a9bdc7fe5b05407cd000a0a42827068bc19f90779c1aa7067b41f336e6001ea007a889c419f80a09801250f01ee07cdc1e2b07f53b0790a4e42a6d070c41e819fd0a0b41f2b3c7bc1fab07b8c1e7f3829490a28c71a31a277d120071ac1c69079ec1a6100dc64404037210010fed848041eac083943901a64068b8286e07a9868c3e5bcc1ca666c069e02830067f0192e0f10a4901d78061e41d740f20f3004843b01a3d1eb7790719c1ebf07e9c29250a2c41d77061e2e7719281075c8196a0f1068f81cee0a1a06883d1be41ea21a10f76f167a072a000ff0ea0739c1e7f079f41f21068c41a27065a43853b82d01fef0a48c1cf9075d41d71075afb6e84241105f81fe407a9800fd0e80a4c460a9847981f27 0x42ab67b0073ec1da16801610a9a4282a0a0819e2db20ca8106acc36d886015a4077c81cae07789a94013e7e96bd0a4f428ef0a9a08ec28f166967c061f4f9c1d2b762075ec293764b731a0612dcca8173f6eb663067c81ab100ecb8504282467372f73876a005bc28d8a0000ec532041f79060004dc5b018428e8402a612340a3a81e3051da41a7e0749019b60a58028e6077d01d2a07df8c0a4d8a237077d841ed1ec639081e2c7205e207de0007df4f061d14e81fc283b07ddc1ce927a6f6ebb16c163c1202e6074f001341690a3948c428e7078b5d981d210a4f41df11c8d090a38c1d270a6ac1e61763069ec19b37b80a8f829f50a6bcfd4af7b6e1ce410a0b9dfc4061f5d81cf80372d54107dcc19bc6fbdb7e53b04b069b84a00130165078a5d881cfd0a2fc1d230a4e41f7f0a0857ac1b6906d9c1df3067981ac1a6da72cb1b0449930058c4b81e27760073ec28bd0748429a5078edcf41a75066b42a38075ac4154c82833073861ced46c114788fb82828060901a1ce97a0016112c07895cf81cf90a2ec1cff0a68c1e3973b069cc19ab0a8d81d77075cc1d69873cb1b07b29cc6410aa8d4b828a30a0bc1901cbdedba519046f8fa8282406080191cd9790007c841c3b07dbc1cfb0a4e429291b71b41690049c4f028b8070e81e20069b819a60a8c5bc14ac282c00db942040329ccc1))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10acb029a873a075b0699cdc19e40749801b317e23127b0667702301ad0a4bc2aa600cba33042ab80c40a69829a4075a81d2806c88186c7ae067f1ba1a5bd073e08d836d90201060a5b890072dc1dbf076e49f9cb018ff2029ad0a5f48ac8a41964067dc1921005ec1864062a828a2074b801af17a0a4ac2aa4262ba6c53b048f5bb09d81848ac6a01aa60a2d88b0292c77b1c606bf81b24067e1be018240a9d826b56a4077806802d4017876a0aa8018256be277942a51b048841db4279076f82ae5078e08902926067c8193f075921ae9d2815b67a71aa4c1cb122f0dcb628049063e801740a4841a36076fc1ce5076c41821006a05cc899d948946881aa00a2c029242701419b4067c81af80a2c81a35069b01ce4063a418206b92750c1df80788a5b28ca814bc001e34062981db0b4d872a04016f26c0a4882078b85d82b42ac016e22017d069f428b106be5bb4296f22147e7600a3fc2a7626b445f842ca227341d3bdb8e53b04282c5ad6fd5b26fc072f1acc9bc1df2077f2db28ca813801a00700a5a828e60a1c99c82a34073f802e1ccc12fbfecb759055edba509058069fc4cc1ded13f078ac19feb72c51b06536dca81005947dc5d01a740a2a01af06e46b81f847573706bcae1f28ec132f6f30c282d67b101ab77e25a9773072cdaa89981de9077ce1b28ca810a58000789419f8 (cond (Nat.blt j 39) 0x11e5201fe707aa4ab8287f060a41ff906f94606afc28f3141df90a58c3077dc1a660ac905e869c1af106efc196c065a9ec469767ae1a81067841b2606f881b7a268065c4018293d075ec3eea1a015ed06df07841d3e007846b01ea507f8caa8287b0609420a99c1ff56ad23c07df46cc2f038d4b8394293f0078019ec068a85d01b3006bc82afd0a4e01f7c063801df200206df401be1a90818bd068bc1a6857e23b06fd829ea06bc82a2007bc02881eb60a6d01b282ac06081ffc01a81bd07b8c2c8a9429390aac01c88ec8e86dc1bc40a4fc1d7b075e4183577e6ee1f30a6e429a90a4dc29350779403fad4412a9235236233234075d1891ff4196f6b10688836a18a01067b54b01d2d7780689419eb5e6306e9edc1ce1063488fc192b6801ba1a506f2371b406ac88e02bc293607e0a7b82aaf2a20a4e01ee007fb01b41a2f7772028fa0a2808ec18b300ba73504186a1850a4cd7bc3063b8187806b9428a57b317b073c51d45a018316ea061eca8ca981db7077ae5328ca81061068e429a0078c801a21b70a4c48d06c41aaf0a2fc8d4293507fc4287307fbdde01e655b9073cdab41cf51771371b20be7b106ddc1de9dcfed8a05ebc1af8068dc18f707e905e05c801a01b50a1ec18ae06ab428bd075b469c1a31067941d2707fbc1fed73877606dd45901cf117717506bdc017f0a1e818ad 0x48907bc50a3a818fd2a507bb82a3006ab828e600fcb55041c6906ef4297f0a09c2a6900fcb57042a3007f807d01fa612b07df01a324e206bd828e006cb81cbc0a3b0292200feb530478c4801deb36c0709c79049c4942a25079b4297f079dc00632201eb0a5f080a8f89f89f49f17813ec7e88dc507c981af80ac89bd9fc42a7e0a4a05e86807ec90769861e663600fdc53041bf70c28a51f61236f10a5f41c670ff067f9da41b750a5bc292d06be41a2bb4dc53a042a20079d01975079c07b87bc00601e81fd2aa2792346f317d00fca57042a7a06cd12069dc9e96f0506fd01f220abf85d98c829760a7c09e47d81af40a4907887dc03fa9cc1078bc1ea5078b429791bb06aa01d39075f41b3d06dadfd41a351bd06997723e96c1071983804dc2904d801e4707e41f2d0a5d42a3b07af41ef15430698c1b2b07ed5ff0183b2803fb14c106d881bf006a8801e26990a5cc1f2b4c1c6f00fa8460429a0ba4c53b041eb96e207fdc207ec41f7307df57901d6f0a395b9c1fa9007d0ae41e283b6fb1528110036e900106fa83fb69201006ec7c1307890a0fec538042a756bb073ec2a770aab803f195410fc63280429692b60a0dc6e53b040371d80106998296907fb4aa02a2d07b8c2a2326600da744048c85903f6192015ff7e306e94182c0e396d873a041a212ae12b00a0ba00fec510401b0)) (cond (Nat.blt j 41) 0x106ee01ab22280a7881e7a06ba42ba70c8a81b7406eaae9fb0ec106ff4b9c3f81de5077acbac1a64067d002665029e0079e01ae70ae942a3a06ac04b08077a8b983f4050b282a099584cc548c372bb16c12e206006bc41bb406ab8be4025cc901061b58c8186006dac2933077ec8941de10a8dc29bd0fa07884b8c3ec28fd078bc25c84201101fea079982928edcb3190459c032d4c016e600522a07ba41e7106b804b81922cba7219058dc292416400223d1bd00a2c8f106f5002241c3300323a06aac00c2961003071c00108881b2f00422100edc53040081c3400206d0022fa0040a0dc00c2b250020aca001f90a6a8bdcb079881a0311c91cdc03fb15016a3008b07dc1bc9079801981c2c06c9029343428f206494ab41ef60a8e01ab60709028ee281c720a6a02830075a0ddc98c292c06bf8022b06e1f63028f106490ab01ef50a8dc1ab5201e3f0650708cad81aa60a69c282f2e80620a3b492f4060d41a642f10c716e00cb532041df66b0130008a47d0a0a3bc19222aa07bcc2a3506acc29a5181e3d060cddc018c1c211e9087ac5ac2b6806988bbc6a42b2b7301a3078ec406aa8006b141e3c0622428ea181c6e06cc01b6a00eca57042aa7008987c41a470a3b018ff2a707bc02a3206ac01f2c63c0c1e3a06006ff8ac41aa10a688282a2e374bbc28e0723169ecafc5b040067 (cond (Nat.blt j 42) 0x400de07c4c0081f41baa0024c008c6f200207f8400c29720030790729c0101d4590014aa49cc01418ed004073b400c286200306e26e0023818a1002078ec0241d0806d4429fc061f01e600818e70a4f05f18f8006a281bc1d01cc198a841c81b829fb078fc2a6507ae5adc2a7507cbc232706ea41c7d0a0f41ce70a1941d7f0a1b41eb30a2fc1f2d6019a1066d990fd06eb41aad6c1b7b3211403c9aca06b34e2a006e0a9d01f2e0a7e81e3e0a6889898f0ab8287614406ecae5b716c1b94dc3b0428fa0a1a829a807bc81b62063e01c7a23a009f4c06b0a6ac1ae7077f44d0006c27c2c19c99c29f6078e8297e638079a08f82a7007ca81f240aa98bf170a0901ea00a589c1a275c88014be40142f5edc8fc5b04011d0bb07400306526250015e07780011d076c400ccb40082ba1009c82d418018987dc6c18c184195606406bfc1be206af040aa98e0add02af80a7d029ae076a803f294011250bf0bd0be2f30adb429b12f26a7ba7fa3b042e8186906694079569c749bc1881afc06efc1ab906aa08bcc901cb5062d0283312906ad450a4d41ea90053103041fa20a3c8307899ac99e48bc4948c01df6077b04d09b42f83e190a146c10127176d126c742bda7d93210a0c025cc4201075a41aa4062c01ab107a940314c4c1fec3109041d6500cb317041cae1220a4b81f7c1870a0901af5 0x10020c83c4d400d1066e000d40a28c00d107ba000ce07d8c0102a2c0030aa9400cac81abe))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v858 : CC8.value h 858 = h 3 5 10 := CC8.value_turn h 3 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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
        exists_eq_left, v1129]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v858]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100c97640404402e5d901002840361d881001fc0321d801001f402e1d881001ec02e1d801001e402a1d801001dc2800261d90100207d0020a3001cc1f00261d8810018c03ea15410018403aa154101f00da85504074032a154101b00ca8510406402ea154101d00fa7550406c03a9d54101900da7550405c0329d54101500ba7550400bb00d87550400b900d87530400b700c87530400b500c87510400b300b87550400b100b87530400af06300a87550400c1dc00df0031c0081b000a97402a1d4c100600c765104010029d94410021400a2000000f04021d9501001fc021d944101100a87450403c02a1d0c100000007c100987460400b100c96440400af00b96440400ad00976460400670ab0096540040000008f0402a1cdc10029403a94d410028c03694d410028403694c41001fc03294d41001f402e94d41001ec02e94c41001e4029d4dc101d00875370406c021d4d41019008753304007100a653704006f00a543104006e009642604006c009642404006a0096422040100195098100000017c1006542204006200a53230406c02d0c9010190094324040000007f04021d44c101900a531304054028c854101300a321304044028c844100f005321504034014c84c100b0053211040300259008100900a530304000000bf04010c80810000002bc1003210304000000df04000033c1 0x436e5d2010059832e5d201009c83b659201009c03f259201009b83b259201009b037259201009a83ee59201009a03ae592010099836e592010099032e59201009883cc2ea59201006946b8261d9201006d036e55201006c832e55201007d836d95201007d032d95201007c832595201007c02e595201005dc680261d8e01005d45f8261d8a01004803a5d0a01003f8365d0a01003f02e5d0a01005d8261d0a01008983e590a01008903a590a010088836590a010088032590a01007f82e590a01003ac26190a01006d825950a0100598261cca01003942618ca01007b832d0ca01007b03250ca01007a82e50ca01007a02fc2610ca01007982f825d0ca01007907a82590ca010021790078468c1950ca01004a84cc261d8601004c4261d0601007843e590601006fc36590601006f432590601006ec2e590601002a02619060100494261c8601002902618860100290261086010028c25d08601006bc25908601003c83ec261d8201006ac32590201006a42e590201001d826190201003cc261c8201001c826188201001c826108201001c425d08201005f425908201005d4310c8201005cc2d0c8201005c4250c82010019c25d04201005cc259042010000001bc100cba900400e700da8750400e500da8710400e300ba8750400e100ba8730406403e5d90101700e9764040540365d901013) (cond (Nat.blt j 3) 0x13a3fea32190403a1fda321904037feda321904037dfca321904037beca3219040379dca3219040377fba3219040375eba3219040373dba3219040371cba321904036fdb7321904036dcb7321904036b2aada732190403692a8ba732190403672e3a873219040365137a763219040363ed53219040361db5321904033fcb5321904033d33ffa5321904033b33dea5321904033933bda53219040337339ca53219040335337ba5321904033326da8532190403312f98753219040331fea530904032ffda530904032deda530904032bfca5309040329eca5309040327dca5309040325fba5309040323eba5309040321dba53090402ffcba5309040235ca853090402e1275a875309040131d86430904012f0b9a7643090402bb26fa8752090402b926da87510904026ba8731090402effa531090402edea531090402ebda531090402e9ca531090402e7ba531090401fda8531090401fba8521090400a376421090402bdfe321090402bbeb321090402b9db321090402b7fa321090402b51f2a8321090402b32b5a5321090401650edba980401630dcba980401f50fd87680401f30ed87680401f10ec87680401ef0dc87680401ed0eb87680401eb0db87680401e90cb87680401e71f00d987680401e51ee0c987680401e31ec0b9876804016e0ed974804016c0dc974804016a0eb9748040168 0x4047d431ea8753904047b42fda8753904047942dca8753904047742bba875390402e9feda4390402e7feca4390402e5edca4390402e3edba4390402e1dcba4390402b9edc84390402b9eda74390402b7fca74390402b5eca74390402b3fba74390402b1dba74390402afcba74390402aded874390402abec874390402a9dc874390402a7cb874390402a53e9fa874390402a33e7ea874390402a13e5da8743904027f3e3ca8743904027d3e1ba8743904027deda643904027bdca6439040279ed86439040277dc86439040275cb86439040273ca86439040271ba8643904026f1f9ca7643904026d1f7ba7643904026efea543904026cfda543904026aeda5439040268fca5439040266eca5439040264dca5439040262fba5439040260eba543904023edba543904023ccba543904023a3e5379a8754390403e3377fa87519040375ea87419040373ca87419040371ba8741904036ffa8731904036dea8731904036bda87319040369ca87319040367ba873190403ebfea53190403e9fda53190403e7eda53190403e5fca53190403e3eca53190403e1dca53190403bffba53190403bdeba53190403bbdba53190403b9cba53190402effa8531904037b32fa8753190402f7a86531904037732ba875219040329a87421904016fa7642190402e3a8542190403a7edc32190403a5edb3219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61d6e86c1017ae94ee86c10179dccae86c1017954cae86c10179694ecc6c100ed5d8acc6c100ecdd8a946c1016954e61d68c6c1014de1d28c6c100df5d928c6c1013c61528c6c1014c61ca8c6c100dd658a8c6c100e95d8a8c6c1013a614a8c6c1016b56bd4ca8c6c1016ad6b54ca886c100db5909d46c10169cde58c9d46c100da5909cc6c10069cddd89d5068100d9591d4c68100dcd89d4c68100d8591d48681015f694f0c2c1015ee94f042c1015e694ec42c1014f53c61d68c2c1012b61528c2c1013b61ca8c2c1012a614a8c2c10129e1468c2c100cbdd92842c10128e14e842c101299cca842c10159d4ca842c100cdd885d42c100c95909cc2c100ccd885cc2c10058485d5028100bfd91d4c28100cb589d4c28100bed91d4828100be591cc828100bdd91cc428100bd591c84281013dffb61d641013d7b721d641013cd29f72a1d641013c52976ea1d6410119bfb69ce4101193b729ce41010ff72e98e410148ffb694e4101487b7294e41013ffb6e94e41013f772e94e41009f772614e41010dffa9d4e41010d7f69d4e41010cfb69d4e41010c7f29d4e41010bfb29d4e41010b7729d4e41010afee9d4e41010a7ae9d4e410109f6e9d4e41010972e9d4e41012aff61d4e41012a7b61d4e410129fb21d4e4101297721d4e410128f6e1d4e41012872e1d4e41011fd0cfea1d4e41 0x4053b864ea3b04053c54eb83a0406ffba5dc3b0406e3875dc3b04052fb84dc3b04052f874dc3b04052f864dc3b0406f5ca5db3b0406b9875db3b040527874db3b040527864db3b040471b98da3b0406b1875da3b0404ffc74da3b0404fdb74da3b0404fb874da3b0404fbc64da3b0404f9b64da3b0404f7864da3b0404f547f764da3b0404f1874d53b0404f164dba3a0404ef64dc53a0404ed64db53a0404eb64d853a040677875cb3b0404e5874cb3b0404e5864cb3b040671875ca3b0404bfb74ca3b0404bd874ca3b0404bdb64ca3b0404bb864ca3b0404b9463764ca3b0404b5b74c83b040663875c53b0404b3864c53b0404b143b764c53b04063d875c43b0404a984cb73a0404a784cb53a0404a964cb53a0404a764c853a0403f1985ba3b040631875ba3b04047f874ba3b04047f864ba3b04047d427764ba3b04047e854ba3b040627875b73b040625875b53b040473874b53b040473864b53b0404713fb764b53b04046d874b43b04046d64b873a04046b64b853a04046964b753a0403f1764da2b0405f3875c32b0403ed764c32b0403eb764b32b0403f976ba42a0405eb57f875a32b04057d874a32b0403e3764a32b04057987a542a0403ef76a542a0403bd647532a0405bf875da1b0405bd875ca1b0405f3532ca1b0405f3a53c31b04042e76cba1a0405ed32ca31a0405b3) (cond (Nat.blt j 7) 0x4036e50010fed9480767a9da81c4d962a04310842012b9216530a04a986dcba309040737274426531a04029cc4c1965ba3b07f2e8c64101cc9cb4f9c02a150c177247400a7323057f539d2e50b47008753104be026150a012fd7a76766645f3425310a047c9da76a07b68c42410c8f0018accac47cc9b59b1991e8d98025884201c9da86a050854c2c186a542a0406e267c37e3344ae47c5e21ee5f266d63b3f8427531a0509cc42814fc016d419dafccc52ac01d94c411ea09653280579f72e5964101587b67ea2c101587b27ea2c1014ff727ea2c1014f727fb6281014f6e7fb6281014e727faa281014e6e7faa281014dee7f6a281014cf727aa2c1014cf6e7aa2c1014c72e7aa2c1014bee7b72281014af27b6e2810149f67b2e2810149f27b6a2810149ee7b6a2810148767aea2810148f2e76a2c101486e772a281013f7276ea28101aff6fa1da8101af72f61da8101aef2761da8101ae6e761da8101adee721da8101cd7a1fe96c101ccf61fe96c101cc721fe96c101cbee1fe96c101cb761fa96c101caf21fa96c101ca6e1fa96c101a9761ba96c1019f729f6d6c1012ff263696c101c8721f696c101bfee1f696c1019ef21b696c101bee1f729681019de1b72968101bde1f6e9681019ce1b6e968101bcee1f296c1012b6632e968101bbe1f2e968101bb61d7a8ec1014ee1d3a8ec1 0x41cc2f98c19801841fc1c8187224aa0182c5a83f23ec53a12800edba10474f52a152b5212373c7946dd7fd3304b72e368ec1c97da3b059ad8c6596e0ec1659732a0425cc82010e63485ac2d54525e60624d44ec011f4186b2a106a3eb1213b306813f09853180418245323e45a07a000fedc4041a82d43fb2e6016266365c1d40369d8810a906a0fed76805bb59898a98a0d801c83801f5306189493fa8c8241dcba219048a81fa5d6e8ec1d75ea3b06596e8ac15ef065310804325d5201cb8ea3b055fb25fa8ec11a5ae0ca81629731a056d510652108071b5d4a814b9000194c10145d0065200041ad5c81ab135d4a8101176a54281889b70eb930765f60ae36c75ed41882a8e898c1aa4ed03a8df1700dba53055a43fb71a017c8f8b90564ba32a0652e8ca8106a96ba32a05a7d506006406106306201ad41e97f019372e8c6411522a9521a30b0431884201329c6d872a04a9007766ae00a730304325882013401d880412f62e46b1361ca81001b4311ec94a13e91b90992d01a0d801808d01982620001b03fb726010feda88054953dd1ad08c194cf5ebd2c5d2310630fedcb8041b17b8e802d8036e9cc10cba76804cc88a9a94bdbb694824196ba52a0432588601b9da76a043fb6e6013735bb073331dbea76a0592e94a8100db6440403f2e5017760fedc4804b0c942180652e94a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x53bc3d61b694a8100edb8504036e18812a1b6e92811ebba42109053e21b290a810dcba78051b3b72cc241edcb43904789086cc2c1a5cb42a040469edba309061ae90a81421a30b0401264b76f17b17721c2f4483b728c64107d0fdb9dca7a05bccbbc38c3d7b6e8c64100ba313046efb72cc6414e8638004802dc2d82d1fb46061f5db1ce9ba5ea45cc3e5fc97da5b05bb830975328057ad4c47ec3f03d83e83e0ccc00fd0b30db985c1ba82d018a35a856417e2260fed8680400af7e80b30fe6a00b10bf06152e2e862e5ac5a67ec343d02e42d5ce59d02e8ec04a05f047d8f8237c2cbd8180ce02b839807683abc4d873a055e000f80ac7e50b00fb67d282d82dc1f82bde52b2e5061f94fc7f72f69da8100cb64605bad685f843fa9da01538db4ea3b042a83b4182c6eb6a75a57e50ae5a70b83560bb542f0ccc2f57a713658e81761374326510a0772e84241965ba1b0406a855488af018750a55a07b613c56227257a5a2622062a949801d948410a20a60f15290942108042e018772c32594a0113fc9db76a045b06630cb8da5b072ffb628194b853a043f2e520101f8c5d76dfa96c10fedb880405640795747aa13056e5765f607707b0e66680a7c96da5b06e5b696c16ff63a0c96328041fccecdd43b65ae14e81edba109044ff6e3a96c1070620872ba1b0400bb4a407106f166 0x41dcce8ca028184f81057bb07c07d181f801a85710a906f6e724183313f67547b1a616686da72a041c06985983f01c81d01d41f8981656ea72b31b04372ea2017b707807987cb42a041e400629c68d676e7707bd7ef13a5ea178774063a818780a43e6541a83fb612010a706a00da84204036a188166f2bb00a8641054880369d8010f000ed75504d47013b86da74a044ec1a5afc1a8be4c9497f2445d9d0a8c6c173c11ac91f0a46407387ba54a055068c2c100acfb72d4e4106a86cb54a05506cc2c1021928c6c1301c41cc36e9da016a94e1005c5ca1cf9981cf01c84a05d4ee05d81920572ed53109042c0512f7e62004741f015380ed99a85c5cc0016e061c9c95cc5fc5ce5cedee84956d458dcfc1bd8fd417207117397fed5a0473a23b416756e0043100042b1f89f804ac4071ed8731907b61d064116c72b013c105915ca90baa192cc6c106606822167f5770059dbc1d893e8029d91417317337a00638c19c3f4589dea9d0842417264b623c301a99c8d86cb32a0474fda5421090428e1b550a8112100ed54304e00edb870489da8ce00b843104af96387e0f1101f247c01cadde21b6952813285f813b004f1d0f34f552320e3d0452004ed4913b9c99f99ca1dd418b8703c98a15b918003b721417d9e40372188127627050db84d5db44dc25d50a013230addb97539065d6d0ec1) (cond (Nat.blt j 11) 0x11fae8c4241a31b30b0428130f776333d0019b26fe7267240985328042e14ca012be165cba310905d8cdfc07fc0074313041d4c42010043102047f8368c4201061bdef17a97a067322d8a97e0c1370f90db742804df4de41a03f6dda0173c338dbfca8a0403728cc15fa2c05e35e7dcbea8b05ce8dd21d2cc6c100dba33043cc432c5fe732dceba8a04072862096dba5a043b8dbdccf6fb2a2815f4b96ca5b065b7296810fdcb98043a373faa28132c72a0032e72ed3b7007532205ea818350608ded9ee87a8bc83b89a81fdb907ac01e87ec063b03a45fd8bceadc3b53af4bb4ed2b300da764042b81983b07d9898036a180172500dc84205d90e8a1928cac1062ecbec68818267f4edc753904032cc8c11a142b0fdc76804e802b9c9018be33e36820700762110436f72d386136dca8106e7f50bd4201af002c42f8800b7303045dd1898060961369ca810018b8edb753904cdc019084417ed7ef4e1b6dca81151b430b8edcba390521710018ba6ed112dc5065fdc3109042cd1a0694033d331065e0a15bac372dda014b4b72c31b04185f911ec2aa1ee94a8113d01a0a384cb52a05486cc2c1006b4590192a7e777a7780602c6a5f8419711a7064f020b24b24fe1ae76e006b019700ad163354cca949f54ec1cdae7b70c42416ea07306800cb3130431ab76b86a742a053b859c31680766ec 0x49e818395f30a40e60a83b767507f1b400182e065edee9ef019280af061a1190183e061889ec9f01a401d4c48126666f66b0a80a267b0e40a90aa0abfdca31904ed070c415ed060ab1b167200182b0ac06195184183b060f4183f0618418e0278279066581e01e81d99b59a4b06495ee5edc2802983899e429c2a02a41f8ecc6edca109061cf286c1b73ca1b05ec036dcca010a61ac66d0018260a7061819910f018bb2734818427ae0a566c4c6ad85c1d8fa0c4ec010ec183b3b30a6060fd99c28018baec8731904eb83fb21a01060b403fb2941219a13a06bc1ac00619d99401d0c5c1873ba1b072e1cc64119e9a1cf2c6c1119d43881c7b72c4241060992d109d4c2810090741058503e4000372e101070edcba19059ac601fd81dc183042c060901828060b018792630c653280498cf7ff23f067b5cddce5d85cfdcf771ba96c1743214ca0196cba5a065bb296810dc6428045f7723a96c167b28c424177a00fdc8404edee1f28ec10dcb86807b72e8241dcbfa5b054c6e82c13a801f9cff5fddfec186a066b48d08d42dd4ca01065896b96a99a0d4760618c8ac5065e8ec8eb9dd1dc9b06107d5780d3d9906237036e06476e581945ad791b982e950a0122c001843729da015e96eb3f722a016b0036e8c4161b0dba86804361da0d880372ccc173f6f15ef226227017a9bb089889405a7)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x418b406098ffb72cc42411e5742b31b0618a8c6c186cb74a0437218a01001878062f83e0196e2337fa064f8788b952b8d0f92e6068f8192d063ec18ae062b018aa062a0e062c8cd8a801b81a283002e1ccc100b74310422e007c501a6e6ba07807907e07d7fe6ee52e07a13b07b00187f418fd8d50f51a44525069b402d4c4c11bb00ba315043b41edbadfec4e0fd46f0063c063bcadc51af1250a10cba868042d020e97f900fc86b002d4c0c11ad6c4d418ea01fb82918986b83a0599e819f9288ad40061b46dc3b5fbd28c18a132b275063067f419632280e753280403b5d5c1061ec18ee064801a312b80772b90a6064c41965064d5fe5fdc036ea10157c7517f296dc85a040372e1c100cb8700461418710da7428058b988838403b2e1415f7093d4aa828945750640e11fe018a18b01a3c6aa0bd00ab4ab84f404780639418f7068a01f479ccb87bc2cc2af6ffb22811019c186b6293eb0bcfeca319057904068e13c0a94c1a3062ee1f290a81001a665247720b9feca30907fb2842413e4853ca1b042aca9402a3067a8186a061b818bd063bc1a201a423a53c5e62fa2829d3a8a909f49fc18644ae066d17fa10a8c6c10ae0f00b7b7c842a042dc70651bd06a0690db74180436dc86013f83e8217530a040214c0c1edc830904073263027906e009e80372a04100dca86041a27129174 0x11684b91a466736f062e403b72d0106aa1ed1e811c93061d0eb1416a16b7783f6dc8ea3b0583a396b732a04606388810cbc36d886010618edb20ca8101be4594372e5201664061998c054ac061c85852c85f41aa27ae6607620dde91b0d061b8e1657724d92dcca810c538a980662061918b834aa061c04fd891d813d0ad0488372d92012280cc2a401e808a53c86e800638c1861181a7d7a90076321058f8182012a56a4ac4a623d177061b0ac44eddd072652dd4a81006532605cf801948481018e9fc81ae92f1126152883bc186813701bb5e63533d0629d8e5cddfc41a7706a841970064f818f12fc3227fb320698066d418671721362c3b9186dd728ec10618836dd52010cde4c9c4dc4e053e318dc48062c51b65ca3b040069a4ce418a3062ac02e59441132134135fea3109041a61db7ea3b076dba96c162b731a048290f806e362f064d018e751cb419662f238183d12c5f1069bfb6e14e41630067069d9f98bdcbd58a8cc81a780db9428054845f909d4428186ca74a06e729d28112a1c36d90a01b6ca74a04372d8a0162b851a058ae8c6815691e8014918836faa1a812ae2d6f4d1240018245ee5fa46a0ba0ee86ba74a045c806b415bf819372e3064957f18883dc1830067a11a3b72dd6411344430f95e70e60cba748045bc06b10699401d508817b406484b94b8dbe819332bf) (cond (Nat.blt j 15) 0x16b387ca52a047a058019bd0f2fecba3905c868c2c16aa0ecb6480592e9ca81001aaa6b72a73bd0648c183b1bd6bb061ccfc4fec19b406494ee423cdc98b4198cd86019b003b728c1062d5ad4eec1921325b294a8111f9959a5b28ca815ebedca30904cb4000eca33041b12f018be00df819ea4bb062f449c1881b336ad6af7b1061acea5c1b4fdca2190418fa6a0068a9e06adc1932063f82e508201965ca2b05b36a2f307e21e0680fedb4804bb0bc04062acd9a5b20ca810b962180402f50b4210805eb6d35d4a8101cf5a8cdfc18e3975ca3b042e5d520106b95fc6e7b71e810edc94807f71d4e4194c732a065328ca8194c752a0771fe8ec17a2061e8ba4067fdca3109040328c4c1fca3109043f72a2013b11b2325431edfca8a0418a00128418a3673060c4dbc03f72141063819984064b818f8426530a0659728ec100187f3b53b72ff0edcb9807b73ea2c101c999b99c9dc1fc8182a06ac0187424dd818e0062c0506ae819a9065dc19246818fe113812e8ac86ac18a022616f33512733b060d11e9b339061f0ed1c085c92805cc1a8180eb0ff8006b0fdcb68045c4185e7c063b76d1352383321e9064a54945adc84066a372062f05061c18e99b8f4b6061f05ad8c045202e0b9ca76a044b4d285b48d11d6db28ca81061d85b5898bdc18e618b01bfd9ac186d637312cc1879 0x4581cc55f48b01965001b23066998a0ebc18b4236730436065f1cd8192a6a6068cc3698860100a9627064868c2c114ea01c01e82951c4eec36e486015ae7294a816270676e90fea86804a9c1b88a08bdbd88b8ecc89498c193e5760019b15bb32b72942f0659c197572f06db4259486010975218042dd486010ca5218058f401d4840106e441a690688c19fb0689419663b2069d99a0da08ea5d7f8ec10db72080418fa1c52eb068ac1a29864b32b056d46f419f64ab417520a0419326660f70b8521804006490eb7ca42a056b48e802352be1b113200ba52506e978cac1226a21b30b047dc1a2200a4213041926160001aea7af067d01a71067c0dd99b419fa6f73fd064d419636fd061ec18b306cecf0688038cf90b8019a70ca74280419b42ae2032950a01339975cb3b048a850c8b4ad86a6952cc2c11bc66b1f1067d0192113b001ae5066c0aecdc59a019f5063e04ac032e90c17375a10648c8b83a07205898cd9a407a80b7542804895bd41b33069cc02ea188100ba8640448c02e9d8012252291a8b7ca52a05cc44f018fd6630e262d0b85428040067a07d593294a81dcea86a0437190601001ab836463b5776e50064216057f1780cfcdcc28adb294a810d4bd92e8c681063d82986f406e70c6fdab4da87e8032e94c10a4370001ab233e6350678a1b294a816e4063b037219201)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x612e94a81fec31090694b0c6c100183d7a37a90629c1929137066cd6c5b586b8353f066bc4c1da418bd0dca748049a18e81abf06ab45c11acbe44a80060ed41ac7a77a1135066c56bd94bd067d5a5bd701b692b006f940321ccc1072066a1dc8193e7c18b006900c7303040328c8c162a00c73130449c806a88546c06aa18d4aac98c1a7e7636b712a521c30b043b61920186dc52a04046606f9e5ae9ca816302a623e06aae9cb0c6c16fd001a6b77c3d2c8aa1bb99f06919e08f0bd81aab73ca72c30b07b6ff2ac11210edb948043b618a0194ba72a04dd9a8dd0b0c6c1068ba1b71d2810019f876e122065f96a8957c181801976760774064b08069dc1a200ba7428041bbb491110f10e99cc8cde943e8197952987dc54a055542c31b040067d0182477076a0fe065e95e3fb728e410dca8680401d9084106895930b2e606ab81bb5069c168ffb714e415a8fedc439050f419a3066b41a252ff0dc5428049a65d770ec1fedc309055070c2c1675069990b90c50870c2c17eca54c30b043b1ae4196b0698a1f710a81003c83940068bc19ee069ddcf03c0196c4340669018fa005430304183f3a44242e1067ec1aa0965dc3b061d30c6c1fedc3190407fb1b70eb0659c0531ca0b0418ff0dc532807b73e96c1001b275ea3f36346643370ae3abb4d872a043d02a43ad0ec19a50000000fc1 0x1065b8198bc019a63b1139717d91e419f87a82ef001bbc0819ef7b917c071a59fcd9de852a1be41aee67b7ed0a02ad2f506e9debc1afa06ba0ba9dadc8419fb32e7e5064060062012dc1bbb063d81911b9ea9fa13b9fb8196c0b73210709002e9cc411fd360353f4b951f819f500dc942057c97b19c15d019f72facec13b43a767b2f100b731304ec8bdc02e8c0c106bd01ae21276f37657616fb328a52b30b0452a60dce0c901ae586cb52a0407643e306894da72a0404ad06589a2e406ce9191e800369d9817e977376d0ae94ca52a04efc07a7063ed1919c407e0064f8d1d79819e82b87a6185085b42a4bcc18fa4636700018717b94bf067dc4d84dd7955064f4afc1b353fa068941bfb0649dedc18bb00edcb5044b91985a2e5f70ec1068ec1a253f11211664b94753fe1301a93fc00193a48af1ed01a701bb1a216600800dca350578019e200dca3705d8decc193767b0fdc32804adddc0206bb46dc5f84f8006e911c01c317b75bd066fcabddf4193534addebdec4196d6676e132f2ae0a00d18049d0fc586d368ca81068d04a83e8006a881c2f425173168068b45b45f8afd1a81f0006e84a7b2064c93a00372a10106443b066ec5e56cc0372cd41066c84fddf01c2c46b63e6622b86bc27032a06af41aab06ac41b6a77256472e6e40feca8804ab019bd7a75f70dcb848076ebb0ec1) (cond (Nat.blt j 19) 0x106ab418bd0a1066a4cacd0bd06afd5a52cc1abb06b841c714ab7e726606acc1ab506cb01ba1069067843a41829060ac6e1507295bfd606da0ea7b6cc42410c1b274ef4f106b88ef04d91a0ce88f4187e060801ba6068d8bec984c97f6e8c2417e92e6060bdee43d0006aa8a06ac81f819a63280ba06af15992c06d5bf01b65068a1fc818267347266f63a033f7ba0cb981be07e8ca5410904c88ddc1a33001aa807c06690c9880b806ae95912b86cdc91cc81ab06fa06d8c1abc7b67b01b832414ddedf29528186ca54a058add06811fe1fb1f910006a901e019a0322102d01ab65604aa1af7207ac1b43207b206889fb0de9cb9be81ab806c8c1c603e316b6661fc6304e21fa1fd542a31b06db2952811f600197d0752ff060081ab31e553d4a7001beb06498197c0742fe7f84fe06991ff018fa6a444716e4a653253c06c9c1a7c965c32b04585191dec18fd09c9d2d52d8698f88000dcb420419790712fb0042104045b838ad31d4a816f33203be165322013841be5069e8b00dcb3604197506d2f706db51ddecd57f1070d53e41a631a4071c52c003b6ccc106481a89a99c819f8fc8cb487fc7a67a01a81b11c384fcc6e3b2dd4e410d0f1bbdbd5dce52e14a8106bfc7943b81a202aa7ea0019712f394d872a0652e1ca814a27e74fb005f41c6a6a07ea4f2068f1de8688bb819f07ba368 0x1066ec1bef0698c1cb656906acd69c888d951a4d981cba06e8819734647b1fdca10904306af8eb65ca1b05db50f41a230019b806fe019b64ed57c065a16981afa2f55f2dcfe86a04006ca01ae406cb4e06988021d0d41062a418a50628d7e419a9561069948881aa7301cb0066f419b5065fc02150d416a8069b17d802e150010dcb5480481d9a01a662f096c853a04032e14410b9632805ae55ec7947e4ce6db214e813390db63280419655715e5001fc196c56c3334e0001879061fc78c6f01a3f065a5984006ad81878061f845236ec23f52406b987886ec1a3e6600e61b933332306488006ad43522072b5cddd95d8c2594c6016ea23d06cc41b27071e81b374f94fe06af8187c061d97b07801a38068f06e58f8390394cc419ba062e13ed3f0006bf81ab50639419e9066c43c42a4ccd50e506cd01abd06ae41c7906b9d5c52ec4068cc78097fd7270e906dc0f94ec53e93e1cc4c3ab00ba31204900dba35040481aba06d8c182a530069d8192c066b83e433f82f43f94714f1965cb3b041ae7001ab0403801c74093cdce8182e066b03dcd848f81c6406b901ab872206dadcb08d0e812c48d9fd0c98006fe81af7062fc19ab0f600ba43104fa4182c33f23c060381b2d060994b01a64069c819e24f306b90ef8aec4ccfa0ce4fa9df01b294f42ef13432477e068d01b27372001af64f4)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1067ec19fd067fc1c6d62b4ab40cf56c5bf54e01bb294db73a041820067a0056e067e419175f10719771fa96c144f073cd49019b406a9019e26f03bb067f01c3c067e81aa0381ba34a10d8817b8becfb11c90e99d81ab006ebd2a018223afb72ca1b040073d419f6070a96901aee06a881cf106781bb8ee4032dd5c1067c419f9070b419f3067f49067ac706ab41a92b9ac52b128c3658ca0100db942043f6e520152f2bed9ec76a07b1fe96c1001cee069ec1cea066e5b9cec819ef067cc1a77071857fc43315a56f152c06e9a536e8e810a97f84a64a8001cec067b41c2157b06b941a79073a019b76e53b0067c41c31067cc1c33073ec1979067d41a753f122b4a523423b47bcb7ea5b052941aa45fc32e5a26ee52906e8c29dfd9298077d065edcc4cd4bb80067b81c22069d81ce5066d019ea067c81b2c6e032c5fa06a89f4a36a46f4dbec86a049ac0067b01c20067a01a700738c7911e93f1d5a86a437db9dc76a041b7c06c9c1abb7f156b5bd0def4e872ca1b05cb04e9de0798006ea9faed361ce81066e0053806bc419e306fdd5bc1ab5069bc1cbe066b5aece9819e106fd419eb069dc032e1d812e03fe3205b86b048032e14c16eb22b5071bd4f51f7073b9d874a041aea4ad3214e8106cb48b1dcc1ba494c853a05ec81a280fdc948044461965ca1b0405300678db948941a6f2b9 0x49e8ab82a82dc006ed42f5e952ec31d4ca013ef2f7074d01bf106dfbfb71d6410dc73280468c6b41c3c00c74310459c5fc397dca5a05ea1ff9fe96d16bc1b745b11a3336064c81be577c1a5065b81aee26f002dcbc85e44081b73064adbcc9d41af1002d9df81beb06ff4bc56c96cc6ac006d9c2d56d02981b7119df4fa0bc16d41bfc06fa81b7706e856c433e47bfb7282411a81a95b1002ccdac19b106ab5fed6c3fb7042410669a1cf706c126806b9c006b881d3106af81a3e068e81a34068801c7a071b81c6872e3f9689b81aea6285863a063e068b01ae66c99fb63e96c1060ac19f36bf081aed0c1d344be06b06ddcf6ef400072999911480071ad7cccb8dca5a04591380006cf510097631041a2e071889a01ae4622071bbb73e9ec11a106aec1d2a067e5c9cfc81a33071cc1ab716b49badddddd4032e84c16b47e206dd930096322040258c90107e86dc53a0418210097326055ec19025c84201064141ae1edbfa8b044e83912c5e06da83b590a016e9edfc86a040071dd8d72dfe96c1366edfcb8a0618ae86c1135001b2d067fc1c3357d06bb45cc1a2507b57a0096534065b714e813a8767fedca1904006aa41cf80679dbd4f8019fd070c41a21071841a250686c1c69189067e565ab06bd457f306f90306ad52d92d12ac258c8201263067c88e8006f881aa7073d819e56f33be) (cond (Nat.blt j 23) 0x14bc47406cd10c5ad1da8ed9fd80065068cdb433741d7a06c9c1aa306a841a7f069f58706981ce376321e8cc1f10d1881a3b5c2f41ceb0a824a099d51cd3e588dbf41b73070d81be10b9062a418a55b3061d5384e882d41b370a9070a94bd0d80064068c9c069f171c7c160bc062b11481a7e073a829c1d7906a8373b69681068e4690a76106a841ce106c9432795b16ed0b70983208041c3106ef01872062982c8dfc2dc9f07c00081859069e41a2f5041ed4c2e41a7b072bc1a7f072fd742f601aa306c8d8a41b7353253406ccdaac284ef4187177d0ad06ef54902c40060068b98069e81a784c31ec482e01ce6073d8ecc8241a7e072f9642e5c1b2207f0ec061c19916b8206cc9aa82b0ef148ddf02c01bbc001ba57d706c841a2d069e41a774803714d011ea402d81ce40a100dc73404031cc8c10670097324041b41d7017c00dca34041cf03ad00dc634040318c8c1077061a0dd42b43918f16981ca65fe00dc9360403658d01734425dcfea5a041a27061f403720d0100c8323059941a71072c41a75526db8ea3b05dd824f50a206eb8bb9cb8290094b832a044941e569ccd81e81ec006eec1b773c7067f40314c8c1dcec53a0403b715c1068f81a66071e97c81b3800dcb3404fe402d4c8c1768427069881c76074fc5ac1a6c0b06fa6e6068e01af80a32b13a27320b40a40b676e 0x1fa5420905bbdafc3f6e1a01edfb86a07f6e842410e276c0100748402e8c441070901ca7072e8cedfba8a041b75201a6f09081bc58fc1aad077800341d2c06ba81a663fe0edba780614f6c6c11bfb6c424172d00ba103041bf6742a10b0401c1bfc071fc187a728fedb319041b67dba3109058a41c2026e3f7067d80069ffee8c4241076d4262706ff89b0fd419f0001a63068dd8ccfd00094b80131648b4db01db206cfc1abf06af41ab7073cc1ceb43806dc5ac5006dad0ecfd41a7d7a50d580606fe4fd1eb773ae1a81004bd722b36a06ad4e06da4fcc1abb073c50e41ce943606dbdabd9841cfb06af41db4143e0fac372502010f85e307798a06293fae8424101412c22836706ac81ce643306db01ab8073e018640698818225e13e80019ef4c4ac89cd981ab1073950c81b6b06ce58f41b75281b653ef076fc1ab90cb85380614ae86c197c852a042995a01ba00fe7fe061882ec1da906ad01cea432069d1e98e6a46a8073b880cb7548041aab94c852a0459c3c17a773fae281d9eb76a07adfe96c100488a1fe33d06aa086a467e072f10a41b6263406de81ce8dcbea7b04806a941aad06cbc1cf3062d5aed9fc037219814653bc77e7fc7f600cb76205dc5dbe5b2d4e81060e0f84371902010fec848042bc1834062b02cc2c94ad4f16fc4f400c3ec7dccd81aa1dcbea5b041aa6))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x4fd1be81d0cf81be800cb94205e8419af07b587e81ca50acc6c1063b01e26071e1a9d4e418ee3e8074843f618a0153686db54a04007c06ce4187507895a9018ef06ac418ab06ea41dc2071a41a2977f06f06f8c007b06ce01874073cd191aa418f606a881c81b9b06f880075dc19630669419f306acc32ea120100a874105a941c65001c2c072881e01dda981cfb0edca9804193d4c1be700a7643041b22068d01abc068981dfe073b41c6e00cba660432d8ca0100b643104367a3418e1062cc1bbd0edc8680418dcf1ee1247606606c001c2506adc1c65537538070f5fec2462681c6b53a001c34070914d94dc1c3c068b81cfa00a762504606ed5dc4206ebc1b61068fd9e01865001b7fb6d0e41fedb309047995b0bbe1f6d0a81072a0067506900eda8405b064e41b37068d59c836950a01001bfb06706606ab41c3f067ec1d210edc768041c3a072f41dee077c81a24073c14b01d26064b0032ea18106ed57b99b01aa7062cc18a558c075a47076ec1b210075320041c6011879d8b1d76cec17c18b5541b6f06ea5d941c2f6d9c1a873db1b058001db7069e76e9506416c183666301e070cc1cb643072923236e9681070e01ba620900dba130723b69681feda10904006fb81bae64187a06a801c32072c419f8520073e81d6000c9853049076bdfa5f9432e9520163ada542190550a842c1 0x1072f8e141be600381bbc1c79070c41c2f62317000b9851041da806bf01b744ea002f818eb522062dc1cbb0799c1d366e6064c52e82070bc1c2d62116e4ea06bec0061a12881caa6eb002f032d4ca017fa06dc01da416b070a818e2766064901cb416c061a02a800bb073942e9ba41d3e065066841dc1c2b4c18bd0638419250648c1e63074c81cb3072bc1d6f20032e9d0167f00cb7660419819c1a5b8018f9063ad0a402e945410618018644a997cba5a042801cb15e50a10a30638ddc5d843b6e1a010a4edbfa5b04595fcc00b40778c2cdb881d3778197a07007090c062e818fc072b01e3c076f11076c1a00ba717041e2b423062ec02e945c10edba1807fb6dd641380372dcc17630c19f1066d484210a16b606fd418fd3f7066f402d50541411001dbc072d42b0c3fa06106cd41ca9281e25076a516b9071e4bd032dd0a01068e01a2200b7417041f402d0854106fc0181eb01ce77d0e0ff800a9076e01cb10a86b7074b13499b88181da53f607884f06fa4773d141e7806ed426b5071d4bc01a35067fc1ec1bef7ab79c3fd110dc0076dc1cb0069f029c1bba071e81d3a381be81cfd41da4141ba0067a819ae6b13fa07a57c06fba5d76cec171a4f60ca7218041938064e81ce52f06b0001db40a50a400ba735041dfc281be4fedb539041b2b071fc1d7f00ba7330460679019a8) (cond (Nat.blt j 27) 0x1063943b6dda0107c078f9fc0190285e803b2dda01063841cbb076881d2d064b4197d06dec193b739ecba10904fc019e0076c419f094cb73a041bb5004c41e2a064760073881ca2674181da9064a8197a06de01bf0070c999dbec18f20b85308059f8014c4041073b0be050963108059cc1dac066ec3d4db63da1b059a02ec0073bc4b1ce41ee7441e257dcf1cecc0edb64804800dcb6705e9d9832db696c1060e819ec06dc02d94ca010ec6428041d2006ef0183c7aecbed86a07b3f61a816a1004901ef107384a063f4196d066c41c250eb426510a06d97686c1004853a81c726640639018e006389006eb01c30066a832dcca0172e0e7b73da1b0400738c3f9cb4bcc1d74073ac1ce507a9c1eeb062a5c981c6f065c40372e14107ae01a7e07198713fb68c641060ac18297790720cb642804a062f80726142ce5fb69681675071818a05060a01eabfda32090400f7723067a01b22cbeda8a07b3f6a281671001cb70f40709c1ce5724070cdc953ca5bb69681cb7da5b041a370687fffeda309041ebc5f74a0b7da42a0432dc8601003b9525bf41c6f286101c2d5fd975ba0b05085d42c1072e41a71061dc5f01c3b003ad21803b6e941066effb6e82411466f8071e8c0d606dfa5ad4ca8106385bc01d60064ec91c00e7380372e8c1fedba3907fb6e864100dcb530480038949836d4ca01 0x5acde8c1ce9071a5de81d6b6653bf3e407e975da3b04c06ad01fd9d419ee0a006890284016e079f83382d41abb069941a3d0a9060a418f77257670aa76a0ba066ec02ea180107bd81d661189c1def621066f01dad775672673001d7a778079f01b6116c301c6536d0b306ae41a630a7068f428c3b6a1a011c1aa2063d02ddc89d91d9c19b8075901d3c86ba54a058901dfb13500da545041deb63e62a5fd975ed3b0419b7fed3109041da7a42d31b059ac016577106ce81a3607ad8506e901c3e774073d81e22072d81a41c01a7a6e1481caedcb7539041c0ecc1a6106ed5db8c064cc1bab96b752a041dbb76b76706693f68c424100585db42a01aae068e1dc01d0306f89be1ce81ef307bf01f2c064e819b476e07ba81da1074b9da599ddad3c1998192e560075fc2b4d87ba42a052f01b41cb106b841a3106c8c1ac1ca96bc06c004fddac1c82981a3676e063b8b081d2c062063a81b01cb0068c018c1a81ae06bb072a01ac1c2406c89da54f8006ccc4fc1c5db41de20e94a476b06dc4406fdc1c671295a2064dc1d3b076d81d3776c063ac9f82a83bb6e1cc641dc87319041cad07294198006cc1d9d2841b818ea1dda81e34181cac2df0660f40eda548043b69da017f26b5181ca0fa54219041b7f07284193b23e96c10667be074c14d41ee906fd81ba8062f0186c453004dc1e2f069)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x7fb6146412be96d853a0401b47bf076b033403b7290106dac1a00075d06c8d47f076a01834078a41f7e076a877e10c1be45f07e207d8c1c6adca32090418690648458001b007698b47d069dae72a1a81079941f37101a210975318041ded7b5b97ca5b041c7906ddded9edc01ac07aec1ba01d1e41ca406bb0506ac027a7067e01f34076881e624a00c19ec6a07b37b5006ac6a9ed81b7f0c1aeb101aaf06fa464780af7fb074dc1d27060b51ff2e5d4e41063c81bf067e46d07885eb401a91a806b8deec1d2b06ba43b72a20106f98347f062c16f418f0474075f81d687a2965da3b0401a506506f901ae0681e7e601e62073d08d41c4507cd1e8019ee06fb0015084c1066e5ae81b01be7075842a49b65da3b0592dd4a81078006841854073c82941ab6073a81e3e06af01cf023106d59b901e7a06f801f2007c883a1ec01f2e07ca81df9075c9272b7a906f9019f0441bea7a507290a77a244062a85073a12cdffbfb614e413829adb615281005f9ea828dd0a90aa6fa02dd768ec1cb7da3b0432dd4a01005e419ba4b66af0611c1fc2a418ac001bb7077c01d690679c877c079c550a8c2c1b7da54a04028c4141066a819b66ab07bb6da54a043b6d8a0162b751a052b8f067dc3a12a0006d985c41aac7a4073a81d6c6663e507f0c19ac076001b651700c1e2d401aab072fc881c141ce1 0x10edc5480401084081079ddcd41fab07aa05067b81a6607e9c1cb4072c81caa07ba09e07a17062071c0bbc19a44b2061b818747624f9069801ca0084c84d819fc00380ef4036e1c4194b873a040601be61f173107dc01b3406cb028c6071f0791dd81af80c1c3406781dec1c6c65b732a04197f065e41d81d3f1fb2a00750bc007c07bc1b2a4b04acc9dba7a058a0197d065dc1d3d27e0ba3b70734f3007b931ed501abe076b81d7e075e9ff018365418aa07aa06a4c067981ce606ca01820075c08063db1d768ec1067074cc0194c90109dd52881c2e336007a81dab0650749df891fe5b60ca8196da32a07b63e8ec10748801e7307981ef61419bf06c85fe41d6906adc1d73060bc187f075ddfd4e078801e3200feda3043a81c360f5066d1e841a3a0c1a7877d47a96da52a040291e81aa40c1a200078c91e206acc1d6f060ac187f079f45f8187b075cdfc4a078b81fa7074841ca1071dc1c2547906a8c1f7632db4c872a04a2ba00dc755041c6b00dc851041a7c262069b01d261a6872da1b040101dff003078800081e21006ed64a80edcb4804f1c19b2070801c74071c81eb44ae078941d660608818720c1e35069dad321ce810718c01b81b7141bfe4d294d066c01c7207ac92b01d78068801bae7ea074e81c7007ac01fc1cb807dbc1c76069905f819b2965da1b041cfd6f1) (cond (Nat.blt j 31) 0x4306a06c0e01168418766db9819b50784e3064077ccb064a41dbd1a206d079a6db614a811291018a3001beb07906ebd4485c81e3706e9d5fc1d818261ae3c1bbf077cc0065069e019c1a42f41b41c95f818730aa0754727bf7ec1829c1b3c1032d88601076e418607adb694a8117d001801eb8069d41afb0985218041f2706ca138c007e075210804fcc1ae6002a02ac00a956e002a0a80cc000a7ecbfa8b0400a5062c80062a06a000629c18bc009e89b400629469000629018e70018a3063a002761e3009d7b5fe96c1009cc2b40077124001de5b6d4e81002d41a34002ca132dca81002c108800b164b852a0400af7fc002b959c00ac068e000ac6af002ac1a38002a81a3d0098c1b2e00988784026106cc802600e1008fc5f0023e239008f4588023cfeda21904023a172008e47bc0238168008dc7f802360f0008d948c02350edcb880402330ac008c878402311ec008c03b729601008b81d4022d4e9008b03b721201001bfe234001bd2fc006e7670089803fb6cc10018301bd001d7a00b985304007cc5ff4007cc1ef001c7fc1941b262af075b819a813b071e9ae819f2007f87fc4481aef0759403b72101062d818a04eb062e81eb81b9061f81faf074f01c701800c1d75002075f80087e8182d01f07b881b34072b819f201f06fb5e1f9076f47e01875076d41d3f0648c031d5001 (cond (Nat.blt j 32) 0x42827066f771fe96c1ebfdc8a04068841858f7191c19e8079c003f6e1410659c2a028b2e3a96c107ac039018640b13e52a0061ac1c01ebec9ed76a040081aac004641d7b0044429c01100668400d3066f00081ff9016078f83e83d000839c0081a68005441d6d0060a2a40241fbd00907fa802438802c3a00283a002c1d3000b06ccc0281da0009076840201da20070768c0181da4005076940101e240030a1d800828a800207f002860076e81c22075b02c06074e81a34068a82c84078881d60069c06b430a0c859819ea0b9078a02f83d41841962064f859c1801e7e07a077f81dfc1b706f13fb6d832a0418b8640102078801d3e069a01e30070802b81d38068a01e28074c01d32065064067079a8183b0658800c1c217c3801e2d0650699c1e2500ba3230419be074a8006ff42ac1be106ffc1aab078202ddd0be078ac3ee9da0100fdba3041843eea1a01069b01a6e064c81e200740780ae066e81f2707bd51e81f02841b2e7290c1b6c73807be61b6d4a81002c41b7894ca72a05cf4007106a901df606f80187b00ba7620402e9d90117f1c1e240a007ef01bea068f01baa061a818ac1701ff063f83b6e12010b217f166067cbaed3b054d01b03fb2520107bf81eec06dbc1b2507b061a02a81b7194cb72a06dcb4c6c1001dee06fb81f01bb206900ca762041f41a7b07694282d 0x4008307db400ca06de800d100207512f0020702380060850d40aa077b8d070a04d41bf80020a6070ac0081fb700407506ae401190fa003601ae500313500213a00207b067f001c1eab202cc200a0a007d066501941d1306f94c873a042c81deb0c8b0ab01aed07eb81c2106ff6dcb686c106fb04a400740660684c1f81d818c1e83a44804961f6d4e812a00030623c1c8191107c07406107849f0669c39c3f848c9fc1b630ec06e9c18a900e3c1c41d81a5f0bf2c8941ee21d0d4187d1300020ec00206e0fe00180907006870184c06e741dc198b0e126fcbeda5a047fc88ca8c1de400db757076dfe96c106b881f340779a1b2d4e8194cb53a043b2192010a3ecfdb8a0400941fd0031019c8f801019819e90030a0d800c3e40081e7c0018d85de701815062067c41e770819391840fe0b447507adc72019ad2419e3001857064243d43b2e5201061ac186d01c35551f75213b0ec0b9b9ed76a06e5328ec1066a03fae5201))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v858 : CC8.value h 858 = h 3 5 10 := CC8.value_turn h 3 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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


theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.main erdos107CaseOneProof erdos107CaseTwoProof

end OMACombCase3


namespace OMACombCase4

/- Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1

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
  ¬ (h 11 12 13 = true) →
  h 9 12 13 = true →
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
  ¬ (h 11 12 13 = true) →
  ¬ (h 9 12 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  by_cases c0 : g 9 12 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
namespace Sol_0
/-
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,false)],[(2509,true)]]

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

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ed0e800a98700400a900dc9660400a700dc9640400a500dc962040380326180100c00a98600403403a5d901001d80321d801001d002e1d881001c802e1d8010020a3001bc2e00261d9010020a2001b02d40261d881002940372d5410028c0372d4c101500fa8550404c036a154101100da8510403c02ea154101000fa7550403802e9d54100c00a97570400eb00c87550400e900b87550400e700b87530400e507600a875504008c003881cc02a1d4c1003800261d4410018802e5944100700c86550401402e1954100400a7651040085002d4000003c100876540400b20087651040600372d0c10000003fc100dc9440407002a1d0c101f0098746040740261d10100a00b96430402002e59041006009864204010025d908101800000df04025951010000003bc100dcb330402002a1cd41001d4021d4cc100400a8725040000008f0402a1c8c10040098726040000001f040261c9010040065426040000005f04019508810019c0290c881001940290c8010018c0210c8010018401d0c88101f0074320040740190c90101b0064320040640150c80101e00b321304070028c854101a00732150406001cc84c1016007321104050018c8441012005321304040014c844100e0043211040000007f04021d40c10000002fc100432020401800c841c1004003210504000000af0400c840c1 0x116e0fd976804016c0ed976804016a1bc0dc97680401680f60cb97680401b10ed87680401af0ec87680401ad0dc87680401ab0eb87680401a90db87680401a70cb87680401a51ee0f987680401a31ec0e987680401a11ea0d9876804017f1e80c9876804017d1e60b987680401a20edc9580401a00fdc9480400e10cba94804017c0dc95480400b60cb95480401711ba09876380401760dc962804016d1b609876280401720dc94280401b2098742804016e0dc93280401ae09873280400f509863280401f70dc43280401f50db43280401f30cb43280401f10da43280401ef0ca43280401ed0ba43280401eb0d943280401e90d843280401e70b843280401e509843280401e30b743280401e109743280401bf08743280401bd175065432804012516e098761804016c098741804016a098731804016809872180400af098621804016906542180401200dc96080400f7160098760804013e09872080400a5098620804013f06542080401a5064320804007f098610804012600edcb104012400dcba30400ee00edc940400ec00edc920401803b2e4010032000c50022000e50f900dcb950400e300dcb900400e100dca90040000006f04032ea401003c00372e141003b80372e0c1003b00372dcc1003cc03aa1d41003c4032a1cc1003bc02ea1d41003b402ea1cc1003c03ac02a61c8100206c) (cond (Nat.blt j 3) 0x13aeba532190403ac2bea853219040328fdcba09040326edcba09040324fdcb509040322edcb509040320dcba5090402fedcb85090402b3dca75090402b1dba7509040370ec8750904036eeb8750904036c2fdda8750904036a2fbba875090402f0fdcb3090402eeedcb3090402ecdcba3090402eadcb530904027cba853090401a5fe543090401a3fd543090401a1fb5430904017feb5430904017ddb5430904017bfa54309040179ea54309040177da54309040175ba54309040173268a8543090402b2fdcb1090402b0edcb1090402aedcba1090402acdcb510904023eba8510904023ca853109040165f543109040163e543109040161d54310904013fb54310904013da5431090400f5a76210904022ea8521090402fafe321090402f8fd321090402f6ed321090402f4fb321090402f2eb321090402f0db321090402eefa321090402ecea321090402eada321090402e8ba321090402e6a8321090402e4e7321090402e2b7321090402e0f5321090402bee5321090402bcd5321090402bab5321090402b8a5321090402200fedc980401380fedb980401380fecb980401330feda980401330feca980401310fdca9804012f0edca980401350feba980401330edba980401310ecba980401ec0fdc9680401ea0edc96804012b0eba9680401290dba9680401270cba9680401700fe9768040 0x1fed54390402fdedc54390402fbfeb54390402f943adcb54390402f7fea54390402f5fda54390402f3eda54390402f1eca54390402efdca54390402edfba54390402ebeba54390402e9dba54390402e7dc854390402e53bafa854390402e33b8ea854390402e13b6da854390402bf3b4ba854390402bd476427a8754390403fcfdcba290403faedcba290403f8edcb529040227ec9752904036aba864290403f2fdcba190403f0edcba190403eeedcb5190403ecdcba5190403a1dba75190401f9ec9751904043eec8751904043ceb8751904043a3ebea875190404383e9ba875190403bedcba4190403bcfdcb3190403baedcb3190403b8dcba3190403b6dcb5319040368ba853190403bba87431904026ffe5431904026dfd5431904026bfb54319040269db54319040267fa54319040265ea54319040263da54319040261ba5431904023f334a85431904037eedcb2190403f43a5a8752190403a3a874219040375c964219040373a964219040328a8542190403f4fed32190403f2feb32190403f036edcb32190403eefea32190403ecfda32190403eaeca32190403e8fba32190403e6eba32190403e4cba32190403e2ba832190403e0367a8732190403befe532190403bcfd532190403baed532190403b8eb532190403b6cb532190403b4fa532190403b2ea532190403b0da53219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40433543ba0b0403eb762ba0b0405f2321ba0b0405f0321b50b04043ba76b30b040429543b10b040571873a50b0403bf762a50b0405e6321a50b0404f6854a30b0404f4853a10b0403fd543a10b040565872a10b0403b3762a10b04042776a530a04042576a420a04042376a210a04052f649720a0403a9621750b0405b0321750b0403a5621730b04012d217540a0403a1627530a0403e7617530a04037d627430a0403e3617430a0403e1617420a040377627510a040375627410a040373627310a0404f8fdcba590404f6edcba590404f4edcb8590404f2edcb7590404a7feda7590404a5edca7590404a3feba7590404a14eadcba759040560fec875904053eedc875904053cfeb875904053aedb87590405384e0dcb87590405364e7fea87590405344e5eda87590405324e3eca87590405304e1dca875904052e4bfeba875904052c4bddba875904052a4bbcba87590404b0edcb6490404244aedcb86490404acfdcba390404aaedcba390404b1dba87390404a6fdcb5390404a4edcb5390404a2dcba5390404a0dcb853904047edcb7539040433dca7539040431dba75390402a9ec975390404eeec875390404ecdc875390404eaeb875390404e8db875390404e6477ba8753904046cedcb43904046adcba439040471fa8743904046fea8743904046dda8743904046bba874390402ff 0x5dae94a8101485dae14a81012e65ee90a81012de5ed50a81013eddad50a81012ce5ee8ca81013dddae8ca81012be5ed4ca81013cddad4ca8101bcd2ae5ed0ca8101bc65ad0ca8101bbe1ad0ca81017a219294ac101ba19e61d68cac1019de1d28cac1019a65928cac1017821928cac101785d928cac1017ea1528cac1019b61e950a81012edda950a81019a61e94ca81012ddda94ca8101add5ee6290ca8101ad598e1e90ca8101ace5a90ca8101ac61a90ca8101abd2b5da90ca81019818bd9261ca81018b592614a81018ad925d4a81018a59260ca810189d925cca81017b195d4ca81015fd91d4ca810138d50f686c101a914cb686c1019e21d72c6c1019da1d6e86c1010be5cee86c1012e550ee86c1011c5d8ae86c1019e20cae86c1019d94cae86c1017be592d86c1017e6a1ed46c1010865cad46c1019b9ccad46c1012addae8c681012a5dad4c6810129ddad48681017b61d2946c1017ae1ce946c1011fd50e946c10179e1ca946c1010d5d8a946c1018f1cca946c1017861ce906c1018b96fe1d68c6c1016f61d28c6c10159a1528c6c1013ca5ca8c6c10109dd8a8c6c10158214a8c6c1011adda948681011a5da908681016d10a61c68101898ca5d4681013ed909d46c101888fd58c9d46c100684fdd89d5068100fd589d4c681017f0c9d4c68100fc589d0c681017ba1d6e82c1) (cond (Nat.blt j 7) 0x15f3c97e53b0407e0cb5db3b0407bb964db3b04067bc54db3b040679a54db3b0407b8cbada3b0407b6cb8da3b0407b4cb5da3b0407b2cb4da3b04066fc54da3b04066db54da3b04066ba54da3b040669854da3b0407a8cbad53b0407afa87d53b0407a4cb5d53b0407a2cb4d53b04063fa54d53b0407a7a87cb3b0405ad975cb3b0407f2875cb3b040775964cb3b040635a54cb3b040633854cb3b04076f964ca3b04062f854ca3b0406e4864c53b04057d97cba3a04057b97cb83a04057997cb53a0405bb76cb53a04057597ca53a04057397c853a040769a87ba3b040571975ba3b0407b4875ba3b040736965ba3b040735964ba3b0405f5a54ba3b0405f3854ba3b04073ba87b53b040563974b53b04072b964b53b0405eba54b53b0405e9954b53b0405e7a54b43b0405e554ba83a04053797b853a04072b874a53b0406fd964a53b040674864a53b0405bb6b0854a53b0405b96ae854a43b0407266f5649873a0406f3649853a0406f1649753a0406fba87d52b0406f9a87d32b0406eecb5d32b0406e9964cb2b040663764cb2b0404f997cb42a0404f797ca42a04053d76ca42a04053b76c542a0404f197cb32a04053776cb32a0404ed97ca32a04053376ca32a04053176c532a04072e875ba2b0406b1964ba2b0406af964b52b0406b9a87b32b0406aa965b32b0406a9964b32b040523 (cond (Nat.blt j 8) 0x40063aa5b7296810018eccbdb85a0400639a5b6e1681001960063c6a1f2d6c101bde5f2e968100193c87cba5a040062fa5b2e968101fa0193887cb95a040064da1f2e16810018b896cb85a040064c818e3a87b75b040062e372f952c101bf7263952c101b9725f952c101bd663b2d2810018ad96eda4a040062ae5bb292810018accb7da4b040062ab2eb552c10018a8cb8d54b0400629b2df552c10018ada87d54b040061fe5b72928100187d96dba4a040061ee5b71d28100187996db74a040061de5b69d28100187596dc54a040061ce5b6d528100187196da54a040061be5b615281001879a87c54b04067f97cba4a040061a65b2e928100186796cb84a040061965b2a128100186396cb74a040061865b29d28100183f96c874a0406a798cb54a04066f97cb54a040060e65b2d5281019ae5f29528100183596ca54a04066797c854a040060c65b215281010d4182f96c754a040060e6a1ed52c101e92a1ad52c100182996ba74a0400609e5ae1d281019c662e9528100182396ba54a040060865ae1528101095ffe5add5281001820dcbfe3b0406bda54fb3b0407fcdcbfa3b0407fadcbf53b0406b7c54ed3b04063bd98eb3b0406b3d54eb3b0406b1c54eb3b0406afa54eb3b0407eedcbea3b0406abc54ea3b0406a9b54ea3b0406a7a54ea3b0407e6dcbe73b0407e4dcbe53b040 0x7a94c424147400dc755056c57d4ced7fc5407300063d418b6217d0ce95921ad4ca8186ba32a055a1e886c02588420133ad50864196c542a040063bc032e58810c4ac02a150412b25bc53c124013c5b1e15e10150ae86c1ea542190429869800642108042610860146f77584cb32a047c00066f372ffaac10019badcbfa8b0407fdd9fec8a0407f9e9fdc8a0407f7e9fdb8a0407f5e9fcb8a0407f3e9fda8a0407f1e9fba8a0407f1d9fba8a040066ab72faa2c101fb767b2a28101faf67aea28101faf27aea2810019a2dcbfa7b0400668372ff96c1001935ba7fe5b0407bfe98fd5b040064c7a9fed6c1001978dcbfa5b040067bba1fe96c101ed663fb568101ece63fb168101ec663f7168101ebe63fad68101ec7663ad6c1001921da7eb5b040063ff29fad6c101ddf25fad6c10019bcc87eb5b040066e8196ba87eb5b040063db29bad6c1001921c86eb5b040064f372fa96c101dff663a96c101da725fa96c10019aec87ea5b040066b2e1fa96c101dd663b7168101dce63b6d68100192a96edb5a04076f98ecb5a0400649a5bb2d68101dae63b6968100192296eda5a04076798eca5a040063fa5bb296810018fc96ed85a040063ea5bb216810018b3ca7db5b040065cb21f6d6c100197006486a1f6d6c10018f6cb8da5b040063d32df696c100196ac87da5b040065a2e1f696c1)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x48dc8cd8cf71fad6c1073066f4ea81a2a183f83065881b690acc2c12f977f02e9508641141aaf6fb6eddcaeb3b04e80ec02ac182400192707773d3b162bdc5eb3b04e99be2952ccac100196c061987e8183c2418bfae90e4157722100a7437048390292a8d90b62806390193a2287625e0a32b50b04cc4cdceba8a05806bfe53209061b28ca81dcae53b0400659018fc5701fa00ca9620402950cc12418e84244222242c1922dcaeb5b0403fad5417746aa0654e2070001839060bd5ac7d418335a3587b45dc32ea1a0162c220edca51907b7294a41edca53904f8c500a74330418e03fe069bbb7290641dcae54b041924063e818b247a4ba5387ae00ccc18310609d58c7b7ae90c241eba431907b7290e41ba4e53b044216430a05fc018f486a532a04006beba421905d0a946c196ca42a0418a374c952bc0068e9b8802e90d4100192b06091e7fa00dcba105bf55e54b58cd8a5c1fd36f110ace9436419018026150a01682c97900060847bd2c5edc8e48cd03631800649c18be06081a52a1fa39c060f95d8b90ba0186c00cb9420419f456f1fd1ed00cb760043fadda010fdc7680403add54134a5bd00ea53505ba9d819d0a2d1f8d00cb860043f721a015321b6874ba3b0447ad217430a061ee8ca81062ec0062c818fb390060c95a8ae13f87b802950d411e1dc7ea5b04ae99b0190c4201 0x164e542b31b044dd4d43f9f061948ef2938cac100197967f0629d71f91cc063cc5dd926f24a2a90e97af064184d5d0e1b150a81400062b5a9c7ac1cc1b9da43fb1da0107100ec755048fcb940065d0391ea99e803ae95411818ed1714de062a5a8c3f418e117500ca8600402d50cc100ba43705991afaa1accac141d84906a068101c819c186b0f2001bf723ad6c16af27b0037150a010cb169063941b0037215416ac2780019696ad0975428041974065f8187e67806f381a6616c0f2062da5f72968107c86ca42a05ca42b31b05edffacc42413322b40a51340019ac0658c18710bf0e10638c1a785f5061e57ac8f4906685dfd7ed6bc3a5acdaa42f8db4da49fd9b4fc49c45a4c269062f402d50d416684aa16e4b00b40fec868043ac25d4ca01531ba0b042a418add97eb5b054903fb65a010659c80b47332b1261b2cca8122652e2b20bf12c0bb07d0019a45e3063a4187d061cc1fc2dc9ac8d41a725ed065201ec03b2e8417765f25a66ac6a20b500feba504d8c9d4f9c99d98c2a84ff723a96c107f23e0a307d3344a05284b03fc4a60aa065b3fa8c424107986c532a042e7717a8ec10b4127076001876061b16a08c994c8a802e90cc11bb729424179a3d2e98e01966064f018f423852e4b27725f00cba768055e50c6d42c1a74b53b053e40061c089018664c1b06b818c8f8032e9441) (cond (Nat.blt j 12) 0x10e71f017c0fd962804ad44066bdd0ac42c1742cb1b04187f001a375b216a16c065b82d08156e21d32cec106185dcd506cc2c1874b31b058c40005431105ea7b294c6412f2007861b294e814260ee5b00652a64f45c0068b96a4584c958d4b8458c196506095ce5a8c69dd0ad42c1732b50b0402e944c12019a00669158108a1ced46c16275ab629fe54109042c49a819aa000372a10163a0e32be0bc0710bf6e42f0001a2607b23d2b3063ac4e4bf58b4ae418f36652b70a330b8dff5cc59ec5fc02dd44c100ba53304fbd5f419f3065fc607b0c39aa12d4ec12ec066c81aed00bb53943c429c2dc2ec02dd0dc10b952e064c8197ac87e53b04063e06390032a188186cba3a04ba13803b02d02c82d82dc5c329394ec10b70772730019b20702320638018e80780626b86a80601b41ac2b0065064b06c01c84f01861b2d0a81063fd2f471448ddc7b290c6412ba0b8270341d019acd9eba7a06e9d0c641001b6f37d3777a77334a542b310a044bc19e2480066ac18e16b11ad062e41a48ad97819251a906b692dc4d418f91a52a906a4cad61a950a810b224800ca53304032d4c4137c0735b206d06ca018b2005310105de44abb2944241ca4eb3b043825f7292810658819a03e401aa45f418b10ab0dca7680403b2954106cfc03294dc1ec5320907b28c82414a2478ca5eb3b05dbc03facd41 (cond (Nat.blt j 13) 0x6d538cac1eb5210904192a86a521a04e86972cca81001aa6065e4af5dcc3adba45a0ccc6e46ec19bd37d6ad06106eec19fb0cb7328041b6b2c5d83fae1a010cb860806e1f952c186a420a042202bc01b0fe5420904cf07e00069f86c41a736a11bb1b037173f3632610fe066bc0069f5506ed819f8065c06c06c819b43746a406da5b99af0cb83e82805f8b06d8c18c70c1a726ec6a01ba7a41af43e1a037073e1b3069b08e85d4ce88a018b63ac672fea3209041a671aa00ca0ac8381da0253e0a91681ab3386f01f41a8060e002b17670bf06ecc1a65068edc757d41b4cdc6abad504241530676120eba7419040069dc506cf46a81b636e01786c6c41a3853a10c90584c5e886a421a043f41a67eba7439059b000619db8c6c57f468818210f037f001a7306b846981b3f6bc17400c864505ad4da59e4c941b3c0689c19e706885d2ea0e8174ba82a0402a10c41286a8021909c100a84210469c22fa06181af06985ec0ba4eb3b06e938cac1063cc18eb0e6363001a6812606e813d8fc1fe8000b621104b7e2474001a667610075422045e0cf19b0be1d0ad46c1742ba1b05db9db0c809e85cc2a00069881ab006ac419271753396692f5329064bc2fda842dcbbc9e5d00864250402618881068ac1a2106de4018c808100642020401908481066e16065b837218a0186cb73a04e2f86f8 0x173f06acc9cc1a3b87ba54a053817f81a78427531a04d2818eb64ba53a0612e94e816c1aef0cb8428041a78327510a07fa94424187ba51a0610a946c166ec9ea84a041a6d0327a952812b9069ad0a5d4681002e94ca0116dfea531904ad400818e67626f623072e262068a99d8c0111b44c01819f240522b089906ccb0018f777b7336bb0678c1a694b7066c45a0a8c03ad4d41feb5309041877754dc1aad001c2457a4e63418ba06289780989de00062fdcedbbc8a5fa5c9c8ec1a2366f52f148981d4842015b25b687ba52a04aaffa94864101295acc1a610c19ab1602a91e81019775c7b41aa7001b2b1418ba7366ea2247e4722236067f99a92914a842216b2069821ee94e81066a44f8a9c79bfa94c241065d141ea06a90006fed6dd6bd2f4a9418ad001b270cba5480431fc06fe55bd2ec187700ba53504072300cba840419f62c19f0dcfba8a046dcfeb8a07fae94241feba539059c06a8e065dbaebd4ec101d8018bc6a4068cae1f94ec1065d469c6ba5fe3b046064e01a76b87e32b040062d9ce1a801a2ec87eb3b042d4193d065c468fae94c241217530a041a7187cb32a0721f8cac13a9064c40065d0197c12c6ee36006e06689bc819d312648cf0b985c468c3d1df032e8ca0136f2403ae8d41069c01c479c1a6e064d95c05e8196a17c0aa1727200a736a0dc86180402d50941))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x16780dc64280438018a5feba10907fae8c64164cba3a054d81b681f1532a10b04006f984e029c307285bb8015084c10629c18f3661001be41360a5071f432d90a0107106aec1a7500cba86042c9106aa90062b1ff9ed81ec1a667a8081aa4328060c10f01c3d06ba01b22072145c14e85c55b01aec181b620761c5a4824a06b9807b506994e7423b706b9c1b25060a407b406991ff018aa06e9018f0070ba74219041c3a06bfc8feb5319045b14d85b55a01ae80ca8428041b3d071feb51090458e10ad46c1942a51b0727ae128106af407f406288c80bf0e6be07356e1e106b801abc06ce327ad4e81c9ea74a07ed4c82412e50089492fc28006ecc1a6596a542a042884901ccad81c4194842010cba8480488c03ae94c11a5eba5219049be1a94828120adc03fa95413f83f606bc01aec1028373faa2812b706dadfbd606ac7a9d08641005fc1a6b061b5ef4806abd91d4d48a41b29063f6132d4e8187cb53a05306ac5e6cc001a6e068e3f950864137937b06b941ae91e5a94ca8107beba531904307806995edfb21d0e41481aa801ee7ae1d0e41401aa6001a67063f4014c81c1063b14a949919b21394ec106bf41aa31fae944241feba519044f425cc42010c1a3c06f06183ae1cc641341aa300183c12a301aa2007e8e0cba7480490dc842805ccee1394ec106901dcdc9c984182b3f5 0x113f06ebc03290ae6b8852ba1b040060a0cf01b24071d41d6606ac1dd89b82614ca014f7853ba0b058904e8365c86010018745a633c060d818b63fc001b7f0638c1aad3dfe41bf900eca840403fb294106084cd41afd06bdc18a726600fec8504bb01aac06ee003fb2d4100fedc6048cce0c186e5a0336ecfba8a04182f0692a474e0018bc601b740d975480579425d4c201237073d81bae00a53030419adfa532090419aa06a80198d801c3f2f71e62818cb81ae367a1d2810e606d941b2f94c853a04006ee81c2906dc418b5069fc1aa77f923712c06ff0032e598106fe41bf706df81b280fec968048bc8cc026180810612be061f8906de83b00295094106406bb47301aff181c343eb509e01ae70f9096ec8b81ced069e4bc00572060f019680f966463efeba30904bb825d48601521a30b04006da0ae0187e065f8c988a4183c001ab106dcc18b3060c4dc4f8c3b52e498cba81a39001b662b6444370362061c0b9cbb0032e95813e10cb542804187a061a81aa00018a7009754204025d51010975408047e42cc25d4420106bc41b3b00a54050550a8c6c1fa5421904af48d01af800a5101041c2406ff0d9f27ae96812fa2e206ad032dd520106ae4d9c3989eb7fa5b0472a4c9eb74a041af513e00187a00754140418b7062d418b1062bdb84015084412f02ec06ab818fa06ad19a018b2) (cond (Nat.blt j 17) 0x435be067a8197c6aa2f2a54b31b041c217b934db43f4c10006fd003fb650106cfcadcd8c1a29629066cda06dac1b270648428c1e9cb532eb2c3ec4065e47a52b31b04369482010019341f506eb81c79072fc1b20070b02801d96f8890cc5ee8ef8da25b550a8196cb32a054f019e0001f41d01afb069841973a52b30b0402d4c4c196da52a05ec0d880064b4b847b81ba706bdd88c18bf069d402e951413c1b6007806fba4210904306fbdffccd2952cc2c11fa068e0006f94c06cf4bb01d41b01af387ca42a061f2d0a812f8421b30b050d81a345ae001be1331067dc01d4c9016fc2a15ec06fb0d8c1d0af2e948424106aec19b306abc01d484815aa06f9a5fb2968187ca32a07b2becec1001caf00a8547041ae906fd41a5f06006b9c1833070cc1b33089f41c621a51fb4af0018fc06ee01b6006b981a0183206cc81c326dc06388a848060f0dc01b381fb32800a754005e6765fa96c15c5432063b178819ec3726f2070c818f82f700a542304ab4ac4029d09c133706a9ae9c8424106abcab13639001b3a06db01ae0060d8da81b320728c032614c106106b841bed067b41869fecba1907fb2e8a415bd6f363b4bb007652104365d0a0100d9744041b7e1870f4853ba1b057dd6ada06f8c365cca0106d983d90a614681851ba0b040060fc19e3060accfc1b27071e01ab3105074bc62f5 (cond (Nat.blt j 18) 0x14e6001c6f1c99c007191d98dca90ed42c1068ff69394ec196da42a04ebce91086d42c1070f81d00071f01df00c036e5881570072f43902ec1b62071a01c3e270001c3306d8c1c6f0e30b90ba06d841e8f06eac1bb34b70749984b1281a6f063acee42919858e4193d7774393032f7072f08539237421ba0b04b88182006fc0192837e07037f070e804393723b10f687cb54a043e41bee237178d9eb74a042941c2167b0ad0719d4cae82c116094cb53a041bef06fa45e42942980141b3c07306e912b81d280bc0b3452a8ec81936db6ea5b041b394310719c1f018e300ecba304606ea95072cd8d14c08b8ea41c6277206fa1b37657e7f41f83a296ba32a04006f881b38071901bc406ea02e01ba0352981e9ad01ec2bceb8193207900ecba5052ac20a23aa42f2282eb072c00070981c3206cd81c6206d00ecb85041ba5073e02d42b01b7d2928ceac192fdb7ea5b041b3242a062f18a81a6037406cc1fd832d4ca0100b54310418f80cb42180452e5072a939d49c02dd09c154ba32a05c86e82c106bd81c265721b7001b292be425068077001bfc06306dd0db01b2c070e02b0288193200ba5430589c1a310648c19214750ced4edcfc4193d063bc1e4cf1cdc1a752f32f737e6c1aeb06bdc6cc3a5c86010606a0001cf006cb4192700da65504193000dba6605e06dbc29c1f8aec036e5801 0x106e941901d201c5072841956cc18e356d5b70639d5ccfd41ba7072cc49c3f43f81ab706784193543900b750305c98af0fe4186a062a81c386a600cba8004e80adde84eb41bef363069ec196b5f307522e076071f5c86d42c100019084012747e2001cb7072e01c71073e81b7f7de5ad062f559d6c418e156d504843e01a3d4cc84c88c060d46072949f4406b9419f72a6742b30b0402e8c4c1062d41c2d7fd001cb50758c1cb4441a3a0c1ca227a241b7c073dd5f81b7e072a83f83d10065d0d8d4c9c115f0c881be86d6b818be56a53c06e88206c80186627f062b01c2c2a201ebc9fc18b1077ac1c2b101c2f2a17ed060dc18b506cbc0071b01d611c1b7a681cf557606df01ca80fc0f238197237452c065d1398800a8543055e4bfc1be532a5390f206dfcb89ddd02f1eda51090419f2632634060c01ca2eda531904014c40c13a03ba2690f2c6c106bdc0071981b74501cef57006dd81ca20f60ec20196c36e526065b9380372a1a0132453306de41c6f2bc7712ebb5421090419ec3bc62e077071f01a36da4eb3b07697acec130dea90b2c6c1532b10b041af2001ca607294036a5881068a81ce706db0c2d5e818aa53457e062b94e81b6e071e83b83903941b72564073ec1a7e066c818fc420065889f499290ad46c12a3076ec1bfb67d22256f52f36827f06edc32b4862a51b045c03))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x5d9c25c842010dc6408051be1cae86c10638868418b8001d692bb4cdd41be1073b45844dc70c1b2106695d8c18e5072e41c732696e106cac02d4c8c122c12e4a6001e6f44dcc1bbf073ac4fc4d41bbd46b377064cd19c1c2f081aeb0659c18fb061edad418e3071c48cc2ccfe08d09f499cff41cb7001bbe073a84f84d1037246a064901f04d48d889832e9ca0123b07095c86942c1265072d0034dbc1e41bbb0739c4ec4c44c81a7d061fc187d06dec1ae906b954941bf523346512f0f10919c8e49a018a9267001afa065f818be071b1ab1ae81ba622506ed1cc12806fcdac4a3a97ecec10f406c8c4a49840073c01cf128db01d81bb8073904e04b81bb63ae424597a17901e380d962180418f7063cc3658c60196cb72a05ebd5ee5b2dce8196cba3a04e850fc366d0b60788d0981ba506dfc1b73071965b28ca810e866643c001af5069d5cddccd0901ca9721b30b040073981b41baf072ec4bc4944981bad06ecc1b01d2856d3fd5a906ffcf072ac94f95a5066948f91dce9d59db1c1af3069cd78550acc2c1734421521b30b041b67da5e32b048f9d2948681072d41c7f062f61d2ccac1001c790738034f306e9c19c1d225a306ea41cb51290ff57f065fce8550665b5063955bcaec1bf33382470728d59c1bad661663077e4ff01ba33b1eda5309057230069a81ca0231001cbe 0x13ad0703b206ff81d2a00ecb530767ad52810e0072f80141bff065c47070cca72d0748c1a6d0759cc06d3af0b917b1720669c1af71ef5654e14a516fecafb5b052c97c9ba01ce6067a81ca81e4d9ea74a041cbb94ca53a041ca423b1603ab06e804fc8d00076f0600a8533041bfa065b0036ea0c1070b419b90673a906fd41d2117516b0075322047e45881ca60d96208052e5bcc18fd23f0019b6076a430643a60b017216932806be0197e53c47c166feca539057a41cbd067841c7f229069bc8dc4fd3a400623a40ae17016706fb99071e0806cd01ab46281d18c1be4101c260eba548051ec7d019b3771a53b30b041ce6276001beb158e4446006ef41c7f7ce841bed073e45b458ce941961475070f43073942065d419296e32612752620e1005b058c46240d0fc1be0541c740aa06fb01cf8162070989907c49ac006fa41beb073dc5ac584e8c193f473070ec5883621090f81bb162306efc2a5ef50a49a81971263001be862e06ab9c37e06fa81cf616a1607ea76c4763a2064f81ab04727b2070e8f950a01972012071c5b37d06fa41cf516913f06f9c943c078e5fa5c8c1e20077f01abd67d7f147313d064f51c5ac4406aad89765facec17ee0709802a0c84106ae4182346d06acc1a296ad001be416660de81e3672067a47013a064e91b81c367e6074ec1be6073c84f1ce1932cca81) (cond (Nat.blt j 22) 0x10ae3f0693a0fd019b04e4072b01dff00b7533041b03e45065dd9949ca0ee946810748802610d810739c260c420127227047b001c35070dc1d631b71ad0a93eb5538cfbc19ab4bf0729c197d06826a3f7462060d41ce5425874b53b057e81d22001d25070d41d611b51ab0a73e94d384fb461003fa94c142d3e3070c819a84bc0729019a20651ab1220f862862606ca81b34073d81d20073f1d915d9ea84a048d01ce126d065bc98499400a43e60f0070c367a95281527073cc3d40076883b802a550c1072cc02e54cc1070b01c2e074e86b8690280f88c4ba3e6066892d81c7e7c1cba429531a04823b2a516e101cbf2a1873ba1b049c90a5cc6815216f5001c28070a81d361aa1a007c3be212d8f88197e4b2071e83a052382a216b060f9b072d818b606cda1c6e82c1078941cbf07a8c1afd763074c401cc40c126446a1f526543cb51a053f40071a17072c818b200c974504025d0881070881c24074c06905e81d8ee024b03bc065e12b01c74065a89890bc19602370140753b70708c1d2f1a31790709c19793c1a75070ed2735074ac9723072d48fc1bab081caf062bc5ac18654e91f0001cf207098197820ec58901e25073a8ce436a10a01069ccd070e50733074a5c841cb323d06ffd5e41961070841d2d1a1177075bc196f481cced441ee1ef0619f67ae128194cb73a041ce1001cee 0x50825fb6d681fedb319040693077cc1a31072d7fb6d4e415bc0eca7680418a3065ad6f7fb6cc241520ca4db3b041cbf97eca4a04023ed50864106fc01b26277061b8193a075e13a12f400cc6690046ae009067dc0259f00201db44e7007076c91c001c1db200cb952040181cb7006076a80181c7f005072a00101cef003076880081da300307a8400000fc1001c6e071b01d7a1ee1e40e042206c4fa066d040819aa2ed3ec42e2ba065a00078c8312b0f3071ac1c6d075e47b478c2fd0841ad3e509419e14f5141cbd07e2e52a400ba5320419f41ad073e9d8818aa2a42b21b25641ba001e301290f1071a41c6b075dc7ac7842f4ffc1a53dd08c19bf4f30c1cbb07c1023e906f53106e2e37357a7073dc1b771ac061075cc6cc187f0601b4073f4a9c0078bc1da31280f0071a01c6a075d87a87802f0ff81a13d908819be4f20cb85480402e14cc1072e019b6078ac1e5947c5d406ab0df650ad46c11402e1d1412a1067073d10a14c6810749c365082012aa2042a106680e001d7c071841c63075bc78c6e42d4fdc1853bcfec19b74eb072cc1e263c1aa73785124772419b307412123107ab436e0ca0110c1c197e66c27994ba53a044073bcad909d4c281001c3d070fc1d6b1bf1b50b13f3753acfdc19b34e7072bc3f49b49f19a49d826108201073b109d44281001c3a070f01d681bc1b2)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x7fb4c4241069e01ef94f5461421530b0550b4c6c1560ba7d54b065b2e8a814b6ba2d31b0419f300280285bb8206b1d8a9b8800a006c9c1fc299bb41f673e8120076841da50d0e81df7077b419fd137294c2410608819ac068801b7a066e8774007e07d0a46eb153b01a7b06b841cff07106c218ac9001b2407d07c0a307d903f41da26ea6819603e5075f840669019a6b54db1b0566297ff06f066a460728470689d0d81df3001e81ec1d4284037294c107a8819118c1b85e989f2bb6d681ed8fb5b07b6bed6c10eda868041881d2f07be72976cec17a2077c0c07cd81d76075ea1d36cec1076ce5fb6928110bac18b84ee52e077a01dea0668001d08081071dd50ac42c1067f0f10007606a00fedb50448c5cc1ba4361cf6c6c1a42db1b042062e818bc52807790197a067e01c72001b10ae90f6c6c14ea065e149800690704e818716e200076b01af006306906806f6b6008543505ae41ef021ac473b02f34b7294c64100dba55057bdfac1ce76a707785391d294ca81ca5db1b045a3fb6c4241001881859fecb53905aa9ab81f22075881d6607acc47e4dca74390438cf2260628c1cfb4293b7fecb31904079575aac1d7d442e372bed6c1ec8fb5b041cf72403ee95410eca868054c41ce9302062ac18a9241db15e3066ec1c21001ae061f075e08f37290c64124196507694fcb6d508641 0x41d42b40372954172b075d4cf01c01b49075cf6e9086410ac0bb73a06907090307006b06a425310a041afb523068fc006b8032ea060100a8211041a3e0982108053fc1f7dba7d32b041f77003c03a82e02d80372d4414b2732001e2b0e706dbc3b83b08a81b3d52306d8c1b3f4e4075a5207cd436e5fb7168163a075d95ad6f81b6c001b6d0e80e30ec06d841d675214e22825a1067b4d235182c800e506db01e280e70e20eb241b60075982cd9c889cf52042d077993841b3c072d076fe004210304986e9504241067a81e30204fed85390482c1d7b975db3b0500b1078b08fc1a3c00399bcd9941b653400bf078882f81b660e30e50e16f822107807d9d506cd13e81b3a072b81b364275630d85428041d3f076fd8c42b0866b07cad10ed9628044078a95e08e830e96218045001dfe0e152552906606bf8d56b07898b062c01d74073b89762001dfd0e006cd41d3b06ef55b419e10678c8a6e94c42410a556e7a0001dfb0be1fafedb439048d03075c0607888ec959c02d4c0c10630a6002efb7eea281ed8fa5b052a1ce81ce6001df50b84fc87da42a061f6d0a81feda439048c58b81fdde800ae0b406eec1f6256b96cb42a065b294a8177507807c1fe22e2f7002b82c42ac1f33074b818c1d2400fec94041d3929bcc1eac06de72d7b4ec1071901dc19b23340753108041d29077d41da9) (cond (Nat.blt j 26) 0x17e60edb868041b69db87439041e26001ea516213b1680667257e15ac06df45a81ead3daf5eaca101ef906ce4032e1541581f397e206f83b6fea2c16b740183758007a881be613f165354ec1f315a906de81ee007889ca0b25bfa4210905ccc1cf700fa5450545ee062b81834075d9dc04a02affb6e8241edbfa3b041df4069c21f6cca81004b84e41bbc00da84505ea76908424100cb857061ee90a81077e00079dc4cc4e84d04b41e7f61ecc1ba96b7a542109055f44ec1f3506df81834060904861ed50a81064d41d6f077d43b6dda011dac01ba000da543041b75101bb306394e7a17b1074fcae0f00fd535041dea07693b23f56c1032fb6a28107684424ad01de7004c7fb68c2412c6001e6c0ff573075f83b2dda01feca43907fb28c2416b7421a30b041b742a5ecfda8a041dbf003f01ba6062e1e901d32cb8ed5b07b2bf4ec1075d801260f6241c9ac6df690a810cb72180400f707ce0406c80032e954100a7533041c6c06fa81cb606890dcc19605b607998fd8007cc83f04803e43e802e94dc16c5dd27660a0202cc1ec297fb694e4119c0c1d790e60e40e83da95a85c9c193b0a373952b4b2a74b31b041e6e079901aa0067f91bc006b9d5902064e52c14a41e6d06c841a73003d5cb850705b0067f81b205280699019ec1b6e8c4241003c81f2b0ed0f30f9545c4c76007f (cond (Nat.blt j 27) 0x56bcf47542a310a041bfd06aae5b2d4a8196c852a043078fc49d9fffb2e8e41070b1ca18cc01b407cbc1a05e53b52d31b072ebb4ec1126006906a86ac6c468c6bd60af76e07cb018f8063d8b981841f26dca320904a37848194c4201281da011fc8866c00edba5059941fc187d63f6fb0edc768058ac1f7b062f01fe8005fc6b02a8182506fc4187796b542a041f01ce0da54219041faa97eda5a059e01e32005ec6886a018ef07bf4af4028c814100a3101041d770a1adfa598d8f46061dc1dc1cbb00da313043e4182c0d88dbe1acbb2ff6ac1005f41c20063b99c9d981e2c07297ecb5a04017100db75505bbc1a97f81f72063ac1fbd005e45fc1ef40053205041ef90719c67e162d071f41a23071cdfa41c2b2058dbb41e27339667dc8531904007ec05d85bc5f01e9ce41ef707e91fbc5f9fd402e99541306069f81af2363071900294c4c10053105043a5882017bb070fc1f64062fd89c19fd071b7fb6e864113c005d85a41a7707bc41ff8181c3d074a4a742a31b041a62541a30b041e6f7ef068fc1b7306bdc1e3107b941ba3862a31b04a00ba86004006fc85901ff3062d018b2078b959c1b70071f1fb0016a07ab45b01bf11701630ae0054303041b5cb01eea07dddf89fa01eb66240ae5e9d084241564079a4746306b8d7e01ff0062bc1d21fedba3905c868c2c106aa61ae9ca81 0x176b078846c85d32b0401f6070ec1d46ec196d534cac1074880078ac1e2706395d8c6e4ebc26148601079f321768ec185cb32a05ae818740078c79c7b87c07a81f3900fedb30428c2bbfb6e8a4132d064bc19b96ae078a538c1e2106bf4907ccca0aedb8fa3b065f6cca810ad97db85a04cbc1e7e064d83fc4cc183600dc851040071a86f078c7a41c2e0e81eb06ed8196207d9002dd5001201f3100b542304c9428ba12c3b0075e8192e3260a2919d9a9c1e22078b81dfe077e952e0ca81062dc03e94d41062b9ea01930060c030a41af5e432506bd0e841f2a0d85318042944b01e7701cc86a0df81e6c37fdc85309041d396ab001c621bb0bf77e1e3201d760609025b70c01b31e03a9075cc192707cd41f3b1a467d076c41a81aff3ef72f37b006e46c86fc2f5df078463a8075c81926075d0182207ce8266e072f81a64072d18f41a5cb801b11ae070fc6e86e06f94801eb90bc77b1e014e9c1d71075cc182100cb755044881f38060d81dbe0c3ec2060a02881e7a66606b919c83f01fa907666706ba01d7e07c1a2006d86f01c39070d4192707fe5dfddc41fae0770af702ac18ad0ad006b86d46d06ec6b46e4192207cc0bc1467230694187e66c7283d8e41fa9063a81ff6001ef7070ec6b46d06dc2e1ddc18335fe06fbdf96ba42a04906eb01cf6072801d6c067a0ee82bc1f2c)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x48a8c84006123923f061c9ff01ebc07ea14edbfc1f99079c19e018a615a9c306ee01fb65701cd241a6e934cac106c07ae4bfc8a007c8dc8d88f41fa65396fd065801c681c1ef2061e81a46069bb23b6d6812262fd2fc53b06eec1fb3001c6c068a94c01fa0008a9c23423307a07e8dbe8e079e41f390a2e81e750756418a57f7341eb707a8428bc3f52d9cc18a11b606ecc1fb1094bda881f7f068a406c8c88e46fc1fa25356f91c3065ca5d32b05e9d4dc888be40228079881e60ca5ed3b07b2ff4ec10feca88040548b48cd5915f5bcce8e932cca815321715310608f6d4842412f21b31fb008a48c08a81e61078f46dbb6becec1061d9e9818f4007f9022c22722822e06e6ee1300799c02dd4dc1079b01f2c57707dd01e7407dd8036e8c4100dca33059ac3b721a01c87da3b04037214c1c85db3b041864748532a0401d0848107da81a6487da32a0729768ec107ad8186a16b63c062901e300041fc6e207dac1a3b078ec1e39065b418eb7e50030a2bc00828bf007c87e428bc067c81926074c00781f7906fac19770718c3f488163c1f67079942004075d0233c078d018ee76c1e23b807a98c6e6007e41c610e10fb54ba52a041dae18fc01ea416c6e86e406711db81e24245001c7b1f7070fc2fc1eb74d43384f6521ba0b04ce41b2807cf866a406fb0407a885a9b99b881972ebf4ec1 0x1cbeda5a041822060805a018b007cd150a8c2c146b06095d2d4868112c07eda1ad4868106a941feb06fcc007527326d2418b60a1bc8ec1eee0b3733064c81ea4078a190cb07bc018a66bb46c75606da9691a801fea071e01bec009c81d09849b02c81fbb7322018b5064f41ea906aac286e23a07bb4032d4d412428a811cc802a108c1081eed0628d1a53680073c08fc1c49889a42bc1fb872f1418b2064e81ea606aa018ea07ad828a642a071b818a4009854405cbe12e8ca8166b071b818a646a101a7c461141c6a07881d2e94a81461001b41cec23b26b2650c2adcadf07aa81f6a0a3ac1ea607ac81fb4072c159c2981a818b613007ca0846866909742180419ad07a8c1a79069ed0f818a768cac196f0eb0a39c8d01ee51341ff068fc182743f077f4006b2380a972907ac21294ca8106a9dca40210850107eb028b700874130401d08401008d01989888d48f88f49902901fad724601ea307d8c28e4079fc1fc18c18af067060857166079f41ee15605ae07eacb19b5ed6a40c1e75159f59981c67062ace061fc1c0d1f907afc8b8c94c9158c1b3907eed9c41be3a74b32b04006426023c26223b656b01fa97220a2fc7a199018a9079bc19275372becec10b907ba9ca8006223123a2392605e97fd07af41fa953c5aa07e9dc801e716796620629ca1bc06c241bb91f507edc1ebb53f) (cond (Nat.blt j 31) 0x124fe81ffb06becc06bd41f7307dc46060fc4b81931074bc5c4680207bb46981aef07ffc00b52a84ca9512b50a6981bba07ed0293507bc07205061806c81b6c0a6901ffa2c1f7007dc8183e064c01d2e17017fb7d832a048247cedf68ca81066a01ee6060cbb63e8ec100a84aa8f2a40b11429a0187c029a20c407fd81af0634064a81d20060b8707db81b68073f01cfa066901ee8086805fc1f2007fe86a1a07d981eba4331ab00aa42c0ac0a80e2aa2a30a5fc29a175b531a0401d4840107fcc1aed6310649c19a107b945e41ced066b40194848196b532a047ac1cfb060a61ed4ca8107da01d28068e868c18f6064981eb442d1a417707d801efa1780030a29800c1ffe0052a2063ac0149e819f800427b067ec00c9d4ae00081fe16a0002949f49d89f038c1fec76307ba9b6418e6065b8032d4cc107ae41ab106aec18ed063f403214dc140f071f818fa073c11c8907bc0807aab2d7f4ec1ec8fd3b041f340f694842413fe07f8d0805e0ffdfe41f2743976b071f4007f2774c18e0065a02f5cf4407a9803f68d4107a9c03b68d4128287b0f376a07c90027407c26d26a082e81fe3488071dc18f346b73a4018bd065941eb1068ac3060945b41a7b06ccc1e2d46f001ec9b09a49e49cc2e41fe2447071d818f246a7393c18bc065901eb006ac818f40a1d49847ac1da6068aa9534cac1 (cond (Nat.blt j 32) 0x5698016206080033d00edca604033a2ae00cd003fae50100cad5b8033200dca7304007fa003ae5c41002b003f6d541002a803b6d54100ca8ac800a700dba510400a752700bf002a1d0410029802615181001daa52600c843f800a500ba5360400a36a800288ca802f200a84370402f000a84330400a0f003d50d4100283a00d54350400a0e1ea000a0ddcf800a0d802150cc1001d78639003dc0258c901001c0db800a0c801d88441003cd8ec02e03b800292400a750304006517000b98afcf0659c193707c8c287b072f41cab079b428be0658429e106bf41c3d070ec1feb0a0cc307cec6fc4062fc18bb96b742a048a802bd2ea072a4193f1e31b9074a418e50131819e20749018e407cb8307ac0577307df8282e1b6069dbf548424100b84ae8194ae0192e065819a81b2673c0a0b0aa1dc7b2bf56c107a8402be3c1a01d3407ab0576f0a0a800622b72bd3819c9a4507de7721d0e41c87d53b041f27737665064ec1d3107aa61f294a8176b0a09802b12ba06ca52806dc1d29da4f53b04192607c80cf1cd002ad6cac58201ee377800b854104507aa01d3a0085427055925ae14a8172f0a1a87e81d32060f02060d06a81d2407ca86c804d72ba58407afc02e150c106ac0186c074c85d068c021509410a0841a3b068f46a46a12856b402a74d52aa2b70a6a029a606db890975318041ab9 0x1324011a0ebc01e0ecbfd5b0401bc465edbfa5b0401bc065a80432cb7ed5b040430067ac0439067f0043eedbf54b04043cedaf54b04043aed8f54b04042f97dba4a04042d97da54a04042e0699c042d069a0042c069ac042b069b0042a069b40429069d801ab069f4042006a8003ff06a8403fe06a9003fd06a940429edbf53b040427edaf53b040425ed8f53b0403fcca4d53b0403fb96c853a04017d06db0017c06db4017b43500fbe5ae94e8100fb65ae14e8100fca5b21ca8100fc0d9403ef36300fb8186d00fb65b210a8100fad2b403e396ba72a0403e196ba52a0403bf234005a01be60059cef498003bc4fe005981beb005944f401643b913b0058c1878005881be90058612d4ca81004fdd2d4ca8100ec81be800ec81c2500eb210e946c100ea999c0136072f403a8843a50b04012f832a50b04012d732a50b04012b5e2004a8ca944281004b1a9403affedba5904037d3adfedb7590403ab074e803aa2ad00ea41de8003fcea3fb6d464100e9bfb68c64100e93fb54c64100decd9403a1feda219040378dca7219040376dca42190400f237bfedb509040379feda50904037007be8037626700dd7fb54c24100db0bbc00ea372fed3209040370feda10904036efed51090400e507cfc0364dca51090403692bd00ce44d4036513e00cdcc9c03612a3005943a58ca01002f1fc40161))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x13a30e00a58c2961068bc1f41eff06dedeb7d852a04dbc00650730e11030a584293f068b41ec286f07bf4192e72dd368ec136d0018c1c4388297d0ae842f44f81aad0a28c5cc5f01a31064ac192c076a428650a7a5e0be3390028b81e407817e0c5c803694d01068a45e828e90a4f4192b63b0a79419f70f112b6690050f50f612700eda55041e04a45980369cd011af0e90f50a2f81b41dec0a5f01cbc4330a7901fc29e20a5e018f206fe818e50649c1a7200a43030429a9007947f828b21b0069142aeb0a5d81b029b01a517b66c0711029e20c1dec421750b042979064ec2e08b828bf0a2ec6e41b711340673828f5120072076ac2af7061f001751ab1aa0a0901ff80ff3fe0660a3d018ee3428be006a01de732b122068006b029340a2b81ca807b0acc829760abdc036a0c412c30a79c29bd077c41de90779428790a0f41dad873b50b041ac1ff40fb0628828f007fe80072942b2f0a5cc1e019c60c2b829b90e5063f8283b06606a122063a418bc3f9cbaed5b041a6e0eb001d828bb0a2dc28b373306daee1f54ec106d3f63280a4901cba0f70e30690768a1f6e92813315750a6d418fa0002ea18810aa064881cb70a2cc28af06d941a9b0a486e9354ec10a3a03cc1955c81d7e32e063dc29b20028e90ecb8680403b2e1010a3fc6981801fe917c076e429b10a6063f828af06d840469 0x10c3dc282ec84d53b041be50a7f41ab5006b32ebf56c1eb8fd5b0419b20a5f81ea401244b215b8946c14045056d0fc0a8a01d281f1065e029600b00773ed0a0a00354c8c10ef07c171ca4ed3b045e8038d0b656a0f91f40a8941d2507dcc1ef5072e690b546c1085c85ac4b81bb6072f8030b00742130559c025d09010a8841d2107bc41cb51604a80b20ae0ae9440f597ed53a041a428200a4a87d801481d5903cc282f0ae8c025cc90106fd8025d49010ee32f6bac8eda5a04cbc1d4296c0a5801a64066800081fb9003175002175013143b68ca010ad9428eb077b403690d41064b01aa007e16e0a0c029c2d8036951410a3e4b00f1a812517707f1428f80a3d028f01b51b31b10a10a507417f0a6e04dc18eb1e10fb077a81dfe0a6b82fc29f60b116b063bc5a47b82801c2c0a7981aa80c19390a7d0eb0ab07f42962068ba4f53b041ec1aad06dd44801caf3780030a3d828f212317507d0a3b86bc1c829b6063a46cc1fc5f44d43e429ac346981de81bf077f029f4063b459c7b01f81c2a0af1ab0f70a31b10f50a78029be06a901d0296a0a5803b60ca0119e3631320fe5b174012117307b2c6e029aa0ad181b7e00da5350403694dc113107f43f073a06b46ec29a40a7b81df80709829f0064cc39418fe0f10dba8680429bb0fa069fccfc2965b87d54b0400e3187c028ab0670c29eb) (cond (Nat.blt j 36) 0x47910b01df40aeb90d091a200d5313057ebf54c42410e21bb1b80bd0f20a5d818660630a7f84c01ca0066e01e2a001bc1c03bc30a5f50b02bb707bb45065a87d48881d6d075941d6b0a8dc192f4310a9cc2b7207edc707a8c2b6e074cc6e11e42bbd0a3fc2a2107a9c1dbf0020a5f03b88942d48841d6c0a8d8192e0adc51e07d40241b41b879c29bd0e21fc0ed1741a61791ee0aacc1db1872b51b04187b0ee0aea02a6e061890b92a02bba0a7e829fe0f2071f01dbc0659c32ea0a0182a531a045e830a88819280e00759a0a90c6810a3d42a6d07a840069a42b50b0420a98419af0758c49c3e00078817ec19270a9a81e7e001981948982a3d5a27019ad074f44c5d22322c085c47982d069028650f60fd072c45a97e438400650645a113022b6dc073f8297254e1829a097edb4a0430ec641fa91a206fcc1bed072b41cf5b42d51b045906a0006112a12d073ec7e9bd45885bc6941be1b42da1b041caa00181f255f04ac28670aeeda070bc4a02bbd0a8d46d836f46f30b0ec8fa5b045b019ba0a698ba4079d1b41c6c95e82a35074d41f25073a4029084c116f4d4128073d87f419a40e10e50bafeca519048a41e7518036949c11330a0c819b6c87d52b043e81be90a68723b2d2810185d5d048c283f0aecd2071941cf11f8065fd10e007df41e711301c29731ae066cffb2e9641 (cond (Nat.blt j 37) 0x10af2680a19c2bfd0a9842a7b4ea1028610a58c28391390fe06bac1b429ff06bc4fe4207a8c6c01ebd17e0aacc07029321f25a3b43da1b041ee5075ac2ab1002b42b02a78181e66067d06845e81c3c0a2b06b45ac3ec7c01a81b40641f732621b622c10226414283d0a0ac1db90a0e44d42a7706b9c8d829fb3b606bb47bcfd46b01ea317a0aabc0602ac2a86d44bc4cc1d7a23907fc03aff5508641072e41dff0a6ac2a75067c49dc5c54a07800588fc81c2261072e04c42a7407fb8e002a07e4513e0a7dc4175067bc6842931da53109042e14ca0106b8400a40afe028a80a1881ae012e002902a6f078f48b819eb171076cc28a71a43ae1e70101ad2230a0d05e42822076c04b01fe80a9b84ac8b48ec283006af8eb429f21e606b901e761a33ec07ac05c42aa600284f1ac2222380a0e48f02a690087433044a88a42ba10ada8607f984a48e42076b8282e06af0eac29f01e406b881e741a13ea07ab85bc2aa401b0a00a99c8a02b69728431a041e380aa8019e64ba16c168da542090550a842c1076b0e9c780007a07c197246988c802948541081e34067885a04f84e058028721af0bb4f60a5f09a001c6901deb1ab07ff43f84893e099c2e8297b002a7c0a9c81eb0078c829280020fe00407af800c1ef50020aa8803c1cc1d029a30e80f32221c29a107bc50c090aeedffc6176e90c641 0x400c2781e360030ad0a68c00c907cd800c607bc400860a6c000869000a844530294292c0e507b9928002e9d881003381f26003341eb1003610c80083d81a3d018143d02882c14746f3f69086410c283907cb41e67069bc6bf21f692c100c0f12024571bf0a3e46906ec5e89f9e986f05882d028b9069b42a3937c003401a72003201b7b0025c1b7c0030ee201ec5343b4a90207a9c1a351bb1b70a3d428e51a726c0ba0bc069ac5d82a3906cbcfdc007a10c0ec0a1f8287017626b0b906a882ec1a6a175067f42a3806cb8fd801c68402898402498402500eb7428040208d8020d0e9742804018a0e973280401029fd00323d0020acf800c7200081ac1fa5001982f4206a2760a9f06c819bb1611650a0c01b64068901e361e7079d81943f42860076e029be22a2aa0020a9b40082c280020b90a1c400620b80660aeec2a661600aa809d419e307ca81ffe1391617f23e212c13a062bc6ac293c1b9002dc1941902e018c286f0b0942a693461602660a3a41ffd1bc0739c1e270aa8e5fb552810740c19fe079c10c6942c11ac07bb42a7b0aae41b3f66a0a8943ec388ffc00707c2d01e280aad86a46885e028ae72a510a041c631f9172072009ac0369504142f1251330c5a0283107dec2b340a7fcb0fcb74d53b050b40))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v858 : CC8.value h 858 = h 3 5 10 := CC8.value_turn h 3 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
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
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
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
end Sol_0
namespace Sol_1
/-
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,false)],[(2509,false)]]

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

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x5100b97600400fb00d87620400f900d87600400f700c87600400f500b87620400f300b8760040082c400f00ed0098764040082c000ed0ea009876204006300fa85504006100ea8550407c036a154101d00da8530406c036a144101900ba8550405c02ea144101800fa755040580369d54101400ba7510404802a5d5c1003d003a1d4c1003c80361d541003c00321d541003b80321d4c1003b002e1d541003a802e1d4c1003a028402a1d5410024000e507e00a87530400e3009875104006800b96510402c0361954100900c865504020039d944100600b765104010029d94410021000b407500876540400b2008765104006900a874504006c009874604006a009874404006800987420407002e5914101a00b96430406002a5914101600a96430405002619081012009764204006200c6544040060380259510101100a87350403c02a1ccc1001d0021d4dc1001c8021d4d41001c0021d4cc100000037c100964330401002a1c94100000023c100a8723040100261c98100000007c10098724040000000f04021d898101e0087523040000005f040195090100c00743240402801d0c8810080074320040180190c901004006432204000000bf040150c80100c00875130403c028c854100d00832110402c018c84c10090043211040000007f04021d40c1004003210504000000af0400c840c1 0x10059c3f25da01005943b25da010058c3ee5da01005843ae5da01004fc32e5da01008a43f61da010089c3b61da01008943f21da010088c3b21da01008843ee1da01007fc3ae1da01007f436e1da01007ec32e1da01007e47d83e61da01007dc7d03a61da010030b30020b4007cc7c03261da01007c47b82e61da01007bc7b0261d8e01007b47a8261d8a010039c2ea50a0100798261d0a01007b031950a0100788261cca01007d43290ca01007cc2e90ca01007c43250ca01007bc2e50ca01007b42610ca01007ac31d0ca01007a42dd0ca010079c25d0ca010079421d0ca010078c3190ca01007842d90ca01006fc6c81950ca01006ac6a0261d860100698261d060100690261cc60100688261c8601002d0261886010069819508601005fc5f0261d8201002b826188201006b41d0c8201006ac190c8201002a026184201001b803b72d41001b003b72c41001a80372e9c1001a00372e94101400dca9404006700dba9204006500dba9004006300cba9204006100cba90040280372614100800dc98304048036a614101000ca98504000000ff0403725dc1004c003ea1d41004b803aa1d41004b0036a1d41004a8036a1cc1004a002ea1d41004ac49802a61c81002076004a048c02a61c010000003bc100dcb63040000006f0402ea588101400b98600404802a6180101300c9760040) (cond (Nat.blt j 3) 0x100eafa94c864100ea7694c864100e9ee94c864100e94ae6a14c8641008e372e94241005ac8937261424100adbb69d424100ad36e9d4241007fb725d424100dd3b61d424100dc84ff721d424100dc36e1d424100db8c9fea1d424100db0c97aa1d424100da8c8f6a1d424100da0c86ea1d42410088372e8c24100bf7ea1cc24100bef6a1cc241007eb72d4c241004af7214c241009d7ea14c241009cfaa14c241009c76a14c241009beea14c24100cd0bb6a1d4c24100baea1d0c24100597f950c2410058ff550c24100587b550c241004ff6d50c241004f76950c241004ec8fea150c24100af76a1c8241008efea144241008e7aa144241008df6a144241008d6ea14424100be8acea1d44241008c6a150424100abea1cc4241008b6a14c42410049f550c4241003969d88424100bcff8c8424100bc7f4c8424100bbfb4c8424100bb7ecc8424100bafacc8424100ba76cc8424100b9fe8c8424100b97a8c8424100b8f68c8424100b86e8c8424100afea4c8424100af6a0c8424100aef5cc8424100ae69cc8424100adc295d8c8424100ad7d4c8424100acf94c8424100ac754c8424100abed4c8424100ab694c842410058c3faea601005843f6ea601004fc3b6ea601004f43f2ea601004ec3b2ea601004e436ea5a01004dc32ea5a01005b43fa5da01005ac3f65da01005a43b65da01 (cond (Nat.blt j 4) 0x100ba7b6d50e4100b9cdb372d50e4100b97fa950e4100b8ff6950e4100b87b6950e4100aff72950e4100af76e950e4100aef6e550e4100ae7b6150e4100adc9bf72150e4100ad76e150e4100accedfea150e4100ac4ed7aa150e4100abcecf6a150e4100ab4ec6ea150e4100aad1d90bea1d50e4100cbb72e94a4100984beb72614a41011c08f7721d4a41011bb6e1d4a41011b10976a1d4a4100ff8bcb72590a4100ff36e590a4100feb6a590a4100cd76a190a4100bf372e9464100beb72e14641008b4b9b7261464100b93725d4641010ebb61d4641010e0897721d4641010db6e1d4641010d0fb7ea1d4641010c8fafaa1d4641010c0fa76a1d4641010b8f9eea1d464100b9b72e8c64100f8fea1cc64100f876a1cc64100efeea1cc64100cf7ea14c64100cefaa14c64100ce76a14c64100cdeea14c64100ff0ed6a1d4c6410079f7210c64100ec6a1d0c641008aff950c641008a7f550c6410089fb550c641008976950c6410088cc9ea150c641006ec9d37260864100fa8e8ea1d4864100e86a1d08641009f2a550864100bf6a150864100f9ffb4c864100f97b6cc864100f8ffa8c864100f87b68c864100eff6e8c864100ef7ea0c864100eecdbea1cc864100ee6a18c864100edff94c864100ed7f54c864100ecfb54c864100ec7ed4c864100ebf6d4c864100eb7e94c8641 0x1013ee1468c2c1017815e61d6842c1013de14e842c101784c86142c100ebd885d42c1016f4c85d42c10058485d5028100ea589d4c28100fa585d0c28100e9589cc4281016ccc85442c100df7fb2e624101193b72e964100ddbfb66164100dd7fb26164100dcd0b3b726164100dcfb6e6164100dc50eb72e61641012ebfb69d641012e3fb29d641012dbf6e9d641012d3b6e9d641012c90c372e9d64100ff3b725d641010b372e5d6410109f72a5d641015bbfb61d641015b3b6e1d641015a909372e1d641015a1487f6a1d641015993ffb6a1d641015913f772a1d641015893efeea1d641015813e7aea1d641014f93df6ea1d641014f13d72ea1d641011d7fb699641011ccfcb72e9964100c9cfc372e6124100fbb72e5d2410139bb6e5924101390fab72e5924100fa3b72e8e4100f9b72e94e4100f9372e14e4100bdcec372614e4100f8372dd4e4101183b69d4e4100eab725d4e4101483b61d4e41013f8baf721d4e41013f3ae1d4e41013eb6e1d4e41013e12c7ea1d4e41013d92bfaa1d4e41013d12b76a1d4e41013c92aeea1d4e4100eab72e90e4100ea372e10e4100aecdd372610e4100dcb725d0e4100ad7721d0e41011ffea1d0e41011f7aa1d0e41011ef6a1d0e41011e6ea1d0e41011c8d9b72590e41011c36e590e4100eaf6e190e4100ea76a190e4100baffb550e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1013ae9db4cac1015f32768ca8101b955eb2750ca8101b8ee750ca8101a9ea1eccac101385dae8ca81012ee62d4ca8101a861d29cac1019ea59294ac101b919f61d68cac1019ee1d28cac1019d25928cac1016be1928cac1017d61528cac1015ba62950a81019c61e950a81012adda950a81015a26294ca81019ae1e94ca8101295da94ca8101a8599e1e90ca81019fe5a90ca81019f61a90ca81019ed1f5da90ca81019918e99261ca81018e192614a81018d9925d4a81018d19260ca81018c9925cca81019bd5b59210ca81015b991d4ca81019ad5b191d0ca81013fb257686c1019d21d7686c1018aea1f546c1019c21d6e86c1019cd4cae86c101896a1ed46c1019bdccad46c1018861ce946c1013f65ca946c1017f61ca946c1010ddd8a946c1019960ca946c10198dcca946c1018f17d61d68c6c1017ce1d28c6c1015c61528c6c1017be1ca8c6c1010a5d8a8c6c1015ae14a8c6c10119dda908681017b10a61c681018c4ca614681018bcca5d4681013e590a146c1018ad8ca146c1013d590a0c6c1013d9909d46c101894fcd8c9d46c1006a4fcd89d5068100fc589d4c68100fbd89d0c681013b191d48681017da1d6e82c1017e4c86e82c1016ae1ce942c1014a614a942c10169e1c6942c1017c4c86942c1017a968e1d68c2c1014861528c2c1015fe1ce8c2c1013f614a8c2c1 (cond (Nat.blt j 7) 0x72761528100ed71b5d528100ecedb5d5281017d6632e928101ee25b2e928101eda5b2dd28101ed25b29d28101bbe1b29d28101ec25b21d281017a6632d528101eb25b29528101eaa5b21528100dfdea25b1d528101eaea1ed52c101e925aea128101e8a5ae9d28101af61ae9d28101dfa5ae1d281016e662e9528101dea5ae9528101ad61ae9528101dda5ae1528100daddd25add5281017cf553f8ec101dd6a1fd4ec1017bf553b4ec1017b7153b4ec101bbea17a8ec1017a7553a8ec101daea1f94ec1018e325f6cec1015ef21f6cec101d96a1f6cec1019932e368ec1018c325f68ec1015cf21f68ec101cf6a1f68ec101e8a1d768ec1016d6d5368ec1018e32eb54ec1018db2e354ec1015a588b26354ec1015a6e6354ec10158f21f54ec101cb6a1f54ec1018b32db54ec1017e325354ec1014ef21354ec1017d3276dce81017cb27694e81015f553694e8101bfea1ee8ec101d921d6e8ec101bda592e8ec1018c6192e8ec1015ce152e8ec101bd6a1ed4ec1014ae62e94e8101ce1bc61d6a0ec1017b65d294ec101bb61d294ec101b9a59294ec10188619294ec10158d79255294ec10158599615294ec101ba1af99261ce8101b994f55261ce8101ae992614e8101ae1925d4e8101aeea1f8cac1013bd6a326354ac1013af21f4cac101ad6a1f4cac10168b25b4cac1013b6ddb4cac1 0x418efa87fd5b040061c369fed6c101bee63fb568101be663fb168101bde63f2d681001865a8fda5a0406f9c98ed5b0400619329fb56c1001862ba7ed5b0400649321fb56c1001922b87ed5b0400648018b9a87ed5b0400629725bb56c1001868a86ed5b040060db69fad6c10018f8d87ea5b0400618b61ba96c101afe63b2d68101af663b2968100187796eca5a0406bd776c98db5b040774c97db5b040063a9adf21f6d6c10018e806286a1f6d6c100186d76ec96db5b04077ecb8da5b0406b176ac98da5b04077acb7da5b040766c97da5b040062f1aa721f696c10018bab87da5b040060fdd8325b696c100183db96da5b0407f0ba7d85b04073ac97d85b040060de5b6e1681019f6632e968100183396cba5a040062a81863a87b75b040730dc9e54b040060fea1f952c100183896ec74a04067172ac98db4b040728c97db4b040060c9c9b25b6d2c101c9325f692c1001833a87da4b040060b1c8325b692c100182ab96da4b040060a1bf325b612c101cb32e7552c1018fdbe3263552c101bdb25f552c1018e721f552c1001823a87d54b040722cb6d54b0407fa6eec96d54b0407f8b96d54b040733a86d54b0407f496db84a0406e6c9da84a0406e4c9db74a04072b86db74a0406f2cbda74a0406bec9da74a0406bcc9d874a0406bac9db54a0406b8c9da54a0407e296da54a0406b4)) (cond (Nat.blt j 9) 0x109854280403fb69015d10a01283803b54d41679098532804eb1bb98990a8600b6424042d9086010b62108050854c2c1006e6db2a1281ed5420907b5508641098420805ca84d32b05cc80060bc2d4192900d54350403614cc11b12f3060ac00a85e83f8524063c93a1ea803ee59014a50fb632804bc932a4060fbb54c8241671cafed5a06db294e810018e20fecb98052edfdc02190dc10a04fc0fecb68042a4036a1dc10feca88041a403f2a1010fca868043f2a120177c7a65a6532a86d53b076a10c6414b447606431080425d0c60109753180425d4ca01522ed5310905cddeec2fc2ec19084201da74219043fb21a011e200187bedfba9a040061e41864dceba9a0407a9ec9fd8b0407a6ed9fa8b0407a5ec9fa8b0407a3c9fed8a0407a3b9fec8a04077fc9feb8a04077dc9fdb8a040777e9fcb8a040779c9fea8a040779b9fea8a040771e9fda8a040775b9fca8a040773db9ed8b040771cb9ed8b04076d0609b727aa2c101db76e7aa2c101daf2e7aa2c101d9f27b6e28101d9727b6a28101d96e7b2a28101d8727aea28101d84182acb9da8b0400608b2a76a2c101cedfd3276ea28100192bdbe876a0407f0c9da86a0400649c1820cbd876a04006495fb32761da8101cc7263f96c100187cda7fe5b040729e98fd5b040061e3a9ff56c1001876ca7fd5b040061d2e9ff56c1001936 (cond (Nat.blt j 10) 0x57e87b0053f077107dc0062e02ad21ee08af97e01bc30761f60018b70aa6b14579c2f43858ecba44dd7ec55af53d4a7cbfedaa0418e00cba86804aa86d32b0428ded82fc0062cc19a10a66ad3578c2e42f403550cc12284418e66361e86f00fedb88041a11eda320904ee001d4c801061dc30087531056815c018600018ad12d5f10a06eb2bf47d062dce86a542a07b694c24156b07a00cba84042d4183c7ac069b87d32b0418b10018a80fedb98043fb6de017dfc803f2e5010fcb928043f2e560141ff4dfd7a56cc8ac7e46e49fd89c1d803690dc13819ab13c16056c76267c2b46e05bc0a80ac472062b0466e76a1a815e186a532a04a99580046f4f527d53300ba9600442a453e74a531a065a94ca813b6062804062916985011ac53dc96b542a04183e09621080568ddec85d0c2813680628000a20628dde69534cac100e0fcb96804a81f80026151810619402a10d412003b69541cb7ed5b072ebb56c1183f2dda012745e03624b6950864107877b76f36dcbaed3b04025aa43fb6a201456a802a14c4126f5290018684b40e40ba064c1ba98913b84d03fb6a60115a6cafc784cb4182f060dc1a20061ed1eea5354ec1327510a041c01827733429851a0405b51d4ec96a128ed5bdd8bc306e217530a05d90186a332014e50427531a04788182400720928071a4f44aa0ba5b05364e4 0x1281f018ec00590318842012b1b610a811b61394ec10780003694cc1062982ac32ea12013ed0639432e10a0106bac19667ae6e8b87d53b0418f95650ed13ceda51090610a946c1006b83d1db018dcf90d828018f6136e94c6415eddba530904187e0a3438062f97f83b44dc182e0eb0a4064d0006a85da4029d4c410ab47c0760cb642805acedb6a12814ac303e026108601427310a0439c4c0067b0649419e207f0750fedb680418a60620f77e46fe76206d0cb962804026188817c036951c15419ef2818b30785e306c5e1069f569c28801d4c88100da84404036a18810639a1294ca81066c43fb5da0110021d0c413b35fb062fc3afb5d0824101cdd0cc19214310a24eb1460e31232070018f817863c6f27b80eb6762001d5080106c42b429062ec18c18ffdb87439041856d81fd3a01d0c420157b0982108042f83fadb6a0a8182a531a040063c4391cbd78d18da9cc8c035509410bf0fb7f2ed521090419c01d48401063d80663063b438003694dc172a2fe282e94ca014c2898ac185bee5ee952810ba5428042dc2e35538cac12cfc8d08187a5ba43a0f37ea0a7060063c00272ff6a2815b2da5fe3b050ddf8c3c00063918e82ddc88bf0035d5001b97da5b047d0025d51010975428043a418720ae5b6cbfed8a0425d08201cbfea8a056a5bac0361d0813e60120cba54804186c)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x112a51563817312916006bc05a42b0cd8c6363380ae06706688b191b019ae07006790900a864504193197ba53a0612e94e810e35950ac065c43bc3a0182573f757845a46e01f81881ba18a946c10601b20742386800678d1063d58e42a03ec494f418cc5b84904ec1aeb6311640a73330a9062065f4610196fda5ed3b04480708193c0ec0e524398067b16a1b4168062ac19b1121001a3406d852d1191ee003694d410019be28b62e16913f063c18d03fc288cb0032e598113c0649c3fc2882a081c67e30ba0bb7b50fbeda5319043812b034ee4f6db97539040065981e81899b858c6b458418a0066ab61f8cac10028c3fb61a010fda868041962135067b019b600fedc4043fb72a0162413f135063f818e662a0f50fedc68043d43ac1e01a13b97d53b042e94c2010ba5318042b887ae43a06cc419ac065d98071b6da94a05fbdca56ac4cc6881a250a946c12d70cb942804917bb94d53b04883f94c4241629431a05a001935064e52fc1a51ed87319057097310805ea418ad0053101047e85e5fb6da74a05d0a946c1017c4bd42d82dc00689c1a71064b81a4193c12176e1354ec13bd55eddbcf2ebf96c100a750304029d44c15320cb632806db6a0e814f00983208052bdbb64d53b06db61d2816a10e946c1166831a50b058a60c6810cb621806db54ca81fe5320904356f0648f61f94ec1 (cond (Nat.blt j 13) 0x10feda58043f4021d0d414b772764183516306ac44903694a4182f060b6e5f68ec156c0f62293e206589322701dcc19bd13d067d52d418b77f113e097541804015084417ff0608c01d908410097422044f03c4294010c80013bcb6d854a06db695281ed852190550a8c6c1207f40214c94100a53230652e14e81fea3209041ff5d3a8ec10b3b6d742a0407bdd75ea3b049fea3109040068881b81bd9c86b468c196c064d19e058c5904e839d331ca85e8398dc0dcae5f552c1b87d54b0419039819e0065e92804fc4a81884f8195aa3b61d0e417f70ff4f112a097421804025d0901425310a046bfb68c42410972108055d15e18a5d0681b6d872a042900064a59b419f70630646671a21381782419250fedb580468c91751297306e836012a066d94c82e8ab8a909e32ffb56811ff2468419375214b397cba4a065f2d5281ba4ed3b076d508641062ec7900066e01922666067c1c759805ec4c45c403fb6d01063f4197b1c5f03fb69e0116d1701216ae06c064a04886a42c9cf0a989f07e032e9da010cba74804192e4aa1e01bf063d018b64f01bdba5ed3b065f2e9681001a6d06bc419a3063ed8fc19e955663917412a16a5c4ac4842b98dc5842b4cdcce4d0af1c1a0c0e7151b4329fbc19e50819630a0060b5d9c28419795e516d1bc0a20a3001a6d069b02b419e85818fa63e120 0x402ff12e0fc9628043f2d8a012f7edb62090479c1aa2001a41aab22a067cd000b9753041ba3edb975904036e590100db966041ab12277ad47314036d95417a44662ec5d4901a6458906ec9bc8595230bb81b6406df4d23b4cfa0fa94068f819e6843a50b044b079caa45cc493b6e10e4113601efc1baf00db64507b6d08641341ba7068ad1a401d508816e634fc8e00b84230419ad2356b9edba50905189d0a942c101ee1a00edb6504b8c1b3906dc803b595c1069e87e4025d508117f0641a00cb9548041a3606422d06da418603e4db6ea5b0569c2e56135068edb6439076db952c1069bff9508641db6fe5b0419a16ad143f6e5a0143643eedba51907b6e94e410eb4ee067e807ab067c4d00edb6304ad81b2c06d9403ad95c100feb5504197800edba705adc5c41a29069ac7a819b300db98505ba8a809ebb6e5ce416af1bc062bdfa5c95cdc19e1329750a0425d4420123609753080459c32e4ca010fc0bb2b7b9da73a056e0077f069844985e419731a30ae0ad0af6b76b11ec1e21a2066ac180a33f16833b24e16a066ec5ac80cf060ad5cc48540e9ea5421904bf00166101ba16f3060f71b61d2810c64218055bd5cd4b48060d4022d4ec06efc1bbd0e022fb6da53a04196701de19172334066d0ca8196c6b0068e829829daa87945ec5905f06ec19a4161162067e8ce0480032e5901)) (cond (Nat.blt j 15) 0x49b7b550424107943f06ad40060e01ae20ba06bf09ec1a6422307406c989f001d50901071f88cc1aa9070d5206a9c1f01c7151606084fbcfac1a3b5ca94be419a7062fc1835060c4182936132f32306fb82b151677fd06dd47993443fb65a01d97ea5b041a3500fdb9404c06314187e06456c1ea343d36e3a8ec14f5c6d542a0469419f026597b832a04700182e33a066801c7c1c4fdba30905f97ba32a04984401aeda6ed97ba42a04365c860101817d66e4000609ccccfac7e43fcbc6db85a05580c35566a585ed9b0e001ab10609c35d50a011f10a806ba89a41a3206206bd09a9fc0ef81a2a2e83ba2747f806ef41b641b500ed755041ba9068cdffcbf44d402950cc106088cbbb6e90e4100a5435041dcf90bb819c325d0a013bf070ed200db9600471f00f60cba42804f9403f6e101536edba30907f6e8c641258f8a16f660c6d852a040070d090c96218065ae90a8196d852a065b550a814b8062ba5ae8ca8106494183f421a30b058e01948420100187a66a66e630974ba3b04183b001c81ab4233067f192cc06eb4e7823a83a4438067d01cded8af08f9fa80069e41c41ab3232067ed82cc06efc1abd2336ff1727ca06eb0e7b106c80d64bec1b7106ea9a7b900a8541051f904722f86ec063530208f16ba5a950a815ab0e3069fc20cfec9a81937061c45fc0064c8186c1ff6681fe (cond (Nat.blt j 16) 0x1001ab6064e0192813616e141ae60c9ad4e89dc2a88c85d1b98233a171064906c57f11880068a45c4357700193a06ad0187213f43a53c608c09d42a04e87851806f8588197e33b064885bc1a28170629731a055d4000db873061ee95281874ba3b04dac4e82a0006ba818a206cb04913781934064c81b662e506ab801d50c4106406cf41b2506c8c1b2726b4502620a0061ac4904e29508424143843443206fbbb6e8c64106a8cadc1abb37736b36106bec02e1d1411ae3fcc6d854a041aab107c1be5bde10ee86c1fd853190492ec200c6d872a061ee8ca81064c3613a8ec1d85ea3b047a8b9e10ae86c1532a10b07b6e84241003d01b362b5069f8e064901af497b854a041af5070dc03b6e9417a0dbaed5b043902d838cba07ad1d51dc0261090106ba81a7200a8433042b46e09cccbc1adba488c5082f8843d17d365036ebf96c1cb8fe5b04cc81aa6774009f1086942c10c9721805c006e461ba17e1bb0018650e706ca4aa01a710aa23006acc2841c2b06cccaa5dd4e0780c89cacc9fdcdcfb45d418274e936f0ba0ac0b95a709b8418e91b046b06b840061902a41ab25a662206bd988036950a01070a41af726217000fda55044089d419aa0a246806af801f81b41fac6da82a040060fc1aa706ba401d90c410a306ab01c24072940150c5c10c6c31b54ca812cbc018e02ec00010840c1 0x419a5066bf1b5d0a811b2001c2107428894b17716a7f30a60b10669c1bb933806c84ea083600753108041b620ba7428046dc02a5d1c1106a650a8c6c12b20097426043c12a0bc0d9498c6e41e1cc001710a006ecccc81afb0711b70ff1f30ef4a7005c01bb233106be84a81fc7d514a24a607033f0feed85319043b41c5901ef8f901c3a061f819bc06ce8cf4cdc19600030801c7e9ef0f881c38061a819ba76433b064f8006cb05ac4f81e82943e803b6614100edb85047ccea42c81b2100db860041aea0e7578062c05f52911f81a03f57e17f258ae86c137806e8c1cc1c8006cb85984e418c1d42801ba8327141972065885c06a1b17507080fd81ae80fb00fc964049c8186f1fc1ad0fc642804abc5d1bf94b83f250a01642f579c6a019a9064ec7a0dd11e40071b85884d402a14dc107007b06e8cc881aeb06cb4900a53130402a0c4c11746f7742a31b04c9dcb95b01ce2060b8990182ac6da74a058a614681629751a04e1d09d442810bc76c0018b706c944e41a01cc1b7b2fa06b8d92840f314c886f91ac3c6da54a044ec4e50d00062d4325d5201975ba3b041b395ff5e7623065cc49819a9068d4325cca016ae1d09d4c281236769973ba1b07f6e84241001afc00542130419390cbe01cb10608418235bf6a11325390c64208048d05cc40019251b24635fd33e06cc4197b130429))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x101aa84067f8b81cd80073b81be71bf07084e81b13c217b4dd0b942f19fc1d2706ee48ed8241bab3a806faca0ee061b41c3516e0053103041ab87b02d92e94e8106f84c347831b6e12810a5a84310907b61c8641068e818622b3075a8606dd09dc9b4ad0bf41f89b91ba52e94e810f2270001ce745400a7533042d19dc1ba33a006f8c01d08441073f81bb01b60e5061901c2c060c8186c16506fe0ddc5ec6a09e09e49cdd91085d42c17a722a5bb0758c36d90a017fe2ba369262cbafd5b049d09c6da94a071b6a12810752642ab27a2653a91192e9ce8194ba73a04ef49983a00eda73190769f94ec12af262001baf07e459d592ea0e8127b7362adfd53109049cd88c9d000a5119a01cf006e881b741a8060904dc1803fb6120123100db84205f2225ae178263002886942d02fc4d05e04748bcf941b3d781b27072bd6d418ed1a61ba4bbdb7ea5b042914f98d02818e0ed41b7006f81d0ae86c10ae0af016186885d42f01d019ac066c81be436306cb0506988197a0628018763753f8070f01b2e2732302af231b5d4a810a70a31a41be066b4a08688b816bc1f0bb0794cd81b3b1e61e82ed1bf73f001f42e86801be236106ca88d7ea54a046d01fc6ec4b4ba8048019084c1075ac1e9022b1c19f1067ac6d01ae947b47926e070e41b2900c632404031909012a8c6d853a045f763fa9681 (cond (Nat.blt j 19) 0x11e01f60be00fdba704dbcfacab8da1cd81c3406ca889cab00070ad4d488c1875071bcf94196b062c54a41963063bc1da74e52c6064acc941c3700db54004de4ff4ca8d8c036d0dc10699ccac1a3577b32da84b32b050cd2a01b261f363662e00fdb55047c00070986077b87f81c603bf06ea002150cc106fdddd40210c501141d6407589680021d04c152d5214bd3f6635007421004193a06980eb01c2a5fc33973c4a21ed004cc1a290c1bf30098544055f12e8fbc0491fc18ab42f0fedc780418f8073a81c603b8130141a68081be23bf067b09ecf954a00062a41b63073a45074e419295f71c1bf13292b1f6952812b697acec10018fa351e818a642a2a006d804b01ce6ba54219041c3b3b3061fc18f3071d81b696b306fd41842eaea108641ba8431906a12d4ec13a63e63fc3e5181bba6ae5f006fb9fa2d5084241542b31b055c8af7facc424106db4af50af613acec100ecae9d08241feb5319042ad384006fb84805d41c721e6070a0e9c1b700f5061d038c18858da981d2e06ec81be03c9889857d0dec7070886274060d90f01c65066a3a9d086410c1bbb349e50a5d46813a9061901ab80b13a8010e54bd5e56846cbaa1086414762b9325001be9170071b5d287841c233a206dac8f0206f941bfd682f9a841d2906eec4f83c0186f0c9ecfbd11e40aa2aa065ec9e8ae81bb13a5 0x40067201ab372d078811c81ba511a852d4bb48fc1ba91d39d206eac1c630620659cd841bf70a487ba53a0612e8ca8122206194023c064141ab072a077f51bc1ba6113905ac1c607c1c2c008743004187706dec1ae306ad4029d0d414b00fe2e8001ae56f1061d41c2901b238062a818a856a53e07290b98fe818e6101bb04e0081aa806a89be81ac1c3c0a80034bf06e9c8dc18a90728cfe418e50629cb941923076ec19b9077b54f5f68193f3393b17b10709d1a88edbbc29f6d7ecec15c1b62008d418a707284fdc18e306294b8c1921076e5d60193d3373c27af3612390a5008d0e308993d81a7a6ae081df57a86fe7e8076c00073ddb233071d4fd01ca3071ec18e3593d41a796b900ca84604329086012c91f64360679dffcf5bf2b52f50628c1c7d3f3062fc18a12bf06aa41e23064e4ccc021909c106ee918c8d0186c06dd818380a007082129cca81dbae53b0428f6db94ec117e86ba32a043c0394029d09c12b5721a50b04be45888b56c1ba81c2a001ced229071acfa875b72ad53b061ec1c753eb065c418792b706a841dfb310b9106eccd9e1ae94e812a36363670691e3070a01de9070b0385ba10ecac88ac186406db81bf82f7014e489c1879071ccfa4196f061dcad418f3076acf28192f329071a4fa01bb1069dce94aa47e9e850a14c281068f98d18d83ee95201364438229)) (cond (Nat.blt j 21) 0x5a0af0aa066bcea4a9c6d89e819350c4fc1c353314e7070fc3b0ec8036e1881070a046b6067b96f12ddbe1cd81abe2287b67bc292e4900a946d01dfd06e0634743d21fc081abf06ee5cec6b869c0071901db00ac0a7066b0e98a901b41891cd72771b33910e984ba52a0418ff84ba72a040372e041072d5ec5ee419468c88f6ebb4ec1721a30b054868c2c106ea01cae09752180426148601772d85e32b041c2b06e8403f2e101dbafe3b072ebf8ec14be2ef06fe80541fd2a81d084201078ddfc319368ec1065a41aad2787a7001da0274063f01c28070b9d4918cf1a3181df407c072a01cb643506ff81bb038d2b715eb1e985d9a989dfb614c2410659c9c10e88b41ca32642fb00fdb87041b78d87fe3b040074d01d7c64e43f0799c1b7000a8535041bab63900a8533041c51cc9b81aa606e89ae003a94d41d86ea3b05d2e0ca810749f1b6dd2813770e72a70b75318040070071f09a01caa42906fc85d87d9e801aa2001c6f267063bc1c21405436edb8539041b81c7a072a109c1bf0078845901c660074212051d85cfb6150a4177c5a6069f05f1ab86c80071acc06b066065acd941e33263072950901bed06addcc42614c2010788c1c664704752fd06eb81ba806eb01baa1bf43d293a85c47076f9a901b7e4b82f012b33b103eb6e394ec13301af2647210087427041c607f05e6178 (cond (Nat.blt j 22) 0x1572069b99f81a32542d31b056f52fc0070e9da81cac3ea06dd81ce2064b80073e4036ea1c100b5435043b2e9a011bf54c824122aecbfd5b07b3f6a2816e5101ce584cb53a040073c53919b59bc1ce3073a5dbdea43b210a01072d3b3f6e2811aa06584cf00501df2073b8714f390b588002a151410e9401c7f842a31b0419ea96b842a040411bc846d070f11e8d73806883fb54c6413214aa073841cad7a100e0edb868054ec02ea18810718919d7d0700b073c53c1fd41c21086157cd4e41c6100a7fe4690da5328041ceb070d51cd289cc7fb54c241007feda539040294c0c15e93fe5f10760edb968041c706e80668000c1d62000003f040076fcacc1cf54740748c1c3d073ec2ec1f01c5288198428037299c13600feda680549d3a419af6ef06dac19654e2060ad4e419314e42a4070cd1e01be5073847a5e8c8881bb7065dd93ff4f7001a2e07906e47f078c01aee0b82b0073c91c41c3a2b4060a81826066c819b053846f081aea06ba05f1bf05ec0075d81b42dcacc1829066c54dc1e1ffc031d90410c7421804ab41cef46e070ddef5f8defdffd0841cb9179069d48bc186f062f418a9417520a0431904201001cc1a11e41e2a0b20ad066c8eb04073d14c91b01a26066b1d8819381ac4bb060903e92f42ac1bba06ee0036d4d41d85eb3b056c13a01c2a001db3070065476 0x41aad0b0fda5309041c6e77627506852d0a8074801d764e6001d6d2e24f20609ddc41f26074fd5e01ca9a84f53b0418c1cfe0658849c19a0074d000789c1dea0b13bd00a9847041df60739818019ee3c036e8dc17a500da43504025d4c016b70ec9538041d3e2418207fe075e81d2a0c1841cf8060066d3fb6946413f03fa39bec00aa07381f983b694e016710ec9328064ca842c10648ffb684241070c818b6329510a04006ad01cba50197e0738163b806e899b99b01e2e078801ce8415441cf0062e99c08c85cc1c01d221d21b46ee001ef6062bc18a77f906e959ac0077e01d3c0a2077a0eb81cb806780197c072f892b17f6760473075c01d347f4074806073b964c19aa076c7ea108641fa7421904026108816ef0ec9428040074dcab1cec1d293ab499a5ee43b6e1201dbec93a04007a06aa8a065d01cb6301ef1062c81b7c06de150ae86c100db534059881e22077d3b6fe96c1ecbfa5b04dd81cbaecbfa7b0460749c32dd5201073808899801cf20601a4db7fa5b043b6dd2010019ff7b3ecbfa8b041cbc001bc19ad5326370699c1abf694c64143fcbeda8a053a01cff072e41ceb1fb001d2627b72a073e0de819a806288384fd41cee3f84e2fda5109040070b138c1d2c081c2447c7f2581cae0003f68d41ecbfd3b04f87cb32a041caa001952d3fb2e8e41fed3109043fb25a01))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x43f81be60fd064b98c979c18ac57b07790012106abc1b73079f450e007a85b959ed8dd8c41d3d43738b06ffc03e94cc10655e3064b168579401908481071a41ce35783372e9322fedba39041c3e0f40019f70baecbfdab07fb2e9641fecba0907fb2e8641fecba49041d3442e068d81d7e0a844b067e18a17a01e7406c815d881403e94d4106fd56e819235786bf071841b79096f01cbb5702fa2e103e95086415704e6325001dae074c0c8d39108479dda81f67077881d7c1ee43a0d6e55ad0a5cc681071dc1b6f569075d40070a81ce806781ef01d74003c41c29067e41d2d06ba43b019d389384ff87901da307d901ab1075bc25b60739c19bf7bb075cc007ab802a144c143e56673f435075dc7a400ee1c1f81a2c067a10901d2a074903b258a010ec96380520eda86807fb690e416f4075f0908183c381d68100073fc1c0199b001b3a063f81e41d340039c19ef74897ba51a050ae946814347337350cb42080419c193c429710a04197b003881ea3073e01f641d2c8fbd0906d41f355a25a742f072e01c6eedaf53b045feda509050d0197a066b81872075883b248601065cc865cc281001cf37f96a5581939002f070b75a16a407cbc183e001d33078c81e310098632041cf006a007653104f941dff06eac02a58d4100653260471422f557c06dcd5002d819f4072d15e59fb697f4ec1 0x41ded5e41e0853ba0b041d685eb019dc599cd4182d076d5cac006de01ee867e07691584b958ac2cc1a60b9da53a041cf33f70678c007c9c5981ee667c076899d81e2c2620c1c32069072981928064c19d01a22160065a85f18ac1a05ec637e96ba52a05c16218006dd05901f78070d01cb607b919d003fb6941679075fc18a52e1076bc1dad3bf60f80c62806537b18192537f17916017fb68c241067f85dc865d4281b9da52a05700654758013e062b01d2c072c01d26074881862060e81d7e96b832a07b63e8ec1139b9d832a06e5768ec1448654c281001b682b506580193cc97ea3b0418f906ffc013607bdc223206ba04c599804c20025f906580c070d80133181a21076d4712e467070d598c1cfb5f6079a01a6b639075bccd8400fed530725fb56c16ad2fb5b25aa071fc013012b660069b803f6958128007bbc4b92881c6a06f63e001de712d4fd0749c1d2333c7ed1a2060fc1d7766363dedbfa8b041d6806d06c1294390679819e0b9da32a041b832e48601001ee716e07df019370629418a9061e41bf9068bc32e5d201064c10d402c3981ea306ad59dc7093dc1873597b01f7a064b418a306fd41f35004984841c241d2b42636064c836a25eb0ff073815fc18b0077a001251200708c6635064c569803f54dc1071c97a41cbe57d062b81de60048c1bef0718d5c802e94d013eb) (cond (Nat.blt j 26) 0x10670f700b95310402e54d017a00788018b007707806d1b1002140079b01f73065d01fe607f901e340085435056f41a7f47a5250a40fda538041cb8068069006bc1971071fc80073206041cf2069b81a62073c001d480816e36bd06c073b41cb567bfed520905d0ed3e800ed95404036548c11a70cb9528041881ac1cfb001ee41a806ee01b787be078d1ad81ab806bd9085cc2c1241e252e507df51e9f8cb9aa1084241077c9af1adaa508424106cf41de11a04eb1751a257eb9da54a055fccd401a307d8429c5881af138036e94c1fedba59041afb06ecd7b41be5072a41d002a140c1181a3a069b01a6e069a8ee01e22068d0200206a95ad418b15f7001f3f17e27a076e835bd065c96ec1e6017b5f7177b9d532a052f81d0380017c076e1aa81d72075d84f418ae0606ac1790bc4bd0720bf073001f3917b00a8523058fc29484201065e4197b064e7fb548641066e81a7e5b5471076d05d6e5f54ac1001e84d41c0185ce91098ec1fe90668818f6071f0017507bd5a946739078ec1abd075a43258ca01348071801d3c074e046a217131d825aea0e81062dc1cf3076fc1d61061bd7216430a04ea8017100feda3058f81da214197b6fe8ec1068841db997db32a041f28067f81a3c077c078c1d6c0b35ef3381579c016d731064dc5fedba09041bc1841db60db85480419fb324068e41e2d (cond (Nat.blt j 27) 0x15f34321f71ea007e41f797290aa72f741dfd0787bd6770b167e0b2075ac01f807de1cb9c7327bc7e6081e64079898a43b41d81c20075899d99f401f70fa0ac07dddc9dcb5b7bb7e507ec4f064fc2b81d59d59f0007cc87d81f7672c0a09802a5cdc1077852941de97e30a25e596ba53a049a42b848c1e3e1f10e9007cd55c1ef507bb41e2f06f8c183306b841e753c600dcba1041c03d41c8bc01e700c7b420039578448001f07b4081e3c078e9ec83941bf806ec0ec01ea2001fa937c064dce819b401ee281abc079c01ffc06ef8182e06ae90990481ef007ba01b30077e8032ea181078e4572706e841b31064ddad7fb6d4e41077a01dfe7a462b66d6af1e7074f1ed19941eae3b6066925f54ca81076a7b57ecec1007a41fa30ec0690cba32804192a064c032e94e017bf5e8076ac78999403ea0d41072377007941ab30799c1ff3076cc1bb5060941ab13fd06cc4286c077a5bcc1b2d00dba630445f55e4078c018ee1f68ec1db87309046f57b419001e1077941aaf0798c1fef076bc1bb1060841aad3f90c511f00182006ca01cfc7fc060901e3e5e62be78006b95bd41cfb63706ab418f10798401be06eb81de20c03b2e5016f3073e5fe4aec1e3b001ef51bc00edb5405ba41eb106bf432a0ca0100a9837041da51c1da1075f41a7300da83507b57e8ec1072fdbb5b9c036d4cc1466 0x419e2008dc1e3b77106c066840236344a41b2407ae0976609fd01e3a77006b06680007aa41ff323521d941be707184c12806c8403b2614107ee01f2a06df01b7676821bdc1a6019ef1ec0491ad5ac81e6827907689ab5ae5ac01ef6125066f803f615417a3073dc1ded6ff53bc85ed3b06db2152816e90af0fe065ebafd3b041e7c7267b4008bc273f06ffc1c41c01cc0144859e1c00412006bec1eaf078ac1e2774193f00eba5305cf003b695c164007a888a828b307ed81faa7f87ee7600799860a0f8283c07ab019a827b6ab0a1e41af8077f19c95dc1e28139075a0a8c029d8d4107ad41db5763061e45b4036e9cc10a707ac01b14ba12e9ce810b3321395b42f0bda5d6e82c100895fa41fa515cd4473f06ee41b69065bc19656ed078841def078dda99ba01d757ed67e07b9cfbc19bd97da32a041de2edafb3b0402220830a0c1f981b6a0a22cd6a307880007cf4884207bd42831341ded7ef078dc7805e9fa4193d077fdb901bb51b173b124001e767ea07991fb81e2407f2c1dfe0c1b3c7ec00ecb84052a9cb47f01e351be1330bb7e71eb6e21af073ad08419e1234235001eb87e267f0085431041e2106d941f7d7337eb07dbc1e6962e06ed44078cc6f1f94485b803b2e5a010ecb768041b7b06384007ee01c2a077f81f7a730078d9fa1e0783f1087a01cbc076a01d57d41aa2))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x41b7007c901b01bea066d01e7c06db81f66070d01cbc07ed55007521205be81def72206e9c667f5484241078eaa1b54ac16a506ebc307bf53d29d34cac1669064d82fc28c0090062e41c61077d5b800076e01b6a07bf819ae079d81c2e3dbd41dea6fd06e881faf201b6807d80a060e81981f7206ef819c1eb2073183b2e1a010a073106edc1937068e418b7070fcba41f2d6be341df997ca54a05aa7b2bf56c10eca86804007bbc1db306d941ef9066a41e71070a4a6f007795be01b7d07acc2e14ca0107ea769c842410cb5328041b6007ce21ad4ca8171cd81831741f6906ea48d81bbb1bb1de06a0b430d23a00cb860041ebe0feca98048c1ce1fbc18f77f300a74250418fa2be635d542109041f216b2077b59819f9aed9d4007b989b81daa06cf01ef0066801e68068a97060b1807d901c201b60b6532805cc0196f078d41bab071e5807a8c1f2f0a2a01a61067de1ed4ca81da8210904c074bc1e2507adc0260848157300fd53504516ecb6ed5b072e3b56c1226064ac032e5801001f2706e9c1e7b15b9802e14cc1064a01a41b78079f81e7c0b9721805dd65f28ca8128885cd818f244007ad41a3500ba53304032614c106d95e9c191bd43fa48601063fa5ad4ca81ec8fd5b0403a58901070dc1e7f7f187ca32a07b2bf4ec1008e01d7406c981eba065a81bea2316b86b1073f01efa (cond (Nat.blt j 30) 0x43b949400a3901c2a7fa00eca84041f2107cac1bfb2a22a107bbc3b01c610668c19a70708d2801ce330b7e10fe97480402e5078841bb307d9c19f7501fa7069bc1e7f07d076a41ebf06ae419018a30af07eec1c27070b41c777a80679c1ead066fc1ea7073c42c01efb072a41f7738d232d7b4ec15e40798002d5094154ba32a041bb655cc41fb26e85eb86a521a041cbf068ca5ed3b06972cca81779279001ab2070801ee6070e0573f0ad07c88294406fc91f9abddd01c3a072e82981f2a97eca5a051d81eebcbafd3b05ed8007bd41ef37ed7af0a3001be007bd9dc1aac1fc1cb607bf8186e0a10a200ae42901eef073941c7d07dae5f215281063901df406e981f3a067a8707de81a62079c81c01d7c06ac028418760a207eb81c6a07ac9dec1f7e73606a982e150a01da42109041bbc072c81cb4061a96ff293b4ec1071ae1f290a8187ba42a041ef707bfc1e01b5da40441870077b81ba007cd01f09d419e407ab01c64073b1272b141e20077e1d18032e15410f207bf4307cbcbfd9d818dbd032d50a01078b00072fc186d073a4fdb5210904d07181c9c1df40ecb528041de906dec1f2f066fc1ea70b7532804032dd5410a2da52109041fbd07400dba77076dc842410a4c76d4c42410724fc3a500b74250402950941064a43b25860112207ac1a965a94c681632001cb2061801dbe 0x10ee2e27b90658c18e3073cd007c9c476f081fe706fbc1eb9078c58a4007ef01f743220ed2e1065881cf24018387b80ddb819a406388f07c981d20066c0607f909060e82c818a0066a1ebc1efc06181cf5cc418c2d01de63bb35d290868100c803dc3ac506ad0afc192e73907ba01ae2101fe20a00773818367b6065801cf076a2b407db0606799dac19a406380d073a019e074ba52a041e7d07df46b9d881fe36e486ba52a04bc8007dbc1fb72fd2c18337b30f40e82bc064f41ced7672b107da43fb24a0106ac0192a73507b9018bc25ea41ef600cb962041d3700dca860418320aa0a4fc1af206bb92cc6076f9cb0bb83766072c019ba86ba42a05cf4190007ec8be02935062e01938073a0507bf2e9f4cac17a407bc41aeb063c419795fd073d5a9ae934cac106b91dec1b6c00bd418b5064d41ce500edb55041ef855d8c19a2063b81cf2001f6b07eecbcc1d230be07ca41e2f0729418b106efc1be123b07edc1f75067b41a25067d41eb507bb41ebb7b60c75328042982f01fe8070d01c280bb06107ed01ae6079d01a7c0076201041db507aac2a4d07dbd59830a12b048197b065fc18730b8dba542905edd65f907091e982a5cfc1fcddc007eb4fb01f6d07ec41c3707f97b1ff56c11c2d9d328ca810ac0b4063bc2ac1f31065dc3a58820107083b3eea281ba5fd3b057cc5a0032e8cc1)) (cond (Nat.blt j 32) 0x44c41d2a7a42707757637324c1f2a07ef1ca580a3c01ce2063d81a32504901ca21c400fdba5045072cdba03b2ea2017692ef07e90033707fc41cbf4df901f3106512e0749de849b5dc81b336f1da4fd3b04a8c1ef07af06af81ff8013063061ac4801f6b63e067d48e84e8007e98cd01d6407fb9cf5cb0d07c901fb6063c03f927e107cb828ea39006212b07491df89aaa18842410d5adc881efb061a5a0fe07da41d2f074ac1d31060cd8f01f6123897ecb5a041d84dc1d2656e77306a7770fa07bb0007e8ccc41feb07584d7be07cadf12807485dec99ddb01b2d6eb3d80c1f750a39c6074d56981ff77607af07ebc1f01d2d07abc18e5073bffb290e4177307d07fc8007e84d740372a0411250682f6feca539041d25066ec007df8cb01d3c07f983dc1f6229ee41f261236fb07bd01af6066f06075d9cd5c90507bf01fae063b03d9a061892201cfc7762627674c4079d1aecca37294c2417ac067ac18bf0a7feca309042843c5bdc1fec001f7b074e41fe33290f407cfc77b607c8c19b90c1cad732064c4eec1eeb72100d7437041ef807ea818e80f2066e84583fc1cf877223e7636f707bc0f7a106fe81fea06ac01dec07b88380b81a06b073981fba0028ea7ea7a8072bffb214e4107da800a1ec287c074d43c01f3b008642505af41fe823822606fc019640b6078d1bfc0323441839 (cond (Nat.blt j 33) 0x4507ef038c193837036b0fc10032e94c1fdba539042824060b4ecc2868004a47c963310f7da5fb3b041fb80bf064d02ec036950c1064bc790282f06ae4d907f803f80638003f72ec00fd818e400fd7b6bed6c100fccdf403f2ed8fa5b0403f0ed7fa5b0403ee26e00fb41ceb00fb3fb6dd64100fa81cf200fa41d2100fa0bac03e71fc00f98f8403e5fed85390403e3fedb4390403e1fed84390403bf076bc03befeda3290403bcfedba190403bafedb5190403b832e00edffb68c64100ed4e9c03b423d00ecffb50864100ec41e7500ec099403affedb5090403ad2ee00eb0c9c03abfed51090403a936700e983b71da01001db60c75428040076d1dfc03a300fed8304007fcc1d0007fd05b4007fc403721dc1001ff113f001ff200b98530400a4e802e995410028b12e90028ed6a30028b100a95430400a4c802a150c1001da200a75400400a2ac02a54dc100292c3b300292e469001fe453f0028257f800282400b54310400a0895dc00a08402950c41001d755ba0029222760029246b8001ffc005431304007ec81ffa3600a2ddc781b818764c4ac1f761377ed074c1be9cbc1f3a7aa07ca09d81b2206cf1ded00bd009861204607e8c1e4c9d352e074df693ecec12432950a0107bec1ef7728a86b32b042f4187637207c07382e974cac1067eca985800075a8ce81ff459f9c1f34068 0x41ee3065ad3e418b60a2e403039c1db40a4e85065d018602b97e807c981c220750f9063fc41ea082a70077b01db8065a818b83f9078881a7a166063e8fe82c802c1db30a4e47a419732b80747e77e8060fc4074ac1ce30a48c187b08fe0196d065a5d8418600a9005901be40a800900ba53504197007c881db0060f01bfe063edf91f95b2b500dba570429350a4bc1d772690a2847d803fb2d41fecb53907fae94e410659828680c1d24062b428fc0a2c0186173473287cb54a0428e30a1d5fd8ff40076e120a1d001fa0a1944f44b43c01a6f18287307d8c1db7067ac1cfd0a2c47e41b2f06c9c1b3f0a0a418f21a4144333fecb75905cdc032e1c0149ef0f9000888c3b5413a065882834231076981aec0020a1bc1f3f073e428ad06cec28250679c7d41d730ec069841a650a2a54a5efc4a44e4196129fa5ecc1ae1331230007d43ac1a6a33e2c20a0d01964061a529028260049ca2029b1137064fc7d0283f0ea0698428bb06dec7fecb859041a6833c075c0cb028340cba83804186607fd41ffd0cb832804f9cfcb6ebd4ec1fdba509048f41cbe008a08941abf074fc01f90e3281a62120130064e0036e948123b06b84c9489800fe12e3e80a013a1f70e1201a600fc064d9b0f41ccd81fbe0e5064e8308182106b80c9089400a8d429a7101d7b3eb0a1ac1dab007d5cc84b193340fa)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x16af0a3adafc18640b8066b400700a89019b80658c2af107ae81caa2fc07e901a7606ff800610a88c19b707cf418eb7643a907cfc29fd0a7e419b30a2e5be910ab081960061d81a653350a2cc00aa0a7f019b20a2e01a660a38029f8069801a6a06007e881f7806ff002e94d810a5a58e0e0699c28e7068f50b10bc1b3f63b97b853a050e43903bd1dc292c061cee57686c1141f69009732205ca08b9d853a042a029828b7072a61d368ec15650a3d1ef037602028fe0028f70ab99d0b686c10c282007298fc2e761ce81723001cee5617227b8b9d753a0652e1ce810a10a3e327b5d2810120a7d019a81280ff065f11890b518d0d90e8ef97c0007cb429ed0668dba81a370a2c41a31068ec1f2f38d07dcc1bed0a4ed8a853250edb538050ac1ca400b8532057b4036e1541436001f6f06fa429370740a1ec2e82b81cd4cae82c13f00a2c836e14e0197db53a041aba071f028ee94db53a043b650a01372062ee1cee86c1851ba0b0428e4062e0007c8429e1065ddaf8036e554106b0a1c81a2407c8819230638419fa0a1d8be02941a8fa0bda5f6d5281853ba1b059b818b900f07d843078ec02e950c10a1801976078b81e6a077c019f4071a018ba064853f80347f03c81f3f0e8081def0768c1d7f063f81c670a0fc19019200750790a1b419f9067cc19f5068fc2967062f018b90a1c428e7 (cond (Nat.blt j 36) 0x1079f82938064d41f60126064ec1a3600b166103b61520107c2028f4062a41b7806dd829642418b90a8f819f23bc477062a9b069f07181b02065ec1939062c419663701241e5001ec2a3d067c49062a5a069ec70a3cc18a818506b62a16273416407ed5c00807a1828f20629c585ccc1b7606dd029621c18b70a8f019f03ba475062a058d91340ee0a7ac19e60f1069e85629101a8207ed1b001a79065e01936062b99acdb4036e15810be002a2f07cd41fb1064d00064b419746e2069e800679c19b70a7983a4006b886d83c019b6002841cd24c4a85181e77069f41ea707d94ed0196fda53109041d38063c01c3a96c542a043f41b7b00ec755041a2214192a0a7f01eb00a9d401280a8c419e57b406a8c18bc0a38419290a3dc2a6507ac41bf3066e4390006e34e2829f20a8c019e41643ae4690c6077a839420678028e6001ec1a6d0649c1eb10a7c42a2f0678ceb43fb1da010a4e848448c4946062841bf0c7db85a05b982c418e9c7edb5a0528db8818e70e906eb00120c7eda5a0419b40ac07ac0398192206880013f0a484607bf41fe300a4313041d2e061a0343e004f428ff0fe065102a27066ec1e65066dc28bd0ce9518019b10bc069a5ac5b841efb07f8425f4074ac00720a89819ba0b90fd0abdc49c2964063891b4013b0a3f41e63066d428bb0fc0a89419b97a8062c028b5 0x1066b8196c06106a801d7807b8829b20c00bf1840a3d41e67078dc1a233312f20a48c1bad0c1e292ef2730a4c53881f2306add1ac1fef07e8c1ee5066c819b0067b4193b0a3ec6a46f0296b07b841eab86b542a041d780a6c000bd1028f3079941a212f006eac1bb10668420a8f41ba72f126106ac41ebf07fb41fa107b8c1cf74b3066c0292f064e41ea9064b01d77064b40079f01e7206880292e2ef00ecb86041baf079cc1e690a8ecbbc00ba0ac0a9b81a223c1e7a0a7c03123391f03b6a5a01066b02933072b41c2907ecc00b80a9b01a2006ad024a52cfa91d819ab063b01fb2072b8006acc2a6b067fc2079dd50a48419f51019f306394d8c1fa507e9c676237d0c0079c83f43b81c260a4b8007db428ff7fb360060a56c87074b4ea84b400b40abe01e600a9a019fc0acb05f84fd806581c801e666607fa6f20fb07cf12fdc8419f0074d8192407ba25ae14a81001e72067c01e6e07da82af607e81e9c1fa273d12a00dba33041be30708428ff0a4a43ec3a41b393770a59ee5368ec13a5060910a54c681001aaa079902920079a82a62067d828f247b06a90f811b51b04e418bd0a4a1e8c1aa86f14a8002079b41fc2a61067d43d99f019eb46f0a3c42927078fc1e671384af064a41b7d00a0a3d81f82a60067d1d3018bb06de81b780a598b3be479062ac296c083d4186107ef019ea)) (cond (Nat.blt j 38) 0x1065d0293a079881e7c0a8a82a65142a7307aa01bf206fa81be8074b019e8136067e18a84d53b041ee70a6bd484282776a0728c1ee96312b9dca42190429e2068aa5fb292810a4f4012061a3188c28b6066942a631b0079b02a61065d829ba066bd99019b2066c029360a8981e700a8e02a723332b4079a829764c1ef20a6b371d08641067cca1ae0a5c52c02ae524282308af419e540023f14bb9ec74a041a770feb96807aff2a2810170a6c83ae50a0194ca53a041a382ae006ec1c3b06ce429af0100a6802614c6010a4ac29fb079948f46066ec1e2db9ca74a0429ac0d8b01c38065dd297b3f6a68100c069c0b9419f094c853a05288028197f066aadb29d28107fd41a7b00a0a998c88c8429240a7d01e3e0a6c029ae0a6b02af206ce01e6e336a108641fd54219052e829340a4c85c81a2c2a2066c819eeb6c842a07213b4ec1006071bc0141c700041a80031a80021ac00390b0a3e829ea079b01e342460a9c81ff4066d41cfe066dc40a998be0306ec818e42f7077e01e26065cc292c07de01a2462f065b4297006cb81eb64b20a6885aadf2952812320038891c40a9c01ff2265082a642f626607b901cfc066d41efc0a88c5fc1fa6064f819b6065b8296e077d81eb42f5075f01931064c800e12060c2a6f07fc41cfb066d028f7078e4036ea00107be81e6806ec01eba07e90193c (cond (Nat.blt j 39) 0x122c074e0193a0679819230a798032e95c100ba762041faa079b029e8072e01f3a36c36b067f01da40a7e0032e5d81066981b7d0669c1df10a3e41ff7078ecbb42a2f2ee065d000720730a5b02a3c07a981e742c5079a8f3a8369067e91e01c2406ff01ba406fc81fa806b062cc1da82ec0aed429e22ed0eca768042e9cca01072d01871dca7319041ded0a8ac28f5078dc006a06e06f0a5a01e7007aa819a80a7b02069d8d941c2006fe01bf607e9018bb062bc1dec0a6f81cb2001b01ac1cbf0a7dc1de90a59c2a3707a841e6f0a9c83077ac19ff07c8d8d029bd0a39c1a256b606fdc3ae58a01101a700c184006706907ecc1cbd0a7d42a2b0669429e90a5942a35079fc1ea7067f02b3306fcc19e40a7ec3b2d8a011002e5888107ee5ac829bd0a38c19b1004b019019829620a8c81e7c07a90197c1c1fb01419a2072e860a7982a28067e42b3006fc029f833f007431106e72a128107ed829e20a6e90e614681066b428bf0019019430a9a4293e079982a2e078f0cec2a7706fd81bee074c04e819fc07bb029b476f072a01b721c29e8741a7e0a5908067b0af80127061065dc2072d44067d400620630a4f01e640a8b01a6a378339067a8296a0a9d41bf406fb01d2e13807de01eea0628ddb429b2141ca60a7981b6c06cf9bfda421904aec1a3314296100491e70180184197a0a6f819b3 0x41a2100185a0601bd5a70a8a07b0ac12c01fee315a418f9063bc1bee06ae818f01e16000b8741c3d073ec1ae30a8ec6f0187b5a601e7c2dc2d9c2ae0a6d029b24ac56706c907a82073e82a3a065e4187a1bb5a501e745e42d1707eec214842012ac0a6c829b04aa56506c887cc1d2c07bc02aec06cf81fee078901860064e150a9d02c2006da82a24068847c880c036944c11ee1fb06ad419fb072dc2a27002c580b3502a22067fc7c07981bba0a8c02e944201063c92fd2f87e4367d0a8ac1bf306fd46e86ec1ab3341cce0ba84280405d100cb9440418e64bd141df84be064b01db4078e061f40160ac4cf5429fd067e87ac7841bb50a8aca9528d4f81eaf0a29c1fe31b2063b95f0c076f42a21732a50b0419f41f4b97d51b0450638c02610801077d01928076c01e340eda84804ca5c42811b1060a8182b009299f6e761d281182a201b01afc9ed84a041aa7842d51b0419832a10a0100810a062d42a344a20729818ba4aab9da74a046a800a1241fc62022270aea81cee073999a01ce433c0a5f829f01a5066f81fb6067b55bc6f81db0062e418b3062e128001630a0201a360af901fad07394297d0a5ecfbc0081eb20040a9a40101e1fac00c29a90020a9b80082ec00c2001d41e04ec6068b82bbc072f41ce90aaa81e6f36e001cc1d41dc4e81d829700a9801eaa079e02bbf224))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x49aae9354ec12802e90d412c02a1084106a8de9b6e8c4241066a419ab33c00d531305bac8e433715a0101b3f0688c1c67079b41e33a74b53b0418e6001d9698e916a16a8007336e57d1c00ec06d0740721af074c42bb706fcc1c69070f41d2f0e457ddba42190568cdb15ec2069f01e68234067f85003a82bb5074b42c2a0a8f42beb070ec1bf107c8c19e10a5bf6e90c641076e01db6063802aa4dba7319041eaf001db296ca42a04c8c006c0e506606d06db818b807ff81e3423b0ade42afa2bc065b81870065a01942aa43c19f514b8cdc01b320a6e96a829ec57507bf92e818bf064f820a9881bec071882f55f4006c06506db428b107ff42c2f2390c28ab57c37a57e0a7e56821f2d4e81065802a36281a2a0018c29ff06494193d064f02a35064fc1a292401a40620680e00660690e1065a8b067c41b6a07fe81e30061b019640610aa80ae01fe6342c2c06dd87fc28aa074e030ace036e94e013eb066892d42a635700748ce347e889c1ae10689c1ce30a8cc00640660bf1a206007f90b1fd074d819682419ef0a2a07c82bb206da01ff8078b8186a06589f0a9f82c2a0adcdfec79080a8b850a6d01aea37a1e52221f70a8c9ccad42c1077a5d0ad46c1078981bf816b0a8da536dce8101c1ee06f882a380abc01ef41bf5a0063f83066f419340a7e01935064d819380a8bb6e944241 (cond (Nat.blt j 42) 0x400b61310b2509901c380aab81b42b63075d82af00b0802be5061b41bba2360a898fb08dc9d09a42aa467a074942b51b0402dd0d411bd071a81d02aa8004b42bc1cbf07d9c8c84072d41b2d066ac3004b44ac7c028f626a068f41ea806980012b1ef12c07d941cb30acf81d710abac1cbd06b065bc1f395ed072e41a3f075bc1ea9004ac0294c5010716f0004a42acc23c070c02aa60650acec1d6e0afe01bb206ef81aba0a2999ec2a7e18207d881cb0065d41ab926306ca800a7f41b3326007cfe90ed46c1943b51b0727ae92810a9f800a91240ac06eb470a53108049810fdf0acd41d6806ad0283c0b1b81e7a236070d128402e58d41070a42a7f0ab842bb6060f89e16c87b030a7dcef48a09942a75065932b50b041d2c56b003fc4802a02b32075942abf072c41f390729c196c7c02e944c1066187069996f02a720a8d1d003f41fc3f8299a0acc01d630aaf42bf3072bc1ba7063c428370b1a41bb32742fc3a906dac1a3b0a7cc2a2507cdc1ca54c2a7b7b32402e99141071c01820063b54896b50a94c6810a9fc1a2c641d3f0a3a55c82a6b141aad065a210ed46c1062fdba51907fb2d4641069816d82a6c0a8b97003dc3e01e41f31071fc2b2a074f42ab7072a5af9f065d419385ab07284807bd6132e8e815b45b3001dc3d81f06e42a7306dfcbd029eb07cbc32ea0a0106d881d3a 0x4196d00dba75041bb3db74219041ce86230a637a0ec85180400f91700f806ab959c1d226213680140f15c3dc3e05c11075fca8c1aab06f9c5a01b7506dc41be10add029e906c9c1ab8073e419680669c1aa806ab5cec196f0aba727ae1281c9ea74a041be306ea42aab068f403c5b03c88c110ee06bf81fa60abc82af007ba81a2f06a812f48069bc2aaa1c1aa806f88616500d5423057f4aacad44c97ed4b041b700a9c3aebf56c106cc400ee168343c43a82a66068ac5064f02a70064e8193962107f07d001c75071c41b690a9bc0243b0598b0e82880aba81a290c193a0abb01af872d0a7909e8a902c01c70682a6e0080eb1652839c3b891c2ae9068a0036e9541064e02aea06bd9cac29e253c06a889e0a881c760ae617d401090053203040102aeb0030ac800182abd00613c076c00144ec4b40104e41aac00313906ab80084d81a74004e87f44e462e70aaa41d7d081eb7069b4186f0adb029001381370e106f8850b28419e50aab0fd019fc082ab6071801c09b01a76004dc4d02e84d81be1102ca0067902aab3f30085422042d002950881067e5fac19a206e0a1ac1839004d02d82f44d4286e0b2801bbe06fa829300710ad9c1ce60b0a98268071981c3c0aac8d431850b048470101f6dba6d54b049181cba066c02a3a5385e33a1201c3c0698d4aa5ad4c6810aad5b075d42aa1)) (cond (Nat.blt j 44) 0x15a063b14cc81dee0084313042cf90a4d41fe30c26144201164302b222c00683362e206ea428ef076ac2a210abec1aef004a469c1b01a019c1b829246f90abf07dc03694c8106998296f2e106ff41ba70a3b41b360a3d727aa12810abe02afe06bb058029fe0019819c1a44941ac4b04ac6901fbd06cd5da9038214296d06afc606e942afd072e429fd069ec1aec06b8419bb76f001941981886881a868c4a84904a05fcd3c1cb206cd1da42a204f3073a819a15a10abf1db819ba07bb1d8d6881a6d0073103054acb909f61c6e82c10aaf000620631a012106712728c501de306cc5d981fb91c518292b10306aef27b5528106e802af80a7e1da81ae7066d802e50ec0eb005f5e7c1803f8495d07ed82ea1060100842110429262f6101b2c7610a7e0506e3c1dbe06ae03b8071d6d712117a0fb681841b2b7600a7dc406d381dbd0aba4bd04ec1b7b2a22bf2b406ad41f2157c0e0009852404069b177619081b2973e0a7d41fb1069a81a7a067c49f02dc1b77019685dc3fc5d83e1c603072a0b076e82ae606ca1cf429f407ec16b189c8d15b02964069a41a79069b819f006d072b0c9419f4066dc19f1065bc1f7408293e0768019ba633634017060d82a58bc5017605d59685d03f43d96241db80ab901b2673b07eb8aa01da416d232060d429621850699c19ee0afd01ac1ab1323067c819b5 (cond (Nat.blt j 45) 0x11682079c2b1eb42a6206cbc9d4d882cae0acd83071d97b81d200ad8253694e812732e30a6c400a8282b0630b16615eac2a6006cb49ccbf5280ca04a42b76731b50b041cff1290acf400a41651c28c81640aa16a29de02caa00ca844042b710acdc5ec29330acd41b290a8f41b2a17d067e42b3b0bb073ec1c710031cb9c00cae80101cac00307fcc008292600306f9c0082ab0001ec5881e81ff35d10b4a4296520708cd42ca1068cc1d6106bdc4b4007a087529581a2506da4bcc1bba0020aafd9a03001e04e44fc55029347290acb03bc1ce8074a8ba81af4004e01ec1dc4f81d83101c829a30b0bd30a4cdca02b2b0ee07fbd6b4a801a2f066982af3068882b390b80fd0bd302f81afd0aca76e1cc6410f36720aba80075136094902c2d4429317260aca43b02cff3630a3ec28f30a3ac28e90bb2ee0aba42af10749c1bb50a3d59919c401381b213b1af1b313a073137412f819b107590ea96a198c85fc1850c253c53e064d0193162007da88b0be400a3d4ba0ab41eb90abb401391b01381b11361ad3819af1840c1d623a84bc5a6661069ee5d6e86c15392e6006b81bc1cf60aca0306bd81c687ff006b84d84d46b41d44cc6a86acb0c1cf50ac9c5a41d3f3a54b95a363e0a8ac2a23439751a041a775362ef2a823d238001b46b04d04cc4c46ac1cc9069b82b2f0074313041d3c3a24b6 0x10040cc067edb51090400c1cae003281f2b003381d36003701e270034d9bc00d26640030e017a06d840082fc1f63002702a720020b6681b3d0020ada000990a59400851ac0020ae840082cb8002542c5e940082c41ba0002c530af0ae0b3505187b8416f7b421e92a12d0ec11829b82fc071f81c7c071e8ba81ce467d0ac882b706a6078c01c306740acf03b69d201068b000cf1eb6200020abc400ab0ac16a0b028e0aa0a90ae1e81e91c1b7a7af0a9901b312770ddff6d4c82410a6cc1c7706fa4b941d2f0c2b61002a8c0ae))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2]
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
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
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
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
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
end Sol_1
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.main Sol_0.solution Sol_1.solution

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case4Proof
