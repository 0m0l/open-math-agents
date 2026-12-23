import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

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
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  ¬ (h 12 13 14 = true) →
  h 8 10 11 = true →
  h 5 9 11 = true ∧ h 1 2 4 = true →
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
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  ¬ (h 12 13 14 = true) →
  h 8 10 11 = true →
  ¬ (h 5 9 11 = true ∧ h 1 2 4 = true) →
  h 5 9 11 = true →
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
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  ¬ (h 12 13 14 = true) →
  h 8 10 11 = true →
  ¬ (h 5 9 11 = true ∧ h 1 2 4 = true) →
  ¬ (h 5 9 11 = true) →
  h 4 5 9 = true →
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
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  ¬ (h 12 13 14 = true) →
  h 8 10 11 = true →
  ¬ (h 5 9 11 = true ∧ h 1 2 4 = true) →
  ¬ (h 5 9 11 = true) →
  ¬ (h 4 5 9 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 5 9 11 = true ∧ g 1 2 4 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  by_cases c1 : g 5 9 11 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1
  by_cases c2 : g 4 5 9 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1


namespace OMACombCase1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new.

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,true)],[(292,true)]]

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
  (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10b3654873b05f0a30bc00391a0a30b64318042901efaa1c4241a86e73b042e550601075654871b040a873219042b429bea1cc241654732b041c41f36e7aa2c10b54218041e02d21cf282c10dc874806d721d281edcfa8b040372d4810b200c861c2c1641870b042ea0ca010b96418044649872a042d90860102db29d2810a800ca70304182a131cec1ca8e73b076fb2a6810edb65806db71d281b6da84a041d76a39cec107b00372e560100dcb900403b72d41060db9e76b0419c039d8d410a15c0edca109041e1d97286c1b9ca76a06e771da81765a32b0771fa8ec1ea3210904026e76a1a81865c32b06a1f70ec1edc320904007106186ca73a061971cec106a0ba865806e772a281a86c73b040a873209041ab9cc84241549873a059261ce81065a96e73b042d50c6010dc965806d7259281dc9ea8b043f72d601fea87090773faa68103ae9cc2417432e9da017bb72e8241ea87309061cee82c1dcbea8b0432e1d20103f2a1c241a87c70b072a1cc241fedc709054c732109065b71ce81a96c73b043b659601edfca9a0400feda98047eda870906d76a128103fb728241edca709043fb6d601b9fed8a065b29ce81b5d874a069cc84241ed8730904261cca01 0x4613b00dc9850580e613d13fdc9fa8b06a5b8cac1a87fe3b05d03b7258e4196ca72a04aea72109041aaa1f8cac16160fdc95805195c874a04e01712616d2bfb72624116bfedca39044b4c87282c196ca32a07e8c8424100fa83507b73e8ec1ed9fa8b041804f401661650b41680b2b5ca74a0761fa8ec1edc873904029d09410efb9fdc8a06d772128184ca32a07b728c241dcafe3b05c868c2c1fe32109052d87e32b04006900ca83504032a0cc1fca8739042bb28c84241244d44d04df61fb0ec1d87ed3b07b0c84241ed3210906a130cac1a96d32b044a84a3b6a1ce41003fc9a96c32b06a1f0cac11220987218044825b71ca8196dc32a05c870c2c1fedc3090400b7fc32109042d403f20d41b9eda8a07b67f22c1edafc3b043da5b68ca810001cc404106109873180448401cc84410fe0eed732109042d7dcc842410aca87210904029d0d4100c7435043aea5b5cec10b33419419c1ac1a81a440ac0f30f60b50b75baa3dcec1ea831090470a90b8201882d890b400032a1d4100ca863041a41ab2a3dcec1ca83109041982ea192010a3068654831b05b0b541080420bd0e20bf0e10038c3a41a439401c032a1c410e6edc8709041f8372196017fb2a1c241) (cond (Nat.blt j 3) 0x439a53218a81edc8639040dc9e76b07727fa2c1b4c962a043f72d2010000c840c1003210505d8c842417652109042618ca010b96328042e98ca010b95218041c0029d014100a870304c869c2c116316500a8431041801b87dc0261cd01008732604029cc1411e20f61aa0f71e4ba4c73b043e86b02e908601104d45a0e12e0fa1670dca8480551a21565c1b04d428ad72a12811ab1ae1b00121a100edca50772b9cec1da6e73b065728ca810a830794512f549832a059520cac10dc9548045e469449000f9b5da64a0428aa139cec100a6427077239cec11a0621a70b045f5d96c832a04006efedca79045e86ec01321710eb0ba8628045b98861c2c1654872b0560ff0ed1adedcf73b046ac6a42b869cc871c2c10002a1ccc10f7873a70b043e0e0954218043e50207167a87c73b041e41e821af1ae1b107c07d07e07f0a00a11aa1a80a2002882abfb71ce410a20a31a4098720804688031c81410a300306575e16a060003c4b34e07807e1243c583b729ce414c1905a05ac5b5045206e002a801cc8141098730805885cc2c1654730b043a802a1cd410b96218042e5502010e9483a003aa1d4100ea83506a1fb0ec1fea8739044a41ac1c43dfb2a1ce41132179 (cond (Nat.blt j 4) 0x1383b7298c864123b6bddac100da96104783b67ddac13c18bb71c424195dc63a058cb1c6c102d7698e8195da63a042d4c42016c5ccac2a3f1da810a31800aca963219042b09b9518c82810acdc7320907f1cc4241a8dc76a0403f21d411b01b1edafc7b04a9a5b69ce810003b728c107a1802618881629871a041ca1c6842c126c23126a962ca1b0400b96208041903941de5721ce81243b7fb728641061732ca1b07e9cc864100fa87507b73e9ec113b95dc73a043b655201009f83fb5da016fb5cc8641b4d873a059535cec100ed87307b61c42410fed65804d07f0a0b4d632a041b01b474b5ba9ce81273862a70b041a08b9fea8a0761b9cec100fea75041a4061cc6842c12b723a9ec11f5b4d862a046a218b286c102a18c8641632a71b06d3618e81eca71090763a9da8195ca73a04d003dc18c3fb6d20106400dcb42040edb9829046a003aa1cc10e1ea8f76b0403aa18c1a8ec76a0403aa1941ea86219045eba9cc8641ec732190402618801a95c73b046c72a39dac11ecdcae76b04877a98c8641b4ca63a0657298e814c1bc7d91a95e63b0403fa1941fe632190400098630058e61c68116c546310a07f9cc424100fe8750461e8229dcafe7b043f725201 0x43ee54601b9c876a04c8c025940810096512040321ccc100a760505d96842c12fb00be36e7a9ec1edb873905d978cac1ea7654904cf48d8be4c0fcb9580769ff8ec1cbfda8a04032300dcba706e7729e81ca8654904bab29d9524109865080426194e01b9da76a05c7842e9067765ec3b05e233e7621090481c000fedb4043fc3fae560120021d8d811ae2a43302a6657320a0581bb098621806a1b0cac12ee22ba86dc3b0769fb0ec1239008f8cf88ff2e5c8641067009872604213d32a13f2ef010481ad65d8549872a04afc2e46d9b0ba781ac1dccb81c01b41bc00cb9658043ae596010fb96580402ea58410b96508042e594a010b9653807b72e624100cba9405d94c86410dcb658042e54ca0112b054210804250842010b421080595c842810054324069d950a41c765429075d950a41e76542907dd950a4126500b43240498801cc854112c2b823917d0ba95480402e550812b0546210a05951c42c10b80edb548041a8ab83729da0100ca873072a3ddac100ca865072a1c8641ca86219072a1c4241ca73219040261c901539871a042608420120bb01c02a81c4282a575cec1d8ec76a04b8c2cf6a39dac1b4dc73a06d36a0a8126a0b1c6c103b73ddac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x107900654270424254233f33b43b52673b63b73b8009b80361ccc13ac0a82723a8765ca3b05d970cac12e83ae2f93a7865a32b06e1b70ec10e0ed7fc3b042d43ae19601b9ed76a0769ff0ec10b7ebfda8a0403cea8e8ce33d0ee077325421a047e01dd910fe0b98e84fb08ac900dca9204ac2a721da8100bdcc85cc2c13e23aab84d73b04db8e8cdcc02ea1181074b9ca86a06e7721a8136f1ffedca87904c908b4fa4cea9320ca81b5dca4a0400e532e32432c001ec7f8a0e00e10e20e40e50e70e832d0094324043a45a4da46c8ca85aae535cec13671a23a00dcb948046889903ee5520136b1b10eab9fe76a04f87b729c641178862a71b07f9cc86411e617216d00789d4c842411e20965328042d078c02a18cc100a863507b6a18e4100a96370479aa0c84241a93210907b7290e41765ca4b04cf55007321304ed48b4db4021cc841321710b04029d8d41865a73b04cb8ccc79c3c026194a0100cb96306e5b292c133432f1aaa72c71b046c4259086013a73a80dc9328061929cac10985218046c46d003254c411e085ca32a077179cec11e100dc850041b83fb616012ea130b5d864a0403a42e61ee2e80054212047dc2594860128c808e0bf83ee54201 0x6e1b28ec1301a53dbfec8a0767b1da81ec7fa3b04000b865304021949c1ea86519042c6a188424146ceba3209050d8dd51a619728ec1150a44bee5b28ec1c87ea3b047d9ec86a0404702832e1da01b87ea3b0767ae1a810d9632804596cba3a047468180427466d9ea76a04ff836588601465dcbea3b04c86e82c196cb32a04000fedc5041b4fe0372e16010dcb758043f1947a2e40ff00cb737072cc8424158f08ff0714cfc1e40fa7654904ff07c0cf5fb87ca3b04603fb29ce4100ca735076fb2a2810db87680436e19601cb8730904b984b6e1b0cac136500fca35046edfca8a0472003750fd4363300fe2e2384a436e9da01129361ba7fc3b07b6ff0ec1edfba8a061b6cca810ed8658040181cc7329011810c0d94da2e1b1cec1b96c74b042590c6011036ea1a0106eedbfcab04da909cea8ea00864a73b06a1bdcec10db864807b6fea2c1004c0de4fb8ddc000dba9404036e61410fc00b976406e761da8100db963059000003f04eb02cbfb721e41060144904a04a44a84b4dc721950a41006543504ec4ec85945a4db4ef83fc9bc9f3fb71c6413e31203be1a93bf16a22f16b008ac1ac8b01b08b803218d4100c843107fb710e41765dc4b06e5b712c1) (cond (Nat.blt j 8) 0x4fc4f981bc04793b90f40dca868040372e94142a52f3e44bf3bbdbfecaa07fb21ce410d0ad3b2e5b0cac10b70e000efb6ebb0ec1d9ea86a065ae8ca810bc002a5a1ef46f3af0ea3f400dca96050851c0e0e00cec949bb29cc2411c01f7243a851f84224303b7db8ec3b076ffaa2817ba9ff0ec10b50b40367b2a281dbfca8a0438329ff8ec107c3f238006a0e43fa428b86ec3b07aebf0ec10720003b72cc11fcedcb549053b003b2e9c128032e14013a10b7ca7eb3b04ecc79c3fb21601eb32109061b2cca81c86e32b0772ff8ec13e4001a51f8032e548100c985704180899384de06fd408d4a874df92ed2f40582c4032ea1014e5edcb8390403f6e14137ca86e32b07aa18824196b832a0772ffaac13b90c9620804e8b61ff8ec1c9d876a04038f4b7edba73907fae9ce41c9dba8a05537cb86e32b0773eea2813b0ba7fe3b04036f00dcb85043f7216014214a60cb8658061b29ca811a1b28ca8186ba32a04e9bb72e8e413a74a9ba7e32b0405d1b002e9cd4100ea73504180016da76210905198cf772fa9ec14919cdc51f129832dcc6017d1e57603fae1601eb7fa3b0767adda815db61e47f74000cb985044ed0f44f8dc90fcfbd184dace8321ba8ec10b7 (cond (Nat.blt j 9) 0x100875450401d50dc10ba96580402e5940109843180402e1d40100b7653046c83b6e56010fdb9580436e546010db95280436e54e010db954804036e548100db95404036ea4010db9658049840259488100985220402594c811a44fe2af2383b93ba3bb0db521804ef04f43fb656015acd9eba8a041b12dd6dd2e16d56955b52e92f08914dda1fa865a74b055a53c87f0290553253a00eca730403b29d4127b1c84241015e43a6e1b9cec186ba73a043d1ffeba70907aebdcec13b70cba328040528132cb9e76b06e5b1cac116a13c075335fe721090470fb0ca2cec4ec90b9ca32a050003c83fb2d601c86e73b06d7218a81009880258848128e3e04b8c86e72b043b3b2bdcec1feca709042e0ea0052f00ba86405516052d3a21e21e40db932804c4b0293e2e5b1cec11ab0f70f2113988661c2811436e48601012bffb21c2415804e3b9c832a053abb23dcec14c0263224edcba79041c95ac537a183b92f4db164bf3fd47a07b02e729ce8100cba7304c993ae5ae9ce810c96328043a4d9d13f807647552c4ba4b800ed8f9aa1cc42414391b1453f002a1d9c10cba868044b054ed4e506952a0a43e108e4f10a63e752452600325886010e7c9da86a04a 0x40000000f04000007c1000005f0400001fc1000008f0400002bc100000bf04000033c100000df04261d8201098762804261d8e01098764804261d96010098762040261d9010ba8768042e61da010c98768043661da01007654104000013c1098740804261d0a010987438040261d101659874a0402e6154100b985704010c844100432130426108601))))

theorem ok : empty (outer blk 10 700 11 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 10 700 11 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2221, v3294]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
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

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new.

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,false),(292,false)],[(1435,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41d43b6d9601078b6dc84a041ef21084241074001b402a1c0c106b0c96428042881eb7279dac168032e6141b9c876a06e729da81b86c74b07b729c24100ba866042e990a010b10edb958043f6e560107d37b2a1c241fca870906a171d2c1a86c74b0436ea16010ba865807b6ff2ac1dbfecaa061971d2c1076fec87090767b21a81001b41fa1969d2c1dbeca8a0436e19601001b0032e548106ddcbe76b04037254810fdc958041ac32d90a01060d9ea76a046eba730907fa9cc2410cba7480772ffaac1001cd92e9ce810cba8680772e9c2410124c1d5d7967c1800008730504c861c2c1421870b04261cca010ba8328042ea10a01a732109071cc84241d732109079cc8424100a843106a131cec1a84d73b06a139cec161a242590ca01b96c74b06e5b5d2c10640652cc06637b72e9e41365b2e9281d9eba8a07fae90e4100b6036590a01b9ca86a06e76a1a81d9ea86a04372e560100db9520400000fc10fed958040649873a072a1cc241ea87309061ce8c2c1b9dca8a07727aa2c1edca3090437259601964ca3b0400dca74804372a1a01eca7309061929cec102e771da81b9dca6a07b71cc241a64c73b040b96e74b065ae9d2810feb95807fae9c241 0x1245e037254a01123c96e74b054a61c68116c0fec958041ab65b9d2c100feca506d7658a81281b41b8016edc9e74b047203b993019c196d7250a81025b29d2810ac16c0b64208045a401d08041a86e74b07aa3dd2c100a72050439917ed729ca81b5ca73a05b2d94a1c6c1432710b04021c414102a10c8641432871b050ca1c2c196ca84a0402a1c4c10b53208044eca00b5434044e2d729d281fea8719050dcfea9a0400690740c54328041d6db2a1281fedca7907b729c641b9fed8a0610a9c6c1843a71b04261082010543108054990c6810b52108044fe742090544c3f72d60140e02a5b9d2c1dc5e74b0480fedb58076e7aa2c1db6e74b07faa10e410fdb658076ffaa681000372d401b5d842a06d7210a81d84e73b07b7210e41fe7310906e7f72281dcafe7b040743210905d9084241a742109071d084241d742109079d084241421730b042610ca01098642804029d914100c764504039d91415c32e596010db9658042e590a01edcb98906a5b1d2c10bd0dcb658042d90ca01b6c874a06db29d281201ec1f41f82802882902a02982fc2f83856dcae73b04c869c2c1843a70b065b28ca81216430a042e588601008edc870904e0b64c2cf6fb2a681) (cond (Nat.blt j 3) 0x7b2108641135a96c84b076ffb268117cfeca879040ca84219072a10c641fca8439047cc48448848c490e0fed85e74b040361d4010fed75807b5d086416019819ee7f6a2810849849c4a04a44a801721242c19c4b2a0b0c6c1d84ec3b04dfec3109040371cd41dafec7a045ec742190401a1fedc739045aadb71d281b6da74a07f1d08241742c31b07b6bf1ec1edc310906e7b6a281a84dc3b040c743219075d0c8641072a943219044c05c6a5b5d2c10098436042ea18e01170601c32a39d2c1ca8f74b044e0aedcf74b05d6e5b71d281fedc719040321c4c1432c71b058ca1c6c196dc43a042e58ca01003fb6a6010e1da8e74b0470a20a30a10ba00b542406d76a0a81b5dc74a06a0b1c6c1edc71090400a4098320806d76a0e81ca83219040c843219041ec1f3b2a1c641fca871907b721c64107c0ff96dc84a041f03b659601b5dc84a07b7f2a6810ae006bae7b2a2812401d0c041008730004261cc2010b64308042ea0c20100a8731043abb729ce4100588029cc1410987318041c79d0c8641f743219041fb72b9d2c10630ba8438056070071067432a71b0650a9c6c1329871a0657290e81b6ca43a06e7290e8100b93220402d8c9810b621080658a9c6c1 0x46a06e06805ffaa1c42410072bd1302351752202e01fe17600dc98504af44ec4f001d0c841429870a046dea1cc864117c13b17516d1a617b1271b417ab5c873a046840edca87904032a1cc1ca87219040261c901098210805600e87420403add081fe74219044b803fa1d4100feb75072a3f9ec1447887b76e7fa2c1786b97181fc283b2a10e412721a01a11a20ad1a317d00ed8750428c2e83a3b6a10e410a30a40761f400ec875047982a402680670c5e418c1903941a82a061e5b9fec8a041ac1d01c07cc000fedc504d00fed750403fb1d411efb6ed74a05d3b1ce8139d0b706c141749523e005e82a8150c82010064320046c46f02e01b88f402a1914100ba844047ec2e90ca0153fb721e41fedb9890478edb61d2815878ffb6a1e4173f2108641842c31b0403b6a5810a9eb9fc8b07fb70c6410bf0740feb65806a1f70ec196dc73a07f1d0864122b732c10b07b63f1ec1fedc10906dbb61281842dc1b040138ed8421906a5b612c100dca96042849943c0f1af161b6dca4a06db6a1281eda871907b6a1ce41da8ec7b04261c42010fc1fc784d45ec1843f72a6010a0a42c71b0610b1c6c1b5da42a0469b6939cec1dc8fe7b07f9cc8641036e7b22c1134)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x43ae596010fb9658042e594a010b96538042e590e0127700dba9405d94c864100a964506a59086412750dcb758042e54ca01cb7421905dca7421907a9d08641fa7421904029d0d41a74321905d0a8c6c100ca875041a42c09849b0cac8aee7faa28126cedca319049db723a9ec10b4276284b7b73e9ec11fa2261210b286c184ca32a04c34e3cb9401fa742a10b04a843ca1b047e47ebfa8c42411fad84ea3b0489c0103fedca19047c40742ca1b05d328ca81edca10907fa8c8641732a10b0761fa8ec12b701a2674c032a1c4126d00ca703048fcbd19061271272a87c10b04bd8184188a1018c1901945c819819c1e08a41a42987d81b839c3a0aec7a47a87ac3d87b079803b61dc10ec123131343b43b83808f803b21dc12300f3007b45f841e30e70e80e90ea12112f2c30e32260098434043f48b89bc8ec9c4900ac02bc2ec8ec0078182988e83c81e428c3effb61c24100fc875048841f02f81f8ab4294298022b98b643a043dc3e08a09a43e88d49ac313bfedc709044e03fc01261e6eda8709044b069f2a1c42411a51be12612712812912a005f089cb9c89492e5163288bc03aa1d41ea8721907faa1c2411be17cea73219046b49886ec5fed721ca81 0x426194e0126f864a71b042d6d7290e810964108042dc02d4c901841a70b049b4b809d14a61068100d84ef4efced41acddd226640ef0dc8dd450cdb8a3c8feba71904500df0ee4de4abffa9c42411a700aa4990a9898c73f30feb8580403b2e401b86e74b043367377c9ea86a04dcc9e4033e149dc40003fae94106f27606d3b0dcbea8b04e9cd8832e1960186ba74a04032c2a827e23923b23e0db932804000dca8404ee8ee4cf037219601c86e74b0450fec858076ffb228100cb85204ce4c940ecaf74b07fb29c6410dca438048b403a23a00dcb85804df0bf8bfccc6a1bdd2c12783323a7edbfa8b04c84018df8df01c8be8dc4707413bfedca49042e8e93b67f22c12fe1f3edbfc7b065b6dd28100b36cb96ca4b04684031d08c1edc421906e5b712c1374376d9eca8a07b290864100eca430403b29dc15403a9d10100db432e54a0132200edcb50402614881edb964904bb8da8db0d88e3a336000eba750432ea1601eb742190450e137f24e8432e90e0185a432a07aebdd2c11ec036ebf9ec1c9dba8a04db0be49dcbfe7b040377a85e74b04de0d9ccdcda4cd4058029d08c10a2dcbea7b07ae90864136336596cb74a04cc1d0ae86c1edcba1904027927a) (cond (Nat.blt j 7) 0x1549873a0729cc86411fa0b5432804181b1b0069439871a042ea50a01369283fb5da01ed7321906a535cec12aeda8e76b044ec7320907b71cca411e62af23a36b010cceb5da84a04ed8da40edcf76b0486e53718e811bb71cc64117fa86c73b058c71c2c1098631804040626d03b67ea2c12b2a8fc76a06a531cec11003e5371ce81265fc73219040007310304d3300986328040190c4c1ca86319040edc7409048d87aaa371da811ad16923e221daec76a06d76992813300af23a2a196da73a065369ce8126c0ed9428058c9c42c1429871a045a0000654330426190e010ec5c5d0032ea00100cba82045cc3f4032e1dc100dcba5043d43d0ff071761772a41793f04373f1b96ec4b0489829c5f82a3fb1086410a8d9fec8a04df83f659601dbfec7a0428000cfa90c0fad0bc6d42890c428faebf1ec10a33ee3793f626e3f807d07e008ac9f4df0df4fa4df8dfcd3a222e7721a813773783f408e8cfd8dfc8c49a49f8b84010b809f437210e0122eec8f74b04df40264fec871904dec0dc8e74b0498c032a10c12b9276001bcef832590e010d96438043947fc9c09c4ca4cacd901a4d00dcb90040372e5c13efdb9e76b04f88d909bcbb45d4ddcd98b800372d481 0x1ebfda6a040478fedba7904d84906e36b46efca730907f2990e414aadbeca6a0436d90a01010ac6cc6d02e5942011b406aca86439051bca184fca8739041d2a1f1cec106e2ef42806632233d33b00da12a81d53989bd09c190cdcc8c898c882c82f8f84c9c2d32a58c64133b33927e14a80a88027e00c743504bbc7f49e4594cde59370ec142306906006e2224a60710ae26b3bd0ba27d0b032327f963dc1b0403b7142c4b98bb08f8980ac8f8c44214e006c3d03bd2e3b5d872a0761fb0ec10018019136d10692b532006c2a306e07800fe5194700c873306d931cec10694ba00b9646049881a8fe8199732932b1f92c2c4bf0be89fea5b1cec10720dca9480401003b29d41eca873904d4780060722b733569949cc6c1657310a07b721ce413f13ad2bea9dc86a04e2b02f23ff2763b22f502a771da812f0287b49cc01d0404118fb53008642305909c42c158a882d50820146d064ec7321904eac8989e804a71933f7654731b04ea42d5042012ec0190a1c6c13673e43a0ca9643904b9cfc8ba4e9403bc0098640042ea19201c764219075d908641e76421907dd908641642731b0402e5910100ca865072a39dac1ca8f76b072a1cc6410b943280729908641437))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x13f00f35a34f300594de8cb8e8003721d41ca8ec7b04517b56b078c8643190721950e413384ee46b0feda6804df41f004ed4ee0db9528055a584f50096522055a8a4ea096420805588010c808141591d970cac1ea8fc7b07fb0c82411b2a64ec3b04bf76ffa9a81b64ec3b041e400e60ea0e1243bca8d49c3c83ccbb25ae9ce8113a0d9632804047b0e20e30e50e60e70ea00ca863043af7239dac13b95220ed0ee2e70ef12927e137452f52f94e836e50a0153b53114d8cbdee7b1da81d9ec76a055c403659101161246012f12f9387b23ddac117fb1cc2411f6ebb1ec11652e9ce8101482e531cec14f90d943280767b1d281d9ec84a07fb1c42412fb005954f50c43b4ddce8d3e8be93d002af2bb3233d1a02bc2c02cc2d02d82e03a82e42ed3c42f32dcc86412b50f726c1251d2bd2c52cd2ac036e58c153aed9f76b043a4dcc4843a990b1c6c10f6b9dc64a058cb1c6c10b40e5003dcb814d52952b46a436ea12010dba64806136dce812fbbafc76a043b610a01edfba8a0405d29402ea19010dba86804d47c46eb9d876a053d4497219086414a4864c43b051e0ad0c9bfb710e412b5da8fc7b04aba197712c1b9ed86a06d9370ec1a64dc3b054a83ad90a01 0x15975745a926dfeca739049bfb2190e4103b28c8241864ca3b06e1f28ec157f0db8748047dbfea8a04bf805ec5a223d5a52c02e1ccc1edcb739061b2dd281579261c87ea3b04a38be61f2e8e815a6003721d20156395c874a057915f48d773faa2810cb876807b6e1ce4119d968cac1865a32b055e95ccae7ae190e41231228feba739040eba320904bb2192e8ec1b87ea3b0767ae1a81015c94d881ff5b756d57657002a1cc424137b29cc641eba7319056f56caa190c6414b2a765439055b14c032e9da01fea7319056bd5955b95a00a764219044dc4e44c2a190864147d56e5a95ac562262edcba09049d879d6b16b85873ba1b07aa1cc6410cb8748047e4013b335121c6e82c12f20cb8738047d801751a14a4177963ba1b043258ca010674fe53d53b1e900bd468c690bd8a80bdc694698be16853a8be42f32e590e410790660bd52b0a80a90eba8680514e152d4148d49168003b6e9415a10c4a84844bd1bcb8c6c159c4cbb6e9c64152d13232b06117a062013fd5e3b6990e4106652b00dca66046b037190a01367183acdd3b2990e415610f60e40b2dbfca6a076ffb1a812f4c64e73b04da80521d9eca6a07fb21ce410695a93f900c731504017e0e63e7) (cond (Nat.blt j 11) 0x1274fca710904067e2b1115c15f462b2b5ca64a040219d99d18acab59f17cb72b9dac156d95ca64a0590a9c6c1003897a80259090112966a0962108044a4400edc95059bd9b5890a999d42a59a59f93c25729d28136536936d36c27907c0198c03b661412f8d9eb76a07b6190e4100edca704c841853b58bc7ebadcc8241864b73b057982b579c3a8c2d9d82cd93ae695901a4d99d9328ec107400dc866049c03f721a0112c5f10e95e61bfec8fa7b05932dce81dcbfa7b0569c6a85e0036dd9010e8dbfea7a07193a8ec13640085fc6375f563a18e918c57ed7d0a5f12cc34036e00c8762040321d9015b507464c873a058d83f2e56010bd00dc76404800a8767057d57b8032e9cc137c5f35eccbda86a057a32ff69a81da8fe7b07f9d9524101863f07c63727e00a731304ddbe9cc824152b5e406a00cb8660773fa9e81eb8fa7b05788cc4f92d93a8ec10002a1ccc13f1070427310a04b3d8b835a20616242b95bd2ba00fdcb5042f4d005e0857f386762a31b0618a8c6c157f0dc86280436e18a014a22cc6272795a303b28c424134e5ac22a3d55a140c9402b0402d405bc5f75f9c9da86a057e56bffaa1ce415b15b703aa190e41620445b0b573cb86439044 0x652e98e81015cc4e93c13a8be93c4d90f0ad94ca73a05a1ef6f26575f860006e06406f1035714e82f8eba71090478858dd0050a26b706e6005e82f51e06dac1a6b64725d3ad7d028403d19019c0372e1c10fdc85804419e5dacd1bd43b6c8fe76a057c0b0fc842804037007536b2e22ee5f12e32e4ec863190405e00a02ed1b80dc942804400ecb8704cdce4db9091bed9eb84a0478001b95a4c9ea84a041bd79daa41d0984cb73a052f8eac033f53f5e32e60791b13c32e19201db8e76b04a67f4ba4614bb2456bd84ba73a046d832e10a011b85e1d9ea84a0400cba8480475beebaf76b04188caae139cec10083a267d37800df98e76eb9dac12432e992011dac86b0000cba8404cabb72e1e41ea8f76b0652e1ce816750c94328059b803259101630017e98c18cb2e79dac1b84c73b05d6362840dc864806e72192815261782ad005d85f0c3403aa194137a9908641ea84219059f98352836ff2a281cafe76a04014c57964a985c6e72a1281b9ca64a0568fb2bddac11cc8004722a15752763231cbfc5005c43fb2d601b5ca84a0460b50db86480436e10a01b86c73b055ec9c3b29c424127a0003fb284100fea75051bf2139cec1c86e73b0437210a01269574)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10a394ca63a0403f31206ae2f51e22f62f82f92fa0fc7673fd74ddc036e5841268239d9fca8a05b88036d950122423f0db542804476a6e86e92bb00eca7307f29cc6411647312fc2e64f60b60003b72c416adedcb54905bec032e1401112aea3adda811bb0b70ad72c2f70b84ad513c4206206c59bf109029c2a150a936173a4af227360228011dc1b4076bd9fea8a04ec5db1be45fc1e870a00cba958046c06b403ae9cc13f713a954a73b06569cca81353a8247106701a4910e54d8e007311b04251b17232ee732ba1b0539c50fcedcb71907e9cc864100b87130489ccd08025b2dce8194cb73a047e0198cc0cc46b800eb1fd6ed42c084b86a86805fc691cf068c3a1ac5badcc9bc406fa2e5eb73219051e8ab92f8b98c16c4656ae16d7303e636c182901e829436e93f16ac0740750cb9428041d4cb5c991ec7cccb06b80dcfba8a041c1bb12a01ceebf9da8101cd4df1cddb901965b29ce811680650b14ff082ec1a5c8419850672fc2c03712fa326096310804bebae18c64186ba73a04dc0db000737250ecb95805ae8ee8032615c133f3a1329ce8125cb0dcdaedc7470730ac86ca73a04bccbf8216b2405f15fd632a71b04bf5f747a3b72e9a411f2 0x100fa875055dcdfd3ed3e5ccb286c1642ca1b06d77192816ee23fb7282413af4e8218f8ecd68cf858acf8cf8a1c7282c10001d8c8417ab62822efa8731904a18cfad5328ec13fd6e8edcfa8b053ac3721da01873ca1b040642730b05098c4281873a10b0434e900db9ae0eae58f286c14e36bf6b3b5d864a0763a9da8101bd1be859c780599cc9ec5ccc5a0753b223224206d1dbee56816b34b6174b9fca8a050fca310905cd491e22ebdbec86a04043441bd1ee006f41611607ab72d1621fd1fefa76549046b5ab52c32e8c424129cc0997b6fddac12652e500db860047aed9328ec1fca321907b7f2a28173300ed86405936e8e810ed64280407ac7b7edca43905d97292c101985eb51f928404e64794e97681f71a832b2f36e56a1660ea96439057a1ea99d19c9a88047917928329cca01b9ca74a04cbdb84cb54a4cc4c94c982859bd9fcee1a8da9003aa1cc115bdb727fa2c14f556e0cc80bf19b93959bcddaa5b9cec11f700384766d36918dd0cbd38cdd407a20a906d3745bc4e2373017e59c05c65929cec16655fb3286ba3213722f732a2fe2ff12532632c2fb123121943a71b059dcec19cdaa59eda9d9f2a539cec1a86e73b043942ed99cce3a98c4241) (cond (Nat.blt j 15) 0x402e6154100b985704000033c10087545042ea5960100b965005d950864100742110402e1d40100b76530426150a010b9542805dad0cdd90c86417722b36dd060cd2d5df14a5cca765490559d4ad90e5060bd6e5cb1795f90183b0dca848052a5ed5ed8322d23e7e445f972e1cc64123c3bc77001ad9fe0f8cca4f916f4186176f3b73ba0a52fd48e5fd42d2f8250872d8c864184db63a0421be146a1f806a401b7cba710905edc36e9da01004adc986accb85e612e98e8132e3f732c0023f61771aa1a07bb7ba0003f29d414ad07f86db73a043b61960101bcd285ed436e1da011a2cb8710904fc4ff43e4fcb2e18c64102e5b1cec1fec731904facdb52912ae5b6dce8167401cfc18230a66f401fedd802b1cf400dcba8805fdd1e5d813b47993bc02e9d1815a8114f7a9d952414ef77407b73a4e43a70771f10790fb3a9fedc989056881fc07fd7ff06506026737f0dca76805dc5cdd380dfdbed3c8e9062642093751558c8f92458e1736f093f9459501be5bb6d761d281ed873190407b73a20b857c3a4194813f872096f6293c503b84599cb5ac3eb634007a41c43cc390e84912063357b3eb3eafa87109049388a001e023d4ecdcea76a04853b0b437e 0x100000003c1000001f04000017c1000007f04000023c100000af0400002fc100000df04261d8a01098763804261d92010987658040261d9010ba8768042e61da010c98768043661da01007654104000013c1098740804261d0601098742804261d0e010098744059661d281))))

theorem ok : empty (outer blk 16 700 17 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 16 700 17 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2221, v3294]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1435]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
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

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1175 original clauses, 171
learned clauses, 6156 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [N Q R S], [P K M O], [N G L O,N B D F], [N G L O], [P F G L]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D F, .m1T A B D F, .m1T A B E J, .m1F A B F J, .m3F A B J K, .m1F A B J M, .m3F A B J M, .m3F A B J O,
  .m1F A B J Q, .m3F A B J Q, .m1T A D E F, .m3T A D E F, .m3T A D E G, .m1F A D F I, .m2F A E J M, .m3F A E J M,
  .m2F A E J Q, .m3F A E J Q, .m3F A J K M, .m3F A J M Q, .m1F B D E F, .m3F B D E F, .m3F B D E G, .m1F B D E I,
  .m3F B D E I, .m1F B D E J, .m2F B D F G, .m1F B D F J, .m1F B D G I, .m1F B D K M, .m1F B E I J, .m1F B E J M
]
private def sp1 : List (OrigSpec) := [
  .m3F B E J M, .m3F B E J O, .m3F B F G I, .m3T B F G L, .m2T B F J K, .m3F B J K M, .m3F B J M O, .m3F B J M Q,
  .m1T D E F G, .m1F D E F J, .m2T D E F L, .m3T D E F L, .m2T D E G L, .m3T D E G L, .m1F D E I J, .m3F D E J M,
  .m1T D E K L, .m3T D E K L, .m2F D F G I, .m3F D F G I, .m2T D F G L, .m3T D F G L, .m2T D F I L, .m3T D F K L,
  .m2T D G I K, .m3T D G I K, .m2T D I J L, .m1F D I J M, .m1F D I K M, .m1F D I L M, .m2T D J K L, .m3T D J K L
]
private def sp2 : List (OrigSpec) := [
  .m3F D J L M, .m3F D J M Q, .m2F E F G I, .m2T E F G L, .m3T E F G L, .m1F E F G Q, .m2T E F I L, .m2F E F J M,
  .m3T E F K L, .m1F E G I K, .m2T E G I K, .m3T E G I K, .m2F E G K Q, .m2F E G L Q, .m2F E I K M, .m3F E I K M,
  .m3F E I K S, .m2F E I M Q, .m3F E I M Q, .m2F E I M S, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m3F E J K M,
  .m3F E J K O, .m1F E J L M, .m3F E J L M, .m1T E J M O, .m1T E J M Q, .m3F E J M Q, .m3T E J M Q, .m3F E J M S
]
private def sp3 : List (OrigSpec) := [
  .m3F E J O Q, .m3F E J Q R, .m3T E J Q R, .m3F E J Q S, .m3T E L O Q, .m3F E M O Q, .m3F E M Q R, .m2F F G I K,
  .m3F F G I K, .m1F F G I L, .m1F F G I M, .m2F F G J M, .m2T F G K O, .m3T F G O Q, .m2T F G O R, .m3T F G O R,
  .m1F F I K M, .m2F F I K M, .m3F F I K M, .m2T F I O Q, .m2T F J K L, .m3T F J K L, .m2T F J K M, .m1T F J M O,
  .m1T F K L Q, .m2T F K M Q, .m3T F L M Q, .m1T F L O Q, .m1T F L O R, .m3T F L O R, .m1T F L Q R, .m3T F L Q R
]
private def sp4 : List (OrigSpec) := [
  .m2T G I J K, .m3T G I J K, .m1F G I J M, .m1T G I J M, .m1F G I J O, .m3F G I J O, .m2T G I K L, .m1F G I K M,
  .m1T G I K M, .m1F G I K O, .m1T G I K O, .m2T G I K O, .m3F G I K O, .m2T G I L O, .m3T G I L O, .m2T G I L Q,
  .m2T G I L R, .m3T G I M O, .m1T G I M Q, .m2T G I M R, .m2T G I O R, .m2T G I Q R, .m3T G I Q R, .m1T G I Q S,
  .m3T G I Q S, .m2T G I R S, .m2T G J K L, .m3T G J K L, .m2F G J K M, .m2T G J M O, .m1F G K L O, .m2T G K M O
]
private def sp5 : List (OrigSpec) := [
  .m3T G K M O, .m1T G K M R, .m3T G K M S, .m3T G K O R, .m2T G K R S, .m2F G M Q R, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m2T I J M O, .m2T I J M Q, .m2T I J M S, .m2T I J M T, .m3F I J S T, .m2T I K M O, .m3T I K M O,
  .m1F I K M Q, .m2F I K M Q, .m2T I K M Q, .m3F I K M Q, .m1F I K M R, .m2F I K M S, .m2T I K M S, .m3F I K M S,
  .m2F I K O Q, .m2T I K O Q, .m3F I K O Q, .m2F I K O S, .m2F I K Q S, .m2F I L M R, .m1F I M O Q, .m2F I M O Q
]
private def sp6 : List (OrigSpec) := [
  .m3F I M O Q, .m3F I M O R, .m2F I M O S, .m3F I M O S, .m3F I M Q R, .m1T I M Q S, .m2F I M Q T, .m3F I M Q T,
  .m3T I O Q R, .m2F I O Q S, .m2F I O R S, .m2T I O R S, .m2F I Q R S, .m1T J K L T, .m3T J K M O, .m1F J K M Q,
  .m2F J K M Q, .m3F J K M Q, .m2F J K M S, .m3F J K M S, .m1F J K O Q, .m2F J K O S, .m1F J M O Q, .m3F J M O Q,
  .m3F J M O R, .m2F J M Q R, .m2F J M Q T, .m2F J Q S T, .m3F J Q S T, .m2F K L M Q, .m2F K L O Q, .m2F K L R S
]
private def sp7 : List (OrigSpec) := [
  .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m1T K M O S, .m3T K M O S,
  .m2T K M Q R, .m3F K M Q R, .m1T K M Q S, .m3T K M Q S, .m1T K M R S, .m2T K M R S, .m3F K M R S, .m2F K O Q R,
  .m3T K O Q S, .m2F K O R S, .m2F K Q S T, .m3T L M O Q, .m1T L M O R, .m1T L O Q R, .m3T L O Q R, .m1T M O Q R,
  .m2F M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O R S, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M Q R T
]
private def sp8 : List (OrigSpec) := [
  .m3F M Q R T, .m1T M Q S T, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m2T M R S T, .m2F O Q R S, .m3F O Q R S,
  .m2F O Q S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F K, .k5 A B D F L, .k5 A B D G L,
  .k5 A B D I L, .k5 A B D K L, .k5 A B E F L, .k5 A B F G L, .k5 A B F I L, .k5 A B F K L, .k5 A B J K L, .k5 A D E G L,
  .k5 A D E I L, .k5 A D E K L, .k5 A D F G L, .k5 A D F K L, .k5 A D G L R, .k5 A D I K L, .k5 A D J K L, .k5 A E F L R
]
private def sp9 : List (OrigSpec) := [
  .k5 A E F M Q, .k5 A E G L R, .k5 A E J K L, .k5 A F G K L, .k5 A F G O R, .k5 A F G Q R, .k5 A F G R S, .k5 A F I K L,
  .k5 A F J K L, .k5 B D F G L, .k5 B D F K L, .k5 B D G K L, .k5 B D G O R, .k5 B D I K L, .k5 B E F K L, .k5 B E I K L,
  .k5 B E I M Q, .k5 B E J K L, .k5 B F G K L, .k5 B F I K L, .k5 B F I O R, .k5 B F J K L, .k5 B F L O R, .k5 B G I K L,
  .k5 B I J K L, .k5 B J K L Q, .k5 B K M O R, .k5 D E F G K, .k5 D E F G L, .k5 D E F I L, .k5 D E F K L, .k5 D E G I L
]
private def sp10 : List (OrigSpec) := [
  .k5 D E G K L, .k5 D E G L Q, .k5 D E G L R, .k5 D E G O R, .k5 D E G Q R, .k5 D E I K L, .k5 D E I M O, .k5 D E I M Q,
  .k5 D E I M R, .k5 D E I O R, .k5 D E J K L, .k5 D E J M Q, .k5 D E J Q R, .k5 D F G K L, .k5 D F G M O, .k5 D F G M R,
  .k5 D F G O Q, .k5 D F G O R, .k5 D F G Q R, .k5 D F G R S, .k5 D F I K L, .k5 D F I L O, .k5 D F I O R, .k5 D F J K L,
  .k5 D F J M Q, .k5 D F L O Q, .k5 D G I K L, .k5 D G I K M, .k5 D G I M O, .k5 D G I O Q, .k5 D G I O R, .k5 D G I O S
]
private def sp11 : List (OrigSpec) := [
  .k5 D G I Q R, .k5 D G I R S, .k5 D G K O Q, .k5 D G K O R, .k5 D G K Q R, .k5 D G K R S, .k5 D G O Q R, .k5 D I J K L,
  .k5 D I K O R, .k5 D I K Q R, .k5 D I M O R, .k5 D I O Q R, .k5 D J K Q R, .k5 D K M O R, .k5 D K M Q S, .k5 E F I K L,
  .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F J K L, .k5 E F K M O, .k5 E G I K L, .k5 E G I K O,
  .k5 E G I K Q, .k5 E G I K R, .k5 E G I M O, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G I R S, .k5 E G K M O
]
private def sp12 : List (OrigSpec) := [
  .k5 E G K O Q, .k5 E G K O R, .k5 E I J K L, .k5 E I K M O, .k5 E J K O Q, .k5 E J K Q R, .k5 E J M O R, .k5 E J M Q R,
  .k5 E J M R S, .k5 E K M O Q, .k5 E K M O R, .k5 E K M Q R, .k5 E L M O Q, .k5 E L M O R, .k5 F G K M O, .k5 F G K O Q,
  .k5 F G K O R, .k5 F G K Q R, .k5 F G K R S, .k5 F G L Q R, .k5 F G L R S, .k5 F G O Q R, .k5 F G Q R T, .k5 F I J K L,
  .k5 F I K O Q, .k5 F I K O R, .k5 F I K Q R, .k5 F I L Q R, .k5 F J K M O, .k5 F J K O Q, .k5 F J K O R, .k5 F J K O S
]
private def sp13 : List (OrigSpec) := [
  .k5 F J K Q R, .k5 F J K R S, .k5 F J M Q R, .k5 F J M Q S, .k5 F J M Q T, .k5 F J O Q R, .k5 F K M O Q, .k5 F K M O R,
  .k5 F K M O T, .k5 F K M Q R, .k5 F K O Q R, .k5 F K Q S T, .k5 F L M Q R, .k5 F L O Q R, .k5 F L O R S, .k5 F L O R T,
  .k5 F L O S T, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T, .k5 G I J K L, .k5 G I K M O, .k5 G I K O Q, .k5 G I K O R,
  .k5 G I K Q R, .k5 G I K Q T, .k5 G I K R S, .k5 G I L M O, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q R, .k5 G I M Q T
]
private def sp14 : List (OrigSpec) := [
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R T, .k5 G I Q R T, .k5 G I R S T, .k5 G J M O Q, .k5 G J M Q R, .k5 G K M O Q,
  .k5 G K M O R, .k5 G K M Q R, .k5 G K M R S, .k5 G K M R T, .k5 G K M S T, .k5 G K O Q R, .k5 G K O S T, .k5 G K Q R T,
  .k5 G K Q S T, .k5 G K R S T, .k5 G M R S T, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M R,
  .k5 I J K M S, .k5 I J L M O, .k5 I J M O Q, .k5 I J M Q R, .k5 I J M Q T, .k5 I J M S T, .k5 I J O Q R, .k5 I J O S T
]
private def sp15 : List (OrigSpec) := [
  .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M Q R, .k5 I K M Q T, .k5 I K M S T, .k5 I K O Q R, .k5 I M Q S T,
  .k5 I M R S T, .k5 I O R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T,
  .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 L M Q R T, .k5 L M R S T, .k5 L O Q R T, .k5 L O Q S T,
  .k5 L O R S T, .k6 A B D E I J, .k6 A B D E J M, .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E L M
]
private def sp16 : List (OrigSpec) := [
  .k6 A B D E M S, .k6 A B D F I J, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D G I J, .k6 A B D I M O, .k6 A B D J K M,
  .k6 A B E J K M, .k6 A B E J S T, .k6 A B E M O Q, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B F G I J, .k6 A B F I K M, .k6 A B F J M Q,
  .k6 A B J K M Q, .k6 A B J K M S, .k6 A B J K M T, .k6 A B J M O Q, .k6 A B J M O S, .k6 A B J M Q R, .k6 A B J M Q S, .k6 A B J M Q T,
  .k6 A B J M R S, .k6 A B J M S T, .k6 A B J O S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B K Q R S, .k6 A B M O R S, .k6 A B M Q R S
]
private def sp17 : List (OrigSpec) := [
  .k6 A B O Q R S, .k6 A B Q R S T, .k6 A D E I K M, .k6 A D E I M Q, .k6 A D E I M S, .k6 A D E I O S, .k6 A D E I Q T, .k6 A D E J M O,
  .k6 A D E J M Q, .k6 A D E J O S, .k6 A D E J Q S, .k6 A D E J Q T, .k6 A D E J S T, .k6 A D F G I J, .k6 A D F J M O, .k6 A D F J M Q,
  .k6 A D F J M S, .k6 A D I M O Q, .k6 A D I M Q S, .k6 A D J Q R S, .k6 A E F G I J, .k6 A E J K M Q, .k6 A E J K M R, .k6 A E J K M S,
  .k6 A E J K M T, .k6 A E J K O Q, .k6 A E J M O Q, .k6 A E J M O S, .k6 A E J M Q R, .k6 A E J M Q S, .k6 A E J M Q T, .k6 A E J M S T
]
private def sp18 : List (OrigSpec) := [
  .k6 A E J O Q R, .k6 A E J Q R S, .k6 A E M O R S, .k6 A E Q R S T, .k6 A F G I J M, .k6 A F G I J Q, .k6 A F J M O Q, .k6 A J M O R S,
  .k6 A J M Q R S, .k6 A J O Q R S, .k6 A J Q R S T, .k6 A M O Q R S, .k6 A M Q R S T, .k6 B D E F G I, .k6 B D E F I J, .k6 B D E F J M,
  .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T, .k6 B D E F K M, .k6 B D E G I J, .k6 B D E G K M,
  .k6 B D E I J S, .k6 B D E I M Q, .k6 B D E I M S, .k6 B D E J K M, .k6 B D E J L T, .k6 B D E J M O, .k6 B D E J M Q, .k6 B D E J M S
]
private def sp19 : List (OrigSpec) := [
  .k6 B D E J M T, .k6 B D E J O Q, .k6 B D E J O S, .k6 B D E J Q S, .k6 B D E J Q T, .k6 B D E J R S, .k6 B D E J S T, .k6 B D E K M S,
  .k6 B D E M R S, .k6 B D E M S T, .k6 B D F G I J, .k6 B D F I K M, .k6 B D F J M O, .k6 B D G I K M, .k6 B D G I K Q, .k6 B D G I M S,
  .k6 B D G K M S, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I M O Q, .k6 B D I M O S, .k6 B D I M Q S, .k6 B D I M Q T, .k6 B D J K M S,
  .k6 B D J M Q T, .k6 B E F G I J, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O Q, .k6 B E J K Q S
]
private def sp20 : List (OrigSpec) := [
  .k6 B E J K R S, .k6 B E J M O Q, .k6 B E J M O S, .k6 B E J M Q S, .k6 B E J M Q T, .k6 B E J M S T, .k6 B E M Q R S, .k6 B E O Q R S,
  .k6 B E Q R S T, .k6 B F G I M S, .k6 B F G K M S, .k6 B F K M R T, .k6 B J K M Q S, .k6 B J K M Q T, .k6 B J K M R S, .k6 B J K M R T,
  .k6 B J K M S T, .k6 B J K Q R S, .k6 B J K Q S T, .k6 B J M O R S, .k6 B J M Q R S, .k6 B J O Q R S, .k6 B J Q R S T, .k6 B M O Q R S,
  .k6 B M Q R S T, .k6 D E F G I K, .k6 D E F G I M, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q, .k6 D F G I J S, .k6 D F G I M Q
]
private def sp21 : List (OrigSpec) := [
  .k6 D F G I M S, .k6 D F G I O Q, .k6 D F G I O R, .k6 D F G I O S, .k6 D F G K M S, .k6 D F I Q R S, .k6 D J Q R S T, .k6 D M Q R S T,
  .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K M, .k6 E F G I K O,
  .k6 E F G I K Q, .k6 E F G I M Q, .k6 E F G I M R, .k6 E F G I M S, .k6 E F G I O Q, .k6 E F G I O R, .k6 E F G I O S, .k6 E F G I R S,
  .k6 E F G K M Q, .k6 E F G K M S, .k6 E F G K O S, .k6 E F G Q S T, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K M T, .k6 E F I K O Q
]
private def sp22 : List (OrigSpec) := [
  .k6 E F K Q R S, .k6 E J K M Q S, .k6 E J K M Q T, .k6 E J K M R S, .k6 E J K M S T, .k6 E J K Q R S, .k6 E J M O R S, .k6 E J M Q R S,
  .k6 E J O Q R S, .k6 E J Q R S T, .k6 E M O Q R S, .k6 E M Q R S T, .k6 F G I K M S, .k6 F G I M O S, .k6 F J Q R S T, .k6 G K O Q R S,
  .k6 I M O Q R S, .k6 I M Q R S T, .k6 J K M Q R S, .k6 J K Q R S T, .k6 J M O Q R S, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L Q R S T,
  .j44 A I B D F G, .j44 A I B E D F, .j35 A J B D E F, .j35 A J B D F I, .j35 A J B F G I, .j35 A J E B D F, .j35 A J E B F I, .j35 A J E D F I
]
private def sp23 : List (OrigSpec) := [
  .j35 A K J D E G, .j35 A M B E J K, .j35 A M E D F J, .j35 A M J B D E, .j35 A M J B E K, .j35 A M J B F K, .j35 A M J D E I, .j35 A M J D F I,
  .j35 A M J D I K, .j35 A O J B D E, .j35 A O J D E F, .j35 A O J D E I, .j35 A O M B J K, .j35 A O M D E J, .j35 A O M E G K, .j35 A O M E J K,
  .j35 A Q E B F J, .j35 A Q J B D E, .j35 A Q J D E I, .j35 A Q M B J K, .j35 A Q M B J O, .j35 A Q M E J K, .j35 B J E D F I, .j35 B J E D G I,
  .j35 B J E F G I, .j35 B K F D E G, .j35 B K J D E F, .j35 B K J D E I, .j35 B K J D G I, .j35 B K J F G I, .j44 B L F G D F, .j44 B L J K D E
]
private def sp24 : List (OrigSpec) := [
  .j44 B L J K D F, .j44 B M E I F K, .j35 B M E D F J, .j35 B M J D E F, .j35 B M J D E I, .j35 B M J D E J, .j35 B M J D E K, .j35 B M J D E L,
  .j35 B M J D G I, .j35 B M J D G K, .j35 B M J D I K, .j35 B M J E I K, .j35 B M J E J K, .j35 B M J F I K, .j44 B O E K D G, .j44 B O F I D G,
  .j44 B O F K D G, .j44 B O F K D I, .j44 B O J K D G, .j44 B O J M D G, .j35 B O E E J K, .j35 B O J D G K, .j35 B O J D I M, .j35 B O J E J K,
  .j35 B O M D E J, .j35 B O M D E L, .j35 B O M D I K, .j35 B O M E J K, .j35 B Q E D F J, .j35 B Q E E J M, .j35 B Q J D E F, .j35 B Q J D E K
]
private def sp25 : List (OrigSpec) := [
  .j35 B Q J D E M, .j35 B Q J D I M, .j35 B Q J D I O, .j35 B Q J D K M, .j35 B Q J D M O, .j35 B Q J E J M, .j35 B Q J F K M, .j35 B Q K E I O,
  .j35 B Q M D E J, .j35 B Q M D I K, .j35 B Q M D I O, .j35 B Q M E I O, .j35 B Q M E J K, .j35 B Q O D I M, .j35 B Q O E J K, .j35 B Q O E J M,
  .j35 B R Q D I M, .j35 B R Q E J K, .j44 D I E F F G, .j35 D J E F G I, .j44 D K I J G I, .j44 D M E I F K, .j44 D M E I F L, .j44 D M E I I K,
  .j44 D M E J F L, .j44 D M E J G K, .j35 D M E F G K, .j35 D M I F G I, .j35 D M I F G K, .j35 D M J F G K, .j44 D O E G F L, .j44 D O E I F K
]
private def sp26 : List (OrigSpec) := [
  .j44 D O E I F L, .j44 D O E K F G, .j44 D O E K F L, .j44 D O E M F K, .j44 D O E M G K, .j44 D O G K F L, .j44 D O I K F L, .j44 D O I K G L,
  .j44 D O I M F K, .j44 D O I M F L, .j44 D O I M G L, .j44 D O K M F L, .j44 D Q E M G K, .j44 D Q E M G O, .j44 D Q E O F L, .j44 D Q E O G K,
  .j44 D Q I K F L, .j44 D Q I M F L, .j44 D Q I M G L, .j44 D Q L M F L, .j35 D Q J F G K, .j35 D Q J G K M, .j35 D Q M F G I, .j44 D R E I F L,
  .j44 D R E Q G K, .j44 D R I K F L, .j44 D R I K G L, .j44 D R I M F L, .j44 D R I O F L, .j44 D R J M F L, .j44 D R M O F L, .j35 E K J F G I
]
private def sp27 : List (OrigSpec) := [
  .j35 E M I F G K, .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F I K, .j44 E O F M G I, .j44 E O F M G K, .j44 E O I K F G, .j44 E O I M F G,
  .j44 E O I M F K, .j44 E O I M F L, .j44 E O I M G L, .j44 E O J K F G, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J M F G, .j44 E O J M F K,
  .j44 E O J M F L, .j44 E O J M G K, .j44 E O J M G L, .j44 E O J M I K, .j44 E O K M F G, .j35 E O J F G I, .j35 E O J F G K, .j35 E O J F I K,
  .j35 E O M F G I, .j35 E O M F G K, .j35 E O M F I K, .j44 E Q F K G O, .j44 E Q F M G K, .j44 E Q F M G O, .j44 E Q F O G K, .j44 E Q I M F G
]
private def sp28 : List (OrigSpec) := [
  .j44 E Q I M G O, .j44 E Q I O F L, .j44 E Q J M F G, .j44 E Q J M F L, .j44 E Q J M G K, .j44 E Q J M G L, .j44 E Q J M G O, .j44 E Q J M I K,
  .j44 E Q J O F G, .j44 E Q J O F L, .j44 E Q J O G K, .j44 E Q J O G L, .j44 E Q K M G O, .j35 E Q I F G M, .j35 E Q J F G I, .j35 E Q J F G K,
  .j35 E Q J F G M, .j35 E Q J F K M, .j35 E Q J G K M, .j35 E Q J G K O, .j35 E Q J G L O, .j35 E Q J I K M, .j35 E Q J I K O, .j35 E Q J I M O,
  .j35 E Q M F G I, .j35 E Q M F G K, .j35 E Q M F I K, .j35 E Q M F I O, .j35 E Q O F I K, .j44 E R F Q G I, .j44 E R F Q G K, .j44 E R I M G K
]
private def sp29 : List (OrigSpec) := [
  .j44 E R I Q F G, .j44 E R I Q G K, .j44 E R J K F G, .j44 E R J M F G, .j44 E R J M I K, .j44 E R J O G K, .j44 E R J Q F G, .j44 E R J Q F L,
  .j44 E R J Q G K, .j44 E R J Q G L, .j44 E R J Q I K, .j44 E R J Q I O, .j35 E R J F G I, .j35 E R J F G M, .j35 E R J F M O, .j35 E R J G K M,
  .j35 E R Q F G I, .j35 E R Q F I K, .j35 E R Q J M O, .j44 E S J Q I R, .j35 E S J F G M, .j35 E S J F K M, .j35 E S J F K O, .j35 E S J G K M,
  .j35 E S J G K O, .j35 E S J G K Q, .j35 E S J G O R, .j35 E S J I K M, .j35 E S J I M O, .j35 E S J I M Q, .j35 E S J I M R, .j35 E S J I O Q
]
private def sp30 : List (OrigSpec) := [
  .j35 E S J I O R, .j35 E S J K O R, .j35 E S J M O R, .j35 E S J M Q R, .j35 E S J O Q R, .j35 E S M F Q R, .j35 E S Q J K M, .j35 E T J I K M,
  .j35 E T J I M Q, .j35 E T J I M S, .j35 E T J Q R S, .j44 F L J K G I, .j44 F M J K G I, .j35 F M J G I J, .j35 F M J G I K, .j44 F O J K G I,
  .j44 F O J M G I, .j44 F O J M G K, .j44 F O J M I K, .j44 F O K M G I, .j35 F O J G I K, .j44 F Q I M G O, .j44 F Q J K G I, .j44 F Q J M G I,
  .j44 F Q J M I K, .j44 F Q J M I O, .j44 F Q J M L O, .j44 F Q J O I K, .j35 F Q J G I K, .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G K M
]
private def sp31 : List (OrigSpec) := [
  .j35 F Q J G K O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I M O, .j44 F R J K G I, .j44 F R J Q G I, .j44 F R J Q I K, .j35 F R J G I M,
  .j35 F R J G I O, .j35 F R J I K M, .j35 F S J G I J, .j35 F S J G I M, .j35 F S J G I Q, .j35 F S J I K M, .j35 F S J I K Q, .j35 F S J I M O,
  .j35 F S J I M Q, .j35 F S J I M R, .j35 F S J I O Q, .j35 F S J K M Q, .j35 F S J K M R, .j35 F S J K O R, .j35 F S J K Q R, .j35 F S J M O R,
  .j35 F S J M Q R, .j35 F S J O Q R, .j35 F T J G I J, .j35 F T J I K M, .j35 F T J I K S, .j35 F T J I M Q, .j35 F T J I M R, .j35 F T J I M S
]
private def sp32 : List (OrigSpec) := [
  .j35 F T J K M Q, .j35 F T J K M R, .j35 F T J K M S, .j35 F T J M Q S, .j35 F T J Q R S, .j44 G Q I K K M, .j44 G Q I K L O, .j44 G Q I M L O,
  .j44 G Q J M L O, .j44 G Q K M L O, .j44 G R I K K L, .j44 G R I K L O, .j44 G R I M L O, .j44 G R I M O Q, .j44 G R I Q L O, .j44 G R J M L O,
  .j44 G R K M L O, .j44 G R K M O Q, .j44 G R K Q L O, .j44 G S I K K M, .j44 G S I K O R, .j44 G S I M L R, .j44 G S I M O Q, .j44 G S I M O R,
  .j44 G S I O L R, .j44 G S I Q L R, .j44 G S K M I J, .j44 G S K M L R, .j44 G S K M M Q, .j44 G S K M O R, .j44 G S K M Q R, .j44 G S K O L R
]
private def sp33 : List (OrigSpec) := [
  .j44 G S K O Q R, .j44 G S K Q L O, .j44 G S M Q O R, .j44 G T K M Q R, .j44 G T K M R S, .j44 G T M Q R S, .j44 G T M S Q R, .j44 I Q J M K O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J Q K M, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L O,
  .j44 I R M Q L O, .j44 I S J K K O, .j44 I S J K O R, .j44 I S J M K O, .j44 I S J M K R, .j44 I S J M L Q, .j44 I S J M O Q, .j44 I S J M O R,
  .j44 I S J M Q R, .j44 I S J O M O, .j44 I S J O M R, .j44 I S J Q K M, .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S K M O Q
]
private def sp34 : List (OrigSpec) := [
  .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q O R, .j44 I S M Q O R, .j35 I S J K M Q, .j35 I S J K M R, .j35 I S J K O Q, .j35 I S J K O R,
  .j35 I S J K Q R, .j35 I S J L Q R, .j35 I S J M O Q, .j35 I S J M O R, .j35 I S J M Q R, .j35 I S J O Q R, .j44 I T J K M Q, .j44 I T J M K M,
  .j44 I T J M O Q, .j44 I T J M O S, .j44 I T J M Q S, .j44 I T J M R S, .j44 I T J Q K M, .j44 I T J Q M O, .j44 I T J Q M Q, .j44 I T J S K M,
  .j44 I T J S M O, .j44 I T J S M Q, .j44 I T J S M R, .j44 I T J S O R, .j44 I T J S Q R, .j44 I T J S Q S, .j44 I T M Q R S, .j44 I T M S Q R
]
private def sp35 : List (OrigSpec) := [
  .j44 I T M S R S, .j35 I T J K M Q, .j35 I T J K M R, .j35 I T J K M S, .j35 I T J K Q S, .j35 I T J K R S, .j35 I T J L M Q, .j35 I T J L M R,
  .j35 I T J M O Q, .j35 I T J M O S, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O R S, .j35 I T J Q R S, .j35 J S M K O R,
  .j35 J S M O Q R, .j35 J S O M Q R, .j35 J S Q K O R, .j35 J S Q M O R, .j35 J S Q M Q R, .j44 J T M Q Q R, .j35 J T M Q R S, .j35 J T Q K R S,
  .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T S K M S, .j35 J T S K Q R, .j35 J T S M O R, .j35 J T S M Q R, .j35 J T S O Q R, .j44 K R M O L Q
]
private def sp36 : List (OrigSpec) := [
  .j44 K R M Q L O, .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S O Q L R, .j35 K S M L O R, .j35 K S M L Q R,
  .j35 K S M M Q R, .j35 K S M O Q R, .j44 K T M O Q R, .j44 K T M O R S, .j44 K T M Q O R, .j44 K T M Q R S, .j44 K T M S Q R, .j44 K T O Q R S,
  .j44 K T O S Q R, .j44 K T Q S O R, .j35 K T M L R S, .j35 K T M Q R S, .j44 M T Q S O R, .j35 M T Q O R S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I J T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k B Q E,k B K E,k D O Q,k F A L,k B F O,k D I E]), ([P K M S,P M S T,P D E F],[k A A B,k A A J,k A A K,k A A O,k B K E,k B M O,k D I E,k D L T,k F B B,k E A L,k B K F]),
  ([P R S T,P M Q R,P F I K,P B D G,N B J K,N F J M,N F J T],[k A A G,k A A M,k A A O,k F M I,k D S G,k F J R,k E S I,k E S J,k B I T,k E A O,k B Q F,k B Q J,k F A M,k F M D]), ([N I K Q,P K O R,P M S T,P B D G,N J M O,N B J K,N O Q R,N E F K,N G I K,N R S T,N F J T,P F I K,N F J S,N L Q R,P Q S T],[k A A A,k A A B,k A A J,k A A M,k A A R,k B K J,k B Q J,k B Q K,k B D G,k B Q E,k F B G,k F A G,k B A B,k D I G,k B A F,k F A O,k D A J,k F D E,k B G D,k E K M,k B J G,k E D B,k E D D,k F J S,k D D K]),
  ([N G I K,P M Q R,N I M R,N J M O,P D E F,P Q S T,N O Q R,P M S T,N B J K,N E F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k B A K,k F M J,k A O I,k B D G,k B F K,k B M I,k B Q E,k A D F,k A A D,k B K E,k A R A,k A O G,k F L I,k D G R,k E A T,k D G S,k D I D,k D I E,k B I L,k B K G,k B J S,k B K B,k A F E,k F A J,k D I G,k E S B,k F A S,k B B S,k B Q I,k F M K,k F M L,k E S J,k D D F,k E B D,k E B J,k E D D,k F B O,k B J G,k D A J,k E K Q,k F D I,k B G D]), ([P M Q R,N B J K,N K M R,N G I O,N I M R,N J M O,P D E F,P Q S T,N O Q R,P M S T,N E F K],[k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k F M J,k F M M,k A D F,k A A D,k B K E,k A L Q,k A J J,k E A T,k D G S,k D I E,k A J I,k A F E,k E R R,k B B S,k F E R,k E A O,k F M K,k B I R,k D A J,k F F T]),
  ([N B J K,N E F K,N G I O,N J M O,P D E F,P Q S T,N O Q R,P M Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k B B B,k A O I,k B D G,k B M I,k A D F,k A A D,k B K E,k B B K,k B K F,k A O G,k D G R,k E A T,k D G S,k D I E,k B A S,k B J S,k A F E,k F A T,k F B A,k A J T,k B B S,k F A Q,k F A R,k F M O,k B O B,k B Q R,k B T D,k D D I,k E R R,k E B J,k B I L]), ([N G I K,N R S T,N G J M,P I O Q,P B J M,P M S T,P M R S,P M Q T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k A O I,k B M I,k B Q E,k A D F,k D G Q,k B K E,k B Q F,k A O G,k D G R,k A G E,k D G S,k B K G,k B J S,k A G D,k E R Q,k D I G,k D J M,k B D I,k D S L,k D D I,k D D J,k D D K,k E S K,k F B S,k B I G,k D A J,k F F I]),
  ([N R S T,P B J M,P I O Q,N K M R,N K M Q,N G J M,P M S T,P M Q T,P D E F,N L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A S,k D A B,k F M J,k B M I,k B K E,k A J K,k F M R,k D G R,k D G S,k B J T,k E R R,k B T D,k F E R,k D M E,k D A J,k E S K,k F F T,k B K D]), ([P M Q R,P R S T,P B J K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k B Q E,k D G Q,k B I I,k B K E,k D G O,k D S G,k B M O,k F J R,k A G E,k A E K,k D G S,k A G D,k D I M,k E S I,k B K Q,k D I G,k B D I,k D S L,k D D B,k E A D,k F M D,k B L F]),
  ([N E F K,P M Q T,P D E F,N G I O,N J M O,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k B B B,k B R A,k F M Q,k A O I,k B Q E,k A A F,k A D F,k D G Q,k B K E,k E R M,k B B K,k B K F,k B M O,k A E E,k A O G,k A L E,k D J L,k A G E,k D G S,k B Q M,k B A S,k A E F,k D L Q,k A M Q,k A G D,k D L M,k F J I,k B G R,k A J M,k F M S,k F M T,k B O B,k B T D,k D D I,k E R R,k D S L,k B K G,k B D I,k D I G]), ([P M Q T,N J M O,N G I O,P D E F,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F M I,k B B B,k B R A,k F O A,k B Q E,k A A F,k A D F,k B K E,k E R M,k B B K,k B M O,k D I F,k E A L,k A L E,k D J L,k D G S,k B Q M,k B A S,k A E F,k D L Q,k A M Q,k D L S,k F J I,k B O K,k B G R,k F M T,k A J M,k F M S]),
  ([N E G I,N G I R,P R S T,N F J Q,N M Q T,N I M O],[k A A G,k B K R,k B K L,k F I R,k E S Q]), ([N K M Q,N I K R,N F J M,N M Q T,P R S T],[k A A G,k B T E,k F L Q,k E R R,k B Q L]),
  ([N J Q R,P R S T,N M Q T,N I M O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B M O,k A O G,k D G R,k D J L,k A G E,k D G S,k D I A,k B J S,k A F F,k A G D,k E T F,k E T G,k A F E,k F O D,k F O E,k B B S,k D I G,k E T A,k B D I,k B Q F,k D S L,k D B T,k E A O,k B I O,k B J A,k E S Q,k F I R]), ([P G I K,N F Q R,N E F Q,N M Q T,P R S T,N F J Q,N B J Q,P F K M,P F G K,N I M O,N M Q R,P B D G,N F J M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A K G,k B O B,k E R R,k E R M,k A E I,k B T D,k A E F,k E E G,k E S S,k E A O,k B K S,k B I O,k E A K,k E S Q,k B F S,k F I R,k E M Q,k B J A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P R S T,N M Q T,N I M O,N M Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F O F,k A O I,k B M I,k B Q E,k A D F,k A A D,k B K E,k E R M,k B B M,k B M O,k D M G,k D R R,k A O G,k D G R,k D J L,k D G S,k D I E,k F K F,k E D R,k A L G,k B J S,k A F F,k F B E,k A E I,k B G Q,k A F E,k A E F,k B B S,k E A L,k B K F,k F O G,k B K G,k B Q F,k D I G,k E T A,k B F T,k B R K,k F L Q,k E M R,k E B K,k B J F]), ([N G I K,N R S T,N M Q S,N M Q R,N F J Q,P F I K,N I K O],[k A A A,k A A B,k A A O,k B Q I,k B S D,k B Q F,k E T A,k F K T,k F L E,k D A J]),
  ([N D G I,N R S T,P I L O,N M Q R,N M Q S,N F J Q,N G I O,N I M O],[k A A G,k B I R,k B I O,k E S Q,k F E T,k F G D,k D A J]), ([N J M O,N G I O,P D E F,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F O B,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B B K,k B M O,k A L Q,k B B E,k A O G,k D G R,k A L F,k D J L,k A G E,k D G S,k D I A,k B A T,k B J S,k A O K,k A F F,k A G D,k B O D,k E S B,k F O I,k A F E,k A R S,k F O J,k F O K,k B B S,k E R R,k E S O,k E A O,k B T D,k D M A,k D M B,k D B T,k F E S,k D S L,k D A J,k B D I,k F G B,k D I G,k B K O]),
  ([P B J K,N I K Q,P I L O,N R S T,P J M O,P M O R,P J K Q],[k A A K,k A A M,k A A O,k D M A,k B M O,k F E S,k A E F,k D A J,k D M D]), ([P G I K,N R S T,P Q S T,N G I O,P D E F,P J M O,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k A L O,k A L A,k A D F,k A A D,k B I I,k B K E,k A L Q,k A O R,k D J L,k D J O,k D I A,k D I B,k D I D,k D I E,k A F F,k E R R,k E S O,k A F E,k B T B,k B B S,k F O M,k E A L,k E A O,k B K F,k B I O,k B I R,k E S Q,k E T I,k B T J,k F A E,k F E R,k D A J,k F F T,k F G D,k F B B,k B B E,k B B B]),
  ([N R S T,N G I O,N O Q R,P D E F,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F O L,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k E R M,k B M O,k B T L,k A J K,k A O G,k D G R,k D J L,k A G E,k D I A,k D I B,k D I D,k D I E,k A S I,k A L G,k B J S,k A F F,k A G D,k A R S,k A F E,k A F G,k F O O,k B B S,k B B T,k B I L,k B K G,k B Q F,k D I G,k A K B,k E T A,k E T K,k B D I,k B F T,k A K A,k E T D,k D A B,k D S L,k F A A,k D D D,k E B D,k E B J,k E B L,k E B Q,k B Q Q,k F B O,k B D E,k D A J,k D G I,k F A I,k D T F,k E J F,k B R Q,k E T B,k B J J,k F A F,k F L E,k E B T,k B B E,k F B D,k B J G,k B B B,k E K Q,k F A S,k B G D,k F D I]), ([N G I K,N M Q R,P J M O,P M O Q,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B Q F,k A O G,k D G R,k D J L,k A G E,k D I A,k D I E,k B I L,k B K G,k B J S,k A F F,k A G D,k D I G,k A K B,k A F E,k B D I,k E T D,k B B S,k D S L,k F O I,k D D D,k F A Q,k E B J,k B Q R]),
  ([N G I O,P Q S T,N O Q R,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F O L,k F O Q,k A D F,k B I I,k B K E,k B M O,k B T L,k D J O,k D I E,k A S I,k D S G,k F O R,k A L O,k E R R,k A O R,k B T D,k F O I,k D L Q,k F A T,k E A L,k B K F]), ([P R S T,N K M Q,P J M O,P M O Q,P D E F,P J M Q],[k A A B,k A A G,k A A K,k A A M,k B E J,k D S G,k D G G,k B T D,k F O R,k E R R]),
  ([P G I K,N R S T,P D E F,P G I O,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k A L A,k A J J,k D M K,k A D F,k A A D,k B K E,k E R M,k E R S,k B M O,k E S D,k A J K,k A G E,k D J L,k D G S,k D G T,k D I A,k D I B,k D I D,k A L R,k A G G,k A F F,k E R R,k E R T,k B O F,k E S E,k E S O,k E S R,k E T J,k A F G,k B L D,k B T B,k A S E,k B T G,k B J M,k B T K,k B B T,k F O M,k E S T,k D G I,k D M D,k F A I,k E A M,k E A Q,k A D B,k E B D,k B D J,k B D D,k E J E,k D T F,k B F S,k E D A,k D S T,k F A F,k B L A]), ([N G I K,P J M O,P D E F,P M O Q,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k A O I,k B Q E,k D M L,k A D F,k A A D,k B K E,k A O G,k A G E,k D J L,k B I L,k B K G,k A G D,k A F F,k D I G,k A F E,k B D I,k B B S,k D S L,k E B J,k D D D]),
  ([P G I O,N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A O I,k B M I,k B K E,k B T L,k E S D,k A O G,k D G R,k D G S,k D I A,k D I E,k B J S,k E R T,k A J T,k A S I,k E T D,k A M A,k F Q B,k F Q A,k D S G,k F O T,k F O I,k F A T]), ([P R S T,N Q S T],[k A A M,k B B L,k B B M]),
  ([N B J K,P G I K,N O Q R,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q D,k E A Q,k A D F,k E A L,k A A D,k B K E,k A L O,k A L Q,k B R A,k F O S,k E A R,k B K F,k D G S,k D I A,k D I D,k D I E,k A O R,k A F E,k E R R,k B B S,k E A O,k B I O,k B I S,k E S Q,k E T M,k B T I,k F A D,k F E K,k D A G,k D A I,k A R K,k F F S,k E T O,k F B B,k B I T,k F I S]), ([P G I M,P B J K,P D E F,N I K M,N O Q R,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k F Q D,k A L D,k B M I,k D M L,k B K E,k E R O,k A J K,k A L Q,k B R A,k F O S,k D G R,k A G E,k D G S,k D I A,k D I B,k D I D,k A E F,k F Q E,k B K A,k A G D,k E S Q,k E T I,k E T M,k B T I,k A Q Q,k B T J,k D L O,k D L R,k B T D,k B T E,k F E K,k D M E,k F M S,k D A G,k E S I,k B T F,k F I S,k D D A,k B K Q,k D S L,k D I G,k B D I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G I K,N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q D,k F Q F,k A L A,k D M K,k A D F,k B K E,k B M O,k A L K,k A L O,k B R A,k F O S,k A G E,k D J L,k D G S,k A M S,k A O R,k A G D,k E R R,k B G R,k A J M,k F Q G,k A L I,k B K L,k D I G,k B D I,k D S L,k D B T,k D D A,k F B K,k F F S,k D A I]), ([P B J M,N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q D,k F Q I,k A O I,k B M I,k B Q E,k D G Q,k B K E,k B R A,k F O S,k B Q F,k A O G,k D G R,k A G E,k D G S,k D I A,k D I B,k D I D,k F Q E,k B K G,k B J S,k A G D,k D I G,k A K B,k E T A,k E T K,k E T Q,k B D I,k A J L,k D A A,k D A B,k D S L,k A J M,k D D G,k B O E,k E S J,k F B J,k F M R,k B Q J,k D A G,k F L R]),
  ([N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q D,k F Q I,k F Q J,k A O I,k B M I,k B Q E,k A D F,k A A D,k B K E,k E R M,k A J K,k B R A,k F O S,k B Q F,k E B D,k A O G,k D G R,k D J L,k D I A,k D I D,k D I E,k A L G,k B I L,k B K G,k B J S,k A F F,k D I G,k A K B,k E B Q,k E T A,k E T Q,k A F E,k A F G,k B F T,k D A A,k B B S,k B B T,k E T T,k E B J,k E B L,k B Q R,k F B I,k F A J,k D A G,k D A I,k E K O,k F A B,k B R T,k E B S,k E T R,k B J G,k B J K,k F D G,k F L R,k F A S]), ([N K Q R,N G I K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k B Q J,k F Q K,k A K T,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k A T S,k A M M,k A O G,k D G R,k D J L,k A G E,k D G S,k D G T,k D I D,k B Q I,k A M L,k B K G,k B J S,k A F F,k A G D,k F A K,k D I G,k E S B,k E S M,k A F E,k B D I,k B F T,k D S E,k D G K,k D M F,k B B S,k B R I,k D T L,k A E G,k E K R,k E B K,k B J E]),
  ([N G I K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q K,k F Q L,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B Q F,k F L B,k A O G,k D G R,k D J L,k A G E,k D G S,k D I D,k B I L,k B K G,k B J S,k A F F,k A G D,k D I G,k A K B,k E T Q,k A F E,k B D I,k E T S,k F L K,k B B S,k D S L,k B Q G,k E S B,k D D E,k D S E,k E B J,k B Q O]), ([P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q K,k F Q M,k B Q E,k A D F,k D G Q,k A A D,k B I I,k B K E,k B M O,k D J L,k A G E,k A E K,k D G S,k D I D,k A F F,k A G D,k D I M,k E R R,k E T L,k A F E,k B T A,k F G Q,k B B S,k D G M,k D S E,k E R T,k B I Q,k B K M,k E A O,k D I G,k B D I,k D S L,k D D A,k D T O,k F L K,k B L E]),
  ([P J K O,P A B J,P G I K,N A M O,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k D T O,k A L A,k B I I,k A R R,k B F O,k E A O,k E I S,k D I M,k D T S,k E F D,k A F F,k B E K,k A F E,k D S Q,k B B S]), ([P A B J,P O Q R,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k A L A,k B I I,k B M O,k B F O,k D O O,k D O R,k E I S,k F G Q,k B T A,k D I M,k D G M,k D R L,k E F D,k E K J,k A F F,k B E K,k B I Q,k A F E,k F Q Q,k B M Q,k F L K,k D D A,k D F I,k E A O,k D S Q,k B B S]),
  ([P O Q R,P G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F Q O,k F Q R,k A L A,k B E J,k B M O,k B F O,k A B D,k D O R,k E I S,k B D D,k B T A,k E A J,k D M I,k D K O,k E D M,k F L K,k B M Q]), ([N A B J,P E J K,N O Q R,N I K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k A O J,k B D G,k B M I,k B Q E,k B E J,k B M O,k A J K,k A B D,k A E F,k A I I,k D I M,k B F Q,k B D D,k E F D,k E A J,k B D L,k A D S,k D K L,k D K M,k D K O,k D K Q,k D K R,k D S M,k B T D,k B T F,k E R S,k B I F,k D L G,k D L F,k B R A,k F E R,k E M M,k B I G,k F F I,k D A J,k D M J,k F M D,k E E O,k B M T]),
  ([P D G I,P B D G,N K M S,P I L O,P I O Q,P G I K],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A S,k F Q O,k D J Q,k D J R,k E A O,k F Q S,k A L A,k B S J,k E F E,k A J K,k B F O,k A O J,k B T F,k A Q K,k E A I,k A E F,k B F Q,k E I S,k A D S,k A I I,k D B J,k D I M,k D K L,k D K M,k D K Q,k F Q T,k D L F,k A E R,k E F D,k B T D,k F E R,k A B E,k A B G,k B D L,k D L G,k D D S,k E M M,k E E O,k B M T,k D D Q,k F M D,k D A J,k F F I,k B G K,k B I G,k E E I,k D S K]), ([N D G I,N G I O,N I K M,N I K Q,N K M S,P E J K,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k F Q O,k B I Q,k B I R,k B I M,k B I O,k B S J,k B F F,k F G A,k A L Q,k B F O,k A Q K,k F F T,k F Q S,k B I T,k D Q A,k F Q T,k E L R,k E M J,k E S G,k D R F,k F E S,k D A J,k D R K,k D R M,k B T D,k D B T,k D R B,k E A Q,k F I R,k B D D,k B J A,k E O T,k E T F,k D G D,k D T T]),
  ([N G I O,N K M S,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k A L O,k F Q S,k A L A,k B S J,k B M I,k B F F,k B I I,k A L Q,k B F O,k A O R,k B R A,k D O J,k D O R,k D O T,k E I S,k B T F,k A I I,k D I M,k F R B,k E F D,k F R A,k A F F,k B E K,k A F E,k A D M,k B B S,k D B A,k D B B,k D B I,k D S Q,k D F F,k D F G,k D F J,k D F S,k B T D,k F E R,k D F O,k E S K,k B I G,k F F I,k D A J,k D G O,k F M D,k E A F,k B J O]), ([N K M S,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F Q S,k F R D,k A L A,k B S J,k B I I,k B F O,k B T L,k E R S,k D O K,k D O R,k D O S,k D Q F,k D Q G,k E I S,k E K F,k E K J,k B S R,k B T B,k B T G,k A I I,k D I M,k A I T,k D F K,k D K R,k F Q T,k E F D,k A B B,k A F F,k B E K,k D B L,k A F E,k D S Q,k E B B,k B B S,k E R T,k E A I,k D R G,k E Q B,k A R M,k B T K,k D B M,k B J A,k D R K,k E D O,k E T F]),
  ([P R S T,P B D F,N D G I,P A B E,P E Q S,N M S T,N I M S],[k A A B,k A A G,k A A K,k A A M,k A A S,k F M I,k F Q O,k F Q E,k F I T,k B I I,k F J R,k B F O,k D B O,k B J A,k B I T,k E D O,k E L R,k E T F,k D R K]), ([P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F Q S,k F R E,k A L A,k A J J,k B I I,k B M O,k B F O,k D R O,k A S D,k D O S,k D Q K,k E I S,k B T B,k A S B,k A O R,k B T G,k A I I,k D F I,k D I M,k D K O,k D R E,k E R G,k F Q T,k E F D,k A B B,k A F F,k B D L,k B E K,k A F E,k D E T,k D S Q,k B B S,k E A I,k B I O,k D Q A,k D Q B,k D Q D,k F R F,k B T J,k D R D,k F B T,k D A J,k D R G,k E R T,k B I R,k F G D,k D R A,k B R K,k F B K,k D R I,k D A G,k E S I,k F I S,k B I T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E J K,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k A O I,k B M I,k B Q E,k B M O,k A J K,k B Q F,k A O G,k D F I,k D I M,k B F Q,k E F D,k D Q Q,k B D L,k B I E,k D S S]), ([N O Q R,P M Q R,P O R S,P D F L,P D E J,P A D E,P I O R,P E F L,P J M O,P O Q S,N L O Q],[k A A O,k F M I,k B A K,k A R J,k B O Q,k D A G,k B T L,k D G I,k F J L,k A S I,k A Q R,k F K Q,k E J K,k D E O,k D T G,k E Q S,k E F T]),
  ([N M O Q,P I O R,P O R S,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R I,k F F B,k B Q E,k A K F,k B L K,k B O G,k B F O,k A I F,k B G L,k A S B,k A K E,k D J I,k D O O,k A I E,k D I S,k B F R,k B D K,k E J A,k E Q F,k B Q O,k D E O,k F G M,k F I M,k B T R]), ([P I M O,P M O Q,P K O S,P O R S,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k E M I,k A O I,k B Q E,k E R M,k A O R,k B F O,k A O G,k D O O,k A L G,k B K G,k F G I,k F G L,k F G M,k D I G,k A T T,k B R J,k B F T,k E I T,k E M D,k B L T]),
  ([N E I M,N I M O,N B D G],[k A A A,k A A B,k A A J,k A A R,k B G G,k B L B,k A D G,k E J L,k D A K,k A E Q,k B B S,k A E O]), ([P I O R,P O R S,P K M S,N B D F,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R I,k F R K,k F F B,k A O I,k B Q E,k E R M,k A T G,k B M O,k B E K,k B F O,k B Q F,k A I F,k B F A,k B G L,k A S B,k A O G,k D E Q,k D M Q,k D M R,k A Q I,k A I E,k A D K,k D I S,k A L G,k F F M,k A Q F,k D K I,k E J A,k D J D,k A F S,k F R L,k A F R,k F R M,k A G R,k D I L,k D J I,k B G F,k A E T,k B D K,k E M F,k E Q M,k A T L,k A T M,k D A Q,k D E O,k A Q O,k A B A,k B B R,k B B S,k F I Q,k B D D,k A E L,k A E O,k E G L,k E K B,k E M E,k D S E,k D A I,k F R J,k B Q R,k B R K,k D K F,k D L L,k D S J,k B E D]),
  ([N I M O,P O R T,N B D G,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R M,k F R I,k A O I,k B M O,k B F O,k B Q F,k A I F,k B G L,k A O G,k A S D,k A G R,k A Q I,k A I E,k A S B,k D J I,k A Q F,k D I S,k A F A,k B D K,k D I L,k D Q D,k B G F,k B Q Q,k E Q M,k D A Q,k D E O,k B B S,k F K O,k A E O,k E K B]), ([P O R S,N B D G,P K M S,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F R G,k F R I,k F R O,k A O I,k B Q E,k B S E,k A D E,k A K F,k E R M,k A T G,k A T I,k B M O,k B E K,k B Q F,k B F A,k B G L,k A O G,k A K E,k A S D,k D M Q,k D M R,k A Q I,k A D K,k A L G,k B E R,k A S F,k F F M,k A Q M,k D K I,k D J B,k D J D,k D O D,k A F S,k B R B,k A F R,k F R Q,k F G M,k F R L,k B L L,k B O I,k B R J,k F K S,k A T B,k B T L,k D J I,k E Q F,k D O E,k B M D,k A E T,k D A Q,k D J G,k B E D,k B B S,k D S J,k A E O,k D K E,k E L M,k E I B,k F K R,k F G O,k B T T]),
  ([N B D G,N B D F,P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F R G,k F R I,k F R R,k A O I,k B Q E,k B S D,k E R M,k B M O,k B E K,k B Q F,k B F A,k B B G,k B T K,k D A J,k A O G,k D M Q,k D M R,k A Q I,k A D K,k B B I,k D O B,k A L G,k A Q F,k D K I,k B A G,k A L Q,k B E M,k D M T,k B D R,k F B G,k F E O,k F B I,k F G J,k D F D,k F G O,k F D B,k F K T,k E I E,k E I F,k B L R]), ([N O R S,P I M O,P B D G,P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R I,k D A D,k D A J,k A O I,k B Q E,k B S D,k E R M,k B B G,k A O R,k A T G,k B F O,k B E B,k A O G,k B T M,k A T T,k D O L,k D O O,k A L G,k B K G,k A Q T,k A Q L,k F E M,k D I G,k F G O,k F G J,k D G A,k B F T,k F K T,k F D B,k E M B,k E L S,k B L R]),
  ([N M Q R,P O Q R,N E J O,N J S T,N F G K,N L M Q,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k D A E,k A T J,k A O I,k B Q E,k E R M,k F K R,k B M A,k A O G,k E L L,k A L G,k B K G,k B F T,k D I G]), ([P I M O,P D F L,P K M S,P B D G,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k F R I,k F R T,k A O I,k B Q E,k B S E,k A A F,k A K F,k E R M,k A O R,k A T G,k A T I,k A F F,k B Q F,k B G L,k A O G,k A K E,k F F A,k B A M,k A D L,k D M Q,k D M R,k A L G,k B F I,k B K G,k B F R,k A S B,k A S F,k F F M,k F G F,k F G M,k A D O,k D I G,k D I S,k D J B,k D J D,k B O I,k B R J,k F K S,k D K E,k B F T,k F R L,k E Q F,k D J T,k D L L,k B A D,k B T L,k D J G,k F I J,k F S A,k F G O,k E I A,k B Q A,k F K Q,k F L L,k E L E,k B J E]),
  ([P O Q R,P D F L,N D I K,N G I Q,N E J M,N M S T,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A R,k A A S,k F R G,k F M G,k A O I,k B Q E,k D S E,k A F F,k B R D,k A O G,k E K B,k A F D,k D M R,k B K G,k D O F,k F G Q,k D I G,k A K D,k A E Q,k B G A,k A E L,k A L S,k E J T,k F G K,k A K M,k B Q A]), ([P M Q R,P M O Q,P D E J,P K O S,N E J M,N O Q R,P D F L,N D I K,N M S T,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k F Q O,k B Q E,k A K F,k A F F,k A K E,k D M O,k D M R,k B F R,k B S R,k F G O,k B Q S,k F B I,k B B B,k B O Q,k D A G,k D A I,k E G G,k F G G,k B O L,k E J S,k E Q G,k A S G,k D J G,k F K Q]),
  ([P G K M,N M Q T,N L O R,P D F L,N I M O,P D F K,P K M S,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k F R I,k D J T,k A O I,k B Q E,k E R M,k B M O,k A F F,k B F O,k B Q F,k F D D,k B G L,k A F J,k A O G,k A S D,k A D L,k D M Q,k F J D,k A Q F,k A L G,k B D Q,k B K G,k A S B,k F F M,k D L K,k D I G,k D I S,k D J D,k B Q O,k B Q S,k B F T,k E L R,k E M B,k F S D,k A T M,k D F B,k E G J,k E G K,k B O L,k B O S,k E M D,k F L O,k B J D]), ([N J S T,P Q R T,P D F L,P D F K,P K M S,P B D G,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R I,k F S B,k A O I,k B Q E,k A T G,k B M O,k A F F,k B F O,k B Q F,k B G L,k A O G,k A S D,k F K L,k D M Q,k D M R,k A Q I,k B F I,k B I L,k B K G,k A S B,k F F M,k F I O,k A Q F,k A D O,k D I G,k D I S,k D J D,k D J S,k D K B,k E L R,k B Q O,k B Q Q,k F B R,k F M G,k F S E,k B Q R,k F I K,k F S F,k B R K,k E M F,k F G E,k B G F,k D I K,k E J L,k A E Q,k A E L,k E J K,k B O S,k F M E,k A S M,k A S O])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N E J S,N I M O,P D F L,N M Q R,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k A O I,k B Q E,k A K F,k E R M,k A F F,k B F O,k B Q F,k A O G,k A K E,k D M Q,k D M R,k A Q I,k E Q M,k F J D,k A L G,k B K G,k B F R,k F F M,k A Q F,k B G F,k D I G,k E Q F,k A J D,k D I L,k B F T,k B O I,k B O J,k B O K,k E J L,k E Q I,k B A O,k A Q D,k F G E,k A E Q,k B L R,k F G J,k A E L,k E L S,k E J K,k F D B,k B O T,k B O S,k F E A,k F M E,k F J E]), ([N B D F,P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k F R I,k F R S,k A O I,k B Q E,k A K F,k E R M,k A T G,k B M O,k B E K,k B F O,k B Q F,k B G L,k A O G,k A K E,k A S D,k D M Q,k D M R,k A Q I,k F J D,k A L G,k B F I,k B I L,k B K G,k B E L,k A S B,k F F M,k A Q F,k A D O,k D B F,k D I G,k D I S,k D J D,k D J S,k D K B,k B B R,k B F T,k E L R,k F S B,k B Q O,k F S D,k F S E,k B Q R,k F S I,k A O T,k D J G,k F G J,k F S G,k B R S,k B T T,k E L S,k E M B,k B L R]),
  ([N M Q R,N D F G,N G M Q,P O R S,N E J Q,N G K M,N G I M],[k A A A,k A A B,k A A G,k A A O,k A A S,k F Q O,k F R G,k B R K,k B Q R,k A O I,k B Q E,k B R J,k B D L,k B F O,k B Q F,k A O G,k A B M,k D O O,k E M F,k F G E,k F G M,k B G F,k F E B,k D E D,k B I A,k E J I]), ([N E I M,P F G M,P D E J,N M S T,N L O Q,N G I R,N G K M,N K M R,N D F G,N I M Q,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A S,k F Q O,k B E T,k B G I,k B F J,k B L B,k B Q E,k A F F,k B F O,k A D R,k D I J,k B I K,k D K K,k E J I,k E K S,k E J K,k B G T,k B I B,k B D B,k F D A,k A M F,k D A G,k F E G,k F I O,k E Q E,k D B K]),
  ([P Q R T,N E J M,N D F G,P M Q R,N J S T,N G K M],[k A A A,k A A B,k A A G,k A A O,k A A S,k F Q O,k F R G,k F K Q,k B Q E,k B F O,k B Q F,k D O O,k E L B,k F I I,k B I B,k F E D]), ([P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k F R I,k F S J,k A O I,k B Q E,k E R M,k A T G,k B M O,k B F O,k B Q F,k B G L,k A O G,k D J L,k A S D,k D F E,k D O L,k D O M,k D O O,k A Q I,k F J D,k A L G,k B D L,k A S B,k F F M,k B S T,k A Q F,k B G Q,k A B L,k D I S,k D J D,k D J F,k D Q D,k D Q K,k D Q L,k E O O,k B R I,k B R J,k A M S,k B G R,k E L T,k E O Q,k B S B,k F G F,k B R M,k F B T,k D A J,k F G M,k F S K,k A T K,k F G O,k F B K,k F S L,k D E E,k B G F,k E Q M,k D E O,k F I L,k F S M,k D A G,k D S E,k F B Q,k E J R,k B G T]),
  ([N Q R T,N G I Q,N K M R,N K M S,N G K M,N L O Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F Q O,k F R G,k B R D,k B R O,k D A G,k A O I,k B M I,k B Q E,k F D R,k B R I,k A J K,k B F O,k F D A,k F L K,k A O G,k B M G,k D R L,k D S E,k B F Q,k D O J,k B Q G,k A J Q,k F F J,k E K L,k E J R,k B F D,k D F S,k D L F,k D S R,k E A J,k B D D]), ([P O Q R,P F G Q,P A D F,P M S T,P B D F,P F G O,P M O Q,N K M S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A S,k F Q O,k F R G,k A O I,k B M I,k D G M,k D R L,k D S E,k F L K,k A J K,k A B M,k B F O,k A O G,k B M Q,k B Q G,k B F Q,k E J R,k E K L,k B I E,k D S S,k D F S,k D T S,k F J T,k B G L,k E L J,k D T Q]),
  ([P D F I,P E I O,P I O Q,P A D F,P M Q R,P E J K,P B D F],[k A A A,k A A B,k A A K,k A A M,k A A O,k B M I,k B M O,k D S S,k E A G,k D T A,k D B J,k D D S,k D S K,k E E M]), ([P F I O,N J M Q,P M Q R,P I O Q,P B D F],[k A A B,k A A G,k A A K,k A A M,k A A S,k F Q O,k E S K,k B I I,k A J K,k E B B,k B F Q,k D L G,k E M M]),
  ([P J M S,P E J M,P B D F,P M S T,N D G L],[k A A A,k A A B,k A A K,k F R G,k D F S,k D L F,k A O I,k B Q E,k B I I,k A O G,k D S Q,k B I L,k B B S,k E A I]), ([P E J M,P I O Q,P A D F,P M Q R,P B D F,P F G O,P O R S,P M S T,N D G L,P K O Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F Q O,k F R G,k F T A,k B Q E,k D R I,k A B M,k B F O,k B Q F,k F S T,k D O J,k F E I,k F F I,k B Q I,k E J G,k B I G,k F J S,k D E B,k E J M,k B G K,k F S S]),
  ([N D F G,P M Q R,P O R S,P Q R T,N G K M,N K M S],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k B R O,k F D Q,k A O I,k B M I,k F D R,k A M T,k B R I,k B R J,k A F F,k A J K,k B D L,k B E K,k F J L,k B F O,k B Q F,k B I A,k A O G,k B I B,k A L L,k A F E,k B F Q,k A B M,k E K E,k E K S,k F S R,k B R A,k B R Q,k F T B,k A I G,k E J D,k E J R,k F S M,k B G L,k B E I,k B I E,k D G I,k D M D,k F K D,k D E O,k A B Q,k D B A,k D T G,k D T I,k D E L,k D T J,k B B S,k B G F,k E S F,k E B M,k E M G,k B J G,k D S K,k B J J,k D T E,k E R A,k E B R]), ([P F G O,P K O Q,P O R S,P D F G,P M Q R,P Q R T,P M O R,P M O Q,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A S,k F M I,k F Q O,k F R G,k A O I,k B Q E,k F J L,k B F O,k E F B,k B Q F,k A O G,k E F D,k A Q T,k E J R,k E K E,k E J D,k E J I,k A S I,k D M D,k F K D,k F K Q,k E B E,k E B G,k D J D,k D J G,k B G F,k E G A,k E M G,k E R A,k B M K]),
  ([N O Q R,N E J M,P O R S,P M Q R,P Q R T,N G O R,P D F G,P M O R,P M O Q,N L O Q,N G K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F M I,k F Q O,k F R G,k B O Q,k B R Q,k A O I,k B Q E,k A F D,k B M O,k F J L,k E F B,k B Q F,k F T E,k A O G,k D J L,k E F D,k A F B,k D S B,k A G B,k E J D,k B E E,k B M F,k D I G,k D S O,k B G D,k E K T,k E L G,k E L O,k D D F,k D G J,k F K E,k F K Q,k E B E,k E B G,k D J D,k D J G,k B G F,k E R D,k E M G,k B M K,k E R A,k E G B,k B B R,k D B F,k D T D,k B E O,k E G Q]), ([N E J M,P M Q R,N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F S O,k A O I,k B L B,k B Q E,k B S E,k B A R,k A M T,k B K S,k B R I,k B R J,k A J K,k B F O,k A L J,k B Q F,k F D R,k F L J,k A O G,k F L I,k B A Q,k F D O,k A G M,k B F Q,k F B K,k B M D,k A T R,k A M B,k D I G,k E J D,k B A F,k F S Q,k B G E,k D A J,k A G Q,k F D Q,k F T D,k A J E,k D J L,k F T F,k D M I,k D S E,k F L K,k E D K,k E J R,k E K B,k B M J,k A J S,k B G B,k E K D,k A J R,k F D M,k B G F,k B Q D,k D A K,k A K O,k B B R,k E J T,k A E L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N K O Q,N E J O,N J M T,N R S T,N I K R,P D F L,N F K O,N J M S,P B D I,N B M O,N G K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A S,k F R G,k F S O,k B O L,k B Q E,k B S E,k A F F,k B K K,k B Q G,k F J T,k F L I,k D M M,k D I G,k E D L,k B M D,k F F D,k E I K,k E L M,k B Q D,k B G B,k F D S]), ([N F G O,N J M S,P O R S,N L O Q,N J M Q,P Q R T,N J M T,N R S T,N I K R,P D F L,N G K O,P D E J,P E L Q,P M O R,P M Q R,P B J M,N A B D,N G O R,P F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F R G,k F S O,k A J O,k A J E,k B E E,k B Q E,k B M O,k D S J,k D G E,k D S O,k D I M,k A B G,k D D R,k E D J,k E D K,k F T I,k A E L,k F E I,k F L K,k B Q I,k B O Q,k F J S,k E J O]),
  ([P M Q R,N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F S O,k F T G,k B Q E,k B S E,k B A R,k A M T,k B K S,k B L R,k B M O,k B R I,k B R J,k B F O,k A L J,k B R O,k F D R,k F L J,k D R I,k F D L,k F L I,k B A Q,k F D O,k A G M,k D O J,k A O F,k F B K,k B M D,k A T R,k A M B,k D I G,k A O A,k B A F,k F S Q,k B G E,k B S A,k D A J,k A G F,k A G Q,k F D Q,k F T D,k A J E,k D J L,k E F D,k A E S,k D A L,k D I M,k D I S,k D I T,k E B F,k D J K,k B B R,k A O M,k F F E,k E R F,k F T J,k E J M,k F J S,k B Q I,k F E I,k B R Q,k D M I,k F J T,k E D J,k E D K,k E L M,k A E L,k B G B,k E L K,k F D F,k A K R,k B Q D]), ([P F G O,P D E J,P K M Q,P O R S,P M O R,P I M Q,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A S,k F Q O,k F R G,k A O I,k B Q E,k B F O,k B Q F,k A O G,k D O O,k E J R,k F G M,k F K D,k E J I,k D J D,k D I K,k E M F,k B G F]),
  ([P E I K,P D E J,P M O R,P O R S,P Q S T,P I K O,N E J M,P K M Q],[k A A J,k A A O,k E K D,k A O S,k F K D,k E M F,k D J D]), ([P D F L,P I K O,N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F M I,k F R G,k F S O,k F T K,k A O I,k B Q E,k A O S,k B K S,k B M O,k B R J,k A F F,k A L J,k B R O,k B R K,k A O G,k F D L,k A G M,k A M O,k E F D,k B Q R,k B B F,k F J A,k D I G,k B R G,k F J B,k B B D,k D I R,k F B T,k D A J,k F D Q,k F G M,k F T L,k F T M,k A J S,k B E E,k B G F,k A J R,k D S O,k D I K,k D B T,k E J L,k E A S,k B G B,k A E L,k F D M,k E J K,k B Q D,k A K O]),
  ([P D F G,P I K O,P O R S,P Q S T,P M O R,P K M Q,P J M Q,N D F L],[k A A A,k A A B,k A A G,k A A J,k A O I,k B L B,k B Q E,k A O G,k D J L,k E F D,k B B R,k D I R,k D A K,k F T M,k B G F]), ([N D F G,P K M Q,P O R S,P M O R,P I M Q,P J M Q,N G O R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k F Q O,k F R G,k B I A,k A O I,k B M I,k B M O,k A J K,k B D L,k B Q F,k A O G,k B F Q,k A B M,k D Q O,k B I E,k D S S,k D F F,k B G L,k D E J,k F T L]),
  ([P I K O,N G K M,N R S T],[k A A K,k A A O,k A A R,k F M I,k F R G,k F S O,k F T K,k F T O,k A O S,k B M O,k B R J,k A L J,k B R O,k B R K,k A M O,k B Q R,k B B F,k F J A,k B R G,k F J B,k B B D,k F B T,k D A J,k F D Q,k F T Q,k F T R]), ([P A B D,P K M Q,P D E J],[k A A A,k A A B,k A A J,k A A O,k F R G,k A O I,k B L B,k D A O,k B Q F,k A O G,k D A K,k E M F,k B G F]),
  ([N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k F M I,k F R G,k F S O,k F T K,k F T S,k B Q E,k B M O,k B R J,k A L J,k B Q F,k B R O,k B R K,k B K I,k B Q I,k A M O,k B A J,k B Q R,k B B F,k D I G,k B R G,k F J B,k F B T,k D A J,k F D Q,k F T R,k D J L,k E F D,k D I M,k D I R,k F T T,k F T L,k B B R,k A J S,k B E E,k A J R,k D S J,k D K A,k E G G,k E G I,k A K O,k B O Q,k B Q D,k F D M,k B D O,k B G B,k A B O,k E J Q,k E M E,k F K B,k D E L]), ([N J M O,N J Q S,N R S T,N G I R,N L O R,P E F L,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A R,k A A S,k F R G,k E J T,k A O I,k B Q E,k E K B,k A G E,k A K Q,k A O G,k D O L,k B Q D,k B K G,k F F O,k D I G,k A L T,k B G B]),
  ([P K M Q,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q O,k F R G,k G A A,k A O I,k B Q E,k B S F,k E R M,k A S T,k A T B,k B M O,k B F O,k B Q F,k F B F,k A O G,k A S A,k D O L,k D O M,k D Q J,k A Q A,k A Q J,k A L G,k B K G,k A R T,k B S T,k D Q A,k D Q E,k B E D,k B G Q,k D I G,k A L Q,k D S O,k D J L,k E F D,k B F T,k D B T,k D I R,k D J F,k F T T,k E M B,k E A S,k E O O,k E O S,k B B R,k D S J,k A J A,k D J D,k D A B,k A E L,k D K A,k F E O,k F F R,k B D Q,k D A J,k G A B,k F K D,k B Q Q,k D F A,k F F Q,k E I M,k F L A,k B Q D]), ([P B D I,P I M Q,P A B J,P D I M,P I M O],[k A A M,k A A O,k E E Q,k D K D,k E D G,k B T L,k A B I,k D D T]),
  ([N J Q S,P D F L,P D E J,P F L R,P I R S,P A F G,P I M O,N G I M,P M R S,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k B Q E,k F K E,k D G F,k D S O,k B Q R,k F F R,k E I M,k G A E,k A D J,k D S J,k E I I,k D A O,k E Q D]), ([N B D I,P D F L,P F L Q,N E J Q,P I M O,P E L M,P D E J,P B F K,P F K M,P A F G],[k A A G,k A A J,k A A M,k A A O,k D S J,k A D I,k D A M,k D A Q,k D A S,k E B A,k A E L,k E M I,k E L K,k B T L,k D G K,k E R E,k D T K,k E G R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P A B D,P D F L,P F L R,P M R S,P F L M,P B D I,P I M O,P D E J],[k A A A,k A A B,k A A J,k D B G,k B L B,k D A Q,k E I M,k D A K,k E Q R,k E F G]), ([N D I M,P D F L,P F L M,P M R S,P D E J,N F G K,N L M Q,P D M O,P F L R,N E J Q,N E K L,P B K M,P E K M,P E L M,N A B D,P F L Q,P D L M,P D K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F R G,k E I M,k E I A,k A F Q,k A F O,k A O I,k B J I,k B Q E,k A K F,k E R M,k A F F,k F J O,k E G T,k A F L,k A O G,k A F M,k A K E,k D M O,k D M R,k G A D,k A F R,k A L G,k B K G,k E I Q,k A F I,k F F L,k F G J,k F G O,k B D A,k B E D,k D I G,k D J B,k B M A,k B O K,k B T T,k A D Q,k D S O,k B F T,k D D J,k E L L,k E B G,k E B I,k B D K,k A E L,k E O I,k D D M,k E E E,k B T L,k D G K,k F G Q,k F K R,k E L A,k D E O,k D T M,k E Q R,k E F F]),
  ([P D F L,P F L R,N G I M,P M R S,P D E J,N F G K,N L M Q,P J M Q,N E K L,P E K M,P E L M,P F L Q,P I R S,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A K L,k E I D,k B Q Q,k E I R,k A O I,k B Q E,k A K F,k E R M,k B F L,k B J Q,k B O I,k A O G,k A K E,k A L G,k B E D,k B F B,k D S O,k G A F,k D B Q,k D J D,k B D F,k G A G,k G A I,k G A J,k D K E,k E D G,k G A E,k B T S,k B Q R,k D D L,k F K A]), ([P A B D,P I M O,N F G K,P F K M,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F R G,k A O I,k B L B,k B Q E,k D A M,k D A O,k D A Q,k E R M,k B Q F,k A O G,k D A K,k A L G,k B I L,k B K G,k B G F,k D B F,k A G K,k A G S,k B E M,k E M I,k E Q O,k B T L,k F L B,k E R E,k B M A,k E G S,k E L L,k D T K,k D G K]),
  ([N E F L,P D F L],[k F Q O,k A E L,k A E M]), ([P F L R,N M O R,P M R S,N F G K,N L M Q,P E K M,P E L M,P I R S,N E J M,N L Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k F Q O,k A I G,k A I K,k A K S,k A O I,k B Q E,k E R M,k B O I,k B F M,k B G L,k A I E,k A O G,k E J A,k A L G,k B Q Q,k B G Q,k G A L,k D J L,k B B R,k G A K,k G A M,k E L D]),
  ([P F L Q,P I M O,P M O S,P D E J,P F K M,P O Q R,N F G K,N L M Q,N K M R,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k F M I,k F Q O,k A R D,k G A L,k A O I,k B Q E,k B S E,k D R Q,k A A F,k A K F,k E R M,k B B I,k D R T,k A A E,k F J K,k B F M,k A R B,k A O G,k A L B,k A K E,k B B G,k B L K,k B L O,k D A B,k F S O,k D F E,k D O K,k D O O,k A L G,k B R F,k A R L,k F L I,k B S S,k F G M,k F G Q,k B E D,k B G Q,k D E I,k D E K,k D S J,k D E Q,k D J L,k G A O,k D K E,k B D M,k B B R,k B D S,k E I A,k E L A,k F G O,k D E F,k F S A,k E F F,k D E O,k E Q O]), ([N M Q R,P K Q S,P D E J,N F G K,N E J O,P O Q R,N L M Q,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k A T J,k F S A,k A O I,k B Q E,k E R M,k B M A,k D J G,k A O G,k E Q K,k A L G,k B K G,k B F T,k D I G]),
  ([N E J S,N O S T,N F G K,P Q R T,P K Q S,P G K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k A O I,k B Q E,k E R M,k A O G,k A L G,k B K G,k D I G,k B F T,k E Q J,k E Q K,k F L T,k B M A]), ([N M O R,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k B L G,k G A A,k G A D,k A O I,k B Q E,k B S E,k B S F,k A A F,k A K F,k E R M,k A T F,k B L L,k B O I,k B F O,k A O G,k A S Q,k F K S,k B L Q,k A K E,k A T E,k D A B,k A I G,k D O K,k D O L,k D O M,k D O O,k E J A,k E J B,k A L G,k B K G,k A I K,k B G L,k B S T,k B Q Q,k B L T,k B E D,k D I G,k A I E,k D J F,k D S O,k B F T,k E O O,k B R E,k G A O,k B Q D,k F L A,k D D E,k F F K,k F F Q,k F J K,k E B G,k D J B,k D J D,k B D K,k E M D,k F L F,k F G L,k B T L,k B T O,k G A Q,k B B J,k A K J,k B Q A,k B O M,k G A R,k G A S,k D E O,k F I J,k F K Q,k F L L,k E L E,k B M A]),
  ([P O Q R,P M O Q,N E J M,N K M S,N F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F R G,k A O I,k B Q E,k E R M,k D S E,k F L K,k A O G,k B L S,k A L G,k B K G,k E K A,k D I G,k B F T]), ([P K Q R,P E F L,N J S T,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F R G,k F S O,k G A A,k G A D,k G A T,k B Q E,k B S E,k A K F,k B M O,k A G E,k F L I,k A K E,k A I I,k D F E,k D O M,k D O O,k E J A,k E J B,k A G J,k B G L,k B S T,k F G J,k D Q T,k D J F,k F B G,k A K K,k B A F,k B D T,k D A J,k A G I,k E O R,k F G M,k A K I,k B Q O,k G B A,k B O F,k B O Q,k D A G,k E J O,k F K M,k A S E]),
  ([P K O R,P I M Q,N I M O,P B D I,P D F L,N L O R,N K M Q,P O R S,N M Q T],[k F L E,k F L O,k D K F,k B O S,k E G K]), ([N M Q R,P K O Q,N E J M,N I M O,P B D I,P D F L,N R S T,N J S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k F Q O,k F R G,k G A A,k G A D,k G A T,k A O I,k B Q E,k B S D,k E R M,k A F F,k B F O,k A O G,k F K T,k D M R,k E F D,k E J A,k E J B,k A L G,k B K G,k D A J,k B Q R,k D I G,k F I K,k B F T,k G B D,k B L T,k E K A,k E M D,k F K D,k D J D]),
  ([P M Q R,N O Q R,N G I M,N J S T,P J M Q],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k F K Q,k B Q E,k B F O,k D A G,k D O O,k F B I,k F G O]), ([N O Q R,P B D I,N E J M,P D F L,N R S T,N J S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k F Q O,k F R G,k G A M,k G A A,k G A D,k G A T,k A O I,k B Q E,k B S D,k A K F,k E R M,k A F F,k B F O,k G B B,k A O G,k A K E,k D M R,k E J A,k E J B,k A L G,k B K G,k A F I,k B M A,k B E D,k D I G,k D S O,k B F T,k E L E,k G B F,k B Q R,k F K T,k F I K,k D A J,k F G M,k G B D,k G B E,k B L T,k B O L,k E K A,k E G J,k F K D,k D K F,k E E A,k D A A,k D D O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P O Q R,P M O R,N E J M,N K M S,N F G K],[k A A A,k A A B,k A A G,k A A M,k F Q O,k G B A,k B Q E,k B B I,k B F M,k B B G,k D O O,k E J A,k F G M,k B Q O]), ([P I M O,P M O Q,N R S T,P M O R],[k A A A,k A A B,k A A G,k A A M,k A A S,k F Q O,k A Q T,k G A D,k B Q E,k B S D,k B F O,k D O O,k F G M,k F G O,k D A J,k F K T]),
  ([P L O R,N G I M,N K M Q,N O Q R],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k B A G,k B Q E,k B S D,k B F O,k F B I,k F K T,k D O O,k F G O]), ([N B D I,P K O Q,P O R S,N F G K,P I M Q,N K M Q,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k F R G,k A O I,k A D I,k A D J,k E R M,k B Q F,k A O G,k A L G,k B E Q,k B E S,k B E D,k E F I,k A G L,k D S J,k D A O,k D A Q,k E M D,k E Q Q,k B L T,k F L E]),
  ([P K O Q,N J S T,N E J M,N R S T,P I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k F S O,k G A A,k G A D,k G A T,k A O I,k B L B,k B Q E,k E R M,k B M O,k B F O,k F L K,k A T A,k A O G,k A I I,k D O O,k D Q A,k E J B,k G B J,k A L G,k B K G,k B G L,k F G O,k G B K,k B G Q,k D I G,k D A J,k D J L,k B F T,k G B L,k G B E,k B B R,k D A K,k D A O,k D A Q,k B G G,k E M D,k E Q Q,k B L T,k F L E]), ([N J S T,P I M Q,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F S O,k G A A,k G A T,k G B M,k A O I,k B Q E,k B S E,k A K F,k E R M,k B M O,k B F O,k A O G,k A S R,k F L I,k A K E,k A I I,k D O O,k D Q A,k E J B,k A L G,k B A F,k B F R,k B G L,k G B I,k B E D,k B G Q,k D A J,k B O L,k D S O,k D E Q,k F G M,k E J S,k B D M,k A M A,k E J J,k F K D,k F K O,k E G J,k D I K,k D J D,k B R B,k E F S,k E O M,k E Q T,k D D M,k D A Q,k E E A,k D S J]),
  ([N K O Q,P I M Q,N K M Q,N E J S,P M O R,P O R S,N I M O,N E J M,N O Q R,N F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k F Q O,k E R B,k B O L,k A O I,k B Q E,k A K F,k E R M,k A O G,k A K E,k A L G,k B F R,k B E D,k B G Q,k E J J,k E J S,k D S O,k D E Q,k A I B,k E Q Q,k F K D,k B D M,k A I A,k D A A,k E G D,k D D O,k E D T]), ([P G K O,P K O Q,P M O R,P O R S,P D E J,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k A O I,k B Q E,k E R M,k A O G,k A L G,k B K G,k D I G,k B F T,k E K A,k E M D,k F K D,k D J D]),
  ([P I M Q,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k F S O,k G A A,k G A D,k G A T,k G B O,k A O I,k B L B,k B Q E,k B S D,k E R M,k B M O,k B F O,k A Q B,k A O Q,k A O G,k A I I,k D O L,k E J B,k F G J,k F G O,k A L G,k B K G,k B G L,k A O L,k G B I,k B M A,k B A I,k B L M,k F K T,k B E D,k B G Q,k D I G,k D J G,k G B J,k D A J,k D S O,k D J L,k B F T,k G B Q,k E Q K,k G B R,k B L T,k E R A,k F L E,k D D G,k E Q Q,k F J M,k E B G,k B G G,k F M A,k D A K,k B O S,k B B R,k E G B]), ([N E J S,P I M S,N F G K,N K M S,P Q R T,N I M Q,P D E J,P F L O,P G O R,P O R S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F M I,k F Q O,k F R G,k A Q G,k A R F,k E Q L,k A O I,k B L B,k B Q E,k E R M,k E R D,k B F M,k A R O,k A O G,k D O O,k D Q I,k A L G,k B I L,k B K G,k A O M,k A M E,k B G Q,k D I G,k A I S,k F J Q,k D J L,k E F R,k G A T,k B B R,k F G M,k D A K,k D A R,k D B F,k B G F,k B G G,k B E M,k A G T,k E R K,k A I D,k F L R,k D A T,k B M A,k E G O]),
  ([P E J S,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F S O,k G A A,k G A T,k A O I,k B Q E,k E R M,k B M O,k B F O,k A O G,k A I I,k E J B,k A L G,k B G L,k G B I,k B E D,k B G Q,k D A Q,k D J G,k D J L,k D S J,k B B R,k G B G]), ([N A B D,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k F Q O,k F R G,k F S O,k G A A,k G A T,k G B S,k G D A,k A O I,k B Q E,k B S E,k B S F,k E R M,k B F O,k A O G,k F L I,k E J A,k E J B,k A L G,k B K G,k B Q R,k F B I,k G B I,k B E D,k B G Q,k D I G,k E R D,k B A F,k B A L,k B O Q,k D A G,k D S J,k D S O,k D J L,k B F T,k A I O,k D A J,k A J F,k A Q T,k B B R,k E K J,k E F R,k G A M,k B R A,k E Q L,k E J K,k E J T,k F T F,k A S J,k D D D,k E M D,k A S K,k E B E,k D D M,k E F T,k E E B,k E Q S,k E Q T,k F L F,k E I O,k B Q D]),
  ([P G K O,P A B D,P M O R,P O R S,N E M O,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k F Q O,k F R G,k A I M,k A O I,k B L B,k B Q E,k E R M,k B F O,k A O G,k D A K,k E K F,k A L G,k B I L,k B G F,k A L M,k D B F,k E K D,k B E M,k D G I,k E G E,k D T D]), ([N E J M,N R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F S O,k G A A,k G A T,k G B S,k G D A,k G D B,k A O I,k B S E,k E R M,k B M O,k B F O,k A O G,k F L I,k A I I,k E J A,k E J B,k A L G,k B G L,k B Q R,k F B I,k G B I,k B G Q,k E R D,k B A F,k B A L,k B O Q,k D A G,k D A J,k A J F,k G D D,k F T F,k F D I,k G B T]),
  ([N I K O,P A E J,P E J M,N K M S,P O R S,N B F I,N F J M,P F I K,N G I O,N K M Q],[k A A A,k A A B,k A A G,k A A M,k A A S,k F R G,k B Q E,k B S D,k A E B,k B Q G,k B Q I,k E R Q,k F L G,k A E D,k F L K,k F L E,k B F G,k B R A,k D F Q,k E S J,k E S K,k E S L,k B Q J,k B F E,k D A G,k F F I,k F L R,k D F S]), ([P A B D,P O R S,N G K O,N K M S,P E J M,N K M Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k A O I,k B M I,k B Q E,k D A L,k B I I,k A J K,k A L L,k B Q F,k A O G,k E F D,k B F Q,k B D L,k B E K,k A A T,k D B A,k D B B,k D B D,k D S Q,k B I E,k D B R,k G D F,k D Q S,k E K I,k E S B,k B R Q,k D F M,k D F T,k F L B,k E S M,k B Q J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D E J,P O Q R,N G K O,P J K O,P G K M,P D G K,N A B D,N L Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k E F K,k A O I,k B G L,k B M I,k B Q E,k A J K,k B F O,k A F K,k A O G,k A I J,k E F D,k B F Q,k D O J,k A F F,k B D L,k A F E,k B B S,k E A I,k A E A,k E D I,k E D M,k D L I,k D M I,k B S L,k D L B,k F L B,k B M T,k B Q J,k E E R,k E M O,k D D T,k B I E,k A B I,k D S M]), ([P O Q R,P O R S,N G K O,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A S,k F Q O,k F R G,k F S O,k G A A,k G A D,k G D E,k B Q E,k B S D,k B S E,k A A F,k B F O,k A L L,k F L K,k F L G,k F L I,k D O J,k D O O,k B J B,k B K T,k B M Q,k B Q G,k B A E,k B M D,k D I I,k F G I,k D A F,k A O D,k G D G,k B S A,k G D I,k D I Q,k D I S,k D I T,k B S L,k F F D,k F F E,k F J T,k D M I,k B R R,k F D T,k E D J,k F I A,k E L J,k E L M,k B E F,k B I B,k B G B,k D S J,k D J L,k F D J,k E D L,k B B R,k B Q D,k E I K]),
  ([P D E J,N A B D,P O R S,N O Q R,P K O Q,P I L O,P E J M,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k B Q E,k D I R,k D I S,k D J F,k B M O,k B F O,k D I M,k D O J,k E O O,k F E I,k F E J,k F F I,k B Q I,k B O Q,k A M E,k F J S,k E J M,k E J O,k B I A,k G A M,k D J L,k B B R]), ([N J M S,N D F G,N G I R,P E J M,P I O Q,P O R S,P M Q R,P K O Q],[k A A A,k A A B,k A A G,k A A S,k F Q O,k B Q E,k A F F,k B D L,k B E K,k B F O,k A F E,k D O J,k B S Q,k F F I,k F T B,k A M E,k B I A]),
  ([P O R S,N G K O,N R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k F Q O,k F R G,k F S O,k G A D,k G D E,k G D J,k A O I,k B Q E,k B S D,k A A F,k A M R,k B F O,k A L L,k B R Q,k A O G,k F L G,k D O J,k D O M,k A L Q,k B R A,k B I L,k B A E,k B S T,k D A F,k G D G,k G D K,k B G L,k E F D,k A F F,k B G Q,k A F E,k B B S,k E A I,k A D T,k D K R,k B M R,k B M S,k F L E,k B A A,k D L D,k D K T,k B S M,k B S O,k F E J,k E T E,k D L G,k D A G,k G D L,k E M K,k D L F,k B B B,k F L R,k B R T,k B M T,k D K S]), ([N G K O,N R S T],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k F R G,k F S O,k G A D,k G D E,k G D M,k B Q E,k B S D,k B S E,k B F O,k A L L,k D A J,k F L I,k D O J,k A L Q,k F K T,k B A F,k D R I,k F E J]),
  ([N O R S,N R S T],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k B T K,k D A J,k F S O,k G A D,k G D E,k B Q E,k B S D,k B S E,k B F O,k F K T,k F L I,k D O J,k D Q F,k D R I,k B A F,k A L Q,k F E J]), ([P D F G,P I O Q,P M Q R,N R S T,P J O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k G D E,k G D O,k G D Q,k A O I,k B Q E,k B S F,k D O A,k E R M,k B M O,k B F O,k D R I,k A O G,k D J L,k D M M,k E F D,k A L M,k A L G,k D A L,k D I M,k D I S,k D J A,k F E I,k B B R,k B E B,k F F G,k F F I,k E K G,k A B S,k F L F,k B E D,k A B R,k B Q D,k D S J,k D S O,k E I O,k A B F,k E E L,k D D S]),
  ([N D F G,P M O R,P O R S,P G K O,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A S,k F Q O,k A O I,k B I I,k E R M,k B D L,k B F O,k A O G,k A L G,k B G Q,k E K K,k E S A,k D G B,k D T B]), ([P M Q R,N O Q R,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A S,k F Q O,k B A K,k G D E,k G D O,k G D Q,k B Q E,k B F O,k D R G,k D O K,k G D S,k B S R,k E F D,k G D R,k D J A,k B R A,k E K F]),
  ([N O Q R,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k G D E,k G D O,k G D T,k A O I,k B Q E,k B I I,k E R M,k B T L,k B F O,k A O G,k D O J,k A L G,k B I L,k B S M,k D I R,k E F D,k A F F,k B D L,k B E K,k B G Q,k A F E,k D E S,k E S A,k D F L,k D L A,k D S Q,k E A I,k B B S]), ([P B E J,P I K Q,P A D F,P O Q R,P J K O,P E J K,P E J M,P J M Q],[k A A A,k A A B,k A A G,k A A M,k A A S,k F Q O,k E D E,k E D I,k E E S,k A O I,k B M I,k A J K,k D L I,k D D T,k A O G,k B F Q,k A B I,k E M O,k D S M,k B I E]),
  ([N M Q R,N J O Q,P B D F,N D G L,P A D F,P O Q R,P J K O,P E J K,P E J M,N K M R],[k A A A,k A A B,k A A G,k A A K,k A A S,k F Q O,k F R G,k A T J,k A O I,k B M I,k B Q E,k B I I,k B F O,k B Q J,k A O G,k D O J,k B I L,k B S M,k G E B,k E A G,k E A I,k B I E,k B B S,k E S M,k D B D]), ([N B E J,P J M O,P E J M,N J M Q,N F J M,P B D F,N D G L],[k A A A,k A A B,k A A M,k A A O,k F R G,k B I J,k A O I,k B M I,k B Q E,k A O G,k E A G,k B I L,k B I E,k E A I,k E S J,k B B S,k B Q J,k D S Q,k F L B,k D F M]),
  ([N D F G,P E J M,P O Q R,P J K O,N K M R,P G K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k B S I,k A O I,k B M I,k B Q E,k B I I,k E R M,k A F F,k A J K,k B D L,k B E K,k B F O,k A O G,k A F E,k B F Q,k A B M,k D O J,k A L G,k B G Q,k E K G,k E K K,k D R J,k D R L,k B S L,k D E I,k D E R,k B G L,k G E D,k D R I,k G E E,k A D T,k D L B,k E B O,k D L G,k F L B,k B M T,k B Q J,k E E O,k E M L,k D D S,k B I E,k A B G,k D S M]), ([N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k F S O,k G D E,k G D O,k G D Q,k G E A,k A O I,k B Q E,k B S D,k B S E,k A A F,k E R M,k A J K,k B F O,k D R S,k A O G,k F L G,k F L I,k D O J,k D O O,k B M Q,k B Q G,k A L G,k B K G,k B A E,k B M D,k B M M,k F G I,k D I G,k D A F,k A T D,k B F T,k G E F,k D J L,k E F D,k A E S,k D A L,k D I Q,k D I R,k D I S,k D I T,k D J J,k B B R,k B S L,k B S M,k F F F,k F J T,k G A M,k D G M,k D M I,k A J G,k D T R,k E D J,k E M J,k E L K,k E L M,k A K S,k B Q B,k B E A,k B Q D,k F I B,k F D K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N B D F,N J M Q,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k G E G,k A O I,k B Q E,k B S F,k E R M,k B E K,k B F O,k B Q F,k A A E,k F Q E,k A O G,k D M M,k D M O,k E F D,k A L G,k B K G,k B S M,k B S R,k D A L,k D I T,k D I G,k D G O,k D M J,k D O I,k D J A,k B B R,k F G S,k F I B,k F I D,k F K G,k B F T,k E E J,k E I G,k E K F,k F M B,k F M D,k E O G,k E O J,k A M J,k A L Q,k B R A,k B M E,k B Q J,k A M K,k F E J,k F G T,k E O K,k B E G,k B O Q,k A E Q,k D S J,k D S O,k A E O,k E E K,k E A E,k B B S,k E G G,k F E I,k B R Q,k F L S,k E D F,k B J F]), ([P D E J,N D F G,N G I S,N B M Q,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A S,k F Q O,k G E G,k B Q E,k D I T,k E E J,k B F O,k F K G,k D O J,k E O G,k F I D,k B I D,k A M K]),
  ([P B E J,N B M Q,P E J K],[k A A K,k A A M,k A A O,k G E G,k E E O,k B M O,k B M T,k D K Q,k F M D]), ([N J M Q,P E J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E I,k A O I,k B M I,k B Q E,k A J K,k B F O,k B Q F,k F J R,k F Q E,k A O G,k D J L,k B F Q,k D O J,k B S M,k D M J,k D R M,k E M J,k A M G,k A M F,k B I B,k D Q M,k A M I,k G E J,k B G L,k G E K,k E A G,k B I E,k D Q R,k E M L,k F M D,k B Q J]),
  ([N B E J,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k G E G,k G E L,k A O I,k B M I,k B Q E,k B F F,k B I I,k A J K,k B Q F,k A I Q,k D I R,k A O G,k E A J,k B F Q,k D R K,k E F D,k B I L,k B D D,k A F F,k B E K,k E A I,k D B S,k A F E,k E A G,k B B S,k B I E,k D B E,k D S Q,k D Q O,k E T G,k D F R,k F O E]), ([P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k G E G,k G E L,k G E M,k A O I,k B M I,k B Q E,k B M O,k A J K,k D I R,k D L E,k E D Q,k E E F,k A O G,k B F Q,k B G L,k E F D,k D L J,k D K L,k B D L,k F L Q,k B O A,k B Q L,k E F A,k E Q A,k D E A,k B I E,k A B K,k D S M]),
  ([N J Q R,N K R S,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k E R M,k B M O,k B D L,k B F O,k B Q F,k A O G,k A I I,k A B M,k D O L,k A L G,k B G L,k F E L,k B G Q,k A T O,k E J B,k A O B,k B R L,k A O E,k B I D,k E O D,k E O G,k F K J,k D E M]), ([P J Q R,N D F G,P K M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k A O I,k E R M,k A S T,k B D L,k A E J,k B F O,k B Q F,k D G L,k D R K,k F J R,k A O G,k A B M,k F J A,k E M F,k A L G,k B G F,k B F T,k E A B,k E M D,k E M T,k A M S,k B I D,k B G R,k F E F,k E L Q]),
  ([N E J Q,N D F G,N M Q T,N J Q R],[k A A G,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k A J B,k G E Q,k B F O,k B Q F,k F J F,k E O G,k E O O,k A Q E,k B I D,k A M D,k F E F,k B G S,k E L T]), ([N D F G,N M Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k E R M,k B M O,k B D L,k B F O,k B Q F,k A O G,k A I I,k A B M,k D O L,k A L G,k B G L,k B G Q,k E J B,k B R K,k F J A,k G E R,k G E Q,k G E S,k D E M,k F I E,k F K I,k F E E,k E O B,k B I D]),
  ([P K R S,P E F L,N L O R,N M Q T,N J Q T,N K M S],[k A A A,k A A B,k A A G,k A A O,k A A S,k G E G,k G E O,k A T Q,k B Q E,k A G E,k F L M,k F K J,k D O L,k E J A,k F I F,k B Q Q,k A S J,k F M F,k E J T,k B O R]), ([N J M R,P E F L,N M Q T,N J Q R,P I M Q,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k G E Q,k A O I,k B Q E,k E R M,k A G E,k B Q L,k B L J,k D M S,k E F B,k A O G,k E O E,k F J O,k A G B,k A L G,k B G F,k F B O,k D I G,k D I K,k B F T,k E M S,k B M B,k E I T,k B R J,k A R A,k F M F,k E J K,k B O R]),
  ([P E J Q,N M Q T,N J Q R,P I M Q,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k E R M,k B M O,k B E K,k B F O,k B Q F,k A A E,k A O G,k A I I,k D M O,k D M Q,k D M S,k E F D,k B T L,k A L G,k B K G,k B E B,k B S R,k F E L,k D A O,k D J D,k D J E,k A Q S,k D I G,k A D A,k D J A,k B B R,k F F M,k D O A,k B F T,k A B T,k G A M,k A L Q,k F E O,k G F A,k G F B,k F K J,k B Q T,k B R L,k E J B,k B E D,k B M B,k D S J,k D S O,k E O F,k A B J,k F K K,k D E A,k B O R,k B T Q,k E E T,k F E Q,k E G K]), ([N K R S,N M Q T,N B D F,N J Q R,P I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E Q,k G F D,k A O I,k B L B,k B Q E,k B S G,k E R M,k B F O,k B Q L,k F J R,k E F B,k A O G,k D M Q,k A S S,k E L R,k E O L,k A G B,k A L G,k B M E,k F B R,k B G F,k D I G,k E O K,k D A K,k D I K,k B F T,k A E Q,k B B R,k E O J,k A E L,k B M B,k E I T,k B R J,k F E Q,k F M F,k E J K,k B O R]),
  ([N M Q T,N J Q R,P I M Q,N B D F],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k F M I,k F R G,k G E G,k G F D,k G F E,k A O I,k A D E,k A K F,k B Q F,k B G O,k F J F,k F L Q,k A O G,k A K E,k A Q E,k F B M,k E M F,k F T T,k B E R,k B G F,k B B R,k E M A,k D I K,k G A M,k B O I,k A R A,k F M F,k E J K,k B O R]), ([N O R S,N D I M,P D F L,N J Q R],[k A A A,k A A B,k A A G,k A A O,k A A R,k A A S,k B Q E,k B T Q,k A F F,k D M Q,k E F M,k F E Q,k A M A,k E G K,k A L Q,k B O R,k F E O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N A B D,P D F L,P D F K,N J Q R,P G K M,N B J M,P I M Q,P M Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A R I,k A O I,k B Q E,k E R M,k A F F,k B F O,k B Q F,k A A E,k F Q E,k A O O,k A O G,k E F D,k E J B,k F J A,k B T L,k F J M,k A S L,k A L G,k B K G,k D J E,k B E D,k D I G,k D S J,k B F T,k D K G,k E O J,k G F G,k B M B,k F L E,k B L T,k E K A,k E M D,k D S F,k F L S,k B J L,k F J J]), ([P A B D,P M Q T,P I M Q,N I M R],[k A A A,k A A B,k A A G,k A A J,k A R E,k B L B,k B Q E,k G E T,k D A K,k E F D,k B G J,k D A R,k E R J]),
  ([N J Q R,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k A K F,k E R M,k B M O,k B F O,k B Q F,k D S G,k F Q E,k A O G,k A K E,k A I I,k D O L,k E J A,k G E T,k A L G,k B K G,k B F A,k B G L,k B Q R,k D E Q,k D J L,k D I G,k A D K,k F J M,k B D M,k G F F,k B F T,k B B A,k D K J,k F I G,k F J A,k F J D,k D J E,k B R K,k E O J,k E F Q,k B E D,k B M B,k D S O,k A T Q,k D D I,k F J O,k G F J,k B B R,k G F I]), ([N K O Q,P K R S,N D I M,P D F K],[k A A M,k A A O,k F M I,k G E G,k F L S,k A A E,k B O L,k B T L,k E G J,k F J J]),
  ([P K R S,P D F L,N K M Q,N M Q S,N E J Q,N D I M,P D F K,P G K M,N B J M,N A B D],[k A A A,k A A B,k A A J,k A A M,k A A S,k F M I,k F R G,k G E G,k B J R,k G F L,k B Q E,k B S D,k B S F,k B A R,k A F F,k F J F,k A F O,k F L D,k F K T,k E F O,k B K K,k F B L,k B M E,k D I G,k E I L,k B F T,k B B S,k E M D,k E B K,k B L T,k E G F,k F L E,k B O R]), ([N A B D,P F L M,P D F K,N E J Q,N B J Q,P G K M,N B J M,P I M Q,P M Q T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A R I,k B B O,k B B R,k F G R,k A O I,k B Q E,k E R M,k B F O,k B Q F,k D S A,k F J R,k A A E,k F Q E,k A R G,k E F B,k E F J,k A R Q,k A O G,k E J B,k E L R,k F J A,k B T L,k F J M,k A G B,k D I O,k A L G,k F B R,k B L M,k B O K,k D I G,k A I E,k B E D,k E B G,k B F T,k D S J,k B D K,k D K G,k G F M,k B M B,k E O A,k D E G,k E F F,k E M I,k E G J,k E G K,k B O L,k B O R,k E M D,k F L E,k A O D]),
  ([P M Q T,N E J Q,N B J Q,N B J M,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E O,k G E T,k B L B,k B Q E,k A A F,k A K F,k E R M,k B F O,k B Q F,k D E Q,k D J L,k E F D,k A K E,k B Q M,k E J A,k F J A,k B D M,k F J G,k B Q R,k B O K,k B R K,k B O O,k G F O,k D A K,k D A R,k E F F,k E R J]), ([P A B D,N M Q T,N M Q R,N A J M,N A J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k G E G,k G E T,k A O I,k B Q E,k D T D,k E A A,k E R M,k A F D,k A O G,k E F D,k A F B,k A L G,k D A R,k F T T,k D B F,k E R L,k B R K,k F L Q,k B E M,k E F L,k E I J,k B M B]),
  ([P G K M,N M Q T,N E J Q,N B J Q,N M Q R,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k G E G,k G E O,k G E T,k A O I,k B Q E,k A A F,k E R M,k B M O,k B F O,k F J R,k A A E,k B L I,k E F B,k A O G,k D J L,k B S K,k E J A,k E J B,k E L R,k B T L,k A R S,k G F K,k A G B,k A L G,k B B Q,k B B R,k A I L,k B Q R,k A M G,k F B R,k D S D,k D G L,k D I G,k B E D,k A I E,k A M F,k B M A,k B F T,k D S J,k B G E,k E M B,k E E A,k A G O,k B O K,k F L Q,k E D S,k B M B,k B D K,k E O A,k E A B,k E F F,k E M I,k B J L,k E G K,k F M F,k B O R]), ([P J M Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k G E G,k G F K,k A O I,k B Q E,k A A F,k B F O,k D S G,k F J R,k D G L,k D M G,k D O G,k D R K,k B S K,k G E T,k A D D,k A E I,k A G A,k E L R,k D J L,k G F Q,k A F T,k F B R,k G F R,k A F R,k B B R,k G F S,k B D A,k B R J,k B R K,k F M F,k E E D,k B O R,k E G M]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k G F T,k A O I,k B L B,k B Q E,k B S E,k A J K,k B F O,k B Q F,k F J R,k A A E,k A I R,k B G M,k B L I,k A O G,k D S I,k B F Q,k E J A,k E L B,k B T L,k E L R,k D S A,k B K G,k B M D,k E J D,k A S I,k A M G,k F B I,k D I G,k E L F,k A M F,k B O Q,k A E Q,k B I B,k E J T,k D J L,k A E L,k B B R,k D A K,k D A R,k B G F,k E L I,k E R I,k B M L,k F M D])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N G L O,N B D F] := by by_contra hne; exact p12 ⟨(by cases hv : fn 5 9 11 <;> first | rfl | exact absurd ⟨N G L O, by simp, hv⟩ hne), (by cases hv : fn 1 2 4 <;> first | rfl | exact absurd ⟨N B D F, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N G L O] := ⟨N G L O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 9 11 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [P F G L] := ⟨P F G L, List.Mem.head _, p14⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
    · exact he13
    · exact he14
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3.main

end OMACombCase3


namespace OMACombCase4

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (1573 original clauses, 225
learned clauses, 7947 unit-propagation hints, max 80 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [N Q R S], [P K M O], [N G L O,N B D F], [N G L O], [N F G L]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m3F A B D J, .m1F A B E J, .m1T A B E J, .m3F A B E J, .m3F A B E M, .m3F A B E O,
  .m1F A B F J, .m2F A B J M, .m3F A B J M, .m1F A B M O, .m3F A B M Q, .m1T A D E F, .m3T A D E F, .m2F A D E J,
  .m3F A D E J, .m3F A D E M, .m1T A D F G, .m2F A D F M, .m1F A E F J, .m3F A E F K, .m3F A E J Q, .m3F A F J M,
  .m3F A F J O, .m2F A F M O, .m3F A J K M, .m3F A J M O, .m3F A J M Q, .m3F A J O Q, .m3F A M O Q, .m1F B D E F
]
private def sp1 : List (OrigSpec) := [
  .m2T B D E F, .m3F B D E F, .m1F B D E J, .m2F B D E J, .m3F B D E J, .m2F B D E M, .m3F B D E M, .m1T B D F G,
  .m3F B D F G, .m3T B D F G, .m2F B D F I, .m3F B D F I, .m1F B D F J, .m1F B D F M, .m3T B D G K, .m1F B D J O,
  .m1F B D K M, .m2T B E F G, .m3T B E F G, .m1F B E F I, .m1F B E F J, .m3F B E F K, .m1F B E F O, .m3F B E F O,
  .m2T B E J M, .m3F B E J M, .m3T B E J M, .m3F B E J Q, .m1F B F J M, .m2F B F J M, .m3F B F J M, .m1F B J K M
]
private def sp2 : List (OrigSpec) := [
  .m3F B J K M, .m3F B J K O, .m3F B J K Q, .m1F B J M O, .m3F B J M O, .m3F B J M Q, .m3F B J O Q, .m3F B M O Q,
  .m3F B M O R, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I, .m1F D E F J, .m1T D E F J, .m1F D E F K,
  .m1T D E F K, .m2F D E F K, .m1T D E F M, .m1T D E F Q, .m1F D E G J, .m3F D E G K, .m2T D E G L, .m3F D E G O,
  .m2T D E I L, .m1F D E J M, .m3F D E J M, .m1F D E J O, .m2F D E J O, .m3F D E J O, .m3F D E J Q, .m2T D E K L
]
private def sp3 : List (OrigSpec) := [
  .m1F D E K M, .m1F D F G I, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m2F D F G J, .m3T D F G K, .m1T D F I K,
  .m3F D F I K, .m3T D F I K, .m2F D F I M, .m3F D F I M, .m3T D F I R, .m1F D F J M, .m2F D F J M, .m3F D F J M,
  .m3F D F J Q, .m2T D F K L, .m1F D F K M, .m2F D F K M, .m3F D F K M, .m2F D F K O, .m3F D F K O, .m3T D F K O,
  .m1F D F L M, .m3F D F L M, .m2T D F M O, .m2T D G I L, .m3T D G I L, .m1T D G I O, .m3T D I J K, .m2T D J K L
]
private def sp4 : List (OrigSpec) := [
  .m3T D J K L, .m1F D J K M, .m1F D J K O, .m3F D J K O, .m3F D J L M, .m3F D J M O, .m3T D J M O, .m1T E F G I,
  .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m1T E F G K, .m2F E F G K, .m3T E F G K, .m2F E F G M,
  .m1T E F I K, .m2F E F I K, .m3T E F I K, .m1T E F I M, .m2F E F I M, .m2T E F J K, .m2F E F J M, .m3F E F J M,
  .m2F E F J O, .m2F E F J Q, .m3F E F J R, .m2F E F J S, .m3F E F J S, .m2T E F K L, .m1F E F K M, .m2F E F K M
]
private def sp5 : List (OrigSpec) := [
  .m3F E F K M, .m1F E F K O, .m2F E F K O, .m2T E F K O, .m3F E F K O, .m1F E F K Q, .m2F E F K Q, .m3F E F K Q,
  .m3F E F L M, .m2F E F M O, .m3F E F M O, .m2F E F M Q, .m2F E F Q R, .m2T E G I K, .m2T E G I L, .m2T E G K O,
  .m3T E G L Q, .m2T E I J K, .m2F E I K M, .m3F E I K M, .m1F E I K O, .m2F E I K O, .m2T E I K O, .m3F E I K O,
  .m3T E I K O, .m2F E I K Q, .m3F E I K Q, .m2F E I M Q, .m2T E J K L, .m3T E J K L, .m3F E J K M, .m1F E J K O
]
private def sp6 : List (OrigSpec) := [
  .m2T E J K O, .m3F E J K O, .m3F E J K Q, .m3F E J L O, .m1F E J M O, .m2F E J M O, .m3F E J M O, .m3F E J M S,
  .m2F E J O Q, .m3F E J O Q, .m3T E J Q S, .m3T E K M O, .m2F E K O Q, .m3F E K O Q, .m3F E K O R, .m1F E M O Q,
  .m3F E M O Q, .m3F E M O R, .m2F E O S T, .m3F E O S T, .m1F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K,
  .m1F F G I M, .m1T F G K L, .m2F F G K O, .m2F F G L O, .m3F F G L O, .m1F F G L Q, .m3T F I J K, .m1F F I J M
]
private def sp7 : List (OrigSpec) := [
  .m2F F I J M, .m3T F I K L, .m1F F I K M, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m2F F I K O, .m3F F I K O,
  .m2F F I K Q, .m2F F I K R, .m3F F I L O, .m2T F I L R, .m2F F I M O, .m2F F I O Q, .m3F F I O Q, .m2F F I O R,
  .m3T F I O R, .m2T F J K L, .m3T F J K L, .m3T F J K M, .m3T F J K S, .m1F F J M O, .m2F F J M O, .m3F F J M O,
  .m1F F J M Q, .m3F F J M Q, .m1T F J M S, .m3F F J O Q, .m2T F J Q R, .m3F F J Q S, .m1T F K M O, .m2T F K M O
]
private def sp8 : List (OrigSpec) := [
  .m1F F K M Q, .m2F F K M Q, .m3F F K M Q, .m3F F K M R, .m2F F K O Q, .m1F F K O R, .m2F F K O R, .m3F F K O R,
  .m3T F K O S, .m2T F K R S, .m3F F M O Q, .m2F F M O S, .m3F F M O S, .m3T F M O S, .m2T G I J K, .m3T G I J K,
  .m1F G I J R, .m2T G I K L, .m1T G I K M, .m3T G I K M, .m1T G I K O, .m3T G I K O, .m1T G I L R, .m2T G I L R,
  .m3T G I L R, .m3T G I M O, .m3T G I O R, .m2T G J K L, .m3T G J K L, .m1T G K L Q, .m2F G K L Q, .m3T G L M O
]
private def sp9 : List (OrigSpec) := [
  .m1T G L Q R, .m3T G L Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m1T I J K O, .m2T I J L R, .m3T I J M O,
  .m1T I J M R, .m2T I J O Q, .m2T I J Q R, .m2F I K L O, .m2F I K L R, .m2T I K M O, .m3T I K M O, .m3T I K O Q,
  .m2F I K O R, .m2T I K O R, .m3F I K O R, .m2T I K Q R, .m2T I K R S, .m3T I L Q R, .m3T I M O R, .m2F I M O S,
  .m2T I M Q R, .m2T I O Q R, .m2T J K M O, .m2F J K M Q, .m1F J K M R, .m1F J K M S, .m2F J K M S, .m1F J K M T
]
private def sp10 : List (OrigSpec) := [
  .m1F J K O Q, .m2F J K O Q, .m3F J K O Q, .m3F J K O R, .m2F J K Q S, .m2F J K Q T, .m1F J M O Q, .m2F J M O Q,
  .m3F J M O Q, .m3F J M O R, .m2F J M O S, .m3F J M O S, .m3F J M O T, .m2F J M Q R, .m3F J M Q R, .m2F J M Q S,
  .m3F J O R T, .m2F J O S T, .m1F J Q R S, .m3F J Q R T, .m2F J Q S T, .m3F J Q S T, .m2F K L M Q, .m2F K L R S,
  .m1T K M O Q, .m2F K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m2F K M O S
]
private def sp11 : List (OrigSpec) := [
  .m2T K M O S, .m3T K M O S, .m2T K M R S, .m3F K M R S, .m2F K O Q R, .m2T K O Q R, .m3F K O Q R, .m3T K O Q R,
  .m3T K O Q S, .m3T K O Q T, .m2T K O R S, .m2T K O R T, .m2F K Q R S, .m3F K Q R S, .m2F L M O Q, .m3T L M O Q,
  .m1T L M O R, .m2F L O Q R, .m2T L O Q R, .m3T L O Q R, .m2T L O R S, .m3T L O R S, .m2F L Q R S, .m3F L Q R S,
  .m2T M O Q R, .m2F M O R S, .m3F M O R S, .m2F M R S T, .m2F O Q R S, .m3F O Q R S, .m2F O Q R T, .m2F O Q S T
]
private def sp12 : List (OrigSpec) := [
  .m2T O Q S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D G L,
  .k5 A B D I L, .k5 A B D K L, .k5 A B E F G, .k5 A B E I L, .k5 A B E K L, .k5 A B F I L, .k5 A B G K L, .k5 A B J K L,
  .k5 A D E F G, .k5 A D E G L, .k5 A D E I L, .k5 A D E K L, .k5 A D F K L, .k5 A D G I L, .k5 A D G K L, .k5 A D G L R,
  .k5 A D J K L, .k5 A E F I K, .k5 A E F I L, .k5 A E F I O, .k5 A E F K L, .k5 A E I Q R, .k5 A E J K L, .k5 A F I K L
]
private def sp13 : List (OrigSpec) := [
  .k5 A F J K L, .k5 A G I K L, .k5 A G I O R, .k5 B D F I L, .k5 B D F J K, .k5 B D F K L, .k5 B D F K O, .k5 B D G I K,
  .k5 B D G I L, .k5 B D G K L, .k5 B D G L Q, .k5 B D G L R, .k5 B D I K L, .k5 B D I L Q, .k5 B D I L R, .k5 B D I O R,
  .k5 B D J K L, .k5 B E F G K, .k5 B E F I L, .k5 B E F I R, .k5 B E F K L, .k5 B E F L R, .k5 B E I K L, .k5 B E I L R,
  .k5 B E J K L, .k5 B F J K L, .k5 B F O R S, .k5 B G I K L, .k5 B G I L R, .k5 B J M O Q, .k5 B K M O R, .k5 B K M O S
]
private def sp14 : List (OrigSpec) := [
  .k5 B M O Q R, .k5 D E F G K, .k5 D E F G O, .k5 D E F I K, .k5 D E F I L, .k5 D E F I O, .k5 D E F I Q, .k5 D E F I R,
  .k5 D E F J K, .k5 D E F K L, .k5 D E F L R, .k5 D E F M O, .k5 D E F Q R, .k5 D E G I L, .k5 D E G K L, .k5 D E G L R,
  .k5 D E G O R, .k5 D E G Q R, .k5 D E I K L, .k5 D E I O R, .k5 D E J K L, .k5 D E J O Q, .k5 D E J Q R, .k5 D E K M O,
  .k5 D E K O R, .k5 D E K Q R, .k5 D E M O Q, .k5 D E M O R, .k5 D E M Q R, .k5 D F G K Q, .k5 D F I K L, .k5 D F I K O
]
private def sp15 : List (OrigSpec) := [
  .k5 D F I L R, .k5 D F I O Q, .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K L, .k5 D F K O Q, .k5 D F K O R,
  .k5 D F K O S, .k5 D F K Q R, .k5 D F K R S, .k5 D F K R T, .k5 D F L Q R, .k5 D F M O R, .k5 D G I K L, .k5 D G I L O,
  .k5 D G I L R, .k5 D G I M O, .k5 D G I O R, .k5 D G I R S, .k5 D G K Q R, .k5 D G K R S, .k5 D G L Q R, .k5 D G L R S,
  .k5 D G O Q R, .k5 D G O R T, .k5 D I J K L, .k5 D I K M O, .k5 D I K O R, .k5 D I O Q R, .k5 D J K R S, .k5 D J M Q R
]
private def sp16 : List (OrigSpec) := [
  .k5 D K M O Q, .k5 D K M O R, .k5 D K M Q R, .k5 D L M O R, .k5 D M O R T, .k5 E F I K L, .k5 E F I O R, .k5 E F J K L,
  .k5 E F K M O, .k5 E F K O R, .k5 E F L Q R, .k5 E F M O Q, .k5 E F M O R, .k5 E G I K L, .k5 E G I L R, .k5 E G I O R,
  .k5 E G K M O, .k5 E G K O R, .k5 E G L R S, .k5 E I J K L, .k5 E I K M O, .k5 E J M Q R, .k5 E J O Q R, .k5 E K M O Q,
  .k5 E K M O S, .k5 E K M Q R, .k5 E K O Q R, .k5 E L M O Q, .k5 E M O Q R, .k5 F I J K L, .k5 F I K M O, .k5 F I K O R
]
private def sp17 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S, .k5 F I L R T, .k5 F I M O Q, .k5 F I M O R, .k5 F I O Q R, .k5 F J K M O,
  .k5 F J K R S, .k5 F J M Q R, .k5 F J R S T, .k5 F K M O Q, .k5 F K M O S, .k5 F K O Q R, .k5 F K O R S, .k5 F K O R T,
  .k5 F K Q S T, .k5 F M O Q R, .k5 G I J K L, .k5 G I K M O, .k5 G I K O Q, .k5 G I K O R, .k5 G I K Q R, .k5 G I K R S,
  .k5 G I K R T, .k5 G I L O R, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L R S, .k5 G I L R T, .k5 G I L S T, .k5 G I M O Q
]
private def sp18 : List (OrigSpec) := [
  .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R, .k5 G I O Q R, .k5 G I O R S, .k5 G I Q S T, .k5 G I R S T, .k5 G J R S T,
  .k5 G K M O Q, .k5 G K M O R, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O R S, .k5 G K Q R T, .k5 G K Q S T, .k5 G L M Q R,
  .k5 G L Q R T, .k5 G L R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M Q,
  .k5 I J K O R, .k5 I J K Q R, .k5 I J L M O, .k5 I J M O Q, .k5 I J M O R, .k5 I J M Q R, .k5 I J M R S, .k5 I J O Q R
]
private def sp19 : List (OrigSpec) := [
  .k5 I J O Q T, .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M R S, .k5 I K O Q R,
  .k5 I K O R S, .k5 I K R S T, .k5 I L R S T, .k5 J M O Q R, .k5 J M Q R T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T,
  .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T, .k5 K O Q S T,
  .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k6 A B D E F J, .k6 A B D E G J, .k6 A B D E I J
]
private def sp20 : List (OrigSpec) := [
  .k6 A B D E J M, .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E K M, .k6 A B D E M O, .k6 A B D E M Q,
  .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E O S, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T,
  .k6 A B D F I J, .k6 A B D F I K, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J S, .k6 A B D G I J, .k6 A B D I J M, .k6 A B D J M Q,
  .k6 A B D J M S, .k6 A B D J O Q, .k6 A B D J O S, .k6 A B D M O S, .k6 A B E F J M, .k6 A B E F J T, .k6 A B E F M S, .k6 A B E I J M
]
private def sp21 : List (OrigSpec) := [
  .k6 A B E I K M, .k6 A B E J K M, .k6 A B E J Q R, .k6 A B E J Q S, .k6 A B E J Q T, .k6 A B E J S T, .k6 A B E M O Q, .k6 A B E M O S,
  .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M Q T, .k6 A B E M R S, .k6 A B E M S T, .k6 A B E O S T, .k6 A B E Q S T, .k6 A B J M O Q,
  .k6 A B J M O S, .k6 A B J M R S, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B M O Q R,
  .k6 A B M O Q S, .k6 A B M O Q T, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M Q S T, .k6 A B M R S T, .k6 A B O Q R S, .k6 A B Q R S T
]
private def sp22 : List (OrigSpec) := [
  .k6 A D E F I J, .k6 A D E F J M, .k6 A D E F J Q, .k6 A D E F J T, .k6 A D E F K M, .k6 A D E F K R, .k6 A D E F O Q, .k6 A D E G I J,
  .k6 A D E I J M, .k6 A D E I J Q, .k6 A D E I J T, .k6 A D E J K M, .k6 A D E J M Q, .k6 A D E J M T, .k6 A D E J O Q, .k6 A D E J O S,
  .k6 A D E J Q R, .k6 A D E J Q T, .k6 A D E J S T, .k6 A D E K O Q, .k6 A D E M Q S, .k6 A D E M Q T, .k6 A D E O S T, .k6 A D E Q R S,
  .k6 A D F I J M, .k6 A D F I J O, .k6 A D F I J Q, .k6 A D F I J S, .k6 A D F I O S, .k6 A D F J M O, .k6 A D F J O Q, .k6 A D F J O S
]
private def sp23 : List (OrigSpec) := [
  .k6 A D F J Q S, .k6 A D F M O Q, .k6 A D F M Q S, .k6 A D F M S T, .k6 A D F Q R S, .k6 A D G I J M, .k6 A D J M O Q, .k6 A D J O S T,
  .k6 A E F J O Q, .k6 A E F K M Q, .k6 A E F K O Q, .k6 A E F M O Q, .k6 A E F M O S, .k6 A E J K O Q, .k6 A E J M O Q, .k6 A E J M O S,
  .k6 A E J M R S, .k6 A E J Q R S, .k6 A E M O R S, .k6 A E O Q R S, .k6 A E Q R S T, .k6 A F G I J M, .k6 A F G I J O, .k6 A F G I K M,
  .k6 A F I J M S, .k6 A F J M O Q, .k6 A F J M O S, .k6 A F J M R S, .k6 A F J Q R S, .k6 A J M O Q S, .k6 A J M O Q T, .k6 A J M O R S
]
private def sp24 : List (OrigSpec) := [
  .k6 A J M O S T, .k6 A J M R S T, .k6 A J O Q R S, .k6 A J Q R S T, .k6 A M O Q R S, .k6 A M Q R S T, .k6 B D E F I J, .k6 B D E F J M,
  .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T, .k6 B D E F K M, .k6 B D E F K O, .k6 B D E F M O,
  .k6 B D E F M Q, .k6 B D E F O Q, .k6 B D E F O S, .k6 B D E G I J, .k6 B D E I K M, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J M O,
  .k6 B D E J M Q, .k6 B D E J M T, .k6 B D E J O Q, .k6 B D E J O R, .k6 B D E J O S, .k6 B D E J Q R, .k6 B D E J Q S, .k6 B D E J Q T
]
private def sp25 : List (OrigSpec) := [
  .k6 B D E J S T, .k6 B D E K O Q, .k6 B D E M O Q, .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D F G I M, .k6 B D F G L O, .k6 B D F I J M,
  .k6 B D F I J Q, .k6 B D F I J S, .k6 B D F I J T, .k6 B D F I K M, .k6 B D F I K O, .k6 B D F I R S, .k6 B D F J M O, .k6 B D F J M Q,
  .k6 B D F J M S, .k6 B D F J M T, .k6 B D F J O Q, .k6 B D F J O S, .k6 B D F J Q S, .k6 B D F J R S, .k6 B D F J S T, .k6 B D F K M Q,
  .k6 B D F K M S, .k6 B D F K M T, .k6 B D F K O Q, .k6 B D F M O Q, .k6 B D F M O S, .k6 B D F M Q S, .k6 B D F M Q T, .k6 B D F M R S
]
private def sp26 : List (OrigSpec) := [
  .k6 B D F M S T, .k6 B D F Q S T, .k6 B D G I J S, .k6 B D I O R S, .k6 B D J K O Q, .k6 B D J M O Q, .k6 B D M O R S, .k6 B D O Q R S,
  .k6 B E F G L O, .k6 B E F I J M, .k6 B E F I K O, .k6 B E F J O S, .k6 B E F K M Q, .k6 B E F K M S, .k6 B E F K O Q, .k6 B E F K Q S,
  .k6 B E F M O Q, .k6 B E F M O S, .k6 B E I K O Q, .k6 B E I K O S, .k6 B E J K O Q, .k6 B E J M O Q, .k6 B E J M O S, .k6 B E J M R S,
  .k6 B E J O Q S, .k6 B E J O R S, .k6 B E M O R S, .k6 B E M Q R S, .k6 B E M Q S T, .k6 B E O Q R S, .k6 B E Q R S T, .k6 B F I K O Q
]
private def sp27 : List (OrigSpec) := [
  .k6 B F I K O S, .k6 B F M O Q T, .k6 B F M O S T, .k6 B J K O Q S, .k6 B J K O R S, .k6 B J K R S T, .k6 B J M O Q S, .k6 B J M O Q T,
  .k6 B J M O R S, .k6 B J M O S T, .k6 B J M R S T, .k6 B J O Q R S, .k6 B J O Q S T, .k6 B J Q R S T, .k6 B M O Q R S, .k6 B M Q R S T,
  .k6 D E J M O S, .k6 D F G I J M, .k6 D F G I J O, .k6 D G L O R S, .k6 D G L O R T, .k6 D J M O R S, .k6 D J M Q R S, .k6 D M O Q R S,
  .k6 E F G I J M, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K O Q, .k6 E F I K O S, .k6 E F K M R S, .k6 E F K M S T, .k6 E F K O R S
]
private def sp28 : List (OrigSpec) := [
  .k6 E F K O S T, .k6 E F K R S T, .k6 E F M O Q S, .k6 E F M O Q T, .k6 E F M O R S, .k6 E F M O S T, .k6 E F M Q R S, .k6 E F M Q S T,
  .k6 E F O Q R S, .k6 E F Q R S T, .k6 E I K Q R S, .k6 E I O R S T, .k6 E J K O Q S, .k6 E J K O R S, .k6 E J K Q R S, .k6 E J K R S T,
  .k6 E J M O Q R, .k6 E J M O Q S, .k6 E J M O Q T, .k6 E J M O R S, .k6 E J M O S T, .k6 E J M R S T, .k6 E J O Q R S, .k6 E J O Q S T,
  .k6 E J O R S T, .k6 E J Q R S T, .k6 E K Q R S T, .k6 E M O Q R S, .k6 E M Q R S T, .k6 F G I J M O, .k6 F G I J M Q, .k6 F G I J O Q
]
private def sp29 : List (OrigSpec) := [
  .k6 F G I K M Q, .k6 F G I K O Q, .k6 F G K O S T, .k6 F G L O R S, .k6 F I K R S T, .k6 F I M O Q T, .k6 F J Q R S T, .k6 F K O Q R S,
  .k6 F M O Q S T, .k6 F M Q R S T, .k6 J K O Q R S, .k6 J K O Q S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J M O Q R S, .k6 J M O Q S T,
  .k6 J M O R S T, .k6 J M Q R S T, .k6 J O Q R S T, .k6 K O Q R S T, .j44 A G B F D E, .j44 A G E F B D, .j44 A I B F D E, .j44 A I E F B D,
  .j44 A I E F D G, .j44 A J B D G I, .j44 A J B E F I, .j44 A J B E G I, .j35 A J B B D E, .j35 A J B B D F, .j35 A J B D E F, .j35 A J B D E G
]
private def sp30 : List (OrigSpec) := [
  .j35 A J B D E I, .j35 A J B D G I, .j35 A J B E F I, .j35 A J E B D F, .j35 A J E B D I, .j35 A J E B G I, .j35 A J E D F I, .j35 A J E D G I,
  .j35 A K J B D I, .j44 A M B D F J, .j44 A M B D G I, .j44 A M B E F J, .j44 A M B J G I, .j44 A M D E G I, .j35 A M B D E J, .j35 A M B G I J,
  .j35 A M E B D J, .j35 A M J B D E, .j35 A M J B D I, .j35 A M J B E F, .j35 A M J B E K, .j35 A M J B F K, .j35 A M J D E F, .j35 A M J D E I,
  .j35 A M J D E K, .j35 A M J D E L, .j35 A M J D F I, .j35 A M J D G I, .j35 A M J E F K, .j35 A M J E I K, .j35 A O B B E J, .j35 A O B D E J
]
private def sp31 : List (OrigSpec) := [
  .j35 A O B F J M, .j35 A O E B D J, .j35 A O J B D E, .j35 A O J B D F, .j35 A O M B D E, .j35 A O M B E J, .j35 A O M B J K, .j35 A O M E F K,
  .j35 A O M E J K, .j35 A Q B B E J, .j35 A Q B D E J, .j35 A Q B D E M, .j35 A Q B D F J, .j35 A Q B F J M, .j35 A Q E B D J, .j35 A Q J B D E,
  .j35 A Q J B D F, .j35 A Q J B E I, .j35 A Q J B E M, .j35 A Q J B E O, .j35 A Q J D E K, .j35 A Q J D E O, .j35 A Q J D F M, .j35 A Q J E F K,
  .j35 A Q J E F M, .j35 A Q M B D E, .j35 A Q M B E J, .j35 A Q M D E J, .j35 A Q M D F J, .j35 A Q M E J K, .j35 A Q M E K O, .j35 A Q M G I J
]
private def sp32 : List (OrigSpec) := [
  .j44 B G E F D E, .j44 B I E F D G, .j35 B J E D F I, .j35 B J E D G I, .j35 B K E D F I, .j35 B K F D E G, .j35 B K F D G I, .j35 B K J D E G,
  .j35 B K J D E I, .j35 B K J D F I, .j35 B K J D G I, .j44 B L J K D E, .j44 B M D J G K, .j44 B M D J J K, .j44 B M E I D K, .j44 B M E J D F,
  .j44 B M E J G I, .j44 B M E J J K, .j35 B M E D F I, .j35 B M E D F J, .j35 B M E D F K, .j35 B M E F I K, .j35 B M E G I J, .j35 B M F D E K,
  .j35 B M J D E F, .j35 B M J D E G, .j35 B M J D E I, .j35 B M J D E J, .j35 B M J D E K, .j35 B M J D F I, .j35 B M J D F K, .j35 B M J D G I
]
private def sp33 : List (OrigSpec) := [
  .j35 B M J D G K, .j35 B M J D I K, .j35 B M J D J K, .j35 B M J E F K, .j35 B M J E J K, .j35 B M J F G I, .j35 B M J F G L, .j35 B M J F I K,
  .j44 B O E K D I, .j44 B O F I D G, .j44 B O F K D G, .j44 B O F K D I, .j35 B O E D F J, .j35 B O E F J M, .j35 B O J D E F, .j35 B O J D E K,
  .j35 B O J D F I, .j35 B O J D F M, .j35 B O J E F K, .j35 B O M D F I, .j35 B O M D F J, .j35 B O M D F K, .j35 B O M D F L, .j35 B O M E F K,
  .j35 B O M E F L, .j35 B O M E J K, .j35 B O M F G L, .j35 B Q E D F J, .j35 B Q E D M O, .j35 B Q E F M O, .j35 B Q E J M O, .j35 B Q J D E F
]
private def sp34 : List (OrigSpec) := [
  .j35 B Q J D E M, .j35 B Q J D F M, .j35 B Q J D F O, .j35 B Q J D K M, .j35 B Q J D M O, .j35 B Q J E F K, .j35 B Q J E K O, .j35 B Q J F K M,
  .j35 B Q M D E J, .j35 B Q M D F I, .j35 B Q M D F J, .j35 B Q M D F K, .j35 B Q M D F O, .j35 B Q M E F I, .j35 B Q M E K O, .j35 B Q M J K O,
  .j35 B Q O D F J, .j35 B Q O D F M, .j35 B Q O E F K, .j35 B Q O F J M, .j35 B R Q D F J, .j35 B R Q D F K, .j35 B R Q D F M, .j35 B R Q E F K,
  .j35 B R Q E I K, .j35 B R Q F J M, .j35 D J E F G I, .j44 D L J K F G, .j44 D M E F F K, .j44 D M E F G I, .j44 D M E I F K, .j44 D M E J F K
]
private def sp35 : List (OrigSpec) := [
  .j44 D M E J G I, .j44 D M E J G K, .j44 D M E J G L, .j35 D M E F G K, .j35 D M E F G L, .j35 D M E F I J, .j35 D M E G I J, .j35 D M E G I K,
  .j35 D M J F G L, .j35 D M J F I K, .j35 D M J G I K, .j44 D O E F F K, .j44 D O E F G L, .j44 D O E I G L, .j44 D O E J G L, .j44 D O E K G L,
  .j44 D O E M F I, .j44 D O E M F K, .j44 D O E M G I, .j44 D O E M G K, .j44 D O E M G L, .j44 D O E M J K, .j44 D O F I G L, .j44 D O F K G L,
  .j44 D O F M G K, .j44 D O F M G L, .j44 D O I M G K, .j44 D O K M G L, .j35 D O E G I K, .j35 D O M F G L, .j35 D O M F I K, .j44 D Q E M F K
]
private def sp36 : List (OrigSpec) := [
  .j44 D Q E M I O, .j44 D Q E O F K, .j44 D Q E O G L, .j44 D Q E O I K, .j44 D Q E O I L, .j44 D Q F M G L, .j44 D Q F O I K, .j44 D Q J O F K,
  .j44 D Q J O I K, .j44 D Q M O G L, .j44 D Q M O I K, .j35 D Q E F J M, .j35 D Q E F J O, .j35 D Q E F K M, .j35 D Q E F K O, .j35 D Q E F M O,
  .j35 D Q E G K M, .j35 D Q E G L O, .j35 D Q E I K O, .j35 D Q E J K O, .j35 D Q E J M O, .j35 D Q F G L O, .j35 D Q O F G L, .j44 D R E O I K,
  .j44 D R E Q F K, .j44 D R E Q I K, .j44 D R F K G L, .j44 D R F M G L, .j44 D R F O G L, .j44 D R F Q I K, .j44 D R J O G L, .j44 D R J O I K
]
private def sp37 : List (OrigSpec) := [
  .j44 D R J Q I K, .j44 D R M O G L, .j44 D S E F F J, .j44 D S F R I K, .j35 D S E F J M, .j35 D S E I K O, .j35 D S E J M O, .j35 D S E J M R,
  .j35 D S E J O Q, .j35 D S E J O R, .j35 E K J F G I, .j44 E L J K F G, .j44 E M F I G K, .j35 E M F G I K, .j35 E M J F G I, .j35 E M J F G K,
  .j35 E M J F G L, .j35 E M J F I K, .j35 E M J F K L, .j35 E M J G I K, .j44 E O F K G I, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L,
  .j44 E O F M I L, .j44 E O I M F K, .j44 E O I M G K, .j44 E O J M F K, .j44 E O J M G K, .j35 E O J F G L, .j35 E O J F I K, .j35 E O J G I K
]
private def sp38 : List (OrigSpec) := [
  .j35 E O M F G L, .j35 E O M F I J, .j35 E O M F I K, .j35 E O M F I L, .j35 E O M F K L, .j35 E O M G I J, .j35 E O M G I K, .j44 E Q F M G O,
  .j44 E Q F M I O, .j44 E Q F O G K, .j44 E Q F O G L, .j44 E Q J K K O, .j44 E Q J M K O, .j44 E Q J O F K, .j44 E Q J O F L, .j44 E Q J O I K,
  .j44 E Q J O I L, .j44 E Q J O K O, .j44 E Q K O I K, .j44 E Q M O F I, .j44 E Q M O F K, .j44 E Q M O I K, .j44 E Q M O I L, .j35 E Q F G I M,
  .j35 E Q J F I M, .j35 E Q J F I O, .j35 E Q J F J M, .j35 E Q J F K M, .j35 E Q J F K O, .j35 E Q J F M O, .j35 E Q J G I O, .j35 E Q J G K O
]
private def sp39 : List (OrigSpec) := [
  .j35 E Q J I K O, .j35 E Q J I M O, .j35 E Q J J M O, .j35 E Q M F I K, .j35 E Q M F I O, .j35 E Q M F J M, .j35 E Q M F J O, .j35 E Q M F K O,
  .j35 E Q M G I J, .j35 E Q M G L O, .j35 E Q M J K O, .j35 E Q O F G L, .j44 E R F I I K, .j44 E R F I K O, .j44 E R F K K O, .j44 E R F Q G I,
  .j44 E R F Q G K, .j44 E R F Q I K, .j44 E R F Q K O, .j44 E R I Q F K, .j44 E R J M K O, .j44 E R J O F I, .j44 E R J O F K, .j44 E R J Q F I,
  .j44 E R J Q F J, .j44 E R J Q F K, .j44 E R J Q I K, .j44 E R J Q K O, .j44 E R K O I K, .j44 E R M O G L, .j44 E R M O J K, .j44 E R M Q F K
]
private def sp40 : List (OrigSpec) := [
  .j44 E R M Q I K, .j44 E R M Q J K, .j44 E R M Q K O, .j44 E R O Q I K, .j35 E R M G I K, .j35 E R Q F K M, .j35 E R Q F K O, .j35 E R Q F M O,
  .j35 E R Q G I K, .j35 E R Q J M O, .j44 E S J M F M, .j35 E S J F K M, .j35 E S J F K O, .j35 E S J F K Q, .j35 E S J F M O, .j35 E S J F M Q,
  .j35 E S J F M R, .j35 E S J F O R, .j35 E S J I K O, .j35 E S J I K Q, .j35 E S J I O Q, .j35 E S J J M O, .j35 E S J K O R, .j35 E S J M O Q,
  .j35 E S J M O R, .j35 E S J M Q R, .j35 E S J O Q R, .j35 E S M F I O, .j35 E S M F I Q, .j35 E S M F J M, .j35 E S M F K M, .j35 E S M F K Q
]
private def sp41 : List (OrigSpec) := [
  .j35 E S M F O R, .j35 E S M I K O, .j35 E S M I K R, .j35 E S M J K O, .j35 E S M J K R, .j35 E S M J O Q, .j35 E S M J O R, .j35 E S M O Q R,
  .j35 E S O F M R, .j35 E S O J M O, .j35 E S O J M R, .j35 E S O M Q R, .j35 E S Q F K M, .j35 E S Q F M O, .j35 E S Q F M R, .j35 E S Q J M O,
  .j35 E S Q J M R, .j35 E S Q M O R, .j35 E T J F M Q, .j35 E T J K R S, .j35 E T J M O Q, .j35 E T J M O S, .j35 E T J Q R S, .j35 E T M J O Q,
  .j35 E T M J O S, .j35 E T M Q R S, .j35 E T Q J M O, .j35 E T Q M R S, .j35 E T Q O R S, .j35 E T S J M O, .j35 E T S M O R, .j35 E T S M Q R
]
private def sp42 : List (OrigSpec) := [
  .j35 E T S O Q R, .j44 F L J K G I, .j44 F L J K G K, .j44 F L J K I K, .j44 F M J K G I, .j35 F M J G I K, .j44 F O I K G L, .j44 F O I M G K,
  .j44 F O I M G L, .j44 F O J K G L, .j44 F O J L G L, .j44 F O J M G L, .j44 F O K M G L, .j44 F O L M G L, .j35 F O J G I K, .j35 F O M G I J,
  .j35 F O M G I K, .j44 F Q I M G L, .j44 F Q I O G L, .j44 F Q J K G L, .j44 F Q J K I L, .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J M M O,
  .j44 F Q J O G I, .j44 F Q J O G L, .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q J O M O, .j44 F Q K O G L, .j44 F Q K O I L, .j44 F Q M O G L
]
private def sp43 : List (OrigSpec) := [
  .j44 F Q M O I L, .j44 F Q M O K L, .j35 F Q J G I K, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J I K M,
  .j35 F Q J I K O, .j35 F Q J I M O, .j35 F Q M G I O, .j35 F Q M G L O, .j44 F R I K G L, .j44 F R I M G L, .j44 F R I O G L, .j44 F R J K G L,
  .j44 F R J K I L, .j44 F R J M G L, .j44 F R J M I L, .j44 F R J O G L, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J Q G L, .j44 F R J Q I K,
  .j44 F R J Q I L, .j44 F R J Q I O, .j44 F R J Q K M, .j44 F R J Q K O, .j44 F R J Q M O, .j44 F R K O G I, .j44 F R K O G L, .j44 F R K O I K
]
private def sp44 : List (OrigSpec) := [
  .j44 F R K O I L, .j44 F R K Q G L, .j44 F R K Q I K, .j44 F R M O G L, .j44 F R M O I L, .j44 F R M Q G L, .j44 F R M Q I K, .j44 F R M Q I L,
  .j44 F R M Q I O, .j44 F R O Q G L, .j44 F R O Q I L, .j35 F R J G I K, .j35 F R J G L O, .j35 F R M G I J, .j35 F R Q G K O, .j35 F R Q G L O,
  .j35 F R Q I K M, .j44 F S I M M O, .j44 F S I Q Q R, .j44 F S J K I R, .j44 F S J R I L, .j44 F S K Q I R, .j44 F S M R I L, .j35 F S J G I J,
  .j35 F S J G I M, .j35 F S J G K M, .j35 F S J G O R, .j35 F S J G Q R, .j35 F S J I K O, .j35 F S J I K Q, .j35 F S J I L R, .j35 F S J I M O
]
private def sp45 : List (OrigSpec) := [
  .j35 F S J I M Q, .j35 F S J I M R, .j35 F S J I O Q, .j35 F S J I O R, .j35 F S J K M Q, .j35 F S J K O R, .j35 F S J M O Q, .j35 F S J M O R,
  .j35 F S J M Q R, .j35 F S J O Q R, .j35 F S M I L R, .j35 F S Q I L R, .j35 F T J I K M, .j35 F T J I M Q, .j35 F T J K M Q, .j35 F T J K M S,
  .j35 F T J K O S, .j35 F T J K Q S, .j35 F T J K R S, .j35 F T J M O Q, .j35 F T J M O S, .j35 F T J M Q S, .j35 F T J Q R S, .j44 G O I M K L,
  .j44 G R I O K L, .j44 I Q J M K O, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R J Q K O, .j44 I R J Q M O, .j44 I S J K L R, .j44 I S J M K M
]
private def sp46 : List (OrigSpec) := [
  .j44 I S J M K O, .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J O L R, .j44 I S J O M R, .j44 I S J Q L R, .j44 I S J Q M O,
  .j44 I S J Q M R, .j44 I S K M O R, .j44 I S K O L R, .j44 I S K Q O R, .j44 I S O Q L R, .j35 I S J K O R, .j35 I S J L Q R, .j35 I S J M O Q,
  .j35 I S J M O R, .j35 I S J M Q R, .j35 I S J O Q R, .j44 I T J M O Q, .j44 I T J M Q S, .j44 I T J Q M O, .j44 I T J S M O, .j44 I T M Q R S,
  .j44 I T M S O R, .j44 I T O Q R S, .j44 I T O S Q R, .j35 I T J K R S, .j35 I T J M O Q, .j35 I T J M O S, .j35 I T J Q R S, .j44 J R M Q K O
]
private def sp47 : List (OrigSpec) := [
  .j44 J R O Q M O, .j44 J S M O K R, .j44 J S M O Q R, .j44 J S M Q K R, .j44 J S M Q L R, .j44 J S M Q O R, .j44 J S O Q M O, .j44 J S O Q Q R,
  .j35 J S M K O Q, .j35 J S M K O R, .j35 J S M K Q R, .j35 J S M O Q R, .j35 J S O M Q R, .j35 J S Q M O R, .j44 J T M Q R S, .j44 J T M S Q R,
  .j44 J T Q S M O, .j44 J T Q S O R, .j35 J T M K O Q, .j35 J T M K O S, .j35 J T M K Q S, .j35 J T M K R S, .j35 J T M O Q S, .j35 J T M O R S,
  .j35 J T M Q R S, .j35 J T Q K R S, .j35 J T Q M O Q, .j35 J T Q M O R, .j35 J T Q M O S, .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T S K O R
]
private def sp48 : List (OrigSpec) := [
  .j35 J T S M O Q, .j35 J T S M O R, .j35 J T S M Q R, .j35 J T S O Q R, .j44 K Q M O L M, .j44 K R M O L Q, .j44 K R M Q L O, .j44 K S M O L R,
  .j44 K S M O O R, .j44 K S M O Q R, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S O Q L R, .j35 K S M L Q R, .j44 K T M O L R, .j44 K T M O Q R,
  .j44 K T M O R S, .j44 K T M Q L S, .j44 K T M Q R S, .j44 K T M R R S, .j44 K T M S L R, .j44 K T O Q L R, .j44 K T O Q L S, .j44 K T O Q R S,
  .j44 K T O R L Q, .j44 K T O R L R, .j44 K T O R L S, .j44 K T O R R S, .j44 K T O S L R, .j44 K T O S Q R, .j44 K T Q S L R, .j35 K T M L R S
]
private def sp49 : List (OrigSpec) := [
  .j35 K T Q L R S, .j44 L S M O Q R, .j44 L T O Q R S, .j35 M T Q O R S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))))) (.node (.node (.node (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))) (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30)))) (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))) (.node (.node (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39))) (.node (.leaf sp40) (.node (.leaf sp41) (.leaf sp42)))) (.node (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k D F B,k D B I,k D J Q,k G G K,k E O J,k E O S,k E O M,k G G S,k G G M,k D D L,k D I S,k A M I,k E M I,k I A G,k A M G,k A Q S,k E D K,k B S E]), ([P D F I,N K O Q,P E F K,N D F K,P R S T,P B E J,P A B E,N J M T,N J M Q,P B D F,N B M O],[k A A A,k A A B,k A A M,k F F D,k D D Q,k I A J,k A A E,k E E I,k D E G,k D I Q,k G S D,k E B F,k I D I,k F A L,k B T L,k G A K]),
  ([N K O Q,N B E F,P R S T,N K M Q,P D F M,P B D F,P A B M,N J M T,N J M Q,N E M O,P E F K,N D F K,P B E J,P A B E,N B M O,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k B T G,k I E G,k B E D,k D I D,k D I F,k D I G,k B T F,k G G A,k B L F,k I A J,k A A E,k B E B,k F R E,k B L E,k B Q T,k D J I,k B S R,k B M E,k I E F,k B G J,k F R B,k I B O,k F Q M,k B Q B,k D F O,k A F K,k G J T,k G K J,k I A F,k E T O,k F A O,k B T L,k D Q S,k E B F,k F I E,k G A S,k D O L,k G T R,k I D A,k G M E,k D F R]), ([P G K O,N B M O,P R S T,N D E F,N E M O,P B D F,N J M Q,P D F M,P A F M,P A B M,N J M T,P B E J,N E J O,N E F G,N F Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k A G M,k B R A,k B R B,k B E D,k D D Q,k D I G,k B A B,k B T F,k G G A,k A A E,k G G K,k G L R,k A S L,k B E B,k B A A,k B R Q,k B Q T,k D D G,k F F F,k B R K,k B G J,k B F T,k B M E,k F F I,k F Q M,k B F M,k B L L,k A F K,k I E I,k D T L,k F S O,k F T I,k E T K,k D O J,k D O K,k D O L,k D Q S,k D I Q,k G T R,k I D A,k I D B,k F I E,k D S J,k D F R,k B T L,k B S R,k G M E,k G A G,k B M L,k G T F,k E K M,k D J J]),
  ([N K O R,N D F K,P R S T,N K M Q,P D E M,N E J O,P E F K,N J M T,N G K O],[k A A J,k A A M,k A A R,k A A S,k B T I,k D G O,k A A E,k F Q Q,k E B R,k I A I,k D G M,k B L T,k G A G,k F T I,k B T L,k D S F,k I D B]), ([P K O R,N J Q R,P R S T,P E K O,P D E J,N J M Q],[k A A J,k A A K,k A A M,k A A R,k A A S,k G A M,k G G K,k F G J,k G S S,k E J S]),
  ([N D F I,N K R S,N F K O,N K O S,N F I R],[k B B J,k B T J,k A J O,k B T E,k B B K,k A J I,k B F E,k F O D]), ([P D F I,N B E K,P K O Q,N J M Q,P B D F,N K O R],[k A A A,k A A B,k F B E,k D D Q,k D D S,k E E I,k G Q K]),
  ([P M Q R,N O Q T,P R S T,P K O Q,N J M Q,P B D F,N J Q R,N D E F,N K Q R,P E K O,P D E J,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k F R O,k A G R,k I E L,k D I K,k B A B,k G G A,k E B F,k E J S,k E O K,k D R Q,k B G A,k B A A,k F A M,k F A R,k F G L,k F G R,k G J M,k D R R,k A S K,k B R K,k G K G,k I E O,k I E B,k G J E,k A D F,k D A I,k D F O,k D G O,k F K G,k G K J,k I A I,k B M L,k F S K,k G A F,k G S K,k B T E]), ([N F K O,N O Q T,N K M Q,P R S T,P D E M,N D F I,N E J O,N D E F,N F J O,N J M T,P E I O,P B D F,N K O R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k B T I,k D E R,k D E S,k D I J,k D I F,k G G A,k F Q Q,k G G O,k E L M,k I A I,k B L A,k B L T,k E F K,k B T B,k I A D,k I D S,k D F O,k G K F,k B R E,k G A F,k B T E,k I E M,k G S K,k I D B,k F T E,k D S F]),
  ([P K O Q,N D E F,P R S T,N E J O,N E M O,P B D F,N J M Q,P D E M,P D E J,P A D E,N J M T,P E K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k A I B,k A G R,k A B T,k A D A,k A Q S,k A Q T,k A R Q,k F R O,k F S A,k B E D,k D D D,k D D Q,k D I G,k B A B,k G G A,k I A J,k F Q Q,k A B S,k A D D,k B Q J,k F R M,k I A B,k E M L,k E R R,k F D M,k E F B,k B E B,k B A A,k I E L,k B F M,k I E Q,k B R K,k D I Q,k A O F,k D R J,k E E I,k E L K,k B S B,k B S R,k A Q E,k I E R,k D T L,k E F L,k E G R,k F S O,k F T I,k I E K,k B L L,k E T L,k D S F,k I E J,k A B D,k D Q S,k G T R,k I D A,k I D B,k A G D,k F I E,k D F R,k B T L,k G M E,k G A G,k B M L,k D Q D,k E K M,k D J J]), ([P F I K,P D F M,P B D F,P A B M,P R S T,N K O Q,N D E F,N E M O,N J M Q,P A F M,N J M T,P B E J,N E J O,N E F G,N F M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A G M,k D I F,k D I G,k B A B,k B T F,k G G A,k B L F,k I A J,k A A E,k B A A,k B R Q,k B L E,k B J I,k D D O,k D G M,k D J I,k B R K,k I E F,k B J F,k F Q R,k F Q S,k I B O,k B R E,k B R G,k D F G,k D F O,k A T J,k G K J,k G L E,k A O I,k F G L,k E L K,k A B O,k I E J,k D Q S,k A G J,k D Q K,k F I G,k D Q Q,k I D G,k G M G,k D F R]),
  ([P E J M,P E K O,P B E J,N E J O,N E F G,P D E J,P R S T,P A E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k A R E,k A R G,k A I L,k B E D,k D D Q,k D K T,k E D J,k E D K,k B A B,k B M T,k B T F,k D B I,k B L F,k A A E,k G G M,k B E B,k B A A,k B L E,k D D O,k A D I,k A J S,k E B I,k A G M,k B L T,k B R K,k A G L,k E R R,k A O A,k B L G,k A O K,k I E S,k D G M,k I E T,k B S R,k E E I,k D I Q,k G S E,k D Q M,k A G I,k F G K,k I E J,k G M B]), ([N A B J,N J Q R,P D E J,P A D E,P I K R,P R S T,P B F I,N E F G,P A E J],[k A A A,k A A B,k A A M,k A B D,k B E D,k D D D,k B L L,k B E B,k E Q T,k A F D,k B S B,k F I J,k G A L,k D Q S,k E T L]),
  ([N J Q R,N K R S,P D E J,P E F K,N E J O,P R S T,P G K O,P B D F,P D F I,P J M O,P A D E,P I K R,N E F G,P A E J],[k A A A,k A A B,k A A M,k A A O,k A A R,k A A S,k A E M,k A L R,k D D Q,k A A E,k G G O,k A E L,k E E J,k F B B,k D J Q,k I F B,k D O S,k F D Q,k F D R,k F E D,k G G I,k B T L,k B L L,k G Q Q,k G A G,k G A K,k D J T,k D O E,k I A R]), ([N K R S,N L R S,N E F G,P G K O,P B D F,P D F I,P R S T,P D E J,N E J O,P J M O,P A E J,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D E B,k B E D,k D D Q,k A A F,k A E E,k B A B,k A A E,k G G O,k B E B,k D L T,k E E L,k D I L,k B A A,k D D G,k D J Q,k D B F,k G S R,k A S K,k B G G,k E G F,k E B G,k E Q A,k A L E,k B L T,k B R K,k A K S,k I F D,k B L K,k D R T,k E B D,k E J Q,k F S M,k A G F,k D B B,k F D Q,k F D R,k F E D,k G G I,k B T L,k B L L,k F T A,k G A D,k F B R,k F A A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N K O Q,P B D F,P D F I,P R S T,N E F G,P D E J,N E J O,P A E J,N E J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B E D,k D D Q,k D I F,k B A B,k B L F,k A A E,k B E B,k E E L,k B A A,k B L E,k D E Q,k D G M,k D J I,k D J Q,k I E F,k E E O,k B J J,k I B O,k D B F,k E B G,k B R K,k F Q M,k I F E,k B J L,k I D I,k E O T,k E J I,k G S O,k F D Q,k D E F]), ([N B J M,N I K R,P D E J,P K O Q,P M O T,P D F I,P B D F],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k F D Q,k B E D,k D D Q,k B A B,k G G O,k G G J,k B E B,k E E J,k B A A,k A T B,k F D R,k B E Q,k G S F,k D B F,k B F B,k E D S,k E B G,k B T I,k B R K,k F S O]),
  ([P K R S,P B D F,P D F I,N M Q R,P K O Q,P R S T,N E F G,P A D E,P A E J,P J M O,P D E J],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k A E M,k B E D,k D D D,k D D Q,k B A B,k D B I,k E Q D,k B F L,k I B T,k G G O,k A E L,k B E B,k E E L,k B A A,k D J Q,k G S M,k I F G,k D O S,k A B D,k B L S,k E Q R,k E Q T,k B L L,k E J F,k B R K,k B S B,k A F D,k B G D,k E G O,k E I B,k D J F,k D D S,k E E M]), ([P B J M,N F J M,N M Q R,N K R S,P D E J,P A D E,P R S T,P B F I,N E F G,P A E J],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k D E K,k B A B,k D B I,k G G A,k A A E,k G G M,k G G O,k A G F,k D R O,k B A A,k A L L,k D J Q,k E J Q,k D O S,k A B D,k E Q R,k E Q S,k I F B,k B L L,k B R K,k B R Q,k D F I,k E G O,k F Q D,k D J F]),
  ([N J Q R,P J O R,P R S T,P D E J,P F K R,P E F K,N I J Q,P I M O],[k A A J,k A A O,k G A K,k G Q Q,k E D S,k D J T,k I A R]), ([P B D F,P D F I,P D E J,N E F G,N E J O,P R S T,P A E J,N E K L,P E K O,N E J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A E M,k A Q S,k I F F,k B E D,k D D Q,k B A B,k B T F,k D E I,k G G O,k A E L,k B Q J,k E E A,k F R O,k B E B,k E E J,k E E L,k B A A,k B M D,k E E S,k E Q A,k G S R,k G G M,k I F I,k I F J,k A F T,k F D Q,k F D R,k F B K,k G G J,k B T L,k D B F,k G G G,k D Q T,k B R K,k F E D,k G A D,k G A G,k B L L,k I F K,k D O B,k E B D,k F S T,k F A A,k B Q G]),
  ([N A J Q,N G I K,N K O Q,P R S T,N E J T,P D F K,P A B D,P D I M,P J M Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A D O,k B E D,k E T S,k G F G,k A A E,k E S A,k E S B,k B E B,k D E Q,k D J Q,k B O O,k F K A,k F M K,k G F E,k D F I,k I D I]), ([P D F I,N E J M,P B D J,P D E J,P R S T,N E F G,N E J O,P A E J,N E K L,P E K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I F L,k B E D,k D D D,k A J D,k B A B,k A A E,k G G O,k A D S,k A E A,k B E B,k B A A,k D D G,k D J Q,k F A T,k B O F,k B Q E,k A G L,k A K E,k F I O,k B L G,k A M G,k D K S,k D L B,k D L D,k D L E,k D M K,k G G M,k B S B,k F I R,k F S M,k A L F,k B G G,k F T A,k E Q A,k G G J,k D J F,k A J L,k F J K,k F J L,k G G G,k F S T,k G D B,k I F M,k E B D,k G A L,k D E B,k B J L,k I D I,k E O T,k E A R,k G F E,k E S A,k B S M]),
  ([N K O Q,P J M O,P R S T,N D E F,P E F M,P K R S,N E J O,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k I D I,k D I F,k B A B,k G G A,k B L F,k A A E,k B A A,k B K R,k B L E,k D E Q,k D J I,k D J Q,k B R K,k B L A,k I E F,k F Q R,k E L D,k E K T,k I B O,k B R E,k B J L,k D F O,k E O T,k G L E]), ([P I K O,N F J M,P R S T,P M R S,P J K T,P D E J,N D E F,P K O Q,P E I K,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k F S T,k E K M,k D I F,k G G A,k E D S,k B R E,k B G F,k I A Q,k I D T,k G K B,k D F O]),
  ([N J M R,N F J M,N I K O,P E K O,N E J M],[k A A G,k A A O,k A A R,k A A S,k G A E,k G G M,k D F F,k B G K,k G G F,k D J D]), ([P E F K,N J Q R,P E K O,P D E J,P R S T,N E J M,P F I K,P K R S,N E J O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A M A,k E L A,k G G A,k A A E,k A R M,k D E I,k I B T,k F Q Q,k G G O,k D D G,k A M R,k B B D,k E B Q,k A M G,k I D D,k A G M,k B L T,k G G M,k B K M,k B R Q,k B G G,k B G O,k I F Q,k E K R,k E Q A,k B F S,k B J B,k I F R,k I F S,k I A Q,k D S A,k F S M,k G A M,k D J F,k D F F,k F Q D]),
  ([N J Q R,P K R S,P R S T,N E K L,P F I K,P E K O,P D E J,N E J M,N E J O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I F T,k B A B,k D B I,k A A E,k B A A,k D J Q,k B R K,k E B I,k E B K,k E B O,k G G M,k G Q B,k F T R,k D B K,k I D M,k B L A,k G O T,k B J L,k E O T,k D J D,k G G F,k D F F,k G J J,k I D I,k E J I,k G Q D,k F D J,k D B O]), ([P D E F,N M O R,P M O Q,P O Q T,P A D E,N A J M],[k A A B,k A A K,k E S G,k D B I,k D B O,k D R D,k G Q D]),
  ([P I K O,P K R S,P R S T,N E J O,P F I K,P A D E,N A J Q,N E J M,N F J Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k G J J,k D F B,k A S F,k G G D,k B L F,k A A E,k B E R,k I D I,k G G B,k B L E,k D D G,k D G M,k D J Q,k A T E,k B K S,k A D Q,k B A M,k E O F,k E O B,k G G R,k B J L,k B T R,k D B Q,k D R I,k B R R,k F Q O,k A D M,k E O T,k D F T,k I G B,k F I Q,k I F Q]), ([P E F K,N B J Q,N D F G,P D E J,P K R S,P R S T,P E K O,P F I Q,N I K O,N K Q R,N E J M,P F I K,N F J M,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k B E F,k D I K,k A S F,k G G A,k G G D,k A A E,k G G M,k G G O,k A G B,k A R B,k A L Q,k D I S,k D J I,k F S M,k A Q Q,k F B I,k B G G,k F G G,k F S O,k I D B,k A Q O,k B R Q,k E Q A,k A F F,k B L O,k D J F,k F Q A,k F Q D,k B T R,k D F F,k F B A,k A R R,k G B B,k G F D,k D O L,k D L E,k B L G,k B L I,k F D E,k F K I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P K R S,P E K O,P R S T,P D E J,N E J M,N E K L,N E J O,N D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A Q S,k A Q T,k B E D,k A J E,k B A B,k B M T,k D B I,k G G A,k A A E,k B M R,k B E B,k B A A,k D D G,k B S R,k A S K,k B F T,k E O E,k I G A,k E O Q,k E A A,k E A O,k E B D,k E J Q,k B F D,k A G G,k B T D,k F E S,k B M D,k B S K,k I G D,k D J I,k A R O,k F G G,k F R O,k G J E,k F A F,k B L O,k A D O,k B A K,k A O S,k F A D,k G G M,k I G E,k A I I,k B Q E,k B R Q,k A F G,k A F I,k D M Q,k E S D,k A O D,k G Q B,k B B F,k B B I,k B Q L,k D F F,k E O T,k F O Q,k D J D]), ([P D E F,P G I K,P R S T,P E K O,P K O Q,P A D E,N K Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D S D,k A S I,k D B I,k A G S,k D R A,k D R B,k D R D,k E Q R,k B T K,k G G F,k G G M,k G J E,k G Q G,k B B E,k D J D,k D R G,k E O T,k A O D,k D G O,k G A B,k G K M,k F F S,k D Q F]),
  ([P G I K,N I K O,P A E J,P D E J,P R S T,P E K O,N E J M,N E F G,P A D E,N K Q R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B A B,k G G A,k A A E,k A R M,k G G O,k B A A,k D J I,k F R O,k I G G,k E Q A,k A G M,k B R K,k B R Q,k A M R,k F Q D,k A M G,k D J F,k I F S,k F S M,k A D G,k D S A,k E A E,k I A Q,k G B F,k D J G]), ([P E J Q,P E F O,P D G I,P F K R,N E F I,P F O R,P E F K,P K O R,P R S T,N D F G,P D E J,P A D E,P A E J],[k A A J,k A A M,k A A R,k A I R,k E T L,k D L B,k D S I,k D Q S,k B L G,k G B G,k F I I,k F I F,k F B A,k F K I,k B L I]),
  ([N D F K,N F Q R,P I K R,N A J Q,N A E F,N E F I,N B D G,N F K O],[k A A B,k A A K,k A A R,k B M K,k B O G,k F K I,k G G D,k B L I,k E Q I,k E T T,k B O O,k F M Q]), ([P E F K,P I K R,P D E J,N D F I,P R S T,N E F I,P D G I,P J M Q,P K O Q,P K O R,P A D E,P A E J,P E K O],[k A A G,k A A J,k A A M,k A A O,k A A R,k A A S,k A L T,k A M B,k A J A,k B E T,k A O A,k A R Q,k F T Q,k A L K,k E Q A,k G G O,k A O F,k E M L,k A T K,k A T S,k G A T,k E L K,k G L B,k I G J,k F S O,k G A K,k E B D,k E J Q,k F A I,k F G F,k B L L,k F B A,k F A B,k I G K,k F D E,k B L G,k D L E,k E T S,k G F G,k F M J]),
  ([N I K O,P E K O,P R S T,P D E J,N D F I,P A E J,N E J M,N K R S,N E F G,N K Q R,N E K L],[k A A B,k A A J,k A A K,k A A M,k A A O,k A Q G,k B S S,k B A B,k D B I,k A A E,k A Q J,k G G D,k B A A,k D J I,k E E A,k F R O,k B M D,k I G I,k B T R,k D F D,k D F F,k D F I,k F Q A,k I G L,k B R K,k D R B,k D R D,k E Q R,k G K I,k G Q G,k D Q F,k G A A,k F F S]), ([N E F K,P F I K,P R S T,P J O Q,N K R S,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D F B,k A S F,k B A B,k D B I,k G G D,k E Q B,k B E R,k G G B,k B A A,k D J Q,k A T E,k B M O,k B R K,k D T J,k E B I,k E B K,k E B O,k G G R,k G G M,k G J J,k G J K,k G Q G,k D B Q,k D F I,k B G G,k D G M,k E D D,k G K I,k B R R,k E J Q,k F Q L,k A G F,k F F S,k F D L,k G A A,k B S B]),
  ([P J Q R,N K O Q,P R S T,N G I K,P J M Q,P D E J,N D F I,P F M Q,N E F I,P E F M,P E F O,P F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A M D,k B B R,k B E D,k A J E,k E D Q,k B A B,k E B D,k E J Q,k E L J,k B D O,k B E B,k B A A,k F A J,k D G M,k D J Q,k B D M,k B T R,k F S Q,k F T A,k E Q J,k B M G,k F K J,k F K L,k F A G,k F G A,k B M E,k B L G,k D L E,k I F M]), ([N K O Q,N E F I,P E F K,P E F M,P R S T,P J O R,P J M R,P J M O,P D E J,P A D E,P A E J,P I K R,N G I K,P J M Q,N D F I,P E F O,P F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A L T,k A M B,k A B T,k D R G,k B E D,k D I G,k A J E,k A A F,k G G A,k E L J,k E Q A,k F T O,k G G D,k B R E,k D I L,k D G M,k D J Q,k G L G,k A T K,k B T R,k D T G,k I G Q,k A L E,k G A K,k A K S,k A D G,k D L B,k D S A,k E T L,k E A E,k B L G,k B L K,k I A L,k I A Q,k I A R,k D Q S,k I D G,k D J T,k F I I,k D F R,k G B I,k F B A,k G M G,k A E R,k F I G,k F K J]),
  ([P E K O,N E J O,P D E J,P A E J,N E F G,P R S T,N E K L,P B E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A Q T,k I F A,k B E D,k D I G,k A E B,k G G A,k A A E,k A R M,k G G O,k B E B,k I F O,k D D G,k B D A,k A J E,k B S R,k I G F,k B F T,k B I I,k E O Q,k D F O,k I G M,k A T I,k B E R,k F Q R,k I G O,k A T G,k A M R,k A O A,k E B Q,k F Q M,k A M G,k A M J,k B L T,k B R E,k B G G,k G G F,k G K B,k G K F,k G L L,k B T R,k D F I,k I G R,k D T L,k F S O,k I G L,k E Q J,k A D G,k D L B,k D S A,k E T L,k B M G,k E A E,k B L G,k I A Q,k I A R,k D Q S,k D G O,k D J T,k G B I,k I A M,k F K J,k I D L,k F I G,k D F R,k G M G]), ([P E J Q,P F K R,P D G I,P E F K,N E F I,P R S T,P K O R,N D F G,P D E J,P A D E,P A E J],[k A A J,k A A M,k A A R,k B B G,k D R F,k E T L,k D L B,k I G J,k D Q S,k F J O,k F I I,k B L I,k F B A]),
  ([P I K R,N F Q R,P D E J,P R S T,N E F I,P D G I,P A D E,P E F K,N D F G,P A E J,N M Q R,N E K O],[k A A J,k A A M,k A A O,k A A R,k A A S,k A L T,k A M B,k A A E,k G G O,k F T O,k G A A,k G A O,k G L G,k D D L,k A T K,k B A T,k I G T,k A O G,k F S O,k G A K,k E B D,k E J Q,k F A E,k F A I,k F G F,k F J S,k F B A,k B L I,k I G K,k D L E,k E T S,k G F G,k F M J]), ([N E F I,N M Q R,N E K O,P R S T,P E F K,P A D E,P D E J,N G I K,N F J M,N D F G,P A E J,P I K Q],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A L T,k A M B,k D E I,k D F D,k G G K,k G G M,k G G O,k A Q L,k F S B,k G G D,k A Q D,k A M T,k D R E,k A Q K,k B T R,k A Q B,k B R F,k A O F,k E L K,k G L T,k I I A,k D F I,k I B T,k I D D,k B G O,k B K M,k B F S,k E K R,k B J B,k I F R,k B D F,k D F F,k B G D,k B I Q,k E O O,k I A K,k B G K,k D G E,k D S A,k E B A,k E J L,k G L J,k F S M,k E S J,k F E D,k I D B,k F J S,k F B A,k G F B,k B L I,k D L E]),
  ([P J M Q,P E F K,P R S T,N E K O,N E F G,P A E J,P D E J,N D F G,N G I K,P I K Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A R,k A A S,k B E D,k D D D,k E D J,k E Q A,k A A E,k D F D,k G G O,k B E B,k D D L,k D J Q,k A M T,k E B Q,k A M G,k A M S,k B L T,k G G M,k I I B,k F Q A,k B S R,k G G G,k A Q F,k A Q I,k B Q G,k B S B,k D K S,k D R K,k D R L,k E Q T,k B L G,k G S R,k D O S,k I F I,k F D O,k F D R,k F E D,k B S J,k B T L,k B L L,k G Q O,k G A D,k E B D,k F A A]), ([P K O R,P E F I,N J Q R,P I K Q,P A G I,P R S T,N J M Q],[k A A A,k A A B,k A A K,k A A M,k A A R,k A A S,k D F B,k G G K,k G S S,k E B F,k E M O,k F A S,k F T D,k G Q O,k G G G])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E F I,P B D F,P K O Q,N J M Q,N E J O,N G I K,N J Q R,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k B E D,k D D Q,k B A B,k F Q Q,k G G K,k B E B,k E B G,k G G L,k A R A,k B G B,k B O A,k A R D,k B M R,k B Q J,k B S E,k E O Q,k A Q O,k D F G,k I G S,k I I E,k B S J,k D F F,k A G T,k E K M,k G Q K,k A J K,k E E I]), ([P I K O,P E I K,N E K O],[k A Q I,k A Q F]),
  ([P E F K,N G I K,P R S T,N E K O,N E J O,N D F G,P D E J,N E F G,P A E J],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k B T F,k A A E,k G G K,k G G O,k D D G,k D D L,k A M T,k E B Q,k B F T,k B L T,k E O Q,k D F G,k I I D,k B G G,k G G M,k A M G,k D K T,k D R Q,k E R R,k B L G,k I A J,k I I F,k A L T,k B R F,k I I G,k B D F,k D F F,k E O O,k G S S,k D G E,k D Q M,k G K K,k F G L]), ([N J Q R,N L R S,N D F I,N F J Q,P I O R],[k A A R,k A A S,k G K K,k G K G,k F K G,k D A I]),
  ([N G I K,N E K O,P R S T,N E J O,N D F G,P D E J,N E F G,P A E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I I I,k B B R,k B E D,k D D Q,k D F B,k D I F,k B A B,k D B I,k A A E,k D F D,k G G K,k G G O,k B D O,k B E B,k B A A,k D D G,k D D L,k B D M,k B T R,k D B Q,k A S K,k B Q E,k B R K,k E D D,k A D S,k D K Q,k E B G,k E B I,k E B K,k E B O,k B R R,k D B F,k G G M,k G J E,k G Q G,k A T B,k E E M,k G J I,k G J J,k G O O,k B G G,k B D E,k D F F,k I D S,k E Q A,k E O O,k D D K,k D G L,k D G E,k I I J,k E J Q,k A G F,k F F S,k F D O,k F T T,k F J S,k B L I,k F D S,k F D T,k D G B,k D A F,k G O Q,k I D B]), ([P K M Q,N F J Q,P R S T,N I M O,P G I K,N B J K,N B J Q,N D K L,N E J Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A S I,k B A B,k D B I,k G G A,k G G O,k G J D,k B A A,k F G I,k F S M,k D B T,k B R K,k F B F,k D K Q,k E B O,k F F S,k B R Q,k B L K,k G O R,k G Q G,k F G D,k F T S,k F K M,k B L I,k F B G,k D A A,k D A D,k F S I,k G S I]),
  ([N F J M,N K M Q,P R S T,P J O Q,P G I K],[k A A G,k A A M,k A A R,k A A S,k G G F,k G G M,k D J F,k B G G,k E Q A]), ([P J Q R,P J O Q,P R S T,P G I K,N I M O,N D K L,P D E J],[k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k E D Q,k D B I,k E J Q,k E O G,k I A J,k G G K,k A G G,k E D K,k A G A,k I I L,k I I M,k A M G,k A M I]),
  ([N D F I,N E J Q,P R S T,P E F I,N O Q T,N F I R,P D G L],[k A A R,k B T E,k F K G,k G S K,k F S K]), ([P D F I,P A B M,N K M Q,P K O Q,P F I K,P B D F],[k A A K,k A A M,k A A R,k A A S,k E E M,k F B K,k G G K,k D J F,k F G S,k D Q M]),
  ([N E J Q,N D F I,P R S T,N J Q R,N O Q T,N D E F,N K Q R],[k A A B,k A A G,k A A K,k A A R,k A A S,k B R J,k G G A,k G A J,k B A O,k B R O,k A M K,k G J G,k G K G,k I E B,k D A I,k D F O,k G K J,k B R E,k G A I,k I I Q]), ([N K M Q,N E J O,P R S T,N E K O,P G I K,P D E J,N J Q R,N D F G,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k D I I,k A S I,k B T F,k D B I,k G G A,k A A E,k G G K,k E D F,k A S G,k D D G,k D D L,k B M R,k B F T,k I I M,k E O Q,k A J S,k A M I,k E B I,k A J R,k A M G,k A G K,k B L T,k A I K,k D K T,k E D J,k E D K,k B R Q,k E R R,k B L G,k I A B,k E F B,k I I R,k A G O,k I I S,k A D G,k F A M,k E A E,k E B F,k G B J,k G S S,k B F A,k B S J,k B S D,k A G T,k I E R,k E F L]),
  ([P E J Q,N J Q R,N I K M,P R S T,N I J O,P J M Q,N D F G,P K M Q,P D E J,P A E J],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A I R,k D L B,k E D S,k B A B,k B T F,k D B I,k D J D,k G G O,k E E D,k B L G,k B A A,k E E S,k G G M,k B G K,k I A Q,k D J G,k G B F,k G K L,k B R K,k E B K]), ([N E J O,P D E J,P R S T,P A E J,N E F G,N E K L,P B E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I G S,k D F B,k A E B,k B A B,k D B I,k A A E,k G G K,k G G O,k B A A,k D D G,k D D L,k B F T,k E M S,k E G E,k A K T,k F I M,k A K S,k I I K,k E O A,k B E Q,k I I O,k I I T,k B B B,k B F M,k E M T,k B B A,k D J D,k I J A,k F S L,k F S M,k G A J,k G G M,k B R K,k G L O,k E O T,k E B K,k E B T,k B K F,k G K G,k G K O,k B K E,k F Q I,k D D B]),
  ([N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k A Q Q,k B M R,k B Q J,k B S E,k D F B,k B T F,k A A E,k F O M,k A Q O,k D J Q,k I J B,k A I Q,k D L A,k E D L,k A I O,k B G I,k D I S,k B G J,k E K B,k G G S,k A L G,k B L G,k A J Q,k E F M]), ([N E J Q,N O Q S,N D E J,P E J O],[k A A M,k B S G,k A R K,k G T I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N J O Q,N D F G,P E G I,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D I S,k D F B,k B T F,k G G A,k D J Q,k E A G,k F R F,k G G S,k B G I,k E E B,k B G J,k G I I,k B E I,k A J S,k F J G,k D T A,k B M F,k A D B]), ([N D E M,P D F K,P R S T,N J M Q,P D G I],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k D F B,k A A E,k G G K,k F J G,k D J Q,k D I Q,k E M O,k A R T,k F T L,k F K A,k D E Q]),
  ([N B D F,N J M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k B E D,k D A L,k D D Q,k D F B,k B A B,k B O E,k G G A,k B L F,k A A E,k D E I,k G G K,k B E B,k A S E,k B A A,k B L E,k E D F,k A R A,k A J F,k B O F,k I E F,k F I L,k A I E,k I J E,k A E K,k B L G,k B R Q,k B O J,k I J F,k I J G,k A R J,k B F T,k D L I,k D L K,k D L L,k F T L,k G F I,k G F K,k D J I,k I D I,k F K O,k D E J,k D F I,k G B A,k E B F,k F A K,k F A Q,k F M K,k E R E,k B O O]), ([P M Q R,N E M O,P B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k B E D,k D D Q,k D I F,k B T F,k G G A,k B L F,k E B F,k E J S,k E M O,k A A E,k D E I,k G G K,k A M F,k B E B,k B L E,k F G L,k D D O,k E D F,k A R A,k F T L,k I E F,k A D R,k A G I,k D E Q,k D J I,k I B O,k I J E,k F F K,k E T I,k D F O,k E M K,k F B B,k G K J,k B S R,k B M L,k F R B]),
  ([N K O Q,N E M O,N J M Q,P D F M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J I,k B E D,k D D Q,k D F B,k D I F,k D I G,k B T F,k G G A,k B L F,k A A E,k B I J,k F Q T,k G G O,k A M F,k I J J,k B E B,k B L E,k D D O,k D J I,k E B Q,k D I Q,k I E F,k E F M,k B L T,k E E I,k I B O,k G G T,k B S R,k D F O,k B T R,k F R B,k F J G,k B R E,k G J T,k G L I,k G B A,k E F R,k E T M,k G T R,k I D A,k D Q S,k D F R,k F I E,k G M E]), ([P D E M,N J M Q,P R S T,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J I,k B E D,k D D Q,k D I G,k B M T,k B Q K,k B T F,k G G A,k A A E,k G G K,k G G O,k A M F,k B E B,k A E O,k D J Q,k E B Q,k E E B,k F Q T,k I J J,k I J K,k B L T,k D I Q,k G S S,k B G B,k D T Q,k E G E,k F T L,k E E I,k B F M,k A D E,k D S F,k E T M,k B S R,k G T R,k I D A,k I D B,k D Q S,k D F R,k D A R,k F I E,k G A R,k G M E,k I E D,k B M L,k D J J,k E K M]),
  ([N M Q R,P B E M,P R S T,N D E M,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k B S O,k D A S,k D E K,k D I Q,k D J O,k I J I,k B E D,k D F B,k D I F,k B T F,k D B I,k G G A,k A A E,k G G K,k B E E,k B L E,k E E G,k B E B,k E A F,k F J G,k A J Q,k E B I,k D J Q,k A R A,k G S S,k E I O,k A K O,k B M F,k B T R,k A G K,k E F M,k A D B,k E M T,k B R Q,k G G T,k I B L,k I J F,k D J J,k D A I,k D S R,k E M J,k G K D]), ([N J M Q,P F J M,P R S T],[k A A B,k A A K,k A A M,k A A O,k I J I,k B T F,k A A E,k A J S,k F D D,k D J Q,k I J L,k I J M,k E I M,k I J J,k A R T]),
  ([P F J M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J O,k D F B,k B A D,k B M T,k B Q K,k B T F,k D B I,k A A E,k G G K,k E M R,k E D F,k E T Q,k A J S,k E E S,k F L M,k F T F,k D J Q,k F I L,k D Q S,k A J R,k E A K,k B L G,k F I K,k D I O,k D L I,k D L R,k D M I,k D I R,k B O T,k G F M,k F K F,k A S A]), ([N O R S,P A B D,P R S T,P D F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k B E D,k D A L,k B K O,k A A E,k D E I,k D J T,k G G O,k G G M,k B E B,k D J R,k A Q R,k A K E,k B G K,k G S T,k D T R,k F T B,k G B K,k A K D,k B F O,k E R E,k E M K,k D L O,k E A E,k E L S,k B O O,k F L Q,k F M E,k I I M,k A L A,k D F I,k B O T,k F M T,k E T R]),
  ([P I K R,P A B D,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k B E D,k D A L,k D F B,k G G A,k A A E,k D E I,k G G K,k A Q A,k G G M,k B E B,k D J Q,k A Q R,k A R A,k G B D,k E O T,k B D A,k B G J,k D T R,k E M J,k D L L,k D G K,k D J D,k B G I,k E R E,k G G F,k B O O,k B Q M,k F M I,k F M S,k E R F,k G F O,k D M K,k B L R,k D L R,k F B O,k F M E]), ([N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k B E D,k D A L,k D F B,k B A B,k G G A,k A A E,k D E I,k G G K,k G G M,k B E B,k B A A,k D J Q,k A Q R,k E D F,k A R A,k B O F,k D T R,k E M B,k F I L,k A R F,k A E K,k B L G,k E E B,k B O J,k E R E,k I J R,k B O O,k E L Q,k E M D,k I J S,k D J D,k F J I,k D F F,k D F I,k I B T,k I D I,k G F L,k F M B,k D L R]),
  ([P O R S,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B L D,k I J D,k I J Q,k I J T,k B E D,k D D Q,k D I F,k B M T,k B T F,k G G A,k A A E,k D E I,k G G K,k B L A,k G G M,k B E B,k D J Q,k A Q R,k A R A,k E L Q,k E O T,k B G J,k D T R,k E I F,k E M B,k E M E,k E M J,k D J D,k B G I,k A D E,k F B B,k I B I,k G G F,k E F B,k B S R,k D F O,k D F F,k G K E,k G K F,k D F I,k B M L,k I D I,k E K M]), ([P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k I J T,k I K A,k B E D,k D D Q,k B T F,k A A E,k D E I,k G G O,k G G M,k D J T,k B E B,k D J Q,k A Q R,k B G K,k E I F,k F T B,k G B K,k B F O,k E M F,k F B B,k E M K,k E I R,k E L S,k B S R,k F F M,k G K I,k G K L,k D F I,k D J G,k G G F]),
  ([N O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k D I D,k B A B,k B T F,k D B I,k B K O,k G G O,k D K O,k B A A,k B K Q,k G L O,k G L S,k B K D,k A M L,k E B L,k G J G,k G J M,k A O O,k B R K,k A J T,k E E D,k A M T,k D T E,k E L G,k B M E,k I B G,k F L Q]), ([P E J K,P G I K,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k I K D,k B B S,k B T F,k G G A,k B F L,k D E I,k A R A,k E D G,k A Q R,k A R F,k F I L,k E M D,k D J D,k E A I,k G G F,k D S Q,k E E R,k A D B,k B L G,k B M F,k D L G,k F J I])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P F J M,N E J M],[k A A B,k A A K,k A M G,k D B I,k A M I]), ([N B D F,N O Q R,N I K M,N E J Q,N A J M,P D E J,N D F G],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k A E K,k B L G,k A D S,k B A B,k G G A,k D A M,k D E I,k D J D,k G G O,k D L D,k E S A,k B A A,k B O J,k A D L,k G D J,k B Q E,k E R J,k F K B,k F S M,k G B M,k D G D,k D J F,k G R K,k G D K,k B O S,k F K T]),
  ([P A B D,N O Q R,N I K M,N E F G,N E J Q,N A J M,P B D F,P D E J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k D L D,k E S A,k A A D,k B A B,k G G A,k D A M,k D E I,k D J D,k G G O,k B A A,k A D L,k G D J,k B R K,k E R J,k E S O,k F S M,k G B M,k E Q F,k D J F,k G R K,k B O J,k G D K,k B O S,k F K B,k F K T,k D G D]), ([P D G L,N E M Q,P K O Q,N B J M,N F M O,N D F K],[k A A B,k A A J,k A A K,k A A O,k A A R,k B A B,k D E I,k F K I,k B A A,k A F T,k F T I,k F B M,k B R K,k A I G,k F D J,k F Q I]),
  ([P F K O,N E F M,N F M O,N B J K,N D G I,N G K O,N F J S,P F I K],[k A A B,k A A G,k A A J,k A A K,k I K D,k A T F,k G G A,k G O F,k G O D,k D D A,k D A B,k F B I,k F Q F,k B R Q]), ([N I O R,P A D E,N B F G,N A J M,P B D I,N F K O,N O Q R,N E F K,N F M Q,N E F M,N D G I,N D E I],[k A A B,k A A G,k A A K,k A A O,k D A B,k G G A,k D B J,k F Q E,k G J L,k B R Q,k D A Q,k E Q E,k F E M,k E S F]),
  ([N E F K,N D G I,N I K M,N A J M,P B D I,N O Q R,N F M Q,N G K O,N F J S,P F I K,N B J M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k A A F,k B A B,k D B I,k G G A,k B E R,k D B J,k D D E,k D E I,k D J B,k A S O,k B D S,k B A A,k B T S,k B E Q,k A F T,k B B L,k G M L,k F E G,k B R K,k D A A,k F B J,k E B O,k F D J,k G M J,k F Q J,k I K K,k B M B,k I K L,k E G D,k G R K,k A K Q,k G O S,k D A K,k G S J]), ([P M Q R,N O Q R,N A J M,N I K M,N E F G,N E J Q,N B J M,N G K O,P G I K,P B D F,P D E J,P J M Q,P Q R T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k B K J,k D G M,k I K I,k I B B,k B T F,k G G A,k D D R,k D E I,k G G O,k E D T,k E F G,k A F T,k F D R,k G D K,k G O I,k G O J,k I K J,k A K M,k B L I,k B L J,k F B L,k I K M,k A I A,k A L O,k F E D,k F S O,k G B M,k B S I,k A I F,k B L L,k B T I,k G R K,k B R Q,k E S E,k G D G,k D A B,k F E J,k F S R,k D A Q]),
  ([P G I K,P J M O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K E,k A S I,k A A F,k B A B,k B T F,k D B I,k G G A,k D E I,k G G O,k B Q J,k B S E,k F O L,k B D S,k B A A,k A E B,k E D I,k I K F,k G G F,k B E R,k D J B,k D J D,k B G J,k E G F,k E O R,k E A S,k E J J,k G T Q,k F J J,k D J I,k A F T,k E D R,k B L S,k F B M,k I K G,k E F E,k I K I,k G J B,k G J E,k G J F,k G J G,k D K L,k I K O,k D J F,k B B B,k F S M,k G J D,k B B A,k B R K,k D B T,k E B M,k E B O,k E B T,k F B I,k G O E,k G O I,k B R Q,k D K J,k F Q I,k F Q F,k D Q G,k G Q A,k A I G,k F G I,k G R M,k B L I,k D A B,k F B G]), ([N F M O,N A J M,N I O R,N O Q R,N E F M,P I O Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B R M,k D B O,k I K Q,k B E D,k D D Q,k D F B,k D B I,k G G A,k D E I,k F Q I,k A S O,k G G O,k A A D,k E J J,k D F D,k B E B,k E B G,k E B K,k E B M,k E B O,k A O R,k A F T,k B D A,k D B Q,k D B F,k D B G,k G J G,k G M L,k F B M,k E D D,k F E I,k G J I,k G O B,k A I G,k A I J,k B M A,k B R R,k B R T,k D K M,k B L I,k B L J,k F Q G,k F E A,k D G M,k G J J,k D A O,k G O F,k I B M,k G Q F,k F R I,k F R J,k D A J,k B S D,k F E L,k E Q G,k E S F]),
  ([N B J M,P B D M,P M O Q,N M O R,P G L R,P Q S T,P J Q S,N A B D,P G I M,P A G I,P D G K],[k A A O,k E R O,k D G K,k D Q G,k F D T,k F G E,k B L I,k F O A]), ([N A J M,N O Q R,N I O R,P J M O,N E F M,P I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I K R,k B E D,k D D Q,k D F B,k D I F,k A A F,k B A B,k D B I,k G G A,k D J Q,k G G O,k B A S,k B E B,k G G Q,k B A A,k A M T,k B D A,k B O A,k B T R,k D B Q,k B Q E,k B R K,k E D D,k A D S,k D K Q,k E B G,k E B K,k E B L,k E B M,k E F M,k D B F,k G J G,k D E L,k G O F,k G O G,k G O I,k A K K,k A T B,k D F F,k D K M,k B Q R,k A K A,k G J K,k G J J,k B L K,k D F T,k I B O,k A E T,k E S M,k D I A,k B M G,k G K G,k B I B,k I K S,k D O S,k E Q R,k B M A,k E R Q,k G A Q,k E E B]),
  ([N A D E,P M O Q,N M O R,P G L R,P A G I,P G I M,N D E G],[k A A J,k E R Q,k B M A,k E E B,k G A Q]), ([N O Q R,N G I O,N I O R,N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k D G D,k B D L,k B O B,k D A B,k D B S,k I K Q,k B E D,k D D Q,k D F B,k D I F,k A A F,k B A B,k D B I,k D J Q,k G G O,k I K T,k B E B,k B B T,k E D D,k G Q J,k B A A,k A M T,k E A Q,k E A S,k D G I,k B R R,k B Q E,k B R K,k B I R,k D B D,k D B O,k D G K,k A D S,k D K Q,k E B G,k E B K,k B I Q,k E F M,k D B F,k F O O,k G J G,k D F F,k A K J,k G J K,k D K M,k G J J,k A K A,k D F T,k I B O,k B L K,k E R L,k D I A,k G K G,k I L A,k B I B,k E Q R,k D O S,k F D S,k I K S,k A E R]),
  ([P A J M,N K O S,P J M O,N L Q R,P F I K,N F J O,P O Q R],[k A A M,k A A O,k A A S,k A D M,k I K Q,k E B B,k G I K,k G I L,k D G T,k D F G,k I B K,k I D Q,k E A T]), ([P M O S,P E G L,N G I K,N F O Q,N K O S,P D E F,N B J M,N M O Q,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B I S,k B B O,k B B R,k B E D,k D D Q,k D I E,k D B I,k D J S,k B B M,k B D O,k B E B,k E B G,k I B Q,k E B M,k E B O,k E D B,k B D M,k D B F,k G Q E,k F R L,k B K S,k B D Q,k D G T,k D G R,k I D Q,k G M Q,k D F G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E G L,N B J M,P A B J,N F O Q,N G Q R,N G I K,N K O S,P D E F,N M O Q,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k I K B,k I L E,k B E D,k D D Q,k D I F,k D B I,k D J Q,k I B K,k B E B,k E B G,k I B I,k E B J,k D F G,k D B F,k D I A,k G I L,k B D T,k D Q B,k F R L,k F E R]), ([N B J M,N D E L,P B E F,P O Q R,N M O Q,P A B J,N G Q R,N G I K,P D E F,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A S,k B B R,k B E D,k D D Q,k D F B,k A A D,k D B I,k B A S,k D E M,k D G J,k B D O,k B E B,k E B G,k E B J,k E B M,k E O I,k B D M,k B T R,k D B Q,k D B F,k G O K,k D F E,k E D D,k A T B,k G M O,k B R R,k B S A,k I L F,k A I G,k A O T,k B L I,k G I K,k F D S,k F D T,k D Q B,k D F S,k F E R,k G M S,k F R K,k I B K,k D A E]),
  ([P A D E,N A J M,P B E F,P O Q R,N M O Q,N G Q R,N G I K,P D E F,P F M O],[k A A B,k A A G,k A A K,k A A F,k D B I,k D D M,k E Q R,k E S K,k I L G,k A B K,k A B L]), ([P O Q R,N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K Q,k B E D,k D D Q,k D I E,k A A F,k B A B,k D B I,k E O R,k B F L,k G G O,k B E B,k G G Q,k B A A,k D B M,k D D I,k D G J,k E O L,k A M T,k A O J,k A S K,k D F E,k B Q E,k B R K,k A M Q,k E B G,k E B J,k E B M,k D B F,k G M K,k G M O,k I B Q,k D B L,k I L D,k A S Q,k G M M,k I L I,k B M D,k F D I,k F D O,k A G E,k E J M,k G I K,k G I L,k D G T,k D F G,k I B K,k I D Q,k E J B]),
  ([P B J M,N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L J,k B E D,k D D Q,k D F B,k D I F,k A A F,k B A B,k D B I,k G G O,k E J J,k D J Q,k B E B,k G G Q,k B A A,k A M T,k B I R,k D B A,k D O S,k E J G,k D B Q,k A O J,k B M O,k B R K,k B I Q,k E D D,k A M Q,k E R B,k E B K,k E Q R,k D F F,k D B F,k B M A,k B M D,k G J J,k A I T,k I B O,k E E B,k D I A,k G A Q]), ([P F M O,P M O Q,N B J M,N A B D,P A G I,N F J Q,N K M Q,P D G I,P B D K,N F J T,N I M O,N F J S],[k A A A,k A A B,k A A O,k A A R,k A A S,k I K B,k I K D,k B B L,k G O G,k D I F,k G G J,k G J G,k G O I,k B A J,k D K M,k B F G,k B Q R,k D F T,k A S T,k G Q F,k A E T,k F D S,k B E J,k I B L,k A E R,k D J A,k D I A,k G K G,k I K S,k B I B]),
  ([N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K Q,k I L J,k I L K,k B E D,k D D Q,k D F B,k A A F,k B A B,k D B I,k G G A,k D E I,k A S O,k G G O,k D F D,k D J Q,k B E B,k G G Q,k B A A,k A F T,k A M T,k B D A,k B O A,k B T R,k D B Q,k A O J,k F B M,k B R K,k E D D,k A M Q,k D K Q,k E B G,k E B K,k E B M,k E B O,k B R R,k A I S,k D B F,k G M L,k B L K,k A T B,k F E I,k G J I,k B R T,k G J K,k I L L,k F Q F,k F Q G,k F Q I,k I L B,k D G M,k A I G,k G O D,k G J J,k B L I,k D F F,k F D S,k F E K,k I B M,k D A J,k G M T,k F R I,k D G B,k G O J]), ([N A B D,N D G L,N E J M,P D G I,N B E F,N B J M,P F I M,P I K M,N D F G],[k A A A,k A A B,k B L I,k B L G,k B E D,k F B A,k F D Q,k B E B,k F Q A,k B S R]),
  ([P A B D,N E M O,N D E F,P I K M,N E J M,N E J Q,P E I K,N O Q R,N F J S,P I O Q,N E M Q,N A J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k I K F,k B E D,k D F B,k E S A,k B A B,k G G A,k G G O,k G G F,k B E B,k F K T,k B A A,k B D A,k B T R,k B R K,k D M F,k E S O,k B O K,k F K D,k D G M,k F S T,k G G G,k F Q A,k B M M,k E Q I,k G O D,k B O S]), ([P M Q R,P I O Q,N F J S,N B J M,N F M O,N D E F,P F I M,N E J M,P D G I,P I K M,N D F G,N E J Q,P E I K,N O Q R,N A J M,P M O R,P J M R,P J M Q,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k I K B,k I K D,k A T D,k B G Q,k I B B,k D I F,k E D E,k B A B,k D E I,k B A A,k A F T,k A Q R,k B R K,k B L S,k B S E,k F E D,k D Q F,k E D T,k G D J,k G D K,k I L Q,k B L G,k I L O,k F D Q,k F D R,k F J O,k F J Q,k F K G,k I K J,k G D A,k G D E,k A T R,k I B O,k A T Q,k D I A,k F G B,k F M O]),
  ([N G I M,N I M O,N F J S,N B J M,N F M O,P J M Q,P J M O,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B D K,k D A A,k D F T,k D G A,k I K Q,k I L M,k B E D,k D I D,k A A F,k B A B,k D E I,k G G J,k G G O,k D G D,k B G K,k E A S,k E K F,k E M D,k G T Q,k B K K,k D F D,k F D J,k B E B,k G Q I,k B D S,k B A A,k A F T,k A M E,k A Q R,k B A Q,k G O A,k F J J,k F O T,k B R K,k B L S,k F D L,k B Q J,k B S E,k G J G,k E S O,k F E D,k B S B,k E D R,k D K L,k B L L,k E S Q,k F S M,k I L R,k B F J,k D G B,k B M Q,k F S J,k G M T,k A Q M,k E Q J,k D K E,k I B M,k B M G,k B I F,k D Q G,k D F F,k B I E,k F F T,k F S T,k D O F,k D G M,k G D J,k F K D]), ([N F M Q,N M Q R,P M O Q,N K Q S,N K O Q,P F I L,P J M O],[k A A A,k A A B,k A A G,k A A K,k I K B,k G L I,k D I F,k G G A,k D J L,k D F Q,k I B O,k I D R,k E O S]),
  ([P F M Q,P F I L,N F M O,P J M O,P A B J,N L M Q,N K M Q,P D F M,P B D F,P A D F],[k A A A,k A A B,k A A G,k A A K,k I K D,k E F Q,k F G A,k D I F,k G G A,k D K E,k I B L,k D Q G,k D F O,k G T Q,k G L E]), ([N L R S,N B J Q,P B D F,P D G L,N F O R,N O Q R,P F I L],[k A A S,k I K B,k D I A,k F M O,k G L K,k F G B]),
  ([N E J M,P B D F,P M O Q,N F J S,N K O Q,P J M O,P D G L,P A B J,N F M O,P D F M,P A D F,N D E F,P F I K,P G I M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k B I K,k B G J,k I K Q,k D O S,k F B S,k D I E,k D I F,k F O R,k B A B,k G G A,k E O R,k F J O,k G G O,k B D D,k B I G,k B A A,k B J I,k D K G,k F Q A,k B R K,k B J F,k B R E,k F E D,k D F G,k I M A,k B L L,k G M Q,k I L T,k B G R,k I B B,k B G Q,k D O F,k D Q F,k G D A,k I M B,k G M R,k I B O,k D F Q,k E O S,k I D R]), ([P E J M,N K O Q,N F M O,P J M O,P M O Q],[k A A A,k A A B,k A A S,k I K B,k I K D,k E M A,k D I F,k E M D,k I B O,k G L D,k D I A])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F M Q,P M O R,P D E J,P F K O,N B J Q,N D F G,P E F Q,P D F M],[k A A B,k A A J,k A A K,k I K D,k A O M,k F G A,k B A B,k F F T,k B L G,k B A A,k D L D,k B O F,k G D J,k F K A]), ([P G L R,N D F G,N B D G,P G K O,P E F O,P D E J,P J M Q,P Q R T,P F K O,P E F Q,P A B J,N F J S,P J M O,N O Q R,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K Q,k B A R,k D F A,k B E D,k D F B,k A A F,k A E E,k E D I,k B A B,k G G A,k G L D,k G L K,k B O I,k D F D,k D O S,k B E B,k G M I,k B D S,k A E D,k B A A,k B G K,k E A S,k G T Q,k E D A,k B D A,k G R T,k F O T,k B A Q,k E D R,k B R K,k B O K,k G G J,k B L T,k G K G,k F E D,k F Q K,k F K J,k D Q F,k B L L,k E S I,k I M F,k B S B,k G L F,k I B B,k I L R,k D O F,k D G D,k G D A,k G D J,k F K B,k E S A,k B L G,k B L I,k F G B,k F M O]),
  ([P B D F,N K O Q,N F J S,P M O Q,P J M O,N F M O,P G I M,N B J M,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k B G J,k I K Q,k I L M,k I M E,k F D Q,k B E D,k E E F,k B A B,k G G A,k G G E,k E O R,k G G O,k F D J,k B E B,k B A A,k A F T,k A Q R,k B J I,k D D L,k D E Q,k D G M,k D K G,k F D R,k B D A,k B S R,k B T R,k B R K,k B L S,k B S E,k B J F,k B M E,k F D S,k A O A,k B T K,k B O K,k A O I,k F K J,k I M G,k I M D,k B O M]), ([N K O Q,P G I M,N F J S,P J M O,N F M O,P M O Q,N B J M,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I L M,k B G J,k I M E,k I M I,k D I F,k F E F,k B A B,k G G E,k E O R,k G G O,k F D J,k F O R,k A D S,k A E I,k B A A,k A F T,k A Q R,k B J I,k D E Q,k D G M,k D K G,k A M S,k A G M,k B O F,k B Q E,k B L S,k B S E,k B J F,k F D O,k A G L,k F J M,k B S K,k B L G,k A O F,k D L D,k I M G,k D I A,k I B O,k E A Q,k G D I,k E S A,k F K A]),
  ([N E J M,N B D F,P E I K,N F J S,P J M O,N D E F,P K O Q,P M O Q,P G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k A D T,k F O R,k A A F,k B A B,k G G E,k E O R,k G G O,k E O D,k A O Q,k B D B,k B D D,k A F B,k A G M,k B Q A,k B A A,k A Q R,k A M S,k B J T,k A F A,k A G L,k G M K,k B Q E,k B S E,k D K K,k A E I,k B L G,k B J D,k D L B,k D L D,k D L F,k F S M,k F S S,k F S T,k B D E,k D F F,k D G D,k B I Q,k G D G,k I B M,k E A S,k G D J,k F J S,k G B S,k I L Q,k B O M,k G D K,k G L F]), ([N B D F,P K O Q,P J M O,N F M O,P M O Q,P E I K,N F J S,N D E F,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A S,k I K B,k I K D,k I K Q,k I M K,k B E D,k D A L,k D F B,k D I F,k B F L,k D T R,k E D I,k E M D,k B E B,k B M R,k F I L,k G L D,k E L Q,k B L G,k D I A,k D F F,k E R E,k I B I,k B O O,k G E S,k F M B,k D L Q]),
  ([P E J M,P F I K,N D E F,N F J S,P J M O,P K O Q,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K B,k I K D,k I K Q,k D I F,k E D I,k B M T,k G G A,k B F L,k E M D,k B S E,k G L D,k D T Q,k E L Q,k D I A,k A D E,k D F F,k I B I,k E K M,k G M O,k E M E,k B M L,k I D O,k G L E,k D F Q]), ([N M O R,P B E J,P J M O,P A B E,N F J S,P F I K,P K O Q,P E I K,N F M O,P F I L,N K M R],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K B,k I K Q,k G L E,k B I Q,k D I F,k G G A,k D J L,k D F F,k D F Q,k I B I,k F S T,k G M O,k D O E,k I D O,k I A O]),
  ([N I M O,N F J S,N B J M,N F M O,P J M O,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k B G J,k B E D,k A A F,k B A B,k E O R,k G G J,k G G O,k E O D,k D F D,k F D J,k B E B,k B A A,k I L S,k A M E,k B J T,k B Q M,k B T R,k A S K,k B R K,k B D B,k I M J,k F D L,k D K K,k F D S,k F E D,k B S B,k E K Q,k I M L,k A E J,k F D Q,k F D R,k B S R,k I M M,k F B T,k F I T,k F O R,k F Q A,k B L L,k B Q B,k I M O,k B G K,k E A S,k G T Q,k E S M,k B A Q,k D O D,k G J D,k G J E,k G J G,k G J J,k F S O,k B D E,k D K L,k D F F,k F K I,k D G D,k I B M,k B L I,k B M I,k I L R,k D L D,k G L F,k G B S]), ([P A B D,P D E J,P K O Q,P I K O],[k A A A,k A A B,k A A J,k B E D,k D D D,k D L B,k B E B,k D K S,k F S T,k B S B]),
  ([N E J M,P K O Q,P E F K,P I M O,P M O S,N K O R,P D F I,N B J M,N D E G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k D D Q,k A A F,k B E Q,k D E I,k G G O,k B D S,k A Q R,k F E D,k F O T,k B Q J,k B S E,k A G L,k B L L,k I M R,k B L G,k E E J,k F D R,k G R I,k B T I,k D O D,k F S O]), ([N F J S,N F M O,P J M O,N B J M,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K B,k I K D,k I K Q,k I L M,k I M Q,k B E D,k D A L,k D D Q,k D F B,k D I F,k B A B,k F D J,k A T O,k B E Q,k B E B,k G M I,k B A A,k A T I,k D B Q,k G R Q,k G R S,k G R T,k B R K,k B S R,k E D D,k G L D,k D I A,k I B I,k I B O,k I M S,k D T R,k E D I,k E I F,k G E S,k F I L,k F B B,k B L G,k D L Q,k E R E,k F M B,k B O O]),
  ([P A B D,N F M O,P J M O,P M O Q,P F J S],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B A G,k I K Q,k B E D,k D A L,k A A D,k B A B,k B T F,k B F L,k G G O,k B A I,k B E B,k B A A,k D M E,k F O B,k B A L,k B O F,k A M M,k B B Q,k D L D,k B S E,k F I S,k E L Q,k D T R,k G E S,k I M E,k D F F,k E R E,k D L Q,k B O O,k F M B]), ([P E J M,P J K S,N F M O,P B D F,N D E F,P A D F,P A B J,P M O S,P J M O,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K D,k D T S,k G E S,k I K Q,k I M E,k B E D,k D D Q,k D I F,k B M T,k B T F,k G G A,k B F L,k E M D,k A B E,k B M R,k B E B,k E R G,k A D E,k E L Q,k B S R,k D F F,k E K M,k G J J,k B M L,k D S T,k F F M,k G L E,k B G E,k D O R,k D F Q,k I D R]),
  ([P L R T,P D E Q,P E F K,N K Q S,N M S T],[k A A A,k A A B,k A A J,k A A O,k A A R,k A A S,k D I F,k G G O,k I D E,k I D R,k G E O,k E E E]), ([P E J Q,N E J M,N D E F,P B D F,N F M O,P F M S,P J M O,P J K S,P A B E],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k B R M,k B B Q,k I K Q,k B E D,k D D Q,k D I F,k B A B,k G G A,k D E I,k G G O,k D M R,k G B L,k D F D,k B E B,k B A A,k A Q R,k B Q E,k B M R,k B Q J,k B S E,k A B D,k D O D,k A I R,k D O T,k B G E,k B G S,k G T Q,k F D R,k B T Q,k G L D,k B M E,k E F T,k D I A,k I O D,k I B L,k D F Q,k D T K,k G L E,k G R G,k B M L,k D S L,k E K K,k B S R])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F K O,N L O Q,P M O Q,P D G I,P J M Q,N J S T,N A B D,N E J M,N B E F,N B J M,P I K M,N D F G,N K M Q],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k I K D,k B L G,k D F B,k B A S,k G G K,k G G O,k F D R,k A K I,k B T I,k F K I,k A K L,k I A S,k B L I,k I L O,k D B E,k E G B,k G G J,k G R T]), ([N F I M,P O Q S,P M O Q,P B D F],[k A A A,k A A B,k A A O,k A A R,k A A S,k B E D,k D D Q,k G G J,k G G O,k B E B,k G R S,k A T B,k E E K,k B S R]),
  ([N K R T,N M Q R,N F M O,N E J M,N B J M,N A B D,P M O Q,N L O Q,N J S T,P Q R T,N E J Q,P E F K,N G I K],[k A A A,k A A B,k A A J,k A A O,k A A R,k A A S,k D D F,k I K F,k B J R,k D F J,k B E D,k D I B,k D F D,k G G O,k G G M,k D G S,k B E B,k F Q B,k E B Q,k F E D,k F S M,k F O T,k B T R,k A G M,k A G L,k B L G,k I O F,k F D R,k F S O,k B M E,k B T M,k G A K,k B I D,k B I E,k D K E,k D K I,k E A Q,k I O G,k E S L,k I L O,k B S R,k F K K,k G L G,k D T B]), ([N F M O,P M O Q,N B J M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k B A G,k B G J,k I K Q,k I L M,k I M T,k B E D,k D F B,k D I F,k A A F,k B A B,k B T F,k D B I,k G G A,k E O R,k D E I,k G G O,k B A I,k D F D,k F D J,k B A E,k I O A,k B E B,k B D S,k B A A,k A M O,k A F T,k B A L,k B O A,k B T R,k B R K,k A M M,k B L S,k B B Q,k E Q K,k F E D,k E G F,k F J J,k B L G,k E F G,k F D R,k I A T,k B M E,k I O B,k F O T,k B L L,k I O E,k A R L,k F S M,k D S T,k G J G,k D K L,k I O F,k I B B,k F S O,k I O I,k B J K,k I D F,k B J M,k D F Q,k I B A,k G L D,k G L E,k D I A,k B Q B,k I B O,k F Q A,k E A Q,k I O G,k B S R,k E S L]),
  ([P I L R,N D F M,P D G L,P F I L,P E F M,P B D F,P D F Q,P D E Q,N J Q S,P O R T,N F J O],[k A A G,k A A J,k A A R,k I K B,k G K F,k A A F,k E K E,k I A A,k B J T,k E E E,k E G A,k D K K,k G O M,k G E R,k D I A,k F M M]), ([N E J M,P F I M,P M O Q,P J M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B G J,k I K Q,k I L M,k I O J,k B E D,k D I F,k A S J,k A A F,k G G A,k D E I,k B G I,k D F D,k F D J,k A O L,k D T M,k E G T,k E L E,k F S Q,k B E B,k A L S,k B D S,k A Q R,k A O K,k D K A,k B T R,k F D K,k F O T,k B Q J,k B S E,k A G L,k B L L,k A F M,k A I R,k D L B,k E D L,k E D R,k D O G,k A I D,k B L G,k I L O,k A M J,k E F M,k F D B,k B S R,k F Q A,k B M L,k I O K,k D F O,k D F Q,k I B I,k I B R,k G E Q,k G T T,k D O R]),
  ([N I L R,P B D F,P J M O,P A B E,P F I K,P I K O,P F M O,N O Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K B,k I L M,k D I F,k B T F,k G G A,k D J L,k D F Q,k I B I,k I B O,k I B R,k G E Q,k G J J,k E F E,k F F M,k G T T,k D O R]), ([P L R S,P Q S T,P D G K,P E F M,P F M O,N M Q S],[k A A A,k A A B,k A A J,k A A O,k I K D,k D I F,k E L E,k I B I,k I B L,k D G K,k G E Q,k F L T,k E E E]),
  ([P Q S T,P B D M,P M O Q,P A B E,P E J O,P D G L,N F J O,P D G K,P E F M,P F M O],[k A A G,k A A J,k A A R,k A A S,k I K B,k I K D,k B A F,k B B L,k G I O,k A A F,k E K D,k E L E,k E L I,k E D L,k B D S,k B J T,k I O O,k F J B,k D K K,k D I A,k F O A,k G K A,k F F O,k G E T,k D O R]), ([P B D F,P F I M,P J M O,N B J M,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k I K D,k I K Q,k I L M,k F D Q,k B G J,k I O J,k I O L,k B E D,k D F B,k A A F,k B A B,k B T F,k G G A,k G G O,k B G I,k D T M,k E F M,k E L B,k E L E,k A R G,k D T R,k E I F,k B E B,k G G Q,k B A A,k F D R,k E F B,k B I R,k B Q R,k D K A,k E R D,k B D A,k B O A,k B S R,k B T R,k A K K,k B M E,k B I Q,k E Q M,k E R I,k F B D,k A K A,k D F F,k B M G,k B L I,k B L K,k I O M,k A E T,k I O Q,k D K I,k D K M,k E K M,k G J J,k F M A,k F M F,k B M L,k D S T,k I O K]),
  ([P F I M,P M O Q,P J M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I L M,k I O J,k I O L,k I O R,k D F B,k D I F,k A A F,k B A B,k B M T,k E O D,k E L E,k E D I,k B A A,k E A K,k B J T,k D B A,k F I L,k B O F,k D K K,k B L G,k A K B,k F L S,k D L Q,k G E Q,k G E T,k I B I,k G K A,k D I A]), ([N B D F,N F J M,P I M O,P G K M,P M O Q,P F M O,P E J Q,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k B L G,k D I F,k A A F,k B A B,k D E I,k G G M,k G G O,k E O D,k D L B,k B A A,k I L M,k B J T,k B S E,k B O F,k D K K,k A Q R,k A K E,k F L S,k D L Q,k G E Q,k G E T,k I B I,k G K A,k D I A]),
  ([P M O Q,N B J M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I L M,k I O J,k I O S,k B E D,k D D Q,k D I F,k A A F,k B A B,k D E I,k G G O,k E O D,k A O L,k E L E,k F S Q,k G G J,k B E B,k A S S,k B A A,k A T B,k B J T,k A O K,k D G K,k A S K,k B S R,k D K K,k E E B,k F J D,k I O T,k E E J,k F B B,k F E E,k B S E,k E D R,k G R I,k G R J,k I B I,k G J Q,k D I A]), ([N F I M,P O S T,P G L Q,P B D F,P A B J,P O Q R,P A D F,P G L R],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k B E D,k D D Q,k A A F,k G G O,k G J Q,k E O D,k B E B,k A T B,k B J T,k B S R,k D K K,k D S K,k D S M,k G R F,k G S B,k D Q E,k G I B,k F E T]),
  ([P A B D,P I K Q,N F O Q,P B D F,P E F K,P O Q R,P F I K,P J M O,N L Q R,N K O S,P G L Q,P J M R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K Q,k B K A,k A A F,k B T F,k G G D,k G G O,k D F D,k B J T,k D M D,k E R D,k D K K,k G I K,k I L D,k D T T,k E B B,k E S O,k F Q A,k E T D,k E Q I,k F L G,k B O O]), ([P J O R,P D E J,P E F M,P G L R,P D G L,P O S T,P B D F,P F M O,P A B J],[k A A G,k A A J,k A A R,k A A S,k I K B,k I K D,k A A F,k E B S,k E D M,k B L B,k D Q D,k E K D,k F Q Q,k B G T,k F F A,k B J T,k B L T,k B I A,k F M M,k D K K,k D S B,k G B T])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N E J M,P O S T,P G L R,P E F M,P J M Q,P O Q R,P B D F,P F M O,P D G I,N B J M,N A B D,P I K M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k E L F,k A A F,k E B S,k B A B,k B Q K,k D E I,k E E G,k G G O,k E L E,k B D S,k I E A,k B A A,k A E O,k A F T,k A Q R,k F D R,k B I R,k F O T,k B E A,k B R K,k F E B,k B L S,k B Q J,k B S E,k B M E,k D K F,k B L T,k F E D,k B M J,k I Q B,k B L L,k I L O,k F M L,k I Q E,k F M R,k G A G,k A I M,k D T I,k E S R,k D S G,k G T O,k D Q R,k G E J,k G L F,k F M M,k F I A]), ([N M O S,P G L R,P J M O,P B D F,P F M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I K B,k I K D,k I K Q,k I L M,k I Q A,k B E D,k A A F,k B A B,k B T F,k B J A,k B Q S,k D E O,k D J E,k D K B,k I B K,k B K L,k A O L,k E B S,k D J Q,k B E B,k I E A,k B A A,k E E R,k B I T,k A F S,k F D R,k D F G,k B I R,k A O K,k E L J,k B T R,k B E A,k B R K,k G K A,k B L S,k B M E,k D K F,k G I G,k I Q B,k F D Q,k B S R,k I Q D,k I Q F,k A R E,k D T T,k G E L,k E M G,k A B E,k G I K,k D O Q,k F E O]),
  ([P G L R,P F M O,P J M O,P B D F,N B J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K Q,k I L M,k I Q A,k I Q G,k B E D,k D F B,k D I E,k B A B,k B T F,k B A S,k E E G,k G G O,k D F D,k A O L,k E L E,k B I M,k D J Q,k B G M,k D T O,k E F O,k E I A,k G B R,k B E B,k B A A,k F D R,k A O B,k A O K,k I B F,k B G L,k B T R,k B M E,k B E A,k E F D,k A B Q,k G I K,k E M G,k A Q S,k A R E,k B S E,k D L D,k D S B,k I B D,k D K D,k E L G,k F L F,k B L I,k I L O,k E G B,k G I A,k G S A]), ([N F I M,N L Q R,P E F K,P E J S,P A D E,P J O S,N B J M,P B D F,P M O S,P F M O,N M O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A S,k E F O,k G M A,k D E E,k B E D,k D D Q,k B A B,k D A T,k D E I,k D E M,k D J Q,k B F I,k B E B,k B A A,k A K B,k A T B,k B M E,k B S R,k D S M,k D S O,k F B B,k G S B,k F E E,k G I B,k B S E,k D G T,k D R S,k D S B,k G S G,k I B D,k I B S,k F R Q,k B T K]),
  ([N J O Q,P Q R T,N O S T,P F I K,P I K O,N G I K,N D E F,N F J O,P I L Q],[k G I L,k G I M,k D F G,k B R E,k I D Q,k E K O]), ([N G L Q,P E J S,P O Q R,N O S T,P F I K,P I K O,N G I K,N D E F,N F J O,N L Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k D A G,k D G T,k G G A,k D F L,k I Q K,k E M G,k I B D,k F J R,k E D T]),
  ([P F M O,P B D F,N B J M,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k I Q A,k I Q I,k B E D,k D I E,k D I F,k B A B,k B T F,k B A S,k G G O,k A O L,k E B S,k E L E,k B I M,k D J Q,k D I A,k B E B,k B A A,k F D R,k A O B,k I B F,k B I L,k I B I,k B T R,k B R K,k B M E,k D F E,k B G M,k D T O,k E F O,k E L F,k G B R,k A B R,k B G L,k D S S,k I Q J,k A J M,k B S R,k I Q L,k G I K,k E M G,k A Q S,k F Q R,k B S E,k E Q J,k D S B,k B M I,k I B D,k F L F,k D K D,k E L G]), ([N I L Q,P B D F,P J M O,P G K M,N K O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k D I E,k B A B,k B T F,k G G A,k B A A,k D F L,k D F M,k A S K,k I B F,k I B Q,k I D J,k G M K,k I B A,k E F G]),
  ([P L Q R,P B D F,P E F I,P I K M,P I L Q],[k A A A,k A A B,k A A M,k B E D,k D D Q,k D I E,k G R R,k B E B,k I B Q,k E E K,k E K L,k B S R]), ([N J S T,N E J O,P Q R T,N D F K,P E F K,P I M O,N I J S,P O Q R],[k A A O,k G S G,k I B D,k I B S,k F R Q,k B T K]),
  ([P D F I,P Q R T,P E F K,N G K Q,P J O S,P M O S,N B J M,N M O Q,P B D F],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k B Q Q,k F D Q,k D D Q,k B I M,k D E I,k D E M,k D G J,k D J Q,k D J S,k E E G,k D E E,k E E K,k E E L,k F B B,k B I L,k F D R,k F E D,k B S Q,k G S Q,k E I G,k F E E,k B T G,k B K S,k F O S,k B S E,k D G R,k B L L,k E D O,k I Q R,k D O F,k G B O,k G B Q,k I D Q,k B T K]), ([P B D F,N B J M,P J M O],[k A A A,k A A B,k A A J,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k I Q A,k I Q M,k B E D,k D I E,k D I F,k G G O,k D F D,k F D J,k B I M,k D G J,k D J Q,k B A G,k G I S,k B E B,k G J A,k F D R,k B I L,k B D R,k B R K,k B T G,k D F E,k F E D,k E K S,k I Q O,k G I T,k B Q B,k I Q Q,k B E A,k D G T,k D I A,k I B I,k B G M,k B G L,k I Q S,k B S R,k F Q A,k A R I,k E M E,k I Q L]),
  ([N A B D,N B J M,N B D F,P A G I],[k A A A,k A A B,k A A K,k A A O,k A A S,k B L G,k D F B,k D E I,k F I M,k E Q K,k F E B]), ([P D E J,P E M O,P O Q T,N K Q S,P D F K,P A B D,P O Q R,P I K Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A S,k I K B,k B E D,k D D D,k D I F,k D L A,k D L D,k D L E,k B J Q,k B E B,k D K S,k G D L,k B S B,k F R S,k E B B,k E T B,k F L A,k D E T,k G L A,k B K S,k D I A,k G F F,k I B I]),
  ([P F J M,N B J M],[k A A B,k A A K,k A F Q,k B Q K,k A F R]), ([N M O S,N K Q R,P A B D,P O Q R,P D F K,P B G I,P E J M,N J O Q,N F J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I K B,k B J E,k B E D,k D F B,k D I F,k G G A,k D K B,k B I O,k B E B,k I B I,k D K F,k B D A,k D I A,k G K A,k G L A,k D T T,k G E L,k F L I,k E R F,k A S D,k D L M,k B L R,k A S B,k F L A,k D L S,k E A D,k F O I,k E T A,k F B O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P I K Q,N J O Q,N L M Q,P O Q R,P A B D,P J M O,P G K M,N F J M,P E J M,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I K Q,k E L T,k B E D,k D A L,k D D D,k D F B,k D K T,k G G A,k B I M,k B E B,k D K S,k F I L,k B D A,k B Q M,k B S B,k A J G,k E L L,k I R E,k B G M,k D T S,k G E K,k B G L,k E R E,k E R F,k D L M,k B O O,k B L R,k F L D,k F L J,k D M L,k F B O,k F O G,k D L S,k G F T,k D G Q,k D K D,k G I F,k E K G]), ([N D E J,P A B D,P I K O,P J M O,N L M Q,P O Q R,P G K M,N F J M,P D F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A S,k I K D,k I K Q,k B E D,k B S E,k D A L,k D I E,k B F L,k D E I,k B E B,k A R A,k A Q R,k E M G,k E M D,k I R F,k I B F,k D F G,k E L R,k I B K,k G I D,k D T S,k E M E,k D G T,k E R E,k I B S,k I D Q,k B O O,k G F Q,k F O F,k D L S]),
  ([P O S T,P M O S,N M O Q,P J M O,P A B D,N E J T],[k A A J,k E A T,k G F F,k E S A,k B S L]), ([P M O S,P A B D,N M O Q,P J M O,N E J T,N L Q R,N E J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K Q,k I L M,k I R I,k G D F,k B E D,k D D D,k D I E,k A A D,k G G A,k B I M,k D J B,k D J S,k G B R,k B E B,k D K S,k D F L,k B I L,k B K S,k G I S,k B S B,k G I T,k D F E,k B D R,k D G T,k B R E,k G D B,k D G R,k F Q A,k I D Q,k G D D,k D D T]),
  ([N B J M,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I R D,k I K Q,k I Q A,k I Q T,k B E D,k D D D,k D I B,k D I E,k B A B,k G G O,k B I M,k D G J,k D J Q,k D J S,k A D S,k B E B,k I B E,k B A A,k B I L,k B O A,k B O F,k B Q E,k D F E,k I R A,k D K S,k I R G,k B S B,k D L D,k D L E,k G B M,k I B Q,k I R J,k I B K,k D F G,k F S F,k G D D,k I R B]), ([P O Q R,P O S T,P J M O,N D E M,P F K Q,P A B D,P I K Q,P G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I R K,k B E D,k D D D,k D F B,k A A F,k A B A,k B A B,k B M T,k B Q K,k B T F,k E O R,k B F L,k A G E,k B E B,k D K S,k E M Q,k B A A,k B J S,k D G J,k E O L,k E J M,k B S B,k B E S,k G I K,k F R S,k D M D,k D L A,k B O F,k F K S,k I R G,k E S T,k F E Q,k D Q R,k D O Q,k F I D,k G E M,k D I Q]),
  ([N M O S,P A B D,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I K B,k I K D,k I K Q,k I R K,k D I F,k A A F,k A B A,k A A D,k B A B,k B M T,k B Q K,k D D J,k D K B,k I B K,k B K L,k I B J,k I B I,k I E A,k B A A,k A F O,k D L F,k D F G,k B I R,k D I A,k B R K,k B S J,k D K F,k B E A,k G L A,k G L D,k A O A,k A O K,k D L G,k I R L,k D J Q,k D O G,k E A K,k E J A,k F F Q,k A F J,k G K A,k B K T,k G E T,k D O R]), ([P A B D,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k I K Q,k I R K,k I R M,k D I E,k A B A,k B A B,k B M T,k B T F,k D E I,k G G O,k E J J,k D O T,k B A A,k E A L,k B I R,k D G K,k A B B,k A B F,k B L S,k E Q O,k E Q Q,k B I Q,k F B Q,k F D A,k B O F,k D F F,k G E S,k D L Q,k F L Q,k F M E,k B I G,k D J Q,k I R G]),
  ([P E J M,P M O S,P J M O,N J O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k I K D,k B G M,k D T S,k E I G,k E J T,k E M E,k G D F,k I K Q,k I R K,k I R O,k G T G,k B E D,k D D Q,k D F B,k D I E,k B T F,k B F L,k E M D,k B G L,k B M R,k E J G,k B E B,k F I L,k A G Q,k I B F,k E L O,k D J Q,k B L G,k D F E,k E F D,k F B B,k G I K,k B S R,k I Q L]), ([P I K Q,N E F G,N A B J,N J O Q,N F J O,N E J O],[k A A A,k A A B,k A A J,k G I L,k F R S,k B E D,k D D D,k D D Q,k B E B,k B S B,k D B F,k E Q T,k E B G,k B L T]),
  ([P M O S,N J O Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B G M,k G T G,k I K Q,k I R K,k I R Q,k B E D,k D D D,k D D Q,k D I E,k A A F,k B M T,k D B I,k G G A,k B F L,k D E I,k B G L,k D O T,k E J J,k E J K,k A F J,k B E B,k B D S,k A Q R,k A B J,k B L S,k I B F,k A F L,k F O T,k B S E,k E J D,k D F L,k A B F,k E D O,k D F E,k B L L,k F R T,k E G M,k B L M,k G I K,k G I M,k I R R,k D G T,k B L Q,k D F G,k I D Q,k E I D,k E I T,k B S B,k D B F,k E Q T,k E B G,k B L T]), ([N E J M,P E F K,P F K Q,P O Q R,N E F G,P E J O,P A D E,N A B J,P D G K,P G K M],[k A A B,k A A K,k A A M,k A A O,k F J A,k B L S,k D E I,k E S S,k F D A,k D Q R,k A B F,k F I B,k B L L]),
  ([P O Q R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L J,k I R K,k I R O,k B E D,k D F B,k D I E,k D I F,k A A F,k B A B,k B T F,k G G A,k E O R,k E O D,k A G E,k E J J,k B E B,k B A A,k D G J,k B J T,k E J M,k I B F,k B D A,k B O A,k B T R,k D K K,k I R S,k E Q K,k D K B,k I B I,k I B K,k A E S,k D I A,k E G I,k B E A,k G L A,k G L D,k F M G,k G I K,k A O L,k E B S,k B L G,k A M J,k B R K,k E E R,k F E O,k G K A,k E I Q,k D Q A,k F T M,k E R A,k B L T,k B M G,k I R T,k E I I,k G E L,k E Q M,k D O Q]), ([N M O S,P F I L,N M O R,P M O Q,P E J O,P B D M,P D G L,N F J O,P D G K,P E F M,P A B E,N O Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k D I F,k G G A,k D K B,k I B I,k B K T,k D F O,k I O Q,k G L E]),
  ([P E J M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k A R G,k I K Q,k I L M,k I R K,k I R O,k I S A,k B E D,k D D Q,k D F B,k D I F,k E D I,k B A B,k B M T,k B Q K,k B T F,k G G A,k B F L,k D E I,k G G O,k E M D,k A R F,k D F D,k D J Q,k B E B,k B S E,k F I L,k B A A,k A F O,k D K A,k B G J,k D O S,k E I F,k E J G,k E J I,k F F R,k B D A,k B O A,k B T R,k E L Q,k B L G,k B G I,k A B J,k E Q M,k E R A,k F B D,k D F F,k A E Q,k F B B,k E F B,k D O G,k B M G,k B L I,k B S R,k F D E,k F D F,k B M E,k B L Q,k I S B,k B G M,k G E S,k B F Q,k D O R,k D K I,k G J J,k D S T,k B G E,k I A A,k I D R,k G K F,k D F Q]), ([P F I L,P B E F,P K O Q,P I K O],[k A A A,k A A B,k A A J,k A A K,k B E D,k D I D,k B A B,k D B I,k B E B,k B E M,k B A A,k A T A,k A T L,k G J J,k A T G,k E B K,k E G R,k B R K])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k I R K,k I S A,k I S D,k B E D,k D D D,k D D Q,k D I F,k A A F,k B M T,k E J J,k D J Q,k A F J,k B E B,k B D S,k B I R,k D O S,k E J G,k A F L,k F O T,k B I Q,k A B J,k A B F,k D F F,k B L L,k E G T,k G L D,k D I A,k I B O,k I S E,k B L Q,k A F D,k E I S,k E I B,k D B F,k B S B,k E B G,k E Q T,k B L T]), ([P I J M,P D F I,N A B D],[k A A A,k A A B,k A A G,k D D Q,k D F B,k E E I,k E K A,k B L G]),
  ([N B M O,N K O S,N I O R,P B E F,P D F I,P B D F],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K B,k I S F,k F F D,k D D Q,k B T F,k D B I,k A S O,k G G M,k A T T,k G J R,k E E I,k A S M,k E B I,k E E T,k D I A,k F F J,k G R A,k B R L,k A T M]), ([N F I K,N A B E],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I K B,k I K D,k I S F,k B E D,k D D Q,k D I F,k A B A,k B M T,k B T F,k D B I,k G G G,k G G M,k B E B,k E B I,k E R K,k E R M,k I K F,k B M S,k B S R,k E Q L,k I S G,k B E I,k D I M,k D I O,k E G G,k E I L,k F K Q,k F Q T,k B L G,k B L L,k B L T,k E E S,k E E T,k G Q K,k G Q T,k G R D,k I S I,k D Q L,k E J R,k E R R,k D D L,k D I S,k B S E,k E F B,k A Q S,k E I J,k E I K,k I B O,k G K D,k D I A]),
  ([P F K O,P M O Q,N I K O,P B E F],[k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k B A B,k D B I,k G G M,k B A A,k E B I,k B R K,k E G R,k F F I,k D J I,k E J R]), ([P D F I,P B E F,P F I K,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k D M A,k E E M,k E E O,k F B K,k A S R,k B T F,k D B I,k A S O,k E G J,k G G K,k G G M,k I S G,k D J B,k D J D,k F B B,k A S M,k E J E,k E B I,k E E T,k I K F,k I S K,k B L T,k G K Q,k G K R,k D G G,k D I A,k E E Q,k G R A,k A T M,k B R L,k F F J,k D Q L,k E J R,k E R R,k D E Q,k B S E,k E I E]),
  ([N O Q R,N F K O,N J M T,N J M S,N D F I,P B E F,N I O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k D E Q,k B F K,k D I F,k A J E,k A D S,k B Q K,k B T F,k D B I,k E G J,k G G K,k G G M,k B T D,k A F E,k B G B,k G T J,k G T K,k A J S,k E B I,k E E S,k I K F,k E I E,k B T I,k G K Q,k G K R,k A J R,k A G K,k B L T,k B F M,k B S E,k D G G,k D I A,k B R S,k A I K,k E R R,k I B L,k D S E,k F T K,k D K M,k D Q O,k I A E,k F G M,k F G Q,k G M F,k B R I]), ([N F K O,P B E F,N J M S,N D F I,N J M T,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k A S R,k D I E,k A D S,k D B I,k G G A,k G G K,k G G O,k G G M,k G T K,k E B I,k B T I,k G K R,k G K S,k E F J,k D I A,k B F A,k I B Q,k I S M,k D F L,k B J G,k G I R,k B R E,k B S T,k E G K,k G R A]),
  ([P O Q R,P B E F,P F I K,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I S L,k A S R,k D F B,k D I E,k D I F,k A A F,k B A B,k B M T,k B T F,k D B I,k G G A,k G G D,k G G O,k E O D,k G G M,k B A A,k B J T,k A J S,k E B I,k E E T,k E F A,k D K K,k B R K,k G T M,k I S O,k E F S,k E G Q,k F F I,k G L Q,k I B Q,k E J R,k D J A,k D F L,k D I M,k E F F,k E G K,k B R E,k G I M,k G I T,k A D J,k E F O,k A D K,k G T B,k I B I,k D F O,k G J T,k G K J,k G T A,k F G T,k D J K,k D Q R,k G L M,k A B M,k B O A,k E R S]), ([P I L R,P A D E,P B E J,P B M O,N F J O,P F I L,N F M O],[k A A B,k A A K,k A A R,k A A S,k I K D,k I S F,k G K F,k G L E,k G G K,k G G M,k E I K,k D Q L,k I K F,k A R A,k E R R,k B S E]),
  ([P B E F,P B D F,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K D,k I S F,k I S L,k I S Q,k D F B,k D I F,k B A B,k B Q K,k B T F,k D B I,k G G A,k E G J,k G G K,k G G M,k D J M,k B A A,k A F E,k A J S,k E B I,k E E T,k E F A,k E F M,k B L T,k B R K,k G T K,k I S O,k G G S,k B J F,k E G R,k F F B,k F F I,k I S K,k D I S,k E G L,k G G T,k E F B,k B R E,k B R G,k D F G,k I S R,k A T J,k D F O,k D F Q,k E G S,k I B O,k I D R,k E J O]), ([P E F G,P B E M],[k A A A,k A A B,k A A G,k A A R,k A A S,k I K D,k I S F,k D F B,k F Q T,k E K J,k E I L,k D I O]),
  ([N A B E],[k A A B,k A A J,k A A K,k A A R,k A A S,k I S F,k I S J,k B M T,k G G M,k E R M,k I S T,k B L L,k A D S,k I S S]), ([N O Q S,P F I R,P I R S,P B D F,P J K Q,P L R S],[k A A A,k A A B,k A A K,k A A R,k A A S,k I K D,k I S F,k I T A,k D I F,k B A B,k B T F,k D B I,k G G K,k G G M,k I B O,k B A A,k A J S,k D M O,k E E S,k E E T,k E F A,k F D D,k B Q E,k B F M,k G T K,k A B G,k I B L,k D O K,k E F Q,k F T I,k G J M,k B T I,k D K M,k D Q O,k I A E,k F G M,k G M F]),
  ([P F I L,P B D F,P L R T,P I R S,P L R S,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I S F,k I T A,k D I E,k D I F,k B A B,k B T F,k D B I,k G G A,k G G K,k E O D,k G G M,k I B I,k B A A,k D F K,k A J S,k D M O,k E E T,k E F A,k F D D,k E F O,k B Q E,k A B G,k D O I,k F R D,k B Q D,k G M D,k B F R,k I B Q,k I D E,k D F L,k D O O,k G I E,k G I T,k G T L,k I T B,k D Q J,k G T J,k F F E,k G I R,k G I M,k F F F,k I A G,k B T K,k I D R,k G D S]), ([P B D F,N I L R,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I S F,k I T A,k I S S,k A S R,k D I F,k B T F,k G G A,k G G K,k G G O,k D J L,k G G M,k B D J,k B T T,k D F Q,k I B I,k F D D,k D G G,k A B G,k D O I,k I T D,k B Q B,k B S T,k F R B,k A J J,k E E I,k F B B,k F B K,k E F I,k D I M,k A B F,k I I R,k E T G,k D J I,k E B E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P O Q R,P D I L,N B D F,P D G L,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D I E,k A D S,k B A B,k G G A,k E B E,k E K I,k E M M,k G G O,k B A A,k F K Q,k F K E,k B Q E,k B L G,k D L J,k E T E,k G D R,k G E I,k I B Q,k F L E,k D F L]), ([N M O Q,N B D F,N I L R,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I K B,k I S F,k I T A,k D F B,k D I E,k D I F,k A D S,k B A B,k G G A,k D E M,k D J B,k D J L,k D I M,k B A A,k B Q O,k B T T,k D M T,k I B I,k E K A,k B Q E,k F D G,k F J G,k B Q I,k B L G,k D O I,k D L J,k F S G,k G D R,k D F L,k I B Q]),
  ([P O Q R,N I L R,N B D F,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k D A L,k G G A,k E B E,k E J R,k E K I,k G G K,k G G M,k B D J,k F F L,k F K Q,k I K F,k B D I,k A E I,k B L G,k B O M,k D K T,k I T F,k B S E,k B O R,k E T J,k E R E]), ([P D E M,P E J O,P L R S,P J O Q,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k D I F,k D L A,k D L I,k D L J,k G G K,k B S E,k G E F,k F T L,k I B O]),
  ([P A B D,P L R S,P D G I,P L R T,P E G I,N O Q R,N G L R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K D,k I S F,k D F B,k D I F,k B T F,k G G K,k G G M,k D M F,k A J S,k I K F,k B O M,k A J R,k D K T,k B S E,k F I L,k F J R,k E L Q,k I J F,k I D K,k I T J,k F J G,k F K E,k D I O,k E A B,k G F A,k G F R,k E R T,k D L Q,k D L S,k B O T,k A L D,k F M D,k F O J,k I B O]), ([N I L R,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K B,k I T A,k I T E,k D F B,k B A B,k G G A,k D E I,k D J L,k A A T,k A D S,k B A A,k B D J,k B T T,k D B R,k D F Q,k B Q E,k B D I,k D R I,k A M A,k I T G,k I T I,k I T K,k B L G,k A G L,k F I L,k F O M,k D R M]),
  ([P D F G,P B D M],[k A A A,k A A B,k A A G,k A A R,k A A S,k I K D,k I S F,k D F B,k F K Q,k E K A,k E G G,k D I O]), ([N K O Q,N F J Q,P L R S,P B D F,P F I K,N O Q R],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k I S F,k I T A,k I S S,k I T E,k D E Q,k D J I,k D K G,k D I F,k B A B,k B T F,k D J Q,k G G M,k I B O,k B A A,k A J S,k E E T,k F D D,k A B G,k D O G,k D Q J,k F R B,k F F F,k B Q B,k B M E,k G K J,k G O L,k G T S,k D T D]),
  ([P L R S,P D E M,P B D F,N O Q R,P E G I,P F I K],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K D,k I S F,k I T A,k I S S,k I T E,k A S R,k D F B,k D I F,k A E G,k B A B,k B T F,k E E G,k G G K,k G G M,k A E F,k B A A,k I J F,k E E S,k E E T,k B Q E,k B F T,k G R A,k G T K,k B F M,k E E I,k I B L,k D O K,k F T J,k G R G,k E F E,k I T O,k F T I,k G T J,k G K S,k G K T,k G R O,k B F A,k B Q B,k B T B,k F T E]), ([P D E M,N O Q R,P F I K,N A B D],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k A E G,k B A B,k B T F,k D B I,k G G A,k G G D,k D J Q,k G G K,k G G M,k A E F,k I T M,k B A A,k E E B,k A J S,k D M O,k E B I,k A B G,k B L G,k B Q E,k A G K,k E E S,k E E T,k B R Q,k G T K,k I J F,k I T Q,k E F B,k D I A,k G K D,k G K R,k G L K,k G T F,k A O E,k D O K,k E F Q,k F T I,k G L F,k D J I,k D K G,k D Q M,k F R B,k F R G,k F G L,k F G O,k B T R,k G K G,k F B A,k G T S,k B L I,k D O O,k F M O,k G D T]),
  ([N O Q R,N A B D,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k I T L,k I T R,k D F B,k A A F,k B T F,k D B I,k G G A,k G G D,k D E I,k D J Q,k G G K,k E O D,k G G M,k B D S,k B J T,k A J S,k E B I,k I K F,k F J E,k D K K,k A I L,k A G K,k B L G,k B S E,k B R Q,k E E S,k E F S,k F D D,k D O A,k G L Q,k D O G,k D O M,k B E G,k F K E,k B L I,k F B D,k B T R,k F R G,k G B E,k D J I,k D J K,k F T L,k D O K,k G T D,k G T E,k G J S,k D A I]), ([N L R S,P B D F,P O Q R],[k A A B,k A A K,k A A M,k A A R,k A A S,k I K B,k I S F,k I T A,k B A B,k B T F,k D B I,k B K G,k D I A,k G G M,k B A A,k B K I,k D M O,k E E T,k F D D,k B E A,k B Q E,k G T M,k A B G,k G I D,k G I K,k G T L,k F E O,k F F E,k G L A,k A B I,k D Q I,k D Q R,k F S E,k F G T,k D O I,k G K G,k G T B]),
  ([P I Q R,P B E M,P F I O,P E F I,N J M S,P Q R T,N O S T,N I J R],[k I T A,k G S L,k B E L,k G D M,k G T S,k D O O]), ([N A B D,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k I T L,k I T S,k A S R,k D F B,k D I E,k D I F,k A A F,k B M T,k B T F,k D B I,k G G A,k G G K,k E O D,k G G M,k E O L,k B J T,k A J S,k D M O,k E B I,k E R K,k B I J,k D K K,k I T M,k A G K,k B L G,k B R Q,k E E T,k E F A,k E F S,k F D D,k I T T,k G T M,k G L Q,k G Q R,k G R A,k I B I,k I B L,k B F R,k E E I,k D O I,k D O K,k I B Q,k F R F,k F T J,k B F F,k D I T,k G R E,k B E K,k E F D,k B T A,k G I J,k G I K,k G I M,k D G T,k B Q B,k F R B,k G R L,k I A D,k B K S,k J A A,k D G F,k B T D,k F S D,k G D O,k I E E,k D O O]),
  ([P D E M,P L R S,P F I K],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k I S F,k I T L,k J A B,k D I F,k D I G,k A E G,k B T F,k G G K,k G G M,k D L J,k I B I,k B I I,k D M B,k I K F,k D M M,k D K T,k B S E,k G E D,k G E E,k G R L,k G J T,k F K R,k B O D]), ([P L R S,P O Q R,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k I S F,k I T L,k J A B,k J A D,k D F B,k A A F,k B T F,k G G A,k G G K,k G G M,k B D S,k A J S,k D M B,k F J E,k A J R,k A E K,k B O J,k F J G,k D I M,k G R A,k E M M,k D M J,k F K F,k B O T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D E M,P O Q R,P D F K,P F K O,P D G I],[k A A A,k A A B,k A A M,k I S F,k F K A,k D F B,k E M M,k F J G,k D I M]), ([P O Q R,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k I K B,k I S F,k J A B,k J A E,k D F B,k B A B,k G G A,k G G K,k G G M,k A A D,k B K G,k D I A,k I T T,k B A A,k E O L,k I K F,k B K I,k B O F,k B R K,k D K T,k B E A,k B S E,k F I L,k G I D,k G I Q,k A E K,k E L R,k B O J,k G L A,k J A F,k D L G,k D L J,k F S E,k G E I,k E B E,k F L A,k E T E]),
  ([P D E M,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k J A B,k J A D,k J A G,k A E G,k D B I,k G G A,k G G K,k G G M,k D L I,k D L J,k A A D,k D I A,k I T M,k I K F,k A G K,k D K T,k B R Q,k B S E,k I J F,k A R A,k F T G,k G E G,k G K D]), ([P G L R,P A B D,N O Q R,N D E M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k I K D,k I S F,k D D Q,k D F B,k A A F,k B A B,k B T F,k D B I,k G G A,k G G K,k E O D,k G G M,k A S E,k B D S,k B A A,k B K B,k A J S,k D M B,k I K F,k A L M,k F J E,k B E A,k A J R,k B O F,k A I L,k D K R,k A E K,k G I D,k B S E,k B R Q,k B O J,k E L Q,k E L R,k I J F,k F J G,k G K R,k G L A,k D I O,k A K G,k F K A,k F K S,k A K F,k E A B,k G F A,k E R T,k D L Q,k B O T,k F L M,k F L O,k F L R,k A L B,k D I Q,k G K D,k D K G,k F O K,k G F S,k D L S]),
  ([P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k I T L,k J A B,k J A G,k J A I,k D F B,k A A F,k B T F,k G G A,k G G M,k D J M,k J A J,k B D S,k D M B,k D I A,k F J E,k A E K,k B O J,k B O M,k F J G,k F K E,k D I O,k G R A,k A R T,k G F A,k F O E,k D L Q,k D L S,k F L M,k F M A,k D I Q,k D K L,k G F S]), ([N O Q R,N D E M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k J A K,k B E D,k D D Q,k D F B,k A A F,k B T F,k D E I,k G G K,k G G M,k B E B,k B D S,k I K F,k A T A,k B S R,k D B F,k F J E,k A I L,k A J D,k F J F,k A L J,k B S E,k D I O,k I J F,k A R A,k D O A,k A R K,k F B B,k F B D,k A R J,k B L G,k J A J,k B O M,k D I A,k F K E,k I T K,k A R S,k G F A,k D E D,k D L Q,k G R A,k F L M,k F M A,k F O E,k D I Q,k D K L,k D L S,k G F S]),
  ([N D E M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k J A K,k J A L,k B E D,k D D Q,k D F B,k A A F,k B M T,k D E I,k E O D,k G G M,k B E B,k B J T,k I K F,k B S R,k D K K,k A I L,k A J D,k F J F,k E A M,k B S E,k D I M,k G Q L,k D O A,k E M M,k F B D,k F J T,k F K E,k G I B,k B O L]), ([P A B D,N I J M,P L R S,P O Q R],[k A A B,k A A J,k A A K,k A A R,k A A S,k I S F,k J A M,k B T F,k D B I,k D I M,k G G M,k D L J,k D M B,k G D Q,k I T I,k G R A]),
  ([N I J M,P L R S,P O Q R,P I R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I S F,k I T A,k J A K,k J A M,k J A O,k B E D,k D D Q,k D I E,k B T F,k D B I,k A S O,k D I M,k G G M,k D D R,k A E G,k B E B,k A S M,k E B E,k E J R,k D M O,k I T M,k B S R,k B L G,k E E Q,k E E T,k F B B,k F F G,k G Q S,k G R A,k G T M,k E T F,k I B Q,k A T M,k B T O,k B Q F,k F R R]), ([P M O Q,P E J O,P D I K,P D G L,P L R S,N I J O,P A B D,P O Q R,N B D F],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I K D,k J A K,k J A M,k J A O,k I T F,k I T I,k A K R,k D L A,k E B E,k G G K,k D L J,k D L K,k G R E,k D M G,k B S E,k E T E,k G E G,k G E I,k G F J,k B O Q,k G E D,k F L B,k F L D,k G Q M,k D D T,k D G T,k I D Q]),
  ([N G L R,N E M O,P O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I S F,k I T A,k J A K,k J A M,k B E D,k D A L,k D D D,k D D Q,k D F B,k D I E,k D I F,k B A B,k D B I,k G G A,k G G O,k D I A,k G G M,k G G G,k A E G,k B E B,k B A A,k B D G,k I B I,k D M O,k I K F,k I T M,k B M S,k B S R,k D B F,k D G G,k B Q E,k A J B,k F R A,k J A Q,k D M S,k D T F,k E A J,k E E I,k I S G,k B Q G,k B M I,k G T M,k D K T,k D L J,k D L K,k D M G,k D M M,k B S F,k G D R,k G E A,k B O O,k I B Q,k J A R,k F L K,k F L L,k I T G,k D G T,k D D T,k G R E,k I D Q,k G F J]), ([N M O Q,P G L R,N E M O],[k A A A,k A A B,k A A J,k A A M,k A A S,k I S F,k I T A,k J A K,k J A M,k B E D,k D D D,k D I M,k G J O,k B E B,k D M S,k B S R,k B Q G,k I S G,k F S F,k D L J,k D E A,k G E B,k B J O]),
  ([P A B D,P G L R,P O Q R,N A M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k J A K,k J A M,k B E D,k D D D,k E T E,k B A B,k B T F,k G G M,k G J O,k D L J,k B E B,k D K S,k B A A,k D M B,k G E I,k B S B,k B O F,k G E B,k F L A,k B J O,k G L A,k B J Q]), ([N E M O,P O Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k J A K,k J A M,k J A S,k B E D,k D I F,k B T F,k G G M,k A E G,k G J O,k J A T,k B E B,k I T M,k B E O,k E B E,k B S R,k J B A,k B L G,k I S G,k E E T,k I T T,k G R A]),
  ([P O Q R],[k A A A,k A A B,k A A J,k I S F,k J A K,k J A M,k J B B,k B E D,k D L G,k E E B,k B E B,k D I M,k B S R,k I S G]), ([N A B D],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k J A K,k J A M,k J B D,k B E D,k D I F,k B T F,k G G M,k G G G,k A E G,k B E B,k A E F,k I T M,k B S R,k A B G,k B L G,k I S G,k E E S,k E E T,k D I O,k G Q K,k G R D,k D Q L,k F F D,k D E G,k G J R,k G R B,k D I A,k I B O])
]
private def rs14 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k J A K,k J A M,k J B D,k J B E,k B E D,k D D D,k D B I,k G G M,k G G G,k A E G,k D L G,k D L I,k D L J,k A A D,k B E B,k D K S,k I K F,k I T M,k F Q T,k B R D,k B S B,k D K T,k A L I,k I I G,k B S E,k I J F,k A Q S,k F T G,k G E G,k I T J,k G K D,k D I A])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N G L O,N B D F] := by by_contra hne; exact p12 ⟨(by cases hv : fn 5 9 11 <;> first | rfl | exact absurd ⟨N G L O, by simp, hv⟩ hne), (by cases hv : fn 1 2 4 <;> first | rfl | exact absurd ⟨N B D F, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N G L O] := ⟨N G L O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 9 11 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [N F G L] := ⟨N F G L, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 9 <;> first | rfl | exact absurd hv p14⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
    · exact he13
    · exact he14
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4.main

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_case4Proof
