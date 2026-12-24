import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  h 0 1 2 = true →
  ¬ (h 6 9 10 = true ∧ h 8 11 12 = true) →
  ¬ (h 6 9 10 = true) →
  h 5 7 8 = true →
  h 2 3 4 = true ∧ h 13 14 15 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  h 0 1 2 = true →
  ¬ (h 6 9 10 = true ∧ h 8 11 12 = true) →
  ¬ (h 6 9 10 = true) →
  h 5 7 8 = true →
  ¬ (h 2 3 4 = true ∧ h 13 14 15 = true) →
  h 2 3 4 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  h 0 1 2 = true →
  ¬ (h 6 9 10 = true ∧ h 8 11 12 = true) →
  ¬ (h 6 9 10 = true) →
  h 5 7 8 = true →
  ¬ (h 2 3 4 = true ∧ h 13 14 15 = true) →
  ¬ (h 2 3 4 = true) →
  h 3 5 7 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  h 0 1 2 = true →
  ¬ (h 6 9 10 = true ∧ h 8 11 12 = true) →
  ¬ (h 6 9 10 = true) →
  h 5 7 8 = true →
  ¬ (h 2 3 4 = true ∧ h 13 14 15 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 3 5 7 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 2 3 4 = true ∧ g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 2 3 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 3 5 7 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1


namespace OMACombCase1


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,true)],[(3567,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42e1d52010b20ba75480421d0ca01dcb87690428dd427631a0509d94681da6310907699442410ba65480799508241302af6a584241da9430905800feda405d0a586c10ba9428043faa5201da75109042ea5d201a97e65b050a5d4681003b6a6201c2da91a04eda7e65b0402a58441742a61b0610a586c1c8da74a0432e10a010c843280612e98e81002e9d0a01da74309043fb69e01072eda610904183236a5e81972a61b0652e98e81974a63b04025d08010b974280432e50a01dcb97090400875428040150c801543760b042150ca0106fd9854090772150241c5d964a043fb662010c8532807b6584241852961b042ea14a01da853090576dfc5da94a0432e14a01ea94309076e14c24185b964a0616e98e810fea98804183b6e58241eda630907fa98c241c5db94a0721f69ac1d97ea6b0650ae86c12b1765d281009742305f6dd036a1d8241dc8760904025d80c100a7603043fb6a2010c8752804321d520100c875407b6a58241dcba6090549d8c681542761b072f6a6281a9631090432150a010cb87580615258ec1db876090402e1d8c10c54328043fb6e201edb760907176dd281742ba1b04321d0a0187ba64a0661d0c241a6431090549d0c681 0x5e16f0ae631a40b040180190c0c10065301041b001d9408160321d42010261d8c2410620054205040150c1410fe12016e08753280401d4c0c1142e049449841230f85328044fda00f875404f06a0626c0504904f84e800bf06f1611240fe164167441f04f8916f007643004181a1330fc0a10ff5029448181251245ae17592c112885ba64a043fb21601165fea6409076dfa9ac1c87ea6b0459059859400a400743220459435fb6990e4116612516713003721d9241876ba4b04321cca01070873a40b040c1d960a0614e582c1753960b0403b659410ebc8d975a07217592c1ed9764907b590c241200140190c141006540304500765440409876409041d90ca01a964309043d1a843960b06152582c10a50f84328041982dc1a403e1d1010b5437650a05d0e582c187fed6a042c0193235d52810096505041cb2365d281829651a07b5944241c8d654a04198600da982042c003b65d41d97e65b07b5d4424114000da97506a5f596c1066829751a04007d00974220772e5da4107c00025d800100a96030438c02990041dcba409042e90ca011c3ca610c4241da43109050c5d82c10b8432804acb8da4b043ac3840829431a041c661508241542760b04021d5181) (cond (Nat.blt j 3) 0x41e07f772e98e41306be0a5d0681007d87dc7e0321d0601228527641a047e87f489aa59042410c6e551b64c8861dae8ec11fd1f71fa030b6586811b716d0eb1bb681be16e5d2810b8741a30b05d06982c11fc347c7b6e5da41854ba3b042d43f6e62010c5430807e9904241db7fa6b047e000098741061d2e8ec1dc8743907b65d0e41dcba309047870b65c681961a30b065c68c2c10620630021d0c201517430a04321d46010f875180721f65ac12c39bb5904241829641a076a590e41ed96439043a45e0006c0054303045c8781e0b906c0b31750711ac3c4b04f05e42ea10a012048c25d0ca01106c03e1d4a01c87d64b042f02b40447912d64310906a5f592c1006fc3c83d849616ea52811740fc0b875280402e1d1012c3c0cda8430907b6a5da411a4004a42e46ac5a06b85a81fc5ac28c5bf2eb592c185ba74a0439fb690c241105db21f692c1eda6409043c41a451a3005f9d4a586c10ba97580461b1743a60b06a5d0c2411ad17e17200764200418c5bfa9908241003a46b86b50c6982c11aa17a001ec2590ca010a64328040190c8810087645076a1d9241063876a94b0772e992411a316d16e0ba632807b6a592411a3173a943109045d61da50ec1 (cond (Nat.blt j 4) 0x45e401d944010ec0261d90e410e706900da965047f03b89a43b49ab69904241247b88fc71f4dcb8549043e42e14ca011231240fbda97639049f47e8a8ea1758ec126d66a5fb5ac1009985943e83cc457b6a50e41007a08e471ec64a1fa0fe27d0a2073bafed6a047d46e802a58cc1073227346a51074eda910904d82ba91a04d64ecbafe6b041cc01e300b8754049e02e150a010101f10f51ed2200f87428045f49eda965907b6a58e41270819650a05d5258ec10630681e3541960b041a82ea55201da9e65b0401f9269d358ec124aed63109060ae58681829631a0772e58e41002f76a5c4241cbfedaa043f2e62010fcb828045f20ae5c681007803f6a620116f2611fe264267075065236dc87639042888b87b47fc4d07b04a878c8808901847e520c8f9d4a986c11ae1a96c00ba752804bdc97439065d294ec11eb0c97528054ca986c1fda630906a5d50e41076532804ceda6539055058c2c11a5016417650a0505d8c281eda6509047ec684c1bf1859891ad008b11dcba659065c6982c100a9653041984dc4e080875418045d5d46982c113f13afe651090799504241c87fe6b044d03f210a0100891505d82c1226829541a07236a5681954a63b0400e3 0x4b98cb21dae82c160021d50811431d0ca0100c75410421621640781651f1006a48907f8b805e8026410ac01a8bf0b8a5a90c68113ddcba439044e87b84a449cbfc4a0c88af4c94ca003c580be6a5d442410076520054990c68107412312414b8614a4c6c12bc931ba0b04aea1dae4ec12b62f83212fb2fe003e8b83b6990641641a30b07a9904241cb9da6b044b8b9032e5d601123974ba3b04be8b9000b31342e01b32b11bc2b20f32b600021951812382a90864328048e88c08d02131649f032ae2722741002e82e92ed2f0002b8aecbac9e48f02bc3a48dc02e50b00ad12e2ba2781b62c2bcc3723fb5e810e51088145d8c2811fb2b5754a63b049c07c49bc0975a64b049f442770adeda6319042b95098c6c10b02360b10039c2cc2d3b65942412ae1ee26a0bb2691f31ed00afc3902d42d02e49c82dc3f0842011f61ec00fc824065d698ec11eb0b90875318072eb596c10b5531a60b047b212e94e811e5261004e099c4dcacc0448b09e49e82221688900144a8ac489069321fb5ac127b0701b61280ba9738043ec3e83e451222ae22158025d0c41004c44c84a76a5d92412ab2280b9a85d64b049ec3d5000030840810f7819430a0450764308054590c281))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x723695281333dafe65a04cc3f98c4241135d398ec100be4cd3235d0a81eda7439075d394ec106672a651a045cf69bf96c13ff94c424100bdc7a431311f93a013070889ca5946811322af1792b013317c134135003fb6960132c13c13d2b92d92fb1ff60bdc7f8790ca85944d69d354ec1da75439044d0cd5ca58c6810ba13600d6540042e5952010fed548076a594e41ed53109041d94c601036a5d0e413282e42e32a212b0ba2aaa54d63b042e5d52010ba542804dc800086542041acadcca08b100c82108043e08420100c8524040321c90100f8724049888e0ce89cc9ac6bc5c84c070feda98044986c049dca5906812a20ba9728042e5d4a01da97539040230eda754905ca990681c8da72a0402032e02703622ff365060bac870a04bb81c002b30a91b0da96549042b03fb20a012222691a982c961a048cc2c499372590e4117f1a00165c21e060ab82902a07fc6988c49888cc01771790ad17a22600020840010082102040260404120029c404100a8101061da842c100ba70404032a008182ca80a0470782ae0f023e3302ed33306028e2cc345b45bc28c5c07f00dcba109041f80320404100ca10104032081410fec80804032e80c10712a70e9237329 (cond (Nat.blt j 7) 0x100731010401d040c100751010401d440c100761010401d481410b8750804af43e1d42010ba7508050a1d4281528750a04021d490136e1e32ee2643f0329087210804e98f94c8003b698410cdac021d510126b3fe2f72623b60e62ba0b00ba0b51ba2641bb0b63370b70b80b900cfc01d0c0c114deccacea8ea4b9cee843b67c880ccbaa5d0e413ac3e51fe00fea65044d000f41fb0ab0ad0b52f023d00db08f853a41b40781b50754308042150c20132fa75d64b048848e42842b42b801a226a0ad729431a041dc5d0994eb41c47bcde87b8f06840000721000401c840810b900841010402144041008610104021c40410084205042ea102010085205042ea14201008760304021c81410760f832f3a016e0fa0f93323331a83b532836c24cb0433a22c1a036133d1722ee0660641741e236d17e1e184ba93a05ada9e63b0403621a42f23710f837000eda6504e803e0032e088100c8213060ae986811b2001c01c4032109010710732e56ccf05f8bb06f4dacda8dee54a986c136bc8d952a072365ca8100ed95504ba502e62e720ee7b5d50e41c8d542a07235d4a81d54e63b045e0ed0ac8da75a0769ff9ac1006a4da4bf7d95042411ab542a61b043b769fd96c1 0x12bc010c0cd2e36a5e811403b33753a1876a43b046cc02290819cae0cbcae41c91c4bb51b8bad2e4ae89852c12cc000c542407176a4a81c5db82a064a90c68100a9213046b372e88641876ba2b041d884201260ae9068100a4103045ea1dae86c110aad2c801d90401417610a04fe8aad18d180018ae4a94af074b0206b717658a8124ba0013200842130438c0321d101874a63b04ad0a80adf72e8c6414aa962a31b0469b23658a81759641a04b8002262ee475eda9619076a7b5ac1874963b04784fc0bd210a582c137b741960b04021d09810b87418046f8fa0885d658c6810713bd4771f107b2260ba940804b84025040414330fcb858047c90b9caea46810c5210807175d0a81c5db72a06dd358ec10cb7428072dff9ac1cbfed7a042e82ec0005210004014840814c018c404100641030401944041006510304bd001d9410122d527650a0401d945012f25d80076100042e9d060164c990a0d842e9c420164ce0029c84412eb1c33220b000a9643043d09ec3d43a000feda2804f803ac7c28b5946810b52791f000ed655042ec3a8dac5d83ac3b03b4037d0f95038d0c43b4fa43a07b4bb49dc7b83a4da83a83ac3b0000621000661d84241987620905c)) (cond (Nat.blt j 9) 0x1014c87c36a1d864118cf95942d92bd2b002538d4c003b6a58100da971076a1d8e41da8743904ac8ce42d95804a52e9287b65c42412e8842971b06a1358ec137a03b6a1da410b72ef52f532387802c0021485810082104045c0784032148410ae87a432a04021c80c1008742104cf82b0cfc8a44e001d9098112d32a3610ac87ba42a04321c420107e4ef5330abfea4209048bc29365ba92c1879641a040009821104a327a97521904c9c3808a1390895383b64c42414becbad93b052e8c994953f14893fc04f2dc8761904cf93a92a4d88f98d808d82f08ad2d4be08c0bf8025d48811b495ba64a0432e54a0143100214842010ac0085210061650ca81066c5da82a052dc02a084c13a206906a06b18ad0cd5384ca9280ce4c0b34b247f476942a61b0428317650a810f1d94e63b051fb1765ca81327291c50f0f16313c01958025d95c108f1460ad003fb596013bf00d96520402e165906814a44a746b46d0924782ed2ea2fe4f53211f200bf0baa165d0a814b70680bbed97639052d11ad0c87c09eb17699281b84d63b051bd646582ba71a071769d281eda7109040a96420904c93aa590e41c5d642a05b4a5d64ea3b04183fa8c424100025d51415aa5d04241 (cond (Nat.blt j 10) 0x4015040c10875108051d021d50201543fb656010fed978055d403fb648100da98005393661d8641d9876390766108241d9874390403f6a5410a33f613f00feda604dac6c15e4db13a0723bda9754904cb5456100b9754044a93ec2e5502013f0362954d63b06617592c1564009894910a098765d04241975d64b043e1d06013ea4ae001a55ecd9cfa15d0ef539cfb11e9622653157e23c36107000dba7004d852f474ff42312c1653e85641b0b75d64b053e8da03f2dd6010b8742804fff72dd0e414ed0ab13485b742a04022a00da9730403aa5d410b97418054b802e5d10175b974a045bfa9d042414e60b943280402e9d58106532c0ba540804196a5358ec12213be0ba9418054b4193b65042413eb4b5cb8d94b0449400630f943b3315714fe00fda65055cc700a9613053c83f45bc400c9821047fc3248420136b076071006d46bf236a5281180dcba619053d42e99020100641010404f40751acc8d942a04df51d0600cb85204d8c343a3bcfd64109046ec88088404fb0085424046a41ac6ad4fc694c8c6986b46a06b86b06d40107ce1650c68107a0704e14ac1b34e31ac00fd14dd4e558032144201192dceee5d0c4241759210a0420e353b53e0aa0a7 0x16640c8540804cd151d8ca8132e0c310c82012451c0532760b0465fb625031365ce81c4da63a06a5cc8641632a10b0551cc8281018f466275f2ed976190465f40c97328046004e0fd11d58858c974fd60db880074313041d17ad8e4150c82015f4622ed973190440e85bc4f3327610a057ce165cca81001a01952944e57c4038210c420162f36362d008542204215082012755aeeda74190612e9ce815b0eda73190509cc4281010f25d29cec15b3a97421906a5d0c641423007542304150c42013e90d97528053cd881888462a3bf460076310807b658c641010c58a05fd90a8c6c100a7313065928c6c1527310a0616590a810c85208040004210004010840810c04f04b213e47b47c4a15f45e93715f100d9d3004310004010c40814ee4e85fc437651a0429c6fc90bf616a86007654004e0096545056917c848169d38d6a89295954b55c51832e3592c10a016c5b85761650e986c14610f55ad00f3be5e20f87548054c4b4295b54ee4f35a657319d0e986c156c56a4f35663bf015c09ed4e8e801854e16b8e876dd0c241743961b0610e586c14fa00b9746054ed48c1a8cfd0d36a50c64152c173431579543761b051e49b034f34eb005e801504041)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x11e45216ad531760b05af56a096776e00854108052f151d8c6814713f73f44bc3280c95428043a550a01327c95d63b0403b655c132c829531a04c88da0c8000d88d8fc7c5d298c6816794b757801ad4d4693ef6b867366000d643505ae80150c1015a86750054100047805d45cc700a7435058c8325d0a015e51eac97d63b058f46860a5cc6816aa731a60b0401eb5232f866f2ff66b1bc2601bb01ad88b14ad7dd8c0321042016aa0063103050f49eb2eb58ec13ba6ab6ae678663676666ea64219058a478d8ad8c828212e8c6816271c7940369cd41018cc28929426af192e42b089c06704b900da6350421d04201eda3109049019ddaa88a52d1aad9fc8882959f02a46a00690f8029d8cc1876a93b046dd28cedd9d19d91f52d07fd9f64c68c2c10a3854931b0431504201669077974a31b05a8d49d042816a30a207d0a1001c8025d91c14a909741080418403261c4166d67e1f44f35f8341d0310c42012a61508641674854973b05753d0cc1ab426310a058fc3001c41c98a431508201427630a0419e58e842c1873ba1b04cf0037b1d9a8850029d84c11e23a3343fcce843ccd4844a000190c4c15029261d8c6410f60fc3c29a6150c6413c6f832e15201 0x14c4b29d4c8641849732a04214c820112a01af4210c82016606ba63e6656b8ed7531905b857c14c9842c101af0295000874220402a5d1c1425310a05ad4416416beda65190479daeda81509842c10048c250c42016b31e44ff753a61b0652994e81849753a07b594c641c97d65b040009743305ad5ac8ab9295aa058d9ed9f1aa83ec21d0820133f429310a07b6a4c641004d801d50dc106046b67a57e46c975421905e44d0bc09585ab0490aa12b84f448406f76f909c85bf92aca9caa59d1ca802a61d0864157d67227ea964219046b4a91a846cc99c54aa759632a05c843a83f3176e1281843ba1b059fcfac3840a963219042a801d8c8015e3019f5c801949dc3e93d800f70963108052cc1e11fd6a1bc9d64c42816f400a9313053e09d00214bdba0627f47200a9635051ed3c1bb9bc436fa5246fb2720f70f5759642a040742931b058e01c93cd49006eb0630096437049d11e1bd5bc18fda95aa0052a4ff6755bc069475271468749631a058f54e11f05981858cdbb49e9aada9c9f09f452a074ba93a05d2e8c68100da93504198027d27e337338019edb911c5af51bd9bc05364a16e16e406d004310104010c40c1063741b13d01b43d47d166b4) (cond (Nat.blt j 14) 0x153f7b4c4d963a04018c804136d6f77a8eda620905db1be5ecdce85b03f2e12015387a885ba62a04d2b5628c4d752a0454ed75ba63a0432dd52013623633fcd75e63b040531960b04b0ba9538054d8000642110661d886410a157773747b3a36ea77b1bb6eb1226ed7a72a65625e376f6a81604c00c840010e235ca41f43c4707c0fe72d52c77c520749653a0550a582c16f552feda9539054bd0a54c681e6531090406f40ec0d9742805cadabd7b9aa1ac54e54d4357b4b4da6e53b052d1ba5590fcd084fd000e352c0ea0dd2e98e8172532f6bb0b44273ed01dc93ec3a8fa43a4fa9098fb006e26e11d2bd4a43b5ccdc81bddba9bd9be5bb97a54d116f86fa0ec21bec5b80210844100d653505dbd2d839d2e03994ca982c10e462c0c97548052c801734aa06a6e95e452f75af7b65946410602c81640fe849653a0452256f90ba6508061ee98e817336f232c087310805bbc6c0f352b04c18944c973801fb6eb6ec6ed6ee0c84208059061792b188d2b94c00136005431107721cc641107f47dc680691ba5bac03b1eda751905b8c6a54ec06b30ba653805ca7995086416e029b9c5fd0e1d46816e46fe13b65d46414a05f92c48021cc820112312500365d5201 (cond (Nat.blt j 15) 0x41b3b69886411acc84d63b05091fc5ef86aa0ca586c1932a61b071364ca81331504c1d52986c1532761b061254ca81009531304d060a060fc875804182500fcb84047a43214c6015ae547210a04547b7b517c3950c07cc4267b434647ad97e63b0490ed21cca982c185ba73a040214c9017e032c621466017ed1b83f21520146c01f9c1d5ef4ca51ad7f918d1b313654a81472d95e63b0407f676654021cc9813fb7a9c4d972a0450703245bc849752a054edca54f01fc2e57a91d0c5d942814741b65f94ec101fcd7a57ac2aa125946810b2c4da73a045a6125cc6811660a453572353607900025d0d41009742505066e65fb4aa372e98a415f15e257172a2a100a9623061d298ac15705e2732960b0615258ac1754962b045ad812406c7337e4ed6321905cd5ddb21f58ec11a70630087324054a8f9c025c84c1eda92190616ea4a8184ba92a04bb58660569690dcffdd75ba93a04df5b018d9dc45825d28cac1a97310905efdee72e8c8241eda321904321cc6017bfa9754290578d3a44ed3a05f139ea58c824187b963a0406361c47b87657bb7b2754932b0559bb64c86410e12b91775be014b558b698c8641849632a0405351790ba6308042e98c601737 0x4a87aa5cc64130583135cca8117200d9742041876060e57bc3fb5d201767179d7e653a045ac03a995c117cfea5109041d944201009b45bcc9d946811630b310183216b4681692ec00cf59e25ce986c167916c0b0732a61b045802c005ed7206317eb061f1fb8182f0bb26162e42b13913600973130468216ea4e81085310805d4e586c1739532961b07994c86410f962e0002a58dc10e6061e8187d201874061d4abc2237148edbe06958a4027d546310a05a808e0ff17932a31b0402335b12371a1ea63219041879061908d48ed51cc428123923c56776222c018d018612775ae003cc285fb1b9d8c81872c4da93a041874061ddc67327721d8a416316b2060f8fa3b65886415aa060e87bc3e1d0a51f187ba62a048b51b8390c378075061b01dbb65d4e410875308056bc0194c0c14e700a65340539400c875380418620618c9f6a5950a4137c0c8a1407f1c785d52e8ec100e859b41b19f8fa64ca8c2c1972a31b061524cac170888057cea631090418611b9fa63109058c6842c1b87da6b04182c061850bd4c018650db85480418c7f1072259fe83f6dd601972ba1b0616e58e81db9fa6b0436e5d201016e47f4183a0a40a847417a1f5006321304018c8541))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x10097534042333062d8407106a65a13c2e76dd2e513e0f507227e001870074310805dc01880330263003e418fb063f5fc03e86e0ee9aa0ed258a986c107e32b0ae32d2e142d859632a0418e013606493f98c86414b406a064990c10bd0b818e2000261cc4109731080401cc84411018e92e20da6328042cc18f47e844aa9e8897e3340190c54132623900036a584100eda63054d3f69886410a70dbac18ab0076546057b93d818ee060f9fccacc183f3f93210629069981c91622c4b019038c9b00007654204b77f006432005de44a4019085c1eda64290418fc060e8bf0187f1f022f6930c42108040150c90112300843240612e98a8100c432404aa42e1042012af062c552b5063902f418a700e81dd0a88029d90c176e00643170502c71ae2b32856abc97d64b0401d0c481ed6431904072c007431704abc021ea5e974a62b0401d085c11bf2ac0bc0b2084210804a0b2009ec18a00f23e82af1c025d0dc100974300401d0c801007421504a980070062c9e942ac18757a054b904d42d4150842012750ec00ee83b85b051b66640a90aa105f420b3061f5336d016061c85f5acca9a54e986c1060fc02a33de9cda81870061e807fb3418792c8909e65ce946c1 (cond (Nat.blt j 18) 0x10ba9528054a58c68147d00dfc1987c02f430b60a50a60a70a91a1010063adfbc9fccb81a07c486f410183d7b3063f81870061953e82b01b4df8ebc7bcdccd9c1d084201065d1d258ca810ee1a7001967065a066fd009643004a9419740a136f075067064a42e0800d9647049bc18b7093d5bb0eacd062b8196f3a300196b064b8196e3a3065e108c00f10f875a941963062d5994a0676e2759432a071f6a5281065a002a50c41ed9431907aa50c641065a1996e1f652c1064b41831065b3fa98c64106188620928da0b26a3ccb18d807b77220658819655dd903c0bc4193b064f55062b58f41d0c8201060a9e87ba94a04196d060b8cb50124065a0ddcba41904182c060f8beea590c641ea64319061ee59281c7d964a076e7a9ac133fc7db94a044365363527430a04bc190e842c162a011897943ba1b04bf98a00973a41b0650e906c133c43e33e019b003699141334eda4319051f4033e33b6a50764108046ac1e01c41801841902cc02b16af0a6310804018c84411aa34bc837200638021d50e015988d4ac1923363061cc18282e8061d10b9dac18f7060c0cd818b91bb501b5c785dc1805841d43e0a8405c77f476a063d818277fc0ba4c02990d41062661 0x10b8751805bd8183956b0019bd0cb86580419e6067a018a30669c5f46c019b20678419e94e356e4e50dffc807e3e40ba3e03343a228281ab019a20a1066a54813a7653a8ec10019735362bd53c0764208054e93e2192e8ec1c8fed6a0432190a0101fe365ba8ec13bc3b832c4f800ea96504197900efcef1c9828c8b43e81803cc38838c3903984f80333731241823066b819b10cef8eec01d90dc10a122b0f8783c43803843883904f00063dc1875556b81b5d3ad0658dddc1867293845061e1fb9fe018ab2fa5dfc9d84ede1e590a817624b55ab63c066a5ca98c68176e668eda753904017f0668418761a023e460060d1cb92dc182f085d419a60a94b201cf17ecbd5ff818e5060a92c54f12cd2dd2e00064801824385f4183c7e6065fc4fc19a046c759630a054d5d2ac007653205ccd58d82bc0b4965a63b0419aa0b76fa07d48193f4b80ee4e0063b82dd0ca0106584d06494192e7ffcb7d64b054db17610a810819a00658c19a31784af066b52c1c992c57d001bb6ff75ba92a05f3fc06684ed72ffb6281cbfda8a0418beda9fe6b0761398ec15ee0018657bb064981878061b5ef880639001d0c90157a7e424025d50412e5ed6421907b6a5524172a3a0)) (cond (Nat.blt j 20) 0x402dd9101b8fed6a072a7b5ac1282e190a010fca988043fb2d6013a2cafed6a06d7299281003fb2e201068981a2908196e0620e810042f4ef3a3141929cb7ed6b072e7b5ac17ab45d2e58a8101a7b336c974d63b04d473065dd29819b64a96a7472065d0014c40c17ad2a1a95d63b04016513e12f984d63b042065890cc1965064809b8600ee48bc8c018767760018eb185884ec8b44b02ea152010c9ac19620b8753804193e77d3b93b677022d772014ca12e58a8122b7ab2610113ff4bf37338dade9c19b13607a65aa065d72e7592c1065e83f2dd201060e51e419664e047c065aaa365d281064c41966a97d63b0418fd425ed94219042e5cca010b97308055fae17652c1ed73209056f419a24b7a54d73b059c90b8025d4541dcb7519059cd1c019e5674001932065b819772e24646662ff064c76a58c24177c5771419ab06f328329065e95098c2c166766866966a66b66c00192d06b5e4a87d64b04f881b0cbc19783ec5c2e590a01775061ed3a9781de019be663679678ea975390404b0429065ec1b88fd11657e04019296b90675e06ba06f0c19e10818bd062a818ab066dc18fb6be061bc1e14b019bc4ea4e801cd044b65350019bc064a1cd01831769 (cond (Nat.blt j 21) 0x1dcba869043eea62010ba9808042ea606010ba9828042ea60e010ba9848042ea6160100ba9820772e9da410ba87580772a1da410feca88042ddbd03fb69a01067f81a6b729067a0182e17d4ef00dba80041a6653ada87629054f418fb068e8182d5e9065c038baa588641066a018b5da8643905d473da96319042186e46c81d4a9068caf01a2b07906588a981edfacb8c19ba07a7f62627e90019b816a00a8745042b04c36a10c6411a9066b5fb402e19101069dc1819014d962c18ea066dd20f4da965190454eb097ecaf500019b347e7ee066a41a6b7b64374690fea858052950d7aa1cc641066e044370019be0638819ba0f62e6066dca27ca87d63b043066bc19ac0b8732805fc50d10c805f42b6062e45067e8cb1fc0cb819ab063f29d758ec10019e8067c52f8cf369d0c6417f2663066a91810d09d818bc2b384b963a05fb372e59641dcb96190419f12bd32c0065323046f418f50019a7da7421904b062c019b2067c436e5da9751904196b47d0658c0068d51e10b90b10ca12e5ce811a7001928064edec91f5efc19ae1c02b4751ed1f019f0690065fc3ee1d60100b875205ee12bf66150e410b5432804343c4fc3b04ae4b65d086417ac066a000ac06c 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000027c100000af0400002fc100000cf040261d8c10087650043fb706010fedc28043fb712010fedc58043fb71e010fedc88043fb726010fedca8043fb72e0100fedc404000013c104321080402a61981dcba9690402a5d841)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x550a586c175ba94a0421d50a01003fb2e2010e30ecb848072e758ec10a8fd631090772a48641ecafd6b043b2a6201002e1d52010b87428052554032dfb5ac1cbeda7a041d69d358ec10210a586c1da6421904021509814216e99281008742604032e14810872108043fb216014400c8752804321d52010a6754962b0421484201054210805d0a586c10c87428061d2e8ec187ba64a0772e8c641fedba390590a8c6c1076859642a076e590e4101a06b7c18400765308041d94c60147fb54c241a96da5b072ebb56c1da53109065ae94e8103698c424174ba63a0612e98e8175ba63a0586421d4ca01532961b042ea54e01b7d953a046f65321905d2594e81fda965907fb659641113156187036a7d96c163b2ff6ac14321fb5ac14bb58c4241974d63b040063fecba6907fb584241fed6309065cb586c1a92d61b05d2ea4a8184ba92a043b6dd20100cb84206dd758ec10fec8480421d4c601c8eda7a0723b65e81531960b07d94c4241a7d953a07b67d96c1036e584241961ba0b043b6e6201fedba090400cb8758042e1d4a01cbda98a05d4a586c1da9610904026e5f596c10ecb98807fb594241cbaed6b0400b9742804025d0881dcb97690432e50a01 0x402990141cb9da6b0402984041dcba10907fb6842417421d0ca0108742080449dd0e586c1c87da6b04150c42010843108043b721201754963b06132e4e8184c963a042fc2f5094c42810cb95480614e586c1753961b0654ee86c100875360421d4c20112e84c953a0421cc4201c9da65a04025cc4c1a65321906e4f686c112d16cc96da5b07fb6e9641eda530905d2e94e8100021d5101874963b0431d0ca0107431080610ee86c1fa643190650ee86c1fa94319043210ca0106e06d0dc875807b67e9ac1c8d964a04087c964a061f2d9281c96da3b0592e8c681feda319040feda96904036ea40100da96507f6a58e41a96d43b0429c3d52282f01d90ca01da87649061dae92c10eda8280772e90e41cbaed4b060a90c681ed43109040829641a0432590a01a64d31b0725bb4ec1fed31090400feca88043fb26201241f081cb85ca94a04b0003b2610100eca8407b23f5ac1c94ed3b072a7b5ac10fecb5806d72a5281b5c942a076a508641021f2e528112275cb94a043b21d601942da1b07b3ea6281c7ed94a043fb1d6010002990d410da6328040190c881001f9e0ba6328040190c801002bc2aea57586c1a94d63b06dd358ec10ba9548043b6dd601) (cond (Nat.blt j 3) 0x10e875280432dd4a010e3005310205700975130482212611bd1f0da643190698f506c11269876409061dbb52c1006410007fb504241005b42802ea54a01072002b43a1d2ea4e810ae0730043104042a81cf6a4c86410af004320004029d054106a16d16b0b01690b20b300da955042d078b694c82410b60be0b8dcba519046e2e4f546c100a751107fb54424108751080400ed224cbda97a0488432e10a010cb7428041882dc2e21eea528117d0097543042e00150c8011b5009753304f06c0731a012f63a310a040298c1410e20720730741002590c010096437042b800c94328040250c8814144861f1fedba490439438c2c190ee86c1edbfa6b07276d928102e5768ec10a03d00018daeda6109042990ca011701b4fed64390650a986c1943a61b0560094320042e50ca01759432a0478b2e7592c1087520806e57592c10cb93280432e54a013d4a4c428101a6c585cc8da97a05d78010c408179f0610874108043f818418c19019819c5d01a45d41ac1a212e54e8115edcb9659072e7596c1176d6532190401bb698c64100eda65045ac5f7fb6e9a41b93d61b046bc000dba6305f74ba61a04180029840c116c2418418018c6ac190188000a964007fb699241 (cond (Nat.blt j 4) 0x4000ba93204400913027a2ac131b92d61b04afc01ad1ae1c32cac49130fda931904aa4a8ca90ac802ad2762ab2e82a8000372e441135fedb96907698c8641181b888ae7298e81849310a04a8ff58c86410cb8408041c4a947f08808848880111b8da97a043a842cc932a61b04017e203b6e12012a21f800dcb80041affb2e5a41279fed631904a8721f58ec12a213ca73d61b04084ba93a0612e4ca8107f007f48ac2e9d0a010a700edba5043b6a62012a31730660eedcb9649042590ca010c4884f49884904947c048449d51e70a51e512a1e312dda95319048f03a83b43b000fe13d13a065843961b041ac2941982e10ca01dcb9549048e04a019c2e544201402e4c42012b72e50e4106000ba946041f82e90ca0127a0eb8758077290c641cb8d64b06e32a5281b8eca4a042b05f000af0a10b00b1b9ca64a042ea4ca012730a94372a4c641dcb876904a1bb1b51ba0372e4c6411b5009731105d64c42810094313048d43e42e1d42010c87508043a1d42010a4cb9ed6b061fb59281dcb8739061f2992810a21a9fd64319042946b541aedca951904026800cb98404032e5d0123f061442ec3e83dc18950dd86c1169da94319040150c8810760781f507c07a 0x11f6749632a0402f61fa705f0299e07653280422af0602b02242eb12a2ed0b72ef3392f103f698c6410badca6319044f8cd9d658ca812ed1b013885ca64a044ec98661d9064113d13f3549904281a65d43b042e994a01005181a082401d90d0126023d0003b61841276e58c641b96d43b04218c4201006431307fb50c64186e643a0403b591c100258c42010b2cbad63b0403698cc140af7725d52411e0da9754904584032e5d8106a0ba971804bcc5825d758ec1b95d63b045e44409c61ee98e812711e52ac0eb2ae078fed931904abcbe4cacac4030ca984281529610a05d65842811700cb750805d6e8ca810079c6ad9fed651906a5f596c1a9d653a04cc82ea5d201643b46a4b91e00a961304b8b72e98641021dae4ec100b9635045981d8c42010fa13200632110402a50d4194ba93a061eea4e81da962190448c5f03ccbbc32dd0201121749610a05d2588281fda961907fb6586412be3c6ec210c820117b00c87440765d0c641437651a04bb36a5946412712b485cb94a06172e4e81532610b042150ca01085310804aaa5d50c641db753190432dd5201005c418cafdcdb876190442e12b0974d62b07fb5882410099c321cca0116b327610a04150c8201))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10cb9648044c8db64a07236992812362e3003b72160100edc84043b61d601188cbfb6d86412be00b9613061f69928127b07127d973b61b0428c000dcb63061f6d928185cb64a049d84a41b04901d84acb965ba1b044b01f9d4ee86c13b63b112601e2c9a325f69ac1b97da6b040325d4813f10edc75807fb6e8641220876ba1b04b8c4acb841808825cee86c127e062008743404aa4dd31f6d92812ab1fe0098ffb699641239feda619048848882e98420100a7613043832eb592c1236859610a045b8f9032e1420143a651a06e5f592c10b772e7594e81743a61b043c1d37b0f178695d4e986c17c02ac00da96304ab0036a4cc10bf00d98610432e58a0107107d6c2ea5d6010cb9758076a5d864100da97507f6a5da41da97649043c0de4a98ad80190c5c117f20efb25fb5ac197ba64a04325cca010c97438076a5cc6410074313040120fed641906a5f58ec1a97d64b06165cca8109743280432e14a010b2da74319041ea16e9d28107b0b50b40054313045a0cfb69d4c6410ba754804008bfc2a86f8694598060d94ea8bc4b087541804b8c8e02cc0150c4411fb0a90065103042a45f36e5d46410cb974804ce82ab6994c6413340ba654804cc9509842c10bf 0x11f3849320a0401c4ad524c828128cb4cdb953190421cc82012aa0087534040291ff6e4c864100db93304036e58c106113412300d98360438848c32e5ca016ffb60c6410097321041e820b11f60fb3f81b412a1651e100d9d5447d566c00a81f30a93352a8975ba1b042b86c802e1d141541ccbccbd83a46c21cee86c100cd43610ca0117b008432405da10ca812f30842108041d8842010b11eb07a3c446d2befedb769042980372dcc10a4079065006c84884b862a308ae828c2846fca905903c88bc4bcbac4e4ba4ab8c94ab09c402bd1c36984201077b9da63a04fbc60ef200361d101280dcba64904af4dec1fae1f69ac10720edb8580403b6e1010e90cb973804188401b0a76a5a90ca81331335333036e5886410f412000a631104c9c5b9da64a05f3b42782b916c1f316716e2efdb9651904dfcadcfe9216a549632a04fd0b889849b8028ad801d0c9012f10075423048f4fc48f89ac9e4025948010c9cc42751fd3271250e8224b96d41b043a089401eb1cb9cd88ac0ec8b0e4009c09c89994a50c2812ae643a10b0402ea009743104abb6e50c641b96da1b050f0aa402590801642a10b058ca842c12a80b401923868bf0590be81e6a590c641238) (cond (Nat.blt j 8) 0x44ed2ccf80de8a982f944b01630bf22816200dca63045fa96319054edfa98a061f6e5a8112701f3aa46a4a50d87548048e4e97fb61da413a70ed8548053d0ea613298e8184ba53a07fb694e413b4849653a048b92e65d6e8ec11281a422f3a537c1a83d032f85db63a04000976570458858e125d4e810cb965804d4f74f81294a136827412a876ba3b065d2e8ec112f2321f412e963ba1b04488f00c97540571656151d842815049990c9540804361502013a1600361d5010b8fa63219058cae82c132087db63a0400fadb97619076e5d8e41db974390489479c2e9cca011a3854963b0461e14f21e073a610a048eae5358ec1153d4e429730a041d8b42724db45906bc4990a54c681003ec3e88fc4b929cf90ab97d63b065ee98e8123422812f849632a04325d52010c97428041bd509d86c1427610a0421508201004aa125cca811272bb22c47117d00010c8581077438751a040210c4c1d984319048d610e4c6c10064315045bc6a8019084419876319046a460f70f80c2ec8b07c89d43e83e51d002a5d1411ea3b01281231220fd1210ff001d8c8201082f52ace0ba1c7d07e11940369147dc603725d46411712879849c6f021d502011129c2e4d9a4cae86c1 (cond (Nat.blt j 9) 0x4e9c59401eafeda639050807a0aa802a58cc10a631080402a594c14333220b11272722be549610a042e8c42015674354773b43e1011e8ffb2df69ac11671621b816332716900a9617040298844122ffeda43907fb6886411a758a9001d94d010af876da3b076e594e410065313054a80368c9c100a931104cdc9c84854962b04900875460404e25203a375ba64a06e57692c152564a310a04ef5d6590a81529640a04ee004f83ff0f03f6546310a059749652a047f8ff994a8c6c1b95d32b0425484201004d88b10f10b0fdae5368ec10e94b54f00e8754804a915fcfc0fccfd853ebfecba19072eb546c116546f1f81353ec3f658e8996d4b44d325bb56c178dac02cafc91f636f3ea3f34c7d50a58c28117513f543b5952015243e6d653209058ee8428152774b653a06132d8e8112ccb6ed5b056363004ed8cb686c13bf007632a51b044e3fb6946413bc3f43f3062549310a050a4c428126d3e63bc228749532a04007d1e612333f3ba3e4b74da3b04f890a584281224b9da65a0458ff6e5864112cb96d51b050a54c2814f0e8fdb7a04ec594e842c153d632a043fa10a014f184ed53a043dccbc1d944201021f2e5a81592b6a5950e41007654204052952a 0x113526426314680613d1d0f480180043202041d9082011989c8e56c51e0e906884c8984980324c820117cc9da63a044e18cae86c1437c9db63a0401a54c5f8024c8101759320a046d0db4024c40013bb1e40ba910804a2a61a53e31a72f117e17f00765320509a5d4c864107b0053202050f0025d48c10cbe41b41e84961dbb4ec159689807b71907f57d5a4005acad05b91f85c85d9288b910b829cdb5762400eda35056c61fb69a8133f036e5d4e4127b1753f517427a327651a0400eafedb939045d15fa1da4cac11a41b506706036e20ba76a5d4641da9753907f6a5d641238da9763904fb45b56c8ca4bac9c91f53bc499ce99468123fdcba659044cc01220097435076a5d0e410cb971804eac02e5cd813372e98e4132d1fe7482e30610ef06306456dcbaed3b04197fb4c864137a2b5142e5d524cac1067da65439055914e09dc1a5498c4281420014911e41a4027926da63d51b051e11883258ca012675a152143b4be46426626526457c2e90710ae3bb00c351814ecbc055752a757357457646b5ac5ad2eb371b73d51b055e8bf4b9d5fc2b16b8ee723aa5e81a96ed5b0402b15e22b02a632b849610a04aec9e8c882e9d02012b984ba32a05d2e8ca81)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x154cb93a07176e4e810edc54804008f80eb07e14a418d49d4a149188c03be0670ca8c361cca0117b3a32c017b87db93a0402e591c13b94ff52227c52452100181a329610a04dd402a58541375415a8aa03c88e0aa4fe08ec95214ff4fc0c87538040321d50107d0c8532804443ea4c86411fb6fea6c14f24f33e753426b4f8169003981a032e58e012323bb014d53d89b08d0ca89a194f026b00a9103064ca842c100a643705cca442c15f60cb7328053b2df698e8146263e00036a58412a33733e73e846236e372da9631904da802a58dc136b2b0329620a058b51b539824eb3742ed4682ee2ef42c36301880ee11a8df8021d08813a237c17f33e00a97370403a1074320804db06e01b84d9d32e4e814e8a96321904ba1094ea079431d042014e44e533b5e03bd4e14a6278974a61b0401652a716700b9735049ac5ccce8025cc881009632204ddce8cde0d921525cec11620cb85480492a16ea4e812ce9ccc8000b983604dd402ea0c811e300984310402a10c4152952752517d4b54f0126289f04ec4e496321b526116916a1ae859320a054c9d86c132f1a637d26e085320804de212e9ce8185ba63a04ca18e5cca986c13a10973208045b0023c5b447b3a71a5 0x185b932a056bcac4321482015ab2630c3ad2812956816ec8e25d298ec126472930057f257fd4dd4e54ed4d52f12e19a198c03343334783683650b25ed43734db8dc96ad1bd6a21ee58e813e64b6dcb961907698c82413a800ecb8404ccd51d8ca810ec8508043578008543605380e9800e047547a5755b022d12c23a6ff427310a0400763ea32946e4e833b00a9735050b02e5cca01003990acfdd315a0d284fa898c2b90d88a02d823e83260e146b0bf3380be00c9d0f02f42d82f806ee1dbc138ccd802a58d411f922520026c47f63300b9734043e4025cc8c127b267547320a0476e900b875405bab72e10e410b8540804f9c2e108201165842931b059940474143f402ea598100cba63044c4298c820143242947a62a62500bd8ea4bd50950e88c83c405ab5366e06be349e44cc032dd501190b212e58e8107a22f006320204ed478c2e58820123a6600e8962a31b049a802e70e50612e80b9320805f1e354ba93a0432d5020101aec032ea5c14746b300b8763041e8eb13c8032e4c813ad4be00c943504eb402e50d4100ca946061dae52c10ca4328055f0be0019040c135aa0ae93e50948f4aecb88b848f8ad872f20c97538041b01e01b4f90f94314c8201) (cond (Nat.blt j 13) 0x1b5da63a0400b113b099bd9b516158060372e9064166f963a41b061da90ec147503724c86415a40ffb94c93b043fc3a8cc9999c005813e83a5995d0a9133248cb93219043f04891b83f57b97bd1c01f5ad03b6d960132f4e262f932da1b06d8f686c15d8b2dd364ec1854b63b055c4ad0acc017c24bfc0fa97619061da4c6c1876a31b04de83cd3f58cd791aa8c9919258e842c13c1c8d854b93b048b4ab55a909d8c281009c818c2c8746242246026e5ab1736ec076410804c842b65928c6c154b962a042e590a0125098c42812a600ac0c8c0258c4412360686284f20e800dca33059f8be9e7c400754310615328ec12212a153e2a0011a96ee16e5928133201e07e5e74a83682eb0e236900db97707ea5cc6414710d9732804006314073406d73616637c430260451b83a41bc2e14820106326b859432a04e8d6c8e913d8ea8a8c04e2293919e019d786164c428100953130551cc428143e0ba54080454251672e706c06d00eba630508c5ec5f15891f939803b699c16704d2999d55474395298ca8158036033f4a413b42534042287b932a0508da84b3ff1612e106606733f3fe963a61b065ca986c153b527610a050f85b4cf9446e33f973a61b0612e5ca81 (cond (Nat.blt j 14) 0x147da965319042e595201012cc1c03dd3bdca5a8002590d4107166d74b963a05a008754205db51b46d616e58e814fe1801d94501522dcb761905c3fc4ff7599917bb53b7a51314f34fa3e2413de596842c1566327650a050805ec5f000c24f036612e1f47b946c66b5e76681f83ff564014883e10e42c958c5c4ff9edc8f45e4517a6633be002ea5ce014bc1d48046b13fc5e662a1774f96682ded9dfc4ad3d199de913c3ea59464116e7b4b73da1b045d98fcee8053d53e7b24254e800dcb77053a056631275e37b272817b7a57b47b77a64f8fed62190404e733d125d97321905ebdc95984d6234e54e47b47a27b1013a139d3a42e594e014eb77675b963a050e771d4c6414ee0ec7548072fb65e81ecfda7a05bf400097545058e58d81f2a5d0c6414be0ecb85805cb4ec434ec5f8c87d96b052e12e5dd9ea1cb804e7876b91b04db7fb6e464100fd42e5d520100b9752042e5d4a0100b9754042e5d4e01dca97690402e9d58100b7650046a1bc82e12d42e54ca010735370f50726735fe33c1fb3615210b96108043a432d4ca0141990cc8ccd894cd0cd480b9632805af5aeaa590864187b964a052a5880df9be819d52e58e8156354ec04a57e83b6d5201375 0x42d50820113401890788288025d8dc11a62300f77647626055edda96439048980259050156c4b72dd8e4101290b8d0a50a84d0314990f84010840013bd1293c06e8007543305c8c01801d905010ff1200b92d7f1fbc1b8ee448a1d2e4ec109eac1a400b21c5c1e9ceb0185d0a442c1668010dd8428157e0043100043fc53b34267e9854ba3b05f983754ba3b045a9e84e99b3a566300edde8cbc07014ec018c41012b85383660065303057c1f8cb5f20fa32d52d35d6e592813b301f88790d8ccc94dc087edb6a042011b8ab55ac7a440609d552e09fc4c3b65346e6601d4be1acc185f00406215c818d65d68c6c1008237537610a04014c40013230c51e16ad6ae43c0e36b974b632a05abc052d2ba3397dede5968c6c100fc83c5be1789901f9c01d94d810065323054a25a994e812c02a595c12eaa953219072e7696c14002ecb7da64a05bbc38caac2e59020101499fcdd24c42815b600a9313053f1bad3f8d963a51b05ee8dfcb85abca78867c0150b6876951b042da1da946c106e42e5315b1dcb9519041bb72e442416764f61ac1aa4f81ad1b15776e52bc194ca442c1532a10b05d2e54e81b7da53a05f9c04a27b0b75da3b05f95d2e4ca8167267b))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x136e6f06b766d095432805ac418636a906295791dd5c957f1c9dca1ca772e50641729722529410a0418ae6bb1f4dca9549047b0183401e85343f060acce818271d98d3f9cd58e8182f097bdda588911f800fa18f40194c5c1fed6539058c95a1cb98f1b8dcb11d65d6986c1953a61b056e5da418657600040076322047c42061e90fc2d9dbc187f5325b701da487660af73d0189435f91ef256dc7fc87603e05ed061e1b946a95d63b041829630627060a19e018230179212e5ce81632061cdcca586c16b01fb43822543906089b858b589372a54e4167406095ffc182400ba5d896bdcfd589f01cd94a96b86d80061b9685ce1d95cd54a16b401217397347360002ea58411304ebdca961905ff818418b3062d0182000b8752040372e141062cdbb53cddf96d96dca12f7345f70b54328057adcc19d18edee58c4ff0d39ee12feca619050521157a42e1cca0187ca63a076a1cc6417bb2c0da8761907721d864121ee001bc23d67d5a42e5d987639076a1d8e41dc87639041826cbed98a05ecc3b2dd601ecfda8a0547aa2e61d08641102dd0ca0173bb7ca94a0598c0dcb74390661d0c6410b7420804190c420113a987643904500021d9141b5c874a042dd90a01 (cond (Nat.blt j 17) 0x512ed3b173c57223a01ecda815c5ea1e9c291ab5ef018a26bf0097317043630975a63b048dd2ddf9c023a6b06a34e800182206091ac4b77f0dee10e025fe62d6af417819f4400d998a818ef7a001ecd69d8ad69807b577943577a098a8d918a018ed77e00da8025d05416aa4e267d675061e59e4025c8441549210a05a899e418aa061bdba8021d4901061d0ccc1879dca9529041879001e86ac8c99cdeec1ddcee58681061c8af4187c061f418f56a001e9d68c29d0ca010ab0074322053c5f902f9f84ea81d0842016a875bb57b0187c6a9063855ddcb9ec5bc1c98025d4541381861060f8698019081c11819266ae0649c19286b0b8c964a05d85cf1b8f7250c6416e8b8ec94a05abbb27f5ac1060a4182100685c90f1d9f1c83ea5d4e41975a64b04fdfe99086417724fdd87fa6b05ce07b03f614a012007e77e819aec05a9178859632a0418fa061d8361d4a016be6fb3f40ed85280450609036716722ff063d1adf6e5d524101ca5bd2176992810bf45ef5d9ddb9dbdec9bfc006481dad9adc9cc899b8023f636063fc591edcb963904032e59417681f673866c0097633056c372d8c641009761304cd949d6f19a94e5a91a9498d9f94a18dc67697a80a2 0x100dcb610724f686c17bf060fd1c019ac060f4183652d6787b500f6751e96a400ba970043cc182b72576f060b9fc82994f4cf9fcd8d9bcc67287f15e35e27fa060bcff819766ff065f6132e4a81749651a040359454106585ba1f7f807b4a90669c1831068673849532a040061cdc883060d94999ca1f2e4e817ad066c1b8dbe41e03a818e60001cc84410756e16e7060a402e1d1c1065cedcf586c1065b01967066b0197573ba61a041965fda61090400c26fb3b05f14fe060b805b57eb27d067060b53f4053c09731080426f85b35b20ba15dedfac197a0cea0ec12d00061a1799794eac193f77a061f023a74b35eb6f05e90659400065107049065fe5ee9968101af019a5746ccaa0025d4d4174b973a047b802a5d5413a0064b818e000965150456ef37c7d9a0e8c6e199ddc9cbbf5944241da651090418b70ca65380418bb03fb69da4119f9dad1695ef0c342b0d85989db4029d0d41b8da73a072eb596c17b53b2f69d2816ba391a8f7ec0002e595011ad06499feaa5fd96c1edaf65b04bc019360cef2df699681679015effb698241532a61b0428002950d41b8da53a05cff2f6952816af951a60b0432d0ca012a343b951a05ef800a247319adc22617ea)) (cond (Nat.blt j 19) 0x12761c18712fe83b961a054ee5868106294320c42017260eb00c873406172dce81061cd7c4063a5ff067c1888197a0608569418e50638c353262406284b982061bc18ad062b819780608818b06260608c04fb664534061c8bfd4a94dd480bed484fb14894901822019800325cc810e8732ba1b04031d0d4100b74350402dd4dc100c974605fdc776b84cb73a04186a061b15325ce81c8db75a04d8cdbf176dce81061bc314c42010018a50619b236dd2817a706289785bcdbc000b9061f04b94e81926087543804192f065812f51c9dcccc61fb71a810cb8328041a419e74b14c18314b65eb4353e8060fc1862381b0557e06a62f0685ec065e4fac19bd061c419be5ef5697befa6510905946e82c17ee0db6538040113ed7a00298c0c1066e372e8c2415e94bc5eb538061a0063e0cb97080418362ba97a310a0418387fc1818a0060ec183c7fd060a81831060c94bc4066d03061941867247567a954219041938060f5ee01833060f0183f061801862065bc1863060980533060f8183b060c98f9394ebdf9539c006198186447506188183b5327e77ba019e87b9aa47060c5cac18340ac5634b1060dd8f00298c5414e206094182c060b4eb14a91bd1b21324ca81 (cond (Nat.blt j 20) 0x419b7062b418ab0dfc01833062a4193077fc8da94a04197066c0018ee064a5699d5298ec136fcbda75a041a760cdf002e5cc8106a06c00de4da1edccf4ddced96bd52e4ca8101f8dac5ac9acc193829ae5af418f60b7310804ce949cc42817b8063c4606998dac18201e4066ac032e1d810c18e637136e7ab7aeb7ca63a0419ae01f8dad4182d008743605ae9ffdae019ac060800dcb853904deccb93815e0cbcdb018e07e106091fac0009873104db801d0c801135da73219061d258ac1da974290439402e5d10100ba7460418737bf5018b8062e55c152e5ce8117c3dfa0dc002e1cd010b85328042e0c4201062f02d4c42011c3b2d5201cbeda8a072faa6281a83d61b06a5fb5ac1067dc0b5ca73a072d758ec1ca7ed6b05df003ef065bc19f985b973a0419eb7383af067e8ebb23b69681067ae94f586c1067bc07a57e87e97a606395cd1ec0192672d149c819e80668323b69281067a290f586c1067b00063b42d18e01a243f40630b67715be3f285b974a0418a27307e401de9d9403b6e541063abfb65da41068832f65d281067f5e0e036c190ee586815ae1c187d5afc8db73a052061f400639c186b625067f14ed89cdc419fa6d8a0fa0da51bc032dd581 0x16206213e83ec624005887064aee5fb5ac106b98183872672706a8019bd72a6235e884c973a042843254ca0106ab5095ba73a0723ae5681460001aa1060a9eac036984c1a63d61b05de05ad4a4198a168065fd615cd0025d50816f5064f0254c420195ba63a0418e6064841ab0001984c8da75a04193306a84193584ca73a041a674a2063f97dc1aad6605ea063fd7cc1abe5725f5010d832150a010d7c52818f97d40060a1bd9bdc1821069c11f616e9ce81069f1ef10cc1a7e0a70a600182b065adec8a06099bd1bd5bd81a6e065ec19ab061d49201964725064a5ecc02e9d101060c45069cc2a029f27b6928100da945041a23062d019a935ede9d7586c1061a9c940069a9bcc1a215e785c974a0418687b4001920381a29062ec1aad01be05bdfd418ff06ab01a28004d1ae018ef13f063e003729cc1069a818b7643d61b0426bf063f1be01a256bd063b81a7d004d72769d2812858418aa7ad43ba61a050e5d4681060c8183f543961b0418e96f9064881a78751a60b06e57586c1063a0ca544281062e006ef16fc97d64b05b94085ca74a072369d28167001ed81a7f2e52e62e72e92eb4600ba532804a064f048da9c18be062f418e77e30629c03590d41))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5d4ee46c1066c4046f33b066b419ab06be4183d060d07946a6543190419273371801b4a975439041a6a06a956dc183a167241894c84e4ad86c46c83b6dce0106afedd7686c11b60648ea594424100180184188584006c9b6a588241da9630905e13e00197072a065f949d5d03b720e010668018314af00cb832041aed100210c8816aa065f4c6ac76e36806bd8e3d8f97d52941976065ddd0ae86c133806ba8006ac45a4580196d4c1974065d60cae86c1c63da1b04806bc8a961a50b057a57c10f1283fb6942412ef4b42be064f61318ca813a52ed6a55af06abb72d84241a97531904bf8197906b881970742b61b04039012f017d5cd8da01a3b301af47e706babea584241961a10b065868c2c1961a40b04186706bb802e5d9410db96580402e5948147206593fb68c241dcba40905bf41ae733a33b375377066e5a890d81a27066dda8c183653c3ad27c379062a96b01968063a50b08b1296a5cc86413ef47762b3233f30002588541832961b040258c5410e90ba8328041c01ae806289ca01ae15c1961065f019620943108057e17857992987ed2b8308183b064b4192c060c97fd7f8192e06af407294f673473006a881831065b419bf06ba1ea5cb01825 0x12af975a62b041b6406dec196f263531a60b048c81aea46c0dc81d0a986c10c8948c806fc46d66f062f41b6522e2280170618019b642b951a043b6d0a01b4d653a06d3694e8106d8088c0066e5c8d6f5dd019e7062dc187b067a850819e01cde5be0196a06cdd22231f54cdd807ec6eb57f1b02d1a65e8842811bb631a10b056f819e01c8d48d81abf067b08dc856900182b0ba97280418391dbc5a8e12e58a8106be5ce18ca882c1066e419bcfeda209046d6e4b686c122f23006ae419e6231b95da2b0558806ed06ad41a7e06afc1ab7064fcdb81af3066d468d8c6942c10678c1d419d88c196fb96da5b05ca54c68106be2994c424100182f06cc81ac196d3b6066cdbcd6b41a6f6f40629cda11f4ee0ffdb9819b40619dba0da419bb064e81b27069ec186b427651a0531f2064d6995086414cd90026400621000401884081987610904018c400100631020661d8c2410603818aa06cc41b2f47e34182606ca4184025840c10610620630658c19189819a8066a45d419c1a1ba568dcb41a20627067f92ddba83b6e0e01061f0fccb88bb17f81ab1332181823111853ada809b52f822ed436069b59c97c8da8192f43a001a6f5bc060fcbd0ca4ef0becbfc19a9) (cond (Nat.blt j 24) 0x10ef068c43c003ea5941069dc19e806a9c1ae1067d81aa542990c42414a3101b3401fa49c01a20068a419eb06de019e906f84590187c6ed7ec067d1288193a06ccd0c6982c1529431a040068a01b657e626d067f49e019e806dd418fc066c019ea06bdddb0193f4aa4b06c1b2a06cc1d06ecdc065dc1ba1010b50bc1ae63bf0001d90c0106998ef4d6a1007543704fdc1a2f2b706cac0259514123500974330418b906cacbc01afe06cb1b841b2206cb4029d0c4106c8d88440c25fe0688419ab3ba001b3d7be265067d49441b6d01cac4062cc19eb7a4018d5b816b40358c4c106a8802a6972a31b0419f9fda3109041a2163177f062b806f806b901aff681b367b723e7b6067bbfb698a415f106d9419b77b90649d7e09109a1288af41b7306094197e6be2265ab006531505b99d2994e8172e063dc1a006c1873063a4197d067841b3b063b019ff00d6535048c4472a6bc06bc07c59ec01084081062e4c067849b1d254c68106884186301ca41af106ae81afb06bcc1a20065ec1862068bc180a001ba5cb9da4b041abe18186d0638c197706398572706bbc1af906bc41979065a81ab5931a60b043b6dca0172b931a040721063a818e90638001fe23a474 (cond (Nat.blt j 25) 0x106ed41be806ecc1beb06fb01bb0101bb6013628533534299941bb210f066b819360649c1bb90658c1be406d969d758ec106f981be906fa81baeb8d953a041bb3001b3706cd419660072e200875260418ef062e4d8c01d4c841859532a0419e24e706cd0193f06cd41bf606cc81b3106cdcaf81b3806cb0cd0006fcc19ad06fb0e06a94906db4b95df01b6b77a06da99f08062cc2a909c18e2260332066b9c8d5f418ff06e80b62006fd402a580c163c06ed01bb006ea418ad181b650087324061ee8ca8187eda3a068cb586c100ad81bad0139cac17d0186a6e60678c9ad8d97c17e5cb1c90006ce01b3c06cf824e6060b57d57cc186906e9c19e226a06b902b8193d72606cd81831064d80062a8284ff818b92372b37b406d9419a5064f019e506de772e982415f606fac1941ba72fe06bf5bf09dc025485c106fbc1a402550801001a3b7a7069dc19e22b82ea13806ba9d8c1bed19de41be8067d41ba806e9019f6a42d61b05be1fde1ee90a81065901b37da4310905ca50c681001b3f06bc8000feda3041aa326a06ee81bb85270a10f50f61f92c1a34069c9e80db41a70066ecac4197d06dc419be29ce89181a2906cf41aec1fe074631a40b07e98c4241 0x41ba6ea9fd6b043f2dd601cbfea8a040068d429019ae067b019af06fdc1a6906dbc1a6f069b400a506ba9806e941ba906eacb1e206de01a6e069b01b6e0ba9428049066a41c3b06df8025d080106e8419e057e0c1b7e068c41a2206db76a4c42410ba0bb011e81b723c193c06ac01b7006db81b6c06894dc03d01bbf11107091006fbc1b78476ecaf65b04a74ca53a04006fa02b4a06fa41b75473feca65904720006ea83c818fe4732af4a02f3637063f01b75070c01b7306898ad819b934adc1b6d2b806dc80065e41b6f30206ea43c418fd47247f2f263606dd01b720689419b82b606db0adc1b71001c3106dd01ba907d63d066dc0321d8c10e347206dabb1ff5ac10ec742805d3298e8106db01b6ddca96590772a50e4106efa16ea5281064b81aa206d881b6006cf8d9b2a7596c10e5d6531090400709419b606ec8206da819fe56b06db0006df439418f12a82e643f001b7b2f37aa0a006de5ea01a6077106d9c1b78061e019ab56923b098acb95bec1a622a70b962506d801bea76106ef4186f06fb0196c06ef80063802dd0d018ef33f730281b732e9181bb0065a01b3f06fa4306da41be206efa5d3586c10c05a8064a81bab001b6743e13fb658241))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x4183406dc818354b200b643505606bf4b070dc36dd0a011c5a83071e86c836e58e01628001c2032b065d13a4d981be106ca8014c40410903cc941aad2bf0189419e13354aaf65421904006fec182a005432404182706bf01c3006fdc19ac071a41c3106bec1c6c06be01abd062b95ecc842e994e012c1c6f62133103f698c2410e10e206a99db97fc187b74db63a0418740db9648040361d8c1071b658ae82c1ed7fa6b043b5d0a01081bf1060801bef7fe06fb9ca81aef06bc8006fc44e52e836e5d20106ec5fdcbd81a6c1392b10db654804006fc41ba10b70b8069f1d901872061ac0071a02cc19e6062b41b38071bc5ac1c201a90a0071e1b06b9cfb0183342006c8dbb0d90ef01930129486067f01a6e0bd0b206ec019e75ab067a0206ed81bb506ecc7f01ba806aa01aa6001af2a7592c1879432a07590c424106f842b40067b81c673b5071941aa2063d4f902d484201069b81a6f06dff2df592c1b7c964a041b78069e990b4c6c13003261981b7ca64a041b3d06d881b3e33f06ea81babca9fd6b04183aff2a2813c3fadd601dc9421906dfb25281009070e81c3b3a922b22a069d818e906caea1f592c1069881b7300b7644041a6ffd6421906a1fb5ac1 (cond (Nat.blt j 28) 0x1081ca506fac1bed06ba01bef06fc8516101106fd01bf506fd81bf7001808c9c801ca1501bf60749c0350c4c1504f802a50cc176f21deddf4e06ce01b35450b8087a432a041c6d06fa41c7a06f9c1be5071fc9071f41c6a17406f883f6a6201021e58ca8106b071b00073b818ad063f5206bd5dd4e06da6e5b692c1071b0187406cc41b6f063b4377f701cfe429631a0405489dbd41beb0c1c68879642a041c65071d41c7200025c84c1729641a06e4b4c6c185cb92a041c68073ac1b2606abddac1c2a641a30b0650a8c6c13fd073d2e534c6c1021ee58a8185b962a041c3c071888073945b81aa9b75da4b0400708c1b78542931b055098c6c100874240436995201070d8e1c1b3472b961a0459d2d9e83b68c4241542a31b041c61b7da54a055ddee259294ec10018fb060e81b3db96da3b06e5b54ec11ed6bb6f006ec40354c8c1b95d31b04193d069edcb81ab0729651a059468c2c1002e58c6011c1b26060c8000a763305bec2e98c60187a632a0509d8c6810618daf41c2306889ca58c6811663703aa071ecb9dc950f44ac07f706690018c40c1a96310904018c4141171681ca2062cc1ab206bc819feedbfdab058c6e82c106db41ca4072897c41b74 0x1065075b83b1d4a010ba7528056cb69d50e41001cb75af06dfa5d7592c10040650047b2072e41abf623068a41c334f4222070d01c366b8dcb7649041ae80ecb728046a01c37067fc0070b818fc7b606af01b631c5070c41c336b527b070d41b6f06b9a59690ec11ec06df02e594a0106df41b26652a40b04fe4017ea590e417b46e5063e01e4006ae002590d815f95ba00a6431050f01bb57b11a50696e2001d3f06be4197d067f81d3806ce94074d4036ea5c1065981cbe06d941ab10b5060fc1839070a5e9435d8c6010db9728041c25060ac18e592e8ec100b963307fb6d8e41064dca081984072b01a4018575cb64a04192d064f81baf0658c1cac06fa800db6428041c2806fd81bf51ad0190ae86c142f75db64a0419320bb0ed7528041ca0074b41caa0002e99081072b50a9eadd7299281072a81aee064d41b6b074a8193a064901ca785c742a040069a90c018a7062a53071066fffb658e413c1c7e212b81ba006e841ca70e87428041bf300a7433045e41cac0818bd72a77a48076f069f01bef073901c210c2e990a017a3067c01ae7067bc1d23071cc1ca00369908241140072881b20141a7806fa81beb06f9c1c72073803a08420106ff003a1c901)) (cond (Nat.blt j 30) 0x419e2121070b979118ca8018f806ee039bfb6e564173e5bdfa9530907ea594e41075800076bc1af60db9628041daf074e01c6507f062e41d640a0129165063cc18ba064d45074fe596e8ec10c96548043fc1c7665ba31a043d40531ba0b07e94c424100fa65507b6fe96c113974db53a044e404b90b50ff26506c80206c89fd419b20f9063a419b3062c01da4074b804717bd067bc19f0074cc1db1063a29d354ec1074d01db2c97ed5b041dab072901d67017b81ba70699c1d22074941ba806bf01a2e074f01b01ae7083d82c41bfb2617f1069a01afe0372a58e414b1073b17f47073ec2dc842014721b20be00b76240402dd090175b962a041d7d075fc19bf071a81e8c4fbcb7d32b05a7b8071b0752c13d63b073c40872931b04380c075e93a41ce8075e53a81d7c073e84d819bc0719c1c68077253e0363952a071a81c6bdc87649041ca8193e01ca1001ced1321f592c106cd04db29bb4ec1071cc007292d721ca81071f0a4f3135da87439053d003634efa96ed3b066174cac17ac001b206be3002a590c106e901cf34707f106fac1cf122c0df8c1bed06cd4196b075c6172dca81073b407207ba06906b9c1c3a2065b9072c42ad8cffb298e41073ac1a7a (cond (Nat.blt j 31) 0x5cad8c681b64da3b05a8f2db68ec10cb642804009da41da72a00769418e607690ab418f32ae140069944fc1ba507681d4a4c6c106f984fd7901d612ab2ac72b941a072e768ec11643366ba941a30b05ae000768818287a4075fccb4383ea4c42415ab74b931a05dbc1c3f001df5063c41d7f0d87428041d7b001df0201df3068941d7d0689a58ae86c1063f41d7996ba31a0438435d84201075d89c96901c72072e9da419f085c964a0421504201547631a041d33133069ddf004eee5b4c6c17f5073ac006b8c1a65064bc1a019f806da0183b00ad85903077b81dec063d10cc1d72931a30b04bfc3069b81ae106fa56d801bd7fc742931b041abf000258c401074ec024c85417f4065dcc8c1901d294250076546041c7d074c818e0061d449c4a15e81cb5074f41b76734173074901a6c23d074fdf0650096431041d2f3c183200da653040369954106cf01b3d076fc1cb0a96d53b0421390758dfcc1ab7001b396c9f81ab60d3c01de7075b01da3060f01ce0484c01cbca65d31b041cbc017b04936a594e41075a81d6b075b01d6ffd531090403b59541a96fd5b044074a81cffecafd5b07b3ea5e811ae1b6001bb9076071b41d680019e1065c4182b7be060b85 0x107866369b071841daa060181cfa7c1dfb069e217190a810002dd89c13240edb62805a881d01c3e4949d0c681077d800659c032e59010768c1cd3071001aa2077e81ca1075941d6309bcc4e0196b7fc069c8196c025ad8c68113e160622163069d81d3516600c8752041aa3069f805612a117b87b632a041d62075801d3e5419ff0096211045069f01df413c2a5feda329041d330c1e04e5d7258a81075941a79160069f801a80c19627f3069a41963001e66068941ec69dba7ea5886417b06e7077b8b9c028c40c185b642a06192e8ec1073801883a190a010c8642804c958af23b6da810fe8758041d7087cb92a061f190a81dcbfa9b0719368ec1e8fdc6a0402b3068b01d2f062cc1d2d074ac01d90981067ac2076d05f81dbe077801de17a2078dc5e01b0006436f0627c19f54c1aba075f11e018e90054211045ec192962006afd9998bea594864130b17e370060f98a05fc1d340649e5468c2c110b8add354ec117e20193596a531a04000b972204afdcae54681cb9d53b0772e54e4100d531304bd40063c912b92ba018ae4c6942c12aa336063c1890add8cc7a953109048076e032d94a01b65da3b0401d89b6e4c42412a55bf063ac4901d662b25ee5eb)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x107b8aa5b68ec106f88ac01cb2a96d63b041dab0fca96d31b05dc5fe018e9076e02dd842010c76108041a6a00ed4350403b58d4116216706ee035e707af81c780789c1dac079e818f207adc1db7066fc1da91e2076cc1da7078c599d9a01db1060b41e2c06c94d068ec1d33078eb6a5c86410798818fc0fa078c44a03947e43981df90e7001afa00b962204b07691991995dcc182a078a45666078909d58d42dd04201874931b041e200718dbfc1df77790e20e3077d47d41b396e0065a03c43d81e60079903dc03f595410f92ae2a72af001cb2181dfe073d81c6174b631a042df2e7b4ec10ecb628041df262b672077c07c01b346bb0ec0f1078ec1e3f0f2b6ca53a043d000758c1e30064b81eab62947c005a01c77c76ed4b041c6f12d00cb752058981dbb079ac0070886d01ea9063d41ea70cb8658041ab106985fd418fb072a01b01d22075818ec1d3e072a41c6b078fd80087625041dff068d9307a881a62069842dc1aa4725724241d75075de1db692c13be72a075e003b69141931a40b0658a906c11ab96a431a041ae5072f01b3d0719edd750ec1cb9d43b04ca8cac062506ce45942e858818f5081e232fc65a6c30018fb7e407d00778307707907a 0x10fe7a00ff120009e8018c854106007a817e01aaf2a7068fc196e060cc19393819f00718cb281c7a07c84196d07bfc1aba1c036e8cc10689801d8c901060981aae079ec19ad0b6061941d7c062982dc1d7f071b1b941d7884b632a06d8b686c10f984cb62a040260eda3219041860876a32b041aa8001ceb06fdc192406a9c03b4079d01e62079cc1ca6078ec1ee500ecb95041d76075cdd88196206edc7c41c6f077884d01eb74c1ee6064c01ee9262974d32b041b7e06fa56f8062206fb47801ef9072cc1ef2181eef07bc01b21fedba29041e78071ac7824cae82c1876ba2b04192c06a801e6d0fbc87db6b041d7007af8e064e41db50a3008e6e5b58ec1069b88e41a6c1e9063e81929069f41a63079a8197c0f87548041aad141e655bd87ba62a042ac18ee00a62130420719018f1076dc607ab01de6077a480018ef065841de53ab220075bd6e40081db5071881935063b81af3075981de4069ac1d691fd53c1ff007ce1ff69a8107aa01de5101921077888cc3e298b4c6c106dbe12e98a815ae070b41eb33a1064b01eb5079b80301dbe07a9a13258a8107acc023400a7637041875063e43e0186362d0096314041e2966d0f3070dc3c98076a81dab) (cond (Nat.blt j 35) 0x1065854fc1c74723141ef4081d41c41ef3061899ec1efc073e019e21c19ad001f2707a9c700764200432990a0153407ae818a007ae01be5001878067bc1c41cb50ba8548056001ee208b8cb9488c1f7732e06691bb802e707c841f7007b802ea10a01183b210a010c1eb207ad01a68b8ca64a041cea013e721358ec1073c41ce8001e776e550cc01eae073c2a1358ec107398007d901d65062cdf9018a9077801e24065ec1c6c07dbf71d0864100c754504407af41ebb060a41c717e35f2fb65681569954d63b041eb0072c80c8ed94a041f2207ca01f27079ee50b586c132e001ced061d54a01877547210a042983294b1ae14ba61358ac177a0050ec85480721758ec185ca63a041e7e07a8006b40799aa1758ec1a97fd6b041e7b001e320fecb48072d358ec1b4c972a041ca106df0007bc72fb6968107aa032d50a01078b552e9ce81070e8000a9623041ae9077f43072901c2ada97629041ab9001df23a83c1f29281f27068bc1876077e41ae2065f01df7061ac427a73707090a89190380fd90e818b0063d41da206b8de9258b686c17edb5d963a041c347a77a60018e22a0060b48527631a041ea406ad01ea30bc00854240418ab06af9ec1fa616d8ca81 (cond (Nat.blt j 36) 0x15c1fea429751a05d6e98681063f81ced0af06bf4006f901be574da63a041af907ed4035d514106be81b6900db7560436d50a01001a223ff06efc1be042006f843b25d60107ec01ee406f87b27e9ac1077881ee142c961a041be43ad0edc42807b1fe9ac1c4db63a0403b1d1010ec43280400cb853805fdc1f230708c02614c41fecb769041f7006e941877076c81db1141cf907e881efc076a42067d8fcc1e273f407adc1eb9001ebc94ba63a041f3d079981ba1538c8db94a04fcc006aac1824ecbfa9b041dff00fa975052d1ecc1ef6076901da3fa742190418e652f0798400a2301bea073ec907da3fb2e9241068c3fb2e8e4107adc1e7006a9819ec079b81ba906ce41abf0c97528041baa062981ec1bab07bf81efd2f56a5859742a04207bd41b79077ec1eab07bfc1ead07c84fa09859fc1f250216e8ca8107a12f092c52c8ae41dc06a92662e506f801f2207dd81aa226e268078cc1bac001f7f7e507e9402ea14817eb7ec6f5067b1ca419e507585a632a041ef600a881f3806e0669c1f7c7e206c981fa2071d9fa81cc1ef567d2b46a5001d356e407dd81d2556507e841e6106ef81b41bbf066981bbc07dd42e1d4e0107b81b8818ac6f106c901e63 0x42820078cc1c2806c981abd066a81ff5c8ed75a040071a036e5d601cb9ea6b0419a8065901d6e03fb29da4100feca507faa5da410a807fec196a07c3763774ea181f7c06eace8c1ba906ccc1b210678419e9081fb04660709919c1a41f2c06a07ca81ea0079e81e7d00207ef41cc1fe20719019eb07ec41fb2075d419a107fa81d2d6ac079f16b95a800a0801f3f0a099cf81fb0061b54d0193977784b732a041f62cb7d63b041f3f01207b8c1c60071841fab07ee41ee607cac1ffd0618c2823061a4186a061b01b39061bc2e550a010ba54280420748d7d01f6b071a819345a507cf81f3c0255298ec11d75e100dcb5504407ce41f3b0bf54ca63a07b3ea56812401315358ec1147010ac192c07cd81f340718695358ec10b9731807b3f69681731a60b043b150a0154ca73a040075819ddb1c1fec07fc81838060e41b28763068e8a8c1bfb068cda881e3207ad41dfc07eb8e8b2df586c1765063981fef5e447606ca59e83b2d0a0142b710a050ae5c681971a60b04063fb2e824107e98180cf41eb007ab9fb8cf824f4062941831060c81ced06c841922060fc2cc0074b81fb707090a06bf01ef253a07cd01f73073b01dbf54ba63a04406fc91b94fc1de8))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x43b6d4a0166813d075ded5358ec1001caf3c286a00dca77059a01fb9122079981dff7aa0a0a81cba001fe506fd02d0842014e93eb06fc6125d4a8106e8802d0c90106de41b670f4271068bdae5c081fa60c07b00a1881df1072a8907eb449598c0068947062c81ca65f3141d3707ab42868061fc28240a0a01fa64ed0a0bc1dae0a0c6e1758ac14ee365d681b85d63b041fbc6ee63f0678c1db731dfc7078b4007fc81a2c0a0ac19e2141ebd0a0b419e15ab07eef2365d68107ff9bb18f41fff0a08c1db529df45078ac00a1995bd2281db407288036a5cc163b101fef5a6068a42828079e419bf0085324042829066f41fb707fec70a08254b586c1001d2d0a0f8187507fe81ffea75d62b041ca97772c1cb25a607dcc0372e1c1954d61b043b323b656810a08c06e2071981e7d061c01ff5cbad62b042e88420106a9c5b85da2b06e369d68107eb1d4a986c1002079e02827075e41b68067e81b71067f0007f815dc19fa07fe41d78066c01eab075b83001e7906bf81c34576067e41b26066bc1eaac8db95a040632a21b041fbaea63109053811bc1ef1070bc1e7e470075fc282606d9419fe06bf01a7d0a0901f690708c1b21754da2b041bbe3b13b30c1c2f (cond (Nat.blt j 39) 0x41b31067c81dbd1a30f3018f81beb4bb63700ba754041ffe0b90749c1dbb0a088388282c1a007a906841e7d0f11a26d3ac394043306fb81860074a41bec00da753041cf70a1bc28734b807ff189028630788c3c14cb586c1573742d61b051e6a5354ec1075eaa759528107ac90b327b5d281ed7f65b040735141fbc06f881fba07ee01ffa620076c83a03ac1cb8072e5d801ef0074a860a1a0406f98a250a428a073d070d7276952810db7548041ead0e80fc0e70a2bc007f8c5d58d18d404be075dc1c3906acc1ef007bb428a800a7603041eb40a1ec1eb50a18c1cbb06ef01cf6101ea30c0261504147f07af13ac18f8001dab07fc8907ff0006ef81fbc542a61b041cf807c841d630c1f260a1b4ff988438028a8b9da74a0454fc7330a1c00531760b04029d4cc106ec81b760a292e7695281001fb7628629b9da75a045a01eb4169529731a042ac0068f2610c4241079e830a1f5698286a07f901e710698028274af07af828790a90a1b4283506ea81bae0a1f90a5cc6810018e10638c18e4072d41bc1bb107a241de9720101e6f00b854504021508810019b0077842822078941db04aa0758c28304f6932a60b041fb1065a81fea1f506052b931a04196b5fe 0x14a3067ac9d028694a5066e01fe707fac00a3a0282d068dd313f06ab828610758458018fa06c9854219041ce40a18819b607bc41ef007ff07779601e6107989ba81ca30a3ac283b07ba060c28b10a3c18ac287e162c8eb94a041fa6019dae1358ec1b87d64b041fa31a5077ac0074a41f52c41fa21a4077a80661074a81e3c00feda504ac94d63b041a32068d01b370c1e6007b802833076d97c428b9fea6109041cf45f4071e42f800c28ea13707cb81f2b0a2e81c7952bb8da94a040101db307ca41c77b87da4b06e369d28107cd55ac19bb0a39000a1bc283d07de01f34072cd99019ba073b828e356a0030a2841f24001981f76071909064a4192a064ac192c073f41bf9064bc38838c6073fc1e310c03698c810a1fc1f22001ffb0dad2a5d08641066d59dc1f2f06fa94941a6d07cac1e2f073a5dc01e300788199019b3073b02833078e88f948800778428284c28320f7067f41b13c41f2006b53d06a01d8c1b4036a5c41078adacc1cfa073ed1fc1fa007cb01db80638019b26b0678076fc1eeb17216d079a82875074943981fed0678068f69cc82410028bb5e40a2a0c078a01e290a2ac1cf7073e41f7e07f8c407fc41eb30a19c20a1e028b707ff82825)) (cond (Nat.blt j 41) 0x41bad078ec021d90c107e9c707fe01d360a4b41c6c1af074e0292b06ffc1a7a311b81ba0065fc1d7212c22a071c1ccc1fa30a2ac8808a549d90681fa97639041c3106ac9dc028af0a1a419e00679819e8642a30b06d7699281064883801f2952b961a041c6a63a001b73077a01e7f07a802922075b87f81b3706cf01cb647d0974208041e7d1a90a4b81c663a00a2901d712220659028ee3bc00d632704ef11c42866076b95098c2c1060fae7595281001d2b074b028fd0a29c1c28070a51e01c62001dfc47a9863109051e91ed7b42ecd0a2cc0298c4c10fa56756807fa81d28569079e028ff070f81d2a06fd5193fb6902410a3f02861070fc1cfb279069ac1cb7cb7ea6b052a41feb7234ab064ac7c06078a8197c754da3b041f7200ed754041d600ed5428041d240a3d428f607ca11dd536d8e8100462c0748828f00a3cc286a0a3d01f260ed8428051d01cfa84db63a051d01cfb07ed01cf1073b80074e83d01f6b069f019ba072bc02c28f407a8c1d3b074f42ef6a5d82410670a3c85fc1a2a07f85bd01ec2e150a010b853180402190d4107098183f0e61758ec167e061a8307fd400a2d828345686bf074e41fe96bd07fd32d7592c1b5c864a06d725d281 (cond (Nat.blt j 42) 0x1073f41b7707ec41cf30a38c1f790a5812ed1d49854a58c68107aed4ccfe879819b794a631a041dae0a5b81f7807e8832e506016eb07dfc1db8061d578dbd0187c0a28c18128c006bd41b792828e0073bd7941ced0fe071fc1c6518dbc20a0b01d6a1029610728019b307698580293f069a019b907edc1e39073e88d97f81b6c07ab8006eb01e2107ae41da706dc09a4dbc28bc076f09f69d74cac106de400759c1d68071f429390699428e3976ba3b040065b01bba854932b041a6226400a932304293acba3209042937070fc028196807007cec28ef18296300b9876059ac1ef6081eb006e8c1d600758561b907588293207fbc1d630759028bc07d8c1c3d0a09c8cc28250a2d5088183d0a2f908d0a90901d68002821075fc1b660a0912b018e40c28b4076b48c828ab1b800da643041da007da801b70a2ec1da00a29c00669419a6075e04c819ab081ffe075f01b630a0852a48bc18e10a4f028b10a2e81b680769c28a607eb418b207da13c1c90282e2a73bc4f2001eab0a4c81b7e0a4c01fa8073ac89c20a2a41cec074b428b707cf81ab907ebc1c380a0892a028200a2ccfd419b00019f646e0a2bc8b61da50ec1070d81eb30a2d01aa2067ac50002195181 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000027c100000af04000033c10098763040261d941008765004000013c104321080400001bc100a98660772ea5a4100000bf0402a5d84100dcba3040372e941dcba869043aea62010ba9828042ea60e010ba9848042ea6160100ba9820772e9da410ba87580772a1da4100ca980043b7262016300032100049901c68076a419bb0a2b85982863065265152e01bb24b90728c186b))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x12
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

end OMACombCase2


namespace OMACombCase3


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,false)],[(855,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4a472f6a5e81dcb9769065d6992c10b9753804000dca61042c32df69ac10edc818042c42c832dd4e0181ca60a05d6ea52810b500a640106a50c824106074187257692c182c951a0450cb9538054ca506c1db94109042b41a02ac0b95da4b06546e82c10650a80206590281531640b0402a590c1eda96490432594e01dcba649043f6a6201c96da4b042e994e01fda650905946902c1075241e403c29b72595241eda6549041c81d41da0b19468182c961a07197692c1961a40b07fb6902410019bb6994241069cb9da6b041ac32e50e01b9da54a04c0600002a594c1078dcba659041e02e990e0103b6990241062065066141c41c2592942c182c641a04dc6da54a040203b6e6201fedba590418ffb6d964196ba54a0436d90e011d906e82c102e5b696c1db9640907fb694241829641a05906942c1003b6a620187eda6a076a5502412e0a5506811e9d50424165432090421d50e01001d950e010ba65480432595201a543209076994424100a65130772584241c87da6b07b6944241432961b043b720a010fedc8807276952810db943807fb6e824182c941a06506e82c1002e594e0175b964a054c9906c1a9641090400b96548042e590e01a965109050c9946c1 0x42e43e03e450bd0bc13b69042410f400a6411043ac5b03a400b70bc0b8002e859848459000651351387470c5b83d85bc913c13f16028b0fa0064105044a43f0c0fd0ec12834007516a135006510504e0ee13813b00020840817d62c4c04cd8e54320904207124b0059c3bc5a369b952c11340a713713800cb822060ad946810f00b481c640a0725b552c10f20e10fd961a50b04006806913e1290e312d1300048c49048819848400700e800dba630402a580c1741a60b05d52982c1064431960b060a5d06810fd2c60fcc9d654a06506982c11a5e99528112b06b126003cc3d0e1240610ba9438041843d03d43d83e03df550c8241a9d654a06a5b552c1ca9d54b043acd402dd80fa0eded6510907f59442410ca6548051412001d950201087540806065502813c39c3a36a584241da965490533d40f1dca954906a57592c10eca98807590c8241082f83f41d01e81dc0da6410904ffd64109042a832990e01ecafd6b072ebb5ac10fecb88040075819650a060a5946810675803b69941eda61090428c02a584c1067532961b042c02ea54e01ed6410907b6a55241c95d64b047dcba60905d46982c1951a60b060a5d46815080bdc8da97a04075ba64a0656e99281) (cond (Nat.blt j 3) 0x10a416a1270a51a613003fb6a5a414571370c97538044e04b84e87ba990c824113b17a17b0a713f13e1c2a45985b436594e0116816efa65109045d7b67e9ac1975da4b045a03b65ca0106600029900c1dcba409045be5d6e92c11390cb9728045f4782592e82c10601a1fa64109045ffb6fe9ac1003cbfb6992410f20fd0f300025d5041382e5d0e010c97438043f725f69ac1383b05954ca986c113813116d16b0f8e6432090436dd4e0135b4c6c05c3fb6dda41003bb72e9864113007f0a0531a60b044b039018c2b43a254a986c10ed2c2e550601329541a072e7596c10fcb9880432e4ca01cbafe6b0431ae4f697992c13c71a416454032e7594e811a21624c00bf12523fb69524144f160062319640a06e7694e81729641a0432e4c6010ba972804390394398017a0fed9880723594e81c8d952a0723694e81d95e64b04e17edafe65a07f990424103fb590241fedba69044c2e57592c10e672b951a042dc3b6dca010b8b75d64b042d82f02d00304f43d04f82884f0f13b0c2ac3b9d782b03ac28d4c6582c10ad1340a60b40a70750ac0ae0a91690e00040a20fb0a30ef0a4e6531090439c2936a7996c11220ac002cc5882d05945982da0b2986810b716b 0x44a04a40b75da4b06d97692c112672b651a040176263a9654090499c5b01d01d523a1fb6da810c1848d6e5b692c12360f1238021f2e5a81276cb9d54b049d05267233432a51b06506942c1b7da43a041cc3ec0b7da54a06db6952810f872b641a040edbfa9b07fb6e5a41a96f54b049a801fe87db96a047f898002e594c13c7fc7f8380880884023b0e3070237ed965490448c8bc4840060006531504c9d94681266729651a042e594601329651a042e9cca010b9eda9769046d8a1b81eb148c88b83ef69bf96c11bcfe54109041d95060103fb69964107b1e006607a071b97da6b047b3fb6e92411ec06e97ba54a047f488801691ac1e10fb431a60b05cc6982c197a643a05ca99468113d0b97318045b41f81fc28028803b594c100fe65507f94c4241da7e53b072369ca811ff0b0fed6549046f87cee7690e81f54320907b6bd52c1002f8c1ed1ec1f20e12261f11f51f80f6da9e54b0481ef0da6548044e04c03b03c43e7235952811f70a81b7b9d654a046a9cae5068113e0a9061b7d654a043b832dd060113b007ace1ec1ee1a51ef1f21a61a71b21f565946e82c10db654804000a7541046fc1858147ba1ffb5a81075c87d96b047a03b7b6584241074126)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4021cc9810872108041ac03b6e9412bd2be2b01f82ee22b1ec22c24bc003fb7101123cbfedaa043fb2a20116700fcb84048d43f20ca0123613708af47d0af967c7e07e45c4bd02d85d07b002bf1e83079cbe47a472f7170dcb9659042d002caf47987943b7594c42411e61e7da9f54b047c880b02f50b4109fc7d4036990c1169185aea5f552c113013122d69b71d0088c9989ec2f49e42fc2b8a169a7d643a065e994e81ed6f54b042f47cc8a5700ae0780784ad47887c87c47cc02b01e72b12af3cadce00a7641048f481ea2761ee1879c7a47acb98c9d9068172a641a044fc2a43b69ca01160a7d653a04d1ba1bb0f23c7ad10051301c88f72a5da412201e3384c87947a8b802e84d801e1a75d64b04025d50c100da975042a5d4e01008d07808dcae8007907b07d1360ba932807f6a5da41da9754906a7594e811f70e50af1f5c97ed6b043b2e62010fec98807b2ff6ac103b6a1da4100da980044ec3208420100c8424040320c90106a23900a965504abc8dc1acac002a591c10660740ee1ee0ed1f00cb74380432dcca013c01d950810b00e8fa96549043f4307272596e92c17c0348eb6e5952413f72e55241144d48a14ca906c1951a40b06df694e81 0x57006510304e91eda9520904e8210e54ac10cb84380427829429ca90aa0a98ad03a801c3f803b2e9412b90e8fed6109072eb596c12694b586c12a0ee94a8100ba852a20e32b42ad7e0ee5ca8183ba92a041bb72a48641007dae359528183b952a043b6e0e01001d9442010076514040148408100762100401948541da96219050dd94a810096520041ec2ea54a0100da955076a544241da54329041a41cc842010832108060e594a81dca965906a5b596c1fda965907fb65964120abc1f86ca0ee58a8100cb832043b2e0e010bc4d457b5bf56c15bf550ca41501f82ea5ce01002d83d42e02dd8839642a04019085c12802ea5c01db97219042a43342c4b83c972a04037fb590641a74d62b06a5f592c1839742a0401780cb973804025c84c11c3fb20e01c8ed97a0721fb5ac1973d62b07fb588641020f258a8183ca92a04ba92d51b04b0089cbaffb550e41cbaed5b040d54321907d50c8641332432951b048847f8cb432590e017062b765d07806207a079077c96ed5b045b7fb544241b97d54b06993546c11611a1003a439c1b868aa7590e8161c1671682640710720730740261d84241432761b042e9d0e011bc0083101040210404100832050402108141) (cond (Nat.blt j 7) 0x4dec036a51410edb73804873ba42a042e290b586c1005a8d421eea4a8187eda2a05314ab1a372604b01f4dd14e484281539610a06a4b586c10b1021ee98a813b900da621053126010986d401d95101008754405513f09721080401c84101008742404021d490100752030401d9088100765220401d484c10097521041ef6a590a41da96529041842b4e0096540050bc18ccfda95290419c617917b17a143d81bc29884201536210a041bb72e98a413a500cc45d0fd08ddc0717c1800366dcb962904d9d506f7800a3da9651904025950814250ba9548042a81b021d44201432510b04029d44c100a75150421cc8201dcba51904029c8441dcba219061dae8ac10762108041f210e58ac1066205902accdb72e58641337009751305edcb9519042acc732961b05d0e58ac107e201b85da95219040441f01f4a2f954ef01d484201435210a076994c241fda65290421d0c20113a749653a044e02ea5d201135da97529047dc00b12aa5758ac1a65d62b04180254842013b006122e65d4a986c15c21d48201514a98428100014c844113fb5946412b200da65304abcea4ec489cbb402e53a8da6521907f6994641739652a044a01c049f6a5d46411241e70001484001 (cond (Nat.blt j 8) 0x4dd9d43100fed3a7f6a586411a81fb22b42542f00dcb7505ac75d64b04fc43b1d4e01ecfda7a040061ca9d65b04206f4e24ac1a2224005b45ba0ee98a810cb8308045cc5d00210c081839210a042222061068069005d03d469842fefda954907fb65524122a1a21a100ed984a3006540305806d33fda9f65b044a889c1e9400fb4c842bd0c0e80f9c02a588c10ac42c1a0cbad62b0483f4324cb9d62b04fd42e48420158cbc5a83accb43885c9c1100ee3b40b95438051e9ef654329042d44f5117a12d1781641651771802cf88188184f841c47c82d04f04881981c8fd84a32fb69e81163007ec032ea5c1fecba690530ac0075217043dc3f4c64c9c38c598025c8441324972d61b042e1906b1683ef22174ba92a05107421080430ba951804ee185dc0aa00036a54c11e50875428051b3d95086413bb67d96c112d16816e1670002a5d5c1a97d65b04912a28ca5d46814661e5754a61b046f479c015040813ae47a01d6990681138cbad64b0451bc0e1a75d62b046e60e5d4a8143f12265432190400ba9718042ac4b8025d44410a100cb97404edc31b21ce8c1d54ca582c1010e17543962b042901b550d842c1a95d61b042f80754ba2b046acec8bd415084201 0x1a65d41b041f46ed917700b87fb2992410bafda65490432994e01f6532190404772ba2214ac4ae2b72b03e922446dda95419076a550a412ea46d12300b9532076a5086410ecb538061da50ac11701eb11381e4bd46f7ff590ca41879642a04926b3bf0060087322047d60ed50a810a25b729886411ad7299281064009907ac997590c86414ed062094f4ee14ed20018d185ce590a81325410a044fc046c1390690096530043e4025d51c112f1bc539620a043a9481d5258ac10ee5d180a8c7a891e2467535434466dca9619041b4581b0064103050da16e5928163fb298641085410805575ca64a0769d5064106a06b0078069b72e592411381a649d0a586c142e420edd0a8124dd4032e98c1432fd6421906dfb59281cb9d64b043add4e0183b942a051b650a986c10018d0ff72988241468b7ca64a040171429cb7ed6b072a7b5ac146443ada64219054e590a81da9641904f4fa536410a049a46989a078079879f25bb52c1a92d41b07fb50424100bbc4e82cc1811c83b45e8780480036988c116484ba62a0421084201410943c802a5d401953d62b042900365d5414b91c5ec5f1cee98a813c2a468868c5fed64290469ff6a59241fed9649048ec6cc6c8022d)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x49a88987f87f48848900a8d654a04c90d1ec1ff1e6222001d81dcbc09dc3e41e0bc76d4c8641db4321904ba03f2d4e010fcb438050a4456057553d574096c05cc74b72118c9f8ea08bcbfc7ac7a003280b83302fb590ca4146127c43f0a90035af5ad4e33260b6da7542904cb50fc9e8280016e2b5cbd654a056b52d8bd3b59486412770ea3590e815e41bc5ae2271e01e300036591c1ed6421907650c86410a04ad1bf1bc2e8006812e4723900765120401950541239528751a0421d50601239008752604988aec984bf000065311076a58c6410bd27a079da9530904c4ad57a179da65409055188428113bd654329043f88c88e83dc24b70c02fa2614ec3fc4ee2291301bd1e51e01bc1e300becbe89c8be327b5968123e3ba83c952a048f25ee996811b9cb9ed6b0432e5d2011ba1b61bd00029d50c1a75432904b9402a551c100543020561f34ab0a44e84beda6430904b22e144e4010840811375869c25504201754a21b040a7542190540a0839542a0552340e01a40a12ea1ff2e926122e2670bb0a3a62d41b07fb5086410a3a65d42b041fd3d000084321040214c84127a2210a30852108049e81e032e22e03a32be2b73f022b2585733ee4ec4f007c1ba 0x10cb971804bd0cec7b8bb25ce98ac12b65b02e80edc83806e4b586c183cb92a040659a13c01dd6b09efb6988641ed96219049e82ea10e01218ec8cfb699464100da655050ccdccbb10b509d9468163ffe54329065ca946c16ccb08d97e54b0404b25f6578842a61b04a957d20ca586c10087426047c0bc9636b0a6972a61b051930f65ca810fc84280765f996c13bf994864100036a594146c5b5eda96590508bb6a58641eda9629043fb70e016301e84b62720ba97580498c9a086222211ec26f23826c4e9eda95190614a586c1e654329047942888d8cf0fdff994424136dc87fe6b050d03f210e0100dd43f55987a95907c958c4dfb6a486412bd0c3210807b6990a4185ba92a04a982ed4752961b070f5d4a8113f9908641cb7fe6b051f15c15980da9e64b075d7992c156fcbfed7a055b0032c5e85e95bb00da963041ad7e8cb10b83fb6a2010feda7804cac03fb69010fedb88043fb6d2010fedb5807721d8641dc8762904c991b03f2e0e010fcb848043faa6201db84329048854dc02ea0c8100ba84207aa5886415362f6a0c82412a60032100047f8c8439c210c420127f2ab00652170423333d61a9013b16e46e150e586c11ee0fb595024143d171) (cond (Nat.blt j 12) 0x4c8ca91a9a14a986c153b36113b36b3f553e26607d07c0141793f337a1fc3f4954321907950c86413e02eb5ab458894d99e8029d84c15fb432a61b059dcfa5af8fab69fd52c1742a61b0446be56f4e467e4e20d89c2e5d0a015b756337e6254a82f543f32a2eb4ea5362e85715ff570019c14dd39d2a4ca405ff5b50c974280481822e55fb3fc5fd4e443743800b9c320c8201732a61b072369ce8101cc97d65b04af96d804af5ea4b543001aa19ac1bdb84017978190842011e8094210804310842010043213042a40310c8410032102058acaa4ad056a1eda65290401d94901438652a04aecc841886fc04fb2a963f5e11fc2a763e2bb33e3200e00e11c1e1a9d4bd7ac22ef0f227d23c4b13b7381fc1b8ac41f81bc1f41c402e22e3eda752904b943210c201c8da74a05d0e986c1014c8dd7fb594a41660b94d62b04bf212e94a8118b94ca4aeee5758ac12a72bd0cb954805d0e586c15e42bd5e6975a61b0404ef2e12fd2e226f22e62d2e33a93250e98ac12f40fc4bc00a974504d996ece0edc84806132e4a81000150844133fb698a41feda61907fb6982414641e52b86276662a422d2b92662253275212e9279952a60b04dfc2e98bcbccbb0bd2e5f596c1 0x1679e64321905a8968d6bc4732137136c8d753a041e92c14c9842c14ad6697202bf002fd684af95f9bbd69d6c96a8066e5a26b15aa2bd37657d6ae0d6bd6fdbb96c56a5698ca5906815bf3f601cb16d01d003b65d411fb5ff0d9a16e5512f622c8d752a0529c046f6f352b4a6007c0f0f97285b0137dc87649059acce8acc38573cba46dc86725602bc67067e0d5edaa81a9d6990a813f217540066a26f95ba62a07f699024126e839520a0549d90281019abb65d52416003699141fda641904bcc1d90420146142c5b90f7972a41b0438c00a90aa5632fa754a62b058cd9e4fb4aec6a4ef0035909416caacf9325f592c153066163b63f0ad6673b463d66983ba42a0569c7f7b69086416b51fb670cb9da4b059ac2b0af8afc2acdc005f91686e62e5419f84c03a09b4aa45bcea0ea43b81a42b49a150e98ac13262af36b12b2fb953a62b04623b85ba62a04af88eceb469d0808f0298ab98d18a42942dcce0a96a5fd96c11710db9738042152b86375002f95d42d42dc05601c20bd6ec57406720cd0588a84ff02d82cc2d0057c3bfedaf65b05aaae36952813700d8d0daa5d698ac10af2be3f8018c01e98f89f01accbccb8027e32862a2ff07c6e63263a3577)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x125ddc74b4018e51d115697672cf854d8ef97895f9591d069009741304277574f8400d96438052c0036594c1c96da5b0403b59541feda519052b9d2e94681b94d51b05dadda803e1395cc02e584c100a951304fd0ed96c9da9d9c9dbfb6d8641fedba190590ae86c1768000372e4417357ae7afa96421904036590c156287ed96a054fd4c8036d90c10cb6438046732951b05ced90a81fed951904cfadf65528100e993ece8d4a5e983590420136592946c174b651a05dcb2db696c100369842010b20b35e172ba61a05d6e9868132ba61a051e032dc82013784784f00b174ba61a0401d0808115cfccf8c891a821d04201761571272f690e815341d3b51c5cee986812401ee6ae2f7dcba549057a0029905412f6cbda53a05db832cc82016ea46b00a651504029945c10873108054adcee946814e300036a584167600fda65041ad38478c029d5141eda754905b9941f10086326051a4fc07c4218842014690f31129820e90ea5a25ba6732e85a86b96a37376745bf3fa6a163567e5bd3714bc5ea4223674e56f95eb2295ed6b063256523d004a5ce1781267c6a265aed63666be532640b0406a156f0d9753804025d4c8167d5ae6ab1dae9cf7b69906416786ec 0x15b55f3001821007654604ffcf8e950c864116a52a060890d6994c8641a95321905700eda67043b594e01201b56a41b81bc1c19d56a874365ab4331855b90be12d0770b4097b018355e70b35bb07d0b55e50ac01ee9eec27e77e807d7ea07c52707a01eec1f403b6954152700182b5ef5f7001831632060a805ec7fc4310770645be0617b779ed96d4f99ed56fc2a0182f0a201e84f060c1fed0c01d818ca42b42c43742f060756d0755fa01d9482014af656d968ad97686c1cb9da5b05954f8a54a842c173b952a04006089eb9dc93a6e5768ac1b95da1b051ace411891001826651a10b0418223989994b686c1439652a0404e853561dd036990e010608bfa99464143f46f5044203fd432610b05ffdff11b58b1880036584c17ee00e2d688036d94c11ea59486417f47a07644bb171425009752306e5b686c1434feda1090594a842c1011ddced94a815693abb7da64a040db9ea6b05691fc3ea59464101e896983d5e3fa965ba1b05a4337194ae86c15f1016d16d9dfd8b1b4e8876ba1b04000a7640054f6990c8641a74321906a50c864162653b1ea5fd52c112a5cc86415a14244345e45ae00b9732043a4de95d803e30c9732804efd256a5a75e317557f3e3) (cond (Nat.blt j 16) 0x15e2060a52a02e439c052a410a054e5042814f8060983902d8000a642307fb690a410609c182347600a921306e4b686c11438418419018c033e33f1705b853f3e13601715b90043215044d802988441feda219041e58a8cb001d50dc17eb5f2975421905fd9c943a83b01b0366d66e0ba6518052c42800399e03f818a56e5752ba1b0419d3a80150808128183356e6e411c9168024ae37006195b9818646e7012dcdbb25b686c1602d4000b964306592e86c1fedb6490418a30db653805fed96e906817fd065018ec187e062918dc18a0fa96419040060d59a904a3298ac187c062881ac187e0f5b7da65a0661d906410096413041d908201435dcb941905ccae86c173b942a055942a10b0407ff53a06081291cca506c1b94da2b0428002a504c10a059f917f5f80ce14e508281642a10b04029fe4600a965705c7bc7e0db954190403b691417f33333777ebb95d41b051b11e000da653806e76996811307b6db9610905de4006190186a0618c49ccb6592842c1754ba1b0772e84241016e6a594c24106c5eaa96541904025951415bb217a46965a41b07fb6906415e25e33f86e80cb6538041b72db692c14605f0322060f004ba5fb0054100056cd6dc06255ef (cond (Nat.blt j 17) 0x116b017a80299484171ba1bd8193e064e57b94ce58a906c1962a61b07ea5886410096213041f372e906410fa6eddcb9219054f61dae92c12386be431140299514187da64a04186f0b61c18fc24a18b215a559939cd00a6103044fc06a800a654104c2c18f94f8a6543290550ee4ac10b1cbda65a043b6d52010edb748060f2d4a81743ba2b054fd4f150e842c1b52da1b044d004bd064912f85f0083b642a042a83a42ba0f2d8a81130b62da1b040062a8abc2060f418694407fc063a53a0e27b1418b66eb0b837a0d8993b04ad3c03f54cc1c54d994e886c153600029c84c15e206e06a0fa12a12812b53c01916e063d5491495a214ec21d48601652ba0b0654ae82c1370c9da65a07276d9681fa6521905ccc0975ba2b041a8db949d48d4a804f14a6365db96219050062a0590036e634370005431204c00643250590e886c1fa643290590e842c14f3ed7fa6b043e128990ee8ac10ed753805285d76d9281725061f915432e50601009421104014187bfedba2905ac04d93b11ec7953b51f0f962ba1b056bc183e57cfa64219044d5bfc187c01ab2e5b68ec126a0096430041869208995e36e5086416683780720a14e706c00a621304e0cf9ee4b506c143347c 0x40000000f04000007c1000002f0400000fc1000005f0400001fc1000009f0400002bc100000cf04000037c1009876304021d9401000004f0400001bc100a98660772ea5a4108753080421d4c60108753280401d94d81008753204021d4d010a87538042e1d4e010c8753804361d4e010e87538043e1d4e0100a9761040372e8c100dcba50772ea1a410ba9818042ea60a010ba9838042ea612010ba98580402ea60810087630042ea14e01dca87690772e1da4100b8763040361d8c187edc6a0772e9da4100cb9800432e14e010ba7538043b72620136f00edca605b8db90cd018ec22a060e819647b6062d8bf819687a1062e0032a0c8162400feda5042f90b802a0c8c15e783ba72a052b98affb68ca4145b8c4b07063d8bec30648c2a819241bf5755e2576feda529042a86d58e00736db96519041927db9652904bcd7a04ed4e19854d6e4b546c166e4bf01bcdc857e446f0205c659690ac15785e70b15e5155b42ded9768ac1144a53fc4a8784180192e52d0c00a16fa56c315b406ec105b55d57915d97895e6596886c15690b36add768ac15c01372ae83b652a055a258a946c11a91371e15ba704e1d)))))

theorem ok : empty (outer blk 18 700 19 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 18 700 19 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v855 : CC8.value h 855 = h 3 5 7 := CC8.value_turn h 3 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v855]
      cases h 3 5 7 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,false)],[(855,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42b6e5b506c1354a584281001b0029840c187ed96a05b4520714d456597686c16cb06fdcba41907fb6e924106b06000da41005e0a5085310806e57506c10a285cb93a0432e54a01b93d41b054a4c4281020ae906810b4eda41090419914d255400029440c1dcba10907fb684241432ba1b05d4ee86c1432da1b04014c4081c65d43b060b194681a96510904019440c14403b65d015dd76d0e81215feda409042932e7692c15832e59601edbfa4b06e5b692c10edb988040318c6902c1241c325b50ec10149d90681076876ba4b06506902c1200740372584182c961a07ea584241961a40b07b7ea5e81dcba409043b5d4a0107075d943a07e90c8241ed9fa4b04000dba6304037298c1b7da64a05d6e9928175ca64a043b6dd6010edc75807fb6e8241c7da64a05d06e82c182c741a04000da64207b590424100eda65040fed964904a00cb9740772e5924182b961a043b2e0a01cbed97a072dfb5ac1972d61b07fb58424101075ba63a051da6310904032e90c1729631a06a5b50ec1fed430907f50c8241cbaed4b07b2bf52c10fecb78040759643a05d4a506c1d6432090432dd4a01cbad64b05d6e90e8103b6990241da64109043b6a6201829641a076a590241 (cond (Nat.blt j 2) 0x10b87528041a772e1da4100b87630432e14a011b6a58424113d0be0b285ba63a04e1b6a58c641da63209042902ac5b04f46003b81d4a0b71661b72dd46411631620ada63d41b042a8285d6e58e811681390ecb98804016d1c81370b9610806a5b506c107c164284dcb165332d750ec1162005ae16e90e8116800b7522042bc032e5d810063101044bc2e58c20113a13b13c00ed645044c43fb2e20112e0ecb528044ee0ad4c681b5ca43a040164cbda98a072f6a5e8100da97207fb695241feda6490432e1d60100dca53043c02fc21d48201008752404321d4a010e87528044cc21c8420100c876307236a5e8187edc6a05d6ea4e8175b943a043fc3b7206010edc828043b72160100ca812060b29468100cb822060b19068182ca61a0402a0844100c76470403719141feda219040371d04107107651080421d44201009751305e181b03fc029040c106c0b106f07ced7fa4b041c21f2e5a810ad965b43b041dc19c00aa7772e90a4100dba4305c632a40b06596906c100da4200403b6914107600d432507fb504241b95d43b072eb50ec1b75d43b060ae8c6810edb72807fb68c641201ac2e58ca01cb9da3b0658e906c172b931a041d8c4201931a40b040 0x4021cc9010a807f1210a50a7c87ed6b048808840236b8da97a0560b41e4432a10b0725b692c100fa945045fc683b7ea62811a00ed875804c87db96a07b6fea6c1b92da1b0586616e50e81962da1b04694036e50c112b75cb92a046e41931fb65a81ecfa98a043fb1d6010002e591412258ae86c11a185c962a045f83ce1f6d0e810ec071002ce1ee90e8100cb852041b83bc3a40fedb949045e4707b0af0069c7a44804ec02a500c11a4962a40b045ddcca502c11c7e02d82e84842eee1f69ac17c3b6e160185b962a041eee5b50ec10fa759632a040068069eda964907f6a592411b2546d06d43b6e0a0100dcb8704e0700b8732804a146f86fc7843fb262011b25bb52c1b5c962a04007ac87d43b0470fecb58043b21d601ecfda8a0401b7cbeda8a04ba87d43b0400a485cb82a043f2e0a011a5cbafd4b0451b02c7b87d43b04c34006900cb98407b2ff6ac11ad07ded43209043925d750ec11a8b92d41b060a58c68185cb92a041803fb2160187ba63a0723b65e810c8732804075b961a05d6e98a81172a62d41b05a0b81a0001a4036a58c100da965076a594e41da9410904036a5141a96d64b060a594681852941b045f1d4e506c1da4320904021d4981)) (cond (Nat.blt j 4) 0x5cca586c10ba9438044d4036a50c1135da9f64b04025d04c1ed9f64b044dcad02e84a049c50ecb758049f72df592c182b741a0400fb27b1212aa0b76459db00acc5c832dd0e011c02a580c1961a60b050ca982c1732960b04aa82bcaa15752961b0520372e98241feda609061ee9928123a0c87438045e321f69ac10002a591c1dcba64906990c8241a943209049e61da50ec1dca964906a59042410eca988043cc1d4842010852108042d48420100853240402d4c901402e98420100a8617045bb72e88641204e61dae8ac12842211b426317a1b507c962a41b047c81f4227406017d07f0bc0a00fa0a117a0a2003a43a82902888d42e048c8dc5f81fc999b007d9865d0a30ec0ed0f11250740cb8508041d190e1859610a042dc4802f45eda128002d4912d0f12330e50a00e80e9da94209043f48c0a0ed876942b043f4d0a10762108045dc2936a58864123d28806523f0a62400062100040188408106e340372e1411250e90bd0780e00e1da96209048a1cca506c10e4079141f48d88dea5bf52c10de23807f87ca43a04007707c078079032fb66281cbea98a0660b506c1a96ed4b045a000ff1e00c7643804c9d90681142c01ac2d07f02e43b5c743b2e1601 (cond (Nat.blt j 5) 0x4dd0029900c13350020f578db80975a64b04cc900afedaf64b06a5fd92c12c19036e5d601cb9d64b0459040e80e6cb7da6b0432dd0601002f83810832960b0520cb8328045fae3690e8101906658b0e1025ee99281b97da4b0452e5001941bc36990e0175a643a042ebfb6e9a4106aedafe6b06e369d681741a60b06506982c12bd171fe6410905ab97d64b060ae50681cb9e64b04c002e0ce7a9904241fa641090436590e010b964380725f69ac1ed9fa6b072e7a9ac10c97438043b65d6010cb975806e5f69ac12ad2e8edbfa6b05906e82c197db64a0401b82f13c9d11275a97410904a901d87e32df692c1073005fc036a5d41324da74109060a5d068134bfbfb590641fd64109042e990e010ca6438072ebb5ac1ecafd6b046e001641bc1a0dcb97690402e1d5010b97438042e14ca01a97d64b0616590e812f1002ea5ca010ba9738042ea5d2010ba97580402ea5c010097531065d0c8241dc97539065d4c82410075436042e9d0e01005432104029d504106500a964304ba8b80019040c12e1f64320904b8a5d7592c1202806905a3fb6a5a4116a1660b874380476321f592c1a87d64b0470680fd1202402d509010fdcb5d64b043e801a2345910ca586c1 0x11f11fc965da4b04dc802211f91e93722e7c8db97a047d499400c975280463770076424046e4dd469c5dc5e442713a11bf1e01e133f1e23611e30c02e5d9410ab1ef36f1f036d2e21f116b261003841fcda878c7947ec01f12a223f1f21692e000de8cb4bc8cb8f861da906c1876a42b04da87dc7f8bdc6842f85e42f4ec0ec47e0ddb25b506c1170527610a04c9d84281527631a04321482010c9732804018c40c12f985c963a065ce906c13250075313040fda976905b3e223b0ba508e889d5537641a048f82e9cca01829531a0443b02252e8529cf506c1829731a0401bc95ba43a046888a4a8b6a5c8641142f25ee90e812fc859732a04025d488113a33801228cdcb1393a585b972a049ac6d85f48800270172228374008f82d772e4864137400ba92604726d2313b1da97629076a5d924122722e327640a04584cbc8ac7802e5cca01161131a97d43b04decdf05a459cdf86905a0794026c36f17122c13582ba61a044f45975a43b076a5d4e41cba430904e941ec00b975280402e5d4810ec4f72dd9241feda61904c8ce804944d86b003a00b800641050661d84241432761b054c9d86c10af0b000a9747043e41f48f47f41ccdebfb69da41401c0306f325))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x13ba32b26027b2bf2e5006bc1b01b47d87dceb4018c8441987621904a3b43b500a64130402a504c13a73f1061326410a05ca50428127f3a3879632a043a1c8201334433876ed4b054a5042812b53b237900fc02e90420123165bda9641907ea590641469328235239feda419046dc8e493e523b1c01d8c8010bc327410a06a58c8241964a10b04bc0ec8feedd3686c10032dcca011003be232fedba1904e008c4343ab7da43a04fd003eb2293a93aa3abc94da1b04c7e1f250e81328087310804fc2dcf686c1002c52a975319042c65d6a52c10e1442c4ad0f90888894ddd0d46d06ccee5300da64504e84e888944f41d90420123d3a2964ba1b04025904c17088c89ae53686c1004e772a5da411b10b000976470459402a59141a96432906a59082411ac13b1a71a90065436054c9906c113c1a80780772eb2ab0684282ea0f40b923254025d4d410a1fa9753906a5cc82410a12a43b41f21f5007632604ea25d6e92c11f100fa64504dbc7cc6dc35d90e011e7ed7fa6b04dbcb105e8bc4237a32137d1fe37e1ff37c1a53783a33ad00bb47d0fe469aa5d486411a3008e00321d48100c8754049ac7d43214ca011fa87d943a061ee50e811f33743a8372376 (cond (Nat.blt j 8) 0x46b772dd86414c5f12ec4cc2ea4ca0159390ca5042811ffb94d61b047f032e50e01001ec3b6dce01b74d61b052a05d52d0029d84414bd12b009c081bd1e42478c000743210401d0c8c11320ba74280488802a5cdc117426c009643604c10bfda6419046f72e769ac11bb005e87845a82dd04201432a61b064ca986c1974a61b06e7690e810cb9328047a479c02310a2067003c46b0db61ee58e8113623e4770a8973a61b045805c11cc8b800a000edba507fb6dda4117a876ba1b041d00372dcc113f2291f25f692c108ab1b1670711a41f30059d0170974ba1b042988d41ca1e590e810f107e973ba1b0401a31b01a074ba61a044d000097533042ac79079c1d950a01087542804025d51411bf0781b9612940259514122b4a61e70064323050c9842c14a61e6067210a4036ea5c10db9658041ad18859fb6fd92c1961ba0b04fd87fc0372d0c13c7fcfa0dc6172d0e813760031f71e81f432942ddb961090528cd889d8cbc7e87c90e90dc00c79c794c9d0ad288d84036a51012741f00611801cbe9280cfc7bc180513e273fedb969047dd0a021d0420174b961a040087b87c87cd0c50c10cc04777d0c802f900da941044989ec7891e4ba4780bf8ba1d4e586c1 0x5cca986c1832961b06e369ce8122c00a88a90ba4ae95b7b6a582410eb4334600f34382ee87b964a0405730feda88072ffb6a810feda780403fb6901da87619043f2e6201da74209043faa62011a326f0b9742807aa5d06413ee2752ad004e8010c404130eb5094fa4a8c02e1d4811a61cc824112000876350419401d8c8812a00f2183e8fa372e586410b822d001c8dd42e1d0a01121e990e815380b527e3e437d874961b04aa01dcaa402b92bb2bc0a82bd0f45214730ec3e446f00ffcefc2ac025d95c1269291eb72e90e4100ba744051e54d0029d04c1876a43b052d54c03c91b51ac453708390fe43988a51a48a01b800a64108053cc8c93d401a817522e1220e197a643a045e4b012d83a04800190c4419876319041cd2b9100754310499001950d011b52ad2d4bb6a5d86413a716e2273ac32f0f5da973190440e7164da97419069d3586c14f42301f9148b8cfcedcdc4016c16417f0097322069cf586c122b3b406536e33cc97ed6b0488d3c2e7590e8107b0003fb68c10bc0c01d4c8c116549623a0f80f20ba6982e82f20e232c2f30e5005d83f42f045d01b21f30be2701a046f4b80bf0001d90c011a40751a3008c88cc025d0c0100a741704726b)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x132d5f65f81741750fed64804cf69d7592c1b75d64b05287b58c82413380ba7528043f2dd60147b36dcb7d63b043f2e160137c85b732a0400e32fd5ee002c02c43d42c8ca455f40a30a40a60a20a7da876490429c2a46b88acee8bdfaa5842412f83362fe2faa97ed6b056c00eda876904036a60010fed98805930029d90413242613b30064101056a09bd7989c434aecbdb98a04bb41d4046b06106012307132d0632f5eda9769043f6a62010f1769ce81063347b4f479411a80da7e64b0769ff9ac12a600cf8d8033a9009764304fc51fd2903306f403622f95bf2e926433a2661e61e7006e0e9b721d9241562ed976490478d5a53f31765ce811e3732a40b047bc0314c90185ba73a047c43148420143c562852961b0402e22e43bf5ad3bd33856237d53a005c0590029d0541eda74190661d9064122718cc3b699064142832b46f1b732a474874ba1b053f4029c40c116c532710b04adc6d402e5308c48ccb00db9840436e1d6010c02a584c10cbb8ad8030f3213233220100e400a753506165d0e810c6b402ae2621acc8da75a04038a991983003e06e8a842c050050fedb8807b6e5da412a50bbdcba6190442f62f82f700e9ee1f65ac1eda610907b6584241 0x7b6e506415ee5c9c0060413a22f26e5b60e36245672a65bf0076522056cd499042816cae0018381887aa5d92415632a24ec6285bb00fba43044c53a58816850a0ae403fa91c106b58acd3dd7e8ad149cc4281010f8f3f24a20fc875804321d420153d4e60f700fcb84057e138c9f82f82f0613b4d8e4d9855892317690e812be5becbafe4b058ca906c10633803fe46f5705be00baa5d6842c1ea43209056ef65ba92c1db9ea4b04dc7db96a051a40237313a4b9002632bf0d9732804a8caccdb02b183343ed2aa5d7ad92b4da6e43b0595ac6e56e98e8164aa803ea0ae859632a0451005be1a45bdcb9fe4b056b133efd96e43b0717658a8103b698864122bda6ed4b04c87ba62a05699290d525972a41b0725f50ec1d97e43b0499f1765ca815bb0a10369f90ec1da7fe4b046001d05fccf58ad2908eceecebb2365d6813b80a3da6fe4b0403b65d416325b4fe43209075d790ec10c8210807235d4a81005c18b02ec2f02f42f83fb6de01da876390580be0e032e00ea96504cbc9fcb3a7ea642090471735ff859642a043e1cca013342a43ab87fed6a06a5f58ec10f923ded63109047ac01b93e646a461a75d43b054bd0d482528d6932df50ec128e94b00cdcb) (cond (Nat.blt j 12) 0x5ab00009643204fd4ecc3a990e013fe6ec43a46b1783b3cbda75a0403b699c1421320ca982c16703ef22e1e0280214c98100db97304d9832e5ce010cb5328051ccaa4dfad7590e813af0edb528054ae506810043e9166460532760b04029d80c1010848f4dd10c04fc037290c100dc943044f07fc03290c8100c9436045b323690e8100c8322040320c90100c9326042c832484201177003fb716010fedc78043fb722010e71eb1ec1b92fd1ed3ee0af0ec0ed0ee50fc906b3e643209048bdad03d8357c577eda96190433fb3fd014e44bc4b87c4fe9acd2e4ff128149f6a7992c157f5a1972a61b04cbc343a0fe859742a041f44003f54dd598ae82844c3236a56810a2d97e64b05d4e986c1752a61b0654a986c1d75e64b04ecda9c284ec4fe02817c8bc656dd0e810049da881d4ee439439000064215040190c5410a236542d0af62b0108d09109509909ca910f063b567e4b756557256a455b93dd1cd34f52b012814262b6335e6556b48d50d01e19fc18c046c2746290ef0ed0e59690ec14929c18d7bd35540760610174716195f10656928800f22302734695e20d29594702725f0002ec2f15815941bc30f11b822f2724683fc4ac5e14f21234a42ab46f 0x1532610b04fecfe404aa68fed0813cd19183f54eb7341eb2ae4711fd76f429770087bd1f52b90850890a90b0e9404fa4f80d2b51c90c25f590e8143007f6f00a526e0a61c29c1e4cac627200ff9d7690e8197da43a04507c0a20c8a4c95ac54ee9868142c6ec26b010bd0b8900f889951c0aa801e50bda75f64b047c836dd4a013e76f6edbfa7b049851b3b5fd92c16e52a5b9d743a040c9da75a041c43254ca0107695da43a06d7690e810ed9528054a5d06813f73ee43000edb9504fb81cc1d0042997da64a050ac046746846900da970057e5cc5d4a97334742b07353e747c07512d008321304021884c107900c862404e0d8a024bc549d8af12a898d29dbad2b804bd403001d06b49bc085ca43a061729928126cdca6109040fed976904365d0e010650edc838057f83b721a0153f00ca832054b80321d84151c8d190a81c94edd1cceb8f88ec1509d86c1350d50dd7a11e043e71e16e992814ad00854240402652ab479232fed960906df65928101af003fb6d413e0eb7f64b05ad83add4a0100cb752051cdaddaa09e53c82d401b826d00e90ea4ead1f0df0cbb2f65d6813ab4ef4a33d3cdacd286d7650e8141152ba41a0421b41f700fc0eed4add068146f)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x17b07751ddf403f691c11697e97bfb7d965a05de1cadcb1bc9da9bf03258ca0100db96305bf9d95c832e750ec17206fe01de1ba1dd9dd407e275d643a0403659041c9d642a05da048049dd7250e8127c77b1b6c7d643a0723590a816b285c732a05595d8dee9db5ef1daddbd6bc022e36c5613763ee6fe27967d3746a200029d90c100a8641053d04cc02190d81006421104021d8cc12ba4ee0632fd7b973762f0d8eca43fb6586414e64fb7af4fd4f24fe521019e82e1d42014bb4b94bd4e44bf759210a05eb89bb2e3592c10b8210804021084c100b84240406321d2f12f9e9c2cdea53a8c99ead3ad8d53cd3d13d53dd8a958d8a58bdeb16c9d9d8800372ddc15fec75d64b053ed8ed5d999d0fa16e50a815325211b40ec7528046c3b3f69e8100df5290fac9f94b40369d0c123e0924a41857a252e4b10f6000261cc41879743a046c804be4a009df861a91ac0128d29024ac7634a24a54a663d012a4ca5d06814a62a962fa9d643a05289d8007794ba00d65450529d94a50614a30ba9528058aea57592c15e40c95428056c727b59681c9ed75a05d91d4b586c1008c8d809b49c0ec0ccc9b89bd1f919dd891f09cd8956b56fc02754b33ff63563a5fa068100 (cond (Nat.blt j 15) 0x44f1ef58eca91ac97fd889c88025c84411c8fc183209a848e0f7ff0ad6f10ae001828060a57ec03f59141cbea97a05bb81829ec7fd6b05d7290e810a800182a5b75b95e15f701ef5dc1ffd8e0efd8e826b31341406f307b6b16645ea66d07c060a0ba56d81f96e32e350ac1667fed42090418205ed0608806af15bcc8d1bd826767fd0dff1fe5ae5ae1fc5ce1ae8182001ff5ff9ffc18206e501f88182507d7f26e47ff7fd22bc75d43b042801fc07ab5ae005210205c9467ec63400b9624061ee58a815ee6290b9210805fe046722be66d1f866e00c8724059cc06b077e7f6fecba49059a9cb59adac99dae3b65e8167285ba62a04795edd8ad88c3fae16016e8b72d41b058fae0b506c166afeb96490402e5c8411eec8eb92a0407f92336b76b96b86bb6bc6230fc2643f65ae4c577b57e5a009e95ce1bf9ce5699c89ddd8918959858999fd89dbfc077c42a5be6775e35e613b0096213040325890101ae9aedaf0361d4a016bc7ee6bd00d876305afdb81b85efc035d91c115da5dfc27ee6717a15bf76c73f6f376176f76a77076e01df5cc0ae1bd9cc5bde4ca902c116c6f976e6386fb6fc6fe72008c9d7f4cb9cd5efdcd9dc1cdc076a7211dc8dc91c95c980 0x4298a81bf429c815bcd3d15cdbe13dc9e4187557d4a9061a8187372600b9643072dbb52c100cb765040061d4abdcdd5854992c128d6951cd1dd3bc5e1bd018247ef975da4b051cc32e5ca0147407f060802b8033906181ec93b019dfc13c09c95915b1cd018720097fd7b0775060fdec53e9294ff929a5d690ac10657ee6255fd09cc818704e44e74e57f34bb5f5014ed4819e55840325d4816794ed53f00cb756041824060c46819e57c9299e85dfc7f2d7698e81b7da63a046810ad4ae586814a27f401fb58bd1e17f83061a5cad9cc23f65eb42132316c63963a42a63c366018bdfad7b57bd1e9b9dfdd8d58d98dded58e1edd8e51b1789ce59ad99d8f5999f89da40678061a4ff9b89b853892f1fa9b997b17ba1654ca816f94ad62e6ad01aadc8db9d5a15a418293fc6bf4b84b96e66e45fa62c7e85fb4a84bb5eb7cde52f01876a4c8241060d418362fd00b93200589c2c402e0c9816241d8841836002ea5c60156b56c56e570060dd7850dd78c2881a1ad9addae15f19c5aedae97cc18223a46bf0098421057cd7d17d4f060edfd82c476e10aa5640ab2f80ad12700b8324042b9000b852606e3290e81cb8d43b04e060b72e3b52c1060b97e406fc)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x11ec6eb83c742a07ea5d0a4100f0db95ba1b99b9d691bce5cae86c1187247a07b4f340fa9621907ea5c864100fa9750614e58ac183c972a07e9d0c2410cb85380478216e9d28118400186806285bd43b6e0e015bb061f47896e98e032150e013ff437210a055c8da65a060ee58a811b9520f2dca81060cadcb686c102610c8641127086320804018c84c146b3e5d4c8641a75321906dd4c86415620ba7548047a0029d84c13e042075432190432d50e01539060951e81836061bf6e5d86415a83ee5a22ed7699281061a83b6d4e0162453b962a050dd88281962a10b0400853208040150c8c10085434056de990c8641f643219054e479c352d3233e633517a0c8320805df07a80060f0183d6b46221a31796b577b46c6243f062352f0000c84101004320304010c8141984320904c90842810043215042ea10e011e612d5b83f33f40e500a7647057f57f97fe9d0c82415ff62006047362371d8dc8c62e03f43eb5a956b061dd89d89440608d0b4206280ae9d890e4ebd5b0eddff95bdcb518959cfa4ce8000dba9005bd55e12fcdc8187d12700a913ed2acc5a156972a73f00da643051a4187c6fb576061e09f01876061b41864734011c8b007532704021d4881 0x58b51fe0e5d0a81b94da2b05d0a986c10942108040661676063aa5d298ac183b942a04d942a61b04062a4b183ba62a04990032e0c810a323e580063ed8d57e9dcde0e95d9dc1bc3f03f5652bfedba29052b52b9bd019150dd86c16fc398d9ad836385f647e73a6322be990c241025d2e8ac100b9747041d084201942ba1b07e9908641642ba1b0403ea594163172ec9db64a05cba0f250a8187db64a048bdad1ad40743ba2b041cfe9d0ca4106972872b7295e7701941a81ac3b614e0122b85db74a07236dd68106e0018b273f06c6265b362567e063ad1ad7fc70702c30634e006289571ca81f41b48c4859a8d706e07107200192a2ca643a10b0590e882c10604bd061f8187fdcba20905c81cb9c98c721432f659681359e5341706399ce81e08b216e59281b5d964a059f019819cf06b401a8062b6a400da644050d8842814b63dd4e58ac16372588641962a21b05bdc325952016b16f73dd4ee8ac1cbda65a0432dd520166d2c1b01b870628418ba72edb962190418b61fb0cb9648059c1aecbfa9b05a06ec8edb5a043fb20e0106d6c186c7004bf6f06fb6ef018a8325d52010ae00765420550dd8ac1062b818b100a65450418b23d2e845e76715b06725a7) (cond (Nat.blt j 19) 0x5d70ec1a5ba065f80065817882e4bfedb5490419a32c0372d4c16870703994cd00b653504e066d4032d94011a575cb63a043b719601300372d841001b41b85195c1fac04bd1aa066bcf064dd6e42c3fb6e8e41065ea1dae8ec144406706b964ba2b07ea590a4156b7e6018cae86c13060cb9638045e56fffb6d92417b6c7db63a0431cc8201000372e441066bdef94b168c21cc82017b10019677f41216bb6686ba0668019ad29df8613a6e16e58e81a94321906a58c86417660763208040100210c8415c210842015bb350c58001dc3f4901dd21dae4ac176bdcb9429058bdda61dae52c1009421306592886c10042102056a0000a621305d9418b2063dedd368ac1064ec1d8da96421904098743090401d90c8100876450403f10098641043bc14c8420107321080420c84201a965329054dd90a81063061b58b0196bfeda629043c7fb594e41fed64290402a588c10a6210805d4e98ac1cbad65b04197f07c0b6fed6219043a402e9d4016b00b7cbad62b05b973a62b059802e884201061e54063f42de0ee90a81feda4290490b7743a61b050dd842812e7b9da74a042c0196483b972a042c99f4fd928c9b50e48428183cb92a06e4b586c101aa91e57f06679 0x46a019b5306b769d0ca410f86bb1a81ab6780818b9063fcf7760fa0018a6243a81a3ba72d61b060ee9ca8184ba72a044942b45c4d9b23b65681839542a0654f586c12ef0ba9538040060cd5905b05f0077d2c3da6421904498573676d56276b061f018f4062b8021dab2e7b5ac176b7af0ecb8380418fd76cda974290448a0edd0a81fd6421906df2992817620018ec73006299d8018746f853a72e002dc2f1d9a9d358ac10ea005fdb89da94c001ac7711ad0ad1ae7645ad1af5b0d643219076a58ca413c1a3418276752d7616be4b4018c96addce5d0c86410c18e4092e92b95c5dec183906e00cbdeb818a4060e5ebc1b5de8627f061f418a50628c06e54f477877963e06c015d41b53841adff01837060ff6e1d86416b84ae7ac73b73fd97321905ddbf6a5864127a061e018a0061f80768625da9642905799eb36a50c241064210805eb76a5086410687e07e17e2105f41fb698c8641061e418b1062060d9fcb6e1d9241004841fdcdd9f406b00787605fd5fe7a5063a801950c416f36b8060c401d50d0107277500b754104f1819a3060c04f4507a0fd753942b0402a5894100a942104298197f065f418deddf0fc066e5eb43f801720730629db7a1))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x10cb5308048cc7d41873062e41a25063c41a6a1b90626bc003237137108d5ff5ae839839419a7063c018ef011102d4c820123513500b5434048c9fe838c1aa6066901a607b37b40178110974308041d0c420100743020437af0b97308057d04f84d00181a3a067f05d42e90c201973ba2b07b690ca410c973080588007a9db9764905de81a764bb590c6410018690962108044b8183fdcb9629044a45ade8de901a3000a068bc39dd819ccec05a97d97dc18affeb9769046b05e17df276dd281707846b43250c2010c8430804b167943ba2b0723ae52812c3b214e0185cb94a0401a7546e861bd067a8272977a5bf779007b84b0fe06f47b471610018fc063f5f89be5e81b9d5e9be97a8183b401d90c201076420804183a67a441a8210c420100843020419cd386d060f61e81b71be13c6c2150c201406dc00043104041e178c1a7f063d418f60704bf0650f50640f319eb476f277921b815cdabc18343710b975480418341382c6c09e46e8c1b30678019676c32e0c2011706e6063900214c0811b5537610a05a84b001a71172171060c007a766c6ec77300da97305ae55b1fec182d00dba700769d4ca41368060b36dd4ca411bb843962b046984b832e10e01 (cond (Nat.blt j 22) 0x1061ec186c129061bb2e3b5ac112517b27f5ac1061983b25ce0197ca64a040065d83fb2ce010f8b3c872a0402af1b00619d79c4942e0c82013aa00b8434040067f819be0bc004320704199aa902ab061c0ab06b216550e810b5420804025d51c1121621eea5281170062d9d650c281859430a045c0361d42010e875080418e216dfed8769045a83b61420185d963a04206ab59cc4c09fc06b0081866062ac19b406a1240c027d06cb61fb69a810f201a1a0128223a97532906e5d4ca411a3127060db72e98a41127068b01aac0a46fe201dc1aeb1c18bd062d018b31e100a9213041aa5373db953290510cb9548055248428124a06ae4c643a21b040221064801aa06e4019e4f069f16b821d0c2012418ec066fc432a771753b92b04032dd5011fc5c0062c9113f087540805db65d50ca41743921b04150c42010038018ae0669018addcb7629044e432dd4201767362016ec18236e8061e01c01af577d49c9402ea584166c0b96548041a6e0763c0194c8c19876329041a27105a0029d88c116c53ba62a047dcff0a2407ba77f063e0a84a8870628d51884281fa9762904187812d0cb54080418be061d818f6963a21b046f552e58e81069019d07c01a00150c081 0x106398ba0188d3320ff3332333341203211418ef6b5da976390418651fc063986a018e800b9634046982e4c82010639c4140759320a05cbf6a4c86411a5063e02062981f86886ad0901b418fa063f018f9065f019f6067d419f701ebc193b06df019eb771b8ca93a06d72a4e8107cd983219060ca506c1065dc1a2f067c1e917917e419f2067c4017a22906238196a1230e9d987629076a1d8a41060981967dc876290772a58a41fed962907f6a58a410b8540804196f062f019e998543290419e90b50679c21347a217f1a21a1001e02d50c201da9431906d72a528101cd0193e2b02a02ba1a04018b64d4009642505077a1307e80e158187244192a479da6430905fbc0261c8411580c3f3217592c1473164062980066fc197d76a5ff5ac1162001963065896c531fa0002e619810ee00cb963058f772e58e4106d84032e18c10097623044a03a4025d8cc12a20f80b854380615258ac1054210805a67626f2a913c16f062942ea14e010b85308047a42cc8420112e767da97329043f0186d7b4537210a0418f54647bb872961b04c673da743190450c193132617592c11e800f3b2cf58ac11eb03fb29da4185ca74a04387b23f5ac106697f590ca41a85d64b040)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x107a4a113b36e6ccb4de08cc30c8420112e066fc19e0643ba2b0419e8ed9621907aa58864175d964a0617659281c7d964a07176592810fed758043fb616010c543080763aa5e81c3d872a0440d8743804dd4d84dda1cae86c106dcc0874ba2b05ac70f5d0a810c742080402e588c1eb96219075fad9281006420307fad882410feb9880400c53208049b3176a4e811e336d734065c99f0197100c07e1a517610da4da89a8dac19211bfe643219042560562064e8193c01ce9a999dd8806006e89acbb4c9c9a4192332a06cdc18ef060d98bb69d4c64145ce1a90ce9aa99d5aa03f2e0e012fb623063dc9efaa5c86410c18fab85d64b0418f717132b00313c2af23e1ae063d8006ab41a71069950e8f063d052650c1d4b9cc84bdc18fd07a077060c18a01e0c67e0796a50a95ffed642190400668fb6a58a41066859eda00cf04a48f4014c808132a0b85208045063d818f71b33819263c2063c82b06c14c8192867800196900d964505df819f73d06760ab068857d514819a87b5ed9410904006099ae41839197f803fb6981061a48819cd9e819210648d7d06afb58c8641063b1781de8182e066a800a8068a0197c06a801a64063981a38068e50b42e1d5201 0x47c160064217043008754104f941a25068999bcca1ca5be9ba0182f004a0b066d01976065d4f80194c07a13a63713413510197a338dc97619041976339230fda6109040a974219054dd08281115fdbdba9908641642a10b05eec1981bf1065d4194ec40726197bff99086410635f20073b312a3b66c3f214e0112a3731ba12f62c1190e98ac1578722cbafe6b04cb57a9432b7d7b801766605767b4ea6432904dac196d781be974ea4006a37506c06ec87d96b041a2506f067cc1a01d80068b8bd14d8842810e7068905c4187e067c41a234819f0066845d80a97432905de001d0c9413832e15201144068a7725d8a410e2379061e4de8321502011a601ff4de5c3b7067acbb58d0026b5002150c811ef3a81fd3a9061d56f819e9dc87619058c4bd0ba9bd1bafb69c86416ab22085ba72a07f990ca412aa067c158d6f88830f654a81d95e64b0400bc0e530b0f137a0f237d0c853080401d084c137c85b974a045ffa9d0c241743a10b05d0e98ac100ea975041bae6f736e270f65ca81d97ea6b0402b8140067c8cd3b65d8a414f1765d28101f98928c39bc1047fa9886413733a7d87ea6b04e9d106e953001964065941b22070b9788321d5201060f00190c941) (cond (Nat.blt j 26) 0x10edc988051e000c8400113e0fedc380598d99199403fb7101601a35063c818f3069e8206f815a01a2206eec1b731312ef1332f5001b7e19cc1800db98007661d9241987da6b07b6e1da412742e900b2262277f9243903987642904d84333d06aac18e406a88cf01aa100ba4dac4071e41a23070d0bc85005b8cffb6590a413ed3b207a069f83c01a6c00b98da01c76735736070c418f80b3942a41b05ade14e50ac117f0aa00010c84c10639cce5cf4d90043e0f433f327069b4ca4ca317658e81ed96419059ffa90c864167711bd01a7a77a859320a041af90f1932a41b041c27070c81c6c062d8006de81b6d070999d807260f806ea43bc1ce672000da98205be42bc94360ec437337067b803150d012ab432631b043b50dc1cbec5da64a07b698c64110be2a5cc8641725ed97619058bc196473a001b2c06b81d85fe001ec3331b41ed18598532190419623fe3f142306f06088186806c73f063881c293f50763f25b5537620a069d0c86415d0a41a3354c00cb4298c000365900100d964207b650ca4100ed96504250c42010e6ed64329044f0dc4ab0c8032590e010679993aaeda7429044e61d258ac13e8068a1cb01a2932b6720187a00678819e3 0x40000000f04000007c1000002f0400000fc1000005f0400001fc1000009f0400002bc100000cf04000037c1009876304000013c1000006f0402a61981dcba9690401d94c8100a9761040372e8c100dcba50772ea1a410fba988042ea60a010ba9838042ea612010ba98580402ea6081dcba769042ea1d601dca876904032a6001)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v855 : CC8.value h 855 = h 3 5 7 := CC8.value_turn h 3 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v855]
      cases h 3 5 7 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_case4Proof
