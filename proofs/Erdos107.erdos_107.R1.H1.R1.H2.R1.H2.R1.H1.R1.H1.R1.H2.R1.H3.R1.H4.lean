import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1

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
  ¬ (h 0 1 2 = true) →
  h 9 10 11 = true →
  ¬ (h 2 3 4 = true ∧ h 9 10 13 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true) →
  h 10 13 14 = true ∧ h 3 7 9 = true →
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
  ¬ (h 0 1 2 = true) →
  h 9 10 11 = true →
  ¬ (h 2 3 4 = true ∧ h 9 10 13 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 10 13 14 = true ∧ h 3 7 9 = true) →
  h 10 13 14 = true →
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
  ¬ (h 0 1 2 = true) →
  h 9 10 11 = true →
  ¬ (h 2 3 4 = true ∧ h 9 10 13 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 10 13 14 = true ∧ h 3 7 9 = true) →
  ¬ (h 10 13 14 = true) →
  h 6 10 13 = true →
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
  ¬ (h 0 1 2 = true) →
  h 9 10 11 = true →
  ¬ (h 2 3 4 = true ∧ h 9 10 13 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 10 13 14 = true ∧ h 3 7 9 = true) →
  ¬ (h 10 13 14 = true) →
  ¬ (h 6 10 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 10 13 14 = true ∧ g 3 7 9 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  by_cases c1 : g 10 13 14 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1
  by_cases c2 : g 6 10 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,true)],[(889,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400e50ba93280400a10ba832804012c0c9732804012a0b9732804007e0bd0ba98180400bb0ba95180400770ba85180400b70ba94180400b207654180400b30ba93180400fc0c973180400fa0b973180400aa07653180400ab0ba92180400a607652180400af08732180400ac07632180400ee0b9730804007e07652080400a708732080401003fb690100000033c100edba50400f300ecba504007600eba9004007400dba9004007200cba9004038032ea00100e00eb98404030032e610100a00cb98004024032a60810037000cc0023c01018c02ea61010000000fc106000ba98204048032e1cc101000cb8710403802ea1c810018403661c4100700ba8620401c032dd84100a00b976504078400b87650407000002fc100b87630406402a1d841017480261d8c100700ba954040000002f04025d940100000023c100ba93404006a00b973404006800b97320400860021c0064000001f040261ccc100184025d8c0100000003c1008763504070025d4d4101a009753004060025d0d4101600974300405c0350c94101500a43250404c0250c84101100743250403c01d0c8c100d00643250402c0150c94100900543230401c0150c84100000037c1009731204000000af04010c84c100a00621030402001084141006004210304010010840410000001fc10032103040000005f04000013c1 0x1009bc2a369884241009b43f2a5884241009aff9484241009a7f54842410099fb548424100997714842410098f6948424100987d9484241008ff59484241008f7f5084241008efb5084241008e771084241008df69084241008d7d9084241008cf59084241008c7d5084241008bf55084241008b595084241008af68c84241008a47fbd0c842410089c7f1d0c84241008947e990c842410088c7e150c84241008903fb72e010019c3fb6e201008803b72e201007f83b72a201007f03b726201004f83fae6201004f03f2e6201004e83b2e6201004e43faa620100630036e5dc100413d00a07900da975040201dc036a5cc100607700da965040101d4036a58c10020f8004ac3c43b6a6201004a43f2a62010049c3b2a620100494372a62010048c5883aea62010020e6004804fc36ea6201006e43b72d601003883fb69601006d43b729601003e04dc2ea61601006c43b71d601006bc3b729201006b43b725201003c04bc2ea61201006a43b71d2010069c3b715201002c03b6952010049c2ea552010038c2ea152010039048c2ea60e01005b03b25ce01005a83ae5ce01005a032e5ce01005983ec2ea5ce01003fc3e42ea58e01003dc2ea54e01002cc2ea14e01003cc2ea50e01002bc2ea10e01003b01d950e01002b83b42ea60a01003a031d94a01003a42ea50a01003901d950a01) (cond (Nat.blt j 3) 0x100aecdefb2e9da4100ae4de772e9da4100bd06b3fb65da4100bcbf725da4100bc3b2e5da4100bbb72e5da4100bb07e86aff6a5da4100ba87e3b2a5da4100ba07db72a5da4100bf05effb61da4100bebfb21da4100be0afbb2e1da4100bd8af372e1da4100d87b2e9924100af07a85ef6a5d924100687fae95241007985df6a5d5241007985d76a59524100cdf72e98a4100ac87805c76a5d8a4100ccf2e9d4a41006f05b76a5d4a41006f05af6a594a41006e05a76a5d0a41006e059f6a590a41005976a550a41004fb69950a41004e369d4ca41004eb6994ca4100bd3fb50ca4100bcbf710ca4100bc04e76a50ca4100bbb2a50ca4100bb36e10ca4100bab2e10ca4100ba05b32610ca4100b9b71d0ca4100b9049369d0ca4100b8b29d0ca4100b83f590ca4100afbb590ca4100af37190ca4100ae83fb6990ca4100ae37150ca4100adb5d50ca4100ad3d950ca4100acb5950ca41008e85a03e76a5d8641003df6a50c641008d85903d76a5d8241005903cf6a590241003b369950241004f83bf6a5c8241004f83b76a5882410039b69948241003a76a5082410038b69908241002f369d04241002fb69904241003876a4c424100a87fb484241009fff7084241009f42ef6a484241009efb5c84241009e42bb69c84241009dff9884241009d7f5884241009cfb5884241009c771884241 (cond (Nat.blt j 4) 0x100d9a63194a8100d9263190a8100d8a631cca81011e90ee9ca8100ffa1ee50a8100cba5e990a8100bc21525cac100bba14e5cac1011c0bd210e5cac100baa15258ac100ba214e58ac1011a8bba10e58ac100bb2125d4a8100bda0e5d4a81011910e5d4a8100bca0e594a8100af2165d0a8100bba0e5d0a81010f10e5d0a8100baa0e590a8100ba20e550a81004bd0d950dd8ac100f8d0d10dd94a81004854dd90a81003fd0c10dd90a8100f9d0b90dd8ca81009d6a57586c1009cea53586c100ae20e5506810108ca8a165cc68101084aa2125cc68100a9a1254c681009f2165c868100aba0e5c8681009e21658868100aaa0e58868100aa20e548681009ca1650868100a920e508681009ba164c8681002fd4dd906810039d51d88681003954dd886810038d0dd88681009e20e59028100ab20a59028100fbc86590281004dd509d82c1004d4f810c9d82c1004cd4c5d82c1004c50c5d82c1004bcf95485d82c1004b4f8d085d82c1004acf84c85d82c100d8cc5d9428100d84ef485d94281001fd49d90281001f4c9d90281001ed45d90281001e4ed485d9028100ecc85d50281001fd51d88281001f54dd88281001ed0dd88281001e545d88281001dcc5d88281003b4e9c85d8428100e95085942c100e8d485902c100e84c85902c100dfd085842c100afffb29da4100af4787fae9da41 0x6e1f192c10178ee97192c1010c2617192c1014e2e1f152c10158a16ea5281014d21ee99281014ca1ee59281014c21edd5281011825e995281015861e595281012f6e3b68e8100faea5758ec100f829d758ec100f9ea5750ec100f96a7594e8100eea9f594e8100f86a75d0e8100efea7590e8100ed29f590e8100fba61718ec100fb261710ec1015ae1325ce8100ff2631d4e8100fea63194e8100fe263190e810158e16e5ce810158612e5ce8100f9a125d4e8100f9212594e8100eea165d0e8100ee216590e8100eaee9f98ac100de29d370ac100eaae9f58ac100fb0df6a5f58ac100deae5758ac100de6a5758ac100dba9d758ac100dd2e5358ac100dcea5358ac100da29d358ac100dbea4f58ac100d929cf58ac10148b10f58ac10148290f58ac1013fa50f58ac1013f1d0f58ac1013e990f58ac1013e150f58ac100eb8cfea5f54ac100eb8cf6a5b54ac100ceea5354ac100cc29d354ac100cdea4f54ac100d82e9f50ac100e88ccea5f50ac100e88cc6a5b50ac100c9a9d750ac100cb6a4f50ac100c8a9cf50ac10138150f50ac100bfa9f654a8100bf29f5d4a8100c8ea7594a8100be29f594a8100bfea7590a8100bd29f590a8100beea7550a8100be6a758ca8100bba9f58ca81012b290f18ac1012aa50f18ac1012a1d0f18ac10129950f18ac1012c6e9f14ac100ceaa5f10ac1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4c5d08281ed642090404e1453b4dcd6e97b13c41acecc2b4c5d48281ed652090404be393a8dc178cdf83f2e160116d4bf0fcb84804f9979d3b0198210c4201085310804b98b9001d0c0810b97438042e5d4e010e90b337f0a3073ed54309051f01d508601ed65429055b403676b5ecbfdab0405bf6b3cbfedaa0404f5ebfdcaa0406b06afcbedcaa0406ae4f1baedc7a0406acb9edc7a0406aa622b8edc7a0405e7ea7fd6b0406a5cbaed6b0405fbcb7ed6b0405e1ca7ed6b0405bf4e3ba7ed6b0405fac97ed6b0405f8b97ed6b0405f6524a97ed6b04062ac87ed6b0406285eeb87ed6b040626c87ea6b0405ee4fc4ada97dc6b0405ecb97ca6b0406205e6b87ca6b0402fdecfda5a040669cbaed5b0404f2a97ed5b0406664a9baedc5a04056fcbeda5a04056db8eda5a0404a3baed75a0404a1baed65a0404e6477a97dc5b040639cbad65b0404e2473a97d65b040635ba7c65b0404bea97c65b0405aab87c65b0405a887ba65a0405a687b965a04062bcbaed4b04046dba7ed4b0404b2a97ed4b040531cbeda4a04052fc8eda4a04052db8eda4a040463baed74a0404a8439a97dc4b0404a6437a97da4b040460ba7d64b0404a2433a97d64b040431a95d64b040426a75d64b04047c42da97d54b04042ba9d754a040429a9d654a0403fea7d654a0405e9ba7c64b040472a97c64b04053e (cond (Nat.blt j 7) 0x43fb2e2010ec5438043f805b456ba54c62b06a17192c17805aa617bc02e5d10106d37f0b94218048b17d4ab16dc8e1ba58a4e802e4c860122f0a83750853208042d4c82011ed0edb85804db84d62b06e3b652810c84218043fae1601c8ed94a04300ca97304fb8f902a0085ca93a06e32a52810fec858043b2e160107f0179c32e10e010b8421804fbaa1318ac1578533b5ca93a04f9000cedc008f90063457652b5290795393e93b35350b30fcb818041b0ee8807106350d9ae3508681085421804b00b975205d00ba75604b902e950e017e95358ac132e4b000fbcf94852107152d3b362c5310ab0fd10035d88014ae4a6548b139818c1d90860170012a1304fe06e52a3b03be0621ae5e733e558a54b82a0780035909411fb48b856d819cf943a4dacb013f01b14a0eb989d4b02983a0f4aa38035949411272bd064013e81a9498eb17fd8954a82903fb5ca010fed73804838f803902d0700d742105cf5082812220b9742805bc8a127ed5410904d8979fb5950241003fb5d6011c3fb5d2014f00604fc3a25fb52007a0d1f8035909c11e90fb6004345f94fe0aa4ee793e8e8001d88401402e5c8601307b17ad29804eb6d3dcdf4eacf17b5b432b0853218057d53e81d140b9754804ab5d4f50ac1753d62b0509d1d4a11085b974a04bc82150c6010139144f03765bd5ef4f406e3ba0f0 0x10ca6528064e994a81b8c652a046e03b2a4e010a14801781f24bc0616716bf7714be5b4348c061dcc8c124148908a94800319094127f57512c3ef12f4ad1ad1310087544054886d99f771950a4101db5d66dcb9ed6b043b2dce011dbe17901e82c179b72e5964126f47722f126621537421a044a12986a84a88a92ebf5950a41b7ca65a047005b52c479d6a421d08601532dc6420907f590824187ca64a047cc7d57e41c7b2bf5ac1019891e4b854946ec6f478479c02a5d1413c4f97919f4fd18fd30b633452a57e57c5785a632800fd64507a9bf52c177d6735f400eca63051ec59c82610e83750fb479087543804698032e58c1cb9ea6b041a3b27f5ac1ecafd4b058ce5f290a8100513863307300cb852041e7ae7f52c10f63260770c87208044dc007e46a1c6cbfb590241fed64290403b591413ef0764208042dffb5082412ad013981e19e43a4d88616c0b8360102d0eb02d4150c42012613f7fed620904062a07572b12f5e50730e60076430052d0cfbfb594a4116700b9754042c8ce82e550e011a700ba971041d01d41d980a43b6652c94b14a1498c908e89918b49c1732253b972a058a83b6d4e01490b891bc2fe85ca94a0432e14e010c54218043b214e0100c853205aef17b6528142c0fec5380400b85438041a2e32a568106bb54d62b055bc32d50e0100dcb57044a715358ac1)) (cond (Nat.blt j 9) 0x403fb2d010feb8480407ec6eb7a31f01439dfa41b069c01d50c0100b7535044e44e83855d85a11e82dc7a86b849402ea14811760f71775eb46701b9c7b070681a33fc52e73373f0e30609cfe82e9d520117153752b2250075302057e821d48601063229dc65209077194c2411762eb17b001885f4fd94a02bdafd00740b9654804316b0075432047f95d806be0ac6bc341c46c46bc5fdda58dd3a59cc6cdf13d46f17a5631bb6611bf0ba3f175ba74a04032dd5010e61978d78483bb246ac3ae10e0112984ba62a061729d2810f40fbc8ea74a040605cdc8d0d82e5886010ab57b4a1006e960e81344660e90a31b65bc5b85b43b454b962a04bcc398488ec49b43ae14e0101ac9dfd8dd9b5cf58ad2f599d8a40372ddc1484c118802e5d08100b7647045adbad1882adeb43b2e12010ecb648041842e83c0ac8ac04ec4dc3eca0fc0a716a1380fddc7532904efc3f44ec29d0ad3e4206a5ab2e10b20a90aa016c03e5dc8032e984154ca62a0552e98a810b60db54380403b1d5010acec7fd6b05690014580ee5bc13a478d6e42dd48601437521a044ec4dbf59482415687d901a812dc6941b8685df1af10cc2d59f81f0894e7bc0f57d7944a1ad15ed0fd4fcebc2e590a012ac00832120511280eb821804ed02e9d4e0113900a7525052d86e801d4848143b5af53bdc6540907f5950241 (cond (Nat.blt j 10) 0x42c018802a5d1c15f000ca7430578c3ae50e0149dcff719524142f2ab12a00a7541055f83062b06e9eed50632f436630cf165c3a9966806d4e2431620b047f807632681a15646be56e7254818af24037191414bf71902415b8fdc4209054c4ce41f42e948601a75c42b0438d1d47a1aa54c771bd0ec1a5c632a04073b26017953c6b629098ba8cf29d7192c10064213059e0d91aa02f98f371fd92c11e2753c62b05bf4073623b1745376b17bf061d0467d6793771bd52c1fdc650904ffd48c073356a23800ca975056e5eec69ff7190a412e009743180425d08601a74c52b069d318ac133e630622543621b04031484c1b9c654a05df090137295e2060a88b859d4d0891a987b94a9a916a9ccdb2207b252e6a06a20ba7418042e9d0a010ba74380401d904014b60fd67246043afdc6419056b7f718ca41fdc652904adcbe499ee31952813201ab00d6545048e464335b56ea31d5281570dc7f65b0421d4c6016eb3be620151f14c5882c11b500881bc42150c20116b4e1129fdc620904009f8407f86f71fc7f50f30781b31760ef4a85a444e3c59c5a03135522353e19c8ab02a150e011a51254755f901fd8f0761b131ffc3bc3c03b4557e276554a1acd5e838c7d9aa83f47a803ae1501b5ca74a043ad50e01007d911fa0bf1f200ecb83041c46b15d403f71941153e9a907902b6e329d281 0x17f6b8c542a041b80371504106f2ff325a8c652a041b418dac75d64b04a6819dcb5d268008a00371d1417236ffc7d654a0443165aa5c02bf2255f10713418f810037190c11a9ed6f54b048b5bec07b7728063d42998f9789cc0d982a040a94e21c2a0c8601063caa3190e8100ae42a066b700dc655042a29f195281007f1be1680cf3fb59424100ad07e828828daf9ac818210a41a833a01cd9eb82e018662b31f907d63500da7430419018365b27245b87267b969c2ec2f26c1a4035d5041609c5ca47a03fae06010feb828043fae0e012740e213500ba832040371d1c12c03719041325323329b8c642a06e3190e813af0751296f322e0c6cc037188c16a617952006023d007b4c854cdb9c1a9b854e5d0a816a2ed7f64b05e908b4c86e7b5d6810b954280405b41e816c16d16e53c56e1f25f26b6b8c721a042e403710cc1c75d42b06e1710ec1a8c753a052bc889b8d5afb5bd0ec1c7d632a04077507f1e027a7a1fed654904acc25d50e017fc5786ea00dc65304adc184b5f900cb975046bd5c9bb10e87062f464018515e849588da82badd710ac1088e4e1e003f71d4a4136b4a51a41f85296b943bdc7f43b04076c6c55f348be405a21b62705f2062c8781f844edb0692ea2e82ee36c36271d0f07d9b81cd3a08225001d1da96849bdfcd5bdb855d591a82652616e722f56b6e55eb)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x58b8bf82b71d358ac1b8c743a04027d2cc63d743c61b051f9fff1d758ac11330975218054d0bd1cf818377aca94c52b06e7b5d2812610018e2060b09d598ccc49dc38c198a847f01d1c06427a065b81cc19d4fc025d50010ed95480537fa198d5e8dfc8753f2230b915bbc8814a42a11dc18344e712ca8c654a04d00dc75105af4dffb5fd96c100182613032b062f09c42f41b402a1d0c10874318054e47f4d8c2cd453779c27206598196b061ebfb58ca41062b18a1de98b9fac9849144f97f01ec4e2e3194e816a1b8c754a04aeb1d758ec11253c06703604263802e9d1012b70ba43180448a93194e810003725d417e82e377574c653a044d19e99a8ac880fe00bf498d4ac031950014ba6a800c75420401950d410736f833000dc957040371d5411e90e876e2bc67412e2ac6640f809753180406280fb062a4bd88f0b248fc2a0998785960187a5f67685fc76a7b37fd07e33007f00a75450402150d0127e15db019419cae81a01b2e3150e81441dc356bb8c621a04a9c1ac2a878c02f16ef6ed1fc1f823d2fd01790ac002e9d5010e50f001fa43cd8808d0bb8280323e1b94418725ee7605f422737eb85c64b05d8c8917a4ab400f17e7061fc8c8bb0e00a9743041f4186f5eb73d5f173f577063f83813bd3c4fc56fcabc3ae14a017fd7626dca8c743a0402ea088100dc743047181920 0x11b532006f06180193e4980cdb08060b018fd062ec019509c13b17bb7d4711ac5f006e01b33a406098bf9bd0193c0631bd3a237a063cc18401d0c4816f197ba64a04c736772062cd2d0ce0d848f4325d4e016e197ba65a04d91bd000669818a61ae0087430047a419c183836406091aa0ea9fe8cfeca62904983fb190a413002a588c177fb97c64b045fd7b825d0c20117f061fd64309043e80060a0e84698dcc5dc19ac37713600dc65704036995c1060bc192dda5431905cc1ca87445acdc9333a7fa3a017000eca6507fb299641fec652905d2994a8100afc9b4f063b8017d3f8b97c54b065ee95281ed5431905fc4df4036616a0609019226b84e874ca52a046779ecafd5b04d98700d8c59c31d086010ec743805acd38c325d0e0177436200fd655043fb262011e301fddfc0ac4a00dca900403725dc17f976523a23400ed65504019080c13e1fed52090425d082014b5192e56bc329d0e0113a0eb8318058d58e4c26b0059c183d2a806399989ed03d02901e01dc4bc1b5211cf84c96f0196d138061958d8c98f982d48dbb5bf56c12818ae767c74d52b040060e8a8d9c5fa0a94cfcf0f10742af22a0a206a0722a8065f02841d55b504418c182a6657b300d9623054e0186313b155b96e08cb19758ac106688ddd0fed610905bb0037184c114013f060d41f01c01bc49c18be63a7ac130) (cond (Nat.blt j 14) 0x41827060a432e50e0194ba52a043b832508601c9ed74a0401fb06289bd0ec9bb03210c6010f453900da9450518918002ea5001063d8cc032d0c60185cb94a057c56ecded49c55ff2c0061e5e902cd881dc1b99bf0dc99a8019484c16370ba7218042ec6ca7d62b0548c61cddd7ec0062accc97f0b810980261d4416210e476b06881b85bddf9caf1994dfdac53629dca7329052d032e146011e985ba74a0479cdc92b17d8329d5201001872061ac7accb0f982941f41f9d917d9d98197406189b98032e5cc1060dc507a1f43b92fc1381f57e12b60be2b9b85c74b04e73e32063e16e4ac73836e3784240b94318057c478ee71d52811e10be0079818be6e1060ccf8c28018716b36c7bdd2225bb01bc8c98794cc01fc1870065b913fa11c910e89d4aaced8183808183c1ef3e274191b01c94deceac1d11d4ecdda4029909417a40648d44e67be36a6363730018696ef066e8c8c19e806380e4613f7587f8cb41f00372a481065a81bd3886a46a056b23781b2071dca742904ebdedcab0a986ac5910e4329d4e0163236f1726a04aa0ba731804006190183d1bd2fe07706f0700659818346b8060a8406d1e73ac12b7b42a92a3b8ca93a0469d2945805bc3d4db2e31d4e8162e006e818b26b50609cedc1d018656a73c9b878d17af00a7423057f90e988681feca429041c2e3290e8101b881837 (cond (Nat.blt j 15) 0x142b73f3343351ad3333b9061f418a77235e3065e01f1ab47c402a5c9c15f4ca7d42b04036994c17324a827e5e40ad0ba7518059ddbf4321442010819b3062a9cc87a57e006f15e53e885ca73a0403a7066e019b000632030418a65f41e50018f53a506398193c73576b599d59bc51383335403698cc14786385600ba06181ff9489de1ae09d212e98e8166b0cb841804cb19f1c880260069b9b9d9ac1a647670679cfdc3c1ce50cd0bd09d0a4a06419ad4183d060ed8d40299494194ba62a04de42c0180d300325d4817ee25998032dd58137433c24c00197b42e666778118c14e94b1fd83fb212016fb42f325069c198de8c321d5201476008e01a3c00c9744043250c6017a5065d9985d3e5c8ea94a04db61725d2813b963d0c9754805db8294ef5fc0006981ae4d8d926f6a7060b40068fdae0dd4ed8a81a98182c0018e1230371062c8dbdcdcdadc85eac4a41a3e6b763b066a5cbdca4f9cfb403b72c012fe7d1911894e9b541a6f6b20ef00da61304d1b2375007542705ac880cb941804e661439721a055b10e5486817fb53784ba72a04032e550133932833b54ba72a04cfcdacbf00062b5bdde843fc1a346ad72d3d4e4e66f5656616e90e8164ed4da54e50868136c063f8036a554100888d8d5941a306a962d729066a4ee42c9bedbcd8ad50e986c1232063a40369d4415310e85fb 0x14710b8310805ccc4980272319540a0569c19fc01fa8ff93c90a0e8d4c81afa068a46c403fb59411a8260066995e4bb5ebd1ed7857941929062bcea0306b884d419ba543620b054e8006ac4197c4ef3a872f7771802e610410b84308043c56d4182772b773067c9bd50654c2810b841080404b04ea23a060a8aac6ad19001950dc11ab2af1b900fd019fb3a24e817b1a75727ec5e45b01b82a41ac062a8dfc1c1ca03a51886b42e10c6014fd2ada4d653a0404ab63b1ee735194a4c27824200fc024e44e037e062d1ae99a8a80006690fbcab8193506bac014c8481061061e8025484c162d73100a7524058b9a888bcf9c6a81971062c19989f1ad81a0de818b40b8064885ec18a27a65ee063e2e3b5d2812b3164ca7d65b043a403e95bf5f700ed62504035484c1061bc03e672c76a00a7424047ac7a92e425d50a0101ee51f419203e35f55ff0e524fd41ab0061cd7ddb8401d8c80117500dc63305ca54fc01d4c5c108ffc35a05d3d1cc8d900063f0efc53f16ab10d909993cc0061b97c9af019b57263fd5aa1718ec14418eb0018f9064880369c8c100d742604fb01aa700754360478c01d508c100da725040369084100a742605a8418ab062a53a47a47a819f7067bc196e0eb9538044b418ec4ea067f02cfa9fd92c10c95428046c9ea75a06e729d6810ff06399098077b0659018f03af))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x107f063b95069adab8b8ced4fc4381eb9606caca2ec1610688d3a0206bc4aa4bc1690fd06e41a75069b5c886ec1d819078571e97f8065c80062dc19e6066a0c91194c8c19aa063ed307e063b54069a886ad2e21604e706a9c1b2a068895e40261d0413b33ef1b80be7ac514e2e5fb56c13f1ed6fe5b041a71069a419201b7072b96e52b059b46f127657f358196db9c743a0478d0a81819c0c6508281068f00060a90f8f8c8f11a1cb01936081a2707b2a05320019a0060cc19ea060a50f4fa0b07606394c069882dc1f07c1e9418f3007654004182c27e00d6526041d478835b73d14823e03e13e27273e337567301ec95b95c15c8b81b3744a976c010e4197c1c1c818e1201a3e3e4063bc1ae2068b819f20097512041af97b676a0ba531804456b67f5f72bd2b44a60b85318044c4aa148297590e810018a6065dc182a4ee060810d0efc036589c106c062ec036484c1068dc2b01c47941c9de801d880010639ced8edcee1bf4ee51c199c1bdccc2e9c82010b8510805f86e1718ec1064e80065c819ba7f942d7bf064e40372e4814aa5a8009853104254c8601114f14b0ebcec5bd8ec9980999cb84bee71d4e8124fccc6588281662068940069c419be4277f37b9064cd294029d91c10a743180402a590c10cea4ea90b9ba1bc018f20b83218048fc4a0077a7327b4064b92807e94e1be03 (cond (Nat.blt j 18) 0x419757637654a80ab2621b12310019ef56636b06dbc8dc1a3567a128067881866066e1dd92e9680afdc881a2f2297602337b22320ac26100b84340405647f06742bd77213d7ee101b330698d2c05991b99f8186ab5ca94a051902d5086017320019ed1645bd67529eb52b829c32950e0126e270014fcd9129419eb60d7e776f433579401ba4224121066ec183f066c5dd718f58ac106dc5fa9f8819a60b9320805ebee7150e811c0254c8c1068e8254c420113d5b6a53d61b0425508601b9ca53a0499c00053214052e8014c408106d06c014ccce03d419af060cc19a5067b1edc197b276663452f475af267069b8191c94b099c4a7a506b0019bb4761f572c0a6069d51d40250c4811f06774660019b9530335475067983c819ac060c019a2067a4aa5bb019f906d8def1d81ed019782731f372a7787aa16223f069b43b6146010a31fc0edb818047e88a5cf0c4b80054312042950c6015a82d0d81a67741901832853d62b05464c82810b532180599d1b00066c418bc061901b2446e46d0688dc06490fe429d2a818f6741a730e80ad22145ad8bac93fb062a1ce03a858de88ff04e803b2e08100edb80053b95801e4300a9723041b9ccc34af3f55a111fac1a6076351d7e90018bc69be1da01e01d5cc82550c6014ad57fb85d64b041a3d69465c82810018b8066a419e7466255e83063f14 0x41b6f5a24e6062c01a3b26577c6b22fb008543105dcc3009764705a99aa01bb3067a1ed966ea060b01e018c1881b9af818284bf4e306b23f7ee4b56ba6e606a8c0069c81b7c0087530041ba30ba6ae5f85f26e84fe6e06a606eacc841938664060e01ab97e20ad0b6060d8057d068a538c406b981aee5455b72a7069f94894c8a25495ebc1a7c6bb4efc64d62b045fc1bad66a141aa90ac5fe62a5b05ae7aa0717bd90c42416672f700dfc1a2606b8c1aeb4803594d415b32a306ba1ae419eb061c418795b1067d42a44ecdbdad434fe7aba53d62b053a85ed7c81a772f300df019e9061dc19f3139061bda9d9f616e9ce815f01ae6e07ba67e060c01930015d41ab8181ae661a9418a3068b827670ff06d067a52e0187b012e01ae5318d93e429461d1dc8cc057306dbcde01a294b94b76a3765069d01ab606b90b2ec4667a31353139c19ef5ad061cc1901a2c067941bb8b53c62b051ac8237180254c401009531204285ea254f58ac1b8ed95a051c48b40067d95b4dc8312f067a4186d066fddf538569cb99ca41a3606ac08c1d9c47f57f30e17401d50dc126776c23800dc04b419e71a7063ad59cbf54fc6ac1af922000dbc1b66067cd2c15a88b5d913f81abb00d6325050f003590d417784bc5a2641bad12a067901868066e81a21063c01b7b7f42e172422d22e14031d5001068c827f1)) (cond (Nat.blt j 20) 0x17762b9062e0072136d46b5af0018fc53a354f00069c97a41be4063ed4bc036590c132b6621802590c010764318043b590e016b36ed33d06ba02f81b2806bd9bfdbd41c2400973200418721280687ea061c018341e612a06b8c3b018746603307f05fe66806198636d018f41a2d08186f06fd9fadba41ae65682005e2068b0c959b98f11dc506174d0666fe18eb81b253b85b4081bed06b940527068ac49446fb060c478c49c1ae0431650b043a18f0cb1fb17e99901862654310904da000b75ba0741ff0185ca980069a14881a2606fcd8d87a4186837f0629819f47e206fac4808b051c1bb02260ba3218049e81b635b767b3275f563f067f44fa8f5d0a81a3d542a058dd23334390019b4066c96d0dab2bf592810699405b606afccbc18e4069bd5068814ec1941b256f6681bed630441b606f46a2009832105394024c84810f8b9ca73a042e81afe00b853604c37f080096b4d8d6841a61016c13d819ea32c061e818a006eec1ab300fed630403f718412732fa632c65f64b0419ef5ed73f0875428058a8542c3a2753d61b0729f592c1b8ed75a041a3b26800187c56c06880b98c887cc06e326f37d56b001ba206abc1a324ec141b3006ee51e419ee7b66ee7018326f052b4fa51b901bb74b60680098421041ab27b34e61b26296276e9064d49eae7290e81120caed74a049881a33001a2b (cond (Nat.blt j 21) 0x10b006ce727b5d68176d0c952180400cb77300276600b38c43a12e07862962106da8ba018e36b56af2aa069d41a71066fc1b640c325c8601063b819ee73c5b906198aa8196a2ab063c019f0003438301a6b7ad97ba42a041a6667800506ad00369d14100306ac8df800c1b310042108c00c1c3700328b8000c7b00097940081aa400442c0649c00c18fe003069e40101a7600306ea40081bae018850950981bab064b58959318068f41a37b96c42b04306dbca0f95fc5f62bf069e01ab042f5f04b94019fa73a642a0418694caf405fe06aa81b3742306bec1ba8589541a34281a3a070d5888192a071ac1a64062b1b06cbc036a4d41067a41a6100983110455f85f22bb2ba069d01aac42b2a033b2bd0ec113eb8ca32a04dc8b061e03ae08201017e0ff54f81a3e06e8900cf068b844e237d062c818e615eb01b6300ff14f57dcf57707606e84037191c1341a2cb97c42b041a3106d915e9cd4182706ff01af4729219d49c9de41afc112fcdf418af37f060ec025c848163406cfddf818e042c062a0a23f13213a524319520a05cc41b3600fdc1aef5f6063f97b97a0ac41a6a06a890849d978bfb299241fec6409044133061b03ae0c201001bbb185068a81b55cc182006cf5cb95b8187a06f7f4132b8ca73a048e03097a56f4ab01a7d014c833304b6068a8186c06bec1b37374626 0x400c21c193e0032c1825003256d14e000c85b33f2003400081ab101606a0f10800c6116bdb15313509b8c6fdfe50d81aa3064e47a8f94cb9b9cf2b001406106306d94307f06a917a0880187a065e13a06adf981f400c18d327b005718e80141809e0010e007421604008d3c02d7698061351983072a8263562d06dd8bd018ef6e12b60e87ad068ac1b68062d4adc19772b8063f419fd00a7144d706bfdb3018169920074212041ca80689c18f1063e419275293243ab6b90b66796e376527506a842d1af4a982e9d4a01063a020e55e31018703ba069e00601aa7063adcb42e9cca010111d4e5d0681)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,false),(889,false)],[(2782,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400e90c765280400a60ba94280400e507654280400a20ba93280400e1076532804007e0ba95180400bd076541804007a0ba93180400b907653180400760ba92180400b507652180400720ba92080400b1076520804012600fedc404012100feda40400ff00edba504012000edc9404006600dba9004030036ea00100a00cba8004028032e610100800cb9800400c1a000d000270011900ba984040000003f05600ba9820400e900eda740404802ea5d010019c032e1d4100194032e1cc10018c02ea1c81001b803261d410038003b71981002f803b71901002ec032e98c100000023c100ba9660401c02ea188101900c87630405c0321d8410154002e1d9410133802e1d8c101100a87610403d700987630402002e1d5c100600b87530400a400cba4304000000bf0402e1d0c10040087647040000000f04021d91410040076544040000002f0401d95081001c8000007c1009873704006f009753104006d009743404006b009743104006900973250400670097323040600350c94101600c4325040500290c94101200743230404001d0c84100e0064325040300190c8c100a0064321040200150c941006005432304010010c84c10000002bc100432030402801884141008005210104018010841410040042101040000007f0400c8404100000037c100000cf040000005f04000013c1 (cond (Nat.blt j 2) 0x1fed210904026cfdc210904026a0beda92109040268d972109040266fd62109040264ed62109040262dc62109040260da6210904023ea96210904023cfd5210904023aed52109040238dc52109040236da52109040234f652109040232d652109040230fd4210904022eed4210904022cdc4210904022ada42109040228d9421090402269742109040224f642109040222d642109040220c6421090401fea6421090401fcd5421090401fac5421090401f865421090401f61f897321090401f495321090401f265321090401f01e5f4321090401ee1e3e4321090401ec1e1d4321090401ea1bfc4321090401e81bd94321090401e61bb64321090401e41b954321090401e80fedcb8040703fb6e201007903b72e201006fc3fb6a201007803b72a201006f83b726201003b83fae6201003b03f2e6201003a83b2e6201003a43faa62010020b7003986c03b6a6201003903b2a6201003883dc3eea6201003803d43aea62010020aa002f43c836ea6201006943fb69e01006983b729e01006903b725e01006883b72d601006803b721601005ec3b6a1601002bc3902ea61601003882ea5d601002ac3802ea61201002f82ea5d201005d03b715201005bc3b695201002e02ea55201003dc31d95201005b03b71ce010059c3b69ce01002c02ea54e01002b82ea50e01003b41d950e01002a82ea5ca01 0x4032a325dcb87690403282b2fda87690403a1dcba6590401eefda965904037ddcba6490401eafda96490402f0dc976490402ee1e6da976490402fa2f5db876490402f82f3cb876490402f62a0da8764904036fdcba5490401bcfda95490402ebcb87549040278da875490401b6da96549040362dcb9739040360dca97390402e6270da876390401b4feba62904033ddcba6290401aafda96290402be2b9db876290402bc2b7cb876290402b5cb875290401a2da96529040331dcba42904017eda974290402adcb8742904032bcba6429040178da96429040176da95429040174fda9329040320dc973290402fe16fdb973290402fc16eda9732904027ddb8732904027bcb87329040168da96329040166da9532904017bc9853290402e3fed43290402e1160da943290402bfdb843290402bdcb843290402bbca743290402b9d9743290402b7c9743290402b5fd643290402b3ed643290402b1dc643290402afda643290402addc543290402abda543290402a913f98543290402a797543290402a5f6543290402a3d6543290402361e0da876190400feda964190402aa0fcda973190402abdcba6090400f8fda96090400f6da96509040225cb874090400f2da964090400f0da954090400eeda962090400ecda952090400eada94209040269d643209040267c5432090400e4da9410904026e)) (cond (Nat.blt j 4) 0x1011a21e550e81010f9da1d0e81012df2ebb4ac100caae9bb4ac100c8aa5b70ac1010c6e1f58ac100bfaa5758ac100bf2a5358ac100beaa4f58ac10129a5cf58ac1011de90f58ac100bd2a5b54ac100bcaa5354ac1011fa5cf54ac100bbaa5f50ac100eb2a1f50ac1010a261f50ac100ba2a5b50ac100b9aa5750ac100b92a4f50ac1011c25cf50ac10118710f50ac100afaa758ca8100fb6e1f10ac1011a25cf10ac1010e610ee8ac100f9e1ee98a81010d50ee94a8100f8e1ee90a8100dc21ce98ac1010bd50e98ac100faa1d258ac100b8615258ac100f9a1ce58ac100af614e58ac101094afe10e58ac10108dd0e58ac10108550e58ac100ffdd0e54ac1010a9ce594a81010a1ce590a8101099ce550a8100eb1da1d0a8100fd550dd8ac100eb4fcd0dd94a8100ffa5cf086c100aa610e486c100fe9ce59468100fe1ce590681009fe1658868100fd1ce58868100fc9ce54868100fc1ce50868100fb1086982c100fb1cc6582c100fa1c86582c100f99086582c100f90c86582c100f91cca502c100f8086590281009a61658828100ef08650828100ee885d9028100ee1085942c100ed9485902c100ed0c85902c100ec9485882c100ec1085882c100eb8c85502c100eb0c85482c100ea8dfcc85082c100aeceb772e9da4100cc3f721da4100cb8ca7f2e1da4100cb0c9fb2e1da41 (cond (Nat.blt j 5) 0x1014e15d15be1eea5a81017b72ebf56c1010eb6a7d96c1017a72ebb56c1010daa5b716c1017972eb596c1013caa1f596c101586e1f196c1015b261f196c1014994f61eea5681014ee1ee99681014e61ee59681010aae9bf52c1010936a7d92c1016cf2ebb52c10109ae9fb52c1014bee1fb52c10108ae9bb52c1014c21dbb52c100ffaebb5928100fdaa5b712c100fd2a57712c100fcaa5b692c1016872eb592c100fb6e5f592c1013f6e1f592c1012aaa1f592c100fa2a57592c10129aa1f552c100f92a5b552c100f8aa7595281013c6e1f192c100fd6617192c1013b6e1f152c1013c13ae1dae92c1012c93a61eea5281012c216ea5281013961ee992810138e1ee59281013861ee95281013911ba1da952c1011b21e995281013a21d6592c10139a1e595281014d0e9aa5f58ec100e92a5758ec1014cf2eb50ec1014bb25f50ec1014b0dfaa5f50ec1010f2a1f50ec100deaa5b50ec100de2a5750ec100ddaa7594e8100dd2a7590e8101482a5f18ec100e9e61718ec1011fee1f10ec100e8e61710ec1011911ee1eea4e810118a16ea4e8101181d6ea4e81011d61ee98e81011ce1ee58e81011c61ee94e81011be1ee54e81011b61ee90e81011ae1ee50e810139a5e990e81011d21d658ec1011a91ca1da50ec1011c21d650ec1011ba1e594e81011b21e590e8100d8e16590e81 0x10065430044001b821d48601431520b0769d4824100380df019d6911c005be0bf4e94e732907158efcb4ed6dc7538cc3af5355395d865a353d4c8549c210c42010874318042150c6012a82783f437842c742e9d52010f10b96538054c5882c1da753290421d4c601016d42d93812f8c801a0d3b600874360538d14934b9087321804e914a94b8c34e3c214c86010fcb8280402ea0881a8d642a05398bc93e10f10d9d4e58ac16d408742180542e02b23f6dcb96090438d60875428051f805aa0ab4b54b32f5743f2e12013aa4b80fcb8580402ea1481a85d64b0402150d810fcb8380402ea0c81a8d643a052e4b955bd2f53ad0e58868100a962504fc772e58a411ea420431620b04214c4201753921b042e9d4e01a75d64b043337a96ed5b054f90a800af0b965480421d50e01543621b04007347d2b74bd00d9623069d358ac122f0ba743804063fecbfdab04063b63dcbfedaa0404b0ebfdcaa040637cbeda7a0406355b7b8eda7a0405b5b8ed97a0405b3b8ca97a0404a6ebafd6b040061ca9fd6b0405a0eb7fd6b0405b087fed6a040629cbaed6b04057acb7ed6b04057ca97ed6b0405a8c87ed6b0405a65a1b87ed6b040620474baedc6a0405fe5a287edc6a0405a052aa87dc6b04057e579b87ca6b04057c577b87c96b0401518c036e59c100546200da9650400d180036a58c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x43a88426ed64209042e590e010874208042f8ff4cd56cc1d5d6590e81754962b04294c5508281004e55843ad5bcf8d59d1dc01d884010b9721804ed41d9086014f22ac2a60b96218056af72e59241759642a040631132654f14e8df03902a50c81f82b82bc2a82acdd1580ec15e92f92e00359094100d642704d6b76f6a85d43b047cc7bfb59042415a4296a8d653a044e45682e9d4a010b1759641a05d658ca8107c476078360004a69d758ac1a75d43b0421d4ca010644fe33a0734722ea018904954cce8c1d9082016ea52c36e0b607307400d652006a3594a810fed5280435bd5aded54109054985e81b4b9000ff3a7ed6540904b801ad3e8ceb59790ec15b500019508410c1c049c05f90fa5245223640ac0713fa06607607707207306906a53033c52856206b078074293f81d41a019cfa95d15c1c112992801941b0ad8f07f0a932c0a04622bc00d6525069f5952811244ea06d017d83dd4953fcd842a41cc1d01d53ec190f9d5b54841b8fdc1bc1c01c41c8594824a3392c1b42e9086015a000a9427051d440ba7518041e5d6588681077463076075017c54813e8cf02901b81bc1c13d9f5be52c3e256806857c528cb9d64b043f2e060100ba81206a35906810064211042e50860123834ab8019484c10064311054c81c01c81acb8821cc4201ed631090450f400d653507b5948241 (cond (Nat.blt j 8) 0x49d0010dec7fd6b0460ec74080401741e80cb753805d6e90a8103b1ff52c1ecafd4b043b1d4e0175ca42a0401a21a467066e5b25ac1365be4223ee5ba0fecb8804900ed965045b32e7b5ac11650fed978043fb6620162d5f95214a50f87218043e1d0e012f1229463a96ed4b0419d4e0017b12d5b15a35a9287bd29c64617558c1ade2ab738521dcb9659043ed037223046a0b25f07c34201a6075421805600021d51010e175e019d45d969051ea595f8f804a03c83cc3b83bcee0fd16f81cc185cf14c81a5bf4bb01a08e88e08d97b024fc07207b07e3fc06a06e0a306b0fb06c06d0e84e20e43ac005d568c41e954fcc1814c5bf08dc7b558d8a4bad5f4efc49c2996ad5fc574184188ce43895c500c2ac0194c9810b20781a0004075005c95f15e8ef04903a51c828ced16810816e82f81e51f91121061b8d621a04600d6524058d003b595410714ff6235fba74d52b04035509415734479c2e8f331005b1b073315d95d0ed83f838d1b02e16890a0288a0a71540aa1a264cc021cc82010b80053203055980194c90106d005a1707e1828d5d8f981bd1d01d90c60157156f3b10f90be4670b357d6fc42d24018c84c1249e02d039fb594ca4133d62507d30293b5950a415f00198858d25713f106a46f007643005b8403b5914156b5693ab0f30b84610ad0bd0be577545b401950c4107e 0x13a600ed525054a54ad6ad1cd7a43b1bad09cff403f5954100da657053849857b5eb9bb57aea5b14ac16771f46642c40848c6ad3f8b9002375a7471625009642404ac00142cc2a3b2bf56c10ec743805d3294a81007e48dc32dd0e0174ba52a0401af96ba52a059233008a08b1ae0035484c1a65d21b05bb9398019480c12bf749653a04fe85b058059c02272230a44af6e70ba6538045b4032994c100a65450729950a41fdc6529043a46d84e98d8fdae5bb4ac1a64d21b055f0000c652507719482415a513c3f5135007f32e14ca413b37372a58a411ae01bbd8a479dcb46dc6fda0772efecafd6b0772a4ca41636007c81cc8b11a038c8a83b2e5e01a65d42b076994ca411a3fed42090432594e010fec9880725bb52c1007a87b07b91b14e8ff82e43b590a0100d9647056b99f802a590411bf00dc647056a1dcc036991c15a94356bd1b72bb5fb21cd066bf5f9398a031790635168ee1750ec176f00191aec0372e0010642224e25a2c85d43b04cdd2446c401e42b65f6106f06eae1710ec11441771881d88801e276d1b028b00ecb83046e46dc3fae1601fdc96490403fb2d01172feca6490772a592415fb006ec2d84a56e4fc49fc9ec2d58c42c02c807251f651801d9216e90e8136400cb852043b2e16010c87218045946843fb21601006cd48c214c82011200063203056bc0258c901)) (cond (Nat.blt j 10) 0x1673505cc03f591417660fa96ba42a054e43fcb9c2e594201537642a040194804112008752080401292a86b806085490cc0019508c17215693031529d51e32ef5a70ba17276b20afc928b01b9caa849ca99e81ae82c5ba5ad90808a96a0ed173a431ffd488cb94c9c815a0ee002a5084128186463a421a05d65086810763218055f02e58c6012266bd2e15a10b4a65d43b04ae02e99460108751080545908281018f18e839c00fc17c16a0ae63963f0e6060a8e8400fb7786b056a4f433c16967c57a63863e1eb0e5060a4e80027d54c9d678ee49d4900dc96505ba025622e42c06f326d009864104ea83a190e010fe8738043a1cc601e8fdc6a051917d006b22752f353726b4f176d2fb00da94504c2fe00da64104c502a825392ff545351003bc9c89a13b8fa05bc4f42858c329bb52c1a96c42b05abc026f0ec26b4f70096524056fae5b10ac162b060a04e03d54cc019080c1dca642907f7190a412fe37a0641fe1b767e53a06a6e05e612f06b1b443e1b21a2003989a402a588c124ef9df88e13e8e88a6745e400654330538d4a4b94035084c1131dc6420907193486c152a52843837436a17c6ba129083b04acbe06b8000754230771950a411eb26f008f15c0ba88c13c95b99b0af8023b23f3a92e56eb2bb2f51d3ec99d5cdc8d7c4bb57b6e5b14ac1260674008ec8e48f47a803b58941 (cond (Nat.blt j 11) 0x43f1d4601178273753c62b040733067063ac18e45671bd062b17dddf4180f0b123f206c018a42791ec275084bcd63101d8ddac68c18bb0663ac6240b3fed632905a3bf3773737bf0edb858045b51b3690c424169d650c681519620a04280032073d17d063919208e02a818bd1b672c56e00a965305384ec5f3313b34869d2cc813fb594a413283ac632501d50c601509fc087ed64a04fd643109058d88fc0060b5fbdca5937f4f14f543b259fd9f5ce0afc4885dc02f217572400dcb6705594ea42dc182b7ed72737d0a122f87ec65a048fed654907f5950a412ba1720fdfec642905ccaa7190e81dca942905ebcc650828101cb05b0c84036a554138be21fb5968137bfed64290695358ac13b5fed620905ea0c658828100b9059418a517e5b873e062b083725f800a64250699354ac10964318046a99bd2f41bc7f45b8de4be45b4b771224d54310907fb54824187ed54a0407396fe2e113e2bd36706e0098741041e59b18c15d02841e0da81b8191ee9bb0a0096434042a8dac32590e013ee12f0064213041c81fc8f85e01ddbd48a89b56b43b9ccf25bb4ac11a16380bd4b01f40cdc0bc059369950a4100990890025d5041539641a045fd681d8006f47fc1342b77ad6e70be6f60097627048d98d8025c84c142b56962506262157b32f30a0c764380401d900811b017e0e266d6a1 0x153000532120440ac6ed6a133d17f7af1f50651a00697b662306b7ed060c5d64c8681519320a043d007ec7b1062e418ee00875360402614c410b20097623047ed4ecfdd9bd1d43f82c8f84efca8432e5d6014727a84b83366f606b43a621a04150c420100da51f59f4fdd6ecffc4b9dc4fcd9acdfd1e50841d4c860166446c0883e23764a03fa4fc007a0281ccccc47cde8e55298ac1cb9d65b051f5a9403643681e57743ee0620fd49af0fc9ab16d8d3fa18de8ff050f20c1f5cc01f07c35950824101e8c78c1e4035951413bb06b36f07c3f307b52b2b276956b42f7fb01581591cb1cd8192c3ba1fa52a01e80cfcd8dea1dbdd34fb5a9c83e9064a5af5adc3c018b01ed1da954fd58dee5cadc8c192b3b53b1cb7d64b0418ed1f87c6adcee90a812e40edb73805d4e506c1b75d64b046d0077a33933d7b51ba7a207e1e70a57695c73e76a100a9603043c418f107c3e20e92740d80710733f43ae3aa3b24a47b264695f914c6582c12a52ad2202a973f01ec8cd818363347660640f60e487ec64a055ec2e9cc601da6420904f859ec029d80c11e0542760b041d81f418693bb6a90ea063a8182b7652fb6ddb46cdbf7f5908241dcb9549044f3fb18ca41fec62090418ec2660054212042e54860176e3fb27cdcb94090772a54a412ed7a3062c94d7729cca417b400fca74042944cd4e508681)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4885e8803e123e6bd065a018b77f122606081a9dfb52f458cab9195fe4ff407fd3be3e03bc23d5dcb1fb11987d98c950953218041d0cb5af53a44e9ad7fb6592410fe0096427058c45a803690cc147c4a2060c81876975d43b045292d52f52dc0298c941a63d42b04a99d8dfc4b9cfd44e07a14650828100ecdff08d02cc03698cc185ba63a047fc32e142011ff0b15e036462e0eb2215e44f2c8ed97a047fc07ef3b27f73ae7be438247a189018a87e21f76266fe0f213f112a2172a4e810cb8518047ec2b5698d818a9ce87f57814e0df07f003af6fb7bb62110bf0193446b0ba3218051b8183c06291ef87cdfb58899d018a87e000a93270549dcb44883e49e1db44b87b003ac3a87b27aa5e2060e11c11b07060897a0a8c18641293e00ba652804ba56fc03a63aa22706281ee9ed93064ed5b92e8321cca010e8732804bd5eb9e9818343cee865e47a05e6006540504019500c1da65409043e0ee456e906a5ab060060ecb191b4dadf93f59502412221ad00dfc881e84ed51a5df418797b3060ec0254c8810ff060e0eda1f29968146bca9d43b05efc21845aa0618803650b31fdd65f43b0469c01fa777ed6f43b07fb5902414fb5b101fc8192b4aa53e2e777843a7f023f0bb2242750e25b6539642a05b9c182101fc0dd07d4186e7a87a40b80b9452a1df1aa04e508818ac3088860e0 (cond (Nat.blt j 14) 0x16e647a064265672060fc1d45ecc43252c4341330b522e063804188bc03b509412fc62d77b4af0638694f486c167e1734fc00fe4ff4035508c1229064062c13d9a90da56f80060e0fec1c9d9c18274a123166d0706f91d49c2c1b844ec6a0247f10be003fa063c0182a23f060e5ce8182643617b060c8019084012e62e500fe018ee060a08f418376be17b764060919a81b51c99b018f247c6282e317a0c9721805eddf94d925ee90a81062a99f96e08840060c8fd49c81b1d84182147b22b66706a063ac182523a060d04d596696bb4931a227f065b19f515ad0a3362065e1b956dc186b62910ccc321d4e0133e10192f1824781622f12bf2237b47ae2b41632660018303f327013306a6677ff4792296655cf73f0685ab0a13606e3061a5d4e50ac127c065a59e96d1898cc0cf0197500975210430e875380418e6060808d4182f34e205c47fd7b09e4ca003eb7fb631374567201877539621a05de1d6e98a810db7538049880372ddc13a1c75d42b049a0994400fa4f95fd5a9d8acdb818bf7f922e060a18f5abcaa45e48f90b48c018212672b42b67a32b5a75d42b05dcbb3f69e8175ca62a04984006088f949891adb8d3bdc7317f11fb63768581aec18bb7f522a0609049496ab00da9430403659041062f5fd45c0cc44065a9afca8c308590ab96fd09c5b403e26366a872e4665f22ad 0x133f0e2711c800c19b3002066d001c2067c98955c4600187d4e61ed3c036908c10604bdc64d42b04182800d642304196f3684a301d151a8b0678d2f8bc8ea42d5ed10b818e8513063d19e0043b7044692819e26b77a74b54a366b060216e418ef5bd52b6e30b60e87218050b319750ac1457ec18f13a6675010e191c19bf4f83f4062b8193e4fc7a22e22801d500c17a347f27c5b50628549c33a467366d33232ea75c43b04cac04332b2435584066f13d4fc4727a061fd1f56cc037108c12be066adaf01ddbe9e812e89a8193a6b05b05f6a73c42b04fb599c18b927037127910694ee00064bcabd0c934286ae4b800a87430462bb066a1ae4326777d6f747932e2fc2607ef47346f4711e1066e8298187052126e27637e37f061ed7cc68d994ed8dbe9d710ac1002d826f33003d2b02d40319094116d4b73fd73b1e97b553d5336250628cd94bc8ad80352a92b85b16f9ac10e8b152d8ff1ce80371954153b73d062dc7a7719502412b27f45ee377060a199b19750ec10638401c26ec4600df880423737537212a4ff50ec40964218057a9fd8dcc18ba0609828a99710ec1661062f4042073453414feb2990824113c009fd08833f867e4a823876e6e847c46a2ff2ed2317e07f0464066ac18b60774364f26aaa65c42b04db978c0420060f4ff09f4581299bf94a818f6060b0183007723676c)) (cond (Nat.blt j 16) 0x1067069c509802150d0116c06137c7e5537063a59ec2d4c86014a45aa5ac5ae0eb8518043ae14a011b12f50edb75805da5547f499bdaa4183b091ed46800620640724b24612fd0ecb75805bed2a51b418ffb5c743a04a1d08edd318ac10eb7438051c3f72a5a41ebfdc7a041830c74d62b0404aadca96090418716adca9d64b04193a0019c18f143ba74c62b05babf72582413f8063d4186b6a985c942a07727d92c10144a27360cbb51e90fbf7258a412a843501ba10c0ba8bb407ce47f0c8743804321cc601639060a5fb50dd88681317620a044b8047a47625a7e072e00fda65058d59bdff49aadd358ac13eb060f99f12c8192a0165d1dcc46500a964305f89cf1ba93892f9a98790d84aa41836060d0321d02010639c19fe461a85c43b04ac418a42bc2b9062cc7d57b95a8390afcb8509001418e9004063b000c197700673e00573f0040618800c19f0002067c402d1ac19fa067e07190f4ee0186d061ac1869063d54bd4ac19710638420648c50632a17b70e06a16bd362061dcd8109d1e4d9962b0062d40291991a8b9c19f714edc1870063d8186e067e4643c067a5a9818620618039418439818f22650ca653805edc6c4fcd1dc18757ad12e66f063fd4cd4c6a7194e810ee0e50629d0b89c4b9801c19f4008743404ecc1864526062f0186a32b067d43a1d0a014370c874280418fc (cond (Nat.blt j 17) 0x41ae02f33f406af9ffd2a418a97bd061e4186146f4f72ed067b5f94b060c418cc88197533753d2019350ecb84804e992a612e58e8174b963a051a43b6dd20146d13b46fdc75329051b43b1d520113d002d148818724fa4be0a2329065b12db29d4ca410feb848051a81822468463002b42d53fc2fc2c0b8c19e37bb062ac18370087432051883ae10e014a84a5291f8bf419290feb978053cae3195281dca652904be52b800a70b80b94f50a83760af4f906ac0b8cf901aae7ef479061e598deb4186906294183141d853852fd2a419f30cb754804ca43fb2120100cb8420420b143a4a10cc90bac187223b2ba326066e9ec804f50b50a44f13726e13dec4bb8c8c2e995201528087541805505882c1087410805d258c6811298f486c1da6310904186a43162667401d6e98e8184ba63a050d50b90cc00aa0a94ea4e6079078192e003b2e1814b54af06c007643205ad1a91fe1e911a0e2e1061a0bd9d0e486c14fb42c0c8754805ff80064a81ed2cc3ae14e010eb854804780c91ef59edfe5de5ed418f50620654af001d41c12f81dc19270784b0069ed0c05dcc06c3a77f27f02deb031c03b2e1014ad4a71c6f9dddecc18c0072075560063c91f2e17192c12e900ca93307f724ca412fe471012e01c5fb018e81159216e992817b92e34a185b943a05f9018f23ea01a324001b81981ac18fd 0x17264f906688fa0fc7fb299641435063cdd3298a813363bb1a2063b13d800fd567779064d5cad78401240f40fc0f51265620f855c9019e67224aa53472006a6fc061f81afd0a507d0ec8648041aa20ec874804d98d063b818ec00a652504947b15cf5a8ea5718ac10639819a14fe092807895d8dad4a0f80008efd4a549c1a85d403693b317b7800ef065f03fc3c49c93b818f7063d418f35003b59501562064c12c42e4cb819a8ca9d65b04197c4f9caed65a04ee8cacca8ebc5d818e04ea01950c42414793c18019c7062b06063c94810e5486813b70678cd883065e000ee0e70f85346f447c5266f271bb92ddcc138c19e247035ea9c654a051d81976da6520907f59482410620ca6548053e8cf4ec800e90e20f36ef4776e906bcccadcad1c91ac00e00e23af0e40e8532061a91e01c5480bac18be062899f057e27e466c4c193e062b818344ee06098ca0ce419f6065f1fb8ca920d2f51c5846ac65d21b05c8c00f00bf474473329478dc65329051e54f400bc0ed3ab52e0ee0bd06d581ae52f83f906b8c1824678061f818ba061993f06062a8c9019f27ea143a51c92e40150c4c1683b595201321653d21b0400ba52a0b9526065bc19624aa062a9ef8187a470060c8190c8c197633853e2419360cea12ac4151b464721604741d1cc8164002dc2e43a02fd4a42e1494196e068441961))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x12eb0f785ca64a055d8ee50b8016e5af13d5ab066ec1aa947a061d41a3b36852f063fc186306184192f40bd4ea824f74f9474062fd4c43d53d0013d16e13c538754921b04981df439d3e43a1d0e014e47a0094c11c54bc3d83c4013b5a7067c019b70087532054bf69d50a41e8fda7a043fa14e011821504201da6410905d6e992810f23fa1ba53adc7542905084ff86f4057e3ff0e8854ed2b04e8818fd016804fc4b8ff55f11ac18f0335339060c8183406198b0c39948418b0066e1ac1194b8d4c13a8ec519cb952e018fc7743a1001a7e13f13e13113557f12d3fc46a061953c8c068ac2f82ed3e0183753b061cce94752924192b063bce98cd019e9066bc32a16e592810e0062b0cd518d4c93a019b246537e4b6063e9dc8cec012d12bca854290729d50a414e0520537621a050fd3f53f00060cd69c01d50801338004dc4ac4a44b44942d93a4186b5334ea2440b34e152143d0854218057faa5318ac1063a418fd43c76d4ad004c848c49019b112a1341265740b30ab401ab106cac18dcc1cc948c19f42a73c1a3c068e03b594a017350649c037195c1062e81924313943a74c52b054b419bb2000ff1305701243ed56c0097421049c41b3172b4b3065edef4553733f360fed510904ab1d2e98a81a62d51b05ae13ac19f6003e83ed5ad59c1a61065ef72a59641066a419767ba26c (cond (Nat.blt j 20) 0x1fed960907b67d92c17ec225069e801761a717d1a65e55e746417a17b067cc19ab7af0076320041baa06dddea8ce05c4400d9643041931060e58fd4bc18374a532f3f41e923b7f95231f51f7017886885d85e979068c5e118c48c3ec2801b21071069c0186c7a638d56e281a235a018306dd5ea0fe0cd802a59141064bc183762f32d52d3317f70668d4847cc7d4197f065f4cc90d401700689c5c978819ee066a9ff019a8066ba5d7592c1064c5e53312f4375661f7cbed97a05598543e43b1fa064997e9f901a72005b45bc5d419eb06e8c1af506bcd69419f743d4ac0648d5814ccfa1e8def54c5f8cab019a5564069c72bb592815645f873ca42a047dc1a61438c75d64b0405bb16916b0dfd419a5132064ac1a2552da75c64b054fc016f1785b916977d32b06495884ff94f9fb419770688d3dc6a8016e5b8169065069902066a9df81b7c06181de83dd7a98898b8183a065d819a073c77c06b9858cf8c19e45ae5e61b81a05ec065c97c0016d17616b5b71775b30f60640698c183f77900653210418ac0ed0735294a1068061f1806ab019e6157a1af99a818ae00754300401d5088100954300482f9068f4b9d79c8ccb8cb815e419f24313bc005c45c85985a05816b81aa8067894941911f43a43b94f0476876a5244780ec8538053edc6396f32e10649419f04784e97a9064ec1935 0x71bb64a815bc3683f65bb066b65d7192c107700d9213041a7b0ba7508056cdd65882815b14f21ad5af4325b0006f86ed8b06f17a189018e4064d1fa10941a78066e0197c4331ac1b1437620a041a7543012a064bc5a15c616e9d2817f408543080401e86286241e7069946e86e06dd2941953cccf4037190c100da6430418ec57906aa00259500100a6540040319500106a8c1aa1069fc830c9941e5f195281069b85068b96f84a0032a54c10e5069ad35b07e1fed952907f7254a415b95b3120001a3b5fa5fe1ad1be47b32167a06aa1312b97d654a04036a54c106aa32f595281625062b4ed1edc3a54fccc9cec38c19b1066bfb67d96c13ec7a43eb0ecb43805a006b06e06a17d91d57e06b86a97d02a81ae006af1f91ee819aa53c5a72fa00d965307fb6596410a64a806980cd02b5d81d89d916c81aa0068882b15d418645c19a03e70aa006906d51c869c6ad7d52066e5ef502f1216c4406e99ee5d00d6430059b9ed803550cc1061ec1a7f006846886917c91bc6a0f156b819b60ba7428041823168064e45068edecc037194c15a9f19528156406784046b5ea17c17e5ee1a4068cc19fa201820066d81828066d3fb59424163b064f4c90036994c153e7325710c2064c0ac5fa9fc0ab01a7e2ad626668222066f95855c8abd1462467348991a80066c420f82819bd560017a119c1a27)) (cond (Nat.blt j 22) 0x54d8c5ba0fb2a36f8067d1ec8066f1fd069ec1b694285ef066fc19230648419ef1b70ba6438042e9906010e10ee0e32b95ef5f15f0019b07ec1ab1069e01bed060a0196a4255ec0648018fe067b1d986996c5bd0da46d019222ba1ee007e47e99ad8941a77063cc19a3006543504694ae020609908c19f6066e818fe063f17d45842ad7e85cc5d05f85d401fd2291f96696650668c1a750fb5ad5f85f4067d419f3067b418277f95f77ab06ba41ae706bcdea59b44c419fd43b43a0aa00dcb75053986f8a890d801fb6651f62271f54e406a916e83e41fc72018237ff2a408743080432e14e016ed0f052b5ef543960b04197e06b901ac1a401f56611f71f21f106a8088c7cd3802801bdc36f5b60f500fed63057f8c07afed962907fb650a4106189ff1fe16c89f42e9c86015a35ee06ba4029d08415bd0679819e21b95ec06aa01b625f6122ca9d62b0729358ac10ed7538045e01abb06c86e17292c17f8fed92090439178dd5364ac1007d92d01d018d488db100835f1007947907b07d8193c07677c57a5e0066f178401e91f44b21e71f56351e31e56315f107206138d8418bd52036a3d6a039ca5790c1a7f36543c0f906afdfb569c1ab55b41725ba7f3066fc5dd6fdd5298ac10bf007c87947cd8cd2c078c785f3018bb217895dd7bd8ac1c13f8da0d063e56981b631ae066ec037188c1 (cond (Nat.blt j 23) 0x41bf50e95ff5770a553413e1343e13b83f206ae1b81adb2df596c1064f519018390619d7bd1f11f41a3f09fadfb45cc1b35008e49a949c18665ee3e1068c018a25e23e262c06da1dd0023c6a723e23706fb88e08fc8e41aee26923d52606b983981a1a071897dccf87d001d4c8011c1b780e00682ebfed932905d4a582c133606188183c061a8036a4cc12275e963477b77d0b85208047c825f71360652e106cb988c1a2c068a18c88b58f11d53958e87cc06a15202392e60619c2e81a69008d53fc8c08c48e1a8931ed3375f00bf06ec8a06eb01baa064e818ea063a02f4df803718cc12ddbee1718ec1b75c63b058e4bb41ab10eb8508047a87ad2fc021d408100875120403fb2d811fa06f5a9060dcdac7a803190801060f81c232254b7008e08a13d99d41c32086c8197f070b0e3752e4008ac8e08b93d48988b41b6e06aa01aa432d5e67ae1fb1cdd25d758ec12e50c276d15fc5284fe01ab6001abb67622c63006ef47893846f87902dc18ea1fd060e8022523523406ae87e0b8d8bd8901aa15e856000a7423041932081bbb1e04bf1bc1e20b51fb008cc8a59bc8a13c1ea401d8c88136e2bd34af9da12ec19247b643a620a04ea0022f22467066c4ed1ff2301fe0ad3c1f178d4ec4881c253a506598db01acaec1a4df1b381a7c67a2865fa3b86e606be051f30e55b42be0818285e2 0x40083265066f800c9d44a800c1b200046a50036b000dc96704023f27052d2666b02610ed21b884071d01a74758742a048081b63061d419373bb725064c418710e03e46bd6bf061cc1abb23a4ba014adaa9ab82183ac1aa01680e20e30bf72a6e26bc06d801aba062c819f2373001aea26c26152a6a96ad26323c26d15afcf80021d5141)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,false),(889,false)],[(2782,false)],[(1709,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10b800ba98204013c00cba730400a300ba8720400b500dca6304013600cba630400b100da9650400af00da8650403402ea188100d00db7650400a900da76504007600d876304007400d876104007200c876504007006d00b876504006e06b00b876304006c00a876104006a100261d941001a0000007c1009876304006e00eda550400f700cba530407802e1d5c101c00b87550400ba00c76540400b800a765004006200eda450400eb00cba4304006300ba94604006100ba9440403802e1d1c100c00b874504034021d9141002a001d951810029801d951010029001d950810000002fc100b8735040000000f04021d8d41001f001d94d81001e801d94d01001e001d94c8100000037c100eda250400aa00cba25040000008f0402ea49010000003bc100da62404006b007652204006600d432504006400b432504006200a432504006000a4321040780250c94101c00843250406801d0c94101800743230405801d0c8410140064325040480190c8c10100064321040380150c94100c0054323040280150c84100b00765160402401d94481004004321704000000af04010c84c10000000bc10076502040500288414101200a2101040400248414100e0062103040300148404100a0042103040200108404100600321050401000c840c10000001fc10032101040000005f04000013c1 0x1009d194c84241009c88ebd0c84241009c08e350c84241009b88da90c84241009b08d1d0c84241009a88c990c84241009a08c150c84241009a43fb722010099c3b72e201003ec3fb66201003903fb26201003889843b726201004803fae6201003f83f6e6201003f03b6e6201003e83f2e6201003e43faa6201008d43fb71e01008cc3b721e01008c43fb71a01008bc3fb71601008b43b721601003b46902ea61601008a43b71d601006802ea5d601008943fb712010088c3b7212010038c5e82ea61201007fc3b71d201005d82ea5d201001f82e9952010078431d95201002e45c02ea60e01007d43b71ce01005b02ea5ce01001d02e994e01001c82e990e01006d41d950e01002b45902ea60a01006c431d94a01001a82e990a01006b41d950a01001f4369cca010018c2e9cca01001882e98ca01006941d94ca0101d0ba75180401a10765418040682e98c601005f41d94c601005ec1d9486010140ba640804017707654080401750765308040382e988201005c41d948201005bc1d9442010069403fb71010068c03fb70810063c019800606300706800724018c0053c011400dca730400818000eb17700edca40400e900edca10400e700edba104017000dcba104016f00edc82040200372a0c100d18036a600100b00ca9800400db0045000c19400ca0024c0102ec02ea61010000000fc1) (cond (Nat.blt j 3) 0x100dcbb550ca4100dc36950ca4100dbaa550ca4100db05f66150ca4100daa9d50ca4100da25d50ca4100d9bd950ca4100d929950ca4100d8a5950ca4100883fb6e8641009dfb6dd864100baffb69064100dd372e9064100b9ffb68864100dc372e88641007d3fb6e8241009afb6dd8241009bfae5d824100ad0ac7ae1d824100aeffb69424100d9372e9424100adffb69024100d8372e90241003ff7259024100aa098a61d9024100abfb690c24100ab7fb688241006effb28824100cd372e8824100a9fb694824100bdbf90c824100bd2990c824100a87fb68424100cab72e84241008ba61d4424100c93fb48424100c8bfa88424100c809dfb688424100bf8c832e88424100bf3fa48424100bebae48424100be2a5c8424100bdbb588424100bd3e988424100bcba988424100bc2a588424100bb88f21d88424100bb3f948424100babb548424100ba37148424100b9be948424100b936948424100b8aa548424100b829948424100afbf908424100af3b508424100aebad08424100ae3e908424100adba908424100ad3a508424100acaa508424100ac02ce6108424100aba9d08424100ab25d08424100aabd908424100aa29908424100a9bd508424100a939508424100a8b5508424100a8295084241009f995084241009f2a4c84241009e829e60c84241009e29cc84241009d9d4c84241 (cond (Nat.blt j 4) 0x1012f9486902c1012f0c86902c1010a0dea1da882c1012e2486882c1012d9086882c1012d0c86882c100aae14e582c1012c1486582c1012b9c86502c1012b1486502c1012a886590281012a08658c281012988654c28100eb21e50c28101289485d82c101281085d82c1011f8c85d82c1011f1485d02c1011950dd942810118d05d9428101184c5d94281010fd1d085d94281011c885d90281011c085d50281011b885d8c281011b085d4c281011a9085942c1011a1485902c101198c85902c101190c85882c101188c85502c1011810a0c85082c1010f9098c85042c100d8fb6e5da4100b8bfb6e964100b83fb6e924100cdfb6dd924100cefb65d924100ce7ae5d924100df8defae1d924100e97fb695241010bb72e95241007b77259524100ac3fb6e8e4100abbfb6e8a4100c97b6dd8a4100ca7b65d8a4100c9fae5d8a4100db0da7ae1d8a4100dcffb694a4100ff372e94a41006ef72594a4100db7fb690a4100fdb72e90a41006d772590a4100cf8be261d90a4100d97fb68ca4100fbb72e8ca41006b77258ca4100cd8bc261d8ca4100bba61d4ca4100eb3fb50ca4100eabfa90ca4100ea0cdfb690ca4100e98f832e90ca4100e93ae50ca4100e8b6e50ca4100e832e50ca4100dfb6dd0ca4100df0af261d0ca4100deb7190ca4100de3e990ca4100ddba990ca4100dd2a590ca41 0x1011e152e98a81011d9cee98a81011d16d90ee98a81016d10ee58a81014d61ee94a81014ce1ee54a81014c61ee90a81014be1ee50a81014b61ed90a81014ae1ee8ca810169990e98ac10169190e94ac1014a11ea1da90ac1011e21d690ac1015f990e8cac100eb615258ac100eae14e58ac1015e0ece10e58ac1015d9d0e58ac1015d150e58ac1012ca1d254ac1015c0eae10e54ac1013d12ba1da50ac1012b21ce50ac10129e18e50ac100de614e50ac10129a1e594a8100ea60e594a810128a1e590a8100dc616590a8100e8e0e590a81011f21e550a8100dae1658ca81014e150dd8ac1014e54d90dd94a81014d10dd8ca81014c90dd4ca81012d92ce1dae86c100fb1cee98681012be1ee88681012c108a1da886c1010821d6886c100ffa1d2886c100ff21ce886c10118a1d2586c100cc6152486c100cbe14e486c100cde10e486c100cd61259468100ca61659068100cee0e59068100ce60e55068100c8e1658c68100cae1258c68100bfe1650c68100bf61658868100cbe0e588681010a21e54868100cae0e54868100bd61650868100c9e0e5086810138d0dd94681011911861dae82c1013d1886e82c1013c9486e82c1013c1086e82c1013b886e88281013b1486982c1013aa486942c1013a1886942c101399086942c1010c8e921da902c10138a486902c101381886902c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x61da952c1018ba1d6592c1019c98b21da552c1018aa1e595281019dfb6bd0ec101c832eb50ec1016e71769ce81016df1369ce81019dee7698e81019d6df698e81019cf17698e81019c6d7698e81018f98ee1dae8ec1018e61d6e8ec1018e98de1dad0ec1015c18d61ee98e81015ba16e98e81015b1d6e98e81018be1ee58e81018b61ee94e81018ae1ee54e81018a61ed94e810189e1ee90e81018961ee50e810188e1ed90e81018861ed50e81018895d21da90ec1015ca1d690ec1016e21d658ec1017f16da1da50ec1016d21d650ec1016ca1e594e81012ae12594e81016ba1e590e81011f616590e81016aa1e550e81017aee1f90ac10118725b68ac1017aa1db68ac1010f725768ac10198310f68ac1018fad0f68ac1018f250f68ac1019d32eb54ac1010cf25b54ac1019c32eb50ac1010bf25b50ac1019b32eb4cac10179ed7698a81018b9d0f28ac10199aeb21ca8101992eb254a810198aeb150a81016b16a61dae8ac10169e1d6e8ac1016961d2e8ac1014de192e8ac1016861cee8ac1017f250ee8ac1017ea10ee8ac1017e1d0ee8ac1017d990ee8ac1017d150ee8ac1015d61d6d0ac1016915ce1eea4a810168a16ea4a8101681d2ea4a81015f952ea4a81015f1ceea4a81012925ee98a810128959e1ee98a810128216e98a81011f9d6e98a81011f212e98a81011e9d2e98a81 (cond (Nat.blt j 7) 0x7aa590a41a96e54b05de99cc1d9086015b00019772fea6c101fecfdb8a0406f3edfa98a0406f1ecfa98a04072bdb7ea6b04072fd97ea6b04072db97ea6b04077276fb87ea6b040723db7e96b04076e87edb6a04076c87ed96a04077b3f2e769ac101de5becdcb7da6b0407776ff5bbc97da6b0407756fdb97da6b040773762c87da6b04077176073db87da6b04073e87db96a040096ac067973b738b87ca6b04073987cb96a04009ae0076473673387ba96a0407e8cbaed5b0405a7c96da5b040761cbda65a04073fb9da65a04073dc8da65a04073bc7da65a040739b7da65a04073472387ba95a04063c97ba65a04063a6ff87ba65a0406fd87b965a0407b2cbafe4b040725edaf54b0407aecbaed4b04056dc96da4b0406f6876da4b0407a8cbad54b040567c96d54b04063fc5da74a040563c9db64a0406fdcbda64a0406fbb9da64a0406f9c8da64a0406f7c7da64a0406f5b7da64a0406f3c5da64a0406f1b5da64a040772bac874a0405fa85ca64a0405f875ca64a04076cbac764a0406b66b3876ba4b0406b1875ba4b040663865ba4b0406b06ad876b94b0406ab875b94b0406ba6a987ba94a0405e185ba74a0405e097ba64a0405be6a387ba64a0405bc85ba64a0405ba75ba64a04067d87b964a04067b87ba54a04067987b954a04067787b654a0406785ea876a94b0406765e8 0x5d2d94e816aa0fdb74807fa994a410b2011fc2ffb6e58a410cb974804cac00e66ba12467e6720e406d0098741045e5b305dc62f36250a4079099446d52003b83a03f84906901d54a81fe59294ac16eb06c6a14bb07a1a51a7fea5429076e7a96c1003903a85c85d03f8021d09416c01d0848143c4605fe00a65030432e50a0156c0b217e0fc62ea96540905bac00ba0614706660b850558ff90e832e5ca010096403042b802e59101005c03c03d060f61a63b6e7a9ac132d1a1ea6542907a990824107542080400bb0b5db9ea4b07b6e50a41db9e54b07b6e5964116d0096423041ad7a17e9f2b832a6f85607892b6002ac2bc2d439526634616370a90097641051985e04e84d3b6e592410fdb72805aedb9409054ed29439c02e5c8813ea64321c86016f12af952a40b0400a30a862f0a1298fc40790fc87080461c4143884d827b91324fa4bc48fc000a10a60ab0a563d07762d07f00fcb84043f21d6010bf0fc8748044f9963c4e41324bc0b80fc8738046ac3f21ca016ec0fecb88043fb6e2010076436041d90c20121888f381d8c860113bcb9e54b0658e94ac1dcb9529072e7696c11ab439520a054d0007b0750670b10ab6791e1a96542907b6e5524127957f6b1965a42b051b06903e94a01d508601cb9da4b056b09e80a95430907f950c24112d00fea55072e7a96c1001c3aa595241)) (cond (Nat.blt j 9) 0x43150c601759431a0475ad006819e0029884c1754962b0599031508601b94ea2b07176e5281005c1bf05b83df6e7e9ac10a75b1077229005b9be85b03d5c994901c9f06a228105903982e832e5d601759643a056c0016b16f6f716906f71d0dc8c3a43c825271fb1f506e5a15ff56936514abd1f5118016a16e17406622a5b01fe5a86f616806e6dc0c87518043adc8439c3c03c43c9706c75b962a05d6e58e8166975b621a04c56411d6e90e816a1fea43090448dc88484016775b643a043adbe82cf6dba92c175b942a05d6e50e81c8fdb6a059fa50e882c10c86438043ed7f0bd80165062b43b9d6e90a81963a42b0402e5948117a00b6324041d8c82010fdb658076db90ec15f8004cc4ac3f6e12013802e1d0416bd12f54321d4e010c8752804d6e70ad382d9fd56dd6ad3f43df6dfa92c147e0c8521804c958b54dd886810076210043214c6010cb72180429616d90e81db7e42b07b6d90a410e566263a332168004944bdac448c90c87548040321d5010fdb85805ae82a4183528f695a216e5928175b964a0432150e010fdb75804e813b000fd0f71276b56a90fb0a413b60183000c874204321d06010c8742804321d0e010087545040325d18100754120401d50881007643204de018a453a6260054211043250860106400b9640043f6d9201edb652904712fa96532907aa594a41 (cond (Nat.blt j 10) 0x55d9be3aa5902413decdcfea64090478804213ff16472f00029081410cff55c45b401f51fa1f406189e9828d177c1ee061805d9a908d88c8029900c1965a40b05c91c895b945d9028118c16928edccfd3f542c01f1061f07d87c0e00a764704b064c1e85ddc7a4183b1715ad27b275498859fd7fd7a48c4cc4029d00c1965a43b0514210e70a10bb53f0cb9658042f216e58a813b3962a40b053d945d882810c85108052ea16e486816f9cb9d42b0401e11eb1e5060cdddc1d003f72d8176c1be1671b661f98e00a96470402e59141eb9640907ae590a41134b96ea4b057c4c842e41cc2b4192d5650af19f115f49943fae160166e5b81fc3b24ec00a942305f7836ed006f14e05dc4d1bd0eb8f919b07e93a9bb1eb96e42b0401b05765361750c97218044c5bc6e5f90ac13e06e81f60018ab7a71ad7b9009764304026190410be0662ff758643a04325d0e010630ad17beb97429043214c2010c85328054dd08281537642a043e001b371cd469ddbc1931eb9632904ba82981802959242bc2c062260d8c95e93e90a960aa44f990dd886816a9005f0a0e05f83ea3c02e58941743921b059f001ad1795e7185bdd8470cb9738042f17d0025d0c413e55b7211671289006a819260087546048e57b4ecd78dba403aa594116a73c0db975805d65086811dd6588681b96ea2b059a990e886c1 0x401d50081954a20b0436e55201eb95329043254c201653a20b05d2594e813b61a606663e0e6009ac9d497f3075321805ac1fd89a04eca90aa07c4aa8ca836e5920117c17d965a20b047170edb95290418af060956fe54e882c117d0c84308048ce12e54e8164026726d7ef2610a3066067b59b511019bd669367161160065f0e2310aa6036a932316300c87440459194e469d98fd9b73671e74026126b2650a10643cc22f0a80e47ff7ed23f00a64230419ba66636413e1e20a26621e706080d16d0651b5a9642090459c1986c440b3537640a042d2592882c13f56fd009818f81d90c6011e485b943a044cc3fa50e886c16f97293f3b64ea2b043f723fada81009819ebfa990a410b9643805fc87c4023d7bf073590066f58f419782317f37f90628cbb4ac4ab4aac4ec3843fb1d2010c842180419e1ec75329058f058c0321d58112c0b965480426224b01300b746c0a8730008dc1d03fae12012e884b962a044b43215060172c4ac547631a0550d886c13bc0c8431805bee12e58e81963a21b04022e22276676e00642130419a1060a4af49edc95eac4a803210d010c83218055ce0ee58a816ac0feb8380401fe22879ea87f0695ef819a4060b02e590a017d20c764380401d909011bac7db96a0419e273aa96410904197533f0c87508043d82c03a819b3527641a043ac8145cc01d88481)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x13ad22a654a21b04aa1ce55068113a00ae9af0984187a0e11f700b8c19302bd06194adc1dc6a9bfd328189eb5de50e459432f93791e153d0096523041b802e10618cad41d46a1bf4e8c183f06e2f5061b45a818672ad1682403ae54c106800ed95705ef418f7060141d06ec6f4206a3ff1ef0af6a712f03a994ca414c9fdd254c6811ec00dace844e5c9dd00ad0ae8a060f0ab81b8685bd8df0bb8186616324a98587236e568114da519dfe5395bcc7c898da9c4c89ec8afae550a41370061b04b47b5152237e7e07240c954380593fd13511dfdce548681424005f1184ba41a86c86cc1a2f52f2119def567210c873180482401d4c4810a34eb3f33fd25dec02b243e2e62e83680671b052c7ba1bc1818660a21bf46827607d00ac5bb418332a50651782e5060f4b43d08b9cd9c1986bd4adee46ec5061942846f919c9d41f002b0064dc5dc19a7060b9d853ba2b045f10eca2c19a26eb3712e3181906b54a401d50c017b63dbe90dd486810c96548041f1390fb0fd994e886c177300aa8ce8d89fa9b908d048e152e8ac1060f46846f9bd6e5ba96c136e00a9c1867064b818f42a1060a49edb16e00a875504032a1441065e0032614416e03660608912b42b8060c04b402e9490100ba62405db1ce10a0029484c1123062e4d26d128eb965290433303660fe6ec07543180400c8740805217b (cond (Nat.blt j 13) 0x127b942a51b049e0033233c336062f8cc03c088c33722b9063c81ecb943b1cc04e4ef031d9060100cc0ca8ce8cd1f064f85c818bc32e0ee22136e0c975380419a1063947885c0ad818ef325281a683fb3bbeb9754904f2a67e272c3700cb9718046b09d402a500c11745666702a85a0060f8f0c7521804190340183f06b8dce5086810e10a1411c80719520a057e8321c420100cc0ca818bc00eb96504bec18b13230e306999406aac01d90c0122c064c85987d4d8819761b7165062d018e4068e4b8c1aec061909a403ae50c126a00ed947041838069d8fd8e064c831d50a01eb96549069950424160727b57753157316316516a060ec5f94adeccd8594a902c1634060c82d6d9790ac1b95e42b0594e90ac142f739520a04b019efae550241ea6540905ca5506812e223e00019508c106188f92e5b952c1355ad9c49bc02f60659c187e2f00b01e332c330062a018a2062c9bd1a063e07fc3dc2cc183c1fa6f037e2a664ba04dd0f832590e010c873080419c9d00321cd0100753020403f261014002590c814a40cb9438048b831d0860123126600c7544071f6e56816c6eb9650906596e8ac1c96fe5b05984192719fad6f6e5394ac1011ec18795373b37f5739230a6542090562b02ae317420a0438c580320c4201560ee886814377b100b88ad1ec9df90f81e432e54e0121025f9418ff068 0x5aa4037a3a0063e1c89ab11a97d96a258e902c12f16f900de0df81920372288b09c8ff9dc96b10f06f1ea12c819e46103b6060a01924732064e8bf8314c860123b471c5d973a0717658e8100a6325058ca902c16a1086a8e1ab0628c6b199401f463c064f06ae5ce90ac1517320a04036f3753f576977f7ff06a88182300654030418f63683a84aa5a414321c82012e5007520205b99bb81ac5ed94e902c15bd065fd2bdbdc1e459c036b37036a3f07645a077a4a63a4066d8a00fecb604e9cbaceadfe50bdcac18f1363063d4192553b56d6776790669db2f8068c7d965a0403b65941141879061dc1ab7d96e42b0759790ac14356315736770f80674a9c8d653a042dc284300da4d8cdf4fa5fcc189cf4bc95e5dcd1fd09c69c1af76370f60654a70b6071317520a041fc0367361063a4cec3ec8b8e37d08f9dfc5cec5c0bc1aec197f2b967156542772300d9818f00c0372e4410639cce43e41a7c06a06b858263065a45f48b0be8a88187b27c56900ce8d90cf818e63380f822b2cde81a7b06906b817262065a05f0dd0b8418fa10ff832e54a017a5061a41961065ec9fcbb1cdcf8cf94be031d90a016ba061e04fcad059803373610662032e58a01060e00190858106384ccc3cc1a7606aed223d3f52263752f0063cc19631772bc063d4406684196106bec4f0b9c9d508ffa9442412f3)) (cond (Nat.blt j 15) 0x14e214f0c431080478cf531620b05d925968c2c153101a906fc68819e073e32a00fbc02a580c10676f2065c0f8819aa62472400a9625047f81a2b6f3007620004bd59f8507531080577ed00c5434052f8af4182e29b547630a0403e3431720b049982e90c601060a80290c1c10cb8548046c4028c41414e385ba31a04800a6305047d06bd05d8c2812b30c8410804029040013f2674651a10b040068b0ef1606abdb064f8ec019f67322c784cb8580e295f1fc11d01b706ec30d06080966e15a1294ba4e8631a40b04f33a075430805fd91f0325902012677b71e36771ec00ee0193e065d01d0c4201076310804314c42012331a76d3e4d001a243b4064d8ea1372a326574067b86e4029080016e3341aa60076402044d91a8029500c10c8540805981fd019ec0764208041935065947e4c1680054302049d40290c14142f4b92f20c75438041d5042010f833279906902c123b6590a410e066300e8c19f8067d419f23a200ca856041a7a1819ed06164192937b323064b4193d00ba644041aa906a9c03ae91417793e13bd3fd4231ad13c1e36fb33a1f25ed2f7062cc18b1062bc9b003214d015705a25624fe3b82e16ac6ae0a01a1066f01c02d574e2643c59a8c5d902810ba00df0df41924376060c1181088182c7ac7766a64b61e05b0389d89a89a5ba09b03157a832e14e0126e56f26c (cond (Nat.blt j 16) 0x156a531a40b041831479069cc4e7b50c42411e9526768664010d50ec19bd5d1950bccbc19e106ee418774fd553ad2a4e00a654504cd8ce0e00a6507041a3f6b37a77a90065205040294800106ef4029948c100a4300041dc1be9dc85329041822194c94e80294c0c1069c4cf06a723659681085310807b658ca410766f0001aa2069e50950bc19b14232d0e4c8c186b4f124029901810614be32c6a800a650504019481c10096200041be34797791bd6bf3a80e500feba504cdcfa019e406180706ca419f013117773ba40a05def136dce8158042706ab4186323322f643a40b058c88cc1b81b5cc06a81872068f93b1fd80069e02905066fc19e1101ba90c1ba30668c183b0a900ca64605b06c8d1e01a48b003fd423081a310a20c1a690bd0b506694fdc19a9066fc19ff3a222b07777923137566d5ef7a372b2ed0a41b03a30a75390682b17f743b22d1ba2e12363b80a96e7064b42e000a10819a43f607b1019a07aa067f889c0007643404182006df80069bcffcfe81e01e41af272306684fccdfc19089c029900414ae46c44bedd9879046fa73684ba52a058f432e10e01001a6b3f53f63fb065f4fbd2ac5fc029d00412f82f6468066d91b81cc1d01aed067802e9486012e300a532105fd0a0782622e55e65ba4aa72000a620505bf4bbc1a00295004100a5305053ec3f0588029cc141 0x51e819fc46e6f43781c1ab206681ae03e41a20068d1212e44196c00d6520043fb54a01210b41c36101aaa53eed5410907b65942414ba7ea6e43e8011bd1d43d019f74696ef37300a9657041aac065e9ac8b110a41c3206fc10063f81bbc33c4f6060c85b1af9b80f99fa819205b617c0c87328049a4c9d50681001abb46b067cd195bacdbc19f7068ac9070afb65842416fe52012a06706ad819f800a64250419af006542705db8bc001d08401533063cc19333bfc96ea5b059a803a94941011901a2400dc9610419eb43d06ec4cc41aab07094192b06fc5b8cd9d3e41aa106abc19f1067bccd4eedacfb659524146cc96ed5b041a650629c196b0659418a54ff6735bf4ab063b5cb5ad56a590a942c11b316e17c17d011810fd19439019e743906aacf841851bcb06984f909b42e5eecedd8c5db43060cc18214674002995041069f01a620658818a24a62695700b61b116c3780e217b16a72a5bc0118c19e54370e2241a3f26b7b93b562f76b7ccdcf882dd5e418c4d8d851b53ed9842cddb41a7f069ec6079105a85ac5b05e83cdca424e52680b50b13a806fdcfa85f830b9060e42e9bf4043d43c4620e106aa0ef8183647e1f93eb3f70c9653804196d5bd010e91815b018b6060d194e906c13e857d010e50e019e04320bd101a3a2667b43b068cc8ef42c95d07e91a01aa43ba0bc1ab564))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x10e3069c81aa8068b0590dc14dd086813713b867f62f0669c6369a6431090419b013600531020717650e812fbd94ea2b05ecc03743ba007431205e9c8c8be19dc5c004be069992e0eac1bff00a653504dc41c6d3b7573063dc58838c19ad065e46239651a20b051dcebc4acbd58c6882c177f012e93801f0196a21b881bbb069892d0c5623a700a7535041bfa3b356f063cc4f82fc1a7b1819a9065d599c029084c1234c5d964a051c8ea849818f9731a20b049e08a50c6882c15e7015a84e41a7066810c9c19fa6879d5001a330689d794021cc981004d82dc1a7343713b963ba2b044f004ab06bfd2bd4fd5947066f41c4193f16f0ac068dd2a50c81a3b069ac01d509013f943e1aa00752120402908041067c819e806ead09019687206b42b6fea420904abb65ba92c11e1163012a52bdc06b064e45a41af5068c528c3fb21e01069a81bf606bc01ae606ac1ca0dd81c6a066b819b43ac6ec5432594a01a96510904f6ac181ab2720530965ba4b07fae552410c865180723ae5a81001af14a1063064c4a6a953712616107e068b41a3d250f06d079051adc7d964a05acb65ba96c1fea5209040964b52b06592e8ac100cb521041be0011e5e8419e7064954dc047e47852e6819285200fd068811c81a343f03b53b77f27f63bb066fa596942c13b927a0c9642804192206a8a5ae952810678c0 (cond (Nat.blt j 19) 0x1530067e9ed819e60a20fb063f97a0400a542304019508415b81ad06ac14892ac1ae45e4065a91e4ca52b4cac9acfa11d81ad8f0c809ec40149d4b43a419b71ac12d06abd4841e56bc400ba4240419f606789ac01a5ec8bf818001d8c4011765e12780659d8dcb9c1c4006dd14814901c2506ab13f839819b40765ac3f106c741f01a323fe3f406dc00321d4810fec758052812947883fd0d539869c1aae18246a71d47a778061f84013f548438c19b11a606aa53ed2901aad5bd00db96207b659024117dd96e94b04187a4b9068e11d8ca004f906db53f548d6b42fc19ad1a21bd0fa06a953dd2801ab906a5b9064fcbf8afcc831fae5a8100feb9504662d6b30649c31cc860100732120519b1f590e8147072262c068d0af12cc19e46aed64ea2b04ee0e001b664f64f24fc06ac818c5ed6c819382f72f96aa6a65a65ac0b8066983f06d83cc1a7e4f047906ae09a489001d8c4812f137176e0e81c5d643a07176dce8117e2ef73ba21a06a58c4241067ba0ee90a81066ec8b0bdb6e7a8ac100ea425051960ee48681439066f9bd81a284a76a2d64e92b04eb323fb5a81013bc5cccf01a2f2a7148944ec04e80aa065e01a704e2069a01a3e5fa07c0139c1b374e346a1a70e47cfe90bc2a41977655bc5b03b41a736ef551b4e0be2824a273b067fde001b3667a069b9380eccf815f019201a6 0x100a921304182e06d803658c601c4d963a0461a62e50b867601adcbb02d4bb4c8419751ad417530a042d86e0183600c9cd950dd44281061902cc0573322965a21b0418e406188680006eed59c1bf756b0e300a652504029d89c106bc558c946c073a4029cc841065a91b0c8d3ac8a05951ed4b01c6906ca81b346f8726720c5db74a04ae826677eb11af45981a35077015b11810fc19b200a754504fa918c1aa53bb3ef0698ddfc056a069c8196c6f62b82be17833a223a65310906a59482416a8014f41bb10b9069bc8844f91d07981ae953b4e406bb41afd6da00542130486f40075421049c821d4860123000c764404a812949d09c98a6552e8ac1066b89dc36550e016a72ae269277278060adff7657a8ac127b0689805390b112a064b57dd7bc3ec19e91be06b854cc1a29067d4d2178454be6a138ab099c1b3d27a654a20b046d0c5d50281641a20b049cdfd805350f70679445bd241a255eb065bc2b41ae106bc4a84ee7b6594a410c74318042d005321819ee0aa301cbe00653210448819255ef2579c1c3206ae54ac1abd06bcd0a81d0197d1280096434041e990e882c10c5430804052d5331019e9067f42943f819215eb1c51978c19670ef066f46c84cc1ab506ae41ae9065bc6ac19294b22ef543a20b041b304b90f21211e52a81a73ff5b417b06f07896ba43a04052652a)) (cond (Nat.blt j 21) 0x43b5bfc05ba06cf155e423942523e6fe0ed964a21b041be3327641a0405b15b75b206ce56ad25eb4aa5e106dcc1b33067acdb04069b5d84182f4af0954275fd66306abc8ddfb47b88ec05ac3a643576cc5db84a0405b42334b7067c06d01830067a01d2a06cd96a0f5e84a75be06ce81b700638818fc08b24e88d3a11a5067e03e10cc0060e41b355a73979d2996f41b3906de464ab224067ed50dd86c1060a951cc428106dd46fc1977973a21b071365ce81016a16a495b406da819f20cb543804d2d7cd8e50c47908b5dcc7e54060fc05a7062e88ad2bc1b2e5a01d7811cd6d81b68531760b050c5d82c14770ea00a643505aa57f47990a019ed0168c1b2a57c4a433d0d6f11ed6c889c6a0dd8186806198dd47a832e1460163310006fc16996808946989805f41b2857a06cb01b62072843e12cd5981812892912a41822067896069c01a3c251e51b419ec754a21b05b07381d06882c1743a21b04384315042010543108071765d2810e40e0171749631a040070915e15f8e069a01824068d03c0f401b20572611ec1cf844197a1fd17e47c7fa47a333169065b04e81a28620678060991fdff0ae4a2129c1bb40cdc01d07a4bad4c6882c16a3015f01c2257606c883b81afe57058cc51e07ec5f11e9fe0c069981a3234e479073d8f065e19d84e01a265fe47d2b70609081818c02a589c1 (cond (Nat.blt j 22) 0x1017c06c81aa027506de17a81b7c0f2167065b01b285687f8017ad7bc1c3f5f506ddd7a49d07d41a312e84f33b12af1ec241abb06afc1c3b06eac1c18843b98a52f15b46c41a7f57206dec1bb1004310304fc8500a3212049dc03a8c9416e600ea635056bc3bc3b45889bc19f733e6fd009bc48d906fe005e5070e57bc1b715e326e1ef068acb893b4306adc1ab9070d41ba506a5fb0e86234b65672a91e656c075f5690ec659368ac15ac0ec0179d7b46a41a7726c1ed06dbd78574eb67d1c3881d2f06a8c4c01d1688546b09cc4187f3a723626b13333a6f901798606a881b6e5e0593a8187667c0676204b35f626b4364b9537410a054dd906810af0178d7a49a07a46941a730c2f81d39069fc18fd56906dad6f534e76790645fd4775f306dbc1b7f2333a50b1068941842d45904a545d0c2811b906298fec05bd5b55e706da56ed14e56770cb7438041ceb0615fa4ae26556377477c0a20c1d723a23b657b068881a20c8d964a059ec3e949c05ba070b96f81b665b8393899d01c2a06de9f5f00bd5f84ab53c5ee1a0069b898c7909f86ed5841b6a06e811890ee8868100ba43604700c853205ad5ab5c943d15842e8c8601fea632904029cc9c157c00a7213042ed4bc8d44b9efd5c81aef001b3e5b0192e9da99b175f04a34a45e623b0d0a41b2e0075321041afb76d0f13284a8 0x54e50c01b7a6ea6ae63006cd03b6dd60106fe6171d0e8125d4e58ac106ff52cea5fd92c1400631541c3d1fe63d0cb542805ab01db87e0070c81bb4076c1fa0862a06fd1ac021508601008543404197c06dc001d084c10853218041924070801b2206ab81be20edb5380588d4ee5ca81018a98958bcd070d47d998c1db16bf3e452d52337c0c8542805b802a03b6e160106aa418ff065d4fcc647d063c42b4c5d88281962ba0b07ea5882413b8edbfa9b040623628181aa406c8018fc061808b5fe81afc00fa96507b6fe9ac15e084db62a043b610e01017f988c1bbf06e957dc1f98dd8b53d9706bb5eb4187b4fb0c02a590c16b26766b41d4812848e4a891c8a981afa060e005f7071ac1ca762106e8c1f18ad7d58d53d1506badeac18794f92a02bb1f857e06ef50b4908e94ed93f93fc9c01b01b3b7b94244715bf06be42d418354a501406ba81ba25f407b6344e82ba00fedb605eb5ad42ec5081d7b4a61340046b45ea06e817c81e58c9399206ba1eb02e93958a09f41ba476246246900edb91051a84c8006df81dd8981bf606de81b7076046701ac4f06b941b7d5ef07662f4e20d96438045841b78017bc1c635f92b31f0341abf06b8c1c3f06ebc1d18943c81b7b5ed62d4e05712781f957606ed41a352ec4f72c1b39466141dbf076f52e840053214049903d89f96fa58fa8ac1))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41c598b72e54241076b81b610096503041a019ba066cb9d52b04199cee4868101abdae42dda9c1cef2a0077a032dd5201072d83b6e1201061b41869061845a0a885c00259494106a881bae28186e5260edb74804210c4201101b6600a6203044dc2a2df694e8114067fb75da2b06dcf68ac13680cb7318040073e99eda9c02e990810edb64805cec39936fd31e586d5ced8868106dcb2db68ac1b65da2b0432d94e01019d09b41ca4070d9bc81e20060e1cd99c832e552013b1953ba2b04a06eb0ed460bf31bd90e5486815b6e548241b95da2b050c5482c106da0b1aa019b41f59c59ad6bc1837062e50a832dd0201b96da2b05d254c28106cb9098066907966d6674f05ab72b071dc1cbd063d5d2594a810b5087431806e5b696c138186c431650b041d6806bec21cc4201fed5209041975b96d52b05ce588681019b19c81c19899801c6e06fc1af1c881c7606ea84b519819f006ee81bbc077981b6a071901c620087436041b795ab08732180418ea06bd12e02aedf6952816fd181bff0edb7380402e5cc8173b962a047db9650904006806b98196273cb42a041c3f1519836e5ce01965ba0b05ce594a810018d997fb6e5a41702e594a01fa9650904063162f6617c1c3d06efdbc41c650778c1c67228675087543805af1bd01c220cb753805abc9076d421d086010c974280432dd0a01 0x432d0c601064ac92f8006543705d91cf034be064b04a049c2066a01e588c5724181cf833f1c1f4006a1af7a9124073b51f1c8c012c062e1d06ea9ef82f43c41ea8063801eb463c0819a60691ae7a8065881cec12472212347b01bf5bedd841801d9881cfdd4ee8ac17200610875318041cf306596131d4e811200773390049dbe419a306e9403fb6d41078dc1cf86d6390e49fedb629058feb65290594ae82c1653ba2b04fd818644af0eb9748041c25d6e8ac1973ba2b04ee8e003f900db62180402e588c10f9fa6532907e99482411000f96fb4a94e40f3fa965290406e90b96218041930749621a05b8c19189e5d6d8ac197b653a04eb8325cc601003c41b6f0679c1be70c3b8401bc83c0196c06db95881bea06798192c00b65250430738436d952011a10eb06f9006bf0ed072f41b3f065bcad8513e06ce4325d5201a97f65b05bfc39436e5d20101b943a5bc41b67066fc4fc18e106effb7e996810e50ed543805536d8a8101af5b85ad5b9c29c1871071dc2edae50fc7072ddbedbb5bbc41224dbd50064fc4ec2150c60153606ef952e58a815686b156f01b91dd01cc29c187c73606c0aa754ba2b042912c81bbb063fdd2e58a8179ab806e16af0bf6bb7710a10700a4078ec18730799c1cbd26e2a8009654005b0cb9648052a17a07074841cf7064e41be50fa0670628dcc5d2e54a81) (cond (Nat.blt j 26) 0x5524c42811c07a07726b032d4f6954a21b053903ef6e54ca4101dbd7c81a29009731306e4f486c184cb93a041d6276e66d4a17ae061d128d4900767177074a5f952941829075d46d021d0c2010087434043fdfa50e5842812d0e59468113b128120060a419f738029840c1563543921b041c310758c3bcacae57686c1439510a04076076b73e060801d6c063e84c01ef60ff1330aa741928065916e19b8e0f845d901e30074b8032e14814e12830608c4c58e8cfc4082b84ddced7e4076e16c06fa85905953f0598073d76d16b7fd12d0fc1300a768192506584b078b485b5383d41be907b9c18ff075a460ca0f8431620b0458858d3e8590016906be4a06cdc1be70aa0c9621805cd9db96fc3c43e03d5950c42410ea074e41941b81e859000759001950c8112832e77b005901be2068e81c3a16129d36d8a812c01627647f44418fc0d87438041e230eb1230f212607d06bc5d2e94a81070e8232953177612301cc44fd6a65d2e8ac106ef01d30204e13b83e418da0711d1c41d78071881a3600fa65507b6fe96c1ed7fa6b05d36d4a810ed74380404af1418a4181c2201ce44dc1d292e6fa974290403ea5541074bc1c39075bdd79a4ac739651a0500628019c1bfe65ba21a04072e13273472206e7e40f40e30f707ab818e607ae818be77e074c0032dd0010cb7418045b41cfe061 (cond (Nat.blt j 27) 0x146b06280284b955bdd072e81ca6065981bb207d801f2d67206013e13a1e406fa81cb406289e061078a01f767c1bbc704cb2e768ec1773581de9076fc18237f5385dc4a8d3fe0cb53180450b963180552e58e8132c0edb5480418e101f81fa9ff81dba1be061f0187a00a9635056ee58e882c1931a20b04406fe5d2e4c6811ac062061e95058c2c17407b20b31304257f206112d5b201f8d0b84c16d56d00079adee1f89ec06d8187412c00ba842041a67076f610e886c10755af0085436048cc6802150c2013ae060d018721ae1a453b961a04182f961a20b047dd0dd8428101ee9ea0186a076d8d9ce8568db8c9a55a41df8077c01dfe56b951a20b0418e10c1aa906e1f4164060adcee5468116b01eb5e944855a84fc491d2e54e8106ca08e84884a449407ab07891ebc1e221b37b5534064ac036e88c107bc41c7800d5213041deb00a6521041b7e42d2a7071a0029080c106dcc69418630854208041f3607581ff1e881f2006ea81bac0fe07bc81c7a237632076d01f3006181df36e58ca41138b96d21b058e1af832e50601558814e03a01bf51cef0433a37453706fbc1dbf1293ae5768ec1210654c28101e906a1de03cc1b6c074e81c607be7b20875418041fc49418ab549631a04ba007796310e206fbc3d0010c408108741080421504201204bc57b87ac0875408059d83fe1f2e4e81 0x1715bcbe950e886c1541e320954108055b80079fc1ea1060b01f20230060c818d9dc19ac07f07dbc1cf675f9d7a41c245b1073a068019a80a0079a8019480c106fcc1de10608d97fd6bb14dc4aa419215ed6bc206c81ac1e2f10ef8bd002a54d41319540a055a50001e28061890f44900060b41e7a079f0182707bec8adfec1bef076f5ffd57f973d6b767242d066ac1e81f6a073c567ad07f7819a761f897901bff070856b019a307b079941f01bf90738d9940258c48106ba9d658c6812ad0cb9318041e3a0cb751806e7694e81b9da43a04aacdb578cbcc6060ec182f07e060d496b5281c6dc8edb7a054650c2811600ec8518041c3285cb94a0407fc22006089fb81be4076c81cb83af196902550c6010628ee57692c108751080432e54601066001e6c7f7079a87ec1bbf076b5fbdfa5a9d5f0197306a07ce81ce106b078d41b01be91a6072cc1ce7071941c69563078bc1e5506882c1941a20b06e769528106e001e7f7ef07b9c1e68079987ddfcdf9dfe55e0196f06607cd81cbd067078c41a01be563e3f9065dc034c84c177800a6321041bf1201cad065c4035084c17ab642a20b041bb71e9072fd8b588418ab1375b80b9641805ba8600a6433049acae0190029d0dc100a943704cc41b41b81f773362c530590a13d160389d54b01e275ba6fa001ebe078f41e3f7e61ee7ea6353f0))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x56b8906c9d7595b5487cb94a05c98e759410a041c432dd42010818ae063f178000087544041e9d52c86c100541020400a0cc8e03c41fef2f71757a500187406188186a2726002e881010a09c19fd0a40c1cab069f5bc49b52f4bcc7803b81feb0729c1a2b07fdc1aeb068a43bc032dd0811bc16a078f89a858c1cbe620166061f8007cfc183f061849bc282554289ad91c55915f18d019b5066cdae4ab0183d4611fc74ba21a055f0dea52e8868100cb73205000c973604324c420193ba21a04c6e0060f65ee886810edb93804325c420106fe01bf60074102065ee9528132b06b27d079e14b95bc1878975ba4b057bcca01bbd6a797ba42a04e9dfb9952e8ac1fa654290436d94e0123c00182e101ff436a0cb7308041c0b739410a04c8c007cac183d07aa81eac060cc183723b06e6756a243d5bc07dfc2a81d27073cc19bb066cc1bff07de8b901ded1a707484182f0660ab7bd079d419c2b01c39070a4c19aed7ed88019a1065fc7060a50b47a0187106195ac9b9d5a5d4e486c12021d4c201575b94d21b04bfd4e504281001d9288ae069418241e1071b01fbc071f019780b2001ea407a98183107c948d418373e4181a19f019b10a407dd01cfb0627ec5ee070a56d819ad0a5079bc2981c2306fe41de7060a41ced074857cd5897e8197b065e418234271e26ac563953a21b05ce590681 (cond (Nat.blt j 30) 0x41ee913926c07c8c2ec02e80fb0673af0f70770ae079e836e4c601319640a04c658828164ba20a047a436d90e011bf008c8306af0527507198007af418f70b61b900a6201054c5902c100a64050402bd062c65ee90e81079b81c6e001fab0799c1f63062ac18bd062dc18ad2bb0ee68e883a818a90a16f50e3131069c402590d810b10b307bc01a5ba0ce46ac1a742644220a1c1ce9ee03259060100dc96505bfd2e8e0a1f01e3a078c81e3000a321304028c804107ad819a2066800298c0c1654a30b041c3006fd81c3c6f80cb9218041ee397ba32a06e768ca81a65f43b05cf01e622ad73d071880372d84108753280596e90e8187cb65a04007cd418a807ccc187b2ab0a1842f81c5ae4a32a17c069948d5cac19f168fcc02a191c1841a20b0432e10601069808e85a0dbc2dc187623b2791aa739642a05ccc1de96600b573426c071ec28c1e39070dc5a0029480c122907a98307af8c55082810660652a206700a9068ccf86a85f0a861f6d9681001f7207ca81874061c8a88187a0629110680a0e002e885010b46af6e84a30a18c1c2d0043101041d9042012ae06084182000a6413059290c681072dcbdc1aab00ba415042b49e0ef81c6a5fe3e307ad86ac7c42064d18b02c83e89d82dcf2721ea7741ed0ef1b90bb3220a0901cea07ad199de9c0061b4186b0a0c41b2106ddc18693e8 0x587363a70c97418041bc28bd17e00975310462b90097323041fee4f68ac1b93d52b05af02862073dc1de90ff12617346b0097541041f3c6e066a073d00063ccc850230444d0280fa01a428b706994021d4d0106cb819e4073b99a01926001935064a448c49146590281001fed063bcbf44c0c22c14ac01ddad81cf112b07c3e412c063ac38c7fdea4361cc6010ab5c3d4c0a2c9d8c187d6ba06989ea55c8bb43e01eae072b01e419b607cf01f340eb0053101041dc1efb43c0bc0bb0db651804bdc0063acbe44b01e0f804a018e70bf2844f10cb92080472270a7070a028ae079e81e78079d01e70062071901ef8068f1c067881a169c361cca017a307aa41c7f7a4072a41f2706a5c1ac1a01d4bd00063a018e62f6149ac8944a41d4ef449418e40a52665c029909c106c841aef60029901c10a1901a382a7070d01c22601e76079b0189e801ef4066f8191e8568c1ea6501c7c07298e9c1f240680650db652804bc0007f882842e01a7e1257395722e9553001f7b063b81f790638418f32f10a00b71246ff0703701e206aac9ed0e428a777106806906a06aa4a8dcac3e4ee048018bf16796ba20a05cc6582c12644c182f77b77c3d1f9543107bf402994dc142e00a953304c071cca8018c19c1e2f0fb2b2181f256290e60690097421076e550a41b94d52b06e5368ac10bd0a0a0eb81daf)) (cond (Nat.blt j 32) 0x402904041073b8f078900368840111c841aa906a9ca4ab3340680a30c1ef5360fedb659042fc1a2007de848c2f800658d3c0192f13d13a07d17d2f01341b167d07dec5901d33135068a50980065881932064f0d805cc576a00a42060428b1074ec1d3d06e26e06f1257790be16742616e064b46d41af50a70ee0a3d41b6d7bf42d241d2d0094310041ef0065904dc19321397ea3e454207e2366a6068880068e581611b413b16200193e06712216f7760bb16442316b064a86c81af20a30eb104c43006431704507bb4192f75f9c4cc00a0a8192c06926916d0b9421169064a03a5e85be1f9d289f981f800a0a4192b33906106826806916c0b84200e80a3bc3fde80e07bac1ce9067cc5801f6d2656e88681102069f81a7c7e570ca5d4a90b507de01f70782d11e43e03e5f33500cdc3f45a81d7106bcccd036d9060100192700c975404325d46010c9510805cf80064cc19230a084cc4607b8dc7785336418b3006320305f23f0f616376a0af1383f713f063f86981ae607706fa82fd9b04d402594c01491bdd911c59e41ee91c4cc49deec8c421cc8201069ca1f250e810759c1ae9065dcca8013f0ab3f313b063e83c828e206ec819205f87b8719640a05d65906815fc0e1f2e568112e12d30007ec018fa07fe0ca1307da9dbd4a90062a84d01d2413b0a73ef137063d82dc18c4857237 (cond (Nat.blt j 33) 0x41927127002875066841977071e4180293d0799c5ac6e1fb05974ba1b05fb818a93fd06d81dd8b87236d928185c974a041f6200c5d04281007431005906e82c14b70bc00286d065bcdf41dfb071c47073a4ab058c6c1f90c1ac067077065ac1ae3060a4db8981fb1ad5140de81a000a1b0df0196e06606b80532f06b88db46ac196a7e32c1d81dfa1620828b9060a5faca88182837923f27e0ba2ab3dad000a1ac196d37b11f88195ce46a81969281d41d2b074b41df96651c0325cc812a97f107dc84dc4e0a4605f107de914b1f6d968137600de0196a06206af069c1966077d81c6c13e07be81ef4073901f780c97328042842ec1823060902410c49001f72066b01eec0e90019653750df06ae458cc88ce41abb077cc4ec6a0d98ca03bc2066acce09b4ad43c4824180dc80081f74781ab816207932113a343c460019650658cdcc2863741ab71613207ba731381e270bb06afc01d9048126306c074886941ef4a54310904c901a2b12e0eb07acc019085c133522800dbc1f7f641ab313d2fc077b44d468890eb10c883a590ae82c1fa6420905836a00db01dea0053211041cf3079d7e9950241654ba0b041dcd980368073e81fa02600e56f707b802e41ee43650bc0e600d9c49c4a04a4d9000a0d8193836612c1797ad0a3f03d43950b42b85d41d49d41d81c4b7700064201042881def 0x41ee8011ac1ee9011a81ef0001a6507bc4046807bc800698c1ef3001a62dcb94090400699bea5902410118bfb550241001a62065f8043f07bcc0068e81ef6001a3f4f8010f3fb508241001a3c7f4010e41ef9001a3407be80068e41837001a3807cc00068b50ac0068d436a5d601001a2a37e001a2137c001a22365001a270edb838040067f4fc40067f9bd80067ed1a00067f018740019f90cb7328040067e42c40067d8bdc0067d4de80067d8ccc0067cc18f30019f4061980067c4e980067c0790007eadaf40067d803b6e1010019f800dcb67040067d80372d8c10019fa3f400286800dba53040067c8aa400a1fc02ea14810019e200cb756040067880325d481001fb006300283c00ba652040067b55e80067b002a595410019e400dcb430400a0dc036e90c10019b400cb7440400a0c402e991810019e200a964504006780efc007ea418250028a600b76450400a2a8182100282700ba73204007eb402614c4100282b00dca230400a090888007ed00261c8410028a01e37f7244077a803e9914176d774fa4310904197c0f2060e8007dbc19af3ad074fc0261d4411723a83a9065a0e983b61d6010609cab43c029250075323041f2637b33d06bc08d81b6687db64a040065e819aa3a8078985b81b342bd07088adcdfc8f41be23023a43a53a21018240028771ba7ee07787e9904241)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x11613611720e417f5b0184dc92070ed86480468c19a90a7c4b102aab073a4286f1a575db64a053c403b5d5013ee465122065f54981e21063cd1986a53e428eb061002af02f033d17172c7ff071c04853edbf0fb419796620a1b000abbcbbc1cb533c17007d8c1c6f4fa6fb065e019f66bd07ffc05285220149c1ae30149948c0525ed9fa6b0405233e901488f9c0521ed9fa5b04006bec1aa5001afacb6da5b04006be01b24013efb6fe92c1013e7b67e92c1001af9a96fa4b0404f506cc4006bdaa5bd52c1001aee069fc006bb72db692c1001aebcb9d54b04006af6172dd281001abd16a013a81bb4001aeba96f43b04006b8c1bb3001ab685cb73a04006b9818f4001abf43d001abecb5da2b04006af018f7001ae1067d4006b801a62001abf069a0006af8197c001abd525001abc062b8006aee5a908681001ab963d001ab8964a50b04006ad818bf001ab5737001ab406394006acc186d012c11bc04af078fc04ae0798004adfedb9490404abfedb6490404a907994006a901e66001aa3dcb954904006a9fea5952410128c1e65012881e66012841e6f001a7c079c0047f079cc0069e81e74001a79dcb9429040069f7ea590a41001a7b068880478079d00069cc1e75001a78fa96329040069d8197f011cc1e79001a7407ac0047107b8c047007b980069c6a594c641011b41ee7001a68 (cond (Nat.blt j 36) 0x11c1a47994cc2aea074882aee067063f9aec2aab965ba3b065d6e8ec14a31220a3b089c4b81cf84f6074981da8421072e1d7258e8106388306d84292b07f85c963a0529d4ec1de407ee11800068f818b807ecd5817ac037b6819f5075f03c81c640f10ab9828aa07e8828260a3a02ae82088c4a8cb828fa1371343bf0748106a1064e85133494c82af053900542140524d406cd550768cdb018d3c43067a41cfd072f4bbb23b65281580369067d4bc892ec289888a0cf803775819f1075e03b81c600a390c975310904014c840162167b0eb00975330428f33b812d07ffc7f02af912a0778c48c1a2f13f00b7521041fcdd46063900150c58147c0097545041a3606cb1390d8c19bc075e8d8819ee4e82eb519320a04b936e5042412391ff335007d83f4c842ae1073e6d4f68ac137200bfc4a01cf11250a3ac7d03ec1ce5084912fc1a26068c5cacdf401240a3a8daca067941d6c0e2070d02ab60a1e81f720a2e02ab81f30fa2fe0096325054842abf5285620954218041ae252485b963a059bc025d51c106c8819be00db96304cdc1d6f3c19b026b06185d72e5281332072a028f206ca03b21d601068c41aeb073858b01860c7ed94a0402f5072ecd885804804f81da95a50828e10fe0fb06c8c1ce7066ec1afd063d0192b0689c287146c3734fd66872146d067f03e802f4072e83fc1da8 0x715368ac10ec543804054ee47b42b2406cf419a2073a82b6606dd14e429280a3f88c429a60bd1bc06280213f066c01eb407b98bd8bd000a484e8432e4ca010a3c8ca5506813763a6062fc03b56bb0659c1b705ab5b1462179445dc4e09079e032fc53522b1fc22507d0db64280400f20f317d067dccf4cf81bb42306660a68158c8dc4001db953143f176385d0ec87982b6752c2722018ac065916a01b6d062b470a4c44d43c83c41e75181b362f9067d8cf0cf41bb30a3a429a708754280420a1d08d41d6a07be05f401330790780ed973804bea5f6d8a8123317a07bd4043a0a8f028bc72e53f437008d04eceb01b6d2b1067c018682f30a2ec0069e01b6e0a4e10e02a3a16e16f1c5b08cc2b3016013a33e3ab0abd81da60769028ba0f853d0097423050eadd368ac14334b752b0a4a01b64b96da1b054814acab54c818a33755634b50c9b53cd4e150e586c1001b7d4f50a1f53cc03383a51b606400975350419fe0abbc1fab075f41da5074b428b317a0fb06b071b460651e70a8d4a06c06a1e94a85360abb41d2511aa93f82521076b50b80336073f018819fd0a3c0e8c36a9082af007ea85e4906906481af41da40fa071b01a87981d2c06b1e822b13213b072f019e21c1a700a4c01b6601581d854e41a3c13a00cd0e8418019fb0abb028b0076883e01c6a07ea05dc1a07901d2a)) (cond (Nat.blt j 38) 0x106790292a5ad00b9642054fc1d86ec1ae040a886a41d731b2068e46f41ae707252c57c560125101d33066e00259514187c965a056a000a6d819af1fa1710a3b029fe53f56000ea56075dc1bb727e1a53f652706bd41a3a569077fc3114995855942077c458d5b96801cab0a3b55b419306fc5700020c29e227d1a4541bb6068e4af8afceecfd4cf0292406bd0ea01d762290668018ef063c0be81a81b15bd69c9c86071f1dfc5e803f4501bb5068e0cec292327c1a352556707006fdc1beb4b9063f54fce077fcbe49063bc18ee009ec689306ed01a372bc2bd3b93f333a065e4589490036e5941b64da2b047f429203a4075c81b43063ac18ec2f606656b319420a0418f40a806da4f801c61063e52d4a00f06ec01a333367710a398282a27717e2b82b93b53a2075c12bc400b9535054f40254c4810649d9d159c04fd3ec07fcc1a630a70b5301bad068c0ccc28fb27417b53f06bac1df5068007532204df81d6c063d254f68ac1152bc1aa00054312054e588681539421a04bb1d33b001c772ab060a83b21ce0100c8732071fb6568106da83fb1ce0101d1a20aa949a45c0dd0f842b2a2428f00acf95cd5841c66073c8abc1b7c07c07fa01dbc06f901c720aa068e04b81b3a539064a01c7607ff01cf6073881aa866f954da2b06d5368ac1c8ed95a04a8c296572000dc85507b3f6d681 (cond (Nat.blt j 39) 0x42837078ac1db90a4fc19ac2260f8065c43dd10f1482ae15eb53d35cd865e20ade41db15aa142069bc7d13816e16b41d694bf6019ee65780014c0ab42f0a0d89808943d83c02ae00fa0ed75380520f60ade5106fa46c47c07981ef10a2078ddd76d8a81079d81b2c065c01c2e0a490008942c0addc293b40efc1da506be419b0069ac19e15f4010ac87313be0a71ec0add8293a076d0f0a0c83cc8843c82aef0a5e019a7065b0c357994e07fce16a1ae2b31ba0ac861f2d92813a2072c41daf0a6c41c2d5f6275067b819bf064c17c81ebf0758c40a7dc196efa543190419290f50a8c2136d4a8107bb4000b6545042861c8db65a041aec00edc1dad21090282b0ec070ec716206efc3250c6010769830abe4ddc1da80a6a819e2c8db94a0403b407d1e24210adb02930076a850a0a03a47dc3a02ae50a5b8197d065883b614e0185db64a056e94b01970077e0213d1a22a71ae2385b15760ada01da6075c07b079c29ba065cd398a90283a4bf2744e20023fe065ec19b00e40a0947d000791be2a51ac3b03fd0a5f1d201bb80728819af06b8c2723574065b81e660769089d4e12f14f01bfa077a06b82838074d8196100297b1c1bb7066b81ca170ebc6e01da10781bd538096801a7a4f457e07206fe41e65064fc28f300eb8297a6c1d7c5751b7076814dc63fb06ed819ad077d85a03a81ca0 0x42bea1fb07ad038489c1a47a06941a01c20598eca06c808c4906aa4fc0fc4206ef81f2c0a590a904e04b940b7015075d4bb07cc1939075f4907be430d8310804c3c19c68c2fc8941981bfe1c1aa73ee3bb071906881cea1a8070d81cf83f63f13f012b3ae002f88901941bfd181aa60718c198688fb4680025d4c010db9538048a85311064d45fc1ce71a5070cc1cf53f3076f478c19656f32b206592552e82c10064211043d8008b947b0e064c81d76075b89c419e80611e05ba356dca918e4494ab4da00341d6d0601bf270181be00afa4308e8d6f0ac8a8cab04902a40085079f1f1be07bf89bc182a3018fd1ff075b18c419e6781bf607bf02dc7f48882a41f74103004079ede1bd07bf462c192f179073845fc1c2d073bc1d6b630741bf517a0b61fc0afbc2bed2fa3a10d83218041a7d00d873404f8c1c393b00a90a3ecaf01df107dfc89006c6e81efa210ddee002d909410a3e4d843f802bd1e418192a075b81d66269067801824063dd90828429002bc1e3141929075b49a01823063d87e01d65606dc2bb91ea07a8c1aef52d22047f096c445ae27b2a40fc33f0099c18221018f51f7629581bee5c5cc6d8f990cc1a774e33bf5e50a4c81efa27212697db42a043ec29002b91e0081926075a81d62542b56b8aa96aca9c051316e0ac1f10abd0ae06fcf8c1da94302610adec297d))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x4e0748c8d41f790afb429b70a7841d210d7643804a813447d0c06abc1941ff62c62200a6c01cbe2f01a47f417c2b787db42a041fff06fc5cf01c7375db42a042a3c0a285cb43a041aea66c0a7dc1fff76d0c963280400681ec073ec8bc9ec706aa81801ff12780afa41e7d43876b06fb41b25634071bc2a392a585ba43a0433a607fe9cdc1b37759632a049ac1ffb06b999a001e90af981da42aa65ba42a04fa58c82aad0aa958a0ca8006310ba81e7816e0a6985f807eb1ef071b45b4ba407de0605429aa1e5598d41ca820b90ca429a407fb02be2079d89c41da00d872180431e73ef3e50aaa42aa1326624649b5cdc2071ada7e9007845a41ca81ec01e00b96410402e590c10db9428041ca41651e8017398b81ca123b0ad88f22107d942bb91be1ea274166165164343b61ce010ed8728042b7c2b8079b5ecc297b067e05bc19bd2a207d87cb42a06176d0a810a887236d0e81068fa0f6d0a810ed8318060c6e82c108dc41c8296d06cbc01b5073a0785584b0c8653805ee7236e5a8100b389a04e04e801950cc1621071d001d50d010096541046bc1cbe1bb1ec1f287db95a04ee41c3542592e82c17b207ed08e43062e8bcc8d840a9a81d7a7fc2ef5ed071e9cee90a811bb0071ab1e8061c194ee86c1075ddfe57901c771e81b965ba41a04fd548d7c401079000c9d40089d804652ed (cond (Nat.blt j 42) 0x428f326a23622422c6be073fc6ccb916fdae01973753942b04acc00b30b40b10623330b1d41a7e2acc64da2b0499e17190e816b40d8ddaad6e82071bd0fc1d675bb002b82958889a9a941cfa01e2bd676067e45b00742b82bc2c70673072fcf072d82aa066d2cb859d47ec18b21028ba069e4826216b6f509fe0ad0022df659681071a89980071d151908681536421a041d3d005421004423d0abd07f800a80a70a68c7fc9ec1c706f2069c8ab419e423b073a6dd7692c1069901c640b96538048fc03829428cbf99b19b5ce90868106690a808e08e58b81d3773b941a041c6b08297e2761fa4bc436001fc3d87c48001f8284f0af842aba0aac82aa40096544041bb6070c81a6f071a02c392e72a71f300964250428f423027b1b2075b03a1d0e0153b674071e57d029b70aba49cd8c98f027a027113a0ec1ed66462800b07a07d662b6da54a0598832d90e0162573b641a047a47c48fc00cadc0141c7d0052740042790032a90020a8dc00730702231f7074983070ec1e36060988a81b6117d0800642a50a8f41ca2001b81c48801d7c065dc7d020aaa829ec0a7981d3c060a86bd5885ec1c7c001bc1b81c029b90a78c7d01d23401d250c7d47c85e81aa71fd23e1ab66107fe429b30a08c1bf50afc5d801c7706ce82a612752ad06bc0a6720a7e428251b90b9632804006b06c06e06d1f2 0x12710ad9c32e623906cdc28390a9c428a50acd4cac18ecb7da52a04a90032df690a810733280a28028a42742eb2e10acc9af82a74003d8a0a984aac282d0a8ec1c8b81af42a730acc46b01d612ea965da4b0428a20ed963804c948bc6003cc28c2a3e0b1e81e62072a01f6a1f026b2f12a80a0e82a3806ca48d4ba0c901f2c078da58f68ac10e8721805adc1cf073b942a048adae2df650a810020d1003b0d94bd81c25003b81f03b03ac1cfe06e0e42790b2bc1cf50aafc2b7d0af942bbd0edb618043b6d8e010edb658041ce66e400b96120402e58c8100b965004984a2752a127c27b071e81ab7072c01cb1072948a01d7d0e87538043fa1d6010b0d01bb100fec8404aa01ab606ecaa50c42410a6ac18e70a6fe19328ac1483a190e0143a3f71a81002f42f83802ca1073c050788c1df70cacc2071c81ca806eb41c3e078849d40075e01d720a4889cc1e2c235071c8000db645042c7e131079881ca5077b01d70071c09c48cc00680bc2f2073b1c0b1f42c236a00a4071bce182c342af63d0c1a7c4e209e9d15cad09d51a400ac917909e41d24002e82dc2e41a08ec306aa41ca2065ac183306a90b9c9b89b41b7fb7da43a05ac80066075c41d6b26d2a326c07cb48b9b813fc1b7b2e5064c5ac41dbd001841ce75c2c78072f82aa8078d84071fc019084812c1d6f075a57c82aff26b2a1)) (cond (Nat.blt j 44) 0x41dee2ed003944e04d4e80d0ac8cca82c780adc42b690789c1cea0a6b41e2500db95304907888b8018390aacbe950c24126a32a329073fb6e7e96c12660bb07be1dec6a436190e010708b23b65a8100dc8670418b80a0ecfdb6a043b190e01004bc4b4436a2f82e10b0ccaaca88a8cbfc28b8073dc32e58e01271072cc2a7707d9400ab8028e60acf8bfc0182abf0acf420aacc28e50a72fe004ac2e44a41d3b08bd49adc0a9d02cb0142ab80b3f0c98bd81dbe7a733407372406fd82b6c4af279075d001281290b8102abd0acec18fa0aacc9c82ab52750aaddb0a9cc2caf079dc1b650a1a419ad0a2fc28e30bc0adacaa49e028b7075cdbecce428bdb7da32a05fe5c89d6e8ca81004942c42cd80a9c01f7c074dd3078f8891bac3bdca49075e829e8077f81dfa077802c372f12ba2b22b02f30a9989e47b73d42b04ccc227b2a40adc428ad0a18ccd4c002cdbd828028b8068d08ec1d660cb521804ca420649c1c223200a0fc307addc9c00a0e9eb1cad5a4a8d4ee58a81002bc1e386e76fa07bf1cee54a8106f8c28390a1bc1999e82b6b6be27547307b003f83f42a42b43fc1d2f40b1fc721078d9b8c2a680a9c81b7f06511b94de0e07be88fcbac9882c2f2e92b2071c42a780a8f8283873a542a049c19e0aa1af1cee94a814700a0e81e02b68272003ec2a6f06df0c841d3d141a2b077 (cond (Nat.blt j 45) 0x4010d80038ccc034da40302cae00d126069e80304941c2400b124073b002848c1c3700a126179db96409040205dc4936e590a41006122175b96d54b040104805cee5b692c1002075c00065282bb1081bee772071dc2afd076e4af800f9242d2606426c084a430abf05901b2f00ee8ce429ab3220b1f8bb41eb52e432d0a3ec1d212b9073cc28ad07ea400f716a0fb16b071bc1e200788849c19a006dec1b3c061e09b82cee0abe829a807480ab89a0ca4da41d3c0cb6218041878c7edb6a0440a9981e02bb1fb65a810aacc2aad2a3b6d942a0400b3a418be2e00ab06798cec18e10059059c3c4595c181db006ea41c61071b832fb2fa077e8a9c1b3606f9c3a4d8c20719c1aec06cdc2a6406ce0016607191ec01f232bd32c005945903b43684076b81c6c0e606cbe14e90ac10b90719001621610f1602076b01c3d3eb0be0aba81ba50aad82aac06f06f8c1fb807ef81fba070982a24077d81ae373c32e2f77c013f1611600ee0ed5c2b2d3aa3200b2c02cae0aeac1c3c069a01c73581cf52c2bb1064c8becbaca0aaac1fbb0ed86380500cad8adc2bac079e140a9e81a7c27483b952a041b69004f84f43b02aa80aac82bae0b2b41c392f32f20aa881df6077d3197692c106812f0a3a43b194e01073881f7607dd09f8036e50c1db9fa4b05ba09d2d97692c120a0638001380ae073d81b23 0x400841a6181a0011b0a885cb93a040101e4fb00142be60052512e900407d3545908281003077e000c9625002201cb0001b0207507117b07f071f01c7d0acb5b00306f0a4a000c1b8d06a9c008c06a940081c418c6940085062e400611c1e0806006a06507ccd3c41ba8075b429270a08c011b00965120400c19029340030745fa00207306ad00105bc18890047c283c00316a07bcc0090e8058f6dc0650607d206206e16b0c1d6307fbc1ff90a0ec28fb0a3f5f804a81cb8078941e2106bb41aea953a42b042c2607cb81abe06ca872c0169781b0e102b650a5d428fb3240aff54f54ec20788d3941a7f6640a4c403418d406269b16806b0a5c05d8297453f062acab0292ab95d43b041aab01778d0610606c1a85981a5eec494ef846e24eb77d7a70a5b018a90097523041fbb0a3cc214623506c94069c54a0abd8eb41ab756477500199729865b509077f52fc1ae50affc1f2777a4e37a4061e81ae20a3c420abd4eb01ab656377400198589a065b96d42b06e5750ac1b93d42b05dcd6f1dc0c654828100633a0065c1a6f005601ae4004784eb6e5952410021aa065ec0142bbb0083c28f600813566e5b50ec10064803550cc10042ef0041a106fd00106801aa0))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1709]
      cases h 6 10 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,false),(889,false)],[(2782,false)],[(1709,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42ea4c601001882ea0c601002f81d94c601002a82ea48601002e81d948601002982ea4c201004d403fb7101004cc03fb7081003063003180081a80086001984b403b729010019003b6e841004a00372e84100c00db9840402c036a600100900ca9800400c19800ce002780101b402ea61010000000fc106a00ba9820404803b69cc1001a4032e1cc10019c032e1c410019402ea1c810070f100edc640401403b6d84100500fea650400711003b69941001bc000037c100eda6304006c00dba6704006a00da9610400c02ea1881002ad200b87650400a94002e1d8c10029c02a1d84100294000007c100987630400b600cba530401c02e1d54100000023c100ba94604000000bf0402e1d0c101300da64504044036990c1001d0021d91c1001c8021d914100600765460401001d951010000000bc1007654204010036989c10000003bc100da625040064008762504006500e432504006300d432504006100a43250407c0250c94101d00843210406c01d0c94101900743230405c01d0c84101500643250404c0190c8c101100643210403c0150c94100d00543230402c0150c84100900432170401c010c84c100000003c1008760304000000af04010c80c100e0072101040300188414100a0062103040200108414100600421010401000c840c10000001fc10032101040000005f04000013c1 0x40270fe6210904026e1a7ed6210904026c161db6210904026a1a5ea621090402681f1da62109040266a9621090402642328762109040262fe52109040260ed5210904023ef65210904023ce65210904023afe42109040238ed42109040236fa42109040234da42109040232a942109040230a74210904022ef64210904022ce64210904022ad642109040228c642109040226f542109040224e542109040222654210904022095321090401fe75321090401fc65321090401fa1ebf4321090401f81e9e4321090401f61e774321090401f41e564321090401f21e354321090401f30fedcb80401f10fedc880401ef0edcb880401ed0edc9880400f00feb9880400ee0fdb9880400ec0edb9880400ea0fcb9880400e90fea9880400e70fda9880401bf0fedc780401bd0edcb780401bb0edc8780401b90fedc580401b70edcb580401b50edc8580400b91220ba98580401200ba97580401af0fedc480400b30fc0ba98480401ab0edc7480400f80ba97480400f60ba95480401a50fedc380400a90f20ba98380400f00ba973804017f0edc5380400ec0ba95380400ea0ba943804007c0ba84380400f8076543804007b0e40ba98280400e20ba97280400e00ba95280400be0ba94280400ee07654280400ba0ba93280400ea07653280400b60ba97180400b40ba95180400660ba85180400b0) (cond (Nat.blt j 3) 0x100adffb590a4100c94ae3b6990a4100adbb6950a4100ac7b5950a4100acbfb68ca4100ac3b6a4ca4100abbb69cca4100b976e1cca4100a9ffb58ca4100bd4aa3b698ca4100ce0ad661d8ca4100ce4a93b690ca4100cdfb650ca4100cd7aa50ca4100ccf6a50ca4100cc77210ca4100cbf6e10ca4100cb771d0ca4100cafadd0ca4100ca7a9d0ca4100c9ea5d0ca4100c949fe61d0ca4100c8ff990ca4100c849a7b590ca4100bfc9877190ca4100bf4ad76990ca4100bec5ee6150ca4100be69d50ca4100bde5d50ca4100bd7d950ca4100bcf9950ca4100bc75950ca4100a9c8ebfb698641008e3b6a5864100ba3721d864100a848d3b6990641009fc8cbfb69824100bdb72e98241008bbb6a58241008dbb6dd8241007c48abb69d8241008dbb65d824100ae3721d824100ad88f7ae1d824100ad08ef6e1d8241007f7fb594241009ac7fbb6994241007f3b6a50241007dffb590241009947e3b6990241007cfb5950241007c7b590c241007cbb6a48241007b7fb588241008ec7bbb6988241009f87ee61d882410079fb5948241007a3b69082410078fb590824100793b69c4241008bc78bb6984241006f7b590424100a8bfb48424100a83fa884241009f86ebb6884241009f09fb2e884241009ebb6484241009e3f9c84241009dbadc84241009d2a5c84241009c86f661c84241 0x52b485d94281012ac85d90281012a485d502810129d085942c101295485902c10128cc85902c101285085882c1011fc85908281011f4c85502c1011ecc85482c100dbffb6e9a4100ecffb6a5a4100eeffb6dda4100dd8ebffb69da4100dd11cf72e9da4100ee7fb65da4100edff6e5da4100ed7b6e5da4100ecf72e5da4100ec4e8fb6a5da41010cffb61da41010c4ee3f6e1da41010bcedbb6e1da41010b4ed372e1da4100233c010a8d80de3b6a1da4100227100233a01098cf0cbf72a1da4100cb3fb6e964100ef4dc3fb699641010d372e9964100db3b6a5964100edcdabfb699241010bb72e9924100d9bb6a5924100dbbb6dd924100ca4d8bb69d924100fcb721d924100fc0ddfae1d924100fb8dd76e1d924100cebfb69524100ffb72e9524100cdbb6a5524100cd3b69d524100daf6e1d524100cb7fb59524100deccbbb699524100de4cb3fb698e4100fc372e98e4100bbcca3b69d8e4100ee3721d8e4100ed8cf76e1d8e4100dbcc8bfb698a4100f9b72e98a4100bfbb6a58a4100c9bb6dd8a4100b84bebb69d8a4100c9bb65d8a4100ea3b61d8a4100e9b721d8a4100e90cafae1d8a4100e88ca76e1d8a4100bbbfb694a4100bb3b6a54a4100babb69d4a4100b97fb594a4100cccb9bb6994a4100b93fb690a4100ea372e90a4100b83b6a50a4100afbb69d0a4100bd76e1d0a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405b14e7876a42b0404e587a642a040430853972b040528874962b04042c854962b040524873962b040428853962b0405a642c843962b0405a4743962b0405a2543962b0405a0743952b0403fe853942b04042c839752a04057a439752a040428839652a040576439652a040424839742a0404ec879642a0404e9769642a0403ee859642a0403fc839642a04056a439642a0403f8839542a0403e6859732a040564438752a040562543762b0404f3560437652a04053e437542a0403bc853921b0403ea839741a0403e8839641a0403f4829641a0403b4859731a0403b8849731a0403b0859431a0403ae859721a0403bc839721a0404a4879621a0403a8859621a0403b6839621a0403b4839521a04047c879421a0403a0859421a0403ae839421a040476879321a04052bbac320a0404f547c876ba0b040429874a60b0404f4432a60b040521921a60b0404ff821a60b0404fd721a60b0404fb521a60b0404f9421a60b0404f7321a60b040460873960b040364852960b040372832960b0404ef37e821960b0404ed721960b0404eb521960b0404e9421960b0404e7321960b0404e5321940b0404e3219650a0404e1219640a040360839540a0404bd219540a04032c859620a0404b9219620a0404a5768320a0404b5521760b0404b3421760b0404b1321760b0404af521740b040431 0x1019b2e1f152c101b8d9aa1dae92c1019a21d6d92c10198d99a1eea52810198616ea5281018fdd6ea5281019821ee99281018fa1ee59281018f21ee95281018ea1ee552810179e1d6992c101abd7961da952c10178e1e995281018a21d6592c10189a1e5d5281018921e595281017cfb6bd0ec1017c76a790ec1017bf69f90ec1018e97b769b90ec1017a359790ec101abf2eb58ec101882e1f58ec1017fae1f50ec1009bb276dce81009b327590e81017e2e1f18ec1017cd7da1eea4e81017d21ee98e81017ca1ee90e81017c21ee50e810199d5f61da90ec1015ee1e990e810198d7821da50ec1016fa1d650ec1013a2125d4e810139a12594e81012fa165d0e81016da1e590e81012ea16590e81016ca1e550e81015fbb5bd4ac1015ff6a798ac1015f769f98ac1015e359798ac1015e769398ac1014bad9398ac1018ab50f98ac1018a150f98ac1015c769f94ac1016f15bf69b94ac1015ab59394ac1015af69f90ac1016d95a769b90ac1017f350f90ac1007c325f58ac1007bb25758ac1007b325358ac1017d150f58ac1017bd5da1dae8ac1017c1d0ed8ac1015be12ea4a81015b5d2ea4a81015ae0eea4a81015b21ee98a81017990ee98a81015a21ee94a81017890ee54a81015921ee90a81013c61d298ac1013be1ce98ac1016ea50e98ac1016e1d0e98ac1016d950e98ac1) (cond (Nat.blt j 7) 0x4019084410874318042e508601439621a051bd9ec03f207643080444e10f200ecc1b5880ec4a2d0b8ea59a88f43fb662010c3c07087430804006a3a666f3e300d964004035909414a5739642a059c8c52a5f23251356a2001983f2dce013a90fcb8380402e1cc4137f6386683b64244f40fcb858043f2e12010fcb82806e3590a81b8d643a06e17592c15ec087321805ce594a8100d652506e3595281cb7d65b0450b7543805d5258ac10854218056b0bbc28d9b0050fd79950c2412256d8c80729b8da97a040727b8ca97a0407b2cbafe6b040336a7f9ac101bcb6dff9ac101bc32dff9ac101aaf69ff9ac101dd321ff9ac10026e401bd5dc5be21eea5a8101cab69bf96c101aefb6bd96c101dff2eb996c101adf6a7996c101ad769f996c101bb2e1f996c101ddf2eb596c100ceb25f596c101b9ae1f596c100cdb276dd68100cd32769d68101b82e1f196c101aedafa1eea568101af21ee9968101aea1ee5968101bb369bf92c1019f7b6bd92c1019efb6bd52c1019dbb5bd52c1019df6a7b52c101b899d769bb52c101ce72eb992c1019c76a7992c1019bf69f992c101a9ae1f992c1019af697992c10199b597992c10199f6a7952c10199769f952c101ac198f69b952c1019eae1f692c101c972eb592c100ba325f592c1019d2e1f592c100b932769d28100b8b27695281019bae1f192c1 (cond (Nat.blt j 8) 0x1215b06141d4189a974a62b057060a17bc1b188d0c5882c1973a21b0428005226bc4354fe17f56e0694524c2ddc011f41d90c6010a856c17d014f539c1854b8d974a054060d3b65cca410a638458210c42014cc5d882812ae5e5018b9898ab765398ac1b8d943a0404366a34340b05356b142a0ad4bf5ad0a500ea975054b803aa50c100ed94704189854183a0b2ea973290402e5cc8100b9734042e5cc601b8d973a042919a93e62b048ed97429042e5d0e0100b9744054bc2e50c601b8da74a050dd886810bc5f40139c2dd086010874218072df592c11750765b647c5f2317420a064e9886810b931080403a96300b9742806a5f992c100fc10e55cdfd4d6217e7cb9d43b0470b9721804eb15ee5e990e8193a642a042e5cca010b9321804e880a97e42b065e990a815f60ed002b10bc021d0d811a512f7bc4fe5f61e3076421807aa590a41002a063e44694216a52786830087434046fc4ad5c8008306b002954d98c0d845cdb8003ea0a40fedb880443bf6a86b63fc4640fedb78057635b73d62b05b196d92c042db985655e92f876ac4a000f98280ef1a95accfe51858ccf91d55e50036588015b45a8739621a05ba421cc420156a1d54ba6a847c1170097321055d52acc65082816e00021cc820178024c80416236e7166001dd0e0ecd9d099ceec3f2e0601637b8d641a043e72e7592c1 0x10f50d300a642205bb0187601389dfc3e93fc1d908201063e00261cc4107072d4ac4be12f0087322044f8365cca010ba732804e9432e0ca017210652660cb8528044e099ee369d681673098ed3ad1d01c801736fe2cc75a643a04ec059432e08601b8d732a0437ad08753280498c68406ff77d6f5474d7e653a04d005b03a93bc38dbfd1f949c01d90c010ba743805299cbc18189d0f0c00a9643042e990a0173a642a04dbca844e82e0c8601085321806e369ce815c6fb69ff92c10ba753805b85aac5b13b5decadbf99502410ba7218050e804a50bd52e0076320055d57ed0c13842d51e9c8c3fb6d6016f04a10f26244b41b91a717d435327640a05aeda9da95dd53b42e994a011774390875218065d690ac11c32e0c6013a0b97d42b0530b9753806d765ce81202d4c8601011e52d9b991dc3a01b003b65d413b5d790ac1377b8d753a0432e14601537642a0616e98e8108532080404717e60a94ae5e86be46f0e06ec0ec0e80eb4650a46f00fab8da93a06e36a528169bb1f888061a02803ac03b590c100ed6450403f9914167166f060dc183527c2200721f80c1d9f3f8d97e42b041d81c81d0ff57b00141c83a57ad1ed0902e98ca01011a1ad519838959db8d0f02fd6fc2dc44243f267b6795f306b0e51a6d97e64b05ac01dda0e6973a62b0404655266b24630bf5646e04390bc0b4)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1179399b89fc193c6327aa5ea0bf1b07ae1e00fc126db97329065ce94ac10648dba96e1bf83f8029484c117c061943f17c469e5e994e81233974a63b050dd88281531620b06d765d2810875318042d50c201975a63b050882e5d5201014a9ecc5b15c5e84213c5f523822e165737063f4d98d90b80ba03ac07f00e316b7a05310740705f4607802075175078064fc6c1b9801eb53277f5f35d4f54c0687b6590a413255d3f5698284289aa12f4b00a74230496520c19650ba42080532696fe1a2017bdb87f990824100d6545043987e2e365d6810875438065d6992c100f89007d6bb1a50149d4adf907859f92cc1f5dd0c5a00615326705253402990c810674f257b0760775630e8060c4d17546a00a742705195e6b63256f242d0a81a20f80ae24389780325d0e0107b06b5c1b45882bc500d654405fb10c5482c174a652a05ac00006543304e2c25d50e012cc3c05217ba1b74fd16c76a4fb0ba6438055d5642407f0ef0a56734a80725270cb853805c4e7060983fb262010974208043da5e995281282e9cc6011350c9731805785d7c2845c97e65b049dc25d4c601ed7542904403f994ca411dfd0c5508281003b9ce9886810853108041914dd086810651b0531fe65429041d508601002fc2e82ec2983a83a001a200a962306e3690e811fe0690e33ee3e80a36b5b97d62b042ec00fc521 0x12b30be43f543621b06e36952817b4dafe65a06e5358ac17b04f3d74e62b04596e35d0e8101cdd5a8019084c17f05754797ae2e973a134126136753a62b05ce994a8116823ed75e64b048fae5f596c1097542805fd405b9060996dc8a04dc29819b2060887c5b98bdc1e01e419b46aa23830b0bf7300fedb3806e5f592c11741b4087420805f9d5b06e05c1cc4183300d9732072f65ce810bd0649c035d0c010cb321805fb429403550cc1b3d542a0402690e943537f13616c1351ac1697e0016b89a1690182d1e663772512c7fb57a5ac1fd066851f01cd4e170e84244360cb8438044fc6990849899e02dd11a777c77ab84d62b04039949410084212049b83d02e9d4a013d4c51d451350af00b8526052d90b802d4c901170b5d943a0405a57f25a31f4b8da95a048888aa55298ac10c954380436550e013b700ed955052ab55398ac1122b8d543a04062656957b16347b1291fb0854318051a02e9d520123f62afe6520904c5d48281015e11998ac6c18843fb6d2017e45751e676c7225f017174019480c10ba6548042e994e0126a087520804e0fced97529044085430804150c42011ee1370fc46a017e019706a243b0cb85480421d506010fb541620b0451334d1a15ed7532906e35d52810b8410804012e07c334537621a040b4d973a072f65d2810cb431804062f176064dc0561) (cond (Nat.blt j 12) 0x5be4920a8dd6588681539621a0418fb0ba75180421d442010fd33c0053102045f3990c42410018200ca9002ea77b06185690ce0192100db5ff8187c62d22c2b5b74d62b04ab032dd0e011330a62e0cbfed7a052c8299fe6d75d0e8106a00b919fc9801d8c86016360dfe00358c9413ba2a72a82a92f42aa0ff2af00b85a892bd8e9da09c899002588401063ac192b3383287ad23526726427ae5431090419c18ee0fc13c6ea2f1008f018715fa0628c3c419ff061b5cc5bd4d8838ca8c3901dc794e7f967d42e0c26b72e0064adffc00af2f9783e8062223a0ef72f360067ecc7f70641ff067f5bcc186b0e12a10e20751e37ad1e006799f85ccd7e1aac8ec680186f6202710fa547620a04300db971057d06a44007d46907d02e46942d4c420100cec7e9a9832e5d601db9742904fac4844bc1e09e42d654e886c12a0244a2e57592c11a45770cb83080405f7061917d48bc391c90cd419f26e8061802d89d82dc1a9006b0097430046dd78859c19ef5ec061d45d09941a03f05b01cc9d254e98ac1747ac365d0e015e817d0cb94380432e54e0100db951041c921ee2776ac138754a62b0440caf09c839c8e6543190519dbe8b3006b31418b70018f40ed7ea2a9b94d52b05f9d3f35d394ac116e2c02a412426b7797b90e94f222816d0fd16100c9c798021d0c81706a42f403995141 (cond (Nat.blt j 13) 0x482ba0964218041a656e16bd4243f0edb964907b65952410fdb75805b99cf0df402e9d40175a421a0419406a233b063e41a19f8464bc418ef063c45c9d8cc24306585414fb8fd8fd0a6fb2bf4f60c873180518c03396a0063dc1999f03f6e1601589069f1dc1d80bb85bd9c49d418ec063b840c87438049ecb9dc8c8ee5d294ac10698418286f6060f06888ac5808ec19a41b173013707b2221750018e96681ed00a974704187b6e50a4166c063a4fb8fb3b6e58a417e26f25a14f9942a60b053b01aa443a2ba23326a1b02772781c801ce1d66926d0639018e6009742305699688b809cf6e7992c13e76ee1a5e9886810cb971804ae9e80182627b2651ab2722730c8310807236a4e810018bd66e062fc1969c8da97a04321c42010fc871805c650828100fcb84044fcbe00324062dc18b96607ab6e5063e41954065bc472309b28500c8d8fc192827f67c06988af50ecba002782652e70aa2bc00192c3b32b22b000c818f01933673280255084126200a952404fa0036a554132572872677e32b0ba54380402fb637064b99d05e0255086012e63e06a33ae34321d4601064e9be146508281009742105fc08eb21f592c1018ecbd418a86276392aa1b92742731eb6018fa063c818ea2e400eda9105e95ad59b56a13893906902b8a987ed16a1009754104af99f01928063f16ac6e9d6590a81 0x418c06f34f34e30ad368060b073ae001b270e66f2065b4196f06bc41b432108601c8d643a07236a528157100c8734052f82a0d8c18270fcb97804ea0007d2f70ac2b701be4eccec81a818ee063c019700bf6f507b50da01968401978449afb6590241072d96e54b04fc60ee58a8185b962a04192e063e019e806af81c365b90ec100b9654042e594a010b963280616e58e816a86aa0c85218042e5486016c993236a5681d95e42b043e323654e81002882ec0065802bdaecafc36818be064e170818fa06b8904bb2ba34cf406e8064fc2b9ae99062f4af8025d90415419362819346b32386e30fdb83804cd41c8a80b28306907806c2a1063c5583b942a05267100193b0706e00fdb8480402e1d04142edb7e64b0418ec0fdb73805cee50a81001a642018311c1850c802e733c0c192600dd818b3564062c4bb11f90a14c004ad2e3181b4006981ab01ab30b96428055ed2afb6e5824100976030436630c8732804b801a0af800c8321804afc190af406b3064c8c8819200648818347f87e47743ad6655a94a556f062d8ae86069f09a41950fc9a8a972365ce81317640a0418006b00649c1d9ab126a22ff063f418ff067064bc80f2155b95b001d884812b60c8721804180af1afcea02e988601062c12f403663651fe18e982e588601062bb65b90ac101aa4d88192006f2f8063d818f8))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x4076f3be066f819f0067984d5d841801b64061c1f30186c07311fd04841876366c8d974a04cccd8023343663355e2063e40066f1e74a067904cdcfdda43bc19ee061b80321d1810fe061ce16e5d28100c8544041f81b3d062f5bd0fc097ef062b419e9638066ddcd8d90193f064e57807a0faf2369d281cb9d65b07235952813fc0b95438049f150dd86c14291eb00ff5d90ecd506cdc186d06bf4e06d84f066ec4a9d801fc289cd819b17623419fb00b97420432e5d2010fdb7480418ae7be6eb06384b972a041929217a212e58a810fc84380403210d01303cccdd0c5d82c1cb9fe6b043a8192883b721a05800fcc19300e133318800fc41b2b061841af10076422041b34ed9632905780036589410bd063e212e58e81743921b043210c60100fadc9deb019e85bb01cc0fa4fa819a70f672c0b272237f065fcc982841927063fd824881fc4e8c8726061edcf419fd066fc60b332d3a03790f4749652a05fa0ec019f447dc87d65b04ed0ecc89550e582c106799ee8fbd0e548681064b40721067a83c41978065e91dd1f43c018267e42dce5086810aa00f8cf89ca41e818f8440190848137b7e93771f8063f418ff065fc3b9be8bf9c9018c1981975726065dcf06747a0ed5a8326061c494740074212055ad5ec32dc8601662182983f21ce010bb3b2063cb6e798ac1db7e62b05cee48681 0x11801d084c1763067d019a006f8819260c86548070f6dca8186c320a04006b9d1bc01d50c8106885e808e9ec819ab63c228066a58a9a88186706600fdba5041a221c3248fc2d418ec06bda7f65b0407b146b067f9ebc19a863922506af818c03f72d8177c3ff067fc18f943d065f765f98ac12254730670b107384ba72a044f5bb9ac00467067e99ec197c42e475066918dc1a647ab6352210668819fc0604c2be5d698ac184ba62a0612e94a81437521a0418f26eb01ea11891841b7b062c41b6107206e9418793f7676ed9652904183a077067f197a1067d1e9419f6068b81a38381d98bd5d4b84197eed96209041b6a7ff065955908c91f212e98e810cb8418043fae1201c5db84a0418290c543180418b466d062f08d0321d520132e13214ef8310c420123833ed97e65b071365ce81001b6f062941b3506606de4186d06dc498cd8c9959e099cd84365d520101de81a819fb061ed9a01b6f3019e77667783e9067a4187707e3cd81ffc4b018a13403b65cc100eb97704187bc8db74a050a035ed5eb3d9d418623232a185ba74a047ed9887f0182543a1fe1fd01dd4f901b6a0679019419f6061d8a127061f0833a2fe7fa061c8cec1b68061f81b2e7c1b72061981836663060a019e277306481fb8cf08891ac2e98c60166e23bfe6310904bfc8f216e99281d75e63b047db235d528163c) (cond (Nat.blt j 17) 0x1543721b042e40321d5012804e206d9c2841a6f06ff41a75069dd08819ff067f5ab020ed06a065f4197b065c41ac4b41b05d400609d38428108419f86650feb748041a730609019fd6ae27a06bb419fb67c6b0064bc1bbf007643204193253f0f5069b01bf80b7781b320767f1474069d01ae0071801adbc4029d51410075427041a02e90860100a842704189ea48065a92b9cfc19ee10191b0ac4a70c85438044d32369d68127d5fb27f14a805b0a85c01ff81c390b07f8069adfa9ff11b41a6d06a96e1398ac10ff1210b00b567106f5f938020c858172c72683ba72a0472050b6259e4c84298b4a127901fe81b2c4b4070d41a677f8067c5a889b81c2d066c419ef069bc2b1fd01a1f991a41a6906a841c03f03f82b42c99b92bc19e706c5f60ba7208041c28066b912a0ee98681728722c5db83a06e5398ac1a94e62b0656e9ca810c532080436e50e010ad6707e22f80a8b8ea95a051dc9bc07f00a27ea00edb80041a3c7bb7ed43e068f85f8020c4081c8d943a04a0cb810804ed5be8de2e3a1468107600ed857051c09b0063107b00fedb0041a357b4068dcb0feb858060ee9c68107117546cc8db43a0723550e8154ba62a04036d510126400edb5504006bfc029d80c1064d1d9419280feb838060ee98a810047660668dbc8192919bc0006bf01bf66a9061b802a194c106eb41a756aa (cond (Nat.blt j 18) 0x1014c41c7e06b9018753b177d42322e1eb062a0fa418a20678018633e806b992ac7e93805f91d199c1932377742a60b04fb0019484c12453ee10eb0216806890193a37406cf803f536b752a60b04dc805f233b2a33a3001bb006732b2b40c85318041c8000c853405c0702b10149ce9ddd52ac7f0e832369ce8100ab41a6e42e621a04039909013fe001b7a743e82d81ab5063859e02616e844b1001ba9701ab60628818a00aa6002ea0c81001b774ff681ab2062f980f70b366f5098d51d88681070a01a23067bc1f4183e061881ab306bad6d8da42e99060175ba64a047950803fadd60100edb7704a1ef768062ec7c8ce0600641030505d88281067d5cc819e5ee992810673e20c5310804bd805ad08741080421504201974a21b0439d8a0cf80060dd3c41aa4062c16a51ad1d402990901070cc19272784331b9241bfa067d419e1060d12941aa50c32e1420133b7b7625062c10a879c690fd000e33e24ba3683622eec8d753a040063953b81b39068b40063c94ad1881a34001b62069f418a90d98019bb0e207e1b35a206f8c18f152a064941a335f4070dd1848a15e019210639d7ba0e9086811341af1be3f6001a7b069f418b36a81b1063956815d818ef007642404006dac1a79069ec1bff064d5be81be5062fc3d818ed0a5141bf300a7623041a24062c818b0067d818a4229065521 0x11ec43d0b21ee0bc7e426c2e62fd95ba62a044b8ba10f818ad0018b8241aad67653773ba62a045a43c018b106c9018b552606c981b3e42d0c5321805190383176dce814610f9063ab6df90ac1221061986bded32f6a5e8146946a222001aff06bdd8f82068cc18e3061b11a8056b06fc01af61c1afc06bf8187d06c8108ced99dda9419fa0f3060f47f0690ea053fd10fe82cc006fbd5a81bbd16212106bf4187c06bfc1a4298fa8890889ee1ed819f9063854f50ac1bb106eb482f2066072a5cb20e990a81071e1af48222181afa14688e9833fb0c8532804fdc2c0006bb0186d426754a60b04006bd81b74639068b81ba2061ac00728d9c07dd4a5f3fe0158c1be806bd81887f418ba14f8debc1ba607e2636fd06ed84ec3e94d818b4061d4fe81afe072c12e936f96270d6cc19b437d85a643a059b949c19733b24a73bc3bd421063b55b0efcef8056106f981b3a0098741041af31fa062dc029d90c14b6072b0fdc18a33bf7ab43106ec84dc3d94c81af4218945119e616e50e81066c419af4eb269b97e64b04994aa09b403f848053b06bb87d418b23f3621061b41af03fa008753404321d4e014c990e068c8053806bac7c818a95fc0679c02a580c106ea84bc3b94a81aec5ff3b400875440419613b257056416fb97e65b04be57c57cdbcc193ecb9da5b059c032e5ce011f935cc6582c1))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x106f916cc1f4186506da01a81ae8c83d62b040260c84106bb01aee06d9018e30ec46806db06a418f1165063d41b7e52b27a4f45760a2092d07f8a881bb606e9819245a657706b915e0db5bc47a96e5cec1bb01217a31253ee77d57c3fd57d665066c0006b953b0fcc025d0c81063a5ca4c8dfdca903f20c6015ab06b8440ff1d4d005ac063cc1b6006406b895998b419b45623e306ba018bf0e84641a512c06da01c2016406d88c6e53f81f66ab06ee01a3c5a02600c93218041abf32e4f98ac15f9243c0fb402a509c1060c0182c107dd3b53981ec18e4b97e62b04bf432e4c6017f00f927d52e001ba006ec81b6206873d2b25f906b26d1300c9f1ff60ee486810f71e90fb016941bd3a81d09d036e5ce015342760168d68818e95383b90096432041bad641bf517a139066a4fb55d41ab500e6425057bc1b34063c802a594c177c33c068bc18e46ba3ec06ad54e58801abd76e33a062c82ed0dc1b3506bcc182a7a083ba42a051fc4a17c56aee3995281b85e64b049981afe3e50e42750875428072365d6813b9015e81b2f072e4f090c977a2001bf1579401ab400a6420041cab6a2072dcd2b6066bc9d86dc1ab51700f712c06cac18bc06cb41a3f063bd7d16e19f01af706b854f41bb12019290feb738050f4da96cc1f8187543e46719d8d4c9902c106e3e20c832080616e98a810fe 0x57816f3236dce8107800192d5e752a06df048b235d0e8107d06c8ded07c01b211be16557b36b4b500edb75046f836dd0e0123176c7240019295e30fe53d5a82ac06de01a832760be07a06c81ec47b41b7606be15f198c1afe1bb16257826006ce818bf061b4aec1aa473ba42a0538cdb01b09dd6a43a53887887edbe01b6347e0670ba36d0019275e15e006dd01e01af657a661067a0192506bf9ebcdec18f30fc4781b9064841c3417857606dd81bae141b3423e06ce018bd7e106a8bb65942414e07bc0c1a6f5b3061a81af306237c1301695ec06307163206d85eb0aa41950b0ae0ff819019832150a01016f8192457306dc418f00f947506cc5ef92f88ec1d41af906bec6d818fe064881b7306ead9d85a0ec17e8a9c4b859c1b3f2b606f0748c18dea8ff10a819018849405bd4419e406dc0192107406be9eacddc1af8063bc3e11d06d418fd070c05d01b7206ea88069b05e5da59d459c894021cc8015724ff4a512c16574ba62a04183106c2f594ba62a05e996cf236e528142506bb01a2a063bdda74e62b053d1692e3a9d6814ba22432e06ef0192a57d066c0ea57cd690fd005b5063f01be706da418e80f146d06d06bad5bd8d83ecfe01b6b1462819bd56b3ec06bc46b84d41b71070a45b41b7d060f0466866e770356a4183806ba41a2731076e1fc0c73218071f6e4e81001c2b) (cond (Nat.blt j 22) 0x1074ec1a2f46e4b50678c19625b353e0818303f53e952b1ef1bf4f0061a80071c97f019635b2060c46f481c1bb0064bcfa41833067c989c1d664733ea7313eb529001c74071c41c725fc1c03fae941072a003fa9d41065dc19b1066fc41f21ae06eb4192c4b04b1067ed9a8300e7620041b2c06c912e9db5d9c3d44bc4b95c14f12c5c95af50cdccd6f81a2a46953e4733f94b80669188d1d91d40064f81c6d5f706eac192a066bd2b92bd9a19c819750c03fad9415ac0777397634b80709818ef2667314b34ea4b60668988418f14b700193c071b97d47b86a81ba9064a16ac4c52b42b45065cd7c59c19981b297620699c1d8039908017370709018f9074912d81d726e5063b7f990424147e263327641a05cb52bd3992c8197e5fd063b52cc0081ba10a7001937078074d01a28067e02a01b2c12c1e91705a606e901ba606544a90206a81bd5aa56d88f02841eca0f85e806c901a622c9b818ed2e906ac93c8f8d8b4a981b724f107672737c4ad0e9017bc193606fa41ba30a706c941dc1d3332f6e60ba3218041ba43ca883a8029cc9c15a766e067d568d0901b291e616d06ea41c611a5061d060af6a06a62f96707a85e12a72390c972180459c1b207a16f32330654fc061dc186d0db971807236e4e81060f4184b91c64c8281001c0927c0a006c904901c3c1e11a006df958d6b870c1afc 0x106fd53f04dc6a043e906acd1bc2990c60167b066d80072cc1d2a06fc5db10061c155133ce060981c6906906806fcca06dcc1b7127d5f70be7a606995afb217592c16ab6ed2321a206bb11fc18e30c4d04d825a02aa12e4a04b47b73320629407f23674b71240019a10738c02ea14815ef0709c18262614e982c10ea431a60b04014c40015c32144201565062a80635301be806fa8494bbd0e988681066ad3b0299086010f90f876d85ba43a041aa56b2001ca92291e506f901be606db019f07a7061fc8981c78167168066c00065d81cfc0097623041861074d17901be206f90021950415fa1753f90864218057e05d42cc1a343a44fc06da01afe067b0187b47853113d322013881aa37e806d9c19eb56c2213f7001bbe064f41be01fc16e172173001c7f62a55422200fedb2041bbc064ec196d06ef81abe067b8e069e99e4c4e0063e4183d23f2c1b6606d901b3c7f776b3e53e31e26332713e73f5273063dc183b7e3288d0785ba72a047e4a817d0a8952e9ca81954a72b043ad50e0122600edb57045dcfb018741a72f9001969071e588c1c7838d201a74673141b3e06ee01bb6064d52e88e41ab81818f30659c1b607f13bd06cd9d946f09ac9b5ef49072c0a4e406cb96e01bf04f546f061ddfbf6539cac10b3c5d943a040064c819643eb061907c53c80065957f81bb2064c42e9d0a01)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x4206bb18c9fac1b727a506eb86b85a45cc183f16473d5be06a90cfcac80073b41d64071ec1c2b4f5061801d795ef069fc1bca06a1c63c1ca30a30a2073ac9c08bc19bc070b5be06f43bc233273006ead6edee02f8b94ec96d0ecc19b23fd3ec0b30bf32b063b88895840070a9bdc6f019a952e4b94f4060fc1d785ee069f85381b81c2c06c9819e8063f43060f4588e89cedac4cc01aa243b6a57330609c1835542a60b0418fe7b243b33c2e15bb17036b06eac18e67f20019bb073a8c070a019a752c4610a007f066e58a81c2a33e5b81654bb06ea81ba863c7b56a32ae2e24b83e87ef564062f4fe94f82c0ca0daa0ee94a81167063f0062243e72b067901a32737060c41af672f6a1001ce707d07c0709c22a7270264060b80066dd8996c488c8ac9f01b28001c730718c1cf50708c19b40098431050a41c7a00c9851046d40321508126a16600c954604a84ad032508601069a822270c1afa5ab1f31fd276001ce22621fe06ff41ba5068a5ee8eb85fc0066d0032a1581074dc8941bfb065e88850d01bfd06098891c901af73311382b5063b818f000c8755041b7c4aa13a7e133c062bc0074c987743a4069f5d06fe41bfb075ac1878067ddc6d75890074312057d00150c481062a05060c14e01d4c860106bc819ba773141ab66e31cdb82e90c60134da8ca018e2517320a05fe405c1bf3 0x10bf0be6c1be709cc0d060801a650738c0067e41cb67e13f106ba883300650aa2ab0ab668071981c68641c2a066bc1b74081b625a72a86ef4a556f070d01df80f51380a91f11b807098ead04f10ef13943e5b31ab062ccd980074dc1c670a96019ae06dcc1d230719419f6581c296fe62867732f23a064f019a20779490c8742804280ea42520062c4d90aec6b0ac50edfd40067d81d3556c07194cb4ea08e019a00a7581c27074841c63067d14665070c50c1c981df56b62e93b54ed7244ee08ca04d95fd6c10ec18b01a8363001d34237065f419370629c0294c941361c8da53a040074c4ca428c1cfd070fc19f0401c61381db10087541041a3c11dadd8d106ce81c22070908cc19356f73b606f85ba42a04321d4a01321065dc007f2a00a0070ec1c3d06dbc19ff00a6427044d15edb8d5b51e958c19a52ff56e1ef1e575ba62a05d4e90ac106890df7236dd6810b7531804197b23e0bf2e7531640b055b75d798ac100b9723045e018e8375001c3216a0819f66fb6bb7eb068c01cae005a5ae01d41cef070c419e20fecb88041c3273506cb019ee0649dd841db006ff8306fd01bf66e93a87a3060c4ba0cd8cc01977062a6552982c1019ed4cc4e018a3001c41c2d070bd08818e83340738419f1132137001cf1071f01d6506b2c1c09c48b41c2c070b94075e93d97c0186106a8081d0) (cond (Nat.blt j 26) 0x107b0e2063f80068c5ba9a801b282418f5078b81b22201de607389fbd6fde8cb8023b43b1063fc1ae47274be4bd2b22292321e2063f41b68070a81bbe06ac8186d073811b13e01bf25f02b32b5001a306e967f06c9c707794afde888063d01e2d06c856f81b23077fc1c7f06ad4362d6b6182063f08c40071f81ab4071f08c41b6446022c070901bba0be3e638f840071f41ba1071ec19fa365070e419b83e000a97450402a5d0010e9001a2b6e46e5071e81ab067a06c88036591c1076fddf003659141063b41e2606be81c760818b107207167913507a330068d818e106af1bfd2d5481ac00068a01d3a074e1b89b841c7706ab5f983b43a0ae89d81c75068999dc1cb956206ffca8c1aa31765ba8ac10783b91f606f919c1bf52d01c0a8c18f12a42ac2a94e06654b65e62ab001a26074e01d350738c1dac6e06bf0b70eb0ea2b8274675071cc1c750727ee3fe06bdcc0097627054fcbc41bfc2a006a80df365b94ac1069f41be71ba1f35b26fa4b100972130477752b2620141aa83b50c894206c07406b001a22071bc1a7b5272b12b40b4671071c41b371e11bf4fa1ff4a7647a85882c57803e07957dc7b018f63b1003215020106b420000321d10127f1f62ed1f51ff001d2f2af26b071b01abe1ed536421a041a351ad1f4001d2a0e00bf74206fc0182b1b1001d2970cc5f88fc81aeb (cond (Nat.blt j 27) 0x11321316bc06de81b786276023e1070e818714ac640726078c01c6106fdc1c2b065c98a81ae76aa3fe62b0018e1665070f80075e44bc4b9accce418e02f6008072d81a675d3f01b7c2fb0698c9301cf0141e223ec06c265079901b3a0609cdb8ed83389cf1761ce812e72ac06bacb901c3d662337001a6772018307880fa898c1e6206ce018253e7072d01a65553e81b7a2f9069847295b5ad81cee1b2063b4cccb881c2a064e48b18958b8b9c1aeac5d874a040075dc4072c81a634d5ad7c4bdc1a3f2b3073b1ec5edc1df806c99cfc1b3a060a50f41b360608cda8ec82071c01c68063d418751b02a926f00197267500a942305eac1afa001a62075c5bf10077b4bd01a3c00db852040361d4010fed758041cac068f53c81b720fed858055917a83bc48c489ab41cad073941ba7069bc1ab706ab56c15e0298c8601060c418e50658c18e306da81b68070b01c2a1a877743600c54340717610e81c5da73a05fab1769d28100ed8450449018ae060f04941828c5d743a0419775f1476c5d973a0423b93a97a20629018aa065e83c019645ff0321f50ec13f96b36315ef36b3e6001a336ec6ed0e4072801a316a207288e078881b2a28306df01a3e06ab06dc5b95b418a70669c18eb062eddfde8529c23b66a313f0be3ed33a0770708818736b43353262ed52a6ba001d716ec56c062e88a018a8 0x1076ae4c6982c1067ec1cf8060eee768ca81073f471e7068c2e7590e81070c8031a7d15fb759643a06e329d681074fc1d216b80c9732805ae5fac1aa3070b832e48601068a8065468c553060ac1af606794e811c88c81bba06db001d500c1062803b01a6c5f81ff5f52ae00c064cc03419f800e06ab00372a44100d076e803729cc100b076dc036e9cc100a73d1be00a73c5f4009077807f4029ce96e80241dbe27500a738222009076f0afc025cd81a620080699401c1aa300606aa00141ae500406bb800c1bb500206ef00073841a60081cbd072e478dff81be35b8068800069cc1da53252e1073801a716e2073881cfa061077f97fd5e4348b06b981aac46b06d90183109f941bf406e901b34263068950ad88018a3065cd0946f98a58a9e001a7272c72b441ce1281ae546a06d8c18306f106bdc1cbf069c01814941ba5077f55e0021d4c815fd6e0073e01e28106f018f7538642a041c672eb06bad5814a9088186423562e6376b92f0065a81b77635c5d974a040069b81da0728341cbd181ae146606cfc182c06a9c1cbb069b1c52106e855d17e83fcc801a682bc6bd073d5358bb4ba85095cc186206fbc8f81aa106880187e420065b98958919001a6d075f01cf4072f0506bc83f81cba069adb52006e8125435d5cc183d2ff0699cd40c06b811941b3e2ec2e94d6060ac1df838f5f9)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x400a00a206598186262b76062a47f6f5001da807d07c0a20710780a107f061cc1b3e7bd061ac196d3ae3b041cf0d07a95bcc182f0619c1ab9075b89c14fc18310659c186166e3c32dd4e0120025cc9410698cfb862f273d22447c068bc227862a7e7571001c41b81f19aedd7592c11ca8002e9cc8172e6233ef072ff2e758ac1001e81ec1a32073f479dfa8414007507707907a076b1af402a5d5c15e40edb738055a44a98881a7f068bc1cfa3e67e7b7da42a040070073075f01d81a41a01d41c4183b06ab41d62264114cc18250619c1b327b1060fc1961341ee273d062f41da827163f6f73a2676539642a046d8e8c325d4e01076a84996fc1a7b001b41cc1941981881b81c8186406cbdeb8183c06c94183806aa81d3f071941bf306e941a780698999418ba73a675076959cdbd18fc6d1bb5d6990a817af06ae425d486015c1a26b9da52a04006b078c41bc1841a9c182981bb100dc63304187b0609c182576000dc545040371904106df819a1633634b8ca73a04006506406a078b19069060ec1b2610182f06a841d3607b901cf8203073e81a7d231076803f09882e550a017ae375074b40075b81881e2a7da067068063060b41a7f074d06068841cfe0618480749018af0699c183906c90037194c12350b853280486257ad7ab95a643a041d290b9532804dc0064189506307bbc1a2c 0x42846077885f41bfc061dc18af06c841db62b85a7062a419b1063e418ff06a9418fd7a407ca81a774eb06a845113c001cc4001719620a0429c1ce426e6800bb069981a3e578074a40069ac8a93b000e00bf0e20e10e50b70e407c0fc0709c1da9063a08901bff062d81ba10608018ae066c018aa06bf01db10629019ac0ac0778c032e148119ed825cc8601064a018f8064b2e5f68ec107189df14f4186f53a193063d4ad81a6f3dd64c8681519320a054800077942e42d42e82f82fc2cc2f02981dbd062c01b7b7fa062a019aa062901af6076ac187e066981ee22ad066901b55f0186c73006a4d58032e5ca012b953677006a850b0190cc01be62c9062ae1f2e568107543180599b6e550a41173141cfd072dc6d5dad52988281b9da43a05da88fcc6550281015a0942123d76876a001dbc0b10b60b30aa061d4197d537061ec1aed07688a90ab97c93c54c54e13d14e508681073dd59800b10af0b00b40a806b0eb06fd8187906bac1da0061cc197b063c4c0097531059f2e5758ec185cb93a0432e54601b93d62b041cf1072ad3b1465882814ee002a01db30a10aa0ac0ad61b060e89ec183c064061c81ae4061b01974068e01c2907ac1d9c9f59d8c00754360401d4c94100b7541041aab753962b072d7592c1076a832d486016b5625141a3e074a54ee90a817f50edb53806d7690a81) (cond (Nat.blt j 31) 0x1005bdce801625b2004ed2d0013a0b8431804007f060ac013872b005a94d0007c7bc005989980079060f00079060b001650ba62080400763a0001d1fd8012d77d001bb900dcb9604006edc0372e501001bb500dcb9104006ecc03725d41001ee100dca5304012800ba752040078dc0261d441001ef70ef001eba00dca4304007ba402e61181003f40329d08101e1a4001eef78070021d5141003cc02e10d01003c402150d81001eee00ed62504007b98037188c1003e401d88001003c8480f0fb769101de47bacb9d54b041cf1071fc1c313419ac078c41e21078edf983881bbb006540305fc10a81b316bd0bb061942e800e80f70fc0fd07afc3e03cc3bdfed9e65d2982c106ee01daa0b607db818616666670b97528041afc2418aab8c975a042e14860106ad8206cb81db50b40658000f70e31c3d43a83b03e01b69077d1fd81aaf7ea726b8c973a06d725ce816be6f0068ac19ef075e03b614e010619217690a81003cc3983b81ce5070941af877476d0020bb775001eb306d9c3c438c2a05062a028c037190c1071c8037255410788c1c21064d803254c816b707a001df30ea0e80e60ed0e10ec0a4062c81b24076e418ac066d0aec1db1241de51a006ffc187e5aa061e83b6e0e010edb8580427bd4be4637d2ad5b0b989e9dec1aa2074b50d55f000e7077c038c3943802f83a43a81dae (cond (Nat.blt j 32) 0x1009bd5369ca810098d4e8026237a009bd0b4026e2f9009b54e4026c3e2009ad3fc026a93ba62a0402684280099c1b25008f552e58a81009914bc0263061d8026273600985ba00260061c4023f6f8008f81b28008f41b29008f01b2a008e25e994a81008d9ebc0236062f002351e9008d01820008cd4e990a81008a81b2b008a46b4022806cc4022706cc80223577008881b3a008881b63008841b640088018f5008881b6c007fc182c008a5d0a986c100899d298868100890c8401fa663007e41ba0007e018b4007dd98401f772f007d8186e007fe5d6982c1007f4ac001fc3e5007ee54a982c1007e4fec01f83f7007dd4c6982c1007d41ba5007d01ba8007cc1ba9007c81baa007bdd2988281007b50e988281007ad0698828100789d0a582c1007810c6582c1006f81bab006f41bac006f01bad006d81bb2006d81bb3006dcc6588281006d41bb8006dd3e001b606ee801b506eec01b406ef001af7ae006c109d88281006e41bf0006e3fb6e5a41006d81bf1006d41bf6006d01bff006cc1c2d006cbfb6e5241006c01c62006bc1c6b006b81cac006b41cb1006b01cb4006ac1cbd006a81d76006a41d7b006a01da40069c1db5005dc32e59601005cd9f4017d6a2005c5db8016a0ed84380401680db8438040166664005d4369d0e01005a5cf800a956f005cdbc000a70d874280400a51f2 0x100b9c7806841ea917f06c16616e0ab0fc07eccbbc192b5240a1bc3f85ec6a1f8830f02b9074d002e606f0fe0e9065c41b6b063c447aa0610c6805f81ac5943bc1fb22ee0a1b85e9f86e7594a812b7074c8006d0fc2e40e706da418ef539742a05e9de065b9e8032eb161073e05f04a6e759528107ec9ef5ef80131b9d642a06e7690a8107e8c18000670f606d16d0e122100cb973041d6607f8c406ab81c2c081fbd07eec1fb74e81eb7b80699018751c9004b0293e1b5063981f2e3290e810e51ea07dfdc005d01e7c1727c3b81fa60a5b8286216e1ff1e87b506984187200a7541045b07843074b839018e3b8ca53a04007b2b4062e1407a0089c9e802f62e64be00bd53d802f22e74f700bc4bb08919b802232bc2e56ff00b99bfc02f1edbfa9b0402e74b000b99bcc02b8067ac02ec067f402e4cbda75a0402e2068b002e1b9da75a0402b32aa00afe5ee9968100af41a2c00b881a3100b87b67d92c100afc1a3000af81a3100adb2f69d28100ad01a6e00acee769d28100ac578c02b00648c02afb5da74a0401e4b9d874a04027d85ca94a04027db8ca74a04027bb5ca74a04027985ca74a0402795a800a9138002a395ba64a0402a14b800a81fc0027e060800270239009f418fd009f08f4027b060f0027106b980270261009f41ae8009d6e369ca81009ced769ca81009c61369ca81))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1061b828a20a21a116d0cb7518048add6e90e810770638018f8062e19f01ab512a01fb99fc4b44e81f000b312d1fe441fae1e5166102221222131062c078878078418252b4066d449c287e0a01690a0c08a01a261aa4f201007eb431661f92661e51e40a6802e06e02c84b029f31791ae06080019080411429b6244c42b01881ff40a2c06f09b418231c19b3278209b8287c064f8282e07806ac59d81d7d0ea32700e1e20b007eac5848905f03b4297e12a2211418bf0608d50d882c10651bc0a3884b54be906811fc07f841ff100da424042a000a19ca2601bf07e9c29771b700d652604035484c12f30dfe04d00359090112926a689c01f41da90a09800a8186e85c04887cc1fa313b13d2301f61f70fc169062946dc19aa06e906d88b8aa430a0941da84e7319740a0418e713e13f7e21bf7bb0fd7740018cb0c4a83f002e15101079007cc6cc8c41a360638462000a30fd2397ed487c47c81cbf3ff12173a16400a7425046c4031909411ae0668c18aa06df459977f31fec74d62b049062bc6068c8b067cc1ffdb85c64b06e31d0e810b85318042e0c4201062e400095423043c00325510106a003cc1ebdb9da54a0419400a6a418f81e51a51e4766763005421205ea5ad1ec00254c841539721a049f818b34b2066fc017a307acba4788400b97410427e706adc197b26d5251630fd6782b0 0x1009c428be1772a6281c41a7926326e06894183c06ffd4ec7902888a0183d1e80ed9438041e220a1fc7101fc21af2380e60069419300b85438045d83d0006d060e41dff0a1f029b862a22d2a5069d4207fe86d06c82902f0006c060e01dfe0a1ec1c620659ae3250e81074ac28801e20a09e53694a810e9001cf41782380099c19c186b06022b189c88b4183300cb974056b1b8c1aec1fa17117e2637f81e821fdc9b46f8c739521a041b73b95d62b04bcc32e55201063e05f0006206199b2262620a89ce17a1e20ba1680097425048f828aa0e01e50a1c01ae76b80be3316fa7f300b7421044f41c6074ba52a05d2e54a817efcb4d62b047c06cc6d403b6dd010edb75804cbd0ee4868126d75b921a05bda172d0e810ed7518048f8196b753d62b042b42b0192b06ba04f4699abc18f3001abd060e49b028aa067a40325d0811390738058028a700dc871047ac7f840a1883bc1ae30b842180419711aa07fbe13694a810b10018340a7d48c828a51390678019e413c072f05f002a5d5411346a60be0cb42180452366641b31a607fac1c380aea97f65b06d3694a810a70edb438040431750b04186f062945e41c330029ed22a2280a5cc29f716e1c212e0a70a0dd9fc4009c42e5c82010a7d4287b066e84ac4bc4d05c419b6061bc8b8186c008a46e08946d86c029f42261e613d13f12b228222) (cond (Nat.blt j 36) 0x65f690a813360ed9738072f65d68185b973a044f4ddc19e6b5d942a054ee50a81377002bc8d432e50a012270a7e42a6b0a2dc28a70a28cac09dc4ed594984e88e8c227026d077f01e221e97670fc0a2f41e6012b069cc6fc00ad1029f82260a2d8abd5902a6a0a2989d8980e848eca88996df5952810cb74280418af069b0be85cc28ba1280088c2a670a1fc4dc2c02a2a2380075421047a028b20a9b01cf9403dc28b8002a6d2a8061267062606d0b9028fb0762602734cac07cc28350c1e641640a3bcba81dc5982fc5f02d5086011fe641d671e6071e4f0160a9aca99f26544ab87c428331b20a606ab828b527513b3479598449c513c102929061c802a509413751fb0859c594c9828ee2381391a176500ba01ae8065d869c523836b0131af0a30a9a0a8dc26238aac7b828300a2c8a1e263e1240cb5438044e09c44dc28ef1ad1818653721402a5c9c11f70cb941ae5065cc6914ee48681234367004d05844e4c8028e823213317b73f005d85ddcf81ae21321380a39c01a8078b419772fe00edb5404506ea03b550e011f206afc5c402620c97548041923071ac1e2b061941ceb439721a04029d49411ee0068849c8889c49c03250c6011311290739c28a40a2f88881afb1350ba521804ae018b7232066a06cc6b48f018fe17e1e607898193f487a2e7694e815641fc319520a048d8f (cond (Nat.blt j 37) 0x1006076a8018bb0018293d0063390052f10042ec0030a7fc0082a200102ff0a4b4abcab0aa4817f2f51f82bf0a28c75f3066ac36dd52010a3b88888b81fec1f02f50db9548045d01a331f11eecbda54a041bf326b062941d3f065bd48652e94a810db9748041e05e002829272a32e40a3dc29e72bd1ec2f92a600dcb73048b86d72f6dd68106de81b4192b1ec1b20db95380441b00c9ec7a9eb41b3173585cb74a042935002a7c071e44c819ff0040a4849f4af828f12a02ec1eb070f96dc7a4bdf236e5e810db975804293120e8c00e706027526d2bc689fd90a5b8a90bf840a3d81b77065f03135224074fc28ba336b97c64b0400a3b04e84e007560a5ac28bd2a10e426a5c2a710a8bc1ea073b73d18296f0a58429311621612680a4b5df4db17fc40cb9828eb1b2097841b761af2323ec079880323138067b402203b3009dc9d0ad45a828e8065d819f51a71f80db753804026d0bf265481e7106a8110c9c84e8adea5fd92c10a2ac026b263401e6f069f8cd81bb710afc7982a282365740a5909e9cd1cd8ec451a40af00a9753041afe22a06bf41e2e3ae775b7d642a0400a3849a4690fa8026723f301e6b069e8cc81bb30c9981e752b72bb1e2081a7e2301a906333a13a20df819ed1ab28e8002ba1e126623e2c1e6a069e4cc41bb20c97528049901e732b52301e80a290586e3690a81 0x10020cb23200354d0a70032d37610030a58400ca8400caec01032dcf000ca222004281bab00529f9001429780052e10072fb0072ae007237))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1709]
      cases h 6 10 13 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_case4Proof
