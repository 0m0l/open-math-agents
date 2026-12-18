import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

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
  h 2 3 4 = true ∧ h 9 10 13 = true →
  h 11 13 14 = true ∧ h 6 10 13 = true →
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
  h 2 3 4 = true ∧ h 9 10 13 = true →
  ¬ (h 11 13 14 = true ∧ h 6 10 13 = true) →
  h 11 13 14 = true →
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
  h 2 3 4 = true ∧ h 9 10 13 = true →
  ¬ (h 11 13 14 = true ∧ h 6 10 13 = true) →
  ¬ (h 11 13 14 = true) →
  h 1 2 3 = true →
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
  h 2 3 4 = true ∧ h 9 10 13 = true →
  ¬ (h 11 13 14 = true ∧ h 6 10 13 = true) →
  ¬ (h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 11 13 14 = true ∧ g 6 10 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 11 13 14 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 1 2 3 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,true)],[(1709,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004b8210c8601004b01d0c8601004a8190c8601004a0150c8601003a42dd942010039c1d950201003941d94c2010038c1d948201003f8210c8201003f01d0c8201003e8150c8201004b003b72901002940372a4c101300edb84040140372a0c100500ed984040281f4036a610100807b00da98204018032a60010040a500ba984040000003f0428802ea60810000002fc100edb7404007d00ba9760406003661c41001f0037298c1001e8036e98c100f00c98610403402a61841001d00369d94100b00b97610402402a5d9410018802e1d8c10018002e1d84101e100261d94101c000001f040261d8c1001a002dd95010019802dd948100190029d9401013008764704044021d914101e00765460407001d9510101a007654204010036a4d810000002bc100da9340403402ea4d0100000003c100876330403801d94d8100c00765340402801d94c8100000023c100ba92604000000cf04036989010000000bc10076522040700290c88101a00a4320040600250c9010160094322040500250c8010120074322040400190c90100e0064322040300190c80100a0054322040200150c801006004321404010010c848100000027c10043204040400288414100e0062105040300148404100a0042103040200108404100600321050401000c840c10000001fc10032101040000005f04000013c1 0x421aa00216d005fc7c83b6a62010021a8005f07f436ea6201005f43fb6de01009c03b72de01009b83b721e01005dc3b6e1e01005d43fb6da01009a03b72da01005c43b6e1a01009903b72d601009883b721601005ac3b6e16010059879c2ea61601008f03b71d601005943b6dd601007842ea5d601004ec2ea1d601008d03b719601004f43b6d9601006e42ea59601004cc2ea19601006ec3b5d9601006e432dd9601006dc2e9d9601004c43fb6d201008903b72d201008883b721201004ac3b6e12010049869c2ea61201007f03b71d201004943b6dd201006842ea5d201003ec2ea1d201007d03b719201003f43b6d9201003ec3b6d5201005f431d95201005ec2dd95201003c85cc2ea60e01005dc2dd94e01003b85bc2ea60a01003bc3b6dca01005ac2ea5ca01003942ea1ca01006f83b718a010039c3b6d8a010058c2ea58a010038c3b6d4a01004fc2ea54a010058c2dd94a01004ec2ea50a01002d42ea10a01004f41d950a01004d42ea4ca01004e41d94ca01005d02e10ca01005c82dd0ca01005c025d0ca01005b821d0ca01005b02590ca01005a82190ca01005a01d90ca01005982d50ca01005902550ca01005882150ca01005801d50ca01001e83ec2ea60601001ec3b6dc601003f41d950601003ec1d94c601001d43b6c8601003dc1d948601004c82d0c8601004c0250c8601) (cond (Nat.blt j 3) 0x100bc7ea5d8241004d3fb6942410049772594241004976e594241004bbfb69024100e8772e9024100c80b9a61d90241004a3fb68c24100bf0b8a61d8c24100b8261d4c2410048bb690c24100af261d0c241003fbfb68824100dc772e88241003ebb68c8241003e3fb68424100bb0aca61d84241004b66150424100d97fb48424100d8c3a7f688424100d843bbb688424100cfcd872e88424100cf7b648424100cec2ef7248424100ce42ef6e48424100cdfea48424100cd7aa48424100ccea5c8424100cc49ea61c8424100cbfe988424100cb7a988424100caea588424100ca7b548424100c9fe948424100c96a548424100c8c3a66148424100c869948424100bfe5948424100bf6a508424100bec4866108424100be69d08424100bde5d08424100bd69908424100bcd9508424100bc7f8c8424100bbfb4c8424100bb76cc8424100bafe8c8424100ba7a8c8424100b9f68c8424100b97e4c8424100b8ea4c8424100b843ee60c8424100afe9cc8424100af65cc8424100aefd8c8424100ae698c8424100ade58c8424100ad7d4c8424100acf94c8424100ac694c8424100abe54c8424100ab5d4c8424100aad94c8424100ab03fb72e01006d43fb6e20100aa03b72e2010069c3fb662010092a40edc9880401a91ad0edb9880401a80fea9880401a61f90fda9880400c5fc0105c800c5d40 0x4c86942c1012f5486902c1012ecc86902c1012e64868c2c1012de0868c2c1012d58868c2c1012cd4868c2c1012c50868c2c1012be486882c1012b6486842c1012acba6086542c1010b0fca1da4c2c100fc21d24c2c100aae1064c2c10128cb860864c2c101285c864c2c1011fd8864c2c1011f50864c2c100986152482c1008fe14e482c1009f6106482c1008ee14e442c1011cc86550281011c48658c281011bc8654c281011b48650c281011ac8614c281011a48610c2810119d085d82c101194c85d82c100fd50dd9428100fcd05d9428100fc50fc85d94281010f485d90281010ec85d50281010e485d8c281010dc85d4c281010d485d0c281010cd085942c1010c4c85942c1010bd485902c1010b54858c2c1010ad0858c2c1010a48590c2810109d0854c2c101094c85442c10108c8550c28100fc1084850c828100d9fea5d8e41006abfb694e4100ff772e94e41005e772594e4100693fb690e4100fdf72e90e41005cf72590e4100dd0cea61d90e41005c76e550e4100cda61d50e4100cc661950e41005dbfb694a4100fa772e94a410059772594a41005976e594a41005bbfb690a4100d88ca261d90a4100c8e61950a41005a3fb68ca4100eef72e8ca41004df7258ca41004df6e58ca4100cd8bf261d8ca41004cf6e54ca4100be261d4ca41004ebfb68c64100cb8bd261d8c641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1b95da2b040377b94da2b040375b93da2b040371c96d52b040371b96d52b04036fb93d52b04036bc96d32b04036bb96d32b040369b95d32b040367b94d32b040561b7da92a040570363b9da62a04056eb8da62a04056cb7da62a04056a87da62a040568b5da62a04056685da62a04056484da62a040335b9da52a040333b9d652a040331b9da42a04032dc9da32a04032db9da32a04032bb9d632a040576b7d432a040330b7ca62a04032eb5ca62a04052d75ba92a04032e75ba62a04056c75b432a0404fe876a32b04056887a432a04056696a432a04056465a432a0404bc875962b0404ba874962b0404b8873962b0404b6874952b0404b4875942b0404ec4b2876932b0404b0875932b0404ab865932b0404ac874932b040327854932b0404a8879652a040363849652a0404a4879642a0402ff859642a0404a0879632a0402fb859632a040339849632a04047a879532a0404fe478879432a0404fc2f3859432a0404fa759432a0404f8659432a0402a9b95da1b0402a7b93d21b04046c875921b04046a874921b040465864921b0402e3854921b040461863921b040462879641a0402bd859641a0402fb849631a04043c879621a0402b7859621a0402f5849621a0402f3849521a040434879321a0402ef849321a040479327651a04047154ba90a0404e321ba30a0404e1621a50b0404bf 0x404afc96da4b0404afb96da4b0406ae876da4b0404abb95da4b0406a5b8da94a0406a3b7da94a0406a1b6da94a0406b0b8da64a0406aeb7da64a0406ac87da64a0406aab5da64a0406a885da64a0404a0b5ca94a0404a0b8ca64a04047eb7ca64a04047cb5ca64a040672876ba4b040670876b54b04067787ba94a04067575ba94a04047687ba64a04047485ba64a04047275ba64a04062a875964b040628879654a040463da4fe3b04043bdc9fa3b04043bdb9fa3b040464edaf53b040435c96da3b040435b96da3b040634876da3b04042fc95da3b04042fb95da3b040437ca4da3b040429c94da3b040429b94da3b040425c96d53b040423c96d43b040423b96d43b0405fdb8da93a0405fb76da93a0405f9b5da93a0405f7b4da93a040626b8da63a040624b7da63a04062287da63a040620b5da63a0405fe85da63a0403efb9da53a0403f4b4ca93a0403f4b4ca63a0403f284ca63a0405e8876ba3b0405ef76ba93a0405ed84ba93a0405eb74ba93a0403ec85ba63a0403ea75ba63a0403e884ba63a0403e674ba63a0403e454ba63a0405b6876a93b0405b4876a53b0405b2876a43b040576875963b040574874963b0403ef854963b040570874953b0405a856e876943b04056c879653a040427849653a040621cbaed2b04037dc96da2b04057e876da2b040379c95da2b040379) (cond (Nat.blt j 7) 0x5518c8681416320a041d50420100029951412d6955e41995ec28cd2f3455fd5a4baf65ba8ec100fea35054dd4bd9528cac1d96e32b04cac500d964507b6590e41ed9430904fc8057307b57178814afc4e54941d508601016a55bdc57107900cb8740432e1ca014e50cb7218048c88e17b81f8b9832e1d2010cb87580432e1c60100ea965052f1390bb8bc0bf832dd46010cb7418049e2a5b8cac10af0a90e9ea9430906a5394ec11baa594e4112cea65439041d50c2016b0b75da4b053dc4ac06b4660ea95309054cc6fdaa406efedfa98a0406edecfa98a0406ebebfa98a0406e9dbfa98a0406e773acbda98a040738cbda97a0407bbb8edc6a0407b9b7edc6a0406e2c8edb6a0406e073587edb6a04073387ed96a04073dcb9da6b04073bcb7da6b0407396f252ac97da6b04011b9000d4c80329d9410025a10026b401cc9bad496e5f69ac101cc1c9321f69ac101cb9c8ae1f69ac101bef236a5a8101be6e36a5a8101bdf1f6a5a8101bd6df6a5a8101bcdbe21f6a5a81013f9bdae1f29ac101bd21f2e5a81013e2df2a5a8101be5bc21eea5a81013af25b696c1013aee5b696c101b96e36a568101b8edf6a568101bc9396e769968101bc2e369968101bbadf69968101bb21f69968101392df2a568101392e32996810138adf299681013821f29968101afe1eea5681013821ee99681 0x15f75f90cb83280402dcc901964a53b049f88b802dd0d015eb06836dd96e53b04006c0705f90e65fb1230ac0ad5710ae63367b12b3735ff965a43b041b95061f56fadf64ca8100ed93507b64c42415af00943130450754318042d403690d4152600da323051ddb735018a97d819ce5f00bd5f20fa0a30a45680a50a6672122066356d8cd802dd090172a594c2410fcb878058bc01950c415d291baadf59528146d0764218065928cac15ab5a9b65da3b07597a8ec10cb6548072ffb5a81017f97902c57983b81dd9983d9b557abb6594e41581dd4ec1e0aa41e41edccdcc4e841d4c8601351e802a4c841b75da3b06dd764ec16fd00da325053e80364c9415253d4a4d365301e0a00f5f65bc0a95be0e606f63e0ee4c02a595410710725e16617f42fd2e7b75da2b06dd764ac1ed96529065968cac11e74ff52357d33f727725723072a965439051b88e2dd368ec1b7d964a05bca54e886c14ef964a21b05bc81d904201a96532905054c82810055e85ae07b5b00b80616300e00652032dd4e010cb754804bb9ef51a2596a4ec16fb571017e17916a81dd6b02d1d62c0bc0615b000986510432e196011418832dd4a0132d2bd4f3525b86d92b05d6188681016982b96901c5a16e0cb8738048a5a6d6a56f43b6df65968100a65350486f16ef6ed33f43d3c7fccc403658d41ed9632907b64c8241))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x148c9c021d09413ee3e406406207e0e83db995d9d065321804214c86010e5b85da3b04398a7e376526f008654006ddb64ec1fa965390432e15201076321804594b0640f2865d93b04b0b8654805098bb86c92b057ac06a4074063c02dd086013e1fed93290403724cc17e52f700b874305ef9fa085340ed0b75418044a83ec591aa96320905bf84ec3a1a0b7410804ff5d21886815e0062863d92b06d3218e81001a402a58d417e0127544f44d5ae13fa9320906d5324ec10f20f30b541080406fa6740647b4fed943904037250c100c964005c840372584187c964a05a95eccba7fb654e4187d964a04b8c021d0d41009864105ea581306eb67f50eb4ba6df259681c8d965a040194c841b4c853a07ea58ca411230ed8648043b61d6015360b75308042dd4c601b4c753a051b51a40194c4c1538621a071f659681fed910907fb648241c86d92b05b8e18f646c174c863a040201d82856d1e9ad3194e81773953a20b0719768ac156500036e1d0177777b0e20cb8648042f5398707f102a41ec066b66362f62b6291330f60bc0e10bf6ab13b0a006f45dfdda5cac1879a9654290487743e62aa748653a040254c9c1074ed95309056a55b6e1b656c1768b65da2b04032e19017406e306625c8c1871007542505ff5cc18803b58884a82cc2d15e02d58e9a884c81f80261cc410b56255e75eb5f5 0x101dd04dc03b689416a66766a200a621304028c80c107f07a4f04f6631a20b04fcc1d4c420100d52130594e886c1061f0f817f0012f3e30928c9d58ed8e55fd3fc1d53c403e2062817e8efbe994ca413003ea59410771fd0720feb748053b45066b8000b8754041981a551cc86810049c2dcc860127a875da3b05ad45b002dd4d01653da2b06994c8241b7ed65a06dfb6568106bfed62090654f58ac106407c4e23b6003f418f5fed96090500097603059f55940298c9410b84218051dc01ff0f81b61ed768063ec2e1d0a010076422042e1d020100764020402e1d1010b874180436e1d2017afb4c973a04ce0021d09813e56a51e1f658a81ed9fa6b07fb658e4166e46a739621a052b7e98c82416d042c5400e932f66ffed9629042a6e365968187d965a06d3258e810b875480476b242c87d932a058ed9fa3b042e1506016a74311210b5421806d7259281002f99905063a57d16d01b658a8c2c13f34a5417620a042e10420101bd82e8183200dca3304ae6d5328ec106106b064d8b07400431000505cc8281417630a0401904041a9631090658e882c15fa0076310057c42e1cc601873da2b040547631a0551d88681963a21b04d857e400aa0096521061f654a81ed9fa5b05fcd8c400a66b6fed9529041f8037254c1b4c953a0407386b20a20d9641805fc5f060061761062063f4f0677f5) (cond (Nat.blt j 11) 0x4198187a2251280ed965805c8658f68ac100af4af06bdfac18770649dab402dd8d0100ba736042e8c86016a20f4654ca3b04182b063e4fcc0298c9c13f000b9736042e4c860100a9325059b419fb67900b7644041a22134062d1a065e819a1644f4037218410c206e4070018fc061b018702e0147dc01a3fed862907b63e9ac111c8c01a007c0bb2f41e70b4074010952fcb0f57257e56ef0b8621804501ee45f439418f125f8ca067e4b7e1304ad2f418373e334e0b2063cd8f46f018f51e621c8c3f3ea590a4126916966067e12e0eb754804512e1f51f312f1f21306ebc86da2b044c618f68ac13adfb61a8163e0618001202233c183f01ec85d82f818ea874ca3b05eee1d368ec1067c32d368ec17b7b74ca3b0448138018ea7e20bb0b33b80da32180402a4c9c1063998c0ac8a9018380b764180449998c21fb12112b6331fc13c12923c005b99b02dd8c6015236e16e712323a0ed86580407a716b0b30063212043ceddb28ec1369060c42dd88601447d12c08d44904887d40167062f589c1cc1d01d818257af062e6e1368ec10096325044c08c8e0610a80a201dd059001cc84810b8721805d062d018b6062e8ea802a58c813e707d096321804fa01bc3ae1d20106d00b8742041c0037258c100a63230418d300cb744058c4efc68982b5143fed9659041b8fa8e0018e92c3b61d201 0x17a41267b27620f706c739521a04bc92e43dc5fc48a54f68ac100182f1ff0e31384b3066bddbdcfc3a0dcc3c194e882c10ed417530a043ac58d6e40060e47f1ba1ca0d88196866c00eda5505c94585e8d7ad2ed6f401fa28bfc182633806188186a33c069b01aa77f27f47f067a38ea8ee8ee01926064d019284644a0062b0ca8713747e1819784aa005310107ea594241a96510904b917843802e1cca0143401fec9f4736f007d0c891f1ae11580321d5017f7061bc3214ca014341cafdbe8863e2401f12ff0698c19ec0678c18bd00b875604aacb9418a00618087f67e87ea7e60b75328042e14ca0100a6435050bd1c4eb44a819273d1d418690ed854804ae5bd2a5fd8ec16370b9732804006790217b4002ef2f51e806091b99b71d6be130064dad31d8e810f842f068edae41881a631750e2064fc1a3964b763a0419ba00b86460419b3066dc01d50d41754ca3b04183b2fb10206707d01fc87890a83f82983983ec2e58860100781af81d133dd5258ec1060ec3b65d601973da2b05cb5bf65ce886c10aa0b731080401ba0628818ba066b019b50f70b7540804b065a450a232d654a20b05da1be02dd48601875da2b0402e32e27f11b5061f4192d67b065941a9acc824a6ab0fd0648cfecd38f068a5a9d00638c1a50ec185fec4060e4ba5952486c116b5b8863da1b05be406b0)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x111e9018c22b723d066a8af8043522a541620b047d00061f4985cfc1c4e8cd9818f1061b4dfc1a019af4a9168062a419b31267370fc066d46a43c151f406afc41f51ab1af22c32e0eb7418043a4cec80ec062981abc1ee5a44ea25ca1ce82c43a0d1f70e4c86da5b04a989848e08c08988b80061e88f818b406e363063b819419ac4a61237341a6066c860ea062901aba0ed1ec5a23a073c061a8df059418a6066c03e5222932b0fa7e406ac0032dd941b64ca3b0418fe4a20ed066d07c57b1ec98f87a1df038c7cc3903c4394af1c884c8aa8cb5fa003ae19010669c3ad95201260008e4187506933e063a418019a737b73706194ddd28458018a1066ac3f9cbc3d019ad1a10e83658e94ac172000dca5306d3294e812213230f27bc730062981aaa7281621650f80ff16332717d12c173007541204cc04c4ea49f040a64ebb7ed96a045bc01d884811ae0f21aa008c9e89dc86a1952886c107631080432595201531a20b04a9c197600cd0183d22d065ec4f91d419a1066945a43a92d52cc037259410097325044e90152bc48c5a02e15020116a06c17e0629bea5cca417a72f60e81f613206c06d77976906e0f7547310a04032e060dc89c1aa312f065d458c197b4ad136315ec19794b70e90eb0e41b513846f0b87538049b485685640b87308045dad321ce81739620a044e4dfc029880c1 0x43a13b91f818fc00acc1c018f73a806c95316f062b41b2f068ac1a2753d2b64401d08501748321a0598418290609c1aec874b92b061d324ac1063dc18f52cbf4c8a58ea4ac1279060d0183a065d1ac0e84dec98c19fa7ee13544032e19810c8654805932e0e8140bba19768ac1065a8ac31fb61a812a50fec748043b195201ecfdb6a040063a4de8192f3bf3bb064fcc99d2e8868176a7f4065a873bc24193c00187d067dc19fb0600639cde0d993f45a1dedc063ac2067a4bd9da4ee4c9002a20679018e1061f019f67cd953f059c0258c8c14f30fb52b51cd418e5779067e5ddcbd418fb754ba3b04dd419f26418e813b0cb84180577bf7bd46e0f68ac10cb831805d32e0e810098311043f1d06010c741080478e595042417e2005410307ea4c4241064f02e9952011fddb85109071fea5a8100a9657040214c401a95310904026f062ac18690678d3a44d1d946dc3ec18b53018b37672018b74f94e100a953105c88d8c320c8601008632305520c868100c8634047c8df8c1ee1fd26c18b8c02691818ad761874ba3b0418b073e33d06af1ce84d402a480c16696a12bf2f55f95fb2661ef37db86da5b047a89a0214c82012be0018a02647620743a6369063d018703a2062b01ac1ae0066f019b8066d819b24ac12916b73a1ac0ff0f31f261cf87dc8bccc4c4ee5a80f12317281c7e0533f) (cond (Nat.blt j 15) 0x1069f8fecf910e0197a854ba3b04182187b965a04290721fe81a7806088186427314215042010875418049b9d52e4ec13e4065ecdd403201c19a42b906181ff818702760f1931a20b042f0196307f7fb0cb96580772e4ca410b9654804abc9c03b0dd8de51b818c19b674b931a0402fa0b7064f8fbc19cee10f991b6063d258e8cac12ac061fc1a717ef7f136c06c881a3f376201a23360373875ba3b04d85f0e875480419b13f674b621a04cddd2d94681338965a21b072db68ac10618400af064d8f9df3b04364418ec069a8d9419b8068e109019a6069902edef212e94e812bc7eb7ed1ad07106bc81a7d2bd33f00a965305fb8da42fe12d94e811605ad2212e54e812f1061e81a3a0652f40630e8654804fb0fa83fa1d20120ff10b0197edcbfa9b0613194e81e8fdc6a04b9402e83bd3a642c061b8fe81a741b157e0b67b0067eb2e7696c15a142774cb93a043b21d2010c8721804ecc8eddc7ed96a0403f0063fcb881fc19263b73ce80fd01976067d002594d41067acc068cc1a3153984b963a054c069479f72e596417ad4277ed7b50cb9748041a2a0e47e872c4e806199ab98ca942c10cb9418055f9d2588681087410804891064c8281931a50b055f032e4c601001cc18fa3ab0cdd0fe819e8062b9d894c038019706a04f20cb7328040071063e0ea41b26094e81a280629018ac2bf 0x419d2881a246983ef0ecb9780612e5ce81753ba2b04025d4c41062c1880186e062e936fa55723c011ec4a819b14625c542c47f068842065941ae506afc2b91c111af06c180129066c1184442b47e06780706ef86817894e0032dd50106aa432d4ca015e65aa068b804c1a73126066b50f97b4ec0193906584dd0fc568d3a419b1011d8da0494f942e5d5201191066ac21d4ca016c025d4cc175b963a056e91d119c8a4193c067d8183a06ad8c56862225524c868100197f362470303fc19a643706e808b418a200a63210418ad22e060dc1ae706b8c254c82010753208043ed79d58d78cb9d6ce16e58e814610cb97580432e5520117e4421d50201691ad5258c681067b08a2132e4e81549310a05b9003377819bb0f4065ed0b07cc19317c2a8ba8c8818bd06abc1aab06aa4ae8df8182d060bd09091e40f0324065fdfecaec7c8afc2e430629c187700a9213043c1ba9dc0f900066ac3c8197942a70ed4edae1b68ac1548621a04f8431d50601418320a05d72e0e810b300cbd6060ac02e59481066c03ac19720ae452066c8be4fed6060981824064a0ac41aa006a881aa61ea062d0b8508c182c3ec1f74602c19a228917fb63da2b0442a03a73aa0c87548041ccecd0f019e6066f9784cb63a059008243215060126172dce8106688df2dcf68ac13ea27200c9838c196a3419aa39ff81920)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x42c401c2f4c062c85cc19fa4ab4740b30a9068e01a3a272064f019ae06ca19990cc2ad3981a6884cb73a04379f3a632b323064941882a5ced886810aa0e2005c019f7244cc2e818af0b60b7068dc02a58dc1066062c36dd4ca41063069ac1923063cc2dcc9c2cc68803b00b71818ac16d067d12951b82b42d42cc9b019a806c899801b24070a89d418a8062981901c26068d03dd1cc010c40814232fd068a4e804c190ae753b92b045b772e4824100962030403ab4b90668c1afb270062856d41afd06bfdf070845a019ef4a06314694bd068fc3b12b81bc3c07b440095412042a45d8186c1e1f2e5681012d8ea019a006be09b4187e5b2165067b01afa47d06bf18b91992e81a3c0e94ab0ed0eb06cd09c42bd8e00194c9c16c1a2b358ad49d4948a0a98193727b27c2418e90639e1d6e8ac10c752180456630e006d068dd2d4321d06010e0749521a051c98f43f02db1fb656811a301d24c86810e80e7012b43881c201a2270954a21b049b418c9b0187e749631a050654c2810e3012a419b837b3c1bf1138066fc197306bb51c01aef6214394ad068bc2f11f9f1bd0cb971804b0a162a00a6531041b92a41a2b06120021d4d0108753180421cc86010097323058cc98018b5063845a1c8421cc420100973110404a037212f066d8196a06b9119c1ae65f84304a4068982cd1d4606fa161b4 0x134fe80194c8c153706894183900a630304192e6225fc060f02ac183aa654309042c994e902c106cd81928875ba4b0403f46f26fa7f2064a80214841afd240194c981071a93d4019509411345e3201b230034fc00a76370400c1a2d0ba63280404fa070f86a41a300f30a018880406a801a346645b606cf81afe067c82e594e01749653a053b44b401a6068b52f81f41c3f0f0069b4300a9633059c0dc13e94e11b91c19d80068f4f9c1ec1c3d1a4068ad2f03b919d1a01a6b0639562ac066fc9e018bd062fc1b3b06ce59dc1bdd06384ec92d0c2741a03b4068bc18ab28a885a470c19271a1060851d55218c6811b536e536001a3b1a2068a52e83b119519819bd06ce4aa818bd285f81a2d2050086312045a1a0782351672fe00853230432e14e01001a37067f4f8430750e80699573ac4ae2a6062dc19b906cd4626e3ae0638cca49b41a2717e0689418b917a068a49f41967070ed2d9185188cdccbc19314cac08c82b85a4eccea5d3214e81001a3517c0688d2d03990fd18019b706ccca9018b7105e01a27db86329041a62509e81964748631a04dc8ccc2a8192b00ef038c19b406cb99b1606981227806588019484c13a64a8062dc1c35178067fca8018b306f070c52c018b94792a44ed0b8068bc21d486010b6007532104a10cb04e82dc1a332cc94c9cca001d8c481063e032dcc601) (cond (Nat.blt j 19) 0x402e4c901fed3209072e768ec144057f06c9c2991c41ba366306e841be506ae56bc1a7d574681a59067a5d85de4025c84c158a5be7ac064a97e1dc8025d50410098541041baa008754404566b7730737e7068cc3a1c8601ed6fa3b061fb59681011a4197f064fc18694fc085421804007a07c4675a5069cd5a81b7963106eed6ac2d832e5460112b0d7997902f9e8868c192006489f817a81c9991ef0193c0688a5528cac14fe015c81e41aa14641280ab7ea4402a50c41661063f403b68d41065e17981a24060f9d6590a81729759621a0590a8c2c1087510804321d4601519420a04c7280019eb0095213056a190159d0e41b81aa1577069954f03f432e5ca0106da98881bbc0739d900b962504025884812c196c00a3101058cc197b7af759632a046062d819e4065a16d16881b6c0c87528052a643109061f2e5281529431a058e800095210041d401d484817b716a0a501f069e81c20069d15a81a3853157007b5402a4c0c10609c18af060ec029949414e75aa6fe07106a91cf00714dc1a68069990a559c1a3552c06ced7ec1c772605c2c418bd006542704025948810096524041b720c96528042e994a0100964200432e54a010cb94280460cb92180475fc630064d99528c2c1060f418e15a7062b403b69141fed43090403fc06da1be9bf097f0063c8192c654da3b0568c1b3700f 0x5d524cac106d9a5d28cac10b9741804332854b962a0418e306eadefc0069b10a90ed0ac79004e50f80fa06cb58a44d019bb00a93230419fa6a662206bc01b3875b962a05fcdd6e90a81426062e818e25215225e16e59281301e478069d8cca81518c828106de889c1add2e48681003c43bc1afe0f3071a92ad106c997f01aea00a743104197967f06fd41b2b072c57898844b01b3164da9af41b11981d6a06aad0ae16e4ca81201a6c527631a054f58b41b7574b932a0421d08601542631b0421d50a0123875b964a0419643800ea0fc0c8521804d06cb94c54a151d8ca810cb742806172dd28106a427631a0400e20e44af06bdd7b41abb0bd0b706bf41ca35b45f30fe070ec1c2306f841a7d6796757c6c82e58ca010b96528046aa1ee59281167479007543104c68663106f8e59368ec1a96430904be41925064dd5983c1d6e4ca8106c8adf68ca814b9069b4f98006b992981c324736a600dba33041af3071e41aed5e306ac56a97a419b500da43704029900c1061e658e902c10649018fa0e953f75ba32a05eac1afb016b42cd2816b81c2c46d06ba179002ea1c01066d419750a8964a30b052f819220e50c19387b87202be063d81cc2e5c8601001aea071c01ae45ba06aa16872e7692c1621063bc1d9082014b9537942a30b04187975b942a06df690a8106bc4047606acf2e74cac1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x59c8c2bd0ed66c06ce81858c41a2413c1b6067901b7c074898cc7c81a6417d06b0f7124064f97ade3540bc0a0072067a1ac95271067a82e9086010c1db2072b44883b89cc3c04e57997801ca96ff0054101049cc063952b06f841a6126e0f4651a30b065468c2c1749651a0438dac1fc82ec381be81c09bdd2594a8100974210594a8c2c17f1419520a049a4013463113606d801b625230e206dad9841b2f5989819f91311ab066e41b71073dd8a079c1a396671720600ec0f9064cd781300ba7500480b0074066066f1a98912b0ff6a26706740f7066985a42f479c1cbf0ba621804388385525886810e40ed75180438819a51fe62f754d32b05465882816eb06dbc2d8bf02fe172e5281068f0385ee0062912e06ce84c18fc5a9823e63906c9c4a448c1da60728419ab105f0a1c567b182f8062812d4fa06ce44bd8f85a5763806c997f48f44a0488025909817e1064b429c1abb071fdd68c86811791c40ba6518059dd458c82810b900a916a2568c86810954218042b819b5001c386e456c239013c41b6b0cb7508056c9f91d64c8281063ac1f42c1edc00ff4ee12106cd98b01afa0604819aa6b006cf01ce25f363213d1f10621f31eb441a24067903dc3901972135286915ac32d486010c1973064842e590a0106fb81b400fe5f85f906ccc1b4182162f13a201b3f52a52b0602d30a4 0x11b106ec01bbe1b357e6c3e81be67ea5276e21ed06db1c00db935041b6100ba32604036e4cc10c76328041897a01be80749a1d2e8ac1007421205307781e89db2e5281167072bc1bbd2b4864ba3b0418f087ba32a05585dcc028c84c106ce8037219c10cb9648041ae200fa93505da52c15f83a01b712af071ec18f1865da3b0719768ec177316e06bec1cbb197881caf875b94b05d72e52810ec8758043fb1d60163a021ed952812be2e356fc8ed96a04b8c3fb21e01015985980250848176f1660639c186b2a2064dda941a6f6ad019c81ba417917706dd95901bac6a81b30e07b04ed06cc832e4ca01007632204de41def296c0772c72806bd8589db018ea072b81aee16100db95505d9402594cc1072a01c6adb53109041db506cfc02d50d417a2722069a01c76064c190e942c10618c19a113e019a85c49fc1af6071b8321d0a01159edd941a6973913b066e40258c9011380199c1b7916e06de01ba7074b41ba167706d958f99f459c2ac1b18f032e5ce0127b1fc00974310470b37357612f03f8124749632a044d81de35b807e06ba9bf822e26b606bd0280006ba4b92994c424100a9545050a54c6811f7736005905894c41b7966f06cf41918d028c1d419eb13f1b96750699c0294c0c138afc3064c019ba060c81c36131132064a0196e00a952505adc4b8013f63c16106dad4b81b76) (cond (Nat.blt j 23) 0x1073a61ee94a81071e17bcbedd2e94a8100a430305bf01a6a2f662f074e01ce2954a30b041a6587b954a0448806e65b91ec1ee09ecc1c2113b261060e41ce356206ed4006fe07b56e01c206fc0a02e9070981dac6f606f91af44d01824561077324241ce206ee03071c881c1ae267500a6503041a29007a41bf61eb06ff9bd01be259ae5be84c8182253f1c1ce006ed81f81e2e5b7076f41cee5e312b073a03ac1e63624073f8d9c5948941ba40fd74b953a043f772e54241068c8025940c1016cadf694e8112b06aec19a3001bf01e51e35b006fe1bd07fc4b1ff14e41b7e6ee06ef1013f18907806ff81da46b55e1201a6c140259494106d8588596e4ca8106cd01b7437c66b1636af4ed5e0071a01c280f51271f51ba073b98841cf40660054211043d4006fb07846fd6b01d3806fd1bc07ec4a1fe14d41b7a6ea06ee0c13b87b932a043b61ca010725bb06991cc01ce25e5965da3b041a9ab001d8c9015f606fd81d7c6ad077a41d28073d18a81e2d06cd0ec8566513d6a76a95e956bb7d952a041c610ee081cad7c1a310ef001b81bee6ea5f90096545041a330fd00dc819fe06ca97b402e58881071cc1c7b72b651a0578c006f846d1abc1bb31b65a106fa5b947c03f5fb54a81b6f20b91f1de101da40e9072e57801b1dfd06e1fa96439043dd780af00321d08106d959b8be12f8af40 0x15bab7ca54a04023d06823f62a23306a893a4196206b902dd8ca01b76da4b041d60762065e81aac541c78071b01c3421e89e811ca1d68cac14559145d8c28117448320206ab01a26065f0c0a75f36f3019916cd599995edd59c4063ac1a2106794006272b52e53352f1756645657e4b5c974a0559402990941063a019fe368008d1f22a069e538019731f8067f4252f52b53052c17256d6615670678c18e90639cc9958dad15880233620065c87dc19fc077fc8a41aa4074e0193806aea1d28cac17f16b26af00a964704500642130419fd942a31b04197287da42a05df41f1789ba11957a01961019618e56a1acc6cd8eae17692c1b7c964a05fa018be0b875180419b7751a30b042e1442010124dba5be5acdac90064f9f986676067d1d99af9a9dab40226070bd1071a5200dca43047ec1d36073881cac071b002e1c4814b400b875204193a259c01c7406589f881a7426c181c346e5319c418e2b8da42a06e1b692c1067a819ee08642180419ab62d062cdd72592816a5064f19fd5d1cf00b7ca42a05d92dd7292c1067a59f1a88007090ec836bd070b1caadf294a81639067941d330050cb821806e3694a81067881d30636064c1be9994009bd405e2070c01c2a076d9c99c801bee6e70aa6302c1af806ae25968c2c1633068cc1d2d67e066fc9069d40294c941069d82c5ca2df694a81))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1060a81c343c02618c41067cc3618ca01181daafa64309049913d43b020631000b256c48a527431a0407e6061889f01db200a999c4a902bc79019ed0d96328054bdfd3fb65924106dfc1dff631a40b0439423018f27e206ba09e400ab0087525046c95902e148601019a9e9018681e917f06de878818c1da2019a53d818ef0e015cd8027d66806a28789e881d7206fa019ea0678927250eb721804186f0619418635b5762283e41d7f1c1d7506e94636c62e1b00b754280430606337330e7fa96309045e81aeb002882e1d4a014ad06c9c1af1019f4306bb01d6801985ad41a8f1b90e272e62e066ac26284734ab1b706bbc06b26b3076b01aee001f49d06e5de43a17b53f9bf019e1066e41867060eeddb252c106767d67e009c81c7d071e41f1da81ec9c18f4c00da32206e368ca815a31b72e34c1ee826400a310504a12b068a01ab2076902e9c86014f800a872704197087da32a048068c41f01cdcb01c7b779b7ca32a04a94036dc9010eb7208041c222dcbd6eda98399c841da04fd06b8966a7074eadf19528106af57840267071b81c6f2650706322ba06b98ff0a07afc1e3f1f106da01b3606ca01c2006fd08ec8a18c68c2c112206aa41a3f4f0066cc1969872a30b040250c0c106ba5d769181a16d9a8432dc82016fb075e81a2c06af21f694a816a04f6074ccf06adc02950941 0x1074881820b76ca4b043d41df54ee5270730689c1a390eb875805aa418b862a7ad0feb7580420e45fd077a57f15a08b179402ef6ba0f81330b22322314a75f95f85794a806cc81b36071801c8025909415e300764200400f56b70f60788c1a237760ecb87805cdc1a2006299fb03a4cc81dec248b88b6d9368ec157075cb64a041afccbed96a043bd7cae364ca81001cf1073b43bcb99ac43c01dbb0a05f922d072841dc0368c901381da0074a802e1c88107a22f0679c1a29073cc1b69062b418ab7a46ba0eb063841c7d0c1c3d201dfb32b1fa067edd72e128172f5697e40e106bd81de422600b883b032e14a010085212058bdfec02194c4106bc01c3a0b8632804a95efdb9000e7077a2e1768ac10085326058b802150c41067d5581cf832e10a01070e802b62b80e16a307cc01dad06726f06fa41c81edef4bc81c712c1ea67615ad7785ae073cdb8c6061fd7c57947d17907c578019ed0d5b01e337705b87d8a836594a0172906c993b000bf06b875da1b05fd15f14fc01d48401070bc1af927b6ba01e94ac42f0acdcf1dcc1cee5a85ac0f7067e019fc3c5a54f56981d3a07c46c06ff01db85a20ed9728041925078fc35755ba0b85428047a80063fdfbd09d4c681167002dc1d632ae6790717b3065f41da30f207b6d253873546706bc5db81bff072f403258801075b84a90076981af4) (cond (Nat.blt j 27) 0x163dc8ed65a0403658cc12b7004f84fdc801e6c069b01e60178081d647f506b7a1079060d81d9dcc4f1d8c1bc1b98fc013d171069ac186177207294019509814e56a91226ac0ec1b065c932a05fd818f30feb87807aff71a8100cbc4e1be81a74063d9f9dee16f16f578dfbdfad7c18e01d3e6396e14e717200cb84ddbe41e230f1101efa7b75bb07c5e26e57ee063d41835061b57d46a81d3d6e0072a42e194a0173317006dcae3b65a815b663663500cac4d44d1bd81ca4353078801a641d9e81866061801b41ca6072881b8182c101dfc7692fc320069a03b594a015b416c2ab06dc61d358ec100ca04c44c9bcc1a81f967340cb6528041a818283221818e41b372d16a063d01b7c06ce1a807074d9f9dd12e060b8d952a05ad00075981c7e077e802e614410640740b9532805f8c18f0074c81830061a01864071f81c7a2fe00954250418bfb7c954a05c9d9e81b7600c81bac4a44a81f2f063c41f3106eec1cb10e307de08e4934c17b071e5ee03b614a0111d6e1d2811210087541041d2c0f07bd7407f01250054212041c744f7075801ac18200bf061fa1769d281854da3b041dfc2b3071f01b725ee070888f01c418b400be01f2d072c40258c88100a9435059e818a97fb074ec06e00ff2f50fe078b08b81f24063981f2606ec02e002a4c881068ac5bdeb15d0036e19c121ecc1d2e 0x41d78526074b959c1d3c074f802950d4187da53a044c188c1e68067900075d45ddce41e61073fc7a41826075f5a857c41bd9d81e791e6072a41da5074a41fe60798d3b65ca3b041df606a9826ff060640175674569483c81c716e506f840369061805d0dadcd85d44b8f078f90078a81ab82f406fc01db406a801cb60075216041df306a8c1aaf00ca870041e3e3bc06fa01d24075e1fd8182907f73f00db83304a241931064bc71e0073e41a41ca31e3ed8fa3b041e720ab742a09fc1e7e16e0ed82180402194841b8d632a04036189012e407176f3c192043133430d1e8005b01ef7069dc3cc1f85a42841cbb0a6079e4ea418fd0a0865a32b0579deb41b7413f2a4079880075a1cac1cab7e8075bc4078cc1aad2e906f94ba81c61070841ced32106ce45904e04e4033d1690759dca81cfa7350c1e3206ab0ba01be43b206ef818640618002e18d017aa0a0069d41e75072dc1f9ab4ba01c3f06ffc1ceb1372ff06cdc033d167073e01cf60676e1064e8186a733075b1ff40165727078c43d81ddd664073b41a46ddfd0353900b7544043841c6062206ec17bdad01a7400ce858c591c941d41ceb0671b57f2078bc3d1b662069bc1e651b2071d43f41cf507ec8d079c4be41a715e45ba069fc1a0192306485d98c069cc6063ddbb21f25968142732a075a1fe41bc1f7b2fea6c10b92701bd)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41d7a10186f7a5b8da53a041ca300a9503041b6a06df84f86d00076cc6d4eb1ddc537f07eb9c801d73075dc1abf20efc1fef7a007df01eaf5a2068941e636bf076edb062e4589e901e670c1be963606bc45841aeda96f53b041bf40618c4e18fc1ae400ea0ea9dd4df41e61062dc1fac6fe00a6534041fea1be57d071f818616403a80dbf05ac1b5e061e018b55c1e67077c5106bd41abd0658c197b136b75c94b041eaa12f2ea00e986bc1dad1b07716b906ae401d8c80157b079e01fa507e881ca8071d81970008753106e1b68ec16f20c1863076c9898d079b989c1bf20063210056dc306adc1d3373a1fd060e807ed0e106ae01cfa07ae0076b1a9079cc19f732907094d0659c1e75074ec2077d41daf06180182a0609c189f001da61a876a065a819f6072881f7f079d1ac81ab206094862224183f079a988c1dba06fb96d01ab475ca32a05cd81de1060db1db68ec106fe81de427f101ea20648ad71d9281fa94309041c2606fb807a26ae07095a982dd90a0106fa80075fc685aada801aad0c1f78071ed7eedd728ec1079896b01be6001d7d37607a843064f41e6b6a912c078c44e5b0628c1dff06abcb12372812077c0054303040370061b4dd01d315760097631041ab8601e32001d7973d37207685a957d41e6506cbc1d230730719c7b41e7d060a825c5078c4193906adc036d17a 0x46fc19e2071b80354c4c107bf407b4066b81caa0043210045c81daf07af403e5077b9ec87c175818a7077d81afa66b063d16819c41eba06cd0dc01c6c1e10f61c1b20081afc07ba81ce83bb072a01b24066901c365fc064b1de47a81865071c0186b06ca01c3800f90f987bdec41ee906cac1ce73ba1e2078ac377e07d84187e6e62320d96428041825070d9cf807af1ed1b96a7072941ce51b50658c1baf641a30b05fb5fb8dc01b68517420a046e403bf077ac18b37ac077a07a81af457a66b4018a1077c199418ee2ac077f01eb4441ce23a206ed0ed5ad9aec1bf606ff1d064c2c16f76f01eb0799c6a56a81afd070f5bb01ceb061e01afb00dca23059cc3b75ca2b041af35ba6e66e96fe0079859905d48281063eca8c00778cee4791e981aee57466528187b077a98fc18e82c1cbc3af06680d9446b46ec06db81b68076881d6896a532a041eaf069ac1c39081af776c5ef070a407a4071e81cba7f672b07bc0187106e899b45e00077801dbf7a31e1201ca71c18780779c1aeb63c063941eab57166206c94d841c3d1b20e77fb964a31b04282b072e0de01c7836106bc01bac0b742080401d04001064f86a42e1c420164a321a041b3c075801a64006eddf4ec02065dc1838060f418390789c1b63073075e41c3107a9d0940079a8ec5df06ec0260c84124e8c0254c84107ec41e78723) (cond (Nat.blt j 31) 0x41a4fb81c693bc17b064f4007885f90196607288f9c1c6c3e801f8c1b6706cece841965071f403f57e2067073e0a06ef8198fac1c681e16ea065f803f4077f1f8419418b6078c41981cf7241bbd06bbc1ebd00ca622041eb6066e81ce4141d01dbc07ba8286307890fa428690a19c61bf065f8197c065d9db9ba1c841b2e06cc01e7e1af07fc8307ea01c7863c06cd3fb618e410718ced97d0193706ae45d403f17be1fc063073883181c819b8076e81ee80a19418818b3078881cf406ee828610a19c41bd065f1db01b2c079f06b41e2e06bb01eba065d1bfd1981c7207b98ed01bf007ae0f9c267d06ad1b6a706cc1e9418ab071881c70628078e81b282f56fb00fc1ef41881ce100a6313044070066d81db807b982863060062c41e20073c81bb80a0fc28650064202046e8197976906ca41e791aa078ac1ae907adc19716fc06cac19776e307b8cec41bed07ad4f901c2d06fac7ec1ead06cbee3259681071b01c3e1700629c1ab45ef001df67b9077d47ddd062b81dfd078a5e072f4de01b2107b859c969c18fb67806cecddc1c731e80fd0818315d461b9c1b236ff6f606e841b7b72e075eddd41a7f6fb001df53ed1f6077d1ee01b206717018ad077f01ee05a667706ce8dd81c721e70fc741cbc00a931305fb01ced3ad1a906cc418f9072b4dd90a7fb4c42412c1b241437f57647f6 (cond (Nat.blt j 32) 0x107cdc1933175101cf3064e41ea107fb41ff807ddc1ee507a9c7d5abc2a41ce3063d01ea307ab42077ac1f6b062a5acdaa1ebc1fad07385fa801907fc068c81a7a068c02d4c86010c1de72c400c239390bc47fa33713a0a0a81a2c66f077a81de60f3060941ee21f2063bc1a78068b81e6a0ed76480419b3241f33a86f93b041cbe079f800c1ce90020a19800c91c18340b64218041cb407da81de20ed13407fc419a2079d801872324287f30a1bc1da90769c1de1076fc3b01ef7065f47ac1eff069c41a27a84f93b07b7ea1e81079e40110944bc00c28390020a0e804207ed22b07bd41b350720748c1ce33f63e3071063881e31541bff07b9cd1c5071c4183f25ed01b716373ab1bf06cdc1ca7071d41cad0c4d832590a016f670dbdaac1c6001facff81c01d213f42c5073841ef33e14c1bfd07b943060f56f55058c2c106e45ca81b3a062fc1e3a060a81c7072c72b00ff1fa41b418be078d4300cb961041ef006d073f8ef8806fd01e2c401be406bd01eb8067881cec341f01de407bc81bfa07b881cbe07ba0cf1fe5dbc1ca222d062d478469c30609c1ae41c03fa077ddf9c1e2622507bbc1b01cfd3bd1c1bf3073acc3c1ec19e10778c2a41ef106f8c1b2f6ab067d41c7f6fc07ddc3b61060106b88512f6f0066e040c1b3c6a50828273e31a43e8066d81c3c00fe1f941a81cfb341be1 0x10040832a75eb004076dc015930198015b257ec014422152886c100507ca00101fa70056002a19541003481d240031df940089062f40081930002079f8008531bc4006246d306389d81a51079a0183806c0a0cc1f206ea06391fa81cfc06095fc01fe87e87e70021c9d9eec01471ad005079c5df401442730e70060c1a330050a1a401818310749c019194218c86010044637b700307e9400c180da4009f077e400d0f51e40081ff30099d0f4182807991a701ff8064f8680f073f9dc06081eb2063fc1e7806789dc45a01fa0077d800799d26d0f152660609c193d17f008643104d073f1b84400b854004e843f81967064fc1f7d7ae079a41e7f063e969818a6062f81cf907e841f6b07bac1bf1070ed6ec500a92010569c1d64001823450e17262064e45eca073e5d9070fc06595eb01e670a0e82838069c418f8105e99f418a40cb541805e981cf67aa07ba16e01bb676cb83a056913b01d6f001e644b6cb5da3b0402dd4cc1008f1ff47450c81ee1))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,false),(1709,false)],[(3038,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42c42ea1ca01002cc2ea50a01003e81d950a01002bc2ea4ca01003d81d94ca010048c32d0ca01004842e90ca01003fc3650ca01003f42e50ca01003ec2e10ca01003e431d0ca01003dc2dd0ca01003d425d0ca01003cc21d0ca01003c42990ca01003bc2590ca01003b41d90ca01003ac2d50ca01003a42550ca010039c2150ca01003941d50ca01003c43b6c8601002c81d948601002fc2d0c8601002f4250c8601002ec210c8601002e41d0c8601002dc190c8601002d4150c8601002cc2d0c8201002c4210c8201002bc150c8201002f803b729010019c0372a4c1002e803b72101002d403b6e10100300dca8304029f00da98404021d00da98204018032a60010041402ea61010000000fc1000008f0402ea608101f00d98710407402e61c4101b00a98710400a200edc6404007c00fda6504007a00eda6504007800eda63040107003200089001cc00002bc100da96404007000da9610401402a6184100500a97610401050098765040000000f04000007c1009876304006700cba4504006200da63504006000da633040000002f0401d94d0101b00da625040300190c88100a0064320040200150c881006004321204010010c818100000027c1004320204028010840c100800421010401800c841410040032103040000007f0400c8404100000033c100000bf040000005f04000013c1 0x7b698c241002efb594c241002e7b590c241002dffb588241009982dfb6988241002d7b68c8241002c7b58c8241002bfb5904241008f02bfb6884241008eb65c84241008e3f9884241008d81fff5884241008d0297b5884241008c88d369884241008c3f9484241008bba9484241008b2a5484241008abd9484241008a3994842410089bd90842410089255084241008899508424100883f8c84241007fbb4c84241007f368c84241007eaa4c84241007e02de60c84241007dbd8c84241007d398c84241007cb58c84241007c3d4c84241007bb94c84241007b254c84241007a994c84241007b83fb72e01007a43fb6e201007a83b72e201004dc3fb6620100c1e60edc9880401391e10edb9880401370fcb9880401360fea988040084fc01331680fda9880400c4b00103fc00c49000c4dc0103e800c4e40084e8012a13f0eda9880401281290dba9880401b00fedc780401ab0fedb780401ac0edcb780401aa0edc8780401a50edb8780401a30fedb580401a40edcb5804017f0edb8580400f60f70ba985804017b0edb7580400f30ba97580401770fedb480401780edcb480401760edc8480401710edb8480400e80e90ba984804016d0edb7480400e50ba97480401690edb5480400e10ba95480400be0bf0ba98380400bd0ba97380401610edb8280400b80b90ba98280400b70ba9728040) (cond (Nat.blt j 3) 0x1853960b040231843960b040239832960b04037823d821960b040376721960b040374521960b040372421960b040370321960b040223849650a04036c219630a04036a219530a040368219430a0401fb849620a040364521760b040362421760b040360321760b04032433e217650a04033c217630a04033a217530a040338217430a040336321650b040334521630b040332421630b040330216430a04032e421530b04032c215430a0402b917dfeda7690402b732ddcba7690402e1fed97690402bfdcb97690402befed8769040322173feda659040323dcba6590402fe16ffeda6490402ffdcba6490402b4db87649040167fed65490402f6167feda6390402f7dcba6390402acdb87639040161feda53904013feda753904013bfed65390402ea13beda6539040273ed96539040137feda439040135eda7439040131fed64390402e0131eda6439040269ed964390402762779876439040129ed654390402b8129feda6290402b9dcba62904026edb87629040123feda5290402b00f8fda6529040239ed965290400fdeda74290400fbfeda3290400f9eda73290400e7db973290400f3fed63290402a20f3eda63290400efed6532904027e0effeda61904027c0edfeda60904027ddcba609040232db876090400e5fed65090402740e5eda65090401fded965090400bffed630904026e0bf 0x40471875964b04046f879654a0404b22fada6fe3b0402f7d64fe3b0402ffedaf63b0402f4da7f53b0402f9ed6f53b0402f9da7e63b0404a62f7da6e53b0402f3d64e53b0404a5cbad63b0402bfc97d63b0402bfb97d63b0402bbc95d63b0402bbb95d63b0402b9b94d63b040425b8da93a0402b5b9d653a0402bdb4ca93a0403eb84ba93a040429875963b040427874963b0402ef854963b0402fb849753a0402f9849653a0402b3d64e52b0402b3da7e32b0404602b1da6e32b0403e9d96e32b0402abd64e32b040279c97d62b040279b97d62b040275c95d62b040275b95d62b040273b93d62b0403bfb8da92a04026fb9da72a04026db9d652a04026bb9da42a040269b9da32a040267b9d632a04037f75ba92a0403bd875962b0403bb874962b0403b9873962b0402a1853962b0403b5874932b0402ab849752a0403b1879652a0402a7849652a040277859742a040275859732a0402a1849732a0403a7879632a04026f859632a04027b849632a0403a1879532a040277849532a0403b537d879432a0403b3265859432a0402a1829641a04026f849731a04023f859721a04026b849721a040371879621a040267849621a04036d879521a040263849521a040369879421a040367879321a0403a8921a60b0403a6721a60b0403a4521a60b0403a2421a60b0403a0321a60b040225)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4ccc9a42e5cca010702d5cc0358c8413b300d64250765f98ec1061b8d974a05298400ef4eec19460e56c1acaccf9c9fc74bf4bd4bb38f411dcb943905132236236e4e5d298ec12ed1d5973a62b0534803b93b70610fcb8480438160662ae3283e227a0fcb81805400b9744042e5d06010b97428051c88e2a5398ec10b9421806a538cac1312c6e34c8681076321806e1358ec184b973a040358c9c12f2332ea9732904cf612e98e81417320a04aec2e50420194a621a04037836c94a632a042ec03a43a2303f2e1e012714712ab44eb4997aa5d0e41a97e64b0528d1a403990d41b87d64b061ee992813702fc27222c97a632a042e5c8601012f3b7ea6281012e93bf2f6a6281013b72f6a5e81013af236a5e81013a6e36a5e8100e8ee32a5e81014e72ebf9ac101384df369ff9ac100deb69ff96c1014c0de369bf96c100dffb6bd96c1012df65ba96c100def69f996c1014b2e3b7168100d9ee5f696c10149f2eb596c100d8725f596c100d86e5f596c1012b6e36a5681012aedf6a5681012a61f6a568100cdf2769d68100cdee769d68100cfee32a568100cf6df2a568100cee1f2a5681011a61eea568100cf7b6bd92c1013b72eb592c100c9f25f592c100c9ee5f592c100c8f257592c100c8ee57592c1011bee36a5281011b6df6a528100bf6e769d28100c96df2a5281010ce1eea5281 0x10ee4003118cda50fc30ed0a50e35274330e100d64350405b243b0e542b0cb83280402a58cc143f47747900cb8740582819002e1cd8123f2351b516b00b7434050a8ba13e94b891623ac12494a653a0655298ec1432648e365798ec1016a56990e0cf8cf10c82f10d11c802a58dc15bb5b93ad37932717516900d963704a0612e6242f0380f4032e1d2016c58c32dd5201443f023fc107f8c002849ad6e7b64c824132e54589b6804314693f74253f3954a32b05388f32cd95e32b047f4984af404764613a43324282fe64af82e99060113f16b36f5af42d3330b146500a97250402a5d1413002a4c8416170c74218042a032e1c6010cb872804d23f23d0098751044d0fe8fa002a5d5410754218052d81c06a86a255298ac12ff42b231c7d954a047c123acd95e62b04abc8cc05643fa0a43fc00da32504f94dfce941b5058c8281974a21b0568cbbc2e1d06012f60cb8758061e995281128546321a041d50420100fc41ecfccfdcff41c5c2b52e92e10a14e12fb5d6cc657936d2e712937727d0ba6428041d4ee01dca9b65f8cac10874218053974a32b04042558fe803fa99413ed3eb07506b2bb4bb583d41eccf4fdcabc83f11c1a41c41cae365ca8109765b27003b65d0e41d97e64b049dff990c24100b3eb3e73e506f0fcb828043f2e0e011373b1b8d932a0403b64d413ab3ed2a5061) (cond (Nat.blt j 7) 0x45912f0ae81a03b85d64b050e52014d18bd3c120e807116c4ba4b81624284cca01e945564a00a02ba0cb842804e84ddc189e0a93ed0076320042e9cca0157d5ab282e9d52011ee369d28174a632a05d2994e81097421805ab8d654a041851d58007b08d8ea85b9299b33c566fe653090405286235a24ac1360742ac692b974c1f8e90ff95d0db151d8ca81754a63b042150860160cbcebca014917fd380298c86010b706013b4a94a71313f700a960304bd81a2e358ca8100ed6330403f98d4146b23d2e306b2a344e281d55ada3b136300d7640047a08c35d38cac147b0f00ba7428054e0d90e9832e4860138fb8d752a0434bb5d50e414cce404f84cea81d90860147b125180261d04106c47c572108e0c00654210421d50a0100e9cfd54accc405225ed34e802991d8480cd91e11f194945240af0b007657a5600f90fb0fa46a36036c12a1b03f697a654a05d0ad43d2750ba72180432e14a011fbb8da75a05d698ca8110021d5101568b87d65b04dfc0db875490401d50cc1087521804c9c05be46a0f446c4705fb57053a53853633a00d964504cdc1a42e98ca012701a0ed94309050bcbfc7c42e988601013c5294036e5c414640ee46646a3701c0261c8410b97208043a53c01e4025d094106100742020432e086013375ff26b2eb3e93bb0e30a7529016d50f83a1180d1825620a61bc (cond (Nat.blt j 8) 0x10754b64e2953a62b044ded3654e8101bc46a551cc868107201a90452d1b70f563b2ad06f6376395335c1d1d3ed52f07a0c1ac1890a4191207b4614cc00a962305380d8805a752b3eb07852d1b50b60b20fd46157f0d2105187209291bd3852bcce4b30d01699a854a86d03c98e0aa81b02d42c5b94e634636530501c5a52c0fc46057e4680b90a1376e14ca41400365d4c1b4d753a06e35d52810b975480401d4c8c1753a62b0432e106014664b84a6330537621a04c5d88281085310804057a67562c5204fe1a80e627e0600a90a56b90874208050ec2b01d1246e1758ec14b000d6325040576520113e86902942843b13f0c46427c0ac3765f996c10af4b9019b55d18c93f803b65d4179aa93dc6842881f83a42b908402a190c14243b64f807500d8640042e84e09ec036a108147c4a862054184035d5101400369d081380194c9c10065213044ed75329050e49c4287b65d4a410a4015a59913b45dc2d57ec9b4f0780740bf4ef2c214c8201db875390616e98e81087541804ff5054c828174a621a0421d04201001c16b53ac9a5542117f5e147d017c05e8f806905f01d4c820147bfe65329056fa12994e813fb014f18dd3805a82a070770a54685ee2600cb8548059c84891ccfb5e4e106a0660b13f55a737f5951d8868106d085410804f8fb5d042410ba74180406310a20714ba 0x197a653a040359494157e1327405fb6f612a5ff5a14d5fc8a459d79ed765d2816702fe0e0b8d975a065d698ec15f0258d8a1e163e12316e07532180472ff4e512d00875340421d4c60130789ca13f54954c5882c1973a21b0421cc4201017c5bb17a49575120cbd974a058bad365ce815b31300cb9748044e87f03e45917c95e12b88c372e5964166d52b87b963a065ce94ac108732180406e413556d1f756f5730770b40763c2bc8e45119bcbc402a594414e44a84362263f66681e552406bd97e52b04df405e656c56a1f40f50f113c4bc63242a5703f253e3fc0b62ac1ae4e03660ba0b40b801795b815a47cc4c55bc1cc2c01c8b0ab0f40f013b42956b413c403594d410fa06d1c2d44566e653209069d4c824166806e2e8017855ac1bd59d5947bc3c03b04dd2dc21d4ca0128fb14e06a35d798ec133f782b405be6b95621ec12a56806c0a906b102918e15903b43a44d12d18a801d50dc1532760b0450c2dc3bc05bb56153f1e90ea0e61314b15652bf0a76670ed3e75333391a3007d0a83f98c8241016e14f94f079839c38c4b92b8ff02a0f91990214c86012bb181f405b66b112253c53a1e40e50e112c4704ac3fa5605ae6f56686666642ba07c085420804895007f3401d509410af3bc0e71ee291ea12e9ce8185ba73a0432e10201501a80215008136e00854120551d88281)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5ba3b67d92c1f6431090460754318042150c60133a16e0b87528042e1486014a80019c1c550e582c1f65430906e3655281380481a4ac4a8c99dba40701a0ff2e325ca8100b872404a88ab803c19591bd2320c228a84fe4aac7ec0641a1bf09b89bd580030d0664970640671bb00dcb8204be1ad13f2e3690a8143d0e31614713f93ed56b19bfdbecddcdd44e47a48a8b8c1eca9c6a65d298ac10650ed9748046ad6c56cee3654a81ed9f65b0407c1817910e8cbae368ca8100362600dc64304025c4f601143d01362300dca7304045898036e9cc101073f00a96530403dac8039cf002a590c100d73a1ab00c73800a76330402dcdc2d4029cd4029d88c100a73413800973200a7603040211e001d2840192900152ac0113a000d484009488062f5fb5b55b323d16a4bd13e13a6331a54ab354bd3ed2a4bdcbac89c7916b55ed1a59accf52cc71919c5a65d698ac11150d97548042d508601126018ad6bc8e44e84d868494a55b14a74f72232f35a96674af87ba65a054a82e994a0146116346d43913a2e55753351644b71be4637350763208054c96c82d86fb5d78cac13bb3bd0cb8518042a616e992811380a4121754a32b0406236fe5a95a723113212e1794f96275ef5fb16f6c7b0a0d974280530f067842c6600cb421804e9cc953b4d972a0439882460063213050d54dd3e65e994a81 0x550e982c137953126e075b8c954a05290fb806b60ec6fb0e30b80ed0bb0e90a53296e14e70618c1b99c4eedeb7ca32a0579002e6104173f73d4e942167b58b76352d3ad0eb7218041c2a53d8ec1291fcb3236bf3e90ed875806dfb61281c84d63b06df2552813ab84da32a043210860163976d0b7542804984db000e00b86aa0e10b70b167130183706266540ebd24fb552ec1e4bf5ad5af4fc4f06787ca32a051da1f68ca81b5c874a043b61d2017612f7ed8f65b052a95f63b043614ca016be3644b6754963b042dd4c2010b8754804f94067067f0b507c0b60b20a60ad060b1707719d881b8bc9ac92c18e8e9072094fa5bc2c036e1cc12f90691f952d0ea1247390ec3e73d0353ae1768ca81063019b59f02c81e42a42cc28c2bc2a81829518dc03d94d4166207300b821205cf41a4bb5ab52acdfc03728cc1b5ca32a04036d49014f25b44e80d973280403725cc14b06ec50a9aa5fd8ec106b0e02e50d9532805cb8ef03b61520185d972a0441ec0f70bf0d9752806e325d6814bc5400750a41002e1d50132c3b2953a60b0538c0079078072442e14ca014b747d3d384ebc063c07607707060036e5cc143342f11bcc2e10860147c4b627f4840b87428052fceb4007207606c07b07c06906a06107342c6be42e50ce09cd00b872180402e1d10147e2393aa0ed9728052ee50e982c1) (cond (Nat.blt j 12) 0x11f31e5b8ca75a05de019d52588681549721a05a99288013c1384f7647bcf8c06f812f13e13b0b30f637a7660647ee364298d833a2b87d63b04ce068806f612712c13913813c0620f5062942fd3902c43d0de1d91fb087f04727f246c7300eb874805f46917318036e14c13e23ae1bc50037254410cccd70f7f653209043e0012d12a1361372f477776953b3c2f59f51f526a752d3a507c341ec01216f012676e12c1291331351360ab7e6b4c973a05946316d4b57eb4652f251d94187e0b84bd00b85340402e14c8100b9831042e0c86010b93218054c0025cc9c15330b535d847675182dcc82014acb4c873a0721f58ac13b87f21ae070191c8767c52237a87da52a0400fd12712912a749621a059bc02dd4d813b21aab4c953a051b5d25486816764fc37400a532506df694e81003b9c8c3cc3fc48048c743113b2b67b94332e000b874005cc8186b0a54aa2fc2b62fd0e01a40b7321804cb6df654e810b8410807fb654a410be4ea66e003b43e9edd0bc19c1e81942e1506017201a12f700385b903a03ec3a43803c83e82cccddbbc18714f507c5f30bc67f53f06b00f643504fa1881e981acf00db72404d00db84304ed0bbc7f3b63d92c10ab00654370403d9514107c15a955363b7da54a043008754104ee47b4284c529542881e52bd4d41f000f10ee00b874604cb5b95dec02dd5101 (cond (Nat.blt j 13) 0x4216a2c01761a91a317b1af1b0324b8da72a0568c1c88b4980aad78d6ed5cd4ddb8dad53c4bcc325d5201975d62b04bd568dbf65f694a813fa005c9f8c5c069069c5d86ac1b818cf8418273a54b506200a743105980181cb0800985310428c0214c98146042c060b8ac427fc4be6387382ec1f754076116c1a01a11a61a31a716d3bd0608c1a803725dc12a62a8298d9cd8ba8aa87d5136b2a767e167c75d63b04be6e31d5281005a05fc5e85f05cc68c5a56f4199b3b97ff37d00965300402a54c4172f63162d2e51f038a84a96e36952810d4c94b19e05851f0bd2e325d281005e85f45905f9fe9d0e982c15770605f120d883690860127d00a5427059cc4f1bfd5c51f43ae086014681290b9521806e3b6568195da32a04017513c13916f17256e6ee1322b120baae17192c12b67fd27e005d05c05b45ac4f45cd7306ac186c5ec3480f75ac4fe1001d508c15bf272753a60b04016716a16d7e556f2ac0c02e151412b17f8279004fc3f82e150a015bc4a0005b05905b44f4ea5da559d69d4853ed3c5995bc51a568d0ec3a2d725d2810fb7f00b947e0e4005904c84f04ec4d85adccc5a05a84fad329ce8134036a5c01062c818237fd36f1220ec47b47f66100cb844057e003718cc12c6b0d88029cc941732a60b0515393bf4791c322cb85c63b041a48bc1994a14b1299aa0016012a136 0x401d48481b4c972a04029d480116b73d00db424056910e9df03a0187c2401e47eb1eb1b61bb1e84153d3ecea0936f4277f3060fd484ab59ecb37e4650ae0638d1b53e418e50a31714240c2061ec88c2dc9b4f9839445315b7007a47a9791db84b12e001e81e95bf739790dc01b31e71e834183c4fe0ab063819803a83b6106013f300db840054ca982c10aeb4da53a050c801e31b61b77296f75ab417620a0439001ba1b81b11bd1a81be1e01e118b062ec2901e4dfc4f85bc2e1d4e013fc5f67e816f57210ee81b418700e40773b30ac0b97308041e9ce9882815b26f23f7520006cc6f06f42060c56ec70a0062d418735ff5b77611634ab0ff006a86846cc6b06ec6f06062d81fd1e05d458d6d93b030ea4a22b616a5f216b57856e1657605fe4aa3f597da32a0401a51aa1b91ba105852893a81f418b206190256a1605fc0ec16c0d0a001a91a41a617f1b91720c581284391da53a41f018b16b117a73d32d1280e842787da54a0401b31b017c1b17ef1b71a01ad3ed060cc63418730619c02dd0cc15b65e000ba74605ff4182366b4cd3832b53caddd942e54ca0146e43a060e8af401781af1ac17e1b30890618c1d81acfa4182f3ad0609d3a598dd8cbdc88818001781a21ae1ab7ba3ee326095905cc186c16b4e40ca98aecbcc01b11761aa1ad063a5ffd99dee4fb4bc4aacbc818392ba))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1062e0c5264f27f46e21690c97218053bd2d54475062ae1ee95281061810c6982c154a632a05d658ca811a1f2e5281105a87902550c6014fd4f137f0cb9528058f00787e07e888c8d08948d42062c437eb4e70628dbac52a44fb3ea62d5a7369663667761539007dc7fc8d07e48cdd222230062c13f1ae2e1f192c17e94f719a062961ee552811bb08a853813e0ec418bc008854fc01d50c4137867e00895b1f61f422e633623061bd37e5157cb9d64b0418a00c025d0c8166f1b63bb008887f47f08a088d8c0186c2833498c22ba33453c4261d0b599001fc22b2241f25c7c018391fb2222211f422a240194c8c12d7f8e7e05786687364e06a036306290cf8752c0cb9548055258ca810d9818c0cec32e50a010ab52b6390088901ef3eb33032785ba74a0401fd2230716344aa0b3007dc7d888c7e48887a8f1fd5f71dee589c186363f729009632004bfc8d14a8fd432e4ca016770079cc1ff1e91f6220624061802e9d4e0100a9757058f85f18e9c917cae329ca817b34750ba53280425d4ca010686a7471cb9d65b0432e5ca010067f00057f50040608800c1831002062f001e91ea1e37580619d7c425a75a317617962b635177523006e0795fc86f47887a47c47c97061994a1a8923a546c0b5063a91d15b1481c66a0ed821804036e09c12b251480dd05d10b18a1fe05cc67305e4630 0x10c187400dc6530402aa549d5ec1ce9bb9780193e01227f2742a60b40649548d0060fd68c7063a418bb4e76ad60c08cac18393c193d00a98a9c9e03d654e986c12256f346c0cafc014c84015b43ee00a9102a567f060a5d2e8ca81572062d08009fca80a88e2a34fd28183900b9755051f0ae402e5d081062c463232b90a20b75328059e81824cb7d65b055b432dc8601b7da32a0400a72732760e984b953a04192f6b5060ad1b8ab400a30a52764be0fc474002061844cc00c9e1dc000819bc009a88fc9989d8183f0a223d0a12752723733740685d6983b5cb0037290c12430629d2b52b9bac182bb8ca42a05266c375439008e08f89bc1fc9cc98c9c873145a352721d2594e8146c227437722069061d81828681e42fc4081adaf818a81f0002e550a010c023d23f5351b73b76bd009a81dc18f83a93ed4fc009848d898c9b09b48f4da8dace0e472357d11d258ca810097433050c19cd98c1956f55bcdfdddd9e4023a23e26923b23326a2663673682c385c815e9c376061f0aad288a37e5bc5e066277653c0657f4372062d0da5be8eb13996e825d486016af008e48f89a08bc1cc99c96819b3437630a05d0e582c10ea00743050401d08041770061dae329d281972a60b056e1fe11ec025c84816b73750088c8ac9808b41a48f08c08fc8b88948d97c120c8721804298c8201066d818ba) (cond (Nat.blt j 17) 0x5dd43dd0cc3fd885cbd89c6b818af12500b9c18b82f52fd0a92fe1290753207720ed9548045e0eacff002a5d4817322c02a5c9c16ed1019b9066bc018c80c16f4061f8182e5e8c75d62b059b468c5d90b468418af1200048c280bd4284bdc28cbe2e1318ec162b062b4e9ddb43bd0ad7e4181bc4187b66b5e500afc3fcbb018e42f61212f32f507f2e9064b0fd520075426059bcbd8025d48c1009752504029d494100a7521059b4eec192b0648d4d402a549416f47ba06299b88036e94c15e952d47407275ba32a041a9f8019a25fa6870e6074cb9da3b04dbc6f8c964ca982c1b75d63b04ed818fb3b874b921a0478b2e758ac1060b400712e55ea630009753104182d32153a621a0402bb063ec2065e4d6e3001bcb9018b2062b43c03c43b5b2e3063e9af818685b2248d58e21ee8ca811c3b61ca01061e14e8587d954a042c02985ac3a0029509413f400a952005ac402b5062b01a4af818a70ea2bd06754ad1ae018625ac22fb8ca32a04187300dba33054e1bd92bc193850025d0c4100b9756043856f9c0e20b46be6e2751fd600aa418900e42b8533535065bc196d065ad7a41817956f51061bd6ec3816cd4c4254c86012f90cb9418042e8c860184ba53a040294c9c10f06aa0802a62b30dfe5f9c6ad0658828137f00ac17e46b0df8010c4001419320a064c6982c15f80cb9318040 (cond (Nat.blt j 18) 0x1065fc32d48601b5da32a04032d3614d8897b802e5d5010690019341700f1366064bc5c8cf5132b33f0ef365760063a98d0adc2a818fc0ab19ae8d77c1c547a0cb9758057ec19bf098959a47a5ddc033a85cb94a044f51b5dac032f34192b16e3390ed362064c05b0d84c9c3acc33e73c063998c029e16e8ca812b20a5063dc87770c852180402e5d4010658438c9997bdde44c9ed419b153263b0d4e419bb066dc5cb7da4b04384033453e85c974a05dd1198016432b33a5ff66b2e477d0050097522042e5d4a011237ae002064ec033132613f2fb3350e10bf33618532c975a64b04025d514127c0097543041973577069e819ed5ed737063a5cb418b762d5716210b60b7064d41983951ec3b9ce44803f8008c817e003213270bb0a613a3310a83300ba066ed98c5065dd0ed1b03841aa173972906296e1f196c1065d17808f018e6941a60b05a855f44d836950a0146207826063276000bf4ca44d84dcc8cc802d8cb019b763f30025508c1009542504025d50010097542052a0025d09c172e4bc5b65b072c470008754604fc4321d5201062f12541960b047955957fd58cfc8186b064bd2a82a19f5694285bdc1935066e5524c86816d9b9c84cb93a0402eb0ab421345d4ec17f851019b60973218058d401d4c9c100bd42a8bfc18e812b0a80762fe6f97290628d7b49c19cc18c18b5 0x100309c3af0e500307f78643300306227f0033aa0775a80044130e00041b6716cc00d75aa00207406500f4163a15c1e0df093a87fe1a01419b2c8da75a04321502010c854180509899818b96e9004b4b3154c1d0de057fa17c6a284c973a042842479478264063a5b94012b58e84d24b3cdd8e89fe03b0025d048167f0a123d1e00f3062d5bac008dfddd0010a00a732704008df4186f0024039c0084919d401019300073725ff00812167c0080ff1a20a10071a133f3f20061a06a1006370795b801818cdbd1f0014d89a900141a230040689000c1a25002068a0036c0f836d064ec193617936474d99d9c18f163b0b22be0b10648c65087a337854ba32a072f69d681)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,false),(1709,false)],[(3038,false)],[(291,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11350764218040133085421804013107542180401300ba321804012e0c9321804012c0c8321804012a0c7321804012808732180401260c632180401240a63218040122096321804012008632180400fe07632180400fc0c532180400fa0b532180400f808532180400f607532180400f406532180400f20f30c432180400f00f109432180400ee0ef08432180400ec0ed07432180400ea0eb06432180400e80e905432180400b307653080400b1076520804007500fedb30402803f72c410030630054c011a00424010600324008a001a82f803b72d01001a003b72c410019803b6e941002dc0372e941002d40372e8c10018003b6e54100e00dca930407c03eea401002b803b7210101800edb850400c0372a0c100b10036a610100900000af04036a608100600ca98004011000ba984040000003f04d00ba9820406c03261c41001e803b7190100400edb6704000000cf0403b6d94100000023c100ba9640403402a5d94100c00b87630402802e1d84100800a87630401802a1d841004140261d94100000003c1000001f040261d8c100600c76540401001d94d010000000bc100765240404c0150c80100f0074214040340150850100c00a321004028018c8481008006321004018014c848100414010c850100000037c1000009f04010c84810000001fc10052103040000005f04000013c1 0x401aeeda650904026c1b0dcba30904026a1abecba2090402681acdcba2090401a6eda620904022322498762090401a2eda32090401fc98651090401fe98741090400a9985410904017aeda3109040236fea2109040234077fda2109040232174eda2109040230232cba210904022eed9210904022cfa9210904022aea92109040228a972109040226fe62109040224ed62109040222fa62109040220ea621090401feda621090401fca9621090401fa1b898621090401f8fe521090401f6fa521090401f4ea521090401f2a9521090401f0e6521090401eea6521090401ec96521090401ed0fedc880401660fed9880401251e90edc9880401690fdb9880401670fcb9880401660fea98804016413d0fda9880401bf0fedc780401bd0edc8780401bb0fedc680401b90fedc580401b70edc8580401381640ba98580401620ba97580401310ba875804013e0ba96580401730fc76580401710cb76580401a90fedc480401a70edc8480401281340ba98480401a30edc7480401210ba874804017f0edc64804017d0edc5480401610c765480400fc1280ba98380401260ba96380400f81240ba98280401390c765280400f10ba86180401350c7651804016d0edc418040131076541804012f076531804012d076521804013d0c8421804013b0b842180401390c742180401370874218040) (cond (Nat.blt j 3) 0x100de5485842c100af0c9bfb6e9a4100c93fb6e5a4100c8bfb6dda4100dccadf72e9da4100cbcbfbb6e5da4100cbbf721da4100cb0bebb6e1da4100ab8be3fb6e964100bdbfb6e564100a9ffb69964100d94aa772e9964100bc3b6e5964100a90bbbfb6e8e41009fffb698e4100cf4a8772e98e4100ba3b6e58e4100b9bb6e18e4100b93b6dd8e4100bcc5bb725d8e4100bcb721d8e4100afbfb6d4e41009bfb69d4e41008e0aebb6e50e41008e0ae3b6e10e41008e09a7b69d0e41008d8b9fe61d0e410021ea008d4b8cb9261d90e41008d4abfb6d50e41008ccb8261d50e41008c7b5950e41008bf71950e41008b6a5950e41008acad261950e41008e4a8ffb6e8a4100a87fb6d8a41008cbfb698a4100bc08d372e98a41009efb6e58a4100aabb65d8a4100aa3ea5d8a4100a9fb61d8a4100a97721d8a4100b908a372e94a410088bb6994a41009f261950a41009affb6cca41007f3fb68ca4100ae87fb72e8ca4100997b6e4ca41007eb72e4ca41007d3b69cca41003af725cca41007c3b698ca41007c37298ca41003977258ca41009a49aa61d8ca41007a3b694ca41002ff7254ca410099261d4ca41008fa6195064100a80787b2e8c641006fbb698c641006fc8a7fb6e8241006ebfb698241009e06f372e98241008d3b65d8241008cfb61d8241008c7721d8241009c06d372e94241 (cond (Nat.blt j 4) 0x4ef212e54e8100ef1d2e54e8100ee9d2d94e8100ee25d298ec100ee9d5298ec1011961d658ec100ec918e1d258ec100ed0bba15258ec100ec9d5258ec100eb10f61d254ec100ea0be2125d4e8100e98bda12594e81010936e7a8ac100ed768fa8ac1010836e798ac100ec768f98ac100aa325b68ac1010b21db64ac1011acebf2eb58ac100e9dd32a4a8100e95532a4a81010921dae8ac1004fe192e8ac100fc5d6ea4a81004ee5928cac100ff61d258ac100aa215258ac100fe61ce58ac100a9214e58ac100fd0fd61da4cac100fce1d64cac1009fa14e4cac100ab2125d4a8100aaa12594a81010965a8c86810108dd28c868100f9e1d24c6c100f961d6486c100f8e1d2486c100ef6192486c1009b2152486c1009ea1259468100eee1e590681009da125cc681009d21258c681009ca1254c681009c2125c8681009ba12588681009b21254868100f9ceb61e4c868100f94e9e1a4c868100f8c8da164c868100f85d64c868100efc98a124c868100ef5d24c868100eed51cc868100ee5518c868100df21dae82c100ee6486e82c100ede086e82c100ed5c86e82c100ecd886e82c100ec5486e82c100ebe486982c100eb5c86982c100ead486982c100ea5886942c10029590a8c2c100ad089210e582c10088a106582c1008821255028100dfd485d82c100d9905d9428100d90dec85d94281 0x1da6fe5b040572edbfa5b040570db9ea5b04056edb6ea5b04056cdb9e65b04056adb7e65b040568dbea95a0404fdcb9da5b0403f0c96da5b0405b54f9cbad65b0403ecc97d65b0404f5cbdb95a04052cc8da95a04052ac7da95a0403e4c9da65a04053987ba95a040524c8da94a040565879654a0404e3da7e63b0404ac3bac94da3b0404acc84da3b0404acc74da3b0404aac74d93b0404bdcb9d63b0404a4c84d63b0404a4c74d63b04047cc4db93a0404a074db93a0404ecc6da93a0404eac5da93a0404e8474c4da93a040472c4db83a040470c4db73a04046ec4d973a04046cc4d873a04046ac4da63a040468c4d963a040466c4d863a040464c4d763a040462c4db53a04046484db53a04043ec4d953a04043cc4d853a04043ac4d653a04043e874ca3b04043a84cb93a04043884c973a04043684cb63a04043674cb63a04043284c963a04043274c863a04042e84cb53a04042c84c953a04042c74c853a0404ba876ba3b040428974ba3b040426874ba3b040426864ba3b040426954ba3b040424854ba3b040422754ba3b040420654ba3b0404aa876b93b0403f8874b93b0403fa754b93b04047575ba93a04047365ba93a0404713f074ba93a04046f3f254ba93a0403ea84ba73a0403e884b973a0403e684ba63a0403e674ba63a0403e284b963a0403e084ba53a0403e074ba53a040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10cb864804df800770e50e36775680cb86580431d44201474001d08c07f832e1d20110d94007200cb8720513631fb0fdb84804006f4e85261634f0583f21d60100fc87404c22f2293ac5200fc754804af80254c9c15720b90fd3f24b61e15640fdb87804df81a032e10201ea9632907aa4c8241ea9542907aa594a41321546320a043f800634b64be2061c51ed0ca0fc8718046e0ad0fac04b44b636d0a557ced963290407cde4cb43f2e12011e20fcb8780403f2e1014b736ecb9642904eb0cfc1ac1dcd5723ea0fc874804781e3a91f0973a62b042e5d06015690f21f58ec103b58c824100d63250505cc828146c0b9410804a82529886810c84108043a001eb87b964a04cc805f8edbfa9b0405f6edbf98b0405ebedfa98a0405e9ecfa98a0405e7dbfa98a0405e55eedbea98a0405e35bc5a3cbda98a0405ba5a1cbda97a0405b8c8da97a04057cdbafe6b040637cbafe6b0405f4c87fe6b0405e0edbfa6b040631572cbaed6b0405bcdb9ed6b0405badb9ea6b04056ccb9ea6b0405b6db7ea6b0405e5d97ea6b0405e4d87ea6b040567cb9da6b040565cb7da6b0405bd438c97da6b0405bcc87da6b0405bac87d96b0405b887db96a04057453bcbda96a040572c8da96a040570b8da96a04056ec7da96a0405ae87cb96a04052b5ac87ca96a04057b5aa87ba96a0405e9cbafe5b040428 0x13e05b100ba86405bc5380029d80c14673e62e417884b921a04036e10810fed84804606854321d4a012b43723b25a10c85218042ef61798ac185b973a047f400f06bd3f200a963304aac1f4ed56990f8aa469761f996c16311ea621ee54e81014a4029884c100ea965053c559c00e953c5623fb3b70a754f950e8fb43ec3e4abd880a941dceec1e8600c8744041a465e346f84b972a04025cc8413603620b70cb9748042cc6ac2c402681260e847326a27a4330ad0ac5f50af0ae01afc38d4f0ec49fc1c4ed41d099ca84025d88c1245540321d5012a10c85418055b4cf951d886810a74fc002f89e81b09e002e1d4c162013fea6532904787ba65a0438c00ba2766c1a16ed4ccfb1931a232749621a04c4f627316f74ba62a057ec38254e98ac1fe65329049a04d800b552e56c1a90644c19d5a818802a58c4158fa03f6e1a0106a127417b81b00258c8c1963a52b054b90e10b3fa98ca4122623c0e65b13c3f6dd6012270c87548045921ee59681875b93b057bffa94ca41a965329044997f48f88e9d2e54a81953a20b044993cd1ff23f6da815a0865ba2b0432194e01002903e0032e1d815384fc3b53ab1f71e70fdb748050a509c02e5d0012fd2a10c87418041c803b953a07f5361735200cb841804f2f837007c00a93250432e1d601592bcad86ea96429054009864104218c8201) (cond (Nat.blt j 8) 0x14345e10875418042b8c95e005b1cac70747644387394bb6893ba0ef2ee46e6a14660703320710065213050c56f85e7b594ca411f42f653a621a04f087521804d00753210544f200599c9434b506e73e43273350ed03a4ba1ce98868142b5fc23952c0d19c1dcc858901f8398c13613334072316442a5fb23852b932a60b0402a4c8c146467772f43c0663280670742fe62107a16800a960304fe41a5ce50b56d05bd2c15e95e04b9900e632504cb88a07a920e31312e22ec0043100047edcc6982c1531a60b0462821d4c601c87d65b042f0321cc601128873a62b04072543a06a2f63fe5ab085320805054c8281c85da3b041d803fa5a77214a300a962304cedd4e98ac10c85318072369d68101bb84bcfd56890c59904f55a03f07dd8a9bf10a532f55019c4d559950612ed5977273fb5a45e64f6611f861330f96600f72293365f996c137a33e3be3ec00a73250616e9ca8137c85ba73a059259b06ec8d41d406e912a5a16f742c70ba0d63f42438bc0f13856300d6525046ccbf4fbc1844bd5813c17807f42b4edcb942dd17213f557e4786ed2c0372e4411f493ba72a064ee94a813b63b80c9721804dd765f98ac1d95e62b047f48b420762bd1b966606d00b88e8032e5d601973ba2b0406be0ff6ec42144af4021504816333f800a965304b8c0194c9c100e652504adc2a4fb432e15201 (cond (Nat.blt j 9) 0x52ad0c522334350cb851804fa1be401d8c8014e74e93210c87108056bd584ef0e0fc12f0c875180432144201438432517620a043e99996c8029880c185ba74a0616e9928185b964a065c68c2c11f05ab3ea46a0cb971804325d0601517420a065d2e8ac1006bcb4210cb871804888bc94ce5968cac15a04b94274ec3b90f36b4652a30b059528cac1265c8d654a044ac5ed05d4828100400a6325042e9886017b501d906942b5dc95b13d129d1ac6cddf42ddae97e11c4d84e3ff12832721cca982c152f09b9ccf9706f505d49b16171556f4066e1a376231ab860097323040325cd010a977946d3fb12432352c009832105ab5db51e8290d991997cc6b93bceb9700c8534048ac1c0d8c1b8017e1cfe0485dad1e0288d912802c0ce91917c46b1595abc43ac54021d4d812270633290b60fe532a60b045b45a806ac10fd5da11f42b4cdd1857b9ac06a53a9af8cd4238fe43b859459c5a01996d0b16c30d005e9ce4289dc919833f40fd2fc4600b21a076747c0ac3386af4b02364aa13f98c82411059cfdc501cdc5e10f98bc9b1d951e82a8cd8281dc119139c1994fd654f983ecbe8d1854ae5234a80ba7418042e9d52011643f4085410804017443a62b2684d3e5d851d8298cc04894ed2241d4c8201875ba3b05384180f3e05e515d087410804589d2988681c8da74a04073b4700a032c 0x1251b51c5d218868100754120402a4c54100a9211059919892c58f1ab9bd81a721b68ac1637065061865ea2b05ac003b61981226015a08b41ac181da1fcdd80bf43b16c8dc46c95b06c5dc862770c19d60694ad5de6ae865ba3b0431b563d46a01fc5cf8bec1a5db834ab0f66f0349e7b7ea5a816ab008a5d903a16b8db46b95a1cc1bf84156a018291b42773736aa216b006b32285620666dd8dfb9cecbe039d6b4db06b559c6d81edd85daddb5034026194412e11b24a73710c754180435d506010609445a86226a667a1b1f659681468ed9642904073b73d4170c8641805a89058c82815e3fa93209064cae82c11f275db93a04076156121bc5b8439d7fd7e4a44d67d00d8651047cc3b615201007e5cd1efdcb0ba42e15f8cf45f94e069dcc81d504201511e31f5952812b167800d965307ea594e4157800ed964047b321b68ec1fed93290403b619010c865480619764ec1007b94a5ca5ed1c84af82b55cccc85f018216e7fed6529054b99b9989b89ac8a9f1db68ec123ac76d93b07b6594a4100da325057980364c9415f30b35f707641080508e592886c10c74108071f6592810078d3f9fd9af1c990f50d5623711bf854ef327524ed652090559c01d95001544d09ecfb43e85886c9900781c43a1633666eb12f56f37e37a2202221201330601217d0f801bf6d0e4588d9584336ae7b7)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x100fd61d28c6c166b00aac18b40770e97e87ec062f818b6061458c1e06276273272c7201e32a74002a484c16bd6b96b77270e36b1c85d93b046dca23700db872052a83fb61e01141d361ba8ac13a8863ba2b048c31f6e1a817695eb01b99b900218c941d8ea96a04e8c02a00fc7e17e312f0c021d50811f21a62e1758b8027e0fa4782f2062a5eedefc781afc0258c9414a11a46ca62c1ee2b92b517c30027c0f80687b90ba0629d200a932105880e49bc1c898c1ef1ef818ae4b74bb2291a212a643d18a8af47b86ed51d8c681754921b0469c32150201725186e802588441009621305abdacc0258c54185b962a051a0aa0ab05cc301ba1be97991b71765ce8167f669973a21b058c6882c1547310a04026e0ea7af7b167f4aa4ae1fc1752e20fd33ea58ca4100fa965043957eda9cab86fd0b06b9be578401ef46333d72e009a8398187d7ab5bfb58ca41c85d63b045d96c58adefc18730a67a57ab26426023c07800db86204183b531293ac02e4c8414a24a65e71f40ed8748045b01b21d76cec143e85ba63a0616e98a8185db72a057c13a4a8c321c86011b31a267b4ea26c87db62a0406b513700b932505532e4a81c5db93a05bf8023a5fd0618c0321d00142f74cb82a051d12f99a52f1d320868122bc8db92a0402350737fb061a1cb818647707683250f41b95ba3791e31ba574 0x4bfcdcc5c95c4183c2a463e060982d4295a90da4a064c9fe018647bc7a043b6e2668104e44a03130203d0aa14f5cc168cbcd976e4a8100bf5ae95f4aa01e40061e8bf1df5994d99ee50e0183f1c03b6994133d27936f2a063a0cb7548051d05b55b1eac27ef0f26610762a501af0183e1e4243ec3f03b5952012ec65db93a0406312f61340e258706399e9cda8d80cf8be09ec32dd06016344732790cd8dec9dd90b50c5ae18f83b18cae82c107072527d27f53263b12e7e91bf018b818f37b800c7644043b65950424112d00bc100bc061212b90f8888aa5467f2ee33227143827562f11dc71f6e168100c7544043a44a86e407a84ab0a178026150414382e42e0583f21b6e568163000865420402e9165624242d4182a060b87c029d9e0cac9a92941f4d1c6d048c4945632fed653904b80af124c3e18b7236e5a8100d8653043dc027e76276673a3af2a6d63ea2b04485bac3fc00777b8224628c8d965a04c2a3737004f4b842b5ff818225c2bd880998cd421f307f47f1e800b802b914305ff76f26551ed4cd189589c9ac18b467566f2fe32200cb754047fc32d506011ff5fb47c42c277072a96320904036e140173922d19d8c3fb616012f5c5d874a071761ce810c5410804501880aae58ee8ac10db96580403282a2417630a061cee8ac1963a20b05a98012c00ba634058d00298c8c1) (cond (Nat.blt j 13) 0x100b962105ea8adc036e7e166c7f12fe4b2062a5addcc5d63ba21a057ddde0ad54f4036c1e8063a867bf00feda504182400cb842053c19a1fb4be92b818a52bb4f437c66a3aa47e062b47e5fcc032e14814b76b21f51fd5290db9758052b89a46dccd80367065e818600629818aa072064c5818183c6ae6ac2f211ac19959d558c18704b90db541805ba5fc8db65a05394a9948d50628069d2a4ba9a905b8580584196516401ee4184800d9652040063819f41b403b699c1489e1ef818a434684182625f89ed83fb586010fed648071ffb5a8100ed965040365848100d964204bc15bf1d768ec15247377612251751740018b7062ed9d0ce4187e0640648c0372d8c11032d952014b374de45dcaa81808065a81830061e9be98d47986a8b956a4fc458e596e8ec178ca81c05c191675ba12b5742bf0018b333518181b377063fc1872061e16d59e8298183e4a73926f867e6b83f5153cd3c53bc032150012e22a77f752ec5db63a049d402d8c9415bc003941ec0062b8cc19adb063e163722ae7e500eb7650418f9061b1f80e8c688ad003ae1c015a066d060d43902d1acd037c064b9fcc3b1d92016c4a0031d50815ac47ef96542905952486c100ec876042f1fb1af8036d948100fa96604c87175d8e8100c7634043fb59601ed7fa6b043fb15201060c5b94bdb17b5ce8173db92a05690063a (cond (Nat.blt j 14) 0x55a61ee58e81075063bc187729ab9088f8bfb659641fed962907ea5cca410b965480459d2d197f71281a97f65b04365d4a01c8d975a059d0b9003b55713635732bc061f862a508ca51ac500321d4e012e0537621a059c1fccb804fc03b156d33f061e83101926673145c8600ec14e819c186956c33e061e5180bc0c93ea594a41fa96509041923670fa95209045ba1ee54a8100192b3ab4c3f018b472e00dca3305bccbe4a0b74108048e479435d0420152656a4b800a93270654ee8ac1060a455e62ad853ba2b0539d0d7236e5681fa9532904ddc07656267b316637647000e8490f2062a9c91d906065c418323f53f33a332f326060916f5b81cf11858942a05a0183e3ef06684186e7f20c75218055f9ec4dd3b7ea5e8175db92a043b5d4e0101fcdb9439c3b418a56ff06c1306e1370061849d71f6e5a813eb060e1ff85890ec00819a100de418bc4c192b7fc7ec3293eb6e26774bd228062d03b61d601084b038cdb0ef803771f3111060c1fa8e4fd6773b74ab6757fa3274bf6e0062e9484eccc2622762270c97548045975ba3b04ac401f037439f9d9c9fdcc912e018af06499ff4c4e217b060b4b4fa737062d7e98c82410a037f1003721ee063c0c7e520182b253e19c1fd4c892d818ad2e34fc3a44ac06491feca4e0179061dc7ac18af062cdd258c6815ed13412176d8e816bb37c 0x529c042c0628caa02d17a0f4241e806b0db963804c91dd0ee5895fb9ab57a4cc9bfc70cb95380570649418e33fb6741533707803e995415ef965ba2b06596e82c106481ba4186e1e83c04262a20657e95e23b46a80624687736fe4818d9d98d9b900061f02b5094a84190bf9db9784ecd7fdfa1a9d78ccb02857009532305ef40254c94107e5c032e55814e1f6e56815036c1f818ba0b853353b53f5a793ba62a056060ed76195f0060a4033f20bbc03fe0a675d9d6e8eb17e1f85a816f0c941e818e76f21b3203721d2013363ee08d07a07b2ed4b31802780a41b1066b002ea54011803ea55416640cd80e5e006c06d063cdaf018611bb87ba52a0402740663253380676b6060ccc986dc03f707f273063806b019a759ee96cce959e45fb95329043063c418af3e7490e1d8dbba56e98a8149995895acc03f427007c6e80ab53452e57a5a06f47ab4a847c216e803f307b26f062f06a1273c5b12fa06f0db95280436e54e010db9548051f802594c0106d549631a07e994ca411d1f418a60a452b52757353ba62a07e98c424106098214c4201549621a054ee886815b87f1001bcf9c98c67aa5a33756697305a52ee0630dc853807236e5e8142797ba65a05cc4025d48811a26a12f1001a818a93e200986310432e18e01066d1aa9ca55f0db96e9e8d9895f8b9dc065b1ad9aa0ed0036e5dc1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x418ed4394381e906684192f56c0f2063e47bc18a706294187f66a1e33ba0c762180401d884810fc3e90075402048d93c54ae1f6596810e9062fea59502413ea065b168619764ac1d65ea2b04a8b23fb5a8100f1e05b7081a231e91e8011b83d8e1f21bf5b63f3060a5eb49dc93753bd065dc19255620e8087945061ed5e83a807a83418ee2a76a96ab2a917cc7d864a052e803b619411a7003c98b01a06ec197328192153e0e4062fc18eb1e1061e4187d2a30639f63aa568152d061c018b42a5d85ea2b05d21486810019b70ee1b7065bc18fd53a0e037e062ec18e70085435056cda9418761bc061d01878461061ca14f64ac1063845d86a8186b0c75318047854e1886811bd5641661be0649c6fc04611b208bb49a97fde80384f98bc56a40066bc1927062dc18bf067891803a06c419697e34fe7347a90b60096435041fd7f57ec0325900107f3652ee063fc1a320ba72807d337501850d89947e9300fda63051a51f4498a47f063d83d15dd5c55cd7a40372584133b7f3ed9fa6b0436dd52010e54e2753ba2b057fc92836d9460197db65a04bf00194c4410ed9748043a004340bc77d3e262e60db4192f42508367e3240af0b100abdfd9ad5bc46360379002e9dedfd4192b2d7e194ee8ac187db65a043b01f8cf81fe176d8a816b901c89fc4187d6ba66021bc07bd687db52a041874 (cond (Nat.blt j 17) 0x15e4066b546aa6f6346064cdea10abb65842413673f0436754961b0419f37a0007521304196e062a818f65bb00973250404bf33b1676a5063b19ed1b5cbc6425575875ba2b050c908c03aa554113e4ef064eb1f6e56810638c4df657a8ac15e5012e8cd99d91a018e76b4063959e0f8419a342d3fa3fc3e8063ec9e499c03698941063d93d53c4ee16cc0160334063942a002e995811336b1102e94860100ea5250418bc064c8fb0fe8fed0a0fd4fdcf8cfa89d003300648c18fd3fa83ba52a04cdc19e000c873404032d2e8ed965090765ba96c1066a1dc418f82700b787ba62a04187d524762063cdbf365b94ac101f9d2b04d0186106c0658d6c1680192d064ccb988c11b0fe5e43a5204653fc063b47c019290609cff4c4e600d87420569c7c8035d91c1147cc5b10804062dc18b11f56a41f93ec5001cc808112f5253fc0d87208043f54f8ff018f33ff066856d9800c8c4bd3ecfdc182287ba53a04183d060e4183b28b848b4c3f93ec53c654a21b04325952013fb065eea54c424128edc187a5291ee0cb96480404a11294d0bd3d4fc5ff10e818fe0614613ba4727730c874080519c18f54611f1060d4eb07983fb61a011f93aa00db852058a97b0fd0ca873a81a58e886c184ba21a0488c1d8c4201061c8fb94c6882c11c19713f10018a6062807919852fc01204ec431063d47f018b9 0x400c1a370041800c9f400818e0006c81a650065323041b2b014a019ef0e8066fc197d065ed1801aa107d1686e66e462816942f3b44b606bf1e2d1853e5dc01e1bb893a143e105d91ed1a1ba11a8ac419b5061edc88ad988818ff00c753104adcae031cc420101494e846b5db418e66eb6e14b36bf46b5bb479653a21b06552886c153f075310805db032e552012b217c063d80065fcdf1fc819b76a62be117f802994d4142a5fb0e346542b061d848418ea013f8de869818eb061dd58148818ad6a487ba63a0419fa4a0068b8e067d9db4cd0187a6e34633b615394ab418aa064f018f60873108050f94c5882c11a63e0a9753290404f93751a167f47c7734202b753b061c97b5cfd7cfb65d4a416bc75ba63a0450d0b4192e12ca93e62b04fd17f15e98811800371370164063b84b0c5d88281013f4e0fc854807236dd68100db0029484c17ad973a52b05bf97a0f84193b0ba65280418be5657af064c9ce765f94ac10019b24eb3671730ab06688181a9d1e5ef57844ac4b01abf6a93773f25eb42306990193e06580196c23c067d018f8063d859cc8d6ac19e64bc2018b852d4efc87da3b052067ecd960ee98a8173ba62a052c019f55e0c8d973a04da76dff9ac1576063f50c0f8d7c1cc8f91ea1cd9706c85e91ca3f99442416f53b8005b1390d81a88fac18f11606a04727b65ba)) (cond (Nat.blt j 19) 0x43b5d88aea6310904206ab15a4ffd84e1001b95e88881ac1a314f8068bd6c19c819ef5b26744fb060e8967a0eb76052877479a2e947b73b962a051819d56d56cd1e403fb6101738753962b043fa1d2014e9561fa99681a6531090400693ef1fb06706e901841890e92e4b890561015c818c1a41a01994817993cdf2b60602bf439007e55c418819419f206df81976633069c01a28478065f87b59f4197c73372d065c8021d5041874da2b04ba42068816f49f407c1947d949c19eb126065d43b258fa8ac10699363a596814e3015ac1891c819f03e4067b9285a062a8306980ce52b018ae4ec00c865605c996d0aa000601f106ae8f955a5a06490f891fc19ea063e019ec3c3cd6dcc3b20658079450065435043912bb236996814f5437723006531305300f847b590648019ba34e192f018a994c82415fe0d965480401d4c4814e3ed96209050a14bdd9c04558145c19b5067dc1a377260be7224ee4e10a306080ee02c6a594824163f068e12bc1c4048ee879905d88281352f856ff5f71a54e886c14b3068cc048edc78d4ecf066f01b3f064d8018c80c12819ff0ba65480569c02a595c1112bd7c93992e5cc905d4c281064b994e882c1014d4624b066a819ec068b1bec2ccdb1bdd8d538d2daa58c42412a1007631204fe80061b464a5472372473541620b051cc192c00406d94010c4081 (cond (Nat.blt j 20) 0x4011a3a3004069bc00c1a7e00206dd8015d625004622006269065e00182dc19710050b6065b8014b0b2841ba0b0400c7768002437761016e82b9440827153d069cc18745fc47a065fc00c1b3b00dcb7304014b0628401018aa003063f8008197700d0aa5b3185290bc8ec29c1a6a068a01a2657306680192c5f55b777106589ce42dd4d81ae40087412052d418720763819a3066ad0f53e15e9285061d42816ab775ed9750904010187b0050a36f600406dfc0101ba20055fd0045aa53a00306c98032a1c810108c1ed69d494472f2b3066a0186753559d952b82068f819fc0a86a776d0f8016981e9088372c52952472e2b20669d57644a95340619819691e5060a05f1505d82c117f4f876b4eb0a7001dc1e16908b01d41a27201967063b41927664069fc25325254d7e1df818647621e34ab17a22017e76a174486e8ce56c15f0980eacd811d05c85cc00775a322b074061dc18ec065981a2652176506690abdcc464aa1ff151cdb97e94c4241531ba0b04031d04815fa069cda980227063a07e98bc7f07f55cc007307257e0756e6523062f418b657473a0639dbb019a1069ccde418e52b0529068ecbe9ae97a09b818e3001a3807107257d224067f822b273b6eb06680c6e5522062f0de0abd8bd5ed4e0007357c06d0702243f8067c41a33064ad28d2066a47e0c52a4fd060f0b67c 0x1003081a43a8e9c00c1808c4009f5e500a0e7310144278707618d8cedca99e1ed824744b506c846e13c4bdcaa5ec006c1a50249ddd1bf87ca65a046fc8897e80482f9a6c506c06d6676f5002274609a00197aca8c01896fe006303b610601)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,false),(1709,false)],[(3038,false)],[(291,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x107653180400fa07652180400f80c765080400f607654080400f4076530804013a00fedc404007300fedb50402803fb2c4100b00fdcb10400c194019800574014a0042c01060032c008c001944a803b72d010018c03b72c410018403b6e94101f00edba304012100dcba50400ff00dcba30406403b6e54101700edb9304006600dca930400f800edc840404403b6e1c100300dca8304029e00da98404021c00da98204018032a600100407600ba984040000003f041cc02ea608100000033c100edb750400e300cba7304038036a5d8100c00da97404006800ba9760407403261c4101b00b98710400b700cba6504000000af04036a598101d00ba9660404402a5d841001900361d841001880321d8c10018002e1d94101e00b87630407002e1d84101a00a8763040604009876504058000007c1009876304007d00cba530401802ea558101200c7654040000008f0402ea518100a00876450402c01d95181009007654404010021d894100000003c10087623040000002f0401d9488100a0064322040200190c8010060054324040100150c88100000027c100543200406401cc84c1017007321104054014c84c1013005321104034028c814100b00632010402c014c404100900431050402001c840c100600721010401050032105040000007f04000037c10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x1a93210904026e26f0b1983210904026c26da73210904026a26b9732109040268269f632109040266267e632109040264265d632109040262263a632109040260261963210904023e23ff53210904023c23de53210904023a23bd532109040238239a532109040236237953210904023423565321090402360fedc880401650fed9880401210fec9880400ff2300edc9880401650feb9880401630fdb9880401610fcb9880401600fea98804013e1720fda9880402240fedc780402220edc8780402200fedc580401fe0edc8580401341a60ba98580401fa0edc7580401640da97580401a00ba97580401f40edc65804017c0ba96580401a80cb76580401a60ba76580401241760ba98480401ea0edc7480401720ba97480400fb0ba874804016e0ba96480400fa16c0ba983804016a0ba97380401680ba96380401740c765380401720b765380400f01620ba98280401600ba97280400e90ba872804013c0ba962804013a0ba95280400bd0da85280400e10ba85280401620c7652804016007654280401300ba932804013c07653280401650ba43280401630c943280401610c8432804013f0c7432804013d0b7432804013b097432804013908743280401370a64328040135086432804013307643280401310c5432804012f095432804012d085432804012b075432804007b0ba85180400fc 0x40272eda65290402742b9fedba19040331dc876190402702b5fedba0904037726cecba60904037526ddcba6090402afedb96090402adedb7609040262eda7609040323ed87609040321dc87609040369261dcba50904023fdcb9509040238eda650904036323bdcba4090402f72e3987640904033f234ecba30904033d235dcba309040277edb9309040231dcb930904022aeda7309040271edb630904022bdcb6309040224eda63090402e52b19876309040220eda53090402aa98653090402ab98743090401faeda62090402ff121fda32090403231fbdcba1090401f4eda61090402fbfea31090402f92fdcba31090402f7ea931090402f5fe631090402f3a9631090402f1a9531090402ef0f998531090402eda6531090402eba9431090402e9a6431090402e8eb921090402e6ea921090402e4fa721090402e2ea721090402e0a9721090402be26398721090402bcfe621090402baa9621090402b8fe521090402b6a9521090402b40bd98521090402b2a6521090402b096521090402aefe421090402aca9421090402aaa7421090402a8a6421090402a696421090402a465421090402a22a3fe321090402a02a1fd3210904027e27fed3210904027c27deb3210904027a27bfa32109040278279ea32109040276277da32109040274275ba32109040272273b932109040270271)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x6086582c1012a9c86582c1012a0bd6086542c101299c86542c101290bc60864c2c101289c864c2c1012818864c2c1011f94864c2c1011f10864c2c100ffe1e594281011e1485d82c1011d9085d82c1011d11d4c85d82c1011c9485cc2c1010b11c085d94281011b885d90281011b085d50281011a885d8c281011a085d4c2810119885d0c2810119085d842810118918cc85942c101181485902c1010f94858c2c1010f10858c2c1010e90ecc85842c1010e08590c281010d90854c2c1010d08550c28100cb0dc7fb6e9a4100dbffb6e5a4100db7fb6dda4100c8bfb69da41010b4c9772e9da4100eb0d9fb6e5da4100ea8c8772e5da4100ef4d8fb6e1da4100bf0d87fb6e964100bdbfb69964101084be772e9964100cefb6e5964100bd0ce7fb6e924100fecbcf72e9924100cd7b6e1924100ccfb6dd924100eaf721d924100ba8cbffb6e8e4100cb7fb6d8e4100b8bfb698e4100fb4b8bb2e98e4100facb8f72e98e4100c97b6e58e4100aff72e58e4100c87b6dd8e4100adbb69d8e4100ddf721d8e4100beffb6d4e4100ef4ad772e94e4100bdfb6e54e4100ac772e54e4100aabb69d4e4100aa3b6994e4100a9bfb690e4100ec4aa772e90e4100bafb6e50e4100ba7b6dd0e41009fbb69d0e41009f3b6990e4100cf4ca661d90e4100c9261950e41009e8afffb6e8a41009e772e54a41 0x4056e76ba93a04056c75ba93a04056a65ba93a04053f874963b0403e1854963b04053b874953b040536864953b04056b537876943b0403b9854943b040533879653a0403e5849653a0404a0da7e42b0404e7db7e32b04047cda7e32b04047ada6e32b04047dcb9d32b040479ca7d32b040373c96d32b0404ecc8da92a04052887ba92a04053f87a432a04037f854972b0404f9875962b0404f7874952b0405294f5876932b0404f3875932b0404ee865932b0404ef874932b0404ea864932b04036f854932b04037d849752a0404e7879652a040379849652a0404e3879642a040365859642a040363859732a040371849732a0404bb879632a04033d859632a04036b849632a0404b5879532a040367849532a0404f34b1879432a0404f1333859432a0404ef759432a0404bf4ab876931b04032d859731a04032b859721a040339849721a0404a3879621a040325859621a040333849621a04047d879521a04032f849521a0404b04f5327651a0404ab876ba0b0404ef731ba0b0404ed431ba0b0404ec4ed321ba0b0404e9431a60b0404e8921a60b0404e6721a60b0404e4621a60b0404e2421a60b0404e04e1321a60b0404be721a50b0404bc4bd321a50b0404ba621a40b040471876a30b0404b6921a30b0404b4721a30b0404b2621a30b0404b0521a30b0404ae421a30b0404ac2f9) (cond (Nat.blt j 6) 0x72eb65ac101ab721f65ac101aae1f6e5a81019817af2f6a5a81018fb236a5a81018f31f6a5a8101a8e1f2e5a81019d9a861eea5a8101897b6fd96c1016f32e7a96c1018876dfa96c101b8d6e32eb996c1016db2e7996c1016cb69f996c1016d72e7696c1016cf2e7596c10189b236a5681018931f6a56810129f276dd68101297276d968101ac569b2eb992c1017af6df992c1011ff25f692c1011f7257692c1011ef257592c1017d31f6a5281011df276dd281011d72769d281011cf276d9281011c727659281011bf275d5281015b1d72a5281018be1dae92c1018b61dae52c1018821eea5281017d61d6592c10189d7ce1da552c1017c61e595281019b72ebf8ec10119f69ff8ec10119769bf8ec10118f693f8ec101687b6fe8ec10198d4e32ebb4ec1015f76e7b4ec1014d32e7b4ec1014c369bb4ec1015df6e7a8ec1015d76e3a8ec1015cf6dfa8ec1014a369ba8ec10149b693a8ec1018c549b2eb98ec1015af6e798ec1015a76e398ec10159f6df98ec1013f369f98ec1013eb69b98ec1015876e394ec1014ff6df94ec1013d369f94ec1013cb69b94ec1013d72e768ec100fb725b68ec1017e53c72eb58ec1013bf2e758ec100f9f25f58ec1017cd3af2eb54ec1013a72e754ec1014f3236a4e81014eae36a4e81016861dae8ec1015fe1dae4ec1015ca1eea4e81015c21aea4e81 0x5bf57b569569dbe4fdc2dc2c51acd8cc4a31b91b116f57b57153563723134e3dec4db514bfa98c2411204a5698ca810694c2543f4358db405d836265a36ced975390400765645a00656c7981903a83f2e16016d6adbdd79d68403aa58c14b800ea9330403b659c12a800ed937054bc8ad56f16ef07b4613390ba7328051e06b85915c14a98b08982e9c82010ba72180616e9ca817a30076210043f214a01ed97109053a83c20ae5c681a95e62b0580f23654a8114000b9754043a48ed6530904ce000b95218042e54ca0132bed95309042e5d4a01333ea97539040754acc0fc8328046b12814a0a0fcb828072369ce8152a0b9732804687b932a060ae4c6810fc872804607a6872aa5f98ec14af52b28b304ad3bc0503f2e1e0100fcb84055a10e05e8ba94a83f2086011f1c8da72a0529a1ee486810fc8718041c9200ea9750529c2e5c860197a632a06a5f8cac11204e401a8fb6fea6c1019fbb7ea6281019f19ff6faa62810034f10cb83280406786ac637cbda98a040679dbea97a0406a8c8da97a040630dbafe6b040737cbafe6b040531da7fe6b040733cbafd6b04066dedbfa6b0406e587fed6a04072d622cbaed6b040667db7ed6b0405fcda7ed6b040663db9ea6b040661db7ea6b0405f6da7ea6b0405f9cb9da6b0405f7cb7da6b04067e4efc97da6b0406b1c87da6b0406f95f1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x13fb3f5561ed96109054c030f30f23b282b961a053b4062a62c37672a631a053a55960ae986815c3b828006270e812157900a9723047017a43809ad79c5bc39019148498c8f47ecee57cd7856e5be4c8721f4cac1965a32b051c43f21d60187b965a0405e40b66b26200bb2665e26220e10720087212044e43e50fc49439403b6984147e00a972705b8c18c03fa9941fea6439041c01896bcaad44721f656c108753280460fc8518043f21520185b921a0616e9928133f4b3017d17d85c15c021d486011365f98ec12201e5d698ec1017c17c803a98dc11d6a55fe5d68cac1d97e32b072365d681036578cac1115e803f98d41017a17a81f41e0ef365798ec14eb5b30b3016a97982848b16a17a1ef40254c8415bf5bb00954250612e54a8187b952a05b87b954a04d0a26a1382ed0002d96917802941edc07d5a607e0615ee2265a20a40fcb848057ad7841c52b51cd0ec4e44dc4cc4b4025d48c136800975310403fa95410a2c8d932a0428803b64d4156e40294a7b100d5321040354c8c15b25ae00d5425047ed084b932a041d43f210a01076c8d974a042bb21f552c1974a53b059c805b16632b300e6533041c43e1c860100fe535043a02a02d14f90bb5978cac197a652a0405ab5ad3372ff007521204dd32365ca814755234b1d97e53b040394c9410ba532804007b196cc706106a5b1 (cond (Nat.blt j 9) 0x5b98689266e3d9f9ad93e0182f0ba63280432e1d60144db8ae85f1a8003aa594173b3abea9653905488026194413770b965480432e196014794e113a0c7521805da088baa590e41a95e32b05d6e5928163176f26dea65439071f699681019c1aa16900258c0c10c76328055d878802a58d41498f45b44e83f6e1e01005bda8d7b5084025c84c15ea428060fd553a5e26ee1725720076212047858fc321cca012e25ee87b963a050f402e588012d6c83f6d8a0116b57319cad8c6810018266ef16767b06447b671009762704c00b9722044e9bbd06f3303f6dca017fb47c4be1785320fdb858050d50ae16e5ca8112a1d9eaa5f94ec112dea96309059818d9bf02e58ca010fa17dcb9fe6b043f95b1445bb83f7aa54c2414214310ff12001b904f1b99ef80261c8410cb872805fc54a10883ac02a5cdc112112e4b342b0b9720804186e0076100045ac5c508c32e5ca01660065fea650907fa9842410bb97a653a0402a58c4163a39fd83c82dc815b883c654e986c13f50f306b0b75318050906abfa94c24100025d4801009752704fc01ac400fcc3cd8d58dc1918855c44529631a042c8321486011af00fc03c3b65cc2410e60b03eb00d9755043a000e11a97c388fe401245f273543862e63063a0f30ea0700b00f20e90af63c0aa0eb5f40ec06f069283bd3a05a12885b003b698c14870f8 0x56d018b953a57c23c2c03a98d416e5189948956dd8bcbdde5216bb0b74218044f8ee01b509d8c28117684ba62a04321082010060660cb7218041d0ebcbb5ad407781f81fa4c18fe0b472e52e7243d0062cd589fa8e7e037c0cb8748054c43f6e120110032e1c410610cb732804ff0ca9bb00063ec2e5cc601061d82e9cc6016fd6ff2371f75a90bb41afd50b974180432e5d20100742110426e86e63381291651670c06f96fb3f91e50c8421804b90595aa04b0076b1eb00986310402e18d01062914cdeed5f49eded403990d416e03f04d422e1ee5a01e087ba64a054ec01e6063b0289bf13f1e7402e5d4813825cfb5af4be4bdc1e06c0cfdacc07204fa39bc1bc8f408a87a94c08b803f699417b5415ee5e990a81975a64b05eec852314021d51012b2c87d65b07f5950e4101ea65d298ec16b85ec749632a052f4b01d2e58e815de9406ee4ee4002e5d081062f5b8db95ad54bc18666480b8721804321c86011fb1bb5211ff5e52e17a7ed96439059e82e590a01465d28cac14b408742180406ec6ee15af0021cc9011721f68ec10b700fda35059ac01ae1ac6fc2221fe3df061d1d90c818e99e9537c01b84ef54f548c3f6dd6010fdb74805b67728db49ce1ee50a811735ae2ae2a846a66e6680764218061ee8ca81964a32b056a432e5920187b964a050accfc321d060174b921a0401a0)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4406192e3994e815819a8654e32b044065d407e12f57b14480620ff1801950c410764318056af1db652c1ed94309040638a964309043dd69d6949060dc065c911a0186231ad1691698183620027b7b92ed6018e77a93a3d96ea3b0403a90d413a752e17a92c14803ae18c1061bc186900ed86706a5950e41060bc6d65ea3b06a594c241c7d654a055e831d0860100186e060b9af1dd8fe0e060d8f009bddb52858841939060bc03f6e541061f1eb00398c881729367db8fe3b076e7f8ec1d96fe3b05b7301a8603f1ce10e803a4c88100fe935055c76da4b071f6e1a81060e003ae19412518402a5954110186206089ac1da8fb259294ec1060a71f65928102d97a8ec12032d94a01cbfe96a04000653260596e4ca81143915c7db65a06597a8ec1dbfe96a0402396e16e30cb852806e3a996810018fc7ec0e50bd666534008d5cfddc4a8ca943218ca017ea0e3b86ea3b04ebc2e5bfd08c06ec72e00ea3220403fa8d4176814ff8fe002a4c84100a93230402a589413a927d0bc00277a27c063c9f882cdae000eca96e53b05ca9f982b50931f6596815270b0008a1cc9d91cf04943882e8192c07b0613d5f82e1bd0610032e1d8107148cbdbacc0a80a63f50cb752804022572f73100cb872055b89b0281fd01bc0223737295e418b073f07600a963305b0bc0ff72c72e063b5fb0a7f2 0x402eb00eb93505f85ff4c0c02e8c8c17e4474486bc0064bcb00ca7560419e087ba52a04dc43f19c61ee98a81065e094e06aa28f885d5bf8fb96a96996a1ed85d068ee5f8cac11754e91770c87518059c2e5b8cac10db975805d658868100192600ca87604197100ba870052e1a88ee818e43680f366812c6aa87ba42a0419b900c8752045fa1d6e92c10ded45a9bcd0f55fdfcc5a5e062b45ad9528cac116c3e02803f32050018fa0a23e01059c77b200bb5ffc39818f9060a5416e0feb87804a7e83dcc7db96a04cec02e58d41b96e53b06e5ba8ec10e77b27e87ac4b606293ae594e414e1314ac5bb1f6e5681b95e32b0656e8ca8177e3b6013cdfbdffd1953a402590dc106299ef1ee16f0eb81fc18ba00c754407b659424136846e954a63b05f9cd4eb22300af93b99b819a6061f01bc4fdfa9fe9ee98d0196b13e06e4c28402594c4166134cb4e16d7a94af4ab085902d430624005ba0a417d2637f400aec4f032e1c6017e67f63620b2ed963090765b8cac15b64f62771f91048c036591415bbfd943090401213a15b50630754218071f655281954a32b04016007c42d47f77d01cf1fb0c80583aa594a411b777b2ab00ea323052811f12135c7db85a0407b84a61365b94ec1ed9653905ea8186600aa4a9c183f4a30629dcc41c9f94be4191cbd1ccd76d065fd2e41f9f85ba40290c4c1) (cond (Nat.blt j 13) 0x101bcdeb52fd9f4187f0ba652804193a7280018a73e1535063dc1a386af330533069a0196d7336fb3a1062a418bd224975a62b04c1b92ba0a22bb0cb9758049cc600a632004dc1ea19e87a079f1765d2810d975480540c54218040376069f018f0068c5aa069018a037a23e061885f9ab81a610659818b6009632304186d1a14bdc5db84a0616e4ca810659432e152014f60019a2371529066069d4187b061f41b4365c86015ac5aa00ed9750432e10601065a032e14601d75e32b0450699c18660619154b657056e264066c85d64b0419616c25d50a011c015084c117c0066bc7760ba6428049f45a999c21508601179547632a07235d5281021698ca816c8e9c0018b5065c4d841972061ec187313a065b4186b061b40261d0416c032a1c8113c3a33636a93a7c87d64b07721d0e41067e12179064b46a3b590c24100d643507593b4ec166cd64fe3b05bbc18317f72ec7f31714f54efd64e32b05ab19d8d814e05d65e99528132c4c497c754a0401d50cc163d1bc22d38f00183e061c00329d481c75d32b04663a754a63b07f9950e41009754406e5f996c100193e37100eda6504192a2642aa16c025f1d4e810075431058c46c0885d698ca81c8da75a040326068a818380ff064c81862066a84806ec5c0325c8601061d54d5947d7f12ee1129d4ac18e97fb435b94e63b071f6e5281 0x17201fc063e0fc8ad90c90062a1391388af4d275097d82b019a0001927063dcfc50c4f0629d38cc06bdc8327067adeb41af5063e419b723006bcc196706aa1bfc7ecad418b91a31a40fe97480403b65dc122706ad819bb0b34bf7bf37e06bbc19270638c18e14488818851f85ed6ff2e30e50a1c8db95a0419e0b95e63b042e40254c9011130018bd063c4fad0ac9062852f4606bc431d4c601320063c842ff3bb06c3250712be002e5d52010a1b97e63b047d979c0066b018ec3e642610187c4b822506ba0193c069f5bd07c12d8542a7b6375381aad066c818ee6a6183f1d4a01199c74fe3b041866062d9ae87ddee8484b22e1c92f2063a1c57006120000c87530418e84263e24227b2064e01a796f037106b9019a8281aa9066b818ea063e95d0189a882e9d4a0100a9757041862787fd4062d018b26b6c74d63b047c9ed43f0622900754270432ec06389656a6c3210c6010018e206390bc8365d4a015af0691ea381d0006af001d0c4c167b1e600a7424042e5d0a010c9742804365d0a0197c741a04025d04012db9418432e50601062d832e54a010aa2ae57992c10c94318075d798ec1065f91b01e8006abc192306991aec6dc9c49e0197337f2295b30a57736e700c97530471b90ba741805d0e982c174a653a05ab418ad0750c7532805b753a60b05aa401f01b574a632a072369d281)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x117c4aa43e065c00063c401950dc1006542704025951411ee1e30118529c1aeb209067063adcfc19690be5bf28192d064ecb22c0d96328041862fa963090451099c1a4321d4a014a2065a01824436963ba0b045cc062e1c00d9652805ce128036594e01065842d9d6e98e8100a6303041839733060d41a271f41771b911cfc0067e8790186c063b9cf831d50a01754ba3b040067dd6e41939067bc6fc6d8027c06cd8b9c3064b0192a87ba63a055ddfecaa9ab40430069809e998019ea00a943105ef53d4fe04ec1aab13c06acc4ac4d48a4197f228068ec196b63587a632a044b5e88aac321d0a0123e007642204025d0841b94e32b0435f817a13c063b8a8c182c576064b21e94ca817ab12d6b50689cac0c00fc51f17d01934065a00321d5010c8754804677c060a94aa1ee58a816e1063a45b951d8868127ec5d964a04321506010ac5f8004ab176e5281754932b042a403fe22612327b4721f7064a8193a06b91d721d28112c12f13016a1c18e1062dc4b89d8c969978cac11220d9654804a81ff50cc591a9436e5d201749621a0403f8067d88801922064d10f0b7b80ddb13ea1ee99681062d4cbc3980064c91f819203fa06bf87bc1a2206488fb09d8df8fac025c84813fd0d9521805ca832e4860100ed95506e798ca81b9e532a0403b54dc1331062b418a90be0e3001af4065a01aa9 (cond (Nat.blt j 16) 0x45721066ed89419bd453f419e3061fc47b3965ba0b07ea5942411ed4af012068f14981a01a72066d914f6066e819b862206ae81be6a96510905bf4d4f9066fdfbc1bb400a5435061ee95281069f5d2e94e810cb7428053cc325cca0197ba53a041ab7066b45feb9659065ae94e810eb974804bc004fb1e136d4a3a96f53b04033e87ba53a04187e00a650305c9ddccc80bc407e45e606280c99e8004a54f5799065c59c450076520059c8eb002594941324065ac19690659c19257a59768ec13361b847a5a6066b11ad3a8bb004a14f14cc9019b9511f48e81b3a4bb54196d68f40aa4867338a706dd1e491c1a7f3283a9a965209071f61968106594196328b22ac75da4b041a7622806a808ac015080410c7420804047b4eb34bf819b3391dc8d01b344b500db8700531d51b04720fed878041abb1f0865ba3b04cfdaa0a808906064907ec36194a0152f00ed8650418e61f2064f0193a00da435048808b48881a6544047433b6a427c965a43b04193b062d5efcdec7b0197f069c47a87bc04e21002994cc17f30819397bd379065f41a6f1e81c04e000a965304bc819a7fea6539051a889c1b274a8965a93b0419397f7187e402594d411c41a276006ac01aae4642a51e3065d92d1b2b6064990d45fc0061b5ede5968c2c16f6065d1cd85b92c8ad004b9fa96539061d6e8ec1965ba3b049 0x4f06bf5d721928170fadcd17a002a50d41581a3f061bc18e5063a4f0ac864ba1b0470c8621804019084010609019b0fa943090650ee82c14f60db942804006389db0186886ba32a0419bd00fa935057d13d21b6cca810ed865804006cb4a61940f2c1a35068cc1863068f4032dd4812730e31c1a725645622e316192e8ec107e66f0c864280540678019aa654932b0498004f226f062a883780649818ac06aa832d952017f7671369066f5b94006c993c0326d062a11481a2c060f02adfe8dc09204068b802a58dc127b0a8279066ed39c1aa739fd4f3670786e314006c913b863b56f43d01c032e1c01068acdb81a290609c1ae906aa4193906fb019f3067c419eb754853b041801bb906af19d032e1920186ba53a04add4e090614e2001aff28b068941823060ac0372dd41068f8032dd0815ad06adc306a8c01950c01067a9355406ac00067d54e41b7a187068841827060c41b82801f92fd2f40372e44152e5360ed8758041a211f3c8db96a041aba0c86548049ac04e006dcc1ae006990ae81d41a30066f0dbc8c0d854d18d01dc18e0012fd4bc1c49e9b06b8c1abb069ec1a6506fbc1be9064a41bbe0678c19bf2c02550d417265ac06ab994fe2e95fa181b643a52e600db970049b02af1f69928100a64350419b56e123106bf43fb65e011f07f438052906b541a75066e5406af41be9)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x489c3b65d60197ba32a065f6cca81069819e00008543506152e8ec127300875320402e1d541001bae00dcb63041b2f06db432150a01008754605952e8ec1c8db65a061f2d968106ac001356b50618e172592813ba06ac96d0006006e941a7f06556f0db9658042ac187c5c1878064d01c67069a81a68069881870061a02d252e98e81961ba0b05426a06cc1bb973740bc7b613c060c818344213777b81842274a285cb74a047fc1aad7a3c8db97a04f00187307198654ba63a040742e994e01749653a04193f3755a7282d80069d1506de81b6c061c8d064a9eb8182c36feb7f63b04280186d069ac02994d4100f6535045ad6dd1cc36d506011290eb7548057a5d52586c10c953280478cc97ba63a0436e55201549732a040281b6f069a4f53907f0760619c0372dcc1061881aae069f81c9d72e528174ba63a041b2e06c81ae9898dba1f2e52811e40f23fc069ce16e98e81068f03214ca0173f16a95ba63a0400c186300306fa400c1bbe00352e3b4003069ec0081a703b0001b02014a81b01a66063c0188fc5ce8306898182406ab09a41cc1d036e59201521001b3e5280603ef73806906a061701a66069901874069b9b0e3481b205ec1819f4081b266f83ae115d819c3854800527068069069b41aff5eb07091f3ee7370698c18ed060bc01508481209066d93f8a0149419819c1a6b 0x10c96548047e0c46006a2c54220ed9748043975ba3b04bb018e40019b5060fc193b07107206ac5ba400e4432749652a05cc596e8ca81068980063d419b106a8c18f10ba654807e994c241653ba0b057d836d95201001bbc063c0193206df8a84206f0725f41f01400b606fec2ec18ef465064d589c19ab060bc18ab23406df419310725bd0780649daac1bb50605bf063cc2b81baf20b2ee14f806c821d50a011ee87db65a07e9950e415f001d7869418e1001af00b606698182a064b1cd018ea5b8072460064c18881cc3f56e92874ba3b043b61d201008754704e14325d4a01262062825d2e8ec185c974a041afc4b25fe7e242417e062b000af28192572d0638c1ad0e4192906c065fc206bed7f508c5f018ab545f4006ba01b2c0ae063e81b76065900261504166b00c9650041b220f300cb9560419c1a01921065ec032e140185cb94a0590b6062ed3acf34885cb64a04192000dcb61040065d81820063f10a4f069c9aa8006afc29569c18818fb063c59d41b7f2818b906142f063fd7c43b16a4197506de5306e9d9ec3b61f6e528187d964a042c018b50628d394aa4424700b9633061f6d9281063e40063d88c0a33b67e9ac1069ac03e98d410018f3063a59b41b77964ba3b05be818b0426063d8196c7f6759632a05d6590a8164ba32a041a6906995367d87db32a0400659dfc418ed) (cond (Nat.blt j 20) 0x418a313a0e8065dc1bf30678419a172175db94a042bc4dc2190c601064df21b692c1132018c419f706284197d067b418275cb8050bf52985ba32a05c06bc9ca80121125064e589c3852bc029d8dc106bf8197e67017f628065a019706f406ff81bc1c240ed8548041a0206fa47a81b316fd17f06fdc8d03a4006cf048019364ac065f19b819787a02e8298904f81af80db9328045a01845065e58e402e58c41081a48d1346923147846e003fc19334a9065e59ac19750606f906147746d4396a5ed8ca81063f0c90006cdc3e01c3d0fd065a5bb5d47f06cbc19314a7065dd9a4197377b2e31419350f0197fc59188440a006ba528090a50ed8728041f11d027550607994365c2a018fa322003ec192f4a5065d599c19717792e10c2e019eb30a248b14f51a419231e9001b340fa0f90f5070e9a06cb0192e4a4065d199819707782e00c975480419310ec0cb7548057f04ac1cb35fa0b513f067a01872ed7fa6b043b5d52013871489c443f46e4641e4063f94e1d6e8ca8175db32a041ae06f8001c33066e431029c19e3061b419272270ac32e06a9c1b3b06afc2adbdd3d49001c32066e1952e8ac16a700654250429019e0061a819240659802e5d5412a5ee9968152a32906a8829c1aba0c95218041b356f1952ba0b04292176cca810c852080400e9063f51cc1963635064fc19b96e3 0x41b6b06d94c804faa57d8ec113e6f60058d9bcb17606cc41b3b066ed1b88c419bf065b4196fc8da65a05598eedf06190bf4013e0728d9b45845885814d0187d065ec4d86841bab2419af070ac19f93ac00a96450464fc06af05b9a171065c1b16c001bbf13f066b41c29067dccb1bf4700fa965041974066d9cc1288b070ea993e8ec124de4021d5041334fa96439041b29064f4196f4e34e03630d87218055f819720e836f061e82b8006dd59944ec19a70708c19f1065bc19b1068ad8fd8f46883e0b070941877061d43b614a0152b72a070d02fdc906070b81c2c73447c6f62211aa06cf836727227990ee82c107e064e5fbccfc1c3b065ac2e9cbc187757b001b72138662066908061c94a5ca01c32065b04070b11e86a01c20067b81c2a6f4070898e83d419ae0bd72217ffa6430904193733d0b8061d4272d32d579065a40136730070e11fc1fc9a80131130071d41a25065b44a019a106ff4196f06ffdbec029d0dc106cb91a418aa6f8065a0025d0c411280c973180419ac67e004b01c7112f63b1316330ee635065f41bf90679c19691240659419a7068843b52ec5b41b27345bd48918d2f07881b79060d4186172b060a403b61d011fe0af0ed75280419370669c90e2c85da4b054c03007654104e901c27064dc2c81837004b04a44ac4a819fc065803a12d85a01b223002e50c41))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x11710c29c1ca0541d73071e12c0191f066c819f426506ec039ccacac96e83949c42f81ba2067e04853d9ba81b6a0a60aafa97539056fc1bff066953ac9a406a6177072f01a6c066d05bd34ae063c0196e4b1063c81c70068075c41c76062066c0a1c8068989341be80f318206e801b7a1381ec066e96f12cc1c7c40506fb806a515224c06f9c1a6b4ad063bc19f17f9071bc18419af525361567067d419b16e70c1beffa97439043acbcccfc196a01a8c3407281ceb1e1071b41952ac3add5258ec1071e006a1172072dc5d419af16a0699ce4a9063ac19694ac071ac01d50dc100b75310419ff00dcb5304021d5141101bbf0ea073946ed9075a01c6d5c19e97f17c1b7947c23f14ce419ed065bc1b3f6bf3790ff0819a93a60e5071ccce09a82f51e0085b964a0539ccd8197b019e85b874a25819e60c5a96fa3b04506ced3c80678169072b81a3e0669858454a00638819604a3063901c6269406689af19f019e84f806db04aaa5fd8ec1066ad2900676068f0347e06380193e066814ac9c08e4998193a06dc15b8187e019d45a419e1091f5fa514742370679419676b94bf005a819e0764082d8a005901ca96731691673ca066844f069d4e93d01bb1061b4773f061c41c6b0b20948c50058c1ca81686724f319cf81c6a5390cb873805ffc1b79061f4197f13a1a506ebcd065ec18777f5 0x10ea5ec072a4193f953a60b0419bc067b0aecac80071ac7b419c1a3b0738c1ae13b87e7061e419edfe6430907f590c2417a3d97e64b0403995141072c5dbc19650801e4076c47981841abc00a96030419a3068d41cbd3819e3075e41afd00b643504029d80c1061c5ee48f419e5943a60b0550e982c1063fc2550c601073916fde8a1d6d92c10f52ae066bc06ea796c53c95ad0a002bd00c87440419ae4fb001da6071941bb56e7070ec6dd606cfc18ef4b0071ed3f00218c981076e401d8c801676063bc025d8cc13a5072b0d0ba74280425d08601069dbe9d0c241a74f53b04cf01bbe10df02067a1984df80381863fa75439045a4ee001ad341cb5245d97e65b0425d4ca01372fa753090419e000ea86071c419bf0071a8065f8029d094133685ba74a05fd0dc41bb6372071c82e9d5201068f5cd419a9fe65309040181be100606ef00141bbd00406fb000c1bef002072d001a3681c7706f181c65532066e44fc4085a53c438d3ec06ac1a21a0068063066d99071d81b85531066e04f94b04941b6e1c38c19e86ee0aa069c92d018f6065d07f419f807090acc6a97f53b044b41ba93a70719c197f0e301aa86805f819818419b45c1c7406c0d4bc19b613c52a12306db038419e66ec0b90718819f64b27fe0096534049ac3f82fc197b067dd3dce9438c4ac2f0ac006a8179072f85f019b6) (cond (Nat.blt j 24) 0x41d3836306fd15f1bb41afa2af42e56c063c058cfa80077e01cb722f0a8075a88a42b41d818018e759706a8ddf5cf721f58ec1dc87309041d2742c06bb41ae1070bc03b58cc100ed635041bf308c955b4fbccfc1b633b7060ad5dc1a27068d59b41bef5676e81b1063acf9400a8071e028c288193e77806af9ce01b28070f01aa872a5ee73a67606fb8c073f95dc83b3067e8e8c5009875107721d5241c97e65b041d29079001cfa007430305984500753030400719c7f41dab00fda730418e20666bf001e81933072fc19353aa068c45a02068ccffcfa40079062b8fe86d50900074e81c631ff1f907a07872d6ff064c41a73073e402590d4176c5643fd7f8062a8fac03b590c13ec3f000fe6450419fc0964218041bb36b8421062dcfecfd0fe41a2d3fd56663756500192a06ff81bfc2f4061a81aee57d066800077881ca106fc5c8c7e418b1538781df606056d067d492f306ff4bb4192b064b41b254ec19fcc18a553b067e442bd32d067de9950c241653a40b041cf906bf50c402e32fa27d5f8067f149d0c68106bf41b71073bc01ee2f25d4c41bb006908be4be0ee86a402b7327427531a041b6a001c791f11ed1ef1eb06d06b6fb06a6e66ea565062a41c230098731041a3206b91c99c88c281976065c019ac11206490192884ba72a041bf106fbceb0183f3a6632073ac187d3a8 0x50e80251b03009c43a8fdc192b3fc074f400e90ee77e0728b59798ec15b96ab1b63f73e2069fc0076b41cb226a076b03b09a03a039cc00dca7305f301b610a9068fd8b1dec1abb0758c036e98c15b27a806ad01aea071b0197e06681db01d2a63077c6b806ef01c300064313047068e4329d4a010c18f81c1d3e3f35b7068e8f902c8fbcfc01c7c0bc00ed653042e16cc2e41a4fc400e10a54318041a7900a7547041f0fad0cc1d3a002f90b518c02640bd060f81d641fa5af5ae002f08fc2f48f55081b3707f068d5889dc5bf81ab1074e41aab06b841deb7770628c18610718c1c270610648d6c01e9c801e01a63008f08f935ec07188206cf018a2068d1bf402610bd0bf76b23b497ac1e642b15a3074d53258802901c3b068cc1d2d00a7435061369ce81063e71769d2810fed848041c6f226074e41b39371063ac0361d5013f50d853280616e9ce8101d8c2c82cca5e3078f0aa55ec1a3d070e41e3e0ba6308041e7006cd9e99d981a2a06de81b3c5a41fd17936c071a99d0cad9f0552b22f678230074e10f3236dd6816a0076e99e8ee019650d0c41bf90b754280400ae3fa14ff15c800ae73e0b00658216e98a816763ec3e5063841d2f01cf02ad4958d19c90d8fddd5298ac1001df922c22a0a90ae081dc4b41c34070a97bc1aa477e73e074a81af006da0ef018305723f4068b01a3a)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x12bf6582bd2bc13d6caedfac2e9486010fa419f81abc069801a7c069881b6606d90029d49c1c5db74a044d11c82b419ae77c4770019f7065c58c41ab900ad934f307be15901aea062b19e81b74630066a807e52bb51954ae44d84d59e8a5fd00a64070402990141066d418b387ba60a043f21c2017b0068f41b7900a6433041aae06db98a93b93958e41a3a0698818b263856e071e98e95f54a41a201139cee945d902810c8510804034f9d3b53b94a802b07bc1302ad2c1dee2b2077b5350c12c684b43b00298c1410096300041a360cb870805481a817858e93b41a7b067a419b3066ac19a700feba504029941410094303041ab463d067e96b8183e6626b4062b1b941c706f64ff065b819f495ba62a041ab94f062006cad48400c19a000406cd40201c7e00806c94028700a6531040201cb6009071fc028a801bf400927f63b00827e5a900727f0096536040149f43fc0101ca200307990025d8dc101e8c21330ba003c83d03c49d01a9706db01af606b99ed02d01d6e069a98dde9962c3465075b17942075e01d744386d0a8ff5aec1aaa066919e80076d49cde843c43c1606bd41a41b6b0b3069a58d9e941abf55ecc1ae5075b4ad64e63b0518c1d6a181ca821781ac9ae818ae2819fc064910bc5c45069906899e11e8181afd1c1d4a982c1077e1ae001d50901005420304fd019a15a1 0x13270af1a107a5786b2067fdae18a765bacec167bd96ea4b0403facd41fea4309041ce706cc55d81a6b005f02a8182c07b17d32032262657462409ab419fa6276b33ec002845fc2985ecc845f82a41e85f15cd88c3fb1d601070e9ae434ea078d19d01a3a3fc06ee01eae526063c14a41dfac7eb96a04a900060a05e02981f45e4bf01ca66ef285070e258e8c2c1963a40b055b909d8c6810709c1c213f9267063ac1de906bec1df55e25a700182407e07a2f8074181ca26eb076c00194c0c1741af506c8c1b293f5065dc1dbb06ec41c25063a41aa706bc65928c2c106888342c532654a30b041af100f8cfe81ae46f8001b0bccbd4bc4bbc5c5ffc1b8c00a7607041f3200a7101041c396b1071fc1c7b6e400642120401d08481009642504021d094113262c067d450075210061d6e86c13f23f16ef081ae906dcc196b06fe41a7f1617ab0b04a64a1067b40166074071168070994f92c8fd12800065070071fcbc01af33ff07094fc12c4006806b2e62e806a0642ea6a968498491b64e3e67c1ba23c18ba40fa0412c06ae801d900811110819ef241af101fc81a0b901a4b98198188591f2e86a75c489864c74d38321d020174ba60a04488f901ab612966d3e206df8f41efc1a6c63a5f54f5669241a6800a62050418eb417620a041cac0c5410804321042013e9068b8f9c19aa407ec0062) (cond (Nat.blt j 28) 0x1732066d419ab075dc1d73081a7706e0630770706c3f43b52d01b4007cf02c56d090fc8748041e9c841fe3730066a41d7106006506d841f21ca8c2c14aa0074213047b9cc819d2f41af7543a94fc19840645105d48281652a30b0404ad4ac541720b052c000a96fa781e41aae06b801e01c3e5418141c1d6463e4576028c1d74075a9ca43d1a072c96dd2a990a8c2c106ce545d0828106bb83c401282214b60048d4b801ff53b007f95a801f857d00de47f16f001f6062ac01f5063a801f6064b401f573000de47d19ec00f24ac007cd4a401f163d007c51f401ef5ec003b5ad40372065b000f2065c401ea0f806b007a43dd7f801e87b60079d78001e67b7003965ee98a810038d5e000e10698000e00698c00bf069980365069a400e952a002e91a80360962a30b0400b707d006e01bb3006dc1be6002f81c75003906d96b8006195b980061919b00339272002d9bdc00b44be0018605a700cbdfc80060f8182d00183d63a00cb15a400b200da6350400af42b00cb82b8cb02d82946b116a2069a10a81be6068c84074801c3a6b24801d9080106cd4021d09014f61818fc5646ae06b900060d4290cace67f0c1f2063d07895ff9ab8ac01cfb0cb9658041976002a469c2c4288690ca4c67d0698d0941be1068b41eb752f4f3078f4806cc43063e54c81e230eb965804ab400798c18310a01a2 0x400c21c28c01101c830b5d5381b000c40eb975804011128183000631520198019006aa40153281a0010206a940102c0014f07100507698018c06ef40181db0008181c7f00706e006700142800102ac0101eb400674015d0040790030790020a3002dc201c9c2981abb101e81e418819a90c1d71075d41bbd00a6545052a01d990029020770669c1e01ac1e82d1c95407c06d669628717ec18818c1d970ae075fc1bb962a075d41aff7819800a30b37242d2b86081cbc733068b81d7e06261c07a56447406d4b500a0c1f02c92b457367230670a206ba42841c6707f941b63)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_case4Proof
