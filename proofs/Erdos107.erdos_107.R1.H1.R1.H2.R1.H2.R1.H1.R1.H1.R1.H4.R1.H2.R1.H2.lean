import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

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
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  h 9 11 12 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  h 5 6 9 = true ∧ h 5 6 11 = true →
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
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  h 9 11 12 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  ¬ (h 5 6 9 = true ∧ h 5 6 11 = true) →
  h 5 6 9 = true →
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
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  h 9 11 12 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  ¬ (h 5 6 9 = true ∧ h 5 6 11 = true) →
  ¬ (h 5 6 9 = true) →
  h 3 7 8 = true →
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
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  h 9 11 12 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  ¬ (h 5 6 9 = true ∧ h 5 6 11 = true) →
  ¬ (h 5 6 9 = true) →
  ¬ (h 3 7 8 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 5 6 9 = true ∧ g 5 6 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 5 6 9 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 3 7 8 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,true)],[(1387,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42dc4f032d94601001ec32e0c601004e032d8c601002b832d4c601004d032d88601001cc32e1c201004cc32e54201002a44b832d9420101700fedc50405403fb704101300edcb50404403b72cc100f00edca70403403b729410048c032ea54101f00cb980040000003f04036a6101001b403661c4100000017c100edc670400f400cba650400e700fb9650400e500fb9630400e300eb9650400e100eb9630400bf00eb9610400bd00db9610400bb00ba9670400b900ba9620400b700ba9600400c380032e194100d0b300b986104050032e954101200cb9500402402e6144100700a98510400b300a87550400d30025000af100261d541002b4000007c100987530401803ad94010040a900cb65404000000cf04298032d94810018003a5940101e00a9650040700261958101a009865104007f00cb94404007a00cb64604006d00b964704006b00b964504006900b964304038025951810019402e58d41001b8032d89010018402e589c101f00b96250407402e588c10000002fc1009652604006500b432504006300b432104006100a43250407c0250c94101d00743230406c0190c94101900643210405c0150c94101500543230404c0150c84100400b9615040000006f0402e584c100c004321504028010c84c1008004320504018010c80c10000002bc1000009f040000008f0400001fc1 0x400b1edb6209040265fb96209040263eb96209040261b9642090400e3e65420904026afe43209040268fb43209040266eb43209040264cb43209040262fa43209040260ea4320904023eb94320904023cf64320904023ae6432090402380af654320904007513fedcb109040227fb96109040225eb96109040223b9641090401a098731090401ffb963109040179985310904007f65431090401f9b9621090400b9f65210904007965421090400a365321090401fef4321090401fce4321090401fab4321090401f8a4321090401f664321090400f80fda9880400f60eca9880400f40dca9880400f20dba9880400f00cba9880401620fec6580401610feb65804013f0fdb6580400c2ec0082f0013b1e00dcb65804017a0dc96580401780da96580401760ca96580401280dc86580401260da86580401240ca86580401b50cb98480401b30cb97480400ef0cb87480401af0cb95480400eb0cb85480401231a80cb65480401a90cb98380401a70cb97380400e30cb87380401a30cb95380400bf0cb85380400f717c0cb653804017d0cb94380400b90cb84380401760cb64380400ec0cb54380401750cb98280400b10cb87280401710cb95280400ad0cb85280400e516a0cb652804016b0cb94280401660cb64280400bc0cb54280401620cb63280400a10cb871804007f0cb8518040) (cond (Nat.blt j 3) 0x40226fe65329040224fa65329040222ea6532904037dfeb432904037bfea4329040379fb94329040377eb94329040375ea94329040373ba943290403712e3987432904036ffe6432904036dec6432904036bfb64329040369eb64329040367ea64329040365ba64329040363336b9643290403612ae986432904033f000000f061d90ca4100cf3a550ca4100ceae550ca4100ce2a550ca4100cd8a966150ca4100cd0cc61d50ca4100cc86a7d950ca4100cc069f9950ca4100cb86969950ca41005ac8d7fb72c641005a48cfb72e864100beffae5864100be458fb6e586410058c8b7b72d064100bd7ee59064100bcfae590641004efb6d5064100be49ba61d5064100bb7ae58c64100bd49aa61d4c641005b79950c641004cc7f7b72c864100b97ee58864100b8fae5886410098261d0864100afee5908641008e661508641008ea61cc864100ae6e58c8641008ce614c864100597d94c86410058f994c864100afbed0c864100af3e90c864100aeba90c864100ae2e90c864100adae50c864100ad2610c864100acbd90c864100ac3990c864100abad90c864100ab2990c864100aa8485950c86410039c6c7fb72c241003946bfb72e8241009dffae58241009d42ffb6e58241002fc6a7b72d0241009c7ee590241009bfae590241009dc7b261d4c241003efa994c241002d45ffb72c8241 0x61d6582c1012cd0ca582c1012b908e1d6482c100ffa14e482c100ffe1e59028100ff61e54c28100fee1e50c28100fe61e58828100fde1e50828100fd61e48428100c914c9902c100c894c5902c100cc9485902c100bc950d882c100bf14c5882c1011dd0c9842c100ce14590c28100bd94d90828100cd14590828100cc9458c828100bc14d90428100b895188428100bb14d88428100a98dc3fb72ea4100dbbfb72a64100db3fb72a24100a80dabb72e9a4100da3fb725a4100d9bb72a5a41009e3b6ea5a4100d8bb72a1a4100d83b72a164100e989cbb6e5d641010c3aea1d641010b8e8ffa61d641009b8ce3fb72d24100cdbfb729241009a8cd3b72e924100ccbfb72524100cc3b72a52410098bb6e1d24100cb3fb71924100cabb729924100ca3b725924100fc3fae5924100fb88e3b6e5924100c8bb721924100c83b7255241008cbb6e55241008c3b6e1524100fbbae1d524100f8bfae58e4100f808abb6e58e41008a8bd3fb72ca41008a0bcbb72e8a4100893b6e98a4100bbbb7258a4100edbfae58a4100ed07fbb6e58a4100ba3b7214a41007f0b9bb72d0a4100ebbee590a4100eb3ae590a41001e8ca661d90a4100c93a6150a4100ec0c9661d50a41007c0aebb72cca4100ae3b71cca4100e83ee58ca4100dfbae58ca41001b0bee61d8ca4100bdba614ca4100e88bde61d4ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x173cb62a0405e753cb62a0405ba964ba2b0405b8963ba2b0405e3943ba2b0405e1643ba2b0405bf943b62b0405bd543b62b0405bb43ba62a0405ac96ba42a0405b7543a62b0405b2527875962b040525874962b040520854962b040521873962b0404fc853962b0405ab843962b0405a9743962b0405a7543962b0402684f7876942b0405a04f5875942b0404f3873942b0404ee853942b0404ef879642a0404ed879542a0404eb879632a0404e6859632a0404e7879532a040570758642a040571437532a04056f3e6543642b04056d3e4543632b04056b432cb1b04056a53cb91a04053a964ba1b040538963ba1b040536962ba1b040561432b61b040532962b41b040530964b21b0404aa854961b0404a8853961b0404a6852961b040535432961b0404a5873941b0404a0853941b04047e852941b04052a47f875931b04047a852931b04052647b875921b040476854921b040477873921b040472853921b040473879641a040471879631a04046c859631a04046d879531a04046b879431a040469879621a040467879521a040465879421a0404ee758431a0404ec758421a040370532641b040362543621b04036c532621b04036a536421a0404b8964ba0b0404b6962ba0b0404e1432ba0b0404b2961ba0b0404b0962b40b0404ae962b20b0404ac962b10b0404b7432b10b0404b2427 0x40624dc7e65b04066ab97e65b040668a97e65b0406f2b87e65b0406f0665987e65b0405fadceba5a040668d8eb65a040666c8eb65a040664d7eb65a040662c8db65a040660c7db65a04063ea7db65a04067da7d965a04063a6bfa9cb65a0406386bda8cb65a0406366bba7cb65a0406346b96b887cb65a04063262aa97b65b0406306b4a87b65b040154880114b400d5800096cc062a6ae623987b65b0406ac87ba95a0406aa87ba65a0406656a887a965a0404e8dcbfe4b04067ab96fe4b0405aeedcfb4b040676b96fb4b0405aadcaeb4b040672b96eb4b0404bc5a6dcbea4b04066eb96ea4b0405a2dc8e64b0404b4db8e64b04067686cb94a04067485cb94a04067275cb94a04066da9cb64a04066ba8cb64a040669a7cb64a040667a5cb64a04066595cb64a04066385cb64a04066175cb64a0405b7a8cb54a04063296ba94a04063a5af875964b04062eb96f43b040478562dcbe43b04062ab96e43b040633a8cb63a040631a7cb63a04062f85cb63a04062296ba43a04056e86ba43a04062857d875963b0402ec57b876943b040624579875943b040577879643a040572859643a040573879543a0405fc758643a0405f0b96ea2b04043a524dcbe42b0405ecb96e42b0405f7943cb2b0405f5843cb2b0405f1a8cb62a0405ef85cb62a0405ed84cb62a0405eb54cb62a0405e9) (cond (Nat.blt j 7) 0x5bd535ffc8fdb5a043f21c201141a552a58a810fca878046cafdb5a0401341d0918dc8f9ca4ea0ea8032a55810fdba580432950e01a54b62b04012b12f1250fdb98804f90688ff98c48e031d50e015ea6aceda9509057ddbcc036a59c10630ff0fdca78048c1984fb86c08992d54e43f721e010796ea0e70bd0bf0750c85438043f71c6010fdc728043f71ce010fdc70805027a22400c8712040321c88100c8732040321c0810754108041d5086012ae2321aada6410907ad904241307a85b64b043f6ea2013700cba958043edad03f6e1e0185ba64a044c58a15b87ec6003c87f032a10e010ca8538043f6a16011f7201d4c8201569021ea5828185a964a043f6a1e010ca8528076a3992c1266e642109041d48420100ee4d957a07c4dfc4f4029d51010a754380429d0c6014a11f00785e9016d372ffaac1019f3b73eeac1019ebb73ee6c1019e372bae6c1002f7b7ee6281002efb3ee6281002e773ee6281019afb3ea6281019bb72ba62c1019b373aea281002c59ab73ae6281002bf6bae6281002b72bae6281018fd99373aa6281002a72b6e628101cabae7f9ac101ca36e7f9ac1018f3b73edac101c93ae7edac101c8bae7e9ac1018db72badac101a93b7ed9681018cb723a56c1018c371fa56c1018bb72b996c1015836eb996c1018ab727996c1014f36e7996c10189b723996c1 0x15a20e20bb0e718d00cb8cc14ca586c10e70c85328042e216a50e810feba8804600aadbe018274b52356e86f26e02b30be075321804fa19a58b4394ca0000ba870046baea7992c1eba960907aea586410ca9428061ea50e81421960b04c8819c017b1a51a16ac07d0fb66c73d07847543b2ab6bc0bd1790feca7805cbd16a754ab803f6e90100fdca6045586f2a57992c113512f0fdb858042a41e402ea14011a10b13f5005d05f81c50d07c91b8b6a12a871ae5ab42d85c81d51888919a41d83d03b9d846108a8a81fd1d57f7de0b40600a1ea62109049f418d200dba6104fd99005ec5c41b90c47bd1ac867e2a506f6aa0b316f0723f767a2a30c87438056a4dd81c83c03a9cf403aa59c10790c8730805a941d001d4c0014235b0ea95309050c7da65a050005a8fc19fc036e554142f1254f46ae2235260c8731805ce550681005b85b05c19dd8edcdd8b419818c2a059019d098790026190414331f543f009862105bb59c418c9e01800399514120f9cf942e42a150e010a86438042a190a014665e156b06d0790a04742d9edcea18a814270fca738072bf6e2810036730ca87380459c5ac4fceec1b0016413a5cfe86e10d199c9b81d50c60167e6724271e957262e1ef2657b9e6431090558c1d4c42010732108054e588681db6210907b5884241073da6210905f54ba62a048eed5358ac1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x55e82884e8000642100581650ef6253f22b007d13d3664cc9904281770ea9410904eb8022a22177e77012317b304906843f726201061bd9ad7ad3d8c880194844144c006532104ce94b8ee8673d4303e0eb9420907ae5086410d148c59082813ef0e500194190198390ec801002590c010096437049d41802fc18818418c384ebc0007543404aa49cd4e418380001d4c90107013406290700a85ba94a0616e90e8153666b2a4129005bc5a5ef0285ca83214c2013848918158ba90842410c9643804f83aa590a4100187056f2fe6f96355b5853ba2b04ee49190ac01e81b013e0ea1a66f57211681627b507a7b3741c9cec186a4f83c186e56d2fc6f70ca854804321506016315b1549631a04ed4a52f074310807ad8c4241ea63109050903214c601a85b63b0616a58e81853a62b0616e98e81612c4a6aa01b9c32a1d2011e71eb1bf216006e82f04d1e94f72d060f13a89a9bf5e9d023813a06c00ea643046844bc5dc1d50c2010b60a00bb1780be0e21818276235a3431620b050d8842810a0eb9210904db5bc03b03a43943c5de906a4eba96290401b377e21c9818354e326317b12900ca87605dfc82300ca754805bd0adcaecaf42f8d0e5b85e64b05dd43fae1e0167e0d9d0c2bd0e60bf0eb290b6e9f996c130077800eb64305bfc182e4bc23c6ef77900e9643043b01d826343ef0e4 0x13a86a716700a91fa89ec5f47d41f96ad6c4186607c6e66665710e00b021794217e0b546b0b84bd0b90bb0bc0bd0f60e80018655ec6656e5063a4be17fc38c5882846c46a86d83d439c04e90e40c85408043857f402a02777e600fdca4045e07c01dc18b95785325ba006542104ca51660381e16943258c601101d884201054210804ea01dc07fc5b532529af0019480410c8520804cc418be0bb1c2882bc6992dd18c1cfad084241fe421090616a50a81a96b42b076a7f92c1767016b4bf4e950841b44cc1bc07e563306a6b30761a10e51a9006320305c980258c9012ea006fc18a85a92f96206a476a060c0dac3258860129d8d3e21aa50e811cdc42f45f038068431a472264b9c2a58ca01006ed7f018a43ed528641a07ae504241521743218ca01009b448cda42d85d10ae16a58a81127551e80eba964907b6a5924100a9645042cdfd48f036a1ca010fd363102c05b90944891d7ad8842413ea16d8ac100ce8d885b42c5aa6a16d0ec1a96b43b045c0dd1022ea5042411723bd008c04c86c07d07b86a9ff438803a994c10609032ea5e017f35204be23c7b57a777776573957806513164e3343f233a23aa590241ea9641904aa0806298ae0db8377976733a1650a928c85902c1285b0edc006291b85ba42a04288321486013f64660f300cc469c685fd02e5fc8a94d94af44d3ad908641) (cond (Nat.blt j 11) 0x5ff819287246a05e75a528906e21b83aa54ca4154187b2667e90c1b9eac2b0bd0887b6a15241487e9301fccb88186d1e423c7211c1ad9f59b43b498818af17400ea65704039950c100ea5470418b47ae33b2eb062916c55bc1866060e018287f60bf4a33e53ed3eb7fa0bb0b600b9c18692be1e057ec8db95a048ddbf0019500410650bd57823c1350ea1f51390751831d4ca017362b91b1f6e56811bb186fc8f078c1d9ea56b15a83a4da0d9818273fc07a0b01fb00b88ae46ec8cc2e8a849dd600fdba505e94f063ed5e0bd15d17f0db050710a7532804ad69f6e56811b70feda78048ac1c402b41b622e5b666f6f3063dddec9c89f12885061ac8a81f1ee4b907c76a3996c1eda8649047a54e190a8100ac06c88a97d0d903f728e011b02ad0a75308053d93f02c81c0f9829d486014eb4390a32108068f214a8100accaa8c1ac2687b72240ab1819303f83be5e05ba6f56755a45a0411e88b03f7292011aaa4c963a04a98290c42010a75318053a002a532326d1a71ff0b01a31e92652a31ab1a61af1fb0be33b15c986f802a41a626226c7b12241fe061c44d8186f3c03fb68811f90bc1003ad91c1073302064a03ec2b4ce86edc8c02a12ff7ae1a32211fb061b84cc03a991c107100ba953048f5ee0186a539642a0443b21a117c3a823e0754208046a868fad9082411bc1a67bf 0x55ec3854a46945d93bc19b774c963a0431cc42010fdc74805988033533b2376e02f36ba00c854405d95edc19b82b42ae0648479818ff464460061d43210c6010a73208047f548a9f210e817ea0fc1bf2320c8421804aca12e98a81265063d212a58a81a84b62b05ff16ac6a1234032c22e2a66b72ee060d4ba9cf419b02360618c8c8ce8bb018f100c754405fe8a0ca95480472ac07c0a2a4c853a0447e20c7421804243a4301b901dc9bc95a53dc284057807b6f1a3c752a050ac000dca84047a5684ccc006496ea7996c100ca853045ec798c9002ff2212793bae54ca4127e063ac6c18e8df06d47f098802550c012fb1fe27f2489c6c12060d078c88ccaccb4c84af418e257b1787ec0ca95380432a50e012fdeba954907aea50a410ca973805ce550a81739420a05d940060e802e551c13723ae3aaeb95429045065cc1dc881bf88cc3dc6f90b402f2370065e819780075424043f001d4c80122914ea8e9ae57992c177001ffcbb87c09a161ac6790f9244007532204898321cca0176d3a200bd1ff0bad9d8da48bcba47b06cc7a44d07b49943d89ac18b817d2cc346a418240ec6e6623201b89c4f489b47b87c47d4e845064e9cd9ad97840259098107000ba922043c018be7b800a9421043e958803f13f31f41b222701fdcb9818711e82606710f1266062cc5e061c8063d003ad51c1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x100311c9c500e98df45f89fcbdce32115ad46337062dbae7d96c1feb954905c9032550e0100de59950a58dc2b4ac82b8842f00de09e8bc803fae5416216353f566ffeb95390418a34aa2ba3742772ec27406587fa54ca414a30f83273292acfeb6429049dc9e49e8ac0a909f49f8bb05bbfaea5a41064e0186201ea55e9fc418b1eb9f64b0403793701f62722ea1710a32274c19b7066d4ec0eb18b1bc45ec5eb95309041cae5790ec10e12a71277bf36c7e9387d49be56e90e8133f06488bbd7f44a4183c00db0dd45b4f066cd8c18a09b8b999b9c9c19af2232ec064e47f83254ca0149a9d4e56cc5bc60c8d83812968f258a81062842f0de0bb0192f230060e4de8db84c47940372369109acb8cc066b19ac5a819b062d416c45b5285153d6253a53a97a8066b88807bd69c5f4325486010bc1ee5790ac13655f70fb1ee268060d87063f0ba4ce448c036d36f3662682e02419a9668167066b58a8d5ae16a47c47e394e8b6e73a23a6066ac7f47b019b9731428eb95209043cc29d482010c75208045dc3d83dcd8656e90a81db6fe4b047a09897c4cd4ccc18f62e3060c099c9909e03aea56d0ac126a07e27d87a953a04036733e062b4d94187b1f52602b800eb95304af4192a1ef13e3bb06c16067906066d009853105e006543105b99ae8bd4be43254c2010c9531804e1419a87a472462f 0x154e0dc87080419ba294958a56e5485c07118193a4af08192e38182c7a83a126d72f2e01ca8cb94c889e81cc19660a502552d8ac195ba64a04bfc1821a64210904af005b4069d0182177d7795242bbc8ea65a0418fc062a09f41d16de52e98a81c8eb94a0403ec6be77d06084194372152010dc874805cd090dc871805b8578558723ae568100642030654ee8ac1085420805696552e8ac162647e2215b400f8dc0dc873805be1d9c3062c5fdddcdad12d91811e0aa92f10e134f0068c56e94e88b05a8ab2486e82c157900192f3e07650fec87805806383b2190a411e1ec8632905bccb06a066a0eace4eb291d402190c01060a5eaeea590a410dc84380418b93ea3260dca87804cdc980edc4b0bf44d14e1082816e0538641a07213acac1165534feb210904073972c43227c2f820ec862f023b3203321c03b37386e93003721d010dc75380419f6063d10a509c9e4bd437214e013ae4be2376a832e1032a592012eb2fb0dca85804000a962506ea588241ba96219047d04c89d2ea48424156100ec403726101327321065d019727be45ce99fd994cac8e58c52b52d5095afc18e23613651ba2818e0062d07fc4a94e5882814ba4ffad882412e92a8063a2152d8ac13a26f82b12b8065a41873183f642109048a13063d0026d2e35262e073a852a04bdc3729ce0100be58f4aecabcd2f7) (cond (Nat.blt j 15) 0x56916a04a42f47f50e83a00066e91ac390e0dc8728056a1ca019bd06aade809b440a3282ed69802e508c13d89c200a53e064ddce80066d919c1ab606ae01aba0e02819ba07f07377d26a069a06435060eb6fa4b0500679cc953b42b0402e508411fa67462c064cdadbe90842416f31220019b10bb7782650dc8518042c89e614ed0ac173218192f5feba96329040066c4193f00eb6450721bad2c142a1ac0ad03fad08241feb4219048fd8b4c8c00669d0e02c41bc1dc1c1db88ec1e81d81b9099544395dc0197b0620649d006aa5cc02d3fad8864100eb6250403aea54106e06f6c1c484ef0854318042150c2012f2449f49f90bcbf41fc03b2a1016694ec86c1953b21b07b2950a4113438dec077866e5fe954b63b0429d0c20126947c66e2b35ec3aaba953290448a1ea5528137607200197842942f06b0674c18f822c0a27cfdffad8ca41067060514e18f14d01bc290306ab018ab060e5ec54f03dcbcc19354b0063842b4abd7c1c3a6a94b62b0548caac4b41bcdcc042607f70fd1263a0a2408a53b62b041914c418f400feb6505cf02c5b3d2f8b8ea56d92c13ff2884753300dca5380436cdba54ed8ac112601ecc2989064e4bac9e00063b850cba538042b14ea58a8100bc0bdc2ab23ae968100bd21e950e813af06100182f27d076065a42a003f73fd07034f94290193a38021d5041 0x1012c03c81841b3806cd84e10a819b10670ef5f65f0241b320f314790af8fa4cb47e81b6500632130454ad063f1133652d56547d0e842d065d1bcc1e42f0fc07069d18a654ad86c1065f5987a952a0590f53f900ae15a14a81824012ad2c41b2d1334250ea06cf018b206280187a0f253b5612b93e4062e019706efc8eb64a04faffad8424162d06cd404a8644c1089f066a43a81b28067ed798606c06d47600864340558d7bc93e03241f14a532e5819a60d7acd065a1a84fa018bc381976ba96319040081974062e8183667b5f927b2663e6007209e8994f9404a3067d81ae4504acff5a5e15e90669039403fad1417e000b9433054d4abcee8bf87ac18f247fc86e43b04c9cf065fca0dc85280455e110196eba9640906ea590641140062c4182d6725f010026a065a8182c72b5f1527528631a04193d3bb009dc9bc63ba00b9413058900477065d9ed4fc4e4650b028b4818f012b7270659aa56d0ec10ca9528049916dc9cc9affad042413b5952b41b0403f03beeca9649042e52840066fd1c02c89cc3a41f02a070af6419e35ae72e4c50096427055f5a8d5eda958dc381643d0a8068feb640907fad90641203a41b5a9d8ec4f0ce13d5aacb2f463312c3eb6fd064f04b85c84bcee42d4046c067dc2b839553c35aa72a7a206af41abb08196b47c3b80b43ea2f346a1bf6b44c9)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x47071007fea421904ca9be0fb80523069c8c9818334a313b6bf5633418be6f1065881825060e40214c8410832108041a6e73f06c6e71254e90ac1334fea420905bccc94fa40068ddaf86e1bc8ac80527068e93f41b818419f013f06e8cca1323132b43637a2672324fb3a4781b7d069c16cc1b3e0e153d064f018b8065c81978500214c8014580a85328053dc32a0ca0128806bbc19e97aa4605a687ba43a07faa5924100fea4504a0698323aa56810659cbb0bd18f06a50dffa9042410698254a906c10018c1aac10ae949d48c1964061ba8e43b040066f04e42854840060dcafb9b04ad819ee013b93dd8c03258ca010a47a9167013b01a294f6401b722f7007653104be5090da0c068f81b2c1ff22006dad684192a0629823640c00d0ac19a92e056e62e001a3606b20006ded9d0aa8010c40412e50763108058a818a702172d0e81c85e43b053d41934013b1388606da0bb47d87dc306d895e0fed0d044f6b85e43b041932013a9380406d98bad8a8dc4fe41b751f41f527933d2ee066cdf889955d87bccf018eb0669418e9063bdc901a2b421065a599199819ff0cc37f536331062dcfeb8a0404e80feb98806e7a99281066ac02ea508106a810861ee99281fea610907aa7d92c132a952a61b06e3aa56810019e6373069b824b9339330335012c032ea1e010fbba8e65b0773faea81 0x1068b0e09c67f62906f8019bc3bd72943b3bb439063d81aa01a70660b3015e95c15d82d01a634a7067146a06bc69c78589818ba063896f97982a150a0142e068a02a10860108193933967e63a1b501cc5cf419b83aa7af015d818c1aa75ea068fc1b3b0b00ae1d4d14c94ab73fa628106b901aa2069d9c621062dd6b4ef032150a0146d0688c8ec18b409cb9ce819b53a77ac015bc1934fe62109059e2e1398ac106aa00069dd09018f14a6425473eb8542904056a56b420839642a04acc2a0c860100a853404056a06abd580290d8c187006e8c1862060815f0197f063ecbb1cb8f06d94449df87395d15c92c85e1bf0266e2f806ebceb00586c1cce172d0a812f1014f41a7417c00a8732050881f92f818261bd0a75428054e4006aa55914e8907e065e4183c06df4cf4186a7782070feb858041ec5c5bd431aa853b92b04bc0e900ec853290721790ac130ba5ca4006a8c19737720a852180418353360618c61dbc41aae00a06bac1a2506c854b8484188288be41a31562dcafe9b041f803fa5941061a002be3fa33466900183006dc42069a58f0b981b7d37a03ae14ca41b85e42b042a14c6012be6fe001a7853352953006d06391bdc1968569060ac1b6c32c060e4183f06bf819f87b946f493061a52a45845a1b95137b1c594ba42a060ee90a8166106a98fc9d960e548681662241a61) (cond (Nat.blt j 19) 0x106d91e8d0a81c2c67d068a9ffea2109050a0f952a08be54e886c10e801798480ba01af567663a4256725b806aac81c97a0006421305c4e806fc3fa550a410c8b21ea592810a922103b2a58a4142406a8849c04a14216e206684006a9019b042d1225e55b9437430001ae506a8d6c024e14f4472120121070c17916e10e50bd0d4006ab16f41aa637e0f7065f81af865a8437150e01dcfeb5a06d5398ac1069536112912aeea7f9ac1dcfba5a0404a71b5cadb95a047d005b55ab5b11e21ea1e3343bc1c2f066f01938064d81934064c07846f4a6bb76f6b76bf06bb11d81ab806990018840c14382ad7726ae081a790f75ae26c4252aa001ba606db93be1ee9528100ba950046e9a9c3bcfe7aa7d96c106b9432d0c601b8ea94a0650e986c1016b168819271b8064b46e418ec1ba10398196d59d88a941aaf064942b4306d9d3a01b79fea9629040069bc3b56c1690fb4fec05a957f0605fd0e3069c8f106f98d418f10c19b0064911a82a1502016aa7ee065a403e643c3e85f3065a07b9aac0069d56996901ba15fa0e0069bc03f72d410bd25a85aa52f01ab6eb852190402a149010a82108060a590681110d8fa13eb8541905289297f990424106ba01ab84fb0668192af0019a5063fd0fd4e9a801aab015f01afe1ed5f1066f8193e061a4c90ea02a1482012fa061b8057b497bc18a70b5 0x7fb21924157f00ec984049a47841cb02b277017f5634a7069f41aa906db5b83fb259241fa9640907ea59064100ca96304ca1902810dc832807b23d0ec1c8eb43a041abf1ac5631a43e3015ec9e8aa4062006bc4988a905c41af306fbc4903842897f07bd55a01622fe4b21704c1aef091b45005841af206fb95fd2c525fb27162f0a9642804bec5ac32a1c601463062066a005fc13e06bbc1beb57c4ae3c1aeb5fe5f82fa16c061e832a5d20172d4ac344097841b7406d901b327390600019f5064c93941b1c9b73eea2814bf0628405f806ca41c2a16813a06bac1be75784aa2c1ae7061d8a5fa0ca9728051e019330cba658059d01ab1721960b04321c8601732eba64290444b1064ad4cf723f9ac14ff00c865605bed3d005fa084d16b96d8bc13cc1b272f532a43e00197a7232ef2e6017d0192a56e06ecd4d01be55fcea9fe6b041b41b6606cd81b2406495bf5ec4f9d6ac1b2e34290ae93c0afc1e8af81aa6017d97b17c81b97a06ec2b59a819221301f82241a322b22372a6a2064e81c2b0624354b42f806c95106ec41ba553206f8ce066ddbf1be818206f823323d112dd192a54c8641fea9619043d4006cb82a999c1abc3b41e54e98ac1fea620904029884c1c8ea64a0481f54f26b3b54ea2b05350006ee81bfa0ee1f5fea960907fa9886414b14ee23f46612a0ba94280405bf1f7)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x10da954804767484ca62a041b64627019e19f81b7007906d0787a62e97a82bf79f76400b642505bb4227706e91a7ab1c006db99d81dc1ac1d8ad426705e23382be001b6d67507606a0756dc2b422c2ad06cf8de81949cded5cbc1b2e067f836108601060f03bf63aa528126d001b6a6720730670722b115ca08a5ec1bc1e80b8ddf89f818a661906a8c1a6d069fdcb1ba14c436150e0166d63d509e0bb49c49f9b8c1c36d8eca5a041b3ffeca969049b4dd0006d999b81bc18c1b8ab5de83539060f02007c5f841b3c067f8006d919b1006d06106c2a4060c00259094100642120402a590c1072b9ddcae8197f2a8775275061f4f40ae01b240a7321804029d4d0166500dca7004ec90b818a4060b0806cd41c39ba621090452e1621b40b058c01a7f36a5b2d2c185ca62a041b2d063f0072b50a0da9538043260001b3763f06051f146069d041f63ae56817281c01e0060cc1b2c069c8006cd18f1d45c2740608803721c810fed878041a6f063a9886e82c12f87231f70d85218047cd890063d06cbd8dcc5c9d9d8c9bdfec98c186b76727e73d1ee5ab00fa96507b23d92c1ec8fb4b048762065b8a9499bfb215241621ec8f65b04ab819bb068ad3c48b53f58b9dc13801ae9221063c1fe003fb294126a13a23195ba62a043aa54e0106fd2a56d8ac106bf4062d63606c9403fb2d41301b2d 0x1001d6100b8641041bfd73022f0ec8528057c8183d063f418b5ba96109041aed06e9c006ebdadc2e02b02dc9b8b074fdfdc1c2c7fd33f2f67e37bd3260dc7528041f01f4037214816a107877f3e27b17695ee5323ff6b30704216310da852805ac065f5081c2706fddcb018f82e122c071e489c1ba32b22602286202fc01acc2ccbcbfad90e4126600b6427049b09d5d9c1d2706ac11e4d94196106e812808f079036a54a014ae23e23d001b7406db01bf2eb6f43b049841c254a4001ba56ad0ae0a20ad2e47b52ec7b92e5061c4ae418e10730742647bb2fe181c78065ad8e58dd8c4ca5cadfadd8c19e7067f419e57230dd9dd56c2ae25aa56e81d08420153a0c0068d1efccc01bb8001ba26aa0ab07f0aa0700712e906fbcac55e96941c6fd8eba5a041b7833701ab9aa01ba00a907d0a87b62f92e77b42e0061b1ee0bbc1b81bc8fdb7267e673e5d5cc506ddc1c6d06af4197a0707a27746fe09d8982b506b001b7f6a70a807c0a706d06e2bf074ac1a3406d80186f509d8eb94a0763a996812b853301aa81b7c6a47b20a50790a42f3066e8b8dec1375e6a27cfc188036a14e0167f56e23a59f85c84bd0aec18672af062ddeccba81a41a81c767cc2fffb62109059bb6a7adac116d90842415ad7aa40036151017b33061d9e7b2bedac106d9c06696f3d8eb64a04c0d8542805ebc1b34) (cond (Nat.blt j 23) 0x650ec86c1b943109041cf737c06da4dc17b81a7aa96cb2b04bbb69bacac1062e81bed6ee00dca6304dc82c61729928101bfccf81c2007694252d57c66078052a7b227377c7644e77f60699819f006fb40061d4dd01aae06fb0006fd1bf1c881c390fd0f10fc33b33432836b060b01822070f419c1930063803981c01da261b63d5c8c98d5199be82dd1a160d85328042adb06137706ca01edec42074f00070ac2b81b771c01d950410da943804c0764108048a8306f9939aa5ae92c14e606db41b6b06be418a20b4781be125cc00076a01b2a06a9819a5063bd77a1741b70232733001da77720a84bc200258c8012260da932804206c9c1aa30668818ec51df9a06db48bdcc0076f06f81d72e92814bf26b06bcc1b6706d948ac2baea4c424106ee8187f7295e17290e81002852d82953ac506ef01ce04bdba6321904187851dda17298e81632b40b0419a406c941bb50a8001d7c06bf81a7a632ba0b04a77240006efdb9c3a02f039cbcc18fb0ad0ae6b344d8c04f277a73006bac0562006321205dd00258c941001ba706e941ba37780a64b81f54b176e06ec4197201b84c80bb414c84201621181d2106bb507bc776074d9dd1dc818f20745f9101baf06bd41a71065c02070b484f11fd06cedbf80061ae506e82c11f84bc1f9060881834001c52992b07c002d8c9414ba7664ac101868 0x1360d8ea95a043614c201853cb2b0435303adba9421904193a01f8dfed3b40084140070edd8c1c3a0681641381633b200edba5041cf94ae070bc1c2d0fd4f876006981a98481f800072f81c39761072985884d8584ec019819558c18c1a773b1068e41db01271283a0076901da27ab46e7f76291240f17b73b23b5070c01b763a1064e418f95ab62b001cbd072bc1c38760065eda9629045804d04fcdf9fe4ddc18d584185588be018fb069d41a37076b8494499806484b070b81b74068c419ef37f064dc186115cac488df03085421804601085882c12fa072bcbdc0069c43ac49032d086e82c156e061d9de0eac7f407393783710648650ae82c10c182c7b67ee6655a2854ba2b058841c72063bc0064a94f18800072c81ca4070b5cd5e13612a13536d6995375d4e0bb818f1069acea83ec3f002ea51c14ea3ac068c87075e4de83c8be81bff2f876e7200fd0c1928063f17faea50824153900025084c1ba4210904186c85ca42a04e800072ac1c2672e4ce8ce98e904bc48c4b8d9818f033a06580db5fa12530401a64068981d7f0f40f57ac064f1f90019080415774b15f7ba954290418e40ed37d082f1be03bcbdcbf4de00854cb2b05e801b6f643b20b040728072941c20071dc4a43f44a0d314a8a52b2e1068f8df402a588c1075e03b43b94c14c5ffde9419f95705ef06fda50ec82c1))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x401d50c4132d067f81b32001caf7b70607e7072d9c8cffce406e06b06dcfb81b213f600a873104029d0d017b117b075d43fb65e012aa1b2cec1202190c6010863218041b3606ca7b658ca410da8548069f65928172a4fa001ca57ad1a21ad3e5074f01dea06aadefcd95584197502a1b2d2c1a8cb43a04021d9041431b20b04f01e9c1c7f7ae41edc1ca61a817c069fdbccfbde8c9f81df61a73f6070d8018c4141060d8018c80415206be7a30085323044fd3c1c801ca71436a0c601831920b04700b920304706f980a83cb2b04182506f90d020c6c82c1318620a041be1a86cb2b040662076431805fdc1af1001c70778073d41ce717916d1783af06b884f84fcec0f9c1f41a7007c57a07a57b331064d070075433041afc0659ceb56d1af1ae9dd44c938d9103066e419370d85318044e4ec41af7069a03f41c6536c00196d3eb06ea81c6400e7fe06ee58c6c82c1001cef073841c6a7721731671723aa07707657407457532b064b81aa8065901a6a1381393b137e3c19e42419a20543108058ec6071801ba606c881a63953ba1b044cc48027b8076ccc01dbc1cec5716b00629ceb8ded8943ba1b0650ae86c160197f061856e01823001ce907191db01c45b41dbb16116c3780669002e484c106cc81a41c3413b1eb06f56d06d06a84193d0032102058d019bc065e9aac18a21301313a9 0x10043103047061b49062d41caa328641a056fc36a0ca0173e074072f807fc073d018221fd1f11fc0a5060b01cfb06bd1da1191fe0bcc9067f01c612019fa070dc7881dbc069ed96209050c90e81b3107857607d7f3567777073f81e41c41cd5ac28a610c42410da8438041867a84cb2b06d90c4241318420a0418ac0718c0079ec1b7a0af42b001cec07d060901cf31f51e906bb1d810f1fc0bac7d01b91081e7a06de42b90a807f3073ac1f01823073c87d07a01aeb73f43b7ef2ea06d407cd1881cf407688576f53f1ae7f156e0629cda0e060e4032191410a86318041c6e0ee062de18f2cac1066e81a3c600075e81dea075c0d7eb5a027e073c81c81d41b4021880810700da820804bb0866a5fb079f00190c4410818818d6b41cad72d001e7a070981ba27fd0659ff90c4241086210804186b321b40b06a32cca8100187a33b062aaa1b252c101f901cbc076fc1d6500b8637041b02a58c601078ac78c6dc1aba078c4788fe41b2c3ee4310709c1ba9062881888066078067b019ee065c019fa0dc750805500cb424041e3800b4203041ae900b321304371ce94a85e5ef14c460075436041871181a270609c2e41901ae101ef01cb4078964c6c82c1065a4191fac1cba1bc1b006acdc9d08c1ab51bb3f206c94fe8fcd0a8648750197d141cbe737527176a7db94a05ee02d54b429d44201) (cond (Nat.blt j 27) 0x1065e81b7443d463769730001d33060ec390186b074e88f08c08ed1e90183060dd28de9c1c7206be559d4c6582c1075cc0074c4183938428dcc0150c48123922d2384a747707394371cc601141927073a12a01a731fd1fe33d1b56f6062b4184fa818ed07888182307389ecc1a255a31f0180074b8183c101ea7065982fc1e2b23722b07af01cb90668819341ac073a400c840011be062bc2a10c601001833074ac8d08a08cc8073912901a750bc0618c1d3246a06df47e47e91c92bc1c7a077f9ffddfd1ec182f1b17af57f060a69f614e81082f01ce5775777001ce2137069cc5315430a04781dd0da81878127062b8c5508281071f01cba0688c19fd0e61e8b942109041968001e78071c83001d24060b08b48848b10e0b06980307ac86079dc1c7100b6203040074881dad0b3060e88ac7fc1938feb5329050b4c801e370ca53180418247be470001cff0609c182f2281fc22747618192d17243f067ac2c01837074991992bc58ddcc1eb616246f256881823060947895cde8c5d08079901c6200b940306506d02c1066c5d9878a086502c1063b036a08601001cfa060882ac18320748488c7dc8887a01de206f4610748c1afa76e46a7fe2f93c8068881a200719c1c3d3870ddf95b9fe95f418b6062c8dddd072c41868481c7f4c018c80810018267fc0748c5b5b07667d62e07abc1c27 0x109dd819600e71a8071cc0076b818a73b107bb81c6e068d40214c4c1067f1f8c35d4ca0143275da84a041c3f0fe4f2074cc4074b6a0f2c6c1642acca10428101806aa430fc0a90018aa066d00062a970018a24b90018a14e00018a043700187f4b700187e4aa001d7400fedb5040075cc9c000628c9c40061e53a00061e08f80076d0eb40077959e40077c80194c441001df0675001872075a81878061e57061b8de0707ad49cc99c9c92c4192c7315984e167e7b673c6ef7ab061c019fc071e48b402e505413fa5bd070a1fb41d740790e74bb073f1df4021504c1a84cb1b041cf400b9103041a72832910b043901c40061b01d64061c89b49849b12ac192644186872b4124bb728063a819223e17b0736061a889d6e1fa030053214041c72071e01cc18b900186a07588187041c98efdcd0f061989ac8fc9a92a41924729392e418e87ae061a08956d9f987a01d6d0688819ec07bd002e48441070c03bd4e1886811b50d7543805ac11cc1a7547e065d41c3e07ae01cfc431732060dc3fb5ce0173da82a045538421a041b41b10e084281438620a045069901ce7001c2e070c801d509815e47a11340085213041a61a82cb1b041ce300183d23d47c3f406cd41afb4e5065a41967062ec197b76a43e001d34060f08f48c48f11ec18f60e5061b01d3b3f34a47a806cd01afa7e04e4065a018ba)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1005072800101d23003073002079ec0176077b018fd1c1c72182060e41869535063a44fc02ed0722ec181c7152206b070d82c9ca41abc135071cc1cfd0752b306c074258e0a9c18ea2a6060bca9538419f806cb01f3d076841aee568435210a059801d70062de14b2c6c1a3d852a04008ba41b81be023e002b45c01ebe07ab018f74352e806d2e7067066842b018e37a60ab07c070fd307206ff5ec430618c1dea265ba863290419f4068881a7e52b07cd528c3b85f01be4072b44f03bd8d828c1cb5002ad106fedebc1e81f280aa2e606b2e506506d077983fb68e0163027f063889f818286370a73108041ca206fac1a79069ac1cc1ec1caa2a1932cac106ad81b2a1019fc942b10b041d660b406ccc5862cb1b0400073214056b41aac201d690028c1a01bef3f806fccaf818caf4198a91d072c019e9067dd8c81f2c47aa3d862a0528b61bad2c1001a7007bf41a6206a072072841c3277a738641a044fc1d64738621a04c95042815a60678dce190a81075ac1ca5665001a81ef82b66cad55065bc1e818b1774079501bff07b6f2789f1d076d87060c43fb6960162026f062c97f81cf5071dc1968429005310004294c420107cb81cb71ae0e10fa1f3071e419780a54fea5d843a041a7dd84eb2b040781901ef2074062acac152af381bf90756ec076c8036a148100dc856043714ca01 0x12eb063f018f40ed5318054f718a81001bc1c5c069bcad01b2d0853108041832069d8a8ca90006d07207b07507806b077681b003eea541062b81e310658018b0079841a7206ca8b4019620675ae324a96cb0b06a5b2c6c1626067881aa2067ea54f2c6c100dc95404ec46060b43061bcb8df9c19ae87a942a0400710744d4068b8afc18f0063a03b550e0154dc62a04006106b8c1d6a7e1066a4006106006c06d0e8963cb1b041a7d073f81a6906b941abd061d25872c2c106df819f01803259141737941cb0b040741aca0630676dfd81a61062841e32062941a6306bed6a10f43b614e01066b03060841b240758e5932c6c1067ac00656480819b2069c818612b50019019c032590c1964cb0b041be906dbe17718a813fe0024c19e901449a45f06207ec81d3f072dc1cb32ca182ac1af2068e81a625757f95250779d8872c2c1575064a402a151013bf067e0aac1ef3062d0187a84dc62a043b610e0101855d65a2c4d482819254201018730789258b2c6c1962cb0b041af706da5d900552204c851c19223fd075bc1cef06da01af6763019072b8206df41b7b197f04068e403d8063faea7d96c1077b8186b016351220fba9629041dec061a40501dff064c01b76568002071a40281f40241f40201f401c1f40181f401428401028400c1df80030779401cbd40201b6800706dfc0181be2) (cond (Nat.blt j 31) 0x42063b81e6a079c81a2d0698c1aef077a9e8c00b40e007f0b60b80ba06ac8bdcb9d7201c3e070a070ad066a0186b141fef067901d65073b81da906dea1b250e81063912c53a14b41b3776cfb9410904881ea02a18ca01002b02d13068fa172592815295f806cac1ab5078b818e006fac00aa0ba0b110e849068f01e7106cb01daf063b9ab0f001e02b42d42e02cc2a82d81aab2f02e0401f6c07a80507137d06d066f41b7312c0768818be5c1ae7fb6321905e881b41b302ec068b92a819a00a50800b70ae0b1361fba9649041e6d063a800a60a50730b40740b10b20ad079f028300a0c8c07da03f97a01abf068dfed908641076a419f436c7cfbc61419d0c5842c15c1917c019f5431065ec2802002c82a42b9bfba9619041e6806394006e06f0ac0b00a70a0b419f06cfad50b2c6c1076901b2106bfc37250e012e2067c10b01976101c2806388032a5001ba9f64b040079896fdb002a42842a82981f41e829c1a41a7c0639018e0063991079c418be0798503890a0941ae61781c18b70c1ba4068b00190404107689c641af95bd2bd065c419eb060d000a50a20a8176332701d5d065c01b2046b2bc0ed8528052c217710e81fb431090419a7001f81d01d42841e31078d65b2d0e81068941ab17dd94007207407d07f0a2201b2e062e01a7a06cc8aa81839953cb2b04184c0dc5318041a3e (cond (Nat.blt j 32) 0x4a1210e507bb43b05f018bc0c409fedff01a70062e8183c01d243dc48880f5284801eec17b07632180658f2cac106eac3a41bb1076060e650b2c2c106a90ae65932cac10054d50f60fb41dec89019084201073ccb889c44a9dcc18ab0030f006ec8008287a014303e03f10b81f3b009642404282811dd41afd942cb1b07ee5086410ad064bc1ee00080f50f00f20f8190a81f370a0950872c2c11b60a0fc1a77218d129bed08424100fb9450419f7064be17710a810ab0021d2b40085b000ed243c42d81da607ae01927008183c01e7142207cbc1ffd1af06be018390063211041e7806c1fa07ad81a3b064940082b41879002066d40082e400c2d80082825002ec2e43842e82a03a43801b7906b841801f7c24bc418a006b8ccd18988068cc1af333f068ac1874066c42d84070ac18fdfba9609042063858c81839741837002e02dc2e42fc2f83942981b771cbbc1ae1624781f7a06afc187e332181af133d068a41872066bc2d1984307df04073ad6e81aa1062b9088197d002f83902d82e038c2942ddd07de41b7606af86061f4cc4506bc0cf003fae5c107de803fa59c12ec073a01abe62106898186f066b16dc1a220b1068b81e7b5f800dca54041ac19fb3fe06f070060d018bc002e82c82d1907dd41b7206ae82061e4cb4ba81abc5ff069e01deb301bec0af47c066a800b10b2601ab3 0x40083201a71003381d6800312726900206ae006c4a5a7049c6284c81a8b12f1ad501d3106efc307d881be5fb9420904bb41d2206a801ab87a6064b8186c2f9079063b19cc1bac019241a03d04b48186ad2074bc182a0758c1d7d069a4aa19c8186b06ee418eb0041280dc75180400c1941bb200206ebc0111067fb92109040081981e63004b4194e12a484944a0180196307bd040f3142201bed06ec58ccd66a069dcbc1df40064129344b04843e849c196600ed87404196107bc803258941921cb0b041ba70ed7518041aa823806ae1d772528101e123))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1387 : CC8.value h 1387 = h 5 6 11 := CC8.value_turn h 5 6 11
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1387]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(1387,false)],[(1385,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e002a1d4c10045800d7003600099004c82f00261d541002062004bc2e40261d4c1004a803ad9541004a003ad94c10049802e9948100494032594010048c48802e594010048402a59501003f802e19481003f002e19401003ec02619581003e402619441001ec035d9501001e4031d9501001dc3c802dd9481001d43c002dd9401001cc029d9501001c4025d9501003c4032e5181001c802a61081001cc0261d1c1003a0032d91810000001bc100b96450400e200875470400e000875450400be00875430400b900b65450400b700b65430400b600965460400b400965440400b200965420405001d9518101700a9832040600261cdc10160098735040500261ccc101700876350400a600875350400a100b653504007f00b6533040000002f0401d94d8100284032e49010000000fc100a9822040000001f040261c8c1001d8032d890100000003c1008762504006d00b652504006b00b652304006a0096524040068009652204006b00b432504006900b432104006700943250400650084321040063007432304006100743210407c0190c94101d00643230406c0150c94101900543230405c0150c84101200875150403402d944c101100432170403c010c854100d00432130402c010c8141009004320304000000cf0400002fc10000002bc1000009f040000008f0400001fc1 0x10a965480401610d8654804013f0a865480401f10d765480401ef0a7654804026f0cb98380401f00ca983804026b0cb97380400fc0cb87380402610d9653804023f0c9653804023d0a9653804012b0c8653804023f0cb94380400f80cb74380402380cb643804023309654380401b507654380402350cb97280400e60cb872804022b0d965280402290c965280402270a965280400f50c865280400f30a865280402240cb64280401a307654280401a107653280400b40cb87180401f90d965180401f70c965180401f50a965180400b40cb74180401750765418040173076531804017107652180401eb0a9650804016d076540804016b076530804016907652080403803fb714100c00fedc10402803b72dc100800edcb50401803b72cc100400edca5040000005f0403b724c1006e80372e501006e00372e401006d8032ea5c1006d0032ea541006c8032ea401004cc036a6101004c4036a6081004bc036a6001004b4032a6101004ac02ea6081004a402ea6001004a803e61cc1005fc03f2d881005f403b2d881005ec03b2d801005e40372d901005dc032e99c1005d4032e9941002bc03ee5941002b403ae5941002ac02ea59c101700fb865040545ac032e194101500d98610404c0326184101100a986104006e16300cb7650404402a5d841003b40321d84101800ba9570403002a5d541) (cond (Nat.blt j 3) 0x403b0fe432190403aefb432190403aceb432190403aacb432190403a8ba432190403a6b9432190403a498432190403a2b6432190403a0f54321904037ee54321904037cb54321904037aa5432190401befedcb090401bcedcba090401baedc960904036cfeb65090401b6edcb4090402f5b987409040366fb65409040364eb65409040362fb65309040360eb653090401aaedcb20904033cfb6520904033aeb65209040278b964209040336b65420904033afb43209040338eb43209040336ea43209040334b943209040332f543209040330e543209040174edcb109040172edc9109040324fb65109040322eb6510904016cedc410904023eb9641090402fcb6541090402fab653109040238b9621090402f6b6521090402faf4321090402f8e4321090402f6b4321090402f4a4321090402f294321090402f064321090402ee54321090402ed0fcb9880402eb0ecb9880402e90dcb98804026a0fea9880402680eda9880402660eca9880402640dca9880402620dba9880402600cba9880402bb0dcb9780402b60fecb680402b40fdcb680402af0ed96580402ad0dc96580402ab0da96580402a90ca96580401770ed86580401750dc86580401730da86580402a70cb98480402280ca98480402a30cb97480401340cb874804027c0dcb6480402770d965480402750c96548040273 (cond (Nat.blt j 4) 0x7fad94e4100cabb72d0e4100ca3fb72ca4100c9bb72e8a4100c93b7258a41011a118ee61d8a4100c83b72d4a4100e9eea5d4a41012cd0f6e61d4a4100bebb7194a41012b3fad94a41012abb6d94a4100bd3b72d0a41010cee61d0a4100f93ae590a4100dd2e6150a410128d0b661d50a41011fbed950a41011f3ad950a4100b9bb72cca4101096e61cca4100dd7ae54ca4100d9ae614ca41011d4ffe61d4ca41011c3ed94ca41011bbad94ca41011cbfad0ca41011c3f2d0ca41011bbb2d0ca41011b3fa90ca41011abb650ca41011a3ee50ca410119bae50ca41011932a50ca410118aea50ca4101182e610ca41010fae5d0ca41010f0f8e61d0ca41010ebed90ca41010e3ad90ca41010d8dc2e590ca41010d3f950ca41010cbed50ca41010c3ad50ca41010bbe950ca41010b3a950ca41010aae950ca41010a0c86e550ca4101099082d950ca41009abfb72c641009a3b72e86410099bb72d464100bb6ea5d464100fdbfad9464100983fb710641008fbb72d0641008f3b725064100e80dee61d9064100afae615064100fabed95064100fa3ad950641008cbb72cc64100adae614c64100f8bed94c64100f83ad94c641008abb72c864100ab2e618864100ae7ae54864100aaae614864100edbed94864100ed3ad94864100bcae590864100ec2d950864100cee61cc864100eb2d94c8641 0x1654b21b0404f3953b21b0405f2653b21b0405f065ba41a0405ee65ba21a0405ec65b421a0405f0432961b0404ba852941b0405e9573875921b0404b6853921b0405e356f879651a0405e1749651a0405bf739651a0405bd729651a040567879631a040565879621a040563879421a0405b7758421a0405b8432761b0405b6432751b040533437651a040531327651a0405b0432651b0405a8654ba0b0405a6652ba0b0405a4651ba0b040534876b40b0405a0653b40b04047d952b40b04057c652b40b04057a651b40b040578654b20b040576653b20b040574652b20b040572651b20b040570654b10b04056e653b10b04056c652b10b040570432b10b04056865b210a0405694f3875960b04056a432620b040568432520b040566432510b040564321410b0403a8fedcba90403a6fedca990403a4fedc9690403a2edca9690403a0edca76904037efedcb5904037cedcba5904042337aedc9759040421fba97590403ffeba975904052beda87590405294b3eb98759040370fedcb4904036eedcba4904036cfedc64904036aedca649040368edc96490404ac4a7b987649040364edcb549040362edca5490403e9ec975490403e7eb975490403e5ba975490404f147bb9875490404ecfeb65490404eaedb6549040334edcba39040332edcb5390403b9ba975390404e546fb9875390404e0))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1b65e43b04072e87cb63a04072b875ba3b0406b3987b43b04072465ba43a040725875a43b0406b26ad876943b0407216ab875943b0406fd6a9879653a0406fb849653a0406f9749653a0406a3879643a0406a1879543a0406f5758643a04053cdcaeb2b04053adc9eb2b0406ecb65ea2b040536dcbe42b0406e8b65e42b040678876cb2b0406e7875cb2b0406e8b43cb2b0406e6a43cb2b0406e4943cb2b0406e2843cb2b0406e0643cb2b0406bf65cb92a040668876ba2b0406b7875ba2b0405f2964ba2b0406b0654ba2b0406ae653ba2b0406b2943ba2b0406b0743ba2b0406ae643ba2b040633987b42b040636876b42b0406a5875b42b0406a0654b42b04057d953b42b04067c653b42b0406a0643b42b04067865ba42a04067665ba32a040677621875962b0405ff874962b040562854962b0405fb873962b040672843962b040670743962b04066b5f5875942b0405f3873942b040536853942b0406635ef879652a040661849652a04063f749652a04063d839652a04063b739652a04063963e439652a0405e3879642a0405e1879632a0405b7638437652a040636437532a040634432cb1b04062c654ba1b04062a652ba1b04062e432ba1b04062c432b51b0405b1987b41b040625875b41b0404ff953b41b0405fe653b41b0404fb952b41b0405fa652b41b0405f8652b31b0405f6 0x721fadac101fb2a1fadac101fa9f9661fadac101a8b727a9ac101ca365fa9ac101c9ae5fa9ac1001834a9ecb6a040060cb63b2da81001830d7ecb6a040060ba9fb2da8100182c7ba87ecb6a0407b8a87db6b0407b67b1987db6b0400609aa772da81001824a8dcb6a04006089bba6372da81001820a7dcb6a0407fe6ee97dcb6a0407fc7aa87dcb6a0407fa6eaa97cb6b0407f87a6a87cb6b0407f67a477f987cb6b0407a287cba6a0407a077b987ba6b0407eceb6fb5b0407eaeb6fa5b0407eb87feb5a0407e987fc65a040630dcaeb5b0406b7b97ea5b0407e1dae965a0407e187dc95a0407bf87da95a0407bd87dc65a0407bb87da65a0407b7a7d965a0407b57b787d965a0407b587cba5a0407b387ca95a0407b187ca65a0407ada9c965a0407aba8c965a0407a9a7c965a0407a77a987c965a040729a7c765a0407a37a587a965a0407a0b65fe4b0405eaedcfb4b04077cb65fb4b0405e6dcaeb4b0405e4dc9eb4b0405e2dc6eb4b040774b65eb4b0405bedcbea4b040770b65ea4b04076eb65e64b0405b8dcbe54b04076d875d94b0406fa876cb4b04063b975cb4b040767875cb4b0406f4876ba4b040763875ba4b040761875a94b04073f6e9875964b04073b6e7879654a040637b95f43b040736b65f43b040734b65ea3b04057edcbe43b040670b96e43b04062db95e43b04072c) (cond (Nat.blt j 8) 0x10c9732804325cc601525061b19060c42fd7854f52a5794c5d5028106e327541a041d5082016e66e40f83108041b3ad908241424839641a04ba5ae43e1c86013e8729641a0485d502810fdca38068f25ca810a321080401267f60618402e551c14f72050feb988050a1b199b829d50e010ab06b16d0fdca780407a64b36c7d4fddbadad54fd29479c01d4c901658818003fdf853c418387740fdc98805dc403ee604142100fba850431d50e0100feba605fe18b110a20a61660fdc728043f71ce010fdc878040321c88100c8732041fc9851bc784032195010c854380518c1d5086011aa5bad2c10c964380432590a01565b642109044014e7ad08424107321080403fa42c10f81ad19f94a11b86c01d4842010753218057a0017d0f87438045f9ffd3c12981d5042011e1eb64109043e1cc601739641a0406feedcfebb0406fcedcfbab0406faedcfb9b040062cfb7f2e68101bdb72bae6c10018afdaecb9a040062b72b72e68101bc3b73ee2c1002c7b7f26281002bfabf2628101ce36bb2e281002af6bb2628101b9b73ae62810018226e4dcea98a0406e2edcfb6b040768c97fb6b040060921ff71a8100182287feb6a040061c8182087fcb6a0406b8dcaeb6b0406b6dc9eb6b0406b4dc8eb6b0406b2dc7eb6b040738d97eb6b040736c97eb6b040734a97eb6b0407f0d87eb6b0407ee (cond (Nat.blt j 9) 0x44f81a0f062982fddc05e01a52c8ac928101e66fe15df96916a023f03746ac06346e01da4597ba54a06a5ed52c147b6f501d90db9ef89b818f16665e252e0f40f50f70a57660ca97380429c20c842010adea5210907ad4842410c97218065ee94a81a97b52b065e950a81edba54905ba401ae061e02c5d885a9b4a42a47a47b27ba4720c9743805bbc21cc420107a70014c404167b3ccecd8d20873218041977065ccfc8010c40417670e600eb64507ad0c424115da418e26354a1321540b04507c19daaa5ed0ec15db84032e9541019ad9a5ab421c842010780ca9728065e990e81a97e54b07a9bd52c16b0008cd8d4019485c100532030421cc8201739642a04019084c10a74ee73a230431520b0421d0c601005d4e0f7060fc5fc3d41e10e4192a64cd419345674b962d5b34f96f56f377926f1314af6eb00ea65704bc92290c1ba032a5d2012f9084310804fea5310907ad4c42417a5ee94e81a97b53b065ce94ac1edba52905a980261343f72a2012c5a0a0a87318046005a01acb73c6e86e6220064a43c0037259414a10a200f8744053a8b90c988f12a97f96902910dd48281317520a050dd486810f8430804290c4201239a4c653a05ad03f7292013fb014c046420001d50c814f8061c406e9090fd0ed8004e81820009753505c3fd0c973080401d4c08100c973205f0628403e1cd01 0x11b87e427c3745b256876c38ef0ed2ea5886411d4d908681054210806ea590a4157e13d0754308050d88428102ea50864100942150402a591410096412040190844101db418720ca8738043721ce011b917bdcfea8a07aa7edac1007f818e01211850628c699df09a819375f01281781761a852212b0fc12412c268063f18915b83f46a84e84b45983f71c60112676700c8712044a0fa95dbfad0424112b12c12d67112e131007e83f52f9cf1a817d95814b148088888018223ba7bc5e00c1b97901b41810b80063a42c85ec294909f95ebdde58dd5f4afc19340f5403e84c84c5be401f80fb4bc06c4b400ca963043bc2b93b47d4025d90412ac0a8743804ab4192e6a35ff56b5b51310e62f11320e80a8732804c9d906813af0a87218043a03a43ac3b001f1063842a87ec5cc3d12d5cccb0659019625756232b74fd066c819b000e543205f9032d50a01409c43ac7183c01d4c8201127075310805abdab419b66edeb6310904ae84900190c4414bb6297277b537b0674e106a06b0e1013e8af839d5f00062bc2c42d801d4c8810079c3a92ac1cdb0a0169062c47c5ca5ded9ac68d2f54851cc1d09f4d95a30196c67f6250075200043f8325c8201eb6210905ce5886813475af00ea5430403a951417a300eb547054d83bc3d7a9084241a97b42b04ce1be92b801ce0d4cd695df401bc075)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41a4186c06e63243e37487ba43a04187b0fc12000a901974066fc6819d819bd06a0696f66fa37854de9ba0e81ba830b71bc0819252a87b467a57446c372061b9d9819c02a3065cc19287ed5019bc6750686f937f4dfc419be17f6f53776e70075326046e8de1ba02d5ee88a032990e0106755ef41928ba9640906ea590641543fb21e010dc8728050b51d419cac86eb4b046b0ca190281528641a05eb03720ca010dc85280723ad0e81c8ea65a05b83a9bed2c1017e81eaa5ad0ec1326410a050c001eb1e91a133d5f7009c01960066ac5b198956e20ca943804d8c1a3a7a75403b2a5017ae062881c4b00dcba405ea4198fdc694306d0c87328041a87d82957b818240018f27a31f11fb2b72ad2af1f3ba95219054ba6541904b0dc952804fe039dca55068147dc95eb4b06996d06c166506b2f31a101fd0197d1f4063a418e500ecba10499c03fae9417721ba6386e45320624282f42ae17e1321ea641ba0b04021cc9010dc9728042f84d51d725ba92c1460fea410904023c7741e27a67e80fec988047addec186f785c4b0a630fc56ec1bca7a100dc984043725ce0119fa42b9946d27d101d88420118ed85c2e99486413ff23b23976762d015c8dc8d89d995b99a88e2996c86c1016b8ca8f80ee1d90de3b258864156b76f2c61c85a532f24a0000c840810532108056c0190599de8186f 0x5085942c1eb6f54b0418f1012f818e82a62ac0e60d97438065f29528116432a6e4001833064d4196a4ab0ca8728057901967062992c018e4063a019203b0068d5880019509c127f2a32a106ac8259086010ca642805707b3f3004210304029950417eb5f1387952b4360c86010e83218042ec4f40361cd0100e873404bacaed7acc1e810182d3315b7ba52109048ca5f294a8114727d00bb89f82d3fb2e82415a3521ba0b043fb6620197cb52a049e0365c8601004fc361cca017e97eb2e10858818bd3b5296dcba40530ba6540905d9cb9c02e40617fc26a060b82a81dc9d1b07806080196b0650b9006540304019508c10c18ac0ca6528049a560a96674791018b73b713c13800b80182a0bb6763b40659dfe0998299ef13068c46726b63210905f847801b6996d0ec10075212051ecc84321c86010018250b66713ad3af0b00658802a590c17f2260064fdfe818ee0bd1f3076321806ea58ca41ba65329050b58e4beda0b5067060943721c6014ee19b1e60864218054e190a817e6fb421090437214e0179d0079bfad082410a3316420a0438c00619818623a40ca6538048df25bad2c10aca65b42b057d4780ce46e80065e819e51a6064ac1a0ab81a5ee9cb17895e93d0fc0fb0df854240c78cfb8183e3a006d060ebfa90864133b1b80048deb00194c901375008d8187043622e) (cond (Nat.blt j 13) 0x588cabc18a96330018a24fc747ac18f85221b7063813f821084201459c43a003fb2941064e0bd03b818a22f00aa06a8df811981c81d019342f242073c1605240649055b05a0387c42907a8192e12c3640c18a62c798f8bfad0c24101cf98e14ca5ee90e811c18293e70020679c336a061d003fb367183f4484ef4a845ac0069f4fe819e5078fecba1907fb2e924136652852c564061c89f88c849848863e223897cb43a0448c03f6061f0d8802ea51c10f77af27b22fba6410904365cca0123397ca43a043f80061cc1975066a93ac18989419a84f50ed4fb063f4fcdecdee5edd558e33514187733dba9f54b049f01c032e02e807a786886806e93c95c0786e99442415eb01cd1a5a0063d804f73ef28cc4196d13a4418f97b37b57af061bc19710669939de6210669018f3066e17b5cb772ffaac1068881b1d0ae86c114365d0a012f2fea6519046d95ec2e990e01017cdecc5dc5e13a418f51b85675e357f001868065a8197f4e05d7e8197d061e819e55ee4f00ca74380550648c18f13e7060e491ba0d8743804694ca13985e075e47245f0064543ba1b0432bb453845ccca5421090404eb0639c19317b1333fa5210905d2e94a8120928b063ec04e8008743404183117e4bf062d4321d0e01064d0186236600ba977057adbcc99db2019ed7abfeb5209069d2d4ac1087421807d5084241 (cond (Nat.blt j 14) 0x1157ed58d93553298a812837150e011e1dcfea5a04010614cdc75eb244b21532cac1012e5e063cc192573553f33300a9625046b06c6ea4842414d79ea5bacac14ba127d8ea95a0615328ac10d854380402a52e3006420304b9aea5882412e85360119c029951415970fa2a12364a6ba64209048d88dc06f4334066881970064a9198a06dbc5e1500a652507ee994a410f62ee4a24a60e20874308048d90d484281234ba62109047f96f479c5d765bacac1feb2109040063881a2d062f976ec0678018f0068ed81c19f158cb018fa3386e66b43204cafc6065e8196843e0ca6548045bcc0ef0054213058d11e91f028c8aeea5d0a413c29c365cc60126023f2310018bd6af4818b96e7327066ec18eb068d93da9eb6b0419eb40cc8be8d2b9068ec4d019b61a3436064b01ab9772103d0f91c885f84900261cc4147d53b2eea550a412b42ad2b1001a3606ae002e951c16bc7760688db8859ae9950a410f1ba6520904390ac801d484012a8feb4219047f8192c46eba42109042bcfbc7f8bfe5f290a81ba97329044f406b476e067ed6d81e2a5ed92c11bb7e97ef46f064d45ccedc4f4aacc9d486810ab0053692ff0a76272b3062b58dc0062a019aa062e81a250629818e4063f019bf52052652207763a066f41847bc6ec6599d8bdb69fadac10ec0af1bfa9952410c036a5c0136532b0a3 0x419f05b816800542100765bad2c11aa7ac33b1694fc13f5be2707282692fd13e001b6472b06d801aa617c06bc50a41a61064d419330629dcf5bd5aedbfd9bc4ec2068ac19ed5b50c19eb1a97b14b71a12fc13e1385bd1ed001b3456a4f806d8d5995f85f4cf55a019b64fad96ea4b0419b32654b533200193a068f0196c06adc1938065d82cc1ba776806a9c28c2d01a6d0b2401aa31e006bb9098784193237a7f806291ce9bc9ae17a99b95f04e0a068b019f606790197e4ba0054201041be2065e421d0820156453e06edd3e0ce1886e82c10c19ad07e974ba2b04aec488ab4af004f3973ba2b0419724f62a72a627163023a620d96ea2b07fa884241012bc1b325bf53b563007541404a2e93273294f40a0330642ba0b07fa90824137e1f612e421ba0b044b91d49f65f2d0a811bc00192b068b4193d0a4739074068f8de52a41967009864104192e069e41b4a808f01941b2b14186806ef45c93b832190e01060cee990864137a0075424049dc7bd0cc6e44a0c9c007f7344a4064981a28064e01bc1a39064a81a7506927c2380617e02f406bb0de81d50c6011e30075434041b251a0068887bcdc81a71325705810c00329950176d1e900dc8700432950e01ba9fb6b05399390ca81ba1b6431090590ec86c10fed878047e5fe520682cbec01cc85017801cc4081a54eb2b04321c4201))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x465632685f93a715fd43e045e55651e32395ff6252ba0cbb84ccbd8bacc95042812ee2746a422a01894adddbccf407f206bcc1a6227f1af1ac4b06641f01f900d066d41a8998980190842012635f43a2066881aa406006ad4188eb0680182053e347b01af1066801ba97701a71210613e4066e01a7c1b173e06e9d388197657ad2c1068c419fb4a7233062942952b499d7d4dfc18b9062be1b290e8127b0d953280470d853280617290e811ee1ec66fd86eb4b06ea5042410d86328047c400ab3ea56d0ec11ec062a80066a5e065d41b7e76517c0f658ee41831323065dc1a79541aaa1a673323a6c7cc197b06b988d17a96ba4b05fd05f4e814c85d13064e914b6641a3847c13107a101c211a90d871080528401d4408112401fc54bcc067b54b41ae208193d3741a31a51c69040c52c622e67726f206b407f052e2c19ec06eac1ae11e817d303658c60117b37214021d5041d85eb4b047088a99cc9ac41a9003808bc55e41a500c98d92ea5082410be1a25e21e01a3d8ea65a0617290a810d85218040067881ba106ef56986f8da43658ca01171001ab57b41bc088b86c85e54917b19981b7f17017e3675a4011c468dddc2d92eccf00065901a66065d8beda9649041a76065841b6a7311680e2fea964904e9060659beea5924136b13f1ab0065413046a45981aaf06af42e82e05bdbf01a2e (cond (Nat.blt j 17) 0x56d7aea5924156006f8c1820061a8ee569bf90842410c87318053e93b372bedac10095819be06bac8e81abc2a9dcfebaa05db4bbcccc19efba9eb6b041c2f63e63863c0ca9528048d7aea55241ba9e54b042061cc192f57f2f82fc066841a77567001a74538e542109045f80381aef066e819ae37b06bfc1afd06ad019207b67a876e76006c8c1b6a2a11692c606ab01aa463e62e0052101041a390698dbac3069841a2b6b36351e2081a3f5350669c5dcbd004fe1b5060a07e004ab43b2e712efea6509045c81a6e53217917a17b2fd1a4001afe5f35f557ffea6529041fd0e0028c84c100a4213059e81a24067b1a99aa1aa81a6e069d95814996f8ebc1d9086015b97e356b2f92ea001ae50669019b006aa89dc4fc437106be5df9eb0186a0d8f17c0eb16c81a2456a7f8532265fea321904006b8c19a2066b81aa827513d06bcc1b3e08dbc1af77620679819fe622628624068e0bc4af44a14904f0187c4f41253ae432236068d99d1aa00066a41aab066ec1b260669c19fd07006ec01ba106777706af048c6b84844a130c1ae2066b419a10619dea5d85c9d8dd6c469c8942ba1b057e8ea18e01a3862062606e068d8bbcaedff1488eb0d808d04d19c84a9a981a34011066e41b819a506eb9dd46b0498198fa419a706aa41b2412106506ae83fc6d9d8c9a819fb06bd87c49901825068 0x43aa1ce0147647228b4f64e8067a8180c34c98f47c236482e14001be506d0704ff06e9119c02a5cc810dca7380559d294b952b4b8c025d4dc10dc953804037260810ea97380436a5ce011794e82fa0eda7380419e10fea7380594b2c6c1952cb1b069fb19681a7dc65a0403fb194146dfe64209048983fb68e01d95e64b068f654a8101a4ec070ec1c2506d95fc818f6061881b2030b80bbcacbad908641287063f41aa1069fc61035a13bb336839642a041a7411ed96017693a42a5cca012e37be1437260e012af6717e53ff3b706494cc99f405c1c3500753120418f7069ec32e02f2a508641219b9388ff0bc4192267c015e5088ffd08004e2413060e0ad81ca97e806cec03fb2d412a706bd4b914fc1bfa0a9731804de0cd590d87318054bd2f4010c40c12ae33852a4b80feca8804fe801cc8541eca9649049f0ce8ec440648d4b772ff92c1dc9fb6b045e49ec0069f2e5f90ec1c97e43b0773fae68127700406cec0112bc00c1af500206be00068f019fa067a0181306bd49901ae62b33003aea54177730432f62d08f9c18ed0639d9a58fd994d26132e2fa38f064a49a41a71062e4045e067981af326206b90ac4a77633c067e036362f82c9070cc19662eb2ec081a705663391a83383230019f741d067941af226106b8cac09eba962905dd0bd891c1c312e92ea06ccfae994a41)) (cond (Nat.blt j 19) 0x405744bfb2d0a4112a339ec964290400e20bf0a606fd92e41b210738019630aa0740643aa07543b481933301b7906c9d785fedb9d4d884281063c81c01c4606ffd3e13e8ce0dc14813b93993881e81ec40a764380419730619d7e401908401069f0c01b8d58d4d419a1062dd94f2cac10c05b75b536b4694e3061bc056a06ac0cc8032590c1964cb2b057d13e14d90828146532d0760a75e32b8002d02dd5981b81bc1fcdc079d4d94a32a590a41a96cb4b053b03ec1832ecb42190419eb0658c1a81f49e506b37334f147ba8d973a05ce9be0eb527a8327510a05ee40070982c42b95801caf4d0a81d41be54a80630640690fa9738041e019019314230a97438057d10f01c625a85ac4e64ea0780643264ee50196673a068d101bf52e068065ca5d32cac1074210804197e42d1d1974cb1b059532c6c158c9d042810683a4252d5ccb2c6c116a371ce81017b01c6f06880192a4dee9ee2a7fb5a810feda88041acc9d50281ed65419042a0c8201a8d653a04007d071f82a5cc2013f8441c2006b915f82a550e017b1365532c6c14a2067d96522001bf107907c52b06006ec11cce3c18fd5e14295754b32f34bb2f1411065481c2f0640719119c01d504813fa00421000401084081007421504dc908419e3007542605d6bc839542a050f590ac42c1642b41b07ed9086414a0115c836a1ce01 (cond (Nat.blt j 20) 0x4caeea1d0a41528072973b10b041ca5ced0ac1b973209042c96cc184360c8201068b82abfb2c42410f80e783a952a05f001cb913a0fe071b94c43b419bb67f4e7073b500e95e712d06cbc96f2a7edac10748402d904c13cef41d360748938c19e7142d0d2790095430041aaa943b20b04f3f8069e41a254f2cac16000c1a63066dc18f953f065061157edbec03195141001cfa067a7ed9042414fc017dc37190e010a5641cb0b053e400e8067e03ad4e005bb12c0f00718148c2fc19ad6714b9072ff29fadac10ba5b80fe0d7543804e80ee41aff06947d073c82989ac8e8369d0e01500369cc810da73080436a50e0176d43d61ce59028164b210a0419e76e1a74cb2b06a532cac14e9076739420a0419ec067c82b7b27edac1739542a041a78d7ec95a06a572d2c10b90da95280400fb06fada0bf065f0196c381c3f070ece972a590641065066fca9649046844fc395cc93805973b41b05dfc1ae50edb97805cf81874062b8ecc369cca015712370720019a406ad15f95d818a8061f03b61ce0100d8732042892f835d90e0157fecb41090559bb7f2a2810fed73804057d36437d5334a006b8c1cec06e941b335ed0609cea81f4ed850a70fda738053cb6bfb2281fec9649040064ec206ec41aa756f061c4b01bb81ceb43b2d4ca41118951d69f72d681066a8b3c2944b773fada815f11fe 0x49bc182fa93b41b0418b406cb95d0e36a57106c1060ccca5442817f24e1001d291a91aa068ad0bc3a41d74535075c8eec1cc1a39181b2300b41030650ec42c1062e55cc28c1833069ac29cd069e54a04d12fcdc52f99b418bf0aca9cb43a04ca5502811801a50e40097313041da216f06896a4f2c6c1953cb1b0436a4ca0106b0da9538041ec292a532c6c1739541a04182906c8c1a61329410a041f12cc2508420107e069b4017b62867a0ba0818f80e756906a068063005e989d9e41b39623065ac29cd8d5842adf841881a65018a04f4fbd0a16f84bd4ac1b6e0b8075dc19fa075841fdaf959d498ff81d2c068281cfa070c01bf406ef99e02a590e010fb062c50d049c1a7d00b64330590ec42c143e4ff0d7ecc068e41aef7330ba53d081a8033a0c012d0a85790a9075004bc312c0a75780a8fec954904007490ac84bc4c82b04d0ae06e005ff170067c5ad53f4f98ffc4982bc4d138c1d38072c0c00dca80076a3adac15ef5fb1274290fa8738050a42a1cc201a7dc95a06a3fada817b14a106600b6423041981a2c726874cb2b054bc2f01a392a04e806a0f406b86a5b2c6c16c48dcca586c132b1274ef1ad1290058c595aa94344a41c7953c0f8067993c81cf86dc073c01b3a0a4074ed2e03d17c84e03b2a0e010652c1b3106c8d7b4372ea201064d0b941c0361cc201070320))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1065d019bc1637341818625b55b9007d8032a5941074e40329d84162f2ba4ad62b077901dbc67d6e11a31706a1065c41b23066e4a160731954cb0b065532cac14fc5b04f8421cb0b056cd4a11a0ab4fb803ed91416f3ed9fb6b065f710a810ed973804006b85dc41b291b04f6007ad291888193600dca84051e56076c895b74ee1bb5fd469673079886f81aef1bc43a06dbd3e10cc18af11ca54c6810053103041b65063bc2c01aff1340ec56d0692f81647250b50079d2817f9aa99c257190e8109aacbd8588196306bd44c82e55ac01e51e40e9235fcb43190401e35ba47c1286e21763806711e2076f801d8c481076fc6b04806941a6206ed90dd1c01a4c6e066eca9631904e1b30c2dc19856a31750ee0096530043c41a7e0e20e0006f86f41cf25b566b29af5b062841dbc1a9066fc19717216fb46106df46a81a6d06bd4193b7f7060fd2063944e9694bb818657de06096a56d06c14f34c01ba1bc1a0073c16cc766921aeca1af0fb076e81a3d52f0b30759c1884e0bb0606ea5994372e9e01079973b21b04cf03a0e8c1e83b128a9ced0ac112d62e0f606aabfb2c86410ba0a40bc6401b61b700a873205ad45e81cea5ad66300dca8205b1312e50769c032a55c1ca9eb6b046983c90061d81db117e071e8a73a641a056801d90420136c0fd138ca54209041a3ffecb409040372d141 0x49d81e3e06bddeecce41a7b076a99b41adc8c1a4182133f07f33a5393604fb12106fbc1b670043211041a780769cea85b17a079c1e3006916d35ab19a29f259281a8c964a05da819018c1a7236767acaeb98a041841c6f0feca78041c700da843807b23edac13e10e442c1d7ec85a05406fa05fd8c90e084281a82c91b05cf6a0a8101fd81e01c3e0d8b93bc187c962cb1b040070f01d7b0d55c1a66061e1400c962504026500dc95404cd41c39075e18ed96f10718c3b6a1e010fda83806a1b2cac120032a1541a54cb2b0436950e0100da654047dafeb6a07153acac136400a0da853804186a538621a041be1036bb25681dafec5a044d806e34aaa8dc95a076bae62810a85438043fb69e0132406cfd0ba4872c2c1063b00075881aaf06c57566506d18022d6bc068c81d616240dca83805ae41aad7715e1076e599d6e403729c017246621f40e15ae686b9ee01dac00a87300420bb01ae08a46e002a1cd0107356f4e406aa55ed38ddb56d41dbb077c01bfd47e1f14b72d79801950941068b01a2a06dc81bb266c0b46ac0bd150839521a046062c772c8424152a572cac11a700c5d082815a00bb064ac1b6501d997b16920e550681641b20b04e06d88076307798ee17801ba31e457d0a832180401fb067d41b33a96b42b05fe9886d02c1063f60e5886815650a831080401f70779c1dbf) (cond (Nat.blt j 24) 0x1069e01aa4072e9db81cee2b05a80a7531804ad41e77008743605da0182a06d90e98eb32d0c42415ebfb4310904186c22d4e5064072e1f814d9d6ba0b207f6e0762072f01941980078fcb801df46b730186507b88a07ae01ee707aa99ac1b61076941a690708c1ba306a941877069dc032d490100b92030419e900b52130402e484c1065adce419774a14db8c1cb907889bdcf1c183f0a75308055fa0c6482c10d4f5a8650ac86c1063c802b8078dc1eba00b95370402e50c41060e5989ab4372a1e0110290299e802accfc03fad1412bb07cb99c99f29d72d2c1062e01aac001d775640da87180436a0c601065bea32d0e8106aa0a9419642b600ab98e81a7106b8c7e8ce01d3b066f429d4420177807e07c072b2a1b2d2c1086431804183a0d5b80069a41a3d060955b4db50c6c82c101cdcaa01ea0075d81c67071f41a3b068bc1ab10608d9998a07a41ee400b42130402d080c172b6694aa4fbfecb209045fcb2109072d0842411ef96dcb4a041c79071d59ed9dc1cc0071801a281e2726069b01d6f071d99993e6e60c864106df41b7906d9436a0ca01c96fb4b05bfda8c2a190e0106e86dcb4a059ec3b618a01001b41825001afa079841ee106df81aea7be06c4fe6370d8ec1bbc63e070e01aa2009e01af97bd4fd079801a7d076b19bc1b5c941ac1823643b20b04206ee80273272 (cond (Nat.blt j 25) 0x4ca01f2f301beb06d0678c1c6b062b49076d41a3707c066dc1ea90a9531804182607bd41ba807e07ca402e14dc106bac1deb06af5e8d3ac1b77061ec18790676fd07dd819274f407206cd41affed96429041e17a01ddfc20c6c82c10750f50f300706f981cb200b321304187100cb3240403202ff07cbc406f8c02d884c1077916c418b65a926b06d881af82f5062884941924096210805b98c941f78001e6e2fc2fd074981cbc06ac1106df8e062881b26061e01f39341bba10900d8654041e383f736606bec1bf16ba3f86e107a0d964280499c0079ac5072e4a06edc02194d8128187e06ee8d06de81cf07f86f20b777a00a86540402a18d010e706bd81fc18a207001e947061ec6066941cb5061c41aff077901ceb073fc4fce56b6bb06fec1bf1062853e802f22f32f518187a1419a4072d0187006bf9df81cfe7740eda9780437673bfedfcbaa041b2a07023f6b8061f81bf800bc83061dc2066841cb1061b41afb073eca06cadadc8f81bf7061f40072c02061b0506dc81a0c01dfc4072bc1aaf076f8ae5de52b8b84aec62660ec86c10d831080402ea776072e81cfc060d1db11bc36a5d20106cd4076e7741f800ed984047e01ca9069f41db806dac4a4787b2c84241066079d1cf9af87ec02e5771072d41c6f074b4186d7672b92a0b9731090402e6775076d037261201072901b2c 0x5ab018fb0097433041a7c06882a532cec1749531a0436a506010874108050654c28100da0da8dac1bc186a3c1b6406ad9fe0372a120107c8c1b2f1b62e607da01c2d072b58b59b819f9067dc18f16a81ea5ad4ac1eda9629041b3507d3201e9063c41a2b26ca95b21b041a761ea067c81db8062b8746ca9cb54a050e54428126000d901eb83612c18a90680729c1863202fdb901b2906abdfc46c0b801f730709c1981e295f60097623058c10dd88681075fcbe8ad11c81b67076cc18a9543b21b04fc419a4eb97429065d2d4ac106cd01b2c33a97cb54a056d4033c101f6c06107081f078897bc18f416300b642104032d0901793cccc4d880079f0ce9fa4ce4cdc032dc901741c7c00b7203042a5c820107d981bfa6402d880c1077ed7a018ed06bec1f2407c801aed06afc1e002d480c1281d74241df0075e81d78005320104a801ab966a06cb4ca8bf4025cc841139a93b42b04192f13a54ce419e711eb4ab8edcba836a4c601067d0c6588281634004a19d84e0c5d8828100207cad1071c01a3839a98182c1e2001b7d07bac1efa401bef062c4d0778c182b06994a081f7c6f406d5f206b84032b10f06fb818b0066e8c07ab05060a81ef906eb01c6e0a206bc01df006b89ea13c01b7c07cc81c019e606ce81b3e06cd97b81b1c89adc1b2c0773ee07efe431090403ad0c81076001e77))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x5ba41bb876f0a0841be006f919d07474070c81c300054303041dbf063dd2d41ff4176a1cca4132b4bf7836a55201ba95329040060eceb01cc9064dc1ff6063c41fbb0b0073bc1dc1c6f064c41a3b0ae07fd1b91da81ffc06eed9bd0c5882c146e070b01dbaca96329041faa631b20b041bba079b98ec1db63a00e5849631a0418ef06acc2a1d06011505d4c2810a8410804007b98183306b063a41fab0a80719c3a41a3f07ecc2981b01ce706d07e88917d6eb1cdbc19ef068cdaf01de776212d063ad8fc02a1d101141b6c0bf064a82a10c2010a84318050dd44281069cc1aaf001ee107bcc28c1e64631067073881a040a872080419bd071841f7c6e5369068b41de1081fad0a0069706981c00060b01db636606be1ed0de01b7200df01ef0379063063841fab0a0072fc19c1e6162e06d84187b060a41ae71e82f80600f76fc481ffa07fb1ac87681b41bcdb019e307ec81aa906da46077b418e36b56b6066cc1da10b1eb97329052ac1bae06dc01e2e376531b20b043725d20197cb53a0403777818bc07b072e9b0f26f706dc01bf806df10e929c3bc19c7c4037337607a061d5a07ed01b7d301b6f06cec1ae10608c788bc9d062ec1f7d072e42e41fae3c1aa332e731920b04d98183a279a95cb3b04306fd41a7d437319540a043ac18c7b4036f3720a7076070d41cb50778c18b96ab (cond (Nat.blt j 28) 0x4fc818f4501b60062882b01fae068a84cc1ff36ae07ac130700a97418041a2b72e4f9065079942060ac1c27065a4ee1ef01da3001ff176c2b207ab818b641eec2065a0edc1da200fc8fbc1ff076b2b1062d4f6b47ba061ecdd01ead063c41b3d061fc8f82063dc193d074fc1d7f2280d98d489584db81b6f00fc4fb81fef76a2b0062d0e7b9061e818be373063c01b3c061f88f462302276f50da972805985480db01b6d073fc8894fd0c72c2c10ed9728041ce797dc43a0418f000fb0187507a9c18eb06cdc1879238075f434fc36806da5fdd972d0e81062c8007da4fa81873075e4193907a941fec134b932109041d7a062b89a41d898c8654c281073fc36a48601321b40b06a72cca8100f84f91207f89cf4a8c4079fc18e306cbc1871230141bf506fdcca0ac066fa232061fc18ab1c80ae0b23b725fbca2cd80c3403e03e34418e2a96cb2b041b2d061bc1e41f7b067dc4801fe073b2a10f87308041e7c07e948b59e9eb01d4d22f7f83b406290b0053205041bf13242ac007320005bd4187a062982a54c20100953020429c2ac03fb19c17e7a93cb2b07f994ca413360da9308076a7996c1001fb50a09c1a2877f078e801d0c58106be47d4006fa01c760a08c0150c58100ec81fe20b7073d81c7606de01f82d41e818f8401938064f81abe069881ffd07fec1af000532000402d8c841 0x153b3a7074e81836651cb0b0418f1010a41dd09818b8064a01a01b74062d83801fe2068f859c7f81ffd068d9dbc1f310cfb5fc01e7a073d81a78069a01a6e37b737723074c81d305a13f867e282424481e7c079981aee069c01da873f06da8067f679069bc1aed73e0769c1b69001d509018b64274c1d6807ab01f2f064981981b72062d02f81fe0068f05941feb76d49cb47072a01d6406ef01c2c064e8193477a7ad3f67e5e64210905fa96a02a5c860167a3f8062b8fe9cf01e620d9f325f90ac14e042b3fa0108c192206db818b07696bc3fa3fe06492e5f90ac1429010841bcff818b0064801801b6c062b82e01fba068d84fcd075881ea631c9c1f2907a901e7213518437373b2cfc19d83069901a68431678c97e54b04007dd81c760a0d42833075981bec6eb7380e27236766ec00ff81b0fec18fd741b69062ac2d41fb7068cc1a2b069b419a7075941ceb0a676b973cb2b05cecfb5da403fc06a3f9063edb06d9c18a90b307ed41a3113a201d3d07a847722068a5d882069ac19a50758c1ce906fc41e217693f773a0a27683ec001a4fecfe01e6c07dd018fa06d9818a87616b4dc9fe6b0403f99541071b01e7c602c01fb2068b84dc5074e81e7e11bfcdadccc33f4b97e54b041e35068fc282c074fdb91cc5b95bf0006fb01d2c068e969569969d6a01e78001daf22b0799403f5063)) (cond (Nat.blt j 30) 0x41ab2ed7fb6b0418750ed743804193074dc62a045621cb0b05e81cd1dac00b4466463185e81ee906595bfde061f42941bb1063cc3f41fff069ec6901a732b23fe4366bd5763e200eda84041d7406ed0dc833b706ad01df07b27a37b1076a994b2c2c1061bc192b002c4ed84997c6d5084241002bd1850f85d41eb206581be99061e01bac063b88d828350a0069b8ab41fad060a023f33f96b85713bd3fa073901bb033506ac01aa63b373b124075b004600ae43d17407ac4193f07f06eac18ed0f707fe41a7517e0c19028a67660a97428041d68075a819741225ae073981aba010f82b0193d07d069ac18251726f758187506ea418eb0f507fdc1a7317c0dca8280428662a90e5069d15896fc676b069f0021cc98100874260428710749860098421041c273b633956a18cd50e484281002990e019370776f140186f0e0069bd6e94f5aa41a657ff16c07aa41ba306394a901afd00972130428ab072f8b069f81d2208ecd59c3063f1cc48d01d622f20f22f1332076c0a06db00074841cb906184fc418fd0028d0d49869972cac1063f4187716807a95593b6bedac1063e03fb60e0122f83da92a06a4b2c6c1076a550ec42c106d903a90e548281329001ed0b50b058428a1072d01e7e14192c06c06de018ba0e407f981a6216b279733763074e01b6e0e8076a8019440c1ba96109041ae2326 (cond (Nat.blt j 31) 0x106395d0a1d81d2f060855c58c0197b064dc23ed2ed2e47b20bf6ff72d5be42a070ac1dbd5fd0e00769cafc19b12e00e20e1012b43ed2a9c074b8182062f064d8ffc19ac7660a506390287106fe0193a2f90d195c916f50810a58ec1c2a081de8066c818336aa0a9569012a41935076ecaf01c29065e418b72be065ccb80b060c82a15a0afdaa419af012ac3e419aa7640a306389a074b1ff98b4196e0b70ea06fd819381620a1901ae00a1b402150d811e82f62d6e909857b0085321804025cc9412b33aa072ad9532cac1062c8196e00192f076d41c230032105045c82077a818818b0065b00078d427ae07ca41de30ba062bc4001dbe654cb0b0418ad0dc652804047d47f0ee4a007485fcd88819293f20a1a0286a06596ea54c24127c36937a37e414bd8b401084041061801e23141ae57a4078bc3076d4e88be0ca5506812fd001b7d00b5403041f207a5011e81e25739521a040254848177c0b211df9eb81e29329521a0459002a4c90106decbc01dad0038d1d4025cc8c17ab0ba3e0164076acc654828106de004720e0065c5cac1a818a90b106ef418ff1290a0ac1aa71b02be07c8c1ee307a9c6992078adde0d06ae41d81dfd0fa0054211041aa85ff7ab5f3009742304dbc33ec5a0064d4dac9b50e548681002075f44001e2677306ad028a1fb62109041db17397a5770001e24771 0x40066c5ddc0066c08f40066bd3a404fc4b7013ed1c00066b037260a01013e04b004f74e20059c372c8601013d03cc04f600dca950404f400dca9104006685da004f100ca9670404ef7a800286200976430400a1ac187700283a1e600283c00985370400a1e402dd4dc1004d0032d494100283300b85270400a1cc02dd49c1004b8032d0941004b0032cc941012f12e44a8f0688c1d3d0a29019bb0fb06bac1ae90709c19690608818a34300a4c87181a6106bbc1a69062841de10699d0a15843b44069ec1a37079ec1e77075ac1df306d8c1b6106ef41afb3e10d8720804bddca54c281012d92e03a8196200fdcb3041d67073bc197d06cfc1b3b52806bdcbc1f9804b408a067f81964066d91ecbb579c3a004b62419fd066d41c210658cc89dbc1e79432072064d41bff070cc18a5422071ac19fb0cfd4cf0f8cbb1ee8672700321000419ba6240788801220a0a12d019b32e00f317272c079dc193306ffc1961320430074de98b2c6c1070c0ffc6067e8287b068fa1ce98ac1076dc1877012c43fc19b006ff0193e2fd42d079d0036a58c12e2062ec192f070b4ff019f5074cc1dbf76906fe43bc1abd061dc3067dca9428a407b87dc64a041aee06bd01a767bd7a9068e8e80183406c88fb9c803897f838c1da8066c804ae0fc4ab066b43b41bf9064ec594286706b8cbe9d9c28721ec0a6)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x14bb0a37d2b92f92ff5fb25281003c03f81af20a5d418b1774073b81f3c130068d01a7007cc01ee206106612f42b001aef0ac0ef0fd06bc42972137063841d0196c27a065a1ce50868107bd018ad319420a04006bb03b03e81aee07ba01dac06ae8282c06594688ef018be062b40082b03003e01aec0a5b41aa46b562a077d01b30003dc1aeb078941b3106ca43a41aa30a00c1a2d87dca4a041a68078641b220e407ae81ba807290196b1ba003d41ae90788e1e950e8106cb83982969077b01aa0062201ae606cb001d50d816630a7a01e01f37077bc1ded66964d4d20618d0841bb1067539621a059eb63b2968107c66916cedfca5a0553698a810ed543804006bfc297a0bf069e513c1bc2ec1b81af906dfc1af558196207ce400c840c176a07ac18c6d02c106f95ca58c6810d872180401e3331015cd9c00573dcafb9b040571065a00570065ac056f437015b8ef0056d06988056c4b8015ad1bc056aa96ca4b040568a95c64b0405663e001591e8801b2a8dcb2a0401b074dcb2a0405601ae17f006b54fccf001ac53e43d006aea132cac1006a528c01a82fc0069cda001a60b2006954dc5f401a4a83cb2b0401a2873cb2b0401a0963cb2b04017e863cb2b04017c472005ec1aec005e81aed005e41aee005e01aef005dc1af0014a2a5b2c2c1014981c6d014941c70014818e404ff62a 0x107c06cb1aa900c20669419a90a8bc1b721f5162063b418fe060f9a8c4f1f901aec00206b943881a734324d5884e41b2d077a42bc19f106ab401c4a81ae4481fa8069903841a7243156107bd02f8e204e01b2c079981d6207a06ca9aa028aa1a10a6b42993c81c03b61c60106406dbc1c2f072b41f7b078c5ab81c45f819efedb2109069536cac12803b695010ed540804012406af8c07e881a3e0bb069b10ad4ec1eee0b821c86582c1074ec1cc1b2317a13106c941e3f0a6981fc1ef913d070da9fb6b0419e800fda84041aa30fd8718053a01981ca46c1b66070985d69532c2c107dc419d53718a8175f001ab70b406995090517417c0a7843f41f7b068dd4d01ee70b1821960b043b608601074cc1ac1afb12906bf41dc1be30a7883800361c901064edea06804cc00f912706bec1ab33c46e463907bc41af908193a0be001ab238363812606be8297b6e3076e01af8064cc19350818ea07fc01ae00f8065c41977066b01d685a20b2068c82bc1a60063e46c4182a1b066f5ba5a9001ab13426376e20f70b9062e0c07d84286d06c9c00f60818b777a1c7a0006abc20650f10e20760b20a6b83d4187806fdd1c81bb506ecc1f7d0a1ad0c44dc1c800b10bc0f412206bd81e300a5dc1aae07006ef83841a3c06bd19c86f490625a21418e6181971072065b435d0860187da94a052a01db04ba) (cond (Nat.blt j 35) 0x41c311273780a7caa172d2c1edfb98a042a761c18270719c1b2d24b0018c28ac0a7cc4f920a4ec19fc45006106eb01e7a0a7d450a3a029610689828263bb07ff81a340a7edb8429d50a0156973f063983062dd2f51cd6dc19a14b506ab52f97981f37432653cb0b04286c00180015085816bd73c0638c28a80a7bc4e8d0678ee5084241342936067dcb701ba707fe41a2f0a9c01ba92419ec071841c29165060842e41b273a707fec1a23edafc9b043b614e013e00c3d6a371968100fc02a14860185dcb4a0617710a8107cb10b4006e8429fc7ed07eb41c6906dde5b2d0e8107ee81d780140a1f429e206cfcfc819b806e9419bc0a988008292b067b01fee2419e049ae81b3e0120a1ec29e212d0a78028b70a3f81e650c1dad37f401b7b281ee308e075e54fc283b078a41b63067801fa530044287a0a6fc1e640a2d828fd00fecb7041dab37d201ee10a7804ace06de429e206bec297300c9545041bbe143136075c802e5084107ecc1c2d06fbdf9c18b2002a1972d0a810a0ddfbc3942a6c066e80061d019b8077881c2a07ec250b2c6c1079cc024286e0a1a81c2e0a40da8728041d6b069bc0066d0014c84c1065f0016b0dc6538041eb5077ec1b35066c8197a07ddc19b1002fc1e2800c96450419bb07ef4006b981a740f90e343313a06cb829af079a04b1407ea958c1a66074c01d64 (cond (Nat.blt j 36) 0x107bc41a33629073841f7307d8c1bf9064c048e5932c6c10a191242b06d0a85328048063101ef906dbc032504c107d901d2485cb43a0418a20028641a1b710e8154187e07484ef65072c2c10a863280418a40028e80a8b41f6a06fc1706e0a5dc1a380a0e81be007cb81f3e06da0fa217710e810698d1001f428e606c0a5d41a361429220a0e15905902a2b0a088372d0a010dcb438042a7f1a4079a81a2607d981f3a06fb03d8f84f902838a8dcb3a05e3fe001e419a647e001e10181f2b07fa450a3f419c2970068c4283353f0a3842a28173121381ee107ff41df1066fa50ac42c15220c1a60edafb9b057ad4dc1e6507cf41a21001d42a711760a2f8190296d068b828300a3e94f0d0054212041fe507c9c019484c1241ebc07fe01dec495cc1f22063882971068d828363eb0a88c5b82aa53f70f6a8dcb5a0402a148014270eda52805907bae9772d2810ed85280419ff4e1068cdce950a81fc941090419f70c1f33001ac29fb1660623ea06a0ec94380508c1f310718c19f50180a5841a220a0902967068b028b20a7e459175819c3d41a01bb206ec07077881fee076b01f3e0e406db02874062f81862060a54060983f82a58c6010c18b0073e418f1942cb0b04182e0019950a4f819ff513101dbf07fac1da90e10a1c428af0a7d85841901baf0a0842964068a41b69060fc18bb4419f4 0x107e9818b10a4a028a4065bc6b01ab206a981de4572ec6fb4b0436a14a01666d8ec65a04281e9400828680a5dc2a710b006b070d01eb207eb81a6e0050e207ca42867078ec1a350a8ec1b2d4791393f4067ec196307a8c29760a1f46c029b407de4187607ab41eab17107a9d7f05b874784a07794690a8070d45bc3f6a1e0116f46adafc95a051c327fada8146b7ae002f930abd01ea507acd20aae8e1bf3c2a6c07c941ea907a9c685d9c29b6069dc287916a42b47776e76d070c4196716c34242d1300a18c1b41ea3474002f52381f2407aa11341ea60a6d41a760a1e05a51d81c3016b42a17b0abcc1aae16c00dc65405dcc0315094100c532104293f5a107dc45ecfb0032a0cc116a00c8327042ae0008532104032149010a8421804032a15c1a8dc64a045810dd0f119000b21c60065421042079e829a9069a8286c13d07be019ea079e15b82a2222e22f07da02af11723e3065c57ac5884d908000b01440a29c28a50a28c1bbd3aa137076fc19312f40728c5d81cab2f60678c1f61261ed8fb6b043b61d201002b41ce246d064b81bba002b029310a3d41ec1a7d0c18291f20a40aaebfb1952413f80a5ec00620790a6881a630a3cc1ffb482164077b41beb0a0bc00a90a3c81e029a1069881841ffa441bf40a19029a7069b01a7a0a8dc5a8eed20aabc37250a0106fc4c072a41f7d))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10719920a6a01e7a06d8018a80abfc1ce80a75328041aaa062cc2871070dc29f6152c52cc1badd96e43b042a58ca01074b45d4197e07fdc85d4c2810778000f80a68c19700a1af72fd0ec11be1c7a10a428b20f043f073f01d2a42f0abc45e41ff44e42f80a96218065b2cca81003d170aa907bc2dc60a2bc3cc6c01c3d1e54266211bb24297f079c41b37061fc1f3b1fb062dc1a7e16f00eb9450418bd7630a4d06e01ba60a190e7a40a75218041ba34a94a70c1aa09832109042868439429001cf31a947e342b1ec400ef4828aa17b0628c78108440a5e81e6c06cc8187a07cd81e68069881a73081c3007af82af1069e1cfc1ba206e81e8129880110ee0a2a45e818a20799c1a7207cd41a610689c196f07fb46d478c30a5e41e6b06cc418790a9f019634ad065c13fd98c44b81818b1069e1395cfb21fad2c106df958003c3b01f3306894196d0a680287106cec58c28a71b3079941e2d07faddf4ff81a3f0a9941b374a32c1a7028614196e4fd661061c0c85d02c15e50a6a41ab6061b76bfae681062d260ed0ac17e7017d41e6d070cc1c2907adc2aea1a20a0fc1a71062ac1a76062c81ebb1a11ad06acc347614291ea400e728297b0a28855f40a1b01e60181a6b07cb81a3a0a9801b3247e13e3f906cd9de01e6c079f81a7406f07dd81c32070a01eb60aba46841a72069c05881fa2 (cond (Nat.blt j 39) 0x7613a4ac10058028c1d429eb066e1f07aad744297f0a2c41c210a5a41f770abc08ec1fa70aca81aee063f41f3707ce42a380a8e86d373ee628106ac558d1c4292200dc8720403721d0106fe87d1fb849402190c010a61ed293c53cc3fb696014f706fe8029d4d0143d06ab41a428a7076bc1f21074e41d2d0a731080418280fc0a2a01cb20668429508601738621a0619324ac1a5d864a0761bacac10028f84aa4e146a46e1bd074d818f50f60a1894e108681318420a0419ba004c01cc29390abe08b08bc2af60a5bc28a10a2ac28a30639c4aee0c842410a29028a6b732109041c77071d41c3f0c76328043258ca014419ae0a89371fedac1071881bea071b05fd39d0f538918d3811cc012a06d0a5a42b2622d22f0ac9069029330a5edf0a6d41ea706db418b5066882aa72310a09db987981cf5076953ddc86d02c1821b40b041c71341ab60a9532805bd032588601066a828790a1ecc9c1c35070ff65b90ac107398f17906ed90dd2f2a32cca814b90da82180401225c7a430a4b41c6d1a917d0a49d3841a2f066901cf507ffc1de7321760b053ac1d2c0abec2872077b13b01a334e24f00120a2ec3fc6f01c691ac062d07c42ab20aac07ec422717c0838cd073fc00ff0624310acfc1967063801aa33bf06ab50890e90cc1ef00a39003729c814b34b5001803f42ae33c28b80fc1b9 0x10a3b2a3250e814ea832910b04ca1042810a386a13246c1005f83847e429a92c1fb50b30a8a419f606321080419e306bb01b2807dc81f7407dd81d680a9d42a771f14af241f6c2307c1aef0a5801801848d0182e062141c3a094c829624f452b4b8227064fc18a80a0c800bf242c41fe3533723538070ed2a01aef6a2079d41f630a2ec19e5862cb1b042830061e68f618a810deb001790bc181b241f40a69019bf07dc85075e81f680ae0a89019f107dc02a711ed4ab0a9cc1f6e066f81a22075902b29274225178064b5ce190a81067805bd2cfb6d086410a2d8293c079c04854b128c1abd52ea75db4b0400a9bc1fbc5790fd06dc801740b70a90a7fc19ec0ac909bc1fbb07307afc29b30a5f428e506b065241f2b07be41eed07ad428c1b221ea735578070cc1f6707db41d3f4a6072d41dc1ba3070c41f6f52b52a13c00a8532041c6207ce037294e0106bd84d4193585c942a0697250a81064d036948601dcfe98a041bf5e96fb4b04016c0af0a10a7dc19e406b07adc18dd070b429bd00fdc93041fa207ba01bae063d82afb26607ec8c07d801cb47f50738019f70a53218042b7007dbc28a300b9433041f7007db04b06f4b07d901c6647b0a4b019637fa4a400c864504196077a0a4b489403fb25c14fc4fe369d7652c1a5d863a0697610e811fb516320a051f41de4077dbfa484241)) (cond (Nat.blt j 41) 0x401d88481217420a041a6f0a3b81bba1aa006f050739c2b6a63a076a41ded5290698028bf06ca001bb10ad03c02b690acf8b8828b827963900b6403041d2b527077add901a3e217640a0401b80ed0ada0acc19460acd4afc9c8282d0a2d49d002e508c1074801db606d901e240a7e029f6076f08e41f2200a872404aaca804f82a084201066b81d20829631a041cf1077f488c1a3d006cc3d81803a02a3e07cc01bf6064f81a2b0a9802b632ae22e0a7d029be582bf30a1e8286e073f02e01a61068ec6b41a350a1981e220aab41be20a0d08a53948073d028620aed41b3c0a1c81eb00608c28f2071915a870a5b81c70072884b802a1488185c943a0437294a01066ba97250e810620da5328041881c35008a029ee72e065dc49c9c81b787621000ef0e12270a7b593c2b3c2a70a1cc1cf51a6077ec282d0a0fc2aa60acf88a029b70a19c298aa41a340b107fcc1ae52750acb428750a8dc1f2906fbc193706bf8a06ea480a3ac499cb43561563628070f6572d0e817fb07e9801aa0ed6b72250a7ac283d0aa908812f01df70a6d428650a5bc036a1c814e4060e82190420106690ca1906810688838d3bc1971a85cb3b052f89aded828650e30e10029b00adac1ea2632b10b045c02ac01a30e61fe0a79028360a9f47e52d4293e071801c620a653a5380a5a13e82fd2f81e22065fc1ffa (cond (Nat.blt j 42) 0x470656dac40181881c34005341c39005688437210a04011b07cb8011a0a39400d90a68800ce541b6100350d06d8800ce473002351cc00920789c05854c29f22f107db01c287ec07f980085b419b5002071b001d007f940181a7f007343729d201009281e21009077d802c2aad00b22146500a22000a8742040207f836a1d2010061fc069f401ca88018af00205b40213c801c1d240060a7a401429ea0040a7b400c29f00020a8ec01f10adfc283806ca84982a7c069a5a073f08e0187a242a300a6b01b7706de028260a2f018a10abac1b7f2677b2523072b830a5881b79063806e41b75075a84ed582a0f24ac1007bc4c87602b7d06dd428240aba499548558c2836073e81b62072b81b6a0ad881bf05ab5a6768124068e9980292e5a80a2e9ab01aaf06de8a801fbe73a842a054f558d68c1b721a200842130697259281a82cb1b075fb296815676e20120addc309dcc1ffe074e801e808282f441cf3068cc3f42b765355a10a2cd8e41a3406dcc292756707784012a1e72bd369972d2c10a0b4f073c41b39061bc1aff22d0fb0add06077dc1b6e0b0981b6a07ec41faf53553357f06f8c1be1061d81875074e53e01a6f27412e277a8c543a054e0c868166000c85340402a14d0157912f57626f12256b56c57256d56e062c401e10adbc600b64270490a09c1af9069842bb706990021d0941 0x400844c1bb200420da3d972a040101941ef50061cb972cb1b04015806ba76cb1b040105f9f8801174a80070620a5e00))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1387 : CC8.value h 1387 = h 5 6 11 := CC8.value_turn h 5 6 11
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v1387]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
    · revert c8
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(1387,false)],[(1385,false)],[(888,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10019803ee55410019003ae554100500fb8550400c03ae154100f7802e61441001ac0325d541001a402a5d541004b00361d4c1004a80321d4c1004a002a1d4c10049802a1d44100490000007c100987550404003ed954100e00eb65504030036d9541003d803659541003d0032594c1003c803259441003c02c802e595410022800ed0af00b96530400eb00a96530400e900a96510400ea00c76540400e800b76520400e60e300976520400e40e100976500400a100b964704007f00b964504007d00b96430400be00875450400b700965470400b500965450400b300965430400b400765460400b20076544040000003f0402a60c81001ec0361cd01001e40361cc81001dc0321cc81001d40321cc01001cc02a1cd01001c402a1cc81001bc02a1cc0100288032d8d8101c00b96330401c03218d0100a00d763004020029d8c01006063008763004014029d4c0100314008601d07100875350406c021d4c01001ac01d94d81017008743504054021d0c0100400b9625040000006f0402e588c100188021d49c101b009652504064025948c101a007652404018021cc981004008732404000000df04021cc8810160084321040500190c9410120064323040400190c841006009651304030010c85c100000033c10096503040000002f0401d941010000002bc1000009f040000008f0400001fc1 0x429d94e01009e032e50e01004a032dd0e01009c432d90e01009b01d950e01009c032e5ca01009a035d94a010099831d94a010099029d94a010099432d90a01009801d950a01008b0361cca01008a8321cca01008a02a1cca01008e01d94ca01008d81d95060100888361cc601008802a1cc601008c01d94c601008b81d948601007e821cc8601006ec1d8c8601006e81d4c86010089829d94201008901d950201007c03e1cc201007b8361cc201007b0321cc201007a82a1cc201007e81d94c201007e01d9482010079021cc8201007d01d9442010078021cc4201006841d8c420101400edcb70404803b72d4101000edcb30403803b7294100c00edc970402803b72541007a00372e50100798032ea5c100790032ea40100000017c100edc8504006900dcb8404006700dcb8004006500cba8504012500da98404012300ca98404012100ba9820400ff00ba98004006300cba7004006100cb9700400a700c98710400a500b98750401a600ecb620401a400dcb640401a200cba6504013c00eb96504013a00db96304013800db96104013600ba96704013400ba9600401403ae194100317400cb865040544b802e6184101300a986104007b00eb76504007916c00cb7650400a200d97650400a000c976504007e00a9765040200321d94100600c8763040100321d84100000003c1680261d941) (cond (Nat.blt j 3) 0x403ade5432190403abc5432190403a9b5432190403a7a5432190401e6fedcb090401e4edcba0904026327cb9876090401e0edcb5090401beedc9509040378276b9875090402a5feb65090402a3edb650904036ded9650904036bec9650904036932bfb96509040367329eb96509040365da96509040363ba9650904022ab9865090401a8edcb40904026eeb9540904033b2fdb9654090402fbeb963090403372f9b965309040266b95430904017cedcb20904017aedc5209040260eb9520904022fb98520904032b2edb9652090402ebb96420904032fe54320904032db54320904016cedcb1090403212e3b9651090402e1b96410904022eb95410904022cb9531090402bbb962109040228b9521090402f596521090402fbb4321090402f964321090402f754321090402f60dcb9880402600fea98804023e0fda98804023c0dca98804023a0cba9880402ec0dcb9780402e70fecb680402e50fdcb680402e60dcb9480402be0c765480402e20cb983804022c0ca98380402be0cb97380402a40fe87380402a20fd87380402a00ed873804027e0fc873804027c0ec873804027a0dc873804027813a0cb87380402760fa87380402740da87380402720ca873804022e0dc863804022c0da863804022a0ca863804022c0ca853804022c0dc75380402780d765380402760c76538040274 0x51efae595241012deea59524100dfae619524100bf3fb72ca4100bebb72e8a4100de4ecae61d8a4100bdbb72d4a4100bd3b7254a41012b8eb2e61d4a4100bc3b7194a4100ee7fad94a4100edfb6d94a4101287b6594a41011ffb2594a41011f50ffee594a41011ed0f7ae594a41011e76a594a41011deea594a4100cfae6194a4100af3b72d0a4100aebb7250a4100dcae61d0a41010bfae590a41011ad0b6e5950a4100acbb724ca4100ac3b718ca410119509ee594ca41011affad0ca41011a6ea10ca410119ee610ca4101196e9d0ca410118f25d0ca4101186e5d0ca41010ffad90ca41010f6e990ca41010ecfd6e590ca41010e7f950ca41010dfb550ca41010d7ed50ca41010cfad50ca41010c72d50ca41010bfa950ca41010b6e950ca41010accd2e550ca41009abfb72c641009a3b72e86410099bb72d464100993b72946410098bb725464100ff0beae61d4641008fbb719464100c9ffad9464100fc7b659464100fbfb259464100fb4ebfee59464100faceb7ae59464100fa6ea59464100ac2e6194641008bbb72d0641008b3b725064100aaae619064100efce86e59506410089bb72c864100afae61c864100defee58864100de7ae588641009fae618864100eccdd6e594864100dcee590864100b82e550864100dbee58c864100ecee50c864100ec6d90c864100ebfd50c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405ab962b51b0405ef432b51b0405e55a7965b41b0405a5962b41b0404f2952b41b0405bf5a1965b21b0404ee954b21b04057d963b21b0404ea953b21b040579962b21b0405bd432951b0405b6437651a0405b4427651a0405b2327651a0405b5432651b0405ab965cb0b0405a956b965ba0b0405a7569965b40b0404b6951b40b0405a3565965b20b040563963b20b0404b0953b20b0404ae951b20b04057b53d965b10b0404aa952b10b04057a327650a040578417650a040576317650a040574217650a040577432650b040575432510b0403b4fedcba90403b2edca7690403b0fedcb590403aeedcba590403acedca9590403aaedca75904047f3a8edc975904047deda97590405603a4edc875904053e2b3edb875904053cfba875904053aeba8759040538436ed98759040536434fb98759040534432eb98759040376edca65904052bfed9659040529fec9659040527370edc96590405254e7feb96590405234e5edb9659040521fea96590404ffeda96590404fdeca96590404fbdca96590404f9fba96590404f7eba965904033efedcb4904033cedcba4904033aedc76490403b9ed876490403b73f0b987649040334edcb549040332edc95490404ec3eab98754904032eedc65490403f7feb65490403f5edb65490404bfed965490404bdec965490404bb47dfb965490404b9 0x58f65f72d68101c821f72d68101bfa1f72968101bdea5b2d6c101bea1f2e968101be17da61ee96c101acee5bd52c1014e372fad2c1014db727ad2c1014d371bad2c1014cb72f952c1014c3727952c1014bb71f952c1010f6e1f952c101a8ee5b952c1014a373ad92810169e1db2d2c101b821d72d2c101ae65972d2c101af21d7252c101afa9f2e528101af21f2e528101ade5f2d928101ad61f2d928101ab59be596e92c101aad9b6596e52c1016b261ed92c1016aa61ed52c1015ba61ad52c1015b4ff61dad52c100fee1ee95281019865ae952810159d6821da552c1019b29361ce81019e58ee596d0ec1019de597acac1019f550facac1012f372f94ac1018cee5b94ac1014e61db2cac1019ca1d72cac1019ae5972cac1019c610f2cac1019bdd0f2cac1019b590f2cac1019a69f2d8a810199e1f2d8a8101996132d8a810198dd32d8a81019860f2d8a81019850f194a8101484ec61dae8ac1018d57de596e8ac1018ed50ee8ac1018c57ce596e4ac1013e4ea61dad4ac1017be592d4ac1014f2552d4ac1017ae58ed4ac1018bd90ed4ac1014a261ed0ac10188d796596d0ac100dee1ee94a810189d0e994a81014821d258ac1013fa1d254ac10138a19254ac1017e97fd0dd94a81017ea1d72c6c1017ce5972c6c1017c56ce596e86c1016c6592e86c1016be58ae86c1016b6592d46c1) (cond (Nat.blt j 7) 0x1daec98a040678dceb98a0407a2676dcea98a040674dceba7a040672dceb97a0405a1b8ea97a0406ef87fdc6a0406ed87fdb6a0406eb87fe96a04073dd97ec6b040666dcaeb6b040664dc8eb6b040662dc7eb6b040735d97eb6b0406bfd87eb6b0406bdc87eb6b0406bba87eb6b04072dd97ea6b04072bb97ea6b0406b5d87ea6b0407efd9ecb6a0407edd8ecb6a0407ebd7ecb6a0407e96ad87ecb6a0406ab87eda6a0406a987ed96a0406a787ea96a0406a5a87db6b0406a36bc987db6b0406a1a87d96b0407bba8dcb6a0407b9a7dcb6a0407b767b87dcb6a04067987dca6a04067787dc96a04067587da96a0407af6e7a97cb6b0407ad671a87cb6b0407ab66f6a8987cb6b04066d87cba6a04066b87ca96a0406b3db6fe5b04077dd96fe5b04077b73db96fe5b0405e2edcfb5b0406b7c97fb5b04077a678987fb5b040773e96fb5b040771c96fb5b0406a3eb6fa5b04077287feb5a0405b4dcbed5b040769d96ec5b0405b0dcbeb5b0405aedcaeb5b0405acdc9eb5b0405aadc8eb5b0405a8dc7eb5b040762d87eb5b040760c87eb5b04073e63c987eb5b0405a0dc6eb5b040735d96eb5b040733c96eb5b040731a96eb5b040578dcbea5b040576dc9ea5b040574dc7ea5b04072ed87ea5b040727d96ea5b0407256e7b96ea5b040723a96dc5b040726a87db5b040724622987db5b040 0x10752610667ee1a5a7feb6a041e41e80061e002194cc16720dfac6d03b05903f71ce01060f8013e7356620653a446e2ec0c97438050b59e5add3ed6850cdcd9ce1d80eed2dea1ed52c1a97b54b05a0ca973804e904f83f720e01a96b54b0432590e0136d32f6e9973b52b07ad48424107621080420c84201ba96219060f258a81006936a7ad6c1129004b83fb262016ef37f5f16e73793af00fdb94043f6e5e016c03f6e1010fd983805c914ed4d4f84dfd7f4036ea14100fdba40578cd6e706f3ad36f0ca96480432a5d2011290ca9638051d91c003721c816ad5fb0c8743804182d076430805bb5b0076300047fbb6d8c24116756deb543090723f6da816390c8653804fb000fb37d2d2a54b43f7262010fdca88043f729e010f67fb6a466e6665f84801d4c40156540652a3f6da817a33f83baedb531904a8d8c402d50d410a87438047c403740fdb9880548cb53f6255354213e12ff6a127f62d0a832080401d0c08153f983b52b07b6d4824177ac9fdb5a069ff6da81a7c954a043e9d0e01013e99d001d4c0015355e737f3650fc964806a3f25a814370a86538042a190e013b34a71e36350764108055abad5042410fc95480448806acedcfebb0406aaedcfbab0406a8edcfb9b0406a6dcaeb9b0406a4edcf98b0406ecedfcb8a0400b3edfc98a04067edcaeb8b04067cdceba8a0400ad))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x49006ec8ed29dbdd4e5394da5bcdcd55d57e43890e4b84afcb0a50ba3b34250a313a948424131d2e94a813404e2064982942996982a001b7343fae62012d380d902f4ff0032a5d810ca743805eadae018264a06f052e064895b90c91881f43fae9e010feba880432590a0107b0763a90b03fb079081f81fc28028404ba72a5ee060881f1085942c1a74b52b0421d08601017a819321b00a97365f80ad006ac2c90a5e916f529d08419d376b0f31c66254b90c75208046b81868062a5cd1a881b03931f6a5a815f7402b832994e013bb6994a41006982b5090ff0e0ee00ca96605d94185df818818d8fd1ede81ea1bfcccc32194a010d865280432994a0115af949032a552010c182c072d8feb6a059d0017f0a63e50637766a33fd4f906406507e0663e91a30675e153b0680693b537773106a06b06c06d06e06f011b3b69952411a1679675c8da96a0723f69a81dafeb9a040550dd1d56ac2843f728e010fdca48045d5c8dbb5b959dc2c57942d2a3f71a81a8feb6a0418203028c29c9cc1e003ad51416b05be53a4ae434327541a041d5086011a8f194a810a321080485d50281142a1c86012ee014fcbbc1d484201eb421090402f85e453c468317520a050dd48681a4c653a04290c420100594187c3bb73e00eba950403fae9015fd06a111cd0cd9dcbc59fd39430ab06b06c1616ef071 0x53b418284af748b44dc5dc263376b5f54fd0bd23377b00182732c0f712d23200196522d1344ab0f70076430052b1bc8689ca03d051742300c3e440fc0fa09bb03d53e98c1da004bd46b3233317676310019783785384fe6ea003e0f85ba56bc0228065852a05f9cb818730f072412f4a66ee1300b1226064aded1ca9ca04d801d4c081daeb98a059d03fb68e014c2d800c840816c2a0c420119ede0f1946810052100059ec196f0ee3ef3e33bd5e95e1feb5109045189889b872040ab5f62b813d768865c94b0406fa724065f4f90ef96a97996fa1f255281335874cb2b068f2d0a8157d0b0074210807fad086417355eb865cb4b068f594a810a8652807597ad2c1a8fed6a0401f3064b0192b761007632205da001d4c4810f846f3e70053211057a168978803258c8117b0fdc638042c15f9cf194a81007b03cd1a9ac818975a64b8728490b1ab161823e45ec0b62b0007ad3d419390b85b94b776f6333790f246907c528f258a810b2073434cadb98a050ac3a1bb61ea552810079c3b9195ab5d48d4276a744032a58c14f077663c4b27223746247f1182a590a010a964380565321c18e30e30a636e0c74218071f6d92812a21e8536012b5ca418b74f92a507642180795084241006f9a9142443fe67e213a1db98d0db17f1d803950f01937530421f259281443ac6ec394ffcfe5d2a54a81) (cond (Nat.blt j 11) 0x17ff5231aa769065d4197300b6545056f0de94f8f5341647620668c19a1615c019af7302a67fc1ea6fc4241aa0053201056cc9fcdac2a819a47a10754208046f46c5bf3fad0824112a83c642a04ce0073372f7b93a96e77ed321540b0400658d15372bd009654104e8803fad54145ed57b4fc5cf2d4a81336076420805a95cf250a81942b50b040528220536feb642907adbd52c17ba0b3f5421090402701774b63fe1347b27ea4f04ee736443804e954819ed724063c02d16b9fb05f819794c9b85e06e09d031321fc1ec2b66a42038a5d2d4ac10e301bf13b00325cc0100cb73005cf254a8173c962a04b88ab02c7fad48641973a52b05cee94a81a96b52b0432ea5e014a5009905ad389ca8c5b6146243104c90f19817d97d0ca8ec03f710e0101af18d01883ddfd8de90a18a80261256cc192f1684bf066f0032590810fdc648055f403258d810c24a812612e4be724066b0fb04ad7586984e405390f262f3eb24023c064b1c9858d2e8325902014bb064e9cdc3f46c479d4effad902413e8336139008e419711604b73848cd5354f10ee0c76438058a8a07321080449424c842015721ddc96e02064d44d43e0cd07896c018e1008d5f944f11fc3f403260c0183c652a0459bfad482412742a0586c83e1d0e010018294b05204fe4f26c2b46f06e83c9cb01908d13c05e02ec4e1cc08b80 0x490b5060c40329d0815003729d4100da974076bae5e812275a50630a96218041b10c807ad4ab7ab4a71fc56722b2fb00dca800590a9743805d2ef065e421d0c6010e8743805d3194a8174c952a041a6500764200402d484c14d7b4787ed484241521b10b05aedbf4cd4d85dd65d32cac13a22ea48d925932cac140cc5ebcdfcae44b990f2c6c118369d0e01daec97a043fb6a2016f5ed7fb5b04be0718801ded1e5de51d4d2bf130a7dc64a046ec3fb69e0100eda7405bc0bd03b5d0e01521cb0b05d3714a8101dd11c9dc91b862b82e07a215486e82c11af6ed32337374ca52a06e948424101dc11b819018606207f42bc77e4fc12d76e46a0d8743804acdfdc613233500ba97504495df84993f80dc7fe5b04f0dc743805d32d4a8100ae418be061cc1964627067edb642906d9394ac11a10d964380403fb2d4100fedb504a8019651a8396e8182e1a0fe5210904aef71bf96c100fd9840437190e017a464cb52a04a8f72ff96c1003f5ce590a8152a0dc9738040065f1f99fc8ec9e986a4880ea1892d5084241064d03a88cd0d432190e0100a9ddac186152976d1ae17a0bc0642c18270608d79dffdee457e362908182161cd4197135416900a994986b5db019f23f65a65a057a2327661680fdc748056cc19a42a90a91ed1ad2a31b33e374c953a059b11c002a3064ec70608d78ded41831)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x110ae0af03fb662013773e36617b5062ec7943ac36590a0123b01fff2d48424123c07d067801a3c60790361d0a010a874280419f0db5210904fc5486d02c13607b23cb0e8742805fec3bc18e7060a4d84fe4ccc3729ce0173a652a05cea54a8173a962a069972d2c12377f2062b8ca8019084c10bda6db54a05ce990a81029f2d52810b9062a5ead0b47ccce4a9ce8c1d69f254a8118369c860100cc838818be67e061c019e92ea0ca742804369d0a017369fad6c17f906f3e92a17633335354271ad0628c5dc2ce5b2d528101fa539df9d38c8e019b908895d37f07f01fa1399f993881e8cb0998cd819ba237066e0187010695557c7f626033407c782983aadd394ac12b3dcfeb7a056d807e54e37e34bf23457f263333681dcca46a08081ec1f035735bb06901f91389f892f81d8ca08cc19b4061b0eb8ab85ed7885f1fd15d007e34e17e14bd075327688c8186b47b07007a65d84ea4025d08c1405e45e95c9fcaa52d4ac10ec0da9438050e5886810019e61a1064adef05cc2c818ac4aa7be069f194a64bc4b822d57823c32c4c1c0c8819ae5419613320da9638045a9d2a58a81064d55b81a6f0cba738048cc03729d0106e07007807173856800b650306486d42c1710c5942c1da9e52b0418bc73a921a0407b44b27b24ae22356e23232224198be01a8806b562611b1cc9886d42c1060 0x11818a5060cd2dd2e47d89fc9acfd8fc96a061f2d0a81075c95fb4b07ed08424100183206ae818be061d818786a66b827a266295a01cb2d08424127d4b3c95eb4b058001ae406384a9ccef723edac16b42e90074e1062fcce40741abf0ef2ae0730ee0aa781866061c1f060007421204d547421a05f0600d8721804035d510106ac818fa1ff56a261f2d5281114bcc00cba25051a91b0187a0fc3fc87ca52a040062c01ab7ecb210907f2c84241d7ecb5a04c8d000186451607e0d74218044e419356f50639ca841a603610e23e54210689c186556306ad018b112c2772ffdcfe98a05c98d3e6d7e964a0400629818a8068f541b64203f424372592017230d86438044848c763b25a81feb210907b27ed6c1c64eb2b0763fb1a8100ea818a006a9cff0ef82e89f8be079fb1bed6c10fed738053a35fb19281004a819266e6062e09c81a313320b3067d9a6d70e40b20052103041829060ccde4b76d7af7eb061950d51b4394a005421004015084811e40065415040255094100a5425061f1952811a387ca54a04fb0f80efa1f719281375060ed2f42b50ac6e80120063f1af018ae0689cca003721c0146587db54a0419ec063d83c818e20a75428041a6b7e346566722b37137d3bb2e1a95cb4b061f254a81408a8e3fb00a87430550093fb0a20679498419e70b3747a4736977f060d403eea541) (cond (Nat.blt j 15) 0x1065d81b3006d411064d933611221be066d86c0025cc8c1324063ece2ad27a07752f5b10619d9dd2bd1cc6b16dc02d90941642b50b043949f9eb46946889d04d592e94a81568d96e52b041aef675063063d50dc19eb066ac19a9a93b52b06992d4ac1a87d54b061f2992811656a96b7063be1f6a52810da931806a532cac1319420a04042c06b91f1b0066a0688bdc18ee00b542504037261010649819a85a60dc9638040372608132f0f0062e16d819a8768064f06e09aa95084241dcbf54b044b642109049dc3853ec3f588418395ff062c42e01833060bc182da8dc97a0418e41380619964280be13636c0e40bb001abb2469c19a3763064dc197f065a45dc6c83a94a418316616630fb421b50b042c018e2636625b2d0a81d96e54b04ba4acc2e83aa58a013ed00eca97044c83b29ce013e9f2d0a810be005fc1977060d725b952c126c16e001ab130fb402d950c16b24f06aa062e1b981a3d0a97218065f2d4a816e233e17a065c85fdb805d41ae8062901976736064a0192a1a36b80dc73180453ed16b4e196cb52a04183a6a4739621a042b449d886d02c10a9114d02d00065c5cc41925065b4cddab4494032a54c1da7eb6b042a02c42982c00061f95f022ed07a005c4196d72d063fcae41a783790fa069d81a3f0a207e061ec187d06806384c2c594193506afc1837241a34 (cond (Nat.blt j 16) 0x106bc1dd55e4e85cf7fb2d0241fec6549044e5aa50c5afc365c860100306bb01a230054211058a819fa0e25740129dbb43726120106ba48a81a267e6067f9906bad30b9541a200648178057a27647ec0d7521804cd1efc19e10d4bc372d5201067e03ace33c14006b9819fd5bd063d4186b24c106a4cf004a206b956f1891eb1ba01aa34a600dca95041ae607a064e5ecc18f3061a5dcd5b599c4bc19bd7a52869d9cc7068e4210c420133b66aa4d963a0612a58e810feda4804372a120127747a065f8067d1dab65f2d4e810a973180407e25150ec86c13a40743108054c6c82c1001b2c597a86067b85fcad43c801d508c106d9c04721f6067c9ec848dda819ec064a9199de1e8819683660d8653807fb2d4a4142e001b2706ad115e75fd2ac1755ed563011b9ad037260e01069b9adc1a6c06aa061419a9341a6217243d062b5de53bc0372a40146a061e9a8019fc06382a5b14ac106db819e12fe67d5af269169839621a04006c841c9cddc8c1a620648404f606498032a5c811020649dcedbe56dd4fc19e10668c4bd6e4b0c07747340678019ae12e07929c97cb54a040063f13b00372e981068f2ea765ec101ef42063e50d41a3a53f76f1a35ef001af87bc1e4066f1ce19f92d802d948c132a1737bd066e5b9449c36a5ce01097421804c8e5ee95281063f19f0043b063ac01950941 0x106ad9ff139819f000ed98405ff41bf4065cdfd41a6d3b1409f5f069e41839060a42a50d9edc1afc6697ed066e4182767b07195e0f00ad0743003725981067d260ec86c100b98450418620dc6538053e418bd23707562f3c59ea3725a81067d93c8cb50061d81a30060b8e8d612c3aa65c942a060ea50a81ec9fb4b0550feca88040509cc1a6f060bc1a6b069b41ab5066dc19b10669d38c3725d20126406ba5eb01be90698819e4060e8ee6e5cc4241973b42b041abf973b21b048b43f8360c420100dcba4041a63739521a0419a6070c9fe019744250784b84a6067a84c139aa572cac100cb42504372a0e012fe83a621a041866a6dcb2a0419ff0da653805ff05f4dc437298e01d8eca6a06e508424137563a942a072a7ad2c1012f0981c881c140ef0c19744b03ef06edc360c8601012e81b7211251c802ccf8418e87746f822d1b20b90e31682286ee32c0688803950941067fc9a55d65f2d0a810e23c1b3406bf52d11991b81b74065d899dcc0819d987065e09012dcf0ea17f6fd0b02c9067fc2b41cc306bf12cc197508594fedbc5d8c1977012d8e17e0e92019fe0ac0720a97428041b3106dc52c4197372d0d97428041af506be4e26421be8eec18ec46246a326067e832990a01262ea6f54b0773faea81dcbfeab05cf81970012bc70e20ba0ecb52804372d4a016f30a606c9c1b60))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x58081d4ae14e818ae67c62e066d0192a069f81e01af8343b89a51bd9800061ac206184300188ed800708cb8c1abf061fc19b9072a419eb060ec18350716af060cc19ff06d8802ea5dc1061992901caa060e01b22061881868061b14069c13a87915892981afa061814a93b83fb6120100d98420418a2314c819d351fe9af81a7006ae06069e018767cae8facfbc1f85d14ab727ed2c126f00ca943045b1cea50a811fb1f0a7c942a040061841a5a9c182b067dc186553b47f06bec183b0728c1831060fd1f41ca10678c19b12bb06adc1877069ac18b933b23e465431520b054901aec26a16826846d1ed73a621a069cec86c1063f069e9972cac1da6eb2b041c40071a41a6506aa4c9818792c18a30dca748042c42a10c601066e4f9ea3659281a7c953a04984369cc60113e001bef2af06aac186b060ed0c11a01c770097527041b2db97210905f9dffc182506c91b6797fd067a41837071cc19b5060c418330668c1ae57757ab070901a7d067f45acf85080181046f0608cc069c41a6500954210418aa060f09060a12c81a244ba32c26a437621a040210c4813e1061b0186a63000c9840042a43fb21201da8eb6b041a25527ecafb9b054803b2a120100cd773fae681001bb66a0060a0a881a7e060f81a3027d060e17e0eb41804d8ed003ed914100eb645056d12a21f250a81137013e8c 0x13f3062a14d01abc06cd819fa065c1eb9ea9176e32574a953a054dc1b3b0dc7418041dc1a9eb9ed81e80372108132132546810a8410805ed41d81e0adc6d40070e81cba062b02d1bc818760698818b00614f8069f96993a8fb418a206cf818a456e164061e9bd839cc981b22063881afa0b52f83d33770738418ee063d07c9af019f4065a8187400b920306486c82c122e743921b0418a3214bc18c612b731920b065b2d4e8106bcdd2a58e8117906d2b0a7cb53a049f41c0006cc83edd9213658e81001cb077a4ee069d15f13801b2006bb00361d101007630205ea03610c6017794300f867f0fa0f9573370069dc00a66f606298187e4d3a81a7063e069e8be01af4062d018ae66e66037d42356c00dc9640448c2d46ad0a41a690699c1fc37250a01c65eb4b0478c28479c0070a0289b801864068c0187e6f206288187a3d3981a6c6382c2d4b995d12e04c81868067a81cbc06ab1b06c9862b20874308051f55a559c5b1aa419e1064dc1861543b20b05cd0290a881b22270eda952905dd49fdcea5468122c223001c2306a9c18ed067941aef00542010401950981061cc84bf069941a6f07b6b9060f41a29061dc4ac18611a70f30638c18e1064c5a8e1932cac136d5600d74208046d800074312041d90c60126b06ae818b687a964a0400746e4061d019bc0a72e606b8818a206ae81b65) (cond (Nat.blt j 20) 0x5af51c84940063b14a818ea00dca64056dc3b41ab706ad7197acac11212360bf001b3979d8418e907e42a2c8c803ad09416766ec068e14d01aba35bd801d4808100752120429d48201343b5cac18af069ec18e95bf0749c18b51ec06dfc18bf0638d48548c18ed6a5062ec2a492b12720a506bdc2a550e01063d1ad02f51a43e1c860146c0fb1f153d5a70a2e95fb4b04bb0369c8201da7e95b040101b2f0e7725062a41a750638dcdc18e7062fc1d14ac1ab167d1c1c01d215018af5b94fd67f420062d41a2f00b421305de918c18ee06c981af077c07f3b806da8bd96a81f8288aa9ce994681001b2c0e4722062981a7206381cd018e4062f01c54a01aae67a101b56d81cfe4418ac1e34fa67c3fd062c81a2c06890197a00b420305ddccc81b65063adee41b2306bb40255054107b3b406d98bc8195698a981e8006ca418b906e52506aac38424687a16e7775065dc00739818b80e06fe062881a6e062f01b54901aaa5b24f606efce8c18fe0dca64804c06dc418b1073e418a7062d53ccfe018ad06acc1cf7068e41a2733106cb418ed19b95b8e1972cac107a4e974a653a0432e9d20107a6e684a653a04512e06d5a753906bfc1aab4610a746412d6b3001ce037d063e81ce70ba6f8061f01a68062d818b20674fe06a916b01cf41c18a21b906db018ac062c13b93c0cb01b28063a01aba 0x143a46d7716f743d4be0b752906bd55c55bd5ac187d061e418a742e06ae45a8032c06be8187638b804a81bb613d37c06dd0608d90dc83e81a3643836c46a46c0b600187547310506ccc1b3f348a8afcdec1b77064dc1b2b061dd4fc300eb52404df8d90196a2f16b428ab48228181a2a1d1a0e981b3c3a5001873471061d54f40372a44100ca961041b2f06cec92bb37706dcc193306c9dc8f6a7acac16b018aa44224da7e54b041a250a7421805188e801b3637f00186d148881b37769073941a7f77d321526a7c964a05af819fe766075c50bc18221302b00b70032200ff37106da4a9cba41d30069e4b982e419fba6cb52a04006ba43f41ba7061b4dbc1b6b064ac1b65074dc1d35063d418f373b069dc18bf06aac036ea541063e02a55810d41af006b9818ea5ee06953006391c65f17a588f490b812920c069b8706db81b26005410104196b0b33ed00ba87005fa8dba7a0421d0420174a621a04be42d0006cf83d9cd018b806a9018f2063b828d4e81ae05e806376642f408dc767c0ab6f24dbf09068f8a06ea018e8063b14a94b018f66ae36806d801cb6063f9af839d1ccc4771261fc5685b20ac34be09ecf0ad2a6001b3d062765063b42890b8f236199ec3d5ccc18b706a8c18f1063d54e41abf6ab541f8d9c1b630648c1af50638d5bdab41a3d06cfc1b791ef0ae36e06bfc18fd)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x152f57a06eb81ae0074904063b898cbacba41bb2065c81b6606fb818b406fd818f80fd9638054984c818f3ca7eb6b0418fa069e81bee06cc89818b818644e2161060b9be869400739d8bcecc1bad0652627ab1c585c9c18e106bbc18fd52c238063a5ca418fb17406eac898e943725ca0122606ca93e5bea1f2d4a810feb978041a7200b940305c86502c14bd26c227232018a5f2f116e3ad06e94322006c942070d01a6746937d47b37147d6ff01e23b3ac06e905b4237e4f3070ac1b704731ee001b6f16c3ab06e8c18a5081b2924f56d3b70698daed1e4dec006c9018a4708e41b6e1fc073f0bb84e01be2061c818a83aa06e88036ea00100ba877069ced4ac1091911dd42ddedc85606c9cae90ec0608d47e03060d9df01ab27b006ac04d01bbe1673a606df9191b811d01d7b06da0dd81ce8db6e54b0518458d7acde049d2d00072e1606ac1eb84c81bbc2f8068f81a36068b97a88f94b80061f41b67548c8e8c1b7b06c8474616bd0d1ec85fb1a74ea091c4aec1a3d06aad5eced88ac01633a206de81b64372073910f85815e8ea48a801f74c8c1ddc7cce841b7b77906ab5eac1aab12f16206de43075d8dc50f5c8cdd0183d5ff06af698ed4ac14e513c4f956400dfc1b79448b9ddc4b69908424146c06e068e1fd95881a244f706ae81a3c00f22c06d847bc1cef2e112b06ed4187b 0x41bb1061ad1b4c8c19f55635a842d6e56b583d962a04bdc3fb60e013b562300467200dc980040081c61004062e400c1cb5002072d80076941d6b06fd81b684665e406ae81b7e401c775f85f65e252e571065f0193c7fa06ea15ac19ee76a0679044a5620ea9fb5b0773faa281002341c7e075b81b6d3205b9001da1441b64301c735be06fc91881ab65f256d064e01ba4065e1fd959dd9819e26ac06fe01ae0101a32a7c852a0429c8420101994e075f8906fbd0fc1ab306de5606d841c705bb5ef56a064d41ba1065d5fcd591d8c19bd06ec41a23060ed3d81bad23c062e56ac1b775f106cfc1dad00c87220402150941a3c872a068f71ca810feca38050f3b23ed6c1271a7c854a04dc0063d06ce48d01ce8141b79066dc2062cdcec3f94f0193d7eb001b38070ac1bf8062f95b16c81966062f1fa91c54ef73ee6281dcfeb8a05991bf019ae018e48c01925063ed6bc3e803bc06ee01bb6065e05a81bf4062e81b89aded1006490a06ff018fe214b44e418fa081b345ae5e2064a14f40073bcf16906fcc18b90648c93bb06ed41b49a9ecc1bfb063f4752c138063e4ed81bb7065dc1b693e4074a418f306ecc98018f13e0063ec1aa106b941bf52e15e91aa371ce816200a83218053a20f2d4a81061a13983fb20e01060c5bf46a002818fe3b606ec01a0995eb8591ca818e406bc81920) (cond (Nat.blt j 24) 0x1628064889801afe069e8196006cd8193e063b818b64f52305290c8320804192f83a952a0432ea0e01001b81c42941b7447b061a81bf4071b11073841c76064f97b01ba806706fa01d600648130655c18b206fe16a875274f122c73c065a81b7c063f08b41960fea52090403fa954152283ba52a041a2d243fae0e01b97e54b058d41ba7470001ac1fc1a01b6e28b07585106fc81a30077ad306106f881d3a063e8d7c18ac5a4071a81d70064b81960475061901df70dc8438041e235a206e841935feb6219052d4e7f87fa7fe3f6087210804210842015018a6839742a05fd8eb97a049d65cad46c1063bc32a5ca0106db95d000639d7c41b6d064e40781801841d5706ee01d30063c00329cc810ca7328041dbb076fc1cb56366325f256c06de1ab9406d893d41c664694a100edb630418375764a1481c3d061fd5dc33eb6390818e35ed06da4193501733658901c089dc301df81974064e01b66001b9a47c57247d060b52b01c2906f8402950d417a832706391b901a2e642a51b041b63feb5409060e590a8156a01200dc83204c83db62a060f298a816ed6fb47ea62b51b0432e98e01062ec7b18ae94681fea5109040060b01a34067f81b3800918180c072896fd9ec1b65072d00372a14106de81c71071bc1972065b1ca01c69ba8eb7b0418e30668c1963068c54a95886b47956e41823 (cond (Nat.blt j 25) 0x12c1ba91019716396f507a0c18e75bf06537f06c070b52c01e3f5be4e9076ac187f06ec5e856e81a71069ac1a6976576173106eac1f8dd3a9bed6c107e4326aa00290906e9c2065bd8ddbcc1a81c2b072841c6b06dbd3956e01baf0028c2dc806e992b41e3c5bb394e41b2c066e81abc070a823a807280192406db14adec800a20b61d4e019b9070a5db41a6b06a9c1ca106e941ca9065bd7f54888f52b0187b070941c7d341df4077941da7065ec196506eb41af7064b48f9fcdfc419710754dd2e94681534061c049da092d96e947152b166a06ef12940066dc1c2706a941ae90638c1c250ca643805906e82c1238729641a05a801c26001e41d81e01f01c81beb0729c1ce200db98304193c5bf064d98b9ba8196c06e8978024fb236001dc1d01e82b81ce0072e07f4193b62d6e9060070841b81c79067855e81ab7061cc1c01be9064cd8a4dcc1cbe073a03078d56cd306ba41ae3062f52e01bff4304747356734e60d974380565aa5c00ac07506e06f9c1cbe064c589d28019b95b00c1dea076ec1e37983b62b041b0f001cc1d82a81b01bed07594192506f958581d6c081ce4072f01cba066f419b7064dc1cb4064c55d98a47e41ab306ebdb94186f06a7018b706ff56bd58d7d08c51e400720750a9541ce5071e8196206b06fb01d6406491706f901b785f047f071c05073cdb901ce9 0x14bc5251220a9d8eba7a0429c2c429400b10eb0b7701bba4e1062c027f8464115066899a9c981d8ec01e705ef4fa77276a0af0b0003a82c02d81841e28077e4c0c285b06ee54066859a5c941f01c3d15ec41aa10753af4e0079bd7b93e418af071ed2bc24b97717610ae3a40af4636b1002d41801e27077e0b0828047224c19a0668724076e819782ee061f97002b82d03a0372106efca641bb748197f6677230733ad07a070ec2a01cb3076e419774be062b41e6f5ed06d06c8c1afd063dc1c3946a592b9dbdab5481ca64b51b057917071002b02c8398841706ed4197d6657210714ba3ab078070e42981cb14bc062ac193d26e0c1e6d5eb06b06c8c1afb063d41c374684ac77b6ab0a56992e946812e1541c3a002c0391506ecc1aa1192e81e695e838197b6636ff4f3062a5b078881df307b0d0f418a37f1522642ba1b0400ae0e20aa31306ec419796616fd06d4b626a064e41d01c354b80629c1c31072a59078801df10c1a777d5841841a4036e0c812bd0a6069003802b0299106ebca065dd8fdbec1ace952d81e655e44ef7757730a40a5002942fc2ac9401bae065d98f9be81a92cce901c41c32071a01c7a077b12d41e645e34ee07f062901a685f62018ec5e4181b20069f01936267543ba0b0418ab7fb634fa5410907fa950241729dcbfa5b05dc0cd81fd0d0281a8800a00ba0a6)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x14a9060f418e54b26df2a3765071a418390679c1c3d07aecbec37258a016795610c1cea0e53aa06bb819a400b651305584193b157d8012d068b81830edfb98a041b2353f00b9413068f658a81832941b057c4073f128074941bf72f3068ed9c97d13dc01270f34fd07ab018ec62b4a00648018fa06bf81ae6060a0e897affad50641248004943c590ee075a41d6b7307324fb07aa81cb6063a98a4907a841b28063f818f806ca81ae418e829b2d528152b6696bd73927783a642a0424f20a7127367062c82f0ea9a81ba83a000ee12273972d4f807a9d8981b27073dd2948e98b5cc7b2588641003b1cac1af7060841ab15e4071cc1afd0608c1d50420172efeb4109056807d800fd4110e97284f3063881cae0e10838819e4065c99d9f893b0c27073266237832a071f019fe060819e9cb000fc0e8079990733075803f658a016270086322040258c9417244ef062f81cee6e0067986069f98c11ec4209b1cb98fb61f952c1081c6b067ec19f147b230623327067dc00e306aa01aa23724b64a1563009202a1eed7d81c69cb543090400f41038081dbfd3a818b943106085ffd8e763b25e8172826683a962a0419b156423a06694011c9000c1cef002073c00081be3003b42e42d8191e06ef138c1e72071f818b25f15c19a466c728076f82b41e0197c072e0806f91c9819b2181e7811fe91983 0x4021d09010097421040134168061d4187d064a41c6b5a60ff642b51b040132166201aa1064ac1a63072e41af71c1eeb66aed96219041e2b074b3b6548241737074d419fd067d539d3d403f72d410dde1aa01870061e01b4192407199794ded6841da50faeb642190400750742b42a9070068800070bddac18754b9001ead77607213f0730085322041ab5072941da200edb94059079c41c682d384fb5cd13819a0a328101c2c069c019ea6a7198a45ecb5219041b652f0064841aed4b5072bc1aa90698d5e95f97c7b2d08641762141c7442d77018ab8012277112613a06d06e075f96207325071959a14c018ff4b3181cad068f41a395bccafeb9a0660ed0ac1068fc1aa157a5ed27cd8fca6a041c7042976c83a652a04aa40121061881d7906b99f3b0061a81a645b7063a818304b7003f04d04801c3f662074c419e926c52a068dc18f90729d2b5e5af060bc00ff0671333c1cf207af8c529341cfa063e14e52b19f01860063a12d5e0622a6768071b04081a28066f818686b006b90e072997e01a2c068e97ed5d4a268566001984c83f8338b301cf1528063dd9ec1cf95384ab060fc18e74b474184a95d9c1c6b067a41c3f070d559025fa2559419a71ceb41a330e8073b40078803f4a07af0193e24406ca81af0060d8eb17d8c00191d9c3f01dff130309281cef526063d59e41cf7536) (cond (Nat.blt j 29) 0x5acc1d2106f8c18e7074a41f35133008632604218842015fe1c1bf106dac1fc02e544c1065f819a0066e019ba066c836a58a01073edaac1cf7da9e54b055bc197a3f26ff22506d42c125caa506811c0079c81e7507bd06982e45c82e97e0f2cc06ebc196b06756507cd04b0f981d25fe542190418786aa073e01bba075b16ac02e548c1073fc1f2b1293ff4fd7b17b50a1181d6f066c419b35bc073d5a94197956a065d4fb5ca9906810da7328043729ca01a7cb43a040079b82ccefc1cf2065901cfa07cd41c3a06da3b6a54641067b4f9c1d674e746e47546c001eeb079b05f45a5a88ef41cf006ec80214c9810852108041ba406581c068b01b36067c0fd93d027aa6f806da81866066a93f400658d1e019a94fc005e44fc2b0267e075d10f8ae01ca67a47a806cd01a60067b81962061f0183e066a01d345ed12f477005902a02ac5e04f84075cd0f4adc1ca57a37a756e068fc19ed6f1074fc193d061ec183d57e4b5073ddea4e94ef003b6a5413f236a0a60eda83805aecea8013e0a90a51750a807c817078ec1a7206ac01b6006899fa01ce807be81d3c07498193a075801b26679491414d16b41b203ad393b88f9ae9ea92c4ba154e00a483a972a07fb148641fec5109041a2f5e436c0da9718041a24973c52b041f84d60f6a4a81a92c51b050e4842810097211051d03c6a5314ac1 0x10fc07215ff949477286ee076f81dbc0a756c06a89bd0cc41aa8101db2075a83a03067e18f423217f806ba109c1d3c071f8006bac18e3074ec1c7d001bb806ed0bfc2e401e60fa1af7fd07cd41bc27fb522101dbb5696f1076e41a7f7250a46eb62c067cc1bf506edc1bb32fe3f5007946c5ba81eff075a9cb419f2068a81ca006898c9d4428106ea419ab072cc1c7d0078c1b1ba0906dd02f81d3606b90306ad0452e00eda84041aa973f073bc18e57f1001cb07ec06ad81d626a6001f2e1e01ac0bb6a406906506606fa41da75e636b0819b706edc38c18e10e2003c41f2d1bf07aac3cc1b70074c81ab806806406506fa01d3a4286a306ce0192207693fad4c24106b8c1ee707d9458db8c1da9067ad7d81d3f7547ef27beda954905d72a951a04007ca46ec1ea707aa83b818c1901801841be407689785857a066801f691616e03fb07c074e81d2e5c1bf406fc1f52638206280ffd2e5262f7419ea001f2407ca06e81ea907a983b83b43b018ad7c1801be3074d41f6113f38f6bf06ffc1b790ad4019ad066bc19e7067a419e196cb43a06a72d0e81076841d29074955f90857658201a75a96c54b052fc36a4ca01329641a06a52d46c1641b50b04ca5042810086250a9632804806684c9904281248001ef807bf06b83841e7d079e838974d406edc197306f56d07cf04d0fb81d2d2818a1)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x418c5804f48b163c1ee506184dd074fa070a41b7d345079a81cfb060dc372e9e0106b06cc81dac074da9ced0ac10532108059a01ba036c3f02f04b6004edf13c2281f407094b07b84183d3700c2a1a201faf1ad06d081929072941bff068fc19ff077cc022713b791281ee0060f0dbf29fad6c10a607eb46adca95068172a6ea127076981832063a329bad6c1ca5eb4b05ca994681125067e405181341ed2211351eb2d7dc1fa672506dc8150842010c1835368373073ec4063948944bc3ad89419f9eca6549041bf6060b0763f074a98f9ad12b0b980060d41f6e4551ea1fe207a1ca418a7073e403b2d4c122207ce41de0074d81d34658bb6bfb22812200728480759c18251d7c818750778c1dad067858860f254a8152b210a05cfc19f506fe58d41bf163606ece0f2d0a81637075b18e18e4b818eea3fb1a8100b07d9c182e38c061986679076d01d202ef6287f0071f15e81d62722062829f725a8110182b07cc81d2f0fda738076bfae281006fc8060a8907d8c71f3126299d4186206c99afc1bfc066e17e81b60631076c18901c782eb00feb84041cfb7eb5756fd061ec1821073f5aa8ee41af9075c41bff66d06ff436190a01074c8ce61aa55281ca9eb5b040146e8186f004079d800c1e7900207ab4007ce07a81cc1bdbbc1c01bf3066bc20ab281b7b06f9c1d3d007a43f46c81820 0x418ab87dc54a04007d23217a266061cd8f01a2b078e527ab06484c76b101db9441a73070d425b107085f8cf068bc4e0017823126507c06f1792dda818720c1db8401a72072818ec1a2a7aa07bf818ba064a81876078b158839d6b81aa853c073f94ce9972c6c1533005d88bc98c1e85dc907fa87a1da01e363d8e41a287a8063f81efc062e019285a2061896841f66061c01c60065d0595ca01c74116b9581dac388500b4315041a39066941e2d077a54cad06c12fe0e10600a6533069e01cbe001b6106c9def490658c4c8023f22b06917307d981cfc061b18d41c361625310658836994a01061b769bad2c1064b02ee9f250e810bc005b88ec89c5bc1c98c41a207a0061c0eb81e2e1c18f6062c0192057a060e818ba061a01fe073f078885a849842205a6763286d60f698a81069f698b2c6c1073c8022423862e07ef5cf01c3b06fcded658b2c6c106198016922223606d16a078a403b6d4c162b067e9de818f007bb95d018aa063e81fe007ef81dfe077a06e81cec06a904c81cf006991aa436990e0196db54a0418300b757e530da6eb5b055ed15290b2005907f48c45941a1407ba81866379063313fc6076901bea6a11189c19f65aa060f8e067b948037290e01077e72bad528107398016213e0651614418633760600c1da106f9d9f81ee724cd802a5d08107498183806ec16980) (cond (Nat.blt j 33) 0x418f8679069a105fc4fe076c01dfe077d81c3c070c9af818fc381828063b818e80ae0c3883b69ce014b607ef802a126d0b807fc46d0e07981ac81d26076b818f6677069997e93f01df4070c01f6133b63edac14670788401d4c881078e952c84281071f41c376b9953cb2b041f2407ca3b6bee2c1edafb9b041dba0da953806a1b2d6c1ca9fb5b07b7f2a281006a48f01989d89882b46a818eb66c068ec35ef4f1070941c2f6b1521078d5efc5074bc1cb177b73e0768ced418fd07ea81ffb77a064ec1ded526d7ec96a05f1a416c3e86a8062a81820076b8027426023a0ab66a07fe5de018e9063ccf4ef2d4e48e418fb87d964a041bfc0c1fa007799ea89543b10b041d2b008f48dc6909c42a069418e6064d818a2214d803b6a441061f59981e210798dc071b549028280c1ff77750ac1f507ca4192b5bb56d77808f0699c19b3078ec1a7d077dc3bd032d0f006f0b556206a9c1ced009bc2988ec20ab07ca0607989b064a96e95b0a065e1dd01ca007fd87d01c6c071981970171734443b802340a523726e23a2380781a2664078d41cef00542000418ec108c88994c818f4061e81ff277123183d652a041a650718d4f9ab01d04ddab9894efdabc18a16b00768c023726b0a2070901ca66a6770063908bc187a5400a123626a062fc54e5070941b732da981de96a8fb542190550b2c6c1 (cond (Nat.blt j 34) 0x100607eec01932e673500622c066f801d24029c0191074c8018c402b8014b07488010a3b2d508641003079940081e700185dd3da0645930620600e0224441d7106fdcc5d50281327540a05cc12d50f019c18f50638d19a60ed06c10789bfb2d0641064856f90fc6dc008badca400dc070dc0152060c801196610036c6a0011a063bc0181aaa005078ec0101e3e0040759c0153073a00141ce90080a0bdbc00287c42b8fd002caf5f8402caf1ea00301de800b078ec0281e64009079dc0201fe900707fa801c1b6000606ea40141be000406f9401018e847c004062ec00c1d7e00207aac02730e42792ad6a30a0c81a727b1681dba6263ec066d8193428511b80206e8819ae076c01ca41a306a98694691dd402782720e32ac0b62436bf641fe007fc83fb58e01241ca8076e0fa81932078b1a8428307af1ad7707731a26ec06a91bb86b8007fe86f82f8380214ff418bf0778c85c1e696bb074bdaf0efc1bb17fe001ff92a92750b31c1ca6581e2a2c1fbb7ae0d8320805db41ab5325410a0419a8069f86a81974002f4a989c86e41d8406e9cef19f01dfd4c1fba0d4db5fb29a810a0a9ea418fa065a86d05c01a7e577071f0007fd06dc1d09c09b8a906e0206e94ee81ca1441e636b5074a41db1078959e81b6b0608419a50669db91da5b991adea4fa0ff01dbd576062e45bcfdc02a326f0ba 0x400830610036400c19790032000c1e7b00310008c01f5077406c5310581801e671dd343a190a013900ca0061d54c00a10e50028018bf01d063900781f82e40074064b800736838800a9064f007c99c2f4078197e01de86fb5b040742e000682fb7aa01a13f012548f0007306c73a862a04006e0f401f074d00443e3fb2c4241001a43b2a0e01001bd6d007828800614e90018436a18a010019403b61dc10040ed216a0018bf01821))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1387 : CC8.value h 1387 = h 5 6 11 := CC8.value_turn h 5 6 11
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v1387]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(1387,false)],[(1385,false)],[(888,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ef00eb9650400ed00ba9670400eb00ba9620400e900ba960040144c8032e194100900c98610401c38c02e6184101c12c00cb7650401002a1d84100000003c10b700987650404c03ee554101100eb9550400cf00b98510400fe0af00987550403c03ed954100d00eb6550402c02e995c1002c4032594c1002bc03259441002b42a002e5954100324008a002a429002e594c10029c02a594c10029402a594410029802dd94810029002dd9401002881fc025d940100398032e5181001c40261d1c1001bc0261d141002f4032d9181001c002e591c1001b802e59141002d8021d5141002d0021d50c1001b4025951c1001ac02595141001a4025950c1001a801d95181001a001d951010019801d9508100300b9835040395009873504031300987330405802e58d4101900965370406801d94d01004008743604000000df04021d0d01001e4032e49010040098727040000001f040261c94100400b9627040000006f0402e588c1004009652504000000cf04025948c10000000bc1007652404006400b432504006200b43210400600094325040780250c84101c0084323040680210c84101800743230405801d0c8410140064325040480190c8c10100064321040380150c84100c004321704028010c84c1008004320504018010c80c10000002bc1000009f040000008f0400001fc1 0x4022bb9641090401a2b953109040227b96210904017eb952109040170985210904026eb43210904026c943210904026a643210904026854321090402670ecb9880402650dcb9880400fb0fea9880400f90fca9880400f70eca9880400f50dca9880400f30eba9880400f10dba9880400ef0cba9880402320fecb680402300fdcb680401eb0ed76580401e90dc76580401e70da765804022b0dcb9480402290cb98480402240dcb6480401bf0d765480401bd0c765480401bb0a765480401b90d765380401b70c765380401b50a765380401f90cb94380400e30cb84380401f20cb64380401ad07654380401f10cb98280401a90d765280401a70c765280401a50a765280401e90cb94280400b90cb74280401e20cb642804017d076542804017b07653280401790d765180401770a76518040175076541804017307653180401b40cb621804016f076521804016d0c7650804016b07654080401690765308040167076520804016507651080405003fb714101200fedc10404003b72dc100e00edcb50403003b7294100a00edc970402003b72541005ec0372e501005e4032ea40100000017c100edc8704006000cba8704078032ea14101c00cba8004018032a610100400ba982040000003f0402ea6001003d002e61d410058803b2d901005800372d881004f8032e9941003c403ee5941) (cond (Nat.blt j 3) 0x76d50ca4100ea32d50ca4100e9ae950ca4100e90ac2e550ca4100e88a8a6150ca4100e80df61d50ca41008abfb72c641008a3b72e86410089bb72d464100cc0cafee59464100cb8ca7ae59464100cb2ea594641007fbb72d0641007f3b725064100dacbf261d5064100c90bfee595064100bc4be2e61cc64100c80beee594c641007cbb72c864100bcae61c864100bd7ee588641008dee6188641009abee548641008f2e614864100bc8bb6e594864100b9a61d0864100ba6e590864100982e550864100baa5950864100aaae60c864100ad4af261cc864100afee58c8641008dae54c864100ca3ed0c864100c9bad0c864100c936d0c864100c8b2d0c864100c82e50c864100bfa610c864100bf2d90c864100bebd50c864100be3950c864100bdad50c864100bd2950c8641005fbfb72c241005f3b72e8241005ebb72d4241007f3b6d9424100a8bb659424100a809efee594241009f89e7ae594241009f32a594241009eaea594241005b3b72d0241006fae615024100ae49aa61d50241009c89b6e5950241009c09aee594c241009a6e590c24100782e550c241004fbb72c8241006f3ae54824100998986e5948241008fee5908241006dae54c824100aa3ed0c824100a9bad0c824100a932d0c824100a8ae50c824100a83950c8241009fad50c8241004a3b72c4241008c88b6e5944241 0x404b1462e9875490404af460d9875490404ad43eb98754904033aedc65490403bcfeb6549040462ed96549040460ec9654904043edc9654904043c437fb9654904043a435eb96549040438433db96549040436ba96549040373b9865490403f6326edc97390403ff324edc87390403fd424ed987390403fb422fb987390403f9420eb987390403f73fedb987390403663fcb9876390404693fab9875390404223fdeb965390402f4fedcb290402f2edcba2904033c3f2b9876290402eeedcb5290402ecedc952904043b3ecb9875290403f4ed965290403f23edfb965290403f03ebeb965290403eeba9652904032bb9865290402beedcb4290402bcedc94290403bcb9874290403bffb964290403bdeb964290402ffb9864290402fe3b498764290404213b298754290403ba3b5b9654290402acedcb3290403a53ace9873290403a33aad9873290403a13a8b9873290403abeb963290402edb9863290402ec3a298763290403ef3a098753290403a83a3b9653290403eefeb43290403ecedb43290403eaecb43290403e8ec943290403e6eb943290403e4ba943290403e2b9843290403e036e98743290403befb643290403bceb643290403badb643290403b8ea643290403b6ba643290403b4367b9643290403b22a998643290403b0fe543290403aefb543290403aceb543290403aa)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015bdce190a81016857990dd94a81017910dd50a81015ea5972c6c1017810cb2c6c1015d95c6596e86c1015be58ae86c1015b6592d46c1015ae58ad46c1016d90cad46c10159e58ad06c1016c90cad06c1014fa61ec86c101599586596c86c1014fe592c86c1012da552c86c1014ee58ec86c1012ca54ec86c1014de58ac86c1011e618a546c1013ea0ca546c1015f90ca546c1014aa1ca506c1011c618a506c1013ca0ca506c1015cd4921d6486c1013ed48a1ce486c1011a618e486c1011c214e486c1013f21e54c681013ea1e588681013920e588681013da1e548681013d21e508681013adce194681014fdd61886810139dce188681014edd61086810138dce108681014e90c9946c1013c25972c2c1014d90cb2c2c1013b139e596e82c1010fa54ae82c1014c10cad42c101399386596c82c1010e254ec82c1010da546c82c10109a146c82c1010ca54ec42c1010c254ac42c1011f20c6482c1012ba1e508281012b21e504281013f10c9442c100e9bfb72ea4100e93fb72a64100e8bfb72d64100e83b72e964100dfbfb71964100df3b729964101298debb7259641012911fffae59641012891f7b6e5964101283faa59641011fbb2a59641011f372a59641011ebeea59641011e3aea5964100dabfb72d24100da3b72e924100ec91a2e61d924100d93b72d524100d8bb7255241 0x101aa261ed92c101a9a61ed52c101aa65ae9528101bc61d6a52c101bbda821d6612c101bb59fa1d6592c1019d61f658e81019ce1f654e8101b9e1d72cec1019be1f258e81019b61f2d4e81019ae1f254e81019a61f194e810199e1f2d0e81019961f250e810198e1f190e81019859a261ed4ec1018fd99a61ed0ec1019b99a6596d0ec1018ee1ea58e81018e61ea54e81018de1e994e81018d61ea50e81018ce1e990e81016898e21da50ec101a958da1d650ec1015f619650ec1018ad8ca1e590e81018a58c21e550e81019f5d6190e81014ab72bacac1014a3727acac10149b72f94ac1018aee5b94ac1018ba5972cac1017ee1cf2cac1019ca50f2cac1019c210f2cac1019b990f2cac1019b150f2cac1019a2132d8a81018817ee596e8ac1017e6592e8ac10199190ee8ac1017d6592d4ac1017ce58ed4ac1018fa50ed4ac1018f190ed4ac1017c97b6596d0ac1017ae592d0ac1017a658ed0ac10158254ed0ac10179658eccac1018c10ee94a81016d61cea4ac1018b210ea4ac1018a990e94ac1018a10ea18a81018990ea54a81016ad6ca1ce58ac10188a10e58ac1016ba1d254ac1013d619254ac10168d6aa1ce54ac1017ea10e54ac1013c169a1da50ac1017cd6921d650ac1013ae19650ac1015e56821ce50ac10139e18e50ac1013ba14e50ac1015cdce194a810179dd6190a81) (cond (Nat.blt j 7) 0x406b8dcaeb6b0406b6dc8eb6b0406b4dc7eb6b0406b2dc8e96b0400608b63b2da8101abb73aa5a8101be1eba61f6dac101ff2a372da8101fea9f72da8101fe1bca1f72da8101bc21f725a8101bba1f6a5a8101fc9bb2a1f2dac101fc1ba9e8261f2dac101ba21f2a5a8101b99df261ee9ac101bf36dbf96c101e89df6e5bf96c1019d3b73ed6c101dfba5bed6c101df325bed6c101bcbadbe96c101de1dcee5bb16c1019ab72bad6c1019a3727ad6c10199b723ad6c10199371fad6c101ecf21fad6c10198371bad6c101dab65bad6c101da325bad6c101d9aa5bad6c1018e372fa96c101d8b65ba96c101d81ceee5ba96c101e8ea1f6d6c101e85cca61f6d6c101cea5b72d68101df61f72568101dee1f6a568101cd2a5b2d6c101dddca261ee96c101893b73ed2c101a9ad97ed2c101cb2597ed2c101c96e5bd52c1017f372fad2c1017eb727ad2c1017e3723ad2c101be261fad2c1019e2d97ad2c101bfa597ad2c1017c372f952c1017bb727952c1017b3723952c1017ab71f952c101bbee5b952c101ba261f6d2c101cd61d76d2c101cce1d7652c101b8a61f552c101cbe1d72d2c101ba25972d2c10189a1db252c101cb6a32e528101cae9f2e528101ca61f2e528101c92a32d928101c8a9f2d928101c821f2d928101ae1ace596e92c101ad9ac6596e52c101ad1abe596e12c1 (cond (Nat.blt j 8) 0x5577a4eb47343522d00eba950418ac0feb9480403fae9010619da807a054e00730c5d21ffad28106100187c5ba072070001a01853bd6941901819c400ec3919139018a80c9742805fe93ec18a50618879508d1adcb5bedbad7fd4e58fd79d4c429cc820106c7bf12e12000a743406d50842415a9f2552810764218041883f729e014af0fd0ad07900c85440432190e010ca9648043210c2015fd003803f7262010fec98805cc90e99f1cb0f98036e618100fdb94043f6e52010fdb9880403f6e1010fd9848052c10f0fe8fc07c93a12f8182d87fdb4a046c46bc036d51414f27f6d281c9fdb5a0466e46b4061e14898a13e92da1f25528151ea03fb21e01392b9cb81e83f618e01d86eb5b04b007a4183d3f14354634a747f4254845a163357b1e30752108044e8a56607a0c86528040007321204d0753218043e1c860134e4ab00eb645061f250a810c86538041b83f721e010018323a80fc9638043f2592014e0076430804b0763208055981cc84201199fd1bc1d508601eb4210906e50842411200fc94280405b8eb54309043f2552010ae0179d78c3f250e010fa01bcbb73faec101bc3b73eeac101bbbb73ee6c1001861edfcb9a0406eadcaeb9b040060f76bb2e681001a7b7f2628101b9372ba62c1001976bb2628101b8373ae628101badafb73aa628101af3b73edac101c9a1ffb1a81 0x132f00589c81ec11a829428d2468084884801dd3d93a09f12e12a01d84a801610a34657210bd0fdc8480481419220c96428041876098c4a9c9cc3807bc78dac558c52af27b47b77126d2fd01c063210804a9438818ef01180998be188bfad0864100b4213046f97989b8ae0af018ec0bc062bc2fc890043d2630648444e92650cbe4bd54ad3e49847e42c02f14effad4ca4152877c16e7382665a63fe0a6678062b4ae80063fc18f9541c89fc7ed5840060dc02d948c12e77734c018c850100532100418a600653130407cc7fe4eb4b977776f33d062919cc18a83231818f935008f2e3004c1e2c5e93a9db8cf018a777667232214c41ff4f326063e029cc860125be4c9dcac1c50cdbbc8e42ac7a7c963a041a9284ba52a05242b4d601399dc99b8c891f1cb1cf1f88356227a1e2e542109058942b404e477066c3205a66367387285cf882b00479729061b819104f11bb295ac02d90cc112e400127543fae62014e0332061f5db19a0be1bc0bf91d9c98186b4ae061e5d905c1ef1fcc1a10a9b992063b81d0842010a7421805f076321807ad484241ea52109053a53ecb8c32590e0187c964a069f2592813fc53407a6b2b6e62810ca8438045a84b52b0432108601c8db64a046ac3fd4ec06b40cba878043faea201234428012bdced8dcbad5c5885eac806e7236f3421650b04eb01d800f3)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x12e10a022907c063e17dcd1eb23f4ff56b061b8299fddf9dee419ab6356336e362b0e51695e3120304896c41e02a1952012803b2a4417750ea954805de818e9dcafb5b07a9bed6c187ca54a044c323aa5a81c8ea64a06ea590a415fa0bf006f53d43e01c95856d41977064d0addae42ed6e437218e015be060804f98818a83fcbd97801d47f818ed5ec0dc8438053841e87fd612a0dc87180723a5528100ec86504fe9a953eb2b07213acac16c2a10860132a325528124032a59810ca954807aa7ed6c1083c17bc02832990e01a64eb2b0773fa9a81005801a4372a1e012eb0018a51e0dc6fb5b04372592010dc64380579401a657e0658018fd2a06a21285f40e92e05aa7c7a12f82a03d06a1790025908c100ec955046ebb254c241076431804ae2a3725a81543b21b07fac84241c94eb2b07257acac1c64eb2b0437250e01439521a07b14842411c0329d941a64c52b04af436990e010fda878076bfb1a8100032a1c0134acb2a7ad6c1005c02cc6cb21bad6c10be0710bd5ad1a50d86438045a02fc3fb61e01005b11c8b00dc984053944ac4a538d58d3fd3c528ca94192756f0a10c87428047c87c01879264262dcfe98a055e403ad51410e10a81ac17e13007c5264be7a67787686645ac0ea685d0285ba29f210e810a233b0feca7804291a8b2ba592810a40f900ca9530437290e01 0x4d9849c79cac02a019ad7a663e5e45e22fa601d5082011f01a17b307b22151fc485d502811f10a016a13e1e30c97218059b419e70a8653806e60842410dc82180480773780a0a7c653a046d82b9700dca640448723a58a81a6c642a072a3adac17e187a621a042e002611a406688c0fec638048918f250a8163c952a046d8b89ef900be061f110da65a942a043a430ea0124d45436994e0154023a6325ee5e03740639819f60619802e5d1c117c067cc19b03330f227b063816b55ed8a46f16bc5b419dafc1d5042017700a75408041976675065e3257ad2c17f463e0f51b81a97286f87206ee6ec0dc8328042a194a010d865280437214a0144684d80da0d99beb71bed2c12b5ec942190418620622a2a7dc95a042bde0feda780763fb1a810fd872804700a9646072a7ad2c1da6eb4b043fb29a011a9972d2c1021ea50a8165a943a042c036994a010b000888ab9aa1ce819631652640e123e06bc8e943a07217ad2c10dc872804198e0a8540805ca1506813c29c8420100dc9640773fa5a81a7c652a049f7a57ed2c1fe94109042c8032a50c1ca8e95b061ea5068106a002c81847d4589473197ad2c1145d0595b91af1aa832a50e010ca65280437194a0114806300197c772173fb421090459032a50a015eeea9fb4b0432994e010dc653806997ad2c17001e712a3215eb5bf06684193e) (cond (Nat.blt j 12) 0x429c2e88a8fc4fbc2accfc2b03b4cb42b44ec3a82b82bc2c02d82c42c82cc2d02e42d40069b1eb08fc14c8420100ae0187606498eab6ebad2c1061c58acae489819f67736f53ab1fa621753852fd0a4394006706190ea17b0187262a067d5dc8ea819f716b1756b86b638490ae03b48943bc7143dc3fdca95eb4b043912fd2f432a54e010ec0e247277c12800b9433048d438c39c3a400dc864804b18f0b221b4b50019356b200ca8600432a1920100dc86404021950410e40ad65ca94a055ba94219052b806ab06284186759a060dcded6fc18655fd13e5af23d24037218810dc8658069f721a81079daeb98a041a8036a1981865a94b041a4372a1a0107c481ec06a3060fce06781cf5c9dee44d892982c63b31f01c28b23ad0e814aa06c328541a04b221c8eb42a048615028158067e060e89113066edce0d060a84c56881a2a1637280c83fa4a61ebc86eb4b04027a67c060e07865cb4b0402194c810dc8538046e819b80626fd7fb005321305cf9cb8e903ac7941e060bf0771310a507a07e07b015ec8a59dc19e8675060cc03b2d0c11418223665aa060c17a0da04cc5c87a87d85987e42a0029d4d014c2882acd063384ba997192c1caeb98a04ecc39c0270066f44955d84bc6cc182e063f018f76686245f65f45b23aa068b01a2a067f99e19d0187c0679c025d0d01c97eb4b056368 0x1013a1390196a062b818ac3c0068b0cacff4ffc1a88801a24067ad9dcfb59bc37260a01cb42109041ab74e54e14630659c18b766363f3ab060ed8f418e5187219f53261b2d4a8146600862160492310faba865490428836a18601001a253f82a95243f60631f92a82374e04bc43e065881a41926062c818a463e63a063819e134622b817a1c19fd3e6668060d98e002e500c1521b40b04c63cb52a06a32d4a81269f718e8107b0f200fc018ac634062e99c90f0d2b2174064819b01836068fc3b258e011f02ffb25524100dca7204aaea3254a810ed0760da85280436a0860107c821940b06a17252c1fec94090402f43e82794f43e6068d47a48dc463e2782274b04b242e1e70dc96380418a11ae62f6290a3062bc5a199c32a58e0100bc4f8cf94f9c8d18ec1a321e6062bc193f1b0064ec03ae114107d0bb6803ae9141379062a598cd6f16ef6818e7dcfeb9a047a597fad281dcfeb8a0773faea81dcfeb6a069ffada810dc953805dc18f803d94d01061f42b83fc3e9d4e017ae060b801cc840107c0f63208049a43cc29002e30679018a1064c4ed4d061f58dcdb402d950c117b2250688c2b41bc1a217203b662c1b71a1064b018f476c3fe250b10b801d4c9010753208048dc29d4ca010753108047c81aa8060a01862004310104a9462302717750aa0ab0086522042ac0214c801)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x11c1872066f018340c5f57068301eea3250e8101690bec1860066c16a01b3a06206042c00a7324052ee17250e811ab1a8728531a04042e6fa17217106b952a88e003b61941d8ec96a07597ad2c10a6a8c953a052b836a0ca011a1da8eb6b04182c1711a3a7d652a040062d01b2e4e657c06698230b23f26e0c1c80066b4bc92dc18ff001a7b0b900fb545041ab87b73f7062c419a32c1b2b4e357557937706795aedac52cdbbc31d5020112d0a76438041b252aa2ab063ef71fed6c10a87218041b5085f2ec26706bcc5bdddcd12d13b12c0c5a36a3a5ac1481f419419c0323287cdc00197c062a8c85502c12345712630675733ef066f5dcc1967dc7f96b04196857400fb945041b2136d264063f49a8cb419372fed2c100feb43046c83dd086c42c10f45818e2123166a86cb1b044c431cbefb6be5ac11ea4c000dca70069f725a81a7c943a04fa80544e00258c9410e0daec96a0418e15002188401541ac0069883a43e002d9514100fb64505ab50c59d418fb00fba95050c8b8c1af02ee2ec060f8ee06f818f4421cb0b0597710a81ecafb9b043b594e01183b2a1e010eda87804032a19c1edafb6b044c03f0047747912fca9fb4b07b7f29a8100b984f46a11d80423062fd99c18ed6a567f069c81aa255f0605bb27ed2c12e01a585c942a06a3250a81121442a818ae5c02148481 0x69db6d2c10b43370a731080419614004ee37f76a7ea37d73c3b800b94230419a77b94b91fb00874210435d086016ab3f5069f12e41b380095427041976068d1d90e9818f67a0ed7fb4b06a532cac10ed751805d76a528175dc94a07b6bee6c1570942cb0b04032509410b7538536921cb0b049b41cdfbc1a271a4315420a061972cac10763108048bd9a8006ae81a3506ca8026151c17b8009842304306c36a2ee673729dc8fb4b048b419744a6079001af006ddd4b41b26009754704025d08c15bd5bf5e3068bd0fd185cc5cccf84d94afccd81d88420154187a065c0e8070753723a4063892903c037250a011f30629cd88300c8652046b42a81b86e86f800619459d4ac37218a01067c18d89941cb0b040068a0196a06f47e2b707037a43a5b832f061d019e206d067916f0cf8186206bec1b6e206bc1d84dc1d1180590bcd64f01211a91e100dc870046f46aaa1b2d2c11be728641a049b54d85eb4b0419320d8532804c9504281001a210658c1a11dcac1bec19bd060ec1b673b3da7eb6b044c0036a1c01267113fc021950c10679045b60da85380400f517e0b83ea172d2c10a01311d1001afb42c067e96a933210619819b47d6b8cc01aef066e01801b600097431041b244f73ab4e7723061bc18632e02e1061f4187b17a439077dc8f96b051b91906985ec6a9a0fed98807657ad2c1) (cond (Nat.blt j 16) 0x428419c1b40061a55fc18bb1276377bf068ac183d0678c186b0076540047dc1ec8921932cac107b5ed067cc8a429d4c6017280a00af0002e484c1943b21b05bd57843f4187906ac5be42b039c2b81f47cdb84da86944c109c9a802a10a3060e019b60648818201306ba26906afbb6a50a4173d0da951804000a9425055c0ba1099d72a528184ca92a04371d4601723018d0b3403720dca84804720942028b00dc86605932a4a812e401ab5eac19f7063d418e51e50638c7e72bee62815d175da84a04036a108100864320610e486c100d864506ea4842411bf2eda64cb2b075fb29a810fed758041c04b5936a4a810ed6438040060b0d0ae48efddf9eb07b019ea7aa060a29db2d2c10d6421804bd7b3ee6281199f418e52036a10e0165da84a056e43fb59601d6ec84a040069f01a686fe76da84a041973a84cb2b0405256418213b63b4773066fdfc4215086010a27a03ee4f000dc87405e84dd803f6d0c14e84f03290e206db4186c06dbdb8952e2441dc197e009543704e0699c182f16e57f0086423041ccd9ca1ff1a80da85180436a19601658421a041a71068f5460c82816f2d76fb4b0419670fd751806a0f2cac175da83a040229d76d2c1068e029d44201065e406b610197c070185f29f614e811f201ad1fb8e85d81db81b3d5680a4060801a38067d94e10868106d1791f0 (cond (Nat.blt j 17) 0x1d84eb2b0418eca5d843a04294c8601001c32060dc18294a55a724dec1c22139065b4015084010a8521807617acac10b606ff56996e0980500da876044cc2e4188021d904106aa05068c84a429c2e438c2e81afc06ca81af6063902ef5dbad2c12220bd0a30be001c2b47e5a000dc87204dcc2c41bfa5a123b5b1069b5fd41a7b5b3149bc4c5712f6290098531045919f1b88036d094100eb42505185b001bac06fe818f933a47957b0ad2375ad069a5fc41a7706ff03d16bc2071b418e94605b93f633106f46f06e06b32106d06973707a001c2506fe418f8511e15e82b0c84af16b01a687f0069d8182e5ae062a819f269890c8058018bc16a06bd0ee0d290fc1a0fd41e76a7acac1ca9eb2b0419fe7360da9438041a6d0ec0d7310806a53acac16290ec00d753404673475d864a04be219328ac10019e9161062cd5cd68c1a3f7e7069b4182546f7ff6b16b373d3a32f61be1a623917700feca504b9072e52e6d8ea96a04006fbc1a62176a95cb4b057bd6ae1ea54a812a60b9068b363b29a8106ba436194e016a8001be40fb0f906fa018e732857d070ecb42e3e4081f82b57ec7b0006de55f01c3a42d3e306f9c18e6007643404c9890be0d76438041be70bf075781bc1c01800194c5c10086430061b594e8106522006426927d001bed0098431042901a81c00574b94310906610c4241 0x106d9c290588ad4590dc9eb40071cc187c418a9380e880071c8187b061b53a41ab95ff133063ad7ac1b4efc3f57b52c0187d0edb988050958a81c6576e06dc81b3e48a9912c3e2132c8681205ec3e05e43fc3e44b54610828106d88014c4081feb420907b6d082416610a6069bc0210c4010fd0da8318043fc0241c69061c818644e006ac17d84a818e25e20f406b997d0183806af82064c066204b6378001c68061c57d5299d941b350618d2fc876dc84a041aae128063817803c82b81ae43225f2060d81abc063b99a99a0698192206ce81cc676a137135ba9420904025080c176ca94a07b2a48241001c62060f41aa95ef123062ed6f57b4183106adc186f061ac8a48a818bd1ea001c61061a8183c4b806aa17b848818ba5ba0ec5bc0d1fd7b0183006ad8186e5fc064e01868063a01c350743794350a4069819902886805b018fc06cd04bc4c5d908a08a418bc1e901cf41b2f071801869060ed2dc1aa75ed121062e56e43ad6ec1ca9063ac02e5094147d5fa064d81866063981c330feda8804ba80372a0011af1680bca76cb3b04dd10c01f41a3b001c330096427041a710638d79d1e0295086010fa0618818344b05b250e98fb56d018640fedb9804192fedb210904dc9454a2e30feda580697721281670105e10a49a46a01c81d1991df82a190e01a86c92b040072cc3a43c1dfc1ae3))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x61ea5528106ea019b03ebda9eb5b0419253e80da96480419a6001c687b306bd41af346206a9dafc5073bd0cc1aab2818f72dec45f90c5482c1531b20b04f925b2d4e8106688ef528c18f63b9001ba906e8402d480c1fe52109072fad4a8100feb550406e8063e818ea06be8026c67b4f13b3001c3c0728c1c771c192a061f818ac62e06ba93e81876061c81af818032d4901069ec19e721ffddfc1b7906dec1ba36f3060941823063ec02d080c15fa0dc870804e80182b0610602b512f1ab3819670e56a36a17c3986fde8eea54ca4116f7bc16d001c37071f98a4187906b94186d06bcc18ab061dc6b4187f00b754304187006ce18a818a6069b09073a1cd9a819f86f07990a10d04069a018f6188d1bc9bb89809959d29f658e8106dcd3a4ca002d484c13aa2b023523d001c7a0628c18754f1181ce567b069a59f46e478d0c5cd4de1ccd094b850b81879064d41b294fd737071ba9d72d2c12ba107acba4690c946d468800738d9e41a6767b1b71e142f731423061cc1abf071e018a1066c418f100b4210048f48988940081ce1677069959e46d46fd0b41931071d8187f061c53b57bccc41c4dd8f8c1fc2880071d5880187006af0186406ba818a014187e4ec429622063f01c67136063b97b81c0480f881af211f3b06c1cd9601bc1b761bad2c108193b3c2f19dd9d43b06cc192f 0x5ab54e019e35364ee0668c197d06ecc1a21067e419f7072a17b484290fca87804032a1c81401c235655775e51f74200ca6548051901a044ef067b93b918f236a5a8112152b3ff2e500feca704cfc00703f05f106fadbec1b3d56d1819e93ec3f3207240066901d660748c192e0bc6e6066c9990889a981bac067c97b019f0067e81976064c88c819ae6e4b53cb2b07b6d4ca41070cc1c2b5ae622064a81c315f66ec0610b4062207ba96329041b0fb17b57fdab41be76f706ce55a41b3f43dba521090419e43e73ee5bcd8ea64a0613294a810d8421804006e9019f2065f01d3e073edb67e067a019ea065b81924070ad2ccf5a0067890e10ddba83d85912e4fd03e90d03d41b3a3352ba01a06fed5ec0372e9010dc9548050d41b374315f70feca8804190bec9fb5b0658f2cac1066f07f50c4057d073801cf700b9421048068a3b2c84241070ac1bf306d8c1b29573070a43fb6da010dc9848053f95f50b76ebb1ac1066a13ed2cd5980372e981073b01967065850a81b2d3ed67106ddc19b587a964a057b019e0001cb843c4f84b0074e41965074dc197706eb41b75065cc1baf7bd0c18f76ad7b71c297b6d4c641201f9780006c841aff35bac192d061e56941bb100fecb504fe9243100cb5260772ff96c1001bf806fd819676a77b1074ac02d4c9410ca87180421d0860166a1ed52c1) (cond (Nat.blt j 21) 0x4192b06f9c1bab0e0070ec1b7d7f5072bc1bb9064bc1b2d52a2419235bb13f4634644b11ea52d4ac1a96b52b050ac18a17afba621090763ae528184ca62a041d000ba070d56093d80072a01bb206c9948c1ced073e58a81a8006e8c1c65063f54f1394cac0076d81ba20719018fc53b06ef81cb0072987068c81a30074cd4cc1bf4116a019ae063e819ee070e93913f41b3632adcafb9b05fad7ed3e01a35ba8e54b040074c01c21076d419f34670dca64805cc81ee9972cac107599fec0072a01db0067b01bb8074c41bec73c00764320431d90e0146bb6421090419b377b075895b93996a42bc19bb243d81beb5b50f517f068e45f90c450c1ba14610a27310a3a95cb2b051e86a9799ef91f91f45800076ac19e77377790c19b1072941ce000edca1055f17a90bc8b95911f05240feb52090403ad49410a04671fc060bc0068c9cc819ac57843306dd81be2feb6429056a5dcd7dc60689fed48424118186c531fea9529044c80068b90bc1c7a0768819be5b013243a4731777b416617fba95209050901e8183f1f6001da0066f10b9152dc8eb54a050fad50c424143e1f3a95eb2b050b18e54868164ca52a052001d25701d6c0097327041cfa074801c63071801c3e066bc193d064ec193762f5bbb932109041c374e5075c81d700c73218052cc1be10097424041d2b00c753404dec1ce2 0x10eda96807b7f2ea81fcb2109059372ca8122c23033a019adee430738c1c3706fe43cc1a7f66f069ec03ee9941076fd7e1d901c204e006ad1b803d407b7065941961067cc1c25074841aa5097dc1963065e56a0006ff81e1af80078a57b15d0019084c1070b81b7006f901b665f632306480dd00071cd6801d7a5ea002b41bf006fc81c2e0e8071127072881be4060f040897b27f04a7067c01c20001d660659403299081441d7500490186d076e01cb1065a41bf700dca84052d89b5adaa5b2cac106db4196b4a57a306d8c19ef56c0e07f30ee72987db94a0419644a54f2066063902e9886d42c17e5001a7a070981bea0ff071e81bbc060d01c38061a01db3072b0196400db98204ac41a77069d41823a6421090402ea594100ea965054e3e948424100a5213041bf206fb97d9a819fbae88424147b53087d964a05f8956644e80b0d8eb64a040074d4193406ff01be00f5071c01bb2060a81c2e060f81da9071e0014840410065427041ca0064e15dc036e610100a6540061f2992814432e9920187ba64a041b2d064a4036e1c81063a12f94dc8064c19d13e83fae1e01529dcbfeab0487ea064cbfa9442410708432d0c601b8ea94a0650e946c1001bb1064841bed06e8dfec1bff5e1469101fcbd8ea54a0652e94a81521001b22521ba0b0418fd84cb52a053c99913f800748018ff)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41b700798c1cfe748652a04bd819a5a86cb5b041c2c1ea952cb1b040219094123a1340086213050b998ea0b2c6c14a542e00da86405cf6a0a8153b0fed738049bc9c00077c5a3dff03881e250c45a3069d81908420100d072a81de1070e81d35074cc1aa4069c01d2d62e5a812b06df908d489fc00077b97302fc1e227f91b962b2c45a7054210804187c069e81caa06be10d4842811d3e05818f53fc05097f61b6201deb0bc077fc1ca6076f58a01b64942b21b041b613fe0764208041b3200754260650ac42c15f706fe81b3c358e12d01b763eb62606a981a7c061e818aa662ba95219061b2a56814f13f606bc12e81ca23f8001d3b070f45901af7078b018b72e0001e60202079a0193806d995d418b416406bd81afe070f00075f07078fc1a7d06af588400c84081061d0ad402e548c1068b43073dc1d35081ab9631100068d81bbe073880076e16e93a84f81ce10bd064ec1c3706df40070c13c136f07b806c9818e4001c650709c1b6f069c57ec0070b93b8a95ef01b6a439210a057e6a4b2c6c1060e80076e1148f5f8069941c7506b8cb06acc1a3b060942a53d01dec10196d06dd419ff070c4ce188c1c2b4eb2a27bb12c7b92350ac4fc521cb0b042cd9f8564dc52a04d848dc0201ab006b801c20073ec1cf976c073cd2d41abc06ad93cc3c41c284e87b8129a9dcb5a072a7ed6c1 0x106ef019f606ae019c1c7e0741a8676575075f9ae09a94abb65486415bb21aa41c2306fec1befd8eb54a04bbd5b128a10b2c6c14f84a0a7d953a069f610a8186cb54a058e549c19f8071e819ba728651a048d41b001a06b04b0074901d2806f9019260a32108041a99c0786c954a0437218601478008621104369d0a014ee06a6354775b606c2e306dd7ec86a0404690da864805c474a3d862a043fb68e010019210648c1bad0054213040077c01ebb43b67506bd41aeb063a41d3707707806a8dac440dc874805ff8187053b210a041b7d001db807ae19c81ae8063981d5ab819c1ae0073c01b600758019f85f45ec06c8972d180a0a74308047070cc1ba706a9c014840010852108041d35064c41b79a74cb2b041868a85cb2b04fc559036a1520167a4664bd001de607ac59ac18bf06d069e57941e74074bd3328066dd4070fdd2a18a81300077901daf07abd9a41abf062f41b1a94026190c1436060d17841a81a76062d01e69741ab6072d81ce65aa0a42108057850d88428170193206dd3fad8864106deffad4864106db9ab01d28321d32cac1863cb2b04c9819ae2c36a18e01070d50ee58b2c6c1862cb1b054d818a766d0eda438055c293618a8162c001db707a898f01ab2062c1f46a678781a6a441aaa072e81b28072a01cac0042102041d904201316d01af6069f818fe63806d910) (cond (Nat.blt j 25) 0x4ec1b901c295c025508810768149029d50a0107ab002e5514106fd250ad02c10ea375536071fc1ce3edb4219041ce609ca81b64062981ae26ee070e1b81fd9cd00681ab9075cc206d8c18a506b85bb41c37538070b41c3d7f53e3061fd7c4fb4ab55b41de16fb3ee297fd4f8e01937206ae01d6e075c98fd9949951e8cc886ec065c13ca1976d2c106d4e407006e0b81bb7ee62816f800ed86405977252810ed65280405370b64e00b501206ac41be9075ad8e01c27070dc1c353bb061dd7a4a955941db96f35f7ed942190455354be32b3e4a84cb1b04ca1906814e23a73b252d3b0062b14ca106c1075c404b9a7d943a05394ede9f6196815612303a4001eb206963006fec1d3b09be43001b32060d1af01c36001e3606706fe41bf1075841eb006fcc01d9098137744192e6ba101bb0942b51b041d3100b95130419aa001d35064adadc1c2d070c41eac07998192d06306fbc1dba62a6e9a8cb54a04bf52c040098641041927481e6a7b30ae4ae070942c14981ca96e3942cb1b056e0007aa01d316b3070b61f2d5281532070a12807a7cb54a050d54881ba3115a83061f65b2d52817ae5ae6be001eed067941bf306e9c193d43b6bd001de1972c6c123f0678c06ac66200a7424059814b819ff0728419e1248f41d00078957f588c1be8074a01be607bb01be0074c01d6e06f881e390ac (cond (Nat.blt j 26) 0x47d47e49cdff0fadbf59bbb1bed6c1d8ec64a04007c881f6d337066bc19a73b306f8c1d37074d54cc1df50e00ee2b5073ec60ed207300079f81eb3075901e2606af9ae9ed01eed061f0187ea7db94a043c1885bc43729c60107db002a1c481401def068e41f342c19ab137074cc4e01b63077c41cf7296994bc2f03a85073ccebea1b2cac10e82b0438621a04c614828114000b920306486c82c136a0743108041a7c2682aaa8cb53a04006d881b3473a0649988c0074dcdc82079d81b630648c1de72696a87b123a386b17bc0074d9d994917b95ec1aa41ab080081e7206cfc7981de5001d3406cc01ca67dcd885ff064881de41331e584dc52a05ebc0074c81d2207ca8197436d1dd894817a95dc192c84c652a041ca3fb62109041aa2621cb0b041e3584dc62a0590ed8438040075e81cfc07c901dbc078d01aa4eb621090419255e3dcfb98a052c5e92e1394ac123b001e7707af4513607cf03b59bdbfda9f650842411330a513400b9547041d72060f83fb6520107bb81cf5073f41c7f07aa018714340659419676693602634f356a01dd86077b81d3e07491db87f81b6e06ca81b24062c01ba607cc9be1ba4ed41c6607bad9c81c68070b81c28757f253218a81075d559bf25086414fc65dcb4a0418355613cfcbb7f25a81626001e6e0e407ad01de107f66607d07ba01ea2070ada0ed 0x107ef41bf907d3e484dc92a059e90b8cb819ee3a0952cb0b058f8ad01a7943001fd8f9c39402190841070ec2a18860107ba4032a19416753b54be6a04e001fc9189691bbc1da2079901afc6f8071881c645e76a85706a012b00fdca4044a433bc6603e20e026f3e8070e41c3767400d8644059a59d0da11c59dcec89d19f59fc0067a50e148681075c00075f41e3f06bddbcc1b79074bd50ec82c1843b20b042e82fced93cd5a57800075e81e3c06bd1bc06c81fa86e907ed1af81e26077b0193a113ca9f659281062e569419a106dec2f41c31060a4182ba7dc64a05180196e06dd0007cd81937075dc1f7d23307e948d81ef87e70d2c96f1dd41b7306006bbc196d0789c1d69067841898d50a8dc64a041ae8001f3407ba019350779c1c3707e841fa36e407dec8c48d01ef648bc01d73075d460749c1c73064fc56e25632a56b306ddc264ec00062c990ec86c10b26802d50d412a0001d71064ec1e3306badca81b7d06ba5fd41e216b366b2a3273274001f2f07aa9f810c019300fd075c01e3206ba9ca41f7622c07df88bc1ef107df01de2070c81e673ef307079e01cee06ba01bee06fe1ac82a50c60100a94320418ac431650b0402a10d8162a0a8310805a541a6501ef0192a065801d6a07985add4e0e9418a8a8c964a06a31952813a9065c01bee064d88d81b6a079b81e20077e01830)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x10709c19370729c1ca50728c18b3062ac909ef5af0dc5bc01c1af81d7d2e31f1060d41831060ad499bc47c0006ee81c7a2f5101be646d060c818ac0eda718043b6592010a87ec069f07b80071dd2bc187906f62c7ef2bf069ec1d436a1c6010a8431806a3659281001e35064bc1c7b07ca81c7d0628c1eba071fc18ab071e41bb57e906ecc1833066ecd071cc19b92ee0ea964805da494aa061d08841a9ba189cbb076ad7b307a6ab5673fd00a8432057912d9bc403fb25c166d060f81bf0dae964a041e6f0da4218041db0a4c952a040060b81f27066a81870079b1dc5fa81dae0763f784a952a041d8aa407bc060d90f5a953d419a8060eaa3715281079a5f8d9dc2b429e1372ca811b7074a80078a41c6d07bf01eae071cc187f071bc1bf306e9c1c770609c19776a833d6bc2daa953e90ea643805acc03aa590100da96405cec27b64f16a64ef001ba50608c37ff2a56a56b96b14a4dafeb9a04a996d4007aa1edc183953667073d6a53ec529964eb2b052bd7d4007db81fb526b07ef49b81f306fe07fa5bcc1fbb078841c6f071c41e3b077cc6f41fe306ffc1daf079c41b291e772506c00b9846055070f8cb81be8066c01be67a067f075f9bedef81bb04a5932cac10d1d4ced9642905490ba92e1ce08e01834001dab071ac1cfd0b67ad27d199a43067d4ee803254941430001c6927b 0x41d7c078d81daa33e0659836a10a015f566c060a41d796f206ccc007f941878078981ee806e808f828360096421041ffd07ad41cb50a0a53ac1fee06c8c365086010a94218043250860100d96440402a5910100c9644041b757276b8065841a27067fc1ca507085dc01bfd07c9418e7062c41e2d5340789d39dffc007db41fb31e30fb22c0a0c81c6e0f77f30a0d01c60071c81e70079881eaa073814071a01c66071901a66068f81dfe060a87d0f077c07d41dee070801eae060b81db4381cb0072b978039d3981c260c19ee067b12985fc2d9aac1ca26bc0bf06c88232b0e04764390e9495d80078e59102e82942e59880060b01dfc061b01dae073e8384388a141b3e32a0ab065e83904ec5f4db18072817aa132d4e810a74318058fe9f721281012842fc290c420106acc1c7ba4d963a0436a1d2010feda4805788006b8c1ca3078bc0190c4c10a02ff42106ab8193046a6b042d3300bd001f6007c941a390778c1ea10769c1c3b077c479c1bf31e800b9525041e602767e26e100b864704bf0207307685de42d519c1abf001f3d070e01a2e076f81dee068d87901bf0077801e7e1e57fe0c1da42fb070d1fe81e2a066f01b55996ee9cf2cac13e546537306bc42b8006fd81dec078a01be8062066e8007ea81e2f078f47e4183b07af01ee207fc4a9c1ff92aa2f273a07db1d064d41c6d) (cond (Nat.blt j 30) 0x7fad042415e84f00768819f4a8cb43a041ee906aec1d7f0da95380426a9632526538528638001c2306ac41828075b41aaf4f44e6415f9a89cd40067a019e6064e01da0001ff60644c1a2172f22e53d06acc286552da7cb42a055a8eb40076841de3074c419ed1c1aef07b8e9f658a81532b40b05ad019bb06c95ac40281eae074d19dc1e3c07bf81ff17ce067f1ca9fa5e8cb07cc76eba62c10619c186b06a9d3b01aad060bd4dc1eb70a0fc19f907afc86a01b85b362800dba32058d01dbe074b2506d02c1532b41b068cad06c1066d69f2d4e8100a732605aa5ab01afd001bf4060d81da606ee93998b93a93a41afe001ff207fc01fe8585067cdc85f81de803ae6081060f81862078c81a7e4e306a90182652e0a0d8a4be0a18019ec4f80065433041cf1075fc1d7b1700648cb5ff1731a24e66e85fe06bcc1aa56760609018330768c1b79323951cb0b04007fb81fec07e8828331d2ed3d41ff806a84283d073841cbf07f801ea110250842012210608859c8a1dd41f25075d81b38060f81834065b002d944c11c1cf75fb16f001feb072f01fbd079f8283c0a0c13c81ff5081976065e0ad01cb6073a01ce424a061c0c3418ee062f818f44f407c8c8d8007fa01fea0a0bd3c41a7d07895dbded402590c41072e8283a0098436052d41e2907bac47707a82b1076941b39076869f6d9281 (cond (Nat.blt j 31) 0x41bf5ba53219041eb2156e4ee81dbc061dc1bec3cd101dfa075b81bb806cc01a2896cb43a0457418715e4dc9f54b0400a1802901cc1a61a96b54b0428a45660a1a478d0d1bd1e98807aa1c9c32a58a0176006caeea544241feb5109041b3fa9eb54a04192253146086ca53a043618ca0100282e07c06b068e5d9c18267e0061fc57616e7001be6061e13ec1ea00da9428043001f3a5b13f2079f81a2c06f92a72d52810018e607f8c2829077066068d1d8818217bb0629087e1079c81e7406b814941ae6061a01ee407bc0700ecb53041de9074f41bff06f84e9c6c01b2106bfc1afd00b6541054e81b3622d07bf2506d42c1fe54109041970d96e54b0419f32db8d58c1b3763d6e66b4480063802823071060068b9cf1feded4187e00dc980041e6d06ae53f81abf061841ee96c1ebf07595aa04067ec1ef10c1df1074fc1bf355653506ce44d41c275610a8320804e63a6b1001b81abd060fd907af42067e41eef07695d068ac1d636a6078dc28202f27397f87b27b80708c18a7070ac1a2d68187707d88187b06ae41830075d4286f065fd0c44061b41bf929afc363941ac1aa978d490b5256e2001fff06d701a2a7387f7076a01da65ec4f40028263fe53c52b53d52d63d00197c07581a8c18b807ff41ada068a1cd9fd5ebc18787b5079a01ab44f906ae8183c5645740dc9628041af7 0x15a8079c57d8a7bd07cece0668dc8d7dc7946dd1079fc1b3b00307af9cf4192a479062d91a9cf9ef11e800b806c8c187a076fc1b2156606c9c18a90a1a829c1a757a306189ff028b9069bc1eb50608818e5062402868076b41c75067e5bc01c3d07b8d7a81c7b3eb077b418a8103b2a5a0107af1ced6064a018b4241b6446806df8c06f7ba5696ae6366f4477478fea954905ced9c81def079b41a6107cdc00a0942d428b6069b01b2406299f0a19c2901a727a0060fdfe4d07ac819f6070e81ee0071e0fa01dea062941daa6ed663070f82865063890bdffc1b20061dc1dbc06bf958c18b85f377a069a06068c0442e081f36077b01ec1a64291e000a1902d01aff061d81dbb06c8c18a50a19828c1a7177f060f828b5068fc1a6f077bc1df3077b5bc58cf6a7ad2c1067911d97cc19765a17b6001c6f0a1881eaf1ba062c41e21070d41bbd0678d1d41a33063ec1a61077ac3b61ca01079a0197a5ed141f3221be86f17b80067c41c3507aeeea50424106dd95841c720a0fd181c821ea58a8187a652a041b3adcb41090419002d040c146e6a26f46f1079c01a3a6e806cb01e6247007cb1eb81a360779019745e765dc43a0579c6d400a0ec2a41e01a66774060cdfb418b64d08dfcc1ea606bc94dc1af8061e828aa069801f2807be028bc0095423041df3077d41def077c419f3065dc19a5))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x10a3a4186e061bd2c9dbc19e70649d5cd462a066fd8b019355ba7ef0030a1f43ac2e81aa87b6061d428ec06a881aa4497811060e01b3a060b199d8c01a2c06cf01d3c060bc1ee8063e18bc1c7077f76e062f98c81ef66e200fba45055c41cad4b0498a019bd62a064cd6e1fb400a28c28a50e90a3a96b01b3806a8905be3ce90031d0d01060a4186f069fc183506ce4287a0b706a95ecc1872060b028ae4b707dbc1f67005421104186f14182c181a30066d819ea068c81ee4063d01c3477b07bc81957e4b0c89c8a08d51e1ce17bc36190a017e97284a76b14fe2223f906b06081da818340680028a10a0c43942d01aa20a1ddec0186f30182a0a3996a028abd5421090419f1061b3d5084241066c81a7a069f16e09060c01b340609c1a2c063c1ddc1ee0a542109041a2d070bc1eed5f41969c1c418019bf07ccc1b310608c1e350738402e540c1421b50b05fea086542c13fa3f2721a8cb42a05aa58d800a1e428be5a00a28c1a2607ae82b01a7a7a8070a018bc0631ff22b0650a8642805eac05ba07ad01e6207ca800a1d8286c0ba0a9069dde9418647fe0a2ed5f428a0069c41b2506ca418ab061f01de10c1fb00729c1a631f05ec077d41b69077e41df307ca41a79066d58e419eb076bc1c7f06e071f5bc8187d6f73ed4018f5077bc18aa0818bd5f847d77f066b57e81a69069b41923 0x400b7765002e81ab2002e41ab3002e189800b7624002c95a000b3665002d138400b306ac400b106ac800b0777002be197252c1002b95f000ad06ba40074260001cc1af5001cc1b3a001b43ac00a05fb002858c00073073e000a1073fc00a3074a80070075ac006f07680006d0778c006a077900065077ac006b078c0006a078ec006806280006526e00181cbc006d079cc006507ad8006407cac00620fd01b0b6001a01f2c001a589c0066c018f201c7f401957201a7af0120da9628040402e80597b0055fbc0511bc00602fd01200dc8760404139400a3b539407002550c010105a701c5a900e00b94130400dc073bc008c63d00207cd401c8072b80194072c40301db400e251b00347064c80306061b802c1f200120698c0441a64010072f403c1cbe00e072fc0381a6c00d069b40301ca800b072a40281caa009074d40201db8007077a4018286442f0050a1b8025d50c10030a1f000828a700193f0a2883c028f106cfc1aa906a9c2fc1aad7bb061e975e5075856060f418b5060c41b612028a0072b41a3166cba42109058d04063b9fd19b019387a3963a42b041af90d87218041ff67706345ff574063a81ef27b24b06284b162307af07a81f7a5fc0040a1f83b02ec1aa97b7061d828ed06a8c1aa54d7852060e41b3b060b59a18c41ca9074f4183006cdc207f881a75072c57f81caf) (cond (Nat.blt j 35) 0x1063806ec284183d6ec06e001e42842bc7800102c800c2a2d0030a50030e00030b40026000a2b01801fc1c81cc2eddc0d2420a7d01cee641bac06ea818766e806ff84e4196000806207e0710bf2428237c1c9dbc29b00ac0a10a7d52b05066e01bab07a06f861b72528176dc94a041a8be4fed9b42c81cbb64dc92a059c8007a201ac40e007ef55e4287b07d681ff366a781b42ec506e0a86c1e3f078f40214c8410a6bc2876158e019c1a19bd9b9b6700770eda838059c818bb072edfc82b59c406c1dc1a82e003b61d0107e5c2d03328064062fc3b5d4e014c1e38002068d41d1407fb419150687650a28429e9070dce06dfc19b907c841efd06dcc19b80a1a41cc1f7f2068800734c1fec0630660b006707b7b5062b028fc06c06dd81e8ca94cb1b041b7f070d41c31070bc1d290819b7066a19d01efd07bb44776001c41902b5107fa8185ecc28fa065062a81a8a073801e01b7c06df82a16a41b740a1f9ae84ac1fb4078d81bf2064c82872061a01c363029800e00b90ba12c003cc2fc3803844d000ed177003c42f42fc5f000bc0e00f00e42e50039c384bac00e00b34f1003b93c400ba5b6003ad98800b80ea6e9002edbdc00e8737002dddb400b8061e800ab066c800b5066cc00b4633002d019b5002c82e4ae400b10b85e7002d419b8002c02d9de400a256e002a1dd800b87e5 (cond (Nat.blt j 36) 0x4009b0e10025819280020b100264394018f0dc75380401428a10040a29000c28ef00307aa80081eab0110623140660643d00a2e828dfc01fe207cc81be406fc81bf0062e01f6c0a7530805fa9f9dfa029c01d8c981431b10b04010c40c1067dc2a70063e9b8c3c03cc1f3c0760040a50050f60060fd006701e801c2c00182b80182cc01829801970e2005583880102e801140e10035133360020f80134540a89c1c75071c41bbf067dc19e807cb420a29ded81bb106f841fe30b70b807cfc18630a606f07e06306c064a41b9bd1d98048f4c1c6e6b3071d019f607cf0c0e81c2c826f50c29a10ba07bd81cb2073a81cee061e5bd87941e01867011182c41c73067d41f3b071b5ac81bc50ea072c40450142c01c72067d0a0e607ce81c6e067941f2a0a1e81d41881d818657780780a1a7c953a0428c029d49010669c183d061d42b1adc2fdae0034e082b41c6f067c470ed0648c1f37079c41c696ae0a8841bb706306b07cd418a47bc067c02ac2f02f41af30770739c1d039d798288030d071b819f0183b0192207cd81c72079c01c6a067841f260a1d81c686ad0a8801bb60bf6ae7a7102d01fddf1ca01f340618419ef0720aa6be0bb07c0756ed5e50a00e6073982f3f25042410a30628b72bf26c1063880246281c6b067b430bf07195aa83bc1ca91e2073841ce50e00a5061c00372a5c1 0x10030880687310031370030a5063b000df12200325cfc0088067ec0081f01ced0040d1a86c94b0400d8061dc0101ac1ea10040660f00047c775206377500345e776002403840081e418ad0020bd00319ca000c4dc0084d40381b8d74a4c90741032c1cc1f7d076841a37121072fdbf0186c0e70bb3bc062a02a02e5091c954e084281))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1387 : CC8.value h 1387 = h 5 6 11 := CC8.value_turn h 5 6 11
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v1387]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_case4Proof
