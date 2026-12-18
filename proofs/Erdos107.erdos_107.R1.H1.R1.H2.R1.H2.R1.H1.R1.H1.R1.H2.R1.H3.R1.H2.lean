import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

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
  h 2 3 4 = true →
  h 1 2 3 = true ∧ h 2 9 10 = true →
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
  h 2 3 4 = true →
  ¬ (h 1 2 3 = true ∧ h 2 9 10 = true) →
  h 1 2 3 = true →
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
  h 2 3 4 = true →
  ¬ (h 1 2 3 = true ∧ h 2 9 10 = true) →
  ¬ (h 1 2 3 = true) →
  h 7 8 11 = true →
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
  h 2 3 4 = true →
  ¬ (h 1 2 3 = true ∧ h 2 9 10 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 7 8 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 1 2 3 = true ∧ g 2 9 10 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 1 2 3 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 7 8 11 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,true)],[(666,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4012f1390c4321804012d1370b4321804012b13508432180401291330743218040127131064321804012512f05432180400e007653080400848c00f00f30ba92080400bb07652080400b9076510804012700fedc404012500edca40403403f6e94100b00edba50400fe00ecba50400fd00edc940401c03b6e4c1003d403b6a541002f43cc036ea481002ec3c4036ea40100900dba8004024032e610100800da98004018032a60010040b100ba984040000003f042b802ea6081002b002ea5d81002a802ea5d01002f8036a58c10029802ea59810029002ea590101300f98650404403a6194101100d976504006100b87650407c02e1d8c101d00b87610406c02a1d94101900a87630405c02a1d841015100261d941013000001f040261d8c100284036a54c1001a402ea55810019c02ea550100f00c76540403402dd950100b008765004007800cba47040000000f04021d91c101a00ba934040000002f0401d94d010125402ea488101000a97250403802a589c100c00a96250402802a5880100800a95250401802a5480100400a942504000000cf0402a4c94100000023c100ba9120402c02508481009009421004020024c8481006009321004010e004321404000000bf04b004321204018024840410040062101040000007f04014840410000002bc1000009f040000005f04000013c1 0x43fb71e01009c83b729e01009c03b725e01009b83b721e01009b03b729a01009a83b725a01009a03b721601005fc8b02ea61601008a82ea5d601005e02ea1d601009803b719601008902ea59601005c82ea19601007a832dd9601007a02e9d9601008d83fb71201008d03b72d201008c83b729201008c03b7252010059c7d02ea61201008b03b71d201007c02ea5d201004f82ea1d201007b02ea59201004e82ea19201007a02ea55201004d82ea15201006b831d95201006b02dd95201004cc7802ea60e01006f82ea5ce01004b02ea1ce01006e82ea58e01004a02ea18e01006d82ea54e01004902ea14e01005f031d94e01005e82dd94e01005e83f2e4a01006a43b2a4a010069c6a83aea4a01003ec6a02ea60a01006982ea5ca01006902ea58a01003c82ea18a01006802ea54a01003b82ea14a010059831d94a01005902dd94a01005e02ea58601003982ea10601004f81d9506010026c0144e00144f002e5094100316800416900516e00416f003170002171005945a02ea48601002d82ea08601004b81d948601005b83ad08601005b02e108601005a82dd08601005a01d908601005982d508601005942e8c86010058c2e0c86010058431cc8601004fc2dcc8601004f421cc8601004ec218c8601004e41d8c8601004dc2d4c8601004d4214c8601004cc1d4c8601004c4194c8601) (cond (Nat.blt j 3) 0x1fd95439040275db85439040273db75439040271d97543904026f2fa987543904026dfd6543904026bf965439040269e965439040267d9654390402652ed98654390402ff2eed9876290402ecd98752904036cda965290402e5f9865290402e3d9865290402e1c9865290402e2f9874290402e0e9874290402bed9874290402bcc9874290402b7d9864290402b5f9863290402b3d9863290402b1c9863290402af9865329040332eda96190402aed98751904032eda9651904032cfeda90904032afda9609040328eda96090402a3326da976090402b3da87609040322eda9509040320da9650904027998654090401f32fceda91090401f1dca91090402f6fed21090402f4179fe921090402f2177fd921090402f0175ed921090402ee173dc921090402ecd9721090402ea26a98721090402e8fe621090402e6fd621090402e4ed621090402e2dc621090402e0da621090402bef9621090402bce9621090402bad9621090402b823598621090402b6fe521090402b4fd521090402b2ed521090402b0fc521090402aedc521090402acf9521090402aae9521090402a8d9521090402a6c9521090402a406598521090402a297521090402a0f65210904027ee65210904027cd65210904027ac652109040278965210904027c0fedcb804027a0fedca80402780edca880402760edc988040274 (cond (Nat.blt j 4) 0x4047a47d87ba92a04047847b86ba92a04047647976ba92a04047447785ba92a04047247575ba92a04047047365ba92a04046e47112164ba92a04046c46f83ba92a04046a46d73ba92a04046846b63ba92a04046642e876a92b040464875a92b040462865a92b040460874a92b04043e0f1864a92b04043c854a92b04043a754a92b040438654a92b040436873a92b040434863a92b040432853a92b040430753a92b04042e653a92b0403e3875962b0403e1874962b040220854962b0403bd873962b0401fc853962b0403b9874952b0403b4863952b04022e849752a04022c849652a04023e839652a040431a97d51b040426cbd321a040224849751a040422748321a040420548321a0403fe547321a0403fc546321a040421621a90b0403ff521a90b0403fd262821960b0403fb721960b0403f9521960b0403f7621950b0403f5521760b0403a93f3217650a0403f3feda969040232feba7690403f2dcba76904036afed9769040368fdc9769040366dcb97690403643e7fda97690403623e5eda9769040360dca9769040370edb876904036eecb876904036cdcb876904036afda8769040368eda8769040366dca87690403b5feda9590403b3fda96590403b1eda965904033e32dd98763904032bd9875390403abda96539040278327d987439040088d802773353249876439040277 0x10178b6a7d96c1017836a7996c1016faa5b716c1016ff2eb596c1016eaa5f596c1014da61f596c1016821eea5681015fa1aea5681011f76d3a4ec1011ef2d364ec1011f65d358ec1011fe95358ec1011d72d354ec1011d4dfe61354ec1011bf136e0e81011b7136a0e81011af136dce81011a71361ce810119f136d8e810119ed3698e810118f13618e810118713694e81010ff13614e81010f7135d4e81010ef13594e81010eed3594e8100fb2d72a4e8100fa90ded32a4e81010d6d32a0e81010ced329ce81010c6d321ce81010bed3298e81010be13298e81010aed3218e81010a6d3294e810109ed3194e8100ee14921eea4e8100ed948a1aea4e8100ed1481daea4e8100ec93fa16ea4e8100ec13f1d6ea4e8100eb93e996ea4e810023b900ead3dcfea12ea4e810023b800ea13d0fe5d2ea4e810023b900e953c4fe952ea4e8100e8d2d21daa4ec100e861d6a4ec100dfe196a4ec100df4fba1d2a4ec100decfc2152a4ec100de4fb9d52a4ec100f9a12994e8100f991d61d258ec100fa1d5258ec100f891c61d254ec100ef8ba212594e8100ef9d2594e8100ef1d2194e81011fcef951d94e810058e59364ac10058619364ac100af261358ac100aea61354ac100ae261318ac100ada61314ac101292df2a4a810128a1f2a4a8101282172a4a81011f9d72a4a81011f2132a4a81))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x405350096212042dd8860166cb7ca96a0401a13285311a843948c992acbe1960dcd2bc7b16e9444f296d0ed4bb130694a946f00fca8405d0095210054cf65d0424132e0fc87480402a54541682d5042014028c1ed2acbf03c5a56d009654204183a594ca41686b9b01498bfd0b90c168c3fb2c6010fecb48049d44e03e83d0b840354c9c100d932505399188ec16b43fb656010fed968043fb65e010fed988072bfb66810feda8804eb8bf8d80bcc2e1c86010b87548051e82e1d02014750b87418043ee1d201dca872904d98ba42f801d500810075410043fb2a2010fca848054d8c4f8da86529046ed6541907b594ca411c5dae3f29a81dca6529040ca9ed6b06e3fb5a814300b86548076595024100eccef72a7b56c14b00199fb2ff6ac10128faffb6a810198f2ffb6a81011ffaff72a81015e7b3ea6281015df2faa6281018e36a7f9ac1016cea5ff5ac10178fa1ff5ac1018cb6a7f1ac1016b6a5fb5ac1016f721fb5ac1016eee1fb5ac1016e6a1fb5ac1016df61fa5ac1016d721fa5ac1018a1196ebb71a810189ae3b71a8101892dfb71a81015ed7faa5f71ac1016aee1f71ac1016a6a1f71ac10169f21f65ac101696e1f65ac10168ea1f65ac1017d6e9f29ac1015fee1f29ac1015f6e1f25ac1015eea1f25ac1016d29eea5a81016c95de1eea5a810179b6a7f96c1017936a7f16c1 (cond (Nat.blt j 7) 0x50f3617a4ac1008c43c0dad3c13f801d4c8c106c2e06ea4711af1671270cb8748044016b5a84ad83b58e10ec2b0da13b52d53ed941794af86b4667f67d0720cb8648072ffb6281cbfda8a044891b15c019c3c81a06d87e65b0403a15aacbfed7a0439cd8939d8c90d52bd3d47cb7fe6b04777f994ca415230740621653fd43b1b156fd75e62b04ca41c401fc1f91f65a337c5a54ab0647c18cd981f803b2e1c10e806b4300a13ce5e25ba372df65ac1ed9642905714b854b840a533b52c4fe6bd06f36f739652a0486b2df596c1015f50ac036589c107bcb8d93b056bccfaa1f64ac10a0325ed9650904b9803594941cb8d65b04c007a47bd5d87b11f92075cb7d93b056b56cb5d93b056d14c0cad8c9433767b56452e00b875604efcab194f64ac14bacbda65a05642f3064ff4b32b23756ac4330ba7548052db6a3a5ac14750feda7805ba75d92b0400f8a87d65b04f9c036589410b8752804ab0bc93fc2e148601a85d92b0401bc1b946e18ca43f2dd201341a8c81294452b753962b04ef02e1d4e0126640ba118d4b448c01bb1b54fe2f96204ae0fcb84804c903f2d520167b4224a6da7e96b051972f69d6812c78e1d698ac1064018b8c0b86218048f2a1b64ac1cbda87a0401aa4d96cda0ca47cd5d8a18fc8ff03fb596010a7cb7ed6b040258c94147563c1e070d9d4942dd48601436 0x5ae12ec4b05a86d93b056b15d3b6190a414394775b366fcb7d86b049e0c01898a84fc1694ac8c56f6ef6b44b76655bb74036a19410baa65d92b07a5950a41068009ed8883f6dd20152c5723c036a1c8157f5650eb0fda878043fb61e012aa42556b0cb74180432dd520100a9635049a2df6a1a8126bb7da85a055898e8c95980cc4cbc898888540cd43d948adf699681dafe96a05d21486814a3069017d4a9402a54d412aa1478c1b0026f2690fdb848043f6d52011343af56e5626e827526f6323271fa2472a53e3086b019c013367e4a13ae56d2a43e25b90aa4fb06906a442e194e01ed865290761ba56c15f64e45ba46e1aa3774b80b6d86e52b04026962c12e67947c0065327041f0c017b09949909b4bb44b19dd1e83ace9d4b13d18c18b98b09a48e01e432d5060114eb81843c9d5258ac1363547621a04be92aed761ce81160008fda0cb8548045f8c95c84023d06e654d92b041a43f05bb2e365ac15805e45306b623d6202f51e826312246672a1f22fb200258840100b9615050b9a914985e02e9952013e9f9653290516a8cb8f96b0533028f61ba4ac146600f23c0fb37667b529302e9d4e010cb75380402a1d5c12ad2ed1e2190c042ee1f596c1087521804ced2d96805d800f542d4bd2cc7c3f5146b175d85e62b055f81b4ce404bb5794f916b4754b9199f49772ffa628106b)) (cond (Nat.blt j 9) 0x12d88802dd8d014a36b11f13aa279019e8bc17d0bcdad82b03d986f91b84335b87235265a05e67b34f01e000d9620045982b94b44800399494123a2366603fb0ba52180769798ac127c103a02ea94f98ac10751ae1fa96c13670bd017b5ad5accbb8af45e02ad0d002e32e95be1ddf57c17b0badab8e8c9d8dbc9c8290bbc80ee409286c1bed3f95e1197b6594e412270db8748043842a82b06991e07995dbfe96a049b53dcdf82c84cc2cdac4288aec36d506010db754804f9002bd2bf6672e00feb8480439c900fedb00403b6e1c11a76f24f556f5775b54a536e2f05a912f06a46b5b10685ad0692b13bc33c2b56a53626ab07b2614b30f60aa56ddb8f96b076ffa62810cb8658043b83f431d486014edc7da85a042c8ddc9b002b763e56978a1c61435bd5a31292ea4655ab0640632169fb6dd4e4113a6a400ae0ad4ac99843108141adc06c17f6ea4ed0740065325043b42c82916a01f854ac1385a400accac020691833fc696addbd7dd9ec184d98dc098c1981ac2c002b22b1143fb6d201605ecfd96d558d6a5088e5b75f52ec2693a0db7e96b04500e9655058fd4b402ad17856050ffd6d0df4b2680d8f94c94b18936a3a56c100aad8cc5d8ff56c8afd96fc53e242e994e0147332ceda65290432d94e01cbfda6a072ffb5a81dafe98a07597a4ac14b9018b909cfd55c10c803b6a141 (cond (Nat.blt j 10) 0x1b7ea65a042dd5060101ae8499054c82813fc00cddafcce0dac3958a0dbc3b1990ffc03e595414e95a16b7669f95410906df2a1a810b7410804cf5d21886811f53ac00cc8562600cb742042f4c958ccec0ca5be5bfc3bcfd03f9787b6be5ac1078c7da65a0406786b832b32d6b532e6265e85e06d700feba505d81756130a94036dd001303fb5d2013132b14863bc33e5f717d0b800e9635052e17f82d42d97e8bf81ed0a4c89bc8acbfaa0ca416f72bf0e73b0d7ea85a056e1ba0f9c2eb1f614e8112100ea5ac0ca133dce5053a149f8824d28e1ee46b5f072d456e18b0cadbb839045f67eb5286439c03a588010eb874805e644889b82c19e09e0e8d0cc3e403a66ad32032640c736354dc03a4c94127a00db840043fb612015f87b762a6263256e83bd2b00ef1c2f8036d90010fed64807597a4ec115c9085af47cfe96539048f87f992a6db8e96b04ed85ac3ac2e9568ff800871e243f5fe721156d17c9ed98f0cd5b88a4733b73ad23c2aa0ad0b20f700600fedb405cac03fae5411bf6fe00fecb6056a17b919c1cd7f1bd0ab8cb41affa54c2416a506957966b00bc4bcd6997b160fc1be79bfc34650715fa2ac4bc3e306906f6f76a4fe95209055dc19d9a402ef503e86f10dd7d96b17a837ae63432d6bac7da86a051a8eb8e908cca842902a43b802ed483e1a4d45e8457d8bd435e0 0x4e9cbdd90ecb848046ec68c18383202f200b8753050e8ecc18a27a9009620204c0095212048c8321486010628c0321d5016f718881a8ee365d6814fb4f527e0fec84804acf23b656811654f58ac10029c6946987229a75d62b07fb58824100eb42918f58e510ba75280528c32dd4a012ffcbeda7a0488dac80369d541fed632904ca32fb65e81fed960907b67d96c14b800da95105bf003aa36d6a161e6ad3ac76f1654f476e329968122d0ecb54806d7298e8176e158d18b19d041e687ca65a043b21d20128ba9689bd92c406274b466b5a5003b6a160143e0b85318050a5ff87d47850ac7990fd4dd886810eda7580579217298a810ec853807b3f6a2814bcda7f96b059897886fc06fe6f937937706a430399f4df1cfc4d508802a58dc151998ae325950641625f965429042c45c58e1f9bb6fe62c15ad0edb7480698f24ac10c7a0ff88884cd1e16e55bc3b69960100188dbc3fedf299681feda639043b2dd201cbeda8a0406f136975bb14d8fecdf58898d83b6a1e010f65a34f777e77200feda5055998e075a000dca830589d61b966141800dca6304cb0446d0dfddf899e0c0b75408046d55c51a8763732f42201bacd8db98d90d980298c9c146a52f5fb57d874c92b05888dd43bd8c9ec8fcd8b93c0cd8e72a3ff632a90b07fa98ca4132ac86d92b04d303add060114fde59504241)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10ec73b43a7fd1f36e56e16bd725b7d965a04984e903a5ce03a88c48a0321d4a0114be41f4cbc2a0ebf23b65e810a90aa53d561b8d952a0432e0860100ddd8bde8d4f8042a42b060ec1c100e57344337f61ec06f3daf9ae8019484c16bb6b50ad6fd6fb00ca961059c91d5c6e214fa9c98206f215e49b80427342ae129d4a8100ba75304381cbd0b9fc479dae5be418750bf0792260628c0ca9d65b0772a5824177a53501bfcab00372e1c1c87d65b0428803b261010aafec960904da54c1dd404223fc0a242d0eda84805c952a8187f2764ac387f08dcac02d42e1502012614b55211e00a30dba1584ca9990e6b45653bc46f2a50ec85480429403fe421547630a052c8187bc975409050bc6edae37258c2416636673376afca7d96b043f29d6010eca758072bf65a81ecaf96b058a89ee9cf64ac13b501de5df8fb8fbc9a5ffd4061b0cd0c8018b717f26b638a84c62b05a9cf53e53c6eb3af538fdca96904183a6ba42522b0eb754807729d4a413b00d8c98c0bb3adff5ac112f00fa4ef1ec0cba9cf58ac1b8eda7a044b003fb2d01ebfdc7a07fb2a5a41c75d62b0403b29d010ec754804076f7e43e00b6325062a08060f49062b1c848e9fc0500dcb8204500cb842046993f0e43e3b721eb492286ab294913f8a9cb2bd3103403bd7e176c0b30623ed7ed0edb848041d9b94f91e9c5f4183f (cond (Nat.blt j 13) 0x478018f517413113e0edb548044c51a2d7698e8123177b2f82bb52e0cb53180432d486012e7123b5da62a05694047f4791275361347a34a2061948ec1fc1c1d43b09cb5ca41c5caddb5dac1d9b8dccc2b40479060a11f91f14d44981bdc244c91884cc19337a67a24a1061914e51993ec3889c419653f0064a45e46c881281296323ba732dcaf96b0430630b357b23e5ac13ac0f9011c41867064a87b7ed96a05ac329764ac1a53d92b0518804724770608418764751680bb064f819221ab52e0ff0684f426a54032e110112a43246c06188192512b77a764064e42e440ac70dfadfb6968124f72932b3330e22a94f58ac143e011cc18727fd471164761064d8ba82d94a83ec191100cb744057061f43fd7e849c2d819394ef2653e4322326063f46985b5df10b8192100eda8205dd418ae0a900eca86043b4c06c196378b7ed65a06dfb29681dc65419042e87ca5d62b05c800ebfda8a07aff7228133f078fc6540905bf2a1f196c10119818f536e39aa830118d1950ec1831063d08a876793092cdb4d6a9954c62b0407e57ed461439060bd38018f20f806280032e500173a73e67a2c2988d4192900c952504ecddac8f04f03d43d0b9b2df656c126b2685e4fd65329076594ca41ebfd98a06df2596810feb74807b27f5ac1b7ec95a04043243343612900cb84005cbd2d14a018620770e4 0x100dc6530419b906394197b5ba4e7061850fd4a0be86cc6c8de07e94d89062b5de5df479f71be56c100d96570440e30b5eb8f96b0721b656c12b20019b406380183c0a1b7eda6a05cbe98f64ac10018a11e84f54375201f23a9065cce065949ac19b1062f41839064d1693f7194a41c65d92b04ab0036484c1728b8ea96a05c8c2de98fb4ac1c65ed2b042dee3fa9a81b8fec6a07abf72681ecafd9b05c96dfb29a81a65c92b04066c17f7ee2001d950010999819374292b33785aa4ee062d40061b46e418e7061c86061985f5fb13ac18ae2a47b6369066a45c57f5fc8029949410e70b8066b8ac42940254808112a3ea4a2dc6520905dbea31952810bb77800186a4e40619c19be061a06d0186d061b12f938c5e019787eb4ea7c02550401009541204d8656d5068100a954504010c40810659c2e95060131eac19a02685f23345a4009631205400854120402e195010cb8418043ae106013beb8ca95a06e3b696816fa432a54c62b07b58c4241b8eca5a04dc404b34b21a34aa387bc036d950126f33100b541204595ed12cc187662dc965429044e998cfbddc7b6fe5ac133f6e60edb4180401d5048100875450402e1d5010b85418054f215324ac1128cbda85a05dada8c5d9dfcedd0cd1a459558105cc8281012945d929928d4f04e9ea52a0186b26152e12d1c18ac6a15ba7733e5733130)) (cond (Nat.blt j 15) 0x4186f56300183c2675746e9063a1dc8197d062e0196467d7f000a53250403e61541edaf95b047fc037294c11ff53cb7da52a041869379cb8da6b0432dc86013266a2865a90b0405ee56b4ad576268368067a57f82916a8ff019bb2e1062bc03b6a10116c2200ed8648043b2d92011fd3e324037219c100dcb65051c11b8186012e00eb74404bf83f83fc18f75f4063d45062e5f841881827fdca9090772be56c166cb4ca52a04053d4a725ee5fdc70018ec53c560079062912895accf47d87d4eec3c85888f419b02b6061e818b0067f01928065fd5068ac69818b40eda528046e0032a54c100da65104037195c17b6a84c52b0658f14ac17f0fdca9590772a542416690ba6218048103fc5bc3f43c7fb2a5641fd963290519c3a06d007ea067c018fc061e1e204a63d52b0729b54ac14f800fd5e94fa4401acd4c07941838061a81a419ec063e01874065bc182a3b733a1a58f54ac10f57a30f7ec9fd5b06dfb25a8101abd4b0194187046e5373291e21e13a7229065f0a881834565065ac40678418263b3060a0cdbf6590a4100d9655043c0181ea83c818ba0613e8014a418b51fc46b5342260625683ba065e49fc186d4f7303b698e014ee203843c2dfaa5a811018b75157d676173972997b4ac10fea6380407a47a6ca6d95b06a1f256c17b803f6994a41da6f95b0418af77b013f974ec (cond (Nat.blt j 16) 0x106a80da0dfd6c419a71fb1fe72a4a12251dbc08801abf76300db87505cac4912dbfb584241fed6509043064994a1ad5aaedd7586c12371f500aa5b8dfc88b46940066d819615b42a82c7e9254021c8481069d52c01962062e0187e00fed65048a08897a0fe94bc7a4fb86882e9cc2012202294001d4c081749652a057a7f994c241c87e65b04e8c18366bd226a8d952a0400819e70019ac5aa064dd69d6a09f839018ef5e46263c1a70067ddb89da5ed5c893dc7c19c891ad007652004193a6bf060907070069ac18600638065ff0c7b4e9c547057a1781f4065b92985e47e65cf58ac10169c19345a427b30385785afc6a9d9819384f4060881b8183e11599ec9af45069a41a6d66f6ff23eb8ca97a050b90dc8bd7d889805a5064c968968c9e4a0bf5bf6bd1a8764064d93c8182006c060f372a596415fa7af6ba0097212041a65062a1e8019a9067c3fb659641069a19a9be87983b4e811a4021d04815f91ec0c87218045c321fb56c1974d51b07fb544241009c15f02d818bf067b418f92f31c18a323566c5ba066c819a677b6f2213cc910192d6a67f934e74ca52a04187e2acc7db86a058b8837a015e88c819a32340b3062816dc18be5fb6292f2266cbda86a04372dd201009a82c019e72ed4b9063cc19f55a22b43742743419acfeda65905ebbfb65864108192562432e47d33d0a3 0x41aa97a617b28eb1ee418b7567063ad4f4fbf2e3a5ac1641860063c8192023e7b41ee4611af060f87854d92b06dfb616812ea47ba75c92b0418bf724ca8d96b06a0f64ac15e101e8d8897f01d9882a1364ac1065f765950a4153406490019509c1062b4192b1654612e13af2ea002068e405f85fb066888f86a1471262e2533a87a93a7063ad7cc19e9098e051e04e11d90019a13c19aa67b6d8c4eb9ec95c032d9520100cb864040065f97dc1b583857a53ce8d7bc19e562a3a40639c18e9634da8f96b04f8c006b5f406a065f17d4ba1630d3a028e9d9c832e14e010cb875805e84dfd9c8cec1aa20668d7ac19e16263a00638c1a637b92a12a2edaf98b051c7eda6a041829375853d92b04d9b1fb616817e53bced8f96b06df619681017a41857b019735eb0622bf357fcde418bc7b227a27b008742504182900b874304032e1d0107d62037d6b817600cb740048ac186c061e0186806190193eb7d852a04193f748652a042f76a3e56c1ed8f95b054e92a8f8c3fb1d201c7ed96a071fb61a817f9624016f419675bc5562202231ff06398ef4e901a605e54f672f198dd6c14896d9bec19a84a6066901aa536d066b08a8c6f57ea6b5136e1d46413ff007521004186a00e858e822251ab22423d0019bd5b90658d148abd6e018e24f200da87504ee18c87e81a3b6f65e00668d6ac197f4fd))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x5597723e5ac1019e43b59d1a0668c19eb3fa7fd7018f75450659c7ac1e8193b5adb8ed96a0403f725410eca87804ed81cd5800366067e819ff6720e9675670079066ed706bd41b3842000ca963053adcedce418b4065e32a7f5ac123a5a1dc654290418b600fdc65048b854b2b8ec95a04ec0dad4eae1f196c17e04620eca84805bac9ec066d66a067dd99c3859ad391cc8197157b062c5ad0192306295cd019796e8a85c92b0617b24a810eb8548040372a081ebfca8a043fa152017ac22d53b064bc8899e92f03a1d52017290198c1a599419b70638c196f21fa7fb2e1a412f706af9af4032e18c11774b94bc1ad062a418a306c99293b23f5ac1ecafd6b05ca0b9498c0331067a98f42d18e9980190196afeda869055064b41b224b67240658d5b418a36a6063d41877404954d62b0418a0cb8ed6b054ed388a5f94fb018f18e419e6636064881818dc2c0192a06bfd2cdc84196056a06281a8c18f2061d1c8c196800d98550403659401a8ed95a072fb662814bd26e5f4378b8ed95a04400edca0053d08b41878477a85d62b04062e4ea00feca406a1324ac10fea848040066d58c18b4c842901af36f5064d01d1bdc193c3bb069e8196c06688186676b2a5fed953904036a5c41a8d975a05ceaa1f656c1069d18fcffd1951a0006895eb0f2fc62962b07f3401950d4106a90036a18c1 (cond (Nat.blt j 19) 0x57cd7d7fb299641fdc96590419ff5a3133001a3c06ac04b0183a3a90bc6a8069f019a8439068a819e23c7c0b5393002590d4106c957dd2855989066ed5a15a4ec97ad7942b36a1d4e4100764120478c03658cc1964d21b041931069fcc9818e3069849d81dc6b07903b8eca6a041b94dc7919f8788000ca653047986ec18e81e30048c1a336ac6ad065fc6066e40259500100a9645041afb47767d069c5c910b8399ba079c02994d41063cb698c824137737037600182b6a40fe0ae6aa6a867a069b81a10ac1b2a0ac06b101ab9063801ec18e20aa46f1b3065e17a0036594c1060e419370a85bd46f22e222065cc19a1065b4183566d41388ad1c0a60658d5cc2949bd3fadfb2168101aa02ada95a9c3ec1a0190ce8c85cf81b213c50c19750a85bbcaed96a048b419703372b6060c80065ada95a882a43e41ac1b6806bbcaf5db1da86a59858fc7bc19a9065f41a6d07a7f04e54e2323062e539bb3f662816f32a6001a28068b5a8da803dd9f4b064066b419f506c8c19e924197106a06d990b904fa76a768066bc19a75b10e70780639dba819390dfd09e963ea1358ac1019f19ec18b9064d5610f841ad388bfddc93840365d541b8ed97a040064c9ed55a08fdc960905ee818b17aaa8c975a051bdabd2e12d4007f67b0ef676678647b41f0182b064f56bc4062cc197f18eecce01e01939 0x473e05720f9066dc3e82a03231ecfd97a05db4cdc00ff06a81bedbe1be45bc19eb496ec90679418a7067fc18e30eb865804192e2be2e07b172b4a5067a03ec1930a8ed96a043faa1e01eafd96a04ee8eedfeb6a18ca410bf0638019ac064b8ecd5ec3fb21e016bdc8ed96a0401676f3069f4a0b86528048e56c819e26266200629828419e006ed5ee4bcc85307b52ac06283b5950241654d62b04197a5655ee33406edc19fa0edf2a56815ad07b5a501bb03c8e854c96f32ffaa281ea9fd6b040069d5b95bac4fc3bd7e425ab5ff061fc19b906eb9588192f7320668419237b2067dc8c81b6152b57a3694aa52c066cc2802dc28c192b064b418305bd5e36a773a5b95702ed5b7001a746e713e0ee6e46e53bb6ba06ab9306ec41b7132e7b7368067b9eed7e037bd065d0af01970528638064b8d814a819ec1627311ab2e206683727d96c15b34295e506b33c663001a7206b9db944f0ee5b883b01baf7b5067b17d97f088c1bec32c06dbdae01aac00a965104036594411621a9064f9cbc197c063f8b205068d019feb8ca96a04032589411b41a5620b8ec96a046c40069b04d839819e60a006e9418ea5397f5570a87d62b06a1f14ac10648019220780a413a67c72d56533d07f00ec01a695ff5bb0610639ccc803b595417f163813f00972100419bf7b401adc38003b2e0c13fb3b62f15fb)) (cond (Nat.blt j 21) 0x1420863c92b06dfb21a81067fcc9f723e56c162a006cd506e8058cf45cf5ef818ff064857df2e194a41063f03ad95201067cc02ea1901ecbf98b0403ae1901065c9490fb49c109019faecaf98b0772be62c100eca64049b03b1952012fc2faebfdc6a04196926100206be800dc940101a600030698401418bc0050639401019f40098651040081bbd001ab017f067ec1897ad9068bdcf12d819f9062ec213401c9cfec5f81aaf72a7281cd0615ea601a2e73b4b5067e04a44909c59066e15ad5b019fa122062e84ec18f40678019623e7067a04ad7b8ef4457f125b7ca85a06df2196812ee1250af5f2001b6872472706ab05ec4067dd2a1e295d95d4196d5e7541a2b7384b2067d418b7128063c419bd064fc1b7d2c19f1062cd58158c48fb3f69e8106780d8448dd7298a810b0330001b6572406aa4fd5c841aac1781db067d16ad28402e18d0106afc48510689e1d364ac10fa5e27334ad067c018b21334419b0123063b019b8064e81b781819ec062b94ec34ac577cbed87a043f569819bb6bf0fe005d0fc41aa57206fe0d75e0381a247314ab067b83fc3e819f00f8062c04c4f066b9df43ed198b984c0cd803b2dd4113b3ed001b3f6fb06a8dbf9bf155be301a2272f4a9067b03fc1b723419ac063a019b4064d81b7400ba8760419e7062a54d818e57b41019ed064cc193114b8462e3 (cond (Nat.blt j 22) 0x447a55eb0037a44390027a322c01e88f0cda803b2dcc13b9001be30741f647306f07234a06af01974068e019ba065c06bc197206756c46c2aa101b302b85240feca680419b7caed98a04006f80a1f347006f06c1c1ab9065b46b0a9d1a41971068d419b7783fb21a0100eca81041881aed067ac994186c067fc19fb067dc1af1a6d852a045906dc19b2b7ed86a0618f64ac1001bddd81b07b51a81a44458c6a1b596c145206c9819f0062ac19f606ba818650b1069f01bee626202e419ea62eed6fd5b058e57a9ccd7f0006c06906706b7731ea066601b24341bb512e068b019ae08e4050c19f4062a47c0e98ee01ae80618c1ae4624237069e82cc626426800194189dcc5e4c06abd0fc19634286c006a7711e87720670642c1bb3068a819ac12c581b22067d81ae800a86510442cd637067c418a642606b9418600ac069dc2e01be96210c19e518ce421ed23406b849842c0994077006876f1e6062065501b202819f0060fc1a763018a506b902ac1be8620a87d52b0419e3fda8659058d108def57a4fb6a5bf56c163b03adff56c11260eb7218072a7f56c17b6006f8181d9dd301af816a1b656c1a86dc5b076a1942410679419bf061e81ab9060d02801a6b06ef42a17d407634d6764201af4067a01aba00ca853041be1069fc1a69064dc1834067ec19e3066fc197dca8d95b07b23e56c1 0x400835039c28400c3a5807f00306cc80101813a08c80103b16a86e95b040101841a6e00420193fa54ca410037ee062f8008182500206bcc008989c880103812f89a400d2f403fb65410020651ee1b300306ccc03660941001b7106dbd2e07ac18819680bd1cbd00364c841067f019f61af00ed3250419b176500ed535041aeca86ed5b0400df80ea000c795b0f500206ca12c800ae4c2c82b0c50406bdc3067d47f0ad0abc1a3d068c41b31ea9fd5b0400b049ee8e288c42cc8442b3faa5964106b89fedbc01ae07f1062a654f64ac1068d41cfaa3e56c1c7ea86a0400c8b0036a14c100206ca80081a3700206d8800a90a51b74a4227383060c81973065c46e45f07832fb69a81067a14d000c28d5ec00c1b7c00506fec019e9001981e90071b067a0071ae07edcb9659040181e94cc015e991d80)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v666 : CC8.value h 666 = h 2 9 10 := CC8.value_turn h 2 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,false),(666,false)],[(291,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42ea4c201003f81d948201004f003fb710101500fdba50404c03b6e941004d403b2e941004cc0372e94100f00edb9504012c00eda9504012a00eda9304012800dca9704012600dca9204006f00eba9004006d12200dba9204006b12000dba900403c032ea00100f00fb9840403403ae610100b00cb98404024032e608100700cb98004018032a60010046c02ea61010000000fc16002ea6081003ac036a5d41003a4036a5cc101200ba9760404002ea5d010018402e61c410039403b7190100388032e98c1002f4036a5941002ec036a58c100400ba966040000008f0402ea590101100d97650403c02a5d94101900b87650405c02e1d8c101500b87610404c02a1d94101100a87630403c4009876504034000007c100987630400a100da95504006300b765404006100b765204007e00cba47040000000f04021d91c1001d8036a4cc1018007653404007600edc260401c03b6494100500dc92704006906c00da92504006706a00da92304006500ca92304006300a972404006100a96240407c02a5884101d00a9524040000002f0401d9490101800a9321040440210850100f00542140404c034c840101100632120403c018c840100d00532120402c014c840100930010c850100728010c84810000001fc1006210304000000cf0400002fc10000002bc1000009f040000005f04000013c1 (cond (Nat.blt j 2) 0x10feb9880401a10fcb98804017f0ecb98804017e0fea98804017c0fca98804017a0eca9880401781af0eba9880402660edcb780402640edca780402620edc9780402600edc87804016e1a50ba98580401a30ba97580401670ba87580402380edc65804017d0ba96580401610ba86580401f20ba76580402300fedc4804022e0edcb4804022c0edca4804022a0edc94804013816f0ba984804016d0ba97480401310ba87480401690ba964804012d0ba86480401650ba95480401290ba85480401ba0b7654804012813f0ba983804013d0ba973804013b0ba96380401390ba95380401b00b765280400fe1350ba98180401330ba97180400f70ba871804012f0ba961804012d0ba951804012b0ba94180400ef0ba84180401a007654180401250ba931804017c076531804017a07652180401ac0b842180401aa0b742180401a808742180401a607642180401a40b542180401a208542180401a007542180401a40b932180401a20c832180401a0097321804017e087321804017c0a6321804017a09632180401780863218040176076321804017409532180401720853218040170075321804016e1710c4321804016c16f0b4321804016a16d094321804016816b08432180401661690743218040164167064321804016216505432180400ad0ba95080400ab0ba940804006f0ba84080400a7 0x7b6a54a4100e936a5d4a4100c83661d4a4100bfb261d4a4100dfb6a594a4100bdfa6194a4100bd766194a4100bcf26194a4100bd3661d0a4100dd36a590a41004bffae8ca4100dcf72e8ca4100dbbf6a4ca4100db3b6a4ca4100dab6a5cca4100daf2e98ca4100d9b6a58ca4100bb4b8a61d8ca410098f6e54ca4100d836a54ca4100ae66194ca4100cf36a58c64100ceb6a54c641003d7fae9824100ce7b2e9824100cdf72e9824100abcccb6a5d824100ae7721d824100adfae1d824100ad76e1d824100acf2e1d824100ac76a1d824100abf2a1d824100c936a59424100c9772e8c24100c836a58c241006c772d0c241006d49ea61d0c24100ac7fb64824100bd7faa4824100bccbdbf6a4824100bc4bd3b6a4824100bbfb2a4824100bb772a4824100bbb6a58824100bb36a4c8241002c6614c824100ba36a50424100b9b6a4c424100afffb48424100af7fb08424100aeff70842410030f500982110402b72b92bcda921090402b5fe621090402b3fd621090402b1ed621090402affc621090402addc621090402abda621090402a9fe521090402a7fd521090402a5ed521090402a3fc521090402a1dc5210904027fda5210904027df65210904027be652109040279d652109040277c65210904027e0fedcb804027c0fedca804027a0edcb880402780edca880402760edc9880401a3)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40434fdc9769040432dcb9769040430fea976904042e4b1fda976904042c4afeda976904042adca9769040434edb8769040432ecb8769040430dcb876904042efda876904042ceda876904042adca876904023cfeba6590404a0ecba65904047edcba659040479fda9659040477eda9659040478dcba639040473fda9639040471eda96390403ec46fda976390403f6eb876390403f4cb876390403f2da876390403f0ca87639040465eda9539040463da975390403bfd98753904043fda965390402f2dcb94390402f0fea94390402ee439eda94390402ecdca94390402ecdcb84390402eadca84390402e822edc984390402e8dcb74390402e6dca74390402e442bda974390402e2da874390402e0ca874390402be3a3f9874390402bc3a1d9874390402ba37fc987439040089c802b93a737c98764390402b9dcb54390402b7ed954390402b53f8da954390402b31bdd9854390402b1db754390402afd9754390402adc9754390402ab36c98754390402a9ed654390402a7dc654390402a5da654390402a3e9654390402a1d96543904027f33d98654390403bd3e0feda9290403bbfeca9290403b9fdca929040177feba6290403bbecba6290403b9dcba6290403b4fda96290403b2eda962904032d3b0da97629040337db87629040335cb87629040333da87629040331ca876290403a6 0x4fa261358ac1017a6a4f58ac1017932a754ac101796a5b54ac10079659354ac101786a4f54ac1016f32a74cac1016f6a5b4cac1016eea534cac1006ee9934cac100ed261318ac100eca61314ac1016c2a7254a81014ea1dae8ac1014b61d658ac1014ae1ce58ac100dca14e58ac10149e1d24cac1006a548a1924cac100db21524cac100e82125d4a8100eba0e5d4a8100df212594a81015f6a5f486c1015eea57486c1015e6a53486c1015dea4f486c1015cf2f4c8681015c6e34c8681015bd928c868100ad13e13b61da486c100ac93ae1d6486c100ac13a61d2486c100ab9392192486c100ab0cba152486c100aa9d52486c100aa1952486c100a992fe1ce486c100a912ea18e486c100a88c9214e486c100ce2125d468100cda12594681012d61e590681012ce1e55068100cc21258c68100cba1254c68100cb2125c868100caa1258868100ca21254868100cda0e548681014952961e4c86810148dd64c868101485964c8681013fcbfa124c8681013f5d24c8681013ed924c8681013e5524c8681013dd51cc8681013d5518c8681013cd4d8c8681013c5498c868100bba106582c1011b61d2482c100baa106482c100ba21258828100b9a1258428101389485d82c1012a4c9d942810129d05d94281012952f085d94281009f3fae9da4101383b2e9da41012fb72e9da41010dbfb65da41) (cond (Nat.blt j 6) 0x405b44fa984d53b0405acc4d863a0405acb4d863a0406a0876ca3b0405aeb74ca3b0405b0b54ca3b0405aaa74c93b0405a6b84c63b0405a4a84c63b0405a24e8984c63b0405a0b84c53b04057ea84c53b04057c4e2984c53b040576b4ca93a04057884ca93a040572b4c973a04057484c973a04056eb4c873a04056cb4ca63a04056ab4c963a04056c84c963a040566b4c863a04056a74c863a040562b4c763a040560b4ca53a04053eb4c953a04053cb4c853a040630876ba3b0405f085ba93a0405ee53a84ba93a0405ec53a74ba93a0405ea53c54ba93a04053484ba73a04053284b973a04053654b973a04052e84ba63a04053254ba63a04052a84b963a04052a74b963a04052874b863a04052a54b763a04052284ba53a04052084b953a04052074b853a0404fc84b753a0405ec876a93b0404fa874a93b0404fa864a93b0404fa854a93b0404f8654a93b0404f2874a63b0404ee84a653a0404ee74a653a0405b1875963b0404ea5af874963b0404ec3f6854963b0404ea754963b0405b45a9876953b0404e25a7874953b0404be424849753a0404bc422849653a0404bc748653a040624cbaed2b0405fcca9ed2b0403baba6ed2b0401fd964ed2b0405f65f9da9e62b0405f45f7da9e52b0405f5a96dc2b0401f5964dc2b0405eeca9d62b0405efa97d62b0405eda95d62b040 0x40060d32ffb6a81017b3aff72a8101d87b3ea628101cff2faa6281001829da9fe6b0405e4ebafd6b040060976a7f5ac101e82a5ff5ac1001821da9fc6b0407a887fed6a040060832ebb5ac101fef6a7b5ac1016dae9fb5ac101dd325fb5ac101dcae5fb5ac101dc2a5fb5ac101deb21fb5ac101de2e1fb5ac101ddaa1fb5ac101dd1da661fb5ac101d9b25fa9ac101d92e5fa9ac101fa568aebb71a8101f9ee3b71a8101f96dfb71a8101f8dda21fb71a8101ce9ef6a5f71ac101d92e1f71ac101d8aa1f71ac101d82e1f65ac101cfaa1f65ac101cc2e5f29ac101ceae1f29ac101ce2e1f25ac101cdaa1f25ac101cd21f2a5a8101bd1cca1eea5a8101e9f6a7f96c101e976a7f56c101e8f6a7f16c101e876a7d96c101e8b2ebb56c1014eae9bb56c101def6a7996c101de6a5b716c101ddea5b696c101de32eb596c101dcea5f596c101bbe61f596c101dbea5b596c101bae61f196c101ada1eea568101b9e1e59528101dab2ebb4ec101bba1dbb4ec1017f2dd3b4ec101d957e213b70e81017cb2d364ec1017da9d364ec1017da99364ec101cf32eb58ec101cdea5f58ec101cd6a5758ec10179b2d358ec101799cc6a5358ec10179ae1358ec10179add358ec1017929d358ec10178a5d358ec10178a59358ec10178ad5358ec101892e5f54ec1016d32d354ec1016d1bfea5354ec1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10680feda78043fb69a017ae0674b77340683710691b300d6327041a93a579c1ad0f92c0183b47c06f53b13076d070da86329048c5aed63209058b42dd8860118e3b50b841080481fb58c42410ba73180401d8c4010198de95f3680601bc06178036594c13c1ddc998c8000431000505cc8281da73109076a1cca410b873180406a352bdcb9629057992417620a0539c18419551d886810620109372a58a416ae749621a040530ed9652906df2a5a811c06317734509177af34cd8e1aa3df0b8061c8fed6a06e7fb5a81cafed6a043fb65e017b2bfb668166e0fc8748052cc3e9587ca65a052f01842e595201529a96ed5b05bb17e006277690fecb78051c5bb83fb2c60132a0fecb48045f40354c9c10fecb58052803fb2e2013f466d6236335ab3ee6796630620600fca868043f2a1e010fca848076a1d0a410e20b87418043ee1d201741920b042d50420132e0ba7548042e1d5201da8753906a1f596c16fd383f29d2012003b65941ca9ed6b06e3fb5a810fed988058e129874f07306b40095201056fdc9f2a7b56c1011ec03b59541256f08c5ac36a194a41242e195201b8fca6a04000ca7650729fb5ac1ca7ed5b07b594ca415b42276a8dca65290404293bb67e63c36f2f10b741080405e27220feca78043fb2a20142b3b70ba7408058dcda00060e3b2ff6ac1017c3affb6a81 0x1760da75329042cd054c828108741080400ef0f07ec121001d86a14d1bbc18c1883f2e1e015c03b2e141543f2d060100b54120402e104813f176018e0ec0fed658045932dfb5ac10b06fe062ddda9591ae03982dd48601da8752904052a39dfd8ac5f9ae4da2a1758ac1a87d62b043a09470ed9650904ec403594941cb8d65b043802e1486010b875280519403bc0645220b71765a106606285ac5acd9d4e0076210041a41e473e706f0b87218042e418701c392a1f54ac10b967e7b67721c3901ec3b080e6001813f82cc02e1d101061f12f5eb818c5c55f0180185ab11c4183f6ae6282251f327300d6323041842a4766f064181942cc8074dcb965904f841a42d0186b0ba6548042f82d19e5ec5db76994ca410be0750e60b86538042fc03b14b77a8793dc2ac19c19818418818c007612e07b013d42a59a0fc41a800b206d66701fc9ac8301a85f8c2841f41f82801f11d0e987a13fd720300feda40526b0019fd3a9d9da858951a9bdc50a40a63fa0a75ad2b62367a109b9c3f81a598c07ec4a13b5728722ed96329072df65ac100ad0db16a4067a7bc0754e57620771b55f667c72e6f46be3ed57e3a92e3526dcb9329042a82e402e58d41ed93209058ed9310905cdb72a4ca4111af419018706f90b754180659504241013b55e16982e590601416320a04037a66f434060883fb6a201) (cond (Nat.blt j 10) 0x45a006fe52b7a27b86e6251d51401862009621104025884c172245fd00358c9410609d580aa8aa0ec8181806b00d6535072df596c152e1654260b7520804280025480c1733065cc8e007f65e6181dc2942e15060110e884f1580dc0a7b3665060dd2d10ab72e18e410b864180404ff7ac6ba4af13b66213c32f013f9dd4892e1f596c153b06837f013f1ea5adc2060cc40c4e0613627c5247c037f36756563e7b04af013e9e9c206b0fb4aa5f763d7773280b22803773670096323058ec04f77a456d7e66b2541920b044c9ead580df0de84c0182d4fe0e365064c828132163801cd42a5ca53b95983fb6de010bb539579060a9fc8f0fcb728043f2dd2010fcb7580402e5c88100b87400402e1d08100b9740049badd358ac15a61f16343290770e7cb9ed6b04dd1d2594a810b66e26d00ea45468025d4841549621a057dcb952905deccb18d405760ad52b7fc1bf5ea72607a6fa4bf0fedb88043fb6d60156300b764004400b65400402dd500126a3222f65ab06b0ab69cf5ae42b58a42f8d80d88a737564625302dc00a75257f65655e40a87200746f44b94818e04e71e5643f2e12010fcb818058988f4bc402e150413f82f80a70a90680b86b5366006532704019484c13021d48601dcb752904c88508541080421d5060133872d53a5fb0b97418042b00061f02c82e5d52010f15be 0x10aa062ec5009632104025cc841532067b418b11bc0f3236b87d63b042b45b80607f975a0060b5ceded5b8ceb03fae12010c6ed5846e432e106015a60151fb6e03a950182c5a9061f15f4182a4350ee16c0c183e6a62b1749521a05df5eaca902d045b420a88076e4c7e5af92060a828569c19b1060b90c5cd818fe0a90fedb4805ebd7915060bd6061cc4cbfda8a072ffb62812884e47f56751fe4fa76d00e066b55ddfb93850b432e192010cb874804197827b2b92356720bd4f776e76ab75d62b072dff9ac10cb75480400096542046f05cda03b6194a41865a93b04c8c18644bd531920b041d8c420101c952b8fc16d1ffd3f81d5ab46fcde0073c5fa77e7aa563064c5600ba8700418317f77e10bc4f06fb5f44ac3ee3e66291ae0ba7418040254c9c130025484c1060f9012e12d2b71242840764108052a9fdc6bc21711b03859c04fb4af6ac7e0012a9fe44e02c848b6a14ca41ed95329040254c4c10b85318072e3656c1017b1df772e58e41060b92d43f41d5042016275ef183f9ee41a9faf6a190a41ed96429072e365ac13776048c3f406f16795a03647eb0661ab5ebcb7d95b041803dc0065e5c9ddd43a41c4189da418418b7285dc03b699410ac1e300d9624048a80365948100da6520480a4cb8ed6b043060897f0e8c2e1946016714ba014b5ee9ba13061915503e1d0601)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4df82814e80060d052657fe00fedb405807f0639c5f003fae9415e3061d18ec18b647d00fedb604193f6e35fe26c443f9eec4dc480187b6ef2fa0c401fe98065818ed7951ec18b4061c9507c063907064f842eb6e25fd26b403f5ee84d83fc187a6ee2f9419520a07f994824101ed5fdd510193b48193d079061c43a019f8061d5788186f77d0658c18650feb878047ec1b403b6e1c157030b723068bc18a1061d4187f07c07e062e41c01cc1d0dd018b753007507601ec8f064e81d8186e0e5063d97ac19f506580c0fdb878047e01a85a03c802e190010fdb748043f6d920100edb65042c01886068a4186f076062cc5061e41e0187306adb7e96b05bb3fa58ca41cbfe98a0405b60618d1b1acc8f06ddeac05b5061891b5af8af5a7b600192f06b5b4061858a818a35b82ba0fdb848057acefd0f5bd959d58c18681245fd2e70bf063b3994c824100192c5b1060a189c18a0064c8c66866608adcbd57bc3f10cc00628d9f4182f0b25b00609c7a8742e6f35ee3be3fe060b432dd060167814401f8c3ac1988b019317696245ae061f418252c18a10b0259ed98c182d207a10b15b97b0182b159ddbc4ef0ff032dd0201da8e96b072f6a1e81014d14c832e1c6010b87518041b19a429c18af4b200192a5fd061d80255048163b27e0a900d9657040708896901831067b57e818730e16c1833 0x11e7064e03a418ec33327e060e89f002e1d5015344be5f21bf062cc6eaa1718ac17a0060d0183200dca8204bd8b998f0af818a3109b0af050ec85480617298a81010b509fb2bf5ac12ee0fec9880400638d7c0186717b0619418af060c427bb2755fc1b800182606306406acd3064801a61060f80294c9411bc064b49b019fe391061b72a7596c1061e8443328b064e9787fb58ca4100b97340418bc3a701d782e8b243b6e1e01062c88fc0372e1c1ecfda8a043b21d2017a9c87d65b057c46b40061c4fd10a93bb2bb5968106080059fe46c0192113a0b22606818b5064941a3c7bf624630062cc187d0eda848072fb6a2815b426019d950d09855b898d90658456ff63a2b22ae2255244ae13c7ff7fbfd6532906a1318ac1060f5380fb818a70fd17d009521104182e063b8cbc00ecb74805ee019f7062f82f418b81ac2230c1974063e03f01a6e32b329060981822a84c52b05398183900d062d818b0fda652906dfb69a81b8eda6a043fadd20126500fecb4072a194a416e8060c803b2a1016e90ec864807aff72281dc8652904008196d0026e000183b061cc18251a430197b24b289b003fae541ebfed9a05e0659de957a8294186506890187d538062843d01925181a39062b4bd01b02b069c3ae1d20122722c0797300b7399875a93b048e018ad064a4283fa54ca410638b61ba56c107f) (cond (Nat.blt j 14) 0x6a5f196c1063a818f8dca6329041e4b801e92c81e1fcca949f58c98b3257b4ac1653d21b041877001e01a7706309ea8f9caa47e400b973a06bbc2ec1dc189eed4d1f941a7e0a50b87408046f44d4b8c2f4193807d064d81920639749651a04aa57c81af500d9621041868fed962904b94f90b9f2fb662810610a70ad60e069cc03b5894100dc65304186ea87c65b0418bd2a146e061956e9d24c428149d254c681101935b7ca95a0402595001384f13e800ae3f75b106e749510a05458c82810019b513d7e9b8ca95a040069a8036994c1064983b5952015a1fb596811331f00fe8748053c32a1d4a4100b7534042dd4c601062b178d4c5882c126f0b731080418b85bd0c0063f4abc18f32a0063064066065011cd18723b5968127800fec8407fb298a4100183c068ec1905f41f41ae7161061a1ef0c141c4400c962204186500dc965041a35339062e018a41c18be7261e22a6776001d85e81841e89ebfda8a041b41841ae1256b47bc196027f068c54f419018a0184062b90c437e23a11b35fb541760b05ea48cd7c94a8183d060ece00183613b063c018ba5f35ad5292a2060f158c31be00183513a664520062e4183b5acb7ed65a04a806f1584006f060cc1c05d03b1d0621386d4063949c951e213b5878c6ec8560c85d62b04827e060d9384a062d818a8661001aba00a63250569418f4 0x44c44b0006aa9cc451c19e412b20900032e51c106cd419aa066a1cbcccccec9fd6b041969dca9529072a7f5ac1066ffaff2a281dc9531904492dfb2568100dfb2df996c1ea9fd6b048a32ffaa281003e0ca019c384012606bfed652904ee0384182557e06b983bc1b08a0680cb84a019a306106684196b2f563e06d8418b53330dab8295b06940183f062fcb8802dd8d0149fe9fe0294ddc192e6612f2064f1d2ff0ea4e70e93250048cbcc1ada880365940106b8c1c8a00cb744046062ee997486c12a553486c127b0668c183d00a9535058841a2a062c01ca1d698ec1072060cc0633066881aa028b2f81a9567068a01ec183a06db8ea95a04ba46b41925ca853290400f906cd41b6006ae81a7f06bf0196d065bcb90b9cbd419311a6da6542905953486c1562062c41d8540da970e8003d95bc1ab706ae41a7a33f594c6416403f65941062baa5bb4ac1b96ed2b04d94bb838c0359514100da64704406bccbc4037290812bd0649c2a4ba8f0b5239ecfd98a05fa8062e0086531059d4182406ab76994c64157406c9c19694b24b6c96ed2b0403b261810af2e4ca6ed2b0419202b6063c9677c653c21b04037219413a3062903882f400e51e823e1602ee0658c1aa07b36f43a63702b2067acce0888bcc2d802a5d5417be6ff22e067c3594c8241260060842c37194ca41b7ca65a04fc8f)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1271060ad7c818bb00a963507fb658e4106a9c3b1ec1ee01a37067f419ab009741105bff72a58e4106f881931066dccd0eac43a2b5ca94a054a5a8f28fb4ac1064dc0067e9ec7fb28ca41160522161001b3b1642f3069907d4e8c19f806af81a6267906fad2851fc18f47b9065d0197273773506e9198cbc0ce01aa031bdc18b206690d066c8510b065a1bad8cc196c47b2bf56c13ea87ca52a044f8013237814017606ce7fb6596413e80e03724f6fed531904017353a52ec96ed5b058bffb548241011d41968067baa1f14ac1065e772a596410669802a594c1feca659061f298a811311303bc2e2a96fd5b04193c005a5a8019ef06ca8b881a331e40679c18691250ae2b90653fa06406ed81bb4064dc192f062ac3f00299494108dd83f16e5bb4ae819ae4293f33e3061f019343bb62f0fd065c9ce419a01213691223b91200ff0019ab064a459c035884c1064801bb3062a0192c22d5bf009865104af81a2f1e006bac9a0db85a019e36766345b0007521004ab81a702ba06d8c28994f70ac1636653ed2b058133b7c865a06df2596812d89ea1f18ac1065ac19691801d4c4011f032700b8654058bbae3f5ac13221332fa6a9dc95329042c502bd2ce88006eb44ac1eb594c4241004310204bd9aac6096dc3c82a43cc187c07b52b001961065bc937e10700192200c6213041c0fc818f3 (cond (Nat.blt j 17) 0x101bf87b81b1dc12e03b6a16011791e5101bfc3ae3b65a8106fb81a753aa00b865605c9c18e22ba067d98b4df006fa1eb062ac1a1db01bf70669419a7964c21b052ec19f437a6a1065e17a473f53f606ac89dc1a72366b7eca6a050ac06f71e71e8065069a1da41bb4069901a34069d81baf06999858780fa46fd100eda8204f3003b72801665eca932904197167c065fc1b275e43f000d521304fc01aac649521a049c3b2a54a41069a8cf81a72b7ed96a046dbb2994a41fed93090569299764ec1a63d21b041aa32615f8262001a3a00eca86050885812b04dc03725841479006e4183820187337c065cc1a6163c6384764200d2a81ac41419b106794606a8418bf3f4006e0183747d4a11c187237b065c8037195c163a6363fe4a8069dc964290403b25841066b419e1b8fec6a041a7c062e8fbc01b21b306bfc5fd8c91f0196d964d21b0401b0060c06c4197306fac9e019fd068c41a2fb8ca96a0528c0321d0810fec748048063a0342117a062891dcc94dac99949418683a10f916e3e92ad43f062c829c1a7617d066801a6aea9fd5b0401ab47f00ca964045f0eb0df95e95c15b82dd8c6010a7c7eda6a07698c42416e5129006991e81a27728068941aad7bc5e2173064e45e0ea8cf0dead721d281068b8ec9cb406b41a516f3ae0076410047fc1a2206d9cb7001d504016b4137 0x47fb23b65a8109dbc62b44882f024b9c0237062e418b82a07b0067ad66ae066ec7f0b94321906013fddb864290419ef0cb865804b9c18f206bf01af8065d8dd40233067dc1a6f49aa89f1eb0afcb801afd0cb87580418e47671f77692ae068db86529049883219520123b009654305db019b7062dcb9c31d50601c7ea95a04f903b1d0601db86329057e80062b08b13fc1a7806ab01ae673f06be09b51c1c84ffc1c2b06ad02dd906017660639402590441641920b04ee81bf3066fc19b1066b418b9cbed97a05d72a5281069bc3b21d601061ed98c7ac19b80fec75804ee81e8193f001bfe067981aa242d42e27f3271ee0a0070f832eb10de9d46d1f5093dcfdc7a8f847a418f801cc81bfd0679418a22230628d0b10b49f8c981fc1c3d009762704025c84c1377681bed069f4ba01a6d06a841aaf06fa07ac1f81c2606a8c8901a7f06385300da96007f6590a416ba6aa06e062e4f8819b90076540041aa637a42c1c7d7aff662811a8060e81b2937a15fe819ab0f00d0dd0fcdeee3b29a81001b3f06b8cb9c19ed070e72a7f56c1001a234684ea066dd0001877069e1de6dfaa5a814b4a93ed2b041807e81b22373141a204e70a80613419ee0688819b4066c81abe063f3abf72681a65ec2b04dcae3fa9a81001871062c8a06da019a0434741b3606aeadfb25a812bd0678daf3b27f56c1)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1064c1c6550281430064947c0006be09f81ec18f96eb1c1c610fe187a419b606e901ca8062f56cccac1ab600987410418f006b8dec1384ccc192d442e1d420139d6504281b7ca94a0588ddfc3f81a340018f80766e6066c41b7f0728c18b85ae3260f80668cb80199fc1f801929068ad0b8cbc0276277068e818f80756ed23b06be01ae456b06d6751c1b3006b803b6a1e017ee0649cc8419a7068a4c881b3f1084e05dc064c403659541641b383223b5d9541090419b306be40068d818f4063cc446706ac01cae33b0e529a8cb31aaded41b3a08c80d90cac1ae2064c019b406cd8ecc07a806bd52b50b92b9fe90a0ca40063c81a3406f06700b7644051901aad66e56406acc1cab3386e6063990383b2e1e010ecb758043b2dc6010bf00b87520402e1c4810b86218059e818fb7e22f5065ec19fd2f623006ccc02194841dcb852905a81ea81b2f0ddf899099b7218ca414a37ef3fd2fe0018e706398bcccdf72190a410ec8658041921066941b273a40018418bd4adecbf98b0419732aa7ba009809841a2406389f062dc1aae06b89adc8943fb21e0146022d2a87b82eb067ccbb01b291818818fb06c8e1e9952810cbb0837fec8652904ef1ae8023e06aa818f806af9dcc2b4ae019f8301a4dc8ea96a04023a23c067f996b12a37b32e62e706c901c64fed93290419ed2018eb6a8 0x41b7d06cbc74a8dc93109040258c44137206e9c406cbd1f02e18c6010f4065eb6594ca4106e84ff80065e819fe06e80ff402bc064f4af42e9ca83067d41b3d4c1a6b06b9c1934067073cc193a06ba4752c2ec0698507f03695217f26ba06cfd1e1bb03c6e3aa5a8112b0e7069d80069f4193a0b8441a6906b94193206c8c196b06dcca73038d94d981ba37280c19e5ca965290418215ef46f367370001ced2b8069ec19392b90b672e30d8cd901ba10065321041bbc381a6606b88192f06c801968062073b8193506b93f72482415262e6068ec600d9321041b3606c8833620640ea2c49403b4c941069bc0064cd1a4fcc1b76065c0196e06c883a32a190a413a3001c6014800ba876042b9f90ce8192e06af4024c80c1dc93209041a3d63c06bb4006ca0ab840ab48192106d91bedf8418257a53a606d98f141bb20649401d04081141ab712f068eddb01b2d0a520df6e1bb4ec1001b252ab0a83c18fe06bc41b616f8064994071b818b60678c1a2912b06ec41cb5063a978131f620182206091e801b63060303ae1c6012f206dd818ff75c64c8281234064e500feb718041b7e5e3542630b07fb4c8241719420a05da0006bf8192334c070a8285bc419bc06ea81cae0638d6e4cc448c19ae2018f706ba81b3a0739c0258c9c1068d5518c8281150d50dd1b5d65906817e806af4ba42e1c4201) (cond (Nat.blt j 21) 0x1a85c63b041bfa4ee071c0bec1c3a0628418e506bf01af8fed610904b907063d0036a5c41a8d975a041ce677e53aa75c62b0518cedc1b2800d952407b67d96c101b365d3586c106e918cc1823062fc187b47a7b9b8ed95a041bb7953d62b0404d049732506cbc193c070ac1c7306cb41c7d00ca963041a24069f98a46c01bec00653200418e006bec0314c941a96c52b05ae9adae1f14ec16b706cb12f81bfe07183f7259641061b818b256ea97c52b04dbc1baab8ed97a056b25cf58ac1fed6209040141c7800db967040141977068880101cb8003072e400c1ceb0065e90050728402ea1c81003072fc0081ce0001ab1065bcbbc3b0196c06089d91cf01afb06506237937a06edc237b53306091bb01b71073dd1fc90b506be4a06598ba14f81b372fe065fce94df18914a819ef5048c1b6f0fa13e06aa40065b4c741841903add8c1a704b337206ed1106cf0b06ec0206db81b3a0e6066a033be71cb41af847e00196c703a9ce81801ac18c19f7068952f12881af7060d0196406e9402eb28187d10b89f00da961047072c81b6b0ba641804388071f0e6065981af52f80eb841805b8d1e0032a4cc1536fdc93290402e42e50f92bb0ab6280024c385ce508cef81a2206da00071c4b8cb892641cf94c381fd8db0196006bbdcc1ce01a65069c41a67341b2106bb54c99c0193a2f206d2419fb 0x100feb84041b355e60029028c1b3837643d06e8019ad071f01aae069b01ce406df81cee073117941ba419fb52cc025d5081537621a057f41bf806384cd1af404ff7258a4172506df8007e07c3710a3062d8aedfe81b7f1cac81bed141b2b00dc213065d3486c1b84c21b041c8efc007a07f06dec9ec9f2e3aa5e817773bd00dac19ffc65d21b055981b24279001b2b07707636906dcc19a0071bc1aa17b84a2068fc44305360657e2067812a41ce1070a549c56fa7746a6188628329256e01b772785f206c8d29b18f486c1749631a041be32a806688a981c73001d01ccd98189efc1b70065f41c6c069f9ed51fc19bd4a6068f01cbe1c1c260e8410805bd9a8803a1d10100c63250403718c4162132206cbbf718ca4153152e5b006ef41b6f5ea47e2a2065f0a801c6d001b81a8c701b6a065dc1c66072b81b680769418a5062c41db706cb8019441c12f20dd9ae1318ac15f706ca8006a073accec1bc1a41ac1aff06d9c19740718d97b6472069d5eb01be306dec1bb300ba846043b6e12013ac0ba4108057f56a418f906c9bf719424106080a9c1b6506482a325d6817a9565351bcc9c1b34a4c951a07727d96c10018818cccc19419ccd01af7075a4cd40258858106cf8196b070e907ad469069b1e8c1bba066ad1d01aac06dc803b6e081b8eda7a057857b48b8bc909403718cc16a06e2))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x5ed41c3a06ba81e21063ac193d87ba64a053f400e93bc0ee06db0187506a981af4060ad3d4b6ab7a50c96318041843210420162378506ae9ba5b841dfa073f81ca20076202049a41bb36b85f287ba52a05994321c8201001dea06de03881bf00e30e03b60e83bf501975077c81a7a47d2ff0c965180432595201069a95081b6e320060c598418a15d68400bd3b10e51f77ba07906a8d6817816358001b7406fb0ec82fc2f03901aea7ff4f2060853ac1dee069d8eeda5a106fa01bea061ac1a7c479074a019ff2c1b6c1ef071e81ab2060ac95707bd7b9feb962907f298ca41fea6329047cd9f155f836a664081a41c2b002e01a7c062bd5ec3ae5c6010c97548065ee99681067994a01cb700ea82dc186306f88306d9079c1c7206aa82063bc03a90b33a70bb06dac2d41968470077941a6d063d01be1081b631ed7b006f069e55d96d850c00b50ba069c81de42e12bf675363397c400b1074e8aa29d7486c1522063a4ac1ac4006efc2c81c393a50af0b7063c0026104413adfea9629041dbf0699c1a6db8ca97a0485eb33d2b906cf018a72a31e6cbea94a061ee996817a700cb84004321d52010fec8480723aa5e81001ba306eb43b2e12015657a50029c1b3b0a60a9073c41ba3076067c019b0069bd2e41c7f06ac5fa12c81d5446006089599110c898e98e18d01bb906fd4bd65d3086c1 0x1095b018fb06884aa199440a0004b41bbdb8d652a053b54c4fa41bf6141cb6c8ed97a05bd81f598803f7474291db2fb69e81001bb8078a8fd92841bf20ec0ed00488fccfd048049c1bb7078a4fd4b5c1b2d061894d4186407d0e30e46a43b5764464072fd6cc1cf3065c81966079b01bbd0e7062a818a27b0071a419ec0cb854806e1758ec1b85d62b041cfc181c7e070e0032a5d010f606188329d52010f4a75d62b049ec1868063bbfb594e414e152547906fa839039400ff3ed06cf59f01da2061f019b2064f039419aafed650904006eb43e03f4facd06c8c183a5240730789d2c818a45ba38706acc186c06fcc1ba506a06af48a01a3e5b8072cc025d500106ba81c6e0d6a10ec192f679fed651904ea5bd1cc81860064d81d800f20fa0f53e80705b707890406ac01bf0067068ec1d3e068d41c200769cdb8e8ca00dca6705ddae325d2810b666d3a6001ba70f20f10f7201bf306d5b406fed2b0706bf418344fe00ba76504506ac81a375b15f10d9cd9b50d432e5d2017ee7ea5ae501beb6b0001df60ef3e2075d4187b32b3a232ea75d63b041b7b060e07f9bb01ca92bd003b43acf803a83c8332a081af8060b54801c3c07407a06de88901c9f9c3910c40068fc3c51ac1ce5072fc19ee067c9ed81c3b06f9c19e806bb41e22063b0193e0d3fc0068f83c01dfa46a06a8830739019ed) (cond (Nat.blt j 25) 0x57acfb81c730ba061881dfa6bc3f563f0059c5985b10e8b07c06dc818a757a0e2077b41a2b071c99e467277e9b8ca74a0403b29941c63ed2b069d3486c106fc00078bc1de316243513f19b801c69068881aa807706db41860241ac7062915b82f41dab06a881c3d14183c3e80a70708c19a60c96218058841ec3071981c99f4fbdba5fd42a5ebc1a6f0aa07583fb54ca415b02e2062b0016413c067ed6b55bc18ab73d06cb01a6d567070c95a41d3e0b35af004f81e2b070e42e41a22071a420670c1cc1b69062815a81df06b2068d01c63635061e019fa3eb06fdd7f95b9cf01a6c3fe074f4013d078a84e81dbe13c43042f0660097623041c41b67061f15bc187e5680b70693ef0ff00da63304700ba842041828060d1ef01c3506bd419f0068c0182e061d0180406fd57f57e9d2988681072a18e43b69d20173606b062880062fc19a9072981dbd771a73d62b041d25004d50981c6213a42806a3e806d801877503ae15201742bc02e1d1c1073c03b17911dc3b6dd20106ddd1d019a2065d90b81d2306fb418ba062c947e07e2071e419fc0ac1c19f2062d019f066e065d02a419e2c8ea93a059073f9cbee0f58ac10648032e0c601066e419770c852180418b2c8ea95a04006efc4c41be112c3ff12a0a7062b2e1f58ac1283ae086017c1b35078d41ca90718cd1fd122061b8e0c87218045 0x10c494032e10810a3006b9dac3eff7258241070a5ba801a61a74781ac47a351e418a116006da81bec0628c1d6c1818e9075e82dc516972943a7ed5236661a00ac6a74260ba54180559e95358ac1b8eda5a0401a21a44741a81a31a024187d13c06d981be800a96330418e4062e82c81bc6b9398021d0481068940215048163f06fecffc1c236a0067901c61252418520a050da7520907aff69e8100207b88ce001781a00a47d362c066fd0070d003f69941181ca509be8d6b64270f473a011a85d85e45f8289162a066f41c3a0ae06e9018bb0780664bd381c326e385ba62a061ee98a813fd13006ef01bc1a2706f9018e3343ace00c8754041a20069005c85e45d45e81c2a074352e41f989819b9281c2eeb7fd6b05af82a41c353fa06dfc18b60eb84080402150081062c81d330ed068d81bf32f8073841cab754920b0418bd56b0eb754804675ba62a0438d5e50c41c62073f9084006d192c90e43972fae12810e2010f45a45b05c42841d445fd066c01c2d3f2066f04941bb169b074a5006ddc18ae06b6439d49c18f4063b01b92b9fe9ff01d3d072cc1a360e66e0061068b018ee6a8066b838c19fc6ec06ee418b800a65350549c2fcf88321d4a017419f4005a45a0d6e107e06dd018a957c060dc183d094913005a05945b41836301c41f41b73062a15ec38c2072dd8ac19ba070a41c21)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1074adcf003b54d41073eae5bb56c106590a132e1d4e41b87c65b041df5428001ed8888627ca753290401f00781f3079073e0a06ff8193706233f0b96318040298c8c1da63209041ceb16906fc58f8193c00653130445fc087531805881d4e58ac1007c47a61d6e8ec113f077a98ec01ea0704bd1ef1e66402a58dc1077881dbe06bac1aef062cc1d38073901c3800a930305d064c2c12442357f17f3073b03a1d060156e87b964a0401e81e11e9076f41aea072ff72dd8e4106b941cfc062b41be407be41a2f0cb7518041ebf141f24075f41db7065ea9974cac175ba64a044d18bd7b558000651bc1e4076e01ae1073e018a906b941cba06f801ef5068ac1ebc0065323057c01d7306d9c2e994601131425087510804006007b801b2d1b81e04ae1bb06128c9c1efb0ba6218040369884107ffed6429051ac03b58d411b000da643041daf0ed1e006ae01d7763e07b84890025d0841065ac19690759906588281006e12981ab7735076b119801b11b31b2612906dd2943881da5063a818ac0818fe06ffc1a6052e486f85d1cd1fe119401b24a25971b60ba63180418aa169766dc63109041835072b81d6c0639c1d70076896dc19448c02e9950120197c0655b85b7072842b1eb01cfd1365d04241974d62b04c0719c6e1cb8047c1b0070f91075a019797a91641a20a21b74ef068bc1a2b 0x4a078981db2cb9d63b0772a54e41fd63209041d634e5014a08d8a23752a23c0bd0718803b72c017aa06fbc1afe06ba81b2a071c53a41f653bd00a9603041875061b419a106ad41de613b57a0a2060c41923064a48b8193b0ff066f56c588c02a5d1c1532a60b041d6c078c81e2e065dc1a4186f660076a9506582c10047bd00307b880081ee7008ad4842cc8b82d01f4de81941c397de4840759cc065c8307da8cf81de907084197a060081d29070bc18c1858ecf660381c3f07694022c52022d22a0b223207c3790644432ffb4c424107da0cf01de706ffc1978781c37065b01d7b1b90677be13c07594197072c75fb11841d3d6165c1e2b43e008a01e8188a0717bf7a9074c85c067a510315fa46f803298cc1001ea4074b92ddd9402280ad2250ae06db81dc3b81d8dd1f070cc1a662346418fe636070bdb840781d9f95ec50f01d28769002ac1a282230ac06db01d5d5cdc9ae8325cc6010c97418041c2b6bd0088c8802a02a41c8dbda070b92fda63290524c1a01d3b065987079fc1cfd401c2373e5fb4b014196e51762f558d15258c68100975330432e55201070b801fb0a31fe4f106d36a541c29137a63d52b041bf037f078d0e8001fb0a11fc1f922106b0e24c1c27064f0da01d6b1a95deb803718dc112b074d0193f6fb069068e489ca31eec187d0628d0c06b803714c41) (cond (Nat.blt j 29) 0x10741272ad5e506c841cba06d00a80a949f04995cc1922241926075fc1fa3078f41b6a0779c1c650739cb072ac19e2077e418220ee1a6063801eb1078c40259008166d00641010498c373d27700dc621041a25064ac19fd075e81921261525078c01e7a06c849a01cf4015b8a843a818bc078b48f818e25f800a741404025d040107c9802a5c4c1009e09d81ac3f95ac9f41e3106790ffc1ce53f7061b01b6a06c98fe16f018ea0e626f078a418e0009741204006627606827b060075eda0819e20738db901b22075c41e6750006526f27adb632090587803194d4110187907e875b63b041f62075b47b01e71da53209052881977061b400605632755018f6075bda281cf74a10087536041e600073203046072d418f0532760b0419b7061ac1f78077b0025c80c1732960b0765cc8241073843889856b80268701d641e306bfc1ca6064f5cca982c10172670ed60018c80c1073a4a401d6b071c419a8076fc1e2d0798c8a81d630dd5258ac1075f81ca406ca53901d70626064c44073a81d6073c078c13c8c380264509a48071bc19a6076f41e61228075841e3f0798d9c47b87c63b06e1718ec1078cc4bc20b01e1061f81db9009981b6f0097535046c81ce1732920b04023e39140390fdc63209041c68065fc1db6078e88841d3a078e07075881d3813d734071eb72e58241064a24ca982c1 0x400c2076d000c2ac1bb40032bc06ef400c1ea900207ab802b40a707cd42944e41cbf07e7c807c9c1daf22e22d7ab076c41cf106ea85ec19a22c19ee076fd5847077b460e8574062c019ba0d4c6982c10e6002904e0ac828c2941f332b75a507c188b01dad076dc5e41ba8067b1ea5d066801f25076bc9076f54fc4572cb9d65b0419b9072f019f1076101e20741960b043ad3f818b6563063b002af135072e82077a019f3681eae6e1067b5af00134078088a01db3076a41b6a06691906fd01cb56bc76700ab41f44c9680ac81f98072e0c2700ff0fb560009631204c0798c407cac1da90c1db71fe16806fcbfb18ca411b953906094013072d06f919e01e3b00aa44b95f0aa01e4aa8826c0f72419310d4f018210fb23c501cb406de4032a1d417ea076a41824065f866b606fb81de1067b1ea04004b0a9c1e60067cf714c4241061f802aa2a60750b70b10b0ca87539052d81ea300a8c4a4e072b9cf08c01caa077c800649030802a1)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v666 : CC8.value h 666 = h 2 9 10 := CC8.value_turn h 2 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,false),(666,false)],[(291,false)],[(1931,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42ea08601001a02e9c8601001c82e5c8601003f42e1c8601003e01d948601003e42e1c8201003d01d948201003d42e1c4201004bc03fb7101004b403b72d01004ac03b7290100900fdba50401c03b6e94100700edb950400ff00eda950400af0fd00dba920400ad0fb00dba900404803ae610101000cb984040000003f0429802ea610100d0a400ba9760400b800eb8740400b600db8700400b400cb8740400b200cb8720407c2c002e61cc101d0ae00b98710406c02a61c410039803b7190100380036a5941002f8036a58c1001b802ea5981001b002ea590100b00d98650402402e6184100900a97650402002e1d84100600a87650401050098765040000000f04000007c100987630400ac00edc540400a600da9530405802ea558101400ba95404006800b875604006600b875404006400b87520407c02dd950101d00a76500406c021d9401001d0036a5141001c8036a50c100000023c100ba9460405402e1d10101000765460403801d9510100c007654204006500da93504006300da9330402402e1cd8100700b8732040000002f0401d94d8100000037c100b8722040600250c88101600943200405001d0c8010120064320040400150c88100b009321304024018c8541006005210104010010840c10000001fc100000cf0400c840c10000002bc1000009f040000005f04000013c1 (cond (Nat.blt j 2) 0x10edc6580402230ba965804017b0ba86580402320ed76580402300ec765804022e0eb765804022c0cb765804022a1740ba76580402670edca480402650edc84804016c1f10ba98480401ef0ba97480402230eb87480402210cb87480401630ba87480402390edc6480401e50ba964804013d0ba86480401e10ba95480401390ba85480401660b975480401f10b875480401ec0b765480402290edca380402270edc93804012e1b30ba98380401b10ba97380401e50cb87380401ad0ba96380401ab0ba95380401bc0b765380401221a70ba98280401a50ba97280401b90fb87280401b70eb87280401b50cb87280400f70ba872804017b0ba96280400f30ba86280401770ba95280400f20ba75280401a90b875280401a40b7652804016f0ba94280401a30b8742804017e07654280401690ba93280400e10ba83280400e20ba73280400ec0b973280401770b8732804017207653280401ac0ba43280401aa0b943280401a80b843280401a60c743280401a40b743280401a20b643280401a0086432804017e076432804017c0d5432804017a0b54328040178085432804017607543280401250ba97180401390eb87180401370cb87180400ff0ba96180400fd0ba95180401310b875180400f90ba94180400710ba841804012b0b874180401290b8731804012407653180400ef0ba9218040067 0x4037bd6521090403799652109040377da42109040375d942109040373c942109040371136984210904036f974210904036d964210904036b954210904036936afe32109040367368fd32109040365366ed32109040363364fc32109040361362dc3210904033f360db3210904033d33eda3210904033b33cca3210904033933af932109040337338e932109040335336d932109040333334c932109040331332a932109040085f8032e32f131983210904032c32d973210904032a32bf632109040328329e632109040326327d632109040324325c6321090403223239632109040320321f5321090402fe2ffe5321090402fc2fdd5321090402fa2fbc5321090402f82f995321090402f62f765321090402fb0fedcb80402f90fedca80402f70fedc880402f50edca880402f30edc9880401fa0fea9880401f80fca9880401f60eca9880401f42790eba9880402e90fedc780402e70edcb780402e50edca780401fa0fcb9780402e10edc8780402a30feb8780402a10fdb87804027f0edb87804027d0fcb87804027b0ecb8780402790dcb8780402b30edca680402b10edc9680402af0edc8680402ad0fedc580402ab0edcb580402a90edca580402a70edc9580402a50edc8580401ac2310ba98580402a10edc75804022d0ba97580402610eb875804023f0cb87580401a10ba8758040277)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x50a7661d52410109f261d5241012c7fb2e8e41012b3fb6a4e41005e7fb6a0e41012af72e98e410129bf6a58e4101293b6a58e4100fdd28b6a5d8e4100fdb721d8e4100fd36a1d8e4100fcb2a1d8e4100fc0fc7661d8e41011e3f6a54e41011dbb6a54e41011d36a5d4e41011cb6a594e4100f8f66194e4100f8726194e41011bf72e90e41011abf6a50e41011a3b6a50e4100ef7661d0e41011936a590e4100ee0ee661d90e41011836a550e410078366150e4100ece61d50e4100eb661950e41010e3b6a50a41010db6a550a41010d3fb6a4241010cbf6a58241010c3b6a5824100e8d0bb6a5d824100e8baa1d824100e836a1d824100df8dff661d82410109bf6a5424101093b6a542410108b6a594241010836a59024100ffb6a55024100dbe6195024100febf6a4c24100fe3b6a4c24100fdb6a58c24100d9f6618c24100da0da661d8c24100fc36a54c24100d866194c24100fb36a50c24100fab6a50424100f93b64c424100f88f9b6a4c424100f80cee61cc424100efbb58c424100ef2594c424100ee8682610c424100ee2590c424100eda190c424100ed1950c424100ecfb648424100ec77248424100ebcecb6a48424100eb4c9e61c8424100eafb588424100ea76988424100e9f6588424100e94bee6188424100e8f6548424100e872548424100dfc4926148424100df65d484241 0x405e4a95d32b0405e2a94d32b0405e1cbd432a0405bfa8d432a040533987c32b04033c985c32b0402a8b5c832a04056886ba92a04056665ba92a0402a275b832a040523865942b040524525876932b040523875932b0404fd865932b0404ff874932b0404f9864932b040326854932b0404f9879652a040362849652a0404f5879642a0402fe859642a0404f1879632a0402fa859632a040338849632a0404eb879532a0405734e9879432a040571759432a04056f659432a04056d758432a04056b658432a0404bf875931b0404b9864931b040326849631a0404b9879621a0404b7879521a0404b5879421a0404ee53921ba90a040537721a90b040535536321a90b040533721960b040531532321960b04052f530321950b04052d33c821940b04052b33a821930b040529721930b040527621930b040525521930b040523421930b040521218530a0404ff521760b0404fd421760b0404fb4fc321760b0404e14f9217650a0404f7217540a0404f5217630a0404f3217530a0404f1217430a0404ef4f0321650b0404ec531640b0404eb521640b0404e9521630b0404e7421630b0404e5216430a0404e3421530b0404e1215430a0404374e2fda97690404354e0eda9769040433dca9769040432dca87690404bafeda95904042d4b8da9764904042c42dd9876490404b4da97549040) (cond (Nat.blt j 6) 0x1019cb21f65ac1019c2a1f65ac1019baa1f25ac1019b21f2a5a8101bd2a5f596c1019a661f596c10199e61f196c101a821aea568101bc1d7b712810129a9db652c1018fe61f592c1018f21db292c1012829db252c1019d21aea5281019c9daea5281019c1d6ea5281019b996ea5281018c21daa52c1018be1d6592c1018b18b61da552c1018ae1e59528101acb6a7f8ec100fabaebf4ec101abb6a7f0ec100defaa3e4ec100de76a3e4ec101aa36a7d8ec101a9b6a7d4ec101a9f2ebb4ec101a8b6a7b4ec100dbf2a3b4ec100db76a3a4ec1019f36a798ec1019eb6a794ec1019f363b70e8100d96a3b64e81019d2a5f70ec1019caa5b70ec1019c2a5770ec1019baa5370ec100cef2a364ec10109a9db64ec1019a2a5764ec1015b2e5364ec101992a5f58ec1016e661f58ec101982a5758ec100f8261758ec1018f2a5358ec1016c661f54ec1018e2a5b54ec1018daa5354ec1018d2a7594e8100fba9db24ec10169a1db24ec10169661f14ec1016fa1aea4e81016f1daea4e81016ea16ea4e81016e1d6ea4e81016d996ea4e81016d1d2ea4e81016c992ea4e81016c152ea4e81015ca1daa4ec1015c61d658ec1015be1d258ec100de215258ec10159e19254ec1015a15a61da50ec10159e1e594e8100ec212594e81017b36a78cac1017aaa5f4cac1014fe61f4cac10179aa5b4cac1 0x4c3d8d07acae4db42e58860167b2324222e600d6425041885011d8899ded7f4025d8c4100d9634046d07629cb7d64b0403590dc14a1588c372dd924167462c2b5ed6430904073a5ec5703290ad37d06000ed96504aa0a999c57dc2e1086012ad1ea134cac1ed9630904f858f88fc02074ab67724788a2c3fb64e012c4dd54675fe1003658c011a8569376a87d63b04a857c0047924a2c00feda880510feda78052919c03fb2ca011ba0fecb7805290aec857a46a5ea1c03650dc1cbd932a044b4e2d0f55817d05fd1cb65ba4ec10b76328072df65ac1011f8ad56808cafed9a051ed0e803b64d415ba429572a7f8ec126442463b1fe2565395b31e826ad94e32b042dd08601cb7d94b0404774a12ae57956d43d5bd2060fca87806a1f64ec14325b33b2a7b4ec123d421634a87d32b0400fb0e742f3ff5b0ca8d32b04a62b238011c0a9d5990d96c91b98e83fb29a010feca78043fb2a201ca7d53b0729f58ec1ca7d93b04a8d1810d909d5d13a96c96a07b47946cf72994e41dca93090402a58c41dca94390772a58e415772b257d4e9dca7549042e995201232654932b041d50860101cdfb2ff6ac1011b3affb6a81018d36ffb6a8101cc72ffb6a810119baff72a81018c36ffb6681018d7b3ea6281018cf2fea6281018c72faa6281019e2a1fb5ac101c92e3b71a8101c8adfb71a81))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x16ae06c01ec01c0516e75b864a04fbc9a50fcd9dbe09ed6f0ba86d32b04d882e188601017d5ef5aac766f4c5076421804a857dbaa194e41a86d53b059e149804b4542931b04cf445f422f43301edda95ab56c57bc3b0fa03b56cd2cb6a190e410b864280400fcb75805e883f2dce017be0fcb72805f8959d4f530f807c79390e888d07886e8da99952d13f53cda9d0d803b54d4100ed635059b4a80ef32e3b56c1cb8ed6b04ea1f0b85418042e1952015a5654931b04007953f5352c3c13f4663d7dec428837563ec2f66651b24eb0a0064cb7ed6b05a27d2796be65e998e01bcbcc000d9431048cd9a1adb72e502412e0001d470744f87b84b74b506f1a500d9435041c72e3652c10a106e66666aa84d63b047d03faa12015b43bf06d2ed63c013cdafc1c8300feda404a4fc01ba481538cd917fd6d460740d2d12b87b05ab2f6a1e81018bc8e0fb82dd886012bb017a49a8ed12e4ac05a18b400706fb6590e4166500c857b9b89ab17d8ad4aacfa4ec58a879579929c19005bf4e96b50672200680650647d2a0b243fb662013b72e163017d4b606b3c60098631049909a02e18ca016a85ecb8fed6a04276f62160af0032563e3750f32e7500a96ed3b04f8d1c4b847c5a9004a00c1a11c122302f72e58e411807793e4338dcb76390772dd4e4153f5f52282e80b752180404ad79f2adf2a5a81 (cond (Nat.blt j 9) 0x47adbb8e94294c948bd680cc509db88e858e83fb6d6010cb8648043b42842d32ffb6281eda8639045c72ff6a2810b54218047ced7619281538d86e32b0400fedb38054fc3fb6de015a95eb0fcb32804e7a00b80a46380a206194cb42f10dcfedb886fc7859b18b9c882f81cc26e84a722537957e16a32b1694290aa6ba2f537776c017a5dfc2dd8dc28c186432c4361be7210bb3fa66b0bd0725795bf0e87e20ba6328042806fdca03f2dd20156856456236a27c27e1feda6e93b051dc3f2d92010fcb548072f6a1a81cbda65a059fa192a4ec1654a93b055eadf61928107f6e7865d93b0407a05b35bd57b0f70aa0feda58043fb69a010f607d075074073060d802e9c881060c0bf41c4e0a2a7d932a04692dd7652c133b3396f06f8dcb95090772e58241a54d93b05f99eb82e9502011559003658d41702b2a1b64ec16365f827346b56c1306baa65d93b040180258c8810e526e3726371ea1764ec127356a1c93c02f07e65ad52a47a0f24fa0fb0fea878048cbd963a0402590dc12e51a753653436d6eaed96509049a09b98c559403594d41a85e63b0480b853280402e857b5a55350a430036a58412214632730b453a0aa6ac4abed96539042e594a0100d652504dab2e3596c10b8521806a1758ac16262af0c02a591413ee46636a01d6e592812b20fb366017f04dcb8649072e365ac1 0x1062edb6539056bc8f49a5e9ba5950e411e306b06c06e01d894850e5c98fb5f909fd7e0e9528dcd0fc5f98dbdaa98884c9ac8e9d2c48e5cf0fcc3ccdcc9f57b8dfd1d5cc0fbdaa19c03b44f43c44901cc78c7903150860123ac5d864a043e81d41c96ac99405e55ff63d3dfcc4bd0d9bdd79c32dcca017f4630063a018e05e15bb3e353f4bd277db8e93b076dfa4ec14ef0cb8328043f6dd2010fdb75805cadbdcbb88c8ba8036549415f476a77a0c75328072e3656c1c7da85a042ca152a4ec1d85e93b071f615281017c5f481a419c6e9fa4485a851062ec18b35b45b05ae3b63b45324b02be26a4e44b8228b7da86a05bb8182d6fe6ec6b476a0725ec00d962505785ce41aad9764ec1865a93b041a86704a0395d574d86e93b04182df6196817832dd5201547632a0405e81b10f85fa0b32b36a6668748632a05d618ca810cb74280432dd4a012b91fdb7da65a05cd5d94198a2f597a4ec13005c6a8fe1b957843c5ee43fb6da015f27204bf23d23b2353ab5b65ac56f7a272a36333d36546143346f6f27fd6ee6666fa3af3ad0a03b17a4b65d32b04c0aab86d32b059f18f9d618868132c0cb75180431d086011f417d17c17bc7d654a0432d95201eda6539072ffb5a81cbfda6a075978cac11fa56000a17d6f44b33eb6b837f7762315aa3374356e63a377832163c5b40e4664339463)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x13b83b43aa0af0a60d8621804a8403b619412290b32280ae01998722b1766f6159e0192862962342b4295253332bf53952d7640628dd899898e1ec080e13392838c1e8444036d94810a400edb65040108a10a14d9d858fdeb58999d5880af198c5cdbcccc10994a9cfd8d451c1dc192552227a7bd0e500fedb4041838064b168ddc01d1ba1c997f588403fb6d816656af18712c205f04e49297a16f0188b061501e4e981e006606646726ae67c58d22722d1706f030192a0648988d7fd7f57ed09508d6853fccb4ae54cd49c9ddcf8187d76e73c7246e67ba63c0726323377aa0c76328042e83fad9201c7da86a042e8f0bf07107c200372e041cb8d93b0449803f6e1411751320b865280761be4ec15bf5b3671f6196815ca06f37c06e01bd1ad8e32107007107207332b26f3277a87b806007d0b92806712c182746a7396351fc16500fedb004b2216667745332b12af2793ff62a6205bf7f63b73b133f3b94b54a74e3766061c5d89db908d08765b8cac14247f70ba6218051375da6e32b05bbdac43fad960137f37b00edb67041d41b031d4860107a267c7da65a041d07bd952a4ac1018ad9a5b06085ffc03b6e1c146113a72e31da94a4a9ca94fd4fcd8817d9fb1dd0eb4e9cebd2ad1f52e5cf018676b03f90ea7ee37725aa99b032e196010cb821804dcc036e1941db8e96b076e38cac1 0x10c8652804df8cc3b67d4ec17a22a1964d53b041c418400716ec7f67207e6063a4197063f4ad63b0cb84280595b8b8ed94a049f5bd81b803fae941fea93090425b917e4e543101ded463e069001adf810e418c182006385d98bb5fd948418aa6f600dcb82049c5491be418e24280cb854805f2770680dce902751a52744e5da6530904006726e6f67707bc060e93f418a66f2065919a45c56cc02a591c1536fed963905094bcd2ec0299514146616e174cac13e11dddb23b65681954d32b04063a6382fe1ea85ba32a043faa52010c8521807a9bf4ec1c8ea65a04069f9419397b376972b2662655323aa5a8128186813fb64c2411c800d9655058c57cc47b401646e0704707b3a6d952a06a57b4ec1fed9539058b723b65a81964d32b0406bd6bf064b58ca9974cac16296272eda65ed3b07aa7f4ec1232ffa9a810bf0139ff6994e416fb23523600906c2a9061fdbd0efc2c4ab5eb9ae018a17b4064998ad2fc18abcbeda6a05be442352340c86548042e85188d52ed5bd3c596e8ca817a3060d518001418a77346b4061f52ed7dd18432190a0156cc8eda6a048c43fb21e01019f99b0d2cc23106188183e4a317c7701deb15acba4b9cac50dd9898e17dc182e0cb721804fb8fa0ddb6df8cac13ef4eb4bd0609018734f977c7786f05ab0fed87805e8d0e10d81ed0e8182d0683b67276e9061) (cond (Nat.blt j 13) 0x13e837a06c0c8632805fb0bac1b02f02b000bc474063ad9f032e14a0100b865104182f4aa7a5061955c018f97656303e65386fd5e0db6543904186e066c01862db86539058b14d05c87d11d000b7061895b418f676206e060b11fcaf95c419b64a72297667a27e0064bc19b46b90625af62d3e32e56fa0b6061b0e064e588d69d1dcd954b480dac4414dd41ef21bb52c1078061e41b96d11d11e8d80b8d4b80060a92958ac18a84314354b54b952f52d5b347901ab9ab003b50d4157217b52c1727061f41df69950e4107700183b73f0f30dded1983b8032195010c1cc00ae564063b5ce419ab6b013c29aa0db000ad060e158c18ec7386294906634a985ba62a042a5d72192810635234692b8002a9ffd1e8ed9bb51e0183f06489ce5688ae02a43b41835560063a5cd418402a50c4157f774061f019a66ab061f92060c860ba4218052b002a509c14276376a1009621104836406e86ba32a04a00291dd5ecc1879065d3fb650e415f9065c419be66b6755fb86ba42a04025904411d69d3fc18b0101c01a65974cac1a94ed3b059e400c864180432188601113d80065c818680618365950e41db86439041a01d800787697a14320608d4b801d508c12a3065b8a881c41d5e406cd3cc00760b97eb43e063b1d850b03f9dc5c9418ee0608419752f82fa2f6060ec62a3300194c8416b86b4 0x7727d96c1ec9f65b0418b9068e8193f06297aff7228147b3bf0feb7280418ef6bab7ec94a0418b25358ec1004b418b8068b1d88195d981841860281a0032a4cc128bdc9f63b04d85ec8012a73b0604760ec8548043b20ca01062cc1a2773d06076171eb43b21ca01dc8f63b0721758ec14f322d427060e2e32a56817f2a758ec1b8ed95a04ce1ea4012173a227060e0dbc1826061c15062b01a2073664183a371cbed98a05da564680b753280418ec46b060d1cd803994d4156e4c187763e3b8c87e65b04477c2e722becfda8a04892a1758ec101198182f18ff0182db7ca95a054ca9e63b06a3b6568100eca86040749532a05388187b06484186b0fc8728050f4e854a4032a1cc100fca840418b053f67bfca930906df2a5281729431a0599000ed061e168c192c778067b019650618818327b877c2419fe0096321040258c8c172472053b06190025909413a4ed9f63b058a4dccbdd0ec18b60e87324354b70a13ebb85d63b05fec3214ca01954d63b0429400e5064b0183a4b57b0061c15ec19247706613d1f418f41419b563b3f12818d58dca04a8036e59c15ea5ec061e45f83b659201066e8186c0065436051f88847f807e42d1e418f06a11c8064ddef0186c63d36336706298186a0c5ec0261904147c1ff1fc002fc18344a776e064dd5d418fe76a066f88061d1c89bfae1b54ec1)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x157a122720516430a0588c01d44081066f56a1492a5b0cac17a177f0eca978042bb293b4ec100fd93504dbae1b292c1ecfd98a07b2bf4ec12bb0ec8658061b28ca810159939819ab5ea007521204e5f16ef00965220418f9005ed4bcf007632004192d0ae067941925069dc1a7900d96310403698c410ed6328057062f94fc2e58ca010ca63280419f506390187a060f019a2063b003718cc1749632a05d658ca815b857e3418f9063cffb5942416b12697e24bb3ff4b947f7f006f064c16fdee828c1cdb9c1e42911cdbedca54c681064f578a1d6992c1dca6409040063e1ba4289e996f418e66ad34193c0c196e092fc016c063ddba1e94c064ec025cc441065b01832069a9e8028d0941a7c0a00a206a880258c4417a50a007e7b32cfd01a30068b818eb060dc9c91b81ac3b2dd601754961b05d5258ec15392b3064c11b6a1f18ec132a7b706407885ca94a06d72a52810648c18250fecb58052b480680ec874804067543f5a5063c8016077500f653505de0995de803194d417a75ae073062dd9f818e9068f41d81d01c8192b061dc18753b04f43ae3ac7b1007532005e062b01862063c1d5321f58ec1150f81a54a880638c1a64065a403fb2d014a53e93001d08481063e5b92dfb6528106c72343f062f8006e4a4061b5dc5dcc18e387ca95a04b548fdea2a1718ec1003254ca01061522 (cond (Nat.blt j 16) 0x419ee06aec4a41af27f75473e3182b43455c5fbdfb41c45069066e9bcdc07542f87ca32a04c0018e073f4e37f16018643fc06adc19747b532257b5e5067b01a757a931bc420b1442c006ae062fc81c93ed29fa90b2a5bf4ec1007c01a741ac42e0f1379007bc28c197007e062f1ced2fdfb5406180fe01ab37b12fe577069cc6adaac197a3f65e1062e019e806ad41a711235a36b76b30f0ebfda8a043fadd60121e8c66eb082acb0aa03fb298e410f087ca62a043b21d6010002590c816612f873d00d91d6588681b76ed3b05581ef805a9298edef5d65086815620078418a8075065881c018ae72d4b17bf1818323ea06a95e8cbc01a6517d67d5b3064c03d55d419ee3c025c84c162a7706a86a485ca92a0438018a06a10b90e407db5c874a041ed5e1cd02958e18d9af1d6590a8102a1f0cac16a1067a189400fec988041df25bb4ec1b5c964a0401b60629c1a3a064941a83a8196173206ad55a99a15b16c199918018292e76f86b4fed96490403724dc16260b57b25dc8090c19e10076212057f58b548dca40061d41975065dc806684193d5a257212a728628526430a058ac35b3719520a0419e50158ccb438c193a06ab1ec41aaea95c32b054b097a87a628bb76ca4b04b3772e730d38f00186f065bc187d0098651042fc193606aa1eb41aaa066881928009651204f62038ce819b7 0x1265065a819b4062b83ac3e41b81a32065f8762d0f00f35ad06db41a76069c819b8067b059dca58c28167006ab53c96bbfb58c241feb960905ac04cf5950c241b7ed65a040068065e17d419300659019ae7ab0065303041911ac60096542053ac2e595201065bc1a3b0678c1963749652a041aa46b1b96ed3b04a060d16e005f7529060dde9419e44605ef06aec5b769950a41495098c2c16ad3e741d8c6060c4182f3e1062b07f030aa0b22ceb8ca65a040066880261484163636306896e3a99681001937068856c18d1d25486810699801d04081719420a0565af0095412041a290018f0066e10d002e6144133b0b95218056a418252729bb4ec1b7ca65a0402285be7740065425059f42ac1a343b74f7060959530cac1478061e5790193b06aa8789b884e81939182844b848c3c0cd418ab116832174cac1a85d32b044943f0fb84a40137066b81b2006095ff5feceb534613ed0a343d85ca32a043e80221dc95429053c1ff81aa41bc42900ca963041870fdc963906a170cac143332c06292e3b256810fb0651bc7f60018ec06bc819e06f906cd99cd9dd6fc19a4068a15058c2c107e662729541a059bdcf41f819760018e9062fc2b01af3754932b0418819780a67630c02d950412b4066dd9b9bd1a0018bc0a9065d829018e27614e57f36818663fe07006ae5edcc915f419a05e716d3fc)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x69f250a8122dfdc943904195390193500ab49d819419138c1934012c92d1ba01a310019ae1818f463f13f132068f06fc197c06706cb41b2976b57977973900a975505bd018a81ac069dc1ab706ad5eb07e99aa1e98ca81671a97c32b05880026150416fd0648018a107e07b07200196913a140261d44163b2c19760617f172f7334f366d069c81941ab21296f3061a57bc019509c1068ac01d90881004d81b660688c2065cde7ee7b666c6e23b100a858d41a220076520041b6c065cc1969065b41b66134068ac1b7f1ddc08269145d529803258c41063c13a59965c32b05090187c4e000dc6350401307ec46a1b042e484d10885f5fa8027b0689802594d41009630305f841b7826212d7e94677691ad62f31cadca5dfc18ec17adc96539048111f90a8e4e41304620ecb72804ff418fc4fb06dfd26677ed6f506a998bc196a0f8da86309045ec0067d04a418f60639a9d7252c14be067ad9937250c2416f106a8908d8ad3dc196634fe4ab8ea96a047cc7d0186c0069419fc06b8c19e4063e03add4a016604f47e66ee069fd8a03ae19601145911d474a5009b819f906db48dc025950c11a1068e87d325950e4176e06bd8192116d16e32a5a81b8ed96a044fd1c018f1fdc9309051fc0068d5dc0193b067cdec03f1ee10d8fb8ea72a18c241062e11b4fe44c50c418ec16cdc863090439c0 0x41ba2348b81aa506fe5ab81c35772063201b2706c8c6141a7f57c0639818e473606afc0325914100d984504036591412e00631f84a91af01aa8976e088a81aa17ee5ea063d04ec196706b4a843b5323b3713c418ee002dd90a014727f457c76e061a802f3181a7e061bc1bf26a716173d729062adedcaf0183b0aa1264361276efb7ed96a042dd906017f157976b0619c0067853f01b7e066dc3062c9d98015084810c06be63e06bedce0006dd42e994a01069bc8801a77061a00250c4c10c197e06047d0a13732fe7f3075431805da15b818600329950e41a65c94b05d9418b3060f41a6c00b999f07e81a7106f941af50e75218045a51d59f5ae41aee06eb419b843731ddddd54ed5a4193800dc437041bb4060e818e22621e514032a50c14eb5819344f9a86c32b041969081e41c498c99018bc00fe4fecf73b0159018367b8066cc1ba81f4069ac1bbd063883b2a5a0147107552b4a93f70659023f9739421287905800066c4313f160c86d32b044f418b501ed07853d8fd6a53f4ec1062cc02ba066b41b620699418364284e61ee77006ec41aa74e70754108041a7e26006e7310ba642804446a06e5243f93fb064f72fb6a281dc86439052804dc6edff9eb9bc81a3b00ad4196a76b06ed06a8a065a019360649b299042414feca86439042e1906010eda8780456e56ed06ae2a3650a81) (cond (Nat.blt j 20) 0x17f66f8332a65c32b052b32e369ac1067c43d0032e1941b8eda6a0419bb42d970cac10698819e20eb654805bd3aff71a8152ec65d32b06df195281002070c41a6f6ec069b47a83c97903ec186a5a4070ac1abd068f5de01b7f4f46f8722063e83f46e8193006d85ab80067e1ba47a46f01ae626906b801c32064dc2c02060943c42adfd5efd88c2c41a6c77f06be819333b806d881b60060cdbf5be5aec2b9ab4599eb419ae064bc192d3f317c1651b556f16216d002bc19dba01be206ca41a25067ed5801941b6306f6ec06fe81b2d0688419fd0689db1733f25c462800a94250419310638ea530cac12ad4e44b000cc41bf7067f819fa6e906891806aa87949941abc7e76e55b946d093fd2bdfd5fddda41ec19a2061e54dd5f47b85a47bc8d80330068841bf6067f53067e41aa906ee09901abb7e6070bd388d5784ff00eda82041e419ea2841631f5162feca939057888e4192a166173574065fc7fbf72a4e4100cb1f881c2b6d5c2dfb69a812f400dc961069934cac1761573b5ca64a04d881979ca6d32b04006ec019ef06fb01920063f93e068d5ebfd98a044e401f9965dc3b04a901921063f418fb0a61684fdca9fd3b0548faff2a281ec9fd3b044d2dfb25a8100bf88c81aa97b44631b606853c56600d9653049fbfb594e41063d14f0bc32ffaa2810019fd2fa06ea01a69068a41a73 0x12be06cd4186006fa41a35072a504e67663c19a40668803b60d4157b2264d4201bb81d3d84fc1a06068c16fc03f70d41964dc3b06d9770ec1ebfd96a041b0013313b37136e06c841960008081bb206cb81ca0065ec307288197d57506f071f12fdcfc1ab406e74187306af8adc18756132a4067d01894d57bd5b41a282a8494001b2d071fc197a00fda3504197b06d06c061c41c295ac2272b50668dce53b84dd5ec2804068a178ee3b29a8100dc63704184197d018c0de4194aebfca6a0467c197b001abd37c068071d52e1ce019c186c0709169d606c9c183206eec1a27071ec03660c41200324c881065e0197600dc9350699770ec166a66262c068dc19eb06bd43b619201061ac193500db8670538c1ba54236dd067f7aff69a8100dd01801c6d4b07c186406a8cd91cc01aa506ff15fce06abc1afd2a806bfc182a964c32b041a28501ba606e881cac3055251295bf4e0067e372194e41da86539043b2192010ba53a275062e0183a7aa06bb4036f060941c6e264381a2c0688819e0a54c32b0729944241ca86539043b6952010b86518044842f8ce1e90036a544106b980501c614a47244c02594cc1060dc9ec1af2071981a6e067b83ae192017200fc47c53b23b067950155f02ebf7194e41fdc953905df81a7164c952a040dca95390559c1abe77b00d80c2c183006fa15ac9d01aeb))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x451f600edb8004e4f5401873061941bb0070d11ac19fb87d632a054f03b61d20106a912a83bd7e8006e068d50903b54ca01072f403714cc106edd076033c071d01bf306dd43ae0ca0187c531a0419b206a943adc8601c8db65a0723699681b7c532a07b6fe5ac1653a90b041a7906a941838cb8d63b06e354ca8143c0177c180a3f7714071fc1b3e068d12f53c99dc1bba070c81b3406bd81aaa067ee99324ec10eda328043b69920127d00d6531041ba8068ea9b654e81a4c953a07fb654241fdc9509046998941a7600306e940299065ec0381cbe01106cb003e60d4100f5003e50d4100f494f00381b2700d9835040341b2300c3803250d4100b3002a50d4100a1daec028196e00a7eb0097ec0080678401c19e20060678c01419e40040679400c1ce1002073a803b406cfdda01cb3064c0ba09a08ec1b67281bb706da440739c19f9067dc19f315ba0d899801a2706de4906b8cd8c353a16a16b2a91c1a3bdc9f53b057a403b21c1b3d064b8806ed40254c4c106d981ce40095435058f01b756fe06b84b901caf067bccf9d909908dc1b63067cdae0ac59b019f506bed3baa1b14ec1068832a754ec15605fa578068ccacf21b54ec1780081b61067bdd809808cc1b3f6fe6b6063b1dd1fc81bb9001dc1b34076065081827065fc18fd06af8006bacea81d4187a06ae41901d8ba41ca3 0x106be01d2706ef01aac070b01d297b17af071901bae085421804f654c93b06a3b596814f906d941baf4fc62626eca6d93b0403298cc106b9771be4ec1a87c93b06a1724ec16a757357906be01a88fc00b04700b60b80ba06d85606acc1c25067c803654c017696e300f9535041cf606ed41aab534601b7d6ee070c5e901ce6073901b3906bf53d13d9bc81c3b1e99364ec1062da6f93b055a46d7b5be4ec1679676068f51a995364ec1677c8ed65a04e21085e8c00a80ae4680b2072f81b334ee4f06ec070d41ce07a63ac2119d1981976edaf93b0418711402a1940106d5344be0db654804ff41addfc1af00628ee368ca814a80028c2b41cb906cb93a53adb9c1c307a7072ec1ae806bd019d4bc3214c60119df073fa002842ac1cb706cb139d3a5b941c2e7a5072e41ae606bc0e97b2fe5ac1ecbf95b07b23e5ac14f10cb5428054ad5218ca810603340028c2950ec281dc41ba2069e0dfd4d81943073dc1977dca9509041ac7c1a990a41ae9439668002841a6a07143907f0a376f06e801a760d863280403e58d41ed8f96b043b60ca0100d8531041ce206ddc1a6707391db035d8ca01ed7f96b043b5cca0100d7531041cb84f652b06c841cf006de41b63069dc1be5394e02e94ca01754d419b1073a7b57e52c100da5330403698cc100dc651041bf200eda540403fb6941064dfa9be4ec1) (cond (Nat.blt j 24) 0x106eb01be006be16d82942916842981b17c41cf406dd81b3a06d98184b0da6528043b699601b8da65a041a7e073cc19e60725e70640638803728cc185da32a04ab8ad43b61520166506dd81e94edbec01d5090106e84d4c1ce10c02dd5041571071c81aa3441c3a003f06acbd48401920001cfe0f14b10f400ba86205600da865041d3f25ccc3066f46945d07fc9801b78875a92b0400f50ed0f74ad0f31c1da846a075ddd52a4ec1730481c9e7a6075b1f881bf306ba41d41d81ddcb01c6f062d990ea42c1064a42e94860163a00a7527054bc18b106dc83b61d601072d45b470620039c3c03c43bd29c3b41b41aea070f299724ec106ce4c06fb568575bc06c948f187a006ee5ef01ae306f070071074d9ca01c7306efd5d01c2f069e978866e816b2019b4060170062c02b41c6567b094ac1bb1003be1d6a4ec1063c21d2a4ec1072c01fe1f68ca81003ac3a439defc5a01cf306ea01b285260eb7428045ab19764ec106eb059ff72a4241dcaf93b0418a764ca32a0400e50bb0e30e406f895d8c5b106cd81841abe070c01d2906ef81aae070b81d2306ae15841b6c06ea9bec1c3e7b13d5e07906c01a6d0698430606a853975ba64a045cd8a8652006bac1b672400e34790b90e10e20bf06da81d217c1abc070b95d86b81a3f06ea1be41c3c347881a6b6a406f801ab653f06e3d5d0a5af 0x106f9b1f6e1a8152f00db83305edfb63e4ec172cc7ed86a043fb1d601004075a002ea19810020769401381624f813c165160778072ede075f01a2a6c19f6068a1a617dcee01968070ec1a3806cac1cab061a81b6159765e881ce5061901c2d249a17e10c92dc2075c01ba74f7726013dc4e84dc4fc5901b2816113413b75a5f60659c1a37075ed93b7070e81b2a072a8186906d81ddc1cba067d587a1073901863070b01a292099d7dd7fd200a95250567e25f8fea960906e3aa56810f406deee32a4e81b8c965a056fdc960905c9c012413013d4f013813413a581d7448ec01c3306c8c1ca3069b904d7bc1960068c0186206ce4e3d1060e0fcadfb656810eb731805db81cb1067b1de01cbb060e892819fe00a96030402a58dc16e5241b3d403b2a4e01b7ca93a041b69101b796b45603effeca609057c4f8617298e810139c49c4d03ec4ac4bc4c4d075ac93a7070a81afa071e8a5e6064dc1a27060e41b30009532004032549411aa1f256c106cd4825af5d901ca706789db81cb1060c00254c88100d953507fb658241067c419f322b6ef4794e07fb4a03fb004a04a44904a84801d6400d963704dfc1c2206bc81c7206e9819ef00a96350419f006fdc1bab06ea4de1adc1b48a01ca706cbf72a5824187ca93a04de4bd0de8f8400fb4bb12112312573b071f9fc41d690758c1c22)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x47066f95d401bd5731b9062dd984a0bb63f06a844b4d065f4b006a01ba35721b81b21bc07b072e41baf601c6d062a95fdbe01a45c803fae141e86f93b05a6c1c610739c3b2a1e0106c855c0b2bf069f44a41979065d6df68ca81cbda32a043b6dd6010ecb21805fbc1d38062bc3b6d5201b5da32a04457ccbe865a041b2e0cb52180401b0062917941a6e6315f9001be01a51af06dd46ac6b41c607e7074a818a74f87fb0628c036a0d417fc66000eda81041b65072f81c74070db1faa1a8106bf0184372c067cbed86a041857d01d2e069a401aa1a61a01a8066061f9dbbb2be4ec10ecb65804fdadb28ca817e10eb6218041d291e8069918e5d9c01a31a51a163606de1ca81c34729060cc18a1ebfda7a05ad9fc8006216f53906da85c468c5fd0139eb8f94b041cf30db832807b6fe62c1071f41b736bc1200709c03b72c0106fc01bb43fb1fadfe5ac1071bdc88187aebfa87a06a1be4ec1a84f93b041c24b5ca84a041a38073e40179605d41c28256b9588ec2df21968106bd3b23e4ec100eb754043ad48601062d40145c85c13174078ad4efae3e4ec1eb7f93b041ba72ba07086df2a1a815a6001b3716616e1703d4985b01d7c06ed55dd7815a4032e19010cb8628041bff008632104183b7a5530073a01865061c57c219364ec106aa81b69072dc18605b5068a88e5d72d9281 0x1072a8006f896c81d2906d901bdcb8c896cc1ae0065066f001f61fb1f95b11f7178073e81bf80759818a7071b01c30118c01e63074b02ac1b6b074d01cec72f066a41ab9075e828aa1364ec10a00eda86804a06af45a41ca4066e4c007cc7d87e02dd6b87d01c2d071a55175073dc1bf5073d41beb734071fc1cbd062901ca16fb5e16aa07d06dd0c0a14b073e1c1d770065433059e9bc01b7f66b0cbf4406aec59c19b775da32a0401f5063c44a18b81ce4016a81c77141ab00ed75480401f21e85a81eeb5c864a041e19d01d6c060bc1829071d0bdfb7ea1e81065f01ab4160071ec19b0843a90b05db68ca81067f9c8801b60a91eb1ed1ec0ac5a31e9073a81be066912f729072cb29364ec1281ca30718c1c27062d1ff9dc01d67063901b28864c93b0402e191816e306dc9cf83141aae13a066a83aa1328ca810079c7a018b0063899b18f21f299681620072d801bc1e42b30759c182085ca64a04ebc4bc9c401bf06eac78878c28c7805841ce306f841d2f073841bb7720061c01c45e86062c86d93b0403218cc1865c93b0519d6a83e83ec49419a165ca32a041c65001ec6ac1ba61ad1bd1bf07e1b50705751bb06c175781d3006be5f0600788c1cb806ea01d28072f01bb26fb63b07199b071c018ad101e2776e5f43a86e25a812a06cec32ac7f942d28afc1aa312f065fe18ea42c1) (cond (Nat.blt j 28) 0x41da3070d400f6074d01c2a773144081f20076881e51008d88d0cf1ba01cfd072e41af207b8c1db1064e9932a4e81070c81cf8076805b49003cc8a88cc2074c41c27770072941c694a777c076cc1d35074945d08003c83901bfa1ff5e922923322f0f70b30b4074c01c2676f072e81af7069c468c19f3074c81c300c1ca4071a12993c5dec1db24eb075b01d2475ca93a041bae06bc18981cbb742ddf003b48b979c3c01a6f074c01c2e075f01d2e07091ab5abc1a7f072e01ccb0a27345fa07506eb400ec22b23022e5e622d0ef074b41c2376c6ac072dc18bc1ad074bc1c2d075ec192406d2c3b6d9601540372d9c1166205081a7c6ac07f7315f707206ea8022d2290e922b06484ccc187b6bf072d81aeb073f9fb99d83b1952010bc6bf5bbecfda6a05eac00e622822a0e95e02260bb0749c1bfd766071ac0372e1c1067079b41d2206fc81d726a56ba072c01e7106495ee18f9eb5cb17c9181eb81ba506dfeda639045ccca138dea000e61fd1f72272250b85bd22300fedb5041e6a073fc1bef075bc1d2306fe5d89adc1da9076941860cb5d94b041c0fbc2079b419217b47a97aa47332506ba45d419e506806e068956f000e31f406fa96e88808880372ddc173f0729a1d7652c11c036a0c411710ba327061bdacc1caa6a7b7ed86a041cb17a4cbed87a0418adc76d93b051cbb3f69e81 0x1003081a7e00327a72c003381b6c00227516e004cc3273075c5c0719c1c7b7b0a86c93b040081d390020c1975003071b400c1dea003076e401098c18a50051c02194cc100407ba00101ce2475005268064e00101ebf00312500b8654040238070a89917e848c98c9809884808e89078d41d37072b41c7b071ac032a0c4106ff41929061dc8941dbe063064ec8903f01e88981db4a84c93b043b6a12010c1d3e070d1df5f95bcc1d28073a81dc19650f6072b81c3e062dc8f93b041dab060b1bcd0a81821061e81afe0778c023f23526223e0fd101c661387261366f400c963004187e069901de106cd019600b96538041d28070f12f9bec05f22362320ed22d23f23523c23a101e7613506c89c8c4cc4d84c9bc4193a061f2e32a52814f2069841dbe076b01b31064f41965074981c3a12c6f94f30fc85ca93a05bc13e13a1ee93d400f8070817bc8948dc8e43a88bc8d018e5079f41d36074c81c2c07089dd41da22a1b2a4e810fc0b80b9081ea0064d1f9c18767bc076cde81aec1c6d27f20ce1299ee018724f3076ec1b2a3c1d37)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v666 : CC8.value h 666 = h 2 9 10 := CC8.value_turn h 2 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v291, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,false),(666,false)],[(291,false)],[(1931,false)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x44ec25d0ca01004e421d0ca01004dc2d90ca01004d42990ca01004cc2590ca01004c41d90ca01004bc2d50ca01004b42550ca01004ac2150ca01004a41d50ca01001ac2e42ea60601002dc2ea54601002d42ea50601002cc2ea4c601002c42ea4860101e0ba82180400ba07652180400fc00fedc40402c03b6e941003dc03f2e941003d40372e941003c00372a5c1003b80372a401001fc3b0036ea481001f43a8036ea40100a00cba8004028032e600100900ca9820400c19000d2002640101c802ea61010000000fc106f00ba9820400ba00da9750400b800da97304006900ba97604006700ba97404048032e1d4101000ba8720400b200edc640400ac00da9650400aa00da9630401402ea188100b00c876104024400b87650401c000037c100b87630401002a1d84100000003c1000001f040261d8c1001e4036a5541001dc036a54c100800ba9540401802ea5481001c4036a514100000023c100ba9460403001d95101001a8036a4d41001a0036a4cc100600765340401001d949810000000bc100765220400600064322040780190c80101c0054322040680150c80101500d32130404c024c84c101100932110403c018c84c100d00532110401c018c80c1008005210104018010840410041400c841410000001fc100000cf0400c840c10000002bc1000009f040000005f04000013c1 0x40264dc62109040262da62109040260db5210904023eda5210904023cd95210904023a9752109040238d652109040236d64210904023495421090402326542109040230231fd3210904022e22fed3210904022c22ddc3210904022a22bda32109040228229ca32109040226227d932109040224225a9321090400839002212220ad98321090401ff22097321090401fd1fef6321090401fb1fce6321090401f91fad6321090401f71f8c6321090401f51f6a6321090401f31f496321090401f11f2f5321090401ef1f0e5321090401ed1eed5321090401eb1ecc5321090401e91ea95321090401e71e865321090401ec0fedcb80401ea0fedca80401e80fedc880401e60edcb880401e40edca880401e20edc9880401200feb9880400fe0fcb9880400fc0ecb9880400fb0fea9880400f90eca9880400f71650eba9880401b40edca780401b20edc9780401b00edcb580400ef13d0ba98580401ac0edc7580401390ba97580401a80edca480400e71350ba98480401330ba97480401310ba95480400be0ba854804017e0edca380400bd12b0ba98380401290ba97380401780edc6380401250ba95380400b51230ba98280401210ba97280400ff0ba95280400fd0ba94280400aa0ba842804012607654280400f70ba93280400a40ba8328040120076532804013f0ba432804013d0b94328040) (cond (Nat.blt j 3) 0x100bef72e5da4100be4dd7f6a5da4100bdcdcfb6a5da4100bd772a5da4100bd0bbff2e1da4100bc8bb7b2e1da4100bc0baf72e1da4100bb8aa7f2a1da4100bb0a9f72a1da4100da372e9964100d8fb6a5964100d9372e9924100afb72dd924100b84cf76a5d924100b80aef6e1d924100af8ae72e1d924100cdfb6a5524100cd76a5d524100acf2e1d5241009c76a1d524100ccbf2e98e4100cc372e98e4100caff6a58e4100ca7b6a58e4100a9b72dd8e4100aa4c976a5d8e4100aa0a8f6e1d8e4100a98a872e1d8e4100c8bf2e94e4100bf7b6a54e4100bef6a5d4e41009e72e1d4e4100bdf6a594e4100be3f2e90e4100bdb72e90e41008a36e5d0e4100bbf6a5d0e4100bb76a590e4100baf6a550e4100ba76a5d4a4100b9f6a594a4100b976a5d0a4100b9bf2e9824100b9372e9824100afff6a5824100af7b6a58241008fcaef6a5d8241008f88e76e1d8241008f08df2e1d8241008e87d72a1d824100acf6a594241007c76a1d0241008d08d661d9024100ab7b6a4c24100aaf6a5cc24100aa76a58c24100a9f6a54c24100a976a58824100a8f6a54824100a876a544241009ec9ff6a4c4241009e7b58c4241009df718c4241009d7698c4241009cf694c4241009c6a54c4241009bf594c4241009b7690c4241009b3fb484241009a89b76a484241009a369c842410099aa5c84241 0x4fae1d298ec1010be1d658ec1010b61d258ec100bf215258ec1010a10a61da50ec100c8212594e81011fea5f4cac100ff6e1f4cac1011eea5b4cac1011e6a574cac1011dea534cac1011d6a75d4a81011cea7594a81011c6a7590a81011bea75cca81011b6a758ca8100faee1f0cac100b826170cac100fe8f9e1eea4a8100f961ee8ca8100e8e1e98ca81011899690ca8100ada1524cac100ad2165cca8100aea125cca8100efe1e58ca8100aba1658ca8100ad21258ca8100ee61e54ca8100ac21254ca81010c0a9a1650ca81010b9d650ca81010a4cae9868100ebe1d64c6c100ae20a5d46810108cca59468100ad20a58c68100aca0a54c681009da165c8681009f21254868100eecfe4c9d9468100fd9c86582c100fd1486582c100fc9086582c100fc0fc4c86582c100fb9086542c100fb14864c2c100fa88659428100fa08658c28100f988654c28100f908650c28100f854c5d82c100efd0c5d82c100ef9485d82c100ef1085d82c100ee8eecc85d82c100decee085d9428100ed885d8c28100ed085d4c28100ec885d0c28100ec0ec4c85942c100eb9485902c100eb14858c2c100ea90858c2c100ea0ea4c85842c100e990854c2c100e90e94c85442c100e888550c28100e8ffb6a5a4100b807c3fae9da4100af8e8bf2e9da4100af0e8372e9da4100bfff2e5da4100bf7b2e5da41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10158d6fea5f71ac1015894f6e1f29ac1015814eee1f25ac10044f000db9670400d4b00094b4056853a53587ba96a0405b3da9f65b040420baed65a0405b2cbad65b0405ada97d65b0404eba87d65b040529b87ca5b040527b87c65b0404e5a87c65b04053652387ba95a04052187ba65a0404ff87b965a0405a0cbaed4b040520876ed4b04057ccbad64b040577a97d64b0404b5a87d64b040573a95d64b040571a9d654a0404f4876ca4b0404edb87c64b0404aba87c64b0403e0985c64b0404e7b87c54b0404ea4e5876ba4b0404e3875ba4b0404e64e1876b94b0404f24bf87ba94a0404f085ba94a0404ee75ba94a0404b987ba64a0404b787b964a0404b587ba54a0404b387b954a040471875a64b0404b5875964b0404b3879654a04052ecbafd3b040529da9f63b040527da9f53b040528cbaed3b040372ba6ed3b0404a6876ed3b0404ffda9e63b0404fdda9e53b0404fba96dc3b0404f9a95dc3b0404f7a96da3b0404f5a95da3b0404f6cbad63b040428b97d63b0404efa97d63b04046db87d63b0404eba95d63b040420b94d63b0404e7a94d63b0403fcb97d53b0404e3a97d53b0404e1a96d53b0403f6b94d53b0404bda96d43b0404bba95d43b0404b9a9d653a040437b87c53b0402b1a8c653a040438433876ba3b04046443187ba93a04046275ba93a04046074ba93a040 0x13553fddcb96090565d4e549cab9c0ba721804029d0901064743e81ec33f41300074300041a0056b06ada74309051b4bf5f060003b1294bb803590d411b51b13ed12b520568060a74d63b052d42e9d0a01749532a0404b42ff0ba752805384c902e5d4a010feda88043fb69e013bf2bb0b9732804cb03f2e0a0133b566795f83fb2e2010b9632806e358ca81dcb9659072e7b5ac13f400ed635050fc31f11ad3750e30b97218051fcae14bc18c04ee00ca97405d258ca81749631a04329d0601269f5952810be7c40087544043cf69d50e412cb88052e3401d0c0c14302e0087542805d5258ec1003135214a96749653a04000d654507b5950e41ed64309041d50c2012b732b4804f512e2b208742180400a45614732f20feca8804b9f72a58241dca96390418d2c098d3cb72a4c241ca9d53b072a758ec1ca9ed3b051890d90853c9d658ca81ca9d32b054c85dca9539072a7596c1265ed653090404e00a923d087521804062cecbfdab04062acbfedaa040474ebfdcaa040627472baedc7a040625b9edc7a04062357fb8edc7a04057db8ed97a04057bb8ca97a0405fccbafd6b040576cb7fd6b0405f8cbaed6b0407f2a7b5ac1015c32dfb5ac1014bb29fb5ac1014b10f2e9fb5ac1015bf25fb5ac1015b6e5fb5ac1015b321fb5ac1015a9596e1fb5ac1015a321fa9ac10179559a1fb71a81) (cond (Nat.blt j 7) 0x10f4ec6fd3b053bc016c42adc653090771950e410e500bae1fb5968116c0e87218042e94ca01729531a0528c0199affb594e4100dc65304e170535002620002160372014c025fe0ed14013e13c3a04363ea3b01d6955f55cd5b4c80be96bd1987d87d14853d56ccae838c2a0321c86010e73f53bb0625e63321f596c10b40e50b70105280c03fb69011d4e401391373a307953437b4313e53ab00eda65055b559cbe96a51807c07b93ed3bd6b41ec2f42891c03880194c4c13ef3b50b95318056ff2e7596c10ad0be0b0018a8943032c52152f37207337e5002ea14813ad5b836b071070595d85953f021d4ca0109b1404f04ea067a75d63b047daa17592c1214f96e8288012e4fb37806e5290d7ac1bc1c424b2074641cc1c0012d4fa52836b377343fb6e2013a65b13f43be4280fedb78057a01b0d8e9d74cac1b75d32b042e9d52010fcb7580551d8ca810ea142ad4d48f01b440b974280616e5d2812fa1801613e907c32300488db03f2e16014fc42d2e16e59281302150860132701b70fe8bd93ad3e4cf1d3785a33364c7007532604bc4025d4c41dcb953906a57b4ec10b95218051f48d400f84e54f333637257d3e03aa1909372e58e411eba96ed3b04bc85d02e590a014ba47970bf55a88ac1c4ecd4a9d2594a8112a2fa07f013813b8cc4f4113ef2eb48db55e16c0cf5432b (cond (Nat.blt j 8) 0x4ec10e90e1ad57bd6fed6439042e48f42e9a9105f01a300dca770480933e44206b133c00fa40150c4c1360c75d63b05ab8b942e50c6013e4b9c754a0550dd82c1018fae32a528118502e7295281b8ca54a059a02e1086012bc429531a058e000aea8c632a06a3194a8100dc63304fbffb58c241006f46dc6bc6cc3ae086011215bfb8c632a06e3294a8100a753304bfeca5390578d0985c89fdc630906e3194a813e6017a86d5a63072a5674f56347c484d843254ca0161a34da8ba81ec7983b58ca0112200dc637055882528281d92b1901798a1e31b1186cc7a7f7194e410703b81211a65b300fecb4045a7fb194e413fc00eca65056e001b46a35a90f75ab3f43fa0fd5b7007521004ecd4bd86832994a01066016f98a00261d4411ba00d653306a5f0cac12e697a532a056c14cd4c7297b4ec100fd535046e43bbb2bf4ec1ec9fd5b065f28ca810ec974804032a0b95328040254c8810095326057e855ec5e45ba0aa0ef0740627539c185f0800d8c58b509b72e55241576006886805d802594c410e3783990fd61b11af87ec65a055d55cc38772e5424137f594c2410065303076994c241fec630904c355f0e6320c88ea71952810f65e533e00025484814f2d654309040195094136400954200772a50e415bf005c4cfc3b98ab69950e41fd6543906e7299681ecafd6b055c2a718ca81 0x16e753066d07600a9533056c55fcceccc4cb57e57dd10097532044fc01d4c50146d2a500cb9630454ee2766fb12c1b30b40bf3a497a632a059b97c57bc380bfc03f58d412782a01ad0fb0e1ec9fd6b047983894ec38c026a5282a057867f10f986d04908f8363d1704cbc1bdd4d0bb02e550a011e5475013a89d9bd43f4073b26776817700a8727059ed4909f0c897b15c85c18e5388ec13a09d0881bac481bcea570cac11ec2390fa66a63aa74c32b05d0ba741805d254868100984ced5bd3fd8f1072e63463647f1e817d6624fb676089dcdb45ac072b26063b63347e17c00fcb8405df4036e55c11e90087522056bc3f214a010fcb5280435671654610b965280402370fb62c17b1a3dcb964904f6bb6e36e16bf46827ada6430907fb50c241fd643090617299281cb5ed4b043945d006e12322fc56076e4e64ae4ee6b70e875280501bc2257bb5635a5565009851104021d4581359918f802a5d5811e81b5a95c63b058c988959c86e6194e45dc46ba43da75c64b077190c24100ce85f4021d518117b1a5435008a13980190c0c142d437134782f00226008721004edd0872a58c241012fc21d482017ac1ad46a4b66fd4bc13e00975260431e96c4f0ebf69d44241003842f583fb425009721204d81ad400bf73967276e0076320041f0e801d5bdd3d91d07c9a85e0eb1a71213ec57013b)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10ba521804446d2744d559bfa9758ca812e4b8eda5a044944a04a402eb2ec1ae00a962505e880258848143856676f5b22e457e5f6fed963904e8d3959bc68c3b0af526377ea6f82a3975c32b05d6590a812676ee4ef00c642505baff7258e41009421204cb29d70cac1273a94c32b048f86ed09d8c2811bc085420804ce03fae16012af2770e5975d64b04017f5bb4b177416600a952505bcd4e1d850e89852981942e148601008521205ba43cee32a56812af00a972504aa13f02ec3cc3d03e09a1ac4a90357ea97c64b052dc2b401b21b34ac1b800ad5ac018260ba601831060bc0194c841199ed9e44fc03150d413a71f50da98ec4c843a1cca0172f2a60c04ef1f51f03393a372e6e622600ac05c80194c8c16743a341c80ead9c19d9ecadd314ec139ea4e829d354ec11ec00973240432742ffb5942413f34a57620ae00aa85b16a0df90a82e9cca0100ba746047811f82e9086010bab8ca74a0729f54ec16b6a4c632a042f371bd4ec1ed6f53b048c89b99ec02a1666375009632205bc599de85ad48e87a88886e1a969d314ec1005809f49f89f19e5bcd4f0d6e76b52b0009652204025d488106c2270604a000a9755049bd7c50e5285685df00365d541fed960905695bf86d08c46ed5258ca81529631a043ae14a011a51e85b25b0669754a63b0403190d416ffb85c64b040272134270 0x4700754240426310a82ff2fd2e50a72f501581dcc025d4481479517630a053e02e144201012d88ecd0eb854804025d50810e52f600cf07fccf4e66906e5b97e21634a15654a551afd7c54e4fddb8d29c7dccc41860b75c32b041981d17981ac8dc3add52011847340feb8480524cbb8bb02e5d52012326250772f373e2b9015b3aff69e8123022e018d14a8bb2e3b656813a5534cac130581dac2e50860146f4714eb7e60b841080506548281007c81851e18b949179018a307d0075324052bd2b4ad01d5cf8c9432ff2e5185a1e6b1537630a048a54e871611807bc1ef2b273c323060a18ad4852ac1cd2b5e6750098211051d17803ae10a0116617b5bf4ec165ab0894886e31d5281222c75d32b04ae801633d846f2ac7362fd16c6ad6254fb4a506db8c975a05689eacbf96e8bb8bc0a18032a5d412c18d2a95c64b06e3190a8152b1fc0954218047f402f97f272218b9ffb298e41b8ca75a05d698ca8101cb0bcc4f437ee6fe0fec98804598688072a53f0b72ab2236f400b975404b980291849f9ca0bbc4f99fd7dd3b51ddf57577e060edcc01842894f45a88084e4aa5bc8b949801916fc18d3e43bc056272157477d5ac527630a053cc8f8b8dbc003ae55012a60eb520807f7190e41b5c642a042853ec7d401b456e7770f812b00dc643050d41fd3e47cc01b15ee4e47a7179541830) (cond (Nat.blt j 12) 0x772e50e411509d3b4183873767b46775b964a043a1d520100ebc9c8ec03a1eac3f1a7a32ba63a6bc5ee5e85ac2f71d3a9399d6e58a817be2a9975d32b040372dd41623cbed97a0429418312ed6742ab2a72a544a8fb3f69e8101ed4ea4ea9e943d9416c063f59e1df4ad0f803f21d60100b9652043f2d9601061d1df0c9dea1195cbd1fc03658cc10098651043f219601062cdca1c9803b50d412e900fd435044dc866a2a127d10b8cd9b2dbb4ec127b75b632a0401f4ec7fd6b05d728ca810ec754804006081fe97c4f872dbb52c10fecb7807b2bf52c100ddd8ad7ccdbdff18fc2a1afc18f9060b01a002a58c416a24306fc3cd98cf856fa6f8ca6ed3b0403f70d417752f47793240b276d0b626db96ed3b049b89d09fc9d55ec037006084dc989818d9f95b8ce8a88187542c6f85c02e9d5810a26b90663611ac4bb22b36507b4b900da63705be17b1fd4714186b975a32b052949981a8ad81c49a0ce4cef29f4cac126906e7670772fe00ba950041e81a81ac1b15d4036c620759e15a1099bc92d8898d817a1fc58d1decc98298bb15d31934cac17700f90a926d26426600da9091bc17f99d9598d9050eb8518042ad2d53fdd811fc294c8cbe4ba4036722a77336865089bb97f19d01c82801e5ac018e84b05e47ed66653c36216e7dba8c00b9851042e14820126e4b24a273d7f777d0a2 (cond (Nat.blt j 13) 0x57ec5fcef459ced7f7258241dc9f63b057969324ca8101080b8c6a7b67d8ec15e200da93104187000b81fcd7d819a27b9060fddb1ecdeddef54b9d5318ec13703c1836060a8182ca85c62b04a4e2163062d6a31cca81a8c742a040371ccc1dc7f63b057b893a82fa7f1549732a06e7b5d681060b49c138002b725fa1bcd8065adec06890f418725e75e9065ed7b4be5ea9eb9fc018bc7f63af063c92ec03725dc156e56c1fec74d63b044e6e171d2c113a061f4192e4bc52ea54d63b048847fc9e92fc18a81fc5371fded7f63b05d5358ec1caed75a0402ae4019637a63237ac7e8062c18dd8958af2e758ec1cb9d64b04bac18644b9461463061a0187634182a7fa77e33e2ef007542604b8caec57eb18caf2fb69e810fcb748053c1d2e4ca8177500f98da4d9418375a801de9e8bb2bd8ec1096981835064bd1c1db1a06806900f8c02a580c16b8feca60905775ca63a0419406b94a55b72fe0018f62a03bc7b912a064c44ac2c01a018ab7b11a02be7b35fc2c025d8cc113e2ff0c96328054e94e0d8401d8c881060b0ba86906803f21ca017e90a22f906494025d80c1060f17f4ad11fdd85ee8490fdd9fc6fc01d50c412fd0618cbe4273a4ee2ff5b81a21a41a526a00ed4183416c22c26916d87ca64a043b25d60117f22c5b52fc00ed1ebc481e7a70649da88af8fa856624e62ae 0x41864598bcde97ccfc418f8269a8c752a04043d0a0066cdfe07a9fd82078060c929c18ba06188f63f73f064f818723783b25018282ccb11b4043c2fe43b381fc19b27f537206791db019b400964250418360819b5063a018e6063913851f4f987fcca818a45f91e01e36f517e3f33f51e6060b8cf0da8009cd05632010e4be8183a2c1f18edcec19af7f236f7f67f8060d0193a061b818683f33743ac060b01bc18b25274af062d8eb8182400d653504c90ac948818a146a3e33275f632936707674b963a04de01c01bc0060dc18fd201e419ac7ef36c6387f1060c41933064c5cc13f11d01e018d6c0025cc8811aa062c19cc18a6009752005898dac1827061f53f850dffc03194d41322461010c8bd1cd15994b82e10c6011a71ac3f70020737e9060ad8808e88f93f88ec8f01888f55c17f818e700bc41c819a57ea1bc7e8060a818c182272d477627623062b0ccc01d4c841066d18804063cc1a4182f3e868192b4f4066b0035cc8016969d695dcc03b5c941236685c9b174062dc19684f6708f08e9f4fa788dc8e0006685f986e11cc18a87296237e4060c01820a75c63b043062d4d323064acef13c08d1692a31d5281061d802e97bd0618dec83b68ca011df88197d1b446f06290182ca74c63b0418377245fe4207bf4721b47fd16c5ac57e4f24ea4ec065b01925060eccfa5d358ec1))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x142548af407c906520180188da8183d00f6535052a41860571321cb9f65b0418a34321ab067f0ef13a0192f2e906f4ac36106789f9019a17a04ae67e0975318047f4dd80369ccc137d0b50b6c9ed75a04009289d8000818f6012817698362067e8186b443060e5a89e894a018fd3f5062d4197b77a6e05660e26784daf87e0187d42c1a5a7d653a051a47d4047e54d8160c18635720619c18e1061a419ed067e0f060fc3907fcf8038c18ef1ee00c9653055e54ac187a525210a418fa1fc1a23f2467062c9056f011f104d433e47a0618419f60619cd067941921a64d53b055bc1864062f9aa4183c33a2d8d4a1fc3bd063b07ad4a418784271a0187e90ed19484f739edc18f856b00974310432e5d20156f3e30cb942804fd10a58c681011d0ce0d00da63304ae56f42e98ca011ea064adb918f002a5944100647233424a6a0dc65109058accc019eb060f001950d41060d41829060959c9dc87982e594e014f75ff1bf063b018e0061b0f913ecfec18a41745354390c97328040111a40372d9c100406180014183d004064e0011ad00119f400dab0008192600c9829dffdff599818a5241fc183976463c214a82990062d43060bd591583f71942411b93f342f060f000c295fec707d0649418357fd006532204cc0f46f0028dfe521419e47fb06285eb84a97c62b04c062a14a41e8183473f 0x42a42a018ad0629c18a36f80665203bd06114192d063f4706284a00da6130558ffb584241065a403b6594115b4af3bc42270f91d43e065d800a50a4062064841a600628d08019e57e45b05286e26620f40659432e14a014206d084fadafc00693aa0a50a30a2061f5b0604fa3b70628418a70649c18f7061ed7281a350e9114f8196509813d3ff3b964f85a43b065cc00d4f5f4f9063f824393818656d18c006709e4f83b5061fd5062950e44065c4007c753dc192e068ec187e3fb521064f01a295b3060a59b54a50c68146f001e4e8c187858187c0fe53d53b85ca94a043b2dd6010edb858051b16a0b106001d8180dfd2fce852f81f174f13ae061e018ee3818fe061c81874481a353f54fb064d8187e3419305e55e3535061ada843b6dd6010c8732804193a0fc265b74d63b05ebb23b65e816652032dd52010ecb7480432dd4a0142b464cbed93a04182f065883fb2160185cb32a047ed4b40541ad2ccdd81c41bc1b8192567623c068a8186d3ea4f0064ac02a50dc1529064c0b4e53a2975d63b041867141871cbfda7a04498fa0e883b2e16013a985ba74a05088193a012b9e914e99c018ff00190e36d152fcdf0186656f5b3b75d63b0419f70edb74804183374ba32a04024180198a061881c92bcd90183e0c19ff3bf067955cd3adf9cc8c1932102e54a419260818e8062f903e2575) (cond (Nat.blt j 17) 0x43c14c41962065a0197a066f8181b1e4062fc18bb06690186969949038183f7bd31181d0a4c6c17384344bd754932b050a821d50601101dc6156e821d04201062c55058c2c148a003a93ac1f4b8909018af003a54a94b1d6e8ca8175ba62a056d0187a062b1d2588681663014a02a029d498eb117f04a44a37303b72620ba6528052c9cb4064314196d066c5334c064d4193b4684704791d2891e02e9952010629405230a50bb5245c33f3066bd13018b0065d41933064e5fe1eb058c6bdd4e582c146d2fa002894842842e42fd48953e4065a419ad3c920a062b819732c19375380d4d9fd9ea92f85846b59d1af91b0ef11f9b88196d08ec8eecca0cedbb1ca819b9666002802851f1594e9000a04c1fc2dd3f82e3f6994e413a43ae47a0c96548051a10ad0a29974cac1063e818a14a9c96ed3b04884007a4f90b806698bcd68d894ea9e854bc007a4f907b0794f80b74fa0b134ef003658dc106294196a00654310458401d50cc1065d0f995fce994adfaddfd2cc4d86899a4e9dacd3f4ec55dcec15298ca812fc32f075421805afdbf419ac639013cd3c81d070ab4f40aa0753b5064a4193b16f0a00bd6700a14fa7e83af133ca5d63b05abcedceb4413c065c0f8a1f29528187eda5a0448404ef4ee0c29d3c01f01f5f904bc5ad0e97f8025d0cc146b5bd6af064e8006f4ec3b04ed0ab (cond (Nat.blt j 18) 0x4a984b96d55ac02994c414250a1060d9df84a0325c860197ba52a0401370fe40e0fd304d04d4a4b846c528060dd1b92e4325d4a01009752404df5ee559419782a0527004d0d066b45578184dd2d402a5d5c16dbbc18635bb068997fd490015084817a8063d0d90d894d02e990a01002576060f800c19fa0077b40067eb00506088010186b003069ac0081a6c0019a10ed12b12556c0ee4307100d6816901838067ed7d17c9783f2e592417e1060bc196a5a15a56e1341a2833877d00197f12612712942e56a0ec4129da38021d5081007542504cb8ce8da53d402a1d4010a10054202041af40d4914142778332067b4186e5a276c3330622000e7567070060c4182f066c050019795640e656620748036990c1da6410904377406d060b8182c066b54a59068101091580388cb819e7061a15f1d98cb5ca65d43b040065cc3dd58002615041060cdf9decc5fa15298ec1066fdbf1db819a732a5a0001c14f14f43e83d4b065b1389b947146e018697e75fb1818e57fd5ad0678818251018e1062fd1a0bc979c193c4fb63f6ad4fa9bf4ec107c73842052e4e82610a706185c964a0405393fc06d0f753a5380f53fa065a52fc02a58d416e100a943105fe16a019bd060809c802a58cc17bd26f7e10618c5a64d32b046a616e9928100cb852042941d5381f999b01fdcc0fe01e805325330b20ed 0x4007309eec017c07317d0710f507217f06e07533a6c196a689d03066fc4cdff0890aa802e5d4814bc12132c57f5ff0629cdd8eb419637e16f7528001b01cc19f317b4a207106f0f317a33861024f997f80261d041193bddd69f58ca81a7d642a0432e146012b33f5064f9f912cd4e12d4bf29d34cac14b62fc12d001981b56e91f01ac5d45d01a43b41a8f817e01a357b60649018e63f300a752505cdd3c12c83c53c44ad2d1ebd2ec006806906b0651705b65b80eb0675642bd441960409a9eb15e1688594c6818f44b37b406391cd93e8321486014fc34585c974a04325d0a014b7427631a0405b17e5ee99281061d8df1ec8006216b785a418c1803905b9c06106453d2b63292819392498cc9818fd6e797d632a041934064cb25fb4ec14f563f36400c975204325d52015716fd28032dd5814a74700cb9758055e4a0f662900cb850041a272f5061c00163066d04a1c46b12958585a5a716600da73504193000a97370418bd064d53880369d541341a3128fd56f1cc96b919045325664eb18aad6e8029d4801063e55bc29818ef069804b470a997ba32a04192662e0048919419ae16012358fc96ac5b1184183d5b9066832e7f5ac13e83376b8064900120066b14463384e42d15fc4844f8fc16a50fc183b5b752d5614e6)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v666 : CC8.value h 666 = h 2 9 10 := CC8.value_turn h 2 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v291, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_case4Proof
