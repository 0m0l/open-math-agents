import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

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
  ¬ (h 5 7 8 = true) →
  h 2 3 5 = true ∧ h 3 6 9 = true →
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
  ¬ (h 5 7 8 = true) →
  ¬ (h 2 3 5 = true ∧ h 3 6 9 = true) →
  h 2 3 5 = true →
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
  ¬ (h 5 7 8 = true) →
  ¬ (h 2 3 5 = true ∧ h 3 6 9 = true) →
  ¬ (h 2 3 5 = true) →
  h 5 6 9 = true →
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
  ¬ (h 5 7 8 = true) →
  ¬ (h 2 3 5 = true ∧ h 3 6 9 = true) →
  ¬ (h 2 3 5 = true) →
  ¬ (h 5 6 9 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 2 3 5 = true ∧ g 3 6 9 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 2 3 5 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 5 6 9 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,true)],[(873,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013b0b821080401390c721080401370b7210804013508721080401330762108040131075210804012f0c4210804012d0b4210804012b0a421080401290842108040127074210804012505421080401230f9053210804012400fedc40400fe00fdcb10400fc00edcb10402403f6e94100700edba50400f900ecba50400f70f400dcba50400f50f200dcba30400f000dcb970400ee00dcb950400ec00dcb850400ea00dcb8304018036a608100400ca982040000003f0402ea6001001a402e61c41002fc0372d9c100380032e98c1002dc03ea5941002d403aa5941002cc036a5941002c4036a58c1002bc032a5941002b4032a58c100500ba8610402002e618410060a700a98610403829402a5d841002780000000f04d00987650402402e5d54100800b8755040187009875504009600220000000af04000007c100987530401002dd95010000000bc1009765404006e00a964704006c00a96430404003658c8100e00d96300403002618cc100a00976330402002594d4100600964370401002590d4100000033c100964300406402a588c10120095324040400254c88100e0095320040300214c80100a00753240402001d4c8810060065320040100150c9810000002fc100543230401002a584c100000027c100a960304010010840810000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x1005c3298c8641005bbf90c8641005b3f50c8641005abe90c8641005a3690c86410059bd90c864100593990c86410058b190c864100582990c8641005bbfb6e8241009808f772e98241008dffaa58241008d7f6a58241008cfb6a58241008e08d772e90241008d88cf72e8c241003a3b594c241008c88bf72e84241008a7ea5842410089f6a58424100896a5904241002fb594c4241002f2994c42410089c3fb72601008943fb722010088c3b726201004ec3faa6201004e43f6a6201004dc3b6a6201004d43f2a6201004cc3b2a6201004c43eea6201004bc3aea6201007cc3fb71e01007c43b721e01007bc3fb71a01007b43fb71601007ac3b719601001e436e596010079c3fb71201003fc2ea612010078c3b71d201001c432595201001bc2e595201003dc2ea60e01005e436e58e01005dc32e58e01004b432e18e01003bc2ea60a01006cc3b71ca010018432594a0101f0b9652804013607654280401690c963280401670b963280400fd0c863280400fb0b863280401760ba53280401740d953280401720c953280401700b9532804016e0d8532804016c0c8532804016a0b853280401680c753280401660b75328040104a000c39802194d41005843dc1d94ca01004fc1d4c8201003a81d8c420100594324842010058c2e484201005843a084201004fc36084201004f432084201 0x7b6e5d64100c9ce8772e5d64100c97b6a5d64100c8caab72a5d64100c8bb6e1d64100c80de772e1d64100bfbb6a1d64100bf0a8b72a1d64100be8bef7261d64100a83fb6e924100dc8dbf72e9924100db772e5924100d9ffaa5924100d97f6a5924100d8fb6a5924100d849cb72a5924100d8f72e5524100d8772dd524100b976e5d524100b8f6a5d524100b8bae1d524100b836e1d524100af8aff661d524100993fb6e8e4100cd8ccf72e98e4100cd0cc772e94e4100cbf72e54e41008eb72a54e41008e372a14e4100783fb594e41006fbf6d94e41006f3b6d94e41006ebfa994e41006e3f6994e41006dbb6994e41006d08ab72994e41006c8bfb2e994e4100bf0be772e90e410089372a50e410088b72950e41009d766150e4100bd0bc772e90a41007fbfb6e864100bc0bb772e9864100baf72e5864100b97faa5864100b8ff6a5864100b87b6a5864100afc7c372a5864100b8772e5464100b88aff72e9064100ae7ea59064100adf6a5906410079b7295064100ae8adf72e8c6410078b72a4c641008d76614c641005a3f994c6410059bf594c64100593b594c6410058be994c64100583a994c641004fb6994c64100a876a5886410068bfb4c864100683facc8641005fbfa8c8641005f3f98c8641005ebf58c8641005e3b58c8641005dbe98c8641005d3a98c8641005cb698c8641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1438007632604018d88014d8c010da400d1f40091f8046f434435875963b04046d433874963b04046b42b854963b04042f879643a04042d879543a04042b987d42b0404784a1cbd532a040427874962b040331425879652a04032f0ed849652a040421879642a0403ff879542a0404373fd879632a0404353f5859632a0404330e3849632a040431749632a0404643f5879532a0404620bd849532a040460749532a0403ef879432a04043c748532a0402fa653da1b040360632da1b04033e632d41b0402f4653ba1b04033a632ba1b040435962a61b040336432a61b0402ec653a41b040332632a41b0403b9873961b0403b1853961b04007f843961b0403b3872961b0403ab852961b040079842961b040324078832961b040322432961b0403a3853941b0403a7872941b04037f852941b0403bd3a3879631a0403bb06d829631a0403b9729631a0403b7529631a0403b5429631a040065829531a040063829431a040374754821b0402ea328641a04036d427631a0403e3961a60b0403e1961a30b04027a653a10b0403bd961a10b040367872960b040420ca582c100e832910b040361879640a04033f879610a0402e4fedba690403affeda969040186fc0147800107bc00c7d80087f403a83af3acdcba96904008b9c02ff3ac3a9dcba8690402ff3aa3a7dcba76904032bfeb9759040329 0x1015ba1fb29681004d31fb65681004cedfb25681015a21fb59681016ff2e3656c1017816f72eb596c1016ef2e7596c1016e72e3596c10049d6df2df596c1014ef25f596c1014e6e5f596c1014dea5f596c1014db21f596c1014d2e1f596c1014caa1f596c1014c14c661f596c1003db1f6e5681014b21f6e5681003cb1f6a5681003c6df6a5681003bb1f6e1681003b31f6d96810148a1f6d9681003a31f6996810039edf699681010a7276596810109f23659681010943831f659681013da1f2e5681002f6df2a5681013ca1f2d9681002e6df29968100feee325968100fe53b21f25968100fe02cedf219681006d93a21eea56810139a1ee9968100fc53921ee59681014dea5bf52c1014f32ebb52c1014cea5bb52c1014c6a5b692c10028b1d7692c100286dd7692c1014c94bf2eb592c1012d661f592c1012ce61f192c1005ee63299281012ba1d6e92c1005e81d5d6ea5281012aa1d6992c1012a12a61d6592c100ecd29e1e59528100ed359798ec100ecb59790ec1013f13e72eb58ec1013df2e758ec1013d72e358ec1011ee61f58ec100ea299758ec1011de61f50ec100e9299750ec1012b6e3658e81012ae1f258e81012a613258e81004ea1eea4e81004e216ea4e810128e16e58e8101285d2e58e81011fd52e58e8100dc996e90e8100dc196950e810043a60064600073a6007) (cond (Nat.blt j 6) 0x1da654390402285bd40f348f05e84982f0d911313983268260464da65219047173008b4c0fb87280402e1c90157f2e01ee3fb5a81c8fed6a072bfb5a815350fc8728061f298e8146100899098c2c02243263291fd2255b20fecb8804ce02e1cca010fecb78043e03fb2ca0122d00d653704fa8da0cc0a908982ea5ca010ba85280450763feed65219041d4c420122ced63109055d0ac401f62fe2fb1f70f03664bc5a70feca58043fb2a20133037a0ba8728042ea1d20123622e1a423e374dc63209040359514157b00ba95607590c8241d654219041d50ca010ba54280695318ec1016a3b6ffaac1019ebb2ff6ac100b9baffb6a810168b6ffb6a81019d32ffb6a81016b7b7ea6281016afb3ea6281016a76faa62810169f2faa62810169599f2f6a6281019a32ebf9ac1018ff6a7f9ac1019932ebf5ac1018efaa7f5ac1018e72a7f5ac100aaeebfb5a81016d61ffb5a81018eb2ebb5ac1018c72a7b5ac1005fb2dfb5ac1016db25fb5ac1018af6a7a9ac1005e32dfa9ac1016c2e5fa9ac101696e1fa9ac10168e1fb6da81018972e769ac10188f2e369ac1005b18872df69ac10169325f69ac10168ae5f69ac1015df21f69ac1015d6e1f69ac1015cd5fe61f69ac1015c55f661f29ac10058f2dfb56c1005876dfa96c1004ff6df996c1015cee5f996c1015cae1f996c1015c2a1f996c1 0x47c8c0bb092d819c4b81a01a95b08992c02b81d17c01b803b83b92b20643e10a607406106534e3c6d6df5952813c1c910701a82ec5ee4e836033253647c4760feda880580ba854804ad8323e23a4a418c990428100ab4ec401d950410e0432610b05bec1a584a0da94109041d90420100eb8aa8a84a8cebceb1a3b707c06a5c3f2dc601683fb6e2010fedb78055987914d131ac0fed6580469469c5e6df594a8168321cca0106300b87220402e1c48100b8742056d9eed96219045d4ae4cccabd6ed2d4018c40c1627a95d63b054842ea55201322542961b042816a85d63b04a832fb6a2814f13e12272a106ae643109050c6582c1da9e64b042ea50e0100de56e49b853a2067543f2dca0100b9722055081e01bca90ca97b403762720fcb98804df818d10fcb748058a14bc6b403b65941343a32e7b5ac10e30fed648043fb6620100feda4054894f86f08e83e1cca013e14fb0632401d0c981228b8ca65a057c01e42e150a014225f590c4241542e590e011bc008f53e42ac03b699410fcb8780419c58c026123e5a523a2623630b9732804eb44dc3ec3b43842ec03594d414600646c1949c89c17956e509d4c6812f50b974280418080ba6528065e99528137aed6543904019509c197a643a041a80190c94100f94f847dd3ad39ea5f552c1a97ed4b07b5508641ed43109054dc1d50c601))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x6d361ca810e36bb0e40be432960b0432150a0116933c019e8cdd0f50e00258c80166237236e0ba932805ae9ab892352a30f65355b14af1300f772a631a04fa0fa80190c4410ba742805a944d0486e369ca810054303043dbb69d0e410f4097430804032c42e6f90b872080561210ec172cb8fe6b059fbb6a5ce41eda9319076a798ec13bc12a729310a07f98c424100314606009641080403204f14b176046900ba6450403699141eda6419045989b9b281c0ce006622f52fc0770785bd23b6f52351b51b322b1650680b34092c2c01fccfccdcc84ab4cb54dcde54cce6a66f3b95d63b04b5ae0b954280465a5074310806a550c6410fb659064106006a7c02a52ff12a56500bb98ecbe0bd41c48b81841c06b1bb84f832e1ca0132f00a6323054b9ba969949032e1d2012a35b32311ab0a907532367ca654219055f8cd02954a325758ec100a654504db032e1c6013a30cb873805712c0fedb58043d01c3b6584241370665b7d542a046145d4032e55812ed5358ec1343f0e3d02f1b96ea4b0405a722518a009d0993b6590241eda4109040190400100ad3553a8ec10cb5428072ffb568100af40150c5810f0075410806990c8241fea4109041df65ba92c101209ac05b84801e003bc5fc2b12b90683e50aa0780650661002994d414be0aa0bd2e8da63109058c0db403b92b60650a766d574 0x5acc783f5950e4100e94eb03d07a44958e4182b5e11b12ab2ad1290b71f34f33393b306a00ead2b4e90c283cc7a05a44959a8ba0021cc9013eb3e35bf3650ae13f5821bc41fe0ec44d5fa13c4363d2b74391467225e950700e88f88fa8cd8cc9fd5f9d3c002a504c10064322058e8ad10db69bf92c1952a41b05bf5790fd95e43b0403a10f40e70ab33000182d7260ba4108054f803773a04a537937e0e81bdeda621905fc04f54b83e03e5e63e2bc62c07e32c07c00a6412041a5ff56cc68ca8c9f49fc4cc3ece95c3bf0a210a7267203ad1aa0ab4b51e57c9cc18159dae47a508c186d3614a81d85e63b04037947d3740b95438046b3990c82410edd95e64b042b0d3fb4236f0123b7d952a0448654a986c12a301c84db8dd8ed82f46c84cdfd05e89e84a83b89d89989b16a96c0018c85410ee37944284ddcc8c32dd0e012d898a8255298ec1077b7d954a0799508641ed953190765798ec117457f0f0dafe65a07b6984241b7da54a0550a986c1011ac1f0280ea82c469838d7814c8e4380ed0cb7208043b41f45ec2a295358ec10a8cbfda5a0755398ec11b0576011986ac8e54b490fe0e80e900d8d1a119d194d857c09883802f09902ac6803fb6d20116d06d47900cb984046a32ffb6281cbfda8a048d08c96d94a06a99e99d3f98c8241c85d63b07b6a54e41d87e63b0403990d410be) (cond (Nat.blt j 10) 0x1db8e63b06a5798ec10cb832804cc53dd9f403fe52a43e26c2fa5ee7604aa4a822977beda8539071f614a810e50a826e6340149949d088feded1a52d1e239ee08b54e4c0628489cc845fc7f0191dd033731a012d1af149a4390b849b7f994864101491080ff9ec9852b1e00cb7328041820318e0417d12a1ac0fdb728043d76df98ec10e001480fe8ff545313693e552f87ba63a04181566c5bc2640be6b6e798ec122082b931a064c6982c1013ed3e4fe0f5227a91b700cb9700403b6d9417ab0e17226fe0e2db9ea6b04a20bcc7b80321c881540325c98176473c4a7edb921907b6d8c6411c02e98cc1ea6310904cf47d17cc07316f67674f81af1e9352909d832e5ca01005a43805e004ee3eb47f396ac3f6e62014fe3362ea3a5698ca810fdb828048c002e548010fdb5280441eb82b531a043836d798ec10085bf6f72403e27775706eaedb961905ce93ac82bf1ba00c872405cc51d079bb698c6411e40ba6328050f15f9be0ac803f2e1010e72253295b9953a61b076e7996c16ef00ec92ec6f86d45f91b91c14d1cac6f002e5c9014e7724c8da92a064a98c68100eb12ddbe4ed92f04b83f47c82e15905cd706099650b72f28285b882882a8ad94a8c905dd6d803b594c136707f4f32211fd1b017700fe65505ca9906814670a27260a3da7e64b0769f952c100fe64507f95086415ed 0x4afea310904047e4773bb4403b658c100eb967052b7ad9486413ac22d4b46b04304bc0f2060ae1ee8ca8114e86e5798ec1b95ea3b05aa5a9cb876ffa9a8107d6b0011d91bcf8cf9d2bd2dc3b460a311abc4841f18dc057946c47546e1dcd0ec9c882b460e1202847d81d03b12d92b856aac87d63b0433e53e187b952a042803f9ab18d01e4046947257657446b4735730aa4b3edb953904a80eb8036e59c107c4a12754a96a50e7060895ec8c03fae620100edb97047bc18240feb878043f6e1e0100edb8704ab8186040e80a22a1780633cfe91e99f003f21d017f20fc74280456fc374c7da94a04e3d0ea94219049b50009842105865045b483dd1f542361ee5560e1010f959dfed8b96b04a8ac13a93b0fc91b07a57607a8036e1541649ddab49dbb6d50e410fd1a30fe011891810ed28c2e4aa4fede6b962b5a91f300fcb74054c94c1398fb91a1d2e0ca810fc720805f9dd0fc464d85e64b05a9c9c0043d43643e53e46e2a0060cba994864137147547d0b31693eb46b7e4519b4d6ef367ea9531906a5790ec1ea95219048fc026148412bb6e15241db8e65b04021d50410e600e6545051afaa550e412231bbfe431090656990e810ac010a54c9f997e55dc3d49ed2d52dcef50dc6d032e14a010cb8428046cfb6e14e41db8e64b048fdd959d723f6968123deda543904042726c7bf)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x127e4fd2f13e35257210ab52deb8521904d06590f0e610196e5c326f522583945f1bf367f996810139d4885e0fd1ac8cd15b09b86b0183f1a5065013a14a44fc5bc22fa52f475064c804240dcc13b98bb65bf92c13f17250ad0138d79d08ae3990e81a95e64b048ddca8fb87df6a7d92c156d26d00186d4bf4e24ba4f20a63f64fa6fa3fe2732e63b86f60770a016e52200fea650468c5cc2e0fbc03ae14c1b85e63b0403b615c11c42e35c8fc18331f1fea6109071f654a812601665ce1775fe4684f02ab0c9012e93ec4c4a063e119d3bd387f990864118aa46fc5a14c6582c13e372d004fb1f655281064e431d0ca01012c820fa1631692e6228016d52c463be72667823d543961b048f4b905ec0eda6409046b569654e906c15f2b8ea95a0404ad5b14a44a64ab76c3ea7d90c1808b902e823f4be2b23a44e66e206106306c1ba4bc060d50f12c114933be12410cb173e23b8186f46ed39027361b31b41b61b51f41fe1f30018384a37f04a55b04ad61dade3e900fedb005e3d04bc44ef154e423d00eda6104efc7d06d9ae53ac83b10b72e52af3a16bf35e0600697a5db8ea6b04ee11d86d90e08a92e018311b71b9652a41b044d418382ae728531a048a5ff46ef1f6e0a81c7d542a060ae586811bd5653ff1221e000182f4a4130060cfae54c64128b2a86b32eb95ba63a05ae80298c4c1 0x450649c197d1f31fb3e93ab28206695cdc3acdbd1d404fe6296270619949880c19260b13605418b50b710197c1f21fa3aa7b2562062ac236e4741696b472a3b832b167138061dd6e806286260619418684fd52562b1c02e59501064902bccf93062cc2d7ae548641065e47bc7dcf946675061f1f850fc1e02d4ad018b67af00fed6604485bf85bcc9cb907f47c56d8187316318ed12d1ac0b999f07bf2369ca81171da7fe4b045c9cf818243311730188818624ff39ef50ec2c02a81d02c4ac018ac062b877ab42510d8c8a51bcf8492803994d416fa065f0c8c4c47e723594a815b1061b805ff4f25fd4fb4fc062a429c18ab1019262bb7ba422060c0b4380ad0710ae27c2ad3367a80c79c1828060904bc7a073fa13127813d468b87e63b04186c0e05af3201f6017f53c93e57ed3dc18ee0629c29418a900fecb20419232b80fa7b73ff060b484350aa06e0ab2aa3337a57e3065dcbf4fdc9d4327622314cfd976b63b1bb4a54ff0fc1bf2a22a3c4db72a0478018773291b44fc013bd19cee76e7f9ac10f5017e53b4bfc18a80db8728047fb6ffaa2813393b733d0f2013a17d53a828dec10b81f419c2901d41d89c8a8ccb018a553252a5227262f60773e83e24220740a50a70b00cb8708047f53cd1fd3fc187806e3f700fdb950418dca0f7a010ff803f6e0c10b200fcb800404e55ee429) (cond (Nat.blt j 14) 0x72358ca811aa019b59b99ac18ad56256a670060a1299fd83ec3d418fd0bf3a40fc2fb0790638cdd01903fae0a010fc4b53cc4b77b97296e36a71f34f3066fc8d46171103062e86a919cca8db46d53ecdbd5ec6d88d818ee06932b2381b906a1bb137061b4ce3f9950e41017ec5b988c9885b43b91b407ec531a60b050d418730159158d2c0da5d91d806a46890d118909018782e05a1e990e815a7655961ee95281267543a61b07f990c641568b95e64b04066153d53e1180f14ae06d0e93780b30ef7ea7fc6ec3f02ba17f062bd7c884e44433637623e016a00fea6404f463242ed685353f4eb262180061fd7c0a95f908dc5b97e05a038d188063e061f94e950ee4ab06a0e6375063a83b1f9dfe4198e8d1852a4a91ba4fb4adccd05f018ac5ef0bb28186515384e09f8c5b57dc30e30bc014e54e818642b633f73e3bcc8fea6a04b155dcf53b4e723ea654319040061e94dca81ebdc958c6902c15ae33b014f4c92e57a92c1fea4319040635061d54c54a94bdef19b0185ef82f4db0c0e506384de9281b80f90cac03f261012ad27a7ef4a1710dc3891b429838c2d02d4b8819af7657695ab23c0b600da6310419243b26fe4607e00db9748061ee90e810abfea3209055c403690d41060f8321d0a01c9fe65a07257692c14b7654ea3b054c0062a0619d8a0186a4ff582c8d8418b60b8244 0x15682019371ff4bcc8db97a04df8f855bcf8d7bcaa819620bd37f00eda7304aafa9ff92c1fea7439046a1fe025d0ca013a897b654a04df805f75ef2697e701af1ae56b818f95b55b652218980187406d0696e878da991d2f13c8d9df0658c03fb2d8106184187f6696710613bb13437656906095bccff52ce54e982c153e1a32af33000d6435049954c418829819326293753e40a938a916d43f431d0c20101ab9ad018f45b05a95b1061bc1a0191b8d93655003b6e4414b63e8353b0183c061e9dc13f8be5cf9188cb0c064859919b18c6842c1631a30b04cbc0298c441077060ac18272e012e0a038d00ea435043c5b2f206484192b62e36e0c872080428401d0808153887ba64a06995082412b00d9542806552e8ec101a8818e85a257d060c5c3bd7334372ee00feba50479595e45bc00a6321058ca842c107606083657a8ec1952ba1b0723654a81013b953b6151060a8183c12010273e4ec72c063430063bc6fc06a36a057357557c57d513b7fae59241528eb9fe6b04183900fedb604d0fc6a24b66ac00db98004cb4ca939402ea1c0106090186200a62150488490065310040298c54127000a6515054913891c8bc06d418e5630226feb95390713654a81063c4cd1ac10068d64e63b061ee552814ee1fe0633a15e60018fa063a0600fedb405fe87e988989018bf0db97280723698a81)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x14615253253272a51e2276952a31b06a54c424163167b5a76272ad43b17a065b819a052d00db872047d4c9cc952585cccd8c80ce8cf89d4cf405f65ed5ef6f85f4062d54ccc0dabcde0ca99ecddcf069a573f50ae07e066a90bc2a819ed061b5cf4aed1848e568d7f4de87d8bc92d4af4bc103a044e84afd0a17ec23213231e86255e1065f8192d12e5405ec5ee4018b45322ce9cdd8e3fa069a02b50b819a3062063807c4ac91065d406f65ed242b01f019a842d0ba952804343a067a90fb6a7996c17a11f23b70121c2a418b052e2fc32263262a6a43733256740659c4ddc2a4d95eb3b0403fad9417fc63eb62a0402d8c84100d0843000a342400eda9504dfc19b0017817a5789bad79ca3e87280689d7c15d9ea98f8183a069c419770a1590c90f10881f418a8062d01a3c009652005a849ccfb47a0fbcb90db13cd29cabc036e1c013710fed87804dc4abcfe17ac32f1c4d872a04a881965016ed6f5e941a6a66963973f065c81f003fb2d01066c0e8c1ac19773fc0628999868819392f01e15f200ed85504196a0fa01b8de881a67065bc1e4e42a06780fe818a0068e0ab8ad9990c064dc49c008186907c52f060c406bd6e35b6065ec19235b85e06e6061f93f01dc1cdbc81a0dd0dc54b01a4fe1d067061b018d14e6401a89a8b064c41d5c06200dba670403b698c152c7640fe7386fc (cond (Nat.blt j 17) 0x58dcd5a748191d43c063d55cc1b0fa01837527065940294c4c1060b018e25343b20ed46e063e8192000dc9510419650d952080438c9e469419b37f4060896896e849df892f032e54a01953ba1b0418b03e54e842c1432a10b059891842ac32550a01c8d954a04cec321082015bb427530a04488062a72c62b628450c038918c18e95670603bc060ad3ec1939eda53190455c036a554146f0648c1a7f2f5062d549ce9419b60752fd33566966162b2ba17a38cb85b83f654a015b462e065f5aabf658424137a43817232d171018997f8c42b6c2f50f8608546c4f47ee06581a9007226256245fb5fd6226230638d585a3a57418b13b62d0a818255233a10bc0a20b85755712af7e557322a7af23152b0a60628d94a842c10a30075202058ec1e405f86ff6225fa5fb65486410b80b41d0981f818bf53d3b2060853c4192ffea5319052f019673a00a7066cd0e1932a32c698e18896b98b8c9419a70c1aa26240e916b53416ac7d854a04985d136017f97f57edbfc18aa062f14e933af1108dff93f0de82d429419b1436094a018747644685aa6240bf42f3a72e63a8017f57f17d57e818a9062ed4e523ae0d089ff53ecde42d10d4a9c9e025a962332542e32c3705312b101be57e510b3079062e94e0c8cd88db0d8406f85f15fa5f3062e54dd037b0b24330780ae6cfe47069b5accdf0cb99fc5 0x17b806c9174734b56fa0612fa067f432734819b84b6574060a12c53e9a4a17b07d190f998064a9944193c009731304187b01e959e9e8d9fda85a88180be019fb5018626f832c06be0db9de99063cbd90c82410064313052bcfcd2b55d95e95b0a87fb58c641fed6109046570634066c9080b8c19324a3edaf64b04a96df690e8172b931a043b6dca01019e0bbc19f206bbc19c82ad0cb971804deee4f586c1729531a04025cc441130087310804045dd99adde59c9ec43f17f529018336e940ba419ec5bf2fd06ba5daca1032e4ca0122e7590e810019b377666f396f1eb88fc19a40f95fa4a1060c1b98d2e6067a43a1cca010065434041a3e5be7a256025fcbf595064106184ffd4cd1abb2bf5ac101db897630edb98805ea01aa70ecb988052fdfb7fb590641562729641a049ec06657677727b0426729541a050b519c076a6610ed1221374735e201d8198d989da5d881921063bc18ed57f0fa0e00783f4069468066a818635613bf643b0d2f400985310419746a2065e90ef23f596811998cd985669d95ea4b07257592c112dfd64319044c43f04a1df16b0063d063098fcd893063ed5e41c8fb9188183d52d0fc5eb0fd1267fd5ab018edd898f01891841c462ed67e4839418e8063e95e0fb4183c53a3b813200c874404f4109cc4281873a61b061cee86c17f8062d9699c880636738634)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x50ec78c036a4d410669418251c197f4b25e9201b650a066106dcc50600644c1856f4b28cb96da1b050a54c281feda10905ee006ef67b3f21b601b91fbdbac2a8182000cb980041979637639064ec18ab7e306dc0dd42881b6106806db4a0a347a0b907a561537061bd6ed78d794325cca010cb974804bf4606989dfc1acfb1cb41d069026eb1a83ee1a90029976d8b94d63b0432e50a01429610a05906806f01b85c91bf0f9ff58c824101ae98b98c018a236c081a3b72226f06180007f6b96e17e27ed62d62f060ede36f06d8c18a136b06cdceb5ee419317f53819f517206184c990065e5398ba475b75e10edb84804a0699528928c3a1d0a010cb7428065d298ec15a94bf7734e3673b74d63b0418818c0067f81e5ef13a419e906aad1f003699401060fbfb694e4152f065b52d83b2e120106d84b952a07f58c4241068eddb1de92e11e76a5d0e41001a6f6b30727b57e047406cd81b2a3a000dba63041aa3060c5695bd41837068e11c14a419674b02c19b7661087432804025d0c411819819697e10619c18a94b30ba974804b742931b05a0874208041934429310a0406ac7ad6ee068c418aa00fd65505646dfd54219052b11b51d407aa4b92fcd6543190402550801702ea50a01064f9ed8183c4a8729431a0407aa67c7a50679c189a8d7c0186432e06be8dc04b5f898b81a74 0x107a067b549c75825f50fc063b41b1a9c6b9b20006a9dd904881e418f6067b14986559072063818063c803699541723463067df69508641062c81a66532154c5a93fb50c641da4310905ad1cc80061883f41d01873075067b58dd7b418e3063ad6ed5d47001aa173d061843f01cd29c3c51b44075083d4187a0656e441b56f0668005ed062ad29d4b01d50c2010bd140060f83e41c0186f071067a58cd7a418bffda6549056d95c03fb2620100183b0f697b643a07fb6d9241cb6ed4b043b3fb50c241b97d43b040069d5cc418357320f072f77206aaddd01ab7061981a019e0069919a81a62067060062b818e44f36e662a0696c3a418f0061b9ae185370bd4f41e60ec972804325d0a0197ba43a0727b5968197ba54a065ee992811141754fe9950e41a65fa4b054ec901c8439dc9994ae86c1203b65ca01ed9fa6b07b67e96c100fa64507e9508641fa43209041a265331000bf97d654a05952e8ec14e64ee5304e8fa43109065f590e81ed6fa4b0407fe0b9062e50060bd1066a418fd76bedbfa6b07276d968101fedbdc1a3b6f50b66643461d1847a48066b0182c3819a64b95f03dad1ce01a7106db029c1a2a5a832c0a37ae06681dc078bfb69064167db9da43a047b835276fe0e70a3241d2e4f686c101fddbcc1a370b225cd01a6d6b05a432807f065f0c73866000a65330402a54dc1) (cond (Nat.blt j 21) 0x1005bdec1e72106d9818edfedb969044feda43904a8890d8732805ad80062c1eb01af07ad06bb5e945ac19fb4d6c818e973357c0650e21604bca643109053b93bd6f4196a6f87a000a95470580095434045881b038418be0e0068e0a8803259401069bc76f16e700dc96104922995ba43a0656d90e8187c952a0419e7641ba0b041afd0a1784f81fdf07e0018a67a277b16106ebc1961852ba1b0418be062d82e01a30069893f9ea09d61ed90e81c96da4b0419e206b06a8003ea5141641e16f7236d96810ed8528041ab585db43a04006af8187e1390b012e4aa21b9dbac1ba72ecda95319041a2e0a4104c41938853ba1b045a01ab16b7c8db95a041a3801ddb6e54c641b96da4b05acd1f53c40774061dddc5dcc4c84b160ab0a9062a02a81a2206fa01aa6123063155e41abb065e9fb01e83d88f81b6a12b6fa068a01f81fc9b025a577c1651260a76607be001ab6773131578065e588c2adedc2844f81b690689ffb68c64106fd02983843942d03898fae5368ec17bb0ac0a40a3060ec0061cddbddc0187112e7c1bb17b006ba5ec81af51284829c29419f80fb060b14c95c8e901ae106afc1abd3b100d87240403a1c9017ca6a05f40639818aa974ba3b05bcdf081bef06f0bc6fb004a819ba0095430054e803650d01431ba0b041b3b67e92c1edbfa4b041865f6d0e8101d941868123 0x41afc66efeda21905da41bc4a1bd655368ac1502007a4192e0b61fa1e2067a4006db4192d13f57314ea81aea074060b82dd000b953304b14782e5768ec157206ffbf68c424106ae4006ec52c818ba060f81b77467001b681e37fd06b955b81a73fedb53904426576d8e8100db650044a5018c9818b606dcc07fe632ba0b054060e018b446106dc4006489fdc1b621bd00db953046d41a6c066f09fca801b6f062cbe98c4241441bef12400b6535058e81fcb06cd11001b3e06cedfcc6e41abb0657ff13056476776b00b9650047a032e5520100cb954040259488100952130418aefa95219076a548641fa65219057949949998c41aa76a70ed854807fb68c24112400dc8570715368ec1954da3b044068f1f0f5631ba0b041da176d8e8106c900063b9f846a557ef73773b1a20edb65804036e58c1db9fa6b06e4b686c1b62da1b04385ab8d7fe060c87ecfdb8a043b21d201874b62b041b6a254883b150a014f8ecfdb5a0406a80fec748043fb21e0174cb92a0723b6568106d8d296a5508641003b21ca013e65f90fec72804006be9edc18ba7b60640ec72716a39399d5bc1c5b8373d196981e018ee57692c14be6f4532001af87b5062e1ec818b6725145b0036e5941696e41c3406cf45b03a53f41a2c27e632a40b0418677eb06c901b2c3f4061a56d4f9c1bc07b17ca94c52e6f0))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1ecbfa9b07b6fea6c10ba0edb87806e1b692c1b84da1b047528641a04193546446db85d63b06e3690e81b8d643a041ba806ac85d723b5968100186b06bca593686c1328410a04182e46600196e061a08a41863062f45164070f5aa41b630cb9438043da592e86c12205b906adc5c2506e82c10eb063e01ba00ec07d005065a81b69061dc19a75715260030619589800c1864663002070c0006e981862060ec88418630659019777b31785ac067cc1c3d06becc065bdbac19a300cb9630588819f000da653058cc1a6706085fb41af5067941873061c59997cc1be606ee96ad8f988c18fb063dd8906f198c036a5141a97d64b04762e120fd431090403f59141ecafd4b07b27f5ac197ca43a044a80060c4183906df0193a7a909b845b96881a3f63e5a362b061a41bb2063bd8ec19e706bb41965061ac1bbe5fb5fc1a5072ed8a46a1f9c006dec193b06f8c1838064e47d85b5684196c16e06b987c03e83942881cba1de81dd8037258c1358f034e3063ac1873061bc1ba406ef01bb00ea5f9063b44a18e51ac0325c8810f206cd1af1d9819ae1380ea7e41a5001835064e07ccb63a57f64ed41c2b130068ac1ae92b0eda3109043b655201307a81aa113a06744006dd41828060c818301f007c0bf16757b77e34af802988441218d8597ea54c6410b7068c8c980321d08106c06b8c01d50801 0x41be607a00ab41b3d0a8fa941090436e50e0107700184985ba63a0418b706cbc1b21068ac2840071d4aa018e70a87c1a3206e881a286ae07494010c854106206df43b699601073801a2c061801abafed964907690c824179c06c81706a4c192620183c64263a1c006dd5bedca418391284b685ba43a041bfcc8ea95a0723a996811ba9bf52c106c840067901f818e06e30656bf67806fe8196c21b94a7202c18322428c00678c9f419e0062dc1f418ff0636e206ddffb50864117e4818e8a95d43b04192b2ea952d41b0480616bbb8ca95a07fb29924106fd217298e81a85d43b043b214a01ecfda8a0406eb103e12983e81901bed001c81c018b16315be0ecb728072fb662816f6061c01828ed43209040062a09b819ee6747a67f4652d41b0729bb52c1fed410904006a066bc1bb40639019ec5b656b0018a8062a41a57ed4990428106388aa15fc00628418a60638c19395f95fd0019a60628099818a50738c80668bfb6992416edb8da65a041ba0311dc19364fe00a9415046bd14c31b800a9103049d41976511f804160019a006f881be578187f060061e8982610c8241062a48d002a594015e9068c16bc02a551417375a706baea50c824106cb180ac6703f6071c01c7472a06cc9b90032e1c011a706ddc3b2e1e015a60cb8438041b3b062ccbe81af91ae652da1b0418e6400372e441) (cond (Nat.blt j 25) 0x5da6a7f5928106dad90b96ac064066f4bb1d98182f0bd30d062e43060b4e542f8184036a50c14760ea3caec2910001a3b2f573a071c54a1af1df41a314756bd0a2736001936071e43d03c81933068d0192e068e8bd02d81941d73064f1aa418419ba7392e9765763060b02e81bf624a062d81db61949dbbddf3217592c1a85d64b041a2e00fda91041f5ae7b3f66281731001c74064c41a2f068d0192e0ed0ef2ef064a41a32064e41801d6e064ddd81100db98406e57592c10b20af6a26819b70075430042e1d0e0106ddc18af06eecbbc1c3f2e073a0608c2c4ab56d02b018210a8b85d64b042c54994b8d943a07b67d92c10c5b42f05bc72ad467952d61b04cd8006481cf82c403f6a4c1fda610904bd2e36a56815af00b881bb4169063062468a95d64b04197906ede57690e812a6001c640bd067fc18f90bf063f8afc2850074f819276743019a5066a4ad1cc1cb9fdc2941be12a1064a42b036e14a0106db819f8734edbf64b050cae82c185ba64a0656e99281ea9f64b07236d0e810c85438043b20ca0158686a57d92c10a1002d0ad01b7806dd819bc06ea9cf3fb69824107bb8da64a041fc1b6207e961ba0b041bbb002b82c018ea063bcac01c41d72071ec1d2d068c17e81d419c9072d41f4032e1c81072981aaf068b41bb106bc8da65a041c281538419a0099802a01ae0 0x1074c81d2e066ec19ef72c6b97f10ecb7480418f0063b0d846e49d03fb2d201c95ed3b06d3254a8100197e7c5991a94d63b0547ed5796b3068b419b5074b80741aa40668cd92a53b4ec100ea94306a5398ec106eb403a6104166400d63230613b58e8100fed6504033c55ec9f83faa50e4100197213a33a141d3f1270db8748041a73066a612e98e81074855b01a20001d24065bc1971065d97137337067f4025885416243f7632a30b041bad06ec41bf5075a41d6d067a5ed41c2b7bd00b6435047e8aa4699a8819e2066901cfd067f03b610a0156712e1358ec184db63a043f89e8048c3301304c1d687b867e064819f019b27fe0f6070c83dc02150c410c84328041ca8c8d964a07236d928107f26913a27567b6720f91a100db857072fb65681b54da3b05aa80125281a691282c02550c412b9066bcca1d67373e0728c18f7072f0183d2e20689c00c1a6c6b7005076c801c196a0060659401d50d410040729801950c410020778c00c201dc018eb076a82d16e00068f03e8193b068fc2f81b41d7b06591ac41a42067a1ba00072803e4193a068ec19350fb0bd06c075e819636b006806784bc1db1da818330e106ff442bd0659481419c1b6f0c29c681883236a5681071d91e818307720e100193b071f81a390f7064e01a3c0f92f9064cc1a81d7806584aec196318194da00190c8c1)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x41dbe07295a8c1e75071e41c7706b8c1abfdc96109041abc072a8183c060d01c743292260739819ba1227220cb8548048901a6717c069841cb5067dc281eb01d7c181c2b0a4066ec5074b4498192f72200d961304021508813760ec84280469001af3af1a022617c2f8001d33739126121074a000ad0af1ad0b03ad0773cd07f202801d27075d060728c18350ff6f9072bc1a2fc8da64a042cc02a54cc1feda619059e8cd01a22c8da54a05a840075d42a8698ea019e70a106bb42ac6a0800874360419770084324041d6d078074801d2207006df99d018bf6a50e41da9431904da0198c90210c42012418426a4062e44adfd53673074e019fb7ba00688295e883d05a5bb818307fa0689158c89c4885d99c9fd1ba00075b819b9066ec1d260a107a3a10678068402a50cc106dd81a802990d4100ba64005ca41a6406906dd99b01a600650630edb648041dad7eb698077f8d85f2fd00da63207fb4c824100fd96505de41c70401a62da9421904a0b874280419bc065a1afc3b84c63b04181ddc1825001ab6071c002e610415a90eb84280402e109012f07f9074a03062e418abb8ed65a05ecc1cee0a33690fc0fe001b81d1f8c1c3976c069bc3e41b316616b7005b819b217006acc1a38068b8021d08c1773742961b0402e1d1013200b842080418aa375070d0016b066941c65075d01d34 0x106d841b3f076841a363fc068ec3fc7f1bf41bbc061b018a4401ce0077f41e3644186a06007af0193200cb85505ff81be1fd6521906d5318ec10bb07f142a828819e9061ac186d0eb5428041bf22b01a0062a818b2ebfca5a06e3b296815eb001b3a068b4fd41d7806cec7d402e19501cb8fd6b04192906ee4197b061ec1c3d6f4077d01dbc0698ded018600eb874805f901b6c0ea57b4ec106ecc29c006ccc1a2a43f065cb72548641062a6e3b25681060e47d8006cc81a27068bc1a2c1ed06cc0fb41ead6ee077b818750789c037259c1dc6521904f3a8412060c8a0b96108041b22368329610a041aa900b870205bd81d64063f81bae7bc0ecb708043069acac00254c4c1065a01c200038c1d508201076ac1e41836b8c654a04006c9c1d643e20bd0bf061a81dfc07795b8c806fb81beafed9619041bef074dcaa81963169074f41bfddc85319076a14c6411700ec854805ffc5ac0067f01d3f067fc1b220b60063205041bb4400259458107a881bbd1c018c40410608440daec186206fa17074c187212a307774ba63a04193b060fc1c001b80b53b80b106ee84a9c986072e819fc2dbfcf541cae0019f9067d82d0edc6dc2e9ff91e01c2f070cc1deb077bc18a5060dc1cad060fc5f48a0cb1c941cb9853da1b04cb01d30129001da20ae1b31b5067bc2d419f60b23b5241e7c06edc1bad) (cond (Nat.blt j 29) 0x10b513107c944944b41b26672001a7706e808f50f41d3f066e77214864106de01820078cc18212290608b655086410718c1ec7a4006df44dd0e88e84f46065b0d1ac074f02a0884183a07e3f776500954220418ad72916006dd41e302266370c1cad7347b1cbeda5a05ee4013a063972ff5968119edc0235069d81dba069bc4c90d41a7413821e8c1a79060b81dfe068947f018357e007bd4183800da652041bfa6c18a60f6063b003f6994173e0b900ba6540552e98e810b006295ec818e1a54ed3b072ffa9681001b7106dcc8b81c8fadcbc18b6062073c8207b881da406ac8fa81962077d42fc18a00b7067f80077e81db20699c1a6f069b10b418b5061073c41af37b86fb07bb52076a41aed061d06065cc19650cfc40358c4c13ac203241d2606fb8042b069944a04981b6e060981da706bc418b306d9dfbdfc9fc1fcdfc43881df428042a062c81e640b1ed9fd6b046e8186a13a4201b51b3001dad06db41a60069a81a62428228076901ae8061bc1aee00b8524041dbc062bc1c717287b206fb4e652d31b07fb4c424109506f9c2ec2d42d819f50ae001b69068f04843fc1b67068f81da0a85ed3b05ff81ae9062ac1c6d724078911c9fa157e9077b1d2e14a810c19a40b87f4062cb2ffaa281003f43ec1d7c06f903ae15201078f418b1062e7aff2a281061a43fadd201225064a40 0x1003102071c0011806eac011a7970643ce184f0010199b7cc2c6542f0010c075c800cf5418350046c8e0014b7ee0051a3062840181897cb8ed6b0401461a643e00415a063d000c41a47360024a0071980592447066dc19e322f0619c00c1a6e00206b8400c9f04940181b7100748312b00647906ed40194071f00181e76007078ac01d20658401818fc00506ee1dd00201bb71a500806fac0249c018a700826f7bb00726e060b40189b43ae1ca0100426b5ba00306ec018b6003078c00181ae200506b940101dae003076bc0081db2001e3006a8898d18c581cc429c1ee00c1ce1524072ec1cbf12d0ad068a41d23079dc1e7b064c43b699201060941d3206bd818e2063a88a0edc2bcacc2c01d6406bc01d740b47b3076f06d40078b89844f91841aa00a572f506cc8a02bcd0669c809094f8439818f93c6e418b9076ecb988d4013d4602600ae081dba1b823106de88b40077908fc1aa043f1617ad06a8c1838078a1eac1ae11b107584899fa86c83074d7236a5281)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v565 : CC8.value h 565 = h 2 3 5 := CC8.value_turn h 2 3 5
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,false),(873,false)],[(565,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113a00dcba304013800dcb8704013600dcb8504020036a608100600ca9820401002ea61010000000fc100ba98204012f00edc7604012d00edc7404006600b987104012900edc6604012300dcb630400b100fa9650400af00ea9650400ad00da9650400ab00da9630400a900da9610402c02e618410090a500a98610404002e5d841002d802e1d941002d002e1d841002c8c00987650400b500b87550400b300b87510400b1180261d5410020770024400ad000001f040261d4c1001c002a595c1001b802a59541001b002a594c10029c031d950100294031d94010028c02dd950100284025d95010018802a591c10018002a5914101e00a9643040071008764304007400875470400750076546040073007654204044036a4d4100f00da9310403402ea4c4100d00da63504007900d963504007700d963304007500b963504007300b96330400711002a58d41001bc000027c100a963304006c009763704048021d8dc1010008763304006600965310405001d94d810018802590d810018002590d0101e009643104010021d89c100000003c1008762504010021d49c10000002bc10087525040000002f0401d9498101000d53200403801d4c90100c0075320040280150c8c10080054321040140258c4c1007003210004000000cf0400002fc10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x1009c89bf72e8c241009abb658c241002d87eea594c241006a261d0c2410068661508241009a099772e842410098f72e44241007bbea4c4241007b36a4c4241008e87b6a58c4241005be618c4241008f43fb72201008ec3b726201004a43faa62010049c3f6a6201004943b6a62010048c3f2a6201004843b2a6201003fc3aea6201008b43fb71e01008ac3b721e01008a43fb71a010089c3fb71601008943b71d6010088c3b719601007a83b5d9601007a03b1d96010079832dd9601007ec3fb71201003a42ea61201007dc3b71d201007d43b719201006f031d95201006e82dd95201002fc2ea60a01006d839d94a01006d031d94a01006c82dd94a01006c01d950a01006fc3214ca01006f42e14ca01006ec31d4ca01006e42dd4ca0100416800a6531040085bc01b41a307653280401a10c7651804017f076541804017d076521804017b076540804017907652080401a8075320804017507651080401a70cb21080401a50c921080401a30c821080401a10c7210804017f0b7210804017d087210804017b086210804017907621080401770c52108040175075210804017306521080401710c4210804016f0b4210804016d084210804016b074210804016906421080401670542108040165162053210804016600fedc40401c03f6e94100500edba504013f13c00dcba504013d 0x7fb594e410079bb6d94e4100790de772d94e410078bfa994e4100783f6994e41006fbb6994e41006f3b6594e41006eb6e594e41006e0bf7ea594e41006d8befaa594e41006d0be76a594e41006cb6e194e4100da0d9772e90e4100bcfea590e4100bc7aa590e4100bbf6a590e4100c889f261d90e41009d766150e4100c8c9e261d50e4100b9ea5950e41009a661950e4100bf49cb661d4a4100bec9c261d50a4100afea5950a410098661950a41007cbfb6e864100cb0ca772e9064100adf6a59064100ba899261d9064100c98c8f72e8c64100ac3fa98c64100abbb698c64100bebf658c64100be3b658c64100bdb7258c64100bd36e58c64100bc8a97ea58c64100bc0a8faa58c64100bb8a876a58c64100ad08ba61d8c64100adc8b261d4c641004d89eea594c641004d07f66194c641006b37290c6410089261d0c641009cea590c641007ee6150c64100b88aff72e88641009b76a588641007d766148641009a6a5948641007ae6194864100996a59086410079e61908641007ae61508641005b3fa8c8641005abf68c8641005a3b68c8641005985c36e8c864100590aab2e8c86410058bb64c864100583724c8641004f88bbea4c8641004f08b3aa4c8641004e88ab6a4c8641004e36e0c8641004d89d88a6a58c8641004d3f90c8641004cbb50c8641004c2a50c8641004e3fb6e8241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x61d68c6c1010f25968c6c100eda1968c6c1010e25928c6c1010da58a8c6c100ec218a8c6c100cfd0be4ca8c6c100cf50ca8c6c100ced0ae4ca886c101198eee1d64c6c100ee61ca4c6c100eb218a4c6c100ec214a4c6c1002ca10a4c6c1002c60a594681002be0a590681002b60a550681002ae0a50c681010dd09d9468100fe25968c2c100fda58a8c2c101184fd258e842c100fbe4ca842c100fb64c6842c100df61ca442c1001ea10a442c100de61e50828100dde1e4c428101081d60c8281010d55208428100ffd09d94281010c55188428100fe3b6e1d64100bcffb6e9241010ab72dd924100d976e5d924100d936a5d524100fb8d8f661d524100ba7fb6e8e4100cf3b6e5ce4100eb7fb698e4100ead5feca6390403a93fd3fadcba6390403f5fed96390403f3fdb96390403f1edb96390403ef3f2dcb96390403ed3a0fea96390403eb37efda96390403e937ceda9639040106d00106ec00c6f0008ad803e33762abdca9639040186e80147bc0107e000cac8008acc03bc36f3e2cba96390403bddcb86390403bbdcb763904037eda8763904037c2f6d9876390401fdfeda5390401fb3b63b3dcba5390401fbfed95390401f9fdb95390401f7edb95390401f53abdcb95390403a9dcb85390403a7dcb75390402e3dc975390402e1db9753904036bda875390403692bed9875390401e8 0x405e0cb9da3b0405becb6da3b0405b91f3c96da3b0405b7b96da3b04057d876da3b0405b6cb5da3b0403feb95da3b04057c875da3b0403fbc65da3b0403f9b65da3b0403f7965da3b0403f5865da3b0403f3b65d93b0405a95a6cbad43b0405a11bbc96d43b04057f532a96d43b0403ebb65d43b0403e965db93a04057996da43a040527a9d643a04057596d643a040560875c93b040539876ba3b04053c875ba3b0403bb965ba3b0403b9865ba3b0403b765b943a04052f876a43b0403b34f8965a43b04052b4a5876943b04052e4a3875943b0403ad476865943b04052a758643a040528758543a04053ccb7d32b040479987d32b040538cbd962a040171b4ca92a0404fe875ba2b0402ba87b632a04052e87b532a0404be965a32b040438864a32b040469874962b040462854962b0404f0465875942b0404e9463876932b0404ec461875932b040434865932b04043d874932b040430864932b040434854932b040437879652a040134849652a040433879642a040431879542a04042f879432a0402764b8758632a040274748632a040272548632a0404b2758432a0404e3963da1b0403a1932da1b04037f832da1b0404e34e0cbad31b04037b432d31b0404a6875ba1b0404b7963ba1b040375932ba1b040373832ba1b040371432ba1b0404af462963a41b0403bc863a41b040478) (cond (Nat.blt j 6) 0x1017a3b7ea62810179bb3ea6281017936fea62810178b6faa6281017832faa6281016f9bab2f6a628101ba32f6e5e8100bfb2bfb5a810188725fb5ac101a9e1fb6da8101b832df69ac101a8f21f69ac101a86e1f69ac1019fd7e661f69ac101ae32df65ac1019ef21f65ac1019e6e1f65ac1019de1f6e5a81019d61f2e5a81019ce1f2e1a81019da1fb2d681017a0b8725f696c10179ae5f696c1019c2e1f696c101a932e3596c101a8b2df596c1016faa5f596c1019a321f596c10199ae1f596c101992a1f596c1019896de61f596c1016d25f6d9681018fa1f6d9681018f21f2e568100aaee32a568100aa58e21f2a5681018da1f2d9681018d21f299681018ca1f25968100aa18c21eea5681009ad8ba1ee99681018b21ee596810149f6ebf92c1009dfb2bf52c1017b2a5bf52c1018f72ebb52c1009c729bb52c10179aa5bb52c1018d32e7692c1018cb2df692c1018c32db692c10099725b692c1016f2a5b692c1018ab2db652c1017b61db292c1017c21d7292c1017a61dae92c1017b21d6e92c10089e56e99281009b25ee95281009aa1ee95281016aa596a52c1017894de1d6592c1014d61e5952810168c8b729bb4ec1017bf25bb4ec1017b6e5bb4ec1017ad5faa5bb4ec1017a765ba8ec1010d3657a8ec1010cf597a8ec10178f65b90ec1017855d2a5b90ec1016fc7e725b6cec1 0x76d950e41076420805799094c428102152e8ec1b85d94b0460650032e1520100b8650053c56fd1b6d97652c105431080418003bf52628eb41c01a4907766b46c3e837b1270e54ae4363b31fd62b0b76318044f0e07300feda4053881a01f41d15a32dfb5ac10b6b8ca65a04974b852a058c0f410fc1d50ca0100643210548c18058803b73e46fb0fcb98804e9019c1883f2dd6010fcb708043f2dd20100ba750051dd0841ad3b44c02e59520106626f7002e1c08100b8742057ec29428c9c41bce8cdfd8943ac3fb696010feda780418d5098c6c10f20b85428043faa1e01314ac19c2e9482011a97590a81a75d64b05098c428107542080404690763108047f5c00d9647048ed94319049064310805084037e1bd3272e90ba852806a17592c1a85ed4b07b5908641ed43109042e590a01526431a04fe4063c0a306d0fcb8780404fc098f0438063707606a00cb8760403716b46396b04373e14ad0f01c8c0032e1d015bd06744d942bc730d0b7396ccb4f22b7015e8dbd7b83fb2de010fecb88041918cd8c52c50f4f94d888b00194c4c10b96528043fb6a2015b7da652190480fed9880403b65941202b82982ea1ca010b752080402dd4901526310a05699394aa803a40ab0b7531807b5948641b7ca65a05a01c87b2ff6ac100ce7affb6a8101bf72ffb6a8101be372fea6c100cdfb7ee6281))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x101eadef49cfb6590e4100d96450765ba92c15b13346e20cb7528043f83d4d956f803fa9141da6fe4b057fadf699681733ea652190407695b746416600986510432e1960173f00cb76504cd5ca1fa8ce48d40190c8c10cb7548042cedf6a5681b7d965a05eb54b9690c9dad44a7b1948641db65219046ac032d958107006e3286bc0bb3340e20cb542807b6550e410bfb54da3b05a0763a9952a31b05a92df654a810169c3fb6ce010cb632804036d8c41641fc48d0c5ba43d44cda6c3fb6ca014ad4ab0e81680641402595141b7d964a0419032dd0a012712fb574010d9e910b04b929c5901817fd4b4184025949410096527042e5882012bdb7d962a058009642504194026148410064202059ad9cc32dc820100d6327049bc99c32e14a01b2da91a04dccebc0350c8c100a931307b64c424100a910304be539818c189691ca150681625654ba1b0400fedb880419c3acfe5ac42f43ec3fb6de010fedb68056a82f03fb58a010fed648043fb59601cbfed6a0403b6994112a00d9622040365908100d9652042a032e1ca010cb874805780200367266e4a92ba0cb6548054c88bc07265210cb64280467a52b32af271530ed9421905586d9364ec1b76d94b041d90ca01009a1394f90399ded8f18e13dcca832d94a014ac221524eda3109040290c8c1075310804af0918021d504126d723 (cond (Nat.blt j 9) 0x49cc9d43f6e0a015635eb56b5fd1f86a100c8722040321c9010fc8728054f00325c981730db7ea6b05cb60ad4c6810fdb72807b6e48641194cc3f6d8a01c8fdb6a0402e588010c8652805090cf169c04e90fdb988052d09994f59cd6f5cad9468100b652204fe83f6d4a015a2db5ea3b04cc81903e400bf1251a94b71b9083a88fc79d4c006eb0bd0be1241a84b676e17a1b80bf67906400cb864054a14e8188186c72d729db8621905d5e7008652005f858d16d14c14b8cddbce1ed94a810b116a0053200043fae1e010e47b3748652a05cc428c289798021908010cb84280473a93403650d4100d953506dd7652c1b8d954a043f6a550864153d6b10018690619fa90c82416af005431606e17a92c1d65ea4b042a31f594a816ee00c953f0df450b64328049888f04b003690d4112c0be0a23e53f1c7d962a05ba804f80704fe63457e5a652c0e10d4c9a9adf5952810e12a007f20fb8f89ba81d400ef0e8b75d64b041f7593a8ec13eb15b9cefc1c805eb060bdbb1bc05e98c4db05907a04d02b10709b9b7e856927833b658864106080dbc9acce586f90eb0f83710ff060ea95439043f58b41e7fa8c42413e70606e306100dc8cf875bb01799de01e81ec3845951cdcac4dc5d58b01f01f43fb6d6010617d036645dbc02e18dc145788e1550cb750804842636e33aed9320906e1b64ec1 0x166e72e660626275418f03218ca011fa0c85428050a18c281286dc392e36992810fdb858043b6e1e0100fdb95058b7236e5a8147d0002995141a6542190590a842c11ef0018e05686390c9654805981c818c97e1ff40298c4c15f1f699681062d58d11a489ffb684241fed631907fb68c641654a10b0595368ec1c74da3b0401d50081c7ed65a043b1d020101da0b00c7544058dcec85f45b031d0820143700218c4201728631a04c7a0062f4031d490118ce765bf92c1fe4310904042a5e30f91b80c75428071f659681c7da95a04187d0e24251b40b91300f847fc7d952a05de000628c02a50c41623006431307aa50c64100a6432041861014c8182b6794f80feb98805ae01a81bdecc03b6e5c14fc4f05241bc00cb97005af0895bd9824384fdcab45fc388c1370b0221edb8639076e3a9ac14217795fa329528631a042f1e883fc687b6e15241b8da95a06e36996813f713f0a81711726720ba6428042d807a357c5761f923110362e3b977300a321304ec989c0525794e15e87dc3f6e1e0187b952a04eccded5f8b843f6e1a016ad060913b9dc1cd819438654a842c15665be67c0fdb64804dca1ee8ca8100b964205562f060b9300ea43505a0fc8748076e7a92c10fdb54804180db9dc199d50ae86c11616f65a2013e1de93b07b914e406280187b061e5cf03fdd91d8032e18a014a9)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10bb4ed0619cf061843618ca0107d5e662d37887b962a043dd9b9c81a894cfb65486417a316b7f51783f000ed8650723fb5a810fed878043ea1f6552814e8161061a80061d4adc3fb6e60113001de00372e0412e62325e42b601cd8186b7a64e14c2c0182f0b10af004321504183a00863240418332780cb8708047d0ac9381780186200c74240418770b3c7da94a04a885942a31b0548c6a15bc5802c98e1cf12c4ecd5098c2c12714b61711a53b00754318040064c9fb56e82b92d82c47e44f003694d41c7da32a071d7692c1c7da54a048a827bf4b066b1610a976d3b6162004bba9508641c7d954a0403aa55413b47696ef01f9dc90192b4af060a418002194d410064310040190c48106b73d6a9675677074310804210c42011f906190ab886ad6bf6611ed085310804021948817b34241a91ef1be1ee0fc060b01d1b84376d26ec7d964a059e8006489a8caa8032e1c8176c76206406842e1768ec16805a76f8063fdcd01899b9a80a9d8e01b40218c8810cb8328059d8196749f32776879df1d980321d081874ba3b052841823303b659601fed93190484ee1364ec10f20ee36596812251e747f010a0c428152bb83d91b07fb644241019bd8e7b6fea6c14a93406e9063c19c5cc535d98d8a49e0566547c964da3b05446d3323699681091d86f81e01f48258d4a4a601b9818ed4fb 0x4036e610133941bd97fc36e1d2010db852804032e1c01066a12b94c90a1fdc6526062d0b9c184ace592e8ec119094384a949e007a3062e019a863c642803f01bd4b049dadd4b818a80700628819313b84ea3fa2a435be5e3c9ddedc182919490ee9f2f3962ba1b0418fe7ea26e43f4610eb3b374c962a0507f3062c3fb6d8e412aec8db65a042f0077e0668c18b35082818246f406a5271226b23f527f07b0f75290628c3a18ca010b96ad6a973d6bf4a67e5179060cc9a51a050b4462334102a43fa1d2013a33cbf5197a3f71a8100eb549cf062a4680062800dcb91042ecd85fa80777062b18c0eb1488187c064061d8028c85415693c4c574f75ed6a014062e3aa2d4801c83bc186e0f00ee061e907a9153d8eb112e5fa65219051063c3b6fe9ac17bb0edb988048f90c40065d818a67716e7065fc800dc76505c4f90f46a43e72713a3181b43a53ec18750ac6a067c7306b24797b816c06098823c43b0a7435439c8edb6a061f194a810ec8748053ea1ee55281061ec5c8076b0628019706244f60680e50619039839174f40ef67f061c18061a819790c7632805ee9354dfcf849ad15f7062bcaec913cc7db96a04353c652a31b045e13a59c0037c6bd00a3103044851bdde939c39994ae86c11ae3f2c7db65a076ffa9a8172d01d88ddc96682ff1f75ef0629cacde88bf4dd5ec82f0183b) (cond (Nat.blt j 13) 0x12dce42e5482014ad5a9da6520904e84006099a95ae01f82902f16c448c680192137b17f064ac6d0218c82012502019a306685cd5a99698dd4b333064d16c8cc0b982e403b26101103b2dd201cb8ed6b0586fe42302df25968153d4a7fed32090407fe67d1775a90648c2e18ca0106194eb1b84188af96a8192c428631a04ca87f42e99520147e066d1c9deec8844c84f0036e19411ffb8da54a05b8550a8c6c12e44e54e3cbed96a04b880064ac19fb0e257f17a062b03726722738060f8e944b42150c60140a844d87001929067e55ec18660e057d178575336683ae596010cb965804e2adf214a810ec8528043060e0dfcb27cb85da4b04313072512601a98ca8196c67972866f46f85b964a04bb89e5caf6a150e41cbed98a07b3f6a28133503217692c1dc8543907fb690e410b9060b919dc800060dcbd02150ca01121c8d965a059905b44905060acdc85cd8f88fa95439045cc1efb2fea6c12ad5e55368ec13c067966ada95439042ea54a013e60ecb87804cdd22d33119d0019d1989980036e58c1479db96439043b2e620100cb984043e18e10e098cae36e550e41db854390432e54a010f1148b05918fccbcac8eb95a0723b6568143b952d31b045009f3f68c424100da31305fd8ca7fb4c4241da95219043fb21e01436c8ea95a0407a9062f99887063edf534062b82984dc1d43958 0x1a654319042f47b10ca842c1001aa51e87f4062e8182c060f8db0684689694690ca80061f4196006aac1d01a018e56f84361a742c1a807362806688021cc98113c1b83e922a1f52210065436041ab1069912624457f1e9d6b1ebd9d3b690c6417e596e92c1365965da4b044806bcc063a8037219415600ec652804700b964604036e50c1db9fa4b052f0633ec8ed96a054f43a3b3f6da81015f4533b0b51b107ab8d943a07b67e92c1003a50da1ee50e814b1001a726e62f760d06a841a34a94310904010c40c1060a448994a906c10f5123334eda410904f061ec6cd491112362c652da1b051dc18b80cb56385da43a0428d801bf54851d418b6066f045c2883995943cbb5be92c10f2c8ed65a054842e11e41c429c28806fa85b943a0494a51c1bc3bd3fc0065f0037298c14731ef46d17f062c018666ab178431ba0b0418f53be90c424100fa64507b6fe92c1ed8fa6b06176d0e810ed8528040060d818f9068f4c5e1064eda066c9ef9d99b854b4e8c7906bc6c06ed6dcddbf50c4241064c01a6b00a6434054cce9003b591414744703a84a04764683ad462da43109041876ea6fd4b0452bd0763ac4700a785ba43a0723a996810c8531804030cb0de018e73b44687a17290e8100182b5b6064c01a390b763280461271a406494dfc3802a0197c142984c50d4032e5d013e25663b807e6f7)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1622066f019a12bf005420205db2e0e814d7e2197692c1064f11c48e803b619010ed6528046942a10b0614a842c13741f00edb8680418351fe1036e50a010018f9231943ba1b05976e52811fa2241eb7cdbd4a0c428101ddc186f2019a85605f27f50697f1064a41a11c2610c42410770cb8438057d97d002e1d04106c9d49419e3072061f819302ae5c0062f41aeb1f91aa0b966817400763220419bb067842c829c1a2106491442d064b018fc48e063060cb1db692c150c061a5fa4187b5e40054311040150c4c1063f458419a05ffa90c641537326a943209057c0e9418f306f231066c0031cc9012e2c7d943a04b83b650424136c36800edb6504036d888127162b941a040062c08063c07b01ec18f80a6197240290c4c10609418ff067d10810f82063ac182d22f065ac8917a14c018650041818fe079067ccffc2918e489c8cc89ba90c424106b8c3f6596012f0001ab206ac03063ec1d819f03fc063c418f30a1636066c002990d8122e5bb5bf62b065988a8182853d5a72232270622f10641f506300196c062a5ce1d886cc1d10e06d018f107f634066b829479469cd060a59c09312e818fb1bfc86da4b044dc182a4bf1e90ee3690e810018a6069cc18e214196037d060f842f4216fc7c8dd2e0f686c1008531304036c3a4060e54900731060887ad9a7fb6906416fc1b22320b3634 (cond (Nat.blt j 16) 0x11f206394b801b71501b24143c819614b10610c75208057001b3e2bd2bc065f42882ac18af061b4a06dac18e363e06394af82841b6f4801d90d01481b2100b8645071dba92c1fa94319076a50c641064e81aa2065f1a0bb46e1b692c10790ed7528049cc8066889a41bdd76e52810020659042b546706d9839c1af9001b34064bdef8a2b2065ccacc2841863187a82c519818b7062bc18a7db863190618ee86c1065d49d803b698c10b3082a81d02b418b8561067a09b49dc187a065f005a007126c065ec18790019ed068fc1aae064a8a0086531041b3506b9818b7060e4183563a2c1c01c419714b807b0b0062eca067c08061fcea16a01af8062fc02190d010683f6007543404563c62e57a062c4192d065e46f81d8c82013ef07f06c50197e065d9d72e0e814aa273081a2a0639419f22f5618c1a6dc06175e3b122d7c187323c062060019edad5cecf064e0006a9c1a38062c41ac02150d0106bc418b6069067a4e8418b85a1633074061e0010c844100542150418b2060c019680a74af06af402a195c1060ac182d4360c63108058c401d90d8162200c643404192256d46506432080431d0ca01065b0197a073b76da4b04b062e419fe6706aa730dc8431904192c00cb8460610ee86c10cb432805972e128176cb84a04196d065c71b6e128147d3a8c7edb4a048f6d0f686c10018655f4 0x1064ac1929063dca911f48e81f819eb5320638cb3ef56e37c0cb86480419320639819f4470068e11951d11cc19686ff6ef06ac5ee4197066d18371d52010ec7548071f6e1a81c7edb6a054a40066c41e71d768ec173f0688819ec74c832a04b9f20f686c1001ba0065e418b9064854a019230742e3063bc19b76a406c06d066b5ec05101927062ed19c3219520167fdc86319049f819e900182506df4b8018ec063d969caf83001a312f42eb064859f119d0d8bb1bc00067e819e42a006388a84ad4006c942dc1a8ef9bd186a86a66fc0698824aa063edcf148818e33bf4819c3d419a7001b2406ac4182b5da9c1bbb069dc1a610043205041a2d06e941ba90683bc44ef61ae50e8186b643a04900dba43056ccd17dfa43209043bcdd6e5b692c1b96fa4b04197f1fa730227db6ea4b0489c19ba4ed1310ed8658061b6d0e81001af91419af06ab1e3b21cecc3fcc67c06ec01a6c0688fb690c24100eda45043fc44a50feb86d43b055e4a94be9ec55f419b44b52e12e45f7001b6806bd5a3ae0cebc867806eb01a68101abf63a152cd28c4c95e21ae90e811a75a1001af306d981b68199d81baa0699819ff06de44b802a50d0106dd173ab4ef06af18dc036a51414af47f12b12e5a05a257c4b94ec4aa4e657a0ec8658061b290e81001aee4ce9c23a84eb0639092e106c941b7200193b0c1afa)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x46061781b36069884a94cd2d019bc6e9068e0f068d818819b8066f9552006488b9c2f81ab1069f07b01bd2e03a1bc52dc19419ac06bd43854a10b052f0bb43fc1c8bf1e984001be9061cc1ba37dc06cd01a60068d019ba6e7068d818019b66e9067801a2c066f019f80687a5548310a05db6e4e814b92f92ea323001aa4061810794b9506ac81bd3ec18fd4f812573806b984069dc79d2cd2c82064dc9e9eb9d88073d7c18a20ba310805b91ba8b992801a01a3166273a2018ef06bb8cd81a270668ccb41a2f5302e40639c006a84186d73506b8cd06c393e018fa3d2e018fe6d3d418a052b4ac122064881920550a8cc02dd50201062bc32dd0201241a241d3c53c1d8418f4dc9643905eb019ff5ec064c41a2d864ba3b0432190a01c86da3b0403b68cc13250689d4a0cd404e406b95cc53857adaf59528cac10669400c18844ee063c054ae063d1106cc01926da6543905ce17a139d1d13a1cb93841ae2001a75061ac180010c40814eb063b41d9042014aa063c0d0f40a81fa53f062801837066b018e006489c952e5cd41ab11d390196c0b8540805391c800069c41bb34e5061c13ec014c408134e0c754080431d44201546310a05e9c1a36068d10e41868c76da3b071db64ec1063f803b2dd010932701bd2b6001bab00a93230419a1065c419eb0019a4483a0a8c0218c4c106784192d 0x1063a51f9cf9c882c82d4b06be01ae506af59610c681067c8197e06cd41b65067d95065b83190c601160c6db94a0610ae86c136606a943fb61a01c5d842a07613a8ec1001aee06d801c30062e818e406385406a8c1bec0689d6e82985bc1a2172e069f41d0032e19810a6067f1cc53ac9bc18c1c7d061841a3e7eb0b82f67b33ae439069c81a2206890488a8ccc81916d52d91d82a5195be4180026190415ae375650a90065d41b3c067b610b686c11c1aa60fec758045b56b899c1d90c60100ec86405932e4e810ec642804000ec874071fb612812169c31d0c6010c76428043fb19601068b41939c6ed84a043190c201001bed06a901ef1fb61a81001abb06cb41bfd0629c18ae06ea819f45a7074067a9bfc8f51071ac182f068b1ee5fbc19f2068f10c41a60009321504024c40c1071067b8290b884e83b81ef1d7a8ec175cb93a041a7a069909f48d0d80cac03fb1d017a83342fb351fd3a90fc0261504143d06eb48b84da3b05d72e12814f10fe754804193375ed93a041ab906a90c8c18333f4b82d91b041afc74cb82a04006c80add4a10c681658432a041ab2001aab06fb4187706553507612c4ff2e94e24b6064a1b06e9d72019019e0066f818c19ba6eb0606ed06ce01a38069903064b10d2e1b68ec13280742fe7a818006fac187506aa4186506da818c1d13801926641ba54fd) (cond (Nat.blt j 20) 0x10a71a4577066e81b2c06aa01a3e56706e95932e0a810aa06bf43fb1d20173d2241ff001b36071e01ba806ec02b01ce6062a81a6f06aecefc1828061bbfb68864100dca2304e072e81b7606a941832071c98801ec1f03b01a690ff33d7fa3f5066946d45a403618d4173f3818274bc3a737b00b8633042a402e14c417293af7316e56a556f068b819b043e0e86528054e01b23c86d93b061b2e4e8186ed93a05cd41abc5eb06a80dfd884bf61f2d4a81b52d91b05cc43b6d52012ed542b91b04bac1b75874ca2b040071a41b790f23307ed07d072dc187b069e0182520183b068f81aa847d069817cc3801a360bf068f06a1dac1b41c2506af01abe68e9520d7a4dec3f21b6e4e81001b770719c18f10bd1a6068e1d941ab40ab0f0068e82f81a34068f97c41ec1cb5061e41a76060e41a3c06a991eccb9fac1823181ac1aba0708c1abc61da4e8d00eb4ae72906b90c9c5101b7506dac19aac4d862a042da18ae86c1062a40063b81b74071901e01836068e41aa34781a30ba726324d86ea3b041ab40ba068c1d941a3a5ed0ec068d81cb1061d41a7232a7e77ff00b9435041981ab506ff81ab74cdf8b4a9b86ea3b050e81a3273f06ab82950b03941982e55a8eec197c0c543180717619281c5db94a07176e128107f00edb9304957900feb95041b3b06ce7fa4c42417e627613a4ec1001be5 0x43d0c7b43f447b5ed32872c081b6742a7b25b956c06ee8182600196306efc1be9194fc192f1087b37673f313837630182106ebc1aea1ee0f306be8b47a5ec32772b5ab654ba3b041ca447b370064d81bee5fa0e24293f4366736ea6543904d84d99384006498db8193406fb17e0dc01af725ff01ba87fe06eb03804904d41c7e573537061e818a606e810892dcb066bc18285e93602ad6bc3f2568eda64390418216ff06ed4182d5b400db0193206fa97d8db81af51dfe81ba67fc06ea82f84884cc2071f15c54d4187806290d981b7e5664204b50608109819ad06ed13f418265ae5b34275e7060b13ed39cde1c98006d9c1be336d06b901af419fec1ba91211321e817c00dba330721768ec10eb0d3b84ad1c81a625e46b90e95630ea7fd06ec56c01a663bf7232b6421c7db85a0407ab7f912206cc8006ed01ca406d842e01cf212d36b060a108c78c3ec1a7b069e41a77061d83e818b6069c41be462e06b8d2b81ab34b80618002e54d410626c1b3a0c1af206bb81abe5ef375c7db95a04399ca95f81d0ff419bf4b812662806b001bb106cfc1a7c641ce5073801b7d007653104cc81ba006cdc2d01cee062c81aaf060f01a7762a06b8c3d81a731293671bf1736203e7243b6186010ed8628044c46bc28402188441658a10c681068e46b91c1589dc9d88eb86c4dfd882e0b686c10a656d))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x519819f206ca8bf419a60fb6b50fc2f45a35ae2ff060f418af068901bf1428651a041b772ea4e22e9001979152c9200fedb304184183406f80183606f903e04f05b41cb8068d76e4c4241062c418e1062f4dfc1bb93e557f3ff2e9060e41bed5ec0638cb9dd852fc19ee2e606c9819a2001976071bc24af7c183206ef94a1fa019ef0679c1a3347337e062c0039e060c41bbd060cc1be10f506fd4196766b1419e8069f03064ccfcc1ae47e50db932804a363062f12ad1f9f980065cc30679998dc060c41bbf069e81c7506fcc196506c883cc7f8da47d0fec193d066921ee4ca81470531068bd695f91dc92a5a884881b2b00196f071a87f1a101bf10658d99cf8c528182f06ef548c18395242c9081a263390cdd01c2e57b0019703663f8064e9bb8006fac196d071a1484863b16e16460182d06eec18375f81fa009832104f8002e18c410ed1313a0064ac1a223eb06af0cd4dc01c836e59601931ba0b041c286b76bf32f062d43b61d20106c8dcc94f4182c3335b25a506f80fb96fc006f941bed064bc4f920609c1bb55f2081af8064ac9cd8fc3a44b4df01c2806ba019e633d062cdcc4ad9b95afd4f16c55c4fc41b22060ac19273ea06efd6916f8fb40071847ccde050d8e3f6e18e41066e93e93e4000fedb6050d0006fa8dd01aeb06becd060881bb01281391ef5601c1930149768 (cond (Nat.blt j 23) 0x172b951a0419ea00706ff00201bff0070759001c19b066b00606fd00141d30004074c400c1d33002074d0006ed41c272361ea1a03be12b074061a4186706fdc1bf30645d4312a860688819fe06ac81b3a6a167706e893ad2d45c56f418f30639c1f0186f064ad6f81c2343e3fa1227bd5e94f300edb64079ff6da81061bc3a489c3f9d4a0106e95d7b6128143e5ef001c7f065fc77c1bc186406fc84981d60538061b94e59f01c6906c9d8f418ec06fa198832ed6670fec9880419690019a4071f45536537104919e81b25063a81be606d061881bf0063b8186006fb01aa7071b57d01c73412f5d16817900cb87704ba0bd5d2e58a815f706fe00699dc1c66065a44841d3b2fe6750609ddccba8006680c4b9069060f81bec1200c19f17a6061a026fc3a06375b30718c1b2f00197f2d2e03fc20739c9063941be1068060f41beb063a419f022a0668981631743ed5a72f106185da57d01bf5001bfa229066857287067060f01bea0fe1621733b10c18665ee6fc2f42f36273ec5a6426061803fc1bf45f3061b0c84206cb41aff067fc18e82f9571001bf9073a56066060ec1be90fd1723b0061b51a0bfd6c0bd95cd5c018e70089c197f10720194183a06fa019f306a8c1b2b4b3091e4b47e06ac5df04b1ab01b35001bf70739c898197e18190183906f9c1aa23e656e505c0eb8186b 0x1067b81cbf06ae4eb0eb5af988c1e1de0186a6b36310ceddfa80067ec1c41a419ef4b06f17ff6220c9652805dd9de0fb81d64060801cb93f06e606abcf8993fd766001a019c1bc32dcca0106efc1cfa06bb41a6f069ac187006bfc1ba76ee069cc1a235ff7327b6591d81a690edb84805000b76270579c3b2dca010edb72805a30906ac589c1862060a0182662684b652a04d901c670688909d4c6815ba007420206df6a5281b7d954a06a550824106fac1a774282ec2fab7d943a04b9c00626418640699c1a636e25f37aa06498a94192084b962a050941c3f069d0196106fa16ccceedf69528101f068f1ad48069801b7806af97f8691fdc1c2147e063f40796068edad07068fdaf81b7706bbc1abd453fcac826661a37f0070811f418fc015614750068f9af41aee4fe2b12c3881abc72b531a044068dc1a3946406dd4625ad019200ec8728057e1bd5f9dfbdab4db1be403b2d90114ad8ec5fd006419e3068d9abc3b61ca013b86f006680183200f48e5c1b64141ae8293e01a3806dc01a3443f068c84063ed7d1f8d7cdfcdafcee83fa1ca0100fec8404030f06d85cad8c681068d01b6c06b9002e588811c3b6d8a01067c07097b9ef5fb57b402c1cbc063b9cae8c68106fc41b2a0c0285066e09068bdab93881cba060a81b29069d41976063c818ee3ae06fc01a29951a30b0432e58a01)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b41a3d4206767eb46f064e41ce3076061b41873062ad99418c036cc4c106106ff41a7939f4a870d972b31b0419580cb974805963d742931b04325442010b2dc95439041a27729541a050f99528c6c10719018313b7087420806e7695281429510a0432e50a01001c69071b02e02c01a6206a063060068c0fcd9a5ef91881a4187e59347c541bf1069b5de01866feda3090436594a01068a0192a072d01daa00b6531040294c4c1643b65ca01775433067effb6d4e4142497ba31a0418a97a50c97108041a43e5c6e8c281541c36542b71b065f6d52810029ce729510a059468c2c1002a42841a33441a2150f918e9eb57c8f9e56e8c681b95d31b0419ef427002981f81a26075f01a300a16113819fe3e16377ac4305dfe1fb86f41aab067905c93ed09819e8729431a04a001a2e0a407c07f0689c1a2f58f3019fc3bf6357aa42e54186a00d43130418f707285e9cef41cf0067fc036a554100da653069974c6c16ec069b5ca594681065fc295c94325c82010ba97280432e5ca010c97428055066fdf9f6950824143e070846e40075c41e41e01cc1c444b42dae1e858a8519be4f1c19f76f7cbeda8a05afdfd1da0ef594b4c6c1001d81d48181baf074f01aef3ba1419ee6b577e62700b8722042e1c82012801d480816f16ba7ef3b8001c26067f01c819f506a081bab06badac01d383b6 0x40181d3600606aa40184a1a9c0144a5ae80104916f001c5b00192f80152fc0101c35003071900081c7500b0801200f80fa0fc06fc552c1c2d0c1db4075ec1ca5071f4fa0fd56d02a81ab12b1074d1e81ccdfb01a7e069f01b2b0e60a9061c90a0545bfed321ca81073ec00f60f8069b81aa90f90fe213070ac959ec1ea01a3e069c01a6a070dc1a7a063981f07a81b29061c060a873f7f07e87e67ee3f5060902ea5c6010b7542804b6ad009721105be81d2d422a92d31b041cf67e6064b8380b422001a6906a8d17a30c2e994a01737078069c01ae54326e7003bcf06be01ba8070c01c7c0698de84006a80e2c1c2343b00d63120403b58d41081d6b069b1b8d0b800f20ea0f3069d83b43ac1869061bc1c207326ed7fb0db872805a8c1fc1d247727700a0729069b81b7f06ff4ef5fc9cf56a02e01ca13e0063e01abb061a80250c4c13f97240fecb48043fb1ca0106bead3258a81c75ed3b04183f073a54f5bb000eb0ec081a6472b7f467d07976c07a06d95ccc0071f01a6b0c1e8032e5d815c1aaf6a9001a730e10e9076fc1de1071e81ec1d16524669071074f01a6142342467a7ef473071b01e8193d0739c50d0b9aa14cc7f018ef2a2068c48a81911a41d50420106abcc1c1c6f060f086ab340069a8187500eda3504183e06ffc3b01a62732001dbb0e50bd069943801a6f077070) (cond (Nat.blt j 27) 0x10760a006206907d06c0610a307f3bd0ba54180485fa07aacef41ba93e73fc063b01beb06381dd84d4efcca4197e42a52d423002074ddf840079e81b227c1e96f41caf06fcc1be9133065e81c21761001d3506ce01c82841e41a1e741fc1d01a2b068bc035948817be381d270ba5428040355080100a9547043fb50a0120197473b0c24247ad422065884b4197e065d8f854958b00061079c41cc1a7953f5f00638c1ba0001c41c9707407706c06007484606eb5cffe9950e41062844a969f6e7e9ac10649b236e56814bb954ba3b042e81a720019c1e6b06d6d206bd56ac1c7006ef019390b90f3068841a735ea06de818bd062ec2b94e5cbd9068c2c106e9c1a6e1252ab001c81d27401c41c01e697b1c4d652a041d6c07ac80150c901006542504ea71f595281c8d654a049843071a41bb56ee0699032108201143001919065915a849450018d8069b550a8c2c106a8818b80c03d60616c1a61062f4321d0a01427631a0509d44281064f02f41c61002073a0013c58770189206fd53b99f994a842c1061ac1baa076b81c68064ec1939071e019f3073c1dad6d19b418e100b06b9403f2610100a13d0076202040204f43b001c4d801cc80810070748c01c4cc321cca010051385f00041370c87208040084d57b000d17e00034ddd4010706c9c01c1d67008060d001c18350083803fb6c81 0x1003081dc1820003067ec00c56818270030e309ffc0141e801987fc0074c18b597b52c100506047b5950e41003780359514100c0c1ad50b94819600a400c8744041fc0087901aa6002070c000661838cb0b50e00678001d4c5017a6007510205e8c321c420187ba31a0401132fb5944241007076fc01c3801ff27fb5a81005065b001019a3005079127004078068bc00c1dc5ac0081fc1ab1002982c41d41d02d82e02842ac80a91af0b00b7581cb706edc19ba06ec41ced51e06fac0150c0c1074f861019b3066c59e15815b01b74064e41c726e1954a32b041a7a53c1021d0c201076bc1a800a20750b307e066d90681be7074ec1bad072bc1bfb06ae01a81a72c4d962a045b41dad06acc04500aa7ba2f7066a01d7406fe41a70002c01b900af3c1801dab440358c40100d6514046542069b41be206fd8184190a88006b0a90a6344fc193c081bf576b06691ed800a506a075841b2d1a7301fc1cc44c01950c4113d2e306a9802594881062cc1b234e906ef01a67641d325e10ef06a9c3916601ca6002a881a406724a2c1ee20fed328043fb54a013e0d3e541a0403b551c10819a8066984ddeb8196c7b70040c1b3c)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v565 : CC8.value h 565 = h 2 3 5 := CC8.value_turn h 2 3 5
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565]
      cases h 2 3 5 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,false),(873,false)],[(565,false)],[(1385,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013c0b3210804013a0932108040138083210804013607321080401340632108040132043210804013300fedc40401c03f6e94100500edba504012c12900dcba504012a12700dcba304012500dcb9704012300dcb9504012100dcb870400ff00dcb850400fd00dcb8304020036a608100600da98004010032a60010000000fc100ba9800400f500cba650400f300cba630400e100fa9650400bf00ea9650400bd00ea9630400bb00da9650400b900da9630400b700da9610400b500ca9610402c2cc02a6184100d0b100a97610403002a5d54100b00b87530402402e1d441003400091005180261d54100248000000af04000007c1009875304007700d965204007500d965004007300a9650040071009865604006f009865104006000b765404078025d9501001c802a59141001c002a590c100194025951010018c0259508101400765460404801d950810019802a58cc101b00965340406402594c8100a00765360407802a5894101c00a962304044025949810000000bc10076526040600194c9410160065323040500150c88101200543200403402a584c100000037c100965140402c014c85c100900532150401c014c84c100000027c100a960304000000cf04014c80c100a00421020402000c8410100600321020401000c840010000001fc1000006f040000005f04000013c1 0x1005b7fb6e8241009d09c772e982410098bb6a582410059772994241009b89af72e90241006ee61cc8241008f7f54c8241008efb54c8241008e7e94c8241008dfd94c8241008d7594c8241008ce994c8241008f88ef72e84241008b3ea584241008abaa584241008a36a5842410089aa5904241008d43fb72601008cc3fb72201008c43b726201004e03faa6201004d83f6a6201004d03b6a6201004c83f2a6201004c03b2a6201004b83eea6201004b03aea6201008843fb71e01007fc3b721e010078c3b6596010078436e59601006fc32e59601004fc32e19601007d43fb71201007cc3b721201003e82ea61201006d436595201006cc2e595201004cc2e195201006882dd952010079c3fb70e01007943b720e01003b02ea60e01007843b71ce010069436594e010068c32594e01006842e594e01004842e194e01005c01d950e01006d43fb70a01002f02ea60a01005a81d950a01005a01d950601005981d950201005901d94c201006982e884201006902e4842010068832084201006802e084201005f831c84201005f02dc84201005e821c84201005e029884201005d825884201005d021884201005c81d884201005c01d484201005b819484201005b031084201005a82d084201005a0250842010059821084201005901d08420100588190842010058015084201004f830c84201) (cond (Nat.blt j 3) 0x402f6da875490402f42f5d987549040279dca65490403a237fdcba639040277fedba2904037e37bdcba629040379dcb962904036afea9629040368eda962904036626bdca9629040371dcb8629040000000f07721d8a4100af36a5d4a4100aef6e1d4a4100ae76a1d4a4100da4d9b72e90a41008f372a50a4100d8b72e10a4100ccfea590a4100cc76a590a4100ab4aba61d50a4100ceb72e0ca4100ce372dcca4100aa3661cca4100c9f6a58ca4100ca3b654ca410022e400c94a80a8661d4ca4100c8ff994ca4100c87f594ca4100bffb594ca4100bf7e994ca4100bef6994ca41009d661d0ca4100bd2a590ca41009b26150ca41007dffb6e864100bf8bef72e9864100be772e5864100babf6a5864100ba3b6a5864100bd8bcf72e94641007a772a54641008ff6a5d4641008fb6e1d4641008f36a1d464100bb0ba772e90641006ff72a5064100ae3ea59064100adb6a590641008c88ce61d50641006df72a4c64100b80af772e88641006cf72a4864100ae772d8864100aabea58864100aa3aa58864100a9b6a5886410088888e61d4864100a8aa5908641007fe61cc8641009faa58c8641009fff94c8641009f7b54c8641009ef694c8641009e7654c8641009dea54c8641009d47b2614c8641009cfd94c8641009c7994c8641009bf594c8641009b7194c8641009ae994c8641 0x1829641a040427879631a040470427651a04046e327651a0404a5532641b0404a3532621b0404aebac870a0404acbac750a0404aabac320a0404a64a8bac210a040479532ba0b040477532a60b040475532a40b040470962a10b040471532a10b04047a87a210a04047841a210a040074832960b0403e43e5875940b0403e23e3875910b04006d843910b0404373bf879650a0403bd879640a0403bb879610a0404683b9879210a040466739210a040464439210a0403b2758430a040460438210a0403fa327650a04043c437210a04042f532610b040438546210a040436536210a040434436210a040432326210a040425325410a04042e435210a040325fedba6904042cfecba690403fafeda969040188940148980108dc00c9900089cc03f3423420dcba96904033ffeda86904008ca0033c3fe3fbdcba8690400c3ac2e9d4e0100ce8fe8fdf72e9da4100bbffb6e964100d8ffb65d64100d87f6e5d64100cffb6e5d64100cf4fb772e5d64100ceff6a5d64100ce7b6a5d64100cdcaff72a5d64100cdbb6e1d64100cd0f8f72e1d64100ccbb6a1d64100cc0adf72a1d64100cb8cbf7261d64100ef8eef72e9964100acffb6e924100ee8edf72e9924100ed772e5924100e9bf6a5924100e93b6a5924100ec8ebf72e9524100a9772a5524100bef6a5d524100beb721d524100be36e1d5241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1874963b040536854963b040539874953b0405af537879653a0405ad1e1849653a0405ab749653a040531879643a04052a859643a04052d879543a0405b9cb9da2b0405ad953da2b0405ab653da2b0405b3cb3d62b0405a7953d42b0405a5653d42b040260876ba2b0404fc875ba2b0401aa87ba92a0401a883ba92a04057b53ba62a0404f4875a62b040577953a62b040232876a42b0404ee875a42b040571653a42b0404ea4eb875962b0404e9874962b0404e7873962b0405694e0853962b04016f843962b0402224e1876942b0404be4bf875942b0404bd873942b04053f4b6853942b0405314b9879652a04052f163849652a04052d162839652a04052b739652a040529439652a04013c839642a040531539642a040138839542a0404a9879432a04052b538642a0404f0437652a040527532d61b0401e2876ba1b04047d975ba1b04047c875ba1b0404fc962a91b040478875a61b0404f8962a61b0404f9532a61b0401b4876a41b040470875a41b0404f0962a41b0404ee962a21b04046a46b875961b040469874961b040467873961b0400f1843961b040463872961b04043c852961b0400eb842961b0400ea832961b0404bf532961b040439874951b0400e3842951b040435872941b0404ab739651a0404a90bf829651a0404a7729651a0404a5329651a0400b8839641a0400b7 0x406f0da9ed6b0406eeca9ed6b040668c97ed6b040666a97ed6b0403a8a87ed6b0406e6da9eb6b040660d97ea6b04063ec97ea6b0403a087eda6a04037e87eca6a0406ec6e9cbadc6b0406e7cb9da6b040634c97da6b040632b97da6b040374c87da6b040372b87da6b04037062f987da6b04036e62d987ca6b0402e1da7f65b040627c97ed5b0402bdda7e65b040623d97e65b040622b87e65b04062087eda5a0405fe87ed65a040675c7e965a0405fac87da5b0405f8c87d95b0406a86a5cbad65b0406a3cb9d65b040579ca9d65b04067fcb8d65b040575ca8d65b04067bcb7d65b0402a1571ca7d65b0405e7c97d65b0405e5b97d65b0405e3a97d65b0405e2c87d65b0405e0b87d65b0405bea87d65b0405bc5bd987d65b0405ba87db65a040631667cbd965a04062fb8d965a04062dc7d965a04062bb7d965a0406295b087d965a0405ae5af987c65b0405ac87cb95a0405aa87ca95a0405a887cb65a0405ffb7c965a04057fb7c865a0402325a287ba95a0405a087ba65a0405f757e87b965a04062bcb8d94b040629cb9d64b040627cb8d64b040625cbd654a0402b6876ba4b040572875ba4b04022087ba94a0401fe75ba94a04022175ba84a04056a875a94b040568569875964b0405bf567879654a0405f3cb9d63b0405f1cb7d53b0405efcbda53a0405edcbd653a04053d) (cond (Nat.blt j 7) 0x10b8543805950c86410743208042e10ca013a0a84d63b0568c2ea10a012ea00ed938462ed1c03b55a66a60fecb3805a60fc428460feda8804fa92f90f82d81888e99901807985884e1e6382e2b3c872a059dd4dcba76a7996c10ba953804041a8133ec4e4467162660383ee1ce0100b87340418065f8b8fed6a041889a59d42e0c82012fa327510a07b594424100913b42367930f9560756e03928d1fd4bc2972bfb5a816760ba654806df299681d654329042dd50e01004d46f76a1cca4152866c00e959c45139686ec347752700ed965059a8646900e8d1bd81b94d9bc3fb2e20106a0fecb58044d43fb2de011301200fed9880402dd4d010b7530804d8fb65886411fe22200b7524042dcc82015fa33c2a456001cfc6286bc8cc700dccde15b9080eb08807e82ea5ce010ba853805889cf08076143f2a1e01123ed653190451aa22e0b873280403723ae0f00ba872807b594864122400dbc3fb29e010feca88043bcea42ea1ce011a21f24ee63201da3b2ff6ac1018f76ffb6a8101d932ffb6a8100d93b7ee6281019abb7ea6281019a3b3ea62810199b6faa6281019932faa628100ce9cd72f6e628101981ccf2f6a6281018af6ebf9ac101ccb2ebf9ac101c836a7f9ac100ca3aebf5ac101cb32ebf5ac101bebaa7f5ac101be32a7f5ac100bfeebfb5a81017ef6ebb5ac101c8b2ebb5ac1 (cond (Nat.blt j 8) 0x12780e10053101042fc2dcc42010b9732807b65cc641da97319043adda4046300ed65505ad4bf5bf7b55086412fa6e82fe72a53827c6ae32e0b974380450ba9728043b8e88bf82dc21cc8201432510b0406a9e543219065e995281a97d54b051f98cb69b952c1eda6519042e990e01432651b04052577f0a077c77a0cb7538042f060086542059b59a48f402e15101cb7ed6b052dd3ed6530904ad89b1b801dc394bf007a1094956d42c1bf42d42ad2ac2b00676291e02ac8d804300fcb988043fb6e2010fedb78043fb6d2011b9199c6d3594e81b7d653a051c43f2d0e012c8b88806a801950d410a2010a108c3f2e1e010ef1af0ba974805ce41b43a86d82a1f7fc6f06ec301bd4b12b11c1ab1d0e58ac12ab229eda6219042e1d0e010b800b8732061d298ac12270fcb73805ae06802dd50a01542961b07995086410ba95480419c03fb4e70753108040194c5410e17b44e072e1751a70ae589fcaa47fc8a55851f41d0c42010065211059fcef43faa1e01543621b05a851fc1e42e14c201276a10c6410d2b078daa7b650864101d6e10a81ea8421905aa42e10c201ed9642904ed48ac072700a8645047ac2e190e01075430804ec403e80b07a34af6fd16417806a0fed6580558cccfb58c8641566334071ed96419054b4b385cc1e82ea1d2012201ea2681f400d6435059eea17592c11b6 0x1772b7da53a043eadf650a81dafe65a07f98c4241d94e63b040062a54e64321907657992c1015bcdbdebd9a44bc01b012156e7ae36e0139d389e1a1402e49ccd6b32710fedb38045ec321cc2014c9cc6b72ffb6281cbfda8a048fc3f09ad7a55a54b46c5eb5e9de8c5b42f8d956c4e851e42fddbc4bbb6a486410c8743804fb439a1d2a4ac1b3d852a0550e58ac17760fefe6421907617992c1012d92e818672f10b31272481a3233eda9549042e550e01012cd2dd2f0f1720aa0ff060996062396a98ed643290418616fb2ed009643004f0ba943804032e61010cb87380559149c7bdcfd670591827f36b3674f71a577773500a964105ca990681d65fe4b0543f4fe43219042e9cca0172ada7e43b06e369ca81004a06a44b5eac04a907d0f107b07a7f80720608951ddc1db836ee27857c0a412707656b12c0ab56f00b873004015db064ee50ab0d9bb5950a41075420807b5908241011fce00d6545052c5895b9cae56953a46dcf3b32a7d65ed4b07b5950641008732607b50c8641075410804c9d506816ffed64109052729641a058a97d43b065e994e8166deda6549040060d1d841bd7e404754710674a40bd6626a827c5781aa4f8cb9ed6b04ddcbdd59cf7216e92ad12632d32b73972b5e938210c82010874328043210ca012acb74d53b072365d2810b97428041a83f2dd2013b6)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x116b23601590183957f22b167063061e88c403b659c157a66e5ee7c7c858c7d8591cca586c1060c405615667321380bd2207818e87ae77a77636c16b0bc1a35a0061a07a1b37e6995f757e2a27f2247dcff8ff0182a0cb832805fed65777373cdfee365d28100ed975045128da6fe5b052a91f9ad1efb5d394ec1b8d742a0405633775f07eb1f04270ec3f57f53f70608d5dc32e10e0166c00ed65304ca5d2994e812280ba742806e369d28100fe65505285aac6b369f94ec11aa0ab014ecfadee4fbdfece0ba7438043903dc3eb69f952c1b8da73a0431a70f90f373a652a043c400f946e0f87ae5720a772a651a04053452b33600ba970044a83a0da42f4052912c20da07d81b04a54f805282b72b906d1cd9c7d44a0ad405fe2b8187d32e3f9ac11765f900d801897f07c8ad84017d428078c3ec3f1bd41c858cae4accad46ac1bc18e406306200cb8760432e1d2010cb87280432e1c6010ee2bfed9632904cd11a8970a151c1aa84fd9c8816030d27c3607bc162b95d64b04d8c590f9c596e5358ec14e40cb942804e400063d9f984a4e98ec06944b0300d9645044cc4b9ee4032233a1364e6017a432dd0e0152df6a52810e4b7da95a05bb0ad1199a819e99a19d04dadf69968100743260432dcca01b7d953a04cc9eb8b1373ba1384b8ed9610907b69842413fe3ec943a61b0650a986c1 0x1062d89ec4d0795880ab84903f6dce0162f2b33e96b323e07a0178c18a847c3ea06e0fdb838041b8ec4eb4036e58c106e0720e3464466061b8187a27307636c3383ae0fe87ba54a05dadb8401d0c081543a60b0654a986c14e0ee54a81016ed53e20660772237a873850d98d1019791b40095435047d1cecd78b87b954a0419405b85b4225735062a418c7e8010c84c134480c0ff2a02875fb6e592412eb4e73bb00da653041c8306160e89b6b613a954a61b040b8d653a04373301fd8e81cc9ddb8e65b0405af72c681ac18a0064f1ca93887a4de9ad832e14e016ae36a568101ecc7312fc05b824f3243ec1b00cb9738050739542a040065cd6d418f923a12612967243d0c4060ac61405a74818d6d07bddd0181337651742a060d061360e83322fc2e223967146043c161061b0182a1251280cb95380432e5ca01729541a07b6e5524101688d38dc4f425060bfb6e586414a444db03f6e12015ad061c4a6fb432751b04610ca853b687b953a05bff6e7996c1015e04cd9bc8b8eccedd0cc321cca0117712e060c8ad8491390584047d4e55612e5ce8112912700c8744047acc8c7b005770fdb988043f6e1e01364edb962904fdc182100db96505febb6d88641db9ed6b076e7a9ac10fdb8580418b3060e81836743b62b050dc3f6dd2011ffea65219076df996c1edb732904baccdff9948641) (cond (Nat.blt j 12) 0x418b827800c732404031d090142ac7da63a071f6d4e81c7d953a071f6a5281161dbfe65a045a058bf98c8641273c7d942a042e50ca01164018b9bed8a8d7fb68ee5b7dc0602e7063f49d81867063e418f7063cc18ed12c245bc4c05ac01d4c081143fae1e0117317b00edb87057c8bd0bc0ea1dc9cc99d8be92b92c13a9be818b8063909dd4e05c08c70f614a8117016e26b0138973f84260740b60ba2d3a12b12b818b6063883842f85b8dd0fdb6e7992c119ca60ee50a8113701899bcd36001d50c01436769950ca410bd0a81cfccfbcdbcfc42c43fae0e017244a6068062c019c06225fe7ef38eb4f4d050183b066941835429c8d654a0489c2842bb6e7e9ac1db9fe6b042e058148928836e1d201062ac6063a418bd1fb4e74a91fafa65219042d43210c2012733655bd6fdc3d972a065ca986c101dd01ec6a50c9de1deb6e7d96c136384b953a043fae1201017d43fae6201157fc03fb6c0114ab08edf80196216a6e620183842c062892b01cc18b806c3fa0ac0db84380420774bb07900fe06804c86accb005f007b0ac00edb9704200226c229064f405ed0673f40780a97ba4c18b8062c929826e60cb01afc9f81831061e41e51bc05eb5e70760a7622062c818b6062f04c8794513a0b873080462b3339950ca41776543960b048d07b802aa062e04851b9fc1cbbb6e18a41061bc05e6 0x430f01f466a57592c1437061fc7c404221a844486e5358ac1542a61b04193c01a99a899dd02a24e133145e9dc9c1a39529064cc1a332f30ea069a018ef4adb9d654a047988d021d0c2012a342f0679818bf4251aab7d654a043b6dca010edb738047065a0196673b952a04fe60f2e4a811d8e10e584281b92d61b07fb584241019dc1a282e84b277c068f418265ac136432961b047f08e432e50e01063f08e4fc9cae546812406736786770edb98804ff52b4cb1acc197b06194feddddbdc1a294f90648c1a232e30ba4af6bb067d51ec1a385796b706084ffc7fccfc325cca010ec1e41393ee42284b952a043b6e0e01064a82e019381f80e01bc26c46a2360c97438043d088032d0ca012e4267951a60b043b6d0a0142b951a04006298183a2f006d3b607207362e074019c51cc18bf3b373b124fe651090418e04a44a222000541010421cc4201087410807b69cc641fda7419046e84c8ae54bc7d0066666a063a11b0a8db992f818f2068b1d994e818b400c872404fbcbd8bc84a53f53ed1f44b41929063ededff9508641084c04b44a84bc6dd6b14b0adc7c4ad806634692a06e34bb063bcbd13e4032109014fa00c83240419250689cbb91dda85d8418a91b2369ce81c8da74a044bdcca986c11232b11fc1ec1fd016846b418b7c8da72a040063cdea4a840259054156c5645ec476)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x15ef62762927b3630a222197ba53a048063d818e200cb87005b94807f609d83a1cca01061c99801976462644072224edaf65b0418e7a97d64b041a0abc5b8000b972205c16c1ee01ba9fbc1ab062133b5ff5e746506006ab1ccc1a6d479385d21ee94e8152a224d6432190418c18e13b5da5e64b046a079ee3694e815f50edb8780419686ba0b2063a31f694e81001a256ec6b8062d0f8819b8768069e95a8197472c06998029d90c13782651ab57f57b26c1af066ac1969327641a042a818382391af01b95ba4192d6b5062c4efc19b5765069dd59c19717290698d3a5494de9bfc19e73670f73af10dd8997597992c11a857c5782671ac066a01966fe641090418352670a72361ac01eb94882f5c981a604e6762069d1f881aa3061b10e11b1300c87340459888559579419796968c19a50c8320804990c9d042812006bd6b9390d13d01a6a722068f1389ef81a7f061a01a019c5e6e7594e8127a3675cad4f336390f4c5ed17723e27b1e7064fcacc98dbfed64190484341ba0cb932804188ca550681329610a05506982c170ca504281b94d61b0406b01c884c85be41a334b97b5060fc4bc7f529c485cae50681237941a60b0406ad6b14280ed653805b16c2caa42e950e01068f002550c0172f064cffb5886415cce1eb81a60530064e8be83c5bc81a2c065d01972739642a07fb590a41 0x4601ce019fd7b95b30ab060e41aeb5bb067945f064354af0aa066f52c438020780755fb0649438c2c82b019ed0b101cdd2c0ca5091df01ab6067f17d9ee01aea067f96f819f6150d13a01a61066f0187a954b62b0419f3ed64219049e9b726065b8ee30f654a8126c01ccdde01ab25383ad4b47b406b996d819e0060d03b2e6201652ac9ec217617f0b37019f901cb5ec81ae4060c81af337e4fc664331067e16e0073172c4637b106b8d6cc19bd067d57a4a4ef063fc19f75b73e676d77506abd4d4ea81979068f01a6a3e24d0b50a508525c3fadce01414fed4219057c470ba952806df2a5681dc95219050b2dfb256813bfec9fd6b04072043b7a906aed6ac19b5067b5787719486414e676c06a9979819e8060a003ae98c1068c85aaa57b52c1774063d818fe00fea6504826936d0fec98806cf254a81c95e64b0407ed6fc0fc7a106acc1a2c066e419b55a52ff7394eb3a057b101cc18f926d7b801bede801ab25a2066b019e45b83b13fcfd652190419e55a50659c1a2a7e22fe3a04e9ecafd6b055e018f607076c26a5e07b5d6542190419b101bf019642363b1760069e9480dd49e91f12a844e626a2fb3e40ecb73805bbf2fb6a28101be028c7ddde41aab57b06695fe44f01bc4f4f8429899d29407e46f76f30f342a00dc653052d418e547b0a573b069d53ecdc11dd1b5fdc1ab8) (cond (Nat.blt j 16) 0x4ca0fd84d0337cd654109045f8394e85adc07ba5a824e80f9488c0069d418a1060841b33623068b541e47e506bfd2cc036e98c106aac1b76069a81a64069818a98e18f8210c42010784300a100d6525054f11e803b6994100d642104197006cd654319056846067f43065cc1f8fe9ecee31952813783ad73a01dd15fdeb418a3a9c654a04dcdd0e546c12e33750f372f5e9062dc0771182ea5c601370009721105d0e54ac13717ab3f20ecb838041d5798196a062c807a5da972190419680733b806db3c972a051c4076906af9ec81aec061b81b2f3ba3736a05b80096540041a3774f940060e1d9ddb1ec01aea5700c7543804f90599fac1afd5f33f6061ad7b419f7852a61b041b2b4ea5c73b636f534659f18a8da032dcc60100cb73204da41a2c068997b19b819a643443a06880ff43ae1ce012b5c7da95a04aabf59086414f34e106c06a3a573913a065f4aa84ec0763451812e82d5ea01ae256837c066b01b217e4067a01864063b96f82d881ad06d0bd0065413042b06bc010c40410b95428056842801f52e43e0192d0eb0a40e80b40a64e70cb9718046d8025cc4410b62fd7210e3b93d61b042a42902a00060a4183d7bd06bbd6fc19e91a0290e44e1e841abb5613b64bd2620688c1a21067ed78d7ec50db952804a902f1d2e54a8133c067cd09c627f06072b00edb95041972271 (cond (Nat.blt j 17) 0x11d2fd7a41a2b063065957e418e306e913d41aee46d3be27d5fd4713a13717fb1693a246232fdc65109043941ac19ba01ef179c1a290610658d7dd7e41a35061841b73663069b418e106e8838ff59442413740620d1a8eed9e9d0e586c137d36d37e01ef424ba0ac7ec7819605f6062f81b7f6e07fe3663a037437a43023f36b001ab17e174193f060f41b6f63f069a418bd06df9afde46e2ae1840c036e9c013674a84761707ee066b8013fb594641066990b57801a2268193c5f0062e81b7b6ea7fa08de4de03ec5f45ec05f136736827e17b001aac7bc7b77f860193a64183806da98e81a644692a937a3600688018b806de5ba17c00210c981069b57b4ce1c85bfdbddbccca8db49f41a3173a651a05f909ec5b4e9c3f025d0ca01097431807d50c424137a11e8fb5bd52c113cb9d643a04047c065f11a85ac07ae3c19315e57f306cb56cc34ab32cfed654904cb8dfcba0cc51e839c07ac7a8060b418189cd064bce943fcbe5fc41b2b5b13e532b2418ad06db9af578ccb81a2f7ed06ae01ed0b1eeee7194e8118da8d88cd0da4cc8332f228fd6410905fe42b819a301e945202b41a419a20b931080418e5062f42ea4ca010f201e8877eb06c956ac18a706da01ab232b261fd65419050c02a5ee8197e0018711419275bb5bd062941b666b561fa41b235a96a7064bdef6e3194e814323f5 0x41aaa321ee54a810ecb87804006be5d06495bf42e9199857d5ad067dcff419a35673819a5062941bb76ad4ed27706da169429819f90a906d915ec1be672f22b3201365b12650ecb72804ec8874ba53a04798032dd1011b1b4da73a0437f12b6068ac19edc4db72a04a981ab041cb80063fc187f06ec5a841aab2625d5d41be0721066a43b6e12011af3c6a8eac1ab44701b01ae00182154187d06ebda956953949bc1b6057d067c42c8fd54bc49d6ec19eb5a1573063f41ae33701a83276f543e065ec02a5cdc1127932a61b04e00ecb93042069f0bd48804b44ac9fd69019e67ea12817832a001aed07a067b41f510ae3f106ed01abf434621571063e5bc402950d4156e00ba532041977065d50e12fc187706ea59e41aa306ef40150c5c10b45a606edc18720087324061ee4ca812ee00cb8720432e1c201676067c81aaa7200cb84280612e94e8137fc8da54a043f419ed4711ff1b5006564061b818ee2690cb9748047ce5d298ac100a9745041a6d06a8cbe9abcbae52e94e8101f91fa0182d06d9d7b418e906ea93ec18290696f9065ad7fcda81a6b15b00c6545077195064136a36bdc6410904db0e8cdb8df1fd02d0edd3892c990ff32001f91f8018e506e98195bd419675fb3660699c1825253842cdfcc272f72337b3a236d0084e04f606bbc409fe07066f030e706046301ef83))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x10b74328041b2300b754405de17a92bd3ac5b7b2bd96c1fd632190613294e814ab0ec84280480018600619534604ef07d0fa063941bf76e706cbc1b2b06c949f0ea17f65432905181ba91a53e57c912cec89e81b6052c739620a057b52bb6a7d96c100c8732043b21ce01167ecfda8a0529c3fb1ce016a6b3c752a071fb59681fed6209040060d418390720ef06c909c418ba30843506fb10d81b206e037d43f1c182a1e4064e9af01ae627d06bf96c17989e879cde83a1d0e011b527d83ba52a0578969950d842c15af069c46ec6e06ea94b586c17eeb9da54a046f00060d13a57896a81a2047d5be47f3744fc2743a2001ac3a018b306f95ad41abf6bb064cc1b725bb2764fb2a506dd8606bf41af906bdc1af126a6b9973a62b04e816f832a85aa276306fc1ab406088b9c8e01a6ac3db72a045880060bc1a039418b0543a62b041be16b96b75b74f72a106dc95844e57b419fd5b35a55bf06ce01ab3065c4192f5b50c6e46f5ffcb90b841a67067ed2c455772332347ef23500182d062b81be06b60665b64f62a006dc41a200e34265601385ec067f16c9690192e06fbdc991bc19ac066b97570196d04e65ee952811b71b81bb7fd2e21f02c1a37067e71369ce81c8db74a040310c9013b906ae9b7386800610be46a064a5c856c53c418a906eedaac1ab506da09b1c5a11401cc84c1 0x41b6506d8c5cd8948d2132e4a81061908b88bc8c000629818aa2038c187b235226063ad1b51a03b5952016b0066a81c6b7b86c021d09810874208041b2a00972130435ff3a722e429610a048b08a81b6a2292270018a0066941925070ddc9c1b31081c274aa2e80bd13a068bc8948b518c8d51900061fc2f04e57e98d01924070d819a4071951f01c3f07252e06077c7b64e506888cf93c0306a881a704bd52662e2b632906dc95b86dc18c9ccdf8dfdae1ca1eb9da031d0ca0106cec1b213b72702733b200187d0ba13706689e77a0ab47a0688138c1c637b47b25f8061c8b33e210c174e42e206ce8186407d37d0b01b97b0061d15f9d9ae3654e811b70b10fec87804890c1ae0b176a069d10bea5354ec1c8ed94a042ea50a01942d61b040061d82cc18fb070b5c8c42ed06ef97ec186b1305d2f0197b7730694765f1063dc1c23070f1aac1e4dd432dd0a016262c1f41b300ab0084324040061cc1878065e01c3951ea93902c04b51c019f64b9770066473063e01c2a7200085435057b589dbe418f306ffc1b73062bd4fd7cd884036a54c155187b67d96c14b8cbed98a0486a40724b10b87428043b21d2010ecb748057fdd0a586c15f0481b224f60fecb48041aefb4c872a05de00061a0186d0a5065b41c2e25dfd2e579c1a65122465067ad2b9d941c28062c41beb67106de001d0c901) (cond (Nat.blt j 21) 0x419c1c2006ff958158c036e15010cb8548052981b3b06ed568d3f99941a23663062bdbcd2d81c76068adbad3e01a41a99a4788406db43b2d0a0106b06a80187c0b4320805580473f001ba2068d81ca2068881c6e06d881a2000b4324043066ec1a7d079061e41a54fad321ce8173c0018b07e77bf5210680740670770018b4062bc1934071983b11070d9ae9aa92e53c5988206ec81bb0063b15f18f8ea12c98f018d2bd2c01b7e4ed068c818a80731bb0760660018ae401c354b80eb29ae58a4193307195cd41b3f73b066cc1c747b5068f4c94eb41bf663f63318506df5eadf8c7982c50d11995fc206e8c18a306af41a7f12463d2b233106cb4ce07cd1881ba17ef2761f40e42670a85250e30aa2637e906d8c0062c418ad0ea064c81c6473a32406fd58c98a05066c8406df1ea82c193daa0985ae0eb18f81c344b7071cc8f07d52902d43b6dd201637068bc389906d9c1892b03958e58a41aa51bf3e1b4da53a04ee82c80062a839c192f07185cdcc841bf262f08c6b53a963b066bdcc41b3b070c52d0bc98fc1bb806ccc19f1071c1ec5ce4cc1ddd2acd841b7306db52a91895ecd9828098838c187f62723c2f30018a9062b419ae064b81c6073006ce8b070c12ccbc439856b45e01b866c069f18c81c6f43c23c008743404fb48a4ec98dc8a81ae706ae41a79061f48dc8ac8b08a03 0x12d2ac1aa306ccdc9d5dc1b757397374af4ae0a973b06edd3f0a00da655041841a7606bd0036a5d41064bc1a2b18192d1ed5b51fc1018673e50c97428069d354ec166106acc010029944c116256d0688d7f4898a980063d53d41a264ac0618b699442414ad56b2b04af4b1018b18c04b00063d818f2063dca84ec81be1073841a61072b41ba1072d01a730a1072fc1cb6066d9a9d50ae67728192f5bf67300b8742041c2b068f9385d2e14e816fb7795385374ed06eb418b706abc0194c4c106ae8182606089ff15814e53f59b8036a554107e0b2da53109041aea07e07f5730aa0ac0ad0b4ecfd98a054d403f65941fd63109040063b5b063a49e19d0c00b974204ea01caa06edc1a6907733f29bcd3941ca8069cc1a6b068f5ae5bf43a0fa03ec8902894bdec6e369968106e9018aeda6320904606afc1ab17fb7fd7f93a75370fb06b0aa84ba63a041d96811e41ac0321510106cc8ed65a049b148c1b6a5358ec106b007d3fb698241072c4183f061ac7ece840441bae4723be6fe6b0069a8006389026d66937e06eb41cad068b41c7906db41ca20668802dd5001078483b6d5201159841c41a040c1ab53e8068edbd4eedabdab7fb699641069997d1be83d00301bf20689cca9d8daacee40062f96981a26062c9d887953ed9b00066a418b8062f41ba70729c1a27071cc1b67071e81a39)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x5bdd2d5188cb97a41ab57a37a7061c7990c824147d06f90cc8cb800b2074901d22070bc1a24074bc1ae1073a41aaf0054217041d90ca01073e41bed063070cd553b4ed221073f81ae906b8dbcc1ab372f5a90096435058a8ed10f12c10f45c4ec9dc818263ed0f70e05a406fe8031d51010648c706cfd5ed78f1f65928132dc7da65a055e91ad4f3b698ca4146b7b494ba63a051b31f6e528143c3bf322002a01c25073e0d533073d81aab06b85c9db070ac1abb5a162343576b0f006fcd5f45a41b3b06ae41cfa06b8c1a39edbf65b0418b2542ba1b07236d52814e784db53a045061a418651670ed8428041b4cfd7cbe98c8641b9fa65a0400a04c1abb073c0552b06ff41cee06a8c1ab96ff0708c1ab35795fb42d763575063d6586e82c106bd036e58e01edbfa9b04007c064bcf06fe41b617355a556c4bd06ad4196b76906e8dd9dd941c334be4bc0b757206bf4edc1be500b874404c664662668445881afa061d81a2c7fe0d389680b94ae65cee86c1001e41ab45a221946e82c1edbfa6b0436d9520103b67e9ac1064bc03e99541fa65109041abd5772300d973280400648c1c018fe0c1bf306fb55e41aa97294b173d4fe064d41af573b0ab06ee52c9580193d070941913a0f881aef5a5061ac183f069d52d01b7d3e1c8d742a04f88006e063f01920064941beb2ab3bc06fdc193f 0x1071d41a018795257a57b146753226dc7db95a04653900a410307fa90424106dd3657a92c1952ba1b049f8026f954ba1b04ddc1b70061b990a842c10018be06cd1f913f0bb90cdea0bbd4c8bc04001d660619418617e3071c52a0bb50c8bb818f75ff2ef651a40b069950424106ced4bde9400660f73f553306a836994864156e22d06fc4186147a071b419bbf543219055bc1b7ada6f54b055b40158070c19060c80066941842ea10e0106dc01bbc075d8fb41c60070f01c3a071881a63060e8a527eda6529041ca5072d9af58959aca7716b714025885410065213041c2b7ef06afd952886c106fa1e98196e4283a401b060841823070ad2fd09d0cd5ece8daa46cc193f3a4972ba0b0418a80c872080400e9071b1da04070d01c32eda8429041c7d5fd081c7966343306885ffc04741a97fe064b8c00398197454d070dc1c3d070fd1075c42e994a017645ee071a01bb02539836e1ce015e663f63d00edb85042e0c4201072a81ca8673067ec19bf67d3a9367062dfb699064111fd9bc003fad94153957806ffff990ca414b5061f96c8da12dc04b85bc060cd5d407f606080025885c10094213040242e8519ce578c1b395ae061f4187f06bbc18b95be2ae6fd3345bcc8d953a057b9ea1eb1286990c864195ba64a0400b6142e994e017345be06d981d3c06c91950c82415a0061e418b3) (cond (Nat.blt j 25) 0x156b33d4a20db9538044062d018e433d53c181822063d818e806cb81bbc7f6654a10b04c9d50281002d45981b7f060bd1f8ce559c1c3d0e8071b51881de36818dffe1ee9928106ca8181fc9fc15cd5f033390779cc9d842816c18e306edc0062e1306706ed800b106b841be107395a076e16e9cbc1afb6bd06ff41cf567706fcc1c2d077ac1cbb072e41cb35fc062b567fb06bb4fc4a563060ad3dba994c641061d1ec1eb01d230fed8780431d4c2012a806f8819b8401ab17f606ec81cae06cfa18ae86c1fea421905ce190a81c3d862a0761ba92c10019f07f206ee01cbc076bd6c5c981af2073b19b81dad00a65110402ea1c017b84690c1c76061a0183a069fc1b287e496ba41a04196d06a56c002901ab47ee44f9018a006ec81be6070800294844147b441b25073d81af9874ba2b061cee8ac106ed5efdef41c7d52127b34ee100629d580206e95458ac55a13480416653a10b041d904201062801c24dc9641904006ab14811a12e8eecf91eb819ae0af06ca90dd84281437520a0418aa652a10b041b7d0019bc078641cac06ea01bf4062f818585c183e071a13073bdbe9bd9a918f834b64fc0c8742805ea50f018a36ef071e5d001d81caa54183c0719916f863c073b5a881ba66f4062f01bb806fc9f8018be3b6a6542190402995141311b194a906c1073981ae906e9ca071f41c7b (cond (Nat.blt j 26) 0x5c9c467b56166e063b41ceb0dbd16b4182b060e41b7100a7411042a0193a0b200187353e066a4006ca0186006a99c901c640729819b2c2da91a041ab36bd46d06be81cf706e9c1db7070e41c73071edfddfcf0b6586810686c1a419ac0688019e40678802a440c100a9403041bf806fa01a018325a6081cf606ef915c000c7322045c3d962a041a018e506706dec50690709419801a10f006c801d24070c81c6c07906ce81d346fc6b6070f119986aa060803b4032e1d0152d5a15fc06cad2301cf9073c54d018b90638f0f6a4a817ee7ea0779002a508417c18019f706ddc1c21fea62190763a99681425101aee060cc182d073ac1b7b060061536420a0418a50a842c106006fb5d003a0b883b01b280c74308045c419f9852ba0b041b740c752080400e41750e10778c1b2e6f07f457667e06e919a41ba6065d0197606dd81b7847adb8f65b0442bd7bf0e9533624067a60ee98a81231f6e0e81001b3e060a19801becc7d963a0419ef14016f0be06bb81b286ea7ee4fd0bb67807398021cc841662065b4400c753404ad831cc820106ce41823067ac1be7002e85ac1b246e67ea56c674073898fc183e0b7065a81cfe6a006fa81bfc7b60e02b952a63a0ab06de019e0060e82d4cfd4cc2cc0067f42e41ced06206c8db941de006f9c1be9075bd789cdc906e8c1b770718418330ec47c6b2 0x71f6e128106dc8187c32e06dd11d06f8186406a57246e06dc01b81a24069981804070e0006d8c4cc1d67071d41caf0738419019ed585101dae076b01cb70729c1833060bde7429429819e932d068f41a21068c41b734731317c9841a651bd067ac1c37070ef0f698a81852ba1b041c6546b066067002075906240069cc1a7706000ba706043bc1d6206aa9ce802e1c081076901b77067ffb69942410f5001c6d06294021d0d810087431056941873075b5bbd1fd5b81bf312106c066001a6c1b906ce01b37128641d3c070e01ca47215ba06a98183a060e01d6e6ee1119ca06d9019340ea7a6066f13d019ee47006ea81a2c068e81a34062f1481bc42bddd93f19a02c036e5d201070ae5cae86c1064e11bd3ac1d28006d81835074e41c35081cb1061bd6a4f95e8c1a370e0006d41a6812406cd01d381c56fd06a881d6a6ea060d01836077b01c32070d01c664645f10b12fe7a2066e1690ea13b56a019ea067e10ec1ba600a6403042881bf7073fc2bc2b97895cd3980259050107e0064103042c17a01c0e981bc1b0193106b0709401b1069904801b2f074d1be41a7e07599b981830070c01de406cf9a819e17b401d90c01321073f5df568c2a93a179c1d27074841e0006cb81a64069886bc19b8070b81cac077a001d50dc106c801ab906acfb69d5241061901cfc6e2c2da71a041aa9)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1066902c81c2a6390638806402588481075901e6c4ce4802280629d8a5cc480c1c23075956f81967078dc1b78da94219041d74005d48981ab45418a5627063e4b9cad05c81961064fd4ac1d7f068941bf1063d45bcfb616e9928142e0c8543805c8c19e9070bffb65864106eeb23b6568176b236005c05b9bd41eac075e8cd8193a6e006ff0006aac8805bc1cbb063ac193d5c1e6e07aa48729061fcfa96b5884306eadb6bc06eb420729c1bfb5b66bf007fc5b8e072e818ea079b76e18ca41641bab062d4193b07984187d2e00699402a4854100a9213041e61feda6290441e3963da2b0441f3074d418bf19b947068e41d4006aac1aa406de05a08401ea26b3063901e67064d90d8d06e881bea076fd24c1ca050abffb68864106e96e1b68ac1b96da2b0418ad074c41cbb962da1b052903c7fb6842416bf643a10b04006a90242f560001a7d069f01b70160071c01d743802610c41062ef6610ca41064b06078f5c901b28079e3b650ca417696a8117ddc995f968c1b73074ac1a675ec06294182b474069a56f5ae43653a21b051f01bbe0629818ee57a007b04edbd4186b5a057906ddc0069d81b6a1eb13a075b88064a01b247660729a610c8641074ec1e2f062d41e38071ec1cb5072b41839060d42ac2b01a6300a621304196e06f881bba071b1cfa18ee8ac1843ba2b041ac02190c01 0x1077e01df6077d01df200963250419e9db65219048594c45e002e995812028c89d4b41c3f06cb93da2b0419260cb930804e07add6941836e548641067b03675006543704192f669061ec80758d2a8006c8c29019aa076d09a4186057e06789007e00a652307b69486416724ad64d2f2654da2b0594b686c1075b01f950e842c1001fa52d94e8187cb94a051f01ab8439520a04c163079006e81af907a066801daa23f060d818ec060c95d019b8168070c018f85214fe181d089dbe8183a079c01964159a818fa00a9547058f51e42e950201062981ab40054301041d3513947c075200076065f01da623b060c95c019b41646594a886c106f442076c41dad065f436394754a00628c1ab1141d3307347a1801b4074239060c15b89b94da2b046a91fa50f68ac1104f818fc6364720628250e842c1074bc1bd1dae4b686c1015a831d50a011c03655141062c482b22b11cad001ac0094325057bc0250c081469a654309044d4e8d592e57692c1062b1598ab4ab01930ecfdb8a04abb1fb656810018ff065bc1c6f076bc0235064596ac18b41a13ff636381cbcb8da94a045065bc196d539076b47f01c65feda61904884cae98681066f432cc8201063c0fc802307c1ceb062bcbc81a771c1e750678c19e171b819feda41905c1f7b84da2b06e1b692c15320cb8528041d750085421041970) (cond (Nat.blt j 30) 0x173d06af8006dfc1b7a079941d25066d4183406eec1ea3075cd2b018ad063ac1cf51c1bad7350778c1be55ea3ab07884182d06eddcf41de1077bc1b6b2c7a01bf96fc3018af7fe725feca54905cee5f294e81a97d53b043b25ca01074bd1c803f59541008d41b780f55e4078fc1cff066bce941dfb737076ec01d0c8c146623f6995241da6541904029950c11be3e8060ac1be1472061dd4801b614a0da64109057bc1ab26faa65d41b0725bb52c160006db08b43b41f60da65209041a2c6bc076e07a7550c864172eda9f54b049d8182406ab81aac73546b3e772ba9d643a05cb4ef13ec186f001b6b0e82284f60a52ad062901ebe7419ee077e0291ae8193a062809d579dda1c0043215041cf1073941ef55e555ca4ddc1ded06aa49c4d3179c44f24f16b6db96109050c9842c100890390aa418a05be334a543209041daf1bd0043103053f4025cc4c10d2aee4f686c12c2f81ae4002fcca5502814ac168b94da1b042ec00bc266feda519041d36e55064100eda4507fb69024106ca06c41ab8fed410906e7694e81b95d41b051fcca544281002cc7cc9e0186b07aa41cb15b1381cbd5a0061bd6b419f15f12911a1b96da1b0510750b006b17a5ad739520a040254808117c6700cb9208041d7b4a950c86414b92fe007b49f82b49c818ff23a72d061a418655a7061b419b3076f4036e59c1 0x41d76064a01db60630c2076f018b007d001be2101fbb06cc41fb607be81e0bbc1aa1060e41871073cc0162076901e2c0c1fba06cc01d78fedb869041d6d0738c9bc1ab5060dcb84aecaf018c0072bca801be416007cd9e07aa81941e6e07a075a81d3e078a01e260789019fa061e5e88361cca01061c4fbc1bff07ec81bfb079941ee7076c5e063324078063e418f7075ac1c25455b8b998f654ae82c106ce997ba22b0ba6d4d01bae0db9438050398f450db6438048283b654a01765fed96490401392b4fedb64907e990424100b964105d80013595db64a04196a641ba0b0596e9068173c0f5c96da4b04006ed01c7f270130079e81a81d3a077d019ea3e0078d8186206fb01df6381e3e061a41bf007ae01da23d4069077e3fb6e5a412f4063a54f9dc41d3b06cad42b629eac7f02072c41aa306ee4b2ac109188004b81bf406bc01aec295a65ee90e8197b543a07e90c4241fedb5490403e9914197db53a04a983b65ca01004989981bb0077c8907906ba0df836e5ca01001ba8071cc4901e6e074b81de8066f8183606f801dea0076326041e31060f01be307aac1d75dc962190466c1ca4fa6541905952e86c127b0db65380400fe23e077a89ddd84006e848f41b7c0799c1d27066dc183606ef41ea53ad0788d2b9cfc01d0c841075d018ae063b01cf6201bae73208b077a1273f7632a8)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x58a1388508c8c2a18bdec01ae407bc0000dcb61071f6d9681067b41e673e90029594ae86c17ab06afc1eeb00688b889101ca4079f05f01d2406fe818ee063068f09881aac06ad81cfa7202fd068b0036e580162111ca259368ac1101ebe1802bf17f072841d210600798c1e33066fc1cf75ff07cc018e12f41c1e2706aa41ab3962ba1b05c9402e59141964ba2b0650ae86c107ae40073a41cea06ff45e8ae81bf2063981e26581ff606095b5d6a1317f073c81a7e074f01f2b3c69018bc381e2e0788019ba63d5fa2670ed8738043b61c2010788819ea06ec0fdd4cffb648641ecbfa9b044ec8b03073d01d661a207ac1af6e1364ac1001bf71745a2637067994bc19ac0cb5438041beb062fc19fb068cee3659281b5d964a052ac182d1706b8c7edb5a041bb016e3b7b82da1b05cf2e0a81001bf0072f45b46069c7fb690a41075d81eb4201fe87f717116657a06f9018b8077e0d0a51651686b3078881df6066f88e41a3252773e079a04c2e0f68ac113013307a9432e0c2012201670084302041d39167068a45a0007af81beb06fb05a15d81be900dca83041eef076e41bbf062cccb01f77078bc1e2d078ac1a21063fcbd028018a0739665068941f7f0661630e2079d45841a6707280029084c1067901fbc76d26b078c819f006ee15980072d060076322041bb2076981ba6078a81e28 0x107a079c5edc75a01aa27b0c015084c1076d11069b003cd1e347606fec51a0079a41b55f81f2307bf41d2606f4fd061fdca9d72e0a81070881bf2b82d91b07fb6442410091bf7b1081d61334101e67001ae406bc01da676507ef81cfdfa94219041efb00606b881ff046f06fd06c81d7e7ae06bb9f76306006106207be802fb187146ec1ff1074ec186b0768c1da700a6215041e32064985e4e90dcd5d41d3c32f741e620053aa2e60043a92f50033a80689c008e9c18b0001c39070d01c38201e2d07db01d2f079f41a6f063b842b107b941abb073a01ab7072ec1834073b9e981a737a7068cc01d50901da65429041e7f068f41c255b3001f28070e81c311b22f2070d45078a80372a5c1071cc1f686a007206bb41aeb06bf41aef07be41eeb720062fc1b7f07294cdc1c6547c7b9da742190419380bf078901e7cfea651904395fd9785f94193f071854c148418e9001f241ae2ee06f070bc1c26373068063e81f36078801968541d30072c01c3835e801a2006a882801ebe181e7a08ca8c06ba81afa06bb01ef65e010485098007c8c6b4bb45501caf0709418f931dfc1aa107af419ff07f372070b819c1f35077fc196706e328fedb659058cc1af806ba96f836e5ce0197b654a04007bfcba46a50072ac1c21063d4877b069f41eb9071bc1a27070a818c1f31077ecb00dc967041d2a069) (cond (Nat.blt j 34) 0x1061e01ca9008542305efc8f00078d41aff0054210041e66001e3d7060f807bf4006b0a3c0207307006df970ba06484006807edd8642a429c1e6107fcc19bf06a850078fc1b7d301cd2e12dc1c01aa54b65fe4b9064fd2e81b3f4bb4bc7800be22f002f48ec02703e5002ef23699681002e509800b80659c043c3a6010ec8dc00b206ce403a8060bc00b0070dc00af536410a040264072f00263feda6490402610f6002a41db4002a01db500df81dba00df41dbb00df029d1f4037b0a6064dc023a076f002391f8008e089c0237231008d98b402355ab001fd6f0007c078e4007b078e80371072b48e40370f64321904036e5e600db4d9c007736c063c40074079ac007536a368008a489c0072ad8d800715e2001c1294006f7a3001ca3062b4006d561001b1fd0007294193a001c7f063c000728c192e001a018a000fb81867001c7b57300194192d00191ad00071d003fae941007dc03fb6541007d403fb64c1001c767e401c4a401b5a101a0638c0641872001d3e66d0152f1001d3c663001d3b32b5560a0e41efb0a1941af11401d50d4140187707599da02e1d0201064d401d50081076d01c300079d3401d3707bdc1aed07ff41af9081fa21be07cec1e3f1a4076cc1f6707bd41c31073dd8f9e9ddb81fe7074a06c81f250121e6401ef606be01aec07fe88e81f7d0eda658041931 (cond (Nat.blt j 35) 0x402ca20e1c634f068981aba079d8197e06de82b5ad0197dc85d64b042e83b214e01071b93f81e6000606be401c1aea0080b7008081b780080a80070a100606b00507e00407f00307ab800c2cc0081ff6003842fd80be0ae3c19f7079dc1bb506ecc2f02f41fe718e301b02841e18d419a006fc41af70600fb23f5ac16314ef07c98a1c1a22002fc2f4d067d41e7506ecc2e84301fc197e582f02b01bb107f941d81bef07707fb41841d42eca63306b0a9075a42dc2825075ac1975067858a81a2dc95ed4b058818ab6a548641002f02e8a067c81e7206ec02b42ec29818c28264c1e740668c19b006cb81d7c06cb01da007ea81d72079893ad8c53b0180184197207fab6a504241065cc1c61002901d640a20b6067f81d76ebfca8a06dfaa56815f7002dc2d45067b41e6d06eac2cc262b06bace0b40a406ea41fbd11906d0620630a1075842bc1ffd0a907bd57d98802981ae75fa068957ec19b95fc002d82d04067b01e6c06ea82803062068a8184287c0b2063c019e80649419f8cbfea8a0400b40b20819ea079a81ba80b007e6c1ab006a898a58a00282cc2c41f2907c0780ac06e9c1bb107c8428b1070841e65079a41bf306fdcbc41ef50657419cf26b241d81dcc76006adc9881f2307c9cccc29c7064e44263128fe96219056d81d0021484c1069bc4b53884b80071f0b98019080c1 0x10020de067b400c1801af300306dd800c60020b001f79b0ef06eac0299054107a981ea407d881a360b27e007e0e40b107b964ba1b041f710157530f807db06067b42f02e421c3a44071f81a344f90a2842c407120bb0f707dac5067b040c1a334f800fda91043c806137bb2c1f072b30116570b807a0b76be07b881a3036d7ba0750be07306bf80418282f8407b8430e70790b47e1a95f64b045b4059551120707ce41fc2d41cc1ba1281e7b06894039329540719ed8387236a5681071d4ab4807600ec984041a220b2fec9619041e770c9643804034287406b))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v565 : CC8.value h 565 = h 2 3 5 := CC8.value_turn h 2 3 5
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565]
      cases h 2 3 5 <;> decide
    · revert c9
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,false),(873,false)],[(565,false)],[(1385,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f42cc84201004ec24c84201004e420c84201004dc1cc84201004d418c84201004cc10c84201004d003fb7101004b803f72c41004b003b72c4100500edba504012b12800dcba504012912600dcba304012400dcb8704012200dcb8504020036a608100600ca9820401002ea61010000000fc100ba9820400f700dcb770400f500dcb630400ac00fa9650400aa00ea9650400a800da9650400a600da96304006a00ba7650401002e1d94100000003c15c0261d9410039c032e94c101f00fa9550407403aa554101b00da9550406402ea544100900d98510401d500a9851040180361d44100400b875104000000af04000007c1009875504038036995410028003659541001f802e59541001f002e594c1001e802e59441001e1d00a9655040084001d5a00a96530407c029d948101d07100976520406c1bc025d940101200a96470404002a59141001a4025951410019c025950c101100765460403c01d9510100d00765340402c01d94c8100000027c100a962504068025949c10040076526040000002f0401d9490100c00d5325040280294c8c10080095325040180150c9c1004005432204000000cf040150c80101500cba1304010025944c100000037c10096503040300288408100a00a2100040200148408100600521000401000c840810000001fc1000006f040000005f04000013c1 0x1008f7f54c8641008efb54c8641008e7e94c8641008dfa94c8641008d7694c8641008cc78ea54c8641008c46ce614c8641004f7fb6e82410098c98372e94241006fbb6994241008c3b6594241008f48eb72e90241006d7ea550241008a87bea5950241007b76a58c241008d72e94c241006b7ea54c241006afaa54c241008bc8b372e88241007f878ea5948241007d7f94c8241007cc68ea54c82410089c89372e84241003ef72944241005f7ea544241005efaa544241005e76a544241007b86cea5944241006c6a5904241005cea54c4241007e03fb72201007d83b726201003e03faa6201003d83f6a6201003d03b6a6201003c83b2a6201003c03aea6201007a83fb71e01007a03b721e01007983fb71201007903b721201003982ea61201007803fb70e01006f83b720e01003802ea60e01006e83b71ce01005d031d94e01005c82dd94e01005c01d950e01002d82ea60a01005b01d950a01005a81d94c601005a01d950201005981d94c201005901d948201005881d944201006842e884201005fc2e484201005f432084201005ec2e084201005e431c84201005dc2dc84201005d421c84201005cc1d884201005c421484201005bc1d484201005b419484201005ac31084201005a42d0842010059c2508420100594210842010058c1d0842010058415084201004fc30c84201) (cond (Nat.blt j 3) 0x400c6b800c6d4008a800370335275dca96590401c6cc0186f00147840107a800c9ec0089f0036832d377cba965904026dfedba49040373370dcba54904036edcb954904036cdcb65490402eafea65490402e8eda654904033aed96549040338db965490403362fbfa965490403342f9ea965490403322f7da965490402f5fa964390402f3ea964390402f1da9643904060cdb72dd8a41009bf6e1d8a4100ccb72e54a4100a836e1d4a4100c8bb6594a4100c8372594a4100bfb6e594a4100bf0b87ea594a4100be8affaa594a4100be0af76a594a4100bd8aeea5950a4100716d00616e0051750041780032b00022b100b9cbb8acea594ca41009a661d0ca4100abea590ca41009c6a550ca41009866150ca41007affb6e864100bc4bbb72e9464100bb372e54641009abfa994641009a3f69946410099bb699464100ae3b659464100adb7259464100ad36e59464100ac89dfea59464100ac09d7aa59464100ab89cf6a59464100aecae372e9064100aa89bea595064100adcad372e8c641009afea58c641009a76a58c6410099ea590c64100abcab372e8864100aab72e4864100987ea588641008ffaa588641008f76a588641007ffea548641007f7aa548641007ef6a548641009c08d6a5948641008cea5908641007d6a55086410079e61cc8641008b6a58c8641008fff94c8641 0x10128a597686c1011e54cb686c1012b52ab2eb546c100fe21d6e86c1011ea596e86c10069e54ee86c1011bd4cae86c1010e6592946c1010de58e946c1010d658a946c100fde54a946c1011b10c6596906c1010be58a906c100fc654a906c1010fd4ca906c1011910a65968c6c10109e58a8c6c101181096596886c10108e58e886c100ee61ce546c1003ba10e546c100ed61ca546c100df218a546c1003a210a546c10039e0ca546c100dda18e506c100eae1ca506c1003860ca506c1003820a5cc681002fa0a58c68100fc90dd9468100fc109d9468100fb8c9d94681004c0ea654e902c100e9e546902c1004b0e9654e882c100fe8efe596842c1004a0e8654e842c100498dae14e842c100df654a842c100fad4ca842c100de6546842c100fecece5a884281002860ca442c100d9e1e50c28100d961e50828100d8e1e4c828100fc4d861e48428100fbc3c94e48428100fb50e48428100fac3b94e08428100ea0c9d9428100e98c5d9428100ec4c950428100f8d0d4842810038bfb6dda4100ae7fb6e964100efffb2e964100d83b6e5d64100cf8ee372e5d64100c9bb6e1d64100c90ed372e1d64100ccbfb6996410022e600cbcec8ebf72e9964100e87fb65964100dfffae5964100df7b6e5964100dece9f72e5964100de4cfbfaa5964100ddccf3f6a5964100dd4cebb6a59641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015fea5bd52c1015f6a5b952c10178b2e7692c1017832db692c1016fb2d7692c1016c2597692c1016eb2df652c1008eb25f652c1016e56db2eb552c1016d32e7552c1016cb2e3552c1016c32df552c10159ea5b552c1016b32f6d9281008be1f2a52810138e1dae92c1013da1d6e92c1015e2596e92c1008be1eea5281007ca5ee99281007c21ee99281015c14d6596a52c1015f55eb2eb54ec1015e32e754ec1015db2df54ec1014b6a5b54ec1007ea61354ec1009dee3594e81009d71f594e81007e5d2ea4e81006f25ee98e81006ea1ee98e81006e252e98e81006da12e98e81006d1d2e98e810099e12d94e81013de59294ec1012b61d254ec1011d219254ec1012a61e590e810129e1e550e81008edd2194e81014cb2e768ac1006cb25368ac1014bb2e754ac1014b32d354ac1014ab2cf54ac1006c660f54ac1011861dae8ac1011d21d6e8ac1013da596e8ac1010ee1dae4ac1011ba1d6e4ac1013a614ee4ac1005b21ee98a81005aa12e98a81005a20ee98a81012b658e90ac1012fd1be54e90ac1011861d258ac1010fe1ce58ac1005d210e58ac1010ee1d254ac1010e61ce54ac1005ba10e54ac1010d61ce50ac100ff218e50ac1005a60e5d0a81010be1e590a81005960e590a810058a125cca81010a61e58ca81004fa1258ca81010961e50ca81004ea1250ca81011c10dd94a81 0x100ddd6f43fb2de010fecb8804ed4cddb5794313e73ad36a46756953b00feda4043fb6a2016a34ed4f90e9148856cd1eea1f54ec11720ba87280402dcc9012a257000dbc2e1cca010ba873804ad56c48cfb550ca410b8743806a1f552c101b87b2ff6ac101aff2ffb6a8101aeb72fea6c101783b7ea6281016fbb3ea6281016f36faa6281016eb2faa6281016e1ac32f6a628101abb2f6a5e8100eb7b1ff5ac1018bb25fb5ac100eab6dfa9ac10178721fa9ac1016fee1fa9ac100e8f1fb6da81016ee1fb6da81016e61fb2da81016de1fb69a8100def1fb65a81016ce1fb65a8100ddf1fb61a8100dd99d32df69ac1017d8bd325f69ac1017d2e5f69ac1016a721f69ac10169ee1f69ac100db19ab2df65ac10168f21f65ac101686e1f65ac100d971f6e5a81015f61f6e5a8100d871f6e1a81015e61f2e5a81014df6ebf96c1016ab21ff96c1016e369bf96c1018ab65bf96c100adfb2bf56c1016cba9bf56c1018917a6a5bf56c10188b65be96c101881796a5be96c1018b72ebb56c1015e321fb56c10169b69bb56c101690a9f29bb56c1017db25bb56c1017d16e6a5bb56c1015fb69ba96c1017c365ba96c1017eb2e7696c1015a321f696c10159ae1f696c1017d32db696c1017989d325b696c101792e5b696c1014fb21f656c1014f2e1f656c1016f968ea5b596c1014e21f2e5681) (cond (Nat.blt j 7) 0x1547432a05cac0481a03fb6da01b64da3b0759394ec10cb6428072ffb5a81011dd48c014c84414f87326222f8932a51b0650a946c1b7d962a04dfedf650a8153442ad94e53b0578caeff9508641432650b0765b952c1234011b8ef0cf57a43fb6e2015c2b8fa59a9b0ba57c0fedb78055d569c3f45cc1b6e1f54ec152a420130eda530907b69442410c8732804021cc9015b44f25f007100e54350769b94ec15419369b952c10ba6438041c01a65d294ec132d24036e5c411f400ed97504a8f5d394ec15f80cb842804caee1354ec1b8d742a04210c42015be3723220160b9742804a326c4d972a057ac03bf0687cdf0a5640a206b00feda6043f2e0a012de3b13fe0e6632597811b04d3b69886410f90fed988056bbfa9442412392355f75bb3214bd972a51b04dd97e53b06e365ca8100ed8ded63733a453746f4253eb12b6e957f5b94a554dde1ee58a810be00fcb84043f2e0e010fcb848043f21ca0183b962a0612e58a815ec5e02f64b62f4ed54219042e5cca01c87d53b042e9d0a01c87d54b0421cc8201114c2e36a5e810e5a97e53b053d0037a16d0feda78049a74d53b04908743280403a23a13f15ab47743b5754f93b75670f70fcb98804dbc3f2e1e0106537435122d5bf4a700d543504d1661620ba8748042e590e01228432651b056bc2e10ca012b0a84d53b042ea10a01 0x16f14a21736354f34ef1b723722d1276b56b153d4bb1eb0650f36a1673fe5432904cf0ca02f432e10e016ad3290f46bdb3d972a04fc365f952c133f0129802614c410cb853805b99ba970620633383342e04027886b05264ee078017b7d954a0432dcc2010095435059a17893d9ce1502816b7b85d94b04401711994afd3cc036551416b4ed942190404f80065435050bde881d90c201013c93cc2982f04cd1b9bbc3804fc29d6a465f537752b0053101046a06914555e0ac8b0cb7438041d0c42012019c1a14f95e01bc1a50c9442c163b2b553506b42706d016902842dc4b91a5ba82ec4e82899a0ef080cb832804021cc8813aa00b873505d00cb87406df654e810cb73280404e566157d07007a0b01274626e30b413307b06ab8da93a06e3654e8100ed953057ed952190555710750feb8780432e1c2010cb87280432e1ce010cb87480402e1cd812ef27d359dcde41fcc00fe9550403fa954100eda5106e3a94e81b8ea54a046e0e77736243fa8c864153916950c864156593a8ec1672ffa5a816805ff2795793d04404b206606507b0f242d00b743406df6a52816ac07ded9510904d9d8d403b6554153c538581941f2df694e81b7da54a0403694d811ab335b7d963a06df65928153152b076320806df590a81246a543209057c89b15b3657a92c1005410007fa90424101da41d90ca01))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1537edb9549048d1a138036e7952c112f87b943a048c44d4052357a4e230d4ef7661255fc060d9c9867340084324045d212e54e815f0009621504fe5455a94025944411666f2013f95d5d844817dc1831060f95c418240f72101bb6590e4100964330402590dc12285fc12c00763200404f973c4b80fdb848043f6e62014b24e37623802e590811740fdb6480455a6edb651907236592813280c843280405694e543843612213126ec8da97a043fc49c0060bd589fd43a1cc92ee1ee54e81edb9519076e7a96c1db9ed5b0418305f65f243032216087b964a04321d0a0101581ccd2f06b59bc3f6e1e010a00a10a20a31a876b5a062e5364fc6ba3206f06ac63e5bc3f83743726e47266fa00c732404031d09013fc3fac7da93a041c43fc9db8e53b076e3952c146562f287fc2eb1f6992814fcea6421904ddc05360fedb38042e83ac3a84805dd2c9ccd99468c49070e05ed0656637737625774f32335b35e96b14256a35e56350e93f506e07707807907a06b0703ef2f7369072b8da53a04299af1bc3aa4c86410ec0a63f10bd0e043f0f71f943db8da64a07a99082413714f526b0b2e5432090405315305334ac17d060a9bedbdc1d8c42012819c1c81ccf368534009653007b654c2417bb658c641402954d59e549dba56bd7738642a06d97652c1b86d94b0432d94e0100cb8640406e76eb 0x14ee3e063200c8744049dc2d43fae12010a50018b77a71f50604a3b65ea4b05980983ba42a0405f9060b5fb1ce9ba116b05284f24ee4247267e47b84dbc9ba8fe0fd9ea1e919ea18ae86c1465c3d652a070f618a8106d874ba2b041bdec17fbb6908641fea421905d82197692c1d65ea4b0432194a01c8fed6a0405760619d7b57bd7b97c43fae62010b700edb9705bd5c8c1f82b41820302fc02a54cc100a953505ae76e54c2410bd6a06f04f84be4ba00a963105bd4bddecdebc2ebb6e486416b86aafea631907fa94c2413e4873b92b048e5dcd17c3f6dd20166449d0ee8ac14994dc517ac972f015a57914a0a7f507353506755ea1e99e906ebb6e4ca4100b95300571dce818b76b2edb520904187942b83b652a061ced4ac176763346343ded9621905ba18809c06a92201e0b54c0e135ca2196e92c10158418355bc35df9e814803f6e0e017ec06a06294029944c15f84685f00735e66e462826c07283b952a060ee94a815e83ae0fc8738048a5d8cf635fea521905ced94a8172bdb6ea5b052bb23f6da816a90c8653806196e86c1014d56b137c4dc010c84c162d3f92818795ed4315e50686b95f126100b9532041996f8c88321d0e010fdb538045887f8c9d5068187b954a043f6dce01edb5419058a9ced50a81013c53dd1c86c05846bc1827a943219045e54321905bb802595041) (cond (Nat.blt j 11) 0x46a93fc31cc42010c7320805ce1506815b0387d805ff677063bd9e402ea49817f2061a17c4b8801d8c8814a96fb4ad00a95230402a54941009521704183c00a942104029485c167429fa9ac1aa1df0ae0cb218ee4ac1eb865190402194c01205b9bb447b9667060a5ce150a81079b85ea4b0401755a46700c74308071f65928100193e7657397732af738652a048d0c8ae1ba96c100183400fecb50403fb208100fedb5041cc03f6e5417a05b36818fa7ea2019ce76c6a05fc6b67ac2330c8720804652d007320704182806089ff12a88db0f658a810b30074302059322fe5430904f001b07c8f0f42c06384c18f37e376177377900edb95055e8182a5b32e636633c0f032c2fa66e5ec22412b7b27a443a1ef7e02270c2d5499b99b889847cc7f88da5d298ec123c0018207f44a2131c3d972a042e5d0e01132003f1698d063b5ef4195ceda33b6e542410ededb9529042c83b76e7f96c1063f818fc062e5ea9df07f92c054645644fe00c873404320c82017f822647a1292c292e1f952c1016cc3d55fdf0607347667f21e40a96b687b963a0439365b94ec17bcc4d962a0400838831e001be5a9c18fe7b57a13ff4b7677016b58a06579060e596818e07b67b047207c07f12b77266c5b80054210049f43fae0e010dfa07f084aac8feb6a0599c1d01a4007f07a4a637866601fac01d0c881 0x44b0ed4eb48941833153dfe950ca411e10fc8438049db236952812ef27b2f0062a82bd3e08984c0adc5f0186c2b301b899e41970060f419332351b60f50a43a9066e9ed4197d061b44a0f8dfadfe5ff58f818ad2635b177576d5a116e0fc83280402e59101c8da53a042e50ca0127626d08298ac85f45dc18672e42ae27d2a500ca8032e1c811fe22000fc874055d13a11f03f1d0e01060fc1875105266001e83b01edfc028c18ac6353260771f91fa1fb1fc1fd5e60f306406281dc11e86061d18060d05064a8ee99c0e808b1db0182a76426957226b060f91f85f05f4b9b1f694e81c7da94a054809bc99898f1f650a81001fdfb14060c001d0c981061bc187b76b62830b84b8026713ed060844d00064b0182e06299f80bf0dc03177060e15b0600a9513041bca8406b2060b01878768007632604183b171f654e81205c86d418347fc728651a07ae195241007fd5941831c7d962a054c94b07e898c7df1f69528101aa1f801971308a5cbb1f65528106246b1fb66b6f746772b0c8642805581ed06e40294c4c10b8060affa8c4241c7d642a07593a8ec101a8818755fe2ef061a5cec69003b6e1c17a46e26ba1b12ea1b333e00eb8630403b619c110192d7ec0c6c888031d0ca016ed60067e061907dc67260c067d6bd7a95210618db8c342bc7d963a042adc907e87d56d0067a6bb7a777d)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x569cae03ac072806199fb1af0a8c3a96b1da8a905b04d45dc4dc06a772724182d2c4b0183f0d3943fcf299f0db4183b3e1061943b819f15a91e07691bf17e47b2bd22a126061c5dac5ac4901d50420117506388a884d44b44cc07230fd0ec17956f063b45067bc182573b1be1bd2bb0af7abc4d963a04310c8201635327510a057d95d1fe006a10f917556b063a46f819b9062a4900fedb10430e7671061e17a97b018b02b60f41b81ba0ef2ec7a857e0f50f6019fdbf03dc19b70629c1825060dc183d1c03fae9410e563e063b99dc182a3aa42a1b47326b03fa3f23e02e81ef061d818684fe2ea06290bac39d7a85e5ea9e98c94adcb88be8398c8401403b6e4c116628b626feb92190420101340679018be1b37ae1b2003802dc4a4182d7ff06395e1053b30c19e372f1b23ab1631c8623130088d84cc6c41e9fb400a00a90744be01bd82d4182b1270638dc00fcb870403f6e0c13af7fb00fdc81042ed8d199418e4061b019e97e4066b0187c30e984f972e90fc8708043f21d2010fc7538057ef1f6e16811274ee0fd853804522c06c06d07700ed855041b418b20fc732805de5e85c4ab23d4575a30a406294186f76d06006776156b7f760a889a89841a31f68ca81234002c84961d2e4ac1062b818a277e1651a1001861066f9ee419a1061c419bc0f90a87ef0609d988ccc193767d 0x418e8069941860068a018f8073060d1c91b2eb062063c8029440c1c7d652a0438418645f21742ea0fd8628045e803b6194101badbc5da1dac1cc1c0193b6e43b50602a96750710f406e6e03b100db872043fb61e012aa2a9061f508c186f1306ba068cc18695eb77f2222767ab25ff5fb549c3a89e04279062cc2e550e017ac67e2e41ac2e20d8653804300398b8c3f5ec807622720b40ea089a09d42ec39407641418ae36d7a867a06198b81ce190681d86ea4b040761777064a41925763573577106c03e9efc3d801950c01062a8da5ce018fa2687e0c86d94b048c801ae865ba2b041833062cd8dc0061e85062d01a31060b019f40639040648018f856e0f5636fe95209041831d86e95b0458058806b9062c41a2e060a419f106384186d00feb950403fb644169ac1fad88d3d428418ef2cd84d80a25d8cbb0c8c52a0062842062e47dc7e02982a405f60a6feb941906196e52c1021ae952810a60d86438047cb61ba96c1062c82800066941ed6b579428818b101b88fc8af4187c2bb01f841861067c82b55cc289ebc1d028d0acfc49f4be5ed578cad8ae418af075001832061903cce404c484ea1831a75f8007432404b8418e31e201aa8406288c060c0e12f0618864e867b1e61220678818b248d67f370060f8f9018682c3c41a21063988e44c43061d08b46847903e4bdbf950c641) (cond (Nat.blt j 15) 0x174db53a04006184ba52a052ffb694864101cc1300dcb9104197c061a032e54e010689ffb6d9641064a8186a951ba0b05eec1aa4952ba1b041a757a8068eccb99f01a736ea6ec06681be01aa5062801a68064e1ca4fe819e8066dc1822060f836e58a0100a54350592e94e8196ba53a053e8787ba53a061ee952813603ad43674ba53a0418e344032e100167284ba53a04193d22b00196e0e82e52e7062f17a16db236d9281fa6321904193c23863e53a36401e81bf819736fc3ed6f416a35badaf7fb6e5641edbfa9b05bb9ef4186b77300dc9630418f8064b8187a7f80c388b80b8418b65b253e5b006590193863a36022508bf48d1cf88cc0737063a5eecea443a84b301deddc01a3606499fc1cd818f00618018e8061a1ee88d87d445e81f242a062fa0f258a81064fce9fd50c86413a54b000196337e66774b953a04cc036dd0a01425663062cc192f84c962a0406f777407f07a6ec3bd13e07c0600616e80659dbc0f8418ab061f50c41b02e4ad8adcae0e3cd063bdc069b02902e81867068bc18ff2018e10819e54751ba43b2682e73635a15a30b8064bc193b06a7ff3a03233a15bd0018ee069ac1866068b818fe0a306832b20186c17c0fc8628049c86da5b049738651a044b14e5d2194a810e20fc73180419350b5064a418f30b71280e5068b9fc4ae8ae43acbb83b006f0 0x101d8019f477d46e3640ed8738041ea1f6d528113b06801df1ffc182173d7a9060ac18b906bd818f106ae419a906bd01fc1b81cd2f41873064dd18d22702c1c836e54e010db9548061b6e5681063c818240628003b619010ed863804dcc19660054202043b594e0163265db94a0650ae82c101fdddc81d477fb0644b3064b480c86438049952b0193a00c8732041aea063941aad065f419e576e43f0db95280589819019b86ac0cb8628048dc388193d33c01db5ff0196a06b941c1f06adc19ba7ea062981a7d0603700635b2790d044aa0db9648052b500649d887236e5a81066a059c187001da9b43106d7019b70628dd0698de0659c18a77dfe41ae206006ad1f9c1a7a36d66772b066fdda10e43084c4cb8cc0192562b5ff0669daa4b3af1c1aca8c1a4a061f5501da41ab37e6069e4db1fe019b6666964b53b04196506b8818bd06a941975962ba1b05842e06a6418a0681a606c18a4701abf75ca019bc257f018c19a4feda54907e95086416a44f2403b610a010c96428061f25928184db53a0590ae86c1063ec9e41840066b0187a410983b614e010689dabdbfc19b372b73c42d3e60ed87480456ac065e0998361c37800cb842051b418fb01ef5fa98e019b0728374061b93a0606987db53a0418f937546b01fa18d819ae7264646fa0cb7428055061afb5fe96c1edbfa5b043b5d0a01)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x57925ee94e8146a6a70d9732805cb819fc4264247300e0425429c8d742a05de419e372900388d065e13e819bc06ce4193406bf019ec079068d1ef52b819a2065a81a3e42f14606bbcf881a2c6bc07873006ad1ae8197c3fa1158818f40ba3a33a56aa62294ba53a0478f1f6e5281007e08dc78419f15ff72b2fe0019b87f45b61b32224f20648018a20678819fc7306e86f672c37f3f60b6001a2f066dc1b34064bc1af70679c806595aa5ee12a59b4ce47004321705ca02f019724f4068e10a4197c066b019a864df832fb3f40b572aea543190419f953b1ff01e9dc985065882e81a2c7b5065a13a14fb236e5e814fdeda542904f9cb3f46743f5067f11900067c419ef66363b2ad4234e501ecc19b006cb4192806bc019e006cac2d82941a287b14a27a0063c018627e07740676a2148c819f0067b80195054106684183d0cb95480429d9a8181998cc01acaa81fd38837210e01001a2477c4bc066b01b290649018d9f8325d0e0176f7bb060f418eb06bac19bb06c982c5306a941aa35a90680a20a306684197d068e1bb550ae86c134c008742604a9419b74bd065c4a365ee952810db972805ca5906811419f04380cb64380432590e0164ba51a054ccf8007a347400cb832042b49c94c41d0078dc54c019ea0ac0019f77a0471367763101f91a45813d40632067a90c0dbd7a25ae95281 0x4182c4419ec6f200da51204036e95c1edb5109043f4cb94f41a6f7f8069e41a11a9df4036544813ef06dcc196e06cd81a266fc0669019b2066f13a1ba1ab12dcddcde178819802e9050176718029040c15280624780874108050d65d2d46c14356b44a4068f007fe06bc9f903dc18819ad52f069a5fc81a73464065fc19b7067c41b6e065a41b3106884ca138c1a670ae4418a50608d5a54dc80678c76e36a74b23723735bd06176309495f4334345f34a36b3068ec0067c01b6d065a1b88bb03068f01a3a068d1a908e8ee109d7d1ad990a946c10019ee06dac196606cb819fe7624a0432a51b050ad8de1ee90e814233b31660018707f806bb0b7fd00a65430419bc06bf4192c00a6503043bcc814bc1a3f561064e4187d6819a552706b85b9c19e906d98196106ca419f90a606985fa81a6b43c066a52ec1a393ef73d063f418f962d4782109d1266198bc7c500988d894ec1adc0061f0192a190a5ac8cd40321c901643a51b0419ec37d734631a50b0407384223ad3295fe736632a51b041a216af001a32736068e9f8c1a644d0d419700e84b44f64119908d1b57e9cc9aa85068810a90a1cd18810a50b4677e067a1cb800619839d2065f53fc19e106cf8193906c8419f107e068e5f881a63434065bc19a74b3065d4a06bd0b3e7068c5cd461ab4f556b3c192552beda643904ff018f0) (cond (Nat.blt j 19) 0x106ac0183952a3819f64432e18e0177d0ef06d8836e58e013419be06590ce90d436e50e013ed941ba0b041a267f2064800060d818bb404e44a018f300cb96604ec0db08067c052c036e1801063d5cb55bc19ed4fb0bd0e006aa4183252306ba8fe480e9062f419fd6eb73c942a044a4f841a22062c03801a72942ba1b04006cbc414b738063e1d9019242fd0638819b613406a98182f52006ac019ac0638019ea4a156c063b1ab98b01a2c72006881ec0ca8f988ddba0fd8321cc20112c278543a10b040060b81aa3060b019bf2018e513112053f56f066e5c9c18bd001aa2060ad3f01a7a065981b77062a81b3d4306720cb864804606aac19e70818bb0d1f018e70018b0144b9c90c80384bfc006ca01b740629c1b3a42d069dc196311ce418f52f6062ec4b41a7f060a13e419a5062e5e8c19e70678d596592e8ec126522e66c3ef091908bc491ea80062ac1a752377bf064cc6ac6a80060c418a906a801b2512a33b069f018254f606a981a2406e84197c06d901a340750679019e0477501b7406689bf00294404113d7a97a177f38b00a530505ca093fb2c183456831906cd419f4201a72428776064d8193266662a4b106106a00ba314050fc9f8028c40c100ca31105ce5c00c731205990031d0d013b40645a50ed46c16366ea3e3001828069dc1afc7ee2c19fb065e44d402e94501 0x41afa087310805d5f3661db96219076950ca416450673ffb54864106722e5354ac17710098421041ae61227fc0bc06ae1db1ab0a38f1510018ae00eda55058881a3e0629d5b03fb262014589c6cc0062cd906906b5ea1c187b63832606af1c00da5130694b546c128d973a51b04dd0b383b6e0e01314a159818a10018ae50191794036e58c1061d56061997e1afed510906e5f552c10cb97380432e5c601973d51b04025c8441c8ed97a06e4b546c10fec838060f2e4a8100860c999e61f29528117306ad019f45ec0a639ce8f0018a0063e4606fb019e900cb984050e9bb81aa2006321704bc5d8c1be81250650ec873804db001d8c081320101aaf01300fedb404ef00063c418793d9c03b2e62010054307041bb31832e58e015fbda542190459c18fc5e007afed540905cb6e5b552c10019b3064d5da419fb531063e4b0fec7380458e58f68ac122456bed9fa5b04006d884181bb3330064a41923063dee57686c1063d019f65325a4063f10a1433c57613f2ab47957fb684241003061ac3b6e6201001ab4060f54b858997724819fa4cf738555e86067e3fb6886410c1aa906a9dbec26ad068b49063a43940060f418e206ac8183b52c4019f835310206aa1be9716012f063e893b83742818fe736578067d94903983a418ba0ea069f0c0018e1062fc4fd631cd55dc19f5065e40194c581)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x107a156ac25d0ca017230a213a0cb972805ca50c681002fc2bd698025d0c4100b973404325cca0162bc9eda7a0418e80018e90ba0aa57a1f65a25a11f700b9746047898a32fb69e8106394066ccb7ed5b047c86fd5f87cc00b50a5065dee5354ec1137fed5309059a000b2065cc288193942173306a9452ef1000a10b10718019b60608019b0066901aa40cb964807fb68c6413feb94da3b040065c819700ad47c06ff4bf0306ce93c0183e067e002590d41066acabc0065b42ac1ec18ed07f065d94610067b96070a1ee9e881af80a8060f01b2e1dad99c028bf550ca416c1832e7b56c1b9ca54a041a7b6330678df0fecb3805992cf258a81001967063bc294197048e29077c067a1ed0288183606cb01ae2070881af2079078071352a83807f0029501417e7b9da54a0440c2638606fcef000720a2079501e957a506bec3c40063ac1c428432e58a017818b206c073060c41b2706af419e306ff41aedb9da64a05b8018ac3b8069c94062ede4568298b546c145d9c1af713b060b4195df418daf65cf54ac1780062f01aef46a061e4192f065943250c20100c96440400638c1e419419641b6e50ca41070b81a2b121cee8ac176e47adb9521904183f061cc0064dc1938062fc1941d418bd070ac1a280610680658002e55101b9d954a04b8819d1e0cc1cb01ae67a206b801c01ab0060901c2f 0x418a55704750a6577964da3b05ee1ed03b61920116706a9418f300dc867076e7e96c106baf19368ec13fa158e03b21d2010608c1bab069cd5dc3b190a01574ecfdb6a040670303fb1d201c8ed96a05d3218a8136406e941a6d001971067a049c1969573069a81ca406dd01aa023a0b20f306a893ac1c326bc070a01a2c0658c1a62738069f8036950c106d8c18b76270a70096432076e5442410bb23e5f36e10d5fd881aec1b83fb21201062c89c41b7e0019640b96bf23d87c963a0549c3fb21e017f5c8ed54a041b7c478061f96908f800658019680fe07206e9d7d543219054ac99dca01ec3c020b306bc01a22064e5cb97b17f86dc2d1ae80066fc1966070e8192c0fc0ec064f819677270ef06e950cccbc1b694d0a0183f16d06ce57ac1f42ed5f03d2e53546c1432d51b045a5e85fec3a1cca015bb06d9085ee7690e81b9d643a07b6bd52c1ed6f54b041ae8638064c475f61ad0ac0ba9728058a6a5f50ec16000e2009632004ca59068116ba64d51b043b698e01329410a07fb694241641a50b0400ba0a3feda519042a01abc06c9819ee0019ad064c818f7066a82e0192a0e800b984605b06dc01a6200854350402e1510106fc01a3e4ad0724b4070d42e54a1506c8942e8063f5ad02e02c41a3c1fd45fc9fc00250c88106cfc1b2f4e80cb93280418725a33510ba0a207c2818e6) (cond (Nat.blt j 23) 0x47aee3b652817eab8da94a055c139c19aa0668b23ae528166e06e005b01ae527f4ad432951b041cb30680bc06ea01a6a0019b4181b4d13606fdc1bf3101b3d00eda54041a24da94329041fc1bbb061dc1cae062b5284183f7a956d0019b1068a44dc59c1bf4068c87dc1bf00748c4ec313e06a284cc2067f1cd84fc1bba061d81fc18c3c94ed2806fc183e7a856c001a2b068a44d85981bf3068c47d93074893e81bed06fbc1bf1069254d41cb613b0b7062ec1cae068bc5a54d8310183d131001a2a066bc1a28135165068204c47534072d46074841bf206fc01bee06fb13e41a301f548413a6e60b6069d018ba072b41a2e06ce05a14d6e5768ac1943a10b04183a12e0058819f7731072fc1bb5061c43e01baf0ed53606cd43c81839da94319043d95991e9df800689419aa0688458019a26ff06cbc18c3b2e52016f40cb94380432e50a0112952c072b56a41ab806ad81aa0521270072e81c68071d81baacb6ed5b04806cbc1c3d070b01a61065e01a77581ab306de418ed63d0bd00964270589df273603c89d5706aa9be03258ca016e7da632190402990d41081bb506ecc18272a653e589cdbbd6cc06ec0639818b60a15bc33e276612c323a9928100197f067d819f812513506ab89a0036e54c1070e4cb15a96801a77072c41ba10bf1200ea7231296b50a50b5069fc1b2f071f01a6b 0x1174071cc2e9d0e0100a974705fadcb54c5ad419e8067c819e117b0ecb838045f1ad80067f81a761a41b40b70761a00780770701226ceedcd5eae1f2e528147017106ac9e881c26067941bf00ea16513e1721c1d6f071801c3c070e818e2943d52b0418a9009743004025d0c810874308040365d14113d066845cc5985d019b1176175006b5cb9df003694cc16c1aab0616743c80709c193b429631a05c00974220421d082017b000cb97604ac418257fb2e55f506c9c398886e4f546c1429310a040067bc5d469469dc981aa4064d858c19b7505c4eb13b818aa062bae5f54ec11ff632d51b0432e5d2017fd974d63b0402a5d1412a50edb848045919881f419bb6a0005b85f802a50d41a94d53b057a97a41b6f06fdc2e819a906296e7698e811f6001a3f067901a3c068ec1a3d17a16a583a01f5d785995a41cea06dd515e606bcc1abd12c2ad073dc806706f9cf5bd7ff1af1c616f00cb964043a81ae4964d53b05fe419fb5b406bac03694c41064e19f81a05cc1b3206646206706d0696a006a061b01bf406af17801aed9354ec106b001a371651750e3069d1d9040ac1ef5e3061a81bf20019be068d81a351741641765c906bb4a9d78049ae5754ac10e15c4fd5072ec1cb90e4131069c9d8ae5b54ec1066901baf0a906f1311ec0619decc1bef5760edb8780418f0942d51b0418775f5))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1071d802548541063e5bfc1d7f071bc1b3d068b41caf064c5c841a3e0df85cbc1ca500ec98405ef85f05ec1a5ca9c85ec05e0006b881d3e2221f0069ac1cad06bac1aed0728c1ca7072a41b41a27068e048c7d07dd013752c061070f42ea50e010b943180468c6f419ab06d846c018419634ae075ec18af062d418b3063d41c6b070fc19616b928025d08c11b9062072e08073bc1a39060baa5f552c1a92d51b041a2d6e90ba97380590ea4ac117d0c1a24cbed98a05bddbcc5c9ae418079801f91e71b3081ce9068a41a335fc063060e1be15e46f86f001e606fa5c941a235fb7690198c1c72a94d52b065d294ac17245e674b962a0401f31e1074881cf20a97b67200cb85480454ad52c763075b41c2b063fd4a43a1d0e011ab070f1d81cb93f13d41bf4066b9ee87ba0f2d8a81b62da1b0401ee1bc073b5bed7c41f03b2e1e015ee5ef062f018e2066e81d6100a9213047b6e1768ac10087521041c370758c1b2b06c941c350708d199bbfb2fea6c10669ae1b696c11e50cb861804ae002188441862da1b06e0b686c172b73cb82a046ec0073f86c01a290718c1c67071a41c6d4ec06ff41d7a075e01b75fed520904029485410648c1d3b063b4d061ce50e94ac1062d01c2a3906ba064819e0032e0c01153d46a9fe6a1f652c15e06ea067e419f7cbeda8a07b3f6a2811330019e71ba1a8 0x49f065f50a206ee81a2857b0759098fb5be96c12650a0065e459c4f819770ef428651a0456ea642da1b0723b592815bc060a16b4006c908c81d7d069bdaec5e818e34730b964280419e02b06e65f1001aa623034466e3aa5ff16b16e3690e811772b0001d7922e06a90b066fd1bc5d849843219059ad7f2e3695281001b20075d88ac8066f11b05cc02a5454106ed45d41ac1bb3629076a99f41d0c8201062f81a2026e00a9103041cc8dcca194681b85da1b041bfb328510a0402362240a1073841cbd072ec1b2106bfd57f30708cb065181925064ac1daa06b8445700e46370688c1ac20729c1ca306bbc1b01c27237001d6e4a306dd158c1c2600eda530419c06370087434053b4193f008c58d13b01dac064f81c7c155ac1855a1db83081d3006da879002301fe076ac1c7b071a41c21641a3b1ea77f53b534070cc19ed0f322d061062001d30072801e5db94e94cd4ec1b6e7f8fda5219041bfd001a637f01a31e107706ff9b981b66001a6b069b0b7e906fe5f941cad072cc1cb7077981dc1a6212d076c01ce7068d5ce5cdc1d2b06cbc1ae51bb0719c1da7071f4193906fb41c77257f9ca41b650648418ff0729c81f8060fc7d1bae1f299281da942190403b294c106f905f89fc2e50820162f7b16f4fe54209046f05ff25b952c117f001a6c069941cac73206ca01c6006f981abe) (cond (Nat.blt j 27) 0x4210c8201069f11a41a3e066f01c60001b652742a606ac5fbcf0716f006f9c1cbf066cc1d19dc6773a643219041c682a0b7da64a059dc7764732ba1b05cee54a81070ec1a3f001b60076f49bca841b1bac1be2066b82c5ef81aac7ea6726ad5b6077f03b01ab776d06f9001d908010087424041ce8116a41c621b56726b515cfc3b6dce0173b642a04006cec9a81aaa27c6fa0778039c1ab276806a9df9419db981bbd066a59b5aa01a2b67611acadb69528128cc9cad946810618c006cf099c9e4190f846885e99981de71af1ac066d8ba041c5206001b3b06cdc9989e018db881bb9077cc1ce306fbd8f838c1aae1796650779818f9216c97dc18b300b8743041b68060e81e2406fb01a263ad063d8ec5adc1bf406d985e4efc19b8066d0b9818a606291cac1d9042010719d9c01cbf941a50b045f9cae50681b7da43a043b6dca01009c5c0bc06a9d1d99d03fc2941bb847e073b09071881b7406aac1cac770070c85c019ee6f420217373e06281cf4006ccc8f81d6006a801d3e0bb06a985c58f41dbe077d1ac51cc1af53b699086415e6c8ed94a044dc3060ac5b81c3bfd5421905fe0006cb08e81ab506dbc1ca71b82290ef0fb0ba942804023806ca9506f842d56c9bb87806d8026906cb08dd466c06ec11d81ce407d0f746e06f802d01a7f636076dca63e062d999886aa3c18ec 0x4400facf072e41b220ecb84805f9878c2c81bea069d81c1bac1c3e132061f08f5d8198802b406cbc1db606bd81be9064bea5f54ec133d0ba974804a9e5d354ec100b881aef601da8072cc1de1070dc18b506bf1e80fa447a7c74d53b048a057b4ecfda7a0402ad06dfc8ac1c2c22700fd65505ec5fbc18670ec742805d3294e8100aa41b7b0a6081cac076e81c30070c84981af142534fd81924076d089c1c2823106191eb8006df4ae8aa01b7b0636be0a512506bc1a9c1e2806b941823060ac4e956fb7a049ad0f08adc76f4501c234c006de0ae4a9c1ae4060a84e418220a472306fe81e34074901c3012406bbc19ea063f85b74d53b05ac4efe54b686c1069901d3077184b952a0419f7061e47b0006dd0ad4a8c1b760a06ff06fd81e30074801c2c12006bacb06406498ffc7061e07ac7a019f6067d1da599c1cfe248001b7306b88a88ad01b75073bc1abf060944d1ff41fdbf81bf5078bc1cff073b43fc1aea2ed429069cc02948141067d0193200b962205d99db01c002e98981073e81d2a2fe073b81a3e2b23b800da52004192174b963a04c078b419ee7818f466172b931a064c6942c1001de806db0ab09e81ab77f57fd12c11a981dc1c230f7078e56d81c6f06df47899f17d189cfd88e460edb74806dcf686c16bf2a7069a4006da81d03d01abf4f6068e01bf2071b212e58e81)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x45a01b3350182a6ea079ad373e06e882ec1dfc071c81c20077ac1b260c1d761c1aaa0af84ca53a0500f2062947ec006ee81bbb2e906cec3981c68267481b24060a01bfe06aa9fd41d36072f01dfa071c1d941c3c079d81d66070d01c3a069e01d76067b87b21f294e810628cabc7d818b5466001bb8401b220e4060981bfc06aa1fcc1d34072e9d8c1c38076d1edb21354ec10c7a43b210a01067a81a74075c8006ee4b901b3d341823077981b26065843f41de46e307990c737a64d53b041bf8074c01cb606cbc1afe0e0071b06062bb23b54e810c1aa1069c487e4065d5f8c913ab7ca64a05f94006ec41b390bd25ffc1bf5074b41cb3069c41afb06a85fb1cf01c3106cb01d6d0759c19e5b4c832a05ef037e7137001baf2be06cdc77fd077801b20064ec3dc1af90bb06fcc1a7f7ea074ac1cb173a070bc1b2a2a00c1a6d075ac1d650678c19a17bb0fecb4805f944d402bc06cd457fb076f81afe064e43d47bc44f106ca01bf106bdc2e41c650759def81a7b0a37bd0b87428044cc196e7bf0b743280418ef0027f806fb82d84d81b211ed7b8063e9edc00b513506c811072ec1bed087b1edc18f97b6001ba82b706ea44d01aee0b4401cba06fb01a787a5077a01c3e3ff733070a81e64074d01c2206c8c1c9bb41c622220f8077c81aff7af3c8069d81d627a33ec0dfa079422351fe 0x15dc64195636b62607b981db642606be99a01df0158c018a800ecb63045f05ec068188e33759d369158901ee4076d018e806ee0606ac0025884c1201c7b0c1af7665077b43fa1ce011380629005df2cd9818e506ed4032e1c01077b1cfc1cbc6e026b7bf062888076b805532513322cd901d7f5ff076d41ebb0b37f83fe07b983b6d8a01076b03fa1ca010779c1af173c17fb690641feda409041aab06bcddd5cae546810ee01833e064fed97692c106288391dc43b1cd801018a5006541bae00744ca10cc018c9c1b64006401c7b009325060f00241d23009061880201d25008076c00241b7f00b065c8028cb81ba900906ea80201bab00706eb00181be7005070c80101e6637c003079c40081e72004074d000c1be8007543004006f9c1be42f26f12f6079c85bc1b3a6c1831077c9a76506ea438852f97ee062f43288075f5fc82dae3299281001be106f941be22f006d883b437ec071bc18af64bd0bdc18bf060b4182f6ef079c1876306e9ddb01c63079f41d6d070ec1c2506cac1c79120060a418bd7f452df2592810d6075d819a206ab95001bbf2ee06f801b60597060b41c23074ec1ce10eb76a071841e7b075ac1c3906ca41c77064adfb81a77209b01c6d062f418ad060ac40fe0609c18bb7f248192db4c962a042dd0c601075cc197f06aad2001be006ef4bac5269062d83a01c6a) (cond (Nat.blt j 31) 0x1002ac2901f81dc2b02a0e801fdd1c1e39074a45070847a9ba07983b2dca010ecb53805cacad8182a063bc1df907085cad50681136066b81af406f001c6f07f3ac0a737c07b078d41d255bf077e4cb52fc1af5b95da4b041b40071b4eb01e41f41d4ea81e82981c6f5d7e511c8069d59e46064ac1da537876206a9721b692c1db942190403b2190165cb94a04900dd4e9c1e01c68074075079073071a82857d0c0edb6380402e58c81069b99c83b6d820100b9602041b663a4063801e6b062986ec1a2e065f83b2e1a011b600ecb64059f94c43b194e01683a194e01c65da4b07a3f71a81001c3d06e0680610765e9106d051b0181e216376abdb63219041bec0ecb63804006a070f019c1981ccdb07fc1a6273266674007106a064741c8d981941be71b01e21ac0ecb73805a898c9a981de86c1ae05c00676c1881bc1c3606c06e364063376061a003fb210127433a063d1143006f918c01de61c1f22074e01aba009521105d901c79501ca7066ac19a9532074e4ef0dc44327641a059c01df8359dc18b0b65da1b04058dc41ac1c34077e1dac1ce86ec2772fe062b9ced9068150196d729001816501a41a0cf4dbcb62a0778018ee06ef81daa1cbfccb019fe00da516044077d5da01ce56e92747e8062ac1db70c196f4818b30f5fed9549043f1d98064ce9336c30d06adc1aff7a1383ec0 0x4020518383b951a0401c50c8310804018ff8ee00183d81c6c00607ed8018c06eb8018195ab40143b48880143a4fac015a06e980101e31004601aee006581abd00706ce001838838250a906c10053be0bd0b10040bc3bdfeda429040082e8eec2b400e13c9141e3b081ae10c1b35001ea20e00bf5973eb0e5204078e81d2c24b1f44ba3a53e36ef064982bc00bf0b80e00b73b80b33ea0e40b458d0b61d6a10c8f9c02908441073e801d50901078dc1d2900765410401d90901078c4db9df19889d2e1b692c16b41ff064b0880ef488888c0079ece3e40ad441ca70be3b20b10ae4070b000dba4304021d5041067e5f949c1de0661e91bd01bb506df5ac4efc19291ff3ba220002b440b70087321041e657e26f9067dc0081ca062c001c7f3be0ab0b80b42890b60aa0b73ac5ef079951060dc1e29074dc1d35070b5ce5e809b0607e066fee17692c10086541058a150681328541a04ab9ebc1b9edc0102c8ee42a4280294c070a01e60074c0183273426700a9413041b2306cf5d91eb40082c9bb80141f018ed0040a7062f000c1f803b72001)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v565 : CC8.value h 565 = h 2 3 5 := CC8.value_turn h 2 3 5
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565]
      cases h 2 3 5 <;> decide
    · revert c9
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

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_case4Proof
