import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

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
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  h 5 6 9 = true →
  h 1 2 4 = true ∧ h 7 8 10 = true →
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
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  h 5 6 9 = true →
  ¬ (h 1 2 4 = true ∧ h 7 8 10 = true) →
  h 1 2 4 = true →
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
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  h 5 6 9 = true →
  ¬ (h 1 2 4 = true ∧ h 7 8 10 = true) →
  ¬ (h 1 2 4 = true) →
  h 4 6 9 = true →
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
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  h 5 6 9 = true →
  ¬ (h 1 2 4 = true ∧ h 7 8 10 = true) →
  ¬ (h 1 2 4 = true) →
  ¬ (h 4 6 9 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 1 2 4 = true ∧ g 7 8 10 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 1 2 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 4 6 9 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,true)],[(1930,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x402ea58c101400f9865040480366194101000d98610403802e6184100e00d9765040300365d84100a00c97650402402e1d84100700a876104009f00407d0098765040000000f041e80261d8c1004a0032e9541001bc02a1d501001b402a1d481001c80261d5c1001c00261d541001b80261d4c1003e803659481003e003659401003d803259501003d003259481003c802e59501003c002a59401003b8026194c100600f765004010031d94010000000bc100a76540400e700cba470403802a1d10100c00a8742040440261d1c100f0098745040340261d0c100b009873704000000cf0402a1c8810060098727040100261c94100000007c1009872304006300d642504006100c64250407c0299094101d00964250406c0219094101900764250405c019509c101500643240404c0190c841001e8035884c1001e0031884c1001d8025884c1001d001948481001c80194840101700842120405401d084810130074210040441a8019084810026403819c0190840100c0054212040280150840100184018c848101f006321004010010c84c10000002fc10043211040340258814100b009620104024018c81c100900961010401c019041c100c007210104028c006210504020a006210304018014841410040052103040000007f0400c841410000002bc1000009f040000005f04000013c1 0x10b965380402780a96538040482a610e01006fc2a1d0e01009d43b71ca01006ec3aa1ca01006e436a1ca01006dc2ea1ca01009b43b718a01009ac3b714a010000000fc10a985280400ff0a975280401ac0a8752804023f0d9652804023d0b9652804023b0a9652804012e0a865280400f30a973280401a00a873280402360edc71804017c0a8751804017a0a874180401780a873180400e70a972180401740a872180401ed0fb42180401eb0eb42180401e90db42180401e70cb42180401e50ba42180401e30b942180401e10a942180401bf0c842180401bd0b842180401bb0a842180401b90c742180401b70b742180401b50a742180401b308742180401b10e542180401af0c542180401ad0b542180401ab0a542180401a908542180401a7075421804007b0a975080401280a875080401260a872080401bc00fedc40401ba00edcb60401b800edcb40401b600edcb20401b400edca60401b100ecba30401af00dcba50401ad00dcba30401ab00dcba10401aa00edc94040240372e4c100900dca9104006200eba9504006000dba91040785fc032ea54101c17d00cba9304017b00cba8504017900cba8304017700cba750400be00ba8740400bc00ba8720400ba00ba8700400bf00d98750400bd00d98730400bb00c98750400b900c98710400b70b000a98710401002ea59c100000023c1) (cond (Nat.blt j 3) 0x72548424100ebe6148424100eb7dd48424100eae5d48424100ea7d948424100e9f9948424100e975948424100e8f1948424100e87f4c8424100dffb4c8424100df7f0c8424100def70c8424100de7e4c8424100dde60c8424100dd71cc8424100dce5cc8424100dc7d8c8424100dbf58c8424100db718c8424100dae58c8424100da594c8424100db43fb72e0100dac3fb72a0100da43fb7260100d9c3b72e20100d943b72620100d8c3fb71e0100d843b72de0100cfc3b729e0100cf43b725e0100cec3b721e0100a843faa1e01009fc3b6a1e01009f43f2a1e01009ec3b2a1e01009e4372a1e01009dc3eea1e01009d43aea1e01009cc36ea1e0100ca43fb7160100c9c3b72d60100c943b72960100c8c3b72560100c843b7216010099c3aa1d6010099436a1d6010098c32a1d601009842ea1d60100bdc3b71960100bc83b65960100bc03b2596010078c2ea196010089832dd9601008902e9d960100bac3fb7120100ba43b72d20100b9c3b72920100b943b72120100b8c3b71d201008a43aa1d2010089c36a1d201008942ea1d20100aec3b715201001c82a615201005c02a5d5201007f42a1d520100ac02e59520100ab82a595201006842a19520100ab43b71ce01007cc3aa1ce01007c42ea1ce0100a9c3b718e0101e0a9853804013c0a975380401e90a8753804027c0d9653804027a 0x403b9432d9876390403b7430c9876390404becba843904042cd98743904042ac9874390404b8cba543904042698754390403734b4dcba929040422f987529040420d9875290403fed9874290403fcc9874290404aacba54290403f898754290403f698753290403f498743290404a2cba6519040322cb963190403ee9875319040479fed621904033947adcba9090402faecb96090402f8dcb9609040333474cba9609040368fd97609040366dc97609040365cb876090403633bcf9876090403613bad98760904033f3b8c9876090403b6d9875090403b4d9874090403f8fe964090403f6ed964090403ae98754090402fb43ccba93090402bccb963090402f7ba9630904032af986309040328d9863090403293a29876309040424fed6109040422dca6109040420ed961090403fedc961090403fc2aacb961090403fa2fd37698761090403fffed21090403fdfdc21090403fbdca21090403f9fe921090403f7ed921090403f5d9821090403f3cb721090403f1d9721090403efc9721090403ed36298721090403eb3edfe621090403e93ebfd621090403e73e9ed621090403e53e7fc621090403e33e5dc621090403e13e3cb621090403bf3e1f9621090403bd3bfe9621090403bb3bdd96210904008ce003b83ba2b1986210904008cdc03b53b72b187621090403b3dc521090403b1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61d64cac1017c158a1e594a81017ba12594a81017b20e594a81014f21e58ca81008b950e18ac1012ed0e194a81008b550dd8ac1013f151d94a81013e90dd94a81014c21d2586c1014ba1ce586c1016e9ce594681015f9d6108681015f14e108681006c550dd86c1015e14dd086810169a186a42c1016ad6b5886a42c1016a5486a42c10169c86a5828101694869d4281013e21d6582c1013da1ca582c1013d21c6582c1015f6086582c1015edc86582c1015e5486582c1015dcc86582c1015d55dd8864c2c1015cd5d5886442c1015c5486182c1015bd485d82c1015b4c85d82c1015acc85d42c1012995a485d942810159c85d8c2810159485d4c2810158d4858c2c101097fb6ea6410108d593fb2ea64101087faea5a4100ffd583b2ea5a4100ff54fb72ea5a41014f372ea1a41014eb72e9da41010bbfb65da41010b3fb25da41010abf725da41010a7fb61da410109ffb21da4101097f721da410108fb2e1da41010851ebfa61da4100ffd1e3f661da4100ff51dbb661da4100fed1d3b261da4100fe51cb7261da4100fdd1c0e8b2e61da4100ef53fb72ea5641013f372ea1641013eb72e9d641011a37261d641013db72e9d24101193661d5241013cb72ea0e4100dcbb2e58e4100dc372e58e4100ead3b32ea58e4100f83725d8e4100eff721d8e4100ef72e1d8e4100eed0d3e61d8e41 0x4072887b965a040728cbad64b040676987d64b0405e3724ba9c64b040722ba8c64b040720ba7c64b04066e987c64b0406fcba5c64b0406fabac984a0406f8bac974a0406f6bac874a0406f4bac964a040335b5c864a040336b5c764a0406eebac954a0406ecbac654a0405a9a9b964a04032b75b864a04032975a864a040634875964b0406e0632879654a040630987f63b0406bf54edc3a0405b3876d93b0406bacbad63b040628987d63b0405756b6ba9c63b0406b4ba8c63b0406b2ba7c63b040620987c63b0406aeba5c63b0406acba4c63b0406aaba4c53b040567a9b963a04046054a983a0405ed54a873a0405f2875963b0405f0874963b04067c5ee879653a04067a849653a0405ea879543a0402bb758643a040676cbad62b0405e4987d62b040672cbad32b0405e0987d32b0402b2b7d862a0402b0b5d862a0402aea5d862a0402aca4d862a040525666ba9c62b040664ba8c62b0405b2987c62b040660ba4c62b0405ae987c32b04063cbac962a04027e63abac862a040638bac952a040636bac752a040634bac652a040632bac932a040630bac832a04027275b862a04027054b862a0403e454a982a04057154a872a04056f43a872a04026875a862a04026674a862a04026454a862a04026253a862a04026354a762a04056a875962b040568874962b040566873962b040564) (cond (Nat.blt j 7) 0x5bf7aebf66c101bec183ccbafd9b0406becafed9a0406f7bafed9a0406f5060db2ebb66c1001835dbedc9a040060cdbc6ebb72681001830cbaed8b040060bb2eba62c100182dbaedc8a040060ab2eb662c101dc7b7ea1e81001827b9edc7a040060932eb65ec101daf2f6a1e8101afeea7f5ac101bd325ff5ac101bcb65ff1ac101ae6ea7b5ac101bbb25fb5ac101bb721fb5ac101badd9261fb5ac101fcb2eba5ac101fc6ebb71a8101fbf67b71a8101fb6e7b71a8101faee3b71a8101fa6a3b71a8101f9e9fb71a8101aeae5f71ac101ae6e1f71ac101addcc261f71ac101efb2eb65ac101acf21f65ac101eeaea325ac101ee2e9f25ac101ab6e1f25ac101c9261fd96c101ec2a3e5968101ec32eb996c101ebeebb7168101eb6e3b7168101ea36fa5968101e9b63a5968101e935fa5968101e932eb656c101e8b2eb596c101bc261f596c101df32f65968101deb2b65968101de2eb65968101ddb2365968101dd2e365968101dcaa365968101dc31f65968101dbadf65968101db29f65968101daa1f659681018a5daaea7196c101da2ea3196c101d9ae9f196c101ad261f196c101d8aeb26168101d82eb25d68101cfaeb21d68101ce9cf2eb25968101ce2e325968101cdaa325968101cd2df25968101cca9f25968101cc21f25968101cb97bea6e5968101cb2a2e5968101caa9ee59681 (cond (Nat.blt j 8) 0x10fcb528043f2d4e010fcb548072df652c10ed00b752206d7658a81b5d963a0402dd50016f82f752943500d9325076a3a5ac1a86d93b043fb69e010b86328069d358ac15750ba743804150c860143f0020ac6c191f9805757264858d8453d5a0a75ad0c03b2a1410ea01ec5484f4f30eb5737244058587c3fa60a010fed9880538c1883fa612010a479d4d3f0df98b0ef9fa95d0ee9a5725a80fca658052b72a3b5ac100a86540402a1910100a861605b826134cac100a821005427b279c8fed6a043f21d2010fc875804fd8ef9bbde7c1801854f94b818818c05656f60fecb58044c93c03fb2de010fecb4805fff2d358ac11a5cb7d64b05a8dae403ee91012b30735ef3a50a1013a94f9581bbc3fb29201101c403b659414bc7f9ca4d62b045fda98053c6eb0feca28052943fb29e015383665f466753c3a20fec988055d43ee886010783b03a623022c26637c4b600fed94043fb58e010fed658042ac29f27fb5a810fe9838043fa616014f20fc9748043f25d601303ee9d2010fba75807729d0e41dca754905acf66150a410a85438075950ca410743218053f93b82a58ca01c96ed3b0403ad72037937533567e0a752180429d8ca013bf3bd4f95f75b90a8321805d0e58ac1d97543907660c824105432080400619b2ffb6a8101c8f6ebfa6c101c841862cbafe9b0406e4ecafd9b040 0x463818e86e700b8544041c36e3996c107dfe65409044c818006270b313d46d169060803f6e1e016287e72403b6e9414f76a13bf62f1ff656bc79c2a76e3a5ac10fdb528045b54ae186816a00c75218076dfa5ac133e0fdb7580405fe0aa1344641606fc57867267a4b6074073062128124507f87e87b03fb61e014418f05a756b0a11670cb72180432dd46010cb75280432dd4e010cb754804bd802dd48413a936f4bd2e15254ad00b532407613a4ac100e93250432d50201b5d843a0761ba4ec1b5da84a05d618ca81843a92b057a81e005ed07912343312f67d5f7062c0d871f65928176300f0f10f50605eb07656b062a08bdcd8fe5be901b507712143112d63f67b6af6bd57752b4f700ed96304cf8de09c803fa59417627725650aa54a962a0769398ac10cb731806df695281b7da43a0769798ac143a962a042e9486013e5442f4ab40398c9410bbda5e63b056f42e94ca010125bd3eb6ec06853d00d65250418790680f24220fe630060a19b018697b56ae432e3592c1cb8d65b05cb4d5664e632e84a962a04985ccadf6a12810ba843805d8210e58ac1854962b042ea15201a85d62b042e1486013b6ed96309049f616a58e810ab0b85328056b405ae68390fd03c1e9c3f2e1e010fedb78043fb6d601594ac18685ff62763b7a21a7179cb8d96b040365898100d9646043f2dd601)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x49c87d65b07aff7228100c00fed9306ebf66281ebfd98a06ebb6628116c0feba48049f4cdcbac29d4ca011786740a4321804000dcb72043f2dd2011b41a24b601bcd9ed9cd9c4183256347f42d7a0064c83f469d2dc6cdc85bb5b9418bd0fc07406d78f0f51eb26b1bb271075235381c41e11d58a5d6e99281863a90b04031d51017e574ba62a05d3614a81748632a0432dd0e010fed748040298c94153033422e75ba63a0598f135d4e810c432180406640f017a4aa1a66b80ef4403b658412630675199418240667dafc39c6b5b841dd7af6dfe5ac116a064d56c06f14d0ff819236a63ba75ba62a041b836dd46010db75380436dd52013f052432852206a7bfc5da64a07176a1281c5db74a0769ba4ec184a632a05d2e98e816341330c532180610e98ac1c5d843a0406367f5144f17418d02fd6d018f127877f4627630791fe0e016a47a1766a86e46f872663e5be53e06c3aa3a80682bc5b07ab7bd06e06dc7da54a041c41cd0dc28c4bcbfc1d01d41d98c44b831cc8601071c7da43a0406327f14cc63043e73f0bb5b00751fa0bc1664761726a4061f1b8018296ec63a296f14f019ce90ae1e9dee41a41f0607d85a962a0447a2077c7da84a076a3996c1197b41941f04dc1d0284062c43a73b0b75ac0711f6196e02e05891c85b9a814e0ad1ed41942e950201061dc1dc1881824 0x5e98bbad3194a81ed6f65b04186527200eba440400ae06888197c6bc6b818182d4780609cea17d8183f0669c19a54e24fc061cd1e83b6612012e9fed6509049b81e834343220eba218052f40065e1ad018236b8060a55e8f911d0183b4fc52877e5f24be067f8019509413a34a106099dc4192f00dc76705a901978dc653090423e54f3060b005621daa99e9e99eb819fe640318c94100c532504eb07d41d0280ed846b21d1c91b8d21f060d55a13c88bbf719424107debfdc9a04053d00dc75505ea371fd96c1180194c94146c1c3ae60e016003f194c1560eb9fc6b048941d4053677a062edf8019737a07a241ab0bcae1f196c1b4c653a04ad1bc03ae1d2010701803ae610107006beb9fd6b04366306101de9df07991b8184a6a66a2d97f65b04bacb94abc1a9bacbc97d65b043ee90e01335001c12b99919b13d069403725c415fb3819e907532180718f586c1009532504dd06f46706f9198cc00319494167906098af49a4d952a050ea54a810eda438040067061e9486d3260e81b4c953a0403725441432ed9f65b059c400624ae7e73a0fed653905abc037194416cac8ad0ad82a54ca010a8532807fb654e41853960b069f654a814ad0ba72180400a93218048009532706d3654e81009c4e0ed9748043ae9d2011a52a933d39a8714f58ac10b432180429cc860130fd8d8ad321ce81) (cond (Nat.blt j 12) 0x418e1003f4a8c1a2c7e56f94e1063a0ee419683818e2b84c62b0419f943c1b70699c38cfd81a3557072e06394ee9dd01a2f3edf2a1281067ca8d65b050d819dde3aff72a812640757610feb84805d9aa1718ec11b90b9b8ed65a06e3b65681c95d63b05a8254b586c1a7c952a040067b90c5ee5bb46b09dc1a204b5062f0eb4193c0ecb8780418b93ae7680688cd90a883a5db03fae9e01b7c964a06df215281650a5a23806973573b0b0c85d63b06e1718ec10bf0eb852804071ec4196f0626bd6e506781fa42a10ca010c80819b807e061a41867061952c95a18c16e018797bc4fc42253a063062534426061b40081a3b59be54ecc8c620d24c2807e60649c18b3061bc183f007521105bc54b43b65d60163863663262e6aa73c0bd06e0bc0097425058bc2f4e9c07e20648c19b90629c1828066edea819686dad9af819a0008754504ce41a58dd3d4b73906b2730ba00ed98405406f7b42c3b61d2013ff33f00d875304afdc9609040371d5c13f62580b1281a9aa82a007bb063f019b2062801821066d1e8c196151abdadc1a6e068c4015041c1068b81a6b00752050401d50141062d418b300a754004cbdf72f06119ba54acbcc1989a42c0b7ab0a50eba54804fd8cb0cd93a37258c2412cfbe1258ca8143a4160a900fd96504185a841fc00b2066a418777b2281833060c51f8e894c86 (cond (Nat.blt j 13) 0x100dc8750403725d41dc65109043c03b0c892c018ff063dd5c9ed05b8ca03c692e5ce8116b01dbddc85c018f153a062e8d91d90031948010638418bbfeda869041ae20e64680699c3b69d201101930539062c558418ec5eb0618401d94801063958f1299ad168018b2062e802194801062fc18e60a30fc018981abe00b98420420e1535463064b81a6001df0182e73c0819b10c0069d819a842106c064b0016606ae8182a7f87f6581a225bc76e5151ad3ac7620819d780b907f82d01aaf7344c1a730059418797f75bb4c1ab9060a41a2176d506b0eadd854ad28dde4182b739069d164237bd00b874604ff019233b65b877277606ae81bdcd1bc018f25358ac1b84d62b0403658cc106aa91f4b1f87bd10025509c1954d61b055f41ad2004fae3655281b7c954a043e81a6e3b652810fd7a92a60b732180650f58ac1b7c943a04013700ecb820432e086012bb203cd5cc9004d1f996a83b6e1e0106a9dfdc19ef73b0085425045e4de1cb81a65065e418a06fc0f900ba84205f85d95fddc941a6000b874404fb9ea1cf910eb8218056a46e040602b5fed9609043b15b2e3654a8101ce9cf2e32952813b2e3996c100fecb407b2bd96c17b215e99006cdc9f65b055956011caed65a0467af372a3592c10048ffb58c24100d632504c6ef0feb878041b89f80068c9a8c1ac6dee3259281 0x727f59681b7c843a05eb321358ac1001845cd2a81977001a6a069b0189fbd9623064d10cc18337ed3f706cbdd6210aa42d5f979506cf018a17af06ba91d419fe62f7e9072065f83d14183cf2bb6628157e0ea0eca5480419a40b313b00ca756069f255281019c81a650699c6d9d7ea061f1ea81ae54700ef3dfa145fe064bcfc8da018aa42e060b9f90ef90a985fc0da852807b6be62c1628453b97a019284265f20da9528041b27341a802e61181065bffb650a4116f00dc943055c7d954a0403255001b4c952a0419740c743280418ae0658dd2a54a817c4f018e9a9d963a04fd05c831d4ca017f7001a391a83dee865f006484f90ce818247bc420060801afc5e60095425041b287b50628433371a0505940321d0812d5a81ac196f001a34068d8694c7b9061adde57e40258c1416c19677b60097603057ac18fa063f0fedfec4c8187d00c9742041a7d0ef0fe4fa063a8d06aa16f002a084814e100dc97704ef0cc818744ba067844a01af40098603057941b8fc56f552a54a8106bfdeb03a43d0ff94880372584100dc95304037255410751390ab069d018e11251701670e976901df18d91064f41b2d3c18fb063e559159818f36e266a065e4192b063a018e400874200418bd0eb9848052c81b235e65ea5b436c56c5b02418ff0638018a8061c80321c48100c972205d3194a81))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x11ab1391631f5340350061e029d9d01b7459da018e87fc2a9060c90f07e45ad2805b14e8591ec81924060a0183447436914196206399fd01b2f4ba0b70678da4ee543961b0550e58ac10a84318047e44b4186b06bd87e07ad1cc03018740a3060b81b7206b8037ae10b250e07d425801fb28288182d06dc4b061cc1abf7ad00c985406152586c1190d47c87cc1a3a060b468418bf7ed3dd859b4594d945d5484182707e00d985107b63d96c17ff0f1062fdfcc2b819ba2a600a8430044986804b84e07a803721dc100021d518112e001e41826062e1f98873a08186a66606ad84f8cf85b83522001e01825765469639065a80077060881b6419ce018b87ec27900ba544050a4186b06acc19310608d18598c29819b20619d2c44ec4f021eb060f418371b10fc001ab206199e801d5ff03a0182246006d8818b47e2954c62b0457f3062d5fa43735063e41afc7ff0a4066c178c5e8aa018f5064cc8250a56c4a1e6066e12a4b0ff73a961a04c1e034e3dee90001a7c069e87ac1c9ffd0fc18b17bf56306be90f5fe5ff428819ae06cfc1b6c06906d6296336310650659001d50941582a550e014614253f158186137b06194f1a11a23869c4f45d83b660a011e12a3064b98883ae90e010b84318043ae10e014bf5a94b365431090419af0be4a00eba738043d5cea08681ebfc98a046d42dcc4201 0x1267077062fc3b8187b064b4183b061d41bbb06ef56fd2ec1f41bee7af066a4191bf44e943f90eb5418fd0638d39d1a53b566588cc5c6c98068c01a226214c196b061bc02a1480128774e63c43a852a04196d46d4b57a30b20f91fe4b3a4d962a056e02e9d4e01060efb63e5ac1baed87a040260062b888cbcc18a6062b2617d8ec16c2b03b694a0100183c23d0e4061c41923073684c03850fdbccfbc18f306ecc1b418b506f90a2cc062e538c02dd5181068957d8e6b07e606ec0eb02a18ca01390fdf842e9d52010a74a80ee008e45064f4186106f584b0380186d063fc2f52e41bad43b5f51a43e947d6ef3eb064b4014c8481228008532506d3214e8100183423506b484a02f01869063ec2e52d41ba94375f11a03e54356eb3e7063ac1bab065062b41bbcfed910904037244c1b54c91b0402e95181067b02e950e010da8628041923777065c5a8dee43f9884183706bac19b8066a0193716b677547632a05fe1dfad321ca81a4c872a041e419e3064883b69520146b1418770053210047ea94f646c1b4ca53a040b4d963a0697658e811f52b8061cc006edc1b7a16b06de018ec0608042e006b803b661601068804f9dec01d50041001b755dda418e97fd2aa069891061e42a018350639dfd59d418330b80679019253818291a943d1621fa16c4a116d16536d17d52908ac0c5311311fb) (cond (Nat.blt j 17) 0x13b200a8c2cc18fb12a6f77419a306e804e81a66087c07bc19356f9353a5494d8c542900a89c065981b3e062a91139064d1be0c066d97807063c018ee14d8cd9024e800a8426c19b55bf1818ef065941b3d062a50063b4436236313806ffc2f01931066841aea0b1063e44a018b50659c18754f3062cc1a64061f4ce45d109c6c8ce148c18fd1e51a500a81a066d16f85063b8196406cf018a83c18ec0cd84d881bfc066816f040b0063e018e8127062d13c89886b44dc19326f62819ee06ea018ae062c81bf46be6ba0fa165063f0cdc3b2e120116b42517323d00306fe98065f818ea5ba0b74328042b418f50639449018b14ef066c56ec18eb23f1aa06fc5f95bedaec18f90f7162016065f01b79123062c13b84cc1a3f1018780096325056dcf98cd8cd4cce12a54a817e26b8009e53064f41b35062848120062b4193f061b57bc18a14ea4ac112f064a9bb83b6e12010679418610a7063bc1aae062943ed2fd2f548418fd063e47252eda9453e226774b853a041843b6dd201065a6df694a8142e2e9009cc1be70a3063ac1aaa34193706cbc187b0ba8528052e818f8feda909059fc029509410f70629019360f44f4063f12c0187eedaf65b0419214b16e5065bd0ee94a817a60edb43806d3694a81068972f6952810639edf295281068cd8b9d3694a81061843b5d0e014723fc001866 (cond (Nat.blt j 18) 0x1843d92b06d7210e810018fd2ff00b8644041ae10b864380419e506cc01881be30678d79c03721841b5c964a041c2e063cc2e803724cc1b54c93b0418ed66f57906b8a1d318ac1874d92b0419790ed87580721b646c1c86d93b07723e5ac1375064fcfb4182b643a92b042dd0c6010eb743806d729928196431090403729841edaf96b041972a84d92b06d72a128124f8c1b310aaba8d96b043ae94e010feba58054ea18681ebfdc7a042d4c42013ad71d0e810019aa06bd4706ea019a8062da9d318ac167b064fcc01a2e0066a04f41c63fed9209040258c0c1fed930904186706bc0037258c1455882dd4860106e8419a1062bc1bea573069e84ac1b3906cfc1ae846d3a24f94753a9cb7d96b051c80372dd41066e419a5065f503e65213ae06a882dd8ca01066a31d364ac1ca8d96b059e152e18e810fca858041920062b0eb803fb29c1da8f96b07a9fe5ac17e90ea7438043b1d0e01a74d92b07b3f69e81003b2dd6010649cdc93a55fc3b2d520106a8d8e800c1bee00206fbc02a706fec4f81a6a12e6fb0b7063fc1841abe0669c1973065ac1ba406d8c18af5861f41f352b064cc50c24ef4e7064b576b52a960ab4df81a7036e78192300180196a06d8818ae1032e14a01502d418fd12c6f9066941ba213c069a041f21f1529064bc18a1365fd96309059a06990a90801a6d1aa 0x40067d81a32068b81b790ab5ec26c4200b106626e06406300d941a2d06de02a81c2b068ac1939071d01b3062106cb98bc1a81ac1c78064f44901be1541b01b57957fc1f41b2a700b74d93b04306cb0006988900d9c1879066b50ec0360068a01b730a5070981a2662c00dc761041941c72064dfb5fe5ac106dd43dd0dc1f41d41d019e40ee07376a74da62a04033c06c941be6068901b6f0a1070881a22626061062071bc19340fb5bc06e8c84ac066a10d83066061d03f01b41dbadfe5ac1001a2206db41fc1801c6d064c96e8b905eb8f96b054e41cd3a400b2338064dc1a2006dac1f5e071ac193007b07c7c1818906d41cbb07a072fc49418e25be07e06ff819fe064b16e03ae18a01199070c01a7d068ded721d2815364e607032432aba7d96b0771fe5ac14a4068b819a0743c62b050b40064c0cc9506bd56067e81b6507706fe019f85fc5d807194192a0f106eb96e002dd50810740756191ae072d01cc19256a7071816c6dd318ac106bed7b071019f45ba066c9e0dd067427066065f019b642a0657edf69928100cb8192c00ba8630419bd401af0067d46a81cb006f06d801c81bf3067cc1921a84c62b041df2a18c2413e5422065dd094b2332480019290ba8628057fc39c3ae9d6017304b8ebaf98b042e94c6014f21364ac10feb75805b883aadfb61281065bcff42d4c8601))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x41a213a500ed01a7c06f9c3e56d81a7877cfed9329041c3f5b7062e45e98ec1a310fe071bc1ab35fb4a84704357a598541090419fe0b7410804e85d20c8681b4ca83a0419401283ae069d81be10f362e43e0e600dba8105da5d94fccbe14f56b425fd062dddbc192b1fa066945d068c5b5bfc5b001263ac069d01bbf0f162c7683f243c06ad1e8840f00ef7ee547630a0697658a81062886807dc0123066a0ea41ab16297650ba5418050e01c6e069b86100218c94117a061fda9c7d02c85f7fb618e416f800e941aad47c067c44ac6375065f4dded3218e81182a42bc58c03a306aac036e1841b86d93b0459c19ed127547321a04dc0197837213f873d92b042a805fe0b75438045b818b1739069855fc037c0bd068c81a641f9073fc2f81baf0bf0e00a3064981b7f0e10f16220edb758057ec3b6e96015a0071801a60065b828818f2e18c2416160c1a8021d08c1759003c4ddc1a3f06ea82f01c3d068f59841f01f41caa065bc4d998d9681f81fd7f42f4196b6ed072981bae06d881b606334c1a63068ed884fe419f90678c2951c523fa0ed843804f7780ba7518042dd442010ed7518069d718ac1067c02f49067e16e82ea146010ba853805dd02dd4c6016b306296590c824106d518320a06d72a0e81a83d92b04036a0fa07f77675da62a04036807e067b83e01f5dd213698a81 0x1069fd1c93b9995b70695d069950c959001723f8067dca301ae0070ac4f57e81abc063f81bf1070bce4a1060e8197854a932a0419ef66754a963a041cbc06af019ea76c543a92b041ae9069c59ec4ec2dd5060100b7544041801a791a31280aa7ff12765a6d69c1baa1b2741b5c075ac1a3100fc85b01aba070941c29201beb47b067a8413700b85400402a150813885fa069d969068049567fc2500a7284d98b99d81a6c001ab700d96240419ae074c403ed16706ad41c201325ef069fc1863072cc1ab3067859b51f41ab1063cc1be625da4a2d9dc1a6f6310c85218041ca80708c036a58c11a15258ec14a742ca85d92b0419e1069bd7cc5e43f95f5fd614aa42c120e0cb5208041f98944b41a6366d00580f981aae06fe44ad7a01a78060f01cac06ab019ba66647606aa818ec06efc0295084176100ba540043b6d5201701c6f5e71aa6312019256215e17ef13a0cb5218052cad7698a81066e418250608c3d86b84941a67cbeda7a058a12d50e51f55218c681548632a058a9ec298f646c1068a45a4fd94a001363bc066ec1aa406fbc4858f15071a17816f81aa00638868d9901a3a5fc62c072881aa206fcc1ab0068e19885cc489e91df819b4241a6216c0f10737e80f00ed754806d3298a8100ed874055b41b701785e34767ab0d3a86f93b041d30067d800d8632806d3618e81) (cond (Nat.blt j 22) 0x10e60ed7538058d43a93b41ab916967b060dc3900432341a2a072c01c61065d17919c18c018a8060f81ba006bd81d63067f1ca82e990e01432009643504032dd4010b50c1ab55e91644a4b7da62a0401a742d17306bc59f41af906cb41c7606bd48061bc5c41a2525f00da863054847ac3a52b81db1069e149851a24a243306290182eb74d92b043fb1d60116006fc53931fb6128112900032e1d013c2b0006bb81c3916b6a6087dc1c3d701ca4074e52bc1bff06fe5bf84b01aea06af16e00068905fd095706bb41c3816a6a54b5073ac1aeb070f1b0728c80fd1f7071996dd8ac1c2a06be41aa10c2b0bcdaac5ac506fe01e1f855c440819fd07c7e71fb06cb49c9fec19753f5061bc1a6b06ea9c84017e0688d0901ca21c3f16d81c2906be01aec070dc5a41aa06aa16a071958a8bc96073a81aea00dcb6605a8c2a8306fd81dad3258e811b67be7ba1f406d801c7e26f0dfe07e07f00068810841c7f103e56cc1ab706ba41c34166129127128074d05941863005e90801ae8070cc595a812c01b281e700a7542059bcda87d46fddc46f801783fe401ae6070c458c1ce406b9019f2774070d54620481c6706b881ab028966e6a806490187406a801bf72ec6624a74c19f60618818600085421047a8586e1364ac12c5064f98e97e818286d52e98a810cb541805817176a686e44bf2fb61e81 (cond (Nat.blt j 23) 0x100b7525041ce7064db2e150e41073aae170cac1069a2e1718ac10729add718ec1070cc1a76069d14459f1657c432dd0ca410fea758041be667606190029d9101071a807c1c773c3063f372d50e41526074c4abc2e80747d81cb9064e0032e5941069c4c543b62b041ba2060f001d48481070a97a01d6b071c81d355350a900cb963041c7d06cb8a2ed530cac1b54c63b041a6a069a00372594166b241aed117801977075b81b713660fea74807abf6e28166d001aae06af2e5b70ec10618401e9441cfe064b01c6906de01d2c52c0739c19aa5b95742c1c7506c983b6e6201b54c62b041daf069881a6066263adb9fc6b041af106bf402ea1541065f83a950e0100ea65407abf6d681eafdc6a06d5370ac10688401c18e4dcb5429053b81cf92360051152e58a8175b964a041c3b002075d000c1a3c002072fc006c981c710801a2643070d8385b8c1ab9065fd9ed8ec18690cb54380418805c1b23071b86803070b802dd50c10bd010e41a3706c854061ec5f41a3106b071b05f81cff06bfdae48071801c3e06bbc1ab506abc3804fdc95c8dafd8fc3ec4f83f07e0406bf41afb16417173918a0be0f50a863080429d8c20117616463b5e7425006c10d81a34441a2e06bf81c6917b073f01afc13b1f56bc17c061e05e81a01c6d6a66e006ae058d2e01dbb3c77700086430042a190e01 0x1003853f84305238fed3209053d989004fc0bf060e019fcfeb963907fb658e414f3234001baf4819e7060d402720b906c23e062e81bbc077dc944006b8401cc84c1071e41e20c97d32b0725f58ec106cb01b3cb96ed3b0418e3009b01af30b3077f01d74066238062d01bb63c1c3800764320598cab5c974a04206b90ea8186a1006e76bf0eb97480402670b00ae061233062bc1bb106d96d726128100dc9670725f58ac15a5dc64329041ab906adcc95ea5ab452488c0074941c41d6a074a4032e55c1075ec1b7d06e859e772e1ca4106680197c060b91c19b01ab45f3eb8fd6b0561ff14023e074842941ae5066801e6006a07598032e184106c229062941ba706ffc1d7b0778018a757e072b81cac063ac1955077c8df4183d77f7a307298bfc2e10c2011bb6271bd46d672baec98a0403ae58c11430ec8438047801b75671065d59948d4900c88c06ab81aaa6a6566bafe98a04007d0639002dd4c411f81ba3a253a962a0418a0068881c67842960b04c5d08281001dc1b6d5e4064d57a3b23f5ac10a9643807f590c24100bdf21398ac106a82ebfb2281ec9fd6b040074c41b6d0759c1aa306a85a85a9418c3ae1d6013daa1c001aae06e065a489c1b41cea00b7547041a5206a88f7a4754b62b041d63075841c2406f9c1b6f06da402e1d40100b8752041ca000ba752042a148601))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x10ee73a73206f883ae5ca0106ca402ba121067f01af4073c41ead064f01e37074942d0a981922070901da1079bc1cb006080206b881a2e066c01bf6068f01a360750b30634eb00480ae419fb06bcc1cf007ab0193b078d81d240b32a5064841c2307680c27900eba54043ad486010d3a0f982c12a81aab06e9c19a7b87c63b041ce1001db0077b01cec209066ac1aef07aa01937078c81d2007a981e3e00a972605a3b8065e819760669002a4c801477072f81cbc0eba32804206e881ba006190183a06ec01bee06506901a8d29019b506fb41b2d718ca81067c3f718c2414b4001de553400976330419a3081aa5065f41cb8060dd0c81b7b6f567f00ab03cd4c83d5af01e7d0a6278063d01bf66e452b06fa019b642500dc97304196d06246f00aa83c419ec0f35300a4276063c81bf4075c41bf0077a01afa7d8a9a94a078fcfa8e31fc01cf30b843280428821d0ca010a74328052e01e2a7e9408993d11e81b7506dce61358ec1984f63b05490de0ffbb67d8ec10eda758041969a7d932a040075901b280b006bec1e42cc1c3d642a41ba70b6073ca5d30cac1009fc39819e107926b0639c1be9341aef401caa0087431041a22073a41d65076e81f81e33061fae1f18ac17e306dec1d92b8d301dfe207b8647006dac1b69c87d63b041bbe6b223c4f6feb960907727d8ec1065821724ca81 0x106dd41a2f063ec1c79074c91067c59ec1b419eb062b41d2600be8e1601610f42e6065881c641c1d65078d83ea16e58a81078dc5069ec1a39581db272972706dcc1b712782b90edb858048941cb477aa7b964a05ddee9f71ac10759c3bdbb01aac57406f981ce273c6766ee569004ecbd44f01e230ef2e1064f41c3fa8b964a041d3f84b962a041df206fc41a6b06b9436346730678c1cfc0a606f85b9539419e9074a81d2887b962a042bc3ac400bc44e15dc1bef067067edbf419ff077a83acaf41939070ececc3082b81d260130c2e0ee81955a8ac0006d941b637397330b53b52af001a2073a46c06d90ab91063001a2f076a04941d7800bb04cc1b260e62b8064d01c360630748c1ebf065b81cb8441b6607a8418324019286e4260071b08072da10f18ac1071a440a2060d41c27074b01ab7723066b41a27068969325ca816f60eca438059f1bac0068a95b8fdc1de1520067f019f26f40c3b2612010689dbdd3b0a9c00689019f20a1679001da82e512c56b06bfc1eb80659c1cb16bd0bf2b1064b41c2f425079881d300f4984c62b058941be23a61419f26819ee6f00819f072e46206ce8a907640068953d02a403b2608100ec98604a842a53cd4ec1b353ab00b8049c2e8ab01928070a81dc3b25d20106fedbdc19fb984d62b05ba81b326710b5014073d0206cdd8f5ae04001d7f0eb) (cond (Nat.blt j 27) 0x14be0aa283b25d6011dd658ca81fdc9639054bc2075d01a3306ae41ab71365b70068c1ac4d50896db25bf4ec1c87d32b041bf600ce46801e751393650709c1c2587b963a042f44c41c7a5b25220bf067f83800fec9609057067f06b5c932a041c21ec9f63b0405b917c7695b20b80e007084300cc85e45ed6e04b0bf8197a071e01c7c079c0ac429d6c55fd2ac2fc19f80b96328041bfd062cc2b90902c02bc03301771764c4a8bf01978071e9d075ec1cf2079b9ac19c4309da01c6c2bc0e71dca01cfc065e81da1066f9a2b12af6fb0fb7660f92b7005d4cbc5d84a4bec1977099c01c79701d7a0720c1ba3005d05d41e25071e01e6c0700f47262ad073e98065e01d7f00cb45d05cc1a69739078900372600106998498be01974071d993b6078ad9841d770b96438041ced079a446be2b70e200ec96305c881cf6065d01866075ec19b8d6431090532ec6f42b00f2005b85bdca83fc1801876181d6900c9c5b5b16e7296e59281241dfd07894480bc8196e071c01e64a5c984a04381f061b41c63071841d6673d068ac1a61068fdcc5ae1c9c3b29d6011036a46397293258a816bf0fa06ddc006be819f206fc01d2d062b0016806a85bcdbdcdb7fb258e417aa06cba9f258a81067d55b001650eb9628041df610306fec03261081430071e95001ce506bd41a7d068ec1db472b4f52bb77d520 (cond (Nat.blt j 28) 0x12f61c791d5258ac11002e9508107ae06dc1bf87fc7f40eb975804037c1e30b01762f20c01d508c1067946fcd9c19e30739419e1066d45cc4e86d0037a1e10ae174366067881ce42f0077d5518193806798507de81f785f1637321a0401cc84813a400a7634041dae20193916f1365791a800dd86f42a85c0bb01df14401d50cc1361066f41fb00c206fbc3d42e81dac003d82ec03731ba5f91bc078d81de8077b8e063dc1c3507eb81df016d33f066ec1e7207710512077f0d5b41af37f5084ccb072cc1ab300d06bf068c4b41ab2065d9e881da9332069a15dc39003711b81ba5f71b7077b0c54b963a043f5df01fabd963209041e6e0779018f3070c45a4cec19b7072e41dec0085433041af2076e41af8984c32b041c6b14be54fd110700ec984044c850ec875804caca401ae3076881a61006cd7c03dddd9cf41ac3d13a1bdcca97a40072cc1ea707295bf1e841a6f06a8f66150e4176a0ec98580419019c03661ad07a1ac160332066b81cb007a901ec1e65073061076c41a41e3d071b01817141ae606a881aa06f306577200fdc95041c2307085cdc2072d4bc5fb5be0195d9c1880072b8a73753600fc984044a41a396f4323075e88006a06a4d8818ba07d982a50c6010719c1e3813b32d066a41cab078a1de41dee071f4bb43e0025d0dc1070a81d6b3c1a81db1066a8ac4e3200a9 0x10678d7156b02063bc182d7e4073dd1f9580023b3f407207fd81dae074a9cdc1a6006bd1af1585ce7ae3d96c1062a5cc3d950ca41064073d018c01253ef3f167723806662d063a462403b72c0106bc9ff01824062880372e1c151cbd199cb51e01e36c8d954a0401213eb3ed06b673234062629063942a548601068d801d508410097522041f2a72cfedb969041f7e078e8192b07ae94f41fba07880192d0739c1e380649c1e2e07db0026109c1065a01c2207b955bc03ae1d010eb8718043ae1ce010eb8548043adc8601068bc3adcca015418bc073e01ea1ebafd6b0459c5b41c35fd65429041aa0069f81a360668b25758ac15370eb710804700dcb82055d0187d7e9434fed95290437ad4656fd5260cb843804066006a801ca6b8d932a044d801ff06ae003b2e0c16f4535072e5488743f460074310805e9cc6a58281069ec1ca1b7ca31a06df24ca81ecaf63b044e41ce256053f00f428b7c543a041864c54d62b0403ae00ba852046b41e741b1001e6f06bb8a0e01f33ac07b80c1bb07ad01c26070906f81d68073e0182a060883c418241e6072c81caa0eb985804f0778b26150a41c9754290419ad074dc6f819f177e07c84182518192906cc5deb1950ca417770eb543805cc403ae55010608002e550c1074f4196d001f23074996d06dc18241b8003077f000b60798c017b0800b41e7)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x419b507fd801950dc1064b01a41a7e06a06b07dd1dd82825079ac1ea35ad1e106bd01aaa067d8182506be81d2007b00f6535046c002e084813bf0ecb218055324ca81cbd932a041db7074c71764ca8146b5e800c8523040372944122c464064981d380ba821806a364ca81004f509c9c1abc9c829d0a41f99941921781a737c1801f6976b06107ef81e7a065ac1efa57d07fe81e600659c1e6e07eb018819a9681b2b060d41bf306dec1b65181ae9069fc19eb0618557fa76c0053211041bddbc2e14c6015795a4004e89b5ab09bc291e07b07eec1a70079dc196807bdd5e819a607ea5d9c4060c803fb6541ed9fe6b041b3c414001ee642326a4216a90a10a0941e18fc19a3069b41e7207ee0196707485908752180418fa5d907d89d901e7306590b5ba281dbc069b95bc1fa5763762765074d9607bcc8c56e474794e00b85438052eee3b2568111cec1841fe51f7070f9ed2ebfb1681070c54ed2b0404741018bd071cc1cff06d0098dfb12943071c9e567b8c954a041cfd079901aff73900fe89856ac186273f6e200fe49819fc18f13818f37e87e94a2062ec1831678073ede564524004b19f8fd8fe01b3a07623f07dedce4c62906d634063c0d06988e3c1f3873a401fad079a4193a07ba55b01fe9078bc193c073d81e67065e01f201baeb8fe6b0403fae541071a97fe65429041b2d 0x41e7e22800aecaf41fab0f24746fa0f607cb41b7e5ed2211ea57806cd87a0197606d913b5ea81e7f075829765ca81067d53bd598047006ed0aedbe0ae51c828ad2c1df807ce41df607fc439dab81ce2069c87d888c1d706a2079f5a8c888806ba05c41d3e067d15953b96b0700edba005bc17a87b81b2d06cde9764ca811ef87d932a05e942e9c8201bad875a04196906ad41862003a91b0acd8f5b80196e065a03b81861077e81ab4011a41bad2b46f146b0e92b2103801df107cc87bd9ed9f1a9c0258c9c11f71f61fe1f4068f1ba58898ec1966065b0183f754932b041ab1077dc017c4662af06ea83991a1bb82f5a90196007d07ff419a607ab42801feb067a01ab2066b0284283907ae41eb707e075981e7f066a81fc1f3907ea16f1ea81f19e418c282900543240547d7f932428a20601c99dea82a14c601141d686200c1abc1f21fa5fe1f06e5985d32b04006e981e7b0c1d66675163074c81d306e35ff5fc00eba7405af47a42847a81b290b1001bb6061e81ab816100aa118440758c1b6506ed5ca41ab77a6074bddf803594d4100283f060c01c2106884043c06e80a95b910f82f19bc2cd9e819360730a1e570053213042a54c601101d2a06ac81bb21f07241e67a1c95d32b057b569a5534cac1002e003b6a541075917aea1758ec15a277f954d63b057a0027c27e0b34356bb) (cond (Nat.blt j 32) 0x107fcc1a710dba8007dcd2b92c0bddcd849590a2b9ac9cc81a667260a2c01c726ec069078d819aa2b00a0bcafc18bc101e3e07fc81af8066b9a069c018a52be6e9066b06853962b04187927572e069f428740748c1ced2a606190a95483217b4ac1001f7012b2f4062e448960a2adabdcbc1a63723066078cc1a3b06290af04bc407b901aad0c9cdcb01a7b481d230748419af2a43ac0fba5480418613b32a206be018f8724012a41904801e3107dc81ee222f6bb06aac1da907b80282a6e707ecc181cac9a09b41cff012a92a0bc44a19b418b60ff4c28a86ac72c06981c8018c1e30068e018a16e6066903f4aa8282907ec81cfa133073d8021cc9c10097325046063803b660e0172652b0788660f18ac16dc99fa1bf81da46240e306ed01bb82687200ec8548041cf9c85d62b0404a34a106f944843e0c0a285a95c941a396f9701e29068c4187a6bf065f43d8a8c282007bb81fab06ef4507df0406f8c78261718ac1062c96c41e2c7226a7854c62b041bb50778c01c5266011fc19a1b4c973a05ed01833a5c972a04187f56b001ba8063981831073c9af660f58ac100b843e19adbe8197a7bc985d62b042d81ced23b011d91e03b5ad11077f8197227807fd41ee3077f01ff71c1eaf0087527041e25102003d0206fd85d53bc04730f36b16f466f286c81d7306fb41c674ee06d941d63 (cond (Nat.blt j 33) 0x106306500282c17477b33c173175341b2d060901ce306ed45a893ac060dc2837078fc1af32828aa068ed52a086810eb5418048f0193b075a4a0eda538054ea0868107bc049c1b3b07af41bf5078b57d41aed4ce8ed4f18ac10b54318052c90c5d82c1013accd05b1dcc5ac57fcfeda969041df816172806798036a1541077fe95358ac1064b01d3e0139c4f9c942881e6f0678d41c206d941e77066ac3062e48079f41e6306fbc04e632f1667240678018b753f5a6060a968819e8078a01c280139539ccb850a007ce92201b3307be84f1c8c1e6d06784b9c1eb30a0a41b2f376614824196b430a050dd482810138458538cca8e1386ff07c079a419bd0a1802862063ec1e3db43c62b0427616bc5667360608c1824066f95b018b1062dc1b6e06ca81e70007d52fd3844fdd9cca8ca01e81f343001d0c84106cb01ef30054321044d1bec1e65066e4afc1eab0a0f83dc1f7806fa58e08d41d003b6e881101ea0079b1d4e58ac106ce54d2eb65d68100c892ec1ffd06c8e14a582c1437521a04c5d482810b431080404b44b673c2ff1362fd7c1bc1e3c12b0a2d1ae01a64062b41a627250a2d81c786f2066c0ad81ee70a0d5cb0707dbc1bf206f818bc187106fd818ee22c074b01e3006b65bdc18ec0097327060ca582c1441b7652507baf21f58ac172b06bfd05cc82810b5410804ee01e3f 0x1076b81dac0b71418700d6e5dedecb29798ac10bf0a707fa1ee01f705b50718dac81bfb0e70170a2cc1eb207ad01970ca5d62b041c73071c58941963064e418ec00df419f6068d81eb00a85a701437c1b3071d41fe67260ea7b5068e41a350718dacc1c67061dc2c45c97edebc19790b2076a405340a1a14c997ba51337b1b2068b8cd070a1f08175285e4196609c943a5ed01a34065e018765fa171014cd22f97b20b8068d418690a80818e83297ab065fc037b37945c98ca41934a5c962a057fc060286452e1ae54ddd4c1ed9a294f01af207ad81a2a3302dd2e58e8107bc480a1c41b7700d865007fb594a4165db74a045b41f819214f8fed85290419797ae06984193d068dddfc18f52f12f5222322060e418e0321075f55f321798ac10028607af372218b41d2307485a881e277a8073ec2f80414994a1236f38dc40194c84153306ba41ead06884c9dd2a58e810075435041ee707b9419e7008754004286606db01a22064f05841d818f9078881e7e575068e9ce5de1dfc193a6f80a1075e00181f6800a1a0369060c40294842e5486010093651f5008364069d801c1a2f00607ab00141ee10043611fe00307fe00082866005dc5d4cf85b0f060981b3106cbc1ce5071b41bb706db5be4b3ae060e4283907bd81e6112d06bd41aa506d84454a832a041f27066082c01ab406ac81b62))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x13e66bf07fa1eec1a7b2a9065d04a81be707cb406fc66427f264233078e83eb2174cac1002987e8f8d5f01e7a0a18c19b236200dcb810447fa0a1c01cfb27a07484036e1dc126a5f300b874005ff01f270a2ec1be1135565078dc1aa5065b003e10a2bc2882807d81f5ff81dc1e0efd5e02861066b80372a041173072cc1ca16f0324064c85d019af2ed67b070b41c3d0b96308049981c41b386fb1a207bc01c66079883e41fa106be0bcfa5fd8ec12fa66852206b857c5abc1fb61262f4a4c932a0418aa07bc2eba5d681069df2b64ca810097527041bb90eca218041c320659729f996c10ca721804007706c1eb3b41ed7f33b60a5ade993c8294c860157876e06cb01b2006c9aa2e58e8107be5cf11a836e952017b9065847b11c4197a066801c6606ed81caa42eb5d873a041c79065ed59ad7260e81b5c873a044b5c973a042c826bf064841c28076f01f7d0b400197507295f903ac1dbb076e5301fa8197407290ca8ae83a41c6e7e300785584ea81b558c1a9dfc3f5d12756f7657b97e5a4b963a041b2407ba01a3c3621b50c1e680798019720a0ec385f881f20767853c62b041c7507a8c006853e5603a73a87e63a9124695b01b2207b981aee064dc1a3a3606c1ca0441b200a40075323041bab30b1403fb58c1ed8fd6b07b67f5ac1065b8a0018ce894eda7e13a4065c4ca003fb59c1 0x10018eb738012b418eaed9fc6b0404ab06ad8016b06dd4016a06dd8016906ddc04a47f7004f1ee4013b67901284594d9404a016487b964a0404a1d96fc3b040062f0ecc013f0f400ac88dc013327500ac0a9002af954d62b04012f1f500ab07d401322ab654d32b0402a96e5004bcaa19530cac1011bc4ca96e58a81011b44c0cb8012d46c063b4046b12c06588046a12b74a962a040468129064d80467071a00466071a4027c46506580046427b27f0118c1c6801188193c01185a8c0277672009d951d0ca81017d84f800fd072ac0061e81cf0001879073f4043b061e0dfc00f1061dc8d8026efd954290400f326cdc654290400f11fb003c019bb003bc98c0061bc1daf010c4186e76100186d0789400e566200391ed800e363b0039da8400ec2b2003902a50ca010038c69005be063d005bd0648805bc3bc016ed69c05ba066bc04227ad01084197301080dcc03ff00d96350400a3a402618cc1002e05cc00b300d64350405ad7eb002b079c03f45b9008a859805ab00a52120405a900852120405a73b5016985a805a517e0168828df8180c1ce406a88283d066d028e219dd402e9d50101689680fa48802b0fa028418287be069f07d4e89b881ea01ddcc1aa2063906fc22ac104dc1cac2f8002807fcfa02a5dc81aa10638c1aa70a0c9fd5ce4207c001e7e2647fa0c057d0a93e557f07e) (cond (Nat.blt j 37) 0x41d6c0eb07de01dd8e40364c881072ec36e886010b77fe0622f10a4ddff08004943ac1fa712406ad418600c3a0ea01f7707dd419280f8060f019ec0a50ed12106ec419e607eac1b9fd09c49d0183006084f07ee41836060dc1873430075bee324ca81001ab307e94306a36b081c79301926067a8007d906069e43a91b028819e9003e4183c07e9c1a390c0358c80107d88407be03a028019e746a069dc5cc1baa0e7001dc1c75067801abb0e7067981fc00f42429710a1d8282807fb01fb8072882901c640a7901ab20a3c42c42941aae06794183907e0e606ea8d9820761c19bf07e9000b006ab4183806ea403258cc10f40a9f83ac1f3e07cf01a7300fd935041a3f06a8fb1bf4ec106096e3b19681001841e03801aac07006e7e706f060bb2bb65681060881fab060a41828004e03b01b747ba0bf0a38c3dc32d0ca010db4328043ad0ca0100b74330418ec00cb74404036e11010a38c03add10156d07116b0758c287e1c1aa3076cd0e460818f224dc828210b20a6d41d08bc2e41f3106dfc1a660002e9d1010a2c82a82801d370b007cf41bf370d5fe0ac7ab0fe2223f007fb42d018be12000ba756043aadd728ac100f0f00b5076a829c1f41bc8074d02b41b7207ce82c41bf064a1ff0a9002fc8ac40ef0a4981ecf8c016b1a5005a87d801691ff005a08d4016d270005c4cd404af7ea (cond (Nat.blt j 38) 0x10fd0fe0a1d81baa0aa0659c18e2061fc1a2b0ee0e4068a04b039428c29311380ac2ee061a02d8186912000206bcc0385209443d9fc44075881d3e0ed0a1d01c3a0a80e70dba438042e90c6010ef0f10a2c018380a99c398182e0ea0a4cc292d07d0e106890018d12c07ce43cc480706ddc1ba10a30b207f94287d3340e8060c000c3d40081f3b00212a00206bbc007fd01f830800720c1f3507a0041c1ff207c1210b777c074e01d340f30e30f20a1a8be41c3006df82f41bba12307ee81f42a8187407cc0193a124001aaa0700be07cd5cfc1b3d0030ab940102e400c2a7b0020aae40181f301200a0881b3807507ed01ae60ad73a078e01fec0b90760fb0b12f30c4a82ab406ab02f81f7606cc81fc3a9d5201064cc1d8186d00407cb81b360737380b70fe06b901fea0740f90af2f10ea8548041b2d0a1bc1f2b1200f207e8c1aa4064d5d2a18e8107e064981932073064c03e41af80b3061d428600b6003c44982a6612340287d0ba42b19aec1aa20097430041dc1bf40a0f81d82aa112b0a8dc1fae0a7c828e707dd82cc406af0807f983b0186807006ed82a4182e0f5323063e4498bb418ac131073883bc1f7e07df3b23d8ec122b061a81fb7064a41879436075d61f24ca8100c0b60a0ec29ef0b00074324042a7d0a38c2a610a1e01bf007ea82a2f0ff073069f43f83942ec2e01d72 0x40083605370003143ac01419c186a0055082fe004541aaf0051340060fe0060818093f100707dac0182abb0070a0a401828ae0062d6baec95a0401480e10041c4840142bc014e0e4005210baed95a04010f0031280021260030933d128b075901d600ef))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40000008f0402ea58c100d00ba7630402c02e9d84100e00b97610400a200b87630400a000b876104007e12a00a876504007c12800a87630400818000790760098765040077074009876304012700cba5704012500cba5504006300a985404006100a98520400f900a8757040068009875704006600987550400f700d96520400f500c96520400f300b96520400f100b96500400ef00a96540400ed00a96520400eb00986530401802dd950100400b7650040000002f04029d940100390032e91c10000000fc100a98420400b900a8745040200261d1c100600987430400b300a8733040000001f040261cdc100000003c100876330400af00965220407c0399094101d00d64250406c0319094101900a64250405c0259094101500864250404c01d909410110064324040480190c501001e8025884c1001e001948481001d801948401001c802108481001c001d08481001b801d08401001b01b80190848100268006906b006421004006700542120400650054210040065006321204006300632100407c010c858101d00432130406c010c844100f009620504034025880c100b00962010402c019441c100900641070401c018c41c100a007210104020d006210504018b006210304010014840c10000001fc1003210304000000cf0400002fc10000002bc1000009f040000005f04000013c1 0x4026ff53210904026dd53210904026bc53210904026965321090402700fedcb804026e0fedca804026c0fedc8804026a0edcb880402680edca880402660edc9880402640edcb780402620edca780402600edc97804023e0fedc5804023c0edcb5804023a0edca580402380edc9580402360edc8580402340edc7580402320edc65804022d0ed965804022b0dc96580402290da96580400fe0cb86580402280fedc480402260edcb480402240edca480402220edc9480402200edc8480401fe0edc7480401fc0edc5480401390a985480401f50a965480401f60edc6380401f10a965380401310a985280401ed0a965280400e20b8652804012607653280401e40cb42180401e20ba42180401e00a942180401be0e842180401bc0c842180401ba0b842180401b80a842180401b609842180401b40b742180401b20a742180401b008742180401ae0d542180401ac0c542180401aa0b542180401a80a542180401a608542180401a407542180401a800fedc40401a600edcb40401a400edcb20401a200edca404017f00dcba504017d00dcba304017b00dcba104017a00edc94040340372e44100d00eca950402c0372a54100900dca9104050036ea4c101200dba91040405ac032ea54100e16900cba9304016700cba8704016500cba750402002ea5dc1004ec02ea1c410058003b71981) (cond (Nat.blt j 3) 0x100bbf2e1d8e4100bb4de76a1d8e4100bacba3661d8e4100def72e94e41008f8de72ea54e41008b72e5d4e4100dd772e90e41008e0dcf2ea50e4100dc72e9d4a41008972e550a4100ae261d50a41008c3faea4241008b8da772ea4241008b0d9f2ea58241008e3729d8241008d8d8f2e9d8241008e7725d824100ab7721d824100aaf6e1d824100aa72e1d824100a9cccf6a1d824100a94cc72a1d824100a8ca83661d824100b97b6590241007d8cc72ea4c241007972e58c241007c8cb72ea48241007c0caf2ea44241006ff2e5c424100bebfb58424100be3b658424100bdb7258424100bd079aea58424100bc89b49aa61d8424100bd7fa48424100bcfb648424100bc769c8424100bbcbd3f988424100bb4bcbf588424100bacbc3b588424100ba4bbb7188424100b9cbb32d88424100b94bab6988424100b8cba32988424100b84b9be588424100afcb93a588424100af4b8b6588424100aecb832588424100ae4afae588424100adcaf2a588424100223900ad0ae46ca6188424100223800ac4ad889e1d88424100abff548424100ab77148424100aaf2d48424100aa7d948424100a9f9948424100a975948424100a8f1948424100a87f4c84241009ff64c84241009f724c84241009ee5cc84241009e7d8c84241009df98c84241009d758c84241009cf18c84241009c658c84241 0x612a5c681012a21690868101299d690868101291ce90868100fca1d2586c1012814e1086810069550dd86c1011f14dd08681011c18b65828100fad1de1daa42c100db218ea42c1011ce1caa42c1011bdc86a42c1011b51c9886a42c1011ad486a42c1011a6086582c10119dc86582c101195486582c10118cc86582c100edced21da4c2c1010fdc864c2c1010f51898864c2c1010ed181886442c1010fd0e486594281010dcc86182c1010d4861d428100cc10cc86194281010c4861cc281010bc8618c281010b48614c281010ad485d82c1010a4c85d82c100da905d9428100da109485d942810108c85d8c2810108485d4c28100ffcc85942c100ff54858c2c100ba3fb6ea64100b9bfaea5a4100b93f6ea5a4100b88ff772ea5a4100bbbfb69da4100bb3fb29da4100babfae9da4100ba0fd772e9da4100baffb65da4100ba7f725da4100b9cad0fbf2ea5da4100ceffb61da4100ce7f721da4100cdffae1da4100cd7b6e1da4100ccff2e1da4100cc7b2e1da4100cbf72e1da4100cb4ee7faa1da4100cacedfb6a1da4100ca4ed772a1da4100c9ceccee72ea1da4100c94c8bfa61da4100c8cc83f661da4100c84bfbb661da4100bfcbf37261da4100bf4be89972e61da41009c8eb772ea524100eaf2e9d5241009b8ea772ea4e41008f772e58e41009a8e972ea58e41009d8e8f2e9d8e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1329b7d864a040327c5d864a0404a65e1ba9c64b0405bfba7c64b0405bdbac974a0405bbbac754a0401eb85a974a0405b187a964a0405af87a954a0404fe875964b0405af4fc879654a0405afcbad63b040472ba9d63b0405a5a87d63b04046e5a9ba9c63b0405a7ba7c63b04043bb97c63b04057da87c63b0405a1ba4c63b040435b97c53b040462a9b873a0404e9575876a93b040573874a93b040571874a63b0401a784a973a0401a554a973a04056b87a963a04056987a953a04056787a543a0404b6875963b0404b4874963b0405654b2879653a040563849653a0404f3c64d92b04053ba87d62b0404aa987d62b0404edc64d62b0402a0b5d862a0403fe539ba9c62b040537ba7c62b0403ebb97c62b040533ba5c62b0403e7b95c62b0403e5b94c62b0403e3b97c32b04052bbac732a04026e54b862a040521874a92b0404ff873a92b0404fd874a62b0404fb873a62b04013185a972a04012f84a972a04012d54a972a04012b83a972a04012953a972a04012743a972a0404ed87a962a0404eb87a952a0404e987a932a0404e787a432a040436875962b040434874962b040432873962b0404e3430879652a0404e1849652a0404bf749652a0404bd739652a0404bb639652a040426879632a040221543762b0403f2547652a0403f0437652a040466a64d91b0404ab874a91b0400e1 0x1682e14860100b874404b98cfbb658c24185a962a054c32f66168117d0ba8538042ea1520184a962a0615258ec10b873280614e58ac1b5ca84a0402d50d012b50b532180406e3cbfedaa0405a6dbafe9b0405a46bfcbafe9b040575ecafd9b0405a0ebafd9b04057ebafed9a04057c6b7cbaed9b0406b6daedc9a0406b4578baedc9a0405766b1cbada9b0406b0baedc7a0406aeb8edc7a04057eda7fe6b04056eba9fc6b04057ada7f96b0406a5cbaed6b040568ba9ed6b040574ba7ed6b040577c97ed6b0405ebc87ed6b0405e9b87ed6b04056cda7e96b0405e5d87e96b0405e3b87e96b040674a9edc6a040672b8edc6a040670b7edc6a04066e560a7edc6a04066c5b987edc6a04052eba9dc6b04053aba7dc6b040665cbad96b040528ba9d96b040534ca7d96b040532ba7d96b0405abc87d96b0405a9b87d96b0405a7633a87d96b04052a637ba7c96b0405a3b87c96b0405a162da87c96b04062fedf965a04062ddbe965a04062dcbad65b0404f0ba9d65b040623a87d65b040625cbd965a040623c8d965a040621b8d965a0405ffb7d965a0404e45ffba9c65b0405fdba7c65b0405f5a87c65b040564987c65b0405f7bac985a0405f5bac975a0405f15f3bac965a0405efb8c965a0404b4a9b875a0405eb5e787a965a0405ebcbad64b0404aeba9d64b0405e1a87d64b040) (cond (Nat.blt j 7) 0x4186e369d281cbda74a072e369ec15300cb8438056dc21cc8601438752a0402d0c90173a962a06d369ce8100f84eac3fb6e2010fedb58041fc3854a4dec6ad6956a4e8d4b4194edc4f403f2e1010fcb848043f2e16014b047046207200ba8420402ea14811bc4a084a961a0616a592815bc00d6525043f2106015e474a962a045872369d28154a962a042e9d0e010ba54380510a963280612a58e8100d63250480a975480504a9d758ec14021d4ca014b54f3d97e65b047b8d974a05d0e58ac100dc419c2a53c4fdcb8dd5258ac12a6b8d975a04210c860132c4be0a973280765f98ec10018428d74674eb33d16d56b3b11bf365963d62b041a951d8ca813330ba75480421d48601a75d62b04047a4e53371673ab1b93eb2bf00b8752043f2dd601384ac3e72df65ac10fcb528043f2d4e01383fb6a20100b76440552dd8e810b7632806d7658a81b5d963a055c11892c08982c0b0b8743806d769d281743a62b04036c4b632813840ef0aa112f250c06e37237c1aa4603f200ed965048c5616d431499519dcbe55955686cc2ea10e016cbc870fcb5480552e1ce81b5d984a04150c8601843962b04010198da92b90cb5d64b0615258ac156c00d852acbf44b4dc45fcec49f52b4cfd5cc3fb2d6010fecb88043c4cdd0cc3ee1d60100b8754042e1d4a0166e22200fba8404b844f42e1c8601 (cond (Nat.blt j 8) 0x4fdc02e191010cb5218059a4bb43fed7698a817aa56052a1b0d84e92b06d761ca8133600e93250761ba4ec1da6e93b042e18ca012c1a2d7659281b5d874a0610aa42c1009643504be8a996914dd0828107432180432d4c201843a62b06d7610e810177c02d5098133d07ab4d963a06d361ce8157b2f3547321a04007912f13307b0f913b5a33f52256234692773fd52d4bf703bc8edd4ff63d4fb0a5142e848c0398c8013ec3e60bc0ba7218041ab69f8cac10b90e90b8660010d41d44ac4bc3d44dd8653dd5fc3ad3edd8488d89f69398ac13f05fe07e1e0694a12e88d98e02813a10c01d41d994a43703f80a527c0a778195b0ba7538042d8ee5b71507c0f01203832d4ca01b5da83a06d7690e8183a962a050ea58a8114ed82e9cca01548732a0769f98ec16350be01520c86810e40cb541806d5358ec1011d8d88f894c9d82c153a962a042e94c60148cdc2d0c82010f1322b5da84a0432d50e0100ffcfa5f0f90bf12100ed9630403fa59414bf0f35673b95e70b34e30671a946d3393e10fedb4805d4f04b04a21fe62006800e652504c0ba752804e802e948601da5e62b041ec1a40398c9416250e50650e285a963a041981c4cb02f81cb65f98ac1074cbda54a041c832d0c60137bb4da53a04214c86012b300eb08e06f16d9d6a5868175a962a05d6a58e81da7e65b042e1d4601 0x162407d018bdc841b41a52fd8b53ccc851fd8fc6c80258c9410691646ea018ad1f4ab41b1fb4191aed2945a002e9d58106d62c6fe06a0664bc5303fc6723281b100b87340519c2e0c860114ef8310c8601c4d963a07136a0e815af0ad01899be01901812d98911d98d84a821a91280616e20188d4a4ff5fa58d5bac036588c15aa26a22cc5d963a042e01943fb14e0154ba62a041cb17a592816bc01d0954a51c04b25fc46e67c1721b4305a15e03f08f96994e0ad1ad83f97f9bc1c619d11d98803f6e1201483de16e9d28117f6be6a80fe0fd1201301211220c4b4ec39950ca411320e4017e9bb18517e13f8fa91c90d97a028829004ad5f716d1af1c58d5cdee49ed6851a54ccabdac43e402e9d0010fdb74804dc57ddba554529c9dd3ecf9c5bc5c05d10c5a945cd01766b3179cbda85a0552e1ca81168161376fa616811a24aa0115f14632734f73e33eb5f576723b2392231fb0fed65804321d4a0175ba62a055a90a83f6dd6017af0c8521805485ba62a043f6e160100edb85051c4a3f2e3592c16780da98cb83f6d520122712d56f015ed7a1ae8600edba5051dd7953acefd0dd7df176a128116956c1bcdb7e96b071761d28112532e678015cd78539ceede9d0cc98cecd29c1f02e42e02dc5c45b51cdf2291f51eb0cb8758044ec2e1d4e010b87548042e990e01cbfed8a072e365ac1)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4495521c8681543872b052d91c01c849b136e0e812406764e8445f5e67876a07a2240b60b21ec22e57c470060f1bd91a13c19e9aa1ca1c905f8d397c818381762fa2b86fe30183e32e55cc04bc5e04c05ec5e57b81fd6060d84c83e46a45850c9d82c10fe1ae0ba43180717690e81c8da43a050a10c5d82c10c83208045d9f83ba72a045cd0e43fae0e017320db853806e17992c1019b5cfc2ac29d9bd9ad5c519418316f9c8da64a0403b699415e54bb6fb1710680672b300854330403215101019992e0ba0e202995b1180182c66a52e7e03d05e21dbd0406527827000c8744061ee9928101995cdc19c7c428c1fc6e47ed98d4a4cdd2d52f599c182b2fbc8d964a05bf03ec7885903f12985956e838b69f98ac1002819814a1ee89296f12c8b8880db875805985ccc18c7b5afd2e440feb848048e179bfa58c2414529c5d85dc498056243684b962a0612e98a8164990063b72d7479c1e41d53ad8e54fd0cdffd2acaed9ac1c53841e85d81ec1f1efc3fad960100edb67056cdfe41c1b9cd2c1829596fd6a49fc9841f48bc284707b3ed0ee65bd41d3176592810750ad3a20b843180717610e81422964310904314c42010055b9229633725546fc18235a36314f732553742b6790dbbc5a536270e00ae2cdff1361ce81018c5c8c1bc1ad3858bd3d5984aec1b01ba12a4ca8132407a0a307b 0x48e81c81e46f958c1cc78878c9fc3918dd8cc7b86ec5dc4f8590bf46982e90c2010670681f3543760b041a46fc2a06f528ddf41b4380022e2706b85be4b2061f94a8ce95e9d89af018aa66262c2ea2e200d9425043767765cb8d94b041c83dc1cc063d0f52f56b563f2bf5bb4af6b92ff4a75273372e70e74f10ea0eb1462ad060ac3998c4187b0f91c321d4e012fc6b67a80b8262062998998e8d0f05666e607b0fe0d4ebae3e5ac10a90a346916a0b57710f00f207e12a3ff07f0a04a10a10a2018e83c8bc9ac98f0af16e12b1ad8bf1291490cd0b903913b839c3a0036e14010fed85804aa0321d52012f75753a36e16f700edb81043ae1d601c5db84a05da87902b80298c94116287ba63a05180321cca0107a0a34e701aa13e8ca96b92881c01a93098c98c0ac8a881bc1ac053d49a9d3e4188e946b8ca41bc1a5aa5dec2ac8d439c38d4e5bfdae5bbc8b068c7d0d0e406a0b82e97652a16231611b00a45fffe6542904d98b22a1670c5dc217a182801989013dcc9d3fc5dd0ec5b86f806a44f61ab3267206a86a20ad1b00c85328045b72369d68101a8ddd43842f5a8569d1cd3cd3edba42e8c860107a16600a7327071369ce81131169c4da53a044e84f12e44ec067c4ee6f467e7700bc0b852e1c885976a12812bd6ad0b873917f0ba54180550ab5f60773f63780625a046c4f46e2) (cond (Nat.blt j 12) 0x12b542e1f11730a93218048ac8708807d55ec88dd4e58ac120d8932686f06ec15de16a16f099da2e606606753075a960a06e3654a8153e0cb82180400655aa5e02345cb9b25f596c12250dba848055d03b6e120133b5e5b4ca73a06d3258e81b4c983a06d325ce81009832704a0d048d23b0e50ba8218053513fd501b61952200dc953040254c941b4c953a0401e51a05762ea2bc766678b4c753a071d758ac10365fd96c1973d62b04aad9cc2e8bac05ac1f22ae0ecb84804cbc3aea12012b0baed97a072bb65e81b8ed97a048a83b2a12010b3ca7d65b07aff72a81fdc960907727d96c14eea8c952a04017fb658241ed9f65b053aaa3654a81015f1cb9be1ba9ba1b99ee95814e1d99cf8da08f09f84984895e03a867c75763ca26b23306c12320ca1e907a87b01882607fcbe06bc6c48814c0998f9040e01b70691ba015edb94e537249a88c9cf5b9dee44944855dc1acc9dbdc489e8c7a47ac1841b17ad2ddcb401d509410b85201a20c20be0e006817716c1aa1721a5268015e5b8d4d4f85bd5b95edc48c3fd5d4c1c9a0481e857a52d54841805b869099c06e253473a6db91ed839803f6e8c100feba7055c091099597aa1281143fc3ec5fb6bf9968163601af54dc652f06294dd5ddc6fc02e9d1017641e16be7b00e000fdba5043ec3dd7852d418a173b4ad6bf6ed76d76b769 0x15eb0ec0d8752805521d4a8162f416a467b324f9d884d9fb6bd96c173848369d520184da52a049d03b610e012b527b7a72c00e342a06090187a6226365f42650b42780cb854804284cfc9e4fcffb658e41730209c1e90ac806250e063b4273d784021d48810ba85280470669838002e1d141060f1ff97b1d80186c7a807c3bc3b672e3272a42ef0af6c3b69d20127333d1c988aa0377f7732ad2ac248f82bc2e42e1d4e582c10a05ba001bc8017f98d02e42a5d4a013ff7f900a960405a8818667a20763b63b07280b43212e90a926e3386a0dc96309044f8dbc2affb58c241975d63b04a95ddc1a42d0c8601015a5aad9f4372e1201018d42c15065f01978065e8f7397377b33e56f34ab00c6325050e91a836e1d2012f200db984041822061d083f41b52ed754a92b047b96b401d484c14ba6a8562b4c873a05ddffb6a424167e6780eda75805ef5b8e1329ca810029818b1673feda96904025d80c156b5a560b903b6a12013ae017f4288d7e97e74f138b903ae1ca015a800eba8404d8ccc4037194c138007e5e36bf00fed6304014c848106406500dc955050992b87c63b06e3b69e8122fa73d62b04900fd65705be9bd00194c9414ebb4c653a05800dc6510725f54ac1fed6509042a5c86015780003f194c100fd65304e8ca84a952a0405b15e706c7f723b0628ca98ad5ec4ecc02a58d01)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x10fe13bb8c974a04cd03add0e01b8c743a04365aeb7fd6b04377c00fbcf85df71d358ac101afc196013a061fdf8c183d77d7e14a16418e90edb98804192000da96705e9c1b0e88de18e4029d80c1732feda609042d0067a6b048187a7be060e019e24b2062d199140608019fd062b018aa379b8c964a05cb58d44d81f4adae31d528119ce01f803258cc10eb962804ecbf718c2412faff7268101aa418737b7060c5dc51d4186f065c4d7ff2fb2fa3260a07f17e52ff0a9532806dd718ec1975c63b071d758ec10eb754805ff818603aec95d63b05d3254a810feba88057b7aff71e810fe0018697ad0609dd9c19b14a10628cbad8cdead1ac37ef43b2b20eba74804d8ce91089706e061e880048819ea068a818b9062ddbb59858e58cd6e578c18674696237ab7a96311243622a4060950a4021d5101064859d1d46a42c10f7763061fd474ba52a0418760edb74805076d2e51440defd9630904de8dd0ce80463060f4ba4aacbd0bb5efc00fb660062c018607a263a6e65b25fc27d0f20eca74804b91da508419e25bb00a54250402e951010619418418af62977b43ba52a043b6d0e012642ea183b690e010cdc83b65d2013310e236b003cc3c03c56ea93654a81003c58a8b2a4b4da52a04183b00bcd08832dd4601004b84c62b05eddadcfcd6b612e94a81003a90c5fcc182b5f976d066c99 0x100dc613044d056ed43179df59ddcfc1a787a16b11b225ba419a3061ec18bf069f8ea03f80318c541b84c63b04192323613101bc86b5ca02b0193c551e91804c403f718416e942d77d6ad061dc197f7efb87c62b04021d48010ed068cd3fc19274fd063e41a7247f61ddd9c53b87c64b05ce03c86ac036e9cc16e1062dc1831060bc182b6b74bdb87c65b045903cc03718cc12819c18fb22e13a3b812433da85d63b0441780f2376083cc4a006e90619da9e5f594e8137c01b9c689bf42841931291dd076f66906aa9dcda8c3add46582c1062c05fc5f4599a8039cdc859c5a43bea3654e81328751a042ea0ca01005f5be10c1ef8ff80261d00150026109c116e63e17916016217a3c3e418f012f01bfdbd5afc5e90b5eec1e419290edba880474647bc068893b818f606985d9998002550941060064fc3d0029d0c815028d7a9d0a582c139fe45a45d0292eb6552810ba42080406b81736ee7e2068801c8183e061901a3b062e12e93c002a591017fb7f97f5063c418e1061d4ce5ed55dedd318ac16018e674ed41a6376a6721730ba087543805e543c62b0550e58ac10629ee325528100dc951045a8512934d80cd928cc22a83a752a043aea0e013fd13d7ab974d62b0406e36ad061ec183d3e9943c62b065d318ac10610eb9438042a5d0e0159d0f18ac1dc7f65b04187901ee1af09b41963) (cond (Nat.blt j 16) 0x46f83dc3cc3c8077b7657f17233f9746843fc19af0a84f50ae7ed4ed0618d7ed559b8d706aa55cc7c81843ed5d4197d067ddc845a418eb00dc6570418a6061f99c99c1a065d03809065a00314c801fdc6539077194c241148eb9fd6b043b4183adc975390725f58ac17241a901cf57fded46a1c8c0062e018b6062d16b325f54ec10eb97480439ff7194241dc6f53b05c80301db47c8f1730f1066841e939c281efd2fc18355ed1c86b52419a30ed2c18bd0679c41a171bfc193bb8c632a0418aeec6f53b04073476a1ef06790c0ee065f81dd2f018325ec7e06f200a7320043ae8ca01062e13881edee9ad05b97a03aea0a0100a982005ab83ae08601b8c952a04197a0e400fecb405ba44c419bb4f116abad653a04186e3194a81062a4eddbd42e84cbfb18c2410be0bb062e80729067b5cfc791ed5b9438c18af066dc197306c4b10609da6c49c1a6d539065854dd2e41c9dcc02618cc17b00098603044adb6fb475467598d526b70652403725c410a2064d86818c802a6100113e16a3594a81a8d653a06e1f596c11a21683ae6ba1231296bc6407371bc16b19ba5ad419251a1061e6a358ca810c06ff1ba76b1449bb5bd4ec16e2061d85a4192297d652a07fb594e41006d9e9c48c4165ba7d65b0520a753280406f86e06ba97d632a0458801b172c0b00658194a660563047e4647be (cond (Nat.blt j 17) 0x1067a44881a211b55a10e847a53573b1b86f11b201ef9df88e41b250818e2064f0187c1ab063801b2706ce470c4dd2e840f6138067a04841a2006490196806c850c469c2b06a819ae1a853816d73a1a4060986d5db13a93908edc806f0b8407b37bd77d23806c90600a9742044d52e03ee9d2010f30689c02e5d101134067903f419fc0bd06480196406bf41ab8065e9ad1ac9ab041b15207684e64e042d1a3061e189069869c02e61001066b4af06dc07ae778132067882ed480187606af16981c08941d0d06bfc60f00dac80194c9c142a62101dd9eb04130067802e54982fdff9be0b1b61f9063f01b86c93f8187462c0660676f406806906089ccae31d4a81067844ac1a48881ab95a3065fd8d569419ad179062e418b7062cd597b27d96c120f4271ec0e801dcdea44b419bd0b65230bc7fb6f5206cc7d818f906b1af4fb061c58a418c191bc419419888039418ff06add68c19ab0be5a1065f58adffdcbc5dd4ac187f009742705a803a1bc818b6062d018b00648a0e9c868184a721a055803ae0c6010eb84180612a54e810e842001eb1db1e8849818f2066d82bd3f02d5fd1bb81906a13d0186a62271d6ea79f12206ac15f019a46247b67f8728170067e83bdca9a6d6214c06a6e5f596c1060c9ed65a043b594a0107e0639dcccfd43e030bf749632a0418f8062e83f00383b25d201 0x402d50941068ac5901a630659c02e151815beb8c654a05d00654370449c193c0619818281f51f676077a1226bc73e3fb5f84bb067e03cc1ddd2a54a81469064bc6f51a000c1b3f006542505ba57e419f5009d5ee818c5d019607c5cd3d9306d9d0061b95d1dd818e61be3f7172526062d8213623207d22422577c01fe5ee49d01b3c173064fcf061b5dd49d8025d5001061745c53d002a5d10106784fd1006d915c418e316f523062cf25358ac100c95400419a9063bc19ff138068dc7b06d403725941062c99a9dc8ef818220a974180419e322d1c4a7d653a04193043e43d1b977c776a7d652a04ec4026b1fa0b073e7701e984a921a042e104201003882b0031948c10ac6b81e50a801f85fadeac998406ce14405901abf165067d44b81a2d0ee4aa066ec2e10ca0109d99da12952c56b18c93d82bd5b878007e9069bc99058c19f312c068ac1b2c1e1060fdcbdbec18310619c6f16ad7f4788db10c518418ff01fa01a6e26306af0025d91c1161067c44a81a292c18eb063a55dca1129819b71bd5a90f04a236a4a153d7636bd6f90b85438046e50943b6a160101ee9e9081c3471063a15d0196206398d244f53804f8192a060e14f9d80037258411a70ec1fb060ac3fdc9419b31f20018e60658018a063813c064a00210c941843a92b042060d02d5cf0fc807bf23a0638d5bc18e1139))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x114192e5ec5ba0ecb54804faf2fb6a281b5da72a05fd40060d8aed0067a94854913d42060f0ae1489398fa00537283060e54c402b906ca419ea060c8a5ac5232b62af5367f40fecb48040060c8adc183a27922e27720dc53f49e14813c4032614810ec985807fb2582410fec858055a89063d0ac260f58ac10ed98580400648418ff5b15a3065f400c1bab00306d9c0081b680018312ac06dd06ac1a3b066ec1977174069cd8581935066bc18ef6a72876b91670668445f313a00dc963056996a97b92e07f13acecc7e5eb1c99d881ac88e152a4ac106b001ab41074c1932066b018ec06dd47ed8d09808b9506cc97f019f807d5be064b019300771a8066e01b71063f81876060e0899dc1db9ea9bb00254c9c144aa93a99b51c90f91f1cea54a8147f1f52630a0010064bc19a9063a41b2f5f9067d56ec1b6e0075423041a241a56245ec009542704187176b00d064b019a606398688196e1c19f80c3e440087420040060981b7315d067d8b064a96d819281a0068c05a41a681fc797a1e89384006094a80c06bdc1b7211c66f0658ca064a419a30638c19f5984c62b04196e5b47ae064981b45f81a2e16706998196a061e15f83e46cde807a91c0186c1fb421849632a05d9419351d1b878c0060889f41aa806dc41b322470649819a0063801b265f0067b01c56c81ac1b6517c065d818fe 0x55c365fd8ec15a900cc4298187232eed9f63b072f65d6817f843cb5d932a04032d06cb41a3262606ba028d8b98b019fa067e01ae6063e018b863a5fc531060f9fb1b99094fd03b6dd6012eb5294a83677a77bd84ba63a04210c4201522731a90b0419e40cb731806df658e81001ecc999b549401d508417660087421041bfc065d41973064ad88588d7f49e5b067bc1835063bd7ccb8df8cec00065e8c8c1bef06ff4192a27866a068b01af642956700b8742042e1d4201560617069d8b060c9688c22459d881972065c0196c06cf81a265fc06893fb64824124627878f7bf7bb46df698a8173233a0cb720806df298e810b732180402702740bca73d92b041c50f02e150601001b4196f739065a41b35067ec19675f30658c02e190010edb648054e41be206fc018fd26b067fc1b71008732604426e0b65a206ccbfda8a042d002e1500152676e62026106889d00bc97d49a907b17ad00dba6104037298413c01d480413b687ca62a04b1dda4ff08f032d482012645fa067f0006106bc8bb01be6063cc9841abf0eba758055b036e9d6017fb63152952d00ba75404fbc1bb5067c8ef14ac3b6d5201007321205bd8e90e9481c029d89c100a732504f2337604b00a54ae701934064c17817a02983b550e01edaf96b0553698a8100b85df818fc23923a0152e0067bc18ab77d203b29d601) (cond (Nat.blt j 21) 0x41a790f47e3063ec1d8cbd0d8b98183d009732704406f9c1aa606aa018f00eca858042f418f7062dd6f6d765ca814a200dd0cd8cdc38c6d039018b5003a018f8063b81b7e373064e8eb0bd0fe8b9c1b3a06789ae15a402a5d4012075f32419b576d7a142f063d55d01b6542e4f55b1064fc18a92ee6232ef06a8419b3061d50c045ac0e91337655b4060ddead4f43b6952017eca5d972a04af818b13320e00bf0039018ea5b25b812f7a4a85c62b05fa41833068ecaf12cccbb29f58ac100db1494ba17f4b9419ad2f50018f00e006398dac1b76064c8e90bb17b0037259c1066b5d956a56b4021508413f02bd06cc0036ea1015b40c1935063dcb917e4025d8cc1066a15914d5bb9bc0b944a0ffc2f8183006f4a90018e1366066d56b1ca56bca990816802d958c18fd002e8d95ab15901859066d14b93f94b13cc029d4d81081a2f341afb061d40062a018be0b86aa5627d7066c93f001d0c8410054324054dd4a14a9c008742504b064e418f336d53d3fa0c2e10c20172252c4f54af331067d96a178169475a21800628c18b94f7253fd6a002a1504106ab802e1510100e874405890197eb8c975a04ab1b9cb848e13c16ec19f1c97d63b040061f4029d0d81066994b402a5cc8106c8c1a210688c18e1063d418ef6ef00ba54004e854c81b91dc19ec067a329f58ec123b116c43b65d601 0x13e5065801bf80eba858041b7f06e9c1cba06fd41bfb07365a063d5b072c0196712f601ae70689ccd9dbcdeffb64ca415b25419ee1f64ec15780775f30688ee1f58ac133e542760b058641ae106c8c1e01afb0648403725cc107f32d004320604e06bb41ab737e3a03a1b54c62b0403729c41009732505cca582c1063cc187f17b427a84d62b042d5042010ba841804010c4001418320a060c6582c1a83d62b042ea0c60100192c3b112606f907063881aec06fa018f00a354ba73a052f43a5491c3fd061d40063d0490192a064d01bb73af071f41caf0096305041ca4071e819310f900c8650041ab0067c0bfdce0d9002e6148106efc36ea1601062f03b6e160100c9854041be000c9750041aa96e552b06a9d5dc1b6506dac036a58c16a200db963059f4183ba5d962a06e3658e8152a960a05f915b059152e58a810c8720804321c86010da5438050f418b80b872a960a0418637f90e320bb02c8b6ab06ab400f2063e019643b62fe5fe064815fc1b704395205bc5e00f9067b147e806781de137ac7342def959978d6fd5a1799fe16dc3a44062801eccd0bac50618819be1d6b98ca9725ca8133f0eca54804388006e94de8bdc19793770ea0018f43790ee067a019605b85bc1d6fd7896cd5ec1b6c4355625647f44204818aa7ba46c0b25bb3b22fa5fa4019bc7743dea10d9cc1d5318ac1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4196c4275f600b97530436dd520100db974041beb1c2069e4e8019376b5061b41a6552c3f06242f23ac4ac01da96c54ac1a74722001967177422065f4be85617c41bfc00cba710419606fe4deb9b985c81aec20fb718f58ac11e32ee3c1b75066bcd819a8fccfc80065905d0197a3ff2f70b75218057b41ba9071e4369cca010a73218055ac3a9cca0166756b064d01bf5064e8d6e26643c1ae6975d62b041a3d85a732a065d718ac10085212041aec3bc10f8cb941b6c84a732a04fa0dd0fa4fcccd818bf16a364ca8106aa03980064cc1abf6f167b1c8acfb7f7258e41062f1d658ca81b8c932a041aa4dc9f63b040065a81a30068b9a88accba80065a59ccba8ba4006bc81ba81636ea6ec06ae019b86bc5f1062b018a44e5063c0353c0e100584fb1bb41ab906e9418fd066e5ccd7ac1cb80c1bec6e56eb3ab06adc19b76f96bb5f0062ad3912cd09c32dd52015670e10619978c013f0739019f1066ddcc57a4399fdd3c83a00065b84f8192e065901bf13e906e90196c070881c2006ff1e1345e85b87dd0e5063e81aec060068b1f91fd82066d8f9839db880064b4196d06fc0fa0196306e8c196b133701aeb068add06fede063e5f06cac2801bff5b772506eac1cbe681b17e41a292040618d6cd6c41821063fcd9018ad06b846a4c402d50c6015f9438721a04006fc0192a06fb4196a 0x50cc1c3a4677bc3f17263f34247a00079c7a40319494107189eaadd718ac10a75218040066d47951c019eb63f06fec2982dd5060106107236706b063062009752505d071a01c6106e068fc19ad068c4036e9c4107f732fedb7690571bd06dec1b37066941aaf2f460b881d418696b506d841893068e419fb752960b04193007a63906cba7d63b041b0196d3d0d8ce01bbf34ee002e10d810054321040210c8413ff159e4f9428aa1758ac10b40b4310804c61482810b3001bb80ab84a753a043b6a0e014f2236431520b042e0c4201010a5084fd82957a5054c82812b91f53bb2330019b71ad6e1110b81b2916a1318ec12ee63300197f1af066d49070d0cc81b18a4c35d6ff069f418c1b2f401c2d1466a3070686adcdce6a006411afc1b403729d4106642b06706c9989aa32552816302eb001ab2066c86b01b465c6a01c2a00b875304021d508167e67b065d01b20070bccb419c1a2660d4215deb8c8c01d8c801064dc1ba94ee67e37b6665a2438521a0529401a7541a18c0206cf41afd070d019696365e006a840065d86990c4ca4a6b234036e9d0162e5ff00b9751042e5486010b754380502c706a8819fa066f1be019606be061d9c069b94d7fb58ca413725758ac16b27b24b375a932a04af89f418f32bd622005f8c84c7c862700eba7404206ccc1af3070a8193f62c5b6069dc017c) (cond (Nat.blt j 25) 0x10606b9060841a690628c1aa75819f106e941c693627a506bf41a0cd1bf0193342c0619418ff0668d77f306e9dfd41ba97ef1c1ac19d7fce881ca143607195aa41cf16f40620b016e062b41e8a183ae1d2011b8510ea94f58ac1067aedfb696810feb748040068e92d41a30228067e88a9b6b47fc06a88199d0749c1c606a4073b1bbc19ec06e801c6433d7a006be018ccbc1a6445bdc192e4270618018fa065f9fc01ba47ea0a95218042a8df01c7b4300629c1d04070a610a582c1063f8186e060c97b4d99ba89cca0eb84380418b31d9f46001a364b1068b019e806ea81c6033977c06bd03d4de41c7842d06df01a7e6f5176365324063f150a582c16a83630eb5438046062c19e803ae9501a54d62b0419e0b8eda5a043fae1e01007fceca0e948681061c02e1cc601565317420a041a40068ad2981a211f91fb6a57ed068d4186f069cc01d48481066f01b70070d0cb5dc01ae84cbfdb9c18fe3f7060c018ea065b81d4c86017bd06dc5ee4187f36c071ad0801bb36b10b87418050dd4868153326827b3f0532960b05186d3294e81ca5d62b05d294868184a521a04f888d509905cc828100c063903a1d520176306af47259e01b6b628066c40067d11e47b81cee63a43746b00b8740041c3d066a5be4dedeacd844bc1abf06aec46771edd758ac156f0ecb748041ab77250019f04751e7 (cond (Nat.blt j 26) 0x1155722401c7a06d981bfc06d901bfa06790a00dc933041b6906ff41d3926506afd1b01bed1ad729d281b54c93b041b39721728001b6b4f145cd41c666fe007643204b071d49841be306cfc1bf5066fc57eb06d941bf9074d41de45a1101abb46806fa43b69960146da64d93b05aec706ea451004ed35cc41c621ec201c7206d8818345f3066f01af0062988f81be006cf01bf2fed930905f9c1b37066ac19a3075dc19ef738062bc1ba76f6108a88c11a81de1298ca816efca6d93b041be30c04e9066e01aec06289bcc19a8075d04071b88e81bbc0728819fa06cf8183025bac6f97bc1b3a074981bec06ce07e87aed729928106f857cdbb17f032dc86010668019f000823b4e61819b506ba4187f06cdc182706cec1bef06cd41dbc0fb6e3076e0014c84c106e806942e94ca010629d52a58e81a5d963a05cb85c819e543a065e402364e123206ed01c7a067c81b36060a1b801b3006cc81db707385f81ee81bac13806ab1ec019a0075b216e99281071a43d43d00234071a81c01d28081db506cd01b3006cb818260f46be5e70f3008c48cc1a3906f071a4191af5a060941cb506aac1a6d067d41c6d06edc1ba93667a906c841b01ac489fccce0b720063841937430061a419230669c506bfc1afd76f0feba78050f8b8c50eb95480403ae5501061d8d5f536e0019ff068fd2e88b48bc1a35 0x1068b0ab81b640768818a4071881838441c81c3007d66366473f77c7a074196a072e019f011906f2a12fe066f906e348306fe01d21698ca81014ec1bb5078cc1b626c1968072d9d8c1baa06ec018a207b73d060d9985727f39cfc1c342fc77a662067b82e14c601070fc1a2b381d7f06c066ee16990e8106e8214e98ac1062d41a2706cec18f3076b5ba41def06dc4aa41c2b6722fe7a8964320906d729ce81b5c843a047a43d92b06d7290e81ca4d92b0419bd066e42ac2e1442010659145cc8281014bca801c2206de81ba4061d81bdcc41b7e060a98d4b2730ecb758041e2606cd4e064ec1ca9070cc19fffed9109041d727c19aeb7ca64a0772be5ac1564077881b64b7eda4a06e3b692810feb758041c7debfdc8a0721364ac1014941b7a061b01b7027606fe01cbe068d8195c9c7e81dfd06cb05064c81ca0061d3b63e5ac10ed87580419f406cb019a607791d941c2c47b2610678a1f698a8101485c072881ca606dd01d6027206fd01cba068c83b6d960106dc41d3d0708c1b6b401dec3019bf076ad4ec623e23023154da63a05873506fe10ee98a81cbda64a050a01c68b4da62a0402c1de71c19ba5366dca01c7a581ca0072901b70061898841b6a7f6077cc1b2226c06d988fcaf215298ec17301b9743a92b04192885ca74a04643d06fddcd1e95fbfb3f6a2810ec87380404f5)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x177c5c19ef1dfa09a96b81b7d061b41aa706f9ddf4543f00c973304347e1e0063f81d2c7a022c4f5070e81c3607290193226bdc7f63b04eb91d005a106b9818221c18342691b34ed3a906aa94c4006fdc190bd41afb5a04c19eb266061a41be3078a43690ca0174a432a040369d10106ad925a73397e11403658901541e395616a8075f9dd018f361efd71b933d00eba75041ab81ad0feb858050c95bd5dd2e81a633781a6070b49ac069c06af8bb9d06bd15e5d690ca8100a97560439019be301e2a2d0078d14f002190c41077d9db8933207998036549412c1dfc062f81d2407180ff6eb659281420062fc1ce35a34819312c1cf37b823a57e301b6d060f41aad069dc1bb706595db4238642f41eddee86c4cd559d5c52d01a3d7601a00709c994057306bb82d41dfa062f01c3efed9739050aaebb652814321ae063b01cfa76e954c62b041c27071b48e004cb901aea56f76706cf01a3806bf83a10ca010788402990c41078f419b40ba43280403658801077c818b4070d81cfa3f3241928231060d0193c06eb8029d0cc1bada74a041aa2573073a00210c901078954b6eb65d28142236506fe837aa85a432a0468cc9d4e45c88dc02429ee17192c122b073b5ce801821d0c60100743140418be07888182c7a3064c8ee4008ad5cfc00828418e0002077ac053d2b2078d41bb206eb01a2e 0x1070981e6c064e01d6043c06bf1bbc1de506906c8018c7d52901fd1ec1a96d82ecad29364ca81001b3c281bf406eb81b7006be01aaa075c11a418ac070902060941a6e07a881823068981a3a065b14cc0077ac1b6506ced7801b2506bdc1d6f468062ac1c23079a52a01da753c076dc8ec1bad53d06b8dee41b6f438074fc400ca970069d318ac14bc060fc186f2a606ffd4a8f981ae756e00cc81f81e66435074f0032e1cc106a951f41e0025d09413b97fe06a814b419661b274a932a0616a4ca812ef532147001f01afd0fa07b5b84a5064d5d6a59281074d9feee321d28127c2ec2ed77d06ebc187f060dc1ae75e0b8ca74a041ab837807489eb9c909c41d3e6a177922c7670c1abe5207a1071b0a889f41ce6a4c972a051d41a795b15ad156b1b001d8ca01af87f606eb01ab67227ac060d01b244a05636f81d1d0511a3ecfeca739048f41b2b5aa06bed6ac7801cb13b0071941a7b85c932a047880061a56941bf1468016bd6b13bc1a783ada7d932a041c6127f00182ec97d93b0725f4cac13b3070d81bec00fd9350418630608d1001ac1b2406c0eb071d1abc032e150106dcc1ae706afdda81a3f76c06aac1d316f7264001a81adc081c7206b981abe5b106491db81d260019ed0c1e6507495fa03a1c86013fd061b81e2e06fa0006fec1a01ae906bfc39993606b0076981e373c1e24) (cond (Nat.blt j 30) 0x402610c4106ecc1d6146b06cac18e706e8c1de5077b01a95901ca5065fd5e51941d671fd5e4570061cc1b2f07206dd59e82b818351fa060edd881d77b5c984a06d725d2814760615ed2e106acc1ab95b51fc001c6606cd01b6a5ef07a881e8eac2882a1f9c1e6f6fb07ab01df10690673c1be006cb81af2075f9fa11dc18e4062f01c32079e01964075b0506be04561072981ca2065f0197e066881d3c081d41bcd2214b006ae129d7b1788006ccc1b69363130079ddf9d3a55bc8ad0947dae31cca81060c02a82a41d764a82b52763f94bf073b81b0012e0af06d9d2e5fa46075d41b7b5377b0061b48a40071881b3012d5eb0ae06d981b2a075e91cc18b8070b81e74065801d68063801bbc06bb9f901dbe6f7077b55ec27e8141d7406de94adebc2a08a1f0715be4ac1fd4a3001b2f5ea33f06d941b29075e51c818b7070b41e73062fc1bbb06bb5f8d4f05065dc1ab3071e41c775e700c9735040365cd410a45bb060ac8947c00070f84a41b6206c981d7646f062d01c2a079c0193c07591bcc1de97e43e5075c12a01962067224001b2b06d84cec4a01b25075d51b818b3070a55d819e50678c029c8481079b8193a075881bb606ba1ef94dc1c7c071e01972065e01d320d3808883ae886011ec067b418270a10a0075b51fcab09b4fc12d81ce5063001c3a06cf978c1b22075c91ac18b0 (cond (Nat.blt j 31) 0x100ba846041d7a06bd81af2a4c932a05dc48f41f9891885ad0062b062b01dee06fe169c1b3e06bc1acddc01f16cc1f40066d419ed066ec1bf7061e01af36e200df83a81ca406db81e3416b165142847d81822181be448cfc18aa06eb022e3060981dae64eb01d7e075e81a400728c1b6d0e90ec0ea62837d164107d41821141be344cfc1ded0a006edc1a690c1bbd06eec19e10619c186a070affb6a4e41061a81af43e8068f000ea07284dec39c5a03a41b6b6261620075324047c9ff8025d4c4106efcd181bb3066841da37eb1c1a6533a062941f2e060841dad076a5bc0937a56f56406cb4bc96d01866078543b25d601974d31b0725bb4ec1fed31090400e31610e25ff06eb8197c075f9f982e9d0601068fccd41de3334061fc1d8025d51417f3076981da26e97e1b5c964a06d721d281129371070b15988a54ec03b6a5415733bb06ebc1b23417630a04183b0673b106a7bc6a10619d7c41b72004e82ec2e4a9c18889c1ba7001b3c13936c06dc82e81bc1be806ea01b3606e801afa07698285fc11fc18e4070e81ea015fd01da00b4060e8423400a985005eea1658ca8106e90006dbc4d97d01ba57f1075e41b330768d1f018e1070dc1e7d065a41d71063a41de7077b81b3107407b14fc81954d0006ce0da17cc1b6e06cc81da247b063801c36079f01968075c01be406bd9fb01e70 0x1062c0a9418a7062d8dd48a1505d82c15ea424462004bc6b41bb066b3e006f981f377251891b826163406fb88075b12f81a2c068a98b98f57a4ab41ba806eb1bcc300ba8560418ad6b62253418b302e1718ec125fcca00ef01bac12b66706f886a41b7e074c81f33721754963b043aa5d601064981ca85b7077d13b507fb754c63b041d654b7076e41d73257801c3100a9754046c0907cc4decde418e406dd818f42f806f99bac1ca4fed6319058888e18ac95e01b725cca412a3068881ba26ad1018aa2f34bdb8ed95a05fae54f58ac10048818787b12eb001ba217f1210da97580402a5d4813712f03225fe2ed62a061d4ca49cc0220069c41d2706bfcbb9dfc006ed03f41ac1eec0b1063441cf200c64350419e34ab066ac1dad0769c262a06289bc01c2506c8400fb06df0eb05e41bb20613c1cf0075d81c7a068c819e2073b81cf20af062e01dfa101dbc5ac060b4db83060c1e98bfcbf8187a0818a37a72f3062801c2407f06c8001785bd067e4ae81927018d41b38073981c3006bb019f45b35ad001b79062d42b1e301ced4a7076a41cef2c50c025d0d41060b01901b360709800f563270a073b41ceb0aa4a50769c90087437041db000874300418b154e981ce30739c1ce12f8061424061f25d358ec115ff0187d06ea0262c6286246276b7001ba90f1170101e01de15a7074fc18af))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x15ff065901d6e073981a7e2e71341f5076807d81934073912acda818e646333b3fa2eb464007901bfd166101afd07dd01863062d19d018b9008543204192230026151410708c19bd2b83f00b0061ac1a752ba061a41ab92bb071b41b650078458c1bfa0b106707dac18b55ed73968d06988186c1bd060d4186067107898183806480a1c63230ccd8037188c1001be21bf67d3f206fe19bc18fe6c7a8183e07890827306fc01dac66663d070801f695ef326075f867252e206ed97ec236b559b1406381ba48e018018e6019f05801bf706ef4ad2a365d681062d418e4004f81bf50ac06207d99cd080619d9b018fb5e83f00669d8ec1da9006ec4f41bf46790ab06107d95ccc706198183a062bd4075919a8dac18f606ee8006fcd9a81bb5060e43063e4197706f9c1beb00fecb6041da663706ec99b41bf066f06ee99c1b004e86e003658881072d81cb42f9064b803f659416fc063b4013706ee19cc6d41bee6c1f3f72d062a4e3d87ad068f81df25e10a5079a81c6006ea97bc19342ed079c41e22076881d64074f81cb64fb5e552306ea139ad5318ec173d077dcbd9d060a0c069bc5072cc1cb12a4064ac19251bd0eb8408051a598d1de129c828106bd43ae5d60107dc41c7a004c86c01be9067e58953841f3a728242068b44660063bc0079e0f884c41be81af5ea63c2f706190cec1b32 0x10fa0648418fc079cc1f710648c1db5079e55c81a35078e51e94062f83ed3c8cb01c2d06c841b29070ac1e3f06de5cf1cfc2d4c4201b5c943a046da50f58ac132e3b652816be16d001c601a9067501e6a071a03d418fc063dc18f2064a418b9078e83d81afc4ed0069db901a61068c5981294007ab81c68070f8699b8c69469cb481e6c079a01f6a063f01dae079c95ac1a2e078c91ccd0e847506ae96ac1eaa00ca967041d2b06407ed018a6a85c64b041a3c072b98f41bf4076b818b5168062af29f592c11818717e7063b41b2b078ec1b731b71a7a43d62b046a216a50e81064b90ca582c11a81abca4d62b041b6506d8cdc46b06b40533663078ea9d358ac1005f07ec1c3417b17d201e3e07d8018f2079a01daa561068901e28469b75c94b04eb41e610768ee17252c10bc46906ab996382f46f00eb8538041a3152e062a81e3585a743a06dd358ac100ba743055d4ab001761f406fddac81c2d501b2d07e9018a807807007bfce071dc02e5d40130187c0ea54380402e99501067b9dac03a9d50107aa81bed065d41e3d075e41cf15362f213fbad975a047fc1daa06fb803add50106fbcafa55358ac14b3baed95a05695587aff7168106b9315358ac1766b8c543a04006fac7a05a9a98fec5201b21061f01902a550e01071a81ee600cb654041ce9060069a54b62b04186c06af01bba) (cond (Nat.blt j 35) 0x41eeb00cb96704007badf001c7a0638401e0064f401e10a900781ed80071d86f81a81ea007a901fa2064d01eaa5a30c1ebc065f01de8338062fdb06798037190c1006f01c74070f9be41fa0068079f8193207aa16841a64079a01de40fe07a891bd2ad2a41af0063061301eec069b81c36079d868025b6145a9bd801bb071cc6f1be019c1e7f07dfc1e7d064c41ea75a0ba5d64b041ea0077881a620799929c1843f12a41aee281a6c115c01c30079d1f065f16f47064fc1e41c7a127064b819294b833f06e981870073a01fe9063ace128a8d974a053f81c3706ccc698196640f006e5bd46e01c3a071c01f7c064079f81e7a064b81de007a915f41a6007991295f0fa4a706bb08069aae9f58ac156d070b41e717019795ba10193c076071dc490192b064992d4cf01ba307f996c6d71d0e815b657e2dec4c6108281360361011986d06d41e6e064d01801e76064a81dbc079e81cc18b5a85d64b041a6b06c941cbd2b0063915ec1bb5716cd3946dcac8c5508281001c692301b159d079cc1f750649c1dbf079f55d81a39078f51f97079dc2062c8c0708479c0071c88bc1c681b16ed55c079c81f74064981e7c076f95d41a38078f11f563e2079d81db85cd916d41eb406f07c881935281e6c3ac3a225a0739002e9d1810c18b6062cd36680eda738040071946b9ba81e37481b19079bc1c6d (cond (Nat.blt j 36) 0x10a5410804ba019e0078f41c7306cb8d932a04034730b39769b413481dc287857c073ec19ea067b01cb1071b4183907184306b062cd38418bc54b863a042b019bd06da85cc19f300a309711402876067a81837067a01caf07d941881e81f290688c19e2067f53cdaa953258e8106da019bb067c45c401107ae0033c698008e065b0008c06a00307bfc028180025d00806300907bac0241b34009070c40241a80241cf100a067e80241cad008072d001c1cfb006073f80141d3d00407ca00101e6b00506b0040799c00c1f7a00207dec00ed0ba07bd01ef007106f076b01daa0f8101cee17b641982067f019e42932c1ee006d066bc7c81a24002e41eef2034fc076b41ff3070076a41ac1db307fd41ef30ec7c1a01843ae99201061241ae407d941ca0618b41e3a078d18ad7857e41ee8002dc1eed1819c1dad06e00db622041da800edb6505c07bbc1f270679c1e337460a6068c41fef076a402a73e900a990800226168008941abf0089019250088ca886a8073f43000888196900886d3658a81007fc1b7c007f819a0007f419a3007f018ff007ec1920007e818a4009dc7e4192b007e01ba1007dc196a007d81926009cc1bac01cc01c6101cbc1c7001cb99b8072d72a001ca7627001ca65b3001ca5367007add8801ea060b80072881970001ca1064e0047a060c804790659c0071f9a900 0x4010307c2612e9ce810032c19e60030757ac003073073bc00c93c19e2003076064e400c2ec00ce0730a5003069900103a40101ed4a00142d00143800141dc02e95081003075066ac0101a82980101a42a000c2a400c2d80081f640018de06006906106506d07a4651c1d2d067f01ce3071cc20a2b01cbd068981b7d0bf42d063b95063940062741b1c06406f181d2c067f41f2e0a10b4067ec1e51913cc2983068d93f019f5067b41a30067bc1d380a70ed98480406d906106a7c18c18828a30bc101d2a067e53dcb0a9141f220db890ee9ca81067b0bd01a2107cf4fb800a7079142a41c7a0018140677d17182018a042b0ad241aad068c42982a32f65d281066981efe065a051019e907e00ba4320418246bd3edb4d972a041c7601c4186c187c427141a2d082a41aa90a32ee067ec1f373e80166da0a806aa02881b72065ec28c1cb2079881c78063f81c5cea58281181ca976901664d54c48b458061e50901b50e0282407c5a1633182983b2e160106a941a290a007f071bdd06582c1071c019777667f8))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43b659201003ac36a59201002b42ea19201004dc2a595201003a82a614e01004cc2a594e01003842a590e0101407654380401300edca2804012e0edc5280400be0a984280400b70a964280401250965428040201d950a01004842594ca01001d81d90ca010000000bc107654180400fd00edcb40400fb00edcb20400f800ecba10400f600dcba50400f400dcba30400f200dcba10400f100edc940402c03b2a54100900dca9504006300eba9504006100dba910407c398032ea54101d0e400cba930400e200cba870400e000cba850400be00cba730405402ea594101300ba9630402c02a6184100c00a976104007700b876304007500a87610400d10026000710640098765040097001b81840261d8c100000023c100ba953040700261d5c101a00987550400a000a965404007e0098653040500261d1c101200987450402002a59101006009864304010025d90c100000037c100965400401002a60c810000000fc100a9822040000001f040261c94101f00742130407401d0844100188018c848101900432120405c010c840100000003c100876030402c0258814100900762010402c010c808100b00431070403c01c8404100d3c0188414100b34018840c1009100108414100700000cf04010840c10040032103040000007f0400c840410000002bc1000009f040000005f04000013c1 0x1db8760904022ccb8760904022ada87609040228ca876090402261f9f9876090402241f7d9876090402221f5c98760904023dcba6409040176cb963090401fc1ef9876309040228fed6109040226ed96109040224dc96109040226231cba4109040224fd64109040222dc64109040220dc541090401fe985410904017a9863109040220d9721090401fe1b998721090401fc1fefd621090401fa1fced621090401f81fadc621090401f61f8d9621090401f41f6c9621090401f21f4a9621090401f01f216898621090401ee1f01b687621090401ec1e7dc421090401ea1e5da421090401e81e3ca421090401e61e198421090401e41bf97421090401e21bd87421090401e01bbf6421090401be1b9e6421090401bc1b7d6421090401ba1b5c6421090401b81b3f5421090401b61b1d5421090401b41afc5421090401b21ad65421090401b0f6321090401aed6321090401ac65321090401aaf4321090401a8d4321090401a664321090401a454321090401a80fedcb80401a60fedca80401a40fedc880401a20edcb880401a00edca8804017e0edc98804017c0fedc7804017a0edcb780401780edca780401760edc9780401740edc8780401720fedc580401700edcb5804016e0edca5804016c0edc95804016a0edc8580401680edc7580401660edc6580401640edca480401620edc6480400ed) (cond (Nat.blt j 3) 0x4032d875960b04032b873960b040329872960b040327871960b040364741960b040362541960b040366821960b040364721960b040362521960b04036033b421960b04036133e219650a0402ef2f7879640a0402f5879630a040338521860b040336331421860b040334321860b0402a8332218650a040330218740a0402a532e218640a04032c218540a04032a218630a040328218430a040320541760b040324521760b0403222fd421760b040320321760b0402fe2f9421730b0402762fc217640a0402fa217540a0402f8217630a0402f6217430a0402f42ef421650b0402f2521640b0402f0321640b0402ee2e9421630b0402ec321540b0402ea2e5421530b0402e8215430a040264fedba99040262feba9690402602e7ecba96904023e2e5dcba9690402e3dcba769040237fed9769040235fec97690402332362bdcba976904027efdc876904027cfeb876904027adcb8769040278eda87690402762b3cba8769040274267fd98769040272265ed98769040270263dc9876904026e2611e6cb987690402a9cba875904023ddc987490401fe2a5cba95490402a3cba75490401bccb975490401f8feba9390401f627dcba96390401b6cb974390401f2feba9090401f0277dcba9090401ee275cba9609040273cba8609040271cba76090401e5fd976090401e3dc9760904022e (cond (Nat.blt j 4) 0x1012a69f2596810129e1ea59681010f661fd92c1012972eb592c1010e661f592c1010bf2f659281010b6eb659281010aee3659281010a6a36592810109edf659281010969f6592810108ed7659281010869765928100fa91c6ea7192c1011beea3192c1011b6e9f192c100e9ae5f192c100ffe61f192c10119ee97192c100e82e5f152c100fc518eeb25928100fbe9f25928100fb6d725928100fae9725928100eb50eeeb219281010e6eb19528100f9616e5928100f8dd6e5928100f861ea5928100efe16a5928100ef5d6a5928100eecf8e1d6592c1010a4f861e595281010a6e9f18ec10109ee9718ec100d82e5f10ec10108eeb25ce8101086eb190e8100ed61d658ec100ece1d258ec100fe4ec61e594e8100fddd2594e8100e94eb61e590e8100e8e16590e8100e85d6590e8100da8fc6ea718ac100fbeea318ac100fb6e9f18ac100c9ae5f18ac100dfe61f18ac100f9eeb21ca8100f96eb250a8100f8eeb210a8100f86eb190a810048e16a5ca81007a54ea18a8100dc61ce58ac100eddce594a8100d94db61e590a8100d8e16590a8100d85d6590a8100cfe0e590a8100cf5ce590a8100bfd4e190a8100c814dd90a8100cde1659068100bf0c9d9068100ded09d8c68100d9a1daa42c100dd9506a42c100de8dd5086a42c100dc10aa5828100dd886a5828100dd0869d4281 0x10fcb87806e1758ec1b85d64b04cdae1f596c10854328049e021d50a013f30a97428045b8214c8601d97e64b042e9d4e01753962b06e365d68100fc0c807e0ac91b8ed83c980682a400ba422043f2d0a010f45cb981bb2f6612813a90ba84280612a58e8148dcd558ddd0e4035951413ba43e2bacb8d65b072e3592c1cb8d63b042e150a010b84328044ecf842ea14e010b83218060ea58a81203f2d4e01b53d62b06d76a0e810753218045982ea1d6012fd13123d0b874280403bb27d4393a10fed64804d88ba87882f03ee90a01449b7b658c2410a96328040358c9413622aecbd985a072d758ec1853962b042d4c8601014df2ffb6a81011cbb2bf66c1012b3aebf66c1012a94c72ebf66c1012a2ebfb6681012994b72ebb66c1014b1292ebb72681014aaebb722810149f2eb662c10149aebb71e8101492e3b71e81011eaea7b5ac10138ae1fb5ac1013fae7b71a81013f2a3b71a81013e92f21fb71a81011c2ea771ac1012e321f65ac1012dae1f65ac1013c6ea325ac1013bee9f25ac1012c2e1f25ac1012baa1f25ac1011fe61fd96c10139f2eb596c10138f2f65968101386e3659681012ff1f659681010e12feea7196c1012f6ea3196c1012eee9f196c1011be61f196c1012deeb261681012d6eb25d681012ceeb21d681012bd2c6eb259681012b6e3259681012aedf259681))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x50f53ad0cc2904b41bcdf49d45bc2d4394c842d81c10c51bd488800edba505a3640ec4e04781e616a1f4281911a08e02bc31cc8601771f694e81011a4de49c4cad39d0bc5ac2c4384d843a52dd0e42804a41ac9bd1b51d44bc3ec31d506011e20ac26c1bc2e80c874280404663763284b44364e442c07d12606826c0670c5e04a032d5060101190dd09b0c993890a85982b02f0cf03912c90d01ec490198be12e0fc02b419d13c30a81be1ec0754328042990fc046237226a3244e04281640aa0ba3b44b00791223ee3cd0ba5328054ea586812f40a985a963a05e0af0603370bf4ab5343234234b32631b387a963a04cc0afb2f6a16816432d4c60174a963a059087432806d769ce8143573a962a0421cc8601010d8d988f8be12d0ff04e01f82b8cb82d82914e41e88e86a8ad94e1d0a81010d0bd92890912c8fe81ac3d1636423c13607c0ac2e807d5ce98f80fe130a4da5e64b0530fedb78043fb6ce013290b147d5262f52374a506e1a70b8541805942c714ea58a81b7da53a072f694e810b732180432cc86011f7b3da52a042ea1ce0152a961a048b049821d486012a775a962a042e9d0a01b8da75a0769f992c100bb03fb6e2010fedb5805080cc08a0b891f8f984881a01e0be02811b13d4b911b8fc170e00ba54280510663a72b33e347348494eac1a01a552a58e810693c3f2e1601 (cond (Nat.blt j 7) 0x47d46ccedcbecbdd4ee90a810f40ba7528043fcdb43b6d4e01ca5d64b04db43f83b294e0108ed061c8802a801670ed9758043fb2e201d97f64b044f000783af067068cbd975a04ca832d48601b5d942a0400745334b51205634abc75d64b054c16e48f12b14a929ae325d6811bbb8ca75a065d7592c10f000dc9610530eeb8c753a055baed97a043f1c743f4c81d52582c10eda83804cc935003a506a52f4b707e0a55394a35214650064321040318c94122d5255ae47b47f5230e50a532180449c1e88e002ea14010dba858043aea16013711310edb85804eb8180cd02fc3e401d0c941c97d64b04599b35d2d3aad725ce8156d7260e81973d62b0403729c41009832706e3b65e81feda7690492992ed2e7a8d942a042ea086010170ed13c52646a36c3780a400ecb8204484518ba4720be490150eb13a524468feba7690428484bd3750ecb858043fbb67d92c1fed960904b91d2a58281b8d942a04bc832e0860101181192d729ce81b5c743a0729f592c1dc7f64b07aff72a8101080ff848003f659410feb858043a80109e4ed7fb6a42410eda8580404a84764744725273a233427a4f04e64e04384363264620a91741320ba0740ea27836a0f24be567336347282ecff8607c0b61ea2761e654bc81b98070672369d68146d0c8541805a1e6642b71769ce8168314c86010053f946d32f4bb 0x46d82ea1ca011690ba8748043b6e1e012e96aa4f367a514ad51a40eb7218072a3592c10eca8780500cf1cd4f81a522e254ee10a8112707c27d017dd5e003fb2d01b7ca42a07b2bd92c1016d14d8b80b6695e452c17d3fa5ba24684af068c6d070ff658c2411682ed1231a85610089b2e365ac10ff54b863a05d6e18e810ff1a453d003bc2f432e10a011b92690be003b48885d82f491b8003b16ad6ed3fca52d2b70b7542807adfd96c163e5211723ef5af6a6009630504df0db0dd84f4b883adcc2010f753517c12b1a7b7ca53a045d5598ab85cfae3d96c116f3c3b2e1e010b71b00b40168d6cd3dc03d95141dc8f65b0535159cdd61f250a8100fec48d68d49d4dd4fd6bd3e55dd2ed5fd4853cdf6003aea1010eba538043aea0e010eba8780402ea118127016b2a022a00b8744045a4020c84811344680eb821806dd7192c13a8b8c742a044c8a567753c62b042a5d4e010eb7538065d7192c1ebfdc7a054d3f7258241dc9f64b04d8ae3250a81013988e9381391b0a506012d0eb9758047bfaff7268106b002a92f53856b90ac7f4efcedcc8cbfc3ae90a0124a12837616e2cde04a514cf0b6488b003e30a85770600096325055b13d18950ea58a8100a9436042a4c86010b80bf0be6c9a43844c89ac48039d5857a89b558d2ec4b13952dc03fb6d410feba88045bc188f5b84f94fb423)) (cond (Nat.blt j 9) 0x15a81f96361e5086803d16f88946dc6d08c02ac7fd7c0ce07f47e8b16416016301af52ac5c104611ec3f963f5a30f84750a822b72c6e662f5b10a9542807657d92c14b5488ed69d8958cdbb19c17e5794ca44805a55948a8d00dc9430403725141c94d63b044e95c82a50ca010ed9858056d840691fe0feb87804d86e3b656811fb1f322632e1f5018d55fcbdd89569ccacad42e1d06011e012b32e0be1611e45f6120b85c64b05d4f10ac106001abd6ed78c025d80c14321ae1323f4a7c942a06a3250a810ba72080449cf8d085f323004f48a99ad7e9a8d7f18b15c01ed5fbaebd96c12211294bbebaf64b052d06b8ed036e90a01467217bd7944cc032950412f40aa0abdc5f64b04fac03250901622a5c942a04032548010ba521804f94046e5f25741a63aa6224385f0863a90b04ead9e15a57dc2d512f72a13a71ad4232fb1ae17f1e800ca7500402e9d48112746f5e10edb758043b29d6016380dba81985945885995ec2ac5a45a03942945ad6943ae14e010bd00bc478bfae582410d8a56894236fec96090404642ee1bf66d00874220469179d5a49dc68cbc45ed7dd0b460e60e32e909495507f1402a6cb7d96b0432dd0a01017a45e04dc5f86855c404645e256427217e2ec1765f242853a5e82285548100be17b07a17713617d1a0570017c54e42957854d41806a958d79c02ea1c01 (cond (Nat.blt j 10) 0x17790f507d47046843a4382784ae23948b4f22fa3a26b9283b6ea201185e43f43ae886013a21eebad942a048dd89d7fd7f41c47c88d3653d8ec128d0fd97580407217244f21b76746fd0774a82334606a65f030d88369d060117d72c6755f706846100c654504bc829d506014e962b6b000ba87404de12e03ac026180c146f23823946576e5e573027f0762a5ba7ed6b044a950681e9067974d63b05d0e582c112216347a0edb828045f45dc5d86b4dd48e88a08bdd5258ec101be539c6b01b11f48a10d59ed79598d69d2c439099c595da19ad7b59c47e478c83712fb0681e42275f93750eba758041f08a836e9d60106e0feb758052d848803b6dc8163927d00dcb77043cc68d7f8892e1718ec100695bed99179974306744aa0bd7615bc22d5be66a0a523a0ea1ee6f937037e2720693e21de3803fb64c126b1fa14cd47e06cd7c48e07a879c98c2e94c60123136a22f22cb8ed65a05c621563953d61b04900681bd98fd785266f5b726dc95d64b0489d29199092b0baed65a04a5fd577fed63090655358ec10a54328057a08bc78654f58ac1b7c953a0401780797244251610bd6ee6375b92908d0ad99d6ac2d8b1c2e9506010da541806ebb65681edaf65b0458c3b6a1e0113b005c9ba18c56cc46615a5141cdbf8ffc1c82dd62c36ea1e0147e07472d1ba3ae4760a922636a33c6e5424 0x10af6ec63414588ba81fc1ac998ac8fa029d50a013695fb439569f254e817d8d1ac9ae1d842ac3f58b081eb00ba872042f82cddb8a88ae4aa0f84a981e42d17cc28406b673f0d3a96b0e672dca76090405321f74c2ec5d5c6b66383662723bc6dad1cf5b998c1ab93f09cc6117d079c22ea0671ab17007b22f068007d9b958bdab5acdcf120ba1746c50d7cceecab0922a6b56373652713bf5f16bb27526322d22e66316f2316a72eb2301621f285ba73a049c801a6ba7d96b04ea898001f23b72a873614e0b61706b163336126d3bb6e162b6a95ed72c00ca75204329d0a010e16a12270e222816900c9623057b0be83a599801ee282c85b0aedab58bccf49a4edcecd26ab7346bd4f35ab30ec4becbdc38199c41685ebca7d96b0424be2a321cc406ab62d33b2673b56a74611e956d3b366327817c017c0be1991aa98b0ce8998ed0ec1ae93c16a9a9801d8c8010b76328042e9cca010d2f52e7729cc24143c1e45683ae63e273177007989f08ccbc4df58f42e43806d83ccac4aa45b405206a46263342603ae6a272b6b45fe67c4ea1641a26d3e95b0dc0bb98f12d8029d08815e3260125196877258c24100c9633043ae58a01fdc6309044d8067e6203a626b32e23a3a46ae5f86765ba6a427a1f217823c62c1f7239974c63b05216d01ca93e19e9c8dccd9f17f81bdab17d894e26a273b)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x54c94811d82a1d0a0172f0a83b343d3313f21f592c10eda75804e95312da5d942a043b694e012a11429d0ca010a8432804f9e10e582c1354e006a728bead7250e81008e0d7707276716f76790a43730a85428043d1680ca1ccc7d4036ea0416b573e6692250ea7ac0e81746ed53b6fb009754204ac1a16b7a73643723a0edaf98b047998cc1c889215258ec14e6854960b049840250c94152a67eb7c943a042e9c8601275a7d942a049a03b69ce01008b1bed995b8dbad9b54c5b9dbc5ba41c144cb842f04b9e80fdd4e5ea05884bd8e4ac821fc1be3a53a93a73613770ba13f2b86ab22a5fb33f4a50fb23913a3af1ac1ae013485c03bc391e85ba99b02f5be9988be02b4b80fd9dfc9d0acdbc1b90bd98a059d1a0323a0075434059dc9c0af8ba4ae0fc4ad8acc2a4391aa588c2c82c40229444ade958d8abdb9003b6a5410b600da845058c0bc9bd98f886a812c12d6e66682bc3f213d16c0eb77d0b92af52c63a142e82b0ba82ac7b7ed65a072bb592810feb728044b802ee6bc2c495dfd8c0aa5bc98e846a4128129285a039c2f1b89990ae0fb84e54a02bc2f49d8abc9dcfa84c2df2a16812e50fecb780402206bf66120ad4fac51226311652ed0b00646bd7666ef6396b75fb7760b25256e500ca75504db0c747bcae8fe06e032b366c66422ea54c63b0428c9c42a801fd7736bc63e 0x4f0087327043ae9ca013e00f046e0a875380451e558e4bd0eb532807aff72281b5c873a05f016e422fa76d6b56b70735e3750b5be48f9cd59e452362377636eb4dcdd9ed1bcf848e0bf8076211ba9fed273667a1f81f91fa0727b5060b1ab15b99c8663663462c1d8999c1be1020025cc9c16270feba38051c003c1bd6fdec9da5acc183a061ac812042b1c2a1d060160182a6a856a66e0ed9748058bd89c3ae1ca016202baff662810feba58040060d0186508a8d0f4a241a5d8d5e5aadab508cfa5bbcd9476fd0ea42d3ff0b2611bc021cc9ad1d89ab02fc1a0eb9d5b85786aa0d24223e815bb8d904ac3ad50a016fb06042b0b000672a7306b27606aa0bd0663ac6d5d98c15893918a3658c424112878011cb9ac1cf9aa02ec190ea995746a63fe3e46ea127baed98a05c00eba54042aced0026c20185e91ceda95cadab42e0e9d612957162b7235b533d7686f522a5d5435247f8eccdcd094afd934fb45060b02d50ca01060f1529d8e8154a863a058e8dc92f0ad8026875cdda85bfc51fa36f7276a93af2bb3ed7a00b43a3484956c4ce5d9089931152d28dbc5085cb5ad40150c94132700b5434040696a9cd19e17e8ed94d8401ec5eb899195a9350bc2a1d4a0142c77b73267c7226a40af37e344816b0cd1cfc884e6ec76b6762320f73ec56867a7286602332fd1230b24f64e0534) (cond (Nat.blt j 14) 0x17a400c7f600c0618c02618cc100a06190025d8cc10095a8008060f858c01c18601b300e3002ea184100e62100d62200c66900b67000a6ed0097ff00ca9650401dff4032a58c10050608c0101824003060940081826017f9ec9ea1e89bf1be9bd84bdde9af82e1fed8a0ff81e1df0eb9b801a89edcc08f89f019ccfc288183d472710e1bc1cf8ed01d9db1b478387b112818802a1d4810a0581944e16c41d83ae94a014b00eb52180429cc8601b5c842a053efb23d92c10ec8738041f1dadd00ca850048b08b46995b80141bddcdadc1848d42bdea5bc57fde07942f06d491bceadce45c9bcd1a5cd49c88d1dfdc9dfc9de5bec498fd42905dddc5ad538d2952cc2fcdb8fdcde43ae9ce015c6b4bcc02a1c8012feb7c853a0491f46007756f77a56ef1220ab3f10a006b6ed5fb681d50ac5b9a941a5fb8f0620feba780583f20b87538044851fc0060802a1fade89bb17e1707230a0b8721805185cb419ddadabd922d6e94270652919c5c888c186b061c11bc5a89a88b1dddbfcdf5dc5bcc3f8fb41f05bc6effb218241112a8d94dc06943b214e0147217592c1003ae1d6010ec875804ddc872090407f77796e307f5ef381a50e5c95f7636a744895b84ffdd0eba438050f85a47e8186262e66e7686ea0f53e407316167837a7327e1b87c64b05db5bd50c402a10d810a83218059edcaa58681 (cond (Nat.blt j 15) 0x100c98500400bb0a20ae07f0b10aa0a30a007c0a16ea00ecb86043b210a010ef00cb87104a8daa4037211416b67a04d8a0600eb854043ae14a015b06323340b86bc067136fec9749043bdebd6e43ae616010642eb6e6002b81e02881cdabd9adcbddbee1718ac1482a5d4a013216610a852180432e64fe6ee7aa73c66e5be5818681c0310c9413ed5635e12400a90aa06e6aa66672a44b95d98cbf725d0e4100d642705e91cd99a96ebf590c2410618e16990e8100d432504f9f25f50ec15ba0a973280400a506b6a27620bbb87c62b059d42a5c86014d5c9aa8c8a169c86810eb85180422b810ae400750770665671b63e2187fcef002150d017ae3be001901ecad4bbfae7f5ac1c97d62b05cd407765a25623a8dc643090599c007906c79d06773626466a67a3f10dcc15f15a8029c848177176d7b51a056f56d07e2ac0af0bb0fa001a9a981ddc06706d7d9e002e1d5010b87528058982e1486013ec66527867b00eb984048f82a1c82010a872180418f75e25ba2462a967e103cdda95d83b26160147366b0e6b5c972a041c80591d6d721ca810e3070001aff729da4166a7f653ea2c871a045c8039f296e98899a8f85ee82b21725ca81fdc640907f725d2414b77a3004065327feda9690401195ae004060d0015fc00158f4df80219b83b6e620100c5bc00c5ef00f77400e77b00d 0x1060bee31952815a6ec9f54b077194ca416d7c10a4186042c6300eb9738043b25ce01c97d54b0418fa3640619ff7194241dc6f54b06a3190a816ea003f9c943bccdcdfdcfdbc44c803ae9d0142400a973204cd98c4cc81821003983e83b84943cdbd88009754104a73900a975005ce802a1d4011232380edba780402ea1d414e33240a10a606c56985a942a0400bf0f40097544050e9d4e582c16e7003ec19290fa0f90e46ec23300765400482287f55fd12e9f71ac14b82200ea872805bfc07be6f42257b4dc65439040319494107b00765200419400f37220b90e36f00f26e4062d4aa08ac02a5d5810619debd6fc1e84a180618cf00b9852041841c8188d89a8900630085212053b4becbd8b3271c1b81b01cc298183f060ac57eb0aafdc6439057f818a85b442e7fa6b4dc6f43b065718ca81002c82b447a997c642a054e057e06b23a51ee060f88a07c0be45c50a9fe800ea0b60e90b00ab00c974305e99ae818ab27e2216a26a6741fc28c7b01824b8c642a054d6a3190e812241ec7bc16d3a17f6060e9098bd400a76e37a35b553506400c6427059f9407f003902a82b42cc2e9bcc295e84185ad4d9019100087520059802a5486010d8cc4009752504f2f85f253076e001c1f6e733f002fc2f02d429029418dde1ac19e18c16e8cf9b985803eae1f592c17b90785178cbdb25750ac1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x158183644294667a0c192e1dd937194c241019e94382891a00190c9416394730628dcff19750ec1064b0077117413a1714d884186f67730a0dd9441247a537a066f59f5b4418310f26633c19d40f83ac060b43e4077017313913463263449880186e6762c9feb875905d8c21227a3378066ed9ed93c182f0f0661341927063ed884187146c0628d1bd9f419523aa0670059059c5ac4c8186c67438900dc65504f2d7f4cedca5cadb87fb1902411803b25941064a419230ec972805ff0186c5e20620eb972804e9001302138c5f17e9c9b71950241005845a44bc4fc186466c18182663273a00ca6470418353a21d7d57a44061ac5e48bdae559c02a5c8011a7004b018616690c48046ffb87c65b045d8016416212d52752326b06d76b01a141860063d8016273f065c04e04a1ccde3cdc45c4c1a339d8d48dda4b368066aca06977b3b972b43f18183d66966b66d46f255b8c973a07725d5241064b8de0187bfdc6549043e6a3194a8172101ce84884cc4f44904ac48c4d03f9cb9928915600a753204d845adcf45f5d8c50669daacd9cdc4da4d88dad694da0db41d60ea50a8136b0628018300eb832804db8dc0db0012c0fd13912f1270ff0fa545a1ce9ca85e9d803aea0a010668da9cd8cdb43a1d4e014f87f40eb842804021d4d01087532804bfd1c421d50e010087544041835060cc1831 (cond (Nat.blt j 18) 0x53994dc553577043843e006f92a06b86b1f8c6886f01a3d346fed65490418e8341c2d7190e81455994d5bcdbc533f353443ca85d64b06a1f596c1413fd1b50e5dac0067bc6886bc5fc6986dc69c6945f528d6f03a01a27065d8196a6700b10e500954260418bd7ab22a5382c395f9c1f14a02b40254c94184a953a054b402e10d01063b94ba0ea54a81434a8d654a04577c73e2519801b2178405ed31ba47c1a017600ca64304b9c037194c1065b41961667062d5e8c888185efd9e4fe52c95c418e9fed650907b5bd52c1068addddce40190c9c1460b8c643a06a3590a8152442b83a642a0400c5b43b690a0100317d00a9420040099d800818690021a85680037b90feb9880401a816616d17616e1697790674019215f15f706194906285da432b607e0b400d654004193c064c18d9dc87c53fd07b8599a1998eb52841b418b806e4a46a807a0673bf07c00699e8c5f05d05b05ec5f45b47061ec187f777397bc83e0065661633066f189d69c18818a93a60638c9b4df8dfd6946c0799cea50a81302e1cca010eb732805bd19986d0da61ea50a81b7c942a04ea0ed55f88b4c808c51c818b04f75221ad3371b51e4005cc5b86805985d9df485e977100a942204ee4182800a941605d6e13696a16770ec642804a9402a484016bd6f3fec650905757a1ac1bb6ec00a972204061898187467c 0x14e11ed1bb1f415ed01996e1f064897e99a018265fc66a2a00a8732804aa9aedb87fb590e41064b18d0dd8a90a8c9c8a959abfb650e417bb2b02b127f0fa0fb068c1aa4ab13b401fb4bd5b41818220818f429bf9ed06ac01fa1bf1e01ea4bc1e214182127b2350615b36818fd5f72a65ab665069c56a49f18c48b89bc423b27a6217ab3a9092ac18ef0a57295d5f001e71e11b51bd069c0aacdbc9f4a8c9f95ed4ea10a81007b07b47b86f92e46cc795e660068b5a91ac8aa0af95b5ec97d95e08a0aac88dbe93fc18ec0734a82ad2ac007d86c81bc7ac7b07b46f47912e1d5f15af5818f936a062c569432bf56d0ba870804ee1480d94dc01a2b6b076e0698dbe1bd15ac4764063a93f55d8ce5281594cfd1fd333e4a6563371007b07d07892d86f06e9fc46c01a6d069e16b5b51000fed63058f1b0721018ecfed6409045a5eadde4f7c88d1f55d158c2b9c841850851a9be6a3594a814fe7b4007c01806f86b06c46d92c81a41998e41a672a21d3b41b0a996a41873069a690f586c142d42e58f2c18f2062a95f9ff11c4a06390500b873406e3250e810ad0a936347252a47e435a75d64b051d11892a94b45b400641a71b94ad1b11b31b0069889f61ea50e814e753b0feb838042bd1848a87d64b05495580247347247947043b46d43946b53656a1939d4e001af1ac1ad1bd73646e46b569)) (cond (Nat.blt j 20) 0x41f819613b20647f31b9060702f5a57b181b4189f94019500c10608819f697c643a0539c18250659c4a7b5bd0ec132a358ca816d3ec6c802312282272391fa1f51ff22f0a05f2079064f18d0eb5f6a26d70b8555d9ee82ea0ca015e70a04ba12a3590e814f81c6bc24a8212b84901820008b169172e77ff0089418322351fb1f622b1f122322a5e44b707c5ee075064e18c0ea5b67e5d30b4455c81ae67ea1b0731960b0401950dc106588193c120242e1cc60126d52c366113cc02a61401133095fc6f8b85ff801f60a64a11b1008bc7cc8947c07d07f53c4d8d5dd7a0036a1d410cdd0d361a74d63b05ee94f12e01ed2dd28c19224be007d9fcdedc1e92dc022b1ec220060a07c47ec7d07e53b479c7d56e92b41c97901ac192e62637f459d0d242a8756808d845f11f1ef12ac61b80c4b4dc53b1fc9ed81e52d802221f822a1f31f04ec1eb2201f41e60716255e306a064b4df906733080a9181c9598ea52a85265b87d63b04021d0d0136e33c7ef7b37f54b31b507685a642a053a001eb1f61e21f457e1b27dedd39c6cc4a001f51eb1ea1fa1fb7ba6b20e157d0a22366e26e87e4064d150e582c14f50079c6fc1f07e07e47c53955acbb15e8f3e652e37337e6b077e069c5c99b99b88da5dc818f8064c8192ca84d63b052b53cc02150c414ab3680b85328052c4df001ff1ef1e41bf1f5 (cond (Nat.blt j 21) 0x15c1879594f880f2649892f58ad8d419370ab0e70a0060d419791fa068bcab48841802e13b4395d8de8c4e041691818650098150f1062899e002a1d5012fb22a727729060d44c400f227951353b4ba00dba80058c429c38c18317ff065d4aa548c1a2d0b45b30a85a5060ec0543b48cc3c14277539488f4187406bc0f73a5747a23e74ef061f81ae04b87a06266305e8064c82984dc18301fc1f50020eb23c1e60099818a4271483b89d5053723100b86570402e6158100ba653041aa31418802ea14c17764b21fe62a0a00bc0757f8060d0196e7364fc0689802e14d016c2b17842820e994a814e70039c8a8b23352c52f08577b1d6f96f01875065c4bbdbf4023d061a898d4bc82322620e32c1afe060887a1a08182607c6285e571ca9cc0182c1f40061d4b89f47f0021c8481626061c93d81e81bc1830068912065d910038080bf1c8c838c9a94b050619c1ae306aff7190c6414e472c5667744e55eb6fc4ec2b75f8622064901e07b818221e7001865148f82777775477067ad6e1dbcbe4186f2e81f86f50608c011da80102f0037190c1002064fc00bc22822923822423a0aa192903fae8a012aa0feba4804abc9bc186873a6fa6e26b46606ae2e2064e8196432827c6fe6b26ee270007543304b98197d00a543404196e4e14bb6645a1008d88f88b8183b22c5201fa0a56396a70a65f7 0x100408b06194011526fcb854090400dcd000c933200324c9400c19a7003273060d0011cc4010c1f3004688c000c990c8000c40020629000f527c)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x436e59601004e436a59601001f82ea196010000000bc10ba76580401350edc9480401330edc83804012e0a9653804012c0a9652804012d00fedc404012b00fedc204012900edcb604012700edcb404012500edca404012200ecba304012000dcba30400fe00dcba10400fd00edc940401c0372e54100500dcb910401403b2a541001b43d0032ea541001ac3c8032ea4c1003c403b72101003b8032ea1c1003b0032ea141003a8032ea0c100e00f9865040300366194100e00b97650403002a5d941001b802a1d941001b002a1d8410024800690750098765040094002061001941c40261d8c1001bc0261d5c1001b40261d541002bc03259481002b402e59401002ac02a59401002a4026194c100000023c100ba945040060009874704006d00d964504006b00d964304006900c964504006700c964304006500c964104006300a9641040061009764704010021d914100000003c1008764304008401906e00965440405c0259504100600987350404c02590cc100000007c1009872504038025909c100180025884c101e006321204070018c84010130043212040100259014100000037c1009640304024010c8081009009410104034f00621030402c014840c1009100108414100700000cf04010840c10040032103040000007f0400c840410000002bc1000009f040000005f04000013c1 0x11f5221987610904023afd9410904023822cd96410904023622ac9641090402341a598641090402321eb87641090401a398431090402229643109040232fe92109040230d98210904022eda7210904022cc97210904022a1e9987210904022822afd62109040226228ed62109040224226dc62109040222224f962109040220222e9621090401fe220d9621090401fc1fec9621090401fa1fc16598621090401f81fa1ab87621090401f698521090401f4e6521090401f2d6521090401f0c6521090401ee1e9fe421090401ec1e7fd421090401ea1e5ed421090401e81e3fc421090401e61e1dc421090401e41bff9421090401e21bde9421090401e01bbd9421090401be1b912b98421090401bc1b712a97421090401ba1b51a896421090401b81b316e65421090401b6dc321090401b498321090401b296321090401b065321090401aef4321090401ace4321090401aad4321090401a8c4321090401a694321090401aa0fedcb80401a80fedca80401a60fedc980401a40fedc880401a20edcb880401a00edca8804017e0edc98804017c0fedc7804017a0edcb780401780edca780401760edc9780401740edc8780401720fedc580401700edcb5804016e0edca5804016c0edc85804016a0edc6580401650fd96580401630ed96580401610ec965804013f0dc965804013d0eb965804013b) (cond (Nat.blt j 3) 0x4dc48590c28100db48550c28100ba7fb6ea64100dbb72ea1a4100db372e9da4100be3b6e1da4100bdb72e1da4100bd372a1da4100bc8d932ea1da4100bc0bf3fa61da4100bb8bebb661da4100bb0be37261da4100ba8bd89a72e61da4100ffeda9490402b1338dcba949040336dcba6490402fdfed96490402fbfec96490402f9fdc96490402f723bdcb9649040147c80107f000c7f40089a002f12a1328cba9649040326cba864904026edc976490402b0dc876490402aecb876490402acda876490402aa2b6f9876490402a82b4d9876490402a62b2c9876490402a6223dcb9549040089a002a326c2f3cba95490402abf9875490402a9d9875490402662eddcba9390402642ebcba94390402a3c9874390402b0fd964390402aeed964390402acdc964390402aa1eecb96439040225f986439040223d98643904026927598764390402739875439040271fd9872904026f987532904022c2b3dcba90904026bdc9870904023d269f98760904023b267d987609040239265c9876090402222a9cba94090402a7cba640904026efe9640904026cfd9640904026aed96409040268dc964090402661aacb964090401e1d9864090401bfc98640904022523198764090401ee275cba9309040273cba430904022b9874309040238f964309040236d964309040234c9643090401af9864309040236 (cond (Nat.blt j 4) 0x404a8bac963a040434876a93b04017d87a963a04017b85a963a04042e43a876943b040438875943b04047ccbad62b04047acbad42b040432987d42b04016c653d42b040276a7d862a040274a5d862a0402b2cbd642a04046eba8c62b040426987c62b040424987c42b040422987c32b040466bac962a040266a7c862a0402a4a5c642a04026253b862a04013685a972a04013587a962a04013385a962a04013175a962a04012f83a962a04012d73a962a04012b53a962a04023273a862a04023053a862a04026a75a842a04026853a842a04026a87a642a04026875a642a04026683a642a0403bc875962b0403ba875942b0403b8873942b0403b6875932b0403b4879432a04023a758642a040238738642a040236538642a040234537642a0403aa875941b0400e5526431a04037a876a90b0403b9861a90b0403bd641a90b0403e1721a90b0403bf3e1621a90b0403bd521a90b0403bb3b6421a90b0403b921a640a040322863940b0403b5821940b0403b33b5621940b0402fc864930b0403af821930b0403ad721930b0403ab3ad621930b0403a93a4421930b0403a73a9621910b0403a5218640a0403a3218430a0403a1321760b04037f321740b04037d217640a04037b217630a040379217430a040072532640b040375071521640b040373321640b04037106d521630b04036f 0x1013b7b2bf66c1014d7aebf66c1014cd6eb2ebf66c1014c6ebfb6681014bd6db2ebb66c1016d54b6ebb72681016cb2eba62c1016c6ebb72281016bb2eb662c1014eae1fb5ac1014e2e1fa5ac1014daa1fa5ac10169ee7b71a8101696a3b71a810168e9fb71a81016854ba1fb71a81014b14e261f71ac1015f32eb65ac1014a321f65ac10149ae1f65ac101492a1f65ac1015d2ea325ac1015cae9f25ac1013fae1f25ac1013f2a1f25ac1015aaa3e59681015a36fa596810159ae3a596810159b2eb596c1013fa61f596c1015832f659681014fb23659681014f2e3659681014eaa3659681014e31f659681014dadf659681014d29f659681014ca1f659681014caea3196c1014c2e9f196c1013a261f196c1014b2eb25d681014a14aaeb2596810149ae325968101492a32596810148adf259681014829f259681013fa1f259681013f2a2e59681013ea9ee59681013e21ee59681013d87c61ea59681012ff65bf92c1012f725bf52c1010e261bf52c1012e765bf12c1012df65bb52c1012d725bb52c1012cf65ba52c1013a6e7b712810139ea3b71281012b6e5b712c1011c21db652c101382e9b252c1011b21daa52c1011da61fd0ec10108261bd0ec10128659370ec1011c261f50ec1012d2e9f18ec1012cae9718ec1010a52c2ea710ec100eeee5f10ec10119a61f10ec1012aae9710ec1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x72a365ac13c1843f2d4601cb7d96b072e365ac100b7512042dd90a010b86428046a832a1d601cbda87a049daa1b652c142000ce8cf0ba83fb6e2010fedb78043fb6d6014b8642acc842cd4a168cbd4ca4ccd7f0c5bd06837c1733d0d8bb51c83f2dd6010683c02e9d481b75d42b06df66168135d6a50e810875218045843f2e1e015d82200ba85380614e50ac1075321804afd298d380b5d962a043cc32d4860100ca4cad7b8ae52a8b07d2f30a54fa5752e72fb5af68db85950a0afd191bed9430905b0a9432805b00d4325048c07e1b0ba7538045c47ccab48f5b2e70fcb85806e1750ec1085321804ad11ec2a58ca01d96e43b0404682fd2ff4a03762654fd2d760d1b9cbda62a04398b80b4250b8742805188800eda950403b699412e53a43fa0772ab34ecb8d65b04e0b852180488c7a4eeda8749072f6a168100bd91dd3d0e0be0fecb28046bc036591c14393fb0fecb8804ad4c0feda78043fb6a20120aecde803b6594106c2a03ef00d6525072df596c10b75218047dc2ea1d6012f81ba2740b8721804032043546b4e80fecb58042c4fc0b0fecb78051b43fb6620164bdc3ee996010fba2180429d90a012b82a223000fba74043ee9ca0136d3b9b7c962a043edc8601012f5190aac3fb2620143f16e1a23f90fc0179b2ffb6a81014f7aebfa6c1014ef6ebfa6c1014e57832ebfa6c1 0x112f3a51373ad3b730321486010fc521804b8616e58a8100fcb54043b03f6e16011202222a43760780ec28cf90ec04785205385e12c03b6e9415350b612837e1305a542b2fa3a65634bb4b91621a4174da8e96b043f6d4a0100ba52004be431d4860175ba62a043f6dd601db7e96b0432dd860106e0711f8013d94b02b43fcdd449d5f17dd088bc4df41d41d01cc1983bc94b24b017d17313d139da7e96b04914ce82f82847b5da72a0769ba52c12ec4eb0be2b287a942a042f004f13fd13414ba05b8bb10e7b6990241067b5da62a0418c1ec51004ee06c06d5243fa145d44c41e02e990a013322e4435527641a0418c32dd4a017c037f3a16838c3a43bc1a01a54802843ccda43ed5c17accf4dc50a02c0f906fc6ec6cccbd1f8cd4f4ba4b60b10794350f90ac116207f0ba5218041f769790ac132e182c0b2a426ecb7e43b042c01dc2dcc86011e6327640a049bcc84ac42d4c820141148032763c064b75d43b041981a86a09b8c902ea1ce01b7da53a042dcc820127f00dd01d0398fed3ccd90d0bc3b73281b2fe94309041ac3846952a00390c9410710703223200b468ce83b15856f0cb8032dd5010a30cb7538049d828e1ea50e811b90873218054dd902812f32610cb5308042e9c8601b5da73a0769f90ac1001a02e8246d3ef3404b034e4e60670b932f0e15363374e852813713112d) (cond (Nat.blt j 8) 0x47cd4a04945dcfb45fd7d0da4ffd2d818018c38c307406a33585ba62a04a2c68800a115c188c478c7015ad68d8b16850d19ec3fad960107500edb67053f4e1661201723e817a5ef3fa4755a55ad286b07b87a06b81f4d8084b16d28de0be141f94a1906816032e14a0122c1be0feb87804006b0613220630cb8758043fae1601178015e03e45acf845ccfa4e9c1a0bfc4b098cb94dfc321c860100fd55e1884513d57a62700fdb95044981a81855d43d85a0ef85c1795980ec8f996b51f50e48d08a0e90ea82914ac3b8b1c4a0bf0b984a43c09802a0cb0df02a4314c86010ab2e90adc5da73a0403f15721231b527f0670f31653bb16d5e263d3af3e33ed74967747a4362313a13a70ea0eb21af3b658c6410c490be0b884943b08f0af8ca0de04983bcec216e58e8168056f1b20726b35715fa0646c3c0588ee05a96fd8e8eb0f80fa90895f470ba2198c2f42f88807f81e8be838831cc86010e02e50bfc7da53a04af01c43d148c3cc03fa51410bc13500fb11ccdf158c3a83ac05343e97d5a83ac4f4ecc5956e8f94ff51815c15e05dc6e45e41a0cacc00b975005d6e58a8163c60321d4a014f56e04f73761f60ba852806192a42c10fdb87806146a42c10b86418076e3996c10cb8518041fc05615ea50b53f43544336e3266402e948813005275631a656b1ac575c5d962a054f068d10bd (cond (Nat.blt j 9) 0x47890e07a98fd394d0ab1fc0ed5f167a0e40bb0ea5215fd23e3b46273a610773707c00a63250717698e81016e031d50a014bb37c758643a042e87421016c56cd7bc7e17a52fc7d839cea874fb327641a04321cca011681ba4301e26370a30a61260c8742804ead0dd2885e81b61d2a4ec10f81d78c1bca3f0643a90b0405ad5e91f222c5f12325e31f0505919a86a17959b82e02bc6d90b06f98cd2e4ea10d11fcfc81b02cc2a5ca559d5942d01854d48882c0036e14010fed85804a1750c8753804aacddcf9c1a82e61ee98a81483ae1d601eb8f96b043fc8241d90ca0110fb56e82e18ca0186a943a0405b94af13a1ac4221b46293785f1723066209015f96e12b84e46ad0846cd8a0ddc2ea10a014735ef2683603680fb2a192a4ec10e8d86e94b04fa92a4b8210ea42c1758432a056c5bf41800218c541c5d863a04057a5b263b0a507c5b01311a33f91ab6204636aa4a63755be45252e7c5dd06f65365345221bd1ff07d0ae34efc280284718984ce4021d49413600f300e9425055b94a2a1ba52c11c3faa1e011c8015d4b52f5ab5311b84a13705b11f420ee81c494c6a96e47e81ec1f03fadd6010a81b962943d6a42c1fcc5286403f72d8112a17c3f21a43fa13d409d06a83a8ec32ffaa2810e64832dc86010a0b7ea62a0559ba9be52c1015b96911e8452a1b10a23655aa1b31ed5b2 0x51fcfdc88cc8401d484810a8721805d9078154429d486014e22606ee0edb98804b9ceac1998a98a09dccc4c95ad8be4bdccb492216e50a81ebfd98a0490139d7bcf801d0ba1c99db92d0188037251c14e100ec984041858943b214e012bd2bf0a85218043fae9e01b85c42b043ae14e01ebfdc8a07aff26281c85d42b04bd17dc006c4b32315e423306b4a953036fbaec98a057dcbe8af0b885807d697258a812270eca5380400684f04b80a95218052b88b1cf97f56fdb00ba872042ea1c2011621a822c3d4bcf88e99013d1be00852120502b70ba8218052b8c142e803fb2d01221ebfdcaa052a8f6e65af5f2a358ac100fb8ed95a0441f22ed5ea1a54f50ac1b7c953a0407384a42ae3b256815e4c95d42b040612a11fc7f43b2e1e012aa7341fe00dc967077194ca416371bf1adfd6532904ce403f659415bd1f2ec6fd4b042a6e3b196810106f87275e676e009432504cb05d05cd69dda40258c9414751f32b1526143aea1e0112a1701f43aa5291252a2b7c963a043b2a1e011b51e800a47a5285a23736f27215e016e4715622a70a85308043aa14e01114918989d54ab7194c2410a86418047f405e127622c0eba538042a190a01baed98a0548801741e6095e468c1f95c404705f21731e543b1ed6624e85f8620261221402b8400c75340431d4ca0145790a8428c3ece8c05b95ef170)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x51a0ad01c5ad4188ad82e99841a9907507333a074282e4536219e7c3b95ee61750ec1d985439041d50ca016b8014f9f9979d68d3b93c88f01a81ad1b1adc053b0ea53a57253d06c7b26b00a953280402614dc16aa0ba8328054b8ab0da9a2ae0b263906263f460441b4cc802ea1c010b026b060e1bf8ce4cfccf48fdba89c0c4e92370c19dab9acb65bd0ec138a882ec00e453372652b23a3deed9eb650c4241fec9439044da86439055d52c89f81fc2dea3250a81013982190c601fd943090772a192412790b2019cc3dd8cd6fd6cc9e02c6a3258a81dca8439072a350ec10764ab6a45e60ef0149c2dd4994a19d4ce93f88b43b6a1e012403b6e80100dba87049ed667a27977c6384b56342ebb87d65b056dd6bc2c81f4c985802e150a010b85328076a150e41a85d43b052e19ed6f439804ff3317760a2118d12bd8b8becbdc02a148816ab0eba528056a0bf404fb32e07f623424359c401d4c8010a8732805dc48b8d3826a752c3bc37866967736c0e0014c13e4188026149c15ff0725f900c652504eccbbd410eecbf43ae886016a700a8212049c57a804f677e57f53b4a64aa1f4dc943090725b50ec1859432a059b0007f4ef4e62645f73f87766353227677bd07137c1e41e33e80704a0148903118501f0bc0267d06a241ad3a0ba9e38007e4bd4ee5f67756347bc07037b1e33e706f 0x1061e46881b0e4bfb6a12414fc3082ea3bc7673642762350cb842807fb699241b8da62a0432e08601528534fed930906e1364ec101bf01c1dd1ef4190ee5d98de432150a0106095af559836a14a01854a93b0405a913a6f6feda909059945a3b6be5ac10da64280401365a50dde0ee41d85cc287fb6a4e4101bc1bc84d0199da9ecda3a51d5b5fa4bf4c84cede9dcd84c883ab497d90061e49062a01950c4a2cc67408ae54f538599806ef6f113315ddc195da5ec993a4195b0bf1e9877e83207353aa3c806443024a3ae73b7e44115bd48ce84c52885dd2c83b69d60167e708ee9db652c1438168864d93b0406e96ed12f6eb2c18740628c185d95eb953a000fed950559cbdde843b6e96017e22fa72f3a4005432005d429fed943906ea3652c10a84328059a4eb02a1d0a01331ba7d94b04ad429d0c6015e663052d01b8db84495773b7a42ce81cb5ed80372a0417b92f172637b0b75428056b7b6be62c13291203733694875e846f00b7534043b694e010fd1f846b0eda73804d909b0ca2ebb61e812acfed8649058850993f87c806786b80fc39cc9dec037258c17e572d66d00c6420040310c9413e47ae2e66fb370242a4c8601fed9329041831008632504bf43d1c88dc5bf88ec2d4c86013f2b5c863a0403650d41c86d94b0405616b76e10b7532804fb400ef53f5606ad3727b7667536) (cond (Nat.blt j 13) 0x1060dc1b10d41b56fc1b9fd8fbd12c38c988c072343b218a015b426b4f485a942a05c99d99d90f8524c27976784ed51054a80cdcbe90a4faded000e37e7060c02dc7c43210ca0128cd7b23e52c1cb8e94b05094ce005fc7651ad72907a1e90605b4430743e01d47b02fdf8c182c0b34287b500dca8604036a50c1060b818d0b01916d8195fb4187323872b608b86d94b048e329b652c10670cb86280443541e80b8432804cb32e3652c13fd7a8017d06950a03c01c9f9c02a190c1062061b08c5c90b9c1b14ed4fc2d9ee818230aa3ff7ac0a1756bd9a8ba12fdcd83b6d4e01a86f94b07b6be52c126fedfa87a04ba03b5d4e013b875da42a05e80c8edf2a1681017ac5f0ffc39c1914cc18b61a10697befeda9190418b7863a91b0556e64d694afc299d6e18e81b5ca63a043b6dd6017a3b7da62a04ab078807655781ae1ad005d1cc0183c0612216f42b71c299ea9fcdfdcc3f53f7355fce2710628c1e8aa13dc517d4fb2f92b93eb764736776b8d943a04a9032e0ca010043f4789b818a07b30a33b02a82b40864328045e53dcad5d81ccaa3650e810a9017d5ca85b8fc5b2418a10a07a47ed074060d994f1143b6996010b83ac1fa6ed2f23e476f36c23da64d93b04d539533a8d942a044a405b972672216a553b49f81f1e81fa5fb4036e58c13ea3ec5836ea1e015730edb878042ea1ca01 (cond (Nat.blt j 14) 0x405a24fc36c1a66f35fc5e0019cc18887b67ec40762337108e99f42748680077d6721ff6223700076320058d4c3e517e119858fdfe03b6a1601428a87d43b0450064b801c1fa00a87500497e57e9064edbf5badc060bcef9cc489036302fe1870b873280473bf4236f401937d58ff896f3019a585f95ef36708df1517b3fd204b001f562c2e000ba852043aea160137a26f3ba3f417363a3fe3b80ecb85804076d1f17e14ec7bd7b9062b0b00a862404f00dc9860445f218193100a83200517b00ed98380407681ec0da8628046112b02e83a801ea5ed7ae064b1b992f4d0eba328047a0076463b1e80ba862804ce02a18ca010a7632804594fb83ae9d6011e362b1d69d68e9f658a815be2ec01ac129d6dc4e800ddfc21d50a01006fc18a74620f17f5060f818620e507743a4607e73fa0ac060841e01e97a818f207915dd7fb6502410b4539064816855fd4fd2ed6fee3658a8117b27536207da8d962a053f50cc49cbfdef97f4c80bb4c841a0062a62b0ed7f1060e83850d9f8cfd9106e3c806c11e85eac3214ca0185a943a0406271b877443b0a52b5154f41ac784bb0c0681230a05730ea7ee060dc183b0704390715e30723f50be4337e03f32fd2b0853a42b06df214e810cb853805edcb98062376c7301b4202847c019d6ed0dc1903fc1f07cd5ad5bc399fa818330ba42f7bc24a 0x1135063e1b88c0c07fe0a32ab6a37a401c99bb81839060ec3849fcfd04cc59d8e85ac5a48064e8ab54f0ad8ab802990cc12bb67bfeda4390436190a0142387da42a056e83b61d6017eeed8f96b0406ff0ba278060d04b0eb44ca8da6b045d89d5bd9cccab802760b8060f8186653537b1750da8758040066c068298f646c10fc001934060b82d09c00366114106499bc81a9fa4ffd7e82861f258a8147917c066a83b21d601378262c86ed4b05696d7258e810eca75804fd7b2be62c100294c8601175532b5c873a043fae96011fa1f94eec87d42b05fc00061ac18630d7b8267c241cc197f3b523853e00299a1e94f95757f400295ad43a1d4e010a97538050f0e7b301acd98c182c3b11e001b983ae9960173273a5b346707b01ac1ab818a4061dd090193c7b70eba828041a83faea20100a96240402a6080157a09efd8e8186b7372018753406aa07a7f4060d9ca18b42a5cca016ba061f81936060f4de03a14860100e8754050c1e9c4f25d718ac1189ac4f1ff14843ae5d6011ff7190241dc6f43b058d26318ca81001876064b9ba7f7190e41061abaff72681001b98b4ec83aa1d601090c9a8108819320bc77d6246e31b0060a54e807e622a00643200489c19090ff09b0c06a96e623f001a4183d77f00a8754046d0eb0fcc18322250ed98580468ed7258a814750eb52180403ae9501))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x43c8192101d804c8bc018be0818e0062d81850c0376f5ad06007c1bf1ef001929063b42cc18295be72607026701cf84c0bb818be062d1f42e101e961bd00da870047b01e0361cca017b86e10018a773b12d2eb062ec18b1710aca53c00ba750051e13cc36e9d6016f41730ba532804fec18b43ed4f52818e4063f88ca5d43b0418f700ca850044b88d94e418e07ae3f66756bb0cb732806df650e8112706899a9daf6df658a8132f01ef828c0731061ecb85cc0f9818a74e220bb8bb46a61d2a42c16b700afc18ab0629c18377f77260604a40e83450deed3b13a818bb43eca7d43b051ec1cc06b607e3e64e8a7c962a050ec1c51e4072e7b31f76be42c012fd3d42f848448800fb2b9061d519c18a9062950fc2a1d4a010b30f74a5064b4700edba204ad9289bf82e2e9f65ac1ba8d96b069f650e812b20ba732805fbcaf800ef0744bb07301c843cc18a1061dc21d4ca013f05ab061f1ed1ccdcc55b5acc18ae4360ec0714b71a00e9003c4abdfb500b83c0369914116c72d0db875807b6fe62c17b06ad00b875405091cb818a976b6b20cfd8722a0edba680559402a97696b072a72c7ad065ec036a50417387b022985a432a04032614810a20aa062d9bb52ac1ec00e72a57b9066a9d95ab1ebc29d0ca0172706289ea1a95c95584fbc02a1d48107d17917217317d0ba76180407282a1 (cond (Nat.blt j 17) 0x11e47261ee1fa005e85e11e42e9d4a017600c0336176178064c067e4062b9df5fa93ed2d53cc3ad9e5d52a4ec147673e00cd018ee065a91907d432dd0a01b74d93b040063b5fe4183f3605304210018ea11e3677ea062a9fa0186087b962a0419b00f3064a5d988a0ad32e1d0e4172b0018e76cd9128827e5060f419ac064ac19637bf5f072a063b52d1980006398cb05b818e86801d0c8011340ab07f342841a7d362061b52e448c19f557c534064f521418a3061fdbd81961066f87d07b028319364ec11bf1fe3fa67fba6d93b047e1230ff928998a1698ca81064d84b14b50f50d8c98183a1f972562f4310018e377a063845a4c9ddd8907d47c069e5533e061a544720ff478068f453f2212b8182d1f30094303040258c0c16ee72272ada87439051f44a19840776165062fcc8d2c54b199858110fb4740096327041a383390ae4a85294ed32019ef9bec3dc8850ac7c69f650a810018ba1620b87528041d51d0cb44527431a045b51dc013f062e52ad498b3344a30d490fb8bec18390018b647132a3e74a36f9060a878d4844800062d44f418b72fb0ba74280480a64a05212f80f17b6060b1afc3b650a011f81ba1e8a74d93b069f64ca816f44200047b60680a643280400819f57a47370689418ee32b76f0660018e114201d8510c5a1f91cd41a346b5063b1bcd5951ad8ce17258a81 0x1b8ed97a052b0ff729f58ac136201fcc5853bae9fb5ac1baed97a0418ef975d62b040064e419355c197f063d5b80b6bc0e87218055dc18eeb75c62b0419755225a67b23b70603b20a906ad4db92b86a43aea0e011601366736bf7e54ea0b8321805c883add4e01b8c753a07aff71e81eb7fd6b071d758ac1063880064bdec8dcc6d583aa0a106ab418eb3667ba067a0be8196d065fd4853e42a1d4e012f76fb12a27e12624dc46bc33a7b87c42b0418c192162801ebc18e800eb98404467e063855a15903a9c8601a7b962a04006a9818e433f2781200698c1922065a8cddedc18be1048d8cdba429cc8601006b159d9b418bc063d818f467900c632506e1f18ac15f75ef63137d2fe2fb12200d9c6a4192330df81d51e93d419e87767a421de80372e1410b87538053b02062f5eb1a91aa14a91e93ac6894c9dc8bed9a0d8c18f1063bd7d03d17b8006480698d9019bf76f77700b8752047b4182b6fa067e11cd5894c0ebc3b2dd6014324e81ed567220cbeda8a040063f0d806881a7a060a1bdcd9419bb76b4733b91158d1c14fc3b6e160142285ba63a051892b9b9c0063e4cf5fac9993addb1ea818b57a471a814892a85b1b98f812b40063e11bd3a80190c941069e4f3159959019354647e92c40818b3182800063d8ce818226f1066d5d941a6b065c11a94e48c0e990a8ff4792df650a81)) (cond (Nat.blt j 19) 0x122c25f941b2c57a5f75f5069e419e60f3327067a01a67062d0187a6e17f77a17e700ba722040258c0410edb728045060c018e15ae5685a60eca72807729d5241dca7439042c1f8c29c18f40f43fd0019a1066fc18ad093e13d57918a02c92d52ddf88298fd03ccff0006680898f913dc2a4fec3c905250e61031464ea2d8d57bc19be068fc18ac7ef77d1c808193c4f46274b600197f2253e33c394a5ee066f41a3e7ee0a83fa0f1524005321204021d4881008532504021d4d814e56300629dde1cee94a810edb73805ef93c15adc902062d53b43ed0a403bc00fed930445a0007f13edeec18b8067d83a1d4a015b41227f006ad818b51a85a01ad17f0178d7854dd3855d43f43b29ce0100ed81a357fd2bc5ef5e1066c00065c419313b51f707a3ec0e306bbcb8158c1bc1a2a0678419af2819eb068d0aec1a7f6265e05be0679caa41c54f0192773e00c962604b80b845a0037218413a60649de89dd84effb6442411f5139084fc5538130107bc0060e0ec4182026587da62a049e1d9c0065ac3ed5e8eb4af80a87c92b05c8019a92250019683ac0660669819b80713e30ba06b994e819247f36ef37f69bada8d4cd14b25b75a76f3063f819105737f731cd4ae13f2d729ce81b85c63b042063e818f857937842456901fec19655700a972180403590801c97d62b06d725ce81973d42b046 (cond (Nat.blt j 20) 0x402195b400a59df4028700dc64704025b1620082780f200727746a0062761aa00640ff80150c81879004066a400c1b290034c18aa0041400c1a27002068e002cf26d061b97e1ba16c401c8066989389b10a8d33067b4ff069801a7f068d81a242fe07567d1355a306d90cd441b65b032909fb49b5b8cc846c41ab532e33973333732b33677b00d18726b210a4cbc1a2367c5a20c6d4ca01a3f068d41d04d01b6367a4fe3fca5d962a046f0ca4cd1dc402d09db9018a4063e418687ea22b76800328187d0032675660050688801418240060628401418a20040628c00c192300206c940066e4197923f06290ff4186c5ab6819697f606cfc1b64301a3766e483fc2e43c402e1c8811be7a506cd8c00b732504c9cc98021cc94100b8736042846068bc8f01a05069b81a252ed3261b206b5fa57f06989898032a0c81067d1dbf29f65ac126f83ca72a0468deacaa8af80237066c4206aa84291b927ee062f54997894a41a374a300fd08d819b00c916a0e80b077d4d5b59953a4c801b2e45fb4196c060ec18ec3e73ab7355b91a8068895f41a205b10eca8580418285795e00608018f33f10019ae3dfac18f0068b81a3006aa56801aef065b038c18ee6401cc8481069c019f75b87340689c6bc193b22e063a5de8025cc94146e1a8a5b973a043f6e96011a8ba7dc6b047846f00066a019a63ec 0x100311b59d4e58ac10034c88400c18dadc0089738003064581a906d94851819c88099518cfe0991ebc18bfb5c872a043e800818418af0136030616b4260262261002249fc00818504600032a25e60040cd9c0118005067b40181b7a)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_case4Proof
