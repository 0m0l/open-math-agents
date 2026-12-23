import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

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
  h 6 9 11 = true →
  h 1 2 3 = true ∧ h 11 13 14 = true →
  h 6 9 12 = true ∧ h 3 4 5 = true →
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
  h 6 9 11 = true →
  h 1 2 3 = true ∧ h 11 13 14 = true →
  ¬ (h 6 9 12 = true ∧ h 3 4 5 = true) →
  h 6 9 12 = true →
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
  h 6 9 11 = true →
  h 1 2 3 = true ∧ h 11 13 14 = true →
  ¬ (h 6 9 12 = true ∧ h 3 4 5 = true) →
  ¬ (h 6 9 12 = true) →
  h 3 4 5 = true →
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
  h 6 9 11 = true →
  h 1 2 3 = true ∧ h 11 13 14 = true →
  ¬ (h 6 9 12 = true ∧ h 3 4 5 = true) →
  ¬ (h 6 9 12 = true) →
  ¬ (h 3 4 5 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 6 9 12 = true ∧ g 3 4 5 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  by_cases c1 : g 6 9 12 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1
  by_cases c2 : g 3 4 5 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1


namespace OMACombCase1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,true)],[(837,true)]]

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
  (cond (Nat.blt j 39) (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1ca95409042c970e7a8dc96a06e3725a810e60edb878043b61ce0187ba95a061ed94a8100dba91076d950241feda9090403b6d9010eda878043b594a01ba8760905977252810dcba8807250c8241cba9409061ea50e810145565db782902ca594c4241b7ca96a041f42e194a010a607fb8dca6a042a61e994a810ba6528042ea1ce010fba87806ebfb5a81987320907b59502410b7321806df594e81002e1c860107f2c60261c842410073210041f03fb6de010fedb88043fb6ea0100dcb72076dcc424100dcb82076e1d824100dcba20402e1cd810b83218041841dadf259681b8c965a06eb2596810b75438042e150e010ba54380661d502410b87528042e1d4e019752109054dd90a8196421090617259281a5c964a04b0dc85280773aa6281ea97609042ea5d6010ca97580402ea58c16616a592810dca5280402a148810261484241a8521090432a616014837294e010dca858054ea1ca81a87c96b0400b76528042a194a010c86528042e594a01cba860907b7218241a965409042ea1ca010dc8728061f2a5a81ca8760907b72a42410dca83806df729a8183a652a072995024103fb7242410dc9658061f725a819652109043b61ca010d8652807fb618241 0x19842109041d83fb6d6010fc0fd0fe00dcb52043f8484489c177125127edc94090449c2dd4860112812912b4402ea1c41225d4c824112b0075321044ac3b61ea5928187c964a072ea582410dc8738044b44ac4b006ceb5c943a06d7258e8136a50c8241a9632090448ad72a528100a96520541600dca65804f0160ca8758057cba840907b72a024100a86320443c02d50d01b5c964a041803e06307003d94ea10a810f61260f8004c002595141703d029d90e01736e9d82410ac132134ca63209044d450660680ba65380436994e01dba860904d0ad0ae0b00af0b20b10b3001842d4c86017ed7618e81b5da63a0490ba87580402a1d481ba8c96b043ee9d6010a8642806ebfb6281ed86409040da87609061e990a810feda8807b69902410048c18037258e010dc96480448848dfca9630906590c82410b7643806df725a810edb758044742e194e0175b863a0492006c03b6e10187ba96a05a0ed875805c87b953a0661d4c241701d4c8601965320907254c82410a86538061ed94e81b6dc95a04e5d80ed653805969b71d780005321004014c848106c0075213041a4021d4901879542a041f02dd50a0100b76540570e5fedca0904394398372a62010e6) (cond (Nat.blt j 3) 0x10065427041a82c46b06b46b82c86bc6c86cd71bc1be0600fb8758041e86e460f50e80e9128b5d643a042e190e01ed6420906e3fb5a81002c04c2eb25d6811b4347e8c0f20f40a864380448438adf2592810b54318042d5086010b742180552a18a81987420906618842410b87438050dd88681007b828c6001cc32a596011aea9642090401a3186807004b86ec1baa5f25ac1a8532090451a51a387a965a041d50860196542090400f7079a7532090402e1d5010dc9758043729d6011790b8531807b724824185a974a054dd08681a74c92b065d0c82410ba74380401be0bc1461c06542109043c41d9486017451bb0b90dc9628072e548241009652104006113d13e06216216313800b8722044e801cc848100752100401d4848100b73250402dd494198731090661d4424113c00b8756045944f058401d94c01281f01bc192d761ce81b5c873a041b8193b61d82411a20ac1641a407287dca6a041c81cc1e8417f00a8722041fc3ee9ca01005fc28068428a0e990a810a2002cd313d13513e13813f1600c5f8032a58c116d16616f16e17c005ac58e614c82411600dc8538044f800b9122cb954090401d084410074213042e5d06010087424040261d1c1 0x14d4caa42c143fb70c2410650dc321804cb2a4281fedca9904372a1e0108f17c40000987550449c4a07cb8760905387b965a0402ea1c81badcb8a041946c803b6e9012a21b31ec1e2001ac78db1b01b21a7a86c90b04784a80022422522622722a22b088d08c48b86b86c05a85b07e07e47ec7e87f47f07f8023517013c23712d16b13e07707f2680a023223a1a0006ac5b06a9d4ea42c113e16e0da875804212522212616b16813e17d16307d164173170172012feda809041b43b69d601249e05e29f725a8117913f01700ba903061dae42c10ba985805d1b514306300ca901041a40876c90b057067014cae42c10ee0dcb53804900cb75104aedc7509040372dc011efedcf98b043a8317816f1aab86c90b049a002681f72671fa854c90b0400b81f71f81fa1fc0b91fe0f417422507200ca973040b75c90b06dd7282c160000cb90304032e414154032a414100cba0106e57282c1876ca0b0488e1dae82c10b9543804372e1e01b85ca0b06e1b282c11e813b854ca0b0441630b40b32350b50e32341f21eb1b9ea95409047a06eedf2a56811e4004fc480314c860113db53ca0b07b714c2410dc8758040372d401fedc809042d4006e07642180661908241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x13ae1f65ac10ae875ba0b061d6e42c123932523f0f50f223a26126d33033227027326227727926427d65dcb4a059772928127dcb4320907290c82410edb438061ee90e8100dba4107fb690241272a87b96b049e09d49dc00f02680e023522c0bf267326003fb6c6012a92aa2abb1d760a04aacab6e1f25ac112c2b9d98740904ad83fb662012b213023c2afb7d865a07b65942412f31e522d2722b822fba8d96b0472eaa87d96b061d2a42c11f72f52f72f62f9b7da65a061e994e811f600b8734045d0a98027127027327527627400ed865049c43fb61e011e000da870076995024100da767040008760304021d8141e98760907e61d82410097603061da602c13c02a1814100a8705042ea18e010ca86380436a18e011f7dcae98b045532a80b047ccab8b94326926b26c2702732752762782792a00a87538047949f03942f0007a6cb882d81cc01ef1b01ee753a80b046883078edaf98b042cc1a01c0afc6fc1a478469c01682651691ae1a11e01a60e01a71b61b31b500d06800c86050403260041b93c80b0437218e0100ca903041e82e4c860100dcb84040372e18127306d00cba91049f418419baa4c824113d1a2b5ca93a044f40654a90b061daa42c1 0x12e612207512c0763b53b72f52f82e72fc2fe2e93220a70a83240a90aa0ab0ac0ad0ae2ff0af326323325005f86f9716c23516e0712e32ba0040e4876950b04021941810e1010c9d82c168af4214c86010a53218049f0ae802150d0153a760a049b54edd82813c03b72541248cccb8cbccc08d09e4cc4ccccd49809b02a2e9f25ac1ed9630904980aa46c4beed7190e81edc64090422772780a927a1a727c27d00dc6a1f71ac10a927f37d37f36e26d85a643a049cc9fc03a1163854b90b04372e160107e1a9f987409061d3242c113517100df8a80a9c0361d4812a000edb740403b6e181b8ed75a0402e1d401014c9d82c10b97538040261d5c11f306f0e70e832c760a07fb71da410dc7538045087543804361d4e01754c90b04dbcdb40f98750904c8048c29d50e012fc0d75438042c47a9d772c2814dd6a1828175b860a0480c38970e3d9654090449c1a4d94390a94abc012e2a60fe2a5f965409049c8d8fb73e5ac10dc653805953242c1019875a90b04ab03b6ea2010c49c9fc3dc9f8cc8cf6e32a5a810a5036e1d42410b62c98ccbc9a43f0990ce8a80aa8cf2eb725a812a127c87ba65a04aa4198a9c03b699012a426b00032180c1fedc6090403725801) (cond (Nat.blt j 7) 0x130ef8efcf8003fb6d013e013a3e23e42683e71370b142de96540904bf8d983fae9e013aa3f0367ba8e96b044fd088613e3e3110bf72ba5ac11a50ca653804042e42d4302ae2fdcba6409040873a90b044dd0a50b50ac01a21a332c960a0402590041250843a8cecd33d3320d8653804032194010ebed8f96b043990a4ccd0acda4dbcdb0cecdc0dc8cf4dd83ecde03f61ee50e810fe00db94107fb65024100eda9504dbc3fcdd8dccdd400b96538045ffd94c82411ec987f65b046ec6e4a8800be32f0bf0e000c008540104021500c1008640104021d00c100853050432150e0112a06c00c8654041a82900321d8410f32210d8743804298fe029cfd82dc2a82a05ca1f7196810b30b40056c0261004100a94000402a60101000295004100a540304029d004100a74030402a1004100a530504df832950e0100a730505c0a7321804d8c40e436e00dcb1204dcac72a02813763b20a12f433e2f60e903fb7296410dca80804ebc212006e2710f30f61211fc00bb8dd8021d4dc10075430041d8c0da7438042a1d0e0100a76540459a1d2e42c13bb17d00800753050401d501410076501042e5d4201432750b04b8c19c18c2c48d420b413133f3aa0732e42be2bf074 (cond (Nat.blt j 8) 0x40261944198651090478419029d946010b765180593e268736a865c94b04896df218e8147a43a07c438077430a75c94b04032a50c1865a94b041d47cd81f5680872940b06196502c1437217650a04046b2ed328160363007532305198f8881e62b442f07846746c2ac2e03312e50ba965804347f3602244aca9b540a051f0dd0b911acba0042940e907b0ac8ec8dcd1b2a2d502814791ec008a0eeccb903bde653209054c9902c14ad43b87c965a0661f996c106f12243c00b7534061d6592c14263aaed964090508cdbee9f65ac133a0ba75380518e9f259681ea9640904adc02a1cc810ca8738043729ce011bc002dd94e013af3a407c3a23720f6ed965490493f63f9738540a061ce502c13f93273fab7c943a06e17252c1e943209043ee14e01d65e94b049d4046217a3712d8ca502c1b8c963a06eb258e814200ba3218060ca502c132a940a0402a60c810ca9838051a3b72a524100bdc43e7745ccfa6997252c1b7d963a04efcc8918cef40087321804c9d50281875a94b061d7252c1eda940904bdee36a5a81420ea965490400065403040195014198654090661d902417801d500410075403042882943b03c4fb03c8da03a01fcdd8035d95012b9 0x400075434061d650ec11213fd00f921d4c82414720076536041d8c8601986320907e58c82410ec2a719194b4a00d87308052821ee98e81467da63209058caa42c14a12928d2b08952a91bd2a0007e0a200c940305dfedc40905b865dc4b043b618e01010ec4ad1d84b51dd1e03b614e0143e0b985dc94a076ea502414a14a300553107827a0ed1230ec0eb00194c860143d1a20d5321804a52ffedc94907b73ea6c152c2ee853b90b046b48aae0f242c14b810a842f8ce3e60c82412e12fd0642ba705efea5902413323ba011954889c20caa42c100026194013eb653940b06a594c241f9853090508cae4bd53e49e13b14f728281853a90b04ab93fd4846910a908bb7f2a2813ff2a5024100e983fb6da014a04a14a23a6db632090528929129802e58d811f82635909cfa1098eeed7218e813af3e83bb3b1d96320907a58c82410a33f8dc8e96b04ba53b72a4c8241b5da93a04c00a8763047dcfb82c369fa5ac1876a94b06d769ce81537640a04fc430a887a643a042fcfa939cef93a4edc0ca7320905ccaa42c14e43254e675a643a04eccf98ee803ba3bbbadc98a04eecdccba4df61db252c106f3aed86e94b044f8ef0ee80448f8fc57d98654907a6195241)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10e44ae4e9091d858c1a49e86857a42ec2f179c4b41c0cc0cf83f85a000b82390096535048e802614d412463b85bc117989a4361d46014ee4e6759321a043943cc3bc399216f0a200c0b55e1876c93b04e0a0580fedc83904dd8320c86010b5011d6596a52c107b473876943b0401b700b9652056e4372d9601fedc939042a82ad6d8324c8601fa9320904dd90cb242c10093203061daa4ec10713d2fc89089872fe1653bf75ba93a0616ea4e814680dcb758048c2df258e812ac13b52b53b0a53653a10e833e327640a047f8294ed90f804293220f22f45760a585a943a041c15b54e3e50c82414abedcf94b0489ee9b712c1b8dc43a0616e98e810edb8580400053205043dccd4cd83bc02e1d8c132e00cb761048b08c03f0021d4d012300fc13975c964a041dceb0bd4b9c3fc2d402f75dc4ab74ff5e481c41c95f470cec4900ca9610404aa10bc81acb9001cc81410601340dca63804a844c002e52c0f986549042e8cb8af801733a92f11740ea00fa965041b4cfaa1fd96c10b964180548bb73ea2c1fa641090548cfc617299281011f7ea595241473477232337011ad5b55b80372610123342447a2b320372a5a012b7fedca49051ce197292c133246e22d 0x1328540a042ea086015fea8c542a06e3714e8148057c0a957b12f069758643a061d6e4ec132a5e74355e9b86c94b06df718e8157056e00021d8dc11285e31270d73218042b4035d0d010bded7f94b042f43b5d960176dc43a04056000dc964043d837190e0100c654107fb715241603f15ac3f4014c80c14bc56b0fd0fe1e90052101046f835d94e013a24ac53eed7f96b043b6dce010ed751804c0ff12024021950c19865209043b83fd1ec3b44817f0eb54fb2a195241b85dc4b04db1cee14a8116c26c0edba78069ee14e81015814d55bd5c15e436a14e015703adba8dc5b04ea8075dc94a055e02d4c5d5028153e5300a87318055c95aadb72528156a87b643a0400e10087535043856872e50c2415735a2875b94b0402dd0d01564b7dc94a06e372528152575b843a0405ccf13c0e913c401d94c810097533052ad80098537049bdd0dc865804fb8427f1344fd0edba58044d296dd8e815677c00620eb5f7604c8ee42dc2e58cb242c100f986504ad2a3718e813360a8321804df20cb242c1832b90b069f718e8100c873504372e0e012282ed063a5b873a06193242c10dcba5804fb52fc00f900a876504b8d6d94dcab49881b4021d95c127a40025d9401) (cond (Nat.blt j 12) 0x15f3a76c93b0579d3c86c08b06c6df618e8100021d8d410a71ad096f169158c9e83005ac8e405ad5bb5ae2245ed0048418cba002e595016ea4b21bd1beedcfe9b05ba3fa61da414a9135432b90b05a4245b846c5b95a400ba984050851c54810caa42c10dca4380690b242c108cd8db8fd91cd1e92d80398f41ec02a1cd010ee0f00f33bf0f40f65b42538978aeb2592814402e90d810ba4218049b4ca9d0281091d15c11b4d8031003ef33e421760b042a1d0a01004470f98764907e619024112b00ff55a43a87c04a8026e2ee0074323040261cd4100a7434069f258e810690f2a7c964a069f218e814a25b00b8000261d4c1426428211d97b93b58f01958fcc0b70d6e859c2a21d658ec122462716d5ad62936a0600630625b05b2014a94cb242c12a81fe2a94613f152a502f9990b8d6ac6881e92ad2dd342057d4215400e2009865704025950c156d009754704026151c15a64e598432090429818c3b85dc5e1a8c032e4cc14640f06c218c860112b0ac632b90b04372d8e01b65c94b05207653280402194c015ad0c865380403194c01123fedc86904fc0fc442332b35aba7b653a056e8372e9e010d5ac05f223152a233002ea14e01a85c94b0486150281 (cond (Nat.blt j 13) 0x43b56c43b819466ec32b0fb0a412a3b1008754307b721524122e0c8530804014c404106500e95ba42ec5a8bcae9f252c156d16a6220702f307a33566c00d964504f841d6df2a5281ed9320905400864340489c8982d8c8601007653405daa10e81b76c93b069db64ec100b653106ea3a52c12a20feda78076a3a52c1b5da83a0464b4a86c94b072a0c82410ba865805960c868101cc772ba52c1073b7ca43a0400087633049e0196df5d8e81276143660875d93b043990f49b405bf63f2a8b7d965a04063f6ad6222b96a84396a943a5f943ba65d94b050f001e61eb63a1ec0f11ab1ed0f215aa0e6aa0b75408045fc02dd8d016b95e367e6394322e1726b7ca63a05c8c7bc02e20b873080401cc80c122b00eddaf102346f21d92bf42e1e569accde17d179d6f2d72a0e8157a5795e722f5bdda8320905bec8fb61fa5ac16245fe1770fed858058908c48da1769ce81019ed9f401d0c84106c0fd2a50b874280548002dd50415b4d94320904a917f56d48b2a1f652c15fd22e0076434057d46e769ba52c1b7da63a057846f5bcdbc405e85e95b42305eadc9320906ea324ec11221c18d9c3a60c824132d67106142f063ba7c93b049e54b41902e9d96015e627a 0x106b005430604e9cea0ea4015040410054201040194c0413a700642010661d8c2419876209049fca810391c4e9801d0c0412402a61c4167b6b04fb00a9756047802a550e01340250804100943010426e84657ba4ea4ed4f801a9d6a5a00c530305b37801e8c34292a70085303040088d12cd0e53fded13f16a11a0ef9595191181194076a5ec1b766276c43f7666e25ed5e05257b34fc014b1afdb818c8ebce94ecd9530c2c1018e8ad9cd5cd9cdd8edbdcaddce1ce9cf0184ae12bd5e53e8025500c10095405047f4024c814111ae9d89aedcfd6f5ba6df5d968173b4ae6736bb7a13767666bd7206a04b677908dedea1ce9ea92d52d003787a53794fc002e1d420176000b87520578401d4c04173a3ab00854050476756352f44325625a77224b94b600ba53604030c8141ba9c30b04ccd3e00328c8c14f400dca3404c852f4000b530306d4f0c2c100b310104cf800054205042c83fb6d2016242a06ff720721363db43209058900372d88172072272447719b9c6fc8e08e72d8c824127f4e11e611bd5bcc1c87f821730ac66662e5ec32477962301a90c9d4c2812b22801e806b32167862000032e50c10f500b94360402e595814ba5391bf06c0e54ea0ec))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x42b5ee83c5df41bc0150810129ddc1878061e4cb5decec54d5e899adde81fc9fc183b7f26281a5b764a04c643921b045fc92109041b10d88428107998762190401953724a8169c001abfb724a411a6061b53b5d4f24ac1854c92b046958b41fdf40a841f02950c601182675584340f98762905062063c013f9621090470153258a81854962b0437150e01dce985a0404ffedf965a04d3001b84fcf985409053f17d4b6312862007302dfc1fb402e9d501bac875a053e12ce1db24ac1c87f96b053dc29d88601edfc85a05887242c10ed54380553718a81018e41929db24ac1547620a0618b242c1f986209055d97980190dc842813d52a1ca8125efca4cc352ec006806a0074201058881ad20a321080401484101007210404cfedc919041825752c91b0477f0a3b872a05fb4372e8e012a953242c17b5badc75a06eb1d96814af021cb246c1f987219057c16d006ff335a3b762a043b6e8e010036f87f97393327b262e2201e96e1928101fd91d96e29cb242c10074325048542760b044e97e029508601b54c90b06952e42c154a760a0568c8954ee9ca81467014855f9695784026c4eb47146e7ec46d5ae0000c84101003210604010c80c100432050401084041 0x10fc0087627040218c94107c06390366e6600638a152a42c10018be0b96ad6e9776876c91b0418ec853961b0551d84281fa961090400628d3e1d7294f9181857bd3e818f23235a00a4063c0f960ee58a8183ba72a056881a43e95fc18e6319940393d5a0854218053d40321d501713d418ed57b07f063acf815fc3fd5f08c818a40b97428042e9d0a01006421307ea5d0241a74c90b04463d062f818a7a96210905d4e58ac10018216fe00ca92305d4ea4ac1003d41876061dc4e5be401d94881061e1f91ae050638018bf3b453f0f30ec2266e40ef67353b962a054ee1ca81621caa42c16ea625008d5e8818b0579062f81fc18750b85218059c9afdab818b26310629614aa42c1622062e418bb7bd7e453b762a052c03b6d4e01b5d864a040061a036150e010e85438042150c6016eb00d8654040361d50100e875405ee40361d841062c21fb65a81cba9209049d018018ac2a1daa4ac1754a92b05d5364ac16e400ed75405ba01d5ba81d9acc1d00063fa9620904025880c10da965805acbfb64824100da923057e6152a4ac1061b00fca910904032a44c13a1edc910905ea0187f01db9ce9dbc02a1d5015b90a8752807fb72a2410a854380418316b3) (cond (Nat.blt j 17) 0x1008764304021d0d815eb0087426041e19c59d96843a8197953106394ea989d1ac5cc4acac0197746c5f000ba8320489562bd421c90b042b02b4921bb0196d4290659c4626064b82bbd908424166a5fd92c10b0064d0075ca94a04fd3ea50824146975c942a04c380062b1f99fb12d54943012ccafd3a419270649800aa4ed7a773a942a05ce994a8153e50842410648c03e591413e173a642a04cbe993242c10ed753805485902c175dc42a0421d4860101d076210804214842010872108041c01c60ee50a81fa96219069cb246c1fe94219041864064caea7246c16b07b1774a62c91b05d6a59281752a91b060ee98a8183b752a06e9b252c1b75e94b05eb803b6dd81642c91b04e0ed7528057b9d7719281000150c1011684ee4ef546320a053c95d0015081810b40053204053b8019480410075201045a440b000a8654042b07620063cc187457f5da0832108040139062ec5f418bd060a5bf480609019263ba060a1ccfe5908241642910b04182d6f6060941ad3e818fa06c67906d72672796431090418bb243e849c7a5fcc02a1d841063b428508dd4ea46c1ca7f96b05ce400f90b1236063f4fc88ddae021286d8e5eede0000c84001547210a04014c4101 (cond (Nat.blt j 18) 0x400042105041d9082011004f9edfa98a041a25064b8006506f85b963a0419c18b36a3720b8c964a0419c182a4c213c17b060ac1a01a40843962b0613258a810dc84380407ef131766066e5ecce8ffb72124100cb85305be01b9dfea96490403aa594100f987506617d92c100cb843059f832a5d2010b96208042e590a01009864107e5d0ca4107c0b8421805187fa988241b7c864a05fdbe61082410b74208061d298ac10018f20678032a592012607bb43a77f064eccc661fe5ac1063a7e590ca41003067959a6a594ca41566012d85d92dc032e48c117947500fa9630419b25be006532107ea58ca413480dec8197c4ffaa58a41065f83e805d887c963a04197420197624186d060f18f596ba1360f77e50b8731804c5d882817e40543108040065b821d4c2016b5536420a058dfea590a4185b964a04006110321d4e0166200c8763059800753b92b0508487a200cb87104196b7657e6fea976907faa58241f985329042e14c201065a9d4e582c103b721da41876ca4b04193e0064203042883fc193f853962b041824004ac19355aa0ef00865410402150c815f5008542204021d50410b308542080402150901768542a05da1502810751207b35a30b00ea0eb 0x137606681a99e902d50c201069ead3618a81643910b0618aa46c122b00a948f6a4b246c1862c91b048f21d324ac1226062c01a71069cc197827a0a543080696e1d281062ad2e81978001a5509d86c10dc9858046b89f4006705421080429508201f964219072d9086414a873b18196e06088196f2a27be278060945b69f719281a5dc64a0429d082010eda5380418fd069909ec077106991cec372a120124032a1181149c41a7773d0668002e991815770ba420807f29086410058a10b246c1b8dc64a04502e3729281b5dca4a042e1082011b5842a91b046cc7b5bbc99807b60a20002a6198100ba961041a284eb06392a7f29a814f90a600ba865042ea612017f10668403fb29c10698c1934fedca39053e54d47d41a610a11f92752c14c8420113c12112543b962a046885c4372d0e017f2471b4c962a05cf019ed0b421080419f3067be615086410ad0b542080432508201063f0025909c100a63f1a66ac6606616e724019508c1754c92b04289b980371d5010b96438047c87c05bc6b94dd88681431620b04214c42010048c2b8006b50214c82010a8876ca3b042a13b01bcc6ae72b1857002a591415240bc217640a061f250a81066a800751c18ba36f32c))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x100dca8404ae91ac4f0032e18c100ca863047801ab8070f98621907e6190a41a3b862a054ea18a812fa06b941aaca5c864a041aae005d05a80321d9417a82caa21da50ac12bf2ab06be4193177c06888361d4201759210a04a8060679d8bd3f459876429058bc19084201fc94219040067d09f4a801b4006af49997cff2a48641006bc5066d419ee06aa55c44f019a006ac4ba8a88196f77f77006ae432484201538742a05fac1ab90640b87418041b4196f2ee2e906adcba81ab5069f01aa7069fc0155a9fa5dbd3f5db01a745be2e627e067cd8944a819f5854b92b0614ee4ac1065801a96d46c46d0206c1b97a718006a8018257e1068d45c86d419630018b0068a01a7d33f00cb867053a419ea3801084101256e0b809e17fc88c8889e41a7d1e21b54f07a385dc64a06df7192811418680609042e60659c2dc8420100b74240402bd06aacb9c1a0b801981a73017b41aab1e106aa578614ea4ac15aa001abd06af8b88d653942b0419e63a3066b4025080c11bb06a9d6f7f2a482411bc1f9063d00102d0019080815f20b76208056a9cec0007642504025909410096213053007542304f076241ab206acdcd8adfe594ca41066ec19b343b762a0552dd8a81 0x1b5dc64a043d8ae403b6d5010f73a10ed53180694ed8ac153a761a05b995cc03203383353370037258601066bc1a6806da97f9fb5a880258844132206c841a72064ec02e1d84156e32f2f13702f43752f7001afe0064212052b818fc064e19ff250842416370a906d900671060f01b2f06ac01881b2d7bb064d81b250c19a906d8c1b647e7069b5fd5b942dd886016640b2702a4990a84197c01ee18d0bd01b60fed9649059e89f828cafc021d4d816f8101af7437642a0419350d7642805fbc197e1e81f01ef002a4206bc81974279065dc4a8bd9107e001839060a5ef01a6385ba74a041a64626066c699324ac185ba64a06e9b24ac1303234642c90b05fd01cc01821d4c6016af315420a059e021cc42016b273a621a04026d0fe065be9cf24ac10ff0ba731804c5d0828100bdcb98031909417e906800ac81abc2762780fb2242af065889e81e48a81823068cc1b2b069dde84af477a22e12a02ef065901abd065a552a58a81065abfb658a41064c9886482c12e12727e500398884bf8434ab81ab82720854308043d87fcaa8193d2750742257fe0608c1a2e06c981a725373202b8ba9c92b05df09e88d8193e1e90658cbe01965005c818f6526061b418ba4aa) (cond (Nat.blt j 22) 0x470f4722fc9420904c59082810b7310805f873921b057dd7adbf41ab506ec1bd1b9bf2a50a41001ae436e22a378631920b04db17a1be81ab206eb4cd9b8c4a0007e06ac4196506ac8d9418fd366067e978dcb401d8c9c17c31d88601007621204e981f06ac186c0dc72180418600a8531804031d48416ad36d4f206ee7fb714a41a76c94b047dc3714c60106dbc8a43bcbbd8a41838062d43ae1d601496f019a9864c92b061cf24ac15ab0cda8029d5041066f467f612d00dfe964290485bc061bc18f2064e4312b7f412d066ed7987e41aa41f80a8621804e8400a74218044cd90f24ac1078066a419ae0a1eb8f96b05ddc60feba5804400794a9c01d90c01066a9fb01a7c1235be07da53b92b04294c4201013068dcdddfa47b419b01ee00193c52cf9873290429c6e14f218a8157a066a0dd7e61d0a411e97e51ea066b00006210304018841410669e61d8424164019081c100864250537f332f4b406ded2d4193d3af367621b90b041c43065b819321b53353361538489d38a61fd92c10080ccd0ccbe5950a41060d8d80e00e9440e46f03315a2060d418b853dc62a0418fe1a9f718a81001b2fa5b964a041b3c5a807806998006cad2e01a234b900197537f (cond (Nat.blt j 23) 0x106cc696d90e8106cb99c0020d0019a3067c17816884e432190a01a7c862a0429d90a01216819ac8b018ae4000a96218041e03ccff42a1c8601062dc18aa72667d070c84b01f158c1a2a6f206aecaf80310c941141a25065f019e95b9238f986329044c69f210a81a5b863a0496367a9000321c941224821c90b04b8c03e611416a3065b0ea5dc43a0419b20eda518041b33a7dc42a041b300ba721806e3710a817a0a5b821a058b00063f41bf006dc448c1bee067de16a58e810628565080670e20d762180418a66f566c07085da1cf0bbd9899e019f96e130ab4ae4ae99e97a4406cb003b61c01062a1c8ee3a1d6813418a906fec1b24001a7687dc42a0698f24ac106df59e018fb061f800063212042dc0258c941621940b04ecc18b721bb01bf873f7332e606584f919bd886a42c10094325040298c9410dca62804ab19c0abf29be52c1061d47a9bd818f206dd01afe87dc62a04006fcc187606bf02dd90a016f37216f400032589013a206fc0187306be42b8de44f4df000f73a5007642404e81bf41bee2c1af76ef00d007652404e8c3d0e888b019a237e98763290419bd06ba01ae906fa81beb061b81af466976c4e00b7631804dccdd994e486c1 0x429418ec2ee6e81305f46aa097e4cfd7e84e801255f5131063d4206ae92901abc2f92fa009a4c862a057b401b713e863c92b043e832508601fed942905406ad11dc4c86883b6d8a0100b64250486bf6b106df41aab43a862a0579834632e4a4c962a057a57ac06b20659419e8badc64a043b690e015e8a4dc62a040075304c41a5206884af81a2b06584187a228a8dc64a040371888106eac3d02a108601874d62b0761fe5ac184dc62a047e43f610e01065ea10ed8ac10dcb8480404623c1aee97652c100ba5450449419f5a43b92b0419fea7dcb6a057ded9324ac10edb65805900db86104398ab41930061a769fe5ac11f61f706dec3f69460100a7436061f719281a5b621a0418a6062c2d8b242c10b9069d998cad0acc06a000ba7500418e206cf41b6e00ba870042e81a6a00c8623050e42f3fb718a411a5069b15a41aa60b406aa0ab41a712ae2af0018ea77f3f166d000190c9412730098647041801b34067a01b35069f433cfecfe81dc19fa3f6068d81c640639ddf1df41b6d66a3ed66bfc9432905aa000063210041981a680fc987631904da07665068c820638dde199d9980062d5cc41c3d0ff778067fcba490e434372d8a01108cd9c6d93242c1))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x5c94c865943b04a247b0006de81b3006f8c698025908c13f927d06cc018b7ca94329041861cba9429044e2a5324ac1a94c42b05ecdfac1c217fa4a5fedc429041c24070e099c1c370765318041bfb1e47bf076310805efe18e486c101cac19a42ef2ab2aa069a47b87a84a0b98294c820100a5434042b47f40190c84112771ff819e9072f01c3d1ef072e89e819686f6072c83b81ca923d2c94a742e13c1af3819740659c6c4232b06bb0196e1b806d9c1c6506fe81bf80019ad1bfb61da4106d946d83c8196c16222b0a10ed851806169886811b6767065b5da019ea27d06bd42e10c60106bd4006fd0b7ec28fb03729d201011ec3e41ce9065b10f41bf2120fa9210904498047506bb9283658842412330f616a0668f2a484241843a92b04b00a754505d0ea4ac1081ce2073812b06dc5001bea063a81be8062de1d2a4ac1066b41ae4537b7d864a041be2000361d8c106f6a31c3b5d0e0174dc62a04000a7650041af206dccee8681ee8193606f883b610e0112b072e01a81cb60874218052841af5685f4ba1cc899c006e981b72068e81ba706bbc1c0192c7a8468072d0bd11b01a764e81c1aa8067fc1a6c63c2ef0a51b81b51b6627a7c864a0432190e01 0x428c99c18620a50a606b80186340187b586dc1cb601db72528176c0d765180435d44201f9651090401837248601009421204192e5324ac1060768102a803f6d881072c019c00618418625fc062d03881921dae52c100ca92604ff1c7b20609c1b350a6060adc88206acddc81e41bc1e01dc8e80865ca2b0618f28ac1071b82e18c601536421a046893009c81dc5f41a81ca306ac8032a598107287fb728a417fb00cba4305c5019ba060d818370b700fa9670473222e307421080661d4ca419875429047a019a00754308041b71065a0eaa1d258ac132a4214eb0093290708818b4fa64329041ab6075431805fd01b6e00a6545041b22b8ca65a041ceafa85429052d9fa12c1f981c41bb7326853921b041d4c420100dbd0c4e801c3606d9c1ca7070f46f5e981afd06da1d6ea5281067dfe61d524100a9425047441ae806b7ec17d070f81a782a179c747fc006dd81c2f074c00259084142c1b800c942504a06cc837250e01b5dc94a0418e727ea50ca4196fdb5a041c6bdbfa98a04000c9826052ebfb720a41070941d263614231af070a01d5082012a6070a21d6e92c1921ca0b041c27066a41c64875921b041c626eb75b864a05bda19328ac1943ca2b041a66) (cond (Nat.blt j 27) 0x10764318041be908898aec1cf20f9062d83e818b7003dc2e03bce864dc2b05100c920304f22a3428c07e6073cae5328ac1071942941d2500ec41bbe0640652a32f4067063dc1c2c5d5e81de7077a12081d27074a01cef06a06b0a506e061f83b81d24073c01c64005865942b05965086810b865180400b206a0ec2c1cff2200ff0e8ca942090418e30609c187c065062821e50c6811c3ac2b038c7ec3b61960107886dc43a0618f70ac1431c20b07fb708241001d0aa01cbf0e60628c39c18a4001b207bf0e60bc0e50e42a7001cf40750b6942ca0b042e5ff41872061d81b41afe7bd0e40ba0e30e22a501eb8032a50417c0372510116200dca4005dc07b76da4b041a3801f0640fb621805fb6dc92a05f13d00edb620428402dd948100eb76505647b7690003ee580100fc9620403fb25c16e1101da90bb061ec03b7214100dc872041962063ec1bba22f00180dbc1b7c0864218042d9086010c6421804abc1bb6005421205ba818b1fedc649041be506cdc1a6d394cd4b41da007f244fdf98183b072b4bc02ac19220728c3b6dc601101a6d876ba4b041ca6703b61c601060d04072e82901bfa072980072f402e1c481072ee1e508681071fc032508411b3 (cond (Nat.blt j 28) 0x5d3bf003d17c4193947e4a5009d8032589815f613500c6421041d60075841e620798c1b2916c0096541041b80150c981986542904486a5950a410ff061901def121125075e41d6106098e06e157a83075f81d63065070e89dc4fc4a81c790fbc943109041d7a062cc1c89ec193f001d7d075901b24075941d7e7c58c6076b05943c21b04000c921307fb7086410c1d78075e41b2007585bba9dc2b040741de85b5084d05cc1d72075cc024a30d0c1d72366064dc1dc1ac1c315e3643c10b052500075bcc643ca0b04c070b8000c9545044901d7c441d71075c2e37256810b86508054077801cc84201004210205964842815aa73b862a041d904201141d66fedca1906193286c1862ca1b041c225b400cd81927067381c215b3643920b0618b706c1a92c10b07fb704241001ae8074a6997712c1654a92b041d63572cba921907fb6a4a411c1ae50e8074bc8d400748002e19501076b15e420f8137074d81d37016948c81bf50e586dc94a06a50c4241431920b05886ca94a0418f733c00dd41c28066bc3ec390c074d41d34181d31074c02c43c83cc37e90e87bd0ea00ed87404fc0000c964605b0f3643ca2b05806fb03c4022d12c0f53c18f1062a802590cc1 0x1670203076a4183f1051873a400eace81a81ce188681181da7060f69d6e52c1a7b643a0429d4c6010a7310804df80060ec2ea10e010ba8318054e188681a84c92b045dcc6108281001ba2079d402a1d541077d41b6b0fe062cc1b66070fc388ed06e4afc19539d4864b92b04e13717a138081cbb062912077a139c1de7065ec00671686ce16716d700371948106ac00371950123206ab99888cc031508c1069e86b41de5127081ea306da85dc1de30660a407790007a8419764e2207918842945881e34b8dc65a041de206da61ed50e81cbaf96b04da6d5324ac187a621a07b7f2d681667668669016e4de01b3f076901c64004a4196d065b9ca12e81cad075805161072b9898f654b92b0436190e0106a8c18e1069bc8941dba0fc061c61ea48681071816d41b3b001a31061cc19bc070fc1b3a0093f6072a41a3000875450419ec9874329045e059858c1a2f0ee086b548c5a42982ec1c6f2bf00196646f64dc92a041fc6dc9071d81870075d45c66190ca410790ed64380403b6190100f12f654c92b041872073077f44bc4cc01d50c81b7dc65a04ad81dfc060c81af0071997a46c16a06141d695fa74dc92a06a590ca41c8fa96a0449c6840661064e8681a5f4)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x419712b60c9543804032e18412b5062b41801b7d721060f81f25067ebfb655241060f9b073b81e66064681eb7008542306615082416b86be008432106e1324ac100c87570403721481075fedf721681a7dc85a041db00edb748041ba206cf803b69c013c1bbf071c58e41c7243e0710662471bba74b92b05d2a18a81062881dec06c74ba82a050e084281a82c91b04019b801bb306bb1b8803b615016e000d9018060650ea7318041de5a7b843a04187a00de5aaa9ee59681360438621a0418018770778405395b16674ba0624bc1b9001e7b06c37506ea802a30719802e1d541ba7d95b04dc90801c6706e9d9c41e32a8dc65a04007ba00372488167707899ac81e27077b8de01e28b54d92b041980465073e17e05906cc1c41a3c071ec1c82173078905d01e25175063840066d81ee2066dddc48dc1a7f063812ac1d76072b01e24b86c92b04032e1941069a01877071e4036e194162613d00db761054ac9b01ba3070d41c36061b073334fa06df418a65b14702250ed75080418a74f0758621a0536a822433007389188fec1de175ba84a04036ea04106ff01c6306dd29d6e12c1076b41863001cba061b402190c81077940214c841a83c92b042061dc1b745b3 0x13ae1b43830088c1844edc809c5f13c6fd2c1eaf064c01eb02b026376da94a04c07aec1eb1089f4389a0e0060e4196106aac022b0a765380439d94e01a76b94b05dbb61281064f210f70ac106a9418f80bf538421a049011d88f04a49d019372d81326f7268584cdbd3b7f25e8107a958901ea62a623975da94a07b6bf26c107ac01ea60ddc02ea19201065b41a7f003d8021908c117a079981e2ba84dc2b06dfb61a81073ac3add4e010c2982bc1a7a064c006ec079881d3c0789c1e63073a419280da75380402e1cc8137b0da7318043064b01a76063a48a09a050658c182423eca86429047e41cb3029ee19681064aa6194ca4122426400fc8f6eb078d81e3707ce01f39079e019b4079e41e60070d81cb41bc072d46fc1cb61e007a849881e77212e41d6c064d72e50ca41cb942090402e50941b94dc2b04197a067bc5d72e48424117916a085d419fd23626023e23f4210019fb07988dac7f85dcdc85d44003c93ec3cc7cc7c85cd8ac1e611f41f86b946800db9230433696bc1fc074c45985d859c5d4dc05cc2a18c601024b7246810f5b92dc1b043d44b0588032440c1074b128005690670eb4f41ec0bf0b21eb06f801ebb0c75438047b07c02fc03259581) (cond (Nat.blt j 32) 0x1658421a06a0f70ac14c294906c82eb725e8113976ba84a0596ea0e81063cc1e43add9601075b2dbb61281ebfda7a043fad96010019e60edba680419ad26996e4ac10700720ea7658069bb61281eafc97a043fa99601007d8187f1fa06bc403619141066f819a606ca5b843a04ea01f6e1370ac11f9758421a05458c82810a7510804000ca98404193d2b636f06806a065e41a40069b41ebc069b90201da608ae960774f4066906d87e01dea07498f009a0197407acc8e07a8032508c11f62b707ba81d241f2a194a4107bd41ce608ae4ae11e8f987b0199b01ce0ba3b7f25a8106465da92a041ebc009e859cac81975a85dc4b041ef000feda507faa1524110709cc8a8dd7c1ee1660781ee22752e201cc0ef41da007aa41d7c4722b02b1073ac3aa18e012a4065bc9801cfa00ab45076f41a8a8b2a14ca410669c1cf82a223e0044ac5c0150c4811b30b75318044bc9f80075d0b1ffb61524100db8530432a60d75318052fc1b61065bc78c1eb7073c46008cc990a065ac1925074881cba06ac9b0eda7380419677801a51fb064d07f88847fc780a841eb4073b832621be065a4188031080c1186f002a02610e575c065901aae060f01eb4ca86329041ebd22d3af (cond (Nat.blt j 33) 0x1edfa97a0448dfa9bac1860541922076c41920076c8057f873942b041bbb0fc07cf01a2100010840c107afc37210a01281af407d8c1af5153ce18e50ac157a853942b043941a26067801dbd075d41b6d0bd0688e9ee18e810037250a0106898aec1bed6e80d7530805bac19f6986530904b068d721be52c100bb81ae8875c93b04cec1f62436943c92b0697724e81a94210905b80acc1a290da521805db2a52810679296e10a81075f3b7f21e81068b01d7cfc84109041b3d7c2ea10601064cb2a3e52c146bedfca7a0400a64218049f52ed4b0182d27f0dc6218041e6308ab4ab8bc419f62a83ac271066ec9c89cdbb4006f068801f292be06ae0cb039d09cd2a52fc0dc751804207ce5aac99499c0075c4c841d721a196486c100b865204e9c19f1b6da94a04edc2c9e881f6107cdc18bf06106cc48f819e70a3166516420a041980201b3706ce0a842a41ef92a00a5067941efa3b50b006cbc1f3f13b31d6ea0e81ca8432904b518430a04d943c20b048e000bf1b977e2ef1ba77b0a907cb419ae07cb89ecbdc2802ac1f3a07cc36bf262816480765108041b300e7651804014c40010a00a11b1066f02880210c48106c945802ea1460115460c82810018b1 0x1074b41ef12d99c9edd9cda1327e73b642a04021884c176014bbc1916cc1fe12a50fc060bc1fe22a3b82dc1b04b99a16c07edd976a528113d07fb04b1fa73b82b05a069c41bbb001a7607fb41a790075424050b81fe807521080429c1fe9986521904007c941fff008432504369c8601201fa81d4e01cdcc81fe7069ee9ee10a81069a41bb3075847b4216206a8019612a6064fc1df0077c40074e01f7e07eb01f6365ca94a041bbf070b81dee0dca86807b7f29a8107500184189c06884706eb818c1a64001b2f069d51f81a745310001d95181066ec1cd314306cb51f0025084c152e7fe2fb129068b8006cb81f7d7c1b2f52d71d5c19fc0a73208041ba8741a3e018b8988186632f572e508641355ee50b286c17f6124265068a41fa90778f2a5086410fa12507ed01faa201d94c2010fb06fb03f41f6d068e41a3207db81ba373ba82a046b819f5ca84219054e108281538210a045a82dc1b04994012c2a6064ac1b7d061ac1a335681b20a753080486ae261942c10b049880068d8bad26fc0689c66ac0739c71297f06f106199b064a01db7064981db800372482010093202040324c941197f48c418352fe10cc01a322e739be01a23536210a05a9c1ce2))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x42061dc6890c0c00a841f2842f0e9001e3e0a091d32a4a813e542127600be81fe80764308041fe807fa48a81ae6ca843090508a10e486c1078e8ff41fff2723e1001ae906ac41e60063ac8c09cc1e6a07ea41e6b00bc44d4ed16dcfac1aae28287a181b7b06df0e8c6acf8d28018ef37e17907ff81e384273e70c206fe81ae806ac01e3f063a88bc9c81e6907ea01e6a005ec9c45f4bd01fe22a607f8caa41fe412c22506b843b4007ff869028283bf17907f8c5e2df6a528106a9c1ee33bd74da92a04fe8007fa423ab37e13d063a80075c4e881eef17c27d2a3061a0ee41fe01a22a413207fdce06aa803b5950107fdc1bf306298fdc19a154da92a041ff81730a08807bd6782ac062c1c80de45e4a80a8436392ad27a37a2b006af81d6e0a1a4dec5fc1ff32a606a9c1fbb078bc1bf106a80197f2af17dca86219041eb306194098642190661d08641642ca1b05fad784021951410eb8648041ead007642104aa449c183a16807ed7aff2628107fb0bc5da994f70ac10640859ceb85a01fb207fdc18b307fb45a400a0f8dc2dfb596812790feb73804aaca88aa406740b8642805707a8001d90d816a34bc4b847306d9c1fab078c43b6dca01069bc1fab 0x41f7f070881c21521c40b055861b714a815a900cae1e4842811c3f88ac3a8cd81b3387b940a06e4b042c1430065e8042507f0a3b190a486c10e60ed864804c941b2e873b92b04fcddbc88488c000b876504372e1a010edb8680428c1f2563843d3fe0a506c066e8bf50801cb306cb003725501063a4e0778428bc3ee3f206f969f725681b7dc95a042836075ac1af11ea1c28e206f07cf418ba2eb5b2063d47c3b7ea568106bdd1881c61badc95a05532a4a81067b428b9079f295324ac1079f3b7f296816c02f72fa0da90be0b94bec1b291ea06bc81c3c067a82079e8bf0bc4bf81ae4062c401e706c07bf818b0001b418390700dc8648069ee192812fa06bb8be01c38079d819e60690261d506413bf06bc81cb940282a076b5ee0035d4d01076883e0388036dccc107ff8fc402dd4c01071f02dd906017a8061887859a41e6f3ee06bfc1e706bf07bf402d509010b54108041efe7730a2c0019040c1067fc862090418ed0b5210807f2184241063e02ea18a01752861b0402ea1d011c2e9d4a010ef070d003af3fd0b5320805ab4ff41fae0a298f883b6d46012c1c2512707cb4727d7271a73ec07fc002dd448106ba8fa81ef010282807988fc72a3e5ac1) (cond (Nat.blt j 37) 0x10a2c8ebc1b773ad3a60019f110889af058d2e019383a70a3c028eb07c95ce150a8116322d227071e428f685da94a04998037c37d0a4f41b3807c881f210c293c0076541051b440a20a806dc8006df8183806193ea50864116e002938078f81fc49c1b6f1220028e60a39c28ae0a6a428e842a0690e595086410c1bc02fc26d00293c56006787b642a041b6406d9431720a3b81b7a0671325300a3a81b362700a2d428af653b92b04000cb947058f32d0842415a887b942a043b6d0a0106f881c3700db641041c3a0a2a0189b805a04c828ac581e740a3ac28e8078f8c0a2901ff8963a42b0428b7ca4210907e90842410a2d2e57292c1ed6fa4b07b73e92c1421ca0b06e53282c187b952a0428a565dc42a04707ed80ba9dc5b06ea7712c10a2f61ea54e8187a952a041c34476521940b0654f102c1ba9c42b041fae0a1ecbcc28b1921c40b04287b65dc92a04007b881b37ba8654904000a98560418eb2bc00a975504021d51c12ef0dc74380522290a281c941bbc0a284286800ba8520428a10ed8708041c7707af028a70a1f4c0dc642804283206bfc1b201c25fa56706e8c1bf806ff0286a100067a8d96196e52c137d017dc4999fc1c240a1a8dd81c23 (cond (Nat.blt j 38) 0x13f8001fe846f1eb43c01bf03cc03ff2634e24f900c6427043069fc6349a01ca90a4dd6b53c019782a84ab0a4ac1f651fb23e5384ed23b52b84da92a0400634af0a0801fe33ae06fc8fcc297eca85429041f624a83b94ec0b864180404b8069e83b52ac029d50c10054210048e4282c017c0025508c1475629421a041c7f07fe019f2464063e11cc79d2cc282923601f40297c0a1ac29c4ec5a01ba5061881ba600a85450402a190411d9f97ac1c27071f01ca00a3b86b46a1c981f2800b8634045c828e50a5b46b8ff01c7806da42825071df2ea152410a3f01ef706eac1ca50a6e579c1d42e18860183a952a07f2a55241072f81ca6072942941ca40a4001a691ab0a49cf901b68a85b94b045a818711b200ba86604584407cc01f2f1b33e55e906efedf721a812a00a2f01d4c8201164001bed075c41cfd071c01bbc3f80a38cf881cb807cb13cd78d94ea4ac10a1c007743a847517b077d41e64164076f81df61211c1beb0a68043a5081ba9075bc186f34f89ec400a5911d84d0d0ab13507eb03fc18eb06dec4d82d09d8eaa1cea4ac13ad3ae3ab0a3bc06bf166064ecea828f30a3b859c1ce1075b01cf80a48401d909810a5851ccfc818700a3ae50f042c1 0x5a8429370a3f0283d07df01c3b00dc864041f69f721a812362fb06fd0293707ae4bd4fc94f818ee3a172175dc84a041bbb070854f8032109c1badc86a054f58942e990e015696f764ca92a041fa407e941cb53a463a821a04dc9000282852c6a00619c02dd4c8107ba419746bc001ee00a14f107390283e0a084fb10c4bc429bc06ecc1bf906797e6150a41066f81fe00a2a403721501badc85a041c2d0679429ba6731230a08c037294010c28ec066fc1a403218941067d97e9fd13c53c14fc19a412007dec29ef0a7b891cb80800183f066c0192307b88ee14f93c03fc1f7a0a7b829ed1019f000eda54044801f6413a0da865804054dc82a0419ed5f5067ad4ea08681062ba8c92b06a1b24ac106b9007bc3f077d4bc7293f14bd3be4be0754108041e3c4220a6b12f828240a6b59ea153246c107ec4bf41c2006f89998fc41ff6773066a000a0fc28f70a3e029f906ee429fa0dc9848041cad00dc97404edc371d96010b300a8751041e3907df81c03a03a9336d068e027b57767224b64b7721078d829a64b8078dc29300f30a3e01bbd00f181aa23e54e806fd2a37256813e50da87480429a43a006dfc2cc1f6907da020d2e41cac0a098ed19ec1bf83a6)))))) (cond (Nat.blt j 58) (cond (Nat.blt j 48) (cond (Nat.blt j 43) (cond (Nat.blt j 41) (cond (Nat.blt j 40) 0x15a406ab5be018bf0a6a01cab07d89f89b0a2a428e50a38c28be75a863a0429c6e8398a8c1a6e5e95ea007c41d2b0610086525050c8cf80218c8c10a2a12d029a20a59ce80fac3a41b829a407c981ca175b643a04aac182610c424162b3e406d356a81ce707efc1c670a7980194c5c10a0969d6e46c175a621a050b41c2476564dc82a041f402e9948166e65a821a0400a1b87bc9e53d41b3c34700ba87604ab01ba56bf0a2c033cfb0abcaa01db82adb76c94b04f801ce72a1016c9565ba84a06db72128162000edc1fb2129d7652c12003b69d01401c2c3c05b70a2a03b6996016b6a6dc84a041b7b076b4d0ca941c7336c2b7012a41c7106cc873030a295ad01b7abadc87a041c7163c2b55bd36a2b82b72b900eddd6a10e8106fc45001d250a5d01ef707499c3f84c283e2694fa063d81fbd066941fbea85c92b041b2b10296b071b01b2d5205b900c864504ed54c53f8ecda801bee42ea3252c15e500cae19724ac156d2f3070a0b90bd5db72128106fa81c30843c92b04192d0a4aa99724ac107398418523fb648641066ec963a921a052951a15a4006fa0ebcbc8ec80ba8d94b06ea364ac165a842a0403210941842c90b058adc90a56201d84bc9ae8282d 0x107c002a7722a066b8186106ad82cc1f7ca3b542a0419af06b901978074078e01e2275a864a04af07cc0775071c4ff0ff42066ac183e07de41ca2066b4197601ce190a81538642a0429ad26a072a01c640718429ab0019661305bc2a42a327f0a4dc1ffe075812ae17250a81067f0207de81d69076b82aa7065c8022d0a8a41ce9065c40075b829e0575075bfe61d4e4106e881c682a8460078ac014c80015e1061c9af16a0e0a1ec29f30aaa11802a6b0765208042939064f01968079b02f02a3366e2366a0074a41c65074ac1c670a8f880704428b90c20a09c1ffd2ab57f6e10a6d43e800a09cfec66f90a3a81a41a0abcaf0ac01d22071b5c0ddbc006ef81a7806676dc42a041cb5071ae96dd0e8107ccc1c6900db7430406bb6760f40790a6bcadcfc418c1fec0a0cc02b2072c18e12dadb710e8107ffc1b640a08218f10ac106db59e829c6072bc1fe97c28306a26a100ffc4917ec5e85ec5f17f02b01f95d81b381ab569434077fe1d7652c107988283d078b438028aa06ad10d003721d810a3a819eb0b01667c1ca8566075816d15ec207ff01ffb07fc4193427f5732aa0a1f01cf75a41be06cf428aa00bd41a2b7c19e239ec16d47f43072a9bc17dc28a0) (cond (Nat.blt j 42) 0x1009d81a91069915fc021d49c14b4badc65a055f955a20828725281752e90670a5f000a8e02978079841a39141be000a86430428710ab90292d87a942a0528c183c061a419b0075c459217710a8107bbc1de4003d81bbe0b40a6ec2ae04419ae6ed075bc283848187f001eb907380994ef81d7f078e485d50281079f2190842412e00e10e216d066ac1fb327a078ec1d6c27d074ac286a0a1ac1ca1401ce3a7b642a069ee14a811780aae3b5be52c10a4d82a241a1016fc1ba15b2079a01ced07ab028b90a8c429a300dc874041e7607dfd90a1941e3507aa82866071f1549606ed0e0a5dc197a2ba00c8641055bc53b000a7534041f262b5066901d6508ed41e3037e0bb001cf260afc29d486012e7066a019a60048d0e01c73072e6e97252c1141cef0e806ec150a0a82982e9486010a6b02ab1061c297250a81a5dc42a04197d074f803ad075b81e282b10b6065f029af074f41e7b075b18ea10a8163a852a049ac2aa91730a4a004b606ae8aa98dc23aa078949e4dcc1e6412b0b0072a81f683a4065f41e274300b1079881c6b061c8407f071b89e89f4fb400739c29e60e006ea01f42822061c4227f078f0a981e0183a06ba1f94007142e369071a5cea10a81 0x100ba73205cee90a817fd73a862a0690b246c106acc2a3d53ba82a04300842130418fe473063c8033273b842a04032a11c1063d828bc0a9b46d02aa7001ced00dcba0051d69cee4ac10a38063eb0a0829f719681002a02a350d864280429f207ad0507bd427018af07ff41f3607da82aa1002a280c283714cf965219041ffc07fec00aaa42ab4068a42b280a6dc2b360029b20aac02a7d0a98c00aac836a1ce010a8b2a372da8106cd81cbaa3b652a040073b0032190c10759c28fe0aaf96d88982a3d0a9de1f72da8107cfc1cb6652c91b060ed94a8100890894898293a2d49419f12b3241dbb073ecfe41dba079d0ad01eb82fd068e83f85e83fc28437194a016a51a92ac073e0ae41e77b82c91b041cfd73b652a0428a407594021480c1b65d94b0428a3a82c90b042a732e30a8f91c5977212810a1ac18ba3b32a906c072cc39c0074bc2a2e0628865200dcb738041cf00aad92fc187807f9800a6bcbc419b2421b90b04bc6107242c11aa414b01d2b0a8a8fb02ab7653c92b041cad073cc70aaf41a3c00864210419af0a7a42abdedcf64b042ab20a6894f710a810aad0197e4350aaf01abb0a4b829b106b8828777b40a1e02aeaa8c964a054ea10681)) (cond (Nat.blt j 45) (cond (Nat.blt j 44) 0x43880075d95b01d770a1d41d780e10acd61f714a81066ac2af6069ac1fab069b000a7e02a200accc20a99819aa069a81e2b069aded81faa0abd400fa3641d8cc287000cb6430617190a8100ca641041a674fe0085212042aa8069941d370a496a3250a810aa801d3d001d6d075b81d6f0dc521804032149c177f0829210b20aa9028b106985edc29c1e2207ab14a81e7606bc02cc00add47529b8da65a0429597250a81074bc1a3e074c01dffc65f94b042a79edafc6b041d350abbaa3710a81002b350ea074c0007bdc70a6d42a350acd03a428f9074bc00a3dffb729a410a3b0c0dc8748045066b81860082968074d428630e8078c81e770a7fc2b70068ec30028f90aa9c1e3100287b0a1842abe078c01972b8d965a047d41ae20e7001ab30acd299084241066ce1ee59281661068f42962662067d82b2b0a7e42b33015b01a7306dc01a382fa862b91b0418840a3b430a8aa1ce58ac1267068e8293f0a0e8007ba82b6c078a000aac429f106bd81ab254296d06990189107fb01d631428600a0c98063dc28ef0ac882b240a69c293d06d0ac9c28eb065d150aa46c106080e66f32b008420306a0b182c1013b41f7b5276eb06cb81d38542c91b05ced50a81 0x10a5f94eae1f656c10dcb828041e33064e42b29821b90b041eec441fb90aacc3982b6207ed83b61f6996810768470620b08418c3b81ab50a83208041f7ea8b653a042b6a0a1d44076f82828076fc28bd077804a5fde9f250a81a7dc52a041ab24a406acc188067b0a2e030a2ddfd049800a8f82a660c282467a06b06406ac9f9c1f790a3ca9f190a810ad95fc82870000319494107006f841aad00f9545041e6d06ab7b5fe56c173dc42a05fda9b710a81643b5cc6017bf0638428ea47a0acf9fa828697eb00b841de90a3981fe80a8ec9d828e77fa06a9c1e68120edaf94b061f710e810f70d87218059c420acd8a0aef01ae70afbcc0028e587a542a042ae50ace028ae06ae048eeb710a810a2ca1ee94a8187ba21a048d1486a42c1a21c90b042af90a8ad97728a81002b41841d660ea8218042b270af949cc2a148601a8ed65a0400a6a42b21520075d8036e18c10acd01d611280aad01f750a8fde35487242c10af800194c9410da65280461240a38cdb8293307591a075941f630aabc4075f42b41d7e0a1f01d7f075a81d6c42a3714a81069c82b24069cfb6be5ac1018e82877a8c642a042875075a01d66002a6a47a075fc36380a1d61f190a810a1cc2b36) (cond (Nat.blt j 46) 0x10afec2b25063807cb52109041b2500b532504282c07f8402dd4d81060c82bff0af901fe10a3cc2bfd0aaa028f40a9e81afa0b0b429be07f9ea325968173a852a04017d0abc093f4e94210907b24842410619802990c01075f87dc8e94b0440a9cdc841fb5758642a0429b61f6074901fba07499d6a10a81073fc00a8c02bf307ddc2bf50111760b0940a5c842a04032a10410b0882afd0003fb7141765076ac29b023f0a2b81f2a070c81bea07a841d6f0b0d81f2bfedc959041ce400cb913041a74076cc1ea0075b829f652ffed9329041db05301ae00432100490a5f42bf00a7a81dba068e41a6d07af5c886842832060a7e6108641064c82c22068f81db70a3a02be30acfc03d951414f8a7c865a06df219681065fc1db898fca7a0449c2bbe067b03a588bd948424106b901ab9166068f059c1a350a8e829a307dcc2bf653a942a04017807ba42b380a1b01eea13c0a3842bbc5230a388a88286f0ad9bfb71d6412eb742c91b0401d509812790f82ee078b82c42a6c0aac01ab31237f72ad0a80ad942aa507db81b660a5c1086a42c100a43250437290a010c48c2bbe0abad4dc2a38076b8297c0aed44982bb80ba84280418b101f801a32063901902921 (cond (Nat.blt j 47) 0x1b7c853a042c3306db02836a7c852a041ffa062bc78400af902ba70829bb0a6f05e42c61002c2b0b0b1ce194a810b0b018828380b0c018bc0a0f01c0007588286c078f82a28001af10650b2c95460d942109041b43fb6520107594f07f9c2ba1ba8c95b049a9b0ae883b02b710b1d854780711e078407acc2bbdc86e94b046a598c6c42c3d06488286842ebb21e81015c81fed0a0b0bcc072306ad87e94b041fe3b7c843a06eb210e8106d0b08c3fae8e011be1e7bad875a06eb6196810a08c69d5ae197a52c1061cc2c24533ba7e86b04187b001f48ac03aea1010c197e06000ca84304046806173e141ff80018a66b865a942a0419e0b8c943a0428200ad902b7f0aea82c270afdc1e300adb44fc7880ed94219050a167b51030a5f0283307ea21d6a4ac10adc82c280629c2ae40b1c82bf70a0b42b710a5f41d7f0029ed0c007eb82b68074d830ada98078ac6a02b21182bb062c2be17207ee02b7a001c42bec182baf073a0db15dcaf7b7248641853c92b041fb5077f8297322d077fc394b981e220b73208042e81d63dc6e94b045b589c00b08002e1d4411ff0ec074c01d33074c41d35b7da86a054d41fef00026194c10b1ac3b2596010afe02b240afe828e1 0x41d6e0f32250f40b1e41de4102c760aeb0da001c54f000a95450428b20b2a11e02ae50ad902cf00b1dc3c43ca1f290a81077842ba90b1ce1ce90ac10018fe875942b0428790ad802c700b1cd2ec1aea0ae9800a1c4036a1c810a7f024e9063ed2e428770a1001ae5151a02c83a190a012370a6cc2b7b00ed867041fbb72a4a410a7cc28770b1acce406f80a09c2ce50a7b43982b7875ca42a0400aeac2b7f063d13882a02ba3076d02ce3b5ca43a0438c39000b0942b650a0b8f33206aecff02bfe07e88293c0aea42b7db5c843a04286e069edef018f1070b4dbc293eedc9329051d980a40e1074ed92109041d7c0a600d93250470e126f077cc5079e21d690ec10a8e81da8076a8282632c2b10b76508041da4658320a041da462c0769400aacc2bb107fe81f200b2b029e4063c01f7f0b2a82bbb0b2ec18e485a642a042baf0779c00aec49ec9d82bb30abe0307b9020aac41ff807bf818a907df42936060c42bb20aeb42bb407fe404b2076b09d029e8077b01ff8075e82bac07df0183000021d940107ff92c0c909c818eb077a8192400b0abfc3f829d94a010b29c2caa537652a0429300b2cc1e310a0cc286e0b1f82c2f00853250440a1e81ea1381d69)))) (cond (Nat.blt j 53) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x1b3c872a041a650b3faa6cc82811780aabc2d210a2f42a7901ff8b2890a3c42d36103ece0610a9e02868068f419260c2cb10ca8658041bf80630188c28a20a2f4d0019645260a3802cb75220828780a2842a750a9cc01028b8edca869042a730b0b42d27e986409041bf3002b690a3c48f82d380b2d82d262620a18428ff002b620b2a02d370b48c00a3cc28b10b4941bf0002b7808287952b0610aefc2c6e0b3842ca60a3c80083c0193c06076e0a2e02bbe0adfc2caf0b3802cb24fa069dc8e82c620b2a82c250003a61141503c42a6b0a0ecc063e435f80a1dc28b2b7ca86a040077d4482a1ba52c10b2f82bb90a3a1d7210a81dcea87a0429bb00037260014f400dca85040372a1c10eb07e0a89c0321d04100cba83042a7e7e607cac1dec28f06be844838c9dc7e94b041dee0a3c029b43432990a01078ac00b3a01b002194d810c70b10a1e01def078c828a70b2bc192bed94329042d220be1640c1df2002bb20b1dc28bb0b3d828740b48458c20bd06bd82c7f22b075d028e80003a591410779c50028624f40649828a20b1e53902baf0a2e02cf30a1c41af30b3c02c7c2280098c1a9c9c1bb70b3d2192a42c10028b40acb02caa0b3ec2ae713d342cf2 0x15d0f41c63407ac3bd20a7fc2d2456f73a952a042cfe0a4982c79182cb61c28ee0170abf818660b5ac28630a7983bc28640b97438042bad0085430042c2a50196006db41bb20608c0215080176206ddc1b850a0dc2d3f244441aa10e91e60ea0b5b82c2d2829fa4382cd0b3fd5a81c370b3e829220b1d69f254a810b2c42e9c82010a3a000630b0a8743520a0b3f159c19c28bd0650aae801003b7294107600dca95041cc30b09c4077b50c851c2cf95640b0bc28fb2429370b3f0aa00286fc2d690b1fbb72552410e10b097b7250a4142f009532506e3254e81b7c953a042d230b3ce0ea50a8153d0b5bc2c280b5861f254a810b3b02e1c82010b19828bb0b28c00b5d01c2e1270b5c8025900c10aff000ada42d720b3f82d21060c828e87f00b4a400b4942e1d46010b48c2ba60a2ec2dc01d484410b4929d484241521760b042cfd0b5b41c270065213042cec0ae8c2b6a0a9e82a7c876910b04292d0adc4021cc9410a6fc2cfb073ac2d20ed976090419ec2050b2902ba10af901c2c0a2d420b0e01d3c067d1f9c2d200028740aadc2c3f242c61b3da72a07b69d8241032b65d6810a9f42bff0aacc2d270b4ec2cfe85ca94a0400b3f41bba0b4cc2cfe) (cond (Nat.blt j 51) 0x43fb5ce0111b95681abacf594a810a9d029a60fba738041ce11400b4aaeb2196811eb071903ee94e010b6a6ebfa6281d75e94b07fa50824103aa50ca4130007aedc9419041afa872941b041cb00b49c1b2f862941b0402dd4901b7d862a042d7b00dc8670594a506c1edc654906cf194a8100292eb3c942a07aa50864142006bcc0195054106bc401948441ea962190402a591010b4d5fd42ce401d4429750b6a42b42da712b102d7e0ae0a6801bf00098643042d700710b5cc2d750087526041aa10b5d81d42aef0abc428000b5e85135008652604021d88c1082d720afd06801baa0b5b81cf70b5d81b29001b03801ba5060ec000c9644040325d1017781c01d4c9410b5b028750680a1d81ba13418370b4d16bd5fc2c6a87ca95a04292ba952109055f1c0b1801881942d3506eac2920070c2596902c1edca4090400b5a450afac60b0f400b3b828f7062dea725d281a9c964a041ff576f0a1b88142d2c0b4ec2d3c102d640b599485d02c10af9c025d00c10b0e00741b76060b16915d02c3f0a4842dae5734c2c3719188fc190b699a0b5e028f40b4902d7b0b1fc007a841ffe0b2b80258c8c1442c35551800254c9c100283d06a9cf0b0cd00b5d0032a54c1 (cond (Nat.blt j 52) 0x1ed85219042e31135e987219040361d401078ac3fb5d601b3d762a06cf1d8a812850b8c7b71d9241d76e94b043f71d601074f018805e10c29a0edc862905506c840070b5c864a0419bf06de01be5142e3b7c653a762a05d0aba470b2c829a0184b48074d81df4001bf1064c01c347f30b1d9529d8a8156b0b2b81be20ab9c037294816c2caf0feda58059437620a07fa588641862910b042979077b6d369ca81074b800af84192998752190401d94981b3c752a06cf5d4a8107493b6588641202c3c5e6091f559c2df40b7c48d430a5b805ae14296de96521907a59086410b7b9d76592810b7c0023075c864a042dee001c2606da55e98732904e8d2bd707c801eed62cf214a8164f00a8652041848ac1f200b3d02dea0b752080614a442c1076e81cffb3da62a045073f018373fa6281783f729601a53c92b040743564223a7d865a0429b107bcc1cea07ce4000ba75506ebfb5e8153a752a05602619506416f35ae6bc0a6b500aa8c2e2653d0a7841ce10b3d429ab442da500ba86404296f5029b4430fe9410904007f841f210a6982da0007530204029d4c010b3e42cfbedc864906cf218a81e98621907b618864100d87650403618c8100d8732043fb58e01 0x42e310ec8758042ea65f900600ca870042db00fdc878057d82ea30ba8053b6062dcaf96b0418f4b7ca65a0400c19b05f30acc02ea00b3e2df6a5681068c1e006802ce01a10bb90e06c0019ed864a21b07b728864100297e0658c2ea60758c2b601ab0f80a1ac48c1f790b2c4025509c10095213049d4025085c1b73c92b041b210f2065169602cbe06fc59a05f01e741230a306d1d3fc30e24438c18760b0802de71aa0b8e2192a4ac10788800a7b860a30b9c42e730b3c02e740b9d818979c01d5054154a861a045d42db4872a91b042db1018acb0a7abb721864107f07e074073df23659281cad964a042e6a00fea9505ab3c842a06cf290a810b9a81c6f42a861a041e82a300fea848046801d02d740b7bbaa1c8641002c81e02cc2bf017aea86219041c2a4ecf2a4a81fea921907b6a48641dcfea8a071f6a5a81680072f6cf190a8106ee81ca2085cc6002e780af9fa61d8a41e98764907a61cc641341d690b9842de00a2066006905b450a6cc037219410a30beedc641904fb82f94a1906810b7f419439c2cb800284321946010e0078c81bf92fb72a46410b7d59f01ab2001ba00b9b5a0a2e42e371340b5c838c0321d4810799802194881076f04cc2d72))) (cond (Nat.blt j 55) (cond (Nat.blt j 54) 0x10fb8728042f3c0ca8728041942e0842010bcec2f650abe08aa0aa506810abf85cc2ef417d242eb717b1680b5845e82aedb8fdc6a041e28069002ef70b4d02ce60bbe42f380a9c42af5002d39068c9b8c7df6d9486410b69c296553e07bb83f41cad0064217041fee0b4981cd02e73040bbbc2db00bbc030b4c4b0bcd5e0bd2820f40ff0650bbe019000aca4283b0a7b8283c060fc00f60f80f91000b9d82ee90bab83ec2e82b27652a91b041ac00fb4b475d864a043e42c630ac9363aa5a8175ca64a045c590aa46c1077902d000b2e41a000bbd05c47a96521906a59086410b2f870bafc2ee00b7cc90bb882ee30f30aaa617659281073d43b42d230a0bc1cf60b99ca076b1030d380569072c019ef073cce962a21b045b002a588c1a9654190418c3faa62010bcac2eb90baead5328ac1fea621904adc2eba0baec1c7c62d06807af82cfc1bd060ae1d328ac10a09c2d31d87ea6b042f2d361ca81962a10b061cb286c1edca10904028f0ba886c02ef8b3d872a04021d0941eda7219042ef60bc802d2823307e0ad801a3f72a910a072dd4c64107a802d6f0babd4921769d2810fdc858041ffadcafe9b041ff80b0032a550641ea95219042e6a0bbbb23aa5a81 0x107bc41eb2073dc2e41e2b0b7cd4dd08281002aeb0ba94d801f350b6cc1f6606ffc1fb20a2ac2f65141d25007430206d771d281743c92b0400748c2e3f070ec2db7165163001cba3710bd9422357630ab982abd0b9f80073c5d4e50ac10beac2f3b00a9752046e8037251410b78e1da506c11b92360620a8729410a04193b61d9241edc4109069cb106c1260082f700bde42f6f0b9e86b40b3ca82a040372a00182a761a042e7beda764904022227827706392cf6a0a815280a2b3b729da41b3ca72a05c076a81ca8381d70082f310b5b8b902f33232077d83100068ec4d04d44dc1e3a1381b8962a41b041bfb72906410e0fea42190430bd945f1783597a92c10a8b82eea2e50b5d0e01be0190297b0adc82f750bc8c2aea87d965a07727a92c10bc902dd4c2010b8942c7d1acd75ea4b041dbc4b91751761ba92c173d862a041b4196a00e128129078b83d41cbc1c30bc0b5ec2ee10bd942f82f3c0abc01b7e072e019e97fd6f1072cc1cb70b1e46a650a842c10a5cd706b0c1968002b200eb23256b0738acf618a810910bbf02b260790aba89ec1e9ccd2cc2c760720aa981e3100ae42ebe1a216f0fb8738042ee10b59c6802af3471201e2f0700002e1c901) (cond (Nat.blt j 56) 0x107aff617a52c1002a2e0bf8c2ea40b3ec2e2a0ba9c2ff10fdca88042ef11b629eb19c82bb183a542a042fa606bc42f30128b7dca5a041ef20bbdc593b6a4424107dd81d6907b8d386953246c1a52c91b052897decf694a81dcfe96a0479f697a52c10189c1aad6f106cbc2f7e13d120002a240be889fc2e240b6fc29f20a7bccd4a802f7e078f0a8c025c84c107de86a45c9f073dc1abd101d6c0c3ad59c2c7007fb85c4e08de510bba82c6f0ac902eed074f42ebc074f82fb712c0758124c007ca01c3607da590bed02ebb0bed800bfa8ddc1f2707df81f68063ad78c2fb30a3a02f7c0bed5607ef80734181ef00e80bfa4dd81f7c07c9420bab82faa0bde02fb20bdec2fb4071d42eb9006a371fa5ac10a3901fe60a39418e885dc74a04dd17078f02dee7324c1ee307da01eaa2a1082cbe0baec2fb01ee015bc2eb50a3cc2ce80abcc2ebf000321c84107f97b71c8641402eb20beb42ce500a8723044842faa0baec38aa15086410be84a0b1905975fb25a81ec942190460b186cf724a8106ac42ebefec9219041d2e0feca88041d2feca910904036607cec1ef607bd41eb6073ec1d7e078bed769d281142df6002fb787da96a07b61c864136207cdc49028b3 (cond (Nat.blt j 57) 0x10bd88383aba6d94b04fb0b982bf40e0e82d640bca07f8296653b07c9019f5070002db408383e0bd802b760b5a0382b071b5f801ae70a490285e9ce0f300fa8b90ecd40a9882bb7142f2f0bdb0382b0bcc54e42067cc4482f3206fd49893c800bfb08902ba00065203042bba4f0076cc7c41fbd002fe70b4e87e42b74238401eff4ef26323f0028ff0bec028fd5a0002e3006ca5ee82e7f1720a8f7b6548641ca9521905f0b6b0032a19c1119b81db5084210805cdc2fe40bdb819360bcd8f841fe8067a019a907eec1eb3ba8c65b0419a501df430e0c82f340b4f02f6c0bf882a260fa075d8ec96a0403bd2b71c2baa0eea3656c10c1fb6002fa51c1c7a0b4e01aa8002eff0bcf02e2d5715290bef41aef0bee819e30bbc87b3b71886410768003a6194106f8c1fad4e00c8c02f200019615e00b2fc2be5002ba322e56d2320bee41eee064ad13d0016c828ee0bdfc2ba20b9a01c741360c29b40a6cced8192a0bee02d82b7f853910b0479c1fa90c007eb59e4f81a840b52c91b041ef307bac7b880a3976a3a5ac10a60fda87804192cdafe96a042f4021484c107b9402e14981b8d852a0460beb19c59e40a7d965a0418ff076819de14b246c1319bacf614a81 0x4b84187e0aab04e85c1d1a413c06a840082fa832a0b09c2fe0072d4187f134061f4186a00cb10c8fec2fa90c1826061a6dd724ac1132002f2a37901ed41e610bca65d084241074f418250a2b029a3069c4ee4edc0072a41da80619c1abb0076320041ee40bcc42bfd0bfd82bfc063bcddc2bb70bdc42fae25ec81e3eb5c973a042f330bcc82ef10097325041ca30bc9c1ca4721940b0428640bfec2cf32a1bafdc8a042f70dc9fe4b0761f90ac1fe42109040076ec38260afad6bc382c43a2a60ee0bc87b7108641b53c42b0442a6075e4383da5c972a0697258a81141c7a240073881e3f862940b042d4c420107ad80071d8a803881d73537210a042e94c201002fa00be84aac1f70068fc1f660b3210806cf25ca81b3c962a04680d82cf720a810b59c3a82fa40bb902e7807c0b7801b282210b2a08888902e7007c9c7b88941db5441e31079d81d740689c8060bca842efa0aef01dac060b818f80afa4bb89dc2fc2cbf0e18acf254a8127827c0fc5b6529410a0438698b106c122f0c2fbc0af882f3726a0bdd02f3aed865490400e0b82d660e0f02f3d0e0fbb699524100025508013e87f52830e0ac2d630b9c82b6f0afe8383906a0bce81c6f0bfc02eba))))) (cond (Nat.blt j 68) (cond (Nat.blt j 63) (cond (Nat.blt j 60) (cond (Nat.blt j 59) 0x10bcf49077061882948420107e81fb01e01e4998186000a5424041f627e727cb75d94b041c66b85d94b042f7e0a0989f43dc40b5a0387216b0b5a58dc2de70ad0b798483b59086410a9a01bb00b30b0da9d7592c15ff0a5f02fad0b90a9984f818750b506794283d001b7a0bab02faa0f20beb04a01b41e3206e076f800e1c42ee00bdf838660e1a038690e1ac2c30075942fa9001c7407b98025d91c1071d01a76600250c841061950f8186900d954505407bd41ceb074b02ebd282ff10b8ac2f31061a840cceccf11890ad1e02aba07d06dd41c270be9c60bf9020bcf10940060d418784458800bed42beb0b0d02fed0be8c197a06dcc1ec5841d6f061dc00838b20bed02bea0b6f02c33065e41e829780f5075b9fec2881a059c033733843e4274740aad81e41b710a80708c2fa36770b0ac02190c010befc2060c42f3742001d6a18a814702c1e2613c0a0c01ef8842910b04032f3a53a40b8c15cceec032a1c8106dad7c82db56261b9b86d94b05ad050a0e04331437420202aaf6a80beb8180182b1c4e01ef4088a06c01dff07dbc4fc2be400032a518106acc7bcb884ec5f46944c41aa213813d0038a60bea4cac2c28072d81df006280196e07b8c1def 0x10b1061f02c82cc187b2061428a90788c1d2e876a42b0528addb652c1edca42905b0b1e41f72062f02eea1a606ee0007ed89f81e641800e0c838bf0bc9818ab00a9852043002c230b2b838ab0e2a40420062fc38a80bca81f690abd4298598000edca3042062e0ff82fa30e2986c038a817807dac5e4022a4784c20e2952cc6bc2af22ff07cb038ef001baf4784b066917deca9219041942df80683754640abcc2ff206607ce00077e02824060e0287b7ed0b3d4507ab028c186e07eb5fe42942989cc186d07dc1fd4aa81bbe078e82fae0a0d91d46f0ab510c2cb8b5ca64a046dc9a82fa40e388c981b661b50b7d800e09c38b4062802ca5b5da94a04387f0baf04888e41f41e2c07d8000e2842fae0bea838760e1dc2fa90e1e4387a0bed82c600e2882ebb0bda019ea0bde429e70a7ac2a2e0bdb02e390bcf8386a1e83ab0b9d42ea5920107d902822002929401df207ff81832079a828757e700b6545042cee0a5d42ead09fe41ea50be98387e0be9c00c18ac06ed82c63b5c962a04ef1fc0c00187246b3c33bc0b99cfc81ba30b7b58f82d7208387b0bea02c3a0e1c038730018637ee06189fa82c390a0ac6c4a886ac2cad2fc1ac07dc06b498000bff42e37) (cond (Nat.blt j 61) 0x10bf9d0c018e44780b9e908d0ec2df00e0c01b40095320804187107bf402550d010bff43802fb1b5c974a06d72612810bff030648838f3073dc5010c42e390740e4946e4383406e073d81f680a4073dc1af90600ba0bf8429650a8f018be34186d0bd0bfbc2a350097323040258c9c1081d61063fc30bfb02fab074fc39380bf880063a82d80074fc1e3e063f42b7b0bfaad7650e810b7075e01df30b8f01f7a0bf9c03b651410e2cc3836007631207b50842416391a91bf0bef18c6502c100dc42305429ed8b0e4982ce313a0e4a82de98f10ac10b80bff88001f6e07590d0e1a838f70e49c4e02faa68a078d818f5063e8b0b8d41f730bf801d71077b038ba0e2b438300e4a2df6a5a813b807c8c6902d02ce90b80b6a65c42b0420e3842f6307be42f66010e02c7f0bed994a502c10b8bcc5d48281da6e42b042e0c420183a621a040062e81de146b06bd40063ac2e2b0e2c20ea58a813ae074a82c680beb43922063a400a0076f81e2a063a42fb41430b1d8025949410639c1d280beac00bcdc6fc28650e380283a0bab217258a8107dec2f7e001d61076f0387d0e0818946ac2cb1ea421090438e40e3ce59690ac1063a038aa0b1c02f360e2c41ee9001eba (cond (Nat.blt j 62) 0x41ca8071d438690e10e4c418b00e4d052c80b3ec39391ca0e1802ebe0bad661f992c10aba02aa5003b458c193152a064d50a4ef3b7254a4152e2828b8063b09062a418ad53e0e4e7990842410e194392d0e4c02cf70e4d4710318383c0bae82eb1987e94b042ae40aa84007ed8393d0a2e028b902a5f992c10e4e428b10ab8400bfdc39730e0a82eeb0a9f42ae0001e780e20e59400e0e8c9cce42ca3001d3407e981def074d42a2e0be8018e4644b818f90b90629018f8ba5c92b04187f0a40e0bc28b4142836b76c92b042cf70e3064e81c360a2d04a960bebd4e9d0a810a58ee9f652c10aa8800a484be8be510bba40372a1810c39272f20e18839292e82fa340371d4810a0d8bd8be800ab8c1c305313cdacdb030a8c5c802cea00a753204187f0b3a0ddca0e0d4d8428342f800507da01d7d074e039680b7942ce8a75c92b0460fdca7804cdc2831fe97549042a2d0a9c873350bf0a0c828ed001c82ceb07acc1a317b53201320e09028ec0a0c4cd050a0bcbcc2a712ef00eda7505d6990a8100da75204033136f33236e33300aad49c38285250b2fcdb4282abafe97a0402e10d493a61d4a4133d0b9f0cf909d0981eb70038f60bff438f80b9ecadc04fd 0x153b2c182b063d49084b42b00077a82c260b5982c7b0b1fc029d8d010aad51c82ff70779819ab0b8dc38e20e6e945cc82810abbc2d220b8d48d838690b8510807b658ca41168077902bc2ae50839a80bb8039a61e70e2dc1cf11640b61660038ac0e2b438ae0e2bc38b0078b038b13b7d86e42b045845905880edca749053bc1e75077882bfe0b1cc2c770aab819a40e2ec2cfc2660bd060fc392b0b5b1b80b9838a90beac38ab3b40e2b4007fe03866077b838630aab439650e2e8543b090fd5d44d95e00077801efb0b4f052643ed0bb00dca65042ec032994810e49d4e82d680038f00e6b838300b0076f41bef07be02d390e4c438e3b7c653a048a838a53e913e0a80bae4387c0e4ac392cbafdc6a0759790ac113813a001dc2c640e5b028290b8981c81ff007798f07ae0197706fac1ff50e090d141eae0e5ec39270b4b438a20b4bc38a43ab3b75a16e80e0ed2f439650e59c4082fb73e11663bf3e9001eb3a5c862a04397600297513c077d438370050d2e438370bfe038e60e4e4392bea9652905ac838fd0b4f800b8e8393f0b70e5847fc2d3dea97649043968002d260680bb891c01c684b5987e96b0438b60075312043831e9653190439320028bb))) (cond (Nat.blt j 65) (cond (Nat.blt j 64) 0x419e2069f82b3e0640acfd6074bc1e794090e1a82af243a75a421a056600201e65069f01881d2d56a56b1c20abc0d0abb42b210acf510bc43842107a855100101b650bb00dba73041d75079fc394fd74e92b050d52002b393c1e730799838647ad75a431a0407b3142b370adac1e71202f82aea3f444f02d75d8e81078f81d339863109041e610dec002ea11010accc2b67079b440ba0ab98fc0d2c0102ae50feda68069db652c10abd02b30110acfd053ab00506ce02d7a075a40369d8010fba658042b26428fe943290400acac03ee9d01079910942d7bfe9210905ce908681da4e92b040b5dc84a05eb1edc1a2f53b06db038307af03724842410e0c01cf307ce88067f8047b0739839f40e3d82d2c068b82efe0b4d4392e0e3902b220b2b82f7cec94329042ab40fec968076bb262811e1b5da84a0438be067f2d7610e810c2dd442010b4b41a3b0aad01a7a001a39073af613b0ac106ecffb084241036a1d92410b3e038e3073bbb6a50a410709c1cb70b0b42f08cc1d24077fc2abd0e0ec1e24078881e2300015084c15c21cc8201065d95d02ae60acc41bb80e0be1e550e810087434042b310af802c350a3e039620098745042fe30e1a4397a065981d7e 0x438e4210ea48681437610a048dba92090407039a107adc2dd84201070bc1dab282be1242ef60a44a81c443a962a041df507fad0a81f3c42c0a9b038a00e2e50ea186810c00aee0f077d02a2707fa43a3607ce83a640aaf02a6a0a1a838b722d861920b054ea1868100392e0b683fa58ca410b68800b814a242a220e4dc3938002bb6bac864a07a590ca410b5f8043a761a04029d0c010e1cc1bfeb5c874a0400aeac2e90c6010779829f907eec3a2807cb03a360aab81f220a0f07fc09876419041f77067e828f2008764504f84025d90c1876984b05fd02da20064210042831073941a69009642006dd7252c10afec1bf30fb7658042da60b7981f230e1a02a72b6dca4a042930073f5dec2e94c60106b946069a50a838fd1438350e4d130e1f01eab0adc42af80a74318041eb4065fc386857ba6c843a047c82e98c601079e800b3e41a81a14fc343a1ab0abd4a017ad5e690f24ac100d9525040365094100d9625061db64ac1081890d04002c6f0e4a42ebc3ff0e1c4ef5a07a811842b66783941eaa0e0f8db6d743a0430abc47a01e6d079c41e6e001cf60b3c01969b5d743a06d7690e810b4ec3001db3069adfbc2af9001ba7edc8429055a830ac98db01e67) (cond (Nat.blt j 66) 0x418aa0e6fc3925ed86329041f2806ee800758429610b80aab43a7a0608166756233c39b50e5d868dd4f64ac107ee03b51b0a071dc20e3a439a8500103aa007dc82c360eab829ed0e3b43a67082f3d0aad039260e3bc00afcc2aadba7c92b042b241028b2275001f320a78500b7b49d038e613507fa02ab7a54d92b0438e90eaa83a634750a2bd4e9c8681da7e92b042aae0da76580400e2f835d90e010e68c01d90c810e2cc1f60d76e92b042f320e38828a80e3ec1fad26c0e3e41fae00397a5f30e5efb610ca4100d854504036194010fed6580430e5f038b00bcb7593a4ac10e6a02ed2f80071901851882dbe021da486c14c20e5c839675eb17817b067bc1fff301f2243e00397e082f280aef839777c1c61702bed0afcc1901e290a8f01ffe0e9ac2a790e9e42af107d94287f2620039a34b92c30a1f02bf00e9a81f3c0b0802e90c2010620e9dc38b60e3bc38b8382aef13a0a1f438ea260556007e01e6b07bf42db8202a39067add0e486c10e2b69f210e810e3b038a3864921b041f7d537641a048ec1f7d317640a0438e7864920b0438e30038a9072e90d41c37001dfd00a8430050c420798819e20e29c1cb8433070d400e5942bf407fd838a6 (cond (Nat.blt j 67) 0x10afa04b403b699c1072b7d643a041f6007fc81ce607799bd83ab5001cb40b1071069c82e2e0e49d3981de506fec0069801e210c2aae0039e70b9e43aaf0eac800e4843a220e79c38f80bde02e9d4601103c13ed9e430b9fc2e7d07cf01f3b081fed073841de16f10eac00078a41ba106f99bc006ee0b9881cbf077e40065959cc1f680e8b03938076081de807cd43aaa0b9c5ad839af07ce01f39014c5902c1074941f6006df617250e8106ff000b4c03aae0eab439ea0e4c920e3ac2cfe0a5a050e3e41d2c0e6fc1f640bdc049439340e7b01bc1c839ee070ed864290432a9074881c21f250e810b3b400e6a839e4074801e220788400729450e6d439aa0e6d82a3e0ff0a232f3650c2aa00a4f09062d4393007cd01be60a7631804c0bdac39e90e79c06a0364062cc38fb1250a1b01f650aea039e60e7a13f3613a4ac10f80039be0c20e6d839b20e6843aa00a18c38f40e3e43aa30e3d83aab0e3e03ab90e3e82b310aadc28bf0fd0e4b0a881801e01c01dc007d0a7b82a7b32a2a167d0e4b42ab60aa8c28690a2f42aef0e3e038f70ea88d8438f53600e3cc00a4d81b700aa9038f10b94318042a10c6010fb53180418230e6b42a350f600964370403ee9501 0x43b280e4d43a600bef028260ece406ad0b3c43b270b0881cb30b0904b02ea00b9fc19a6003a82a3b07ec0014c408107fb05bc5fc26ab06ea03b25072c400e8acddc3b260aff03b2436585a421a04dac5885800077e42a770e8a439720ec902aad2660ec8828370aadc287b85a962a043af962f0e4ec39720e0dc1e2c0e5d42925ed9642905b9050e5d4dcce8000b1c0382e0b9b83a286316a9063c82fac6700aaf41eb60b1842ebc0ea0e4b01e6607db054ab1b0e9864290439350e20e7e839f60e4d83ae40e4dc39380e4e43ae70a0b3a61d0a41e96210904393b0e4f006838aa067c42cad072fd12039f20e79802e14c8163127d0daf99b06072cd9b4197a0e5902bff0e0ec2383a320e7dc392b0ecac2fa807fe02e67064883a2453a0eaa84dc1f4032713a063c058818e77c3a23136539001e2d077e430b7a02075883b81cbf0af901873400069ac2ab90639439f43c2fa5003a39064881df8b53c92b0439c3967077c81d360039f8077ac2241bac077c41bad0e601add9943bc23216a00b4bc2ea407dd4186e0eae8393d070b02abe0060e4a43a2a0e7bc392007eb54903b230be8039302c1ff00ba8c18fa0ea643804b07fc42ea71bd00dca72041ff64f2)))) (cond (Nat.blt j 73) (cond (Nat.blt j 70) (cond (Nat.blt j 69) 0x43b700a2940372a0810e5f0ac81bc3b670e5e03aa007ad828f30a7d41fbc384cc02590d410acc0efc2eb30a7b039a73f53ee079e4af060e783b6a482413f575a921a0616a4868100743120439ba1e40a1cc28721e3001d7c07efc1fb70edeb2990ca41b5da64a07b698ca4174a631a061698c6810a2bc6f81d28517430a0400be076b03a7a0e6843a7b0edce1d2486c12439b300dc92507b7084241103b41e60641920b0429eb537410a0400e6b42de80bfc01d7deda6429041e7d3230e98698f086c10110acd82fed0a4f439aa0038e76be06e078c01e2f079b43b3806e90397206a886881c2146482c1079881ba40e6a41cb8073860f248681b5dc83a042e42cff0ba882c30342c32063dc1b720bab4007a9d30a4f41a7e0053214043a2a0e7fc39fe0e8ac28fd078f88cc2fe06f76a566a12e131137245d0c064a83f40290c501072ec1b7d00ba74404029d04c1072e801d0c4010a6ac40f307ee41ff60dad5d610c6810ecb81b7a178072bc1b7b017d83a342819b21a71a6001d76182e720e8cc00a1802bc3b2d0e8cba61d4e410b3d02cf60b09419a80b09c19320818ec1390ba881cb606de400e4d83a610a09c3b3a005a418ff072c43083a2f0eca82e6e 0x419b57607ab0e7fc3a240ed881da528007be81c72063b03b2a1ab07698197b0e7f839e60759860758ea3190e81002b7906cad9075803b7e0699039fc0e8843b7b3fa0e7902bc1da2077c01ae9066fc1da40ee8002a1518185a543a07b7190a41275b8c643a043b761420a08899520a8bc1d3d061074d039600020e4fc38ef07ca82a2e0a2f00a8c653a041d3c074e81d3d001eb1701ffe1c01f10e88100edd439f80ebfc3b72076983bbfe96542905952486c1654920b05ecc2f770bbb019e7073901b8c241ffa0eaac2aae1430eeb438e80eeec38e983a641a04aec00ecdc3b3807ff03b3907fefb5950a410ecf000b6cc1de80a97318042a220098737043b2b831920b043931074b84001ea52350085312041de30a7f81d2c0eca2a3250e810e4b8007a842f82acda01de1005c5c941c380b5841ea0001ea906ab039b80ed941e760020edf42d3f065e1d881974072d86f83b640e6dc1e7501c883b630e798efc2b3106ab83b640ed96e1724ac100ba654048ec70eca03b29738521a06ebfb5681bafe96a041fe91b4b7d543a07553a4ac1003b7687a543a043ba30e2c60e9486812a3001c29079b81c2a163002e601620e7e03b380abb1d658e43a770edc82eb6) (cond (Nat.blt j 71) 0x44753921b043a660e984025d08c16af00ee03b030bb841f25edc9439048e43b280ed8000e8f03af52680efc03bee331859421a05aac3b260ec94292f23b001f3f07ac9ec1f841ef20f08c3b250ed8839ab2320e4b41e760ecf402e195810b38cfc83bb323208ecc39c3ae22350adac8cc1db207cfc3b232340bcc48d83af20261d4c6419865319041eb80ebbc2ce553b0efa82b680efa03a220adf400baec38a90eca83bb307ba41f290e2a8207ce9eadef03bfe0ec8039280bdfc3b383ee073941eb70eeb82ce453a07afc2b670e884007b9c1f290b6a03934083be87b7071c460a0d43b2107a8c3b3c6a40039720efd43a2e0beb428340bdf43afe6a26a3539421a060e5086816a32f4001eeb0acd81bee07aa01e7f0b8f82ea1c60107c8c3be3639421a043bf00be8e0ea486812f0002ca20b5d82f3a07da02ca43600e6f02e548601077902fc197e0b4881b8387f0ec8038340eea438a00e7f03cc2d6f06d060402b311c307afc276307ad43bbd066e039f7066d07f85841d3c0b6a42cb8068ec2cba067941cbb0b50bdd4197f003ba30e8983ba0076d01df541f902efd060002af0065d01d64083bbb0e5a1d842f2107ccc3a200b30a3942f240a8dc0075982 (cond (Nat.blt j 72) 0x16f507d802f220edc1bc8032a48810e8fc02a508410f188dd41e240ab983b6d0029730a9421804907db81ea60bff488c3a600f0c43a760b96218042927b76ca4b04195ad4aae58a902c1517620a0400ee843ae10e9d41c5ab1ab40325d1810788c70e4f02f7c0ecd9baf7250ca410ebb4296b649421a041e7d07d981ee80ba9c7ec3b710a86518041efa00a8712042efe0b0a01e7c0dca718041c2a0e2d83bec074c01ce10690ebd02dae3ee0a4c40067a1efc2d6c54a07da076f00e9d43b2e0076512043a770f0a03c2636985a973a0436e365ce50868127e0aa809f41c22003c390f0e83b3c079d83964082f690babc3b3b268077f41dea42a0e8f02ba3001f3e079e02e7e079ac28700ece828730a59000c3a6a083b64072e8297c0edc9afc3b3a002ef00bbc42ff107cf000e6b1f07af1af43b380edc03be6072e01ef707bd83a3906da498c0072db1d0c42410e8f060e6b2614c42410b6f8207b89ae83c320ecd43ba40bed000839a86dfb01eb80a1a9ae42fb30ecd000eff03a630ac0a1a43b2b0bec83b333256b80eaefb6a5524173d58c9cca01ae30a9d400ef903aff531760b065d4c42410e9aa1da482c10efa81f6deba92090400a9c52342e2c202bb5 0x43bae07d9829b8008e590ea42c10e1d8f800074b05bd0ec2f642bd7e32bc7aa07ea01cf6068909e839b45b81b95b02b00039f4244079842a7d483aac0eaf09901d2b0bd8c1f690b7f5ea5ad81bbc0688d5f83c650e6ccacc20abc061caed6fc5001eb1a963109041eba0a6c81a320bfa028be2b20a2f41a67073d058cae800efe02ff30bf9c3be00f0d81d2807d9c2f6007d983aa97a606ee43b3e068801f756b30e6c1557b0f1895bd42b00edd210f28ac12b7081eae2a01610a2f0ae028bb073c800abac5a650e886c12b6281cefd84ea2b0400a21038220eeec1f3a0f0c429ac07d881ba80ee883aa40096413041e30078e01eb20ece3b6a506410afa13a9ab039a9568001a290efc03a74078d82bb800a962507aa590a410eaa55c43c3806b9050eabc29692370e0dc2ff207bd83b2e0a2dc39a60a2e01de800a9213041839fea21090428e5d86ea2b041e21001e3a07ce43c250f0a006be07a981e362836fe0a5fc1ab23967a40eaa8382a2300ec8829350f092dd7292c10efa0dfcdec00f1d03b776f90bed82ff60eebc032a508107ac01f630fb728824107dd01ea30bcb43b74073d4297e07cb0000a920306486882c1651920b041f6d2a201c803aa5484))) (cond (Nat.blt j 75) (cond (Nat.blt j 74) 0x61f2992810120ebfc3b20431760b04029d80c176b320a07b7298241660b3ca62a043cea0a3e800afbc1ea927e0ebcc3c630e2f109818246c00aaf08d41c2b07c8c2ab70ebe0010c4041143bab0c18220f1842ae30740ebf01ef80f2ac3ae11f90acd099c29e2964a20b057981f0007107ef080f0fc3af10f3942df04840094315043c3b0acc429bf65a6c38b7003a257b31b70ebac07bb0ee998983ae511b87a50c4241b8fe96a043c37582b2d0a6ec00b6c1fa82db10e2c83c633fc06cd540acb029ba006cc28270e8803ba2007904c42aac00edc9304393a7fe7038770f2f1fdc20f1c49fc3af712107b9838af5f4003c7307e93a61d5241079b8387d0e1f03ae50e7f01e6f0e182d72a12817bc07ff91341d6307e841bf4282e7406c802e76edca64906d7298e81631a90b041f76142fff0a3d428f4074acbc41fbc074a85e9fe402a108c1431a90b0729364ac17f2002d777ab0bde218ea4ac1009942bb6643a92b0438a20b74318045001d360a6882bb30eaec90eae41a600eaad90aa42c1e96420906df2992810e1f40205a02c9dd94fc38270b5dc0150c0810a3ac28ec7eb144068ec3aa65ec0eaaee1b64ac1077ec5f428b70e1e8029909413e300382e 0x43a700efcaa1fa5ac10c3d2b0ec9c3cf12a2ea92109043b37070b82cb20b3c43003d2b6b1061984191a029f10ecd8293b0b2c49dcea85a042cef003c330bec080eeb43d296af0619190ea46c10c22bd0e3ed5a91957e82afb0efc03b330b3b538460abf42938003bf40efc03cbe0efbc3b320f3853802a260c2afc01a8c2ca20e9a03bea007ec29350e3e373a5968154ca62a042ce8003cf10f1f01ee20efac3ce30efa83b2d4bb0b3982c640abdced418b707fd04883ba90f3a43ce6ea97629040081ab30ebf99603bed0efa43b290f2dc3b2a0ecac3b2c0f2e82af60b5a1ae52060ec3cef0ecd02ce40b1882af50ed88e00607fd850f0a002dd91010700eca81843b2e0c3cfe083be70eca110e8dc3a760e9803be2002c232b20ec9c38f043a003ceb1c06790e0c83a3d0eefc000a9826041834edca829043ce70eef030f0842a2b0e0bc38390ebc83cbc72dea94209042f640a4e42936021d90ca41082bfb07ad4aa89dc3cf30e09c3aef003bbd0acd03afe0ebfc2aea0b2e02d3c0b0d829ba001aa60ebc4c2c3be00eef03afc0f2a83afd0eeec3aff2b9a643109042ae80ef9c2d3a6a910182d0f3841fb50acc82b76ea96209042c330f2d43b220ebac3b21) (cond (Nat.blt j 76) 0x400ee903cfe241efd19bac18a07f10600a80a92108042cea063e42c2b0edd0032a140100da850041eec0b9a02abc0b4f426ff67066f0af8c182b6aa6ed0f0983aa4014fc2e660ea8d9a03c256a9003d2f0a08f66150a410760e99820adfc3d3d2f40b3c83b390f48cad038710aae42cf40b3d5ac9bb8007bf83c270aae02cf30b3d1e8dc8d8ec3d2263663d0ece02e640efd98fc3b6e6650b4e5be998998598c00acc41ec29bc0f1983c210edb428a6061e03cb70ea203d2167b0ecdd8f401207e70ee0bb9428b70b7cd2bc3b2b07cd02802f7b0e7d03cf90edec3b3d0f3d5d0aeacc0acc0b076d12f43c200ca4218040290c841edca3290420f1882d438700e1e93c83b330efd43cfd76e001aeb0f2caddb28ec10ecd4a90286a0e40ed9d8d03cfb06e9c3b310d3c03b7c2b6637964a21b059d000efc83b37963a21b059c838c283cd64ea2b043b360ece000e3b4186d603b300b9809fc1c028650ed89ff81d59d83b770ecd53ac3b370e6cc3b341702a63a55f807c66006bf4d8002440f0dc3bfa0f3c83bf90ecf13a820eed43d31061b0b3000f3fc2b700b3d02c720bc0a7d82364142cfe0f3d03b2a00282112f0eed83cf60f3ccf001eee2e30b3854b03921 (cond (Nat.blt j 77) 0x107654380402e5d94100c9765040372e4810b6f419710fedb38042e2d0f0c038ac0f4ac3d2c0f4b4396f00dcb32043c300b8b83d2d0f4bc3d310ea903fae1e0153b0efa8f8018c2caa0ad9418c8420153b074993982b250a190250842010aac01f780afac29ba53c07d942aaf07ded7cb754290428640efd03d380f4d130f2fc3bff182b6f0a7e83ca4072f83c690f29439fa060a83be30e3a050b3801930649210a050e4842812f70e2c82a1902010afd83c720bfd43c700f5a43d6b002cbd503bb8064b03bbd0030f18c3c3f4b70f4fc2c660f4b42af00f59c3bb70f4c02d2b0f5a42eee0b4b02aeb0f1b9cbf6ea486410a8a439f477a0eef42d707312dccc03290b49d5c8b077102aee0b74308041efd07ca01928b5d874a043d7a002d260abb41f750b49dbfe96dd8a8100b7624043d290aad45077eca9209042aeda8b762a042cf70f1943d750f58039f95bb6fafec9109056d800b2c42cf10eeb03d3c0f4f83c630b59c38ab0f19419200b3d5c8c2d750ed9400f1d018ff0b2b81ef43fc3fd0eec02ae40f491c8c2ae6071b439e90b3d1c903bb27250b59438a00b0d8182d01fd3b7294a411039a6eda54290400f3f81b730f2a03cfb4eb1ac0f1c018fb 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000007f04000023c1000009f0400002bc10098763040261d9410edb96804150c860100edcb50661f25ac1)))))))

theorem ok : empty (outer blk 78 700 79 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 78 700 79 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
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

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,true)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x661948241ed8650905cb4d863a04600025950c16543209069f2596810b43218042e9d5201b4d873a0551cc868106200010c8401004321205950c4241954310906950c4241b54310907150c424100543150429d952010b765480431d952010b96548043b6d5201005421107b71d82419652109050dd94a810b97438065d0842410a60710edb8780580abedc950905d0fedba8061f25528100dcb70076e9d8241b7c954a042e9d0e0100b7434069f2552810b732180403729c019873209043fb69e010dc87380773aa6281ea9650906df6a5a81b7ca96a07b6a54241edca909041b83729ce0100a87320400dc9648069f725a81b7dc96a06e3725a81683b6dca010fedb780402e18c810b864280402e1c8815ffb7282410edb6380661c8424158372a6201b6dc54a04369c8601429ed90a810edba7806eb7262810ba8638072a19024186a954a07b7f2a281fca9509040661ee9528187b964a0403b6e10160036e94419642109043b618e01fedc509055feda509061b71528196dc54a043b6a62010a8642804036a58c1a8dc96a061eea5a810eda87806ea1d824187a954a04372ea201cba95090400b8742804361d0a01db87609061f725a810fedb8807fb724241 0x4298207012807306f0b40720b80740bb0bd03b690824100eda6504297b59482410a507800da84006a1f25ac10fed848042b42d82c42a194a01002e550601b8c954a043daeb2552810b742180661d082410b87418042e1d0e01245b8032a54c10c3803883f06a9652090460e60b100025950410ad0ba9648042baa58c8241b4c963a0400ba95480432a5520100a95420402ea48c10f3202e9d86010b300a76340402ea1d810a10a20a7321806eb2596810a20e60fba5480428d24c00bd1c3edd86010ad00b76340403ee9d0100a6541041e82f83729920107b0bf141f5234630806c2c000cb76106df729a810abca6320904e0baeda76090769d042410feda88043fb692010fba748076a1d8241062066bafed8a07b61d824106b0679865109041a10dd94681a4d863a042e90c601002bdaca8760904372a120100dca84043721d2011c191d50c824107a843a92b041d100b84318041de61d48241437521a040084321805fb4da63a06d369ce81eda65090612994e8115887c965a04600a754105c4329cc82410001d950010660b8754806594c82419875309041d4c8601002ea1d2010da874804036a1c0100a874206ea325ac100eda85043729d201182a195201) (cond (Nat.blt j 3) 0x43c84b448c4e44904f85d05d46d80361dae42c1060261db282c1185b41c05bc310c8601071b43ca0b07b710c24112700dcb40043063005e05e452c5f501a6fedc809046f8000ca901045ace0082c900032e40c100cb90504a16816716a00cba01045c05c61dae82c1b76ca0b045cd017cb86ca0b046d02e195201edcf98b06197282c10dc8638040076421806619082411c7dc7887e47e837258e011a71f70ab0ed8748047b1900dba91056feda9090541c2a190e011e81ea1eb1ec1ed1ee00372e1e011691c684372596011a3642e190e0113d964320904680f0edb74805d2e18e81007b7b72482411630fedb48043fb6da0117d16200cb92304032e54c100dcb42040372d88100dcb72040372e8810699543209041d0c86010e20a43218043fe61d0c241cba430906d3218e810710f70690ba421807b721824106e0b587ca96a045956965430906e32596810760be0e3a754309075d50c2410dca758043fb5d6013060f61370bc0f50b70a507e00eda710403b6a1c100a87630403aa1d01002e15060126a150c24154a863a04372a1601cba860904d0ba003fb69601074da54309041d82e9506010650b60e80761290770e7003c43c82b84841b6d3594e8106d 0x6614842411418c3e81903e03df6d0c824123423700b7436049888ddcea14a810190a874280479991a6227427651a05b0a84318047c03d84b47ac00f81ed0f01ef0f207d002a829c1f802ea40c1543b90b040321414100c8605042ea616010dcb548042bad7218e810ab0b53218042f88ee614c82410e10e3b4c853a042947907c8788000a92050550ea42c1876a90b041a81d9506011ec1ed1ee76ca90a04e0b60b723327f1f800fedb4042e82ec8bc9f02f07e87d83fae9e011c19c6b42a1d0e011af0a874180402e1d101065eba86090459c02e9d10113e1af1680b71b11b71b20261d042410b80ba7418042d42d07c87d47d07d87e1ccaa42c10ca8738047fde008fc1d7fb72a6410dca8780560098745042c42bf150c824198432090461e400edb82048d5c00ba872048cc03aea14123606607c00edba6048e09a81d88fc8f40b8dc54a044228865a90b06a1b242c10672661f700036ea0412860dcba78069ee10e81a76b90b043b69ce016c7bc9800ba8c90b072e9d824123d1fb1fc005b05b84d7b6be62c1183b69d20123a1e9002805d41a01e05dc1e832a1d201167edca809043648dc4c21db242c1001ac8d06b41bc0372e08123107107707c0f10a5079)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10f926e00ba05ac600ba870076e1d0241252320fcb950907b7f2ea8132132b32432916200aacb984d85944e04f0b884ec030caccb0cb4213c2e21e61653282aa2e513516413713b2e113a00aa8ccc037255c1505ac1c4036a54c1521ee552810b8653806e36a5a812a4002c46e4321d0e010d8743804021d0d01a87b96b04c9c21cc86013203282ae9f25ac128998bec5b69d7242c1ba9c90b042d02c4ac0016322438594f2853222b40d87548044b04d4bac02e1d081db87509040320edcfa9b04bfa9650904b30d38f2a622800ca903061d6a42c1002a1d520122a22c343803843f0aa47ccbea1d7242c1004fc8d049c4dc7e0350c86012f743dcb0a04032e4041843b90b05d0ee42c10dcb84804372dd201b87c96b06dcf242c11f926ff987509047cc9c03c09c80008760307a61d8241f98760905b06806906600a84050402a1414100a860504a9c32a18e010da86380772ba62c124ac03982a83a0212b2200f31232e41250af1bd008b88c47e42a09865c90b0448e6150c2412e112026f2702a0b543209041c83c429c9f88bc3b29ee152812ad00db85104aa7fb614241003c89bcaec8d03e0ae43e49ec8ccc22722a1f22370098657046b07c81d948601 0x10e71f232b1b632d33801e00b53050402d9404100b75010402e1404100ba5010449c02dcc1410dcb708043b6dc2010dcb80804372e82013290ba32b0b8731804608ac4bd0ac8ce02ecea06a82c0cb00f65430904b882bfb73d96c10af510f7142810b8006e46f4b207a8afc6c8b8403b72541b43c50b048d0b842d7b658c24187d965a054c9d82c10b875380402a52e82a42a600b76030402194c01340e987409044893007431004bb8af0c9cb8c0100325404100cb503045bc3ac39c00a7543760b042e5d52010098757042c0c1a632336f2e81aa1ac13d1ad0a127ae987509049ec9f03a421b0286b8b98aacbfcaec01fa3690f4431760b04c421760b049a06b0aa90e9d82811ad43b760a047f4a8c3941906b87f3b72142412f126226e1b02741e50f6a1d424106d2332f222f1e5230269009d89e49e88d09f48d89fc01a71a52a21a40af2b12b22b42e22bf0600b02e32e62e52e82ea2eb2ec2ee1f333d0f32f20a32f100cc41b81d950a012af2b02b20611a20a50f60054321050c9d82c10b926d00cb505055f98740904588590d1cadcd80e1792b906c07f1f51f644b909d82c83bc5b8b890caa42c10efb85c90b047e8029d0d81a85c90b041f82ea15201) (cond (Nat.blt j 7) 0x4db89d10edd4281b4c953a04b84aa8d9fb654c241a95320907a58c82410e5b7ca95a06a1f656c12f4da7e96b04ca841213681b4d87e96b04ec4aa8a90bba13698e812ee021cea42c187a653a04eb4c98ba8c90bac00ab0bd0090e21b226222326022523f1b31b418de108448c8e8de85804903c8e94cdc8888bce8ee32a5a81b84c90b04aecab06b86f8fd86f46bcccaa32552810ba84380400dc954804032540c13e60e70e100b2382f923914fdcea48888ac03b6dc8100edb86043d803ae1d4100fd43dc7c03e290ee42c11220dcba480448c494decdcc3dc688dd610ea42c12e92740ba873804c90c9fe619424112f1f21f4008b50c9d42c127a1720e30e40e50e63ec0e73e63653ee0f00e81e90f136b3e223436d16017d17a37900a3402194041008750104021d40c10ff0087405041e03c0bcc321d520123700b8763043e3b721da4100dcb8004f903b8ccc3882e429000097503061da542c107207100f00a530504029d40c100a850104029d4d8127933f10cd47e822e63282fc0b70088cbe09e4be90ee9428103fb70c2410dc321804cb2a02812390a873180421fd2fb0bf1e50600653b61600ed1a11b82af00af8c80c84c8c369d52010bb0ba0b1363 0x48172475702add2ab43c46c06443946f79f2ad06047617947847947a001bc32b643347f3f82bc43026d2bd3f71b132b987e54b044e8000fedc50429661fd52c127e2a0110a8288ab428ffb2542414671686ee3b25e8116b1620a416417446516546846f2a646d00fc11e45ecac8fc86e05f05a8ff4ebc9e8a9cfec1e8c80cd48a0c988e11c08dc8a4eb01f01f4015f00843050402190041008740304dd46a8ec4dbc4d0f80f84f8cc845a81906982c02c51d01f45a4000652050429d942010b765080485d94281327650a050dd942811b51673ee2adf98730905ce194281873950b04588fa4aa46b07f50c9942c13b940ff49b09b8c2724680702fc0d87218041c325484241434204c61ee54a8143b87b643a050b8036e544126f42043020ff50cc03b6a541cb63209049bea372da8143713a43943a43b00edcfc89c49a2193282c12663ed002f8edbfb65424127786c954a044b89b4ecee1b656c1009dcfacedcec8006e00751050401d4c141007650104d90527e373276337375278438750a04887b965a06df25968113316400df8dfce84025940c133d489a0f950c4ea89b09b8f887fc9bc2c4ea458c4b02e1d4601410b0af44c06dc3983943c002e9d18132c))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4e90042a46f1bb42b0f9872a90b061d724ec13ea4a942c3e642a3e737b37cb7da63a040008763706618c82419873109041d8c8601007321006ddb24ec10b8721807b724c241872930b0401079139c2b92ec2bcbf52b92f82d92ad3842c02c4bfc2c93a07ad3a93ad3b000065406043802dd29132f32f507947f0f73220f84bd1bd1beb87dc4b047842ac6e12e06e92ac7a92ed2a06ed2f82b9394bf02bc068190030c814100c4303040314c04100c6301040318c0c100c7303044c8ae80325818100c96360431cc860100dc434040371cd0100dc934040372cd013fe7c182ccb242c107300dcb4607b73d52c100dcb740771f952c113c42942b00b3212042ad2ed0d3b6594241b76c90b04372c86010e0b87d96b04bd45decb1d02813630b600019081410065401040190c801007650404188190bc099001d900011aa431065738640a04199ced902813c1d5188ac4acc1cc2d91ed1f51a91e919c03b6d8810b846200eb865040987640905400741050401d0c1410075401042e5d0201007543104b940261d1c13b23e12e31e6237e54320907d50c82412363ee3ef3f13f23ae115685f108d7738740a05761cedd028106743414a8ca9418caa429cccc2a0746d061 0x7b64c8241dc9320905bfedc7690568ca958cb242c1b65c90b043a1d07242c123f23500dc74404efc2e1086010dc4218050b258281fed9609051181c4b4a54e90c8654804dfedc869043b6e9201471a4b653a041e528929000620d542180552e58e8154dc63a0418bb73e5ac10019dff654209051e91d661fd96c1468371012f1290dbc9c6ea365ac116e47c2fc2713ef842a90b0518c017c2aa36d36f00e803fb6d6014e13a3b54d93b04e9500765408051c12c92d4015040410054201051bc8fc2ac4d04d92f0b1ff790c064654a34a93a83f81383a93f713b00d9535053ad3b1713d00da933050f11961d6a4ec146f46d3be081a53901ad3881b4188023a4a12ed13b4eb3e44283be42913c00010c8141432530b050c9cc2c11fc0e6b76c30b0400d86548051cd1c51e12b40654d93b051f51d03fb5960147a475ed63209042d5086013783e800d963306595082413e5129f96320906eb659681b8d965a0432a59601dc8e96b072a4c8241426432437754a93b05509d82c1152b51ac49433e454a763a04f94fa0fe4022314fe10e2a1f65ac12a73f34b212137342a42f00f8d1a2e9f24ec13783a00fba75806152a4ec1378542a90b06ea3e5ac14ac431377) (cond (Nat.blt j 11) 0x435b75b5b7c963a05a1230e30002e1cd01a4b873a0580b83218048f8ea60caa42c153a0dca838042a194e014af56053c010525fedc839050b42cc320c860100cb86107e60c8241a4b863a040261cd410ca983805d2a60e812322eeb21ce813b253837c0ba3218054fc032a1c412a432a760a04ca9d428132500754350405222a12a0376115fe1f258e8157c0ebb7dc63a042a802f354b873a05ccb242c1567b5dc73a0403250dcb85804f8907d6f53b83900258c8c13fd0a3cb93209057c61f72da81854b93b057c43b6152013eb0703bb06f84b653a061f718e8185dc63a04b994732b90b049bd3dc372dce0184b753a046dc000421010542f90dcb83804bd8ed00372e1015ae5e54bf3ef5e45e6fedc93904f80ec21db24ec1842b90b060cae42c10ea0ed8428042a0c8601008632305e00a86340402a1d8411802150c414bc008743604214c86014f64b43f836c13807c2792b35280ea2ae0073205046a13904f0084b963a0613718e810a506500f8d4ac2e1d020143f5af4602b333a00764020401d080412e23e4006410104032dd94100cb76304036dd94153e9876109048b02c4021d8cc108632180505d8c281db632090402e58d810b9321804024c80c1 0x10c5321806e1758ec11e4a75c93b06e9764ec100dc535057a4b017f8ae16b55f16ae96e1ce813b70a532180429d94e015e6014895df73a596815be5e31ae158ec2a17e42a8acc354a873a0579d5d969c05265391b000ca832056842a0abd9816e14856f405715f6ba7d93b054994b8371506011af1b05271b25e253552863ddcae96b058caa42c154ca63a0401b7006321204018c850100765340401d94d81e98763906ddb64ec1b76dc3b046caddb28ec1edc7639042e588601006531304483b70c82411af0053210042a4c8601876932b05924c868174c321a040328c8c1865930b04f8c29d88601b5c964a072e9d8e411653979d3854d9518c86814ea0b54108053c61524cac1854a32b0505d88281a5dc74a0432a616010fe985807fa588241862930b0539cc0a86218076a3a5ac14e257d4ef00025d9401659321a0402595141965a32b0594a4c2c1759321a04361946015ed4f62352ffedca93906ea70cac1875a92b072a1d4e41528417520a054de9970cac10b841080612994681008164f987639050f54d01e01dd8e43725d2010d8741805189d24c8681edfc98a07f24c8241004ec180d98cd0d9519c29829d7942cd8d4cdc2d03ac5f0a3385bd3e4339)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x15fe6e20073214061d258ec14116795a30ad00b7534057c41accd52232007531305b9bb6188241442f01c1287a965a042dd48601299e9675a862a042a69f65968166c4e96bca8c965a043b0ff9552a0f24ac100c95ab555f26b60a3123b7d863a06df218e815e632a2276bc00e98650489c198fbadf298e811f40a1571670874d93b061d324ec1874a93b043fb61e010dc8758052f599661d50e41748653a059a98d98e05cadd764ec175a863a069d764ec1a85c93b042dd506016396a93ec0ba548321a06d36a0e81ca832090406a416a008743704021d0d416200074302049f0ee8a8400087645044d401084141004320104010c80c10874308057e54e58dc2f94bc6c54c1ab1be19c54cc0372d4815335346a84e55355ab5be3774295a347e0076412041a47f58ca482c15a8d96320904bac7904898b94e14a99f771fa5ac1170edc93290479aa4f24ac15ebb4dc83a058255815cc7a96f0ba97cc45f2b4ca63a057cdf5e75f45fb5fd107ca9cf24ac15f953a1e4016d9e5b5678017e84d121efb85d93b04d5f61e1754c93b05700dc7540405fb5f800ca870045f2ea324ec153b12800c83230419096685a24d6cce816d401950d4100ed865057bc6bd7c44ac9 0x4bce9dae4ec1a75b93b04372dd601731754b93b045b818403c1e02e01b02e4ae02d9daea4e815735ed35e8491766060605a02d6a5db720e81a7dc83a0403b69d010ed76480400b8a85c32b046a04ed6a85dc3b05ec40a86c93b047d8695eb537af01de1ee47d60cb242c10f21f9012c527224c58000a700cb870047c5d95d983b6dc6010edb7580403b6dd010b862180402e1c481b7c321a072dd50e410ed7658040219484150030c80c117627ffedc20905db6a4e8107bedafc9b054e1df5deea1770ac111d99d952872e9d4e416f10a75418044b800ba865805daea0e814689865439041fc1f548405b65b773377f6f85ba5bb5bc73056d5bd3ff4b174aa07d83d43da1da54ec10f70f82a90f92a3006543104be7b7254e411f90fb2a9431720b0661d90e410fb874932b061e4c86810fd874930b05aed8842e1c42010074100055f2df2592816f1541930b061924cac10f5964a32b0590a4c2c14f1b7c864a042a1906016f7edc863905a844ac3721c6010ba8718058cd7ba9930cac15e085a641a044120654932b044901d5082013387405af66c0b8510804cd945d08281009a8018c80c13211bc1bd1be1bf07157839ac40325950132f67e0615a16a0) (cond (Nat.blt j 15) 0x59aed721ce8157f5e14eb01dd13addcbd94c824176b2f873f668005a17d839819e1d8c824136a122006320504018840412b66c9942e5d4e0176e007654604021d51014f0005432704014c80c10053205056d801484041005420704e9cd00b8743041820425009640505d8c025880410765318045c85f21ed9528100b65030402d48041159ca1d254ec1380254c4c1cb9310904066d5e13ad1362f15e23b426836133e27752801e90266d76a66c5e03ac1355e177977c3b33fd6306323b67bc43463f4353ee004b83b8e7af2fc060b5eb4af0ab0b8d4cb242c123212200c6533058f6e371968174b853a0403a31290e97aa2f72357a80d7321804ad88d4035d8d01874b93b07b5fe5ac177a1418242a322a75dc63a06e3718e8107051d52e0ec101ec1ec58c98cc032727517217317417500876350479002194c4117a0a037877f5ff17c0a36b9338564fedc73904371d96011c52377f9136e1d0e4115f888a03b61c6010a101db8d316d803ce876b93b056d1db0a03fb728e415a37ab876ca3b045b5db2a4e810a60e676c07a0e7061932ca0b07ea4c82410ed7548053c5d7724e8101e9ca00322877c65a7402e1d4810730e01f910573606717400032e4cc1 0x61d64cac12616240754218046889d61964cac1173b7c865a0418623d8e85b49ddfb5524c868116d16e760060c9cedd91ec105d9428184a321a049e803bc1740747681e24ac2e3632950b04688684019481c1006530704183b3a6330060a80194c8011e5b7c953a07a54c82413b31c40c03721c811a214695bb8182d6ed475005fc18276ed6ec01efdef1de9f81df02a194201d86e95b0403a34a8775da6e95b04006400b8761053842dd94e017f200b765404372e1a010edb86805efdb89e8df8526b97fb6bd6e073610180ea5cd46bd1e4dc8ac1d9002e18d017bb6e50fed96804dd018212722fd1b10608c68418257e16e7061fcdd47a0bf9eb06e5eb8d807adeacdd803a81f32290a3d987639047d8f17a060843fb662011ff17373a2fa1eb0ba76580431712ba0ab206ac928183c060dc2ea1d60137016e00037261017ff2f7ea93209069db24ec136d19b8c32a1d6015b400acc29069003724c4100dca35041833060b9e8cda21daa4ec100437a1e51fb2380b76218045b19cc7c8598594ab8ab48f0186f23b0ed875804030dd5cc152dd8e817ee5e57bd7f016e2056727f200c876104bac3061b59f0186b778b5d873a0579406362724ee5e403fb721e41)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x593724a810000c841010032106042ac01d940814e04e10d76508042e594201317650a053802e5cc6016267e9062b40261cdc106a4b0504b83a50c83a8495507a060e4b0dc962805ccc2c80258c8417bc07672e3380c18a012676976866b6bc4a84e15fb061e51b10e2e57142c1063d40129062e5d9e9ee18e81765a54320905ae12f418e452c736063954b61b2952810639418f1fedca5906a1b152c10639418f1062f418e7063b818e601684cf8192230d13a383ddcecf25c9847610f10fe1f84f65818784e7edcf95b05cd2df714e8173201cf51f52d90cb242c15ef4e246072e72c061d2e1b256c1b8dc43a04ca1942812ec01bf082f32f1017c134213ff1b70b706600653000419819d1334063e3b73fa6c1fedc95904324c8601374fe932090437ed6f6dc8e93b04bb0ba8000c8735061f254e8187c653a044e3fa54c241f9532090771ba56c1ec6f95b04360c86012fdd8ec63a05bc80063983a5bc418b000ab7fb5d8e416e87bf3233220639018766ef00ed87005bdd3bc03ae1cc15e300187606388183b6ff061cdac1c80ac17d16f42e1d42011b70a334fa8ce261d8c2412361633eb0076434048e48e94c58c2c1432630b045887b08f08f4182223e166 0x4f2819b6310ba9dc3b050ba9dc2b061ea4c681409901b64c7082c101186dc95a057c037254e01b6dc95a044f6a550ca4100edb640419b987ba95a043b59420165dc93a046b886bb066ec1b2eb725681066a150ea4ac1cba9219072ea48241543921b054c6482c17406a4066c4a2c000cb957072550ca4100c95350403254dc1b54c93b05a9c03150d41064915c4036d94416d9f2eb725e8100edba40419a7066942a18c6010a86308048077639210a061ec84281071873b92b06e4b2c6c100cb211045fedc21904029ed41ae57724a81b95dc2b0402e549411fdcb9210904032480c1643921b058c6482c10743108040065b8196c0615a7864c52b05886542c17a4331f54210905087142c14be86dc42a04067287a953a0419710edba8806eb725a8187ba63a069b724e8144196900ca96306a590ca41064b41d90c60106ffedca2904192800cba5304032e88c1b95ca2b041934873ba2b061e548681fa54319052ed6fa5b07b73e96c1521ca0b06950842413d93714a8176c01dbc193eba9dc5b072ea54a41ba9c54b07fb6a5641064b7fb714a41643952b061ce54ac187a942a0403b69901ba9c52b041cc842010ed6438061ea48681421950b06487142c173c) (cond (Nat.blt j 19) 0x1068b01a29010ec1a34fc9510907f2a54a410765108041a28865ca1b07fb728641002899c428ee3725681068d7e550ca410a37ab00fed8507b7ea628186ca95a041a24e86f95b05fd01a240ef068942e994e01a86c95b041a267f3ca6f95b041926104a42d21cea4ac1fca9219040954210904186413ea484241fca9209041fc2802f00643a92b06192a4ac10e86438040b87dc6b0488819fe068843b61ce0123d0ed8728043b61c20119970c828120307806963806a06b065a01b01b41a2506e0ed6548041d81bdca47f01a290ba070067dc1c41c81cc1d01d42c401120750688c28019661c8067865c20b0490772a6065f9c802a57acb0f20f6001900324c94100c932307fb70ca41341c019fe07b1a007c0096313061b72d6810600096301072d50ca4106f065d9be178c30ee93c210a043a41f4280007dc54210904182a0c3981f89ec1ed9543c21b0428c018182e543c20b0619370ac127701bdc19f70a80a987ba64a04f0666ef067d4e0b30e00e10764308043903067c42e89fedc5490400a8963a52b0419b4fa521090419b00b10b2921ca0b06e7714a8187b921a0400b40b20b187a943a0419e0a6dc94a0650f142c1002902bc28419e5066ac1f805f6 0x46e8706ab01ab006e06ac5936a4a817b736a36b06b9801b707a9875219041df2e5486410076526041d29ee5528107621080654b042c11c1aa8008621307fb70424106af41aa7a82dc1b05ceea0a81001ab8281aba146b06a0206c06d181bcb0e9063001c7f25482410da954804cec0102060a19e868c18f15418e717b0be1bd1bf1be061c40ca8652905a061bc5bc006388400ca8630506c1a7f061b41881a85b01a7474399c680064f81ab31018e00dc864804e863a92b0587c19c2f85a4185a0626419175838c1a74069c4068b29e00c9523041945e5f0614ccbc4bc5a04d6197086c1069c41ab2a5442411990e546c1135134531c20b042e18c60186dc53a0400b5063842c41a7f005c818e01018b60ad134069f97c81a7c6b7135133136320008171863952b0418be069e619254ac1067069c01d908201062c803ea5541fa54209044b869869c1a64ca9f54b041a6d16d1730002a5494150e865ca2b044d81a60632a484241069a01a704218e486c19864329041d8c4201131431520b04000321000459a1e4842810fe1610095217040325494130032484c10f2201d94820198652190619770ac1435210a043b61920107a9864319040ca952090654b282c1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x10eb1fb0ea18196d0e86548058c81afcfe86329061b724e8106afc3fa1c601179001885f8cc83c86ac1b2a12c008b5524842810eb00c9215046944946ec6801b27863dc2b041ab95740ee0fa0e13859c60ed00c91030614b706c107a032a18ca41069d45d8d0bd1631ee543910b0550e482c11a000c92050403244041074b92dc1b0618ee4ac12b70f0061ec1af706be1ffea37256810eda8680441fe0e173b852a072a148641003dc1882c0193a0633ad0641fc0160be06b901afb005e8a00b8765043f0182206be72e54ca41338879531a0460a2078cb9520906e572cac11a71ee3a41a400cb2130618ec86c10aa0ab0781ba07a0a90b600192e0f4001a7f00b8702041abe00b8732041ab8064a26194ca412f106200a876505000ca86204032a61011828449c6c831e60760a73208041ae21fc06b841ae00029bfb254a411c0218c94141ae01866068d8c07f141f80a7b864a042ea1920106ae81abb001e04077681d4006ae8183606ae76bb2628106adc18ba1f30218f086c107416e145c4dc0c06bb01ab537106ad9ef40063e9c0dc8628041a01cc1e83e469066ae06994183c063ec1a2c0086523041d01cc1c7f248424107916f0fcedfc96a045a45b41aa9 0x5952486c174b653a07f2a4ca41067981ba8285c0006dd42b01b3a06eb09801bb8067b458419ee3e016300db93306e4f70ac13b3fed9329050e0ec5df88f8eb080ab0aa0a85418059524c6c1541920b041af407641080619770ec1864921b04598006eb41bc7fc1bb24accba93290400054323040150c9419654329065d50ca419854329059b419330076544041afd06bf837195201062bc3721520106cfc1b60987532904182506d843b6dce0106780ff5490ba9ad8a94698743290419b600d87420402e1d0017b5b8ed74a040061fc369d0e010777ae1e01601e200a9655055066ac3b4372196011241aa2350dc6438041a01a47a0b26c12f12d12c1c313c32306db92c10b041ac2f40063941b81b61852c10b041b610bb061a01881ba14aa46c15b2fca9109041b63001b3900cba91044cc6ea14b286c1066ac1a2e32a5681004f87dc19a10632f9132062f41b3906ce889418610ba643804406cd1932a4a8106cc04f468bb7ea5a812642600019260f30be2f2a3e56c15c98a99324ac123dedfca6a0400c4f41ae906d06c9019740b86308041b44a0cf40863ca2b0618f24ac1863c32b047f85901b283c372a1a01063f6ea18ca410b306d907d470e80e91af) (cond (Nat.blt j 23) 0x1163f98632905a8a618842410dc6218040318c841233b94dc3b04406fb01ba80b763180692dd8e814ba1b76e31b606fe46852e00069ad29d2a12b5c3c021d9001864dc3b0425c1be606e896f4f4b77c6d081656210064b66f0066da152482c1854921b04ac06c002e4c94106417a7c19549439c1bf1068f41bf20604fd2b01614aa4aca83dc2b041c27003b61960106fe3fb60ca4100db833069d2e0ec106fac1bec4ab0ef864a93b041bef06800021950011700bc3069c19029d8c60106ee09102f83ac1c21069f9c981c41941bfd06fb01a3743f1b4cb86329053f43982e190601151f862a401d12b0f44b8067b01be50e40eda758041be347ca75b94b04a841d504201641920b04016eb69d2810679c9bc01a512d2765e90bd1aa00700ba74006e9370ec12a526b063d019e306fc41bab0e506d9d689d0a8540804a55952482c176dc92a049d849d1c178c2dc690018032a48c1b93c92b044f69d2e4ec10a906ecd2fc1bb474ba83a0404038cdc418f21aa3eb064d41a6506ec41bb2062e42f0900865410402195101105b43fc02a4c94113774ba93a042e419f94680214e486c14cee110e8415320a0400da86480402e190810ab1300edb6480419781642214ba 0x1071c4c881ca6081a3306ff81be9071883e03981a7a1a1014c98ec80eda768042b43b69c6014e90ada7b865a069ee506810ed0ac070fd4947071da507082c153f07e86dc94a040070ea9f7256810a7641805495058c82810ee57d0a54108050e296e19281071b81c370261d8ca4137b06448029d910174a863a041c753c1c7a065f092fe1fe0700b3101aab43300ed874041c6c47d5735762b806fdc1c764b35774a2006532704ff01bf25666c41ae001c676694a01ad581beb3fb27306fc57565a74c93b05d7724a8106ba1dc8197b4af63cedfca7a041a2cca8f96b040285071891ec1c2b06f990b53a82d3fb618a4100b5412041bb10edb418040069fd09d5ac247706fb01c6a064f82f95a0006f84fc42bd5c00065b01c33071a4b8c00a74218041ba72002588441101c306fa2e0601a384723aa070801be757206906cad1b61ce486c12674610a731080402f7070b8af1ac81c61067e61d2486c13a6069d81b7d3fd06bbff29d8a41070bc02e71e7242dd94a0106ed8f99106ef3e5950e416f252f2b7070a0fb41bf8ca7f96b041a2f0c5da9d724ac106e994f0fb0fe01ae9070a80630edfc97a052f8fd9d76a4a8153947601190df01bb9874b92b040))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1009b4ac8a889a05b0ac0ede1d294ec10765308055f21b729681a53c20b040341cea6ec1622ed072cd48c5801a2157206c8c9fc9d44b93c42d8a84025484c1072fc3b5d06010699c1cbf74dc93a055d3f24c4241fed8529053b5d3614e814e712f2622211ad23e0673ac072fc1cb6138010ec1e19c19c53f80194c0c1006532304021d4c410053200049f86072d82901901cb5073a8300ed98405b804d94134070c54bc1c61001afe4a60a95ea081a750f357506e0e65a70bf004b84a41c2a0a74108044e04987840073a8decd80e069c81c3e0d76548044990addb724e811340a4fec9329044d401d040812341f348727913306bbc1c7f071921ecc8681874ba3b05800ba32706592886c1cba2109040d8ec96a05eba19728ec12274f33c1ca0015941c20a965439059b44fd0070e81c7515abbf2550e41081a72200071f01b284ef5b6864ca3b056d82ec2fda011c42c56d42a82f82e990159dc64c82810d8710804000c932104ac42808072ccd90ca47070c41c6c154ed9914e42111b02b16c02942e42d54001a6a43fca86429056b82cc2dd2001b3a466071ec3d00068dc1ab80fc0ea2621bc865a93b049d03c81c79001ca9065f43f518c0071cc1843b6e9601 0x469c5a4007585d8ccccd901d2a2a7fa9642904cf0db153724e81079b4dc93a0435d086010ff00edb440403b55001343076320805bec28c28800ee0d7c41cbd074855c81ba32e4069c1d2ea4a812f553f1f3065d81aff130007a81a610b86528041b6f2200096533041cbf072a04955b952e18e813b547b63e5ac14e7072e81afab5d863a058c01bb006b8dd72a4a8163d1bb0dc75380400ed54180402d50401b5e541a0403b6d581003c8372486010a7337126067061a4c5e1071f03e41f995254ec117a1bb00f986504572907d100372e90100dcba604fb4eac7b83900073d82e0006d913b04b18c049439d8d96dc1ceb00a7654041b6c073a44e84074b439c1d32068d039402194d811ea1fb3e9073cc1ae912f62b06eac686e1770ec1074b01cae002d84c8006ad81ca10728848c1ce5073981b685a5136541b3f3245250ea0095327056557069f003254c411402a618410b2071a4ac0ac822be1665374fe2c3073a81939161073b401773694fdc9531090400748c2f41d28068a8606cc41ce1072994b019f887b940a06e4f28ac116d6203be5a5176073a2a53082c187ba94a0401402190d410ff13d2a752e2a94f54fa531ca0b072a4c4241072fc1ce2) (cond (Nat.blt j 27) 0x5d2a14e810ba654805d2e98e8100853270698f24ac106cb81caa06cb4029948c165dc82a06e9724ac1821c90b05d2e94e8154a821a0592a086810dca5480488a94f24ac11f200372582010dc9618052c01be2075a01be900dc964041db798dc96a043726160153e0dc9718043725d60100dc974047f4190c8201074320804250c82010a43208042d0c82010432108041cf20043204058cc1bb30ef06c009321004024840c14270093107045e1206ecd4ec4a95e56999fd7f96f01d80254c1c1073fc1d3a38498b1d8a41cf4073d41d38074e56a81bbb7eb1a91b50759c1d681b6081d633251ba2f067b1bb23d06ecd9cccbcadd0818885e01d7e010e01d3f2393b100dc86204deccb003b619010a833d37649d2e14a8165dc92a041aec06bac01fe581ba4174073d41cbe0e0090cc1d3a2343ac5a41274ff669001d3c0672fe95c320a06553086c10be1b13763f767216a23e5a112e4fc2a3666075cc4ec1d75001aff17d0075412059e57f8010c400107e4f916e07f57e3b223b5f400b6f10ad0a43703713223a52aa3723f3074cc1d362f81ad66e5f45f5075c4206bf02f57f007241b0073981ce706df06fd6d01d2b1e0074e41bad326074e9920c8681 0x58ec18f30130640b6441c6c1e363263f72412f071c40258c941455982701bf12e5077a9306dc85881c7506ea4bd0dbcea0c27563a0003724801fed921905ad8025884c122b1f213e6ae2af13f06e940218c84100c865105d3720e8136806600c652306e0f24ac183c921a06e1724ac137d4f80b83108049a5d3714e813a20b853180403d1781b7206de819e406064193e541b6432f06cac1b62581e2b061f58fa96329056071e01b41be14403af07690dddc00fd0985d32a4e812610dc7428041b3e076d802a5894106cc2596a4ac1a96fc5b061d258ac1066ec1b71075f7f1484241074881c323ca064d212ea4e8106ce41b37001de100ca93304f00dc870040361d94187dc86a061f729a81865d92b041b60701b68075d0210c8201073066c4d18192b0a87218041b302fb06bdc1b2e00a8653041df684ba63a06e9b256c1021f714a8187c952a053e45001c213e526cf987439057997cdba41a01a838c1c2506e9c1db04fb3b51c1bfb7f117606cce19724ac1068901bbc06cf41af006ef7e5484241521c90b042e9c86014f3a7dc52a040060cca8e18f64ac16bab7dc86a069f721a8106907080ef87b87ec7e81bac076b2ea3256c1ba8c92b06eb721a81)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41ded076f9e0095203061f248281077c4187f0ba87080418a0074fe12a48681076cc006fb01bea25d2994e8187b653a0418eb077b81bb27eb08ca41968681bc3101c28141eb106ecc1df8189cc18001dc06f437621a04210c420107096a2d9528107ab41baf077d02e9cc60126e6c010c8c1bc031949410652e706938906ee41baa07aa81bacba6c92b041df029fc41de603fb718a41064f8032d88c100ca623041a818c180214c82012e184b621a0418f00874108042a10420174a621a06a12e4ec1076f01e7f7e706e841de6001db0070b21d764ec1875d92b041db1076881da0081db7076cc1d26075ec1da80600612f4064cc006ac41c6118bcc03b71941064c7fb594a41f96520905d87d653a04192906be051806994b242c10649e9ed94e810a43108041d37317520a061cf24ac106bc80072840361d5812eb0a167373876d0e8072941ded581987e01a7800cb86706e1b24ac10779c1c24070b63c92b05d981c243436a1520106ce42a148601070e01da5701aa0070c292e14e81a74b63b0614f24ac1070d81d4c82012a376717c0a7521805d2188681f96210905887242c1063e5d7718a8102a1724ac17610b852180418ad653c92b07e594ca41 0x43ac3aa17718a81067880114754a91b041e72132075f212e9ce810618800dc7548041e6d75c962a04b9c1e62604ba12e94e8113007c0838838c19bb7290e473e014e9886810a3087531804281d4ea4ac133d005e820c8420138dcbd950ca41743b92b04de150f24ac10e506dfc1c33077f01d2c0dc5408061db64ac106bb81e26546210a0550dd8ac1078a41c26070c01d6e06fdc193907bde0ee58a8183b752a041bf7fa96219041e3b141d622b6181cab078c47001e24079981e67079a01e69065e41c610b9376073f01e31008654204dac192b285b42e484201079b0db42ecb077c81d2287da96a041d3e00da923041ca6743a92b041e2b0c1d4842010722af06ff01e3406fb41bef07bb40652c91b07e594864136206684007a0ed06481f861db24ac1157b41c7f074d82fc1bf3fa9652906a5be96c1069fc1c35079853d83be1f294a81064dc19f806ff01bfe001ea60eb2f61271c1e3e0f926d078fc3c83b44f4206be81ee4065d81be4065b03b81a7d001dfe077e81d6d077881def0f000ca65306997242c10edfedc659041a790edb848052c819f2001c2d0c952180402594941b65c92b0699724ac10fa201dec075b41c6875e875c92b0428ffb648241) (cond (Nat.blt j 31) 0x44901a8196c066b41cad066b019a801ddc186b061b0186d076a41ef172c074addc818701347ad0c1ba9074e40372e801065d04a84ad7a44991075844c4413212e02e9324ec106884807ade9f719681101da90b7410806df719681060eccbc4b41eaa12c2f412a1803742f307a9c1c3a3a1061c0183e00c075f1c90bccf9ddbc183406190186500987550418671e3076804c41d227a4076e8183b141e2f2e0badc87a041eb007ab81ea62f007a92a1b24ac1070d82ea14a011c186b072dc4984941839067f8df049c1c7f060d41b3c001b7c074b019680fea7b965a043f83e4412412300c63250419fb066804903b614a010ff072cc00ff548621a049dcee8df83ec0164060e01e41d33079b4406dd81f6007182a2e59681071b85069501ea8306e03f83bc3da92e58e81064d84941c770fc065c819f5065d94065dc0078888071b0036a1c81079cc2a1d4a01401e77079d880fa076dc2e9486011a50eda5480697258a81a5dc62a043d419ee001dad077801c38076cc1e35068ec196f20014c8481521760b05486a42c10b87528042e9d4a0100a5325041c69079d41c67079b4d063078e0007a9c21d48601141c65066e41c67075fa12a58a81078fc3c151d88681 (cond (Nat.blt j 32) 0x1375002ea0c6010ba84180418bd418320a04006fa01bf2074841e24003d81870064b0019509c1654b93b0595324ec14683be0dcb65805e811f80361d841178069a4395900dca75041d79065e42062f81ee3062fdf9818ab0bd077e06e41beb06af01dfd3a242407cf01dfc069e56b81d8a8818b0003e81db4078bfea594e411b700fa965041eec74c963a0615258ec11b8436071e801508501202a4019484c1f652109042e5d4a010a81aa5fd96c1073c432a5d201073b9d0e58ac1068a06fc00a81c2fc2a86faa5884241fa62109041a2585c962a05d5298ac1073a05d2e329d681002a81ee10ab75c963a041ce70bbfa96209042b41ce40ff531620b0419fe0ff001f6d6603bd1ae072dc032a44c1654a93b04372996011eb78ff0da25950424107c848801a3e7ac005421605407a9c1db70bf075e61f719681078416068daeb71968106b081eb6072cc1cbd077ec1cbb072981f8007807bb1d5364ec10062103045804c403b5d501a61c90b0553718a810680ed54080430740bf77c160073066da152986c1077e41e2607ad018ed07ae01900ba7dc6b04036e9cc154a760a0403b69d417c006eb01d3c07dda9d6e4ac1071d402a1d5810728c4ac1a41ebd133 0x12eb064f401d509c100d875404361506011460799c1aedf9854390553218e81dce985a0419b0010893cc1e635a70003721d813804b2309a018ff064bcabc1e6022d064c92e419334f043c2e1064e435d50601062e41841b4035d9501077ac8dc192e077b01903068066071a81dfa068d83c0036e18413f32f1000218c481060f963109047f818353390003b7214106707e800150c5c1076d41ebb066d018b5068069fa95439052bc1a5fa13987841ab24c300874330418f40648c889f9019284312b6064b818af5d9001f2b1631720875418044cc2a019672322a200dc75604197e54c963a047f81e75076f88a81b24079e8ec860b806ae2eb71d68107aa01b25a54c93b041ea10749c1f60076e01f3c07abc1ea206ca81e7f085410806e37296811c594193d0fc00372e96010a0842c2952e4ec1074819dc029504813a1076b03b6906012905cc8281a4dc73a05cc7242c11ab071b800dc7528043b06d418e70075214041936007541004ff4371d0601004310205d0f24ac15c7f47ac207bd41e2507c841c0ed01aab01fdc18eb078a4decbf07860c7242c1281da91f5063b01daaa84c93b0450c1db71aa0ad00da74204ec02881aa702e9f196c107ca41da1)))))) (cond (Nat.blt j 49) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1ed8f95b04087ca95a041eff1eb076f19801c6afa95209041be32e000ca878d48c282a1e400207ed81fb20a0a41fb40a0a000c1dfc065ecb801831b7d865a041f7b36a1f346c27107ee01fea07eac1fe707cd81fe30028252e00a76528051a50cc3901dac07de4bb450a1acae8b80af803e6154100f965505ec0d98afc1b770828702b366e66f0a1cc00769c1e6c07f841e75079d80071987901c3f07f901ded0018650a0c81eaffedc859041b340778fe61d8a41987f96b0403e61d4106a84197633e0a0a41e20f9873290418610d87318041e203839c5b81d3806ce49210fc1ff207fcc1ea80a0bc1b3d47e6194641078d5de58b41ff963907de01f7e22cf98520904be3e614424100ca853041a7d070d1d2a14681072c01fb7075f29f214a812af00607fb81c6d17c06598bcc2fc030d39047faa59641fea9629042ea5d2010b96528041c680be06584bb82e80007652207e61d4a41f986529041d7506bf85905e7e5d50e41f96541904b98ba01a6f22b13a0728c1f321341362002ea58c100ca96106a7f29a810ba97580403fb29c1fea976904053a962a041b3f0dca538041dfb001fb5077ac1ef107eb818eb07e07f603b6d960134021d91c1068c421d08601 0x436a14a0100c652104ae4accce81ee906ec81bac07baa9f718a811b23300020679cad41cee1b5067a41e3107afc6b800cad822b11b006ea4ac01afa1b72ac001ebd0a0f92e4283447e0a0c86c01de51b7001bad3b40e40a0dc1f3106be12a01d2c06e9c02dd04811ad07a9c283c1a54b7064bd28828324a347c001ae4077ec1ea2078b01f2e00b764004372d920106e0bc07fcd9808ac1ee5876c91b0580a1239077dc2822547653a0550dd86c11e40a0e07e4283a27f36836936a13406bfc1ae70a0dc6f0ab8286606e803b6d0201062aeeb61d68100b5402041e6d1b328212b07a8c1aa312c0028ad7a04fd301f3e1ffa5886412a800f9765041ba0edf965a0451b22003b6940107ea0900eba5604a002806b803ae06ded2946b828af07db81ffc068d41eb21ac001aa11fdfe96529041d94901d41f303ac06de5ab81e791acb5dc62a05d52a4ac10eb5218041f3200eba54042061a91fc28a907da01ff6068bc1eac1a602e9fa5ac114597b6be5ec11a3004886a41d7306f900321d54107f981fee2732c8079c0c073bc1e7f00dba710430789c1fbe2741fe2eba7d865a04988dd49f09801b697f12656499800a0c0283132fa4b953a049b4ea4036e14c12e8) (cond (Nat.blt j 36) 0x11c3017cc282107dc5cb8063a852a0436a14e010eda638041f2d00036a14c15f0101f6b984210905c9c36a10a010759807fd5ee060a97bc000764370401d90c810064327044a02926fed8769041f2a00db873043c8b4fd863962b07b618ca4106df1889ab57b03e81f3c00dc866056d1489adc02619541066e0eac28a30a2916a0dacda81f6a0669d4e0be15901ef60a3d8db8dc0dc4dce98f64ac1101e7e06299486e42c1079f8d883b6d4a01441ec192d079e006613702fe372064b0dd159dbe1595972a4a81068941ee207b8c1ff7067f55801ef036807be5fe1c8cdc0dc8dd4dd15dcdd95a0ddc04295d698480cf01921067cc1a233a33a43a5b84d93b041f333fd2f0ed9632904bfc3721ca0100b8640043c19d01a220a39d55671bd0688caec8848081ebd074bc1f61078f828b64e5062a92e828a0067d1bc8f9800a39cca019ff07af45079d0ce01a232e62bc2f7081d3b07bacaf41b272be0f32b93e31e42e30031600b817e341bbb1b40d752180402310a1801df00a0f401ed079c4287b335141e12a81bc1b019ff074ddb9c1e235604a833707bbe9f614a8107bbc00ad00c9652041f6e06fe019eb07ad41eb6067bc61ea079b8ccc5900214c941 0x1060a589829af075e4be29ed952810a743180559c029d0d01874c92b04293a738521a0559dcd4ce4cd98941c640218b246c136a32208d881a7c2f05ff3696230718801f936807184a818881be35fe4680a2dc99b23e59681365edfc87a05d7618a8106784007db01e760a490333d0a5067642a14c6011f406ba4aa57e428e03c1c3f0a1a8d90d8c1f7326c070f09b49bc03e0069d4d94d98ba436994e012c30fc32c76316e3655281076b46076b87201a74060a86dc9001c38edaf96b055ac90a5f4298cb018690054203041f60a8dc54a042e108201076a40210c841438521a041a6d0608c6c0c614828100ce0cdcbc01c300dc6538040543621b041b317fe862c90b047a8053d67e6646ef62e13c07df8021d89c153d063e018f95f63f500dc86405be16a57ac2933060a429d90e015f55e932b3ac0a4d57c8507b8028b06a66f936300c852505bdc1eba3b76f507cd8293673c3ae6bf0663b067407c9cadc1f2820cc98ea086810ba853804eac007af4e88e851d6a5484241061d1ce01f2d6bb670281f2307c9060ba3ef060f0182f07de91737a7b842a041d760a4c58ea10a813a80dca638057e29b255281001eb2a7b852a04292c3a40ba6218057d29b714a81)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x107fd4c463062eca34287b001bb200762100435d8860106ee89cbfb658a414350a9652805607fc029f007be829a8242836a8c863a0428331a6987f95b07e610ca41076d2eb21528143a00a84300418b10dca438042870a4c952a0400c5ed0d8b141bbd00862120430a4f004ea072dd7ad1467190f029e80ba821805f96a3254a81438652a050c41e29064941e28a84c92b041fbd7e70729c00bc0ae43a852a041fe80a4d43b690e0106ed21b254a8142c0648293714a81badc54a0428620bb7e1481de202e9f65ac1061ac29f1502820450a05b418fc072ac19f987dc54a06a3714a815bd0ed743804032189c174dc52a050d83aa08601201ba90d8621805ecea3b6da814aab6dc52a05efe9ed88681738652a05589bc29f714e81021b714a810a6e44d01f3107cc15f42adec402190981076c40009532504fce9ee54e810a5b828a6062b40070901feb13ef987429041d6d00cb85304186b07ca55d800054213041f2c321fed952904207f981c6c071d85b8b801c6b001fe76343ee00ca86704dd0c85500ba87404e1e14b242c137a0790d8b018c9d0900a75440400a3d2a1ae4ac1075f0bec5195b0773d215bc2961738621a040068c0da81b6eba8d95b041aa3 0x42e990a01064001f751828b20a4c4507a954dc007e9aa5bd52c10610b96428040074d819a47c2a350029350a9d8282e0a0bc077c0a4801fbb064adaa01fa20a4ac282207e9418be0b907f98014840c17af4aa179987510905ec00314c9410076516041958f10c5886a42c10dca628041841d206e9443060ed20a7c5eb41e3c0a798e9429fc0e20a4d02a1ce190a81074b5600287c722864c92b04d1e40d765280418d107db828b10638c2a69101832748652a041bd8881fb57a807ed8182b1b9065cc90ee84dc52a05a0029a700a864604032194c15cea0021d09c184dc62a042891e46f81a6a07574dc62a057ec1fae77007ebc19701b207dec3b610e01843b92b0400a6ecaa0296e2fd07b942ad7e11801ccffc1c42e42e800a0982a2607cc029be1029ba2a70a6d81b310a4941ee4073e99508424112006600ba54604282c0a2a81981a0050019509411048418270084325041e660789c1e674770a5d84e82a34073e5085942c1006106c81961073c01901ffa0a2941ce4a4dc62a05d0829737fe07991c001f7b2428257c046a7f643a952a0428e54828a14c01b334e3f27f40dc8438041e3e84c962a042a10860100283c77c0a0e86b41c10ea18a81201dbc) (cond (Nat.blt j 40) 0x41a150e58ac13f9077981bb90a28c28a40031d94a0107f2780af075c0371d0e013c9075e41f4190af96062a5dad7067c498818b50f7066b019311c28a10a7a14d1f0a7b3b2be56c14f5116982ab30d864380418ae062d83b2992010028c1af507c075c028a60a98e1ed88681063bc3e818b30649c19b40019e80a1e8197c86ca92a042ab006ce828f807bac02428ed0c862180403b2e101202a6c0a3a429bf473249a88fbe6190a410a1d428f60ca964807e590ca41011e803190941183b218e010a39403b2a1010a99428e20a6e003fb29412622360a1b832a58a01474001d6540aa802550541061d002548441066ec8b0187f00dc544043801d6906adc1d3e736067d8031d09c106281c87242c1103a1c8601002aae57907eb828660028731036194a010b056a06a063074dc286d0a8a81f7c062de1e9952814b800186d4b50a1841fb64b70a6a429766a1ee98a81843a62b04186f0a8982a73b8dc64a041941d3278007dfd00a2f04ec2935843952b041d3007384c952a040168061b8192f0650a88032a10a010a7e0edea2e552810aa841fa30a8982a281c2078b860a2ac1e6d0a2b4007df8321d0a0107df828ed07e8028360a8c9299ce994a811373be4ab 0x40150c4c1072cc1bba0a8b6e1b24ec13e2070a02a760a1e829390c28b30a9f82a7f0a4d1e8dda01b6c072ad4f9ddc28f10abc42965061e55a56e95ad1ca99764ec11ff001bb1072e9eb1cbc2f5aa9cac00a9f8026194c1072e1ea9cb42edaa1ca406ab1ee001ea80075433042aa00a5ac1ca206bb02a3906bb41ea877742a543b92b041e3307ef02a7a7791b00ae0a1981d6f0760a0942aa80859c28400a4c100a1c454e1479102a784260c282806bb0321d4e013f444b8920769d94d2fc1db806c993841b3b001ef4076e829360a4a829707794e336f42d077e81bed0a2dc28b801dcd191ddd2f41db6001ca2181ae80c2e594e010a9cc1ef14211a80a4cc1db706694296d0a49ddd92dd3c8dc8dc41bea077dc28b50a2d00770710d94bc29250828b37a707c942af80a4c800aaf428b372d0710658d1894fee3729a815600a9e02ae8001ff72ba07fe01ff60874318069d324ac1206881d7d0a9b56e10c429650a2b82aaa4fe43e53746f73a621a0421cc4201061f5d4b242c14a047d3e7370076ac000542170549c607fc0acc1fef00d8763040321d8c1075d8874c962a05d3254a81522067d84803f81af32674ac27c334001ab70c2a673333340769c28f7))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x17fa6402e9cc810638428f15ba0018371f30c00aadc196207ed06d000a2fdcea18a810acb42b21064e8bc81aa20a5a29f7152810a588034293e0a6f68ed94a81a73b92b0419ed0a4fe9f72da815b0b65c91b047a83280067bc1ee40a1b02b63064cc1967069ec68400a6a02af0a3b872a041a7d1a9728651a050a1946810abec29c842012240abbc292f064b81a76002801fd1e91063f028bc2be2029f70a3e448c6b9cd019330a5dc29a37e6069e46d840dcba38042932a3b862a0521e17ec5a600286c0abbdd2a18a8174a852a046f818a85a45a2a82c91b05f8818aa002e428680abadd2994a815720869860a5bdef8000c87420428610a7dc29b10a1f028fa076955aa0ee98a81a62c91b04006ca820abc1fa81d7e0028f67710a3de1d2a4ac1011c821484201063b81968071b029d0c201063845f1c8a9d2e4ac13220a59029700a480296656d0a58c8e41f634fc0a3c41800061dc218842010c621080478801d949012b4876b92b041bb24af7ad37b0a4fc296b4f900521020418e67ad4e8063bc1960fec852904282d865c91b0418b80ec864804030b5e7086320804318c8201072a81cab073f01b61075cffb718e41072c81bb863d0a4dc29630aaac1c29 0x106ae53b428c842010b32108053b8399db438c2967065bc1f6b0e50ad901a7006ec01bb107db028a1060f82c0e060f1ffd3b0706ec82af507ef01ea20a7f829f20a8e01861064d82b745a2653d41ee2072d4297f0a6801cb927b101f429aea3b852a042931852c91b042b0197802e8f24ac10abfc3b6e8e0106747b0ada000a5b81cf20a2fc2a760a38819740f30a3ec2be2b52c91b041e670788c2aa60f94ec00ba526060ee94a814eca52c91b041ec2a2c00ba625042974543a62b0589c0079f42b2e0acbc2b300acc41e61fed9659043c81b801d509810742108053b13b41967404ac032ea0c1102bba0a3c01df900ba832053860e994a814e25e2072001b7e0620a7a8a060b43088188a800a5a9f942a680a5ac4f44a4197b065cc18b506aec182e1e10aa8819a7065e82b7e0018344bffa95409061ce58ac10acc42b3c002b3f07ee01ded73b862a0400a6e579c1928060a3ea548641060d800ace029b50aaaccb02962edcfeab0418ac335077a02b3a002a330a3b829355c29bf2c29b3326078e7e618c64107cd4cb3e6188641f98421906e3215281b3c852a0418f02a8ee10a8154fcb3a042e9d0a015bf2e9da4101fe07a080a2842b24103062cd6e418bf) (cond (Nat.blt j 44) 0x42ae34d4541ee6438621a048fc2866011fc29a9006521104ebdfdc2f42a1946010a4e59c41df20aef018f12600afffa54842416720a6a43bc2be9582bbd0acb41a2106ed02a640ab9c7a9201ffc193f065a49f040a695006300c92140418a86b20aea3b72442410afac02760a6859955e430a09c2b3f0748c02dd51014e92e40ab882bb60adb03a40062915d42b6e32f6705fbe962109042b6a5f10fba87806ebfa5a81bafed6a07fa484241d65e92b06df595281b8d654a042dd0c60107ac8ab48b02833001854061e82ba00ade42b7a0ab0a4a02b640afb82b42f42bab0aee460aeb42afd067c470a8d02ab706e906eadf61928101db3d862a06cf254a8145d4018760add429240ae9c40a70ad802bea0a90aed43ee9ce010aea02af8e954329041b7e018c94d7a59486410acf0bf61f195281061d69f195281a8c654a06df195281074bc2b350fdc8780773fa5a810ae8480a093fa5486410ae890e084281da8e95b042becf6a0a81002b20073912ac29660ace82ba60ace0023606691b0b7430806dd324ac1001f7b63c0a1d81e330afdc1b210a3e7fb724641fedc929041b20070b41b210a7c3fa61da410a8b02a2d060d02f4197666705321080418c84201 0x10b0e42c3173a952a0429f80700b10030b0ac40a500186d104a04a82c36a7c854a042c29dc8e95b042880068b42bff06dac287706cac2c340a0e42c336b6a7c962a04000dca8504d17a0acc4e071981d64068a818f1876952b041b670afbc2bf00a2d02c280b0c0297e0b0d02bb7076f61f25928107b0afebb725464106d92ebf722810adc028700aab7727f96c1067d3f950ca410aa97727952c1d86e54b0430a0b81b676aba7c942a0400ac066c41c618a546c10018ed075f42b720aea0ced6a82bac66957b0aebc2ba3063942b7e001ff316d0afb02b24077b81c380a3f01c3907fd01fa00a4a418e6063a40321d44162900c76540520a707db3dc92a041b019a7066a419ab3818e10af802be10a5bda9c2b3c0afc819270c19fc0f20b0d5aa426cb8c1a803c29bf0affc70afcc1d76064dc0067ec1b81b56c82ba936a65aac2ba662d652910b05d0ba83080428a12eb738520a05d700214c0810ba730807b594864106f653910b069f594e816dc0afb81ccb9c1be10e442c12670da84380400a0d41b82dd4820107a852910b04c00914a8429ac0818b12e80a0c973400aec19d82b2b66f5a30ade8ced9f02b774f55fe3c28744712b0442dcc42012e2)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1ed962190490a8f419fb72a12410a28567fa610ca41e986219042a10c20107ee654309043f21ce011321bf96c13f001cec5065902c630b19029f20aefc2c750c1a7d07706eec1fc2928b3c862a042c2a0630b0b400ed06b501a42ca10b1e555974250f807fa41b81f7d16b069f81a7d2710b1071b82f2cf698a811ad011e82c620a3842bb1076f723659681242b42bb10a6e45a0a0065203042b6ebfa628107a882df5fa5968112bbafed7a06cf694a810b0b76ba59681076d42c700070b0e828b90aea41db5e65432904a942cca9829b1987e65b042f02b730acb82bfd0a89cdb5b85cb418ac0b4cae965a04acc1fbc0eca4380693218a810019320b0c42c320a782ddb24ac10b188b0a8b0025948c1069a59202bab0fdca780560b1b98882c6600a873005beba61cca41631dcfe98a04fdc1fb3079d01f6713f0afdc19ed0628bb7214a411e2b7c854a041f02c01a3e0029fa13a6194a413b3002a230b0b450a7e3b72a16410a0f003a61541e98742904ebc707b102abe0ad841a2c075a403401d884816e4201a3b0b0b41b790a3982c620afa42c610afb3b7219641a7c864a041a28068a42aba842950b0795084241a7c842a07723952c1002b3c1003729c81 0x41c390bea8c942a043c40067e54067d2ebf71a811390edd64e52b07f9484241002ce536406cb058818690adbc1fec00e9655041c7d067d0ae87b7d643a0419ee134133d64e92b044d00079fc2c7807e98583c952a042ce012706c9c1c790adaadf71928106f9590f24ac10adb8006b982cb80708c2b6d06ad42b67070ac2c20f250a810e3002dc4e02cbb06b901f01ab22b3070842aa6078aedf210e81b7c643a07b548424100dc867042b319354ac10a90ad800b73c92b0402e1cd8107ca01e210b2072f8297200dca810429b5502ca9066a99841e3a0b196eb21d28100a7640042c6741ddc2c690afe1de01e6667300a86560420b0f02c7e42a0a8b41abb0b1a82c726a0063b42c316ba140079b8197e0680afbc2c6fdc8e65b042bef0ba531804736c5ef0add17c443b30b43108055f261d8824163007ad02c6d0a8a00158bc2c370b1b01902a27750e9d8a8143b0ba430804c801ffe06ad419418ed015a261d8864162b0a6e42c330b1a029ba060068edb650e9d4a812fd0c4e42a702e2a4c852a042b6b005190d57002a62069e98762905a6266c2c2e00287e1f80b1dc2baf0738c29a707390287f0a6d01971604d04aacf258a81068d01a36b3d752a041a37) (cond (Nat.blt j 48) 0x41ef707ad56d01ffe0a3a41a730b0d42c7f0b0ec2cb00b48829bb7690b48400b3a83670ba7c95b05bfddcc00b3f4307dc5da8ab81a700b3dd7a0193d061842cab067e02cad0eed86e92b046ac007cbddfc197e069b89b01ea307ad02ca907a882ce90b2ac3b061aa76ed85e92b06d3614e81002ce80b1d01d3e06af979c1eae0b3e070a9fe15324ec1b7dc85a069f7216810b75408042d38548320a041f68079f81eb102152a4ac176c008541204362363c002cfc7e27bb0b39929c2ce376a0b2fc1e65748521a041ea5078dc1ba3b74c93b056d81ea86395ba060c80214c4819653109040067d419f6db5432906d0f24ac16a706fa41c421cc82010b73208041c6e00732120401d0c8c100753230550dccac10087534042d2007dbc1e640b97218041ef7075898c002dd9101b7c984a06df715281078a8296b00987270428a5067ac2d2d00edc550419e807ea42fc1eaa17b783e1ebadf721281b7dc83a042c61843c92b0440ab802dbb7194a4173f6b77a306bf56dc5e92b05ebd1b82cf37ab585c05881c26401bba16316503b71486412f96bb7144241404fc2978a84c52b06a13146c110db002108401821950b041b330a4d801c1af40b3981c314c90c2b75 0x107ce41eb9001fe00adc1d9c507b8c2d50820107bf81c74b5dc94a042a1d460107cd41fe202d5324ac1063076b17c02a600aa92d321ce812c2ba40b4b42d6f0b5c05a02afe0b3ac2d63763060f1dd040b4cc1eb900ba864041eab06d9c1b6506fdc28f64fa07be7a594ca4107bf1ddc00b4d018350b4ddec01d670086525045945881bf4067882b7b07307ce82861edc832904412f1ec0c2d34a75c83b042d2b06be41de90b1e81a321ed1ec01d91dd81af86a8068c800b3a42cbe7750fb7418040079e81eb2654a92b05906fb41ee70a3b029f306c0acd81b3d07582eb2196810b0ec2ca1669079d81ebe07cc828390087327040218c9c10b6bc19b8283edd520106107bc1518c8281068b9998182fed92109059f82cf4132e9d0e4124029d50011230b2bc00b4bc2cb2066aa9d764ac10ff0b4902d721bd768da6e92b04007b894980361d4810b0dc2c382ee0c1d700adde9db24ac16b807dd4186f5e70a3c81efd738002ae4ba7c92b041f6f06584354a721a0430b2983e0007dc42c610658028be06590007dbc1a200658c6d2d35d8e81d76e92b040501e63654c92b041e7ae965429041a3c06ed41eaf075d4db545e907bb82c6a242cf47f5770081eb6)))) (cond (Nat.blt j 57) (cond (Nat.blt j 53) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x10760b6f82e250b6a401d484c1733002d79077bc2ea18a016f80709c2bb13f76fb0b6ec1f32002baf7a600b9656042e54860106fadd0b6d0ce02c7500a9652042a320b2b42d2207cb82ae407cac1820102d20077a81ee30acac1f3a875962b05bd7b72a1a410af07cf82da26fb0b0067f48b41f2d1b607d802de607fdc0ba8c94b042d74142b3b079066e4207fd01fe74e713e07f89dc82dfa070d5bc41cac2c1ec2ca407fa81e819be0b3fc1f41a3917317106ef81f88bc00063210041fb20688661d8c6417fd06d8029350b3e08a02ca10b3f02cfa0a4c42d2d6ee0a8e1f982d7e001de1081fb0067fdff01f2406cfc89c2d7c0a4e42ca00b2c4293007cc82d2c0b2dc1f310a8dc2d7e0b5f5f94007fbdfa051b806adcfa01a36101f3107cc1db5ca42cb60b2c01aee063ac19b50a1e41fe67b407daad7261281849321a04007cd0ca54ec1aeb002a7317aedc86290540aec82c7a30292300b75460401d508411c2b726a6182ae50b4fc2841f300610b5d02ae6062067bc18700b5a82d360db81d2a486810620650018b7069a2614c424106a902dd4c601015a42c7b332102bbb001fa6e9863290429360018dbe81fb7062c58a4293407cfdde80071ded7219281 0x418f9ca6210905fcd50b6e018707602b52a2da5e92b061294868173a521a0428740aca9ab61ce98ac1001ffe0b8e41fe043700a63250400b3ced32a4e81062a01abd07dffaa484241d8ea96a0400a0a1db49b2d4f246c1182dfa068fd20b8c2d3194e81076f2d3718e8173b0c2e3007fd50b803298881002d7b0b5ac2da8062fc1dfc0b69400fa9658042a6f1b60a5d01c6600b753606d3694e810b881da41fb27660b8a82c300b3ac1f655b90b6a8006df42d21074b01aa90f5063b418ee0628018f1063c82de300432020418f207c902d310b292d9324ac100b9646042e50860100c942505373e0d2e82b740a76518057a08e82deb682d3600c6b6068bd7f80194c9410b89c2bbd07fb02bbf0a5fd5cc28a40afc81c6b0ea0b48080b699ca41e66874952b041f6c1bd00a86510654f24ac1237521910b041c310b4e818781eb2390b8cc18ae0ba63180418a4863c91b0400b68c28230b3d02687a02cb323306f8c0062841b210b6a019ee0b4f02d3e1ef0779761b94ac123112546f1ef00f07f801a2f639321a04182b06db81c60073bc8d82da50bf063dc2de307ce82cf50a8fc2ba9064e08bc30b5fc1fa62fc0a2b42da10b4e42d3b0a9981de20b6b02cf0) (cond (Nat.blt j 52) 0x470ba942ea60ba9c03aa5941ea621090430b4942da8964a62b041faa012f09b11f6a5b952c1021f258a810b9cc2a250b9c42aab0aba4006c8fb72a56410ba881d384a006b082eef3b3072ecbc42da124a002ca40ca8728042eaf08b8018b533f0a38c5c000a1902822b7ca62a041fe34240fb7218042e7374ca62a06dffa5a81076d1484bcc1c76077d42cabdcae95b06df2952810b5e01cb24ae0bac42ea4002c350ef384060ac1b3a7332b80b8e8283d0b9d8329952010b9dc02994941474002ab807ec42a1cc0ad41fb00a6f4283aa8e965a042e74dcea87a051c5ef1d7298a81001c610a2981ca707eb5ba02de50ad802ab40aaf86e401d4c481317510a042e6f13a651a90b07a59442410ca6538042831002e7b0b1c42db8075b81aeb0b6f01fa60a2801b2d0b388efc2d6d0b19c2dbf0b6f401380b5ced31d8e810b7e02d22065a8192e063802e23009631504187d131b84c93b0429a90096103041a6c721074fca982d652a20b8cc1fe90a6bc2aaf00dca800419a70b6982ab40b6f530b088f06b941fea342c6b0fdca88042d2f0b6c4dd44a42d65142de400b87540429ae0b85408042d23547320a041fe90028750a5d41f7c0b78c1e32b7dca5a042d7c 0x61f250a81b7c943a042ee60bb881e25002d670b7a81fed0baf659294ac1103002df2102ee706ee41d665ecea52109055d3727a96c10acc000650bb9a1ea54a8106084bf8182406cb4ca53a0400bbcc2ce90b8c428100b8c0292c0b8800372a581077941b620a19e1e994a810b8881972146a82eaa0a0a402e1d181064dc19a80b7842e2f0b8dc2cc2e392f9079fc193e0a3e4ade129886811ecda6e52b0400b5c82dbf3ee87a964a043073d4a842f29da9e54b042eba077d41dfb002d360b6e41bbc201ea80b8ccbcc1df287a643a041bb60aea028fe061fc1e2283a621a0418f9003bc28a022506bbde943c018ba070bc39429a60a69c1d21075e01b82e6b06de150e18ac1060b832a1520107bb02bbb0b8d5e182ee50b2ec2e2300dca82041db706cd02df507fbc2e7c06dd81ae10b9f42eba0bac42df10b6d8f951e03076b42eb30bc841ced3230b4c02db307a881bb6b7da64a04043587a962a04d5f90056ac0b9d02af30b8af994842414bf0f00b6b8306de42cee0b7f81fea0baa9ac9daaa5f996c17676a9002daf063e9da0bb41fe80a7d42872682ead6d2ad0cd2002e7406ae50c42e750bac82dae282eaa76706384025949c1063e10b828ee0ba841de4)) (cond (Nat.blt j 55) (cond (Nat.blt j 54) 0x42d270b6a02ec1933653a92b04193b06eec1831006b6df2996810a1fdfd81bbe060bcdc819391e8001efd0bbbc1eff06cbc1ff30a08c28691ef1b10a08419201b0073a828760baf02de61e716d3713a3dcafe9b0400bca43d82b780bbb41b2d06ec87b428210f71ae0bc9b73aa5e8106fec3d01c320bae40eda9529041cf80bc9418a70bba81efa06ca8287107ff87a83d06ac2f230f506fe42eb7070c000a4d81abaea9652907b728ca410b3ec2ee70bc82dd328ec1066b019a50b5ec28700649aa594ca41064b81bae060900060f1ed81f3b43b06cbd29dbf84894d4b8c2f28b7ca86a0428ec06f982aa20a9fc1e6e075adf3c2d600b49020bbfc1bf14189019e65ad07d98007f0bc80183c00a542504183e082ee807d9019e706985c3380a6002db3061c8610294cdd4e01e371ee0bbcadf290e811f72b952c10b5e0b8400a3b7ca53a042df90bbc01d33282f324fa003e8cc88a0280287c74ca52a051f801f007fe41fc7c81f88c8cc01e2f078c192a54a811e6b7ca64a048bc0372994123100b0ba9c2ebc0b7d420bbc41b73072424076a4f0bd80cb01d2c07a0b7c81ec006f897d41da20f320019084c12b64e72ea06c00a9645042eeba942109040250c941 0x10bbe4cac19392e1102f7706fe42f790a6b81daf0a2d42c68065d994aa42c1e965209041a8293c002e7a0710bdc42ee5064b01974065cc2c65001a39068f42f2f0043214045b42870b4ca73a042bbc0b7bc0259084116f5c79147a00b9cc3ee1d2010b6c01cec0a3c470a6801b24071841b01b42ef00bccc3faa62010bdac2ef0067e02ebf875ca3b0419f00bbc82de606d181fb00b98654e886c1d65ea2b07fa88424100c51907dc42f690bdac297e28296b062b82eeb0a6802aa00a29c2eee242de2b8fed6a0420a4bc1dc6fc9a44e800ca621805b00a6521058edca529041fa71360b8e028d4ea486812643aab8fdc6a04ea190121e10a4a1601ef1ed1cc6a42c1075dc2c30001be00bcf82bb70b7f02f220a0982eaf280d98743905807cdc02a5d9410c00a1ac6a828a7077f46ac2ba20a380296d006b460a28c296e0bce42bb20b7dc2b610bbf42dd9060107d802820659320a061daa4ac10828a20a28d03800bcc85dc48c2df006f9c1d2a0a4dc1b7306c981b2a00032a1c810ca8718041f340a0c8287f075f87f4c281bb42140aad2196a4ac10aac4287f073c02ee20b7b031730a9f0193e1a8e9654390418330b4a01bbd001ef93a70a1e866be0a3d83) (cond (Nat.blt j 56) 0x1066dc01d8c4810b29c00a6dc29f036d72a128107dd82c80067fc29ea07e0abf42f350bed429e8064b418f80a6ac1a7d077fc18c1e760740a6d40071f828eb0b9ac1a7c1ad1819fe0abf029e70a6a828fc077f82801fb427d062e428ff0bda49d82925eda7529048d82f3a075c028fc0bd882e6c110a42a3fa58ca41d8e965a049b87d418b2066f01bbb26b3f5007c0da019bb0b68418b11f402ea724ac10b5e82ea5960100a96330431fa0a6a6d5328ec10a2c029c01fc1ec1eb66b0a29c1df4101f7a07107ec0bcc20be9450a6a41b790a6a8007dc41c7a0a3cc28f20a3d028fa4f0541620b043072c018a9642f371c00ac9c2b25ea963290570be87fa98ca41068b41f6d0a3bc1cad0a3b828f00bcd028f61018a61e9a6541090498763a996810019ad06eb361ba8ac100a9213055013a8f9cef400a6a860adbc2e330ba802f21070fc1c606300bd801f820bdf02ea2071b81e41e2e0bde42f6d0bdc01a260bde02f723e6067fc1d740b7d4ec819a0639001bfd0fc0bdf41ac1e330b7d0197f102da06380c29620aa1c7c89f0fcadf194e813e43b0075c805049551161230bdbcf8cebc1d71002fe74ab3e90b9e448448801499c1c6326b070ec1c3c0b6e02f3b 0x499c2b3e23e0a3e429a006fd42dfd0b5b01bea2ac0029623ef0a5fc29f30a3fc2923002ef252b0a9c02ee50a4aa16a48681007c12c02f2907fc858829ea0f70b6d402594841077c940e09c2dfd0bd946d02ee21640bd901efaa97c96b041c760bbe402a614810bcd82f81ffb3b60bfec2f32066a885260e1896e401d08581009543305bb02cf3edc9439042ce1078a040bac0292d302c380ad9545cc82810a5d82922859321a0400a7ec1cb106ad07a029370b40a5d028fd002ef00e0fc2eef0b7a82f3d066b801d084c10bcfc2f6720215086011820bad01ae51aa0a4dc0064b82f6b0668418620a49edf6996810c1a78066c04b02a2306190183c2b50788001d4c4010b2e0027d0b7062c01c78063a90fc2a2142c12a271002ea50a4882eaf0bd9c192a002b3985a974a04296a0a890000edca507b729da410655340be994a82c250ba8028bb6bb0a2d828fe067cc28be0bdec2e3e0643c2ee30b6f82e210a588e542dae5881c18740bbac2eaa0bdd8ca820bef42f31065a41978064942f62006b7aa5882410628c89a1d658ec10bcfc1937754921b07aa5d8a417e30035c2f2b0bedc00a6e81baa1400658419700bce818fd101ba9060d0182c06eb6a58c4241))) (cond (Nat.blt j 61) (cond (Nat.blt j 59) (cond (Nat.blt j 58) 0x1070d800bd9c2e620a7982c02b018e00a9a5f070e41f3b963a20b041ca1edca20906ddb28ac1004982baa0b60da965806ea7086c1682f610b8f029e00bec85702602a633b31290b7cc2e7f0030b9f82df23b2e9875290419a10bef800a5e04982fbd0668004419250a8eed53086c1070b99b060bc802f330a5d82f261a80bea02fbb854a91b042f7b84a963a04197f065f081f807cb82efaeda762904e80c0bec29cf086c1002fbb0bef82fbf0bf842a3f0bfa440bed8029d50810bfa82fb006bb82da50be901ca3275078a02eeea5c863a042fe8379001976547631a041e250bbf02e9502010bd941aea0bddbb61d8a410cde018f307c94dde97258e81002f370bf901f23070d551cc4281002ef40bbf04741920b044067863920b042ef50bbd02f220becc2faf002a290a9889941eea2660a6b4006fdc2af506fec0070c7a61d0e411c2977242971edca9290430a08002a1d4810beb42ee50a8b4a0a5b89909bc2b662660a48429a806ff42e250b5d01bf22b4002efbda8743904296a0bdc02eed0bd8fb6a4ca410a5acd0a3f920a4c400075413041e10f4192000296f0a5a42c6475a921a0420b6c02a3007ff42965002ebd0c1ff70be942a2508296623c 0x10b68400e2bc2f6d072cc3820edc92190428ad004f01a6f7a80e1e10841e390e1c42eee0ab9038ad0ab01e062c41c61075f838370ba984804382c0e1bc38320e0b438b30bce1765a009720305a0b87208044069ac2ff3069965a21b04032884c1002ffa34025d8dc10c2ff60e28848baa594e4106eac2a710050c2aa80aaf8b882a290b0942bfd0b08c38281201a31bd1360a39a125486811391371c2ced002a7a4760610a89c60600afec2cec0e09a54e882c11a006fd0000b54310438343e80b9bd9a9cc6482c117dedc9529042d6d0a2fc2825a9531090400be9438303e40e1945dc2fa00e1dc2feb0abdc2d6b069e41fe5875ca2b06596882c15c00b965180418745ea0e0f02efd0b2ec2f360bead2bc29717710bc8c03724941dc9210907727a8ac10a6c43dc29710e0b8025880c1edc2109042eef006420305100a9866041874061d41f7406aec2e3d00ca8650438a01829f4142a6f071072cc1c63071e820bfc02feb0befc386b0eb0bde438243b80b00019b20b27818750b31200e1a84901d36963a21b042f7785c963a04ed41ab0064c000bcd029bd063f829b71c4001fb807c516320a04297b001f2a0a6c02a690a6cc3864ea964390438c2e590601) (cond (Nat.blt j 60) 0x10f63330028620f50a9e42c2aa65c93b0505d4c28106e842b2ccba6329061298c68100196a0aca4cb43c02c250a3d01d4c420107b9194e486c1a63c21b0438670e193b6994a41001ee80baa01aa33f81938800e1bc38720e3fc38730e1d42f75dc9e52b041d02af20759838aa0e1d42e39865920b04382b0e1f4382d1c2ff1141db0078e42ab4101ebd07aec2fa10e1dcca3b6194a414bd07b902ea4069fcfd0032549014bd001fba0c1fab001aed067f82a7a0ba842a680a28000a4902aae07df42c610b4b01eac0660018c387642a0bac438ab0a0ac1e330ec06a942923065a7c953a041f7b001a23123441eb20e3d46a4386501208383f1224028bc102a290bdec00a8a50382e88f42af1dcaec9b040372a5410aacbb24842410bd982a3f0097213041d6a072f019c2c3a0b0ec387b0b0e03e4700dca87043828b7da86a04383e0b0c06842aed1f407fdc383b0aaec1a700a6e02af107ad53a1c6a482811a584ca71a042f2d0fdc848045b06a818620a9e85b438693fd3a7101eeb0b6900082ef32e80b99d1b838602fd0e1f51d81b7c0bdb40078945f02ae81ef0afa01a6b0e0d81eb04e31a1061d828703ef0aff0ec8ca0a8c4e0fec38a9317620a041ee8 0x4010197e0a5fc1ff40a5ec20aaf828f80a8dc392c0e0e40422066dc1a3a07792106482c107aa419bc0e39038e1002d280bfb15fc38ba0094321055f039280aae802550d4107fbc297606207a9bb594ca4106f8838e0ba8ed6b055d95d000e0a9bd890e3ac28370b8c82e211c20e1bcc0e5fc28300a3c01fec0aad829737c00c1f2e0bbb81ae9009542504cc49b0998abc392e001be11ea0c2fe45770a8c4adc283354a921a04392c12a0029720a9d41fe70ad80296e0e4ac8ac2b3c076e08a41a2e22a0028220669801cc4081068b02a2b3f40a8a42aaf006de61d0c64107f8839760caa039272380bb984cd94a482c12230ab07bf839230e3dc38fa0e48838fc074bd4f000e4dcb90382a742a84c400aa8038280e09c2be91b60bc88183e0aa981a039360a0a419c38a6007540204906b95ff8386d0e39c392bb76dc2b042faf0af0b2651920b061d6486c1865921b041ff5437510a0438ac0e09c2e10c2010e2a038210ea46c10e28c386b0bfd800e1bd40bfd4386a2ba26a00a984204390383d0839220a4881cfe1e507bb800be9829530a600dca91041d770a8073f03837404907ce12a54e8110246128007fb41fb20a4e594e482c10c006fec1ce50a3e82b2f)) (cond (Nat.blt j 63) (cond (Nat.blt j 62) 0x41d6c001dc2fa31039f00a5e439a20e6c42ae50e4f82a72078f81e2c0adec1e6d0a9c01c640e2075bc1d2c0b7630804392a863a20b041ea107cdc4dc1f6c0e6a800e09048c2c44904983ba1d2482c1126078a01dbb076883b82eab078f439390e4e8021d51810bb9c2f700ba74080419592a6225edc94290470a1e82e7506a181e3f1700a6e81c3d0a0bc29b60ada82f320838b20bdedb002f272610a9c82af843d0fb7408041a7400fb87406dffb5a81077f01e3926f07b88f98edc396f0bfa02b3616d2290038255b80a9c828a80a1d03cc396e6838ad27c16c07eb401fc0670a0a01fe3110c6482c107d90a8c1b2600652010439630a2d828a60b8f001c6ac2afb181f690bca42881b24852920b049e9784db01f3500c8524043968dc8ea5b0438680a9c0ba3a950ca4152a2720e3d02dee0e3c401715210ea0bda83939075b8393b57b0038a30bdb021700e90e4ec39380e59c393a0e5a15e81d6d001f620bc881ec1afd00c5213053e01f2ea64c52b069f2592810a0d82fe4078fc38eba86c52b042de75a27fc46c06c93b7190a41a7c643a04007ca42fba009420305488032509015350038f40a1802e3b0bedd01ea082a350be0a6802ff05a30a1cc2a3d 0x6cf294a8100da984049c439bb07ef41866952a10b041af2fea5209041c66edca109042b26d86ea5b0618b286c16270019b60e5f82dfd0bac845ea3fb0ac8d4fd8e091460b488dd471fb5f626b0e6d4807a848e198cb00397b0a6ac2dd882014af079ea9950ca415e76350babd50d842c10abfcdc57c8500ca966042cfdb3ca62a047d499439affea6209041e7a23163c1000e6ca14aa42c1b3d852a059ec8814d019356262a50038340e6d41e710e5c401b700c9624040325c90100c98260420add01de306f901f230fc0f10e0c039ff0e6c42af40e5b41d3b079b4393a071cc01320aed82f663c2fa00aa8001950cc1cb65439041e6a654943b041d3a2760aed42aa3071b01bfe071bce802aeb009764004026191c11038301b426a0aacc2b290a1981a2f0ae941dfa06e17b075cc9b031d906010e2942ef40e6882d240ac9c2aeb0be941bf50b4881bf6075f42aec0abb420bcdc68098829a40abd42aef002fa90e1901a210b3b81a270abd01a230659818e00039f60a5fc1c630e6a039b70e6a41ca3074e8297426900b8656042af20e1a42aec42c0abac297c0e18c383d0e1e4398386c0b3d3b2a4ca410feca88041d27d7ec96a06d75d928142f0adf41d70) (cond (Nat.blt j 64) 0x42e1cc2010e8a41bb1181ef90e7e01bb00e0ada8039ba1310b9f90dc84281437520a06cf69ca81a72c91b058c199c00e4b02ba236f7ee73b6e11c50e9dc39f9eda9519048620298a544281620294af69b952c12d6a40e954309041f3e0a7cd98569dccc00839f3071fc1f3d25981cc8000dc955057dd7e4025944c1642951b057e0282983a642a057e148ae9b252c1a62c51b042e9882010039bf0e2e42b363ba0e5ec1b7206dcd5a400c38203f20e2945ac69c1ff3070cc1fed06ed01fa60e68dccc28e157f0a388014840010e48828225610f9063c839a5008d861a50c19f40e6f02e3b56a543620b050e0383667507b8400b0881eb807ae439b80e5d8307e89cbd6a16c059c32a1c20107fb80070b4594fb02ff70e0cc292d07af85dc1bac67107fc41f7c3d99589080aee4b9ca00387e009210404fa94c5380025885c16a90a7c42ff42bd0e0c18954e41af60acf0292a07aee1ce546c19854319042a2617266c0bcac1f77ed95219041f7807de959562ee541eb027b72a4641862a91b055b18e03061c98f594aa46c10aec0dd40a86d95b06196a46c15aa06bec1ff163e0acc4af429b4fe951090400e790032a5581eda962907aa588641a965219041eb2 (cond (Nat.blt j 65) 0x100edcb70661f25ac1000009f0402e5d94100c9765040372e4810a6b5ba83fb6ce010e3d42d770e3d83a720eaf83a370e1840372cc810e3e02be70e3e438fa0e2ac38fb0bfbc2ec2860074c5bb1bb429a506ee424c842016ee07ca14d01e3a5bc0a0f02e42f3c0afac1b8392c0e4fd5456d402588541071fd6f6cf1d8a8106ef46d82f6b0e7954cc2f6c07cb402a1d5415ac07ca0d07c983a260c1f2e0e8b439ac26e083a620a20a30e8fc1be60e6cc1bfa0040773f30796b43ed0b0a000e591afc1826edca659042b850e8ff72a486410743bf0a3d8287607cd83aad2e772be95421904f998b61f2952810e8e00962a51b041e81f2c07bedca51904bb03a360a3ac283807bfea6219041ce207ddc7ea6b04dcda983a2807b072ac3a3307d0ae8818bf07f07e6a501e0e6cc1d83a330e69c1f226b507f801fc007f8c0188410176f2ff5bb232782c3b0a0fc1efa0839fa0e3d01bad3f5001ef70e7dc7cc3a33edca219046ac00e98cdc839a13f03a00e3f82c7c0e68029360729039740b69990b0fc1ef507bd82d630e7d439b30e5c01efb1650c1fbf76c6265e506b9c6d8cb0690283307d945983930076944d54e48428113a001c6aeda92190428660e6842c65 0x100000003c1000001f0400000bc1000003f04000017c1000006f0400001fc1000008f0400002bc10098763040261d9410edb9680403b72d41)))))))

theorem ok : empty (outer blk 66 700 67 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 66 700 67 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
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

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,true)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10630dcba88041932e9d82410620ba751804098721090401cc840100732120661cc424173b962a043b6dce0106400b86340402e1cd0183b962a04036e1841db87609061ee596810a83218040361d8410fedb880421d50e0100a863406a2e58e81062fedca0907fb5d824100a8761043b6ea201badc65a0429b6e9d82410ba543805a27190c824106f0b96438041c32a5902410ba753805cea58a81ca75409043729ce0101d7719281a5dc64a043b5d4a0169b0da975805cfeda909054ea58a810eda5380400dcb838043b6e0e01cb87609041d018dc00c9643042e590a01a642109061729928106906dca95409072a5d824123fb7182414c0372e8014d1da8540904e0feda880419bb6a5824122df6a568119415601185dc64a0520ed85280530b87528065d4842410ba9758043725d60100ba96307f25d824185a964a07b7f262810ba8528043fb6ea01badc98a0404f19084241b7dc65a054dd90a810b75438042e1d4e0198754090400a85418042e150601a8b965a0402e1d501b8ca65a06e371968140032ea1010ba8728061ea59681edca60907b7190241c952109072ea582410dca98806a57192c10ba9528040985410907255042410b8542806e3725681 0x616e5928112e0ba842804372e16011380fe0edba580429a96e58e810a20a532180589853209044ec2a14c6010ed8538044e04be5d4c424112c12a004ee16a58e810bf0853218042fc3bc3843c03ac0a6521090719484241985210904014c8401005321204019484410dc852806614c4241c962109041f801d484410075315041883a43a83acf0da96280438860ee0e10e30be0ba5428042c41bc2c01b2a1ee5ac10a75438042a1d4e01124001842943ec3fb662010a01340fbed9540904d12112b382ea1ce013e61cc8241c953109042dcc8601b7d953a04000a98660402ea58410ec00ba8650402e995810ee0a31c2f5507900dcb70041d04a02e1d46010f50b7541806df299681b7dc95a043f43fc48448c2d80204802dbf2a582411841250d85428043d803619501541bc1b41d41c428800ba5c2efb7f2a28100906d0690f20b75000700f51c1b02b6e36996810fb0ec003d01d429d90e01075c9641090401950441141d03d01ac037299c10fedb7804196e1f69ac10bc0032a58a01edca90904a08754180429d506010e7729ee596810dca878043b6e1e010edba78043802c82e150e010afca854090400b60087536042a1d4601087321806ea1d8241) (cond (Nat.blt j 3) 0x11e11a91aae64210905d241d02cde073cb8530905b07906ab5ca64a06d77252810791c7bc1b86b47cc1ee16a50a81ca93209076a7992c1b5da93a0400a55c1c030721be1e4da8760905f1271a71a11b31a81e91761ed1a30261d442411c80eb0eac953209047982e54c6011e90b817e1ad0ba9538040443fb6d6010f51391af0b61351b01261d482410620b75218041886c419000671b31b90690fd0c5d0600cba91046983d46a01a8013f1ad1601afed96409048b5d963a0400dc642806d771928116f00b543404029951410b53218041c0b0dc8538045e83805b86e0012e1b716d382bc2c05ec2e44dc2c42ea5d2011781689742109046841809129644edb0bb0ed8638043b61d60112587dc64a044a82e1d0a010ed7538045825d4c824106206c85b963a0400fd28394b1a50640e70b8521804e16aca85209041902c400ba96380436a58e0113248032591c1125173c942109042c4f0e70e8cba94090489875309045fc1d4c86010eda87807194c824162a37196810ba85380400ba87580421d48601ca8760905d6a50a810dca858043e95167580162064302c4d0ae381945985a4198000c65450449c37190601006421105b3c3b6a16010a8543806a3719281 0x1d98760904025d80c100c760307b71d8241edc860907b725824100cb60704372612010dc985804f28600ba984048fc9a83f88e44a403b6e90123d1235e96e5928122a7c7c8295086011f00790fc002ea18e010f400a8603061daa42c13c01bd0a30ea23e1a50eb13a0ed12400a765404688029d80c11a4308d402a581410ec854a90b0468c9849c088110a01380a100032e8041876ca0b061dae82c10dc875804372e1e010e0b85ca0b043805f03e6153282c10aa001941d908601c964209046f402e59101a643209046e82e5086010a20e6483c841ab22c1730754218046c954209045cc98001ac75b964a04372dd6014041a91ff1a522022c17023a98542090401508401067007a86a8e1b92333c7a420a51f6147e03887e87c43b000d87538042880361d8c11a8007c87c46e325d082411f21b80a9743804b0e80854318043cd0dd88681002a039c3801c829dd6e58e810085434041ec2f41b83b6dd6010ba0bb1b71f10ab0ad206f85fadf7192812260ae0b74218046ee61d0824185a974a042e1d0e0197432090406c3c0eed9420907250c8241b5d943a040654210906610842410b8506c403725981504a05b07883a5a00dcb52043d00372e001166)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x402194181009f820b20740a017207d072001b45909f0bc84c81acc98ae8aa03b9220037261010b30c1c07944853960b0400792f63018001e216d1e80fe17816bb5dc93a045e44c7b24c82413c000ca98207b261da41987ca6b0403261cc1332a5d0241edc87690725d502410a9753804af0188af86dc6c05886d94ea582810f22e11402e2dba8769041982a1d0e01005e4900ca9800403261d41c987309072614824122c2300ba9858043eea16012aebfb668118500037260010fec988046efb65d0241b5d973a04500874360439c89ee3725e81c97320904087a964a076a1d0241874a60b049f3fb29824127c0eca988043c83c00987dc6b04c1ae2ae1849849048048c3fc8f08f40fedc76907fb721a41fedc409041dcc532760b045d85bc484354c860112b16d53b960a054f7242810edb858045a40325804126bb87dc6b042cb261d0241874ca0b049ec8a04d4ac72a1d024113816c2301b222f1b622e0fe0ff002e5d4e010dc753804021d4d0117a754960b05d53282c1754c60b047a002a1d8c11741ff23f2222a8ba7dc6b048a08a88ac412122522606a2270690ff122ba9dc4b05cea50a81008d48a9d6a592810f41a5edfca7a040008760307261d8241 0x12350a5b85dc4b069ee14e81edafc9b04bc88e0e8ea17712c123a00b98ca8e80a9c0372e8813a008190f00a0662e597292c166e3658e812a80a02a6327640a060ca502c12a3876a94b0402a500c122b4089cebf2a5952410113ca894c9902c145ded965490400b9c98754904ba0d00037260810a0277261d6592c11e72c9ec9e49e03721ce01875a64b061d6a52c1875ca4b04029900c11fdedca409047e0e80c8000b7540804c9d5028127d2721b4b7d963a049c86f7657992c12fae64320904000654030661950241c965409072d950241987640904025900410b96518042e594a010b965380402e595010b954380418d0c9d82c10b97438049009874706610c8241028ee58281482e8c86010ba983804caa58281329012009875504acc780cd09ec7848c0cca994c82411e2d653209047e09de61f196c1987d65b049e180dc983804ca069c780800c960304426c22d00dcb72048f08b48ec5cc8c88c48bc8b8cdcc8002a580c11743372f033b00bc4cc8c9c9d0a904983e89d402e1cc811202b027087a963a04ce0ae08e8ba88f8c907c4bd8083b960a060ca582c10b832180402a7007540305505d82c120031500c1954c40b043715060100dc9540400ad0ac) (cond (Nat.blt j 7) 0x431a942600c9755045bc017c2a63ea3f6010cc032a588142e0f802e1f29ac14204263fe36a1f33e43af1f500bb09dcbc8a889d44b09c4a908c04b49c00250c9410b9641804eb3b59042411f123920dac53e608a948f83c88f10a10b0034f9869c5a2d769ce8117b69d82410bd0be13d008f2a1f592c10bb528740a042ec4e8087a943a061ce982c1a87d93b04ff8ef1088423223400407b0fa0e41ac1be188f0cc0dd0fa8bc41b0fac1b4a949fcaf89a47209da87649041c4ee81cbb6a502410a02313ff22f03261d924112c06c33c0069c727a2b92b2537640a0614e502c12af876ca4b04e2ad24580f8cfe4627d267ca87649041a4bfbf2a5024100ab41acccc01d94c010a63341e50641a1db712c1184ec00b12702712aa06a06d0ec0b623c74ea890680a4fc9654905f3b9fedca4904fc41909a9910b901d4c9d942814e597102c13c4d8032d4c6873940b042d8600c9401049acc944cd53b626e0003190041131201b8ca4f2bf39ce150281a7b963a05ced502811a532000cb85704ec32d4c82412670edb53804d22936236314633b3e436423d0ad3098c0008754305d875dc4b07f2590241964ca0b04e98cd83b61ce013be87b963a04ac0cf4bd429cc8601 0x4999328c85932268600c9645072590ca4126a0e83b22694750ef3221fc3753e63733e84213232212234280eda738069d7712c10108c889088337200a8754047acbd4cc88951991848b91a0ce91a8cf001fb36e3fc1fc4231ea768540a04c9d19cca404641b13372e9150832a58824106a3fe53b962a043b6e06013fb0ba14b88047c06a3f306c2360be0dcb818054cae82c13f981b540a04372d4e0123d2a500bd4cd0cb4afc9bcba8cb09c478ccac79494612fb3c643b0d1dc194fb82e48c8fd84ac8f09da1f29928100fd4ddcfd0fcc9c14edd0281089cc9d04a0afd0a801e42e23792e10032a58e012ea32d00dca9504be0bf8bd82e04902c49bc6b4017c1f1fc987690726190241c985309072a14c2410ff0da9858049a42c882f83e8a87dc6b042a190e012ecba8dc6b0402a13b942f26f00dcb820471651e71731740f91a73a40fa4621a0a97c64b0661f192c1975c64b042ea5ce0116c1b442532d1a92fe2a92fd538740a045e05c85dc5cc00b91e91381ea42932f0f61f02e3ed9320904edc03658c010fed63804e2f32a52be30a1c31ff27d42ab87d96b050ac03b94200e10b8540804ca1502810be43f12526fb8d953a0403fa3b63b53b443726f26d))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x178e88f95f3b108eb53ccaac2f46f48d039d29c30e20e300eb86f034b9169fedc649045bc2fced404a52630723250732740764bd00ff4ff93a583ff1e00ba98480528cea06ecba52881c037210e0107000cb847072d0c82411d2e0bf09bc02dd0d8100b8736047b07ac24ff0ed4760aa2ba2fe1b30108022fd2fe1b23694b402a1f192c136b42236a006fc1b079ee3710e811e700014c80c10053205040148404134a3ef4ba00a97610402e9d9411d1cdb2b94721a61a7153d03853d421d4c60147432ca75c64b054c6582c11b526e4a80119c62ab75ca64a048dc98c046e1304ee46500032a58011ffb729a41004fc01d94d010086532043cc2a614e01005cc0190804100643010661d882419876309041d8c8601986320907258c8241cb632090402e58d013353360edb638042e4c8601382bd1b50e80259514165b964a04019505c100654270401950c01f6432090459fb73d92c116709146b239107f10b8e88e80000954030469c8907e80175432c60b045b2eb710e81169010fc7209c43bc025900c1964c40b052a4edc9b91e83d07ccc9c884de8facde0fb5098ca08988a10b4720016f00c9605048c88cc4c8ca5502810b73fd0a91361370e00641ef4601f0 0x14bd42557d4bfa85c64b054e12ec2e803fc240edc6549054e0032594c1261264532c60b048c13bc98bd94c82414b626aedcf65b06e3714e812690044fa0e21f687b964a0439519d2c8fe92c15c92cd2d085600da853804000965410402590141964c60b06593242c11b50e91bc2bb3f30c23f42251ff24688a06a4e506b13d0691bd53e3f6008d0fd14f4fd404ab4ec1ab4e81b74e3007320504020c814117e1f8007e145200e8069372561d650ec10ae3ec0af0b00771e3541e47fc5f46ef2594424117d56d1e03e61b538fb092b4965dc4b06a3658e814bc328640a06a1b712c10a865180726195241865dc4b054b4ecc0493177a8dc63a04c5d942814b40b97318046c80261cdc1003e08a403b6a10147e1a21e317017f1712a600021d95c14b12fa0653bb3fa3f3542e5902014ed0b558cfe1da50ec107b07d0b96318041f8cc8eb4fbc280cd0a98fb8e353f87d462a1114e85a92c45898c7282c11a8b7dc63a050b40367fca964904600032500c1631c40b0468ee3718e811ff02a5b712c1b7da93a050905f84e04f10d4df400633ea1f706446d3b617d13700ec528d3dd1f84c3260c82410a87308040261cd41001981a01a41acc84df0ef8c8cef09d4ef45) (cond (Nat.blt j 11) 0x765ba92c1da7ec6b0471ec20d427da9ec6b04af55d94cc000dc6450771ba92c100dc43707a90c8241b5ca43a04642000dca970435a7eda9649052a0ad51d14ac7d48ec0a87d43b047ad4a48e403f9932a40b057a09a40009875305200edc6504194198a9ae1f196c1275276277009754704f8cf88f8020a823813c4613e6076009bc3f96fc01d90d81007642607b71882415700ff863c62b0658f18ac11b153c238121406c89916b048d0ee61f592c10e50e64ac0e72621cd93727992c1432960b06eb250e81b8c943a049c8a94028c814106826f009e52d88e0fb52b06812aca8c19819ca888f8000dc96504bdd29030f00f10f20f30f40f50f60f81c3e90c82f42f82fc279f0600613f52222392a14a90650641e223c014c88b83f96890cd680023b07712b70ed41e01943c90c03d08988a89d55f07f80fedc96904bd4bd81cc9b8188019501c10eb0ec0ed0ee0ef0f00f10f20f3875963b043cc3d10b001d50c010b60b74640b83f6309189d96a13b08e0025950c1009650506597182c1965c90b0591b7015b02ec98d49c3bc3ccdb54993e10a1382a1f196c157f4e100b8534055914e89cd0fc2f09c92b16992a002b00d1f51f82e11fd490c4270f036a523 0x143f0d8d54c1254a962a0400b32108050dc84281b3d872a072a1c86410000c84101003210604010c80c1004320504010840410ad4780fedb68055ad6bd895194c847e0a9c1d96c1f70ba40190404117717817917a17b17c17d17f009653504680bb0bb4400dc86504298df0e9cdecfd94a58bcee8eecfd15ccf9188d094fa92f4facfb11dcfec2d5086013fb47d5b75b6001cf718c8241edc6109058c8032184c15e5b75c64b0489d6c88a0fe0ae8713c13ddb53209044f402dd4d815260e11036211333792fe3b23b50e2008610604698057e3693771ee3a200ed81d01d41d81dcba0bec1e02fcb9804ea47547343a0ced41cc1d2d7250e8100ca10e4ca5142e4824af5f53ad1e92bf336013d885ee2e533b0ba94380661770ec1985c63b053dccf47a835662265e1438439437932a60b04d9cd9804f8095c4bc8bc47cd0d50dd0d96fd0e47fcae5090057333e2b833f2b933c0c01f247b4bf3602ec1b44ab3355624a93362b72b8422d97e64b04cf0ce8cf400e62765b217aedc96490508c398580588018c80c10e61630f3165378100007653204ab97b41f8dac1f404b94642f943e00c932307b70c824120cf6d7718e811b14e9ec63109056cbb6588241)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1874ca2b0438590e842c100b742404d0b72108061cb286c1010dd882811159c1ea58a842c1962ca1b047021729d281854ca2b05d0e842c100b542407b72842410b521080614b286c100031d91c100c64350590f28ac1ec643290765fb1ac10fa07d5e76b20fb00ba63604ff8e9d4074075442a2cf65ca8115bb01f3b728864100ca6420590e886c1004436210a048753962b04189aa0b206001f02e50c201065640536210a054dc84281ca96219072a5c8641743962b054a406a91d80660b85308054f89066753960b0496bb67d2cdc0e442900641c9a6dc6baedca32905c00ca63005d00936c4b60d606f5d865adca95a00ca63205b01c41d0b8531805d537421a05d874a92b05ac9fca9742905d4e486c167200d5976196af294c45078b5d974a04f0097433072a50c64102152a4ac1854962b056570743921b051f93cf2a5d8a410214e58ac12c02a5894103190c4241682e50c601b5da94a072a50ca4167f26dedca20905d3298e81631a20b04005431080590f086c1edc21090403728941b53dc2b059d82d4c4201ca921090614e486c10069d8e0ebc0372994100da852051bd3e03fb6160174a963a072a1d8a41d87ec6b06d769d2810b54308042d50c601 0x11a90bf01ea978853254f18ac100dc95205eb83fb656016e02000762108042f801884081da87629042f82e58420173beda9619040edc621907b658864100b9624043e02e4842010e05fda85d64b047ddcd0342f33733a73c973c62b042d12cdda401ec0b60ba972807b6a5da4134eb3da92a04f42a4b186c154013b4b64e132b4ed5306637630fb875805da1cb002e9d58100fba8405aa9bb41f96d55adcb849c4a16d8489d3215c4ac2aacf718a81b3da82a040318854129cc42b91f82a03943a5cbecf550a810b15ee00d8532072a5d8641eca9769047983fb54e01537610a043fb2a201d5ec64a046016f1ca92857b158f2a1d86410fd0ff437610a043dfb61c8641fec61090402e1c901bafec9a042e084201ec96109060aa586810027204775e25395aa0ee5e05301988448c3cc06fd46a08fb8bd9bec1d02d8aec398b0aa0e50001d0c941084802bc2b41e16fd4b43ac0421760b05685bad68007340ca985804c8bb729da410e2287531182bea588424152726f876ca2b050c5882c10b20bb921a20b0450bc6e2577002a42955d83d9b85b8002b7a6431090590e882c16bd0b60ad0781c00e4063b3d852a06cf298a81987621904029884c16c75245742b0) (cond (Nat.blt j 15) 0x6cf654a8100dc7b73e9ac1060c7e994ca4101edc2e990e017e8238edca649052c0f873962b05e8a16e58a817e27e3085210805090182a0fb873804346206532c47f060a938d94f286c1003fb6ce016ffb3d962a05293b65906412384bd43a9948641652a41b06e3fa9a81fea410904012d962a41b05aedca41905de5bd91cee36596810a9002844f801884101007642405e84019080c1964ca2b0401084001135076410806592886c10261d4ca417f100c8754053fc60b96208042e988201edca62904fa1885da8afedca29043ec39c1cc00de8d7fdd89da258b282c176b02e329d6813e3753a62b0772988241010b18a8dcbfb7286410f30068ed771d2813ba9d0ca41dcfea7a0771fa9ac1380b85c64b04e0b97428051ed8c43725d2010c1883ffb65d8a4117b1370019c4fc4ec4a18b0150842010054302044843a3a9d08641743a62b043a003aa5d410e90fea98804ffea6219043c4d014b9eacde93d400c5c43d1e183d40325d14177c0179ad72a52810d40f10a80f40ed943a21b040619943c62b044c03bc3c43e57f5ddddd83d25d318ac1537420a045766ea64319042bf65fa9ac10bb0e5972ca1b040dcafe6b07b7298641fe64209065ca986c1 0x1005006432505aad58832a1d60117400588f41153257622412a590c6411fe6a80754308049e88814f9a806d03b87e5bf84b89900061850ec67f15a71401d951814e9b75ca4b059f42dd4c2010e500d0bb003c03a250b286c10bd064210804076b2bb43446b2ee4a900da9820402a590c10a3208d42c44d61da50ac100a942107b7290a4100cba43048672876ba4b041d90c2010af002e5886017fd009642504183d006421206e17292c1062912f77290864107e77c06b07f52253d01ce9f9432150e01008654104021950c1085430805a8002a19501edca8590402e19501008764304214c42017fb5af171150cffb72a641edca9690462a1edc965905fc81ad0ec90ae061e97f5fcc06bd46d00ba96604288bc41e819aa590c2413e73e352e52f0fb7258a410744f50002e588810657e606600ba6260432a1ce010609418260650ba210807b6a1da41b8ca95a046a8036a6001653ca2b04186a60191d880372cc812118818680606700b87308061d258ac10075302041d0842012aa550864108542080400bf952a61b06cf254a8137b72552414ed0fdc98807f990c6410b903a994c641653a42b0594e842c1dc9ea6b057fea4209045a81866d95ea4b0654b286c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1b3c872a07b725da4166d1231a101ae83001a17841a819350fd064880062e41935975a64b06e32a5e8100a889f46e41924014c80329918123ab3ca42a07b69882411fb72586410fe842961b07a990c241b3c842a0418eec8da64a05e8806310f35b47a1063b3a9908641235709885effa9086410f90fb0c192600b87500478c5b80596bd80648c3e01834019e51a5df018e7fa642190403ea59410f8edfa98a0418ee7e90018e03300a10096427052fcd8832a50a0176c1fb62d4fc07500a96410402ea49812a76240f60b62705a74fc261094ed0955e14cd6f018f90ba063ec18f85aa063e800fc7fab3dc92a043f2cf650a8157e92ca61a05da03eccc96dd6e14d904281ed94109061da506c11418f41be52a753942b0498c029840c1ed976490418e422c236173021d658ac187ca65a041d4842010f20f300ea965043d0580000c9623042812accb97e8032a6101baca98a0539e5b2a4a817d7c108c02a588c11204e7487c44a07ec3c258a886c11781282200f022b0e706091f947e558a58f28ac1b63ca2b0428d6e05dc2dd882010b9650806df659681b76ca4b0401948041062f42dd4820118186c96ca94a043b418ba07642080418bb942a10b061d650ac1 0x1066ec18b9769754962b05ce1d8c18b6065ac8a419e7061b03eea0e01bafed7a06e9ff9ac122d85a962a07f99086410a91b3d75e64b05d4a586c1b3d752a040066f038d8f018b30e5062b819b6a8b962a0418f6061bc2a0842010fba73806ebfb62816f0ed9876906cf660a811c19a56bcc9854190726148641982c41b049ec62b1fec410907617b12c1001e54854961b0522ad0754108050d85e64b07f9904241bafdc8a07727f9ac1000372e90100dcba60403b729411210f200b985604183d6f663d0b01b20fb0096325044c48b98ee58a8152b174063c46e88b94c418f207a064e8192776c692f55dc196e064cd2f94e45e9cc01b01844e1cb086fb0087530040261d5c1060a032a14e01061c53061cfb72152410a6b3c852a0429e14a586c100af2eb25d681063f42e94c201edca54904afacf294a8172a961a061ca586c152a961a06cf69ca81b3ca72a0502a400dca77049999f2d7720a81edc7219042e9d82016ed00dca8504032a0881ba8c72b0402ea1d01001867061a0193347b0f0edca8690418680f746b67f23d66e0f80f92ea2e60fa2a42b31ad0fc27f1ae70580183e0fe161b3ca92a07b6a4864130bf04dc784718ab0b872a61b06cf25ca81) (cond (Nat.blt j 19) 0x55f82a60c201853c62b06eb7216810fba53805dcc294298a01fc019310ba8308041d819b72fc667bafdc9a05dc14dd90681068a82848c028819bb06080ba803b718c12be753c62b0447e53b6062f0d07506880bd08a0197442606986e371d6813771ff9ac11fd11af807382fa00fec6507f990ca416bb1fa155beeb6616810b62ee538210a04ffe60b186c100eb403261541985c62b040214c0811fc2e8952c61b04fe4077f4a00a60a76419bd42d5a64b600c6541049065fd0b819fb063e421d4c20187b962a05dddd8c18f5087210807b71906415214367c4887e7b7104241739972c41b07b65d52413390051f51f61018ef064067b53e419589dc912f5b906d8192e4a376677d5bd063cc1a41982a194e011f6d96ec4b041a8b903f01ac0063c98067edccd9d804f93dd888fed954907fb6592410c18ef067e2a1f656c162b1d9900067956d52d59cc2a194a01067a40259494112a0003b6a5410eda83806a1f716c10639c19bf257e4406481dbc04b95e806698197353b53f291949067bd9bc18e66ff0638419e3066f8192a125987c54b05ad03ae9ce01fedc54907f194c641987dc5b07b67f1ac1baed98a0400658019bc23273a067a401bd17b2c193f 0x126d0c1a6b4ef1d3a4d986d42d6a4b106c1015f5ccc1ab506a9c1ab9066e018f133100af4a3f2069e72a5d924100ca973041e81aa316eca96419041a33061e0d881e93c02bbb590ca4132b00192a064ae0ea58a81068f01a330dca8380437294e010a42b56bbdb7532904fa72594ca4100b975605cfc74fd1704ad16527e068aea325d68112c23b068a01b04b51929725d2813ea2e93ed742961b044bc585199eb82065ec192b7e6540065d03e43b1ecc3eb61f992c1073001a6900c987105ea957ea39fa1fcc3ae1ce01069e819be081a6e4c1976069a9ab47d81a7201a9d8d81a716eb1f50ae068bc1a2263b065d487cb183b65d6010b6d97fc6b043fae8e01ebfd98a040fed9769042c131019fa001a43b661601067e01a22a5d964a07f190ca410ac00bed5cbfb7186417aeb71d6817819f3066c10bd3ccad45629498d1af96c01a22538742a069771d281742c61b040068f1ff418f43ee0098c8849913068ec1a66c987619059d1dc418ff068f8019081c11e1067b8a7b2321064fc63ebc98542904a0a8530804ab3b19086413ac37f1aeb65d681428310802bc05c03661481283acfeccb0ea7fb188241c98721904ff10900301a632e9985c64b0660f18ac1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4187b281ae72a827f621630061e418a4081b2647106c901af80a1003778068ec03b6610107513806c8c994087da65a061f719681feda6490594f106c14ffb7106415ff017c81abf06ab32990ca41348b81a7c7a72300a906bec1841bc8f4032950c113b137081af83ae0740194b086c113afedc21905113b643dc2b04bda9fc6b06a57592c1ebfda8a04193d0feb7380654f70ac1b7ed95a04013543b06b8bf2a5da4124186da97dc6b041af40eda988041a3747533c0c19b61ee0688ea5ff1ac157910006ae617699281fc6421907b6bf1ac100de97c42f9ad02fdeb01a31743c62b055ce1771d281067ec19ae00b98a90b9de0619d5a01a75354c15d19ed65329046dd3d3b7248641372069c590f24ac14bd0c1a6506b85882e3729e81007c6a1f596c15687691f206aa03f72a20106af04fedf7296810b8a52c61b07697992c1b3da52a040060ac183637a6a0066e09e41ab80639c1aa227b1ea27a1ec27c181a7a76300c6421041ab6281ab4253d0706a8cbca9521907fb1086412aad95ec4b0404f84038fb2a592410fda98804db46f0912b37cca87549054e81aafec6531906df699681dafec6a04053c33fa97c65b059ecd8ea3725e817f4069d09ac1aaa 0x41afa06ccc1b68064cc02ea0c8106ce474353b64f7007652404180019480c10619c2bc01484001965c21b041d944201001a01bc1c1fe82941c61fb69a817be064b1d52a4ac183a942a04fb81bcb960e990a81942c10b06e9b712c1fedc109060ee98a81a62dc1b0407b40fc0ba96580436a596014c36a1d60100a87520418af15085a0616c1dc1f4233806406dc9ea1ec41b6b067c80c987429061d370ac106da019ef03261d8a412e9876c42b076bb262815c5fedc209041d4031080c100c421304e37c2e037d140876dc2b069db70ac1067941aa206cfa61d90a41fc9421904aec0063b41a6006ad41aee063b82e9d0e0120fc0af61daa4ac1cba9429050ba9dc2b05f84025084c1068004210206593086c137003f25886412658b086c119ec89063008764505d4ea4ac106cd83b69d6011e9d370ac12fa0258b106c10096213056cba92190418bd4b17b32f606cc325908641012872a590a4100a964504eeca932a5086412a700d90ab46d0f846d618e58ac16be32706a901aa8a3b962a04f81ddd3981aa406ba4372e8e010edba380429c1a30068c41afc6647ab665068c818697e87e900b965205fa41a294b3ca65319041a317e9066e01ab30635a7) (cond (Nat.blt j 23) 0x72550864101d06fe41d50820106ad01bfa43234021484c10733429c4bcf73ba82a040084210804f8aa1370ac10ac06fdc1bf40ba8658042ea10e01ca862190402150c01438620a050e084281853dc2b041a2dfb6168107b0eb743806a0b706c174ba82a04006dd419be06506ecc1ba07681019ad07b06a9558bf2a58a4147d47e5b44a006c9aa5b086c1069b43e02a0000dba91041be1065ed706bac1aa177b06ab01aae065a4196b091e94dc1fc506f9c19ab06ac404f70b20b3061903d500e506ac01b35a3b872a0419a9a7b964a042950c20108eb41dc19245b54fc1b36c1be006f0699c70070668c1bbf9854219041a6500a5422042950820100a742604fd055a1cb706c10690068c6b1509d86c10a72108040295090100a75260407a706edc18fbc9862190725d4ca410a86208054ea18a812c1b757c5b8817c1a50ed96580509c3c05ac0065801ab377f06d841961293881f4182f069d42841bad06c84d841bbd064d41b7683ba72a046074a7dc64a069f659281643c10b0658b706c160057d4e4a72dc1b0658b042c154043b4f8572338069981ba401cd9cdc01d90c0107d541aaa06eb03a1d4e01066ac6c8193406a9c192987ba96a061f6a5a81 0x418f4065e01c7c071fc18f800ed87404d953501b25070d45e1d76a5281060bc18fb06cc8182e76b063f1cea18a810698c29c1b3400862130618f70ac1009865105e009853104032595410765308042dd94e01953c10b05a1200eb75380429edd7712c107906fc8006dd01c760075424041d6e9f716c100b765404ea002ea1c0106eeda06dd5ce190a81873942b0419ae1b712c11640f40719c02ea19810f5942dc1b04606bf418e60f986da94a05976a52815803b619010ed6528040731dafc98a042ea186010ba8628041ac02188441862dc1b06619486419865319041c2dfb61a810ba6528058eea0a8106016da65d94b05ecfaff69a81b65dc4b043ad94e0102eb6a6281cba8329041822070c818b072234192926f267389e7259486417e227027a3800f11263b54a598654290725950a419875429042f81b30070c818ab06de41ae206df15001bf406f85ea6196592c1062f1eb018f306ec41b2e070c0dfc18f4069801b7757b06de83dc3e16884e81c3c0da9648042ea5920106dd818a706af9198742190401d5098136117261cca41063f402a1cc8106cb49b1ed89a89bc9ba9f659681001c23070801b2b0eba87807aebf26c1141ae6738542a06a3725681))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x46c01c221e9065f41c6b22e06ed01c6e141cff03f2590a411bf479001cf9065e81fc6b41ba30ef5710ad1f60a002a1b70ac1a85dc2b044901bb10a10be0a20a30a40a50a62fd76ba82a046904b00074a03a95b02a07c419ab007887a47a878c7fc895300a8765041bf70638c1d26072943a1956a181cf2083950bd18c2987bc19a90030aa0661ee865a94b040008763704196a06dd05bdf881c431407e0403ac1c03a194e014290bf0c4a6e36a5a8116b070f00a95dc4b04196a32d83a652a058171b8eda6a043fa1ce0127c87ba95a041a6cdbafc9b041cace8fdb6a060ed94a810b0001c31068942d4019508c143f0651e20edba68041c3106a9447b2065c3261d4a410bc06f90fed1070b42c462fe0aca8edb6a040072f1306f881c01aaa070acfe725950641c965319042b4d868ed94a8100c410304cec29859e9fb6da81b92dc1b0698ee4ac1a73b92b043b698e010fea73806997712c1eafc98a043a994e010ea87380403aa1981738652a06197b12c10019230649818818ee5370ac1a75b94b061d6e52c10a75308043a9d4e0106fd9fa3b862a0459865309054d9082810ed8658044b819c4c000a76538042e194e01a7ed86a05dc4006480f063d4192d 0x42fc5be597152c10bf060c4ffd09d5068112b17f06bf9fc52d18b45a89b49bacf594a813aa00dc54506cf710a8114186717238eb15f019673c1c7f1cee4fdf6bfb26810fda83806e3f69a810aa0e1001d7306afffb108241d65ec4b046072f81c790fba8780438aebfb5a810620ba6538041802ec8a03fb69a01001e0eb81d3c4373e1cea4ac10795700b8652806e3fb5a8103661d5241875954b0419f4067df6e1d5241071ac1d65063d08ec02ea1d81073ecbda87549041d742ba067dc1d33ec9654904298ba48f01aae0ee4e24b0b7da96a057d11efb6a55241eda9419076a7b12c123112e83a952a04ef41d948201529410a0400729c1c620f00ef5fb2508641ed94219041aa4875d94b06e1b652c1b75d94b069d7652c12a60fed878052ac3fb69e01d86ec4b047aecf618a81101d02f02c2df6a1a81ca86549040067d02d5a884e04e8000fedc5041aa7fedc62907fb258a4106a884fc19fd5657b30753108043f41cef062dc18b87e81ff33436e4d6ec218842011a70076526046f929802194841067f803250841fedc42904d1851f91e0542621b072e5086415362300b206590606ed87074841c70a76b94b041d81fc1e19d4047b5741e81e00f20f3538) (cond (Nat.blt j 27) 0x1076f81a60701d697f8369314ec250842016335a827f281ce0219c5ccc9db6e1d8a412a26727a73ea06df81de9076b41c7b074b5ce03076dcad3b6a58a41075c41bb672b009ac1db7dba942904abc196a85a943a054f90e4842810052ab72e67026706cc01b3b06694ab01cbd67c0778dcf19c59f81d2706fb1ac1d908c89071d5dfb2590c64177e31e85e8de980072e41c6f065a41b77076d41c7a26d06bb0df99a19b88801b2e0669488888ce8803db97b25886412a62a772a66cb3d762a049881b2b06cd8a9c1cb8076e19dc1dbe2a166c074883071b2ea365ac1076c4de019eb1fc1f7076d47f87fca9cdf861db81bc50bdbcc006cfc1cb2065f99dc1da06a9fec621905fc40369d4810fed758044076c4a8c1b2085d964a041da8b5d964a041be0773071a5de1deddd809876419075dbb12c10679d0a0be81c664b9963c42b041c79722018e4019084c123d5255ba076949fc1c3f068b00069e1780182e07d0856fb27b0719c19ae013fd7e15b45d85dc1d29076a13dc1bb84ead987429041ca863ced9642905bc41d360190769401d95041132072d5f101a650699c1d254e600c6521041a6706ecc6845dc4bdfd52e18c7b71486416373e50728c06c1833 0x1069072368064e802e58c81066d8306ed41a2a720075881e2c0b53208042801a0ec40241e6d061a90b17bc1c65762001ae962a06da01d3f070b0f00eda91041f4036a58c1062840372a401da96209041e2500ed965040372a08106884ec1ba0edfb718ca41975c63b041a61a87c63b041e280874218041da4ca9732907aa5d0a41064881af8317620a041c387e900e856079841ba266b068c81e37075ec5005431204181cc7b288424177700a9213041df27ec0729c0005431604709f8dfd1ef01f01c6a07285029db019237a3000190c441081c67071fddc9daddc00071fd8ed5068107281f91b9aa58c42410003725841061df71ba8ac1ed963290418fa09fac1c797257bf001c3f0718002990d41ea643290773fa9a81fea210905d99ed5eb9ece50f28ac17b00167b9066bb2a58ca41320065bca09eddbf5f8deadeb1eb40071c01c6c070f1eaed769928100d96230765bb0ac17a97a76f90b9310806a4f086c17aefec210904037189c1367071a1cd40773537621a041de377b0000c8400105321080418c8420107321080420c842010a3210805ed5e8661d8ca410763108051ac1df800ca96704af0025d89c14fd00c9625055ec2d179c1c30074901d68)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1301d2e3466706b6eda64290443f26190a41341c20da9ec2b04398016a13f284f439407aa180c943109041ae20f7062075b4c5d08281ca874290400eb061bad7590e810748e58f086c1061a42f4dc7593b0ac1864a92b045802e190e01001ae03c1abd06b941b2d0719c1eb2076e41e7607590183e060a41d780668819fcec96329043fc1bf117b6a50a41167009742105e132517420a05e00cc8bfd0ae59710ec100d875204197fb10ca410f2b5d763a043d80079d8182f5bd06f8de0798c1a2c3751fb7190a41071cc219086011b661d9241cb87649041aafedc8649041d7d07a8c1daa0799c1c6a0bc100061d01bef06fe81a64071a41d7c079f01ea2076a41e660bb0d4d90868133636d6ac47007aadf85abc0441eaa2c1ab2071b001d90d010764318043c9aa4182b7be964a20b046317640a050c6882c10b87318061f290e81002ac182e963a21b041ce3017b01b21876a42b057aa58a902c1517620a06165086810b85108040eca962904cedfec1c3b064fcf901aa2066e41e3b73406f759421a04193f066f32a508241316420a041822071072e01ca807007207300193a069a41e27077d01c39070fd2a80190c84100a632104506dcc1b750608019f5 0x41982e90c6017a9061feeb725281bac974a057cc0431760b041bed008743204f95e94cb6eb725e812c1cbec94d62b050c6582c1742960b04197c318420a041bff0ba8318052840062ddabc18bc077b01d76075c81db8071881c63575ed9610906d7661281843961b04c8e12a58a810b842180402e1d101071e1eb455e3a8c974a04186c3b7b5d743a0558558b5d398ac1100074d13a81c60773774074a81bbbd94e62b050c3f98842417394ed019d04b98a9aa41c802a5d94106bc41ab3441a7c00643230419e62e3070f94d82f401d0c84138c071b84bb6e1cca41070e4196100dc625042dc18a700c9633045062919f018a90873108041cf2076e25cf086c106ec01c2d070cc1c2eed974290400b87eb066e01cee062c421d0c60107afb25d0ca41070a4186a070abb65cca4101e901eeb073d1e981e2f070a01ebb075f418a9ca87329041cea071061ec18ac0b3134063f800b40f31213a20629c1ee9073c818a0075ec1e2d061b01cf1001e7107a8c1a6b0c1a0df41885071801ee20f24b7b76dc2b04e94187a015072c81a01a401d90c810b764380402590841072c3b2590a41705d81c2f070e81aa4076f1dec1ee2073ac1ea613677d060e531c3d41878) (cond (Nat.blt j 31) 0x1ca6210907653b0ac194da62a046c13dc000c63250568dff819b9070addb019a9076d41ea11b653a8ac10ac07ec05fc2b4182401606cc8192b081e31001ee800b8536041925071e8197611788183b076ec18fb063a019e9060c1fe81f704fb56a06695fec1834768a94c62b041c6107d981fac4b77e0061efb69d0a41500067dddaf727b5ac1662060b3a98842414f6b5c974a0418ea4350c1f770769818f5874a62b040b87d64b045829d318ac1974a62b052cd981c8c006ad82ea58a0143a962a061ea58a810719c1cbb07af44e81f2074a962a0401d509c174b962a0560053214041f25481ce807ca9ff5485d82c1281d216320d2141ef64eb064c818680658ad729d281001e28b8c975a0495ad001eaf381f3b0ba5218041df6a5c972a054e1c8681721960b040089154c56d41ca3001e2007dd821508601954c62b04007a98507cc81ee9077b93ec1925538421a0661318ac1064cdd01fe01f3f0607fa00ba85605e071ec1ee5756b4192133e064c610e58ac1680181835063d81f62dcaed6b040329d101b5ca73a05f981cf91c3290c601063b8a012101f3700ba871041d3f079e802e9d18107c9440779c8077940072b01eee065e9f87b58842411418bd (cond (Nat.blt j 32) 0x1001e790a0b41ee3061fc007edc1fa4077a403190941078bc1fb7141dac7e5069a9086582c107c06fd87067e0032a50c1079a8197e953a62b04196e7ae002079cc282707af4187900196c079d0197b5c6bc01d50d01069c41e64073ec1981ea2078ac2ea50a010c1ffd063a2a4f18ac1060dc1e2e06ee41e2d07ef81fb606eed58c0dcae64b041ff693ca42a05086982c100019084017690064107041b3f76764b962a057f196e58a8107dc81db700ba646041ca407bb41db80ba4218041ca407db830a307cac1969066e801508481076dc1dfe079941c6b076e9f079d01e38062065b0193d001d777b00676a8edc94290419d4f02c851019662295318ac107c9ddeae372968176d0019b4076c81c66079bc18800c1937201966079b81d4c8201068f00079e41e3b072076f41edd9c1fb7954a62b0695358ac1e643109042c81fa10feda58041df5066f0007bf41930064ec193f066b05cdd066e0192600974270650e98ac146f071060add0b8721805d86a1f58ac1a87c62b06d772928107ddd3c690f18ac162eb5da43a042e369398ac1001de7200060ec031884c1ec62109041cf906db81dfb064fc1ea607dc018e70678c19604f6064dc1fb6064e07801dba 0x1ea5f64b05ca8183cb87ea5b041cea073aca2c2c0007385c073f81d206c3681d210a198286f0a1ac06e407e9c3841d20074e98a81ce7075981f3d07ad8a06cc81fff06ed01bb706a079e0282000c6525041cf20a08056a10669c01d4c9410a0b420a1ac1936070a018a6001c428660730788217290a810f107af800738c1fb80a0dc1f680a0d418e15b107cf82868070d81f3d06f0a192152582c1060cc1c085d502810738a1f290a810a6001f707377ad382864060bc1c352ddf02241f230c1cf4781cb107394007d89d981a33072fc1f38060bc000a632506df298e8107cd4182c072f1d8e1f298a8107bf82801cef217650a041cab965a40b041cbe001d948601079e198ddb01cec06999fe8f001a3d077dc282a0065327057f81ce6071845072e81eae4e17298a81001fb7ca96109041ca907399485902c10b9521806a5718ac1079b018ac07ccc1e707350dd4e586c106ff82822075b00076901ff35f657c000194c48107bc419f6073841e672c1fe0068c1de0031909c124197b066a81986f81aa1068d81d2b07ac8282b068fba90842415450a0b52078fc1a6207f9d5d01c2e1e7217640a041fee0b9721806a5f10ac101fd01caa93ca62a05886902c1)))))) (cond (Nat.blt j 49) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x10f2068fc1ae20a2d42871ca9542904038c573101b267b507cc41c360c28b30749828330758c1d6407f07bc028a07e4653c42b05ac89001a61101bc2ac1d81d3207dc01cfe07584007cd01e6d0a2801c680a1a81abd1428b000eca90041a3f063cc032988810a8074bd8b290681072d418a50a1ec1ab823d07bbc0108f01eee07af9ab2a4f10ac1ec421090400a1dc19e45f40a1ac00a0e82827079b0287407ccc1eed0a1d41eee0a1dc1ef00748c1f2c064d800f70b10042103041dc4b41c2906889100edc95041e2d06a981827061981e290a3071e42837074dc3f81971071e02a7a990424107abc1d37062fc2e9d0a0100e6545041ae8b7c943a04032a504107f07dd40329d1410a1fc186b6f507ac0707ee5911ce419ba542861127a97e64b041ef31617250a8107b98007fb01cf70a1ad70a0e02f4a87c942a0773aa6281073d8000cb8530418250629f723996c10770c0281c41eaf242876075d81965073c01d6f062941f6609efc18610719c286d0a1b1de1b541f35070074981cf70738c00a09c1bbc06ef41ea0f642109042827074981f6f07b07aec1d2707fc4286b073eaa57992c10bf0a1bc1c3d07da418b70628c1f2552982c10feb838041f66 0x44f84a5d6190e8106ee3261d4e41ec943290403250cc12f606a9250e8cac1078dfb710ca4126d0a4801e61075811e403b291c10699c1aa23b7d86ea4b0619728ec1067c250e882c10d86518061d6486c1516430a042dd442010018fd0076536041c361028f6075a4bb2a5b10ac15b7076981bbc3fd26b07af063b846e2a0edc4209040072901b27063f41df3060ec1dec07f8c3420075801ee0060fc2e659690ac1001da20768c507ca42dd4c6013b307fc0182195ca63a0654f28ac12bc069c41bb5069cc0263337964a42b0418ed7fd060e01a6f0a2ec02dd4d0100a62030419bd075a54c5882c1075942dcc4201873921b0400a1941c2d070c41d78075e490a0e828b50754318043a01eac07f95fd9100c954307b7150a416f507ecc1aed066d4e9834028e3067e418ed653a21b041fe1001efa0a1f654f086c1a96dc2b041a68001d3907d889a80006321004018c848107e88018840c173273306ff81c2050193d12412506a881b27077f41e280698c03b2594107ea470e4060b03941c23060adb8439c2838079f41d6b07ed16cc1e7f075b028360fed648045f0307a881d3300b8756041f3b065944a499c9f09fc48000a2941e7d07ed83c655328ac1) (cond (Nat.blt j 36) 0x1ed7fa6b040062981c2107fb04062fc20a5b81d7e0a3941dbb301dfe077fc2f44e8293b07eac0377077806e41dfd077f80299494113807ea429396af0bb63d659c01c3d001a3b06ba1020296bb7dca6a041dbd07606bdc1dfb0096526056fc4210904025484c1ca65329041c3700fc645041fa266966e6a8001d740a2ec1db1065c5087282c1061cc1df4061d82c818770a4c00064d028710a2d403fb6d01063c41e26073f429418b20ba6218041867063981abd641f663a696a542a0428f100c642404025d91c1072d81fa907ee01a27074c018a70708c2dd88601071f08061d01bef07ee860a4f01e3c7bf065981db696ca52a04282b101da8ca42109041dbb069521a40b043fc00779c1de907ff01f75061a4283706d8c18f712c001daa0a2dc18c1de70a29c48c40ae07cd81f74987dc4b0418670a099cd8010293532b061edc4219042ac1b63b76dc4b041e7607a8428230a48dccc292107dd4b8c00738c1b66064f01e32061e81d23063b428220a4a02922332069fe14e50ac12e107cd403b65141ed4210904607dc765b90ac106ce7f9084241121dcafe4b065b290a8100183736e06ad0037108410018c1ca1072897ac20a1f01b2b07eb0898044194c8201 0x428e20a1d432418c1f23001d6c077ac293207aec1e28079068079ac1e6c12a1a70a6cc283017385dc62a0550a1cf25be92c10a68003e406cd418e34428200a81829b8077a0292f078942b81da487282c106f481c403ea51414c18a73a5b710a810a1b8283a85dc42a0429240a0a428ec066c003bd0789870bf06d801e6406b07a0a006c63a06d06e07292a5bf12c13af6b60628f69bb0ac148286a1a17690a810a0d428250a48028b90a3a0006207db11069fc35d886010731c1ff60641029ae00ca947042e41d01e81981c7e07b0696b10a5ed5381ffe75da42a040076ec2922076cc2841a429791803e991411dc75dc42a041ffa001fee06ec07076e028ff63ca42a04197e908424100c432507b73e92c1b5dc43a0400a688798de02b81a41fe406f6e5b690a81071cbb6bf12c16a40018f07f710cbc1fe106e9de8c7bd9b0c181fed0a3d81ee687dca6a041c6f1ea6a213e66fb5da63a04020297c3a60f40719d01e80a3f41f6c07db46fc6210905887102c1ed7fc6b041ee007fa81c6a75da62a059f19a40a75c62b04607bd41fe7001cab0769428ec077881d7d621ca0b041e240d7643804296113f07b9c1ff875ca62a05d7718a81fa62109041fe1)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x1012ec1cf40678419210a6ac196b06dd829790ab0a18c90a6ba572992812ac07bb553298a810dc543804022e3a60a0f028240a08cfa81ca907ecc1dfe07ee2d9328ac1067d802e591810a5cc1b31643ca0b07e990ca410a0dc19b9005b110779429a3074e0287e416320a0429bc07fec5f429a307a8828b70a1ec1d3d0a0dc1ea3061a023a00a0d81b8283506c0a69c6001b6b0a1c440a7bc1d25062f429660a4a4032e80c10a7941fac0a4f81faa0a5881aba074801a2907d8a5f29928106ca029b00029ed06adc29ee0a0941a27076a429ae06c9c296d141a6f0a68c1eb0421c60b047a5486582c11ee2421e50a488293a0a4f8286f073e41881f690a0ec00a48c283e0719960a3bc28a20060a4f029380a48029e00a48aa17992c10719029a50a28028ed00eda860450a3a3fb6a5a410da9428047880073c8296907d8028341e107d8879f2a7d92c1002972074e81d3b6a4064a81cf46a1072ec283c07c901db4064ac1ca70748530a4ac1fbb00db756049064c418380a4a41fb8087320804283d0788c2bc28f70a18428281429bf3e9078c81caa22b079bc1e700741ab0c2b01e01cb039b8c18b06b00a1e028e885da62a042833004b029b50a0caa1710ac1 0x173fb8eda5a07aff696810feb87804006cc01bbd065ac1de2a96ca2b059805ac1bec5272c29be0a08dcd06072c829af07ae82977065f45ec282606cc46b14881bed0a38457e7643c20b0403f259416e217f761b8da95a04a0a5d9d8dfbc28f50a88c00a3982a330a5d429f9072e028f40a58400a6b820a1fc29e006fc828a006cb01be64390a6ec28ab075a41fb9001b697e10c1be006ed01be1066e01be243817b0a0a5cf4282a1c385d76992810a2a40631c20b041b7d6bb17801be1bdc1d260096437041ff63aa73807987fb698a410828b70a2841e3c0a4e400739429a24f50a5a8ef4293b3bc06dfc48800759c1e610a6a01a64068f2197292c1079f4032e88c107b801ee107b89a006532306d4f28ac1066f0193a073d1400dc654056210e01afc068e41d850a6ac1da5068b41fee3a2078d01bb80dc871804eda1e508681942ca0b04006ce4286d06f801bf106be85d01bb406ed8287106cc029620a8bc29600a5e21dae8ac10a5ed09dd5328ac107de80065d88c019780b2964ca1b04884286995dc64a041bec06bdcc54dc62a04293c0d85438042c83b550e012b20a49003b655010a4dc2971ed9fa6b04296e0b000d962404297100ed75405d5364ac1) (cond (Nat.blt j 40) 0x107ce82a24181d27568076842a3e066b82a38067e0286b0a1b4bf01c7f06bd0032551410a2d01c6f06ff829e00aab429be0a7d829fa062f42a687a8a97c62b05727b0a6721c60b055371ca810102ba0853208050c428e7072a428e60c19ac0636a21ad56909d91d8c1c230a18c1d3407ab829250a3bc1eaa0a69c00a8c829ff0a1910b5dd4182847642e4780759dea41a9e901c271e2070a01c29001aa7067c01a27006320004018c8081067c0ba402d90941ca96309040318c1412ea23a0a7073b428720a3b428bc00c6201043fc3f4283f0a3f41fe56fe062b1e881e3107f9ddf43ae1d60177ba94dc2b05dc828e2071bddd01bba943dc2b043fadd6010a1d2dfb65281068982870001984b91a41d3a0098633050841ba607cb13069e819e30062101049f019e42bd27d7be00a64250429ef1428fb0a2d41c3906fa029aa0a9a029a80a78029e40629c2a32772773774081c41bc80f677903b7f19681edfca5a043cca8402697f400c620305bc050a6fc406e99d4f70ac10a8b1db5dbddb8193b7730a2dd18829bc070cc3c953698a8106e06a001fbb061f4187f07ed0bec28f90029b707b88297f0a0b86d01bbf54b962a0695370ac10a5fc3ad50e010a5b4976d 0x1a5b974a042a1c86010a1f81b0e8c1b7b7f256810ef00bf4eca9371ca81438721a041a0000985470418bb07184e8c28780a1dc297d0aacc296d6bf0a098ef9294efee371d2813bf7f30a0881f7d06cd800a6fc29e00aaac1df3077d0032e99015ef0a7801fa10778c1ff70603a007c8c3b6d52016bb0778c1e680a02fd0650a6a0de01d380a2f429380a5a4296a0a2fc29780a0c450ab941dfb0a8f01af017206fd8306ab05d83d04b8ca64a04ee8020ee613298a81285cd7066c819b3013accb5ed8a079e4282f06a14af81869077766091d5f91ef01ac18f40a4b1ef81cb9070901b41b028e006e069cc28bd01f91fa6df699281b8da64a0428ba3b4069c045937e3066bc0061e428b8b8dc64a0428b83b2069b828bb06ffc29277be7bf7e00c588281f942aa384da62a0500213718a811ce0a6fc05790a9bfb73f9ac132c3b4072bc1b24b7dc94a06e37252810a2c4eac1a67a84e62b06a1318ac1103bc3b8884dc72a04f2a8382a740a3f65d718ac106fd01feb0a2c007b423fb69da417b100ca97504a0a6d02e5c82010ed8438069cb182c184da72a0400a3d2e36a5e8106fac28a70028b0166567073e01fec07fb42dc1dc2aa74b107be81f3877107ce429a2))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x10a9bc2a240acbc2a6d0a9c42a700abf418e6001aa907a80d8c1aa8064f858c2ab507fa028fc07fa4025509c106f0a7fceddb0a1e1a0a28d61bb0eb0f9987fc6b05ee41f7c0603c1b04073b41cac954dc2b042ab00a7882a6d0aca02b2906cbc2b2e06599bf2ebb656810028f83e40a3801fac0a2bc2af70a2fc2e9fac29bf0a7941ee90a6d6a2e592810abe82a108601c984209044071c4292d06b8029d0820173476a0eba75804193f0658000097545043062b8193dbad974a04633900193c0629c3fae96010629c18a90018acedf985a041938126a4d962a0553658a813330a2caeb6592810a2c029b6001fbf07df01c790a3a002fd3b20650a8e8fd8021509c10828aa581c7707de828e6001eb13b507d98b07ed0a3293718a8132d3029b13828ac0fc3b10fe4000aaac28680a8d02a690a6b42a6c0cebc2a700a9c42a72072d428e60a9d42a760a9e4287606eb005bc077d42ab207efc4c840aaa828670a9a029ac0a8320804eb42a70072cceb82a740a9deeb72568100ea82a320a5b42071c0f0a2fc1f730019720a2882aba07aaa61f18ac107ad01f3e4b20eda438041b6307ea8182038faceb02a610e01843c62b047badc84a0402ea11810a69429bd 0x10a8a02ab317906bc41af20a5c81af40a9f41af70a8d82af20ad9d807ee070a996ea3716c10adb42ab107e9c282307ec4ccc1fbd0aa06d9041fe1ffed8fc6b0428be07ee81e2c87d962a04087dc62a041fc1fb70acec00aad02aedcba95490428ec342aaa0ada833273e20a0881e6107e841ffd0a0fc1fba2418e22c197da8dc62a0401f61261f71347f50a2dc1fb81828210adac1b6c2bf653dc2b05ce0036590c1227738ed6fc4b044b6e3b59681001ff61c1e20218540a04c943b658e010ba821804ea4196ba8d952a04fa829e6002ab607ea81f7507fc4025949c10aa901fad32073a952a041ebf106a7d962a047a81df80a2a800aad81ee00a9fc1eb50a8b82aa13370aaf02ae40a2f02ae30ba721805d6a58a810a794cb01ff007dbc1fa807aec1ebca7dc62a0428a61e6001e230abc01ea56fe0aca8bac29e9202ab20a2f040a7b4293706ae429f900a87560429fa0aad82bc1fa50ab9c28f00da7538041c28071dc1b770abfc4002b210a7b02af90a78c28a70a2a419701029bf0828e60a2f41ef90709c29ab0018f60ac9029ee0a7bc29f0072d81c750a7cc2afd0ac842affc97f64b041c2506dd000a1d429be0a6a01c24001daa0aa9c1fb207fe029b5) (cond (Nat.blt j 44) 0x429300ad9c2aa707dcc2afa00da854042b340acf01e4293407cd41fe707c0a4841e81fec37d002877078b01abb0a8dc2b64074d4a0abe82b337640a8ec1a02b320a4cc707fa0286406784282137f18292007a981feb521c40b048fcdeceb81e00261c9c1a7dc52a06086502c107cc01b82b370651f70a8d0287e001ffd0a4bc2a334370a0c81bcdbcfd400a18c28640aeb82b230aba82aebfca85490422382391760a3e41ffa07fec2a3100e90d987d42a3237d0a8c01ff207fe400a9f02b260ac842afd0acfc28fe00dba810470c2a7c08283f0ab94d902ae8078f4007ef428393690e00b9682b7806de82ae7481fe70028250addc2ae607f981ff206de4307ef190add0fb83b61ca0136f07fb01fbe0a3cc00a0ec2ae13600a7521804187a37607fb41feb0adc4022f23000fc865045b028efedafc8b05cf01fed07fc02b330eb853804207f981ffe0adc02b6d0aafc1fe907efc1b7207fac00a9c880a0d428360aaec2abe064d01e330a994bd029fa23e0a2d44066a765bf12c1066e019260feba78040a5d962a06eb6596810ba52080400a0a418f2078ccce42c091029eb07f841e3906da8197d0a73208041f37a7b653a042ab5002b62141e350d86538040 0x10a09000a20aef50dc2a643eb07ffa1db692c10a097fb6902410afd02866064fc3071f80063dc1eb5063d81ee40a9841c7d0a4e81ee027a721940b041fd0cc007c998ea58a810aae91c41f260b30ae841f6907da81e7a062c019e6068801e1807ad062762771b40a4dc2838082aa40ada82aa50aaf02aa60aaf82bbe07fd01ffd0aedc2a3e00296a102abb0aee4d061b01ff3121062a42afac9872090429680ba7208043882ac1a21067c407770a9c02b6507e90283d0a9e82aa80aaa42bba0ab010ec507df81ffa0a0b0287b3b73a00a9c02b030aed5dd82a6f0ad911b8a0a597fb6a52410adac283b0aee0efc5a90ac2a3d0a4e02936002a7d0ad8c2a7e0aad42a7f0aadc1d240aedc2bacfc976490400a0bcb0a1dcdf060a9ac2ab5061902b3d062842b38a7dc63a042b330a0ac2b7506ec829340aef81c909c40a9e82a7b0a9f01d210aed02ba90a1cc1feac97210904ec429700aeb214e5cac10a8e42a7d22b001f7d0aeb41f7c07f9c1f773b800293b0aab828ab07de82b3c0ac8419ed0a9c0293c0acf42b64064c82a7e07cf5da0c82810a9fa9f7196810adac2e9d4a010adad19e97718a8146b001da40765328041de072507bd402994c010aaa429ab)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10a87528042a1d0a010ab852e81ff00a852180429bc27e0f80029a90abf02b710aea8f0abe92cc29ae0a5b42a2f083e02bf30a5a93ec297c0aec42aa3075ac2aed002877063a69f710a81152f86ac3f25ca0107fb0724a218740a04031d49410e4066d864b80aae490ab9c2bb70aba02bb6010803a8021c848197dc42a053cc3841fe7974c60b06a3710a810b975280419bb521740b042ab24b10ab8297710a810ab802baf0aeb800abec2be607cbc29334262341a20a9d4296e081fe12360af901f3807efc2c2200b0a4ed2c42a7146207c981fac87dc42a041f360a9b82c200ac988fc00a588f0abdc2af80af8c1f2b07cb04e9ca02af90a2e829301790a0f01fa243717f0ab881e720a7dc2a720a9d029bc0aa8c29f90a5ac1fb70a5b430aec42bb20afaceb020a9bc1f2307ea81f350affc2b2123e3fd423001cea073a429b90aff82b75001f76063801b6607cc0b063b852a32aa2a41e10add029640aff589c1ee8469090f8fc828210a0a82be40a9ac087da62a042a690ac841aeca87c42b049a4acc0469067ac1ee20abb81be5109849d0243a43c0a63b50a99c28290abfc2bf907b9003ed0a08028214428280dc9728042bf7181ee207b902afd0a4f82a65 0x6087102c10a4d04f259710ac1a8dc52a0519c3a800a7ec28e986a942a042bb90086212044dea3590a81a8d942a041dccd41923130ed9fc4b041e2413013312d07cc0292c008f828a931da17c96fc4b07f250ca410a4a02929521620b041f3d07ca81fb70abd7f258ca41fc65329041f3c0b1b42aea08192732e3652ba0abdc026b5eafc9420905cd97f800a1982bf10098643041833060c828ec0abf82ea192013ac4730a8dc40abbc28b8fc9620907f2550a412c1d600b1d5cc42ba8077f02c340abc0024183722d1818630abf6a3659281077d3fb658a41077d04e4183fb8ed95a04021508c10ae8c0438621a04573800c9213041def008a7f2484241067b210e486c10abcc1839001c6a06ecc026188c106fa47940218c9410edb628041ab712a3ba0042105041801e7a62a07af81f38070942bf51a8fed654904036594c10afb4bb429e10a4809c828ec0a3b828300afb8bc41d2843a0a3bfe990424106aacfa01d25071d81fa82028f907ab82bab0a3f028b60aae42b730aaac37260a010ac9c1fbd821960b042b6f0a1d8372e9e010adc419e70b0883c530829750c2ab7002bfb267002b200aff0287e0adc3257d92c10b0f000aea029f1141fb20aae02b22) (cond (Nat.blt j 48) 0x429750a5982ce40adfc50a0d96cc807ee018f1062b5d6ea1281061d003f653327b4fe07eb8fdcfe2a1770ec1079f01fb20b38418a30ba85180418ee00ba86404186a00c8655041fb207384d0638470862cc3db0aae50140079fc197b865c21b06147082c10658801aa0f70ac101960c8681518320a04193d0196ea0e8175ba83a04d0ab98e3ba3c906388c06380065ba94a0570edb658042ae3342aab0b64218069db712c13b50eb7658042dd942010b7651807aff69e81965c20b05961086810feb658041965b6ed84a0418b3843dc2b0418b40019686365f0943c21b04186c079949a299370ac1b64dc2b04186e0eb64380400acdc036a1c810a3fc18bb064c9ed0182b061d02cb50a9f91f4292f0b1f818240ed76580444ee07da41e3876da94a05d6ea52815e70aab9cf800065321041cb806899ae82b23076531805fedffddb802a5094163a0a9841e3d315420a0618e486c16b701bcc2b280a2801f7307d801fed0acae18e50ac137c0a8f42b2e76921bc1dd0d941933078d658f70ac1082b2a0a3cc19267a8067fdfd4000da86304036a19c1779a8d965a05ef8a067edc90582ebb65a812cc002afd0abf8186f0a3b49942b2407ccc6dc421090429eb3f3 0x106af82b315fdb95dc4b042e418b20a78429a90b4c02d330ed87180429ab0b284cfc307bc419ed1234a9067b928a9ee54e810b94400629418a7060c418a60b1f82b28062a429ac062c428210a1fc30029f40a7d818b70b2d42d3a0b1f42bf40a6aca141eb26bb082d2c0a6f41af80acb00062ac2bfd1a15370ac10aca829be0a6ec29a30a2f42b260b4b429a66a70b50b1f060a6a9ce1886813001c2d280b4ac18a80afd42c7a0b1dc2c2e2018ff6b7538621a042aef864dc2b06e1b70ac1a5b864a04007b9419e10f72f2132614ca4107ba42d250a75318042c730b1c0007a980194c4414704d9e41a280a7e41fe60b3fc2c710a5ec29714720a731080400b2c002ea1c8106f982ea1d2010b0982ea1c601063f02c6b0ba7658040261d1410a0a21e550e81879321a040324c841fedc329042f02cbe0a29828a706c8c1b3d0b40a13241f900c942305fd01d52074c90dc286c3c29bd061f81921ca86329041fe30086430042190c60167a063fc2aec241eb2066b819bd00c92030447eb538641a0594f086c107ed00831920b050c7082c15f3a8dc43a040964dc2b0418f407a0ae880214c8c15b539f897bd7b8007dfc18bb069c8032195c10ab916c01b41873)))) (cond (Nat.blt j 57) (cond (Nat.blt j 53) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x1854921b0428a60b5802c750adbc2c760a54318042950420107ac41fa52bf25842415ad7be0b687f25d8a41002d6e0adf9cc829350a78029e9069802da60b0a81a760b1c003b6e1010b6883d42b291640a762180402e1d4810a1fc1d230aecc29d8c6011664a6763a5b763a04294c420100187d1460abf070aa068e258b102c10add9ce029b80a85108042b3e738002a70288061e80372510100dc64404031908c10a4062dc2b710739ce9978029b322600a8712055d2ebb262810eba718044ac2ce200371086011000a4f029b81660b5cc2a384614b04630b3882cbf0b1d8881e0a8901ce10a4881877137516420a0400a7bde5bf0a53208056a428394a30a8872e50ca410b5b02d6f0a3f828ff063982c39062b82cbe4a10b2f696d90e81a65b94b0418e3064936ff262810eda658041a3ba5b863a05318a0a8bc18f20639c18f100d864504298c8201516320a043812a6b843a04b340068983843882ca60ea643807abf6da81062a83fa9d60100299086010ace02c03a9d96012c03aa1d010a0a018ac243fa99601758421a069bb61281b84dc2b042ce96e10e81001ef7067cc4a42ce50f082c14746e60a75108042991d029d94601001d701818be0649c1fbf 0x41aaa0a6ac3aa1d6010a0c02cbb07807106addee5d80183406b0a9d01ae678032e600106ef01aad0ace5d88032e1dc10076210041c018291c20a68c4a860a7881d01863064d02cbd1700a6002cb90add02b76102d612fd0a7881c3c0a86218046f7261882410698d7064002b7f0620b2e404e80a5f82be712572e0a6f42b2f060f8192f06a8c2d3d16b76179a0a9a419e9001fac06aa261f086c1b75c21b04edc2a1c42010afe9e925c7082c106d85b971a06617086c10ada43f66160106e882b6a00fed97046c7fb650a4100db94304a078d1ed401d085810afd01e600a6d801d04081b7d964a05907082c10a5bcafe96429042a19060176cba8e96b04182c1372e70b29a9ee50e81242a3676c066d8701bc41a6f066d42bef182be67af07ddc00ade82db90649c2db60b28c2d280780b0f4807de01a741aa3a50c2d6e0adf419f74002950d013b107b802dac642ca707df000a59c1aa1964c20b05d941bb111d9c3a82a1cc60187dc43a0407f251ca82c7e001a713dfa018f90b2804bc50a5882bab6fa065a7b643a0616d90e810abc510a8ac2b3206999c8e1cf70ac10accdd8800adc819eb1429d086010aee41a610abb800a5d45d05fc18b016d0adb42dac) (cond (Nat.blt j 52) 0x1064d828e70aeec2bbc235075f418a20b4f41938064dc2bb910000dba83042cf30b08400670b1e418b996c542a041dac0b8914d41ca20a7ac032d91c10b3b32d0842410a98c1dba0edb4280429350b600762120429ae3a01e3542b2c0e60a4841da60aad82cec53e2829280ab9990b4ec193652752a202da70a8a0bdc036ea141071d02a26071b002a14c8100652130419ec06efc2df70eb86580432201f02eba5d942a05bd8006a841c7c2e52e606fa800a5d02d7da63b42b041bba065ecbb4bb03002e2f0b8b02d7e0b2c86f820abd02d7b0b4a4af00066e01bb81c197b0a3fc28f9065f41c63193f4306790ba0ba41d019f950196f0ec0fea878040065f02aa5a8ed96a061f650a811e60098018a30aa882a78066fc2aa40019260ae946f418a2063b58902a77952c40b04a982aa287dc52a061ce54ac10a9f800b4a01ab70a6e0f060e82cf2081fe306b84187e142be50b8914a82cee0b50b3bc00829ec0c2aa106bcc00af8c2e225280b3b02cc2ced14187c4f1002a3b987c42b042e244ef0b10c2cea0aec0bd8cae9f650a81071a46ec0a5b943a042ce80b400db941076e7f12c11a71b7b8ed96a069fb65a813b80b80adf7abf6e281001f02bea0b3ec2d6b 0x10a2a3613b0ac17b12c2a10c601344002d210a9e828740a2942cbb54a862a042cb106bc00fec64290428380a1b828650a09c18b906ce02da0b5d874a0428710a284027a68f0b0e7261d8e410aae82be40a5c01fa20a7d81ef12a5c986329042b6b07bf42a73c984329042d2f0ba802aa70b998b0b6881b310ba883ee9d6010618c2be6073ded7618e81b5d843a041cf600ed84506d7660e815a100d432506ea350ec10b7fa60f10ac15796230a2ec19660a9982a190a0100293d0ac882b6b0b4a02e790a4a82bed0a9902d7a072a41bfe5f9076ed8841caa002e730b0c41e2f0a2a81e2b0a3d82c2d6a70a5b82e3b0b9f81f750a9f02ea60b2d02d382786273828ef3d00a1f98a428f10b3c42d7e0ad8c2e340b8ae8f250a8106fe82e2c00dca3204fa7c942a043fb68e01365da7e64b0430a6ce9f26168163e63d00369d4a0100da754049f4369486010070b9a02c2607890287f0788028eb074dc2c2267c0a58c2e300b6d01f6a0a9c42e7b0b2a42d6b26db87c64b0661f992c10a3882af7874960b042e6b0b8ef72ba62c10a1bc9dc2ce2075e02e25073ec1bec727a5c942a0400afe82a7c07d9099c2a360b99029d90a010afc42e740a2999b1690ea41880)) (cond (Nat.blt j 55) (cond (Nat.blt j 54) 0x10b9b42ee30b48c2bbf0aad82b6500cba810418cb282ee37e406dec1902afd0aff029b30a8e42cbb0aff81830102c3c0aacc2c730b7a41e74582cae16000a7644042da73ea0b79661884241135101b767620b088282a06084286a3ee0a3801cad742e74002976062bc18663a61f18ec1382ab30b6904acf9c2c2008293707de018b40b3ac287c00ffdead08508803215141b5dc84a041cb20a2ec2e6f54a872a040079d828f1079c81da906bdc2e2612e0b6f41ea20afec28333e776a075c428b90b9b428a9001a6d182eb966b079d428f0079c41da8074d01e603e00bb90f842d7e3ef0b6f41b6c750074cc2e6c0a2a028b87e27697a90a0c82bfa07a84283d0ba5318042e79061f9eb5c843a0761398ac1edc842905fa01d3c074f4006db02aee0afac29a40b2b01821181cb0062d8296a060eaea3196c10aeaaea3192c10aa982d7706d94ee82d38072916242bfb0b9941d2d0ed082daf7330a285dfc28b17bb001e380f8fd962090400b0a02a7f0b6d42a7e0798002a191010a8f82d733b61002a5d48175a864a041d3d0b2a41c75002e623c02e9d501074901fa30b8f456bd081e310ba0bb0f107bec2cbc0add83acd062e84062f42868002da67290a1e018bc 0x69f710e8101d6990e811c9fc9f828e2002eb90b2b42a660aad0aa82ab3060f69cf086c12028e0249f41f2100025d9401202ab10aac002a5cc810c28bd279060e9d6a50e810acc018380a984a94027916d87b643a042dee072941b672a106ddca8c1ba1060d81a6873a621a0419adba6dc2b0400babc2e7106d9054ae0a2dc5a49d400bbf42f234b6064b41a2e0a1e8193f85a643a049c49c828b5001eaf06dc82eed07bd42e284b4975c21b041a2b0a2cc9c000b8882eed0af902c3a4a3001efa0b58c2e370b9ec1eb80b4c420b8842eec0af8c2c394a20020a69c18e0061dc29a80afa0182b0bae02bb80aee42e7b060942ceb0aee82dee66e0b3b5e9c00b1d02abe0bb8020b3b428ef7b90b2d41c670b5ac292906091c8c2ded771075f81e780a4c828b5001ae20aed82f200b9e42efb0608def82dec0ba8828be007c01db50b7d87c81aed065fc2da80b8f029fb1f506ba448c2be20adf02be50b732080428ac0b3abf1950a413f006afc1cb50b8f01efe00db85504306dec1aeb07f9138418fe2b8063ec1d34102e30b7d543a0400b7e02ee3479001b780a2dc1fe10b9ec18fbbafed5a07553b0ac1002ca70b79c1aff0bafea5ee5ac10a60a50b4d42e29) (cond (Nat.blt j 56) 0x1242cf33419a2102bed0da9848041b650f107abd7d139d3982e10c6010b5fc2d79063842da2001ca60b8c1b902f68002f20063e9c0abe81c63062801842d7b1e96dd6e50e8106f9c292206e901aa40afa1d002928070914d49060c870a985180402e14481985c94b041d6d0b8b6547082c1070f421d44201061e5a17a0b5d00a85c21b045f02e260acbc2be0000150c98106ccc91020b8942e24074a42bbe0acb402f2a14ca410b5a41ef30a19800bbc818ec0abb01c3506fb41bee0708c2bbb0b8841c2d5c006a061c4b06cbc2f6d06fb01bed0bb981c220aee951d8868100754230725d50a41ca75429043b6a12010b7ec2ce00709c02a61001ca8542904196b00c9845042d3f0854108042d3f06fdc1c2406e941bee345d42b3d002d2f0a4c5fec1ca90b5d880b5896a42d321b000ba7520418b30ab842d2a06eb81baf063803a190e01069a81bf60aeb825032ab0a3bc006eace06ed4075b643a04a2aa06ecc1a680fe875804000db7650419ea0aea02dee0bc982d3e0aae82d23061a818b9062901bee581bf0502cae0b2b0b00a9652046fc8064fc606fe432a606fe85e8f07af82e7e061f29cf70ac10c00a3981be22a2172065bc1ebc062e08ec2e9cc601 0x1b86d92b07b6484241001ab70b90abd850b6a0187409542180430a5c02b780bb0bde82e680be982b3a0096423041f31063c82ea6069a419260b0f429e2062f400a8f81977064b82a3f063882f6f0b1bc2fb90b68818bc0b6902ea5725060f8006de82e42c6e0b1bc2fb80b4ac2c700bcc418bb065d8192d0095423042ea3723063802f6d94b962a04183b009079ac1a610bdf82d3306ac02d280a8e81973064a82a3b0a7deea7196c1062f42f6aba9c64b042c690bcb018b60a95438042d7b0a94218042e7d6fd060d80edc9869042ce10b2d06a81c360ff0aee02cb50ad9c2cb60b2dc2ce20a9b86ac2af40b5d82cb900ca877041ba8063a82f2c0b01402ea5d8100dba75042d2b0bdd4207e8c2dec0bc901f610b6e82ac0069c02cf536f069c41eb7002a01a6f0b3d0db81eb60b9d818e3073a41a70674069dc2b67783b6d46010afac036e554100b95120440b091aa402a1d5410b5c82e29601b6800b8532042efa0aa0bb8800bbf430b3f02d7900b753205a0b5c82b220b5ac1c6a06406fc02bf00019a7241ae60d206d9186820afbc2e3507185d071882d7c070d42d7d002b3d070841d39071a02b280b8d42f25480060e050abfc1c7a0b5bc2e360b5fc2cf1))) (cond (Nat.blt j 61) (cond (Nat.blt j 59) (cond (Nat.blt j 58) 0x10b0f03fc1d820bffc2ba10738429ac0bdf829ad0a3c41ae2002f750a0a4282b66807ffc29ac0bdf41ae10a3c000acc82bec0acccba02f34001fee0b8dc2f2b0bdbc1fac0b8942ce10aee018cbadc0bbb8ba81a770ba80bb57cc20bbd03d000acc090679c2a7b066d0196b0a9f018ff0beb01c750a9b82f7a0b1d82d2e0bfa9cdc2de2ed9542904307dac1f2107e802a2400d96250418fc0bbe428eb6029a206af1ccdce9cc82eef002ebfdc62109041fe30a6c018ab0f50bdd02ef7b7c543a043dc3e9cd355398ac1bafdc5a0418f10799800a9802d360a68c2ee30bca830bae81e6b077ec1f654f307efc2f724bd0b7a018a60f100c9657042e7d0f310297a0f5001f620dc6218041d2a0c2fbf72c0b6dc2ef00bef41badec95429042e7a07c802d25068e419e90bdb819ec0a5dc00b1a41bac0ad9c2b680648c2db1068e029b70659c19210b4905071c81aa7069b026ea0aa8463332f70a5dc1fb8334002e6b0bdb82b6906ed01aa400dc425041d6000d942504297433b28cf5c9419f4724064b02c70001aa6334ca86429041aa1b5d864a04192c6e400ed865042e65103b75d64b041ef7064a01d3a0678ccd8ce019ef6ff0649c2c6b01bedbd9bf8cdc02a36fe 0x40258f41fb70b8d80361d5010c1fbb0a4b82b7a962c20b04fb42e31073802ca3073a41cf6073d40068e81ce90738c29e7feda9290429e2072fa1da486c1073c829e00befc1c740bf901ce653a961a0428f6961c20b0400bb982ffb0b6842ebd0b68c29e90b8d02e2b002fb3066b41c790aeb41b22073882c7c2b4182fb50b6a42b620aec01ca50aebc1ce5cba92090429bc072e0025880c107399da82835064de507082c173a941a0400f6073a41cea0a6e02f41ce3077d000bfc849829ab0b1ac20a0bc1cf00a0e4382e002fac0b7dc29830b5e42ebe0b8882e2608382d0aebc29ba068b028ff07eb000be8c28370a0e428fd0a3f81a2c07eac00b5e4036e15c162a2029b11c30e0a82fa10a0d42837873ca2b0428fa0669819e8001c290aea819fe0bcb82aef0b9d83066961f718e812635f2072b000679429a0072bc2be6072adcc6482c12fe001f2c0a6e019310ae9819e306684008282e0c29b7065842df90b88800a3fc28f30b8842df80038210baa41c220a5dc2f270b8802e6f0ac941ca10a6a429aa001bbe0a0982ffb0bdc1cf03e0297d0bce02c3d1200770c38200ae881ce20a6b42f7f0a6b828f206b8c02eb0ba8c2f3706ef4282573b0c3dc297c) (cond (Nat.blt j 60) 0x10a294287d643ca1b041c02e6c0b9b400a1c41d320a1ec3870002ba40b0f82ba540f0afa02be90b8c81b3d072d03836073f430e1a82caf0b3b42cb20a7c42dea3e00b4e02b22072d829fc0bbb42fa70778cefcf841a783e2066c02ebc0a7e219770ac15f806ee01b6b002b310baec1bb4072d42cb50bbec30b788383d072cc2b7b129072d01cbd3bf0bfc41cfd065c84f9e08ecc4fc28370029f5073c41d2070286f002a6f081cfa073d029f80a7d14073fc1e30101a7407fa819ac0bc9c00076214041a69081a7207fa04f82f25066a829f232b3af5f3124066b41cb913d1280b6dc1cb00b6d41b6d2a406db8ec000669070be9c500763100419e206693258c4241ca63109042bb90a8b02ebd06de82ee15c0129067843a1cc601072a81cb3073cc4a81cfd126127009e42c3f3605ec0739c00b5f8d0029e7066e42bba070842d7d0bbc43826067f02dac0bba02eee065842dae0a7d0196d0b2a019bd3f2067fc00ea06fec1bfc070d02cf00bee02db90610afdc1802fb30bb902dfc0f000753210510adcc2c2d120072e01cb90add01cee2c2bb80b5ec2e280b6f028ee0befc2fbb0829e50b8cc2eef0e0902daa0bb982eec0b6b029f2065ac2ca6066ecfc019fd 0x106dd02fb20b2e42efa002b3e0e2982f290b2e90a81dff0e1c81b733fb0b2e02e26364073c9a882fe3068d4ff01c2c3fd0a8e01bf506ad02b663fe0bbe000be882fa30aed81fb5075b42bb71a20b39c3f802e54c81382b6f0afa470b2c860e2a41eff0b2e41ff60ca4218042cb007fdbfb690a410b9919f42fbfb86da4b06e17692c10ace19f03f07001ca5069e9ec02faa0adac406db019fa0b2c4cf42ef267b0acdc1a2e06d9c1a2f00dbcdc42f270beed9e82b361a33780bc843e81b6b0709050e28c1ca4069e42cf6ca95329042b690096530059b402a595c1002ff60a2a9ba59de18f28ac10a8b02e18c60106d801a28001a700a7f828a70e1f000af941d26068a01aa30a006cec2aec0b7802de143a0ec0b8981fa206a9c2f62066bc032189c1076d08c01b62702e61064b420bbf81f82cf52c00b7c82c310b7ccb0e0f41fa40a7d8a0bfe02cf40b98c2f2a0b8d82e730b7942de7142a200838790bfc028a40a29829aa0a5a82e74068e02e75067d8197a071001aa2069b82b3f503176b7da63a042b606656620f6073f0006f0730040e1d41a7f071d82a22075a830b9d02b79077f429fd6390a7f8383c0f40bb8d98e1f699281002e690a7b029ed0baf80)) (cond (Nat.blt j 63) (cond (Nat.blt j 62) 0x10e2d02f6c0bce41eff0beadea41ae47b20a8c51842fa006ca000bef06ec2bf0004b81a01bea0e1d028350ba901a333fb063cc2ea9065d42c3b0ab8c2833068d01a36062a02e6d0b6941fe906bb81a520a2d02efd0aa9c2ff10e0d42fb20a1c82eeb0b1fb6e1d924106da0ec02102ba50bd942ae4072d819bf001fe80b2bc032a18811b7002c6f101bb406d982d2f1b60e1e02a600e2e42ba40adc50f42d340bcf01e3242e070d1eb01b687eb0f3068950c02a67839421a041ae60b831080419fd0b4a800beb4ea42ff26b23b0202ce83f57a9070d01b7306dd0fe01c31068c5fb02b2e0adb828e17b9069ac2df1074fedb6a1281ca84329048a44074067d42dd8c601758431a041abf7e033b002a3d005310204fe9ef81ab23641f801ed4037251817e00e87b20e90a8f02b790ad983c82bf37ed0ef081abc06dd9fb019f4068a42d380b5902d29010901a3d4220ade419fd06a801fe30048880af982ca00af9c20bcd42d400b2e42d210bce150add82bf018407fe81a357750c1cf70b8ac1b780b7dd0bc1af42fd0b5842f6c0b5e41a260bdb42fef0a0bc2bbe07eb81a6f0e1cc2b6f973c42b0400e290bd82fab068d02ea8068c9df0bec2df500e8bf2a50a41 0x418a3221002e700acfc2ba2002be50e1d42fa50ac901cf60b9e9f068802c360b3c1306ab82ee40064205041b66421610b042f2a0b1981ce10b8f02e7d0bf982db107ddc2de80e0f838a13c032e1cc10b9b0386d0b88c29a10aba829ea0a4e4c0c2ea607edc2b64063f02cf10abcc2b670bd982deb07aa81e6e0be801e6f0e3901e74a8c942a042e735b65b4001f310b8db25d0424100c97430771f992c1114e1d0681753c61b042f7907afc38bd0e0c400bcb82002e2f063c0297d0a98a16a5ce8107a802e2606a902e270b8b02af30029e2066c4329d4a010a4842f3a062a41e7e0bcec00e39d6e82f610e0ac29bd0e2de1da982c10bde038ec0038a10e2802c680abc02ffb0bda82ca00b38828390aed42c2f062dcc0b76428041b780c1eb30e2f0566e069f880abf5db02e3c0b29bb10c42410e29c506de82cea074fc38391800b8fc38bc07c842e3a0b89818b80abec2f71469975c42b0400a1a42a76102af97680b8e02ca27660e292d76a0e81061801b760b3981d3b0e0d42e0c820101fa11901a3206cac1d610be8c2db00bca42df90bdbc382607aac2dfa4ee0bca018bc062f419280b8d42e21dc6fe4b0587ba0b7fb65f90ac1002d71102ced062c038ba) (cond (Nat.blt j 64) 0x10bebdec82ff9002bee7ee0bee403b6dd01060a82fab1b17a823a0e4e838720b5a838aa0b69c00a4ac3fb6d2010bdcc38670e2ac28e8db42109042f600b7f02cf300b43250560b7d1506ef50941dc20e0b88b804c2ce61839300aed81ca90b7802baa0b1f2597252c10aed02faf0b9dc2cec0b49c38240e3b82bfa0af9c2daa0b1d02fb207aa01caa06ef81bbf0c1be10b4d818ab0b2a12cc1b78063e82da20e4c82e2106f8a1ea54a8107a9019740b4f01928002db087a942a0418ec065c800e088ff81bab0e19d08430beac2d23072c02bf60af8c8b82c700beb818661018200e0c12802a7d879531a042fb107a8c8281da90a4ac18a60b9881f2f01aa42ca70e0b82da90e3f400b4812881cad7fd0baf88ac2faf06fa818630e0b480e2f8506dc5fe818a4076d02ab64a30a0f81c3b070a6df594e8106e9803b619c106e9c1be306ea11d41c6200da8650400be842dae0b8f01eed0b5fc2f6a07ca42db90b6e82dbb063d418a0063d81878953c42b0438f50bff818f65790ac17fb002cfa0e2e038a5073a002590d810e3ac1aec0bec82f3000b6431042e37061f4383e0b6a829a70bfe818ff002eab0ac9028a50648438b50e3f82cf60bcb82ff50ada41ca3 (cond (Nat.blt j 65) 0x10bfec2e6c065a42deb1038e20e6859802cfe5765ee0bba97b000e3d838260bcfc2d3a7c2cb700ca647041868682eef077a02eed076976ea5524100ba85205100a85330438bb0e2f4306df8029d4cc12b02be0038fd0b2a860e4a00369d4410838200e0882ef64f838300cc02e2a073b839786370b3d42cf65e50bb8578c00e081fc42ff50bb802ced34475a921a047fc05ae0b6fc2ffe0b6982ffc0b89ccb40081cea4f507094193c33a5bf6335e10b3c400a2942e240b89801944041651c40b054c5902c1961c40b056c81a7673a961a042ceb0060bba96993b02eb606eceea710ac13bb921c40b042c340bf814ea486810e0a428eb0b1e9d4e90ac106ca82c39078948c1698053a942a041b7b6e901bc419a90e4f8ec03938602f6206da01bf20aad55fc036a50c10bfd4382306eac1820077bb6a7f12c14ec0abbc1e634bc6f2b7ed96a04023c0a2b4286f0ab865aa50a810edb52804032d4841102eaf0668820e5842d710e2e018377ff7bc7ac7be0a0c95882faf01ed0186c0609c182d7f90b0c5ebc1e640a0c5f842fae87da42a0400baa8e902fac08393e06cd0186a0bec4182b7f70bfec2d6b7fa0e4b1eb1f982faf0038b40a5a1487282c10a1a42fe1 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000007f04000023c100000af0400002fc10098763040261d9410edb9680661ee5ac105432180403b72d4100cb96004032e588107654380402e5d94100c976104032618410adb41baf2b40e3bc39280ed0bed0010c8401064a15c01d41c6d0aff82ef20bbcd5b07f828b406ee4387433c13400cb627041bf207ef0393e061bc2d250b0d838270b5fc28f60b1c8fcccfc18717ff0b3b02f2666c5210bcf4b0b9a82c3f0e0a822a40a3d428b70aca42cbf0b7a41c801af0e6982dba073fc1eff241878061902c600619d8c42ff80b1981cf5082df3076bc1ca8077c838e3001eae11fb02da787a653a042f24064073801df0072a838e176900db865041d3c074f41d3e001d27082f22061077b94b41f24378001d82f220e87218042d2087ed96a04dc14a8006f9d4882ffc)))))))

theorem ok : empty (outer blk 66 700 67 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 66 700 67 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,false)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1006421104019084c10b96418065b2952810ab0ac00ca967042b3298c82410ba96380436a58e0111b0790af0680770aedba950904198291b87a954a05b79c002b42b81f03b698e01a6dc54a042e990601141c13072cba6509050073381d61e994e8107806373a642a0400a4a87b96b04d0a87428069ee58e810a51c54407940740750edb838041d41d82e1c8601282801ac28428960780ed8738041e0d06c87a963a0429cc860106c0eda878069ee10e81a8dc54a043b6e9e010ba8428041d800fedb78041d4e07436df658e810b732180661cc82410dc8738042ea1ce0106787a962a0419c1a41a004524c02e10d015166070edb87806e3658e81b8dc54a07b659424106a0fed9880403e1ee58e814021cc860106645279f4d45560261c8424100732100401cc84810dc87280661cc4241442a0c86010b8321806a2e58e8100b873404372ea201db87609072e9d82410fedb88042e9d0a015ffb728241a7dc54a04d3836a58a0173a962a07fb6a42410eda73804083b962a04372e0e01cb87609042e1d0a0187ca54a07b72942410dca988072a59424183a962a04372a0e01ca87609042ea1ca01badc98a043fb6ea01fedc50907b7f2628187dc54a043b61ca01 0x138f087421804210c860174a952a041b42e9d0e01004ac3f41884a828049261d4c24112507532180402dd4d010b8421806614c824124032595410641630765218042e43b325484241cba950905384a952a0510ba843804f98432090400b965380429b194c824107ab7dc65a06e3719681243b6dd20174b853a0400fedb48043984903cc0372d08100dcb8004483b65d82412c3cc3943903bc1f1507107432180661d0c2410ba8748043721d201242dca062b7da93a072a4c824112a066064b8ca65a041842e150601547321a0400bc0bd0be0f30b87318044a76a1d82410ef0feda880418261d082410b874380402e1d101101b3259482410be437652a047140a65430904185d0b84318042d0c8601b4ca83a06d3658e81b4d873a06d365ce81b4dc73a07b6588241ed8760906a5cc8241c97320904025cc4c173c541a043c43fb612010dc9758065d504241eda960906136a4e810b87548072a4c424187ca65a04372a5e01edca6090400b742180401d0c801b7d964a05950c824107f300984210904010c8401654310906550c4241a54310907150c42419843109040150c4c10a76548042e595201965310907f2594241c9651090509d946816325884241) (cond (Nat.blt j 3) 0x146d76a4281541a90b061daa42c10c7946e06ac1d003b6e1011b90721721f007e783ac7c9700217d17f1ed407b911ef1f04c5c5d0ea1f10e7005c85ec6b45b05bc5d87b02e82e42e1c0ab0aa085e46985e05e83cc01ededafc9b045cc5c400aa12f00654310449c48f2590c24112534b2879d34802a180c102597282c1876ca0b044a42c83f82c02bc00fe076421807259082412c7804faa2e592810edba48045a292e58e81a7b964a04290c86010a74218043d41e42cc4802a10c6010a87438044850dd94681005f82ea18e0100a8761045f9200c854007b150c241c543209041f41842c81f9d2e58e81501f81fc1d551ae0a71a600ca84205d5450f51aa1a90eca988045ec03b295c1075167d96ea5b042bc00aac654309045139103806901ecb07a482e940a200eda84042ec80ed8748053002ec1e42e41e81ec01360c1b85801f81c42d82aed36a4e810af0760b317f3c2ec2dc2e400c5c45f852cc34e1280b63c006a1a5fedc609045bc3715060117bca9760905313013217e0dca84804b0e500c6543042e4e84b963a04b0dcb848072ea58241fca9609045c02ea5d601edfca8a065d50c2410fb0a987dc65a040381c45c0f0e787a964a0612a58e81 0x13e1dad42c140684900c9623045ec90b96218051ed62109048b96983d62b042ea60e0100032d40c1071543760b042e5d5201606d05b43946b46a46b04e83f82d05bc4ec3c82c90ee582810691240b000c9603041d4f0a87548045f47a419889ee3725e810e900edc6507b7188241225130ed63209065cf18ac116bed97509047fc036a6001d98420906a1358ec10ba9848043eea1201bafed9a040500372610123d12c12b171da87509061d6982c1ca87509061ea5968116f23312a0e0082e03883902c801201300b4168037259424117e00c9653043b81884c41cbb7194241c954309045e03b403721941987dc6b043b040f91be1fc2321eb300372e8811e91621be133186fc4c48c0782950c8241307847804a469089c3ac8a06848a48a802301fb22800ca957048a32950c24117e17f063184fb261d424155f1a9a87dc6b046bc7c83b6a0e011f00e583a952a047b40b87dc6b047883b6e1201607882a46a42d41d50c9d82c122806d1a21ec0edba88042fee9f71ac173a952a042cc7cc7bc0008760307261d8241d98760904025d80c100c760307b71d8241edc860907b72582410dc984804372616019854309051344f725950e410f00765418044e0029d80c1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x42e82ec2f02f400097503061da542c10ab0aa01e00a5305040295014100a650104029940c100a75030402a1404100a85030402a540c10a5321804029d4d8100a7546049c89f051b42ed1b5106b48c86b88ac89c29d0c6011ec1b807f43ba80a041b83cc9a0ba82b43b42801f000610b50f61730b622e203a0000fedc504b22f7c026195c10b217f0f31e2009653705e16f0f10b2fec6509048a45f82ea54e012e50ba754804369d52010ea854806a1fb1ac10ee0beda7ec6b045e41d04842e02d0488b844909884b82ecb886e0017e22317f1f81231be12143ba50a041c03feeb71968107013a001a802d4c14100b65010402dd404100b85010402e940410b532180402dcc14100b74050402e0c1410edb808043b6e820123e27423f185c07d45c4c1ee1ea3c6c05f018c1902e00319418107113fb71da41fedc869044ac1f029c6f84d9e1ba0ae0af0e81b60b60b75039001731741c00097650042da597142c11320b76548041c402dd80c1005987ac59e994c8241d653209047886f83fb596010b74318046883d0c860116d52d0f142c1b43ca0b06d0f182c1b4c873a050fee82810a4edc876905d0c6b0490c1a807c07d07e0a11a40a40a5854973b042c40073 0x400b9650804c9d94281437650a0489ccacbf48e9cd98730904ca5ce194281873950b046ed0c9942c132000c9503042e590e01fc96409072590424118da0da6e1b716c10ed8638042e19060186dc54a0402ee2fb2efed964090407001d4c1410076501047c891fe2a31ff0ba0bb2782291ed1a323e22a1ae438750a046810edd42810ef0dcb748047fe61f196c117cb7ca65a047ec3b4584ce06dc89aa1f596c10ff00a9603043fc9b089ccc0012027d1211ee1622310096503042b45c44844889e47b848c4907bcd06e33632107132e12832f1292a62a716b12e1c62f12e3c98730904ae04f4ccc59cae8885ceea02817c7fc02a180411fd432860b046807b8ae402bf2f60cbd0017112c17217417e208a092273312ab004b0a844b44983ae9ce011241232be32cba8ec6b07261942410a865480401f02b52f33292e21230f92e12b622b2b72292b80fa432750b04ae0887261d02412fe3262b8874a50b049e8bf8784bfc9dcc8002ce00853050402194041008750304214c86010087536044840150c9c12bb0b00b10b423027c0fc081dd60e83401be2631bf2386542109046b07f46810ee142810af0f71b21bf0b01240b217a0b32251e30b52200b72b50b80b9) (cond (Nat.blt j 7) 0x100b96340552e58e810edb638042e4c86010dcb548043b6d52015c01cc414100732050401d0c04100743030401d8c0413a3007431604dfcda0dc401d0c9810662ad37d008743404029d8d0100b743404190be48bb550c8241e543209049ecdc8cfc1ae61f552c1321872950b061ca582c12720612b507116e27327408d98dccd9d737207207000ee88dd5b7dc54a043b6dc60171b640a04306c728650a041b41c01bc1b81c8edc1cc1c402fb1f006000806244020c81410084303040218c041008730304dc8dcc8f86c002a1cd013742e800a876304bc85e0994aa0bd01e44947a45e499869c99cddceb8de4e98e9cbf8bfc69878c0006410504019500410b96408040190c4016192e9e543109048fcd8ccd5a71ced9028176db7152813a633133e332d96e54b040987640905106300741050401d0814100743050401d900410b97408049a00261d1c12b69543209045b07a88e4afcb805988cfb7259641275ec9650904b801943c46d45948c859c5a08cc532536337900fedb404cc45c85a05d8cc050feba7804c905baec98a04c90c94c98c9cdb4ba88c429cb9cdb8dc0dbc037636136e36f2e62e71ab16e0b874180661f152c13763752f62ef2f72301a8 0x127d2b82a547a46706436847436d4782fb36e2fc3a484a973a04022b3aa00987570419c8e8c88cb106dd42812ef32e0edb41807b63d96c1b4d853a04023e32b27f36e1ae3ba2af1af3b732c43f27132d46c46d3e43e574a963a04bfcaa03b69d2010eba748043b6a12011602653f433ca7d953a06ebb66281fed95090403320f436d0feba4804223542223642323900eba99508241c6542090759508241140410aa5828122300ba963040b4dc93a07b24c824100c9323041849428750a0433f94331f43fa18d9c7c07ccd88eec7e4fdc7e87eea1370ec11fc1fd1fe00db402e1d501754963b05509d82c136623b23c2633f2854963b04c88ca8cf0cacd8400fe2601fa0e2842960b04c90c8cda43fc7f44807f8dacc990bc0b4dc63a048bbb18c4241364875963b04af2d35d4e8100d8742075fb196810fed748040c96310905c00632100590b76218046d57546d258b0c2c1531630b04780014c84012e032236c542630b041d5086010b5421805d6e592810edb75806ddb70ec1fedc30907b70c82410fedb5805930c8681b5dc64a0400054303040150c14114018c8141006530304500765340409876309041d8c8601986320907258c8241cb63209042e58c601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4bc8ab92d0ac1084a88ff022ad2d1d52c4f0001d50d41541760b054c9d82c11f422685b963a0696e58e813e40ba5418042e952a58a810ba9858042b402a008754180765f996c1e6541090402a6ed987690661370ec10ac2a72a82a900ac840105d942811761724a14a0011f0ac11f4acc018015080c1431520b050c9482c13fd0600bc0bd0610f42ff0b50f03200064203042d43b50b02f4a26a0be0b62690b70bf2770e00e10e20e30e4008006210504018c80c10065203043a4dd001d949010076536042cd4dd886810261d882414c2f001cc804100732030401d0804100742030401d88041543720b043b11b10d50f84c04d001d95181007643604de43b83bc4cc2f0fa09fcbf43c43cbd50c824136b13b0f20bd3f242c2783651343a84363664ac36736a090e51990e84a919459458c0fedc6590471611633f9c96f54b07fb7296414a2a96c54b04fe90b02ea1c6012bc871950b044f401711fd0f200010c4141004320504efc190c860136c3302e63a1987643904afcb80fb41d02cc2d0bc21d258ec13222e20b507c3633b632327a3352e10ba42180509d94281648c4a9402594041486d47c0be8da89ac9d8a3e1556f65420904cf4cf830620633a8 0x153a014c4dc14c8dc438cfe401c840414240b3004320304014400987450661d042410f3310f0f810bc89c3b4046946a0ab3b946c46f23c3b50fe3b33b20001d8418100762060401d8c181007650404db09ccde42a401d080810086306040298c0410043201061d254ac10084302040290c0810074302043c4e98e9404a74a047c47f42d3f13a746213f3b20e43e53a542643033d3a4248501b44a4612846f3e033108d90dfcdb15854b84ad0bd4ed0d14fcf890d4f8d1ac3a4006d06e00b5412050c8ab03ac4a6d7658e81543b66160100d8a58b182c106600bb45013d4cd13d8ee0bb9ccb182c141b960a050f438c01e44683d047d95042411fd469535fedca69050894b8bf2a5f196c10f20ba974805d06582c12e63b03f40ba003c43cc4cd95370ec1606f479875439043d83d50f050fed9580539e55370ec13300b95418058010c5532d3f533542f0f44343fd3fe00af001d5048143ac6541090699504241743da61f596c11ed0f200dc986052f9490af4fcda3f24384292ec1ee00a875304388fef69f996c1b4da73a0474b03b7b7dc95a0655318ac10ba9548076a7996c13793ee932a60b053d90c80732960b05cca982c12e242f3ea4f3012d13ba1ee59681) (cond (Nat.blt j 11) 0x11e25ae1e3d97ec6b053e021bb4e75214fd014906fc7892d129c032bfedc96904d90d941b0010840410b54108041f12e91f90d10fc5c51c90c92cd2f4fa90c4346d3be3e90eb874805b4ae2003a1932c60b06e3724e81badc93a056b82e8c860150caa582813761a60035754ba4f81b6451ed1f00214c8c14a5015d16ad6a4f4f60b87538046ad3c53b420f13e64215e35b04b15bd5e146446516b00b8ccbed7660e81b5dc83a06d761ce81c983209060cb282c1fed876904f9d6f16a46982ea152015b50ed85480616a5ce814aaa97dc6b06176a4e81006991ad1e0ccc9f91853a9e5b642f0a3832960b0528d6bcdf6a1f196c143b43d00dfd012a4c1d94c6013a250226427f161015b9582df724e8153e932c50b064cb282c1fed9659056bd5e803b66101b7dc53a05695093f14c424147b87da93a0765bf16c1a96dc5b07aff6628152b13e47413b00194dc50f8ec802594d410fb07654080401d951014e7076530804dc4015040410053201053a11ed0e50e8b44e0764308048dc3fc0190c481008643005736e3ec0f11eb4eb22b0f4edcf54b046d82e1cc2010f30dc9838053fd5cd3e43cd48d3b13f95e4ec14810dcebc8c50c7142c1832950b06a3710e81 0x41f8aed898a9d7ed7e869cba8c8cc94056556856c22c56e22e1a626e217650a04c5d942815ec0b97318054f80261cdc1987dc3b05762053456ded93209052e97e2a1f64ec1ea53209054eed3294e81eda9659052f54ca4ca942c163a639017ed0e97f10b0bc402ef4ff5a400b9654055f15e15ed4a53b54f88ec7807f95804b87fc8801c09804bcef0fdc1abb71842413f5edc6309050a0f5f7b87ca6b04fc6e1f596c162f5f63f453e2d7cd228333a5059c5bc2e5d4e01004462708841f6a1758ec107e52eeda9769052c54984e92a01840077985c63b05520c86810a985480405f66305f4073005a05a459cfbd6b4fc450a8753804513c13e361005431166129987d63b045985901a8fb16a84e8fb952a1ce8133e0fba548044e805e3126b4d983a053dc63bb53a1f82f04bd628372d4c82413a4e653209053d14e84f0fb8490bc14ac7953f84944984b16d402dd4d81126954c61b0449c4a12813d44a51dd0004bc7ad3ddd5370ec15305b21700fed758054ad7a14997993b3b65c8241d97ea6b041ac1884b42e5c8601ea63209050a17f43fb262012fded7210906d3298e811e406000a85350616a58e81a83d72b060ca982c13bffeca609053991a003e43ef)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x419ddb6a4e8152d67da86dc2b06a1770ec115bd19fa9dae4ec1a75b93b058dc29d5060106b00c1362d3f91a82fddaea0e81da832090402f167a6b86ee6a700dcb72076e1d8e416ebed976390582cab0ab42983beddb64ec1b75d93b07fb0c82414619865439041802ea196010b7541806a1bb0ec11b60ea8758043721d601450700874932b061e4c86815f60dc8718048e2dd370ec1b74ca3b04af80328c8c1964c32b0589d599928c868100a962306a5b0cac187ca64a07b7298a416ae016b9688d856861db28ec1876a93b04c876932b05d24c8681849321a04a9ad765d2810b8410804ab4aa905d882812ae854932b056c65970cac1b8d965a057b95ed518c8681015dc02a4c8c167fedca3290400b9630804ad42e58ca0100976330402618cc100b963204ac8acc018c4041006320104ac8accad0ad661d842411e70ab56362866667c56400dcb8204ddc987690528bb7258a41320edc9769054e16f56c958d5e07ead3260e81b4c973a04384025cc9c117b638721960b058c18e58bd5857d98988c86988f425283742631a25a5566567014ca582c106cb4c953a07727996c101143a47b0eb0ec0ee076532804014c40410ee5683821ef5382b02b10fa1ec2b2 0x13773ab062063876943b056dc0194c4c100653230569969c0250c8c12fd3760ee0670043212058d16e937300b87108041c81cc01d84081719320a04f8802e1040107137707231cc02b465a35a4415320a043a801d0400174b410a0402e1d181001b84d5458c82810b85108042e544201b8d975a04025d45c1016142cc38d870c82816b86b000c64150440e336f17c01507e595edccd706dfedc329042bc2fdad586ad416320a04381a0000c8410100321060438403258cc100c963507b7258e4133637133736f0863218053acdb4dacaa3261d8e41d98763907b7218e41008653104d994c98c2c157300754310558d5910c54c2c1005321204ae59d57c55dc1affb718e415429e164c868107832d372e1d8e4106a0dcb858055983b61c6015ccd0cd4cac1e82a89d61ee5928185b964a059d88e821d082010854218042a098c21504201754932b042898e82e5d0601974c32b0406bf00b87120402e1c50137200b851004c9c3b6d460132806d07d6730b96518059a8ca5970c868107d3295e75f632107a032e4c8241932c20b07f24c82412e2172876b93b07fb7082417203206ea6b3876dc3b06e1b70ec16f500ed874043b61d6010b86218057a43b5d96011ea) (cond (Nat.blt j 15) 0x101cc9ccdc9d39801d904813dc9402a1d08100ba984041835ba8dc6b043ee9d201bafec9a072618ca41529bafed8a042a18c60100d86320726194641963c51b0761bb16c107ffec5109040a87d96b05c801a72594ca412a7276141dda6dc07a6e17886fd0600620da984804189806f17b0608105d8c281062963a20b04000321000410c8420165bf802594841c965219041d484201435210a072a1d4a41875a92b042e10c201200372a541ca96529059eadf6a5a814bb6a4864184a953a054e48428101fb4032a5881edca2190658e886c100031484c1953c21b0658f086c17da9a125486810076312041d8c42016bf76487a953a04029948c1eda95290436a5920139effb7288241edca529054c6882c187ca53a0400653208041d4c820105321080659728ec1875a63b061d6a4ec1280298c8c148c1364decf2a58ca41019063210804018c81013e10780793b60edb76ca3b0593bf7b476e00dc32505fed9653907b7084241076410806597086c1964c21b041d9442016e70053100042dd04201ed93109061d24c6c16770f9cba9329044902ea59201124ca9653905e8000b93208043d4024c8501769321a04394ed80258c4c1060062009632304ddc1d8c8201 0x1060c95d54c01834063994a403259141061dc1874c942109061ce50ac101c89fea19254ac1b7d864a05fe81b42a190e010b86438042ad5e818700fba87805ce1946810b7310806df590e811c036a1941a64dc2b042e990e01bafed6a06ebfb1a8120700036a1c810fda878041b36bfb268100ed86507fb084241d64ec2b0400a67a5143f5da3b148424100dca25040255094106291ffc3ccb0b4002a02a438580b725ff82ccafec5219041a4ab54dc000dc9360403718c410f300d9325041b4188806873eedc5209051f82d803714d010f20a10a20ba442c32a58c6410ab101e9fd9de76a7b16c1fec531904180a914b80060c0c001fdde480eded92109042c61d2486c10b33bc0764318044874953b07254c42412e70721240e90ee0eb7b201d8d7dc47b1001d81e862f90b74308072590ca417ae01772d0a60e3072073642af2550ca41987432905ce194a81c987329061ce54ac107c720273ed95219041d7fb148241a7d954a061f6552810dca878043fb69e010fed878076bb2628172df6a1a81632a18ca4100186343261d0e41493c54e9cb9457b7150e41ec543290726194a41074ba8dc5b0540765208042b4ec985209041cc842010fba73805cea14a81)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x10054211043a818aa4c19391a81691420f7180137060dbb6a4ca41178874a93b0418b1060a03ac0064ec4a03f58cc0063b01f8b0e20609c3e49fc45300e33a913417d1e6a75dc3b046bc3c9d218c6810f30f50f4005bc010c400116b1ac1a60bc748621a042e995c02ea1981542e9952010efa65d92b043b43fb69a0101ff1f88e0bf0bd0b74711681651a0a95dc2b050c83f870a1c987429047061988000372a5c10a200dca2304036a49810ae0070b60b046a16113e07bd95ec2b042fadf6552810be0e056a0e10e206d0e32b2a190a41d86ec2b0436190e010018715bc009864304183c0ac3959518c0190c441ca86529041984d42e195201738621a045bae1b70ac100381ed91900194c80107912e06f443e83ec3842cc842010762108044c66150ca410a70a81260787aa1201220b01818aa242a82a42966190ca412fc87d964a042ea192010aa0afca86219043a840018f30e00b65a20b8c986219057a82cc2eacf618a810b80e70e20018a23360a20a30a12f5ed95209076a5482415aa0a30a44429e1aa55281da8ec5b042a00060d84ede9818001948581060009532504e9403b19541063881c04c5ed03c82060807060894c8182a07506f0315084241 0x468868c3f41924543c21b04037149810f90ff013e9566e00dc982043f726201066f41977065bd4e171701320b73208057fedf725281943c52b06df650e812003fb1541dc6fe5b04ef2df719281643c52b059bbb2590a416327f4e542109040fe5210907f950ca41d94e52b058b61e5086810b9642805085942c1005ac5b041419650018a4061e018a7066a991aa062b5394d84192d987c52b0449c3fa61f716c1d96ec5b041961009949980258c9c15681ef987632907b258ca41963c52b0658f28ac1edc632905dbddc1dfc193a6bfed96329043e5f0087647041878061e4186d0fb8748058ac59c7060dd394187a1b0305f47b418e8060e03c83cc01d88481863952b041975063fad3618e811e31a408186816516716867216b170005ca1ea54a81061c03e401787418650a300fba84045bc5b8186e0ecb76dc2b04196f1be17fa93dc2b041986ec182916e3f43e3172062fd0dd88681342d0c8201b4d653a04a1a91a61438cdd85803844cc02ea59810727ae3f69a81eda6529040da9ec2b07597b0ac1865a92b06e3fb5a8106b014f83c45fc684183e003d801d0c8c1b43dc2b051a02d0c4201ba9dc2b054e61cea4ac1179060e00066006542604584588183c) (cond (Nat.blt j 19) 0x41a3b7018fb063f01f53f47d15067c86d803714841580066943105066a819771c01c19a4b7d965a041825543621b0402dd5101ca96219041972874962b0400609018f10619479dec82ce1e995281066b019e5487ef2a5482414f2065b8a065c06d32a590a41ba9dc5b0419a6005b82a16b429c0dcae54b041a2a965a50b05086942c13e687ca42a0419b100186d0659659314ac10659801a1dcaec5b0550f28ac106886dfb15281a54210904193f00192220025948c123f5660e816b22f22e067fc8d498e1ce886c1543a21b0419fb066d002c02594941965c92b0488818fc965ca2b07b7194a410e47ee063b0186a066c019b85a1ed965290419ab1a8065a0553e163873921b043fc032484c11a026bb86d92b045c03f06c83ec01a01a3006f018b256006f57b06390f1be0ff120b3dc92a04300d9655041b1a959067d819b0066a04a06a403ae9f65ac1b3d962a07b2588641962ca1b047060f419a31a41a387d963a04684032548413f41a91681e50ff0fc1a71f7edca1090432a55201952a10b040067ac3e59e86ac006294014840414a5064c8b00dc96104197654d963a0419760fed548045e7b5484241062ec1977007431206eb6a62810678fb261da41671 0x419ee74d952a05d3658a811a7065bc19ff06adc196e771068e219770ac10b81b61b5182e807611c9d97cc2c82bbf2594a411f7067f3fb654a4106acc99ddb4036e1d81068cc2d06cbfb6486410b5865d92b046bc0066a019660659d5a08fc280801e7b07c294798180187d50842410609019f006106273906594b068e48f41a3b06a8988c1aa40672b4309493141aad068b89861f72528163f1e677687d942a050fc2a1c86010019ee5fe0fb0fa0088ff148424106aa003f255410689c1aa603f258ca4112006a907fc1a2506a9406e3068b9ba83fc7f80067f402a1d0c1067cc192b06998187cba7c54b07fb6a56411b81b900943250481f9069f43e8031940c1068a03b658e01067ad0c01a28ed9f54b0520ba721805cea50a81a7d942a041a6700186a77152810ba94380400fedb38041938068ec1a716fab87d96b04186039085482c177395421090419c6a0015084c1d542109042e419b07e5066c4371952010dc95480419240e4067dc1a200a0067e01a2e066faa1f152c11fb067e41a60189c01a651419baba9d54b0419bb83a942a05086542c1012068fc0068f49c920018a210182e063ec186f1f10669def02f4f9019f007c061067c43fadce0107c10b)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1337fec965904bac1aa1062d835d9520100db765041fc6d82e86e46e81aa5fedc52907fb728a4106cc8e84d88196f1df9de881b3b0eb743805deadfb65a81b7ed86a041ae40a40aa863d92b0618f70ac12f72b7001e01a7417236a07b2a41beb64dc2b046d96068b419eb067b17b610e54ac1270069a09c48a81a6a0782bd87ed96a043ad90e012712700e872180403ae5901068a8ed96a043aa10e01261ed90e8106336a2e552810c1aaf7c036a19c1649c09c40069ee1e990e81da9fc5b049b7aff69a81003ae1ce010fe8738061ee54a8100feb8407ae7f16c100014841412bf639521a06d9770ac11eb87b654a057ec1a6d06ab81a7f1c1afb2c1a7c0ea87380402a1cc812adeafc98a043fa9ce011eda7ed96a0401e52b4064e41a2a7eaa7b654a047ac8e41a7b1eaa65dc2b046d86f87baed96a04006bc4b731b73dc2b0479c29cc82011e5a7b653a041a7506bad4c43aea1e012baebf26c10b85218043fae1e0100b865606e3b65a81008a9ce1486811e6b85dc2b06a1770ac11e50eb85480549878baff2628176b341fc03ae9d81a7ed86a04043e069a81901a6b2ff150ca41067f43ec03f19541ed9fc5b0571fffedc21907b5ff1ac126e1b10ed7438048 0x418c193207b233012d05ec0194c4410b753180426a8793c918404f41851c9e54c50b41bae20680ff41b2246f0003721c012bd87d965a061d328ec10ba8758061d28cac127352b42706ea02ea59601ca9643904006395197fb258e414ef874dc3b0402dd90010fa0edb6480514e2066d05ac3b659601101ba94ae1d9e418d2a938ccae58f082c1541630b04ca8fe80123fc9642907f248424106bbcc9d0f0fdc04a80ed8658059c92f13e43fc7fc1b41a01b793e80659c36a59601066d41b25a8d965a043067801b7d5e3067a5521886814a80292e18e81a4b753a049f661d4ca412644243ee0019a50076542041abb063c01abc777068bde941a310f61f6068c01b797c1b703bf3a0066b5222307e23b0eb6548041afc13255042413ea26027827600eb864043842d5f1c0009854104800fed93045004310204f95d214868123a0ad0ae2720af5b42700b07fa0bc0feb748042c02c407622f55bb3663af3f81cf8852f223563f6484241600543b6552010eb75480654f70ac1b75dc3b04ea4000dc92604ed0ba05a8f2ea0eb74180400054323040150c9412f0428007543305aa14a1ac8021d510176d6e81662670054315043b418770b3065f43fc1929067d8196a) (cond (Nat.blt j 23) 0x1070c019630a74108042b8ec8be03888cc3e5d2e18e810018f23e9c654329041af5002e9ff81cd0444a7b965a041bb10709cf9b2610ca4106bc805350a75318052c02b4053f22e1370ac106c88606bd4c32bc985439055601c2474ba83a04289148a803a41bfa4690a3067a01a3706e9df96a0f70ac139060c8281015dc5f49f43981bf74660a0067941a3406e902854a598c28800b946c3a1fed9209050c261f086c10650b853180402150c41141d504201571854921b045d89d98f02fea1764ec106fbd0f81e019bd068b01b7c02106482c10ba841806a1364ec1141bf4073864dc3b0422700b906fa90e41cc19b80689c1b7700218c82014a94f4062b0016d06c4a806cec05210ab0643208041d0c82010a43208049e11c0010c8501004320405da5da8dbce981a274a726300953270419f17a900c9325041b306c5d81aad7e906ec01be60fed968045d819b506f9002ea1d810ba765804a06ca0026194c11a54fd0869c1afb5276b44ca990e94f5553e1ad06eec006be0e37a1d0bad5370ec1117c90d54e4d948f48fd790cd4506ee499b2a484241863a92b0402a719ec803612a71e12b732d001dd0a8cfcfbcd8044300019a5069c819e60679c1d950a01 0x1524438651a041b69065a15ff2a54424107122bca64329041c631f5b8da64a0613654681620001bfd06ff01ae10d5e802ea1c0127e06ff85c49d805a100b8732041c2c070baa3658e810ba831804706d8c5d87daa1b656c1105850a42aa10e486c1831920b055016b47850e188681180a8d964a06a36552812721ee1e5879521a047e40380210c481318520a050e194a8106dd0057406ce01bbd0b70fd9658043c41aaffed932905fdc036e4cc13ef754b93b044d9df41c2956c5ec06a0640629818a80618c183d7f600b8546041b270b85428043721520106cf01975f654329041b26741bf9071bdad43ccd067ec8d01d0c4201101c716b5201d87962ca0b041c3a0719f2a5882410ef068d01aa306fcc04bf2588241fc63109054c5882c107085d963a059c2a1718ec1853ca2b05ab01aee12efca9629041c3e001bae843962b0550e58ac184d962a0437210e0106bf43b610e0184a962a041c60edfa98a05fec03ea594100fc96505cf7e9884241fc621090613298a81a84c62b040372994106af81c2fca9f65b04006ece9ee1528106ee0196873b962a047d81b7c00ab01b7b0065211047d05a01b6d069bc182c008542104c1c1c2e601bb85a8206b8029d5101))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41cfb4b9072981cbf2a596410e106ea438c037306cfc1877276001d21066ec6071a43b82f5006ef03841cba0bf072d0437206cf8025908012f7438274071b0a981876073dcae81c70072881b3406ccc1ca4066d50821950b04d0002590941741bb143536f069cc1b370739c1cf42b7071b41ba706cc0006a94e141c0d49a06ecc2881bb40bc081cf307399d0ad060f00071a0b902b41a41c665e8060ec9d729904241072b48fc1b213654a8106300da41b354312ef26c432071909fa1b650a81061b4036e50c10086212041cec73b942a042ea086012ad087320806a3650a81071841c7306c941c750019053884b106e9c1ba8281ce72b9796f46d49a81ca3066a48d57d89014f5bf8010840c1006421404184036a58c100da9610402a595410fda9880481d2a81ba006e8430738165d6d86b898c1c7c066888b97be1b654a81006b4183d072c4928c5b4fda520904a071e6e1b696c1317ae1b714a8100b893a46a41cba003072e53a0f341a16bc1bbf071d6e3659281006981836072a8afe59328ac196ca52a041b75064065d16afe9484241521ca0b041f190f28ac1071bbb73e96c184dc52a06e37192810b842080400708f2a5946414bbca9641906a5b14ac1 0x1065ecbc81d6c2eb3eb073d93fc8d0a86e7715281a7b943a0406eb065f819330fd963804bc018eb06a9019a1070d002550d41654cc036ea4410649423ba06e99289284af528c19f52ef075981d01cf0076073989ec014bdc036ea0410be0ff261da412b30758d49c1ced0600738d3d81ce9001b790c4072b40073dc1b74073f58c5707394cd962292a907594a9c02f26390ba0e21c012f06643a962a049cc9072fa93658a810739c1d3d2661f192c10638319084241001ca70939ccbd38488892019f606fd11f41bf547a00222a13406fd01d3906fcc1ce306df81a6f2070002a10c8106dfc3b690e0114406fc01bf17f206df41b7b073801d36bad964a0419e4062e49ee93654a8127c001c2f4f53f9061d01d36072f419f0072cca9c44b8338010d01a2aba8d96b041cbb072c41cb74e2070b418720a7310804cd50cc798cdc006cb5dd41b7b00dba7504844032a6081066f04a11a09cc1beb06db49d4036e544187b954a041ce1b8d954a041be1082843b81c750018c1aaa5bf16c14ec0ed2f30eb4c00ee071bc9df25be96c1c96fc5b053a41bbf06c2a2fc95209047d43981be218be4de419bd5f4fc64329041cb907d06f06eeaa1314ac184ca52a04187a) (cond (Nat.blt j 27) 0x61d2e4ec1075d8227d6302765f4566060bc6d56e99b002e732da4b653a053816e13899a92a86cc026553086c1325b93dc2b06992e4ec1a74b93b043b6992011462e92e44a40ea654805b8c03aa1901009941843fa9d2010ea741804afd4e49981af4cb9210906a16e4ac1015832d50ca4153e00643210419220679ccb90b41be5074d532bc0ed9648041822694e94d0633f127155c41c67741c686b14ed5600ed8648053b8b84036e19c107b27b074d69ed90e81001ca53a546f063a81d335e1556f852f2003b6e1a01074f402ea19c107c0c1ca23a20639ee5770ac15bd5f55ba015a01c3e532e548241db5210904bfda9938a992d4ac1db9fc5b053883a990e012752a90fea878049dbabf6da8126d002074c81c81c4bb4b90de0be41c3600cb59d03d43f42a1086010d49c207490506efc1ab0001d7943f065068a05d01c33063f4afc18c1c342e1064066013fc3074881d78565c986429052e40141c72372062dcb9d6b81ad6ae9ee552812be06ef03a9d0e0100a7434051981901d764762b74772e1475014d81c2c00c5203041c2c6752625241702a6073e400764208050c0f8c1baf004320205094c8281062b41c270065325052a129c1c27065e12a419fb 0x12b9263084320804dd19f08b14071892e13c0d881db233d067c08b53e5920c868133b00a8640041c802b82e0061b840d6c0267863c67b061dd9e5889ad002e10606b3734678401c3e4b4076b93b00073c8197a5b363e5ad0659c063a36e081c3c4f7075e8192833c076b0cf4d94cfdb36152701195da92a05494998dc4606b8001ae37321ba81cee065d81cb752b5b15fc061a03e41871072e40210c8410caf99c489d8d98d58e419621a05a817d5aea8d953a058f12070dc00d1070d98ecc356b1484f5a65e136d262065801e2206af218e486c1636005fc7fccf41cbb179438521a0521a20168d6e87f01dfe1c180aa0d919b04070c8036a4cc14bf076847f0f548320a04183f002cc574ba93a053e402a4c94136423906b1c02a5060ecd33e287070b2e36a5a810da9548053d72a54ca4100a952504cfd9f48d019998a192486c1003b6a6201075d4036a54c107588032c1f80086523041aec748653a0579005fd060e178c214c82016741f463963b624071d41bff075bc05b3075942881e01d34607f47f87fd5bd69888ae5770ec1069c81de60728403b6e981070a03b6e9a01075b81c7e075accd01de72003b69c81a7edb6a04bc0c9a9d370ec116d27216e)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1079901e7100b981daa0638c1cef262073fc1e7026301ac41c3d0799850729c40029c1a271ac074880071d81b3b521760b042e1d4a0101d0e54ac1543762b041d6b0dc9748041c20075fd1a41db32bd2651ff073981b35c97f65b041e6f0018fb2a006ad83b6dca010edb738041d2e069a41df600b97220402e5cc8100b9752041ba0009872705ffc19ef1ef070c41cfe071c8ca8032d95c1063881c722ad2ef0638c1da93270fc7244e00689c1daf6fe07e078b01c62137598a01cfe005320004014c8081073f661484241073d55e56e02ea14a01066a57a01a6f074b0f812fd381398cc4ca03c0ef4ca41cac073f9d901e3a6a9070d329484241401df57381b9203b694a0100da85107b63f16c106be42c8308606e3a4001c325a31be1bd3725a45e836d5a5012b81c7a0064325055d55d07077880071bc46740655e576157b155e01af5071e01e3b57306b9c00ab062b15cd7901af40ad1403b6a541edafc5b0418a1b694a8173d001981dba076a0cbccc02071cd5b95c0f80ee4057232257b575325b8eda6a04cbcdac00c6a0ff41da5018c41d2b37f42b4f01704f163e101de587ba96a04699a9f2ea54a41076893c96f01cf900ef9c94b0a00628455bb071 0x10e874280403a1d101974210904ebc2e83a1086014b30768c0079901d2e6b000a8744043aa1d201078b41d2d16a074ae12e54a81075986dd5850fd0a858cfc3abf6e28112e001dba076ec18f407adc02e1d08100eb9840401d90881076881b82ccbd5d901d74781d770a76528042dd94a010b9652804019509c12c3b08072c01da76a4069a82461073f41cfc4e607ae5a981bb106ec01870078f118d4c44436421014d14dc1e2343553d11080036e54c1a7d952a05b460073e41cb500e80f8c1a6a3690ea7218041a663b8a7b952a04006995f6be5310e642f3fa3af37debfda8a04d94016e430073d1d073cc1ca707ac01d7e0003b6e9010c032a58016b7279073910c85ac1df542b075a81ead061910a81d2f075ec1e3018000a9866047945ec1d79150cc6074909c069003ea5541fa96509050987c01860078b08a87c52b041a21074c41ea21a90149dbc0dc01ea100307a801ea1060f41e2987d962a0431f63ed4220019fd079c41ce1060ec1e2787d952a061f294a81ed9fa5b047a0047c6a106190025951810096536042e548601a4b953a0719484241a65210907d9484241072f07079e41d67672185068e0197c1018b725d4e58ac11c02a5d501072d41cf8) (cond (Nat.blt j 31) 0x7a9fd96c12421ea0ef0f1068b08068acca41f3701f1104a7ed7fa6b05832332874ca62a041f34326003add0e98ac10ecca62109065f299681012c89f52cc1f2207cbc1a230689039d280c47f974c62b04bf40073fc1d6052f079f01e7806f07ac41d3100ba842054fc1a0af803654c0100d54350418c1eec076d01eed077801e2d0b974380421d0c6010dc7438041dbf2c5076f024aa474475477479478005974c52b046477272476226edfc97a0405234e607c8c1aa207bd81e78075995f55f8006af82a01bf526ffa54329042076d93d55f01f2157b06a801e7601d3294a81201a7e07bfc8989dbb7f29e8147146f001dc3d9754a963a04bb97812f1347f081d394a7079a88901db3577076c400eda54804f06ad81bed062dd2a8d4ed07c88a075801daf4f574a962a069d314ac106edc032589410dca738050c5942c1921c50b0421cc420173a921a04046e4b3421c50b04197c4a1a7dc42a041ee7001cf4076941ee60768e9f72528146a63047c47f00036a54416a7073c41ee30003f714c146d4374bc07499a941cef07b84056a46e56d068078e4ed91ac3861f6a5a815724354ba074911de1f654e815c1ea907af81cec011ccef43b65d201569064 (cond (Nat.blt j 32) 0x1075e81abd079ec1f2000ba742041e6b07a9d1a47a5518c828100a6545041e7c131b7da65a041a790b75218041d224c6ac1e39076c559c192e4ee381fafa95c62b07f2a54a413f61e2876921b042e54c20110025d50c107b89ed61d770ac1078e01e28001977075844e14dd84281ca97629072a5842411c025885413731ea5ff1ac1067c0db8037447195ca62a041ebb876ca2b041eb8547621a041ef036d85d962a04da819eb36900deccd44b8607ad65d50ca4113507ac3261d8a41876dc2b07f25d8a4107e881df80002e1d8c1075e18a41d79130078841d300dc754804407dd8da11941f69067753ca2b06487282c112e3e610532e18ccc00699cef06a01a680b9531805d0e58ac1743921b04cac210c420132e00ebe1da54ac10095320061da54ec100b9530041c7306dfc3b6d4e015f50b0075a81ef1075ac1da2070b01de800d8761042078a03c95a8193200014840c16818690b307ac8193000d9654040259498133c0f00f10f2071be0ee54a8184b953a041df70a8320805da0c8281077d92c802a18d01a8b953a043cc1db1075882e5d4a015700ba7528069f6596810c1d418c1af20da7438041d770f20f50f4001afe277069885c803fb6941 0x107df42b800b17e30ada4b873a041f7b079ce97658a81bad965a042e94860100ba85f52b02b81e377e74370a80da8548041f7685a962a040077c51e5110507a8870a0b05e804e842024807cea1d658ac1077bd2c11dfe61d4a4107dc436a1d201471079f80361d101edaf98b057a028260d84318045ccee493bb002806d01f2f0a20a3079e82824002801ce81b307cc80075dc1e2c07bed5bd7fc1c01f64078d81f6a26806ec14c29db70ac16a36ac412f801d0c841cb6432905fda9cf70ac1475069a948c6401df75ad07cb520a43108043079cc1ffdc98752905eaca07bbc0873dc2b041a41eed2000a2078f8014c40c14ee07cf81df30076512058842e9d46010ba7318069d770ac1317520a0401e5427181dea077ac1e2226453d0739c5077b41f6d12d07696a3b6da81875b93b053d41ea284b653a05f9805f87b8074a82e9acc507a81f94007b941efc07db402e190014634f1101e6223e875dc3b054d81e7d07381f888ae12994e81078a81b7a7b4076f81eb503fb61ca4107fa0036a1c41c987539041eb1079e1aa5ef41e262260002a595016b3077b8036ea581bada97a041d391dfa41ea4004d002ea584106df002a5d8412f52fd00ba7650402ea1941)))))) (cond (Nat.blt j 50) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x50e1d0a8107df81cba12e063ec18a32fd73f0606c04b8141ab41e2074b81f6507285cb01caf7251f10c186b581879781ef876e2f5081f3a5b15ee2707a2001f3a1ee4ba01e070bcb9dd981f33081f3807ce52e5fd46fc00b45ae001e77065fc9bc02ea1dc13f3079dc1caa7397a716a07bfc7b21daa4ac16f9dbafc9b05bf958588d99818a54b407cd01f337300e86548042601c292e10aa5a9003061c418ba0ab2074c5e16a00299508101d2994e810a95a557c43a3f6da810fe8748040603a1d520100a752104bba5dc2b055fe12e94e8173ba53dc2b04a063e1d2988681087410804007be4021d0d81743a92b044e83a1d0e0106e9e1fb69a8116d57673a621a05ccae9b70ac100029d90010a400a97650402a5918100a9540041f49b04079ac1fa30c01d90c817c007a941eee07ee81e3b078e8007bf01fa10f10a4241e3606d941e37079b821d4860107acc2ec6077c01caf07ee01e38bad954a0599802e9d001075dc1efd06875a962a057ec1be807e881e6e5fc5b73ee75a963a041eba4a20e23ef007a02c48ac1fa007ae40258c941001fe9175066b01ef856c5f707f308a51acb07d94025d504107c987987079a44cc2078f028354e2069e41eab0af0b3 0x10a1a41ea10a873180448e1f714e8107df890638c1b3801bd4036ea1c10f60da86480470fc1a99770ec106cd004ed07dd002190d8107c07790021d8cc1062f01b6206cc531440a7071cc2981f2c061bc5b81f2a069e94c7082c107c8e9f714e8107af83bdbb40062a830a0f4acc28a70028302b1063cc1fb4063d4074a951a05d2a54e810721ae541c20b041bfb0a2a078828ac73a951a040061f01f72181c202762771cda082403150941070801ce61f873607ac8aa98fc287307acc7cc287407cec283507d9c287f07ad41fb4ba9c54b06ea714ac16e21a807d9c6d402276e11c187807db801d9488106fec9c49ca54b082c136200753250654f082c100dc524041bf83f9072f8fd87c1cb8fd41eaa070a01eab07b8828a907ccc1f2842007cfc78c1fac07b998d01f613b107d801bf20668405fe3ef07b94da418b82a107dcc7c002f3280325494107d9cca0025949c100c9321041f6463f07fd4196407e997e8fac1f39081ee1365062d09f41f6f1ec00af1dec307ce4bec1838073881bac068335a74dc2b0428320a1e9d981800008643204021d0c8110b88282f2ec2ed2ee070d830a872a01fec4c4067f5f35b42ff0b50a5060c806af0778432f4060c4182f) (cond (Nat.blt j 36) 0x53cc4b4287f1a0526002c02a3fb254a4107fb43c429d48601063804a55a401230c036e9dc11ef6f3079b81f2e07df01da4069ac1ee50a4bc1df71372b517b001cbf00eda740418f8072f43b5d520107bd01a7c067ac19ec7a807184283e074ec0318c9410a1d81f2607c9c2fc7a63dc2b0612e98e810e70bf53a621a042fc21d4c601066cdd4f70ac1001975068a4193a24193d541620b04e0bb3c007bbc1fbc07cc17a0b801ba107cc55b16b82868079f41dc0371890100dc6260403724901065c01a2400d9622041d81971b54c21b04d8c031880c1965c20b0419b6065c01d35951c20b041a003b7294132d0a3d10c81eeea54c21b047e8189bd41ff5669965c52b05781507407d88607bd028ae07cac1f7c2eb07dc4db419b8064b419fd064c24c7082c10c28750a2fc1ef51e6065c0badc901923078d81a01b77063c4193a0668defc2b81ca874a931a0400f100da870057b8a01a96e1370ec1076802824062f01c2f065941a6736666323c22284a951a041ca407ba01fbf7b707cd292e546810eda418042063a4193212812d07da028f2001b6e06cf5fa4d953a043d01aa5341fe3987c53b0440a3bc1f65001ee707bf81f6f07d901920064881923101ee9 0x1531754a93b041da20eda75804f8521c1fe4681f7f6c28ff71e0a8752804196a11e72152e4ec1381a3a0edb858043730001af70a1c4222107de0182907de45a401755b42ed16d1a6064b81ff50a5fc016e060e490a1bc01d4c9c11c28680a5e8036ea1413c1f7cc98761905ca89e402e95101326543761b042e90c60116500196d0fb3211f07f00a2fc00729090a1841de8065b1e8061c80a1981a6706bb105cc828107db85e212e9ce81001bd8b419e0069d18999074876c20b05cd0e1c5881ca026e5eb14283d07790196806afddf03b6a16010ba741806152a4ec1065a01a6000296b43b068b952a18e81075e4193a003b6e960107d9a952e4ec10a396a2e596810a54108042a1d06010a85418041ab9064b478c19fe07db9f801d2d064fd6fc0754921b041abb1bd0a1bdef878478d51d8c68107dac2963065d55ac1ba72ed4fa07cdd7902a14c6010a0b54c5d82c10a4f85941fa107e880008754004d0a3981f3a5363a40a2e829d50a01069ac29d502010a2e41ef006ad01c645aa0a0d49f01fb300b8540041ffe075c9bf456019a9068f42ac031884c1654c21b05b3e76fc077fc29d482010a4e44b9ad84f41d264ef533003987c95b041f3e0a4dca941f7a)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x15a37b15a52780028343280a0cd1c9ec21d8842410a4d4df56ac9d01f7d07e816b4df81eb20a7b4dfc016506533c1bc06006d8c0190c9c10828b60609829e807ffd2980078f02965159a81faf07ffbfb6a4a414a476666516d07fc41db00a1a81c2c07f881bef77806cfc2e14c2013710708d4dd882816fd57b1bb001da233d073d81dad0a0d02867574070a428a807efde9ddd41b3c0a6e95cca0a3d4dcc1dab0a1ac33726fc088fc292e0e52600e3070a8f10023d2376ab0a6f0007ffc28620a6b829bb016948e3ea5d82415a836e6f8a85c62b061729ca810a19bb729da41fca97690429b5018a8283357f5a0fa654290428ed5a50a6cc2225066f86cc286257600cf8d801c253630a1842ea54a010a0f9486582c10001d509c1075f0283c155e4282d06fec8d48c028ff2313306ed0a4de9d484241362ca72109041ff00dca75804297e015d803ea5d41fa976290489be9c8424122906ec0293057557687ca62a06a5f18ac15770a6940072ec1802878141d69072f4406098c901a2c06abf2a1d8e4106be02822fedca390428310a6895940075c4282b0a1e81fa306c8006292a53ad07ef41af6726076d403b84bd3ac00a9652057e03b699601067071d81caf 0x10a0c41941981f710778e9f71968101bc81d3c3e32af075f1d2b0009762304031d88c10a4f1c7f322efed962907fb718a41302a10c20168adc1b2f3f606c84286d0ee0a0a41f71702078f8ca9b32c74007881a983ac1a2606bf8000d97650403661941061804941b2436e0a3a0296d66706facaf56c9a88286000dc956056c96cc19a1798bc02150cc10a2d458c1f266e65fd0064323056da9950ca4116207ca028b2641e780a68419fc0a0847d81830119dc1feb39b9c1d3406bdc1d382f6322543a92b04a8418e00a4c01b26c974329059f41af7067f40076fcde8a2a507cfc60a5ac489d2e58a8176c5bf0ff0a391edc1d227e317c1740a2e90bcea89ac9f4361d520176900d876305d9cb8d7997949a9d7298a810a7d97a0007e9df8028fb2a70a3d81d25083d56d16bd6c029e80a7d40ca7532905d7658e8127e0ed6e12f50a7c96d403aa27658287f019e59a81fbe3fd28286e0a1bc90769cad81f350ba7538042d8ea01d619876219049d550d882c17b80698c1af7768430a049f81a270b5631c20b04bc02e94c601a5dc63a04bc002f007de429397b32e11a8075f818ac06ab83a800a090876d1743a007e801f2c3a21b83a10e7089dcbbc287f002937) (cond (Nat.blt j 40) 0x10a0ac3077e02a6c37b5e75e696dc52a057a000a9de5b7296815ed43e7647f996da52a041cf54674ae0198d1621c50b05f8c2a660a9edf921f729a81073c8d892ad2feda65904097dc62a04949f8000a4d429ba070e028ad66c62607207de41a21edcf65b0429224cadc1e322b83ed2b907d07a9828263840a3c81a3b73e9ac107ff41ffe6322fc63a075d4d9829243391c1d3f0a9b0afd8fcfd8dbdf7bd74dc52a0400a1825f7196812c1ffb62f2f9075c8d8c2921a9dc65a05284474dc62a069d318ac17b73323696346393330a9981d39018d1887282c1edafc6b05ecc2a367b40dca65805d3698a8133100fe81d35331074d01d330a980007fc029b064182a072e803b65d012f00a2f44e428ef081b6813f13e5fd5f85f90a8c42a3e0059c1cd7f1d7718e8113c01b91ad5207fd043c02a60d8106ae402a10d010a89c28a10028bd4c1fe9543c62b05480cfc70a6ec283bbadc54a041de00e80ccb828ee329badc97a0402e43ee3ef975c62b042870154906a4dc52a0400a280dd01fed2e10a1fd2f81eff875c62b04fa90dd486813ea521c60b042a3757f5f70020a1f0dc01fe90a1ec28be07bedfe028ac0a5f82a362bd3e83e7001ea70a6c01ffa0a0c01d67 0x41e6f0a48c40a4880125b714e8106cb41be11fd06bc81af50028bb062a41e6e079c429aa0a2cc1e6f0a5a81ae8963dc2b041aef06cac0edc530905e8661314ec1064dc29660a3f01e6b0a3ec28af0aae029a60019336763b90a595bbc1e6a0a3ec28ae0a3e829a50a2d81e6c079a4006ea08d95a406be0b10a5947cc9b81fb67761f406ddc2a720620a284296e0a3881aaf074a41e2c0a38c29fa0749028a5074a8292e550a4036a5881076851fc6062d02ea58a010aa8c29b00aa9428fc2780a8c4ed69f7192810a9e828b00a58428b1067b55e02aa01fd064982ab4964c50b041f69217640a04ee8183a00ecc29fa96dcb2a0480a3b8293d0c22720a6ac1a3b062a829aa301b2806bf81bb206c801ae21b306c8828f81b433a0a3d87c01c661ee0a3c01e3f0a2b07bc28ad2bd0029a73a00a3d89c92802a2b0a9d428ab28077400c652304032d4841061fc29a706c90df49bc9a74b52b04372e9e010019e27fe0a7d01d2d063ee5b710a8196dc54a04ec02aa700fa03061c429350a4fc293e0a68259770ac106bcc1ba706bd41ab71e706bdc6a4076a0aa9018773a51ee060a4ea41f3b3a73ab3a83aa0178802a594c13780a4e8297d0a4bcdc8dd0025d0941286))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x11f810029d9501065071001f211e817b67f1ac1fc6542905bb4286aa5dc62a04bdc0077981eb7853962b043ae952010a53208041e2f010882a690f22750638c1de2701d7306ee02977781c2307cb4f7360c29ac07ab8296207ac429610a3d429ec07acc2afe07ac0df828fd0a76218040fd9632904185e00fda95041b6a06ff81b2f776301b3106cc831b30aa9028f8a5b964a05bcc2a776f61b633206bd428af1b51ba0028f7dba932904c9820a7941ae207ab01ea90028ed0a2f86a47c216a5928100a753106e9770ec1094cc19bb1a70a0c83a800fda75804790601ec019f96eb6e8074dc297b307a89581b6006fd01b250a76318041b271c2a6d0aadc28ed06da028ee0a0d45ca743290769d0ca4113d1e075a964a0400dca748045f83c8384282900698287f0e0001efb0a5d81e7b0a2fea37196810a6d4287d1a90ab9cb9e17718e810a4a41bea0f60a4a8bb40202973079e028bc0a6cc287b0ab951e02928078c4292967e2ec00297d0a3c41d380a8a43b6612014ae074e0293c34f9c8e81b7d965dc3b0659370ec106f981d61074c01b3b07bc030a49dec829be00c952305e7a806cc01be40c18e61e50a5918f828bc2e70a2ec1c782200a6d87e00182 0x6a1f18ac10ac8c2b3b1429b5feda769058ec29a806a0778c7803364062d8d9ee369d681014a948d49d0e54c02932001f2d47ba8dc97a0429343025281664375976aa60033f1600a4add5318ac198dc75a06eb71d68107594da57a5dc72a04e0003725501060e84802cd3e93d800799c1ea2954c63b06eb72568100a078c83b660a010ed9738059821960b041db167ca8dc75a06a371ca81754c61b05c87182c10a3e81d6a12f32e1344ef97dc52a043d005ca153d04c908ea3714a81975c60b059d0861d428100ca04a6a365d6814c1da6334548721a069765ca81c9721090401370ea062b539138000a4ac1e128829fc0aa85ebc3241afb00dc6540429bd012b14903c42970fed964907fb658e4112bfc65439057d029e44350a6e828e20a1f029610acd829b80a4c9bfc2e950a01854962b042a22075e8292f0a7e13805dc186d0160a2fc19af12507da029e14320a6dc1ee64340a4bc292a0a4b82a210759c7b820a5d829770a5e5bc9cac293d334002b320a4d5085d82c107cbcc2428e71b207be1d5258ac14e34bf061a5da0297413fb65da412eeb65d6816f7322300077c41ee20ed97580661718ac107b8dbd01da6d97fc6b04033107fc52bff194c641) (cond (Nat.blt j 44) 0x42a774bc07edc29a60ac840501c8c0c29e90aac82b200649c2ae185dc62a041e347b222e23e002a6b17b2347b4325d298ac1975a62b041eb757e0b97508042be300ca977069d7182c123d06c0b972080418ffa72c60b061769ca81225078ac00a9aee36a5e8107ea82af4002ab385ca62a0418f9001eb207ba41a38a87dc5b0401d50881077c53fc286b0aa881eb6074dd4dc1fad0a9c80314c841071d81eae3bfb6a5a4110031949411a54260a9f6df6a56811684262210aecc2aed07a9801ad106b01d22078b7fb698a410a8c060a9888653ca2b044fc187f0029613af77e16c421ed8fc6b045b02ba100b7654042a2c87da65a06df729a81ca654390402b65e20a89c2ba90a8a21f7256812468c2a390792780aada9fc6b0418f64fda96dc2b041a7e3fe061802e58820107ab8fdedfb59681fed62090655358ac1b7ed95a0403f307aa01ea9013e4036a58010f1079c41a82a23fedc619045e01c6e07be829a90a4e05d8292e964c62b041c610a5b81c81fb70a8c12842a264e9075981fa00a890297e4020a79429a00a7982b200a7a1d854d429ac0a4e0286a0110c2aff0ae858fc2869987c62b0429b70a4d888418fa4a1294bda30d374002a6d07fd02967 0x10ba6528041ea607ab06d82c2d07a9d99429be077a42aab1bc4fc0aed61f698a8101de079c6cc29bc0029ba3257ee84dc63a041cb50d842180435b300c6527055cc1ea007a842aa51c2baf0778c2c270a9a42c260afe40079e037194a010aad56c56c82aa30acf81e7f0aacc1ef7fed9609042c230aaac9d1fd82ae6002aa707dfc6dc29bd1f50a7d01e75273074955bc9cbe99442415af0acec7881ef41a90b0841db57f40aea82ab087dc52a042a7f00021d95c10a49802194d810087635041ce41650aa9829fe1829ad2f80a6b840aa841f791b10a8a029ee7ea5b10ab8d94e98ac14bf5b11bc0a6e25d318ec10029fa00dc634056b8b5ad708f801f200c63210429f7072d96b095ab688f000aad43714860173b0aaec2b60076f95f9c3e124032589c11ee3700a7a41cb3198b020e3573079b81c7b0a9c81cfe002a7c07f8829f40a7cd60aca81fbf237a9754390419300aba91cdf806b83cc1906bc2be40ec078fa17698a8197dca6a052fc0a96dc3b041e3c0a9dc2a7b0a7bc1fbb0a7b82b250190a5f4297e069b9ec42a7607ef01c790a9dc29ee7a3073941e3814be42bec06db8dc95a06a3725681064a42a68078de1771ca810c2a6e0a9077c89941ebe)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x41ff00a0dc1d3d060d42b397fe0dcb878042b0192d060b01f39068902c660e7002a3b621404076ac192e008754604192c0a0d21d324ec11335e30a0b01ebe073ac1d23075c41d6e001f3b07dc82bfe1c1c0efc1d221a80aed825e2077881d23061c800a1e81fea0a0c428370accdfe02afc060fc9942b2b142c612200c2f429f30609cdac183053107da81d6b16306ce418ff67a95da62a047f800aec08e5fe81a2a07ae9fe01eac7fe061b468214f70ac1274075a00064b02c307ff1fa061ac29ef068a1fddfd9ff000a7b437188601581abd0ac94287607f90282b7f17f0065e82b2d067d82af807506080182107aa01823067e7b63e9ac10bb060a02c3a060a81f2d00021d914106b842b2d23600d976104036618411a83b73b81a75a00b85b24a007fed28528c29fc07dbc2b2a183ac1924fedc539047a42c3d7a517c876c53b0468c28f20a1a41a7d5b40aaf82a36082af45be77b077f805e17a05a00a8941ead0a4981fb007ab81df00a8d02ab20aef21f718a815b71e007ec429e41bc01d0a0c81d214ec5f70a4e80214c941480261d44106ab818be07df828641780aae42a31b87dc5b04d1850b0842c2e0ae9027755ba0ade82abf28293943120057a 0x42a710628c18a1062802c300b0cc78c2ca907bbc00a2ec1e2a0a0ac2bfa0ea9638041d6f065a42b73079c02b3c07fe8196a065a02831068f0019508410a1c0c0afc49e81ca707bec3b660e0100eda970480acf42ab10ae808881c7e070cc1cf4076a01ef306aa8032480c11431fc0b0b59dc1b690afe02b610b0a82c2c00c5435041ae23e2060d400b0842070a029b7182ae6001fe106b81dc42ca406a942c24001f247fd0acb4187a1018320a6d428322af7fe0ab92a3718e810b0a1fe82c7e002b3e0af8c2a650aad81875061d01a620b09002590d410a6c86d82ae107b882c260b1f000a89c1a63069ede8818640ab882be10a98c8cc2ae0061cc18720b0882c251b50b1ec1ee1002a250e1240371888106bd40258c8010698037194e0113e00d6325041ff90aabe59358ec1064dc2b61075946064d91d818342390b0acd941a2a0b0b4186f0acb02bff060e42c750accc0269074fffb7192410a7fa59718ac1074c4032590c1736068e41e3507fd01d610ff064cc2b3d0b09c01d50981064c4182f234360068942c28061a82b270afe818340b1c02b2e00282e7b007e882b300aed41e330aaa03f57cc1d85264074e87f829fa074ba59318ec1fa654390429f9) (cond (Nat.blt j 48) 0x1082c6e0b3901ab10ae882ba1342b7b0b1ac29e9068ec2afb0b0a81a3f002c630aca02c690acaa1ce58ac10a79c1b370b1982c28fd9650907b7f66281005b81c7f0669c2ce11a60ade8296e0ad882977069981f7b066c037260a010b08c2c247e3079d41f3207ccdaa46068d41a7a5e907d901a642390a9a899830b0f02cbe068e02c6887dc42a042c3d0b1842c63071c000b2902aba7ed4270aaeea3718a81069942c625e587a943a05fb000abe42b2006ab82afe0a5c82b660b18c1b250b1802cb9a8dc64a042b76001d7606ccc1da20b0882aa7062a59b40194c5410a38828e51f906cd4197e002b6f0670620aa959ac4c8889c0bd00c6521050ac197c075b8d075d05f803658cc107ca01f7767e2c1c3b0087433041c62071c4192a063a01dba1f207e941da2074b02b3f0b0e42877082b6b2301f1074881f210739800afdc18f107e8c20b2c42c3b0abd818ab077841e2b06cb87dc7d01d21062b41ab7062981c37001dec0679c18bfa86dc3b04fb81d711f21b51f5fed632907aebf66c1073f41db10679c1ce2064a6e3b59681073910618c281062cced418b5076e21524c6c107bc00075c4196b0add41ff20acf8196c06ec828b81ec07be018a60728c2bef (cond (Nat.blt j 49) 0x1061a018e70b3f418e007fa82bbb0b3dc2bba063a018ea0ae9800abb1ac8384b6725600a2ed58c1f62142bb507dc09f57d02bb707dc42b3c067b418bf1020b3f818662a40618c2aa806188a802875001f750ec72e0b3a0a942cf527f2a00b1ac1ae70aa9daf579429b4077ad90e94ac1202cb00aec4186f005585e02bb0077a418650b2bc0077d58fc2bb90b0f82822063a9a819f99fc29fd0b2b82c630aef08c818b8062dc02e151010da8438041ff9062e02bad2a97290e13718a810638018b80b60adf818bd0638818bf0b3bc1fe20018bd0b21612ac2ad062dd6fa13698a81005bc8fc2c6450e081def6390b0e018e406d0a7dc2c3d078002baa0abf8036594c107d902bab071fc2c3507d95aec1fac0678460b1b82cb60a29402a10c010eba4380420b1b82c74072842c724250b3c81b2b070a41b2e0acb82b35068dc2b331c00b1dc2978072e8dd4ac829e5068cc29a907d983ae18e0107d9c00aba42ba90aba81ab86bc0aea02c600b1c81a220b1d01c26435068c42b2b0ae89487082c1069a3b5bf16c1077b41a21964dc2b041a220a686e3b59281643dc2b0400a9c0aa41aad0629418a40a5d02ce9261069f41b39076d42b720ae80031909410b1e81830 0x7fb72864101ad819b606794282f09bd4b5e2002c730875408042a7f0aced03300b38910096213060ee94a810add72ea486410a3b8cf13dd8f821d0c20107580daa94b706c1962c10b07fb70424101bad4e0d972a1d8a4106a801afc0aee41d6c5e30af9400b2d0fc42a1d02011c30abadba0d896d450ad802a150201070f400a09829fb0aef801d500810aead518842810b4d3f258864100c8446e2142ae50b4bc29f7006b0c8c28a52bd0bc00c961304c802ab82f10abe42f5b8018ed06c0b4868ee58a810afb42c720a7942abf0b2f42d210b2b83b6e8e01fa653290418bcfa6432904adcbb8b19f9028e87ec0b4942e90c201074b1d4a586c1082ca50b49c2abd0a7bc00b2e02aee0b0e10e1d4a810aaf02be36ba0b2b82b3c0abf402bf5ae0affa1ee58a810aae81eea0872108065cb186c107fb82ea5ca010b3e81fee01f901e6b0b48c2cff07fb02ca30b2c42cf906ae02c740aea018ec003801fae06a0a3e41de80a8841a01ea00a2841de6067802bea07b9c28710678428a86be0a3a037214a01082b7c2f20a1d0ab02ab22ea0aaa0b842ae90a794da02aa906b9418bd062f19902c6307b8428270639418bf6a50a8886ac2cb30ad902cb57a90aed02ca7))))) (cond (Nat.blt j 58) (cond (Nat.blt j 54) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x106db81a2a0adbc2bbe0b4b8b841fed0b69c1f42d31a3b852a042beb0a74308041da93b3852dc1b041ac1b000658c3881e01b6b06cec2d340b49c1e41d0842010b2d82da5ca6421904196806bfc187f06b9c28c00708c2c6f0c2c6e08dc82d747330b4882b330adedca41fbe0b1e82c7d62a06e802ce60ada0df819780a4fccec00aca85002cfc0af9c2c7b0c2af6076801aee5fd07684014840810accd6941df10b6801def0afd81ae65ef002ce2065d019c00b58c2b790729c2c690afa02b720ade8a0a1e430b38428a5065cc1a42e1d0201002c320ae9950abcc406a46206b883077cddb01d260b1cc01d90c01001832070d42bae075f42b6f075e81d790b1d02c715320adc8a0b3e40071f870a2f801d94981ea876290428bb4e71803b6a1810779c2bec077957941abc00f0aba82c2b5f10b29148cdd42ab10adb42cf400ba83204d7646a5101c7900621040428b85f10a2dc1ab90052100041de10778c0962c51b05e3d0dbfb7146410ae8d006ad41b395280ad942075b81d6f075c15f110a3f54980074be0e994a81952c10b06e9b716c1420ee98a81a62dc1b0400629828ad071b41b2c06dd42d3f0c00b2a8193c0aaa830a48cdb85501b2b06dd02d3e 0x42e82dec281debca95219041dac075e428eb7f60a006c802bff0b00b5be54b706c1a86dc5b041cf20ba8628061b6552810086213041aafa82dc1b041ba273ba82a04007790214842010a1881aff075b02d66077ec2bf6001ce608621080429250086521041ce0076f81b2c06bf01cbe077802dbf00eda80041cbc0a0f83aa19201073900076941874081ce10a4841dbb071fc1dbd0b58c283c542bfe07598006c0a9962c21b041b02bee06c804081c7d3c2d61001d7a082d600b1a02db6075e41d7b0a9941d7e06bf02da80aaac1d6c0a5ac1afe002bb4102ac00aebc1ea4062a82be70758418a9060c028370759c287006af81abf0b4e130b6e3f150864118183406bec1edbcc706b801ae1002d68102a61075901ce10aab41ca506be0192c0a0e41abc2001d0c001a3b742a05da02a6c0c1caa0aaa01e01af806a984002db210192906abc28360b4cc1af10a1b82db3075981b6f06bd550f042c106bd81d81a79962dc1b040074fc1d3d060a01902a68060e01d28ee18a81060e218b706c106bb80076ac1ba5076b4182514183501bbc2c690b3b828b21230af84287a3a606680193a065fc1b6d0b4f81d3500dc656042c320b1ac507806edc2daa06507fb82da1) (cond (Nat.blt j 53) 0x1fe62109041c6fd94e62b040077acc074b01e28164070cc2db7202d6b067f79950ca410f6edc9619041fb5852961b061f255281b3c852a042db1dc8e65b0400aa981c740b7f82aad0003fb70c10acd8282d0adc02b710ff077ec1dfc079801e670778820c842010a321080430c8420106ae83b01c7607acc2be9078c41e81da907b841abb066b01fe20a5b01abc0a68c1d220720af942cb20b0981abe7b6076a02d3e0adcc186b0a8c8b1380ee06f855bc2daa0ef0780afe02cab082dab06c901de50b7e41c370abb82aa80a6b81b3f72a002d6d101db80ad065881bb16f20b7c029710b7c82df50b7d018f90a5c82ca1071b02d7c642c51b061f719281001be23630a1bc1828082d79066e9db018ee6ef06cec2ded06eb8296e0b1f82def063d800b7e150b286c106ce42c5efe1f72968187da54a072950ca41002b7a6f30ab763077f828bc00ca6270430b5b02c7b0b58c2be50afb01d7b0afb42871077ca61d48641181e41da0073d428570a206cd81bba7be0b4fc1aed0659c1c6c3337a5075941df70b195ffc2d710b7c41b3306ba81b3573d06ae01bad001da45028320b5f81b2300ba872042ea1c201075f41d7c0b6821e48428132a06fbc1ab106cc8c 0x10b1941ce500dca80042e3a0b8c42d78ed96519042cf407bcdaed95109042e7627b714424100ca51304406adcafe5b041fe7073b190e946c10abe02b33002e730b9daa4b146c10b9d2cf6a4a810a0dc00ab802e7a00b742406cf61ca810b72108061ca546c100500dc855040371d54100dc655041aa30a6a41ce43ea0aae01ce20b6981ce30003b71541078b01deaed54329042afab87c54b042ab0a87d54b042c2d072b428f10b88c2d61400371d9417fe0a68c2cbd00ed965041ffeea543290500afcc2de900a5325055942df80a09460b7d002e1cd811a30b4e82df507ff02e3c0b831080430b8f41c200b5ee0e5086813d1002e3a068b474b602df294e81b7dc63a042d2e534a93c52b042e37076cc2e3600ca62005886942c100037259810b09b71ba96c1072881fefea52109041ca80b6e82ab50b7a81cab0abc002e5910107fd81cab13d0b5b8ab7ca64a06df6a5281edca65906a5314ac10b8b003420aff42cea0aae42c3e070c569c2d760b3ac1c3a071cc1be3002d7607fd35950ca410689cc068982b3400b954404292a0b5982e5086010b79c1d27b7c954a0767b1968107ef7b18842410b8a81c6e071c0fb82dbc943c62b042a73168dcfe65a041c6d)) (cond (Nat.blt j 56) (cond (Nat.blt j 55) 0x10bb8bb7294641073e81cfc079e8296e0b9e029a60bafd50e842c1001cb2dba9519041a0025944c107cdc007b901ce6079b400b8b0707a0b2c02cb10b2f018770b9ec1ec2de8d96e52b041d622028620b2b02d790b3b41d360e3073901d3a0b4d41e6f0b8942b6f0b5e82a81ce9074901d30068982e35071e41d290660feca88042eb9eca9629042e300b98eea7f96c10fb8738041d670028c2c730b1d371b94ac1082ca6074c01cbd0ada42d74073f81d2a0749000b5e82dff0a1f7b594ca41071f429b40b0e01a6b0b9c81c7e069c429b97610799fb654ca41076c4032c0b1881d3200b96240618e58ac1069d01c7c6ae0a40b8a4f0b7e828780a6f82992c81aac0b10a70a6c02b7e0b9b82dac0a6e040aee42dec0a8071e82842d770adf42c6d77ea94c62b04c0bab6df295281300079dc1db8401eb41f0072fdb0a4e02970543610b07b6584241875961b042b42bc2c02e3f0b7884069e82d710b4e42ea800b7524042dd442016419ff69b002c640a1c0032988c1a92c61b0550e98ac10ba882ea0dcae65b0400b1c82b2e072997f002a5944100c765004032195c10799c2d3d4c1ea2079a42a41daa0b92108041a351e1072c2cf654a81073dc2b30070e81ce4 0x42f2a725b3ca72a045bd5c889c2f2a229a8c954a042dea001ce300c97510771f996c1302e3b0b2fc28f00b38089c2ea70a04f12280a22250a98438048743c62b05fe47b25f2952810770a00a3ac2f20974c61b04896a5f152c16bb83a972a0472240fba838042a360b390098dc74a06e371d2810bae41f260a8d41c030a3907fc00a8a029fa0af982df80b7e42eb80b4a1ea02a3406af418b2b3d972a041f2406e437210a0428e11fc002ca60a2903481d7c0788c7addec2e5502010b494eac1e2332a0c00b3a02cf40b6f42de86fa0b4902ef9078882de70b85408047a149418ab0b8a82e2c0b3801ae4072fc2ef20029a707a9c1fbf06ee42a600a3802a6a06ee82b260aa841e200620b28828a05c1ef607af41dfe06aa8d0b6e02e3d0b4c03a41aef06bb81cbc07a9029f30bbdc1d260749ddb8e0bac4293d0feba880428fb0b6e42da1ed9621907fb188641072e81eae079fc1ea0d8ec65a0449c192cf614a810b7520804025840c1852a91b0614a842c1eba910907fb28424107d982d3f072cc00b2dc2da40b3e01e7a0b8c03edc6219041ced077c82a32002cb80b2e42ce40ba8c1b310a1ac1ce80b8f8807ab42a31077c45f41cf9142e3b962a51b041caf) (cond (Nat.blt j 57) 0x1070078badc74a042e2c1c2b340ba9738042a620bdb83b82eaa069d1301bb8c954a042e29102b310b4c82a7506cc41901b340bdb018cf0baa0ea654a982c10875208040068c81b337665fb0b8b4197426b269002a780a9a82c36987e65b05d9c2e670b9a02f277f70b8902aa3bad974a042af0282d750a3f860acac2d34068bc32a1ce015f7dcae98b054d837290e015b4a4c952a0400b49c2a3606c9aa5f996c10b99b73aa628153106c9d6c213254a81002d270b5b42f63063dc1b220b8c4182e06c942e630b4ad4bc2b220a8c82a310bcf42f42e790698d486982c1002d30142d3c0b8c02e3b7620b9cc2e757eb0bd841b2d0b8bc2f3b0b4a42a2f0ac802a30005981e670663b65320098623041aff063c950e18ac10b3c4292e0c2d2d00dc965042d380b8b02e3773e0b9bc2e717e70bcf41b290b8ac2f370b4942a2b0abf02a2c002cf5520484e828e60a3b82e584201b3c972a06eb255281b3c952a0428fd182a627320b8c81f3b13713913a0b89c2e6c1e54a986c10a8e82af60b3fc19fa0b8948c03ee90e0107c9dbd87e65b061ca586c10e1002e650b3a428fa2310aea02eb100ca613048c42978972a61b06e32a5e8100ca953042a320abb9caa58681 0x41bfd0a08c1b6f0afb86078ecd0a0a8306dcc1c260618d08aa5718ec1002e4c4201079d2a4f086c10b8c800b9e02e60070842e6b06db81e7207bec2eb9076e8077b182da30b6bc2e780b3e82ea30babded42ee60feba58042eb30b6f82fb306598183207af02ea1060b82ee10ba989f5cebb25d8a416730a6dc2302fac07f80d07ca0282200d0adc2ea7b0ac107ee01f220b8c81fe50b8f800b5a01e3000dc62504286d07ff82be1242fa8182b6d0c2d6106584182ecb87629042fad0baa02e7b0bab49dc2e3b0b8bc0060ac2ebe0b58b6e1cca410b5882f29c97532905a901b630799c18b2060d900b8e02eaf0b5ac2ae00b5b000c2d3c0baef2a5d4a410b4fc2a775a800193a06099ff02e2f001fae079ec032ea4410ca9858041a7807ecc036a60813e107ab02d677e80a3b42f3da974329042e7106ccd79c28ef064d829690b9d02eb40a7802ac19357fded97629041fbe976a20b0450a4e551cc428197ca63a058c6882c1025cf086c10ba801e3863e731a20b041ba285ca73a0403ee0b4915a9a06ce0adc01884041064a9a0b4a970b4c0293c26b28321d52010baa02d2c0b3f4293d0bbd018600a6f040a4a01b42d2d06e53e0b4c4186327273d061a01b38))) (cond (Nat.blt j 62) (cond (Nat.blt j 60) (cond (Nat.blt j 59) 0x187fed5a042fb20b6b82de2edc6519041e6a00c9745046a42dae0638028670ba885de50b146c1183bc1fc1dac147e01ef92f1076b65cb146c10f00f5bafdc9a042db2078eb65f952c10798000798c1e3c07988e37e002fe707ff06ed5b800b5dc50bf981ae007fec1e2f0b6c029360be982ebb0a4e429b30bb981e670bba42bff077b81df007ff028290bbbe596886c1965a20b042e3407a9c29a206e0bb821f298e81001ff00c20acc02ee507bc02ee20ff0b78c007fa41ff0077a81ead07fa81feb0b7882eb507fb02ee2079882e6907fb82e75002f311c2ba50c2ee30bb881de907ab02db60b7842eb40be802ee1079842f6b077a82ebc0bba420bb981ea30b9d1fdc2e6807fac0079cc2e2f079c428370a0d40062d82ebe0b6fc2d7b3b10b5f41de712b07ea02e7e07d881e34062e81e2e0a2d82e730fdc938042b26078c64f190a81dc6e54b0400c2eba0b6ec19b30778f71bb16c106cc02e7907cd000baede881fe707dac28380028ba064902e7e0bc8c29a10065321046b96e81bb41b9078e41f42ce10b9adf801942d670a5942f27076841bae062bc9071942ab80b2902ab90bef02eab0baa82ef00b2982da40bad0292600a962507b6a58a410a49c2fb4 0x418b3067985b82fa20b790018840c1066e8f8429fb1aea358ec16f00e0d42ff90a85218054a870a8902a2d854c61b042b6cbadc85a042df40a8a400b7c81882df30ada82a2a0d38d1842e950201075a418270a9d82bfa068e02e3b0c04e01360c2a750afe41a370b8ea60f18ac1002a366700b4b81d66953c62b06e371d681b4d953a0771ff9ac1d95e62b0488800b6e82dbd975c63b042fa47200b79c2de8102dbf0790065201041bbe0a1d42d8192ded97529042a82f29017ac2dbe7ea0bca3994842410ace000b7b42ca90b8b82be20b8bc1cac0b5ec2be40bccc2db70a1ac2dfc0b6e02f7f07a882dee078906d108ae1f18ec10a6dc1fe40bae81f7e0bef42a2326a5f14ac10bc902aee0ae9c2de0402de1079a765f94ac1079b80072f41cbe1273e00610b5d42d380b7a42eb60b2942e2a07fdc187c0b8ac2f620b5dc01d94c81182f2e0b6c8021d4d010b7d829e20b6c82f790bee02de8201dfe1aedc6ed5b04e0a1b81fbe7680bbdc1fba07de06c05f8021d4901063ac18ef973c52b0460f50ba9c29472c1db21fe07bfcbdc1db3203dc3f090b6e81e62281e6900c46d077dc2ef4063a42ef10b9803e1d0e010b0dc2df10a6f41da80b6b4f8cbd02f74) (cond (Nat.blt j 61) 0x10bdc0c0a0b82fa0002e27063dc2fa20aab829f1001ef60bf9440e1e82867063e8293d0a0e42a188601063d42ca80b49f2618824107be829ee72e734006881ce907c8829e707cf02e6e0b2982d2507bd42866fec6329042063c9cdcd81ff439800bda1ca8372a160100da852043fb61601d87ec6b042f75b5d874a072a1cca410aa89bf800b8982e3bedc643904ff42fbb238382f7f067f42c34142c2c0a39831a408292c07bb828ef0a4c029bd0e1b41cbf0029eb0afbc196b0bbe82a324fc0bbb818e8063b0cd8386c0bce8063e0b7d8476114f0b0cc196a402f794fb00c9871042f3e0b7c4ea42e25482f6f0b9b82f350e09000adf028350a38c1cbb100318c80173e963c62b04b0b0bc2c31302eef0aab42ee83419f6067ac00b7fc5f42e52f028b61828af0a3a029e00a4876a1d8e410a9e02e5042010bcf2a53086c10aab5da94a0400b0a42c2b0bba42f34062d818bd036e1d8a410a4b0032e1cc10e0d02df50b1b42de507afc28fdb54c63b05e43e0b54208042ff90a4c840adbc28280acac2c260aca82aa2063e82def067ac19e0082df51730a6c818b80a9bc0a93c62b052d42eb646b0a8982f32002bf8064e02ee74e90baed3007542505d5318ec1 0x418b4b7dca5a0769798ac1a53c62b06d3694e81002ec2d6c068882f7c0e0842a7f582a630bb902a640a5f05fc2a650a9982ee05310b99c2cf00b0f82f3f00ca973042a660098327042e7207e0bdc02a6656f0a99cd0b9b1df82feb0b9bc38750b4b838370e1d81bea0abfc6063f7b72a5a41063fae3729e81079842df6a75c62b04187d0b57210a9a29f254a81001c780e2902abd0b9d6d329ce810b6d1be01a3c0bcd42ca414187a061f42df2bafed7a06e9ff9ac1d75e62b04aa800ae6fa0a986a3254a81001d95f81a3cb8c975a06eb25d6810bccc1de40b1a818a20aef42bbc0aa882f7f3ea0b8c02faf0b8c850e0a4287cbafdc8a041e24dc9fe6b0761f98ac12a2001cf90abb4383a569002c670a2b82c69642e760ba842c740e1802fb80fb8758042c6c00c63270470aedc2870073e01cf6073e42e7b0bfc89bc2f7c102e300641e70eb0a3b429260a7f8293f6fc0aadc18479ad5364ec1062d93ec2b041801ff4002c78065ac9e028210aabf6a7b1ac10b1a82fa54be0bdce5ce98ac10bdcc00b0f428f7142cb30b0842fa10b198197d0bcb02d2c0bc803073c02e753680e08c036a10810c2fa10bea89d0d00387c063f022730aaa95bc2a730aeb4286d)) (cond (Nat.blt j 64) (cond (Nat.blt j 63) 0x4307c84483594842410bba02dea0b2fc2ff80bba42c2476b76a001a6693c652a04031948010b0e02ab40ac81dcc20a5dc1ce10e2c038a20baf838a00e2e82ebf12e0bad01f6712607db43822120002cbb0aaf02beb0bfd13f569000bad0bc82eeb0bbd82ef20e2d42ff3081aa1069882c3607dd42ab20a1c0387e2bf0e2b82f770aaec00be948a028b4002fb30659596e58a8107be02bf900b9656042ebf069ec2cb65720bac0bb9f802ee70bbb838b10bfbc1e01c3253fdafec6a041b250a1a03b41fef0028e10e1cc38f50e2ec28e007cd02dbd0e2e460bab9ef82ee50bbc029650abba60f14ac100dc5250428b60c2fad0e07e307bcc1ced0a38428e40a38b617b0ac10a1900069dc1df7068e01f6801f995c42cbe079a82ebd0aa9c00bbe02a780a6c02d771b3dc9ed6b042a785640b9e818e80b1c42cbe0b5fc1a350e0d002e594810afdc2eba0b9e82a790ba982fa20a9e97b42a7b0b1eed3214e810e1bc70bee828b77a70e2c838b0103adcdcbb82a7e83c952a06d3720e81002d9ee7b7214a410738828b60a2e5fd85e62b05f2e1002eae0accea1f58ac1064a4e0fdca88040372a1010beec02e99581682fb12bcfe65439042a7387c952a05cac192c 0x10a8e82ffe0e28c1d2f1030bd9c393d0e0ac1d72ed96439041fbe0e2a900029fe0658c2d6a0669c1fbd07bfc00b2f4383d0b4a82de80e0a029250e184a2f40bfbc2c330e4e84dbb5950e410b884196106092e9f596c12418220a49803b219410a2a6ebfb2281002f210bfb82f620bd8c387a0babc1fb00aadd2e81f3400965470400b6a038b1202f230bcb82f2a0e3b4382b082eff0bfb02f600bd842ead07eb92e02cb60e0d81fb727407cdc2c6e07cf81fad07ef828f70bfb42aea0a1941fa30a2a038b607ef01ca42770a6b400bfcc38780bbe968c1da71780739c5e438a0075d41c6d18297b0aad02cb50e0d42d2207ee42de0d96ec2b042fe617d0b0abb194ca417fa0a289bd8fec6a055f83f61d201002aa70a7a01d37003802ee527317f4bc0a5f0387a142fe607cbc2ef8b4c653a042b780e1c42aef0bbcc0372a0810e0885c420a5cc2aa40a7941d34002aa80b4f42cf90abbc5c81ce2075d419b257117100015085c10065213041f760a4e41a6c069b49071dc297007dc029a007e944dc2fb40bb9c0006321204386f067b82c6907e80025909c1063f40298c9410b2942fa60e0942cf2b4da63a042fb80bed98842caf342fef2477f70e80b3bc2f7d) (cond (Nat.blt j 65) 0x42b690b2bc2b313432a152010e0e42b310a3853a62b042b310aea82e039260e2e421a22623a52fd0e1c81b22001b26067bbb7254a415e90acca54e98ac1002d6007f8c2f635c2d220e2882d6f0e1b8383440c06b9838600e3942b630b2a42e2d0b1e0b06c8c40aba765ba8ac10abac38b2ea653290511c8017c82f28065d82f35067a02c7d171173175d95ea2b04dd772bf9ac127a988424100a62130773fa9a81fea210904017406bf0bbc38a91438ab234002f6007de06a01fbedc6fa5b04382d93ca62a041fe2072e4ace4f294a810bbf4396a337002f6b074f02d3e0b7f838a40b1a430b2ac1f740bf942b270e0a838f333a63ca52a04bd4cbc1fbf0bbecac0006ad438b406bd5952886c1654ca3b07f28842410e0ba1d728ac1066d800a8a01fe907fae58e94ac107fa429a50a5d829a632106bf829a096ca53a0438360a69a1d728ec10aed41db20bfec296007ca800a79d90a6c82ebf0038b40aa0098755042c360754208041d02d230a5a82d25075f9e0bbb8025d89c10bbb00325c8413840f41b34f00a6c038ae00c7213041eb9081fe00a7f82ce20e0b4393f0b89c1fb707d8868428b40bfe400a78120a8ac38a42802f60bcb02f2d0bce038f7242dee (cond (Nat.blt j 66) 0x661ee5ac100edcb504032e580100cb9620402e5d94100c976104032618410a9f02a3c3e407dc438a80b790396d0e6ac39e10b9a80372cc810e2a00372d4810abcc2b650bebc7881df4077d41bb40a1b429be0a9941df7071c40250c8010b4fc1e839b70fca988048e08e41cb000ca9840429eab4ca93a0418e1067fc2b360a1f9ffc2b37238128b54ca3b0659328ec10abf8397200a7327045f039250e3bd2402d7807fec2f7b0abdc2b26078a02de6118b42f630a0ccd0e2f020e3a42fb20bdb839730bdc039740bdc80547652a045f860038ff0abf82b210adec2bbb0e3982e620b5ec20a0d029f10a78829b1061d429b00af9c00b79838b60b5f57c44e4af01a2e233dca21090429ef0e2de5ce886c1235233002f3c0a0b19f41fb00e2cc38f636a0650bcf460e2d442e700dc621042faa0e1cc29250e38438a26a00e28c38bd973ca2b040082f600e2fddd42f64019f438ba0a9802f670e1fc38a0002bad4da0e3852721a60b04e902badd97e62b0400acc42a69102ec2b320bcd14c59d57982b340bcd5012a5be533072e82a7eb87d63b0418360e2e42a7b0e1ec00b1e41882823202faf0acbc2a670b8bb727a9ac10acbc2f31065fd9c81f6d0b5d41aec 0x100000003c1000001f0400000bc1000003f04000017c1000006f0400001fc1000008f0400002bc100000bf040261d8c10098765043b6e5a01)))))))

theorem ok : empty (outer blk 67 700 68 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 67 700 68 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_case4Proof
