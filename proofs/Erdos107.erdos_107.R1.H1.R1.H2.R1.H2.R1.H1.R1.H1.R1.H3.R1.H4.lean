import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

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
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 7 8 11 = true) →
  h 5 6 9 = true ∧ h 11 13 14 = true →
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
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 11 13 14 = true) →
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
  h 6 9 11 = true →
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 11 13 14 = true) →
  ¬ (h 5 6 9 = true) →
  h 7 8 10 = true →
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
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 11 13 14 = true) →
  ¬ (h 5 6 9 = true) →
  ¬ (h 7 8 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 5 6 9 = true ∧ g 11 13 14 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 5 6 9 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 7 8 10 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1


namespace OMACombCase1


-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, true)],
   [(3038, true)]]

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

def blocks : Nat → Nat
  | 0 => 0x42d42ac016d0bf12c0f8008532604016912216a16b16c16d16f13b0a612c584945c45d4d603d44b4f0a71c1bc1cc2c84a82a0575b962a0510b97538043b6dd6010bb5c4bd80ef684c85e450059459859c5a05a45ad22c217125d1260a41350ee0ba12e004c04ec4bc712e005942dc806e06f0700a30ae005883ec5905941a01b04b540fe0ab0dc97580553298e810ec0aa97ca63a0438439838c3904e0013e0f713f1601611621631642c4a82b83e859c5a8372e1601305083a428860632029829c013e13f0b00670680690aa0a707d07b0a5004ec3d04f04f44fc5805842ec84c49c3dc5902e59460107d505989131754ca3b043941f41f82e5d520100652110428028420ab06306407f07d130004d84dc4e04e44e84ec4f0018c8541061b87ca6b05d2e58e8113b13c13e344fc372e12010edb748076dfe9ac10f2fa6321907e9950a4112675ca63a05d3298e8197ca65a044e849c3725d201125120127123128004ac4b04b44ba990c86411310b9654805d72992810fb0fa004942f849849c4a04a44a84afb73ea6c100edc9507fb725a41fedc949042f44a44a81904ac4b04b7fb65da411c4b84bc365d4e0112f12c0065321054c9906c112fa97f65b04018c84c1142a43841902f41943a800fa0fb0fc0fd0fe0ff12006cb87c96b041c848803b72dc1a96321906a5be8ec1fa9631907ea58c241a96f43b0773b2e28100cb943043721d60100c876304484b07dfa9642907ea590e410ac0764218041d90ca01fa9421907d0c84241a9432190616e50a8175c943a041f01981d800e70e80b96428042a060dc854804e85b962a061728ca8128f07621080400e10e30e40b27c3a02e594a010af08752180421d50a01521630b04019484c1542631b07ea5886410b184b962a0400b9527631a041ad0858c2c1fa32109042150860175ca32a0551d8ca8107a002bc1a000000fc10af0b00b10b20b30b40b96328054c9d86c175b963a042f0032a584100ca963041a82a01ac1942c432e596010b4008532404372dd601b97ca6b04372a620106d06b00cb7630403b729410b4681b0371d4a0138190194a06d54c963a041ac37150a010da975805509d86c1076321760b07d8c842410b9732806a5fd8ec1001e1107a07b290c9d86c14c2e5d0e0100b9765040077fa9641907ea590241527641a04c85902c1180072f64320905b643210906a5fd92c10690852108050752961b040069000001f041a41a81ac1b01b41bbfb6a4e41feda949041b80261d8c106f07100a9635042ea50e0100a964507b6a5da4106f85b963a0612e58e810b964380616e592810ba9758042ea5d20106b0084326041b099753219041a8214c82010dc754805d5258ec10854328050c9842c1432961b0500145565c371d4e0175c964a061ee5928161a0c965480421d50e0171950c864165321090421d0ca010843208042108420174c963a054c9842c10dc742807ea584241742961b040000000f04000017c1000006f04000023c1000009f0400002bc100000bf07b73d96c100b8763061ee5968100b9652042e594e0100edcb507d94c86410dcb6580421d4ca0100cb76105d7258e81fedc769040371d501
  | 1 => 0x5d6e5928107312d009c48a87909c89cc9d09d49d89ddf060fedc639044815a87b96b049dc9e09eee9f71ac112030372ea201341cc7a905e1eea5a81a96c43b048a3fb710e41ca93219061db712c1876932b045f72a590e412381a322a0c69c7f32a5886411b10fe10480026426526626726826926a743d06c5b26c26d00edb8405dfdb7639043b61d601131876dc3b05cedc321905d008f898098899114bf6ea52411c3b402a1d8c1876a93b061daa52c11a60ecfdba769045bc7bff2590e4122a1751fc14023cfc96319072a58c641207008dc8e403258cc1c9632190403258d412324c842410ba9658076ebf26c1fdba93907f258c24175a932a045e0617a17c008b08b48bc8c3f2a58e41ca96309045d48c82b421d086011761780ba75480460f60e174b962a05d6d8ca81a96c32b076dbf0ec1180221224225dbfca7a048a29d70cac1db7fc6b07f0c8424100fc6350401fb1b41fc1fd1fe1ff220221fedca3907fb729a41fedca9907fb728241fedca19042abfb729241fedcba904032e8cc100cba0304032e84c10a11ad1f916a1fa1341fb0ca965804032ea44100cba23041d47f21dae8ec1876ba0b061dae86c10edb838043b6e120107b07c17500ba961061dae8ac106f1f7832ba1b047e03881a019dc503c018818e5b290e810e81313c7d03ec1a44886a4217b130204c8a2c4d0c136382b8d2401e417d1e51e61e71e81e912300cb96005f0085424045f87a87ac2e594201647c40194c04113116c1211f20875308046a42a0c87282c112e975ca3b044afb73e8ec1c96fa3b05d770ca81edfc97a043b5d5201006dc6e46e86ec6f06f419c18690c842410064321046fda06706116b85b642a0401b316c1b41b51b61b71b81b91270a054916f1bb1bf0b90770a213f2c5d43c83f41b01b8c0a40a5144f5113e1a3975a63b041ca5f2992810730aa138174327641a050006bc5a06c46c86cc6d039402990d41406985a9213a1a01721a517a201bc2941c04d4c9d84281132961ca0b0469458858c1d44c029c4b86fc01ab1641ac1ad1ae1af1b01b112b341e091671b31b40720a51b706f07a0e11370ef0753c2e5d4a01962ca1b045ec5b43cc6805d41c43b840fd07707907adbfa97a041e81ee5d298ec107d07e006a06ae58f282c1963ca1b0439c1f83a83b05f401a31a51a61a71a81a907b1ab1ac1ad1ae205982e990e01964ca1b042946c0a2cc341c8e7001a00f31a21a31a41a51a660372596010cba9880659328ec11a51a61a71a80edb658044a802a590c100cba43041fa1dae92c11a81c2bc3e5d7290e81fa432190403e99141db6fa4b04199d6d90e813c01730e6174175176177178179a96ca4b07f6e1da4100fedb2043f82905e43b43b6e1601dcedb8a07fb728a410fd0a307e0e1db28ac107a0a40ad122
  | 2 => 0x4be472f33632f22ea37c0682f4229f258e81a97c63b045989a8cd8cc08ac4fb25fd8ec100da4c88af0da8dacdb4db802ea1c0132437137326212d2f4edca76904b9090e10f5a75c63b04994aac8bcdd7d9508641a97c65b04cfc4136137fc961090725fd96c136023900d8cbca9610904c98cf8033f2f836100ba754044e4b88ca552e58e812f90ba5428043ad50a01a54c63b0552a58e81ebfca5a0402ea58c1fca976904bec03352a833633733833933a33b0ba1e50fa0e733d33e3611b71e71e80f30fd0e9008752607fb7246410a6fedc909048cbfb724a412620f1137876c93b061db242c1876c94b061db24ac10652aa26300ca91304188b8821c8420126c3298b246c12216e9d2810a50a30af1240712751e407275527a007632004215082010ba73280509cc4281a73c91b040323326327329742a91b046c8bec4ea12e98a8106670194d00c809ccc88c90c94c981d86c09f423290be2785c1e8380761a1510fa7c02ff3233250730a5067327a7c964a041cc6e549d0c6810664002fe2ff3203212b92ef07632523f00a9652043729ca010dca65804a23e2ed6098421d08201542630b0698f242c114af96321905094c42811f7753a91b04c8802f72f80743552e98e8107500bc0bd0bd81ec1ac680af0689654b72a631a07e590c641f96310904150c420100bac8f8bb4bb8bbcbc0bc45ec1909a0af8bd08b85f42a4032a4cc11ed0aa70be61f729a81429d724ec1a64c93b0418ca101908b01c8accd336ebe5ac11d022a215430a0402e62e82e90be2ed87ba64a04021d51011c01d508c175a632a040150848122300af8b80b84b88b8cb9155c5b9c2e816374a632a045bdcfdba63905c7616e99281748a9f7802ba2bd2be2e03802e9d4812e1174db7f96b058f964309056a7c932a042e9c8601217430a0401d8848123e5884241200259094100764200402af2b02b12b22b32b42b52a12722631311b71c81602bb2a6fedc939045c83729d6010a8271a74c93b047f42e9d0a011fa421760b0402ab2ac2ad2ae2af27b9632109049949ee9f2596812b02b112c75a964a043729d2011ea6542109041f9d2a4ca81f9321090403e58d41db6f93b076fe5968154b632a043b6d5201009f07bc9f49f8a80a84a884b0306138c2a51bf2a812e260064407802e9d4a012670a11e21f8107841c01d01b90009e87b49ec9f09f89fca80c084a8a8ca98e3d80a0687dd5406c114c027906c741881806bc027827a27c27d27e1280622a11720b0101a81ac1b3f2588641754a93b047806ec9bc6f8027527727927a27b12506d449f8a805bc2b46fc01950c4126d3c6f06e729d50e41
  | 3 => 0x50dd0e50eaebb6e2812bf1eb00dcba2061eea1a811eb23100a876104e9c7c9070ab07e47d07e09d9f0064311046e8d9837190a0143700c964507250c864100ca94705bca4321905b365087d87dc7a06b9d3631aa3ba3700108d09109509909d0a10a46fc6e50ad0b4aa0d886ebf10c864100db76104edc6e803f19141edafc4b04ebfb5ff1ac175da43a043b5d4a0100fecff0ff4ff8ffd0810843a4bec3acaac29108cdd109109c032e44c106b1b81ae06d1ba220132144981e85f04d458c3b6d4e012b4532b91b05d6e98e8142600fd8da4fe0fe4fe8fecff09880190c8c13720ee3fd3fe3383ff27a33200ca943043bcbdc3423344176dbe52c113c2a02ae00fc8fd4fd8fe05984e8fe8c2adf943219044e803e5914100fbcea0d88fc0fc4fc8fccfd0fd45a01e310c84241326943210904fd8fe0fe40194c8c11a0876943b04fe87c401d8c9013670e31a00e51bc1bd1aec96f43b05d6a50e8126a13c2e8a7c943a0403e637f3e83e93ea3eb3ec2761ab0eb96580661ee5ac12761ac00b985205f0af859432a07fae50e41876b94b04bd84540150c9013ab054210804e884dc59443448c600ef4cc0ef8efcf80f84f88f8c9b46885bcf98f9cadc988fa49bc5ec6945c4ec9617d1e30a922a0f533a008752205085a632a05212000ca633044ee16e98a8120580eacdf47e031761381ab85a932a046b003b73bb3bd0cefc9c85dbf6dd8a413272f71b113f00edcee4ee83f4590ef8abc4f821d50201546210a0403b23b33b43b63b73b82342ba2626ccaceecaecef8280494284288b845c0598032e4cc100cb92304b845c06da1dae4ec1876b92b04280398390bbc29403b00b9342f003ac3ad3ae3af3b03b13b207823c104f8ed4ed8a988c4ee08f85a87acde05805b0bd06cbf6d8c6410e385b632a042d8a0b900ea4ea8eaceb4eb8ebc8e41d44ecec8ecc8b8ed48ec59c4f7f6d90e4136c1681ae1f5f96421907259086410be0e12280ec0f90e000e94be0e98e9cea0ea4ea8eacbe40190c881348d0eb0eb49f8ec002590d411371bb2351613753671a936516337a36f3200bb37b0084324049c3298c86412712c690d00c643504031951411c3d45e4ca74c63b041801a05fdd5298ec12cb8950a586c1602ea55201ca9f65b0403793322ec37a37b37c37d37f2ed26700ba87704cd0e80e909a04b3f6dd864117afdb7609045f3f18c82412f2243c45d9d2a58e817ff2a58641fca960905c0b9610805136a2f7321960b072a7d8ec10ba932804036d3262e036e36f3703713722e1185329376378132366
  | 4 => 0x53ad3b13b53b8036e1c4137706b4ef4604f04f136c37974ba88c02b4a98a5c99c7ccff50e05807e821eb1c4f8cd0b98585212a36926623a204dc04e64e74e84e94ea4eb06afed876904726543e4ee6c03b721c13660ec8758048d84ce1d324ec11c613c2241250a852180498216e4ca810138138538d39018cab53a152e40a87528049007642204ca82a1d0a010a85208061d370ec1527640a07fb70c241964c30b0404b9964c32b044c0ae43e004b44b64b84ba26636444d983bd9012cd2d52dd2e471823632653654180ee012c92d12d52d92dd2e163624ba4bb20d902a1d52014752600a8542804dac7e49bc6f108404af4b14b52742612773004ae4b04b14b24b34b43eb4b64b73a82fa4a31ba4a21f723d369012b52bd2c12c52c92ccb33d4b54b614cfd08d1b8da04dd0882a14ca01a8b965a0402a1d5011c9bc9c839418404a94ab4ac4ad4ae4af0a96548052c42a1d4e010087532049ac8e02ea14e010edba88042fc9b11e4a4781ff0128d0f0fd929129529929d2a12a4af05b4fdd198543f4ab4ac18df402e9d9c13a842142e0edba78043f4ff91d8a608f51d52c0cec7754962b048bcb20ceca2a1304b8d011fd0e0fc928128528928d2912941c01c4cbd0ed2a002e595013784aa07233042a07307400ba8720402ea14812a20730b73f926406106c4714d1c12accd82e9d4e01265d50864143d2291f50b9542807190c8641333162a95c64b069d7192c12770ba95380448d4ca586c1011ccf991d11d51d91dd1e11e43c4c8e1ee58e8147b47d47e2303760672322783ef1aa0617c990bd07b3f6ea464113f0dca73805d52a46c1732a91b06993246c1087320804bacc95042811a634046a3bd46b46c46d46e46f4703e02fa3be0f34724763252fc1fe0f50f442b2703bf4333e43e71091be4203fe3ef3fb42d165ca96409043f88eff259024123b0119d1a51a91ad1b5d6a58e813bc3ba46e130321269fc632190448099bf2a592410f24274323508b2a7d92c101188ed518d1991a07a03ad1a91b87d83b46ac826824fc8efc6d82e9d0e0114d804bc5903da9d3246c1f964109044e8c9d04281010f4fd90fd181185188afc010c84c13f84643e80e723f0e6fdb7649050c9d82c13ea3e51cddcff7f1908641426f64321906a5f192c108ac08a87b0f80043b2b80f4c97f64b04fb0bd40439fc96419072a590641225224010c4fa8e910c90cd0d10d50d90dc03b6e98100edba404afc010c8541
  | 5 => 0x55dc1a1b0f51d3a95e95ed1ad1e95f5d0e736027d0eb56657f0a8543804fc91e02988f91c11fd0d01858cb246c147f4a053332f87dc63a046be1db246c107206d4e23be0e2b64c91b04194056b56c56d56e56f5705713b71770ef5100db9658055cd2b55d0fbd29c380c845a50cb186c1432c91b040310c8c10aa46afedc619048d0ca02eee1f71ac13e73f732313f78c94580bf8c9a16e50e8117b06d00db943052910cb042c1ed9fc4b07fb7042410ed965806d93706c1962dc1b053b51f01f4053c53d53e53f5605615624c60e0147565566568202c81fd5a8a2d1b61db10ec117223447c6cb3ff30bedc7bb73e52c116a510e8ef258f106c16d2951e01e405384f153953a53b53c53d53e3cac45ac5b11c003fb70c100b8765054fd58158803f72dc116bedcf43b055885ac032e184122cfedc86905246332e1f10ec1431edfcb8a04ec8bc112e58f102c1321c40b0485d8c28187dc32a042a1c8601014a91f54ad4b14b54b94bd4c0ee803fb6c013ba0ab077594c54c94cceb8eecef0b9d2a0e510e8ba5298d182801b028cf906cc3bc9c85d11f84e88d48881f84e4985b643a061f250e813909c498ea48fedc409049964c40b041b41ad1905f07111990f405244bd52552652752852952a3b447d52d52e3a92e207e0672e43b13bd1322c4d048c4e9d6e50e814334233a52f232013adb6f43b047ed0e82a1cca0146287dc43a0658b106c1fedc4190404fd4ff5205215225232af06f96432190473ac5255265273a107912e1223ae37e0a100c9643043d4ba83a03d84c14a833b62633a8134db6fc4b04af83e4abcac004f94b24fb4fc4fd4fe4ff12f3aa0ff52152437b2fc3fd2e80fa0763208043dcab8ba8af216a50e8113047127d4ad0bb013d93e13e93ed3f021744ff5212a80682a30730ad4ea52507c0a4013d53dd3e13e53e93ec1e4e953f53f81ace9c1bd2d91ac1a8ec11a85fc04f6061062091a05c85c404f34f44f54f64f74f84f93a33034fc4fd3782b13ae3755818cacceb0b8a5b10ca812ef2a92f12ab42816b19d7918cad0acc04f14f24f34f54f64f71bf2643f11e13a1075291a93e93ecdd83e0585084588abc19cf84eb140611322b1754b92b05d6e4ca814251c5a1d0ae46c175b642a052167642c91b07b73e5ac187dc64a0404e94eb4ec4ed4ee4ef12c22b3794f336e26226824dec9a858004e84e94ea
  | 6 => 0x14ae4af3ba0a83e13ae47e0076432046814b0eecebc5e0ba4ba93ecbac2bee9f25ac10b32ee56f1ba0fb53b2cbc48a88ac4c0f12f0d6c16a86b9d6990a8136d1ba14085a642a048fee9b712c1017d57e6e1d906411a8181d90c20185a643a04010c40415ba286d0bb8bb005f15f35f42792291753640fa1b122a5b92eb4612e91b32fc641c90b044944017b95857bd7c17c57c97cd7d01a0d0792210a60a83bd5f65f75f85f94734a03ac07a3a51ed432ca1b04ec8dfc2a0ebc8890e47e47b45c8eb4fe05a837190e015fb5293ad56937f1ed1e60f522300fc965047b879879c2a8b914b07a02b0b9861cef5f741888903d61ea50e81062564a73dc1b055fc21cc4201534c9631090405395e85ea5eb5ec106d41817bc34783a40721e43a6017954e17a4dac7a87f87a571e737a0eda98806a5b712c1017895ed4d578d79179579979d7a053b13b03b2701b50b47d93e818d7ad4957b47dcecc1b8e9cdd0ff87e02bc7e81817c44fcfb8dd54fc33783b45aea770ec16191fa3b74d4942f149c2cc05e15e33391f72b92bb642ec2c82cc2d29f70ca8132b016f95dd4c56fd78178578978d79033ad3ac3ae607a81a579d7a47cca47037c06a5a13a33705ed1f437e36f13b087d4dc4fa53fcadd4ecae4dd0ec123d3f5157437752a0e10a6016fd7810e94a4eb15cc7d13f13f90d405bc52f5bd5be5bf5e05e15e25819ceb0ea8ead7917953fd7991841a0e84db8800c6431052f86ec880db04e17a8aa0db8ac4d85d6990e81a75c43b047c842dd7710e8136d1bd36eed7fa6b054d1188f8d184fcc05b656f5295b75b85b95bb5bc0613a641788da003250c410613691ebedcfa4b042dc2bd0f81f0fc133e0931c40b054c0ae8da5caa4c6813a4ba9c43b0405b10b233a0b31eea7712c1207a07016bd6c16cc36a5960175a962a053ad5894f05ea593106c1edafc9b042b43b69d601a7dc43a0405a75604fa5a85a95aa5ab5ac5ad0635525635b04ea5b3339533512bfb7258e41374375b8dc97a054edc63190771b90ec13ef1ba4a6365076310807f90c8641e432109052f53856bdaedc3109042965d710ec1962c31b0771bf92c13f30fdc9880539c032a608153033036c85a962a06ebf726810fba85804057657757957a57c196883fb6e201440372e081db87639051ecd84d8803718d411a926b334072301880571572573574575576
  | 7 => 0x19876439059e99ed9f508d9fc7846d0e5e21e22b46353a42eb1b54be1b61b11b0375019c19c59c99cd9d19d59d859d3c95e01a17a59e59e95e59f003f72c0133d3e233e56f33f57e0dcb838054c94f44fc9d4af99f15f8afd5fc19cb80abcb84d8169122cda441a437a3ee0a76328041d1084ffc78c6f46c025be2b01be6313a02e71b14ba1b21ad1ac371019bc43eb1ac1ad019ad9b19b59b99bd9c19c46a1e5e46746756771a91f02bb42b67933c33d3fd1bb1ae16b0fe0fd5bc1bc18c87242c1521760b046a46a8b80fa2d8f242c1edcf93b044ec4f04f4066666766866a66b66c3371ea66f6706721bc4260087542046a19cd6dad9324ec12a70c6a468c5ed90f246c11783674b01a30198d99199d9a0ecd09d8c68166b66d17666f85dc64a06d8f246c10ed852804ad4063d63e63f6606616626635e233617a42d54da559d9956d999999d3883bcae85ec01d0c801172edf965a051b08ec988fecaf03bc01d0c90175dc63a05189a1705ae2bc4a234c0dca858046b6a1f25ac185dc63a0402a1d1010ed8548042a10ca01854b92b0613718e812740ed84280610ae46c1018b98c18c98cd8d06908906ac894f84032584ba73a057e17cd53718e816240ed5428056b8062962a62b62c62d62e62f0b40a3716898c948d8d4fb8eed1811852ed2f02d52ad7f8ef54e8bdcdf0be14a4be57f502fb0bd2fd2302fa2fc5b3832b91b047a04439150c4bf48d43bfb73d92c12371f0121086b5857c0189d8a18a58a98ac6e0e808fd2a18bd5a58c46dd8d4bd46e54a54a86eccc86f04f186c057862662762a2ef4a757d5215a242c0189189589989d8a18a58a90d42a594a010a96538045ed50ad07c62b62e5f74a43e73b44b53e00ae5f62f02f15223b65333e242b2f70bb22f242d8ce848d6b0788612708563137c1b45255261b332e1b51381b75c6e140188588988d89189589989c4501ec362962b4a623a4a30ad188848c4bbc8c82ebb5fe5ac10692250188588988d8908cd8a18a88e17d58b805fe5ff6206216226236240780a912344f9589d8a92c12c42a8f8cec1280452f3b22ec2ed4fe2ee0b214bc86f8690e915cc33c8c80378320371017f17f57f97fd8818858884847841d829cf3e3625628
  | 8 => 0x406ee6a76f06f16f26f34a83250fb965807ee4c864133e01badbb5bc1bc52b1bd55c18f1132e53836601ba9badbb1bb9bbdbc1a803892e1881bcd9e91ec6995f12a1ab92a82b72590c641964c31b07fb70c641854dc3b0529cfed8c848006e567e6e66e76e96ea6eb1e847c0bd4b54b36ee1ad1311f44762fb1a157726a62447722522863101b919f5b95b99b9dba1ba5ba800c840c10bb4b34b10fd3206ec6264b447447d17f4fb5754a12683214a347549a9cd117e51f261d90241479521640b044b4884c8006e06796e16e26e46e56e6070964c43b057d0ae51c0bf05d9ba1ba55911db250842410042103045e72590424156e2612fa46e1ff66c1fc5295fb5f62fbb64dc3b045e4893fb650e41421c30b045ee5b710a8101ae1ae5ae9af00190c90122242616d57d4784ba2659370ec157f1771f5ed9fc3b047d4036e4cc101ad1ad9adc2a1506012226ba5ab5f9748841f551d886810a8421807258842415f801ab5ab9abdac1ac5ac9acc6914bd6d5e0a56266b65b66b97d080ded6b4df4df16f15c729cc86413a917d2fc5bc2fd5bd24bf8bb4bfcdf9094181788f98361a8d08420b30624601e243e22242c1ef061012990857f10897e806aa6ab6ac6ad6ae6af6b066e06163e42347a1e73f06236b36b452f5b36b65b21e800dba6104be56e0de847421bf43a4293f34281ea5173e51e91ff43d0b03a13f53fe3f601aa9ab1ab5e6b13a03f44683fd3f567f643c90b046f806a76a93f1425426060edaf96b0439c3f406a46a56a66a86a96aa17b07c5265ac397f5ab5ab9ac163f75a43743733725685736b21755b42f54642e52f75ba681851fd0a8fb14fc207337c2e73f967b1bb0621b93a84f163a01a8da99a9c021d504107a00cba70059e0032e1c413f53713f6095b01817c57bc067f6a06a16a26a36a46a5b876319044e840766a71d4c44c19a81916bedf718e8107313184b732a041cd9d588005ec0dc632804dd18c7242c1375019eceb0dd0e90dc97a4067767867967a67b67c67d1ad42806f3a34f957f2be5775f06a05a06a33ea5a653b5a72e75a82b82e95ad2c61ed2bd42b62d0dc8528041f51c4ff179d788ea83008754604dbd9b0dc4fa8fac0676638854c63b04e98ea0067262b6736746766776781f7363
  | 9 => 0x61ea59681975c64b05ae5af02d08420176cb4d972a0612a58a81ed97539043eea1201bafed9a04076d76e76f77177277309dd9de4384b9cbcd4c93fc5d1484076c76d76e76f77077177216453c53a0622ddd54f53f42a462282e313f5fe52a46473052c21494791a883c964309052dd2e1b06b2b52b401dae9f64ca817021ab2b52b267e0b101da5daddb54a95b02d02d48a807677207682624fe0a313f5375354f82391b3a7c432a044e4df12c88e8076576676776976a76b13d5334f609db88859ed48d4b1495c813f86e53f13ec076952d4ff1bb1b801d8dd91d9928c1d9ad12d1490abd49407626fb76376476576676776866113a5315325304d86fe76b76d72e0755334f31f0378b876309041981f93b93fc6b4ae04d03c54853e149d4f148948caa8255bedac1b90401d81be5d89d9508d4ec6e1bf1a8c2fcf6ec6a653a6af0ba521805d524cac15fe723974c32b0509c2e5d0601182e5886010ac962c30b0421504201417620a0400aa621c30b0552a58a81a5dc62a043b69520101cd01e99fc566f47e27c217640a040731732733734735184a13fd3f9ce5cec1b81b5bf13842f05a92f448dc9c5d94ad39da859fc40f01a84a6409e40318c0c1077223a7dc42a051e8072f732099e99a93d93a069068407315215251a31a001cac00000bc172b72c72d72e72f73038029d94011214f84f77323600bd4ba66a1e5196ed39c74e96682384e54b31ad4e017d0634e21a063f0eda658044a64dc3b049f43e8db4a9148ae9b70ec167746c56501c95c9dca5ca8aa9cb92dc9d5b6766e956401c91c99ca1ca5ca92a9cb52dc99ca852d807237247257267277287296b90fb4f24f11dcb19bd2d13ba58f0c6c11ea13c4ee1be708945d93805e53885e92ed90ae6f9a74dc3b0420f44c9c92cd9c89c407217234fb4ef3376714763f93fa427630a04fe8fee58f042c11361bf01bf5ad9bf9bfdc81c85c89c8c2806acccd3b13b53adae5c997dd4d56bd6c12ec5a504aeca97639058b52f12cd8f52f52d56265876c31b045fd8e9995ac4c6f46633f526c2720ee4e13be4a13e06ab518e1098c4281642c31b072a4c4241a5dc64a05d4a4c6c16796bb6b03e016e0eda528069f71928152a961a051a65870c2c1427610a0406f06f16f26f46f51d2f9be51d88cd28438d2882ea14a01
  | 10 => 0x101fd5fd9fddfe1fe5fe978978d87fd6ee5a5374739461a654219071950864173a5e9f71968100c6313056f04a97889908c0301d89fc1fd19c55a5db12f55ad3913b807ef5be5b92650e7554c95b298f706c154ab807ec73f7ed7ee7ef7f07f242f0df95da4459bdaa5b18ec10fe57c72c2a75a762373501fb1fb9fbd7914a9fcd4a407e97ea7eb7ec7ed7ee7ef5bb4ef23d593c537f20854b92a566b5a75b85a90fc72a1829d59007e873b7ea7ec7ed765553c1d84032a48c10d0e1d52a4ac14390dc9c07e67e87ea48f5762fb5b342c4f153f52956101f91cddf95f99f9dfa1fa5fa8a806f1d8514ec39fb1fb5fb99a5fc17f118c6ac83e44311b90dcba7804666553dbac965a054d52c14f92dd2e4dd538859ee9b24ec15252734ed1651e26b162a74ba53a046a14caa46c17ee01efdf81f85f89f8df916b96b5ca29ee596817e67206b76e056726133d546320a05fac8cc3d82d69d770ec11fb0eda748054e13fa4cb042c10b427a4b9a62dc1b0407b777072a7b87b97ba7bb7bc7bd26373412e3729e811ae7727bf5f66f96b07e22721099098d4c1d8bb71942416eb5a32305a410990a23223160d815dc8d1eb1be99f8c5b72374bf4726f94be6fb07977b47f5407b476d0ab7277b57b67b77b87ba0ac7314bc5281ac7707e0068760260270db8764904984981ba5aefb7190e412b85a122d5a0548b89848bdea55d08c44248d10ed4e16b4b72308fd45c9a37c77747c4807b176a7b27b37b47b57b7588f5bb99c5db49b48fdcf462602a56fe573256acb720a97c32b041d0c77547a2c8e88e418cd38f01ebdda1ec1ec5ec9ecded1ed43fb6ea014c8e98c2eb725e817697b57b66f07b926923b23a2b373932c22aedc6309048ec8acf6e900ba976057915b48b6e1f0cac129bddbc09f9691bb82e5c860127f0ab06d975c32b054e99c5be52882d50860185a964a06d765d28122f22e6371bf8ec1d97e32b07f8c8424101e85ce9e89e8de95e99e9c2d08b51ddcf5ea9eb5b888bc8ba5cb0c6c100c97650488ee1f192c1094c0bb8b8dbbc4f8f84077d73677f7a17a27a33210fedb58048a05ec83b173822a7ab728197cd995ba1bb5cc82d4842013be223b5d972a044e88902e5d0a0133b65d0e4101deddf1df4bec3fb6d2012ef
  | 11 => 0x58bd6f42a0ef95e07e04e56900060fc18600618418625a75bd061995e56f1e858cc0060f4183e0618018610618928c78c18200a00619418683d5f4dc81e87e002ea598177f5a5ba9c63b057955d80060ec183d060f8182506189ccd790795df98cd6d80060e1eac1839060e8183c060f4183e32f7b50a50a206d061208c01861061907a81f16c9ae9d81ec13c54fd6ad49d499ce1bf0ca54f95bd4b51957e15817fddb95c8308456c1e036e1bf001838060e4183a060ec183c060f5c8c1ec18607310618d3c01d5dfddf1788182357d0775693d4b40060d81837060e01839060e8183b060f0ba15888b8183e06181aed2dcdb10d8db48dc182d144001835060d81837060e01839060e8183b079088b4183d060f8183f6ba061841cdfe55ed0d47c57d41d57815a87cd5a0dac8d9d36c110e8182c0d5d8b9c0060d01835060d81837060e01839060e88b0183c060f5ddc183e6b9060810d07816fc182b53d7795615620618dcdcb99580da88d5d3718e810ed74280407a4060c81833060d01835060d818376207ae07e07b066685060e9dd1cac1d5dd95c1cd0ec5f77953a061809ad4ed4f84d0499d4e986c12f1129064ba6dc1b042e98ca0100182d7a0060b8182f060c01831060c818332a82255fd5fb5fc7aa07a0770625818367701600715be73076e4e63ad2e948183c6bf5eb5ff5335a85ed0e920b1265f35b87f91859c4523089f1d8d798cc0ca0bd49ecab000e2164085430804856053d26500182a060ac182c060ba1e98ca8124633873f5e05e2001828060a4182a060ac182c060b4182e12732e2a72205f85f7060c7fb71924113a2e37686b95e52ab5e71c34fd001827214b4526e5bd001825060994dcffc9d09ccc816f89ddcec9084fcdb84f881800fe0ff56a0018230609018250609c1828060a4ff419c182f3a306126327313d36c5ba2a713ca75dc4b056ec9d21ee58a810764108043b69ca014f5941c30b05caa5068101ff1ff5ff818200608418225b25f47b95b85e82b81f4060956cdab96e9ced6f1ec96d5cc96ddfb9ce5f81495fa048d6a84948edfca7a05aec499081d5370ec175dc64a044cc48407f876b7f97fa7fb7fc7fd7fe1f077506534188a6f200742130446f65e55e600754270569c4a4ac959159daa11c5ee95c5f89ecd7896c9691cf9cd4032a5dc14ef7ab6b50fc1200fe
  | 12 => 0x418aa062ac9f460818ad062bdeb818b16ac11ab5ab9ac5ce5abdac018b36b37726b672c6b86b46b5062d5ae48e1da5dd1ebdcb5afdae9aedb8018b77f67bb2a17217297e2061a418717f476d7f206094ba400629018a50629818a7062a018a9062a821418ad77e7ad062c1aac36ac6ad6b07386ae6af7e94f16b27716b572b6b76b36b44f26b823776877372c6be6b96ba6bf2a06fc7217ee7ec061f400628c183c0629018a50629818a7062a018a91e1117f0183f062ac18ac7e6062b5df5eb018af6aadcecbaa05aa9aadab9ab1ab46d4182e23e7e77a5062c1ac1dbdacdca5ac5b95ac9dac019508c1062c018b16b52347657707296b66b76bc6e5062cc9f4aedbf5f9df95af9fb1b99b9dba1ba5ba8006281fcc18a10628818a30629018a506299ff43b43a81a49e19062a5f8dde818ac0e45b76384200be5f372266e63133c73263e66055ed96061c9ef41864259c97ecb8021d506016613e8ba9c32b045c1f915058c2c17e1087410804bc59f8032589415f7921c30b05d2a486810018787eb061e4187a061ec187c061f4187e670c632109058a19c2a5b28ec1061f8187f7b906281bedef1f8f28c842414757b97e4206a96dc3b0442b1678edafc3b059e1d768ca814756bb019cdae01ddae80061c41872061cd8c8ee59c81d99b9ae44d9d7718a8113a00186e0609defc4c4182a17300a9752040061b0186d2646252d88d8880061ac1824061b0186d061b8186f061c018711fb4e92b15a26260af061d1eb98896f98f4facaf5bb4aad1958b4ed0ede58f0c2c177f7b01ad7ae75a942a040061a01869061a8186c061b4cfc2d42c91109801825061c501d5b802a1d4012230e277d56f5f220b0fdb85804df0c8807b8061981867061a01869061a81b818227e20b20af061b9ea16f95adda15b418740a10c7b1ea5eac4dc23ae63513a0ab6360ac5e3001865061a5b996f94cd7815bd6a000618c18640619418660619c1868061a58e429c8ed6f01820061ac186d6e8061bd8d178828569024636330a35e31fd7796e576b26457d5327275a91fa060bdaa97b9ab0006189fec18630619018660619c18683394a31a1cb87649048fdee8186a061b47cddc4684cc9d85e95885b8cad97e8dc17e000618018610618818630619018650619818245b9061a42147f1295e917c57ad5f0bf03d97f9b8888d4bc8846e80061801861061881864061958d5683b7298e410a27b2
  | 13 => 0x6d7725281b5dc74a0771ff9ac1942c61b0650f186c1246d94e63b047a6d7650a810019630659019670ba743961b04193e1e56b6062d14a10c681bafed7a06e9ff9ac11e3fe6321906d75d0a81d74e63b040064e418f2064e8193b6eb32547e063d4c9c19371429840a1001938064e4193a064f0193e0b1060d87ac6acf9018ac3e23f4edc6329056d2eb7262815b4984c63b06a2e59281322001933063b01934064d41936064dc1938064e42b178e1da586c17241a51b73be063b8193b064f818a6062f149c0372d4813ed17f062f418763be060dd4edc61090418bb060e01a81e25d3186c106a625972c61b04025d49412418bd752c61b04d38aacef42810c8ca1d06814a1b8dc75a0418ed0a107ddc7e64b046f2e31d0e8100fba84043ee0ca01001925062f819260649c1928064a4192a064ac1f95062ec6a8ec5bdc6ac18e1064c52d0187f3e11731ac0cec81a821a81ddd844256b73af1b83ae14ea8e9400649018bd064981927064a01929064a82a5e997b8ec018e00793e0172062c002a5d941062b47a01c9ad4eb46d8eb01ec1e818e62684297743a80a9732804e8b65f90ec10019200648419220649018b0060a3b71906414251a217a06e0706b12310018fe062dc18ff064801921064881923064901dcde818ec6f007332b961a0418b9064a52b1fecc0629cea81825edc96090419418ee062fc1ac1cdab914002d4c9811a1062c88a5706e3037294a01175061bc8b02e94ca01528731a069725ce8153a961a05cc6582c10b53108040063cc18ac063d018f5063d818f7063e018f96e5367141a018af063fea5ee5ac106c005321304186637e0a9753805fe018a7680063bc18a8063c018f1063c818f3063d018f50683632019018ab063ec1a45d418a537c5c02d4c901061a1fd935d80638018b1194c451018bc065b5c943a07727992c10018eb0629018ec063c019018e233f5785818a70655d35a561ac018e94300018c18b5196c96bc0063a418eb063b018ed062061b51e12b85dc724b3e9319ecf0018e80628418e9063a818eb063b018ed063b8184b99184cf1d3a40629018f4477060bc18bb71886413747e53ee1f18ac17ee5bc40187dbac975a04c0054326041868062e45c802d0c901b4c972a06d325ce81ed9721905cca586c154efd521cca810b85328059be16a58e810ba8548040062e81873062ec18bc062f418be062fc18e04d7f0cb8f57f061d818e651688d9dee3b725da417e1edc964907b7258641062a4187a284c85564061842d50ca01b5ca74a06d725d28156e062c99e4fe40062cc18b4062d42a1d0e0167766456c1e40ca7438054a1d068174a961a040062b81867062c018b1062c82e150a01db87619041878061a2e365d681060d7990c8641060d81835d97e64b040062a018a9062b018ad062b891018b43343357b077532306b00dca970402a58cc12fa0018a50629818a7062a018a9
  | 14 => 0x163e53c061c1ce5ef9eaccac3475975c63b04a941a270fa063f00067dc19f8067e419fa067ec18ff160161066e9dc89c83edd52586c1067885a8ca1506810678c5b2e329d6810ba8328044a1ab6a3250e81b8c943a04372a0a0100b8326060aa586810b82108040067b019a5067b419ee067bc19f0067c419f21655419b77be6b427723f478066a019f8065805852a01911e418f2dc63219041960063cc495d5318ec13c4941d0196e49b809e019e327a27c27d084c84a5e12b12f16012e0019e90668819ea067ac19ec067b419ee162061ada13e4a51267bb562065b419a556c064f40325d841066f43dc9d819e10b953280418ed6599848612a58e810702781d1bc4ad1b84a819af065f04f2e37256810bc0a00aad95e63b0765f98ec1b4d952a0438654b186c1060d42c800678449802ea1501854962b04c0dc985804c3500ae0019bc065d419bd066f819e1067884d419a76a4065e14fc19e86a15645b10f8954c63b0448eeb7256810019b9065c8192c066e819bb066f019bd066f819bf13252f26422c465007543504197406791e404b51d0192d46530193c43552d0671202660680a3985c63b042a615201364badc85a043ee952010ba54080499951d84281548210a07b661da410a1b4d982a0660b186c10019ad066b819b1066cd0a448819b90e543a0f7062d40066b019af066c019b24380848419305ee5710019ab066b019ad066b819af066c44908d87f88c10dc2066dd4e835a007b1204671f943873d0b9062cd2ad811ff01f02b5ffc8b960fa064d40066a81963066ac19ac066b419ae066bc19b012352777c23522f4360659819b6063f94e5057f00dcb42041e51947dd0d81935062bc2dc38c18b15839130f300c9613059f90901e4d14f4ae3e100dc645042a419371a87f8064f48b7b7104241064b50ba5cb106c142f22c23844006690193d0669419a60669c19a8066a419aa0fd0b9641804196622842f775064fc18f75320f843f064bc89418a90bd06d0a5365d318ec122f14183c0f9065bc18f7537065ac2d4c8201c97321904396d765ce814290f72320019a0066883dc1975063c81970006432005bb40065f01935065f4197e065fc19a00668419a20f522142876e064e019a8063c14ac2e58c6010f04374280aa0649c18a10063103042d018a20a97428041924987621904ec4032588c12a76e8064859c5b9c388150c82011f11f27ea420063f48a7b65cc641001974064b418e7065d41976065dc1978065e4197a0ed6245b71e71f94207661bf00dcba704184192f065ec197d0639c18d0bd08019a1064fc2f818ff757c0190788032e1cc1066897c07d7b721da4100b9644047ac1967b5dc84a042e50ca013375f1842c61b042a610a015155620ba8428049f4fd558aa1318ec1282dc7c82c9d0b186c13f2
  | 15 => 0x41a285290668a98c84241068b0657b0688819a312a3eeedc640904183f060b04a968078019b8068f41a2e069981a656fe0b1063c50c84734067ddcc01a3f7645221c7c05c42e371f98ec1065dc0325ccc1064e00069dc1a78069e41a7a069ec1a7d1f02e21a753306a8c19eb0fd4f4524067f798c84241065f819630a3edca609046e42e148601321a60b042f419b3dcaf63b053e05df72798ec172285c932a040069bc1a28067881a70069c41a72069cc1a751e82fa4fb077506068ac1a7b0678c3d439c7914adce419f32ba067ed3f019754ec0646342fd067b99064f06a5ac46b576b60661aa6f3060b4ca73a041a2e76407b732a61b0419419c3ee15201067cc19cbeee1ff9ac10a9130001a6a0688c19bd069ac1a6c069b41a6e069bc1a701e32f54f60723c1a265355ed066f802e58d010ef1be52506289ccc19ed00a97610403b719414e400ba86705b62b2f4720ed6321905a9c19e20ae068c16066e81a2a1ab07f4aa5718ec11ac6ea0aa0a01a80b8540806a1758ec10b10feda8805c884c81a21165b4da92a0402e4c981a92c61b042e484201001a3c067d41a3d068f81a3f069801a621b567f2e14e80643019f8069901a680e24f8061d5c98193a1a44e94b95bb065901929edc962904690695a8819fe19bac18ae975a64b06e32a5e816f90ba973807b72a5a417ad1792a27326ba0ba1ae068945b19c40068d819ef066a41a37068e01a39068e81a3c6796e61250b4067e5f953c87f0b067ec19f20698849c01908441066c0032a5c4106780491384031885413b427e063b4193b064802f45b838ca6419a81f67293421a6779177405f82d868018ad006adad837c6980068c419a4068c81a33068d41a36068dc6a92f595b40b74ed4ad6fb5b94ae6060e15258ec10761a406c001a2f067a019a2068c01a31068c81a33068d01a351a8063bd9c8ad12ec18686f9062c419eb068dc1a3b0668c2d403261c411a34ea27c4bb00ba760042ea61601067c419b80fc064c82f12a418f9063985999cd1066842d859d4c9c882f419ef38187f066a40372a401edca61905b90036a608100a9613065ca986c10fed988045e5db05a831710a917206281d0a986c12ad001a24066f41a25068981a27432a61b0419ad17adcae64b0419be85ca43a0419ad3ac066b214a586c11782a62a70019ff066e01a20068841a221785e9066ec1973066ac3a419aa6b5066a419a616a0aa0b2061cc2e2a5318ec10ef0ba9428042e40067f019b5065bc19fd067f819ff17526b0fe061b4187b066e01970edca6490419a70e5065e019a26b10019fb067f019fd067f819ff1732a70688c1a25065b83f039018fe0c1a290019f9066c819fa067ec19fc067f419fe067fc5c8fe1294e066d41a2206894196d4b506e06695298f224
  | 16 => 0x419f2169174566572234181aa006be41aa17a5061c0337a12506b8d4e65421905db891c006ba01aa106ba81aeb06bb01aed06bb89841e86dcdcc706a901af1068f18e12901a3d069d018ad061e88b819b137a17e22d1ab1ac501a621ad376069fb5d798ec1069fad35d4a81001ae506b981ae806ba41aea23e067b53908bc1abb259c85b4c953a04888dc9da50b8c954a045e4d0fe001ae2069ec1a3506b8c1ae406b941ae606b9c1ae823b063edeb15b91101a7e06ba81aeb064881aed066f05a19855f81ab60608418bd068fccb41a6e53f32e06adc1a3a066addf41ab977f06bc42ac1aa8185854f88b3727996c166e223a7c953a05eec006afc1a78068c81ae006b841ae206b8c1ae406b948e01a3e0a9063e1ea4da95ace069ec1ae706ba01aea066e41aeb068cd8f82ea6120157a06ac818b9069a95ac19e406acc19a7066ac5b42987e0c0b516e069f87e41aed0b70b6e653219041ab3532a61b042df72b996c1d97e65b05ec002950d410b3b8ca54a04d9c2e10ca0136584ca53a0610a586c10dc842804006acc1ab406ad41ab706ae48b15bc1abf13953056076e06680bf9be81f4192207b001ab2069ac1a2506acc1ab406ad41ab606ae08acc94cdd4f81903069b81abe06899984689756e581a31068f94fc8f180698dd068dc7d419ba656c81a395b8335061dc1a7576c069981aa909df01f029c1e828c1a72064b07f42a8cb82b43c0022a0f61fc73e1fd001ab0069a41a2306ac41ab206acc1ab406ad41ab622932333553c062081a6c6ed06ae41abb06af01a2463f555b146ee0a5068f01aa653d23a06985b068d47cc7d1de819b813f5d6c01a370f51f51605b633306188353a0f23e2479069cc43636f50699060ee46806a9c7ec732c372204bd4b06d4181d84930a38b40d0eb3d1001aaf069a01a2206ac01ab106ac81ab306ad01ab5228068b0cd14ec1841a6b06ae81abb0688d8f85fd456b4c1a3b06a954f08e41a60681a340a0066dc4f965af068d84fd6d4cc81861009873705d901a71069ca60c84241069847c402ea15810dc8328041aa21f600c8531043d371798ec12c7c46b991f673a7e0743960b05cedf91dc8da8c8e9724ca8147000dca5006a324ca810feda58042ea08601eda8769048610c281b5da84a042ec0069fc1a3806a801aa106a881aa306a901aa51f8064843726120132352a401a3a06aa819f20d4e93e82068a94ac8a01a2f241a230a5141a250698d690c85da01a612f9068c859c1a750bc0fd2fa001a7d068d819f0069f81a7f06a801aa106a8c7d83a36e1d8241538068e01aa8067c18ac4881a214f9
  | 17 => 0x16e706ca818b17b40096413058edc8dcbdec11eb2ea5064100c6415056a90b046e806cb9ba4031840c1754a61b057c85323066c0006cc01b3106cd0a73a942a05ce990a8153ba64dc1b041d9082015ed942c10b04006ca81b2b06cb01b2d06cb81b2f06cc0a8c4068a5fe5fe0193b5296a306ccc1a336b9068c9ffc1933068b81a39068ed6f81a7f6a4063bc18bc0ecba88054c1abc18a36ba06295af1ed9af8206bf81afd52d6bb62e6bf6eb53b63f53e001b2a06cb0a841aff069f01afa7a57a6001b2706b801b2806ca41b2a06cac1b2c06cb4a80de96cc1d8198306b8c1b3006cc81a2106ccdbf01a6c06bed9dd38d5eca841ab35b406bf018ec062e49b419f0068bdf849b09c42541afd591001b2806ca81b2b27f26a06cbc4cc1b356e1001b2506af81b2606c9c1b2806ca41b2a06cac9f81d96c41901ae106cb81b30067fc1b31069e46ac1a6a06be59d5385784dc01ab15b206be818b726b0bf5a22019ee068b49a83842c01afb062881b3433c12e5a122a0b5753960b05ed48614c28174c932a042801f8372a120113c06bb8c754a047c75d63b04006bf81ab706bfc1b2006c841b2206c8c1b242772d43715aa06d741aba06c9c1b29067e01b2a06cb59e1bcd6e81a6306bc92e87f01896ac81818b006bcc9908bc699eb8c1ef346d95e80325d4c1975c61b0771f996c13ee371d2811b0064135001af906ac81afa06bec1afc06bf41afe06bfc9c8e916941a1806ad41b2206c9019f306c95aa16d41aed669063ac1aa5756981aee062ac19e20688498c5c95d47a81af46ae06bc42d0c82011791330cea9f3ab001af706ac01af806be41afa06bec1afc06bf49c1af01af03a52273a25a306658406acc1b20068e81b2206c8da99dd88d41a3e16f5b3667063a47d48a1b5a4132231062a419ff3a92323aa7ed78e9ad365ce81089805bd5c879c5dc1af16ab001af506bd81af706be01af906be9e956c5a881b201e64991e8555c4006bd01aad06bd41af606bdc1af806be41afa26d0a637f3675a04c1ab006bf419ee06c801a6817a068e41ae86644b02695b06af06a81685ba419fa06ba418b9062988e81a6957122e063bc19bd067f08e41a6e0fd17e06aa95c08fa16a5868106aa823a106bb0e3a33a51b71b61b834006bc81af306bd01af606bdc9ad9ac19fa1f723c06beca77742a961a051bac954a042e90820135912a1a5428510a050a1d4681751960b04006bac1aa406bb01aed06bb81aef06bc01af12640098747041f0dd55d8906a981af3067901af6068f85c01a2f06af8182963a4a61625a6069d95dc19f006afc1ae1061f08c159c89019b3
  | 18 => 0x4006e9c1ba82ff0a05bea7dc63a041af9666632c10b04006e8c1ba507d06cf97e8206ce4196a06ccc1b3a771061841b6606dc0006e901ba52fb06cd81af606d941b3373b001ba106ce8be81e81b6d876963b0401d90c013fa7fd001b7e06cdc1b7f06e801ba106e881ba306e90bdc1e0197057d5f20754cd0c1b3a06bc84d8ab41881b7406eac1a20077480150c8017fc06dd55ad8e08843060a81af27bf06dd81b787f85692ae1e626a06589be81930065e0eb4f917d0183c060ec4001b7c06cd41b7d06df81b7f06e801ba106e88bd41d8ab0c065b95ed7c01cd12c1b3806bc04d0aac1801b7206ea419fe07541fed5a88821d2e4ec11b41f4060a01af006dd1fd959c1bad06dacab02ac9a019602706f808183a0d7c8192c3e24783ab001a713ee06de018f0001b7906cc81b7a06dec1b7e07316c07206e825ee59681060dc1aaa1f75ef06ea90803b690a0122fa4dc53a06eb71d2810ba432804006dcc1b2c06dd01b7506ddc1b782ec06d62f5ef067d41b2f1f95f062e1ac06bfc7c81ba53fb07a22b001b7206cac1b7306dd01b7506dd81b7706de0bac1b01b341ad065915c57981a4706cb81b7b066a8a841b7f198b97b81b7906b9d8b4a8dbb14cb186c1076060c01923328751a0579c5f83b6a1201a8dc53a04006db41b2606dbc1b7106dc81b732e650b881b7806da019a506d941b2f001b6c06db81b6f06dc01b7106dc9cc55adb9418c206dd41a7006d8419ee063f9b895e5b997f5606b85f9cb841b30067f8006dac1b2406db01b6d06db81b6f06dc01b712e40656e87616ef45cc09ec193d56956a6e45bf06206c9d8d81b7406dd41a7406dddbe9d89c801ab227a3c1b60067b418c1b791f406cfd66394e063a381a7c06cb93063e9bd01b3306b801a26068ae1db186c1876a91b04af9a8d893fb6a4641067ea1db706c1063eaeb7196812c1b2a6270ba5438051c8ced1bdc9418bb0eda538050dd8828153a972a0658b042c1972c10b050b001d080c1060e4006cf81b3f06d801b6106d881b6361991ee41b693380698b194c8641063c15a9cac75b46e30eda73804db0006cec1af406cf01b3d06cf81b3f06d801b6155ae14e818615af481b64068fc1b36066f661d8424106abc26b56607286b6216c43250cce5fb001b3906bc81b3b06cf01b3d06cf81afc064adac81af506d89b889a01b2e26a06cb4f9818b43ad6bf001b3806ce41b3a06cec1b3c06cf4ac527b663e066ddbf41b6106d8c18e53327b3068f01b3306cb14ad5951f461d4dd90a816ed5f86bd1cca4006cdc1b3806ce41b3a06cecabd06fb064a019675356af060f16a8d06cfdb94193f068e81b2b066e018aa
  | 19 => 0x172206fe9ccb186c172385dc73a056a4006f941b7e06f981be706fa41bea06faccf82fdd893dc1a15201ba106fb89ac1941bf45d989a801b711ee976c61b041aad06da08a4006f8c1b7c06f901be506f981be806fa42f59ed8dc1986d9ea9eb01b7706dfc1af53325bd06dbc1bf5065d41b6e7607af2b563a2b91f1a8dc43a043b6a160166906ddd3bcad93b6eb71d681a5dc43a04b9c006ef81bbf06f801be206f8c1be43370b867a061381be706cc81a70065f01bed069801b7f065f9de4406e9dccc1b3806e85cd56c418a1066e4b98363609e0629818a34ac06d8890786d9fc006ef41b7606f801baa7664ea0a477d06d9c006ef01b7506ef81bbf06f841be23350b67ae630065b8c381b7806cc18cc1d53b81a3e06da17c81d0277806d801b7f221701b6606dbc1b677a8001bbb06ef01bbd06ef81bbf06f801be13340b5060e5b858bde06f901b2f060e0ed41bea677776069b4197906df0197b06e91cc01b357325ae0658490c18b6081b6b06dc5a3656325d8cc006ee81bbb06ef01bbd3330b4065cc19a106cb9af41b750d8c96001bb906dc81bba06eec1bbc06ef41bbe06efccc82cd9d58b5c237068a81be206cb41a6b065dc1be87b34f806de8197977406da81ba272e06ccc19727305ac06dbdaf1ad019a0061f18cb106c100c9413041b722bfa5dc63a061da506c14e1068a538e587102c1001bb306db01bb406ed41bb606edccb02b578018317a14f86b9501b2776254c990c68162924eb1dc98a97acd062b5dd4a2cc673001bb106ec81bb306ed01bb506ed81bb732a0ab06ac02a018a0061fc1ab10678818b706ee41b2a06ee81bbb06ae81bbd76006ae41bb006f801ae1066e818b906efc1ae0069d5db01be27f206f841ae206dc8192506f8c18a366506de9c98186606dec1b3572772806ccc1965065d81b325b8091062b0182f77806889dc5dc9dd16f5dcd799b9c006ec01bb106ec81bb406ed41bb63290aa068c81ab806785306ee41ab906ef0187f06afc1a74066e41ba406b841b7106dd16d018a206de5c941b7c7777267277700659019755b7001baf06da01bb006ec41bb206ecc1bb406ed4ca02a41a3162b069bc19a1623481bb8069841bbe06dc1da81b7872406ca5c95c99cb108c1935066a81b7a3cd627081b7206d8dce01b7c06d941d81b6606ce48a1dbd9a92f0006eb81b6706ebc1bb006ec4c9c2a0182c6b47a13c1b2240ea1db8206d913c81b3f3384f34ed2819ff062a4006eb41bae06ebc1bb13260a7752941b05ac9cef6ea506413a5065c81b3b4f000431030578c506295db4c9d90281a74dc1b06593042c1668
  | 20 => 0x41c37070e01c39070eceb84bc8a1ec8182b0b86c18c306fc41b67060b1fe81c2e061e0df52dc1c671018b4061dd22796f006fdc8981d8ab81a6d37b33d36032c37a0b85318040070cc1bec070d41c363ac06ee01bef06e9c1bbf06ee41bba063a80070c81beb070cc1c34070d41c36070dc1c383ab12c6ee075067941a630b500a9767041bed070e81ba5069a41ae37f6062e81a3a071801bf37b606e9c18b00b100ba756041c29063e01bfb33806ed861c1b2f06bc018e7fc9760904cb81bb4001c2e070bc1c30070c41c32070cc1c343a71280b151eac2070dc1ba27f36e9070f449dba819e17e9062ec1a6606b8018f1064981bf033606fe818ad063d81c274fc3b8079001c2e070bc1c30070c41c32070cce9849c1bac0b04cb7aa7a9070d80372e8017f137006e981c3b0ac7e7063d0372952014f9103333a5c963a041b2906ba91f81bf5068940070a81c2e123468063b01b2847d001c2806f841c29070a81c2b070b01c2d3a11221fb004321105fb01be3070c01b7b06ce41d81bb3070d81c3906294306facec41bad06fcc8c0906bc01a7e23e06832f07248f216fe9770ca814e8001c2506ef81c260709c1c28070a41c2a070acdf83fc1bfe061a07e01bbb7ea06f841b682ab062901b3706db01bb106f9c1c371f3068f5b84bf1a89d5318ac122d06bb400708c1c24070941c260709c1c28070a5be8df03f41be43680a8063241c2b070b41c2f06dddec81ae73be178369070c41b2906cac6a1afccac1c331f106c88e070d4ab59fc3061993bcd993c5da5dc73a040070841bba070881c23070901c2537a0fb06e98c87182c106ef01b747af06eb01ba606e9fb73d8ec1973c60b06a370ca81218730a045e8006fec1bb406ff01bfd06ff81bff07080dd03d41ac19ed66f07e15e06edc1c242a1069f41b4ca81c2a6786b61bfb718a4106e981808cc9cd72236b200c760304a8c1beb06ef01ba30a975280567e136706e8c1be15f2066a9f90ba8cf59bcbb982265c006fdc1bb006fe01bf906fec1bfc06ff5bb8dc03c43c1006766b07a681bb3070801e1e989f41e41ae506dc41a79069070999d1acbfb71824106e88187406b981bb722f26f4c7fc9d5cc0ec41c2812606afd1f9cc82901b7a2ae1858019a82317732ac23b0a2428731a045842885e10ea58681fc9876904192866a731c60b041f05001bf106fc81bf306fd01bf506fd81bf736a0eb72e06fe9e81cbc36a1d6016f006c8803b6a141241c210792a9371ce8100ed854041e97901e55371ce810edba58042950ca01a5b964a04006fa01ba106fa41bea06fac1bec06fb41bee3610e20e106b60b101ba477706ad81a6a6a3065e9cf81ab82216e873d
  | 21 => 0x5cf81841c3e24196c071a01aba3ea28507190c070999e40072841c3a06fd01ca307290fe85ec18c1bfe066e41801c3d06fd4196b064841c2d071981af8112ca97649041c246bd481c304c186f06ef41c63071902071b101818686775d6001c7f070e01ca1072882060a01c3b070a41869070ac1c2a001c7e070dc1bf1071fc1ca0072885e01801ab4070e81968ca97619041b2006fe81aad06aa00071f01c35071fcfd41c260fd1630fe071a40071ec1c3406fb81c7c071f41c7e071fc1ca007284fd05d5968f070dc1ca3072941b2006fbc03fb714106ac8f88187afec9769041c3b0d8cb286c1060d01aa3061ec1bf545290d068980071dc1c3056e06fa81c78071e41c7a071ec1c7c071f4fc05c59064f9306cdc1af90076542041c32071f9fe41ca006bec1bea065809a4abc1c6b070881876070ec1ca806bb4196106fcc1a7e069f41aa106a821db286c1876ca0b041bf806b99ff01b662ba6be00ec95204c00e9750040071c41c2a06f901c73071d0fa85ac1bee066a41c2d06f951f4193c063c6a5f71ac17fb6ad0fda9880403fb69c1fea54390403a9d4011198d98953698e810609fb6bf1ac1001c69071ac1c6c071b41c6e071bcf8858c03b5d581101c70071c81aed06ef0192f061a01824061ac00719c1c2006ee81c68071a41c6a3e0161249b819f8461722edcfa6b048e45070881bba064c01c2b0a306ce01b7806fc93a01bea071e01abd76c064accec1c29070a81c7906ae41be80c1bf106fc01c3206c9c192d069b81be3063f0193106fb7b7f2968107f63c07a001bb7071944f8182e06ad01be1069b000718c1bfc071901c650719c4f5bfc223606ffd0f5bf89a81b7506fbd395da41aba071d41c2733a1e733806fe40071881bfb06ed41c63071901c65071981c683bb13c101af423506ff81c6e2e8064b0edc79dbf8036e1cc16ee06dcc1bed3a94e31a42366be43b6fc06826877d06cb81c732ba2eb070981afb069a41bb606ef8e9418f7060ac1be806fb01be607b06fac1f18b8a9018a40ef1ad1ab63284dc73a040070fc1bf8071801c61071881c63071901c657363b81390e2065181bfb0719c1c68071a41c6b7ee071b9ebc1c1ed9cfc1beb071b41bb57b40073213041c6e06be41bff071c1de01b223f977a06d9878dbe81c01b3d06f8dbe4195ae818a10a42108041dcb9ccc1a529a4b972a054a83b6e9201681f0d8c0070e81c3b070f01c3d070f81c3f07181cc4ecc4d019ff067b1399ab82f41801c62071901c665ec06eb8d7b70fcba88041c684dff81c67feda76905abdfcc29c1c680da75480418b518189e7c33ccfc20a80708c1b3606fedaccfc80070dc1c3b3af130063f81c2106bd81a6706cd41a3f34c001c3506fb81c36
  | 22 => 0x41cef070f40072f81cbf435071981c30064e41ca8064e81ca0001cbb072f01cbd072f81cbf073801ce14341b506be41ba80738c1ce4073981bb50739c1c2f361073ac1b7f06ea81caf064073b41c7c071f41cb0072946d01cb30c1cb906cc0d881cb6201cea753ca1b040072e41cba072ec1cbc072f41cbe072fd0c86cc1ce10738c1b3e073941c2d062e41ce7073a41ceb072d41bae06eadc8c1d12a129c0072e01c71070ac1cb9072e81cbb072f01cbd072f90c46c8b081c74073841ce306ec81ce4070b01bfd070d41c6453a06ef81ae006afc1ae306e841ba506cc01afc06eb81ba70739d3981c22072b81cb1001cb7071c01c2a072e01cb9072e81cbb072f01cbd4301b107918a141c73072fc1ce0060e81ce106ec41b3c070ac186633d06bc019a1064dc1bfc072ac1ce62f10718c18b706ef41836581ba0069cc1ab2009753704afc1b252243374600699c1872071f01aee06da0186b062e41c20071dc4cc1aff072bddddd4f706c115390214c42014a333b18197506b064e5bc4193a140072cc1c6c070981cb4072d41cb6072dc1cb8072e50b06b41d4f8c032a5941141c6e072e81cbb06bc81b79072f01cbd06eb01b37070981861065f01b7c064c81ca6070f818b2072a05d81a6e0729c1b7b1ab071e8196f06bd01c7827b06bcccc4ccd49c186e0619ddb818b5072b41aea065cc1bfc060fc1cab060fb25d08641a9dc65a051fdbb5d3698e81066001cae0719c1c21072bc1cb0072c41cb3072d109c6a01c01b43081c6a072e41c2206ec81ab9070e81ca406ed01c2b061f41a6a071c41c7206fb41b01ae606fe072f706da01c7a53b060dc0072b41c66072bc1cb0072c909822a0071a41cb8070841bb1641c3952f581b2d070881c7006d9c192e53a001cac071941bff072b41cae072bc1cb0072c41cb24251a606e06b27f071a01cb5070801976071b41c38072ec1c260085322041a41ae3071b41c72108c50d4ad01c70081c2806acc1ab506db58070c81c30001caa0718c1cac072b508c1c6606ff81c36ca97609050cc1c2e064fc1c30001ca8071841bfb072a41caa072ac1cac072b41cae4211a206a070f81bfe067072841c64072c01cb206cb41bfc06b84197206d8d4a818a80609df881e4472b06bb0ac54d41c7306abc18640709419e0062ac192806bdc1c6e00c974504232b071cc1922071ac0072981ca7072a01ca9072a81cac3ff1a006806ff018a1062881a3d06294182f072b81abf06d8418a3071a418257e0061d418266e2068fc1c36001ca5070f81ca60729c1ca83fe17f0672780647c1c6106fe4196f070c549c1c6a06bf08070a4196a141aad06ac01ab13a1db292c1081c3406c901c67071a01c70070b81b7d070bc1af4001ca3070f01ca4072941ca7072a4ff05f4194bb001d50c41321678
  | 23 => 0x41cf806fa81b29066e81c6d066b01975061bc1976069981977065cd3d80073bc1ca8071881cf0073c41cf2073cc1cf4073d51a07a42c58341b38072ac1cf8061c81be91700718c19b9071b01c7b070d05c41bf50719c1aab066c01bb8065c01bee1c197176b0fa7aa066b01b270c1c39073a019ab066bc1974073d92f8197574dc53a04aac5f8ca00073b41c60073b81cef073c01cf1073c919879c2bcb283b81cf5073d81870073e01c6106c9819b7071a81ce3071cc186c07194c9c3bc1ae800c960304aa51f02ea54a01070bd486582c1001ce9072881c3c073ac1cec073b41cee073bc2ac77a5670065e4ee1ac52dc1ca5073c81cf4071981b2106dec1bef38cc81cf84b8071d41aa5070cc1cbf1ad06ec81ce20669819a9001ce8070ec1ce9073a81ceb073b01ced073b91847882a91181a79073c01cf1073c81be206db41c3c066c81c657a4063a01c2d06fb91c8594197477a5c1aa406c81ea418eb066d81968070c81b3106efc1ce1081b624f7066a03066a52dc1cf7061d5a061d01fd9725001c3a073a01ce9073ac1cec073b51807842a50141cf0073c8db41c6407388db81c3f073d81be64dd8d406de41ca8001ce6071fc1c390739c1ce8073a41cea073ac1cec43f1e00a8101a77072881cee073bc1cf006f801b6b070e8db019b00718de881c72063981c2b163065c9506de01baf4f57a7063a419660729c1b3506cbd24cdb419a706698196b4b5065b185c1f5c8c0073941c38073981ce7073a41cea1bf0a70c1ced073b81afe066bc1c62070a81864070f4a881ae0065ac19a0065a93accf81b2e7a06ad001c37073981ce743d0a6081c38066b81c61071a81973065d81975065dc00738c1c7c073901ce5073981ce7073a01ce943c1bd0a53003b728c106ba81ae906bb41aec06bb81cea073ac1cec073b41beb073b858c1c36066b003b2e90106eb81b68073bc1be706bc01af167406e941bb006da41cf136a06bd81af706bf01cf36bd06ef41bb806e843267071c81cb7964ca0b041cef0728c1ca406ed01c74072a81cac072ac0072fc1c78070c81ce0073841ce20738c1ce4073950e06e42841bac0739c1ce8073a41cea06fa01ceb160070cc19a906fb99c81ba306eb81ced06f941b6206fc01ca0072841cef36806bbc1b01ac1cf106be81b766bb072981c75072e05072a841b8081be3070d01b3f072bc1ca206edc0072f81c77072fc1ce0073841ce20738c1ce44371b80a006eac1ce60739c1ba5073a01b6306f9c1cea13f070c81bed06e881bad062f81ced06ea01cec06706fbc1c7f367073b81ac1a81ca7501cf06ba081ca17e406cf92e01c6e6a6070f818e306ec9ca01bb0001cbd072f81cbf073846dc1caa06bec1bb5073941b32073b41c74
  | 24 => 0x1001c73074841d220748c1d24074941d264791fa0e2069785103081d29074ac1c74071f41ce3070981c7806af018ef060981bff070913e9df01be0074bc1bb2070fc1cb6072dc91819256e8001cff072e01c72074801d21074881d23074901d251f90e106874e10308192b062a018e80749c1d28062881bf906ce019e9071f018e4073d0fb81c256f9061f81c7706aec2841cf30728c1bfe0739018a777b062a41bb1062ac1c3e062b01cb5074b81cb606a9418aa5251419246e77687ba7b7001c71074801d210e070d0819e8071ec1cec062ec1cbc0738418bc0639c0071c02fdb101c7a066ac0071bc1cfe073fd1d42f9a2c1cb0071c01c79072fc1cad062d00073ec1c6e073f01cfd073f81cff074801d214741f50bd06464a201aac07a073a41d24071bc19e5071e1edc1cef072e41c214a57ad16406adc1bad064a019e97fe070e81bbb072c41cb20648148dd901d80071b41cfb073f01cfd073f81cff074811cc7d02f018d8241d23071b8e801c77070801c7206ad819bb06fe4dcce85dd9ed58e01bac141cbb070e41d290738c1cb00739c1cbd063a418f4083063fd46e27bb177001cf9073e81cfb073f41cfe073fdfc07cc1881ca906fe41d2207495aad2e41bb97ea16e06ae458c1ab27fc001cf8073e81cfb073f01cfd073f91c47c82e93f83074801d21074881b7d071b01b310749c18f8061dffb5d9241063e81ca7062cc1a7d066c80073d81c69073dc1cf8073e41cfa073ec7c02e1f505426073f81cff06ef41d2106fc01b2f071cc1ceb06f801bfa061d41c6e06ac81cea063941bf5072e41bb6061fdd4e58ac14fd0c187b4fb062800073d01cad0719c1cf5073d81cf7073e01cf9073e91b47b82d920c1cfc073f41bee17506cb419be071c41e41ce9071f85d81873071b01ce83e3469077061f4db419a206e981cb97af072d53f01cbd072f03b5d4e01061e53e4187e001cf2072ac1c65073cc1cf4073d41cf6073dc1cf846b1ec0b46d01eb073ec1875073f45cc1c6637806cac1c6f17406fe01c6a06106ab81bf1065c9db81bb206d941b2a06e901a38072d01c3c072f81cea072f4b0819a2379073b419a063032c074841ceb380073c41c64073c81cf3073d01cf5073d81cf746a1eb0b368f0c1cf9073e81cfc071941b2a071b81c3606fdc1870071a41aad066c81aec06fc0276d06fa01cef06ca41c3b073a8e0739d3dc1d20066b00073c01c63073c81cf4073d47a82c8e527
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 25 500 25 0 start).last = true :=
  by decide +kernel

end CC8

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 25 500 25 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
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


-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, false), (3038, false)],
   [(1385, true)]]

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

def blocks : Nat → Nat
  | 0 => 0x43dc6a83e01c43ec1b43f41d43e45b41ac1bc28d013bf9643190460fe0fd074310807fb6d8e411c5f45f05ec5945f85fc58d486a42c11610dba528043a8012e12617f1a11a20874318041dc907e07c283bc3c068c4c03c41a42883d04cc3d87134136743b90b04513e13d5590e72be58c424170150c420179d52d8ec1164004805e45e85ec5f090eb17e0ec13c0bf0f1fedb909041e82fc907f0a10a0721b90b04a2cc34e004943f45d85dc5e05e41d818bfb7242410790730e60e717a1270e80600eb12a0ed0ec0770bc06512d3c2a83a6d8f246c1b63c90b044ec0190c0c160a0eb1331350b80a8742805d6e4ca81077079078217630a04c87242c1f932109042a1c860187dc32a07b73e4ec1003e05a45ac5b04a402ea1c81876b93b0429d8c60116bba6c93b06e9f25ac10ae87a632a0428036e9d6010dba54805ca98c68175a632a055298ca8113b13a128215430a05d5298ec1003884ec4f802e590810ab0ac0ec0ad0b00efedbfc9b06d9324ec1fc9643907fb724e415800e40bc1351361371380064323041ac2942984e44ec39829c2e590e0106b0a900653230439d4fedb949041e05861dae4ac1432b91b044f5c007632005dc9432190650c8424177b6fe52c100c96450492880a7382941a61f6d0e810eb0630ea1260e9064065066067002dc2bc4a04a44a84ae58c84241c963219043ad8ca506c100b875706df2596810740751280b5076b87c96b0437259601edb9419041d82d419ffb6e4a41fedc94907fb7246410b40b5cb63219058cb246c10b874499d52e4ac1054210805d0ae46c138361d4e0107f00d8754041c401d4c8c175b943a0460d85328041c14f9432190616d90e81cb6f94b0400f27418802d90d4106500643220436d8ca01001e81c83ac3b03b81d402ea59810736dc07c741dbfb6ea6417c1f818100760a087db63a041cc2942a8021cc9010a80e40a700cba7506e9b252c10dba72805ca990681b64c91b0436d90e016a590c86410ab001b800000fc10650be0bf0e00e10dba98804198e3c38904c361d52010a8754807fb6e464106407b00ba913041941e43b5d5201bac965a05d7718e810dba538043954caa46c100189a0b30b50b600b9646042d803fb71410cb96580436e596010b400000af061dae52c10fa965807fb72e641edbf96b07fb6e4e415e1f6d9281874b93b043b61d6010a7432807b7f2e281a7db64a072ebe5ac10ecba88043b2e9e01061a7b965a0436a1d6010eda758076bb2e28100a000005f04194361d0a01edcf96b040361d8c174dc63a07b5fe5ac10ed7428040000000f041c81cc1d01d4372e5a0100b8763041d402e59481fecb91907fb2dda410dcb65804372dca010dcb73804372dd2010dcb75807fb2d8e41fecb64907b2fe5ac1732b91b04a87ba96a07fb2ea6410dcba8806a1ee5ac10a87328042a1d4a0187b963a057f9632190406dc75e00fa96505979f060076432804c06487b964a0421d50a01087432805d2e98e8174b963a07e98c8641fa9631905d2d8ca81542631b0421d0860100e3d045b0096435040190c5c1442e594a01a96321907ea58c24172b631a05d6d8ca8187b632a0421d486010872108054858c2c10000001bc1000008f04000027c100000bf0402ea584187b965a042e5952010b9653805950c8641087543805d6e9928175b964a06990c8641fa9641905d6d90e81532641b0421d4ca01
  | 1 => 0x117823e179005f86905fc68402702682e12e22e32e407b0670f00f20ef2722322332e62341f90f72371a90f61e322823927a07e0a10a01b20a2682941d8842011bf1e0a62b91b046a878c78880a407527f076ba6c91b047e85e85ec36e9d20117c17f75a964a05d5298ac175a643a049fc7807ec788981d0a986c10099c8fcae0ae4ae8aec2802b4a2c1c89a48a8af48ac9e47802a150a010dcb848041aca1fd22e07c07d166842b91b042dc5bc01d90c8100764220511f412416007d23c248a88c07a08b86e761fe5ac184dc63a043f610a01008f88d8abcac0ac4acbfb72de4123f22022106300cb765046bc896152e4ac1166206c49c72dfe5ac122222885db63a043b615201008dc7acaa0aa4aa87b05883ec3f068c3f725bd0ec10be527631a0551d8ca810fc121ee4ca81079265134139427631a044d46ac02312a22a32a42a585a932a047d01f9cf4321090436e14a012671690b96428042810858c2c1085421804022a06f22227b27c27d27e0b96328048f930cb9638042a029c7bc1cc8a87b01dc5846c42b84887818661dae42c165d6a58e816c4d8b0ba3cc85902c1321760b07d8c84241fc96409042e5cca01234c97f63b044fc8c81f990c84241065754963b0616a59281074007f09b49bc9c05b09c8372e16015544402a1d50122b00a87630449c01f8747c09a49a89ac9b02b08b436e58e010087645041d81d47e06e85ffb6e1da4112e07b1adfc987690436dd4a0100db7540436dd52010db7538061dae46c10dc98580437261201532761b0501fea8b965a0402a1d1010a87438047f02a14ca0106285b963a042a10ca010db85480612e58e81854963b0436e10a01005432604150c8201139327610a0610a586c1076006f4000007c122d22e0a30dba858042a58ca0185a963a04214c82010085324040261d8c10063213042e14ca0108521080402e5d941fc962190549d9068184a962a041881e616e592810ed542761b0436d50a0154b963a042150ca01432610b07d90c8641432761b05f0b9743805d4a586c1c97f64b043725d601006885e87cc7d07d47d82ea596010a965380402a594810a96548046805805847d002e5950116112616400b9750042d7fb6dda411640751330dba6580402ea4cc100ba903044c5375b963a047e02a1d4e01653210907d94c86411f41321a6c97f65b044c1a1a40dba8380612a58e8112c832a91b040210c981fc9641907fb725a415c7a469c3725d2011e61e508432080469d4c9842c11a8fc961090436dd0a01742961b04016613e1b71b81b91ba0096534042cc2bc81271281bb1681290a20a51310d87528043e83804ac5a81f44b42dc3f02946bc1987802f002dd51410e21282ee1724ec117b130079cb6f93b05d6d90a810650b9f964219042e43f84e0013e1af1b01b11b22c4846d04886d46946e85e01dc49c3d45e49170fc9631907f258c24100c96350436ea120117cfc932190612a4ca8168210842011a41a6004b869c6a829490a00f80f90fa0730fd0ee17213f743b91b04013412c1a51a71a807e0f6
  | 2 => 0x4db0db402fd2b12f536e36f37037124af81b8bfcafcb80dd4b84df6994c86411a90643712e30671a22b406637ab8764190419c4b4ccccd48ccbe84c0ce84b0daccdcce03b2dd201b7ca65a04a252ca9f65b054ca586c10ba95380402f52a92ed3663673683691610662f72b72b836b2b933d74da8af0180dd85ecab5f06117f12732dfa9621904bf848c490ccc36d4ca0164cb48c8b00a643504372a6201fedca6906df299281b5ca63a06e1f29ac10db743804372d52010f116554ba63a044f458402e912e33a33bfca961905033dfca9609044c89fca976904c882ea5d6010ba974804c85d5258ac117c17d23c321960b043802ea4ca01ca9f63b040331432961b044dc2ea50e01ca9f64b0402bb2b332c32d32e32f27c30af49f49f8cc4ccc9fc02a58cc100ba9630402a590c127f1f9edbfa9b044f4036ea50127b334edbfcab04cd4cfca964904cd56dbeca9a044f7fb2992412bcb7ca63a0402b02a832132232332413013112f6480cac89cc9d08e4b2eaedc9649047ec7a099c7c04d45882b83849d02f42f8cbc2ac50f32e100ab8a98bfcc80c84c887f87fc4b84c04b5718ac09c09c4c909c88888dc4d4ba09d49984d0ae03802fc38c20e40b52bf0b623b1bc1be0660a91e52602e426d00ab4a94bf8bfcc80c843cc1c4b9cabc9c0c8c9c4afc02ea1dc10711e51ed222271087f07f42c4884b888bc1cc9d08f89e88f49e08f08d832bf00bf0bf4bf84f87dcc9d906812bf2bd00aa4a84be8becbf0bf42842a594a0112812a12744aa89a89ac9b00194c84123012e87b754a04b809b46fc4b07e479c9bcac02d07a09ac6c44b841ea07316a07116c16b1e107216e2bf0760094323043ae1ee50e812b62b700a8c9ecbd0bd4bd8bdc7cc7d0990032e1d810662a42652f82661be1f6876c93b0429c198a9849c8e401d8c8812c36dcca013edf250e8126f2702b00b42712b12720b7274273086f07847f87fc79488079c9b09a8027d2752ee2f02f12b723f2602612641be2660a32620b943280499cad432691b326b23b16c16a2d49d0c6810e9009e8bacbb0bb4bb87808f48f899fb6e50e4117323e0732b20c6c06268205a402782702e92ea2eb2ec0a306f0f80fa23e0f7248e49e88e88ecbb89ec8f08843fc78c8fc9f86c43f85c89849dc2982a01c868c189485d82c10a763280479879c3b2e16011b1172145e4998a9c2ac2a14860185b932a0616d8ca8117717113217a175260
  | 3 => 0x10b94a907a22c00b876504fd8fdc02ea19c112712c33c1623c2e43b03ffb728c641165876a32b0658e8c6c1876a31b047a88d078258a8c6c106884b962a049e8bd87e0a803c8a846d0fc49f65928c6c11ff27e642a31b04c13cb5ca64a04b88372d4a01427610a054ae58681961a30b040424000002f04fed1d11d82851e02a07ec01d948810a30f717c0763208047b801d8c9011a10a73791a213418898cfd0e89cccf82150820143b0790a107e2b8427630a0509cc4281963a10b0534803fb3af3f346c46e46f164a9642190402a59141161077241e81986acef0ff0ef7b72992410ba985804eb0ff4ac0412b0791fd650c0ef02dc5ffb6e90641859432a0472631e100fd0ea0fb119519919d1a0010c8541a943209044e7b72dce413b43b50781251f7281c3aa58c641963a41b04fedca41904293fa90c641432a10b04bedca109045a2dcf286c1087310804037c43943c1b40bf3ab3ac2360043103048c616e58a8185b943a07aa588641962a41b076e7a92c10fea98807fa90424102a590c641b64ca3b0616d90a8122a16200eec880dbcecd0b10b50b90bd71b31230b112258898dfc025d8dc10b464dbc1882ee5cc842410e90630076212044eaa58842411c1ec025909413258e902c100764200428419c1a09b41d01a9606b217430a04fb2a590c24100ec4ea50890910942e5906011a43ea5d500dcb7104fd80190c4412a20e200dca75046cc880707a721a30b040298c0c13fa1a00db521804682d729ca8154b962a042f803a73fa149209805d05d85f403a633a37e3f73f83f92800c840c1003210504032e1c4117b2060eb07d241e43aaa58c42413370b21242892c2d81b06a3728c82414a1db28ec12bf3ba1f316d2be3bc176b74ca3b045b88e0037e1e33323763ef3f03f13f206dcb7210904fc83945d40372dcc10763600073213041c0cc01c42ac3f7b7298e41a932109042b6df24ca81876932b045f4716b3b11ea0064213045b0ee458dbdbaec3b05cec321090418add30cac10db74180403253693e20b932609e2803703683e23e33e4070334321a40b041bbb6e90241edca40907727e8ec132df290e812bca4321090659328ec13a200da0bf0d80ee4ee8eecef3f28c8641dcaf43b042b8caa5928cac11372fa96a432a07b6e90e41edca439061dae92c1b7ca42a041d908601421a30b04033d1a22f13ae3b03b12600a5320321876ba3b061da50ec12f0edba3090438a5928c2c12fe217640a04032fb7ca62a056621a30b07b728c24100e902e588601547621a0658a8c2c108541080505d8828100cb4b84c94df8dfce80e84bb81f9132f2ef2f03a33a52f13a20751252f426d1b30772f60ba632804b84dd4db002a58d413ac236077076310807ea4c864100fa93507f2a58e41fa931090480745bfb298e41fedca39058b75ca3b044a44c42c43bc5c7e8c84241225b7ca32a0436dc860100dc0dc8dccca4c983b4dd4d98885cae4c68136b
  | 4 => 0x1fe3210904053d4f15ae5b05b13ab13e5b24b65b35212ef32a369008754204de05de16e98a81178185ec053a37f4ee5325ab5ad5ae2d6bda3323a553c5b2313f96c5685022f00875220421d482013a707a47836432b0053202041f5f5b85a6751d8cacea91d4eb8517707a064fea6219041ea5d6992c13802a588c156f2645761bb3fe2681292f0014ccde139d4ad69169569969c1d003aa59411633ee57a00db871056989e49e190b7521805037b5320b96518053cd5d91bc01950c4187dba6a0402e9d9c157b006521104de9b3375ac5c2e9d4a012459c1c1590032a58411b0239ca97539041f49976fb29e81115a8fc43f03f6e120107d07e0bedbec97a042f805755775780a757a57ba75c64b055954f8052257357557623600b8753055e172bd84b752a04faba990864156153aea7543905d7299281dcfea7a05b013ed5b95bc94fd4bfedb764905c5331404adea96309048fc4e3fa98c241012abaa590e4123e135fea64390404f34a756456556656712156823c0fb4a54f50e15694b70e2122576dfa5ac1db7ec6b07b6dd8e4157100ea6450403a58cc16003b18dc100e6434043f72e2012f100cba8004a444a87e83eea5b90ec11221e0fe4320907a90c424100fe6450772bf92c1dc7fe6b05d7290e810dc75280404e1326532534535fea9639043d069889ccad3894d9290cbf6dfa9ac1560dbea97a07fa98c641975a43b043d42e5d4a01014b0e3c3fb2a20100c4323041ec04b746b4af52952a0761eb4274ff1fe482dc4f961e7ec4320904a012d4be91a549949d4a14a46a4b8c3f6dd6012e31fc2ac1392e447747800fdcb4042811a06a43f2a6201ca9321904032a58c1ca96319072a58c241a96c43b07b2a58e4113600c9633041d36ffb2a813ee068fec9639049d868102f723b422ca96219049dc38cab96cb87649056242bc032590c106e076431806a50c4241ec431090403b19141db9ec4b0571fe0d8732804047f2e44f04f23be2734b94784e22ea3bd4bb556ec6421904bb65d7192c10b97428046e32a5d0e41011e93ad3b13b53b85b87882e58c201c43210904025d8c0137a43a43b47b6e5ce412a24af0b9721805d2694af489a8036e150100db850052d83fb616010d55ea5f0cac1106b804704e14e34e400ec635050c90cc540423d011b92fd3861ee58a8113c0d872180761fb1ac1d8ec97a07fb188641974c62b0404672ac4b84ba4bb42c2b242a42b1efca9764905d650ca811a1012d48e0adc8e48e804632a84b44b54b64b7cb8763904db44a261d8c2411a92ac424425267db9ec3b07b6e4c2411e727fb0c86410094303050885e6a5b0cac1076430805d524cac1075ca9643904a9c8b4ab08b88bc043827d4a94ab4ac2242a33fb3fc363ca9763907b6e4c641172752931b0404342793e842c4a54a64a74a8
  | 5 => 0x13e61a84b05f43b13bb1a6c96310904299653f269ee5928163f00dba82051cc3fb6a201430da7ec6b048b4369cca010da7428048b72e9cc6410189d1b19e19e99ecbed8e50f4f89986e1fb1ac19876319047cd9ed7a57e54991e003b6e0c13a542a0ab637472e18c6411b22270a86328046e029508201da8ec6b069761d2810feda580405fd66e6706713f547d47f0725ff5e112c12e12d5fa58c4241fe9631904306cfec6319041b05c005f966a66c66d37a3f10db96480432e592011d9b56efb258c64142206300ecb950418d89d0ac2bc2858a16b32e1cc641467547310a042a150201017c598999199558449cfdd99c2ad44640dca6580426216224265a73ab3bd01981988dc0de94b98a53f403b2e94152c0ba732807b298c6416284ff0dca758041ffb29cc641eca743904ed82e9d0a011ea1ec018e18e98ec2e58c6012bd4f21e73b24666d8810d0de0268ecd4fc05e55bd6366376386390087540058e96a00215098157957a3ef5f53ff5f400ba852047f61698ca81fe9621905037b258864152f5304ed0f537b079073dcafe9b07b2ea4e41ecba63905d6a4ca8187dca6a0612e98a8100932150698b246c1009310307b7244241018958a15dd5e36ffb2681283f6ea2010189403fb25c11680fc965804032588c1016b56957f9881884df10b432a5960142f5e65704ad5ee3b85be008542404ff8ebcec573f14fbdbaec9b07b7258e4112100dca95043fc372a1601eca87690405a53ea53957d5f65f85f95fa37d2230f13f05a75fd56927a58fd02d970e70b54e51a51a606c34314dc4fcc1a4cdc7943a0dd02ac1c04a8de41ac4a0eaea5f192c12b82b422b0168d4dd7d17d57d97dcc5f80d69559cbb09e078c3942a82c3a9bd0ec15bb374016855e57c97cd7d17d41c07fcde568d5952242e42c930a836d0f90c84241256e42b0057f5335775f05f15f25f32733ed06e5f42e70053213041d48420137557f561272532142b8ea45f45f8184cbc015084c136b0a21b90075424046d8e84700db85204ab93a84a4884aa83bc3f03c43c8052d1aa2e01b90bd015e0ef55c17a57a97ad7b17b4dc0f8d5e94f09b4f9c2a4a0ba00ea635041fca08d904342e0e0ba015d94a95b979d7a17a57a8af49b0af84cd4e87f94acdf0e88aa93983f6e16011fc0eb2a50e90ea0ec0ed0fc015d0ee54a15b179579979d7a06d07c97a6a5bb0ec13be575537a96ea3b06a5b98ec100c8763041947f4effb72dda41ea32109042e9d5201a75c32b042e5d5201065975a32b042fc03fb2941b8ca97a049e01f83fb2e2011c03b2dd410dc7548071d78cac175ca32a046dcafe3b0405b306607ea75e32b0403f98d41
  | 6 => 0x5cd97b5bd17c53ac06e27357366e46a61f30a300dba750429002ea1c0101afdcc1cc9ccd2ddb85a8c7b87c054ac27c01af948dcbdcc1cc5cc93b86f94a5b81a89c959d54b47b5bc13985d003a58d416ee13a4c84241308d3fa58c2415e972a16f31ca01f048406ba72b72c72d72e0a36bc73067e7212301ea1b6fec6309049adca09f1c9a5d70cac101addabdca1ca9cac1857d9bc46dd3944cc6a12bdae5cbc6a59edcb97d45fdbad4dc6b45a479d7dd38d2a9ba5ce14a9ba14b960b7542804212307f12d26e22c57d1290bd5286f85a001ad5c99ca1ca54d44a86d538d9b1b9d2f5b98257f346d88b51c589406b47257277280f16b672a67872b1e366b6ef4e06e66f6e654219053bc2f82e42e03c988d786a325968100fec950479c594036e9d011f80f3ca7e65b041843729d201753a91b05d0aa46c1425310a0421d0820101aa5a85be9bf1bf436a596011a81a91716bc0b96508059ad18c019480416b84b25f6ec96209046803f53dc0372a5c10dca848055a83f87e806a24e767a6f36f6376438987543904369d4a016b41775204eb6646b24a85aeedba76906a5ee5ac10720f60ed0a97528041cb25d50e41daec97a0403725d011f21b9dbfec7a07b1d50e41019dd9bdba1ba82803cd9e44a41ed29c79080e50c8dbb2dd8e41130019b5b982dd8ca01461157b51b04981e024600e84e2019cd2e09c5b91b99b9c1bc36dd96012f76ee46a07d0ee4a05e24f24f40e712ccb7e96b041dc1d81e406704b56686e16e36e45954684f0426259c98d17803899281b174760e13f13fb43d0744e30763f227242b5294a62736a157e5a0edba91907b6ea4241dbae96b04d898c6a42c163a910a049bffb244241b73c91b0406682666606b96bb6bc33c38d481c59a9af98b16e2df259281399b11b41ad2e948096a94340a42108055c4622767847c63a07563c547210a0500feda48051a4db72a06dcb0c6c101985ad1ad55ad04e162513b6ea4e41018fdac1ac9acd6e12fdaec18cfe9ad50b86b11d5198e876a93b07f6ea4e41018f18d1ab5abdac003fb70414334bb63d5ff1b30b2fdcb76905198b789470092b51810b47e42b909d6cc063947e2376aa6ab6ac6ad0ec965804af401d950810663f25f95fa5fb546310a0508d9e07d5585480fcb2e4c86411f622a2bffec310904f9a58b0c6c1018c9a954f198d1e0fa15890e90db2e9d8e413fe3fd0a747f018c11d5a85a90c90c4283fd
  | 7 => 0x58a8ef8dd590a442c11281bc01dbdf89f8c0258c4c153a79dc1cc95f3fa590e4127c01db1d91ef9efdf819f02f402a595015ed6bb6bc26b00a87500402a5d4010db7518055d95e17bd9edd6a58a814f71ac53f724c24100ec93504fedc9319047f8caccc0c9ee9b0cac12ac75a621a04bf81fffb250e416ba5af6ee642931b0616990a8101cf9cd9ebdec1ec5ec8032e588100ec9650725b90ec12b34ad2b662107c5bb5bd1b006100cba7405a98597b2590e4100dcb95046c4adfb24c864133733842e33b24c42411751889c46665bd4ee669ecba64906e9b10ec11ee27f2ae76d01ccde95e9dbdc60f4876a94b0548ddad6806cc07a27a54fd6f577853f228526431a042840250c4c1edba94905d6a50e8101cb1df9dfde818d94c9bc0a994e1d953fc6e06b52f85ba16a58a811a55711a62a201ca9c89deddf1df5df84cd4881d0698245cb1bb85fc6f14d94c15986d99e94b85e0688a817c0a1a34869141a573c2a157001ca5c85de9deddf1df55f04c9d8c8a41cc695485072b6ed7a03a55a917e3c6ec7285d88240258c0c16782ea23e1e25b00b806c12d06e06d16b11d8c6f1daa9f25968176a07a74a932a0404bb4f213b4fba7c964a053cc4f407237747767777355394be4f07796ba005bc183b258c24101c81be1dc5dc9dcddd0aa0af48802b52ad3b5de1b91d9dadc02e5d9c152f63f76e7311b522e7a076c73016cec97539041888c418c362c0a017616d0a5db7fe6b042946e46fc6e878007701b006d6e01620bd01beddb8ae9bf46d429806fa53f6f276b76c76d76e0e07344f21760641fa6fc6be7610e157a376752c0e0e31710ec2705e03324c8424172b52f3a36ed5fa14376856c4a654cd0fa72588424101bddda5da9dacfad3f5aecad948d7e85f97f4a9ae1f0cac12a73a301bd54e9d99da1da4fa4ad5d4e42e36b94e20a54218054813aa96e5928100dba8705594036e94814f70f4cb86309043c43bc06ef7607623e35f97200e35354a55ff13e4f70bf0e44f33438bf6e1da414bb52a0bf2ab4e4592f439039806ed5326e573e73f7607614e50b3265754e1bbdd8dac42d18f429ccd13cccd4f56046f5a600cb735072cc84241876b32b0442aa4b74a54e05204f1421760b047876a90b057e01ec06e773873a73b6370c96528053b03bd4e5aa9cd4a8d2cd7c452a85f6113f02a1506014723b5320621930b0406e3
  | 8 => 0x16746767ba26956e23d0be4ec1e0009632704a943984c818745af3293f45745a52277c4401d18f59859901e01e69f250e815750eca758055cc1c4c8007f03ee7e806188186306190d0e726c6fb19fc9ed0029d940166f3f05703ef00643260418272a01a05a0e9432090573d7cde2392fc1a156f0674a3587fa993246c123663d2b263a01fadf8c183e060fc80e22676f67ed7af27f66b2603ec27d5b817e17d5f1321764093804386818e56dc07ea62f060f0183e9876439055ec182e7ad06517d65f22a0612295a813922c63722233106701fa1f80183b060f1bcc2fc99027ea7ac3e95b566a23d2f727a57a761788a4bf81888adb1f901f9cf94183a060ec5d91b0cd1bc82f898dc95ead6b17b55a0fa12f96d199dc855a4182d760179dbafe9b07fa59064117527f06c07263306f42a4007e43e27bc060dc18384620bb2602e43e36f77e67a856466453e0605a92760b73e40d7632804f905d469018645e92f90b70626315721874baecb631907b6d8c6416bf27b00db767048b17c10ca442c15ac69fe01b1ad81a41ac07b6060bc1830060c88a4a915b45ac8e8efde81e888a802dd8dc15a263f23256f00cb933048995a87b47fc7f7fa4c86412ea00e94350772ba4ec15e9dcae94b056951b9cc48b90caa46c10617f0642a91b04fe8fec07b50609c1828060a4ad8ab178c32dd4a017240ef22617d2b45297b677867e06b0a80ae2e32eb00875240402ea1081e9632190403a59141187c447fee9432190461f26777e80fa1e03299324ec118921a94a1b36e001eb57c9e95ff81820060850dd6942908a4ab5bf43a1bf9ebddc5bc58b58bc88949c8fc2807844fc5b8182e5b32e357e6760087526057e99d9fe8f2662f413c33a59086415270065421055a5f8c3d478dee964319047b06e87eca6439049fc2e990a010a1754a93b07b6e98e410dca728059edad86a40752a91b046e14a06e807a15e67f27f47f507546785a943a05fd89dc021d4d8156b1a41a53b71e21b61b501df978ddd9fbdfc5fc83b82950a15d87e89f9e81d85fd9d89b897f9af81c42f5ffd0369fec93190447b64f90712745695ee1a3009641304aafb72506414fd4fe01de96fdfb5fb9ae1a941c83a87d849d3ecdedcf8efe98769057e4aa04b76eba62c112b12a1395a84fa5a646d1b756556412d1616e99281854a93b0590ea46c166c01db1fa0dd97affb259241007543305b8edd324ec1
  | 9 => 0x1061d018ed063bc18f05700fe96580418e04ab1c187d060f4187e060fdd8418a13aa22b0e07eb7ec7b5061c589c9f89284ac66e90a852080588149d0c2811990e442c1527310a04b8c8bc0063a018ea624625060e82f06001875061b418e60639c18e8063a55a53c53cd7d59b6590c4241061d81836060e1ce98e4c982e5f91eb99e853a3224061a89de976dd281a5db64a044897e17fd8858836dba4ec11b60018e21b44ec1b52755fe63c5fd00186f46d0619c18e00638418e20638c6c17901984d8dbc02e9d5816661652ea061c018e6360060c818b5009654605bb4b88bfdeb418ee1307bd7bea87c96b059c98a0e88aac2ec4847fc4fc4ec1e4936367a062e4580dedcf5485902c1361062e9ec7fa5902410731630628cab4eedc93090470dca52804025508c177c0ba54280695324ec10018646a9062d418b6062e13818f04ecb8076af060a1b90ae43807e12ac8944dc68dddc6a09a52b04cd1958c06a49e060f8e96430904a989e430fe44d3265a5938cac1524001a52b01bd2b81b09e81ae9d324ec14ae00183f060dc18b0062c418b377e1a30608c6904c84b44b8c061e16ed8c41aca889d41b81a9a06906552800183e43c062bc18b0062c418b25332554ba1366362ba0618018223f20096427043dc1ad2a156bd6bf2b21f01300087625052a42da9cc8424117a1f012a627153904061d16dd8b4336a06727e26c271a6c943a04195506406052301e5bb5bc500060e018ab062b140ab060e9ff09a49ec3b0d9d4e5bc52983a00060dc182f062a418aa062ac3c84145d818397fb1301252fa73a1c18482d4e0d983ac69c9e8dfc9b4c00183667b060b818a8062a418aa12e2b26a1060e1fe9ad8aac025d89c11281741e81f612416e2d6fc3c03ff72790ec1dc9fe3b05c864c2c12781202f570b9802590cc15fefdc943905364a932a053c50864c2c1b7c942a054b8cf03845f49c0dd498f29f8cac100182b4290608c187c061f4187e061fc2e9d96016221212a64ff4a84a6060b1fb1fb9aa9ab09fc029d8dc15a906e1bc6b11bb732a91b050a4c86a42c11bc3ccd8c5a9637fdc9409057cd6a4976c060fd90ea42c107800a6431048d53886525727721a90b051c51e42cd3c1af11f57ca16e9d2810ba421804029d09c101fdc18714ff4a8067164002a01e17d25908424100186e009640304c86502c14a34e34fb00186b13d13ee962109048f91842e9c8601a7c932a048b08e42aba5bd0ec1060b979c07f47ec0619418660619c18685ec0eb2702f476412f7650687f67b67b8
  | 10 => 0x15fb5ed267642930b04832a382e0bb74c92b0545d0828100192776c525063fc1978065ecad96c5ad02adb063adbb1ae418041e80764208055ad0a4c42812018c1d870018fc2bf061f4b8a1524cac13322bf3312e20610018fa065d819671b50e66af6ef063987ed7e545d8c2817c2a14420111ac82901879b62c31b047801c1593b6d90e4100196f065c4f808e83c018e185b621a056f88a76db8cac1b64c32b042a40063e418f1065a8196b065b0196d5771ff6f16cdf018fb065bd3e9a919e878daf8eac7064adcbc18b0064b1a99b984061a4186a42f6ff3b30e60e72a90c1932ecb6439054f45b82dc18713bb001969673241d01cc00659c1968065a46ec6f11c46f91d4192fec4321904ddae1f10ec16a66fa33652f0018eb06594196723106490da06e06e59951b86ec183f2e3ecba76904dad1c4192b4f23ac1e743d373b85c43b05cfdcec0063c018e80658419620658c19643f04418f2062d033a26fe06490ffc19226f842322e2721b61b833f064a50947d3f90c864142a0018ee7334ec06398193f0658419625e24ed73f739063c261ee5ac10658c18b1ec9641904025d91c137d060ec183c2294216f11a600dc93507f724c641063edbfc02e614811e1641930b045ea14a4c6c1062e819356b213b06d3f7271064d1498c4281527410a0418baedc3109061d24c6c127f2a17e32a0742931b049f0006381c941931064cc1934062950e818e20628c18a46683e77d699bb8de9ab05905cc0062fdc9018b7064c01932064cd6cd4f5adc18e10628418a2064d418a363f7a56a43711244e066a6604bf060bc18301fd7ed6e5063c5bd46f4372e9601063c818b2061d418f1854b93b05aa9579406326d0fecba80418b22bf1daa0606287b6e50241060b58c6502c1873941b0418c18199d9a0db63c41b040062dc18af064a0192a064adca018f0418a43061e8192d061ec186713c0609c4e4c8c18296bd0f94f30018b6062b81927064a01929064a998dfd4f27c628edcb64904180192b66306094500dcb84042ec3721d6010ae876c94b04f063adfe00062c418a90648819230649198d56ff7f02988c18bda5db62a04ccdbe8182063cb62c41b06d8b246c108be818734ea0f00639c0063f81921061c018717ff42d329410a07fb1042410018a2063ec18fc063f402e1ccc187b643a0418bd5262354a8183e52e07b19b58d4ef9ab98d98dc3b87e0d8839c7cb7e43b055f818e0423fe43109042eb727f92c187c943a040063d018f766f67b2300619caa59a07cccf438bb2dd9241060a1bcfb6d906410018a0061e018f1063cc18f47be063942950ca014af4fd117fcb7f80628818a50f50f77b9a5b642a05dd4294842012a266900187c
  | 11 => 0x4dc10e418e7063bc186d06a7e006506013261d8e41565062c59b1ee5eb0dc959d5c5cb818eb07b6305690e14c019508c10a04428400669019f5067d819f7067e09a08c9df1c94a8969569019b67ba5720659c19fa065a0ec13e8186a066dd1a41978066e1dc4a7300b1214806c964309072e190e4137476e08aa8ab09ed591dc018a85eb5f02ab157b418a37610019f2675063e93f113c4950a5b962a0562b03a13a30019f1067c97ec186e063e32e1d0e4134187f73d0019ee067bc19f0067c5dfec43190418e4064fc1960066d53f018e16f90019ec067b419ef0618418e318193e064fdc8c18e0070066d046c18f4942c31b049081d41d818715650be01b060fc50019e9067a819ec5f45b31019bf2a10065213040065d9eec19e7067a419ea6f3060f019390aa064e82f1e0af17c7280600019e60679c19e9066b96c03064e0193916527d6fd72306a536537168538637964c32b040065cc19e40679819e7667063b1c953b83dd5841936064df25908641360fec64390403b6e54133ded96439054c003659481864b93b043fb596010a8642807593b0ec136ba5d642a04db00065a159819b9066e819bb066f09b802dd940123e4dcfc1969064a4192a064ad59dcd0dcccc003fb25013b47724204e10ec4b33f20fdb658041d6e170cac14774744784e35f14af062f4197d1ba0675a9001963066d019b5066d819b7065d5de5cec18ab0649819b9066ec19276f00ea065dc18a376f7b477c7361e8964c31b0418b457e0629c197bc9643190423330dcb499c006581e9419b1066d1ce018370648c19240669c1f0cf07cc8f94ac2900064fc19b0066c819b333132c06488192372b520061a80064f9e8c1936066bc19b1066cae1d902410648b261d92414b673400edc9304c903fb26201063f419b0063f9d81db418206e2062b0196e620114edaed4e9bb0196d08289ea0385c98390cb00064e5df819aa066b55d0c9e58b106c1063ec18fc0ac6e06e65fe4f95233251eb62f0019a8066a419ab23f063e818fb065f83b5b9158db94ee36e790ec100193577a064b419a60669c19a8066a5cb439c8b16ccec41937063e01a418f90773e70660c18fa4af0a40b46bd3ef73bec9fe4b052b01b418a527212176a0666e1560001933778064ac19a40669419a60669d89d6c5b0751ef72b064d418f6067066a418f72f94f62a300fec350419374aafec9329046d7fb24c2411e36f53e20628018a126e5ba876931b05cd43f01981961765061cc01d8c4010670a875180419210639019606ba0648d75685392ea33006599ad478616e50a8143b18fbc9a43ff7278cac1
  | 12 => 0x45fec61090418b20b961080418a2fec961904186d534156f00068dc187c067ac1aa806aa4032584c1752c61b0419ea0628018b177d3b80a97538054aa5868132a961a0418670649036e8ca01a5b963a06eb1d0e810da532807b1fd92c1daec75a040068ac19bf069f01a7d069f81a7f0618419e007e0c1801a2d064d5dcc183753a53b53237c061dc183327b5e3064e4187347e5a60db853805994a1c187b060981878001a29066f41a7a069ec1a7c069f4183f066f9e060e81839064cddc61d8c8641301830076064db2e9d8641065cd688183ca7b963a041a6b061b801d90c01061b8186f0ddf018763fc061ccfec1821fec6409040064c55fb25904241fec641904fdcfe0369d0e01327410a072e9d0641017ec19b1067d41a6e069bc1a716f17b2064b4eb019b200dcba10418687e1764065c8187e2b67f700b96360418a242c0096321041966065941967068c018a2cba6219051ac196aecaf96b049cdebc18e027e065c419a57b0066a8183975a432a058ca442c1ba4c93b051872ea4424175dba4a0436e90a01065a4d9c3fb5d601a42c91b0418a9d7eca4a06dd318ec10d74328040067b01831068f41a3f06981b811a0194b8c2e01837067b819af066c0186c061b818f643900a97650419f07f74627f3066f0036ea001061c418303bf1019af613c5dc95a818fa7f82a300a97520418fc759431a04ad41b400679c1a38068e41a3a068ecec01867061a42067a419aa066ac18f27cc993e0edd6a0186e7f5063dd6a9d0745c0068dc1a38068e8dcd79dd9cebdcfc1866061a0cfdef8192e561066a8ba1d814f10f42dd4ca01061b094019fe5ab5613b718192a004310105dd83060c9ec1fc94a93d138158e5d710ec1561001a362b8060b02accec98c4e36a7b12c10019e0068c81a334dec95a419e2ec6f43b04ab13bced5fb4ed818f2ba7c43b0418ee0019bd060881a2e068c47d41a221ad6d336a5be5380649418a340806681d941b4ebd3b4ecdfb5fadea9ea4435df19fc9fc18ed3b5060acec942109058aa9ee50a81100068ac1a2c068b989419c1a4d065f55f4193357bda9ec3b04b84b88ffd88818e90da7218069ee4ca810019b60689c1a28068a41a2a6320c97ec065e45061f418c1955e418a057784a632a0418e031ab00066d1fe41a250689c1a28065e72e9d9241065d8197773b0638cc919e5f85aa818e6280066c81a23068901a257714b2158b94b418fa7aa1c19b4528227060805dc18f6101c8188806285388ea1f80ea9d6990a81cba74390418e00019af068801a21068881a23063b819e81c03b6e901066c01971063cda9453b54be3a47bc3a506385ffc18be233a7b943a0418ff009b8fb32e990e41cba63190401d90d016a00019a87ed064f019a0067e419fa067ec19fc066e802ea61017bd77f4a727e073066a41969065a819ff065ac19fe3fe065ec193e06d
  | 13 => 0x106095006fdc9e65b07b27d96c112800dc976057d292e54e810dc7538065d314ec106aec7f65b059e76bb1d281742c61b04006a941b6206d901b6506a981b67065d41ab5060e41b720b95328042a57b01fc2e725798ec11019b9521960b04282eb254a810a0001aa006cf41aa1542961b041833bac954a05e0f9001ae906ce81b3b06cf01b3d141aeb06cfc1b6106ab41b600ae5f906d881a28ec6fc4b043a01b62376fc43219041b67edb7549057884904880069e41b3606cdc1b3806ce59801a7a06cec1aa906cf01a24060b41b3e064f81b3f6695e10aeec9f64b0418270b3bac943a042cc006b881b3306cd01b3506cd81af322506ce01af4063e01ab6065b41a7906ae0b63c301a32063dc1a2e063ec1af70b3063f01af50b50a532080418be64c9d90281592ec80bd064e87063e0006afc1b3006cc41b320e47d6fc3d1cf5ab54e41925fec876904032ea1c106bbc66371c1a2d06ac41968069d01a29063c81af2063d81af0063dc1834062e93cb864190440043213041935063cc1af5b87c64b045a42e85c12ec006ae41b2a06cac1b2c062c41aee12ccb87619072e1d82410689c1ae900543240418f76a4068ec18e20da8738041ae806be818b2063dea2e59281068b72e184241063b818f0063c8407a4ae4b4daeb84a050aa1868118380c001a6406c841ec1a65842c61b05fdf6bb2128142a961a043690ca010bb1c006aac1a3f06bf01afd06bf8192100543230418a2068fc3f5fc818b6061063998dc19bb063fc1ec18fe07d465daeb85a040290c9014a3feb87690692e58e81ec63219043fae9201854c63b06ebb21681001a3506bc81a360b60777e908fc819b1062c41837001aa0068d01af106bc81af306bd01a73473062d802a1d581068d00372e8c1066f41ab83bc0659418a67e6067a8192ecba7609041dc18e5062848062b818ac062b418b20639c18e608187f063d018a05019ae06e601c06001aee0818ea063cc18f6063d418f407d066472063001aec06bb418f175432190418ef00843240418ed0658c0069e018bd06ba41aea061d81875c6321090418790638818ee063984061dc1b032c0069d818bb068a81ae706ba01ae906ba81a2b0e90638819e2062b018e1069e01aee7be06289a5fe064f418e55a6062f818b23be064998b93a5ac418e8301874064881878061cc2c818ed061d8d0669c19c1a4457200c973304e254ac1a9d5318ec1001a2706b901ae5fec960907b27d8ec106899ec1ee5d724ca8121a960a0419036e88601ec7f63b06eb1cca81001a6b067fc1abc06af41abe062e41a200be381935069b5ecc18e557b0648418e23152a58e81061fc197bba5c63b05c0c18e5975c63b051564001a67062b01ab806aeeeb25d681062c41a69fec97690418b400ba656076bb256814f906ae255318ec1062d8be02a550a01001a60062941ab106acc1ab4062ac1ab606ae018af06b842e5d4e01063d818bb18a001a3e0628c19f206abc1ab006ac41ab2067cc2c41a7a062a41a6006ad4f87b6dd4a41c643219041ab5062d55b02dd50e01
  | 14 => 0x419be0f106fd8006ee819ff06db81bb2070ac1c2c070b41c2e062b96801be406806c982ac6881a2506ef01b7e06efc7d802590dc1068a019e506fcc1a3473e0a906fdc1ae3067854ecdb055418f6067f11067e019e8067a419f6068b57068b80361d101068b81a2f85db74a0616e5d28176506589db018ea585f42dc5c976196c18e6701d9d065bc006ed419fa06eb41c26070a01c29063f42bc2981bef06fa8be01a2006de419b01290b006fc41be5067858b02902945c45901abfbac974a0419bc0ba4328054d50ea5868166606898db45a41a2906aa4ec4193e4819f100db844050a1cc6810ae73a961a05cc6582c1b4ca73a069325ce81edca7690437290a01001ba9067b81b3d06e841bfa06fec1bfc06ff4187d00dcb720402a5d9c156d0a907816f067c81ba9068ac1b6b06eb01bfc063bc19f66b76e9edb76090419b20ba984805ca85b02981a5a9c19e84bd975a63b0419e363a0678419f80d84328042e550a0133d2819f942c064b98b98a6e325d2814a573013d0a4d8ec94a0650b186c10ba942806a5398ec1a94c63b05ef018ac062fdca769041934b8ca74a04006de419be06fb695318ec1954a63b043f419e206cef6fb29681dbea95a058b7faa5da41001b73066e01b2706dac1be406f941be606f9d7d99cd4e419bf06afc1af8066f81b7506fac1b37381bb8067881878c65321907994c8641067f819fd065f419a606eac4cc19a2067f01bad6b36a1065e5e541c9ca53cc18b92579130ba9838044e019ec061ea0ca586c1136061e81981d46062b1bd0e50187f7afdcaf65b054554ca986c1b8ca53a041928761068d8198192506752d3294e81069001bbe0764c1b2e666068d01c99ac1881926001bba06ef418b100a9613044c41b2c664974c63b04406290006d9819ab06edc1bb906eea61d842410ae06ef419fc0648419fb06688006be01b3c97ca65a06a5f196c1edca619041871001b60066941af406ec41bb206ecc1bb4444a1a6c1975061a8e066ac1b6206ee01b2406eddd0ba75380401d50dc1065bc18694ac066b59b9a8019eb717d1fea63219046061e9b8aa5f996c177cfea610907a9fd96c1063cf6fa9d281001bac974a63b0419f106bed9e95c3aa7d96c1a74c63b057b58bc006cd0197906e941ba606e9c1ba8062b419b4066d419e05b7067840150c80163374a963a04197d06bd86f01f419a1064f96a4036ea1410fa4a1573641a3b876961b04183a6e4064e0196506df92c83c801d50d4172a961a0578959fa5fd96c175a961a04ca1d46810db832806e3254e810639612e9ca81067c90ae5868106784372d0a01dbe974a06d3254e810db432804006c88196706ad81afa06dcc1b7406dd41b7606adc5d58884dde80196d06c901ae506de819a6061a8192e065b819419715b406c9c6cc184190193006dbd7a81b36668473edb7619058c18c418f406ccc1929068bcdc7fb18ca416b80679d5bd8573066c01972424006432005da819b5fe63219041b38065c403994d4106ce41974d97e65b0418ff06cdcc066a019a9064c419b30679838c39d4cb186c1
  | 15 => 0x1070bc1ca8072a41caa072ac032dd50100a987604406a801c37072b41bf9068f41aa46e706b841a35068c8fec5fc2c32a5d824176a0698c1964065882ead729ce81001be6070aaa5f18ec197ca63a041960edca609040070b81a7306f881c7f072801ca1072881ca3065d81a79070c01ca4072981bf2723181a7d06ae81caf06ae040ab6e406ab01b64fdc960906d7258e81064e81a3b2829c1a29660068b0920186c001c2b071f01c7e071fc1ab5072801973070b41bef7200659c1a2e068edafddb8406afea960905c91b89cbdb91b99b944001c29069b81c7a071ec1c7c071f4a068981968071fc1ca106fb58f41969101ab50f3072a8196506acc1a2c068e5af5db29d798ec10670687226e072d6e26e46e3c75e63b040070981a6b06ee81bfe071dc1c78071e41c7a3ec06aec1963069c41c7c071f81bea381a7506ac81841a260729ea5f98ec10a206195aeddafa9fd8ec106ce819aedbea75a04187a001c220699c1c73071d01c75071d8196a0043211041a6d06db41ba6069b01c7706f952071988dc1ca2068b59e019fc0f11b01bd57106cae1da582c106ad41a285a215ad1bdc1a26066f0025d5141069c9fd02150c60106ba01a74067f0193d067ec19a8064d06b82a5cca01619061d1a001bfc06fd01c6d071b81c6f06db01c312e2069a0263e06dd459c18753c1932001bfb06fcc1c6d071b81c6fe632109041939dc9e63b0419f606ef4462d068945187001bf8071a41c6a071ac1c6c063b01a6406d901b7d070882981bfa06ef09070b41c3d06ff41a24070c83a01c3406c887068802c8857a068e01a6f06dc41a6b067d92066919fc388589e9dac419f562c7797af1a81a700ca933041936064dee324ca81064f836e0860173a960a04861cc281001bf20718c1c64071941c6617c16e06fd01bb606dac1abc4b77227e76690688819ae064c01926064b840bc001bf1071881c63071901c657670ab0699c8b41a3d0649c1bb500962150419fc20380192406beb298c8641067dc2e55c5aa0e882064dd2064ac19f2067fda8dba4e001bee070fc1c60071841c621a50708c1c6406ec8ea41c6f067e819e96a2064b2e325d68177a068a418fb548732a06d725ce81732961b04006fa41a2e070e81c3b070f01c3d067bc19a573f0a36e9068fe5d0c8641063f81a3306eb01a3b06889ef41d81a37066f81a2106ac819ef0679a98c84241067bc2c55a45064bd8f95e819e253717617752067b6be0649819e4064941971b5c932a0419e6060f7a5fd8ec1dbe975a040070d41c37063fc19e606e9c19f36777266bfa75c63b045c5af0192167a0648baa7d8ec1001be0070c41c32070cc1c34632961b05afc1b4606f841a6306e8c70f0069e41bf906b801bfb0679c1bfd561069e17e1c85bbc2b828c38019270a90ab722063edae7fb2a5a4167667700fea650419e30e0068c2a5798ec1068cc32a55201
  | 16 => 0x4369d5201060d96fc1aec6282f76b66b5001cbf06c901d30074c41d32074cc19b324193b1c1ca2074d41d370728c1d26073cc1b7c401b6b475073c41bf4075801bd3941cf0425070f41c2506cd81cf846c47d18cf761fa5ac1672071e4186d06ec2176e928152a431a072e90c241001d2e06d841d35071f99b52d80072e41d2a074ac1d2c074b402595101b752109041d2d074bdea41c7b073f81ceb0087544041d30073c5eb01d25073a01abe7a93326542109041ce6073e81920073e01c205ae5be070941c26071c01be307091fad5c01cbe00ba74205d2e94a8174a632a041ba306efd9941b39001d220748c1d24074941d26060601d277a3074a01aa906699c0669df9c19391c306ecc1cfe6de9dd52e4ec1063e81ceb063eccb00072bc1d20074841d220748c02e58d01062d81c71074901b32071c81cf5379061c0806ccdcbd69dd841cfd065a81cfb061a81a36071cdd6e50a81065bea5084241001c3f073f01cfd073f81cff6b4073941d270649c19f3581b67074841c6f074881cf20739821d50601064a41c3f06cd81cec074ac1cededb753904d00dcb76076e7a8ec1061a0186976373a064d16815058c2c1073d421d04201073c9d6e58a8175ba92a05d6e8ca81760b75c32b041866065a01caa066c64868c2c173f74b921a05d8b6e78cac1001c31071d41cee073bc1cf0073c41973201cf307390192574b932a041b7e072941ce9a652109041cea0668dfb81922066ac0071e81c2e071c81ceb073b01ced073b819e2241c3c501a722af2019707bb72e5241685064841c3e7b17ba7a206e901a676fa5c1b7c069981cb20c8721805e914060d55440073a01ce9073a81ceb063cc4070e81ced073bc1c3b072f81bb656806c8d0b4187f073e11f5fd0ef41bf5001c6e0739c1ce8073a41cea065b01c38073b01cbd063fbb72e4e41581b7777e073881ce4001ce5073981ce7069d81be206ea41aeb0638c1ae7001c7d2a8001c7206adc1c26071a81ce3073901ce5073982b01cba1fc069b81a70079063b89071d01c34073a01cea070da61d90241072db2a590241ea964090419b806bec02990c01060d0197e3c18ae00a640307fa990241073b4aa419207ae06bdaa5904241071d419e20648419ed001cbb072f01cbd06ea41ca4071fc2069b01ca606af4906b840071a41bfd071841cba072ec1cbc072f4032e1481069b819b0070a882432ea6201069841a640c8732807b721da410fdc8580772ffaac16828c19a20668c0071881aa7070e81cb3072d01cb5072d81ab8068e81a3b066a8706ab41c64072e01cba06abbb72e4241dcbea9b041aaf6f206bb059018aa068e81ce1dcbe65b041a3c06ba432d50a01068f832dd520164197b065e40070f01aa106fc01c34072b41cae072bc1cb006ac81cb1066901c7977206a9c1c3e072c81cb4070801972731071941aab06ba0f072f43d81ae61f5065e466f27a200a960304c86982c106dc1b068dc19e4068e99b8a58196a061eb72b98ec15ad728ca815818af001c37069f01beb
  | 17 => 0x400087541041b3c076899f9673e001d65074f41db6076dc1db8076e41a391216e600edcb30772fa5ac1066fc1d6507495bcc32d8ca010ee122631b90b041c6ca64b93b04c86e42c106cac83a83a96a4dcbe93b061f2cca81a7cb32a0418f177207fdcae96b0418ea85ca64a0403721481001d38076ac1c330718c1c3ba63b90b05ddc3214860185cb74a06172d928100b74250590ee42c172a066829d2e4ec1001da206c881c763a453c727200074bc1d27076801da1076881da30688c1b27075901b28177075d003b72d410b65f70ee06eb81baf076901b2a06ce81cf306a801b28edcba99041bb90a76438041b29076b41d3f06c9c1d3e4e10cba75804d88dfdc80329cca017211a0da7e96b043f72a2014bfdcbfe9b040074981b6b075dc1d78075e41d7a067e8183c0762c1b2c201b71074a01d7c075f81cea06e981d300b406dd41bb206cc81b2206c901c710769c2d81b6006c841b3f06cf01b2d074dccf41b2e6fb29df5ae5aa0ad8b899d98fdee9ff41b2306ac01b26162103ec96409052f05b41c76060d13b40075d41d760718c1b7706c981b7b001cfb075d01d75075dc1b2606de4014c8441073981ba013f068e036d4c601065e03d84f3b7258241068fc0073fc1b64073dc1d70075c41d72075cc19f37b906c94406f060d41b6a074841d75075dc1ce30ad074a41b7f77406db81bab06cac1afb06bf44981c6a6af076801afa06ce41b3806cd41b26074c0cd81b2742e7326f40decdfd9ac93e58e01afc06aa41aff733ca7e63b05cd1d843992d44e81c3d06dc41b2006dd41b7406c841a3413b0e7065d401fc070b5edd0b00073f01cf4075b41d6e075bc1d70067c01cfd4c183206c072fc1d7206e801cff073801d6306fb9321090558018bc062f4f981b7b06df5dc01ba0074840258c8c10669d7cddec1d690759c1dc1e818b663706a881cbf06e4ed066f0e074b01d2b00cba77041ca500ba752041c2b00a752305cf6e970cac16b7edca93905ce41c260dba518041b7b7257ae5b2067c16cd52988681087510804361d4601068d8eca7a041d6c062dc187f3e706b99469082814ee930cac1001d3e074fc1d600758419e13f40758c1b71072c41ca43e1073841b72075a418b475b621a04de57e41c3d4ba7af3f2cb6e32b051e81ce16ee001cea074ec1d3c074f41d3e066f81bf5070e1a072b41d60075881ced072b81b6a06db0506dd81cf0074dc1d6b06fb01b7462f5f24f1070d4306ec10c01a75074d41b71072bc1c6847acb6e93b041a79070bc1cfa074881cfb5e70708c1cbd42d072fd1adbb11e00074e81d3c072b19ef6eba4ec14e1066001ce6074dc1d38074e41d3a401a3f06d981b6706da01b6906dc81d3c072a81cfa074d41b6e201d67073e01aee074801d6206dc06073dc1d21070c45481d29557872e98c241064ed7b41b6c066b2dd724ec1677073b52f9d2e8ca81001d36069dcf07299ce41ceb5e2070c40073841d32074d01d35066d41cb45ff06dac1ca5
  | 18 => 0x5ee5f9c1e3a2e97659281075e9bc01bb0001de2078cc1e35078d81ab67ba0738c1cc1da60ba077d1efdedcfe40077841db9078c81e33078d01e3506ad428c1b6c072073c5ed01bb76ee066bc1e37076941be56efdbe965a041c2600dba50041df17e2076cc1c42dc1c81cdef9cc81d02901ce2428001dbe078bc1e31078c81ab20eb9638041df23b80768403b6e5c1077bdecc03b658c106f8c2cea1f65ac17af001db9076c41e2a078ac1e2c078b41dac06cc81c39070ec1c3c0c1d7b078bc2b41cf8077cc1b6f17916510706eec1df5077d0321d520107a07180a9c49018690748c1dfb1276b30a26fd0789c1edbf01e257c9061d00076dc1daf078a01e29078a81e2b06cc01c37070e01c390a9075e41e2d0ab0718c1d2213f4c5dc58c32e99601441e37075ec02ea50c100ba923041d81c3d072fc1c3c0769daa180cba7480432e9ca01073e16c01deb301cc1c19296d84754a92b04186d0fc077d0481ab01edbd81e20074077f9d72cca81001daf0769c1e20078841e220788c1aa30a2076880150848106e901e247626ef06c8c1dfba8dba7a05fcc1ce07a26f2ba6e93b0769ba4ec106485da64a053e01939503b4193f001dfa077f01dfd3f90cb6428041dfe077fc1df5077424072f41de3623001df8077e41dfa077edbac3c15941dfd061e5bb1fb41df4072f0187d6225b00778819f2423001da606fac1d7e077dc1df8077e41dfa07c06888806fc41d6852c0a0067b44c84bbb72e4a4166e6e97aa067b41cb0075a81ce706bddba81cb13ef06dcc21fb07e53a076e01cab06c8819ee073ad6b81dbe067c158c1b64067cc1ca6075c00076901df6077dc1ed7d41d690ca721804fdd7d419ec076f16b158419ee067c41b620730ca7428040076841d79077c81df4077d4329d52011f6077d81e41d37535001d7f075dc1df0077c81df3069cc1c82070ec1df506eac1df9074d83801872076c41ba76333b6077774001d7e06f8c1d76077bc1df0077c41df2069c8e626071073a41be907680196c075801df47a177306ea819e512a12613e3b5067981ca90758c1b78076c01b6b0c7632804f076c372ba62c106be403729481073841db462f42fdc7e96b058062a45101ca0071d42071ec1a1ac94a1a9c0077b21f2d92810758c19c19e6001d6f077a01de9077a81deb074e448c4dc1b6565af1b680075b81de7077a41dea00dc870041deb074ad38f723a5ac1a5c864a053d5a81889aac1d3e0c87428040075c41bb6075a41de20778c1de4077941901cbc06ef0193f074cc1de7066e03f43e44c419b9071f01d3606dad306cf81afc0626f3076a9896e1fa5ac106828606ed81da20759032a1d601da8e96b0772bae2c176c7a3863b90b041c6f071c8ed41b3a45ac4f0019690758c1dbc076f81dbf06e84369d9601181de0ba7e96b052df73aea281
  | 19 => 0x1070e01de106db01c29108cc9981c2c066e418b806a8c187a0668c99c84c8d018e507384bd80078ac1c70079f01e7d079f81e7f072ac1cac5d3071d81ea1077bc1cb7375ecb8769041d7a070881e3f071e41c3607aac1c270fecb58041c75070948c09078f01c29070901cb3732078ec187614494a075a01e63070ac1e6510be16f01d39060f48f04982d50ca01062d2d729d281065f84a80078981c6b077f81e77079e01e79079e81bfe078ec1cb0072981c71077a81c72078e5ea41c32237078e01c2e22a061cdea325f98ec11c1874071ac86fb070a48c41bf8071f2e31cca812380709f71f98ec1070cc18bf7ab1fd001e220719c1dfa079cc1e74079d41e7606bd8738a071b41e78079e81de64382c1d72341bfa175079bc1e36072b81c2e7a6229321610b04eac4f01e33070a41ea23ba070bd0e01bfc063f5fd818f8ec9610905e8836ea0a01061b8bfa0aa586817a622a1f8b8c752a040077f01c61079b41e6e079bc1e70079c41b6416c101c67077f81e72079d01de0063c41b3c1c1bf4071ac1ca8063cc88ce988d81962079f48eedd718ec1278070a418b4063d72a798ec1001df9076b41df1079a81e6b079b01e6d075905076f01e6f076f41e60edcb879041b2c075a06981cbe720081e650799dbc419ba13306cfc196b069fc1b28001e68079a41e6a079ac1cf90c1dba076ec19b800cb875041aa3176001df5077b41e660799c1e68079a43c05941df7076dc1e6b078f01c757dd4018a71a10e9078bc1d200eb25fa01e2706ff432ea160100cba82041bf7085074f9cdc406f81ce01e621b7079801cf5001df2070dc1dea0798c1e64079941e6606b981bea06fac3903941c72071cda070f41df4079a01bf01b2074c41bfe0e6071f81c61062902901bec06fd03a01e73078901bfa06fbddd0fb41c7c429070e01bf20e91b67e706fd89a01c690eb06fd4ea43b01d2322e3e3dae975a04f900077c01c35077a01e61079881e64074edcd819b00ad076c81bbd0ea7fc0706f0001def0779c1e60079841e627f9074b81be3078a41be5077c46bc1bf10c1be4062841be9078ac1bf772706e0cb7428049901e2c0e77340e8001ded077941e3e078fc1e60079841cf7073b83801def066ec1daf0fb9658041e62070881bf8061f86b05e01e200768c1f81be6073dc1be9724077fc1e21074dd5f5cc01bb9061e1cc5be403f6e5c117006ee6972dd281073c01ced73007ffd963090438dfa03f729601ca8d96b040077981dbe078dc1e38078e41e3a06ae95b02e42901a62071990381de8066d01da8078f003fb65010b9077fc18f41a51712c2edc941bbf073c1ee01be2201d3006dc029040a506ed020bd12606ec81bbb141be90a8070adca81df742f076e50b81e01ce87e407a001de4078d41e37078e01ab8
  | 20 => 0x4192c072fc02a5d98107b9c1bba079d01cf6078d81ee90668819b5067ac806ebcfb8cd003190d4117990c864107ba41eea0b9543804196da95e64b04e06de4506de00079b41e2107af81ebf07b801ee107aa41ba107b881bb5079bc1ee5078c402e9d80100ba765041e20076ac1c77109f47eca9619041d21067841d200659612e98e81001e68077f01eb907ae81ebb07af0506dc81dfd07b801e2c06dccbe01c74ca9e65b0419be1c1962333068f018a0074c41d21001e6607adc1eb807ae41ebb2a5071ec1e68064ec18fa064f41caf071a41ce2072f7aa584241072f40079901ca9077e01e3c07ad41eb607adc1eb807006c185072bc1e6607ae81ebc078a0eb81b78076d01c3c06e8da072cc1cf0071c01c6127607180fb81eb906eb08a81c6407b957064e436e98e0123506dcfb2a58241232066e43fb29e0106df418ed2a013e063d41c64001e60072941df4078e01eb107ac81eb307ad01b3406c068081cab0788c1eb607ae01e240693aa06dd01db006b070e01e7506dfd99c1caf073b01c6c070f41c3c0603ea079ccfbd6981c6007b841981e72477060d4cfc18b7079bc8988c81b702301f1075fc1c6206f94e001e3f072901df3078dc1eb007ac41eb207acc1b3378f101ac19c1caa078841eb507adc1e230693fb00cb9770419cea01b72070d81e73072b41cea071a81c3b2702653e8079c41c3e07afc1e703f7079bd1d418333a0062d48079b41b7a22d22e22422506db8922626ab8ca32a040078f01e3407ab41eae07abc1eb006cc036cc06806407ac81eb4078801ea1066065066d8e981dac067070d01e71073a01c68079d41c396ea070e01e6f07af41af30ec9758041e6d066801e6c472063d018301ec37d072ec18b2001e3a077b81e3207aac1eac07ab41eae075e402e59101079cc1941858241dfd070ec1bbe079d41b6d076a41c310637ff07194626b649801eae06e841b680dba648042ea60a010cc841cec23f22b262821960b049880078b41ea8063b819a6783001e34078b01ea507a981ea707aa01b28072d01cb5060701eaa077e01ce074df81da47c1c2c079a4c8c1c6007ad41c31501e67072f81e66070f11ac18293337b6062ad79c186d55db08cc8f4007a901b7b06dc32a58424123b273001e31071d81de507a881ea307a901ea51d0759071f01e3307a9c1ea9077d41ea606de5b37b076841c29072801cbd070f41926068ec1b71070b81c2d23826b3bb070c41eb2101d70079ac6070cc1e6d071bc2071b53e0d265070d0ab81c610639418ea27060192b001c7507790400c9875047fcba41b6c001de212a1bf4f500ca982040078b01c71077801e24079f41e7e079fc1ea0060d41d6b079984a426142c1c77077c01c2e079a01b743760c1c2406ed81c7b
  | 21 => 0x1075adcf1a073f419a1cb7ea6b041a3106890ec8675ca63a041a2c067c81a2a2e63f0001eec07b901f3d07cfc1f6000b875504a901cf163907d801ead2a82ac87cba6a04aa3faa59241001ee8079f01ee007ce41f3a07cec29418f20789c1f22070c01d3407cc01c2507090907584a88c8418fb0c874380562a306fdc4073d41bfc081c2a2f80758c1c2b074d41b22073b4a80aa0a9132a5001ee607af81f3707ce01f3937f072fc1f6307cece98906fe01ef02a7edcb9190430a1073dca8c1d3d073e8a881d2e27e073fc007b901f3507cd81f3707ce01f61074f41f39070b01d3007cb01cc1c2007b981ea81c1e8f91fa01a27073e4f9c1b210ffaa5864107f074ec1d2c073f41ce927c2a12a0001e7607ccc1f3407f070949f01c263b6ffa9e812ba066e01d3d074bc1afc0739c9e89fc9f8007b801eb807cc41f3207ccc1f3407d07cf41c50c98c6c1077f41d38066fc1a2c07cd01c2706e06ff01bfb07b841ea307cd832e9920100632110419ff00edb730419ff3bc0722f5073a01f35063bc1af93a000ecb77041cf00ba743804196607cd01981af585ba63a065d7992c1c75e64b041d25074801d2f07306fe81d3306fedc90329d4a01067d7aa7d92c1dcbe97b069d7992c1066e019e9001f2306906fe83681df1001eb1079941ea907c881f2307c901f2506e0ba068ac2f0196a0601c1f2606fe41a79eca9649072a59064107ac41f2507c9c1eb2079cc1ee8065079901bc1a2607cbc1cbb064ed5ac1f30088f419fc073ec19bf068a10ac1aea2ee073f419a607480007c801f22b75c43b041f2c079c56e76dbb12c1001eab078fc1efc07bf81eff06807b941a6a0b6065901bf3101f2107c8c1e6f07c881e600728c192706ab01deb0688019fe07c9c1c3d07cb01a2207b981a242231d5098c2c174b962a041820001ea807be41efa07bec1efc073d018b107b881efd06fc01bbc077e01961141be507bf81f20079b01eff06884ae9d6e98e8107c8c1f2807c84cdc1f20db7e65b041ee207b8c3f6dd201063cdda8742164007a901ef507bd81ef707be018ad0778c1ebe06fb0fb41df4064f41be0481be107a981e6809081da419b4063c819f1001ea3073a01e7b07bd01ef507bd81ef706043c072e01cef0668c1de207af4197c06fafb72a5a4107ba81ea4074981e660743b3067ec02ea5d01072b55a2a5718ec17e100eca91042ea552012d5063e46063e0800dca7404207ae01cad064e4ecc1d67069c8197806095e849dce800079f01eed07bb81eef07bc1906ee81eb607ae01c7f079f81e60077d41eba073cc1ca8074d81d35073bc371d0a010649c182377fc74e63b04df4007baca06ef32a7992c106ef0007ba542b6064ac196e06ed41cf3077c01ce5074c6169d0a81ca7e64b0418ad181eb1001e74078a01ee507b9c1ee845406ef01db3078e01e290728019eb064801cae0739c1aaf3c1ce2001e7307b901ee507b981ee74af065cc1ca4
  | 22 => 0x106dc01c6f071b4180025905417eb07db99872fa9968107adc372d4e01532b91b054ee58a81edb910904025840c1077dc21cc8201732ba1b07b6e84241962a10b0650a842c1062d8abc1a24001eee07eac1fac07eb41fae0f7077909b753219041b67072841f6007bf01faf07cf01efd07e840150c84107bb41f3e07dcc62c1eb606ddc03fa914106dad9a5d6e90e81cb6e43b041b6007e841b6707e8c1f7f001f34075e41ee807cb01fa507e981fa707ea03c41a2306d881fa9071f01ea207bd81faa07eb01fab2ee07eb4196707eb828dd6ea528107ebc1fae0718c6060069941bf907ecc1fb4076f41eb1ecb7539041f7a06d8c1a6a2ba06cc81b33070a41a6b069a00372dd010738c1a6b069b41b6a069bc1a70001f3007ca01fa107e881fa307e903b41c781c2801f3207bc81c6c071b47b419e21ac2f12b87ddf4bd032dd4e01079c4407384306db01b3772a50c8641072941d7f072ac1d7c2e906da4ba818c007df81e6c066079ac007cb01ee007c901f7d07dfc1fa00e907d944d41c7407bb8b98ae06a0bb41e37079b81a38072f81f6606da41f68071a8207a941b3d069b41cf8073ecba81d7a1bb06d9cba0b94ba4007cac1ebf07c8c1f7c07df41f7e0e80748c1f60074901c732ec0673ee07da41d2e07cb41d772e506da01d3d401d6b076881d6c066f41ea41f713e077941a439cba41d6d2e82e62e7001f2a07af81f7b07df01f7d07df839cae01f3407dfc1c7207dc81c6607a07cb01eee075d81ba8073bc19e4069801d300739819bb00ecb6505806791c4a53ed0c1b69069b019f4074dc1d3a074e419ef074b01d77075ebfa990641071c5ec81841d7f001f7807de41f7a0e4075cc1a2707df01c6f06d901c63071901dc2fc1afc067841df10c195f081fa80602c007ddc1f7807de81c3007df81c31076ccfc4007ae41efd07dd81f7707de01f79075c4807de81c6d06d882d01c6256107df42eced41fa53e7481e6407cfc707d841dbb3f3076f03841dbf43b0be064f82a01c3500ea9550772b996c1ea5321905d3294e810a7068981a3ea74e63b0508c007dc01f7107dc81f730b007dd41f7607de01f7906d069068910a8007ac81ef607dbc1f73071981b81c3b070e87066e05064c4206d5c1c2e0719ce06c9c007bf41d6207ac41f6e07dbc1f7007dc41ea2071901d69067b01b3a3ee067f41c65076841a28753962b041d6f07a42d075cc1c2c073fc1f3743207f3613ff068e772bf9ac1066dcf001eae07bc81f6b07db02d8018c854107d841d3307db81c61202a01c350cba63804018c40c1064a8ad4214c42010ad07c814dd906810709419b0ea9641904dabb1d4c641301d66075a81cf6174066bc19f8068c0bb0fd8007bc81eea07d8c1f6507d981eb707bd01eb427a67107bf0007bc41ee907d881f6307d901f650ae333074f41c390a00ba9738041c2c07bc81eb407c94c840329d9413262aa2ab06680406ca81d3d
  | 23 => 0x402ea4d813ae077b95062edcba3904cd019ad06ec81bb300dcb86041fe60096536042827074981cb50095323041d7072c36c0a0fc1bb20798c1ab706c8c1cee00a4313041c6406fac1cf1068069dc1af3075e41bfd0ac06ec81fe407a9d606f901fff0a0e41ff8001fbc07dc01fb40a0b4282e0a0bc2830072c05e42b4283100a9866041d2312b07df4283107ef81f7f0a0c802ea194107dbcdd01cf7069d019e607b9019ed07306c079902a5d6ea4e810a0841b2e073a41901bf937a075d41fbf72606bbc1fe207f81c9d2281ff30a0d41f6f07fd363aa5e8110f7f70c1ffa632e8c864107a841ba806eb01d6906eac007ed82829173071ec1bb7141d683000a09828270a0a02829172078fc1f7807de4282c07ff4282107fd82823064b1e07ffd509842c1070cc1d4192a074753b91b0400a08c28240a0985bdfc41f760a0a41ff4079f0a84ba32a0540c007ec01f6407ea028210a08828230a0901ca416d06fc01cf87e3071b01bb707dc8282607ecc1f7407d941abbfea321907b6e8ca4107c9c1e78074210804db81c72075e81fee07ecc1bae07d8d0074ff61fa9ac1ecb6219043fb6120184db62a04007ea01f3c07fe41ffb07ff05941d7c0c1cf007ff81f6c07ffc1c6507cf58901c6607f8c1c6807f841beb6b187b642a04576c07fd41d3906dec7201e7e241c26281ff1001f3a07fdc1ff907fe858c36e58a0106ce4c89da41ced73907fec1f6907fcc1a29069b9cfc1f3a341fe00096431041be76ad074b036d90a0172b941a046edba31905d52e8ec1079dffa8c424106ffb6dba8ec107fa0007cc41fee07fc5cae8c68106dc81ba4073901f6007f8c1f31526410a041c62941a30b04007de41dbe07cb41fea07fb01fed07ec9cae5868107fb41ce00af07ce81f3c07efc1f3d070e0507cb419ab061a7b2e50e4106e884b81c3d06ea41ca7071b81fe106acc18dbc8007dd81dbb07f9c1fe807fa41fea133069941ee4ea93219041ab606e981aad07fac1fec07ef01bff0749c1bb206ec0bc830778c1a3e141d3106aadac41b6a078fc1fb707ec01ff106a801fae0619a1db292c16ef06ac0007dcc1f2707dac1fe407f981fe713017c066b832e58a012ef072e81a6107fa01fe97a02fe2fa0c8752804cac1f3632d32f07ea85069f0607fb612e4ca8107eac1e3a07ec8007dbc1f2307d9c1fe007f841fe207f8c4b01cb707dc41f3107f941fe732907fc14c98c6c107ab90f02c81fb607bcd2e46141fb3079981a2032f07ea06dc1bab101faa32a32c07eb03f7212011a000cb842041da906d841e22078d81e23078984a0007ef02a41cb3066001fbb07ef01fbd07ef849c1d2643800b9632041da607efc1fe107cb52d01dff4f13f9079841e20078cc390ad01fa507e9c1f72078881eb80788c5a8007da01efc07d801fb907ee81fbb07ef12b81fbd072c1507ca81f2b07ef818e207f801f2c07efc1efd32906ea0197407f84f0ea07f88021d4d0107fa01c77541fe307f881c6c07f9c1b6e
  | 24 => 0x428781e10a1e41af356a181e6f0a0981fe6201b26070b41e73ea97649041df7070ac4c03d81d7a0788cffc206ad49fceac187007d941da0079d01db53be079c41c603bf070f84e000a0881e670a1cc28740a1d428761bf3b0078a01c7300ca965054901b21079b01fe40a1e41fe54e50a1a41e3b075a81d6f465079c028a1079ac02990dc106ae028a1079b81941b65079c41b66001fff079901ff70a1c028710a1c82873075a01aff0a1d01aee56500ea975041e690a0801fe00a1d41f3d077c82079b41af30a1dc1f3c1af072a428784e20c1c3b16c079e53801e78078c12e84e81e7607890f0799c598007ff41e6207fd4286e0a1bc2870566074c41e68079dc1c26079b01e7822a5f992c11ad001ffb07ebc1ff30a1b0286d0a1b8286f0a1c01d6310307efd2b05a81d2f0789c1d2b070912ec6212d06b12b474f2b8ca43a04007fe41e3e07eb41ff10a1a8286b0a1b0286d1b60a1b9e00feca404b06ac81e6307fe81fba0a1b828700a1bc59c49c1e674a50a1c41d283b95be0a088e981dfe12b07990286006b8c1e3206af81e660828795ba0a1e01ae40f1001ff7078f01fef0a1a028690a1a8286b0a1b01e6207fe41fb906ba41fbb0a1b86b06b41e664a406bb428703b806b88e941ae44bb47406cf41e680f0202e990e01078fc1e6f1a7079bb72b992c14b14bb079bd0ca986c14ad752a61b044e81beeea7f64b041beb3f0b5ca43a041cff001ff0078d41fe80a18428620a18c2864078942bc1ff207ed13853c02b52a41dff4b00db5438041be7001fee0a0fc28600a18428620a18ca0c1ff00a19028651a31a45340a19cbde9d5086410a19c007fb01fa007f90283d0a0f8283f0a1802861074d110828620a1901e70070b01e714b147c0a1b41e7606b945994073f01c7307707480007fac1e3007dfc1fe30a0f0283d0a0f8283f4091c03fb2981074c81e3507eb028600a1881e6e07eb91dc1d2547b079bc1df63ab073e8206a901cfe071c52a919d28c286b47c47a47e4e10e847f001fe90a0e8283b0a0f0283d1a61e006bfc283e5340a0fc286107eb41da506a07dfccd0282510286a07ca41cee079d91e4283147c164078981e3f0a09c1e7f571073fc036dd101079fc1eb20a44e64ae42ba61a051ed3891f4007f9828370a0e028390a0e81cba1a3079c02d46f41cab0a0ec1fed07fa4283d0a0b81fef07689207fb01be7060951075e02828741eb06c1a2e06ac4007f941f7907ef428360a0e028391a207cf81d2d281fa70a0ec1e6907fa01fa90a0801e6a077c4f9c1ab10a1872a5d524106fac6e01cf46ab06fb41cf8069f81f41d81e6e302cc1bc1c243a5141fea06be81feb73274007f8c1f7707eec28340a0d428360a0dc6801d2b201fa50a0e41e6707f981fa70a0e81f7837d
  | 25 => 0x41b231ad432234079f428b643c43516307a8c1b60072b93f828ab07a994d41c2542f0a2fc6ea97219041fe907ce96ee1325ca8107ab448c1eab42b07aa40321d5010c853280400a1b028200a19028bd0a2fc28e007b8028e1076d028a80a284283042f4e80a2a81e780768c1ead07b8cce10a50a109c0321d10107ab43210ca0122607a9c1ead07aa400a1a41eae07ff428610a2e828bb0a2f028bd2260ae0637c30af076c428b107ad0282d07fb81e6f141c7307ae01e750a2b89801d7d4bf66007a9428a326147b5299853219041ea60a2914c81ea826106fb41fe12620788400a19c1eac07fec283f0a2e028b90a2e828bb224301eb30a2f02b428af0ac06107a741eb20a2fc282b0729c3aa60e0100a8761041fea312ec1eb4079c41f028aa0a1fc1eb80a2841ebc191dd49403b29941fca6219054b53f003b2984106f9d4cd3d12994e5595598580207de0d077f81e7f06aa97a01f2c1800a1841ea60a2c828b30a2d028b51fe07ab028630a2dc28b90a0941eb006cd81af706bd52f828e207bb93d54a13d81dfd06aa41f2b077e81ed4a54f14fd3dc00a1801ea507fd028380a2c428b20a2cc28b41fd075d0286a07ad81fe5072801b6007aac28620a2e0282406be81dfc075d828a507abc1b35173079f4287a5244a407bd97a0287c075cff98c824107ca54a4256306f901af506bcc4f52f028e007bb01ef6526525079077e13cd4e949d3d54f401fb5e607ca025e4075b13e400a0f428ae0a2c028b1079b0283f07b84282153d4e907ac539d2f000a0f01ea10a0d028ad0a2b828af0a2c07e41ea80a2c41c7900ea963041b2a0a28c281506e44286507a98283d0a0f81fff1f0071d93fde401fe000edca3041cb807aa539d7dd2c01ea8075a41af006e8003b2a5c106ba818e3ea752190403b259c107abae329d6815b2075b41af006db01df25e3075b003b2d541070a81eff141d6854ca63a04207aa14d13bc1e630758800a29457ee00dc75404606dbc5535002831079d828290a28828a30a2944dc28a64f10a0d14d13a97bb15398ec152107a91fac37150a01a54e63b0773fa968100287d0a1f8287f0a2813c52a428a20a2912f028ad00282b079c01fbf0a1f0287d0a1f8287f1e8074ec28a0075cc1c05781e760a0b41fed0a0b81fef0a1cbb2a5da41181be500ca973041fbe0a1881e785e6078d5206e807b01bf1071a41ab506c901b7606a941e7c06be01b39079d53b4287107a816941c661e106ff81c6407bcc1e77ec652190539c1abe079f16b9f8d2cd2c400a09c1e6c07eec28780a1e4287a0a1ec7901d6f06c35a079c8287d07fac287e07ef01c67079d85078cc28a01028a1074dc0372e9c1175ca9761904188ecc1b7c079fc1b6b079c41ab107a801c62281c601b6079cc1f64079d85dc00a0901e6907ff028750a1d82877
  | 26 => 0x52b019610a5b4cc828b10a4e87e01f3d0798c193907ea45f029200a1a90bd2a01b7d333fe94319041c7a37206b8183b3070a8f8e172d0e811c1ae11f53aaa7cb43a041ffb0659800a3a028e00a4e4293a0a4ec293c2a50ca632805d06be03a594e013773a43b91ef0a2a0293c37a069e88891b8de0a632b91b0428aa0a3dc296507cac30a5981f3375cb63a041f351740708c1b7536b0028e30a2ec29340a4d429360a4dc1db785a942a041fec061a0e80286a3b56e8066c428a40a4e3fa50864100cba6504e847f0d3032ea0e010cb6438042877a64b91b04dd81f6edb6e94b041e33060a80214c98107a8cd071a81c3c3fe0028ba07bfc28b20a4ac292c0a4b4292e076b89dc1a4e0a1f0293007ce81f3c4661f64623363ae00a6536041fe40a1c81ffc07fecc90287700a763004d062c41922079a95a6b943a04293807fd4cec1cb700a6436041e69063a81e3207fd6e9ba52c1dcbe94b041925a6cb43a06972d0e816c1838dce965a04ce01ae200dca5004cd57063e41ab336232606fb828e206fbcda41e7c7fe07bfa1f2d0e8185da62a041c2f070f4fc400a2b428a50a3f828ff0a48029213a07028af0a1bc29230a4901f2d07cbc906cfd0e47a419764353a107ee01f350a19828722f8632a91b0428e5064a0907a901e3733036d0768c28ee079e01b240a39c18f90a3802928061841bf40c1bb00ca6428041bea06484cc800a28828fb0a3f428fe075f899c1d3162d3a3ca6e93b04286b0a3fc0372a0813a2063d81a7dfe9310904193b0a3d4dfdcaa4c6810689cbd428790028a50a1f428f60a3e028f9075e49881ef3060a41b2a37807c941f27071cc28670a1a028fb06becde50c4784196e42d4657362f007ec01f2d0a1a8dbe98ee46c10a2f41c2c079ccd95ce01afc40f00c96520428bd0a1b828b57350a1c002a1d4813340a1d9cd4a73773814af0193637c2bb0fdc6580697190a81edc64390400a1f828f10a3c81d72060901fa90064327041c6b0a1841c7d7312be73333006a80afdcd696e4ca81d64e93b07fa4c824100287907af828710a3a828ed063bc283b987e96b04cd86d0bf4506aba9f2d928100286e0a39c28e80a3a428ea2a30a2c028380a3b019380799c6c83063b1ff0cd018bc2ff2eb7e432f0028750a1b428e60a3a41d6932407dd8286e07bd428374310a29cda46c4a881e79064dd90ae46c1063a8cc8edcd841c2333c0028730a39028e50a39828e72303e4064885ec1f7e0638018ee0a0dc283e077f81e3f36907dd01ee1067d4d8c28a507ae47f800a1c81eb70a098286a0a38c28e40a39428e622f076e82dc2c01b0294207af4283442c074dc1e6a42006bb90cc1d6827b3fe062fc1ca306d841bb30700fe078f81b364300a2ac1ee0079841b7d0788028ac42b32142f42e00287107ad828250a1a428e20a38c28e40a3948b81ebd076e428b90b606b0a4241ebc0a1cc28330a39c2835071ed0ac1ff6
  | 27 => 0x1066bc29a830287d201abb47b43007c981fae7353f2684b019ed3f31019f7062a01ee0874c93b050a4de020a2ccfe4d501cba07ec11f168c1ce8001d3c0a0bc1d3a0678c00a4dc29a90a6a90c6e42c11818e007da028790c852080550dd86c142107eac00a4cc292b0a69029a60a69c292606a9e1d6e4ec13a03a106a8c19b106a9c286407fac7881be33b9071c41bcfc83643b91b041ffd3ba0a5b400a68429a30a690282707ffc29a6066ac28fb0a5ac1aa706a9800a4bc29270a68029a20a68c1e231018b53ed0829a5066b81fec1bf4724eb06f801cbe3b63f72000a4b829260a5fc29a00a68429a206abd0904421062d0fb029300a3c029a407be8f981c3d26a4ee4ba4b63e707aac187c0a087cb63a041e81a4fb4197f065d018c1d2d62b0b407ff05992c8ff41b2500292c0a490297d0a5f8297f0a6801e20876b43b0418b107b3e90a4f81cac4e61ed06c8828ed876a91b051b53981bbb2664ea072e4ec4fc8306aad1ad080407bd81f7e2950fc07588fdcfa8507e86590c824107e8c1afc72a0029200a5e4297b0a5f028fb067f019a7069f028ea0a5f828b6067bc1ebd065d41c674e84b40a0e81a7d0653e82337c1d5e07fdc1fff0a3cd1e41a7f0a58c1a7e0029270a5e81aa84683fd07ce41ef307dec70f9074fcf9c1d610a2ad532d8e815293f30029250a3f429760a5dc29780a5e41df9060062acf8cfe01fa507e9c28e70a5ec1bf83610683f93702614ad4e50a5fcdac2c81ab907cdc28be0a3a8dc41f790728429d90a0107b8c293d07b88286774fa962d93c1d3e28293636b33106be616990e813fb06695c904074ec29a407db01ebb0a0ce9d2e46c1a73b91b05c8c1af80029710a5c8297407cd4369d4e010a3c9d52a46c10cba73804c9504281063d46f800a5b0296e0a5bc282507ff0297107cc440a4bc18a2060e000a3e828f20a5ac296d0a5b8adc1866062801b700a2f0297000cb960042948d52852e41be1874b91b0429428bd066e9da01b7206cb818ad181fa3537642a04a637061ec1f68641b90b041d306f80a4a61cee46c1079c829cc420128c0610028f30a3ac29640a59429660a59c1de73e61028f50738428b50a5a41c2222f47b0a39c29210a2e2976dce81079a41af5864b91b04e91e9c00a3a029610a58c29640779018760600a48c28b2478079b4675f201841ae706bccfa000a3bc28e70a58029610a58829630778cab0a061d5f0a2c4296522b4774c28b40a5bc4079981bb70c1f600a484187306e0a4880294c90106c901e6b11b7467c1ae506bc4f9800a394293e0a4fc29612fa06cb4b0a2bc92290028ec0a390293d0a4f8293f0a5801de02a907ce8ea47061c8ea828ee0a2b82962069f0296c328474
  | 28 => 0x429ae0a69829ff0a8842a220a78c1fa70a0b81d7c0a89029e156e2ea4a246007f801ff01155fd7292032e90a014a76fd3e6edca8690400a6ac1ff00a68c29fc0a7f829ff7200ca4328051f4ecc32e10a010a5ac1fb5cadb84a04f852881a30fe96109076ba6128107fa400a694297d0a7d829f70a7e029f9079e50d91891e118c28540a69c1d730a59c29fb06e881b35072d14c5594b84293c1240a5e429b943706ad028b007edd0e5307fe41bbb4029700a2981fbc07dd028ff07f809186f8192707f9846a3064ce10ee46c106f06e9d0ddbcc1ba36f90e0329f2d8e815fa0b06f30af2829b607f9400a688297a0a7cc29f40a7d429f6079d81db006dd819242028794330f2075c01ef73b90a1e0ab03cc1fbf3e5241ba50a6c10d5bc5bc9bdd7e6932dce810029a00a5e029f10a7c829f30a7d01e7433d09654280428f84300ef06b8028a90a6a029a1075b429610a7d429630a7e001950cc106dec5c0297107ed19b81cad863b91b054a429710a6c50bc1e1532dce811c1f375e60b843c0a6a82967074ac1b7b0a6bd2fd0bc2a01b7f076801b7e06df000a5ec29730a7b829ef079bc18fd0a1c90b03ac297d075a4ec90eca943b0ed12861b90b041b7d42d6ea5f1a4cb63a05bb9ba36badd28107cd7adfe5ac13580029760a5b829e70a7a429ea079a8ccd09c39828a642a43400dcb570429620a4dc297806da01bab00db65005480ac03f03f818290f7064063e01efa0029e40a79429e607fb4292507eac29ad0029720a5a829e30a79029e50a7981e660a6901f7a0ad4230e96548041b51910bc1ff107fcc29330a79c1b6e4653bc2ad7a806c941fa30a4a81b66469101bf407e9828b10730ad0a59019f00a3d41f2622106b981c223fa3f82f7072c1d32d8e8175cb64a0429ab0a7a429e800296e0a59829bf0a78029e10a7882f9506a46142c07fb81ff02029700a4c029e407bbd188ee41c7d2aa0a7bc2a81b2207e8029270a5f002dd4d410a3c42834065981f7d3036e9ce0107f810904f909419c18ba0dc842804fd2132d8e810828fc07f901b3d76b0029690a6ec29bc0a6f41e3d0a69579c1fe00a5dc296b0a4b56c802dd0d41071dd2ad6c81cf700296707eb0293f0a6e029b90a6e829bb32406343a07f9c1fe94250a4a429bd065fd0ecec93cd49d3bca8c29e837406bec1fef3b30a480207ed419bc3029b5076e01fb80a3e41ae85400a598293e0a6dc29b80a6e429ba078e81fb006e9829428ee3f7063b02d829bc0a4a8021d4c8107eb4284297b0a50a3f81af90a285cb63a04282b00dc8500610aa46c1073c41ba04a507d981ce30a3d16062c0fecfebaebe5ac107bdb73fae28106ad43f71d6013eedc7e94b0429290c743280400a4f029340a6b429ae0a6bc29b0078c0be41faa06ccc036e9d810a194da0029d8cc1442a8fe028fc0a6c13993e81a23276
  | 29 => 0x10a1814f41beb5b7068f16bc28620029eb0a78c2a3c0a8f42a3e0a8fc29fd07fcc1bae0a6f81ffd0a59473f866146c0a2a4283f0b85b65ae0a1841a3b06fc01f6c0b44e20eb0029ea0a8ec2a3c0a8f42a3e3fd06fcc2a240a98029ae0a8c428b60a8a0187b0a3ac1a3aed96319041bee07fc41f63442a6a46806ef12fc1b3d0ba0029e80a0b429e00a8e42a3a0a8ec2a3c531068f92952ec03ae5881069ec19ff0a5e429a90a8f418630e407e9803b2e5c142b4e006cd95c82a2106ab8187813a0a3f01a754bc0a6c52d828e7465065ece4bf0029e50a8d82a380a8e428f00a8ec2a3c07ed02a271730a88000a79029bc0a8d42a370a8e018050a698206ab55b01f360a6a458829fd201a78452f819794bd0029e30a6ec2a340a8d81eb706fb41fb70a7f46f8fb028240a0e8196500ea960055b81ce47650a0d41fe606bc028ed0cb852804fb81af116d72e441be407ec01ffc0a2e01be63c1ffe0029e00a6e02a310a8cc2a3407ad12cc28210a0dc19620a181c181dae0a6882a3607fb12d3b72d8e4156b57f567876b63b0429a30a7dc18720c206bb01fe20a0c4fac9075ac29f072b6ae390811c01ff90a2d41be14cba01be306507fedcb9449ce400a8881a3506f8828b40029bc0a6d02a2d0a8b82a2f0a8c0de4b9028e807ead8c82a280a8c829a043b0a8a828ee42b0a6bc1b3e06ebcc9c1a3207ea018720a0a9106ff11b828220a7b800a6ec29b30a8b02a2e0a8bcde038c28324ae0a0ed70a5f4297e0a8c52bc4567563061b029af0a39829a00a7b41fe3065c029f43e807ba81fbf068cc2a20068c4186d069bc28b206f801a7d87a642a052d028280a8a12cc1fa60a3b329f65ac14283240a6b000a6e029b00a8a42a2b0a8b01eac0e04ab0a0bc193a07fe41da60a5e82a2e13607f915915801ae77ef0a5f480a7a829f10a2bd1a8186c081bbb06ba01ae60a7f41a2e06ef4186e14d0029b70a6bc2a280a8a82a2b060a9ce829e90c1da50a5e42a2d07f8d58d5dd4fd1a428e20a5f0c0a7c0186b061b41a2d0a7c5c90282a0a2e01ff2cadb85a041fa506eecb801ff374c7267312800a6d429ad0a8982a280a8a429e70bd0c297713353d0a5e81f3a0a7b8206ee81ff25fd07fc1c8800a6d029ac0a8942a270a8a0dc429760a8a958029e80a2fc1fa007e8c19380a2d429ee068a81a684ae3ed1341351360029b30a6ac2a240a8982a2700b8747046b429b40a5d1cd41c6453e3e53e90a2f41fa13eb06edcaf12b0831cb5c9860029b10a6a42a220a8902a2507a9429e30a6cc1d7f0a5cc2a270718d4e4bb518c29760a7a80190c4c1068a140a7a9bf41abe0a7b01feb06b80287c341bb33e70fa58c824106ed41bae4a910fa00
  | 30 => 0x143e061a028f80a4f029730a18c1c260a28e129d4e8107f8860a1941fe34ee5284e8854a62b055c13a03721520107fec5a83ac39429ad00dc8420763a596812a3002a2b0a88c2a7c0a9f42a7e0a9fcfa01a7b0a7b56dc1af44a70a4d81ca30a5b41ff807ef52ac1c6c525002a7e6f90a2e829ee4780a3c41bac002a290a8842a7a0a9ec2a7c0a9f4f993f10c86e05c02a2b0a7ac2a7f0aa842aa00a2a550a5072ed6c41af24a53650aa893f429e20a7b91d4296b0a0ec2aa34c1fbb0a8f8b523142aa57640a2cc2a6e07dec21d4c6010aaa428b34fd5270aaa019bd752b91b04852012867d00dba7004dc429f9002a250a7f42a760a9dc2a780a9e41d25069c8bdd1a42a3a063ac2837077cc29e90a0e8282046a0a1fd3ec1820244d440a0f52dc2a380a8fc4b86ed96419041a7a064e41826062e9d910fa97258e8143c002a220a7e82a730a8d0282a7fd074e50bd3ec286a6780a1ac329d0e014f806fd0483a59042410608800a7fc2a700a9c42a720a9cc1ef33bc0a8d028a20a9e02879071802a750a78c2a790a0ac4069b01ab94f57fa0c1a3b0a4f81bf20ad0a8c42827060d90b01ba106fd2169d0e8106bd040a1b000a7f42a6e0a9bcee81f740a1b82a300a1ac2a2f210a800a9b42a6e0a9bc2a700a9e028a60a9c82a74068e02a7d0a9f000a7ec28600a6bc2a6c0a9b41a685bf2ed0a6c0286c7610a1d428660a1bc283006df81a370a974380428630a4e428730a1cba5fd92c10730a1d5f9d0a428eb0da5428041b260029f70a7bc2a680a9a42a6a0a9aced01a670a4d429f90a6e42a6d0a8f81f710a4d81ca95a357f06b802a78069a01f690a4881a6907e881f780a5d41aeb07dd02a2a069913b42a29066b0186b4244ee85a732a059b028644ef07f893c01bfc0029f50a7b42a660a9a02a690a1d428760714829f70a6dd3a41ce8081ca75a1331390a0287d0a6b82a2f442a310a3d8c0a8cc2a2706fed08d3bd3b800a7d029ec0a9942a670a9a01ee80a1d028754e73fd4e80a7d829b60739c2820341ca65a03300a8b828ff0a1f028260a6b42a3007f8c91ef202a26421422060ac28bb069fd3b41be90b30a0c13b81b01bfa0a0c41d7c0a1a8282e10018c404106d7670a2b419ddb9da060828675645b65be002a630a9902a650a9996d82a680a9a828760a1f028770a9cdb98287f0029f10a9882a630a9902a650a1c828232fc0a29c210c42010a6c82a660bd3b30c97548056cc8f42a700a1f028a66e30690a2a58fb6ba5d2817630029ed0a0c829e50a8f82a3f0a9802a6106fa429ef0a6bc2a63071fd5e4ca429a407ffc29670a1854f96e16c02863068f41bf306fc81f6e4e70a8810983e50901df106fb400a7b029e40a8f42a3e0a8fc2a60201ffe0c1dba0a9881b6107043a091f829a3061
  | 31 => 0x41888dc2aaa0a9a82a6b0abf82aab0a9b01ca507ef02aae2e90a19028ae0a4a0292a00cb761041d6100cba610419f44f100ba65404292c00ca767041c34075e50f3b2ea52410739c02ea1401070d01c3506f84032a1c010aaac2aaa0aaa16a97b87a41b701f607a882a3f0a0cc2b2206dd41bf50c1cea06abc1ae7071b5ac96e41ae80abb42ae2502aef0ac8051720fe06cb4d842afc87ba64a04d842abb06fdcbb400a9fc2a770abc02af10abc82af343c07fec1b7a0a1c01fbf4371f40a2f01f750a2d42aa10a9882af50abdc2a630aae028ed06bd029210a6a41d740a6fc2aed4ea0718865a80ac807e83573072c81afe06fcd7dc1e6a07dd8cbd7e05c01cb4076f81b2b87ca64a041da206fd42ab906fd00070c87dc2ae75b5002a7c0abb42aee0abbc2af0439588ad4b41a221c2af20a9fc2a600aa8828fc071e4193762a2bd00ec9630429e9067a429eb0a7b029ea074d41db10a0dc2aa20c2aad068c02aac06ee41cba0778ca072fc02e9c881432070f47c81caf07dc41ae01f40a1ac7d41aef0aba000a9e42aea0abac2aec0abb50d82a3c0abbc28fd0a8f42a300aab42a1d42010a3f42af40ab8dd64842813635af06506af429b90a7bc29790a6ec29f0079882aaa06ce019a10a4e01e33066801fff0aac02a3c002a760a9b82ae70aba02ae90aba81f6a43337e0a389aa10527067f00258c54106ca029e157c0a7882a770a8e02aeb0a9e02a390a9ec1c7206aec02588441078fc29e40a79429e62b5062074b8287a0a0c019e2070910b321fa5ac10a9f42a7ccbae96b04372e9e010aa882a640aa8c28a70a8a02a650a3f02aa55e20abb429e9dafec8a0429ee3380a7a43f69d60106ad828a8cb6e94b0429ef0a88028af067c0187932e072e81a029e80a2f019f20a5be16d0ca810a8e36d3a4ec10a8e769fa52c1071ba976d0a81a5dcb4a06d0b246c1002a670a2b02a3f0aae02ab90aae82abb07ced0907d9f078d42a290aaf5eb429e00a4c4aec1c225f34e33a37b23dfbdf8029720a6a428790a7f82a3b0a1b828f24f907fe428340a1f218ae46c11a20a1fc706ad87bd4913ac3b803729081070893e36ba5968154a862a0418360dca54806972d8e81002a600a2942a380aac42ab30aad01f340a0e5eedfdc287d5330a1e828e00a1b0287c5346b00a1f832e9520100cba4204036e9001060b81bfa0ca532804182f0a7dae985a043f72920106b894d000a8e42a310aaa82aab0aab02aad3f60a9ac28617e14620a2e428bb7a40a7ec2aaf075c14b57952d4dd529119828e10a5ed2981ae407fac021d518107fac2a743c852e4a64a806ccdd2a58a810a7b52817cc306a9c1c785a65315302eb07afa13298a81002a350a8b42aa60aa9c2aa80aaa41f293f24e6066ed3cc024c84c15775270a7d829f7070c41a7aedb921904aa81be736f061a829751c28fa070a01fe50ea07f985be13698a81061f92a000a8c42a290aa882aa30aa902aa507c94fb82a243e74ee5240a7cc19600a0f41bb35bd4ad36d
  | 32 => 0x4206cc043ae0abc41d220ab982af0073c02a6b0748dd073c97a01981ca206eb81bb30a2b01af30a8e02af806cd41b3812606ce42b2d0749029f1002abe0acbc2b300acc42b3247b0ace83e01b2f0aa842b340a5882aa20f9066c82af20670a58d8ec2b290683aa0ac0a8802a360a1c02a220a8dc1d200abc41b340a8bc20a5fc286606cc019e70aa8c2af70018f6068e81a38068e400aaf029210acb42b2e0acbc2b3047906cb01b2d070881c2006dc029780a9fd3c42b320aa802b2366a0a7f01b222360acf41f663ab0a1b81fbe073f419a7639075801bad068dc7c803fa51c10a8e403ee50c1002ab90a3f82ab10aca82b2b0acb02b2d07eb51d95a81a3f481cc9a01974282abb0a9f02b2f0a4f42abc0a9f41cb60a4e4293b7c40aafcbe82a290a8a81a27075cc28bf077bc19c1c69202ae30ab8830a4f82aeb0a3bc8e029640abb42aad0620613a106a0633e10a89978018e40a3c81ac29cf8c2a2b06e8c1aff379074941ef50a8c5dd41b200b30a8c81b02927068f42a330a8e8029509010a6e45986801b02aa506d06e072ec1bc1c01c400aadc2b280aca42b2a0acad1d02ae806fd400c841c1068f02ab80a9e42b2c0aae42a7a065501cfa071982abc0a4f42ae00aaf41c68071a7b6ea4a410acc16f9c214942b360a8b90bc1ba906c8030a0f42b2387b942a04cb87d019c022e5c00aac82b230ac902b250ac991bc1a381620aad02b280aad42a76071882b2c5fd0abb42a680a9a42ab80aaec2ab90acac2ae40abb8183a0ab8c2af00a5f0021d09810600abcc2aff076942aee06d9150719000aac02b210ac882b230ac915841a36160241a88fc196b0aac82b260a9d01cad0e12f10a4c029325819fe0a8802a21781d6a0a2d81de60718070aae82ab90aae050ab881bee0ab856e402e9cc81791b42aec3f7429071841c6206cc42b3006aa0dc425fa0aca42aeb0aca000abfc2b200ac886c42b290ac986cd906a42c10acb400aab02aa40abf42afe0abfc2b2007e811a41bed0a6d82f528c1982a6f0ac8829300aabc2a700a9fc28e26ac067e42ae05429370aa802a630a4c42ab2067e8dd1d0aca1d64c42814c28e4741e7606da029f85b25fc0a7f41af10a8a41af2782a2c0a8f429610a3981a2d062d828e236b073dc5cc2942a780a3e41a2f0617c1cae060062063064002aaa0abec2afc0abf42afe4a1068c019f70778020a7ec2aac0ac802aad067e0a070e82ab0074ec2ab41d26bc002aa90abe82afb0abf02afd0aaec7c5aa52801a2f0a2bc2aab0abfc2aac0a9b41be70aae81c390aabd81c2ab30aac829305b25f6070ec1bfe0a99c2b2a06df41bfd1bf3b4702a2a06cd42b24282ae4070801bff002aa80abe42afa0abec2afc465539068b84e0d
  | 33 => 0x113807b0a4dc1d3c0a4e81bec42812e25bf4b201ab07bf0a8b50a41caf1f40a4c87a829660ba5328054ea58681081d31074f81b371750a8e828ff0a5cc2972001ef80aab82af20adb02b6d0a1bc1af1074e41d31770074b8282a0a4f024b14fb0a3f81bf70a5c51842974002af90a4f82b3e0fa876963b0418f4063e90ffb29d0641002b670ada02b690ada82ae90a3c428ac0acac19320a49c29760a5dc2978075ac2aba06db1e982b760719c1c6806cc83dc1ca8074e47e41d27207ec728ee000ad982b670ada02b69076a5bd42976075a829780adac28f00adbd9802b300add82b6e0718c29ab0acc41c670a6b1f902b33071a002e9d181074ddd885b9d8c00ad902b650ad982b676f30a5cc297406ea41d680a5d8297d078a428af5fc0ada4306eac2b740a4c02b6d63e7a30adb325f996c10a6a0ea42b2e0a6a5cfc2b307600abedd842a614f3002af10ad882b630ad902b650adb4283906d9c2b260a3b03d82b670ada42ab50adc82a6c074d1e842b71074e01c630f20689bb29906410dca738042aaa53a642a05ce990a810aaa8ebc1c7f1f21f0002aec0acf82b3f0ad8140a627b24206cf0296c07f8c707aac29f60abf41da6072bc1d30002aeb0acf02b3d0acf82b3f07700963110520a42791c2aad0ad802aed0aab82b610acc41eb506ce81cf06780a5a8296c074fc2af00a1905182b6b0a7d02afb073d42a3a0a8ec2a39069fc1c28076901e200abcc1e325f306ca41a01d2d06ef82b2b073ec1abb073fc1fbf0a9dc28a2118d42b2507184cdc1c60cba610905d4e986c1002b380ad8c4ad8e000ab982b370ace02b390ace82af80a3f028020aaa42b3c0acf8296a0aba42aaa06f0abe99d02a260abb02b310a8d0296b0a3fdc07ac429f10a7a01fbd06ec01b250a6941da0002ae50a4a82b360ace02b39066b01fc9d02aa80acec2ae80aaa419606730a5941d3307ef01d32066842af706c942af90acc000ab902abc0acd42b360acdc2b384a10a680c073a41f89cc2aa70ace82ae70aaa0ddc1b340a5902966070f41d390ad959c850a8c81d7e07a8c1e3e0a8d13bc1ee5074f10e028760718440ad8028b1082a3d074c41d3206ce819a2066801f290679c2afd437002b350a8ac1bab00ec945042afb067b800ab842b320accc2b340acd51f81ec9c0fa42b370ace42aa50ace0296166f0a9e02afc62c0a8842af30ac8c2b62074b82b240a6ad8e41d230a4cd0e41c3f0a6a10f41d3c078e000ab802ab80acc42b320accc2b3447d4b7070901ce50ab84206cc02b360acdc1df60a1f01cec0a9dc2afb0abc82b220abc41b2f0a6a81d240a6a4192c0728c1d2906ea81b26074941ee1074ac29a60748c1d280a1c82a31073c41d2a074b000aafc2b300acc42b320accd1f12d81b2f28297b073902b350ab881a2c077d59b429ff0ab941a2d0acec2b60
  | 34 => 0x123d13b23f002baa065982af23fa00b96140400acdc297c0aea02ba90aead3d029b70a6e01dac7f37e70a7902af50a5b029e80a6881cba06491fe429e9072a42a210818819c00acb82ba70aea02ba90aea81881dab0aeb02afa07d91a842b72060941d6f072a50d01d79060a86c029f0060c01832060c418347ec002b350a5e82ba60ae9c2ba80aea41abb1e507d0ef2e40a6802b370aeac2af9067c02b6a0ad9829b50a6dc196b0bb0aa941c73077bc3901ce50a6f02b3f0acf82b3d073a01ce70a6fd8f82b730a70aed84f01b2e3ec3f70aeb82a02baf002b340acb02ba50ae982ba70aea02a3e0ee2e3069082baa0aeb02af80a4f02b650a6d01da90a5818076841dee07ab82aa4069a428a60aed01dad0aed51810fc296e0a5f01de0076b8297a07aac1daf002b330acac2ba40ae982ba70ed2e20680a8f42ba90abdc2b640a6cc293b0a4fc1da05c1ded52b061f02aa3241cb51420aed0be81eaa0a4b84076fc1de750590296d220610f83654d000acc91076b400ae88296b0a69029a80a5e82a700a6a400acc02ba10ae8c2ba42bf0650abd029e00a5b4293c072b81e2b076ac1ea7002b2f0ac9c2ba00ae842ba20ae8caf819018780a9fc2b690ae942ba70abcc2ba60769029270a5901bf47bf0a4edfc418ab0a3942ba90aea02b6b7fe0adb5c77d0d2530076a029e60728829e507286e1318ec107a941e29002b2d0adf82b7f0ae802ba12bc06277c0ae8c2af1060882b6213e0a4e4182307d94296a06091dfc1e28b8ca73a041ea3071f800acac29700aafc2b230adf02b7d0adf82b7f0ab8029710a7c81d7a074d02a6a0ad954d0187407ba82a7b2ba060075e029760abbc1cae0a5cc29bb070f819bc0acf028220a4bd0d84f0192246f72b075b4297d0a5a870ae9c7e029a24bc0a6944cb25f992c1d97e64b05cf430a4f8293a072c51cc1834060cb71f992c12c18fa063dc18f8002b780ade82b7b0a5c0297f0adf54a02ba8753961b0400ac94296a0abf42b760addc2b780ade5a00edc97042a7452f0a5bc2b7a0adf02b7b0a3f01be90a5cc2b3f0adf818a0076e81c720adf418294c2b600a6e9e91d0e586c119490182c0a6e81dbf0ae910c54a41cab0a4cc00ac882afa0adcc2b740add42b760a9c829a20a68c1d770a69420acf02b780ab981db60adf0292e0a3f42b7b0ae8c2b3e7b27f1071d028b7071d41cb4075ed0802ae015eddfddfe5fe000ac842af90adc82b730add02b750acd81f39061a81f720a2dc2ae500ba75405f88292c0a4d4215dd81c7e075e829b00a5a04c418f742b0a5a47b461c00abfc2af70adc82b73074d41d740a9bcba82ae3075e0292bedc9619041eab7700a0b1bb000abf42b6e0adbc2b700adc53d01d30068b04dc2b320a5f41d720acbc1f350ab842923078cc28b9
  | 35 => 0x42a2b57c065c829e50a7c829e9181e317af0a7bc1921edc976904193a0a6a76ffb1681ed95439041c7c00dc95604187a369368002b760af9c2be80afa42bea3250ab3030a7c82b780afb029fa0a5b818a7078fc2bf70097537041e3f0a7fdeb029a3570071e4cdc00add029b90af942be60af9c2be85310053215041df63220a82460a6f82b750afa42beb079942b370065311041e680a7c8296a062ec2ae20a78418220afc8297e0a69c19340a7f42ba40a5e9e076fc1cf47c2841db406a9d5d02a39077851f029e40aac41d655730a8f029b15750a7b9fc9df82a2c576b8c742a0420acf82baf0a8a81cf9071d53e01874002b700af842be20af8c2be4194841935062e55ec2be60acd02be71fe0afa42ba20a5e02bea073cadd7192c14b9076f829a0073dc00adb82bbf0af802be10af881e281280a3102b700af902be60af9430a5d02bee0a5d429f90a1d029a30a7e09e018290ade018b40af9c1cfe06f902a150e010a78000adb02bbd0adf82974069ec2b7d002bbc0aef42bbe0aefc1cac0a38041252fa0a00af842be30af897077fc2be56b60fb0a7ac1c210769980a5982be40ae9c1db80708d1d42bec060e930aca5fec1da40a4801e8207a8429271c1ea20a6a0807acd5002b6a0ad882bbb0aef02bbd0aef949c2aba2f900a7533042bbf0af842b2d56a0afa82975060f9fe42873060fc186006185ff818704670a7f9a0a88c18f10a8cc00ada029ad07d982b600aee42bba0aeec2bbc525072a41b3f1222f707d5150c2bbe0acb03e029e87e20a5801da30b332f07ac02974076d429b4472079ff2a1d924106bf0cc418233c1da95680638ce0afa02962078f82a7706807af81df3079881fa207cf029b50a8c429b8064d429e30a6ec1a7c06c81dec1b220aa9829ba7f076a0a6f890a785e16e002b660a6ac1f640aedc2bb80aee42bba5230729c1b3d1202f507b4930aef02b2a077843d829e6076edf801da10b1076cd1c0182238d0af9c2961078f42a76067073e41c39070d4c0aa9470a5b01e7c0a488372e0e010a5fc29b80a68802ea0c810a6b829f50a6c829f60a8b829b806bfc18fb7670a6ec6f6431090429bd432a90b052a45a53b81d78dcaf64b041da41691bb0a6f41f3c77e07ce8286f371002b600ace02bb10aec82bb30aed13f418a95370a1d02ab056b0a9fc2bbc07d2ef53807aa02b242fd073a81d7b0add428f6062f029ac46a076895841ef40aeb818330ded81dba072f82964070d829b20a6b82a2a064b829b406be42a3206bedfa41ce27630a6df990c42410a6e53ad29800acf82bb10aec93ec180ca41fb60ac882d4842010a5a54a1cc6810a4bc00acec2b330aeb02bae0aebd3e02ba0076c01f21065e04f029ac0a6a429a50a5d429a30a5841db50aaac1db40a2b400aeb02bae0a5bc29bb7fc0aee828f0
  | 36 => 0x4296c068b9c981d2e074b50901d2b07f002c270b0a02c290b0a910abf830a9c82b220ade42c2c0ade81f7c0afbc2af60abec2c370acd14a81f36fec43090400aed02b680aeb02c250b0982c270b0a028a85713c1a74071f1bf41f2f0ac802be60a6f02b220b0a82b7806990cd81fb5077ccdc6a1f71ac10a5943b2a62010769c1f7a076a02a320a8d01d2b078a42a390a9e419ba068a060ae942b60082b680afb41f68068b90a41a61068fc2a7c07dd468419fe1400aec42c220b08c2c240b09428a556e302b3907ca42afd0af8c2c270add42bf8078a0297e076942b2a076981a600688436990a011f7079e42bfe0acfc1a6f081aec0aa9c1a270ab980281da1075f02ae1da6ec3b04007eac2ba50aff82bff0b0855a880a9cc2af96b60a78d9901d2e6ee074e81e3f07eb8297a0aef819fb067d0296c071bc1da50a7ec19fe0a4cc00aeb02b600ae902bfd0aff82bff0b0815a47073b42ab6096d41f6b07c982afc5b70aeb82c220adc01ea1068981f240abe02b630af802c210788c1d3d069a81a29002bab0aff02bfd0aff82bff0a1fd5a060af802ab50aef818f407c956d82c210adbc29e1cb73219042a350ad8429b623e0a6fc187a0a78c18a90a7901d67076b41f3700dba42041cb906490197a063a42064882be2075902bee0a7f41cb70a7f81b2b0a7fc00aea02bf90afe82bfb063c41f220abe02a222360a3fc29e00ab9f2e1d06410669819a9002ba60afdc2bf90afe8cd42ed3082b690ada82a260c29b2077d01df3078c829bc0a78029bf002bf60afe02bf9078fd813f0ba6c2bfb0a6ada0a6fc29ac0a6f800ae902bf50afd82bf7063b41efe0abd02e44082bb90aedc8c828fb0ab8c1ab9002ba30a7a02b7b0afd02bf50afd82bf75600aed429ab5ac063b01efd0abcccc82e194031290a7b82ba50afe42b670aed01c01d250a5ec1dbe0b09029fd0a7c829af4ad077c829e95a50a8b429fe5a40a7ad69829ed7af0a7c419710a9d420a7fc29b15a7074ac1ca777d0629800ae8829e70afcc2bf4064f429ed0790a7c54cc1ee80ab8429f306adc00ae8429e60afc82bf40afd54f95e0cc02d97384142b6506b982afa0a9ac18ec064a419380a8c420aecc29a90a9a01d23002ba00afc42bf30afd02aaa0aed42b640a6d818ec0a6b029b9072bc29ba0aac429bcbac985a0429bd002b7e0a78c2bef0afc42bf2ec9876904cb02c8a0c18e607bdd5d02aed0afcc2b610aec82aa70a6902b340aec02bb606b8829a9061b429b60a7c42be20a6dc18ea07ca829b80a7c829ba0a7cc29bc0a6f829bf57e063c429e0066b2eb261281002b7b0a7802b730afb02bed0afb82bef5380aeb429a332a0b0448063901ef50abac2bb40781210a7982b7d0afc42b3f073f41c310a5cc1db60af801a029ea0aff029a70a7842a62077a92942a250a78c297f
  | 37 => 0x10a2f169418d7c41fa707d8828fc0ace17cdd082c3e0b1802bac0b0fcc0afe829f00adf42aaf076f02c230b09829300a9e01dbd062dc2a7e065c018e70a5f42ab20a9c82bbb074d82c692ea5630a9d42a7f076f9d842aa1066bc1ea4066cc18f7063d4193c063d819f7064f41963002be70a8b02bbf0b0e02c3a0b0ec1897c01fa607d8428fb0acdd7c9c0a8c82be90b0f42bab2c29ef0a8d82c220875408042b7c0a6f81e21075a01e7c079e86084061d029f60b19c1ef607b88197f077b400af942bbd0b0d82c370b0e02c390a2e56882b6d0afd17b81fa407cfc28f90acd57c1a0b0ec2c3d0a9a42ba9242a6a0a7c429bd0b08c2a6f7f70b1981874061d4656043c0a9f8a57d0a9ec196d0a9f02aaf0818af0a9fc1e7e5b4002be40a8a42c350b0dc2c387e60a48418640adb02a2f0af982ba70b0e82ba80b0ec2bff0628418a307ae42a33074c82932079e01f69074d8297d061ac00af8c2a280aeec2c340b0d42c360b0dc28b75a0797b01fa207cf428f70accd7b980afc82a2e0ae9c2c3a1c19ac072a0197f0a7bfb19502410a6e82c20066a830a8b9fd10e5fcc7061881fb7062b02aac5ae074c02a7c53d0a9ec00af842bb90b0c82c330b0d02c35702929074817a81f3b0a3d42b315ec582c370b0e42ba51429ed078e029bc066a82c62062d828eb0a9b818b7063a418b8062e400af802b740aee02c310b0c82c330b0d1b0ada02bef0add57a41f7f07ce828f40acc17ad507dd82c361029b87f2064f02066a030b184183d53a079e56b800aefc2c326819a80afb81f76061e01879061f028fc002bbe0a88c2b720aed82c2f0b0c02c310b0c99062bc1e610a3a179c2b2e061bc2b730a8e01f740b0d82ba20b0941da4069a1080187007dd82afe061b82a6b0a7a82bfc062d4186c5390a9dc18b6063981f7507ddc28fb061ec187d061c828ee061cc1871002bbd0adc42c2e0b0bc2c300b0c428b157a602a7907cd42b290afbc29e5067c82c330a9842ba10b0d02afd07ef82bee202a620a7a42c3e0a5bc2afc0afdc2c39067d02bf80adcc1db2183078d02b650afb14dc28b9301f2f07ad81f360affc28fa0aa9d0c41fb200db842050cc1f7307dc81f7507dd000aeec2b6f0b0b02c2d0b0b82c2f0a2bd5e160adc02aa20ac9c1daf0b0c42c320a48c1fbc076c02b710afd8296d081eaf0678c1a320a2c82bfd0aa942a2d078b81da907dcc1da807dc4e4321aa002b6e0b0ac2c2c0b0b42c2e5775402a58c410adb81a2c0a9d41f2f0ac942b7c0b0bc2c300abe41a250afd02c3a0aa8c2bfb077801dab071b01daf07e91be82bac0a5b9ca01d302aa426074b428400adb02c290b0a82c2b0b0b137b80a9d01f3007cb82b242290b0b82b7c0b0bc2af8076fc1daa0afcc2c39375076ba9950864119be01f290aea82a37078b82a3e
  | 38 => 0x56e02c790aad800affc2a640b1c02c710b1c82c7307a063c018b10acf82c39483f42a6a0b1d42be30b1d82a340b0ec2a6e0a8ac19e10b1e019e40a5882a78063d82c79102c7b07e8c193c0a8c01efb002bfe0afd82c6f0b1c02c710b1c81e429320b1d82be20779018be0aaac2a2a062c818b7062c418b0062cc18f5002bfd0aec42bf50b1b82c6f0b1c02c710780ae9418ae626065981fbc07ddc29310adb58a01c82be00b1cc2be10b1d01de30610b1f82a290a7d41fa50b0c82aa70a9a4d0b1d82a7720b060b818af063d2e3250e8108296a0a4b0296b062f109d0a42a754230bc002bfb0a9802c6c0b1b42c6e0b1bc28ef5b80760b0a81faf0075431042a650aef860b1a019e00a9a434a30a9d42b390a9cc19bf064dc1e771029360a9d81f7e0a9a01fb107bd81fa985db72a0400afe02a3d0b1a42c6a0b1ac2c6c0a3b16d41cc1ca60b09c2a630aef0256a0a99c2a240a5bc2a690a7e02a660a0cc1e7f07e9c1faf07eb81d60066c5fa02934002bf70a8f02c680b1a82c6b0720a8942a620afe42bbb07c9c1ef30a9981d3f07cf419b0002bf60a8ec2baa0afb82c670b1a42c6a0a3a81c419bf07df82c2b0b0942a610b1b02bba062bc2a650b1dc2a22062d82a710a49979422240a0b8307e941e7d0a8c03994855a148800b1982c670b1a01f7610296c0b0bd59c00afd02a390b1942c6606f07eac1faa0a8fc1d3c0a98c19ad0a4c05079c429f4067d0296b002bf30a8e02ba70afac2c640b1942c660b19c28e706e060ec2c220a4d8196a0a8f82c690aedc2b320b0b419bc062b02c6d0a98829ff066e0361d0e01062c82a6d0a4881e6f5e10a4b83881f76079e41fa907e8400afc42a360ae942be90b1882c630b1902c650a3941b17e8193a07ec01f6b0a4942b615fc066102b790b0802ba60a8f02bb50b1a1dfd50b0a9fc41ab10a98029fd0608c1f790b0996e42c2b0a48029760b0b45060c8b066e818aa2be062c42a320a9a02921071ed7801e781ff0a8cc1fa00a0a429f107dc81fa8ca973190725d0c6410a4b000afb82ba20af982c3f0b1802c610b18828e206907ff17dc193707eb41f680a4882b3e5f90630aec82c65481f6a0b08029f60a7e829e607dd82c330689418205b60b0a01de30a3f429730b0a8029951410b0ac60aaac18ec061ec1d6f06e80507fdc2bfc0c2a61060b818a6062b428fd5bc1fb0ab907f82a2b0a8a81fef0a8b01fe700874220400afac2a300adfc2be30b0f02c3d0b0f82c3f0a2fd6a019819310ad902ab507fd42b735f407ea81f650a3fc2b3b5f60600a6e02a360afb42c610a9bc2baf076c41936065cd680f7fd4f3063f029f70a8a42a280a7b82b210a89d07ff0a894ed918819a70ada81871d8ec95a042b660a3e81fa0077c55ac19a956d002c3d0640aeb41e60066c8182a7f27e8002be80adf02be00b0e42c3a0b0ec2c3c
  | 39 => 0x157143d060801823060981caf5e1063bc32a5d2010a5f54d800b1802aa50b0e02cb10b2c82cb30b2d029345fd0bb0a6a01f601c1db0079a8282e0aee42b2a4b4077ec1ce8066ac19e8066e426fd2286bc57c7ec0a99c2c346f20afdc2ba20adac2a796e50a8b429f222137c1fb0b1d81cb00b1b4ba07f01dfd6f31fd1fe068cc7fc88000b0fc2c370b2c02cb10b2c82cb30a4cd7f02e970a9942c690a7edfb44f02a7c0b1842c230aac959c9dc1caf07db850a9bc193e077f01e34077f6936dce81a8d965a042d01e6c381df9069a2dcb246c1077cc00b2b42caf0affc1ded077bcec17cc00b0e82cab0b2b02cad0b2b920a6898882c740aff9a9829bf0b1d802a590013043c3077ac1d7a06fb02a3f7e73300aab0eb82ab0081ca9067c02a3406fd01eed0aab400b0e02cab0b2b02c3a0aff01f67077b19e42a680a5bc2aac0aab400b0bc2ca80b2adca9cac297f0aae498da881cb3002c360b0b82ca70b2a42079817fc2c387e207ba15c89882b610728cec8ecc2a22002c350b2982ca70b2a02ca90a4a42c0d0a8ec2c3f00dcba605f881f34078f42c360afe02aa7064cc2aa0078a41e370feda7804eb0036e9c81076841be70a8dc29ed079842be9061d01ca20aa986fc1f610a993fb2486414f1068f01971547320a04cfedcf24ac1002c2e0b1fc2ca10a4897ac2a46067dc297607e981cbc063f42c30067d83dc2a26079a4507c8c018840013aa0c1da9088e42c370a7a4192c0a9a81e220a9a01e21065e800b1f42c7e0b2817a44065c82ba50abd81de70a9b019b40a0842a7e0669429e80abcc7b42a620a99400b0ac2c7c0b1f82c7f0b2842bef0a8dc1dad074e82a330affc00b0881bbd6780a6fc189bf800b0a42c210b1e82c7b0b1f02c7d0a463207fa01fa30a4f42b7963407e7091420afb42a3106d060a41dab07a801a41cfc202a21067c9cc8186a002c280b1e42c7a0b1ec2c7c0a3065c42b7807d2040afb02aa20a8c02970076a81e7f0a8d15bc19f1072d8296b74a961a042b660b184ca1d06810a9fc18fd0658cb002c250aee42bfd0b1d82c770b1e02c790a3e42802bba62e07f901f7f0a4e42b7563007a602c7b0b1f42c6c0a5b42c370a8b41a418250aa9c2c36077e42c3a0aab01dfa064902aaf0c2ca607e801ab40b2941a25071f32e9906410688c1dfa0b0fcc982bf72b91384e63290aaecc9c3b000b1d02c750b1d82c775eb0b0f42c7f5830b1e42c7a0b1f42c3e0608d9bc2c7c06d0a94328042c3e6c00b0842a660aed42c720b1cc2c740b1d428f507c0a0ac2ba90b0c018b214196a0a4d42b710a9b02c770b1e42be50b1e0ee840a8d82a700ad842ca1062c02a2d0728c29310678c2b7c060cd5cc18e05320a4f83067a97c02ab84e3c973219041efc07edc2a314770b1f01942c7a
  | 40 => 0x41c2a23453c078cc1d2c23500743220430b2b82a21852b91b04e981c27070841c24002ced6360ab9c1bfd0b0f48b48c08b800b1e02ce90b3a82ceb0b3b01ce80a8f820b1e82c3b0b0f01fa707a9c2aec0aaa94e01aa3481a5b0ef002c770b3a42cea0b3ad8d03c819bd0afc01e320af8c1ce70a8f42c790b0ec19f0079801fa607a99a078d41e330ee701a01e2e06a8800b1d82abb0b1b82ce70b3a02ce90b3a8296a6330f1733541f761d6942c780a1902c38078f030b1e82c7b0b29829be0b2bdbc9dc02ba10aaa01ce3568060e82af8074a82bb8073f82aab6e17340a8a022310afbc2b604ea078c42a6323e067bcec82c6a7282fe6fb232078cdca48cc8d01a69235236002c750b1b42ce60b3a02ce90f02a17320b0dcfc7fb2e4e410b1e02b7f3f10a98000b1cc2c6b0b3902ce60b39d8c03b830b0d41e3906aa01821060dff72e4e41442b7d702a3f0afac00b1c42c690b38c2ce40b3958b83b01a42bf6067082c35076c82cb60b2e41ce10abc42af3078941e236bc3e63680b285d9429a00a7f42a2d073ed70aba019f9682b3b002c700aad42c240b1a02ce10b3882ce30b390296462d0eb068079e98e080aaec3ae596010b0cc29f406cd41e382aa0a9ec1d380ecb7580429fa0a8a9ff02ae15760aee82ae50aaac2ae40aaa419f60ac9029a4066ec2b3806a941e63065b418fc062bc1ee506aa81a390b1f450649c40a9c42a7d0a6a819f40a5f11aa1dae86c10a5f54c4192d632a10b04297f002c6b0b2f82cbf0e60b1b42c2f065ac1f7b338068c89f15d400b1a82aaf0b2ec2cbc0b2f42cbe060b82a7a0aad42c6c0b0b81a7f07de82ab907d9819e607c801a23002c690b1842cba0b2ec2cbc0b2f4293d6260e4061076e42ca307da420b1ac2ce107cec2c2d078bc2ca52620abd02cea53b0a9e82a757680b1ec2ba90abd81efb07de01f3f0b1e81aa0065c44942a25072e41eaa078f84982aa60a0f819680abfc2b337c18f70ac80192b2e30758c4c8192a07d8c2c220a6c44cc00b1a02aad0b1802cb90b2e82cbb0b2f0293c0e3060079c830b1a82ce00b0b02a7d0aea02be50a9e81924065a16902aff0b1c82a240648c2afe0a43208042f82caf072dca0ab9cd078901966002c660aaac2bfa0b0f82cb70b2e02cb90b2e988c385e1c5079bd8b82ab10b1a02aea0b0a82c750afec2a6c0a889fd029eb0aad419770aae42cae0aaf42aa30aaf019ee0abf0297c0acc0407cf81fb7060ec29b40a5d01efe0a9d41fa8062a8192a4280d5e81db107bf01f220638f73aa5e815a3062a8197b5e8002c640aaa42cb50b2ddc0afb02c730a88029ab0aabd7f02a674270a68018f1002f81a2c7f10629000b1882aa70afd82c3a0b2cc2cb50b2d82f5bfc2c710afddff02aad0b1902c24078a02c67
  | 41 => 0x42aed0aba41a7a065e81fa40a9b81fb607fec1fb256e07dc000b2dc2afc0b2bc2d280b4a42d2b6741320af06bcc1cef0ad0670acbe990c82410c80ac842c7a079f01d7d071a42c680acbc1a7b065c829fe7aa079a01f2d0ac946ec2b300aac42abc074801e26067cc2b3107eb42af02be0ac802b241ccc029f90acc828b106a9297250e81063c828ae071b829e34e5175002cb40abe42d250b4982d270b4a19c44bc2b02c3c0b38c1af0073b175bc1819700abfc2cb60b1e02c660acb59941a790b4c42b2e0ac8c2cb90acbc2a600abb81d3e0abf82b22101fe407fd81ebb0829f007fdd9bd9c01fae0a7dc1f6c0a7e188000b19c2d274b807cc160a3cc3aa596010a7892f000b2c428af0b1942d220b4902d250a9079802ae20aafc29360a7982ce00aaec2e01882c75076cc2ab7079ac29e30bc0acb02aeb0acb429ed07cb92d829ff0a78428f146e4bb470002cb00abd42c640b2a02d210b48c2d2406bb02dc2afb0b2c82c740abfc1fbf0acac2abe0a7941e6a0a7888d9dd81f270a7802ec1f2d0acb029ec002caf0b29c2d200b4842d220b48c29a312a0a7073fc2bfb0b3dc1faf4820b2c42c720b1cc2d26078fc1fbe0acbc1f6106d802d280a8ec2ae007ff02abd6f51630ab942ab60730b3801ea4067c41e6319090e997dc2b290ab9029e40abe01e69382c61002cae0abcc2cff0b4802d210b4884a42980258c941073f42bf90b3d41fad402af90afe82af80b2bc2c700b1c51078f41fbc079d82b2d0affc2afc0a9c81b3e07d0a8e42abe07fe82c720b08dbcc18f80ac8018e60b0fc29e2281ba556d06ae0025040c107641080430b28419aa0b1fc1e3ffdba91904e84ffc2abf5f20abcc00b3ec2cfd0a5f41e7e07ab0506d3b3b853219042a14c201074e14dd08281002cf9067942aee0b1a430b0981c25002ca40b3d42cf60b3dc2cf80a5e03fc1f02ab63e00afc42cec7ab073d02ca60b19c2c680afd82b24070a81e3407ecc2c3d073a82a300aad4fe42ab90c2aed067902c250a3817b01ceb078e0fa419a3a5db63a041ea6002ca20b3cc2cf40b3d42cf663f0fd07a0a7a450abb818e406ab42bef2f47a90afb82ca40b1942c660ac8819e822f0afd0df81fb1079ac2bf30a99c1b332700b19c2aa807fbc2ab0078e5ba02be4b74c91b043066801e35fdba909052ad7a02aea0abb82af11f4072d41aa20a7c02a22002c7f0b1dc2cf10b3c82cf30a5cd8f03e81e7407a881b650a8c41bf20b1902c63063077bc2ab8073942c200a2ec1ce63e40b0bc1bf00abc01c23002c7e0a1f02cef0b3c02cf10b3c829720f907606ce01f7e3cc242ca00b1842c620aa902ca8060b02ca406cbc197d0aba82c23066802bf406cc01e3b079cc1ea10b38c28e96e5062073b82bea7a50096213042c340b2c41c2307eb01eef079981ce30ad949ac7182a38854b63b042abd06ff81aa7
  | 42 => 0x5fac2cb907af5d88187f6337f17630aca51d0dccbe4c8400b3d82b3b0b59c2d680b5a42d6a0a7a85c43b8297406807fd81e430ad842cf80b2e42d6e0b2e82d6d5ae068f01eeb0ad942cfb06e9c2b220b5bc2aa206cb42b300b4a02b2c0ae846a82b2f0acac19610ada42d760aca0192f78bcc2ca80a7f16d82b2e06ec8742190400b3d02b390b3b02d650b5982d670b5a05bc3b019f30a5c81981ff40770ad802b3f0b3d82cb80b5ac3a818b00ad8c2cf907e982d6d078d42aa00b5b890acb82b3d1c2c33182b6706ae42d7108543080420ac901ab5066d41fbf07fc4283607fb56a41fab002cf20acdc2ca60b58c2d640b5942d660ea0ac9c2a3a0abf019ad06adc2b3d0b3d02cb60a60678c19f20b5bc2b615b627f2e00b0d020a89c2b6d62d0a8881f6f0a1ac2a2e5f7002cf10acd82ca50b5882d630b5942b260740a8e50dd882810acec2d67064a56d42d690a8b54853b02a20002cef0b5842d630adbc3942aa50b2cc1ea1066c4f982b24002cee0b4fc2d600b5842d62169082cf00b5982cb20adb82d6e07a801f653e5078f82b23074a82aff07ff400b3b42ca10b4f82d3f0b5802d610a8d81c02cef0b5942cb1068cc2d6d0a3d029f35fa3f70a4b42afe5e60a0bc00b3b02b310b3902d3d0b4fc2d606a91670e407c541fec25e0acdc2cee0b2bc2cb00b0ac28670a8f81d7a0a1d02d21064d02b3b07df9407d8c2a300abc82d6d0b3ec02a590410ac943d42b350ace440b2c029ab07fc82c3d0a5f82afa752941b058ca902c10a7dc2a250ad9c28a40a8dc2a38062e829fc0aba428e22c28e4002ce80b1f02ce00b4e42d3a0b4ec2d3c163068b828f60ace42c270b3a82cac0a3bc1ae8061f98ea592906c10aa981ff70a48429f70a3e82ba00a3fc30a3f428feb74ca1b042a6806ba000a3e8297b142a670689800b3902cbc0b4d42d360b4dc2d386a113f0bc07cd81ead0ba5adf258e8107f8c1abc302ce50b29c1f3406afc2c2207dd4b0aba42d640abf42b2d0acc490fdb738042a640a7dc2af00abc429f0062dc28bb0a2f44182b330688c1e764ed0c1ae4062079e568c2b240763b95a666592842c10b3c000b4d018762340b2902b60079cc00b2fc2b240b4c02d320b4cc2ca40a5fc1dae0b2882ca30b0c42972076c840b3b82b21961a40b0400b2f42b220b4b82d300b4c41c743370b2802ca1067f82aff0b28a1da506c10b0b800b2ec2b200b4b02d2d0b4b82d2f13607cb42bfa0ac982cbd0b1fc1f2c0aca81fe207ff41fea065fc1cf7061b82a320acb01eef0a0841fb2a7c963a041fff0aad41fb407ff41f725f2002cb90abf82d2a0b4ac2d2c0b4b44d02cbb0b4c42c7d0adc02d39065d55d02aee0aba81fe907fa01aa0073d41aa407ca81f2b002cb80abf42d290b4a82d2b0b4b04cc2b81a01fb8082b230b1f02d2f0b1a82b300c1a7d0ac9c2d31065d02d32
  | 43 => 0x41c270b1f840b4d17b97bc35f05f25f1062801ea707fd400b4ac2d7c0b5f42d7e0b5fd02050b6802a730a9c82cee0b6841ea50b68c2cef0b6881a710b691a95ba42d600b6942dac0b69c2da65f90b6ac2a3006384293267d0a8c41db00c1c260a9e42c7d5ed23c0a8cc2d335ee73b962a057b97c17bc187e07a941ff3002d7a0b5f4e42e0b3b02da10b3b5d52e46c10aefd7a07c57a400b2ec2d780b5e42d7a0b5edb903fcc102d7c0a9bc2a6e0b5f42d7f0b3ac2ae30a7f1a85afc2cac0b6a02bbd06abc2a360a8b019b70aef82bf10b688aa1a882d630b5942be00b4c02a2f082a640af85bd819e00a1d83002cba0b3f82d770b5e02d790b5e86843f8b0c29fb6a00b5f02d7e0aea81eec0aeac7882ae20adc82da74fb6be0aecc19b50a5982bbc067942bbd0a8d82875fca61090419b84e34e5002cb80b3f02d750b5dc2d7817f2420b3982d7a07ba82a6c3018e5062f82bae063882da55ba002cfb0b5d02d750b5d82d776e02020b3942d79069a42c7c0afb55dddfc2c7b2eb0b2e800b4882cfa0b5cc2d740b5d42d766bf1c2ba20ae8c2ba41050b3902d787f676d0a4c01ca837e062b818aa63e063891b1fb11fc29754380b0b42ce70b2ec2c650065303058a56d02a7846e075ac21d4c2017a4191b9e9c2b6a07cc42b6e075a4be8283e0a0fc00b3fc2cf70b5c02d720b5cc29f36bc10cadef1fc82b7f0ae8420b4842ce10b3882d7547b7f30e976a072941eaf062ac18a763b06ec0be51f02c2a0ae9c2ce47650aef02d33075b429f633b0b0ac2d38766061882d6d0add9f801ef40a2b9fdddd81ea07750b3c91e42cad47a002cfe0b3d82d6f0b5c42d721790c2b7e0ae8020b4802ce00b5d01ee47f276932a07ec018aa062998e9fe11ec2ba60b38cce82d370b5e01db20b5e800b3d42d6e0b5bc2d700b5c45e020adf42ba00b2fc2d7307b8dfc42d7606295fdc2d77769322327002cfc0b3d02d6d0b5b82d6f0b5c1ae41fc506cc42cbe0b58c1a620abd018aa0a9d81d69062a018a41030b09c2b7c0aba02a7d7f07680ada8c982b660800b3ec2b600b3cc2d6c0b5b42d6e0b5bc29ef4a4072851ac1a610adec2b7d0b2f42d713777ef7660628d8dd1942c3e075b42a77468075851a50c9dc01f2c3b97a00a2a9eb4183e0b4b4287c7b446d071a400b3c82d6b0b5b85d5edc20b2f01ee00ade82b7c6367f40b4a9d941f20477376002cad0b3c42d6a0b5b45d02a610b2ec1ebf062cc18ba062dc283a002cac0b3c02d690b5b05cc3c01ec30b2e81ebe0ab0b4897a818b9627082a600b2b418b24f3062d93d58c18c400b3dc2cef0b5a02d690b5a82d6b1720addc2b79068f57fc2b63
  | 44 => 0x106cc02afe07cfc2d3c07ba800b6e42dba0b6ec2dbc06d06579a082dbe0b7802de9068d82ca80a9b41ab30b6c0197a0a9c01a3a0b5c418b30b6982da4002d670b3ec2d3f0b6e02dba0b6ec2a3b7241e206c0640afc453020b4a82dbd07b8428390b5a82d2b0b6f82dae0b5b41feb0b0902830062c82da20a0d0283d07b8840a4ec29a462c0aad42a775429a70a5f42a650a0c8a0b5b82d705bc5b35be2c2da90728c2c315e95bf5ea002db70b6e42dba7231e113e06b0635e20a8d42bf02dc0b6f02d690b4a82dbd0ac882d6c062c42da10a4ec30b0c02ab40b6a06c02a620a9b82d6d0b5bd6c9af8a07af7fb2842416bc0a5a800b6d42db872113c0610a2d828bd0b6ec2b200b69829390b0b800b58c2ba80b3dc2db40b6d5c801a018e00afb420a8e42a730a2cc28bc0a7b42af5002d620b4e82db30b6d02db50b6d82a366ff1bd0677d4a418bf0afb07602d250b6e02d650b4982db90b5a01ffa0b6a82a380b3e1eac5f401d5098106c942dac546320a0418b9301ffc0a7842a3e07ff829610b5a56c82af2062e81fea5e3063956d64ca842c15b60a5d6d8b286c1b63ca1b056d42b2c0b09c00b4f02cf00b6b42dae0b6bc2db00610b6e02be6082aa4382cff0b4802a321cc0b3c4a9c2b7d0b48495bd062b418b05af0a49c29f8070e01c37002d3b0b6b02dae0b6bdbe06d818180b58802dd49410b6d8c0b3f42cfe0b686dd7292c16ad07ef420b5c81e2a0b3f81bbe0a2e400b3b02d30964a43b0428ff0a7d82a67002d360b3a82da70b6a02da90b6a9bcc4b9b4c2db2202d7e182dac0b4e41ca30b4f02cfb0c1ca40b5bc18b30a3f82a660829b70a5e82b230afdc2caf0a4f400b4d42ce90b4b42da60b6a02da96f20a6d4292557b3aa0b6ac29297e70ab9c2926002d340b3a02da50b69c2da80a8a1bc46bd9442a7c182db00b3e42cf70b6a82d370b3e02d3a0b3a42d6d0afc41da207ff428fc0a180283f0a5dc2da20aa8829745a95b30a38d6e16d3fb28c6415b40a5dc2baa0b0aa176d92815b40a6c56d42d7c002d310add82ce50b4a42da20b6902da56ee1ac12939be42a790c2cf40b69c2cf50b5e01ef7071f8293b0b3982ab90a2c41c7f0a7dc1d210a4f61e50ca810b5a42b7e0b5f829f05bd07884293b0a78c1bb50a58828a40a89c2a6010286c0a8cc1cab06fec00b4bc2b740b38c2da00b6842da20b68c6a94301a750a4f42a770b3c82da50b3cc2da60b3902da80b6a42dab5fd0a4d988840a7d42db00aee42cad5770a5b828af06ed028a36a30a9f41fe70a58d7e57e81c610a4e829e206fe82961932a41b04297a0a8942a30931a40b0400b4b02d7d0b5f82d7f0b6811257d02da80b68420b3bc2da207a982da40b3c02ca75e60a4d028200b1b02dac0a8c4193e0a8c81db1063882a34
  | 45 => 0x1181fef08ba050b5802df30b0842da00b5842ceb0b0882da36650b09c1fee0b6bc2df906af42be60b6c42d713263272f336b0a5a02cf50b2a018ee0b3d8297d0aef82cf30b3a82db30b4bc2cef0b6a82cfe063c42d734bd07e813883ec00b5f02be10b5d02ded0b7b82def0b7c07dc2841e450b6b42ced07ae82d37102df207d882cea6640b09818a52fb0b7e028660af942865082bbd0b4b91e82d29075b41e220a9882ce90a5f000a5e42dec0b7b42def7380a0501f650b7dc1df60b48c2bff0b0803a8ffb2ea4c64162606fc0296106fa82cf3078ec00b5e42dea0b7ac2dec0b7b42a6d17107e0764820b7bc2df00acd42bf96610b08c2db41b40b4c02d2f662682dab0b0bc1de90b3942daa13f062f02d340b2a97c051978c00b5e02de90b7a82deb0b7b02a6c07d0754470b4ec2dee0b7c02d3c0b7bc2bf85ba0b3cc2df90790b08d8c82cb80aa882daa0af901de80b390c942da9062ec2ce707ad82d333665ef0b6802da12ea0830b2a42d350b7d02d360b7c86cc9802df10b0bc2c2e1055e2002de80b7a42dea0b7ac1f1016d4b24270b7b42d3b0afdc18a00b2dc1f2b07ca41f2a4ec075c02db46392ea0b7c418e20b7c02db3002d2a0b79c2de80b7a42dea0730b4ac18bf0b69c2c320b7b02cb60b3882d310b4cc2ca70b4d08f82c2d638102df01b10b7bd528c82810b0ad6fe136e8e81002de57300780b3ac2cec0698430b49400b5c82de30b7902de50b7982a6672f1ed07706f2c2b6a0b69c2de80b7a82d360afc82bf40aef82df30730aff42df20affc1a220adf82da40ade9bb41ba90b68c18eb07d9c1a7d069fc80b3ac2dad0b7b870b6dd8d020788028ed070841fe906dc82bf907da05bd1d0a982d65427002d690b7882de30b7947b01d81b8a07ab02ce00abac2da207abc2d340b7a42d3507cdc2bf10afcc1fe60b5e42d2c2e30b7c42d7f075a98c7f72a464107c881fa10afdc2d2d066885b419232a30dba438041e20cba4219054e908281002dbd0b6f82de0071069141902de80b5f42de40b4c02bec0b7b02c2306dacdb48d02d270b4a82d290ad07c802de7002dbc0b6f42dbe0b6fdca079858c1c01a040afd430b7842de30afbc2d2f0b7882bf00ac9c2beb0aaa429600b79418b60afe019fb0aea02c350b791b982da70b0842da9068e82c225a40b0902d74069a42cba082a7506afc1a65069981a68069cc1fe20ac801b7a0b4f81a7546d06b801f61069e41b32069e800b6ec2dbe1e50c1b3506ccc2d2e0afa81b3107f841f600abfc18ab0b4f400b6e82dbb0b6f02dbd1e416106e06608197a0ed07fb02b730b6fc2de10b4b42de00b2dc2b250afa4cdc2ba60acbc2ce13320b78c2de20b6942bff0b69c1a380b0802d7262a0b2e18a41fab06cd0d8c1fe0
  | 46 => 0x42ab306face07ea400b8b02e2f0e006f9c2d7d063fc1e200b0c8192c002db22350728018ff52a430a041d66075894a8c428107dbee8f246c1002e2a0bb0b8842c770b5e81e77077d81d660aab54c000b6d42e260b8a02e290aaa48c06b42e82c970b4ec44ad07df82d260b5dc2e2b0b6e02d230b6ec2de0062f81ef30b79c2beb07acc2de90b6a41ca90b6ac1fb8081dfa0b3bc1cf9075901d37002db40afe42dac0b8942e260b89c2e2822f0b90b1075b01e70078e01ceb076901dec0a6d40372e5810b0dc2db60b5dc2d210b0e02db90a5d81ca20acec297f0649c1cb2002daa0b88c2e250b899dbc8b42dc2bc1adb502da50aeb42b7f0a0901f7b0b48c2d214aa0b1c02d750b8a02d7607de02c320a09c1ef33620b4ac28230b6e42d6d07998ce48181f66070a02c3a6419bc0b2902974079941e73073a42aa907088029908813f8fdc310904287906efc2dfeba4c31b042d3e52a410a041ce8002dad0b7f82e200b8842aa176a2280b20aa0b6801f760b3f02078a02e230b6c02db30b6d01dfb0b1a82c243340b7ec18f05280a4f01e3107c0b39c00b7f42dfe0b8802a41ff207dd42d7f0b2fc1e7633c0b2e400b6ac2da30b7f02dfd0b7f82dff7682261a30b00a806450d242afd07bec2ba30b8842dae0b5bc2db10b0ac2c2d06bbc032ea14107ff01ee80c2c31060f018b30b7d41f6b07ba41e7d07cf01ff00a6ac1e79079f81e29077c02c720acf090afe01eee074e818e40b3901929628181f61073f420addc2e250b48c1df5002da90b7e82dfc0b7f42a7d0b7fc2d3f0a1b818ec07f9d88188400b6a02da00b7e42dfa0b7ec2dfc0a9f1d9488c2b429418510a0b1c881c6e063c42daa0b7f82dab0b5b02def0b6b82c280b0a81c320a1f42dbc0b1941df60b0bc18b1063d4cbc2df607da41e7b07cec9523079dc1e7c078b070b3882d3a078f05063ac20a4dd7fc1ff307cf54881f3f0b7c81d38073ec1dd8802bff0b1c818f90b7a82de3002da70b5fc2df80b7e82dfb2220a4060409071b42cb20b6a82d6b0b6b42c270a9f81f6807ce40298c4c107be98991dc2de7063902ca432a910a041f3c002df50b7d82df70b7e02a4285d3419a4074c41c640dcba68042df90b59c2c230b0942cf20b4bc2c2a062b01f3507bdc1e2f07be02dfe3240b6f81efa07be400b7d829db2c40a3f82dbb0b5982c224b807cd76eba52c126066c002df10b7c82df30b7d1cf42d620b58c2df60b5901f6c0a5ac1fe64fb077b82dee002df10b7cc29182020b58c2bff0b08436f90b0981f3107af93d0297f002d7e0af8c2def0b7c02df10b7c87e428c72e9182d610b7d02d626660b0a02dfa0a1a02cea0a19c297e0b2a42a640a5a4293f0ac9829610b58c18f2070ac1c7a071e400b5f42dee0b7bc2df00b7c42a7173a1f81750a207a
  | 47 => 0x480b2f6e8b246c12400b7c42e620b98c2e640b995eb89b07a43d83b82a81e8286307ee82d620b58090b6cc2e670b6d42bad0b1c428660a1882dfa0b7e02e2c064f02da80b69c183a22c0b88c2e2207cbc1e600b6b018fa064f8de05101e360adc419fb07e901fa30c29f207d95dac2ba3081fa607d9c1ac1f68067c41f66002df00b7a02e610b9882e640ab91eb49ac3b42a41c9be01cb60b7cc2db40b99c2df607eec2e320b2e99902c620b2e42e310a0c42839577064cc283b0768199c1fa76680758c00b9802e637ac0b3f02be70b6cc2e66070ec1fa30b2e41ff50b8c400b98829c2cff0b1c02d220b1d42cfb002ded0b0c82de50b8f82e600b9842ae17aa2680f20ea0a6076076941e71074901cbd0b7802be80b7d81f3d0b98c2c710b6c42e6407ecc2c720b1b41ee607a802aef0a9dc29b4064e9d901fb80b8bc1b82b7f064e01f64782cb707eb8edc2cfe0a0b952884281064bee8b0c6c166284dba2a0400b8e83b82e65282002de80b8e42e3b0b8f1e9498c3b43941c42d270af801f2307ec42d390b4dc2e3e0b6b02df10b7bc678286c0b7f028b1078d81c720b7e94990c2810b8d42df807c942da206fbc18f036e302b7fedba649042d731e306ed82cb8325fec9409059ac8c41d3b07acae8f106c10b3d8d074ac00b78c2e340b8d82e370aadde808f86ec3a03801942a82e2e441df607ccc2dec0b6942e390b19c2de60b69c2d310b1a02de9642dee0c2db40b7d42bf90b6dc1cb736c0b6e4db41fe63b10b4942d270b7d82078a01d2e074b43e82da80b4d400b7882dba0b8cc2e350b8d88f46e839c2fc1e66072c81daf402e380b1982da607ea02c67074bcce01d30326073b02b6a0b7ec2da7002db90b8c82e330b8d42ab523c0e60be07a0b5b41ca70aed41a3a0b1942c6607ce818ea3bc079bc2cf4581c311af07ab81c290b5b829a407a84292a0a5f400b7802c250b6e02e310b8c82e330b8d02ab477d23b1b80e50bd079077e02e2563d0c2d310b6882da30b8d82c640b78c2da407e982d2e0b1942de60b1802c620b6982dbf0ada01db107ef02ceb07bfc29ab07eb029a20a6842c670a9a829a70adc82d3907a842072ec29ac064d02ca10b0b81d64072f01ce307eb41ce2074c41fe30b6d82db40b7c82df107ffc2d6d07a8800b6fc2e300b8c82e3377c23a0bc07be82e35078b428a80b7cc2e2d073ec2df107eb02df007bf42d7a0b5b02d6d0b2c4f0b5b81bee073e514800b6f82db60b8bc2e310b8c82ab277b2390e30bb0600aeac29bf0b88d2d82c7c28283007e9c2d2f0b4b42e340b6882d370adc01ce10a0bc2de5241e725028620b7c828a7078b02c7b07dc82df00054202042e2b064802dee07bec296c0b5e01be5070cc2d6b0b2bc0298c8010b5ac1bac0c2075d01e78079801cb3073d81e6f30f
  | 48 => 0x400b8902e750b9d82e770b9e09fc4a44842f42b4a242065b41eb2102de70b7a02ca40b2b82d2e0b8d41ca006dbc287b142c2c072c48ac1ce40a79c29e50b4bc19750b7bc9a800b88c2c680b9d02e760b9dc2af77e027e1281200bc0ac2480b5f02e790b79c2d710b28c2ca50b2b4297b0b4b42e340a1882e3e0b0bc287a0b0ac2e7f070e82caa0a5f83072c81ff8101e3b072cc1c790738c2be207fe49d11a81ee507fec2e710b1c42071cc2ba9064b01c74002e220b19c2e730b9d42e760abd89f449c3fc2ec2ac81c2e7e0b9e02de60b9a42ca20b2b0297a0b4b02e330a5f420b2fc28eb0b0b828790b0a830a3d81c39072c81c78073881ff707fe01fa30b7d42db02720b6c41ffe073841d3e274002e210b1982e720b9cc2e740b9d5ef89f04983f82e82a828c7181eaf0b5a42de40b9dc2ca50b7942e680b5bc2ca60b2842ca30b2ac2d6d0b8c828780b5982ca80ab9c2d7f0a88829a10b5cc2bb3074b41ea6073a5dd41eee0b1bc1e760b8a02dad1380b9bcea028ea0b4cda9c5075dc00b8802c650b9c42e730b9d1ef49ec4943f42e42a46142e390b1ac2de30b9d82ca40b7902e670b2942ca00b2881c360b2a829780b4a82e310b7942b260a1dc2c28071b82ba80a6802ca70b6b83c429bc00a9722042e6d0a3a1ca50c6816a40728c1d7407bae58f106c10b4bc00b7f02e6d0b9b82e6f0b9c1ee49dc4843e42941f820b8b82c320b6fc2e720b2802de00b5a82ca10b2982d680a5d02e300b7c0e942db3072fc19793a60b9e0fa82d3e0b5d02bae0b5802bb707fa82e2f072882c6a0768c4cc1cbe3f60b5b81cbd6bc0b5e81cbc078f82e35002dfb0b7cc2e6c0b9b42e6e0b9bc2aef7b82761f31200f80a407d0a1b41fe40b5b0b2020b6f82e710b7f82dbf0b5a41d680b885b8c2ca50a1b0be1c8c2c67079ac1a3d0b5a02e31064881c260b5d02e360790b8b01d694333a80b5b42e285a26bb07ec82e7707ebc2e2d06cf8fa41b3a0b8bc2d3d07ff8fd45f41d7f0b6b4d9068cecced000b7c82e6b0b9b02e6d0b9b82aee7b72751f20ff0f70b30a307c0710b6d41fe30b5ac2d692870b6f42e700b7f42dbe07f802e200b1e82ca407ce02e23064882d70079a82d67632931b042e2f070902d720b8d0192206ffff7250641079f1ae01faf070942d720b9d15b5dc8032e98c107eac2da4070802ce90aebc2da9081c23741c260709429a6070a01c27064a01c290b7c01c2b0b78800b99c2e680b9a42e6a7b30b6a02e6c06dbc1c2000a43200428790a2f81be57000b7d02e650b9982e670b9a02ae87b126f0f90f10ad07d07607ef440b6dc2e6a0b7dc2db80b7e82c746bc0b1f82d6a079901bff0b0d02cec6b407eac2dab0b6a88bc2dad0b89819375690b8959addb82daf07ea02ba80b49550a986c1
  | 49 => 0x1002e260b9dc2e780b9e42e7a0abe9f8ca847f84ac48c2fc2bcc2c40c2de90b9f02dea0b9f42be20b2982ca80b2c0032a58010a5f42d2f0b8d81e740b5902e3f0ba842c310a1f02c2d260070f02cac07fe89b89b09ac1961071f02aea0b4c01ff577c07fc19bc29e60aee81f7c0a7d81ff23ef0aedc1ff3
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 50 500 50 0 start).last = true :=
  by decide +kernel

end CC8

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 assumption11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 50 500 50 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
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


-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, false), (3038, false)],
   [(1385, false)],
   [(1930, true)]]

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

def blocks : Nat → Nat
  | 0 => 0x429c7082d02c02a85dc5c450a20730a6123004c04a04c45ec4d04ac48c3e450ee1700f10c5d83d9c0f787b954a04012e12617913212913812b864b93b0500fc004b04905dc4c049c4d850f91210fb1220fe120004ac48c4b04b44b85d84c3b7ee5a8107116b0e10a00ed6548043904a04903a0407a98653190597724e81303e41f03ec2a83f43e819401260fe12717112a1720e40765318045944804bc026195c10e5005321106614c86410dc85380614b2c6c1081fc1ec59828000ff0f716a0a20fa0e8285943f00254c8c1b953219064cb2c6c1a8cb95a0593724e8174a852a043b590a0113d98642190401619543219042ec37255201951cb0b0400f20ea0f30f413d0f60f70076526043b03ec3f661950e41402841b8488188f162073ba652190438829035d94a01ed7f96b043b5d4a01142a84b02b41d00150c80107f941cb0b0444437250e01003a03803a84cc1c438cf072b943219044e1d7725281943cb1b0403250d41070931cb0b0400e20ba0e30e412d0e60e7123702f43b03ba61950a411210f3a65b93b041aae4c8424138f0054212051b9421090650f2c2c14037250a01edcfb9b0400b90b10ba0bb0bc1240bd1250be0f4681d01d42d00261d8c10e20b700976370403e58d41075973210907e4c842410770a873280418cc865932b043c81d94860107d986530905a07e0a00a2143fe196e52c1215430a07ee50c241002b418c01d951010764218050854c2c1002a02802a42a83cc2b0c85502c10e9b53210904021d94010a00af0bab87540906619502412910e4073543210906192d4ec10e7002801e028428828c3ac2903b02942ec029d948165a6c1d8842010790a80aa07d6cb0b0743729d601007654204b7c02a1d4810ea2c2b8cedcfb8b041ac1b4f0ce602e9b325410a04007807007c0730a2865943b04193ee50c64106b054310804007406c0750760770780790076546042b8e241b81f41fc1c82952a65b94b05500a86520661950641f986549041d50420173ee5042417a18a506c1001ac18c1b01b41b82d82dc1c02b01d950a010a7654804321952010a40a3a7cb96a0432e592010cb963804180f064f9632190401d94d010a30dca878043729d201076320807e54c864100ca8630402a1d0810cb95380530a2432510b041ffee544241987f54b0618a546c11890173d968289b0a3f965319041c51060f98653906196e4ec1edcf98b07ee4c86410dc86480437218a01864932b0618a4c6c1076420807ee4c4241425310a04028000007c1074874953b06590c864100987650401d0c901864953b041a42a190a0106a00000003c1000002f04000017c1000006f041a4000027c106900000cf07b73eeac1fedca6907fb729e41fedca890402e1d94100ba8700402ea1c8100fba8504329d96010ca87380432a1d2010ca87580402ea19c1fb8754906e1fd0ec1b87f53b06e1fe5ac1fba764907ee1d0a41b87f54b07ee1d4a414403ee588100f965507ee994e41fba65490403ee55c10765328041d950e01f53210907ed4c8641f543219041d084201076432807e5908641a64b53b0432990a0100000023c100000bf04329952010ca652807e5950e41f965219041d50ca01075210807d0c84241
  | 1 => 0x41f160637c6a0af0184026126b2b41ae1a51a6605b84b0aed9321cb0b05a86dc32a05aedcfb3b057008f4ac0ac4620484010c84410a6659431a040190c88100b9435043e88c0c124008e098caac990ab0025949411fb86cb94a061932c6c10f907b875942b0470f50096321058ca506c12291ee875b93b04c990428107532080402a12a206886cb43a042bc03ee4d41219650ca811a71be526431a04a908590c281fb32109042a18860186cb32a04022d225278279b432109047ec9f80250c8c1652931b061da50ec11fe076310804022722822922a27222b27322c0cb9628043c07842a889499819c7942903a07d01a82ac8907d81ac3c81b088190b2c6c1642931b049ac025908410b400b875506e1d0864100c9641041b0286595086410a8542805185dc64a069f7192810eda758041f89b01d508201854b93b065950c6410c7b41d0c4201201ac9007d87b87e07e49844f5906400ed854043b550a0154dc93a0553718e81130632cb1b05098c42810a9863cb1b0401ee1e61ef1f01f12391f21f30da74280429d0ca010a87428043b2e5a011335c03b72dc10aafedb939069f6e5a8100a76540429d50a01875b94b07ee50864112a0a70fe0ed7428043ddd3724e810a40e6007806e078478878c8ac7908b0794010c84c11ff0a917a128987b96b046f41fc5f5c0a01ac0da8648042a43721d6010a91acedaf98b041a41b1c0a865280510a11ffb875429040150c9014fe5950a4106b654cb3b042efb73e5ac1874b93b0468c3ec1e3b7ee62810ed7548043b61920175dc93a061b724e810a7532805d2a18e81a7dc65a043b69d201006886b47d47da594842411659632109041861b2e4e810e9654932b041a41d5086010a752180470068c5ec6987b87bc6a3e61d8e4106d16113e17d13f06416e0a76328045fc2a19520113a0064321047b848c7c1d6a19281005f45d45f85fc6807a06847a468851381c5f04dc4f04f5f161205ec2a190e010c5d85b05a848c19c6d078c01d0c8011e00e90f4005e85c85ec5f05f47947985fc7965321904014c84c11331341730750a76538045d81d84c44d84dc1dd90780a86538041f8518c07a244f42902f4b005d45b45d85dc5e07805e45e9f130131505d3fb721a411330600615ae1cc864112386cb95a061972c6c1865cb3b061972d2c10765108046b86bc3901c8916716c007432604313407b0b40dc95380401b6632951b0590a546c10a86328046b61b2d4e810e2006c61932cec186cb54a046aad50c8641005884e858c5905946b459859c390b0fd13d0ab16c16e0fc00765220458002e5d9411720e40720ff0e67aa32e5a81875932b045e1a0ee0630e50e807f07b12e0a012d54297b7ee5e815c3b5d960151db7252810ea07b075054210804682e1908641060062004e04c04e44e84ec68c4f01a02821f2e5a810f21360b9132161987f96b043c04903d83721d2011250dc873804372196010dc86380448e618c86410601720e8
  | 2 => 0x12b41b700a8656043b8d2ccd49a87246bcb8878cb94790318ce87a079c52e33342e6b865309049a002f22ea2f32f42f533d2391e92aa14ab4ab01e4bc44d47a8ac81e87a170076324047d8abc7ac02f02e82f133b2f41e32eb2fa3301e41e52bf2e3549cc02ef2f02f12f233a14cc0a98a9c994021951012a91702ed0c9b4aa001d909012bb2702ad1e31be00bb0b90cdc184021d91c12e62b368cbccc402ea2e22ec3361340792e500f9865048a4adc6dc02e82e02e92ea2eb3332ec2ed27f0e31b22a30772e32f22e74c2b8d2c32e4ca010bf00b943404598a9ca803729ca0126900a8722049aa1e50ca811a60cad06c4986e195064126c06d32222923c26a26527627700b84ae4b8cb90cb0cb4abc5b8af04909cde0c8652807ae7d0ec13c2d8cc8cc402be2b62e00b408ae4ab1334c9002bd2b52be2bf2e02e11222ae1ab1a00b3876932b04adcb988aee1950e4122d0054322048a87b7fae50e412f9d7eb96a047b47c4aac8ec8ae6190c24122b1fc2fd1fe17d00ad8ab8adcae0ae4c84ae8024c85411ba26c17f2b01fe385d8600754240421f10f90f10741ee2a31f61fb1ab17817b1791be17a1bd2fa1bb00accaacad4ad8a84ab83dbe6190e413d4feb93190402b02a82b12b22b32fb2b42b50093211049ac9a85bc3c8ae802590c412ad185f0b27cfeb921907e61d9241a75b92b0429d90e0122e26400aa4a84aa8bd0a908cd71a51a700aa0a80aa4aa8bccab0bd0ab46e1838a8cac8a9c9dc99c5f21dae4ec126a2432e50e01088908e08dc9cc9d0b985d49dc8805d88a499c8ec8b88e802a527d2a72a82f02f11730ec0e8dceb98a07fae50641feb94090594a506c1321940b04bc8027f2772a12ea2a32eb7caa47c61dae52c116c2e426cf943219045a2597e52c1009ec9cc9f09f49f8b989fc7885c86ad200fedc3049d478ca902f44ef73ee628113d16826a16713e1ae1691f722a1eb0ea1401d94d810065427048e0680217e1b11b42bd13d009d89b89dcb846b89c4880ad87f87c06b47e48ac027526d2762e02790065321049bc9f8ad2619486412602e51b5009c89a89d09d4af4af89dc025951411230fe270544b48b41b04ec2d02d88c04cc2e03f02a1946010f8306dc2f83b61960186dc94a0467019a1d650ec10075324056085c42f849535468c02b62b7443724ca01123
  | 3 => 0x41d001d8c881101d0ed01d433ab471010c50c90cd1ed0d11f10d42b501381240ee07a37e1e116312506f2e70f4381c846d806b07312d074c96540904fb51bc01d8c9813a83b1010b50951e10c51e50c803f2e54170497f2e50a4100a8761050d7f25952410e0a7dc96a041aceac01d88481446a0369c8601164a7b932a051e32e7d0ec10108cfed0910950991b909d1bd0a03dc01d9448112a0cba8780403fb7141feb8769050a50a8db42a1d46010bc06800eba85050bc6b84c2ea190a416d60bb006421207fb2e52410af0eda87804036a1d010da8728046f3b7f2ea8100edba6043861ee58a8187b632a042e02e83b32e7f92c1fcb940905886502c10bb12efe43219051842e32d0c8641db6e43b045b50b6996d0ec10db651807f2d94e410da6528076bb2da8100f9cefcfa0fa4fa8fad0ccfb03b6a1b712c100da86304fc428cffedc409042c83861b72d281a86b94b043d6e53102c100cb941042e81fffb7252411b7a8dc96a04dfe59710ec1962c41b04ff03ae58a01532940b07fae5524187b953a0403b73af3b83b93ba4223bb4233330ed0753b23e10b70780673f836e32d34fdc02594cc10ad2af006543604e8802d94cc10b900cb935043e0e94032d4c413353293a6fedc53904e9c2b150a4c6c13a32a2fcb9539042ac2b96864dc3b0550b0c6c1fedc3190403ab3a33ac3ad3ae3f63af3f73b02332340e1069987521904ed8da172ba3f032d24fb8ad89a0aedcf54b049ec372d5201a86b54b04032e54c100cb65104b0c025944c1181e0bc803a337b3ee3a747150c86412ae37d363b87c54b049cc9c7f2e54641701f0037f3773ea3a3432951b061ee50e81378cb9f54b04d941e01ec037c37d37e3e637f3a086dc54a07fb71464100c651304032544c1432c51b041aa1b710e812e322e06a22c00dd0db0efcde0dbcdf8dc49a09dc1e403be37733927fcb951090499003713693723733743bc375008654504e36b37a2b03212e200b864305123600cb94505200cb641072e50864100c6541061da50ac1865942b07fb7152412eb0a7652805d3253a710bf32e5042412d62ee06250c9c1908d83b618e0100d90cf0d94d9cebcda0ec0da4b80372e5a01009654304cf4db0db6e1f716c12b300b8653072e19524100dcb8604032e50c132e29c67f2e50641fcb654907f2e55241865941b054ca506c1a7dcb6a069ee54e8128369cca0100cd4cd8cdcdfcce0ce52360fedc41906ea19524100c9413054cb106c1865c41b061b714e81327651a047989ec3d21ee58e8100cacc8ccb4cbcc98cd4ad48f09f4be32e194e41cb9431907f2e50e41b94c43b04acf2e4c4241edfcb8a07fb710e412f7865dc4b043b618a0100c84be4c88db0c9442fc32b273067b865409049e8d80bb4aa85cb94309049b89c89bc02fe2f62ff36932233f27427d2f93283642fb1f29532109072e4c864133c2ee289c402fb2f32fc2fd2fe3662ff320fedcb0907fb72d241fedcb9907fb72ce41fedcb1907fb72d6412f02ff2b01a12f4
  | 4 => 0x12ac2fa33206e75a862a055f4052a52c52d57552e57652f2ad86db94a048bc8fd4cd4d459c5cc1b46ec5a06f42b8ed110a23b1b87dc6b041c4806bed8f96b0403b6e10100f964504cf8aa4fe55ac056f52857052900fecb1047fc422952f0ecb858045845b029ceb4a0653aa85b943a041a8052152252356b52456c52514352c1b31e4cba8649045843c04a849c5884e87b47f01807bc58cec87cd4fc6b91b47a05a004fe52052156956a0a300b96440488c3f2e5a011f813a0b10dcb858045946fde2ac3620ea86580402a195013a413b009643304ad8ae8b9babf2e28137f44ad1912a1ac5c7950fc43219047eb9fc4b0402a1d4010a80fea758061db712c1a7eb96a049a004f04e84f24f453c875b43b072e61da412b32b8560432c10b049b4c00b94130469cab94dc1b04ad02cce93fb6d064186db43a0404e84e04ea53353412c1e21ac1743700096535044a4e801e0ab81ec68802e5054127a40ac18ca442c12ae00c910306193706c1fedc1090404e14b952d965c41b046c01c49801d14c8a9404e152a0aa0f03380ff3780fc16b012f92d93854a53894a938c7d0790542787b964a045ec49c1c81d402590dc142633542842a0f632327e06208ab14886f88fc04bb4bd4bf12e4e507b3af7c04ba4bc4bd5254be5264bf1781244e44e6401903e5223d34d941a04b4d89964842814ff0a8532805523c26b59700cb913057b92c91b06192e46c185dc43a04c9d906810ed85280508214ae46c187dc43a054881921d6e4ac1012b92c12c53e52c92cc1b848c1bc0372cd012301e316b0eb0f74b74b900cb323040219518113d0ea874b32b06a16e52c113d2f04eefedc64904900dc63404dec0318c4c14ec0a8631807250c8641228237edcf94b07fb72464112e432c91b0404a24ecb93c31b0402ea14810bd2601a726e4f0c2c127400da862051258864c2c10852108048b616e50a81942c31b04047746f4794e24e316f2371ad00cb933045c05ee1d24cac1fedc939045c52e42bc4a42a1942012ba1530e8965c30b040324c4c187dc96a0499c44e2235011bd19d1c83888f954e187db96a04cc43b61d601011b11911bd2dd1c1b0b617f12a687f4accc948f9686dcb3a0423ee1b017b1701e5011a91891b12d51ba50c842410087627072cc8424146247187b432a061b6cca8100cb431045861b710a81087992a4cdc2d8e94343514ee804644ae1ffb70c241fedc329050870c2c1b94c32b0596508681010f10d10fd29c7dae5370ec127efc32109043b6e6201edbfc3b04043742f4394a24a322f18894728eeb10c842414a90e2edcf43b041c87bcc87102c1010cd0ad0d10d51f90dd1fd0e0018c84c106d43e12f07112c0f622a
  | 5 => 0x15ef63a5f45f6157f0a4fc017a57a97ad7b18d17b58d57b91847a87c47ccd0da8748046817c97d1398af58e57e9390987b654a047f83528247534edaf96b054c405e56305e95ea233fecb939057b97c3f2cc86411fc5f5a65b32b0436995201017918b17947a8343b87b932a050ec1bc1c005b65e16295e25e352b2e31e81e70da8738057a1952e4ec13e49872109046d8ac036a15201433a8cb65a069ed8ca81cb6f93b0406216224f3c9421090724c8424143042f016ad6d16d57fc78c6a49e09de1e5086813773743321f400542130588d5a078869405b05b35fb5b45fc5b52b60695bc26e1fa00d87650436194e013600d86528040361950100db873050cc3942983614ca01101c87a4a98a8c9bc8f4de0dc46f43618ca01a86b43b0405a70615aa5f25ab5f342f2bd1f10eb4419d910192e1f2dac168194032d91c1016915f169d7bd6a17c16a4a80372e1a010a92611ed32657e5ae2350a32b60f90ab344c510eb42152e4ac146946a0a7642804a0764318057980250c4c13232cc932dbe52c12b60dcb6580499cf8ce8cbce9d6e4ec15ee366652b91b050ca442c1fcb910904057857057b57c5e457d2361e25735a25a30da865804494b988a51acef42fff2d90e41fcb931907f2e4864123e36b37a5e62ea015cd5ad6f95dd6fcfacbd84ad5b95f42a1486015b80fa466277fcb93090558d0864c2c14e7015bd59c95715725ba5735bb5743c5c08b46e42a55e85d88888cca8831b126b06416423426816517f1672ef33636733d3ef1680eda72804dd13d0ccd780bbd7845a85ac056d5705b85715b95725f2e1d8e412093429bf2594e411af5755763cdedbfc9b0483ea6ce916c0dc05f44d4f5bc0075326040568000003f055a55a96c95ad6cd5b09f543c9b55c55c82aee1f252c1432e1d8a41b87c96b043a46886bb2e190e4100c964304ae4036a61010f62740683a83ec5a70ba139323c96521904fa01e86905cc2f59edafc9b07258842415b0c963219041a0bc8ea75b43b052a8d88780dd81a36e7f12c106beafdb8a041a0053953b5a453d53efcb8769072e1d924156366ea1906411610a413e4a4171b87c43b048c8053452c53553653757f5385a053913523a454f95807c85c9a17e12956600cba8504a26612b12417422c13a1f81631291b417532b1ea0dc96280437258e012f83b10076320053c44a51f841791241731771611380da8758044e55bcbd09b5684588abc5921ed94a81166165167014b54954bd4c15e42c84b87ac5dd4a03884d0dd138b6bb2e281
  | 6 => 0x45f12e5a885901fcf37221398dec02e4c541220370450ed3c08896e0ae08999cd4b88a51ccca92c91f190a442c14a500b9103046c218f6c6c11b1fedb10906e4f706c1238019c5ae9aed9d0ffc4c1afd39d198c812ed94f710ac87b8ac4188ccc1986e090a875380538564c5005432304066c66e6b76706b86714f13e66bc4e43fc12d2fd6761756664b817442c0c6d47f47adf1b6506f01c06ecb3218ee46c135490066e6b60ed8748047f52d9299995ae9ab91c51ad1b0066b6b36b432643f2f90f44944f00199d9a5ac99ad9b0a8caa8ee52cc587fb7242411e51b1b93c91b046be1dae4ac13be42c1b40681b30a852080549d8c68185dc63a058c7242c1632c91b0549cc428112f873b91b056ac06a80fd6ac089fc9e0313601a993812f98d5ab0063c6a563e6a663f1b927c5e01a46aa66534bf86a929a1f719681401846a03b61ce011a16a92bc1b83bc1a51b6018e5a8d3883e1a9c9e928c6d837194e012406356386a06396a163a2f334ed5a950b0f95066022a0702fa44e9d20e218443b0ba7401d4c8816a55a262e0692b84b93b8a8dcb6a042d8063263363467d63667e637083ccec99c8eb0bdc5b11bd65c2e85f06c49d48ad2dd2c98b05b99018cd9f18d59f58d900f26a16a23f947d62b4a44b64a6274106c0063062863163263467c635c965439059f90dd29cd62a36747b391d4fdc34a24a446a652c91b0489c6b406786316796324a30e0638348a59cbf24c864142e654c93b050baa3719681018a58858a98b19d18b59d58b8036a194100da8670599cedce843a0b94e9d9dd1fcff92b0ae188802e1d8c16316325b61602eb33ecb7f96b04ddd7fd2591ac372dd6010b1282bc661d52e4ec1582a1d52014243ea667475a74b92b069f6196814760188588d8919c0662a875b64b0460a875280508dd4ae46c10a416613817b47c1f5017ed7f97fd99d8801fcfa4ae4dd5898284180bd028d9b0150c8201136a75b94b051e4ffcb8c05f05fb6635fc6645fd2200ea2222217110da871804ad47dc0372e90122143a62113a06400ba8650402ea15c15b343127887b942a04b2598cfa8a26a52538d941fc369d4a010da6538040369950107d075478874b92b04ee58d0fc436950a01a54b93b058f81d179cdc41d61ed90e8106f0720700178d8d97bd1d18f4e812b8eccbc005ea5ee636
  | 7 => 0x177e1247a1177128b632109041c88dd5f46d44a14e45ec7810b419938e1770ca810740eb5a23735e901cbdcc1cc9de9ccddedcd1ad42803884b8884c4bf42b0761a043512a3c1bd04a90a20ba3ed2352692781be3244cc9c024c84c106c286ec80d5e1d52e4ac112912a01cb1c91cb9cbdcc1cc54bd7cd298fa9dcc49d4d15e17dc4a04cd5c8372dd2015310caa8c90029d91015aa53f2665771b25600c072d72e061273742b91b054b54f94f55d4077256972176e0d86438048800725727728770723401e0f8c3ccda06c06a0d9ddad2a4fa4894072472572672776f72877072900edc8704addaa41d02d84881d47d43b21d6010694b2173428009765004ad01865d4c86415ea47a0732260dcb848061f72da810a92382671ad85b932a05b14ab8284d846cc032591411e0c965429042846c8bc1af15ed7888942808a4622ba7edb6a041ddd801e89dc8987e806f96fb7646fd7656fe0b4278fedc92904a94ce81ad1c92a0988032e48c13bb287dc585b642a06d93246c1b64c93b04989ce99889d11e09949c806f573e6f85ba272d90864129ce616d90e8153d6eb342a10ca0100a87440406f073973a53816d547632a054e43b6152010ae0ac01badbb5bbdbc13ba10ee46c14645b14f2676642c91b0610ae46c172f0ed8428054ce13718e8187dc64a042993ed09d8c68101b8daedb91b95cb9cbdba14f19a41d958c7a616d8ca8162f12f0076532058b3b73e4ec1965c93b056a9495394ea4ae04a41e8eeed8f242c1321c90b049c485d8c28187dc32a04901ae9ac9af1af5c95af9c99afd1a84ad1f0aecf81b98de07801940372e0811a72643be0f60e22663fe5341ae0dadda0621b43b563f4f21651694bf4b64f35a00a76218048f806af6b86b96ba7226bb7236bca8db96a04bc96d05bd1993bcef1b876e4c86415b13735302602622f864be429db115e03ad4c801d4848127f0a8721804fc5c909e42ec06b26b36b46b56fd6b66fe6b70ba87580402a1d5010ea875804685b80ac4021d90c10bb514dd7f95c2a3b6da81a8eb96a06a1b70ec100fedb40403b6e1811f246b2343ae47fae4c2410087633048ed1b48d09b99a08e15b8294842012e96d90a81b64dc3b041d90c2016e9009430307f10c82411a11ad01a81a89a8dbadbb14943aa1920167d46142f3303a40065437051906993e471ab23222f965c32b044cf25908641edc3219049c158a1db70ec11a42614fa1a8eb9fc3b046a4067053b6764f50ae4fb9642109053cc067666e6786796e167a6e267b13742643846d334
  | 8 => 0x41867060812818e4de4186d01fcc186632756353932601fedff0186506199ffdda03aa1ce014ed16d33ab65dc4b0539807f87f97fa06189fec18637fc2ea6b70ea8728043b61ca011f916a119f61ed94e817624e8327541a04cd044e101fcdfd0183d7f6060f9fdc18320075320050d47d5cfd3ba1d7712c106184becdb4bf11d007ef7f07f17f27f3060edfd1e99dd13d4fc42a83c44e9fec7b92b46f50381b9dc90eaea194e4143125e2a4c9653190452a46230b21650c5846951882d61d770ec10790a407a01fb1fb81837265970c6c140f07801fb5d2194a816ba060b72550864101fa1fa6e5770ec1feb9539050e50aa58b0c6c101f89f8df91f94182d7e6060b9f9c1d94c201060841ac18223e312c007652405399d8d1f86b9f42343254c864106efedb9590451365f40a31761336cbfc53219050e92c509d9468172a06a06284b962a0518c501ec9ef1ef418257be2fe00b8745042f8491af5ec88438b84321904cd5ff043fe12d962c51b043aa10e0143e7807b606081ee418217bafeb951907ae7d52c14304374a772101ec9ecded1ed5ff5ed9ff9edc88c0325954100cb962072594c2417ab7b97bb086432804032e55c16a97f27bfc9643190659314ec1cb53219044bd6d00314c0c1fc5310905fc03a990a01367eb6fc5b076e7f16c1eb9fc5b043ad90a010f812006906a01e89e8de91fb5e99fb9e9c2accbfb7259641fedc95905f85cddc94bfc2a8cac8f4fec5fcba95a0f31f80a762532c91b072dbe56c1b65c91b07b73e56c14784706ea87dc53a044cc6b59b5f81a9c2d150b246c10b4a8dc54a0613714e810a901de1deddf06c612d94e810a82429ca01f84b652a042108420120077377677700954350612e54e8177c662a8b954a042a1d0e0107f437652a0407b77707b87715f413959de1ae869aa2d9528112f5a10a842080509d4c681427310a06594c424101d99d9dda1da5da9ec9dad346c1b77707726eb42426c23416516f105f089ee19486417b55e65b13a80dc654804b8c4dc076373b7647657667ae7677af7685bb46973e76d76f66142131dd58fda94ec4bb9ac8bf4bc1790688e982b83a9952010e600db9330439cca3b67f0ec1965dc3b076e7f0ec1a8ed96a043aa1d2010fea878045d7abf6da81b65dc3b0407387397a373c7a473d6bd6365e17621376345202727254ed5b15b90a51260a617a3661a56a5b65c93b07adbe4ec10eb654804073573673777f7387a07394e407b1a543a19cfdd802fcf94fc88e85a93f08898c96f53a448569c4f58c0285a889b82896b45d8d88685a8403258d41083e4dd8dd4fdc4ecedde90bac073477d
  | 9 => 0x61e550e810db94380418f15320018ac062c018b1337062d818b84e5062f836990a01063cc0062a818ab062b418f5062b818af2fb5b0165077062d95a06b1591cbc18a80740dbc550766341bb061b9406d58021d8dc157376212836d4a20018a9062a818ab063cc18ac3ec0f056632672d06298c6ef569062898c80195080121de47061d1bd018e73418a30e9061a54ca442c1063ac35a26f6062261125b91c90b0440c00629d588cb049d90ae46c10dcb648040061e418a30629018ec062950b1698f950b90b418e60bb67e74cb5bc55f40061e018a10628818a3063ac18a43e400b953505e8d3c569018bf57b42b6ef06391e7374f4b95c31b040061d4187e061fc18a0063a018a1063a418764e83e1722061ec19db9018bd00964350418761ad061e01d0c820112c063813d9ccee57246c14fb52452957652272d6ea865dc1b04ee0ed94cb042c13b456b731001877061e0187a06388187b061f16b4183b12a211e55f44c818a10628c4adb9cbac7bd4d45e54c54e002ea11c1095c9ac15802e43e52b52fc1838062d80061d4186d061d8187706380187906385bac0369d101475061bfb6bee2c13686b90da43280418a850183ea4b953a0418ad062c41833001870061c41872061cc18bb061d018bc061d4021d9141060cda955d5c12a00dcb84048061e001d9088152b16f6b45f77393fa0ee3ec0ec876c93b04fde1f254e813b516e0dcb638041837632b91b0488418a9060a8d8fe54c82410629000619c183f061a01869061a818b2061ad1a15b541221daa85a5ab82a14852c0032e600186dc95a05fa029ffb254e41062936bb26281865dc3b05ae12dd0ec1e000618818630619018ac062b4186600a874605184ac5598d0fb4fe1626e51e20a14fa33fb2e56417e217033484b963a05ad19e10dc1e4c892a5bdc187e11290dbbf25886410fea748050c4d980060f0183d060f818a6060fc18a70618003ae55410a70b72ab0619bad4c86414b607da86b53b041f54ac02a191010a84218052f81f02800060d81838062801839060e83a4182f0e8379001835060d8183706280183917f22d47053a0ef0dcb838041953c48841d16f53c9ed801d908016680d1d4f47ab95dc4b051dd3fd1d80060c41832061ec1834061f018353bd4723af6f0b65c94b053ccde49233322874b91b060cae46c166a061f8600a873405de82a0c820164c9d042819654109040060b044ac001829061cc18761fd6730dc65280400609c1870061c56a4e956a8e8cbfcdd910018247fc060941826061bc1828061c018290743fcc96541906597252c11f44240ef2b917a076520805b84b22520646a06306184014c80814644fda65dc4b0480ea6528045c890e40e52e4fdb9439045f54ec0
  | 10 => 0x1061bd7818b418ec0793d5b15b418775fb56e0ea76f56f1650be4bf4a3521c30b052921b714a816ef0018fe063fc1920065a0192156736d6221b70611fe1019285ba315dc4e4fa949c5f43ae5920152353e26616d53f1375f84bc0eb964c32b056e4186f0018fa063ec18fc063f41965063f8da97fc6d1e1fb0c19255b7061a5ee493e72fd5246e15214a42642f24a653c16916b0f61418b03402550941061c038c6a80063dc18f8063e41962063ec1963063f0da17f46c9c1f90648c9a818675073e5086c548854ff061b8b954e9a852907846906b43880063e81962063ec5985a325484241217530a04a2620018f4063d818f7063e06acd917e46b987ef063fdca56c47d4384498f85f9433679542109053f418a94fa23d2eb2e00ef0e35350018f1063c818f3063d0193c063d4193d063d9ec56bc99018fd2f54e640d0096537057d019301203a6060f8a24a9001950c41062984094c8af51f11b94991e90e45f0695adc2e86900063b818e6063bc1939063c82e1cd4d060f818e9063e0a5f2064b8183f062ec186637e0b91612e54a810018ec063b418ef064dc18f0063c53d13d8cc0c94183c3b55aa36a63f063e0efcb063f979548e1ee54a81581a94864c2c106184de992e4ca81060a81836521060d0c900063a018ea063b01934063b59c838819370639818f2063d11d418fa52b513c1480c8c00639c18e8063ac1933063b019287a767123a063959dcbac2064b419383f07245e00018e8064c418ea063ad1f8193956a4e34f65aa6675283285294f00018e6064c018e9064c418ea53052e17400321030418347a40649018320649418372e8060f8010c4041061802ec3c400638c192d06398192e0639d4d3f2e54241321950b054ac025940c1063fc85d94281064808b32e7d4ec12ff0018bc062d018bd062f818bf0649c18e00638534bd4be32d5e2177063a1391398c80bd53808bd5e83f4ea939d3a4ebd0813a0183f30025884c1064857e4da16d0bb41920183f8032e554153b52c07c00db96405dc61e54ca810db642804c12e0018b6062dc18b9062e818bb4ff7a837f5743347760638818e82ba6f30649c42f14eeba6543904186c11498d85fda992e4ec1721063d0a68f440062d018ff063bc1922f9542190418690018b1062c818b3063f018b5063f418b64b20c18bb062f5e8d3e818e37bd063c95dc2061814d53a58d4bb18d80062c018b1063ec18b4062d52dd58d5d53a418ba062f138d5e53a018e2063c139400629c18fa0f2530576532
  | 11 => 0x1065cc1974065d41976066f81977066fc19783e4066547cb87619050bcac8186e066c90c9d86c11e1324061bc6cc8901810c97c4213d5f07f6066c8af18c05bc5fc18bf43d5ba66e161001970065c41973066ec1974065d55e15e8ed0ea4b8c6c418f343942d065e8197c57b57d7fe4b45f0384d019a2060910c9b066d5c2f50e65a8cba6439072e995241066d019af5ed00196d065c01971066e41972099cc180f065dc197957543f62b43642a065fd5e0e8d08d87d0b90bd695900196c065b4196e065bc19b7065c019b8065c5fd129846727ce065d819ad0648c18f162a421428429063bd98cc80dac6f051a04227ed6533a218adc1d4c420142c4644220641a30edb84805e808bca9c680af87e16fc8c87dc0065a4196b065b019b4065b419b5065b9be55acee99bdc2d28caf189cff909509818ec42d00c9653055809b859859cce96b01929439fedc65904182e664062d5180bb019653602b21693fe2c22bf47b2e74e44a65eb47d47342d5ad2bc1a522d2b95bc37d6e716a17122e22f0019660659c1968065a819b2065ac19b7066b19e84d508d09551bb77cedc643904ad82a1d42013682b6cb87439050f001d940812b6527431a043fb6e2014ef3ef52026b2bd00193f06580fe419610658819aa0658c19ab065901f0449bbcfd053fc3fe1d4dd4c4cc52e018ad062e50e18d10aee1f24ec1065f9edd75293ab21ef819af3fe3508018e42af3622b07647fe2fd7782e23ed3f55250edb85804984b948811b50911ac0064f0193d0669c196006584197d06384f0659818bb33bcb8760904fe32e1d4e41321760b0418a7b87c53b04d065e18bc27b91f61418a8063001937064e8193b0668c193c53f4294203f406584196356218fb419692419a83f900ba96104ca0036a5901375001934064d81937065fc193806680193957f64e94193e065805c4ff4fc469c19662a9684fca986a6e1f0cac1cb87549041d50c6012b732316d27c539daeb96a054ecdc32e994e4100192e064bc1930064c41979064c8197a064ccdfd8d07a41cd0064e8a857b08c04b81ac18ec065b8ff1e0052101058c4196fc5321090418a6628537068edcf53b05ded4cc02e594415a55b91ab5a75fe061e17fde8c72f856dcb6540907258c42411f6065a4dd418a7065b85f91b2a2e5928135cf7ae7d4ec126384b932a043c000649419260649c196f064a01970064a5ef57dffb71424100c950304c87142c10636bb0646f326f621950b054b40063fc19200648419220648c43706251ba064064a43a5d9818fd5bd221
  | 12 => 0x488c0067c419e9067c819f3067d01a3c067d41a3d067d83a01e42a818b1060d019fd06b06d06c0ab3f50684ea3111bd2a5482e590e010dc643804a88ad4bd0436356c6e46734b319b83b14c86416bcb9ec54a046f59b05800067b019ed067b81a37067c01a38067c4193a0740a56e00680670a60611f34e5674068b5866b3b587dc54a040067a819eb067b019ed068d419ee067bc1e158d6e819938c19385803f6e1010d9c5a888cd9d19fd7d81a2a0fd8728041a2c5396600019eb3c9b57d47cc00679819be0679c19e8067a41a31067a81a32067ac18fc06e23607f220061bee1d48641067c41841fe1da552c1063d12f41a2a4110c8e94a02f9fe8df0bd4c8469e58f146c14a766b4b4269064c400678819e30679019e5068b419e6068b819e723a22606a07b067b9689e07c652ed13eebf6e28106100feba604a98a9259370ec15230b97f52f02241a263c4a35c19a04fe1680019be066d819bf0678019e1068a419e2068a819e33c182026c0688c18670661c8b81dc7fd9e01821067a5c940210c901066e576581ff0770658019b6512d880fa874804968aa8fdb6a049a88845f9a28b22547f663065f292d8ca81b6dc53a047f458994f8700066e019b0066e419ba066ec1a23066f01a24066f5ffc18610602282290711f96727fb0678d2edcfebb053487e41c4193a621667392c2e9f71ac11a0060ec19b4067dfb7f6e2810fdb8480520edba48045fc182326248b90036e54c1eb95219045d11d41972061a8a1357e71029084201a4b962a047e58dda887cc4e0f4ee480066b819af066c019b1067e419b2067e96bd61fe4727ae1f3066e0a00fecb7047bc196e6e362a5a597146c186b953a043f6e5a01b95dc1b05a958c53a1fe59f04c80066a019a0066a419aa066ac19f3066b019f4066b50f47e07e41850060c018311ea1200668c19b27eb066d07f01883fae620100fedb50403fb6dc11e546606e5ee061d72e18c6411fb47d6c03f6e08172d1e706591df05b003fae1810608fb67f16c112a00531010494bfeb951090421e4060dded538c0065f81976066848b019e31e4874952b0658b706c10fe8748061fb65a81001979065c4197a065ec197c06790197d06794197e3ea67f06c6cd1419740668def18dd0d50d818fc0608c19b97bd0609019772fb1e9486ef2e19464148182b66c471063981857846f189c7d4196107e4a8daeb98a04bf019bc74a862a05fb04edec10f47c80065d41976065dc197806780197906784197a3e60685c90d0c81871066d418ab1e53818731b727b3d0d91b861b42e0310b06e3f25946415bd668063880
  | 13 => 0x41aa0068e419b03a54383e74335266350bc08cd018f4335066e41f82a13c55f5bc94e8cd9cc17a1f99794cdd7859d96fdbe14d15ecf98cf16ec0068cc1a34068d41a36069f81a37069fc1a382a40ec2030bb068fc3b53d0edd6e82bc2b94b019314693b90aa0730f706b0b1064bc19b94320fd8758041cc2c55b19d8bd158019b73b9193d9cbdf88ce08c588818b2067cc2e558418f906680ce4edccf4ebc1a783b25af0606b6780068c41a29068c81a33068d01a7c068d41a7d068d83cc3a86632068b0197a061d01a3d0ab0ad0eb7f33b5062a42a14a93d0edffb0c86415f7064b81c02b97fc192c0710af0b9632804dc59ccbc4bd4197947c5fa065eddd0197e7fd065f58a6e53b0ec137c4702ee2ef2f20b5062bc3fa1d6013ff22c232001a2c068901a2d068b81a2f069dc1a30069e01a3122c065f018ec349f09f43942d04804e10c03982a3259442415240a26ff0a9065e42a9c80b4ef2f9638639161111e01e97ad7b17dc4851b56bc4b81a7e069b5da41a6b1743aa27d43fb654e41065f59e8ff25b714a81065f82c04c02bd5b40068a01a20068a41a2a068ac1a73068b01a74068b43aae1c842412f700cb960042fc3f428801cc84410bf07c0a87318053f49801c05b4197e0f90fc06994197a0668c1a6a27ab64c53b0559c3f6d92013ba70da04804880068841a220688c1a6c068941a6d06898dbc59038c9c42e858d6c01f42ec4817853e83fc1b48b4a9c8d83d84b81a61273001a20068841a22068901a252613c26210a8068a819a30619c1a81d1bdd9a8c89bf01864061c05e46fc18366752360019ff068801a210688c1a6b068917d82ac980e0b8068a81a2b07b07a066888c82e434f806a070069901b01b692d94a812372340636730642e60019fd067f819ff068801a21069a41a220a523e062f4c26d0b6079066810859a08c42dc03194cc10730c24f566c3ee5019b323423867123a6706294950019fc067f419ff0699c1a20060c57f028cacc9801bc3888c9bdd9c0ecc8c00067e819fb067f019fd0699419fe0699819ff068ec18a25340ae63e1fa062e9ad09ac2cc1a250689bb71952416ef1f81fa0756f63fd2294f2064061801c2597712c106599800fdba4047f180fda87804036e50c12bb6302b9fed943907b67f12c17663732660019f2067cc19f4068f419f6068f819f7332066c08c81a326c9882ac8cd507a3a52340ac065d41b93ac279f63b2a106580eec1a336e61f05332206e0
  | 14 => 0x568c19aa068d818e27767fb063a819224f836d33c4b63a7cb921090418ba0daa9cb000699c1a68069a41a6a06ac81a6b06acc1a6c63e0f366854b101a72069ccf0b10bb524062fd9c9c955b4196566f0658d0d5aa96849e9088dc17d1aa4eacdc57c8cc5cadf84308ee13d8dace940069981a67069a01a6906ac41a6a06ac81a6b5b8203b942818a3069c818be0b00e25230659018ef3b37244019622763b45f10705a0066d12a01c418bf6ea066cd9d17f8cd41ab7001a65069981a6706ac01a6906ac41a6a067f019ea299983b53091fd1902bc2e548818bd3775b73677614b53b23fd2303b33ab1613a6066c80069901a65069981a6706abc1a68069a419246fe199099943b08069bc1a70468314842b82e19bcd99c899b1a9d0c978d7c4b956b97bdafc182c1a076806a90cb8be8bc48bcbe400698c1a3b069901a65069981aae0699c19b36018aa6640eb1c1a6d520102b42ddc90d95cfd4c94cd7d0372592017206ac062ec9b818b222c0698018fb1fe3ec062d0ad85b88b52bdaf85e04f821ab06a904dc4e04fc0069881a63069901aac06ab43a45062e419650ab062a01aa16ff0662206b16215e51645e7165060cc0069801a61069881a6306aac1a6406ab17b4b80b843a04069a93f42a8d89bf9aed7ac5f01a2d76406a80006985fa420e7062981a3d0a96a9001a3e068fc1a60069841a620698d8d43a9fa18fcc27f069a41a6a182a02c88b53edcb59a5bf0187422c73a7f06666a142c22f001a3d068f81a3f069801a61069882118f8394b069a1f9c9f9bdc29c2c53e88b056fb6ed22b739061cd9a018a47ef66542b6a022e001a3c068f41a3e068fc1a600698419f40c263d0e4281a671018a30a60b04f96676a66fa33e7386641b53f45ed33f2bb001a3b068f41a3e068fc1a606320e7098f090699830a50af4f86666f933d66367e4292ba001a3a068c81a3b068f01a3d068f81aa6068fc70d8ec3888068d41a65067c82902bae9f25ac16f766446f6617e706aa418ba062959f0bd96e10b00068e01a30068e81a3b06a8c1a3c06a901a3d7e86390e0185069902882d02b13d418376f66e80afbadcb8a05ccd1b4185fa4f89edc1895f99d508558018257eb062fc01950cc1061e19a508c18a93fd06690196e67923b726db9421905599c8d5b80068d01a35068d81a37069fc1a38
  | 15 => 0x46dae1fa5ac10a5064b8c063eb6bfae28117d47b001af206bcc1af506cf41af606cf81af75f82a57b0061d59e81a784636f55e4064ddbc44070064b01eca52fdafcb8a04bcb9fe3b04b3d0001aef06bc81b3a06cec29419b9062c57d50dc1c99c99e8036ea1411af07f06d06567457f651930b041a640a54218042a14420185b621a046063c03f69d6015be0f3526db9fe3b076bfb22811b21fa5ac118006cc01b3107b7af469b64c32b05af7727f8ec1fe32109065978cac1db6e32b0769fa5ac1a5db64a043fb69601001abc06ad01abf06c9c1b2806b841c8187e073067f9de81a25062881a2606085e06e068a844245b117d06c0818b4062a8193c071063d818c006aec1ab306af9ef5b063d509018ab2219876439041cd4e8d38006ae41ab106aec1abc06c901abd06c955b95d969418fc064e50f5a910fd00629d9fc2b018f3163062fc006ae01ab006ae41abb06c8c1abc06c901abd641bc19fa066d81a2806885abc1a2268197b066d01a26425426095d569069d2a9a8c1b29001aba06c881abb06c8c1abc06d3ff5f1067e5dd41867064c81ae3178064c1c9598969546713ea1accac17690680fecba805e00da87204d0c18a267f6e706c9dbe14b7b27d0ec1394ac006ad81afe06added1dd8187406afbfb250e411836188601062807daea190e410682402e50941009642304006abc1af706be363ae5a81181f90bfb0c84241001aa906bd01aad06bd41aae7c18e64b77e4067ad8d018391e606ad53d019247a46e83ae064958e818a653a0fed8780436190a015363b25a8157fb24c241001aef06aa01af000dcb9604aedb9309057061c3b6e50e414af062f94c818fd001aa0069e01aa106a881aa306bac1aa406bb01aa558187f73e060c177a5067c01a7b067a58ac19ea00973230419ee063e90a01962067b54a569ded41a71063f0752e062e83f72e2013e6284fc81dd880372e441dc9fe4b07b7250e41db9e43b05ab01868001a7906b901a7d56356506a8d9914dc1abf00e3e0184e40069dc1a7906b881a7b06b8cd7fa6fb061d818b4067b98bd7fc1ae85284e2469edc9309054c59bd5ac6001a75069e7b2e4c24119fdd7f019eb525001a7606af81abf243fb2e2015670feda780418ab66adb9ec3b04fd0184006ae81abbcb9e43b07b2e50e41e43210904183a001a6b0698c1a6d069b81ab6069bc1ab766c0f364f2050c1a660b50e70bf528060b418e300b96340419ac7280e13b2766066e57d4289ff018eb4f45f77fa063957ec9d993f35ff7fd068f17c19c17b92d98a91e18c16b01838001a69069a81a6b069b01ab4069b41ab5069b9f8d9a83c573460c1a73069d42cc3942f549818e1069edc9d5bd37650659c1cc1965074
  | 16 => 0x41be607e06efc1bf23bf1f3062d81b2c47800b953404aa6a3b2da81ecb95490419e7069e41a7113606db819e960187b0a407c0a5001bae06e981baf06ec01bb106fe41bb206fe81bb306bf82d4e064f81af006ea41afd068edcb939041928068a3b6e1da4119d9029c1f81b66102e41ac3b01b320eb0a30fca758043932bf6e281001ba906e841bab06eb01bad06eb84fc407b633067b01bb40a907706cb403729c815b0138068908c94c98e54841ba60aa065ac1a76001ba706ea41baa06fc81bab06fcc1bac13d77e069a41ae9064dc1a220cb9428041a7006ec83b2a1e0106d901bb6009432105f8c03b729c1067801881bf4067fde9c1914b58d03943f4912200da87004b0fb0770f80784fb001ba106de41ba206e8c1ba406fb01ba506fb41ba61376a5069fc1af10a813806b8c19fc06df01aea067901bad069f4196306bc1a6dc06bad307b069ac1f01b3b06bb402ea4dc1733066e81dee8c842410f812f061ac1b2506906988196d7802e50c417a2edcb439055068fc1b3c101a6b063e828596c3a032188601065b0b883b81f432190a010ee065e4006de81b7c06df41b7e06dfc4c1cb72b6e5a81c8db96a041ba206e903c41b403721d0106ea41b4371d4a01062f8a0ecdcaeb9b043985ba621090419f077a75ca64a0402990941001b7106da41b7406dd41b764fb06ad432a50a010ea066cc1b7c0e200ba98604193fba9430904006dbc1bb806dc41b7286ca32a041b78dcaeb3b042dbfacc8641001b6906d841b6b06db01bb406db803b72cc100edcb507b72e5241443981aa806d8419a906ad585f0063ddf1f05018ae06a00eb9350419c03fb2d41eb32109041a31485001b6206d981bae06feb8754907a5950e4106ec4006ea81bab00eb945047ec8643904192d064bc193086cb42a0772ff8ec1eb42109041e5bfae538cac1001b3b066bc1b3606bcd388006cdc1b2f06ce41b3a06e881b3b06e8c1b3c064b01baa065bdf00ca870058ec3ac197906d850982f659790ec1ba7e43b041845067d8d5be067b43f729e011bd061d551a7068843fb21e01c86e43b04006cc81b3306cd01b3506bbc32a1960106ced6a03218ca015a6dc8e96b0428c3f721e01061bb73faea81001b2a06c881b2d06cbc329d4a0106ab4196c067b32b6e628106ce4006dc81b730ae0a70bc063d4006c981afe06c9c1b2806ca41b7106ca81b2b06cd0196106b8832e586010648019ef0699c19a2065a0032a1d01065f418690679c19a446d065a418fceb8763904025884416a8061ff72bae2c1eb92109051e773fae2810fdca58043eb94309041c018ed07106457d001afc06c80187f57ca5cb94a052950001afa06bc81afb06bf41b6506bf81b6606bfc2c1ee019f8069a802e58d81068ec18a9062065d019f5062ecfa4183e069fd1a97ade5a8061f03065e51895e56b99fd28d184298e1ba5ee07876976e5281001af706bbc1af906be81b6206bec1b6306bf02b46069f57a4193a5b41b047bedc653905af41b57be597b0ec1
  | 17 => 0x1695fc3bc1c7137aedb653907b6e54e410cb9548041981b7e06df59b41aaf071ec1af00fca878041beccafdb6a0772ba5ac116416b16a001c2a070881c2b070b41c75070b81c2f1e07bd0c1b6c501c25070d01c361a306de81c3c06de41aab0d86548041aeb17f06fa03942c439c1c76668001c28070a41c2b071cc1c2c071d01c2d1be06a81eec36e58e0106b141af10d1070c81c33063846801aa006ba50071a41ba2071a01b7d06f98fc01ba60fa67f071b42c05f4b0fc322ba7e96b043f00070941c26070a01c29071c41c2a1bb071941a7d06bbdee03070c4187017e63143806b9c196667906f902b85ec2b43e86071cc3efae994e41001c2306fec1c24070981c6e0709c1c6f070a06e41a7b068e81bbf06bb41bbe06d94d070b41a66062f41a6a069f0806ef41a3d06af032a19201069986c83ecab03c0193e14193f07188dafae194e41082f848c3c01bf11c043d5790cb952804cd8006ff81bff071a41c221c1c6006d8082f9070fc30bb06df51c43b659394ec10c4a81bed0ff001bfc06fd01bfd0719c1c20070f41b7206fdc1c2606dec1bee071881b7106fe4192a06bfc1c3c001bfc0719bb2194e41c86e53b041c39e53210904006fdc1bef06fe01bf906fe81c6206fec1c6306ff06b41b3906a1c1bf2070841a3a06bd01c23069c81a6f068f82a66148424106ce418b006da018a7064f018f706ce818f60086541041b6806dbc1a2c062cc1c35068b41b7f865b43b0429c5d03e01e02941a2e0a01a406ecc9faa172d2c10da852804006fc41be906fc81bf306fd01bf5070f41bf61a7062c019131a84f141f0655f52bb721da4114ac45bc80096303059524c2c153c217540a054c81a2a067945b4006fb01bee06fc1b940372e0011f3b87c65b04006fb45a0a3202ff001bec17e154c0decaa43721ca0116620bf8bf4006fa81beb00ca872041ba406fc4032e1cc100dcba6046b4006f901be506f981be7067e41aa4067e832a1ca01160edb954904bdcbd8006efc1bb706f881c2a06f8c1c2b06f905d5dc83b6e5a010db9648054a10081aff281a2006fa44d9abdf9c1a3506a9c1a7f5c1a3806a81f841bc18ac6b006df1e063f9f0660641818fb001bbc06ed01bbf0709c1be0070a01be117276f16000dcb93054981afd381be76311346ad7e55f4068d81a33062a8187e06bf9ab98bc4063e425e9133627676005b818bc101b2dcb6543904006ee41bbb0708c1bbc06ef419ad070ade8c5b4380506f918c52a1ef18c04b818fa105af63b2da812afb65c43b041b3006fd8006ed41bb806ee81a7f069dc2a81b740ab001bb406ed41bb606edc1bff06ee01c2006ee5ed82c838418730bc1c1bbe4b406efc1be04a4068b25d484241eb86549041a327a2067e418f35b606c801c41c25167
  | 18 => 0x1072bc1cf7072c0984de41c6306c8c3bc8bc1ae5072deebb2e28123923a50f570103ec23b1588991181cec3f3001ca1072a81cf4072b61ed90a81073a41c3f06ff81c2706ffc1cee3b72a606ed4df41ce83f10d1954001aeb06bb82b00073c93e0eb41bfb001ca5071f41ca93bc0095303041c7f3ba06fe418ff071d8ead1841ae8400072901cee0729c1cef072a0df97f10073941ccee81ce35f13b9063b93800072881c7a072941ced0729c8e018691f93d8a8efc41aa2390ac06c060b41bebcb9ec3b04197c060d15c41beb0097313047e4427d001ca0072841ca2073a81ca3072908d47d818069c1a41cab230070f41cbf56f0f30fedba804186e37326806fb0d9c0071f41c75071f81ca0073a41ca22330e1070d41ab406bd41c7806de81ab70a822d0818a70ac0de941ae1065f40071f01c7d071fc1ce707281dc579c1ca636506b8cdc41973072f00071f01ce6071fc1ca0072f01bf10c1ca706fe81cbb07384dc01cbd06fd93c4d911908a9bcfb27d4ec11f5001c79071e81c7d073941c7e06390187006ff8696e57b0ec10728d9dc1cceb803fae9013ae3a353d4e7b87c95b06a3b25a812241f1001c74071b01c75071d81c77072fc1c78071e48a81b7206f9039c4c01bb6781c6f071f81ca006dc01bf913206f8c3a01ca66731dacc1af55e16b45e21818273bc5bf1ed34927f53111c060ec7ad7f2d97b0ec1dafeb6a040071c41c69072f01c75071d81bb307b6c18bf071b01c7b071f41be0060ac1ca30696b00bb6b16aedafcb6a0471a1186bc0071bc1c67071c01c71072e81c73072ec1c74225068c41bb1079658062f5fe90071a81c79071ec1bbe06fd038c182933d072841af006766e5b7875b32b05ab55c0cbdab87b5fd194a4c2c11c79911a61ac15e540372d9810b663a5296a9277c65e32b076bfb1a81001c6d071b9a8c36d9520157a146a47188001c67072c81c6b071b07f55a839829d482013345ae241c72395a0c9c6969f6d968167f4fb1a60a874180612d88681417520a042a104201001c60071881cab071901cac1f65e61b75221f1b87d96b04c800070f81c62072a9788cb1fbc7845f00070f41c35070fc1ca8071841c621c1b7f06716ad87e96b041c37071a02c16d1ac81babdbaeb8b047b09cc1abc2651b20fd8748049959d18a2d970cac1001c38070c01c3a0728c1c3c072901c3d1781645a4062081c33071905dc6bc2b1f8c1ba71715bc3262221bb06ae49885d898c187b001c37070bc1c38070e41c3a072881c3b0728c1c3c069b8032e5901068c4d06de01801c3106dfc1c60071881a6e0097627046d003b6e4c1db9e53b0432d9520107191c864c2c10ed
  | 19 => 0x1065bdd653b90b04281bedcb90904ab4ac819ec5ec001d23074941d2673b0f063306cdf72fa5ac15b86224eb5ad001cff073dc1d20074841d6a0748c1d6b0749018f6067641c6f06efc1cfa074a41bfc074a81d2b12a723074c41afe06b9d600b872505d81fc41a7fe932109041c6a76a3e04819660688403a54d41074f003a595415e5070f03d88f53064cc1d690649cc99cd04a819340ac0f1edb9409041b67061c81cb9728065f81b370da7438072a3a5ac1062c02150ca0173823b2fe4ec1fecb90906086e42c1321b90b0436a08601a8cb32a0400a70feca7807197a4ec1a7c654a040073b81cf0073c4a89cedcb959041cf706e2b5001ceb074d41cee074d81cef063d18e04da8e96b04fdba594c241074a0ef419ec3b1064c5ef4c001ce8074c81ceb074cc1cec4294283d0a9ca58d40073981cbe0739c1ce9074c41cea073ac9f10b818790e006dc18981ca407498e073841cf1073c88fc1b3f06c819e418b6067a83bc1d28071801a73249d81c34066c8192f073ec1c630db6528041a66426073c81c732ffae5424110c941d2a5aa061f09e41c63a7b943a046c01d2407184eec1b6e104d3b2e50241001ce10738c1ce4074b01ce5073989dc2ec4941afb241ceb073b01b3a0e527106ed47b82f01ad69c3071ec206de83801b3b1e1072c46bc78c00738c1ce4073944b01cec1691c6cc0072fc1ce2074a81ce30739070b90db9328041939068e01b3772b3ff062b96b3b2e54241070adde81889b01b21fec9509041a00072ec1cb3072f01cbe074981cbf073803231072d81ce506bf81ce772f733365070e6a1ae4ec1073ec1afe070e41bae074800072e41cb1072e81cbb072f01d24072f41cbe26f1e106fec38c28c4b43072d01afc073956a41c710f43336300a6061b01af323226922f3637310b1070a13a86cb5b052853ad4bc1cf8001cb8072e41d23072f09b560640a112b1035b7204948d9aecde02001cb6072e01cba7af5fe1e10ed001cb5072b41cb6072dc1cb8074801cb9072e89ac1cf5506f41bf707f12907384ea82f865a5067e828de9980708c9fcdf80072d01cac072d41cb6072dc1cff072e01cb926a4c1849ac1bf60be07e12814fac39819f9071ac26223a23ea5fc3750a60a23fd0bd001cb3072ac1cb4072d81cb7073fc1cb82693f65f8062b4ef01cbf3f5876953b05d9c18383d7e96d13e04070a8dcd1f7b6e54241563001cb0072a01cb1072cc1cfb073f01cb52660aa0db9628042e41e5c06fe01bf907b0719c1b2706fecd06ba41bfd088fc18b95fd501fc8f00072981cf9072c81cb32a806fc02e01e018392aa2ab108ef2e794ec13e40b63e33f6ecb95390400728c1cac072b81cf6
  | 20 => 0x1060d81c77060f01c75065cdaedb9df99eec0075e01d79075e81d7b0778c1d7c077901d7d32e065bc380f061076881da3076902fcdd1b981bf0076a8dd41edee81c76070841a6d66b07395f941f01af9071d01bf1331068072e419a626b7f017326c1ae439581fc4067f01a41dc19300a60a506a06b06ef49b41c642f106ddc1b6006ed41be506c06fac1de906eb41b41ba0082c0ca04d01b9ef40075e41d7b075f1ef82981da33029dfb81d3616d26d07791989ef363ad9681001d75075e01de0075e41de1075e8cac1a331b07f3061ec2f5994194196c081da107e0769c1aef0bc06595d8c1a3f7f9678072d9fb41ce33a00619deb8bb819f906ec81be21bf064b41de607d7ba7b50a60a00a10a30a20a50a4001d74075d81d77076fc1d78077801d7932a13f00cb86404032e184163c00cb6330418fc72e06bd19841872dba4ec1075f09901aea061841c4bfc6981cbeec6f93b050c019f3341927124128076d41aff67c4b96f915a8dfb81bb876e76506cde1f6d968106f84b9c1be3d8ec65a04bf5f90296a16e4ec17b3001d6f075c0c84a801be72ae06ea0abc183d0a3001d6a075881d6b075b01db5075b81db6075bcc80d9019614c2c81cb366a075d819741aa06cb01be206b901838074b7b72a1a411350719c1bf26b6604e41c6506bf8021d49410eb06288025d4d416b876606f801cb37f667b069dc1cb506da81961065e3a5884241060a41b48e81f819a906ba419ea06eacbd8aa8bc418fe00dca52041dab10186b068bd9a5a901b6d6720690a54328076dba4ec12a6001d62075901dad075981d670631b647f0cb632807b72e4a417c1aba6fd631b90b041939621b90b04406dd01bab87cb64a056643b90b04067852a27000b642506972d9281001d38074e41d3a074ec1da3074f01da4074f54e0442c0065320041bb0068ec1a2c072941a2b3ff066d21dae42c13fc067955638472001d36076801d39076841d3a57607d06f07584182607c0728c8a1eb424b706a06680ff81d7542a001d34074d41d36075fc1d38076801d392ea065f41f01ca406fd019ee581d3f068e1ce003b72941064ecb8c1d7306bed0f9fc0bec192c00dcba0042d4a075cc96e66a006095dd1677f965e93b057ec895bff72fa4ec13de87cb32a0403721c8106fe8a9c1b7b00ed865041b62d65e93b069f595281001d2b075d41d2e075d81d2f072bd19c1c9ca57901af24371c18ca001d2a075d01d2d075d41d2e13906ec55a81be92c1ab3074d1cb419314f806bc4506cfc1b7c7fc06dd99dc85d0c28143596543090594e502c135cb819aa075dc18be001d70074a41d71074a84d5da81aed06eb41d3006de0267376706a98c72d066a41d76062f40074901d26075c0ae90c418fb
  | 21 => 0x48f8acc1d693752e7075adac01b646c1a697ed70197d078d8182a7f9060743694ca01a5cb93a040077901de5078b41e2e071a81ae60fc103f41bf90769c1bfa132001de1077881de3077901e2c077941e2d07798ddc1e21066e04a43077ac1dec077b418fb1281ac0728c1afb077cc1c3a2b4060e42841df023d076801df206d881d2e0e5074888fc1be00b13231bc1b72b5260078b88b4ce9ab0cdc1b60069941bfe065e41e3206fa418260ca8548041ac1d41837001dbf077881e2a0778c1e2b07790dd449c40c1deb527065c86e43e8488894499ca8ce01c380719dac81b60074b038c182c060dc19e90608c180de1289c84ce83881ac1aa30fefec940904db40076f41de0078a01de1078a4dcc7064125081de7062ac1b375251b72210f8120223070d81c65076a81b3e074a8384182a7e8070f41c76781c24070f818670ad06fdd4d41c3536d062c81b83f01b600698419750788c6072c5d076edd9c0076f01dbd076f81e27077801e28077841903d840779818c1cb8077f01c670f1072e81ae0070d01a254f8074a9af81ab0edcb91906196e46c1001db9076ec1e24076f41e25076f8dbc1c61063cc1844841de3077941c32071c81801b3307698d0629d4c4aac1c20063841c3a0618c1c31061a01b69781d260bd060981b3a0a92e62b90a813c0770e006cf01a3d065c41dff072b41db7763642741a82e81d8bb818ae16e7af6ed369070b9ee01c2c06e840076e01db0076e81e23076f01e24076f4db8183306cec1dfe06da07881d7787ba86a041c707f97fd060901de106cc418a50086431041caa070d8296a1324ec1076cd173f26e0a60b45a00e384cb32a0429873642f822d00dba52041bc4070a5c864a06977212812a5001db0076d01db57f506ca9f929f2d96812e407089b8c1b777ae001dae076c81dfa076ccbc01b3e2bb076e01db9066a402e18cc1a7cb32a041d3027a074c9dc802e1d4c17f000ba75705ef837295201a5cb32a0436948601daeb65a059c4aa098c1d76275200076941da8077c01da9077c41daa33b0698c1820524069bc1829070a81b351af6f353800b643306d90c86413337e8075cc02e50dc1061dc1df3768101bbf2ba6a12bc0ad0ae0740b0001da10768c1da507698cdc19ab064e81abe6ef0db6328043a1bb41daa06be996e507081dfc66b407f2b5533101d71069ab21ba4ec132f0fda7280418732b80aa00ccdaa8e2e0061c8b840075f01d7e076801da10e46a0076981af67be06289ba81edb8618ee42c1001d7a075ec1de5075f81de6075fd18018370e2076911881ce843d4637e746f7bc076e819330759c1b6c06f84183d06cf00075e41d7a077901d7d077941d7e0620e1081b3b06fc41835
  | 22 => 0x41eae0799c1f81ab306f941dfd079b01e6d077e41c3f076d018e2072a41dfc070e41de607ad01bb8001e61079901eac077f41d2b096e41d2e073e81dfe06e3c0079801e38079841e620798c1eab079901eac079941f01b3506ee81ea0071dc1dfb281e6a0728c1e6b078b41c7832c06d00e9645041ca63312b4072ffa5948641077e01eb006fcc18e3070981de22b4060f4cdf72ba62c133d2b4771e987649041d23e964219041e39eb86439041ea0069b3a50c8641db9fe4b041bb3001e37078bc1e38078e41e3a07a881e3b07a8c1e3c3ed073364073941df2081e77079841c7a079881df1078901c7e06384193f072e0ca4cdc3076ecac01df732506ec8183f076f418bc3e70650ad070d81c21063bd3841ceb0ae07aa41e7c070e41c3a070fdff41ea806ba41bfa062f81bbb07494ce41c81a018bd0660b2067074075001e36078b81e37078e41ea1078e81c71077c81d2006ec01e31072a41cb606ff81df3074984071ec0078d41e2d078d81e38078e41ea1078e8fac1c4c801db93232ae0690b4071b01e75078fc1c780798018ba3e52620b206ffc18ed071f018bf072e81ea74bf06ed41ac1bb30672f20748cc901cafec86419041ced06ff40078cc1e34078d41e36079f81e37079fc1e3806f00edc8504c9832a18e01077b01e7133e078edcc47d8cc41dfe1419393340fdca4804bf818ccd9b077a8806ecc1ba70728c1e2a06fe03b40290c901060b953218e8147f381c313c1c36400078b41e25078b81e2f078c01e78078c41e79078c8f8c1a4cbc1de91f8077a01b67079b419fc06fd01e37060a1cb41c70720077eae1d886417badfe5ac106ea0193306eb81ba65c1b7f077969f2e5281a7c865a04029d890106dfc1c7b0a72108041e2106fbde070f018260658c1c74062070f56fe1cae46c124da83fb69201a5d874a069361ca810e047454cb63a065d5086410709037150a01070a373ae168101a101ce56f20719f6badd68154a863a059074680077ec1dff876b91b05bcd0a9d8681daeb74a0437290a015a6a4cb93a040077d41ded077d81df7077e01e60077e41e61077e8ead1075e41db526e078d41db1076c02ffa58c86412e8077f81c37077fc1d7a061e69d2e4ec13a3077801dac06dc1fec1a41bf27e0062ac1ca7063ecd06a079941e38061e694ae46c106fd037294a0106fd0f06fe4e07989edc1b01b7506a8fadbe52c1001def0779c1df1077c8bc41c3206db41b6c001dee077981df0077c41e392f12bc00b9646041b01da9072dc1c302c1da706a06ed0b88506d901b6a987641907ae50424106ed00077a81dee0a53208041b637f01d529d8e81060001de8077ac1e33077b01d6b2b50789c1df2061b0ba4192106ec7fae44241064880077941dbd077981de7077a01e30077a41e31077a8dec4b47101def070a01df006cfc1da11b006bfc1e25141c3e0a506d981d320e9076c8adc1c66071941c7e0b5075fd4f41c3f2f2072ccb941b62
  | 23 => 0x107bdc1f3f07be01ef94aa130072d01e2e079c01860077e41eae07bbc1d3707c801d2e078d32bae62814a3076e88955f7b3ee62813212aea10864113d0084320058a10c681758432a0436a0ca01b943109041c78a83cb1b05bad4a0c4281011fc36a10a0165da84a0610b2c6c10fed658075bb21281001ee307aec1ee64790d76428041f28065881d25070ac02190cc1073ec3fb5d601a84cb3b051bdd76a1281568001ebd07ad41ebe065dc1ebf07b801f2807b843e46ace36912707ae01e2607b9c1d20341db60799c1d7e567dceb97a05b07480371d9601241dfb070841da207cb0607794e0dc64280402a50d4164ca93a05db2a528107bf4007ad81eae07adc1eb907ae81ebb0f206fec1e3207ac41cf907b881e39075e41e2507980da01ea93616b175ca94a047ba9431904807980007acc1eab07ad01eb607bf81eb707ae03bc1e6a078a5dc01eae073d81ebf14d94606fe01ea5078d81ea707a981ea91c007ac81eaa07acc196c07ad01eb507bf41eb60ee070d4cb43f01e6d2c1ead07af01cf500ba98404617fdceb96a04cf14e8193a3c1cf4076a41e220799ddb5972a4e81ba93219041bf307a801e3107a881ea107a92ea4c4241001eac07a901eae07bdc1eb00e806a0f607a9c1eb606fc4ca41e2f07bc832ac3ac06ac032a18a013a1079f81bfb001eaa07a881eac07ab81ef60e6074acdf01b81eb407494eaa61fa5ac1075c01c01bc1ea7001ea807a801eaa07aac1ef307ab01ef407ab4c8c1e64081af307ac81ceb07094194198e98aa0c94d074a01d2907988d9c1e2c078b8007a9c1e7f07aa01ea907aa81eab07bcc1eac43d0e307998f43e06d941d71070a81ea207ac41cea076901d73073b0cc41ca70739001d90981341e290798003729c01435241e3c0749a61508641008653304552d0da86280418e9862b31b055edcb319040079fc1e7707ba82edd081e7a06f901e70079bc1d78078881e71079c81e73141e75001e7e07a841eea2a5074b41ae90668c1d6836d6bb4f2001e7d079d41e7f07a801ee807a841ee90b9070b41c7f06cec1d6707a9c1ce0073881def072e81ce40649c1d6b072901bea527071801eef6c1e7b071d00258c8c1060a7ae4c42410609c1d34060a41cac501cad001e7b07b981cb5078c81cb6071f00079e41e71079e81e7b079f01ee4079f41ee542f0b5072ec1d6007af93a8197e06cdc1d63077881ea3073881e7516c072f81d65074e8fc81c78b875439041a24067bdf916932b91b0418b524fb4369d9601072c41e2edaeb97a0429d502010779951884281654910b041b81d600608293618a812a18b2c6c1001e6f0799c1e70079c41e72079d10942ac1e29078b81ca906cb41e6a072c81e2f3ff0738d3e402194c41063e2a172cec1075f818b407654080435d95201548210a06152c42c106ecbb72c42410fed74806a0b2c6c174da82a040079901e3c079941e660799c1eaf079a01eb0079a4280d98d801ca7079bc1be16a106ed3ae4c864123606ea01de636206edc2074a81ea8072f81863077ec1e23077f40079881e63079941e66
  | 24 => 0x10fb077a848c1d30063e01c03e419710f720007da41f6107ed06941cb507d901cae07cf01eec001f6007da81fb307ed069018f406d07a883a41d3b3ff08a225183d43d83dc3e418f6121001f3f07da41fb207dac68c1e2307a859e4a081b8196e062078a81e968c2901b41c818e21200730a2006881fb8321074d4b07b001f6507cf41f6607d9c1f6807ec01f6907ec46841e7f3ff3b9a5d862a041d7f0f44e4078b818bf5b53ed06eec1ce4074ec3ade2ff069fc1a661d50e4187b210a0594a442c10e21feedcb2190418eea5d864a061932cac10f7077e80190c801074b01df6072075bd498c4281001f3b07ccc1f3d07cf81fa607e9c5dc3e41bf9074d81e250aa4c1d21076881dbc42d077d01db6078897074e41f39242078a41da0077f81fad072ec1d32069c0180384d0bc40007ce81f3e07e98207d901d28072890f90f0d121062e0007ce41f3107cec1f3c07e901fa51750043215041e720f6075bc1bf6074c01cb0075c003f72d41076dc1ae507bc44074b9964c428107ea01a2c42d4bd0fffe4310904007cd01f7f07ce01fa0170141ca44360f246142b0f7068a81fa6001f3307cac1f3507cd81f7e07cdc1f7f07ce05bc1d6a06fc402619481eb9876904fd03bc1f3b07cf01d69071d81f2307ad02c41f2407b982cbb6e4c6410b6069950a7b72d0641101dfd161eb87649050ec3d419ae07dd3a594c64107b9c45e307ac419f2001f7707de01cf8077a0fbc190c4201eb43219043073e0007ca41f2107ca81f2c07dd01f2d165077cc1e01f2407ccc707acc1e223290e7eb94319041c700ab071b50a81ef807be41eab0dc8708041ef907be8190842010aceb94219041eb1879420a041c6a07be81ebb001f2307bec1f2407c941f2607db81f2707dbc1f284b913f0eb963804b079f82801be0077b0507bf41f2c075941dff061e41d210719c1e710098637041eab071f92841ea4721078d01bbb0098323041e3a077b01c69074e81901aac0614b007afc1f655aa501fc2802842d0196732f07d852b10b041eb60b8078c1507dc16062501851001efe07bd81eff07c801f2107da41f2207da81f234b413a071a81f01bbc079e8186a07be41d61077ec307f073f41ea8071ec1daf078e01ded07bb81eef062077b81ebd0b2081f3f07ad41eb6074e12b96a0196507b07d8c1efa0b0001efd07bd41efe07bfc1f2007da12cc4e41e37079e41c6906eec186907bb01ef80758002e4c4c107d06abc1e2d078f0a4750648c6e41f6d0778e4cac42c1078942d19078803462074d41eb50d64328052a88b075a4241e7d481e2a16634007be41ef107be81efb07bf01f6407bf41efe4af1350a406ecc3fae5a01079d01f22074ec1b217b407292196ccac1071d1684187228eb90ef613acec1166a5d842a050001ef407bb01ef5
  | 25 => 0x1072cc7077c819d5a01faa776077f0007edc1faf07ee95b41bc1fb21361c1aac2959cea41df1001fb607eb81fb907eed5b07c8186407fed5941cfb06d881f39067bc1aab56606ebc1df07ec0a75673a839ba88001fb507eb41fb756b1f100edc93054e11b43b2e1201562063ec1b3e07ebbfb24c64176f67306a865931b041c2c562130101aa6060fd8895846b5b96936d8a81071e94a4c4281187001faf07ec81fb37f306ffc1de407a80007eb41fa507ebc1fb107fe41fb25631e9077d01a37078b81b3b1f7079981ab5074c01ff3073c81fb7074f41e2807cc01e74076c0f21084d076901e01daa0678c192807eac1f33069ac1c3f577760330079efb6d90e41470154ec1aa153a53c4f0530071da976d8a8153cb62c31b07fb0c4241001faa06794ff3b2d90e414e1071c52fc007e981fa807ea81fab53c1e20748019e8074a41fec07ec01fb10738c1e7a073881fa416c064adaf81a6356e27532910193c075fc18e39643109041dbb077c81dbaa7cb64a04a941aaa062a01dac06cad9d019630669c19a8001fa507fbc7a4b981aa9edb91090418a606206580007e841fa307e94fd41b2c101c7cedc9319041faa529068d57f41d79001f7f07ddc1fa107e8d4d46ec1dff079981d22073e56068d019ff3f3075f018e7ecb9319041c7963f069cc1daf06f4e23d29c007df41f7e07e801fe807e841fe91b907ce1007ef44f4a0c1ce9541d20073e03cc1d7307f8c246b07cdc1f35067f41df8075e81e64001f7c07df81fa047c0f307e98df0007dec1f7307df41f7e07f981f7f07f9c6dd4c88076c81f76076f80258c4c1632931b041ce5441db10ef3ee081d7107c8c1df9075c81de0074a81f33075c01d3746707fad1c81a6f5203ef0653f0162001f7807dc01f7907de81f7b07f906d01daf363079881dbb076c261f2dac146c4f7073d00372610146f4fc47946407cc01c3007cb81d6d077c418f1078f697250a81071001f7407db01f7507dd81f7707efc1f78076ac1f30078f81f6f07df81db7076b11a41941cf10fa1320f912e194c64107b881efd373070b41f2d46147337207d94206c07bfc1a41cb94ba07ca81f6707da4007dc81f7307dd81cf507d981f7c07da01ee407ca4007dc41f6907dcc1f7407dd41fbd1ad077c918c1e3b077b01db4466078e11a81cee47443f07cac1df1075a480c1cf4477067c42950820107684007dbc1f6707dc01fbb070a41a01ac1d31065075b52d819ef001f6e07d981f6f07dc01f7107ee41f7207ee94906a81da5070b01d69078e04b81fae066076c41da6502f41db5077bc19f8077073acced7e01e3c076cc1a09853f92c85ab23ae5a81313981da73938c1da800d8652041dbf0a8074801ea6204063e0500632110661d8c641
  | 26 => 0x10a0b828300a0c828335e453b32f07990283852e079ec1fb2115c15c8ba820a1d01e6307c882ac282c7ac00282f0a1e07d441a972d0e8100282b0a0b428760a0bc1cf7078fc28350a87a90a0a41eff0a1c50cae46c11f2a7cb43a0772fa52c10028270a0a028290a1c8282b0a1cc282c0768479c2867066ec283126d73907fd01efb07aa13e41b2f0a0953a01e297a5534328078a949c1e2f078988a41fad22807eac898291efc1e3c07b801e74066f41e3d0659000a09828270a0a028710a0a828720a0ad6f09881e6807bb59dc2a89c08068841e6f1f8074ac6c4283407ea01e6107ef81da0070bd48c1d33079e4192c4e70a1d41ea623f06dbc1dee06b8d4cc1bf5068941af45261fb06890bd49f87fcea4880532726c7be85cb63a041a418c98991f6221daeb85a048a01e2c1fa0dc85480549400a08828240a098286e5b806afd38c19ff067f41b281da078a81af7187f86c48a4db93a04280d1fcedc9109047f81bb1001fff0a08028210a1a828230a1ac28245b523b0798418ad07b999c0283f0a3382829067e81e68074912e01fec06aa41b2707a8019f14e006af0192106c94196706bd16ba12d4ca8107899afd6b87e82a150201db7e96b041bf5a4db72a046a81a3fb24424100fec95055db5e93b06936d4a811019f6067d551c84281067cedcb246c1001ff8230076f01a2ab52c91b041e6630007fc81ff307fd0283d07fd8283e07fdd6a08b81e2aecb8769042831075078cc1eb80a0d99881cf607fec1ffc00ecb95041e3907fb07881fbdedba76907b24c8641078ec7f13801e6f06790d4af4fb5304ee5321ea46723c00dca4204036e9081a4b532a0422ec208f0007fa8283507fb81fef56d067972dfa5ac10679819e7067a01db1078f01e3ea7dcb5a0773fa5a81cb5e93b07fa4c8641001fe60a0be932d8e81072b5dec8a4007f881fba07f8c1fe40a0b41fe60a0b81fe75785722828221a207fc819fb074f01fbd07fb019bd07ebc1e630a0c528c1a274ef4e24f007e886e054b607ab93f53f3b2fe5ac1fecb919061f2d9681066f818f3066f41eaf7771e31e41fc2370c007ef81fb607efc1fe00a0a41fe20a0a81fe307ff85f81d384bb07ee41fe826d07eac1a39078fc6d81eac47f078c5dc53ac1da62244be066f418f2066f01eae7761e21e31fb236a5cb63a04007ef01fb407f80282807f841d3f081af607c952b81e3d07c985841d6c53e07ca81c60076c8282240184007eec1fb307ef01fbd07efc28275711f7070981fb607f941eb407ca81fa807cb41c7c072c81c7542f07dc9db8192367c3ac1019f83307bb2d94e41072281ca413907eacd3e107ffd3d19943f69d201001fb807ec01fb907ee81fbb56e1f4077bd1c46567073f41b63068d8192007ecc1dfb07cec1f2a67907c9ddcc1f6f07dc1ee040c20a9
  | 27 => 0x10609c1ef50e807af5788197f5e05ea00c06f8c283307c9c19be5e90e85bf5e10028a60a3c428aa63c6365eab876429069772d2815ad077c01da906d841a7f077f989c1872067b01baa0669802e10c417640a8a5db74a042181bbe5e507c8819b1075b000a3b028a50a298af41da6120066e0197a07adc1eee07ad9d841978067f01c7a601979b42c91b042ea976d0a810bbdb4e93b0400a3a4024c40c113c06ee01e75068e819bbedb63190400a1e828720a1ec28e50a1f828e60a1fd8c0ad81ebc077f428ba0fe005432104b8d507f8828a306ecc2f828300a2ac1d7e078a4282807fac1df3682873076981b2307b81b077c01efe06f88192c074ac1f61101dad5fc067841b7f07ff1ce81b79209841bf606f8c64c1878158a56f41c72401b202b10a0ea976d8e81cb632190400a1d828e10a1e8287b06cac1b3306cc41b3a06fcc1c66073e81fe40028e006dec1b6a06dd5023d0028740a1d428bf0a1e0287962a06bbc1d3e0a2d01df70a1f8287f0609c1b7a6240a1841f6206dd01b69182d7b2e44241181afa101e3d26006be16b56ac00a1c828bd0a1d828be0a1dd8a0ab89e41df507888286c7220690a1f01de907bdc19250dcb438041d2306ef41d90420106ef81fbe073d08e10ca506c106fb01df3231009410304186d06ca41821066d8772f06a9019e9201ff407acc35a9074e17f96981b635a8ecbf94b0400a1b988bb72d9241197b81b605fb5af07190387f7244241b62c91b0400a1a028b30a1b028b40a1b57f81e3f077ac19b0301bb606bb819f4729069b01fb606bb01875db6e94b041e2fcb6e94b041eee07ae41b3b4225f60028650a19828670a2c028690a2c4286a5fb2a10a2943a440a1bc28700aa2ab4b92bb079901e2d069ec1ea20607c28322bc068c81eb806ed428a60a2d94dc1b6d07ab09d01fb3077d5c0a0fc1bae06bac8a01ce9069e95c8d988b41de95652b7789d54cd2fa172d0e81617d037214a012a05652be2740028620a0e828630a19028ad0a19828ae0a19c9f81fbe07fa01a660a1cc28a20e60779429c1fab0a1b01a3d07b8d306df0aa0d852d9dedcb769041df17f907ff89b9b0097647055b4d855801fe4165d0c86410a0e418f207b901db69874219041baa527641a041bab066e01fab3c1ce14000a0f028600a1857c81a63263a7cb63a055a0be028a10a1941a3600b6435041f2e3220b706090bd94f41e6f14196b57e07a9e132d8e8157b079bc98419322630777e8daeb84a04984197122e0dc8428054e400a0d828a10a0e88f5f8c1d220a181f94c9d84281732b91b06186e42c1a4cb73a050aa1868123b0028300a0c428320a1ec28340a1f0283526c07ba428700b407a8c1db30a0e9ea01d41d35276077e01ebe072d0b076a8a06798286107ac02871065b419ef0778019ab00a53240421f11f51f70a0b4287507c8c0
  | 28 => 0x106fc59b81da007b8deb01da21c286e081eb22700709d3077c0c8cf0028ec0a4d4293632607da81db40738c1a2966f4003725141073ed96504281079a01cfcfdc4109041a62b62c41b044f000a3a029300a4c41d295c1bff641ba907bfc1f650028e40a2f028e50a39c292f0a3a028e967a320674101be80a2fc28ee6d9e01ea4076f01de90c1bb90da8708041afc06db49881c6f07ef05ec2928076f81d780a1bc7801e290a2e4287a0028e20a398292e2fe06eb01b7f0a4a028ec06e801db90a3801f630699c1f3d07ea400a38428b90a38c292c0a394292d0a3999dcbf41ffb56067106fd15f01bfb0a2f01eb9078d01b370a1ac01d90c010768c1f2706da8197307eb8276a06df41d2406e85206fac1af6541bec0a1997b97e000a4a8292b0a3919d4bed9bc1bb4341ce6078fc1ea606bd41f780a1957dd7e57bd6bc1cee073c400a2f828b60a2fc28e00a4a428e20a4a99d0be8ca160a3f858828b906fe01da257929888807ad95078c4286807c801f25075cc1d750a184307cf81e3507a9498cbcc1ba8075e41de36a807a9d184bd86a5db93a0400a2f829270a4a01bf60c1f7506e801ea3072d7b72506410028ba0a2f028bd0a49428be0a49828bf6702f6060c81ef40769030a39028e66a463d32e43dedb941904d078e4b068d01cfd072c98f82e81ceb071073b44bc00a2e028ba0a48c28bc0a4919b81b7506e90a7713178dde41bb10028b90a2e829220a2ec29230a2f19b41e7706fc41d7b0a3881dbc63d23c081ef1072c18dddc10e9789c8800a2d828ae0a2dc28b80a2e429210a2e829220a2ed9b0bc81d700a1b81e7666a076b81bba57107cd828e2076ec1b6b077ec1f316a06650a0e41f7d439075ad8d98a9ff81c6906cd98bd7f46b01ea5076c41a3116e17312c52062c12d6a912e0028b50a48028b90a48428ba072f81bef102301e75669076e81baa23a06da81f350028b40a2b028ff0a2e01fee07ab01e2707cd01e2b079ec1b7eecb9419041ba80028b20a2a828b40a2d428fd0a2d828fe0a2dc1bec06ed88072ec1eec5f456d075d81ffb07307aa8025d0cc12003b6a14157c2bd072801963073881ffe0fb10c8641073cc1b7b072a18c98d000a2cb6e7b12c1b87ec4b041a240028ab0a2b428ae0a3d828af0a3dc28b0072d01ee563f0a2d41c7106e801a3106da01da2068bc1ef20028aa0a28828f6079e028a507bc428340028a90a2a828f40a2b428f50a2b81e2c0652f312d4028e90a2cc1aa40a3bc1be30ee0a2ec1df5076b82901fea0788c28767f607df41db607ca81b3307bc002a191810a2981e3807aa819b9068b49b828ef07aac1b65066a81bae060ec1eb00a3e4d941aaf069b81ee506ab01eed0d78c1b7d083816065f819a1060981ebe
  | 29 => 0x16b04ba0a2944075bc8060a0187f06a891cdd881d610c1d7b0a9064f6d97b12c14e50029350a68029390a4e81df9077a01ba94710c293f0a5841d686b00759c2967075a84075901d6d0a74e65a00029a007ad0c0029330a4d4297e0a4dc293806e9c1df75ee077993a11bc293d0a4fdab81d66064b8296500ec945041d67c65e43b0428c1d694e857c074e15ec00a4c029280a4c8297b0a4d0297c0a4d5b98db01df45eb0778c1c6a54286a181e4293a0a4ec293c0758d6bdb80706d981ee40636b30a5881ba907595aa42901e0289d07bdc1eb0075d1f981ba8075a05075897f1add1a1cec1d3a06ceb6bfa5a81074f41c2287b931a07fa4c4241075855e13895dc1928074d118139000a4c5ac4bd41d6f73673700292e0a5d8292f0a5dc29306e10a2c41bfd402936663069d9aec036e9cc17342f3462074f17d800a4a4292c0a5d0292d0a5d4292e365071781ded076f01de407707bdc2935069d01d3c06fec1c3b06cfc1ef306fa81be66b8fec941905a8c1a2306e801bf307bc400a49c28ff0a4a029290a4a829720a4ac29730a4b1af4d8c1f3e0a3886ac1fe933b0a18429210a59c29220a4c41f6a0a4cc1f3f5674fb0a4d828e60a4e002e191c12c28b05b807ed01eba062c56941ef006efae90c864167e0a5dc907a94ba0707a899ed6c41ff30688032a50e0106fbc02a504c1ba94109041eebedca419041b7986ca43a0400a3fc29210a5a829230a4917898b01e7d3350a4ac7d81d2356b06de17cc32190e015f106fa41ee70028fd0a3fc29200a5a029210a5a4292206dc41bf06730a49c29294ee5e00a4bc7d01d320a5ad3cd6953c97a4b981d2f0028fc0a3d028fe0a3fc29670a48029680a484ce01d25330070d9007cf81cf30699c28f70a498292806ee5ba071fc0a4b8f076cc2c96dc1913a4287f5f807efa0ca506c15be5fa4ef5770a4b032a0ca011f1edb9219055dc1c6b074b98ef6a390ec10a5a81d2a2bb2e10cb65280429654ec4e80028f60a3b828f70a3e028f90a58428fa0a58828fb6ac332076d01f38077801f30070c0a0a4881dba076ac1bb3073bc1dad259e4372e0a0167a6c28783fc0690749d94e506c107aec1997819ed4fd8d98e0607ed2a2d94a8142f06bdc2a084201074981eba82b631a05e9d8c6502c10028ef0a39c28f00a3c8293a0a3cc293b0a3d0cac282906eb01dad079bc1ee7099c81bf5076cc1b25071d867ac7ae0028f06a45a87af068d800a3b428e50a3bc29380a3c429396a37a60a09d7e01ee506f9897ae0028ec0a39028ed0a3b828f00a4e1a88292c1700640a39c960f630581ee40630a1d81bf4071e81f331ac06aa8206ea5e9485f77ad06f9400a3ac28e30a3b028ed0a4d829376a13270a4ac1daf5a607cb42825070941a33
  | 30 => 0x41f7a1252f50ad0a3f430638028e80a2075a819aa073a0e9c1ef0073b3b6d9064166d581fbe43d073891e81aa9071fc00a78c297c077f01bad3601320029780a5e429e20a5ec29e30a5f1cb4ecd70610ff242b029a3076d8292e071a41da16e406eec1f2707dd81bad06e95bc1a077ec2971070e0ce97d01efb33f06eb1d6190e81079069c6ea3a5ac1079e81f3f6696f006ff023bb16e065a41bfb073945b192a95a466a750a8293406fb19ad080e9800a5d429770a5e029e00a5e4ec01e325af5290a6d02a41c6606ee3b2594e417a406ea1e94297f06ea41f3bba8c96b04cd0207f951edaf92904b4480f901bf80029750a5d9c9ceb41c636be178ec6f94b04297c07dbc1ba66e906d8c1cba073810915fc1be742500296f0a59c29700a5c429ba0a5cc29bb0a5d023d90a6bc2907072a4b073b01f67077cc28bd074fc1f36070cc2d41db200296e0a5bc29700a6e429720a6e829737243aa62946d42f3b407ec05943d43d8297a07bc41dad06cacdd429257fe07bf81a211429680658432d90e010700828bb077c4cd481664a5661450edbf569d798da0594d9d200296d0a6dc29b8722070f41cba0a6b0285906e42c10648c1ca506588de0e8d28c3d1abc00a5b04811ac18b43300029690a5a829b40a5b429b50a5b85e41f930f10a5d01c6f06cdc2920ecb6549041ef80a5882330077b01c6807a8c28b6072c41b35141bed0029b30a5b1bf6597a52c107b12147e069d9bd81caf5220c00a594293d0a59829670a5a029b00a5a429b10a5a9bece841f7c5fe078a42f41fa70ed06ac028ae0a5c53e81ee8074f01b330a3f0193707bd419641260a4fc1c22076a049dddc1c64070e819f806f85bd5aa44a01d785212e006ef802a1d5810a39c1cad069d01c6432c0c1beb37c0863208043b03b4037e0756e50f70f91e106af41a6e0fb0029610a58829630a59029ac0a59429ad0a59819610a08419f5064b4b06bd429a142b0760a5ac296d065881b65065c419f4772076b40190c981075fc1c7a0a5c828ae5e60eb0a3bc1b750779019650730a6b81d7806f9c1ee43283220fa63453647c064c825f9075e41b2e075a000a58429aa0a58c29646f537b0a2b428fe0ed00b8735044d4193211da41b2c4761376ee87cb43a056d95dc4d4ce0029cc90133600293c0a4f4293e0a698293f0a69c29606f100feda2041da507ff11c92bc1d6406dcc9b8282c073d6a32d0e810a1944c83b4297a4ee4f0064d3197a52c10029370a4bc29380a4e829a20a4ec29a30a4f1bb4dccdac1f790a1c41aeb0a5dd106c0a4c829610a58829633b5077b028e10a5e01dea70d0a5a41efc075a96d9b9ce06db4196706ec01d6c
  | 31 => 0x400a8ac7ce4cb0c6c1237dbfec9a0400a6f429be0a6fc29e00a8a029e10a8a429e23f91429fd0f20620a79c29e80a7a41e280a1fc29ef064fc29ec0a5f029ed0a7b828fe0a2bc286b0a0a90cc1ffa0a1c50d02a2e0a8881bf1096cd9f938c29742800a8a0032995010a8a032950a0107ef000a6e429b10a6e829bb0a6f02a240a6f42a250a6f8fd5dc030a7e43b9e07ff029e50789019ec0a1ec1f360a7a429ea37707fd8cf81d650a1f02a2a0a7f82a2b09ab41efa6ac34db000a6e429ba0a6ec2a246794be07fbc296f0a5c41ff0159856ad6a800a6dc29af0a6e029b90a6e82a220a6ec2a230a6f1db4fcc1fee0a2848ec29f77029e10a78c1fef0a28d2a81ffc0a1e41e220a7a5cc01ff40a5d880a8a0a3750a8a41d631429fc4bdfe96539059dcde403fae5410a5b1887a55086415b15a70a8896998f000a6cc29ab0a6d029b50a6d829fe0a6dc29ff0a6e0fbdb80dc428b606d9c28750a1f40372a0016a70a1f97b029bc0a6f429be076d81d3e07bc02971076edaa029e40a7dc1fe65a807c881efa067be9ee5528107ea01e220a7fc29680a58000a6c429b30a6d029b53ec00eb96205c948cc29ef0a6ec1deb0a1c419e207284296e0708c1c2407fb01c260830a88400a6b829a60a6c029b10a7e429b20a6cc1f630a1c428f707fc429ba07dd8db0286f66063a2f332134f0029ad0a69429ae0a6bc29b00a7e029b10a7e429b276307e91ae829ed0e24829690a1bc29b707fc029b9076c419e0077b18a4296c0a6f829bf63f62b5a307eb1fa41fea0a2fd39429fe0a7e9be877263ee07ed4a07ed065f907bf4bf98e5c8c989c9c037195813ad54ca63a05532a4e81ba6321904bf41c2107ee850029a80a68029aa0a6ac29f30a6b029ad67c07fac29b462e07c94d98cb8cb41fb967b1000a69c29a80a6a429aa0a7c829ab0a6b1cf41af807ef8296322b6b40a79c1fe40a6cc1fbf077982869066e81dab43c073fc2966109e036150a0107eb41d3906fedbfdbf0d90cb01ef632b5f267a62c67907edeea18c6410029a40a5f029a50a69829a70a7bc29a80a7c029a973a3e007ffc1ea936206ea0907e981fe70a6c0286e07c858c261d50a410a7a18d58b4297f2f60dc754805d32a4e8175ca93a040371d0810d7532804ce0035d950107b9800a5f0297d0a5f8297f0a79c29a00a685cc8ee01982c4206cc049029a60a6a01dbb5670a198293707bdc283e0a6f429ae0a5d81f7236407c817e0293b0a6b4292b07f069dd033e5fa57207dec1fb91c86704b40a7a81ee907d997a11bc29ee0708ceb5bd5bc8ce8edc1c22073b109d6ac1bf343100297b0a5f0297d0a5f829e60a5fc29e70a680edc1fbd0650a6ec2c056c1b2f0a69829a707bf81cb5076e818e307cf429bc07cac29750076434041f42ec1a2d
  | 32 => 0x42a310a8c9f8d1a4297d0718c1ba87740cb6428041a41901cfe07d8019e021606fe959029af0a189a811c9dc02879643b91b04a8697590a810a0d18ae4c681d64e93b043f000a89c2a280a8a42a720a8ac2a2c7bd4631a3082a6713c0ac06b0a9b41c3d4c7b8a8429ad070981cf90a8e040a6b01bf553f4bf67b46d76b0a6ac19a5066fd1d51e000a8982a270a8a9ef06882a6613b0ab06a0a9b1230a1ed2a0a8fed6a0420c00a8982a280a8a5180286d0a9d428eb0a18419a2073d91a81bf2002a240a8942a260a9b82a6f0a8a1ee56982a631380829a90709c1c22073d42a340a38c29a806db81bf153b4bb07fe8bd11a5d9c29a70668419bb4714740029fa0a88c2a240a8942a6d0a8982a277b843e079e517760a8b8293200964270429a40659cc0d9d519d5a01939065fc19b96f423d0a99818726f54f6070cc1c3a0a3b54e498cff41ca7a4d652a0400a8882a6a0a88c2a2443b63a0728c1bed382528060a81e29078a01c38070c42a640a0cc1ffc2a2071841c6423b5300029fe0a8802a210a8882a2343a06fdcd0a8a02a2a070dc2a30070c02a63065f01ffb4642a1072881c630a4fc1c3e0029fd0a7f829ff0a8802a680a8842a224390618950fa8728041df32c42020a8982a280a0e41838078a49d82a2e0a9b4292c0a5fc19621c1c2e0a984197a07fe51889fd8dc1ca006fa81ee6070f81c610a4f549418270a0c08e01c3c52d0029fb0a7f029fd0a7f829ff0a8810dc03b2e4c1240190c9014e0142a230a8941949cc02e58881a8fe96a042a29060f0f0a0d018330a9a029270a5e8193decb9219041c280a8ec1974201ff343c279071e81be4070ec2937060841c365a50029f50a7d829f70a7e029f90a98429fa431060721077b01f78142a200a8842a3b0a2f02a3a2f0061981a280a0f9ad8297a06fd01c2b3b8068b82a25060e81c2e4ad06d8037bd39076126f06f8cf50f99c8293194a810029f50a7d82a3e0a8fc28402e59081063e41b787e306dbd5060e000a7c429f20a7cc29f40a7d42a3d0a7d9e9d0b403ae58014f66dbf0b901e3b07dcc2a360a7e829fceb642190419a30a78c1f237610a88440a0942972769062e9ac029a60a5d1c0a7941bee0a3854955914e818b05e1076895841b3a7687fa0c1f41a2d26773bdafec9a0418e0062e81c2e0029ed0a7c41caa77c7681f50029ec0a7b429ee0a7bc29f00a8e029f14280a8f42e590a016f7581f6e0a8c429f70a0a01effe964319041bee0fa8758041cbb0a7e8296c0a5d428a906cd12841fab18eb0182f06d9051c1e2a3f25a81dcbfe9b0403fb25c106ed1cc898000a8c41cc1a23208f400a79029e60a8bc29e80a8c01b6123906da83dc1b680728400a796a3f71a816e5061fa97190a81
  | 33 => 0x107988c27d0a7c41c6a06ef41d3d0a9f08c9f0a7c1af168d48c1a0ab1ebc29ef067a41a234b94bc002a6a0a9ac2a6c0aad42a6e0a9bc1820073942aaa17f0ef4c1fed0ae082a7517d07607984b0aac029f0071a41bbc074f02a7b749f08c429ef6bb5a25220a280aadeb829ee067f81a224b8067a019d2ec00a9a42a6a0a9ac2a6d0aad42a6e4a50a1a018a5073902aa917e0ee481fec0ad0a2982a730a9d4297917c07ad01d4a0aabc2aba0a9ec1ea8067ac28312428712302be066d828bc0a0cc02d94c411419be363068dc021908810aac0287d63d0a2d029390a898287c0c1872079bc1e713a0072b84e41ea0072a41caf54aa01cac2a20a7faa32d52815800a9982a677fb57d070cdfd52adaf98841caa0a7f150b25d6002a640a9982a670aabc2a680aac02a697fa4a0065f029ea0a3b01cbf0c1b37009432204282b0a0b45d81bae070c55ec282316b6fc4a97f343f069067857fd10aaa018b4073a41c75064062a14e1f002aad0a9982a677f847e7af072981c7b7bb0a3c028af6ac0a3d8a8c2aa70678000a9842a620a9942a660a50aa845d83982a6b0a9b42a2e079f41ea0072d81d337bb072e02860793d82869072a000a9802a620a98c2aab0a9902aac0a9951f1fdc1f656b4071f41fe306c073f42a6c3e50aa985cc1a732b50c2070b88074c81cb8072d18e01c760a1f42f028bb0a0dc286707cec2871002a370a9882aaa0a9911eddf01b6e060c02aa47f0077ac1baa071e000a8f82a360a8fc2a600a9842aa90a9882aaa0a98dfd11e8ce5ac81c7b077a41f6307aa41cfb07f842a6a07e8c5c42a32067c81e7d0a78428747b81840a4c02063ec1c6206ec01d30063f428fe5ea06ea55d8ab5fbde8828353292b606ee4ad4ad000a8f82a3f0a9851e41c736b1071e81de810287a142aaecb6531905a9029f307ab42a3207cdc00a8ec2a3d7f107ad819f82a87b6077b1ed000aa99fc15d93b428317b32a97b5002a397ef6a306cf1ec800a8e02a390a8f02aa40a8f51d05adf9c2a7816d0bd07eec1f02a620a991ab41ea3064078bc2a7e5ad0a9a9dacac9230ccc19ec0a1b8b0a4a828750aaa47673072f01c2600dcb64041f21560061881e610a1ac32ba0a0b81ea8068c829ee0668fb1950e41079b97b400a8d42a390a8e81faf006432504be01c76071e42a3e0a98029f50a99819a1066a8499597fa4c8241002a320a8cc2a340a9f42a360a8dd1b9a991e0293e16732d0a8f02a3e07fe8287f0a99028a50a19c197f0a9ed8a029f153b5644a4071dc29e907f542b91b0772fa56c1a7cb54a0400a8c02a320a8cc1c32074801bfc6a24740a1ec4063b800a8b42a250a8b82a2f
  | 34 => 0x41f3b06085fe81820002aa50aa9c2aa80abc02aa90abc4183b06bd8193e084cdec01c29075982873075f81c2b065981e6b4419ed002aa40aa942aa60aa9c2aef0aaa02af00aaa4183a4e00a5901af406bd4193d06ae04c9ebc2ab0072a01fa92b5075f41ab7065941cf82c4081c76066d82a3b0a7e81abc3c1cbd06fbc00aa8c2a7b0aa942aa60aa9c2af406bd1cf040a39819721af060c802e608811000aa842a790aa902aa6060dc1832078d01bec7fa07aadfdc1fbf061d000a9e019360a8b0283407de000aa882aa30aa912ec183606bc0bdc1f7a3370862108041abc07aad7c002a1c9010a206091ff46b01ff0829431a041aef368a86fe4b0400a9e82a720a9f02a7d0a9f82ae60a9fc18304b6065c41aeb061d41ee54ae73507efcb8579429fd064ed9b01e2d5ec06f95fcc1ab8062941ea41b8072cdfc01fb80789988cdcc2abf07cbc1ba9377082aeb0a89819692f2060a400a9e42a7a0a9f02a7d0ab942a7e4b5071acdd01aea06ab449c2aa30aa942a30073a4aa82aab0a9bc1d3a06590bc5f942b0196b065941eb1002a780a9c02a790a9e82a7b0ab8c2a7c0ab902a7d060b92d01ffb0bc2829c2ab81ad0fd0a7842aa20aa902abe061cc193106df7b2590e41067f01ee206aac28c2aa906aa8bc5e8829e1141962075c01f7c064e01fbc7f92ec0a7e829e50c1d380a4dc1ceb071ec1a7c071a42a2e081e2a5e906f89fc01ab5062881cb021fb41e236200aaf01bfc0a9ac2a6d2ef7e30aa065a4196307abc00a9d82a780a9e82ae20a9ec182c4b206b98192f07b842aa27a106aa41d6f064dc182766806ab828ac062ec1a2a0a4002a760a9dc2a780ab802ae10a9e92c429e5072ac182c06fe42b41d67074e41bfb062ec1be006fac2e01826133fec32090400a9cc2a6b0a9d02a750a9d82abe0a9dc2abf0a9e018294af07fb5ee88e8186e064b01dad07af82882a7d1fd77e067d41b7806ba02a6007e8c1e63075b040a7d829e1064d01bbe5ab2e87b746f0c1c6506de429ff069e0293a065b01c770ab06e882933070c81bc18b90a0d41bee0af06ad64ec3b0400a9c42a720aaf02a750aaf42a760609d2b42a280a7d81dab07af01aa507fac1ae10a9ec1c70074d419f30a8f81ca70a0e42a32074c8192706aa4196a0a29c18b606eb81a2506d07b0638819a97c1c959800a9c42abc0a9d52b01d62072d01ca906b801a75072981c62074c42a2706aa000a9bc2a700a9c42aba0a9cc2a74060941d2c07fc82cc50aabc6903d180a9ec2ab522506df1023617b5b61f9081ce7078801eb27e8079e5fa81cb12a2002a700aae42a720a9cd2a8aecbbca842a7a82b931a06a2e4ca8117b002a6b0a9b02a6d0aad82a6f0a9c018214a707398207fb82bc2aab1a00f0502a7617e072842ab1077
  | 35 => 0x41cee0a2b828220acdc60a0c81cbb26b10d94330d8c28fb0a4cc28fc06df81937084c44804952ddfc43cc0061ed7f43bc3853846e43996e80520072c81be606dc000acbc18790a1b5e90a0065423043b17e87b86d818720cbacbec51000ab882ae40ab942b2d0ab9818774fd0a99c28fc06ded3d42aec0a3f828a92f30acc8506f8c7b41caf066f41d41d20ad4c68106db8994cfc1b757a10a4ed7e03a818701b42f92e9b54c93b0436d50a01002abe0aafc2ae10aca42ae2061cd3e5de0297d0738428fa0a2942b2e10333a0a3c8292a0a3cc1b75064ba92e4ca812f14b85f41270f60fb4ad7e70e9002abd0aafc2b270ab813dddd16f0c884981cf50f50a3c43e92b01b737e6064b03a000aaf02b260a191ded6ec2bc00aae42ab10aae82abb0aaf02abd0ac942abe4f50620abe47b84f8406ee428fc077cd4e02879536079d1d650ca810a2981d819ea0abf81b2b07b89c0bd072f01ff25fb0768879de7731eb1e4072988816fd71e57593a41e91e807bb17d018fe723075fbf10c4241002ab60aab82ab70aae02ab90aae82abb4f2061b5f0abd87ac4ec28f9481d73087a4183d060d8e9c28ae0a0a41ff433d06ca5a0bb6f60a2bc795c0a5e0e89dc5b1e25400aad42aad0aad82ab70aae02b200aae42aba061ad3c41e686f90abd47a84e8d0a7f828f80ab84182e06ba01c200a3f82b260a5d9d9c1da707afc1cee0a5f1dd41ff30a2d41eb9301d292c29770a9d1cf470ac9c29783e84284733fd7610a0c8fea132a4e814200a688371d0a0100dc75204d984c8fcc35d0ca01d7ec84a0400aabc2aa70aac42ab20aacc2afb0aad01d2307c9829f80aae42abb0a1c430a5c02ae1060a428adba6421904ea9cf0fcdce400aab42aa50aabc2ab00aac42ab20a3c02ab973f7ff0a1f0fe8e99ce4282a86ca94a04297a002aaf0aac139c1ce107e8c60a1e82ab77fd002aaa0aa882aad0abd42aae0abd82aaf0618139829e406fd41e3d0a3cc1d670aad81d7c0608c2971075e0182006094e98e8c1ff20a1bc2a360abf10c028a107fadccdbd81f6e060f9fe9fd800aaa42aa10aaa82aac0abd02aad0aab8183f4e5078f02ae91be0aacc2ab50608819bb06fd02abb076c9fec1d7b07388d9c40a5ac2a687310fc0dffd19c1ff1078d42aee3a57fd0abc9cbfae990e417316f4002aa70a9fc2aa80aaa42aaa0abc82aab0abcc2aac4e30a8d42af90ab9c6f04b02ab10a3a82ab30abb41aba0aae5ce5fe4cf19fc1cfb0608449028690a1f828a50a5b828ae3a33f87330fc4a80fe0fd3fb0ff0a2e01cff123002aa60a9f82af10aaa93881f6a07eac1d63060e81e32060d42aeb7f6
  | 36 => 0x4ccc197832d002b260ac9c2b280aca42b2a0adc82b2b5620a3b82b660a280da189c29f00a5e41cf30a3c01e600a3fc1c28062a41d3c6e233f0a9d0ab01cea06efc1bbd070fc506888ca41977079883d0af4cbccd0cc000ac942b260ac9c2b280aca42b710aca9584e90287f282b651aa06d0a3f81e3f653910b054e0eac5a15a81aa31060749c28ec074e82b750a5dc28ee07794c6e0079801de1070d8293a2aa0709909d4c28184b632a041bb9002b210ac882b250adb42b26071c81d20402b670a1ec2aa6092c01dbe3250789c2929074a16f8a941864002b6c06dd41cf20aab000ac802b2453b00b6545072d9486410aa881d33073f000abf02afd0abf82aff0ac802b680ac8418b20a6f028760acf08c46841901d20078d94c0b073fc90a3905802b6d0a5bc6201c676342818ac0a3d419b210e8c1b30070b82932076e41f3f06ac0df4306f9994ee46c1069e958400abf02afd2240a2901c6522d5fb06ff1706e9cde41bb10729c00abf42b650abf829660a48c2b240a4b82922469ed952816e9002af70abe02af90ad882afb0ad8c2afc062b54cc192207bfc1f21061901d3b074c01af70a5fc1f620c2b210ac8c1dea074e59c018700a6941b3f0a5901af85e1069e42b290ab918f81f64301a710a6ac1d6f06cbc2a380acf01b6707cbc2b65061c87a5bb7b24c82410e40aad41be007cbc1a7533153c0b1070bd0bc00abd42af80abe42b610abe94c4fa42a7b0abfc20a2f42ae2066ac3068f41c60068fc1d2e4bb06cb82b3a002af6062a9eb819b563f002af30abd02af60abdc2b3f0abe14bdda01e2d07cf949e1dad92c106ccc286c102afc0abf42afe06095b901cfa0a9d41b62076c4032591c1067a82abe0ad882881ce30aaa01b290a49c193606a941c2e061941b7f065883c427fd12d064dc193e6e206df800acec18a6628313b0283c3255400abbc2b3a0abcc2b3b0abd018a5076b0a0a5dc2afb077881d316685b96366e00a0ec1d6727436e0c1872069b81bb9fdc931904c841e7f061a41867002aed0abbc2af10abc94a5e9988c1a67181f3a00b6547042af60abe0ccc60a4d420abf819310a8b41b340a4e41b250a6f82b3a0a4842b311396e2070942a02f42aab4250a7002aeb0abb42aef0acdc2af05270f5081f36069b42af50abdc6fc1d24142afd32606ccc1b240a8b02b300ace41c246e14240aaa829800abac2aee0acd82aef0628149829aa06e918886073b8187a064ec28b2a7db64a041ba10a3f828ff0a4d800aba82aec0acd02aed5241334ae5fe0abd04882b2d064e6a1ae56c106c802af7064b15fc4992e1fc83d000ab982ae80aba42b310aba82b320abad4881ef00a08c1a83adc981da307ca43fc1ba04fa0a9b02af11f557e
  | 37 => 0x41cba075d45d82ae2074f85dc2b700ab901c735f7060802a260abad4941c6a17d0fdb858045e05e81e64077ec00acf42b3e0acfc2b600ad842ba9063cd5e42b7d2721e20a506214d07cd19d41ca857107580292506fdd8ac18ed5391a10aeb829b07b6075cc1dfe0a4d01dfa07cd8b88ef8ef0cf90074c16bc29b263e269070fc18e036a37637707f2310c206fac19ae360367366002ba80a4f81c7506fc400acfc2b6057707e0ad9cd92a2d50a8107b269002b390ace82b3b0acf02b3d0ae942b3e063bd5d41caa067d81d3d074e05c42b6a0619890a2cc9b86f8285e074d01c39759210a042abd0a7e8183807cbd9c01ca30abec58819ccf498018e8061f14d0182c0adf8db0297d3b408292f077e41cf7067e0af41df51829a53b70a4e8296e0a4ec1c312b75f50a5801e3e53a6396375395fa537002b370ace02b390ace82ba20acec2b3c063b55cc1de6072c9da02a210619070a2c42abc00dca87049ac6ec1f8ca02b626fc07cb59b818e6061e94c97c9690daa96e4ca81072c428a137110ae81df20c1f2e336076942938098d98d17e4de57dc296b071c80078e890a4f0add7c4ad8ac4ad400accc2b340acd42b3756f0a7e819a4077c02ab80709c28ad0a5f01c67525370634332078e4cf8293b337002b7e56e072dc1c380a7e400acc42b320acd02b350adf42b3656d086d81e5606e881df20600759c2b77074c120aad800acc02b310acc82b330adec2b340adf02b35063981ded0a2a82b702651b5078541c7b07dcd9a02929079a95917f818e0061d14b0edc5d02aef3647a95ec3028a20abcc300b92150418230c5002b2f0accd5a91076d02ab3075901d2d002b2f0acc02b780acc42b790acc95a4297a074fc28fb5610799d50ace429620a4dc29b30adc82b7e5ea6373aa076bc2a7b074c01ea562e073c41d31165341e332aa073c04dccb81ceb2ae079f616d0ca81070c01ca73682ae2af002b2b0acb02b2d0acbc2b770acc159c1c3d0a58419700a7dc28a50adac9806c01cd0074981c3c0a4901e651353303b2182071f01d2a62c079d17cc3101ca636f2fd002b2b0acb02b760acbd5981c2c281e30071ec1d29070a81c6132b0aad82932074a0292d32e0749d4a8cd4197b336330002b290ac842b2b0acb42b750acb959418360a28c1d280ac901d240a898cb8362a5f109798d9cc954a13ecb9cc9c197a079e52994ad4a800adcc2b2c0acb41ae0070f01ef83b90a9d81be1073b000aca02b290adc82b730acb158c1c29071e01d2b074987078b41c27070f81d2c328079dc2ab3074901ce50a4bc1cea0a4a81923527
  | 38 => 0x5edc297922e09dc41c2d0668c19ed3b51e357c0dae041eb147b000adfc2ba20ae8c2beb064d4197e22d1e21bbfec65390469c1be4b87ec6b04fb83fae12015781e86b41e7002b7c064c4ab81c7d06dec1aaf070a0fb5db0f88192a079c0fcd5dcfc8fb000ade82b720adf42b7e842931b041cb60a6f002e61081078b41c7a002b780af8d6cc1c25070b909d4428106eec18aa002b750add82b770ade02be00ade42be10ade8192b5b10aed4aa87e82f42ba107abd6a42906e42bbb4110a1e9fa41f202d3e81af4078c8a841c77079ec70c1dc20a7c02a3c0a5c828704663f807ca01ce00649018ee0799cf9029b2063c0297c077b429a61f1002b750addc2be00ade56c02af972d075cc1abc076a9194296b002b730adac2b740add82b770aefc2b78064a56bc1b7306ed01fbe078c028fd0aaf02b7f0abd8cd01ba60779c40729429a9076b01cbe7650649018f2464642930b05d0a4c6c1070a019e206ff81aa57623b83e3064801e663e956d3e83e2002b700ada02b730add02b75064996b01efc078b41daa0adf02bb5078f8edc296d062f1184efc1f23063ac18e9002b6f0adc02b720adcc2bbb0add16ac6941ab96e8071e81f81ab77600f307bd81b23063b91809f829660a6960ad906810a8b81da8641930b041d71654931b041d6f0abfc00adac2b630adb02b6d0adb82bb60adbc2bb70adc169c1a24071c01922061d95fc60a1c02ab40aad41e640828b0063b42b220abb82ab9681d3d06c06ad41b7006acc1d6f063f02a2b0a4b41e2c1a707bc8e071d800ada82b620adac2bb50adb82bb60adbd6981c701f80a1bc2b760abbc437b0a2bc1b7d075a42aed076801e2b083063e41a31002b6c0aed02b6e5a50aeb91901ba2069c01da2064e81cb4063e800ada02b6b0adb02bb40adb5691ef41b7c082b74067f81bf60aeb518c1b7b06e8418bc066b41da1168072cc18f91a4066b819b573906fd400ad9c2b6b0adb01d81cec0a1ec1ab106cd9ce0297d0768400ad982b680ada818fc0689c9e41e3f0788c1a220789400ad942b660ad9c2b680aec02b690aec42b6a063ed6841a82ba527a1ea0ad1c2b6f0adc02b7106de15e41970078dc1f6f062c81da9075f81d6f0addc6a56ec2964075a01d7b0769c18be0a7cc29b22380aa996f02bb60aed41e265280a7e41d790a5b42baa1aa076b1ced7e82b24076f19b81dba06380de020a59c1d7f077ac19d6ac1ae4002b650ada02bb05a00abed99daf4fd41d770670a5b41cf1075d41dac0a5b88d81bfe2382829b63b2d6812f13a353e675dafec5a054f3153a4ec1a7c542a0400acfc2b600ad842b620aea82b630aeac2b6457b7b40adfc9d079029c28b90c1901e79072a95cc1b86a8186b56c0a48548868c2ba50a1bc1ee6
  | 39 => 0x1db9ec5b04b2f0067d190e546c106aa41c360a7a8bb019630a08d8c6542c12efdc9fe5b076db94ec1fe531090400aecc2bbc0b0982bbf0b09c2be05f7301c69072ec2a63072f01c2037e075b82838073b41c6e241c72070901c660043202045065cb87519061d6e46c12eb437edb9519041b32071a000aee32d944241651b90b041b336b3002bb30aed02bfe0aedc2bff0aee040a84308041ce3072c82a3b072cc1a62071981d655b90698419ee2e5437520a050c11c400aec02bb10aec82bb30afec2bb40aff02bb55ec0afc0b948d43e1c082bbc07ba81ef406ad9fd029600adac28fc43706aa82be00a79819f5077a42b35668076bd00a4a82978073b42a23070f8c06ab000aebc2ba70aec02bb10aec82bfa0aecc2bfb0aed019655eb0afbcb908d03ddb0aeec1ef306ad5fcc293f0ada81be206aa42bbf0a79419f4077a02b340ada199c6ac1dae0bc0779428263c1bbf0a4a429776f60abf42a220a5e4b286e5b9c18a3064fd6ac2a7b181e70079b0196e430101c3d06880206aacec8288facfc42a8ee1ac0cd0ee4ec0ef000aebc2bb00afe82bb35f40accc1ee806cb41dad071e02edd9d0b4ccc1eea0863108042b0ccc00ae902bad0aeb82bf70aec02bf80aec41962073a4dbc1a6f07cdc2a3407b982b630a7fc1c64433067c41de52bf06e2e1077f01c664a01a86e4086d8193c5a80718c306aa01ce53e842b5f207ba01d7a0ab0b066a768002baf0afdc1c640a9075bc2a10a800aeac2bac0aeb42bf50aeb82bf60aebc2a6a0a8c8407bb87d41dae2bf0aee81cbc0a78029720adb41c62061f81c6406ef82a76065a50ac3071841c630a8873c91b04298ea800aea81c35071c81ce106c9d7b800aea02bf20afcd78c1c35067e01ba70a8bc6a01aa306ea19f05d400ae982ba70aea02baa0afc82bab5e26bf1f1062c91e81f7d0acac2bb1076942cc1dbc0a5b8ee15a42901c3e068f01c3d067dccac1c3306a89095ddc19a51079c1e630e31e01e5577062c46cc00ae942ba70aea42bf10aea97841f7c0acac2bb00b2076ec296d3b77fa1019f20c1e620729cfcc21f04795681bf070f47915d819f6062c06c800ae942ba60ae9c2bef0aea02bf00aea42a2c0a6f02b296a55ea401da37730770aa07ba0296c775076f41a3a0bb002bef5bf06edc8c41ce5070ec1a3907ccc1e641e6067d02d0fec18af002ba20afb42ba60afb82ba75be0a3b81ebc0a3f01de47f70a5e42bae429072fc297b062d419ef067cc2f42cc1a3b2301ed1e51ee1471800ae842b790ae8c2ba40afb02ba50afb42ba6064dd6f41938073b5fd41fec07de01b200ae076dc2bac0a399bb0ecddcd1c81920064c829780ac910a21d64c6c1287067c46078d41e3d
  | 40 => 0x1074c42ab90aae81d32072841db4071c41ef2077901c730b1c81bfd073801a75064edc5309041a630a3c01c01af1002c320b1e81a60237076d02a71002c2f0b0c02c310b1e42c320b1e82c33067901fc1d03074b82c390aad81d2f0a991ec4d842ab8077841f72069e418650e9edc6519041e620a4842b7b002c240b0b42c2f0b1dc2c300b1e02c3166807d072e81c950b0e02a6206c9820acc01d81b02c250a2a42ae4068fc29207a50ade828360a4841e6106bd41b41a42a36002c2b0b0b02c2e0b1d82c2f0b1dc2c3007c0abf58fc1f6f0b0d41d2b0b0dc2ab3074b028bd076f81bf50a9a05945079f832194e01748653a044082c6a0acd41cb906ebc1ba4002c290b0a82c2b0b1cc2c2c0b1d02c2d0790a8a98f04ac1d280aac01d29070d4e076ec1bfd0add82a65070d82a2f51572906fd800b09c2c280b1c82c2b0b1cc2c2c07807b901c77071a41c610a1c02bbe0add41c25070d400b09c2c280b1c42c2a0b1c82c2b066f01dd2942c3206fe572c2c670aef41e60342b3200b5435049c81b74070fc2876a8db64a041b6e72a071d13d41971063e2a12e4ec1065f03610ca01065f763ad928174506e80032d94c16019afec6f95b0509b63b19281074d800aff42bff0b0842c690b0881bbe12c7231ee0b0a01cf47f86fe1b86e10aef018f2063cc00aff42bfe0affc2c670b0802c680b0841b43fd8c01cfc0aa901cfd070a432d94e01075f81dae0ada430a8e01bef070a41be91dbf000afec2bfe0aec41e342674400afe42bfa0aff02c640aff42c650aff81a81e2e62d128073e41cfa06fb82b670b0fc1dac06fbc2b250a8d81bf00b0e81c2706fc400afe02bf90afe82bfb0b18c2bfc0b1902bfd069531072bc32a10a0162b747073dc2c23073e02a2d074a01daa07cec2bf10a8d0aac1e2ca8b643a042b640a3a81c240a1cc1802ae80ac882c3706fbba595064106fcdbd81eb206f8c247406fa01be906fb01beb002bf50afdc2c3f0afe02c600afe41941da162883b642a056881cf3073d01be9327540a041da50a8bc00afc82c3c0afd42c3d0afd98b41881c3a071fd7073c42bfd073c82a270a9dc1b7c076902b3f3d4cae46c10749e90ae46c11029f90ee1314ec1779068841c30382837002bed0afbc2bf00b0e02bf10b0e42bf20668d8a5e071ed30fc06ec01c360a9d42a230b0cc1c7807cc61d2d4ec1242a2106dc81c7d06e97a54c86416f1db6e95b0418f7122063a8197a5f407aff2dba56c106da11986e818b7a4cb53a06132d4e8106dd8ec76bad9281063a3adbe56c1002be50af982c2f0afa02c300afa588156f93840a0fdbe828710afc02a6c182a7c067dc19672f00af882ae006cb83070e8bcc28272f41c82400aeec2be40af942be60b0b82be70b0bc2be85ff518a428b8077e11881f27070b0a0afbc2a6b0a1c01b3e075c02abf071d02bbc06cb6a2d90a810af80283d732
  | 41 => 0x10abec193e4ef0abfc2882c6067a065c99ec2b01bff0ab002c6f0b19c2c700b1c42c720b2e82c730b2ec2c746ab0e00aa982a6a0b0a82c6a075bc2c7a0abdc2af8075c02aa70b1a42af90788818e40a6d82c2906aac2b7f0afc81bb537707a841e6f0b1fc2c2f0fca748042b30065b818e50abe4197b0a7f1dd018720a4681cfd6400b1b42c650b1b82c6f0b1c02cb80b1c42cb90b1c82f81da60aa902c2806ac42c780abd42aa56330ac942a6a0abdd3b14f82dd7942c27073f81be806fcc2aba67b0b1f42c2d631002c6c0b1b42c6e0b1bc2cb70b1c02c7117b7c30b1d81a7d0b2c801d90c8107a8028fd0aab41cfe07abc8942af00ac8c1da46dd07ed4df828ae46c0b50640acf42cac0addc00b1b42cb50b1b82c6f7420b1d82aac0b1901cb357a07eb82e01cfd002c6b0b1b02cb40b2d5a942e9c0abc41aad070b01cf4301cfa07f09ca9abc4076898ec1aba002c680b2cc2c6c0b2d02c6d6a40b906f9c1caa0adac5dc4072e01d3b076d02cae12307c94dc0207a841e7a0aad42cad06fb81da106f8d39c00b1a02cb20b2cc19fd0b8072a41f41aab142aef072dc1cf20abc41fc286007cf019f7002c660b19c2c680b2c42c6a0b2c82c6b067f1a882dc8ddab1db02c700b1c42aee0abbc1dc1eec075fc19730abc01fc2cab079981e780b1d81e7f065982c2647a0d98819a877e0a4c82aad0a4e9ab400b1942c660b19c2c680b2c02c690b2c42c6a067eda842d81fa9062a429f527b0b0801ca707b602c6f0abb42aee0b1d42c29079f82bfd072d5dac1aa9541a24065c81cf00c196506f902c252366ab076075f81eeba7cb53a041ab563607d47866006699df029300aaac29386ab002c640b2b82caf067e59fc2d01e41aa73760abac1cee0b0841e81ec1f3863f0c1ab4075f13881bbe0a43208042c230cfb000b1842c620b18c2cac0b1942cad0b1999f42c98cc1ce10774b20b1b42ae9a4db63a041efd76607cb82bfe3ea7610fdcba8042c200a5bc1bba0af88fd8fdc00b0f82c360b0fc2c600b1842ca90b1882caa0b18d9e82bc1b350ad89dd028b907dc428eb442ae77ad06ef41ca41f838588dc41bf9067841c7f07e0a80af8428bb0abd41ba413d0affcd98507e882a74079dc1ca306abc80a21828403fb1541067f03fb26201ec962190400b0e82c320b0ec2c3c0b2942c3e0b2982c3f6760ab0f506efc2b3e7700a2d42902c650ab881e9ea41bb9066f42af10abc82ae4069b42bfb0b1fc1aab072c01e6c078e81e73101fbf94c8241cb9fe5b041ec19680a0c528000b0e02ca20b28c19ed6730a836a3e10a1068d81dc29e40a2d36e7f96c1071dc2ae9fe53219042bb8cb6e53b041f290678d8c3fb1442414a4b62c51b0400b0c42c320b0cc2c7c0b0d42c7d0b0d819e70a207bb83
  | 42 => 0x10b2942cb40acc8ef42b350a5c82bfc3f2002caa0b2ac2cf40b2b42cf50b2b83e90fdbbc1964076a42b31076a82bc5078f01cb70ab9800b2a02ca90b2a82cf30b2b02cf40b2b43e42971073a82f82c6a0b2c81da80b2d02b30076a41cf87ae0b2e801950d41078e81f640a7b8ee82ae93ef0aaa42a2a0afe42ae40b0d82ae30acc81f9414197b061f42c66081eeb36a072b0292b071e59bc64a06ed47e071ecdbd6ec00b2982ca80b3c42caa0b3c82cab068f1b883ddeb028e90a1f5ef8fb01a36071e018ff0a5c09ddbb02dd952e46c1062072ccda82bf367f87cb53a059fc18be002cee0b29c2cef0b2a01a390f40acac1cb00afc41ee707fc5eeccac1a33060fc00b2882ced0b2982cee0b29c1a380f326c076942a250b2b02cae0aca81e6d067ec2cb40afd01e250b0c41ef50acb42ce807ac818ec079c01aad07b98292666a36b060e4a4e3142cc00b2842c790b2882ca40b3b02ced0f20b38900afa8ac118821430b77a7002ceb0b2902ca54620aeb01d330adc800b1fc2ca00b2882cea0b28c2ca4068d5aec3c02bb50a798e2830b0dc2c240afd42caa2ae073842ba20b50b1841e7e0b3944e81d72060a84063d0e9d3d01d2d0b3901af0060e01e7f07ac59c41eb86990a58829690adac1a2f4e7066e81f74066e474e00dcb538042bc00b2842ca2074b41d2e0b2a41d2f076b800b1f02c7d0b1f82c7f0b39c2ca00b3a02ca1068c83b41cbe0adfc2c82c3e0a9f944630b2982ca70b2a02b24073b01de80b0d0aac2cae0b0e81f3913706fa418f1093edb881bf70a4fc1c220b0f42ae96aa42607ad42b680a59819b7068b13901f71066d92f400b1f42c7e0b3982ca0068c43b09ac2b0aa829e70a4a01bf9076d04d82c79067d42ce4064841bf14f0061c4196f0b0e91945060c040a3d17881aa6067a0db419f44b7067db193a4ec14ad060c41da7ecbf95b0418e3002c7a0a2ed3e41e660769400b1e42ce26f52682320b1076a000b1d82c770b1e02c790b3842c7a0b3882c7b6b20e70aab418690b0ec50aab8293f0ade42b0ef81de277c0a7e420b2dc2ba20b2f080aab02cbb0ab8c4002c750b1dc2c780b3802c790b3842c7a0e60b1fc2ca10abf42ca70af9c2c240ac8032994e010acd8186a0b0cc00b1cc2c740b1d42c760b2f82c770b2fc2c780e40aea42aaa0add82a41bf90b1f41d730b1fd9cc2aab076fdde41bee0b2942c214f20b2e41bf10ad9c1be00b2f02c71061a42b350b0c800b1c82c730b1d02c750b2f42c760b2f82c77068a1ab838c70b1f02c7e0abe82aa9060f42c2d0a4901bfd0abf031d94e010aaa41dc998c942c6b0b0ac30ae9c2aa70b2d856370aca42a6e065fb71fa5ac10ba5615ec0ad881981a2006efd6a41e81d277a8065c01dfd
  | 43 => 0x1101de872c0f7082c340a4bc3f1fb0adc19f3062ac18c19e60aec82ca6066e828c2f429b23ab72d068a1b801d2b6e26e106cddb9000b3942ce60b39c2ce80b4c02ce90b4c42cea069ec4d829b90adcc2b6b0a8b12c82cef07b801de50adb41de672c0b3d02ce17c02dd8dc14a40b2881e770adbd0952ac28b412d0ae99df1bc5ff1f95b8018b34f812f4b36028c00b38c2d2e0b39c2d2f0b3a04d01f7f07e801d3307e9c1d2507ed0292c0b0c400b3882ce30b3902d2d0b3982d2e0b39c4cc4884b03064dc1af50a4fc1b2f0a6d820b0c1fe01bab0779000b3842ce20b38c2ce40b4b02ce50b4b42ce6132062b02c7c082ceb0ada41d293bc0adac2cf10b294dd42c7b0b28419e1067b9f9c18e50f70ad0b2982b000b3802cb80b3842ce20b38c2d2b0b3902d2c0b395bf04c41bc90b2ec2cea0b3b0bbc20af902cf2065e9fd818ad12a064841ca706bf4297f072a02d21142d260720b4a14d42cbd0b4942b780b4a42cbe0ae8818b40b1fc18b5062d82ac18e40ac002cbf0b2dc2ce00b3882d2a0b38c2d2b0b3901a756fb1300a5f41bb62ee0b3a41dbf0b3a82ceb0ad9c2b68077801c260b3c42b69079c81d360a4ec1afb1c2bef062b04a419200ff4f10b1881b2f0a4f01afc0a5f81af20a6cc2d200b0b440a6d02d250add8296c53406af44802d27061d01de20dcb628042068dc1ae907bdc2b2206ba01b620f30729c2a42d230aba01f360aa0add81928062b018e2070d18941ca02b63b0061d4ec819400b2f42cb50b2f82ce00b4a02ce10b4a42ce2069cdbe44b81f3807aac297b0b2e02ce90ad942b663f0071c01aa70ada02b67127063f82a6b0a69c293a06be8297c073f81a6d0a6c42cfe0b1801fb20b0ac20b2981c7f0a6c82d230b2b82b740a5a82b760b2ec2b750b4881b6852506b9c19f70a8063942a400b2f42d270b3802d280b387950c86410a4e0293edb9e54b0429ae0a4f82c28002cb90b2e82cbb0b4902cbd0b2f81a6f06de8fb05d01fb207e8c1f6e3fa06b842cff075b02cfa0a4e42938002cb90b48c2cbc0b4902cbd129063067601db80b3902b60076e510a5dd2079aea2e54e810a48029fe0b0941efb0abe429ab3ce08fa81ba60b1002cb60b2dc2d210b2e82d220b2ec49c2a660840b3801db60acf81db70a8e42c28078e41e690b3f02b610abcc2af8073902ab80e20abc94002cb50b2b42cb60b4802cb90b4842cba126068d5ef0ff460a6a44076d41db60aab5946502c1181e670a290282207df81ca21cee81caa0a9f4824a002cb30b2ac2cb40b3f82cb70b3fc2cb81240a69f6e61da41cb65419042a61076c42b39076c83f41cbf0b1bc1e640abb81ba00a284fe4036e5141071f8025904c100b983204ed01ca40a9dcc9d44281edb4109061d6d06c1002caa0b2882cf50b2b82cf60fb07c941e78
  | 44 => 0x41e2806ff81bb70b2c01f3d0da85380436a10e010b380a0b3d002e54441009510306ea544241edcb519041eb50db802d686b80b2d819330a9982bf60a0f02c610afdff72d06410b39c19340b2b82ce5425066c908c00b49c2d2a121076d432a552012bf066c02ce3002d230b3ec2d240b4942d260b5b82d270b5bc2d2873f174342c390b09c1881ff507d9c1f3c0b3f82d2d0b4bc2bab3a1061c818fd0aec44e01f760b2c428f6072a42d690b2982d20862b91b042ceb0b3c82b666b3073aeea19464107de42bb40a0f429b007abc29bf6ba002d200b3e02d210b48c2d6b0b4902d6c06ad9cf05c4a07fa41fbc07ef429f5082cfb0b4a82ba92c28250b28c1d7007f841fe47828b3075d01a79075dc1a76141f740b3a41ba90a6bc2bb3002d200b4882d6a0b48c2d6b0b4905c0906fa029f4077fc2ba70aea01e20281d6306cc9d0aea41b6f07ac81d7cb87ec5b042b38082ce207cdd5981a2c002cfd0b3d42d200b5a02d2173916e1c28610a5f41ba16260a7c81fe707ee41fba07fa5b202d620b2802c2107390186f07a881ce50e30c00b3f02cf40b3f42cff0b4802d2106ac85b46063a42aa90acfc2d280a2bc29b6069d42b36069c81aac07dd01ba6073959ec00b3ec2cf30b3f82cff0b4801ab173716c15890cc57d81caf6830b3d82d250b49c2b310718c28ae0b0c42d610b4b44c01c65069d0296f0b3e02d6306f981a750b3e41c71069d81e6606f9c1d7006c98cb82b25062a95ced93b0ec1002cf10b5911ac2978b95ec4b041c6b002cf70b3e02cf90b5882cfb0b58c2cfc06ab45a01bb842a077dc2b7f077e01ff007ed01d3707aa81bb00a6dc3ac3a029eb06f802c65002cf60b3b82cf90b3e82cfb06ab0196b3d50655c18e300db98004f0a0e42cb006d883fb662013c7077d82482c620a7a400b3cc2cf40b4f82cf70b4fc2cf806aa459029e70ae85407ea01fb00b3f41df30adec2b7c077d3b659464106dec1f36074e828e206eac1ae807ecfb259464107a902b7c076901fb507694cd04e7fb1946410641740af175a4d963a04cedbac40609c00b3b82cef0b3c02d390b3c82d3a0b3cc4fdcd018247ed0b3f81da107c9c60b3e01ee9077b82b76077bdbd52ec29e24ae07a841b7e735137282b7911e9ba5944241fe9651904180c982adaf52ec00b3b02ced0b3b82d360b4dc1aa17ec0a6fc2ca70a0941abd0608c19a57310f1edb6519044dc1ca26e6782ac2a400b3a42cea0b3ac2d340b3b42d350b3b81a7f72513a0b0dc3e82cf90b2b42aff0b3cc2b710a4c82b730ff7ef2ba067d818ae066067a42bb50b2a419bd0a60e00a6d4eb9cc01a2b6e3074b9b95b901b3a6e7002ce80b3802ce90b3a82d330b3b02d340b3b41a7e724139064f491c2c310b3c82b7006cd41d3000db842052a02b711c2cf70b2ac2afd075e81f200fed848050d92a0282b
  | 45 => 0x44dc2a730ada81db3067a41db537706aec193b066b029bb10506ab000b4fc2d370b5802d620b6a82d630b6ac2d6406bd46c01a42942d250b18c1f82bf20a8d01802d6a0b5ac2be7ba7e54b0418ad0a3c429bb78282c0b3fc1ab707ec44d4282206ae419e7066a829b9ecb951907fb25464106aa000b4ec2d330b6982b7f301deb062a82d360b4e02c2b06de02da10b3f02d21002d3a0b4c82d3b0b4f02d3d0b6942d3e0b6982d3f06bc1dd86ac19019270b0f870b4d42b7d0b5982be20a3b418a9076c42ab70af901ab30728450add01ab00a7e02c240b3ec1aea07eb42c26081be40b4cc1dea102bee06ddc2d7f0c2bed0b481a0b68019390b4dc00b4e42d310b4e82d3b0b4f02da40b4f42da50b4f81aef7751aa0630b5e82aa03ab06498197f0b4d01e390adf02c360b5942be10af882c38078e81ebc0e50a3b02c23067ac2ab60af8c1eec0b1cc1ab2068b82b7306dd41aaf06ba42c6907eb01e3406f8c2cbc0b3a82a2806594e0b385ae02cee0a1b90e144360659c19e50b3e000b4e02d300b4e42d3a0b4ec2da30b4f02da40b4f41aee774062077a018a70a68c1c3e0649430b4cc2b7b0b5901b750af8828eb0a9a019ea0adc81ab10b2ec1ae806ab81be2082cf7067915442bf00b4841ab26ae0b4d429b20b5f82bf6002d370b4bc2d3a0b6882bf90779c2cf20b4c82b7b06dd0a0b4d02d7d2c2bf534bc800b4d82d2e0b4dc2d380b4e42da10b4e82da20b4ec1aec0606350648c29a10db9538041c7c0b4c02b780b5842bec0a3a02bbf0b09419e706ab82b6f06aac1ae507ea01bbf182a24542bf70b5d82be80b3d01de53819e14800b4d02d2c0b4d42d360b4dc2d7f0b4e02da00b4e41aea1a5798cc1921082c380addc2d600aef028e76419e60aef81aad0afac2b6e06aa81ae407e9c1bbe6b30a88d40b5d42be70779029e33510afd819e00b3cc00b4cc2d2b0b4d02d350b4d82d7e0b4dc2d7f0b4e01ae976f1a47419200b0dc2d2e0b4f41e330add82d3f0aeec2bbc078d028e6062882d650aac02bbd07b981aac0adb41b6f06aa41ae30b18c1fa6070901bbd0b2d81f63442ce80b3f020a7882be64c40b08c2cf40b3e42d740b3882a720a7b82cbb002d320b4a82d330b4d02d350b5f42d360b5f82d3706ba068dc0a7c02bfc0b3b42d2c063fc406284297d0b4b42d3c0add42c2f0b4f82bbb0b0c428e50af942bbc0b59019e40aabc1aab0065211042b6b068981aa70b3981ae107e901e2c070881bbb441f611836a18e010b0802cf10b3d82d710b2fc193c0a9bc28650b1a82cb82d0bc193e42d0b3bc19bc002d2f0b49c2d300b4c42d320b5e82d330b5ec2d3406b95dac68190a7b42bf90b3a82d29063f0187e0a5e82d2a0b4e41e2f0adc82c2c0b4ec2bb80b0b81e3000986470428e10aee02d60067802aab07b86610c864106a982b67068881b6906a8c1abd0b0f41fa0
  | 46 => 0x10a50a2b829f6066f019ed2fe071c82da70b08c1d36063b41b2a063c82c25fec95490419240aed01e6006ca81d386f9067ac19260ea0a6fc2d22fec41090400b5e02d700b5e42d7a0b5ec2de30b5f02de406cb9ed07a4288d1030b1f02dc2c260790b5cc2c2007b8c29e03e40779418e7066f02c2206ed4296b0aec82dbe0b3ec1b28fe96439042d740b580286c6ef065d82d7573b0b0bc2dbc070882d375bf0b4c44074e400b7842dba077881de30a7e400b5d42d6d0b5d82d780b7802d790b7841b2b7b11e607f67e0ca0b08c1d82c790b40b5c01e750aff41e7607b80282d0789419b90affc2ca506ec82baf0b3e01b250a1a81a326420b4f96f41c200b6e82c2d0b5cc2a220b6ec2ec29f83029f9002d740b5b02d760b5dc2dbf7b01e507e06ab81aa4062a84f42c780b307afc2d6f0a7d41d271600638c196e0b0ac2aa40b0b42cf7065f02d3d0b59400b5cc2d6b0b5d02d760b6f82d770b6fc2d787af1e407d0a1e02c3d0b4b82c770b2663202d6e0afec2bfc06f9c1ebe0aff43b41be3069882bf40b4b430b5c019720b5c41a6c069842d330b4dc1bf70b6e02c2b73906fd41aa00b0981a75ec86519042d62002d710b5a42d720b5cc2d740b6f02d750b5d81b277ad07b07e981b3c0728c2d7f0b0182bff0b5b02d7b0b39c2d2f0aeac1ebc0a5911b02db712706c842bf60b3d02dc1dba0789321b952c1da8e54b06e1f952c10ca8438041a6d068ec1a6f0b4f82c3c0b4d82c3d06fbc2d2e0b4cc00b5b02d640b5b42d6f0b6dc2d700b5c5ea06f41d81b770a0f8297507ec01fa5341d330b1c02ac2d670b5d82d770b5e02bf506ea18a82a610afe828b00b5941bee074d02d7e0b1f02cfa061d02c200b08c2cef0b6c42d350b091bac1d35081a3f0b0b819f50b4ac19f40b6d42db40b6c82db00b20a7bcf076e019b8002d6b0b58c2d6d0b5b82db60b5bc2d707a71bc075062841bed06d0b1bc2a82bf9077ec2d7606ba44062e818bd0a4f81ba80b6c42cee0b6bc2c429ea0a7b8e0a7bc1db70b28f2e7952c106df818f406be44e01e30ec9f54b041db3063d400b5a02d600b5a82d6b0b6cc2d6c0b5b41afe7a41b907206abc187e0a7d50bc2c6c0a7072bc03ae54c107f94df40190c9c1073e82a7a3330b5902d72062d41cae076f42d780a4d82b7c0b3a42aad07ac41cb0063ec2dae0b2d02d3f1dab41cbc06fa031a70778cec82b70076a803fa554106d8c4c42a0297e062e41d2733d063f10e43b000b5902d3c0b59c2daf1b506e063cc2c680a33730818b3064f96f880688418f50afec18fb12d0b4943ac4c018b8065a018a7436332002dae1b406bc803b2d88106906d801b3300c53230400b4e02d610b58c2dab0b5902dac0b5941af61b106a0afcc1aad0a5a41f790610b1901fc2d6b0b5b02be80a6f41ab96eb0a2902d390a0b86076802e81dad061a01801be1081fb3
  | 47 => 0x11b65711029f90b0fcba82c3a0b7c42d260b2cc7982d720afa82d6a13176e062d8e841b600b7d82ca406af419af0b6b82da006ac01a7e0b5c01ab27be00ba745047ac2c63074d42df4074a9fa87801d2d1e11ea7b9074f87a000b6b82da60b6bc2db00b6c42df90b6c82dfa0b6cc1b647ea1ff0b8072d1bfc197b0750b5cc2cfc0b6a42cf70b6e02bf10b2ac2dba0b0d82cad56f0a5842cb1082c6f069802c3806c9dc842def7640b491bcc2be806c904bc2af706cf828210b7d1da01c382e84300a30afc82cb40b5b41a3a42e6f70b189bd42df30b1d800b6b42da50b6b82daf0b6c02df80b6c42df91fe0b70a7d82b82da80afc02c350b80a9d81def1e30b5bc2c370b5ac1dfd062cc506ae840b5b82c7d0c20b59c2b2a7bf0acac1a7b441aa677d002dac0b6bc2df70b6c02df80b6c41b621fd0b1ec2c760b5c42c3b0b6e02c34061fc2a751e20b0dc1fff06c9418b2438067e01b220aca800b6ac2da30b6b02dae0b7d82daf0b7dc2db006d847f02d428be4f3102db70b0cc1d660a4f81b2f0b0d41b240a6901b2606cec1ffe075a42a7a07c002dab0b7d42dae0b7d82daf1fb0b413607aa82c3207aac2d419f0124076dc1f3d129076bc1d7c002da90b6a82dac0b7d02dad0b7d42dae06cfc7e82cc40aa0c1ea90b0c41eaa0b407ff019ef123076d81f3c0a4f01b2206c902128076b81d7b002a6c4f64a106cdc00b6a82df20b7cc7e02a65133082c2f0b0c8484b06f0ac9400b6982d7e0b6a42daa1f70b6842db00b4dc2cb70b3e02d2e7bc0a9841b82a64002da50b5f42da60b6a02df00b6a42df10b6a81b3b1f60af0b2a43902cf306c0b6802db10b0b418f40a4e0298e0b0bc1afe0a1cc2de60abb01cf80aefc29ed00b9545042b41b34181c260b0dc40a7fc2a6b067d803f2e88106cc8287806f902068079a41afe064bc1ff60740b4d02a6b0b1cdee42d640b4ac00b68c2da50b7b42dee7be1f30ac076802c2a0b0ac2b42d600a18c197c063d01de30a1982d250b58c29e70b4a8a002da10b6882da40b7b02ded1f20a2982c6b142c2906fd41a70082c2b0b4ec00b6802d780b6842da20b68c2deb0b6902dec1f10aa0b5ec2daa0b0a02ac2d3e0b0ac197a3c19ef0b4c42a680abf9ed82d280b585eb42c706f87700b1bdd901aa2069b800b5fc2d770b6802da10b6882dea0b68c2deb7bb1f00a90a7f02a22067802d7a0b6a42c270a9cc2b77065e42c290a5c82c360b4882d600b5a050a2902a3d0b1a42d390c1bf3069b82c2a6f50b0e019ee069fc1a6d06a842d700b0c41a6fdcbfe4b0429b0002d7d0b6802de80b6842de90b6887b829c2c3f0b69c2da90b0942a02d3c0b6bc2a6c068945d04a81a26eba65490419e8002d7b0b5cc2d7c0b5f82de60b5fc2de70b6801b317b71ec
  | 48 => 0x400b6e02db00b6e42dba0b6ec2e230b6f02e240b6f48a43883082d210b7882bfb0b78c2c600e30aab02c660b5d02ca20b1882d760a8d42de70b4882ca50b5c829a80b1e81ab106ce82b3506a982d780adfdf942c637767e606b95ffc1aba7ea7f3078942d2a0a3d019ab0b7e41d3e0b39000b6dc2daf0b6e02dba0b8882dbb0b88c2dbc06db48a038420b4802de10b7882c3f068b03882aab0b1942c610b5d419b1067ec19fd0a8d01ffb0afc429a75780a9e81f2206d9c287b73c0adf9f902ca40b18828740aaf01af27fe0a2b17e15941ed4941af10a3cc2d295ff0b7e1f944e01d3d002db60b6b82db70b6e42e210b6e82e220b6ec1b6c7f22270e00b49121830b3fc2de00afe42de10b7882c3e0e10b72829ff2f00a9dc1d710b18019fa06ce819fc0b7dc2d6d0b4b02cb91ec0b5e02bf057766107ae04dc1ea90aaec18bc06d982dfc0b2a82db40afe82da60a2acf847b81d35082dfb07ed81fe85fe0b2881af106bc04f97dc4cc79c00b6d82db80b8802db90b8842dba2260aedc2cb83e40f6074cc2c6d0b7802d6d0aae97d958c2bef074c02b41d3b0b1a1f8c1917f41aef002db40b6b02db50b6dc2dff0b6e02e200b6e41b6a7f02250be0b4890102cfd0b6f82de00b0f02fc2d480a7f42de6077842c3f0a09c2967067e019fa0b7d42d6b0ab9c1df60b2dc7a82d7607bfc1b2d57507ad84d41e27078902ab9062e81fed06ca81d2106cbd1802c215e70b1a01d3a0b7e41d2f0c2064f84e81ee1079e95881a25002dfe0b6dc2dff0b6e01b692240bd0a6f41b2007fb0293e1ea0b6fc2c3b0be064b01b2c077ec19f9065a01d3207df87ac1b625ba1b50a3f41eeb1b607bb06c9bb06c400b6c82dfd0b6d82dfe0b6dc1b682231ee06bfc18b87707ed0b6f02dbe06cac78c1eeb0b7902dfa6eb1381b01b21b1002db10b6a42db20b6d02dfc0b6d42dfd0b6d81b677ed2220bb065f02c7b0b5b040b3fcd082cfa0b6ec2dbc0b6f42c390bc1b75721429fa0b0f06a02de30b0ec29640b7c82d270b2d079c2d7307bf02c73068e81b2a13276f062dc1fea0b5c01aa60b7dc1cfe066b01df90aff81a3906a9c2c65074dc2dfa1ed0b7d81d2c7ec07ba81d2f6ea1b11af1b0002db00b6a02db10b6c82db30b7ec2db40b7f02db506d99fb08842e82a6e065ec2d6b0c2cfe302cf90b6e82dbb0b6f02c380bb
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 49 500 49 0 start).last = true :=
  by decide +kernel

end CC8

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 assumption11 assumption12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 49 500 49 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert assumption12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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


-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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

def pins (c0 c1 : Bool) : List Clause :=
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, false), (3038, false)],
   [(1385, false)],
   [(1930, false)],
   [(1110, c0)],
   [(564, c1)]]

def premise (pins : List Clause) (code : Nat) : Clause :=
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

theorem premise_sat {pins : List Clause} {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise pins code) := by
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
def inner (pins : List Clause) : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner pins f t s'
            | some c => inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise pins (Nat.land s' 268435455))
              inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner pins f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (pins : List Clause) (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner pins F t (blk j)
       cond (Nat.beq t'.n 0) (outer pins blk NB F f (j + 1) t') (outer pins blk NB F f (j + 1) t'))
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

theorem inner_ok {pins : List Clause} {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) :
    ∀ f t s, St.ok g t → St.ok g (inner pins f t s) := by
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

theorem outer_ok {pins : List Clause} {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer pins blk NB F f j t) := by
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
      cases Nat.beq (inner pins F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {pins : List Clause} {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer pins blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer pins blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blocks0 : Nat → Nat
  | 0 => 0x11260e7301f9d6a50e81005c85cc7986cc5d46d079e597f12c1005321104014c84c1fc43219041d94c601965f43b0659710ec11a2301c0f0085324056005a46a45ac6a85b06ac6b84f21f6e5a8107a16d0dca758047fc9654907aebf26c1edbfc9b042843b6ea201ba7dc6b0401610f61621b41a11631b51a21641a31b6a87c96b046944ce1da50ec10e40b907100976500458c59059990fc0dca8580401d90c01070fedc94907fb7242410bb07000ca943069f250e810ba7538042e9d0e0185a943a042e9cca019753219069d3246c1085320804c9d90681327410a05907242c1004b45b44bc6843f05b84c05bc6886a7650c86410a81750b113112013213416fedcf94b0403659141075785bee1f65ac1b87c96b04032ea4c10dc6438040372e18140372e16010f406a0fc0ed87580402ea14815c1f21f72da81fedc929042841ba1db24ac1642c91b04707621080421484201a62c91b0616990a8185ba62a041a8016c13906c2059421d4ca01005a85ac03b6e1015f2ebe52c1fedba99041cc36e90e0116b003c44c43cc5944c83d04cc5980361d8c106a0750e000a8763043d03d43dfb5fe5ac106f0dcba88061f729a81ba7c96b050cb246c106975dc43a043b5d4a01527641a05d4aa46c1a64c91b043ae9d6010ba643807aebe5ac1004d594c0361d501edfcb8a043614ca017a16e9ce81732a91b0400bb0fb12f0aa0fc0be0fd1301375d0ca4c6c1432921b0448b2ea48641cba9319042f42fc3ea597252c1875a92b061d6a4ec10f91203ed97252c11c48048801d4c801123404821ee99681ba6c94b04180361cca01261f7196813c7002b43b41f036194e010f187b653a07b63e5ac10f50ed87380594b246c187dc96a048003983e839c3a03ef250c864100cba67041d160f2cba910904032a44c1fcba919043cbfb724641edfcb6a043b9977252810ed6538043a8007c443bc2f01f83c01ac2f41fc2f83c7fb72c241fedcb1907fb72e641fedcba907b72e1e41fedcb49041ec1a81f01f81ae1f2e5a8100cba80041a8189200dca840428c1a81ace9873219061e990e8115606d0ed542e81b81bc2d14a6cb94a042f02d42ec372996010bd0bca91cb0b042f42fc0000001f043802b41bc3852a94321906a532c2c10a0875943b041d02d6d0c842410a0a9cb43a0428400670b90a60680ba0a70690a80bb87a652a050cb2c6c10dca988041aa9972d2c1a95cb4b040372990187a953a042a5972e5281b943219061ea50e81a94cb1b041b81bd972d0e81fb432190403ee5141edcfb4b07b7ee5a8165dc43a043b594a010130a60735429c000027c1073541d029ffb72a6410a7edcfbab07fb729241fedca690428130043213053565950ca416259508641603721ce010dc875806e1cc86411ee90c864100ba945042821d6a52c10a100754340401d5090106200000003c1000002f041cc18000001bc107306000000cf041801cc1d21d690ec1a87b96b0402595141009654306590c8641fba95490402ea58c100753260773aea2810ca64380432a54e0187ca96a0510dc8728041b41afeea50241fba9419054ca506c107653280597290e811d94a506c15fd0c84241321940b06ea7d0ec187a932a0401880ca652804ffba65490773ae9a81015000005f05500000bf04000037c152597e52c1ba6f94b053edcf96b0432e99601ba9f94b05465ca94a0650c842410dc65280437194e01075210806594c8641652a91b041d4c8201fba9109050ca442c10000000fc1000008f0400003bc10cba98807faea4641feba949050caa46c10ca94380432e90e01f94321907aebe52c1
  | 1 => 0x11e1b95ca4b061ee54e8100998ae88d4a9caa0aec032e50c1ba9c94b047ea1d6e52c187b943a042f86d2a59506410b600980a80a84a8bfb61da4119200edc85046a449803721c811b726cedcfa9b07ea595241008e88ecab49e88f0ab88a49ec8f49f04806d03cc6fcd0ec16c23f26100c965504d0f438f0f616d4028c8ac3dc7dc3e32a5952410b4ba9dc4b072ea552410f2fedc40905506f952c41b06597106c187a952a041d94420107d951c40b05caa54681008b88bc9b88c0a887f49bc8c49c0a8c2a029160a91602330aa06f00c9653043a0fc965409045de597292c10a8edc6549043986987f01807bc1f038c4fc39c032995c10e70e806b0630b7281cf294c86410eba538043073008752404c22207b00994191caa50681ba5dc4b04032504c1fedc41904022126027426122326227523412a0a7c965419045a8010c85412240b41fa06417ac964109041ffb710c6411e10a60087324054067ba6dc4b0419c01f91fa2391fb26d1e823a1fc23b26e0f207317e06f387f87b80372e10100dcb80041cc4ac1d94820127217223f0f02390ec1211e6285b83b61ca0187a543a061ed94a81445861ee94e8110898014c808126216f26a87ba43a043f45c86f46f05cc49c5c4022f26323023123c532a91b045b45b85bc5c05c45c801ed22d1ef1f022f167122108c85c83fc7c85b851a9188dc485912c2448c720c2c01ec1ed22c1ee2601ef22e1b12661710620670fe1f11bc120341a448836194a01745944802c45b02ca997252c100a6522046942e994a01139208b449c8c83ae9ca010eba52805953246c1654c90b041c6e97252c11f772a541a04c3801e22352221e42232365469801d948811e61e80ba752805d6990e813021cc82010aa0a60dca7280431f00e60711b81f30754108047188008b87ec7f0ef965409046fcc9504281321540b07e5904241087210805ca9906810089c873a652a069d7252c10dca7380402231f01b21f11271210d87528044946abe5950641327541a0401ab1ad1ff17a1ec1ae1ed5c5104c060bd1b01c036e1cc10be1c1f8a16f244883f028c3802d83b02e04a836e9ce010ee006a07a07f05dc7a46ac7a94965a94b044b002a1d94187ba96a04296196a52c107813e5948641c965219043f01a03c03d87bcb006844d86887847d47886907d924c18c7ecc345987545c57009653504a1323f10c84241c963219047a801d8c8810075324043b8a50017b17c1bb17d1ef16a17e07430d1f5185804802b4680f16b0af078282c440ed0bb007532204021d4d41005e06e05ec3c996a50e811f10ba9438061daa52c11ba6c59597250e81
  | 2 => 0x127133a341a8bd88ec6848e0caccb0cb87fca806e1913d1a3207b4a9c8e889836994e0138823c2a423b273276247bca10dabb6be5ac12781ff36f1721611681f116e16da7dc43a045bc7d81985c003763633643773651a037e16200c84c88d84c8cdd4bc0d88c90d8cdd83b44847dccd4194cad123332632837d1b35154cb98dec8d592f1ba9c41b04c2351f923627a0dcb83804794798a8002ea0c81135220caa46c118021cc98126d08d9cd844f05e802fc33b36f2fe33d13832f007653205e00ba8750478c2e994e011621aa2c5909c48b05989a4300cdcce0ce44cc5acd88cf002f62f736933636a3372f933836b26813a32a68ad098478c5c4bf0bf86a091be1bf1f617313b26413d16326a33b3601f11321e913f00bd4bd8cd4bdcda4cd8be0cdc2f43a46c03a898038c4fc28838889cbe8bf03b3b6bf26c14130e400fedb70438911370e40fdba88044f931b10e41bf55400bc4bc8cc4bccd94cc8bd0cccd98beea6e592810a0506a4888bd4bde1f6a5a810a2edcfebb043faea201feda949046a8882ea7b12c1eba940907aea552410b30a6ec4321904025500c10b30e71ad00c9641040325504123ffedc64907fb7152410ab0b11791a2327651a042c8bd86bc2cc5d3254c864112b0ae2a30b012512d532c40b042ca9f714e810eda7280402bd2be2fd2bf2ac2fe2e02620b006a2e21f106c2f110217613906d07a0701a317b2370a717306100af0bf0cc0bf4bf8cc428840a1ca43219048d42c402ba26f2bb32d2fa32e2a92fb2fc32f2ee27013b2c5f04d828c28259690ec1a963219049d81c3e90c8641a432109044ebfb72864122d1b30e1edcfa4b050cb286c107226b27fcb9fa4b06e53286c12bc2fd2e70bf27e448cc02652b12f032427f2f12b33252abfcba94905f0096533041adfcba94090498c032e514116f2a0cba421904025d4dc1170653941b072d0c8641732941b047e501a50b30ed8718061d690ac123d201d4c4201ba9c43b061ea4c6812bc2ba2ee2b80b0b65c43b0488c9b89b597724e8106c931c40b04027e2be2a02f22bf2a12e02f3120fedc439044c0e2a22e906724acc4ec8e7b6ff12c1cba654905976d0e81edfba6a04998027827a2ec26727b2ed1ba27db87c43b07b7eea281129ba9fc4b0402742752762e82632b52772b62e1547e419c9e49ec01d94d010ea1a70dcb9680477402ea50c1cba941904a8c8c87887a03d05f18ca506c1fedb9490436e58e01009b0afcab0b808ecab4ab83a09cd500a9655051229a95321907b7ea628123b
  | 3 => 0x116033813f36c2f417000de4ee4decfb4ee8df0eecfb8e8c2a41882ac2f4df82b0ab49cc333e3f52f526f2e487dc43a04bc8abcbe403773783b73793eb3663b837a3b93ec6450bb3e41f82a937c37d23d2f30b20a538bc42d02988c87e88b4d2360a41fb1f90fb22a409903a1cca01062275069262ed9fc4b048b29f650e812790b71f31751b52221b600dcceccdd4f9cd88ed0dd8ed4af87fcf807d0bb42dc4d523632a537826c27423a2f40a61362a82f22a712207536a1aa2a900cb913049d20cae46c1341d83108f8029d4d411f700dbcf8ccf8ec0dc8ec4f90ec8ae8a84faca947f47f89e41b8afcb80036e3ae3e23af3713b03e33b32b93bb37437608ba09a4edc8d4bbc32aa2611b11b427836a00f84eb87e87ecee8b809dc036c3ac36e3e033b3ad36f3ae3e11b83b10b02b12b73b927d2e61f81a3371372374b87dc6b041f803fb6d4127d2eb0076434043b6e160127c27f0076326049ac9b4f2712b72ba2b81f40da6438046ccf8818c8f02a419003653a53673b93343a63683a73ba0a91cac07fc9dcda85a0ce4dacdb41cc1e08a88988f81d09e48a49889ec69c8c08d02232308b8a3e13ae24ea08ec9a4ea89ac9809a08e09fc9a89b09b45b003642f93a43b83a53a63b92f32a923536a36c18aa07a08d3e58c86412353a823623e00d88e88d90ed8cc4e8cd94e90edc59259504241e965419046d0021d8d410a32702b912132f271364162365367238321410b04010c40c13a227022207007123e2be12027223a087310806e9fa5ac12721772ba0ff2262ae23d26523f2610c7d69cf246c122922727e22c22a00ce4de4ceceb4de8cf0deceb879c1f4cf8cfcd84ed419c5f08bc1a05809c49849c88f89d0033837833a37933b37a362068601f0cf41a81ac9b08e08c820c4e8188ac8ae403ab32633a3793ac2fc2ad2b32a500cd8cdcdd8ce0ea8c94ddcce4de2597712c140da5c00fedc5041e0998ce4cec7e8798188ab8037259811b20621271ee1281f2fec654905f17c1fcb87ec6b0403fae1010fe8738061fb65a8187eda6a07fb655241a65dc4b0542e7132177105e86803b69ce01a75dc4b04037c36936a16c1f50f032e17106812ca7d953a045d01a8032632736632837a2f536732936837b
  | 4 => 0x53d571924b30fdc728053a00321c8814b34b5011f13b92ed3bc65884e6c8db96a052bc32194a01011dd2dd1e53ad1e93b00321d48146e47b4a24ee1ff90c8641ba9fe4b076e7f92c1dcfba8a071f6e5a811c04b043f4b1965e43b06e1f90ec1dc7e96b0773fae2810fdc75804046a4aa46c4be46d4bf4b60075212051b8510361c86014d1d05feea790ec147f4a1012992e92ecfff90c842412f72f90ec1edcb40906a52d02c1321b40b05886502c186cb32a0436188601010f51f50fd2c51812c82f82c82cc7b82dd1889811a45c4484dc480b60763108041f82d02dcfa028c2821b2d0e81863cb1b050cac42c12404383ed43947843a4ac42747943b47a4ad46c0af43d43e4602b9865943b046807a4acc2e02b47a079d0c918c5acdad0c4372196010af0780b13e207c42e07a43a4a5326410a058ca442c1864cb1b04025041c1fdcb10906a52c42c1010bcf910c11bd0c528cff91c10c82bd1f0b84a983fb61e012f043313500dba80043fb6e2010d87538043fb6a20178df0ab8c2a61ba08cf81b01f131bc010a50ad1f51a90b11ad1f86e7b6ea52411b933a42d42f1371ba0095413046846ec9f36e7b12c113f1a400a9730049f4cef2e9d52411f8ec9654904369d4e01dbfec9a0769fb1ac10ef00ffced10811c90fd0851ccfb91811847a002a594c15c6faa594864113c27298752190459402e1d8c13b956596906c100b96320432e58e01fea654907b7290641dcbea9b076dfa9ac10dcb6380436dd4a01b65ca4b06dd7292c173b652a04372dce0100fb4e89180fbd184ef10b90bce1ac43a2af0703f43402a550410dba9880499e1eea5681edba54907aa5952411a813117f1f70fea988041846854ca906c122fedba41907fa904241865ba4b06e57a92c13377403e13764213e34353b04223e442343637087b963a05f42d0f10635cf94f9cfa01e8bd3b72e524144dacfc85c432e54e013a0603d8fa83c83f721e01feb95490573310d86438043618ca01986540904021950c100b86450488402e150412baedcb5490618a506c10dc862805186cb53a07f72d0241532b40b0403af3643ef3b14233f03b23f140ff063b43bb0e30c8986541904932300eb4d88fb4ebd084fb8ec0fbcea94b41b06ea5042413f8009876504ebc2fbb72d06411f2feb9419041d8c8201d8eb96a06618c86412fa0dc8638061972d2c100fd8f8ce94f904ccea4ed45b4d9003a13e13a33f53703e23a43e33f60e52033a63a80af0b40b51f82fd18ad44c0be4d983a04dbaea5064116b3b336200dfce80efce84fccdb8f80e88f84fd01b038c600b876504e8cdcc2b02c403fb2dc11f4edfdb8a04ac04acbd06a09e84e06a44de196e52c113a1b91f53f71aa1f72712752e11a92e92fd1ad3683af3672fe2b22fc00de8fb4ee8da4eecef021f6163
  | 5 => 0x4894c289b405634f85645a35655b75325a45665a55b81e34bf3ba6cef95a15a55ad0944e0fbcfb94a16f4f8035d90e014b400d8732050c8f943fb5ce014bb725064100dca950552650c86538044cd4e4ec87f83854d13a40372e541470176eba5ac1edba919052a9952a46c1014e16ad6b149d5e54ed5e96b45b8ce91a94b10c51b94b8ec11f5ce950a81ecba919072e9506410730dba53807fb2a464100a6530041d3298c8641014c16915c54cd5c9694ef10854914d8025904c1cb9421907b6e5064173a942a04036ea5413a3014a92fd5f95ad4b55dcead3bcfb11f0eb8ec4eb4ec8fad1acfb91b4fd805294be52a57c56952b57d4f856a56b57e1a94bf3ce803ec3f06814bd4c4fac4fce943f94f43c899101a33ad1622710f347bdcea98a049cba90c864126d272432a10b061ed90e812e4dc6ea4b076dba92c12f9edba10904fed0cae86c1104955b4e992e53e41952b41906d7ec96a05eec9fa4b04053e520560334568293944bb72fa92c10792accb9ea4b0404fb4b04fc4fd56f4ea53c4fe57017b4b12ab3720ed0ee0601725203bd0f052f0e442f0d7632804df83cc390fd172ab46c449c802a1ccc10b228cbc5d01d423ac232488bc8b4053aba7c43b049dc36e9ca010db652805ca94c68100dba6406e9710ec12780dba52804ca404f04f25644bf5314f35651705264eb34990d9d3d53902a099994a502c10e426b0e84304c36ea16010d8520805085a632a04608dfc8945222220012e89d4724b28c3404ea4ec53e52b4ed53f16a87a632a042f044e44ee4bd36b37c22223f1ff787f53ffae7f12c1534d7eb96a0498ca2c053a4b55274e953b16627033d0b9ba6c43b07b2ea52412382624bf4b80b90fecb88053f48e42f3fb2a52414fa0dba6580699710ec1d7eca6a043fb5d60100d8752048e54a53ccbacbcc8f59012f11c52f54bd3f12f94c12ad3f52fd3f94c44f003b72d4126b4b64373320ad0ae1324e00b40fd37d0af4ef0a41ea00cb9640519831d8ca0133d00da980042890a83fb6620107b061ed96549051b938580a10fa4e61501ea06207200eba450772ff92c1dc9fe4b053fcc47a1a14e94fd012d12853cc4c94a82961ee58a811939d3f4212c0f8068014911fd497fae502414e74e687b932a07ae7d0ec1012b94812bd484b891a363ae9a81126a65b43b0403ae5141eb432190404a74a94fb4764e84aa4ac1bb1be0614e14bf4f34bd2b52bdb65e43b0763b2da81dcfeb6a0403fb2d414ed0fec8780719790ec100ec86504047f4bf4a14f346e4e04a2edc87690454a34114aa4b723a5ac11b4
  | 6 => 0x54e76eba52c15ab078017958e189579d8e56d18997a189d8e89943fb6ea011fa47043b1b706f06243f5e95ea5ec5b90076432041882886dd8c16a11802fd5cc18c6e81d76dba52c1065da6e94b041d981754f5101e41ed5b425ed0d8e18c85d98c05dd6f85b16f405e05e26345af6215e36226355a443a56c36f2635e55b526643c5b81ab0785bc5bd62f63147aea442412f3016f97f97818c96b57fd7858818cd8dd8e58e81c178d7917993c82e95b941178822c4dc1e04a95a97a96d805bd5fd5bf5e087cb43a0459d6d17845c85c57a18e405bb5fb5bd62f5fc5be5fd63062863706d57f6245e062a4600cba858053b98ad89a14aa46c13cd06dba6e94b0436994a012eb5e3eb6f94b0468437214a01190cae46c1652b91b06172d0e81d8eb65a053d005f05b26245f15f262506afeb9109056d56de1b2e52812291f4016b57b58857b96c17bd8883b6a1ee9ac15fa0616256274e00653e21350b8dcbe94b044844bc1843dd8a07bc4a04917d55c805aa5ea5fe5795eb5ad5ec5ff22aedcba990419c5f00372e981624694f97c55f13cd3e464a10e83bf15884ee437290e012fdcbae94b04393b2be52c10e70e80e93215f15f33bb0b11214f3016917e15cd79569d7997e4890188f4eb47e5224ee06f4ef5f15f547d5f30e24f10720e80e60e70168d7d978d6957dd5c97916997957e088c9953d46e50bcff418418ce5a85a95ab4684270c76438041851cd3b418d7bd08c2d4361d0e0147a428e963219050a04d138538d1b216990e8146e1fa52c1194a96b433f64e35984b247b4ef06985ba63a042ec1b41ac2fc057c5bc57e56b57f1a24ae5a100ba767052c6992e46c14ae5005795b957b5ed57c00c8732055bd2a95f43f71ce0112c5a35ee23d4bc3ef015d95dd6d95e17a95956dd5e56e07d96a89f4c9035d94e0116816b40fc15e95c4fbcfc8fc594454e754fe4fa962360f956c5215a4792a772fa5ac13832d94e01654b91b0405715725e45b15735e55605b25745b35e653687a653a053988e9690698fad5d7a50c864153300a654306996e52c13ea965e94b06d97a52c13d3803bc39c386e97a52c15cdf402ea44c15e0511f61f2e9a81edcb919046ad4a83916c805ba5bb4fc138015996e54d16995a169d6e8794ef15e49b14e84e84ec4f8c56137808ee92dcdc8dd05f405a55a6
  | 7 => 0x5f4e13bc3bd37e009640304ef93e91a8321cca0153c5bd5ef2a53ff5775630fdcb88054fc6c15847b87d01836dfa5ac1348e849f6eb90ec14ec4ea52c0ba6518051e16bd3d8214c4201651940b059ccc6a50281087510805581d6e8c681217640a059c4372dd6010db721806df24ca81018d58d98ddaa59d98e1d485c53acea12d8eb505674f863a3ac3e756b1683af154885a86099ac753a459b435945406346a8675676704f513ba3d2811b19b05915ba5c93b0534806325e76336726346a66216736356746a72b2684e89cc54f43f15f76374eb227589126308b5998f90dacb37a34ea85e93a12b96b08acd84f1e01bc1be5be409d15994c84f0ee05b836e9d60116975a632a0421d4860166513846747b13f66713e40e3c062e66e6a25fd66f6706a3526b87d43b04be7b50c864100edc4504062a62c67e5f966b66c498c538fb6e552410fd3e363c018a16f59a18a99f17dd9a58ad9f506754a95e01303e75ed4ea27f62d4e14ad307c8dc1290a0fcedb940904888880ee4dfd94e502c133f33587dba5a061f6e9a8116c4ba1b21a657e1b03e8dc9e43b056bc9954dc4b44c84fc4b84c04ed1bc8694c28163a0dba21806eb24ca81018fd9cd7b99d09fdc1651f43e942200dcb820508cea005fd63d5ff6715ec63e63f67227d143dcd8d2da597a92c13f2db9ea4b0761fa5ac14f31ef3bd424017e56b99b18e57ed9b57a18e98ed9b89e51c02dc7b0290c209c17fd8847b99996bcd8c3cd7ccd900290c8c11e24ba1e14a55f347c47456a2310f43b787c943a043c08c43d47888ed7bffa8c864186c943a056b48f11e89c1987ae7e92c11f812063eb65ea3b045c005f25a75f46665e16335f56672724690b01e507d149a57dc79d8fcce96a12e86f11b92d06ed1fd3b0032a590162000cba9104e806d17ac7a51d04e14904dcbfd5885e96a11d45c86ec8d18804fcc905a84f05f06b05a45f58f18998b18e859f73ee9a81017b98b99896f58bd8c198c9b91a11942b01e4a18346a1e353963b0660a00b54e74eb2599cffe16e90e8153f53047452e475017b18b19816ed8b57bd8b89b11dd6c518c2a81dc8113f94f87854dd8e4506400cba95051c93913a02f11ce16e50e8152b52d017a58f18f56e17b18f89a58fd18054fb1beedba769042bc32e9ce0166052c662
  | 8 => 0x56dc85bb56f5bc57206a56e16c579665602efb72442410da7438057fcde17f69d2e46c1edcb909045d16e432d90e01641b90b0406e46e57377246e67256e70ec2fa282cdbe1ba51d13a8fcc91ef0b45725ee0e0a5b943a040294c8810dba32806eb250e810d4b12f47b468b2594c64163901af9cc5bf9cc9ab5bfdccc3989e9580bd15d04d96dd8e16f81f7f72506410bb0780a901af1af9bf5afdbf8390c5ee5752d7c8af52c0ae8eacaf006bb6bc72e6fb6bd72f6aa6fc6be6fd7300e373147a0630b86ef5ed6e046b4e106253c5ef665199a01949b419b72ffa6c12760fdca8805497b729da410650ca732804701ad9addca5bd9a95ae458cbb1ba91d41d17a119996e50e81da7e96b061f2d96810da7328056f29ee50e8153f0a101ac5c8db901b0184255c99bd8aa54e806af6646b06ef72367e6f06f17240b757121b8c1ac180ad4aa14c17514ad12e83f7a96531904fdc1b8ae86a0fd14c96b929019969d8a16af727a92c10e4067b6c943a041bc372dca01a96310905cad8c68101aa18f5aa5ba1bf19ddba5aadba9bf42c14d14cde6bc064655a8ab96e80261d8c16ad6af0ff414a14c4c0e0009763705790a917d92fc857f6205b00665a35347c2f53a01bd5d94f425ab06e36906364185e06001a95b95be59d1b99b9dbe82b5aed6fca8caadaadab5c57e5ffedcb7690438859818c36dd0e0175b732910b055d3f7244241b74c91b04067f6a06bf6f366e6e06e16f4965ec4b0428dac8edc5e08c14d0f988e95dd3e90b83d94a15ed2dc2d7a59486415345a2019f18c5af19f9bc19adaf59fdaf9bc429002ea5981161a6b943a054f032e50e014fa22bdbaec9b056a90a02a7fa5952410f8e965319048889d02bd3e95bd7c035630ee555cc79372bfa6c10ac53e612e851006770cba72805ca98c68137ae963109042e1453d019c18959c5b918fdac5b9401cc84416a32d4c5e4723344f010ccc2475352ec8ac3221128135019b9b898f5abdac1b8d3c94fd9d19d8edc3bd3a84d045ac14066d66e6ad6e163c6ae6af6e20753303b84ef2296a1249cd9cd9d4ed548c7fe1dae52c14e85e613230393b6ea42412640695a955906a42c14f453b5ba0db7328055cdd6e50e8146df250e814bb725024167e01995999a9599dae58d1a999a1a9dae81b58a41a59e49ad4a19a99ad3f943ad3b8139260
  | 9 => 0x17687a73e516d1a216256276a76c5fe4eb4f54b92a247472a651a04cfc4a0563d6be2a25c8bac953a06e97106c10a232a510a0407607627a17a216833e52e117e4d80073f77f7617b372e7a07627a13bf16712e0740757dd91d957e168deb0ccc8cd6a0cd8513c46e1f30a443b00a6532049a48ad5f55f0880c53d6b833e562fec4109056ab69bb12c101ceddedcf5ebdca9df1cf9df458c2b1b12a66d7617627a80f957f5611746e762868a5b776a3340e414ce59c1ad4e0c95726244645a0221edba6490419169c07ad53676c57ea7c953a0407377777ab72677873a7797ac13f1b0637edca919047e5e8c3b0cbc2fccf19a1cf1cf85bd5a7b725964162e0f40e10bf0f51fb0ed43e6731e80ec34e0ab00ba722049531ec9410905a6a11721407327a57727347a672177377413a4fb4e833536b4f2a965409058c5df95e8cddcddce17a9bbd3a0dad5eea590424112833a57c33d0e818cecdb5498d81aa836d94e01edc9549048b2df254e8172b641a04288072c77e76b77f76c76d3664f44e1965a54b04cc5ba13ebb7295241b7ca53a041f9cae9068172b951a04032e90c1951a40b07b729024101c89d89bc5d8dd90cb85e8ced5f807217747237757627247637770f0598cdc99db98d433c7a04e949c2fc6f94d02bc6e832e94e011e6338254fd5a95b006ff77273f7217736ee76072276177437f1273350fc0ee50d558c5c91c95c9d6e1db03e1cca015625240bc2f200edb9505aa4bd0cfd71b74ad1b114fe46a81aa1ffa5a815c6a81ac6ad952e42c106b5645652265d59d5a13e04effa50424101be5ce5beddb5ba1ce9bf1cec48428ceeba59502416bd0f553c4fe0b67656a262a6fd6fe5625616a46a5564e96410904ce5e1ab7c32994e017c18019888558d3cf29b652c1ed941090406f36a86f47336f57676e27346f63730fb256d485b66f85ac2e75777605a55e12ea0879ccd5294bf006f27326f47666e17336f573467c16a07a2f86246f767f1ac06f1aa0cb7538058d9d4ae46c112a0c1e8ec5756560464329d4a0101bb9cb9d89bc5cc05ed8805f1b17d2ed563a75b94b0406ec6a16ed73f72c6ee7606bb72d6ef72e76136c0f4720edb876905c0a75ad5fd5ae6f06f16f343e56c2bf3210a00735b01fe4622e247b
  | 10 => 0x44fc4f49b95ac18207332605b80a65ad5eb6a45f37f80c6ec2f99d5d6e90e8163d16f3b56ab11b8036e26bb01e95f95fe5dd1f99ea1f9dfe86b487fe1a21137b03ab7ab7ad26d23772173b33d6e323a1e05bc5ff7f316506081ae98844f47f772ba52c16a4b7ca43a04ecc3e4abc7881e04e97b17a5ab5dfc07f67717e34ab6f27ef6ac01e85cd9e89f85e8dfd5dc1f89e91f8dfd86a447304e028e9dacde9dea4567a1ba2336fd7657372361bc1365fb1a81612676725fd5646bf1372687781387fa6e672d23a18280ed19f86d4262825fb8723e5f601e81cd5e85f81fd1dbdf85f89fd46a034a772f3a66637a67a811fb5188025d4d412316fb66f6642346ea6710fe13f6f90b60fd12001df9ef9db5efdf80ff8b90dcd0d06855d59dd5c8077d73277e7bd7f176c7be7a07bf1a563f0b207d2ce8dabd981e8d885fa98bd9ad2f071061b65f96766f76671f567737626413c62923a6e266e5f200ba732049b8ebc3817b2dd7252c15ec0c49c4ec494077a77b7ed7ba77c7ee7697bb7bc1a256337d3b353a4b95ef4e337e3a07383b43a13a33a43a50793a767a0db753804ea4ea8eaceb007787eb7b87677b97ba37656e1215f456137f7363a301dddfa9de5fadd99ee1de9ee4fdc5fceb45d02b5aa5df1df58c13f4dad299a36e26436f62366826910dd55e6597192c15f53765ebfec641905790dd97b4dd0dc807747b47e87b57777b67e917c6ee6a67682366aa76a5b25ec23e01dcdecddd5f9dd89ed1ed45ec5882a01cdde96dc4c55e5f81bfc1c81897bc6356fe54c842415bc4ac2959c36f06ec5a506512d23f416c02c8ca95068101ec5ec8499952a42c107847823501db9dc1f89ebdec05d81b828ddd589deecda0988223522b01db5eb5f85eb9ebdf885d45a95bd0b48843d1dcddd1dd5b9d000a643004d988e59ec8b88e02b42b0ca95028132a410a05952442c1ba4c91b041fc07677ba7697bb7367a876a7a93e716f244d81f01f419d9e5db1db9881de96aded0cec4fd6c0cf8d37d1644764ed288d0327267da7b953a054e8d902d4d98d9d0d407657a57677347a6
  | 11 => 0x407e606099fa0183a7b50609dfa41828060ec7b81a4180a25be1fadfb1fb9eec1a878c18336fa7627aa432941b04182e2790a827673017a00a543004ac5cf9be81d90c2016f20706212ee6275e9060d18bc3e8029c854162107b4a207900431010448529ae8f246c100a73110407be7fe7e0060c9eb5ffdf841820060cd0f879818583427680e06f07e37e47e61bb38182b67076b27073a7a20609c9c8ed52e83a49bc9cc8d07f9512b26b76c3bd0f926c5a276a2780f822b26d22c62c77a62212d62a627583e988d8ac07bd7fd7bf060c5ff9f81ffc183243d1e50605cc0f26e7179060b198827e21ba349bdce41826060b8182972e2262713b42727286f17e91fd73726a5a12270f412b76946c22b01ef1ef5ff1ef818307ab7fd7bf7fe060c50f0791f58b7f00f16e6060ad98d985bb9f85f89f906e4c26e738060946e0182d060a1db1fa4ecc9c5c9d7885e9312967d6b573662876887dca5a0448c4a84edbca94b246c146900a53200470f96edbac643a072eba5ac16ed2e62f52e22e40da53280588d94f246c1daec65a0418007b306099fcded418277a27f47b67f5060a16342d4881ee5eecfa4995dddd8df809ac9a08a55c4a6f82602c5c43b84857e1cfc9898803b57e43bc07b27b306095fc9ed018267a17f37b57f40609d0c86e95312e4b6e46757b77b87b97ba58fa06bc036ea0817fe6e5009754704989dd1fe4e9c89a5d0c86412641641b60fc23c22e5720fed858043983a4d895c8037214817392670e71fa26575cb43a047ec371d4a0167b6626b06e56e60e723217b7b80e4dcae96b059f19903e69f2d0e8101ea1ff1fa5eadfa9ff46c0b09ae9eb9ec0c1a57246f96f35eb6be17801e9dea1f9dea5feddd9fa1fa5ff06bca1ceb59a9eb5ebcb23972376b73d7f023c1e26f213c6211ae26d1676a072162356a6e5
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked0 : empty (outer (pins false false) blocks0 12 500 12 0 start).last = true :=
  by decide +kernel


def blocks1 : Nat → Nat
  | 0 => 0x46bc6c46c86cc6d05cc4ede07f16b060743889062654963b041c81a018c30a10ba6328041b45ac1b001ac1ad1281ae1af1b016f1b117000ba966042f84dc1ec6706ddd12b241841bc4d06a01901c01fc3ae9d20107007c0ed87280429c1c42ac1c81cc2b41d01d4d0763c2bdd298ca810af0069c6a048c6a46a86ac5a86b05ac1de595082411625971b213b0b900b87630449596fadfe5ac17eea4c86416c4885fdf0e90b00740720eb75480420640b013b0ac13f0068468868c6906946985943ae9960117e06113b0780754208045e5aebafc9b045b0021d51010760770781a90fcfc932190421d0820107787dca6a041e448c1941eadf719681a32c91b043b6dd20174ba32a05d2e98a810a70781a0546210a0401731740ef175176177136178137546432a041884baa5950a41c965429045f028c49049402a1d8c10ef0065437061eea5a8144372e12010dcba88072ea4c641cba921906e9f25ac1965321904032ea4c1162876a93b061daa4ac10e30aa06d076210804480210842010fb008432404f102a4387ba65a04d54013f16016210306d148187004f84fc58058458cf0e7b87c96b050cbaf96b07b7f2e2810ed874805887dc96a05bfedc93907fb7246416d95324ec1761f7196816c21d4ca01004d44dc4e03dd51d8ca810054324044f7298c8641754a93b0612e98e810eba758044a8012c12d12e1300ef131cba87290402ea108100fedc5042c821d502010d87548043a1d5201654910b059524c2c100d8763061fb25a81fec910907fb24c241ed7f96b0698b246c10ed75480612e98a8175dc63a049632c91b061298ca81001cc3e83ec3f02ec3f42f324c8424112207ba64c93b0448c02590dc10b37403298d41ba6c93b0728c842410eba648061ee8ca81ebaf93b0400ee0690b00ef06a0f00f10f20b10f30b2edcb87907fb72e641fedcba907fb72c641fedcb0907fb72ce41068987b96b04032ea0010cb9638061f2e5a810cb983805d0a800dca84041901942e819aa532cec106987a942a042e82ed9532cec106806a069541d32a4c8641932cb1b06a4b2c6c10b80750dca658045077078079b932109061e98ca81a6cb93a0400b84c2e41ea1e950a81a54c93b041bc0372948154cb93a0403699401fb9321907b73ee6c1edfb96a0553724e8100ed654043b550a010060af06e0b05d887a932a06a4f2c6c1a93cb0b0566586800a7000001f041a029c00001bc10a90680aa069edcfbab07fb729a41fedca99041a418ea1ee5ac1dceba8a043721ca010dc8748041da1e50ca81fba943905972a52810ca9428061d6a52c1073074edcf96b0437194a0100dc654049654932b061d64cac1065075421807eea4c241210864c2c1652931b041d484201010070072441cc024c85410093213053fba931907eea4864154ca93a041961d2a4ac10dc54280432e996019654219041d0842019632109041b83298ca01ba6f93b040060000003f0418018818c000033c106300000ef04372a6201dcecbaa0432ea620100b876507fb72924100edcb70403aea541feba93907faea5241fedba99043290ca010ca93180432a4ca0100a9430061daa52c1feb931907fae50e41076432806192e4ec1243721d601875b94b041d50ca01f96543905952a4ec1ebaf96b0436e9960100000003c1000005f04000023c1000009f0400002fc100000df07b73e62c1edcfb8b07fb721a4100f983506e1fe5ac1f93210907e5950a4100965450432190a01054210807e5908641
  | 1 => 0x13333343352f43362f500ba8770478c68898c1a0cf5c1e61a623e1721ebba9c91b04e1eb2ae32c32a17300f963507e590c641f964309045d818e1698ca8105431080616e9d28113cf963109044f549d8c68108521080485d0c2813300ba7218069f24ca8100c88c8cc90c98c9cb987d85e46d5922038598b808a4890aaccc403190d41742a91b061f7192810ed74280421d0ca0174dc63a0402fb0eb2fc2772fd2ff2be3202bf501b41b9f22e4c6b49ed60a54328040150c8810edba88046b85bb2e995241ba7dc6b041ac5e402594d41447a7258c86414ae97712c10eba518043ae94a0100a65120402994881965c31b07259482410ac087520806e9b70ec175a632a0402e90b92ab2ea2652eb2ec2ed2ac2ee2ad0e513b1fc06f0e72f612617f00c965305a6e597292c173b71952412e01312af965c43b05bb87dc6b04aa7fb710e410a717716687eba6a05387db96a061f6e9a81876dc4b061d7712c1edbfc9b076ebf26c12b20e875280403a1d5010fe8758043b6e1601442dd3c96521907b70c82410e85218041d42b82ec6fcb9110e864280616d90a81e8fdb6a06d9370ec100ac08ac2809c8ac8ad09ccad49d3f2595241c965439043ac2a83aea620113f3cae8a9c1d94ca010ac965c93b04b17f07127e2332a10e307c3fb7eea281edfc98a0401d94881c986439065970cac10aec96421904ad3f0c842411aeba9fc3b05d6a4ca8100a847f0a949959650ca812240098765043de19650ec1d8eba6a0436194a01009ec9f07dc9f89fc8f8a808fc4fc1dc3b46b84b44c4372e5a0106d00dcb82040372e1010780b4649c83a03a401d50901225a9654390595250ec1136129ca65439044bc02ea4cc166ea724ec11290adcba9309047c04e99524c6c11360f70754108043b61c6010e687a941a046bb2e5042411fc1fe1fd87b652a072d950e41edfcb6a043b594a0165db94a0597725281fedb9390650b0c6c10edba7807fb70c641ba9dc3b0402601bb2222612632642232652241241e1d6e92c11e700cba430489c88f2a59524100ca943043c019decba94390448c4846fc2cc023a1fc23b23d23e23f232143bbea595241edfa98a07b73ea6c106f0ff008d88dc8e48e87e48ec3c52443e898c6d55141802e990a010a1964210904215086010000000bc12322332350680690d8752804598025d94010f50dcb858065d484241068fcba9090436148601321a90b0616e8ca8185a932a072ebe4ec12320089889c8a47a47a88d6a1ee9ac10fdfecba99043a068c2d802a1d94100ba8520402e9d941381ac1b4b6439c03b6e101fcba94905afcba919047b07c41b0036e99011f30db642806192a4ec1fcb64390436190a01d8ecb6a0401f71f81bb07e0bf0e0fedc949044861db252c11eb007d07d47dc01d50cc12221720b7242ec1e82f02f4032a4cc1876c93b0698f246c10e2427631a043729d6010ba7428069d324ec1000361d5010ed87580436150a010ae854a93b07f2ea4e410079479c7a07a46a07a86a590054320041807c40190c88100643200402590d4100964330402a58c4100a9635045f3e58c864100a943504c0701eb645902a5d6e98e8100eb754043ad50a0154ba63a042150ca0105432080616e99281632910b0590aa46c1cba91090401b41b61751ab1ad0720875428040
  | 2 => 0x4da0fb8fbcfc0ebcfc4ec0f99e1cdb001950d4113e3e60a334ba4acca94abcdd0bb4dd4a842a4ad4a80adcbbcb88ae0b909bc8f0bc4ddce9cbc822aa2782f32ee2ad2f000facfb0fb8fd4c87242c10b2edcf93b042a5d770ca8100f98d84f9cd88fa0fa4fa8ea4facea819183663f31c86c927c16d1fe2ad23e87a432a04da4bc542a944198032ea44136c3253be10a941981cce83fb724a412ac00ca92304bc0decca8dfce8003e133c3e233d3e33e53a43e63a53bb4cd84ef403fb6dc1edcfebb04f16d23d0fdba88049d0597aea4c641eba930904032e4cc136736817b00dba9306ea710ec12a2367178feda939043d8da05d6997712c136917200eda6404d9c5bc03b53773b63313b83b93ba37937c22b2692792eb265965a64b044fc69c4f402990dc13ad17400ec8dd0ecccb8ed4ed8dd4edcdd84943b043323ac37b0feba8804ce4ddbaea50e4117426400ebccacec8eccdc8ed0dcc884b8839c188cbc9944d889513a93048403f2e5410818ccd933ce90500eb45f4ca4ebcec0ec4dc0ec8dc47947905f87a83fc88cb32d3ba124edfdb8a049c84944843c4036ea001cb87649043d049448036ea160100eda8404df85fbb6bf26c13216990a811223b51232b01240da93280403a43a53203a73a83673a93682682ba1fa00db873048d4c8cec0417623c37632b1a23791721741bb20ec86909a4dc49a036e9d6013b275a642a0402fb3641a21662663241f800dfce80bece84e88e8cd88e9001950cc10f137912aba65439049887cceab2e990e412603252621621b41f432487a642a04b9a1ed50a811fc642930b072e950e411282efcb932190452a5b54c93b04afbb7f2d6812ea2e854dc63a048f89ec03733742ef37537733637823c1f80e62f3badc96a07b7f25a8107a00dba52042d0afd536e4e812e32e400db84f8dbcba8dc8cc4dcccc8780a8429872ee1ab2241e40e32292ed08da0da462f723a00db4db8dc4cc070b0875a64b0403b721410a900dc872042985d0036936a36d36e0bc23423123200da04e0da4b90dacdb0caccb3fb61da410a71b927a07f1f92e700edc87041b068c6dc7f06f03b21d6012291fe22d0ba232220cba6539044dc8b45bffb72424122d06f2e217216227116f3394c2e9d4a0100875240421d486010087522048c69d724ec11a80650dca72806e97252c120b94ce761fe5ac106b0fd8528041b2177192819652109058643c91b045386631c90b04033933a362289215430a04b087210804c72a631a0403313322ad
  | 3 => 0x43f72e201a9321090659728ec1db7ea6b041c035d886010760db721804b00d875204361c86010fed758061f24ca8187b932a075fb25a81cb9ea3b07b27e8ec10fecb880404a64221e6db9ea3b04db5d6e4ca81dc9fa3b04372dd601b7c932a0404a04624a14a34a44a50bb08cd09a09909a9194da11a46e8047f26f4a03fb4a14a24a34624a4463103c42e81dc4e4cc4ffd2b0384ba4dbc69c4d4cd52b87d04d8ce951ab3fe3633382a936743d2720a6432804ba8d9c4f05d8eb02d8bdc1a821d0860106717217f426011f0fdc9b11f4fe11f91fd2810fd2851810e143740770ee0b707406432e3fc4a92b9582f43b003fb6d414751b41ed965c94b046d101f61ef0f40bd4c6d518c6986d95586dc4b86e171e366ea7712c11bb1e1278642a50ca0146e87eda6a07fb650e41c964319042fc5b3258c4241188cff70c86412301a61ee876942b04ecc01d9480113f13072a651a04510046f43222fa64dc3b048e83a43d0ca86905a44f05a04f44b43b69ca01a75d94b04046b3e623b46c3e746d46e46f42e47042f00321050468c6f06f4692ea5952413610bb0a42fb3e9476fec6549051885c10c61f6a5a810a80b7b87ec6b06e9fb1ac11ba0f90bf0a800feb84046e86806b0db868a1da4cac1965dc4b046921fb65a81437c964309044b41d9486011200096525046e7258842411a81ba0076212047f3b67f0ec11381baa7d932a04a010e48a50e8ed50ed0f10f4ff10f8ff4bf4fd42ac1d112eb3b946627607a07b3212a31ae2ef1e122c1e23222640f73231652f22f400fdb84048dc3bc9904a84c0edc9890b84e4a9093662c1c08944643c90b044b037190a013bf008950d8ec50dcfe41c048890da6328050b84f06a43a03d45ac99c9a44c04c44c90fc1b449e9f70ca81edaf96b043b69d601010c10c50c8fd09bc9d0cdc1ad90b246c13b832d131331133132134010b90bcea90c8fc50ccfc82e58ca012e006826f12337542713543a0e12e91280f40fb2fa1023b612112612400fc09d83718ca010f30f60f5122003e44903b83a43b4042942a3a542b42c42d3ec42e3ed17cd96543907a5950e4142227a2ff00fedc3041e0184a88ae0e98baae1f65ac1b87e96b04eb41941981d373fae28132187dcb6a04ba82e8adc3f6e16012b71a8ba7e96b042dcc88032dd84174ba02f4ba4bac7f8aea1db24ac122eec7f96b046b018c3bc8dcdf0021d51812a312045d52e4ec1754c93b04bb03f6dd60100ec752048ac800ed756048b0215082011e436b22a0a32282fd0e100763200509cc42810ba7328069cf246c100fccfd4fd8ed4eb4b80ebcbe0ac2df718e812b084b732a0612e9ce81732a91b0403ec3ed
  | 4 => 0x405e25e353e0b5d87e96b0772ba5ac1209d832990a012764fc87cba6a04ba64b93b0405bc3ac5bd5385bf5e057f5e15a013d0af46300edcb5041c4cd13e83f72a20146c53aedcba99041dbb6e1da413f726f0da6528061e994a8122c4f32a40feda8807b72e4e41edcb94907b72e4641edcb9090772ffa6c133e07adcbe96b0769fa5ac10cb64280432d8ca010da7528042ed90ee46c10a5654b93b0568ca829d6e52c1631b90b0432e9ca01275066da6e93b041dc05a43745a55205a75a85675a956812565a2fd46c1a34684365245b1007542004cac3bd0e4f903b90f01ec988edc1f41f8ce42cc9c4b875b64b055f0917c3d0a5f06022706d00a6422061f6e96810dba7280436e90a0122772a431a06e9324ec172a541a05d32c015f55f95fd4f81b5e5743eb06017457643b065015e55e93d55f54f15f94f41b0c805e0e4f95a61b63ea42f3ba00a7541041c08f440723c1cc30a8edca939051a4f849b8a015d95e95ecff514c9b4aa1417054184057557657857957a539965431904a403ed0f1684ef830094313050dc43fa54d99047e3bf2a5792013b819560b96428056e9643190590ea46c168cec056e33e4ea5715725315735320612f500b65450401950941006542704b90f9d3ac6a0198ef0ea90869d7252c1153536dfa5ac1065b75c94b04199cad9068128056656756a56b52a64fb48a83250ca01572a65c94b051c02e994a012750dba52804835caa4c681e96310907b724c64122e46d012e958958d100dcba604b93b6ea4641edba939045e3b6ea4241754a91b0772bfa6c1fe96549076eba5ac13a23aa641a90b058c6a42c100541020520875108076dba4ec175a931a07fa4c4241014b8bf93c14bd2a94c54c94cd3c82bd3d4f88ea94ecae419819c1a0bc94a08d81a81ac1b01b53cca8c1b81bc1c08ea59690ec1071072edca439041dc998bbc1ee1dae92c12ed5214148cdb2a590c64150fc919c884187b7250e41073a96310904bec49ccb65c94b04af4a8036d94a011f40db752806dd7292c10dcb72805cad8c68172b651a076dba8ec1965a31b07fa8c4241012fd3fd48548880601f83ad2e152a52c70b06526b3804fc4772ec4be4fd4784fe4ff5205214e007d17a33306e2ed0fd87580661d90e412a53aa2e24caf859c021d940152606406d27236455663f2990e41a96430906a594864164372196014ed68c2eb71d432524864ca3b05ea96421904b9835d90a012602faedb643906d9328ec100dcb66075fb2da810b9ecbfa9b07193a8ec1d8fec6a0404ea4652ba4ac4eb4664ec4ed4ee4ef4ae06b0a127500a965307aa595241da9654904aae596a52c11b33621eedcea98a043faa62010fda988043f2a62010a41a32374bafea654907f6994e41fca65490498028a5968cac13fbb87da6b06e1f29ac1321a96210907fa8c8241fca321907e8c84241dcbea9b043fb6e201
  | 5 => 0x43c82c50cc1943a41b5e0f70e50f8383fb612010fed858040372108100dc85204521ac13544d541630674eb2ac4f212e5732a8064068601898ecab99a73b91b04b0da73280401d8c881019f59fda81a85a899858a55b58e41a1d0f553c06353d1c8076320804856b5a453a24a2ccfe93209043dc067a67b67c67d67e67f63e00c8763059dc7e96b04962456863462c0f0537794e2132d8e81632b91b0401d8c90156457d5330f875480698ae46c187fe96a0613698a811630ed019c19c57b19cd9d19d58d19fd6b590ae46c14eb67c12385cb64a0590a4c6c1643b2d9601492d80215090112d6354bc3662b112327127216700dc75404d91890391532d8e81019a19a57919a99ad9b18ad9b58b07a44ed29c36990a012ed5a40b943280590ac57a0ae0b60b50721e906a4f85e6008762504ccc2c81d9086010ad57f13c4f70cba8580401d90801876b93b057f4add3ec92bc0ad0b30a033c0b40b60b50a85f20da7428045c02dc2c448830ba13233a0bc0b632f3243230f752d63a87db65a042dc0663131335074310804fac2d69d2e4ec187cb65a0432e9d6014ab52c018f58f8311998cd19a0ad05018e18e56d18f17ed8f57f0bb893785b86650783b95b9e96521907a5950a4114cc59958b3a59086410702b0018d18d56c17dc49ca96a52e4ec15b35b40a02ea570018c96b98d57d449589456b6ea50e415b1274018c16ad0818c56b18cd7cd8d57d048c394637050ec96c11b41d98982190ca013a4622876b94b04b07c27156b58b94ec7b72192410c8652804062b5a63fb5a762e62f5ee6305ef1ac0fe0e03c0261d8c14bc5aa1e24676204e000a97650478cdf97f0a832e9d92413eeecba949072ea506413ae5aa1a0653941b049ec5c0bcc1c7b6ea5241da9ec4b04d90294b81ca94c68100a972204ccdca50c6810bffec431906e9710ec1017f4fb57f95e58818857818897845f83c12c02ccdd8e33d4af57d62a329336ec9654904dbc6a10f4cdc03b724c15f52f23381e61a8271166067dbaec9b04cec8f7f6e50e41dbfec9a057c7fb190e412b73f69fb1ac12e453306c00dcb95041b92ac1dcbfc698b91f328daeb96a041c3fb0c4241db9ec3b06e9bb0ec137f2610b12038c05f05f15f35f45b35f54b4a87c96b052dd7f10c039c206c3e2017b8ef97bd5a97c96c57cd6c83842a828c290d9d34a056e5fb593e90acdedca7690403ae58810b61e607d0ca75280403fae5415e44342e123a0ab23b5724b72ac0c8752804aa7b721da415252cad837214a0153ae990e41a75b93b06172992817fb7298e412b2
  | 6 => 0x126c16d1ec1e61e81b917456f75ba64a055b09fc7f15a8cac2d97c94b8fec0369d4810623f900db7560418036d50a01742910b05595a1e9632a91b04ca01fadcf246c10db73280406f86746fc6bb6fd6bc279439143a4d0720606787256aa479096b84e18917801d840c06fb6fc5a872472647301bddbe9bec19c6e1c8da882a9c9406f56b86b96230625a75ae37414853f17a1806f46f56706f86b76f96b82751e743506e0e57095a667472147543e6a51340064324056a56ec6d41c56b12e47ad8845d4dc836e9d20167a754a63b045e94ed784eda176e92816ff1af175cba421905d690ca8132a00a432005088eec7245c4b20c2806ec6ed6686ef6f06af6f16b026d1bf17c52b42c0bd06051357e66c2e046d2eb5b05b45a21e40bb4744bf2385a54b26e20a92374eb49aa0f9d9f568ff724c6415a7641de1ed90a815a83b8290acda45b0dbf2e98864116936900a6320045ac36e8ca0116c16b174964310905b80fb59b8eacfec69594a442c152a310a07b7244241ba3c91b0406e163d6e46a46a51b400dcba2046ac69c69469919cafd3fd4f15ed4d12b05c95f14c0c98e06c1785eb4e507f5670db7428046a033b60a32e5b74c93b048f406bd6a01b01af1aaba93109046b15e06eced86e86e05d406bb6bc63767e1ae3362ba63b1d5c4c3604b43fc1a101ae9aed8d9af5af99f5afd9f88ec6b4fcc2fcfe82ace63a3f543b4245703f70a93b52256b00e13fb33233f33501ae5ae98d5af1af59f1af99f48e86b03b868c290fe42a8d6396e60f06e843a0a33290a50a83b46af08fc82f8fd0fd8890380fe8cc43d0cd006b86b96bb57c2b75a04ab0be42600fec9507b2d90e4123001ad5ae003258d41b64c93b055dd08529806b26b36b46b56b66b72331a5ec9321907b724ca410b75781fb3e93ed3eb01abdac1ac9acdad00372e1814373eb5723e93e701ab5ab98a5ac59c1ac99c46803cc3d41f874ab62d6ba0aa17306b6a06a34b318d90d8c1d83b4032e99011762a6077dbafe9b05a95ae98cc1dc3f21d6010fe6b8c8fdb6a046e406a86a962466b17b5e50ee0f06280f50eb0660ec17307001a9daa188daa5aa9aad9a9ab19ac8a05e8fa03bcf9c1e14e589dad01950a036ea120100dba8204ba01b81d03c42b4cf19ed788d0f50f4
  | 7 => 0x5e95e99e9dd99ea0df5df90a87d1e807c87d41d2e9ba4ec1b54e93b05ba773fad68112b73a13801dfde81bede8de91af0de47b07c47dc594077e77f6fa7a07a17a27617a32ff73200a8755053c0dddde5bd16dcfed8bd5edbf5ca402a194c12ef0c8542804b988ec032195010661fc598cdbf18c1adc7b079c5807c807796f477a6f577b77c77d73c77e73d2fa26c5f75277732c1998ad3edbe5e98cc5c94ff13b0dcd7b173fd00da87104fd99c8b5fa522303fb69e012e206372948a8c75287285291e11e200da96407b6990e416f7463eda930905ac59064c2c11e072a641a058a07d18ac07717726ed7757347762646283b50b64ff6f177e6273e14c6f9d9546aed8eb96a0546195783f85d66da01dbdba9dc5dc9dcdcc9dd1cccbc09895adda5c4f13f23695e23ed6690fed87804c2b962f69da95c97b1be80258c8c16fa6fb5ef6ff2022796241b062348e01db1b9ddc1cbddc48fdbf55a0d993b888899ca5231d3c45855d53c3b2ea4e417371ae62100fecb50470fec87807b1950e4100ec8650407667676e276a729239dc8e96b05b944e9b99bd8ea407646bf76776876923731b98f9d39a61950e4126f11bd13e53a1bb7ad950e414e6dcfeb6a05cb407612333a44ee4e400b93130559fb72cc641864cb3b04073c73d7606ff76122f5387693e40f03a1a93b10b04281af12fd098c42810fdc878049943618ca01fdcb1090618f2c6c101ce1ce5ce88a0cbc8807ed7d9cc407347356b07367377386f77396f82b52270a807c0692505b06b40a63335ea17406279b81891bc0fac2c579d7e17f1ba42956c9cc17cdbc55917b92f17a57b17d09fd7c47b07fc7e57c97d589d885a6230db7548043818b2dd724ec10e162e0dcb74807fa4c864106e74b632a06d8b246c11fe84db62a04072c72d6a872e7306ef7316f02ad0a6541d018486ac5e272616c59ae1ba029cd882a57d01f57ad79a1294ca8184dba2a06e9724ec11aa0dba5480588589152884281065ba2c91b0407257266a17287296e872a6e92a61f873407906d6845b76a57324a10b94ac5bb6ff5765e95ed5bc1e75be1b27215e64ad36b2701f01a71a6a54b93b059bc029508813f11a61a71a801c893c9c8d9f9c91c95c99b95c9db98a8c7d5cc572c1d81a95f96d13d1a89cbd1f82d818c025d51415e55e95b81e34a94f45bd377
  | 8 => 0x439d4dd0b080cba748051edff5ec81820063630060e044280641b306b00c7644059d831d0ca0106c07f52907a00182b060b0bebfaea4641060cd9d018360cba64804182200182477f060a1fa16956987e569c077e7e67e77fb7a57ab7a76680018220608ddf8182506099f9418277e62f523b73f0ef78a26873626a2712747a2060bc9bc9c09c9fed9b1bc9226500ba913046f07d17c818302ec72d7f717c265842a91b044275081c852771b24f747b27a4fb4fa018c46ae98ee46c11bd4f41b02381b101ff5ffdf858f06bc6a19861f2d9281c87f96b0470fc84280471a401fe5fe9dd5fedff1ff5ef1ff9ef4de91f10bd6915b0fc8fcd69500e655acdaf4fd48c9cda1f2a5a816264083635e936a62f36c0d853280486b36316e906e6300dc8548040361d1016e40d8432804326626385cb63a045f807f276e7f47f57b52e56b66a47726a76a86ab4712bd2b76e50f801fc5fc9db5ed0b91dc57c06bd7908e407f076b5e07f176c7f27f37f47b37f53712e366e57e2f76b422227a5e27707fd77c23d5780dca85805ff9a94ce9a98294ad5d4a4c6c11a23684e92fd469feca93904d911cb5fb29a81fec943905fa4aa007ea7657eb7667ec7ed7ee7ad7ef2bd46d3e4199f1da9fdcbc4f9ee1d50e417e100c8752044e9da48c0fa46bdae9999ed10b1dd0f99fdc3f71d60117b1700c764280407e57605b57e67617e77e87e97a87ea7a92b87bf0770b206d2d59dd94fecefdf818e1afda8468d9ec28d9fcf88e5ff0676c1d4c82017650a07e106b3e20c85328041a5dfde81b680321d0810fdc748045a831d8ca0100c7654058b031d4c601eba91090614ea46c101eed6adef1cddef5ef9efddf9f81dfccf0ab888ded41b42a018dcecfc54b8ed5ed8032e98c14386b467467ecbae96b04c921d6a4ec16d9b4cc8a8c35d4ca016aeecaf96b04035d950115d85dc5da99d1dc99b42addb80361d0810fed74804cab5fb296811dbf82a82ac07b15a17b47b57747b67753325ee6210075422052e90b9aa818dea99896b9494361d0a0150be935223a923c48627a5e96681735e82319653109047d8eca5a047fec931905be1bdc294bfc2906ac07ab7277ad7ae7af76e7b076f32c42f0784fe3a57a63cd5a941e5e507372d72e722874a93b0401d0c9017667656f45e243000d8654059d8ec96a07ae4c86410f60a3671d8eba5a05e8836f373f7301b73fa5a81101d407a4
  | 9 => 0x13e814df02a4fa865710a75a94f127b4fbd7eba6a0432a33ef546519f40061d1991fc01877061e01837061e418383f53672a933e46e23f1610b05cc0628c183c7f406284aad3c97edca8981390efd2c44a92f1caeea7b0ec1339153ad390c8418667fb56a061a5990f94361d46013785eb3e60076512048e42896913d89d89fcfad1cb8643904f67800186f7ea63f061c81873060c81874060ccfc0d897c1fcd7ec3e0998187c4270d765280579cf840361c8810619dab8994b8c3fb5ca010618b2e9d52414e2d76ec4b04bb0f909b09a89ac0061a5f918e5f94186c061b4182c061b8182d3ea33c10ccd18c4d8c6fb5eb7e9061d802a50dc16ad5700f14e60fb6fe4a40094322057a1aa16f03c4ec8984ee938c183d5ea2642654be2605ec3e12e91b12eb0e12695a30018666367e2061a01869061a81829061ac182a3e73393ef060e49eccc08c44cc28896647e6061cddc8183c27d061d53903e5fb9bf08c99b12d98dcdb32ebfa6c166d5be42ed8feb6a0763f2da8122d1b953e4bb4be63c1af27e1b3d8fba6a059982f2ebfb26816665bcb64ec3b07fb0c864100183e62e060fdee8186106088cc5dc8a98198206e56677b5b32ab457b08b14480060f58b4183e7b906180186106080186206084cc0877112a0790657bd061a81b5de1cb5595ef9df0186c5b2412b818307e5060cd8b81d96d822782254c9f92849fc7c40060f18b0183d060fc18607ff06184182032f638129078064770061a5ef52e9cb15901b0186b5b13d2b4182f7e4060c98b4d896d50946090e52060a12810e87c01d81dc7940060eded8183f06181ffccb8c9418315bd061a06c489c1869076e986439071f6e9a81dcfe98a041c80060dc18387b3060edfe8183c32a0f31ff7b73217b81ad272300060d9ec418377b2060e01839060e9fe4183b7fa3b73294ed060b9ee01c9e5b87b60e97be060bd1c9ee944a7ba943190402ea4d416b24a452b00ba43104fc5f801828178edcb43905bc1f9038df8e18a4c6c15b60dc8628061972d2c100182e7a9060bdea81832060cdfc87a5ec8b060ec9f19bddac881ec08880060b57f5ea41830060c5fc018327f1320060803e81a4988bdc7e18adeb4183a0608d2aded4990183c6335fe33347d1f95a63f6060ec7d468c9a09c3236e9a81280060ad7ec182c7a7060b8182f7ee7ef2fe4286e70f80674c9cdaf58a5eaca6766fb53324183a5a07ac
  | 10 => 0x418f047b3ea56853b2a000a964604de0025909415aa2dcfd9bc02a58d81670061b11f98864c2c1061b50bc186743106e6f6433751930b075fae5a810d851080616988681ba6c32b07b0c842416362e9eb9fc3b054a00062dc1832062e418ba062ec187a062f10e0c7735e12cab9da418e46f7009762704187411d26242906a47b007521205c864c2c106947842b77876d42e5337b55eb7e20018b5061d88060a9fedef5f8406a2062d81875062dc18761da90025950c1062f99f8025d51c1530536974210905a8108848559049818a95ab9654309040062b4182867d062c41870062c818713a00628d4c1cfc18a02a65b52a867332f6222a962e060c5f5bf42036c2ac2b00018ac0609d9f01828062bc18b0061bc18b1061c10b4dfc5e42d01bc373e62e060b14a84fd6d018a27623f7621061fca94a98a9d9c8aa4aa18b4183062f78cb98c4ffdad4aaed9710ec12ae3a636a6af5bd5b50018aa062b418ae061b418af061b90acdf45dc3982c81b570daa018b71335286f46f577a1eb6eb1343f5062e59c0dc0dc4ac4dbcdd418327666b02af67b3fc3b076e3fe4730ba67d2206f633c6f81365a16e96b24773775a45a56a385b632a048bcde4eed14746a610efc0062a018230609018aa062ac18ac061ac18ad061b10a4decebdcec5d43902c01ad545ce9a981828062d56d1bc9bcdde18bcdb1db1cf9481ba418b74e567b7614d9b968149dd91ab87060c19e4fe8eb989cff0ffc41f85bf7b66f46ac34ee908bb2ea46416f56ac6af4721f53bd065c64e93b041888b000629c18aa061a4de1b91bc9ba5bd1bcc029951410dba64805fa43acff43b840018a206194186637500d764405dfdcf45203e1bb83cdbc1688006288186306190dcc6cd7fc7c0c95eb8c8d6ddbb5e81bbe90b246c15a0d7eca4a043c035d0ca010f40018a106180dbd4859e566a0061e846eafeca91905ba9ba035d8ca013f10af0b03370018797f4061ed9f8e80ea0eb0fc079c7a40061e1fcd9a018797f4061e8187c060ec187d060f0fe4dad7a89f57ac688dfdcac5942d1b6767f806295b8ce9d691cb93c1ae5090363e56f73467e06081095a819a4fa8df97c55c8fb17cd5cd78d3cd0ad3f4036e99810d667c6fa5d46580018767f16667f2061e01879061e81839061ecfdcda5bd03f8df458c1f99060f99a1fd818a3060897f5cb1adc18a54b312c72d63c32422a7fe56d3a5667
  | 11 => 0x40064e1ca018b4064e8193c063ec193d063f12e50ac2b59c4cf5aadacdd7ea062e19802815ecad1ab4d9cd84e91b981c1adcd8d6dc1c81c40064dc18b2727064e018b3064e4193a064ec18fa064f018fb4b842a0ac7fb37f661101c9fa419644ef4a34b1064c5e858fd9ddffdfc13c5ab0cf56d956632a143e7785bc4216d7b0ddd140ad58913e89a17e01e498c03b24d41dc9fe3b043dc707c24a2d090c001934062bc1935062c01936064dc1938063dc19394b54270a95b76a752e6e0640372e8c163d06e7e5062cc196043a5b87f77ec7fb3736f96735765dc992b49896c90acac4c864c2c12c18be4f55fb07429c80bbc18e0854b93b049896e4ee818b9360db9fe3b057d43cbf8c842410dba518041d77278cac175a621a06e9324ac13fa51a420a040064a4192d063b0192e07e062e59f0606099eec19367e275bd96a055a95ee5ea3aa0019286f806290192b064b018eb064b52a41f53a8ef8f98dc98e81825009430304b9018a73e65f4062dca8d9e94856c0dcdfaf6bb25a8116e21a540a051fc4ed9bac942a0400648dbcc187f0649819270639819280639d290fd81e018f95a60628c18f657a2f262b27fcba9409051f1a8d9dcdb994e502c14e36332ff5ee3e0fec430906eb10ca813224c8694c2810018fd061e418ff0648418e00648818e147e3f007256a4a071ab43fb6ea015c4061f019297b863c66f452f54fc9e13edb93090418f500632130579cd9818245af2a65bb419e55e40063e418fa063ec18fc063f418bc063f818bd47a3ec06e7bd7ac4a262357e6a9511cdeac4a5895f85ec818b73f1edc93090489d5dc1981826158bddc57856e56b4de418f25bd06b063cdf8dcc96f8620732225b991f018a487dba4a04192237cec6f93b049bac632a0490018f4061bc18f8063e418b84753a93aa6263fb2b13b35b95fb37d067063bdefdd9455ba2fe00fed86061fb196810fe8728040063d018f5065062b07b818fd3736bd375bac642a048690c2810dba2180406bc063c018f106163f4b0063e52bd2b52b96e40063adaec18ed063bc18ae063c0181df9df418f87a46242f063e4ac964c93b04bcd6ddfd3fb194e414aba7b932a04bcd2ac369c86014ab4ac0018e66b6063a818a9063acee5b5f06847786b85818f356b6b35d5b182a24391384ab099d84f555e25654a777f01ad418e9062a018ea69f894c841c85d502814a7061b18f5ad400638c183e6b3060fc18e50639c18a6063a1190ed985ed5dad41863
  | 12 => 0x419a40669419644730f56e13a7060cc197a772066b4e95ab0a81db41864061a03c9db06c1dcd3b11e0b88e2e666d15dd81a0b182a4b8d4819f13c40065fddbc19a00668819a30658819a40658d4811c83d018c189f59fec18317710ef0618c1838cba9549046b9c99dc53a93e13a4dece9534654644149c19712e8506d019744683be4362fc24192a15fa1fa8b64a932a04b33a66a0a95218058f4191bec54fb08187d2bf4fc6784ed003c0192b0e8153b00065e9da8197e064f4197f0ef6ed065d9ed0372e9a017e9767060addac1832437279061ade9c3ac18002e9d4812ba0604f72bb061e439419284e9b7c942a040065d9d9818f2065e0197a064e4197b064e91a43ac4c1fd0b9490668418bd6b62d0f5da039819a306288183228d95db439c1934065b02066065c95ed0d19e98fd8dc62644f506194ae5d90ae03a00065d41977064e43a9efddb2176dd2817e0061fd90ea42c17fa660dcaf93b058cdd6e8ca814f02b4b7ca32a059b13840065c51883910d50d9da1d9ba4c84241766dbae93b040064bc193043f2383690659818f401cec196f0e073c7a276173d73f00196a06395ce8196e064b4196f064b93ad0f50065a00372e8410e76aa76d29fed485da4b5e809ba818ed6f50fb0fc4640fd6710fe6be47c0bf001968064a8196a065ac196c064ac196d064b13a50ec2f5cb8192d201975064ec182c061d0193e4e206498715f981872065cc1964061cc1962063c12e92f05f7fb2a4241ecaf93b05cf43728ca010019640659c19680649c19694370b972a11ffc2060a12ed1dd2f85e90f90850fc5e58b45e1b8c18bb0b04b70019670649819684e44360b84b70f8063bd2d43dc18eb062e818a4063c5bcc18f3001962062f41964064950d42dc3a5ff9f81bc94802912c800658418bc731065881963065901965064901966064953890d02d99e8d99ad044f967c064ed9a59f9ad92b1add9f4da0186b0dba62805a853f802a588810f15237254af5240639d2c92c5cc018b64b36b80eb6ba0ed0a700193e064fc19610658819634bf43100edcb3043099d8d899e0d919e92a00064f0193d064fc1960065852f418205eb6e44b63624a72a642742600193b062d9cac193c062dc193d064fc18fe0658018ff42e0b0665201d9fb5cb419684f3064d59899ed3d5946277c5e07d7c0a5546280096523057ec025d49c10a609fc818215b84315b95fe5e1303
  | 13 => 0x419643a2061e9ae94e07dcbe93b049881964066ec1920433a63b90b04c86e42c1217630a061f2cca815320019be067812c44cc616a421066d87dc7e16f018f0feba9090447b40019bc066f41938066f8197f4af13110193c0ecba880419a54a206f7b20cba328040066e419ba066ec19bc066f419be065f52b04b9085b1820679819a3545cc1b018e37b006394b3262f3061f41b87a5eb01bc1ac0066e019b9066ec19bc065ec19bd065f12ac4b41964685061a819a21323b226e521daa46c1066a8192e066b54a801d884010eb621a90b041879061b8795eb81ac1a8193d0766340658d8e84900066d1e9019b5064c019b6066dc19b8065dc19b9065e129c4a5bd04061bcff16060c01866067856cc197e3ae26a46c53d0669c187047e5ae0638019aa066b8197214bfd14333600676a1576675577965e32b05cc920a5578081f18c8186c0019b2066d419b6065d419b74a53b906190edc7061d8187a6af4fe07e47b6b07e50019b1066c819b3066d019b5066d819755324a41261cfe53066f94c0197b3ab34453a7a8064062ec18bd00e9635072eba4ec12fc1f73ef2e9061cccb5e893eda0019ae064a819b1066c81971066cc19724a11230906ee06180192e066ed7c5bbcea0991eacedc7d94dc19a13b35a83b6066901867066a019a72d767b72d66f0019ad066b819b1065c019b2065c528048819393c183f066e819773a726327b6e9da41061065fd57fd06689cac187e66d67567946225a1f47780019ab77b066b019ad066b819af065b819b0065bd4b11f848033f335df400c840c16fd5a47fd736065d09806061b818721f23ea065a01866066986e9df53d9289bad1a1ff8ca0186b7e4071477556bc1c819366ae7787bc40bb02ccbb40066a5de419aa0649419ab066b4196c066b8196d47c0fe0668dfcdac446e93f12c183b064a5bf819733a323f7a66b5532065f019310659cd990fc36726ea5ec66aecba63904ec5afceb589c18610019a7066a019aa066ac19ac47a0fc3ae43d3ac670061ac186f1b777a4f347f65181df56bcbf51c51c927f32c006699dd819a70648819a8066a81969066ac196a4790fb06681b98fb887780f6066cc19703a023cecba90904877252e065e0192d06185f90197b331187b7a590c241964e93b059c16565219915981afa58842415674f352208847a061a8e9c1acea400668419a2063f419a5066991d1b842a829c18694fe6f306a5a96e60019a07700668419a3
  | 14 => 0x10695018a96b543173123106795ad0bdd89835d48601ba32109041a37865a32b04bc83619460156c75d864a04d659421a06a52ccac1eb3210906a53acec15781b72f8cac1a94cb2b0419fedcaeb3b061b28ca8156464a001a381ab00ea3220449c03fa8d41001a330608c19f5068d019af068dc19f6068e019f75261a807b067bee9084241066c818e8061bcd99e9c1e4896ea50c24100a94330418751fe1ff17b72cc241065bcbcc19f4216430a0548d086ca42a0404ff1a12cc345b8e001a2b066981a2c0669c1a2e068bc19ee068c06801cd7625066e098deb419ab0638419b72e92ad066e440c19ad0c8721804b985d8ffdbcc0067b15066810001a280668c1a29066901a2a068ac1a2c067ac1a2d5a94fb17d07051aad885888187b7aa066a01a35062faa1f65ac12819e52e5066a1fd11e51ccae91f14cc19a92ef00b6431061ee58a81065f15edaaff72d0e412b023f72cc241421b30b06a4ecc2c186cb42a04588361886017a32b01c0067f819ff43e6b56b40019fd065e019fe065e41a21067801a2257e4f01720652b00deada81dfc197d068a818b346a2bb7ea0cb962804ed90dc4065f4ab54a018242e00019fb065d819fc067f419ff066f81a2057c4ee1700637f70a32ae7ec67e77d068a01c91842c0ae5fa0d81ffcac059d5b82065f1dfd49c18232bf001975066f419be4ed16f63f065f819aa66b064ec0067e41975066f019fe16e061434062b01979062bd9a47b019eefeb93090419a813aa6b942a04369886010019f5067d81971067dc19f9066e019fa066e55d93a05a9d1af061cc193c0a8063fc1a20065d41a223b36c18ab06484183a062c419bf4c19b3066067a0de119c19eb46a062a074e5062bc8f8197d00753260419ee067c11b0182e066bd3bced9af4a9c58159c193c273065d59907ffadbe4ec1d8eb65a047f1fa2172e4e8185cb32a0518100019ef067c0196b067c419f2067cc19b2067d019b35701645cebc18a25ec5018a1065bc18a5230062a4dad184d378062f10ecc46242f19aa9a94db5ac9aacdbced8369d5201064ac18bd43e10e060e29f2cca8185da74a04dfc498ec486e80019eb7bb0659c19ef066b858137f97bd065acea418202eb06094eb1ee44f40067a819eb0659819ec067b819ad067bd5ac4fd242a06298f065a819f73a806281a95a80da08ac3bdcac843c6a636a37342e43f0649d2e90e8a1118818244e56b36ab75cb32a04371d5201062e818b77fb7b64277b50019e7067a01963066a819ab56813c3c1831310921769928106598187c3624274384327f9379462643b90b05bf1ac9a9800679019e50658019e60669d5944e4c07a53616b
  | 15 => 0x40069d01a75067c01a77069e01a37069e41a381e90bc4470c2067d01aa1064a819b173566e4e27614670f1069a80069cc1a74067bc1a76069dc1a36069e01a371e80bb07f4060818ef067cc2e41929067fc18e4066c1cd01a3d4e54e04e14e373c52b46652956f069a539d9e42bdd800069c819ed061881a73067b81a74069d41a76068d41a77068d97cc79c2e81f8f2457eb7f14690649019f2069fd0c02e01928067f818e3064b8186b4ab066bd2d5fcd8d5ced0e46f41a3c4ac47e4bf4e04e2065f818684bb1ab465068c1ba02069a12f93913946b02cc6fc2c45ec1a314b3062942a018bc0a74250629c2b9db80069c419ec069c819ed069d41a34069d87982e41f4453b0f00648c19f100cba8204192662e066b58d5384329c86014b64a3001a6e060f81a6f067a81a72068c42d81e8b141a664a600c87540418ff067b50adfb01866067b9f990d03214820166de965209040069a819e5060e81a6b067981a6c069b41a6e068b54f46fc2c81d877f80819ea064818a12dc4f01bc19a706989288a8c19eb7e36af068d82e06b199c66683f32a4001a69067901a6a067941a2c53c1be0b10751aea7f8ec17f6067a02b818fe6264b5068c81b419a552e06980a85aac19e9dcfba8a044e1ab0a846a71f6e5a810c762180400699019bf060d01a260699419e0069981a67069a01a27068a17954dc6e42b01c019f16818620679018fa068f9db019ec068f418267b94b2237
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked1 : empty (outer (pins false true) blocks1 16 500 16 0 start).last = true :=
  by decide +kernel


def blocks2 : Nat → Nat
  | 0 => 0x1004b45ac4b84bc5b43ac4c45b85bcf0dba988041a42983b83845c8290036ea0810fdba880448c4ec5803fb6a201dbfec9a044f3fb19464187dba6a0769fb1ac1cba651904369d0e0173a652a06e9f152c10dba7380400ff13d12013e12113f1220bd1231601610fe078552403842d165c5942d8032595410bd137c96510907f2594641edc651904031944c1ca965190520f212a0660e9078c965219041c01d948201504b5e12b0a00a687da96a0429838429c2f02fc3c43b69ce0173a952a0418254b042c1ba9dc1b07fb704241003c04b83c43c84c03cc3d04c44c82c01883bc30a51360b40a71290e90b7071c943219041b81d81b4012c12d0f012e0ac12f130071fedca19043133965ca1b041a42b01c02c000eb12912a0ed12b0ee0a90ef12c12d7490ea0a00043213041d95060112f06c12c0a00054211041941b4032ea4c106d066fa9651906a5948641067437652a041dc3e000e31210e41221230e71241250fc143b50c9d86c10f5876a91b043c0b0dc9648048002fc3f43803f83843fc3881f438c4804843e02f98442841d04941d950a01005432104032a58c10730740ed965321905a0a44c3c4021d0d010ee06d070fedc91907fb72424107200ca913043729ce01732a91b05e432510b05947242c1f9651090437194e01edcf96b0400af0ed0ee0b10ef0f00f106f0700f50730074321041cdb0f614321d0a01008742404381a7de383bcc87ca96a0400aa0e80ab0e90ac0ea0ad0ae0eb0ec0a90df0f00610a31c2ed00e03f2ea546413080e22800a80e60a90e70aa0e80ab0660ac0e90ea0096513043b8299c0043215043b0198d750dd946810ed07ea543219041a2ea7152c187ba96a06a5bd52c1a96c54b07b73ea6c10b8fedca59065b29528100cba5304f87ba54a042bc007a0b80b907c0ba07e0bb0bc0da9438042d5968388e0bf087320804021cc9010d87328043a1cca01642e150c842410bc0872108061f6e5a8111a3fb6ff26c10edba8804006f0ad0ae0710af0730b00b187dc96a04e3c1b61f729a813ea1ee5ac10b2fedc9590500dcba8806e9f25ac107a4a9b255281a7c954a05d0dca72806e9b256c15000640a20a30660a400000bf0419c290294032594c1432651b04c9d9468100a8763041a4297fb7196410b964380401d0c8c10a4ba7dc6b0403259141c96f54b042e9d0e010ba732807b6bf26c13a1fb69a810eda72805caa5068172a651a046fedc51904e964c51b06507142c1076410804006b06d06e06fba6dc5b041c82e990e01129b7152810019c1a01a41a81ac1bc1c7150c8641edcf54b069f715281a7dc43a07fb714241432c50b040000000f05f000003f05f000006f05f000009f04000033c179ffedcb5907fb72e641fedcba907fb72c6410c765480401d95101761f2e5a810cb96480432ea6201fedc76904025d90016ad50c864195432190403721c01974321904361d0e01b87f54b061ea55281edcfb8b0470dc873804372a6201a95cb1b06a72d5281361ea50e810000000bc1000005f04000023c100000df0400003bc1fedca9907b73eeac1fba9519041d950e01432951b07d50c86410ca943806ea7d52c1
  | 1 => 0x11b61e21f02ab27406c2792771b71b81f61f10a5347e83f72e20187dcb6a040372e08126db2552810fadcafe9b0436d90e01716db7e96b076dba56c112c72b651a06df2552810e6008e09d89e08f09e49e82947b07e07e89889f81cc7c09a48847c47c88b87cc7d089c023727527623927723b2782790a400edcb5047d8987b72ea6411f727b447e5f87cba6a07b6e9da4127b2641f6eba5ac10cba728047408812251008c09b88c49bc8c89c08d09c49c84c81f44947c07c41f81a87948e89d8c1f406b1a31e71261e11bd0af1ad261504a032e952010b8446e46e8321cca011bc129239608a6b954a041d69ee552810ca64380428828c1c07eb69ba56c1edca65907fa5442412090089c99499899c8ac9a09a41d0494329d0a011e826ca87c96b0769fa5ac1edca769049afa5bd52c10fdca880772ffa6c1008f48fc88888c98098459a1ee50e8126426522f1c8d001fd0ae23b23c1ff23d22022123e23f0ff06a1ac0be1621700098765046c45dc8989888c069c3fb61e0117a06c0b81a826307a22b22c23187b954a041b772f952c1ba9510907b72e564123e862951b058ca546c10cb9438048c08beea7952c1edcb509043faea201dceba8a07ae7d52c10dc86280763ae5a810d863280618e546c186cb43a041d8c4201431b50b0401e72251e92272282291a71a81f100764320420c5c45d402232251e922622712c22b1be1f61631fb22113d22c0079088888c7988907a089489911a41a5486985e48a85f06a05b45b85bc5d45c418c6f4585c1720bf1770dba548046c9817fdc9e54b0402990c816803725541edc95190436e90e01edc510904891caa54681ba4c51b06eb250e8100ba9510436e8ca01edb950904ca904281641950b0401b41f21f31b61f41b71721b81f51f60b606706806417616912f1be1fa06a1741750765108044bc5a85807ed21ac130177126137c96e54b04032590c117800764260771b952c10e107621080419c036ea0010680a5244b84b01c84ac2907a44e04dc4f02a04ec29ae9b152c1ec6f54b0436990e010a60a80aa0dba728045e1ca990681da6ec5b045e3fb1442410069478c69879069c7946a079879c6f8032ea441edca509047b181ad1e906f1220781301ebe543219050ca946c1962a51b06592946c100a964306a5b952c1dbae54b0772b952c187ba43a0436e58a0116c063123db9e54b06506942c1ea6f54b04491cae506810640dcb7280436dcca01b7ca43a040171000001f046b85c46bc5c86c05cc4b85d06c46c81cbb25946410e9edc965904032e588112c0a207107200b87630448428c2905d86c80372e5410710b800fcb950428c39c5ec48661f71ac1b87dc6b041c43fb662010fedb88041c028fb65946410076436041d8c8201c963219061ee58e810db9638043f658e010e8edb95190403f72501476ebb26c10bb0ba95480418c02a594c1ea9651906596946c11710fea98807f7284241edca51907fa994641952a10b076dfa9ac173b952a0436dd0e010fcb73806df295281
  | 2 => 0x12f42f533233313e40d2b12b213f0691a62a62fb33700ca96604ad04ac39898c5b4a9c9f4ce05bc9b45849bc58c02a59141173a943219046e05a85e49cc6f49d06fcc883e1d0e012621e027c0ad27b17ab6ca54a042cdcae946810affea5109042c36e7a96c196ea54a05cae5468187fe96a042fc02e53242e81e71320b01a00a30a600c88c8cb98c90c94c98332a1612f57032a552010ae07c00b88c88b94b98c907904bc89c1e442a40a0261648869d0c86410702792210dba74804285417b00afcbf4bf8bfcb889f4b8cc80c847844b08901d8a847d87dcc941f48f88e560c7e0bc09dc2ac3ec8dc19fa594864106c2a707d07f2f422b0a11792f22672711202782291bd22a27a486e402bd2fb2fc2fd2e027b2e12fe2ff1bf12a237505c89fc7d07d4c8c1ec025504412740a80f82342392ed0094211041e81f0bc45d821d0c2012ee07f26d1ab0fcfdc921904286eb2552810dcb7380402e9cc81203d03e46c6e9724ac1432a91b049c10e948281cba910904025440c1652910b047f46bc8e402af2ed2ee2ef2b22f02f11b10fc18bd41b41ec1c05a81fbb6ea4241edba919042e9952011f8651a90b048d07e002aa13b2e82e92ac2ea2682ae2eb2ec1ac224382bc8fcad0bc07b47b8372e5a012b50cb963804ae0ae47b81cd7964321905b16416a2362bb0ad2bd0b0eba9519047cc2d82dc593fae54641986321907a58c86410b70dc863804c0d8643804c86cb54a0402d944c1edcb51904027d2bb2bc27f2bd2a023b2a12be2bf2322e31e01e12342ae1e333b72e42414829880a300ba913041c078832e9ce011e62231e7e96510905946e42c1dcbe96b0432d94e01009d4ad09dcad49e08cc9e4adc5dc388b060104a88dc8a86b01c7b6e1da41172183a0716c241c41bffa594641071074073009c8ac0ac49d0ac89d4accad06c4a949f21dae46c12a01c9f402702ae2af2722b02732b12b22a46c49469cad87ffb72dda412a01320cb74380432e55201742b91b07b72e4641009a8aa0aa49b0aa89b49b8aacab02dc8a88adb1c6bc8b07fc9d0ac08b82946f47a47dc9ec222154360a81a1bf0af1f8009a4a9caa0aa49b09b4aa8aac5ac2d86b8ac03f88acabc71e82211f62b10e8542948cc8287cc7d04907dc7f3b6ea56410a70ada7c943a0402e9c8812210f326df250e810640f32802642a22a32662a42672682a52a61660b12242250b2546a43e47e49b8aaae1f25ac122707e
  | 3 => 0x100bfccf4c80cf8c84cfcc88d80d845b1e6c9183329365402b8afcb809f87d0ab05f89f06f0b8c3d49c8500a9647046885c511c4acca469c9c8698a905fcb00bf46b8ceccf0bfccf4c84cf8cfc7fdc6471002ea58c11791212b12773263620ab2bc2bd16a2720752a936417b32c32d1b90076326043b848d916e0fd1241a43621271262aa36412112912b12c12d12e12f13007b13113207c13312a13400bed9087bc8d01c402f93373382fb3392fc2b733a33b543589cccfc2a09e09d87887846dcbea9b049f8c8c2a49b002f73352f83362f93372fa2b533833959306f1c6b08b88bccf4cc05d09c48c09d0ca09d87b06f402a544c11bda965109048c46f7b6e946411e02611fe2311be27a1e123b3281e327d2a31e51b71e779ccae86c11e3edba1090478002f132f2f22f3331
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked2 : empty (outer (pins true false) blocks2 4 500 4 0 start).last = true :=
  by decide +kernel


def blocks3 : Nat → Nat
  | 0 => 0x10e874280402ea58c10780c76548044c61f6e5a810dcba8807fb71da410dc742805d3194e8174c953a042b82d91521f725a8106a74a953a05d2994e8100a7433046a402ea54c1ba4c53b061fae9a81fedb959043ae90a01ba6c53b043b6e9e0142a631a06e9b716c1963c51b07fb714641007946b07a85dc032e9d413860fab74c53b0481891c01e21a91e717474b963a05d2a58e812802a1d8c10f50db7428054fedb76906e9f71ac10edba880401ba1bc1a11be1bf1e01e116000ba966061eea5a8100b87630448c02e9d9c1fca965906a5b14ec100ca96304032a5941ca96519044802e58ca01964c53b0509d94681ca63219061ee592810ba74280421d0ca0174ba63a069d314ec10eb742807aff29e810069469869c5ac6a05b06a46a84dc6b04af72e1da41fedcb0907fb72ce41fedcba907fb72d6410b7fedcb19040261d8c10b40ea00cba80045945b59a97b96b043ac2b0372a5e0100dca84042d04e43721c2010dc87380419cb540254c8c107e0bc879320a0432e54e01a9cb53a041cad4c84241fb53209045bfb73ed6c100fb9550590a4c6c1681f1c004d05c84805d43d0024c84c113776ea4c8641066121d2a4ec112b0fb185a03a02faa572c2c120016c060fedc65904032994c1005a04b05a44b45a83e05b43b019c32e5920112f532cb1b042c070b387a953a04032a54c1a95cb1b07fb7256410bb64dc93a042fcc341b028401601241611251621650e413600fedc50449ee54c86410fd0eb0a8a6cb95a07b1be56c1edcf95b06a472c2c10a70dca648042b193714e810ec6428043b590a0164cb93a041801d401321331340f81350f91360e413916306d87a654a044843ec1d9502010076542043eea572cec1a65cb3b04321d520106b87a952a040372990112206a653cb0b04d549210a06a4b2c6c10e7875a92b0448c1d48420106b652cb1b06a4f2c6c1076520804900532000418e4cb2c2c1edcfb9b04c65dc93a04d003fc4803904842bc492e4c84241321cb0b061ea4ca81a93cb0b04188185972cca81fb321090403ee4d41edcfb3b07b7ee5a8165dc32a043b595201003c43c83cc2dc3d02e03d428c3e00372e901edcfbab04383fb72a6410b6fedca3907fb729641a87b96b042dffb72e6410e000fba95041eb73aea2810dc87280429910f8879532a07ee994e41fba95390419c32a54a0187a954a042e9972e4e810b565cba3a07ee4c8641fba931907eea4c241069874932b0550a4c6c165ca32a042dc1d948601521930b0400b907d0bb0690be74014c84c107e6c2b001d95101ba5321907ee9486410764328061d294ec164ca53a061d294ac13861c1adc9532109042f42aee9be56c1642a91b0432e99201002b840c50a7187201f400ad3d960197eea54641fba95090590a546c10a3f53210904c86542c1ba9f53b041d800a52037190a010ca6428043190ca01dceba6a07ee990e410018828028400003bc10cba5280432e94e0106100a5321054caa46c100ba95507ee8c8641fba9109050874ba3b054ca442c10743208040070581cc1d0000033c100ecba2056feba6590403b72dc1feba909059feba929059feba95907fb6ea6410cba638061daa4ec10ca9538058caa46c10630763208043721d201874a92b046f953209054caa42c1ebaf95b0436e94e0101c7800000fc17800001bc179f06106b0cba98804032ea5810dca988043294ca0107654280401950d81feba91907faea4e4187cb96a07fb729a41feba5390432a4ca0165ca93a04321d0a010ca6548061ee952810dc654804029951c1542a91b07b73e9ac1a64f93b041d084201f932109040000000f04000007c1000002f04000017c1000008f04000027c100000bf04000037c1edcf98b07b73ee2c1fedc86906e1fe5ac100987650403e595410c8654807e54c8641f986539041d94ca01
  | 1 => 0x10ab3331be12e1e50a83351f684a653a045f0210c820113206206641b0fa00c8cc98ba8ca0ca4ad4372a1201238a87c96b05b0dba84804294ae46e596002ff3212e53222e63233243253261671683022320f716b3441701b73870e35cf0e26104c032032232400a9635072a594a41009632706a4c84241007652404a2402f82f92fa2be2fb2bf2fc2fd2fe2ff27e0ab741e0689c22b00765340401d0c9010bc50c9d946811680eb284f44f836ea62010ec160ca96509046afb6ff2ac128b1058c4fc29c2d41d884201172a58864100ad8bcc0258c8410b284b962a042c002ec2ed2ef2b32f02f12f227e445a05d81b01f88c44d88883d070aa74a932a04d0b60b7382fa9f194e812a30b72a21ab1a30b9b87dc6b042e83b6e12010aa00ba842042882a898c2ac2b04e002e62e82e92ad2ea2782ed26c07c07b34e0a91fc0e20b8008432404b381f02c81a612a54e81603d4281a07e6c1f43ac02e32e52e62e82e92752ea2690096513044c84f802ea1d411f422d12a0e92305992a54e810ee1aa0dca748042a402e9d08100af4afcb80a90b84b88b8c9bcb9098c59e594c86411381261f20b80e40095435057071070fedc539054cb246c12b60ab0dc954804032a55c100c965104032e95c100fc655072d4c8641eb7fc6b04412c1290b674b953a061fae5a817002af2b12762b42612b62351241ee87b954a047907e87f4b0f7ba9dc5b072ea546410680fdba88043c48981976e7f16c1edbfc5b042c1936d4e810a91755bb7ee9a81a64b53b0402a52a726c2aa2ac22b0c7c43b83b07d32a590e410c3e402a326a2350ff1b90ab0611aa07e08742180429002a12a22a32a42682a62a72332a822712b0fd0eb0e32ad1b71ed07d0a90ecfeba76906e9f25ac11ee0e7cba6439043aea120100c96530619254ec11340e00e12c40b70790a7432806e9f152c1009e08fc9f09f88a8e3492753f254c86416036e54e01581f7ae7f16c13436190a0187a642a0763ae5a81073009c49c88e09d49dc88c6d8032595410095321061da4cac12c69001d90801c53210907f14c864100fc95504b281c7259086410ed874804bedfba8a0612a54a81ba9fc5b04026622b26826a26b1eaba9c53b046be12a4ca811b10b40db964807b6ff26c143f25942410b20842108046e8c85942c1c96f53b042b402221f90b93208040258c8c100b963404023723923a23c23d23e0dba748043ae9d20107f1271eeebafc9b042e9d52010edb74807f2594641b7dc96a043c7fb724641a7c953a069d7246c1a65c91b042e9cca01327510a042e995201f96510907aebe5ac1008988a08a47b48ac6e08b46b01ec5945c81d950e010e4fcba959045cc03150d410e4075b87c54b04fedfcb8a043b61ca01007fc8848887986c48986941d8361d0a01
  | 2 => 0x403b33b53b637a3b73b83653ba33907d0bc06460884b988bc02a1d9411f42e82fe1ae2271fb0dcb968046e4c8099b2e4c8641132864a93b04994cfc70f51222ee00cb953046ac48c9bc6b8ca46ec6bca149ec9c1936e4e81932c50b04783fb7142411e20ff00eb0eb8ec4cc0c34bd8194be4e00ea4eaceb0eb4eb8cecec0cbcee0188ce01cc1a61ed9528127837427006a0693323a287ba64a0437294e0137d2fb0f206a0f40c6981b4e06c3c1ac9c469c9ce1ed90a811c900e90e98dacea0cd8eaccaaeb725681b6dc95a04ae0bb87a036d90a012f0edbf95b043e49b7b7f2da81edfc96a06d9324ec160037c37e37f3633a03a13a232e3a33221f31ea07c087e0abc384d1be2b21e507b1743720781ab1a40fe0791f20be1680bf1ef1761663a933d00decdf4df8d88dfce80e84cb4e88c847c8380c2ae1f71e90650d7654804ac029068878d91d706e06f7c69ffb72424116b532c90b045b47ac5e8ce4e94983b5fe5ac174dc53a043b5d0a0100dd0dd8de0be8010c80810703310874208047972e9946410ccb87944585c44a803703723733373743753763222f6062102d41e4a8c7b0a98c801b41e81c88945e0898cb85d41b8621a60f0ad0fa4612e98e8132c1e3fcba91905316e12700db4dbcdc0cd0dc4dccbfcdd0bcdf2a01e90762a32b917522106f2bccba9219045c41a9736912f32c0a82612a58e810fc00ca96007258c8641060c953209061298ca81fc93219042845f04ce99314ec158036436732b3683692f62ea38021d91c12760611bf2790dcb848042190ca01169241f83acdc0bc2e9b256c1cba910904ba612e94e81cbaf95b04c804f4e0f687dca6a045a699324ec1fedc93904033933c33eba9c95b044d6e1f25ac11f81371640f000cd8ce0ce4bf4ce8ba0cf4af09a46c941ee7caa45e09b0a884c84f8accc07c2a5cba9509049d01c81d86b090858ca0b71620770731f606112812b00ce0ce803258dc10dc6328043d83d32e9942410fe0eba64804032f3322f63333343352e13362b51ff00a9653044986a81cd72611702641a5177136304f48283610ca01069280361d1010ef13332a27fc9321090431700ad17100c9635043ac5ec3b03b8032932b32c2f032d32e32f23c06c06b0f40f50671732e20f6123543e003e58d410fe1790fb0ec1e90ea0f900c9cca4ca8bb8caccb4ae4cb8ab4783b73e5ac123906b1a216823c071
  | 3 => 0x14374ac3252f30fe3754d1c4bbad9724ec100a653306e9724ec10dcb648061f72da814772a154a932a04029509411c3d4eb4e844989c0032a40c100ca913051d91e51e9486a42c1321c90b07b73e4ec13e13a7011e91f11f51fff2ea424112a463471474321a90b051d21ee8ca81cbaf93b04047347647742513a12e2a037a274011c91d11d50e51d91dd0911e43d4bb803f724c13a743d3a00e1279109f8dd08a89c8de059c3881e11b9976e4e8107a0bd2312b60eeba9dc1b051991a4046e470471435472420475cba931906ea72cec1cba930904e841d9506013b6436541930b04ebcf07641080519503b13b05597724a81081c900684cab40469374ba9c32b0592a48681066921c30b0404624644654294664674683f44691e700cb962047c9e078009653304aa43dcaf08b4dd8eb10b0be49a2a1f71ac1cba95390500733c1d90860132d2b237c2e5930cac10773300095425050e01984b325484241cb32109044bff0c8424164a932a04dfeea7f0ec15c6c09f0d97b6ff0ec165db32a0404344374383b913e378874b93b04032ea5410a2010c0fdd0d8f8819c7a46bcd988dcb1f1276010bd0c10dbb7f2628100eda84050e726194e41edafc9b043619520100da9640763ae9a810da654804188042642842942a42c3b81ab1b77402594d41965c93b04998af76ebf26c10bb2681ef74a632a05d2a54a811c4deea770ec1fedc30907fb70ca41952c30b065970cac12fb00fecff8ffd08108a4cb042c100c9323041a802e1d941fedc10907b70c8641865b93b064cb706c1ba6dc3b043a19520122500eba64043fa1d2010eb654807a3f6da81b65d93b0403ec3ee3ef3b33f237e3f323fc96530907f2594e4116f17b22c3203b6421530b04a8963281ec0087424047b07bc21c842011fa1a8cba6539048b1ca99468122a0eba7280403e33e53e63aa3e73e93753ea369074208fd106a2f932f0b10ba1eb168332009653704e27b0096435048e051a174dc63a04323306c1ffed7fc6b047904b08985d403be3e13a53e43701631ae0fc2202f427717f22322400ef4efcf80f88f8cd8c2e81acbc01b08c08b48981cc2ec03bc3be3bf3a33e03e13e236e3e33621210e506d2832382f23280e607716106a0b937a1e42750764208041cc70f317306a17b22e17c22b0f40710f500ee8ef0ef4e84ef8efcf80db0d801b838c82362241fc2f00753c4fc5ac7890273073188c421e117b2201ff0f822d2301e812e2232210bd1701fa12723412900ee4ef0e80ef8efc4f8021d91411bb1712710076422043bc5bc03b6e10117617700edcee0df0ee4ee8eecef0cec8a8598c84e843ff2550864132312022612216a0fb126
  | 4 => 0x55a0cfc70a906512e0662e60ab06700feb95055fe965390761fa5ac10d8754804cda1d6a4ec1281905a4bfc49005315335344f85365374e353800edc8704ba4fd1584eb09bc5fcdc91983b21d20112b0a140cdfb721da411251f833b2b007f00dcb8007b72546411f32fe0671ed281b0190732632508aac188052d52f4bd5320653fd4f787a632a04be0e1640c4a509d4c68126b06b014a94bd2b8df86dcdfd3d01ccd075f96310904e012b0df5f2f20a533674a532a041bca90ce90a94c681014994a54abe594c641653c91b047f13e405205225234e75264b25272a50e0137c965319072594424124adc3e8de88f4d810d13a8edcbaca3253262732bf0ef364421510b043e0d884d8c846b04e84dccc1094c428112ac96310905ca98c681013e53ed3f13813f93fd2ac032a4cc1368feb8769044d4dcd0b46f8d814a0bfd3981c042b02fe32412e965c31b04adffb70c64133b0f6013d12ed3e53e929803b6e1812f3429edb8769046f0036ea0011280e3013c13c93cd2dd3d53d9289612e36c4234263635212f860ce42bc2f86e8206906a2f01b72a92fd013bd3c13c92d93cd3d12851d661f25ac11b81ec36a1f933042400dcb8204bd4e8c9bc31b42fa2a61e20e00d842180469caac04eb4ed4ee4ef4f147d4f24711e93af4fc36722b1f613a0e72f33a175c2438862ae1262e1294ca8100a65420468c1a03ae95201f96321904b8404e64ed2be486ac9fc4c5947f06300dba640436d952010138d39d3a51d53a84b02fccfc88c4c84b4bad5082e8aecf1a83ad27c0ad5d3846f004e44e64e84e9ba6c93b042f4ece58c842412ae0bf2222aca75c93b04ae46e0e4bd217530a069f24ca810ba72180404bb4bd4be4a24e146d4e2461007432004cd83e0fb4bf0fc1298b893af2a594e4107823b24abccbccc08e0af03c8029d0c4117d2e517f160ba4c93b069d324ec1a65c93b0590dca72804ab03c03b83b1086a42c1f96530904b9cab004b14b34b44784b64b74634b812a3a13752ff17b0ff1ccb4480f9d1f4be9388ac4ae43b0ab8afecba99044a8fbe196a4ec10a6d8ecb6a07b63e5ac1292e84f9542190404ab4ad4724b04b143d4b212437b2f90f93273e12f44bc2b306c0e606e1253ea6831c04ac4ae4b14a73f61a006e074012ad2b12b52c1d7ff2ea4e41ba9c93b051ccfb45b81b5291a3f03b63ef129221b65c32b041c41bc04a54a74a84a94aa
  | 5 => 0x1116e489489c05ef5f25f3653c90b044e978cb9805ec5ed5f05f15704601e64612792715b60e31350ef2742e51372760f122b631c90b0405e85ea5eb5af5ed5ee57a5ef56e2614b81a94ac2b2313f96d179fb73faec10feba880403fb6dc100fecb704fb02e08d3ae994e41339edfdb8a04523c42b1a51b000cba93054804e44f51dc5c49915c4fb93c0f893913a04e3b24c82411e722dbaec95a047a56d85c56e405be5e05a45e15e25e35e45e507317f07b1264f52a85aa07d07c5a827d06f3eb4f3105193c88dcefc724a38d16a2ccc49801a0690f4ed5bb4114949934ec016f56f96fd68d78169178578978d79158d0e41f4f8d4a56a48b4032ea4415a65a53e552b4244254f15adfedca2907fb728241fedca19053b4ec41b8032e94c1b87ca6b04032e88c100cba33049d21dae8ac1783ecef97588b50a419c7d01cc1c8ae0f84ed4361cca012c4fd7913bad9728ec1b95ca3b044c4c905dea55086415ad174321ca0b06a5484241fa3210904ad13d7b73e8ec164b932a052e72e7e8ec14b922c016a96ad6b16b56b96bd6c14bde1e2532ca1b053d01821d254ec14f687b953a054da59294ec1fa53209051edcfa5b072e7e96c157f46da964219051b87f488ed9314ec10168568968d695494fd9a5105b04605ceac057e5a05655a25a35a45a552468fa13a96bd3b56964ca3b04fc8fd0e85d3294e812edfa5321907ae7e96c100fa65504ba7adfe9ac13f2015e54f95ed5f15f53f4a8949525a82c8965ca1b06597282c13e81294c842412a4337962ca1b04a9c05395764f896ca53a048d0f88ab4cd4cd005705364f622e0dc964804df08bcca3ea590e4130056f5705345715734f342e3002a595411bffa9650907ea594641a95321904ef212e54e812a432b4e432ca96f53b04ee0056652c56956c965ca3b07ea594e41edfa98a07b73ea6c12fb36f0158558958d5914a159559959d3cd39d1d01ac5fcef4a4775723690032105047b93c01d4c82010a710ea01a02e0fd14b88f4722606c2f212d2f826f06736636c3b217632232084a962a04e9258b0c6c113e069014f14f94fd5815893b958d3dc4e0b42e4fa287d01d8da48dccb94d18cb246c100c653504053b52053e4eb5605361e84a53ae3ef17f3eb0ed014e14e93fd4f54f93a94fc5d8ed01a51b94915a4d80ea020f93a11b14281260a80fb1732e91354771b20b01a50af014dd4e54e93f94f14f53a54f8e9c1845d4ecdf46a1a646d4293a0
  | 6 => 0x1ed7fa6b04be8bec06706716356726745f43b84be4ba1b65274e54e167f4e42fdca5321904bec44ba4e64beedfca7a04be0ab4bdd8cb142c12e1019b18c19b59b99c19c4ec6a5b716c13ff2f00eda98804ed7b6bf16c12a974da53a04bc8066566762b66862c66a5f766c5eb4ba5a45b15b44b70e93ac5793b962f4ae3e2019919998a999d8ad9a57d99ad7a8cb82a01a14a15e96c01a41f82841fc2801a96cc1ac1b0ad05e1190ee803b6e081dcfeb8a057312dc3a874219052a86a12bc3d18ac4802a51b82bd1882e405f25e60a0093d835f0019859897c5998ff47cd8ace99694ecd5f8063e6606616256626635f06655e44b35711cab56a90e81d9442015ac2af14e8d5f2ea544241ba9ec5b053e8ebd6dbb14c86414fb2b04355612b62af2b14fc5270138cac4063863a63b63d63e5ea63f5be3772b152822656b2a75a44343ad2e85a75772b237e1b04e22aa4ee2b05e8018dd8e58e98ed8f57a58f96f52b8fc17d91e4af90f5190ee51813e10a4237f4614636664ff6642e22e12e3018d98e18e58e98ed8f17a18f56f03a92a4dd8014c854137a4272bd52747e78dbc7423ba9c91b0559c014c40c10662f837542842787a653a04cb821cc420132ea73c91b0509d0980632635636428651c90b04ca5898062d62f5f46316325bf6345b34a256c57957c0a94760723eb2f94285aa534018b18b97cd8c18c56f98cd6c825784283ab62957b4a13e10b957f0a837247556b0713ea2f84275a9533018b18bd8c16c4cd821fa57027c018a98b58b98bd8c16f16c1284dbd7a4f8d1b10dceb3fb724a414ea3fb2b10bd00cb923049ed1c402a5d9c1421dae4ac14375391aa2eb876a90b044321760b0460a973280406225e95b45a83323e5538a62c91b04cf4cee12e98a812fc2e10188e5cc842415713f43f142c360017f57fd88179188588988d6bd8918b8b9d384185643f5334ef5ea1f91be00fecb50566403fb6d415fa0ecba88043b2e12012693f9716e0dececa1f2a5a813e617942552b2bf3ea2a02bd27c17d0f63459002d950013ef1f10edb548044d852883b913717d1f533813813913b13a5f417e2efa7dc32a07b6be5ac10eda7480405f25f45f55b95f65f85a484b532a0588949c7b4cacaac2dc4aed7718e812eb0039dd0aa46c1130330017bd7d0236c226
  | 7 => 0x1edc965904ad52993c5b850ecd890800372e54100c9535051f49a93edc90db4cb806f46b86f56b96f66f8152d958c26bc6276261a21ae17f72301bcdbd5bdc8e54f9c8929806f362562413713813917a13c01bc5ad5bc9ad9bcdbd5bd99d528074eb72047966b17c4a44351438d5991b83092cd5814f05fdae589006b46f16f417a3fc1356b801bb5bc94d8036ea4c12ed2e20c3e806b26ef6f14ad4b04af53c01bb94acf85080f8006e96ed6ee6ef67b6f02e506d06e3202e600a9633056e0ef94c4b8119cba4af8ff83d806e76e96ad6ea6ae6eb6ec6ed6796ee2d6ad1b0bf468cb914a57f56e4b8e59770ec1fec6539057e6e9fb1ac13fe37cda7ec6b05ab52c48add52c2e418ee48997a88a03a1c86010eea7d932a04184aa819bb67f0ec14b8baed96a0406be4a16bb3782ac0622ef7806bd6bf6a36e06a46e16e366f6636ee3e746246e4ff5f36284675763f76475223e54b309280fb4fc4fe45ac41253ee6a701af9afdb81b891c50332965c50b0440c39c88006ba6bc6bd6be6bf6e066c3f752337043f2bb4fc3a642e3723b15730653306784ff32f47947d217650a04c87142c11fd0e401ae59f5ae9aedaf58f401d8c8813e236e1611b90fe0052103059fd1e1494fc4dac06b46b66b767b6b86b96ba6666bb63a43946556d4f65ea5a66a04f93ee4a232107052b0652e546d4fd87da96a0515263f21b64a3965c51b046f509caa13b46f922db8c1d94c20143b0053101052f8fb55b82f8eb428062ba532c10b06597042c1a7dc53a04c9d942814a201ab5aca9cf706c157c4a04784a1a75dc1b0406aa6ae6af1aa346819d29d770ec10054213042d32594864174a652a0406a36a56a66a86a96356aa6294284344ec33a4e566f53c6742f04e87d3e53e8cc8af1388d6b426400c653304690ae0ae4994fa469cae89e081a82bc87eda6a043b69ca011a772a951a0432a11ab951c30b046a418806a42aba65dc3b051d0067d67e6a2a74dc3b069f71528166527b542c30b04067963d67a63e67b67d67e5fd3bc66142836e5e33a12e34215e64ee4a53eb3633be2ed4b20096503050d13bd3a12c078c2e590a01076310805085942c1931c50b04ab1caa4c681019c98d99cd9d19d99dd7d8d8d39c35312f747663a1214795a50b85a40fb12b4e36a147a0e90f50f60f80ee
  | 8 => 0x51b51d4076476672a76772b76976a76b6ea62874f156b9ac162d0dc02ea58416b21ad42dfeca659057f16b53cce0eca988057e92f91991e56d91a540f447152447247501d81d89c9dd95d99bc9d9d6a4664b67672c095a121d2d90a81d53c42f8eb55903f0073f7617627267647656f176662360a5b25a16756ab72b5674463a90ba4b51a9429ca64219042e81a938c2b54b8f5f7fec6519055e13dd54755a2b87ec6b055d4f0b90a95285d4a4073b73d73e72273f7607616ed6e15a45066713ab563343f72e20117f4b0cb876390508d9b1bc81952f85437297c9cd93f13cd1c4c9c7f11d4c0f73ef3f14300a46f7007632605b468264962c51b04ce1e5724f6492acfc9490fa0ca1da007391705b20019021007347367376fb73973a6e673b0602f4063359a9c801855f65508424123753b148d92a56981a03bc2c54dc07327347356f97367377386e473957b08b78bc99a19f92c5f2f66225a710bdd2a0cf5c33301cc5ccdcd1be1cd9cddb8dce1add0f15e8fa0a752d8bc55cd99d9f5c8aebf7268115d5e937a1c03f72d014674a50fdb848055cdb9c18c3b0232f5c1941c93e8d941a13ec901cb5cbdcc1bd1cc5ccdafccbc8e493305f1192c87b9c6a963f56f663288e0cc8bc83f72a20100a964205cf01cd9cc032ea0810fba64804d80a2e806520d90bfd1c05901982989b84dcb01ca1ca9cadbbdcb1cb5cb9ae9cbc5b03957b15a98f9bd04b458c5904b92b4ba12e5aed1f97851815b518403f6e1011660e500feb84041cca328232edcf53b04ca25970c2c1329954c32b050ad8899ac2fc6327521c30b052843f61d201419f41a41bd5a9cc8998b88ce259714ec12e32f6467320a7dc52a044b406e54e142e4321e201bf5bf9b8dc81b91c85c89abd7633190ddbe844e05224310d2c03e16c4ffee4b286c16e616401b850acc42c6e501be9bf1bf5bf9bfdc81ab1a8158d2f52acbecf4364b96b53b03b23f16b8fc9320904db8bbcdbdc46d72a4364a301be1be9bf1bf5bf9bfd9f8729584bc8be4256f47730cbce72967401be5be9af9bedbf1bf5aa5bf99f42cf6ea1d2415ac
  | 9 => 0x1060b4182f060c1fd018337bf060d10c86a84e4fb5d8dbfd7e04e8369d5201634cba753906e9f0cac136d0da7218040060a0182a7ee060adfbc182c060b9ee9eb83957ad1c44d0fa0fb169c2d08420173d56313406552857d62f2cc53406362c5374be4bd2ea06a0f14bf79b4e1060e10f844d0b29930cac14036e992014600018247ea7eb060a5ed8182b0e1254c76e7b0ec142c73942f00dba8204fe43fb6a201da6ec3b04fea996e4ec133b87dba6a04ced6dc3f8c3f7357ac07fd7ff7e37e40608418237af06091e8c2e81d98916f43fb6ea015295383bc006432404f811a9289cc5bb4ba43ed4ec96439040372e4c14fa56f4d88555290096213043892b4c6f3060a5bd10bc5d212994a814323331f5fae9a81333fec32190578aea7b0ec1b65ec3b04d9763fada813e901fc5fc9fe2ebfb26810fec98805fef63ee9a813e33e501fb5fbdfc1ed1fc5fcddfddcc03b724c13ac57d4aa7220f95764ac5f4529561114ac6cc6c18fbfb1442415abdbfec9a0407e97eb7b07ed77b7f076f0a61af4a75fa4706ff2244a906e5a95f063b00d8742055f83fb5d201573d7eb96a0407e57e67e9777578876a92b059e11e407e37e57e77e87e9658b027f472e144fd3cd3ac07e27e57e77e807fec96539055987edc6539041c93e007bf7e27a67e47e507c0eb37f6280c3b13cfb2588641101c072f201ef5f81e91f85f89f8ddbdd8c3a4df55b93e58983a959c8891f00372a54114baf6ebb26c1edba959042b5d4f7712e7b2a1da4101ee1ee5ee9eeddfdef1ef5ef9da81d41a83fb6d2016200e353c63a6ed4ef458f12edc65190403719541b87c62b053805e3b71442413ed1b107d972c51b049d6d365ca810fba84806ebfb66810a0d97e53b0771bf96c1fe532190407ab7ac7ad7717ae7727af7b07b10685b047e0b753036b6d8b82e1446a1f5edca65905dd3b2a596412f14ae5f90657ba0f94b14b50db9628052e064da4e0b8dc97a07b7188641dc6ec5b065d318ac116b49001e8de99da9e9dea1ea4180ac97b2a5b196c10ae36253300db842041d02b94ac3fb61201dbfecaa050fbfb2596411761fb1ac11eb1f81f6e7b16c1fec530904077a77b76177e77f72000ec655052917f058002e5d941b87c53b042e5cca011e4a97c53b0763b25e810ba9748065d314ec101dc5dcdcdddd1ce1dd5dd9dddc8dbdce3c1f4cc52b529508c1f8d73bedca639046e8a903fb6e201111fe1da8cac147600a3215043a466b822977e01db9dbdccddc1dc9dcdbca58a8c6c1962a51b07b6e946414faedca31905ad10ac891addde47b13cba94c8641527220db9ea5b04076776b46a476
  | 10 => 0x10628daf07908c9ca96e18b42d94855b9afc8cd7d8eebb25946410b666e1796760b2edb9519043b15945e48c87cda802ab2e9d46410aa3ac3b6063956c18f96c69ee54e816aa0720018b3061e418b6062dc1838088472062bd6f5fdd28548c0062c418b3062d01878062d418b6062dc1863062e0183716e1c6f51c5989481f9dff5e85c986f818204754f14763357236b95a807a6199969e5928cac1063859254ca816f84ea0ee4725290b247964a952a043fb61e010ba4744a67f54a4865a32b040062ac18ad061c418ae061c818af062c018b1062c8183116872262a0a40631b763046b6f50646f36f45b81b86a321bf129dbad9bc18bc1fb27aa594241781bd6e0198cdc7ec3faa6201605a5784eb3fa9942410ba644e96d36dfa9ac1b7ca53a0436dcca010018a6061a818a7061ac18a8062a86d15ec6c11913061b95e86c430dcb7480480b50e3067062d1d0018a20629018a5061a418a60629c18a8062a4182813f115d46b9189d2e4ca817ed062c83e06b9fc0cb9b2eb2fd3b5661133db9e53b0400628418650628818a306294cec2f851bb728c24106198720b9df99d2e94a81240061f0187e06188187f0628018a1062884e46b0a1a86216e62c1866062b4c3380bd965a53b046df28c84241fdca309056c7b7294e41965a32b065968c2c11287be1be314868c2c132df294a81001873061d41839061d81877061e0187913032035fbc68d617f6bd32300ca982044c8183c3530fdc98807fb294241dcaf53b0569cc86942c1965a50b06df28ca810fe1b4db7ec6b0436dc8601001869061ac186c060c0186d061b8186f7fb7ef12666e6e01755ee4290625e841dfc5d800c840c1061e46e19c394c842417e35fc1b86252cda85f95cc40ad0f957fdc6e53b07b7194241218a5ad8006190182b061a0186a7f61215e94244d8bda99de89aee9f14ec10625b90da73280418a9f6e5a8117f078ec6f53b07fb19424100c963305889abc00609018610618fb2594241c96e53b057fdab00060e81821060f818607ec43607a0794a33fa4d6e457704f22529003fb2d0153a5af2740706605f913952e3fe06936eec3210906e9bb0ec14f1001836060e1ff4183a060f1fa0183d0f34333d6d51fd8ec1d52f5db14b12813b54dc463d5f606f52b3fb07036b0623ff0715f506300ba933049c3ae7f0ec10018337fa060dc18397e50f00b642f46a4694305b83f367576900ecb95053a94a05b91239485c0346d382e98ca0130e740060c81834060d9f8818370ed7201a054472246770534e42f5fba75b93b069ee4ca81371180
  | 11 => 0x15fb72842413773e9965a10b057ac193d6b667c3e50aa629532a10b04a8029829c0064a8192c064b418f1064bc1931062c079ddfc4fd3a81e41876237061e4eb841bc66243eedc643906e1f192c1001927064a418ed064a818ee064b0192e062b45b5df04f01873063cddc018766a43a30b6063c7b6e94e410b63c18fd4800649419260649c1928063b0192b062ac789df14f9ca06a08c5aa957a853f72c1ae302e5d0a01064d58b89d021b606716a0c00648c19260649c192863b17d17f1b22ea0019220649018e80649418e9064981927064a06fdd943fb6de0176a62e22d4e16b274ba93a05d808b5aa99c06941b06ecb9d8fc6e9db5cf8b91d2e94e813af0ae063a41804d7b6e942410ae738dcafe5b04aa85ca4c6942c107d72b931a040063e818fc0638018fd0638418ff0648019211b74bb3b60074212044e08959f92e5d8c18e576213a2352263ae46107f6310a80638c6ac2a41f028bf728c641edb9539042b65968c6c1542a31b05ce0ae6df295281951a30b05472b951a040063c418f3062dc18f4062e018f70628c18f8061dc6b97f9b1418ee1fd6764b16a27330609c18bd4ed4b21313f31fe53e0f06676f90f14b4060c1da16814a9bd0fd94adbe03d0fdc4a14b08b53ac8bd8cba74390436e9ca0152b3f63fa0f0fec3109040063b418ee063bc18b3063c018b4063c418f2063cc187f063d01873063f97e971f967e2ddc01823060e5dc99dd98c183c4ca00ec955043ccacdd85ab1d8c5ec03725d016f50dcb9cad8ec2c76e7f96c113f0018ed063bf6ffb1e81dbfc97a071d394ec1c96fe5b044e800639018e6062ac18e8063a81876063ac186a42b4a46750fb7fa060c02cd9b9bada9018330ac3327362ff7a22ab2aa0018e30639018e5062a418e6062a818e7063a018e9061d418ea061a468059818f42335f00e83418e01ef6684a3674063bdfe4182f062bcca07c19b54c0388183262d6eb6690e32771c3738060898d8183367b735061cd9c05a7f14c82412a81672fd6e966e599c400638418e20638c18a70639018a80639418e7061cc186717e7381641ed6664a16725ee0e62dd91fdc7b99add993e9b91ba474fb6e80e4115c5c90a95c858c4598aa03ddbfdbddbec372dca016fd3e700ba722040062f818e31dca05b41d05905980062f418bf0638018e10638c186f0639018637ad5b0062cc3c818ee6ff7342b700ca96405bac2a5d0a011205fd0da742804032e9dc11f71612a06f71686fcdbec97a040062dc18b9061f418ba061f818bb062f41869062f8183d1745e40bc1e363c47766819be5fb418237a9
  | 12 => 0x1066d8197a066dc19b8066e41965066e819392706f84e2060a9989cc97b019a87b67f57b9063a538d98419a37ba1b35071b6241b0196273d6c1bb71fa5ac1da7e96b054cae46c17ba0f774cb53a05efb72fa56c166f7b60019ad066c01974066c8193f06f41fc1fddfbc18e348036e9d017b472e0019ab066b019ad066b81972066bc19b1064f4193106d7eb56c6fb4254f27ed063848c03dc1b81adeb9c84dc9ba98ca546c17b27b70e17e87e036e72c1ff00a632205dfdfff72794ec10dba328053c1ed93c7b2e996410dba428043fb2de017bc1ba631950b06e8f146c142a310a0400668019a30659c19a4064c82065c1f8818b6601b5bc1fd8894180d9dea1700197f0668419a20668c19a40669419310669818432dd0a017e17e87e07a466800c976707b72dda410f6db7e96b041a0325d0a0126100e96550403a594c17ee4403a995c17a52311be974a53b05eff6faa5e8100ca961045b7dca6a047a2a5bf96c1076dcfa97a04fd9dec0065d92a74e53b07faa59641a96e53b0773fa9e8174c963a05dd40065a8196c064c4196e065bc1971063c1ea02062d876ba778062e4bd88946c4891eccf980065a4196d065b8196f421e9532190418f73fddbae95b07b6e442417af06800ba9130418ef00196406594192a0659c192b065a01969065aa1da54ec16b37a300cb87507b72e564176f1e6107f08a02886a0ca0bb07edea8189eb8bbc18c192b57b0643aa1f9065963a51b046d4bb43841941980064fc19600658419620649819630659019650659818e51fc26b6e46f00ae0df8818ab064ad5dd18c7a018ae575462065c1ec9ba5bd03e5c7b11237b42eb6ff7b62ed1ee74ba87c7b6e542410a76ae7a100193d064f8193f0658019240658419620658c19640638c7e81b4c2696e20ac7e0062a431e6062b018f21ef0fecb88059d06d85f46e069d4065b4c8debd565ecc7ac0064ec193c064f41921064f81922064fc19600658418ed0658818e11899dbb02a9ef9e95df418a70a6c96ea5b045e81bc78c7062a5eb4196b3211615dec1b907d1ebdec47a5ecdda1da41c080feca7804681d8c57a23be0e91b10648c6c1d74ca63a046b43f9ea5de3a98c864177a0b1001936064e018fc063f4193a064ec193c063a0193d062f0d17c1686bb6e70a57a077806289eb5dfc394032a6001edba7690418a36b147c7a400ca87505bcc19647a66bd7a97ac2fa1bb1b80e96a3776001932064d018f8064d418f9064d81937064e01939062e07bc6d41888f9add3c9b8c285df0187e248fdea4e57c7a56ea6711f63bd17d6f266a1e417807e0e877a77b72a965a51b05c7a10e00fca988047c018fa0e0fca651907fb294641
  | 13 => 0x50e80068e81a3d3e2fe9650907b7254241110dc0068d819fb068e0df1fe15e418a5578e96f53b05dd772bfa6c1001a31068cc1a34068d41a36068dc1a38dbae96b04187a060a02d8029944c173b062886adfcadf254e811e8fdc950904298ee019aab7c932a04dd078c0068ac1a2f066f419b3061b43943e03916060e40068a819f0068b419f1068b81a2f066f019b067a067e818e66e806284186c067a5ba83dc31018734cc2715419b4060e019b20e30e4001a29067bc1a2c067c01a2e066ec19af2e65380776e7062804064fd4e5ba419f9063948a419e83373aa628127aa590e41061c00068981a28067b01a29067b41a2a068ac1a2c066e019ac2e30e8535074065c4187d064f1bc14d9d2e58a81225206061b819ed4ba061cea59486414bc067b9cb1dd039022eb2bf0e72be12646d2bc1282bb2797341a50668469000688c1a25067a81a27068a01a2a066a4b80394182a7e36766e16aa6ed23c6e323d47f6caf52a72e7a96c1ec9fa5b043980068801a24066cbb6ea46412660618419a90ec1217620b9060b42e00067f81a20067901a21067941a220688c19b00689419a42bb0e072b72945af018606a5064d1ba0183e76e6be774159c42f918c406099e81d84182c773ecba959041d03897f3fb2a5641060c87e07fdae08d562360019fb067f419e2067fc1a222b80bd3e27b16a21307724c18222352340019fa067f019e0067f419e1067fc19ac0688419a066a0cb96380419e9062d5c981870060edffc192fedcba990419019b7064c5db8406766e9fa5ac10640cba74804ed41824066b80067d419f6067dc19bc067e419a7067f0197be963219042c9fe8192a06580cfc19630c873280659394ec1062c099eea7f96c1128dcfba8a071f6e5a81700067b819f0066d019f1066d419f2067cc19f40668019f5065d0aac2c01961778061e029c19fd6fb00b874705cc98d8182f7f30648c1d4372770e00a764005edc7a1db9fd147c19bc3d73e77566fc45ebd27286e80d04dbe09b50e92e40067ac19ed066c419ef067c019f1067c819712a80ad7306a906189be19c9ad5aadfeb69ba56c129aad0a87987b488c8935fb25a81ec9321905abb5fb29a81101971ecba91907fb2a46410aa0019e4067a42983990b72eba56c16adecaf95b0429c00678419e30679019a80679419e60679c1973067a09f96ec1a5f9c18f742e1fa5ac17e82094c19b087cba6a05e88aedcb92906996e46c138ee1ba61f2d4e816ec42aa62b91b052a213698a8123b0019b9066f019a0066f4196b065e05063bc18f218de019a7065f01963065840066e019bb065fc196a742b91b04fa818ededcb9190419a6065d40321d081063b83f71d20106688dcc0066cc19b5
  | 14 => 0x4006aa41aab069c01aad06ab81a3b06ac01a2f36616b227063dc0190c801063fc18f2063a9cbc19be7722ae062c0182a061cc18b7063a5ce02d4aaca932dfa5ac12e000a6435045acb8018fa0698c380388006a941aa7069ac1aa8069b01aa906aa81aab06ab01a2b1676c1f090a00f3063bc197776f063b418ee069b5be0187d114e818f37b153d069bc7a965109047f191c889d8c7f94f5e7a13f9061ec5e6dd7286c1177001aa206a901a6806a941aa606a9c1aa8068a14dddd5bd418ec53a0cf063d54edef8186523c087e972200751fe1fc307ec0069a01aa506a9c4d47e018f206194006a801a6606a8c1aa506a9baa594641772063a47dd4fea6519047f07e01c47e80069f41a7f06a801aa106a881aa313f4df89b983ac18e67a76e7085063c13f5ef14bd5c80069f81a7f06a801aa213e3e77a8a96321905ee837258e0156f001a79069ec1a3f069801a7d069f81a7f067fc4edef81c0f7370740608c18e37a30638418e206985ce4d886101dc4f0cd1090ccc24f50d4ac7ccd01ea0183b280068f41a3e069ec19f3231060ec18e826712b0c7bc0069d81a3c069e41a3d069e81a7b069f019fc1380608018e052f4f17b24e4060e418a3067c88c0189084a060e87c018e7266ea6f53b044a47b40069d01a77069e41a7a1360a8062f9cf9ccc3e4913400cb744044993b8032e1001dcbfeab041fc3f721201563001a36067d5e8deacc99cc8c9c0069b81a7332b4e95274bc2ee53b2ef001a6f069c01a34069c41a73227067a8fe0398ed41831224062f81884847af72faa6c1001a6b069b41a6e068c81a6f069c01a71067f41a72067c44b4ac8ac41881b7b6ea4241063842e018818b4062b019a07344af067d11981804dc1cc7a1ca4cc5e90c72d73e7a676773f061dca6c3c0186208182d0679819bd4674c799d78fd419e73b27c8840069ac1a6c069b41a6f069c018bc067cd946a42c147b066d0193a7a707d0db7548054f05edc910906dd7246c1060e8183c064bc78581e00fedcae95b0400699596a44281067c553b71be001a610698c1a640699c19f3069a048c3a7a54c8241064c9d80186e060b880608c18b377f0c453514f19e8818331c1836060dc0068fc1a61069881a630699419f10699819e51212f70f9062d82b418a1064c5cfc3e04b0182d77c061b5ccddedcf1cd0186c3c70608818b277efe9651907a594424153200fec9504b0feca8805df4182eeca7519041830060c40068e41a3c068801a3d068fc19eb066d53b90d8187bdc9f53b050c90d827fc1418a9066d46107
  | 15 => 0x418660f60f71686f00649cbd0bb4ca9eb4cac4ac006bc01af206ad81ab706bd01af506bd81aa206bdc1a763ad1b21787fd7ae0659d4c0193277706899ee86a418f57b0061c818660e3062ec1931063f83f419210f46ef0f61b5064983d4bccbb0ca5eb0ca84a8006bbc1ab506bc81ab606bcc1af506a841a7506adc2065981a25177063dc6a08063f419201af0f6001aee06bc01ab406bc41ab506bc81af306bd01aa006bd41a743ab12f06ad818330659418f406891fe04f418f63b70c71ae139063f418ff13f063f01a61532951b04699ff418b05c4905804bc4c84cd4ec4d16e8db8006bb01ab206acc1af006af1fe44d01afb0f3065e0006bac1aee06ac81a7d069c41962a74b93b04192c06883b72e4e410f306ae41a2206aa0006ba01aea06bac1aaf06bb01aed06bb81a7a069b8e9418b3060b57081932064a819fe7f20c4e03c819333b12a7068841aa706ae06a04cc8d84e41a3b1a17f8062ac4ec4b8182412d7e45360ff5b512f369001ae706ab81aeb06bb41a7916f5819fd1a00cba848042065c83b4006b941ae806ab01ae906bac1a771a716d1a50649df945f88cc584a732a0550629cee41a60502c82bc1935062a0006b8c1aa906b981aaa06b9c1ae806ba41a75069a4e8069418225f20bb7c193a0649419f97e35f37f02e33c400eb962045a82945ed6b53f4d063c019a0062b54c03c01864063a41ab2063a88b922303b70ca7328052001ae006b881aa606b901ae506b981a7206b9c1a6637d1a27ff064ddfb4182513430192a06489d9dea9fa8ea44c09fc400dcba104e0618418344ff23d5ddf818aa063b59069f418ee068c81aee1a4069b9dbdfbde84b881a694f22f873a06288be43f93803dc3e52fffb244241001abd06afc1aa306b801aa406b841ae2069bc1ae406a943f81927063fc18e3067cc4b018e51910e84819280e700b65130419f5edcb519041a7a06aac4983fc4b01ab1a7cb53a0772ba5ac17fb001ab806aec1a7f06af01abe069a81a3e7f77fd08192f067b818e706aa03e818e01230fc001ab706ae81a7e06aec1a69068f41a760ff064b819ed067c01ae6eba95190418e4001ab506adc1a7b06ae01a7c06ae41aba06aec1abc7e27fa062edefc24200bd06a95a943883d84903f41ae4065842f0006ad01ab6069e81ab7069ec1ab806ae81a6606aec1a3a1767e07e17be064ac18f6067a819a67b44f93ff7b533b72e42410fe00dcba3045b81a6f069b03d9eb818e17af0bd427141f41db72ffa6c1062a0e988edca76904329d5201001aae06ac01ab106ac81a6006ad5eeb72fa5ac1063bc197f0cb6548043f1946e42c12a00628a9d6e46c1
  | 16 => 0x43c44060e019282f06ae7e10bf631b90b05f88ae9abd4e0efe9310904006ea01ba906ea81bad069e0ded6e0196914c86e42c12372fa4ec129e8c196f06398dda9f2cca816e637b001ba406ea418b8069d0196d3773743756e537a001ba106e901b6806ccc1b706aa066981ab706ae96a81b60001ba006e8c1b6706e901ba606cc81ba766c7ef06ad9bc82ec19a806eb8193f0f4dc8e96b07fa4c86410f306cf402d94d4106db46fc2d47a0dfd8cae46c1776060db69ba4ec1001b7a06dec1b7d06d841b7e06e801b2c3c4fc19fd06ac06cc1a599908c606da832e5d20106ce01b6e00c8744041ab1742931b041b660c84218041935001b7706de01b7906dec1b2706df03a438c2b5288aedc930905dc01b600e93601ad0096303040258c4c1653b90b041a78064c02063c0ae1ea429deaca8d484006dc01b2206cac18a610193b064ccd8c85d8c2813670019710618d09d8c6816a2001b6c06db81b6f06dcd0a48b8e85fcc19791a43a53a6001b6b06db41b6e06dc01b7206bc50a08b419e206b06df1fc8183527c065ede989f5a8d7065230413a199dba823a01a3065e0e94e90006cc01b6e06dc002594941061d8029d08c15c1d468594a4c6c1373061f6e930cac1ba5c32b06e9b0cac16fa0dba4180429484201652930b058864c2c141a520a05d2988681087410804006cf01b3e06cfc1b6206d8c7f9faddd41960064fc18bb1d9d01b6d87ec96a0419684b61dbf3b7254e41cba521904300a5320046c8d1b425a881a7e1c006cdc1b3d06ba41b3e1f90790a65428059b81978060d90ac36e95201062df2e94c2416b3cba531904995daffb24c6417ff724c24163676b069dc991db6eb255281ba5c31b059464c2c11aa42a510a04006cc98a50a94c28196531090594e442c11a906cba3c91b04006ca41b2d06cb81b38ecba539072eba5ac106bc5887a594c641e96530905cf018a272a531a05ce9cf0006c841b2306b9c1b2606acc1b283be1e3063e4c90bf58f41b3276a060b81c1dc1ea019f37eb2755ef06490ce90858f80372d98176a33a06be04e0b13a24797b2ea4e41ecb6539059c018345ed6f55e0d8fec6a0763f2da81c65e93b072ebfa6c1fe9320904006be01afc06aa81aff669538767feca939059a4182d6ee13066a674001af606be81aa81b82f1eca653905985fd42ec03b24d41320001af306bd41ab906ae81af706be01af906a941afa069e4ec06d4183806f7b1065a988911610eb064f4193577a068a5ef5ff418207b36237ff4b706598bcc5062061d49c5ec85a018be26f064883101a661c187d065f41b2206d062d8025440c17b31b7060b9ed0bd4bb9e901a7c32b06abc9b4cb01ab013112a12c5337b8001af106bcc1ab706ae01af506bd81aa306be01a773ae1b30e47fe7af065a02531064ec19337780689deec18f67b106b061cc18671b6062f01932063fc1922
  | 17 => 0x1062a4dd94890ec18f706fe818e2070cd0069c13f10f05f41a6b074fdba93907f6ea464123a06ef5dc819366337f70a373512684b632a0448f6dba4ec112773b001bfd06ffc1be3070841c220708c1baf07090afc193f06f9c18660b2304ac1a67068fc18fd069ac8c8d941c2e2c197f069981ae77f97be071065801a7306ee052a3507b878c19f5fec953905da08d43ac19bb65a932a042a82b81b630af068a019be0eb06d902a6df254a810ac3b1001bf906fec1bfd06ff81bff06eac1c202bb643d9b943dc1adfd41a6306bac18f91be0fdb7480489419e61be067a4493b29d4e41067bdbbc18418b1066e9a73a73c73bca7e32b07727f8ec1fe3210904006fcc1ba52b50a9068d419be065d4006fc81bf406ee01bf506ee41bf706e901bf92b406ee881200618419f806ca018f2067dcef81981c23067e84a81be223e06ec41b2b069e41be1edca93904cd81be762fc7dba6a04b23d06ff96bfaa194e41230dcfea8a0403aa5801fea653904006fac1bed06fb81bb206fbc1bf006df41bf24a82ad79be83e4183a068b41b2106edc18eb1b16fb06ff1cf419f33eb06fe53104fc1b729fa5ac113f06ea41b81bba22c13823512207a06f0623ec06f81f904c8f064b1cdc1ac2061065a4187906089bbc18240636f157a070064001bed063fdfa01bc1b0006fa01bea06ebc1bec06fb81b7a06fbcaa849c395ad1f907060dc1afe06ae818e86b31f506e9c1bbd07106af5ce8193e063a588c1a6f6b706fd9b83236e5a81c8dba6a041c403f6e54162306690187f06eeff64c8641ca6d93b04006f881be506ea41be606fa01b7406fa41b6806ec8486597a4ec10be6ad0bf068e1ef488c1a2306bddab07b818e2067a57f03e465ff13206edd1c8187b0c70ca742804bc83dc006f841be306f99ef81ab1066a84c4ec5adc19a2e93210905c84ec4329c8601001bbc06e8c1b6e27e062f01a634b106dec4b01bac001bbb06ef41bbe06e881b6d06f889f4193a061a9fd01bb006e9c18bb7f36e006eadfd7a58c424112a6e14af46b001bb906eec1bbd06efc1b6b06f804d46067ec1ba506fa86ab6e994e41edba63904a91ecc2d07902d5bbdab832e9ca011e10cba54805ed0ac019340b47ed7ef001bb406ed81b7a06edc1bba06eec7d8032e990112f06dec1b720fc87480449c1be353b6d94e4167dc8fdb6a076ebfa6c1001bae06ec01b7406ec41b7506ecc1bb406d801bb546b06dd818daf42f1ff41ae41736be06efd9e8eb83edba939045f9bfc7bc1bbb06db0f001bac06eb81b7206ebc1b7306ec01bb206cf81bb3062e4185fec19ee06b881b78171062b43f2ea201066cd9dd7a07ec3fd21202cf6fd301bb9008742604c06da41b7a1ec0e21f50f83ac2663d94ee46c1641b7f7a3
  | 18 => 0x5ae41ac1b1fc81c2f4b9062b0ff45067cd0ac33f2066dd5066ab6eba4ec10b6001c74071d41c764273ffdcae93b05fdc2d01bb9077001c737b3122721a90b043f4ec43f0ec2dd724ec1001c6d071bc1c33071c01c34071c81c73071d0cbdc881abb3f7062d85ec306adc1b3f070e41937070dc1bb5071f8bcd4d1b80182ea9653090489818a4060c019eb3bd068b1bf8dd84cc33ea0734235b47af3f730fd00071ac1c6d070c41c6e070c81c6f071c01c71071c8cb418b412007a179201ab506cf41c37064d41c7c064a94c8182c1690ab7370620610628c2b88e88c01c61060bc19ea6ab33006ad1c81a3e30a03e50c8953fcfd4ef01bb3068adbf5af8dd44c9d2e54a813e80714215b27ad3f528fc80071a41c6b071b01c30071b41c6e071c0cad48908818b906cec19337088d4c32e7a8ec187b932a04f9cf9477aa0d8721804ff41a7323b3fbdc9fa3b05ae40071901c66070a81c67070ac1c68071a41c6a071acc9868c3e41cc5c81c81aae06cd81c30064b81c750648d4ac18601611627306c9c5cbc8cc8a5a6a4329070e81aad4c73bc0bb0689c1e4187e5bf3be4ba59486411fd35cec1ab606d883610820136d06d881937393edf8edd728ec11643bf77e74ba32a05d2d8ca81445001c3e071801c24070941c63071901c6532006d16c06c0619c1928071bc18fd3419720603b618b865ba3b0612e8ca8106fe81833fea320904d77813eb65ea3b05eed1a54e80070e41c3d06faf2e8c8641113ad3b81968001c37070e41c3c070f41c3e0042104041c2206aa5cecd841f7b6e8c6410e9876ba3b040070cc1c3506fe41c3606fe81c38070e41c3a2f5066c818e2068d81c282bb0e8062161061069f41bff063f41a60068e9ed0f0719018f24fa060bdfd04c1bfca33d0fa7381f8222241e8be18f01c291366e8ea9653905dbcea819ceb01a75b7c954a04dc8d81cad8c681db6ea3b07fa8c424133972ba31a057c7b6e8c24133a001c2e070c4bb4ae0dc05cc7e9bdc0070a81c2c06fc01c2d06fc41c2f070c01bbc070c4bb01bf40bf644e01b6006fd81a78070ed8065901a737eb381f87848066a418b90618c1a2d068dc18ef0f1147ec1a22776653a90b043e7f724c6410618150a4c2c10618445b7774001c26070a01c2c06ee01c2d2e82ae1236f2124060881bf206499cac7afa5508641060f41b07ae9f255281060f84c1dc419fc72b06e001c23070941be90709c1c28070a41c2a2e50b8484c41bed081c34441a717ff069b01dc193923c76f067ec1b47d01822230001c22070901be8070981c2706ed01c2906ea12fcb9018e706be41aec731063802dd113006fb01871
  | 19 => 0x1437060ec29c99c1af9065965a93b041f819b6427067374ec9fa3b04032e4cc142d42b2a206d4647f0001cac072b81c73072c41cb2070f81cb336e0690c18fc382ec6e8806bd81aee06df8197633206bd5bc41a2e0ba072f4196b57326627d0782ae062a028c1aa4079553c49ec2069bdafd0067bd0a80072ac1cad072b81c72072bc1cb0070f41cb2070c55a0db419e70ba1b93418418b406f8419750b9072f0196a57227c0770ff2ad0a206794193d06f069a81c68564062884b82b42b9fa06b1be81ca3060b06c4ffd6adff86bdff00072a81cac071c01cad071c41cae072bc1cb0072c559cdb01aaf06be019c18fa306e06062cc1af406df01974066dc1c74330072ec1969076563264062981e5d9c1dc1b84230422062841a6d071a01bc2b01c01f1f9c6adbe41ca2060af197a8ec13fd5a97fc1adecbfa9b0400729c1ca9071b41cab072b01cad072b850760628ddfc1d01b793ff22d875ba3b041981c647744240609c19c1a1bd41b1f8c1e00072941ca7071ac1ca8072a81cab070dc1cac070acd9c1a24064d018be06aa076c1afc0b41b306bbc1ae7071c4196f06098cac1a270b3072d8196456c06ba01afb276062841f01afd53eb74ca3b05bccf95f84406bb6a594c64107261ea0fec18bba963109041d418bc073074001ca10728c1ca4070cc1ca83630b01af13753206b8c1c6d0688c1cb22a3238071dcf8ca0797a6062e58c6a42c1062e81c480a3001c7f072841ca20728c1ca4072941c3107298d854cc63151340ae1ad06ba41b71071ac19691f93250ad072c0193e566364239270061ec18600762640a4069dc47fd06ba10a1afc3cca853901c3a088069881c790ceb01ae2001c7e071941ca2070c018c1bb43019b8121068f40071f41ca007288cfddd44c41ae70659d012c322564076001c7c071f81c63072801ca2070b81ca37313a7530071a25528cac152e06b066ac1abe53106bb819af068f80071e81c7c071841c7e071fc1ca0070b0cf0ce4fe0eed4b82a46a02a01abc064e55847067f01cab0711019bd3bc060ec18b406e06f20206b8dcbc188e953cd8f8e90ea0ea40071ec1c7d072802a069c29c1c656b9072a83b49ec9a01bd8a43f01c6f0f3066bd94ea46c177d0649c0071dc1c7a070f81c7b071f01c2987b962a0418220a51a40a47bb72e8e410c1abe063943a5ae81b7c2640f8001c74071d81c77070ec1c78071e41c7a070981c7b3360639028c688288a201abe06ad81b6607180193e067d81ca52652fa06af4193353b061c01a6c22e0e822b
  | 20 => 0x1074d41d36073881d37063c420a0071981cfc25dac1cc18f606de41c6f060001d2f074c81cf6074cc1d34074d41ce1074d97b02063c01fc1c65066a01c9506de16073f93ecd071a099ce4c1cff0605019d28c0074b81d31074c81d33074d01ce0074d57ac2801f84065f41b7706ff820749818a0337074b05c41c33071bc1925182f14c019275314a2001d2d074bc1d30073d01d32074cc1cbf074d002a4c881070cc1f8206ff01c62073e01b750749018aa062b8cd41d23073f81c6507198f36e26452e001d2b074b41d2e073c81d30074c41cbd074c81f41bfb071841cf706dd018a9334081c32062b41d22073f41c64072b81c6552d073ec98c0074a81d2d074b81d2f074c01cbc074c41d2816d068c41c2f065e45a8187c52c074e0db01cad1ac07383aebe4ec10718c18b4062d40074a01d2a074ac1cef074b01d2d074b81cba074bc54418e9078065dc1c3e071d01cf4061e81e9cb419a106fe1d8c1d3606dc5d99833136a071f81c670fec878057d403b21941063a818f016922c166b65e93b041cfd1a707406d001d24074941d260749c1ceb074a01d29072d81d2b068ac1d01d30070e8197d06fd019dcfc1b6d76232d4f0385e002ea4d4136523b071b2e8c84241071a94074c04f41a85073e81c773ee9a81b65e32b06ea7f8ec112c001cfe074841ce5074881d23074901cb0074956ec1c3e0cb9628041ced060065d818be070dc19403721c81070c81c2106d9402d94cc146f0708bb72d4e412c1aa9549582735480073e41cfb073f01cfd073f81cff072ac1d2000edcb305b06fa018b9062bc1c6406d85cd87ebaea4c2411c1c6d071801c36070fc18af07081972e4a81062bc9dcbfe3b06486cc2c1121062c6ea78cac1001cf2072e41ca406fa01c28eba9539041b2272c2c0073c01cf1073c81cf3073d01cf5072881cf70639c1ba5063e4193f073f01c3c072f21964cac1350070dfb72cc24106499486cc2c1a93b30b0418b01ad38361886012e1b2d4a81001ceb072c01ced073b81c7b073c01a78feb930907fae54e4106edc03ae4d41062fc1cb2068e7acc84241a65b32b0418aa070b01c2d001ce3073941ce8071d41cea865cb3b0418eb064c41c2e072b837219201b865309061928cac1063dc18a3001cbe073801ca4073841ca5073881ce3073901ce5071915ec1ae3773066c42b500688c187f064dc18e706b901bb0072a81ca62b74362730087544041a7b72e82410f1072b17071a828371fa9ac100dc870043f721e0106fcddec19e4062c10b41865069a01fee57a8ec1dcbea3b041f832e55201061f1c9c1cb372a321ba0b0419bc7280cb9328041bfceb9fa3b041bbcdcfeb6a041caa001cb1072cc1c77072d01c78072d81cb70e01bf081ce22ba06be8280aa89981c70072840072c01cb2071d81c77072d01cb5072d81cb73720648120661650bf1be30506be81ba2065e8cd82f81ce175c90196f57726a
  | 21 => 0x137d4fc06cab6dba96c163e075841b300688c1baa1694794f7b64ea3b051d81b3100cba1305fe81828532ba1b041821063ccdfc19f0075c372fa96c10e764cb53a043b41cfe001d7d075fc1d63076801d64076881da3074bc1da443f064f8e0ed0c1d69067b41c6d06f981aaa063ec183206fac24780759dfb81d7406bc12a5fb58d80075f01d7e075881d7f0758c1da0076841da2074b81da3074898e50f819783419f506fc41bea16b0ee322066941cb2073a019ec06e901d664f4065813b58c05958d45a45801d2a7eb074e8197306a9c18fd1624a4075e53c04dc1aa3063bc4d84d40075ec1d7c075f41d62076801da1074b41da263843d064f0c0c3ac1da7072c41ce70699419eb06e8c193f071ac67e0066d81969064f819f5075e13b819651ef27d064c55f91801ce44ef2a50738c2b41972d8eca6a0462a5001d79075ec1d60075f81d7f074ac1da043b0e9064e8a1019e8072bc1ce5075941a63071a41ba1063dc19b4064f019f3072e01cbf064b418eb063ec1963065c01d70066fc6267474274061f80324c4c106143d4abba5ec3b040075d81d3d075e81d7b074a01d7d073f18cd0e01c2a070ac19ef071987067941cac06981b070b018e863d06df81d2606a84196d066c419f010316f7b706e8f63b25a814e9001d74075d81d3b075e41d26075ed8c419ed071905072a81d60063c418f206df018f5063cd3a01d6b0639c1d6e3af001d73074e81d77075e01d25075e98c11ec1d70101c28063a819e2072a46d81b7b0639418f0065a818f44e712e0639b2eba4ec1ecba9090418fd063f00075c01d71075cc1d74075d41d22073d803b72d41082fc1a7a072d02c81c2506ee01c24001d6e075c01d71075cc1d20075d5f0be065dc1cba075ac1c3e0b16401d90981063ac1bb6069f4dd974d108197956f065916001d6c075b41d6e075bc1d33075c41d72073f81d73629064b419e506f841d42bd72a4075e261ee5ac1072dc1d3707106ed0e074ec1cb73ae628106f072912f81c7106be419611a6194c641ba931090402e4c4c1061b019ad98642190429850a5060200075941d660759c1d6c06fdc193c075c41d3106bca18a4c6c10dc862807b2194e410a186cb54a05b542b31b07fb2cc641001d600758c1d65078141d2a06ac41ca4001d3d074901d61073bc1d645fa06fc4024c85c106fc403b6e8c10ab066a81c71062b41c2b776064c8453dfeb931907b6e4c64106ba01b604ad001d385f5064c54ed2b00074e41d3e074a41d250748c68c1d31001d36074e01d39073f41d3a074ec1d3c073a01d3d063ddf066bc1c26079066941c6c07489cec1b7f77133f00eba9504195dccddc1c743c1c7b131eba931904ef018a607588f1b6071b81f01c3b0fae4c8641074ac1c732392a31b6001d36dcfe96a042806d0d001d30074c81cf7
  | 22 => 0x41ca8068fc1da206acc1da1069b01ab40759c0077c41df3076e01da3077e01d774b31610749c1d3d06bc41d60066d45081b41bf9074c18e0433306dd01c7806dfc1d2b001df0077c81df3076dc1df4077d41df6076881df7075d9ab52c85801b01e0406fd81d26074f01dbc06ae81a697b0078841bf8074fc1a36542910b047ac1d35064d81ab147738ff41d7943e069bdb13642d5634b407b06588af81a73001dee077c01df2077d41d746ab6350b73f2074074e8192a5f17b4077fc1d3d069b9589ed41961061bc0077b41def077c01db4077c41df2077cc1d7f077d01d736aa4af07f07e1c1bf30748c1d3906bb418fc13d069077f81d3c063f41cbd3f65ed0c20f2134074981c7443c664475075b92981801b2e5f0634001dec077b81def076cc1df0077c41d7e077cc1d72076f10b81cbc07d074e01db84ac437077f41d3b06cfd0f41b671e81508c0077ac1ded077b81db2077c01d7d077c81d716a80065422057c01bf1063e44e81bf00748018fa072e81c3f5ea075941c7ce964219054d42c50e01b3c1301e542b420261f699281001de7077a41dea076b81deb077b01d79077b81d6d6a453b0780630c4dc1cfd074cc1be3076cc1df83f02ff4a74320698057a7074d819b606ce90e0b064b81d7706cb4193c1e3060d41d76071c4643a42c06a40182207480180834c84cb53a04d06ae80077941de7077a01dac077a41dea075dc1dec075ada881a3500cb964041db4481b73060063cc4d01a81cfa074c01be0076c0ce41b2a064e478019b4063d01cb400b8745041df4074c81c6ddb6e95b057881c770b03f9071e01cb0075c81d712c19bb7fd073ee992e4ec1eb6f95b07fae442410da64280610ae46c1642b91b0437210a01d8eb64a06132e4e8106ab40076e01dbb076f01dbd076f81d6a076fc1d3e071b41d3a075ac1ca8778eba9109050fee9ba56c1068941a28075ac18fd075801d2c3e487ba53a041d2a075e11bc7074d41a351f00fd0a5124238b64e93b040076cc1db5076d81d7a076dc1db8075941dba074e51d43f81da3071bc1901b623c48c19bc073fc1ab300eb955041de3072881cf107487ad4c86415f82e192d4ec1074ac32190a01203070d87a989bae990e41074bc0076b41daf075d01db1076c81d3f076d01d33075941d7d073e43d41ce7073f01b3b068a41b28101d2d071ed007bdcbfe5b041cb3621ba9e53b040076b01dae076c41d300f90aa073d8ee81cf95ffb64e53b040076a01daa076ac1d6f074e81daf074b819a1072f81cf4073841cf7073881b2306cd800769c1d6e074e4bcbfae54641072f1f840076941da60769c1d6b076a01d6c076a41daa076ac1dac074ad98919c1bee075b43d49076c41cf1075c4183a06fcc19fe06fe81db606abc1cf47f6075bc182106794dfc1825060f40294c8c1060a98f81af732a
  | 23 => 0x400798c1e66079a1c81494206cb5bd43d41977001e620798c1e64078a41e660799c1e69077a06c83983541dae074d01cb71a6079cc1cab87ba95a041db0062f418f9063b818bb078f81b6c001e62079901df20779821b00e44c1e71073a81db3073d41e3d073d81b6b001e3f079801e61079881e260798c1e64079941df1079981de5521068806bd2071941d75076ac1c3b06ca41e70072d018b90688c1dae06e95f06da802590941069f81bb1075f55981e3b065fda941bf35f8073b01dba46d4ad0dc941c6606ff01b2a064076ec1d651f9071ae1f6e9281426071bc1a419c1a00078f01e3d078fc1e236f94fc0f2078b0321c86011a20d6bc3c81bea17b1a32372fd4ec1001e39078801e3d077ac4075bc1db6feb950907aea54241061c80078d81dfd077a01d3d1a3eb9f53b041d6b0ab061c00078dc1e3807799086cb93a04d074e3b72d4241074e6a4ed42c1321b50b04bc61b2cca81165001e2e078bc1e30078c41df5078cc1de0078d41db4064f45f82c910aa0e4075901d7a0728dfb81e3f068941d7d065d4e3c1a6e00d8644041bba063070d41b21065076a0187b281ceb0629cf8029dfc81dbd00b9513053b038dfc0dc81dfc16c174865cb1b07f72c4241532b10b06a56c42c186cb53a058ca542c10d86328040078901e27077ac1e28078a41db6078ac1daa4e6072b81ce9078cd2f58a81a7d0624840b6074e81b24072e418d1dc1cba081db4063dc1d3d072ac1db306d3e106e075d41dae001e260789c58e1b2e568146d473066741a00078841e220788c1e25076cc1e280769c1a70078b41d6d075c01ba7069cc1cab072d80078801e21078881e24078941e270769819f0381a29078b01d6c06eb41d6f864b93b041ba5069c01ca9001dfe077fc1e20077941e220788c1db0078941da46bb4e0481e8b16e0a2074d01d6a077a81c26073b81c73078bc1b28075b41abf06abbb6e996412c1a3d06e801ba7069a9f841b7337606eac187706dc01d3c7e2076ec1ae9643951b0590e542c10743108051e03539ec53209041b7052e070802955b40077e01dfc076a92e8ce81c2e070e81af86ed070c01b7a47452a070a818ff068c86cc8690c281075d01d730709036e886013bfbac932a040077d01df6077e41da6077ec1d7a6b14b60c5901e01c01d60077801abe436069b81e250758c21c1a3a074cc6069841969074e87c01ab6077b81deb4ae432060f42f57dd2e418365684332e307b06ae80077d41dba077e01da5077e81d79281ce3071a01bef075b81ca506da019a7074c81ca906ce41a600768c1ab4076881a6d06ad41d68001df2077d01db9077dc1da4077e41d7808606e162076074a01dbe06fe819e0073881c670788c1939075b41ca442006d9c19a6074c41cb0
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked3 : empty (outer (pins true true) blocks3 24 500 24 0 start).last = true :=
  by decide +kernel


theorem noModel {g : Table} (c0 c1 : Bool)
    (hg : ∀ code, Sat (value g) (premise (pins c0 c1) code)) : False := by
  cases c0 <;> cases c1
  · exact refute hg blocks0 12 500 12 checked0
  · exact refute hg blocks1 16 500 16 checked1
  · exact refute hg blocks2 4 500 4 checked2
  · exact refute hg blocks3 24 500 24 checked3
end CC8

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 assumption11 assumption12
  refine Classical.byContradiction fun hc => ?_
  apply CC8.noModel (h 4 5 6) (h 2 3 4)
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert assumption12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · have hv : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
      simp [CC8.Sat, CC8.Holds, hv]
    · have hv : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
      simp [CC8.Sat, CC8.Holds, hv]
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_case4Proof
