import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  h 10 11 13 = true ∧ h 6 9 11 = true →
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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  ¬ (h 10 11 13 = true ∧ h 6 9 11 = true) →
  h 10 11 13 = true →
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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  ¬ (h 10 11 13 = true ∧ h 6 9 11 = true) →
  ¬ (h 10 11 13 = true) →
  h 5 7 8 = true →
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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  ¬ (h 10 11 13 = true ∧ h 6 9 11 = true) →
  ¬ (h 10 11 13 = true) →
  ¬ (h 5 7 8 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2
  by_cases c0 : g 10 11 13 = true ∧ g 6 9 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 c0
  by_cases c1 : g 10 11 13 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 c0 c1
  by_cases c2 : g 5 7 8 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1


namespace OMACombCase1


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)]]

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
  (cond (Nat.blt j 44) (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10cb6428041df6d90c241a8cb96a072bb6da810eca878040987210906e9c842410ca8728042a418c1d94c601986530906e994c24100a9656042a54c601db953090570794cb07f0a10b70b8a5b864a069ee196810a60a75428066150c2419754309041e42a5d4a0107a527631a0552e18e81986310904085b974a06e150c2419742109041d50c6010649875409041842a1d4a01527431a0400a85428042150ca01062965430904007654280401d95001314341e41fe1ee552819875309058427531a040005431205607653280401950d410a76538040150c801953210904021950019542109048073741c32bb6e2810eca728069f2e5a81dcb950906a2e5528184b953a041800dcb8509041b29ee152810b8654805b06598743090509d946810a87428040060653210905da7b965a06a2e596810a75328042a14ca0165421090401d4c4c1985310906e14c42419873109072f6616810edb8580432d50a01db876090552e1ce8102590c4241a5b964a069ee59281a8b964a042950ca010a74328042a10ca01654310905d50c42410054313050dd94681b843109042a5952010a8754806594c42419865109043b6e1201db87509042e194e010cb87280772e18241 0x5d0cb7328044affb654241b7d953a04098654090401950dc10e613713a002845cc02a1d5017532109065d508241d75420905a1360a10085431041fa12e58e8185b963a05916f0cb8548040372e1c1dc87609043b21d601272f5d9681cbd975a07fb5d8241fd97609072fb5d681ecfd98a043fb2ea0100a0ecb54804bcbed98a04700021951c198542090552194e810670ed9858044983f04e7fb6582410cb53280551d8ca81068066b5d963a043b6d5201002150c60106c12900543240580b0ba7540904284490015084815c32a1d6015c4d402590d4179f0fd0a76328043e838616d8ca810eca7580772d8c2410e0dca760907f72e42410edca580697219281a5cb64a0419e9fb6da81343fa9d6010a8632807abf72281dc863090404c015084410054213041d95060107dba85409042a1486011530f007806a0ed0ea8758043fd42550e8a8edb6a04395a85b642a0400690710098755043843882a1d4e010e20e300754310552e58e810cb8758042be58c842410f60b00b863280509d8c68106601300742110401d484410a87418042a1d46010a70670e0075432804029d51010bb0aa9642109041a82a190a010ca6428041aa9ed95281076dcb6509069ee55281) (cond (Nat.blt j 3) 0x72b6596810a85418048bc3b729201547321a06dd508241a4cb73a043b6dd601db7320904012b0043211043d6e950c2410a54218043a42cc6bc28c32e1920100b8761042a030b09654209047947987a000a76548047fc19c7c03b6e0e01222b8321090511ac16a16b009653504284329952010ea6548044b466c3aa1d2010a842180448e12d8ca8106e0f00cb654804006587b654a0419c1ac3fc4e83faa1e010ea8328044e772a0c24113606a0eca7c654a07abf71a81dc653090401a0b5321090402550d410edb53804aba865090432a1920100a8644045f4784688680c385fc3b721e010feca780772194241ecfdb8a043b2192010019931002a1d1010ca8748046e44905e85e0087b964a0459d3176fdb950904036e544187cb96a043fc190485759800032e1c010edb8780432e1d2010cb873807f6e18241db8650904036e19419874209040261cd4154321952010f30a742180660c842411a30ed0cb8328076590c2410ecdb65309069f2d92811380edca78044ef72a18241b8d953a043b50ecfdbaa0723b65a810fec878040dcb8769044f86a44fc02ea184117916000b8742043b6dd201282dd952010a865480772dd824117e0e80ecb74804c9d94681128 (cond (Nat.blt j 4) 0x468451e62302a322b17d1b385b964a048ac5f86d0481485d82c123f1b21a11a0261ca7d96b0468468c6906986947b069c6cc6a06a46a86ac0508bca9c2ec8d87d07d402594cc112b0ac0ad1f70c9a039c2b9085d82c10ae1b00af0fc17e0b0008b82c08e400ed13bdc873090504ca8c6c08b47dcf0a42a20c8c49a47bf6594c2411f4403c03b03e09847849e802339853209042d4307d0ea1360f40ed23ffdb8509043e448c3c09dc4a09d07803d08dc3ec78c3f07943e8023a23ba7b853a049d43a9cca0123b74b853a043b21d2010fc129fb65a81cb7d96b044844804880160fd96509044e44d44d80122108e001ae26b1f31e52681a50e9cb8d96b040543760b047d89c48d47ec8dc0008760307661d82411a90ee42c1a54b90b069d6e42c1a76b90b0472611fa16d22d06623012e1f40f800188010c84810543218041d0c8601084321804290c8601076321805e222ba743090692dd8e81a4b963a06618c8241d96320905a07f0650e3a4b863a0499029c8b49808ac7c86e43b2952010eca74804a0097650046fc6bdb23a1f11331e4134341d4c8601a4c863a06594c824184b653a045da932d8e81db63209044c84f83fa9d2010b713406f007de1ee59681 0x10a87218048e4be42f3661c8241728650a061ca542c1a7b864a04bc8c85942c12ae13017113113223d2b41601611622b31a5136174b8ed96a046db872090431321facaed98a047ec4d04dc4d80ba86309044e46004fc3fae1e01db8630907fae542411f30c863280723ae5a81dca8659045b48d85ac0009650105600753050401d501410076501042a1d42012245cc1331a10829429c2a0aa42ac2b02b44d02b81e00ba3210904b5c1d03b68ca01611008650304a2e5a3d860a057063a1b860a045a04d4036e19c122610a88aecae08884e088c4e7f6d9424107013927013613a27413cca8d96b045a889c4f44f04f8012a06706e06a002bc9903804321750b04d3cc86142c141148b807bd6001dc1e41e82909ec1ec1f41c01f82983f438c1fe92d94e81b87d96b047e89bc2809c521b40ad0a30a60a71b81e40a813e1bb0f6005008540504021940410087503048e81a0ad81980066a1b760a04306e06f07007107206427307307543a760a0419c1d4acc3d02e81d81dc8f41841ec3f428cadc8e01f4ad89a01f81e47cc9a8b1ad0a607c07f0a01b11bd0a11371b40ef00c85d82c10a8732807661cc2410ff122336e1cc241873b90b061ee58e812af27a1be))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x106206b381f81fcf0cb80ca8df45800150c8813790600031f33636c4fc3d4021cc0c10751c93402ba1e207f37b0b50084303043a42d42dc2e038c01e9a1b870a048d8021cc04107000a4301040290c0c100a730304029500c11373712e1d90c24107107200643050422b00750ab0e00ae0bb0e51240e70e93770e20ea0f60b50b900798cd8e36f0e80fc0ca732804dac029d00c100a7644061ce542c12711e8007640104ad43e83f87a47ecac72db656c10019c01950cc10630001508141005430504bf4a98bc0d8c498d807a5b874a046e801d0c8010bb604061448fe9dae52c155958032e610136e01f1bc10ae03d5327818bc4cb4000b876304a746e802590cc12383370ed0ab409d8cca1d6e52c1a75b94b06a16e52c12362e123426a3282f6853b90b048dcbdc2e08e88ee972dd28123b0ca888f08ddd2d8ca812342ff2662fd2bf008ec99c8f08f48f88fc04c01d90c01006432207661d9241876b94b0401d0c88122c00db943076e50c2410a6879432a061ce502c100a8722049f372e50241fed94090582e72e600598764090401d9510100654030400764328066190c241ba6430905a00653050429d94201217650a0505d94281437650a04ac401950c01 (cond (Nat.blt j 7) 0x10f80087645043b0f8c2dd0ca01609b0aeb721d9241512683b80250c0c10b90e00e10a7652805485902c13270a75218076e148241987520904cb402e1d4012b41f21832dd8601cb7d94b07fb650e41fd9430904ae8ad8adc0dcb764906ddb64ec10ecb75807fb64c2412b500b9885d8c2810a80f00bc0bd0102e40a70bb0bc3f50a8dcb8649042f8c8618e502c1036e1d92410b43b90b700b9852061da50ec10b6859432a042b43a0a217530a061d650ec1366275521740b04bb40100190c0c10065303041ccdc1e0261d8c2416c01d0c04100743030401d4c04100753030401d8c0410a87308042a1d02013b11740f02293ae22c142c02801a8ab9507136737f0a532537d0a6659432a042a194a01653940b04c80298be80742b48abe590c2410712a8643950b041802dc0366194116007e2e4226147ec032e1c810be1ffdb8f96b04ac02fc22ea3a7301a8013b2ee22533d3611e42292f023836722b2f322c2f522a0002e1d14106b0f42e71391b90c29cceccfc78478a1ee54e811e23641f01f10b51f23632351e42ac1e60b42ae1e71ea1e9006f8ce4bdcbe088594ee42c122e1af1b02ef1232b42f00084301046d8bb43aa102012a2a8c654a046e06e40647 0x4c80484af0ed0e90adcaec00087431061d2e4ec1a84b93b04ab4ab8ec0abcbf0dfa9f2d9681006dc69c68069003773374790a843080401432a15201854b93b05600db93304be42b4becbe80a85b93b06a1764ec1482a8bd8bdcbe0030d986420904d381d9086010603d0854c2c12bd42e3fe2b1986543904de0c390acaccac400754308042950c20122d215430a051981d948601365986520904e889db8640906ea190e41008643506192e4ec10ca8658053fdb930904ffcac1084a94a90a9cdb03b2196010073a1517430a0451aedb87439076590424137d00764100404312400671202320650c75218044b372e50e41fdb9439076594824175a864a05d72192810652a23a02b83a22b92b70002a1d4812e932d3633623ef33034cc4cc8fc772e4c24133385b932a0764c8424100d9635046b8cc4cc8ccc3ead9364ec1001c40150c0c136d3b742a1ed427382ec4ac1c4aa03c0c9d09a96dd92813a30730fe3641bb1e03270f10f2185e43c1080ec8c94cecf9cca4fa46a8cb43d0cb8433ab75210904ec88a36dd0c24100c9614ae42c132632832b0f2371009d8cf8cea61d44241443e9d46013a9ff65a8198521090530cb852806e17652c1003f42190ca010ec)) (cond (Nat.blt j 9) 0x4029c40410f3000190c0010064302040150c0811f5451a11b0d8cfd4032a1c810ca8328041c4d8cbc0fe0e33822a22f2c280a5970ea212c92b83214ca0146c181b595364ec106800db633041a3fb58c241377c8ed65a04de003242ff37043f005baa3654e8133c3a1373374375002b81e8dc8498dd0dcc0964d53b049d354c842414a20029830a94a543f4a10129c30ba0a978ce12a619254ec10a532b32c4a33f332e47f0a943d00296952e4ec10712b41424a54570ba0b90129529858d2811f0300db960049b0d8d3b12c8b4700054744eb7d3b11d80501a21ee4ca810a8720804037500654070550065323047e440854208051a0dd12a91be61d50e414403ae00654250538839d1b0ac92a2594842417401d484813b81e044000ca87704cd8329cc6012f84732f72ae1fddca530904029d4c41a7b632a069ee4ca813b9321950b04ee8b2f618bd43b6d9601fdb630904007d06c2fb46c3f92ef2f03b52f23b72f30161d952e4ec12b2436007542206a32d96814723a92e1ed8ca81217430a046bc008bd1194fc8ba0ba4eb8cc8ec0fe8bb10f0bad180bc848c046512243f43b4733f93fa4ae3312b31ed325087151b90e0008743080429d0c2012b62ba (cond (Nat.blt j 10) 0x43ac3c83cc3d14e8e852b404c3e92875b93b0429d4c2011b02760e70ad46e00b6303044fc20b83ed3b03af2b54753f94770e33b30bf3b20e0014ae9f2196810ef0e1b65d93b04fd8de11c11f03a9c860137ea7c632a0403fb2901fec6309043b195201c65d93b040372194137c3a5fdcb309051921f2cca81321b90b0405673f64324ea012813a94f43d48908948991b91bd0f50f04bd3f4af90f84c118518d1884c91c08a919918218ee42c100b13247e4e853b2ba08f2302224374f9343008e85e00348e8edd4d48b8bac8808848893891ad0e53e4ae90f50f8890352153a4e346a43812b43a12c3b9643b90b044b50ec8940478521741b90b048890e50dc88d0f12880005310104014c804160010c81810043101051413bc33043af12553037d1244fb84b932a04ad0d8401200a44ef2304ee22f227221225224001b490096431048b888854e43e30076530048d0da118c8cd0c5942c11a7087431804047e06d0cb88af94c8ed92f06949c93e13cc2a1d0e013a92ac0a9011a92d149c7b8a987ac99c5d002261e01f41f81ab173db94209052f09940250c8012fd0cb9328045dc7f0047536c3fe1f84ea36e1f75231f41772220001d84181007620604029d8141 0x1367fdb876904036e0d41371b87d93b06e1f58ec1b87d53b04bc93ecca828df1e51201285a9009653104b131a5b932a04be558f2a3b5ac10eca52804632e5f723b4e2081f87951b17b97ac00cb842806972e1281428631a04fbc0db8753904f848acdc001b849343653400d9655054d560ca8718053851a6e1f4c6c1db87549051a7fb4c42415252fbb95ed3b0554832e54a013f3d9521090561785e996ccac13ec017a56d0036e61c10a80765308042843843898e50c2812b60601ab17a00db935076e4c42410cb96480432e5960100cb964050915d76cc842413f70d48c4a4fe12dc8643904fe551741634c5ac5b005704360fca878052b50dce2e42e90e42eafeb93090403fae9013e500ea865047d965439054f4f805804fe5934cac122997b4ec1b65ed3b04ee32bfada81013ac5809bc586e53b4ec1965d32b07fb4c824100f9458e192ccac1864931b06196ccac1865931b041d9082010764108041d9482010765108044b04c40865b93b06996e4ec113700b94350481d4d93ad1d02844dc3c82e08fcaad1e45ad2ecac04843214c201218530a0432a08601a8d632a0428823a73a23138800ea07f0e60a20e73f93f701384403658c42411641630b0061279)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x14918005b6392990fd6e5102d8f486c1fdb6319041fc1ef2e7b4ac14a2a7ecb6a0407e18ee4ac184b921a06196e4ac147823f10207606543706447d00eb63d92b051e405aac8edb6a051e403a9d1014310ea42180721f65ac15a95a2fdcb95905486e42c184b952a06932d4a81f9521090772fe56c100cc72db64ac1953d92b0612d88681a4b953a05886542c1634000194c9c10f8653910b0594e482c1f9653090594e486c11b6dcb91090772e4824184b521a0614ee46c1653b91b061d6e4ac1a4c853a049c87af72fe5ac11c02a19501575150efabf6628156dfd921090721764ac100fc47405246200a8ed96a07aa3e5ac137fb644241433cb5d92b069fb6d681a4cb53a06d4f646c100ddd9813bca91d52e4ec1431436547631a050cbf6dcc241b73d92b07abf6e2814293e3fed92090403b64941631920b07fb484241007310406dcf486c100010c81010f92212e8004310404010c41812742b12b60f5007320104028c404132101581488e8d890dfd89cdf93897f98c406243e762153f521001d8c820100763220401d8c9010a9632804f993f4018c8181003210104ddc02618dc10096303040258c1414760062101057b802e1cd41987610905b23632d 0x117a6c2f54202bfabf2e28152e02a3b25a81a8ecb6a04d3d4ac7bc01e4071070fd53109041a42ff2e7f56c1a8fcb6a04073b7261742ba67f658ca41963d52b07658842410ea523a7ec96a0514b316667f4ff101a41a02e02881987639520a07fb548241001a81b01b500b40fb00ed52504807eecbfd9b041f32e7b56c10feca48042a693194e811652bcc65ed2b041f6a3fb1a81067001bf2dbb56c12b85e8161fd5210906db254a81ec9fd5b0406e94f44f67240e7547621a0658f486c1a76ed2b043ac04a94784f34f60e14f01aa4e860790bd4c00b8651053a82a13a5c802b001d4c401853b92b042a1cc6010a85318061cee4ac10aea8edb5a0505cc82810b2502fe12d4c681b53d92b040263117fd5e420a20650674be2a506a002f550a8631804056863d192f819ad8f54ac123c0b74bf4790b80b9531920b042e81d15dcb9529049fc025948c1017958b4df4fab654c4241201c212d8c6816a3631950b040004310004014c41010063104042a10420106b4b0102a194e015ee07e5fb64842410ab502b4720e2734af2404402484141863920b0514a9fdcb92904036e48c1cb9d52b046112ad19429429c035484c11c9b12a372d94a41005b16effb219641) (cond (Nat.blt j 14) 0x16f4256f40146b85c83b03a917e60a75318043a9db83a1f90294c86010671a5a5cb73a056e96e400fb0a7310804c32016816916a16b6e83e316c16d16f445c4f6eedb6210905d4ee46c100b6325056d03f2dd6013eadb7f96b0445a785cb62a042b83b214e015f603b2fe5ac1cbfd96a042a85b16b05ec05a50ed965805695ed169c5d96a96ac5e46805f05f8007f5320b20a76218047d16885f372dd8a41876b92b05ec03f45c8ef8039d932bae62814f53d007907a2b34f29fb5ac11b600ca744043f29d2010a862180432908601cafeb8a076e188241537620a05ad15dae1f656c15240e20653351be07fa4b952a07ae7f56c1015a1ce41ad2bd3a57c36e1d8641db87629041a958c03658cc106a06b007621004014c81012a247db87ed6b0484e287b652a053e8019484c173e56a37d6a80075321054dd88681db87329042c41f07fc01d8c4010002e594812e25ea1a66bf3c032e10810ecb848043fae120100c86400403b2e4c106100feb95041883fb212010fec64807fa58c241060c87e96b069321ce8116f18189c5350ed63b952a0654f486c11a01312f7740b84d53b07fb54c241241f428039c30aa70bd11794cb2dbf56c11001179b6e194a412f1 (cond (Nat.blt j 15) 0x437fe66807a54a763a041fc1c892a617f018ada801b9a8b7218ca416a23fc864921b066194ca413ed2bc768415320a040060958c0186022208182e3e263213e2230b00b113f46e1ad22a002fc3804f4295042011771672e60e80e9163001a9094fd002e58d813bf27b00b93050402e4c9410ecb968049e89ed9fc32e6160100db631051981c4cf02f0189fb8d36b5b62a296d654a04036d95c17a034a0cf6760ab0a80aefeb9329040874b53b061d2486c1748653a04fdb5310904329d060177e169a86b95b04f5807725f21872c877c015c8f7760c765380614e486c1c7ed96a04576e5ee00a874205d2a14e8116a32e568177501ee59fccb99943fb1d201874953b05d3218e8100953130618e486c123f07631080407691a61a800b9201044d88f080dec4c98ec83218c60152501d817818d5cf98dffb2c824174a863a04ec218f2cac101e9891a10096313044bc8d403a932636ea74b93b04db9cad8d17e83ea1d2015fa06400a876104fc9e857c8029d948100a76540429d8c60100a763404cec02a195810a7321804cd595325747b97a036d5b05bd1c8b58c6972e4e81a4cb93a04ca45c45cd952486c156f182f0faf6e4842410eb6241780ed37f6e44241 0x176b76901bddbc8df01832011bccac47244a2060e11dc1873476475864932b06192e4ac10a412407d011f2ea194e411c1ac5069601a8cb1bc9ce4d228009620105a0cb620805d85d8dd888f145573390095203057360001f82ac1d0c82010fd3407fe0c8642804fae0864c2c1421930b04d8a9ee50a81a8d942a051fd399ce1ce5ce806e672d3e6621930b04809ce1cd8f4110608046e046b2f501cd88c082a12ed9764ac1521930b051a0000962110432e486010a50cb6218047ddd31af9c94772f73173022a061fed95390403b64d41879320a06db654a813231ed974cac143f01afdb953907f6d94e41361ee54a817f02ef009521305abd0e8b9000e2075410804572572346a53f6e482410cb9428048421920b048004791416320a05bfc32190601021e4c8681654932b04b8c1d508601a86b32b04025084c10c8621804036509016f64a3012e89b80009632106ea18ca41fdb932907fb64ca416ef22e6f16a16f02bd6e50740610096543042b03b1d0601db954390431d50601c7eb95a0406a642430d3f92e87743807b37b118dfcf9c02e54d412ea0a43ee6315f30686f01600ed8548058f42882a14c2017290a30a8853d92b047fc03ffdb9320904e0a1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x5ed94b41c8018c844117f7b6865d93b076e3e4ec1875d93b04036e0cc17b9ed8f93b043fb1d601caed87a071fb61a810ca76580431d8c601a76b93b0404b93753cc201870062e9e3310f0376060876931b0450c18a1865932b04ebd39138d8b14bc04e9198eee1b652c153b00021951414f457a533470017811b12e939432e19601636414f42ec186b642930b042bc1d5082010018b20765438057f9eb81876db86539052cdc992c9f0e30f00b61636310bc0002a1d9817a7061ac18018be7753875b84644ba0660aa11cc5de01f10c5e881b5e901d1e8c1b82d01d7b67f4ec12660a707707dfd32109052d41dc00a60be0ebb93d92b0418402e5898113c1640f207a0ab00183b25aec2ecd94b0a500a7524056fd7ad7b13894a52bdded381df5df0299394bdb86439040063b03b6e1a01766062c832a1c20132f06199cf5fbc032a1d015e80618c329c8601181834054320805acd6dd791794de52eee536cec15214a70b277333c4a8875932b05dd0db92dddcd2b52f01ed2a81f48590c281016990ca61d90e41252a51b8dcd1d8fa5cb126af475a86b93b05af418254bdf932109051dc32d8ca010793f3218630a04dccdd3b5be4ec10d0f4fc90e4fd76dbe4ec1 (cond (Nat.blt j 18) 0x1060914f5eb47d07d6172e4a8136b0ec8548056f29f2e568177e7f31e67f5773063a839c3a03ac0987542906e9d50a4100754330418e5062adbec7065ac19a20a7630804187e06395dc059c7800063b019a90ba76c3a6671a5cb94a04eb0182457b0e0062c418a80feca58041824064a419671e35bd76cb93a061dae4ec10ec764805fdbb3f6de8106d002b9bc9fd418bc0cb87180419b0677063c81d432e4c20142942847e4818c1f157f74428c18eda86b94b042d8193f5a41018e237c667758632a04329d4a01013892dd4db654390595f55c32d94a017fe4e30608074a656f0639418bf126086c45d85cc6f591158c00e073d76c062d02c42c95218ca816b04a5060dd4842cd28d29c01ae445cc5f9d21486815ea16e4ac15d3fc05ac5671dfe5ce00329950117c0ca5418045e46d05d06d4031d9501414e801ae1000ac77d5a7caed96a040414b01a57801919f8036e18c14b50a864380568c187cb86d93b04187306294d9dcb92c3e5950e41f987439045fdd32e4e81874d93b07b63e5ac1ecaf98b045ad30ca7548044fc4f0698aaa9d6e4ac1b85d92b054a81820c7ed85a0615364ec100f966194c6414f10cb862804187f6ff98621090588dd72e5281 0x58bc9f5be59dd8ddbe818aa139064a84ed291a01dd0193e068cc4ddbe83f425bc118c0186823f0679007246f8068a65b94b0419818c05b95ba0f70fd12c1352a1b86d32b0449403f64d41ecbfd3b0418e686cb32a056f806b60095431046d16bc4c43dd9b95900150858109da8494193406581580193f1a60021a54c193e06b064fc183d4675ba060fd6e57905905f4053e2c18ba063e019b80a7642805ab49bc193c061c8599ff21d24cac15b6a5c874a04183b06f006dc7906a46a8fac494190c820113a0a4320804850c828123400ed984046a56904996888c83b6196010eb288535ba75439040321d481062bc18ed060cc19ad2ea0670bb0a76418047ba971d9281a4c763a046da61d8ca41170005a829d5060164182b1ac060b45b96a0443501cdb6e190a4172c063fc2a19060152a16632616bdb63109076e18ca412f9001885fd1a52fc7983b2996010094322051a2a32e5281a6cb94a0419bf0a64328043c944f7065a81d14cd5c14bc18c2e0036e1841524579077063b0192106481f80e0679032dd5201258d0877e7a01f11fb7a92b70eca418054f8029504815e41fa1fb75cb92a043b1d5201ecfd97a053374b75d92b040063b969818bc06a0019a9)) (cond (Nat.blt j 20) 0x16ee069d44b83b1d0a010bf0f16add364ec1016b1532e4e815b61280f6060f82ddba8ac08068fd7d41a2f060fdd294ca8164ea7b542a043b150a0100ec65407b3f6d6816ad5364ec1440142d02d439d0b75d93b040062acd903842e4aa03801a3600a4324041a6675cb93a04290842015aa0c754280659508641017f85b2618c864113c08186a181a200629009865429057c8150842010668261908641724066064f019fc0019eb061953e019fb28182afd9321905d298ca81b85d93b041d084201063da61508641002d019a406688a0659019e5732060fc18e2061a019f5066a87f772194e410608c18785e75e6207135060e8665cb93a049a93c05e9fdfb3f65a81fd932090418ad1694e9062b83efb3f6da81007c87fc7e09c92c87d8013b4b51f11fe1e31f7271061d12c47d41875014ac48c5b17981833061d04b818735ed1aa17f46e0078c1b07e96e11d190096323061da4cac11b53c196d068a84edfb50b91dd1cc7137061f06ed9c860c25f7123064a84f419ea063b0a8818701795ea012a0401ca13bdbe97804f1784aa19e83f97cc186e5e93321b4cac1284b0013c4fa7274746d6f819e65bf064983f1bb979d7c4186c001869062ac1fc19e507e (cond (Nat.blt j 21) 0x41a2b065c81ab585cb93a0440689c1ae41f5066f5eadeb04f42a019a6067904f81bc1aa4070064a819e206b94ccd8ca442c1666065b8c9c1aad742b91b0405fc17963866c062bd8d01a6d0a85408044c4c801fd518842810a907c9876219041c01e418ad2ff069f84c0eec29d8820106ab0192357032cfdb6209041ae5062f1d52d8ac1005b01a780649019b663d7a14419fd0a45f5601e40060a4192c067cc1845ada3c19fc066c9e846801f43b69d6011a6062065346a44f0329d42010ca742805dddd610ca81875910b04baded031d0ca0100c764404ad31fb6da816e94766a6b84d93b0419fb4e50756e10b646c1a7d864a045ab1fb612810181c806ab5b91b017997c58fc58c3c869c58059c906a075007432405d214ca811632b01831d4ca01a75b93b045972bb65e81caedb7a05af5e004d0594a99af05981b41963001a7b0ca5428044c32bb6d68113461ae4006490263413817c6fa0019e2065e1d9fe61d524106213b1ad16f12273f77ea64b93b04363906200ca8640419e30018a1758642a05bd050019e80ba067989fa9b2e4e810bc069a02f46b98061f819be4ff063bc1925488066ec1971665701978987421907e5908641a7cb94a0432dd0a01 0x11360c1b772d0c6417ff0c1a37001b1e57f7a90632371fb001af5a75cb4b05cf84526430a040060c84068c88f029d4820106bc418c01508001068b84e81911515e407f76fc06423a0651f45787007e86742640c1abe22c6e222a7a1db86319048e1b069cd5d9100adc19b91f022d1f1064c9926b5755ae200065f507e51312612c3003b83d0ad44d4193432d06ba818f900806ba41a296f913c23c5460e8066d87b43d84065bc184a9950a4c6c10cb9548040065b552654d6a15bd094c4281001ab42226b8777495b5c065a9b977218c6415711c1a6900192c33d64ab41968069f819e466800196517b06b84192b067fc4acab261d8c64100964210438c5605e15a029508201426310a040068fc1afc067d43807065805d81abc175726376e50864176d34025908c13c4910230563526431a04d0a52108069721ca8100606ad819f606ad5b99ef9fb88a5fb01d4842016e028193b2d4fa18a4c6c1652931b043b218a017650bf01bec029d89017620a72108046064d43b21ca01066c21ca4c6c17b4536db9431904150c420101ad7f6e4c6417bb642931b043c80129db932190459ca915b82d15bc032e5501341abc1f2064dd5b0585eddf95a8cc068d01a322ea))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x12b3068988901868061d42d42d840ac739db42109051d17eaa1ad0ac15fa32d5f8062dc0735d9652190477a58b4c6c1062d16e97d4000d976505fc459410c842019653219042c45b45b99d41d88420172270806cd01ae9067801a722a5061b0684aa47e8580288206ae4183e061a9d842adea019fa0ac067f16fc19fb0a30a40d82b800182f6bb2ab1019f9067ec37340ca86280419b52387280a12b306c916f57d81c002b572f1d3c818ab067b552bc20bf82849c56f01dc00aa2ef0a006c1f906b2f006c881ae0ba654390432994a010018bf067881aa906df85e8a8818651390cb7528041e88060a1ad07067dcac1ca819e50819f4067c8298bb01f07d400cbe07cc9ac7d01ed6d85067c818a52b6ba86319041c0006bec197e06794036d9541067bffb64c6412e0062066dc18c0069c5b001aaa183647ac38838dde6dd7652c1009a019ee72106c9419bc1e9060b69d6d92c1060e1cbf6d9086417750679cab019e9067a0006189d9c5067aca90792a1b652c1fdb8649041d5dc819e40680679832194a01067900235248d01cc31d94a0176cb94a04006aa81aa80699124418ab069d41b6a26e060c419c02e50c41341950ca01069f01ae1209bc021d90c1 0x11bc073001a6d069bc3069d81a018fa076068a821241bb072006fcc9dde99a9dec3901cd8c43d4006cd0ca5e8d8dcbd588c1a31069841920107c874bc06d1b15f655086410864208042fc38589589000ff3a7b93ed2b041b0eb16d999a593486c1006e0dacce81b1dd18b9dce992ccac163563c14b958dd8816ccc6216326386220fea6480419ed778a65ed2b0400a506c80bb819a006ad819a93a01b4306841ab862a4b27764352b363806df4ae58e4034c84c12e15af181b2936906cad7e01ab836b758621a041a3f879421a04329d4601068fc18a1063cae53b4ac1001ae0437776b86ed3b043590c9e8fae7f4ec1410dc0067e01ab41b77a41b8d98754905dd01a7b0365908641481aba06bdcd06c80a2ad06090182362c581e06bd8b72d3b4ec12024a50a601a42742fd9421090502b306dba1ae50a8186cb42a06e53f4ec1067bddb3b3ee628100ad018a9061e9fa01ae32bc0b50755f61a9067b4018727e1a6cafd98a05d81ec5cfc1b67483f29d60107c061b81e02ec1c4014021d9401865943b0766194e412782b5062cdcecac4f226061a818770b773a0b8357ac2bc027d76006cfc18b22ac061c818a100a8c1aed2e206d801aef06bcc1a7c068901876) (cond (Nat.blt j 25) 0x10096320041c63068b61d258ec1fed6329043290ca0126f070ab2b61d28100ca54407fb61da41caed85a0615358ec106f9fd9508641301c63cad754a061d758ec1ed7f65b041c26caed74a054c9842c1742d61b07fb584241000329d5012ef2b5181c2e875964b046bc1b2c542761b07b2a18641008761304000d9643041effb590e411b163c06c980068d8036594c167c63fb594e4106da98e529018ef06c8caacaa803f70cb96080432e586010cb96280432e58e0166c66d00cb962059b41a700cb98280432e60e013f106384032e5d0162e0698432dd96010a406bbdfc7f6594e410669003659141d965329076594c641965db3b058cc03f6e54100db94704d3b467e1e46f40f023867f0c67e914be41b6332d06ed81a6006bc9d218ca812781bf2794018bd06e941b386690019b7067959a05b801d95081067f4ac41bb3001ef658c864106bea1b2e4e810c206f06484bfc5d4b8419fe062c44063c06d05d01801b37001a7c06f0c1b351b37c022f2322333240cba81a7b7acd965429041b331b174006b673067c86b819f66a906eb003b21901068bc1ab300e062918f8c801af906de819f4067f41baa081b39068b81b37069dc6dc1a41ab2068c43e43125 (cond (Nat.blt j 26) 0x100ca656041ce5061a4db9ca14c6813ea060ac9b7b64c86412700019a0065fccf0422206ca8890cec8948e4183c38e9832a10a013734b922b67c229001ca306abd4b0ce80329d4811ff06c9ffb6486413e79875219047fccd88808e40364c9411bb219dc1b36223a5b842a04db488cdfc894032426f36e071f40070fc1abd06fdc6a0d881bfd767167009c89e01ba73220ba874b92b069d2e4ac136af963219041afd00ca74204329d0201071d888c1923365874930b044c88841b2c2204af225008271264262a4b932a0692e58a81069bc0365894152f0b400d9321042bffb4c864106bb003b58d416b3003070c01ca80688daec1e772e54e410ba07906fa5ac53f01ae91ea22901211abc69c02ffeca864905c941bef065c80062807fc02a591810a9432805c881c42a594201071941c660673a7453d41bffb59424106d481c74071e01c770c1bf30708c7d81a32b61d68106ffda06fd9b11c015098c6c1066fed6319041c7c4fe987d65b041a3c4419a34c1c3cfed976907fb658641cad974a05d0a586c101da8024c84c1cb942190772e486412eca76b92b04186e0f4061070d81c3763729d86414e57ffb5886417729f592c100d9623041c62071980258c9c1 0x43a9d4a0122a06bac196c1f2064f4aac193c074852910b041d356fe528310a06e0f646c1001aa6067f418b9074b41cbf071a01928007652205d6e4ca81072f9bdc2a148201652910b041b32074b9bdedcf646c1527310a040061d418ba071a41d26069fc0071c41caa062981869062941c4f981cbca7cb85a0418b2073dc3a950a01062ddba003a99501072dc0215088173f20187ba8b932a048edc1021e1060d4a40b1205c2dcc39e074e01a79020ae4c68123b701d36069dc06e9cbed96a04d0ecb8780418640034b92ea6e6eafd96a041b3800182dcb6d93b047a8ed65a04e0f63cd4110ad43a488c60ad8c68193fb82a05ca18c681b87f96b041d2a001b300ea87280403aa1d010ea842807abf71681061e86728430a0470ea7208040a8edc5a0588f15364ec12a8a8c542a069f150a810739c2a084201220cb5d93b0440edb828041b3e82b531a0538c1cf53c0b87d64b06e1358ec1073ddca10c6810003b7280100dca67041a06b418e926806b06c76d781a65069ec1a2d3f2070dc32a1ce0106cb41bbf879210a0661cc8641078065d69ee58e816f00624c9a88ac1cbe4f7070a88b88bd244b241c237fbdc65439065950c64123d074310804032a150123c))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x12b506c98186f07a06eb02941f89901dac069dccec1d36527430a041da7643910b041eddbc180006aa41a79069a9eadea4183206a88a06c8c19eb873941b04214842010750749c1e0d001b760098657041bb206ca08bcd900259514100975370402614dc1241aa20698c182b00b9437041a7adcb9419041a76759432a06a2d0ca81653941b041aa60a5076b01d260b0076760072c01aed060c08d42c81d6c0753108041834064858c6502c107c07e00186e0608c1b41a6200a8756041d2506b075e52a81a647af70024c8541541ae8068fc1d6f00edb84041d20072a43b61d601739072a42f8196b071f01dc207580ad41a6272b2b400bfc18f8068d41d7606bbc62ab073fc024c40c1072949f5ce4c072a32d364ec12fea5cb42a05cdad0b646c1071e44001d6cf96431905ccc1c77a7edb4a048062bc01d0808111b752910b05d731873d91b04085b432a041c7d1590a442c172d0018e187b432a04a92d0f646c172a001bb6071fb6e1086410084320041bbf081af3725241b0ab818e60019730a906590ac819632ad0086522049b08c0f528431a05c901d3b2480018af59dbc0260c8c1009732305d2e4ca8126d06e26406ee01bec074954181bad071d41d6a46e (cond (Nat.blt j 29) 0x1076f109cc4281001c620718c1dff072c36e148641009874504de0037219c10085320041c691818aa3b5069bc1c25077b8029d09010a7420804cecbf1ffc4c610a442c1077cdeb90a0c42810b2009fd5f4bec19382f9019f002e59501076c81db363b064e05070dc1cff077d2e3659681073e81aba067981ca3061b4ebd1981d60067a4192a1b507791fe828828c1c610cbc0ad214a4c6c10ab27b7a83340ad0a50ac076fc032e4f533312a001b3106ee81ded076e01ac1d6a077a81cf306c0688593651681690c1de006d81d6e59281077881d6c0628cc841be0071f46c8e7752fe3ef3c1bbf4000097647041cbb0097437052066125066c881800c840010697717a1a76b91b046b41d670ad076ec1aa607384be82f01da5064f819c1d6500b9750041ceb2e306ee81c8036dd14106706906800bb8290c42017a2065881bb606edc1d63061e8be071a91852f576c001db206877a072f877a1543761b06e150c64106ed21dae46c1061d8bd1da0bc4f8951cc828106ec76dcc8641001db04e1069ec1cb60b108bb87069f01caf075e81f819331807647742ee743b91b041a6e076bc1b28061873b91b041a41f81941ec0063f4291ef41c4e88197e0792be0bf 0x4e90e841c630b20b301fdc1827b62d91b06932d8a81161a4b632a046d41823070d85079a01cf7754b91b04dfc1c3e547210a06dcb646c1001c34063ba1d6d8ac12e4078a4d9a92d4ca8106082d4b646c116c7be001ca9072a81d71075b52ac4073d84ac518391520842817fbb82d91b0403fd0713ac2be001cf21270a7540806152442c1548310a05fd43e806a506f81fc8ae41c3f0758468ce9d28c1ca118fe048c02e63f506efdfc41c25070f818e91a272912b001a01c3a06ec0adc2a06bc1d3c076f48ec1c3c0086542041d39078d41ceb17a0075320041ba5201bbc7ee0ea7548041c60070e8e904a4ed03a9d0a01071881d73075c4c89414fc3f64c424154b932a042b13dcb53190400638c4e41c3f445380541b74062dc4e41e3007532080492bb28d85ed02c0218c42010a70c1c370669418ba7bb0788c1d35fdcb919041c3a070dc18bf070ec0077a81c69070c04074ccf062e01c32070cc50058c210c42010668419a2077a01c2e427530a041d303018b5070bc1c30dcb63190400a40f50f312e01ebdefe10ae46c1542b91b041b0037244c1101e21076ac1de1070b0197a00b6533041df712aa7cb54a040079653c91b05eb01a76070a02a108201)) (cond (Nat.blt j 31) 0x40062fc8c4b43920afd0067cc307adc1e7c23c077cc1e7e0658039a61d4c6413aa011b01c352b5063a01cb706980ba01df707ab829439038f661d0e41dc8743904e9cef41d77064f01d74075ce9fb21a813bd4773be1af074df72e4c6415e0001c3f6fe074c519c1d35072c802194cc1070e372e14e4107e079b00079bc1d2f081afd6fb075c51901d34074c41c3700510807ab0ab01e38d98753907721d4e41075b81c32075ac1d6a008c06075b41c31075a81d6900a97f658c64107a9c8b00071a01cab3c1d7b4ad07a981e6b079b41e7cd654219049909a41e7e22cc87d65b048ec1d68070b01e66075941d64d97f65b07f65842410ed9748048b00228075a88a4025d84c142b961a048a43b6d0a01cbd974a0432d0ca010c1dfc079f1d4a586c1264074d81e6a0019b7875963b041dec078fc8dd4ca582c1ed9f65b06d3654e81001bfe0708c1bb5071a01d70073b4180010c858142f4354280042102041d633e14251e5a4cb82a06932dca810668d9fc1c320719e932e0e811fc0f06331fe1ff2f2699441bb7067a81e73078f81ab8071dc19f2075e860f4066112ec1c60063e801d500812f0654910b05fd818c19ce8c0079b41cfc0649dd52e4ac1 (cond (Nat.blt j 32) 0x4cc442fc064c41a652a3081f2907bb8ab81e6507bc019b21380743fd012fc1ca8328064ec1d2a06acccec1e6a13646b137432a7cb86a04fed0cd88019b0077076b08918d80065901eb5076d18db53219041938a64b53b04cddd068d5c901efd07be81e6407998db01a31079881e637e200d53230419dfddff49e81e68079981e6a065aed93b4ec1caeb96a0419717a0001df52b707bd81ef9001bb9381ce123800d9634041df352507907bd0193c401ef72ef2b507b801ebfdc9651907fb5946415f6594424106781cf44076f01dbfcb8ed6b076619464107bfc0141c6a327510a07661d4641dc87519041db5071f4087c963a051071ec1db301c064c01ea10768001d94d0107a882dd94e010a9653806614c8641141b3e071f41c77071e01db20ecb738041d7400b8732041d6e22446e071c82f01c7106fc72e3656c1067f0400bc818fd007632004bf3654c8641070e819f9201ee16e807aa81ea9077f4025944c1fd9651904196fdcb9519069ee54e81726d98731907721cc641076981c6a0768c1da2001eb70788c1e7f078841be6dc9643904ca019ed00cb95304032e194177cfd532190772d90e41cb8ed5b043ad90a01075efadbf56c17b606f9ae3b25a81 0x1580077cc1db1077c81f2b7dad81dae069ba86519054067c40532065069a55842dc3077c41daf077c01f290728c1daca86b53b0400c1eb807ad81eaf079c928b21b54ec14a0076bc1dae017e81deb07ab91fd2800076e01e26070076e41f75076e898c1e2506efd3c0a98036e1541db54219041b41901bbc7ba0ed9648048fd5d14881d6d073d01cf113b061066a41efa067068a74b53b05aa5307c881de3194a403f64cc1068fd853700f953404a069e403f655c1601d65681ca615cb86d53b041ca707aa41c7607ab53a41de306ee01de4077880367181eb6069d81d630c1920072981d7307ab08f01de10ea6428041de2601de110e0678430018a107a876e1946415819bfdb9510904043200b953604dc9932e4e81181dba077f94941ea55a70ec6428041ea2c8fd95a053e4187a0fc8648061b2e5681001db7075d41db65e4071883079e1cb93d81d72006060ac1db6076d432194e010c1d01c0eb86d95b044e81d34075c93cd7841e75032e54c241070069948675013c80254c8c10698c3b654e0106e0ed86480403f6554106b071bbf54c8241642951b06d9354ec1079bc02fe064cca941e6d33e3fccbed95a041e84b819aa274075981ee17fd069cd3a40)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41af53b1067cdeb4fcc3e42f01af10bd1837a9068882ed0a01fa200764200400fa1200f807dfc1fa0078882e43fd0981aeb079fc1efc07b122062ec18a6062881dec2beeafcb6a061ed90a81121001f7507d941c31065801fb507df41d2d5e207dd81f7c07efc3876e1d46410e4001c290ed9638041b81d2007585ec81fbc74e2cd1c18f6077c81df107ec81ce107dcc1df4069ac3c429c1da786ed95a055da9f2192810fe86480723f65a8100fec86040065b5e9c1de00789003fb2981078bb2bfb1e81078b8032a1c01017603a82a82882ac1eec06b065a41dbc2ae2a556d0a006b983cb2e754ec10042c006af01b6107adcb932904006591df81db70ea870804aa03aa1ce01076bdde61ee542816fd87b653a041bfb6e40095301040254c8410bc1c1b6c562070d019304ff061d89e85060180063801dbc0ea8648041ebf00b8653041f7a4b107cec3c02e41bc1c3153f061cc19360ecb648041d6e642b91b05eb4192b6bd532910b0400778c1f34076dc40cb9538041a94e92b8df53dc1b31063701db9077dc1dc1dba07b8b21b6d6c107afc1dff00036e54c100db955041ee807306aa01d053790c1db5077cc1db607af81ebc062d41eb5dc86519041a819f3 0x107aa81eab076bc1db06f406a881bb71ffb2e4e41cb9ed3b041ab7069e01df30fea728072e74cac136fa7b952a0578ddac007a9c2079a81ea26f9623074941e73001e7f00b87470403b2e101065e81e3c73a7675e2066ad6fc1eff36a077b00069f080c1d6406a9c28201f207f8c1ae5009320304182e5ba06f9819a90769019b15bd077a8da00079901eb2141df8073fc1ebe079b42079f8d076916e41ea12b801baddf01f6c5b806f907801eb95ae533078e292e18a81dc86219040076941a752eb079ec18e97795b5001eb6078c418ea2e907ae41df3069d01e7a06d91de21f2d968106dc41bbf079c86ec1fbb5a9079c54b81a7fa4c862a041e3ddb8621904072837edc93219056bd48c1bbb37f864c93b041ba5069bd6c4cf025aa6e306ea01eb307abc1eb0001df0077d41d772e5076f400769c1ef35b03330076526041fc1ca900b8765041dbc5a2077b431d952012cef41d65364181c3a0a05f30e1ae5528106dfd2e84e400b900da867042079b01f25069993e04dc006685c801dee07dc01f7b4b71366b16f506998be45cc1f2d0019f83e53f807dfc1f6f07e9c1fa607dc43ac4ec1a700ed9848044d21d64c6c1842931b0509d442811e80019fe07dbc8) (cond (Nat.blt j 36) 0x41bab07ba1bbc0258901bb807081cf41d81d7207b9c1e30064f81ee606f981e3367b0628cb3f8066e8030187e201ba862306ea43aa1960118a00b8755041be106fa43fa1d201078e0187f3f4067f019f7067efa3f65a81071a01e33a7e865a0407670789c1fb507be8367406aa0187c06fec19f907c8800798c1ee6077a81821230078a96cc073207ecd9c8187a546321a0419f67fd07bfc1e7e001ded06fd01abd333079dc1ee3332064c41d6706eb419f507894187806eed9c0073807af819f8077981dec079943a9d060106edc182d331067cc192f012f41ac4b01d5373607af019f6775077901dea079a42d0cec1e6322a18cc0cbc576a06aedc996b56b1b8c183510192e5fa63e64b932a041ba307ab401d0848107ac5d84006bac29cdadeec1c23002b937ba0a606e060c40075f9eb4c2c2b41bff40032e4d4145ee1e998e372cc824100ecba4041e605f546c0eca6480772d94e4177bdc321090403b2d90106f801ae4a65c32b041e35325079818a31974cac172a001b6406e9c1bf757b5ee001abe07f8729fa5ac106cac1ea807a9c1e7c7ad3b753d06fd4ee5ce4dd400798c1e620a90a86408041e31074c4d07f06fc7f72e4e417aa649320a041e28 (cond (Nat.blt j 37) 0x10629418af17c0a19418a73f4154b81e6910187506bb8183ab93d21b0418e7062c01a77062940190c5c14e106284186a063fc1f2707b903e8073c062e4183a062a41e71076cc1f2607bb12b0187b0698401bc0a0f19a16f19ad2ad7e1cec187f062a01f2501906b981ff40a0dc1f361b80a0e46e418a0078c418a21c014c84411ba3ed0bc119a58f14a97d98e819250096213041a2ba4b853a0448d0d06f83f1990fc86ec6079d07068ed207ab4197807080de800a0de5cc842411e0078a40523078f81e3f079801e610689d9c018a4009532504fa03e018b006ff419803a9d081581e6f067e01ea900ec7460419f83c1f243080b5079902a1cf47068d419720b237607a9cdd03a988601874920b040298c841068aa996e4ac1070b01ab5071d06c68ee14a81001a3026a061f0187d001e27070b83e01eb10fa8648041a2d076818fc1a2e268fd95329041e3d069941867061e83805841ee1061e43a18c201064fc0061cc3932bfb128100ca740040543800593c41e2c078b840e77f27a7649321a043aa1c6016a3068a4006e801aed0b9321804187b3b307afc507cb4d801f3011d9c1a277a677b077d41e7a079d08ec3a9d020106bf81be6748652a04eedbd01cbb 0x41f2307e899e81b7c56f1f7065d009875329041c370076536048b01af106cb7654c8241069f88d419ed329510a052015dc1d6700dc963044fc19641ac0ed9628061fb65a8100ed9620403658d810ed9738043b65ca016f906400b9656045e05e418a000b765204037255c1061f01e7707bbc4901e760639d54670688028a622900cb955041a670799e1da54ec1649532a0419fe074e48901b2806d981c7b06d9f72d482411bfb2e5641066f018e70669bfb54424100cb742044e87164cb546c16a73a3001f6b1436a6429d2d4ac107bac1f6507ac81fe507d8c1a3d0e7079ac0721950b041bef072b01b72135070a80561079f01e7d079f81e7fdc521090418bf6ad863952b06e4f14ac107b941f3f00b87400612e18e81069d81f3b063a42a18c201001f20075cd2b0287107bd01af70a09428680a0a802614cc106fa41eb6242079d018b8062b81efa077840476e5486410d9e18961d254ac1062ac1ef7076f8006f881c7ff5321090758c8424106ea36e7d4ec107cb41ff807fd81fb216216c07bc01eef0018af07cb81eec00c8742041f2c076e018af07c841ee87ee079ad7f81ee7db53209059c01db413d076f80192804cc1aeb07fe4283c07cec6f4283e))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x116d987d53b041f2506ba0e2a756b2a52c0309f52d829236f7001af70a0841f3007e801ab008186607fe45ac7b05a829226f60078772e19641dcb651904287f067b828ff078f41cbd0a3e4210842016f256527f84b962a04bd870842a0032db54ec122f1bc001a21068d819fd0689c283a07ca07067ec01af2a8074844d06b1c9c186373b5bb63c064cc1f60fd96219077258864163b13f141b740a39428e70095303049e41abab9c953a0419fc068c419f806888283507c8f72e18e41067d40071b822a85a90a3e428f706df96bc1fb70c19f7122001ae707fc41f2007ae5306df56b81f33a4b652a041a7f120001ff0106989fc4b068dbf9cc8193c4a65b2075e08b56b4b8828be06d981b37546310a052a0292e066b01ba1529310a041ba9011fc193b00d932304eb019c4f1ba928803258d413c28b906ea882a0d987529049d968028f062d07dac19390a3b94a41b75965ed3b05694e941fada8fe96a07fa4c4241ca8e96b0419fdc65e93b0419f910007f9c47fe07e9018327ee52777e436064cc1f6e627067e019fb07bd3197b4ec157fa4c652a0400a084406db1aec28e507bc61f2596817f3072d8b981f6907df41e2863912ec86ed3b0419f312c001eff (cond (Nat.blt j 40) 0x10a1c075a20b9542804293b603b26160169d8953258e81c54d63b07b27f5ac1700d98761907721d86410a1c01f38011075ee59764ec13370a5cc297500d5aa0777b60a5c82973a5b962a043b61d2010a5c9ab02061b8d00292b0a6ac406e901d763243230a489a97f65d8e416a532937a742931b0405af006321505d5258ec1103b65d601fd97619040fd9876904bec286a32a854963b0429a10a4915a8000987530428ac072f06c81cee03b3e61681ecfd95a0661ff5ac1954d63b07f58c8641002929077d0014c84c1072c97e14d90ca8157d0a5d4293a07cdc28a652c0a0a9df1ca029370a5e54e5ca8282d06ddcbd94fc29760a97548041f652ef07efc006ec428bf0a48801d94c810a48ca903b02924077bc28a10a975380401d50d413e4fed9659041ba206eed7b01e212a8007652405ba81c7f5f1201fef1802a1d1810a5982967065b4292f07dd4c0698047221a10a4b81d3927127307cbd29a13258e81070c5dcc3b721201066b49d006fd4be07cb01aef555c8ab123242ae4000a4fc1978964d93b05adc5f1ca8000a8646047981feb0a290296008293c065d56b9ad5ca000a4f819650a49c4068e05d986219049b0292507fb1be41eb66f74b8 0x1077902b02a54ca0157b4c29e30a9742805f88fc10bd0b8029d08815b636c075ea61d0c6414ff7287c1dea0a39c28680a2d8db090a7d9cb029f30729d998706bc428be06ed13cdca43fa99601dcb8439053e4192b0a4e82064a81c627fe36b001ef3060e01eb4a6ec84a041dfcdc8421905be5585be805f515edc2a594a0107081bddbe0007aa01d2900a542605bd860a5d828af0a2d7f6590e4136efd97439042a590a0106f6ee752931b04f880073074b889029780a5901c3c0a6d4029eade9028e07a256207ec48801dbb5f70e67ae06b888074b4533c874c93b041d695f20a2b828294e3063f42f07dc306f9c28e46711f80769ccf5ea41fbd07fd41ba400ea8640400f3062ddcf81fee3b37a7726076947d8007fcc2e9bbc01d4c9010e2875c93b0428a907dc400a7a428b43e1db24ec10a29c28a101da001d085410a6981de30076412041ebc0076422040190844162a6fd0a6dc29ba17b6594641fed963907fb658a410a6fc29a407e8428f051f98d81b8004900a6fc286e5e419798bd81f300828aa5636b70029616b80758029ac0a1d430a1f428772fcdc8763904f9028f1071940d98763904be028ef3e20718c006ecc28ea0a1b828a70a6f40372d5c1)) (cond (Nat.blt j 42) 0x100a5424042a6000186c0673af06cbc1bb90a6a0296ad986439041bff0029e00780af4a70a4a01e770a48b72dd8e410ac0a19828ff065b0007cbc29260a4801e6644297807c8c1f30079cc1e28079d538002e5d481004b82e5d9429bc0740bc0e1003c41ce30a6c81842a39069cbfb6592416607b106091aa80190c801070ec1d7d078b4363e06080eec1a82a26071abf650c6410a89dd841e79079f029b80a784006cc830a5b4b007654604297907cd81bc00a6f8021d95c10a598407cd160a6f9cf593a10ecb658041b2000b8652042978077c0007c8828f90a3ce1db252c1078e37250864100dcb85041d2b0a5a13ec1ef3079941e63019ec3b660a010a3d0d07cb05077d81ef307bb4287e5290ea76580428eba7ec84a05a09cd9ccddd95e97015dc7001e69061a81efe079b02926075e54814c029f753b06f9829f5829431a048b659750ec1fed4319069dbb52c1001ded07bac1ee46f3078b4292172b724d94310905498c42810019367a407b9b6590c641060a4b901de956307b9c1ee6072c029ee0a1c53f028bfcbfd98a04df5cc4256c4e5064a0dd5cc01c6c5230a590193501ca5c99e9296d90a81071a8da4dcc9a02924002dc02a5d1810a7ec29fc5a2 (cond (Nat.blt j 43) 0x5fc018a3002a5906010aa9c28af0a5f84a84bdd524cac1061e41e7c068c09cc1a750029be3070bd679103072a92d96f53b04d0b96ac0a8f8efc7f4286e001b790a1c10dc286c07ed0283a3e00a9cc2a720a9d40078fbf6594a410aab02a71062f81eb0066de1d658ac1620071898e0286926d0a1b41b76001fa20643218041f710064324041f7d0728951908681481e730054210042a6b079c41eaa066c4011a8c2c9bc01f7d07db61d650ac107de41c7e3c60ae0a9a54858c2c107a9c00b10a9dd0858c2c1421650b042a78fd9630904282b1200a9fc2a650a88c2a6801bfdc00b96340402e5cd0107880bccfb32e750ec12770bc6a3061a81aa86fe3429a906699dfcc1c3ec59418a4a7b962a05e91e983b61ca01082a82982a710a9b8007dc01f2a07db5b876d94b041ef4fd96549041982a3b07ac82a3d00407db42590ca015c1f3d67206106407ab41f620a5a81f6400a8724055cd5f81c29065271067068001d3e0a3078d029ad07cc9ae01f31065d029320a2f1df0292a77edc8754905df00060b018320609429610608d7904e400a7c0297e0a9c01e370a5e4025d4c416745e82c907d98776f0e3a5b762a047a17f040818290a4e508c7079f005f16b4 0x10a6f829bc169001d704640096425041bef1428bd0a38419a0075b85a43a03b2596010a78519829bb16613b0ecfec9329042a322b207ef5d6d906810b907cb8007ba419fb063b41a356401d8848106db41ffe1859029e90a3e82a6f0c800cb9330460c29b606a8d6001bbf06fa429fc06dcc29fb1e986b932a041bbccb9fd3b0400a6e01cae0a6c829f887c932a041be5ec9fd3b0400a2bc010840c10032103041d7c0c1eb0527641a0429fb1c0120071d642109041f32dc96309042a240aac61f259281987d64b0429a70a6b405276ea73442d0a5882a6a737063b828c2aae85b942a043a9486010aae403a9d5010a6841bb7fec94390450a68829a80a0435068a41e3bec8fd6b041fe800fd6350661f4cac106788043287c942a041e3607f9001624c2a630ab8c29725a66e8081cbc3048c1eae064063a829ab062a818018418b10a7adb803bc1efc07bb41fba07a9019ee07dec1b32001fa906eb01cb60a28c29f213d0a1fc29aff63210904713d0a5f029aaed9f63b04025d80c1321960b06d764ca810a0d032d48601002978d97f63b04282a0a97328040072c43e01ea36429a05429e007bc41e790b942180440e30096427041fad062eff658824107db4187c)))))) (cond (Nat.blt j 66) (cond (Nat.blt j 55) (cond (Nat.blt j 49) (cond (Nat.blt j 46) (cond (Nat.blt j 45) 0x41a67000321d941101da60abdc1e742b6079d82b3f2df0a5c7b27d4ec11fd84c932a040075b428e5181db2064401a62070c81d7f06907bd82866865c32b041f28075fc1b829e9007520204296a06e070c41c276680a5c41eab07ab01dad06beb6fd3b04e983ad952013310002e590810acd43b2592013e00a6c7fb254e4132d081eee079fc1db00a0f81a3a067068001e7d075d9d2d94a811c29e20a0f372dd4e4107dd40c96d53b0772594e41079942ae6001e630768d1dd507991ab41c2326d69ac0283733687c952a041de6c95ed3b041c220002a5d5810cac028a40829f21c1e3f075fd1cd1101bff0129c7bc2af8078fc00a3ac9079b81962001efa078f41a2c063f81a3a069982abe4c1b7f07ccd7b8296e0a0c02a670aa06edc1bfd00754150590a9aa19724ec15c29a02e40a2d400ac882b236f50a5fc2935064f852aa07bdc287e068dc192f07cc028b4083dc297706ef028fd101d3f0759804a2c87d53b042af1078e000a4cc1ca61ef6a3078dc4a402ea0a39c018c85010a4a50dc0194c4c1067c4014c840137c07ca41a30002a3e0aa942b2507bb029b40a8b82fdca81ffc077c01ee6401eae082af953d0a4841f330a7c02f85ac29230a7901a29 0x107ee428a8c87d32b041ebe6fd3a30029ef07fd82a3d00ecb85041ec507ac9dd82b33001d7d4a4075dc28a90eb87480429ec07fcc03b2e1c10a8e53e721fb5ac17220040c2075e52801d730ad841ff00a3ec2a630a4cc007da81e6a1af07d802ab90a0f5f901fef0a98800a1d4282f0a1981ffa0a9842b2c07fb828670a5b81f3f0a3f4286b07ee41fb80a1f800c2864141d760097637040081d7447b075b82b3c0a79028f60a8c82a33001f65079946a81f3b0aad0283812966e1640028700a0a81f7807fd458c2b2766d0a188296907ce828f80097431042865078d81eea0a1e000c286e0ee0ef07dd01f610064212041978065901be533d0a0b8287607cdc2863001aa2079801efe07cd81881ba700ba751069edd96810acdc2832076942aad076f82a791c29312a8068f44b1bb0fa429f90ecb718041af3549321a0402e5d00100b871205d24c86810abdc2aa600ba81f37076c4cf428be064ec1a7706a8d41029a70c2b620a1c42aac079e41db9079e01e7a069a41daa2a333c6e63ee4af64b952a04cc8dbc1da50730a6a81efc064c01da60a7c02972070c0ebc29790029bd0a4c4196d0a3c82a2a4e0228079e02af90a3a9f841fa5077e4286b0a40a60a5) (cond (Nat.blt j 47) 0x10a6e01b70077e82bc50a3a028e407fe41f2974025940c1db87639041dff0c84218042b7d0afa01d61001efb710ddcf41ef16000a2e85bc28aa13b1a57e0076f01b81fae07eb419b106bb439840a38c28b00040a2e45b828a90a1cc69028aa7bf0a0f82aa5060b02b7000cb876044f5ef02060d81ff90a2b81ab40a3842be707fc81b69001fa11b50a1fc1fe3002076e12fc1db20ae802a290a4e82aa20a5c8007ea41ea907ea07b81f7f06ba02af80a1f5e981fe10a8cc1f6d002a7d3aa06e94510307ea029a007e9c1ae7087b41ea80abdc1f7e7a50a1f02a3207f801f6c0028b316817e0a291ee42a7b0639828a907df46c4287b07efc0076d12ec28a2002b7b0a58429350a9e4296d015987101db214c9d2e429600a9e0296c987d63b0429280a4a400a7f58564202a773a4142a58c601076bc0190c481323076a029fe0a9b02a6dc87d63b0429240a4940601f7e00d96310429751003724dc16c04cd541f7b0a5cccb4036e4dc107de42920077cc197d082b730a5fc1f81fff0a9c8077e077801d490a8b4286a3e306cd872630c28ae07b94642172707aee1e54ca8100dcc2be9d2ccac1071dc8fa13258a810a6c8007b801aff3a507789bfc1f39077ec01ec (cond (Nat.blt j 48) 0x41bc1a400a3ec28eb0a3b01dfd0c1fef07312006e0680100ae8c2c231e70aac9b9830a3e828f60a3ac28250fd9858042ae50aca82b330a0ec28eb07f8c006cb87077e82981eec37e07f88297218010841410c2b3106bcc28bc06ea05fc5f48b82b287fd061aa1ee50a811340a3fc2bed0a0c1a002ae11b52630aefc4c5fb04b94902e190a01001fa50c0369077b82b2c0aaf829ae0640a5ac296c001df307f941fe4067a01b30182b2b06bb428b606e885dc2b220c28fa0fd0a0ac1ce65616e58a810af9c007cbe1ee58a813f30738ddb41cf5b87d32b041e620a7a02be40a5b000aae08ec2ae00a7c42be90ad99f893edf8c00ac85e0c2a2e001e34078d5f941e300ae841efe0a1bc28a4011401aff07dec30ac90d801de50a3dd3c82a3c5690aad403594d41772242bf64f7001de907507eedf07aecdb41881fba07ec42961078d019be06be891c2b38143f2e1e010a8e419f10a9842be407bec1e3b0ed07bf01aeb765072ec2b7d0f607cdced41e7fa7eb64a041e3c0acb4019509c1071d01ff00aec428ac078e02b27002aaf2a90bb12707be41ae80adebb5bf4ec1061853c42b3d0028ea0afc028e60aab5dc3661942410b876a0aced3bc00a99c28a43fd 0x61f58ca81100372d8c15b375b642a047b58003068ee1f64ca8107e8c287b46506ec82b6d072ec2b6b076e804e106de81abe0ad801db90ada81efb0adb02b654c1f245000adec02e1d5017429f700b86500428760adec8b429f10af85d2028370a2a479c2a64101a2f7607952d8ca81cbd875a042b28001a3306f9d52dd8a81cbd965a042b25012a81caf4f736d077f0af8dc81a6a0add01fa26e40ad882b6a0aeec35950a1c02b7e0a7ac2dd90a01002abf0a3f11d41be84630ecb8580402e18cc10abdc1db73c3736fdcb6390428270acf81a2b0a0982b3c0a09429e506e8c1cac0020a0981a2a0a094282443506e882b3d072ac2b3b076a80443b64ca010acbc1b69076a02b3907ba82b3b0acd372fe4ec107bca9f2cca8100036d8dc1079e9d52ccac10a8c420a085cb42b32001ffe068b41ffd06cc01ffcb64d32b041b790acc1d6d88681cb6d32b0400a185c864c2c106a881ff7002a7700b8752042ae40a0ec1da60a6d82ae60b76318041ffb0abae1db64ec10a89c19f217a001f3e605a003fb64c11c2ae91850acdc2ab80aae42bf0102b3b077f4ddc1dfc0a9c82ae0c85d63b0420a6ec1c429780a5e40182ae62a7069bc0077fc1ff1075122002b32))) (cond (Nat.blt j 52) (cond (Nat.blt j 50) 0x106b9d2001d2a57206b943b60ca0100db8370403720dc107bf83b2cca01dcb310904e06bc428a206f9dbcb8d93b0696e0ca81a7b832a04a3c01d4c981875210905d6e0ca8106dd07a02aa90a38297b6528100dcb77042a390b29f1d764ec10acc81fec06bc4283aecfd87a041ab7d86f93b040072f84e82a340a8d41f3c102bf4140069e41c81bb5141cbd1390a8ce9dacc6c10a8cc70ecb728041bb60a59802e1c8810a1a42bf00c1f385f707fc000a2a9d941fe70a8bc28a80029650afe02be00a0c42bac0b0b61524c6c15b30a0b8eb800a5ec28a00a4d4297826600865410428ff0b0c420a5882bf50a19018f8002c68065a428a50b0b0287d0a0c400aee82c210aebc2ca12650a1a02b300aea9d902b31062985bc2b782a02429780b643280429670a5cc8e828a20aea04601d056428ae073b49942a290a3a4600ba7610403650d410a2a0286806ea41a6c073b400abf029667c283e0a2d028b60140705428aa2610a8972db652c10b763280428a30a2c8006e9980710c2bab079b42ba90096537042b3a580382af60a4cd2b01bff0a6f91e990a880018c41411f36f70acbc28a40adf9be01def75b631a05d6e58a8175b972a043b72160106300ca857042971 (cond (Nat.blt j 51) 0x1501f6a0a0f41c68071b0187c4734ff072a45e81ca8061fc1c74071f01c6f0a2d81f7d07d802baa0acb030a6d83d82b3274b621a042c3d013d41de807ee02b314f70acd400adb1fdc2bba0aac42c36067201d351b10b1d42aac0aea41ec2ba407c0a7c028e40a78829bb0b0f429fa0a2b82caa182cb5071c42cb16380b1bc28ad0a2b0306d0a3b61524cac106c902cbf0add0055d2e0ca8164b832a0419c35a000282e073f42a220b3d805829ad0b2bc2c3c0b2ac2b6f0b1a428a7007a890087543042838dcb8549042cf10b543280429750b2fc29340a48b2d7652c10ecb5280402e148810a3b828a60a3e41c200a38018196e0ca810642ba0a48c1ec2a7e0760a3901c22002c2e6e20b19c2c2f0b3b070a2f82923ed9f53b041bfd07bc118028f62702f2070f028f40b86528041c60cbd952a041e3f865930b0429a04886d9428101800b83220552e0ca81502bae0ae982a9fdc3cbd932a041c6d342b6e302a740b1d42b710b2c42b6c5b9073a800a0cc1bf90adcc03e58d41cbd953a07b5fe5ac10b1e43b5d52010b2b03ed4ca01d75f93b042c6e06e9802dd4cc100fb7540403f6dc0121b530a0428ee443b2c86010a9a11cbd832a042b6106c801ba20a1a51 0x1b8d632a0432e08601218430a041aaaa7cb84a041f6d0aece61084241002ce6102aed06fb58a42bad0aea82ba972b0aebc6942bf50aec82c7106bfc2bb3065882bb90b3c42ced0b5801fee0b1faa2d952810aec02d37428531a041aa507da400b2b8b1e107ce02c6e4b90aebc2be4141c6c0ad9830b3a82cee4b8b6d953a042c3901307fa42ca6071b83b6d92010a38c28e26c28c1bfa6320aec42b74061b41b2107fb81fed0018300a7a02c770b4c050b3981bf80b2932fb61a810a384297106fec2ba90cb72180429f9b7d832a042bb700286f0b399d2d94e810aef42bb5018c82b360aecc1f6f0aed01ff6b7d963a042d330aee42bb8002bf04fd073e02c760b00b0f450a7dc2c6207c8cc85842c162fcbd963a041f2f0aebc1d82bb432b761a042ab6001f251b107ca12a42b7f282bab0a7a15841cb40abf02ab50aec829002e5c8810fc0a8ac29f80a1f04d428ec0a7d029e912d0a8882c65085ec28f51828620a3cc1c6d0a2d01cae4340028ad060881b7d0a1841aa54fb2ef0affc2873070e43b6992014f70a1dc1e770b3841fbd4a507ee42cb7a65d93b041fbd07e982b2e00dca65042bab0adfc1deb0acd02b380b0843bc1fe00f0005e028f00a4d41c75)) (cond (Nat.blt j 53) 0x1001c77865d94b042a7d008643304293306bb029340a69c021949410087525041c3f0b3a81b480ec071941c6375cb84a041fae071943b71d6010b1ec40ca7648042c740719429acc76d93b041bef06fc81bf3001c670abd431d8ca010b1cc1c630afdc1c610039c3a9dae0ca810a0a82b71077a69fb61a81065070f400b2c828aa39fdc1c2d0b3ac2cb300a8546041c7d0b5bc2d7006afc500986510598029210addc2bf966f0abfc3801bb40651fb07dc93cc2be90aff830afe1d2e54e810760b49c2be70b48c28ff0b384006c902bfe0b4e82d260020b295bed9cc2d390aef42d360ac842d78001f6b07db82a82be50c2bf60b4c2a1b24ec10abfc2bbb07df5dec1974482be3002cff0b4e028af0a2ac2be20b4d82d37070c81b30141c630ba0a50710b0f42bf206c801bae0abe72fb61e810f6070881c330a6c32f619681b5d832a04ba8ac800abe81bfa0b0881bec001d7d1f80b4bc1abccb7d95b04c073e1ef828f50b3e4286d0b3bc1bf90a2e195258ec10098547042cba0a6e428b20b1e81bad0abd81bf60a4d02bb20b5b8196b0b2c030a2be9ed90a81774060fc2ca3075d42bbe073a82bbf0aa9c2cad0af881be60af90007fd81c6da7ed65a041c77 (cond (Nat.blt j 54) 0x10b79c1a6f0076516042c6b0acd42c6c0b0d02c37241b3518584c399b02d6b008542504412d6f80b6802dbb082b8c0b1941bc3902d750b0d42d710a5b42d2f002d2a0a7f04ec2d2e0edb728042d6f0b1ac2d73002de66b90b4a01ce7002b6d6a90b7941f42c68009872506086542c100183b070dc02a19541081c690b0a02cbb0ab8001376b3124102d61066fc2cf50b6c826620670b0f01982ec2d6c0b0b02d680a5902d26001d270b1882f07cc2c3a0aad42c3b0a4b7d932a0400a5881ca80a5982aaf0028aa06fbc28ff07394024c8141dcb942907fb650a410b5ac2c3c202aaa0a6bc1bef1340a9e802590c010aa942aa63740a6bc2a6a33b072841c2b13013807eb81ba80a9c41c7a0a6cc2ca70779c29ac0b09429b40a6d42cba7e814021949c1071b81e20073f830fb071d29b2e1281071d01be8071d800bb5828f9066a83061071cc01670728428f80f80fd0ae9429bb066a429b60600a6b01c720b5b6db60ca81072e01cfa001cb906c9c2915066c42ca1d6612c10a3a02a6a875d94b0429a40098437042da007df42bfc0a5e02b321030acdc3cc2cfa0aa8619364ec10a4dc1bb10a6ac1c6c1c3dc2cf00adfc1cc1d00071e829a0070d4297f0708429aa 0x400b4b8c0a7adc8c1ab00a8c01d7012f074ac1ced07ff8197756e0b6bc2a600a0a01d6f245f81d2e0a3b02a2a21cd820b5cc4c02a2437e001ced0a1e04c4287b0a6c1b0a1f02afc852930b041d680690aea21464c2c10e9b7d952a042d230b690021505410b1f829a60b6e5d2e14a810b1b400b8802bf7741d30074ec29a30b8074f03002ba70b19c2c630b7fc1bfb702ae6074e82a220b7073a2e3650a81b8d952a041ab7074e41d600a6802c690a69c29fa1e5075a42dbb06aac2d36075e81d7900297900dc933041801cff0a4f40364c901b8d932a04d182ba1072842c610b0f82c3d0b7e42c4021d8c410b189ff08e01bf4542abf0b4e960b1942d240a6cc1cf90b1ec2c660b39c2aaa0b1b02ae90b69029be0b68028a1102db606a9818bd0b4b01ca9082d310b50b1902deb0b306ce81ffe001d730b5d8021508010af07ff01b3800186e0690b6d81baf002d600fd0b6b02df30738429f136b521610b042db01370a794292d0a8b81fee0b6cdfe402e148011aa1697740edb528042cfd1720add01a75b7d965a042c6c0eb081c350b6c82d250b0f000b6e02d3c06dddd6e192810a5dc2ae0001c81cb40a18829770a7a02dd94a0100521010429bd0adb829ba)))) (cond (Nat.blt j 60) (cond (Nat.blt j 57) (cond (Nat.blt j 56) 0x42b6a0bf0029ee0b84218042c600abe82db50087427042f0021909410b6a81cff12d0e8001c620b4d82aa20a9b8f802a300b0f400b4c0308283c0b5c82cb30b4d45d42aa12360b4b4ef418e21fb3a5074903d000b5bc2c630b4b07f42d2000780c0af9c2d29102d700b4a02d6e0b4a82d2b001c2b0a6301d6a08eb0182e202cf80b4a8ee82d270b4a42a7e0b5bc2d280129463680c6f890af942db500cb754042d3b0b8a82d6d0a0bc2d6b001c66070ee619042413b80b5d42daa0a9e8025951c10b8bc2d2d1f60b5a82e270b5a000a7802c33075b42da800e9418270b3c42d2337b37a0020b4a81c360a9d8ed001b6a76d93b042bbc0b59c1bb70fe06ee429a50b8ac2b2b0acdc00aca42a2e0abe42a2f0a0ac50c0250c081182a630029f10a8e42ae8b76d94b041e7e068a81d3a0a8dc2dee0a8b400a0ac30a7bc2a2e0ab981d39079f400a7ddcbc2a3c06fec282a3aa0c2b240829ee0a8b42ae5074e01e7c002a640abe42a3d0acb00074e028f60a8d05075b4eaadf650a810b59c7aa1924c2c10aec885d902810f30029b0074f42d780acac2c230b1e4dd81c290b3882d3f36c101ce4075b552e18a81b5d962a042cf2001e7b07c8a18a4c2c10779905d88281 0x10b2f82ca407f982bbd0a4b02cf50a7e400679c29f60b3b820b3d02bbc182de2076bc1db00a79829ea0029f70b2ad952e4ac1002d790b2c42cfd0b8b829e70a78da9429f5076b02cb30b2d321b64ec10b2d42cb6001da50aedc2ba60b6f42cf2076ac2cf40a5e81fed073d800b2fc2d2d07fbc3069b01a6f0acbc1a680b6a02ce90b3802cea0b8902af20b8a178c29a30ac9c2cf0179db8f53b05cbc2d750ae902db90b6ec2cf00b3c82cf10b3f868c29be0a7e0296a00b07b842d3c071f03b660e010b4db2fb65e810b3942da30b2f02e780b3981a6d1b70acfc2dba1b90a8cc20a8f01d7c1ec07a902b310afe82b2a0b6b029220ada41db50a6e82a3a076d029fb077d55ec00a7d01f48e03b64c2011f30a6e41d7f0b8a01d31102b670e500d95350403655141079b42daf0b9980075e82b610ac95f072a41c6343aeafdb7a069bb6528146e001a82dea0b5e02e6a42e0a8c42d7b22223eb9c875a04192c4f70b3e41ba90afdc2c600b3a5d0a7b06ccd0a4f41ca2075e0eb02df2e3652c12420acfc7a42b2f5c2dc2a653f11ee0a18028640bb0b2ec0075d020a18090a0ec00a1882d780b2e42d790b6fc61e8502bef082d7a481bea13206fb01d2a0b8f81c6f) (cond (Nat.blt j 58) 0x100fa81e2043d2e03f34ec0aef99064c2c1102cad0aded9524c2c1217540a0400b8e82d693e80b78800a9881e3c0854218042cb40b6a82b760ade02c2e0ade82df10b780ed81dac077f8a8a16d886810b2b82a144201b74d32b0545d08281001d260a7a82ae40aecc00a8d41d25082ba90ade42b7b078e829320a70028a4070b02a660a2a81e390b6984d828a81a97a10a5f02ae20b08ae5364ec10aec02a210a79c19a80a7e41dbf0fc068f3a4c842411e707ba403a58d41302e3c87b532a041a7f1a6066e0a0b8d030829bf0a8bc29fb070882e300b7cc29fd002de60ba8c2b6a0b5fc2db50afb02db60b69c2a780b6a400b6ac2de80b38d0a82e60078b82ca70ada42b6a0b6882c230b6982da70b6a321ba4ec10a9da1fb6da810b69c3fa1d6010a4e003fb210100a752604722972cca810a4f800b5d02d6f0ba902c740a4b84002e660b8d42cb70b4c02af80b2e5cac2ce70b8ec2d2c0a3902ce90b8e81e7c0b2f420b68c2de0302dbf0b3857cc2ce0001db00b7982bb10b7a029a30a6a800b8bc2e67069cc5e81d610ab802a2b241daf0aec046f26ad6770a4c02d7f0b6ac29310b2b82933ecbf93b07fb2e42412680a4e000b2e018a9dc8f96b042932081e77 (cond (Nat.blt j 59) 0x1ba85439042a3406ba41deb0b8c1db6164c86813a90610b8b818c1cf80030b9d42e230bbd42da4521730b056881af90b7f01ae62fc76a079f87cdad42ce6002ce3074f97f01ea0849321a041cbf077f01e740b2c02df80608589ce881ae4653932b041a6a0053212042e790baa42aa00b8a0282c38f0000c841413fb2e506db42b3d1bf0790b5b42baa7230b0d42c770b3c02ef10baf0196f0b3c42b2574d80cf82ab87f05fc0a4c81cbc0b8801e760e3701eb3402dbea54b32b06152ccac10adf41df9315b82cbc875b32b041d36079b420a9d5bf82b2a1f90b9e58e000a9cc1b225f31f80abe41e39637069802e7806af028f16e56e80698c60b3d025a40b5b82cf2076dc28660a9e81e33001e220c2e2f077b82e330a7a61ee482812f2078b400b9f029790b3d02df1078e4ad42a77a8cb64a041e2f0b3b8286201ad0ad42cf11a80b7f42ced5a984b652a041e2a652930b042866417520a041ffe002def0bb842d7056f7542109042cb216a06ac81fbe0b3a02aa80789969000b9982e700b9b41ab10aa802aa76ba6bb0aea01a350aed820a9a01e62202cbb0adf42b7e0b0d42db23bd0b9d01e250a5c41d3007cb82dbe0b19c2dbd2b72ad1c2dbc2af 0x10aed020a3e42e690a2cc292606a8c28700a2c01f620a2a400a1eda9028ad0a1f8286f07d801f6100014841410828796a20a2ad9f81e780028f50b99428af0a1ac29230a2802925001a320a2802bea0b9e829b50ec0b0e02c370a2f81f670a1d82ef274b630a0428be0b6fc28bc0a0cb2db54ac10a09c006ca4293e0a6d829b50a2f82d21f965329042a760a490300e941ee263e003987654920b0418e696541090428bf0a1b828e30a0d828e00acd41f64ca7d95b042d2408283707ba028b7001f65a8ed95a0428370a3a028f60a0e4283a002d2f0b6c82ca60a3a2a3f65a810b8dc2d200a6f02d3700b6542041a240b7e4507fd505d4c2810a6d828670a2e428610c287c009210304286a069b828e30a0d42834001f630a2d828b40a3c819a500018c81c120018841410a18828a90a0f028a72b10a2f019a20a2c400a488025cc0c131ae01d770a9f82aa60a9fc1d7c0093207042b6b0b8ec2863007640205d2e4c281417630a0592e4c2810b694283b1e70a1c212e4c6810a188286b00931050428e707c8028620a1a02aad0cb63080428620b39c20b3b029a60a29c1978002efb0b6a951d8c281070c800a9f0da450ba802cf5062079f02ea80bbb696e5d281))) (cond (Nat.blt j 63) (cond (Nat.blt j 61) 0x44d867000b591d6e18a810b58428e0078f01f3f0a4b029d0420174b921a049e430a5902933a5ed93a0429315c00a3f028efa5cb63a0400ab8c2e770ab9c2d7a001de60b4802e7606af028ec0a3e41f400bddc2ea836b0b4942d6e07ef02ba50b4ec1cfd5710b8e82d3900863250432dd0601078c820a4f0292b0a2d81f770760a4e01f3802ddb64ac10a1c41df907cd81fb20a1f02938002df10b0b9e9c2cb90b3ec2f750bd8002e610810aea01b40258c1c1342e7e0bdc02dff0b98c2e795fe06dd42f2506d882b387240778c2aa20abc829320aaf81b240b4b82d350760b5881ca80b59c1fb50adf82aba0a4f42d640a4cc607df41f7c0a3f41f2707f8428740a1dc80a1b81fae0a1d41fb26eaf962109041faeca5d93b05cecc868100b6327041fb50b4fc2d380190a4d01fb7547310a0400ade24f4c868100d9327041fb467307e801fa10a3f4286b0a1b828fc07e943fa95201a5e873a0400b4d02aa107b9c20ab9ced02b7366d01bdc1db60aaf41f710aaf829ed06bdc2d210aeac2e7b0b6902d6a07dc82d6b0b4ac18f50075412042ef70b4a0e30297f0bab42ef20b4b42ef90b2e82d35242d2e08282b0a4bc00076302041842ba70a1f04849521a042871 (cond (Nat.blt j 62) 0x42ea90afdde9c29ab002d76079d01e760bbe42e3206af1a0bbd42b25067c81e7a07899218207ee029280a0896001cc1a9eac1d6d841920b041ae600edb720429ac00eb87004283106adc297e77b77c002926a53d92b06e1b64ac11c1b41fb406400a741404029d0401075941d32077f81970782a0c8601418320a0402a14d810b6982fa101d20c86813d906c065add32e0e810b0a81e6c0b6b03b71d2010c4002af70aebc19eb0aec00078e02b760aee41e6d0a67310b5f01d2a0b8c41fb4001df9079af1d764ac1079a41df6079e81e290a2a000a5e829690a0801aa60a2942af30b8c1da81e350b8bc1ead0a5b41e3607ecc2d3b07ec419a1c7ea85a041e680adc800720ab0afc14b832dcc2010ab202d3e078f82dfa0cb841805bd50618c281748630a05006bf1d218868107df01eb2a86c92b0772484241002efb0b5b41e7c0aeb02a340a0c5ab82fa937d0b6801fee074bc296e5a354293f0aa07eac1f6c0a5b000853218042d6f07f942e01d67073e02baa442eb40ab901de5076e0196d078f01975074dc1cfa06a9c2e290b5b02e283c20b4d42d6b2480b5a41e6407d9ca07ddca8d002972e0e810b8ed520c8681854920b06e0f64ac1fdb8329042968 0x1770dcbf98b04293f0a6c46fc19627a8853920b040214c9410a08c29b80b08c2bbb7b00ca6538043a994e010c1f710bdb82f270b7bc2df70b6842e3a0b7f319764ac10a3f400a7b829bd060e4006fe02a2d06dfc547610187c07ecc1b6c0ace02873062edcc9ccc1e2e0b8883070ac2b630a7a02f370bafc2ee90bb982c340bb942daf077b429bc0b76418042de50a0f81e3407fa01fa30038247b4001df17b707e901df0063c42beb079e84d02db10aecc2ea31fd07bc038230bdd53cc00ae94364c86011b3075a4282f0accc2aa006ed43b69d2010eda548042dfb282dbd0b6321805c907b0fd002d94c4106bd41d6e0b7f81e2906ca13b42b6b7be0bcb8fc41a7f5e20cb5418041fbf3660b7cc03fb614133007de42c28987320907fa0c824106fd02dcc8601cb7e83b04007894297d0b6d82d7f06f07ed419829f33c2f6800b8654042db907ba16ec2fb30b8651805dbc1fc29350acf81eb10a68401948441a53b92b042bf500a75360428792618f64ac10a59050bfc01e2e07a942efd6f5078d01d630a0b43b6dce010b6d02fb9cad865a04282f0b785ced886810b6e4296e019f029ae0b78c29b107a0cb73180428740bedc294c42010029b00a0d82eac)) (cond (Nat.blt j 64) 0x4283a7ee0a0ec2fb90a0f428a30a1b028720a1ac00bae84062f8282f0bffc28a20b8b8283b0a0e02d700baa40066cf66194a410ba9c2e6d0a1d429a30bea8292a0a9bc29780a4e029ea0a4f4293a0a480293b0a8c0293c0020bff0193e0a5dc30a7a42eae0a5e828ff0aefc28720a1a02a2f0b9b0287412616a0a6bc29fa0b2b029b70a5b02e330a688287b0a6ccb0a4dc293b0a4f000b8a828370b5b02ea50a18c28350a0d01ff90a0e0287e07781fa5b0029750a79c29780a3f42a2d963ed2b04b061df6e1d0a410e0c429210a1b82ea20b9a02870007630004297d0b5a02ca700731000429237380b8976e1cc6410a8710804292f0a6a8287e87b921a042933a7c653a07fa484241c65e92b0400ba881b2c0a0a429a50a6a8282c7bd064c4f0b7f81db40b5800072d82ca67610e60ba8292e1ce810bbb429af442a730be842fe46e4065942fe60a0b419670bb8d51d94e810b5ec2fe60bd8c2df306aa01e221210aee02863582ea71c2e7f7a00a0d028261e7063fc192e0b8c89d82dfb0a0a01ba406e8cab828257b80a1bc20af95ee863c00b0b029b20b0b69f614a81db8f95b07b63e56c10bab01ef80a0bc07b507de070bdd400b3a02dbd0b7cfe618ca41 (cond (Nat.blt j 65) 0x10b0881efb0bf802e660b9ac2a760a1a40079d58e4c8681079cc6c4018c84010b98c18660cb8518047bc28f3a76ed3b042e75516320a042df80abd42aee0038a15f1341c730aaa01bfa3018bd082fbc0a2bc2fe20e19418f70abb14c42fa701ccc2ef2281ea2874962b04383e063d4296b0afe42ee80b3bc1b730a5c42efc201eae0b9881c3618307cd01fa50a3cc19780a5cc1eb50b9a050848829b8102b2757900286e0f30f50f4003861077b81c7b0b994007ab428b90a0f1e8400a3c829a90c297a0a994007d8828aa0b9ec28ad07e8028f10b09429790b6881f6d0a990296e0759721bb4ac10b98800b8d95a01f620a2a800bebc2ee10b99c1c76071d55c82e3f0b09c2b210b0e818ed1a607e8429b31b60019eb067882e3e0bb801c740b99800aac82fe00e08c19a40e09419a5066982dbb0b8cc2aa70748c2e38079880258c941dc9632904293e070a82a610a4fca0abb82c237250a5882aacdb5210904296c575009532705ece19254ac100b5325042d6f0a7cc286e0cb8638041924a84b53b042fa50bab82e740a1f02eb700874260420bec1ec82a690a0c0006384293e066b028bd0bcadec429670a4b800a5f429b01030a191d2994e81063fc2868 0x10ba9692e5ce810b1b02b42bf70b2b829657234ae533682d7c00cba8605ab02f616e66200ad302aff0e0b419f10e1c819f30b8a02ea006cd42af407abc1bc1c029ad064e029ae078f428f00bcd03068b828e1060b428b30b7a9af02fa50a7dc2afb7a3062c028e50b1c82ea60a3902a281390a8c299724ac10babc2e4192400021d91c10bb994f402e190010dae02fa10a9cc3f2d92010bdf42eab0a88c2ffd0bdf029aa0b1b42db90b9902af60a6dc2dbd5a80a6e40779d985309076618ca410a5dc18350b9f819ff067f01a220bde818a70a88029b20b1aa92d886810abc829b307be01a429b5a4c953a04013661d8a416fc0688b661cca410b9cc2fed0b5ac2e7807a881882a3c0a6f8192b0a684287864293c0a6cc2cb80e2d5eb000b6f02f770bdd02f73282e7707a841842a3b064a829a00a3882be660293b0bc981b330b2dc2fbcdcb852904182e1b721d0a410bdac2bef06a8040a1bc2e76dcb8629044994e1886811335400b19c19fd0b0e82eb0002fe60b8d7721d4a41dc873290438ac0ba8029b50a1bc05374a600a072bc2be707ad01d82af50bce42fb30beec1c7c0a96518042d655e7081e760b99dbbc2f710a8f830bea00070f018fe0a5d02bba))))) (cond (Nat.blt j 77) (cond (Nat.blt j 71) (cond (Nat.blt j 68) (cond (Nat.blt j 67) 0x10aef038260e2d82ef60ae9c2bbd0bcb82f39001ba973f07ee41ee5002fa70bab42fac0bf942eafcb7d93b042fa84e107b8c01c1ebc0063213041ef0071c0387b078f42fe5212f839230bec82fbcd87f96b065d5086410e2902f7d0bf8153218e8107af81eab07ee7b3f61681008079fc01d9098108382b10382c002c39081a2a07af800e288386e0b298386d013b81b7c0becc2d2807eb02fb90ba8f72dd0e414b94a00b74208041e28077c01df306ba000e2e02dad0bde02e7e76c73476f0bdf42fb60ba802f7a47e07ab41def4ed077c41ae7077c8000da960042c2900d9861059d82fb4142aed0b2fdcd02fb77637c2dbc068ac2deb0b995aac20b6a838eb103001a3f6260e3ac1ce10b7dc19f90038b30b6a1cdddcc1dec0e3c81cbb001eac07ac81ea54fd078fc1ea30719038f17e2002db7073dc2eb1a5b963a0419ef07bd40290c88107a8038af0aef82f2e0b6900294c98107a8438e60e3901ded0e2b42ffd202fb073c00d98730419f30729c2067f438f1072f019f2067c000bbbddd1cf038b00e3ac1cb40e2e8386ecbed85a0766150e410729b2fa61681071fe61fb5ac101c9438e50e2a81a66007dc2e7e0043214042e7e63b0b9fc2ea00ba841ff1 0x1079b41e64079bd2f4e9080e3ac1a82cef0b2851cc38e4079a59c94882bba0e4cd5a038b5079d01e3eb7d964a06d765928137852b761a054ae186810bba61864c2c107b8d09d84281001e2d073842fe00bf842ee60aed438fd0e3f81ee1460b7d954a0428aa001ef607bf01eef07aa41eed0658c1af44c60a4d42fbc0bef420a3a01dea07ca41e3f076f400b2f56070c92901d350bf8060b59fe60c8641832951b04382317fb6546410e4dc1a6c1c18b2010e4f07ce028a412a079a01c75069ac2964481fe8070b928018b1074c692e0ca8127b2fe62c110393452806ed82fff0bcafb60c8641b76d83b0400e0f82c6e0698c1f6f0e2fc2bb0102cbc0b1fc38a30b1ec38f707f981af707b85518c8281079a41ea3832910b042a230abac1ae706b9800bcbc28620bce02be00aef42efc0e0b000b4edbc819ae063f9ba02c7b0b3e40261d5c10bcb42be00e0a81a3e0bbe838ba0aeac2be10bcc82f3d0019730bfb8297806781e9c1aaa0bfcc1f330bfac807b981eec0642108041ebe079e01ebc0f50bbb81c6107b8a92dcca8106b88442cf987429041f2a0fc078e819380a4d820b1947d042ba070802fae068f5bb419a9063e42eae0b1d82cf4068e82f29) (cond (Nat.blt j 69) 0x10e0bc0071b6dd7646c10e0b41aae00393307ce8eed58a1f65968107f84386500cb544042f2b43406c9c406c96d3618e81b4d963a042833073b4042b761a050ae186810adfbfb618641074fed7618e810e19400adcc38ad0add8021d8dc1072c1f502cfc0b2aca0e2982cb607f07cec50e4e82ffa0e4e42ffb081cfd07cbc1e713b052007edc2f22002f790bfec39770bff028620bc841ab10086513042b6d0e2ac2fff07ed418772e146410e3bc1f260e0801bf20a0c43924067e41aa80acc82efa070f429b7001ef64780a38c1aaa0e4c8396d06e881b6406e8c1e7e1fd102efe07be41efb0bbeced41aa70e48c2c240c2ff90bdfc2830071b41e6872b631a0438ed002cfe073dc38e50e3b03939079981abd002ff54f9542630b042db200387e0e5c1590387f075d42f6707bd83725079a81e70081ef10a0881ef452b0bbe41b0393f5304f707bf81e683a6079ac60e4f000e4c02c5eb03001cf20e0e41e6601c881e67079b450bbd81a53d01e65563079a1f894a03939fed863904393b52b731a06d76192813a0001d640bfc42d760e1f509d8c2810e38618e442c106db82b23070b800a3cc2d75077d41f340a5c82832077a01e6aa7b862a0696e18a81 (cond (Nat.blt j 70) 0x10e4a41cbf002df300db7650438ba082ea20b6c42dee7e1079dc1ee5079bc1d2a002ebb070cced81e6e0b7b4fec1e390b8b53cc00bdb103fe00296f0b7c41e7107ec028ec062b419ff079901ee507b981f81eeb07bb54ed08870cb7518042dd442010b75328042f680053100042df93f957e431930b0428ea07af00079b8fcc2de507b841e310b89800e4eddfd6bc1c7e7a10bec82d250c2968079a81fa90a79c2c31078f41ebf07807aedba439320a3a02df307ae80250c4c1002d3c181db407cf42de607cfc38ae0c2e710bac26190c6410b69039397b407ae00070b81c2fa5b432a0618e506c107ad4392c002f3d0b057453ba5b732a0428e00b7ac1eb30b6f01eb20b6eded42db1002e630a2fc2a1977107da82d66063e0392a0bdda96e18e81a7b863a042eb40e1f41fb60e307d8839a87f80e407d91d2e18e8107abc38311039360b50e5f801950801078d42ceb56c5690a78fe594864107ac81d680ac0e4c01e3c0a1981cb40e407ce0386d0af0030e2e839ac060e82b01d750e19c2bad0063101041d6e1e20e1d438770adac1ee00ad9c00b39c70e0b4382e0bccc02194d4107f9c1f2d0af9839690e6ac2c6d0a7a840ad941ebe865910b051e0c9d94281 0x5fa696e50a8107c9c1f2801fd8293107da81f2707f94182b0720c38e607ba0182a060b000b8d15f8b5fa57f302ef30b79c1ffc0baf8e7f36670a4c01f6907f90182aeafd97a0438e475b842a041827060ac182a0029300bb802df20a0902de40beb02fab0bb882e310e4883a9d4201073817da1d64c2c10a4ac2de907efc1f7c073dc1abd002da35e70b1fc2cf40a0e4b46d5a30bafc38f70c1eb200b7650042e2d7e40bea16956fd680292c002ff500dcb73057c403b2dd0107dd83b1d96011ef0c2928474441ffc06adc2f734a30e3d838fa072e4382c0758319364ec107be93002ef00a0d42eb1c76d94b04eb9f94b7fb01d0e4901f711eb582d7a5610b1d83b699601501df1450d82fed56f0bb8c2db70b7fc2eb53af0b8432804a0bbb028310bab428bd7e20b7d838ea07da01eed0a0b729b652c10e3bc3074e41ef307aee610c42417ea001ef507bc9585d6d0ca81a5c742a043881c750aeb01c76071de9bb6d281071e5fc839e7eafdc7a071d364ec10028f95699364ec107fb01ef806a9c39290e5905074c15f94e81eeb0b6dc2f439300e3a42ba70e38838ea832d91b042f620bfef19360ec10e39297190a81001ca50a3a038e507bc02db3074))) (cond (Nat.blt j 74) (cond (Nat.blt j 72) 0x17ed0a1f42f287b90bbc82f350608c2f2900a6541042c391370baf03928060b039ee078c850b5d1f881e3d0e48020e78038ef0e5c42f290b8842e780b9e43935072c41caf0e6dc1baf0a9b00063842061d41cb80a5a41fa2076902e20069bc193407cfc2f280a0d42ef7061d81db50e2a029270e2f029651c2f670a1dc28b04b0201cf4001f61119fc382e0bbf02f2b060c32e7b52c17ea060c01d67060b8007aec2aa9062e080c1f3f082efa0b7f41eb10bca42ea5074ec2ea60afd800e2903a610bca02dfc060a82efa0bbcc292a07c882e3c0a4b82dec001870072cc296407df41d7f0b7ec1a6a07fe0192f07ce82f230bbc81871076c038a3074b829220acb01fac0e2dc28abc84ed3b0697210a810b1941ced002fe000cb874042ef20039b50e5981cae0bbf82df6002eed1737fe0e2cc4fc1eb30ba8c2bad0bf8838b40a307bcc396e0e6e02550ca010e8a8293b0babc392353adcb9549043a26a5b984a0439a20bb9c39bf07fb002ea14410b95328059d41fb007fac2c2b0bb99fb839626438f20a9f028370bcdc38ef40d0bc98286b5b0f9876490488890bedc3add9601468064fe9add968100eba76042e747f00b7b16c4032d914166b11f93f6508641 (cond (Nat.blt j 73) 0x10a3b82dfd0e5c039f20e9c83823863b91b0439760e5e41c7107dbc397b00406fa01a7407df41fa90a3a81ae60e6da97218a81fc864390400a3a42c7e0e5ac28340bff82c2b0e5d40060d18ca4c6c10a18429ab06f8c28320b0a41a300e5ce9fa192810e9ac2ded0e8d020e9a8297b0e58c1fa80a0b82bff07ea438f90bcd42b650a39002fa0b0d01d3bdb63219042e7f0e7d01d640ad8c5c42b650a094383d0a08c00b691fc839300c1e770e0c41b700e59028220b58038b00e99028240e9a43a67063e439240e6803a370e9cc39250abc0032e1501078e03a3e002c670b4e42e2f1c1f6e0638819c60a0a418230e9881867079ac1eb5942d31b042ce60c2d7f0b8881f7a0e6a82ca30ad901e39c64ed3b0428bd0a5001bba0699d0a4c42810b28000e4d01f61062bc28bc0e4c41abf06994283756807bac1fa107b98193b0b1fc027677607e881b7f0bee440c282307ff03933076ec1f606a30a2ec1ee5067883a36069901df6854b92b042c7d07dfc1939003e41ead0e7a43a3a0e2a42fbc07d803a270e8d1a848a439bd071b42cee00187306288183e0b8843a260e7981bb10b6fc392d06ed21d24c6c1071e549d04281074a000b7dc2cb806ec400bce02e3d 0x10bc801da40768c60b7b428fb0bdbc3aa70a1ac28311029ba07fcc1df507f88286e066941fb00ae881e260e4b41e030a4840329d4010a084297407fc42aa80aaf41ff507fd000b2ec1dc1d63001f7400a7522041d6a0a49c383407ff82ead0a2b42cb6075c839a90b0e01b2e0039e5281abe064b03a321b10c39fe0a28440779438f907eb82abd0a4a050e0cc29290b89c2dbd071e81fb00a0842ab90a4c01de60a4d41c7b0e3982b7d001abf069902ff10bda01db60e790906af4192b0e8c401d509010e9a8287f865b94b041de207eac2072942e2a0b6e82e220e8ac1d740778c2abd075d41c780b1881d7e0e2d4006a802e6f06fd99524c6c107eac29ff0ea6528041f2d0bbbcfa4292f0b8e02c3f0e7ac38b2076902fe50e2d9ca1906810e3f01dbd07eb69f194a8100283d179066ac00bee039ba0e88439af0ea8418650b9a039300e5d039aa0fa87580439b100765020401d9448107584192c07a8c2971079c0f07bf42eed06b982aeb06ccc19aa0680bf942c38063e82fa6659210a04fd83a6b078ac2aee07bfc90e5f420a0e039687ec0a3c01faf0028320e7fc21c4069d41beb069fc1fac0e4d4287d0afd438240e5f4397b001f7b0b295ea41fa0681bea)) (cond (Nat.blt j 75) 0x439e10e7891b81b670e7981cbc001ff90b1c01b660738d8cae46c10c2f700eaec29750ea901ff90e59439690be942b29076d829340e482132d8e811000e1a438390e78039bc0b5cc39bd0e6fbb23e5ac10b1cc3b210a010e78321364ec1002ea807ae802618cc107ac8387d72252b0097643043ab126e0a384286d0e9f02aea0e4943ab40a1bc3a7b0e0c0396f0e0b03abe083a3b0e7a43abb0e5a8196907b801b000e2a81b2006efc1be301ca41e429e664193b0e79891e50b7b47986060ec5063a439f30087545041ea007bf5bf82f75062c41eff07afc2e7907f9428b90bdd82f770b58039210eaf8206cb81c270a7881fe30a6e41fe10028320e7d420a4c428350a7942e6c0a0cc1bb00befc38f20029310a6dc1baf07efc29b8076c839f30a79000a1c028760a1a439a50a48028230a19c1e280e1d81ebc06698007aa82cf50b3d81ea607aec2de007a902ce60b3c439ff0e9881be30e9902fb30b2a81bb106fdc2aa006fb01a2d06f983a6b063901a26078a81b390a1d6593b4ec1067f42821067f81b690aaa038f40e3f42b290ac9ae1fa5ac10acc02b2b001f3006be42afe06d982d7c081ea30e8fc393e0bec03a6207ad9006b9000b9c470e3e438fa (cond (Nat.blt j 76) 0x1143a6a0e3a83b29ce010e18c2b310e9903a62070fc39a70a98655364ec1501ba5c86d95b042cad0e4fc1ba30e4f97a55001aed0e0a0397b077cd3078d4392a06e882f755e8f953219053002cf50b3d039f30e1bc38a60e28c606bac28700e09829a806dbc393f0e4d83a3c0ca632804287ea86d93b041bef073ac382b070dc39780bdc43aa50e5e52b839773f2bb6568106df698ee46c10a1c17881e7e30e0e8e400e8fc60b5c8193606ed43a360086422043ab90b2c838380e4941df7077e439700b6a82e69401df00c1ae906eec3fc39290e7c82c72542b90b043aa00e6e490b1d80241a2e073d82f6ba8cb54a0529c1beb001be7070bc2f694a60ed95480480e5ac392e0eaa40372a1c10e0cb2a3656c10b8e039f10e9d2dbb64e81479078e3e55086417ae0e4b41af20e4b3fb2e4641db6f95b041b6f5b50040a2881b240e9e81b6706dbc2f7c0b1e01b6e532b91b041b6ca7cb53a041be0003a700e9b039760a2fc2e6e0abf81db300865310400eb9c18ab0bab839760e6e839f00e7e01d691e70a6e82fefa8ed94a042ca00a4e4382d0e9a42e7b0e6f43abf0e88c38e80eba41daf0a1a03abd0a7b830e6ec39e60e1b8383e00b86310439e40e7801dbd 0x42fac078c039a70a2f41e2f0a38020a4f43a7a0e9f838e40a7982f28074ac39aa63f070d41eb50e6d03a330e5dc3a7d079c02ffb1630e9d81bff2620a49028fe06e32b0e7c800a3dc28bd070b83938070ac1c760a7a439a90beb15a82f27083ac3a300e8ec386a0e38c39b7074a839b80e6c839b60e6cc3aa10e1ec00c393b0e59038e200b6535041d280e9e839b04ec0e6c41c200708c39b40e6f43a7f0e1e400e794292e0a3b802d9514100cb654043b25142e730bfd43b2d0e8cc3a310828a80e0f829fe0e5b81e68003a2c0a69b29f652c10ecb028ba74cb63a0429a80a2e000e9b03aa50b991532d8e810a2fc2ead0a29828bc0e5b028be001b650a68c38770bfb81aea0bb943a6a070802e620bac93063bc28e8632951b041c6a0c3ab61a20ea883ab2658542a0439bb0a4902b600b3881e600e9d01cba0028e30e4b81b650e2d43abb282a330ae8438a50e4804202dbf0e3ec3fa9ce010ace83a6d00a8732041c670a9a4a060001b2d0e6c03968101d210b2d8283f0095103042a670b6942b370ba8d7dc38f70e4c02c720b3bff6d94641001ba90a0f41ba80eba03ab00e4cc60bedc0077e5906ea0190397d0e3c82c7d0ea43280400e5f01b754c1beb)))) (cond (Nat.blt j 83) (cond (Nat.blt j 80) (cond (Nat.blt j 78) 0x7f6e10e41002aa30a3c59b9b0a4c429370a4a83a660a3901ee20a4a050a3a0387e0a8802a3e07b9039b70e9a438fe07b842b750a78439bf5280759028e70c2b740e7c428ee0e5ec2df50ec901ca80780cb853804d9000adb71fb656810ada828e307fd000e4e060e8c82c660b8901e650e580393e0e3e8fe84883b2200dcb67069318ca810b8971bb64e810fec6580403c1ba20aef829e00e2d02ee70bc881fef0ecec3974067882eef0b49cd0e3d438e50e4ec39600b4ccc074ec300cb866041e640e7a01d250e3cc1eb90b3942cff0e9b400e4dc1d230bb9ff6d886414f16320e7b82de80ebe080b5803a6a101aa207d1a18ae46c107f4fb06dda1b2d4e81070f8006da839a50b2b83a610b3854cae42c164b953a043b2d4e010660b38c00a3ec284392c074e82caa001f670b49029f10e4e42ba800192e0ebc439620adc82b730e8d8fa41fe20a7c02b760ec9c3c43b280a88c3b610b48c39380bdbc2ba7078d0397e85cb63a0429a80039a80e9c039a9078cc29aa0acf81e320a5f53c43064b03aef0e5802b713e707f801d230bba829ee0ec942a320bec028ef5f40a6d03bc29a175cb63a0400e3941c36074ac39ab0709c2eb90b7b02b2e001d8d0e69439a6 (cond (Nat.blt j 79) 0x41ef3001c7b0b1b50a1946810b6f000ebc43aed0bdec3af40028fc74cb92a0440e3d0036e14c11039f60e89c1af706d882bab0aeabf6548241071d42b439a837b6240a9c800e7cc3b3f0bc9039eb0038f03780e7cc2ac2ba8003c02f2b53976f0a7841f344f972b0ec0a09c2ff706fc02bf5070f403b659011710688c3a6f0a6bc1fa23c2922382dea0e7b41f79071a439e10b7903b350ecdc2b7e0cb6538041cb80e4b83b3d0adfd20e7f850e2b82a3007aec39e70eb901ebd0e4ac40e887f6e486410829660a3cc1ef00ae9039ee0a7374002925071dc1d732470aec81ce00ab881c27003a200ae8439ff0a8d01c6c0a3c42964071a8293f071d81c2e0718839a0071842dff003ae80e5a02b770e6f428038e20adf02ae00a3c02cbf0a58c60bcd8cd43aa20eafc1d028b71440ec86380439be0e9801c6b070fff65442410b7f00071941c29070f82dfb0030aee41cba070802819982c805260c2aa10bcc839bb0aaf439ba071c3f6e54641072e01f81bff0b00aedd9901bfe002a290e5e19f8293707d0eaf41c3e36a0bd9c2963001f281400e1c02f750a6d438600e1b438620e0c54b429f20e9e4296f0e7882a610bde82a270a3ac2a6c0a6c59610ca815e9 0x10f4075ec07b1082ae8075e800b6843aed0eed02079f429220abd429f3077882eff0bdbc39e31028e70768400b6a02d78876d91b042d7a0a4843b760e2b61d6d8ec10ef843bea0bdb01fb30edb400ef842b270e1d870e9801ee17ac075d43ae906a8c2d7d0a3f83be20eec02da50b5d402e10c41843b91b0402e14cc1cb6d91b041e6a07bc01de8542b61b043b670bd983afe0e28c38a20eb8c3b64079b83b65079ac28e4079a800bebc1c650bcb43ae10ebb42d6f0eb883a67079cc38a256a0aae000eddd90e8f43b2c0e88c3ab50bb882ae80e7e82b200e2b029300e8fc3a250e6c82aaa0e70e1b429a31020edc1aec1ef4003b720a1882977a7b653a043001c2345d940072c4aa01cf9a86d95b041cf90e8b82fc1c600b4cc2d790b5a4036d94c1181dbb241efd2aa1364ec128007ec02dfb0b7f43a200ae8c1fac0babc39f40b7dc3b680eda82bb1541f660e0d81cec0edc41efe0e1ac1983a320b3f42935071f193ab0b8d4d0e1c4297b0a3f038650afa02af8302976072b439b72a4071881cf60bc070f5d0b5d83a3500db913054cb646c1642d91b043a340ed070e439ed67f00db65106d97646c1ed6f95b0723b592810c84328042f2d083bb50ed9c1db1)) (cond (Nat.blt j 81) 0x420a29880e7d41ea7003bb40eac430ef942f7e0eeb43a300eff02b6200954370438b3072982daf072941e2253e0e9e83bfc40007db829a30ef881ab50b1e03a290efec397a0b7a03bbc0e7b439f50e7c038b24aa06e0b6f81ca50a8a02df80e7b82d760018e20efd83bf70e991ba42c770efe83be2069d83ab50ef840258c5c1009651104ba41d3a0eee420eebc39ea0e5dc38af06b0e7c82dbb072882a250b7d439eb0b5cc00a1fc9f039ef0edf83b2c0e7c42ca6753b92b054c9d86c10e7cc2dfd0798c1fbf0e7c82a22003ba96f40b9e4d06ad43a7f0b6bc1bb40efd03be20b7843aaf0818bc0efbc3a3e079bc39716e30e7803bbc069c09e42eb50edf82d6f0e7b100e7b82930076bc2a210e7c401819e70b0b03aef0e29c3be00efc82ea40bdd01e7c0eeec21aa1384a20b6982b220a4bc0082d720eac83a360b3b42a6a30006ab5e9c032a11c100ca8500490136bd0bf143bb60bdbc3bed0accc30ebd4292a0b6841df408d0e5b43af0003a6c0e8bc48c3a3113713601ed81eeb87cb64a043a690e8b03a2d57b0e8bc3a30001f3d0a5c83b250b19c1a660e5a439e40ebb0407ba4686d8f646c10ebb42f6c0ebc02dac0ef9c3bb62aa0bdc82e7a4f6002ae9 (cond (Nat.blt j 82) 0x10ee91607ce81f6c07cf007290beadfcc3b3f0648802dd9001143c210e3dc1e2f0bee839e50adf82f41cfc0edf439a00eda83ab80e9b43a700bbc840fc1620738fb1be56c10b7ac1d2217526664cb53a043a6f0b6f400b6dc1b750e9b81c2e26407480007ea01fa70a5c83a2a0e98c1e330bbb82da516f0e9e81c3f0029fc06bf829ef07e9c1fa61429ed0e8843a620e89839b3203a2e0e89c1df30f27230ece43b650e8a42d780bbb43e42e310b8c83d439ac06dcd6f438b00f613d0b7ebb2fe56c1001e03b7fcafdb8a04b4829f30a7e41afb0a7b03b281f207e901fa30084324042eff0a7a43a3e0ebac2dfd0e8952fc6143be50e5f440e88c1def0b6ac1deeb62d51b042e2c0b7c81cb96fc32000ed955041b3d06db8007cb038e40e8f4bf8498072c0bac41943ab70b79c30a5ac00e8942d261610e9bc2dab0e6e40077843a27082ded077a03001de3077903a20001dec0f0bc2df1077a83a26077ac0068f019ed0a8bc1a6b073a83b6b0ec882e250efbc4cc397f0bea060bfe83b70a8b642a041f2507cdc1f270c1c438bd00ba651041ca7076e000ead0bd42d62643951b041f6503abf6da810ecc83a3500d0e28ee94c86410eca538045073e0bbc1d60 0x10efe83a6a002ba60a7d0382e0bd901b17a81cc015d802fe200edb640419380b49020bbd82ef50aa802a43afb0e3841c300bf9438e00eec43c6e0adfd7a039600e4d8396e0edb8382c0eed01cf9079b82e230a6b03b6c0eddc2d439ef0ede03b726200edcc00f0903c260ed65380438f10bde039260e5a429f00e0a9500036e99810aac003f6d941303c330e4a43ab50bfb039e30f1a82bb0083c200f0881ced0e3b82aef0e48c39660a7b4382740076a0bbbc2f200a30eec038bb070a82ca62470eeac20e5a039380e4e83b660e0c81ee00e2e83bf10e98400adf429eb0e0942f3b0e0f01b2a0eeb438345e1875b64b043c68fd642190429f00ed943bee07bc02cb4072e028200eb940361d1410e9903b6807d942e2075b632a0429029a10bbf83b6d0b8a06b46bc29b51ae002f7d0bfb4029d51810efb43c2e0a8800075ec28ea0087536043a38001fb30edec3c2706be82db31600f180182a702d690e8c81e43aeb0ed9c2c7c07ed02cad4790eba402e5d0810a5f02df2742910b04297a0adb42f770bf9c293f0a5f560018aa0ebe03aa40f0f402430e0bc207ebc3c2306bd84f03c3c0e8b800f08c38f90ea942fbc0e9b839b31761640e2dc1cea0e7601d35))) (cond (Nat.blt j 86) (cond (Nat.blt j 84) 0x107ff01c6606fec4a02caf07ff81fff1260ecac6ca1d2442c1075e42cad47f0b9ac2b6b0adda18b646c1002a2e0a7bc3ca20b2ec2beb143b280eca830eaa8032e19010a9a03f800ebe43877081d7e375077981d750779c2de8074b839eb0b99c3ac3dc2eb70fc003bec7640e4e829b33740c04781ab7ac077943af70e3e84b838750a8ae1ca546c17620a6c4007ecc3aa90f2a83c750aeac3af007ca01ea40e2f82afa0093211041fea0a0d02cf70a4a018c30f0ec3f43bf007eec3ae70aeb02be40e5c029f40e5cc3ae90adb839310a99d7dc18290e5bc397d0a884383b0e877e075d83abe075e41b86ac1de10e3ec20f0d01d21129074a400bc901fb7003bea281e310a8fc250842010a990de81b660a8dc0250c4810edc88f2952e4ac16ef6ee0076427041fec07fac19f8a64b92b042bb60a8c43a640e9943aa606bd1ddc1d6f067102efe0bbf42ea60a20b16310ec8d8982fe913600b86230420e9c55b83a6f0f1904f42f280f1f8006b078d41caa0e9ac1f750bcbc3aa607fa82e301be0edf83a240b7d800f0a83c2c062004064083c290e3dc392c0a7d83830773075ac3002ef90bbe0a942aa30ac0e3902caf0839710e58439630edbc383b07ba438e3 (cond (Nat.blt j 85) 0x43cbc07fb43caa0bb809cc28300a8ac2aa30e4d03b792750c2a640aa942a670f2c820e6881fae1b20ebf82d2d003c350bffc3cb90bbbc3bbd0accc6b82d2c002a7c0aa882a750acb0282d0abfc3aa707eb03ca707a9c2a7107aa02e7d07a901e7074cb82a042db45290acd418320ac8804720aec83abc1f80a9fc3b75082a7a0aa802a790a0ac3ae00ea941db8002a7a0aa803c650e1a43bf80e5f43bb5076dc38bf0aafc59c2beb0a8982afa72f001ff0342f3c0bb90ba19bca0a8f840c3b3d4700aec03aba482cf20a9d5da0026190c10a9e02bf00a8d03bfe0e19c3bf62f70e5ec2a2f0acdc1fff0ae902ba10ae99d841f2b0a88c38a8002b690ad9c2baa07695ba838b7102a360a0a0392c0adb83b360c0077b0293b16607bb80143a31543b3d06dcc2cee0a0843cb20f0f02a210bb943003bad0eee140028240ada830e8bc29f90b39429fc0afd429ec0b9cc2a2000d8545042a210a1c82b7b0a8b1cd82fe80efc000adf42ce70adec3c7b0addc00a9bc2a75079e21d364ac109da02b610acfc282007ff42b660ade400ae9470a9b02be6003c3f077803c610b2a01de20e4b41de30076326043a280e5844f029320e4ec2a2b1250f14a10bcac40a9c429fe 0x41ffe27802a2d94a810e1d02822061fa0ad906810001d5080106db42ea60f1c03ba40f1e000b4902d250efa42d290e4b03c770e2d43a6a0e6f42a240abd400aab82ab406ed82aa76270abd419690a19828650eae03afa0ecf43ab9071b43a3a0a0dc3cf60f3842e362ad1c28e50bbe81cec0a1b02d70083af40b1d440eb901ea30eb9800e9a83ae507a881cff0b8ec3142f6d62f06f941ce10bca01eaab62d31b0400b1c83cb50eb802a280f3c01be207a941eab0bc983ae7b72d31b0400a3cc3ced0f3b829f30afe029f1003c7b0f1f41dea0f2901d6000386f1330660ee8c3a330b9943bfd0ecd832e1c2010f3c41fbf0ecd83bf8064c428210e6e028220a0bc287963c061b8f0f0c480f0d83c79077e83c7b071903967077f4397c0f1e85dc2a667e3082aac0a8e42837070d82cbc0eac47077901db500347d0eb9df00b8656041de20aa84e0ed8439740ec902ebf07ff45b4bc000ecd838b40c20b2e43ce00f2f43c270ecfdf0e5e01dbb3b2001db10759c1dff3b1782ce6076e83cbf0f2f000ecf83b210f1f03a2606ff81ce50b88ff6548641076bc00bd8c2eeb2c2afc676182b720ecc82b700aecd4901dae6f30bdcc3d83afd00a8624042cf8070a43be3)) (cond (Nat.blt j 87) 0x43b7d0ee983cf10ea8c00b18450abf01a42b3d0f3c03ba50ea88007dac28290e8e828640a0a800a4ac2f60074dc2ca70a2c830eec43b740f3bc3aff2680e9e43a280e2843d2e0e8981d340a9a43962074f03c760a8ff21b652c10050e9f83ba50ee841b43d3d07d861e4c42810e88c2a61075d02f6c0e4fc2a3f0bd8819ae3659281a7cb62a042a64062e9fb800a0fc3d360f4843b7c00b9822041f2f5e20e5a41ab7074ac1d703839fd0e7ec3a29103cb90a4dc3d310a8883d320f2eea3655281075b83cf207cdc3cf1075c19464c2c10028b371a0ea9c3cf00f0a8bb03b720a8fd30bea018aba85d94b046079c840e1e03c2c0b6ec30a8c42a2e0bafe9d6ccac12b60f0d83c2c0ba8c3c2e0ef982ea6001f610a8c4902d97652c10c00f0d03f41fee0a0cd366d2e70b2883ca90e79c00e2901aed0f1ec39e60f2a020a8a01f3d068d81fed66c2e600c82972d8a812bc5800e4b850e7c81af806ac81af60a0bc00edb6280402e588811039ed0e38c03b65141629431a041af3009e039bf0e5a43aa14a010f0a000f2843ca0008542404021d50410abe029a207de83ce00b4c01f6c0e4909d82a200b1d09dd8fc30ade03bf90f0943b2807fe83b2c872930b042833 (cond (Nat.blt j 88) 0x1000000f04000007c1000002f0400000fc1000004f04000017c1000006f0400001fc1000008f04000027c10098763040261d9410cba988043b72ea010edba18043b6e8e010edba48043b6e96010edba68043b6e9e010edba880403b6e88100edba4043fb6ea0100ba961043b6e5a01987b96b06a1ee5ac100b976506a5ee5ac100dcb97043b6a1e01dc987690529429e93361e206587b661da41081ba806c981bf906ea43b29066b83d3c4e00a2ec1bbc0adb83d290f4fc2afc0a9a03c784a300cc4296207c066e42b250e5d829f60b2d81e690acd42b340b5cc28bd0a7a4036cc8c10a9a82c2234b102fa70bea429380a9d83ca80f3d039e20798c02d4c8c10e7d81e61864b53b041e380f2883ca10f2a43ca80f2a80075841db606ba01e600f3c42f6a0b2c428bc242c2b076d040eeb03c740eeb43d690eec42c6d0ad943a3006a0a9982bbe0aa9439240ca7208043d260e8843ca30a99c3c7c0a8ca9ed94a810aef83ce8003aa70a1b03d630f4b8f5f0701d7e0e8ac39f80e8dc40a8c03ce706b0f4843ba30a9c020f29829e40c1d2d0e3cd7074ec2ca00eef42eb60070f3d000f2a03c310b7902c680ecb82a630a9840343c7e0a1f83b230f3c800abf41a82b3e 0x40)))))))

theorem ok : empty (outer blk 89 700 90 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 89 700 90 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,true)]]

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
  (cond (Nat.blt j 53) (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10a8741805559d24c86810ab5b6e4c82415a132e4e81a4cb93a069f2e4e810edc848043fb292010a7321805d0769873209043b21ce01025cc842410a87328061e594e816532109041c1800a9741041d429d086010a94328041c5d254ca810af0ca87480432e1d2010a20770a4db87609043b29d201a7cb95a0429d4ca019875309042a1d52019754109065d5082410a85418042950860185cb94a06972e52810edc858043fb29601dc8760905a0ec874804000a874206e9d042410074210041ae1e50ca8106b879632a041dc1b358c8424187cb94a041e032e552010edc87804806c6fb3f6ea815c3fb21e0155e0670ca85480723b65681ba85309043214ca010160635c3fb29e010a85328050c85d63b04d5832e152010ec854806e1758ec1ecfdb8a0409742109042a1d0a01879654a0661d0c24165421090429d0ca01281d50ca01987540906e9d502410a875280432a1d601759432a072bb662815c3b29d601640985430906e950c2416543109042a150a010ca542804a0a87218061e54ca81879542a076e54c241d95430906a32e5681caed95a043b2a1e010261c84241ba7210905ca50c6810ca8728043b69ca01db943090772a1424100dca72069f2e5281 (cond (Nat.blt j 2) 0x12372dcc241002610c6010a843180662dd5281a8c754a0521ea7b2de811c802a6dd5281a9c754a076dd4c241dc75309056eafdc7a043faa6201001d060a9431804250c8601a9b654a042f801950dc10252d94e8194b753a042eb72dd42410a70a8087321806ea10c241b98430906932dce81b973209043aa61201db73209069325ce81a8edb7a06a7b6de810fea848042a5d5201eafdc9a07725d42410002a61c4100a8746041e43e402a5d1810a8432805085d82c10a80a84218047064b98750906e61482410fb00a8754042a148601521760b040db98769041841884bc032e61010cb9848061258ca810a0849653a0610e582c168a849532a043f848028028428828d505d82c1542760b0550dd82c10a30a4054321804290294c85d82c10af0a50a6070c87d63b076e1cc2410a60be001bd4c9d82c1742a1d4e010a97538076e1d4241db9750905571d79f060061062063dc87509042dc18c1900008760306e61d8241d98760906ea1d824100976030772e182410edb9880772e58241fdb960904036e58c1db96309076e594241db976090432e61601fed96090432e5ca010cb97380432e5d2010cb9758051074321804210c86010a4321804296e9d0c241 0x106f134954b60b041a44d068e56dcca817c1882d819828a972dd281a5c974a076dd0c2410f20f30fea858042a5cca010f4dc9730904000edb9407fb65da4113e00db97304588595745d06582c116a007187d3b2a14241eca876907661d4241d985209047b43d43d8017b300ba742090458401d0c80108743280425d0ca0113bb98740907661d0241ba87409061d2582c10ef12a16812c12e12fdb97409045a04c84d45a46806e001bd1bb431760b042fb72a1da4100ba87106a32e5e81a87cb6b06ea1cc241ba87509043b7292010edca580772e1da41b9743090772d9424150380036e5d41db97309043c4380b2439d70954328042950ca010e6ba85409076e5502411680e50cb95280479e165cca81529431a042d0000975400451701b8010849753a041903f6a2d9528112e07200f0e00690b7a8b754a041982a44bd0a54c6811bd0cb94280400edb948043a2e614c241b98540906616d82c1085432807f72d82410b006308532180421d4ca010b0ba75309054c5d82c1b975309043a9d52010715880cb84280402e1d1c1428531a043b6dd2010a9421805494b732a04524017fb2d824100feca40530664032dd52012450c4005742a610a017e12dcca81)) (cond (Nat.blt j 4) 0x10ec75480451bf1e10c4846226341e7b3f6de811fc005d44a059c3f4032e5d010041f7404e85ac6ac5b41985cc1a32bb6de81004d510edb978047d03e0d2220084322047888cd80a983280662d94e816bf6d94241741e450feca8804183b3f6e681743b25d2011a11a300726d0ca974805dba9730905a0c973280401721731832a61201caedb9a0401a91ea0cb9838046a871f216d16e1ad0f60eca84804032a10811e41ea1b92631ec0fec8480765cc8241c8ed97a0401fe953210906d4c84241983210905d2594e810cb9538043b6d4e010ca83280478bf6e54241a8b653a046b0036d94411680c9754805cdca97690725fb5ac10eca988043fb2620123000032a61016c0cb987690772e5da411aba1b980a0402ea5c410098601041fa1d6582c10098501041df72e54241743960b0696e5d281a8b974a042a84f05b85a82e1d520113400b984204289d4e582c10ecb848043b6e12010875318042ef2e7b5ac1531960b07fb594241a4b953a046986dcc86182c1b8d653a0432e0ca01017702a614a010a98548040261d54100987570402a6148100a9854043aa61601173008752204021d508117612eb98730905d12b1341360edb95805a0a95218042a550601 (cond (Nat.blt j 5) 0x1440372e5c123adc9876904923b21d079086d81f47c81e85ec2801ecb0a70f807c277006d02c1800975030432e542010cb9708048942fc688036e5541fdb9769042f82f03803e0bc02fc384016c1c5cc00e426ea1b970a042e5d52010e93c3b83ac3a03c46ac8983cc3d612e54e812790ee0ef321850b04aa43c03d83d43c8022e16516c16e23f177179006801d099c0372e4c116a242e85844c459059c5ac41e61a61a500853200469869c6a08d01d06a47e660ed82c11bd1af1a91aa1ab1ac1ad1e01ae1b21b60003f72d41fdcb769045fc6bdd0ed82c1fdb75090469c0187077209b01b08b41b42a0417e06a27e0a30097501041b429a0ea5c28106d0a90ab0e50ad071005f019418002330af0ad0edca8804032a600100dca9704f2ee2242f117422513612d1612261290eca858043b6a16010ca85280432a1460100ca85204321cca01a87d96b04423006bb9851090432a61601007c48d2152582c113922e2341332ad2370fec8580765d0c24106c00527526e00ca874047982e428e61d042412270ca7418048a43d48b801240fb1250f7008754004321d52010e87548048c83f02ca1fb6da810eda74804026140c100db9610403729dc1244f85e8329d5201 0x138ab4b847ded94c824127c3200a832180661f2dac10a86538043b261201b98320906a3b6da81a4c983a043ecc883f401e71ee0620660670a9831804bd83e0ca0022700753200661ed96c13231ea1e3001bcaa0b9c036e59412e72e806f2a82ea0ecb9880432e606012a7819750a0521a434dccbc071e61e7b97d65b045fc025d4dc1167cb7ed6b06a32dd2810cb7428049d89dca8c9e042a5006dcb94dacbac2c448403661d4137532114be7594c82412e72ea43a750a04bab29f596c12eb1b700bfcbe4bf8df001a61a73692e11aa3661ac1a3238d65430904dd0af1d2a142812f2ca8d65b04de83b729e013773a53753a237437f001dc71a13640c7432804aec68c690694d80de4df8032a1c812af2b523132e32f17c2ed74c850a04dc4c8ccc2ea54c24133f3730a9542804033c2ee16a1ed96c10b900db653076d94c24112f0ed26e2b12b41ad185a02f83d43d83dc3e0c9c0318750a050e1d42811e30ca831804ac039cc85d42c12e10ea0e80ed2ac0b20ee1a812a1630b90f10f00f30f23220019c0214814100853050402150141008650104021d4041008750304021d4d810087546046d49ca86e1c28116926417a2a71710750762e307807707a))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1248ecfc82a54c601449883ad0bc6f49d0dbc994ee89bd0e89d49d8ca40220174367362b98764906e61c82411fdb98754904ccc7008732004e85017216312048fa85b64b06a56d92c1985b64b048c87bc4cc7d49907d85ecc884ac7e88ec8f87f49889f8ac87f87fc880bc4bc8884888bd488c0181d90ca0198764090401d9510100654030404001d0814100743050401d500c122822922a3ec3643ed008754404fd879cfd443361ee987b64b043a1cca010c4d002f7336071337db6430906a1ed92c1a97b64b04db87cb661cc241408d8cc0cc4cdcbd0ce0433436e3e136f07d3f03a63e33f13f208ffcfe8fd4fe4fdc007e3f707fb95430905088fccffcfc4ff000c53f03a8005217650a050dd942811fb3361fd1ff321650b04ca0fb0cb0e9000a800752050401d4c14100754050401d940413b9201805e8c90032e5941872960b061ce582c11f72251f217e1a02bb07e0793e433e721960b04bb8025cc94132da4b973a0401292fcb987109046cc7bee61942411ec1f41fe1838838c32a1c6011320e30e8431804c9849803a1d1010771260f7081c049c8dccdc012707017f12b1671281651291b812a1b9005a44c0f34d8402a1d1010ea874804cc402a1cd01 (cond (Nat.blt j 8) 0x7fb6592414773f04b64a047943f0714a8875943b0485d4c2810001d951814760ab879754a0428902700ae47e0afa7b854a04ff02ccf8d1c0ff44b11fcffb2e3596c10ff987d65b0433e508ef8f910cd1c11f82bc00bb0bd47f00eef2e7596c1543960b069ee55281008b4edc8d88d003321bd0c6ecbf4aec79c6f002e5d0813b623200bd06ec6e06f800740054205040150c141005432005194bb0adcae0df41d94ca0100653050419cdc4ec03acec696e61281009863304b28ea0186ea1c82412a906137906d0682ea17a0791f40a607a06983a850a0402a14d01538740a045c85d85d07f0eba14e582c1859632a04ac8e9ceb5088ab109803590d413b017a975d64b04794047243c3fd107016339410d801d0c8813be2620720a12a73a13a83ac3a943c34fae1d6592c13e9db96429076e590e410096437076e5902410064320042190ca013f4531640b042a18ca01dca8649050e839dca54c6813be43c010b402a1d48142e43046546801094e89b75a874a0696e1d28107d32a007540004ca8ec8ce36610c24146036f3703760ed9858050a4ef8efd0a8f80f84c90ed0f88fecf8c0369ba8764906ea1d524126526833934aa89b32d90c2410652ab648 0x14ba32643712153a1ac375fed6309050a2e5758ec13743720044314320b73a236d36e4331240fa4344ee70c9e14e5c2c100a97030404f83711f53731e01a43fd1b0375008a42510b8300df50b83fd0bc8b4db4023d0ab1ec1bb011a11a4cec025d0c412bb234743950b048914b90f919098023d0a4300de10a43e92b10a88988ad2f09f48c402380a62661b600ac10eb72e58e41dcb96490772e5964100cb963044d0ab90cc1b43b40190c0c13ccc0490cdcc99012c07f2b200731010401cc80413373ed0a9742804ac06a80210c0c13f93ec339008310104ac51fc0150c0c13fb2b32b2005420304014c404107b3e02b300a310104029c40412ad2b300a43030402a1c0c1368437321870b0519cad0acc01850074303044982a1cc601462731960b04fc849d0c802f44b74b4069170012dccf8ca4ca8fbc28c38372e5524107527f321960b04fb92e0fa09f50f4f842e10ca012f03bf1e1650ca810790094303051e772e4c24107885b932a047189b87d63b04000b9850043b2616010edb858045cb8d64b06e1f592c10cb8758040fed643907f590c241276ec9fd6b043fb2ea0100fcae5f58ec13ba2ad002b42590ca01008764507661d9241db976490402e59141)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x53b13b55c94cd5d03dc3d95d52bd2d54c54b94bc03202801d941010076506052912992a12c08bd2b12c92d92d159850c5b4190c86010e00e24e653c4e753e3006c1d44a94f801d5010107a4a0002d53c94fd1984cd3b65d50c2414f25604f453a3ae4735770a14e24f74f64e34f94f8dc87309054c850050b24ef53c46346e4704654f23ac4714644720a74e15750bf393d53d02ed0f8e953d81c11b04db72a582414a64a44aa53e0a96328053d53f82a51c54bc3b21d60100b3715344ac1204bd081c82d94d52121013a471610b60064324045845882dc2e02e42e8019508c1db96549054dd2915b43b52e93d93944914fc02a1c8811260eca7280558138802c1943e91f14b85b42e03a51f42a1c82015294b64f24f31e54b75694f40bc53ca8cb94a055ad3d14f50c53d90fd1e11f93f405284a507113e16d36f0ae1a2526008754704021d5141007630004cd81d90c60142c007542204eb45474061123064063101894b06b52e109c046c125132b96430905b13d47213e36047e06a13716636826f70db51cc50f0875963b04798db548d0dd50281437530a04dc06f4da4034db8cc4dc0dc403725dc132924d90d9cdacdb85005310505b3a5370371436127128 0x11afb752109043a14860187a964a045d2ea58c2410131e32f61e51e21b51b71b63e83a52e93ab0f23fa3ac3310e51b04b82e10e73b03f13f44b13b33f8a8c974a0519ceccad8ed50cd29b27b6de813b50ff4a92a0003a0014c804140f0cae8aeccacaf1480c81384c846fcbc87846f8f903b87a8fd8fb03847f4c894c90c8ae12fd0bcfe8fec6c46b032a142011c036400ca87304ee8fb40372d8c11a6646e8f803a86dc798fa02f4a4bd008732204bf0bf54b50b47a50b90c045a342a3f53f61ae1a70a98508040214c041004ed2dccf4aa10b91f89b09b518ca914b40210c04100b94310650ed82c143b840a050c404b34f34f41360b62630bd2660bb014c14892c52cd2c80008753404de801d4c0c1005f47f11fae61d4e41b987529055d2d950c2410b02483bb14dd401d0c0410b80a87408053a00261d1411d19404f70a8730804ea4c9d942810a517f1bc005b8eec6886b8ea0027d27e2ee27f4e34a408688ad4690684e9c2c46b4ee47800987b53b04021d0d812f7564125b96530904023b4744b31ee23c0781ef4754b74760621568032a1ce012234f456957a2a852a987420905584329d0a0157f4ba0e90e512f07a5634b10a056c1a25304b2532) (cond (Nat.blt j 12) 0x4025d50413c010c4101195a56ac6cc02e1d1410d9d59e04b99814f81976e10c641006958f075ad1b6e5cc6410168372e5864116a17f567873961b054e068149cc4281286942a148201852961b045f8f310e58428144db43d61b046a113c00063101076e584241842961b05557516017553d52f177a8edb4a045f10630102e50ca01176cb9d64b054c98640dc94309050c6582c1a8ec94a05517d0a521080729f592c1a8ed64a0696d0ca8146bfed61090772d0c241a5cb42a06d0b586c10003b72801caec98a072a3592c11710149559d294456c5fb1ed632caedb8a043ab6e10c2414f90002e5d1c1b97d64b058b7590c424113e527431a053e805383735cfc17d4607d13426a07e5eda7c984a0488d3888993c89b402a1910102a1ed8ec1433dcb6309044bd0c5094bec88dc00a8745048872a76dac14bb3a20c84328072bb6da8100c8644061f299281c8edb6a042b400032101040108404107a0edb93805184f84cd54a0b8cfb402e61c415221e242a1ea0ba0f40ed964806e618c2410664c0150c0410f70875408051810ad0b13c53c8e987b63b04eead8c842410fd1ab3f31ed1f00edb65804c808da61f6dac100b7650043a1d4a0100e8754043aa1d601 0x1314d9bc59883250ca0100974330419002a5d101a9b974a040325d1010644695203ac46b4ba67ba8b742a051ad09d946814681c2c5191d0b586c12327b5d281ed7f65b040429651a076d94424143ed65310907d94c4241cb7d65b076e7d96c1ed9f65b0445f80643e43331610ec7428052b32bb65e813f23fd013c0cb36dd44241429751a04043b4e24e54e44e94ec4ed4bfdb9720905298a0097520053c4567b098a1adc5c115a05bc36300d56753ee654309072df996c1016b802dd51414e80cb752806e57592c13221ef0001d481c1db975290476ad5fe1bf829431a0402a61181a9cb74a042a08420153f00a8524053ac9d568d3cc01606275704be4e71a85a24e4015b18819b99b49895d02e9509d86c100a9756059d0ca59c52ec46655e227b6632bf56c476255b57d56f49941d5a90d919b988d89189589b7210c24163f0ec84280404a14a2664299009c47989a49907a85e16b999da807a59a56e809864309044fee990c2411780775f766566423956b0b13ff07433656f5ae337158f869c5bd8f12c8ab09f59f56b16b56cd5c16d96dd99c6e9d0a586c112657b5939d2cd55fb5fc427310a057f17f7721cc641636129011e51e98f02dd0ca010ed)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4c9d842817346ebdb8761907721d86416ea1f7724036e5d864167a57a369d6d92c10e16602e55b057b3323336fc0d595598bd2a1f192c136372b1786b05340ec01c90e5310fd4214e586c162b005310204294c420137b1f93b30a95108055a1cfcec55bc9c449a972e4e810f2b95d61b06e4f586c1576529310a0406fe6b433356653a360154a15b43d029476ab62373a1f3010bdc85992ea1d864133653833e437651a050dd842810f00f1743961b0610e586c1599b44cd5a0fd1852244c855fd8bd5dcd00ba9410425f54b04b211b892cc0db9751904e8493ad06e572011d0032a51010ca43280690ed86c100db613043cd2a92a2a5ed96c1ba975190419c21d4420101ca0036e514167861a71291299ad929d2943b92f82f819c32d0ca0100cb7440403fd4213ff288d95a5c9000043101042ee61d842410bb0bc832961b055cc1ed8acbf94818f88a8bdcc994a10bc7f58cc1a0fd91e032a10a014315b7dc74309043f40321d1011d7e15a0ba8fd8fe4fea1650c6816fc561098d42852a10845f98c818004f03bb4ef6aa3ffc8ed94a0721fb5ac1942d61b042fc06bb08754280421d506015381f6542961b04015040c126d6a04a700db95304ec4036dd441 (cond (Nat.blt j 15) 0x57b17815f88e5bf97c82ad8a01b2616d86c1542b61b04363c2d0a14428172e2419c5a0067566098b654a05a910dfd950c24163fa8cb54a043e772fd96c142b5a6203a9d0a012b5677664632663ec7f65b042e43e4063300a984404021d0881628428751a05c8dd0ad86c16216276660f701aad7ed79979cd16918db079069dbf16bc8c4fad9e59a58b9b1e00de3f27324f177f6e1da414158804683ee0edc95805995cb84a04d016d16dd6ecdc5724a3a537a3783250ad86c1296a959d5b58a12bd6c998d4a10c6816720952108045ad0a5c942a045bc5c036f81ef1675f366a576a87ed6b045885b45c000b820a16f16c004bcd5ad5b05b436aa5cb84a065d6d92c137c3713700ed9758056854f95912981b0d842b61b04a008432005bc12f02caa7b6d281983b61b06a5fb5ac1528310a045882a54820113195b432a04063e3341ac16f6e45773c7e55d8ecd981985ba58c650ed86c10ed98480772d842411a53b5fdb610906972612813b56f54b4010ad991a8cef90b0037259c14bc3be0cb98280598da95990db77190c2412ac06d0fa5d3c496a757a6a90f16e973663d6bb975431905ba9cddcf9cca586c14bc5a476d127fdb961907fb6586413e16ea6eb 0x5adc02e610010a75eb5ea751960b057b10e1442811fdb85d61b04000ecba4047fc03b2a5415e73701f01ef439650a057a0e9c65be5bf6680eda84805be4cc5cac0372a1c17a96f11ad6385e000ca846059f04854ca586c15e5006c56e0025d0dc162a62b1ad777429019c57c5595ce17f48c9ccee61d864163a06a4ff5207f157052100a8763048882610ca0119c899c845705283f6424535a97db6b0508432a5ce016e00168d3f4fc616a5928142022101f98fec4b54bda98c8d8894c1d810a18d03b550843108053d4c916d435a056157e6e32ff13813e06747d068c97d65b055895842b4e070676015a032a606014832a5920156198b431a06ea5942410d80ca9428044d81c44dd50f057601da84aaa75d528112d4db0edb5480465777a6feca769054d7f6d442412776dd0ad46c16d9ab6dfd96c1015c08b727b6d2811b85a85bfb4d653a0662dd0a8112e127129128002e0a73f0ff12112356b56d0ca98280662d0ca811c02d945410bf743b61b0500bdcaeb74a051972bb6d281b7ed65a045f86b800bb0731ad77556456602ea50c24106e070071094b5dcc2d559005625235605246a5525dc97519065f2d96810b90fe015894a517a473a3b90eb5a52e1)) (cond (Nat.blt j 17) 0x421c8420106c062d990098c695e84dc402a15181a8cb64a0418c18b60670609c183f00a95460402a5910106b36c4803aa6101009ac01904041543610b048ec02d95001092b44062a006ae7ec4b417906091f845dc1d0186d4e923f7777a27e77a4528532610b040321061b45a4186c3c02e59541db9651905f841d944201db951090610e546c17703600ef0629f72d442417f7060bea52d46c133d729410a04012f1ea56d86c1010c5942c1061bdace1ed9528100ddceac04ded1ca54428178586e4f546c1262fed510906a3b59681a96ed5b053d01838010f109d18a1d5082413e036eb96420904cd9e8cfd76e508241061d0495d9d0a51976e5d5241db964190509bf6e592413f20094320061da50ec17f83bb0cb87280429d8ca01db8764905e8c32e4ca01061a43aa1ca012ff00a872404c85f848e7abf6e2812fe1e00fea72805efa9dbb52c1fed430906e5750ec1729530a060a54c681536410a04fe3fb504241729310a06e4f506c1006f8780bf8784ce144f676e4a90ec0ed43a00cba9605785dac7b4cd4cd83b978dda0025d84c12027366a66724285e85341e05e763a63b62b0f81bd7a701ff97fd7a5bf0d9d9ac495798ecdfcc02e5d101722730 (cond (Nat.blt j 18) 0x43062e018b910183f26b4a0c8d954a040268060dc18b447e008b4e22f2ed0041418b4062d4622c1c80ac00800965400418e3062c3fb659641079fdb9659041e418b007a062c41ecc8323ae5281227b96ed5b0650b546c10a5005915e41b8adcae07a950e586c11fe2fb062a6a365528100c8544048ec8f018a9062ab23b596812202e022201be018364224fe7e0060ac1869063e02060c5a917f59b4182e56e5a1063895fc186b0018262a85244706ac6a321ca9f8003fb59416ad3f4255f5fb51a48b502c1869cad984a07f99442413f0ca8e65b047989f90ea14681019c0180aae1d6586c155bc0182e3fa4f6437210a050dd442817b6060861ca586c1060f818ed19ff0f9d1987851960b05ed50e1c42813e77e2879651a049d42cd4b19f4a310f50f0843b851a04790006084c63d063995c55bc07f63e14f44604f6673871960b05be5ebcf915b5ef47f418320af52817a67921bdd0ae1c6810edb42804443716fcbd984a05adc6fad365ce81019e3f5944241675421422001833671b87d65b059cd9d407f66e8262061f00331061f52e89dc187f7c18b57af7f372f142062f0dd418bf061a1e941872061a9eccab48e9fb08ec187800182c06192a72d9281 0x10c8652804e940986543904620e8c32150a0100c86540400a437e22e9950e41db6543906d950c641b65421904de4df0c00ca654041928065a41927a54db3b04b001d950a01064d76d50864100db655056c8edb5a04dc85d81922b96421906e590c641063fc32990a01074310807f6cc4241a64db3b040004320404010c818136d0032104040108410112b009875305c943c12d4192a537064d119d0d484281064c90991800190c141062f661d48641399f818715adb98751904ed0eed6883b7262011ced81921987b54b05fe76d50c241060a2a5b6d6c1c96db5b04584dd2a32592816a5064d4073b46556176d06e5700a865480447666306a10e84328055c599c9d95c8c9d946810018f657326e57b274017bc18280619d6897c07994cc7a086bb33e76a2265a66a15a3060a96c8373646053c72406976b061a5bb40261cc415a75a926c2725bc77606285ff95f8182b5ac000261d0c15310b500b974506e5f552c1064c470628818bacb6ed5b04a98192e07b01ad9f0fd2fb60e9018f052d0b20eda87804480615fdc1e32a3552c1ca8ed5b07fb550e410018214eb0618018f4016ac1927062c8192976e18ad0b890b0b8cb908adf84ca101418e91705a5))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x17770fec6580419b7c64ed3b0697190a81036d0842411e61ed0ac1068880879642a0616590a8100964220419fe565217430a05db3253b4ec13ed066b0a900319b729f6dac142b0fea758041bc18374b60b7fb642190697259281c87db6b04ceafdc8a04000754310419237e066b0764828829ae5950e410a6fb654390429829e9fb6da810b1067b802a1950100ca85506a325968163fca8db6b07727edac10ea87180551af67706c5e25c3a9c8201a54cb3b069f150a810ea54280403a99501eafdc5a055c54db3b0429400765418041ec19af005421106e550864107afb542190550acc6c10680790af987db5b04f3e3a8c654a06a32552810ad00ca865058af1bb6d681dc9fb5b041d41d83faa1e010ec6428041db72cc4241a64cb3b043a990a01eafdc6a07abf6da81c64db3b041c400ea8428042a1082015fe0a86428042a194a011643e187c964a069f259281d96fb5b041963065af21b6d6c1ecfd98a043b218a010019790ca86480419ae2b2066a58c9799dbd5ed7e8036a1941987b32b05bde61ecc6c1065c6e6150e41064f4036a15413cea80321500132900c842206a136cec100c5426076cc842410c521080454419654ae59486414aa1b6d6c1 (cond (Nat.blt j 21) 0x418a331fc02ed3801aad4f900a9752045c4c15ab21ea5968106a903845b03d05b61ea55281ca9db5b04056c4ef4f0302e81ae5d6ccac1e8fdb6a07a3f71a81068ecbfdb32190617190a810fc0019c1a01a81ac5a83a190a01cafdb9a05fdb6d8c4241305885845804e9e679201de1fb25a814e54e60fe875804183a3f29a810e852080772990e4185a642a0400a00a964280428083c1f090a228b0e8721804b87ecb6a04c10b00181cc03b2d96010736a173ffecb439041a801d50cc12a407907adca9639048075215430a041e821d486010a9721805d6590a8197cb42a043b25d60100214842011e5473729631a042a5d4a010ec972807725d5241005ac3a1fe9f841dc1d50c2010a54308059841a3d632065912a83ea1d60100765220549d0c281068f909e9f21928106adb64319076d90864100db64304036d9141fdb64390448118c1d9082010b45ab6c1d88420142e2402e594c110d75e00c985205689ea819eb76da5c872a04dc002d07a8fed31090419e8b62d31b06972d8a8102d9750ac1b65d32b07fb508241fed3209045dc9643906a3b25a8177ea8fec6a0419be24a00e3cd068b55d01a38c97ed4b05dee9725ca81066ec000c9652043b259601 0x4031d91017a400864260488c3b0196f060e41fc18ac061919061d03cc3d03d43d83df6d8c82411f506f6a106bc42bc18e206380c12507500ca966041dc1e07cc3e01af11efc8ea96a047b76d4c8241eafdb9a047a930e87230fc875804321d4601c8fea6a0401d94481a64ed3b065974c6c10f300cec4a819c4ac18819e9006532304b0e06fb1aea5d52410c97528054a82e04904aaa5ed0ac10c972180403032a5d6010b00ae0ad2780b5729641a0725bb4ec1b64d31b043a0012c1b2065e9ecc053a00db865041838c7edb6a04c92a1f6dac152800edb840432a5ca010ed86480511b5ba64219043fcca149b6a7edac138021951411aa00a6545046a81af2241ab0ecfda8a043b21ca015ae1726ea06706b8ea5b6cec11a806aa3b3f69681ba63209043b150a0154ca63a040061e41aa90fec7580474fb75c964a045e81abb17916c006881ab61a31b90032190a011a64f7ba64319046984061cc1aa3c9edb6a0490c96428044001a7f14036a5941ba964390468c3846881925cacc6c10032a5960187ca96a041a780ec8718055e0037219c113c6b317c06ab05f44b03a44985d3b3f69a810fb0fcda9fb5b0480018640609403b2a1017bda97cb6b0772bee6c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1fecb86907f6e1d24172100032e584122d00cb865041bac6fe06dc16c50cc07756dca9ae1dc9cacdc36e508641060b01ab206bd01d90c201876942b05be9bbdd9dc95c98dcb6e50c64100b9433041ba506bd4dd09b96c5d65082811b40c4d01b76876cb4b059a00064e01b3a20032a58c110e0a76218042a588601370205d8016a577db962190697258a810003259141c96ed4b042885c05aae5b50ac1c94d31b0616588681759410a048590c28136b759210a055b2e4b506c1a5cb92a0406ec1790b617a06de01abb6bf00b9852045ed4d9ec9afdca5b642a0559d5e91c42e10c20109b9419386e26bf6be33603fb2e5a416e20ecb85807f590c6416ba01d8aa1ee52c177ba87b54b06ea1d0e4176c475493504b04b44bdcb44adea019a7db6321905ae43bc5b42a88b41aaf061c029439c5b81a2c06506f12473f1c1b29063e42e03d83b818f86bb00fd64504432706656f0fd16ffd421090419ee5f50ac1001aad06ac03edd658ca812bd0f30f20018f4062d018f2ca9ed6b05d001939062b41aa006596e61d8a4173afb9876906e61d0e41769230b98421905cfc29d0c2010c74308041d0c8201dcb64390402d90d4100b64330402d50dc1b98643904029d9101 0x42902e99ac4070810858c2c17feec96309040635280caeb98a05981eb01e7fb590a41eb9fd6b0729fb5ac1b87ed6b072bfae2810fca758040070d01beb071b038c2ac2b938cbf098089190b4c6c1b92d31b058ec2fc1ba1001b755f773d7c19fb832960b057e9fbcdc1e93f98c8641987d64b041bb2e798ec1218958a296e0ca81a5b932a072d398ec1cb8e63b04ca58428177a62477962d06efc1ab8626237627a7edb4a04076b231421960b07d8c8424175b932a041c2a0cb7218043b6dd60187b942a06df64ca81771ed9f63b072fb66281001bc1b01bfca7cb64a05600ec98405da1af9d8425e01d7900061ec1c31fecb63907b2ff5ac16c02e58cc1fd6320905ed00656e9c8372e50e415e37b2157ac3a94820106eca97b25281c94d63b040a5b842a0696e50a81dc942190578e9fb2528106ba47eb72e10e41eafcb8a047f32e7f5ac1c87d64b04503fb258e4173bfec961907f59086415b35eccb5d64b072df592c15ba068983066d81b2b00b9752041d4601c99dfbf58c8641b94d63b041b72fdcb969041c43b2dd601b7ecb5a0402e1d48175b430a0403ae1d41cb4d63b0403b2e181a8ecb4a069fb2d28156706ac478b21358ec11e500ed01b755b6) (cond (Nat.blt j 25) 0x45f82fc1ceea54b63b06553d8ec1073b81ce6ecaf95b0400654308049f09f42d50c2017a50098653041c8eac18a0d987549051f418397e706284183ab96db4b051f84c0193b0cb9718041c240864308040190c08112f47c875942b043b64ca0128afc580ae58072ec1c78071c81a68073884bc98ea5b2d2c1a86cb4b044cc2a188601b96d32b061b2d0a81fd32109043b21960100fd93504cbc02760752108044b4b476072c5ddd0b5ca594681007520205ca58c281729430a054590c281303fd0fc2a594a01009652004daea5bb4ec106bc49cae574c6c1001c3e879652a043e54990c681008bcaa04a4a881d9486010a75218041ca2526430a041c380f534900ca870041c64070f81c780ca86580418e3a86b42b061e5886810c86218043f721bb52c1fed4219040a75cb4b041bfdcb4ed3b06e574cac1266021e548681719520a042a1c4201001c6706db5acc2a1d42010a87518041c64060e419ff517430a048a82a14420162f0bc876421904ca9cb08ac4d81a9ef019fa181a3a06ebc02e615010f500b9750041ba7629068b5ec818d8cdedd60a36367b4060e98d5ed7fb650e417b27a807556466d63a26d78186df650a8101e9d006da1ec8507180b801c78 0x1009543104025508c1fdb9439046f01d6742a3ca30d450074cc0074881d79060bc1d24060b03b29c201070f8182a00a870205700b9635076e58c641fdb963906e5b54ec10763108076e4c4241842931b0614a4c6c10cb8528046073e01d62542931b041d3adc85439076e150e410ec8528041d23001a2506a074e95098c6c1074976e594e410765318076d4c4241fd53109058ecbfd5b05384cb53a05af80068073a21e58c281073d8790712f073dc3285de132d8e81133131012c41d32681ca86f500b9613052bbfb2d8641073c2172d8e81011112b41d2e581ca46f15ec13f4ab6f0073b87db853190617258e81073c41cef02552d8ec10749c56ee842951b05bb12adbad2a81d4c42014a8db95319041c7d0748d290006e88dd9abbb3ee628118a987d54b0418a0fd542190759508641b96fd5b041cea010a59a81ce9f65420904084c963a0458018670fd001ce1373b84d63b0403f659410fa001caf073e58bc1cf200bdc1cf3072a8bd3d90842410ad421650b041c31070c89072a41cbf1a6072a81ce100f654504912d073c81cee073bc02e55141073d3b2bd96c1073d40005421305c0075212041ceb2ec073b429b6e550e41070aa15258ec1072841ce7))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x10fca878046854962b07655086417200af07691eb5aa4018c40c1566076903881da6ba853190400cb5428045074841f7fb658e4107d17b0a01300a10a306ba419bb470141da0b96ed3b0654b4c6c13a7003d41d7546d272c8eb95a051e43d4adb54319041dba1f7632d31b051ec5ece8f2bfad681b54ed3b0400eb0e5301d744e507567a00fdb65041da4241d6d4f8075b81b829c8420126a1ba070a03b85075c1bc29ed50a81076ced5358ec1caedb5a040db9521905bfc025508013c0076e95bdeb3f6e1d641001db30651fc56b0098423055bdf069e03880261504145cdc9464075e29ed95281464074fecb65904193727814ae21f2d928187cb54a06d9354ec10740c0074ece953363fd53219053f01c81c7a073010d84074e41da41bf1f543df654219041ad18bb2fd96c12fb417d868c1c770730159418652af72587cb65a060a55068117f1a01a1fd65419060a58c681067e41ce00ef1b81ee2d0f0017a07b21580183d720060fa9f215281a7c954a04fc7b23d96c1fec953907fb2596415620758c1cf0f65431905b850d40074a81d751b0b94d53b047950cc407581c076fd6310906e7f5968101a074063fbf54c8241021f2e568106bc01d27075c41d28 (cond (Nat.blt j 28) 0x1076835950c64106ae002762ac4fa142fc1d7933a541630b05086e534c6c1654d31b057841ab4075ec0dcb6319054a95b63b04462077f0019be101e20136542630b041aafc9ed65a041d75064986909b400fa0606bfb550241714b02f41d731a2001de442e006421304facaa0181da41af91630a3078b85077a81de627c2690bb27f87c942a053b10c0fd00354c4c100d6313043d43cc3d01df7012078bc1ab80ca8708041841de62801950d410a60f012a7760e3076f83e0aeea52d8ec1a85b63b043071dc253a063e818fb07894bd1699fb14b5fb41831734200077954e0bcd69418307eb1dfb1ccc027223f078637fed6319048f5cc72a7f5ac153684a963a054d04001dec0765a30e95a42419ad5a52ee0fb72ea84b53b043210c201c8eb64a0440aa241e54afadbf56c10feb988040071ad4880241de5524074e15f038849d5f41d94c20157d872951b0401c840811a3116a7fb54c241987d51b042841dea0788c1db60148725bb56c11af469076d0006f0b90f373f0ac065c01da70779c018c8141076c81d81dff52422b0639005710a2076a01c35075c8032e5501076e81d67076a81db0141df10c1dea124d98543904c0778c019c94036615416ad077840 0x1368068a7f5950e41068f41b65068e4c341b660ecb828057acf579071f070ea87080403aa1d014ed52167b1a8879631a057dc18bf1650ea7218047b53b93bf15358ec14f00076682819ff001a21071d17a819fefed654907f9950e41068cc1a2f5eb0b95428042e54ca01074d97813e15baa3b6d681071c0400987250402e6088166b3c19f4010954d63b043daa1758ec1a8ed95a043cea2d50a810e523dcb5d63b048728531a061ed50a810ee0edb878049da086582c1b8d942a0432e08601001e7d63e4a10679c18230edb828060ad4c681001970ed6310907fb58ca41429630a043f41e2fa8b942a05ff01e7647a001af0734075d82fc1c2306907a858ec1e75064ec1938636070951e46ac01d080017fa600321c8810fec72804607a8c1ce5c7eb94a041e350fca728051cc186eb87d54b0419b95732a6b87ed5b048bc8c8000db94304af08123142a50c201a9c964a06a72552816002a50f7081e36133078073076004c45ac19f1fb59681013fc19270604f920ae07f549b1fb65681105ec1cacc7eb95a0429ae53b4ec142b0039432550a0106bcc03259501147006c9f841da3141abc012d41df70f21740e187c954a04b4f606bbd74f0a9cb65a0431af7be)) (cond (Nat.blt j 30) 0x100cb01cba32e07ba46981f330ec87080419e807cc21e508281875932b041f27249e6172d92811e91eb1f0001f3307c9c19ed067a9ba01eff07cb0025c844100742020419e9db87439041ea90a754280661d50e4107bdd2c1384af5098c42811e2752931b041dfd063c434e9cb6ed3b0441792ff42f00b98b96172e4a813a507ab01ead33007b9d0b405213fd7a457407ab10b01ee6001efd06eb9b801efb0678402a59581676729541a05ca5502812700e1546310a05a8938038403b80b7430804ee0ee401d0c10123052247d0076536041e2300975340401d4c981069b8029d510100c7544041cbc06bb81aaf07b32d078b018ae067d019f6067dc1b2a22707af41e6a069b851018bb2f6068f02941ea60095433041cb1a9b954a05acc1eed068f41a714f1542d01873068f01870180062dc3007bc1826069bc1a71001a780754208041ee7393f100ec98280436ad6ae07ba094ec10186e069bb72e54e41069adad02b818335a8018a01ee8079fb72550e415f8006321507718c8241a7ec95a0403b25501a8ec95a0568695318ec130fcd4a93e84b13f372d50e4133abf2d68116d2ef001ee807b8c1bf106db03d97f81ebe6b80ca7218047c8da44a01e790ff00a (cond (Nat.blt j 31) 0x123029cd01f7b07dbc1a35068c9cc01cff07d9c1a8b801ac1a3306c736737201cfd07bfc206cb4707d90ca93f4006cb8efcb8dc845875931b0429d4420107bc69d7b4ec12e4534001e662fb07cfcbf81acf84006c9d5cc1e6507cf91a81a93dd4c81e66064e81b0036a4f007cc91e0efa1d72d2c11e106d981f3c52606c9d3d402e1604366073d14fcda13b81f23073cc23c1a233bc1e006d954941b2656700c8158d59a5b2d0a8106c90aacfa4ef8018a4ee2fe56156406c8ced0a98b8cfa0bbcef022e407c9c1f2107cec1ba72e52e72e63e42e82ea2e900baa9db2d2c10a7520804ba8a954c0bc8aa9d6588681013981efb373381f65086a87441b2807cdc02f853b53e06bf4a80f88a94325886012a52a62a72a82a9b94fd3b048f001a60c1f302eb2ec07cc8f8001d4844107bf41ee93b41d0e8c854880401af62a806be0ac800065431057a41af6709b41d7e414dd3d4bc4b142581b8ead52e7007d871a108ad81ef907bcc1f2d07cacd2a51f8070f81b305e517a07bd45dc5e13f8007ae47a7cb92a051538493f0b90becee4033407bbcd9ffb250e4107ce18915943250820107cb90247c61ca4c6c117ba7c942a041f2775a842a049f47c07c47d47d01ef7 0x107ec8cfc02d951413aa32d968107aff2174cac185cb32a04cb3b2ff4ec100ef81fa82bf3f3b96fd3b0472f4009540204207cac9b8b3375f007ae47001d8c8201546320a0401d94d0107e98a8c073b07ef01fa5332521630b041eb3141f2561058c8281546321a041d504201021524cac1879321a043ae152012fbb85d32b0400432108041d084201361d24cac100010c84819874219041db4464071b81ea707b981c21071bc1865438079edaa01f21076940261cd410b1874963b0661d0c641db97439061d250ec1874953b07661d0e4107b80e908f01aa51e123d23edb932190419f406fe81ea007b881ee72e107b921da4cac10095323041b2c2682bc07dac99cc06bd402e591c107cd81def57f0095422047b4cd8ab480c1ec8f08f41b479c707eb0207ce01fa207dd01a6207e80186506f07de41f6d2eb07ca08f898c8fc1f65262001f381400b10a74208069d6e52c106cd41fa807dc01f6d07dbc02370681e200a7424041fa607ce41f6d07dac1b4b948e01c7e06dc18946e81f351b71b853e001fa0068e81a377354a407db01c01a3807107cf81d01ef907c908d41c94ee1d6e52c1065901f6807400187a3e21e8714a94ac150c8201007543004150c4201))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x106fdf2e758ec147643447c012993a803fb2d41fecb549041f7d7fe0cb531804036e4d4106ab4036d4c415bf0d3aea1eccac107dfdafc0210d4cd849432508601181f74438db9632904bc7fae58e4107643407fbc1ffc00eb98404283806458df41f7a0a212e0cb87180400ab06fc01fe706fa81f7806fb41fe806fe51e11b028280a180037b142a81bef07f981be94f207ddc1bec4e300eca85041bf70087526041ae987cb63a04282442c010b8ba10b01fe7076dc2831a85cb4b04306fa4dc0db01abd4ae4a33716b237337237586cb32a041a800964218041be43b806b8ca836d908241b64d32b0545d082813b7859321a05aacdba1f2cca81063000150c9012c006dec1ff0541bfd6b206ef8791d181df407bec1b80255084107ea2e534cac10696a53680e278bf5d07f90006ea81918076321804000b9323052242a590601a96cb3b0400f400754230551d8ca8106cfa1d2ccac1db8742907fb2cca4107eea1db2cec106ab0006d981cc1fa80cb94080432d9060107ea0207606ea81fe506cdc1aa907ff41fb607ef43a4007ef41d508601101841f6807fec3b29c60100a871204b10007cd81a533550765408053015581fad66ed532109041b732af (cond (Nat.blt j 34) 0x4287b0a0a02869074e828b4654d63b042828074e028710a1d428720a1d82874001d2607fa01a6a701bb006ec81ce621b2e61270a1e55c028610a0a41c2a07fd0a981cb706fa428ab0a18c286400d6535041b81c2a87b932a043b2e1e010001d950810087541041b673e44c2831646074801e3807f881a6406eac1ce007ae21d2586c106fe15a401d0c0010a0e41caf0b973080428a200987370428385004ea52e077e41fe32c3dc18640074212041a090a1fc321c8601071c01caa532071c41c7d0764218058fd58d592d9358ec107807907f958a01c3c0a0e54c58905e0fa1c941ae16f4078a6a5f2d2c10a972080403f58d410bb0a406fa25f2cca8153262800282e280009432204f0f706ecccc402e50d4107ec83c03f828315360a1b428a50028151d0ca81874962b043b772e58a41fdb962905d073a81f70070001bfc07fe8015084810b5421804014c8581246073981f6c07eb850ed007321304c9802e58dc10087324043901a7152a68007dc41fb016637f101bb254c941c05901b81e0283107906c90007e8f72e4ca4106e8e952e4ec107db800098323042e4021cc9810b74218041fbe141cbb06d941b660bc0096430041ff706ff41fa807fe0021d4901 0x10ec0a2a0048029d4901a7cb63a04287836c4f6077821ed94e8187b652a054b7f5948641071881be74028370a3c42863749320a056ffd94c86413be36f001dbb066c0d842834060bc1aeb749210a04ce02870146e80062bc283b009321304283d20287c078905fdb62190419acfdb921904cf2a1ed8ac1060a4286833306b946d4286b0028a30a2c0286adb8721904283733107c00a7324040dc8721905107907b001832c87d65b0428aa0a1c807bb06d884dc010c85810c4d04c801d0c901379139016070e428ae0097544041ce20f2072e9f07aa41c7b454955a42841e3420021d09417028ba63e0f87218041ce556c56d075ba1fb6d68187f964a042d002d50d4107ffddddda8e8d08828a43a2965fd3b0400a1ac6144c0fb0286c57657807ff41c71070cd5a4286d073a4282306fcb64c8424106c06af13c01ff407fc61f2e4e810a38c28a00a0b4286f0a1b81d3f1c282e0a2e41d3e0a1dee1764ec10a1dc287b0a1e4036c07e36e0b80a1b41e3d004983fc187306e0a0b41c2e07806f081fef4b307d36d36e07e4b10b50a1b01fcde81e3c0a1f50a9d8c3e81d640a2d83882c8012a0a1981ff75630a19d2901ce306add3af6e7d8ec107fb828670a2f8286a)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x12cf880063b41eeb0a1b028af0a84308041fb63e006ac9acc1a6d0a0dc1a6500182f070d81c12d98077eeea1d46417f93bedb652190431d9520107df5abc1e6707af43b2a0a012d7dc0194c9c1a84b63b041b6974cb63a04da8210c820106350306a8c1aa918c9d4428107cec0076f81aadec7fd6b041e7e577b74d63b040062f81aa407af01c6a0a280906bd8006fd0283b007632206a2d8ca81dca96190772a59641281f32176d94c64133e0a2b81eb6061e81c3f06bc109d8c681087310805ab00110b81c3c6ab1ae6e30a1d400a08c28fc0a38c1d780a2c01bf50a2cc28262c28a907cb50102832749632a0447a30a1d509d4c681069c81aea076ac18b206b842831069e405e10c488742252f08421080508159c187d071f400a39828bc06a42b0a3d01c6eb87d53b05594eefb23f5ac14670a0b29f2196811428ad00eec5077cc07fc075f0025cc8c1062a4286a0a0a01da2d6532190409873219043dc01cc80813795235253c1bf70a0b028260a1cd7c133f03a1000261c8c100874260428b5008432404018c84c15b0577a74b63b05017c0b9009732104025cc9810b806c841b7a0a1e428a0875962b0519cb0a2d0287b0cd8e1cad86c148fb028e0 0x41b2900192b06e881b6c07af41ae9008542604e071a01e3f0a09dda8ad90a150a582c10a5c800a2e419780a90a10ac071981928067bc1d400a5c81f6207006bb81eef0a4f40321d8c1481c700a2dc1f828350aa156d81fee72007ae028a407ec828428030a30a772f0a3ef6e5d4e4106dc01c2e0a3008072f88c01f350a3ddaadd94282e72d753961b04a0032d8ca0107a42800ecb65056c41b3406d773434829651a041fe6fec6519041fee22a181e2e0874208041cb7063072a97c65b05a8d0e825d4ca01425310a058036dd086410789c287d7fb7fa84b653a0509d8c281068b59f41c7a0a0817018e12f02a83b2952010a49890780a42108042980290c90106107be81fb707ee41fba07ef41fe2db972190568a9325ca810a1996eb25f58ec1db7321906125cca81012bd16802d94d4134b6e50cb654805aa9cb63a06972d8e81a7cb65a0428654790edc748042a4c8201077c428ba06c99d0a4c6c106ce90cc18f40698428f8db753190771d4c64107acc1eb2011955c919019ed5ab0a006c881ff30a2dadd758ec1077b0283e07ef01ef9201e72077bc0077bd23d18d5c11896a54c74d63b041fae00dca750418bd079bc00a0a8306abc1dec3dd2d94e81) (cond (Nat.blt j 38) 0x4007bc41ae60a5a81bb6009e01ea4181b730e70708c3a019300a5801ae563e441fa54c5e41a80063a81cf112b5711840a5a030a7b8321d0a0107ad41b42a03941fa3064b80073b01bb206d913d01ae2066913d41fa20a70a84a25230a6ec4fc027c141e7c06bf0286a00974220452a306d881e74521066883ec29210b70e00a1b03841b680021d086010f107b12007c0bc0a5ac296c0a5b828381002e5cd41079e0025cc881063c01e70065f83dc28fd00293f0a4f860a6d44e0297c07dc8296a0a0bc1cbe0c3d81f7b065f418ef0a732080429710ec001d4c82010075322043a4296e0019210a4c41ab643e329651a05d2594a810a3d41ab362dfdb6519044841ea50a5a918c1bb00a5d329f58ec1079d829cc4201341b3b07ec81b3d07dc8026f641ebb063ec494292b06ac10e3f6e4c641fdb93090429320a4c01b2b07db8025c84c177d4a2fdb65390448bf6d8c6410a0ec3bd362413f402f81a2132e4a81a84b62b06932e4a810a0886072d41e7a0719d0e1d24c42810a5a01e6b0a753080429d4c6010095303041b2e07d941b30001efa0a5a3fb21da41067981ff80ec8408041f38849610a0419f6069e01efea75b63b042838532b61b043b802e54d81 0x50add468107f843b2d0a01ec9f65b072f65d28184c953a0765fd96c106fe418e8002dd4ca0107706ee029e406ed81c2a06ff806b36f7fecb7690429ea07f841b270a5a828f25c29a80097637059ad48d4908d54954999a4ba42a242ea16407fd0182b6e32c4f46532102a3407ac001d90881135062ecd9b6e5d8e415260a6b03d000a1f81f687ee7b30a96548041b7c52d001df12ab0c76538046b9d653a052f84bc600fd655054b8612574cb53a041baf00a0a1dc29f10a79429b70a78459d6b46077b0a9802594d014ba2a3b96db5b053b54ab6d4c864153b87cb53a0429eb0148c0194c0c1849652a043cd2e438829e80740a8836e1d4e41001f3807eb9efa12a58a8100025d8cc113300876250419a67f46ac0641e8067d29d2e4ec174cb93a0419ed1ba329631a040258c8011b9301b6507d9829b407906e17b068cc29f485cb93a04a144842ac4c02b03b0297c0a1a0286207e941a640a7a01f6c07be419390a5a41aeea75b93b0429700a4b81aec0a29821cc820113c532960b041b7707eb0053c1429e407ed029ab0be0af0e70b97730a1842c02cc28f707e854aea12e4ec107a903a4296d06ee41bee463066a0214c42010a6ac2d5d72e4e8107d9c1f66)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x6a3b2de810a6cba9ff5ac10a5f1bfb1d758ec1007a81db007dd58c01f2a0728e92e14a813429e2dc63219047079881e3e0a290287e00ecb84041abf84b532a042a6e0e80a9887f418e8229fb2d681a7ed65a050dfb58c8241006d87a42a3e0a6f9ba81e273f2a4b952a07725486413f53f70fea748042a7a6e6b85c63b04006aa81f230a1cc1e22078cc79000a8b429b6a4b873a041aa80a3c0287100d57c0a0cc2a2b0053211042e5d0a010a1a9d4a586c106fc829a4dcb65190429b0128a4b653a041efb0a1ac290c82010a3a42e1d4a010b873280419e7074b85b019eb067db2f594e810789c3b2cca0132b851a040dcb65390480b87428042a6f0f806bf81dae0a3841f370a48c1be23eb06eedaa4fe41bbd20a0828fe1a006a901e26101f750a5e400097533043c0ee83e6a2e55281203ea10a0107092a1ff5ac152342352d3fa001d69070bc1bb7069c81e250a0e002e550010ecb7480429710ecb5480450a88428360a2e028393e20a0dc1c62063b818ed00a8424043d41b2106ffbfb594e41075b41be53f484b753a04ff03980066d01d6507ca85a43070f81ee507793f594c64106f881df51019e0140063a0010c8001205c06941ac1be006a841df3 (cond (Nat.blt j 41) 0x1082ab91c1cff172008f81c2054b873a055325ce810e4061c07ecfd95a07f661da410029370aacc1e73987d63b054adcc681cbd985a043b2d4a0100296c06cec29737e30a3d11f5efa16e5ce814d2a81e33072f5473a0acc46a41e3f459ac3881c2d5203e523a079b7718c424106ea871402dd0d41dcb7439041a003b2dd010a4b01ca006e0a7a47916fc085b742a041c71101cb306518007b907dc3b18ca010ea8528041cb000fec650419c1bb282b731a07f98c424106000ed63304007c80c0a5f9d5258ec1010a58c6815a84ad072a0018532f001caa072cc025d514185b974a0450abf000542108047c85f1d5258ac1536220a8b975a0612e5ce81342a15020106ee951cc828124f002ae80a0bc28e20ae06bc81f717340a2a42a33072d4a9c1dfb077f41dfe07cc428ab07fa0258842010e5dcb6219041943e87a825084201173a74b62b047dc4b772e50a41172a4b972a042a740a1a81f3006eca92dcca81781b692d94a813c2a760a2ac1af52280a494292d06990292b0a2b818a10a2b12ec29f1073dd10e6183aa15201a85b62b04187e06008296806bb87a828b2079c00a75c63b0440a5a801c1b72cb7d63b0500292dd4a81a4c752a0772dd4e41 0x6612ccac10658b72cc8641974cb3b0400acdcae41e7f6ff38282a0640600a09e612d8ec1984b52b043b258e010a7ac1861fb6321907ad8c8641dcb63290772d486410ec00ecb66041ff50ace41a75066c803725941066f019b20e90f2a7ec63a0419b60eb1b80a765380478ed94c4241002879482934cb9db6b072e771ac10a1a02ac0082b6c07aac1e223f700b8ae9d0864132d073881d300a9cc2a7207f9e196586c10abec2a73142b24079a43076e41ff400dcb67042ab70a18828630a6001a300ef069bea3b2da81001e6207488029d51410a9cc2b7507488282a295ddecc03658c8100ed96504707d941db340182a0b80ecb63805f841ee307aec283c984c63b0661f18ec106fd00372e5410a7f42a730abace00b98730508029af070d41bf101a9c19280a4a8292207fa8407db028bf064b81834201fbd068f40302921076901fe900ecb920403b2e5010ecb9480429aa00edb960428ba7be7ae101f67985cb4b041928068df25f6dac1001eae07cdc282f987dc6b04f984d63b041be70a80aafc29f1954c63b041be53f4070a400a2b03b2e5e010a3f41eeb0630a0a42a7f0a69c029509010e87f00a0a59e52e81d3207a0a6801ea800ba73107fb25da41)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x77258c641001eb80abfea7b2da812f15e82ea001ae80aac98762907261d8e41c9876490428650a1c819bb0076320041ff5062ec48c2b7007ff802d8c801078c01e7f0af8802d4c8c15e107e8cb8c5c83e4286c4220adf0007ed80190c88152f2f8b9632190661d90a4135b941daf0a1ac2942bc1bf60a10650a8bc187f103b725e0106af4283d062d019ce072a41ff7078a828670aef02b693c8072d1147f0a5420805c9c00a2d772584241dc9621904283b6281c246746306ab0cb800a7e02bb70adf828330a0d16b974319056427610a042abfb973219051e41977068f02b610e466e61cc641001ae10a4d4282e07e0aaf0187a60006ee0025885410650e84392b92633e53273732e82640addc282d3490a0f81e01d029330a88818721430a0ec20a0c41c01ab1061e01f00684dc1dfd06ae42b3c002af10aaf54c9d86c10ae9400c1aad0a0b43b17854b62b0430a6a800a2941d81f24061ca616d8ec1001ac296e07b8c1ff66828a375b974a041ffa0eb061fc2ddfe41c7c0b60ec0f37f607ca4196a07c87725c86416f1547210a043840009874704025d0d41071dc2b2f0e7075d470b20c194296807af7725d0e417ee06591fcc1f230ed7f000282e068 0x5e06b902cc1aec269972cec100db63505e281a3a081a70067e4283a07a8c282b07bf81a69241a6d003b19520106cd03a995201c65db3b0428af06ab41aa8002bf00a29428a60afb82b350ab0ac06b97ecc8424100cb6350721f6cec1dc9fb3b05306990690007fa42bef07ff42c3706ff02fc85d8c2810798000adc428b00a2bc29e80adc81f3a07cf01f3d3770adbc8942bed0b088287e0ad802c353280acb42baf0a7c01fbe0acb82be10aec06f02b384630aec428a50aef41fa407c947b01fb00768ff594c24100185a0a3ec40adbc28ae0a2b429e6077c8f901f3807ce41f3b0a1b82d0dd41c27009762304888025d90c107e9418f60a8fc2bfe0af944f1c1ec3240bb12d43f0aeac29ec076f04d82c2f0a3903bc1df10643200e307795b841f7807e800dcb98690418edb9876390428250acb8032e60410ecb9580438419f05c1bee0a0ac5c1594287c0ae9a62d8ca8107ad4306c9d28ee61d0a414a0002bf60aef428730aeec7901ba538b12e2ff42b984b62b041dc4d42c03b2d9201a7ecb6a041fec172b9863190418f66e50679c197b068c325b6cec1068c019fd068cc1af9b98653905bbfed4c4241b953109041a6b87c953a04006af4bb83b259201) (cond (Nat.blt j 45) 0x692e14e810818eb2262215f928b142aa03000abe028390eb8748048b8ec95a05d25486811c80a9f001b1547321a042c3f002c3b0ae8c1fa300c9755041ce127594842410a4db7254ca414c2a765772e54a41849521a040188d079818b23d8d8e4111390a54108041d65547621a042c3307dec282c075321807f594ca410002e1d08174b321a0402e5d0010ab91d25886811e8202c36cb3d62b0721f58ac1a7ecb3a041aad1ed0018a500d63250505cc8281fd62109042a104201849621a040068342962442a82c33061c028af07ad83b6d8e011260639b72594241282bb40a3ccee82bb543c0b19428e10aec81fb674b932a042b6f0ae887f82b700a9d42bf11b084b932a044fc2bf100b8733042a360afc4fb0286200dcb87041de20b0802ba022b54b932a042c2507d8c7ec1aef0afef65fd8ec1754932b072f65d681002ba607aa82b7a0afa4006cf03fb261d82410760a2ec28e80ade02be707aa261f2cec1079db2cc84241581aec0b1ac00a4c96702ba1742861783fc3b2e4e010add01c2b0a1a06b568828b9b932109042be2064c43b219201743b24ca0107bc0032a19c10a7981ff40633c20acf42c3207dc52f4025b0a1b0f9819290b19003b2d901 0x11a30854208046981ab51280ec1b6134240258c941dc9632906e588424106c9019a4061d01b3a126070809dee6194a41067ec18a806bb3ed484241b952109041b3386c952a041b3306dc4017b1a11cbc4b92d9484241db6542907ed950a41dc65439046ec1b2d06ce01ab206cb87fc9b82caaa7ec65a041fa006280006fcb72594a41db5210904187c002c390a5e029e40b0f0193b0aac02c3a4ae0a08828240a09429380649029e50a4f43b0258c8601578067845d09ac2cb00a5941f7e0b1a42966060d4ef02ca8761ce58ac1dc973290429390a0cc1f7f0a5949a8287c739621a0428330a83108042b3707ef8010c40010084310042ab623a00b87230612cc86810b298f0a18c1e32df58ac1cb9d62b041c003594941070064c03b2dce0127774b920a0693b2ce810a1c81afa754b63b05cee54a81fec9209043a9042012360b1c88875c92b0692d486810619f2d758ac122d002a36069d878c2c6e0a9f4fc001d4c0011028694260aaae1ee54a8106bc04521960b048bc18626220120af06184d063d14063cc2aa822edc953090588000073212042c340b73218042cbe4803fb58c10a0b018ef0a090292d6f8242c652c1fad0a8b5400a75340614e58ac1))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x42a213f0975c63b043a9d4a0106cf471fc218430a042a60860198c752a0662d4ca812e5722a9edc7a049c02c3f402c3e0aff8000a9842042c6c0b1c46017e82cab0b3ac2c3f0b3b16a07e5189df41fbc1f40670b0982c660a984080419c2c6a0adb0021d008100854020478cc0b1b42c6ffea9769042a790afdff72d8a41fdcb6590419ba322754b60b05d2d882810a7c652d94a810b1a3f7188241975c62b041b22521b60b07d9484241260077ac02b1077f372dcca4184b731a047782c6f94b752a041ebe0acd403b595410a68bfb54824184b721a072df54ac10018e984b521a07fb594a4107ade92dd4e811a12d88681537621a0772d88241361317620a040db6210907fb588641985b62b041e82c3da8ecb5a0400b0c82d650e55b35b70043214042c6707fc42ca60b29c2bfb0b2a01844bc2c74067ec4c02c3d1ee0689819fd1321f25640adf02cf10a69829a7067b0a842c36072e43dc2cef381c2b0a6ac0372d9411b41af854b63b042a6106010ac98021504811418b7dcb65290429b00b3802c340ae0b0d771884241985c62b0400052105042c320b4a429ac987cb5b042b74dcb5209042965987b52b042d310029f80a1dc29a006ecc68ee6108241 (cond (Nat.blt j 48) 0x44cc2d7b0b1ec2b6f0ad8403725d4133e003b72520122e073a8ab0032e508100ca977042aff0a9a0032e60012b80a1a02f81abe0a8842c270790032105042d23b832109042b6238cd6a1fb1ac1a8edc7a041e7e2e613928226d32d268401b81bc0087a899c1b81b4006107ff4032d8cc10610621bdec6fd3b057dc18818c193d37b06b1c1f3f541e3185b721a042ca2066af1d34cac10a98518057f26171d2c14c00b30b1e02c793250a3895d06dc19380a0cb7d32b0405419680053213042c82a610b1941b75249842da2066fd0ba5d6d8ec11020670b2c82cb70b2e4023a06006198b732a04bfc1a25142cb70aedc29e30b0fc3e82c66342ca0326002c3fdcbf63b04c86d82c133e002c7d0aefc2c760a6f42cb20b0ec3d802953cb07faf2db58ec1406ad1975c32b069d70cac141898b642a041978082c780aee829b80d7ac2cad0b1bc2c712fa002cad0aeb429b90854218057a42c3b98c754a04be42c74c75d32b055841925002c645c2ca2102ca7fdcb639042ca8002cb430384b632a0490b1840cb6dc3b041fbdcb6d53b0770c8424117c5fc5b7987c32b04021c848132d2662d94a81011e08803aa086011402232ee0b59029e007f982bec0abdc2d27 0x1373061d07f42cf23a4753962b06931d4e81081c211b31e53bf0a7e40a75b62b042cf30b4b4ecb1d758ac11f60098c2d7106cc002e61d4100b98570402e60dc13230ec983805e9829b40aaf43b2606017db942d760b6d42db667398b321a041aff2be984b53b04b8802d4c9c106fc098c89c1bee06ed42ca32f10e87418042aae0fe8748042b6b0af843a10860100fea84041bb284a973a0500678aea194a411c32fc2b0070943aa5d20106ccc00aec41bf10b6bee5d50e41dca9329042b7a875a93b04c1b50029ec0ec65380612994e810e8653804adca6529041bae0aea41bb7c65db2b065d2c86c106ec7f6c84241004b84e212a54a8106e940b96532904406e84283e000325d9412e9137131db65329042cf40b6a805c2d391e70693c89080ecb628041bb20b19c2b31101bb1007621206e5c842410ea06f80b900072ae1ea4ca81072cb2a76cec1001aec0a0c41d87b82a2f06b0a89019e262d664dcb3209050b01b0e925d2ccac16330a9f41e02b750b2dc2ca167023725d4e4136106ec02cf42f6a75b32b042cb70ad942ca30b2f81afabf2de81065bb2dbf4ec1002db90a8d4283c33906b98ab41a3f2f20a8a029fd0b1842c2e0b1e42b6c0a9e25d2d8ec1)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x1a5b742a042cb63aa3f70214acc6c1282ca2071ac4bc2ab40b4c021504201417630a04412f0ea9828060add06810b59ce90007bc84b4e8c70b5982d6c0b5b400ade42d0bf9fa829f80a6f6165d0a81982b31b042aac0b0e81c610a0d42d280aecd49d8c681a8c752a0771d50e4101c0b1802bf436a0b30adc82b2506c9c1ae90b7a0286a0a6c029b20ab98cb17b41b700b2e4ed843a706e90de02e70002b82b72682de60ac941b340b1a018210ac901ae80b0f42de763b0a6bc29b10ab957b02c3f060ac1b6f0b2e0e0b6d429e80b2a034280b89840acfc2d260a39828b4142a624747e4081fe33a60b69c2ea8070d419e20051800b6b02c2b5620b19004250b88c2b3c0b48c025d4c417e0142b7807efc2c65421530b052ac20b8f99a48c08bc2d7e0b4a42cf6538002da7549632a042d7c42500df82e6700b85310420b8e9abc2a390b9fc2d7e167070b006647fd00b93240429e236b00b9520042d7b1bc002da70b79c2de86a4066d4e942da12f53fb53d0a2994f82b320b5882bf70aaf02cb40aaec2cba14eec1f2636e135060981feb13608de42e280b6907cc8884f44c46ac00adb802dd50011908c2d4c86017f7003b8eb43aa106010b59c02a1098137e 0x106cf42cb20b8f028be0a8902b3a3a06610b2d01d4ffd10b4b428a93fb0aab42ee43ec00bc02dfe0af0b03b350cb900edb64804bdc2b2507f9c1bb242a0b4acdc03fcbd96dd7817cc28a7202be5082bf9641b3c4a423107dec60a8a42afa0b6c42cee0036c02a60881068702dec741fa406d8418a406cfc007cf4698c542a0430854308042af50abcc2ce90b7a42cf507e841b3e062841b3c00183a068c019f3074c82baa1880b6c81d34436061941b33001de4060bc2a3d98b542a042af20b5b81838068b819f100ecb54041d2f0d95428042ba60709c03a9d50100dc95706a7b2d681060f82dab06bd50bc006ed41bb406e901c76071d02d29b65321904292f0afc82bf50e853280428f985a963a0406f93f0181bb0071c01c370b494292c0afc83a150a0185a974a06e5d0864106e943a1d0a0100b802aee07ec01f733f30b3d01c762f24610c40af8bf72d864112f06c911b108c1f630e72bb1240a7c52169001db27fd2ba062c419a45b3501d31002bab2063365ae2b957d0a1a42a6082013e0ad8c68182b430a042db10fea828041f6806c9418bf06c8c0062ac28e8065f951d8c6815ac074a860028ad071ba96d8ca8117ca85b32b0418a70b2ad6a42dab) (cond (Nat.blt j 52) 0x4cd8ebc02cc8541073a03e29bb2ce81072b01d6c2ff3201c50148ee54c8641072b21ea54e8100cdee594c641101a36072b41cac2fc077e80077cd9bc1c27072c42ae6335dca6539043a195201072cc006d06fc41b800a6881bf846006480688be82b3b32c067cc2d616290768019fd075dd888707e9d2ec1f730b7b92c5090193e067fc9068843101fab132002bfa0ae8029a106fdd0fc18ff1a12f917c0ace819f20b5802c6b075fc2cfe1f307390294a102ded07f0b7f0cad8a019fc075d98841fa64ba07dc92c108c193d067f88068829d2d4ec1cb6fd5b041fa812f002e200d8955aa12dd4a810b7f51b01fb70a1f12e07801939064f00067dc1d71842b31b057ed2d02db807e812a82be2064df72d4c241064e65d2d4ec11bc0a8d81fbd001de30a1881dbd0aef806a30abec2de8282db40a6acdcc69c2df20b399d6a612810b4d50a41f260b284be401d50dc1070b42d603bb36706fad0cc2b760b1d91ac2bee0c2df70b7d4273417233242b2ed06906b001bba1000b0801801b6307ecdd52d8ac1428011804b81fab062ad0ec187f0b6bc7913dc73219042ee6985c73b04d882cec4250aecc7981fa17b007f940082e3b0ade849c1ba90ade41b7b 0x1001c2f3f20b6d02c7e0768429a60bbf829bf74a963a042da7001c3e3204250a6848f8fac2ba03fe0704a50b5918c98ec2ce267d0085436042da567b4ba2380b3899b59f85e41eed074a42ce7206f830a2f13b02ce30b0b01feb069ec28e54fe4b507fd428310b3066d01ef95730b7cc7bae9d4c6416271b50b7d82e30017ac2aa107fb4408d1f90b407b0b60b74800b8bc3852cc2e2e98c742a041baf628002dec1f8542b60b041fe54f9067c41fe8001e3e062a43b2602013b7172182e2a0ea9728042cf90b1c82e21dc7521904207eb41fe543e4ac43f06ea428be6220028b14e10b2e01fe098b650a041a6f0a2e53c81fe90a09419a807bb559c2be15fc0020a2bd2fc1fbe069b81f790a2e02e3a0b7f8007ea42a7543a0b7f400ba902be31700b0bc2be23e96aa0b5d91cc06317ae082be20b4942cfa0bd00ce02e66070943dc3e0fec4070b0cf06c98c42b6e0a51e00b3061fc2df20b5d029c2982c2e3b91686200c2a07a82e370a9c82c6274b632a053b0007fb41baa065901ba8012078c4187c0aecc20a6c916c0073a44d8c801ce7072b82d7c0b1f42b6b0b1982cbc0a78029ec072bc70abc423c4842a6e4fd367364018ddedea12ccac10b98e1298ca81)))))) (cond (Nat.blt j 79) (cond (Nat.blt j 66) (cond (Nat.blt j 59) (cond (Nat.blt j 56) (cond (Nat.blt j 54) 0x41efd2a4067901bafb74d62b045a41ffb0c2ea553807b881f6907ae81f780b9a6dcb546c14fb28056b00e65350425b8559950842ea80ba8c293b0019f200653070440b9a02ea14f73ff5418829b3064eed4b586c1a4cb52a0400a4a76dd4864166da4cb72a042c2fb72d61b041f3a0a6b402350ba982ea70b9807c01a3006ab42e790b1b02e336ea5fd068e2932d4e81002e38428731a0428f95290b9d82c690a0c432320ba8c2ea40b8f65d6d86c106aa400b9fc283b07baff994c641102e3b094a16a42e79636002e7d0a0e5982dd7586c10b8ac29a407cc400a4a772dcc6410b9c0fb82e2b0b294214c82010b3dc30a19828310a0f8a428310a0403e30a1bc80b8c000abe41fa526c0b4d82de10a282ea1d8a41ba87639042b7907eb82de6075ac2ba6070d82d67063c02802f7906106390edc02590d417cde04dc02e611c143a301c6b4320a6b82bad0b6ccb0b8c42a610e0122307ffc2e6e0afd028200bc8c2c6c0c74b20a942080428323bc0a0f402200b9c42e720b9cc6ec2c7e0b7f02f88a0acc2e640b0ddccad86c10b7f55e54cad82c16b30ecb538041ff6012f0282746f065f84912dd4982e2b063ec1e7594b532a07fb5946413bd0a3a949c00b8b44 (cond (Nat.blt j 55) 0x10bac8006d841b240e09c2cbb00a97540420bac0aac1a76174069d44cc00bb845a2a7b6d681066841a730029ee1c2a614e010bfa02c20065e02e7c543761b041a700a0c2a6d50a81069842e7f0a9210804197d92b531a040067ed18d50b7a42d2d528430a042d740a2c82fad0a2cc2df60718428e20a2dc29f2952b61b0429f40a7b429f3009f02ea70a9f89e828760b5c428b40a1dc2e290bde82d720a8e42d750b8d42e325280b8e02e3973507dc530f643c3d4814a59ec1829954b62b043e01f99ee932e0a81064d81cae06fc82a22296c82c790ba8819f90bba019767840a7b951d8428127b1ae6150a410b79c00c0214c9010bee81da7065a990019f14392c2de00a95408050d9520842810aceae0b586c102a32dd6810badc2fb4674434548732a042dba0029776bc00854220419b985a984a0429f400a98560570b1f41ae60768c187a0a29828760a1ac287906106b81e0b9cc2de40bae59942eb7002d220b6d4aa81d7b184567073882c7e0b99426b8066d829f242e5404f6668101bea066d418ea0b9c41aa813b0badc1db12790bad6dcb4c6c15243c0067c42ea853b07b94292b067d13d08d652d8ca81001921071e429ed429413c9991994e0bac4286d 0x10a6e120ea83280490b7d85081b3f0a48c2db70bbc81feb0b3a82f240bb95b90a882f370bce400a3b428e60bbb02ce998cb74a0429ec0a28c2db507cd42fe60b6d81c710ec9428040069972fb596810c2f3427d0bb801d3d07f981ca00a3f81c676aa0b6caa32d4e81002ded0a3d42d660bbf42ce30bbac28e006ce000b9a02db80b5982db30a5942deb082ebd6a60c2da2069841c23001fe20c28fa0b7b028be0b7b82ee40bff4287c01a91bc82da00b698047f07f8028f80a8ce4cad86c10a38828bb0a68c32a4ca010a1c42ee0a9d753a041a370a1dc29a30c94308042ff70a6842de80003b6a0010bc9428e1a8d754a041a370a5fdbaaa3b5d2810bac8297c07ee02a2b0028ff0a3884c029bf4763462610bc8828bedc7421905abc1a3400c7545042cb400cb7560403b2a081069c42da80b5802c2e0baa8382f069fc19a6004068c020b6f460a2b81b260a3a82eb94690b8b4c8c2c2b002da606fc42d3e00ca754042c2b0e0b42ea706d9c0082da40a1bc2d3c1390b0a82ea606d981a7b0e0b01a7c002db90828aa06c8850bad44d42e290b09c00a6a02caca9cb75a042d310b2f42c2506c982ea3017882ca9068a55886084c82c260b0902d380b8982da0)) (cond (Nat.blt j 57) 0x4386a0b2a82e3b079ac1e6c0b8e4193f1c1e28075a82ebb008742405ab6ea5d0e41077c01dec077a41da9002af9075bd6dc03b2d8c10b2c5f8d2882eb707ffc293977f0b7d0f072ad4801a760aaccbe11c019ab063c01b6977807bd81e79079c81deb00d5323042c376260b4f428fc06dc829e10a4d47b0a579102eaf0b7fc2dad0b6dc1db10b8d82ca53690b2d42f21078e8325d0a011fa0abc02a25db754390400e0d42df30bcb82f600c1c7e0bdc82f730ba881e395ba752b31b041e36002f6972dca81a8cb72a042a721e31f40a4a829ff0afbadd7592c10256dd0a8138292507f1f192b741a04021d48011e80b99c79c2c79013b9e889f5cd43610c20173d00d874407fb61da413c2ba40a3c02b28103082e251c2e230b5f000b7b82dbe0a2e5cf828b70029231710628c34b773d0a2d829ba1028b87350b7b402029280bcc07896d11ac1cb1001c6d0bd88ea02e6517d0b1c400b3d0306b0741c00e1902f2416a202efb0bcb429250bd8057390b3cea6dd0a815aa0a6fc1ca4adcc6810f50b8d42968317650a04287d001a6e5b692b631a06a6d8ca8106d001ae406d8428bf0a2f01aeb0a3841aec0029af7395bf0b3fc2db60a2f960acdc2efc06db81aea (cond (Nat.blt j 58) 0x10aea01ab27b97ba0b9bc006eac1bb50a4fc1fa706ee01bb77230b8e81e6707a8372594e41079f5a9c00b2f070b9d82e370b7c02e740bae067b3063dc2ee75ee076a840afd46d81da60b8942ef77ed5365210a0fc308aa829761f207aac2e38079941e7e07ae81e7c0a3d41e73001e7c079e08ec2e37079e818203a9001e62720065e42e362a8079dc01ff56a7b55e81fe0e1a8ee41eed07985bfc2a7a0b8d7725cc641079d404f416b13f002e3a0b7c8567e0d7a018f1b975429041d770778428eb002a6b1fa7b00b8cc28ea075d8f078f1be81ea07ab06b84387e0b2f82e6f3b40b9b42a750b8d6ea5cc641001935063b02c6d0bcecb0b898424d0b7ee5fb6da811ab0e9742804006df0500a97650428e4ba97539041dfb2c1e6c22d0ca7528041db40a68c2b22079ec2e670e1d800af901db71a5075d49e429650b7d0d6b9079e81e77077f43875077e42e66076d81df6001ab7082be3076d86909e029640b7cc1e75078c819690028bf6ef0e1cc2e640b9890075ccc0bb90000db76504036d8cc11802dd95c100b9751042a2f079d81db0077d41df2081e6322406ac5ba8386e0b8fc2e3d2c1d6e1c2ebf000215090107ac42cac079b803c9fdb7539042bfa1b6 0x41e7b5660e3a03218ca010ad980ba9631904383687c963a056a038e4078f81e61001a6e06fc431d8c6010e0cc90b9b01e37078d82e6b00e874204ba4292e0aeb81c7f0838ec07a941e60079cc1e7407ee838e10ad801e3e07ef14b41bfb52f52e064079e000fec7480403fb1d0100fec86040321d001c8fe74a04000db62304183f07bc4f9c38e407bc02eb5078a01df5101eec0b6f01e6b0b986ea5886410a8f213258a810ba84042107f80325952010ca6548041bef06fb9482ea594e41a65ed3b04321952010799038b10fc8748041ded077c81def002eaa0b9ac2e77682ea8079a9f9c19640bbecd7f30042102041972060853d55ac6f82fff065a93ccacc6fc1ea66e9532177298c641ca6db3b041bba07ef02e6907bcc1e760b8d42d230ade46fc1c6a0b2a41fa51e584a652a04087eca6a043b29960100eca64042e300b3f8abc02e99441ba654190402a594814b40adc06dc6f06e82ca1001db20dab08a95d42a367e007ebc387507be01e6c72a0b980293d0b9853d02da60adbcddc96519041bee7e07be0e1ac00afec6f01dac0b8ac2efd7f37651e753c5271e60a1941f31141e6a7280a3f5da02e3e0ec9548041e6adc95319053c612a54e81))) (cond (Nat.blt j 62) (cond (Nat.blt j 60) 0x42b2616f0e5ec00e0b49cc4f41bfb7f30a6dc28fd0bffc2a360a7e400b20e5b01f82ef1501e3b302fa8061f930a3c020bad829a32670bbb00078b839d4e49c4186307eec32a552010c29b10e4d5ec41f3a0619c1c620a3e02c280a7b029b02687b0fdb5309041ba2002f241c1c36061941c600b7e029ea0b8b030ec0f00aefc2f22b74d53b05bfd09c1ba006e8c00bb981e7d26b07ad81f2700db31304283500a9633041f3bca6ed3b041e7206e001eeb06dc02efc0bb902efa0c00a1ac19e7002f7c1dc0c963280447e30e776e7e65a52640aa8eea54c6410a5e819360bba3fb54c6416ff06df01b3c0bbb81c6f060e429bf00a8c2aaf0baf2ea5946410b00aa0a9b41c67060e418370e39000ae07ab42eba7692a1019b0183d066f4186c5605b653e2fe5eea18c641309077ed498187e066b4386948036cc8c15694ffb4c8641078c81ea80a5d81ea907ca41f7300b96430438f506607ffc18ad93b4ec1078c723fada81078c41e32feb3219042cef078d2997acec1002b7b0b9e82e7940be02bbc441e646fe00c7654049c031d4ca010038f8061cc2e770a5901e620ada429655750b59052480e0f803261841ba63219042b6a87ca63a0438ea0032a58e01 (cond (Nat.blt j 61) 0x42c3a0086422042a3207dd418a507cc41ba30adaa972d92815e8001e7a0afbd7e42dbc0e4b82fa00b7f56fc38ab6f76270e18086b9060d019b6060d41cb04e847a854c63b047841dac0b3ec032e15011bb060dc2a321039260bb929321ce81a4cb63a046e07d42ae66bd1bb0ae9407680bbfa572dce810e1002b370b9801ca907d981a3d0a9c82a2e0a9a42cf40e4f42efc0a8b42a680bdb82a3c0029b300a8765046c4488032dd9410b7e02fe40a1e02eae441e705327fc5fd0b6c81864061b42ef4062bc2fb80bcc018a0062c4eb050bc842f350bbe02eb10b2d82da50abbc38230729823c2b340acd42e3d00383b2a10e1e4f882060c8d0b8f81c290a7d4382506fd0292b077942a6416201ee42af30bbdc29f40bbe0287597cb63a04186b0be9400bccc29e80bad42ef80b68ea5ed8ec10bff81cbe0728480bccc60e0dc9f420b0d429fd12f131002ae9082f2c0b8e82aef2290bcc02ef80bcb818680aaa40060ac182c0aa9c1c230bcb42bec0bcbc036dd4c11350aba8591fe829240a7ac2b770a89c2ae80a6dc2ae9a94d63b042ae00050aca8ab01b61172c9edb5a044c81bed0029b70e4ec2c2e06fa42ae3076e9ebc18270cb6538042aa10ee9d50e41 0x41ff50a0ac28f15fa073a17f17edec02866002f6a07ce01f71fdb5219041f080e0de9320ca81a4c963a0693254e81c8edb3a05898af039a80b6f02da587c965a061bb6ce815f20a08cb80007feb29f6d6c166f0e5e0c940065b02dea3b2067ffed9506416300a9f81fa0620d97fb6b07b27edac1073a0286a0e6d800e58403fb2101a4c862a042bfc019c0e0e6f039720b9882c680b1a428b70ba8028a60a1f81d3a0a29018a7081eb00b0942df20e5902c780b8cd7d428e10bde838e16297fb0acd42f6163d0b8e018ae0b8e9d842f396c393e001e7e5a9062cc1a300e58c2c7307ae42d785e77670608418b77730a2f82e370739c28b73018bf061a43b81a3f5e00b8c82e330fa874804396956dca8ed6b043984b31b05ec41d03f41faf07ee02f350e4e81fb918800032610810b8d0032190010bcc839370fec6480693194a81a4cb62a07197b4ec107ea41fa80018b20a1e439ab0a2b400b6d82bff5fd0e6cc38ed0e2e42f6d5fe1f40bcd02a54ca01241e7112a0629819ea0e4d9b8439ba5f71528c38680b0fc0261514114021d04810a8d82ff80e5a801d0c441062a02ebf0f306ee42ea10bd942d20001e7906a0e6942e210629c282d07ccc2b6c003863)) (cond (Nat.blt j 64) (cond (Nat.blt j 63) 0x10e28030030bfa83879062941ab50e5e82af61b53a872807fa42b7b3aa0aef4025d4881072e8387e075b4000b97340429a60b4d02d39078edcc5ccc2e5d4a0107980e982c240039260e7fc392e0e0c1fb43a3007fc4608192106ffc1cef0b9b41d6a0e5d40987631904025d8c417eb0b4d039740e5d8025d0841062f41e7e073bc39bc06cb9984007f98283707906fe90f00190c4c1063ec03258dc106af5f9f724c42410bf9418b90039600a8bc1ee75fc0b880392907ba1ae8ee81fed0b8a03b6e4a010b0f4387d0bff438290e19ee618864107bc01f038fb796bccac2c6407cb02c760bd8c2c650b9d43b660e010aafc2df60a3d2e60c86416be141ee62f20b70ed9748042f760b4c02f740b9b42e6e0bdedefc18f30ada41f610e3ec2e760a0b5882e6194641542de90a3e028356330a2e41d2c0e88439760aec028a60a0b8287f07ef039b3a5c874a040726063dc18a1126069dc1a2322b064999c19d418a236c5f83b80e6d42e6a0b9ac39a23bb0a5f42e730affea7b6da810e69144039a80b1f82c7f075c060788039b20a0ac397300ca84004362f6752028350a0addac283067c00a765404cc439a40029bf0b78c2cb90a0b97e5da41cbd0a0a7f7258e41 0x10af85eb8f9828250abe82e2b077f82d78062bc3a2e078ed524842810039650b3cc20e8a41cf70a8dc2bf7002d7507dc418ac12d0a0e41e38066949c439b700a972406e5f4cac101e06ad8b9c183d060a46902cef0b5c81f6e0e6d039b5062a4187d06689dcc1e350e7d42836065dc4076f41b2e0c39f2072f80342de1382e6b076842e2c1418270aec4282b0a7c44064ec1d362e6060f018280a5e02cee0b5c439b30e89c18fb061f01cbd074b5d2548281526310a040070d81d2607f902ea407ed429e2064f0396b0e19c39b00e5b02c260a2f82bfd003a357e7062f82ae42e20e28838a77f70e3a41c354b762f06da81d28074c828380a0c428b51e1a42b31b042df67e50e2d839260a2edfc002a509810e4cc2aef0afb099dfc01e2eb9d654a06df595281b8d654a042ee506fa01bba073a42d682e5f2e4a810e2d4025d080100293c0b38c1ab8002db40e1b42e3e0b7fc20e8c42d2c3370e8b000b7f0ce4d0e1d8ae03878a87c96b04387c07c89da81c2a06cfc1977064b01cfd3a10a6cc2826c96d31b0463650954308042e360e0e039280ab906e42da872c0aee82b7f3a30af842c2c3ae1e0073fee17592c106efc1bb1073802d3f00cb976065f2e5681) (cond (Nat.blt j 65) 0x41cf218286406a174143a3f0e69c19e1781e27741d28849531a0693254a81c95ed3b0400b9c5bf039af7bc029cad86c1972b61b0402a5c981064c8ac0383b442ca40090b9b1ed039aa1038610addc39f10e7fc1ce97b72b71c2c6b00a97340439790a931080438380adfc2ca10039f30bbac2c6a0e1b82bba0adb41caba4b832a043a24069bb2e358ec10b1a43a2b547310a042dec7b10b7c2152e4ec1003a2e0e5d819b00b5d81da4302ee61c2c650b6b438690ada029bf072983a20079c41a6a0b1983a212e7a4b932a0418b8cb9e65b057a4386aa7edc5a042aa5a4c532a0418aec53d61b041e730b1d800e68839f1062f039e706c8819b2066d4197cb92d61b06e4b546c10e7e030e7e420e0883a2306c883a24002f6a075f039a3061902f220a7fcba08e82c72002a21072b42a220a8c400e0b802e5d5410bbe0397c0e7ac1d7906bf039a0065d819780e1e01ca597b653a06e5f54ec1072982977001a2f07cb01af906be8283b6a207bccc77c065b418f706bb41aeba4c962a0692e60a81241aa30beb83861081c62074c82eb00e5e03977001d341038ae7a14e306dd818af066b84c4283d0a9cc39630a7a87b42afd0e5842e237fe2aea87d65b04aec2cad 0x10a9b438fe065e439a0065e818630e28d1073dc2c3c0b7b8df100bdd40067b002a108810b6fca42190690ad86c1dca42190439200fca98804392f0bdf82ff506dbc392b0b6e02d390779c2bab07d84387d00feca60402a5088100a9420058c96b81e02c2f073a8a8c1f2ac63d62b050ad8c681a97c63b04250c8201066c41d270973108042bae0bda9feccf40067b439ee0e4d9ca407ec066f419671ec06ba419ec065a292d8ca81077fc19a70efa4b983a044d81c22067ac182863a0e6d19a9bedfc850aef2a1f18ec10adb439b1067f81ce40a8e830e1dc1b620b8d83a270e7981920065aa1525cec10a6e8da02f610e4c5c9039e90b6e83a7e0eba0392f7ec2ec0720b2e019400bc8838fb0b2841aa60ae91e7f4062e9fec1eb432a0b2dccac00e6d42d63501cfe0b2a42b7b0afc182c2f210ae8dfcc3a3b197d5f9c1eba0e8a4036dcd410e28c1ce00b2d587f9b32d61b043a61327a4cb32a042e223270a4ac2e2632152cc6c1003a640e6b019e60b6b01e2c142de30e1fc3a370a7d418660b2c41ea70b98038a20aafa92d4ca810e9872d798ec1a7edb5a04bf8bf400e6e818f40e7fd9067b418f70c1ea00e8f428a1074a451000e1a839fa0e6e418f3)))) (cond (Nat.blt j 72) (cond (Nat.blt j 69) (cond (Nat.blt j 67) 0x1849752a0418be0bec80071c01fe80b4f019f40e2b838af082a2a0aae03a37066ec2fe80e1b42c69074cc18bd0b8a82fb106c0019b80e0f82ea40b1a01d32002eef42c0abb5dc81a84001835365067fc2cf9077b42cf8079a01d6d06f801be20afd401d0c4c1066d42cec001d6906cf03aed071ac1fe3067bc1d2b0e2a43af00e2a80321d5010b18c3aed5ed074b655358ac10b88c3ae7001a6d0eba039390e2e038320e2941ba9060d838b64630b8dc39a4081830068841b39068c01fe0067b000b2d019f9357f41e6354a973a0428a40b3982cbd002cc3a7906ea80260c84130393506e9440e2d418e0060c839ef066b02067f55581dfd0e0ac3961005c42ba2066b02e78083a2906cd1ca0182b001fba07d845d81f2800f068a41d7a849432a042b7f1c1de00e8981fb80b4b019e4068a81cff06b8cc342c230a9e4392a0e4e803b2a4410669039600669438ae7e400ec9730578490e6a803aa5dc1b94d62b043aba643aad0e5ac029508810b2a00070e819ec060881aff074e01b2b0c007eb41b700039290addc18b306de439670ead83070e160e7f81ffc1b8ca4d32b042ffe0b3d029c39a3001db60e7f01fae0b48819ba068801ab900ca844040329d101 (cond (Nat.blt j 68) 0x4037295c13661838e1068c81cef101e2307dd81a3954cb63a0403b1d5010a2940076f81cbeecfdb5a0428a3001dbd0edd01f30075b81ce7076f329758ec10e0801ce900a9533042cf20ace400e1d038720e1d82eab0eca0387d0b2841d6b0baf41fa80e6d039be0b0c02c7f00b0b8c42db2082fea0e3d82feb0e3e019e5067f800bad81d69067f81fa60baa45009854306a171d2c10b3982d290e6bd4a50c2810039be0ed8cd903b6a0b3a038320b3ac1db30738400098433041a240b1cc18e60e5e818e70e6841f7f07de81fa00e6d83af106fa439a80b3881e7b0eda03b61001a670aef9306d901d7d101dff0e9941ff70688c1a69082cec0678850678db0e5fc39796120018f90e6b438ef0ebf070e5a0032a1d410ead039e90e8bc18ac0afa41e81d600b2942e373e50790bef80071f01a2e06db419bf0b421080418f6066fd70e3b03ab210396502ea1d0a4107fb41bb20039690aedc1bb9301b3d2c39a70ebd83828241a2506e883a3e077e01dfa077ec50e39c38e50b2f42fb907aac30a0f08dc38b70b1c438750e19c2ff0a87b53b0429ee0a0a88e02ee90789401f60a488ac994b4c6c10bb9c19230788c05f7b95d62b040358c8010aef0ab92a02ee4 0x1069b420b3bd0bc38600e0a039f90e4c81a22078a82b2c0b3c82d7f0b3c0ff02cf10b3fc2ce90e7f41fe70019ad0b3b439fc0ca8208041fe5829430a0403200e4c02ceb067d02ca40e0902b2b069e81eaa0e7d41a740b3c41db10eaa83b21069a41a6e069a838fa0039ac0e6fc3af9075c820b0b839310a7e42ded001da4069ac2e7b1002a610410e9e829f8064b03b220b4a41fe00adc039f60669c2ce87bc4280b5ac38210b1f839f10e9cc3a2114290c42010ebcc00b9a038220e7c81fbe062e82cef4260a9e02c79a8b732a042d230b4980741a6007ef029f40e7c819a30b391ee018f40b5d02ca30b1c839ed429310a0439fc011e02d27201a670bcd42e390c39b70e6d028620e6ec207ad42f780a4d818740ecac2c265400e7d43b7a2f70ee84eb81eb30bff01c225039ef00387f0b2ac38a4143b380e4a430bba01d7b0a4ee9d7592c12e80bdd41a3b0e7ccde41eb30aea03b790e7e0db4d0028350e49438eb0e3b4bcc2d361f5067d028f4a85b74b042d2c66b003924068d83922069882ea34af0e5d428f266a0b4d02d2b002f390a0ac2935066ed3068c01d7b068e42da50b2a00321d8413038792c2f700e7b8dd13a81eae0ae8c3b6952010edcc39f2)) (cond (Nat.blt j 70) 0x42961b63d51b042bf3279068f85a83ae947006acc28be0e1e83a61002d29061a02d7706adc2b6900ca742042dab0a1e039662b7068a01a6b0e1e03a3f0e3f41ae10ad942cf9075f81aa60e4fe131d4e81002f7f9754219046079f418bd4e9071c040c2fbb0e3a438e70e3ac2f7807e8828750b9c02de9066fb65d086410b5c83b7c0b69c38f10b290393d0e3ac00a290297c0a4e41c70001ae4ba74319042937071b8006aa81e7b330066f02b310b3c4296e079e452600eda7580438fa52f0c2d383220ec752804cd01f7b0e3f03927014ac29660a5a8297732a0becc40e38c3b750e3a804e00c3b740e59438e90e38a172592810bec42be20a5d428b40a58000e58838bc0a4fc2be10039b70e7d838a2070c839b600da977042ea70720b18c1aa906adc2b29068d4a073c01aa20076312042ebe066d8cb148c3a250a5914942d2a0e7e871438320e4f82c650e0d02d300e5803aa54a0100b7433043b6d062ec29380e4f4caea572d2c1175002efb66e0b4b41e839f23270bcf4193816a079e1298ca53caa2dd4a81078c42d33004d48e20a5cc6810b3bc2d31001e67383b7c4a2062d439f60e4e03b65182cba0e4c039fb229143936076a8be01a71068f41a6b (cond (Nat.blt j 71) 0x10b4d8397e6e02000e5e8bed38029202bb2bc0039380e4a81b280e2cc3941f6e0aae81abb07bac19e907ba81ee9001eba0ec8028b20b8981abe0aff039780e5e440b4cc39370e4a4321cc2010bbb038b10abcc01d4c08106a8c1ae301ae81dfa974d62b06a1758ac13ba0a6a820e2b4196e0e9d0393206cac39760b2f02d680afe82d350e6f800e2b41ab447c067882aee0ac9039230e5d40342f636b60a6d8bc01b300adb0707acc1df6364974d63b042dfe06bf04064803a7f0e58c53b70b4e82da80ade91e82cb90b6f439780e2ac2d670e2a83a710e4bc2b770e5cc1ab8067b4397184ca73a06e9cc86410018ef063b81ca20e3e438fd0819f00b6943baf0b2d82dba0e4902cb70e5c038fe0038730ba841ab80e4e00074b41abf07ac029a30bc0b1b019f1078c6e5b58ec107ab41eaeb96db3b04d9c2cfe00ed635042f7c0a6d8197727b972d31b0438a2a72b31b0439690e2803a3a0efe1507ad4392b4e3509c15802d693334cd982d3d0e4b83939001876283bbc4e2063d439780e4e01fac0e4ac506ae41eaa07ad0cfc2e7a0ed6548041e610acfd2e4036d95c10a5ec1eb507ad01eb307ce4b9ad974c6c10a3a029b0001ea30c1a3c0b9d81aed2c287b 0x1241a6e0b3903c385e40042103043073942da70ea802d770ead838fdeb65309043a2b071b01f7607bd42a690eae40069a43ab8221db94109043a290097416041f730e1d8025c8401b9d642a04a003b38303a7a0e9e43aa2072f840be0ece43ae506b983b630bec83ba0074060acbf47cc1c657432e506017e40097412056a800eab82f240dab01d3f0718cbe819e7b74d32b042daa0e2f4094b631a053d8025084010e2e832e486010b69ae758ca810678440bf9860019ef0a0e038b74f2003939283b3806ca01ebb0ecb83b7c303aa60e9dc1b203a30bcac1a7b5bd4ec17ff819630a04bc3d4c842410ca810804790c0bf82a2dc86810a6f419bab7d652a06a5f596c1071e425d48601001e6d783b6c07ba81eeb7c181fdc1c320aad4ba419b606fde9d2ccac10e3859f439680e38032a086010e5aaa2d94a81071d029b56276710e5a8396b0839770e68c396c0e9e84002d7a0e5be5d74cac1b75d32b043b6e0e9dc6e432a10601849721a0400a79c287f0e70e8c41c039b80eda43b680e8f03b6b0e5a03b6a0e49ce064a01af906a8cca01c79070941e3e064a41b2806a9021d04201066e83be10eab039b00e5c06327631a041ee1749631a041e614c308397c))) (cond (Nat.blt j 75) (cond (Nat.blt j 73) 0x43210860107c0b6dc1b701828a7101b780ef941f6307d903c62072ac3a3207dc02a2f06ad429f4073c02a31081ff10a06ed0e7a039e7001c2c073981b6a75cb32a0439e5003be90e5c03c3f0e8bc3c260e8b43b720ea801af022b072fc1ca80f0a01f6da7c965a041b2d0e4e02ffc0a8b88d01fed070a41ce30bfc01c2a0e7c400e8b839ee0e8b028620e8a839f40e78439b70fca748059f4206dc950ef98293b22806bb439f10729430b68c297c0e4d82ffa003bbe07cf41869072ec1ca40a5ec1f69a97b32b04506ab41ce80a8a5fa029eca95b32b07f2a58e4187ca95a0400ef8039eb06b9c29350ebd429e80039f20edc439f30edec3bb807cd818630f0d41bfb0e7d02dae003ab1fca8769043aafdb974290420edb83b640ede069828790a1dc07c2ebc0e8883a2000021d08010e3d02ae6083aac0eaac29370ead0387e0ea801a782fe0f1897b81c780eb843929003975141bf3069dc1bf506fd0387d06ecc3936a64b32b041eec0e6f839250ba801c76eca6539042b2387a654a0400f0f57a6d508424122d0eaec2ca40e9e8392307ce01c7207ce4be01f2b53c0eab82a58c6010bbec3a205e406ce0032a5d010003b6d9810bed42a280e1d03a76 (cond (Nat.blt j 74) 0x480097512042fba0f8517630a04e802877073a216508681003bb90097424041ae40eccc30bed818ab0a1ec025c848107f0a80028fb0a83429c00f2bd6d5307de82a380bb9829a30e7a438e906ca83aeb06f9039fa203cad0eed41de610842410bdb060ebd43afe074e81ae00ecbc9e0506e9c20e0a41e000e4ec2d640e4f5cc36dd04241829741a0400f1c438ed06dfc3a7d0e4e83938002de706de1cc02b81ba20b7ec3c700a2b419a80e7283a2506dac0181eb61039ba0e8f039f60c28ac0e3ac90e9ec396c0e5ac3a3e0f0c83b32067d839f80839fb0ed801b694780e7e43a24003af70e09c1b6806cec3b260eeb800eedc1b7f3c2ac00ebb03af50e0941b7a06ce43bac0ec9039340bde82e210a3c03a78219430a0438e707b07c0039310b4e83b3b183c6a0a29c38e60efc84083aeb0eba83af20ebcc38220e5981b640b6d43afe0039b40e7c04629b65d63b043c2b0e5903b2b47106d8819ef0e7f439f10e7c80070883bec0b1c82fec00397b0bffc2ffe0e8843a380e8e43a3a0e8ec3c6a003baf06ddc7721001de837c0630e4ac2d340ed6318043b3400db6370402e1d5c10acc6152ccac1071c9506fb83b7f07d0e79110e6ac39e7415a002108481 0x100d9633041cad0ed6328041ec2f300e4cc28fd0f1b43c6f0ecd41e838270e3841a240a59038290038730ab98037190c10e4c42def0eccc5b0036a1c414ad5c38e7070a819340a6e43cbd0a3e9f902f2d070ac1dc3a3006dc4d06ca9b0f088a0e8a030f1a83c6c0e09038be0688429610e0983c680a480386200db933042ce7003b640e1d038730edac2fff0eab43b614a0100852120615358ec1443aac0f67650f2f0681525cca810eab0036dccc10f2e0a1e81432548601003b340ecf4386d47c0ed901ba10efe03bf40e3d83d2052d0edd028321e606ad0d0ad88025484810eaa327b5d6810e2185003ce80efc1d1b50bea01bb20620ecc42fbf0ece81d760a4d41bbf6691720670b8f03aa082010e00eda82806e75cca81ed7f63b0440efc83bf1a85d64b06a3b5d6810edac4002a7db9d752a042a7b754d63b040073f0710e075b02ea60f0d82e6d0ecd802594881083c2d0e29419e90e7d800a29c1d370a9e82a78001af173100754270438e50e7cc39f10e7d039f50e2881f2b0fc0f0a81fa80fd0fe062d43ca70adcce9e165c86810e7ec1cb427c071b03c310e99c38c00ebfc3b210ec982ca4075988095421805cb43c730b99aa17192c10f1d032e54601)) (cond (Nat.blt j 77) (cond (Nat.blt j 76) 0x1cb9d32b0692e4868101086182c10a58c2e7e07be41e45948618c2817e60e18ea1358ec10038bb0b59c29fa0ecac1eb46e20039e50f2b43c6c0e7982e290eb8c5a000c840c10f1d03aeb0043105042b01ce30e498382a063067d039e80b7c432dcca014ff28ca03c3f1210ac0edd52f01b680aeec2e7d143a6b7c3d20103afc0f2bc025d50c10828230f29828241b007b0a1f41e83bae0029ff069882af10abc000e8c81de24be0e1c03af00ebbc3af20ebc43d21003b7d0edf0382a0a8a03ba5077842e6b0a90ad86a2d90a81a8cb42a0759084241cbed64a0400738860ede03b77a8cb93a042a220edfc1d260e5a76dcc42410af941b620e60f3d72fb58e810e2b6a32cca811b07af003a3d443cf20b10c76328041d660af85df81cec0748c2ae47362c3ca00ede83a26282ff40e3c03c350bdf039331e1074d402d908c100b74270428a2db7210906d93f4ec1141c76ec7fb6b041d7506ce617b1d28174cb32a0400eaf83a7e0eaf029ec0a8b42a2f0b4003c6f17b063e83cec072c83abd0b9943abb0e9842a2c17a2e20a8c0fb000a7a03c6e07fb05e818f90a3c03ceb072c4329d46010b98dd65086810e8faa52ccac10e8da172a52810b4d82ab40038e2477 0x10e3c03b790b97328043b7a0e2c429b80bab419c2a3f0edd038fe5c3bb80bffc3d610f0e880f2a419029a606c903c3207cf03b346f30f4b41b2f0f1f83a660f0b454ff075d46f6a3b65e810a5a030e3e038f3081aac0bce83cad0f6b82b3b061d800bba03c7f72b0edb8007cc028b907cc41827003d660e28c19780a5a01841b77b7d642a041f2f7280a692e3590a810bb901a7c0e3cc1aa7067069fc3ca83790f2a4006ec03c2f1c1c7d0ed983b650f28c3d360f2b41db8548632a043b670f1e43d700eda82a630c387f176745e01f2c0e4e01b2706ccc3a3eb8d652a042b34077cc0b8d632a043d6f07ca486194281243b6a0b3d43b640edb43c210f48400a8e43d3d0a5e839b90beb41c28075a03be50eda4192e0e8e4406a802ec3ca20f28438e70e3b03d6b00cb852056d83ab50f4bc39340edf8026109c11ae07c8c3b2007c94297e1c00edd03c710f5a02064b03c7a0e8883bf20bbbc00ed84032e10810ed9c3d680ebec3cfb0efec3b3e975d63b048614c2810ebec1f200a5e6e364ca8100d06e8460f4d01d3fa8b932a04bd85c402908501140210840100a841304a800071a43b3227f1720ca421804ac02f7f079dd0618c281219630a050c032904201) (cond (Nat.blt j 78) 0x5b883db10bc9490efc43c73083bf7179071801b3d683c6b0edb41b6806dd03a7f0e5b81b6c0f3843cb906dcc28f50eaf43cb70bdc01f6f0b7b01cb10f1983a6c070e81b230718c1ae30e49000bdf02f2e0ee94397206cf99b83ce00f1b43a7e0e5b420f1a82c3e06dc81af10a3d03abc0bdbc1f6e0b7ac3c65070e41c7c071883c730e48c1b2206b8800bec42e650ee982de00eea43db10f1ac1c380053103043c630b7a43bada8b953a041b3d063bc40eebcca144281328610a042dbe0bee400eeacd0b5942fb8003b300f686a16e4ec1082f740bc983b7d06cd9998ba82ef10e9d839650bb883c640ee9c1c310b78c3c3d005bc1b331f00bbc03b630f0c41b6a0bcb8006aedae82f69068803dbd0f690516e0e1bc40ecb4032a15010eb9c2eee0ec941bb907295789c9832948201003be30f5b03c650eee5fa03ca9071c41ca31c00bdb81abc0eddc3b760e48d0a8287f0f2c83c20069ec19ee07fec28e60beb01b6a067d152e60e8154b973a043c3a528731a0429a20beb438f20ee86e0f586c162d003be316506ca6a31d0a81a5c742a043a36103c350bab82f3a0be941aed082e3a06aa028bf0e3f000edf828770a3ac3d7c079941f380e3b41aac003cbd 0x43da80e3e800b5d02feb0bb9039a60b1dc3d7c0ebd42fe20ef982fb6003d223790e68429fe0f4f82fe000ba851043c220b4fc2fb30bbb43de506ece9ee14e81065982e210bca01b76102d6c0d97328042d69073890ae146810b5800075f02ebe0f5d83d770bef01d2f070bc2f6c831960b06d3654e8142b831a042d64001e6e071e01d3c071e41e74073fccd03d7906c8c3ba60c2ff6083d7a0f3e4dc02fb736f0bc9c00e4ec2d680f5c59f02cee003dba0f1fc3d6a06d88cc000f0b43d2e0bbb19b99bc39e70b7f11ac3c340e7d2ea190e410e6d02ac2de70ee9c3d310becc38f90e3ec3a2f0eea4026180c100986130439a40a4c42ab70e7f83c2006166a0aed82aa00eed41aff0e4fc1d2c0bef82d68181af7073a01c72077d01c2d071cc1b230b7c43a320ae9429630bad01ff207efc1b6767706c901db6a87d63b043aa60e5d41b2a36d62406fa43bb70a78c2df30bf983c6d932d61b0430f1eadd764ec15b10f2f03c780f2f8006ba819220f6b429e70efd4cb43d6200407fb41aec06bad0a18c6810a7e41f630f1e03c6d0bef41f7176573f528631a041b6906dd42b7f0a2bc3aa03a93b20a2d43c640bc901ae8014e01dae0bfcc1cf1303dbc0ec8c3cba))))) (cond (Nat.blt j 92) (cond (Nat.blt j 85) (cond (Nat.blt j 82) (cond (Nat.blt j 80) 0x420bf883e363290a5c03de50f2e42bf10f79c29630f7982aa00f7a02fe50f888006cf01d2d072de1525cac106cfc3dfd63f0f7fc382b3b8071c81c700f6a83da90f8803dfc0f7f804439f0201b3a072d419084201078da61d50a41ba75429041e60077841cb30e7c4296b06cbc3d2e00a7546041f6e07ab4db43a710f5e4e9c3d6e0aafc03b2e54100321070439690a7e5a0e5a0e98382d3a70e5cc3db100fbc39a30f7ec3de20e9dc38f80e7e81be90f4903d250f4a82fb90a08c3dad0aaa82a6b0c3d300f4bc3d760b6801c2c06ba83db006cd01b2b0bbc82ff60f8b02be707af83e260f6ec3dbc0f6f43dbe083da80bbcc2ef40bbd43df80f78000e5c43d390f7dc3dbf003d690bfac2e200befc1b2d0bed83be70e5d03abf0f8a81aec068fc3c7107e9429640bff473a4101d0286ccbed95a041af6ed98769040076a42eeb0f68c1af20bfa41af40bef428693c287752b831a043b6d4a01003da806c0e5a800e6883dad0e8903bf20e3d439e538f983c330f7c83a6e0e29c3da606cc02f6a073e43cfc0b6a9aa83abb0e69850f69c2d760ef9838230ef8c1b2d072843de90f5e420b5dc40f58800bf8c2fec0f5ac20b6981b7b074d83d7507a9800f6a43da3 (cond (Nat.blt j 81) 0x400f5ac3db00f6c83db10f78c1b670f791dcc2c23102077b03de80f9a83e210e8ac2aa70e8a03e7b0e6d43e2e0e6b83868001dad749432a041ee40aa943dea0f7d839ac0f7e03866001da90f1d43e340f7a43967074e82aa40a8f43df41ba0f7d9b01af8906bc83c29cb8ed6b043ae513f0f6a03d670e8a01a74075ac1a760e8902ae1101b6a07aec1d3b0799c28a0076a41df5075a8d8c3e2c075b03de60f79c1b210aa883e3d0c1b7007bcc1b6b065e43dad0a8f82f2e0eccc39b706a943c630f8b81cea0f8be172dce810f8b000efc41b804230f1c03e2f0f7d83aab0e3903aac0f78c3de40be9c1c600f4e03d390b79c3de10f5981afe0a9fc1db90f8e82df80f79830f6a82db40e0a820f7a81b6d0e4c83db67c006d9c1b3e0f8fc2bfa07bc43dee0f7bc3df00f7c550f6ec2f260bc9c2f280f8ac3df3002f290f28839b20eaf83c3e0f4c01ce50bfaa132dce810f8f4cc02fec0a5dc3ce00afe01eef0f7b429690f7bc0283bf10bc9f6e5d8a410f1803b2b0e6bc3da00f4fc3d3e0b0843c3f0098733043c3a00a97320418fb0e3a43c680e7e02d3200a743506e5f58ac16be0f4bc3d2e3eb0eadc3db80f4c18e80261d4410f4a02a7506bd03d34069e03e30 0x1075c91f365c84241083c610f6803de30f6843de00f5dc3d760039ed06580000d7633057a45d160eab039ec0f6f0243c0f9a03d730f99c3db50f7883db800b0e7dc3e6c0f8881eb10e9e43c670e5a83a330a6c880f29c3e67077f03df80f7d01dbc0f9a02a660b97218043e790e7e03df4077b80261c9c10f8bc3e300f7d039f80aad42a6e0f9e4396f0e7f81ff100954250420f6d01e3b0e6d41ff8066d439ba0fe077bc1ffa063b03d7407fdc1ff20fc0a9cc00f8c03ea70f8d01fbc0f8e820f9b83e360f8d43e380a1cc00f6e42a710e6cc5ce9ee4ca81001db707bbc1d7a0eaf03df40f5b020f5d43d740f6e9fb03df5077a83def0b7901c438710f7dc00f6bc1e360f6b039b0067f019fd0f5f43cf60f0cc2de20f7b01b3b0f7b41de90f7b839f2070a42e14ca010befc3a2806fe039ec0a9b83e710a9a43e290a9b02a670a9b400e8ac70f6b41e210e5d81e340f6a839ae0e7903a2e0f5ec3a290f9943d6c0f7a83d6e0a99c3d6d06ce42a690e6cc39b80e6d039bb0e6e42e108601082a6c0f99c39bf064c800f1c04077f83a3b0f2cc3dfa06dac1e7c067f019ff0a9902ea60cb5218042a69b5d932a040077b41e2c1fa0aa903e230a98c2a610a9982a67)) (cond (Nat.blt j 83) 0x1243e250a7fc257a07b885181eae02a53b4ec10aef060f5802d340acd0025909c10acd8007af86ba1e5086810a9a82a6725c65082810a8d828a70f8f01eee0a9883a750a98c3a770a8dc00a9802bb707dd82d2f0ead43a76003a2c4680ead15c83a750aed82d2e0001d908012a907ca83a720f6a43da80f8803afd0f8d03e350f4e03dac071f81efe243c61081c6f069f9ffc2c60068e11981a265700a3d42a720f98c3143da30f8fc1ee1003df90f7e819fd141a7d0fac820a9c438b00a3d1156f003e350f98430f8f41a610f8e61d6ccac10a8bc3e352300a8ec2bb156d003e3d0b2e41eb40aec15b0007ef3661d8e412c3ea50b9d03e310f8f41bf9082a2c07e943e35068f43e390f8ec2cb707ac82bae56a001f620f8c55a42a37002aad2c3df2203e750f8f46dc87639041ebc0f7f41eecfecb30906132d8a810a7d1886cc2c10a7c41a24001a717f20fa981a2b87cb62a041ea5065901ee7068ac29f10a7bc0db87639041a6e0fa8ee1f4cac10a7b81ee407b981ea20a68c3e34001c3d069b02c2e0fa850d029ed07b8c1ee507a8429a20f8cc04610a8ec39f50f9b41c3b001c6f0e8c43e370e9943e7f0faac2ca3069a81efb0e5d43e6c0eba01b2b4b9 (cond (Nat.blt j 84) 0x10e294e802a330b2d13e83b294a010618002a148810acd7661486410a8902d74002ca90b4e03aaf0fa882b330a8bc2a230abe81fa70a7a83e6a0c2d730a7e03b7bb97fd6b04ce03e3d003ea70e2881eeb0bef038be0f9bc38bd0bee800aea41dbe4ac001cad0abdc29af0e7e0293406c8c29b00a6c41f750f7d43df407dd81df00b2dc2b6f092d03ee00ecf43e740f9d41de20f28c19c1c43eeb0bae844a80faf43d310fa942ef306a001bf707da01de80bf07d981e3600764270439b10f9c83ca10c206ff01eff06fdc1cad0f8e400f1f84002aae0fb9c2931984d32b056ac00fac43e7d0f5d83e61477003ea50b5d41e3a07dbc1b82af00a6a039f10a4b6e5b50ec10f8ac29a90a6a83b660f8b83ded0f7b01ef10a6d82a2a06c603eb8079b43e69078b43eb90b1e03eeb0f1e43ea20a998396007cd8e0e3942eeb1e61f4cac1c87d32b043ee10fa9c3ebf0ecb41fe1482a760c75218041eed0a9cdd72e52810e9b41efe07cde5534cac10fa943ea6060b48016882a310a49c03b50d410a3b02aa3eb6fd3b043eb90a9943b73a86b32b043ea0083aa00ea882a250ad9c2a680a99c00facc1ef80b5d41f31c8eb65a043e7f0c852180418260003b2a5810fa843eee 0x450fafc1c620e89c3d42af60e4d43f2f0abe02ea8984d53b042afa00ed53504adc2e65ca7ed5b043e380fae81e320039fd070e43e7b0bff06781b730abc83c42b360a8d02a2a0fbec04f30ea9c3d600fbfc3ee60edec3b7c0facc3b31073b41e210e1dc3e290f3883af20b3c429320badc03b6194106ef43cf40ed0ed8748043e730f8c82fef074b83eb20f8d1d403cbe0f2f090e1980321d0816231030b3a14b83ebf0abb83f27b97ed6b043bb20f9d4dc000a9949003eb40f7f039f90e7f01e20103e730b9f8db838f40eec03f240fac03ea00dd8c20fac43ee70fac82e380bab828e60728c18b8003bf80a8a95c02ead073c81e2907289dd9ba000bb803f2f078a02a290faa800ee9d2c01e270e1d42a28074d83e2f0f49c2d7e0e39838bd003eba0f0e94f43ca40638a1325ce81103da00c3eaf0e7dc29bc87ed65a041dfa0789038720a8943ea60f8b03e6d0b5ec38e30e2e800e7bc1c220f8843e6d0fc8c2fee0e2bc00fac61725d2810adcc025d08c1001c2c0faf839eb0f7f4b103eb30c29f70ac9002dd84c10a7d429b00e2a82ffb0fbf81fb20a8e000a7c83e722c2fe6072b81faf0e2a41b320a8e0000edc82041d3f0fb9c03721dc10bf88036e1d41))) (cond (Nat.blt j 88) (cond (Nat.blt j 86) 0x5060c828116e0f58ac1001ca40fc983f62547620a043ea1fed6209041afe66e1758ac10f9803d3906a981a2c001a3d0eafc2aa20cb84080432e10601849620a06106582c1068bc1ae807ab5521c8681003ae10bdb42c200f4c43b2e0e010639c00faf03ef0083abf0bdac1a32003d310aff02ea70a3dc03718cc107cc42e4c86010097327043ba90fdac2ae6068d01a23073843aef0f4c40254c9c106aa0b0fbc9d5318ec1069f42b620c1a6f203aa2072e43ebd069c43967068a6e1f58ac1003ee106aa81ab406acc1ca006af01a2d73606ba801d040c10eab832d506010acbff98c82410bab43aa854b832a042b3407cd00069a03a7b072c81a6a069b81a22069c2dcf58ac10f8a400f4b43a30079a81ab70aafc1aa6fe65329041d3806a9b2e3996c10fb802eaf0f3fc393c0f3f03de70fac81caa4a6081ae3069a01ae10e9e01a640e9dc006b8c19f4067f41a77b53d62b05e9c01670f8bc2e3c0e02b300d9637041bdec81a01d2a241c3f07ec01e30076e849c1f3c079f81e3f0e7e81b6b0ebe41fb60fbb83ebb0c3ced0f3f41c6bed632190429390fbc42cec0babc00f9ec3e3a0f8e42a700f8ec3eba078f82bed0a3842b7400d6323042afa0aecc1be35f4 (cond (Nat.blt j 87) 0x43cf6083f230f7d4fa03d360f4dc3d3a0fde43d380028390e4f4df83e270f8a5e0fdd81a7606d803ab252600bc41cb706bb83eb80fc882bb30f6f43ca80a0e03dbc37d0c506ac36e58824106cbdc06cb80075c43f750f4c83a260f7bdfa81dfa0f7d43eb50fe81e85cb72a04a8c0183dbd0fca83f270c1b3b0bcd03ebd0e6ac3f6100954100438a70fee80849321a041b39b93d62b041a72003d2c0ca840804eb03f6f0f4b1d06c8c29ad611ec3e2b3b90f5d83ca54f58ac10fdbc00be843d610fbac1f3f0eacc3ab50efa43d630efb83ee806df41d7e06acc282a0b1cc1c2607ad41e6f0ab9c3f3a0600f7982fb56240e6dc3ded0f9cdce594a8107aa83bec732960b041a750098327043be90f180292c0a4b9b0f5b82c390a4d01a630ecbc3d7106206ba42d37183db20f4983d27101ca70fda87b8329502010ca5418050601a6507b8c00f9e03ce20f38723b6de810fd9850a69019320f88800f8bc3efa0f9d6932e0e810f9c860f9d438bf0f2f83f6c0c1e38064c03e2f0f881054c82810fdb41b290f5943d62068e01b2a06ac81a64003d65068f14e588681b75d62b041a61001c7c0f9f4606998a0eba01a675e7081af506bd8f068fc1eba0105d88281 0x40342a2407b842cedfdb63290402d8c94100b6323043fba06af019b50f6a801d884010a3841afd0f69c2da90fc803eec07af0019484c11839350b69d52588681009752104397b075ef72a54a410fcfdcb41b75db9532904fd81d000eb983cab067901b6d00392f0f6dc1c819a0003eed065f43d6e849631a041b790fec0382c06ac81e2c0bc843f310f4d03ef7076f819a1079ec3ca80b5fc1aa006cc439620f8ec00a5edd802c2f07acc2b2b0e7ec28263b40bfc43eeb0fadc0259008160e0c1daa0f9ec20f5acfb43fae0e0a81b7707ca42eff0fcbc3d320fbd41dbc065fc1e790f2982d7d069f81b2f0e5803e39003e290f8a83e320a9a41ea3075983e3e075e83c6e0050f7d83e280fd8c286d0fd80ec83e3b703faa06dd03ae6417650a041c4254c86010f6c81d43c6b703e3b419320a043efb003d6670f9c3d67078073a87d62b0450fba12dc3083d683f60fcc43c681b20f6bcf9c3bfd001f6c0f48c3bfc5770f6b800fcb02ef50a5a41b26076ccefc1a75a8d952a043937002b64581b39069f83de84b157400da973043dab0b5c5e03fb658a4106ae4b07dd4036588c1b96d52b0403b58941fed210904035484c10acf01a760065203055ac21d48201)) (cond (Nat.blt j 90) (cond (Nat.blt j 89) 0x107994282d0addc1aa506e0f2fc38e8075cca0eca4dd81d3c0fcf43fa70fa843d2d0a2f76dd50a41061c03d620819e70f6e03db906c983ffb06ed03dba06bf43974075cd4c8680007bfaa12dcec10b4a5f06bec1bb20669c1b663210c3de80f7a83ff90f7a43de7067e42a5d060106d881bbe00325d06010c97318041bbbdb97329040483de40f7883de0443d3a0f6902bf80f5dcc06cb01f9b00632030470a8dc1ef656a5ad4ac1143d6e0e5b8396a0f6c02b3dc96ed2b041b340750fcded8f486c130b0fde43df4433ba75329050c02b800ec803ce506e9c2eec068881b330fcd02bae1400e0b83daa0f6ac39650f5a41fb20ebfc3ce4a87db5b06a1ed4ac106e901b30067fc2bab0fcc76e594a410030fc9019b40f6981bb10f69c1aea0e5841f650f5941fae0f3803c3e00b6525043f6b077d400a8ac2a2d07ba82ce50b3d8c341ae80678428ee06ca83f2d0c3f7006e990a01b330b6900194c4c1503af80f2f41b7f067e800a2941e750f5e41b7e0e4ac19f9003e2d0f8fc3eaf0a2903ef50e9b80103e3c0f8f83e3f0f9883e67071f7fb2d8a410b09c3eec07b943a2d00b96230419ac0fba01ba90e306e9c00f498307ed03fbf0f6bc3d7cdca9629042a23 0x10ec883fed007541205d25946810ffb01bfb0a3ac3fed0bea81e3c516320a044838a96ed2b05d25442810bdb95d21b0401219c2f2d0a39829d5060107c903ffd0a5e82baf0095412061e5506814380b094287b719540a042e650a2ec007fbc3c320eefc48690fdc02c250b098486a0f89060f2f43b3b0bdc01fb60a3c028f20f888a0a1883fbc00ca9430402a50d4134e367c94ed2b06ea4c82410b20a2f100b3d004ed141e2807ec43fbc102ba7075b048360ffe83fb72330fec43eb10f4f41be50fdb43f7606cb83f6c06fd02120dc2b70120e45e83e01bf3002e2172d8a813390b1c11a81bf1235002b280aca8283a0a1cc1e281ea0fecc48360fee83ffe0a1d4287e0a1f400f7e440c3fb322f0789c3e6e0a1c83e6d0a0e429f40ae8c1d270eef41d741218d6fc3c83fbf0a93218043c83fbb0b9001d660c4142b250aaa828370f3b42e03fb80a2d828b5121842a8606ef83ff90ab0ffdc9001cf40f7d090fec01d65d97543905d6590681759321a042b210a0cc3ce90fed028b20a2c4483d0a94108041bb90ffd295324ec10ffc724fb4ac1b94d21b0428c0077f04cc28670affc282e0fed02b780fcb03feb281bad003f780e4d818b8062e438660b3cc2866) (cond (Nat.blt j 91) 0x400f9d018c3c7806fac29620eed84868121e83d2f0eda048331219c1c3d0fefc80fba429640f5919b43ee80f008483a122f82ca5076886e42a6f01bb9bbc30f9c43fb10ea899b8d0abd83fe907ac03d6a070d42b01c6a630070e194f486c16449800a9b01b7b0faa3b5bf96c10f0d02c600f3d7f94842410feb42e6ec97e52b040120984824120b440708c2a68075ec3120cc48303bd12efed9329041c62501c3b0048b50eaec2fea0e0b83fe10799c0075a02c7f481c3907f981c221848b46f60b1ec69e61358ac10f0f002a18d01fed5329041c3d0f4982fe90b1ea0e594a810b1f01c2843a0b0dc6940121ec482b120a1b8293214e81b93d52b0449002e4c941070e0035884c1db9210904035485c10f307ba18d848b1079f0507084025484c1c8fd65a042aa087c952a05ec4006fe02c2cc95ed2b0448316b60b6003cc3ac5121bc3fff0fff1ad01e43b43bae4f486c10b0a01ee707f0feb94c5882c1749531a041ee70b2120b40121fc2c660f4aee5bb4ac1974d21b0439c00b2a02b600ab942b610ff902b630a1c8018c84010a2a828a91f7078fc2b6e0ffa82be50c48240f39c28f4879641a0428bc003e31121e5680486508486f242a711ea1eb0b0c00 0x41ca254b0b2a4480482f06bf470728c387ca9ed65a0438e00eca03f201209c48ae0c286a0e3c448e6079d82bad079c449c2ca9875b62b0401219828bafdb95290614a582c10a0c048ab0a79c000fd865042b6f0b49fb2bf62c10ae9848a7122d41faf123b42ca2db8752904097521090401d949810c2bb4183dec06ef81c2212506bd01eea123fc486087cb52a044c42bed0728cb072904f80122e448af0aff82071b41ee80e0ac483e0b08848e70f4c0a5048fd003b594a010a0ec1ba8120e43a6a070e43f63002baf0f79c1bfd0c1ee5071a8283b062dc486d84cb52a0400baf448390adc43d2b274123e004b00aa801db36c487b3c483e1219470b3dc1cfa122a42bac0f790506fe82071d01bb71661219c486a0a0e01c760faf048f70f4a8013696cb52a07f54842410af8c00b1c41c3e17fad94a41071bc2b750f00ef0050ffd41ebc079ec4070f03071b828a3fec96290428300afe44863002d6b06ebc1ff95ba0b1b84874001b7b0f406eb84f4483e12184282e120b03a3d070b03f36003882ffbb96d65b04482d0ade0506df83cff0afd41b7f123b0483fc87d52b06e1f54ac1121f048b4003d6706e843eae06dec1d9482010f3ec1b7b0b9d6e5f54ac1)))) (cond (Nat.blt j 99) (cond (Nat.blt j 95) (cond (Nat.blt j 93) 0x42f385c1c290b1fc49270fae41f700fbdc1ae10fbd42ef40bbdc2122d05d4486e001ebb32d531a04286e0b2d0036d4dc10a0e829a90bfc03eb70a3c000bdd41c68b96520906596ccac1009652506ea594a41061901a2e06ccc1c380cf0fac41d650bafa592d8ec10f69c80e0dc00f9f03b7106be43da606be848f2417520a042eb30bda82ea40e841080448b10baae612c86c184c621a042eb106c9f1bb6ca8106c901cfd007073e83e35123dc3ea90bf8c3ee70fad003b259010bad43b25ce01072bc1b2606bc41af206bf0006ed83ead0fac43eae0049361248c48ea0f5fc3da0122dc2fb70a0e83c23120b43ee60fab448ba0a0c08082f65070e0382b0bca03da80fa943012d430f6943ea40b9cbf6d94a410048370a2a82072a81b250c3b641239400beec48eb074bc4835001b23fb65329042f610bcec2f66079f02f3c003de5567079d83b60b965429041c2c079e848e04ae0bd902f3a0a1bc00f7d0482d121b03da70f7d40365d84100d98610439e91f10a68029a4120d43bbf121d048750ffa448760f3ad99c5f83da6121b8482d120b039ea0ed0fffc2e048b30a5883ffb0660a3c4286d122b448bf0f5d048780f5d448ac1209038038a7070c03bfb (cond (Nat.blt j 94) 0x449ad0f8a42fbf0eed42a18c601126bc2f73a7c932a0721b6cec1075f42fe0003fed0bae81bab0fadd506eb02ee287ca94a043c6f001c700a6b82f73075c42cfd125b83f200e0e83f3e0f3e03832986b32b042f230bbf002e61441126bc2cf80bcfc2f3c06c9829380a7c400fdec3da70f8983c2c0f0b661ee16c1125fd96d0ca811a3071d402d948c10b3842d2a0e0b802e189c10f7e1eb43878683db20b9a82e700b9b848f3ba32109041be1075883be50f4e020e0f41d69125dc3832066003ee40ef982f2c0ed9828043828124fee608424106e8402cc84c10e0b81d6b07688032d0d410bad500bece5976cec15bb0e1e2a3b65a81d65fb3b041bf61aa1f2d2c153306de03ea41f6a7ecec106de02ee70fcb01d61caedb3a059728ca8100387d00da867069976cec1061e7b2bf5ac112682a324ca81a8c632a041d60c6edb3a041d37003b6596010bb8c2f6d7a00bae365becec10fb88492f0fba82fef06cf8497a124ec2fa7c85db2b04486f01c7e70feac3e756c02e6104100b843704a0baf860faac39780b9d9dc03b7b06ca03db506cb83efc06ce41cbab97410904492b441b39a95db2b06a5b6cac14f3073c848fefb62109042e7a0b9dc0069883826 0x10e8b41fad0bed83a360fc8c329cca014ad0f7c01c3700a753104486bfeca5390432948601141bee0bd8c3f310bbbc30baf7f6d8c2410a7f42daa070d4007790197b0b7936dfd8ec1001a0387506edc1dac72da7edb3a04036d89410b48c282f0b78c486a07aa81ae8001d7106bb43c260bbb83c380fc943c270e7c802dd91c10f8d81b220fc8c3c290f8b83db8b7421090438b50a5883c2b06e881ea0985b32b0450e7b448200bbb43eea0e7943eee0bfb612a5ca8106eec2f690c1aee123bc1afd075f83c210e1b81dab0a2e212a4ca8106eec2ef50660bca42ef30f284006e9018680bb8849bc0fce80125d83c24122f849b80ef804966141bc3123b01ba30e1942ff20e9c02f72125b5fd02eff074e0383e072e049aa85c962a0400eff01da60e6883d7806e0bfc7abf6628107cac00097650042fec07b0097525042f75123981cb206ec81d75076882e350bfb42fe30aca41f280ffe887bb076942fe70bfa000f0f81db20f78c186d0edd42e7b0a4f449390ba842ea20ba8028fe0a4fc1b449240e1f02ea50f8a529402d90941075cc3bf60e2a002e109c1242ebe0fbd42fea0bcf42b26125c0383a125c43862075fee58c4241a94db3b0450efe43da1)) (cond (Nat.blt j 97) (cond (Nat.blt j 96) 0x4025d48c10fe841cf10fe888ec2fae0659c1d270b0d08c8ac41daf23e631001bf20c0120dc49ed0fa23207a8c00fef03121a4486607a9c486c0f1a81d6307a8828f02ab123d02e28123e448fe4e50bc801fe8fdb73290448f6003f310f70fcd03fa70fccc3fb807a82ea150e4106fa42ef922e22f0fdec1ceb0bef01da2074cc1e7906ddc7c81daf001c34124d82b3b0ed7328040361cdc1d832109043ff1503fb54be07f8538802dd0c410bebc30719438b0122bc1de7768b64db3b0448600bdc81c3f0b7fc3f2d123d83e21074e8487f002f781c906cb9fac2fbe6770ffec2302e270f9cc483f0bdc438f30fcb03e2006cf42fe7079c83f740bed400f79c02d8c841126f01a83dbc4e90f7fa97b592810fca43a948601120e2972cca81120f80123bc3b380075426041c7c0fea42f6a0b4cc1e6d0fc8848f75e9122c449b757c4e40060fdb02fad0c2dff0bba83e6b0bda42a2b0e3ac3d640ffec1e6a0e2803ffc0f4a41c63421730b0400b3dc1d2f064b819f20ffc656d8ca8195cb32a0449b24bf003a780bee83d60081cbe074b01f2c0b7c41a2a303882dee071b000b7e42ee42448310cb6428042a240b6c43efd070f03df10039f1126cbb2bee6c1 0x42e6f0faec48a70bee4393b0fdc4292c0e084486b06dcca0fef070fb943ceb0e4a41d7000b542504393b121e83d6cdca94390440f5dc3fbb1258c6123c02a710aaa01aef0fc8bfb2d4e410f7965f2d4a810bfd8006cfc1c640ffa4286e0f7dc1be40fbfc00f9b848750c48e30aa903fe8c97d53b041b3d0fed800718848e40fed41be107184286b001db6dbd4ec10aab98c81cb60f7c8287b002b610075425055e018e60708bf5d50e415720a88c4a350f7b8486d5ef066a02ff4ecafd7b043e390e99818b50eba0014c8481123a83feb1209c49f70bea93d01cb20b98000b6ec1d340b00ed8758042fe80a2121a81d07128a449e4124e04a320fa944934069cc49390ffb04935120c83fb33e007fd420a98d4d818d6d02e3e0e3943eaa0e2f41eab128f03eac0789c3fab06e0020abac49650bca01ded0020b8f08f08f43ea80fea41cf90f6841db00e2f449e5002d35075b448300b8c81daf073e261ed8ac1073e44a38120914901cfe95cb72a043d7f065a83ab70fe9800e8f418ac0eafcc1258049a0126842a3d1c3fe3183f710c4870121b41eae121cc1ea92b2072d13b04926233975b62b0400fce03f83fae0fce83fbf07a9c49240bc848d88df725d4a41) (cond (Nat.blt j 98) 0x1141f232ad2ae0fbe43ffa075a83efb07180019484410718662d9468100b5325043964076ac00f3881efa0a5a049330fff449710ed805c43ffe0c4a2f42b0fbc83eff0e3b03ef40b4801daa983b52b043ef4075d81c3a12a983ff50fae43ff3003aac063ec3b2e122fc48bc00ea844044973123843a9086010bdd0bfc3b23539121902cfc124ae12d94a81074b81df206b9c1a3f014e449ac128e83cbd0b9dc3eb653a0a8983cbc078cc3ea90f3c43aa8063dc3b2a122bc486a068e429a80728c3120b83ae30ffdc3ff3128fa62dd4a810ffb41a620fcd448ed0ee9005350a0e15954e480ffb83fef081cbd1249c2feb063e4487d02a72cca810c487b125cc3da90a484497507288492294cb32a0400ecb82fe70ea9218044922921b60b0400ff943f2d1208049f4123d002dd4c41072c36d7d8ec10e0a91c02fe20748848fe002a7c56f0a4fc3a3752d00d8637057b01b438fd0fefc483d0e3d419f9120fc5063a83afd102f3a0f2bc28e606ac01eb9079a9ebc1ce80f9f03ab6124801cf30ebbc02610d810ffa94a43aef123e01abf0eca4280401030049f8129c049ea0fba03cee0f7ac3cfa0e4b03f270b4f42d3c0018e506d9c3004a2b07b2c3ab0003ffa523 0x41d3e0edac49b60a5b43f44839120e0000ca973041a7407ea41a6806af81af9122f44aac0ef07cac3b69003fff126d84970122c8487106588383275b632a043fe9124b8496d129f82ebb752b60b041d220a5dfb2fd8ec100852020449af5a95ec0002e18dc1068b81ea00beb55d83db66ad0e5a42aa60bb881eab6af0eb123e8382c0e1b43e6f0b9ec3fe7469feb6539043eba0fdd01d32074942b2a0abb4386b126bc3832001e70068b01e7e0f6d0396707aa4393f12af80987ed6b0403b661810bf940361d84100ed765041f41db20e19049b70ed7528041dce0f3d43d270ffd03cf60eb841db40fc983cf81320edc429d94a010e6944c838e82049e2079c03ee00f58448380f9981eb50e4b83f29074b05120b840e9f04abe0e4e04ab8a8c952a04393fc95db3b040123b83fb80e2ec1cab0f5e0383812af800bef032a54a01072a038360e4cc4ab30e4eea576cec1002b29127e449fa127ec2ab70730bdc01c67b98632904296f0095325043ef41c49b2071a41db107698397f0848e82a10fec83aad071e81c7b0bfcc2ff7129802fbd003ef7129844a2e0fbfc1ff912a943efc128c438b4123aa93218e81062d839270e3d838b80172c2b24127d449f606e))) (cond (Nat.blt j 102) (cond (Nat.blt j 100) 0x1120ec3b280e0f0483a0e0a019b3073d438a30e68039a81a20e0c21f28ca810e1b44abc0e4b43d2f068800069ac1ebd06fd439a61ba0838a90b8cc3f750fecc1dfa0a29c4aeb122a4492b0b60bfe8486f6a1001cfa120f42ebe1218dcc1bdc19b901f00edb6405acc3e677438ba0ec8419700fc8849282048a70ca9808043b3b121bc48280ebd44ab60eccbb3faea81074cc1d3c0fbd428b10c1eb80bf97fad8c2414350b40e6802eb20b98c2e75074f438e50ac943fac120e038a3073d40073e262d8c28107bac48670f7ac3f2a128122ebfad94241125f81ab66e70fea4496100486a4c3d2e073d43d630aab0483e122f16a42ab90a2b16b450e1f849f10f1c41a780789c48be06fac1f38083ff71bd06b8c48790ffe4487e0759c48f112ab02ee90fca0297707c1218c486200492c0b5ac497a0fe9c483e075f84a6e0a7125b81f01d2b753b60b042a02fec5750ed9c1fb3075ac49e898cb52a041f630fd8000b9b428610749c7f83fa4122c4387b0a4d01d2828412aa02124a43125dc1d2d003ff206af83ff50ffd048790fba448ec1259c29720f7120f8483d0049270c4975003cc8123881ae3004aa40bb8495b21048e90f1da5ced82c112380861cc2810f1 (cond (Nat.blt j 101) 0x41ab9071844a250fccc4935002f3006da429fe128d04931077e04ae31248c1b6a0019b20efa44a240fa8c1ab7082cbf0f8b01f2c5ea076c000a7f0212484492506da0492b0ffa0492e0b8c4286e0e3b8492f001f79125f44af963506d981dae0a1b41d6f0048e00edd448a912188032a6081123881af71ad075b448e0729101eba0bfe01f280fce83f2f12bac2f280fd9c4960126ac1d340b8b848a4066ec19ae0b48048a60f5ec48be636123dd8fc3fe8a9d653a05c903fe612ab4497e0c953280429e36381278998800f5ad7e080fca02b3d1c2ead0e2ec5121ac38350e2b0386600fec72041a2400c87520403f21d41001a7907bac39b41661e80e1f91b4386f0e0a82122dd7f0392f06a850a41aa5075c44a23003e770f88038ea075b83f270bb941d700038b41289c19ae77d069c41aa4121c0012be849ba241e21201a7607ba038a30e50708039b10e6a456ac103fbe0c48b4121f048b20e096a5f54ec1069b83ea20acb43fbe0028b06f30fad5bd406fd0f0a42b70122bc3dfb122c40121d8382d074801cfa0a9b020fcac49320a4a82f42dee0ede000fdee1ff6d681078942dc39f1124c02ec0120f43b2a0fca81bc3dab1228800b9f81df70065326043 0x107ccb27b6ce810e28839a287c932a042cbd12cb86f03da112cd01a721239c397f0e2d000edd9d1239848bd127e04aff126a44a2a0f6f81e340e0d01ae70fddc497d3848a8124ec70bbb41da7078e04824127ac38fb0d70f6a81da8344a3fa97d63b044a3c682a21001f2d0f5dc2c6f0e7d81f38527630a041a291a70e2fc4a3c077a44a3a076d1d9c4a23127f849f6078cc1da2418520a0652dc868132700014840c1129982243da40f5c81db7076e01f330aecc2b6e281dba0a3981de2076ec03c3da207eb03db7122c850cc85842c10fdec3c201269c3ffb122c84ae2127881d7f128d81de3128d028a60a7e449fd127e01df7127ac3be0001f3b06e841dbf076f802610c4107edc2d60127c049e90ef804a3c004afc07ce42a2e076f41ca55f70efb03e39003f3b0efbc1c3d07e8c22438ed129801e766790e30eef81dbc127b81dbb07ed40b6edc3a043d7c0f5a82c62076c02b6e07cac19fda87c32b041db1076e41da30bbeb1934cac10a5901da467812ba83f390fceea57192c1124e81d70128a8021d448172167a124d83c2c075ca56dc86810002e18cc10f5d01d3b10493706ccc3e6500b973104492e128c04fc4af10a8f83ef10a1c41df7081e6c)) (cond (Nat.blt j 104) (cond (Nat.blt j 103) 0x126dba9632904492912ac42eb60ce99eb8496f7acb975329050a400e498de82a7b3ed07accde40120883e280e8f83a6607c841aac075f02e7612abad4f486c107aac9a0fac38770e3b81aa812d9c3f21ce01a65ed2b0438760e1ec3878001aec0f2a81aed26507bf44aaa075e000ac803f7e068a81d666bc0065427043c3212a883e78073e480eeac49be122a0706bc838710798c2d2d07be83a04932123c84930123ecb122cc38a30c95418043a2606be43c36ba954390432150601073b0da723aa568107c8c48fcba97329051e400ee9c39a51bc004a7112ba84a790f4a0387c129e84973123d148431b50e2d04af10e28e931d8e81005841ae90e1a01e3a124a44aef12cac2d2407bc4492712c980325d5010e7f403261401122ac3caf067a41978b987329041eed07bec01ef076818bc4aa207cc18c01f43ee7241f2912bc43db30f8843b39123e03f2607dd450fdc02ba5129cc4b6d12db03f611249c4a75123b84a74128804b270e5fc39a80ba07cdc2f03a200e7e06c84b770fd9c3fa61601075ac397a0afdc03fb2501078d04b62124865d2d8ac1129b0496f12c80012d944afb0ffac28f10ff84492108397712df03833124068d8012dc839f312ca839fb 0x60ed48681537620a051d92cc1f28070e40141eac07dc7f9884241192c51c01c373a9cb5e62b0652d48681001ea40a794407a9652d88681983b62b04e911ac046907a8ce8e52dcc681004aac129b92902a7746c42512698cf10982ab4b73d21b04012b80fa01e7307d983d304a212aa802fa079a84a220eb803ff43f4079d0df8407812aa41e760048380fd841ea912887b5bf56c10bcf43ff23f22ec37cb73d52b041d44aa6079cc012d94483507a9849fe00cb65504bd43fef07aac4bbc07ab000a0ccef8efc1a32120a43aa95c30f7e038848f70ff123d81d7506ab43e3a06ab838e10c76528041a7e07ad93cc006c9c38a63bbb63db2b041e770b5841dad0fc125984964125886067c44b3912ee04b60125a01ea8120c03e36124bc3a6c0e9d01f2f12cb01ebb076a84aa4a4c653a042f350ba8c1eae0eab039aac65ed2b04fe0036c84c1365cec86c10f8f83eed0049ed27d124841d6a124a81d6b0c2f3163d652a041eb57eb001ea83049230eeec40c48290f8bc3a650e9b41f2806acc1da30b9f44ab587a653a04826f3f20e3d4a12db81ab30e290387f0e28400f8a83ce9123a440e3d10b037ae069f9ec01f2c37e37d3f10050f3a048e80e3cc3ce4) (cond (Nat.blt j 105) 0x41c7f067fc00b00b1fc4b3012dbc4b7012b904b710b0b42baa0e3982a2c06c07eb83e610bc882e220a1e42ae712bac4aab07bb4497c12bc03cbf2f0069b4497d3c3fff06aadcf41f3a12c902fff341f7c12cb4018840c107b90f8917020f7e840f4a001691680fe9848044b770af12bbc49af001ee24e207cf0212bd8486d5a612bf83dad121bc4aff127e01ee3127b830fda929d1f84b761e90a6ec00f0a01a77128e04a3e47d241c6c6b70a6e84aaa12bc04129f02866127b6152dcec1548321a043f674a40254ed8ac14e206fe42d720ffc84afa07af80214c84106fe928614ed86c10fd8c007b8849f10e9f449ea004ae106fc12e449f007ae41f6f00493112790283d129cc713c0b6843121c03f790aa801eb007aa849bd0a1d4cc41eab120ae61f54ac1079a44bf70b5e81a6d128c529c2e70004b7e0eff41a6c128c04a2d128cd1c9ab029af0b9bcfcc4a7e12af8296c079fe5ced8ac100b7325042b6b444ae0721b60b044ae112b804ae30e6804ae21bf0f088397f12b901ea0079fc3c6a1ab003f62129ec4b6612b841a6346e583c7b12afc1f360ecac2d7b0aae41d780f0a93481ebb07aa8296844f0f5801ea107aac4b21182a60c201121980214c081 0x100000003c1000001f0400000bc1000003f04000013c1000005f0400001bc1000007f04000027c10098763040261d9410cba988043b72ea010edba18043b6e8e010edba48043b6e96010edba68043b6e9e010edba880403b6e88100edba4043fb6ea01000008f0402e5d84100b9861043b6a62010ebacbec1a200f8f04a7c127f0497012d8c4a280f8f44b3e0f0b438e507fe83ffe0e3984a661209838f0082c7c)))))))

theorem ok : empty (outer blk 106 700 107 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 106 700 107 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,true)]]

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
  (cond (Nat.blt j 29) (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10fcba5804315086017bfb6582410fedc58072ffb6281c5d874a07b61d8241001b8014c844100542110421d4860108753180421d50601581ac2b42b82bc29002a1d8c142a761a0661d0c2410ba86480432a192010a874180432e90a010a8742804036ea14100dca850401d084419742109058063987210906eb65d2810cb8728057ed9760907f65d8241cbed98a07b3f662810fecba804000a875005d6a58e8175a964a076ea142419632109065908424100cba8405d698ca810c8642805d6990a810cb8758076e98c241da64309076e1d8241343fb6e2010ec875807fb6a4241c8eda6a0406c19832e9ce010700cba758069d484241008752404321d4a017b721d824187cba6a043b721601dba650904a0630cba548054a90c681a542109076e90c241087542806172e9281a754309042150ca01036e94c24138029d4c4100a75410421d4ca0100875440594c8424175d2994e810002a1d84134e00a865405950842413c2a150a01bad985a076e950241985430904d02590c4241336e9d0241dba76090429d0ca010a76548054a9d8681974310905950c42410cba5280696e5d2810a543280400cba7280432e9d20100a8722069d0c424187a964a0421d0ca01 (cond (Nat.blt j 2) 0x100021d8141d98760904025d80c1db97609076ea582412a1daa42c10ba87580432a1d60107c00a8752042e82ec3ec3d03fc4f44f83c43d84fc2d0321d0a011037c8076421a90b042ec2d82f4012016307e07d002f42f82fc380384000ba90307f6ea424178150c8601074321804210c86010a43218041d8c86010fadca4309043b2e9201443d43f8294c8601183fc1c44e832e5d60107112efecb909042c048c3fb292010a4caed98a0400670620a97548076ea1c24107c0e90ea97532090432ea12011262c3a81e212a58e8113084ca53a043e2594c4241d963209072b65968101529d8e810ff0bc0ea0725d528c86810bfdba3209043b72120184cba3a04006807642180520f80b50b60a20a50a80ac0af0b00b2403d032e94e01a532109043a028429031d8ca012e9d508241005421204195d690ca810a30bb0a775cba4a0432e992010b3da64209042a31fb69a81ecfdb8a043fb1d601002d4454a632a042b41fc00ba0af0c87548042d82ac2b400f30e90e8782f9c0a762180429d8ca0132a761a05c742a1d52019862109041c032e8ca0179fbad963a041dc28832e1d201078102943a25d50c241bad975a0418418818c19019400b854a862a043b2e9601 0x1025cc84241742ec7fc6d44ec6c84f839aeb65ce8100329cca010af01d321740b04321d0201521740b047e431d0ca010ac0c8521804029d910100c76440460b50b70a41b11a7ba7d96b04032e61011f72e58241a7b964a0400a01fd87a963a061cea42c1345f36590c2411790b617fb87d96b061698ca811a10fd17e1a30fe0fa0fc17f00036ea0c107900dca87046a3721cc241101e000a207c874960b04c85d82c11f20757c1d216a5d2810cba85804000743050401d500c11ed1b0010dd94281748650a050c5942c10874318040fecb7690432dd5201db75309046986a02a594e01db9650907f659424177b2ff66c10329fb5ac1caed97a07fb594241d975309065f594e8117c17e001dc1e42982a4000a974004029d518100a7435045e9d0e582c100a7533042ec18c3d81cdd2a58e810a10a2bad965a04000a954004029d5001541a90b042cd52988681164541960b0419421d0860169d2a58a8154a963a076e588241e962109044921f2e5a81c87e96b041881e01a43fb2120107a078004d721f65ac112613512213c0e313a138003b76ea1da41202a1cca0100032a1c410c8732804dd987309061ce582c10e6db87309043f03b82c82cc2d02d7b61cc241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1238c87d63b04a0a70a842180551d8ca8184b632a04295086010ecb848042b372e1da41002a5d0a010f3421760b042150860100a8801d4c18184a753a04a883210c201bad653a05d2594e810cb9748041f03fc3fb72201cbfed9a072365d281ed973090402622b1a732109043f8e1f6061854a63b05d5298ec100875460421d502011f426a2b01212661049dd298ca81742960b048b04f83f40421530b049ac6d09b1085942c126d00a64200754c842411f4ba4d53b040007532605d4a582c1226135223220009ac29d8c6010ca865807721d8e411ef004801fc7b87944cc0d96420904884780b521630b0765950e410a965280400764308054990c2810076544041d9486010065433048550c281036ea15241dca8549043b2ea2010feca8807b2ff5ac101d0064322076e9d924117702e9f592c1068ed6430907f590c24100d6435041b358c84241067db96309043258ca01859632a07b27f5ac10cb9858046e32e7b5ac1021d90c2410635061b906e1eb1aadba7309048b0e22e0bd1a3a5b874a045c85cd000036a58c16018216a592811e61e01b31b61b917a0e87528061fb65a81fed930906e9764ec122b0b300a652004889485902c107643280661d90241 0x41844e4329c86011e9008dc8e1b2f2745881fbb658c2411cca032e1960187b932a076e18c2410790a8632806a32e5a8100bd1d782e18ca01ed32109072e3b5ac100ed6350402f10ecba0804abc4a43b2e6201bad430a06eb61d68117f2e21f71a00a87528042a1d4e012a100a875405d4c842410a953280772e54e415029d0c201217430a045aae9f652c11240a87218045a803650dc1125073126879632a077258c241061601829ee4ca810ea7218069fb25a81fec9309061f24ca812ec2bad9863090661f4cac10c8632807f4c84241ec8fd6b0403f58d41036e9d0e4100a8746057975210904025d51410097535042a1486011291b940800b87520402dd94015970672bd141961d358ec1874963b04aa43bbf658c24123d130009f03d8a801a8006bb87d93b06e1f58ec10ecb8580550e885b932a05d658ca81dcb9309040258c0c1000150c90179d5258ec12a300025d95c100b9750048d802e594010ecb758043b2d9601dcb63090512a700cb87604032e1c410ee0b87328042a5cca0100d97350764c84241286874932b0560bd44f0b3f6321090661f58ec1d97f63b049ac0442e1d0a01fd9743907661d0e41267005f069c00f72a0dc87439042a1cc201) (cond (Nat.blt j 6) 0x185ca74a045c45c800e00ad0fc00762100765c84241d9621090723b65e8185c962a043fb21601007ac8a8eb82a022bc2bd0b70b93773b10aa23948ab43d43f87987a42ac79c2b002ab36e23a3fa23813071900cb974045bcc3a61e4321650b0432e58e01b94d63b06dd358ec1ba7d63b0498832dd0a0185a732a0459c580f94f8edd758ec123c0cb7528043e4713f1fb85cb94a0402250c9e49dc6e80258c8011463b600eb00321d501521760b047d400ef0f433a1a501d524cac12ff2721b369d258ca812a5dba96590429d086011391683b7753960b04ed00b97d53b076e5d4e411673b100adcacae5f58ec1db97439046a04a449000874308041f41f8eb44e879c1fee9f6d2c11a10a972180401d50cc11e600d6433046845cc1f4036d0dc11a13270eedb321090549d0c2817c99772a1da4187a632a047c83f2ea2010c872180479c321482015c2a58ca010b96328045e82cc32a5d601309fee5f4cac197b632a05e07b0bc00b630305f85cb64a072a7b5ac1b64fd3b0459ffb2cc241ec9fb6b065f2cca810ec9758040172cb9fe6b07fb58c24100ed6330403f98d410f40f5fe32109072365d681d97e32b0401650a1141e08903c42807a7fb590e41 0x42a5d4a013790b81e838d8c5dccccc446e44b061691a912d1a000c97650469d32f00a10993fb0761e0433425007b07b47a129a9725d2813e50731f637412016cca8ed6b044b4017a0f03f726d1ea0b70fe1e21e50b54218043fb6d601849632a05282d76612813bfed98769047bc00660a3643a5b33521a730a04cb003250e22b40e42ab1e027f383064402bcfb8029d08810003658dc10f31a926200ed96506e9fb5ac10e30ed9758043faea20117516cfeb93090403fae5412bb134fe96309048af29fa5ac10660f30097425041a401be1bf0eded9743904022e9358ec1248690c2810110b50b616807a32107e2330fe00a7522050a8bc919ccf02c61298ca81286b46b83210860120386eb58ca81ba5d63b0432e8860121a530a048699428121a750a041dc6a401af1b01b10c00721ac07442a1bb42807503b65d4e41d97e53b0509794c84241003e84e803658cc100d9635042f04bc4dc5a0a80336d0ca754804b801f41fc7c069ca842c4017518a2418c9949b8afcbc02e4f00d987504c8cec83fb296013bf874b93b04bbe9721d28117817300de8394329d4a011e4076d975439047a09e8074025d494110ad81cc9941d47988f05f48c029c9dc329d0a01))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x113e0e50e6003b658e0134cf08d0c8d73af16c4723b233e16e00ba763044b09d47120cbed97a04dbc3b214a0185cb74a04aed39bfb2e5a4122400ba96304d8cd844a04025d758ec1232087530804d94d98ad800743ec78984e0a70ccc8d747f87754d63b0403ae3af768430a051d8c8529212e58e814a60edb84804032c125224788940365ccc12294b222533da5b932a043294860110df04e44ecab098f2bb5d681ed7f63b0403a937a4642231eb46d47b00408c947f57392b10a804e646954a762a050a12a8034e94e99181184a007630604021d80c14a34e247846547a0ca761804ff51d10932f65d6812e13ffdcb86090509832d50a013fe54b863a04dc03150c20100be48a47c4936d224061423d97e63b04fe47fd386d765d2813f94200602bd481941f8036942c2f84b822400025d0d41974d63b04adcfe01a0029cc90100a7322051e0fe802a5c9813f154a732a076e8c42413f000a73160463604232ef4af0be0e62ba0693f8201d01b4029c840106b721960b0509c025d09c100a942004036b36c33c4254264271ad1ef42943d3f22ae581bc33f43f53f6d87e63b040ed9f63b04fc2eb64ca81321960b040007632004ef80298c8011b84a22b03e1061 (cond (Nat.blt j 9) 0x55d8fe55e0be405311740ed6328044fcec403b6d9010cba438056b0036d8cc10cb632804032e990106553252e2ff0875208054f61f2e9281087420804010840412f50019c23703a75a75a45a83f7004a4e0fedb78054b94b6e1f592c13b45a52ac1a21612159d5a475a1dba750904688861d42810680cb8218041a2e358ca81b8d974a045e8b9818c03e93ee2e51ac036e9d4e414f857900cba74050b05ec3a5d2a4ca81012d0393fb659641fed6109043944b802ea4941ba9d61b0402a4c80175a932a0402a484014a34b5219650a05486582c13b600a952004ad6e9f596c15665334fc12453152f0002a5d5814fb00a765004036e9d410cba658076e9882414ee1f117f22f00a9746042a50ca0113edcb97690403b2e4c10b3986320905388c8398c8424126e13d0096435048c44fc5832e758ec17d4d94e63b04233336f22a5311ee4a5009981f41f91bd1c3b65942410e0092acf811b0f8489c8e08c82988bd1d8042936e4bd17e84a732a044f032e10a010cb8528047148d82150c2012e6b85d94b04c851e9380fa04942881f43b8029c848100029d50810d3ac3a804f62774f827827927a3790ee004d0dbc54bbcbfed7a06e35d5281d75e63b040469079 0x54b42fd89d6f423703e927a00db48c08c91c81a4de91f403e22fe34336e0fed93805280cb56d42c4027614690bcccb02c15956d0ec16d91fe152a4ec13c2e918cdc8dcd6f14a0ed18896e1194fe0d0d7f829ae9f54ec15e337900298dd11dc04263eac7ed96a04fa15fc2ad68cc327353fd6c4e5a700c875204f52252d521392e0006100d763004edf5cc842414f63211b658bcc9df6ea4c2413f84205a65f55a13e5088c16f063a653b4f857a0a6155f87201bd3e53e968892d4a4a4b45a34fd4fc4fe021d2a4ec100a743106e9364ec12d18cf896ad3edd52a4ec14f40bc3a15af5365a85750a147457900a630307e4c8424157b4f3a64d93b043521321a90b052ad5e93d13cd3d4000dba33076ebe4ec1feda309053c13bd3c400e85ad007543704321d4e010054300040150c8014e233f4ed57a4e1ba6d53b041f8ce0ce90f4000d9632048a04f4aec7b45991d07c402ea59410a9615d15f569bb58c424123507a5675e256a00974310418b6ea50e411ec17b749631a0562a500a74330421d0420132900ddeea758ec1ba9d64b04800a963005200fa63004b8fe8c842411fb16b1aa758ca811bf4e64661e316c4bc821960b0402a4848156a4c18c5a5442253c)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x43a1d52015312ee00c8763055e81eea1358ec157a07d53ddba962904ae469bf6ea5a41849653a0403594d41ba9d65b0612a54e810095327044d97a033e9172753962b058ed5a08e8013600a7523059fc4a13b69d358ec14bec8eda7a04500621050506588281749621a043880135118cc8cae9758ac14ea716fd4e5886810c4310b53e4b98b013bd5bb6d88424160efd6210907fb588641e87fd6b043fa1520185ed63a04214c8601753a62b0434244f02bd84ca93a040423ec7fd6b05d72d8a810ec7538040ba9d62b06dd758ac1b93d62b0552a4868184cb93a076e4842414e475cb92a07b3f6de810ec754804042413bfed6209052fee8f58ac15370000c840c1003210504018c404100632010661d842419876209043b0029d95015b24ec00a9752052e49d832ea0a015225b63e727700a98220402a610815b86403b6a54130fb81e41e83b42843c81ec512a358ca81243fb6a20100cec8a83017c98b9c4bf3bc17c5710bc018b8447d0714be1bc17b57900a9324042cc5d1291086582c10189c3848a48a088c3f801be07907526e23300a6322046fc8d94bd4e41d96fc2e06f91b91dcdb97ad7b4038f90f52432f238109b09b40258c8812300653785e15ea 0x44958942b7fb6a5a410b9849621a051f832104201c84d63b04016042f6e13314eb0a7321804029d008100a74120436e67d991ded976290406215a74428c1bd2749620a061ce58ac145a53c5ae53d003e45003b8018c84c10ef2bd21a630a04af805e35e45e50943218057942a4c86013f41662b30cba4080432e9060100a9412041c42a5d4e015ea0eb2a5007653205ab88f41e02a5d0601156c96859914c36e9d8a410fd417620a05e085410804000cba8204ce72a3596c166610f66f06a67d0a85408076e1d8a41100d9876290508551d8828154a873a0402950081002e4a5be56a5bd6a7418f95cd1496901e4b9081f12f93bc6696e58a8185b962a047d84fd98769054bd6d32bb596815c2b59598003b66160166170f00c4ab4ea5ae35b5795b138bc96c0ed4f07300fd965051f198103c057800a986604784032a594157400ca86104bb5284a973a0552a5ce815af67900a5412058bd592ea3596c1547621a055cceac1a080cb9848052812fe61358ec13d69432e152015a3b85d62b04194dfd1bc3b21520185cb62a04047b1b207957f7968078261758ac1caed85a042a615201854d63b0402e8973d62b055dc1cd1d40009875004eb615258ec15f45be5b9) (cond (Nat.blt j 13) 0x4db1be086a5428136c265fed950904f8eeb654e81775009532504022a4bc3652201fc3f56b83676613be7671fe0aa1fd2603661b62307663685fa2317ad7392635f600dc4c72e3641ff36622021a930a0488488888dda6b632a0429e61d8c2416b90b76328056af2df65ac17387a77394fd72572c6ed0b8752805ceceb03754b63b053e9d8ddb1abdea5881cfc6d13f407650054322054d1da55b9d9c012706b36700d9631040365d94100d986504572107a1f200d63240501f200db623047d432d88201018ed8f18f58f8358c860132c9876329041ec46f35687210ef5a41aa2a06ea72b00ba842055ee129d8e810051a77285796a566d7300b94266ae876d92b05d52486c1ed921090404e76ba0b87548059f839d5f1ca13d97d61fb6da816fcba6d93b05db9dbdc859a47959aa132d8e812dca15298828154a631a0402e988c1ba6d92b072dbb4ac1fed920904e631920b06e8f486c154a310a0402fd5b85b66ab00875340421cc860100a732106e8f64ac1ba3d52b07fb64864100ed9250594e486c1fed210905c90035484c1dba6529053a0000976330468c32e98e0100dba650505f50643218057d57d935f7513cd09c5e4b9955973866666215ba0a7624 0x5ef5ef8ef59c418242be4267f942563752f5fe43c096e998d98909dae0c895ecc855bc066966b570d974309055b40007654204a307c841ee231dba754904025d50c107c7af41f91f89df4eddac9fe4dbd32af2b276401ebc3b69d6015b45155bb58afc01950dc11e1c75d64b056d8e69fc1b63175eedfdc18d8ad6ca5d64b05ab5fd1798eb98b8032a14016257a55bf0178c3658ca0172b5af72a2b97277765f97a8005433547653a05d5318ec14f35a300764370463675b130ad51002550ca017ed06edba9549041d94ca017b4006530704363f76c3a66a17e833e00a9522049f4a81cc8077d00dba730568803729dc198764390569c02190d412aac75d63b0568ae97592c17bb7e010de80006320504380decdf401a800432060401d0c0c15f70de857c5bf94b003fb71011c0543760b040150c0c1005430504bbd9a80219418101de9ed83150ca015e9c85d64b059acec56915f97b1790052b774007654605df1b9c195b89a896a5ee58edbf93d55d0691a957a8fe8880694698926d7672a526f3b753a7aa76f33b5e836e4e027e2f837527f6e90dd848e823fd239669238225009d938cec8a8c9edde93f9df006f1089d5388ec4a897f1de53f1dec036a4ad)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x17633e46b07ff27e1e3b8d975a04182600fed95048f7fa5cca4106c54a721a043215060117fc8e975a05068c8281237010b02bc18627ab73a1b61e823b65cca41206dc6cc97fe065762286d95846ec6e9ecb2e3f9ac130d01d85bb42a58860173f060a46c8029508810617bf1b2427060f5e9a152586c137d734853962b07fb65da414770fedc48054e713614e811b21b1cbfd98a05ea365ff9ac1d85e62b07f9884241018c1ae1b85ff8042800963250438d994182d7717390ba865805dd1b83e58842417fa7b100f986506eb5d96814ee776669d87e96b054a5f97b2fe62c1cb8e96b05dedc9696e18a81ed7f96b04d90d9407a07ff76a0e87651ae7256be5787ef0e97283c8a45e4025cc9c110ff00258c1416255bb6616ba0096201041834060d5f9df85cbc3b9cc03d83c9cb5fbc07251a76e81ad46500eda6504484df06b95fcac9efc6bc492e1358ec11af3e90cb84180612a54a810ff84a721a04b8fb5884241774ba7d62b047a0ad99b401f31f40a10f60098633049dc3d8036e98c12e600dca670403718cc1065215f5dc1f9821d50e010737ee7390b773417d6f40725fb060adab51a9dc002e1d8c15f55e51ec46b2710660043101058fc0150c041679 (cond (Nat.blt j 16) 0x52e6d5358ec148c5b6ea5864123c009761304289e0637c294c820100a532404c0620a52108061294ca810617e9068061a9dfc8f58427701873fecb86905688c9d8428149f84e902a614a01264852d61b0400a84328040210c90100a86460421084201062ed6dba76190400a954280509655358ec1cbed95a0407bb7ba060eddc08b8fe001cc84c121bb58a41863d987619047ff661c864121cb092a61758ec1235236234cbed85a05ebcff4032e90812a92e1ca81280061ab6e1d8641532761b043294ca010a8532806e1758ec11f622500cb854047cc88c8b0fd08888a9509d86c17200a4210805e900290c9012007690618c18320618001362a3006210104a842ac010c8481004321405dd0685dd5dd86cdddc310c860113a1b30ec6722f8465ca4d63b040190c8011390063207046c46c9ffc3f2e92010064207046c41dc2bcafcec401d50d41654a93b0595358ec1006540704183c3654ac57417617d17e00753270419e19258ec15a8654963b053c4190942f00d987104418010c410100432040439039c00fed988057bc7a47a00fed8769046d003feed9620905093b658424117639cc46ecdedcbc02ea18414a82818361be1ae4b40662dcca582c1721 0x4d883b1d4a01013d0a8c186c6a136d00a975404a8c01d50c414a01f913a064bcbe401950c4166f57e66673b0f500a6435050e01c93e94849131062e7fb658641062c81878064d01ccaf14b01d018e94bf4bd00a9422041d018ad075873961b05cc6582c12a97fd7ac37a075429610a050a8c4281422ba3d61b0406bf0fedb48053b818fe074602802e10ca010085431040210c88107cba8d64b0402e1910100b8744040214c9814a333a5b000b8761042a818f5085210804032dd50100cba54072ffb5681cb7fe6b0550dd86c1527631a053f0210c4201531760b07f98c424182a531a0755398ec10b8210806e3550a81008b04a8d6772379876219051a9509d82c10c84208042063c9ed49e91f5b4804f0061bc1926ed9761904aac1dc1f1c781f42d08420170182507d2794e70782620a7079547610a049f02e018740ed852961b043b6d3614a81fe632190761798ec10119f2f6616812a30085422042e150a013f6cb8d75b0404b20a546b66c092982a4c0637570700a807107c0724bc002a890609c18e300a543105e95ffc9a92e8b42669581cca586c1061d9fbd1b10d5bb4150842017ac42a731a05cea5cf586c13273b108542080509d8428100036e9541)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1e6542190765f996c1771b8d973a0480a963080451a53ea532610b04214c420106795893b5d4c641060f93c4010582a961a057fc2ec3813bc2e0e0bd340062bc3f9d0a586c1743961b057f02e13b02d428c2e89282f4b0018e93761e70fb06f4e212000dcd1f419f75f90818e83726280029849449c97606274bded96519042a58c601437651a04c0b25f6317650a053942ba0a9cc6810b20b5d74e63b06e35d0a8101cc11cc7ed9751907b5944241087510804010d991c019ea76f476570365734fed6519043e1cac3e909d9468100d9175a0551f5db0bb95b4192506e076210804dd0dbc3b5d4a586c184a752a043d5a1c025d4cc1753961b07fb654e4142a531a06eb655281064b8006691c9550843208048063c402a4c88132a751a04ca584281751960b05198ca944281ba5d61b0402286ffed9f65b07d94c8641001964066cc197706099d2a54e81065e02d490018af065ac02a54c01060992801827060b5528842814653320618c2c8ca5dec9f50e003b69d01542960b0552584281542961b054ca586c153032e7ea0ed7548050910d82e8196f2f35ae438ba2d61b0552a4428174cba2a06132e8a8185cba2a07fb6442410edc74804182469d4b646c11bc 0x40db9610907f6584241675062ec057567a56f062d4000d96130490e942a961a041e440678467bd1589365fd96c118a062d880609c017356e1740e6063983b655201068a40365d4416270bc52852466f4c1d43b65d2017b856d060cd5a81a330608c70ba06eed7f65b053e5d0b586c11b2bb5d28142a751a043290ca01066dd7e80062c9ec1dc8197b1710ad4f4975d61b040064d8f8c02a10cc11675f60bb0ba066cc1a2a062e828c19fe0a55fd005ca12a4ca81064ccf836e4c864116453f3bb0b80689c5a55857e98e54ec19fb0628418b70b36660b608182753e4ee0638c2e82f403fe75cb93a0418e142142000ee93901a3e4f863f0c216f16d064bcee59bc0241d8187f0750c077e63f57d536032dfb5ac163d073db9651907f6594641d965109058d81b4187cdba751905fb17f4187d019994cddfdddc32a5d20106d06c7fa6a377f7ea1c1ab6d944241fd651090432d94e017e80060fed978046b5df15c04f9dc5de85836e5d4641b97d65b0419818c18800637784ab066e03fb58e01062bd8b05bd53a8081a2b4b4061f81e8186b12e0a2630067c4062c6f40628419e45e34c2e83210ca0106d0bb1384fdb8d654a0432e0ca011380065435055098c6c1) (cond (Nat.blt j 20) 0x5ed8043c3b011ed43a9d068c8150c42016e40659c5ad5a818f66e36e552a731a045e0006ad418be061ec1a71068f42671068b819e33c19e840000a43220500678019f117553616a069e14a8c4281431960b04020485d658428153200a7502055a404a95af068c56c41a3f68196b1badba9649056d10c08f210a586c10bc096432805789adc1873064e9bdd3fcbc018e957206abdad0ba4f06ae01aaa062cd4d0187006998b28186a0d5854a5842810fa52c5640046640688419b6a42d61b0419bac7eda4a04006885a432a072bb65281165943d61b041a670019b35a8068e04001870c7ed64a061f2e528175cb94a0419b0068d019af01de5a9c2b8021d0981064f94ff23b6de810872108041aa272a431a058d019a6069843b71d60167bc74d63b051843b1d0a0101b9819fd1ee060dc1a30d96421904183c537060e4186a2a5069cc18b267e067b819230621bd064d16ac29019681a71999c00fe3f077c3f17f1068e8ba01a63066b8cb019a9061c01aa006489afc19e57bc277060ed1ac196c6e13e44e746d07157406d7cfe41c0036594c1646b170bf3018ee062f42a595201069ebd950864153352f67a660786141a3f07a52606380182f08280d7e42418be 0x7b61d864106ad81a6e01f4fb06afc18e572f063b17c15e0da4cd418e95eb06ca01b230608126256b52a866e2ae065841962069f819b31e0067918ec8ecbf060dbdc19f82662372b66184241002d08d76e5d8641fd976190419f1065b8022c0098613048c446f1081cd1b97c41aa1011b03b661201065a90f00067bd1ac2a610a01116c19f32bb5928142a861a042e81a706b30210b586c1987d61b072bb61281102d81a6c6af00ac9300db973047fc19e33256a1068e4c2c6122064bc1a71064c01a6a066847dd0aa1c6811a3871960b0419a027f223063c56981a2dba7d61b04ca9c4281001838007432004021d08816340fc4d400d631405680018c40c10028018be0698019260699c19770f8069840197b43dd7b81a6607f068fc04637bc7bd5ef009854505add8147c9a0f528be0b6c18ad5395ac6eefed9439043069fd5d81a6b069b5bc10c57ad19c1a71068069d41af1b87d94b0418805a50629c1ae17be6ec7fe6ee2e6064a801ed171069a4bd019ff069f12d47f019fe32a760a04ca984281876910b06e9b646c1164007a510ec1bf2ef66b0688ffb6592414418a352f3205a20cba508041abe2f8295c020698818b0069d418f8061fc196906ae41a33))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4da4dbfb63e5ac136b0ed875804187706f742d91b04035d514113acbed75a05db1ae9db9aec1b7f000258c5410a961080402e584810062102043b6d86010096215057c432d8c6012c197d0a765180418fb0096515061da50ec100d76330419ea00d9435041b2fcb6d94b0552a58a810b64328049b4eac486eb5d928106b80006dbc1b2272a961a041a270ed87a962a0404375b94384395e30f20754328041b2d37d06da42d50ca013b4054320804fa0186937c37d06cc0995399e06aa418b66e65e906bd8581dbd51019293a63b406a983214ca0108ba018b62a4064b806e76e60b40c00b4064802c9ebc05b13a2b85d64b041b6006a8471b29f592c106480032e9d8106bd5d99da41ae175a942a05d8d29bb650864106d941ae507606ba4006cd8a060cc0427631a045941972c5d974a0419721f026b00a842204cae10e586c106aa98941edbb41a7b2f406bd8bd42d4842011fbb5d842a0761398ec101ae81aa7061a81aa6066f418776e9065b18882a80239009631405df41ab42a5063b81ae7ed64219057ddcd8dc018f0c5d964a041920069bc1b29065a01826066e47981a742612b12b70620a7310804423c066e76e1cc641ed87319041ab8069c0026f 0x1632951b058c6542c16232b306ceee8f546c1002e81be6070882f01ba546107081007b4ca8dccaa46c1742a91b0427b516706c981b3767c06da41c01bbe16806fd8006dc41b2606f8690b646c106ee41aa506eb81bb606aac1aba752a91b0418f22b8067fc1a22101b2906ca02673199d19d80187dbaf96b053a40c7edb6a045b59ca16d8ca81f963209058caa46c1edaf96b061f698e8100f06ed41bae069e8321d420106ea9d69842811b6ea44241feda91905d66506ddc03b6990100da63304075a910a061daa46c126b00761020449c321c420106bc21f58c681643a91b043e04a4000dba4305de40369904106ba41aeb63f52a430a054a984281643910b043f898400659c19e5065f81aef06eb4029d94810a76428041bb63a067b9864219041b30ba6d63b0419e906d9802e1d501cb8d96b0510a76108042a184201308071101a92065fed8619041ae9544876d91b048d804b906c9881c3981ae70f7632910b040290c4412330f0ba3d91b043b41ae8001aaa00a54330661d8c64176342a631a041aff001b6906eb0ac0dc81ae76b22b1fed7619065d50864131b9405770096103041af52f122906be9cf6eb6592816aeb619281162f9642190403618cc1) (cond (Nat.blt j 24) 0x19874219041bb0064c01be19863219041c394e854a863a040069b003b65901060901bf6069a97c803a1d5016ee0708c3bc3a150a013ea06a9661d90a41701bea854b93b041aad12f85a764a043881a7a0a5071dc1c2907507907f06de83a1d0a01561060a01861baed96a05bbc1b79069d31fae9281070841b7d06df004c1a3200d6437041a66121068ac0190c9010ed43280419fe6e300edb4404019508c16e200db43305aadb8c32d0ca01070c9b8c032e91016e30f87fd0ae17ffed940907fb6506411ad0f3879432a041b7c068807981c6706fe41bfa72a631a041c2b06fb18c6502c17ff6bf071846ad4a98c281ba3d41b058e504281fed41090400d64328051e41fc1bf1071801bf206be01ae600a8737041be306f9c1a6a0edb8580403b6e1010b9659b819b206fec1c2406da81c6106fd01ae16a40a006cddfbc1bac0ae385b0506fdc1b68542a91b041a829ca81528c828106cdb6e8c864101fc81aad00a8531041bfc0087536041bfd087310804b00a7313041bfe2f6e99464100ed955041d944201260fed510904bc0c06cb000a6dba610904ab550a986c1742a61b041be76a87e606a841bf106fce594c864106fd6e9b656c100d9515051ec036545c1 0x106c8ee1fa5ac1072a41c6800eba80041af900ea876043a9d9201016dbfb654641104f43072b189418ab070a81b66754910b04fd81c2306ff83981b77072a01be10e7200060841af307289c841a6506ff42d81b740b706fa81beb003f4db43dd6e83943072a4182006bc81ca1720069901bfc36106dcee8b646c106fa0da804b0062981c2506d86e9764ac14b43f3101af77f300ba84004fce12994e810bf001c715640b87538052b4da25d4c864106ec50a5fcc047d071cb1358ca8106bc178419fa58c8641f963219041c6bc4d863a072e3e5ac1071941c2100ba86305293b618864106fe4196f071e4006206c06ff41a2a0fedb28041839071a41b6106ba1be41bea063a01c655e2071858e41b63621ba8d96b041b7400a8650041c6d77606af83f8329d960164186c0a43208045cbd632a041be80cb21080449ecb58c681010954f40258c8c1639432a07a58c8241684f803a6194106ac81ca7341cae167ba5d94b072d7652c1072a81beb06fbf2ffa6281472fe93219040361d481bad874a043fb5d6012e61d0c641d74e93b06d75d0a810718832d48601001b7c070fc193506ef51a43e43fb616010c85428057cc006fc4fd29f2e92810f206fac18240f1173)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x69325ca81070fc1c3906fd72bae62810709400ca5408059e72badd681a8c975a041b2003b2bf66c106bffb3ee62810eca54806972d8e816af46d85cb63a043b2a12014a6a8cb65a040072f41af6067bc1be706080032e58c1067ce92e5ca8106c8c3b261601066c9acf725c864166a547210a0407a5601cb7067a03b2e8a01070801c750ecba78041aee00ecba40419e6bad630a06eb50ca81063b818e800dba53050d819e5063b9fbc193706d8c1ca606eec3b2a1e010eca738043b294e017f15aa0e107a06fd51e8037295c106d8019e20678c1c6306fa419e4ca8d64b047b54e019355317e843e074981d2d00b9756053f90c715358ec1060c46068b81c66102474067dd1d40466225dc87619041ca7072e4043f18ff5183b3f656816610018ee072ac4c01b7d06ab91c361fe5ac1064ce595086410a50ec5428059dbb3f61681011b810c842011b7dba963906e5b58ec10639968568968c036e4cc11a00633fb0642108050c119831084201067f42990b51980310c901062bd1b17f91bd80c18b577037977106fdddcc1ba1774070a9dd41a39160876d93b041c27066b01cb6017dd8658ca486c10f33e14bcdba921904706ba01c7366f07285d52a4ac1 0x1066f81db26980002610c4100a8431041cba060bb293b4ec14eb067e41a370ca4208050f5d8832a50a0177a06bdba9319076ea54e41761429310a050a54c681d653109040594990075c93e41ba64ed6f90639889018e752000206dd01bed071941bee073c41abf5250659c2cc0ecbfd7b041c2206dd032dd960106e8432e5920173006cbc1dbf74cb63a04a073b01ce70729c1c60067f41d23731c87fd6b05ea1dbc02a1084177a33a0fc842805500a7423059a41d7c076d8fe81870db7421904300d653404ea0ed41aff33e3bb03594c8241376001ab14f7071e4aa004e14f74bf4f8a4b762a0692e58e8100ba435076e5886411731dd528cac106aac1ad3067d41933dca5439048e1bb019f9d9732190419730eca7580418ed06cfe9f2d8e81001afb072e01cb3071cc1c2c067a5bf721fb5ac1071d41b3a77684a962a0529c19b56ff101b3b73a76675cb63a041d693fad65321905c81bfc006cdc1c23067c032a5c60184ca92a0429c025c8441549210a04bec32a55201074c36ea54a41009752304057a4ed5f5069e76d950e4106789806cf81b3d07181bb49bee5fb5ac1b97fd6b052dc3fae6201eb7fd6b04c0fec9880725fb5ac1197db972190612a5ca81) (cond (Nat.blt j 28) 0x402d94d41562201cff06a901d26072c81d25077bc1cbb073b01ae8074803a15b82fd5d81cfd57806fee96e58e8185b963a055d72bae1681cae975a06e1fb5ac1e97fd6b041db71a20039c1c7306f9429c1bf307e073d82a1e8d4fcc942e55bc399dc019730a6001deb06e81aa41a6b06cb418e5076fc1b20069dd5876e550e41101da806f841cb206afc1dfa7a10efecf985a041bef12654c963a0401850b70b80ddf81df74fd0e006efc32a10a01069dc1cf9001beccbe985a041bec064f86001c6a06ef01ced1c2c04806014c92d002a1910100a8744052dc1ded072a01a655fd066a4fa419ab4bb0af064e952e58e8106f9c1ce90ac101bb706ee3b3ee568154cb63a043e800b4069b432950a01071e8006ddba4219040290c801074b9c075d9b077841d2c6aa0749c1ce7077f81ca0068f41d635f50760cba838041ce906ebc1c7b00a983205fa41c3f066fce43c141bf0060f0183d0818b2340077d81da8077dc029d0841060941c69061f01871dba4319041ca9069911a52d1007a49dc9454000da97004036e5dc100d97550765508641141da1077c002a5cc8100a97420769d0c6410718018314ac067f81a3c060c81b37201c8a76a30d001ab6061d018a2 0x107a80057f076981c64077a81b7f015258ca8106ef81e69076d01d6f07a981d2806b941b7d075c81de8061cc19ff301af9fed6319041b2ced6f53b05fba9d32b0455b00709c8658c281f5321090418ee6b0068dc5bad652a04047733e429631a041bbc067941be4077a7fb594e41bad654a040070f42243078f41c2d4b506b982d03f005a7073c41aaa06a981be1007078ec1aa84b406aac1bee06f8032e5ca013f247b729631a0418ee425310a076d8c4241fd631090418e70709c00065321040194c8c10ed6528050e00ed6321907f58c864100d6323041c28764da63219076d8c8641987ed6b0419eb00fd7650661ff5ac177ffed3219054a53a16067076c402ea514157e0749d6ccc06d841bb6078a01d736f1075b81e6506a901daa63c7b80bd0a9141ca606fe1fdc29c2a018230b63e30bf0789c40798402e9d001095c42a9bcd2902b82b50d11841bab3e9467015b82e80072c418e45610bd4b57bb4ad001d27072fc1ca4068903078f41c01cb00638d5801aac0bd56e4b34640e2062e01e9ee8010c808147a0ab07888006c9418e300ba747076e9d4a41063bc19bc077fc1ded0b83b73fddba7219055a61329ca8101ce81d23060901aa0066f9cec1de8))))) (cond (Nat.blt j 44) (cond (Nat.blt j 36) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x10ca9328051e41974137729431a054a4c4281d64310904013275ca94a04f077ff1fae5281001be7064e13f01e64076b4021d0901064e10cc1b36061a85bd1c428429028c306bb41ca985ca94a041b61001ca80629c4e11cc006ce01e6f0a964280402a59101072ec29829c2a41ea05819ac0748c182a0ad066a01e3f075d01da506dfc406f841e3e4f54c4e81ab7067a2972dd2810799c1db806adc1e75072911d81e6862d5f7079e81d7487cb63a04007b841cec073c69ee19281072c01b74079c82ec8163669f2e5281072836e508641db94319045d41ab1527431a07253b4ec1a5c942a057ac0074a85d90eb9fd6b072bfae2810003fb6d0187fed6a052c03e1d4a01135d97421905d6590a810f87428076d90864106eb01eaf072ea9ffb5a810fa73280490ca9638041e35cafed9a041e670fca758069ee58e81a7cb64a041c78cbfed6a043f2e620101fb6ea7b5ac1a8fed6a041a360fa8758041d32001b3606206bcc1b6706e981c6e074fc1924077c41b3c726074c41beb061e81af0065d8187b1d0a45078dcd9fb590c6413ea063b60a58c6815c192c5ae365ca8106fd41a69001afe06c954a58c2816e26bb07a840070d81b2e064e41c621c193a6e1 (cond (Nat.blt j 31) 0x1078f80358c9410788018e506df41a6a0639c1d32006532705007ac47cb6e5d4a411f0072d418e8106074801dec06ee47bc18fe549321a076ea4ca4103f58c8241063cc4063b45066b87240073f018fb0649dd7258a81063ec1d28063c152588681063a832e552010ec95480419a9db9532906572d8e81415320a076d8c824100014c8481067bf594842417ad062dc18b8003bc1ba106e8801d8c88106fd01ab50b7077b18ec1c630e2001d950a0107bd019740096545041c3507089ce36e5d524107be81ef507cc4fac1df47660708802a59401067bb6e990e410af0a806ae01cc3073c81b3f06de81c2ddb64309041de5079dc1be207b981cff0768819e5076dc1f35441d6620306e801cef0738c0061633061b81a2e0a35376b5073d81bba0bd07ae1d07cd01d2f301de73c1db62040e806fb01c2b4ae073f82fa1fb592810e0fd64319051b80ba9fd6b041ce3ecfba8a061f2d928107adc007100b6435076d90c64187a642a051992902d82d00060c01b68079d802ea1dc106ed41dbc066901bff06a27f59086410bc06b643880076e41cb8076a01b7106aac32a54a010e1f2a5281281eb57c1bfb0b8036ea50a410658c1969009432004ad9d650ca81 0x1072e41c7006efc1e2c073981e6e076ec1beb85a742a058f41a7066312507cc41cf272c06cd40063e01b81ca3072901cf907bb01f6b07ad8183407ac43e1d520107e9c1e2906f981ce3063e81f3a065c81e7306fa01973065d1620a844e81beb06fb01b01c3f06c801e376a606ed01cae521069b5ad04841f2f0e522f0c2073b41bb3137067f81f695e2132067983ec4c41a261300fc073c01b33001a27073b45001bb7b97ed5b041bb507d9bb54c8641001ceb06fd16c55f15dff9950241008141e3e401e6dfed6329050341e2f063d01bac0739ddb818f6759621a041869416c1f07b808851220063e0192407b84014c4081063e419bc7019e1061a419bf073901ce7073981b3a00193f0668c1d38066ec1ca306f801be1070d01af5464078b01ba9069881e2a0f607c902077cc48c1b2f06ea01b36001f64073c01cba570072e7f594c24107380000fed630403fb5841072fc1f29101da6074cc1c7e06eec1bbc06bc03c81ba70789c1ba406fa52072f83f802ea55c1072f01b31073af6e994e41077841f33001e32101e6117b58c82410788c18e806e801a6d762063a81be534539407ad47d861f5072e818ed063d90066dd2007a82c5626c078c0258c8601)) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x7b5950e41554073887063a951cc86815c590295042010a8410804315042012b6e950e41063841f2e064074fc1b71036e9cca4100a873604376e074f1ca1d8498a92e60e81146001b6c061ec03660d01876921b0430659372e58a4176d0799c8f41fa4063ac1f22063f418e0063ec0839621a0418e10a83108042a1cc601068a401d8c401001e6a07cb41eb4077e41f68070a418eb064941df8074c41929064b018ed76b15dcc0076a01eab064e36e5d8a410649c2a150601063a81925417320a041eb0db97329041920001c81c260a7071e81cfa079c81afc079941c78079a885d8c2817fe0668c02ba173070902941c78073e1afc1ce753a6b7401caf07298f073f801d9088147e4a813bdba63190419fd07be41f6619ce44075fc1ea2985d64b076e5cc6416b61c0069d81d2407bcc1bfc07ecc1e3d0a54208041e3d158fc006cd03078ec1ea5077a81f3906dac1de9069fdacc1a3a13b65cc641001e3a071f98f109cc42810a84208043150820106cb717661281001bbe24007e8c1d69070ac4911e81b2907431080439c19ef6646b347313a85a642a041d6e077801d70078c41a6a00a87240696e5ca810a82108041ee4120073d6d7660a8106c98007ea81ef6 0x1079f0ea81f2122922700b077f01b341a4071fc02e59101078ec1df50b9432804282a07bd01ef607bdc19270097437041d6707ac01f242a60097325041e7707fb01f22064d1dbde901c2807ae01927065d41efc075fc1ee9073b25d3486c107bf3661c8241063d819600075201065cfb4ac1065cc7f81c250ca5208041962001df107bd01ebf071945070e0283007bb41da0071b41dec071d01dee077bc1c7b073ec1dbf077801de2081c69073903f01dea120001c76073c41cf3ecbfd3b041dee071f41c7e001ca1072d01b900c1ef10718ae5f592c107ba41de5072c41ce0071cc1c650003b2e541281eac07dbc1e3b071ac1ffb064b402a61481070c480b9071b81c35077a01cae071ec1e25ba7d32b041c7d071f84071ec1ca2068077801af2070d81bbe421630b06eb590a81001d6d075b81bb0071f365f992c1071f3f990c241070f01cb7006d42902cc1ebe07afc1bad7f1065cc19637a9001cb0086d028c6d82c8307af41ee019fc0d002c01f2c072e01c2c07fc41cb607db01c28060073bc1ceb067881ff2076dc01b20b007af018ee7ee073b85a41f694819a20019200a97438048b1c1b007f1b20ae0ab07ae41ebb07af01f3807e940364c9c17eb) (cond (Nat.blt j 35) 0x41d0c8201076901ded0a0f83886a81ce80c1eff072f01e2f081e3c7311b416c17316d01fa08c07805b0007cb81d2a101e3a859432a0616590a8122e22d1bd2341ab01cb02a1482011ae527310a045ec0076cc0261d0c1181ea40679615258ac107a90286c52676a07bd4aec1f2626e1a332277d070e43b294a0100a8522041e302252282f807890c9c192007fe83b210a011a15b807bcd58800a0b36dd50e41220133076981d7577e076b9da02cc8fd4b42e47ec7e819a6262014065bc1c42b03f81e2907ca41f2b07cb0c078b8abc1f31066f802e5d84107bec29cbc98bc1c74081eee072ac1f3807ce419a9072dc2a8b841dfe064ec1cc19710a912312c077fcb88007bf81cfa2fa074d829c1c819ac0a9067cc19f42f21b6dc842410748032f407cc0bd69325ce81001dfb2fe87cb62a041ff00002dcc94185cb72a06932dce81066a41f292f9001afd078901b3ca9b963a041b632b007ae81f2e064f41b64064fdde9ebc1ff707cb5e9819a007b8ea2e5d681071a01d2b1019a1070cc19e9141972065c41978073d81b6707a841c3207c98182622ccae985a061525cec122c06688eb40065a4196707ecc1fe1001c2f06794196d87b962a04197306d881fbf 0x772d90e4176d182073d169c28e027512f1330028330074202041db50a2e01e7e1b5fd64209047f296d90a817e7001ea307698e881d3307a881a3406ee828bc064a428bb06cdc974390402752730a2e81dbc6028b9063e696e612817b737ddcb9619072e7f5ac1079f9899b84df5798282a07d841dad7630a2c019c195ea372e50e417e0a5b842a0696e50a81dc94219069fb25281a8ec94a043fa9d6017e1eafcb8a0772e10e41004b42a5d42010709019b307df01a7d732073e418b00a1841b6806da41b6a17e0a726b070d41c370673ad501b6e079d402e5d48100b9754041bab1fb073d802e58c8107ac899499028a2067a01d7f07bc5007ccaa2e5928107d881ffb7b906ec43077e03f2e8e017fc07f991c4bf457f20a29dfc4a88bac023f2680a1a828a653f560076a003b50d4185b964a0696e592817a1cb5ed4b04032e140100cba52041fbf1e8071f41c6d2ff06ff01f6e7bc11eb55e168c1ff22f663ccae984a045d984219049cc1b6b3f4001e7a07ca81ee787b963a041fe90a09c1fee3f22f2271638cae974a04007ac81ce2079a81dea0a0f88cc0067881e612e207d9150bb3266636b73282f11be336e5d0a41072d01d169c1d0842010a1f82870))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) (cond (Nat.blt j 37) 0x1078e7658c4241078e41e60070581e6f540365d1413829280a3dc1f38dc96439041f3b0ec9658041de8fec9439041de91c282c070d942109040329490187c942a0428b9077cc28a7a5c864a0766190e41021924cac1964d32b069f219281077b01ded1428b3077a00068dcb7439041ded075e05a01dbe101e32974d32b041df8077a41e2cec9fd3b041de400287187b742a041e38078c828ad001e610a3ec403661d8e4107a8428780a2a80078e16fc1e3a0019e5063c56d41bbe061d003658c0106cec1b2400d763204193200d643104036e4dc100da96704036e59c10660a1c41fbb0a0c0ef41eaa0768c1937076941baf07c8c286607dec1bb407c903aa1d601076941da60a0981fac0769c03aa6101344081eb307ad4282307adc28e83b6073fc1eb607788007ec81fb5077c843653b307ad8ed41d660699f725cca411310fc00607ec01fb107ecc69029c3fc1de3a4b973a04d8a92dd8e811a31a9077cc283c125dcb7629041a7a068c9ce5886810f812712d06794006ac81eab27c0769c1de6769631a040190c4c17a70768dd076e04b41eac076c8eb025d0c6010ed00f94b074bc1ea91b0076b01da3077881e237eaa9ecb6a041f6d0a8720805f8028b3 0x1fecb959041ab900ba933045a4283a00ba953041fa607df81bb00a4b0297b0a4b428af0c2976521a90b0428e00a3fc1c2b07a9c1bad068b01bb20a4c428a20a49c000ba7560434e90a4f41eed0a4d8293f0a2941aee0a5f0292f07d9df9dee254c8424156d0a4f429390a4ec1ef007da01ff207a901c2101889aabf64c424107d91d6e4c6810e875180404390a2b50e81f2743bdba2109041e2107dfc28e207fdc3b28860107dfc1f41e210788828a20a0a01e2307fdc01d948810097531041c263e79873109041e23601ae1078e8606794021d8cc1dba7639051c36e1d8e415ab079dc28f2063168075e5307aa296e1928100287807a9001d8c58107da82935541cec06a8c1e74201e301ab0788430a5901b366150e410a2d828e1079f828f30038151430a3c803b2e1010a2fc1ea4079e41f2e0321f4cac1078901e28061003481e210a3b860af078801e790789c1dff078d8907a842c000a4d8292507d981df9401f6a077e01dec077e8a00ec984050077fea3b25a810ec8658065974cac10aa077ec2a18c201dc86439041e20077e09c72e7f4ec1dcb86390429c024f0a0d0a0a130b0a3901dfe0a2c8d380078e0286e0a907ea802e594814290798765ff5ac1) (cond (Nat.blt j 39) 0x1076f42ac297b527621a041f740028290660670a2b41a01a46c61dae52c10a2841a41fb706fe028f7081fee06b0a6f81a82929071d0296807bc01bf6069d41bfb0a5e828eb0a5c000759c1eb6141eef2f40a7941c6c1e00a0f4007f9002e9d9c10760a6d41f7807594abc1eed182825062d96f53b041eb3fd9643904d88bc01fab067c46f01f22fd96539041ef907d9c1ffd07d95d6e4ca810a48804210a0ec2d41de5231001f7b30f07cd819ed341f6407d88292038296c071d01c01f7220707fe8bb01fa707bd86e01efe01a583941d3e06bd4036d8dc107b941df90cb9328076e4c4241182968071c2e9ff5ac106b07db4aac28b50a5881b6b0a0d41f761f6e590e4107cc0b981fa10679c6c81ef81c1ef007cf81b7607fd01f3c0a3eadd74cac175cb32a041e781a900987ca96a04283007dc6e5b54ec107cac19e2db96539041f3807cd828f475a962a041c3eb96d32b04032a4cc1079c46882aa5b2cca8107b0029360c8751804293d076cc9f8292375a931a04293a07e9e6174cac1ba9fd3b041e6b00036e58c107eb81fa60a08c29350a4c02938076b828ab0a4d81fa30a18bf6ea4e4185a932a041bb606ed028b506ee4007f97fb2e4e41fecb949042867 0x42971021da4c2c11c869d8281bad962a041de803fa590e410096425058864c2c107fe829690a5a8296b067b800a1f4384507d9c0069a9d0a2f828bf07ae4293a0a3801ebb0a5e4032a61010a5e41a280a6e41ce0073881af3070079a0506aa028320a0a829af0a4dc1a7ff98763905ac04a419eb0a3b029610a5f01eb60a1e94ac1f33199524cac10a4d01efa07ccc2068f99982826223078dc007fe0818703fb658e410f00769c1f2f876932b0500738372e58e4134293b07ac0507fd01fb8876d94b041fb96a91220a4bbf650c241216430a040068d402590c411630aa07b8c1ee1183f81f37062e43f41eeab85d32b041ef307ce81eef0c29750a69f21f592c10b807cc41fb707acc1eb1001ebc987d64b041f2c07ac41fb507abc007ba9932807ff05c47d01e2807cd03ec1e25fd9763904292d00283906caf65bf4ec107b9c296d07ae4297b0c2a81ead237001ea007fd8297a0a90a4881faa141fb323607ab2e1f4cac107adee5bf4ec11e74aa87cb32a04297c010d29f2e5a814119929800a1c829350a084297007e847a0297400fecb50419e6feb876904282900edb8605995107ac41eaf876d32b04f2029790a7a0297a1419432e58a010cb9658042866)) (cond (Nat.blt j 42) (cond (Nat.blt j 41) 0x4a074c53f08072b01ca807d981dc29a9ea9fd3b0431d88601c7ea96a04007fc42a3a0a98c29a906fc82a6c0aa802a330a1ac1cab0a1b003b64d41ed9f53b041f233feba5d32b06e9b4cac106aac029d484107fbcc9c1cf00a3c994a4c2c174a652a04000da933055e01de300d9324041d23078b029b80a89c1ae80a8a41b2406ca41b6f070e01aef0a6a41ab706ae028a80a5f0297e0a2ac0ba93209041f7ddb93209041ca2321950b061daa4ec1dba950904296c2040a0f43d028be87fd96a043e1d4e01002a640a88c20a89c29760a5d02a2006bec00a7a01c790a8ec2a290c29ae0a7f41ff900643030428ea0029eb0a5a41af8071d8296b0a5a81c7a0a5bc296d0029f3edaf93b041c79071ec2978001cfd0a1982a2e0a8e9a8c29736a40a1901a2307ba01cfe06aefa61d8e412600a6cc1e740a1b429ea6a70a6f100093213041f6ee932109041c73ba7d93b041af1564b76d93b065dba4ec106ce9ae56c81eed0cb7648041df6d86e93b0429f50a5df2ffa5e81bad832a06eb618a81075f7fa484241ed8f93b0429690a5cc29755ad0a597175d9281d76e92b0404c4b01f610a58829662c29ed0a5bc296d5a60a5c03081da306b941ded06cc00182822720 0x400a29828a87780aae429fd06ab83c82a3f206942a680a9d8006dbd30a3842190ca010a64328059ec287906cde1da552c10086546059f01afb0749c2aaf102a7b0768828ec0a2841da40aad1dcee9b652c106aa1dd02a3907fd428f30e80a9c029f70a9883b3b650c241002a640a5f81cb406ba029380a1e61daa52c10ab902a69dba9409041d2900a9722042a6b721940b059ecf9c28ed0e87218041d3a0a89c2a6d876ed4b04286b521940b07fb50c24100a9524041d72ba5d43b042ab7001af40e1074801e42aba0a9b02abb0a9b432e9da0100cba72042a370a5c41ca70feca7804293e0a8f02a600a38c03b6e08167b0a98d789ccc19c2dc190036a4dc1da321090520cba518042aaf0a9b802ea554106ba04127075901cbf1c2a960829e0341ab4002a691233a1240299500107ce9a0a4a829f90a8c549c40029f60a1f94864c2c10a1f8287f004881d3f76d072ebfb6a4e41421930b0428c29a907fc0f642930b0450a9883f0292fca9ed3b042a6207ccc2a694ee934cac11146908281062f80120072bdd69886810a6bc29ad072b5ee8ca65d94b041f2e07580e0028f8242a695f506b81ee01f220a1cc3b658a010fe875804287000fec840403faa101) (cond (Nat.blt j 43) 0x1074942ab60a7c0cd029be07dec1f7d0a3b8847a07b8450a9f82aed0abbd09d10a2b42af60abfc2b3c6c1de0ba7ed5b042a7e0abf7b54c424107be46a365b94ec10a6d428a2013f01de57f375a732a04029d49410acc81d3e3829d207eec2a2f0a1d88b028ff0130acc02ae20acc510abbc2ab117e2432e98a01077ac2ae7da621090402a594811a70ab8c1d360b10076512041dbe0a8db1fae9a81965d31b047fed31090403f8085f4307c802b00076842a6e500076e02aae00ba931048801fec4e507dba9ed3b050c03fae9e010a8b7ae7f4ec1c7eb96a040854932b055d828740a1d42a680a8b42b240aadc5c41d2f3ef2830a9982a81db107707ea42a02a42aba0a5e400769c2ae50a1ed28c1d234a00a3e42966002aaf0abf81d2d20019484c100654250428a606c0aad8406cbc2878074eeea754ec100a6326041cff00ea76594c2410a40a1c42973036e98864107bb5e9029720aac0286e0a5c4006bd82a7556b0a3fc015080810a294287a0a19c2a7d0028e72018606a30a3a028a1d98764904a00d964505a901d2f06c9040abc02aa33c2a6f0a6a41cbf0a290d0a9d4e074d82a7941aa8fdb6e1d9241401d690a8d82a7c44287b0a38d30a1ea59750ec1 0x429e70a8dc1fff6330a0f95cb9ed3b05794007dd4025949414c3f21d60107e9c2a2600fc98404297b85a962a0429af0abac2a2006b8c2a31082aaa0a2d83009f48c02af30ac84022e079c4b07d8893bc0a0c883c283e06daf25bf4ec1064f861e416d964fd3b05d6e58a8133f0fcb758042afc0abb9ad09ac2e190a010129043700a2c001a10a0d42af90abac0074d8282d0a5e81bb4a5c964a042b6c002a396210a7e4236b1e90a0c8e0a4cc1fb416f3b20a5d01d340ad901baf00452c06d82e5bb4ec10a6cc1ee5181feb07fc4ec0282f0028ec2210ad8028a7180358c80152906cf725bb4ec15e507d8c1f620a0e0ba8c965a046d428fea7b962a04700d8c30a3f02ab807ea48941ff90a08028353aac85d32b041fbc07cfd78401060a5e43b6a16010a7a4297200ca8700488429a907ff01fb93a600036590c10a5a81fbe0749829a73a407efc04710a4b02b200a28c1ba333d074940067f028e606ed800aa8c1fee0abc81eb207cac29e307e802aa607dc4297207e8828f30a6901fe807f983081fb44be0a39538428e706dc018e34e50030a2a41f3307ce45d868c01c1fbc07bf828e306db828e50c006bb1e1af0a39029ba0a29fb6594e41141b6c07bf00)))) (cond (Nat.blt j 51) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x4286d0a1bc03b60d4107852c07da803e9d50107dac3fae96010fa5218042a6607ba82a77062cafed8a047cd4b002a308283f0a5fc28bb06f1f90a2e81ee90a4ac1ee80abe8042107fe828280819af06d2c28770aa942a630a4a82822001f3bed96439053b41f4ee429f00a3e42af80a98428751eb0ad8c29bf1bc3360a7842af707fb41b740abec28e9182afc0a0d761f8cac1002aeb071a50dc2aa607aa42a3f0a3e53f02b730aaa41ffe0a19028622271c58429f984a521a072ff65e8107aa81ba7d96fe3b041eaa0a0c35d78cac1006cc1da60c2ae60aa841f7b07fdc2afd0a5a829fb0a7f0283f975d32b04283c0150076212042ae00b76218044cc9982ba50a3b02075d828300a6e82a360720a7940141a8287556e2819d0065d81f3662b1fc00cb877041fa80a8b8032e1481079b4f2828a71f20a58c287ca8cb75a040408901db307ed81ff14545d8c2810aacc321442010c4c9985a621a042af90a6f400a1b559bb5bf4ec140196d07cb470097647047c900a4097f81f6f0a8b86e4c8c70a0a07a82b2d0a1e920abfdb9428ba27c4bc0adec00a7ac1913c42862a7b832a0403f2e9010a0cb8fd3b041f2a0aca42a275720a8e138400623c29b507da82a26 (cond (Nat.blt j 46) 0x42a750aac829e684ca63a042a7684ca73a041ff5302c2e24b801cf6765101e76493c4bf00194c4c1073882b740af9c2bf1dba532904074a621a05d298c681ca6ed2b0658f486c1073b40079fc2b6cfed5209044a729bb56c11b0001eab434073841ce2002b61071902bae0adf890ab9bb658ca41db96329041bbf0abd0fa01b7f067c802e5d94107fd81b7c0a4d020acc42b2c0aa942a7f0a190296c001d6307fb42ae60a5ac2b3a0a18d0b42aa442a0adb0010c400143ed97310907661cca41436001c72061a81ca22b10a20063210042ba1072a5f06eac29fd06fe82a5906010ade00365894106de87e1518c86810aea01ca40a380ab10b029d88201060ec7d4018c4001ed9320907b64c4241416320a04ff429d042013fe36b874931b042b300acacb0acbc0076d41db60a6b829e59832109047982b6967b1212f800d986104ae81f7100da6370403618dc10a3dc4d87a82afe0f80708c7c01e2f0b30adf01ea307a901ea54b90ae27c0ad5c2b2907d982b7652c6764870abe8182b00a7646042af807184a801c7b65d8e4107efcf982b70381ffa0a7b028f61e908187607fdc2ba20ac8000a4941f62362b5d874a042b22ed87639042b25009e82bb90a4807 0x17e60adb53fc1a83ae596012b30a1bd4c41bf50a7af72e4ca410b0a5d52e4ec10a58028a8442abb082c610ae941c3643e0af9c007db81d7c07ff01a3c076e848870abec28b80aaa81ffe0a8ac1e780a0802abc0708002150481075f7fa58ca410ca74180723a596810ec8418052c418d28400ac942b260a4882be00af852bf72150e410a1a1ba836e50a0e01fe70ace5fc76618ca41003295060147700ca754042ab10acd29321ce81201c220afc76e1cca41db87429052a02bb5002be20acb02ba10a7ec296b3794750a9d02aec37a0a9d41dab47206a33400763120528040af802bf2dc8732907721d0a414a40aec400a5dc1a02bb04a30018b1073a4d941a42d8c860106b00ba6370442f50b0a829e00a76418042b6d06ff82beb23e0aebd0982bba0ade42bb946dfd93209051a41b400b0f02bee7240b0841e2a079b42bbc46b4f51372a93361a9759321a049d802a54481069c02f1464c82811800ae802bff0ada82b65076b82ab30aaf8287b0ae842bef0aca029ed181ce00076534047acbb61dbb4ec15ea0614e64ef0b0d819bd1e26692fb749321a07fb4c8241079f13dc00abdc2a7ffd9632905306fc658f54ac14b7dba6329041bad0aac028276ac)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x10a5954f42b2e06dfc28b506e9400aacc2ce90b29c021509010b3a41b7d0a6bc1ba30a2dc283a0acb428b400b664db96319077258c6410aca5cf82abc0a2f36e9cc6410e172592810ab981bbe0a2c94bc00698c40076420054cc28b00a6a00072fc2c3d0b2f01a61d964319056dc32990a01068e5348307631080419fa5210a8b403a71b0061cf29bb4ec1001927065861da54ec136cdca7639041efa6f20cba718042cb30b2d02c6677c0b1e42b6c07a882c341f02680aaa1bc15b4fb0bdcc84ad028e306bbc1baf068e031d90a01307f050b2b81ce8082c6a256896ec2c3a07cb00062f82c6707ae9d64c42813250aeea58b4c6c11469c04be067bc532807adc029d44410aedee974c6c1c76ed3b0468c00b188bf15e88896986881a29964d31b05ca99068100eac2aed0edc878042b27002c710afbc2bb6071982a290a4ac2937063d819300afdc2bf8fed8639044b4cf019210b0842be00a5d4ea029aa2b1fd932190772dd8e410a0aca8c28b2a5b762a041ba9752931b04cb44072e8a8c190c4201fd94319040062fe96dd9281426310a0539c077906f9c2b3b075a02b3c0acf42b3e064072d01c7c0ade369950e410a88c1f3500a96560590acf41a01e81c38 0x1db87439042d2a002c6e0a7852b8cd0006ad8dd4dfcd982b770b1b51cd1bc2a38a8ecb6a0402e19481676e190e41002caa7bc642be40af95a8c29bf0af982bb50b1fc2ce00aba02ae633451e9c28f84ac40c3fc06fb01c3500a5424072974cac16eb6681e46691be66506ac2972e5281a5c642a046b3193b4ec10a0cc3fb19601a8fec6a07724c864100c865204e864c93b04006a061062009631304cdb72e4c641081aa50660645760b1c42a360a3b02c7b0b2a401b20ac995ac2cf656f102c7003661cc641067b82c780b29800a8ca1ee592810b1d82ca4002be63f20c1899ef6618c6410a1cc297f00f9c19bc0b1a4c8c2a2e0a5dc28720a86428041a7c6605f6642d31b058b47b800adf0293900a8765042b2a0aaac60aba42aad2310b3d02ca60b29f6ea5064107ce48c82cb807b8818ad5f9069c81f6d0b2a42ae25fb0b2ac8d7fb50c641238ba6d43b042ced062b018ae963d41b0418af062c00285d42ca507be028fb0ade4e882bf9061b82abd069d153334c28e2202ca20b1dd6fc1fab07da07969974cac10cb642807aebf66c16acb64ed3b047a323fada81864a93b042c700002e9d9410a6c96dd88d4f81ba0002c7e5b62c2c7910ed419aa086a01a6b) (cond (Nat.blt j 50) 0x129d32d4e8107cc01afc002d780b5e4a7bf00b9635042d8fa81b3837806ecdfb41a26068adfd41a290afd02d3206bd81ca9b96d31b041ff2071e0193106dcc3f01afe3e226e3ea281d94c6012edfd53109076d4c42410eca64807b2ff56c1a6cb53a0400aed4fc900ed3f5876b93b0429f20b606bb4fedcaa4c68100ec0ee82bb20afb400e70b60aaa001d8c9016340b1ac1de407ea41c660b4c5e1c2d6a0b3f418332a90b08c1f390b3ace842bf106bbc2cef0b3cc29ed102b3f2a727c3a907ec3f6ea52410b1c8fb4192366f0b3dc1ae80ace02bea6712abb96d43b041dc03ab3b500fdb95042bac07b0af9c2cf40b3f02c6f0b3b996360b3b723ae9a81001fff0759c2aff07e0abf4dad8d040afac2b7a0abe82ba4082b320b4982853f01bfd0a5ac1c230a315eac2baa001ae83a73b10aa0aea4032a5901376002bf80afe51bc29f30afa42cb30b2d097bb20280287f658c64142f3750ae983081ae50a60a45b60b2c42a760a9e42cbc0b3b80382b665ab0b4d96bc40b2c00062dc87319042cb90b3ac087c964a042a710b3a42cb70019fe06fe42cab0718833c00608c1800219ada84709d0acfc2d2f0002e6198100b9633041c3ffecb639042cbd6a4 0x15b6002d61da75439044941b20002cf10b3b02c650b0fc2a240acb003bd1641f1d963219041c82b320b5ec1e290b6902cef079b42cea0aec42de10b18c2a200b4981db807cd02d7442e0b2b42b726ac702b734c2dbc0b6f42d6f38015084c11588d2aa58f546c10b3983298ca010acc02d740a0d5da76e94c6410b0ac2d7f76d0b68819a61b6066a019a9001bb406cfc03659541d965219051a02d6a06cd0197007fd44501de94f654c8641ca9ed5b041c230198c69c3299520133e72a651a04282c2a77600f9001ce15370a598182d07fbd7dc02e98d41181976876a32b041be92b90ff07cf0182a0b0c060f776d2a500d532305518c4281076fc1b3363c471338011841eb20a9d59d01be62b6103c85072f02961060a0036588c10fb07ce0a8418260f30b0b213298a8101ca11d82bef0a5bc2ba20a0c03a01e66065cc006e8c1a6a06cb82ae90a5e41b2d0afb82bef00ed65505cba5d354ec1fed5309041d94c201002be10af8966b428283c43807aa4036dd54106ef060b0842be6061fd962190439dff50b01cb1542931b041b7b069881b3106c9829a200fd95504f8add354ec1248002e8fb9fc438dfe41cad06de01a3f06c8c1b223ef1c82403f59541))) (cond (Nat.blt j 55) (cond (Nat.blt j 53) (cond (Nat.blt j 52) 0x42a602d1090a02c2b0a8902daf0a8b428a7073942d77072fc2cad6a30b0f00196841f3b0b88d8c81d2d417630a041ce30aad81ea00a8ac2cab0ad941ff40a9aa0a9d06810a3dc28a7ed7543906e35d4a81002dfc0b4f429b6072fc1cb906ba19f4d0b0d82ca70b5c449bb61d0e410b6a02d60012d12d88e12d42da7079e8029d89010b08939c29c842013fe140258c5c122b076806841a626670b542080429d08201575065ec2d3623506bb00876931b061ca4c6c1082d2f076f85dc1cfe002df1072c02d320b7b819710b4dad761ca812310089c2cb407b842cb51f3002af2082be70ae8c2ba10022250b2cc7c40063bc1d225420acb442790b68c8dc2d71002d2207a802c7607bf82ce0070ac186ded962190418644400aca89d929089fb64c86413ed0a7f028fe0b4942da7001a3c12aed96319052e47b41fbd075a81bbd5b30feda78041d232f90f10aef8c282d7c0a28c28a563118010c85810043102041b280a43108040108418157d0a6d42cae0accc1d380b4889cd3e57d41bad5f263107cac2b2267b281db9063900074c41d2b24183d0b3d42a6a3028dcc5cc8fe42b320b4842a2a0b1adce82a760b1b2a3f2da810e7dcb6319043855ca96d8ca81 0x41e81d670062f30763208042441f400b89c2ac1c654bb06fc12f2e5bb56c1079efb54c82410003b658c10a7accc4aadddc1b320b0842e3b182e230b5dc1ef5071842ceb079813f01bec0aaa86b01b2832dd96ed5b0403a594c10ee32efe531090439803f995410a9901cfd015073002c3337406eb0db8dc0dbc1dbe0b79c1eba06a8c1cfb65d92410b1882de2dcb86490402ea14c143c43d0b6e81c770b7b81b82bf60afd142f606b98183b650c6410631bc26a00f076e41c2cbafed9a04b854c02bbb1f506bf02b7b243078ec5c9ca02061fc2c3f0ae982e2f0a9f82b6e0b2fc2da900be41bbc17e0f67a47a546c0ae942a7d0b2f82aeb0b6a02e260adb42e2e1400b7a43f2e9e010b6d82ba306ee82cb60b6f0aec2debc8fba6a042dbc724001e3616d0b0e9c8c1bb817a13d0f27a07a14680ae842d700a9e42cba0af9f6ea18e417a80ab917814a18c68106f074e55bd5cc043247e7a20b0d432a592017620b6c02db877c7780b789df420b8d02e260a2c1dfc1afd7a0002af90a9a03e9d0a010b3d9dde5d7592c106be800a6c89c82aad06023573e0b6b10b00190844106be02dbd76dd7592c10af98026188c10b7fcb170547631a041aeb2370ada8029d0901) (cond (Nat.blt j 54) 0x10adf81eaf0b2c82e3206bcc2d34067cc2d6600a8652042e3f0a5a02cb0067d0d20b802d6d07de82d6e0b5c01ee60addc1aee2700aafc607c941f3546c47b0a6321804adc1f3e2ba00d932504aec1f392bc6b70b54108061d2486c16b82e40b794b942de9002d7f0b9882b380b3f3a5950e41079ac2de7077e4cd16e81f210019a4076842ba5081af60b6d819f3060f42e95580282c27006321504021d8dc10b698732190519019a70a79c2b320b8f00077b4ad043b70b0e4ee81b2b06cb41b610675e9876942b069ee50a81220072e828cab850a7001eb706afc2c7f0064213041abf0b9cc1d640a00a13ca0b86318042bfe5b443b1432ab862931b0428c00063102041bb91fe06afdb901fc281aa019fa0b6d4ad01b6b001f2a065f419f70a63108041af30ac9c1aee06bbd0f42db3642931b0419e9fe9310904006b91aec2da4067cc19e1060ac1aec0a800ed865043fb5960106bb82db2654d93b061d364ec10b6b02e6d0b0e8006b8c29a00b69c2e29015e55e8a8c29f30b107ac029ea0a3b42dfa7b00b7a818fa0a307b065b02c900c40b88028f70b4982cf40b7c82df6525076b8506cc42a71082e2c0b8d46071a82e7206fd43c8cd8b07a848014076cc0 0x106ac42eac0ed6548041ab10b8b994f646c107e942eaf141fae06af01fa80765208041ab32e100207e882ea80b2d42e7e0b6f01fa507df41fa807df81faa07e801f7f001fa200a7323041fa307dec1fa607df01fa806ab41f7d00a73110402f3076ec1df10aefc1def84b932a0428f047f0b0d02dec0a0d42e760b58c2cae07dc42db907e882a750b6e8607e801d3d07dfc1b2a0873208041aa407df02e780ba882caf000372e1c10b39c2d600b9901f3707db02bac0b9a42e6006c855b81ebd0b5881a210b5d100b9b829770b2fcb0b0f82dec1bb060f01a292442ef0063211058cb646c1076d41e21076841e220a7ac28ea0b9d01fbb0b6802df207fb42e34067a81d380019b70b5e42d7c0b6c01a428e9ca4d93b042e720afd81fb90b5f82d2c0b7c3e5950a4107fa82e319652109041e78754920b041e7a07db82d7f067a81fed0a7800fed9319042e2d0b8bc2d790aee02e2e07cb48c17982d76001b2207ce822e5076b41df9381dfa0b8b82d780b7b42e2d0a3882d2622f4ae002d7107df8ae462bc07ba82de007d8c9d12c7fb64ca413380b8b02deb0b8adafc9d1af0b8000b7b82bfb07bc42a2b0b8ec3fb65a010b4c82e2a0b2e42e630b6ec2e36)) (cond (Nat.blt j 57) (cond (Nat.blt j 56) 0x420a7842ebd4a20bacc292e0b8b42e2e0b8bc07f47b500a6422042eab00a6522042e720a5f02e69526310a054a9906813f8641930b06e934c6c152a410a0400610a8903b6e1e010b9b419240b7b032ea1a010cba878042ee50b3f499c2ef90baac2efa0bab0192d0a3a0907e88b901ba4265876ba3b052b418ad0a4f819360a49419357b24350b7d830b6e4afcb95efc1d2f5725a70b8fc2c7d2e44a30bac420baf82e790aca1ca11bc2c3d4664720bae0b811c4b84b9800b9802ebf7b00a58047bb0bac8b95280032a06af81df2078a0196d281ee80b1b02e240b398b8bfb654a410bab42c7a062d41aec0b7c06075c840bac002a550810759d524c428114fac00b59d1ec5077e80248325077b41e23142ce10600634781f10ac841cb1062c48e42c670b7fcfe0598fa42ea90b5d81f250b7b1e881d6e84a652a06e8b4c6c1075882eaa0b5911e194a4c6c1077d800e87508042863759210a0419f5067d000b6ac2daf068e1e91c0a3f02cba0a1840478067acb067a02daa0b6ac2dac07fa42dad0b6b828fb0aad4292f0a3e9dc02c3f0b8c82df70a1801fec0ba842d6e0b2e41fed07df02de40b79472e207dfc29320ba90025040c10b4f42cba0759e59504241 0x42e210a4dc2ee90b7bc2eed0bbc42d7406cb01b2d74a4f70b4e82f64201ffb43a0b9b82f203c2ef60bbf8024c40c1061b41e2606dd829ad0788190aa46c14a385b642a042d3a864d93b06d9364ec10bbab23b6da81002ee752a631a042ea70080b4c02b93983ad0dc5102ef4072f87ceea750ec100d43130418650a68c1c7247a06abc2d320bce5a0018620bb901c71476010b42ef362a931a0698b4c6c15b94ae0b9849002d280a5832fb65a815e60b4981ae375a631a057a4183c0a5f11cc2d2b1029f20bbb865b6dbafd9b0596a4ca812b2002820fdba639041822082eba060a8187b002ebf0a4e82e3a0b8ec006e841fb92fb5e606eec02194d810a5d4500ed984042cfe0ed9648041baa0ed8658042cfb068c8aa02d300bafc19f50b794ed53851a419695ac0b4842e09ec2eb40a4d1ff02ee40bae829350b8d42e36001c600c1e92c85063ac2f27069f5a0bbc429d94a010bcac2d2e012e01a2f4be06e982de22a60baf029e3ba7d86b0429e407eed1881b7a43f0b9e01f6206e841b6a06dac00b3e01d92b84c420bae829e10b4ac29e30b9c91842e7743e06dfc1f610b306da400ba942dbf0ba9f6ea14e414ba4620b10baa96951e82cfa2740bab82d31) (cond (Nat.blt j 58) 0x16b007d9c1af406ca4193f0bbe019640b6c82f2f0b1dc3d02c6214e0bc85a0bc8c2ee206be02fa454c863a05d5364ec106a83b3f5d681001968070e9fb81b26002f200b8e8297007e90029d5141a754219042f200a6c42f6c0b89aa1fb5ac10bcc01a670a6f42f60070d82f2307ec82f650bc9c2df10b6a910a1ac182f4aa7e62c2d700bde81f47182af30bc902eb30a7e02ee50bcd02d6d0b88c2f370bcf829af0a6b82f3a06eec2fa3061c440b5ce61d906414ba4bf526410a052e81b3c06ce01b3a073880643d91b041bb9077e400e106f941df8003b6596010b59d9650ca810b5941c230b9e82efc0a69c192f06f882f36181ba50bcbc1b750b7ec2e300660a6971fb652810b5d400e30b591e4f40b58c1afb4f60b9e02efa0a8983a14ca0100a643704192e064ac1bbe2f0068c003f6d94106e83abf65a810bca41b6f0b7d42e2a0600a5ff1fa992810b5bc00b9d029e70bc982efc0bc9018740a88029b44ab0b58ca9830bd2ecc8ed96a048a02ef47480a5d41b7c0b9b81bb90031c1b7bfdba919041b7b06edc2e740b9b149c027e0bbc482400759839c1c2d2b10c76318042ceb0a69c7fc2d6c07df02f2f076902f680bbe82f690bbec1a314a70bcb42f2e 0x40000000f04000007c1000002f0400000fc1000004f04000017c1000006f0400001fc1000009f0400002bc10098763040261d94100876500432ea62010edcba8040372e801dba976904036ea4c100dba95040372a5c1db98769077261da41069e5ae4025d8dc10098637041ab01640a0c828331230b507bf4f90b0bdbc1fab07ff42f780bb8c2ebe0a49c2da50bed42e370bda02d360b6816dc18a00ba842fb00bd882fb10a7d829e00679070ff0b6854dcac08cdd0a4c6c1065bc1dac0b8982a2b062f81d370bda81d2e2634b622407f8c02594c41060fd94e4c6c1077b87f8193d077c19464c2c14a40bbf10a944281320014e4283d0a6ec28ad0bbe80299048106fec6801e714b5082afe0b4802eb50baf82a250bd902d7b0bdb82f70064f82f7306e801b7706de01ffb06de41ba406de81e3606e94006e89006ae0196e077b41b7f0a8901ae006ae82f630b7f42d7a06df9d294ca81001fa80776af78a9819270ed0678c1e6e182f390b6a82d2c0b4fc2f720badc4e42f34))))))

theorem ok : empty (outer blk 59 700 60 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 59 700 60 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,false)]]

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
  (cond (Nat.blt j 41) (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432e9d60100cba720402a1c881879432a076e50c241181d90ca019864309076590c24175a864a0418c0008764104029d9041dba864904d1bb650c241502f418003b29d010b80ec751805d72e528102e9b652c1ba5d94b0432e996010cba5280402a1940100a85200451870032a196010ca852806619482419852109041d948601002b1d7b652813bf650c2410a600029d5101a7b654a041e75950c24100a87a964a076ea54241643950b040ba8d96b06a32e5a8107707807f07b0feca7804087a954a061e9952810095435076e99424195321090432e9920100cba64061f2e9a8107653280590ea42c10cb6548043b721e01986530907f6ea4241db653090432195201c8edb6a04037219410fec878077194c241ecfdb6a043b195201036e9cc241ba7d96b0560ca732805b729f2e5a8175e7c3fb2a201ca7ed6b040dba87590402a1d4c187a965a0432ea12010fcba88076ea5824100ba9630402a61001743960b0610e582c100a97400432e5d2010c843180432e9d201cb9ed6b06e9f596c1303fb72201272365d281ed97309040db9650907b6594241fd965090432e59201cbfed9a07b2ff66c1fed6509043fb29201ca8ed6b072bb662810a865480766194241 0x1068683941c818c6217430a042dc7543cc4ccb13c13713e13b16000db865043fb6da010edb878043001904a0087a632a061ea4ca813b64c8424112a0eba64d93b05952a4ec1653a90b044c61ed9528113612efeda909044bb23b69a8113313100032e1c8112487cba5a061f2e928100dba65043f76e98c241dba5309044983e61d298ec187cb65a041d0c8601dcb63090594c842410ca5328041936ea4c241404c402594d41d96530907e594c241653940b0658c84241c87d96b041dbb2fe5ac1dba9409044dee9364ec1123875a94b04b96543090595364ec14b2bb596814cebad632a040125dba964904494c86582c1875964b0432a4ca01075432804e56e1f596c10bc06adb954390550e582c187cb95a07fb2e5a411240f3fed630906e9358ec1954d63b048690c281caed95a0432e88601061bad932a0402cc48e0eb000254c0c1653930b042a54ca010ec87b965a076ea55241ba9d65b042550ca0107e00d653507b594c241fd653090758c842410f0ecbfd6b06a6d8ca8187cb94a042f252d8ca81ca9ed6b0432a486010ca9428048650c281dba9439040721930b061ca4c2c10c87218040b87d96b072fb65a810fedb8807fb64c2410032e9ca01) (cond (Nat.blt j 3) 0x123223a233d97e53b04023a3085d94281583fc029c848112f007fd30076320042a58ca01b96d53b0419c71f4ba7d53b0765b94ec1d96f53b0403658cc11f122e22fed6f53b047c87cc00cba73804880029d0c4174a953a05d298ca810611ab08742180432e90a01631950b050a98c68100388c85942c174a963a05084a963a047f07d5d610c2811fea7b963a047d4780c85d42c11e01fa1fb1fd1fe1ff1e21e30002a1d0c10691ad0054320040150c88198754290401950d410076546061e595281136dba9659045db6e590e4100964350402590cc1009763005b3c5f95f53210905217b00d54350659354ec107b17e07d87cb96a061ee55281c87d54b076e990e41ba4d53b0772e54241fecb959046fa1f2992810bc3c6ab2bb65a810bded9f53b042f40078076321805d0096323076ea4ca41025cc8424116bd53210904321cca01874953b061ea54e81ba9d53b05613b0ec321950b05c0261d0c24113606b00954370458801690065303040194c1410cb865805d165245e85f76ea58e41079ba9db6b061d258ec107916506307b06507810384b721960b044a402a5c8810e6021e54ca813829818c00a60630096533041941876ea54e41068874a93b061daa52c1 (cond (Nat.blt j 4) 0x468b1fb69a811a5feda9290403b6954174a920a054f694a81fed9209046b65d92b049b402aafdba92904526bfd5210905486a42c1dbafd5b049800fdb65290522a70670003659541fd9632906593486c106000fdb9507fb484241260b65ed2b047c8eba6a071fae9a8127d0fec748076e194a41ecfdb8a040ebafd9b06ea7b4ac1c8feb6a06196a4ac127502e9b656c14d123302e9f656c100ba76504e408c001ee00fedb4047aee1f656c1db87619043faea201ed963290658f54ac1d96210904abc3fb66201bafed9a0401d8840127f1e0221ea54a81d9521090488f66194a41dba65290432194e01c8fba6a040dba952906ea7b56c1749521a07b54842410000c840c1321520b048b294c842410e2e532109042b8c85442c198752090432e94e010ac0e20076526076e944241ba9d54b04b0c87428040321d1010c843280612994e8184a953a04029944c11f3427651a042e43210860184a932a0401fdba6d53b0470074303050dd942811f674a653a048f76e9d424106b431750b0492c8b49888980448c81c88cc025d80c112f749653a0612594e81321760b0402a4c8812320c84308042a5cca010cba328048cae5f54ec1bad653a04b22e00a7324048c03 0x4e80dd8aa0db0df88db95309045fc82432e54a011a137d289ecb27c1a2000194c9c19652109075948424136d2a537a370179378521960b045e45e9d2a54a8100a9524041dc5e81d4c8601421960b04a9402a5080127217800cb831d94e011a50fc084321804250c86010a43218046e212a5ce811361262a71a41781b8db96329040258c9411b700973270402e5d9412cc908886a03b02e4bb01a848cbd93632950b056cb9ed5b043c41d01843886a8ccc8c432e906013650edc84805d298868184cba3a0421d04201ba3d52b05068c828100321d060100c874204321d02010ec8748043f21d2010f10076412042b9900a9530043c83a8b942fc02ea5441fdba95907fb6a5641009650305886542c1721950b04025948c1417650a049b81d9482012b20c841080612988681141d41dfb3eea281b87d52b06ea7f56c1064031fae5a81644ba6d52b0460610afeb9fd5b041fc00cba638041ae98f54ac10abfed52090402280095325041c8bfc1c0ae4ae802a590010cb653805d23e2a99354ec10ca80206706530d3943d344055903e54842410cb0620642bbdbaf95b054274006b7b6be56c148036e94c1271000354c941fed530904b75bc7ed96a071fb6da81234))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x12c6803f3ae7f5ac116ec7eb95a0400cba5480402a55001288322953d62b07fb58ca41fd6210906ea7b5ac1ba9fd6b071fae96810f1164005cb1fb6568116416203b654c24133b16fa54d93b04584f13f00aecaf0af594e442c1653920b04cd36ebe5ac1edaf96b076ea44241dba9209061d6a46c1875a92b0401d484010c7521804031d95012cad01f01de594c8241142b42b82c091341320f9c7eda5a043fe94f64ac1ba5d92b045e4027f2b02a52a30a232732584ca53a0428c3ecacb29764ac1ba3d92b041f9d29486810a30a1009bc790bfc7949e8a8001508441dba543904bf8029504812ab07900cdcde09bca2700a33a0272273021d48424116e0600763208046c40194c8c1003210104694025d0c412f16032194a0128af88e89f2594c424123a3a11b53b41b6142f02f8332f370da65309041e89a8026e28dd4b74a652a04b32d1b62f126f489fc6dc000a952205a32b0e87428046cc9b21fb65a8138bc46cc9ec03a1009652204e8c02ea5941228ba6530904db0029948810cb652804c8c99442b42ad0ca974804afdd2594a814c6a802ae0ca9528054c6582c12a814e903b594a0136f3a12a01a330a8469869d0a94c68100720dd0aa8ab329f596c1 0x6e1fb5ac1a9fed6a06e5fb5ac14adcafeb8a042a594a010fcb978043f29d201131cbfed6a0429d48601a7cb65a040477dca87590402a1d8c100a8765051d51dc032ea10147700a984204abc021d5141008764504021d91c108743280432e1d2013733e60cb8648044a50e8bccbd023bc1f03ba3731f33603a907d46e002f944262202fe00ba95304e9194e542c1009650106e76596813a446900db967050d8965b46e1fd3ae137133333063379d65310904eac32a506010095312043f832a4c6012742bc749532a05064c8281d65320904010cacdc4398032a5d011f40ca741804012c00ca871047c43b29d2010e137d002a548601251911990c76e9d4a4137337432a079ba7ed6b06e9ff5ac136c1bb4627450e5db95209047ec014c8041084320804033a684884906984cc000a974204029d0cc123d0097433042f4d84dd0bf81f8036e98c12f42f53fb06442d363430dba962904ad3f6ea5a41feda969050c21d658ac1539620a041a492ed3302f143433238cccd0ef23907342a521a043c88dc010c400174a532a042bd4ca582c100a5312043c032e8c601ba3d62b0400ef1e20f00f206b749621a05d258ca8174a932a04bf82d46ba5d62b07fb58824124a) (cond (Nat.blt j 8) 0x157474000b9871043b818d237f1c2e90c6011fa3312f60a873280661f54ec12e2bad984a055accfe1258ca8136c00e9729354ec100cba44042a959432d0ca010ab569333482a1c8601cbfd98a0765bf96c1fe52109040394c941d87e52b0765b94ac13330a733070d859021e594e810b8732804bfdce594a811e70c43218042a0c8601a4b973a060e594a8107ac4d983a054e7b661da4102d3594e81cbd654a0432d0c601013a4e8d3aeeb61968107800b8742042b4032e61013d2a001484141006520104a433554972e3596c12a05973e50065325040214c9410a73218046cd71a7e6521090692e14e815c1a018c1aa1ce58ac1d87e65b041ac0143fb596010b865280468402109f2e3b5ac100ed865069ee196810611df0fcb748049cb7ed6b0469a92dd8e810261f596c14f126d06a0a753180429d4ca0100a7534042e4014c8441134dcb9629045f82d0c8601b4d753a04d4b5bad965a0429d95201e96530905952486c13a1d764ac100d8742043f61d2010fed7480763fa5a81d75e92b07fa484241008dfb658824100d96250692e58e81531620b07b64842410fcba480429cc4201cbfed8a061ce486c1ed8752906d361ce8100fc4eab6e1d4a413763bf3ba (cond (Nat.blt j 9) 0x61f2d4a81003fb26201623c96ed5b0693258e810033403bc4610ad0a70ae1780c0444ec70b4245df2fb66281fd987690661f54ac15f93785fb0782a85bea7b952a04329c860100da8efcd9d7c002590941021ee54a812be2a2372010a81d8bd4a8405690fb2793ff6594a4100d965304ad3fb65964132306434b17d5b15eedcb9529057bc032e9081a4c653a041be54f486c1323c65ed2b043fb19201a8fec6a04032190815ebdc865290405e75e85e933b00e84f06f0ee5b81a4fed6529044c56e000fedc48043fb6d20132a0feb988042ac1d94c60156e0a7653804f955f76e9d8241421760b04010c85810a8421804284036595c14d4bc3840359494123e0792c1d8dd02e594e015802a1cd010a8731805f0be00cb965043e85ccded6210907b594824128c5d482810ee0a83108056b60e588681075074036e594a41ed9652904bf0a3210f70a86538055b16a03a2a3f2da81a4b653a0772d94a4100888bec9eca3240fed5380403b6554100ed65504f9b2bfb66810e91342290ee0a96538043fae9201b96ed5b0692e54e8156022c009fae1354ac1964d52b06ea354ec13681b72e1d641263b87d53b043f2e120138633f3351fe65a2d5c0cd1c0cb984805c 0x47bcafd6b0ac87e03c8586e1f4cac1114fccc11417530a04b0630a95308041810880075320804c97fb4c82415a9879632a061ed8ca814f2b96ed3b072dbb4ec1441e36d950a4122d1ee036e14ca41db95329042a14c201a8cb95a04057d4e662fdb96309044a95f4be08807d65410905953486c144eb8f0e9f2e56812231e106d1be26400baee57b4ac106b2211e257907267420601890025950810a96548042b15d818c8b59c41bcb9f25fb5ac1a4c953a069325ce8114fa3257b4ac10a9531804e8d94f486c10212548681739521a042a1042010b3417320a044f401559cb8029d94a010b965280429d8d82a03b42aa12594a81005958d54b459c6e84cc194dfed960904b18af09214d800a15ee0a24665fe0a3dba76190428c2a50860106bdb5210904b3f80a60bb0e662662f875960b04adc813f62f0ed984804869d428152fbad952a06eb594a81ed9f65b07d948424100abd8ce1e594a813fa0e90018818cd94e98025509c13254cadd1b920fcb988043f832e552011a81018802ea11c15c390bdceaccec4183fae120110bec04624fe32c32d220339b87ed5b043caeb98a057b4be05d45c801b65ea2b1622b96fd5b04fbc2f85ecfb98a07b2ff56c12bf)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x15615ff879642a058835908424107107207542180403f65941654d32b04b5a03b900b96330432a5960136956c548632a07b2bf66c10a95818432a152016e50aba85b32b045b032148601eb6fd3b0723ad9681015e02916e98ac06ed6ad6f05755ed5785775ef5b95f162a5f30a35f5637009e8021d51c127c27d5ef0cb8548049a01b1ba09cc9d1bab6ea586412be5712f8875961b04b80025d8cc1875963b051acc98c9c9b82a5c860107653080401d4c08100d6533057f02a5cc20100db53704cd989993785fddb32109041d43258ca016285e65e4211c6e574cac10ca95480495fe00fd63505adbb27f5ac1203b25520195cb32a04027f0c952180559c94e627433c6bf5f8b97d32b05ac3f4c84241ecbfd3b0403f54d4197cb32a07b27f56c10ec97480402fb429521a041d9506015f0db6543907f5950e415eca9cb65a05a9179c0db6532907f594ca41005320704ad4ab09d002ea55c1061dba5329055436109d1d294c28143737336d56d419520a056fc8f19f178c026456b5be67b5e267c3262634350032ea1e010ca87480402a1d1010a87418042a1d0a0100a87420402ea1c0100dba85042a10ca0100754120401d508810e9db87539076e1d4641 0x100d6543040359514100db5470403550dc100d643704036d0dc100d9537041fc032ea081dca8769044bc1d8d054321804190c860166f6579d8b76e1d0e4162a46300b96350432e1c6010a9641805518c8681879321a041d504201db9320905058c828100014c84c16340ba875932b0432e4ca012fc3b7007521204991ba82a188c02e50c415fc13507e62533c061fecb43907fb2d8e41384c419cc1d9db661d52416736f35b56e769b702a58860172e5b4cac10bc00fd935042f3b3f6628134c0261d50e410065433041c56b90858c2c10a96428040070854932b042cc40b41792480002e615810a80b1b96fd3b042c45d83b21960186cb32a0460854328043b2152010b585cb32a06a32d96814800098541076e150e4100b9545058f5abd8ed5f42190c201216430a06a1b2d2c10a8621804016b6f2a7c965a043df25bb4ec1076ed3210904016076a76b00a865407661d4a41d987439042a14860114021d4801985d32b05d0bf0e201ad067290615b16290625b3718acda41d0c82015f467262c06466507e07f717cf6ea54641665009521005c859a19a5996ea74cac10be0ba0029c32a1ce010ca872804032a1c810eca878076ea18e4167d0087631042190ca01) (cond (Nat.blt j 13) 0x10a7ebfd98a0431d506010bbc7eb85a0580ec741805974ca83a04000d965004a9d9750ca812b200d965204036e55c1987ed6b0403b659413e507e00ecb95041837060bcab82e595201760060a85a5d901f9b846b4290036551c100dcb8706a2e596810fc0087527061650ca81640261d14113765ebc48832a14e01131125dba862905e80494498a07f4bf6780b87b84f658c82414e30ca8418056a1521886810a43fa418320a07658c4241dba8329040218c4810ca83180407366b5125758632a050e476fc6fa75ca84a05dc08218430a0432a08601a8b932a06ea34cac134b002a002150c410f8dba843906610842410ca842804037f17522a7f80e060dcc00ff4daa01d8dc9773f0fcba7804d7a9060981ee61f4cac16eefed3219044db66150e41cb9ed3b0402a1508185b932a04fbc3f296e4ca81cbfe98a0432948601e96fd3b072ba5968101fdbfb250e411fc0e60717701fb1353ec12b6656e2b86d32b05afc2a7f6590e41a86c94b0429005da991e41c04c7721d0e410ad0e17f41f67f066069dddfc9eadd72cdca7439040258c9c1a7b965a054f829d506011771786029d04201524db8632905d2188681c86ed2b0693218e81009c8ad832e596010e35f0 (cond (Nat.blt j 14) 0x1002a1bb561018af062ac8b9e0619c6b41829ba8d63b06ea364ec10a71b71ad0b10018b4dcb96090772e5924179cc5e9dea02590ca0172f7a9fed64390429d0ca01472e7592c11b054895c98186221effd8c8424145eb5cf1fac3a1c860176587ed95a06e9758ec1ed9f63b048694c2817ac7ab008c55258ca817e41a173f533a5b942a04029484817a7776bad642a05e844bc00e900db9610427797777756b9061d45e47e1fcc0146be15258ec10075324046803f851f5061c818321a6061d5de2ea758ec177277972c7bb01be003658d41230061bdcac4907c84aaea3596c117c003a9ce54a94b048c40e0061d826f76f552e061b531f016f007c0186a061ac186c061b418794616f4463632061dc69869d490fd0722921dd14ed4f54f94fd1b87acac8fd65a051e4800b061d8eb1dcf72e58e4100fed6305180689bc868c258c86013ed1eb4ff474061d018673ef853962b05dc4187143d0c85308054b10d844674b047346a62372aa53d62b041836c8eda5a04053152d72741a530a046fc006191dd818603f20e11e300ca87405ba438d97fb161781c0329d5201fed96390772e4ca410a616a086321805c061a2ebb66281854b93b0578595a60feba7805a 0x401e51e613fdca843905a00db637049bc70f10bf36a065a1fa46dd2cd6ec18eb0c680bb87887a0992e174cac12791bf27a1e01ef1ee001962fecb939045bff658c241165859642a048fc78078c8bc00638d1b03b6596016e4530fed94390560621c8b0acb8d94b06e36592817aa9642109076e190e410a864280401ba54a832a05eeb2a364ec1004baa2e10a8100a842205cadfcc1869821930b050864c2c100a821206eb650a8106094000da63305bf418b04390a8632805ac53f6618c424100d86310402950c4154a632a06e9360ec11f56ff7210002590dc10096430061658ca811fd7ec06a00d6435072a358ec1b85d63b05faf2a3592c100a8322041cc02a150016be1fb4eebad963a04c832e358ec12bc066a5b832a05f8a14a582c17f000a52020432e88201007cd1bc9943e0be818e84e7063a908918ffb658a414b400032ea181061941b8fec58ccd4aa0025d4dc100985370660c842410ca832804c46446546723a7ba060b54b018b5062d9ff018e3062e5cf9b8818e17617b76e34a715fcd2e59e1b994d148e1fb596810a9541805115eeb72e50e417bb00189ef52d9b8db8802a5088156a01fb5ee92cd6529630a0421d082010a9542804015080c1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x58f87e54e1886811fb4ed1fc987532905054c8281002a190601277108b818212301761f72325ed639fd93209048c0196876cb93a0419e0019a5bd47d87ec2a18c601066fa58f486c1065e019bf6f61f61f7005a7fb64ca414e9859321a0432e9460100a8512040132ba6d93b041878064ed3901e83f6596010a632180599169c02a104810b954a862a0552a18e81986210906618c8241187f458d996106482c1c7d965a05ae03b71d2015bf74cba3a040854921b0552988681fd9210906e9b64ac101c992bc2e02a14c6010a17f506189f061c7e61d5241061b9a064a019e1f659681cad965a041e019aea3652c1063b4bd02990ca014dfbf72e10e41ecbf98b043fb29601341821f932109042f32e364ec11018b5a7b832a05d8ce8c1871caed87a0481c0062e9d6a0ca81062de19364ec157f0ed865805d72e9281ed8f93b041834bad832a041867061a401e34bf062ce1924cac1062c029908601701864061981867062062981800b86d93b06e1b652c17f0062b86f92e800f773c0e5370065b877ef7ba2751bd4b95740e752180578018f00c19692418e217786b932a047e87ec7f418af0068c18b2774062988d07e818ae1e11fc1e227d1e327e1e41f01ef 0x4cf86ec037f061b19dd6f0183a064bd2b35978cac1d65e63b040358c841618a803f98d41068bf2e7f9ac101eb55866354ca81064f419603b94f20f87218041a2087fed5a061ffb5a810688803b54d41201a352ef37406184dad9b0182f068a188800629802594d011af067f4f98e80f062e4a9d68d42a94ec09e988d0bb4ed49c09a01a33233013ec7c7b6590e41d96ed3b07b658c241ed6543904bf4ba06ac1a25cb7d65b04abcbb01a2222d0cb721804bf43acdf8ac61d24cac132c00b7424055b1392df615281d96fe3b076178cac1fe321090406c18bb2f60764218048014cadf6596815f60cb7548042dd4860100a754204032e9d015b1005e4863b26a060f4214c860126bd987639076ea14e4176d0a8541807b6590a4127d264ed93209049a006a1766063d87d1da4ad001ae4fcb97d65b0418f65a600a965004025d49c100985270419615af062884848d80372a141236ca8d65b04d8f21f596c12ad062f46cc6d261c842410fb1b47f90098437041a4010c8481232233062859c99d09ac183f0a82bc5803658c41402bcfc419ef060ec8d42d08e07f9cf09dca86390772a18a411782216736ff5bf1b2225067a419a4067ac1970c8ed65a0693214e81) (cond (Nat.blt j 18) 0x1065fc014c85816f30e246c069f81a241e74211e8dba854904dc89e46c819723c1a395e21330b21ab0fcba58043fb61e010b21aa325064dfa4c842411f200d94350761ba4ec113a067f019ea131ba7d86b0661d90e410a7631806d75d9281b76d93b075dba4ec10cb7648072ffb5e810003659141074220075067b4dc8ce02b8cf819ec2ff33a2f8d96e32b04bfcac57cc1f8ae018f407c2a353d0018ad065c019e30a006f3a63a7062c47e8f0b8064e1ca5ca9c901fc18f6066c8187c77a068c5fec826026106d7f500fed94043e1d0601d985329043fa612013f4060f434c9e4fb063f01a522a3fb5a81069c99c4ce55ad09400699dfac187d675002069997c4182a5f71c196a00f2753e80fa874804fa4fac680032a610100fa98404fb41a6c66b4b837e0a7530807b594ca41069b000032105055f8b992e001d4c50157a0b753180401d4c48167a0a9731804dd40261cdc1009872704685422c276ea1da415253eced6320904018c84c1e63210904196d1aa4ba1e606981d3280e7068f89a5eb85d62b05d2a0ca81368796a5fd85e63b0403b25bb068c41a2f068c81a33821960b04192f0cb821806e364ca8100ed93504becddc2501d01930065d56f418e6 (cond (Nat.blt j 19) 0x46062884d7661d4e4106298cc4fb1ec01b34064a02d82d42c80062bc2ed8e019ec261572064064e019fb069b91ed965390418ff2a8965d32b0765950e41061f43fb65e010a9066bcf8d8e418a1d9721090403b58d41965ed3b069ffa5a8106cac3e9c8601ba8e96b0402ea19412b5061ee9ee4ca810ca654804c932bfb5a8106a983f2a1e01001aa31f51f6101abf62d00a7654041c8d66c0fe3706f0066881b57ae1db64ec106e06b001aef0fd2fa0fa3819a00093213041a88eed9764ec11aec86d93b0403a60d410b00cb742806dd364ec10c7432804306590032e19810c1aa600be58cd8a8190c9865439041aa4c7d654a058fb597a4ac100706bcc80096545059524cac124ef06d86d0036a3640a54328054060f15841a6f1e11e22c1a2ddba754904ba080f20a833c865932b04e843a08b7d865a041a2f10de8df0bd019375a0628d94fe3b0761b8cac10bf006b7b6190e41064cd89002234c5b6dd7652c10e10019fb00a7650058b81aa0068b8cc9406590f5900cb7658041a2b068b0580c49851600026194410e706acd3f83fb6d601064e83fb6de01067c418254fd6018e2339008754304cc8025d50c10668c18be0b5432804150c82012fc060a019b6 0x1069dcb6b4069a17b82067ac1a2f3250b206afc3068b47d41af906ce41a3106cf403fc3fe201abe0cb872804fca1ea50a81068ac1a601c9e58864c2c143f47687a621a06d974cac1ba6d32b042e01b3606cc805f907706e850ec19b6ba9ed3b041ab4068940068d43067840254c8413ec06080fa53d80876a93b061d6a4ec1067ddff5bb5bdd2881ab1d965329040062e02cdbd819bb864a93b04012c06b1ad3be3bf068b5ff818206a43f70ec46817406906bf43fb65a015429c021948c1062d02bc021949c14b36a40b76548076ea14a411e406cd32df65ac106d98dc538dd2a14e813432dd060107c745e5aba14e486c1865921b056c81d94420106c8a6194ca410053100046a3b64c42410764108061924c6c1b7d864a05b8fb6194a416a701fde1d2486c16a2061c06fc1af706bcc006da002a19481e96543904025950c107506abc03a5d941ed9543904a1a9068806ad9f661d8ca411c1afe06295529d8e816ab37172f66dba5d93b059e4294c8601b75d92b045d44e19982cf2ffa5e8166f670001b2b1394a8184da1d364ec10700a518000d9325044f59c9994e882dd5060136806d061ec1b2733274a863a041bc5c4e88da7b618ca41066859c805a7))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41aa5321920b04a94c86442c137900d9835045b803654d4100f9835041b30451e801d9508116206af61d7652c1130b85d94b05593297652c10b8521804d33706decee8f40bb4aa88a5106d94bb9306d8c9849e15b64d93b0460a1865d94b049941981aec2a42a3cbed86a05875cb64a044d5ff1d698ca8106cb1206ec85a05980069809e97d89d01b2bfed9109049d01bb0ba7d91b04329d960100a7210049d41ae427b27c0019f506ae01b2b06053700dba8304cac9aeea3656c106dbbb6be62c165a832a054ed294af83b69960106cd6e1364ec13a927a2bd00dba67048bc7dc3b03298c60100a63140555e8266063b500a30f206a9c026151c114036e9d4106bf01b670dab9fbc03618cc13e7241aa50019657b12b82aa2ac4ae00406df819251321be1340e27b01206abcbed87a07fb618e41001af61bc06d846b86e6df58ca8100db75507b5be4ec1b54d93b041a7ccbed65a0432d50a013bc2a07e37a701b881bb8ca7d96b05e865d93b041b38222caed86a040298840123e06a9c8fc0067f8032e19010bd06d80006dcdc81c8531419fc068bc1a2a1f70b406bec1b3b068cc1b3f003fb71e0106e857b03c01a290f106b8418f54d3d9bfc1b75063e01a6d 0x106fec036e15c1401bff0708c036d94410ec114a1694e4eb5a6ecfd96a049070b0067e066f99fdb9058858ffb594e4100d3213054916856a41c700b86548041c227690668d6895e418a03d6d92b89ec7fd5b041c69ec8fd6b055fc3b1c8601069ed972cca8100c87220419200708c1ae906fbeea7f4ec113b3ee9a81001c260709d9b04dba65390596a4ca8106fc03801bfb065ec006fa44fc1a381b29bb4ec1068dae57b4ec106b801c3106dc04f01b2e460007c04e9091bd019b40086212044eca1b2bae5a8167742f13ca8b632a050bd6efae7f4ec106faf2bfada81065c4052006ef41bbc06dc90e61ee4ca8165b932a05ebc1bb22290a74218040241c324fc06ee001794aa875984b07721d524106bcb729d52411662bc57a17b2ab06dfc1b7d38036e4dc1263538201bb24f806dd18f9a904883218ca014f93bc5620698cef94edd72992810fb2bf5ac1070a93d01bb0001be406ec323ae5a81070b3fae50e413f806dc802fd06de81b690caa01b732eb62c070a81a7606eb424b94bb43353c4a253d4a34af4ae001b6406df81b70001a3b008643104bb002a19181069c98a0a94b9cacc037c17206be81ae306e981b6e06be41b642a306bdc1b62001a61) (cond (Nat.blt j 23) 0x403291a8062b05072b5e9c6071e9eebb63e5ac10678c3b018277ea36100032e1d0106c98ad4dacc9869402950081072a5952482c10f5067f019bf0608c5f006b9072df2fb65e8106c881cb42b13673221a1063a81ca67e30f3067e83060845e8532c005f8bdc1be76b7072d41b214e81a006180182106081399f8b6e48424132a0c1c6b072cb23b65a814e903b3f65e81072b43b1d520175cb92a0400065321041ae84382f6064a8ab4ab84b57d4abd5d01bfa06ff41cae06fe13d4bd13dd0f52f8bbf729d4e416ae072b01af8070bcdc4b9d3e13dcba1d72e4e810729c01bf128009632105964c86814f1064950cc2e1946015fadcb8639053b0006889eac1b3f3b46e56380a24f41ba7f0062acce53d86941c41aab06db81be118ff0036a4cc11f100d9322041b780ed9328041bb3070fc3cc1b76071c97a97bcfc0efcbfd192e974cac15f10e00b9001c0ac803654c415a63c0366194106ebc1c3b0b87218041c6d060cc0261d1c10c32ea1a0136e071f01d46ac6b01b3b47156733f36136006b9d9f4be8cf01baf36536906db4dac1b6f001bfbca8d96b05785fa83bea1f65ac106be01ae47ef06cb7fb6a4e4106bc4d9403b6a1015624f61a70ed8548041c29 (cond (Nat.blt j 24) 0x13ab0c1cb876e00ca8640539c8c01a6d06aa01a6c016b01d2f00ec86405972e4a81073ac01e93a42418b862c1e41bc6b13690028c1b6a066b1dbb64e81dba7639047d92effad94a4100edb66045764072b81c7007c0c1d270a157600b932504d8c1dc6f8300d94dfcd8a192486c11bc01db2a0e815f94f0548321a040777fed952904d941ca413706f851816f419af7e35c8bc1a3d1abf986529041d95020163b060b031d9520136ddbaf98b044d01cbc073bc7a86aee1764ec12cdf85060e0407206ce4785db2e8e811bf064b018ec54a321a0403690c01a836e73a3fc1ab063a46f46f00081a6d701aad071946a86ec6f000cba6280419e500a63210698f64ac10649019f7367068b801635f0854920b0419fa067eee0f64ac1067cd932e0e8174cb83a043b719201068a319764ac10729c1ca8001803018d0183d16901cfc6981c3b073b01b60070d87ec6f469fe5950e410628c1b7606bf40365d94106c06fe81ba400f98650418e8623503a41ba6ca4d93b0432e90201065c8029904813c03fb64c128d932e3a5ac1073847331008632504cbc3863d92b0447ab070b403360679dfb5906482c152900cd418e9062b4ccc18b952846e0639c1970067dc18ed330 0x6196a4ec1063b5a88045fc81f41d3c075bc1935288fc1bbb06ee41bbc3e1220070f419fc063b01a2b6a1523066bc5ba921090418b8653a92b0419a800a654204196b0194e486c174a921a05d294c681069ec8e819670708802995001074b81bf906ff800ea06ec61dae4ec11f576edb3a04036e4c41070a01bb032e652930b045181962073deeb655281068841960067f4ea9069482816ea0f00060e306ea87bc18c1bac074fd524c8681064901cf3678749321a072a7b4ec10e874180419fb066bce908f1b94022a06e981ba406e9c7ac19e7062dd9b07b019ae0b80fe87480403fb21010149438d6a56a81bf8067a419eb5e22b70be06e901f05e8bdd4f4190a0ba07b00a8761047a802ea18c1073988fd4a5dc81b3306ac88dd4a81ab9064dd9fc02195081260060fc032a590114377c073981c7b57108795e8c476f2e60019bf37b6b5574062e55d806aa634748653a04d88788d800074ed8c41ce1625009a87976ea19641069dc795dd5c06ac19dc18687839d952011e600b876505d73d4e7062cc18b21aa0cb8638069f2e1a812ce9c0218c8415222429444af00ed964041a370853ad066068fc19c1cf0069073c41a80072e41a6f76f4e900d9c7f81927))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1101924081c6d072ac1d35431071a41cf9530071d13ecab08c14d01cad072f80723075f419fb081b3d430075bc1bbd06ef80075cc1d74075dc1d7f06bc01d7d001bff0ca6328050b41d31075c81c69075f41d7a134018d019eb63625bfcbd8addac47081a2952b23b071952cc1c7a012941cf84b223b65a942a052cc03650881074b41cb6ba6d42b0402988481004f0036e4cc1072cc1c3e072c81ced52c071a1780000542160419ee2ed075c08060bc1d79073c81dac084e44e819a51c1bb1001cef37606a232670181bb006690029d0841164ba4d32b041a65081d24788cc19a80699c4e41a6906a001b2ca65d32b041d63070f81d6e001c3b074f08bc1b2a075ac1d62075b401341a53e71376bc16512306fb41d6c2b1075841b2900f941c65068d81a386a01a1da4cac112c629321a04b8c39d886010c8651805ba92001bec22f230854a93b041c2506fa41a2b063ec31d4c2010e75308044e03b61d2016ad066c8039d9501f965329048ac1d66075e4306006aa40321d94106b841a3d00390fa41c65068cd4adbe01a6074a321a0419b614ad81c290e787da65a0419b4066c214f64ac1066901a3306c9d4943fb21201066b54980101d3600ad81bbe221222 0x4192f06df41bac0edb54805dc01a3a072e41aaa06ec88edddc1c770708c0372a1c106ff1dc0ea81df77e70618c00098637049dc2fc1ca177400edb840432ea16011a976b6630be071ec1ce2074fc1cec0a34ac65573d076dc1a35201cb418307180f419b12fc1b3e0ec8718041c3200a84a882a4c8601071dc196d069f5189c88a881a6416e076f43a1d020106ad81def763072a5d88017b27e27f071d4196b069edc801d81cbaec8f96b041dac06ad0c841da9072a40064881cb6060f1ebc617927c27d065a53791f803e58d41072dc1daa2ff0729c1da7076acac65d93b041db4076cc1dacdbaf93b04c86a42c106edc01e7429179071e1bf999819fd6681a7076d01de721ca421b4067801d7d06fb0000ba93307f6ea4e4100b9636052bd99c1c23076881da326c00dc867041dabc65d32b041dab019a1c8c5fc69c1daa00b844981cab0c2071c18f8c81981aecc068cd4d49941c6f4bd0729003ff071fdae8bfc1c2b071c41c65074e41c7a067b5ca41b29071f81aa5005a9026d26e071c1952e4ec1064e43074dc1c7c067ad0cc1cfb06c9c1c6b06a8c1ca6070980076ad8063c41ca5060addf87070a01c6c2ee46d26b26c562064e085d4c2810769c1dba) (cond (Nat.blt j 28) 0x1079b407e9328072f8ac09f40078f819eb067b1410014c84814b27bb00765360419e60108472fc2f82f93819f006794ca54c2816e24f9073e1de402594dc1865b93b041ec36195201074c01abe378074801b620788002994c410788ccd42881dbf07a06dfc1e2d078941e2c001d2707e072d94864c2c152d072c402550941061801dfd1c1ce506be41ca00739bfae54e410cb9728041d7a06efe1fae5a810e872080402eb2ec073ac19b876d0a2236e594e41075e41df6071e88981e66077c3f6594e41070f81e2606aa41e3901fd989032595201071b81aad072d01d3506af1d99d9c036e5541066cc182976876907d005310705e990854c2c106aedda5d94014c8401070e01a2b078c5dd2e5f58ec197b532a05dcffb2d4e4176b97cb52a05daddd8006adc1828521630b041ab5074e83b595201987f65b0661d8c2417e85f607185f9c1d294ba0729c1d28066c5ce8182a07492e5758ec17a87b07a1066980076b0de01c60659432a0418a90096525041af707584025d89c10098627041bac3dccdcd01cea52f864963b054b402a58c8164b963a043ea58e010ca963805cc4186f00654370401950c016ab06bec02994c010edb6480402d95001065dc0150c5c1 (cond (Nat.blt j 29) 0x10075320041977873961b0440629ff5948641db65219041deb079dc0064b02a108201427531a0509cc42810698c00ac0a6078d819b00085425043061c19f836595201073a018ad074b81daf060b4182b060b819757e1065a4183107ac43e01c7b061ec0073a018887e2079b401d94d01073fc1e68b532109041cec683b6d4e010718eea3552c1060b03060a0182543f060a401d9088107aac187b019f0b001d6f0704c1d92c44074e959c207ae8ecc1e3a2750713b517b177036e194e41181a2f5370259764ec1381e360086531042a194a011b6f9865390432e14a01531001cf0078e41cbd072f8c073c803d50d41070d401d0c881987f54b042a50ca01064e14b12f01a245bb2c70cb8328041d2c101c74b8d963a050f01ca407a8c1bf707a841ea60cb9628040075897fd5ec1e29001d3e078e01e2807aa00073981e2f072cc1cb4073a8192a064ce19254ec10739e61fd4ec1075b16d179d49329f552c1067eee1b54ec10c1c6b071f01e79db86509041e2107a880072f01c6a573162078841c6d012c01d3006c841b22191dd9d41daa4b7065bc19707e05a11c1a6e00dba55042073801b7006fc01baf2b2078ecca81e6e0019f2071c9f99081fa8183d 0x1008bb6e19464162f00a864404fe1a062e36e54424107d86132e4e81842951b0432e10a010ec842806e1354ec1064ebf54c8641064e00077d83dc1db59653219041db50700630076524041d8842014c1c6ed965319043d01f3807cd8032e590107babfad94e4100eb96004906700b9535041a0192807bc8becfe96a048fe9321907661d0a41748652a06197a4ec17ac00ec8660405227a107421080765908641d95421904f060e018fe247c0380a07cbc03ae61011c1dc3ae18a01001eac07cb002194cc19865319041cc1e01c96a48acde032e18a01862931b046156d48425310a076e4c4241fd9310905dd01f20011341eff2b24c1ebd018fc895099ff81dae07aee6150824107aac1ebb07642080592a0ca8165cb83a044008079f81eba07bf81e349865219041c3643106b40a57c67036b118e508168c1bfddb83219049b1d72e0e8103b64c8641fd93219041bf707bcc9a09b400aed96521907658c864107bc087ac7636e276ddb93219061b2e4e811e165cb93a041eab001a65060e4183d651d01ee007bc41ead1b20a8010c0187d6ab073d8a89fb01aa9074f01d3d076f4183b060e7fb2e1a4106aadfb81976060f81a650752108041ca7076df594c8641)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x100db65707654c8641db53219044d4c43729dee1d254ac10a90c19bb790066e91a01e3f55086417c3f01cc1927074076001fb206a881801b2e061062063077a4307ec01de50a807667c06400fd65504e800076f419832a59201060c518c18a5db64219041b0187806e06606f064881c41c819ab066a6132d4e81066a41bc0063e418fd1d4d01fac062881a7c06cec1b2707dbc188f068f01a36070066a419a787cb53a0419a70719800094320040250c8810ba00b943504f063d018f852f10207e9c187d069dc1b3606c8c1b2207da818ca068dc1a31341ac1c620668819a30019ad4003f65541066ac806906c801a35068bc007ea4cec1f3cfeca869042e81b3206bf83076f41fa387b953a04c068c8500f07c9e9f2e4e817e9582a58c601433327651a05c068ba1ce546c1b87d63b061f2e4e8106aeff58c4241070d4ccc073f076fc183b0074324041b45065fff65946415b7fd9421904197c42a5f7fd951090418e954ec56001f740699032e54e0106bbc02e5944100ba86707fb2d96410769cb07dd41f280dee41f6e2360662320ca642804066c074ec59032e58e0100b9640041862db96519041835428651a06a32d92812818bdb84d63b047fd63219049320 0x6a3b25a81015f0bfc3cf72e596414357200ea8648042a188201066a03dc1bc3e0032e54c1dcb9519072e7f56c1065afabf2e2812049421084201dba74290612e58a810fea7480772588241a7ec96a040401dba87b964a0419780003fb2d411680432108044ec1e310ea069a41fb606cbe614c86419875219041dab0eb06c00db963041fa707f8c282707cf01ff612b07cfc1bbc065cc1ce907d80eacc619681b8a0a0883f6592013b407efc51a106c067439c6fd95a05932e4e81743f190a010f306001b9c1b79db8621905c74a862a041983c1f642951b04000fdb9104d019effb2e1641987f96b07e6194641f98742907e6190e4100ba85305294399aefe6144241f964219050aa14681bad964a041de70032e14e0100db855076e14824100b86510540791c1e22101f73168078baa2e5528106d8c1c0193b1c28c2f212e54e8147a0a70720a6000254c8c13c3c8ff0415d2a14a8106cfc1f710b8141e7318fbc013e1c18360f053316b66306b064d82dcff828c288634feae1b656c164a853a041b3c07dba61908641079bc32d90a013ea004f41ac1b3907b079471003b802e54c41b9f953a04cd84e803f655c16b006cd41f44f0006ce819ea073b419eb) (cond (Nat.blt j 33) 0x10a1ad3181b6a067a87d43b2612011f75800096530077254c641fd653190419e606794000a43240692e1ca81a4b873a041aa106dc47b47a819e107ca019e2511a4b952a0400ecb878043b2e1a010ecb8480403b2e1010ecb828041a2206fc01a2177300b984205b0a0e801d4c88106896e354ca8107ea87d519c1b37063a828ac0ea6548076e1cc641181a3726307ac01a3607bd819f5067cc78e1254ca8106cdc707eabf58c824184b952a046e819b2dc952190419b20372594e4107be372e54e412419ee067b01941d391bc06732e134cac12612d94a81d965209046ac01d480811b20a87208041efe066be1f24ca81ec9fd3b0406c1eff07aaf72d94e4116c954d32b06a3b2da810ecb6480459d9b8f07bdc19a84592e4ca81cb9fd3b0401a80ba07fe8668350807a841eb3137164074db842190466028730019bd066ec19e11300a807ac5c13500965130618a546c1077f153c2870001e75078a019b8066f80060a4ab87d54b041841e7d0b6dc96439044f555c3a990a0106680f0ea8728043faa1e0187b642a07abf2da81dcb6439040066c019ae077c45ff65944241427510a0401323f6e1d0a410084324043aa1d201077e03f41d450fe20e065d372588641 (cond (Nat.blt j 34) 0x12b107ddc18781baa7b864a06e9f552c10a2b69ee59281a7b954a04888032e194117a0e60fa2220ec069983ad90a01b8ec96a07adbf56c10feb878040072801a77069d43b83ae1d20100b8744041bf41fd00b8640042cc1883bd1068a828b516f347b0906507ad419c3986ba9ed94e8106df4014c4041066071884065fc1dbddc8751907721cc64106506ec00d98751907661cc64106206eb4006aa4b962a041f3306dfc38c6fc3a41deb068d43fadd201b7ec96a04007adc1f3c07ca41ba8c87d53b041ba8076c803b26101065cffb25964107b9828f2068841ef3001ff70a01bd07ebc1d81f6d2642b040e234301f7932f06eb050a3e772194e41d986539043b219201065b8000ca863042e3fb254e410828665e30689019fd0784a7077076a400798e1f254a810769c19692f44a506bd003e594c100fd657041df900884a1f9a4b652a0405b9dc8753904196307684006687721d4a41065841d7f001a752a1069d019e4072841f34067941ca40679c506cb030a1d01fe6087ec440007fa01a6106dd41b7a28bf419f207f9c0064cc7e8e06e842908420106dc01e7f007fc1e70dcb6519047147dc1d41b7e06ce0606db8290c8201067b4c9d44281fd65109040 0x45d43b2e86010ecba48043b2e9a010ecba780403b2e9010ecb98806eb59528107eac293546c06eeb6e9d8a41068f772e5da4106ef1116e7a70a09c1df8077e81fb1bad321a076e9d0e41065a81fa8070d40354c9c153d073f8a073a04d81abe101b2132d06c801d2d07f801a73077c03077a81cf806acc1dec069fc2dc1aa006ca37254ca4106e881bf2001be7070b4606ff41c2f004dc1ca8dc9632904193407a842941ae85f106f9440a38c1ee1079e81e61863952b041beea4b863a044dc4e41aa306016006413e06fc84e8006f8c3d83dc296d00b8642041ea5001f71066b81fb90688e1d258ac11b20b8064b81e7b067881bfe07ad81ebb07aa828bd0e0090a81bbf06e841be04c4904e805ea07795e852f4197a0ea754804197b44192b0710a5a000b4dcb876905b07db04b04086b028f207ff0c89cf43001fb907e9828f10629c1fa4481f72006a959028f007f91cd1fc54b500a2f540eb00e2ed1a90e126f0a3bd3f889cbe82e45233131748632a048b41a28066e8296200ea864041ababf66281244c00231987421904d06280029d09010a74208043a9d0a01067cc19670a72108048d019b20ec8728041921a7ec86a05ca18c681060067f429370028bc))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x429bf0769c283a0a6d81da8075902923076a81aed0a2ec28b732107ca01ea40a1f428ba069876e54c6413b4db952190402e98cc10753108049b01f3a72a631a0421c84201001b2e06cc81b330a87408041b3406cdc29b500754020428ae0a6d951884281074e81ce7fd96219041caef987539041ae106184193efd96319041915098c6c10e10fc00036a58c10739c29a2076b01b27062fc06ae4f36ed9654219054f828ec0a1d93d03e01d32079c8183b125068d1f0a1e4b9406542109041bfe081e316ab4f0073994f029760a1d13f9ae41e7042f074901a320739c182f001ce214286b083b8348180006a901af30a6a41cbb06adc192e061d0283837b068981d22003b01aa8072e81d610a6a01a690679995358ec10f0064c80078e019fc081e3106ad03a81ee601facd5da6e92dd4e81074f5d281ea4061132df656c107be43b2dd201071ec0fd95329041f200e6073e429a00698419be301cb506aeb2e7f5ac1064b6a3b25681a7ec95a041c7f069945f372e14a411770002594c410c0370078801b65001c67070981cbecb9d65b041bb5b9c965a041cabfd65419041d28077f01b3806abc39c006af01d950a0107654380568c01d95101072a98a128028bb (cond (Nat.blt j 37) 0x154cb63a076d8c86410648c18e1dc8631904cb1098c4281001da006ca01da30a3d8021950c10a0c463e36fe563098fc1b7b7bc42606de01c41b7e001d7c7c1da20a39c293c08283b0a2ec18e7460001ee107af81f6506deff6ea4641078a1952a46c10a5cc006a00da967041da4da65439041b600a5c0b069ccce87fbd94c86411fe0749829213ea0c29e80a7a429f606c8429f4532961b041ff6001b6a06db81b6b06dc4182e0a3b01830075e41ced07ae41cf1062881cc1a7b0a67f1d97f65b041cf5a4b752a06eb65d28113f13c532610b05d0a586c1fd961090403803f6a541201b6606d8c1b641bd06d9c1b6c77e0609829ea06bb04c84c01da532e073f81aad079b41d66a7c865a041a2906cd759508241d654219056b028fa06c8ccc84d01a7e07b07f13b170dc852190692e14a8117406916217106bb8ec95a047943ac7841c790029b60758829b70a6e07076b428600a7bc1db006bccca4c9c20a7941b2f0a3d81da30a28c1eb907aa800a4a029e2076a0407aa41f790a0cfb3f6a28107adc1db9a87d63b041de52a600287f0a2f01a630a3c85181b2b0a3b028e907d8043b724727220006aec1b2a0a3ac28e82429b10a6c829b3074fc3b2ea201 0x4eaffb64c6413ad2e6190c6412429eb76ed94a040db8654904fe883e00cb7528041c830a7a81970064f54990c6811000a78002e9d4016e50a7c94fd9431904e90150c4201001af4875942b0419ceb8cac29bbba7d94b05b8019e67ab001afd7ae06bf96e4fc02a19420173c06ce029f10ea86580403e5d9415b846a659210a0429e9ecaf98b055fc1e360a4a403b2e80100dca67041bb6dc6543904e00dba7305ad82a3600dca7705de029d50a010a75408041d7a7a70bc0b43a41b31e010e82dd764ec10a4cc18700f9ecbf97b04006bb178c1af70ec76580578f72188641c75d93b04de03d06fe92e18a81cb8d96b0400a8f429a40f3067ec03ae9c81063b029286bb00cb654041930064c4812d0a99d7e803fa9d0100ec654043f9d520110df01ab75b7066f0ddbfae4864175eb93a0402cc2662673360ab35454458d84193860700707fa0de0ca0b24997fb2e46412653340a92dab044a66aa54cb93a07b3f6d68140036a33d5b84c1933db8631904006ab419b236875a863a0418ee00019484c1652931b048ec8f0cac2801d5082016a20a854280772150e41110ec26280628c287307898d84ee99f800639e18ee46c133220016000ec854043b150a01)) (cond (Nat.blt j 39) 0x42a682838428c29a827d47c0af06ec80372d9c10aca42a3f1ef1c19f30a9b0df3719086410fea75805cda9fb192810ec7528041a6c06de1d32e4e814360019ec86cb94a046241f428d0e803cd8c1c463e8073801dfe0ec652804fa02ae122e1aa0ec8628042aff3fd65cb94a050cb6e50c6413fd07c005060d069819a00abf0296c060d619650ac142ddb9421904bf1db2e52810a8e400a8cc183a0eda758042ab80a40ea7658045eafd97a043fa99601001e6f44197740000643200500a763280418640629876319041971a6ec84a07721086411509429484201758432a041b3e3fd064b02aeb208fa96e10a81065b402e70640a7520807650c4241526310a04018196907c0ecba58045ba96e192810a8c5fec2aa432536e077ac1ca20a764280418e1d650ec1060d4fe5f70062b7390608dfac29fe141a38077a031d4ca013f70a88850c26019a8065d50c5d6800a4b8eed100182e6f9064f81c310140a4b01e387303b92fe2ff3c182d064f41c306f875cb84a05972e12810edc758043b719601143b6d96016e30a7dddb2e1281b76d94b041a040002dd94017bb0630a9c3b3f6de810ec64280419319364ec1c76d94b0429ef00ef1481f9cdd839d94a01 (cond (Nat.blt j 40) 0x14af5aa1e112207813316216a644e829fb4a90120a7d95dc71e00a5f02b27142a630a8e61d6e52c10aa93f6ea5241fecb949042ab10a2c829a7260001bf106289ab65950c6410a5ec19fe0a8c440019919418a53f94a2874b93b0401b823600754240401d909814a44340c4dc1fba5a5072ac1a2c0a7f029a067a0ac818aa4c68157e57c0f60aca01b003029e50a7c57841d0c42010aae032150a014690a7e01f6b061c029fc1220abf1ed4037215417b2c54d93b044a84e400a9e9ef832e1c2010aa8a1e4842810a9cb6ea48641865a94b042a24874a92b041f680a6c02a2d4354780a6f99ec6a81c7f0a8801fae0fa12b7addba9319056d829e30b85428051b0dd5ea40774072c02ae253b0a9c829fc1029630a590cea61950a410a59402150d4106fd90841b3f079a41f2e002aeb38187f06dd81afd079a019a6067f832e942010aaa41f2c07600a85020402a14881067de1648428106bed59bfb648641067e840a69419b9f98752907e614864146b0002e1d841b86d92b0419e67bf065fc61f8060ec2c11a0029d488152a931a042a710a30a7ec19e3065f800a79c2c029fa061900150c901066a8150842016317641f306766c06ea19fdaf87e02f83b1d0a01 0x10708429f206106e9c1a4f9854219047c88a81ce407ba82ab2476e14864107180183c0a8d81d620ec8528041ca41b7081b3e074b82b630610738c000a8544041d34102ae7fecb619051e402e584c1477191fc084cb63a06172d8e8147d0a853280610a586c11e0db961090401651a3281d230c1c7f0abd018302a4064fc2aa52e2072b41cf70739c3b29ca01071b400728cc0aad42aa4106881c6506cb14a41bfedb963190614a4c6c14b31aa001d3a00ba855041c7b07fa01ca70ca542804032a5501002b2f072bc29ff852961b041b240a881484198f90032195011c1bf6060961e58c681879542a0503f72550e41543961b041fbf4ba00cb95605f16a7f417a28e42e07e8000a9d04073989cdcfc00a8941cf80a39169c1cf100a8751042b250729429f5072a030a6a822710a8e06e82aab0aaf81ce40ade800748840150a586c11af0aca82aa2021ed50a8114407ed92c45885c858c6b54d63b041f77438002a31066bc2aa4072f40073ee1e950a810a7fc5c01fb206bd10d41f740aa8bb3ee968116e16d01ad5c80784de1d57b723073941eee1b10ad88406fdbb7f6628172b0ade029ac0acb09943b21c2010aad550aa9965c2a3a601f7f068902a6446c)))))) (cond (Nat.blt j 61) (cond (Nat.blt j 51) (cond (Nat.blt j 46) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x14d5a04f44d44f9ca42b761a6438005c8af8afc9b4b836e9952411e0065b0186b0769c19e81e10eca758041f3b631db87549045c8db4e94bfc03b21d0107ba8790d0d0bd5851481df02fd50bfc2b71dc8654905407cb46bdebc1bfd2ff0159c59059696d90a81a5b742a041ab0164161b7ec84a043add96010c197f0a988fac5a8f9a9fb2da813e9124002b6906aae9db212c1dcb7649044e84cbabf2de8113300196a07dc01cad1108c4edd6190a8113906a9c0321914113a13700029d49010ea752804bb003aa1d012e512c12edba7649042b3ed9643190772190e4117b12a06fa5decbac0071e82a24064ac1c7b063c47ec1d3a0ada8433c4f04a4067c13ac2a6e52ddc93219041c7752b0718c2b21d324ec107284af41c350aeb42bf92a12a336c070b5de06a06bc8ec6b402e00075426054bd31342a122f2a30a0b819ab406943a950a010afb01c2ad654319041d3500cb963041b75dcb9619049ac1d2306da82a660ec9828046fc2a81f751772d50e41a8ecb5a07abf2d6813ac029ed50a81a8b542a04ae02a084201872961b060a54c6813a50a98c9881b2606100019509411f522d0aef42b6406cb8ac42a3a4f806ed1cfd3981eef98753190400af941eb5 0x106f9c2c3557a076e01a61076fc1fe70ace8000fedc4049881c300f226907fb0e079c7f6595241074e819ae301ce80a9c81ce9269076a01da9071dc2bb80ada8253e4f2068f82abc57706f9003300725a0081db407ef4a802be90afc41d690b0d428270acdc39c2b3a0ace42ec3900076e81be30acd46088d07d48cc1bbe073dc2c3d0aae01bf406f88ab0bc41ce9079b48f96ed5a02d4007f0a32acf65421904bbc298aa98bc1ae90acdc1db90aae01d6584b963a0616e58e81074954902a82ac9a89b0007cc81c7e062ec1d30fd6421906ea3592c1076d0207d2a607580a942ab3076fc1d223be06d8d3e429d48499c2a09a4022c22b06ed81cef2a4072a16cc8d94fc2b400acac2a651330aca44d02b27066e81c6c07ea42c274e91bf5761b91bc17e0adf01f660adec19760ade002680a5d5df818c2b2a0739c19740a9904c81cb606aec2b280afb84cc1cba0ac98c954cc5b42a2a242c3d0798c20b0982b205f80adb02a710adecca80076a03f6a1e01076b819a863928182d062d0b0ade47b82b6a1829e35731375230ae99d72a52810ade52d04f81d301b9074914e94e02a04f02a148201283074994990c2810adfd6a800a991c0aef41b21001ca91b7) (cond (Nat.blt j 44) 0x418e60a1e08d41b2e07dcc1aa47ee07b9819ff187001da32eb077d41baa065955a8c0659019b90b1e028773403a619415b10b19029eb07dc419690ad95f8418b707eac0294c90107f842ca4875d93b046d81ca806ca81fb447f5707ea07b881fb6c4d752a075d7a4ec1002aee16e064b41a7d0c1d7d2e507fe559051819b30aecc58372e4c6415ab2d9f82bb40ac9080acfcc6f71bf25bf419630a28428700acac287c0a4d828aa0a6e80069c42abd5ae5aa0abdc4b82b61077a02afc0b0841b3106bb0196b0a1bc2c7007ea818bd0b1c95888b01fa4001f6b0abac5ac847a064a81cb70aabc1a7a064f15859524c6c1f9654190419ae07ea82c34fd95439044e96a96982aff1750acf42b3a0af9c29b50a0d4287b06b8c20abe01ff306cb42b2b077902bfd0659c2c6c062e42c6e22807e8000aeb21d6e4ec1102bad1b814287a0a1c428a384a532a045849064ec286800196a075941db406a802b750b1989075e02ae70a1801fef068a94b82b622b706fb42b680edb848042baa0a0d002ea10015aa84a752a042a2484a952a0429ff0a9c0025484c1fd95219042c645a057c075bc282e0b1885ac9c028330a6ac6c019340a1a8287b0a1844ea95364ac1002abd (cond (Nat.blt j 45) 0x41f20072e01ab917fb65da41073e81f2c00d973604035cc8c107edc1fb8001f370a0df13660a81155fc1faf066a55e3f94c82415a007ed61ca546c1d87e53b04188007a8c1fb1829651a041df107e83b5944241077c50d006aa0ae9589d92ef07a802bef37b07f842ce42f2077bc33761050ee2c1ef43ba1cc001e2d0abd82bee07f802ce30ae9182ee00a95360402e14d01a7b853a043a8b88bb8ed83fb2ea0107bbc70867152f007ca83010a4d390d9044042b0c4320805807ef970a0971361ce810a0981fbf001de62ec1cba82abe0003660d015f00098323053f82a4c820100d953404b981eac2e807784342a751a04b982ab82e400ff82d0842010c421080692e0ca8100b4324041ff8200070cc2b7aba7d93b041dbb07fd81fbfe65321904adc507a8ffb658641076dcadcca9d4681bad953a042a76001ef307bd01ff307eb01ff6c4d872a0661cc86410e70a7320807b65842412b5001aa20ac816ec1c2800f0a0841a60072982c31065ac2bfb241aa1e987429042af15b9062c02b6d7e906bd819767ea07fa82cad072c95e840b1fc029d50010a7c8287d7f607ee01970f965409055bc8106f929c00aa80197798632190400af841aa707eb8329d4a01 0x42d310a4c02a3d2c2cee6f9141eef0a2a01e7d3ab0b4cccd4dfc28650753a0079841f630a3f81cbe072e0e881cea13d3a3546310a041f7d42847d0a263d462872931b04287a0ab0a1f3b61d4e41002d25078e828f70aea81f210a3e81e3d6730a1841ffa0b4bd9d12942c3e0b0f19dcdd59e57cd7801eb807fb06bc02a1c90107fc01f21382a1c4201772073d432d086010075100045ac18ea47b06607dded3660a81001b6f076954c3694c8641530dba5219042ab90650a1801f77064302d27dba7519056817d01fb80abfc55ba5b300a7322042af500a83260420acfcd0abfc05f53f91633702c007af938c1fec078b41ef5cbd984a041fbb073a41fe25aefed6519051c01f6c46fb4d983a042a0c8201832961b0401a300a975104282e12500a8526059101c7f0d7b0fc04e8d9c207ad81fe4078941fb40789969c907146a0ab9c2ae9013b96b42a3807cd42ab45a64640690754293ab0a1881f29073841f363800ab841fe307f882b2e0b3fc2aef0ac80062fd9f653a054f41842ae04370620ab8d7902ae5cb9d53b0430aac16881fe007efc2b2b0b3f020abf42b300abb02af000fa84d040169d18c1eaf0a75108041dfd077f8043c061a4b932a04e882839))) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x42bed987e53b042bb8073b51e02ce0430076942ce307eb01dad0b407ee42b766419fd0a39c1f250a568667b44566601d842bb007b942ca60a1e01d21182bab5a20b0f029e20f03a626ba8b853a044e99e5ad56a8b854a042ec6f02bf607bdc1fa90b2f41da2079942ce0076a8ea963ac5c1f46e87ace941ca8382b660f107dc019fa0a3931f610a81d84e63b0400b1f82e14ca01075e01c2224806dec1e6f0c74218042e108601006542704021d09c13e9425075e81fa17687630b3c81c3c6be54a852a041ef9079d8296d06cc41ce63d107cf614e582c10a7dc1ce707d902c7100f90d941cef0afa41c39077e81df9004b59b1abc2bc1f7d5c2d6d0b2c41b79075d82cb406a881e654031c842010b7210804031d0901101cef3b907484ee9306aec28b5361675ed8543904786df614a81001ce807bc08d01d7562be654219042963072f261f996c1075d803fa59c1fe632190765798ec10c2e07b214e586c17ff0a7802b650019e10a2af1f61528106c8c017f382ec2d01aaf0a2a45669009310504018c4041073840258c0810033a9079a01cbb3a006cefb614c64100ea0ce4cb800b1f0bbc5e805e90b4001e3e07abea2e1d2810b87408041eae07acc1c6337e 0x440aee0007ef83b65d2010aecbf65cc6410a6a82bb5538011fc2de80afb04d400a974280419793c207cf01f6007d8c2bfb0637ac002db60b6dd09c30afec28220b5c02bbc0a5a5aa510afb8193e0b78c1afa068c2dd358ec1002bf807dfc29670ade0e074a42db907bb8f0a6a42baa0b1ed0ac2cfc0bd282cee7b647a0b78c2be70b49c2de1074982be4429631a050a5842813edfed631907fb58424100a5320041d340aeadca94c681ba3d61b042a3942a310a0405300b39c197942066b0768890ed972804006ca42cf925df82bed0a4f01f320b8742804021d0901fd97439042da60b2b4ff4752b0b38802a608813fa665829631a05ca58c68136e365ca81002d6b342da10cba828042da30b69020af902b760a4cc00af919882872382db50b4e42ba50aee1167c0a4c99c82bb7b74d53b050dd946810b6a81ae1084310806e9f58ec106cb8c5d9428182a731a075d394ec10b8210806e35d0a81001efa5650aee98e02ae3102b7b069898e97f19a19b9bdd9bc1f2266700287d0a4891b41b6106f075cc1b801d0c8011b60adb8286d06cf8807ac82d3d7a35635776360ab842866d96fd5b042da8a8b964a041a3efd95309058d7f94c864166c0076504041efb) (cond (Nat.blt j 49) 0x10028770b5b45882d245a20b4e5dc91c9af4282606007a0b8809b01bea0ff002bf40b3b02bf70a4f42a740b59090b8b07b02d6c0ae9f67fb5a8116c0b4882ba00a2c803b594c1060802d38d65fe3b042bb10a4a4186d070b02afd0a9d82aa207cdc28ea0b8982a5d0601d97e32b042df7ba7d52b041fa90b89c2df984a721a042af60029ed0c1f790a2f43b6a1e0107de81f7e07dfdac4182a0a1d42e224af6e60678459028bf0b88428b8002df20a5f518dfe0014840c10a3ec2aa40a7d82dfb0a9e42dfe0b881d9819bf7e70b4d42dee00015084c114bd54210905fa02bb1082c3207ee429a10b7cc2be30aaa4286e0758180b0842be44b40b4b000b0c82e2307aa1085942c1002c75075fdcd51a41fb607a9802a590817bf6ad0ace028bd0791e30b6c428670b6d1da42bb4fd95319041edb981d8c4201482bf10aed9c8819aa842931b05b84207db10e02da10a5e82bf406206984196f06a06cac007dc8781b881f73001f2239da1cf82baffa64219046f5a9c2dabba9d64b041faedba6519041efc07bf508c2dec0b7bca66b7375675610b6b028bb005310305af821cc4201141db70f00b4c020b78c1bad0a2843b8084a652a042ba56b80a6bae365d28153b (cond (Nat.blt j 50) 0x10050b4f8087a432a05ca90c6814a5002c600b3d4029508810b88295358ec1077ac00a6f429be0afb82902aaa075fc29ff0b0e42c3a0b4c42cf14a1075e02d724650b5e84cc2a01e81f02d37076bc2c260b0f41f41d7c0aad81e41fc1ec1f801230a6f42d3007ed4186407eb8afc2e2b0b8e01f630b8d91a829fc001f31736633004210205685ba44847d58981eae5ae1e60a6ec1f644e00b4fc2d2e26e1ee07ecc2d775b867b0b8a828f34620b181be8e887b02a20076e41dac0afcc2a330b3b9db82a3f0abe42a6d0adf404e30a5b97142c6b7fb0a1c1ba42b740a3e42d42e3c0b7c1c99b882e1c8c30b0b01dba0b0c02c2d0b0bddb42c700b8f5cd1c9d8c5680584481288456584b932a042e284e61ec06fc9ae4006fcdbdc2c3b4a073262f4f984a962a0429b70b8981faf06fc1b8428ec001ba00b1981fed077ec2e600a6d42c340a6d82e2707cf029f90b2b02aa60afdc1f3d0a7f01f3e07cfc2c72063a42a2e101f610a3ec2bf800a97440425f10afe02e210a6b02e2207eb98811c82e250aaf98b000b89d6c42e231e706fb42d270a2984b80067e0477062a17e5fe0c20b4e53942d261e65b01e70a3ac2be76f243a076907900067b1dcc1df507fe02820 0x43ae14a01078f01e3d002d76215430a042d730b7a8057aa7c964a054c02e2d0ba980061c829f452f0b9ec00a2ac03f6a44100fd963041f7300fa9670460654328042d6d2380b5ac98c2d69fd9642907f65902410a7a4eb9485902c10b1a8186a077e149deac1bb507bc029ec001efb0b2982dbc07aa8026190c10ef0a7ddd06dc41fbb0b2901bab0b5f0b0b4c8a07df81f7f077c829a30b75328041f7a0b9c01c6d0b6d02e6e5240a8d0186708772313b0a9981feb0abd004e5122076d81df522207f942e620a7a82e65062d02af7071b42abf0abe43b654a010a18edf654a810b79c1e350b5bc1bbe00a9212041de4219630a041de10b5a0007d902c6d082e3d0b7f42e60060a42af2001fbf0b6c01fe6077bc1f6f2ba075d800b38c1d330a6f4183a4e0060fd3f002274500a227b067e9ea420b3881dec4b607bcc2e3a4b713007ef5dc81fe4077b4afd0f9f941f21001de707dc0207ef01fe007f8c1dec0b38c2d3e2b107cc81ae907f901fef72a075cdca4addcc51dcae11e400b8dc2e380b9942e3b07dc02da90b1902e630b390d2ee0b7e02ce243b3282e83271c50b58c60b1a42a2feda420904a06ed2e97692c12f000cba54041ab901c95bc81fea0b04a9)))) (cond (Nat.blt j 56) (cond (Nat.blt j 53) (cond (Nat.blt j 52) 0x428f60bac4007fc401d94c81060c02a3b0028350a5e4abc283c0639d3221202e230b8942d3e0b8982e70071f020b9e82d2d0b1b4297a0a5c42cb90bbb41dfd002da306ef018a3565062a42d620739192a54a810b9d41aa72c1aae0d7d828ef07b9f66084241060e02c6507dfc296506aa82ee90c1ebb001e750bba41e7707ef0187b073aea2e54a81218530a041eb80002e9d9c10a49c20b5f018a2072f41d731000a4902e71d953109042c635a00b2bc28e3002d7906ec81879069f94ec32994a010c1cb206aad6c16c65934cac163f07dd42e7f06a802e6306a8c00a0a020a5cc18f606eb428320a3842a360020a38030a38829390b0e400a8d42a340609c28e6060ac2e3f0028be0a6dd79c1a6f009b94e800628c2a251ee5604ee26d06fb81aed0a0a41c6a0b68c18b406eb14e400728828670b9f81fa90a965180429ff0b5ac282027a0a09c18b2082b31062842a2353e56007ba01e350029b9078bc2da13cbe82e2a5c01948441061e8df03aa14a010b89a61d902410b0841ca10a0eb7258c2410b7fc2def0b0841e3f0bacc182b1c1f2e07aa01ea914019508c14f400542170428b91c2ea1069ec1ca20a8a02e1d06014f70a2c8790047843907cec1ebf 0x41e750aae41eb900fa9740403ea1d010b5fc287c0a4c01876069b4296c002de50b78a19658ec16a307a882a320a6ea61cc424100753160422605b22bf5ab0bbf81c600b8ac2df50b8b82ea70a29c29e00acc42da50ae942d7b3620a1e070018f40b9f880bbf41f3b070fc2a280ae902df40a9c828f70bbcc29bf0658801c840c10b5e82e2a0baf61c6582c10bbe82a2407dbc29b1062f028e60c2daea8b654a0428740618800ba88cf42da00075420076e5d0e41132002e3a0bbd01eff0b8f428710a3c01ffc0adf661f58ec10ad0a6e0187300025d8dc1063f42d6e079e01eea0b5801e300b6881f700690b0c8292f00da9570419c3cc29ed0b9cc2b790b1cb6948424198751090428b90b7652804d070b76595024106ee41c2ded96549041bed321540b042df600a5420042de207dfc1c2c06e06d0ba982cef0a9b01f6e0b5836e90c2410b8d02daf965d43b042c65078e8bdbfb50c24157c875ed4b0430a0f41c3e0b8a802a14901002c64875a43b041e38064a4057157257307dc418a2142eb40a8fc2eb50badd4942eb80c2da806f8418a856a062b82d670b9d89f82ce60b1fc2b6c0b1e42ee10b4876e9d4e4166f0bbac2eec0649c28f506a842eb0) (cond (Nat.blt j 54) 0x56adcfc90818ad5752846b90aef02e780aeec2f310b9d0017d0ca7428041ac60bd802f30064882f2f1b00d69f6d94c6416b60aee02e71003ff6d8c42410b9bc32d8ca0100306bed6882f651018fd1ab001f23ed653190568018a4ed63109045d06a3b65d0e410fd97280400b38418c28630a190e0bc9c2ab20bca02ab55780bcac192d0760aac44dc2a310badc2dfa0b7dc197b062d02f290a1942f2c0b8a42f2d0aef82e2b0fd9528042e2c0640054303041902eae0add450bcd02bbb11788b063ec2bad0fd9748042f210b9a01af2d65ed3b041ff50a1c42f2e0bced6d04b44ac1d3600287a1400b9d02f2e0abd070a1e440b8ec2bb90b2bc39c2e6d07a916981d6c079bc1e770bcc42e2f0b8b41922549630a04292521a540a042e30002bb4074a428773710ae96a6d94a810095420042e3c0bbe42e600b9882e610b9902e63016e02d3f063d42aae0aeb82d2d0ac8000a1fcbe428a6064c490a0e429770bb90297867d0a8f42d390b4e82cb60b5dc2ebe0a70b4f02cba0b59429bb876954b041f0187b26a0a29840b9b02d270b9b82e6f00a97320402a1cc810badc28af0738829f00a7842d2e0798c2f2c079902f340029750b3f98842cee0bbc43e9cca01 (cond (Nat.blt j 55) 0x10ad9c2b2a06000652150428b10b5b02bfe4c2eba0bdcc00b6e82d7b87a963a042dad0bcb96882d3a0ad91dcc2b2700c854605df82dab00c8751042f7f06fb09f050bdbc2fabfecb769042fa800b965304183f060e82d3a74cb63a041cb347f1f206d80186c0051ae7690b4e06e1d0bdb3b58c8641974d63b046e32ff65e81072bc01ef1ab1eedba731905d93b6594641060ddb9818350bd8c2fa00bd989e000bda42d3e0b6ac2a600a58428a10acdc2afa7720a2882d3d1b10afbc1902d31102f640baac29ff2772b2ed53219059f9b9069c2d61ed97319042d620bdf42f70002f7d0bdbc367c6e21a50b4ff6e5cc641036d9442416e00bcb42ea1002e33062c82e7c0bd881f390b691bc8287a0abcc2d3b0aee02ea8202b3362a0790bacc2dee102be30a5a42bf40a4e82be9156dddac1eb5546f94082ea40bcf515b541b942f2c0ba8000a2982ea50b9902df2429531a050e42afa1401818b3062c82f6b0bca4296a0b9f56c02f3a0095320042ea00a28c2ea20b9842def4370b7b02afc5b307ac5ca54c681429310a042af6006ed652190418ae00d65230418ac0bc8c2abe0b9dffb5486410bccc2e7aca7ed5b042bbd0a1f040abd42de800293d0afa0292e 0x42fa100ca651042e32063d418e30a7f3b1bf56c164cb53a055b400a3c803fb2941061b41abd0a4a5b0b8b84fc28be062ffa9bf56c17b00b39bb2bf56c10b38d93294e814fa0b2ce1b294e816bb063b018ed7b25670b8b81bb5002fba2000a9d01dc2e280b3b82de30bdd82ff30be8c2b6f0b6aa1298ca817e6107d109d8c6810b79c8901c34974d53b048f01bc1cfd03b658c6412270bfbc000eda65042fb30bec081ee43b00963130658f546c14ae1418750c2fe0a7b953a057002bb70b78428ad77f329510a04a001f818bd0c2b620b5cc70b6802dbf0bde08076c87b8d071f0e007b81fb47a9201f418bc082b61678102f21002f670bdbc2df30b7e418bc0ad9018aa4432190a017b50b5882df90b4cc2fa00b2d41bbe021d294ec10b6e88902d6e0f87428058802f7287ca96a041dab5fe0b5d860b3900061a42d717b27a61a50b5bf6e588641962d51b04025884c10aced1f090bec46ca9ed5b05efed5109069d354ec10feda78040060a9d32a4a810b7a82cf4061efb54c82410b2902d330b2982d24019982b680b6900329d0810b48818780b3c42ca40b28800a2dc2de1009654005a0a2e029f60bd8f714c864100c54350430bde42d6e0b6ec2a704428b1))) (cond (Nat.blt j 58) (cond (Nat.blt j 57) 0x1142f640a9d4036994c10e0e03f5952010e0a829f20b9b01aea0bdec2e360e0d4382d0a5882eb20fd9548042bba0b0cc2eb50afe82e371fe062ac2c2c0b09418fa07eb000aaa4037195c100da6570418a70ab0bab82e2f065b829ef0b8a4196d0b4916065d819260bad81d31067e0014c80810bad920e080e0669830bf953f5524842814fa002bb30aed42bb628182c26406fe82fe80bfa42feaa64d32b042ca70b3c82cf50b5d82d750b5e8206fb82f700b6b019a70b6cc2ff1002b7f00feb84043fa192010c29b40bdb723fb5a810668c2fed02d97b4ec1865ed3b042d750bfa80065c419273bc1660e0bced43825742931b042bea001924064982fb80aea42dba27007dac2fbf0b98d9b4192e06fbc382e07ff01d2f06f902ff40e56e00bda5ca99468166b965d31b041bf0fed31090400e0ac18260e0a419a70b8fc2d6c06f4ea0819200b6d819220bed00065d13ac19200b395ff18f88d36a194e4106fa42fe10b59000a4b82a6c0bee4196e061ccbdc18740b1902fb3066a02daf00a543504bdd3483827303b29520100eca84040329d4410e1d294ac10b2f82e370654701e845fd40063dc30adf02cbd0b8d82df00639829ff06ee9d32d4e814f8002faa 0x10e1f001020e1fc2ab20aab1f85fac2e737be0b8b8183f060c9df0186c0aef5dfc2aa30afe029f5063f1f882b2d00387f0e18438a00abd366194641063f82b2b0e0f42b2c0b10fd0b4a8000fed960438780b7ac1dfb0adee61354ec174b953a043e42d26002af50f80baa42e6509ee9f91edc2e273a836d7750aed9de120b7a0182d0f6002ead0aca82bb40e1dc40ba8430e1cc20e1d02b3d0f50acb818f80afc02b250abfc006ed4dac3878063dc2b250ac9000b9841929060f82e60063d82b630ee0ac8c2bee063e000b8c02b320abf8e0ac882b3a063d43871369002b776fe0bcfc2bb00afb02b2a003821066a82b20142a220aa8819a0068ac1939075902070942de20abc01d6277f0aef419b00e1d438330e1bc2baf0aba5ea1ff001b80afa82beb0a79819bd066bc38747b00aaa43872077c838711e93194a810a1bf197b4ec100296d0baf42f350b9e002a619810e0e019a60a5bc2e82b730e1842f6e066a427ac066ad2cc4a02af70e180014386d077b4383f0e1b02af60a8fb2934cac17e66a30a1aa93254a81c95ed3b0400f61230a8d82a276a26a40abc83f6612011236f40acb4aa848292e5ca810ae8c00e0a82bb50aedc382b0e0b42bb80e0b82bb9) (cond (Nat.blt j 59) 0x42efe0b0d01fff065a018bd0bbbc30acdc4ebb55086410bba81a200e2d42a2b065b4197a075ac1978065d419770028741820e2d0383c062e82b2e002ee2082e200b89c2af80ad982b381370020e0ec8bc1a360aad460038b70aab02b640acdbfb54c6410032a18a010a5e41db206de0386b0e1a040baf419660648829320659c2b300648c28ac0a2a819f90b8f7fb550241063f723ad92810acc5e982af10038ab065dc1ca64b10bb8019a3565fd53109040354c8c1063b8193d0b5ec1dac071d428acb64ed3b040065c82f22069901d7d0bc8c1976068942ebd0e29c29b7962d31b043863065f819ad0669c19a80669819a507dc41f720e40e0b81ca1076a81c6c0aca01f40064c019f1182eb2063d029640bbb42dbc066dfb65486410a0d82aac063c419770e0dc1b6e067d019a306dc8021884c10e0b36ea086410e2a1d32a0a8106dd02de01e70b6fc1c63002bfb0a7bc29f00a7cc1e29078a829f60e1d93482aec066ec18ed0a6a0382d34283f0a1802ba50828620b98038770acb80142b710a9d42bfc0afa047e20c38c1937064902b310acac48c2b240aa882a7aa4c962a0438a200387d0e1882eb20e0982bec0658c2a780afa42d6f002e2f065d01934 (cond (Nat.blt j 60) 0x50c5bf800abf038fa0b1c4387d0bda69f2e12810a0f0006fe1de1de5de82c23076841bf90e0d0242c72c074ac2a6707aa01af223e002c42a3f4b90a9981af123d0abcc1b4c90da02a63067a01c7c0ae8c2efe5300bbfc2e280ac9419ea7018be2c29ea0a6ec1df507be76ea1464100fcba4047064f01a710bcdc32a192010a6c81bb810d9c28ec0669c19b0062c818bf328510a06a2e54e810a08800bc8019e3066c402190881062f028e80649800e1f02f62066d0186e428531a0419240a39801c387a066c82f620be8c186b076f4186c0bbf85232075884066fc19ee067a028b60def438250e1c038ed0e3b366190e4107ec8017d7b006ecdecc1fb07b607ec429b2009b02c62068d038eb0a6c438e92607b07af06795ec828b37b5002b64071e8f0b8de61f552c10018e0064b81a630bca4282a102bab07ac828a10ad8458c29657b6165075dfb59086410a387b65442412e30ade819a10668802261fb56c10acf82d6e063e5ecc2a330bfec28be063e838660e38c38e2d984219042b6f07ea0197f07eb819a2066d028e5cb8ed5b042eb7e96fd5b042bb4cae964a043290ca01004ec30ada81a3b0e2f43860002ba80aab019674029be0abf038690b4c01a38 0x17b80b1842ae40065436041a2806901cf8296d0a3c43079901e260bfa82ffd0799d3fc1d220748c4076a438eb0638c6064b81a605300abbdff3729d924106fec386f6a853306a85ab829fa0a3f1ff80079cc2aee0e0b429620bdf82fbb0769daf02c360e3a4386c0a6b42ff90a8c81e65068901a3fa5cb84a0418e00c192b52d7f9081ff653107fddab029f80a3e9ff000e1b19914bd8f98f400b1e99819841cafa5c842a04292bc84ed3b040067f57f81869066c57f765950a415ec061d47182b2d0e4ac2e790bddc3929064b02b3ca4c862a0729358ac10bdfed62190429250e3e438230b1802c7f0bec41a350e2fdfa321bb4ec1001df40b0a029bf0b0a81ef40a9cc38f70e3d82936002be90a2ffb658864107bc9ef02fee0b1ec2bef0aee42c220b0fc1ef3725002f250bc9818fc0bc9d4e55190ca810bc9d7901c76068dd1a41a2f0b090287a0bfb02f2c0ba53f0a9c82067cc183f0669c186c0bdc42c790aedc2bf10b0f42bf60050e3c94ac5e159419b6066f802e108811c2bb50fcb4280440a3eb2f65d2817220a9a94cc04b6101c3ad97e65b042b391bc09fac1da80a3dc29ba0aec5bfc19b946b5600038eb0a0f82ef90bda82a670b1c9bfc2bea46a))))) (cond (Nat.blt j 71) (cond (Nat.blt j 66) (cond (Nat.blt j 63) (cond (Nat.blt j 62) 0x42de20b1cd0ac2a6f0e0d81a7c0a6d01ee70bde01a7d0600a6f81aa301de1ec02c705b70e5b82a6e0e3c42c720b78400aa9dfb9fbc2c78071b82afb0bdd190b5fc2d270aae419673838c00a69120b9f42b7a078f0396c0bae81fed0e3bd50e290392b642c7700a0b0bc2925078ec90ac9c29270e198292a5ae082c200a598297b0b1bda9c2a6b0a3881a78178069d1eb429ba6f5069fc383207b8c1f36700076fc38a41dccc407b881f35ed9431907b65086416bf6e5069f000e0b82e590a0185b964a04382e5f572d06ad428b8069e56bc28bc172077e1ce0057d7a60a9805c53f800a28c2c6a0a3815b4382a0c2d20102a630e0b01a770b19c28b606c07cc438600a2ec39350e0f5cb038790a4f96fc387c07c904802abe3f33f40040a2882c690e4cc28bf0e0a4025d88c10b3f8258842010a9803829069d02c6406907cb82c620b6cc39600e38c00e4a050f70ad84393f0bab41fe00e38880e1dc30ba9f6e1d8a410b2803828068881a722c19c00b2d032e1ce0106080403661d8a410a7c829af0b0f019fe069b838230630a4e01e2c7640a3e5c8c00e4e42ea707ee838bc0e4dc032e94810e1c030ad98392acad654a04fcc2f3b0bff8607abc00adf037b6 0x100d932104292006ad81ab20a5dc2bab0e6a42ef70a9c0392c0e69c29a6073f828dcd028020b2d039aa071c42ee302619506417e50bfcc19a80019a00bca81a6a0af07b07c0a6f80102f2906ae41a690ae1e307a4260ac90183d0add02c2d0b1c42af2063f82cfc0e1bc2af807dcd94b4c6c106af02ca80b39c1ea40839650acb42cf00e689ee9ee42cee1397bc17513a0039260b3b02b780b3a42d6f0029f10a3d81ab00aa8829e70170cb9828042c6c5402e6198100b9761041b3506ba121c1cbb0a4e01ee108dcc1ab262e6fb0e195707bd80065dc507e9428f50e19c032e5d015bf077c5bc838b60ada030be8838650e2e01f670a99827650a9e1ef8287b1a91f30abdc00a89c28ee06bac29e05e45e5436069dc00e1841eb60be8d26f1001f672250e1882b65564077b802ca0839780a7b4386107d9829760e5ddd842a2f001ff80e3e838af1c19712720ab8c20a9dc2fe60b1ec1d660ac8038600e1895fc28b05ea62b0bfb50f02cf65ab5a9002fe306a8c2cbd00a96540428ae08383c0e0f9bfc38600abf800bdf402e591410e2bdba95c99cda821da50ec1001aa56a20a7813b01a7fa5cb93a0400b1c438390e5bc2ce60779038f2060cc38a90acec38a7) (cond (Nat.blt j 64) 0x10a6ac2ab30a3f18bc2abf0e4f440aaf4a0a78429b57b40a7890a0c42810a78c00a9941f2e0a8fc38b15b5076e01f62078fda0e49158838f507bf838a90acc8297607ccc29780e4ec29790c1aef0e4e8392d0aac42ab3528631a057a429b2764002eab0c7652804021948010679d92829b50a6f00210c881528431a0428f46fadba8319054a0c4281002a796f30a8c029351790bff81aef0ab855a01e620a4e01aee0e0f42b290a5a01aea0a6bc296d0a6dc2aa8077c429b965ca84a043b43930072b43fb196010098641041eea73367f0e29dac029ad06ac0196d0fec758041a6b0c296c0feba6804296a0bfbd6ec38f800ec6eb84a0431d90a010c64328041f28001cb7076e81cb80ad94386d07a9c1ae40c1aeb0a898292b06b956e94fa1d724ec10e0c839660c0066bc2f39069e42f800e4a01ae8085210804019509810a9a818eb0a88429260a680032a1d810bfb81e320a4e42af90b4fc293d078ec2a780a4fc2aa40be0a58152084281db86429044a31fae1a8175ca82a041cfe0029ec07ee029ed0abec253f53e060ac04bf0ae9cb0642108041a7b67c065e0d9c18e767b0beb829f41850e3f81abe0a98818e30a7e42d670a3f839610b3842aaa (cond (Nat.blt j 65) 0x10638c1afc6a63b96e0cbfd65a04283f079cca85aa400ade0393c0709c2b710e7c3b6bf66c16a10e7b439f00ac9438750e3b42b280e3bdd9838f10a5ec71439250e7e8393e0bfe439f80e1e42dbe081af93e26a30018bf0b7bc2ea20b7a16d5b88227e0a5bc2df60e2c4f802ebc0b8c02f6000392dc7ed65a049ac2f3e001db5060b82b600e7d4392b0b7e01af50b7e42e6f0bdb818bc0b69c2df00b6e0387adb95429042b2d01bd0bf4215082016b642e0c1db26291039280ca97280400e3f0eb42938061cc297d0e3a828340e3b039b6001daf0ace839ef0e4942df20bda02dea0818340e3a4a999c4a8c18380e4a480038eac8eb95a0439b30039e40655ad6c2f7f06cbc1b3106afc2fb907ea4d0a5c8b2838770ada8392e0e3d81bf90ad8c1ae032507bb41b276740e3901f2f0e2e839310e498386c00964310619650ec17350e4cc2ae20e86528041830060c9ca50c681fed431907f50c4241321e86fd4b043fa1ca010029b018007b841afa0aeb438ec0e6d94b42d680ace4292107f8829b000a8534041ae10a70038a50bee039b40064322042b360bfe029ad0e2d42ae10e2dc2961001afa1038b607be41ebf0e0e4393d0e6c819ee0acd40218c801 0x41a230aeac2baf070e83a30062b80070a018e30639418730639c18ae063b01e720aeb81fef0a8d41c390c2ee56690e2b82b3d068882baa00754100418ac0039380b5d42a6d066b02f6f0bb9018ef0b5802da8b8c965a042fa9b7c965a042af30b4bc18ac0aad028720aafc415d2e18e810039e6141a310a9ec38ea0bad81efc06f802ab407c9c2b39070895b5dc818bf061b4da818e6079b02ba807fa42a6a0b6901c330aeb02df637f066a02fa60aa841f650a7f82f6b0a1c819710aac82a6b0a9b42abddcb8629077218ca41a5b863a0403ae060f0bc82a829616c1bec0b407dd82fb906da439a506be42849cd79d5a439f53429f30838fe0e3f038fa0e0f839fa0abf82b7d0e5e000aabc2ab00e0f460ac902d7b0e00e7e42ab20adf01f320adf418ec06c942e82b300ac9c70a6b02e670bc63c0adc02c4183e0a7b83a25008542204296c6a00b2bc2a2b6a70e3fb2bae56810a8a1aa02dfe47a079ef2bfad681222b54ed3b0400acb0387c67f0acbc29a206dfc39a076d0698830addc2af30ade029a700ba8570438a1063982d82e610e2901aff0e4d59f0183867b0039f00e7d020b50b8842f770bdd0c2800e4a438f60a0e81ea10b68c39e30ae9c0261d0c1))) (cond (Nat.blt j 68) (cond (Nat.blt j 67) 0x10e3d4392a733642930b04183b87a642a042ebd0e6f039fe00387506cd0387700186c0b7bc037259c100d98610570e1c438720a29c387306fdc3875141a673e80aaf41a68061d81a697310bb0bfcd8841f616a50e1d01b335a30778c1ba406df02d710e5b089c20e8cc3a340e9842b6c0e8fc186d0e18839f60b79439f4002bb60aef429e60e4e1aac2b610a9b82bbecafd98a045ac3f2952010b4e02aa40b78caa819240e2ec1b3d6a10aca839a4061bc39ef6b10e4b9ac0b8c1b2906c840202ba50b5d840a1f038fc0bbb42863095fc187f079f82bba07fec1c653b1001c3343d0b4dc39bd0053217041c2506ea02db60aec41e7c0aee02a3f0718c30a5ac2f7a06dd41beb0b8e02fbb0bcec38ab0aec82bb60aed41fec07fb43a3907fb82ca500f84186f32500386e869654a042baf0aec02bb30aec81fe907fa802a611810aed429670e8d41bab07fa82e3406fa02ca10affc2c25001f70061801f3667a3b30e1a418ac076e038f70e3d42ee60bba02578070b41c22060a90dc39b70baf42fb1070801ba30bbac2db10e2cc2bac0aec42bb00aecc3a34062f81fe50b4f005f61418290054210042faf0bba438b1083a260bae000aea436a1d2010aea82bad 0x43a660eb401bed3839a27aa0e5e1eac3976dba94190439e300ba9450594e506c1652941b042f02f5fc439efdba4219042f42ef00adf418ec063b81f2900a4320058c6502c10bc4e80e78c3871063ac39e500ba6310420bc0bd3bd0be0bf02e9750ec1cb6d43b0439380bbe03a65b65d43b043a62002b2707ee02b28654943b041de27370e3dc39b643f0c00abe429fe0e39c1f2b001aa30e0b41b6d3c39250e6f0507ee818ef3f90e3981b7a069dc1f2a0e4b01b2e069adf9c39f40bac36e988641081de562762a002fa70e2fc2fe074ca62a0407773a00890e0b02ee80e4bc2ee90bae1fd90f439630e1ec0061ad89d90a4c6c10bafc50e8e83a380aef8c0bbb402d94901062f03a2d00ba62304400a6520042eb30e7b000e8ac39290e2c82eb235ca950681062e0073b0e4801cf00e3d039e87327310b8d839296ee5330b9f42bb8083a340e4a0392d0e4ec39ad001dea0a7fdfb4393a0b9dc3872434002a390e6b038f50e4d82df273407bc02bb60e8c9cd41ef173673806db018e10618dbf42eae42c07b906101862739073b838f273a73072f06ab9bb0024c40c107b841de807aa00364c541021e994a810bb859803a22001fb80bf901ebded94209041b7e) (cond (Nat.blt j 69) 0x10a0f4386838b071a01ce4063847061d41fad0a19c3a64cb5d94b0428350e994186f00b752204029d480100cba76069f2d4a810261d0c6411ab0b7432804282ecb7d94b041867003e01bf50b2acfd03aad07dec3a260abac18660e8a42e2d0b694282ced865490418690a0f0186a07e881be95b1c7d862a055d40078d01f620618c3a270a0a4694283a061a01fa0062d01be7070ec1be606188007c84c061843d01bf10086547042fae0b2984943aa807cd82ae60e9b8406f901f3b06f942f35083aeb0a9dc2feb0e8f02a7912f060b42aba060ac2968060e84902a7a0029ab060eed97652c1060a42fea060ac4b400b3a82d7d0a6a429650e8c82c380e8d1eb82f31123852910b06997652c1060d41ef40bfa04a829704c39a4514a90c6810e292610c4241ba3d91b054a8c4281003a31070bc1f7c072ac18a80e8b040b38c29a2060c8293e0e8ac3a2a0a4a02c310e8b4293f7af52a631a0439ff00864370418310a6cc183a001e250e4a81fe506afc4060c81dfb0eaf81e2c0a4fc3a61a5c864a041ee30e7d418e500864250429a17e81ad01fe42dbf7fd07aa9fec3a3e060b03abb003a7d0b8a02e2900a8755043a7e0b8a83a790e9d81fe90e7bc392a068 (cond (Nat.blt j 70) 0x4307ed428a50a6c8293c06280206cf02bb1062fc66c0060bc18b70a1d4293f001f750a88429bd0eaa42cb00a6f82071d0182e7aa0e9fc18b10a2062c829a7062ec2842a34002bae062f02ab32c00650eac81c72061bc314842010749c186f0aeb018ba0aac5ae02b33581f72242d3f0aba470719c0364c8c10ace48c030a6f43b3ccaed97a043aab26807dac18b006de43af80c022a22d06ba400e9c02ae775a842a042ae706b9c187a061ec5f05e85f800a29018776b3281879061e840ea805ec5e41b750e1bf1bb6528117e17f0a2980070f87b82a726b12002a190010e9f41b720e9fd9690ca8107da41b839f1832910b0439280a6f1972e928107cfe90b646c1174172c6eda4a0438311781770a1fc00a6b0287e0c2835083a650e9b4f06db0007da818ab0a0d42a7000292a07edc1f6d062a82dd90a0100a7422041b3806da03920079beeb619281003fb716010e688286a0e1d7175d0a81070bc6fda881fe80a1c4287010282e2c282dfe9320904032e1d810ac9c00a99920628530e8e828620e989d690ca810a0f4186a06d8039e0ed83209043a3d75a642a069b2e9281b64d83b04032e998106cf000a0935d3a4ec10a0882871001af40e1f81bbe3c1f6d 0x1071a03f5f5b107ca4d2c29eb0e99480a2d3e5948641060bc19e90be8c196b44192d065b02ff6854d93b043b250ee8830bed42e6c7ef07b9f2bb61681003aec0bdbc3842f029ec0bdec2a740e8f82fa9060d039760e2e429f200a6420056dd90a442c10bc07eb000a8f42ea7283ae90e4802f6c0a7b82f82a730a7a42b7d0a9c43a3b985431905ed418300e5c819640a7b82a685b4842910b042e41fa90020a8e82ea4063ac3ae67e40618000658019bf063a819230eaac3b790bb943afc001feb0a2e828bb0e398700d9634041ca00e6cc2a6a102834064f819bd0a0d8282a141921c7d865a0438ba0adc428af0a8f18c41938ed863190439e10bac800b9f829e40bd8c31d50a010adcdeb0007ee43a3300d96560430b9ef2f6596810bcfc1fb90adc1ea40064dba59486417fa066d02dd50a01063dc1fb60a4f038b14fe00cb6560428730ea882b670a0bb2ffa5a810a1cf2ffb56817fe0be9ffa4c424157fd54e93b057c2df550a81001a2a4610b18419a9066b0006cfdfd54e800e8b42bea0e98828770a2a828ab0e59c18350badfa61d52410a6f43a2a07cc028ac0e8fc3af00e8f418350a9c41a27182eaa00a9652042a220b9b03aad0eab838e5060a02b23)))) (cond (Nat.blt j 76) (cond (Nat.blt j 73) (cond (Nat.blt j 72) 0x1071f4393e76ed92a041e27073ec197f07cb44c08c41ce3072dc2d2100ca870042bb50ecec1ea30b49c3b68ca8ed3b0489003f6061c440c2cfe061cc2f2d0eb9dd8020e1b439e60a9c83bb25750738000e3c02c2e077881cbf0bdf8007f9c2d230a5901dae4fa003b3612d0e3b03bb312c32d0ecfc38680eda8187007c842cfb74c862a04cacca80064881cba0a5b02c200bde829a20aeb81ce5076f839f507cec02a1d001322a84d32b0419760ecf32fb6a2810bfb81f6a0bc943b380ece83abf3720e19438630e2c038e90e39c00e8a028f00eb8038fb0eaf82072d8297e0b3e82f240edc02efe001f29064e028b40cb74080440a4ec3b2c074c02cf872006e921d2442c10a7c43b370abf82fab0ebd43b350a2b81cbe652a91b042ff3002cf00bbe439ff0bbfc07396bb0ee0b3bc1fba0b3d83b28076843ab80e9883b3e0640b08828b30e6b02c230ebdc1cf50b0f828620ebc82f600e8cc39ba064b42ce207e88192e0b3dc4071e01b7556406b91ba41879070b02bf106bc430a7bc28641360a2e0207b902866072c028ea0a7b83a656fc0bb883b774200e3ac29a20baac1933002da807bd03ba60eca43ba4066b89f419311ff01c9dbd800600e4a01cb8 0x10b2ec0072801abf742a91b041cc02ea44c1067c43b2a066dc39340e8a438b00029f0073a41be6071f5d2a58a8106ee439f206b741f740bf8028fa062c880640eef41f7d0b4fc1c09062d03b28077d0a1003b6a5410eca03ba5083aa20a8f428fa0e7a83ba30e680b0e4e02cb5070f439e9003b7f0ee843a770e2b03a7c0e4c03ba9067b438b1079d839e80ee8903c38ee0e5e000c1cb60a1802fb50eea028b60bf8c3a7e079e438ab10392f0eea43b7ffdb6539043ba2003b7f0e5f020edf838a90e4b419ea0e2b8c0e79439753438eb002a380e4cc39e5146015062e0e0eed81f760b4e01a6192a4ac1062b03b20077b03b61920107990b0edec3978102a350e4c039e2fed9519058ca546c1003b750edde99364ac10e1fc39230e3b038a7feda9190439bc732a91b054caa46c1f953219043a2787da53a0438e0001ca60e8e428300be941fe50ede028a60becc3a6e079a43b7b0e4983b790edbc28e80edcc007fd829730ed901d68a85d93b042d2f73706eec1bec0a8a43b6f0be8c1ff70ecb699764ec10a28c38e30bec038fa0af855288428174cba2a06152442c1ba2d91b041feb0038bc07abca0a5b81ca00c02c1ea50b6f438bb18296d071fc01d8c901) (cond (Nat.blt j 74) 0x10a3803abc64a932a041b2447307ea40281942706e02cf8063e03ab1001c781028720828b7071c96f81db50afc51c41ca10eb80306c883ab9001d66075881fe70f0d019a4070d80079903a7b0efc01cf70668c2e3043700036d9541b64d53b041c7c073d0e982e2d00d9327050cc197f07f881d3d071df67e54a810a2c00066881d3a063e418e300d9320043a743a2001fac079c828b30be9d56a00a4d8a1c3bbc083bb90eee83bbb6290eefc39b60e9c03aa60b3b4f0b998197c0ef9400eae828360c3bb40eeac397000ba653041841cba070c01c6c002fa20e6cd9a429340e7803a3c069983b6dca010e5b43a6172b951a05e001db5076d830ead43a3c07f94292d07acc3baf0eee02ff86660eb9428eb0698fe594c64163e0038f50eec83bb3076d43bb60eedc28e90a4ac1e360bfd81e2e183be1067fc3be0003b6592010e1a43b3700ed9840438670e87328043bb2583a7a0eea42ce12038f10eeb43baf0eecc1e32065c030eec02927076c41e2a0a3943bbd0bfc83bbc542a91b0419fa00307180196d0a0a43bba0eecc38bd532a90b043a630e68db0e3e400708990aa46c10b2f42fff0e9854ca442c1003aa807ee0393e0a0903ba90718c1c3b0e8fc1bff (cond (Nat.blt j 75) 0x402a10801075cdc843a7007ca870a3b42fb71aded86539040008742204021d09816b20aeb839fd06ac03ba70f0883b200eea419e70eea82c734a66d60eae8fa03c230ebac2832006531307fb654e41463075bc1f24651930b051903a6942a510a06e974c6c1003bf60efb440eff41ca90efdc3ab27ae0efd42eea0b4bd3b990e546c10eacd88c19230ea8c29220e9950aa4c681003ae20a0a43ae30efdc3bf80efc92064ac19be0a4803ae44c3ae8064841cacdb643190400670e2bc3c6b0ea8c38ae0690b4f82967083bf80eb8028270eb843bf70f0881fb90effc1d620a9b41ff10b6cc1eec0efc01929400074b02d6c082db20efac287e377072c41de6002fb90c3bf30efd43c2007edc24a10779428ed0ed843afe007981a819260b4983abf003a7a0e6a41cf5074e81c6a0efb02d26001ceb0ba742921b050c81920066d839650b301fdc2c41fea0b6b02fb558243106a0648806b4103aef083be90ef8039a55c1fff074d81cf00efc03be80b4881c6607288e0039e90e2959fc3a720e2981a7c0abf819b3079b9caa4c6810032e9860107da43be90efa83beb00a9612058e03bed0e7943a7f00962110440efa83ab2074ec3ab30ef8950a4c6c1063e819ad 0x10e8943c690b8ac3c640f392e1ba56c1d86e95b0438390bff8000fed950480e0bc3c650f0f03b360a58c2d7d081ce20f30e8843c690f1ac3843b20013d830f19403654c010f1882d7c0e5e81bd9c43af10eacc3b68283c740e6c83b6403fa54c641074882ff29ba56c10e7f028e81be0f1994cb646c1073e03c700a60f1b800b88002a1c0810f0e02bf4078f019710f2e002a14c010b5d0197e0e8e6ea364ac1142b7b078c42b3d073f03c028e9073c81d6300a64220429210eaabb63e56c1bad854a040073bc02a190810f0e8a0e40a39039f22c3ac2d028be3d90b646c1103aa506ce03b6ded6f95b04fc72bb59281001cbb42a651a048865d91b0480bd0e9a7fb614641bad853a0400758c1caa381cb70e9f407f00e7a03a650ae9cca99468117498651090428b232a510a06e97646c1004adc6f25c1daa0a8f03abd2920b7a43bba0b7c03c220f2882b740a1ec2c770ae8c387076d102ab9072e81e29077f43ae37bf0ad9c29aa0bbed3fc3ae5078802ff90819f2507fc3a77072c400a3cc2fbdc7d964a04412b1fd67b0a4c800f0ac3af1077a01d75075d82aa07771019ef0a4c428f1075e41d7f0c74208041cbb0bfd71f6192810bee44019e01d7506073d))) (cond (Nat.blt j 79) (cond (Nat.blt j 77) 0x43bb900a65330439750b49c2a8032995010ebe46ec2970072d85e93b0400b9a438720c40e1e03c340f0c800f2842b7d0f4842c220a5b01df80e3bc7e029e20ebd8397100386f0f2941fa00a2ec3cb30f2a83cab0f2b83cb60a88c3cb40038740b9ac3af00e1b83bbc07dfc3af407aac4ec2c360ea95cec3ba806ce1fa829e073473342a530a04393a0eaf038fa7350a4ac8ec0073d4014c8541076f480e1c42e680e4d83aed0ebd83aaf0f2f83c260eee45d039a70ebc43c2c00a9412041ef70f0b40250844107dbc19e1144bc9c82b600e8edbec4a43af10bdcc4b7fb6542410a6a02c3053a12d0ebbc0298c80172f0eadae8f546c1001e3b0620e9f03b280f284006ee1d9429fb0cb73280540fedc680429650f3943b6d0a8d43c250e8e41a3f0eeb428fa0a7eadf6592810f0881be60ecc829fa0b6bc3afc0a8f8b074c0031909010f1ec7d0383a00ca623043b221710eb943bad1fa6190e41079ab21b652c1068fc0254c4c10a7d819a06a20b3bc691dcf593a4ec1c7d642a0400aebc2e190a010f1a41a7b0b8c0293d276001d25073a81b02da6103b2ab7d953a042e2e4220f19c29760f39c1d7eed8651904383d0e0880074afa54c86410e70e3903983c6d (cond (Nat.blt j 78) 0x42c6a0ede81daf076c02bbd0ee804e76ea50a410aa9c3cb82470a7dcba50283ce7182ea20baa41eb307a9c283d081f230bcf03cad07aa8006efce06b843cf6067e81ae2069982be2c76d93b042a39d86f93b041ae6ecfd87a0400f3e03bf406da42e2107bf8196b0e6b4006ed01bb506ed8383f0f1c03cf10a5fc1bba07bf5c9c38210e6b021a1074ac2e7c07ae800f2d81f6d0f4cc2c630b1c028b90b9ec1fb4665002bf60c293300d9545043b745fc0b9e43c6d0f2c81ead0afdc00ed9548065508424106eb8307bdc3c60074a039a60e5e0da01a7e26607d8c3a2e06a843bba0efdc1a260f1a839fc0aee002990c410efac0069941bb20f1d83a700a8fc1ab60b69c0060fc1ef40f0f5bf839a30e5d58b8d941f600e8ac3bf400fec74043ca00fe751804007480688282806ea01ba90a4ac1baa0e0cc29b10a0a41fed079a03c640f39429730a6cc32e9c2010f0f43af80f3dc1bad0b4882b225f30e2f42ab50a2b04c078dbf019600eaac1deb0e40f2a829c28a40c3b658a01566067845adddc2f00283cb20eeec3b7a32c0a4982a72142e740aad43ca60ae882939183c3e0f4982c27065a180758c2bad0afa81dfd0e3d0282807899fc429e70b8841e207fe 0x1d85f93b042c26003d2c0ec8c18ed07bfc2b038fb0a7d838e0128d86e53b040821950b043be50b1bc3c750f1d0007cf1dd42d769875309041f260e3ac2ee60f3fc1ef807b8c3d2b0b1a83d270edd01efa076b82c640b1880401be50edfc3d2a15fbad432a06eb54ca8100d9437042db906f001f62075cddb038660f3b08d19f00215080100853200470bafc3d3c0a7dc29f80e7bc38e4183c600f0d83c34321940b05486502c10f1aaa764ca8100a9520043c670f2fc2cbd0a8d400f0cc3bf50bce839bb0f1983cbe0b2f02a34002b210f3c82cae0baf402a0c9010f2f83dc3cbc0ed98387a0a8c81da00e7a01b42f2b07af802a195810f4b02a7b0f4fc3c380aa89b903ca40040f3bc3062881f3732d0f384c3e800865260419a30aee039e50e4f038770018ff1000bacc1b7f0f4c01f345cca8ad1952506c100297c07d8c30e1cea36596810f2d01aa1068b81f310f2ec00a890bd83c63fed9549043cf30f1803bfc0b1d03c2007afc2c750a9ac7006432405190019084810054212043218860107cae1a50ca81582aae002ab03670ace02aad7e10e6e01f290ecba28043c340afac2be10afa87002bfe0ed9638044e439a113a0ed9838043b65ce010a2e83bf5)) (cond (Nat.blt j 80) 0x486a4c2810bdfc3cac003c6cba9d43b041f66654930b043ce20630ec983d210f3903c700f6a05882f7c0f2a59e839e80f3fdca803b651416bf002b630f4d02eff0b2981f2107c802abf0aed43c7c0ab99ca1b803ce8002f6d0aac83a2a0e3f400afe438bb0b5a2a765968107ab43cfc728069fc39f207d803c65002be00b7c43a330650b8a82abb0a7882efe0f4c02e7b0b9981efd0a9a81fa90f3803cfa0f0ec30b1bc38b90eb9658042bef0f3e81ae70bfb02af10ebd42b28069d03d21003a250aaf81f760a9d818e1070c41c33073f03d6a06d802aad071842dbe0e2e82df5dc92109042c22863c92b042e240b8bc00a49c1fed082dec0f0ec3a2e0b8943c68070b81f7307cc438770f3f42be20e1ec2eeb07cc838f70bbc81f2f0f5e818fd0f59c39790bd9438b40e888006c341c29070ac38b407ba43ce50f5983cbf0ede83d79070bc2da40efe99d4393f07dc82b380acdc292e77c0e1d83cfc0e8842cb82c2ba10c292f0bbc5aec282a07cd82076801f2f002a87943b7d002ef60f4a02ce407bd580b2a02c6f0acf01ea90ed983976060983d310b2a82a690f0cc1f200b0e07143d3407c841e7e0a7cc2aab0b3c439f10f1ef2ff61a810f1eeeb614a81 (cond (Nat.blt j 81) 0x1000009f0400002bc10098763040261d9410cba988043b72ea0100dcba0040261d4c10098755076ea5da4100dba9304036ea54100dca97076e61da41dc9876904dd428fd0a5a01c29077802f9c26f2c1c650719c38f007c943d210f6882a300f3ec3db5071ac2de00f0d8397b07eb82b740a5a838b20f4e03a3d0c3c7607db02bfd0e2d82f2607db42a710e4c83c200bcb42f320f08429f90f09c0254c9c10ecd800f1f43c640650aeec2c71182b7e0b9e036f5070f03c39083c7807dcc1f740e8f83d680eee000e6ac6a03bb70f5b03d680a5f800bca42f2e0bcc03d620b6d02bb20b2d01f2f079e818600e09830f5b81d3a07cac3939083cf516e07dc42cae0bea02cb00f2d400a8cc38fd165168014c43bec0ecfc1f3e0efe039370a8c838fc1647800e88820bc983d3f22b4eb0f5843dbe01bbc1c360f0cc20f1c82a3d0a8f840e4a8007db03ce90ecb42d2200d0ece03c750f0f02e2a2c2aeb0a9e02aec36a0f2ddad83d680f2d4a0f5e03cf10f6ac1c610f0b01fa47ae0e2a03d2e0e8cdaf890bc8c2dfb0e4b030e7fc39fe0f09020f1c01f6b0f3a03b2c0b48400f0e82a3b0b4801ff1002b740a9b02e6e0b9e830f0e45e43ce80f1d03dac1660f3b41f69 0x40000000f04000007c1000002f0400000fc1000004f04000017c1000006f0400001fc1)))))))

theorem ok : empty (outer blk 82 700 83 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 82 700 83 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_case4Proof
