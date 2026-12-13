import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  h 12 13 14 = true →
  h 3 7 13 = true ∧ h 2 3 4 = true →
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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  h 12 13 14 = true →
  ¬ (h 3 7 13 = true ∧ h 2 3 4 = true) →
  h 3 7 13 = true →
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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 4 7 8 = true →
  ¬ (h 12 13 14 = true ∧ h 8 10 13 = true) →
  h 12 13 14 = true →
  ¬ (h 3 7 13 = true ∧ h 2 3 4 = true) →
  ¬ (h 3 7 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 3 7 13 = true ∧ g 2 3 4 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 3 7 13 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,true)],[(893,true)],[(564,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4012e096432804012c0c5432804012a0b543280401280a5432804012609543280400ed09873180401300ba921804007d09862180400a609842180400a90e509874080400e3098730804007509863080400bf09872080400f405432080400bb09871080400fc00fedc40400fa00fedc20400f800edcb40400f600edcb20400f400edca40400f400eba940400f200dba940400f000dba920400ee00dba900400ec00cba940400ea00cba920400e800cba900400e300eda850400e100eda830400bf00dca870400bd00dba870400bb00dba820400b900da9810400b700da8750400b500da8730401803a1d80100400b8764040000000f041b00261d901002bc02ea5481001a00261d50100a00c87400402002a1d0010060620098744040101800261d08100000023c100875450400a1007654104007b00da833040380371ccc100c00dc73104028036dccc100800da733040180361ccc100400d763504000000bf04035d0d41001b801950dc1001b001950d41001a801950cc100000007c1009872404006500654270400630065423040480310c90101000b4324040380290c80100c0094324040280190c9010080064320040180150c901004005432204000000cf040150c80100800732150401801cc84c10040073211040000007f04010c84410000002bc1000009f040000005f04000013c1 (cond (Nat.blt j 2) 0x1009b83b72a601009b83faea601009b03f6ea601009a83b6ea601009a03f2ea601009983b2ea60100990372ea601009803fb71a01008f83b721a01008f03b71da01006b02ea1da01008e03fb71601008d83b72d601008d03b729601008c83b725601008c83aea5601008c036ea5601008b832ea5601008a83b721601008a03b71d601008983b719601008982ea59601005d06fc261d9601008803fb71201007f83b72d201007f03b729201007e83b725201007e83aea5201007e036ea5201007d832ea5201007c83b721201007c03b71d201005b07c02ea5d201005b43b61d201005ac36e1d201005a432e1d2010059c32a1d201005942ea1d2010058c5fc3261d201005845f42e61d201002125004f85e82a61d20100613100607800d7545040104d8025d5141002136002138004985c4261d9201006c83b715201006c82ea55201005883fb5ce0100213d003f45a0261d8e01006ac3aea4a01006a436ea4a010069c32ea4a01003d4580261d8a010068c2ea54a01003c026194a01005fc2ea50a01003f04e0261d0a01003a826190a01005e42ea4ca01004a43b5cca01004c0261cca01003882618ca010058c32d0ca01005843290ca01004fc2e90ca01004f43250ca01004ec2e50ca01004e43842610ca010020f6004d838c21d0ca01004d03190ca01004c82d90ca01004c02990ca01 0x100cf48661c281008e90c61c2c100de4c861c2c1007e1885cc2c1007f9085cc2c100de45d5951c42c100785909c42c1007a18c9c42c100db4c85c42c100dc551884281006b7fb6e624100da7fb6a1e4100daffa19524100da4597f9d9524100d8fb6a18e4100587edd94e41007f3fb610e4100d844f7dd950e4100cfc4ef9d950e4100cf44e71d950e4100cec4dedd950e4100cd7b6a1ca4100cdc4cf9d950a4100cd44c6dd950a4100cbffb6a064100cb7f6a1c64100cafb6a1c641005dfdd90c64100cac49dd950c64100c976a1c8641006abf9d08641005bfdd908641005b79d908641005af1d908641005a6dd90864100bf43e5d950864100bd7ae0c864100bcf6e0c864100bc7f9cc864100bbff1cc864100bb7edcc864100bafadcc864100ba7e1cc864100b9fa1cc864100b96e1cc864100b8ff58c864100b87718c864100aff698c864100af44dbdd8c864100aec4d39d8c864100ae42edd94c864100ae7fb6a024100adff6a1c24100ad7b6a1c241006b7fadd024100ad42c5d950c24100acc2bdd9508241004931d8c824100aaf6a1c4241002a5d94c42410029dd9484241004b39d084241003c5d9084241009ffdcc84241009f79cc84241009ef1cc84241009e6dcc84241009de1cc84241009d43b9d8c84241009d83fb72e01009d03fb72a01009c83fb72601009c03b72e601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1011a6e1b5cec10119d2caa1b5cec1011972975cec10118ee975cec1011872575cec1010fee575cec1010f6a575cec1010ef2175cec1010e6e175cec1010dd28aa175cec1010d69975cec1010ce1975cec1010c72d35cec1010bf2935cec1010b6e935cec1010af2535cec1010a6e535cec10109ea535cec101094cb72135cec10108ccaee135cec10052ba00a76450400cadc029d51410023e300ff0c9119ea135cec100feb1935cec100fe2d935cec100fda9935cec100fd21935cec100fcb1535cec100fc2d535cec100fba9535cec100fb21535cec100fa90e59535cec1010cea36dce8100bbae131cec1010cd9531cec1010c5952dcec1010bd952a0ec1010b59529cec100f959261ce8100f8d5261ce810109d9521cec100edadb5cca810108d9529cac100fca5690ca8100fc19690ca8100edd5261ca8100fed9521cac100fe47d5951ccac100fcea1f6c6c100fc6a0b5c6c100fb5ccae06c100aaa10edc6c100fa60cadc6c100f9d8cadc6c1007ee5cea06c100f8dccaa06c100f858caa06c100efccaa1c68100df58e61c68100ded4e61c68100de54a61c68100ddd0a61c68100dd4ed4ca61c68100ecdcca1c6c100ec58ca1c6c100ebdcca086c1006bd949cc6c1007ed909cc6c1009a210edc2c100e9cc86dc2c1006ee5cea02c1006e65c6a02c100e84c86a02c100cfd4a61c281 0x1bac876a04053ab9c876a0405380efa9c876a04042fedf875a040429baed75a04042bdbe875a040429c9e875a040423cbad75b040421cb9d75b040423cbd875a040421cad875a0403ffc9d875a0403fdb9d875a0403fbb9c875a04046cc9ed74a04046ac6ed74a040468b6ed74a040529dbe874a040464cbad74b040462cb9d74b040460cb6d74b04043eca6d74b04043cba6d74b04043ac96d74b040438b96d74b0404360a1a96d74b040434cb5d74b040432ca5d74b040430ba5d74b04042ec95d74b04042cb95d74b04042aa95d74b04042856db65d74b04042656ba65d74b040424569865d74b0404e5cbd874a0404e3c9d874a0404e1c5d874a0404bfb5d874a04053f865c74b0400f3b6ca84a0400f1b5ca84a0400ef95ca84a0404b5b5c874a040535a65b74b040533865b74b0400e796ba84a0400e595ba84a0400e352d65ba84a0400e095ba74a0404a7a6b874a0404a595b874a0404a352565b874a04052365ba64a04047f1e5aa1d281011f656a1d281011ed3f596a1d2810022f5011e12d13e99661d281013d36a3dcec100ebfa13dcec1013c36a39cec100eaf6139cec10128657b5ce81011ff2eb5cec1011f72a35cec1011eeea35cec1011e721f5cec1011dd38aa1f5cec1011d729b5cec1011cee9b5cec1011c725b5cec1011bee5b5cec1011b6a5b5cec1011af21b5cec1) (cond (Nat.blt j 6) 0x4aa2e761968124f9cc469461570d86e73b0404791230ba5328059b16b9add5ad7ebb61c86415c90fcb948043f2e560126616d6a35a92b745e54a873a042e950a01b9da54a04efb6979cec10942108050d801bd56246f1310fb0b556e4c2e590a0125796a873a0652a1ce81502e58ca013f3081ec0b5da94a072f6a56810fcb548040193a0e80fd82ea1960140acd90a1c6c10542108050a4cb46e02ea0ca0100d8c1cd4d8fa4063b3ea27e4305aa0fecb58043fb2e60112e0ea0a456e0b95328043ee5920136627e27c4b2f6196814f1ed864390656a1ce811f6dcba879043fb6a6010ba8648041a0067cedfba9a04067acbdba9a0404b7cb9fe8b040673edafb8b0404b1ec9fb8b0404b1b9fed8a0404afcb9ed8b04066cbaedc8a04066a4abb9edc8a040667da8fe7b040665da8fc7b040663da8fb7b040661da8eb7b04063fda8e87b040167da9f76b04063bda8f76b0405acdaf876a0405aabaf876a04013fda9e76b040633da8e76b040632baedc6a0404a5caed76a0404a3c9ed76a0404a1b9ed76a04057cdbe876a04057adae876a040578bae876a040576d9e876a040477cbad76b040475cb9d76b040473127ca9d76b040471ca8d76b04046fba8d76b0405f7a8db76a040568cbd876a040566cad876a040564bad876a040562c9d876a040560b9d876a04053e0f5a9d876a04053c 0x4fac00e06a25f307907a0fedb48053bd3cdbf10a4cbcca4d84cfd2a42ed6d584b546b55cb4bb820660e367b0e70e8009b5cb0bbc2f82e802a1948112d67f00b965404adc6c180a2b9da65a04a980254c881009532404032e51810cb9408041a80258c9810cb42180402550081095210804258842013e2ed86219041d652a18a815620fda948045e42e36bf9da8107752a871a050fc1f6d3694a81002e50820107b00b954605c06f00188bc8be0fc9099f0601e40614b80b954280540095422072e7596c106b4d40cb94280542b5436301ad562654a863a06e7550a810063101041bc32e48601ed86109072eb596c192a861a055f805675af5f24d41b85566644b00a6cbfedaa0581a963757c52d4f55e72ae1b56b66e95ef0cb954805190fe0f90b90bf0b996094310805f0cba548049e51d09be4a94c6812ca0680c921080508b27550a810cb542804032d9501cbfed5a072ff9da81d54e73b07f9cc4241011f11d168d500dcbfed8a04ae832e15201014d43fb6da011a50fedb98043fb6d6014774a70fcb658043a85a83d96b99e9a84b910c02614ca01268066341bc3fb696010feda68046843ee99601143fb61601079bafed8a04c0ba8548045dcab56cc01ec22b6725b46bd20326f2712559c4a8390189423b46c5342be2ea5e470dc8cabb61c4241015bd1f0499aa95ec4f881745b02be))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x432e9960153006153c3f6476dcba8190432d4ca010cb4208055bd3fd08ed769ce8147a1e4eda71090658a9c6c1b4d962a0400f50f70f60f872637556e5726366be6710e372007f7b46e46b26ae06827427626e2a606906700ed87104191a4b752d429093bcbc8c281e459906f900bad2d84f1d17a16c06f2686a837e1002ea190113669337fcbfda6a04016200ba873056cb2e3f9ec1161b2e128100cb866044c8d012b90814903b49b04d1590313d6f05ae1e56a192813fd13060700b844c95884b44b860cb52080594a1c2c14340b965280432e54a011b400af039039839439ed7650a81b5d642a045788dd9dcdb75939cec10cb6428072ffb5a81014dc8a72ffb6681665d94e73b04026c6e66375e62ac12c67062957e648906a32ebfa2c10ba642806d769928163c00fe875054892c99da4e73b042e98ca014320e23e842a871a042d484201b5da42a0405f52a96ddc14b19b08b03294ca0152d66d22f0c9532805ae82c99a09819e19f801cc8041ed87209054988982bc8b9da98a5ddc3d0015084810543108054893e82e5486010cb521804039d8d412a60e1b5d632a045803a0e0b94218047c432e596011fa63a0964218043a0927964a873a043d003699401b9da64a055903fb59601da6e73b045b3b58c42410ba63180404b50ee3ef53f95a832a04094a872a0652a0ca814b1 0x157e2b03263282a82626ff7300dba658057dbae87b0528252e9ce81303fae52010db5428041dc03b6e5c15684f423e0c421080658aa06c1c4d962a0406bb36636067a5e85ec62625bad1a1fb09b8a98aa8bf8a3c59432550a017252cc3614af631dcba809041cb2eb61ec13552e9ce8139cc6a02c101ad4d817897998817b9de81a403b6e9c13001d8c8416e34607e40653732662602642f633467233c3380c96328045a832d8ca010690c542180431508201062edba8190432590a01963a81b0429f6db9cec14a0224426310a042a04e406ea1a65e275db8ef56d81823688526edba87904c84680685b7eb4276f92ff4861068c2d9086015aa10039d0d41007a1ffd48819d3894911db6e74b045d1ba4ffc013b16c2a42266e81733fe016ed65af0c88f6eb9dac15f84e83286f200cb0c95ba5ee159cca56e5445d9403b6e1415ac5ae5b05ea00ba65405616433637019394ff4fec5a19c45a4329502011a25264aa17e0a30bf26cc9d865a04813d12c0fdb948050f05a652e8ca81019c4bf9b88a0ab0757ea6ea6e495ba64a043f6e5601082913e95e85c802fb1e3db9e76b07176a528100b964404595abc05ab00dba650442f4016a5cd7b6e1ce415282f01e80fdb6580402f857a57c0ac12412312135df8cb48907f0ac8888ab08e07f98b0bd8bc85d032994e010cb9648043d432d50201) (cond (Nat.blt j 10) 0x14b3643871b042af276e9a81eba64390403ae98c100a64220436e90a0100eda6706e939cec112492a431a05e1b700ee9ddddd4cd6e9b9d2c10c96528041a594a9c6c100ed893ea73a6610760660775775a12277b300fdcb6058d98e0922f28e888848889903fad96014a75b700edb6705de0df83293b994a1c6c10f60f52a900ec59c317650a81c5d642a043e83dc4cddb0de0063906e781bdf858bd8c58cd9b4e9ddac1a1d134516acc180372e8412fe2e82a200fdba505ce07ac3f07a968de8ddc5dace9cd8d47221705af1360ff1205311e11214e7c5da42a0431484201010dc18753a2766060d5bedab19d032e9d2011ee3a300eba7505db01896c15d95887951c131a01e60ea54280535f31a9ba5e73b0403b695c117f1a61a01a100e89680df1d804a47a1d7b66246286225f65fa5f852a0667210f30da642804aa6193dcec127600eda65046d5bc99ac3a24aa1c68137ac9d642a043f2486017626327e1968146f00dd1ce0a12155899b2dc5fc63a107a8180255086015f95f1c5da64a04dd048d9903b49b801d206198dc5cd418245b362360865ead7e57f59bc183d53d53b46b4690feb76805af96807c11803c4254c820112f2b9c9db65a041b86c36ff9da811785772c6d84cc6b0491be99dd3e4abc6a46b84e46d713694a8100dc4c36f6a55fd4803fb6c015f25f66306687f65ee 0x10ea0fb0ad46e67b7be3861bf064210804019084813b36af5b30c96218050f65aa0ca810096e00f50e50f60a8061d17d8182aeda7209051a1ee19d57fc186968a95ad5addae5cac18e92a01212ae16e7356fd1ca8c3ac9d94ad4cc18ed063cc58032a1960194a863a051815d478e5298ca81630ba6e73b07136e0e816325807b206185a948c96a59f50d06f123b51277f3521010b52f0280186c6b80ed0bd0ee5f8060984f9185ec59b818606b03266ae6b26e462a063d82594ca01459fda8da859f569d68d0861c2c17a943343100a83240402a108010ba84280727610a811b40f42a10ab06a501b1ec494b8643870b061939cec100ca646048690c281cafe86a0432e88601425bae842a040006543104195f8c325486013a400ff12ada9c2f02b02f41bd79d4e50c1e80ac5894183100eba87049b19f8bd1a80199b9900e813506090f5fe2aadb8fe7b0403f6a5010fd965804b21ed4dce5b6e12810fc965807ae10864100fca940432a10a01ca8fe7b04076f4e00b9864b73b07276e1a81017ad7948f01ec4b5ecc2a52dc1e8047c6780ad07d0600ae5b852a6032ea12010b96b773e5e942023d67118923a12b7b10a75bbc9dba5a0403ae94c1eba543904198029508811ea2c794d1e438077c0b66818266720a70770a85b27e00f866c67e7a277e38fc6dba4a0419484201076293800762)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x14b9060a576a80fc2640fb57e1f801e95c9c3e01912e0182806b33959a9d2a99bc187d5c19cbd418b772977b57757556f1b015a844ecb9819630735e72bc07417d22e0c954080713698a8162ba62b71b0407bc06706066b061e4cd530d6ac192e6bb2ad00b8535052cd5c19b9e81fbc182345a898c0189b80bc018b20dc91e13a2b70b5189b81b880fa278243f0a2a127a27c27b01ee9d9ddfdfb9e4b206088194ccd06a14a462f6a70616bf6692ef062c403fb6d0172222e2bf67a0659826150a012a920ba86ec186113766b854b73b05a0b1c9db85a04aca952dcec1db8e76b0419c3ce96e18e812700f4531870b049e09c49cc9c80060a91d55612a5fe5c32a1d9e11eddd8898add9c8193e73e2232347e51646b86b6660062a1be1be819387f37fbd86e74b053060e4fec7b83254820100c9524056ac9b830e10bb3ed0b1060bd0dc2c032994a011ef4a730e0018257ee7e06f30e44a47f45d032500feb75059c84f98e81868feb7109059ddabcafdcb488df985e870ac5e7060a5498c42810c531080769b9d2c1a63b71b0717698e8100192b7ee1e6526431a058c61c2c1a64b73b064a98c6810ca6428051e4053553313b0fd00800fedb604aef6ffb6a81061a004727e26b56bf6e367f4645b92ae1eb7b408043d4018f2096521805ed0295ee94bcedc8550c2817f85804396bf6e50fa 0x491fe43842017b42c1a726300db540045f436d5020195ba73a043fb552016e200db9500403b655013b609d819b05e85ec5f005b333b060a403d2f82a01959f06d46e050a27f4305ec19adfe8731907fa1c42412fd6600ba54080400a407e2dfc081324b6061e819696f8177066a419ab4ba07d063c0185d89ed0021c8541185119dd6b4be86c018231b333595a872a04bd4be88d5ae3276996811b327e2be6bd2791712fb27f1680074b2061d85cc19a50c8fc1e5ce9de01822065f8187e061e12d11c0584182f7a41ee5f442a3ae22b06195af08b098c8b5ce0ca04c08b84bc07f4192c4187517206690021cc54123d07e0787eadbafe8b044ac19626f12e307669dd402194dc15a86645f8061d018f8dbae86b048a04f08f89e1adc056207332407a0745c18ae00fecb605ccd3981879060d819a26a367d3670750646b52418eb17f53a00fdb83042a91f8bf4bf803fae1c10785a3fe84219057b01874061c36d7a12c147900db650048d83f44917a03f036e54a010db6528045ec006a06d6eb6752fb72f7731c1971065bc186f2f94311e92242f85e311795864a9826c7b00060ed2a41a41b1cb86061b90c19d035e460a95dc8be87a002190dc17f806f33d6eb6e972b0f14230e7061951b439982264be0630650019c1a84065b0bd81b99c818a033c69d981866c5dba4a0690adc6c176e) (cond (Nat.blt j 14) 0x5ff819e000c8733051cdfad19528c7a4e9253298a81282e5502012380ed540806e571cec1079a54b82b05f907e89a6e9b5cac10edba5807fb6e064155985536dce8100199ae5b87fb5c4241a62d71b0400635353f246000eda9405e0ed965804183e0dc9548043b25520100c954404aa82b87ad0dfb3f6a6816b06b877672c783250820153fb60424100db8130658b606c1a62d81b058c6d3258a8195db73a043fb2d201edbf87b072fb6a6817b42a942a42e94ba62a043b6e52010104354ff060d5afdef419b073d6e9edaf87b058c803729c4154da73a055329ce810ed54280418626fac5da73a04cf82d08420194c532a06d314ca817f67f243c43827322795da73a048a03b6552013743b61a8fedba8904036e9cc10edb548046c807ea7780ba0770b30614f01ad29ef06913b85065e1dc1c89c818d10d818203e20711ae67467c6f00087103046a7b6e04241070a62b81b0407467b84ea062d1ab9af9fc0183f4e8062b0197b72a1a94ec0af064882d9dd018e05e232d368335269066b8187d2e8432587a3276952810073101076badda812f000eda5504c801f4cb45b5bb9ba0b9cbb4ba006138c18a71a47fd0aa063f42c42addadea4183354e0818e1062bc18a94e54a17b5065bc7fcbfcefc9c08f19bc5c9bb48f89d004e85c68c2c01b5ff06c17e938818a6065d5c91db9f801832 0x128af2d8f5c6c126c27a0ba7328049b400bb5a25aa063808b0bd95f99808f870b8002e96a418bf6f56f322b2f536b63f72bfb87309056815f0523c0b6002e16a906ab068bd2d5d9c18650689c1a568c18bd954c73b05690186e067cc1872412c002e594010b37e52700edb658043b6e560167b4af32a15bbc2d5086013f45680619929860cb62180552e5ce817206f20018f65a10b076926426526b26a7bf6a30689dac42e5cca01cb9d87b041861b5c964a042d50820126923df87310904369cca0107c002a41a204a6062b9ce01836068a5ed9fe1e992b83576061903b6a56010a576107a6ab07b07c0a607d07e238062fdddc29c1fc280aa8288aa018734b90189c29de912b1ea018a6062a1ae9fd819fe736060d019f6612a8182247c4a4062915d81a277b40780eda748041943b699601067e828418d2e818741002594c413eb22132e332b9ca65a04e3357fc0693d2d01b19f153b7772079373748cc1c08c818242a147a0028819f94b7061c5e852b5e8c18a1008732305dd018a277e730060b819f049291ff11d83b2996014b37b795ca73a0657298e81ecaf87b0403fb25010fe9548055dc876a33809542080432950a0138298010c8001a54b83b05fc1cca042c1225dcb8109049cd9b95fc180d062001d01a34fed721905dd01872067a818706aafed821904036e08c176e4767e0720)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4032e1cc1151a01ae594c873a0652e1ce81064843b2e52012fc214004c0197a062841877061c419a8305fed870907b63dcec177ba5d832a0400ed8658072ebb62c14d1c3b2bf62c1004a02c1fdc197e063f4fd11819881ab9062a50f0186f061d41869edbf73b06976dce810ca521806976cca81fedb70905d88012206a88182f584cd1a54ec187b525061f5b9c19785f16b57ad7b306a9003299501639cad865a072b6dda8142bed8f76b05a9c1a713e46b9063cc18a3cadb65a065294ca81edbf76b04187c06898036e95416a725fa50b8186b06184197200d86330761bdcec1ed6f73b072bb596810feca98058a7b2ff62c10cb8648040064805a4f89a8f2fb6168101dfc187d069c1ff403721c41a5d873a053c4ce4186952100193366d0ed5bc77c061e81a3c069bc1f81a644f0061a1481388194a8419616e0241d59f162663aa07406b06198706806900eda54041a616730e2445f09edc9dd84ba82a17da98f5c6c1061b0aa0186e1cc42410b7063a4293fb6e0241731b80b040064b599c39c1a3e776061d01a360784ea061892f16d9f6ba40e9019418604ba06e0095424048fc9e83298ca01064e459ddc01a677f443aedaf76b04bfb873190418e45aa25ce01ff2e35c6c11436e9d201264a73b81b0698ee06c1589f02c550019240be064c9ccc1e89c92c49d16b418e30bb4b5 0x50e8706ac8037295c16e06ea06c06b7334b446e065cc19211019e8065e4bf10a82e4842014bbb9c542a04187500694d396b0187416117d32d3214a810019b11a306c8c18b00b71b442e434060b81832064c01af273c06598037218410a54e94b20669d2840372e941065b818fc063e8b4fe6e343aff72a8120186f4b40a42108041b30a4c852a043b94c73b04c8c066e17c424539b9ed85a044de14b5c6c10019a71f04aa72abaed85a040066941826064901ae60608819b7065a018f4a94c63b041b274aa061947b6a7150a810eb54280476ff064cfaff71681dc8f76b040065fc295cd819e7065d019760608018fe06b81ca819346a56a30eb8658040372a141064b93b07063aa1531cec1064fc18b51e5a94c73b04183c06bf92840a9c865a06eb219681063951d9a88067b00c86330539771bdcec106393aff72281001e51d4707606b9418721764ac72a066ec1968065a9000eca85044062d418ad5419bcc86e73b06e721968100584196400ca8570418ff0744700eda5480493297b2dc871090419f706c83721c86410e5060b0032e94c106af0186916d3e74a36ff065d5c8419616ef7e73ed4701343f33be94ba52a06d3294a810eda948041924a9d865a04fddb20f004dc1ac1a01ab7061905a0e8d1f9bf019a1467066b4193a064f1f895c163a20eca548042f818253c032ea141) (cond (Nat.blt j 18) 0x15e1ca8db7b04abc06bf1ee28186d06bfc1b637ad16a00dba6704196e06be8fe5506db418fa438a5db83a06976d8e81061e8197806ce9e9019ae00dcb6604036a584100db960072e76dac106ba81962066e81b6976e3bc6ed7ac068c41a3dfdb710904391f8df941a3e6fc2a66e64694fa064b419270609438038838c01e5061d0197206cd1df819a806d9418f2778061c01b67067a9ad03e41a3b43d7aa4f51f6068bd4b10c5306ae818f453a12200dca61072b69968100da656072b6992811fa13f169066c0193a062c0032a5001cbda65a053dc1b704f3064c01926064b01920060901a370da632807b6bdcec177842fb86f73b06d768ca810db86580441261b7fedb87904cf29ae1ce81006dc036e99810bc00dba53046d002e95081006cc39dde019fd4e3068a41b3306381d98183e075181ab4066a01938064b93ac1b641018a24e70649018fa064801a2b76e0c2dc2e4193406af9b9c2d032e196010bb0ba0bf0bc0be0bd00ff02a801b00c1ab1064ac19350e44e007277567f060ec18611380b00b10b20b306c8c2fddadcf42d0036e95c10b5064c00066f06b83892f81c01e01b2e062ec6fd0e4caddc419e70699c1b7077367d066cc183d064ec1afd767065c52b5d84183907a76506a0ae00cba5704032e99c1b54c73b040372d8410b00edb84805e202b190688418fa062b81820 0x5fc81a68352e93815d9fd15b818be066f01b7e52e56322706f802ccbc01a205acfeba87905dc0ed02ac2cc022d068ec1bad064e94b1dcc300ca8540418b7684c819ad06cdc1a1cc9fc41aa2062ec19b906dedf9419ef73e7600be067ad6a42f419a70bf067f4390a8c3801973063ec1bbd560008ac18b6644c419ac067062a83b41b3c06e81fa869dcc5fb81a647f006eac193800dca52051d43d46c8fd01b337640658c18f9061f43ae952014f506598d067d019a2b9ca54a053888567ba8ed7b072ea1c2417281e20c1a7e7380e556d7660ee4a92e8061cdcb87f8786d3298a8100181ca9f9c1a3d06e901931065d418391fc95a863a043a92ba94b5c6c14b300885d72706ae81be3063901ba5062801b3206dd9f805f5cdd7b81a79065c819280982108047e01badb4ca82a06d3298e817f55b71ba001a2b1fd64187c06cb81b727bc1797237e0068d9f881b7d064a93f1d8c18a85695e453c52200da86105cc96a5eb43fc1a74065b419235301f406eb41ba994ba63a05d9c7ac032e500100dcb970426285745601e57357391bd1bb0146fe7bb06de019254e20e895ba63a07b2ff6ac14620fec9480727b6168101b907ccf061c82d41b2406da1ec85bcb0628819a006d89eb019b61ca30d06c80197406bd8ffc196e101b66fedb71905eb402e1c4c10f506af05e4406380031bd9ed418a1)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x47e0c06898cc4d06cf018a63d1f418f0060803b694a0100a5433042dde8c19f00be7bf779cb8ed7b0432e90a0100a6322054a98c6812270cba32804bdee8f5c6c142a310a0407e8267063d819f406ed8ba54c73b0419fb0a276c060acc9b72a1c64106cc002a150010f70688d495dd81879764dca8709056891bc1d018e206dd01bb8060886fc18263bc54a832a055298ca81062b9da48e478b2a3b5ec11fc00db71304183ca6db83a0429819bf76843c062068a419b7683f47e47c40069ac8f41e5d8c182206acc18bc06ef4196a53c7a37f0063a03fc1ac58c19be06da02bdfa9348400dcba70589ddd04f58a55a04fd5ed4891a01a31067845845ac192b570066b419a306ad1dc05902ac59bfb2e1e41166167001a6823a7bb06ee819675397a040f0767607fd069cdffc18e90679c1ba97f3067f418e50678419b30ef0b913d15dc2ea31dac162606ac43aea120153d066cc19a90e00eb7e9a95c73b041926067d95f95ac3982f41be80b80bb3bd008d818e10639419e306e95fbc19f906ed8196307273c7fb7f9069bcc066f43ac2d44e419af0688418b50f806413c066dc2a1f8dfa418f7575cba8719041b20241aad06698193a1c19243600e20bd0eba428041b2b069d019b10beba4c73b07aff59681066b4da819350ab0eb92180715358ec10ab001a3d06a9c19a006ebc193c06b735 0x106fe03941bba7af064a01bfe06d88186c061a01c6b225065b03841c2ded9f76b04a901b018c1837068f46f42e41bfb32245ef99d58d41b20067e42a47edbfdab046b42d81bb40629aa0adc6c154db63a06576d8e8127a4f0065cceb16e01a7394ca82a04006ac0a8818230be064841bb306fdc18611fe2dee01afa066a4192d0a71a5064c41a2f06fc4199d068dd9bdea018650708819af5a17e80688d9c4ea48065c54fca067ec36695e854ba63a046c0006084a802f018ff06ec41bf5060fc7f097b606be019a7064bc1a2d06fbc191b068d59b47064ad8b4182fecaf76b07b3f6968154ca63a043b150a01001aa97fc1019fc66a3a2064a81a2806fa9f581a306680eca848042d9e80183d06fe819a75797e007e0699419f307ab9ca85a0418ec22c01fe49e01927068941be7713068b42a41beb544ac1a37281bfa0b4063dc1ba906fb418371f47ff77e060ec183d5b75394a47aa4819675351b3137067c57902529066f41ae83ac37b302fdfa038019f901fe09dc2cc18f66c18261ac44196626d77d060e87f81926068901be6481a2c060f0cddddd4e140a806fa8bbc806fe54aa0c681183b6e16010bc54db83a045c828cdde18edc6c1831b70b041ae242f01fc89c42b41ba206f981830777060d96c01920067f81be054e124068c14c9e8c18342c196052e130067a96f51bc19f6) (cond (Nat.blt j 22) 0x41ab07e25267fb065d0b06dac1a3c069887bc02dd0d4115eac9c29b6dce811f11419327a9b6cca810ca6218040061c0199f88bc0190196d06fb4806aadef4196f2af2b06317f606d981a3d230644e01bfd06984512a1edc2c10ad1ed7a296db73a041aa54a33f200186d7bf0630612ed151c01bfa00ba867058b41aa77b97f206d881a331e6065a41be9065acaacab01a3922c544d01bab068f41b64060893f4021909c153a3a2064e1635fac18a077e1e906a88192a3ef96db32a04e9802e900edba504b941967069dc075ee5b2e7294f58a01a687f11c306bb1ed06f81c232346e2070f86e41b3d064c01934068b96ac6eae760ca8101edd958b954ec1a3e068d81b3d7fb06fe1fad8c41b3b6247a2068b0182f23200cb95205fc83fb25601478c9ed86a046d06d4192f070bd89005decc1862554c0de18881a7e3e84bf7ae7e3dba87090596a0ca81064b0050183a48af81be1068e41a375ff068bc1b367f452d1fa00a63240548c032a19017256b100ba76405a881b680a64218041c31069dc1a3f06cc1e9d3ae5698ca81068801a2607700ba871041861008642504ee8eb41924621870b072b6e1a8100a621204182e0fc3a695cb84a041a34bad832a041e06946fb2bb61a810077a237700706d880181b6300506d900101b75003071880081c6301de8aa41c29064e01934066d81a36 0x442b5708beebb61a815a100ba646050240339070b89d8037298c100182806aa19c02e58860166d06694021cc141002a8cd01bbb0609818b50a50a80a606095867506a941bac061a81c6707194183a066cc1ca906ea81a7f069ed24c9fc6443f402ea110153c6720ba4218055e0187c7bf06af48a95c74b05eb81aac08197e673060c418257e411f89f801ae866a67606ef0183d2f5146002981bb7060882902881821519c4183606e981a7b38f27b0ecb658041c60072901aa006e9c1865069803b5f8ae72a1a817bf7bd06b9599d9cc1bb9060e8bca5929cec10ec96480400a17fc07d32b3d9b01a7c00a965704a8ca98183a77b66306ee5bcdcac18b106af6d7299281060c431fbfdc870904b1a92407f832706bd01a78060dd9801970065d01be2a4c832a046dc8f73b047e0698818006eac1e01e9fd4c901d95cc8665060a81b7a069bc031d0d41b95c74b055cc1a69066841c21069cc1b7a060919b818c1ab5065ac196f06ef56881abb27b67f0f5060c9dcea760ca81060cc3fae560163906ebc7ced7219281062a2e7b61a81001c01c41a76060241a7e7740609dd103b2e560100ba95005ee1fa199c0070181a7b741824698ed4fecba890449003b2e94106bf41a29feca87905ff419640ca8328041b6c7ea068f4006b06906df0bd41bf8069c187fd636069981b6d060ac1bb4341c22))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10ec64280403780f01019f70eda92804bc02fd0997a002e5490142e1f0003a418f337506ecd0061901860061881c24072c41bbd06cc81b302ee00da954042b01c79071a4037294c12e000ca750040329940106cc81b34063d05073a3fb61c64106f997a0197f065f41bbc6a806fc97abfb698e412ac501a78068d81ab65b55b7736b5c642a041b21003842fc183f36d0e220183a072a41b280a52ba068981a7c060e09fdda018225e36a306c8019a8068d1d80b81fc8196e2aa06f9cafc5065c819e4b4da63a0419af0edb428050ae5c68100183b0bd0be060e8da41a78732a80b04183506c8c2801ca42b32b46a14fe67fb6da73a041a64339001a82070dc1f9adc00bb0b9060dcd9418360696a606ad8400edcb007b2e5524172c2ae67c2af061cccc41a72067899e81cba06ac9cd8ad8192a2b52b20669019b2002d42d8d882d01ae37b93c1b67060c4182d060bc186400ba650041bf0071f41afa2ad4c18e62ae6be062e41ca106ce8408ae81c662332737347f606bd000b6060c4d802c9a841ab106ee0187206400da96504186f73c063999e08c5ca1d801af2617061063a018850605a51e00619c00b20b4060bc2c01b7c33e67f06abc1bb606d8c182b06bddaec1870071e818295b506fb418819a7066ac1bf93fb64a832a04772673e73806bc0186155f06ecc18e606a9003dd8d41 0x13b06f80b40668c1829071b401381333e1062cc4d41f01b41a603a03a1708060d0ce802ea544100cba50041b7472632a06395eb05ed7c06f5bfc19f411e9988427a83ad6f50b1066801826071a80062c18d038c182d071b41963065957e72fb69a810018ae072d41cbb6325f2060ac4901c6b06398196100cba64057d803ba12c13112f07512e066068e4ccc1cab06db4186b09c84c9c4075bc1af5068c41b6706bdc1d296fa1a45eb06cd5e9c012d070fc1caa06ce81b320b8061d80371d0c1580129062a44ac19380723b706da81868063068d8cc018bd060c8c891065e01826071883ae596015eb6ef735064baa57212c106cc161731710728019e4066f8b62695a842a051f0c5fcb5c942a045fda42190690b5c6c1ebfda9a04db13bdfbc0b9eda4a06dbb69281070bd3b018ffebfdc9a040066e10dc2e548201067d50c0063a5f1065d2d7290a81063d800fb3a7061e4189306898d98d9c036e59c1060841bfe062f01c7706c9c18ac06ff01c35064ac600c8730041cf6073d01a7c00dc835041b31ba8dc7b05c99c881a6e5ac0a415797aff69a81064a400f33a10f50f8703e41c306e8341a202fa06fe418b75b206cd0183206ca01c7416b06bf3f72a1e4113e13c46d6e04b06b60eb6428057bd0b08ba6c73b0418a65e006496e7b69a8107e00fecb407aff71a810a5063f803b29901) (cond (Nat.blt j 26) 0x41dbf06ccc1a3f3302287fb328239632b70b0590adc6c194db63a07276d9281072980425070d81bec1771790e039537213d46c06c061e1d06ef0f402c41aa437e071f4193b63676595a642a0425b9494d41871075dd2c81cb3005d419a4063d42f908cc073b933700af13b074c18bc9ac1aa237c46a07006a061d9b06ee8db8032d94013e13e2064a01c78074d4192e0ec9658056ec19e24fd072abee108641842b71b05ddbb6dc424100b7103043fb1960112f241af5842db1b07b63edec1c6ed84a040063a81c2906efc5a8fe05b4836513007495f061ad006ebc02e5d40100b7655042881a753b53b6063f01c6c06ccea1edc6c1067a81a6c224fedb10907276dda81732b10b0569c494016306388fc459819721691650ac601864241ba807d069c0da818f7072d01d24073a9007692a59086411c1b2ddba8719041aaa0a03f5069993d98fc1c6700643130419245ffd8642190437b63bb726732dc9631904ec03840062f59843c018f91f65a012912a004f04f8196b0a53ea241ab1293a81ce344183d00cb950041ba0075069a0d881cb4067e1ca402a190015f90eda648047b1dd1ed8ba93b840ec6a71f2064ec4941c67c9ed84a041821842d71b04e8403e41362c18370700698c18293b207199ca419363a80ec94280403e2062d01b81a613a13a274cb4933b063a01d771dea589057ab 0x1066f8ab06c81be522a062ec19b43703d4a90c6811b36f406bb14ad4ceeb610a81534011843f06d43b41ae03ba24206cb9e841832672006d019e11b1064c86d51803ec29d6dcb9549041d6206ee83ac9c54fc192000dba75041bbf0648c036e1d41062d8606af0ff0ff470658c1cb3075c01df2072b402a191414fc1a1066993b02717c57d85bc19fd53806cd41ac1ce57418c1a5ecc18818419001af1ac43b062d01d6e069062a01ae2073a9f8018819be067885e838c5e7b3f69a81010e46b4192b1ac1b1062c8032594010e406adcfdcfe0037259c1074881f8d063d1e8cec0c077b01ca7072bcb06ee018ae1c5e032e94a011418a30739419b95660be6a64e30818a10658131ec52c010d46a46983841f0b063c9e841ab463307b065f59c327b69a81066e45cbb3f6da81006981923064910c83b48063bc2fbf6ea1e41077981e1df418ac06ac0193700ca96105056b5ea36cecfdb9a0419f0064e54072e18b71bb69281061ac19fb3ea065f81f878801a142d0e8063fc19ae0768018a60c18f20b906ab0fb0fb4e98193327523c52f072f14a4187a3c1a2856807a4b9523006810b068439c2e01aab3eb068ec30818e93a506bcddb18f419627fb072901bad32a23b332105187072b0017d070f06881bf242b1a00e6072061f82dc1aaa3ea3a455dc818d606f89b378501a3a0ed9428046)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5fc81981c3d06306c94ffc1a01da9070841939061cdadd3c41abb501d33063bcf8850709cbb81d712b86196919492c206a840074a41d2b1f91601fd4a50ec075c01941c3c07b067076a01c20131064e0add761906c911908065a819627f10623fe061c9ad93c01aba4c1d32063b8f84407098bb4a0a76f51c02ea1801064f4193b073b8de90814c01b2da6d842a05cd06ccd007d41974063e419f2066b01b54a90c28167f0965208041a6d001d251f30748d1fc1971068804e84ac1afe43e0ed952804025949810e40737c1da006fe0b074a818e6075a1d070d019302af3d044197d06588b94decb92576e128100b84330402e10d4107cfedb439048a0653072a65a842a048590c281421b70b04fc869a9b6d0a81007b07954b16d5c993d8f066f0b011cc79c4b83fc1af23ec0ba069541d7606fb93070a8192606181a91ecca941de62315a3067f15815d820705233c0073e04b47991c879c19641ea0fe06bc4fac2e41a14075d41bed481c2906494183f6a35a26e27b26fa2a407796592dcec10096424048b94f4192d7bc341d3b00db74306572dd281dcb7109052ec3b690a01065b0193100a64330419f24f9066ec3b698a013e60edba6804ac4d9e936e0e81832b70b047d86a58aa0c6814fd6f84fe006e46e11944802b1b1c1d6806f803c418f822306489ec6572e928106fa419291b0 0x419fe060845e5ca9cb86dcb871904ed01c7a1bf067bc2060d47a41864067e4049398684e245df219086410f9071c07a3f721c6411e536500c073b052372d31c5f81d3b067dc032e61412303f00f80f60070769001cf0699c0201a39009071dc0201c7a0070749001c1e32007075a40248b419340080738c036e61c100722a064cc01818b20050649401019a40678c00c19a3174002076b80066888912c08941cee13c066d81b2f074991bd1c03dc2981c8196d076cc1c2b0c1bed0e20bc06a949b01b27070c42f419632bf0bf0719c02dd8d411e20bd664001d34074c85a48888852b819a013a0f50a4065adfe81c33070076c41c29065cc1b2d427075e41b81c65065841acb809b0187b0606bf0614f906206b8d3f01e3d265701d3b063dcfa83068a0bd87f01c2f2610649419fe066e11a81e5ab01a7b5652663c1b14a8c428106be00065f88812b03681d3b0f30a206e076bc1c2713806c0718c193f2be065a41b2b46b46c00dba850569c1c2c06ba0ea40065f01d301fe074b92a81a2b16513606ca508c3c42801b01dad070941a81c61064f418776bb4f506afd8074dc18f33e6074e41d752bc71d7819677f6067076cc1a22065bd1a51a89070acbc8ea00372e04100cb846056901d220aa06a8d00f50c192b073c94d1ce524c1d6586db42a040074b01d2a4a61fa07c065ac4c83b41963) (cond (Nat.blt j 30) 0x10030620649c00c2945d40081cef00ab419ec14200e0671f507d06aec288fb01d31062e418b723b6253bb842c71b07f71c4241001e0aa4d41b301fc1e8f0a200cb954072e79dac123722d06ab4f92d7210a81088d46e4ed4ad818ff0650170d90605331ee063c2e7b612814ee16e002254c50d001d90a1a9d863a040181fc18b9007072e801d677400764798186b007601b3f006070c80141c3300427c0718800c1c7700207ae8007052407429206506806706b386fc1d41d7c141bad3f6fed863906e761928106189d9018e9062e41cb506a946d5da97a81b6ba9d842a041dbc0018c18419ce1bb50186006aa5d887980101b00325910100306a6f1003075f00081d7d00206b069c00101d65004075a8015c06c900106c41b2500306c980081dbf01326826b6819024f906da9d8c506ec8187e013c9e5952647468c1c2ffd87109041cf6073d0fa0186e3b4063d019a60eca9580418353e801b4ef41d1aa5df4c60789847311a0060a1cd43123081ca2127062e049403c98019a31e62419f601b450548fc1d650688c1826060ecf90186a1f2067fc18b61ef072800613b103d326123e17d00ba8660418b2063a86c41868071f8eb81a7406d887b41d63067f40593a9323f38d448f05ec306d841d620688026f3062c46c01867071f41a73067f07b00553a57488f8a23b336e1c424106cfc1d60 0x10030888861a300356607352200306a5468000819818ff0031ca8400c1ae362d00350294db000900a44370020a7264)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v893 : CC8.value h 893 = h 3 7 13 := CC8.value_turn h 3 7 13
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v893]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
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


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (905 original clauses, 104
learned clauses, 4092 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [P Q R S], [N E J R,N D E F], [P E J R]]

private def sp0 : List (OrigSpec) := [
  .m1F A B E F, .m1F A B F J, .m1F A D F J, .m3F B D E F, .m1F B D E G, .m1F B D E J, .m1F B D G I, .m3F B F G I,
  .m1F B F J K, .m1T B J K M, .m3F B J K M, .m3F B J K O, .m3F B J K Q, .m3F B J K R, .m3F B J M O, .m3F B J O Q,
  .m3F B J O R, .m3F B K L M, .m1F D E F J, .m1F D E F L, .m1F D E F M, .m2T D E G L, .m3T D E G L, .m2T D E G O,
  .m2T D E I L, .m2T D E I O, .m3T D E I O, .m2T D E L O, .m2F D F G I, .m2T D F G L, .m2T D F G O, .m3T D F G O
]
private def sp1 : List (OrigSpec) := [
  .m2T D F I L, .m1T D F I M, .m3T D F I M, .m2T D F K L, .m1T D G I M, .m1T D G M O, .m3T D G M O, .m2F E F G I,
  .m2T E F G L, .m2T E F I L, .m3T E F I L, .m1T E F I M, .m3T E F I M, .m1T E F K M, .m3T E F K M, .m3T E F K Q,
  .m2T E F M Q, .m2F E G I K, .m2T E G I L, .m3T E G I L, .m1T E G K M, .m3F E I L M, .m2T E J K L, .m3T E J K L,
  .m3F E J K R, .m3F E J M R, .m3F E J Q R, .m2F F G I K, .m3F F G I K, .m1F F G I M, .m2T F G I M, .m3F F G I M
]
private def sp2 : List (OrigSpec) := [
  .m2F F G J K, .m2F F G J R, .m1F F I K M, .m1F F I K Q, .m1F F I K R, .m1T F I L M, .m2F F I L M, .m3F F I L M,
  .m1F F I M Q, .m1T F I M Q, .m3F F I M Q, .m3T F I M R, .m2T F J K L, .m3T F J K L, .m1T F J K Q, .m1T F J K R,
  .m1T F K L R, .m2F F K M R, .m3F F K M R, .m3F F K O Q, .m2F F K O R, .m2F F K Q R, .m3F F K Q R, .m3F F M O Q,
  .m1F F O Q R, .m3T G I J K, .m2T G I J L, .m2T G I K L, .m1T G I K M, .m3T G I K M, .m2T G I K O, .m3T G I K O
]
private def sp3 : List (OrigSpec) := [
  .m3T G I K Q, .m2T G I L Q, .m1T G I M O, .m3T G I M O, .m2T G I M Q, .m3T G I M Q, .m3T G I M R, .m2T G I O Q,
  .m2T G J K L, .m3F G K M O, .m3F G K M R, .m3F G K O R, .m2T G K R S, .m1T G L M O, .m3T G L M O, .m1T G L M Q,
  .m1T G L O Q, .m3F G M O Q, .m2T I J K L, .m3T I J K L, .m2T I J K O, .m3T I J K O, .m1T I J K Q, .m1T I J K R,
  .m2T I J M O, .m2T I K M O, .m2F I K M Q, .m2T I K M Q, .m3F I K M Q, .m3T I K M Q, .m2F I K M R, .m3F I K M R
]
private def sp4 : List (OrigSpec) := [
  .m2T I K O S, .m3T I K O S, .m2T I K Q S, .m3T I K Q S, .m2T I K R S, .m2F I L O R, .m2F I M O Q, .m2T I M O Q,
  .m3F I M O Q, .m2F I M O R, .m1F I M Q R, .m2F I M Q R, .m3F I M Q R, .m2T I M Q S, .m3T I M Q S, .m2F I M R S,
  .m3F I M R S, .m2F I O Q R, .m2T I Q R S, .m1F J K M O, .m3F J K M O, .m2F J K M Q, .m3F J K M Q, .m2F J K M R,
  .m3F J K M R, .m3T J K O S, .m3F J K Q R, .m3F J M O Q, .m1F J O Q R, .m2F K L O Q, .m2F K L O R, .m2F K L R S
]
private def sp5 : List (OrigSpec) := [
  .m1F K M O Q, .m1T K M O Q, .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m2F K M O R, .m1T K M Q R, .m2F K M Q R,
  .m2F K M Q S, .m3F K M Q S, .m2F K M R S, .m3F K M R S, .m2F K O R S, .m2F K O S T, .m2T K Q R S, .m1T L M O Q,
  .m2T L M O Q, .m3T L M O Q, .m2F L M O R, .m2T L M O R, .m3T L M O R, .m2T L M O S, .m3T L M O S, .m3F L O Q R,
  .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m1F M O Q S, .m1T M O Q S, .m2T M O Q S, .m3F M O Q S, .m2F M O R S
]
private def sp6 : List (OrigSpec) := [
  .m1F M Q R S, .m3T M Q R S, .m2F M Q R T, .m3F M Q R T, .m3T M Q R T, .m2T M Q S T, .m3T O Q R S, .m3T O Q R T,
  .m2T O Q S T, .m1T Q R S T, .m3T Q R S T, .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D G Q, .k5 A B D I L,
  .k5 A B D I O, .k5 A B D K L, .k5 A B D L O, .k5 A B D L Q, .k5 A B E M O, .k5 A B E M Q, .k5 A B F G L, .k5 A B F I O,
  .k5 A B J K L, .k5 A D E G L, .k5 A D E G O, .k5 A D E G Q, .k5 A D E I L, .k5 A D E I O, .k5 A D E K L, .k5 A D E L O
]
private def sp7 : List (OrigSpec) := [
  .k5 A D E L Q, .k5 A D F G L, .k5 A D G M Q, .k5 A E F I M, .k5 A E F K L, .k5 A F J K L, .k5 B E G I L, .k5 B E G I M,
  .k5 B E G K L, .k5 B E G O Q, .k5 B E L O Q, .k5 B F G L O, .k5 B F G M Q, .k5 B F I L O, .k5 B F J K L, .k5 B G I M Q,
  .k5 B J K L O, .k5 B J K L Q, .k5 B J K L R, .k5 B J K M O, .k5 B J K M Q, .k5 B J Q R S, .k5 D E F K M, .k5 D E F K Q,
  .k5 D E F M O, .k5 D E G I L, .k5 D E G I M, .k5 D E G K L, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O, .k5 D E G M Q
]
private def sp8 : List (OrigSpec) := [
  .k5 D E I L O, .k5 D E I L Q, .k5 D E I M Q, .k5 D E I Q S, .k5 D E L M O, .k5 D E L O Q, .k5 D E L O S, .k5 D E L Q S,
  .k5 D E M O Q, .k5 D E M Q S, .k5 D F G K O, .k5 D F G L Q, .k5 D F G R S, .k5 D F I K L, .k5 D F I L O, .k5 D F I M O,
  .k5 D F I M Q, .k5 D F I R S, .k5 D F J K L, .k5 D F K O Q, .k5 D F M O Q, .k5 D F M O S, .k5 D G I J K, .k5 D G I K L,
  .k5 D G I K O, .k5 D G I L O, .k5 D G I L R, .k5 D G I M O, .k5 D G I M Q, .k5 D G I O Q, .k5 D G I O R, .k5 D G I O S
]
private def sp9 : List (OrigSpec) := [
  .k5 D G I Q S, .k5 D G I R S, .k5 D G L M O, .k5 D G M O Q, .k5 D G M Q S, .k5 D G M R S, .k5 D G O Q S, .k5 D G O R S,
  .k5 D I L M O, .k5 D I L Q S, .k5 D I M O Q, .k5 D I M R S, .k5 D L M O Q, .k5 D L M O R, .k5 D L M Q S, .k5 D L M R S,
  .k5 D M O Q S, .k5 E F G K L, .k5 E F G L Q, .k5 E F G M O, .k5 E F I K L, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O,
  .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I Q S, .k5 E F J K L, .k5 E F K M O, .k5 E F K M Q, .k5 E F K O Q
]
private def sp10 : List (OrigSpec) := [
  .k5 E F K O R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L O Q, .k5 E F L Q S, .k5 E F M O S, .k5 E F M Q S, .k5 E F O Q S,
  .k5 E G I K L, .k5 E G I K Q, .k5 E G I K R, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M S,
  .k5 E G I O Q, .k5 E G I O S, .k5 E G I Q S, .k5 E G I R S, .k5 E G K M O, .k5 E G K M Q, .k5 E G K O Q, .k5 E G K Q S,
  .k5 E G L M O, .k5 E G L O Q, .k5 E G M O Q, .k5 E G M O S, .k5 E G M Q S, .k5 E I K M O, .k5 E I K M Q, .k5 E I K Q S
]
private def sp11 : List (OrigSpec) := [
  .k5 E I L Q S, .k5 E I M R S, .k5 E J K M O, .k5 E J R S T, .k5 E K M O Q, .k5 E K Q R S, .k5 E L M O Q, .k5 E L M O R,
  .k5 E L M O S, .k5 E O Q R S, .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I M O Q, .k5 F I M O S, .k5 F J K M O,
  .k5 F J K M Q, .k5 F J K M S, .k5 F J K O Q, .k5 F J M O Q, .k5 F J M O S, .k5 F J M Q S, .k5 F J O Q S, .k5 F J O R S,
  .k5 F J Q R S, .k5 F K Q R S, .k5 F L M O R, .k5 F L M O S, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I K M O
]
private def sp12 : List (OrigSpec) := [
  .k5 G I K M Q, .k5 G I K O Q, .k5 G I K O R, .k5 G I K O S, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q,
  .k5 G I L R S, .k5 G I M O Q, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M Q T, .k5 G I M R S,
  .k5 G I O Q S, .k5 G I O Q T, .k5 G I O R S, .k5 G I Q R S, .k5 G K M O Q, .k5 G K M Q S, .k5 G K O Q T, .k5 G L M O Q,
  .k5 G L M O R, .k5 G L M O S, .k5 G L M R S, .k5 G L M S T, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T
]
private def sp13 : List (OrigSpec) := [
  .k5 G L Q R S, .k5 G L Q S T, .k5 G M O R S, .k5 G M Q R S, .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T, .k5 G Q R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L S, .k5 I J K M Q, .k5 I J K O Q, .k5 I J K O T, .k5 I J K R S,
  .k5 I J L M O, .k5 I J Q R S, .k5 I K M O Q, .k5 I K M O S, .k5 I K M Q S, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T,
  .k5 I K R S T, .k5 I M O R S, .k5 I M Q R S, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q R S, .k5 I Q R S T, .k5 K M Q R S
]
private def sp14 : List (OrigSpec) := [
  .k5 K M Q S T, .k5 K O Q R S, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T,
  .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O R S T,
  .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E F J, .k6 A B F K R S, .k6 A B J K M Q, .k6 A B J K M R, .k6 A B J K O R, .k6 A B J K O T,
  .k6 A B J K Q R, .k6 A B J K R S, .k6 A B J K R T, .k6 A B J M Q R, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O R T, .k6 A B J Q R T
]
private def sp15 : List (OrigSpec) := [
  .k6 A B J Q S T, .k6 A B J R S T, .k6 A D E F I J, .k6 A D E F J R, .k6 A D E F J T, .k6 A D E G I J, .k6 A D F G I J, .k6 A D J K R S,
  .k6 A F J Q R T, .k6 A J K M Q R, .k6 A J K Q S T, .k6 A J K R S T, .k6 A J O R S T, .k6 B D E F G I, .k6 B D E F I J, .k6 B D E F J M,
  .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T, .k6 B D E F K Q, .k6 B D E F L M, .k6 B D E F M R,
  .k6 B D E F Q R, .k6 B D E G I J, .k6 B D E I K R, .k6 B D E I L M, .k6 B D E I M Q, .k6 B D E J L M, .k6 B D E K M R, .k6 B D F G I J
]
private def sp16 : List (OrigSpec) := [
  .k6 B D F I M R, .k6 B D F K M R, .k6 B D F K Q R, .k6 B D F L O R, .k6 B D J K R S, .k6 B D K R S T, .k6 B E G O Q R, .k6 B F G I R S,
  .k6 B F I L M R, .k6 B F I L Q R, .k6 B F K M O Q, .k6 B J K M O R, .k6 B J K M O S, .k6 B J K M O T, .k6 B J K M Q R, .k6 B J K M Q T,
  .k6 B J K M R S, .k6 B J K M R T, .k6 B J K O Q R, .k6 B J K O Q S, .k6 B J K O R S, .k6 B J K O S T, .k6 B J K Q R T, .k6 B J K Q S T,
  .k6 B J K R S T, .k6 B J M O Q R, .k6 B J M Q S T, .k6 B J O Q S T, .k6 B J O R S T, .k6 B K M O Q R, .k6 B K M Q S T, .k6 B K M R S T
]
private def sp17 : List (OrigSpec) := [
  .k6 E G I L O R, .k6 E L M Q R T, .k6 F G I J R S, .k6 F G I K M R, .k6 F I K R S T, .k6 F I M O Q R, .k6 F I M O R S, .k6 F K M Q S T,
  .k6 F K O R S T, .k6 J K M O Q R, .k6 J K M O R S, .k6 J K M Q R T, .k6 J K M Q S T, .k6 J K M R S T, .k6 J K O Q R T, .k6 J K O Q S T,
  .k6 J K O R S T, .k6 J M O Q S T, .k6 K L O Q S T, .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .j44 A G B F D E, .j44 A I B F D E,
  .j35 A J B D E F, .j35 A J B D F I, .j35 A J B D G I, .j35 A K J B F I, .j44 A M B F D E, .j35 A O J B F K, .j35 B J D D E F, .j35 B K F D G I
]
private def sp18 : List (OrigSpec) := [
  .j35 B K J D E F, .j35 B K J D E G, .j35 B K J D E I, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J E G I, .j35 B K J F G I, .j44 B L F I D G,
  .j44 B L J K D E, .j44 B L J K D G, .j44 B L J K D I, .j35 B L K D E F, .j44 B M E G D L, .j44 B M F G D E, .j44 B M F G D L, .j44 B M F I D E,
  .j44 B M F I D G, .j44 B M F I D L, .j44 B M F K D G, .j44 B M F K D I, .j44 B M F K D L, .j44 B M J K D E, .j44 B M J K D G, .j44 B M J K D I,
  .j44 B M J K D L, .j44 B M J K E G, .j44 B M J K E L, .j44 B M J K F G, .j44 B M J K F I, .j35 B M J D E G, .j35 B M J D E I, .j35 B M J D G I
]
private def sp19 : List (OrigSpec) := [
  .j35 B M K D E I, .j35 B M K D F L, .j35 B O J D E F, .j35 B O J D G I, .j35 B O J D G M, .j35 B O J F I K, .j35 B O J F K M, .j35 B Q J D E F,
  .j35 B Q J D E K, .j35 B Q J D E O, .j35 B Q J D G I, .j44 B R E J J K, .j35 B R J D F Q, .j35 B R J D G I, .j35 B R J D I K, .j35 B R J D I M,
  .j35 B R J D K M, .j35 B R J E M O, .j35 B R J E M Q, .j35 B R J F I K, .j35 B R J F I M, .j35 B R J F K Q, .j35 B R J F M O, .j35 B R J F M Q,
  .j44 D M E K G L, .j44 D M F I E L, .j44 D M F I G L, .j44 D M F K G L, .j44 D M J K E I, .j44 D M J K E L, .j44 D Q E I G L, .j44 D Q E M G O
]
private def sp20 : List (OrigSpec) := [
  .j44 D Q F K G O, .j44 D Q F M M O, .j44 D Q G I L M, .j44 D Q G I L O, .j44 D Q I K G M, .j44 D Q I K G O, .j44 D Q I M G O, .j44 D Q K M G O,
  .j35 D Q F G L M, .j44 D R G I L O, .j44 D R G I L Q, .j44 D R I M G Q, .j35 D R K I M Q, .j44 E M F I G L, .j44 E M F K G I, .j44 E M F K G L,
  .j44 E M F K I L, .j44 E M J K I L, .j44 E O F I G L, .j44 E O F K G L, .j44 E O F K G M, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L,
  .j44 E O I M G L, .j44 E O J K I M, .j44 E Q F I G L, .j44 E Q F I L M, .j44 E Q F I L O, .j44 E Q F K G I, .j44 E Q F K G L, .j44 E Q F K G O
]
private def sp21 : List (OrigSpec) := [
  .j44 E Q F K L M, .j44 E Q F K L O, .j44 E Q F K M O, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M I O, .j44 E Q F O G I, .j44 E Q G I L O,
  .j44 E Q G K L O, .j44 E Q I K G O, .j44 E Q J M G L, .j44 E Q J M I O, .j44 E Q K M G L, .j44 E Q K M G O, .j35 E Q F G L O, .j35 E Q F K M O,
  .j35 E Q J G L M, .j35 E Q J G L O, .j35 E Q J I L M, .j44 E R F K G M, .j44 E R F K G O, .j44 E R F K L M, .j44 E R F K L O, .j44 E R F K M O,
  .j44 E R F K M Q, .j44 E R F O G I, .j44 E R F O G M, .j44 E R F O I L, .j44 E R F O I M, .j44 E R F O I Q, .j44 E R F O L Q, .j44 E R F O M Q
]
private def sp22 : List (OrigSpec) := [
  .j44 E R G I L O, .j44 E R G I L Q, .j44 E R I M G Q, .j35 E R J G I J, .j35 E R J G I K, .j35 E R J G I M, .j35 E R J G I Q, .j35 E R J G K M,
  .j35 E R J G M O, .j35 E R J G M Q, .j35 E R J G O Q, .j35 E R J I L M, .j35 E R J I L O, .j35 E R J I M Q, .j35 E R J I O Q, .j35 E R J J K M,
  .j35 E R J K M Q, .j35 E R J L M Q, .j44 F L J K G I, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L, .j35 F M J G I J, .j44 F O J K G I,
  .j44 F O J K I L, .j44 F O J K I M, .j44 F O J M G I, .j44 F O J M I L, .j35 F O J G I J, .j35 F O J G I K, .j35 F O J G I M, .j44 F Q J K I M
]
private def sp23 : List (OrigSpec) := [
  .j44 F Q J K I O, .j44 F Q J K M O, .j44 F Q J M G I, .j44 F Q J M I O, .j44 F Q J O G I, .j44 F Q J O G L, .j35 F Q J G I J, .j35 F Q J G I K,
  .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G L M, .j35 F Q J G M O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I L M, .j35 F Q J I M O,
  .j35 F Q J K M O, .j44 F R J K I O, .j44 F R J O G I, .j44 F R J O G M, .j44 F R J O I L, .j44 F R J O I M, .j44 F R J O I Q, .j44 F R J O K M,
  .j44 F R J O K Q, .j44 F R J O L Q, .j35 F R J G I J, .j35 F R J G I K, .j35 F R J G I M, .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K M
]
private def sp24 : List (OrigSpec) := [
  .j35 F R J G K O, .j35 F R J G K Q, .j35 F R J G L O, .j35 F R J G M O, .j35 F R J G M Q, .j35 F R J G O Q, .j35 F R J I K M, .j35 F R J I K O,
  .j35 F R J I K Q, .j35 F R J I L M, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J I O Q, .j35 F R J K M O, .j35 F R J K M Q,
  .j35 F R J K O Q, .j35 F R J M O Q, .j35 F R K G I J, .j44 F S J R K Q, .j35 F S J G I J, .j35 F S J G I K, .j35 F S J G I R, .j35 F S J G K R,
  .j35 F S J G M O, .j35 F S J I K R, .j35 F S J I M O, .j35 F S J I M R, .j35 F S J K M O, .j35 F S J K M R, .j35 F S J K O R, .j35 F T J G I J
]
private def sp25 : List (OrigSpec) := [
  .j35 F T J G K O, .j35 F T J G K S, .j35 F T J I K O, .j35 F T J I K R, .j35 F T J I M O, .j35 F T J I M R, .j35 F T J I Q R, .j35 F T J I Q S,
  .j35 F T J I R S, .j35 F T J K M O, .j35 F T J K M R, .j35 F T J K O R, .j35 F T J K Q R, .j35 F T J K Q S, .j35 F T J K R S, .j35 F T J L R S,
  .j35 F T J M Q R, .j35 F T J M Q S, .j35 F T J M R S, .j35 F T J O Q R, .j35 F T J O Q S, .j35 F T J O R S, .j44 G Q I K L M, .j44 G Q I K L O,
  .j44 G Q I M L O, .j44 G R I K L O, .j44 G R I K L Q, .j44 G R I K M O, .j44 G R I K M Q, .j44 G R I K O Q, .j44 G R I M L Q, .j44 G R I O M Q
]
private def sp26 : List (OrigSpec) := [
  .j44 G R J K L Q, .j44 G R M O L Q, .j35 G R K K L O, .j44 G S I R M Q, .j44 G S M Q K L, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J O L Q, .j44 I R J O M Q,
  .j44 I R K O L Q, .j44 I R K O M Q, .j44 I R M O L O, .j44 I R M O L Q, .j35 I R J L M Q, .j35 I R J L O Q, .j35 I R J M O Q, .j44 I S J K M Q,
  .j44 I S J Q M O, .j44 I S J R L Q, .j44 I S J R M O, .j44 I S J R M Q, .j44 I S K Q L O, .j44 I S K Q M O, .j44 I S K R L M, .j44 I S K R L O
]
private def sp27 : List (OrigSpec) := [
  .j44 I S K R L Q, .j44 I S K R M O, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S M R L O, .j44 I S Q R M Q, .j35 I S J M O R, .j44 I T K O Q S,
  .j44 I T M O Q S, .j44 I T M R Q S, .j44 I T O R Q S, .j44 I T Q R O S, .j44 I T R S O Q, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S,
  .j35 I T J O Q S, .j35 I T J O R S, .j35 J R O K M Q, .j35 J S R K M O, .j35 J S R K M Q, .j44 K S M O O Q, .j44 K S Q R M O, .j35 K S R L O Q,
  .j35 K S R M O Q, .j44 K T O R Q S, .j44 K T Q R O S, .j44 K T Q R R S, .j44 K T R S M O, .j44 K T R S O Q, .j35 K T O M Q S, .j35 K T O M R S
]
private def sp28 : List (OrigSpec) := [
  .j35 K T R M Q S, .j35 K T R O Q S, .j44 L T M O Q S, .j44 L T M R Q S, .j44 M T Q R O S, .j44 M T R S O Q, .j35 M T R O Q S, .j35 M T R O R S,
  .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M R S,P O Q R,P Q R T,N I M Q,N F M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k B J J,k B K L,k B O G,k A A F,k B F L,k D R T,k A A L,k A A O,k A J T,k B L E,k D D Q,k D E M,k E K Q,k A B A,k B R T,k B T O,k D A B,k A B S,k B J Q,k D S A,k D S D,k B F B,k B F G,k D G K,k D F A,k B D L,k B G O,k E D T,k A G D,k B L I,k B M F,k D A I,k D I S,k D S I,k D S B,k D E O,k A D M,k A E G,k B K S,k A R K,k A S I,k D G B,k D F G,k B S F]), ([P O Q S,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J J,k B K L,k B O I,k A A F,k B F L,k A R E,k A A L,k A A O,k D E T,k B T O,k D A B,k A O Q,k E D Q,k B R E,k A R A,k E E R,k E J M,k A Q T,k B F G,k E L I,k E E J,k E E D,k B L Q,k D S A,k D B S,k D E K,k D F R,k B F O]),
  ([P G I M,N E F K,P Q R T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B F L,k D S A,k A A L,k A A O,k B T S,k D A B,k D T G,k B Q J,k A R A,k D E K,k A Q T,k B F O,k E E J]), ([N I M Q,P I M R,P Q R T,N G I M],[k A A A,k A A B,k A A J,k A A K,k A A Q,k B L O,k B J J,k B F L,k A A O,k A Q T,k B T O,k D A B,k B F G,k E E D]),
  ([P L M Q,N B J Q,P M O Q,P Q R T,N E F K,P E L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D D S,k D M R,k A K A,k B J J,k A A F,k A T D,k B F L,k B A D,k A A O,k B Q Q,k A J T,k B T G,k B R T,k B T O,k D A B,k D J F,k B F B,k D M K,k E E L,k D T L,k E E E,k B J D,k B Q D,k B M A,k D J G,k D T F,k B D F,k B K Q,k D J J,k D O Q,k E K E,k A R K,k B M I,k D K G]), ([N B J K,P Q R T,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A S G,k B J J,k B K L,k A A F,k D G G,k B F L,k D R T,k A R J,k A A L,k A A O,k A J T,k B Q T,k B B B,k B L E,k A B A,k B R T,k B T O,k B T R,k B T S,k D A B,k D F R,k B F B,k B K E,k B K G,k E D Q,k E L K,k D G A,k B S Q,k A B Q,k E L M,k D I T,k B R E,k B G F,k A O F,k A R A,k E J M,k E F A,k E E L,k A Q T,k B B R,k B G O,k E L L,k B J I,k B O B,k B R J,k E E J,k D A I,k B L Q,k D J I,k D M Q,k E F G,k D E M,k A D F,k B A L,k D I L,k D S D,k A R M,k D L Q,k D G F,k B D T]),
  ([P M Q R,P M O Q,P Q R T,P B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A R A,k B J J,k A A F,k D R T,k A A L,k A A O,k A Q T,k B L E,k A O F,k B T O,k D B S,k D D E,k B J Q,k D S D,k D F A,k B F D,k B R J,k E G E]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L J,k A K A,k B J J,k B K L,k A A F,k A T O,k B F L,k D R T,k A A L,k A A O,k E L O,k A J T,k B Q T,k B L E,k B T O,k B T S,k B T T,k A B G,k E L Q,k B F B,k B K G,k B R E,k E B E,k E G D,k A B L,k D D E,k B S Q,k B K I,k B Q D,k D F G,k D A D,k D T F,k B G G,k B K Q,k D A I,k D B J,k E K E,k A S I,k B M I,k D L Q]),
  ([N K Q R,N I K O,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q E,k A K A,k B J J,k A A F,k B F L,k A A L,k A A O,k A J T,k A O E,k B T O,k B T S,k B F B,k D T F,k D T L,k B L A,k B K Q,k E K J,k E K E,k B R D]), ([N M O S,N I Q S,N Q R T,N G I O,N A D E,P L M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B K L,k A A F,k B F L,k A A O,k B K K,k B M I,k B R D,k B T S,k B T T,k D A E,k D T J,k A E G,k A S I,k D A I,k B G S,k B G T,k E J K,k E A O]),
  ([P B J K,N M Q R,N Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q K,k B R F,k A K A,k B J J,k B K L,k B O J,k A A F,k B F L,k D R T,k A A O,k A J T,k A O Q,k A O S,k B L E,k B T O,k B T S,k B T T,k A M M,k A L E,k E G D,k B F B,k B K G,k D T G,k D T O,k D T I,k D D F,k D T M,k A F J,k B F D,k E L S,k D O T,k B S G,k E B G,k D F G,k A L A,k E I L,k A S L,k A K T,k D A L,k E L T,k E I M,k E L B,k B G M,k B M Q,k D A I,k D M G,k A S I]), ([P M O S,N B J K,N K Q S,N M Q R,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q K,k B R F,k E L B,k A K A,k A T S,k B J J,k A A F,k D G G,k B F L,k D R T,k A O O,k A A O,k A J T,k A O Q,k B L E,k B R T,k B T O,k B T S,k B T T,k D F R,k A M M,k B F B,k D T G,k D T O,k B F T,k D T M,k B F D,k E L S,k A I D,k E B G,k D A G,k B L B,k E I L,k E I M,k B M Q,k B D K,k D O O,k D G B,k A D D,k A R K]),
  ([N M Q R,N Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B Q K,k B R F,k E M A,k A K A,k B J J,k B O J,k A A F,k B F L,k D R T,k A A O,k D G G,k A J T,k A O Q,k A O S,k A B A,k B R T,k B T M,k B T O,k B T S,k B T T,k D A B,k D F R,k B B B,k A I K,k A M M,k A L E,k B F B,k D T G,k D M K,k D M R,k B E S,k D T I,k D G A,k D T M,k E E F,k E E M,k E L S,k E M B,k E A S,k E B G,k B L J,k B M I,k B R D,k B I F,k B L B,k D T Q,k D F S,k D K J,k B A I,k A R K,k D G B,k B D Q,k B D R,k E J K,k D R E]), ([P L O Q,N B J K,P M Q R,N M O S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A T R,k B J J,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k A J T,k D E T,k A Q E,k B M I,k A O F,k A B A,k B R T,k B T M,k B T O,k B T S,k B T T,k D A B,k D F R,k A I K,k A Q M,k B Q T,k A Q D,k B F B,k B E S,k A Q R,k B B E,k E B E,k E B G,k E A S,k D M L,k D M S,k B Q A,k D O G,k E E F,k D A T,k E E M,k D T R,k D F S,k B L B,k D K K,k B A I,k A R K,k D L O,k D G B,k B L Q,k B D R,k A L K,k D R E]),
  ([P G I Q,N F O Q,P A B J,P O Q R,P E G I],[k A A B,k A A G,k A A J,k A A K,k A A Q,k D O E,k B F L,k A A O,k B T R,k D I T,k D T B,k B S L]), ([N K Q S,P G I K,N B J K,P R S T,P Q S T,N M O S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k A S G,k A F L,k A A F,k B F L,k D R T,k A O O,k A A L,k A A O,k E M D,k B M I,k D E A,k A B A,k B R T,k B T R,k B T S,k B T T,k D A A,k D A B,k D F R,k A O F,k E M E,k B Q A,k D T F,k E D D,k B F S,k B F T,k E A S,k B R J,k B I Q,k A K T,k D A T,k E A G,k A G S,k B I F,k D F T,k D A F,k D F S,k B B A,k B G D,k B A I,k E B S,k B Q T,k E F B,k E M F,k B D R,k B M A,k D G B,k A R K,k D K K,k E B O,k B R B,k B S M,k E F D,k D I T,k D Q M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P E G L,N F K Q,P R S T,P Q S T,P K M O,N D E L,N E F K,P G L M],[k A A B,k A A G,k A A J,k A A K,k A A M,k B A F,k D M O,k D L Q,k A A F,k B F L,k A A L,k B M R,k B T R,k B T T,k D A B,k E A F,k E B O,k E E I,k B R B,k E K T,k D D L,k E F D,k B B F,k D I T,k D Q O]), ([P F K M,P I Q S,N D G I,P Q S T,P M Q R,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k A K A,k A D L,k B F L,k A A O,k A J T,k B T R,k D A B,k B B M,k E E F,k E E I,k A F T,k E J G,k A G J,k D S O,k B D L]),
  ([P I Q S,N D G I,N I K O,P M Q R,N B J K,P Q S T,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B D G,k E J F,k E M E,k B D E,k A A F,k B F L,k D R T,k A A L,k A A O,k A F L,k B R J,k D E A,k B T T,k D A B,k D F R,k B Q A,k E D Q,k E D R,k E M J,k A E O,k B G D,k E B S,k B Q T,k E J R,k B D M,k D S F,k E A M,k D E Q,k E J J,k B F Q,k B I E,k E E K,k D F S,k E G S,k B A I,k B D L,k D L O]), ([P G I K,N B J K,P Q S T,N M O S,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M G,k A S G,k A F L,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k E M D,k A F K,k B M I,k D E A,k A B A,k B R T,k B T Q,k B T R,k B T T,k D A B,k D F R,k E M E,k B Q A,k D G A,k D S M,k E A Q,k E E M,k B R J,k E M I,k A D D,k A R K,k D G B,k E M K,k A L T,k B D R,k B B S,k B D S,k D M M,k D S T,k D T B,k E A O,k B A I,k B S K,k B S L,k A L K,k D F S,k D I M,k A G K,k A J E,k B I D,k B I K,k A F M,k D S A,k D J B,k E B B,k D E L,k B E B]),
  ([P K O Q,P F I Q,N G I K,P M Q R,P Q S T,P B D G,N B J K,P I M O,P J M O,P O Q S],[k A A A,k A A B,k A A J,k A A K,k A A Q,k D E Q,k E K S,k A K A,k B J J,k B F L,k A A O,k A M A,k D S I,k A J T,k B T O,k D A B,k D I E,k A G I,k B F B,k E E S,k E E A,k B E B,k E F L]), ([P F I Q,N G I K,P Q S T,P R S T,P B D G,N B J K,P I M O,P J M O,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k A K A,k A S G,k B J J,k A A F,k B F L,k A R E,k A A L,k A A O,k E M D,k A J T,k B T O,k B T R,k B T T,k D A B,k A O F,k E M M,k B G G,k B F B,k D S O,k E F B,k B K S,k E B E,k E B G,k E M F,k E B F,k E D T,k B K R,k B L B,k B M A,k A O D,k E K O,k E K I,k E A E,k B R B,k B L M,k B S O,k E F D,k E B L,k D I T,k D J D,k D Q Q,k D G Q,k B B I]),
  ([P I K O,N M Q S,N F I M,P R S T,P J O R,P A B J,P K Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k A K A,k B J J,k A A F,k B F L,k A A L,k A A O,k E M D,k A J T,k B T O,k B T T,k D A B,k B F B,k E B F,k A O D,k E K I,k B R B,k B S O,k E F D,k D I T,k D J D,k D Q Q,k D G Q,k B B I]), ([N F I M,N G I K,P B D G,N B J K,P J M O,P O Q S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D E S,k E L J,k A K A,k A S G,k B J J,k B K L,k B F L,k A A O,k B J M,k E M D,k A J T,k B T O,k B T R,k D A B,k D F R,k E M O,k B F B,k B F G,k D S L,k E D Q,k A G A,k E G Q,k E J O,k B F S,k E M Q,k B K S,k D E Q,k E K S,k A M A,k E E A,k D I E,k E F L,k B E B]),
  ([N B J K,N M O S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M L,k A K A,k B J J,k B K L,k A A F,k D G G,k B F L,k A A L,k A A O,k E M D,k A J T,k B M I,k B R T,k B T O,k B T Q,k B T T,k D A B,k D F R,k E M E,k B F B,k B K B,k E A J,k B R J,k E B E,k A I M,k B K R,k B L J,k D R R,k E B Q,k E I E,k A E M,k D L Q,k B Q T,k A D D,k A R K,k E M O,k E M R,k A G G,k D S I,k B G E,k D E Q,k E K O,k B K S,k E D T]), ([P I K O,P M Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k B J J,k B F L,k A A L,k A A O,k A J T,k B T O,k B T R,k B T T,k D A B,k B F B,k D S M,k E B E,k E D T,k B K R,k E K O]),
  ([N G I K,P O Q S,P F I M,P Q S T,N M O S,N I K O],[k A A K,k A Q O,k A I Q,k B K S,k A I O,k D E Q,k E K D,k D S I,k A J I,k B L I,k A I L]), ([P K O Q,N M O Q,P F I M,P M Q R,P B J K,P O Q S,P Q S T,P K M O],[k A A G,k A A K,k A O A,k D D A,k D B O,k D S I,k D S A,k B L I]),
  ([N G I M,P J K O,P R S T,P I Q R,P F I M,N I K O,P Q S T,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k B L J,k E M S,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k E M D,k A B K,k B K K,k B T O,k B T R,k B T T,k D A B,k D A E,k E B K,k E B L,k E E B,k B R B,k B G O,k E K T,k D D L,k D A I,k B G B,k E A D,k E A E,k E A I,k B L Q,k B M R,k E K Q,k D M J,k B S F,k A S I,k D F G]), ([P M Q S,P F I M,P Q S T,P R S T,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E M T,k A Q K,k A Q M,k E M S,k B J J,k B F L,k A Q S,k A A L,k A A O,k E O A,k B T O,k B T R,k D E A,k B O T,k E O B,k B J T,k A B K,k D D K,k D T B,k B M A,k E O D,k D S A,k D S O,k D B K,k D B M,k B Q I,k E J G,k D D L,k B F K,k E A E]),
  ([P F I M,N M O S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M S,k E O E,k A K A,k B J J,k B F L,k A A L,k A A O,k E M D,k A J T,k B T O,k B T T,k B F B,k E B L,k E B E,k B L M,k B Q B,k D S A,k D B O]), ([P J K O,N I K O,P I M R,N E G L,P B J K,P K O R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B S E,k D D B,k D D D,k B K L,k A A F,k B F L,k A A O,k A K S,k B R B,k B T T,k D F G,k A K R,k A L I,k A S I,k E A M,k D A I,k B G S])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N A B J,N G J R,P Q S T,N M O S,N G I O,N G I Q,N F I M,P A D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J J,k B K L,k A A F,k B F L,k A A O,k D F I,k B J G,k B M I,k B T O,k B T T,k D A B,k D F G,k A D T,k D K I,k D L M,k E D Q,k B D D,k A S Q,k A S I,k D A I,k B G R,k D O F,k E J R,k B R J,k B Q T,k E B S]), ([N J K O,P B J K,P Q S T,P J K R,P K Q R,N M O S,N G I Q,N F I M,P A D F,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B J O,k A K D,k B J L,k B K O,k B O M,k B O O,k A A F,k B F L,k D S F,k A F G,k A A O,k A K B,k B T E,k B R D,k D M I,k B T O,k B T T,k D A B,k A I O,k A O M,k A E K,k B B J,k B G D,k E D S,k A J L,k B B L,k A F S,k E O I,k B S G,k B S J,k D S S,k E K S,k B Q T]),
  ([N M O S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E M S,k E O F,k A K A,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k E M D,k A J T,k B M I,k B R D,k A B A,k B T O,k B T R,k B T T,k A O F,k D A Q,k B F B,k B F G,k B F I,k D L M,k D S L,k E B G,k E G L,k A L K,k E G Q,k A K K,k D D G,k E A O,k D B O,k D S B,k A S S,k E O J,k A B K,k D D L,k B R B,k A O D,k E B F,k E O G]), ([N F I M,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E O K,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k E M D,k A J T,k B L E,k B R T,k B T O,k B T S,k B T T,k D A B,k A O F,k A E L,k A T A,k B F B,k B F F,k B F G,k D T E,k E A J,k E D Q,k E B G,k E I G,k E I B,k E I J,k E J O,k E I M,k A Q L,k B E O,k B G E,k E E M,k E G F,k E I E,k B T J,k D D F,k B J I,k B R J,k A S G,k D F R,k D G G,k B S R,k B S S,k D M S,k D M T,k D J I,k D K F,k A S Q,k A D K,k A R T,k D G S,k D F K,k A A R,k D F L,k A S B,k B B I,k D J T]),
  ([N M Q S,P B D G,N B J M,N G I Q,N I M Q],[k A L O,k B L M,k A L M,k D I Q,k B D R]), ([N E G L,N D M O,N O Q S,N I M Q,N B J K,N I K R,N I M O,P K M Q,P Q S T,N B J M,N G I Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B E R,k A J B,k A A F,k D G G,k B F L,k A A O,k A J S,k B I G,k A D D,k B R T,k B T M,k A R K,k B F A,k E O M,k D E L,k D I E,k D I K,k D S A,k D S B,k A E D,k B D K,k A T K,k B E E,k D G B,k E F G,k E F M,k B R J]),
  ([N M Q S,N E F K,P M Q R,P A B J,N G M Q,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B I L,k B L M,k B O K,k B F L,k D R T,k A A L,k A A O,k E G B,k B T M,k B T Q,k B T T,k B E S,k B K D,k E A Q,k B S K,k B M D,k D I M,k E B Q,k B A I,k D L O]), ([P K M Q,N B J K,N I M Q,N I M O,P Q S T,P M Q S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A O I,k D D O,k D E F,k D E L,k E K R,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k A O G,k A B I,k B A A,k D I D,k D S A,k A J T,k B L E,k B R T,k B T O,k B T T,k D A B,k D F R,k A D B,k A J D,k B L I,k D S D,k B F B,k B F F,k E A J,k E E M,k E E S,k A M T,k D F B,k B F D,k E E A,k D I L,k A E Q,k D K S,k A I A,k A E R,k E O O,k D L Q,k D M A,k B D T,k B M L,k D G F,k E I D,k A R M,k B O B,k D K Q]),
  ([P E G L,N D I L,N M R T,P Q S T,N K M Q,N O Q S,N E F M,N F M O,N F M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B A G,k D M E,k D O B,k A K A,k B J J,k A A F,k B F L,k A A L,k B M L,k B M R,k A J T,k B T O,k B E G,k B T T,k B F B,k E B E,k E G I,k B F D,k E B I,k E B J,k E L A,k B E I]), ([N B J K,P Q S T,N I M Q,P M O S,N I M O,P M Q R,N G M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A S G,k B J J,k D G G,k B F L,k D R T,k A A L,k A A O,k A J T,k B R T,k B T M,k B T O,k B T T,k D A A,k D A B,k D F R,k A I K,k B F B,k E O Q,k B E S,k E B E,k E E S,k E O R,k E A Q,k B F O,k B I O,k B K R,k B I D,k A G T,k E D L,k E E J,k D F T,k D F S,k A G S,k B M B,k B A I,k D A F,k A I F,k E L E,k D O A,k D M D,k B L R,k D O D,k A D J,k A D I,k A R R,k D G J,k E O S,k A D D,k A R K,k D G B,k B D K,k B D R,k D R D,k E J I]),
  ([N E G I,N M R T,P Q S T,N I M Q,N G I Q],[k A A B,k A A G,k A A J,k A A K,k A A Q,k B G O,k B G T,k B F L,k A A O,k E J I,k B T T,k E A L]), ([N K M Q,P Q S T,N I M Q,P B J K,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B O L,k A K A,k B J J,k B K L,k A A F,k A T D,k B F L,k D R T,k A A L,k A A O,k A B J,k D B L,k A J T,k B L E,k A M G,k B S D,k D B S,k B T O,k B T Q,k B T T,k A M F,k A A S,k D F G,k B F B,k D S E,k A F I,k E B E,k B O T,k B Q B,k E L E,k D D J,k A M K,k D S T,k D S J,k E Q A,k B L R,k D A I,k D O K,k D T A,k A S I,k A S M,k A S F,k D L T,k D O J,k D A K,k B M L,k B M R,k E G G,k B F D,k D B G,k D B I,k E L A,k B I R]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E L R,k E O K,k E O L,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k E M D,k A F M,k B L E,k B T O,k B T T,k D A A,k E B B,k E B L,k E D G,k E D J,k E O T,k E Q B,k D B O,k B J Q,k B J S,k D S A,k D S D,k A I T,k B G M,k B L I,k B L M,k B F D,k D A I,k D F B,k A O G,k E K R,k B L R,k D D F,k D S R,k E G E,k B M L,k B R J,k D L T,k E G M,k A S I,k B S J,k D F G]), ([P E G I,P L O Q,N F K M,N I M Q,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B K L,k B F L,k A A L,k A A O,k D A I,k A S I,k B A L,k D F G,k E F G,k D L O,k D S A,k D F R,k B S D]),
  ([P L O Q,N E G L,P R S T,N I M Q,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K J,k A K A,k B F L,k D R T,k B Q J,k A A L,k A A O,k B Q D,k A J T,k B T M,k B T T,k A I K,k E B Q,k B E S,k E Q E,k E A S,k B A I,k B G K,k B G O,k D S A,k E A L,k D B O,k D E M,k D F S,k D G G,k E J B,k D O G,k B B E]), ([N E G I,N E I L,P R S T,P O Q R,P O Q S,P K M Q,N I M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K J,k B G O,k B F L,k D R T,k B Q J,k A A L,k A A O,k B G I,k A F Q,k D S A,k B A I,k D R R,k B R T,k B T R,k B T T,k A M E,k D B O,k D E M,k E J T,k D S O,k E A L,k E B Q,k A M D,k A S G,k D F R,k D F S,k D G E,k D G G,k B E K,k B I S,k B S K,k B F M,k A F B,k A D G,k D I O,k A M B,k D E I,k A R Q,k A S L,k B I J,k D I A,k D F E,k E B A,k B Q I,k B T L,k D E R,k D F M,k B F R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J K M,N E F K,P A D E,N I M Q,P B D G,P E G M,P R S T,N G I M,P O Q R,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A T Q,k B D L,k B L L,k B L M,k A K J,k B J J,k A A F,k B F L,k A A L,k A A O,k A B E,k D B O,k E J T,k E K B,k A K L,k D E M,k B S T,k B T A,k B T B,k D F G,k D G B,k B L Q,k B F G,k E B Q,k B S S,k B K Q,k A B R,k D J Q,k D K B,k A M B,k D E I,k D I T,k B E J,k E B K,k B R B,k B T L,k D E R,k E F D,k B F R,k D Q J,k D Q L,k B E D,k B A T,k D G T,k D F F,k D F M]), ([N M O Q,N D G M,P E G M,P F I M,P R S T,N G I M,N G I K,P O Q R,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B E A,k A F O,k A K A,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k D M B,k D R G,k A J T,k A O S,k B T O,k B T R,k B T T,k D A B,k B R B,k B D F,k B R E,k B F B,k E B R,k E F D,k D R I,k B K S,k A S T,k E D T,k D F J,k E K Q,k B E D,k D Q J,k E A A,k D I T,k B S M]),
  ([N B J K,P O Q R,P R S T,P O Q S,P B D G,P A D E,N I M Q,P K M Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k B J J,k B K L,k B F L,k B Q J,k A A O,k A J T,k B T D,k B S T,k B T A,k B T B,k D F R,k B F B,k B F G,k E B Q,k A F M,k B F M,k D L O,k E B B,k B D L,k B A Q,k D G B,k E Q I,k D I E,k D I I,k E Q J,k A J S,k A Q G,k E K G,k A E E,k D F D,k D E B,k E E O,k B E F,k E F M,k D Q B,k A T I]), ([P M O Q,P O Q R,P B J K,P R S T,N G I M,P K M O,P O Q S,P F I M,P M Q R],[k A A A,k A A B,k A A J,k A A K,k A A Q,k A Q J,k E K G,k D E D,k B J J,k A A O,k D F D,k D D G,k A J A,k B T O,k E G M,k B L T,k B F J,k D T S]),
  ([N E G L,P K M Q,P R S T,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E Q F,k B J J,k B K L,k A A F,k B F L,k D R T,k B Q J,k A A L,k A A O,k B R J,k B R L,k A E T,k B R T,k B T O,k B T R,k B T T,k E Q G,k B F G,k D A I,k A D E,k A S I,k A D D,k D F G,k A R K,k E Q K,k B S B,k B J Q,k D S A,k E Q L,k B L I,k D S I,k E B K,k A B K,k B S F,k B R B,k E K Q,k B S M,k B L Q,k E A D]), ([P G L M,P K M Q,P M Q R,P F G L,P E G L],[k A A B,k A A J,k A A K,k A A Q,k B F L,k D S B,k A A O,k D B O,k B T T,k D F R,k E B Q,k D L Q]),
  ([P B J K,P K M Q,P R S T,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k A K J,k E Q M,k B J J,k B K L,k A A F,k B F L,k D R T,k B Q J,k A A O,k A F A,k B L E,k D B O,k B T O,k D A I,k D R A,k B J Q,k D S A,k D S D,k A J D,k A E J,k B F E,k A J B,k A E G,k A E I,k D S B,k A J Q,k B M F,k B M R,k B M S,k E G J,k E I I,k A B M,k D D G,k B S S,k E I R,k E K G,k D F G,k B O E,k A S J,k A S L,k D O I,k D A J]), ([N J K M,P L O R,P R S T,P M O Q,P K M O,N I M Q,P D G O,N B J K,P B D I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k A L G,k D I F,k B J K,k B K M,k D G J,k A A F,k D G G,k B F L,k D S A,k A A O,k D L E,k B E G,k B B B,k B G M,k B T O,k D A B,k D F R,k B O B,k B O E,k D S D,k D I J,k D R A,k E K G,k B F D,k E E O,k E I D,k D Q E,k A T J]),
  ([P K M Q,N I M Q,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q M,k E Q Q,k A A F,k B F L,k D R T,k B Q J,k A A L,k A A O,k A S G,k D G G,k A F A,k B L E,k B R T,k B T T,k D F R,k E B Q,k B F M,k D L O,k D L Q,k D L R,k A J O,k B D T,k B M F,k B M G,k B M I,k A D G,k D G I,k D F D,k A R Q,k A R M,k B M O,k E Q R,k D E I,k D E M,k E K A,k B O B,k B L Q,k B S S,k D L E,k D J Q]), ([N O Q R,N B J K,P K Q S,N K M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A K A,k A S G,k B J J,k D G G,k A G M,k B F L,k D R T,k B O B,k B Q S,k B R J,k A A L,k A A O,k A J T,k A G L,k A M R,k A B A,k A D A,k B R T,k B T O,k B T T,k D F R,k A E A,k B F B,k B F M,k A R S,k E B E,k D A S,k B K Q,k E G I,k B D I,k D G B,k A R M,k D K R,k D L F,k E D A,k D J R,k B S S]),
  ([P G O Q,N G I Q,N K M Q,N Q S T,N K R S,P O Q R,N B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A J F,k A K A,k B J J,k B K L,k B F L,k D R T,k A A L,k A A O,k A J T,k A B A,k B R T,k B T O,k B T T,k D A Q,k B F B,k E B D,k E B E,k A D Q,k B K R,k A D O,k E A K,k A R M,k E J A,k D G B,k B R L,k B D I,k E G I]), ([P M O Q,N B J K,N K M Q,P O Q R,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A O B,k B A B,k E Q D,k A K A,k A T R,k B J J,k D G G,k B F L,k D R T,k A A L,k A A O,k B Q R,k A J T,k D E M,k B R T,k B T M,k B T O,k B T T,k D A B,k D F R,k A Q K,k A I K,k B F B,k E B S,k B F M,k A Q Q,k B E S,k E B E,k A G T,k E A Q,k B I M,k B K Q,k A G S,k E E O,k B I B,k D F T,k E A K,k D A F,k D F S,k B A I,k D M D,k B L T,k A L S,k D R E,k E R A,k B O E,k E J A,k E K F,k B D M,k B L F,k D G B,k D M F,k A R K,k B A S,k A D D,k E I R,k D M E,k B M S,k A J R]),
  ([N B J K,N I M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E Q S,k A K A,k A S G,k B J J,k A A F,k A G M,k B F L,k D R T,k B Q J,k A A L,k A A O,k A J T,k A G L,k A O E,k A B A,k B R T,k B T M,k B T O,k B T R,k B T T,k D A B,k D F R,k A I K,k B F B,k B F O,k B E S,k E B E,k E B G,k A G T,k D A S,k E A F,k E A Q,k B I O,k B K R,k B Q F,k A G B,k A G R,k A I D,k B I D,k D F T,k D S M,k E Q T,k E E G,k E E Q,k D F S,k E R B,k B L G,k B A I,k A O A,k B M B,k B D A,k E B O,k B R B,k B S M,k D E G,k E F D,k D I T,k D J E,k A I G,k D Q I,k D Q K,k D O E,k B D S,k B A S,k B M A,k D F Q,k E G R,k D Q M,k A R K,k B M R,k D K O]), ([N B E G,P O Q R,P R S T,P B J K,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k B O L,k A K A,k B J J,k B K L,k B O I,k B O K,k A A F,k B F L,k D R T,k A A L,k A A O,k A B J,k A J T,k A T E,k A M G,k B S D,k D R Q,k B T O,k B T Q,k B T R,k B T T,k D A I,k D D G,k D F G,k A F F,k B F B,k A M Q,k A S I,k A S J,k A F E,k E B E,k B L G,k D R J,k A S O,k B K R,k B O E,k D A O,k D R B,k E K F,k D O L,k B L F,k B M S,k E I R,k B F E,k D S G,k D S K,k E A B,k A B K,k D D I,k D D L,k B J B,k B R B,k D B K]),
  ([N J O R,N A D E,N I R S,P I L R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J J,k B K L,k B F L,k A A O,k B T O,k B T R,k B T S,k D S L,k D T T,k E A B,k B K G,k B I A,k A E J,k B F E,k A M L,k D A I,k E G O,k A S I,k B M R,k A E G,k D T D]), ([P G I O,P O Q R,P B J K,P J O R,P R S T,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A B J,k A K A,k B J J,k A A F,k B F L,k D S F,k A A L,k A A O,k A J T,k A B K,k B T O,k B T Q,k B T T,k D D L,k B F B,k D S J,k B R B,k E B E,k D D I,k D B K,k B O T])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N M O Q,P J O R,P R S T,P J K M,P B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A B J,k A K A,k B J J,k A A F,k B F L,k A A L,k A A O,k A J T,k B T O,k B T Q,k B T T,k B F B,k B K A,k E B E,k A B O,k B O T,k D D L,k D B K,k B R B]), ([N E G I,N G I O,N K R S,N K M Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B G R,k A K A,k A E F,k B F L,k D R T,k A A L,k A A O,k A J T,k B G K,k B T T,k B F B,k B G G,k E B E,k E A K,k E G I,k E J A,k B R L]),
  ([P O Q R,N O R S,N K M Q,P B J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R E,k B O L,k A K A,k B J J,k B K L,k B O I,k A A F,k B F L,k D R T,k A A L,k A A O,k A B J,k A J T,k B R B,k A M G,k B S D,k D R Q,k B T O,k B T Q,k B T R,k B T T,k D B K,k D D G,k D F G,k A F F,k B F B,k B K F,k A F E,k E B E,k E R G,k E R I,k A S O,k B K Q,k E R J,k D D I,k D A O,k E A K,k D A I,k A S I,k A S J,k D O L,k D B E,k B M S,k B O E,k E I R,k E K F,k B F E,k B L F,k D S K]), ([N I M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E Q S,k E R D,k A K A,k B J J,k B K L,k B O K,k A A F,k B B T,k B F L,k D R T,k B Q J,k A A L,k A A O,k B J R,k A J T,k B O R,k A B T,k B T O,k B T S,k B T T,k D A A,k A M G,k B S D,k D B S,k D A M,k B F B,k D D G,k D F G,k A F E,k E B E,k A M Q,k A S O,k B K R,k B L G,k D A O,k E D D,k A L B,k E R F,k E R I,k A Q G,k E L F,k E R K,k B O B,k B Q M,k D O M,k D T I,k A S J,k E R J,k D A I]),
  ([N K M Q,P I M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k A K K,k A K A,k B J J,k B F L,k A A L,k A A O,k A K M,k A J T,k B T O,k B T T,k B F B,k E B E]), ([P J K M,N O S T,P I M Q,N K R S,N Q S T,P M O R,P B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E R M,k D B K,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k B S B,k D B O,k D B Q,k A M S,k A J T,k B L E,k B T O,k B T S,k B T T,k D F G,k B R E,k A R D,k B F B,k B K G,k D T G,k D T L,k D T M,k A F J,k B K Q,k A K I,k E A K,k B G M,k E I O,k D A I,k B M K,k A S I,k D O R]),
  ([N D E G,P I L O,N K R S,P D E I,N O S T,P G O Q,N I K Q,P L O Q,N A D E],[k A A A,k A A J,k A A M,k A A Q,k A S I,k A S J,k A K E,k D O I,k B O S,k D A J,k A F J,k E I Q,k D O S,k B M Q]), ([N O Q R,N K R S,P B J K,P I M Q,N Q S T,P M O R,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A R F,k B O D,k B R K,k B O Q,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k A R G,k A F G,k A J T,k B L E,k B T O,k B T S,k B T T,k B R D,k E R O,k B F B,k D T G,k B I T,k D L S,k D S D,k E K E,k B F D,k E B G,k E G E,k B S G,k D F G,k A S L,k E R Q,k D A I,k B G G,k B G M,k E A K,k E I S]),
  ([N K R S,P M O R,P B J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k B O Q,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A O,k A R I,k A B M,k A J T,k B L E,k B T O,k B T T,k E R R,k E A J,k A Q I,k E B L,k E I B,k B F F,k B R G,k E I E,k E I K,k E I T,k B M F,k B S S,k E A K,k D L M,k D F G,k B G G,k A S I,k D A I]), ([P M O R,P B J K,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E R S,k B J J,k A A O,k A R I,k D D G,k B T O,k E K K,k E G K,k A M J,k B F F,k D S Q]),
  ([P B J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E R T,k B K L,k A A F,k B F L,k A A O,k A R I,k A Q B,k B R B,k B T R,k A Q A,k E L G,k D S L,k A Q F,k A O Q,k B R E,k B R G,k E G L,k E G Q,k E I F,k D D G,k D D L,k A O L,k A B K,k A M I]), ([N M O R,P F K R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k A K A,k B J J,k B K L,k A A F,k B F L,k A A L,k A A O,k A R I,k A S G,k A J T,k A Q B,k B M G,k B R B,k A G S,k A B A,k B R T,k B T O,k B T R,k B T T,k D A B,k A Q A,k E L G,k B F B,k D S L,k E D Q,k E E T,k E F D,k A Q F,k D G A,k E J S,k A I B,k A O Q,k B R E,k E B L,k E G Q,k E G S,k D K J,k B S M,k D S M,k A R K,k D I T,k D J D,k B D F,k B G G,k D G R,k D J A,k D A I,k B E D,k E F Q,k D Q J,k B A Q]),
  ([P O Q R,N K R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k E Q D,k E R L,k E S A,k A K A,k B J J,k B K L,k A A F,k B F L,k A A O,k A S G,k D G G,k A J T,k A B A,k B R T,k B T O,k B T T,k D A B,k D F R,k B B B,k B F B,k E A J,k B F T,k D G A,k A G B,k E S B,k E E G,k A Q I,k D R S,k E B L,k B R G,k B B Q,k E I K,k E I T,k E I E,k B S S,k E A K,k B M F,k D K A,k B D F,k D K J,k A B F,k A R K,k D G R,k D J M,k B E A,k E G A,k E B A,k A T L]), ([P M Q R,N K R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S D,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k A R I,k D R M,k A S G,k D G G,k B O B,k B R J,k A J T,k B L E,k A O F,k B R T,k B T O,k B T T,k A R F,k A F D,k B F B,k E A J,k E B L,k A R G,k A D G,k E B G,k A G F,k B F F,k B R D,k A R Q,k E I J,k E I S,k B S S,k E A K,k D J O,k D K A,k B G G,k E F F,k D L D,k D A I,k A R M,k B A L,k D G F,k D L M,k B D T]),
  ([N G I K,P G M Q,N I K Q,N B J K,N B J R,N K R S,P L M Q],[k A A B,k A A G,k A A J,k A A K,k A A Q,k B L D,k E F E,k A A F,k D G G,k B F L,k D R T,k A A O,k B D T,k B L E,k A D A,k B R T,k B T S,k D G I,k D T O,k A R L,k A D R,k D L B,k A R Q,k D J O]), ([N K R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S D,k E S E,k A K A,k B J J,k A A F,k B F L,k D R T,k A A O,k A R I,k A S G,k D G G,k B Q S,k B O A,k B R E,k A J T,k B L E,k A B A,k B R T,k B T O,k B T S,k B T T,k D F R,k A R B,k A R F,k B B B,k B F B,k D T G,k B F T,k A R D,k A R G,k D M R,k D T M,k B R D,k E L S,k E M B,k A I D,k E B G,k E D A,k B S S,k D J L,k D K D,k E S F,k E A K,k E I O,k E I S,k B M K,k B D K,k D L G,k D F Q,k A R K])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P L O Q,P M O R,N B F G,N E G M,N A J K,P D L M,N F I M,N D E L,N D G I,N G I Q,N F K Q,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k D K T,k D L A,k B A F,k D M S,k A K A,k A D L,k A G O,k A O R,k A A D,k A S Q,k A J T,k A R T,k B B M,k D G O,k D G S,k D T K,k D F K,k B A O,k D F E]), ([P M O R,N B F G,N D G M,N E G M,N A J K,P D L M,N F I M,N D E L,N D G I,N G I Q,N F K Q,N E F K,N F K R],[k A A A,k A A G,k A A J,k A A K,k A A M,k E S I,k D Q F,k B D E,k A D L,k A G Q,k B R J,k E B T,k B B Q,k E I E,k B B G,k B E A,k D G M,k E B A]),
  ([P G I K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S G,k A I I,k A F L,k A A F,k A G M,k B F L,k A A O,k A R I,k D G E,k D G G,k A F K,k A G L,k A B A,k B R T,k B T R,k B T T,k D A B,k D F R,k E K K,k A D A,k B B B,k D G A,k D S M,k E D Q,k E E O,k A E A,k A I E,k D Q D,k A R S,k D M R,k D B D,k B R E,k B R G,k A L L,k D L L,k E B L,k E G L,k E G S,k E J D,k E J Q,k B T K,k E A O,k B E Q,k B M J,k D K J,k A R K,k D G B,k A E B,k B E D,k D Q A,k E S J,k B R B,k D E R,k E J S,k D S F,k B D O]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E Q D,k E R L,k E S A,k E S G,k E S K,k A K A,k B J J,k B K L,k A A F,k A G M,k B F L,k A A O,k A R I,k E R M,k A S G,k D G G,k A J T,k A G L,k A B A,k B R T,k B T O,k B T R,k B T S,k B T T,k D A B,k D F R,k E K K,k A D A,k B B B,k B G G,k B F B,k D S L,k E A J,k E D Q,k E E O,k A T B,k A E A,k D A I,k D E B,k D G A,k D T L,k E B G,k A I E,k D Q D,k A R S,k B K Q,k A I R,k D M R,k D B D,k B M A,k B R E,k B R G,k A L J,k D L L,k D Q G,k E B L,k E F L,k E G L,k E G Q,k E I K,k E J Q,k A D S,k B B Q,k B A Q,k B T K,k B S S,k B M J,k A K G,k D Q A,k A B R,k D K J,k D L M,k B E D,k A R K,k A S I,k B A L,k D G R,k D I E,k D J B,k E F F,k D F K,k D J D,k A M A,k B R J,k A A R,k B K T,k D E I,k A S D,k D E R,k B D B,k B M T,k D J S,k D K E,k B B G,k D F L]),
  ([N G I K,P O Q T,P L O R,P G L O,N I K O],[k A A A,k A A B,k A A J,k A A K,k A A Q,k E S L,k E F I,k B K S,k A K A,k B J J,k B F L,k A A O,k E K M,k A J T,k B T O,k D A A,k B F B,k E D I]), ([N B J K,N E F K,N F K M,P D L M,P O Q T,P L O R,N G I O,N F G L,N L O Q,P G I K,P B D G],[k A A B,k A A G,k A A J,k A A K,k E S L,k B A E,k D G B,k D G E,k D G G,k B F L,k A A D,k B D M,k A S E,k B B D,k B T T,k D A A,k E J L,k D Q E,k E A K,k E D E,k B Q G,k D L I,k B S A,k A R T,k D I B]),
  ([P B J K,P O Q T,P L O R,N G I O,N E G L,N F G L,P E L M,P K M Q,P K R S,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k B S I,k B K L,k A T D,k B F L,k D J K,k A A O,k B R R,k A A S,k A B D,k D F G,k D B O,k A S E,k D B B,k A S I,k D K M,k D A I,k A S Q,k B G R,k D Q R,k E J L,k D B F]), ([N F I M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k A K A,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k B J A,k B R S,k A J T,k B L E,k A O D,k A B A,k B R T,k B T O,k B T T,k D A A,k D D T,k A G F,k B F B,k B F F,k B F G,k B F I,k E D B,k A E J,k B F D,k A F T,k E B F,k E G K,k E I E,k E R M,k A L I,k E J E,k E I D,k B E L,k B J E,k B M F,k B R A,k E A M,k B R M,k B G A,k D L M,k D B A,k B I I,k E A T,k E S M,k A D M,k E A K,k A R K,k B Q G,k E S Q,k D F R,k E S O]),
  ([N D G I,P L O R,N B J K,N G K R,N I M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k B D L,k B F L,k D R T,k A A L,k A A O,k B R S,k D S A,k B D J,k B T T,k D A A,k D F R,k A L D,k E A L,k E A M,k B Q L,k B D M,k E D M,k A L F,k B F M,k D E I]), ([N F K M,P B D I,N B J K,P D G Q,P F I M,P O Q T,N I M O,P E G I],[k A A B,k A A J,k A A K,k A A M,k A A Q,k E S L,k B F L,k A A O,k B O F,k B R S,k D A A,k D F R,k B F M,k D L O,k B L I,k D E I,k E L D,k D I F,k E D K,k D L K]),
  ([P I L O,P D G Q,N B J K,P O Q T,P F I M,N I M O,P E G I,P L O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k E S L,k D D R,k E G T,k A K A,k B K L,k D G G,k B F L,k A A L,k D R L,k A A O,k A I J,k D A I,k A D G,k B R T,k B T T,k D A A,k A J G,k A R Q,k B A K,k E S T,k D R F,k E B O,k E D M,k B M B,k E L D]), ([P L O R,P O Q T,N B J K,P F I M,N I M O,P G I K,N G K R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k A T R,k A F L,k A A F,k B F L,k D R T,k A A L,k A A O,k B R R,k E F T,k A F K,k B L E,k A B A,k B R T,k B T T,k D A A,k D F R,k D G A,k E B L,k E S S,k D G B,k A B B,k A R O,k A T E,k A T G,k E T A,k A E S,k B B O,k D F T,k E B I,k B A R,k B R I,k D L R,k E D M]),
  ([N L O R,P G I K,N B J K,P M O R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k A O T,k E S R,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k B O F,k B R M,k B R I,k B L E,k B R T,k D A A,k D F R,k D E E,k E D K,k E D M,k B F M,k D L R,k D E J,k A D G,k D S A,k A R Q,k B D K,k D I F,k D G B,k D L K,k A R O]), ([P G I K,N B J K,N G K R,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k E T D,k A I I,k A T R,k A T T,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k B J A,k B R R,k B R S,k E F T,k A M O,k B L E,k B R T,k B T T,k D A A,k D F R,k D D T,k A J K,k E B K,k E B L,k E T B,k E S S,k B M E,k D G B,k E B R,k A B B,k A R K,k A T G,k A D D,k A E S,k D M A,k D F T,k B M M,k E I D,k B A R,k D L R,k D R K,k E D M,k B R I]),
  ([N B J K,N I K R,P M O R,N G K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k E T E,k A K F,k B K L,k A A F,k D G G,k B F L,k D R T,k A A L,k A A O,k B R O,k B R R,k B R S,k B G J,k E F K,k B L E,k A J J,k A K Q,k B R T,k B T M,k B T T,k D F R,k E F J,k D A I,k A I L,k B K Q,k B K R,k E B K,k B E T,k B A M,k E B O,k B L I,k E Q O,k D L R,k D E I,k A J M,k B D T,k A D G,k D I L,k D S D,k D G I,k A R Q,k A T M,k A R O,k E I D,k E S T,k B M M]), ([N M R S,P O Q T,N I M O],[k A A B,k A A G,k A A J,k A A K,k A A Q,k E S L,k B F L,k A A O,k B Q L,k E L D,k B T T,k B L I,k E A L])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P O Q T,P B J K,N I M O,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T G,k B J J,k B K L,k A A F,k B F L,k D R T,k A A L,k A A O,k B O F,k B R O,k B R S,k B L E,k A O K,k D B R,k B T O,k D A A,k A G E,k A O J,k B J Q,k D S A,k D S D,k E D K,k D A E,k B G M,k B L I,k B F E,k A E I,k D A I,k D D M,k E G J,k B S I,k D F G,k A S K,k A S L,k D Q T,k D I R]), ([P M R S,N A D E,P D E I,N D J K,P B J K,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k B K L,k B F L,k A A L,k A A O,k B O F,k B R R,k D B R,k B T T,k D A A,k D K L,k D S A,k E B L,k E D K,k B G O,k D Q T,k D A I,k A S K]),
  ([P K R S,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k A K A,k B J J,k B K L,k A A F,k A T D,k B F L,k D R T,k A A L,k A A O,k B J A,k B R S,k A J T,k B L E,k A O D,k A B A,k B T M,k B T O,k B T T,k D A A,k D F O,k D D T,k A I K,k B F B,k E B K,k B E S,k E D I,k E A R,k E D F,k E T F,k E T I,k B M E,k D B T,k D S F,k B L S,k D R O,k E B M,k E G M,k B S I,k D B B,k A A S,k D F G,k A S F,k A S M,k E T J,k B Q L,k B R I,k D A R,k E A L,k D B G,k B G M,k B B O,k D A I,k E I D,k A S I,k B M M,k D L T]), ([P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E S R,k E T K,k A K A,k B J J,k B F L,k A A L,k A A O,k B Q G,k A J T,k B T O,k B T T,k A K O,k B F B,k E A K,k E B K,k E A L,k E B E,k B L K,k B K Q,k E K L]),
  ([P G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k A A F,k B F L,k D R T,k D S A,k A A L,k A A O,k B R O,k A Q B,k B T R,k D A A,k B R I,k D S O,k D B R,k E D M,k E I A,k D F R,k B G L,k D L O]), ([P E G I,N B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k E T M,k A K A,k B J J,k B K L,k A A F,k D G G,k B F L,k A A L,k A A O,k B Q O,k B R O,k B R Q,k A J T,k D A I,k A Q B,k B E M,k B M G,k B R T,k B T O,k B T R,k D A A,k D F R,k D R E,k B R I,k B F B,k A O K,k E D M,k A O J,k D L Q,k E D I,k A D D,k B A M,k A R K,k A I S,k E F J,k E F O,k E F S,k D G B,k D G D,k D S M,k A L R,k E G R,k A L Q,k E D O,k E D E,k D M B,k D L J,k D G L,k A S A]),
  ([N B J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k E T M,k E T O,k A K A,k A A F,k D G G,k B F L,k A A O,k B R O,k B R R,k A E F,k A T F,k B A J,k B G O,k B G Q,k A J T,k A Q B,k B E M,k B R T,k B T T,k D A A,k A B B,k E R M,k B F B,k B G G,k B R I,k E B L,k D G B,k D G E,k A L Q,k E D E,k D L J,k D Q S,k A S A,k A S R,k D G S,k D I G,k D F E,k B T I,k D F K]), ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E S L,k E T L,k E T M,k E T Q,k A K A,k B K L,k A A F,k A T D,k B F L,k D R T,k A A L,k A A O,k B R O,k A J T,k A Q B,k B J F,k B K J,k B M G,k A B A,k B T M,k D A A,k A I K,k B R I,k D A E,k D A Q,k B E S,k A O K,k D B R,k A F R,k A O J,k D S B,k A E G,k A S S,k B B K,k A A T,k E F O,k E F R,k A L R,k B S I,k B T F,k A L Q,k D F G,k D K M,k E D E,k A S I,k A S R,k D A I,k D Q S])
]

private def rupSteps : StepTree := .node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P Q R S] := ⟨P Q R S, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [N E J R,N D E F] := by by_contra hne; exact p11 ⟨(by cases hv : fn 3 7 13 <;> first | rfl | exact absurd ⟨N E J R, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [P E J R] := ⟨P E J R, List.Mem.head _, p12⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.main

end OMACombCase2


namespace OMACombCase3


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,true)],[(893,false),(564,false)],[(893,false)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1a6b874a043b699601fb8730907b6bee2c1000372e84120383fb6ea241202f83b6d9601b6d874a0400ecba98042e43fb2e601bac875a042a828c02e9940107f0ecb6580425508601cbd876a04a482e990a014b72990e410eca65804000cba94042b2e721d6810b96428042e550a017642109041cc2d5086010eca958041f42802865cea02c10b97328072e7b5ec1cb9d87b043fb2d601fd8730907b2bf62c1000361d881d765439075d884241765d83b041f42550c201d8321090418c19819c1a32ea0c24107b06896a832a041e01a42e5886010750018c3b6a560106efeda809043fb72e0100b28d00b870304e0cb874804f02ebfb62810feda980403fb6d81dbfba9a04036ea40103fb5cc241fedb709072bb5da810edba98043fb2a60100dba8707b2ff62c1db873090432e1da010082cc34e4137567de06106001d950c2410074301042550ca010b54328076a1cc24195a874a042ea1d20196a874a0402ea54810cba958043aea5601baedc8a042590ca01dc87309040190c0c1bac876a065721d281b5c874a042e98ca010edc958043b72d601dcba809058c6a02c1963a80b042e58c6010c9631806e721da81c9d876a043b2e5601ed87309072ebb62c1 0x1064032a75dac1dca962907f5d95241765d31b05d974cac112800fd87507fb4c42415baebf62c15916135c00edca58041c43fb72a0100cba9207fb61ce41cba8739045804f8259086011601620fba9580458803721d41c87dc3b07f721ce41dc765490770c84241ebfdcaa06a5b0cac10feb958043d6e7b61a81b9ec76a047fed320907f4c84241c87ed3b07b1ff4ec1bafec8a040c86d32b061934cac1a5c864a040008730304021cc1411250ca87480596a1d28112612b0bc444b00321ccc10edc858040372a141b9edc8a0449a17259281383ae596010feba98043d8032ea4010f900cb985071d950e41cb87309043b71da010eb874807f71cc241ebfdc8a040a9c876a043b72a601343fb716010fedc9804712800eda85042e42e83ee996010bc0f800db985043f2ea6010e3cbfed8a042cc0120c5d874a0432590a010c54218041d400b606f0edcb980432e59601062cbed76a0450e30e60e70dba958043edd0fa0edb95806e761da81002f018edd950e4106cb7421090432d90a015432e9960128036a1c0107000eda7504f0cccadb76a041f80dba643906992dcec1a6db74a0429fb6dcc241003b61d201cad876a07fb60c2410ca64280699360ec1) (cond (Nat.blt j 3) 0x44cc8c46807ec6f86f44adc0cb6218047f44e7fb6a0e41321a80b045cc02e594011b7173f83210906db68ca81edaf83b04000d8737046c0612200fedc40469827818018c6f001f21f00b41f31f41fa06d2290751b006f06e1b1071070073076078cbafd8b041e761ff8ec1079002bc03b661412c21ec1ef1f00692251ac2231ad2210186ea1f6cec11bd0605418456ca78b0633000e700c87350720c8424128294d3c3911515597486e99765b32b06a12ccac1586c003b6a50195ca84a05765a0ed9658047c3276dda81683258860196db72a04012e00dc8730403b7210100036a1dc107800dca870403729dc1c87db3b042836cc84241a86b32b04fdba87390772a1ce41eda873906a1edcec1a87b32b0468c036ea48100ca86404490261c86011780ca621807fb6dce41fedb309069b6dca81721b30b0400a31a91a706b0ba9518046a46a86ac1ac02594481442d45a85bf72ea0e4100ed8750458d92a0ca81ed765490458b176992815b2eb5dac1cb9d76b043f2a56010ba6218043f2e560100fca85072ffb6a81c87fe3b0769b8cac1fe321090405c6b8a12500ca9520403b2a141065fec873907b4c842411260fec9580419ad7259281c9ed86a06d7219281 (cond (Nat.blt j 4) 0x10fe0feca88046cc3fa9da013372e9ce41135184f69d34cac10a30a695ba74a0428c9b04c61974cac1cb9d86b04017aca7ed3b069d3b4ec10fec858061729d2810124d4544cc00ec874804ab0ab4abc325486011c2c09ac03fb6d012341a31021272a33df444bc00fcb7680448c81c02b106923dd87ed3b041d44ac013c20795ba84a0656e8ca8195b874a04800cb871045983b2dda01071006d0a0032ea12010cba76806a134cac1160161ba7ed3b06e9ff4ec1c9eba8a07b3eea2810fd00f297603f06a03c432e546010e61c2ac3f5875912312412613b68199bc9ea86a061ae8ca81cbfea8a076a1952410cb86580407ee5b4cac17c4cc02791f7277223144cea574cac1c96d32b07b3f6a6812401051872000b800a9857047fc2e072731f12711fd584b403f60d41ec8fd3b07b27f62c196c832a043b25960103b2ff6ac1cb9ed8b043945c4d0750e7c9ea76a046c9ed76a043ac3b03b848ea1fb4ec1ea7fd3b043faa16010003b5cd41fed7409042f21975d2c1a86d32b042ea1960102a5b4cac196ba32a043db2ebb4ec1003f5085cc2c1521730b05885cc2c11a50a54218046bc4e82610860109652180426188601548a08a48ac8b0b00da87306a761da81 0x116000da87504ce402a1ccc100a873506a1f60ec1a87da3b045b6a1f70ec100edba504036e1dc1da76549044c04c44cb6a0c8641da32109045ec7eb6dd952412b32be131132133765c32b048dc2b48b01f87c090ecba88042f02f432ea1a0100cba82042f36e9d02410e51ba1fb1fc0ec8658061b2cca81ecbfd3b041e428c284290006c1b61f70f61f800fdc350403b261410ee0640600e9621804d0b9521804b228b9ca76a05807bca7fd3b0461f31ef1ed105b81b7aff2a2810ba0eb865804022c1e8a95c32b04c84006d00feca60450fea84804032f0670e41a9001fc286a130cac1b87fd3b06e1fb4ec100dca82047067dcb9549041a1000a7425050da72109045921ee8ca8187ca32a043a9226e003b72e201228b84c32b06e1b0cac1b95c32b0657ae1281e9fb86a043fa54a01006c6e5b0cac11c2fc7cc88038182fb264688dca7409043b29da01007903ee596012a1b9fec8a046ae5b28ca811edecafd3b044aee7b2a281031d34cac106b0b10eba848041842c47e61971d2c13c3b721a0117f14bb832781a30b11e61250f5b5ca84a04b909ac1dc1e02800b9ca86a046884886845fc007f0a01f000cb952041c058c3cc59401712760e127c4c03fb6901))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x7b61cc641642730b05951cc6c1427310a05b09541080432994a01641730b069b21d28192a641a0432484201c9d652a07b5950e4100eda65072ffb5a8106d0cb652804036e9941db654390402f10fed86804e9f61950e412e127ae9cc64128022a2283a622d001fc5a42bc32ea16011be0a03b8482853da84309045cc29d951cc2c107809865080426194a01165098540805341949cc6c1a85d74b054da842190425484201742d31b04189395c842a048b1323f5058961605c9a95006dc32e552010cb9508045883e802dd94c13aa009650204894edc8e87e06b81c0ea36a1cc6410701bfda873290595c84281657310a0769d946413a0065da87219044cc1508420100987240402e9ccc1642731b042608420109864280471ea072304c76a190e4130d12e096430804e237247e727fb628196c874a043f25960100da87a7b6cc42413611b3742b31b047ac6d06d65b6dd2812ad0160680cba828041804b6a1b5d2c1a82d31b076dd08641ed74219048ab23fb5e81cbfed7a043f21960186cb74a04000321030400c84141743210905d4c842417632109075cc84241096532804261cca01654732b0426150a0133913c00dba8004036ea0810ba8768046aff6a1ce41 (cond (Nat.blt j 7) 0x1654db3b04b991b0bbc491976dd28112402ea1cc641fda731904dc83f6996013ba6c03352783e406b3704730a92233b907b144d11981fc60e43e90e13ebfb87319069cee06c1449004e01a4db51c91c0ed943323e1bad876a0429518823e53b7070641d02f43800a6d874a04f80f5976c036dcc81245b87321905ccae06c12bfb6e064100d129501cdb78021c40c1a63d81b07fb60424102e1cc4241731b80b0436e1d201fedb8090400073215043803fc2f4036f5cecd90660076321043f418518d0e419c2b4fd830aa0a80720a0caed86a040d87310904021cc541fed7319061cf6c6c14280ca632804942800edb850403b6dd41fedb1090436e1da01871b10b05d0ac42c1642710b04dece840378dba631904dfd098c428100cec1c002a1d8813264291b936f400369cc8120ce83b61da010fed848041a4cf0fbf61cc8641d84321904ff0ca0942100eba85041d019fae1cc64106e0700033ec369ed732190490e114ff4a07138f45d181b9c69b00fb4894036e5941ed8732904e1a569cca8192a731a04fe01b15701a56697640ba73219041e801d0c8410b93f50770c954280425508201009542404ce003259501c9d875a072769968106323200db737053429 0x43a400d2ac4803fb5da010fb0f21b2003b0db84843e46c4dc13b43f0dc85844f82e994a013ecda6543904cf43fb69a0100372ea60146a4200cba928053b8ead1d0fe52f909ccc84f819f721cc64132c3af333dc87329061f2e8e810074311050c9cc6c1632731b043dc298cac694261506011670642108046c401d08441dc872190458058cc3f11ccf85cc4bc4a0498ef538938256a1ca814250bf0964208052ec3a03cc4bcc0f24210ed0074101044afb61c424192a871a043d43d83dc3e43e03e85943f03ec03ec0fd3f04a522b4a822d3ee112eb6e550e411a10ff0543108048c45980712d12f83ef6e190e412720019818c029d0c4100ba73104ba002e90c412f10d2bd6da85439043e404b02fe1528cbf4036e9dc11a413e16126a134160064310804da8e832dfb4ec11a516400c881e7fb6d0e41340372dc41a86db4b044d432a1960195cb74a06196dd2c11334b4c9db86a04ef8000c8764040321d1010e90794d02b707c2e12e907e1710ab067163232121123192888b12b43ecae4bbf72e1ce414af06347400cb86604bdbfb6cc6413e412b00b7647044acaf8edc00096541051e429c2a128d0d83b460b00ea0e80e006200ed864042c43b594a01377)) (cond (Nat.blt j 9) 0x14ff16f012a12a50e14f4ea01992a85c85cc6ec7fee7fb62815620ab0feda78047fcadd590fa03a36e7b62c12f7479141982a85c45c8ff48d87d369d08641086815c47954b86e029cfd878129c7894f87b48e40095d15cd4f50e001eb23a1342e61f644ba0fc8fe0fd40231172da73219076dcc864107f0fed74804029d0d4100b7435075d950a41525d743219047a559c2610ca01d764219047b08ba8ed7b04647c23c2f61fc864a73b076a10c64196cb74a042590c60100fa875691e71000ba8738055814a90940dcba87904700ba8640538c0dcb9649065ae9d2814bacbaed7b0401bd4bf0fba868043fb29a01bafed7a072a3b5ec12aa2a13ba0031f300d8732044ccec00008743604195f452a8cfc4b0eb85854944e47c4ec03c86bcec92d81c078fb61c864114ae6e575d2c1edb8739043fb6e60100337a4f63b3a96d74b04ec12d8eb4052a42652b96a872a04e95a0ba6508054b92cc258842011741a23a90c5210807b60c42413aa62a831a04eaf17698a81eda64390403254b965d874a072f61d281cbad87b054cd0d53f93fcd0fed658043fb2d201434ecba81907b2ea02410faed63219042e86e42e9cca010c9632805cc6a02c10c542080658ea06c1 (cond (Nat.blt j 10) 0x42e54ca0101e43e4bb3fe43d3ff5fa1f14f652762357a57b5280dba658055a55cd5d15d455345a35a50b9540804ae1951c42c159cca1c6c11af1b1015e43e372ea06416235765380cb6438046d1d90c86411bb0087313046e57b5d950c641f765439044cbeda9a04b52a0edb948054b40533edaf76b0478c03698c81732a81b043d18caa06c12a80cb6328047c47e06f1cea04281b63d81b0468000eda768054e06732d81b041c85f652e9ce81008310304250c42010039c5d83a404ee1b64231b81e51a127d5b95e327e23b5691e81e74e357606900b9654048b139371d0864120a816e48cca891f47b08a09f48f869c8fc1f83b29971d2c10ec0edca6805098c953d0cb196e9d2815331f600dcb67072fb69a81554d56ecfda6a0405b44af4b000cba85057ad4a2e171d2c100edcb6043b6e16015a200dba67047bd24ea5394ac107f07e838071f243dbaed86a0403fb2d014b00038f6e1cc641fdc7319056bd2cd2b52d401f40ba0eb652804bc2eb721a81baec86a04846d4a91baff71a811003eb00dca67042eb71950e411631ef2250ec65280772190e4100ec86404000dcba504ff8fff2eb722c15a80ad4fb1e90b3163fd87319054c54886cb7298c641 0x15bf1be0b2bafdc8a0428b21b5d2c1432710b042a01a194a1c6c1004b32e75d6c1528626198f729b5d2c162d00019509c12459968175f90a7102cde77699086416ac0ba643804067d6a763a07a5548948c02e9950100ba644043b2e520107b00ba940041c41801c1f01aa96dceba8c87b0402ea1cc1ba8fd7b044caea371ec1443eea520157a53f060673eb8fd7b06ea31dac107062e06f654b73b04ddbaff5da81b86c73b0403ad950194a863a041bd2064063015ae56a1ce815e30716a2595f0766a67462706864a873a06a7219681c8ed76a04a53e0bf0fba648055b6ebb5da81001dc010c84c1098643805ac8642190590a1c6c126e3addc87109048d4063e5685fb6dc56ab9ed76a05133828189c654c73b04751300943240652a1ce81b94c73b043aea52010feb948053dc02fb5d959a714f404a04a10b7179dc73219045e4aa35d948641dc6521906e7f5da814ea0fb954806e72996816246260eca94807b3f5da8194a872a043b194e01094210805376542190771908641095320804bb03b190e0176432090589552a1ce81654873b06d531cec1854c73b042e950a01b9c865a043ad50a01baec65a0723f5da81523ebfc85a0400b9653804189d94c8641)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10694ce9c91273f42a206515ac818bb3ea168154ca73a043b150a01007db2faa168154ba73a0432d50a01003f950ed5c71f2cb4ed3b053d656e9ce8116900cb940043254ca010fec94804cc93d006a40a894ba62a04590032e9cc149aa95dca621905d2cdb804ed5a36234611661244656ad12a0f528b3044e8403b25520195ca73a04022343f2c2d000edcb48050c18dee171cec100ba856051297f10e84fc3f5a9848ea571cec10ed546210a058982d084201da8621904c00b432406d3218a81438b4ca73a042a7b2bf5ec1433002f42c42f82fdb8b2bf5da810c39038c2c82d02d96e860eca85804fc0a2403af0eb23da54c73b06e72a16815aaca8d76b04000eba84043aea16010eb8548061529cec100032ea0c11326fc1346b6235175060006542304d988840259088166d66e2ed0ba942804cc461a3068cba8719045e41a43b72da015e2125b65c74b041a493e000eb864055136016e01bc1fd8c44b846b86e2703b57882d97dc3f97902eb71cc4241864c73b0400e8c743219045b83b71d201b86c74b04035d514100d764506d975d2c100fdc7504b5ed6e6141a96d4498183b23f5ec10eb6538044a42d4298708ec8e9d6ec600fdc73f806d002e994e01 0x17226fa18dfde90fc4480fc0ffc8e08a1e9dde407a27673613e633e3fe3aa23700680273776636066a33d6ff01bfc03729941cadb86a0599c8b1e888b5e90fe888c00621bba74321906dd0c86412603b200d43230458d0cb6c6c17c18458c32e9d2010f43f53a765b17b3ee6e43b23b11b53f725de5deee1b5d2c115a89baccdcf96e9b5d2c163f0f3db6420905bd818cf89dd46a5ddc5e9de43edded4ff6e1c42410fb0002ea1c41232e3f5ec126c53b7732c000edb3504dacdb0036dcc01325732b10b0403594d011711a002ea35d2c1dba87190432a10e01480ecbfd7b04595972dd28168017a098730804261cc60143023f760007321107f5cc864100d7323056d17ad8a3fb4c86416b41fd00fda75047fc2a10c156543219045e82d088449426150e010b954380402550d011230b53b613c3f737353f22b3b83c6bc6c06141f772a1c6412d0ca1c6c10ba843804067f10022a6a01ac0cb653804e8059c2e84e0a0b901b804c4765ca74a071975d2c106e00dcb65041c1b832a35d2c165ba84a0401bb12d0b31600c4c42c800ae26b13f0b2130da87109042c007340065435058f5bc04c59529cec113b63e52d0985328043f8292a3f5da81a8ed76a0571b75b4) (cond (Nat.blt j 14) 0x11d0e8fb91c805627ab13600eca8404032a1c4176a37127f0ec8548053802ccac82b6172dce8103b2bddac143346b4764bd1f80b0425376bafd76a044b0a85ca73a04fa5fb8a4635b0da85219043b214a0101fb0cb42a12e07cdfa1080b95fa8390dc5cf861241b13e6098620805fab6e988241150f96a84c83c92e253298a811ea1e900e4204b53f50a73fc3f06af0e01ef73a1ad19fa0b85f98db6a36dda813e17e6ba8d76b050e96984b83d10fe57298a810fbdba621904007c5b70f10f295cb73a043f8a81dd9cdc07ee6e96ea73314684c89b090f8fe52b8fd4fa4df9cf9dd40610e10e8ed9d34977407f4c02a58cc173c7344ac2736692723b93f63e10ed865805f81ef51b9efccd000096531040254c9014384d0cd0d4ec5c9447bb2fc7b91ab1e100ca654046a432950a011b91ba00a0711b515290acc6a06b99fc69c89c699dec6e003b1950176b1b80b572c54cb73a076dcc42410122f84402e1d90153f76700b8733048d5c9ff6dcc641ecfdb8a04006efd7310904dfd1e91ec258c420109863280494377601dc8483a6db8631905ea8036ea141006c2e1950e412e9ecbf76b045066474432fd7421904237c4203e83f16fb3f31606283f27a5002739 (cond (Nat.blt j 15) 0x56a832e54a017b90096522058dd9b99bdce44d007fe060cd7ac2e5942010b96528053e13a82d484201b5c872a06d72a0a8176b52a73501ccc6a19805dd9897b98062bd5e018240b96438050e48d4a9d3c05814dd5261ce813270543208065b29ce81632710b042e58ca010019c02a191c1a65d74b047b92fcc982f93ccc9d9690ca817294f3636061d58e0e17e5b3771335b96c74b072ebf5ec17a8575dcba4390656e10a8195ba42a0772e10e41dca421907a7f2e28196eca4a043fa59601025729d28196ca74a04186f0ec9508052e08231101835094d45e965fb4af1bf5fc2f74e43ab0619c006e1996a19281001830c9dba6a050ae996c42c1003907e071818612f10e201d975d2c1765db4b04bc0bb803b6d1414ba060f418294bb64ca73a05e814a83b190a011bdecfba6a0404f80e84f20e500ed82ea552010bf7af7650cba94805bc1cf99dc294b9c182c060d89843ea9d950e417717357e82612345be7370fb0626334f5feda87905a0096526051f4c9d5103e0cfd0d12b4036a19413f04eb4ec5206796ed4aa0eca86804eb8076f77f2a82a9185819dc032a1cc1ca8db7b041cd39c2e8ae42d07e05e01981953fc3e7721886411fb94a862a047e40088 0x569969538cee95e9bc17842b0032591013b10ac0c94328041d8d810a832e50a010ac429871a047980061f0dc6e571d2c10af7e806488af1680ed15fc0060ddb9c18af0d5f92f0ecc9e55cc18ecb5ca64a0429018f7015f402a191415a7006543105598ec95a10fc18dec81f1700c94eb0ac5694046d0ca864805d98032a18813bc0fec868041c16c41f0694e880350c9c11a5fed421904a060b01d0bd1af0bd418a418bfce990e61ca810780ba9438065bb5d281382a403fb250100e8818e863553a00a843504e94a43206fda831090594a0c6c1018cc182206198eaceb9c63c00ea86405f0607b22a60ae37e37c060e018eca64ed3b0405a4549872a0401cc84c153f01ff5885ab588818752cc03257b52c100c9650043fb1960111aaf25bb4ec1d763219041a405623aa5908641649873a04536f062d7213b4ec1621526372b5c842a054990c68168036aa9432190727f5d281c6ed74a06d7250e81b5c642a042d4c82014c8948985d8073e5818aa2bc019e0dcdfa1884bd65ae9ce813715b37300df8c32590e013b42672b9172557019819dfaa3f5ec107036000feba7072ffa9a8133c0feb65805fa418abb64ed3b0404fb56a151919bfb2e9ce417be5f7368))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x10a21300a3065fc206c32f7b11fb53f0659000638c4e04b8d8418e613d13713c0658c197753e1e8062f405e87a6060c5ef1efea1ed0ec15304e30658407390f622062d5e663552ffeca7390418f826b66c6e20668c072d733fd865490418251fd1b962a4615e3060b14b1ff418a300193d0c7f06e15c98a72175d2c14205e1630060a9b911f54a97b17e13843adcf9cd43a018a56be42f67106285fec000fd9750403fb5cc1ed8fd7b043f6596010614796f300cba860478d04bb0707b56373fc06198bb853721ba3f91bb0ca6438047a47d819341e552f1e6cb7db3b057b418ad4ba0b87f1c9eda6a0403f64735fe0e91f2732db1b043a47c8a064c01932dba84390479b6e19524165ca84a05de032a10a012f707e7eadb842190727ae1a81c6eb84a04186f0c64328041fc01b85231b91ba004a5bb9f57f6ef3eb4685f31e70641e8065356dd6e1d4abb86ed4b04193900a843304fb43f3293b4ec107d0648d6876ea1924115b8f25bb52c1ebafd7b056db27fae28101bd5ef25b2e928195ca42a076e90864102dd9086413bf2a5134063e032e9920195ca64a053c8af5ed418f76b81330098500f96be56f098653804e3ba24700edcb205bb8fa4f999dc192862a (cond (Nat.blt j 18) 0x75d90c641530150c2e7b29a81060bc18b33b0ebfca6a06d931cec1240065aa9931cec13ac00c731306e7b71e81fdc31090418ac062a8037f062ac2c8db592e9ce810eb64280400e1731422baedc7a040063d5b890f91f372a10e41760001936066ec1878264063986c418252726a9669677a8cb76a054c11cea32dd28146795a864a043b254e0195a843a04a37000c8645049b50d019b817e64cb73a04000ca985040372a0016bb00dc87704fcc19181a27670b85f84644c19b363163056e0a7f76421905190ca95d58906e40299514166a13557823d43b37443c136065f418651b9772774144064a418f07392371af5fa84cb73a05cf83b210a0101dccc0018ac0acb84c73b0461a92b5b9ca64a05a904c42e50ca0113294ca73a044c03b250a0126a0a5003b2992010eca84805b8cac17b8186b0eb8428059fc0062e019b37fe95ba64a04000986400402a590c16285fd0a24f000d7423047990cc19c2a418320e416273f5e8065a9d853a44dd8a4a9d0d1af0890187a063d84ac49da8018b3063fc4b40329914112e130013b828dfa05b0b00edc9605cf9ecc21342a42489d8f18d001c18f2499a003fb2d41feba8790432216310658489089554222a1 0x1327330328014882d90ca010b2b6ec84a042ea10a01dc84219040eb9fd8b044e0196752b01498fb0fb4197f00fba94052a5e8c7d806e53fd008654505888c4f94706b9065a6a7b5da814f76ff1ea3af4a60a74291eb165a84c73b0440ab0ea8658043faa56011b600fa0dc8caaa1b1cec17a2065a419252a30649c7a2e7aa12813220b713da94c73b04de400858daf01a3e0075f8c764219053b8fcc021908c16ad064f4dd8bbcbf72a1086416f31be3a34f747c06589eecff41a729908641a96c73b0418fe3b13f24611e01bd1bf0019bc0e96428055c802e5d901693980150c801068d0010c80810746eb00cb965055513060d43ae54a01066986b0d4e406088900fdc8505dce19710ac1865c32b07f7108241fdc320905d97712c1b64dc3b04ec81a006018ed098710804186fdca710904ac5b806ac029cc5415800688d695a642a0418e03a63a7cba643905af003ee99013e50fb6428057003fdf46044e8c0063f018e5780063e2e7b21a8147800cfd2b0d81194d8e57b5d281364e9fd76a04ed03fa54e011418bf0feb858043dee3b5d2816256e10e810042aa0eea31d2c13767018b20042a9062dcac4032d2a60c18b6003aea1a014ad065bcf31d9770ec1)) (cond (Nat.blt j 20) 0x5ea0aa07ddce17e5599cddce5cf04acac8032a1d4100c987005500fedc004719add68d5c01aaa00feca40419b900eba920419b9cbfea9a0403fb2c4152701ae9dc55a419745e601e98446c0cd8c03f71d0131dbd3d818fd065066f8016a16b4d5ec306a884066cc2dc19af1234f5064601ab523806299594197c0629007ca169495e9ed003f2e94106a815dc03fb2d81066c02d003ae6141066ac3fd3c6a571d2c14f10ba9528041b43fa996012290691ee56006584bc0cf2e1bb4ec11e300ba866041a2b00cdcbcdd91bcdbf418f206598ef999819b3065bdca01a30066a42b5cd01972061f0187a03fb2a1e4118cd4bc5aadd89beddb818f0065901931664066c5dfdc9819a70658dcc8186f06594187a0ba4f3061e16067883541a2e0ac7ee079065abf70c86412237eb07b001aa7b96d74b055d940668baff6a681004e41938ca8fd7b04fb7b27f5ec106194394032ea1c106198032e9dc14eacb74219041a6b601896289065f02c2a1b1d2c1a86dc4b052f4031d08c1fdc421904193aebfdc7a07a7f7228196eb74a048b803041401b9ca964390418bc065f400b37f5066a42d53c9494cc94900061d819391e9065b43852cea5b1d2c1065e8c982522 (cond (Nat.blt j 21) 0x177227c0096532041a7406bfddd13fc1a3911de1ee80150c9813ab2a36f4063f81abb3fb6bf5ec15306f0013ac83a9066b9bfdaeded81afd0c193a063f01a3706ae41a3306a88a94d6b86246e038cf5bb01a3e06aa16cb9da7b041b2106c900066d81a2606cb41ab706cac206a81ad98b15ed3068881b2006a901aa906aac0065d81b2806c898d019bb62b5ec6b576f7615ee777279575b5c862a043066fd2cc19e00639a18b4c6c1066b40565066ec197f06698197e06a8001ab513fc2067c819bc068c019ac066a800c1a2b00ecb92041a2e06c986a801c193006a9418f2068b41af70ae00fd762041aae06ab41a7706be42c3fb6a0641068c9485ab01b20973a81b0590aa06c16e1520062c94857d1488325cca01069e49d81b41a7a5f515af4700192d1a3066841a2e06bfc1a3c06aa48069c802e591016a757e4641630a70aa103069f01a75067cd7f52a49c25aa1ce814252702731e82724a3001a787ea1eb3f5002d50820106afc9b1af5aa5a99adc9c36a58c641012801af4578065e52a9d8cdd09943a50c019b1069d11d08c81a65c64ed3b06ebfb1a81001ae3234266573067f6e769da81429065d8dc51f018aa065e1f903900062fde84ab803661c01 0x100000003c1000001f04000017c1000007f04000023c100000af04000033c1098762804261d8e01098764804261d96010098762040261d9010a98768042e61da010c98768043661da010e987680401d95041000004f04261d0201098741804261d0a010987438040261d101659874a04000027c100d7631042ea5da0100875450401d509c1007543704035d0c410098656042ea596017b65a72ee0098540041901afe067e5bd402a1d081067e41afe06bf02ea542010740ba9538041afd06bf81a3906bfc19bf)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v893 : CC8.value h 893 = h 3 7 13 := CC8.value_turn h 3 7 13
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2221, v3294]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v893]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v893]
      cases h 3 7 13 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_case3Proof
