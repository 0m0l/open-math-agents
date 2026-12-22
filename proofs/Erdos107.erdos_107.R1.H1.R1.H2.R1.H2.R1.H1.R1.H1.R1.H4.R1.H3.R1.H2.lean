import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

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
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  h 1 2 3 = true →
  h 0 1 2 = true →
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
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  h 1 2 3 = true →
  ¬ (h 0 1 2 = true) →
  h 9 10 11 = true →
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
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  h 1 2 3 = true →
  ¬ (h 0 1 2 = true) →
  ¬ (h 9 10 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 0 1 2 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  by_cases c1 : g 9 10 11 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,true)],[(18,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004d8294c4201004d01d4c4201004c8290c4201004c0210c4201004b81d0c4201004b0150c4201004ac2e484201004a42a4842010049c2a084201004942dc842010048c25c842010048421c84201003fc31884201003f425884201003ec21884201003e41d884201003dc25484201003d421484201003cc1d484201003c425084201003bc21084201003b41d084201003ac19084201003a4150842010039c3a828c84201003943a024c842010038c39820c84201003843901cc84201002fc38818c84201002f438014c84201002ec2f810c84201002842ec03fb7141002100281f803b72d4100800edcb00401803b6e90101e00cba91040000009f0403b6e10100400ca980040000003f0402ea6101001c403261d41001bc02a61c41001a803b7194100900cba610402c03f25941001b0036e5941001a8036e58c1001a0600cb9650400cc002440064000008f04032e58c10018402ea59c101f00ba9620403c0366184100d00c98610402d900b98610402c0365d84100900c97610401c02a5d84100600a876304010a0098765040000000f0470098763040000005f0403b7154100000007c1009875304024031d94010000001bc100b96470401001d949810000000bc100765220403401cc840100800621000401801484001004004210004000000cf044003210204000000bf0400002bc1 0x48b88d261d8ca41006af6a54ca41006a72a54ca410069f25d4ca41006948b261d4ca410068ff194ca4100687e994ca41005ff2994ca41005ff25d0ca41005f488a61d0ca41005eff190ca41005e72550ca41005df1d50ca41005d65d50ca41005cf1950ca41007cc8b7fb728641007c48affb718641008a7fb658641007a72a5d8641007a32a1d8641007a488ffb714641007bc6b72e594641007947fffb7106410058ffb18c641007a469f2e58c641006fc7e7fb708641007dffb688641004effb288641005ff2e5c8641006eb261c8641007bffb588641006ec5e72e588641006d261d48641005c32d948641005cf2e508641006ac797fb728241006a478ffb7182410069c787fb708241006b45af2e5882410069a61d48241006846effb7042410069c5972e584241006dffb5442410049c3b6ea201003ec3b2ea2010048c3b6e6201004983b6a6201004903b2a620100488372a6201003ec3b6e9e01003e43b6e1e01003dc3b6e9601003d43b6e1601003e02ea61601003c43b6dd601003bc3b6e9201003c82ea61201003c02a615201003a43b6e8e01002f8372e8e01003943b6e0e01002e8372e0e01003982ea60e01002fc3b6dce01002f43b6d4e01003802a614e01002f82a610e01004e01d950e01002d43b6e0a01002e02a60c201004c81d944201004e821cc4201004e01d8c4201) (cond (Nat.blt j 3) 0x6d8b706c100c8ae53186c100beed8b146c100d80bfae5b086c100ce61ca586c100cc4cde1da486c100cfd0dd9468100bc6d93042c100bbed8b042c100d925f08428100d8a5708428100d81d708428100cf9d308428100cf0c9e1e48428100cea1648428100ce1d648428100cda1248428100cd14e48428100cc90e48428100cc10e08428100cb94dc8428100cb10dc8428100ca95188428100ca14d88428100c990d48428100bb0c9bfb729a4100abcba8c93fb725a4100c8bfb6a5a4100aa4b98c83fb721a4100aa0b90bfbfb71da4100bf3fb69da4100af0bebfb65da4100ae88fbfb25da4100ae3f2a5da4100adb2ea5da4100ad4bcbfb61da4100acf2ea1da4100ac4adff261da4100427e0032a300326d00226e00213800aa8ac09cf2e61da4100aacb97fb72964100aa4b8ffb71964100b87fb69964100afffb65964100a8caf7fb72924100a84aeffb71924100ae7fb69924100adffb659241009df2a5d9241009db2a1d9241009dcac7fb715241009d4abffb728a41009ccab7fb718a4100aaffb698a4100aa7fb658a41009d7f6e58a410099f2a5d8a410099aea1d8a410099ca87fb714a41009fffb614a41009f7fb594a4100787fb194a410099c8972e594a41008f49dffb710a41009d7fb590a41009847ff2e590a41006ac9c7fb64ca4100322f0098633040081cc0084c801ab 0x401e3b65dc2b0403ec953dc2b0403ea753dc2b0403ea543dc2b0403bcba3d62b04047042eb96ca2b0403e2753ca2b04046c42ab96c72b040428b97c62b040463987c62b040424b95c62b0403b2b83c62b0403b0a83c62b0403ae983c62b0403b2753c62b0403b2843c62b0403b0743c62b0404383f6b96c42b0403aa753c42b0403a2a83b62b0403a6a53b62b0403a6a43b62b04037c83ba92a04037c73ba92a040176374a3b982a04037683ba72a040370a3b972a04037283b972a04036ca3b872a04036e83ba62a040368a3b952a04036a83b952a040364a3b852a040362a3b752a040360a3b652a04033ea3b942a04036083b942a04033aa3b742a040338a3b642a040360853a62b040360843a62b04037133c53a982a04033483a972a04033853a972a04033843a972a04032e83a962a04033253a962a04032a83a952a04032883a942a04032683a642a0403b1875962b0403af874962b0403223ad873962b040324853962b040322753962b040322843962b040320743962b0402fe543962b04037b3a1876942b0402f2839752a04037d879652a0402ee839652a0402ec839742a040377879642a0402e8839642a0402e6839542a0402e6739542a0402ea438752a0402e6538742a0402e6543762b0403732e4437652a0402e0537642a04036a0b5b96dc1b04033d876dc1b0400af)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014c41c4ca8bf0bd03e42ec2a5d0e010098751042a5d520116800a8754048c43bc2a150e01015d96c3b73faac1016bbb6bf26c1016b3b7f2a281016abb7f2628100a96eb7262810169bb7f29e81013b6a372de81009feeb725e81009f6e3725e81009eea3725e81015f3b6bf1ac100ac95ebb67f1ac10159bae7f1ac101590abf6e7f1ac100aa55d3b63f1ac1014a3ae3f1ac100a995c3b5ff1ac1014d15bbb73e9ac100a915b3b67e9ac1009fd5abb63e9ac1009f95a3b5fe9ac1014a09fee5f71ac10149aa5f71ac101496e1f71ac10148ea1f71ac10148549e61f71ac1014a89d6e7729a81013f139ae5f29ac1013eee1f29ac1013f14dbb73d96c1014d3b63d96c1014809aee5b716c1008b6e3725681008aedf725681008a61f725681008b6eb71d681008aea771d681008a6e371d6810089ea371d681008966371d681008e6e7719681013b12aae5b296c1012a2e5f196c10138e61f196c101292e7299681013908bee5b712c1008b6e57592c1013808aee5b552c1007b61f725281007add7725281007b697721281007b6a371d281007ae6371d281007a69771d2810079e1771d281012c11bae5b292c10128e1db292c1011aae5f192c10129661f192c10119ae57192c101299192e5b152c10118ae7195281007ba96e61281011ee1d6592c1011e61e595281011f079ee5b70ac1 0x52d0bd404220a8740805006532d437610a046a028612594e8184dc63a051b450ec654806a371968133c0a85408040630653c21b041ed4b82a1d5201421017b17b4d8ccfc032588c127e4c031d88c12254363a637e7c37260e0106d06e0b62a227e07d06f0aa2283e1cb186c11c9dc922f1a52b510300a8744056073330005b49dd956e00025d084156823500874240461a40029d20a8530804ca000087524055844a930150b186c1f654219041f03f4033232e42726e0a87308043721ce014f352d0a87208047ee5cb186c10097213043725ce010dc9748043725d6010aa06a26e26a4b70a87438042a1d4e01138874dc2b043ec8fd4e001d08081531942c61b0654b186c12201f60670260b186c11a84f900a8724040984c62b044dd4b8f0050fc5275402ff00875400545928d50f186c1985c62b0548d12744b30084302066319528198dc54a07d950c2410e000bc53e90a068c9948fc372612010dc9858048d48c43b614e0118699d0b186c109743080549615258ac1206754c62b04b986004a448c2a10c20114031d5141752c61b0421d50e012e100ba8371d52010e3265580442a5d4e01485e45d498c4843854003b61c2010ed873804a907f8213400af4037249013e700c92130403fb3b33232fb26812487c654a05ce504281739541a048cfd9508241541c60b0428e1f715281) (cond (Nat.blt j 7) 0x528d1ac8915bc6f8db980ba970804ecd4809ae1d770ac1975dc2b0421d4c2010b875380403b65d011b20ed753805680accd203b6a5e011760c021d510112968fa40c97542905d7699281623ca64219040a95dc2b042ea54e01953c10b04ecd4baa4b706c1010906a4600ed9840448db3cef96840319514165c5fa00f80e0baca9752904e53843400fe4fe91dcfe0ef8ffc5f11c403b6594143842a4221674578819d2813c8184180036d88c13da0fd60019485c1464063fc65109057a579cbd8f0b70875108045f436a14e01a85b62b054981810243b190e01006543004ec421d0c2012fc0ba9748042b65d728ac1ca97519065d6886c14bf527019d0facfa91a0fc05b44e51c930b9753804fecfcd184036e4cc1409556f1d6590a810097643051e0607643080578ce9bf1950a4156800b9a1f7192815bcfc642190402f72f500b9830054e54d4d16653127400ef823e812d46618f917dd0a05956c0b2f52f3538273314c0043b3bd3bc43500d963704036d8cc112a46300b6530054e0f902a594e01007653004fe075384783be0b000db85104eb8361d4e012b75aa852961b07f19486412712eb52652eba9dc6b04042c3b813d008653004ae10e43b6616010ff0190b042c127714cb403ad3b31383bf1a00ed9838051d8b8d94b106c100b95ca590281064002fc1a9a753c10b054dd84281 (cond (Nat.blt j 8) 0x4031884c10ff5a15e52ee3342908885bf012c5ae82e0b00dba910403b6a5417684fe4b42390b21b47610085325040219484167e678752961b056ad69d6ecfe0ed04916e41fc8d194f042c10eda838043c6a2d94e81cba9619056f406f94710737600ae0740ac0723c1f0b63807d10e07a678652ca1b05d4b706c15605b25e20a506e0a4011b9cf53cd2a48b82ac29c6a403721c010745a0875c42b056a55c53cc031080c1125875dc4b05d881a81d504201654c21b05884ad90f82bc06ef06a72f3a52e5009753304ad92d55ad6e50813f42ea5420101bb10f919028419403725c0106e13607e6b60657324e847e06606f0087534041ac1b0021d4c816221fd739651a057ed7ad6ec02e1484100ba83204bf0900dca67056c065ac07057a562651c20b0654f082c107d070009751306a57086c1012ad1f46e802a5884136b0b937906f01c952ed1c47d81cc381bf9d7698a812d7b85ac1bc198466685b642a04e99bf89c08f15ad1d54ccde87da98b106c1636012f5ce590681107cc18e993086c1663535754dc2b0404ff47d642ca1b05d5328ac163f01acdabc032d95c13402150d414f84f2008754604369952010ba954804453f4f7653ca0b06d4b286c110fe81ac05761e5ca952190538cfe1d2594e8106801aa1b0097523050e86fdc604e82a4032595c14e1975c42b041992db25d48641 0x15ba3690ec2fd463006421704352d27200a9651045c50ec052238195eedbc5bdd4a4ab84ac49c8a45e110e8251b10e8ae97a698b146c1a64c51b04ee21f6992816760b8743804a98057a2ab63c1260710da96380487ded5bad7e5089aa5bc548caa048488c5c9ec1a872a595241121433170169ca65219050e09d09a03b5d4a0187da65a065f6996811f90ed9738043cc2c405744f54fc2a10fe0fa16716b2797a922b444b82e5d520145247c13e33e3765ab5e557d52f56733033626e2666332a22e86bf1644321ed342ea5d60127962e26100dba610490b70854308042e150e01b8ed75a043fae0e013a23a6ca9721904029884c16b34a85bf17d4a5d368ac10079a176992816e80e7013a93bc9d03c44e87f830ba8758049c57f1dec9ac346f5b832369b1363bf06001595de93b49a82e5d420146d5b63211350eb9758043f44b95b48d83b43b65d60126fbaed98a06a2e5d6810feba38045ccdc91e84ee5cb706c15ee012a9de54bd3949a839c38c795e0ed984804985919590efc2c17a99c17a16b9dfdc77d435163875c21b042e5d0e01144ed0dd442811291b95efa8b974a04051dcd2fddb0a10f8978d6d4bd1de1a9d6a50c11802a5842010a87508044953f57ac04b70be2095264bc2610ba1780aa06123f1ae00da85204d096c5a8d1d13ec3f57a448c000c6525052e59f616a58a81)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x51f8607d06f87ba95a0402550c015f90046fc17d57e3231a01ed4b50720700736b20a30ba06f1eb06e3af146943c10b05306b76da94dc2b04077f6f917a0a00b720957b32017d1ea4b2769675060b5d8d9c476a306c1e806b3ac0754308041d508201643c10b04e0a9643805dac6fd1d1a948caa1ed96c101de41e82c401d4c941007543005bc5d8478d8dc6e8b815ccbe05d47892a819c1941a05c4182573b6691bc2654724be6a14b706c14002a1cc010e32f40ba8738043aa1ce0122b22a0a73a046c0eba7380429d50e01761ba7d65b0719508641642dc1b05ad928cce5084ff654b706c1a7ed95a06a3b656810fea738049e3abf6e281b85dc4b04006807f7f572b6395634343e01ab6710019c1f9cc1588b9c5906c51cd8f05801fdfd1ca98e119c3b610e012be5f50a9654804dcc61a86ac66e3eba8b654a04036a10812362e11f9465437520a053c83b65d201341dd99005ef53b3cd419bcae81801ddfb5c8d8c5ca45a118859d72bc6ab3be1198c4dd94b706c14e9a9d654a04701e95d07472630a359b04817983e36a5486412150f042c1439520a06a77152810ba94380401841d999706e1e0087520805bc594b042c11e763812c01406b7e16f752f5f900dc624041e00481a5bed4b4ac84bc5f178d4ac28cbc90f8077952712e079078441a1ef9bd1be94b0ac45ec3d0acc95e0 0x4dc9d8405e95eb061d16bdb5ea060840372a5412371d380372a0e014e17784ed204e8db4183e0f672ab8dc65a04313a3223346a75f95e2301dcca13d19e41f83a6a1f192c10160d2f13aaeb7196810c4f1036d3b307b32501bb4ff818a26b312c53a00186c5e236d0097623053992e92e14a03ae94e010eda538044dc2e950e01367a5dc64a041d03ed7bccb01b59bc05a12c9ed6b4bdd6dcacf6bb262812fc853961b0436a1ce010ba8538061ea5968185a974a042e1d52010e54fc0050608c032d94c100306094032594c1016d8cec6e089424e7243f800a90a70aa5b533a1b70f20ba0f10619ddf5aad2e9d946ccad48919dcd994b19d579d490f813b020731273382704b21ee7a91c0365119d9ce0183b6e06745b43391b60f10b90f006199df1aa92e5d914ac2a02982a5ba06c8ad028a50f146c13a61bf0af562334a92d51b05c890d405b13361b32205e33bc4e86710a50a30a66e55aa77192817a0642c51b0407fb5ae0a20a00a36e232d0b30ea77c3331b01fd1764bf1fc00c6521047d17bc1b037150e0100c95470510ba972804d6b20c2e1d4a0107832a42c6f901c996a0cb46a87dd2fc1f01e81f5af02b4390183a77067e4a73b90b7543804775e4e0a95d64b0471a00eb87380402e1cc813bd2f5b7ed95a043fadce0101e942982f4e3c1d41cc1d9ad41833769677775771) (cond (Nat.blt j 12) 0x53a8b854e8182d32f5642e300c961305998fd4bc0bf96c53c519d5dcb98b94be4b917cccd80062a588018a6062a97f19ccafd391bd4bf8cb94f8af8032d88c1061edff9cc11edde92edf994ecbc0afc032d84c12f72e653e753b61b04afcbd1df93a4184036e1c414e462a36632b018cd8c828c284ef419818677a477677276625cf1cb99d19c92c51f51b418f10608003f6e9011742a22356a372133a6770fda87804cd908c031c84c15e05bc5aa20b803b6102010ed850804aa616590e816bc26b7e4643c21b04062c07b3f33ad7f434ec418637a077033000b983204787dc65a054bcc8053b11a00eda858052aaa2e54e8116557752f7341fa5a7539620a040062b81d57a4fb402e6140152a0633a64b42a92e533a2b456a52c2b533b2e385b974a04bf4d972c41b05ffdbaf25d086413f3214f49cbf190824172d36e16013c0018a806f5e367c52378e852bcea5d812ce96e1ce8100ba871041fd679de2df7196814ba4fc0671f0255894914d84acaec42c01d90c010fc4fd7f423a36f36932026b5212caad4dd08281309adc9c05bd37b4a9b7dc64a05b85dc64a052f42950c2014f82b65b06edfc9721904bacccd3ecbb005bc5f34f82ad6253e62646bd4fa872c41b04a8c06a33663602f72624f80b8530804a840150c081872dc1b041f5bf0078a23b2d39939002e94d010c02ea0c01 (cond (Nat.blt j 13) 0x418785b30ba7538047d216a50a812b6a75dc2b059a999003b69d013a3279754962b051f0187f3660018f20f166506f59fd19d6ea7196c16bb3286ad73d062d82dccfc02a5d4013a33b433a4f75e556f4630b70b41f6a85c64b05fcd9a86b6e369d681019f02ea10e017fc06941fb99bdad9ce07b018bb062d99d4d965d718ac14ee3b4061c4df87c53c91e10f8dc83896f80679063a418ea063ad8f43a419ce7ec67166d6b432057d063b818bf00ca62304c81df4032180c1734062b42b87a0021d0c015a05624f05a236b00ba844043aea12010dca84804cc59b518539ccb8eb56d47a959d594025d494100da87304dd02e90c2010b16660ed854806ebb61681543860b051a42bc0062f418ba062f82e18c02f1a9cbcd5c1fdc18b0060cdd959e4032d90c154bcdca164f752b4af5336b6061fded9eb9ea9df9af93c69ced86c14ec7fd0eda738047809a87d62b06a1f596c100da87104ec2a1f592c13a9060a98eedcf186c12ff7bf4f400db971051b50bd8c4cddfa8bb0adcca8cbd6a6dd7192c152032d7e15a632b7e34765f806d0018b36256290af4ed67c2e86fe259b8c9cba8cd8cdd5ad59c37214e01255801833852c61b053ec6364061dc036e1cc100db85304fd53c4fc4c896d53d51ad5ec213e53f475060d8bcc00087433057d4b98ce00062b17f82a93999d5bdcc80cc0336e426 0x1005060e80101865003064a0008196101ba4193a064ec4e48e82dde99c91bd8dc4dc17b41f8183a085fd0a5b8d2dd3d4ebd08cdb8ea8ea56dd8bd5855944a929d3ac4ac0064e4193a6ac0b607d060edaf0193d064b9c8c1c4dbde94031d84c1063f43f8f313062b0537a0750075213056c8187b0d50dd86c16a53fa2f606c5f13a30019366ac6a8064e4192a0b26ff06d063e83ecc250062a6a1f18ac10dca858056b028c1c1dfc032984c100874260610a986c1062f215318ac136d073060c5ac8d94ef87b1d67837d3f1974c62b0406bc6a0064b9a902a9ba41c4182f58032590c16f6362778063c43c88b21ea592810f46a0103c855b63bf36601ae59f4192b1291276a10a706e060b1a6f4360776063bc3c08aaa1f196c15b812100dca80043bc18aa67d00eda84056c0eecded1c806b56791250a306a060a1ab5d6c186a6a96e2772063ac3b0898d0a9752804836f975c64b0568e12a5ca81087542804ec43a418a837fa8c654a04d9918b25fd96c1a8dc54a04fa089406ad063fc3f59dd9c44a818a007b6e8062060806061a8ed5ae8739ff8cd1da87f8fccfd418220e253b5a35a75a9a72c61b059c8dc403729c010dc95480485b81b03aa4a426636e0629c06a9063ed9b5107779ff1a84192e6e4ba9c62b0418653b06b5ba9c64b05fe0cb9d901bc7e0c37d5ad0ef1d6bce1fc3653ed))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x14b23a50658c0067b81e01ec19b71b507a07707d5d9dc182600ca97504032a59c106f6691ab064b068819a706081df9dc0183ca62c61b042dea5f192c167940a1c1938064da1369ca81a94c62b05cac8c81878101930064baa5758ac132366c26d26c85ba92a05bc5301c981d10ed0f93f1a88926b293f92062c57900725542761b04015084c143b438001b41c001d50881064d19d4021509010b85428050b4e064990cc2ea546014f600952110418a8256ec0854a62b054d4192e42901be1f0611a0718d0fa419bf0796300648ce4aa1156f2061b45a03a97c65b057fc00627419a07dbd9bc85f85f018c199a6323e762e06484c4a8fa652190526ef061a9cea1d7192c17e90f47b1062f41d58d818e13e85cfa98e2a4b186c15b35b50628818a6b87c65b048ad8b15881923110bd398efa54f186c1667328a95c64b0406ef79c0710724636ed1069adf6a5681fca954904f6633bb00b30d3805d26eb722685cd3c40372600106b06c62c062dd898eec37194e010dc6548043e10940361cd01322064dd1f41a90ec036e0cc17bd72f7a76e400b8730054ce1f299681061dc03729941120060e05e950e586c1f6543190436a55201ca9f65b0401664e41223b14347b33fb0ee00197e0659c025d89c100c9625054b4ebcff5f880206a02ea1c2015f567b52b3f900513e626006065c80181835 0x16ec0d4994911f422b51bf063ed8e084656ae28df0d8d7002e11fc6bc19a236301db02e47d01a2d7680b70b01e36ea08291ebd6a9b81d994c8183f6aa165060b476ac463198d818fb0cacc447e2819a1001a2c76b0b806081d9c2d9eb96a5afdd954c42bdaa459078818604fd10fadaac182c4622ae43e6e9635063eae32996812b185ca64a051ec7065f807644fa76252e060ec1c42b0dd14c018f7632972ca1b050f5aac247f37718ec000b37680dc753805cfd4aced1ea168dae5d72992810fbfa64219041978002adcf93d0183773a6a806e0f156a43f634002c41a82952061b90d4aac02ea5d812a43aa6a06a436c0f308183543306e4e0620063b40067a42a879c2bc2b02b828d9f41a19fcf85db51b8da8dad553f4fda7dc65a0418eb062ed7f98c0afca921904183e5676b120ce0e98573b083d11d5cd5a8ccf81f80065c4390dc033b3169d7192c13694b5013a92f8da0db401e10a906207d6793654f7063997e418aa0ef20dc8d9ccd8187e67f4710f075dc64a04215082013e10019e00a30a11be0a6a92c41b04183653f6a94752e16ea52812a11761c19693abca94219052dc18a4a9dc65a04dacda41877539420a04eec0067c41f019ba0a01b807b181d19b99c869c791deda73a4a422d43f113a93b002e5c9015f937e272062801922062f1ac5ab51bc6809d89f05c615370ac1) (cond (Nat.blt j 17) 0x16730c19be066e9bad8ed3acef82e550e0106d0649c38038ddf0fa40068edec43e819f21210fe38f4706ed4a2065b13a02f51f11ec3b80254c9416a27aa26f5f606494aedc982a91d819bd47747c003d81a397af34b0f80ff0fc27a46e6eb4a01251af065a819a000dcb8006e1f58ac100cb877042e1cc2012653b72e4007530204193d875c62b042d9b8c19b400b75240419b90b4b7ca65a055e5e8654f182c1063ecef42e02dd38dbf11c8010197e003065fc00819a0003a48a83c83982ad1063dc188032a1d411d2e435a56e10ab062007543704c13334198189f9400ea0ed0ec14e063d1f2038daf47fdba43061d1fc9f92a1718ac16281390669c192b2e54b5578003ac3903b48943a0c063c8b84b9c375fa9584385aec7f54dd4e4fb199c18ee6ff064a87b8b932a150a41137066c4fcd4a14812acba400e60e70e20eb2818f06c18760a40bf6bd065a1ae43bc361d52017a82774a908af8af41b94d000e70e50e02210e90bd6bf3760a22018ee6418746bb065983b47f0032ea001069b028802a5d4410ba973804f802ea5c6016b90097211056061a5f9e5cf186c15fd4f30648000be1fa76e07b0b66b4064fc186576c538202ad5c852b51f54aa3a253a6b8a65431904192012097ca65a0598a54b286c14657676b33b8001a2f0b90bb1f676a77011ec56b1b89da14d018610b26ac1e5 (cond (Nat.blt j 18) 0x1241cdfd5fc45944f819f65b95657314e687ca62a07fa98864126a7715b9336090f1cdd3a50c029019fe0ff00607113b0707e47ea0e87438045903f61fa996814bb003068c80150c941004e1fa41a81ac1b0d5394e414186067108fa0ccd2d1efc5a4da4006a7ec13c06913730cc04060fea5f18ac106581f954dc8060c21f190a8157c25ca078d3f028819ff0a8004e41a04d0932d21c9d68d6950e0193a7b9144064f96b4183476b093ec8accd819fe56d460004cc4e019819c3064f5688832c5343e332e4af7baca9742904d8c07e27e6136131064065196810d5ed8ca857240d85308054c43721d6014bb062dc18350609d891d981e0efcca92adeda5d328ac133f0018f56600679c1833060f4193700f115fc33ed0b8750805c81e998c948002677f65a10f51ef060d93f0fe80266129704b8c5be0f65e207f066bc1a2e065ac193b4fb67e6b01ee4f62066fc6fe1754ed1713e90dcc17f17a01821062fc1867064cc2aaa5710ac17a73f401ef9b684b099019f12128c7b0021d49810be3e60774303b0068ec193057f00fca95042941fde90192b3f10a90018ec66f62b7af0618818e03e45e31e6759643a04023f5567ee97dc65a050b01fd1f401d084c1067a85b0182c6273e24f50ed750805de80068f5ed448c1a2f063c018a806099fe15951c819b26f3063901bc50688c19604f0 0x400c51021d5020100421fec011a063d401019c00cab04f400c5ccd9c0101875004060003064cc0081aa94be001abf07c07d07b485b89d5d91df0fec87f8065cc7113a45c4025d48417f5a95c62b05194186f7605b643933f0059ca8c1e45ac417400984230447f4065bc1ae1130124063bc186d4640f473e3253334637e687ba92a0449c006ae45905a09f8c13f2a02827f2065b5cf8fd5ce819e526f776732668428068a44e05e44b84e818ed56c4e4535001ab87f716327d2dce419e47334e826e7750999d09c29c4d0006adc9f81d01d4a26d7745bc339096a96a018582f84e173a16943f7ee001ab6)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,true)],[(18,false)],[(2475,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ba92080400b50ba91080400b013b00fedc50400840170ad00edcb50405403b72c01004d003fb6941002a81b0032ea50100f00edb860403403b6e10100600da9820401028802ea61010000000fc107f00ba9820401003b6dd8100000027c100edb7204068032e5dc1001d802ea5d81001d002ea5d01001b003661cc1001a803661c41001a002e61c41001a403b7194100700cba6104007f00db96504007d00db96304007b18032e59410033c0094001dc000023c100cb96304018036a594100400ca96504008e001bd800ba962040340366184100b00c9861040241a402e6184100900d97610401c0325d84100500a976104007f100261d941001f4000007c10098763040000005f0403b7154100000037c100ba9540405802e594c101700c76500404802e59141001b8021d9141001b0021d90c100f007654204006800876350402c01d94d8100900765340401c01d94c810000001bc100b9625040000002f0401d94881001b8024c8501001b0024c8481001a8024c8401001a001cc85010019801cc848100190018c848100188018c840100180014c850101e005321204070014c840101a004321204060010c840100000003c10087603040400308414100e00c2103040300308404100a006210304020014840c1006004210504010010840c100000033c1003210104000000bf0400002bc1 (cond (Nat.blt j 2) 0x4013e0dcb85804016d1eb0ba98580401700edb7580401e70ba97580401640ba875804016a0edb8480401320dcb8480401611bf0ba98480401640edb7480401bb0ba97480401380ba874804013e0edb5480401b50ba95480401320ba85480401331b10ba98380401360edb7380401ad0ba973804012a0ba87380401a90ba95380401260ba85380401a50ba94380401220ba84380401bb076543804012117f0ba982804017d0ba97280400fa0ba87280401790ba95280401770ba94280401af07654280400f51730ba98180400f80edb71804016f0ba97180400ec0ba87180400f20edb5180401690ba95180400e60ba85180400ec0edb4180401630ba94180400e00ba8418040179076541804013d0ba93180400ba0ba831804017307653180401370ba92180400b40ba821804016d07652180401ba0dc32180401b80ba32180401b60c932180401b40b932180401b20a932180401b00d832180401ae0b832180401ac0b732180401aa09732180401a808732180401a60c632180401a409632180401a208632180401a0076321804017e0b5321804017c095321804017a085321804017807532180401760b4321804017409432180401720843218040170074321804016e064321804016c05432180400e10ba97080400bf0ba95080400f707654080400bb0ba93080400f307653080400b7 0x1009a7fb14ca4100aef2e50ca4100bc661d0ca41004ae6150ca4100bc0deffb72864100bb8de7fb718641003c0ddffb65864100c90abf2e58c64100ba0dcffb70864100b98dc7fb72824100b90dbffb71824100db7fb69824100390daffb658241002fcda7fb61824100ae32a5d824100ae8d97fb71424100d8ffb59424100bc09ef2e59424100a832a59424100ac8cf7fb71024100ceffb69024100ba09cf2e590241009e32a59024100aa8cd7fb70c24100ccffb54c24100a98cc7fb70824100af89a72e588241009bb2a58824100a80caffb70424100ae098f2e584241002d6614c424100c8c9ebb708424100c87b688424100bfff248424100bf48e72e48424100bef2a48424100be729c8424100bdff188424100bd7e988424100bcf2988424100bc48d2a588424100bbf2948424100bb72548424100bac1ee6148424100ba65d48424100b9fd948424100b971948424100b8e9948424100b87f108424100affe908424100af72908424100aec1de6108424100ae65d08424100adfd908424100ad71908424100ace9908424100ac71508424100abe9508424100ab595084241006983fae62010041ee0031f30031ba0021bb006806983b6e6201005fc3b6a6201005f43b2a6201005ec372a6201005e47dc3aea6201005dc7d436ea6201005e83b6e1e0100588372e1e01005d83b6e1601)) (cond (Nat.blt j 4) 0x5c86502c1012a4865d42810129c8655028100fe61e58828100fde1e4c428101285485d82c1011fd085d82c1010c50dd94281010bcc5d94281010b51e485d94281011dc85d90281011d485d50281011cd085942c1011c5485902c1011bd485882c100f911bffb729a4100e98f891b7fb725a4100eb11affb6a5a4100ea8cbffb2a5a4100df8ef119ffb721a4100df4ee9197fb71da4100e8d18ffb69da4100ec9187fb65da4100ec3f2a5da41010a90f7fb61da4100ec10effb72964100eb90e7fb719641010dffb699641006dffae99641006b10cffb65964100e990c7fb72924100e910bffb719241010b7fb699241006910affb65924100deb2a5d924100df109ffb71524101097fb65524100ec8cf72e59524100d8b2a59524100dd0ffffb728e4100dc8ff7fb718e4100feffb698e41005c8fe7fb658e4100da32a5d8e4100da8fd7fb714e4100fcffb654e4100ccb2a594e4100d90fbffb710e4100fb7fb610e4100cb32a590e4100cee61d50e4100cf0f9ffb728a4100ce8f97fb718a4100f8ffb698a41004e8f87fb658a4100cc32a5d8a4100cc8ef7fb714a4100eeffb614a4100da0bcf2e594a4100cb0edffb710a4100ed7fb610a4100ecffb590a4100d80baf2e590a4100bc32a590a4100c88eb7fb70ca4100eaffb68ca4100b8f2e5cca4100e9ffb58ca4100cd0aff2e58ca41 (cond (Nat.blt j 5) 0x403a9839752a040531879652a040377849652a0403a3839652a0403a1839742a040529879642a040363859642a04037b839642a040523879542a040377839542a04057a768542a04053d437652a040538323b96dc1b0404e8a96dc1b0405344bfb96ca1b0405324bdb96c21b0405a2a9c321a040339843971b0404ef875961b040329853961b040333843961b040325854921b04032f843921b0404e5879651a0404e3879641a040337839641a0404bf879631a0402f9859631a0404bb879431a040321849721a0404b7879621a0402f1859621a0402fb849621a040327839621a0404af879521a0402f5849521a0404ab879421a0402e5859421a0402fd839421a0405344a5879321a0405322bf859321a040530759321a04052e749321a04052c549321a0404bb437651a040528547321a0404b443fb96ca0b040521721ca0b0404ff621ca0b0404fd521ca0b0404fb421ca0b0404aa435b96c60b0404f7921c60b0404f5721c60b0404f3521c60b0404f1421c60b0404ef621c50b04047e429b96c40b0404eb721c40b0404e9621c40b0404e7521c40b040476421b96c20b0404e3621c20b0404e1621c10b0404bf521a60b0404bd421a60b0404bb521970b0404b9421970b040273842960b04027f831960b0404b32af821960b0404b1721960b0404af521960b0404ad421960b0404ab 0x100ac6a771ce8100abe1771ce81011aee769ce81011ceeb718e810119ee7718e8101196e7698e810118ee7690e81019d9886e5b28ec1019d17fee5b14ec101892a5b10ec101aba1db10ec1018de1eea4e81018d616ea4e81018ce12ea4e81018c5d2ea4e8101a921da90ec10118e1525cec1018961d658ec10188e1d258ec1010f615258ec1019e97fe1da54ec1017f61d254ec1019d97ee1da50ec1017e61d650ec1010fe125d4e81017d61e594e81010ee12594e81010b6165d0e81017be1e590e81010a616590e81017ae1e550e8101898fc6e5b70ac1016daa5b70ac100fb6e5770ac100faee5370ac1017f8fa6e5b68ac100886e3724a81007fea3724a81007f69f724a81007ee1f724a81007e697724a81007de17724a81007d5d7724a81007ce13724a81007c5d3724a81007bd53724a81007d6a771ca81007ce1771ca81007c61371ca81007be0f71ca81007b54f71ca81016f95a6e5b28ac1015fa5db28ac1017e21db28ac10158ee5f18ac1015e661f18ac1014fee5318ac100fae60f18ac1016c14eee5b14ac101582a5b14ac1016b14dee5b10ac1014f2a5b10ac1016a14cee5b0cac1014e2a5b0cac1015b616ea4a81015add6ea4a81015a5ceea4a8100df614e5cac1014fe1d658ac1014f61d258ac100dde15258ac1014e61ce58ac100dce14e58ac100df610e58ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101fd2e1f71ac101fcaa1f71ac101fc1dd661f71ac101ec15eee7729a8101d82a7729a8101db9cdee5f29ac101fa2e1f29ac101db9fe7b73d96c101fdfb6bd96c101fd7b67d96c101fcfb63d96c101fc7b5fd96c101fbfb7f2968101fb7b7ea568101fafb7f1968101de158ee5b716c101ca2a5b716c100de6e372568100ddea372568100dd6df72568100dce1f72568100de6a771d68100ddee371d681014cee769d681014c6e761d681014bee7719681014b6e769968101d81baee5b296c101ba6e729968101c961eea568101eafb6bf12c101bf9ea7b73e92c101bf1e9fb73d92c101e97b6bd92c101e8fb63d92c101cc13eee5b712c101b82a5b712c101daa1db712c101ca93d6e5b692c101aeaa5b692c101c993c6e5b552c101adaa5b552c100c9ee372528100c961f72528100c8e5772528100c85d772528100c9ea771d28100c96e371d28100c8e1771d281012fee769d281012f6e7719281012eee769928101bb99e6e5b292c1018b2e9f192c1019d6e5f192c101ba19cee5b152c1019e2a5b152c1019bee729928101aae1eea528101aa616ea528101a9dd6ea5281019fe1d6592c1019f61e595281013c663b68e8101ad9286e5b70ec10199aa5b70ec101bc21db70ec101ac11eee5b68ec100acee3724e8100ac6a3724e8100abe9f724e8100ab61f724e8100aae97724e81 (cond (Nat.blt j 8) 0x17e367200feca5059cc76ed1eb0874318050c5482c1c543109072a548241a9dc54a04181b900319540a05953082c107ac654209056f002550c810756bfa94dc2b0405ad5333ff2ef759621a0403b90096323040318c8415391d6a54bc03710dc1632c40b044a95d43b041c5da194f10ac101bc04d1c6803b13b513fa95dc4b04989bb84c821d506015dd7719281754963b057771c6432090406fb00a932504186e0037188601a9dc62a0418732e500c632505cba1f718e81010e548681005421305a9021d08601a94c62b04025d084101f951f8032590c14e753d1ed22f233a93c62b06a57192c137b6b90fd0ed75180421d44201008753405464c8281432c60b07d90c824175dc43a043f0043500dc954053911e82a0032548c100c954307d950ca41225a9c543a05bd9ae1ce594a81739542a056cbd9508241739521a04c65082810873108040c6543290550f18ac1a9dc65a052b80061c7b7f2a28100186fedfc98a040061b7b7f29e8100ffee3725e81001869edafc6b0405e9ebafc6b0405be06197b67f1ac101fcbae7f1ac101e8b6a7f1ac1016d4183fed8fc6b0407a4eb8fc6b0405b2060efb5ff1ac101eaaa5ff1ac101eb01837edcfa6b0405ae060d7b67e9ac101f8bae7e9ac10169c1831ed8fa6b0405a6060bfb5fe9ac101db56c6e9f71ac101df1696e5f71ac101deaa5f71ac1 0x4fd89c09b82e1086017ab200063bd6e803258cc1667327754c63b041a87e87e02e1486010b8541805dd8df1525c86814bb003b610e0148ded0e5c86814b80018e6062e18fc032580c15745e86340b87548042e5d52010075412047aea5f196c1954c61b05e8dd95dad3d5d06582c1a95c62b042e1c86010b84108051a52bdaee1f714a811aa0002e151010b85438042e10c601543961b071950c64176012b00c854dc2b05b901d5086010037190a0187dc64a054883b61d6016352e326b7ff00c654505b98ec2e37196810ed8538042e150a0185dc64a040060851075431804f531620b057c42e14c6010ed85480617718e8101907082c11802590c812eb73b0b8730806a53086c1739410a04000c64350590f086c1631c20b041d0c42010250f70ac1074731018816991c8d88fe0057f16300c7521059c825d48601010a81c454747e062827ca93dc2b040061bc032588c10ac753962b049e1ef00739642a04259086017ab063e4ad40190c94102dd7086c1b75dc1b0418fe62301d254c681419530a0421d0420100ac0200025d0c417b40087434042c87ec06f81f2439621a05001fa1df02a5ec9b99fbd9f8e6a00a800c6521058ed594c0ac084310805ce594681739541a0429ea5770ac15f95eda95c21b05953086c1651c20b05bc87c150f086c10874308049439510a05bac07bc6ba)) (cond (Nat.blt j 10) 0x43d54e504281004f900e41b1062759631a05d6590e810f3017a0196d7ee12067022c7f2510d99e09b8f81c91cc10e99f90f9aa078c5dd71392051ea7719281061a418273210da404f10e59468113c13900a5c4980065a5791043a6a44c3f19b06fc8a1fb90c99d09a8cb0ef1c81cb018e2062f8e817a94dc3b0485418651240019675e27e8390d19e05c4026150414376a1403e59a46f0895fadfe4183742f6712673b96fd72932a7710e81a93c21b04025cc4411071256ac476a50ca41653c21b04e060f83f400094313050c7082c10fe1b0004c42150c6012f91b000193b5b600dca900508d9948ec0259498142666a1630095424050a59cea5770ec10ea63a1ad1f67bc7ea27e2fa3aa6ee6fa062f0183a3600095302040258c481653c20b05d2594e810b80b4096431805fb44a8485fc43fc4ac3f069007e826c539621a0421d4c601004b5d650868127473e0e2021d370ec12e8666654c32b040064a419311e87a27ae7bc7ec0bc13c87dc62a044e44dc1b002e1cd8100a9635055cd4ec18616ad4ff4336b100c6525049b21f7196810b906100c6425044c01d418a00b8743805d0e58ac10018ee0ed87180403b66101015f83721c60100cb877042dd48601087521806dd718ec11ffb87c65b041868953c62b042e1c420165eb1c6508281133542c60b050a80063c97d42959add0f18ac1 (cond (Nat.blt j 11) 0x44e8584063f0679121776e72a3061dd0ddded7942ad2c5bd4caddfc3410c5882c1410b800678819ea63d0a94ab6ed2e34002a589417ac1746e42a006198b0e037e5344b26fc3a44347a47784ae6f23286e82a60e4061d0183a1cfd8182e5260963108041d4c420152c1350c3843b61ce0153542313d07e136133125002f02e84bc1f44f1089ce59068124012e0b87518042e1d4e010f606b06c1e610150c4201743921b044f82d84a405b7731960b044f42e1cc6011e9018b819b31666b6272060b0183806199099dd93e01e9291bb8dd9da9ae89d018300609019c186a060f8bb8c175743961b065d370ec106a3cda01d86f83b5d52010875408046e95258c68110281d7718e81135549310a045d01a4ee407625ac76e531960b040254c4c11710663b60188c19a86af13b6ab26d0ab70b8c3ec1bd1d5ae4bbc18330096540051c1ac8aa0183e009653204187d009651204999fd8991ff8fe1cf1699da13a91d9b80da1697dc65a0403b65d012580f5060f8ce85dc021d0c810085436050c6582c10eb08531080421d50e01753961b046a43b5d4e01017d8197b063d0f2b6060c81872063f04b99f88e9fd01891a1ab0b891b1ad8cf8fb9cc9cf881bc0095101044121643c20b045b54650c28132d5c00f82818320690fa539641a04025040810f5006759641a043e03cc3d06060b821d4c201 0x106be41a83f0e066f8c19d5258ac1533171469066943177063ac18bf13f33d33706a17d46b543962b0419ac016f4a884f801cc408101aac1a3061ea5ba49b418e31e506bd0187d6fb1636bf00c9653058c018f26641732019b81018a8062d1cc81ae50640f60854218045f519cfa419ab0771a107512e12212d2683a5063a650f086c100183b62136da9dc42a0405fd060a6a7714a812f801a8daa54c58a58ec3720860100c82030419316da8c3b4032480c10093202040324c9414a44a047e3ec125645d83b6a1e010eb820804193c4383be436065e8197252652413a1774aa4a61c46385f4063a09814e8183a00c5425044c6e3715281021e9486811324a0b8eda5a0406762632ea00c952505fe56940068857e98b0192406198e6762b8063a818bc62e13d2c8b003188181a8dc62a0489803b6a1010f10806700ee2b4062a0a0bc2c5a10b10a8196e065993e93e04b85ae17718a8184dc62a0440ef00c6505053ecbcdacce8c69c3c1996e37192811220059499849418b762700031880c15f1719620a055c03e40667067d019ec0b3305fde9dbcd2f52e52d50fdeddbbdc9dbf5bddebde8cac4aacebccccbb43bc187f061c418656924213a7245990945a440c5d4e4230ba0ac0ed8748043a00060dd7ad61725d0bc594501591d258c6810e90b8741804390ff8e908ec19600003194d41163)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x157a0a31ae01bbc036a54c113aa95c54b04ac49f1cd5ccdcadff45ccdccba179d947102c1001a78069c01a3e061ac29402a59541064d818fa009652005a941867009654205b886a5fa8dc1ff1f985c08890a03b614a010a21b94a31b3067955c406e63018fe06cbcd29ff90b818b80a06e8132686b81922063d870c1d96064c018e652c4a02e4066f02b7f254c64156d36f0648c06ea069a41f81fc6f12811f819e2066e9756c1740dc8538046f8dac5f46c41d53b615318ac17e07206362a485c642a04196f4216c6d40069946063e0192813d7be6fe1a12a267a1fa1a94e6634065b9a0c6886d0dba55318ac101af81a6313b7bc1018f66fc2a01f8064985fd9e069d3918c8196c61ec818bc063a01b2714030c80017f542507712926f3fd066fc2ac2a45884d85849f0ee418fd943c61b0406bb062b41a321277e12ff1056f96ef068c061a06eb1c8245f9a9da945c85bc19bd01ae81a77062b01a31126660009760304199d85bddbb4800da97306a5f18ac1a97c64b045ec1a2b0b97438042e5d0a010b97528045d9b8d9fd9f45a859c19b501ac81a377db98972216a73a7b063866a065881b1ad03f818fa063a99b05ed3e158030626e22b04b400da87305ff418b1064fd1acd0669c5539179063bc18ed33b16101ac01a3575b907636063e19a85e54f818ae063a1c805a1bb9ce1eb818a2 (cond (Nat.blt j 14) 0x418714a10688cd702b4aa41969072065d54cd167326f6bb061a50949cc18ad361064ad3cc6ec0361d541875dc4b041a2d00db857048a0c34622f360366063b003ae55010eb8748048a13c2d5370ac1068c43ad50e010a5003fae1e010feb7480538c1a2db8ed95a042847f000065327052001b7407206f0618d1cd3941a210e55ab49eccdbc19633c187f3330619c1fc6dc9eca0659e54f70ac10107b136d0658438cd6ab060e4fd498da9418313af061f4cc4cd4192706dc81c01b4186147106da0186b5ef0619419a10eb8718046e402e1c48136febfda8a041ec3fadc60106cacbdc80792750658455f55a50075310046c254f706c1b7ed95a0407217a9365063fc192b064e42ec5b43b478cacc1a231a61a55a31f8062dc5e42dd0860122fb7ed94a0400628018a4246800739621a058901c46b402ed4e5067840069fc1b6306178183246206ce4183c5e000c320204183500c632705e065813085d5fd9cb06e59c01bdac878569878c187c36c001a7c7418f5061e42e1d4a0106ce4192e064f818e80b0069a4c24036615811c27f37291b666d06c6af1be5a35b1061e41c41ecda4dbc19a307c2720b06690658d2c5acc19f31ab57f5231b301bd02b9bd8582e3718e814712ee066cc19a917400c6527056c28f718a815a30774357ff72b42700ed986048a82ac5cdba12b029419ee1a6 0x419b201dec1abe750ecbad81e73bf376066cc42b5062c5ff52c51bd1a41a7b7e1a43dc2b041830420530875a43b041a67069bc1b4c95dcd58cdb8dc007783bc066c0dcc1ae02e81321e4060d8a0feb73804cb403190841060b0c942068f0db41ecdadbc818fc061f8da0ff007753b9065fd712f1e15235655693292ab063941b756b5009621604706a9198018344bc081a722bc10db418244b63fa0059d4bc010c40812b6001a6f2b9643c52b0499c076f36a2bf446ec1af7113f4a941b6f0093102041a7e63a060b92d86f41a380698298f70ac124076c06be41af4a64dc2b04d3b1065b4ebc19750668c4946dc1a313620097323041bccfca8018f04fc33c0699802a594c1061dcfbc7b9e85d8418710ed7438061ee992816e374dc62a04c90006aa002ea1c8187ba63a05decda61e994e81fc653290401e612867a4ee276001ba80f9064c42981b7e061ec28c18a1061dd89529c1a290667e73a3065dc18db85aec18b3061bc186736742b3e52794c336d1e52371270fa6794f947f4fb4a1275068d41a3d5e75e923a288c48ac8e48e018e5338063d42cd5533233539954dc2b04c38d3682800647e53a1065d43dc185afc186d429277062c4d94da41ba60a40a1061d5294187914193d00b8752043ae1d6016ce8d60feb7580400600f37e137d065c5d6b506184efc2801875064dc1ba207d)) (cond (Nat.blt j 16) 0x419407e70a34a10f43311018b7060d5fedfb4fa4183b060a50e41aab12a06acc19f9067ac2d419656f13b6749521a049a8edc1b96a96d01abe3280a03b087c654a0407be066e01b630a047e32e645e08a9806ca0a241bb006a90ed41aacb73dc2b045062ec18b17fb7f127e3a113426c2a2067841a33067d419e72201cec8ec02c6a4f186c11bf06581cd15b90c05881ab8339b7dc54a049801a2907477974dc52a042ec07b93291732253fb3fd3ff3b400b97360419f00678819ba069ca5cf70ac10bc3ac2ed1ba064f55a4ea41ab3063950f48f018bf7fd0707334ed0722f17af23a3752ae01ed81aea067a81e01b2000db8710403b2dc8147416e2203002e1ccc15613672e90648c1bb306006606b8d9fc18734fba97dc3b041a7c066f1bc81801ab087b743a04be40250c84100943250463aab7dc63a04d9037fa43406ad9fd32a5502414e36400669819e046c3a71070bf00d9751055d4bc0cc407aa066f81b2f0098731047d5f9def4db4482df19528157c3743a02c07a7066841b2c0694672f70098751047c803ae1d4106b88198b0628c1879060b5fd5f8dee4998032584c123c069b0da03ec9a419ec066f019ae73e0780eb72180475315773372b9a93c60b043f9b88024c40013c1ab1069fcba6a754868137a00dc527061f715281001a63374372064843e5bd4fc57e6df714a81 (cond (Nat.blt j 17) 0x419b7173445e4e914f40060801ba526c06b987067f818e406dbcfdc6e84942dc1bf206bb930e21770f419198fec1a22067d81a300967a2065d01968064c10c8cd93b16c96c0ce81afc06bd05ccce48a08a85c8ec419b6405e0e8d4f007ff3fa068bc6e4182126b3e23365b10ba7538041afaa7dc65a045c092252273ae75dc62a049fcaa4cd9fd8193201fec1ba00688499c1ae1ca973290419f80689018be06da4fc4025cc4c10b0009732504b0ba1b27fa063d818ec0628018362b9973c61b05c3b97b13f93310ba72180419f8067b16a0cb41af227b101aa476a5fa00eda74042b87fd895884a88197976d7b146906984ee48d4fa0021d518117a3b23717b20698807f31ad23fa92c60b045b85b0f9dce5086812b93b00094203041a2052c0854208045885847dc0067a1fb82c08e81a52b8e2c1936301a7c14f943063b0187606088ad8acea7194a81068945a4f8801a64303a406890031884c10f001fa819fe06dbca064c9ad02b08d81895e08b01f5ec81afa6b6062a94c84641b29067d050c5851c1ff8187a060c2a4f14ac14ff7295b90770790019fc7e82019302340aa57622a7b007b06be1ad018a8b87dc3b041b260ed870805e5419f04a62350953108054b41aaf00dc92404032484c1069c5ab56b42dc8a0ef818e1061ac182113f2ab3a712a71486815b6070061c81ae032a3bc 0x1063c8187e06efc53c6d0cbc187a381ab6069e9fe8025d50810dbcdcdc1b6b0f86213200854108041a6a7aa5fa42b0018672c1a77063069fc6c01bbc061dcacd2ac18ef1b106596a5f182c1061c81b623b3543972b04606acc1aa57f7009743004c8e50f18ac12f77b9561068e59dc03b6550157e06bc03b550e011b97b5673001860101a7c2ac701a784a4061f86ac18e806599588ffcbd58b81b34267539742a054e508681060a80060f41a63070bc1b2b641a754a1064ec187b061c4aa41931a97c61b04c84e062b018e4065893b0c92a5718ec13ff06cb49edd4f18ac162206cd8e9c8069e8236e066f86d92b81ae83b77fe192500060e4a951f4186d2fe061dc18e1064b41937064fdd7190a8106088031d48c100952120418e606b90ecc6c150f186c11ad3dd5318ac1010e5d4a813ee7fc00183127da9c654a04eb50812900060bc1bb4060dc6987a49ec1c2c0631241670dc7528041abc5fa069e8025c84017ef06ca4fc5e8c031d40c16ee439652a05fbc19330dc7438041a6a754c60b04031d09c13a509754380550f10ac100182506fdc1af33fc06bad80e71bf271302f01a2318183946b06d901a27067ec7b4300dc62404a94ee84f0fd81a70060f81b0006ea0032595c11bc12761e91df8196a064c8192a3384ee4a85b433c0f606bf819a83f7372068c84ef2550ca412fa229))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x13c98c19e7064cd3ace0ba7318069cf70ac10b546e4ed06a9d3bc1a7f63906df4f88c801aab63b06e94ca41b730dc7518041ae006bc0bd07c754319047e8fd54310905080021d510106ad4c57d4213bf14cc81a2b477066cd4ad0c5942c1061f019343aa46206b91192a5314ac10018a24e606ae81aea50bb81ae62aa063b96890cc5d9106b89094306af91f4fc81a28009752104cb802a0063531640b041a35066ccee40070ac8e1006c98c6588281235066e419254e106a9c72694e3069fd8bc1b79322069cd8b41b712fd06d9c1b39069ec1ab526ee973109041e8a065f9fe803b65d814760dc654805950c4241066a50f81ab52a1565539642a055e10a47068b81ab80a83fb001877063fd2ec1a7506a841aaf06bb492312e3009751105ed0fec1cb70ac0608019ea066e819be066e12a1d98eb2a57706c106a9454bb069dc1a6b6273aa06dc401d4c58127e2f91e70074312049ed5cd093250c42412ea06ac8fd40061c418f94b5069bc8acfd81cb2066d5d841a714b9067951fcda51e51f429c19b906aa4af4fd54f4eadebc0258c9c117013513613716b008a44c428866f5436071d43110d42063dd2cd2d41a6d06994e900061b81aa20a122815bd01c74435007531304014c408143212e5fa4200e42b842442f062f1eaaa5f18ec1069a40061a8890ad81981aa24ae1b3065a0193e (cond (Nat.blt j 20) 0x14720b9421806e79952810018ec065d139d4c01b2407e338067f019a2065a85dd9daa5710ec142506ed41bbd621477064c41b77571146fc6101b731c0063a818f21c1d018c197252e06c881f0cd81cba62a065b93064d81cb4064b16e01bec064c019b6067e819a03fb6ae6b037006ee01be057836c1be476953c42b0594b102c106dd01b24531c40b050dea7714e81319520a041b6d0018e4063a8196c52406e0ba75180549c1ae106bb41b2b07506394cbc3721d6012ae4a80d87518055a9dc63a04d2fa18fd91463481b6647006e98192c2136aa068981cf236d060a75dc2b050bc3ac1b3b4a4519420a051901bac6a266a628130064f019f6073c96b990b0c2c10764218040062ec18e30658c82f53d1bc19528544ff06b941b232753270688c19f70f1273294658828106cd85009754104031d50c1467063f819e8065b88d4183ca95c42b04d9170018b606bb81afe32249198fe9507082c15eb4323ef065941a6b4d1cd1d40062d0c80846806890193c78a813e81aaa4f806ac81abe06bf09b81b365ee5f00094211048ac89518c4067ec19ef0e926b749621a05065882813f500188f98025cc8417f106dd41abf008753604ff819f4381ce033b0019355c9e53cc1aaf4f106adc99c1b3563f06ea4cc83009431205094bc17980062ac18b3070e15062b49dd8e41b71265741b33 0x1001ce03fc001ce700a9603040072f0031d80c1001cf327e001ce22c1b710722ef066f42fc1b01ba106d957d49b01bb133610399bbc1c2b22c7bd0e7064dc1bad22e3e657d1cb94ef178cedf254c4241fc65109050d14ec8980061b01874009532104f888ac2dd506010709801d4408106e8edd770ec1b7dc65a041a65651c30b040064ac1b31068066cd5bc1b3506d8c1b730bd064b4ddc1cb352647b0605f74ba46536b1e13b2a4c424106b46007c06190186a06fc01ba287a643a055c4ae4ec076f346e54dc00250c8c1074e81d3e070981bba2a03a246c4e64e84ab06ea8a419520a07194c8241652c30b041bfb068f61d770ec1001923060f4192506ded5acaccea959c1b6b07506fa41b2d0618c1b3b36f065fd6a41cf9070bc1ce3068ac19b306fc72a54c241068f18cb142c11b14686e3a94d53b051901ba2419320a040063f81cab066995881b3646e4d7a90e01b280b02b836a37e06e98dbc7068b019385a4063b81a26631c50b04187997dc63a04182406b2ff3a20ed7418052d5d3718e812ec46333447d642c50b053bc006bf81ca5066813cc2a802a54d4106dfc0254c481c65310905195137506efca4a433553906bfc1b2d071f47a5afcda1b8699770ac1069ebf194824106ee50f81bf133c0ba6538043a994e014ad4f74e400fea65041b3006ac11b92b7f9948241)) (cond (Nat.blt j 22) 0x166466057253352a323b53dc2b046a8dc65a0763f196814b752f3b90fd8748054821d2a4ec1062f41d3100790fb01bb813e4be0ba5318043ad4c60132fa53dc2b07aff696812fe001a2d0dc9758040068ac3725d201001a2f0dc87480400689c37255201001a2b0dc85480400688c3725ce01001a270dc873804006894cf4006898371d4e010019fc0dc94380400688037210e01001a201ef0019f70dc9728040067d437254a010019f947d0019fa16b0019f10dc9318040067d43720c6010019ed00dca97040067ac0372a5410019e94350019ee00dcb80040067b00372a001001bb400dba7304006ea0036e5cc10019e800dc870040074849ec006e84036e9841001ba100db953040073f002ea14810019bf00dc754040066f40371d481001bad22e001d371b1001d36328001d3d2e7001d3c267001d6100b865704006e9802619441001ce500cba4304006eb80261d041001d2b00c9647040074a55980074c002a590c1001d2500c7647040074f0025d9141001d3a009764304006e84eec0065e803724d01001bac1f0001cfc00c9635040073e90b4007484fd000748002a58cc1001ba50098431040073d129c0073ecccc0073e802a588c1001cee00c8623040073b4031d89c1001ceb00c762304007488025d88c1001ba9009852104006e9c02610841001ba5009832104006ebc0261c441 (cond (Nat.blt j 23) 0x4ffc1a730fe073e41d3b1ad319650a04700c520304031480414220f57be26366907488ff8c65d4281077981aab00c3203054c41b76076f41cb4072901c76068990f4d8078def89e0a081c3e53543e3ea7e0075e93cc197c3e8007f41cf3931c20b040325cd411419ef2508c2859adfdc1c6b074bdfedcf714a81075913b43627a9d654a058cc007299e811b16fc0147dc2d41b71069fc1a79068d5aa57f4988fc81d695f997dc20a05fc919c1d2a0ed731805cf718a81007ccfec1e41ae917e281b7d3ee3f97211e5073a468836e50096527041af006a985d49e1dd12844f92a12d0011ffc1d2d074c4fe47c4806decfdc78c1ce706b9c5f0fb1bfd8e9a8c1c7706e9c9d4d90ccd6ac1aef17a531c20b041cea5ea06bd17b51fc3912902074f129c009ff41d2b5e506bf41ae5181b793ea6a3075f0fdcfd41a2327817a6fd63806e95a841c67071d56912e11ed1e41cbf001ae4141b783e96a2075ecfd8fd01a222771796fc6376a0071981ba42721ab1ee074a95c53b072a54ca411704a906ac81d3006ae12881afa6be5e9324079c038001d50d813b14b54b3072fd5f46946a56d81cbb00fc85d418b81e206b819f01c70072b81a3a07016f12e0a9077ec1cb4072901c74071a1be10e4dc10e0dc41c2a3ef079dc1b7a063f849c7a55b9fc81d2e06380cbc1c76124065815a41bac724666 0x15f377c533009b470758c1c83cc1ec1a615c1cf74b706af41e7e0ab060c403b695010ed5318041a6f0758c18294690ed831804318c65c8281421073bc1bd2a05901d23069cc1ce76b93f44a9060ac0063c818f0076a81d76061981824072b00441ce5074841d499c1ab70ed669060b59e018e966d731c20b0419f01a4067d8031c80c106c8c1d31076a41da713f061b6a1718ec16620ed4620ed8518048181cbb2673fb0c1db3008543405595ed800619c02550cc126751065c8281074bc04660e4ca97439054c01ca9076b58f400788c1afa075c81b701360619019e6074a01ae806ab03881da8061e2169d0e81007543305ee8fcdee02e5cc60107294cf819e5075b51cc7959a29d758ec12b2001950cc1a2b23706a9c2f5cd5563966863d066fc1af506b8c1ab9073f49ad9a6a7190a81075d8ff89ac255086013ca4201be00c5321040315084106406dac1b6106cdc25d4c6014f7a87ec5b0538159003b6a1814e6073d01cb6072a14942550c6011419bd52e081d7b219dc05e34f7a94c63b056fc1cfd17d002c98b9a63206ab8ab98f419b40a8062b81af206b816b19ad4fc1cf0072c81ca4719320a0419b952a117821d314ec1a94c53b056ec1cf9179008a01d744499800ad54562962d06b948ec1d6706aa6a7194e81532c20b07d94c82411ad6e6002a515397213488c19f70689c1cfb))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x107c806ac18ac438931c50b041de3481c25074e5e85be1bbd5f80073b81cf2073f82f0ab84d06981db412c1c1de6062b818ac062a81df85f7077891074e0306fe9d81bdc2ec1d3457d00d973304fbc1c2706cd41aeb4fe0b900ab04a84c82e97888d9ea85062a01de01a407790781d4b182c12401d0c9c10b3109b4207581cf01b3606cb1af16f4ba59dc598a80bc1480012712f00ca9330402a50d4126a2a70b56b46eba95c60b041af6064e10f81e63074b1cc6542c126a06194bfc2c42c81b3106c9dadc58cb91b989edafd69837150e01006dc2c4a8d2ac4a42074e41cfb6b15766b00ac002c12a86b001d90801572007542705307cb41c30126732a97dc1b041b215b22bf6212bc2e7071c41d2d6e776166a001cbe061e81db207388187c077801cee061f81de827e4a61241f60096537054e594a81073e9ea90f4e074c8bcc1bf072e06cb8025d4c0106f9c1b27537642a050ccaa8a532431760b043c0300c7425040074b5ca41be30ef282949dc3f4031c81c100c9720040325c1c100c9601041a35075bd0ed0e4025508c167f07b001fc9c43ddf95fedd0b182c167d6b4001f54f81cb3072fc9bc3d41921427078b01cf5072ed7d0afd4d01bbb4b9068bc007c26e06af83d01a62069c81d66601e7f073e12e02b08075e01d64073060c8182c0d1b04147286426072e82072c81cae (cond (Nat.blt j 26) 0x100c5423041cf76377215bc0628ee1f592c152e00816a405e8484bcc5e41d6b00974320597a4076801c3e06df9bfd81419f407882e3190e81b8dc43a07d90c42410608c02ee07f00c742305cc41bf10778d5f00243e871e62ec172063d93d43075901c6077e4a4201d01b6e066e01f705ff5ee078d81922531760b04c818e9fac00f81479018f41712ea4f21709743109056f25d318ec10ab07db01e32738b84c63b056c93d17ac1b695f51a506794006e91bb5bac1f3e003cc1f63077956d01e2508b945ac1c3977747d5f806d06e8c1f692f95e70758c1e352eb5ea003c8b905985a81d245d5070c01ba206dc01b66931c60b041f35076e41dbf062a5bd019650ae365069b41aa74ab4ad0a136a7729e812e647a47b5f5077d025d08601663661732c60b04031d0841a75c62b0499c1be2531c60b055b029d4c601431c60b0425d0c601081d387b82ee2ef077e800e713f6eb5e3075cc7dc1dfb0818bf07a2e00ad229076a40078a01dd6ec182c00adc1c23061f5cc7182c113c0e46e706dd06c01b3806d881d2e0cba80254c8c1074cdf8c1df9077dc1a656b307a078004e8389b941d6a274077a01d2c069881d3a068f04c02bc7a01df4074f9b9818f6121d318ec16686650a70768c88d4cb182c10af23b774002fc1dfd0aa6f9003073c01cf40be2b07626b6074d81dac6b2065d81f22 0x41a37663077bea1318ac1013518cc1bed072b41bbb00db873041dc8d88f01aba672b8da95a0598c1c3b201df706d9c466b46e73b076941eabb7da94a058b52a4361d0e01068a403c1db6073232238068981960063998c81e7c67ab7da95a041a2d068a41dad0d8543805d2e14e814f607a840298a81be4072901b3a0087216041a3706e22d23376026106ad402150981074d32a7d92c177ba87c62b06a17192c1075f41dbb064dc1a25079cc0086e40081ba5003075880081eba006c01b7a32a1380c1ba852807bad3a18801df0077881c7a06ac819be06cb9ceddd81e2207883f24c42410639c01360632220bb07ed41cb8068e81cb21ae06509ef17cd7f52801aa663e076c81da64b301552f701e73067fc1906b84d41881e3d0ba072c451ad071cc1bb306ea48ec7c93807941deb076f41dad075cd1a41b2f6af1846ee664062dd4061bcccc1db5069e4ba9d650c6817335fb07de1581d80036e1dc10788419f36f04ef5fc004c82dc1cae00dc620041baf1ee1a9452f01da96ab00d64250418a207afc1c6e2363225612e706c982e41dfa075b81ba41e01a47be00ca603056079b5e06dc55d419d0c6982c1076b837290e0172c33e009742305ce1ba495ad3e9f710e81a8dc43a041df2078a83ae0c6014ed65cfe0f710a81b8eda7a0690b182c106b814e21e908681062e57b0006fe8182a)) (cond (Nat.blt j 28) 0x402e1c401741900075062959d41c2f0738c1cef073c4282506ff42e81eb527927f077e59c4361d0a012002e1d081681bb7201df36a5550f81c7d6b307ab41981a716ad5bd081e23077d41de95bc5bf77d5b9002dc9f01bf83a07e615f077f01e2c066881a7407bb0007206fe41801f3e073b428210b607ac49ec1ce70709c1bfd681e6167a6100616a3201de706fdd4cd4d0dfdf94365c86012610d9742806a1718ac106cf00361d10106ec41df70d8421804197ca84c72b041ee5078941a6d001a81ac1bf2649d02bc1eaa06fd93078e914bc078d81c2067325e66e069896b9a919a81c24699f01a7a077f81e2e073909b8025d49c1009753704025d514177106bf41b7907b85e89aa1992e36a4e81b7da93a041817079fdee41a3f0698d6bd6b82e0c4201081b7a075c01e2a78006406bcd2f1de940018829c1ea2259881bf406fa81f2f26600ca95505a85df4365486010b95218040365d501060b8186c67b181e2c077b81de07b2719540a05ea8fdbf29502415a657387a543a04196f063d5e8c1eb101a06f881f271f163a06fb01cb4072d81fea06df01b6e4bd520077faa1f196c16767ad077a434a5074d40601bee072918e01cb206da01bea07d23c26227440dd41a3e076e81dae181d3406db01828077f07d9dd32a7d96c1b8d954a042e550a017a9401db9065a418ef07aac1d6b (cond (Nat.blt j 29) 0x5bcc1bfc074d81abc6ab7246ac6e453552d06fd01e28074c000af0f6181e27074bc032a5d41071b15c8ef81bf407bb29cf18ac1b8da73a041ee606ae95c41c646a9061a01ae00b97218041d3906fe40403c46076914f8442153207b9026a506ad81d30062a01bfc071a81abe064e00076943061a54b837194a013a96e76fc06ff01de0078e9bf81d3673c6f40658800aa073fc1c3f070d4ba8b9c9c5b981bed06ef41e69182e1d0a01079b01bba06589f91ba41dbe06af000a80a0ccb07ea4032988c10eb2aa2b007ac0015084417ba072c59f81ea36e2079941e350789ee36a5e816a1076b9a80507dd41cfa070e8b881b7627906ee81bb67367e86e5072d83715060106adc2e1efe1f710a810726f26b4066d217710a8107bbdbd01aa1001fc1eaa6790a0b0394a90aa9bb5bc89cd9edac8ed9cc96a81e38276063a9bcc1c38074a81aa000a9403041eed06edc19b16e06ef87da62a04007d0e2070959f41b01cf7070dc1c2f3548c1eb5068fc1aaf06a9dfcd9e19d8df1bbc926e560078f41df306ebdaf83076cc1bb3076a41ab10798f257d92c10762207f006ec01dc1a81e6c001eca943809fc1c2306a2d9ec1c2d52107acc1aa56746ed1c19af07bc41a7d078d41c3506ab59d89b14f81df1069d56a01cf506eaee3718a8100b8214041bf507ae53c9a9edf719281065079903b2a1e01 0x107cf85b47ee1f714e81062fc0079e8192a541960b05fe400ef060ac4d4ff81e6606e993fc1f2e07c8819e80729aa7190e8107fc403298cc1067a01c7c2b8141e3827c2f806bc12dc021d0d810669e1f729281060c290f18ac14e60679c183d064ac1a37060b418277f0003ac1fec12f07ca8bb81b9a601d60072801c763280f42b249c9c1eb807aa81e7a079b019c1bfc53672b10906094c901b7c06e881ba0008732605ba1bc98818b4f1e9067f419a3060941f3f068d5950c8241003984b0bacbc401508481077881bb606fa818b2062d002950941728b8da54a057ddbc819f884dc52a041f396f906b9400e3401c6e29bfdf079c819836f40b272206da8182f6e162c87da93a0400e1381c6c21bf5d079881c762b5401909c4494b90ba8bd847200c6a1ce82cc1b6e067d9cc1fdc1f3a87da94a05af1aec00bf2f46fe079981e7226fb85c62b04b071a456fa68d0611222e12e785da93a041f2873576d3f76217f387da95a06176a52815ed720067b96941f30002dc7074bcbe81c6f25d0fe2bd2e3078bca57b3e757c07bd448cba74c62b04bb8da74a04193707bbdb94d881abb7ee06fe44901e6fb8da75a05badba01ab884da73a041f2f0ed84180419ea06cc9cb81ba20698800d70f82b72bd7e2061c54e40190848107ba9ab56fdb816f5ba01ab407cb01f28067a019e672c5e55bc6a8))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1079a01f221360217699281158a9af01c700799818b207c804d0013817e07de41ef5073ed69699718ac1377076c81c2e076c1acc1de087da65a05ae4197b6b77e975da64a0699318ac1001ac1ea2068f01fa007ab81a3e07ea01ee4073c17d823255f75c1cea72f0629818ee1e507bc02a0a2c013107b8d7d41cef072e42901db106a07fa81ea1068ede981f7f07ab41a3d07e9d218286e07b9c2e950e011e21e372d5f546c071d81ed085da74a0418686216f307ba695318ac1767064981dfa46854da72a04006507aa01a3807e88d07ba97c01cea07f076b01e7c068d81f7a17346c0095430041ee506190b071c41e630074325048063982817c035ef0b9753805c986f001290a0b1d9f2a5d5241722071df29950241fc654090436994a01062880123076072ec1cb106185d883c51dc1931a75c64b040121060e4eb81b019a3003fc4801cc1da033400543250550dd8ac1061c82e9d5201a97c54b045ac60c18340670da743804197d06cdcea1bd8183473a07ad519000f90a2ec1c60ca74109042e9d0a01003d82e9d06010b974180418018b11610728c1e2da7c654a0400f3060c01f27067a4207cc41ea5067066003cc4e4182f07c9819ec072807e41ff61c19ee075b0ccc1d6a2c1e3e2f8422523079d81e6a07cc81bac06ea89ec507db81f6a07d99c941a281f27b007bb8db83432 (cond (Nat.blt j 32) 0x1062b01e6a1569dbc4196a074a01e725e2005d85c82841fa90622c2b01eef069fc1fe937f3d9801efd7b546d3230a1dc3c0928e8cc581ef77723521ba07ed53e9de81e69202062ac2f845a66f0063b41d2713f5e1079c401750a006139536a4e810678418251b807ecc1ce3077dd6fddb12f11c81f39077a41ca9070f4016f1710a907bb01a7c07f98df1f4c1ef476f281ebc069e01fb00a1d03b41cee0bb2dd3698a810eca73804193e073f9ce994a81079ac016b16d2fc0a507ba01e81a7807f8828700e92150e98ac10dca548041fa064025cc9c137563607bcdead18ddc01e3f379543862b053bc1a8b07bb1d9c2e9d0e01062c41e7f064dc4cc187f0b274da52a0418e0579005a05981f81eb507307ded4201ebd7f61028690e21ac07e9c1f23074a56cd00dfe4cf41df3074841cff072e5b89176c6e975da62a0401661640a19c1c5297da93a041ec1eb207de0507ae9fccc07c801eae069a81fa207d90bc86a5cfc46e4065f21f7296814a1061fd7062b81efb501e79061e836950e014ea064c018b1062b818b0004f8581cf02863341d7507807abc1f753802a5cd4107ad9fbd2ec1ff7069a1ecc1eaa06998da8025d50c1067dd8a5c061edcb81f2307bcc1c736b3764062b85076dc3079ac1c6510197f75da42a0418b66e0004f8a07407fd01eab06995ec13958b418740a4001c72 0x41dee201be00a0d01af232e0d87418061f298a8187ca63a041ea9fa63209041c3e417320a043610420101b07bec1d2d3e133619207e8c1ea5629070dc016b7e4076b8d0a0a80065a5907be41d2b0a2a01d3f067a41dff06fd47e81ff53bf0a58c1ebd0064213041ee007b901c200087426041ea1067d6df610e81069b00298c94100a6525041f2407b99d6e98e81141ffd0608c1baf0cca401f3481ef2075881a3406bd818313af06180a07be81d38067881d243b23b87fe7ad6e106b801c2e06b881a6807ff0282406eb81bb032832d7e42057bc07b901ebe0ae85ca64a04029951417f2b8ca65a04007bd01ef6b8ca64a05adbe990ca41064d802c1eeb073f613298a816b1079d0193400907ba41cfb0a1e01d2f066e41d39068acdd07a8ea4ebc5d0283c7f57a40ed872805b91ade1d6e92c187ba65a041c2287ba62a041baf06ad56cc1a3b079bddf01ff707ac69950ca41064c0192e7ec06bb25771928154dc62a052d52d800b40a0d01ee709df1af41c2f06a8c18b8005f42cc1ee633707bd8287e0a806a981ff006958a07c063b819ea060b81a02181eb224017c17a07dec2f61f6992815751fe074a0196646787a654a07d950c641005e02b8282e07b9428c1a7f7ea0c0361d44107bc01aa007fa8e81066107bf9ed8c9028780f128b0760635c1ef87734c1faa306ec1fb60619c18a9)) (cond (Nat.blt j 34) 0x140ef81d7b449a90a41b390a1ed08444e2060801874066cc1f81b6f0a1c41b6d501ef3541daf068e41abf067b50bfe9950a41061061c029740a0a03e8c55082811419723796a00099d0981b360a1e0d3bb0a607d981d78381dac068d81abc076d81aa83fe067a8286207cc80190c9c1543642b0418b206da8dd8286c2b10f6975ca4b065f29968177e1403e99141fa65409041f20075aa5f290a8116f00507e07cf81d70067881e6e066a819a80ed973805fce5f718a81654ca0b045ac1d65001e81f3a079a81cb6439076a81a7c075b1936e10282c070a03074e81f261a387ca64a040141e01f38076a01a7a5c0361cd010a0a41c257330669c506f07cf4607cfc1d693fd1a80608469c1ac1bed00a642507e9908241201ebf1ae071dc04dcc019a40d87318041ac1f39b8d873a041f3a07207cc81e62072b81d643f8420b84c62b041dfd073e4536c0d843180419c1eba071c90dd886811a87e7317420a041be400c729065f4d841941b41f2d078f41ca942c075cc19fd074fc8b8fb4fcc1beb06cb428630a0e41aff54b873a06d361ce8133b07db41fbfb5d873a0402e104810a0b41c69fa65329041eb287ca65a0617298a810d87528040361d5010d85218041d2101a07ca81881f22075a019f2075c81a64074d088c1ffe3e23e83bf06ef01b26061c18a8293e07fe018617ff441972289 (cond (Nat.blt j 35) 0x107ed850a2c81f762f7003a41fa907ae41d254a8076ec1a2d72b0769ceec292a681c01ded0798d1bc2a2252dd328ac100b9746053b887e257085b973a041fb20b85108041873068ac1ce300b874404186e101eb6067b81f2e94ca62a041fa5f298a813bb3b2061cc1b6e0718028b8001a01de5467767768062dc187306db41c3f0a2dc00e007e801df006b890e01d908201060d829f807abc1cfb47e076c41a23721075f4b1fd1310eb9738041941de207a901c7a464072907062b4ff86067c019ea067a019ec00ed75405d8c18ae95dc62a04186a7280ed954805a882e83fae120156e29c8428aa002e41f79079fc1dab067f44add4f286c13f67c1dbc071d01c7e0629ceb91994dd886810a6e4808742080429ef07a981cf24756f8075d002e5d5011f30a6850ec1eff06e74ca62a041be57298a8106ab418613a16ff0a554ca62a041faa2b584b973a05be028a10173e50b007dc01de006ac90a01da2067d01db6069809c50c10d81c2606d801ae66028a22d3a41827061ec19ba0a5701b7614806a7ac10e88bfa5d7192c10621217aa537421a0404330708c2b41f6d076cc1a3d06b8d43e2075fd526e42d06cf4287f076f41aaf425213981824061e019b70a200654330440667a80075423041b6f0a1941b710a1cd607bd57973c62b05a8cdc81975062dc47f5002a41f69076e41aab 0x1077ec50e30ca65480480790659028e207f3f0062801a6e07fd0197542507be12b81d462b107dc81c6406599c8419a1543621b0616e50e81067c50a418220a3b9db17842801871001d81972065850884941fe5078ac1ab52e60a38456ed078d41b27064cc2b01e2907bd52ac3c8c07dbc1d230ee43c621a05bf4da019b6067bcaf9d0b282c1065c41ead0a0ee17710e8107b0a3a81f02ec28a2001c84841fe1077cc1a650789c1e313f3381fc2806761974c62b065f295281066c41faf0a18c21d50a010a107fa65fa4b041de707df47b41fc00fc07ef01e763ee247077b81ec606980da801d50c01101a6107fcc1ac28eb0f8072c4187007ddd5d8706894193cfa6520904c5d4828100500975350428e10f707edc1e713e9975ca2b041de807547306707d077f01aa611edd30a2a81c7c061ac1f72061b10dd48681067fc18b80ae06ed400f407ed01de6068e0d891c41941ec1df807b901d304b347a736166076c8a141fe0062881a3a00b87340500a29c187d075ed350b067f418e8075f5cc7282c13f806d820f298a8133507cec1cef003c01fb0077881a34079a8f8818458860668a5d328ac172f062990c41ebf074ad2b91f402e1d50185b974a041a3373907f95509d82c17040a2f0be85a4182a00ef5c0eb07eac1dfb06bb518c1ebb0749d2a81dbd068bc1dab1e072c068c65f299281)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1070d81fa207dd81964006ca943290419a20a0901da407cd00081a7900307af80093b404e63214e01600a0801f30079c01e32075f01b620e70b1060065b818b7201a72069b01a6a06ed018b253906cf828ee106141dee063f41aa60a0b030a4a82928060b5b060a80250c9c1067941df10a4d419f1062e1bb9bb0013e07ff81e300e5181a68062c01f2e075e81a6a2ff794dc3b65ca01077ac18fa06a8c28350ed9748043b65d601079841aeb0a3ddc8c18b05b606b9c18b1069b41e6b06cf41969062c82b13841968060e58d019e0062f1e077ac1fed00953250419ec35ba4292a6e7062cc013907fe41e3f06ba4be828f565c8418ae078ac1a7d4b91d08c025d0d011be97ca63a042ba5f194e810074323043e0292b0f906f9d7881d6f063b25d718ec10b30a3f83b4013307fcc1e3906b8cbd028ef4dbec2912e49062b0187a0a4a4412000a6535043afe9950e4107dec3d028ab57418196900bc52c062ef3f84b6062a42926066d829200a10b746513007fc01e220a5fc28ec06b883a818e6066d01a760a0a212e98e8184b953a043c43e81f78571549621a0419653fb415320a0418b0004ac1feb078ec1b2d2c193907c0b246007bec1d67077f52c428fd0628c1967069c428e507fdc288fcc7103943066f41dbd07edc1fbd67106cdce19d72992810a3c90841937002c10f84a41fe9 (cond (Nat.blt j 38) 0x41f2407bb01dea072f01c24076a97b41a230648c2968070e01c3a5be0a680297a067881eae068c09cc1a2e84dc63a041f98cb282c100287946f3f1974ca3b04286607ba000633200a5b4297724287746d00b9752042874081c6a1c4079d81a7c0a19167e30018c1841ba506d8c1eb307e9c1f2d0a18c1df7a97c42b049c80066c84079cd50a186df699281ca9742905ef9dd0282901d066bc1abe0b507be0282a0b045dcca8c07029610a59ca00b54340429643e14380a5b8299120286606ad87071881bb0060f0509017106af01aac07bd819683c196700bddc17eb5da64a0419660a3a01a7c063d802e1448107f841ef9075dc02f3641ef6069c14801fe0067c4058bc81b7506ddc9069bc05c2a3406de01b3607cd81ea6070c02836060d819ee00bc0293f07f0a4f401d50c413b94300a598293a4b006fe040669419a285a643a042a3106dd41b332c1ea707ccc1ea307b942921076941c2b070b4283306acd5f41be9060cc2935067d3298c824101240bb01f216f0070dc1ba507beee17712c10a68c193c064eff190ca41643ca2b041a6607ba05c41aaeca643290402cb9c293e0639019a8066e41aa60a49828366f706fc01b7c10197a0c19e50e886c11c1fa9070f40241b68101ff4001b6b06ca41e7907bcc2829a93c42b040181b65066d02a275a0067e41ef72f0070b40190c4c1 0x10a6c029b83419a507dc09d029b607db81eee06ba82836241dec43285d973a0419e485d974a05b9d76791b0002a42b029b52c28e92819a207db41eed2002e5d0810a3995809c001d904815360a8c818781a600db87604be02b81aea06ae0036e14c107d9c282f0779c1de5547621a046ac2938065d7f190424133d0045314b00a38829ae526875ca3b072a5d4e4107c9028a200cf02ae50a59c29ab601b21101c6f56356207ca41c2106fec1f27069a41f7707dd402a4c841a65c32b041ded225064e4033a07f698081ee206b80193a5f20a0981f3e068dc03386570ab84193e009752305306bf0287c24553e07ea01bf666107c882abc07fa01f70077b836988601a95c32b041a74a62c30b0429295f4001dccd4ccc50aaf019392029ae3c1af80a1e144829a00a5d81c68071a81a3e066b81a3c066bc9e445fb067c02b72a4c8241fc6320904194296406ab81c2c001d8cc01ffd0a0841abb06ab47b0187f00cbc19a01029aa2c1af440e0a5f14f01cfc071f81f3207da01ff007f901bee0648d0f41c66068e819aa068e217698e810a8a63c21b0419ea06190007132d07020287134b009743504025d0cc10a5dc1ec19280054323041f7007db81ac031cc84153407cb41c77007543204fc4021d51410a9a41bbb07cfc1fef0649c1fe707eec287506f94186a06b94006b0691840a5d01f7a)) (cond (Nat.blt j 40) 0x41b25001de207ed028a6138067bc1daa073b01cf6065941ffa003a4e991e41882927061ac292106417b0a7ec1de10a29419ac137069b04cf2994824162c27006c88014e8c39c1fab2f600754350729d50e412a4007532304bb429f67210a3f05d800e60e40e30aca429ed0654ef2ab06206698707fd41f7f07d9c1e65074dc4c01d39071fc1e23066f029e30605040d854180419b3067ec4fc1f65cf28ac11e70038c3803841895e0aa1a101ff207df01d34079881e204ec074d82b267c19a312d066e5d45907282c107d8c1c7b0a7944d41cb30a90a60a5bed771928100de82f42f9f2a5060fc28fd0a7a428bf06cfde07e841f69066d829e107eed51569c286d0a0c41ce907df46c5a417620a04283a6ab344c81cb0077d028e8063801b41b38317620a061f698e810638800bc3760b93750a795b0a3e428bb68e0e1441eff07d9429bd060f01ff507aecba01b3b57100764220429e21c28620a1981af21e61a553297da62a0419e5f698e8185ba63a04b9c19ed0728c28e10a0f429edb8da64a041d740668019a884da72a0400b20b337136e36f0a2d0a07be140a3c81f3e0a6d829be4c19ab07dd81b34060d029bc1a63c1df2438067acad61769ce8108475e0a20a6841aeb071a400b067f0054102044944b400ae0a3b8af49d9dcc6d329cc42416ea43d002b02bc2b4407bc8e0a3b01f38 (cond (Nat.blt j 41) 0x4b06cfc1bfe069802aa50a4e02544001c7f87b954a044b52dc03ec12e1303ea0a5841af500da972042a3e06cef29950e4100654350418fb0678821660a2e828b4067941b641803e606bbc2a3b06ae01aac067917cc287d07fac1d3507fa41a3f541620b0419610a29819b506a88193475da63a0418fb0b80049db8c60018c4a01ab419b0a3e45841af90a2bc28b306db49cdfd003e112706e9829265ac07fb81f7406ef9607dc01dfc0a1881fea07e80297257e07ad81da6071b81a7422f0798a99314ac1066fc2e990e010ee26766b066f1ad81aa101f3be12406e8d50acb42a250a48c0150c9c1071e01d20066a41aaf14296e060a830da6538041fbf06ce57a428a9663060e81aaf06cb0022d5c28ac06ab81b2b06a881839a65c21b041d290a0b400e02bd06bc028ec003ecedc293b061f41d029391828fd06df4ca953419f4ca975290419f50c29bc073e81cfc0a7d82a2c737ca7432905044c84058ed4435fb828b406cc819bab7da65a0400f90f7503d81bc29345220a0a01fb207cf81e7806fa05073e00194c941653ca2b0445fe0689019b60a4b001d4c8411a54c00f50f20f3061d13f81fae075a02824079d07996842a241e5069d44801dea2b136448019484c1067a92844f84ec19b4652ca0b0419a8003bc283106ea41ef707ed4c86a5f14ac100b3aaca6532905f8836995201 0x1069f0283e3ed0064211041c7307a94042d069fc1fe606eaa1e990a81fc6420907f1950a41075420804016c0a9428069ec2801861281ba5005ac1c1263044296c082a7e066905a419c1cba0650a5c81b79069e800c5074ec0082a68002941d250738c0314c8c10a0f000a316842216606b121301be70a59c1983063b470ae941ef70a3bc28f30f30a28c1b7f27306ffd6fdd2e98e811780759829a20a5f01b41a74010810842841a4a06f94296562d0a0941ded077941d6f0a08c1a210a0e428290a2d56f41934072fc1bfd06cade07595926e36996812ea0a5e8196f17717653fa63c20b0429a7549630a04016007d3fc6e407a841aae064d098429f90ada419ea06eec1fa50a98d4f0297736a174141d6184a653a041bf807ea8282484da63a0698f14ac1004f01e4fe01c29070060c41c2b06dd4013d07813b0a1b01ff607ef81fa207af01dae073d81c2c077e9afc1d3c0a9b819c3d81d2c070a01a6a06aa48f02972067c85bc19e706798007713c13a7da0a9ac80a1ac1ff507eac1fa107db41ebb076b550f28ac1071f01c2a62a067cc1e762f753657c11bd41cb0066dcca8206cb098c292a06aa05f15b0013a076ac1eb91ab749652a055a819c187106b981b63004d89d05c40319504123006b8c1a610d875380400701330085431042a635d20a4cc1bb3396f002194d810a8c8282e))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x45e090a6ecdbc2a270638c2975069f01c3b33900ba752041ae763d069941a221029a40659b2a550a41064fc2a290778e54f086c10a3980472759642a05d6990a81072d428290a3e4287f62d653c40b04181bdc00680a8ac1ae00c19ef0a38c286d0a08d9073d49c5fe579590b282c106c8000691b0101982a29075fc021d50c100b8751047d5443d0699c2b22069946006b43a86bc18c2a26008754105fb82dd50e01442aff0a6c81ca00c1c78069881a67066a21ee54e815a60a6ac28bb0a1941f2b077f41ee701194241c0a1901be2070a988952e50069c6a46a91901ab6079f41ab1007542404297230b8443b80076212041fb10075212041f240a4b829600a2d81bbe33d07098cec006ac8296f101c2565ca64a0428b407fd01f28073981af25b62660a5901c7c26497dc42a041bef267010f41aaf0a5b0282007ed0032991c10a6842963101aef0a7b4580293f071df197f12c197da42a041bbb263010e55630071f84f01ff20a1a029ea32406298a017d01ffb078fcc0799d7d41cbf071f4ae01fed0a19c1bfd24017b17d17c06fd81aaa0c1bfc0a2b0283607fb01efc07be995328ac1072f41a7806a8c1e652a4005e41aa806fd01ff8381d780a7a16b819a01e800b873204032e1c010a9b029e2078f81aea0a4c801d48401069d060772a432cca654290699710ac10a484c5d50281 (cond (Nat.blt j 44) 0x42a41ce0481901a30267069c95e40319098106ee020a7cc29230a2b41f7707994197f065e401f112e1f3101bea081b3f068c01a7b070e0297a01ae029630a2c42975067a01a28068b01a2f4c01ef1ee1f14ab2418d7f02941a6e0ac982a225f81ad0a88040dc64380420a7bc1c6f0a2c42929065b81970065bc1fef2e1065ec29770a5ec1c2707294a7e3007bc7b028fe0a2a0282007db81e641b12e0065b801291eb0a20a994e0afbcdfd4e97d429ff181801a6b085430805a8029b6065e01bbe0c29ec0a3f028a6743ca0b048f4196b007a12942b200aea06b028ac065a801d90c812bb1bb0a5d41c21071fc47bd0049128c799b07d0a98090afa81a660af901af52051840a7e8de82bf4535753ca2b0418bb0a6c428a106ffc1c2f065cc1bb90a79c1c673c6a428a9071ec19677bb2b954da62a0429720078c1f11f81e8500b9756042e550e010a8ec1af06664c19ff102be50a1841a614429e30718cddc2a2f063ac297d06a9027fa069b81a2b3429ad065bcb065a42a33077b4c0a3c400fe06cbd4bc1dec0a2c8293e068b81b22006fd1e81e03f51f01d91067f42a390086541042be20a0f81a3e5650abd85f47074c8e0a7806f4dd02a2c063a0297a06a841e6e0a590652d753921b05d4e98ac175b943a0428ad067e0287b073f41a29a6431090404741b90722c1c02a330a0e419f7 0x41ca46b10b0901b2b7e507680806b881caa13f0a4e82b3a653ca0b041e290089c8a4d0a8c81ca26af0b0881af706ca5af040a4e028e207ea01e7a07da01b26541ca0b05d07282c10f1067e41d7c002f4891380a0a8bc1c7f06c9c1beb06bedab02bff06bd01b260729450dbb41e2f0a38c29a167d06eac2e995201136075e84981e2406af01b2707df0022213f202a2d071f5aa82bfd06c941b2407afc1eb706ce020f80788c1d790accc1abb13800706cdc1b2413412976206c9c2a3e06d912d000b92204bc072842a21182a2b071ec1b2306f9c1af706cc41b2229ef01ab706be801950c410a7c82a3e06ba840c2b3006c8c7c88e81c62070e029ac06bca13698a81002d87fc1c7e0a7f81ebc0acc01dee067b42f81c600a69804b91fc0b5082a27071dc1af36a40afdc1aff0a6ac296f0a2f41e2723706ae419ee0a5b419ec06cbc1ded012dc7ec2c42a74069e87742bfe06f3ec06c068e1514d068c896c1aa711b902c2a0a5b828bc07a801e6e0789828ba0a5f81b302e00a39828b60a5e19d1d52486c1070981cfb071ec1b3b0f87e8067e729904241007e07e81a42b81a770a9c5a0afeca19806a9120dc65380403194981068cc02150c810693e6065f019a20a78020a7d81aef0a9881b640a4f81cf67ac0a4e81c2107eb0192f0029250a1941f77074dc1ab6060007d47ccd141a2a)) (cond (Nat.blt j 46) 0x1142a7706ff82a650aac41bb20c2065b45cc197e073941efd7ec06bc01a6606c981c7006bb87a8bfdf8c80a4bc1bb30759403cf9c306dcdee028a8005fce4fe34197c07dfc2aef07bec1eff0a2dc1c7b6f5875a64b041bb07e906bb41a63071b41aeb2fc070e83cc017d23f309813f01efd181ce10a985cc428b93f50678cfcc5b56b8bac187c06dd83614c601069ed7b8ad01b711fa22206088ccf190c4241ca64209043bc36990e01071d4023d4f71c5e08e81cbc0a8f01ff20a79029e80a6801c7e071d01d3c06dadbd0efcc9d6a41baa3ee0aaa0fc000828b90030aac80082b6f0030f0078a8009bc406c2013c08d88cc1b24102a67066dc1b2c0dc946c029bd07ed41c77071b4296506dac2a35072d4296f0a784283385da62a041b22008c4206ca82a65601b220a7841ea51ae0a3b428f50a8cc04ed2315c2a3c072b1ae42c2c06ccc56fa07a901e3c0a3c028ec0a6881cb211fb41da816616406baa997082c1078c428330b843080400e722e0828ef2140a8e41ca906cc41bf506c944901b3c06b941a654c8d000e622d22f4e91d30a8e01ca806cc01bf406c901b3e06cbc40a8801b3b06be01ae4082a2e072b81b270a9b1106cc49a029b60a6e81c7007199006c80022e0d206bf01b2e0a4f4283f07eb41f6d07da41b2b66fa65410904c98016722a401ee706d802e14c20107af82a34 (cond (Nat.blt j 47) 0x10754108043e92d01b6c06ab81fe207ad82e41aa943506ab41be107ee00587b4d06dc86f418ec0abbc2ae30803512c1e0f07b2af414168581aaf074a82aba85ba64a04a8e993086c106be81eb206ab01b39072e4200907708406af4d9c2afd0f500c60031080c100a0a190029500c4213040201fa50080749801c2aa5007076900241b81fad0096fa00b0a7c402829fc00a0a4e4028296800a53906ce402840a2b002c29fd00b5350a4e002df0096524040241ea100807ba001c1ef90060a4d001429e50040a88000c2c7f002738009c06ada26e07cac1f2714297f0a4a428bf07fbc1db107eadac43066a01bbd37806dde1d7292c17f50ada01c7933c1ac0a2c99d81b7d06eec1b7f06be42f4ca001a926e26b609b030a5f41fed0a2f4292707c941f2973d67f5fb08dd81b7532b3ff2f706e88e06aa0b841b7e2bf0bc360009b06a09a9526b4c28bc076b9c90297c07fa91f16e41f3606ef0ff8532a06aa01b220e8009b1499626a1a7549a41f270a9ac1ceb182062d428210a7cc29f70a79c29af072b41ca70728c1d6b06de81b7106ee4182832f0aaec6cc18f347b0a1d404d5268441f22141b7206a9825d50a01073a42a6973907e9438cdc91e4306edc1f330aad4361c860106d8439003428bd0ea06c8401a2301ce607c88b07e882076e828bc0e906c800403f0b1a107c84a07e842af1 0x10020c1b510ae4092a600306207bac00cb881a640031c1afe00307120ed000c707036b0040a906b88010af51c40142b2800606b0c88401d8251c001970a5f4018ae002e5cc810042b66660036e90020ac8800c500207d06bc0016b07c2d107d3d5c0181038185a07e5cd07a841e2706f981bbb))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,true)],[(18,false)],[(2475,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013f00fed9504007300fcb95040140372a541001c8036ea441001c01b4032ea44100c00edb860402803b6e10100800edb820400b900ea9840400b700da980040000009f0403b6dd0101e00cb97704070032e5d4101d00ba9770406c02ea5cc1002f403661cc1002ec03661c41002e403261d41002dc02a61c41002c003b7194100e1c032e9841002d0036e5941002c8036e58c1002c0600cb9650400cd0024800ac000008f04032e58c1002a4000037c100ba9670401c02ea188101100d98610403c0326184100d0a000b9861040340365d84100b00c97610400a900a87650400a700a87630400a500a87610400a307100987650400a106f00987630406802a6158101800a9854040069009875704006700987550400650098753040063009874704006100987450407c0261d0c10018002e590c1001b4021d90c101100765460403c01d950810000000fc100a9832040480261cdc101000987350404402e58d410040076536040000002f0401d94c8100000017c100edc25040100261c9c100000007c10098723040000006f0402e589410018001cc850101e00732120407001cc840101a006321204060018c84010160043212040000000f04021d80c100e00c2105040300308404100a00b21050402002c840c10060072103040100188414100000033c1005210304000000bf0400002bc1 0x7b7084241009cc6af2e484241009c48c261c84241009bff9884241009b7f1884241009afb1884241009a45f32d8842410099c8a6e588424100996614842410098fd94842410098719484241008fff1084241008f7d9084241008ef19084241008e715084241008dd95084241004b83b6ea201003c4372ea201004a83b6e6201004a03b6e9e01003ac372e9e01004903b6e1e01004883b6e960100394372e9601003f83b6e1601003f03b6dd601003e83b6e9201002f4372e9201003d83b6e12010069c3aa61201002dc372dd201003c03b6d5201006842a615201003b03b6e0e01002bc372e0e01005ec3aa60e01003983b6dce01005dc2a614e01005d42a610e01005f81d950e010028c372e8a01002f03b6e0a01001fc372dca01002e03b6d0a01005d01d950a010059c2a610601005c01d9506010058c2a60c601005b01d94c601004fc2a608601005a01d948601006c82a4c8601006c02e0c8601006b82a0c8601006b029cc8601006a825cc8601006a021cc860100698318c860100690258c8601006881d8c8601006802d4c8601005f8294c8601005f0254c8601005e8214c8601005e01d4c8601005d82d0c8601005d0290c8601005c8210c8601005c01d0c8601005b8190c8601005b0150c8601003f81d94c201003fc59c03fb714101c0fd00edcb504016300feda50406003b6e901) (cond (Nat.blt j 3) 0x4036ecba876904036c33afc987690401c500da96704014ad8010aec0108fc00ca8c008a9000858803623302a9cb98769040329371fedc65904036ffed965904032536dfedc64904036bfed9649040369fed8649040336ba87649040334322c9876490402fb363fedc549040361fed65490402ff275cb965490402f533dfedc63904033bfed9639040328ba876390402f4c9875390402f526bcb965390402eb333fedc4390403202ee98764390402ec98754390402e532dfedc62904032bfed96290402e923ffcb96290402f6ba876290402f42e2c9876290402bb323fedc5290402e1237cb965290402b72fffedc4290402fdfed64290402bb231cb964290402b12f9fedc3290402f7fed93290401affec73290402b0c9873290402f1fed63290401a9fec63290402ad223cb963290402a898753290401facb653290401f8cb6432904027d2e5fedc6190402e3fed96190402e1fed641904027f1f5cb963190401f3cb953190402732bbfedc2190402b9feda90904026f2b7fedc6090402b5fed96090402b3fed86090402a0ca8760904027e26cc9876090402652adfedc50904026b1e1cb965090402612a9fedc4090402a7fed64090402651bbcb9640904023b2a3fedc3090402611b7cb9630904023727ffedc20904023d1b3cb9620904023327bfedc109040277279fed210904027522f (cond (Nat.blt j 4) 0x1987c21b0404703e6b96c21b04047d876c21b0403bdb65c21b0403bbb64c21b0403b9b63c21b0404a7a8b321a040461873961b04043f875921b04043d874921b04043b879631a040439879621a040437879521a040435879421a040477433879321a040429437651a040473547321a040471537321a04046f437321a04046aa21c60b040468921c60b040466721c60b040464521c60b040462421c60b040460621c50b040420376b96c40b04043c621c40b04042b876c20b04036bb65c20b040369b64c20b040367b63c20b040432621c20b040430a21b60b04042e721b60b04042c421b60b0403fb876a90b04042821a850a0403e5872960b040424821960b040422721960b040420521960b0403fe421960b0403bb874920b0403fa219750a0403f8219740a0403b5879620a0403f4218750a0403f2218740a0403f0218540a0403ee521760b0403ec421760b0403a1317650a04037f3e8217650a0403e6217640a0403e4217540a0403e2421650b0403e0521640b0403be421620b04008a9002f23753bdfedc9690400653bbfeda9690402ec3713b9fedc8690402eb36f3b7fedc7690403b5feda7690403223b3fed976904032026bfec97690402fefeb97690402fc2e3fcb97690402fafea97690402f84ff6a5da4100bd8b832ea5da4100dd0e97fb61da4100dcbf6e1da4100dc36ea1da41 0x1b65dc3b040271b64dc3b04022e26ea9dc73a04022ca8dc73a04022a98dc73a04022885dc73a040226a4dc73a04022484dc73a040265b9dc63a040261b6dc53a040261b9dc43a0404ebba9c63b0404e6b97c63b04056b987c63b04056c4e2b96c43b040238a5b983a040236a4b983a04053054a983a040561875963b04053f874963b04056f53d876943b04053b875943b040539879653a040537879643a040535879543a04052b547653a040534221b96dc2b040561876dc2b0401fdb95dc2b0401f9b65dc2b0401f9b94dc2b0401f5b64dc2b0401f3b63dc2b0401aa75dc92a0401a8a4dc92a0401a674dc92a0401a454dc92a0401a81ebb9dc72a0401a6a8dc72a0401a498dc72a0401a2a5dc72a0401a095dc72a04017e85dc72a04017ca4dc72a04017a84dc72a04017854dc72a04017693dc72a04017483dc72a040461ba9c62b04043cb97c62b0403eea97c62b0404bf987c62b040436b95c62b0403e8a95c62b040432b94c62b0404ba430b96c52b040429b63c52b0404b3987c42b0404b442ab96c42b040428b95c42b040426b93c42b0403ffb63c42b0404ac422b96c32b0403fbb65c32b0403feb93c32b040174a5b982a0404a1875962b04047f874962b04047d873962b04047b879652a040479879642a040477879542a04046d437652a040161b64d21b040471987c61b04046f))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x406e9b87ec6b0406e7a87ec6b04062fba9dc6b0406633a1b97dc6b04066137ca97dc6b0406bfb87dc6b0406bda87dc6b0406bb6a9987dc6b0406a26eaedcf65b0406e8edaf65b0405fccb9f65b0406e4ed8f65b0406e2edfc95a0405b7a8edb5a04067e36bb96dc5b04057887dcb5a0402fd87dca5a0402fcbadc95a0402fab8dc95a0402f8a8dc95a0402f6b7dc95a0402f4a7dc95a0402f287dc95a0402f6badc75a0402f4337b9dc75a0402f2332a9dc75a0402f0a8dc75a0402ee98dc75a04032fb9dc65a0405b9ba9c65b0405b4b97c65b040566a97c65b040637987c65b0405b1a97b65b04062e676edcf64b040321db9f64b040672ed8f64b040670ed7f64b04066eed5f64b04056375edb4a04062a2f7b96dc4b0402f5b95dc4b0402f1b65dc4b040621987d64b0406222efb96d54b0404fc87dcb4a0404fa75dcb4a0402a0a8dc94a04027ea7dc94a04027c87dc94a04027aa5dc94a04027885dc94a04027cbadc74a04027a2bdb9dc74a040278b8dc74a040276a8dc74a04027498dc74a040272a5dc74a04027095dc74a04026e85dc74a0402afb9dc64a0402adb9dc54a040537ba9c64b040532b97c64b0405b7987c64b04052eb95c64b0405b652cb96c54b0402a2a5b984a0405b296b874a0405ad875964b0405ab879654a0405ac279b96dc3b040277b95dc3b040273 0x5d0f18ac102a12d8ec1849753a043b6a1201007532705d4f24ac13f61600a852180406372e0e5d0a813f500c7425042a1086011b50250f70ac14e1fb652810a874380404750eea87b43b043b6a0e010eda858058caa16d0ec1739652a058f89a4fd54dd90a813ea2d94e810ed75380520875218054c5902c175dc62a0421cc4201372739621a04047562d4e122c4a763d2f6743962b052b15914c08e5d2594e81437621a054b078c2150c601084310806a1ed96c1a8b654a05d5258ec1531620b0421d50601087531805505882c10ed754805d7718e81087410805c749631a0402353674fe017d42a1cc601739642a05ce50868153c0138509ccca13194a8184dc52a054c42b006a5ba8710906a1ec86c1a87b61b05da9da1d98032d8541008721404032c414100cb20106a1ed8ac14ee5221f92f100037189014ec00c62030402751f546a0c3fc7bc06f717c2a046f0003190d414ef4e7643c21b058c7082c107431080405fd00dcb34051a0032cc8c100fa1cfbb6bf26c101cf3b7f2628100dfaeb72628101ce3b7f2de81017c9bce6372de8100ddcf86e7729e8100dd6e3729e8100dd2eb725e8100dcae3725e8100dc2a3725e8101b89cabb73f9ac100eb9ca3b6bf1ac100ec9c9bb67f1ac101b93ae7f1ac101b88ebf6e7f1ac100ea1c83b63f1ac1018ffae3f1ac100e95bf3b5ff1ac1) (cond (Nat.blt j 8) 0x617718a811594f18ac14be217ed232685dc64a044e805f31e04ba53b3e22a800371886010065212042dc03194941a8dc65a0407ac4bf0dc8438055a81956c8032584c13fe07b37a854962b041dc1d88e42d42a10c6010fd439521a04dce9ee54e81a7b954a0418550e586c11bc0a8543804042a62f107e0077d7a15306e86e65200682f3006432704182f07f069113ec1a8bc14fd6d450c1990a18b61f710a811f501df92b52c4182d0a8721805b9150ed871804e0dc871805b80ae418d40676bc00a8742042a1d0a010a874180402a1d10100a74360401d0c8416f6854963b0473c6c8b6e95e14112f05c3b61060160036a11c1491532c60b045ce93714e81017d8fd45c4d0002a1d5010a87548042a1506013e501da91e5ac40194c9c16ae2a70dc984804032588c1875c63b04690db9aee54f18ac1a4b953a04cc0587dc52a045957abd94c82411505cc82811803e600c52030612548681417520a042a10420101cdd1a9ceda812e8032590c12ac4e92780dc9858058a87b63b052cc032594c100cb6430403258cc14f456a6761e927f2336b2943c62b069ee50e81323859421a04c2a60095423041d5086010854218048aea16d92c10a87518042a144201517320a050cb182c1f643209061f710e8117e0150f18ac1f654329061f71528112601bfd2c8032d8cc14e116a3b1d28167c (cond (Nat.blt j 9) 0x10ba133064136759621a05e1370ed97580590b0c2c1c64320904036e5c016a67bab74dc3b0404651670b4843962b05eededce921d370ec16a46a2541630b0610b0c2c10ed502bc4ac4a17d0056906a0dc8518042f82fdd25886810f9a5b974a04295086010aa0e543a7c3d99ee14b0c2c101594186a775062fc2d179d0f81c17e61f714e81009762304371c8601531c40b0500691210767a1142d02d42d8031d08410f000c42070505d882811ac01db5b4322b406c12500c640304031500c10a85408041f43d870f9517420a043e945d90281b42c40b05b5bda76b94b05db1e8250ed0ac136c00b875dc4b056dc05b40b1071425653c40b0594b102c11801d94c4176f765557e579c813d0cd90be1ddf1950ca410028428905d4c2810bc002aa1d710ec1875dc3b056b579ea17712c13f50e5654c32b04bc04e01ec2dc2d80061f91842a1c4201007310205cd21f718e81859621a051ad0e5886810fc33841cdf190c424100c632304cf16f58c49b003710dc112462c5b6632c40b04472a1750ec1653c42b05ce400a85318042e4e0ba7390b833200187a48b859d80150c9413f0332438167430200319484100c542404300c642404fbc58c9850bd8891b4066d4ea87dc64a04031951c162b15032469cc4a18701eedc900318c94107487dc62a043b61d60132072d853962b043b614e01 0x5d4e58ac144dcd30ed743806a2e5528123123a331469653c21b06a2d90e811fd26d4633af1fba8b943a05c943e57b0031884c1087421805d3718a810149078dcb49895e041fd2241fe543621b052c4895aa13fcbb5ce594681008f9ca948c9a0ad6a2e5d2812653f097dc63a06a2e4c68100ed97404c65882811f74aa0874318045e50c5482c101790ab50ac7f150dd86c10dc975806a2e5d68100da852041c0abc4a888e5cf086c1a4b973a0418280a43108041d5bf50987d9bec3ac8de17718e8102ea1cca414f3873dc2b042f44f84fdbdc58029951d8c681547310a048c40644950c6582c10f40753108043c214e586c100fb5be039c8ac8a61658c6810d41e537e175176177517620a0403ea7fd9854329052008754604e00f9dfe819190f14ac10ed8438042fea37192810ff1a64ea84dc62a0548c0a7b543a043d6d5370ac12a2003f83fc4d44e80062b969d8ac19c19230f87b90648439539029d886013029c3e43e029029428c191ad8bd4f9528c707a7e80a8753805ef61f71968136d670c653209041d50c601083e03e44bc4d0036c3b80767eb016812f43cc6063f03c51edec8021d4c4110480382a1770ec14736b4076652c30b04057c849621a04372106014b70780ed063d83ad1d4019484c107a23e16e13b44021d054146f3630a90074102042dd086012402a15101)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x17b20a60963108041bd4c7082c153747972c019c47bc1883b6a1e0140037249017b57ad2e12e200c9213041f56a4c53172836d0c790f0ed8748056b12b90f12a03c42806c8ba0a98b9c5ec2c804a50ed0be1e726d1a12594e81653c20b041d803194d41163849631a042d4b8801b10a84308056bd0dd44281651c20b040065b849d580e2a618c317620a04047a0629d2a94f94e83b61ce010fe873804a8802a1cd010bf87ed95a04186d953dc2b0480629818c4d4ede0e590a8109bdd2a82b49c88f0900186a839652a054f9dacce08e98a9da45b82a0c420100c6425060e5886815b1011f94c89e0bf81e078c991289ce5486817ae23b7663336277641a95af16d003ad4e05f5eb50dd48681003b6152012f9061a818aa16a0a415dd91ed2941e032ff1b6268543762b043841879541c804772f7232224481908894061e819d523f58ea41a58649c8da528449db26547d23576032d627431650b05cf5d23b788f16a00064dd8c0280d2f506198025d8cc1062954e14e81c4b0dc63180401d8c4016f726c2ee0fea818043faa12010fea85806a2d8c6816c1953a91e89989948f5afdd8c9908fd507082c1419630a04f82a2e50681018943721d60152f0742e92eb535746982a5d52012ee0eda818048887d088ea2e5ce814c7c6a16d8ec1061a01860391965cf70ac1543dc2b048ad50e58ac1 0x400763108047e903c7e401d0c44122b00874140406f427926322e0a6060c8032480c1060e4298d94ef001d8c4812889c8c4bcc8ba14e486c114a0a5310805d0e486c100a5434046b40731920b04190025d0d410a54318046a400609c182f362361054310804d88043a0dc6438054a401d90c01859643a04294c9cb95885a8c80ad3d907082c1109a058c2a14c201537410a0401611b4654c21b041d50420100413e1b1654c20b04c5d50281008fc4e87a14c5d02c10019e30097643057a98f1eb60e5906814f92f9079317640a041f80062a0192637d064c8e8c3ec2dc3b6a0a012b72a92b8a8b972a042d83a03c8025cc84141fddfbcc8cc90380c57a76f4244282e74a5d7712c10097541043a1092a2e54e8111785e914e590681759643a04b9c05b83740eb0b826f2bf0085434050c5882c1322085310804d753961b04ac405bd3226fc2b72b52b40e00be5737644af431c20b041d90c6010bf47ba87b64b040061d9c80dacdc4a98298aa4a9c38818f4064813ad3dd3c42a029cae003b65c810ba0639421d50e0100fe974042a1d5258ac10fe753804a9cfb9d7719281b43dc2b0424ee7fb23f23e0138cd8cda49f81f8af9ec8fb49f1eb806e0362062cc18f31f70690098751052c418be20d9c2fcab81ec9f09b8036d954176b5ae07b061f4bced5370ec1a87b54b0424ea0680018ae7ba) (cond (Nat.blt j 13) 0x5db03b60c6010620ed972806553182c1831960b046d20e550a811b400c54250610e586c197dc54a04ad0790d9cecc0068bdee1ff0836d97c654a04cd80068edda8187000c960305cc6582c10dc973805fdc193b0075430042a5d0e01974c62b05b542c60b07d95082410dc5438050d000a742180422ac001a2f7ae2f67ee386f94ad1b4c8255318ac1001a2c068b5cf1eb0bd0031d90c17eb2e606184031d80c1007640005cb82942a1d02012ad1214fb6390dc983804019081c112106bb4027627201ac58c4ddc025cc9413626ec6b22a826c003d4196237557b06690fed2943e169418b230d8ccc0ccd8b452f627b2f44ff1b2537421a048fc9b01971a5b973a0696e50e813715a00019227ac064f83d89f4bc49cea3b65681c6542090418a6954dc2b04c5d082810b95438043c95da0e548681002e5d0e010ed97480479001d50c810751e416426d2730018f7065d4fb08e053242683342721e2262588fc196323e0019743eb2660ec26723727132326133323e1e123d541962001a2c721063d419730f70b30619c183f3733740b41303c2fd7a9efd1d01a8212e6c0061998b4dc818f40d4e53b468c1e0de45b40319514116d26423b26e23e001a296fe370060f019703e70f42382a32e326d2cd848887076378545b9d658c6811bc0ed851804b884ec8ef25d0ca41643c20b0545d0c281 (cond (Nat.blt j 14) 0x101d90196598dc52a052fc07ef061ecc6a6060dc18f1067bd8820c7182c1068d08b8ed872807ef7ed061e4a060d54b0021d5081066ba61718ac141a8818ed5e400c75370419ea5fb00c5435041a2f150e1c8681408a1d4b182c1318520a0407e500dc9800419b2008431206631952812fd950c6414b0001aac7e200c762305ec1cc018f100c7325058f56dc19e26b15ef5ed7a100da524041a23067e473a51ab0dc754804031d40c100c75250418e6438752a066371528106698006a8d8d819bb07a1340819a31853af568013ae617592c1754c60b05dec0538742a056b5df403b6150126d0ed5438058ec000ed98405f881a67001a7a7a9060e4cd1a98021d4dc132e16b066e00214c9c185a873a0459cfa45069a418ac7a60f18ac132f33e2e006794a0a8542804c8819f60b723c1fb09116d63775be41d4b63b001a74060cccb9a8059819b37f333b1690a873080418a86850732610703b373b3a3007430204bd9498bc650f182c1839421a041c59800069b818a40657ee060b98d54fe0e5c86816f262a377001a6d77c060b0c9c18a22e50ff16d1bb625973c60b05bc01b02a5c8601631001a69069a9de5df4182932467613a13c066a41a3c7e53347e9331061c4b84187f44181d99cd1bc02a1d4a010a975280437254a015634b94b506032013e063b8be51a4bae0f714a8172e6ea 0x1001b3412b001b6e009760304006cc81b2e062c4ff46fc18ad00cb6530418f000cb62304fa81965a43b62b050a90c0bd8031d51812782b40c1a6d4614ee0fa0f913857e0e0839752a048941e89e0006cb0183b005432304f94988372552013e600a84360491ab46f21bd5095950c424106bb92f14a91948ec984891d3714a817ad001b25060e4183b062943ec18a106394192d064ec1afa06abc1ae50764bc73e5f857807a2fa6de068f418f9214265144583faa0e0122e15796a1370ec1425069fc0060d92e418e2062881cd7d41938064a9ced8068e854498add318ac1061f55d01aa31b22d7e835e40ad42306986a2dd0e81001833060b818bf0705f828187f5f2064d41927738541a3798c642a04d23e06bcc18ee6e9068c998437294e010eda5380695318ac15e03ee742c60b041e8c6108281067e44e94e1c868100182b0686e213e064067e661318ac12e6008542305d5318ac10985438054f0006681ded5a663710a81001af006bc41824062c0eadbf43721ce01065a54b63b043633501a6800c8737047bd50018220608018ac4a3061a1d53f0648818f47250087210041a2398c652a04e425b75c62b04af8031cc841062f1acc1d17d41a2806381ccb182c1a8b753a0401d50c413e400a84340661358ec1067cd060c82810a5410805521c8681066da61770ec1528068cdd4f18ac1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x59e801d504414e901d5318ec117357a415320a0400669819ac0019a5066bc00668019b00019a3066f400668819ec0019a1068cc0065f81a3c00197f068fc0065e81a600019340dca878040064c8372a16010019314ea00197a0eb9858040064b8db40064b0372a120100192b4b50019290dca748040064a03725d20100192a0dc8748040064903b00064a45b0006484372a0e010019201ea0018fe0dca738040063f46dc0064803f80063e83bc0065902e614e010018fe0dc7538040063d837250e010018f843b0018f90dc7438040063c0372a0a010018ef0dc9828040063b43725ca010018f10dc7528040063bc371d0a010018ed0dc7518040063ac371cc6010018e93a80018e80dc72080400649803b6a5410018e200dcb80040063800372a0010018be0fb0018bf00dca7004006480036e5cc1001b3b00ca977040063d403b699410018f900ed965040062bc037255010018f700b9852040063c88d4006ddc1ac006de91900063c802e61081001b7300cb64504006dc5180006dd10ec006eac026190c1001b7000c764704006db8590006398036e4cc10018e500b983204006380036d8cc1001b64467001b3d00ca63304006d950c4006df8025d8dc1001b7c267001b3d48006cd8032988c1001b3e3f8001b3b00c862304006ce82c0006dd0cb4006ce4ec0006cd0032d80c1001b360fd (cond (Nat.blt j 17) 0x106af85d41a240669c1b3c0a97428049b400d97548045e819bf0ed98380400698c59c18b006ae45bc52a106f065b02999919897acef14a01c3d06dc54e401d4c0813736e1953c60b054d212e54e8137d061b4013d6250097323040075885a419660e1971c60b04598193906e981921060ac8a8b921a06a2e5c681b74c60b05da8196c00193706e90e843faa0a01a8b721a06a2dd0681a8b541a06a2d90a8100db74104036d504106bfdba1bb9bc14f710a81b7dc42a05d7710a810ed5308041b355a7753b60b0400b9462068e41bed12f1f1074275070c0183216b1ff859721a049fc453e4e373317156c859743a045a929cd88c5508281013994e96ac5d10e5c86816ab6ad115e94dce901837004c44c8192e063a8025d09411bb5701bf06085aa55b82a550e0176e72a57800ed954054d879d4d418210019e10ee2ef3a1066f43a169c1a21125128069dc4b819f12c1fc906ef41f8fa0d8d6881a836b0975c62b04e995ed5b56d8012007d06eedd0ed8ac106cc1becdc018271f211bfea2dd528157117537b439752a0401784b5334431760b0400e057f0fd12653d42153f06ecd7e853ac06081aa0653e4e84ff76c1732419da81505d82c14ef0019b30be57d067dc3ec18640679c1a6d12706ed41bb306ec4031d0d4153a17053c5f7973c62b04ea1ff1a92125c86815394fa741c60b04307d 0x579001d4c4812b82e23ea062f8be80069c21d7192c13715a42e252d006c819ed4e52bb06af0be0be41a285f02fb85d974a04031d514156b733001a6b17806c846e01a6706aac59418b27bc73a0689425d50e010ed985806dd7192c107f2fd7f7081c285f30679c1f80070ec1a6717406bf46d01aa722200a853404b5ba7290a0369067954e5d0a81003e01ca906a906946dc3b690e010698c5c01af91b006bac1968061c88e8e141d387ee3f754fd8d84036a118113c5e9066067f2dd3186c1a8b742a0419bf07c001af5065903cc1a7f1a31ac06ffd7cc18a227c0c495c9819bc5e8061e14ac226b0e50bf4a752a466070bc9c8b80006bd06ac1a3e069f83bdb06085ec419f8070b84e0984980aad2b4006f841af3065881a3d23800c7535040325d5c12a60f95e70074212041b6e125d7192c10d97538046b419f2540068cc1aed368066f9ca89d83a09e0006bb0193b22d06194688197f069d85e818e33a70ea17d1a3068c86b4ee03908c5d4f1cac10075212041d7d751c60b04506fcc700ba871042e1d4601269276724067ad7c83882dd6ed1e61365ca814370038c1c74068ac1ae57ba3e31ea3e26feb75c60b054065fc006b8c1932069b45d0ebc2ec8a13b45e41976068a44d01a2d21c89bf20ee5ca8106e981ba4b87c65b06e1f192c12264310619c30b8421804fa5da16d40)) (cond (Nat.blt j 19) 0x41af72e30f816507d06b9c7d18a4cac40cc8c01d0c4813232fc3285b30648ccfd0bc8c0bf40062810d17816bc017106da819bb06ef0bd9cdc5a8dc54a05b919812e9aa4006bc85983cc6071d81ae21ec4e23e31c9ec361d520166c0aa069e41bb906e0f1c97f65b041ce0002e5d5201073e41aaa06ab81aee06d901da613f16200975350418207a00ee4bd08754280599c1a7a0a5066cc1bf846c061c4be41ca64722a8639070ba61314ac1004f81aa606aa81aea06d806070f84ec29c186d063d5df41a643bb1a40d97218041c65cb182c1478318720a05698da2617192c122f13d001ae51e9064c8fd84e41cea13a06a946c81b3b1f206a84973c642a05cf194a81105f5fd1dc81a3d69b702068882e400074327058b02e41c61071d48f1d2643a4764001c2406cd84d05b850668c1a7c1a706ca07a47b41aa006b801ceb18c850d02e5cc601070fd8cdcc7182c12aa33f0fe47c56a44c57e0669c1bb206eb075a32bf775219909299a0198b46e067ed89c0070841b3313116b00c972704197f073841a781a306af07807a41a7c168481ce70b9721804bf10be5f190a8197c652a041c69070e58b4a943e5591594c1d5e419a206eb41ba70094211055f4ae5dbc025504c163d85dc42a065f710a8163f74365d4a01464067c57f40070cd7f81a731a006acc1b294333a15785a61001d50d01 (cond (Nat.blt j 20) 0x106ce88f81bb02660616c1d6b1be1a372d0698daec1d26070d97073c1794b42b6e05ff43b066ac30669c18ef072f0186f657d80254c94163606991ec9ec17e1a881d335f25e566b068881c270a47f0001af42200669c606be089819a90a75438041b3706eb5ba802a1cc8129ecc336a668070917db257d92c1466726001b3406ea819a71323360658c19fb47100d8c7d41b3d77600c954304032548c106fe418e646e6e4001b302341796b1341ce607585c8c1c2c070e81cfc17653806e988f06d01a3906c808a88c48d41aec4a8543862b056bd9ac5f18b0a065f29ced8ac11a30eda73804366a070846065e0361d0e0167d06ad1cb44b1a81dccfbc01f287c654a05ac59ec36a10e0172a016a19941bfc76b33aa7dc54a04006c9889d50ed8ac1070e56948a401d50d81072e96bc1ae01ec06bd07f81caa072998b8021d0d011e9ee14e8142306184036e144163c63e06fd5da93a179d6dc006af01ae006bc01b201bc12c0a6975c63b041ca5072857b001d0c8c1072d0187d00a7434046957e9bc29f19528100c9747041bf76295b762a060c018b0637638060a1cf8030d168074941ab61e11e206ae87a01afa1fe06dc089c1c7e16e46e70e0a0071e81cb02e64324301b11606ed522073981c2406ff01bf666e25a804068e42cc1be866500543270725fd92c10a26e93c006acc6fc1c7742f 0x11b833d06ca1f8c006ddc9ec1b370788819e2062a83f9da01c650a0001bec2a0072f01a710c1c74071e81b3626906dd81dab0f332b060fc006cd498d2062c81da026226806d949bc1b7527606fac9fc1daa06c8c1b2146367f1c1cbb072841c79075841cfb068201a700690eda2180402a5d58100da871041afa381d341700629c308c9c3bc0074ccac02a0006cc08f402ea1d41a75b64b041b3e268678073d01afa074e88f018ab06db89c81bb627706f909e09e8eb05e9c881a771b176f754961b0518003b6a08142a6e06e1a8b952a050b99fd3801a7667e073fdb981a34069e01c39007421105d4e50ac1666132a8b942a043a9d4e012e27e206083abf6de81001b3526206d949b129dbb41cff1a84f8171001b3423e26106d901dc1de52c1d26074881d20073f98c818ef6a80c5073a8206bc81af0071c01d304f76aa170765001d81de406ccc980a074958c41d21063b88f41cff6a700a8740043073a01cfc07406bf88a98e043316f5475063adfd41ce2073e1cd51e81c6c4f5a4b873a043fc006bf08a01b30073a08e88f41b6026406ea09a41bb6067a419ad063c59a818bf078c81ce26396346250da874804695cc818e8074ac1c69070ec1cf500a7534043b69d2015e8a7d853a05ee58e57e019690819ef6605fd5297a563c001c2362e7a443f001b01b41dbb1a806bd88841afa228))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10625a606e98acc1bb62ba070b0b89ee41a237694e9074d84079b8fd0789cd4e881abf1f9071c9ea59ed4bc1da2072e01d6a07598dfa96e1ce81076b6e1f98ac1001b732a1070063c1f0da8758048981b2e0de876bb2628106d84022406dc09f81b418ed71a956801dbb06ec0ad01c262bd0c3d99d43dc19bb1f07a3072e81cb2072b01b0fc59bc1801d602f566906ce1e858ed8b825e03f05c19fb001aee071f45a42e0006eb8ac819fb07090aec1b6e27c06b063ada3a706bac1a733691552a1ce810690eda548041cb606684182d0ba5218040070801a6f0719162b706da81d6c43a872a0449c19a40c1cb30ba421805dec1ae7062ed9c4006d9c9d419018e44d9f19981db22951a5075a41bfd2b43a006b91bc01a6c06680cf87ec1dbc06e9caac19f44ba73a3bc070b41d2724336b36c0669826f86706e906b9818a25b7072a46001d6806d9818b9061bdde44a01ca8001bfb2b106ab81b652732b206e94dac1aff18206b919b818b83c7d92ec006cb01b642720964218056ccdba5c64b06eb61d2810728c020ed091e036506cc1fac006cfc9b5c062f0b67463e076a802a1d481305f01d6006fd0aa81aa700b9732041cbb1f1076c81b7d2a1067a92c1cc0ec81c2356d2702aa07284ef81d2d2e26f520d8c1b2506bdc036e1c41182e1d0a01a5d874a041ab95aa854972b04eb55365ca81 0x41b2d3253ea2611ad06dd81b72985c60b041cfb32b06bc81f00073c802ea154106dcdcd8f9c1b2a001c62241ab106ef12065a41d703a3064d41d68067b4a981b6627d06ea0187b079c41bec067cc1eb42e92f9ba8543905521d4e81543872b05adc1e667300768c8a85841b2606d9c03660d410a9521804196c065b819be0feba4805bbaed95a0419ba6c0289f81b3e275077cc1b6c06ed01961075a01be4067ac1ded2e12723bb33d06da81bf8073a01d0611ac802150cc113b984dc3b0400831c1dea27b06cec9c81bb1064f81d65077c01b6906f8419e83b806d9c1ce5071073b41ea96a606e8418f206d841b7d2a82bb2e2070dcbb87a47841d7d06c80bd1985cb01cb507585da0be80070d867b926e0c1aa106f8019e73b706d90406d981ce4073b09e81def06da01bb0064f41d6406ce81df5075a01bfc2ba073f05f41b622fc001c3515ee09b40329c9c1069fc1bbe06794ed41b620fda218041b63073841ce9277077b01b6506eb4193a075841b37077c81d6506fe4adc1ced0ed9848041b3e2f8001b7b2a906eacae01bbb2bc2bf070c41e018f80675ab79ac0607aac1d61074f5abc1a786a0065b8193a068b08847edeb9aa41da7073941cb7075f43b69d6012ed5e26a6a7d843a04021d0d81062adb99b9c19e909ba1afd8d5989bc41873019dc1ca5661061c8006dd8a901cc18f3) (cond (Nat.blt j 24) 0x4cf81ef806ce590799c1d7606ff8f065841d28070c81afb06cfc1d2053a942a0418e8376a5dc42a06a3710a810ba5208054bc01d480c187a943a04025d4901076c46ce9cf18ac100a7542043f6e9f596c1a7dc42a042e9c8201002e950e01077981be4341cfc064cc1baa073e81c7a3303312b206cb4aa0e1a2067fcc06d8c1b311be0094325041934974c60b04685a943a041db553a972a049d8d9419f5076a54c60b041b3c06d982e5d4a011a6006071ccca4ab01b220ba8728041bbc23a771a87c64b0419ec06cd02ea0860100a9c6801c9d9418f4001c6e32506ee01bf878ac819ff064a41b722a9541abd10d076e83073f01cfa06df86c90ea5ca8106cd9d8c5d418f2067c81c0006f99c065cc1d7a071b1306aeceb4ac01b702a706ed8b8c272a76b06584b076e0193f075c819f7078acba41b3b071f01e2506df81bb2062941e7b0649c1ea11783c197907698ceced0006f95b065c81d79071ad206ae8eb019e4078a81bb52e806ce81c7b2af06dbca981e2406df41bb1062901e7a064981ea02ef2ff32206fd54d819ee065901da9205ba8c65b041d3a074801aef07f0a1076c01dae3a90659590eda41805cda92e4868106ad400719cbf81bad5c18a0381ab62ab078801b79532067a8406f84196e075d4ea019600749c1b6b2a2078981d79070b4bac3aa1520116b739077b81d70 (cond (Nat.blt j 25) 0x4aec40cbe8b00c942304033200eda8404ae0ae81e3e071f02941d7406a841c6c37737e073c9ea8196f065cc03b69d0100eda5404efd7d10fc5853a62b055801e2f065ca1d698ec14ed72285a921a04196c06ce97dc1a62001c76078e1e901fc1d6e069ecde81cec3a2078a9c897bc196f7fa7a96320698d8cc1b396c0070d41f81d6d066916071d41a7a379073acbc01d41a8032509c1581e285a506cdd7b4bb452e673a921a05fc422e90639987fe00ee1c26b0ba5318040071c29d318ac100ca757057001c2d07607594197c33b0738cde41b3606de81ac32a9062077cdcea50a81060805801d3a0660648c0073841b34070ac1d01d63065e81c6ba8c642a041d3806485c06456b13e7c032a1d41060077bc0071078a81c6836c07bbd9c02ea10e01072f4dcc1d3f06fb418c1b2c43e07cb41b6e06e0709c19761ae47400c974505dd0506652d2a47bba84c62b04ec4206cb81d335c18fc001b41c243325e477606a066842ea1d601001c6207891dc01cb806b074e81be8781b2743900c9725041b24079d81c211a8071c4bf5e069981970074dc1df5402a508601472942c60b06e9f592c11cad00329d54153a921a04029d4c815240075323052849982a5cc601001bf8070e0dfa94f18ac17690ba5308069d7192c1537420a042e9d4e01001bf26c1d2a06ee01ca8381af742917916b2ee 0x12a34f5070a1100ba544042e950601160342be12a5ce8107a898a18f81b3b6383332e709894306fc41ba92c1aaf264001ea10ee076f41c6b074ec8061a83bc51fe001ce40ed076f01ae9074e90ea4868162226106ea81daba4dc52a041925001c7d0ea076e4196e074dd0c5c82c1317520a042e90c601952c60b050ea54a81001c770e4076cc1968072ac1cbb068e0b9c1e6106dda1ea54e813281ed2601bc7b7079c000e2076c41c3f00a9742042a5d06013200729c1a32078cc1cb7074b552a5ce8100a754004b840325cd4106dbe4cb182c1085410805ecc0072c42e81da906ad81c370749cef81e730ae0ad06dd92a01ab838be844fc07177e7f306dd0af419b63f60760cbbcc85a973a0418345792b7001e71072bc2e01da7070d52981ab64fa7f107494ef0025d090106fb4bdc79c1f390ba874806a1f18ac1181821066b42ea10a010650084321050dea0f18ac15320ba83180478800b0075fc1c2d0729e16a5d28100ca85505ee0fac00ad073e8ec01d7c070a82801b6947b07da81bab0ab0718019312a2079981d7a07290ea01f2b06095ab1e74be018a11466040600c2a5694021d08410603ef4b7762063f00071881ca20a8698894001c610aa075e419b00798c1cf73ad0709c1f41b6647807d9c1ba80a868bd41d77061f82e9c8601501841ca03a4060842e9d0e012e207c3342bd))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x166b062a8196c2a706c67b37206832a06fc19a00073904c41e20066d4800a9542045f13301d27073dd0901ab207b07ca87c65b041d81cac075f10cc1927141c6306fb54825d7182c1070f04b2a3194a81a8dc52a041deb06598012b077e81ca8073c81d22075e05e0187d06bdcc8c1be76744a33331819a9001ce112a077e41a30075dd0b86073c4ff81aac075a87c63b041ea6260070fc3841d20075070072990910b19e080095427041ebb070aaa1318ec11740619018ff065dcca82ea152010681725c1af247e06f88006c073b04941df4069dc1e78073f01b21072e019a9077c8fe41d724283b137c3603380a14d033f063e418a40ba754804b07ae41eb706a9a12a54e815fe141c251255318ec1065d8197807f1bd0628c187406299506582c106afc18a706eec7001ce7120077bc1a72079cc0254c9c1073d81afb072c819a3075b0d8c2a5506017f200c953504707aa81881bb7a75c63b04c94ce818a274a921a0400759cff4537506fe83e81de7063b81c8d941cf1077a41af6072b4197e3f33f5669843a62b0418710a433d184e41c99ed9c0289d2a54a8136100c952505206ec59e81f0186c001ca90f607794197a073b4fc41cbd4fa974c63b053c81eaa66476c87a954a041dbf66b01a072e8f94ca215298ec132532d072943c81de1065d81c6f073a4fb4fc01d3f3f53f6332 0x46f8a84ebc4e18d8c01c072f41d2b43914e9e1ea592813a885a964a041d394663c1f25172078fc1fb007f801ce1101d25431481938079841cef075a51b51c0187c6e921d2a58a811650ea6aa0629418e96ba2793b1018072e41d37464341f230759d1ace170078f41fae07ef81cbf00dba73041d2242e3c1935078f81cec46d2c26a87e60628dae01e3a2770e53af0e80639c016e07eb01fbc581cbd075943f41d3506607bac4f0369cc60107481f074905a8032ea001072d519c5818d152a58a8112e0da75380442f9061d0382e17192c1b8da74a041e65001cfe42c072c06064b459c1e36073901da6467076d11a91ac1d2e071f46c0790ec8e84193d5676280799189ee1718ec100d072b81d2c43984a963a041ef7074ed0fe12a58a81064a41cea37a073e90a02a590a01073d50842a595201161078c019e500ba872043d41e3706b801eed53a962a05f84eb02ea14e01a85c64b0433321310b85438051e419aa061987fc1e2101ec8186e061bc1e26065d4baae3715281004e41e28072d81d30434073b028150c1eee53c7b0061b01fb77380ea183b0186d0789002108481065c84d88f5f63001307e073b84dc1e26068f41cb4073f90ac1d2e432435076910ec1cea06ae4288f07ad09b81c6d0ef06cfce00b95400402e951811a51418723ea319528100ca845041ee60619e90f18ac1) (cond (Nat.blt j 29) 0x11c1ae3367432072dc6dc65e40095437056b9efc1cf6072f0369c86010b87218061ea50a8106ff4fa01e7a162278065ec00759d1cc1aea075ec6d01ea338a07cec1dab07a841a20062a01a380b207d9cea43841e8f9c59c0075e86cc1ea234907ce81daa07a8019ff0629c1d66068dc40b107d983f87cc1f300c9f89b8684c066942e1d0e01006c41e7e2c8075911c01cfa067b41c5c063959e400828303ed266074dc9ac1976006bc5803f0fa81da6079f89ba5c62b041e7bbada75a04029d48c1075cee9718ec107cc819f7061fc036e94c1074f41a2e46947e4a5849652a05ea01f3e06cadd2a54e810f326307a0679018fa0799c01a7079d81d2407f941ff5074e91981d6e47b075f92881bc1cf0065b41cf6067074b8f90f3e22c4e01eac7a607cf01f3606ca43c81e41fc1f244ed369ce8111bbc2e1d5201065ec1d262ad65fdb4a0402cef81d7a1a306b065a41d2a3ba075a91dcf811f84d1e881f3c061a01faa1718ac1073ac1f3774a963a04efc1dee4a43fa071fc2ea1060100842110552a58e817a500ba842041ea207eec1feb073b12841d34160007542506e369d681072bc2e148601001d3043e061073898074b10e1917907edc1fe7073a0193f079a01cf6075811b41d70474076e11e41de647d28eb8eb216a58e8187a963a061ea5968107c841ef361cea58a810fc3be081e60 (cond (Nat.blt j 30) 0x10779cd5fb0f33e50a0b8283e4c1d3f47f075b41db706607ddc1a6856a481e3d4f3443f51e8c767179204b438cfa06bc437d073f819621ee073c81cae090ac192d0e40e507abc1a2a011e41db61ef07af81a41941f76077981ebc068ec18e3076881a730ed181fa20b537eb8c654a0401ed07af01d6a764077917c57c01db406706307dd01eba0699559cf3e5068e418e1076801a71078e93c0dcc2e1d4e011402e9d1010bd37a42684a952a043a01cec0fd720001db01e907ae018df07dc01de007ad81a35062f41d7c069b41e364ec429066f419e1066fc588192600b874405d0e582c10e50b843080401e507ad01d62078c93a41cfb375262066ec01d1cc7901eb1781a30075ec1eb323a075dc1a68078c41ff007ca42a550a017ea0a75428041da55b8072886c81d2013aa7c642a046c81ea6069bc00769c7801eaf69607d9c1db707ab41a2c062d01d73069901ee50640be07dcc1eff101d3d068e14e82a5d4e01078b13897a8ed0388398ffd7883f0dbcedc1c2b063e05f81ab10f222f6f50f3073841c790fb06dfccd00076946f81ead61407d941db507aac1a2a062c81d75234075c41a6206b901c0f0bc07dc4607bf41eb500ba8220402ea1c010fa301f392a727773a542a0402a5d0015e50e13af00a076806e41ea84cf07d801db007a981a25062b41d7022f06afd1f81e264bc463 0x1781a666570e60712064110a300b87220428fe075c402dcc94107abc02e1cd810e007ea9c320ea58a8147a065fc1ea7068c019fa075a01ee9076ec2ec2cd1ac4bc18e4001eee461071ac1c3d4bb078f81e34065c01b6b069e58e83c03cdeb42e10c60101f0699d7068fd2402fd1cc1a65077c81a770bc60198743f071a41be14b9078f01ebe07ad8197d065f01b69072941cf90ba83a961a042e14c60100b8534042e0c4201531760b040641a3f069851068e41dec069c42d82e1d4a010a644b242e018c1ef33b93c2a58860187a962a04399bc81cd52e1ca810b872080518419634600a3b41f310073207041e784ad0688419ebfc97309041d38075d41eb9076aed765ce810aa43a07ea028818a50e6001b3006af0031508c1078980381a36181a2e068d01f65077942a594a010aa1830ad079f90a81ab90758529c1e240a6065ac1c2f85a962a0402c1a3300dba81041a3000dba86041a2907d801de00a600b87540402ea15810ba5428042e150a0106ca49d100a642c0658c1e6a47f066f41d2d425424075f8e981e90d02d41fb01a87f60040689800c1a27002068b00077a81dba076a87cc1ee207b801d7006d269069069ac1f7a56d54300a754304dc46dc19e6007c41ebe06b068f41db84e5077a13b0e5fc082c84f01ee80a1c41b73781fa61a27f0001da31f007afc1a7407af41a81a3c)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x54a01eab07a94293a07cb41f25066f419ec067ac1bb806ce81f2b073d0031084c113c304a04b8d129060073b419a90a0c9bac80610c48950f086c1062f8ba819fa381a3f067f8d225002acf07ca81cf1765067e1bf1d6a5928173b00ba75405cec9bd4ea58681a5dc64a056d400a30a607fd54801f7907d95ffdefdd83a5d50a4173400ed9760400a3781f7a5350a1981aab06e8c607cc01efc4a3072b41c7f070953f41ea0079d81f2207be819b2067841bad06aed9f01ce913285a961a0448c2a58c6010fd3c4cc3f83d9fb5afc1ff044afc19ef068d019f3a5dc63a047e6eb71968107dc81f3e7b8001f81b7e0fe0a96438044b81aa50a2ec19ca0a4f0293a07ca01a2807ad002d8c9410f807fac3e8e066ac19ba33912b0f70a0841ff943a962a04f88707b981e70078f11dc1ab3076b41cb9006543005e981ee3079b5f8d3841f39742c50b041d2d060a2eb7192810ba42080693718a81001d5f0a4d01eac12407fe82a588201067fd5942a594e01125653dc2b04031950c1201ae5a7dc65a059a5dedec44fded0407cbc006f06d64292e07a983ac1fbe0ed56006dbc3bc2a590601241f650a2b028230a0853a13d41a26ba7dc6b051a41ea284ba73a043f80359514107fc0037195810dc5428059881f26774065bdec9e904e0d8fa9fd96c10ea47a0ea74380419b1001981a6e069b1d 0x11018aa539621a041a287700097521041b710739c1eba002fc3881aea141dfd067fc1ae207e85ffc1a200a6c81f6d069b43075e81f6907cbc1abc06db81a25068fde8002d9094107de819be066f400bd0e006ba03077ec19fd06b801f7f7fd0a4f01e77068818901e7d0a0d41ee9067f81839068c4286b064f4a0a2ac1a2377e06de1f8ed0f18ac177f002f82f01e41fad07ed428fa0a3f1c079c41af60b213b442a0297d07bd44e8282d13c1428735384e006ab01a76ba8dc6b041c53812e81da707d9002ea148107185ba73a045b04f019380a18028387419e02a17751634819b7272076c4bd8cf139c00ba34290297907bc44d828291380a5dc1f657c19c1a65601e6d06bc84dc2b85b01ae20a3e019e9067e0ddc5a44d4283f0a0dc5b97a0707de43008754405dcdf9419be06aa41f60002d42e028f6581e6b06bc05a82b04d4b06b8019f60a20a5dc1eef1340a09c4d8dd419e71670a0f44cc283516c5e6141f77067d418317fa5fc0a5d41f63741941a6306677412df7196810a28819fa77520292d07ac802d90dc177601bc018fa181eac06d8400b45a506818358c07d9dd6a58a81067dc00b207c27813a30307c8c1b3e077981eff2f1075aa97718a81005844c41f69066b000af06385ee81805f800ae301e6106b984ac581c06907e95580287106ad828ec07c9d2b81cb8072c01c30) (cond (Nat.blt j 34) 0x107ef8183c3fd0f0069f1ee419c1ebc0a1d01a2e072b4182b072ac1a2c4fb06bbc18650a2901a3ffc6432904183f072981862069b81b72739003e83f41801afd07ef01eba0a1c81b25078e01a3a060e81a6c5ac0c29e507dd01f78072ac1ca5067c0286c068f41eb44f90a0e0282a060a6d53706c17e1003e03ed135e06bec1fba069a81f280a2a02d828be069f419aa06cd41eb806c8c1e36068e018380a7841db7b53c20b041d64a87b53b04286811cf01a600759c1a610619829e907e901eb04f506a9002d949c10a0bc28250609002d509417bc003cc3d81afe641e31068d01af607ed4186f308060e0707acc286b060c81e207bea8b731a045060a81aa8070cedf718e810619428bf0619c3b5cc60106a81cf718a81001cef070c41ee4003c01af84c1e2b060b01af007ebc1d6006a94282f069901bfe068fc00ef481aef07eb81eac0a1901ef806bdc1e2a060ac1d3f06a901a2d067f8286e0a1b0286aba8753904182c06fe821d502010699c1831549630a0400e80eb381aeb07ea81ea80a1801ef406bcc1e26068a41864068f02876102868060a41a2a77b073cc1c79067a01ee207d895fc1efa06dded0f082c109643080400e50e80a5901e7f06bc0b0788c1a2606ba01fa706185e90025d50c1ba87549041a230608ddb5db82841fb5573064e818280087536041a390a0d01a25 (cond (Nat.blt j 35) 0x1065f818b5004d44d87096c018203644776e50a6fc1ca807d841ef507db41c6063606bc829f507ccc29f70a0841ffb063b41d60004d04d465af7ffbaed98a04d891d5b8c18ed3a0067c429bd0eba7580419ea062ff26150e4107da41c3c0a7cc1aee0a7c41f2f07ff418e9074f00094d8013012d06ce01cc1e6b06cc01a6e061b01fef07bb418a90768028a506b941f39401d32074b01f2707c8c1bbc06da050a1fc1cac072a81a23071801c3e06aa81a2d069fc0190c0c106b085430806ea14ca41069f9f004a44b0c074b81f2306ee01cae07e8c1fab52c07e941bc1b2c07fac1ee90a2841b340799c1a6a062941a69061a418681c28397b206ef3fa5cca41069e82a1f95ee81941de9075dc1bb9759641a06a2e54681087510805465902810048c4981a41b2607f9418a6181d2207be41b3e072a14981ef307b8c287b07cbc38428e906aa019b506cb81e6106990187f0698c186307fac1ff9061881a3507fd56cc1ffd5b8062c419bd069ddfb13cd85d9ba75329072dd4ca41060b43a9d5201eafcb7a0400fe12106406c841fe007af8287607ca81b29078f01a3f061e81a30061c01a3e060f9ea1ea4183d0bc07fc16b974c19750618d2159cc1a5eedd0a1c1ea8307de01aac7e70a7c41f207b55be0a29aa12e4ec1003f03fc2e81fee5ac551065cc36c286e06c9c1881e3a068f01aff 0x41c6d7aca7dc64a058c55e41b2c0a4942835060e8e829ee10e810699c19eda75b63b04faae3719281063c4293001d16c0a89419fa0a2dc28bb197d55b15ad5a01b3c0a2fc1ce607dc58b43064941a29068adac41a23077c01ce0575067fc1d60072d01ff3fc63209044d41921068d41b6b064b9ad02836071b4016a072f028e93f6fc65329041bbd0fa06f941b250a3f8282e3f6a74b63b0419ee0a3bc18a90059859d80a88019f50a2d829fe5e16f64a83755018314d20a7b828e61028bc43807dc04e01ce34430a0b03ae9d20106d981b22067dc4c01be23019230161641654a64028e40a2d1bd0dcd6fc182f4429fc00753160429eb0a2e41f6d3819b80a7f419f2435135075f81ce00a2bcfc002e9d54142b289075ec1cbd081cb70648028ea43006edc18a4067a401614c5882a3206bb4dc1bc429fb067c028ad067cc182f0ea87480419b3063ec1fe8063f01ff406cd418f7068b81ce706798183fb8ed95a069fb656810eb8748043fa9d20106d8fabf6e281004ec1b73066d01fa407cb81def063a419ad060a0013913a2c1f635b406090da11edba428a9076d018fd00642130419e8063c01976072cc1b7107e881f2c632c50b0418e6063b80204dc19ee061841fe407ec01d33072e41f2a07ed81fae06dbc1825072c41824067981cab070fc18f4076bc18a3066d41aeb06aa41aea))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x11aa1ab07c0a99028fa068e42a2e0600a4d828b8069841f626da62573a4ec061d436741401d8c9810a08c1dac074b01fa10a0a42821070d8182c07499f9019320a1d41a3906d981dee001cf3072cc0310c8c107e9401a61a51a7078702932068f54a829f7065e16621061c41d13a1cd828f60a2d01f3e074842a60068d41dbf5c28f20a3e819f7281cf9078b41a653f306a943aa1d601067e41d019e3067d180c1c320096437041ff2078f419e80678c19eb0068c1d469028ef66d00a7634044dc286e5fd061b5391cc828f00a8f01a310a2c01f3a076ed0e8292e46f470068e530a3c81cff076f5ef42981970067c01b7706a8c1aa2069f01d2d069ec1abba8ed94a069fb6528106adc3fa9d601b84dc2b04190006f17d17e0a3b530a2ac1f35073e0d4bf5f8061a02a37068b01db672d067b828eb43507cc42929068d0e46a0a3a428fd00875340419f1067c8036a15c1281b702019e107dcc1c28073e01db60728819e9069dc19fe068903ba8dc5b04017a06b0a194283f064b9ed295370ac1064b8192c0ea5438043faa1e01eafdb5a040175064bc19f30689019fd066f41df3067dc025909c1069bc1c7a005cc1ffa2c1ded064b41a22005c018c5c870a3f41a284f50a78828bd43e43f0a8ac1a20008742404287e0a3817e95d15c95c55c15b81b610658828e4073b41d01f7607e801c65 (cond (Nat.blt j 38) 0x107bfc7002fc7b8191f0789018ea06da910a5e55e5adc18e8357ac1bbe0c28b93eb06fb81baa069d86e05c93c82875643c62b0401ec0bd5ef6e306ef17a5af428f90a5dc18230ef00fc645041861061801a6006c941dff21aa829286250a3b00214c48106fc030a1c5fbc1a3c07bc01a781b3073c01c6607bebf1950241002e41bb85e50076212054dd88681069d0197f077981cec07188287b06b87f1950a41007902d5fec292d0a3c41f7b0639418e37fcfc6420904286a7f30639c18e5007846fc2cc78984c1df8062f018be0a4ac1b3e1428ef07de55b55a018e325fe5fed9f030a0bc19e600c740305f9c1ef57eb0a4e81a35068d9f981e790639418e3061841df3065ecbb019f1006fc6f42c47807566591077d818bc0a4a41b3c0ea8738051cc36a1ce010a5a41c6a7e6062f42877075a9fc41b280e87438041df17e97b806ae81a3f06ae019ea065d9f981a24068c418330a4d8381f9cfc81bb106ce01be30759c28ac0a285b943a043fa9ce0106bcdb002ac6e46e829d02c1df0062d829653e8066ac02a10c010eba438051b03ae9ce010a288ed03ae94e010feba5804036ea14106dc05a04f402a14c8106ee41f640a76438042d5d903ae1d60106ea401af1b00a1194ed6c01d3262a73f5364f107d0a0bc187a7e90a1f4287b0eba51806ea3086c106da802a14401985c21b040 0x54fc28b9064ac1bf80a7521804283ea7eb95a04022322007fd029fd066ec1b6f1b706a9828f6c9843290429a5065f81b6a065f41da40a0f402210f207de81bb9241dc282443e43f063f4296a06df428686215fd06fc4706cec21828f40708441eb2b30a2a05171071f5181f8c1f27003c41ff10a68c192b078f81abf078c81c7c0a2cff19482410649cca8197c007f81bee5fa06ff8680ac3f1950e41007e41bec5fc075a819787b106d9028a3001beb5f70c1c56981d6f0748c1cf70a68801950cc10fd007e07e43a81bd691b8829a406a078bc1b75182a650a985a98292262253a066c978028e85f606fa41bff6b10c3f05f4186e06fe41b330a3901e2d42e0a5c94e190a810a2c560608418280618800e81f41f707dc01baf0a0f9ba029a2073cc1b3106aa41b6107bfc2067bc28e206fdc7845f4287e53e1a21a0439007d819ef061981b620a1f5fcd53718a81070a5e8c00e51f41f206a065078a818f006dc170a484297f57f6bd1de8c29b75f85f106fe82ab700b87320428fa1037190a01060b44f01a700b75438041a79073dc1a734f5066a81bad06eac29a60a2f1098296a6ff064cc5ad7f419ea42c01dfd7b41be607d8429396e10f318186606194296d4ae078902063cce0a1dc18200628818f22418f462a003817b42a6777e5ec06f9418ee078a41b30629069f419a8073d41c6b)) (cond (Nat.blt j 40) 0x107d8551d88681060fc28e1004a88e41842bd790c66206bc1c89fa04076ec28b8079fc306ed42066e01aac004a4206ed030abb028b97e72c1bf40a7b419226616670600ae5e312207ab00237128081db90a2d81e7d078cc282a071bc28ae0abac28b87c2b5788a66006bb9f98196106fcc292a0a7b1999c80187f07aa41931065c01eab0649402361277e5258fd9959c1e0ac5e1727079b01bb2064c819300a5fc20a6e41961069fc1a2706bd489c1e68067c01935064d8282b0a3a419e152b06dc002322351267e40ab079ac192f06ec5fb41dd3a4806fc429280a7a98f99919bdd5e04be066c41c3b739620a0429f906efc1973067fc1ba506bcce0799819ee071f018fd0a6cd5b419393c02594c01009653704286b539652a07f254ca4106bd82f828e3eafc98a041c212c1d4c008b43fc8b960a45b907ffc28314e206ea8192a0a5dce7bd5b456f43c0fb064a1f8c70780a0841c66066e41b6806b88c0abf828bb0a2d41bb90c29b118292143207b070981c340eb873804022b22a22c43a064dc1b760659c1861975dc2b065f719681064c402282290fa07f0a0b019250a5c895af7be06e950dd2f43d81cd5a96d117b80648e60f14ac107fec1c60066cc1b6206af060a2bc1bfc0abe01bb30a2c428b5064a41abf06a4b1070b81c240ed06e064c418e90087535041e390728c03fae101 (cond (Nat.blt j 41) 0x130d4dd2a2254078801daa077f01b2a3392018bd1ee070c0ca81fa0468070b418b113a4a7071c805835cb30e06021244a8429e40a1d81da9077ec1af900a8541041c2e32806bd0cd49d47b0be4601310b19524a27f30800d87550419a806bcc03b61d0106cd01af106f802b310a3d81c2b064ec28fe063c41a3906398192e0688c054a25245b0c5b0d27c304060ac1c7267c67967807bd81a6d06bc01df60769029233ff3311344212fdb8dc65a04ccccc800c29f90030a880010c077a800cc077ac008f07bb80101c240080ab800202ae500b07bc8038293a00e270071c00385803aea1e0100c13e3f400b13d3a900a13c0ba8738040204e90dc01c4e42ea1c6010051370ba87080400c4d4bdc0082922009809884cc2e01a9506ff829f70a4d4a662070c9ccc1e784f64ff1c2a2506ff01c684eb0a79419a3065b59e0197d00fc95507f150ca411003f194c15390dc6548059c14801ba8079c81b78008f44b8563d06572e0b3079cd006fe42930082a200718d39829e0065a01afc079bd9b01a2e639677064e429a6064f97a01b630a3b81d6553206ddc023c12d118e0f6760b263c079c819380a694193d070b019179d9941af366b0659819360679c1b76096079b819f60a6ec28ef0f4531064ac012c23b0d8edcb18f9cc81c2b381bf70a7c019250630b15e666406bc81af97fd06be81afb 0x10020c1c01ef0003501feb0030a1b400c29260030a78400cd06433400279f06da400661819d90612b138188021d50410aca840764218058c028aa16300b8544041e2a068f540a284296107398a880065062541b26076d4c0a5a81af600274433c00206a42e002612069ec0181ea5078ac031484c10a38c00c1982ea14a010024829340018d94142a41755429e70a1e423710c1a6106c88a065b8bf5bf89e5a9002a315934e0622d106bec3070c50981a74017498))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_case3Proof
