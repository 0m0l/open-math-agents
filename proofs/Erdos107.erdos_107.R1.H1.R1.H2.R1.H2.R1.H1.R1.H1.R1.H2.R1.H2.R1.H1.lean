import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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
  h 6 9 10 = true ∧ h 8 11 12 = true →
  h 13 14 15 = true ∧ h 4 5 7 = true →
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
  h 6 9 10 = true ∧ h 8 11 12 = true →
  ¬ (h 13 14 15 = true ∧ h 4 5 7 = true) →
  h 13 14 15 = true →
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
  h 6 9 10 = true ∧ h 8 11 12 = true →
  ¬ (h 13 14 15 = true ∧ h 4 5 7 = true) →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 13 14 15 = true ∧ g 4 5 7 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  by_cases c1 : g 13 14 15 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1


namespace OMACombCase1


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,true)],[(1111,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x5d2a58e810875318043210c6010ba7428042f40fe9610907fa4c4241fe951090769fa5ac100da870043fb61e01d84e93b04f0cb841806106a42c10c1e01e81ec829d2e98e8145361401f07b0689854109041a42ea15201728651a076a3a56c1c7da84a071f6a1a810c7431806196a4ec174ba53a04818000db8430612e94e8184ba63a054caa46c1631a90b041d94ca01728631a0761ba4ec1141a436195201c7db86a06196e8ec1001815098c6c1c7d865a0431d50a0100288c0c87548061ee99681001d9506010a1541a90b051087431804507e2d05d9428174a953a042e9d0601001e32eb65ac10c87428042e995201427651a05946a42c10003659541ed9653907b654c241076530804087a954a061ee95281ed95439072eb656c10261950e41e965439042ea19601da8e96b0400c7654804031d950196541090431d50601036a4c4241eda91090612ea4e81842a91b0432e10a01021ee90e8187a943a072eb652c1ed94309040431760b04321d0e0147b65902410a96438050c5942c12d087a965a04000c874404bed9610904c742961b042a594e01c8d974a07994c4241d97e65b0400c875180421d50e01c87d96b05950c4241ed96509042a595201 0x54c9906c10ba5328040137c7d965a071f65928196431090429180e720e3cd401cc3fb61a010e907000db872041b4f00db867050b65d94b072ffb5a810cb65280400ba6528071f699681652941b0769ba52c1180652a90b0769ba56c1c7d652a0419018bfa504241da8e94b07597a52c10e30fed6180403b61941861a90b040361848101562a951a042e9946016bb699524102550c4241a54310907550c4241e54310907d50c424116bcbad54b044a05b02e90ca01132c7da96a0536431c8420168031cc90100c7424076a7952c1c7d954a07b6544241432951b04025944c1c7d943a042ea50e0157b6504241cbafe9b044b58aa50681e96f54b071f698a81cbae96b0769b952c1400d987219061ca546c10fed988076a5442410802d20fcb878061ca586c1cbfedaa044936a3952c10b60770b886a954a042e5ca190681432651b05906a42c10ba643804000ba872042e61daa42c10ad0f2d96e54b042a590201002ea1ca010cb87280402a1d8c187ba96a0772e9da41dcba9390772ea56410ba7548041edd46a42c1654a93b041dbb6590e41ed96549061ea592810a965080439c1e021d50601428751a055058c2c10ba842807b658c24175a963a0612a58e81) (cond (Nat.blt j 3) 0x55064c2c1542931b0403a595411af0ebeda930905d2ea4e810ba93280592ea4e811ae1acc7da64a0489190aa46c1728431a0432d90a010f90bacbfe96a04ed64e93b07fa4c8241036a7b56c1129eda953907b6a54241125642951b061e54ca81879531a05906542c10ee0ba642807b54c8241c7d642a05aeda643906d9354ec10cb64180590a9da9fe5b0759394ec1fe5310904022a0096541047a431d50e01eda9549042ea54e01183a55582b429dc0a5852a91b0594aa46c10cb8528041fe16ea528107d6c2a82f029c0eda940907b6a50641da9ed4b054c6502c1651940b0594a502c143b50c42410765318042a02cc2a41fb1f6d8a81b65d43b041cf2ff69a81071da9fe4b0759790ec1062002d996ea5281e94310907e50c424106ccb6f94b041a802e190410760e40730a800c0b22429e1ca506c10be0721e2073175060136c7da85a046ae196a52c1851a90b05ca15068112f0cb85180616e99281173063002843002fc39c6b030372ea52410a75403b658c11b70ec00fe96504caa5868152a961a050ca586c10a96518046d3f9944241c7da32a071f694a81cbae65b076ba50e810ba54380403fa5141da5e64b07f90c4241fe641090769790ec1 (cond (Nat.blt j 4) 0x12702b74c4a43bd4aea46811210f00f112b1acc7d542a071f6d4a812194a4c6c106db54d93b0432d50a0100cb654072ffb56810aed54e93b04894016516e164ed6543904026907654280429d952012a32e722a1e917e22b1ec00eda9504c0ba9638041c81cc79802590c410741e3481d7b6a50e414930750ba94080401d90981009410104c2a206b073542a91b04019040413c2882e9902010710720730752230762250770793c89832d902011b06c1f45d018c0dcba9090772ea46411bc1bdcbafd9b045ec8e5d4aa42c10076526041d884201086b88d000641b30cb87480419261d0424198742090418c416917c287ac019040c11f61a41f8864a93b040168331f595281308d8dbafed6a048ccded65109048df65bf96c113f42a651a041cc1f44fce3c0872931b045c85de1caa46c1065ed93109045889e72eb64ec123922b1bb004f71f69528100eda5507b55042411351361dd122eda6539046e403fa55410a442a951a041c71f690a81da4e53b040069605801a04998aa4c6811361b222eda5e93b05a64ba53a043c17002ea582010ba96480402ea59011740096101047ec32e1c60117000cb874044fc32dd060116023162ba91a0520ba954807a5504241 0x10e526698732090439822a107f0720bd1a8000259514127d1e82fb26b1c8b08b47fc280cd90caa46c1c7da43a07b69042410c2e06b868c8d01b47b01b07fc7d08dc8d48cc7d4ce87dd8ae906811e91771ea1e80048859000e81a10093103076a50424132e083fc58400b217d22e0065103047b8abc7bc5fcac8026226a33a0b0327272431a90b04c9d506813641a20c873280400043215041d50c60107643180490fcb868048c002ea18812392612429f72ea4a41262263cbaed9b04980af61daa4ac12640a92b9ed96219049961ea58a812662385c000fcba3041c4bc0bc802a1d84123a23d1440fed958041c8036a548100518000a965404bb8025950c11e912a008a88c81e01e48d07d01ec8e062ad1e923a0ac23c22e3400e022f07e0cb8758043821e50c68107d9875209042fd50740752301f023407f087942988841f8000c7524046a0036e99c100eda65076d950e417decbad65b040194814100651010491772f916322d42a961a0459458c2a5906010a8169170eda5439072eb992c10ba5428046d89e769398ec1fe63109040d96543904730a8ca235da6e93b05054ba63a04e3000ba9658042ea546012b22ad965420904ad0ab8025440c11ac))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x47c42e9cc601c4da72a0769f94ec100fd8dd6e1f65ac1c4d962a05000c8724049dffa5886410c8210804cd87e96b060aa4c68182a951a043fb612013292ad00db84204e90cf4cfcd84ce4d38f00018c40410e9007610204c9d842810a963080439713594a8128f982903f21ca010c87108061ea5468187a931a04a88bf8dea1ee94e8133433632ed65e93b0432195201c8fed6a04036e137d96e53b047946cc036420da8da0d88bd000fcb84804aac03f2e1010fcb98804accaef72e5964112107b2bd07d12518cec3f21d2013b507ded9651904d8e12e58a8133a084210804baccfc0874a92b04d901d0842010f400010840010042102041ac010c414144cb81d950e010e73692f023d23e23f2602612af2642f12622682b20e80858440f427c2b32a500ac05cc9b50c6542c1004f83c43cc9b418c780ac03d09810ca146c1007651604a803cd0c9d86c140a9910f50f30ba7438049e110f6338da7e54b04bb48d0b849e03a03d90c5842c12e12780e86438040190814127e23a00ed867045bf65bd52c1d6e954a04c98ae438c8ac99c994037c06b075432804de45d02a550e01070339c7da95a04026151c10e50b59843109043942ea10e01409dc32e1ce01 0x186ba95a0432e18a0100cb864041b01a4fa596ea4e812a606fe953109041b0f94017a5508641408d4bfc523e188f48e88ec0fe95429059346f661d086412313be350ecf81d2ea46814c31d042013303bf237438006f86fc4e4de8032ea5411bf33937c1e00be0ef1e11e20663751e42271cad3b6594a41422d96ed5b042d4acd2331ed54219042a58c6011f633d32717532a0ba4318045cc7d803f73f92f13fb3a615086411b13f93b30cb7428049864a91b0473251e83b2338eda865904ed8ca4e98036a1c812714203a8531a90b0533b5c7d864a0431d0c20100c84798ae87b88cc8908bcba4e8400ba862804eb618a546c13aa37e002c960074324061d24cac1874952b05d2194a81ed9320904885cfe952090721b656c1874d93b04032e19813770cb65480761ba56c1c4d862a0618aa46c137e37cda8e93b042ea14e0165ba83a06614c424123800caa1eea1a8107deda876904ec41c81ec310842010084324040310c901c4da82a07136a0e81832a90b049008752404021cc98187a952a061ee58a8187a932a07b65482410e81e6c87d95b04edcdf81adf2a337268dd0db018018418800872108071361ca814873ad3fe1763f3225317650a05caa58681) (cond (Nat.blt j 8) 0x43983f0b00a9650048bc9b49b8fa49c218aa42c10ef14ff92843dd3d8d8d3e43ec3f8d920aa58681125368131128da7e65b072369ca81009bcaca1d258ac10e0307944b038cb8d29d2eb6ba59681c4da53a051b82d5003a5950641d96541905952442c1654931b05f4af965310906594c8241cb7e96b04ef49c8ecc32dd5201c74d93b052a41f42e94c601310b09f313694a8100a5205040294404165b0ba092c90690b402ea46b23d748532a042d10ad18b617a4ec1748632a0713614a81632a91b04b91d6e98e812fd1c03ab3e92360ae42520b8c02a4c541874a91b05d6ea4e810fda8780431d4c601dafe96a04cfc04a300a910307136a4e8123aa4c424124a0a8006acc654950b05952546c1654a10b04a87aa544241dcba109061f6a5a8136e862ba1b04fcd1cf63aa5a8143007f96542190429c01ec1ed46f4b33b536a3b81ee0f73402a595813b627737fda95209049df72e9964123d3b1649531a04eb87f7b54c424137906fcbad53b04d943f09d49ec9e699354ec1149b09a192e8c68100da93507b68c424100c84ac49ec9e89f00448d08d4ea08eca806c7b659064142f3a51f41782371b217a4681f164ba91a04a807c4a203d019419f6a4c8241 (cond (Nat.blt j 9) 0x14ab5a65771f20760875308053fa9d758ec12c0005210004014840812c3fb69e010feda88051c0036ea0011e323e46d1a7db8762905923e47647e2e92662e42e54a126026247f068692887a769d4424108ad47c15f0af87810bd1d004a44a656c27706b06c57556f4f406d4fded63109055ce9d358ec1a8d974a052b95b401e7004310104010c40c100541000401504081076410804010c81410754308041d90c2010bd00654050661950241546210a0401950541006543504998019480415220cb8658048c402e1d84146946c0ab088c4a888c80106ad0d402ea10814662ac46b4f04e122a46e84a962a0531b001b0c02a545012aa26e26b5240af1e84bd01952a46c11108c9a596ea468154ba91a0418c2ac9c0bfc9c401418818c1953cc1982a90912e51d81d5082014b73b843b3703b92603362623f433885ba63a05ca14c68100988a810fc84382a72ea0e00ec0d380ead2d0031d51014b14a14a947900dd403b6594143e52a3752ac0a96428048c952a58681424fe64219048b48d0fac8cd2b0ae038c8d88d4042b4ae523526087542804021d510143de6542190421d0420143d31d2a5868184a961a072369d2810c841080400542108045dc3ec01950941 0x14fd4ed4f5243810eea468114247947a47b47c3fd42b4be012a8fdd1d9094ef7a5904241965e43b0509919909004743f4473179472865b43b04021948813f324a2cc4af47a42247d46346100cf50cd2e51c596a5068100a653504fbd2d91e15956f596e90e8146d17346c86ba43a051e15951d52a805a55a95a75a64252f23eb2f03ed093813c95b53d13e001d3c42c8bf616ea46814ee728510a0432dc820172ba91a05290becc88f9cbf11a4da0bc0bf44acbfb2ff69681013b52b53c6152a4ec15654654660c854280539cbe0bb0d9128321764ec10ae002a594a01009865104bb55f41f4caccb139cab41f93993a43cb7d96b055a90d43bd4f84854f03ed4d004200ad6d6cd3802ea1d20100ba8700459d2bc01d509814a2075210804ff7b5948641fe6521904ad82e94c2013caf0b06c279066196bf65b906c11ee2fd41e640a047c003f99141d96e43b0508c03f7852961b052942ea14a0146cda8e65b04fe43c1087697f92c13fe00ac152a58e8100d963504cacca54aa4c6814663f400bbc0150c98152500543030452ae874963b0769798ec1162328001e045214b9e9631090401c8477247ac9991d46bca06226747f4a72f226f26926b4a80711f0063)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x15385e665a931a04fc16b71db64ec100e953504fec50087647057e4ae82ea19201427631a0452622ae2a72af2ad008b0880ec16ca1f6952813ec5b35aa1f65b5748631a06196a46c15bf5e00018458cae48f4010c8441004321304ae82f458a61950a4122623c06462012033012156956c3802a5948136f3ad3ae5691f114ec42a4ec88c48c02535166529014f97858d821d442010e075a931a055d0efc2d4031d6a4ca81572224009320504024c85410b131963c5e607d5bb3d0dcb9109056ec5a94b43ce18ae46c187d965a045d13fc8995e56b55d5d618c6815af0158fa5950a41654932b049f17b85818d56fc1d87ecbb16d4590ed4594784c07b007532405d6e8ca81875d93b045b71d764ec1875ba3b04028c814156f0c754080431d4420137e00a3101043905e0517a16675ba91a047e058d3c568959c0006521104595594213e1f71f6017b45ac5d55a000655331772f92b76275b10ef0075424043e5690ac0032e1d8106b5e54bf28dc17a94a4024c40412bb3b75264f60ba930804cd84b85f76a790ec14a10754108045f12c8d94d8cd890961e50ca812f6428fe43209072eb50ec142b65ba31a050a51e803c2c0af4a8c2a8a9cadd1ccab432e10e01 0x71f6a0e81832a91b0432e0ca0183ba91a05d20c428158a8d2d4a91a643a51b05d4b763457c0003faa5411cd9cade1d294ac12b9874953b043faa1e01e953219058eaa1ba56c163b009e49d4a952992b1345502550c82415ae4a44404376b142b47c5f00cb870804de10f11fd6f61e484281879310a061ce442c1874910b047dbb6a48641eda93190432dcc2010cb740804889daea4e8147f73ba92a041d4c42010743108041cc8420127b6a54641632951b0590e546c10763208041d90ca01432910b07950c824157b575011b52c950e442c19543219049c01d0c820142a532910b0589fb594c64123552d27c0093ee28000321000400c8408112e005310104014c40c1076510804014c814163c127103fb65a013e600da9620400600765408058a0f84bf0f882dd952016636a7006541604015040410054311040150c8415a553a2ed659531a04b991a19fd8a43817fd8ac6b802994cc10ae08fa598d6890d41eccd4fbc1890e0984bc001b72038c1aa1d64cac1758632a05d6ea0e812603fac86d93b0419caefb68c824144036a0d415e2001b91d01d948201115e50b002ea44811f31393e523f1f74f0865b91b048e0b948a50b47e47f96bc7fcad0fa803bc578) (cond (Nat.blt j 13) 0x10ed738642a04d5a60e9398b178dce0842813fd4a65a882ba91a04bebb59086415a8c3db82a05ce150a81b85d64b0405a3653a91b0431d94a017366f863d00eda93041810dd94a810cb743805d2ea4a813f1303882fe1ce50ac1873952b05ce194a810b9eda942907b6a54a412fb0074302054c0bec32e192012fb36698643090432d94e010cb643805b81694bd1be089d4b5aedaf9af0098732190556e696432190508de66c06053306107642080418508c80703e8879543a048d0029950c156a16fda5e94b055a9087a50c8241532941b0402a504c162f002c4e2a4e963219058ca506c134032e0d81c8da63a055a54a97a02ea50a01fe942090403ea0432108040150c801005430704caea468198532190472c2b032cc8201541ac032d8d0100b865107b654c641cb6d95b040003210404bf4f96614c82416a90cb732804c9432e14e0173ba91a045a031cc4201c7da53a07b69486413c1e00190c5c1c64d93b0430a524b137284d53c8f00cb646040eda651904021944c1748653a041ac031d0d01643a91b0539c010900010c40810a312beda5109043001b155e05e6001a432d0ca012819b2f69928163c5a4006c21e50428127c5205e140194832c2bb6ba (cond (Nat.blt j 14) 0x5ef5ee1ee81c01d41d8da47f8da0885518c828101ca1eadcbd1e5ef5ef1cc468c987a653a05bac930a00032e9d413380ba765804c7b4dcba63905ec5bc4298c42014737b77b57b63b6fe96319045f0c9d946817796e40ba7328057cdcea5468100d54350421cc42016b887a953a05ae09890e99468127816001ca5ee0ade5950c6417b67b57fc7a677b73a06313e7b82b877c67b6ac56d874a93b05ce9cecc36b1e746d3f1068ed9321904cc32eba4ec1330332208fc79879ccd07a6dd764ec132a910a04cc47a83fb6de01edb910904cb5518c4281863b91b0401ea5ef3e06293bf6cc9e61d4c64100ae001d5088176d3a566f7335e1eda6319056f5098c4281002ea58a0152a57b4f757c6ef0ba9108044811dd4ed5f9af00248408100931020432dd96012f600a921504c8dd6ea4a8176ba92a04c8c48d6888a94cc4941d8c420153ba91a058eea468175981db402e995010ba65380598261948641e9652190402a505417782786a077986ba94a04c9653219041d4c82010c75328058ac32d4ca016375eeeda5319047bcbe214ea46c1fe9321904ba803a50d414253696353235706ad4b70f596432090550ea46c1438001bc3cc30c842019874329065950ca41 0x44edbbdbe477200f553a961a054ea50681062890c9842c1061f3fa59064100d964504ce9db407fa6f94253763786f5177176074873961b058061f4052c1ed0a94328041d8187d0629cb9018603605703617a97ac2d8e0b972dfb5ac1cb7fe6b0772dd8e41dcb762905df16e8f0be5ef061d15f72df596c13a06959c02dd50817b23002e95181341f9cd83061d0f06206906773a962a04038f4819403a97460075436046ec31d0ca011b9d65431907b650c6410e63625f857306189bac385cbdba4920186d00a2b85e6061a61daa4ec17f30b26b53dad9ea21ea58e817a9fe654390421d4ca0107200ba74404dc54c9842c1728061990ea5868173a961a0445c0360987431904b94310c42010c4532631b05ef0194dbcdb800627f20630c00a8078216d56d856bced96319054b81cd52a58a810ba540804023632f0ac07007337e15094c428137c0c7420804de4022d2a51e537b06737a230378233863a91b041b001ac084320804310c82013c2a418d953a4ec136bc84d93b04cec3fb1d2010fec848071369ce81732a91b0421cc82010c732080721fa4ec17b30609c9d8ab403a58d416fcc7e965a04890031d4d0110dacda801168178ccf8617d0a93208044f15))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10608018a3876b92b061dae4ec15ee6711600609d7a82f4182a83a962a04f8420c8420156f0fc8428043d01922063ccfc818fe3f33f406e420087432804fdc1834019a5f8c1a46f014c8420123f16e5018f5063fccf018b85e8060841824753a92b048f0d73c3e973ded6532907f994c6415f63fa06310eb418f8063b41b485e16686c01d90901063abb6590a410150ea4ac10b200ba54404eb148d0ea58a81873962b042e90c201065543610b056e418e74f44f70018ef061b9d930f658a81061b98fcb85ba0ee8ad8584e9a6150ca414a9060b53f01834435210a0763a596816e8c3d852a040384f5fd7fa59524137c00754320576e10639c1871061988a1d9cb8c4a04a55d05a1cce6194c641653942b0418a106289bf04c46c857bfeda642905d981d908601fe94219040da64329050d8842816fbeda6219044e1d2e98a8162252f014cd7e418687e100ba86404186500a86530549d1a58d04fc4ebf950ca41354de1e994a815374bcc3da72a05ca9946810112710d4b018b806187950c8641060f9485ec9eb018a601950c864100754340418b06ab1f27310053211056ac37bc560060e84fdeabb699064172d36100bb418a706289c8cbd42ea1ce016ee5aa 0x1248063985063a15ac0643a92b066190ca4132e568c3d862a0440652108042b7b6994a4153373701dd3fa5486411fa56100cc0014c84c1006321104afc2fddc07c82a5d0e015ef009874705d0aa46c19843219057e81863062e418641c196e064f81923061bc3887f020619818fc2641060018670c86438041837110c9442c1063e42060981839062cc182b533001827060cc18297f9060a802b01364a3062016d4186606180193a0018d6bc18395b0064843b92b0418620645b66b50087436056c459819655b2063d58b4af0194182506616416216301952a42c1061bd09c7d5fd002995141654a92b04186b33406584d841d50860117233b3f45e707a0b00648018396a33a6007643604a81ab9cf45f46f018b440a886c70f698a81c3d652a04182406088025040c1c65d94b070f650a8132073c652a048a030787ff060ad68a1cee46c11007e014021d8dc10fc8738042ea18e0157776c2c0873b92b046dc182476a7ae061f46f5ee996ea1281007cd7b578418a352012e5ee76e06089fd881ff738541a05cea50681738641a07b6a152417f1061df21b652c17630c865380401f9c7da63a046ed8ea506817ae00a0fcb838055b57a1fdd5b802ea0c813e35e8) (cond (Nat.blt j 18) 0x4029d940100a7652053ad58772e9d6410a9728663369066ac190cd0aadf1ea79a067b10b4196c4fb0818b2062f98d418e863c6380185c0254c5c150442d73b875a93b04ca89994064fb2eba56c1064ed8a0017d17e71484333e251a9cd8019484c10690052623261a436c2750cdf989c24fd5a836d1ec018d8691e95e900377064ba1924cac15b122f0019362b92a437a2b85b1064b3b6a1464100cd801d94481005310004014c4081061f001d4c541653a90b0401d94d81064b8ac47dc9f16856a43218ca0157617a01cf0183c7e0fe953190401b72e33f800bd84f4ab9dd0182a2aa060e4be8cac18f100036a58015ff0658419627a43291b400ba6440418713f4061a8afd0ea546812f2006c19b46b819af5fc064fcc98186f006ac5e48f0193c5fb2a400a76370448419adc4da63a04192c171875a91b04c9d4428100ca82f594ea4ac1063bc01d94d011e50616f3061b542ea1f9197d14d819377212fe0765218049226ed95219043b418656f4623229624060d18c83be1ee98a8172a951a0569c0066882d419220c3d98be1d6a4ac15f13e7065c5dfc884006f873a92b0488dbc07c836ee007652405df080b343353a11cf805ac062ec18bc062f424320b2 (cond (Nat.blt j 19) 0x1064b52fc4d5a843f2e16016fb064ab6e1d8e414be1344f600ba85205be81932064e99889d1e95c88193d6fc5241f16fe064ec790196b85a962a044d53d4193d084310804214842011346a20659c26a02302310a5011c41a2b068d41a26479525068c4789cbf695086411a013e063a87d479078c1a2800e85d00a961605deb72e9864176d73a064c8d91aeddfdf8819203653662682c02a59441066e49bc22ec3702a14018276b6009cc616600764320478419e523c1e24e757b3f767d2325f4065ac45706b458ff95e94d48e313618e8156e863ba1b055d40363067b4aa8d88d9801af0e927026f2650629dac08e819ec0ba6328058ca442c10052b23001d0c9811ab6753642818bd067a0f6aa67a2b41dff819787ff3722b81f0060983a31f594e81060c908bb59506412ac061f402bf3632733620c18ba066fc19e0a65431905fe403390678ccf8cdccec0a6532190594e506c12637fe364062fc0066e419ba56a065e001331af1b02f63f91559818b353e064e419b8066e6619506413eb065d92d12c158a995086413e35635edea932190559178d594032a331063fc022973e6b9063e81834063ed688036ea5410a92108042a4c4201dcb92190772e4c6410ea 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000023c1000009f0400002bc100000bf040261d8c10098765043fb70e010fedc48043fb71a010fedc78043fb722010fedca8043fb72e0100fedc404000013c100cba85043fb2e20100765460402a5d94100dcba10402ea60010a97548040261d5c13ac2c3fb696014be)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,false),(1111,false)],[(3567,true)]]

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
  (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10a20a00038954dd2a58e810854308043150c2010afc5d984a0432e14601842961b054610c2810ba84280612a58e81018642d5aed96439040781d61d6a52c107700321502010854318040321d50154a963a05d52a4ec10ac43b658c241517630a040964310907b65902410ba6438072eb65ac1021ea5928185a964a05461d02810ba85180400c87518042e9d460107d75a964a05d6a50e8100d964504b001a81ad10ba8718042ea1ca015802ea1c81d987109061e50ca81987510904032e1d010fed98807b650c2410cb7518072eb652c175ba84a042e90ca01064431a90b05ca10c6810002a1d8c14112c191761b71d79f060061062026195024100754030661d502410ba8658042ea1d6010cb87580402a1d84187ba96a0772e9da41dcba9090772ea5241cbaed9b05d52a42c1874a90b061daa42c10ba7528042e9d4e01531760b0550dd82c13d0c9d86c1743a90b050c5d82c10854328043150ca0185ba74a0432e14a010fcb858054a10c681cbfedaa0610ea42c1eda876907176a12810021d0ca010c87438042a5d0e010ba74380721f65ac1ed9740905d06a42c1ed96109054a1d0681432961b05d4a586c10ba85280616a50e81c8d975a043214c601 (cond (Nat.blt j 2) 0x1007632005ccaa42c1e963209071369ce81da7e96b04000321020418c5db2df65ac10f1b87d96b04321d420100c8752043f21d6010f40c875280438c321d4e0100cb7560401d4404100752010403f2e101517210a0545d84281517620a0549d90681076075872a90b041f58c6a42c10c853280616e98e810aa00db852043fb61601281a82aa12e98e81c5db84a041e552e98e810cb5428041f01ef13658a81c4d872a07fa588241d87e96b0404c3c94641a90b061ee992810c87408044c82f448c000ed9630403b65941ed9654907b65886410a96508042a5946010a96538061ea58a81006510107b59442410872108044b32eb596c152a961a04f0043101043800150c1410ba54080440a60a80875318042a14c5902c107c0001d440c13145d902810e90ea0791250eb0a96438041f040eee643109043ec3e365f992c107912506d00010c854106a0a207700010c414107643080418d45d0c281751a90b041b001d50dc10be06a532761b0549d8c681542e94ca0100ba74404484a962a04210842013502c000ba840043f2e12010e2cbafe9b0438c03fa59410e3fe63109043150c601da5e63b05ac4da52a042e950a010c4210805509d86c1001c429f661d5241 0x4bc5da73a04883b69d064122100574a961a046f489c7d800064103048a44802990ea586810ba520804214c42011b885ba43a047c07d87f54a1d0281007ac21d4ca011a42cc0001484001005210204298014c40010053102041b479d10e80e90ea0eb0ec0ed0ee0ef0f00f10f21fd0f30f472a961a041e42e950e0112854a961a0401504081104914c9906c11e0ed96419045e40083210805183ba52a070f694a81c3da72a043f2e0e011e5125da5e64b07b69d52411241b6fe641090429401ea07616606b07707807907a16d07b13dbac875a041ec1f01b41f41f801d4c04107e0a00a10a20c85438061c6a42c10a1873a90b043f00321c9010670c8210804a0c32108070f658a81c3d872a070f6e0a810a60a782ba61a041f8b00da8520617699281854a90b04294a003a1ccaa46c10e90760cb53280616e9ce815d4ee98681075fe9610907b698424107407cc2d871a0440054100041f01f7176992811ae1a317f005b1530842811771a11ac17d000150c00100543020551cc4281547610a045c401d50d41543761b0550dd8ac1873a91b0402e9d5010c431080410c842010b10053202042c94ea586811a41a1a87d96b0713658e810c87328043fb6a201)) (cond (Nat.blt j 4) 0x4150c420100432110571661670ee16816c1e42ad1ed1e62af408c8808a2a838ac0685551600a8c190aca1d2a46c123217ffe96419045f4029904c113bdcba4190471340f9327410a0429828800064315041c01d90ca01130721ea50e8187ba43a05523e006d07bd90ea46c12a31742070c84308040175176178245f0b17f34321cc2016c01d0c0811ea874a93b049c89f80321d101843a91b043210ca0100a805b85bc5c05c7b658c6411731740a96328061ea58e81175ed632190421cc420100d6535045cc1edd6a58e811a72631a9382a50c2011bd1bced943190402590dc11f5229c87d94b04f0ba43080421d0c201268432a91b041b9d0ea46c12680543208049cf1769d281327610a07b69cc64140058214842010c521080616a58a8100c53240402ea140123c23e17e17f34626a06f73a961a071769ca81207ed64109041e9135c0ba7418040006410105c0a9640804c9d906811e60ba732807b650424173a941a04007641080419c513d1b81bf99086411c6448f08238235da7e64b04838b0a0003c41902a590a011391b4ed64219072eb592c13821d042012c8d90dd8428123122e432610b050ea58a810c532080421cc8201085320805cea58a81 (cond (Nat.blt j 5) 0x1363c54d93b04ced93109041d8e5000a5003210004014c40410053205040150c981054210804188ce089889c8a48b48c191650f912323b2bd2b61243221b4125409c8aa821d0c6010ba431804ad4cf43c0caccb49b4cbc9b8cc0d0ed1cce4036584c10063103043d35b98c68106b12100e963704807474a931a04013842a961a043af17690a81eda74390769398ec10ba74280499018c02393200ac275001bcbe4afc8b50c5842c132632700ba434048b0ca8ca44bccaa58681143bc6a8bf4036ea0012fa85ba32a06e365d6810b9329032369d6810bd13b0b82a03253280039cd0e2dcb9649049b0a983881cc38dcaa5068175a941a04b9c6dc2cc2d216e58a810b82f12f3cbafd9b0769f90ec1d96fe4b07f90c82410069c6a06b4bb88b8bc0b00642150401d904010a96418046b8198321d06010aa254864a93b048fc3219060126d506f15eda6439052c5da62a058aa4c68102192a46c1447cc1d90c6012252e51c321d0a01068427631a05d0aa46c10680063105041e48c85c3fa58c2410098c1888c949d0c68126007b1af642a91b0592a4c6810c864280717590a81fe931090723fb5a81d64e93b040004310304aac694019041412b7232238001d8c4201 0x13b82f807c3ba2f90aac3da82a04036a0c8100d8737043fb5ce0119d6a58a813a72d4dd842811a33be1ef07a1ec538210a04ad02ea14e0116f17100e8b0f5d4a8133c0bbd75e94b0478ffa50424117c00ed0cc08d49847d0990c9c9984ac3fb6e2012691ed537642a04ba7fa588641db7e96b0443ad874a92b049e81d0842010ec01d0ee4ac1437210a06176dd281349a87ac9c8006d00654330401d50cc11ffdc7543904bec7fc48cad0dc002e9d4812212b500a54310772e90e4140e8c8bcbfc8908c0bd82e84848d83f2dd60122623f2b91c19c6242e98ca0126423f2240063203049908fcc9c842812be23f872a91b04af098c9909949980239182d57066003947e47fbfa58c6412242231e31fe1f687ba63a0509cc4281632a91b04321082014418031508201842a91b04dbc02622652e126913526c202f47c43db13660e810f72e70f92701ea3761f3832961b044b45c02ea0ca011bb83a961a0432e15201548310a0404821231251273623643660c027b643b8dbcb80998aa4a80aac9f89fc0121122123c5da82a042ea1520112333e2a02a109268936c1371290151d8ca8154a962a04018c81412620063101055208428136682a961a0402a04803150901))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42ea54e0143ba92a07b6a50241eda941907b6a50e41531940b0419e18a506c1079852941b041c81d94c6010c753180432e18a01077476865b43b071f619681c7d652a04b00ed8650759790ec10fda878045cb6a7f92c1010ad0b0ff4cc523e614c86412720053217042b42e994e01005310307b6a15241eda654905946a42c1c7da86a06196a52c1728651a04194031d4901c7da62a04b62a941a047f8007653280431d4ca011403bc75ba43a07650c82413e7031f659681c75d94b07650c42411f465a943a0594a506c10ba65280402fc3793b3239d96e94b042a594a012fe0ba965807b65086413ed12e33f875942b061ce50ac112e0752108041cc84201526431a048bc6b4ccc2a50ca01875943b07f90c864107532080769790ec1d96e43b04680c9904281068872941b054aa506810c72108071f694a8100021d95c13b53b63b43af00b876304edcee0ee772ea4641dcba9290772ea4e413b700cba9504eea1daa46c1876a92b042a484201876a93b061daa52c1dcb9219041d8842011ed08751080418499c14c842011f70a32108048989c898772e8ca411304cad0ad4ad8adcae8aed4ea58a8183a962a07b594ca4122400ba83004aec7d47ac2e94c201 (cond (Nat.blt j 8) 0x1fe9643905b706f54ac181f0610622a61908641076420804042ba91a04c64ba91a0432d08201306dd49440ab65d6190a81e96420904065a986420905b0cb6428040004210004b76ba94a0612ea4e812760cb84180432e10a0164ba93a046ad3e434ba59042413cc000219040186b641a0503c04be431fe932190403a58d41d84e93b0717610a81842a90b05daea12814ee268da8e96b076a3a4ec164ba83a042ea1920100ba860066190424100cb8640432d90601008c5192610c42414650ba843805a987521905d610ca81875932b0438001d4c8410075326049ec024c8541ed93219042ec38a1d764ec1758643a049e4684024c40c1472e9431090594f176a5281eda9109076a3a52c1d86e94b049a7176a0e81c5d862a0717618e8176ba43a060caa46c10086321061ae90e810c763280432e196010730740001d949814790ab0cb752804394b8c036a1c010fed87804e987641904021d904111146e460081c90c01d88d10f40005432204ad01884011b2a50c424107e0a60cac818831d94e0124b3cd48006d06e865943b04031d950107259180626663b6a192410740a7642a5a5bf90c42415c01f30c76438071f6a5a81eda921907b6a55241541cdd6ea5281 0x44cc4d8f8c684013c16100da945044f54ca506c11a71bada43109045f069c6ec5cc5a0513416ada9e43b072ffb5a8165ba93a046005a32ebf92c1cbfda6a0596e90e810cb65280401200096413044b04d04b40004321704010c84012f04e0879431a0401d0c80133532f3c3e81cc5484c131280f9281d590a4c6c12faa4c4241d8ea96a0404ef0e406a6c2e55906b46bd2dd5a83cced54d1d6e992810f32be64a431a051a002990d412bb0f22602bf00a843704fad0e031d90a010640aa13d16b2aa0c751080717619281758631a0761ba4ec1002e990601082e5f40691160000a9435043fe1f6a5a810f6b7da96a0439973c3fb6de01545b85b0c9c2a82afaa4c8241932a10b064ca8c6c10fea968076faa6281dcba10907fa8c424142b842ba1b07613a8ec1072002a900ed07f0b9005d14a8036ea4c1381f42d82dc5ed3e062b80c76418049d0416b4fa728641a07b6a10e41270123004944984c049cc900104f45133183fcc8c59449859c49403ad32507651080661d90e4113a0c76528044bf1db652c165a931a0403650d411fb004ccbb81c41c81d01d41db6a4c8241076078c84d93b042a81e8032e11814022fb061487811adf71e002a40190c501151a5a)) (cond (Nat.blt j 10) 0x4b90ee86a8284698280fa81fc5d4023c3c02399875319045e4f8bfa50c6410c53108057a43f721b652c1da6e94b0717698e813a7007643404fe4032e19812ba3e037a0cb63280717690e8163ba41a07b690424100706d1f6375653a91b054ea506811fac7da65a04fb7b698c64122d2a80131e24331630076536057c49b868878c5e10ec7947a07988f45e87a45ec36194e010cc95042810e522c0e322a16b270001d8c82010c7320804aab1f698e81008e07f10f8b1fa0cb7538047dd6c8280694e1ee22b5351733ccf3fa508641738642a0458858f21ba52c14031770c86538046f06f40986532904a5b6862a91b0405bb1ee7ce22f1f34359875329047c07ba50aa46c1ea9421907b6a50a41875d94b047845d459831d4c20116c070536210a066194c241653910b070f618a8113c00a91030618ae86c10a100907816d07913e16516807a9653219046c87a01dbaa50c641a943219041f0198ddd6e031d0ca014a706d00c7644066190c641139183f43fa10ee86c10750790059c5b45b05a4784e0753108046a594e506c1002904e84f4fa831d482011a743c526310a046f261d8c641a943209044a40190c881009f518d4c44ce61cc82411b70f41b338213b (cond (Nat.blt j 11) 0x4000007c1000002f0400000fc1000005f0400001fc1000008f04000027c100000bf040261d8c10098765043fb70a010fedc38043fb712010fedc58043fb71e010fedc88043fb72a010fedcb80403fb7101000004f04032ea1410fecb880400002bc100a9765040372e8410076542057cfb661da412bcdc87549040261d54166d98754190661d50a41987543904021d50c10087545061d6552c1875964b061d6612c15f600cb876043fb21e0136f98742190432e1c2010cb87180432e1ca010cb87380402ea1d810fcb8780432dd9601374879210a059d0029d5041dcba549049c17dc3d261d0c6410a55e907c987321904233e1af0132701ff0ba9438045d432dd420107949a875910b05d60c428174ef47e06e5f63ba91a04caea468183ba91a0432e0ca0100cb834046ec32cc82011b614c17c502ea18e01cbfe96a06618c8241700965e94b07a590c641e94320904eec062a27357d306f0ed001d90d812430680a60e7eda6419054b81881848b48b9a70030e00c54340453b61a3984321904dd8021904c1178222eda84190400c1f0ed85bc3805b06c58e05e0ef401e007a9643219041e003663ae0e7548915ac223b1033e51461211ba0e15ee209168 0x100000003c1))))

theorem ok : empty (outer blk 12 700 13 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 12 700 13 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111, v3567]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,false),(1111,false)],[(3567,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x12862c2c400ab0600a90edb75806df65928100928b651a90b0594ea42c106d531a90b061ee94e810ac0a987ed96a07fb65024100b087540804c9d506810ae87ba65a0429bfb659641fd96549077299524106d87eca6a043fb2e201ecafd9b04000a7541061d6a52c1dcba54904800a9640041d418cc9d9068106806407a0a96538041961fb2da81d9651090772d95241075001b5d6e992816f590c424175a964a042e9d4e01532761b042e94ca0153a960a07fb6582415d90ecb758060add0681cb7d64b0400a2b8da96a07fb6902410cb865806e17692c198653090432e14e01076531806614c424100036a588100d9645076a504241d943109042ea50e0103fb659241d964109072ebb66c182a641a043b2e0a0100ba8200403d4c9906c10ba75280421d4ca01753a90b040009654506594c424196431090421d4c6010ba643805d6e90e81641a90b0432dd4a01527641a040327651a060ad946810e8732806d97652c187edb6a04007654380421d50e01d965409061ea5968102610c42410cb843804426546e82c117fb6e82410071890db9548043b6e1e01fa9510907b6fea6c102550c4241a543109042ea55201b8da54a076a544241feda509043b6a5a01 0x4590598e282fc4ac4b03804a850e3531940b060c6502c1b8d953a041f400a70a1318540a040219504107a07cb8da53a0428bfb695241002c02904804c83f83d54ea5028153a910a042e01cc1d0284824a2c2a41e6e3650e812c1bc1f81ec054a910a04019500c160025500c19865409041b42a01f02c83d84a81ec1b94a190681328641a042ea14a010cb8328041fc1bc3214ca01fed6409041cc000a8765061daa42c1876a94b06196a52c1431760b043a82e9d0e0100b876105d06a42c1cb7d96b0432dd0e0118312f0075413041dc1ac48c40f7076004bc28e59504241654a90b041a000cb87080432e1ca010cb87380432e1d2010cb875804032e1c810ecb878043f2e1e0112c87a910a061ea50a8100a8735061ea50e8187a964a0402a1d541fecba99043832ebf66c1fd94209060c6a42c1f943109043a214aa46c10fec87807fb644241b86d94b0432e0c6010cb85280432190e01b8da43a06e3590e81b85d94b07b6be52c1ed6f94b0432150e01c8eda6a0723b59681a65d94b0594b646c10ba6528040b87d96b043b6e16010edb8280402ea148100ba8220614ea42c182a941a060a950681009410505b1da00875360430af7028c2d42e994e01) (cond (Nat.blt j 3) 0x41f41f81fc28028428828c3d43d88847ec3f46f07f048cb6c4ce619442411ac0dc1a51b9832961b05c742e9e0b10600028879479c7a45166651940b06146502c11032e14601003f82c82cc4802d6e36596811231220ab651910b044943e03ec4904a449c0652a91b044e5f780194c5c10f5cbaf94b0596e90e810cb65280402d9450100cb864072fb69a8100b8613043e40218c4010f50f2002ac2b02b42b82bc5e02c02c42e42c9f102cc4802d0488490498213812f546e868801e11b312a1b61631b81bc1b71321b5ed9410905f00036a5801402e99460100651030481a116bfed9619045f90c6582c11c2a590e010bd0f9f64310904ca1d0681ed9f64b041ec1c8013017c82b961a060ae98681fd96109077298424112d0eca65804065a943a043a05b8044d076077876a91b061daa4ac10760770780762108045801e02841e870c49c6a0015041410fc0372e8864100ba62404029884c10029e1ee90e81163cbad94b0401892c1fc6ac598e130404be0c6582c10ba5318042b94c6582c14400650ba8738042ea1d2010ba87580402ea1c8100ca872040261cd410098745040261d54107317f17907b13a17a0a1fed954906e3659281cbad95b0458c2e950e01 (cond (Nat.blt j 4) 0x112cca7d94b049a83b650e0187ed95a042e90ca010a9640804aa10ca586c10064101048c03d43b29d60122103fb65da410e92322661fa52b961a043a43a8a903b6d4a010ea2a10ec22bb5d943a042e9d460122a751960b048ab2f65d6810cb53280401792a526022a23e0e20e31370e40e600f0ff121122123879543a0661d482411760076526043b83081e81c4006e23206f00c2343d14a18a506c10eda87807f6588641587dc2ea18a01da865490535c2d1b59a17c00ea86505b0fea87805b06270181da65d43b05d004d44d84e44e84f018802a59101dcba949048a76a50824100a940707fb6a52410096541042ea58a010ba9658061eea5a81876942b040290414100edba5047946e04f44f84fc9a82de18a906c10a300fda950658b506c10cb862807b2ff6ac1fed4109076e195241165cbaed4b06997b52c10c865180723aa5a81a95ed4b042ea54e01532941b041d94ca01965d43b041a3f50c42410cb651807aa7f52c1cbfea6a0402c03b6e541102ea592010ba9418047900dcba9190772ea4a41dcba95904032ea4c12c2a550e010019c5e02ea586010ca96180468bfb6ea6410600372e9da4100ba8740402a1d8c1001b4014c4141076530805607c 0x45d05d49a85d87c079c0d965219043006b46c06c88982b8bb48dcadc6a401f11f23291f43270875308041907d0416e22a2b016f087432804bc020a316b1700a407f0770a50a90a60aa00ba41c49fc02e12e72e32fa06e2ee00014840010052102054076541804bf82a595201541a90b07550c4241f54310904a8365948241271cbad54b04bc801d9490107016f432651b044fcbab65bd52c1ca6d54b0769bd52c1082ac3c8ae49bc7c89c05f05c49b8bbc00af0b12af07e962d51b047bc7c01fffb5442410b70b6a9ed54a072ebb56c11fb86ba54a042e87fc06543109041cc2e0842010c82108043a084201008321305da08428100b8324040320c90100e8324046c42a5d0e011b1201e81ec1f01fc28028428828c9a08ec7807847884e849c298021884c10a60a800c8624042a07b42a82ac2b723b50e8162ba41a042c723ad8a810b2b65ed4b042c82c000670b70b90ba0bf0bb0621641391a713100e873405800eda95049fc3b690e0123423d23f00ba656045a003695041289dc427b2ae2a275a943a0421282a022c2a2008e07f48b48b88c48bc0343f0025951c1388f03f0ad729f592c12b223c27d388bb65fd92c11200ed975805d4a586c100036551c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x117f163b65d43b047a879c03b4fedba49045b4598e144e594a506c11700c8652806196e92c103ea504241941ba0b04ec836e50e0102950c82410a80a90600095431046ed9f54b04036a50c1c8da96a04ac021643330b23a910012b2cc3a10053a73a4fedba59045cf236e5a810db953804aace802b4713f00513e32db86d54b076a7d52c12a813dc8ed96a04a880122862951b06506942c13a0006d4cbc036e58812772ea424112c445a04b44b8cb03ed236100d9655049a49ac9b09b49b9500da94505712dda431090571e40650fc1310fa2a913013413213313627965a1390c02950cc1071241e8036a0f3135138139d95310904c904ec6884f068c4f84fc0431a90b0419c014c40410054101041d944201431510b04014c814116d0054205041d950201402ea58e011380fd0fe2fc0eb632941b07f6594641965d31b06597506c112d23823923a23b009421506196506c10f30fdfed3109044804ae1d650ac12ee0f80fe12107521080596e9068126286ba43a04d0c86328049c05b4482997b4ec1127128003a44bc4c04d46904c49b8b1fc1ff22022224214842010085424040214c90110bd03b2e160126f1216a50e812eb2ed00aecbbc5cc5d08c216e59281 (cond (Nat.blt j 7) 0x50c6442c107643280431d90e0100764260403e59141432951b04abc34660f543b46800a95030404351be32b96542090596ea528100f95450510fd00532130401d4c901007542405d6190e8175ba94a04198032dd4813e30edc75804be2197652c1c7db86a071f6a1a8100db843076a3e52c1ed8f94b047b31fb61a810fec75804064cc32eb646c108ee08f5923b019862ba1b04cc4288036a44c152ba91a050caa46c1186fbb6fe5ac1feda90907236d96813ef1caf216ea5281329010885e0833322d360965320904a323176990424100da64304adccacc94cb8ca43215060100ecbda65a04c9c5dc700cb40219480122932a32022c324325328541a04c84ad001b4ecbf95b04617222d7690e8132100e224986521904e821aea52812fa06b0741302f51afda6f94b07f6a442410eda658047ec0a943109061da50ec1879432a061d650ec100763260401d4c9812360a970ef859cad133e920dcc69cdf81c95073586cbed96a041a47dcba8693fb2e9241fda954907f6a502411f31a91ab340fed9219049986005f4db98a150681164865943b04dd6506902c11bf36800da0036e194137216b16d50036a54c1200365080132317f2ed00d4325054ca502c1 0x4dbc78da47f00d964407fb65064142f00fd945043ea1aa50e81009641304caa5068152a941a04aa802e94801cbad43b048d8b12c3f265a940a0596a50681327317650a04c619428116e46c0cb731804f8146a50281361b7d953a04d8984b972ba51a061ee8ca8148042f232f659681475438230365b5d963a058c6502c1528631a0549d8c6813b74722b91f24b11a23fd00c947f8542900a965004332d1cfecbe92950c9d86c13763ed47946e47b47047a47800df92b4cb8ad4ec529cecd2a0d94cc51e11d11d804714734754770d2b2e1b64ac13803282fd876ba4b05084021cc9010cb7328051e021c8420147947820ac4ed8ad61fb69a81cb6d94b05cad906810edb72806df690e81b7d943a04eace8003bd3eb463000372e0013a10e1c87d96b04cd4cd11b8df8cdce88cb8e94e98df163a90a23a837f3ad3ab0032e186012350cb864805094aa83b6e1a010098645042911c45d8a991c8b90021884411f90f92adfed951904baae36552812a24782744691242ee002ea612010ba9858048fc8908951ad0e0cfcd80d84d88d8cd90032e1d013640ba8438051a90e21e48428198732090661d082410edc8780432dd960107c42176ba94a04da4ffd0c6542c1)) (cond (Nat.blt j 9) 0x40009653505394da87e8026256127453f00e912d46994aa586812b726053f6c29c9c94f4af539caf94a13a0abd3a4b84b88000ba960047a83cc7b0cd8cdf72ea4e412f133700cba9504cf07c82a484201dcb92190530ecb838043b2e1a0143300ba8320508cef21dae4ac13b0832a91b0508cea41b43b2dca010ecb73804ea42d41bc02e9cc8172a931a05caa50681731a90b043a1cc60147c4afed9310904dac2c72eb64ec10b100ba430053f43b2d0e014facbd964a053dc04ea42b00fed93045b32eb64ac144194842011ec1f20a52108042d4842010ef0054213043bc7c402e94941cb5d92b043b834bd13d1f13f900ba850050e90ec037a4ef85ba43a05190032dd4014380f64373f33f43f50b4987310904e8e1d6592c11370b80674fb4e8421b76d94b06df610e810e70f00bb4230f14ab865d92b0400a300ba86004f84f8d4227854310905d50c42414fe1f51f61ad0ba6548042ea152010ba7548061aa552811f416c751a90b050e2146a42c1262432751b053887cd0ca146c13ba06c4bb4ed4bd3ab3ad101c423664f23a407f0b107e00021cc9814e106b4e3100070b7d954a042b41e8000ba720041a9caa54681b6d954a041d804be2be3ab36c36e (cond (Nat.blt j 10) 0x505b03b13a73a95fb962d31b04be432e1c6014e64e85fb2b12f94f5276cbaed3b06993b4ec12f93ac864ba3b04321906013b1a95ed3b0403aa5541879531a07a94c4241fd531090592e94e81ea9fd5b0432d906013b2014dd2e83b2e620146337900cba9104edd4da1ea552815330e87418040dcba63905200cba65054cbaed6b0772d90e4152e4b187b642a054b90e84de1e99528172a631a0421d0c601061dca7439040004310304c50842810042100041bf72e98241dcba6190772e98a41dcba6490772e9964100ba96407fb6e9a41baca96a072eb65ac100a9606050c6982c100a760304029d84c100a96160402a5898100a964604029d90c100a9656049c5194184ad91991a115380a94328051e8f53c4f206226a0644b806626b0b20085326043ec998d109ec9f08cf29f552c14fa27f72a651a04ef0627f4f0015c8dc8b813af725952415364ee4f472a641a042e9cca0156b0eca728061fb25a81a7c943a0729f50ec1ec9fd4b04cf404ed26d56c309fc82b752e268534536014b0ed0ec4ec8000d974504f99494afc2a5906013ae46a0064311049bcebf658c42414291099c62790097541053b53b93bc223323506a2364a25283ff4f23aa00523f 0x43a19060185a642a0616d90a810a80e05ece8fcb6a043fa1d601001c17a83b2e120136156c0b400ba842056b93d50acbf91a04d10911a91ae10aa42c14e1876a93b042a50c601535dcb9439041d0732936b36c3242fb5ee073427651a042c100087426042e54ddd2a54e810b91eb2fd620fd96539057842a83df72994e410f101a3bc56763285a964a04ef42d19902150c6010d7aca62c631a90b046e800a9754804e3cdf6541090505b90fad97f65b052ad20ed974805d0a586c10ba7428040542761b05d5298ec162100ba754046bc2e950a010f154a963a04016608754180421d50a01d654109055098c6c1ca7d65b043a83b29d20174a963a040657b9b6372590e410e66205a55f419f0ba6418061e990a810721ac0780b9a7c965a07729d524128b011d55fb69950e410e87528048875b94b0405e53bc3f83bd07d3be5e444ac8be15613f46ec01d9488132800a7647061e50c6815f34743ac50f84f80b94f90f8cf994a45d965439041d50c6011eea94ed3b056e4f98e9c9c4efc9c802b92fb007654404acf6550424107643180401d90501080fd964390402590d4100d9643056d765908241964d53b04ec82b3fb590e4100764100570ba64280772990e41)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x458d9cc4b84bc05c21084201874b92b040210c90184a632a0612a54e8113e3aa84ba62a05ab372988641865a93b059a83a1952010e87548043fa1d20107707d3b7dcb653904f9212d94a8101995abcead38929c59d2a3658c824137b5e11215e45e55e62a45e800da957061e50c2815f32a8541d950a010ef0f10764108043de5934c6c13ac00ed53504fd4907421080401d0c901748632a061d24cac1874953b0570603750626780cb65480596ea4e8100ed954219043bdba83d053e1924c6c10c86428052903d43df694c42410f80f90fa492b0000a953505a0f4403d92ab2faa5a810f7002e365950641d965429042dc01504081054210804daf6590864137237614de1a90e98a8402a50d410b4da93109051e21964c6c132201d618ca8128dcb21bb4ec12b6a5086412c9a432d90a010b12c00fc00421020561a336e3741a6375275297fd9a51f11851899a02d659750ac157f5a023e758642a07fb508241875932b04da56b09876a4c8241437c86ed4b04980032e19810a80e164ba93a0400d5dd5e4694d911858e4d850fbf6504241014861eea1a8143647413f42f47663d4ee875a92b05588da93b82896e2192a4ec185a962a0544246390a65f157c (cond (Nat.blt j 13) 0x5aba16e8ca8185ba74a050f44b44ec4d84e8a85b75a963a07b67d96c1737b4d953a054ca582c100390010c404107e685c9900a9642054f832a592013f656056122c56222d72a22e22f0f84386632330f96a65ed5bc1246695ba0fb1250854108046d821d042012c1b4a4663f51488003658d41069144a81a86b5d2a4c681273fd931090456bc6ba004d47fc49c3e0006574a631a0449400f9dca651905bd43d0fc848c3d8072919cf0006584a962a0612a58e814e606f6b30640eca64804684198194000542110450f7268125127f65421907595086410063103047b849449c3e4499ab43d96803dc3e00403e43c4013f1400d898ba58b01a0bbdbcd3d0bc3f6a50e41016d13a97dd38c098764390402590cc113713c1380654ec1e60614ef0bc3fc1f562716f0bd66a00ba862056c139838148d4907bd2fd4954998be192a46c11f057d0bd6a31f157e3001950dc100654170430773f69950a41455d45bd44c00760f60e8642804327e7245730f3138547631a042bc4d81c8fc45b0327b15bb001256a512667f08751080423ef0ad0ae13516d6790af0b000fd89e1ba43edd698c6810ba168639017007654204ff8eb4406e062427631a045883883a1d0a01 0x12e45fa6200edb64805bacb95bb5190d7eb008654004cb41e466ff6f67390761af4e12a54a814d51d665aa5b84ba53a044f54caa46c1b65d93b0579c067c67e874952b05ffc03654941b85d92b06e1b656c14e2748652a0589801d9d99dd9e04c8be9fe8c0cb754806e1b64ec1b7d965a044b83b6dd2011dd2e98e8101bb9980681fb1b95985ca01945f83e612e98e8184a932a058aa4c681632a90b07fb64ca4100931030551d8ca8184b632a05bbc321d5201cb6d93b06d8b646c136e84cb62a043b721201017fdde41d54e9889daddfdccffb658a41fed96390403b659410097613056e4caa5868131a960a042a5942017384b80a9630804025d8cc100a9632056d7fb594241fed6309072eb596c1cbad63b0531200ed0b800543240552a58a8154ba32a061d258ac184ba32a042e9506010edb548058b43b6e12017a84477312ba732754963b06e365d6815280cb8548054a1521cc681b5d973a05001d6a5868150ca1d468176a6635bd94c82416304c042ba31a043b6d0a0111881885889894a91e9210a586c117f2859c59950a586c106632f38067b77987a963a047a05b04f84f72f65d2810cb431806d365ce81731960b050a1cc6810cb842806e365d281)) (cond (Nat.blt j 15) 0x71f6e16817002251949482418af40d7d351271559701dac18dde9df5df9dfe1e8842811e3874a93b0418a29875439050fc887ea4c8241932a10b0418b14ffedfa98a07b7ea5e81dcba10907fb688641feda109043b5d5201932ba1b04b1719865439051fc1865060ac3b219601748532a041827ecfa98a04187c061f8e75db93a06176e4e812431d4c601c7ed85a043fb1d201014b031d95201065c7da96a043b71d20174cb93a05d32e0a8174c862a040372e441061c4186fb82da1b0568d520842816ba0e156cb85da2b04021948c1017f9df93c58ed8f0c9d8f7f72ea6416620ba00edb84044e1ad21d2a4ac11f31f116c0750ed864805acc18c1d45a81d81ddad41e41e81ec97ad060845bc5c003b2e1017b11e50ec874804d5243e966f07e84c652a0427f37a84f00616e8005a45aba3f65a8153f64c8241c65d93b04000fed9507fb654a4106e73ffe9642905b80ca41c990a96a8cb646c1620865da3b048654a93b05952e8ac17a30edb658043b2d960106b06d731c87e96b041b43fb21201005b032195201139441824c8edb6a044e803fb2101e8fdc6a05cab19768ec100ecb64043b19520100026190c15f70ed96480402e590813af4ae5f85f9 (cond (Nat.blt j 16) 0x17a67a77a84bc4bdf987429044a8980985ea82812e5ff12f8024c81410754108044b8024c4041716ec2c57f90b4506489bf9af3b6fe62c1072249981cc1d14f01d97902c82c53c7b6a4424186ba95a05cb44a000edb988041920db93209046062e94e31fb65a812380c9809e41b88e43e41c018aeb6da95a0429c18ae298e9ae4b6a13c027493a210a041d01d4192557307a0790a6014e02fc4b1ff4427207357200da91604036a49810a300a0629c01d94d01748653a0418a6f953109054ac3e42ea14e0106289d811e9ab91ec036e14c147d862d91b049cbb63e56c1153882801e81f9ab12fb6a3e56c1013b81c8f1620ea0a2db8642906e0b646c16fd07c2262270ec7e8c7edb6a041d401bb06c0ba86580418755418e9061cc036e18c1260119ec3b6596010f16ef6b80f90f213b0f00f3548632a04803e5950e414e4062abb63e5ac10670d880187eb8ed96a059991493341a9467e301b004ff0f37e40eab85d93b052e07dc4d18caa46c1854a91b0615364ac10e975ba63a06dfb616810e6343fadd201062b7da85a07ae3e5ac1c7eb85a076a3e5ac10606720018b26aefedb869064cae82c16664b3061e571dd6ea4e8174ba93a0616ea4e8160032dd081 0x122c76b0c2f03856e5ccc032d5101708c5001dc4720929cc4b50ee1f032f6a5a81064d4bf14ce61908641016841990aea46811a72251ddb219254ec1feda95906a57646c10ba864805ca190a546c128eb95018bc2bcb22900cb8440489032d08201b4da53a04d7231321b656c11a32f85262ef98642090400b4428651a04036a1941da65109040b8d654a0612ea4e81065f7b5be56c10c8431807b6be56c1c8ed64a0403219181642d91b04187e37ba64d93b040009653304193300a653304abae36a56811c2ea4c6010bb065c0a945f492be55086412a31f013900f9655072ff65a815a0ecbf96b047f41869061a0453e061d031c196d01cd819200618550aa46c1301866190c699764ec10a4428531a0402194cc11e8131065a0186ffeda539040842931b0550a4c6c11e44ea00182d3a400874240421d082012386ee1664b506285784fddcb5cccbc4bac192dfed953905ef9d2e94e81061f418e81bfb64c241fed93190550a4c2c13fe46800ba722052cc0b74d93b044c92c49b1cad8c6811680261d086412be7ab06081b8d6d8fb018722bb5bf22c72f2e600a65350402750642108049848b09fc5da61d90a410064324049808b08f04841fc2ea1c2017a47a5))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1068a801ca67f1a2068a47dc3b618a01865ba1b061b6e56816b6068800076420804937dfeda939059e4d810c9ef218a4c6c1931ba0b07ea4c4241edfa96a0419ff0ed642805936e4e8100dac36d90a0106f5f40740b2067ffe55082410018757ab7e87ea0b443587ba54a04ccc187b0108c18e8063a418ea067d4fbd6ac036e1541db5421904299fcc19a37b96a3499e9f98036ea4c1066b418ee064dc1935fed94390418f306198910ff0d0a367e0fe531910b0418754283610608418222bf5c02a191c1001955d840095103055e418f01f207e07327457a077b84d93b042901e41e01ec0842951b041a09c4186e00b0b30b40095323040254c0410aa42a931a0592a54e8126c0ba420804fbc1868642950b0407b00790ba932804cf07d06f00372d9c1543ed93209046817e1de0cc1ded67418e15670679d9802f86bc0c64d93b04d061f002a1d1c133d56409e81706791a3e732d06e7ee00bf43a02e86ac210f98cb01b5fb400b8068077842a91b0419e0260004774062e98e418e6062ee997646c1069740299500123d7c05e5da6f95b0590aa46c10eda6480400c18b45ea6ee32273523e590864138d5380fb066e02bddb068018b26310169c7206b818b1 (cond (Nat.blt j 19) 0x54a10c681482cd5ac0b8da65a0419a62654320018360689d8a10c681f986219041ea18aa46c11faedaf98b055911cd9942b1989d72e128100182c0eda98804a241a2f065c029019761c02190cc14cfd0182e062903b6a1a010733e353fb64d93b06a1364ec123b65ba84a0403ad3e3065f1cb8480197e1390668214a4c6c1101973061d401233e73bd126061f8c8c3f805283e33b67fe3e206c72b0609994a4c6c1060a1ab8197c6b70818796a3061f01e8197a001a3b62c0793336ea06094196b00de519c2dd9520176056f468064b8026195c19854219055b8ae44d82a5d0a014226210cb7428040261d1c1062bc49c1b01930470064d419365f84c1a6206e4ff060c1246d30188eb418c498491ff41a683716a6db8643904e8043b20ff6a54e411287fc6e106588047414dfc6019dc187012600ed9550699354ec1879530a04402d9354ec1471fed530905d80006985abc19e10ed3767f20b162a54c424100a9313058a14c681eda310906e1768ec1002a055b937c066ec0068b7fb6e8641fedba390418277e57fc3029590a4c6c10ab07e642ba1b056d189f236d92816220db6548042dc43650b5060a8ac5ae9946e82c1068942bc4a2a5508641068a41a27 0x142a3e0285f495a0aa4c6815977f86657b000e8724056c98e54aa4c681068bc3b69ca0106aa02e9482010f61b0a7d965a0419f5652930b0419f6006b8de81a2a069f8a8c1a3446a068d50e12d8000da765058f419ef6f20eda75804aa52f094b50ec8758051998bdd6a4ca8166327e2b17a427f0edc8580448617190a8101455242500ba94005740ea50ecfe4ebce7615782720e9062cd1c5fdc1aba067bc1938067c519842569c82c19b64fe2af068d0a983b190a01243f52d4ab21d6e92c143f00024c854187a932a0616a4ca8162f77a57d6241a106a818cc61c9f52c00cb93109055fc30622a327d06a94a91952e4ec14384ad4a7013d50850d58acb9ddd86818818bc1a7cb7da65a06dd7652c12774aa001860061850a21aea4e81065f81aac0b43fa6a7069e07a59d52a00062f18d0ff018a44260159c2a8183e065f41aaa66006a9c1f5c88fa52ec18650ab0ad0ac0ae06ab02bc2c0062d066f58b8197b065f4197e064ad5feda43907fb698e410c29dbfc1a312343e6061881a33672542a08a41cd28c1d52b84da3b0403ef00da940048066a8032e15010cb54280433fd54ba93a04fc91f418b266a061069b4fd80061c41a3b18180021908813f432673f)) (cond (Nat.blt j 21) 0x1003b2e3699281b7da64a05dacee8fb41aa612222906b903958cd588dbdc428631a053f000773c7064c818f7063e11fd2fc6d41841a35068dc1b6400db874048d5be5cf836dd0a01cbdb65a044dcac43807b831d0c6010e01ebc7db64a054edca83a807e5064bc19371ac06cf8ebc1a7330d3819bc4e85a64f406aa93a819a91a6401824713d41b5436a36900cb74404f8020af7623650bc4fd03b6be5ac1feda61907e58c824142ba61a06d3658e813b40018ed062e83b6a120106cd41a6a4e1063a419265f31a317d0668002e9910187ba64a0616e9928100a6545046802e90c6015784e600854260402e99501069e9fd10361dcb910904c068c1c88bda631090552e98e813370e9742a91b043b69d20111d4ae86c133000cb7540539c298006b9c01d5080106196542190404ec6734ea06bbc1aa1001a6906af50803b2dd201742b91b0400f313a603b690a010eda5280693658e81a5d964a040258c4c14bd4e3002a590a01006432004019508c15210076424042dd90a010c7642804f842e98ca014fe00a64330402995041064f419b7dcba439041a6506700dba87054062941f43b6a0a01061c43b6a160106bb018a07735a906380a9002ea51c14a246c477 (cond (Nat.blt j 22) 0x43fb1960101013e0c76528044d5db2e1281001bb51aa0608c19b1065bc2a5dc04c548b217692c1c86da4b0480609019711841b933206ee03b5d960176db94a0400fe1b4876932b0419ff00c00b94350419651b2067f46c4000c865005fec3b719601526431a04186c523061acc94706ebb1b6e5281011dd1ec2c888489dcc81a6f069c4e667064f01978064f4193e0096421045f47e85e42981a7a069f13d06b24c6842c106ea09e9cf818203231ac32432506e95e8c1baa3630ed7428045f250ae86c11a865db64a04cddd36e4e8186db93a0403b59501063061943b550a01063632ba0b05536d8e8176a57b75cb94a040681ab106c9cba9f84ad96ac1a6e069bc1a71db64219055d819fd26e067f802e9918100b6545053904e01ac18b944c53d119e81aef1eb063f8b948841936da6421904c06bdc1b347632e976c689f0031d9101015cc01d5098133f060d9e9c1e0024c41410c8fc1b307ae0f500cb654043cc037ca54d93b072fb696810f0067b54d93b041945f5afc1a76001b04ac19773e3019b81aec1621bf06ab81b3a7383a163b2ac23d758432a05d801a703868b1fb612813f3842d91b0400629ffb6a46417651791b76423c38c6e81e18e8e3ec 0x10e732074ba83a041809a5be52ec1aef428310a0418ae0f646c106cd4062c0679032a5960106885bbb72e4c641459f99c1aa4298c42010c1be96715bfb595241475001b7d5b5063d41b205b684ba73a06152e4ec106aa36e1d0e414e907087658c8641380194c8c106de41be9197b821508201754a93b04197766edca73190578909cc42810178939dcb17b1d4ea46c15ec425310a043dcb9c06bb064f8706ee81b705a806bcd0b612e58e81db87639041d8c4201fd96319077298c64106db01a6100b901a3506df90d9b9d0e10e56f61d258ec10ba3208056e81a735b706fbdc851b8066c06ca81abd06b9c1ae806ba81a772e8069e0db86d02a01d50820136542106ec0b80ff88a8218c420147ba63d91b0610a442c106bd4000321000400c840816390043215050a5991aa8b8869c1957bc2190c6010c64318052dc1a785fa06af81abf77d06b81799e89e8ddaea1281501beb0d4d5e8c19bc06e988cc7ed1c81aef0669992b6220172768432a041a370002a50c41085d55805f97068d40160b76da4b041b73b86da4b041aeb066801b714c7a06c5e360dbfa98a07fb68c64136225ae19610ca8113d46965cb84a049842da1b043b1d9601c6ed84a07b3f6de81))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1874910b041ba3061e01bcf06cec1a6621d949281a3cb7da83a04eb4ec40069bc1b7a1a594c86413108503be75ba83a053c1d86152442c1548320a041b7d3ad001a3f3a5985321907e54c864147647c07098d81ffce98fa619364ac13a7420061a0000432100535a557022e065b5df88bc8c13a0b06011ba81ba806ceddf01b6506da0d996b48c8f901a65070bccfccf0ed41af9085310804cf194ea46c1471068e00063e41bbe181a62069901a6572f070b372e5964106f857e41b645fa073068074574075d953219041d41a3506f8470753108041bf729d4e41334638164001a3a06880ef16d5ff48a801d9088101c9c1a38067f81b3806cec1b3d06cf915a30c1bf438f2a3335068c075b3d965319049a01a807f006fd0afc99c010c80010689865319041a2c27fa953209056f4bec006fb88309f41a20068a81b66db865390418e443300f9001950d4106fb41b26db86419041bea062936d950e412802a58d016fbda9321904036a4cc1067bc19f00096323044e18d81b2906cb41b2e06cbe1e4c42813b2fda931904c9019419f506cec18ba578063f1098c4281db863190400a9310804ff8506da41afc06006c981b27061981ab632706adceb43b419721f3 0x4000932110465e1066f8196d070c8306aac1dd7f81bb6069e41ab8072817a59b802ea1001019d41edde81d82f02069dd0c818744eb001ab67a0071f42d01c3366b06ed81c3466c0e6875b93b057903997a83a01c3101188281aec2881c6c069cd0b43071ed9a41bb44ac66a0e45a00e50b9dcb6319053d00068c818fc3a94fb06be81c63654d92b05eada843993f13f54954b002e9500106ce03994b01cb453d5330873108041c3c7e573a961a041c3c754961b05d801a33732960b041a3352e01cb41beb06e941ba706ea01ba9061a01bab061a97be61d0ca410bff987439057b90b01b3742d061b12f410c842013b19873219076e4c8641060b0e43407222247b3ea070f819f1070f0837d4bb5e9f96321904406a881bad3f34bd3f64bc3d08c1912ec88d243b545dc1bb4070d0aa53d91b071fb69681001a613fe3fd22e48c0614fe4323f6e14c64106ec08aed4f646c10689c03e50719aa3b65a810679fe5950a4134fe4fe01a2d42d0c7532804fe9b3f3da85319041a63c7ea85a050c00064ed0c4197e7ad0818be3a8071816fcfd57812c0fdc1a6b110bce3c19e206984ecc1a293b70018e236f36c06ca473f43f34af0cb7408056b7da96a05d20c4281) (cond (Nat.blt j 26) 0x113b63a910a048070fc0009765005cd4025d51c17af070801ca5062cdc8003a1d501754b93b041c7e071dd089098bd44d5d0a442c1b73d91b041c38001ae84a4070947c87cd09800f67f006b981ae7070901c25070981d3366c4ab063a4c94c981aea3333a9066ac80d2d41cbf559c820630f95819f613f5c3f004ad3364ae074d12c93912019892f59ad4852f99692fc4c818b974cb83a04cbce9db832ba1b05991f4b074c832a041d30c8db93a04006bc89a9532190494b8cbda95a0494b8001af600ed9840403b65d0100ed964052e1298032e5581141aeb0c76538054cae86c14b074cb53a052c000a51d28c1cad4a400c865406192e86c106eed8f840e5654932b0419e112a863ba1b043980311f52852ad28928d2981d5294062c6354eb0ed65480594ee86c1865ba3b05976e4e810f8061fd1e0bda1924cac100036e6101061e02818f0fa58a57d0a7b1062901aa806f881be506f9818a70bb62c7d1b002a4c5412bf0603ee00a9211041842dbea4c8641073ec1969071ed1bc4bc32e18e01071f2618c864198654190419a447946d00a91030519c1cc1d8c82015603f72bb3ac002dd500db9670455f6590ca41db84329050ea58a8106ad59c148c1ca2 (cond (Nat.blt j 27) 0x10c4d41a3617613017e073bc2f44c5191da1a99d298ca81073b068c07f10738818a36a412a0bb12e011941ce77f0071856a018a25a24bc12912d17b0ba11185a8d6946075b42f15e9ad004fb5624b107495fe1be81c3e54b066dd190186d0bd0619d58d78402ea4c011c1b6906dc41d785e95634d672257617d6385775b57ee070fc1ce45a6074e92e96b02b418a25a0178b75d93b045e16890f9d2e8ca8174b632a04caa44281b63d91b041c76001b2506c993883d92bc1c640648c1d722304e44ea065b436dd52014ff4e0c7db65a043a4006852a00d87610460f27697e4070d41cb5d7ed96a04406c8402ea4c814bc070f81d6c4be4e406c8c1b394fa4ec06aa53cb1f6a56810e400182806d8c1d2513c075a81cf0072d94673001afc13a0da9658052881b3906098036ea54106d801d2206a901f84e41d675b8072e01aeb233129874b93b04406ec41d3e62653216b13f16c0a8160072e15ec1d2866616501ab42a550a01441b3506ce0182206cf44d81d645b5071e61dae4ec16ed13913a168623732a91b043a150a0113ccb9631904687b965a05c98913b071fc2479073e85941cb0072c41ab17a813c6fd13d010a55ed0b5ed01c252fc56c062e109d8c281 0x401d50dc100764300401d90dc11f23a81ad0064317045d41d7b48fe76d4c8641081d38073fc1cbb072f031062092fd0f700a072e81cbb072f8021d0c417229874319061d250ec19874309041da100b953104290c42010043102048d002ea51810ee001b75073d76e1d864106ecc1bb4075ec1a68064cc1d3176917276a7716e400ba744048241b2d2f6590c64143a951a04d074e01a760ec9648041d2e39e9d04540618c00a9641c3906dbd4c81a6206eb01bae06ebc1bb45ba070998b0192e765603a10ca01008743604210c420108432080403a1d1010fc437651a05d0ea46c1009651504025944c1dc965190402e9d081060e56ec6075ac1cf7074841a38074ac1a69fec951907654c824107481de7729d4641a7c953a044060cc0073e01937060841c72062cd6cc1cee181925327610a04c9d44281009610306dd7646c1072a80072063b81ca9532910b0405a26a8070a44d80071d019340768daf12bc1b7c6e54a24f3065c13d54c4029acd9f8cf01a7b062b0183919fd41b3676ba93a053c5af018a9071c81c74064c81da11a633f6bb378474064dfb6fe9ac16fadc8631907e98c86416b5001b6e06dc4183b06dd85bc1d7d5ee61b1a206ea44074e01cee))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x5ef81afe7bf11a843a90b0402a10cc17c1c4d944fc007b07c07f0746bc32a06e8126d44c193c1ea101b2b078a81df41467fc071ddff41da400d90036e6001141cae06f91bec1c210708818ed070910fc1c29077ad7071ec18ef1fc5a706db41d650768419a32fc501dc1e41e81ec1f41d770726ba32806df9065244193a1e8da75319041b280789c1df1d654319054c9842c17f7071c9fe01d7f001cfa073f01cfd073f81cff074801e2c2ea066fc7cc1908d5d9419419e20779cff8ffc1be306fe4036e5c015d806906ef802ea58810ba31080499c1b6606abf2f6e5a8106a9029d681bd5ceb25768ec10ff03b661da412cce02073cc1cf5073d819b81ec75e4520630a46f27370f3001ca200b8763041bb76ee06fd01bf5063801bb006ff0a071b818e21ef674074e019764ee7ad0628c03650d41071dc1b70181ac1bcb0736ac070f98b42150ca01061dc1ce800543130550dd86c11ae6270649d8a65950c6410210ea46c107b20019b981d2f7001d90c81637070d81d7fed9643904196c7e5062a9b06d9d0ea5868143a960a0430605448c0073981ce738f44150c4201064310805149b84c98481c98006ee401d94c814fd0b76538043b81d6a075c801d50c01 (cond (Nat.blt j 30) 0x14207e20cb7538053e94dd90a810190ea46c13770789c21d0c201077a190e442c1362076aa98b646c1001c07c814c8420106321080420c842010a32108050dd94a811eb98763290772e8ca41073e81d6f0b107607c070c81c6f071c01c72064f01c77073a4193d073a9d0ea4ac1064f41cea0ee6a83dbb83b6e0e01076c610ee4ac1064f8e7250e43c025885c13cb078d41ab8072d818f0075849007543205207698021d50c1410dd8428100c8754043bc19fb075e43b720e01b72d91b060f2dca8101b67ab75d92b059ec1b31074071f01979001de1370074dc6a01bf50b5077886060ec720964197a28186106cc01b3e001da31a7301e6a0b8281e2a07780193006ce0193283ba72a05be20ea58a81dc96219041bf10b1076fbfb248641060db729c8641437210a042150c201441972a75c92b04183806c9c1b35001bba07289bb9d0e586c1005f5fb41dff06ee01aa2072801db16a0b87d92b041e3b743962b054ea58a81066f10e1d4a8100a53120402e94c0172a961a04029d49410edb538041dbc06596d765d281753961b0550dd8ac106ec832d50e01001911181841d6a077b8da97a048e41cb306fa5c8019a806dc81a08e81abc070981c29077c01a81da6 0x4b8e1d6e4ac1079ec1bef654a91b04af596a5928100a6547041d37627073c832194e010e86538041d94820107bd0d07321080429e1cea4ac106f83ba52a060ed94a8106e52a910a041ef60789c1ef76f5a52d91b043fa1ce010ec87380721f696c16f30acc65d94b060f194a81001e686fc069dc1e6326307bb8185f07bc01a37069e81eef060001e71062004321105707af41e7e0c1ccfa41e7906fb41e3b9643219041e3b001ee206ad01af3481e3907b94d067d81d6d2a70853208048f94dd9068153a941a054ea5868107b801a2f0c1df816e185b02a5cca01006fedd3646c1069b0c9d04281010ca442c1732910b041a6f069a00dcba419041d6100a641307b650864107ade16a50a8106ebc000ba752041eb1070a01d3cd943219040853b92b041e66078841e6565322a07991d52a46c1079841eb61c19fd43607ad43b6dce01066a868421cc8201325410a041eab07a81ced906810cb6538041a3b0019fa73a941a041e340658c061a83ba62a060ea50a81fed9429041d2d83ba42a04207a801e35381df7077e00241df6754b92b05d4ee4ac17fc0c87538043a1d4e01520068dc1ea54b183b642a05d42a910a041a2d076ce0f2d8a816e702dd364ac1)) (cond (Nat.blt j 32) 0x1c7db83a0431cc4201031f6a52817372c1b660b1001d395ff070851075bc706ef41bbf06fa8eb8cf01d4c82012c1f34006321104014c8441987641904aa41bef071a0c990428103ea50c641943ba1b04c07e8c31d0ca01732c7db94a050881b6a00cc4bdd94e506c133875cb64a05d721928107c9d90ee86c127c06cd418ac141be9000150c88118bf01b3d007532106a50c86410076536041ac1cf506f8c1de22a606efca9c2d8aa800f106d9875329061ce50ac13250e700942170469875429041b39062e3ea5086413ea6eb07dc43b5d4e0175db94a0400076546041d50c2010c7543804031d9501410816f81be06f559cf218a8173cb62a07fb6d8a4128207bc41b3c20c079b00277986542904bf98f81b2a0db6538041bb206ecc1c22652ba1b055941f630ed652805976e5281001b35864ba2b041daa469001aff07f9865329041ee706cc81b69436210a041e610002a4854100a941505ceea4a8174ba92a04032dcc81061a43b71ce014306a6738542a041b30001daf12f062c01ce57fc077e01bb8074881d23072f81d24067bdba41d2a077e41d7c067c01d7d077cc1d26067c42d81e6606dbc1d7e076d019f4079a01db6076dd60075434041f26 (cond (Nat.blt j 33) 0x4007ef4400ba914042fc1928661281c21076b8032e18810788c2dc007eb01eed070bc4e853ac72907df618ea46c107bd002190c01181fea63db84d92b0418ee001f2b0e0654a92b05b9c19340bb06ecc025040c163907bd41cab07bb9ce190a81077c321b652c100852110419626fd12b73cb82a041fb90fec73805bf00241e631e3065901d79062c02d41eac076d81db7075c81aa377d076f81fa007cb01aa4078c41ea706a941efa7a106ab01f6b0e87438041e3106ab03f92c818e5078cc4f018f906dfc71610bd163853ba2b05d4ea4ac1873ba2b05cea50a8136e12f0e00bf0b207cb01b6507280dbc1deb16c0b70e37a07b3fd9421904384006ee09f41faf078c81eb7078cc3e4007aac1ead07ab81eaf07ac01b6e07ef41b7006dcc1b7407a941fba5affedba29041c27076d41d73076a81d6f0690e232a4b96ae06cd8a0720754328042b01ba206de0388db81c7b078a05075ac1998c41c330709432d90e0107b861e504281063affb6d92410752ba07d90007db81b7af943219041b7406ec41d436d90e014753393705aa074c01f6153ba91a041be246c063cc1c2c0261d50641281b6a06dec32dd420106dedd60c428106dec646883ba91a05ceea4681 0x1079a01f680085311041ef90a0b0307d905ce0ca442c107bc81efb010bae13646c107be4ca10428100f941feb07d981b76078860ca506c107b901ef600e9c6dc6e04cc3a06f21ce58ac1f9873290439cfac6b50f5cd43a040e91e107ed81c21066801e2907fcc1f346a61a106f07d881f3c07f9c1fe4079a4fcc1e3833517b853910b054e0842810a0a01f3976c76b071070003b03b43b8c078981e2306fe01820286071cc26ab1c1f00070b0036a48c107cd83fa1ce442c10cb7308040071a41dc5cedb6a52813ea07eec1c3d06607cd992ea4a81072bff6a4864107cbc1de90040f31a606ed01fb6db86219041c3b0708c1de707cb81f2d72e072b019839400f31245e6190c6411a10065430043bc0190c9416a406ebd3ddd813e81ead441fe207c8f2ebfa6c107193fa58864121b88193a0649580a08210e442c1843d92b0402150c81438210a041f2400d854504873515ec03b1d0e01003b41be542a4ed072f8019080c10788c1fac589171fa5968106099713b59cee98a8173062a910a041efd001fbef965319045c9cd81efb7a172d4d2001de5076a838838fe590c2411350e3064adcd12c53cd2f03941d7a06fd1d841fa5076c916f977f070d214f64ac1)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x51b9588443d75cb43a061d6a4ec1071ec1e2c079901c78001944884801cb31b901dc41f2907cac1f2c181e7700a9414041e380a0f01c68101c6e0eb1763428a0b8da94a054f01c7c07e9c2e86d9dfc3f50a01fe21e7da65419041eb5001fe20f2421101c7a07e940207e470e707ffc1fe10a1b43c4036dd141534875910b076e10c64107e85bfad0f646c10cb43280400c688287607bfc00a18cf0e016b07186610c8641071cd0b01d390a1d05078fc1fb7061e1e16c07a90021950c10728036194a0107cc8036e19c107bfc1f23078ec1f2406ec01fa60a1a01ea807a9404304240a08423fe3f90a0901e7d001ff70ed17f06eb81f78181cfb07dc01f76081f771a6541f2607cbc03e4081e7b0c1f00079e01f78481f2a50283d01ec97d81f2d537c8eda5a0400788828260ba9108042ec1dc2e41f710db5328041de83be071c53f54cc01f5441e3207fbc22891e1073cc1c3500ff8fe41ca1070cdeb19ec1f6f07dc41ee037c07fdc1e7c37d0cb632804507095281ac89bc0210c8014a807c9058614a442c1528310a041f6a436001c6017f76ba43a041e7307e951a8de818301762f307da009875319042f8ff85b82f0ef01fef06df57b81f6707db42190ca01 (cond (Nat.blt j 36) 0x468868d29c69002a509411bd00a94130402a484c107d8444ac0a1f4287b069876a50c641fda942905f9019bd07aac6cc1ff107fd81d70001eee3eb231062e01a361bd068f828f8061effb6906411bb0a1e849c287c0b70b842106280186c001d2a7b707dbc32691e517a17b47f235a94d92b042875071cc287707ddd2981ff507bacfa0287a061e02d42d86e41fee12506080008b07ac02bc1ff70733eb075881d2f075841eae070901eaf005d3aa50c641a94d93b05bdcb9c5a36faa62810a1c01ff0071b8287207fb02f81ca1141a5d994b81ad4a031d94201c7edb4a06196442c106707f9800084322054801f7c1b907a07b07f912c00073d81d214730a1b0590286a06fe81d37002987950b55c41c3913fb6e12417bb06597e61086410170a1ddfd83b658e01062d01cf40a1c81c7e071cd5a07f818a60076436050f92fc1e352cfa0caea468163ba91a044944ac3b6cca0106e00cb634051a44ad098fa032cc420139d72d8e8100c7634042ea18e01b3da91a05ed01dee072901e35079b5ff000c3d84c41c6b071e54e76d90c6410ff071e5ec9c911072881cbf079ac0586d40250c8c10f81e8070fc28a80a1d81c69cbed94a04036e114121ebb6d0c8641 0x10a3cded828ea06d073a028ec0a4d41b3f1389854319041d90c201066c90d4842817f3075aaa550ca412340ed95480654a842c1952da1b0418b8008f929951e64e14bc1e21e40a39c287607ae14f41fa5142962076c028e27ee22e07bcc1ce0076ec1ebb13000a95130419bfb69464106a0a38c2fc292b06cd41cf10bea5432190429300a4f0006a901dbd06548026108c1075a019ba101a722297c1a640a4a0025508c12c02a55101076c01eec462076d118c2939466180281f6907ad41e3507ba81db852907ba53891941eec07bd0283207bc87178271fea9419042b403fae9410a48c3fae1e01190c9442c1b8ed54a041e31001ee707bb61e55028107a9c1dbad543219041e2e078bc0075801da80a0a41ee307584616f076fff69042410bd63ba41a04007ba84069d150096423041d37074e41d645284b617c0a2bd2ec69d3b7f6a506410a2dc1ebe0a0901da3069841de54e317f00292b0a2ac1ca90a2b43e41d620065431046ac5fc02a50cc1943a91b0596150e810e74328041cb75396750a2a428221d0c0187b943da1b041c1dbb6528107f0fe765806d0f686c1e7fdb4a040502bd21ee53e535079010a01eb307ac10981e784270a2a90a88d802711ed)) (cond (Nat.blt j 38) 0x17650a3dc2934077b9d981c200a2f81d2f067f81cb20a1e0287a0a1f95c4282a061d59070a81d0c820107590ea01ffe07bdd6074d419ae077b8407dbd4e36994c641db65319058fc1fb906b8401c29ac07dabe550c6414210a2a01d7d643d91b050eea4681128cbd654a072fb59281060b400789c1f710a1f0be028a21c297b0c84328042823074b18e7e590c64100954370598cfe723b692810a1fe90f646c1000210c4c1438651a0428bb0828335670a084287b3f4004e0ca1442810a1e6e17646c10190e546c17a967c003e8628296d077a01cff073f81d31832951b0428230a0b0007bf01bed07bf41be10eba968042ea60e01073f81f20078941f2107c88283c0a0f4283e0a18028610a1881d21535281dac0718881029630c28f8077941fc1de40768fd50c8641011f41cf40c590007bf0280db800a4fc1b690b1074955bc3ca550c8641863951b042963073d01cf500b909807d47d844fa1f707d2310760a5c5ef428f1073b81cef0a3cc4fd4891901e818f40a4f01b6623524a1a1066ecb7fd9875219041d7307b988f81fb3341cf10639418f900e4b223e1f4873952b04506ad01d41aac069d020a4e41aaa075f41c4000954330464b6a54864100296a (cond (Nat.blt j 39) 0x10147fa0a39080a6ac1fbe0a69d0cca076ac000d976504036619410718c2921075c819270ed9738043b6616010ed98380428b80a2e828bc075ec28be0a2fc1d7d5b10768428b200ecba30429a40788829a0076844c0807b841afa0a6f81cf106c8c1803061076907841d81d710a5cc1e2d07c9818c4ec1faf06ce820a7bc1fad063a018a1465066e41835079a81fa50a3ac01029f007e901e7a0a3a86079a419b8005bcc881da607f0a78ae3b652810a7b058c2ebf6a546410a7b42e01fa1079dc2ebfaa546410a3993e41fa64f6066d13d76e19464100f94025950c1123001cb358a16865432190429ba18032e1d810c87438041d740a2943070cc28f10a18428ab0a2b428af0a2c428b207db81d705a4009873304283c0a0f83f8007fdc297407cac1ff90a2d440a0d81ffc0a0ec286d07ef42876002839074fc1ff60a5cc1f2a74a961a041ff70a2cfd90c864107fe01ff90a1cc286a001c3707aa42dd0ca0100943150402610dc10097430040250c4c1fd9431906e1f652c1cb7d94b04025084410a08f21f652c10a1f0287d0a1fc28a10a2881d6407bec282f3b607fa41c2363f879542a043b8ebc1b81fb406880007a8c1abc0a6801baa07a901800150c441 0x107fb01fe307f901df306ddb6594ca410a3fc292206ddcdc8293106de01ba906ea0998033406f0606550829e907ff01fe20a79429e2471076fcda41de5077a41de600297e073b81bb607bd82921071a6e3550e811af0a58c28aa07f801af746d07acc1ffd0a0812078991572341ef65ba2a728286a06dd772e5924136fdcb94190424ec070801b6f5e20a5d41925072c429fb0a790407db01c7b0029ff10dfc29aa07be8de01bfb3670850a78c297b36a64da53a000a79c29a007da81caf071e5ce99068100cbc29e807d9ccc3f65906410a6fc297707ddf729d0641621334072ac0466d6432190429e707d9c035951410a7e41a690a7dc29a10a6881f730a68c29730a690ca8cb450a198007dc0cec1cb00a1d41f6b07da829b407d9c1cfdb87d95b04283d0a7d4297f0a6801f7197532190429703270a18d0c9842c10119028f506d337001eed076d828f543e00ff401d50cc16cfb01fac07bac29b400875440428ecb87d65b04006c9c29eb06fd41eef13d1c28e987ca96a041fa97ff07f9829b007b9c021d0d012310a5943b42a14e81c760c29e307bd01c7b0a0c9ce99468106cf01ef4071941bfe0a5941ef50a58c007aac296d0a59039c3b29ce013314b0))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x428680a1a41d330a8c01cb3626074d8ac92074e01ffa1880a79f725486410739829e4a6c954a042a3c001b230a1801b240a1941d300a8b588c1d330a59a1ee59281074d173ea83a952a0428bd134fd95219041f3d0a7860e994a8106cbc1ce006dd0ed40191c118150d886c107ffd8f41ab40a0f42a27543a91b0429bc074b0293f074b8d9818763ff3e407fc04bc29bddca5219043b2952010030a0d81afa0a8b42a230a6e41d290a4f01d2b0a398e3fc0a98028b50a8f8ff41fed0a7a29f2592810a6e41fb90029fa1029fd0ca94380428370748c2a2007491b0a6d81d260749c2939074960ee58a810749c282228b0a2c4fe41fe90a58429b6482a3a40c3428ab3fa06da8eac1cb5441bad06eb01b7938f07ed80dc94319076e50c641fd943290403650cc100c96450402e5914107fdbfb50c6413429ad073f41cfe0a4c01c78073fc1ffa07fc36e1d8a41db8732904282c0a0b829370a29c1cf90a6b01cfa202a301802a594810ec965804287f3ee06cf8dfc1ca9141ba106e801b6d754a92b069d324ac107ea0006dec706df51901b7e3a483a642a041f760729403254f507bcc1b79141f2183a542a04ca4cb829a800ba6570429ad07dcc1bb73300029eb (cond (Nat.blt j 42) 0x1072f41a6a077986801de706cc819ed382a790678490a780be41f3f3ab37806ab8ea47b86476550ca41066f323b6568107991cf214a812b3db85219045f45f800aafc5fc2061985e43c85f41e6117c2b1001a36069b41f7e0086521045fcebc1a3617e002872fecba29042e8842010c2aba7c2abe068c81a69b95da2b041f79240144b8196806790a981fef3ac0a0d8007bbc1a76b95d92b041ab407dd8021d48410a0bc28fc241ab42d780286b0a6ac500a9545044a81964067809f218ea4ac1378b7da86a04fac00cb9548042ab0ecbfa9b07ea548641002a33738652a042a300a2c428772730002e1944106aa72db656c1078a96d01e2b078ba18f64ac127a1652e9081e2f076e42a7d066e09fcaf429a52bc066dc00fd543910b0419b10a68c1e72066d4aecae800be2660a29c5841af3002a31181ff206ae828ba0a7ac2a230a8de10e58ac143d2650e507dd82a7843f0a3e02a750a5dd4e1d068106cc02a2b06bbdd4e58ac10a7f029fb07185506582c1070d01e2706c980342a6e071e01f7207c876550c6410829e90a8cc28660a0b02a7e4bb0a5a04ec4d44f04e00192e84e84ec1f6507dd828e40c29670a5ac4d02a320a0cff6a54a410a9f000a3cc2829 0x401d50c411ba3ae3a406db0e0a3a428ea0a29428eb0a3b01db60649c28f10aacc2b81db7076e028350abe11f42a690eda83804287b076ec2964241fe94701243341bb0a8f840a4d4c96d654a041fef00d9657041fe307e0a14743fb1ee1a9241d7707fd84942a67014dc5111cd2a028794a90a9982b82a640ac12406fe82ad0ecfbc1d66bac965a05ce994a8107f8001331ea07fc41fea075cc4800075dcfa43001d2d063e81e02974018d02abf6eb0a8d43d04c01fee07f9c3f400a4ac01950cc107a9c1bfd07f94794680cbc18f6075b82a330f907fb58c83ec2a3e0fa0a8f01d3e07fb82ab50028b90a1f9388287f4ee0a6ec29bd0a6f82aeb069dc1ea10aba018bd33007d9828b807d9f1f6e5a8106ae8ee071a52c286a0a4dc43e30830a7c41ea51b607fcc28a55fb07db57f02ae65ff1bf002ae8063986841aa407a90b8402e0176079c02ae4063901f7a00690d952ba1b07236e5681001db91a8865ba2b046981e6b2bb0019e1c8da95a041e691cae614ae86c11a31a4017b01e631700b262c43c43d3b843e43f4624b7062074d429f30799029ad0a6b829af0a6c41e700a6cc29b4079c9a98490293f2a817c0a5841e760a69c19bc0095217041802ab3)) (cond (Nat.blt j 44) 0x4053906ae03ad50d94ac100a96540428e707a802ae098762190429a20a49029250a4b029f8543ba2b043a01df10acc92dc29f906e883b2d520107dbc29af0634780a8b53812a85d58aa58681c8edb7a047cd50d842c15a70fec838042a3083cb52a06d4b646c1001b660a5982a770ab8c1b680a2f1d2a58a815320a0881dba102922070f854ae42a961a04287647216a4a7002afc36b302a750a69428bb06fc81b630a58c2ae012d06d942aff0a4819841b66076e1beffb5906410abf12ac2a3b06dbb2eb592c10aa941de8078882aa64b96b34a44310aa9c2aa8004e97f4c0abe4da029a20728c28b806fbc196907eac28f50a3d828b10a3e01de2064cd6f828fd0aafd4a4296f0778c29700a7981de40a1852a42a750a5c4183938912a0d5b21cee4ac10a7f029fd3fc43e0aadc06681420a5803e08000190c8c16f985a963a05ab43f4047b47d4b2db962190428a24b20c29fa0a9bc2dc3ac286f0abcc2a7d001d72338002aaf091e11e92bc28a04b00a7e02a6d0e90e70abc438c39029624b1070851881d6c0e8071901c63070c0394398286d010810f90d41c630f107f91aa0dd43c82af2073c01c3f6b2067d42a650aad01da10abac3d0283c075ac0121 (cond (Nat.blt j 45) 0x4fd80261d5c176e22b06ef41801dbf095b160a3f0293a0a5883fc2b690a79c1ec283b3c6ac0071e41922079c02a2f0a8c06004321604283907c88197133f0a8e82b6707bbc1efd0ad9019390a58028fe3ee0a4d47a87d41f6200db6440436d0ca011e37fd07ef41b35065841f81a6407fdea550c6410ad942b630ad98000543230484683bc23b1fa1f622e0a1801fb81c1fe90a4cc29350a4ec1f3c060e42b620a7801d029b637f068a1aa02b3507af420a1891a42aa50aa8c8dd2852881e2a621002b2a0c2ab962064a951a041e2807bb11fc1e73001de607ae51fdcea54681079c08cc1eea07af42aa1079d5cad946813a40bb00292a0a3c02b624630a8bc2b3c63207bc82b3907edc28f3066dc1fb40a98c28650a3dd9b41fbf66e6712310acf42b380acf81fb9010d12e86063d41ae70798c2a221428ef0a8a42a2b0a8b82b3b07bb87e01ef1064b4e8028f207de44328066dbfb6a4a4185ba92a050901fff4260a59109c2d01f26068e0007ec01ae506ca10981d41dc1e42c41c82b3a0029280a4a4292a077d429300ed077d82b374bc077dc29b5069077e81dfb4b017b3740e80a6907ec1ebc0aca81afc0a58938c29bc42f4334324340b50a8e92a41b6f 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000023c1000009f0400002fc10098763040261d941000004f0400001bc100cba8504032ea1c100a9765040372e8c100dcba50402ea600100ca980043b7262010a59c2e9d960100ba97005ded39c287f0a8bc1d0c4201064a42b0187d53b067078f41905c81cd0801d23))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111, v3567]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_case3Proof
