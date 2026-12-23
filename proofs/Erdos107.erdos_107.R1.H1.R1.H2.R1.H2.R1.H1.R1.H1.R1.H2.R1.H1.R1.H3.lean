import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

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
  h 0 1 2 = true ∧ h 11 12 13 = true →
  ¬ (h 7 8 10 = true ∧ h 8 10 11 = true) →
  ¬ (h 7 8 10 = true) →
  h 7 8 11 = true →
  h 5 7 8 = true →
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
  h 0 1 2 = true ∧ h 11 12 13 = true →
  ¬ (h 7 8 10 = true ∧ h 8 10 11 = true) →
  ¬ (h 7 8 10 = true) →
  h 7 8 11 = true →
  ¬ (h 5 7 8 = true) →
  h 9 10 12 = true →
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
  h 0 1 2 = true ∧ h 11 12 13 = true →
  ¬ (h 7 8 10 = true ∧ h 8 10 11 = true) →
  ¬ (h 7 8 10 = true) →
  h 7 8 11 = true →
  ¬ (h 5 7 8 = true) →
  ¬ (h 9 10 12 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 5 7 8 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 9 10 12 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,true)],[(1400,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4032a600101700ba9730400f100ea8730400ef00da8730400ed00da8710400eb00ca8730400e90f600ba873040081bc00e60f300ba8710400b600d98750400b400d98710400b20ed00b9873040081a000af0ea00b987104012300edc6604012100edc640404c0366194100f00da765040340369d8c100b00da761040340365d94100b00a97650400a200e87650400a00a900a876504007e0a700a876304007c077009876504007a075009876304044036e14010029c02a615810029402a6148100e00eb7540403002e9d58100a00b975604007800c875204007600c875004007407e00b875404008c001c41ec02e1d481001bc02a1d401001b40261d40100900c86500401c02a19401001e002dd9401001d8025d9401001d018c021d94010019802a611010019002a610810019c02e1d1810019402e1d1010018c02e1d08101400a8743040100261d14100000007c1009874304010021d914100000003c100876430402c021d518101a00765420401002a1cd4100000027c100a873304000000bf04021d4d810100076532040000003f0402a6088100400b872404000000af0402e1c88100600765220401001d944810000000bc10076502040400148410100e0052102040300108410100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1005902ea10a01005b82e5d0a01008d42e1d0a01005802e950a01006d02e150a01004f42e9cca01005902e5cca01008ac2e1cca01004d82e94ca01006a82e14ca01002229007e88902e1d4601008882e1d06010068c2e14c601006842e1486010049c2ea14201002220007bc7e42e1d4201004b82e5d0201007d42e1d0201004802e950201005d02e150201004982e5cc201007b42e1cc201003e02e94c201005b02e14c2010079c2e1c8201005a02e1482010078c2e1c4201005902e144201007dc2e884201007d432484201007cc2e484201007c42a484201007bc2e084201007b42dc84201007ac21c84201007a42d8842010079c2988420100794258842010078c1d884201007842d484201006fc25484201006f421484201006ec2d084201006e425084201006dc21084201006d41d084201006cc19084201006c415084201006bc2cc84201006b428c84201006ac20c84201006a41cc842010069c18c842010069414c842010068c10c8420100500fecb40401068803b72d010000001fc117f00edcb204017d00edca604017b00edca404017900edc9404017700edc8404006500fba8404006300eba8404006100dba8404006800eb98404006600db98404006400cb98404012900ea98004012700da98404012500da98204012300da98004012100ca9840400ff00ca9820400fd 0x65d508241011fed32090403ffb68424100dfed91090403a0cba910904027fb58424100cb0c9e61d84241005fed41090400ffb4c4241007e4ddc3fb72e0100dd43b72a20100dcc3b72620100cc43faa620100cbc3f6a620100cb43b6a620100cac3b2a620100ca4372a620100d9c3b725e0100d943b725a0100794d8c3b72d60100d843b72960100cfc3b72160100bf436a6160100bec32a6160100be42ea6160100cdc3b71d60100a803fadd601009f86c83b6dd601009f06cc372dd60100ba83fa1d60100ba03b61d60100b983b21d6010021b500b8cbb43ee1d6010031b40021b700afcba43ae1d6010031b20021b500aecb9436e1d6010021b400ae0b8832e1d60100bec3b7196010098c5e03b6d9601009845e4372d9601009b83b619601009b03b219601005ccbc43b72d20100bbc3b72920100ab436a6120100aac2ea6120100ba43b719201005983b6d5201006d42ea15201002276009f4a9c2e1d520100588b803b72ce0100af83b728e01009f036a60e01009e832a60e0100ae03b71ce01004d43b6d4e01006902ea14e01009c82a614e0100226d009a89d02e1d4e01004b03b6d0e01005ec2ea10e01005f02e9d0e010068c2e5d0e01009a82e1d0e01005d42e950e01007a42e150e01008fc32a60a01003f03b6d4a01005ac2ea14a01002260008cc8f42e1d4a01003d43b6d0a01)) (cond (Nat.blt j 4) 0x6a594ca410059ffb50ca41006fb2e50ca410118e61d0ca41005d72d50ca41007ce5950ca41004f7fb6a4641004effb698641004e7fb658641012b32ea5864100f87725d864100effea5d864100ef76a5d864100eef2a5d8641010c90ef6a1d8641010c10e72a1d8641010b90a7661d86410049ffb69064100497fb650641010c76a1d0641010bf2a1d0641003fffb59064101088ff661d90641006bf65950641006b6a5950641003dffb68c641003d7fb64c641010876a1cc641003c7fb58c64100fd0ff6a1d8c64100fc8fb661d8c641006caa594c641003a7fb50c64100f9e61d0c64100397fb6886410038ffb648641010db2ea4864100fb76a1c8641002f7fb58864100f80fa6a1d8864100ef8ee661d88641006db25d48641006cfe5948641006c765948641006bf25948641006b6a5948641002b7fb50864100eae61d0864100cce61908641004f25d50864100297fb4c864100cb6618c8641005a71d4c86410059e9d4c8641005965d4c86410058a994c864100582594c8641003f72d0c8641004a5950c8641001cffb6a4241001c7fb698241001bffb65824100f8b2ea5824100bdf6a5d824100db8ddf2a1d82410019ffb69024100197fb6502410018ffb59024100187fb68c24101ffed93090403b2cba93090406ffb58c241003ba5d50c241003ae5950c241015fed92090400e8 (cond (Nat.blt j 5) 0x15a9eda876904057e5a7fca876904057c5a5eca876904057a5a3dca8769040578573dc98769040271feda9490402e0feba94904026dfeda64904026bfed96490405becba96490404efdca76490404f1fa976490404efda97649040566dc8764904056456dda8764904056256bca8764904056053bd987649040239feda939040237feda639040235fed96390405a8cba9639040231fed76390404b7dca76390404b9dc976390404b7fa976390404b5da976390404b3ca9763904052a533da87639040528531ca87639040526521d9876390401fffeda4390401fdfed9439040570cba9439040527da87439040525ca874390401f5fed643904026ccb96439040477ca86439040479d986439040477c9864390404f04eb987643904027ea97543904027bd9654390401e5feda9290401e3feda6290401e1fed962904046bfa97629040469da97629040467ca976290404be4e7da876290404bc4e5ca876290404ba4b5d9876290401b3feda5290401b1fed95290402aedc975290402abdc965290401abfeda4290401a9fed94290404fccba94290404b3da874290404b1ca874290401a1fed64290404a447f9876429040231d96542904022fc965429040179feda329040177fed9329040175fed63290404784739876329040239c975329040237a975329040234d965329040232c965329040230 0x1652931b0406b26ad876921b0406ab879431a040635769431a0404bf759431a04043a542761b04046b532761b040469532741b040434542731b040465537641a04047a527641a040478527631a040476527431a04043c532641b040427542631b04046f526431a0406aa32b870a04067267b876a10b04067987a910a0404ab65a910a0404aa75a610a0406b885a210a040462752940b0403f6754910b040427753910b0404a0759430a04047e759420a04047c759320a04047a759410a040477659410a040476759310a0406a4859210a0406a2472759210a0406a046f659210a04067e749210a04067c439210a04067a438210a0403ba542760b0403eb532760b040420527640a040437517640a0403fc527630a0403fa527430a0403ae547620a0403bf537620a0403bd537420a0403a8547320a0403f0527320a0403a4547610a0403b5537610a0403ea527610a0403b1537410a0403e6527410a0403e4527310a040636378547210a0406343a9537210a040632437210a040630327210a04036f542610b0403a0532610b04037e536420a04037c536410a040367546310a0403af526310a040622363546210a040620374536210a0405fe436210a0402a9feda96904052f2a7feda7690405312a5fed976904052ffec976904052ddca97690405a427ffed87690405a25abfea87690405a0))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1b7c842a0404f7b5c842a040578b3c842a0404f3b5c642a0404f1b5c832a0404efb5c632a0404edb5c432a0407f254b872a0407ba7e3876a92b0407e1874a92b040737864a92b040564754a92b0407bb873a92b040573753a92b040570653a92b0407ac7b5876a42b0407b387a642a0405a275a642a0405a075a932a0407ad87a632a04057c75a632a0407a987a432a04057875a432a040777874962b04052a754962b04053b753962b040776771876942b040537753942b040534653942b04077076b876932b0404fe754932b0404fb654932b040564759642a040763879632a040560759632a04053e759432a04053b659432a0404f0543762b040521537642a0404ec547632a0404ea547432a040738876da1b040736876d91b040473b72d61b0404a2ba9d41b040730876d31b040560965d31b0404beb32c91b04076032b871a040728731876a91b04072f874a91b0406a5864a91b04072b873a91b040729872a91b04067f862a91b0404f6752a91b0404f3652a91b0406f8721876a41b0406ff874a31b0406fd874a21b0406fb87a941a0406eb873961b0406e9872961b0404e6752961b0406ea6e5876941b0406e3873941b04066b862941b0404be752941b0404bb652941b0406e06bb876931b0406b9874931b040661864931b0406b5872931b04063d862931b0404b0752931b0404ad (cond (Nat.blt j 8) 0x4062bb5c843a040629b5c643a040063e01921876a93b040063fe1d2a4ec1001875864a93b0406a2754a93b04067f654a93b040063de1d298ec1019f1d5298ec10018f387a963a040063c61ea50e8100186786a943a0406a775a943a0406a465a943a040063a61e990e810018b9874963b04066c754963b040062e818b5876943b040062ce1d250ec100183b864943b040062be1e590e81019d5d6590e81001837976da2b040062ba1db68ac10018b5a87d92b0405e9b76d92b0405e7b74d92b040062bea1f58ac1017d2ea750ac10018aba87d42b040062821db4cac1019de5974cac1016eedf690a81017aee7650a81018a1d5324ac101696d4f24ac1018ddd4f24ac1018d194f24ac1017c6d0f24ac1001877a87c62b0405fc754c62b040579b53c62b04062b753c62b040575b5ca92a0405e5b4ca92a0405f4b3ca92a0405e1b4ca82a0405f0b3ca82a0405bdb4c982a040569b5ca72a0405b9b4ca72a0405e8b3ca72a040563b5c972a0405b3b4c972a0405e2b3c972a04053db5c872a0405adb4c872a0405bcb3c872a040537b5ca62a0405b8b3ca62a040533b5c962a0405a3b4c962a0405b2b3c962a04052db5c862a04057db4c862a0405acb3c862a040527b5c762a040577b4c762a0405a6b3c762a040533b7ca42a0404ffb5ca42a0404fdb5c942a04057eb3c942a04052b 0x177eb8edc4a04077cb8eda4a04077ab8ed94a040778b8ec94a040775b9ed64a040774b8ed64a040068b6a1f712c101d86ddb692c10019a7976da4b040067fa1db692c1001a25a87d94b040067ea1db652c101da2ea7592c10019ffa87d64b040733b7da64a040731b7d964a040067c21db292c10019f7a87c94b040068f2ea7192c10019f3a87c64b040729b7ca94a0406f5b5ca94a04077475ca94a0406f1b5ca84a0406efb5ca74a0406edb5c974a0406ebb5c874a0406fbb7ca64a0406e7b5ca64a0406f7b7c964a0406e3b5c964a0406f3b7c864a0406bfb5c864a0406bdb5c764a0400678aa6e1d2810019aa066ce1daa52c10019b985a984a040066be1ea5928101cd1d6a5928101bbaea7b4ec101bbae3b58e81001925976da3b040065f21db68ec100197a876d93b04006686a1f58ec101b9aea750ec100197da87d43b040734965d43b0406afb7da43a0406adb7d943a04067bb54ca3b040679b54c93b040065c6a1f18ec101bd9d5318ec10019b4ba9c43b040065aea1f10ec101c8a59710ec101ae6db2a4e81019aed72a4e8101aeed32a4e810199ed729ce8101aded329ce8101abedb25ce8101986d725ce8101ac6d325ce8101abed321ce81018eed7298e8101aaed3298e81018ded7258e8101a9ed3258e81018ced7218e81018c6d71d8e81018bed7290e81018b6d7250e81)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x41930063ed09d8c681432761b05cdc2e10ca01a84d63b0405e862266e6fa066ec19204ac4aa73472600dc63304037190c1a85c63b06a17192c1064d418f647e3e6067c40061c3aebf66c1001b73061baebb7268100186eebfdc8a040061b3aff6a28100186aebfca8a040061a3aff66281001b297f3edfa98a04006c9c1864ebfa98a04006c972baa6281001b6306beea3b71e8101fafb67f5ac101fa7b67e9ac101f9fb6be5ac101f97b63e5ac1001ae8d87f96b04006b981aefa87f96b040060bae3fb1a8100182cb8fea6a040060b2ea7b5ac1001a61ca7ed6b0400698f25fb5ac1001a61a97ed6b04006ae321fb5ac1001ab606afea1fb5ac1001b2506086e7b71a81001b23a9edc6a04006c85ffae3b71a81001affb7edc6a0407fab8eda6a0407f8b8eca6a0407f6b8ed96a0407f4b8ea96a040068aea5f71ac1001aa206aaea1f71ac1001a23ca7da6b0400689725f69ac1001a7cc87da6b040067f729f65ac10019ffa97d96b040069db21f65ac1001a74069f6a1f65ac101ec6df6a5a81001a7087da96a040069b81a77a87c96b0407adb7ca96a040069aa1f2a5a8101d8fb7ea168101d87b7e59681001a70c8d875a0407abba9fd4b04073bedafa4b040739ed9fa4b040737edaf94b040735ed6f94b040733edaf64b040731ed9f64b0407a0ba9ed4b040068ca1dbb52c1001aa1 0x1854963b05bec1d9042010ba9658076a58c641da9641905098c4281478026150c641da94319042d50ca011f80018b7601b3b00feda50418e00864328041de1bb692816721a800da4330432a5d60100ed43505fa568c190c4201560062b81a63a92d31b04dbc05720b54308076a50ca411ec005573275da93219040069e01d8c82010b5320807698c86412a001fa45c4036988c1f94321904e8616a50e81068d772a506414e3001abe063a003faa1010372a4c641ca9ed3b055a8187a00aa4ab41d8c42010b864280418770bbc64ed3b04000da9130698b646c147f373068a0085a962a0616a58e81067a403658cc1575060dc006d6ba06885ed0037188c1a85c62b043b6a1601063fcc94494037258c166a762060901a3b065fc5650d970eda54807718c86415e6732a5d973a0489ce065e8012062c73e068ac19711c1979dc7321905ea54c73b05da05d819387818019690543208058327610a0772584241018999808988807c00318c9c177100c4323059076432804196666b16f0365cc8641732961b043b65d6017230214e58ac1a53c62b052d86066a419ff56ca3c982a04182f240069f81b6e066ee15258ac137fa54c62b054c03b66160100ba54604197b0ba42080558e93260a81060a260b586c10019f1064de10a586c1a5c984a04072d637327641a049f0193b0189dbfc1b20) (cond (Nat.blt j 12) 0x4196a0372a4824100a942404025080c1018e7b2a486414b206bdf72a502410d88e58b506c106aec3c800e3ca9ed4b058b0193e0299364ec12cab8006aa81a6a67d5bba72d91b041af742c0018e1069c8a24b06bd0c57f0b9060e4e001af306acd7999e2590c42410214aa46c185a642a04c06bad90a4c6c14350618f29b64ec10018b9069aa590c864185a643a04036990c10ae00ed6450729b652c17ea060b329b50ec1632941b061698ca81002dd8ca010b7643804182e2a6326410a076a504241013a41c002a50d41266001ab60063211052e830b76318041e8cc404b876b532a041e0bac006480197906dc8193c741ac192a064981bed0ba975804185fbdd8c5ac1ab00618f6a58864130d069fc206bb41ae30e63e2069c53632063d80063f419231690680649daedfb440f7067b48a97ed4b05ff9ed83cea5f50ec1068a8006db1ae1bc9fa819360bc726146067fc70ca2c423a0710632e63802d0c901068901ab25750018287a40f14e206aec006da5ad42e5c8ea5f592c100b9744042e50ca0173806a941838a97d62b0402e5c901069cdf88192ea94d63b06a5f58ec123000b97340419fe602e4c82010ab854973b0418e5067e2a4b586c15683ae06a9405b1100061b00150c9814a12fd060001aab0b54208076a50864122600193e4a700cba910418b2067bca054310804010c4081 0x41afbca7d63b041c6700da633043801b6306e8c1afd07906c84da05ad9c818eea7d643a040190c8c1133330a74d62b069d358ec106bbd9c84368dca96090772a58641657f1c88006cf1bac2a990e442c15e8dca91090400063217059a549c1b74001c22070f803b58d41063bc186b06eb0193b46506dc0192313c299b41aea06a082b9facaac6844f400819bc16572e3ec06cd458829c2a0066b06ba16cf2a74c6c10a306dcc1b330fe85280598d985bc5eacfa419b385ed74a0772a4c24113d742d61b059064c2c106af9bc57fc006de41b6f854a62b0528c1b206f3723a72d31b0419b2017ac1ceb06ca01b38829631a0418e20cb729610a0419a90216a5ca81741b6606c981b6c6eb631431960b041ab963885a974a065d358ec1001c6900b8534041afd06afdba9af9aa019a20b83208065cb586c183a972a040070e002a5d101dca942905ea8ac94d0fc018a6065881b35063a0036588c11772a59241009764106165906816a206bec012c83a962a041ab306d9d8a80070bc4ae1650ca8167710c8641065dccf4ca50428185a932a040069d81aeb06ab5bb05560063804d96421904bde16a59281071b41a6c53c06d9c5c48240069cc1ae86e9062f41aaa006532105ad01b3706cc612a5ca81009721304d854a92b041a6753706d880210c901d9632190612a58e81003c43c90a4c4281)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x401d8c081732c61b0498b7258c241fec610904196b1a922637922506cec98c07f4069f81af006c841cbe7f622f1f9002ec2cc1d01c2a001b7e6646e206dc401d4844166b075f41bea66f7f1071fc1a69783b29d6013401d0c9c106385ca74a04ea01a7a17c1ab427610a048ec1c2652953153d2f1101a39a72d61b041b03b69d20115edc0069d8bb8ab32a7b5ac10fec858060aa58681ecafd9b07f6584241018d9ad01b636627b806da42a5cca0159563b0097431045fc182000743130772a50e4137a0eda758045c4ebc76b906ce91ed18c183bdca96390402a4c5c11e50bc852a31b04206e9c034dd7698c4241da7421905ad41b3443b62d075767077018e092b27f4066e90ea152a4ec16b3258c6a42c1001ce7071e81be06af06e80c341baa395f5ce5ed41c63068b40372a44106be81907a91b90ca442c1065633627761641a90b0769904241066cc3b6996010001d0c8c143a16b06ca4da1d0aa46c1001cbe071c41b77071f1206eddaa001d8c44173573b00b85220402e5498106dfb72a4864157072c074a500749c1d2c0085427041bb8070f5df43b614a01071d0f854a63b05de41b419f11cdd45e19fc18fb3c485d964a042f42f910b5431804cf401a600d961304691d0a586c1381afb06743c67e01dcc2bdac58ca502c10f485d963a041b0006bb81c6c00d76330401d8c881 (cond (Nat.blt j 15) 0x106bd49947d41c2006f81fcdf9d9fdcc41aad071b83846f5bb52956bc03721c41181be506f8f25f58ec15a712c972a61b049e062ea87da63a07e98c8641009c9cca986c14a400da61304cd40073f81be1071ec1ab600eda64048fc3813942cc1e41bf606ed9fa5ef5c9c1aa3071901b19f55e533370bf070b08ec1bb81e04f526e56d85a973a04182a001aab063c418a533b201c3a241c7808ee41bb006dec6c8a8c42394f31418291b000186a062d019aa1780764318049f819bf06ee10e400628818ae2a0075f41bad2a11ef1af3ea2a2001b6d3370628401d50c4154a973a0418ab26606ea81bb41ac431001beb06eaded1bf81a7a070ec35680018630679419e96696ff064841c7207198ec599d5a41d7806ea01b73a82d61b041a78060437610a042e1082011f2a84d62b04f840073c818e6279070b419e022e0c1aa02a0985c62b041ab9001cec073c018e4070ac19be22c532076d002e5c98106fe89d88b08b41b3c33100dc961043d8182406ab81b20060f01a30060988448a5fd019b606581981dd9bd94d003725c41c64d92b041de80719c2d4c42013b163b0054312041b6606da1d0e586c1a5c974a0407ff0739c9b818bb0708819b522322406c8cca5fe41835061bc1cb50739403721d4106cbc1ab02a406aa14b94a83faa160100c9852041c3d070c403fb298122c06ef01b7e 0x41d28067d41d0c42010b3073ec1d253ec281d342eb63c141a740096213041cb8060a590e486c10739419702766e42e8066b92c0acc1d90c201060ac000da923054201cf02e5067d418e14ad6f9f9642190590aa46c136987da64a0403bf076b41cf2073f01cfe00eda950492f22e006081b832a14ca41853a92b041b2c12ffda921904f8cf949f01de306dd7b3f6a2810fec758071fb65a81638069b8187c1fd066a12881ce72610046819bd2870ed9658043b6a5e01065e41a6142b19bac1ce206e001dae07688025d91c10768c02a5d141066c8eb802a508c12e506ca41975068f509e1d364ac16e6072f41a40061fc1d7f00da963041b26073e018a8074d81b202b100da966041d3706ce4365902010d96438061f65928112185c964a040190804106fa03b614e0106cb4dfc4073901cba2bd5f1962a10b061cb686c106b9402ec9853219041aeb26b432610b040075c4025d900164025904c100a964506a5904241a97421905ac819e60b74108041bf0072e098e1d3686c1a943219041ab987d943a06592842c106fd8c9d90281001bab06fb81cff06c841d650600054325048887d81cb3a963109040258c4c1a9732190419eb06fc2d5364ec1874d93b047dc1be4427630a0509cc4281963a10b061cf686c106aac0071c57e802d50981a964219050a00073c41af3063b41d2b2b3475)) (cond (Nat.blt j 17) 0x106b9028028404c8bd0c59d41cf8063941cba1aa1e36fb7ab0770c589a841be5103c8506406b8c006ff5222e430674073dc18e4072e4b841ae406de9be9ea81d80329d48116067f06f8e1f2992810efcaed96a041801abf001e2c072f01824072d5da01d41cf306bd818ac3818e0079fc1e6d36607d00da967048a7699082414fe14bb4a806e06e4f90025d80c10097613041a7e1f24ac0eda838040064981db4dca9749076a5c8641069a0a8c1ba47f6067e3f5908641074f19b4f865f2992810fec98807b2bf5ac1001ce6062cc1c36072a01e7a075bc1b7506df4193742b374069cdcec01d08401dc6421904037259413f206e80dd01a2027200fec1929ca7d64b04036589c173500d6425040062fc1d3c06acdcc41c61174310841deb85d974a0418aa074bc1d39075a0bfd0899c01b6c58fd81aa863a6a15364ac162d6bf074b04983070ec8731069b539418b5063e48a04dc1b65a72d41b040062ec1aaf72d0054302041c3c06299d0e442c1743a92b041b3885da74a0489804c18a2065061b990a442c117f06cd53224504bcdec0074b419ee074941d2f074c46067e019401d90c01701b69070c41d3d2f46652e58a906c1681a38009642305195c94006e981941d2b074b46063d2a590ca41067cc1b796214e50ac15819b2060a91983b6142011e17650e81060c0006ffc180fa41ea7 (cond (Nat.blt j 18) 0x5295bc5fec1d7c00b7426054a14983950b800e806adc19a3077bc197f078b41bf7065b580778802d4c8817ee7ec5e006098037244c1732a91b041aec06f9002dcc80100b73220569818a442a910a04187f6770043202052d8da80073a89381efea5886410f71333f806ef002dd4841070cc3dc1d7001ec0b07ad450709060e50c1d3b3b02eb0f5962da1b041bf106ee40078e0eb0b9c196a077d003b661816a9077f41be933407ac832a5960106fc01bf2070801cbc7ac0064213041923141bed2e606c06de41ab300da97504ea80261c8412f0062f418f50626bd075881cec073a0bd86d41bb942f4290ec8538045fc000642030401908541064dc03729cc16ac00a721504c23b698824106a8003b6994100a962104029d844112606ae4dfc18336ad0e30738b25f592c1074072edd0a986c1025f69928143b073e1aa401d080411a5ca842c106e8c0da642190590a842c143606e81a925cb686c1001e38079e41ce1774073fc1b22062e1a064e01de606ec018ec07a9c0372a4c1064acc2ad00a9752041926c9d975a04032594010709184e223e074ac1ae66825280648078cfb85d8d0609818bc075b41ba0678169001cfa06bf418b3541cbc067107941d6c7a5060940073e418fa06bb81c69072ec1ead061e1ce1cd01b2a061a0b84aa41d6b2316b8230438091893a19a81bf207607e07f 0x5ae81bac007076d81881b75071bc49c4b82077f018b506cac18353eb06bec007b8861267a20779c506bf803b659410ba08fa5abc1f6d076e86e86d4007df01e30066b9c066b01e4197472472a961a04007de9391388f99cb9a06bd81972060e00078bc1f79072ec1c6b070ec8985320904580fe03dc1941df5069c0ba4f944d81bfc65b89b91b99b071c01cac141cfa071a16b3236a52814b97f776f72b06d842910b041b7607089d82d0b646c14418c0078a81c660c3ccb941bf854fd01a6c13c070d81f744d0e83c510759801d08441001ca0101e28075f4197e06dc819340c025880c12c1bf5071a526bb001c7e075ec197c06dc01968070c81ce300dba91041e250668c03725cc10da962805eccc9c6077d81dee077a9fadbedcac1cfbfa97219045ccee50c81aea066e90f04c20e590a81fa642090617699281001eac07da018ac061f81b240a506fe81aee7e806ba0196642e16b074ac4b08a40075c8197306d9c1929070a4206e9c1ba3061f4d84c841aed12c42d06fc41c697ed001a3e075c4197206d981de3730c7da96a05442b0719c4a42cc012c3e40e31c1de1068f250a842c1fa94209041c324aa06fb10a1bd84a01c64001df5066941e3306ff41d6a075b01971066a41a3506af43b95d41d7c06cdc037248c1194ea58a817bf853c92b05a981a360e8070b90ad4c281))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1066cdce908281068d96d01dfb077e43b69ce0100d642305bf81ee60964208045c80067f8406df8025d04c106a941a81e70076d821a638c1b5071f54065b41a313e37c0074d41f2c076d41e6f067f00365d1010097541041aa20095433041d7306bd4025d08c10768d5b0036a51c1061079e41a3100dc96704199d5fa470067c91e4036990415a942d47a3f8367071ef2a7592c1f64321904f981839001cf4076ac1e6506dc81aee060981e27062d9f078c41bea069e9b8819f2701e7400db9610549c5e90a80365910152c1a8071d87068910a0842337600ba96604d981835062d42e98ca01368301e2536452c77a770fdca94904a253ac1cb30b86328051db21b50ec1017a9ab11941d7f001861076881e3c06b95ff41dfe581e2806f841a716b9070a41b6942100eda84041efe1e33eb3fb072d9cca506c1067f4cf81d7c072b4d861cf506c1b7eda6a0698b506c10cbb4500d4325057dc0077f41dbd063b819a2631940b0402ec32c33806bb81df732f762001eef6af066fc035d0401070f80365c481719410a042a504201065e41db856d076d818b506ddd7bc3067d4b0097643050d004ef1623f13ec2e53302e43b60019b800da973042c81e3907e8c206de41905062ec1dae0b00e907880197b065cc19f55b7070ddcac19eb0f4229001dbd076ec192c009421305b94cec03b65141 (cond (Nat.blt j 21) 0x1a8d974a041ef20649c4b41e2d4b5068ecb98b84007cc424f45f267006e801e32180075a41f2e07fc76a14ca415260f306df87001ab912307cec4e01f22060cc1f2c07cb81eb0078801ab1069f41ca53ec0648c1c7b078cc8b4ec4fb4fa0182107c832a588641063a9d0e58ac11b0078b4007590657f6590a415eb4ed0ee0768c207ab09947bc007c9c8bc7f48a01e7f071d81a2e001d3700feda3040074d403fb64c1001da912d001dab46f001da700db94304007698036e11c1001f7300ba84604007dd002e9d181001f7b435001fb2009864704007ec8898007ec4025d9141001faf0e6001f6a00ba54204007dc402e55181001fbc00b854404007ee802e15081001daf00b7541040076b41ec0076b0021d5041001da900b65410400769c02595141001da50096541040075b4036d8cc1001f7500a763704007ddc025d8cc1001fa700b8532040076bc021d4c41001dac00a6535040076ac9800076a401950c41001f6c009762304007c9802e94981001f2d2e0001dba00a7521040076dc02d94841001db60075421040076cc01950841001db22c0076c0cfc007ce4029d84c1001f3b134001de626a001de40065211040076a81a2707107aa4298d441d01b2306e9d007998b076c81c81bff06fa4036908c117a2401d4c841060ec19297fd3ab3f8079b81df806e77f0a9420805ca508281 0x1001f696340628019aa0d7801ae6079d818f272407d8c9d4006ce41be3723069079d4007d9d8c899c187e079d019a806b90007d981f7007dfc1dbb56906f849b41cbf1aa060cc6b01de1076e46958c46e0187d5af077ac9981e736eb4f523d06b8c1d75872d91b04007dc1507db01c2d0a3bc1f7d0e00739c18eb06efc1bbb076e4de094bd101af5261079c49916b41be10da9758041a70072f1fe91d41c206fa07cffea508641012063a01bb8076d860b94308053bdaefea50ca41943a21b0569c1cb50778dfc40381f7606bd05cc1d01e686e02030738018e406bb81bb44ec076ca6150ca41001f7406bc85c4c85c974a041dad11af41e65061ac193b079a53a41ab7290901cb31604af0d4f552a58a81076b81aec001b81f7106bbc5b8186906ecd88c186f065e41c371051702a05a1075941dbd2a1001b81e620076432041f6f06bb45b1ae41b070619c282326853906eb41bb11610da97480436a592010a2ec2d504201141cac177179076997f8186aa854329053841aaf06b8c5a81cb557b437620a041db627927a074f8007ad81e6106af41931072c403f9854921b041aa707ad0007d981ae416307cb4183e07cdc1d7212e00da94305b8c192f38036590012870ca97480440eda848053e2a325d28123a3b707594da01eae3f206a84007d801abe13d6aa07cc41f33070d81baa5f4)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x12fefa9641907ea5042410b641080405c1fe306d847801dff4d0281eb76f167b87da94a041a6a2fa2fe2fc2ff874d91b041ef4076ddcca442c1001dfb4cf2f120907dd01d6d394ec1fbf06cf46f0c181eb307334bc83064067ec1ca9fa9610904ba57b81e2a001df944d2ef075acc5392fd90c82410043213041fbb06ce46e089743219041eae074c838c02dd090107d880150c84100b5424041f6c4f32baa97f64b04bc9798a841e223bf2bc852961b041c7f001d620b107a99bfa16590e8100b543404b8c00a106cbc1fb107c981ee8122068c41d3b074dc1d331a3125076b436a59601541df206af81c7a06beaa58c8641071fc6cc193b5667b15bf07a8c2d0c82012bc076066267001fad06cac6a81fa007df81f74062941a0194507c881e7406c8c1aef073dd0f818e1073b46e01861077bf1db652c1085f86c41aba064f15e9107dc53a0b95bd8007df0197507eac1b291a807dc818a307c801aed43c073ac6d8183f077b41e7007df818c1be9071c41c50f419b307dc018a927e27f2fa5e75eb1ad0fd853804006407e9c1f7006c947c0187b0f106fe4037294c106cd81fa800dc9430418e307dd01f7807de828f907948b07ce8196f062ed39c906306c841be5071b5c941921063f4a8019b1065c40329940107bdc032a1481062cc1e23076fc03721841118d834fa007430205bbc1cbf 0x4283306ec48c1df4184025d0dc11b9073f01de607080025cc8c107ce81f41f64061ec1faa069a41abd06dbd298074196a7fc14607fd41e82d9dc800e3079ad8fc03ea594100fda6704407f89a0659dfe7ea4c8641854932b041ff00750b176d018e82f81e661a02635f807fbc2065901d02c1db00079958e42f45fc9897dc1fee0fb53817307c94a13d00b632505ff1fc86342b81ab40d942080440ac06ffcffa97319041ab007cb4dbbf58c42410019e2069d819e63cd56b001e3f0b717923c5f10da94280440096422055b14f558ca06aad5a01bf9302981a73018c01e3c12d76a528156a56100a963504706aa0806fd890a3069c00078e58b45cc8d97ac1fe206e87ea50c6414f90a206aa0307c96d761d2811a25660b953d06fcc45f60028fb06193ea5d0e41fa96319041f42d8c4201069a7ea4c4241001e3106906532707fd4fc01bc1b731f2062701ee92dcdccc4b81ffc1eb857100b5324041fa90ed7659281061072f587c1a2f3fc07862378032e06180010c854100da946052fc4078f18807075068d0c004310304df42069d53a5bd539c0073d094e76a401beda94ca81a7507c80c94cb0c9d0428132a3270778007d10789db2fd501d790f90f469556707e80d0c25fb078ddbe41a732ff00286e06ea05069c80752e01b836a5ce01068b06078d17e0267e4e1073b9d985100) (cond (Nat.blt j 25) 0x41ee8060a007330ec07b9c1a376ab070001a66062803b0a8000a1e41bf72760a0b8196d0a0c028320a6fd400da97604afc1ea407ad04b1007ca8388015080c1009542104015084c10a78c1cef12a0e912e005321104014c84c10b9076cc0150c58107f27d064881eb4241fbf06f9851aab5d963a061658ca81062f01d3a23e6a8fd63219043d078cef40076e0197e070f0382d7658a81068e658a8c6c1c76da3b041d77002f8286a0e40fe465079d01ea606fa099c181c5ac073d81eb60bc7f8068d800a1a42820072ec037254c11782e307b981ea40a08616590a811670a6bc1fe407ff00372a581461079c81be426316d7b07a87ba7e05fd072a01d30070d08d1a801ff76345a8859631a041dab0a0a81d77c64d62b051cc87b400dca63041d2b18197d0bdc94d63b05cd13a4206f23432b06dc01fb7005ec186f0e31ed00286006ef88f42e82d04b10ec1e7c0b037206c484c95bca0828f007bc91a5ed02b17dc1d2a01f079ec2bcdc4283f43a155e56a828247a106d942a61b059e01d26fa6421906d7699281006c41da507a9c3bc1e7757d070a42b4d991981a401d8c80107d8d18c1f6d181d687e806b901a2637c57637a3a20ed873d91b05d0a442c1078b8007a8c2837432079cc1971854942b041f320d6855e01c2436146107cfd0fc6f614a4c6c10f30758df8c1abf375000250c9c1 0x4297f07c8c2073e4183f06dcc39800f716506cc81fed6a4fa9643905dd4b944c0af5d060e41e2d62a5fb721112dd536a4e8177e0ed54280400b10e70096321058896cc1def001ee67e877267e06d8909ea590c641964a31b0401d9088106d8c1de307f821d368ec1003341ee106bcc3650420106be02a2013906cc81fe10753ea0eb06cf1b91f881f2000b07bbc1c312377a5072e41d2d076c46f8025d0cc118706cf8282b20a9028a307fa450096416043fc8f7d90c42410074322041bed07f881ae7001c2c2321b9074a0025508c1141ee9076ae14a506c10a0940150808127d07f881aef13006bc43f01cb1063e41b3507adc1c633e10e206ccdaec1ef74b47b54bd0769e58e906c10028a90644a407ad41ee50a188283e446986ec1c6166015dcc1caf0748c1da7063dc8bd4c01a3b36f0a0f019b908287a12b27b07ff81bf500283d066b16fa43219042d018af0629c037290c157b076895f8dadd8800a29528087e71ac34283a07ac41ee10ff0f90b1066fd30766b76b507ba41ef17b373d66914286a942a31b04fc41db0067a02dd90a01c64da3b05bf001a8077005432407724c8641060f40181c360a1f81bfc27b0a0cc19720a0d429e447907aa81eba1ac1a107cc03a07b082429ec073e02e5042011320f11362c1dbd0aa2a8061a4d064b41ebf1030b7964a32b05ab01d26))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x41b7c06de98d859428b7626283073a847b06b306ba1ac9ed81e32064b018aa0a6c01f2067500ed93505ea43c41ab5067ac2868374070ec1c6b4eb56a07bec00a3e81c782f7063c8d27216e064e01966063f0282d6b16bf00c27116d0063215041ce6c963219040258c541009632305ea5ebd9b9aac1ef9064ad3b5e8d39428625b9070a41eeb00961030400c1f3f189ac59c28f1071bc1db9072f4ce81923063941abf326632a91b042825064c1190472e008f442691650a3cc1c7500dc87305ed029320a6e4a9c1f6e071a81d2e076d81cba068f81a6006bc019200a28c1fe406db81abc06be9bb028ab5fa067f018ea16d064b9cbbe58c86410028ee071b0bac1efa0662642637061a20af07fec26fe327069f05cc1dbe2ed06db019e40a2a406c1ef9065142b87e41ff61a507f941ffa1a116113d0a3b42a01c6b07633407ce43b615201081ab813e064e13f85c41db62ba2605f743a0018c9841e35641ef70c2b0283806fd41ff817f0a3ac88c1e21061dc1cb906dec1ead6a20a29a58a8c2c1067c00541f255c4f44e4fec1848fc1ef50a3a4025905c10096211041e272f2188d44c019770064324041f2800964350426f507cc5df44dc1a81ab1075bc1871008c88e81e2e0fbfa96429045a0ba41e3f067d4287e0100f31361b4681eee0a29c1fef0ee5f1241f2e0a391bcb217692c1 (cond (Nat.blt j 28) 0x16ea73a4e96ed001a50f41e202aa072d0bf950a3ecbfc1e763ec324072c01ce409bb019b84b00a9c028bd00506843c3230778c036a59412ac1a86b1077f8aa01bb40a1ac1d22072c8bf130a3e4bf41e74426141cae0a1847c018b453e4f04ad5aa6b572a0a0f5bed0ca586c1065f428661a667e1c1b6b061d4640807cb420a3b028ac560071c400a798917e2828e7069a81a722cc060b01f7672f73a3800644382ff076fd17a72a91a56ea077eca941bb1073fc1caf2f94028f62fa079c508c02a589c1072a8283d1ec0a4c0cb41ebc064a1bdc2863063c01b68063801f342e71ef6e64a70a8953b19edbb9c982839061c83b610a01065e7f72a5a412220b7432804a329610a041f26b43d61b041bb70a39028e085a432a041a6aca4d63b041a61a42d61b06dfb69281060841f6b00b843205cbb21358ec1001db2ca9d63b0418b36b906a956b53cd4980549e85d803b6a4410a4841c7f2fe26d0c1c7b4287770758c1deb073bcbbc28b206ab49d48e41e6762c07fd41ba106dfc1aedc63d62b05bf18e828bb62a063e1b9c28330638018b007c911dc03c1f6b26b489dc5cc4273077dc1df506dd41b6706bfc1af1077a41f23078fc1e2d077941ef57ad3f1065fc18ad1be6b5069cd6c429f606bad3bc286c1b76fc5b4632910b041c2e171da732190418ef00c07da0f274170071e8b9028fc 0x42a0bb48c418f31e96640b1009643305afdcc818bc07756a5af07da96d001d0c8016380a2981a6156d0a4a18f400a52ea0710a1fcc32907ef975ff4ea073c0ce8293733b07ac91901ae00a4941eb822e2422d6a41af857c5625a500290ba48b4b8828a86f2101c0287e597f8887d632a041af487d642a041ea10c00a12e622a063b0788183c075f1bb9cc8006c0a1e925fa0a4c98e4ecc0190c981079e9bc80190c44162d56357700f06907d2e2226063a01ce83326bb06099a883a198990a4c2c1063dc1f2d002aa20a3bc1ecb8019c2875a85d94b04d079e60a98c6812222b70a1f5b9cb0a9632804bf003b6a0015f100eda66052ec1ce132b0a4a0cb01ea343506ac428f6063846dc25333bc629727075c58d01ae362f079c5ba589419796ae002a7c0a3a428ed5a6079d0184286f1d7bc1cfa7f0073801d4ca96e029272ba1fe06381695b986065c801d90d016e75abfea6439058b1d0a4c6c182a641a058a428675aa0a2dc1ba8071e8006f9db9828f207cf41a2b5ac001cba06f3246c2921325079f028692b41f8072d918c1e26074a8ca8fc8ac03073a8706bf01afe0a9d9ab4ed428e352c4b60eda82805bc42a720a7bd6b19f41e6d56e001b4ac86b91841e242ae06ee8293a1b4a96d94b0403259001326072d8c8170a3f4c841e78a96d92b0577ad072c428640739c1fe107dbc1f3b)) (cond (Nat.blt j 30) 0x176136f0219364ec106ffc1ee100a3a00618018fa074c0394de82c428bf06199da18a0182400eda86041ffd0a5d828ba063f41cd6cc186307afff72a46417b8064f99c81ff46a836a002b828bc0a5d03896995b000e13262220ad0a2ec1cc637c06189d918ed9f5be402990d41063f5dac9b0183b0a5c83b58ca0100d64350570bd0ae062b55ecca515eb7a806edcef895ab0a5801fc1aebb7ed64a042981fee7b2001d370bc0749cdc42a0296e37207ba51ec1af70a4f01eef09cfc1e7f068ad48c2ae30a4c0052006d0a70a2d4296d0bb3201fc00a8545058d01841d3f33e060d41ff359c901e3500a9636056c003658d8118e219d09283841b2d6f076347807d063b418f50a800a743704a07de979089cede10aa46c15a30a4b01dc1ae106ae690b646c107c061f01fe677f7aac84d93b0400650b32f823c063f87d01cfe3686f1060f01f266f867c67996432090400a4a41f428ab4f60b12f61f235bed6a01e2c06362b074d8182c0a58c766d00643270699358ec10b821b9dce91bd5b0be818ec07f06c9b72be5ac107dc56ec1cf29b646c13ad57a06e981c360a2b41b8292f07dd01a7406acb21f58ec10727a107307ef400ab2f0234063d8206d8828af6f96682d9a400aa2ef233063d48a4286b073d4cfc1d8293c36007ade99364ac16663ed3f3001d028a2698881d2d0608c293a (cond (Nat.blt j 31) 0x10a5b83dc29616a5068107fc1aec025040c1a64d31b05cc400ec0a3e82c8194eec18a17a367a009643704183e7028380a1c0187a0ff075a8ed029b13b507cb12f81b3a0a5fcd90aa0196a26007f898b01bbe10e1b30a3fc6d0d0c9f9fa16e9cddea9cb1b794c829a50a6841efa301af66b80a9a0186816a7765bcdc86439055003f41d683b20e90a6bcecc1f2a4bc06ce06c428fd062060f1a0a1b8297d862d91b0428f60ae3b7061f5dfd9d8d84a94196723d007643605789b81d8dac8297d06bc880a99018640eda64804e8723b69a815b63794ba0a0a82834770061e107ee53f72a42417a9432a90b05d921b290e81dcaf94b0400e00a3b82999b83d01d3f3a90a698ea81f214b306cbc297476f25aa800f3074f8ea02fc29a53a907c812c81b2e1a70a3cc28ed0a566d33827c064f9ad97816e800f23372335c18313c282b07ed41bb1070fc28f60be0a690eb4187327e5ff7519e0caa46c10a3ac28ddd19ac3c18cb646c10ec065943b698e0163611ab1aad23dc9c18be0a5941d22064b1ee402dcc90106be4186dfb58e810b67e207ff800ec074dce842e0297e3a207be52ac1b270a5b1d9ccc49d419376aca64d91b041ab807180296d002d828e407c3ce94186b76d6640ea074d4dfc297c3a007bdd2a41b250a5a8cbca97f64c824107b901b386a2fdca93905a81ef5aa01ff9 0x107eb44f1ea81f98b018a93e707ed42e190e010a1c1ea01834068c321b652c100d804f41da83f21290a7bcfcc1f6a4fc06de029bd3a227e07bc01fba063d90caa46c143c06784293c0eb7328041c2e062888c6da43a058819a000eb0a96438044e0df49e4b8419a37e97a500f964504ad828f85a000a643004407ba41fb3063bc183f0708c1c2517e066ec36990e01072881a2a22f77e0a6dc1caa5ff2342370b731080429340709c01333782bc065f8ac828f4064b0381f9147b60655fc0aa06fa8293777a6f06f3001dc187106f0a1acfb418ad1323772bb065f4a666244066b5594ac50dd8ca810a49dda4196606d74a632a040404bc76631aa764c681009310304dc8ad819780a7e89d2a72506812dcf01a81d773e10f80a6f8f881f394eb06d9c780292c0a4982f81c4f9c18ad7af6a6061ac1a4287d497cdbc5dd1bbd7d5ef5d903b4198196f6bb061d4ecde88eb0283ddc86319041820001f250fd141ff7737004a41d743be0f50a6ecefc1f364e806d906f429292829230bb06e3e4062a9eb1a8cb06290db8ac81974072c175f514f5f035dc5b80036505015f10a6a877b976006b8dce1addcaa4428107c883e8296b009431305afc1b71733181ff3004941d703ba0f10a6dceec1f324e406d806e4292506fe01bf236a2ae065c0998a91fb97816bdcf5cc82b3a0a6adad18c6442c1))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x45e4ef8ae8c881dfe07b735063e9ff0ff428b20819a80fd7b117263e7bf001dfd063e5fec2af90a9945e0ef725b652c1063f82868361077890b058c2a2942d07e914d81bb20a7dc297132006788c63c00da93305fa5ab42bc5a5cbc4941cb3076420804780296b072b0472d85a942a05cd1be0286122d0a7d81b6b06d8698b4c6c1062f0fe9fa828a4076061a000a7e029b80739c1d7b6ab005c4ed8be819bc2b20c1aa4141df672d063c8263d7f40e87bf070a02975005c0ed4ac43650ca010cce4a8c293072b2f8069f0296f3f10a8f0ad81a6607c881fec070f01c3e072f1ee09c7e5904241638061dda003fc4e4296716d3b22ae066f1b9c292e060d81f30070e9fc01f20004e0296416c3b1ca5d94b043f429653053760b30ac2b30a2d820b02d0981b418ec6e57ee003f05a8ebcaac1efd070dc27a2060cdc98292b066e40076c91f45a41efc0fb1350a7ec197e066998e07d0293f061c928019b8069a3e590c6415280e80738418360a7a81b790080f9167076c8ff04cc29f93fd07dd14981ba20a79ceb0aa002a58c8100a643104507be01dfc07f881dfe281a62069987c1df419a2643a91b05495dc5eed8a818a9072ec29e606cc41b7562a931a0719364ec107cf40077f018e2083cc4b4293b1613a62a206241f904c5aedfb1bf401603a52e9066aca85fc43b5c99eb4810184f629 (cond (Nat.blt j 34) 0x65cf58ac152a620060f58841b290a8b82be100f06890ce0297a301ae800864300429730a5d4c0ab8c1ae90a10c2a6606fd41f23dca742905aac183a663075e8182572f5a3001ae76730ab9c1e27281a210c2a74071b590a486c14fe72e56900a0ed94380403659041141e2d06b8d9bc1abf0a6c819fd4341a307e8c20608029b64f60a0940060d03b2a160107dcc193107df418e7073f765904241069b0ac5fe000ba94380418a0067e0287e52a064d019b807be9fed4b4187b0a8ec183052c071902a6b42f5f5dc964190418e1067ec01ab0803ef3330c32a50e0164013a1a83ed331067cc2a752ef08ed8c9ddb82969064c419af7428790069cb0a9c81e3e1020f57001a6078f41aa30a9c41def4ba0a08c1f391720a6802a383eb32f067c4b9cecd9ac1aa50a5f06f59d4186e566066ec18b5062bdebc19331b754da73a0484a566b0a6956e81c78006908078ec1aa10a0841f370a9bc4d81def4391700a8d90e81fb156306efc297c0a9c4fa4bace8432a59201067c802a590811385c29780a3fc9061a9a7ab108d829a2071d56dd9a3e58c42410da63280418a9004c45ac2977185fc1f323e42e017e17b062a0192e54da63a046bc012f1690a5d429770a8bc2a6a077a119c5067b1bdd10ad94297306080d8818fe0ba4328041f33078dd0ea5868167754a963a059cc19b1005942973 0x5f0a4cbb27f52c1b7ec96a040067f4807da42aac07fac2bec065c490adfd90aee8557d0ea1750ac144a9028600a3b9dac19be060b80065bc1ead0aa882a62075c41e25dc64109040a97c64b041a227ea016b81c7953c001ea807d998fc1cae0aad4006c456e829a8061e41fb907a9c4067d4207d958f81cad0aad000a69c1fb80c1f600aa8c1ea60a78090a398cf819818646a87a3feca94904e0a0ddaa17dc1b67064c41d6906eec2a76002bb30098433042bb80a6cc1a3b062f02e10c20122d0788818ba0a3f82ea5d2010aaba14e5cac1ca97219040065d01960079f819f807ce019be0a9ed5b01ca40aaac40638019ae0648861c18b37fddc964390429ec0a2dd8d41a6d00d4315040072842aa8065c428f727173e73f069f41a7f0a7a9fec18b0ca96419040062ec18fd7402a5910101c5aa242a50c20164da82af0062e01e62281e2a07ff01c7a0a6a070a6988841df67280a5dc186807ea01ff6636062b82bec0aa8c2a790a8e41bb0181924666141e60078f8196c0a3a803fb2901dc9621905984187a078c03b26160100ca9206de19cc0581fa35a46346270150a943280430064325044dd1068a16850068b03063c81c3607ae02a6b066f01860060ad48549c04900ab9c1ae90a6f01a275a033b0a5f4f078dc45e0dca962905b9418f006bf82a39070d0ff01fee061c02a69)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1076bc2a666a80638139c18240a98818aa0609c1d6f293b0007c06c513302932110b9ebc2c34062c1eb41ce00ab841d704e007ac02b6a0a4d01b7c061c818320ba9638041fa30738c1cf3075cc2afe0ab881822070dc18251c29710ac881935fec8649041eee0a5e800b407906945024292f7aa072f42abe0aba12f52d818ad7e90ac4b300dca47041eac0ad9829300ad802bbe06de01982afb0a985a8d3882a3d075a875c18233787ab062edffd39c18a5062e81ec5061b8182e10296e0abfc1938064c81abf658864100eca840419ba0a5d800b00a4ad10dc7e306af5a55b002bc19fa07ae9eb0296ab7ed96a04006dc9eac1ce8063a1384182807cc81b62065b000b0b02bb70afd81941ee907ac419260a0956cd7ed20abd037aa0639c19200aaf02a7c06dd402e19101076a81e3e6c197a01ea7f10c8641c6432190403719141da9fc4b05fd819770649c296101a06a0afbde0b0802bf50a7c01a78063e433ae26b3b4060079f819a00a4804063fc0641a42bee741ebf0668440afd029ef069dc18f80b8431804eb09a4ecb7190c6417418fc079ec28fd001f620aaac1ebc582bac06600ca943041a2907dd419fb0aae32a508641482ae70a8b6a1750ec12c1cb977dd64321907f50c864107ebea1710ec1985c43b05fa8cfc19b7ca9fd4b05ec428f40a3d9dc42ea58a01063ec3fb2a201 0x1c96da4b0614e886c1963a21b041b6f6fd003dc2b3f542822064d82b61426742a2d1c2ce00843108042b340ae8550a5e429ab46d0c50ac802afc07b8c1be507eb42ae20a2aceec1e2b643a21b058d95b800f40a6a42a650aca0026108416335a50aafdbbc1e780b18c28e2003c828b30ace9007ff419310acf10842b300adf510a6d41a210a5d580a8a002610c410ae88296e0f30a69850b1842a3c0ab2b707ab0ffc207ea019f206ac81c605be0a4f15c19dc18a4064d800f00ace8ffc2b380a5cc1ee30adecf743a62b0614e98ac1625673003b42b352c1ff8064b029704c3bc2c65009742704497da62a065d298ac10a0a42b22324003a41bb00a5b02b2d1c2b3107fd019280c2aaf3be4600ac9c2b742029ac3c297e0e107e8066350a1f8b0ac8650b686c157a0a4cc1e6d342ab43ad025ce98ac1973da2b04029884c10a1e400e30adb803b661010a69419f10aca81ff3638202b2006ffc29650adcc293f0e43be372078b41ced073a41dff72600a9213058f002a588c10a8ac287507ebc1f7706ec61d368ac1c96da2b041a3f62a0aba02af6073fd5c5f8429290c964380590e842c10020a4f96a82b30002e82c98a12e41fc1bc2be55d6e563c293507acc87ef062cdec01ce30ab9074310a0ddec840689430ac882afc5fa07395eb42aa6063e41e73079fe5cb506c10a4b80075b41b7d) (cond (Nat.blt j 38) 0x10a4c001600a78d58c1aa7a643219042bea07e0a889b9c2aaa6ab0a1fa14a986c1432a61b05ef617690e81004edc0af981e829fe069a829be0a113d0a78829f007081391d53807da0dc1a6e4281abc2c296e0a2b99dc20ad9c9072d8013a077842be50790a7f429bd07cb41e3b402b2a7ba07ba41eb785da73a0617698e8100a630505cca906c1631a40b04029840410aaf81ee90a5fdbd400790af9029b00a7a02b630acfc18313b70a1981ba610533b004c829b5078134501f3f2364c2bbd0710a7d42be30a6bc29e7065b45644c403b691410a2901e300668428640ad842abbc96d43b05be4ce18ca906c1004b82bb906d0a7c41a3d232061f85065a4f0740a78d2dd4acd6b70a6c429b506fccc1c036a45010a5e1b88807a981a6c0a2802afd00a94110614a906c12fb004a83b658a0107c5b90a79019b202593686c15ba078981ca20accc01260aec419429e9068d5aed0ca842c16bb87da43a042aae0018f5063d8fb01b7a002ab70aac1ca01e27004321104287e6e50758801200aeadf0a78c1a2f0a68c1982bb10a5f448829a706f942ce90ada02b640acf819200a0c59d9e0a0ac193f2802a5904107cb0cd01a20071e01c6e159701b6c0a2d1c9259368ac1074fc1a7d0a1c614e906c1972a41b042ae807ad400fb0ae99a0a6f81a2a0a5f82b2507ba01cee06fa82ae707fa828b0 0x10aad484640615a206b9857290a7c819f20aba9bac28be00a96130418a0ca586c1460c8da43a042ba8074e400e10a8c0b0abc018790aadc446075c902b340a7f82c2c0a7e0196e859320a041bbd06fee4ca986c13828b8005e01c3d1c80aad02f82a2d7210b08c2dc2a3b06a9c2cba00a965305bb42aec061d429fa0b0a029f41790a7f81e41fa43ac081f850750060abac29f90bc1780a8ac28e90c2362002ec5dc29f80a3a002a504c106acc1901c390c40aac02a296fd0aba418720a7ec188d9001730aff82c82a360a7d81af407a06e06c0a6f800adf03100070d81c845c2b7b00632130401d8c901001bc29f10b40affc29eb0a7d42a23342afc433082b7e0ade8186c3f2415c41bef0c1ab50a2b4d81206fb4016d0b30a8881b8c0abed0c82bf80ac0a7c02bfe0a7a837ed061ad038f0a2b01beec9da64a04016b0b10a880a0abe50c02aa107b0085436042bf50a90a8b429ed2018f0061a01da50094324052e82b3946556732f07ba09b81e6c0abcc2af10d78a990c42410ad07bf429b37290028a60a5c25ce986c107bed0c6982c132d0da4328041aab0055665bc06aa828a2207005884e95a12e42bed0a10a89429e507cd42a02bf30a6fc29f7529078e4293f6eb0768c197e52b0a6d428a7076a41e330acb9b9c1bb10a2841f230a6b41890b11c59e56ee9d0c864162d0aab01ee6)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1761141e6a0af8c1cf043b065941c360a8a32bb59281003ec51bd4150a9a828fe10193b062cc19355260af942ba506cb0dec1eb807d93590c424137dda96109041f680acf41e620120a3ecd1360689419360abec01b1071d8c0601a9456c03dc2a360b188ad4b34196e064b4e08197907fa019ec068841eb0102b390aef41930435074b028e4136070c0725ad8040ad0a30d065b4b0f61b2071d41ea3065fc2064881921439077a419b0065b001af2869cf5ae077ab690c86410f40b0fc2a2b0a1e41ef92b220a2c1c7374192a2f21b00b00a8cc2a63079a41ef10aef82bba0739d0c81d29a92d41b041c2c0a88b29bb52c1c96ed4b041bfe0fec97804197eecafd4b04ec44baa5b50ec10021c3b53bc1c6c0b28819620f206ae819220a6a018f6065d818f3063d40183b02bee10aa830a2876a590a41063d41ab80040ea1a64ec0aef81de5064e01fbb076bc18ff002bed4b20af842beb0c3a46942a384fa1ab082b6f07dc018ff067a01daa0aefc2c01937003a06a820a8dd3a819e3467063f82bac07dc4283f07afc18fd0068439c68c2a360b0b02a240e00a9901ab0442ce30ace82abd2c1eea859430a05bd820afa02bbe6e0067841cbd6fb0e00a1bc293506c841c71077842baa0a36330b40a7ac2aeb7264ae005fc3942c2e3d1c82a300a8d02af4061f42abb0b0a82f82a6206ab82a22 (cond (Nat.blt j 41) 0x1da9fc6b041a730aab400adc41bea0b0a5ffda961904293306290196b0a9ac1e250a4fc1ba50b7610805be01aec06b801a700aaa805cccc59c18a206e8c2a690160096432054d07d081a70659c29e9066ec1961065a01df1182b6c08cc5dd9a007ad439b981e200b09dad8197a07cd82a700b1f158819a0101974064fc197f181eb40afdc1d24075f12b019b606ec82a62ca6ed3b05092a631a05bb90f1bbc006e841b7f4a93330afd01c7107ac430079c1dec065d82b6b0b08c7bdcd4a53e0a6d9794186d3200acc8197b554981ba006080197c066a42934da931090419f3060d401e51ed0a9a886e067d0a28828360a4b82bef06584c065941aa61f6a5d0e410ad8840b0802bf6141e27068a4196500ca9420419b70ae9c1c2c070e01f7a33e6e50adac1d30065b41aa63ec0fec94805ba0007ad81a33060b82b65065f41ba0065e819a3009064d019b0065a429291c19600a0c42a650b1c42bfc0afc81e2342d0658419b43e90ae901c3507dddb99b89b941d2d06a8c01bf202a640b1c03b6592016b95750ac9cca401d0c9010acb1cdc19610afd4197c065c4197407b802bed0afa4fb81d6e6a8642d31b05afc1ba10a8cdb8b253b4ec16e000376d068b402a5d1c10ac8000fe613081eaf0a6d429210668001b70fd1c6fd21af5d6d82a3c0a9b13fc2b6547c0c193207c881df206698a13b 0x10688819f9065ac1ea347e0b1f019f30afa81ab20a79f658c42417fe000261514122506a882c7906abf7258c641073c419f5065a02be6069c42bb8069c81aa9069cc023b7a9069a028fc0b1941b380a2c029a80aec0d315e41aa00b1dc01d084c106ab029f5ca96319042dea067c91842c37069b81a69224061d81af82341f4071c018bf0af8c29c1a6f00193c064958d850aacea17252c1ca85429042c72c97421904d0aaf8000ca9650488c18e70b0ec1866dca62190405fc0a68018e50aab0053f4ee06a8c18fd0a5f41a3d002b7a0730a7f93b0007722e06277c0635f10b1982bae0aec82da40709c184ccc2bb8781a7b07af580aaa4187606384de01cef3790743208053493c10d42c393ad077b8a77100631030420a2c429b50a9f41bb5372068e400740aa98dd418710b2f82aa824186806ba86d45ec2ea50a010abbf7250864111cb32a7f5ac12c1aabb7ec94a042ae200bd321f592c10ab801aa4001b42cb70aa842a7f00ca963077250c641843961b041a7506dc01b76c43d61b044060f41b791aafd6431907b27f5ac1001eac3710a9b8da400650b0b02bec07bfc1fb1063a001fb06447242c0ed9428042c2a0afa81efd07ebf650c424100184d72117742907bec2baf001bf056e06eb0287a36200b7644043078ac2e590a01426065c01ae0069ac1ab401bf7f190864106bc01ae4)) (cond (Nat.blt j 43) 0x1009f439802a50cc17330abfc2cef2c1b270b4bc2af900a431304646f07df81c260b29dcf028be077981e2c0a8e25e98ca814b000d63250402780b48c6dc2b3b0abee5d298ec14390a2e829fa7e3642a31b0400be275282d201b40b3f8036a148100ed854050b82caf0abd82ce600eda90041afd5650ac8c2bae0af9d5f42d429c19065330689450b1f90b01a2b4b500a93130420a7d01c72001ae2060b81830963da1b042aba001a305347f6002a3c0b388286072b070b01c3073206dc029ac0028080b59c2d210a19429b70a4ac28bf06d9c2b710ab9c1f630b30b1d82bfa5aa1c1ab10b2a041fe070841ae60afa82dbc0af841abe06b814068951d01aa1069f2a5f18ec1a84c63b042bf20af981aa006adc7002928072772ca974390401d908010af9400afa82b7107aa41abf069d802650ae0797b36175855e10b0a42be90adc01ab90a0c01ffc0d55a307cf01ff007ce81e6a0afcf2a5842410b1d81aa3066fc183406a881ae10a9c428ab06c8c2bee0a1ad7cc19e607bcc1da7071ac192b57a0098c2c270a0b82b6e0af9c299cf9ec44070f818aa095e4196f065b81ea60a7c028ba073a81f6a0a0a82abe0718028ae0649c2aba27b002b6d0af9829af0a2dc1f3907a942bf0065b41a6a00985ebd44d20750a4281a6e0a6b829220a2d829360b1ac2db106ad470ba9648041abd0c1c2b (cond (Nat.blt j 44) 0x42d691fd0ae842b614ef068ac1a42921060a801260b8d548c1a3100a973104029cc4c143b067980358c8c100a6311040258c181075e53b82f5b00adc4801b02b3a0b4a81981b620b5a82b340b5887d82b7a5e20b0b02bf35aa4e8061802b68396cd7844342cf376e0c036a4d010a8e4198184fbc1f7f0b0d82ce256c060881e274aa7770a3e41e670a9cc1eb14ec7800fe2b506a0ace17802d601f40ade02bf1060f8b0b3c42d2806406d802d685a80ad98cc8da97a042b7900ec984056bc2d280a299dc42def7aa0adb02c284e40acc03d83a121c19be069b065694750619960a73fe0c74328051ec29f1071ef1f6992810b0ec187a4ec4bb27e9ac10abec18234b1fb652815721e80b2ec1e60002bf9071c418402ad0b4e07b02b70072c02ce90acc02d20701b380b5802b2a5b80f00064321041ee5281c77071d41a3f3f7751b82c2c001a3c06bc13e01a640d5d0407bb829ac072b802aa0af9818330b6cdf5b50acb4506ba44068ec1aef4f70698c02a5894157200a9321041eeb0a6a41ca900a9c3c02db000a9755041ae50afed2ddb0aca42cf9541b310b4e42b230b4c47942b695b10b38920b0982c2453c4ec00d9745041838282920c97da4b04d0783ef071b480a89f25b68ec1c94da3b052a850a7865f698e81632a10b042aebc96da1b046e15881e300b2ac01214b8561078bc2caa 0x100854370402f613f0ab0b6848d42bb9060302c76281cf90b1858842b7913912b0b4c8206aa429c1aaf06ae02a418a9061ec700bd44f82a8b0b1d5f2450b4c42b780b5a02901ba00b6a02b720740b5a803728cc17e35ff072b41cbf0a80749c18a70770720ae940150c88106ca02a324fb0b2854a01bf485ca63a041cb3073065e02b3d07400bc44e82d2d0add02d640a006df02da40adb828e40b5f08c02ce1065c52fa176a5281854da3b041826062881ab17b4742a10b041cb90a8b42b3906fbc1c01caf065d002ed0adc02d620a381eac2d7822c0a9c029ee102d29742a31b041823072ac196c5ad064d82cf800bac4d150a00b5d88a82bae0adb9684187e0c2d2707cc21528cac14ac0a7ac01322e907e0b5d08a02bac57f061f02e610adb02d3c07806dd02d7c0ad997d02ab83ee0b1cc80684ab0bd434072c819c50c1b02a28062c81a818b30acd14cc1ac1b725ac0ae902cf5079eadfb6528122100b9c4c02d722260aea82b6a0b3dc2cb707fa82866a9431090430a1ec2b310629c02e512e4ed07bf82cf50b2d41b2407fa02864061943a10b0650f686c10acb8012b2e20770b5b48842ba5578067068d82e3a0ad942d3507106db42d750acfd7b44958e42afb0a99403b68d4100a9303041981c01f690aad440c2cf00b2c01fbf07f8c1fa90a1cc1d7106bfd9068c2c10a489e9802be))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x46901bb006e8c2bb1064c8292f7e800cd45f900bbf82d7f66463806bb03e45a8c8c0250c9410b5c82d7c6ab0b6a429330628818230b7841e7127300a9421049202d6f00a4213042ae7943da2b041ca41610e58ac106dc41f370ed843804ba418b47e1060064ac1b210b686c10ade4032d0b68829320b7802baa1461702f57e0073e02b7806b8018b37e900cb05d458470b5d82ef563b62f06b8c210516f6ef06dc5efc30addc18b2005d0cac18790b681fe82a600b4d428fa62900ca829290b6dc9a42bed0b5fc292f0b6f42ba700eda97043aa592010aba658a886c12ef0aaf01cf226906bd02c7263500c985a42ec2db10aea42d49942d7906ec42be90b6e42ba335aa42cea0b2a82c756354b20b29840b4e02ca007fec282d6ef07db42a6b0aacc2a650adc41f690a0cc25f00a1f429c2cb41ef0028f00ab981d74b4da63a0490a50a2ac03230a2e82ba60b5d82c81bae0b6d82ba00b5e028f67e17f20b6b89882be606a901e3e079a8029c84c100a9217047117f41b60082a660a5b81c227e206a8c18e60028eb0ab8428b7079b41d6f1428a7972a31b0418e77ec0aa882a3e0ada81d221e807d8828000a3a4283707c8c02a440c17b00ada0053a06ce01a27076fc06ae0b2a42ca507fc82af80a9801b37075a802fa0af0b6948e42bbd6250adf45985421904021508c106e5b50688818a1 (cond (Nat.blt j 47) 0x10abf82bf20bbd01eb80a5a02d6132d00d88806ea42a270b5b029bb0aacc2bf906efc6941fa10b6b0332a08283707e942d74069b41ae3076ec03611c1ba80a8981fa00b6ac50afe06070801d3a0b38429ba0b7b82df61a40b5f42ce306bd01bb3064e0dc819848c2ceb064802ae800d80606e9c2a2507dfc2daa102bf7141bff074e42ce00a6e42ab10b7b42df51a3081ebb07af42d6c0b5c828610a0d42ce206bcc19373710651220b3a818ff0ab9c033f141ba60a8901f7e0b6a42bf606ef02966328101c2206ff829b80aac068826650a0d01fa20b4842d71069a828ea06b801df406dd81dae0b3a41b7d00cf840afd4306ff41d370b2f81ba50a6dc1bbb0b5e82ce006ec0dbc48c033d0c2bf4081bfc074d82cbd06ee82964326070801ba40a8882d670b9ec1b7c6b5074a0c941cfe1d98c2d7900cf01ba30a8842d660b7a42bef0abe4c9c1e350b4e82eed006905c1ac960b6959a98f870aef81b290c2d650a4a829fc0a7e001d9098106c9c1b67123073cc033917c081a30142bbc502da366863c0b5dc1ab52a8074c81a3d0fa3610abd82ca406d981bb6321071a818bc07490cd01b26065e428f4065dc2af4070801eae00684ce040aeed30b68999c3f02d760b6805b5abc1b7d06de41f3f0b5d02d240b1d01b77060c81a3c0baa02cb8d974219041a240aa801c320a3937190ca41 0x44dddec2b6c5bd06a801961c964219042ce70729c1cab072b5a9418ea06cc02bf70728440aef41b3e06b882dba07c9c18f00c19fa068cd90ea4ac1066bd0b0007adc1caf074d418eb0b0fc18ed063b003795850b6d41a7c0729018e706e983ad50a010ba94bac0259094106ca82cfb06d90010c8001067942f3d06d986c54cc1b3406b942b21011375738082b687c1bb400e45ce42a6f0bcdc2da66a01818bb06d8450abce5934cac1d9643290659368ec10b6ec1a7c0ad981fb40b1077e02bf4075b87b41b2c00dc02e690b98418e606ebcabc2af10a9bc2aab07e8c2c33071fc1ca10b6e81af106d8018be06c802beb077dc1dff071d41fb30679819a606d90186907794036f1b86ef0bcc8192067b0b6842f30004320604010c418167c62d62a00543110440b8f418e22ab0abec2c2f071ec1b3a082baf006d0dac18e10a9a81c7c0af982e3c2aa0b0b81c7a071d828bc7300a9983ad50e010b9dcaf41aba062dc29390b2982b2b069cc19e807bcc18bb071fc1d25062f82c2f062f418bc006c860a2e9cb82a6472c0a9d89b36590c2416710b2cc1f2f07fcc2b210abf41b230afac7900106c0fcc00dae0009ae40364282ea20b9bc2bfb0afe42bf706eac1ba30b7e41be1062c82df10aad4296b32d241c230709c1d3d0b2bc80c19e70b2c41b2606cc765d0c6411340a3f8193e065ac2da1)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x4efc1cb94a408183a068a41af10b4e82d30068841e39001a4ebc1a66477529070b81afe0b1a8c88006806b06fa42df877b0adbc28ad0add41ab9d964319041b680618c28b0070a8eb01cbe0b0a0206ea81e34078d81ff00b4b42de916706ac000660c1a0eb01a5de0287106598287507dbc28ad06fac2de80a8941e3307606fcc2be90b4b17bc286d3e500272900198ea819c7cdcbdca960b4b99ac1b3d0b6d850ba8c2e70d974209044942b70d964209042d28081cb706d8c183e063d880709428a707fa4e9ce902df0072e419391c2c230abfc286906da81bb506e9419f70018c7c019021230b9b42ea04d9a1d8c2d7d0b6cc19350c4b02c2a0acf02a22077074a01be20a29975670aca800603a60631ef4999dd882d7c0b6c82e6a06f94b9428610a1bc2c690c19346200adc48cc4d818fc1020b0a42af90aca42b3b0749d607606f840062459982db172a06d8850a29003a40611ed1c2d24419942db006f8c2b670b0b42e682e30b19c286d342eb1724729072cc61028a307f955e4e8c2dec2f7072dc1cb500d9645042bfed943219041b7f4ed078ac01ea0a8c01d760b64328041b6e00dfdc082cff2d9802dab06ef828680b98caf82dbb0adc01aa21c1873071d82be0062f4fac1b6106b94069b37e0b988af42c61298fc2daa06ef4286773f0b6882b3f73c0b5e01b310b6e801d909c1 0x41bf4c943219042e210b1881c2006a0a9c81be600285b68f901f8193a0af959a02931064c81cef06fc40372a5c1069841ce806bb01da20b7fc606ff830b1f8cd96e01b2607eb01be0076c81e6a068c81ae4501b3206fe16f14f41a7a1ee0b2a01a3c52e874c93b042d620029e60b8b434a9feca919041c3f330073a42ca500efc1f16064d4292c068f41fa40b7a41cb60a1801f60402ca4073a01c3e4a2079a81be0064a4192a4bc07698007b0792273be072d5d06c92610c864106ed01b2d42907980cc060b1e02cba42a070f12951cd0b01e3c008941e533bc7a90a2ec756d281baa075d49073b42c37075e41a3a843a92b047064c41cb215a06c842bbcb5ed94a041b2a4260eb532804cb02834078f02c744a1c8ed94a041c370b2d5094034880e0743b715e9028b600964150559c1ba4075bc30739c2c31068d02072ec1d75063b02d21064901ce106f8c1abf0b7c82eaf06fd42aef0b7f8192307fdc18aa007f81c9306451af82dfd0b4801ff607df01ab80b7b400713b30adf41c3106dbc03b32819210b7f460ba901cbe2ab064a41bfa06f802b7c0a1f82c3e073916a82c2e0b7bc306ec01d6c073981b675a800964210401c83b11fa06e0649c2b7a073882c2c072d81d700ba881bf80b7ec2c3c5a80b7b41ca806fb01e3806c941e3c068801d6a07680c9c1be6c8ed96a05bf42c75) (cond (Nat.blt j 51) 0x42e330b8bda482c7e082e6d06fc42c81bc1dbc065a81aa10a5d000bc26b0bf442eb50b1fc2801b2d0a1070f4f84a241bbd062e0032594810aa801c7c0b2f025f606dc02bc1ea80afd81dfe002e89a42f42eb30b1f41f81fc1c3b3bf07dec806cac2c7b181a6038306c8c2b82e3c0afd42863b76ed3b0400bb0725bf4340076424041fb80b5f42e2706ffe58b4c6c10b1cc196007a942a7d06ca41c29433009901c82e01e41e82eae0b1e02c763f6142f26117c81b3d0b8dc1afe002d02dc1c35fd96439041b480b1d02f3f0aab01efa0a1a82af606ec01c2e0b1882e351bb06bf17b81fb4074b01bfb141b3bdca6439043b7eca6a041cec0b2c81bf8071f02aa2001bf2068d81bf5002f373f000ca85405b981a340fec6580400ac23b0af0700aad42a690748c2dfc00c964504606bf01c01be30a0d01c2c0b8b42a783b00a9e81af40b1b81c6e06fc82ca806eb1fe01ce0073a819f007bc82e990a01fdc6219042c38a64ed3b07abf72681072a802350b8d82e34dc94329042af8071a01ba600184fa8f0b7d82dfa076ec1938073d41960064f81bf70c20b1941cfb142af90b8c803e90607c193f0a4d81937073d01bf60bb881c28073b860699c1da80b8cc2e3106bc818ff0a0a819390b8942d34062f407c8c41da1073f7f6a50e410bbe82cac064e8193900f99c22f0a3072f41cf71b01b1 0x10020c2ef50040b380041c0ffca964390403890b754d683f5046014ffd8dc2e7c068901918d42e6a3b30803d90fc1c534ce03bc2caa00da414042be100a4103057f41bf70030b3dc00d10aad80101ce30040b2f00142ea2005443d17c001100f3da9643904008e0f1065cc00cc27c343b50cc1c6e068981c2106799cd02cb60b9ec2e790afa02b64963da2b0419a8010c43b8b0eb27a2892070beb82ae00a9c02a6e3700b2b02cf406ca41db6076c82cb600d9433042aab0b2cf6a58ca4106fc02a667f70b9d4293806fe41baa06e902e3b26a0a5e81f680a3d81bfa07ec02ca606fe3293b4ec1c86ed4b041dbc0b3c80102ce30042741b00040e46a40030e60a8e800839419b60109c20bac81d363660b3a8026f102b210aad42a630a9841dfb0b9802ca11ab06fd01be7069b01bba06fa4292f7c282ffea9439042e31c7ea96a041fab0108c3801e89b01971068))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,true)],[(1400,false)],[(2476,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013a0952108040138075210804013606521080401340b421080401320942108040130084210804012e074210804012c054210804012a0b32108040128093210804012608321080401240732108040122063210804012005321080400fe04321080401403fb2d010040fd00edcb4040000007f043e803b72c81001843dc032ea4c1003d803b7210100f00ec9840405003ee610101200eb98404040036e610100e00cb9840401803aa600100444032a61010000000fc138032a60810029003ae1d01001c428802ea1c410018028002e61cc101e07e00b987104010032a598100000033c100ca9640402403a6184100700d98610404402a5d941001d018002a1d941001c8f00987650400ac00edc5404007100d875504006f00b875104006d5802a1d4c1001ac50098755040089001a0000007c1009875304006c00b765404006a00b765004006800976540406402e1d18101700b87440405402e1d08100000027c100a874304058021d514101b00765460406401d9510101700765420402002e1cd8100600b87340401002e1c9010000002bc100b8722040000000f04021d89410000002fc100875250401801d949810040076524040000002f0401d9488100e00a21020403001c8410100a00521020402001484001006004210204010010840010000001bc10032102040000005f04000013c1 0x1005e09c43b72de01006cc3fae5e01009b43b721e01008b03fae1e0100217c008a45b03b6e1e0100217b008985b0372e1e01005a898c3b72da01005a09843b72d6010058c3b6dd601005843b6d9601005902ea596010089c3add9601004f88dc3b72d201005c44f82ea61201004dc3b6dd201004e82ea5d201007c03ae1d201004d82ea55201007e439d95201007dc2dd95201004b889c3b72ce01008943b720e01004fc4b02ea60e01004a82ea5ce01007803ae1ce01004982ea58e01004902ea54e010079c2dd94e01004802ea50e01004e42e5d0e01006d02e1d0e01006fc1d950e01003d87bc3b72ca01004a43d82ea60a01007ac3b71ca01003b43b6dca01003c02ea5ca01006983ee1ca01006903ae1ca01003943b6d8a01003a02ea58a01003843b6d4a01003902ea54a010069c2dd94a01002ec3b6d0a01002f82ea50a01005d02e1d0a01005fc1d950a01002e02ea4ca01003c42e5cca01005b02e1cca01005dc1d94ca01002c02ea54601002b82ea50601005902e1d0601005bc1d950601005b41d94c601004f82e1d0201005a41d950201004e82e1cc201005941d94c201004d82e1c8201005841d948201004c82e1c4201004f41d944201005a83ac84201005a02e884201005982e484201005902e084201005882dc842010058021c84201004f81d884201004f02d484201) (cond (Nat.blt j 3) 0x1da97519040123fed6519040125dc965190400fffeda4190400fdfed6419040129dca64190400fddc9641904033d329a87641904033b2f898764190400f3fed54190400f5dc954190403382f298754190400edfeda3190400ebfed93190400e9fed63190400f5dca63190400e9dc963190403292e698763190400e1fed53190403282e298753190400bdfed43190400e9dca43190402bc98743190400b7feda2190400e1feca2190400b3fed62190400bfdca62190400b3dc962190402f32b098762190400abfed52190402f22ac987521904027c98652190400a5fed42190400a7dc942190400becb942190400b1cb742190402a098742190402709864219040079fed321904027a987321904027498532190400bfcb43219040071feda60904006ffeda50904006dfeda4090402b426e9875409040069feda309040067fed6309040069dc96309040063fed5309040061fed43090402a826298752090402609874209040230986420904067fb6842410018ffb284241015fed6109040061dca6109040577258424100ffed5109040477254424100bfed41090405f7290424100bdc9410904017fb4c4241007e2618c4241006a8a8c3fb72e01006f03fb26201006e89fc3b726201006e43faa6201006dc3f6a6201006d43b6a6201006cc7803b2a6201006c46f8372a6201006bc5f03aea6201 (cond (Nat.blt j 4) 0x4042e862941b04043a872931b0402eb829651a0402e9829641a0402e7829541a04027d849631a0402e3829631a0402e1829531a0402bf829431a040477427651a040475327651a040435872a10b0403f4862a10b04047e43187a210a040420879610a040269849610a040478749210a040476739210a040465327650a040472437210a040470546210a04046e536210a04046c435210a0401ebfeda9690403e61e9feda7590404301e7fed875904042e3f7fea87590401e3feda6590401edfeca6590401bffed96590401bdfeda9490401bbfeda6490401b9fed96490401b7feda5490401b5fed95490403b5da975490401b1fed65490401bddca65490401b1dc965490401abfeda6390401b5feca6390401a7fed96390401a5feda5390403a5fa975390403a3da975390401a3dc9653904017dfeda43904017bfed64390401a7dca643904017bdc964390403bb3789876439040173fed54390403ba374987543904016ffeda62904016dfed962904036dda97529040169fed6529040167feda4290403ab36898764290403ac3669875429040336986542904013ffeda32904013dfed632904013fdc963290403a233c987532904032c986532904033898743290403329854329040131feda61904013bfeca61904012dfed961904032cda97619040129feda519040127fed9519040327 0x1015fe1e94ca81016d15ba1d658ac1015b21d258ac1015aa1ce58ac100ece10e58ac10159a1d254ac1015921ce54ac100eb610e54ac1016995821d650ac1014fa1ce50ac1016894f21d64cac1014ea1d24cac1014e21e594a8100e8612594a8100ec60e594a81014ca1e590a8100eb60e590a81014ba1e550a8100ea60e550a81014aa1e58ca8100dce1258ca810149a1e54ca8100dbe1254ca810148a1e50ca8101599d6190a8101591d618ca8101589d610ca810159d0dd94a8100be725b686c100bdf257686c1014ea1d7686c100bf7293686c100bc7253686c100be728b686c100bb724b686c100baf257586c100ba7253586c100b9f25b546c100beee574c6c100bf6e17286c100bf6d97286c100beed8b286c100beed4b286c100c8ed0b286c100da6cb194681013961caa46c1013e938e1d6986c1013861d2986c1012fe1ce986c1012f61ca986c1013bd2ee1da946c1012e61d2946c1012de1ca946c1013b12d61d6906c1012ce1ca906c1013952c61da8c6c1013992be1d68c6c1012b61ca8c6c1013892ae1d6886c1012a61e9946810129e1e950681012961e94c681012e91d21d6586c1011ca1d2586c1011c21ce586c1011ba1ca586c100ade10a586c100b9e0ca586c1011a21d2546c10119a1ce546c1011921ca546c100afe0ca546c1012991821d6506c1010fa1ca506c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x5ace1d2a4ec101ba1ac61d698ec101abe1d298ec101ab61d294ec101afdaae1da90ec101b81aa61d690ec101a9e1e994e8101a961e950e8101ae99d21d658ec1019ca1d258ec1019b215258ec1019ba1d254ec1018fa19254ec101ac19aa1d650ec1019a21e594e81012c612594e81019921e590e810198a1e550e8101afddbb70a81010ff25b68ac1010f725768ac101a821d768ac10118f28f68ac1010df24f68ac10118eddb28ac101186dd728ac1019da1d728ac1010f6dd328ac1010eedcf28ac1010e6dd324ac1010dedcf24ac1010d6dcf18ac1017b10fee32a4a81017a90c6df2a4a81017a11a6d32a4a81017991decf2a4a81016d11d6cf2a0a810118ed329ca8101186d325ca81011becf25ca81010f6d321ca81011aecf21ca8100ffedf298a8100ff6df258a81010d6d3258a810118ecf258a8100fdedf218a8101096d7218a81010b6d3218a81010eecf218a8100fbedf294a8100fb6df254a8101096d3254a81010cecf254a81010c6cf214a8100f96df194a8100ff6d3194a81010aecf194a8100efedf250a810109ecf250a8100faed7210a8100fa6d7190a8100ededf150a8100ffecf150a8100ecedf24ca81017890ee1ca81017996be1d698ac1016b61d298ac1017896ae1d690ac1017816a61d68cac10169e1e994a81016961e990a810168e1e950a81016861e98ca81 (cond (Nat.blt j 7) 0x15f7b6ca95a0405e7b7ca65a0407fc87ca65a0405e3b7c965a0407f887c965a0405bfb7c865a0405abed9fa4b0405addc9fa4b0405a7edaf64b0405a5edaf54b0405afca6ed4b0407ea875ed4b0405abca6ea4b0405a9ca6e54b0407fd75edc4a04057dc96da4b04057bc95da4b0407be875da4b040577c95d64b040575c96d54b0405a1b76ca4b04057fb75ca4b0407b4875ca4b0405a9b65ca4b0405a5b86c94b040577b76c94b040575b75c94b0407aa875c94b04057fb65c94b04072857bb8ca94a04072656db7ca94a04056bb7ca64a040569b7c964a040577b5c864a040565b7ca54a040563b7c954a040561b7c654a04077673f875a94b04077473d875a64b04073b87a654a04077072a875964b0406fa865964b040726879654a04052dca6ed3b04052fba6ed3b040521c96da3b040536b86da3b0404fdc95da3b040760875da3b040530b86d93b0404f7c95d63b0404f5c94d63b0404f3c96d53b0404f1c96d43b0404f9ca5d43b0404edc9da53a0404f9b76ca3b04072e875ca3b040521b86c93b0404feb95c63b0406aa4f1b7ca93a0406a8529b4ca93a040527b4c873a040525b4ca63a040523b4c963a0404e7b7ca53a0404ffb4ca53a0404fdb4c953a0404fbb4c853a0404f9b4c753a0404e9b8c653a0404f5b4c653a0404b9b7c943a0404b7b7c643a0406ec6b5875a93b040 0x42e19e006ab72b737009843104e6b46b0063e4db8d80720929ed1ff8021d0d813159c69c1d50c201543621b0406a629ac1ab0025cc8417fd7614a10610bb5a301a91cc086ae6aa063cd4e8da0ceb6a594a41725ea94219076a588641009743105fd1cc0717e739540a052bc067e00feda505a9da8cd8ccf76a508641da9521905fbd2bfaa550a4123c001837679edfa98a040060d773ea6281001833ebfa98a04006296a3b65e81019c7b6bf5ac1019efb2bf5ac1019b7b67e9ac1019bf727e9ac1019a7b63e9ac1001868c97ed6b0400619aa5fb5ac10018a9c87ed6b0400629c1873a87ed6b04006386e3b71a810018bfb7edc6a040062861fb65a8100183a63dc97da6b040060899a6df2a5a81001820061ee1f2a5a81018cfb6bf56c1018f7b2bf56c1018bfb67e96c1018c7727e96c1018afb6bd96c1018a7b67d96c1001829a97f65b0400609ea5fb56c1018bf29bb56c1001823c97e65b040061a01831a87e65b040061fedfb7168100186487ed95a0400618a1faa56810188f2bb5968100183e87ed65a0407f55f7c97da5b040060eb21f696c1017cf25b696c101fbd7c725f596c101fb6a5f596c1001832c87d65b040060c1fe6a1f596c100182e87da95a0405fdb9da65a040060aa1f699681017f6e1b256c101ea17eee32a568101e997b6df2a568101e90182287ca95a0407a2)) (cond (Nat.blt j 9) 0x10609dd254ca8101cd4182d2f1064e83fc18b10b973f73b305aedfb596817a615727600b743407aa4c86412e8749320a04183701cc018280b473a2ec062b14c9906c163307c2f11f6a5842416fa078a95d61b04cbccb4186b061a538c30fe872804072b0608c18a70af7352e74f7d653219054c9842c1704d5dedbd41cccb41875742951b05fe0af88982dd0ca016543209040425310a05498c42810b8420804fc0000b7534042dd4ca010b7320804c950428101e5e8743962b05d2594e81060801e9d254c28152b01be1bfaa7b54a8107b72100da95304036548c13b57ff7a1a94d52b0418622ae24a581d53f9c7de91d7aa4b546c16e50609cd3e31f100d652104196a7b58a8100d542005ca9ed42a05c6e55f37c06ee0726f86f40aa1245ec01bb5bcca9c01d4c881ea9532904d066009432205dd81b9bd0e6744e6005321304010c84c17f23faa59464106d63d06ca9ed54a0438b550c864176777735ce594a81732941b04e3ffea9410905548e536a5506411bb327541a0407650a9009653105da006bd060ccb8c193b09431080418367680606e66e248182406263237ca96ed5b042ddf943fa1ce013aa73c6d391ce548281769a92d41b06a4b586c13751b5060a5c739420a049739542a06a57592c1a95ed4b058bdaa4035908c1526410a05ce590a81ea96419040d65421905509842c1 (cond (Nat.blt j 10) 0x5c8baa4c42410e101f88599fb1fa36a54ca41077a95d32b04196076801efc19251637e97e500a965404debaa590e41636a5906410ae00953200418af112e418fb063a59729530a059536410a0418debd601ee04f1f89ef81b01b9de1bf14990c681054310805289ec818f606392a574c6c1729651a05ca544281516430a0400648c18fd47b3b5062dea4b4c6c1749520a05eac2ac00e54b00628818ee062f2a4f546c1729431a056431650b0407aa12e7b47b006536c0ea0f70f8075410807590c864177e36800d6413076a59024107800953220528c18790639418b3a93d41b05ca54c681354c5902c101e85ca402594d811247aa6543219044062ec19bf4794a100d632306a5358ec101df0481e99e895c95a02bc1838281d0c4201ea94319075950c64147ba9ed65a0418a6729310a05ca50c281a93d61b0550d842c176001dbd950c424100d5313055a6a5354ec101dbc3cdde5dd76a54c641a95d43b06a5758ec1a95ed3b041d4c42016f276600d4323040358c4c1a94d31b041d50ca01542631b07aa550e4143a066901872062814c14e14d01df6a58c2417ff541630b05ca50428101d801926060e0bf018bc0e476a157305d8024c84c1061e5ec402e5c98156600b742404186342700192200b97460419660b95328050e802e5514100b842404be8187400543230548d106a2ed7a9 0x1064bc19730fc62306998bf5ee45a8cd4fb401d08081063c821200b62160aa62e0e00e500186500feba50418685c1a391fe27a3f60abb95ed4b04cb41d40060c86d8183c060e03943a03a4182e0018315018791b5060ec18373e13af101bc4bc013213112813300182f4818771b3060e418350ec181ec48c50b63c182b0b53e53e10e2da96319044ad518c4281523729540a04193a00652d0a01c19390b3242d9fdc2e00729541a04c060bc025945815e8064d9ca5842810757f9162183250ca0107b00c9544042b550f586c1c9ed65a05fbc006088698182c060a02a6a53b4ec10a50dff42ac29c0254c5c13b601ffc20619c68c18290b80b95f30bf0bd0be01ff868818280609122cfda9650904c163ea965390418ae064c0c6aa064a018f6da9510905fb6a5b552c1ea9530905edc55f5fe532190418f0063baa5f94ec13b7062cc1869432651b041a429caf03c0eb018fc063997f83bc49019623fa01fd45e5ffc900a965505febaa594a41064f45e44e76a59464106499f9003fb5541ea965490418a2065c8196c065993ebf950ca414af3f5061f6a5f952c1063e03f018705f801fb45c5fddfcc6dc19f2061dc186714196f065b65950ca41653942b042dd50e016a82be064f85bc01b3061cc18b3067b818ad9653219043a8d982dd2c00258c841064bc2dd482010b763280594a4c6c1)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x41fc18e4062881a4197443814306aac19a270585a905cf994c864112427d645b04f05f85f0007d06280de10c03f05d0d801e802a50d410f9001a7a063e01ed0d04728063e87bc19241f91f03760fa1721af00b754404196b7c3dd0001876069e018f8064c8025d4cc1078062f47e4187f061ec01d50c0100954300419231c3065ac01d4c98142e4340e9066e8780db07e02d00061c418fd1f5061ec5f01d018b9061ddcca546c17fad973219046b46906b1ce50ca81162768065e07f06b469869cc1f41f31b51b61b91e11be1ba1e01ae3681af00186d063e41873070062d403aa58c1068e47c0187606ba819e80679819e20b71a91e2472066d07c94b14a81976066f86d07c538842803fa194126dfe6520904017d1b0172001868062e818ea1ec061c81ac186e069b48c8ab8406b9819ea0679019be16dd654329051b43b43c078479d48419716710074302046c03cc183200187506195953b4ec126600fea840418692a91200639418ff1e7061b41990069a08b54c9886c11390e40eb7b01cca03fadd2011221bc732961b076a4c8641ea9610904e884d82d0c8201001868060f0780186614183e0618aa5358ac16c0250c80153c064b8197a065a100af0e60e90e4001865060e46f4186300feca504183a6c183e27e00953240419b7064c54dc1f43f94d45b019a7064ac1a77065dc1965 0x5ecc2c0b9418692260018be0e130d0669853240649898818e877c3b83b2068c848c98d68802dd49010f8067ec8b5a8f6a5042410018bb0be24a0668c02594881320322064888f818e4141b221af4ea068883d41a26102dd50a013b33397210fe2bf229952d41b0418ae0018b7146064b42e818ff23b06384036a58c1542961b07655086417a82ba0018b3237062f42d818b926f2e91e676b67f57f067bc1af30018b2236062f02d418b8065b8306591d0f21661680f11802550d01068c4183922d1ff169066a43cc5b0eac0062c01922064c82cc18f8234062e818b6081b2e068c81a30068b01a261e64b61b5065804d8eb88a84e08c04e55a819ba6ba06b1fa13d061f00062bc1921065ac2c818f7233062e418b54002a54d411611631640ed00953270418350097521044bc606ae419b2065f1ad03f801d50801749632a041f46983eb6a4c4241742931b040062cc18a722b062c44e90c94c6c100954310439018ab1627350a8063b41b818a73a3563067dc4435078161141d50820157a065c81ae40679019b2067801f01d828ea57546c10018a20e1560067d0294e8089818ac137062a04fdcc818ea07113413b065c04f8025508810018a006a8818f20648828c18e8224062a818a63051fb1b50610621b80633e42260c1930007432204df44840743952b046901845d40062b01a7e2018ee) (cond (Nat.blt j 14) 0x196da53a041d8c8201532a10b0400659003728cc1162874ca3b053a9398196a601a2ea9653190500c8652805d2194a81c86da3b0419dd218c68122ca9631090404818bb432510b058d802dd0d8122e066ec18b587da54a043b61ce010019366a406081ab8183c6e8068f1ca194681951a10b0402e194c1865da3b0418ec067f8037284c1862da1b061cb686c1872ca1b043b61d201064d721b696c1560069d2a54c86414b31f7a5432190449e1b6952810b864380400c200606d9d791c127125068d81a2c6b80fe00193f2e1065c659508641654932b044a81a61069dc02d0c9010b6438009c43061adea56ed6a5c9c19652730b8430805c892c0fc0e724067e019681fa0651320b4069c800669cb0098721041b3b068e1412b068c81a2e2706ba6a6da972190478bfaa58641065804065f83fa1d2011f31f42f5069bc9cc20be1ef2690700af43100182e47c46a0bf0641e800fa568c9802dd0820100206a88009c9000639c9ac18ed0ea063c4192f556066bc196f064f4cbccb4e10308a9c294d2870fe6f726757d20b122069a41a256b167d0b70aa0b81e91bf061c42ad0b40063983a5454193c009654204196d00965320419ac2c19e0009651204ca4192b267063b4e063a5f84bf403b6a0810a02050b754080490f86f1261060bd5dd50e58ac1954d62b0430fa0698419fd6a96750af0a2 (cond (Nat.blt j 15) 0x107c1c8c8aa81f54c158819e607728ac818f21428432ac26c931a10b041afb065dd7bc2b80066b0a2ab065d839658a842c166501ca18c681100066d19d8b0ac06cb01b20061e0f0ed854804022a2a253a06f006532104aa418e9741e82f8a900077863da1b057949841af101ed018fc66c62e57806ba1ee01866066e802d5084174186f52353506c941a9aa5518c8281073932a10b0578419690a0003065895a81bf8063a82dd44201727003886e41abc6f407e061b819663be652a10b0400669019a647a061a29950ca4155ebc8a018f30bf06ae5cc5bc4196b961a10b07f69842413eb0658419af852da1b07236996815e30019761200b61ad06dc402dd508100b8546041f0197e482dd506010eb7548052067b0cdadfb61a8122a594864106f981ab87a406a918e001d5098126596886c1062e219768ac153753b0b86548041b92a93f9d218ca81060dd206bb40065a85dc806dc41bb906edc1a7a0ae06ab01aa86e60618818c90054103042dd04201141aea06b901abe6725ba067e02dd0c201c65da1b04192e2150e842c162571d00196406dac03fb614117006ec01aa506ec829c1aa172a59442416be060e8dd019a6a9654290419bb6e7061d6ddb68ec1720069c1423a2c1881d01811a81928262952a10b05cf61f654a81060e0c9044a81220073203047068d61f694e8102a58c8641 0x1063b82b429829c2069f8ba02a0af038c388bc41b646600a9066d82c02a9ab83943980068c5dcc19210ae76906395eb4edc7e81f5bdc1b6f0b80ef0ed4f7066d4bbdfac2bc2c018e7b7ed96a042c94d86c02c02d81ae40b1001a653b5087e8da47e01aff070e87c44bdeac1b29001a643b40b965480539c4941aef069e41a3f0e5add4a81368061f9ac01a3a2ef7fa2f022813b06da06a80069f448448c1a3d4e5069ddacc1a613b100da965043dd9f01b2e12a221da6521904dac1b230ea654804329952017ad0f5fe8721905ce3fa984241062cc3d81a3300fec8404b88b9c58c03b21cc11b0525679001a740ef006543504187d7ed2c407d08cf59cc4847e01afb7a77730ef0f22b0068bcafc3cc6b8ad41a6d3392e306cfc6845fd4840067a9fb0187c28307c00654250419e549c23d282f4ad5ef54ed5b419250a22d560af43fc7d818fd06be4c7a57614018ef3829cadc2a0d067c419a30ba580064b81bab06888e98e903903b6a5e010e4067bc406c9435f97b90b8066840066e01bb30640651ef0f81620760e006788406880e90e8819ee068cb236a5a810e2061ddf9c1b2314192b5f70b7620805ed82d4197e0019b506ed019e313f0f51ec06ec01841882f419bf073060009865105a803b619601503b61c2010b47b44b0063f1f88037288c1383d47b01aef006520305de9cd818e4))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x6d9368ec1c64da3b043ad90a01ebfdc6a04062e6f60feb738041ab93e1001a6200dca5304306ed41baf73dfa5432905bc81ae212912a00182dfa532190402dcc90157b001c333f84746dc06d881c7b741b707ee481b6c664005941a31381c323f74733ced4508186f69b401b61071e9c06dbdfb5106dad98c0614a8192000ed9650418bf062941c3a070e01abb7e16e1725069ec183906da41b73063bc4e866ed5e9671b7d952a041bac53842229ca00161068b4ec41bb62ca070b8fcd1bc18e90e947d47900dc86304b00ed8650418fb062ec18a17bd6bd72106d941b6f063afea54864166c00dc953054ccff5c8fd950864106dd9b881ab400754320419fd950ca41f653219041ba3004e01a24069905808dd100ed98604e9cf28037258c1062060b870699bea588641b7d962a058d98d01b3a06dc81b6806ba1ec89f8ae3ea584241fa96319056aad3658e812fb1bd2f10048c4908b41b6406de8497ea4c864153b001a703e00d965480488bea594641fa96529041b270718bea5442411367b206cc000639418a57a76a706cbc4d40641beb07c07d22707e13017a07f4c1a6a1819fa0836bc4ee0710f2001f81a6907f3b9226179070f819676b70a10700608de0f10a97f15a1062ec193906dc428d6f42d82914b429403b81fb07e3b206fd41c3906cd84c88a41b3007f06cb1da839c18e6 (cond (Nat.blt j 18) 0x11793a8001baf16c16506cfc6b45a06bdbfd5fc1c231661a11783a7003fadca01241c2f437062a5ca144281069d1fb1fb83ae1520100eb85205d00865420403a1954100eb86604006aa01be2061911b87bc1aae0a07b2065f81a6c0b9062883adc8201011b01cef66667213300dca21041cf7067ac1bb5134001aae06a9028dad81cc1ca546a1eb06aa939881471819ea066d019780f016c06e6725ba06fa04c44009651304207b6675a77ad065e5df41a670b46c1a81bfb0711665eb168169001aac6ec06eb9b905801a6617c7b61397e446206d80c56e678581bf0001aa106aadbad19c7a01aa70a06b3962a21b0419e60ec962a51b041973962a31b0419ae0096213041b2b06eb4029440c1069805d9ec1ef81b3a441a6c6be952da1b04806fa41be3671150ec49cb17606dc5acc47a1a954329041b26345981aacc86d95b04006fd86845e179000eb743804223201dec1bf33fd06b94306dad89c5d40061a8833456000fec1ae3b65da3b0719768ec10eb65480403ae1901552b4fd44ec1aa106ef61f255281a954219040069d81a6c6b61345a258025485416ad06356f765510ed0e41f03b6592010ed963805006f858ca546c112d101a7c224b8ed96a058f54c41bb51c6242e190a015fa001be53edec6fa5b041ab47fc6fe0eb7418041bb152d642951b06950c82410ec6428041d90ca01 0x56981ae87f07e8060d018fc063e83b610201164181ba5008742605ff80210c901071d613698e81632a51b0407ae87da64a041c61642a51b04006bee59768ac14b60ba4fe722073068806e1162606f98a7aa3b05b65ba1891c0072b41af9073c12d54c5800b76250402e9c9810709c1ba3070c41c2b07084186f061945e81bf9201c818e71ab06ff419e92f806bcc1a33067f419e11aa382dc1bf506f8e54e842c1199f845b25b6964da2b04407642080407a31fc3bf3b3542a10b046e46ecf9c6f1e90006dcc795fb41c651a962d2a71a71ad06eec6a001fc060f818a2061a0036595412c1bf52e7fea5109041ab406ba803b694c100c9655041a28067c81aa6954da2b0659768ec11bc962da1b041956ac1bb51bd6f50095325041c306703b41bf2e596da54a0432590e0102597686c12e5069f81ae0001ab9071ec1ae306cb41cba47f4fb0b822006afc2a1406fdd600b75250402dd89c137606fc41bfb06dd41bed060e41873060bc59019e7066ad0141be71ad701a7b1b11b37eb1b41b506ba46d8300eb724041be87fe0605a26ac06a0709004f31610e61ae1b0066ac1bab6f16f306ff41c270691b55a186d954a059986dcea8aec0301bbf4791fa06ae41bed060ac19a7060d419e3061bc1b6106ec41bb716e167111cc4fc39019a90c1a77171954a10b05be05c55f81c241b01671a2)) (cond (Nat.blt j 20) 0x1065ec1b25061061cc28c39ddcc19bf56f071a41941a35069ac1afb5ed66f060bc183709ccd8941caf0700108177fa06fb01866072f89a41b1a900071bc1db306bf41da6071f48785d95176a5482414ba070d1dc0676e401b2c581b3c06a9833fe55fe01bea4c1864072f099f694c86416a702a5b696c172d072a7695086412d890006facf071841c69076b41af7076801c77a96520905e881daa73626553200ca657041aa306aa41a6106bc41b2531ee5433a4613f706ed4193d5f9070f4f91fcdbcc1835072bccf8006fa01b3e26c734553f098d406cf0c4b0361070f81c7c071992e02ec0294854177500eca530403fa954121fb41ca13f3fe54219057d0352c5b206a901aec06c8002a5904138ef90ec1baf060bc1937070ddfb5bb41ca9338012a81d79071b92b1d88cec1c601677605f4a62d51b076990864106bf1ff0194633106cb3f55082414f9001bbe4a6075d41c6a4a873e337070f01c72da96539041c21162729238074d81c2d06edc02dd0981060c08cc1ca81b25bb56c152306c9d9b53d7698c8641fd5321905ff6a5b54ec1001a7706bcea5f54ac142e06dc81928001b2d063f402a5944106dd81c204e8064f01f4037298c1070fdcc40298854100a621304029840c106990f070a86f0e00eda550419f1065d4036949c1068981f8029944417ab00d532505cb01c2a628 (cond (Nat.blt j 21) 0x10c2d4ad92b019b506fe4ae40073b92f81a3c074a01bf84ab01d8da8c1c35072ac18670749d1f16ec3b59520106fd819ac091f0c9d1d1ba0d98047606dbc19394ed07385e940070e0af003fa9941061b4ac81d21062850d10d8bd0d8c1869073a549c6723060cdb427531a07f98c8641fd63209041cea5307e606e8325798ec100ad8cfbfa98c64167d06c8ea5f4cac106fb0fb019a24783ea2f22f3006d41ce1066b418612a8737da6532904b073e0c33a019d41c270769030618c1c29081cb5063f418ed27706aac1a6706cfd9eda856dc187154a99cd4a4d2440674076941be6070981da32b21a20c96548041c27075e94fd6ec71b25b500eda67041a26067a81a647f80609802a584c1063a41cbb068dc19a1952a61b04a85ee018347306a0073d01870064b14ca986c11710087326055988d40060ec1d7453938d27e72d00a653504a00a9637041ced101cb5060d6dd768ac1932a21b041ab503e9948641253f41a7d0ed9548059b19c83c818620753208041b2f632a10b040068b480778c1ce73fc0608594e886c172a06ab80065dc197106aec98c406cac79c006fe0182e2732b7072a1ea194a8c6c1069d59a4183f0c9c10dd48281065b87909801b280018216fd07386994c8641001b6b06fbc1c3f0758949d68c1802a41f41ccc076bc29c1c71076d41db306bfca076a01c7f0c1b67 0x1061dc1cc193b07406aa4197f0748c1d8182b87da93a05bca4ca986c10638418630731e36fb5b9001c781e30779d6b01df81b668a898c98a0bcc7f4862e1c1d62063811d51dccd4e9018aa074a95a06073a01cb24c2062f018743b56e23b647e06da81bbe074b81a5f981c34433067a8006fb4bec03b298c1060da9632904187f58c864176e5707c1be0074a818818260018a50749418a7074bd1e4ec018b776f1001bd077c86c14077856987df69950a416276210c9ed8ac8848d4fecb07385dc420748d3cc1a71061c41e39070f54ed18419eb53553d77d073940da9542904036a55412781fe0065213054f41b290063217041874074a14a82857b01c38114ac018c40c12eb43b67bda94319054e418b64ff072f9dd81874436074c005e9070d41d254a606e841969073c51dd9e5a8650a986c15bc060981a7641b8819bc062d01cbc774061c90d01d2e001de71b21a5248076d95ec9c58857dc01d50081067801b22061981cf8536101c60061b801d081810074204041e22523065912840066d57ccfb41db25777634b4331076f01c21074bd2906b579f6a7d96c1ebfda8a04dad1e094a332e47b6ef36d001c3806ff06a17807b8d912841d2c001c3f076b95cd7bcae81c3b06d061d4785a9c1db6072bc1c79070e41bfd2ab0b6074f1306ecee7b69a81407942e9952011e518f9c252d))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1001ceb10026188410ed862805a37b078e17f44075ec1d25181aa720b912ac1869241d71067e419b32c1c2d06cd5bb4c500071819064a0de99e002a55141078d97ec01d50901079ec1d72075e01d2206e888d06e258a906c167f06cc6a5950641a96543904025951412bd1dad929139db92a590424100a410304606fc81962101d68067c1ca190681064f5b8ca1bf865da4b056d0ae05f80070d4037290c16be0eb6528041873c65da4b057a04072a01c3c1ba1c7b99996b88070e81da087ca43a07e90c86410178d6b42e194a011ec865ca4b05fec183b075ec19e7141933779001c361b41e86605a8676738652a041c3387c943a041d78a943219040078c07ec1dff5e41ee0722ba66a641c2410207480906b075881a2a062c01b6c001c27062c4187f06ef5efc1aab079d41b630fd471654a21b05990006fec1c25077f1784add99c03725941075a07ce995086415eb6611e300dca61041ae4065a950a986c1074c5b852dc0005421705006fec7c81df65bb0789c7941a4ac48dd8dc1e20077f81cf7072841c652f30621ef235098c41ae13019670a0075cc19ff062ccc80006fd01c606601f3077d56ebe9950241654a10b059528c2c1a6541090403ea594157f06ecc1ba30b84108055d994b686c12e96ed066ecea52d81d2706c86dfb6568107a954d63b04006fc01a3c06ad803b69941 0x41ca1063fc19f72aa5b50ac10bf076f81db4073e294b506c14bf061dc18b906ee56f9eac1a7f064a41d7f060c4192f567077c403ae072801ec1941de807598196a3bc076f01e796ba63e06420b071f852af5b45e15fa06580ac13b1b80ee42d41a3a0f4076c818ba101922fe6421905bc95e64b058901c74001d27148071ec1e019673b96b70615b14e93b6068dc1daf061cc1d63079d98ef6a595241064f01841db82ab2ac6bcda95439057a01eba076c57bc1de33a06ed06dd41beb071941c2fa97d42b056dd4881cf0069e0196c075e0182a064a15801dea00e941c710740658ced5acdd781db526f5f506ae7ea5506412672684e4062cbea504241076a41a31001c6e071e01c5b07ad41dac3b26b0076c8f9c01d50881064fc1dbd615064d5ae49b01d0e06dadbc5bcc193bdc642190510769818e4062b94b03dc98e54a8c6c106cdc1b7b16b76b6b372f065843fd15fd5fb070bcd9718b686c11f0066b81d2c1c1cea071f81920060981de2298cb686c1520b54d63b0715358ec10eb542807aff7168100ea01e57b2e3b6568122b0b8542804183c7ba7f2076e93e6990c8641001c600633a46ac067064a1a88d076901932076c194a906c1952a41b0419ba6a6075e019c18a006a817a9ba018e8fd6421904007199f3b53a0063a019ee066b8196406ca01c2013c642a10b05a8c029951c1) (cond (Nat.blt j 25) 0x1078c1ec01ef6078981e240788019a000b5424059812070e650a8c2c1481ce466277a77877c071c81ca2073c026a432407591e9818f80728081c4581ba406bb0ca0ee4006ddc1e2d065f41c37779073bdeb58f81ce3942a21b041c2207bc9de9dd8f6607b23819bc7721850075324043add4e01a965329041d3f50d94da4006df0186e078d02e80064b419b763d073e58ec1977070c419bb38192b34c0ddbcd8c9e43fadd60127927a27b27c018e41cfb0b76428041e7006cf18f02d90ca010feb65806dbb61281001eab07ca1906da81e207a07a62f9073d2a5908641481cb5201df3077bc196f064d41933066bfea508641070a250a842c106dac1b63763631769767071c482f7072fc036191412610b686c10639418ff3a6c84da3b041ab8066b82dd4c20106db4183f078942ac007a8cb072b9177e073b01e819702f177806ff03b8a3e84bf077881a2a069a81a2407c06ee1a941a10b041c7d06e95cf58ac1c6b7630b8653804bc0e841cb8864da3b0721b692c14ea063881df65725a20053202041839060bea58c8241a943109043218ca0157a2f801cbdb9c1c7306100196607388706ce01dee76e2b55ff3bf064f81a60077881db82b63be6e6001d2f0729cecc1ef5181b37077b5dbc1eb33aa0798c1e6117d06badbedbdc1b2106dfc1aed06afc1925fea420907fa90424106fcc1c6d (cond (Nat.blt j 26) 0x1081c6d0bc4390689dea4007ca01bb2079a01c787e8078f81e3c078e019b8065f81ac1c7206ed9ed1ec9c074a9af81d7e00b7624041c670076421041b2406006e7c0073fc1f81ca7101e253ef068d41f2506ebc1e65071d5f941a7706adcfc8c068941d277af0c1e3b078e41e355819b5650a1aec02dd9101075e81bfc06eb14e01b1d067780073f41f01ab50688deb4fb4fc01d253ef3e7069bd206ae41ca50054100041e22239070802d50420107c9c1c65394a0437e076ddea4df4c883981c230ee7f9363083c57b407e07e606df0187c64acaa590c6415363be01ad0cd01db47b6071918e8ce2193686c1001d5ef01f2207d901c1d06cf0d071801f33078a8742c078981aae06642d073c81f81cb0670080073d41d01f6306f70c070fc1f2106cec1f32078a4642b078941aa7069b5489eec1b773e53e800da315048073f060628130b543280436af32f076bdec41c3f072acccc0190c80106452052e070881a1788007007cfc8070ec1efd06cdc1f2e078942427078841aa9072f447bd0b93740bb076b5dfcdccaa418c006f07b9de81dd9ab01cbc072e81aa80b40788018f8001b81f3d069586070e5eec1efb0eb7528050917881dfe06a801aa606982a57686c1072e403690541082d0dbc2d81da877836e0bf0b7001c3507ca01dff6a75ff3270769cf841c37078cccac18ff3bc001b7a 0x10096521041f3e6bf5740758cef41d21001cb0241c43941bf607ab0182e060c8fa475730e7520805fd5fade9def41cb500dca41041be0070f9680010c40c1071ec18bf062f4b071c41a2f326410a047b82074f81ba26ba076d99f01e3e063c019fa62607ac00075841b79070d48dc3e5dfc00c2fc1ac9481826060b01c64073a046a2070f81c3a577964a31b05e841d3b3b2073e50a460a9067dd8bd8c41980074f82f41a47401ce6063079901824071881f6a079801dfa067f0015080016f90e0965a31b06596906c1074dc1c61070bc1cf53f91287b900a31030429018667e07be42407631080419f106062b001f2c462075901be8079f9ff818240097543041f6332b6b106dd41b710a000db9530419ec079c0c8c2e548201101df10d9652805bc3ea59524100025948c1673075afea590641001d2f07c802b81cb7694141e353ff069941bbf079d41a6b7f57fb34db81d69067b4dbc1dc9079a41e650679419b7066ac1a25078071fc02e5084100b9625041be15defdef42e594e01074d15981b01e81ac00749c3b68420116500a51020403694541001d27071c42981bb7079b5fcc1bcfdc1caf31fbc1c2b06cfc7f4343d37b37a534078dc1a7d3f1669501c2544ae1ce190a817fe5f836e3407ab76300ca415042f000748c2881cab388078a4fcc1a392775c1a23073fc5078cc193b))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41dfa77c3fc079f01e3c074b194a442c100a9103041d7809ac97997a449c1f26738067c8ff92bc0079e41d650a10628c1c3f065a43f03ac187b075d44803b01c3b5eb5f9073b44cdab404e8ea9f65b0404e64bf01394fac04e300eda860404e03aa001db500dca730400769403fb58c1012f488c0076b878c0076bca94007690037259c1001da23a1001dab36b001da0378001da9176001f3c00ba74604007cf98f80077940261d041001f76009764304007dc0029d51c1001f6e00a754304007d9002618cc1001f6a00a753704007db53dc0075e0ee8007caca84007cb98ac007da0025d84c1003c8183906ea457ad075edeadebc1c2307ae41bf5072f41a2d068a419ef07aa42f01c270ab081dad72f3af0aa077bc1831073ac80e10638c2c8a0b33e5074b40075c81f630f1060e01c2207ae01a280bb6ec060f81ce40c19ee070981cbc07aa0183a06ea89a047ac075e9ea9eb82e95c41a683b10b90673b2081d2c0b207c0b15ac0e0003c0183d070841eb70689c1ce300b964504256f0650b8068a9ea0183606fc82e850be063802bcf887003b81bff07ad41835060ec1c7307a07560184707aa41a29068941ce16e6072fc02e551c1075a9ff81d280b811a882e54c2010b527a536420a05fe81de800183106fb52c09d8ef42e4150c82010a900c0e807449b072cc4077fdc9402a59581 (cond (Nat.blt j 29) 0x100732020419b8532640b059e99dda941eef67801570c43543600a9643058f9da4507dbc02a5914153d06ef06662265066c8577e4a90096546040255094153e6f8478071917f01e785a76e807bb819b200180b067ec1a2773e0618c1deb061cc07c6592941e7c060f0183a531068981f6a0c18ee063a36a590e4163863d6e52606f5066b404dd344060e81a2207cf81a2407da05079e94bc1836060e01e6877247e53a62947f542931b054f54c9498199b91bcf23aa56816e8075f16d0196201a44a078ddeedee43b21ca010688019fe07fcc1e78079a01f6407ce989989d3e723aa5a816ef5357c02c1f2400b07c940341f7b00d07df0035100762020402d000752020402c1f2000b079f40281e80241e80241f2200907c9c0241e7c008079f401c1eea00607bec0141ffa00407fec00c1ffd00207ffc0163071d018b0062a81f2a0767fc101de073b069e8025908c14f95f007bcc1b7b4fa09dfc1e7f126725072fc0081dbe161062a01d1fe81c7207ca1ce41a784f807bc81b7a4f95ef062b97857e41aa0724001cdfe45801c7107c9c18a7062a418ad073941d6906fdc1bf97ef4c1bc1efb4f70f45ee07bc42941b39084a57801a7f128723072fc2c8491ced18d2ac2ec1d7b0a812b6b1069e43a1acc00727f806e4f607bc01b2007ff41ef45ed07be84fc18a606fd9fe81de8071c01f26 0x57893edcf030658019f4874d31b04c002881c81d81b5f99a981f3447b47c062b02fd3c418b007d981f3072b6f36f52a05b7301d7c06580b95ac0ae9bf000710a10a90a3062701f37067fd5481eb107bec1b1f95a941f3347a47b062ac2f82f7f99486414ef062b802a5d1810c1f2fb8e654a04ad8193a07d881f2c7270dbbcb8400a50780a06fb6f5630601f33067f4a906070bc1d75081f2b1019ed6e82a76e66e12a8001f01b1f81d298ca817246ec6ee279001a81f41f9be2a53586c10788dca81be94f00649c86ac6bb10006800a9633041d71064d58a41e31001c42cc2c81c2806799aebf58c4241fe6310905f901e346302b6d653109041c2701ae36950c641060e418fd001ac1c01801ea007ba9b7b4674441bfc4bf0a2a0019040c1720742961b041efc064a850c0381925606f5de1b99a90007406c06e07206f0707b067007bf8707c8988819ec6e9d65410904a0618c9f89fcdfdbd81df50778dad5ab5acd9f9ae00681f2607bd818ee1f80095412040250c8417206e5066e1b9005c1bc19c1a81adead9ac1ef90075320041efc070e803b6918100ed646041df800ed641059f9db9aad7e419e36b06e0f654109059d41dba0736a400ea9440404190606c18cb43943a4af187319e598d9a1db958ca07dd05061a8187c077d01d62652d41b05ac4183306fcc1eb9079fdcec1ef5)) (cond (Nat.blt j 31) 0x54e1d77e7a9068a56f1cc58801ea307fcc19a706adc18f5001d26062f1ea1df400b70e75360698c40a2c81f350b8432805ead0c9d46c107bd41d7f002fc3903b439c2d02bc294197c533068f81f7a7e37e25ed123dc652190419f7071bc4ac197f2d9b02774070ec1c336620c1f231418b7079001d1fd5fb01b7807c882e0c8201da9741904c9d04281002b82f82dc3803902e439c3841fc1c6a0a92e552d0065205041cb10f268c005320705dc51e80194c041062cc18af2ee2ef07cd41efb3ef766075f41e337e6071a47065dc021d09c10087425061d358ec107f99984276e7eb07b7e20029c2ec2e9da01e61636a54d61b041f6c07906889dbddb8193a7f96f863b6e907da1c8dc81bf800a50a976a062a41ee507d8c1f2309d981e3f0687bd07efc1a77002902d02ddda418a807b901f2e07f7f852376a5f5729320a0419b5633002882e82d42c92ad2b018bc0ef0ee4c1cc1f54841b41f6807d981a30066068c8e073c018a6da97209076a5cc641a97d63b041d25fd652190594b4c6c17fd079b4186b069dc1fb70c287807cecbb1bf9b06dad09cc428176900284187f0f30659f6a5d0e416f07bc6ee0b954280432550a010798802e595014ae5bb4ec1002b82941d42b42a01801f3b0660688d906895cb51f91fc18af4f4062cc1c790ba0ed8728041efe07ad18dd5101f30064a01926 (cond (Nat.blt j 32) 0x10a2907081ebe073f01d343bf068f81baa281a7a0a0b01f2e33d063c83003b428e8341f6b06f95807eac407cb41d3b0ccf01cb56ea069e418f1fd653190400ef2c28290a0941ba706af41db93b57e707fb41eab003e81fa807ef8a0097425045076dcecc1feb072c4edc282306aec00f80a1f81fa607ef081320fd6528041867061cc1eb70fec84804186e0c1f7007c99d2594a81076ccebc1fe7072b4ecc1fff06adc00f70e40a2fc407d881bbc3e1325ce8107e841d3106306406af61325ca8107ff1ebccc41caa0676bf0a0069b800e10fa0f40f14ea4eb0bc060d460a0c4282506b8418fd12e12d072081f3f63307c8418e506106406af41861062bc1eb1003ac3903c03803e53a53a850a0901ae0063f04b44b01ab47f80bb060d01af80b10a0a01ba2071f019a82f753f066b1707ff88f0306e99fb9fec8f5c9bf590424107abc183f003dc3c56677541ffc37706080182187ca54a041e77062d400ec0f50bc0ad066914ec63d7c9b858d02066a1372c07fe9e91d981a3c67d003ac2ec538407bec2d8bc8182f07de41f3962d0c23715d8062cddf019f707e5b607fd400ea0e30ba0be0f310d0c1efa0ab066894d028a35355f00b5060b938d3914e5ea9bb81dea068e01a2a5bd67b62107fd1be01ab8066a018f6003a42e43883b03c8330207be41f630aa066854cc28a25345ef4e24e3 0x43d41eeffe6431905dd42590ca017a1772776004a04dc4cc4f04ed0067d01ce2061d81a1b07ef9ea9eac1eb07b56ee0618c1d7c101eec07ad8a7657640049c4d84e819c40ed652804c07ec11061d193819f253a2c1fe206f90286e3c292517e07ef1ed02e9eb8a981861077e003b5914173b73a7a7078dc573e07bbc012f13312412a137281fae061c819173019f0538241fe0072f82e594a0107ee472a37ac067ac3fdcdae5bb52c10c1ee67b07387aa7377a4078d003b50d4173a07bac012012f133134061b8181307edaa57506c1653d41b05ce9da9cede801eac003f44b04a1d20186b405067a54c40255080107ee01bba0a19050a3ec5d01fb2072e82c038800fb12a1341331266c60e607efc30679c1c82839061a4e07ec41d37063fc1f5e901d3927b072e42859534c6c1004c83e44c590a3d01fb707ddc1bf1064183e81af70a1d8283307385bd880c96528041bb4501aa40ca652804b7e407cdc0194c941401dba0759038509d8428136407eec1eb10b3070dc1e8012312c0ff0f4501f7206fb0286407ec98e14a018621c1faa32b4fd194803072b81cbc072f8ef028320a0b81fba07ef17be1f298e813a9068bcef81bbd06be493e007b8cefc18b1003c81fb00a3b524fb6efda65109041bad35ef81f31427510a041dba003bc3f828ea3c1f6d06f9da07eb4183d0096520041fa4)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x4391c942761061d90c828b006db01b740b0436064a81f3c005ac5c45d8690e10c2c193719da01cd5d01d270b9643805676387ca64a0428ad06da4017716816c070062d82a01ec1ffe2d0c02862da95309041aeb0a0e5d9028692e60a0ddce46fc1e63079d41f2773c0c186307fc41b3b0a2ac1d310a0b41af5760060bdea019fb7e6005985d45e41b818b40a607907ff097630a1a1ce81cf02e50a0d86f97b419fa101e6207c9aa5f552c1a94d51b041fee7f2005f05c858c5a462e20a5a41d90420177506a062c02881d41ff873f0a191cd81cec5e900a9653042e0287f56a064b6e5bb56c1067d82e590a01424004f85a45901981f959dc073e01a2a006542704a06b9cb0670ca64280769950641da65439069974c6c1a65d41b0699750ec109df419ff581e695ddc01f21004f05841efada64109054073c4007406fc8287c701a201ac0a5801ffa0a4060fc1fa4075c019380a50618c2983e8016216b13c13313813913e1660734418a106607fa5e0065327043f4a89d981ff807fd81ff4180190c8c106afdde9d92e5bf52c13ff50c82417b1a97d43b041cf207ee1dedd8de99d91de41ef2004b44f05844cc4e01b5817a179061ec1815067e5585207fa41ce72c1fe34c1fb72881c61b1073c5f89ff40194c441078c9df9dbc22dba01ce80f10ee004e84f84ac187906b79673f07fb41fe1 (cond (Nat.blt j 35) 0x10741f10781fe1f406ab5cf419f94c8d01a7d23f06ea41a790a78801d0c801061b55e028aa079812e88d819e0b7da54a0553694e810678802950cc106ab41b6b078cc8d41b80150c8012054c906d831b61ca8136862ca41a058b29468164006f1e87340a6e41830004310206dd368ec106cb0182007af01dfe690007941b0181e3c1e770079078c1ac62272c1d7a4403190d41101d7b061b2994c4241531a60b0419e107ccc01bf0671e01e6b7d964a048881d75301a7b72b0679c1ae113b954a63b07ea550e41077d40298c541fa631090441c193133e006e46b81846e81a76726069981d6a16806a801df207cd3b68c4241b7da64a06df699681641a30b04a7f001cdc63109040298c44106ad41ea912f954da3b0401b06097f907cecda93f18bdfacb0fc97280403f25941531a10b04994b075999528c6c10b951080419ae06ab81de4fc63109055298c6810101150e986c1066a81e3a006b8e7b77f411fbe9950c641943a61b0419a7078dc02c1f2e23b00da314065528c6c100eda35043f41f3f0728c01a71dcb428b4542da1b051f81f290031f70031b900317307aa00081d7500207d98017c1a617316d576062ec2b428028230750e40a2ad034bb10d429730a19c706bc46064e4e0948418351690688cf432005fc5ec5b069450740e30a2a818ba0ac07f0a088e8cf2eb0a0b10941fec 0x123822823a26123e0a3e01a7e06999a9e597692c13e92f1062c0197d066846d15ac19b962a3f20719c296b064d8fec28ed06287d943a04fcc1a6a002d08c42e0894306fa41f2507c85df53ec18c2c8029504c10a3901ef43e5069e81a62002d88b82d1f50c0a59c1bf90d682a541a053e01efe002c08b48b08e82d08a82c8a0a5941c210a5a41ce306ae4296d07ad41ae9779068d41dbd06f06f942961078e42b819ff0739c1c6d0a1b470619c407edcf99ac402908541070e003690801069ec193c002b48b48b82c48a88c01ce426d06f88293e3a5776068c8e9d90b686c1069e4447a5e657507aec1cbe99042413ab065f8022d2242310ae068bc1ef937e83c952a0419746aa53e07ec019ecc54da1b0400a722b0a922a22422e0ab5090a1e01ae0770068b01981bbc7b120183e07bd13b960a516552986c137a07ad4197106c06d53b3a9fa65419041ba4065e02a220a2f0ff6553686c107eacfd8eb43072dc59400a72200a1d1db029f1072e81ba40a88028ba164327540a04596dd3686c1074c81fa807ac0fcc1a000a21fc0a43550f68ac10a1c01aa41402a550410da5438041dac066abf5504241007e01fc1ab4764081b7a0a2c818fb3ef141881f6a007dc1f87d8891d8c19ff37df64321905f068c81ea807da10ca986c1541a60b041da6063dea57d92c10a2b4193d87da43a045cc0)) (cond (Nat.blt j 37) 0x5f941aa11c292d5f3b7d954a0428ec06ba82a7036b06097e9508241542a31b055d403ea5541068a41f6b07ffc19e35ad66c57d964da3b041c705fc0a6b1cec027326700db74304400d754105ef41ae306a8c8ec2a6936406be5442600da54105d001af70617c2933442009c89ac9889ec3d4b0c1f322b606af01ab806b987bc1c622a9066e029a6079e0cb0cbc70d96538045a81921065fc1879064c4f94506fa400f3279260270248d8f079e01dac964a41b0402a504c16ae184064b81be606ed80250c54107abc1ab71ea066ccc9fea590e41165061d0026a23b2743fb0718c297f063ed30c9653804bf0c901e24066c029201e76ed008e43b09909c88bc1e6d2aa06abc1a39079bc1fbb077cca8041e60699c02382642680eb26327122e1c1e70079b2dd7692c10ad2f307c9c1ea907ee470768c1baf20d077f4aa01a3707da41e6d077c41cf506ce49f9946902c1077e078c30a98828fc1a6327510a04006ef87209062e4023323f2630e623e26c448a4f0a48c02995041079a81e6606b982a367aa061e0cc42a0b2ee07c881ea407ed003b6914106ea402a50cc107fd01df600d43150452a0068bc1b31079941ced077c49d829771bc064f828f506ee61f698e81653a41b058c6902c1062c4023a22b2643eb069a41c332ed2f5965a43b04296e077d019a00a3c94ca906c10a3bc6d9af00 (cond (Nat.blt j 38) 0x4036550c10b60ed9538041f69068b44842d801392b62e30aa9d606d881a0b181aaa06dd8194198182206af81c6e0a7a88dc2a25068804062072a850a7b830f20d54328042f818ef0b642c00ad04dcb842aa50662350a88f21f552c10729c29eb201c6b0a79c18818dffc1abb067f5ffa542190520f42f50e806cf8036950c106a941b710043215041d50c60109643180439c38dad002950d410ea004bcab04ccaacae4c0ee6de71fe01ab40719029e006cd02a7d0b20be078f81eea06990607990222d2e707ac01b6c66b26f0ad0dac8394400aacaa84c9a75b7f706acc2f41ee9141e630698c1b330b10a9f080a79c9070bc407aac1b6506fe7d950c641f65310904388012f2a72a8201c2a06cd15c976987f406ac01ee600a9533041e3f07ea41b7b078f42a7806fbc1f6107fec3c01b990e946c1631a50b0418ed0049ca904a44ac1b2c0aa06cd81c2e0b6068f01f3e101c3c0a6e02a75074e81d3e57766307a901b3e00a88a8c4a8293d0aa8c2a740b507cf41dbf4954dfbc1aab00a9513041a3a06ca82a01e34081b2e078981e601e607d907a01b6226500a849f09d4ab84a104d10a9e41af33c28f5242cc1ff507cec1ebf962a50b06592946c1964a53b041c7a6260a6dbd50c8641432a51b04c9d90681a96f54b042934067907ec1ab80a900a803f09e44809fca8c9f01c310a6b482c9 0x419780068551654a00a1d019b6874da3b0403244cbd45fcbe0becbf0bf81822141b2a060c030aafc1a7e06af81b200a8e02a340a8c01fa0076a81d38074915a5ad5df01faa0a288588747566457247b069b8032348bd8bd05f8bdcbe8becbf41ea7060bc3add0a01060802abd069f01930dc64109041ea706d86df65968106ae81afc96da43a0430a8bc2a2b076941d33073fd591ac1ddc1fa50a1f44f71769928146f63e56c475069a002f02fe0da4328041ea2067cc29aa071c83fc3ec9c43f81a3a005d8bcc72ee079fc1fb307cd42cc1b2b0e04780ba4108042e90ca010a2941e7f064a41b3d073e42a25067c03e029a7071bc02e01730aacc3081ae04a10b907ec01f320b600afc42ef17236c2b506bf46f41b3537b001ba606e801f4010cc800cccc0082ab4005a4b982ab7071f81d429fa07807606612806dc8ca5b581aba06e9850043217057603f9bad90f1b550a810f912100598ba8b8c5a82ab406306dbc1d584c1ab706e8c1c81cc182f071ec18700a7dc54b312d07dd401652e92e8074342a7d00d8543042ab206106db56441ab506e841c79061b829f51390b85438044a6542090419f64afb8ea65a04bd801642bd06f202aae741b6948d06ac41b7d1350ed5438042a7500dc543041a81ac1fe50075436061f550e810a5cc19b0143ec182506b841cf90a7c438819bc77f0ba))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1076d42a7b06cfc2ac29e90a7e4015081c13a607fa14d01f6e742a61b05529842815a55a60a389d298c6810a9942a61074f41df500d6315041c2200cd06e01a090a68dbc4294a10607f8fb698864107da150e98ac1071cc2a73067cd68401b333b7344fc654a32b05dd42a3b072ec2a71073fd6c81c2b067c4033932036e06310297e6ec732141b3c06cb81d20073f80321c8812ac0a98c2a390a6941a75065bc19a907ac7da65a042d9bcc2962071f01838067b81c606f20679018b000cb4ca4cd8190bf427314fb060274142a3b36b0669d3dc5cc1b3906cac1922073f4aa82a61069cdd91bc8df401af3343250633281ad7c1f3406180015080810a6e52060c42aee06cbc1aad15c4be64a0c5c4406dcc80a98d0076f719368ac1006b01801fb70a1dc1e391327a000cc0c90cc5f1ab076f81f306c182e06cb002a551c1615181be11c183b0a6d44885dd3e81a7d07fe5df8a90b874da1b0401d0c501066c428ab13d0abfd3d81ca52650a6ec48c03206c69d2dc1b3206ca1717fa954109043f41ff577a07ec41be5079cc5a41c73077b44066ec19af0a2a52942afd6344ab072841db50a6e498c484032a64bf4bf8cad5060a01bbcb7d865a052d01ead060d480ab901aa306c9429af07abc193706da491c60688029b7071fc316700a6545043d43069d89f401a207eb41f3312713e (cond (Nat.blt j 41) 0x10a3edfbdfd5eddff41862077d41e2100632020418f60aad01b647f9071f001f637337537c3793632ba0a784021d08012954d40a78838829aa07de8406d89f841e3a0aac818347210fa06ae01abc2ef6a607980376506c88ed61f654e81071fc2a27063cc1f2b12d7ee00dbd9e59d01f28075982a7a007c8de0dbcdccad829bd092401f7706cedce56e41dfb068d01e395e507b941ae10a9e45074e4600d9ccf87c4db4dc862b344f07dd81b3a4785effa653290594e842c17365b60aab02aa00a3c81abe0a1f01a30074e03b65d201972da1b0403710a037233907f3621ec30a2c29f93b50a884c900150c8410a7f81a20142cc3bc3c0283a06ab8b941b01c300a7d969c68dfd16c82068941ebe077d01e327aa0a3b801ea742a10b04aec28ec873da1b0401e733b33433d1c507db02a720a9b81e22101d6a070a828ba962a30b0594a8c2c1074e01dee06cc8036a33a3631e436733136107da41d2f06cbc2aac2be0a7e4400a65420402a595c10a5ddbe12ddefc1aa90a0c428e56730709da9c1ae1067fd4d9ac41d6d7ae5b572906ac4033707433a32e1e136036433e0714d4b057bc4829ac6fa760281b6c0671761031a4528fa65429046b54b96dc2a6b0a99d4c41aaf0a0bc28e3077ec1aa70708d9c41d635346a500cd41c8cb0cec6fccf117ba201b6a0a1b01bd00a6a9be05d02e10c601 0x4332b06eb01fe23381213694e81072e56061e01f230aadc03b43b5063802af706bc81b7a075e82ab633f7670a6f01b6400e988bc8b8eac1f3d073e4ff41ba506ea428395a50a3e57e1cca986c15f80a2802a6007bf020aae02ab4079a01db0071d800bf07bfd7a01a661e52fe002fc8acc071901cf807be01cec0a489ffc1fe2068943695060100ebc2f02f4e84a229079c0ff81de600b8436044432761b050ca586c107bec29f10a7b4b8c1c3f07bcc6941a3c7fa07cc4698d881b3700e84e88e98eac62250a2c8f8c2aba0aad81e30075c95e01ba806de01b7400a9543042aec075b41e372fe6020699429ef2e8070f418360aabc1b3573c00e9088ce8029b05a5ca986c106bc4282d5f506df4008fb002203a10b307e941b690600a8b429ed7890aaac1a3a0e867800fa65504292209d997981c3806bb81e660a8a829ea32f3d2073e132b7075a0183f0aac000b11fe3a437d3a137b36b37a79c742a2b1c2aa90e612306b95abc1ae12f8068e19d829216f10a6cc29eb07e8c1b6b7ea0c183e0798c2aaf0a7a41d7387d954a059f81b2a76d00e88da4decdfc7f02c02bc1fa106da5c69b0a8a450aa9c3904841ae36ad06afc3b610a012f5068d59cc28fe0a7a03a1000a5323041ff70a6bc2ab7068bcac8183907b84d953a042a2406c987769007e0db82acdb0d94d6165c29e50e507df43)) (cond (Nat.blt j 43) 0x1066cc5ac1fa407091bc42aa016d1f506cc0d9c006d3f23ec1203b9965a54b042a3842a061f4bf0d941db806cb82afcfa9650905ecbea594e41a96f95b041f7f0a9f7e54c86413a7074e01a7c164432650b04599ba80142009903e0fa81901bef06fc45e18ac18e7066d82c01db1076bc2af50abac2a6b06885df01a3b069e41b750c0258c541481d300a9b802623e83af62b0a1b41bbd33c3f606c9428717a47a3074b5e941a7f065841a75003d4988984ee4f983d01ea8642afe069d8be41d3a5c2a6c0c036a550107fdc1b7113377b07dc4de01e7b1310a9cc1a7a33207cbc03b70f30f23e53e423f07a997069d150a9a8bdc1d380abf01f2a3fd0ada41f663818b60a7c0a07cc8dbc1a790a7b0af4733906c881b3216406dd01ff8fa6510905de57e8369952013750da532807e94c42410a1982a6c32d973a61b0400ec2393be07c901f2c069ccadc1fae7ca081d24317d58c07c4dc4cac2a6c07ca003a523833f071dc1fe90a4ac1bb3651a30b0400e90ea3b33bc3a32363ac079f4e069acc0a9845062b4fd4bb81d2f0abcc2ae10aaf41e3f07684187e5a906ea41cbf5ee0abf8cc0233d071d41fe70a4a41bb107200eeceb48d4ec96a01da006ea02afd32f079f0fcc1f642028a800da6550589d8ac03698d8106c881e6e071d989c1db66f80039533b823237f3f12ea0abbc029950c1 (cond (Nat.blt j 44) 0x10020a9d80090c0dbc04292a9502a84f50bcfd82ab4066bc610029505810a2ed6e836950a01062e4187b3a107dd10ec1b6a0a2d9fa1fbdfb81b370122a613a20300da51405907ce81bb6072e018793e10061ca9108502a21383cff02af30065415041faa07da1d9c2ab0581ffc6ae07ce00369850100da5200418756e300d542504ebc1c6b07ea40082801f660030abac020fa8fc4182c0070c029c40c100627900da714040109e4036a45010022760a5e400763e22753fb3ed12944a88b07fb82ab2110cc1be207af01ff26b80a5890a428be36f071801f7e0c2aa007d89b881869641a50b0403f03e02733f908f0a0c02aba06f81ad8296c0738028a60a2b8a801fec42e060fcce01fa80a8f82afe0abe81eb807aa818bb0acc1af81cf600fbcfc49c8fe0fd4efce060f82a77066e850a9f42a3d0a007adc2b2f09ee9280186c72f06cd41b390a384db1c8c1cb707af41b717e2061a028a7077f42af962e061ec2aa70749418b1065c41fc6ac2aa500fb8fdcfb4ef8fc09c4fd09f840a9f03430060f42a3c07ad82b2e0a9d819b907e981fa80abe02aa4076f01dfc077921f294e817af73206cdc28bf72106dbdf81cfc2aa573877c43006df4026f3e33bc0a4f028a21690c1de207e902af6001bcf884889b8eecfd040a8ec9ec30a4ec28a10a0945a0029944c1074b81de206a882afe16a 0x100308607da800d1c060689400ce0a7f00141e5cc0018bb5cc00181c01e3f0050c1e3200507606900406fb00101d01900102b6e0042e60a0fc0101c1ea4011c07fe400c1981fa80020acc4006d06a2e106446617464900a951605c00a951104287606fc06c81fa80c6c020adf1fe8fdc1efa0abc81af907ee0ec4006a2be062510fc60726836350a3dc1c2d07dc42e01aff0adbc2a6b0789c5010a81a4af45c1343e141c5900da654058cc28f5070ae596946c107db81db406bf4dcc2a680b5972a51b042b6b0788c042f3cae41910fd0b509828ec2418781c1efe6fb0add8612596842c10608139828f306dec29274e83b2073f41aaa063842aed0838819b7062e81d3d001881ffe062f02aea062dc00b742c305a4184e43c2b6061d41efb36e0a67fd07afc1daf0a3941af00e846a32f427530a04ebc1f72073e82924010a9f3059c029945416f5061c92a00259454132b07aec1aec00ac5c4273fe24590ab90c428e406fe9dd4af8036994010c19270746680a98428bb062b41f3b67932e06ba81fa30acdc1df5077dc1e3372a610a041a3807c9029b60194342ae3fb10616148aec1ad1b1dc828e10cea01c290a2e41f39677437510a041f018f707a900111801f828bb))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2476]
      cases h 9 10 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,true)],[(1400,false)],[(2476,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100eba8404034036ea10101100eb9840400f500ea9840400f300ca98004012000ca9770400f400eb8740400e00f200ba8730400be0f000ba8710400a500c98710400a30ec00b98730400a10ea00b987104012600edc64040000007f040372d981003b4032a5941003ac032a58c101100da8610403c032a194100d00ba861040340366194101300da765040580325d94101400a97650400a200c87650400a007d00a876504007e06400987650400b500ca9550400b300ca95304007b07500a875504008b001e01c802a1d4c1001d990098755040088001cd600987530400a400b76540400a200a76540400a000976540400b500edc4404007f00ca94504006e00a984204007100b874404006f00b87420406c02a1d1c100000007c1009874304064021d91c1017008764504060021d5141001a401d951810019c01d951010019401d9508100198032a4d4101500a98320406002e1cd0101600b8732040000009f0402a1cd4100000003c1008763704000000bf04021d4dc101200765360404001d94d010000000fc100a98220401002e1c9010000002bc100b87220401801d949810040076524040000002f0401d9488100000033c100ca913040400248400100e0052102040300148400100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 0x1008cc3aa61201009d03b71d201004843b6dd201008c83ee1d201008c03ae1d201009b03b719201008cc2dd95201005989a03b72ce01009983b728e01008842ea60e01009883b71ce01008883ee1ce01008803ae1ce01008f03b718e01008e83b714e01008842dd94e01007e02e1d0e01007f41d950e01007bc2ea60a01002fc3b6dca01007c03ee1ca01007b83ae1ca01008a83b718a01007c431d94a01007bc2dd94a01007982e1d0a01007ac1d950a01003cc2e9cca01007802e1cca01007941d94ca01006f03ae1c601007e03b718601006fc2dd94601006d82e1d0601006ec1d950601006c82e1cc601006dc1d94c601006b82e1c8601006b03ae1c201006a82e1d0201006bc1d950201006982e1cc201006ac1d94c201006882e1c82010069c1d948201005f82e1c42010068c1d944201006d42e084201006cc2dc84201006c421c84201006bc25884201006b41d884201006ac1d484201006a4194842010069c2d08420100694210842010068c1d0842010068419084201005fc2cc84201005f428c84201005ec20c84201005e41cc84201005dc18c84201005d414c84201005cc10c8420100500fecb404007017200edcb404006e17000edcb204016e00edca404016c00edc9604016a00edc9404016800edc9204013200dca9304016400edc8404016200edc820404403eea10100f) (cond (Nat.blt j 3) 0x1003c7fb65064100dd772a50641003b7fb59064100aef26190641004932d95064100ade6195064100397fb64c64100da7b2a4c64100d9f72a4c641002fffb58c64100cb4c9ea1d4c64100cacbba61d4c641003d32d94c641002dffb50c641002d7fb64864100ce7b2a4864100cdf72a4864100be72a1c8641002b7fb58864100cc72a588641009df2a1886410029ffb54864100bd4ae261d48641002fb2d948641009c661948641001fffb50864100ac261d08641001effb4c864100bff2a4c864100aaa61cc864100996618c864100b8e1d4c8641001c7fb6a424100bd772a5824100ae8adf2a1d824100bc772a54241001a7fb65024100bb772a5024100abf2a1d024100acc9da61d5024100187fb64c24100b9772a4c24101dfed53090406ffb50c24100aff72a48241017fed620904057fb54824100a8c99a61d48241011fed42090403ffb64424100acf72a4424100b932ea44241009fed61090401ffb544241005fed41090400ffb4c4241006e4aec3fb72e0100ae43b72a20100adc3b726201009c83faa6201009c03b6a6201006bcac43b72de01006883fae9e0100ab43b725e01006903fae5e0100aa43b721e01009a43fae1e0100216a009984cc3b6e1e0100990680372e1e01005f8a803b72da01005f09f83b72d601005e89f03b72d201009e83b725201009e03b721201 (cond (Nat.blt j 4) 0x1011cd0db7261d64100887fb6996410129772a59641012db2ea59641007effb6a5241011fff72a5241007dffb699241011ef72a59241011810f72a1d9241011df72a55241010fd0e76a1d5241010f50df2a1d5241007affb5952410128b2e995241011b72a595241007fb2e19524100ec72a19524100ec726195241006fffb6a4e410118ff72a4e410118772a58e41010ff72a54e410109f721d4e4101094fff6a1d4e410108cff72a1d4e41006c7fb594e41010d72a594e410079b2e194e4100de72a194e41010bf72a50e4100fc72a1d0e4100697fb590e41006f32e190e4100dbf2a190e41005fffb550e4100dcf2a150e4100ddb26150e4100fa4eb261d50e41006cb2d950e41005d7fb6a4a41005cffb698a4100fdf72a58a4100ef0ee72a1d8a4100fcf72a54a4100d93b29d4a4100ee4ecf6a1d4a4100edcec72a1d4a4100cd726194a4100fa772a50a4100eaf2a1d0a41004fffb590a41004f7fb550a4100f8772a4ca4100e8f2a1cca4100dab261cca41004d7fb58ca4100e80d9a61d8ca41004c7fb54ca4100dfcd8a61d4ca4100d8261d0ca41004affb6a464100ebffb2a464100eb7f72a464100eaf72a5864100dc0db76a1d864100e9f72a5464100dbcda76a1d464100db4d9f2a1d4641003effb59464100dff2a594641004c32e19464100b8f6a19464100b872a194641 0x61ce54ac1016955a21d650ac10159a1ce50ac1016855921d64cac10158a1e594a81015821e58ca81014fa1e54ca81014f21e50ca81016a90dd94a81016af2a7586c1016a72a7546c10169f2a7506c1016972a74c6c100cceea74c6c1015a15961daa46c1015a558e1d6a46c101396196a46c1014fe1d2a46c101386192a46c10139e152a46c1014e61cea46c10138e14ea46c1014d61caa46c1012de18aa46c1012f614aa46c1014be1ca8c6c1014b61ea4c681014ae1e98c681014a61e94c681013c21d2586c1013ba1ce586c1012d214e586c1013aa1ca586c1012c214a586c10128e192546c10128618a546c1013fd38a1d6506c1011f6196506c1012fa1ca506c1011e618a506c1013d12ea1da4c6c1013d52e21d64c6c1011ce18a4c6c1012d21e594681012ca1e58c681012c21e50c681013f90dd94681013f109d94681013e8c9d94681012fe1e950281012f61ea44281013852921d6442c1011aa14a442c1014912821e48428101489d24842810148152484281013f9ce484281013f18e484281013e94e4842810139109d94281013d90dc84281013d10d484281008effb6a5a41012fff72a5a41008dffb6a5641012effb2a5641012e7f72a5641010abf729d641010b52d7b2a5d641010ad2cf72a5d641011eff721d641011e51cff2a1d641011dd1c7b2a1d641011d51bf72a1d641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x40663854a93b0406b5874a53b040637864a53b0406b187a963a0406af87a953a0406ad87a653a0406ab87a943a0406a987a643a0406a787a543a0406ab66e875963b04066c874963b040632854963b0406a2668876953b040666874953b040621864953b04067f662875943b0405fd865943b04063e879653a04063c879643a04063a879543a04066fa87d52b04042db73c92b040634987c52b040669a87c42b040667a87c32b04046eb3ca82a040438b4ca72a04046ab3ca72a040434b4c972a040432b4c872a04042ab8ca62a04042eb4ca62a040460b3ca62a04042ab4c962a040428b4c862a04043ab3c862a040424b4ca52a040436b3ca52a0403fab8c952a0403feb4c852a040430b3c852a04042eb3c752a0403e3b7c652a0403f6b4c652a040428b3c652a040426b3c942a0403bbb7c642a040422b3c642a0403e6b8c542a0403b5b7c542a0403e8b4c832a0403e6b4c532a0405f55ef875a92b040571865a92b0405eb874a92b0405e9873a92b04056b863a92b0405eb5e5875a62b0405e3874a62b0405e1873a62b0405bf873a52b0405bd873a42b0405bb87a952a0405b987a652a0405b787a942a0405b587a642a0405b387a542a0405b187a932a0405af87a632a04053c75a632a0405ab87a532a0405af572875962b040570874962b04056e873962b04056c874952b04056a (cond (Nat.blt j 7) 0x1ca9dc4b0400609f2a7592c101fa6a1f592c1001823ca9d54b0407e5a87d54b0405b0b8da54a0407e1a87c94b040060bae9b252c100182cba5c94b0405acb65c94b0407bf875c64b0400609aea7152c101ed6a1f152c101df261f152c1015c6df299281015bedf295281015b6df215281015aedf19528101eb1ea61daa52c101eb5e9e1d6a52c101ca6196a52c101ea5e8e1d6992c101e861ea5928101dfe1ea5528101df61e99528101e85d921d6592c101df1d8a1da552c101d821e59528101ec72a7b4ec101ebf2a764ec1014f6e9764ec101eaf2a758ec101ea72a754ec101e9f2a750ec101da6a1f50ec1014d2e3694e81014cae3594e810148edd328ec1014cad9324ec1014cad5324ec101cf6a1f18ec101eaae9718ec1014b2d5318ec101e9aea714ec101cd6a1f14ec101bf261f14ec101e82e9b14ec1013bedd314ec1013fad9314ec101deaea710ec101ca6a1f10ec101ddae9b10ec101dd2e9710ec1013d2d9710ec1013dad32a0e81013d2d329ce81013cad321ce81013aae3298e81012e6df298e81013b2d3298e81013aad3258e81012cedf218e810139ad3218e81012bedf294e810138ad3294e81012aedf194e81012e2e3290e810129edf290e8101296df250e81012cae3150e8101b91b861daa4ec101b95afe1d6a4ec101986196a4ec101aee1d2a4ec1018f6192a4ec1 0x6a5fb5ac10018f0c87ed6b040063b818eba87ed6b040063b018b2987ed6b040063a818e7a87ec6b040064d6ebb71a81001933b9edc6a040064c6a7b71a8100192fb8edc6a040064b41861a8edc6a040064ac186198edc6a040064a6dfb71a81001927062ea1fb71a810018b887eda6a040062da1fb65a810018edca9dc6b04067bba9dc6b040060ef29f71ac100183ea97dc6b040062b018a9a87dc6b040062a81870987dc6b040062a321f69ac1001831ca7d96b0400629321f65ac10018a2061fea1f65ac10018a0061f6a1f25ac10018b7ca9fd5b04062fedaf95b04062ded8f95b04062bed6f95b040629edfca5a040062b72a7b56c101ffb29fb56c101ff329f996c10018bba9edc5a040062e6e3b716810018b7b7edc5a040062d4186b87edc5a040062ce1bb7168100186787eda5a040061961fb59681001879ca9dc5b040627ba9dc5b040060fc1839a87dc5b040623ba6dc5b040060ef21f656c1001839060cea1f656c100186dca9d65b0407beca7d65b040060cf21f596c1001831060aea1f596c100182f7f2987d65b040060b61f69968100182b06096a1f256c1017cae1b256c100182706086a1f196c1016fedf299681016f6df2196810018217fb87a965a040060d72a7f52c1016b7b6be52c1016afb5be52c1016a7b57e52c100182dca9ed4b040060fea7b71281001829)) (cond (Nat.blt j 9) 0x5eedbc87b001d08001dc5432905c91eee197b52c1965ed4b05fb8fe96a0400fe5ea060f7259486417e4061d819aa0feb728043800371914117749ee94ec021cc94126e262061accdc53219041d90ca017e9c965309055fc014c400155c996c64ed3b0401702c3d14ea58f14ac1964c52b065cf14ac1974c52b041863060e5efdee49906e3710c8641dc54219041d50ca017b8dc6543904006191ca4c06b7a6721356dc182a1670a700dc65505a7f919892a5bb56c17fc6e76f500dc52304037144c12f9982c51b0419717fb0018f21c5856c4182454037194c1060f5c88506477f564009865104f9c2e194a01065b5e86e3fb1a817f66c95f906f28b7b02e930d39bc400feca88056adff82fc4dc4ed4fc3fb28e01060ddbf13b8f343fb2620100dc65104c00ec9650490a9652804ef819657ef49dd54c65d31b057c419c2ea5ce01739652a05e98aff7194c641c65ed3b041d4c42016e4004bd5fdfc82cc03725941dc6521905f804a403725541dc965190772594e41dc965490725bb56c177d7776aac53d52b0715354ac11f21727797614663b60608404bfba9ed6b057814aa0a5946812afa3c982a05dd5fcd18806b7edafd9b040064efb2bf66c100196dbaedc9a0406b1edafd6b040064d72a7f5ac101ab7b6be5ac101aafb63e5ac100192fca9ed6b040061ff29fb5ac10018a2 (cond (Nat.blt j 10) 0x43fadce01165dc64219060e990a812729bb56c11a687ed54a06dff29a81276543d92b043edd4a01d95432905bcedfb656810018e6063a9dc7b550ca41a63d52b0729b552c10fca6380400639deb02c18e98c96d07a85b818ad062ac2bc18f37e17ae7a40ee58290196a1f0495402dd40724c03258cc140187c2c29019718b506c1072341e4182b0610a56ac76a0ab0ac06ec6ed54a046060902063881a01a81822235005a96a97ab25cc8641d5432190418370712b0074070778060e42d72594c6410325950641066075410805dc80060a989c18a06ed7a91271251210feb74805b74b862a0428019a16c18a85b317b229074060b000a23743766e40a17b3062e5df83801d82ea5920100c9641044f82ea58a0100c9623058a0187b1be060064e02ea5d2010ba96380418bf00fec9405de57f418766e31b557f77f070400371894179af80370c84100dc421043a8f4092aa63027e0629dec96321905bb419c182643d865ed3b04282a57b4ec10670720ba95480419c1cae1bb4ec100c954105fedeb5d218ca81062061d8012e5fa061b52060adeec01cc844106290a7e45ff1f5061d0c6e17e634e06c3c0060fc4b17e0186b41fcd7c018696b61a86f20629419b9060e5fad10076200043bc188037188c1c62d31b05c942f403fa61010fe862804a7f600763200538b18f50ac1061f325d0ca41 0x402ea550196542090550a586c1542910b04182e2a800a96150400065427048ed652190594b646c10754208046a8a88bf17642910b047a41823019809a9ce550a81d6542190402579d3dc1924013e13b92a1ba9af1fd1df0bc09f0bd990a482c1654921b042d41aba001a6c0658070096541058e20ea54a8111ddc025084c10095213053c41932001a67839642a058bc9cc1dc193a47f4a74a5064c03fa18e01061f41cc6e0683a652a07729952410a0b8fca6a0698f50ac112b7a00ec0365948641da652190594a506c11b20fca65805ca729b652c1005c48cd8b40064ec2064bdc151a007f5061e924ef41aac7cc5bc1922fe652190403fb59410019376846f26a622c4bad6543290419262e5642951b057c8ae8006a8c19346e341fdc91e7064b972bb3c1a550e58ac100d9625049cad965a051b91b25950c6417019202b91a1da642190729b656c10fca64804006498192c1e31e10fca74804318036a48c17519db5805b600a97420418b6061a15e5d0ea4ac1730001926069d5ad4ab41d0c42016950e486c172d72b543a92b072bb656810fca548040663067d818fc6a9063e018fa064816d43f2a0e0100edca0077190ca410076430041d90c2010b764380401950cc1060e55e0031951012a72a172f0f15b5068c418b083a962a0418bd009621305bfd0cd0c419f80fe87380418e5)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x4893abf72681001a255ba0659419fd064f41b2706d8019eb065d418e2127ebfca8a05b842fc4b84c4ea44bedfaa5a8123faa486410f50be53d065d819f260ea5ef7aa7f56c10edfd54219044bc4e805b4064fc1937068dc193506c84196f00feba50418bf12b13ab7ed96a06dfb29a811003f2a0812803faa18112600da86d4196dfec654905bc48dc7803faa0e01b8fea6a042c6a0f10ac1a65ec4b07fb10864100036595415a6064c41961068c418ae0f3062c1ab82b03ecddb729946410acdc962190658b546c1d9642190419a906584192fb7ec96a0418a10fbd954219043f29b255281fd5432907b27f56c1015c93f9da0186a7f242e00932030594e486c11bb06cd802419ac2f2bb65a81652931b041adeedee4186f429ca6d93b058b194a442c107532080401d48001632910b0419735340001d4c9015664227fe001eb658c8641965d32b0419a05317f9ca6ed3b0401ac3fd7b1529310a05ca4c42814ff065a8026a1e82aaca7d53b05af41831065980061b19982cc03f2a10163d0b3066c019ae066b019aa066a01dc1d818f20750fca7380402a5cc81061781ae7065d8197475edd3ad3a419600ba0fc873804197d27287eda4a042e8be580a954380512720747bafe642190694f58ac1a43d62b043f294e010fca43807297992c1dca4219042e950e0173a542a05ce908281 (cond (Nat.blt j 13) 0x49f25d30c6c10fea848042bc2e108201fec31090612994a81a65ec3b0400669c1b6823f36c2ec06e1e7001821069e11ecc9cdfddb41a6e067c0fbcf8c30819f24c8ed82394f93b5008e5e338424001937065b819ee3ed7b1069b01bb70698818af32537d733765241aba40a1ff2cc2019f0066f88e1c7418df33d33f06022e4210fe87280498cd9b2590c64106c5eb483aea5a01175065a3aff72a81065063b64dc3b0490eb6428040064c0196706ec01a3b062a003fb68c106ac803b6a1810ed862804036e19c12fa76076a19d988e48b88248b0a06580eb65dc4b07aff69a810eb6528040066fcec9c901a75064c0bd9cf019bd31d9b25950e417610e86528048cc8a003aa5901b8ea96a043a994a0106681195fac1a62c9432190488bf10c86410ea943806997712c1da9fc4b04d0019b43b3777068c9be41a6a06494bacd8cd9dcac1abd066d819a43eb1fe542c31b0725508641fc54219047fea5b716c132d32b0ea954804aa8f8b6a7f16c1382e990a0125ef81a35c543219047b1dd72990c6410e86428044d3a3f69a81a64dc3b07a3f71a81fdc310904006cd4196b160ebfda8a040068c57981971068954e01a29067a7faa596413b5c9642190482272ae276063b8a0ed9838047d82e190a01983c52b05c9dff7f7148241066bc1d9042012e5c95410904ec001e81e4065f3f7195241 0x10b8654804ffb1950ca41da9fc6b042dd50e010be06eaccf4006afc19ae06ba418740689c1afb3783f07b82c70619828c2fc03772e67a506bd819b10618c1ab63ef3f306da48c65321907254c8641068a3f14c8641081a23067cd5915f15881866382c01b80068a0dccb884066a419b37a106bc819ad3653ef06c981b2233132d2f3182e594e012bb0ba953804183f2290ad069801ac1a818630019a63ec06298ad48d653219049dd2e41be6068f819fe72b06bf818af2ef0b865380419f732cc98321907719442410b8320804c9d4428101ddc1ae80668c182d06a98183506aa0da4f95ebdfa41b3b542dd4ca01121068dc1b7a4bc309b3299486412b700c652304fa0ce0cabf7148641333321063b43faa5e010eba97804d0630ea65480419a806690884031950c1b8ea65a04be9d2e58a81301aa6349c89cc2e150a017f4001a2e7e53b97bd27c2019b4065d440689819bc06c2fb7e12a8849652a0509d4c68106a800060986068a52b9ee83cced9e801b2c060b10881aa11c9b48068949bb29950e4126efdc5439041a3abf71a810018220075320041a244a93b127a06899edcb9ded43b8cd4eb5decb8c40609cff41a7c4003715141067ff710c82412672687cbbc9e8073e1e57ba271065c8eb9ec81b70068ac19fb066c419af06b84bc0acbf7194e41dc65309049ec7d828909d4c281)) (cond (Nat.blt j 15) 0x44d84c84b4043830be4206cccbcc18a806beccb1ba01a734a42bb069d4182406cb418b6069ac1b6b06cad0f863350699404372cbe0bc818a706be8caceec1821063c41b06070c81aaa069a8c9d5068177606da77195064132b063c41b82a59520106f33106e069860e594a81010c862ed0677e62f3062881af53267e4068f4ed818364fe4f62be06a9cca4c85ae90e02e594a01322071801a76dc63109041ae906d9c1b6332c069be0a58c68132db96ed3b04be819e201efc1b30067ac187d06bc0ec50a5fdc1ba332006891206c981f41aa0525341a72068c1ae418a306be032b50ab675fda9539052b83a01a7b0782e40e10e25a20e500b068b818a106bd81a705e35e5067d4187b401ec1a7e060bc5a01b247bd06cb819e93a1068c01aee42b7f506e85acd0c52d4c37d58d06d6793670affdc421907f70c864136a5b70ec15b66b2c64320907298c86412be54ba63a0695370ec10eb542807aff69681001871181c41a744f906095e06edc1a76060b4e94bd1d06be819bb06899ecc1b24066fc1ae44217eb3633b92e428aa7f19486414262c1f4187606baf19508641066060ecadf190c86412b45aca96dc4b0403a02ef066d819e03603667ae06bfc19ba3723743fc7e6281af706bc4187c068bc88c1b3306cbccf803faa1013392ff26527c068d81871467201827c96532907f194ca41 (cond (Nat.blt j 16) 0x106bc14ddbac1ba06ed06d89b6b706eb9d06c821f699281642a91b05aec500eda9504186e3b2067e01a3a52a071072c64d91b0419068c1b3006c801aee541a90b047001c4036a59c106b851c8eda6a04ad4e06942d001b81ce206db41af7060b8182c43c06ea41a3c2b4a62d51b04e001b81abd073801b6b06dbc6efa5508641f9542190581b3068c9de1dd9a899e0037214414310ed8738061f69528142d0c2f2e3b69a81548068b0006ad81cb906d901aeec86e95b0721b656c10ec873805c87ca54a04a9c9e6dfb69a810689a98b646c1001801cb206cf418342e42a2066881b7772c06addac81b6706dc5ad01b290074302041aac06ab81b6a67d73ba92a041b716b406dcc0194c94106cb01ce100532000402ea59010ba652804688025944c1fdc651907197646c1c65d41b0419284f40a628406b841aaf1a3543910b045f019fb067e5cc6e3b65a810a7013c65d94b044066981a20943d42b054e5042812c193403197b52c147a21398cb828403c1ab400eca84045a2e3b29a810ec8638049b8ca7aff72281dc865190404733650ba943807f650c2410047ea00306da800c19f8003067d40081b770018ab0628dfb5fadfa50ecefc1afe06bf0f32f2f62fc00dc961041aa5101b3506cbc1b2d6ea062e01a75070dc1a6d062c12981b6d06c94af41a77060984bc03b659410bd261081829 0x13614ea0ba002fd5dc1b68006542505952a4ec15770b7542804ec93f802194881d94321907e50c8641008532006997652c10a8d65f94b041f18a803f71941101cf2068ce0caa46c10eb732804197d074002c81b630620bb065f1952a46c1002c82d0f401d2406ebc18a63362f4067d01b3906fa41be506f8c1bbd77e7287260756f006ca41b2172406ee4a0a70a906f187b82a0bd8ec4306cf478f721952410a900256e1fd0654b8442a000b10af1e3061bd1c429c79f21f552c1002b42bc1cff06ea818a13312ef067bc1be477906c91bfc1bb406ef9c841b7606f06ee1bac1cc1d0cbcadca801b381fa56b068d590e542c11cbf419621e400ed9550729bf56c11e31bd002a41bb406f80187d06f07032b06ea856af2b327c2f006c8819f5063f4036548c12f9643952b042e990e01002941981b78074ac1bbc7712b806bf01bb06e3073dc1ba2061e4ca4b9c19e706ed81a1be43b594a0100dc65705456128b069a5eb5abc0372184100ed865058106cb71be56c106be7e550c641001f9f06dc41cf006dec18723222e0067801baf0613c5181a640ee06ed5da81af553c6f006e95bc81b6706006bac1ba96bc06ecc1881b6d0748818c4a62d41b041ac1b2806bd950aa46c13c007b07906e981ced06de1c06db8186f2ff2bd066f41bac78c0ba951804025440c1068fde8da941bb0765))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x59071ac0133064ec1bac1c19a74fb0fa101da5070c01c34065175bb6968107d0f2a52d91b041c68071881c3c7af7fd59cdc1bfa0f33e03a206ae42b0298012e130067e0182000eda6404036994c100ed655041a2506be41c20001cec12c06e9d506791aa01b7506eccc06ebc1b7d4b000ca62204c00a86270402a18dc100a832104777c070e41d124c1cf728c8641068ac19f906bb419f33b67c1801aa567100dc86504206dfd30616a862006d94e943f805bd65ba94a0508c7b928baff71a8106ca4012112200dca65041b7200ca632041ba500dc765041b6a06e9928c037259c1074f01d3706db40321cc8130d851ed2e4ff03d419e9063dc18bd396d4eb01c3406dd9fa4ccbe550ca410eb7438056a772be56c1003d83e41d81b7400983210419b0063b02f82fd0841b6106dfc1d819e0ca506c1832951b0419fa067a03c4598e942ea54201541b6e954321904a074d41d3206e8c0214c881008632204186e3c8e93f0206ae073819be198f800f10ef061b48e5fad8caa46c16d8d83b6a0e012c1a71166651a90b0400ed0eb06df01d2606acc19b5732910b041e88298c800e90eb66706dc81bba074981a67581ab1066dc19b3061bc02544041832910b05006ef01d8c82010b73208041d0c82010b4320804eb7654c864122c069898a17c99998c3698c864106c881cc2883b21d201 (cond (Nat.blt j 19) 0x44f033a02a823f13606ff81ba306294c071d14fdefcbc64d53b04017912a072881c7e060d437a506ee8fe84ac5cc2e94dc017a17c068801a6c075805841c2114df41ca1071f4183474ba92a041bb8092068ec75650f047b2ad2e93f82e5005e81dea071d41bff77c12a06d91590ad03b2992013f610aac5539005d819b07382732a1238dca64390699354ec1068dbf54c824153f535169ebfca6a041b78001b6316f171072804e01de3071b81ab706265b681b3500fed9504b065e14e01901a68066c81d7f06fa419e4063b01c3b070857981bff06c99d16b6606fe0ba9328041a61064affa4c8641432951b058ca546c17803b699814340ba6328044aa993a4ec1ca6d53b05db032990a01071a8da801661645c1860071d518d5c997a07a23f5601c3d06f8c1c69065e8193e06ba0186e6e41611c2a01cedf5952810b7432805b981bed062f87a81dd94ea46c10053103058e9ad02dcc42011b7061946e01bf0017d9106ee50d06a17e02ba590c86410a5b7d865a0459403e591415a54a506fb21f590e810ed872804013a138076b01c37064b8ef8df01a7c1201213bc3c1881aa000d9623053dc03b659012418620ba9108040218c80106be8243356225dd0f948071842841d7106f94192e0665ec06313d06ebc2900133070d83f06061841f0193d4fd06eb83063c4694f93e54c8641 0x13a318183a0709ccd418cccd7c81afa009310304bb5d95d8d3d119b6994c641321071dc1b24532910b043f88ee98f64ac1726001cea0b7420804fad9b801e10a8073c01e33072f819b546542306c8c69c6a018bb063ac2ac1848c51c1628cb9c5eb3283eb06bcc024c41c10eda84805d8db842a91b04476007b66ada643190699364ec13e53ef06db9a2e727e646a41be2001db9071909c01935427510a0769944241006d46e119c8a01fc1ce7078a81cb5066b10f0fe81afa17e17f0ba9728041c3e072f81cba060a5f7e17f306fd81bf4150d82071a03d0bf8f84bc9eec1b7b177006d9fc81e28072cc1c3d0729454e17ba2f2338176a62d31b041b7906e94bc13859f7f65886417344f24b34b4006cc1cec181c64dca65390498bf6994e411a92b7dc86539056e92bff6550a411a54ed001ec3af69be56c15b72b3001dfe072a418b6070cc5ac2072cc1caf7fe51ed9fa01beb42b13c0eb5641a423c12d070f41e401a91ab0eda6480590ea46c1075843b69d201137132742a91b0550a4c6c1070bc1ab872872a64ba93a04ee0ac099c4f81c2606eac18adebfd96a041c7bfd9310905f9719364ec1006806841ac1df3071f818ab065d459d09508d0a01a110fe0ff072c0f8c1ae32ea070a01b29069cc1a27066ec1961009510005573e009653305d842e16070c3714c82416ae1403729841)) (cond (Nat.blt j 21) 0x1341935075981af7008b03cc1d3b084e52952eda881afe2270e0008ac1aa5078e019ff1f11f24b2073e93d07069d42ea50a01145ac5b1b893ff69950e410095420041e3b06ce949c18623ab1e1073ff728c4241072a019350089489819fa4ad4ef0096431041a6f0ba9408047a92a12983ac2d06846881d33079d81d2146606d98db41cab072bc1901bea06bc018f4009410104cc460779c1af506aa41a3d1eb065942e019637e10a5073d82e84f01cb4dca5109041bee4ea5ee7320a90a61e10790a800eca640590a946c10ec642804ca8b842906e02b41c255e10ae007f939c1ca9781be40e5079c01cfb067c92891801b604a5072949b92b4ee41d908201286f0607806cbc31c187337827313800b863405df86d41c3b0018376ad0eb42080403add101001cff073ec2803007dc1b2945dd5dcd4904c14893072a001f61f806b8802dd08814740619c1d2e070d01abf1ed1ea5ad134007d019e81ba1bb06ee85ec5f01ce733c4a33af2640bb0748c1e66073c51e10d81b36476071eff699464144186507b070c8c073d802d0c901060b9ce04c034710602f800c8652041aef007c019e41b61b706ed85dc5e01ce33380ba9528048fc18e3071d81cbe32b11db5dac6144a0024c4041329293ef6594c641071f801ec06bf9ad0dbc1bbc01d9c2ea4c20112306df06c65d93b041c7a007a01b2a (cond (Nat.blt j 22) 0x1167076bc1ef2075f41a745244e22662670ea527522076844c07f5e36422b06da01ab4069e01a3c070881bbe0b773627b0772f052f0b243800d9425041c31dc9521904c1601ab432a91b0478c3b590e011f7073d50c5b8b697e52c100d6541047a1cc89a597690e816e32a04f657800d86500418b2074a403b6154107499906a42c186ba94a041d6c10e728641a044e80271069adca41b3b065b41bf5068bc1aa71f01f1077f01da25671b5341d24160532a91b058d802950d4100dca5105d99ba9bf9f80b982e10ca0112c07e84da53a05fc01d71073dc2067a15b4196a00036e18416a61ec0ed8428043b61d201428651a061f694e8117b073dcafc02677e3074d802994d4112407e3e806289be18c6a42c1075a048909d8c6817e6073b40263068dc8a539d3953a84a83cc7807841d7222a075918072f0035950c1009654304037151c1069881c870054322054cc1cf06f506bbc1aa9009432005a529431a0419270608c3bc2190ca01072f54edcbae1bb52c106ddc023723a06c2aa42d0a4074a4010c854152b301e3306cf41aa3529410a054ca506c1dca4109041ce700532020594e906c176e7fa3b62fe533107b48aa99750ec167fed4320904023106cd41cb2070dc19790e0074a19d4186bfd431090719750ec1008b90848a5b985cd4b45d87f479c18680ec6528041cae070cc1d24 0x4fccea99987981cee00b90b98b9c1d6a00dca67042ea5c201071e41bf706df5ebc1afb0095301040254c0c10097301040258c441068c40254c84100d9534047ac1da8076310805916400dc957041abfdc531090590a4c6c10629ddfc4076431805faa19314ec137b3e41b7637072fc02b807bac2cb550c424100a431305cb002a50d8100ad15074dc5ec1de307c981db106aa14e13d81bf627a27b0768c1d6513606bb958c398306e80206f981a244373c61af001833256c8df58c46c41cb900abcac83915841d6300a6533041d340fb07c8c1dae0768019bb16f310cc6b03060c47196c0deff7294e4162e1ae072d802af074d98cc1db006f841ae50c1db612a074e86ac1af96ff073061d7710c42415ad7e862c378072d06b00063fc4d41cec52c2a500ab01d2f07bf81da9066d871a7072c01d3363007c80ce07e01d3d060b196ea4e815aa375629073a81cb1063f49a46a41db223006a941d367612a61ed57f3c7c41821dcaf94b0402a72a82a9639074b86ac1cf400ca732041e2f225074bd8b01d2b07be81da523306dc01abc06a801a64066c85c9ccaa46c10be73d2a22f743f00c8622041c6a1f2070e0684037244c1072a44074d82e94ca010609329764ec15a26210738818f5261076a88a01d2e1e55771c7a4b6e900a801b6a532c91b045b90073d1995fbd2009f4a801c7227e27f))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41db26af58a076f06b41b65093074c56a9aa41f2b62a065f5fa48078c8032932a074cc1f7c0789c1db16ae241dbb22a075ad7639076fca2c1c6c401e6164c963a044941b736af076b01a330a4224079c8fbcfc07065edf9c1e302b318fd98a10b1a9c1b793e6074bcdfeba93907aebf66c1b64d93b0419b2fd932190403247bc062901daf070d85fc007c8c1d625a22fb00c84c888881d633d8c41db700c96120402588441071886078ddac19329ce81076884068a41e42b81e89ac186d062a47e8037295415e6060b822a807894197007bf81d3d57d2f6010a0efd9ec7ec1d2300becbf07f01d3d2590ea4ac162a00c9642041ce0feba919041cff57853d67707be41f32065ac1e200818a7062ec1beb4244fc00be00254c8c113306ebc8c8187900bd81f68077cc1d7d077941df706ba8af15e82ea586015772bc537070dc6f01e240761f5074d99e40329908106c061071d0014c85c10053207041f3630806bd0d882f06fc1bf67a6156ec187600c8642047b02281941df8075e89ec1873072dc8b04b402f006ef07dc1fd93294e8100bb81af033e0b806fc8ba52987ec8d01d674a31ea00fdca5041bb907307c0eda5380402e82eb181abf56f52d070b55c95b57d1ebc2ad5e81d64071cc1bbd06dc41aab068b5cca546c117f170075e488d3b435b3563432950b05cfc187b00186c164 0x16a06746b21d2c10ac78c0372375373077a81a3f07aa81f7307e07f941e70077e9326007891a99400fc96004672e06ebbf6594e4167e3f706b079d81e745f0065e419ad962d31b041d6067c00fec6205ab43b2a12014aa4251bd00db0db4dada801f27381fbf079a81a77077901a3907a901f6d077d01e3c2ac00c8744045079bc19a8065d8196a065b069003b219414ed067bffb194e41676074e86e41ea3932d31b04196d5e8067d46d41b7d32800d981a6206b88fb8b06e9818e61af06df002a4c5c10c84208046a210a8c6c100d8cd901dbb068c01e7b077a41b7afdc9659041c2f063841a3d1c1d7800c8740041b2a075ed100f9655043063bc8b81df23f1f96531904197c3e60798c0079d81dee061fc1abb27bf96510904ed4007af0cf41f3d00ba746041db3068a02e90ca01fdca439041afc070981f380ec079c4032a100184ca73a0613258e8184a953a042c01de5068e823e62b70779c88c033506dac18b1076e8197174c652a0613194a81078d81d6c3e80f0dc7f96b0509cc4281f96310904032e32f07e841e2c63e22f077901d701c32994a0139b12a3c1b78071c1f91407995888406d901aee062c89c192a54e81741db8228074c42065fc1d6c6ab62c062b41dbe787e8032c06bb01bf8078cc1db52b17ea2ea2e123300ca8cac1f7d078a18e81de02cc071b41d6c0c49c1b75) (cond (Nat.blt j 26) 0x1074cd18c18f72f3327610a047c81ca60a11f800ed41fb3078b01aa116707bb028270a0a41aaf1c1e6446167012f06cc4de4b981ab148577376f771063cc1dcbc5bf50b05b040eda638047d87f212994e8100ec01d346f82e57e800ec01ee806cb5b8d4c365944241063e109cbb003b10a0841eac06ae41eb006aec1e26069ec1ee6077b81fea06acc193d2fa75b2ee0fc8748054d8f079b41e3f064f80254c4c113c27a2eaca6f95b053cc507abc6ec19e0067a019f6066d819b0063cb23b65681c8da53a0721be56c12ba76d6a81b3362075b4da40077fc1a7407afc9d44dc1d2407fe801d9080133106c8401d084c106a881aae0c865280436194a01079c723b65a816eb0073202044e46f84ec1d66766a65d91b047e003a0541ff2079f41aaa07df8d900194c9c1201ea2181fe33f842513c23d9653109046c836994a017bb06d73b6e3dca63190571be84a632a04037a37806bd01a7406ee018f8074b81bae519464c2c11bb547810b803783762b707be41def069901eaf07de01fea079d41dff0799c19b4066881976065e06c1a8fb23e5ac1353e419fb07ac1a8c7997d81cef0759c197b00d9323047881a2233506ea80374377375077b01a6107ab01db207dd42801fe7079c81dfc07ccddf5cc41bb12b200fd963041e2506e6a71e51a85f36736a13fa079e41e77065f019b0141d64 (cond (Nat.blt j 27) 0x10075432041fff2401d8c0810640c1d6e072a81a6e06ed89881d624e12a58e8106eb40079d41ffc07bf50dd482815f45f541eec1ac8fc03fa3f93fc06ba81ce4073a01de200a971404282607b8001d500816a006e881d3c069a01a6e069a8ef41ef907b8c01d4c08114183b3bf654910b05c0ba6538041e3a0c86548057b8e9003f53f2078d01f64079b01ce3071dc025d844106aa01ef311cb5bf59e9cca586c1743962b041f2900fb81e6807fbd6c01dbb0608dce584281437610a048c42e10c20184a973a0403ea3ee3ec07fa81e6306ae05f81e73072d01e2b07cec1e7507fb01e2d0f73b40f4072f99ac2072d81fd4a1a53400fac1f240a0f41ee806efc90ec074b41e72068f41feb07fa41e6266a06adcea81f2217d1c2065ed9079e88b5a981cbf7a96c03ea076c0737207af54c8aec032991817390fec848042c213194e8184ca63a042c47c0c9003e33e73e500a9514041daa36c07adc1bb800a961404025840c10ed06ae01caa07f801e3906ab85d01ef90799c283600c874204c801d8031d91c13b5072a83fb19201241e6e065b420a0941e70065bc7ed49cbe0bec19252fd0194e442c1187fc2073d47e11bd1d01e003bc07ee03462064e81cee06caa10a4c6c122247000edcee81ea907afc1ebd84a972a0419f553b6e5076a4006fd9dd87b10f9b941ebb076a019f46e4001eee 0x419f5061cc046346846646506c078b1107cdd9071f81bba067f81ff406ce81ea507ed41eef0a19028664bf409078d8a801b76064d2ea7b4ec1064b7f58c42416ea7660f77a8ec9fd6b05d0a442c1749532a055d53d81c7b6e01edfb25681dc9520904043c43e211074b1907bb41b76073801af207cf41c76067d81b2c074981e7d07b9c283c76b12e06de13cc2e14ca0111e9d7f01e27061bc1869529610a049fa12a54a81010f10e83b4b84a532a077294c641010d10dca071bc19ef5b07e3072e41aeb07cd9d9c1d2506dd5207da1d077f4025c40c107c9c1baa06ee01b24079cc1e755b00b85208041f22b8fc65a041afa06b9bf18c8641064d42e948201dca521906e3b2968177a075901dfa063f8ca58428106aec042c42e077d01bb0073d8283907bcd5079b418705a65d6a01efb101f6307afd6a802594d4107cb01d7f5a3472074fc99cf9819ab066a45c1895698329952015a70b106ae8042942b077c4283607bc12061b545a3073cc1e6a073bc707cf001d4c981005321306594c8641075e8b46d3e1001f3c4b35a30108d0910981af4073b8c072a1206af81eef0108d0942825079901f74073a4a12d6a4073b41deb0a0c01eea30186757d38025948c10053203041e66072a428ab3e2730081eec069dc19b1075955d81bb307bb80420422077a0186457a0a1981cea0a0b41e79))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x10a3c81f7f06eb01aac07b841ff1184d41eb762737d07fec1a7c06a8030ee06d99ca59468107d8804a247e1330a28828fc070f0186c2e22f9077b01e6c069ba9cb546c107d80047c47e4a007af41fed0a29c1ef53c1f270a2941d6606dc81b6e581b6a07ed52063806a45c0e3fc10032a10811302bf00c8640041d660be0e507cb5d9019a2242c42c81f6f1c1e68011e11ed33c18bd1a60a1e41e6107cd0284025d04410094103042e10420106da01eb707f9c407dad0801e6484a951a06ea7b56c1011cd1d4d0d4b0d981efc074f4287507ad01fe42418b71a017d6f44340a1f81eec1859c287306d8489c1fac07d901b69078ec1efe43d5bd0759d6c42c4581b074fdf94aa82b802a4c5011620af27e3b2011cc1e391c2c42c8b0a1f01eea101eb207f8818b516507bf001d908810a1c01f775276b706fb0806ef81da40a7067c02d9490046f471470241ef8074e4287107ac01fe01418b317c1796f04300a1e81ee8007643204588286e06cf08881b64078d828e707be5db418a2061f0d8f275946812632b1651910b054942f148c2c82cd4801da4011ad1b51a85073078cd807cf81b3b074d41eac07ef01ef60a1ac1d3b071841e81b3106efdd2594a8107ce5bc9e941d64078d8187e427610a05ca5842812ac4ff0b2011a5c07fd41d37064dca6529041f7907bdc19f80d4ca586c14b9 (cond (Nat.blt j 30) 0x41be410c8c1fe307a0a8073e01a78639075881b7407efc1c7807bfc1be61340a90a4077c81aeeb8eda5a042993a52d61b0418280b007aa004bd073d41a75079841f660a2ec1fe25725631ad531960b0404bb4b8101efa0a0a81f3207d901dad075841cf50639d28c1db3063f4025949817f37600e9749653a041e41ff052b012d92e01ef50a0941ef70a09c28e107cbc1a41f610a2e01fab07dbc1c320a4d01fbd07eed706e901fef070d01f675828b453d072b078c1a64181daa073c81c74ba9fd5b07faea564136b069d21254ca81fd5321905cccfb44e91cccf4db404b54b04b24b307e982931079cc292307ec028b107cf01c2d0a4cdc441fb80a4bd20a2bd4e01ca784a961a046cc1fb506bb828bb07ca418c1ef10a084691ebe12a58a810f984a651a041b7c07f9d32bf067b0fec1c280b84318041f6607bb1917a0750fb16c437181ee41ad14e8c246e2fa07d80fb17d9ae57a81ab3079cd1bc04ab4ac0f6439073888f01dec84a932a040364c941012b52a12a92ad2a77254424106b99e9c3c81fe12b906798fd42928079a828fa07e9c2926077d81e7642300d951105acc03b6550106ab019ee4683b946784c632a041cbbc63d91b041a2284a931a047a01db32bd23307d90186df9531090404a54a307be81f760a3fc0194854106db81fb906ff81f2f07cac1bfc07e9450a4801e62 0x5e8c05230a63660a0981b6f0a48429a30ac67c57c400365944107d859e46a21298c68167c0c182e701eebb8ed65a0550e41fe7c00a207cf81c250e3063cee3b65681c53d91b041ee10190c007e9028f90a0816c16847ac5f804fa07d070981f3933d0e207ff49e01b2e06ca1d7180be1f86404f90649c607c06fc4292407dc03e428f70a0c0282472a96543290610ea4ac106bcc3b5952010da6548044a0183b072a449cdb8707afc04f24f14f4741dc1bec07ccc286307dac28f2064d81de2075d81cac00a9617041fee06e9c0298854107fc450a0a4282307ff41bbe743a62b0610e98ac10ff06ea0da448ddd81fb9072901829077a048018fea72d61b041aeb013b93ad3b53c01930075c01ba207fb41d2606a981dbc0a1f1400a9650041c01be707d9028eb389fc4846e03ec29c1f7c56606fc515a40b32701418377ef4e242c0c2badfb596810aa0c04eb4ed075b41b7f07fa81ca507ca828eb76a1e95ff063ec182ffd652190404e74e64e90a3941d213c28e706c06f8c1f60289ec6d01db70fd0f707de01bed361258ca810063215041a7f1dfd0018c40c1075a01b7a07f941bf232907fa41afa0a00ae53f071f81ca007c941da407ac019b4ca5d63b05906bce4cb586c11c6b7eda5a0429c78721764ec1012fd2f938419070a2fc1bbb07ce10c9d46c12721ab076b83d03b81f6f)) (cond (Nat.blt j 32) 0x41ebf016b01eee016af72988641016a0cb005a7dc942190405a5dc932190405a407ca005a307cac05a207cb805a1dca540904057edc9540904057d07cc4057c07cd8057b07d84057a365015e372504241015db724c4241015dc1877015d889c05750eca83804056e061e805720eca828040570563001f3f76d015b0a9c056b46b015a8037298c1001f7500cba6104056400da96504007db4036e18c101588994056100dca5304053e00dc94504053f00ca84404053d0bf0028fa00a86470400a3e002a190c100292500976430400a490025d50c1014c81edf4fa0780b5070b81f710a2841fa907eec293007fc41fe35a500953110418af081bfd17d0a1a0b8c1f661fc17f16b46e6794fb67816c4fe46207bd4cec00b3079070b168c3101e7e741f6f72725bc019d3f40369948107bcc18711326a70026c310052d681cc293807e904b4292b0a0b01ce306ded9f85801e6f07fe07e01cbd014b0193a0720af07dac287b0a4d41fa30bd07ed4292a06fe07f828632be178060a41f6106da07e87d4598282f2a61b307eed2070c0052b074613cc02548441079b02b41c3600d965304193d073f41c230a4a41f6407da01fa00a49d94aa46c167ef965219041e3906a94f0682b91751291201215a007ed828f9b7da65a041964070a8186cdcaf96b04b3680790a0a01b39283078cc885983aff66281 (cond (Nat.blt j 33) 0x46a07881d390a1f829ae0a9a028b61f00a3a02a3d33111ad1299bd026f60069c5ac2a670a2d47bc287d0a6b4cc036b3065998a069028e72fb1e12aa33c074e8193d0a3944b4287b0a8f02b93f1de840a088a8dde4193efd9651904197b006fc4ad8808d828eb075806885a42a650a2cc7b4287b0a6accb828e52a80a1c42a3a071e0ca8293f1622e3006845a02a640a2c87b0287a0a6a8cb428e42f81be2a73390a3886902adddc4a93e4eac28700a4a82a3952a910a0596a44281077adbb8190c9e13294a81101960ca5ed3b042827018d9ea806357b7018d1fdc06337fa018d1d98063112d018c019bc018bc19e9018b94d4062d068b4062cca6dc5b04062a060d00629068d4062837f0189c1a7701898182101897297652c10188c1a750188b297592c1017ff257592c1017f81a74017f4186e017f1dcc05fb379017e81aea017e729b50ec1017e41bef017cc8f805f50739405f40739805f1076ac05f2076b005ef076b405f0076c005ef0778c05ec0779805ed0779c05ec077a805eb077b405ea7bd0179c1dfd017a01e200179c1e21017990d405e5078bc05e44700178f72950e410178372550e41016f41e3d016f81e60016f41e63016f01e6c016eb72550a41016e77294ca41016db7254ca41016cc1e7d016d01ea0016cc1ea1016c81ea4016c5be405b007ad005afdca64190405ad 0x41b659654219045f8187d0f506ce979c1ae213b067a8187b069896d81a60ecaf96b043fb21e0121fe1fdc1fb00a70a6ec28a8075f03d81c240b406cf801d440810a5c81db307ed4927a27b0a4c01c35563065d41c27062a42e150201062cc7894fff98c4241a54d63b041db2ca5e63b04329502010029aa0a6987072c41eb23b69681072a95a80075cf23594e81070a002994c810a498eb1bb959c320c82015e183a542a0429a0074072940074c81ce2061843a400c2dc1b31073941fe90e80a5f01861077f429720a4e81840082a76002a780a3e828b00a7807d06dcc1370a2987d828b20c1ab30802bc0c0283f06e01f419b94b107d9c1aa10091320a9c060a29c4d47c41d680d3942c01cbc0a5b459c51c31d442010020a5ac1ef6073912b81eec005941862066c41a294ad00512e0a9b00329d0010a2886c82a690a2902ae72f12ba32c0a0a43b41a2706f9d2ac19af164c7da65a0436994e016e0071fc9802972006bc7a42a710a2f499828a50a9985cc4e84e44d48060f44fdef0182617d068904e02e8306f91db018e5087e4282a7a10a8e028a96bf061a08fc297d002a650a2905c84e47060f01a231381e813e13717c00fda6505da818e35818241332381ad62c13b0b9074f828bb0a4a42a62437510a042dd442012750a8d01aa016c77d0a5e4282623b35d2a442810eca74804016c)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x41898a01b230b5060ec4e41c670f706e8569c19b9071ac18ed123066063e003b295012b516e0ec54280429640a3a41be1075bdbf7aff71681ebfd95a05a3bd001c0af41b829e706d0a6fc18b913106dd81ba07588c1afe1770aac818361340718818b7069f8c135062807dc0369940100d65450428a207b7f9baed96a0418327e263800ba654041d300ba54280429ecd6432190419ae0718018e20f851b063b4aac5914e028e006ee32bf65a816f3ebfca5a0400670e906dccad019429be0640a6d818b012806db46c01b77501878061e59857e81af5062b82060b090a1ec187700198acc19029bd0630a6d418ad069c81de21b01af062bc49c1b6c06dd935f906bd05b42a66067f89285b019e6060b04a81c34652921b044a839c1b711611680ec8728059c41dbc074f81d60074a01c64071a029ab0a794ab55d81cfc12f060b419a8fec5439041c3906ec4c0f100ec6500536ecfd9320904a8803ad958152d0a2d807cab1d0a6d9c0a6b818a6069ac1dbb1a91a8062a04801b6506dbcc5f206bb45982a3f067dc3b614a0100dc857042fc1b69061b8186f637069ac19f35bf0eda8280418221202818210a794b07ee828700a2c990b646c1443076b4015041c12c61ab01ac02938070f55ac197d070bf15364ec1241cee1ea0a5f695364ec182a541a040544e4a8930a6b120a6901db117e (cond (Nat.blt j 36) 0x419829201440a9ac29bf0a5f4296b079e81da8075c1106df02a2d5be00eba54045d819ef0eb5408041bf801a287e000a80620a98c4a81bb42f50a60a7fc29429f7063c45a41bae1f106ee01d418b9062e818ef06ad87c98ec1b361af068f98a81905b41d8186d00fec84041ff90a2ec20a8a02a260a8881d6b0a3064e83cc1af30749d79c00a62f30a40a7f428c29f51ef063bc59c1bac06ed81cd8e41b341f00740a8bc28fc12806ec818b7062e018ed061ac28ba061b028240600a3e9a806b0193b06ad06b41a3c62816a6611022d6e019ea071f01c01dc8e000acb029a476b327540a0400a32f00a10a7e828029f2063a81ab11ed1ec063b05901ba906ecc1c18d81b311aa068e58958f81a01ded061a459c1c7512506ebc1e01d7d1b20f90acf81ac29e806ac54d91b060a94c6815b00649018f90729c1c6b0a681d9dda000a00a3d0bb41f829f707d0a7bc7a818e916106e981bb006d63306cb838018e70e2705945f03b29ce010eca7280470a8bc1ff0fec92090440a7f8297c87c643a04872a540a041d750a6e00074f818a0072e829390e66e2b7eca5a04192d001e0b941d829ef0750a79c78818e113906df81ba806562b06c982e02b380a7944f82aba504f418bf0608ccbaed95a05988d0c29f8074edcee98a810a4d4192a6be001d4b881cc29ec0720a7906fc18be13606dec1ba5 0x1735327410a0659504241002ecca02e42a320b80a8a8192206ba4894192417c06f841beb0a866e06da47881a710a0062845fc1cad13d06f9c1cbb072fd7b419ff5e8072c419330a406eec193e075c42c8eb82a200a56c1c41bf7002e8c9c2e02a310b70a8a41e362242230648c5ec1be006fa829d9b41b681e10aae81a7207d062805f81ca807617f064844f01be61bd0ec852804507d06b97721502410756e57ab078c01db2076d01d7c072e01cbc0a7fc6a02a393215ea075c003b294812f81a20628019fb0a000ea65004292c070901d9d8168c1dc00b53220b30a8b02c82a24063f03dd71b11ff1fe063f85d81bbb06f942899a01b630f507117a0a4a466fd082a36075e418bb0acf869419697400b43210b20a8ac2c42a23063ec3d97587f41be40a1063f45d41bba061e85e01ca60a1d04d81be047e0a6cd9072d179819f8072a8192c7a7064dc02e195812f43a61ad6f0a54c93b042830076b04a029fb72a531a0400b02fd0ae0a89c2b429ff063e45c41bb606f801f598c1b3e1b6068c07e83c01876174072881b05d418f713206ef029a10a5bc2926076b21f150a81075cd4fec5409042a2f5e006d179067c8192606ff01931738741bc1dd5ed5f000ad12f06ee4be82ac2a240aa0a7f018f616e06ecc7d81bbd07a062f818bf6a766006cec6cc19620094203045d41872170068171)) (cond (Nat.blt j 38) 0x42a3d064dc6bc1bf206fd0193506bf018b41b22380096525041e3b079a48d81bfd0ba6a006dec7d07cc2aed06a8c1aa566f0b0100259084183a942a041de10a9a8d0a6f01ced1440a1a41cef5ba2c293f0a80af4400ea3370e80a98439c2a39064c41af8234233064cc6ac1bf006fe82dd9f41b781f106a819b07c02b2c063ec1e3806fb82986bc18b02056a5301cec0c88c1de2073b818650ae9c29bbeb8f96b05c9819fe0a19c1b2f5b824f0a6005d44cc1a2167d002aa672407b061881834072ec4c81a2067c00025081410abac2a660a9901da9065ec2b6e0a6904c028bffd9420904186f231065e000e33300e10a8e83802a32064a81af122d22c064b06901be906fcc2c19d81b711ea069e59947a418f407f1a8062a45941bef065e1af418f55ca0b1062a02a6c0a18428f70a4e42a460a9f829377430a9902a620a8f818ba0769c2fff2950241065d41d6206cb988800e132e0bf0a8e02f82a30064a01aef22b22a064a86881be706fc42b99d01b6f1e8069dd98c2981e2f0629c6941cb316306fb59f03066073857cc1a25072dc19397b4065901b252733b40aa0ab075dc32950a010a8944d818000ad9829be7a57360c4002f8cac2f02a350bb0a8b41e3a2282270649c5fc1be406fb82ad9c41b6c1e50aaf81a760a1064941aec069d19801e2c0a206ba82b42d19e440ad9429bd7a4 (cond (Nat.blt j 39) 0x42aab0043217042bf50aa812b82a720a7f01d50c2015621b8382b7c2211f31b517c00954130419fe2281d94e502c156d4f076506ab4182e5ba5b3072c81cb862a931a054aa4c2810eba528043b698a01155a82934007b100a8e82a2c0c29ea738652a041d280aaad59001ac382beb0a9d92902ae8732ba9ed4b042966a65d41b05bec2a6a075f5bfc2aa20095315041ef2074902a25000299514122d0ae8490af982a7119b8802a44101067c13f8bec0250c54162a941a041d23075dc2a200a9f0c9d9068100447a1bb00a941404bd819eb0a1e05060e1c9c03ae99010a5cd1d400fc17e070a0da43e82a730f90a9ac2e018e20659428be1e11e01bd073a81cee070881c203c7c86e0bd018e45a6067a4187a28b065fc2a391c015080c1064b429f6077cc19731bd068fc1ba9da654190427bd7230a6e41dbe1c2a7b0194ea4ac165a943a0418e02000f6246c86ccd8c3d02a6d0f30a994193f1b706ff028b80a2d819275a50e306fe01c267ab0eb6548041a75064f5bf998c296b003d0d843c82a6b0f10a98c193d1b5073d82c06e41db81c7a818bc0075202042a30062e46dc1ce557d065d82dd4820106fd8ba8187006fe019bf1ae1af0738028b40a2c801950981077a419691b3068d41b7f432910b041938062e59e8ce5ecc1cb20eb653805be1d9d8f42965003b8cec3b02a650eb 0x1062899ac1d1de4cac29e6005bc2bec0744ea0ab8040a2ec282507fb41bf90a9c02aa60a9a82a38237229225079e41d7f071f42ae6602278581aa86fa38c005b82ab17661f0071e819e11ee0730b0c02abb4e923418500a9626041e31075bc2aee671005b02be90714e71ee071e190ab8c627322c1f71b31f307eb82aaf748653a042aa20a9982a34763501928066f81c790c2062075b42aec66f005a82a690a8a41f360aca42ae93650a0b81c321be6ec0688001691eb071d419bc06e4e406a8881f61c1e61067b02c240a8e97cc2aae0aca20aa4c68136312d0a0b01c300059c1b140aaf82be41e9071cc9c0a06aac1aa000743200402590cc10a9907c460a9804074ddbc02071cc1d631d2f82a66005901d360690b0982ab11e6071c088c7b87906a019b7643951b058d419e60a9c82a645ed4f8541ce3618f801620674bd1e4071b88981cb84f862d5b6071c0010c80811eb1a56346330a98806f25a80621e807cc1da42a73002ab606412c62a065a888d7a57b81d2d06af01c610a3a41aba061e528418c013e0632c2ab50aeed2e42a7d079e8c240150c94100542070450c1c6a06781de088419e90b74308052c41c3701f1f97720a9f4207c998f82a39074f001ed0aae82ab4079941daf0af8829f873a77f004e089c1c2e0095403041a7a071945ec01366c1e72007543605d2194a81))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x60a98c681071a859c01a14c2c6b2760798c2af82770aff82982c630abb93f0aa92072bcc73273f066c81a6e141ae50c2b60082afc281df722407a7aa0a6fddd401a0489d8aa42bfd442c6a275079882af7072b8b73e069b4406b9020acfc1bc2953edfdc2a7f075f850768898488c1e56e9ea429a80aa856f8007ff42913e82b6a0a8f829f5076075f42b2073b101d6707684ac49dffaea524106b816e02882a7f062e01d28002893e0286972f5e5062dc894285e9939829f3005f02c277372a90a11fe072a15c018bd732731071b9ac1cd018b606cd030a9b429f20eb8328041ef3074fc2ae21e407895ba5ee8006da1e8dee41c30078921f690e810ab81abc1ef1001ca00b0e82ae50abe42af306f078981dee0a8dc2a350787be06d989c1edc1e2800d9413042d029b506c95ee81ae7005d81ed3c42aad0aa842a710a8fc9a01ee8064cddad985dec1c20064b48e8021951810759c36f20054321042af50abbdea01ac1e22077a82bfd0aab42a337a67ba06d881abb765777005cc8dc1d6527c0abe81aac6a0071bc1c7176d63b2a31b6067d81ba726d072fd39c18a5077082a640c1e6f01dedebd89c28f0002a620a79c1ee94bb0aae12f41e23660005c09e42c3a265078c82ae70754eb1f2071f08f88bc7e87d87c06d198419e30768198968180a9c42aa70a9ac1aa865706aa5bec1cf0 (cond (Nat.blt j 42) 0x10eb8628043ae192010eb8638041fa907dcc1f6d07d941f2d2782772742a9079e41d7f0769c1cbb7ab73c06bb02a7c432510b0400b6341b200aed42c2e0b1cc2afe52c0aaa02b703035e10a4b41cb9237069f89c88f48d48d02a81f6b0779c29ef202ab2082b320acb01e75281e27078b5ebde9400609d7a82aaf076b801af0adb82d01afe0ab982aaa0a9e05072f41fa90791002550d4127327d1ac0ac959e53ec9c82aaf07680272b06b9d49daec1da22a4072a819297a8006b4025509411aa0ac8d9dc9c01d7e065a42c42c6e0abe42aa30accc2b2d0ac9c1a31079c01e220b0d42ae57be7e82a207c981e287b80a8813c5ee9fd0aec1a607af064e001ab0b00b1b42af85260aa882afc22d072dc9a88fc8d48b08ace99f8c1f3d07ad59f429670a1bc2aeea9b862a042b210aaac0354c9411fc0a79419fc220225064901d7d07be41ae20c2b2a0ac901e6d73b862a041e24077f9e99ea800a86ab0aa981da9006982ac2c680abcd4848a01cb21ed26c22d079c02aa10a9bc2afd0658c1cb42653a1067e4286a063cc7e801a50b0882a948089c1cb15c2c6f27a0799c2afc14ab09948c0032995411eb1e922b07f982aa523c0aaec2a7f0a9b41d7c06d065841cb2272263067ddb079a01da0076982b250bd06af018f1079f01da8074802c3f0a9d41882ae90ad8c1a2737f631950b042867 0x10779030b2b42b3706881e8c1df2077d8506cd81a6a1bc069d44cd3949a05c801f10f6301ee50ab882bb056c0ea073dc1828ba6ed4b042cab0acd41d20067f8029948814e3271073ec4d070ada818660abb81df30064325041b32f9654390765950e4106e881bfa1a01b10eda5280441b61b5641930b0429ec007a43b8407af42ca40acb92f4bb81cf9067dc98c1e7d82a641a0771904241007943ad58510b19cc8c1cec26d0a1809b0ad4a9c9ec9c88c0025d00c1077e4d06cd0a0778c1ef50ad997fc2ae6653941b041b61085072802f4182a0e80ab9c18fe07ea81d6e5a70001d040010043103042b2207e9c02c1ce62a12fd266141dbe27507bc02b615fa0ab84394806cbc28342631a50b1e09b02c610a0e899c2ca20acb429fe23d09fa42ab106207be805fd7b300d4315041e30829431a042b220038444a81c2830073888fdcf89809f4be49882c3d2630b1f82b295370aacc2afb0b1942a7b7ba0adec2d420acec2b37067e01e325f57b00a7e800aae82c620a0bc1ce123e73d0b1809f01f6f2aa73507e9c18a1651940b0418a1002f82c7b0ac984072fc9e81f7323c23d2652f623f0b0e898029b95340a0dc1f6f077bd0142afc0aae82b780054100042c429f6097c81fa4076d82ab7002c790ac902aae0ace02b32079ed0078b41e337b57ab002ec2c780ac8c2c33481b25182ae9)) (cond (Nat.blt j 44) 0x1102c280030b0a400c8a81d60002072ec012d06368509e1ed1c02272c4b01881efb0ad901d37068d4928d07bdd3d93ecaa41d3306ef428736c03e590c1078a81b6af64320904022420a39f074d01c32075a190a6c01d50c6010088867480788849c1ef60abcc2be10b2f42b67074c81a307b3060e4307899506d997069e86d8244b9829a0077d07b01aa51634f52781a200884499c060e01ef50abc82be0074c45068bc7081e25501b65586d42cbc0ad99a2a3074b41aee1ec607ac2a230088040b1f4495b074c01a2e00a65240402990801101eee0adfc1dfe2a0077e8807bc82cb90ad8c18355612e0073b0aac4dc197c2f65b5078c81e206c29aa2ed06dec9d8307d0180c1dfd27f077e470b1944881ef10b2e02b62060d13c428710749c1d230a1a4bb0af8aa4789a078c42cb506de81857818c6502c1076881ec0120593bc20a1bc1d250610a19c2b7a77d068f401fa103fd507bb82cb50acfd3b8bfc1d2a0c2b7527407aa20a994681061c4183406b982a37007e02af70fd4d3b01d28061bc3185068e81c2606eb9de801f70fc481eeb0aba02bb64eb2fc0749d5c83c01cfd1c1ae4144061bc1c2506eb41ea57790adc81a390c2007d84e05c81f6446f2ec007d43e901d3a41d2507ba42ae60aed15c03b81cfb141ae2f965419041baa2b65950641070846e19524c6c1060a469829702b6 (cond (Nat.blt j 45) 0x127d06006d0b4d4b944076ac3063eccb41eff0af88007327c7c1b02d3422f2e4076a8bb43529631a0418f907bf42be001c06c06127a06d0662e2076a03b4306bf50bc1aa4063dc223007dd01dec0b4d47e82bbf001a41941809e5b06606b0672e10769c1aa3543961b041afb063d41dec064881ea4065acc983ed63109049a90a42b680abb428232260aef8707cbc0069276601a1b06e0660642be076901aa006a9d50e582c10043200041ea00659c1c2e3e52210ad942aea22207eabaff59681222fd632090715358ec101d0672704950627f20b3d41bb43c32be2232b8075f81a7a301aa10afbc2beb1a626c429610a04701b4c199d401881bb2342b2d0b0b42b6d7f00b3cc206fdcdb840c50678c9ec07130a5c429e306ab45b82bec0116de06338190f06206ec0b0adac1924739642a053a4aa0296ffd64219042be9070901aa636633247847b00e2818165c1eef06eb480aca02cf2064847f0ae01ee90cfecfdc193c06bf7217592c1062c0030a06eac6063fcfebf69486410aa8019bb3eb00a5d8402b640b3b018bc832961b05506582c1064a469c0191501f2e079f02be31f9432961b04abc1e63003481fee0070aed801c2bad00748c8c02c1d6e00a37600a23a079900288e41f3f00907cf00202ba200823607ef00349d8030ac802cac8028adc024ae8020b8c01cbb4018bec014ce00 0x10030828c2924003074b400c2881c6400307626e0023a90020c006b2a607d07506807e06fa97065074a01d6a0b4bc2ba50ad9428fe0b1941c60070bce90e99c6dd06ce81c3a2e5001d419c1f01b01f41c42d3d1c1b340065435041eb0242962070f8806ae75950c641fd6543904197506c941c36d6531090418fe077d4192b08cbc8dc1f7b077cc2d3c2210af9804e12390abd8006906f00632170418fc07ed02be30b4e40))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2476]
      cases h 9 10 12 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_case3Proof
