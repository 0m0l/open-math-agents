import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  h 1 2 3 = true ∧ h 10 12 13 = true →
  h 1 2 4 = true ∧ h 5 9 12 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  h 1 2 3 = true ∧ h 10 12 13 = true →
  ¬ (h 1 2 4 = true ∧ h 5 9 12 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  h 1 2 3 = true ∧ h 10 12 13 = true →
  ¬ (h 1 2 4 = true ∧ h 5 9 12 = true) →
  ¬ (h 1 2 4 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3
  by_cases c0 : g 1 2 4 = true ∧ g 5 9 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 c0
  by_cases c1 : g 1 2 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,true)],[(2765,true)],[(292,true)],[(1436,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004fc190c8601004f4150c8601002f4372982010049437254201004a02d0842010049829084201004901d08420100488190842010048015084201004b42cc84201004ac20c84201004a41cc842010049c18c842010049414c842010048c10c8420101a00fedb40400c03fb2d01002e9600edcb004007d00fdca404007b00edca40404003b6e901001dc0372e80100c00edb9404007300dca940402003b6e101002a80372e08100400edb76040000009f0403b6dd010028c0372dc810029803661cc10029002a61d410028802a61cc10028002a61c41001e40372d88101c00dca66040680372990101800dca620403c02a6194100d00a98610403402e5d94100b00a976104007500d876104007300b876504007100a876304006f068009876504006d06600987630407c0372d4810000002fc100dca5404006900ec95204006700dc95404006500dc95204006300dc95004006100cb9530407c032e544101d00ca9560406c032a54c101900ca9510405c03259541012008765504040021d94c100000023c100dcb42040100261d1c100000007c1009874504018021d91c10040087645040000000f04021d89c100000037c100c9524040100190848100000033c1006421004038020c848100c006321204028018c8401008005321204018010c8501004003210604000000af0400c84081 0x48d83b72d601007e43f729601007dc3b729601008fc3fb25601008f43f725601008ec3b725601006983b6e5601007b4372a5601006883b6e1601006803b6dd60100888372dd601005f03b6d96010078c37299601005e03fb6d201006fc3f729201006f43b729201005c83b6e9201007d0372e9201006dc372a5201005b03b6e1201006cc372a1201005a03b6dd201007a8372dd201006b43729d201005883b6d9201006a437299201004f83b6d5201007bc37255201004e83fb6ce01006843f728e01005fc3b728e01004d03b6e0e01006d8372dce01005e43729ce01005dc37298e01006fc37254e01005cc37290e01004a03b6d8a01005bc37298a01006a0372d4a01006d437254a01005a437298601006c437254601006d03ed08601006c82e908601006c02e508601006b82e108601006b02a108601006a826108601006a035d08601006982dd086010069029d086010068821d08601006802d908601005f829908601005f01d908601005e835508601005e02d508601005d821508601005d01d508601005c819508601005fc2e8c8601005f42e4c8601005ec2a4c8601005e42dcc8601005dc29cc8601005d421cc8601005cc2d8c8601005c4298c8601005bc1d8c8601005b42d4c8601005ac214c8601005a4194c86010059c2d0c860100594290c86010058c210c8601005841d0c8601) (cond (Nat.blt j 3) 0x4036da987439040324a986439040370369987643904036e367f98762904036c365b98762904036a363a987629040361a98752904036633f987652904033da9874290402f4a98642904036033998764290403379875429040335a9873290402eca986329040338331987632904032f987532904032d98743290402e49864329040330329987651904032e327987641904032c32598763190403239874319040321a9872190403262ff98762190402fd987521904032287652190403202f9a9876090402fe2f798765090402fc2f598763090402f398743090402aaa9862090402f62ef98762090402ed98752090402eb98732090402f02e998761090402a0986410904027e98631090402e3987210904027a986210904027f0fedca80402340fedba80402b60edcba80402790edca9804022e0edba980402b00dcba9804022a0fedb880402710fdca8804026f0edca880402240edb9880402a60dcb9880402690dca9880401fe0fedb780402a00edcb780402630fdca780402610edca780401f60edba780401bf0ecba780402760dcba780402390dca9780401ee0edb8780402700dcb8780402330dca8780401e80fedb6804026a0edcb6804022d0fdca6804022b0edca680401e00edba680402620dcba680402250dca9680401ba0edb76804023c0dcb7680401ff0dca7680401b40fedb58040 0x101296a32552810128edf25528101286db255281011fe9b255281011ce61e992c1011e11c61da612c1011d91be1da552c1010b6d3728e81011d6eb254e81011ce9b254e81011c6d3254e81011be93254e810118e61e98ec10118661e90ec1011990fe1da54ec1010f61d254ec100fd219254ec101181da150e81011869b254a81010fe93254a81010f613254a81010ee8f254a81010be61e98ac1010d10b61da54ac1010ae1d254ac1010a61ce54ac1010da56908681010d18e90868101186568c8681010fd928c868101098ffe1da486c100ff61d2486c100ed2192486c100fe61ce486c100ff9da10c68100ff1da14868101088fe9da10868101081ce10868100ff98e108681010add20c8681010a5920c868100fe14dd0868100e8218a542c100fb0f961da482c100df2192482c100dea18e482c100de2186482c100de3fb65da4100f8bfb61da4100f83f2a1da4100efb2ea1da4100ef0ed7b661da4100ee8ecfb261da4100ee0ec77261da4100ed8ebf6e61da4100ed0eb72e61da4100ec8eafaa61da4100ec0ea76a61da4100eb8e9f2a61da4100eb0e96ea61da4100cfb2a5d964100ea0e87e61d964100e98dffa61d964100e90df7661d964100e88def261d964100e80de6e61d964100df8ddea61d924100dd6a61d524100de8dce61d9524100de0dc6a61d8e4100dd8dbe61d94e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1483f71ce010fdc74805cf214a8174c853a040321d001985310904a849dc190c42014bea64c93b06614842410fba64804299486010e400b8539cafc486e9324ec1476985432907a550ca41bac854a07723a56c1014dfaff72a81014d6e3729e81014cd5ce63729e81014b325fe9ac1015db61fb1ac1015d2e1fb1ac10149b25fa9ac1015c21fb65a810148ae5f71ac1015b2e1f71ac1015a958e61f71ac1013f2e5f69ac10159ae1f69ac1013f6e7729a81013eee3729a81013e6df729a81013dd4fa1f729a81014f21f725a81014e94ce61f29ac1014e14c661ee9ac1014d94be61e9dac1013a25dba56c1011b5dbb2d681014cf63b25681014c75fb25681014bddbb25681012fa5db656c1014a21db656c1013e9db72d681012f6a7729681012eee3729681012e6df729681012de1f729681012d6db729681012cddb729681013eee3725681013e6a3725681013dedf725681013d69f725681013ce1f725681013c6db725681013be9b725681013b5db725681013aeea7256c1013a6ea3256c10139ee9f256c101396e9b256c10138ee1b256c101386a1b256c1012feddb256c1012f69db256c1012ed2e21db256c1012da1dae56c1012d21daa56c1012ae61e996c1012c12a61da616c10129e61f712c1012826372d2810118ee772928101185db729281010fed77292810129eeb255281 0x1ec85329055e02d0c8201fe9210906d35d4e81d7fe95a0773fa62810fd764805db72168100bb18a8b994a8c98bd8dd8de0a2cc34e0dc7648052c42ae931d4a810a236606e07000dccff403b725c127e3745744704323fe3f83ae3a062200ca9810400000fc1000004f0588cbbcafcabc6946845f45ed3acbdd48c3f6a1e0106d2fe06c5cb2e46eebfb5e81bafec7a075dba56c1c76e95b06eb5d928100c7642052903f719201a4c652a0771ba56c1002ad380ed8fa8fc1489f2ea1b24b4a6c754a069b2152810780085423042943f71da01bafdc7a041a41950c60129db210e81843921b05db150e8106cedc542904dbafdc5a04e00ce9580ce0fbafe98a0402ea1d010ba7638042e9d92010ba7608042e9d86010ba762804afca9c6848ac7c478d49d3bfb7248241064ed92109041d295324ac11f8a85d92b042e950e0100ba854040fe9532907fa550a411a217c17816a0ba43080529429d90e01436520a046cffa548241003f721e013a85b23743ae3e232452a3220fba878043ee9da0112012200a753204029d50810a7543804029d4d010a753180402a54d8100a8546051fd1ed0efb724ca41edc84290594330fba43804680029d0c0116fa4c873a06931d4e812e723a54c42410a73108046dfb7248641a43c92b053a4190c8201e95210904b38d0f100cf8bb93d0bb371fa56c1) (cond (Nat.blt j 7) 0x405306b83745b83b43a44e26bc42400ca7450403b29d4100a7640042e13dc2b41f04dd0e994a81b4c753a056d406b236a57a3a622c0704366352282340ac42062646c63f3fe5bc70e917a95b95b0181eb6c754a048847d479c4cedb71d281651f0f343a83ac3a0bd8ba0af0f983b42e98c2010ee183c29b150e81bafec5a06ebfa5681c54e92b041f003f646413a543c92b042d2db71528113bdcfe95a06db721281077c84e92b0406a433c56c3781fe2263f25f83f01f2badc87a043cc4d84cc2b806a233a56a37633e5a237e1a000ca767043fb29a010fec76804371d8601ca7e95b04aa42e9d4e0100a754406ebfa5e8153006bc74e92b0400723305603fc5fb1ee0b76438048cc025508c143036853000b6544046e7f7250a411aa53000a654404dddaac2dd886015aa57c3e05e63c6f07c10a99d07b10c86e95b04032a18c11f23bca76c94b054597eca542905389daa1528176a852a0402a18c810fb0f676a543a042ac2dd8c2010b7631804ac98e9486810a4ba5c92b0403b35b9000007f046b8788ff1990c81590d806f83fb21e013bb5bf6651b53e75e61b91e52ef751b4c9402dd908100b7644042dd9060100b8646053ad607800ba74604029d94c11b54e50feca7807293a4ac1ca6e95b072a3a56c1eca8429052b11e802990c4100a86400592a14e81eca432904992614c8241 (cond (Nat.blt j 8) 0x12aa0ee3ec6304b46b32a63bc12a47e6a447c67663a3f2ec864390592a54e8100a7642041b42dd902010edba7c86b040254c94116e3720691aa1600fe167070648521a041c6a1724ac10f70ba85380405a656c26a0b65438041ac6d86959ac04fa37c47c4a84f252e000005f04ef4edce9d785bed9ec7233245454ac7dc7d530e35f35b73f93f156d761d2816245e4a65432906a6150a412403a36775654fd3b95f9561187209013d0dd91d930fb3b83a237e5f86f66764fc0feca980403aa558122c5620dc985804653d985a64b07b298ca410b854380655298ec100de03fb6a60137966d3a95b33af67c46d4794ffeda642907b2990a411bf4fb1e71e500ea6550402dd8d010b11b15e15a50dc974804f98efad361ce810b87438057c2a5d0ca4100399388d910e99813d9bc10e02a5bb0ee0ea0e909b89988d97b16d09a8fa0f80d138badc98a04826313823906913907113b17e13e5b9fdc9329045e003ee910116056f00a743206d3214a810c8dc5cd364a753a05bd17c0f900172485c18ac0151a199c8e8032e9c414af00fba74041ac3edd92013a3010b98d01f48a88f91e08e81f8df178119198c8d8988db0eb02e91e93a8f3a207c0a00a100ca845043fb292015720a61d3f1d2994a8174a852a0428d3f829c2a0b98ef0bb02ad8896f859c9e82d948601ca3e92b06db7216810aa0ad 0x15287272fa1650791642fe3264f26f84f02371220dc8748046f29dba56c100eda7604776a853a04bb36a3a56c17ad36a0e813e63bea83c92b07fb248241005a614f24ac1416320a047d82dd042013a6009f49ec500fed740401403fa5d0127a0fe764804073e1b600fec950404f46f357a7744be52a16a07306d16d16e4f277243c42c3fc2ea2e663876a67012e2ee5282e4618b11882c04c446b66723340671b41f01640b60ee0b81a90af6cba06984d4f0ba854807b2a14a41066001a85ad3c5bc05a8b8d562943f0f72d0a59b53bdd9cbbcfe50e41c059d2edb855dddc40190c8411fc1fd4662fa1255f4243721520113f1af32f186d3fa548641316520a050d9486810b4310804043a952a04ced6f404b26b80611624e86e71612ba318810d83b801950c810661f42f15eb7654e573d2e14fb2b74630ba864804ab84897d801d0c8410a12bb0ff3fd6613ed13b4ad130142fc4d7b7214a410a85208050ea14a811a75b633400fa50a45d81f0ad45cd6bd5edcea54a8174a853a046902dd0c2011a201613673b4bb7332b74f12ad2b30f71376214bd6bc2af3e5704cd29dab53cca250e438cbd50afa550824117d1e95f212c502cc2d8283b210ca41ec85429042a150e013272a116d0ed0ba8638042ea10e012ab638420a043ec3dc0384b9ccd2cdcacabd3a4a9402a190814ea4c4b8ff0b)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x54f17b91d07b5fc12f12b11f8d99bc0f1b01b14ec06b40788be81e81b01b554c8108b49b4025480c13fd416520a041dc05eb4711ea5f77f16ef3b14a96ed47b30d2e9db656c10feda7804d8d8a500fed76804c88bd0d00d8742041e9bcd2ac1e0b9c1d5faca2ed3618e813665a033c56c76b33e1a867c1a936a6f053673c4d40c4b4cd01a829dd36a0e8142706b01bb93f9bc12a069c699cb02fc9c42b06d0306f0043100041b54ad2fc5f803f2546d570159dd9978519c780ce5ca5f957b5f9db94e9d1fdb8d1c43fb66201ed9532904bac3fb61e0107106fd86e95b05ba52845fd9cc40fed74805d3618a8152716c5297bd4b912b23f1b533733f4a96e152b7310b11f613b1bd27026918cb43e405e66be06d7e03a05ba4601b94786bc5db991f9ef12e06b81998641acae81a14a04a88f86d1198ce95d3b2be62c153f73e33117c17b33d72152972f1bdd7eca5a0544e04b47f91694ed3214e8176c852a0469898c180184c00ca9230694f24ac1b4da53a0451ee3232270a752180614e486c1d75e92b0468c0329417bd174a521a05d2a48681da5e92b045fc07ad4696ad4a932f4fb7214f91ea22a853920b04ee829d4c20100a874206e9f216c15e71e2321016c9aa96990b069597ac36c4646a85c6aad35d8e814a1009532305ac11a1e992885e10fec932906d3724e817a632253c2f8 0x1574531920b044b82a14c601732ed8532906db615281001899fc1b6d0f70ac1061e17817b17e18b998818646f86ba3b8506e93a95809c54f14a13e13d9a6721a03665565d800b843205207621080656988681edc210906d0f086c10543108041d90c601ca6432905092d769928172300b87440421d0c601eda6209044a0bf8c5d88281ca7432906569cc681b5da74a07b69cca4101a3d7f0e986a14b88fd8c018320fed958052dda9d3958fea550ca4100b543206d7661281a9843290402e10c01060a818345e052443b762a04cb4032995c100dc650043fb59601662b43d62b04183b1d68d6bcded6210904bf1dd802e1cd0152b00c6227fb060a90ee54a8163d060ded0f24ac1b43c62b055f56a56d57ac025484c12ad37436e43b652a050edd4a8153e00652130401d484c1229edc6219054d4bc50ee1ca81017ddfc1ffd8cc182d72b3ed0c4802e548601061a406317293e572f73376d0b857f5ab5f576f60182306086a54842417ef33833677e5b85a87f80b75218043fae16016a866a4ec4be4e24ee42c12e6fe07efeca329040298c9c100ca63107fb18ca412be0b87418042e1d5201a975439040365d4010fed758075fb29a81ca632090729884241547621a042e150601a98543904036614010fed85804abc4943c93a42d504201417320a0405fa7f46f23b46fa4b20a1574773) (cond (Nat.blt j 12) 0x599018634362791785fe5f40b862e060d0a809a97808bad864a04e0c811bf50b50dcbdc0662061850d16a97c818be0b662c060c854aa47a47046c277268176197f0d0ba4318050e9d4a81150a9be8bd10d0012563f060f94fcae10c569d7bc18bb062d42cd8a4182f1402550d414a647646c468273264762172431650b045d17dc80aa126743a92b05099bd8bc10c0053b2b44390af367062e418b143566f42b5737b763b060e90b568c18b7625060ac6b82a075b12705fd16f1a45f54231240a8521805093b61482412edb7d854a050b09a1bc88f9d2a18e8116c0b74318040061d98d418345352ae42767f061e018a74002d50c4100b953605dec025d94c10096537040258c9c10096213048e84f159deac4e92dcd42d0a333b062b418a54296633ff4255f97ff665060e17dc581e8401d90901764466b6c854a06550c824133bb6dc83a048960f2486812e123a3f2302ea0c601618320a044a007fb5272a006294187d42163b3f753f7a362706098fe55bc1ed7c5fdd7bd8f418b62e03200b54af13b148f13bd5f51bc91382cfbdcf4c38d001e84cc03fb71815ef7f562506091aac18a55ed63b46507035fe403f725412bd2fd061e94913992b09f49f818a253c4223f63fe7a00b76108050edd828163612dfd95329053a41950c2013f03a632c0ba8618042f0f9c2f42d13948cc018c4001 0x116e5802dd91817e55fd2b562b1e406d7b34431e6180254854101ec419296374ab121677061f5ccd1dc1b9e84dbce8293214a813283b332a060e89b4d762a058cc0674061e8187e5aa323064a019204a46be47a0fe6261e5472643a92b05d9daa418a847b2357f54a7627323671706d9db402e9d98133c0ba6548051ec4e1dd5d844e5cea14a8106bda6e95b04eb07a0183d436210a050d944281b3da62a04025440c1a62c91b04e019a4186f061cd5fcbe018fd063d51e5acd1bc3cd7ec6e919debd1d51f579d99d21ac3ae1792795f90ba7438047848fcd8a14a442c1852c91b04a0018f157b2f44756af67b061e91b51c43bd994186b6b10629198cad81bcea89d49c83721ce0132e3d4c0aaaa1324ac14611e3001cca1ae061b15e0bc51d83b0e916c1fd19e0187746a1a56602c691ab818a162a5fa5ee4e007b0b63108040190c4c1060d06841881d002d90d012e20092103054a01a3fb244241d84e92b04e86db610e81268843c91b0400618d5bcba11b438cdec18ed063951a5a8d0fd69dfad9bc186e46117c63700edc93045e98e0183e6a4061dc193106813426240aecd17912c217c1790192917f2790617a44a606226306328df7717a4ac1264843c92b042a10c6014fb008431206ea3152c106706b061062a83c52b040667061990e49f045e747f006431006550c42410018e05ac)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x58f418a30609543aa3ac32620427b3a30604e30757bd008542505ce9486813f400565c8818e05ec36626447e060c113a73a96ec063acd952f8898bc98e818a06b6062f0196863c3b84b61f96b407f1f866e2ff0763a33b5b6d543a055ceebfb5681337d54e92b0406fe062f17a0d89526047a060b0d3a31ae6e80639cd852e8888bb98d8187c4e6064f8e3cdcd746e1a51f56b007b1f46b2062e2610c42410ccd022fc63d535060e4dbc1dc1d805e633f06590193c4e06fa4b6360060a9391aa0522f212b88b806e506391794cf92dccfc7fcbad8cdabc18b5060a419616353b14af064ecb0a654380419624be6f84b44e256c37b1752f71762f90606a663a921a04c59082810fda6380436a18e01985420907e5508241da8f95b0489401e90b8062c16f0cd81820064c82a550e012e22e43344b9009854704025509416a3062a419356293a54a30ba064dd2cdbb52a5ae418b84ab6216a13723b216757b843920b05580db82d92b1681e982e9cea18681ba8c94b05daa10e812612ea187a40062a16d0cb50e85c5ad018b34a65fc0af67c0661ea0c40658ceb550e486c11204eb1e82b90018a65b232c7f66b2062c4cad2917e86fd9e81946f8192812667c06288dcd3a92f0ae1ed879c7a47940062956c4ca90dc5b818dac418b04a3688f42dcc42011760ab1e64ae1243bc5f8064b8192667a 0x1009bdde01b54881a8ae8ef1a99eb1056a1b6066b85f818626627bc5e2feca429041972a96432906d7659281d9eca6a045bc5c1cc93d0b8cb8479c7a15c8ae51d9d16963c2e616ada6ec2b07fb084241171060b8193f73c4f64a5d6992c14d7d8eca7a058b05e45e8021d0d81061b4b5a569d0e815821cc4201eda7429069cf086c1b5da73a040769793cdb2ab3ad6337ad6777274e92b87334ed25fd4197f2607f7061c42d50c20130b007542304ab99ec6e8acc6ed294032988c1151e0afd0dd88681446d119c18e7437210a06cf61ca816b30177fe7624ec50a90e98192f72c4e60b75438041869a97542904025d4c817eb6297a3954a62b042d50c60100b543405890ab99a8713b537621a050c5882c10b5310804022f00fec6504c06085cdd384927937b62177b5a15ff2a97f317576beda621907fb188641953a62b0690f18ac1062f41875fe6210906d7690e81da4e62b04072f112e5eec5b5be418f8763064f1b8c4db2d50ca4177200b6546057dc182d370665065d588d3a53c4bf4aa5cad9cd39c8c800f116a6e006399cb018ff6be063a803b72541065ad7d4db8dbc19734ef060e5ca5394700ed95307b6550a410626548d3f43ed0c6012280b6431804a9428d9b6ebfb628122b0018e35ef369060ccda0196b63f6ef063b93853b5ae418bf725708a4de899ceecbd5e4a14b9) (cond (Nat.blt j 16) 0x16e2063f07c8183c06e0640c006a5b35a57e37c00697000000bc1067c002ea60c16be624076531805ebc1a317ab74192d06b965a43b072e9882417180ed9658061ee996817e59370ac16dd759643a0407c36990e01067801a78006210105dc9db001d8c541006431207298c42410630043103043b698e010b974380729904241065ec197906984036e98c10d7621804371886010ba621804031880c1a62c90b04029880c1fca620907fb708241fedc90907fb688241061d1598fec19a56b26a25e6062f019f67fcedfca9a0418f13003299541a953109055ec21d4c601975a63b043b65d601973dc2b065d368ac10b9731804601eb9de1db028c186a5380a02f03f26ae6a8678676062c9fc8c81037e20a1a84e632100ca64507299082414be3256e017290c4241317420a056e82e1cc60101ea01f54c81e8ba8fb1dc94b01a1a91d99a8818ac6702fa6727ec06190a95a643a04be92e42e1d4e016a6007643004bf9ae58b41921066e419e33754bd1b21b31b427c7b906d076310806d7590e81b5da63a07593b0ac1a63c21b04f001d0186977f5290712e13e36697e35e96672f167f062fdab4197a73d4ff2ee066d46958ec6f49d9ecca5d5c46a0b246a4c17a2ec57d17b1f22e4eda6329047c9280f95a631a0419c1985cc5f061760b84318045ebf98c424117b17c17db8da74a0769f98ec1 (cond (Nat.blt j 17) 0x1063b293218a8101fe0c064e8600765270579d6ec02dd48010ed762806df9d8a81068d804b4000006f05da9ce82060b01974381a670d35b0067060d000e21418a576973b739065cc182b346cba642904032990c11d6b7fb7192410b3060c15d85072002f81aa7301a6429e8c019081c143a0d76438053d85a64dc2b06993082c1a64c90b042b41c018a6060a12a5c992a000ba643804272e4a746e257e81838001a210629c18ff0bd01f901abe065990dc28829d8860173b4a446b181ac18370a55f70a3001a690b3069f0032e5501723062841aec0767e77e1068d15bc1d437190e01064064981920061915c8029d848155651281284182506a95eddcb57fe9dae56c1065a81a7c006520007b73e62c1060d018305fe060e17d18aa1828100a862204021880417e742c077061473a82c90b0614b242c12019390064202058d9db721281160842c90b0550b242c1edcf95b041922b8dc54a04076600a64230592a14a8122600a8427056f44bccfc0068d41a3307d53e0b9643804026191c1009764705584182d065dc1a22067d1c85e9c02a611413a0064a888002190941a94310904361d0e0100c642504025908c1a964209042e190e017330625350760667f90d8731806e5370ac187b943a0404419f006aa127a377d06f401aa00da63180401d8c4013ee65a0da6218058801a9b70243b6f2 0x6e361d281ec9fa6b04cfbb63e9ac163300b8540043614c601065cea614ca41b5d863a041a29004e41c5fb819ea06dcc3f4186e061a03c818607be7b6062b89d02b018ac06c981b206aa0639182018760086203052e8295a843bc2a81967062c618b242c10af062e880ab1265200dc86480449c2bc1829065ac2e01a3167574ba83a042ea0860100a8325041b61001b270eb0629c1aff6a3062f59e419e30bb19606d903dc186b14353e06767d2690658d0ea18a81272068b00062cc02e9d9016724e6004b8182306c8c39c18a306bed9fc18b96750a86218041b3f6018667b2062801af467c062d99c99e9eaa9ee19281066d429d0c60174b862a041939673081f8ded1edfec192d06885000192a061b03b721e010c19ff23f3eeb21d28101afe93218e81d9531090721b656c1004881af70bb061dc1aef673062b59a59bddfc19b306cf01ab2743bc035d9101069d01b3306cc4183e0669835d0c60100db76304390863a862a0592a18a8174a862a046064b439599d4a0f101921060fe92dd8e8106f067c8db1d0e18ac1003e5dd81aee0b2061b81ae666a062919801b330e6060d836a18a01edaf98b05fb01b29006531004182f66347b7f21e817fc63831a650a043b68c601a3d762a0419af6a5bac863a07e54c4241c86f95b0400ee63b76b00dba620402e9910143d0659c180037218c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1066ae16e90e81006d99c59850a74c62b0401b407c5a4060ac1aff067b41a2b06cc03c818fd7fb063e419a5066ec186106a841b3c0ec061a41a653c032e98c1cba6329043c85bd2bdcf402a588c106ac1333c743962b05a4aa6c3650c60100b9744040365d1017ee19e065f19a256ea128195b431a045843a62b04db42610c601722006a0197906bcc19ff3018ed066bd8fd1fedc6290401a606e5767fd06bc419bf060cc1a731c19770be060e41be016a062ed9cc18f748ce89060bc6066ed9c59b7e990ca410dc9848043b61d60133a06bc01986d6e3619281006841a55c5fe01aec066e8197206eec59418b6060b81a6e0063207059b418f130cd02150c60107543180419f595a431a0418e2066902d4c95ca1d6e99281476327065cf2dd0ca4113b71882416356312c02e5d181170105b03007807ce50e98ac16f20b943180401757ec06b8019be065985b819ec770066b818ba06d801822069881aef06bf51981a74069c11c91404f05b403298cc1fca632904dba98f082c11276e5fedc639045a05958b18a04bc3b661601a63dc2b045ba58f70ac136d0eda658055258c681feda3290421504201087541804d805965d368ec11650b9741804da801667bd06ac41aee43706996a5950e410dc9658041a3f7f5062a403fb71417f0068c0182e064f98b98abe9950e4143b0ed8748041aae 0x10dc9758049d4361d5201014b02854a5ac8006fc41979061f4196d062ac1ab506dbc1a3d06bfcee1106395ebc1aab1645b76f1065d486ef6eb6e56e94fd067e450a200d87540402e1d40106dbc036e14c10019754f1066e41b6b062a41ab9a965429053ce1ee596814fa06695cac01fd06fa81972062901aae061d8196629ea04f5ba8196e00a64250418bd06c941af716006d9c1a65066d41beb0678d600ca96104e8e99310ac1fca642904580fd41beafedc429047bc7b1dbc6d82a46e05f616590e8140214c4201539621a04006f841969381c2c0063202041a7e0c0298c9414c01f106ef81b3c17c6ba06f881a2a06bb0e941be06f840b0087434048c5add3d81a7b065941869064e4187706a841975066dc6b48e298b082c11e26bc0761e31e606581aa06b5a9819e21af1b9974dc2b043b65ce011e9739641a048e88a46dc1af906a8c21d042013e785b964a05d2588681db962090401e70ff0af5b71254b806d8418ec060f8193006cc819b8064b01a3e068c01a207be50ba50c5d82c12f9c64310906990c4241224067e5dbc029951411aa069b93a5cd821d50e011ff1c317f1b56af1b9064cc6f99e65f7192811ab0078018370649419b106cac1a292202c1b3a23a974a62b041ab00d974380661698ec17fe06e006f16fedc6090488ee9318ac118032980c1233662431a60b041aa9) (cond (Nat.blt j 21) 0x1843a72b06e771d2810ed0699c02770b1071901be206ac1b42b3fd071981a3e068c01c25072bdc0668019ec066901d018c0329d841fedc7690419fa06fcc18ee066f818bc066f01abe06bb1dd828c1be2069f81a6800ba84204f2ee2e40a30eb743a62b041baa06d901b2a0ed84380616e9d2810b500dba7306e9f71ac100da97607fb7186410e70b3062b9d0f186c1ba7c62b043f2569c868198dc74a05c87182c106bae1371ca81009981a3906a9c18c19750a0070cc1bb1069fca3fa3ec2af071f8b065bc19bb065cd226f3ee067ad5b418bf066bc1c35068b488e98b042c123846173285ba64a07fb70424123a06dd019b408543080698b706c10ed974805bf4aaa0ee5ca81972dc1b04023d070a819b2070b01dc1c750063200041965065a59208d1ebc19f5062070b418b5066941ba7069d41a230063104041a4196a071c41b7406ce81b340043102054dc1a72e98c6410e60e70e84357260e923022d066b1bd03a87dd0e03b03c10d95258868142ecb9620905bc212e58e81068fc02350708819aa063988f819ee06efc1ba006aa019ba070901aa4069a9c81bf0032a194100dc984043cc0361d1014a306dffb7f26281edfca8a04036e10c16f200b8740042e188601068e8029884c16f173152f06bbc18f5201b6506cacfebe9884241fca2109055361ce813f86b606af21d728ac1 0x1060bdbe8da01831067cc0321d0811bd0edc748041b3dc76d95b06931d8a8101706ac019366af065901a3207298182e0f9073dc3b4197e006532004182f060ac193f067b4750d841abf069c41a3b068dc1a2122a060a418270668dba83add8a016e700eb874046106d85f03fae920125ee3aff66281061cd0c40441aaa064c1aa4193a060a8193e068b01ca000ed98404e33b069ac890197d068d418236e46e2baed98a041966068c018206340065430055f4029d918106cf818221ae067e01caa0679018a81c19a843a762a0419a50eba4380429d0c201bac864a041832d954309046b801c1aa0064999fc19a4066f81a2c7fa1fc006521005fec69c1aaf0728c3a01ce60bc06f9c1ba5067af654842410086325046a86a000c1a7c064899ec1c7e066e9f99f8079803b61d0100aa438c1ce106e066c819b8071e01c76069c01bf4067f81ae2066d8298ac81d41b50f50c50bcbc937ac5a55a308bc49f04c0a81d904e802a8071d41bf35a1068b56bc1c77069bc1a61070d93501c26067f41921067c418ef06b841af106abc1877322132581bbf06ae47063c418e927fb8d974a0418ec00fca65041b2506ac7f1884241984c62b043ec36610e0100a884cc3b650e0106fe5cf018e45439d6b8dc74a05806bfc5438721a0656e10e810b98438041a6c063b00ca72109054565371ca81241af7)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41a640718019f871784007e06bdc197d6f6068b49e41ba1063bc02548141073e8187606ac0186c068d0d070981b6c06ce802a180816e127b09a99a841d2f067ec0323063b01ec1af4065e9bcc19a0749dc187406ab81a2a27613d074ec3a01a2c0e9061b1006d981c7644035d94c1060b5bacae694b242c1a42c90b049e49e1ab49e8a88183f73ba82a041c32f95210905487242c1ed6f95b049e993714a810ed64380402f973206fc01c41aea065c1ba41866065d9326d06bf19a87a81b74068a003721d010dc762804031d94c1fedc659041cea061981aa0060f0197a069a01cbc067f09a04bc1d2d0ba067f898419ba23928183eb76d95b041b230719c3b5d8e016bc2aa2e423b26c74ba62a04b848f190e14ac106fe9887242c10da86480693718a811f80eda4380402ec06406af419636bc126074902c419f5060e41969189818f5bdc183706cc41ce1060f41a77060cc196f0678419fb66e5ef66906ebc19bf3e173a862a055f46d802544041862c91b057cbb724424100b9c911f06ae0193e6b7065b01a3a072b84841cff0f506698a6b806e881834072f019f606c981ae8069e81a64069801a2a1e0233060c81830066b16b9bcd36fd66406dc0dac7943062e99066e945d506d8aebb71e811c600b947068a01b2406b99d06ad8193c6b5066903fc1cfd0f321ad81ba000fed95041a61 0x4acd595107a069bc18ad066f4ad01a41a81ac1b16c41a35074d45e81d78125069a5b8a92dd8a812655c1d6a0b2071981c3606af81a36069f01881a30a7b764a0437218a0126f06f989a41ac3b5d0e01061ddd3718a8133006c00ce82c81b2b066c5ca818a7066dc1d0ab90e01f01d2f062ac1ae5062845d01d720ff0698c1b3d6ab765062941b7f0d8f41bfd422070064fc1971fed921905100ce0606e8c2c01b29066bdca018a906b8d9b402a10c81171075bc3f01a600629019b40712ab06ce9aa1d8818a206da01d2c061f83f41a2c262068f8aa818a006406de81b66072a8194187259c80bb818b424a2b006fa04070c8c2275ed438521a047fc88018752ae221601a29071a5a09795900cd5a2b36dc002b01b25066adc901d29062941abf061ec5b81d6c0f90fa4755ed2818732c8800073acccc2ac1b24066a9c8c5b41d6b0f8068f018a0066c01b4a9c1b366a473e061f81b6406eb81d41d28062901abe061e83e41a2823e068e8a991e41d24a4c962a0418fb009620304dfed920904b201879741b3f0728de061adbe7fb724641853c91b0690f246c10743108051b57940218c4c1061aaa0f246c11f600ca42841afa06681be458c1d610ee068c818760669818c9f59e9cd0187406db95e81cfe061e81ab4061c01a3800b762205aa98ac1b75074cc1d3106faed9364ac1067f9d3f0) (cond (Nat.blt j 25) 0x10a86208041a2e06bf01d70063e01b3006cc81a26063c81a01b2206ca002e9d8812792fc2bd57fb64ca41ba4d93b041c7d3cdeffb724a41ba4c92b04029508c132400ba544041c33badc85a0615324ac1727062fd98002ea1181b84c92b0419ad15ca01c6b3a800863210435f4318420a053ac037b068801aee0758818ea06c881a26070d8be10d4be8be4037af95432905b90bdcbe00063841cee073ac19fd06bac1d3f0639c1aff33106bb41d65063a41b230688c1c33067ec18b306295a843b5d920121dae15281ca85429040062f41aed32d06ba41d6106395c9019f906b94036ea441067d803b6a5413f50eda8780418a067a76ba85a04036f074c833f200db83981b3f06795cf819eb062ec18bf06be42c02a0b896fc1d6a1ffb654a41fed953907fb655241064b018ee071981bec843952b0419350dc84380403680e006ce419bf738062d419e50a22bc466074f419ed06aec1d2f062dc1af1062b41a6f2bb1a2076804b41a71069dc406db41aeb2ba00a763404ad01c2c075c8193c068f818de848062c01d01baa072e9cee18a8107406a8cbf41c7f230068e48c403650a70bd06cd819bc735067a81ab8074b1cd81c20069b0ae0015081c117e075f04a44a8b0639508c02550141568504062b0032e9d4106b848cee9364ac1276064e8b881ba82ad00d802882e01b31066ddcc01a67 (cond (Nat.blt j 26) 0x41aba077c0bb0193e77c061edcec1caa0fe16f061e44bc1ae0063e0be5de01aee16b071d85a693614a81716001cf6073c01aae2ff7ab060941ae600ba6460419390738c193b060e402994d810019632ef06c065dc1aa1077ac207294cac1abb064e5dcd2a81ae940598bd0006588bb8906dc8196006ea0197606b065077a01aa0072c01abcbac754a041bb100cb757041a76241968069d081818767f5060d9fdc19340667fe060cd0b54c92b041afb4002e9518173672ebb71681736c54d92b0403ee064ecb9f7210ca41ba6c84b041ba12e606af41b69064dc1b7f065b4189c06ea41a6fbac984a041a6c7e9008543206eb61528100c8540076550ca4106f0639018e2dc8f95b07b63e56c14581818250eba76806ebf66281baed84a04d843d92b04036ebb61e81071a03ae98e010feba6806dd324ac1a6c743a043add0e01ebfdc7a07aff65e81c74d92b07f64842410019b47b97e32abba7c54b0407b2070d002a15101001da636a06c981d7e064881b3c063e01da4068f01c6c069e1eed9c5300ba84405d99d8c02dd5101069d01a64072e81cac0c1b2c063e9ef419ba066b92bb7248424100eb41b68068c81b20075d018fc06cd01b36068e01c68068a8c84e889b7dc85a0523d3359b8197173701e3ab068e81c7e068d81c66064b11a80254c841075fcd8c1aff075dc18fb06cd418f1 0x41b2a066a01ab83af1640dc753804031d94415f306b901cf4061adaa8f06fb9ea94cc1e2e3f206eb81e26066a81be4066808061b437150e010b87e600c5425042e04edbd819fc065d802a148c10748dbd98e148681a63c92b042e98c601010c81d2b06adc1ba5077e419a106ee4fac1ba7077fc19a306ef419a706abc18b50b977d072c69f7152815306f20da843804196f33a7b70eda76804042e065ec1aab3a277f078841ab9073a41af50a47e406fa4280193f0a30aa07e0af065b5bb42d9de4eb2eb715281010b01d25078841ab106dfc1df3065ec1bb5065c41dff06adc1ce706bcc1979066841d6f06efc1ba906e94c941977441be124eecdd81e2b066d4021d0cc108196c15e90186e321062b81942cd3c01829063064a0192607e06606777606c010a8f8c1b7f077dc197b06ed41aab060e01835067068d41a2906ccc1f5dbd4a69b210e816eac84d92b045c83c00427066c01dfa06ac81ce206bb8197c065a002e9d141061a5cc818a90600ae17406090192300dc8530419c18400b74240ba6208049370067d01cfc077e0ef01b78077c0197406eb8196a065e01aa406b881ab85ab06bd8182f00a8646043b6992010eba64805ac94b42a10c2011696ab060ebb6548241121061f018fba6d852a05f6400af3fc0062105041b7806598da019ec06dd01964065a0bd01d3e065c01aa6)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x106bccfa9b9c1b04b819eb06cd418f96ff0c1a25067e41d275fd141cf77376fe1019b51875723ef290c5482c1211fc7011d01af13e8067a41d6d063ddbf50b41be90798419e506ffc4b10243c018e516646906785b941a81aff7f5066dc1c297e556e281cbb06be41be7078ec19e306fec1b330670fc0fb5ab3f2073cd69c18d5cc032109410749001d90d817336fa47c066c6ea324ac163a852a058ea0868156b821c90b0419484201011b019b906ba4f81af41881af77ed066bc1c217bd566075941e6142506f841e39066f41bf7066cdcc01b3f7fc06bc41bbd0fa078fc1d2706ccc19e106bbc1e2d0729419a77750f53b10709c1b31065f41d770be4b95ae063bd4c5b6f110197b146011ac1d64079810901be0078e019bc06fd819b272f06cf819b806ba0efdaf01841c207bc565078f81afa074f81b3a1744937fb06bc01bbc0f906bd81d2606cc81aee625067d06078b019a67740f43b072c070981b30065f01d760bd4b85adca54329054bd9062c7f2484241065e3b6bf26c10eda8680400f946606b8cee83f8ffc1bbb078cc19b706fc4032a11c1074f81bfa067b9807380032908c100c8427041841a2a078e019aa06bb81cfe4380bf164a64c92b041d908201075b07fedc52907fb7152413bd00dc8540403214841854c52b043904fdbede88197b29bf08010ec1e2e06ba81d2e 0x15790a90e80e90ef1f3077a83d7b1fe56c11ec0ec76480400708c19f30709c19f5071dc3079f41b39075f41b790b20b50019f606da01e7c07789d57d06ea9d8d7841b7a06388e8c013b079f41b2d06fec1e6f067dc1c31067b43071d41c25070841f419f3067c41db3141b6d06e9c18e2060e95f0183d0b843080401394a6075fc1e7b43f06fec1e73067dc1c31067b43f81b2b06fe41e6d067cc1b2306cc41b653fa6f713e07c241d350a506dac021908417660765b20a7069c0ebc294714dd819e83f77f60649429d88201062f81ca706e8c01d9098106dd81a2457736e12b4213b53af16812d74dc52a0419bd1a6477004d12841cb606c901b60070d81fcfadea9cb51d85cd5e55d4690694ffe9b714a81014cdcc019e23e9004c51f90dc1bf3079ac19ef070a41afb3f2136681d77079cc19e50f606ca41d397ff067841c33501ce50609d34730fa254ec1c41cf917f09cfd5f4187d06ab41a634a8075ac48c4897b5bd4047d075d81b287fe067801c3243606fc81e6a214e81c01e70074e01b640d754380510f806cac1d6f06dac19e906be4fc1fb5fd04d0ce81b2106fbc1e63067ac1c2300dba810419ba00ba84504e903a1ce7fb210a410fad7ec85a041861a7dc85a046941a54e804762c3c85a11ac1b217f7066e4c072f41d6f079ad0bc1beb0798c19e70708419bd73a06da419e3) (cond (Nat.blt j 30) 0x1edfca7a046b835f5181d7062b06874dc92a046cc7b12f404e707af12801c3c07ad01a38071c81a2e061dc1b6c070e05d458c1fc19f60a00a1013981ca5085881f819f907f0b80075f1075b2df721281005d938dc07ae11f01c3807ac01a34071b81a2a13b07b981b68070d81eaa068c81c6c068a01eb606db81d7e06ea81a3006d981873078981cb0071d81c60070f0ef01a2e068b02d41801ab4441de0472061803dc1ee206ea01a7200c9846041bb3077b41d71075bee9b252c106ff180bb5bb063b018ef0fe0ba7218041be906afc1825133a74c92b041d66131169f214a8106b9e9f614a812311e0143e43e03f41964b7ed84a047012ec1ca206d981d76072a04b818ed070d01a24474070c01ea8068b01c6606cf0186b7a70868c32250f5063c018ef001a273b3071a41c6d068bc7198943ac193d063b804b91a1124b7ed95a07aebf66c10feb76804006d801d70068ab21764ac10e65ff7fa064dc01664b3070c019fe401aa406ec81c2c067f01cb446c070a01ea0068901ea606d881da606e881b3406dc81b6877a062fc29d906010619418bc067cca245064c9cf9bc819f506f8c2cdae07b47f02e9042011651f1a4c761a0579c1aaf063f45e31d764ac1005852b81d290709c19f70eb7648041c2a067e018b9281a7e067e8e981cae068881ea006eb8884192b1b0066a81879 (cond (Nat.blt j 31) 0x1078c818f707be81bb6077e81bf6062dc2901be0071e06d41a7406ef82801941a6a47b072f18061e01ce2061fd884193506206c9801b952606eec1e2306fac1db5067d418f60a306efc1c7907bb41a7507be418f7077841bed069ec1bbd079b41cbd071a41e6b47a0f808a066a419690b0068e469c6880525072b01cae068cae1724ac11a0006d948c1e6a079a03d41c66072e81f2406ee01e2006fd01be8076c819f2063cc2801bbc071d81eea069c81caa063d01dbe07bd81af45ad1cc8c1a3000d8751053dc322522641283b5fe56c1076a879828001b3520067bc18f1076ec18f007d06ee41c7307b9c1a6f072a41bb70718d1d037214a0100cb857041ca506f8c1dad072d56a29ae15281068a85e44b13c81a6a5fb079901e620ef072801bb2077e81aac738521a041b2546d0eda618046a6dc54a0403b71541477fed5429046816ca9f550e8106af01966116b4006eac1df306eec19e50639c1db1061851cc1abba7b543a0429d8c6010658d6a804f31f61f74710bd0e3001b7d076b55f12ac1c6707afc1a63071f41c753e306bca84329044072b002e9d80176ba84a041876068b804ee071c4c069f41b7d077840214c9410660085430045d11a81b6946007bb5d0e14ac15e507af81bba0618c1b76076995d52901c6007ae01a3c071d8187b06dc01c3c179181a36061cb2a3e56c1 0x1068ac1a273e207ac401f656306ff81b20985a43b041e2936d6ef56153f97dc43a054d50c7082c1007c94fc1cfe068b82f0192f070f81bf607cd01f3206ff81bee06ab01e32070b97065ac19790bd2aa0c1f4032e9dc1069fd2c81aa77af062bc18f1075841cf30b606afc5981aa11e6070bc1c31066f92f10a51c11a888c7a02f41a79262533007c14f55065dd2068b0192d06aa82e81bf4070f01ca04b17ae081e76631070b8ab001ef53c068ac192c06aa42e41bf3071fd2c1eb540ba065d9106fec1f3106cb42070b41c2f4324277e823f4ba46e4682211e60bb069dc9814c401ee53b068a8192b06fa81e2e341bc1aa80b806fc81c7e4af7ac07581307cc01bf4072b81f2206aa81ce406a801ce207cb81b2c078d81e3206bf292e18e8144ce81a67654bc6d8323d23e4b869db714a811e3007ad4e01a27064a01aa50b506fbd2b1ea41eec40b3118829cd06f9c1e2b0608dd21486814220a7410804029d0481863c92b043b6906017ae532c90b07e54c8241a4dc53a052b801e252f067f818ff069f02b01be6071c928de801d341dfd81ee30da764804036a1d0143712d0659c029d910106f941c7f07bcc1a7b06eec1dff06a841beb066a88066b1ee01a65a6dc85a0508469c1bfc7a50788a92e14e81001bee078d03080183006e949c1f2806ef01e2406fe019f6063e01bec076d818a8))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1296981b213c1f2807ce802e5d481081eac3ec7355ea008fd6b01c2307ddc85a406bfc1ef707abc1d7d95a620a04032989410778c1cef070dc1e7707c91cf818a77a107b8c1ea54384620e8754805d2e58e8157f954a21b041a3c43aa21c20b055e80238071804069a81d7a0c18802e1d48107cd8023606ff01cec3f1069c01cf4069901c3e0b76208041a67076bc1bf907bb41a6d061ec1dbb075cc1f2a061cce8dcd90f81e7d3a5070cc02e1d081001bf707bac1de90709c1e310718c1d7106fe41ce9061c569c01950cc152e4bf069b01cf0081a6a06981c061e0e80023157e070941e2f06fdc1ce706fd41d6f07ba41de75a54be069ac1cef381c613c1ce307da41f263a4a64ca2b052f8e94e915d41f6e4bf574edfca5a04e941aef53a068cd598b116953a20b05300ca203055b94e914ff008b15e41a3442a06fc01cbe070d01ef3975a43b054dd882815730ed530805453dc61a041baa5e800c621104e9ffb708641008955c81bf90076432041e2206fa81cba06fa01d6207af01dba5784b1068f81ce2072d92c92cc1a2853b068b0de55a10881ef937707d894bc1f3c56906b915c81c340864318042190c20106ff01ee900a64300690f042c1a43c20b055bcca95815da98f706c152b3ff4f0375b96dc2b04dd54e588281953a21b0421d4c201feda21906a5d4c64106de958d5840 0x1074c81c7a07ae81ef0076f818d8d51481c66074d937a7501de65519c1aa8074d01ca800db983041ab907cd55591f50c18fdd3f746e660009f81c6207cd81e3407d941fb60675e306cf8642a06c07ba9dcd8a18e81dbe077d01c72079f0019080c10729402e6108115e8018e30085436051a91fd8f0010840013f21ed63a017989e41db9077bc1c3d07ec4706bac1d2b071cc1eb307cc41ee9076ddc06262e28b460077fc1c3f074bc1ca107d81de818e307b850d51d01ab35bd074dc02e61481069f1f9050b75418051edeed05d882815bf47d974dc3b0402745e107da5d3e707ec81c38071b81eae076c81f2c077e818be46f5b857f070e81d2a43006ab81d3277507be879c1eba07b917601d266cea837654740783ac009cc1c3707eadc5b806ccc1f2b07b8c1db1597077e41d25070e41d29071b41ead07ce81db54c3774062f41ef942f1e606ab41d33074c41fa731edd1e1a3a900ca213041d9d8c05be271070d41d23071ac1eab07ca41ee1076bd4698980318c841fedc32905d070d41d2500cba67041fa677500cb653041db3b64dc3b050cc1a745b106cb01e22074801c2e071d01f3307ae0fe1d850f97db6e98ca415a4cba621906e9b70ac162500b9750065698c281feda6290569d8981f7ab63c20b0403b6a5010749118a616d92c1985b63b050c4ee988c00768c1dbb070941f79) (cond (Nat.blt j 35) 0x418f201999e34da4da979079c058be1007134189e45255706066574390bbbfb724e41a84c93b0435d88201068acaf818bc06eac1e71fed7659057e1d2a54e81063e41b7f063c82ea1060152b062d81c72071c01d9042010ed741805060c828112b12c74dc53a056e4010bb48e00141946c8014bacac001818d4a00141db5004076e0011b06dec018282d0070f47969001c1dbc008458c16900205061e401ca00a9742040181ff30085c1b7c008401cf10080769801c1e3900a075e80281ef900f441ca000e07fc40381ebe00e0e406db40341b6e00c071f402c1ca200a0728c0241cac008072ec01c1fee00607fbc01850bb76a985a040101d6c0030679c00819e500a9d7d01caf072841c6b07b841fbf07cfc1de5074e41ef7078b41a81c17b18f01b6746e06abc506bdc1aad7ea0c40818f17f34a24a55eb017cca981c6a07ef8406bd81cae06f5eb06d981d3807cf81ef6077901a58ed1b41aac7e9547620a042e15020106ab01c81ef077906df018eb079f018f74a2062917a01cba0d7d98e9df9ddc02a35f00719c1d3507cec1ef3077841981b18e11a81fbb5e806d8c19c1c41e29072ac1f6a0778cb07bbd0bdde01b7b62d079ec407584c181aa7063a81a9fb4ebd2fca6219050dd8828107c5e55b84215ea017b4a801c6407ce01e3607d9c1fb80695e506d810b01b81eec77562a63c (cond (Nat.blt j 36) 0x41d36068a01f7e06c90006c07007f6a00780ac06efcc141f31074d41c2f07df4ca06dc6e042fc921c90b041bba071f83b5d8601001bc1a41b41942a41b01b81bbc074c81f7a1ad1af078e01d6e070b09065a5ea46b06e9d89efc006906806e341d01b0e67c07b06eec8064baa17242c107580021908c1141d6d070f41f75101a2d065881a2e072d5906142c100c92050418f406590588decdf17d86bc5806c0c8800640621c28c19c1a41c99dc1bc192906f80c80e901ea62f307fa958ddd818ee641caa072a1a6dc166167757d400620610a267606678706e074ec1bb50819f35bb7fd2ff3752f206588d84de4de8d8800620a10601dd67506d0650649c1fae07e801d68074e819f2076430804bf5daea0a81438210a04d906002069323002071840322681ec1819bc19c1d180687db0ee381bb82f8068e01eb2361101fa207de088dfc5dac021884c10669aa0b246c106eb0dbc02ff5c1e19b1a75c501903acbd4ba0b36b623141f693237785e707bf5fcc2064e0cdcdbcdc0ce0006012d6535818d9adc2fe0775c4283a8bd0b9c1f687775e6007643405fc5bed9d16cc1efb22907ac41a336212fb5ec1fa00c8525047ec7f0064bed3074060072416554668069481b439cbc4b9018a51c1a315ff073f4407d8cbfdcdc1d3b0064323041e7c063e4de48d01ba65716302350818f37a533c5e0 0x10020c500334fcc030236e003bc2d1b8c2ecf0be06ff81aac33f064f405069106e20ba0e0069b02079f41bf306f9ccf81af4003b42b0c2c2e43882b506e14c2c82fc1da607fb0da9dad50e811f276ba43a05ad0cecbbb2ebe62c126e43a821a07b7f2d68126f0ed54380553720a8101ae42e470aa182dc282c5e532efc85429040202882bc70a30e32aa00707e0a61e600707d1ea00607c2eb0050aa7200040bd06ad000c2b9db80081faf01abc2c41e82982ec29c28476a407ba019b83386c1e6a06f80c846081d644c1fac1e907681dd1fc400ba07b0a60790b06ae0ad07e0a07c519a8c19b768196006fa435d906013375ad0779079435d042011e3fca8529045d4eb800b60a26aa0750ac16c702c82bc267f066cd6333068c8a06ca01a3c0678c1ebd06f8400b50a96a90a10a40ae0a20b16c5aca068c49181fe207e901b270658819e20c1923fc8532904c916d01be3332002cc1e01a7006788cc569c1eba07fe8036dd0c100b7640040585982b01d82981bda901f01c01d42a41c45101f35068b01b27075d4192c064b419292335fd7019ad3763207a02342382370c1d77064c15bcde45c4192f0a8631804016407707006a07ccd7ac182926173307ba5ab08d001630a9))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,true)],[(2765,true)],[(292,false),(1436,false)],[(292,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d04321080405003fb6d0100300fecb40400f94003b72c01001a403b7290100c00edba404006500dcba00402003b6e501003bc0372e48101f00dca94040000009f0403b6e101003a00372e08101800dca820400e400dcb720400b900d98710400b700c98730400b500b98730400b300b98710400b100a98750400af00a98730400b600dcb62040180372998100400dca6404000000bf040372988101700c9865040540326184101300a98650404402a618c100f00a98610403c0325d841002980361d8c1002900321d8c10028802e1d8410028002a1d941001f802a1d841001f01b80261d941001e81b00261d8c1002cc03b25541002c403725541002bc037254c1002b403725441002ac032e55c1002a4032e54810029c032a548100294032615810028c032615010028403261441001fc0325d501014009875504007b00c965604007900c965404007700c965104068021d95c1018008765504058021d94c100f00dcb42040100261d1c100000007c1009874504034021d9141001980325514100190032550c100000023c100dcb320407c03254cc100000003c10087623040680325494101800c95230405c01d0848101500642120404c01908401011005421204030018c848100a006321004020010c850100800c95030401c010841010000002bc1003210204000000df04000033c1 (cond (Nat.blt j 2) 0x45c03b6e5201008dc372e52010069c372a5201005a83b6e12010068c372a1201005983b6dd201005fc3729d201005f437299201005803b6d5201005e437295201004f03fb6ce01005d43b728e01004e03b6e8e01004d83b6e4e01007f4372e4e01005b4372a4e01004c03b6e0e01005a4372a0e01004b03b6dce01005943729ce010058c37298e010058437294e01004fc37290e01004f437298a01004ec3729c601008a02e908601008982e508601008902a508601008882e108601008802a108601007f826108601007f031d08601007e82dd08601007e029d08601007d821d08601007d02d908601007c829908601007c01d908601007b82d508601007b025508601007a821508601007a01d5086010079819508601007842e8c8601006fc2a4c8601006f42a0c8601006ec260c8601006e42dcc8601006dc29cc8601006d421cc8601006cc2d8c8601006c4218c8601006bc1d8c8601006b42d4c8601006ac254c8601006a4214c86010069c194c8601006942d0c86010068c290c860100684250c8601005fc210c8601005f41d0c8601005ec190c8601005e4150c8601005e82d084201005e029084201005d825084201005d021084201005c81d084201005c019084201005b815084201005a42cc842010059c28c842010059424c842010058c20c84201005841cc84201004fc18c84201 0x1edc951904037436698765190402f7a98641904037036298764190403a9ec9541904033ea9872190402efa98621904036833a98762190403a1fc9521904037fec9521904037ddc95219040332987521904033e330a987609040377fdc9509040375edc950904033832a98765090402bb98643090402b9a98620904036dfc9520904036bec95209040369dc952090402fe9875209040365c954209040363c953209040361dc951090402a9986410904033dc95410904033bc953109040339c9521090402690fedca804022c0fedba80402f30edcba80402280fedb980402610fdca9804023f0edca980402220edba980402e90dcba980401fe0fedb880402e50edcb880402350fdca880402330edca880401f60edba880402bd0dcba880401f20edb9880402b90dcb9880402290dca9880401ec0fedb780402b30edcb780402230fdca780402210edca780401e40edba780402ab0dcba780401e00edb8780402a70dcb8780401f70dca8780401ba0fedb680402a10edcb680401f10fdca680401ef0edca680401b20edba680402790dcba680401e90dca8680401ac0fedb580401aa0edba580402710dcba580401a60edb8580401bf0dca8580401a20edb7580401bb0dca7580401b90dca65804017c0fedb480402630edcb480401b30fdca480401b10edca480401740edba4804023b0dcba48040)) (cond (Nat.blt j 4) 0x4042bfed97690404a2fed87690404a0eda876904047efca876904047ceca876904047acba876904047846afe98769040476468ed98769040474466ec98769040472464db98769040470462cb9876904046e460da9876904046c43eca9876904046a43cba987690404a3fedc9590403edfd976590403ebfc976590403e9ec976590403e7dc976590403e5cb976590403e3ba9765904043aed87659040438ec87659040436dc87659040434db87659040432cb87659040430da8765904042eca8765904042cba8765904042a3fcf9876590404283fad9876590404263f8c9876590404243f6b9876590404223f4a98764904043bfec9549040439edc95490403eea98754904037fa9865490403f83ea98765490403f63e8a98763904042fedc95390403f23e498765390403e2a9874390403ee3e09876439040427fc95439040425dc9543904036d98654390403e63b8a9876290403fffec95290403fdfdc95290403fbedc9529040363a9865290403bc3ae98765290403aca98742904033da9864290403b63a898764290403effc954290403edec954290403ebdc954290403a0987542904037ea9873290403aa37c98763290403e3fc953290403e1ec953290403bfdc953290403749875329040372987432904032398643290403b7c95432904037a36ca9876190403b3fdc95190403b1 (cond (Nat.blt j 5) 0x661e9dac1017cf727f96c1016da1db716c1016d21db656c1013fee7729681013f6e3729681016ba1dae56c1016b21daa56c1015f261e996c1016a15ea1da616c1013ced7729281015da61e992c1016895d21da552c1013b6d3728e81015c261f18ec1016de55318ec1015ea1db14ec1015aa61e98ec1015a261e90ec1015d159a1da54ec1015921d254ec1013d619254ec1015b95821da50ec1014fa1e590e81014f21e550e81013b61a550e8101599da150e81014da61f70ac1015f725754ac1015ee55324ac1015e654f24ac1014ba61f18ac1015d655318ac1015ce54f18ac1014da1db14ac1015be54f14ac1015b655310ac10148a61e98ac1014b94821da54ac1013fa1d654ac1013f21d254ac1012b619254ac1013e21ce54ac1012a618e54ac1014f6553086c1014ee57188681014ea56908681014e216908681014da0e908681014c6128c8681014bdd28c8681013d139a1da546c1013921ca546c1011d618a546c1013b93821da486c1012fa1d2486c1011be192486c1012ea1ce486c1011ae18e486c1012da1e588681012d21e548681013f12ca1e508681013dd2c21e4c8681013e18e108681013d94e108681013c5d20c8681013bd520c8681013c14dd08681013b949d08681013ae54b142c1013a654f042c10139e54b042c1010be18a542c1010b618e482c1011e21e548281 0x162d24eacecc8eca2a12cb9caa44953cc5fcacc4cd4c468c5e4ad54e58c4c34e36d3bf2796713f14613ad5af0ba8638053bafdc8a0419d84b9a4c862a055a7c864a047e42e90c2014e6437620a045dc2a1d0e0101894e8ceac8cc00000fc12780fdc98804af49fc3ed3a45d4aa44a549c5e45bcaad4bd89fb714ca41009765307b72596413243603b226c6644343a05a20fba878072ea19641ba8c53b042a18c2010a86318042a190e01592a03ee90e01a4c962a0402a10c01a4c863a0693258e81edc8659058e544281639520a058c6542c10fdc84807b7144241edc52090610f146c1843c52b041d0c420156174a863a05886542c10fba7480429d88601cba7659040ba4c53b06eb2592814f3643952b0405a7ebfdcaa04063362a98dcb7a0405a3b9dca7a0405a1b8dca7a04057f62498dca7a040630b87fe6b0405b5c97fa6b0405b3d97ec6b0405b1b97ec6b040628d87ec6b040626b87ec6b0405abc97ea6b04053462287edb6a04062087ed96a0405a5b97dc6b0405fcb87dc6b0405faa87dc6b0405f85ea987dc6b0405f6b87da6b0405f45e6987da6b0405eda7dcb6a0405eb5f087dcb6a04053bb9dca6a040539b8dca6a04053756f98dca6a040535b7dca6a0405335e687dca6a0405e487dc96a0405e25b4987ca6b0405e0b87c96b0405bea87c96b0405bc5ae987ba6b0405ba5ac))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x155bf6ea7152c12c5d1506552000a97400480b87418041b9d254868123974a963a041ad8ca542c16290b43208041d86b328f94ac1021ea592811b70ee5e5011f81ebb2a196411fd1b50feca78055a978a9f2592810ea00190242846a11636406c00c84684000013c13705780109d8a4181a8c20a96806a64661f243463316047866569b716f9d787d9588b06862e2b40a3000007f05aa57a509589d08c5843fb2a20130037149410b6edc521907b70842412393aea7086c10b87108054ac02a5c401719520a04000b7644042dd8860133e6fb0109d8984cdbe02e1c86015bc3f85fa3f64386203b82f42a600ca963045bc1d21ea58a8153c0b7643807b29d96410ac1264f6eca6429061e990e810620b8731806e9b14ac173a621a04066e3fc5fb12846062d00cb961042e590e0100976470568dd0e54ac10b87438046e56b4fa57aeea325ac10fec968059a4e4275f83e54370ba871805100ca865048847fc7f46e40254c9c1009542707b148424153c16813a00b763406df190e81564526b7dc96a05238486df718e813bf9484241bafec6a0718f94ac1018e8ee0ee90c0fb0f809a1767e68ab8a99863e2f42e02b66c4c948163b6ea1964100ca861042ea1c2010ba8738042ea1d20106222913d0fdc8780419d5aa1f259281a64c52b041c42e990e0187c643a06ebf71a81edc6429040 (cond (Nat.blt j 8) 0x16b54e16e04f36e45637794b16fb0ed1ed0ab5f906172d7237211303bb63f427239637709fca94aa5113a13979cdd1cc7d44c85bd7858405ac5b42a188601ba7c96b04c84018c80c11c1d0c820107e166b4d863a055167639521a06ebfb62810f0d86e52b040276169b7c964a057949e401d0c8410e000a8742049ec4855bc5804802d0a0feca4804da29321ce8101291a982f92341f17a89d84ad289bc8484eb18c1bb02ea1920139c9c4884fc3a90949bdd9d5cddd99e59b599c1d8842012722ac43a862a06cf218a81128fdc865906ebfb22810dc874804cfc0009632504492d3258e815a262843a962a0406e60f53a06243ec1fe3b66e04764784b877342e3b20652108042e6eb726281ec92109042dd8c6010e92a8002b41ad285a806b5395ac829dcbd1cd9d51c53cdbbc2b01a990790b76418056b8c43c3ac0dc96480469c60b76548041b0eb8de32ea54a41436520a057e86f02dd0c2013e10b91f500194025950c16b73ab3f7a96410906d761d2810b541080400a17c02dd90816be00b8646055e41ad685c848c4025948c123400b7622041a82dd94a010ae07a00b962605d17d1af00ba92306ea725ac1cba950905489b84a962a041a83d54958cdd0ea4ac101243b63d0746b74696681750a243947b4eb07d16d6bf6633fb37536133717d00ca96104ba07816902dd6fbb7150a41 0x16f1ca3e62b040328c941eca210906616886c13402e1d5012ac228eca53290403b29d4184a531a04540fec7532904db8dc75a0771ff9ac10019fb29d4a41e6521090421d4860101dd0ed57ed1ada0fb8518042e14c2010b853180461fa1fefe6540907f9884241794dd8868184a753a0404634eb0b87538042e1d4a01537620a05485d82c1eda6209042e148601985a62b0403b572f42b6ab43b5675b73ad7c1c876fd6bb6b5984a63b04a8003298c41eca6329040318c941235ec62109044a4042552f56154ebdca4e9c37260e014401d90c0106a7b143373a000005f0548aa5d0ca41587cfa990ca41985a64b048e6543290550dd8ac1c97e65b042e5d520198a754a046eb29f996c1019802e150e0198a543a048f3b2950a41018c04a2629d0e811b5eca74290403e563342142d2636290fb0f21ff01db1a73e4ec6ee4ea4fa0e816c42a3f43e03b200c7653076ea5964116b676510f8e8803b259410e126f0dc9748058b99b15ec96329042a590e0100a9634042a58c6016382fb190ca41243f84b84bc9ac44ad479316520a050d9486811770049d480be0ad0ac1ac98e97f2df724e81b7dc64a0724f94ac1dc6fe5b0448000b72290ad06d0f30f2019c19b898a12a58e8112557d3a501ce064b64b87261351383ac1390fec98804188372612010ae517f002619041ec964290400fa4b3)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1013b9db8c8839c3b4b33a07b36c7684e27301f80609d1a1ab9ba01f13f96997b91c97e0ac0c0b020021d4c8100a7530042e6629d4e8161bb5173f503b43ca0e9d4a817320bc0f62e0e950681547621a04046f0765f12a900eca730403b69dc10e44b97270732f9eca654904cc0299391d902f4d89cfbb29cca410a05ff0f36ff0f22bd0701ed7fc43d6676a34f357b5e34670075327042d1b341dc391da028430ae0ab008531204c9ca07d0ea07f0e507406b012d1c88bd07a8389ca0c00eca6305fe10e59fdae53bd6edef56fd18d7a42eba9884241985c62b0610e98ac10b00b9843804c8438839c2fc2e950e010e5ba5c62b042e60c60183a521a04000eca65047e16d50e58c42e614e0106600b985405285a743a0523ac4fb1d0ca410b954380440ab36c6f4320b5dc74a0729398ac106f0790216988681437621a07b29882410b43108050012e16a10b18d0186a5a2b43c62b06d0f70ac1edc621907b71882411a0070b43c21b046542e614601a85432906169cc6810543108046012b81f530a07240853108042150c601ed7532905a317620a041f835d5060184a731a06631d5281541620b042610420101eb4fb97e18d01cd1a1ad8019509c13fb0feda98052886d55c8fd95f17f9d91ca1c89bf215298ec10682e7b4da63a042e6152010b98418042e610201985a63b04da802150081 0x1524614e9ef94995c1c6726a46e2060a1fa9f814f8ef02e9d92015a53ed009532507b654ca4162b375a76d95b06ddb656c10b65218043fb61e010feda78046e76bb26281439648521a06db6a168100c9213072a14ca41fec210906d3614e81d85ec2b040062853cc75297ad6212a11fd1384f5063949a018236b10639d7fca906b018a5217854ed49cd8c62a01f93ed3a77677a53f33f72a82a72bd72f1a609fddeddebcae4ae05d06a0aec5c05d45c4994ae85dc5d8006281880182206390a8d7f93d06ad4e93c861c7e1d98fc8a9cfb099ca8055e04a0660060c5ac0afc5e1cf0fc05e49ec5e8fd02a1cc6010cae45b81e45bd1bcae02a85d01ed2fed361ce8100187d5fd7ff47d5fb4f11a853763d060b89909f7f7259641063809fd3b83fb6620100edc91047c9d80fb0a84ae45c9cd8fa89d5aa818e01f61315203a077e5227a6061f89e4ad9ca05fd5f16e9ba9090ac85e9f909cca890dc8428116e4214b9b3d872a0405f7160089d018bb12c23f0059018685fa47e0f9060cd4a93e9291de83fb2a6014736b90ef13f32d583c8d9429847b7174eca621905d984a62b05d013d9dd8ca83bc3d533620a34ea738220062618c8498182f47067a6b65265f647a6722402e1d1012290b00b8754805c903e03f83d81cc306a0ef5e61318ac1619021690c6810b5431807b290ca4133f) (cond (Nat.blt j 12) 0x4c627065c4f2a67fd0752f806295ac54d50457adbfddf563576032b3202dd0c601017bd08c18717ed67b6a7b6d854a04c59082810b73108052e9ce14868159700ac8ab07988e9a890d884281061bf2a188641b3d862a0405740a85aa060b819660ac732060e0183042a1f5065e01d093e8d86ec5b041dc02fd06591300a86550569c182b67f062849ec8c4fb5bbc1ec9e1fbc19c1fcbacba95c429418776a35270feb9880403aea4410a76bd6ef0087631057b10890c2a1b14ec1061bdfed9b41b7fb14ca41676b6d853a04efc1b6a1bb16c106e0fea8780403faa5411c182e5a227c225416320a042dd042014a2748521a07fa484241d85e92b0405ea5ee007643604f9c02eb06e5600745767fa2677be6ae2e31ec717a99241969281a52884007643404fe4f9650f086c1064ec05737f7187e01d8c42017bb6550a41ed9520904fe90c5482c101743c3ec7ea00b8819478d35e16e353706b23e7b55395a306f6636a56b76e5065895ece265661b54dc2b0498991c9c0ef178863f800b854304b00ba85605c0ad6a95370ac10feda580402bc35f1bd5bb67fb76dc5b049a8ed96f15f132b36bc66c524348ddeb94c9ac02e9d8e011eaa76dc5b058e1486814ae1770ac1485a14ca854290405767fe1e257ced952190498cb001950c6010764318056c8eb004c6c5ac59853e402ea1d81 0x1843952b05cc6542c1062bd01b638c0019a072006488df4bf04a818f81200feba8804f76f46dba9ec5b041b6ea714ac14cb80192c0feda8805fe9a2f5061b0d474061893b8df08cdca9789cf001d90c8123606d33300964250590a542c1427874a92b04d9c18bc060d2df69928132633b3afda6e52b0402e1cd0132583a621a04c5d082810b83108040065c4ba818613c02550941468060d8db57e0187c0e14760ab0a30f05e20f63700fa33773006484cb16f0dc8cacceccf14a94a13913801bc18e2061a8182c330b7d953a042c803b6554100edc51077148424100fec5504ce8cbf65394ac1b7d943a0650f14ac1b7dc94a043b08fce9adf590e81336d64e52b06ebfb5a810019630763600e35b50e96e33632bf1fa2bc060cd8843b418e56e17235fd27543173332e32f0640619d706263d3c1ec1f3657b0ac100d9525042ad0e51c61aa5528126a060982f7b64842414f1142b143752e51fe3211fcc96432906df659281ed963290405ad0e15f96e96fb0751fb086310805346833b6590a41b8dc96a06df658e81963c21b0403320b56b5062dcac499d08cc841a1c956060e49518bc19b22ae060957cc19790bf6e36f5064f6e1b656c11ffb150a41fec521906a1b152c1b7dc54a042e190e01107bc03dbb8cac288bb88ecfd02902b9ab818b02aa2603fc2fa0616fe060cb2a18ca41)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x64e9d0681cba62090505d882810075fa221666062d09c5df329908241eda642906e369968146fca65429048a41d5082016670019e8172768065a9dd819603e53613643e86a667063a62662e062e09fc18f416e16806a0a65341390791234e0063a818ae07806198182c7b800a9832041892d41a8cab2ea546410b456c32f4001948481839521a06125486810a9621804906e372071007631005ce54868127f1eb7bfb148241ed9620904188316eb8d964a041981941ac0528061c18842950b046d41a4dcd4ac0161ea50e8152d327439521a04494ca45a0c8c6100066dc584192f3b413764ccc19de9d295a06d737064e4be8196671fed8fc18e30750f2062e44a148cedc9b9d957f5ddc2998328167322061acbec737b3ef44cfa1ea58e8152a468324062c105cc82814adf698e810b8410805e84a621a040066c5cfceb97dc185e858e418bd06f1227313b132d26848c88da458419291314d1fc02ea5541eba52190520e2066ac193e53b69d96417f225ad04e1ff81924063e0d743a52b06cf69ca810b8430805fcd0d944281132fec5109069cb146c10019a77353a45ed3374d77eb7273a732323e77762f062cc1943e082f8137060ecbaccfc4c418ff127251d4a0767419292ea00a98420419352c18240e1062a13c9791d99ed8da8ef8cb46810e02e10c601a63c52b0612a5ce81 (cond (Nat.blt j 15) 0x4a89bcc19732f27db9c19352a13ac0604fb0a2068b9da65a04194a9c19781f8067985c54f8adce00b9754052f4189fad3a5180c00b9846052c0190199588192c2f253406767a062b1c81ea0187c06806906a248d8a8c02150c01008541204bc889d505d82c1065dcba0ae02e504201a53c62b0652948681b4da53a0419c0063e01f47c8aff298842410bf067001ecb95f999a9149ae8192827437f4d3b81d5b5322ab0097523048ccb9c192d53766d2746e506595df5fbd74c7c546129d2fc9e8af15065ac19750d509d82c13807e3667541e19ac9c8b887a5ef5fb425d50e012e900654350729d4ca41a75c62b07b69d4a410975318048e7fb188241b8da74a0550d886c1531620b0729d0ca4146a006f41b18fc999f85edd8ec2e54860100b985604ad1aa418f726336e00b9654052f018ee369928100eda65054906f92b003b7184100fec650402e610816af064bfb698ca412a5064f9ea0ff51c07f0026148c100a6545053e0021d49812ad063cc18e74ef0952108058d018a06ba066ccaba9d7192c122eb9da75a07b69d0a411ca889ca95318ac1b84c62b0436950e012afda5e62b047b0693a521a0491c0598a48c12f5ac5e858946e87dc215042012ae0ba7438047a002e60d0100ba7650470b9310804c61c8281318420a07b69c8241984a72b04031884186d6a7773065d64e988681 0x1b8da75a0480b24ae0e43662a10bb242f400ec069b8197fa9754290401d508c16bd2e46bf064adcd419b5765060d5ae41a37060bee5718ac10630640a74f452cca7542904abcac02b09b151d882810ac0650b32e50e03290be06788cd82150c2014a733f27a0b4318540a042d400e432e723065c4af5f9c182f6b33e807a07c27d07b5370be331065dc206c740069064f8182e0790e332d6b207a722065c0af0f9c1ed4d82f428dd57a2f306a6b62bd0c20e82380f83212b900388cb0182d6b1078079721065bcaecf981e94d42f02895e4bc81a41b01b425d5060127a6b42bb72c066b1b07f2e1066c819dd068806adc4f85244ec009752104025cc94107e0a16b4068b88c01824062d89c0dc4af4f40e181ac1b01b41b81bf71bb0ac1071222097310804a829cf086c1b4da73a040066ac2e9abc18e17357bd32422b060841a2306095aa42e9d5201372e9cca412ef34a9c98c9b030682aa2ae94a731a05700032988c1983c62b065298868129301ff5a858381a09ac1c498d0e1486810b9431804ab82c1a8caa9bec197b2fa0676ef064f4aa4ed01a148c2a81c0a06e2b00668488419ef17a5672e05cb4e706c4bbb9ea65a054f81c41a336706a4062d9ec818a62f523d2e541c943a62b06529d4e81066894c9d82c1b4da83a04e07434980b23f418320a0660e98ac1002a1fcd9dde26167b)) (cond (Nat.blt j 17) 0x41fc2b82803a0013972c333064c0736f0ba1220bc004e1cb41b2d72b3327a30688c3d81ad88419fd777067944d17d419bf06bac02a590c106b8c1abb6f87b2060e8aa018a2726064b801d509c13a5069cc1a2b3730ac2a007356f6803fb18c13322ee33006606490ae5b82a0f18ac1fc6210904013277d067f5eb4a8c1929415fc51843a10689c9f2d3718e8156afec632904057c00d9852043fb61601061e1bf0b94021d4c012e512c72106c85dac19b9063ccba0709378b066ec012b27c063c819220770b0fec6219041a35068b558dec4361d0e01b4d872a0509dff42d50c201276001a27061ed5c4499e84cf4300b754104a8419a82e67ac4a400187956f47b00dca610448dd8819b0274063aad7699281b5dc64a049fec6429045b54e51fed761ce817a60b53108045cc00fd7626f02f773c066a9de018721ea6150e41369a9854290419fc00a6425043d83d01a29ca64329055901fa16590e8133232c32f003ddcf1bb01aec00a952305ba4bc1d8419e1771360267060ec186b063b419a90f42c527a1169cbf03cd4ec2c02d3b69886410b02bc2f51ccd42c419e62b1085210804ca81d4d8c2f41dc19e901db8da0cc8d88ccc1a300780019a5243c9cddb94bb1b9c193306b9dcf419bd76d060f5b8418670be0b85418042e5506012f60ed954a62b053f02b4cb48954a63b0480e7 (cond (Nat.blt j 18) 0x136c378006a8bedfa41a370ab3f4067d6997192c16603a200652030421d4820100ca643041a6b069ec1841ba700c9643041b2977837f766060801b27063c1dd018fa1102cc068e8194d2fd0fed84804e8418cde84d97a4036a10813a33661363750683b706412f0b712c686e0ddc01a27fd007620205dd819a82f2063b1dc01aeea62c21b04018841410766b00f206aa01aa6b94c62b04bcc2e50c20132e438720a040067981a60069c05eddb8dd5dc019a27f63e506399da818f018021d5081068bda087543804361d52013755cdb84a803b61d4137733a12a36970eac48cda02ad9383dc3840068ec5d8f81ed41a2336f402cd8cc19fd76937076b06dadfc418e1765064f4f941e8cb8cbcd801ac021d44813ac517620a042e54c6010b951080656990e8111733e0740b6332b5da73a06569d0e81134005b9d84da1d8c1b637e9064d4d810c5882c195a731a0421d0c6012e7eda7329043fad769d2810018ad064fccb85a1f8cae5ecc1a3365806dd4cb4cbd0b92bd8a4ead8c41a2d3b27a7067d4d84019484c10a4fec654906d3194e8100a6535057ecdd03d003298d8173806ac81ae5062b9cc818b8067d8d800150c84106c362087541804ae4cdd5b85a975329043b0cc43a4ecae75d52811743f100b9432042940064d01b6a32613d7303377320659021d4c6010ef087310804250c4201 0x1a74c62b05460c828107f432760b0401eb6a8069c81aec4ab062810d46ada8819fc7be3e50619819b206dacfc55a8d8802e1d48100b9756050f81a643a54360909c40e83aa365007a01b6c7bb3e27a97bd06ef419337b7066bc3e8cf41a77379b5da84a04ddc01e67b93e00f216b0b5070f0006ae8794186042f064e826a21a548f67c5f233d53c5644343b73a63b200196b1e4060fcf63d0608c1a71061b5edcef818ab42e335064bdecc1929064e419ab1e01be0ec62f23127d0065433043ee1ce01539561437b8fed6a047a0ecc186806bb018c6528325b86dc2b07593b0ac1b5d643a04385dad4e1886813f73750608838c1a720019311bc7af3b67fb069a46e189c18650649deac19a3a64c21b0698f086c1b5da63a042f1d994e1906813f23707fd0be069b40064f86dc18320b76208058bc1aab7a93b0060841aa106da508018fb064ac5d82819b4328185e32e1616215fb00edc63045ccc006d0ff85d19ad9c5e9ceb9ea419bb060bc18ff06c8418f9064a5606aec3423543620b04cad7f97e02fcde849965c0501abb06b846c8182d49e94eb018fd7a1063dc306ce8de42f9ae5b8cc9c2550c2013625801b0060ac1b323210649419775f95f50dc620804bf14b8299790fe95c2d765d2810a8006b4fdc5b59919a81828063c8192247300c6212053cc037189415f032352252a3fa37d))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41a2d377065c41b734641b61790a9177008951bc186406ac8ff82fc606ee1fe0ffc197a062804a819ac57367eca6543905aec466f2200ee061bc1aef1e26ed06ba45844a10901af5065a59a7b718ca4106f6304331ae4e97f806dc8dd0196e7f206dc01afe06bf01af8465b94c63b052d10806805a46bc6b8fa8594398d9804273791313a50019a7220061ed5b99e5fccfe9fd41bf5061ac1aeb371065adfbc19750679c1bff3fd3b90a73a4131144cdb951bc01d50cc1ca63209046f03bc010c8081061b99a99a03b14bc3c018b22300f14fd6364fc001bfb0659dfacfe428c19a31fc061dd5a99d5388183b06aa418a57ef3f636d065c41afd18032991411f61f71236660ea086431804acc3ee1d601062b9b91906aea90f086c127a33c68006be0306fd819627e63f407e065f87dc18725656707ea3f106ea8196c6b40e1069f92dc18ac08ee15d98919890d41ac28801f606bddacc1a7d4b6062ac1ba90e0081bf506585f94fcc1f4197d061c55919bdfa4fc0196b066f4dc8f8c3d50d01a8fa02855b588c006581f90eb87d4187006fd0fc81f0de4498eb4dd10b028cefc28401d8848106de1f9cfb9ed5fa41be9060cc1aa1060fc1abf063dc1939065a419bb00a6325043e9c92569886813b275a621a0654e98ac11236ad56007f066fc19e306af41af1069dd8d41f6d76a0e813b70bc (cond (Nat.blt j 21) 0x4767d1fefe6543904183443b068e01b36066d99b9a9b71884241a73c62b0469769f996c194a752a051e85e90e47dc3070c85c01aee061f01aea06fc042ab12616113143a14006de4923c060bd0d81a3306cc418a706c9c51e106a4381f6ed62109041830070c05b81aec061e81ae806fbaa58842412a820606bfc193d0669418293b247512347712e177854d62b044f50d80108e1288187f061dc19ad066fc19ff068bc1a2d6b76b36b16ad070c4e8969402e1950106cb01abaa6543290418bd4ab53513c06b940088d418a006c8019bc063a9bf81b6e06bd818d6f06e9ab80234061cc1ae1062f418af3a5065e419a9066ed3e9689ab55201b35182819e4251c0d28418e96ff684f01af56cbb4ad9d074076378011f418786ea06ba08c400669c1977101f99dc1c4606ccd3066e48c818ad5a06ab4f8061c41abf062ec182542c3a3482e90e11b11fd1a5822d22e13a46612d64bae61690ec11250716a17590e813740720034019b622f062a95f5aa11e4186e06af10a03a4187a06be8e804804c003298cc10a60a96f76e547b06bcc2d85ac4e003819b422d062a15eda991dc186c06ae909839c1820427061e01af8065c819a2286fc4c9b901ae0008754604388c6396776711ea07829bd69d318ec106bc05a0700954210450660e300eda75043fb5d20100da7420402267f94207fb 0x106ca52893c421a30e90b2009ec1901a471230670682200b606ea86840109e818c1a0612206dec19c18e5066fc19ef060a419210e909185afc2c17e468938c0279065f034b606e881ce51418819e4061a0795e80fb90d50a90c802150c8117e009dc18019430ff4a70075425041ce2009d5e063062061a11bc18f04bf067801864066e819ea0b33c5f539138dcc8388fb41afc6a26e06ba4b343c0a80d0e1d4a814253e94e606bbd722501f06ce061b0273061a01a7a34186646d060712f42c45ec38019e8061063b9388fadaf92c479819b86b843a6a006fdc1834065d819be061881be006aa92c08801ba406de9396cf6a0a810f54230f6422250e084281069f3b7184241a82c61b04026e066e4183d6c19652150e18ac146a0618119d64b70ab1750ba06789b063a12f0f95ae12ad2b41862069d078019b26b24340b967a0718aa550ca4106ee4025509810660ee0ef543610b07b6984241952a61b051e06e07d4fe52e802674154c1b2c50183a461060f01a6e070f018b206cc8196a4b13b85f5066c81836066f01a3e06e981ba406d881b3c1ec0754a922414606af8c6746ac6a200fdc630472222061ac24a4a31a31710c3b4029d5081462069e91944b41b3601006ca4990196706e841839069ac19af060cc1b3f062bc1b2f3511e90724a600b9844041aba4ad3b406e888803fae1201)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41a6677e06ca0c35ed01b7e073b01bf800db87105c8c18b512928021508c1227854a62b04ae82f02550c6014af16306b8803b615017a1a84c62b043b550e0106cb4d54dc72a041ac1b01c2407f93ba82a04280006e06ae9ac5ff818e2068f1dd01afe00ca76107fb71da417a806dc81ce07c1a3e071bc18b206fe9e00c874005d0f18ac100c742505d0b182c1843c62b045e0369d0e012b253e0620ba8438041bb3feda76906e9f18ac106e86129c86812ee1358ac122a0f58ac1a85d64b042ea0c6010ba853804ab94e1c86810953108040187260e9c86814ec24a001b322eca84d62b05d07182c10eda858043b6a0e0183a741a0614e98ac1098310805390c5508281001b3f06ef400001bc1068819c41c31061d2e371d28195dc74a04600db98104187b061d41c7d0ed95380656e10e8195ba84a050dc01c1b213fb061ec1aad1f97b7070a88890dc1afd1f7438721a050d5c87182c106abe5371ca81061983b650e01edfca9a0400699c19f5067ac19e506fb4186f3f12a0070cc1c240668c18bf061d4187306cb41c7547a061841b41b01b6506906e301ba11281c6f456ad6eb6e527c1ac0ec46773d16a23c1b806c9c6910f02cd0e11a9e9c2e41baf06cbc18274b673b12ea43c62b042c04c41b6c0b40b1b5da43a0769398ac17e47e043112c1f50b1009f01941a8812406df41a418bb 0x12ec00d975404192d181d41d81ded8b186c128b30d0ed9808041aef983b62b06629882810728c5002fc1abc72f7f2ba7dc6b05eb662e9d68106ba800e9071a5cb0182506fbd8a0193d06addfbc1b7907d07e0bc06aec03188141129754c62b066371d681b9dc75a043b660e010ed9818041ae398ba73a0662d50e81fcba769041fad5318ac198a721a07b7f2d6810b906d06e002f1bfc1cbd070f1fe01be25fb973a62b04192f06aa5f841b6b06f0700ae06ab41cbe0648569d834c85ba84a0419280664e9072901da5071a03b65ce01609072c9e85d9dd8418f775f16b0ed843804032980c1b74c62b04985ba74a041b79073101bb398dc74a041ac1b01b56b216dd0e810af3c1ec29028c00b2075f4261486010a406a8dbd01cb4063dc02ea1481064901a7e00b98520418fd071e4e77756a1718ac106dc92070f12f40210c8414a100a84230610a982c184dc72a04a842610c601ba4c62b042901c10e9c868107785ba43a041dc2614c60100291b9d5c1f8018f80729c1c2406bc002e1d40115dadd9c3b66160147800fed95042801b7b063a418e34750e98438041b2a4af001fc1aef6e2063cc1a6d7a506cbd351eec1d6606ffc03b71941fedc60907fb718641fedc62907fb590a41fed6219042071e01c7646f1300734b40709dffc007806b069a9aec1c7b062f8ff52a41ae4060a018ec) (cond (Nat.blt j 25) 0x175b643a04acc3a1d4e01539621a04182db96dc2b0659370ac1766001828e8fdb6a043fa1d601001861060fcb00d8752041bb600db756041d350e300db8550401630738c1e30078b01e2a06acc1b5e984d81d75066dc1a2706ac41b35074c41b3100fedc50584cba0186606d892441dbc2e70098543040321d501073b81df506880698d93e98842416ab0dc962804183c060e018300ed875804361d4e0175b963a07b7f26281ed8fa6b041ba900fc96505fabf250ca41b7d864a04a8c3b25ce01070de1d318ac1009743104aa8013206c801daa060c08b061c4c5fe82c40131077e81aa16c4901b23077e07cba642904183406cc1dcc19a406bf819f4074c41cb00718836150e012e52e400d8754041828228fca6429047c8ad3fb71924112b1cfe1fb88309004ac1df4069ed576e065fc1af90fe06bf41d2c06a8c1cab06eec18675c1c3166a532e98864132ea62c61b07f2988641228060b1d6e99281072f41cb50ac126fedc219041b267ee0ed975805f9c2925d370ac1973dc2b043ae5ce011b90b9743804a9baff2a68153b2ba5f4954dc2b05cfd3b6e3b65681a62c10b043fae0e01fedc109060ee5ca81972dc1b0400f8077841a68007654705ce8196b06b95ff41ba70ab0ac0ea06ba4032e99c1073de5d6992c1075a419b9681c27098543804a95d5298ac152e0d95438041b64 0x41bbb068bc1e3d068ec1cf900c420304031c80c11018af2c5b402614d813b1065a821b71623001b51ab4b81aa072a46a44e001e41633436614601076b478803b6a50100db953041a2300b9850041c2e070b17fe98b082c1feda6290418a87bc7b45fe62f62a006f41a2706294186b163065f49bc3b6546012ed1b1173006ec1e33074a43654c6011a000853210403661501062804f8e8c193c1a7428070985ecc9001b7073b5dd81a7b06ac5e901c41a750738c1abf068ac1ba5068b41ba90a80a6062ec1bb906edcac48f10c699318ac1a64ca2b0699310ac10a833b0a9fedc429046c875c8e48061d41a9519a00c620305f2211090ae668620431c20b0588a5f710e8128007395db81a7355a0f7006b81ce476d069c81a22dbfca9a041a6b072e41ab50e864380418d1e02b06ac1aa6779743ad90e0118ccc30b9753804a403c80063f41ced63f759643a057d82902942991f02e5cc601006986972e590a416c03ae5901b7ed96a042903fadd601001cb7760068fc1cad2e55002dd4d01171061812fd625ded5005fc1cafb95dc4b041cb473d068f01caa06a982190c201067c41b6b069848cc02e5d401975dc4b0438c6fedc20904b28c87b643a04a98c16a060e4af8f739621a05d6e59281300072b1cd41d7707492887082c1a43c20b065ce886c1062f65d690ec12b72b616302d9370ac1))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x7b7f2de8175dc64a043b5d4e01018c99d8cd43660c601421063a41c27064ac3e11fa62990e81339008949074dc4c8021d50c107ab01867069e01bf20c85438043901e3f1b818388ee43859c81afd6630dc743807fb1d0a410f30f4063ecfb019a713b98a621a044bf67b1d68113d007f818e61391a4138007f42eca06cbc0150c9812263b21a707a9001d4c841060f87b81b2f077f81b6106bd41a6f3a006c841bed4117e806fa41e73069846c02d41df6480321c9c114406388680032188413e4065fc6946981c67438621a0469c6d00079fc183a06bc41807797d5ab401f606f90c1ab079a81d7600954340592a5065f45d1e17b076fc7d150d60718418b97f37eb635666661007d02c81d74074a81d247b3077dc1aee069a01a6606ae0a7e1079a01be21a90ae7819306e0073e9ccc1b28201ec3605cdd481dbe1f34d4068d95071881c606335ff2988241062f5fc5fa58cd9918fc0074a1ec5af81aec7bf0ac0db0d985380585ef6a7007c01d267af6bc2c1a6406ef81b36141aea186947064b01cf621e07aec5801df3069981be2068d81ab8074801a3a062e0187e061e0196c1e717417600dc64704037189c11e33b91392a01a11a71a5284f06fc5a801ed0748deb01d6d073cdcb01b2106ccc01d88401069801bba06b9831d886011a00dc721804031d084107ad04e41e61077b01a3f (cond (Nat.blt j 28) 0x15402a3777581b71006543004197c481cb4065d96e8186406cf81ca200dba91041af906cedda019fb077acaa5a0754318041db400cba63041cbf7f023b36ea550a4106ea81a2c067f81c34066cbb6bf26c10eb072cc3b6a1e01061f818b70086323044a84dc2b06a0f70ac1069f48f17d93a802780ff17300c9203041a35638541a057ce0c6482c10e5238a8dc43a040066c42a550e01075f9fa81a2a001b2d071cca076941afd0668c1e61cb95429043b61ce010679401cdd41da2062c49841d950e01079fc19a32ba070fc1b33006542506a5950a41cba652904acc196e064f81c6a071f0193c87b965a04026812606c075e81981942a150e016b61390085434045cc021d50413fb12607bb41eeb00a8654044dc1ef707a8018a723707a98193e075c01e6506ea81b3e06ae01c36070d0fe41e599da901c324af1f907b07c0b20670601ea17a4b000a7541072e950a412cf00975320402614dc16f66ae1c58046c4d08fc4f04f439e993082c10af0b00b9317640a04023d370c643109041aa5f71928123a137008b41c2c063f05bc1c3a064f84ad2c5d6990e8136c00187b078e4fb9d2988681974a62b045902e5d060116a008d01aa8070881e353e906cb8d6ea0ab0d975380418f5069bc1c33170064de62e94e8198b753a0448ae9b70ac1fcba629054e990681cb75429042d1907082c1 0x41a30074cb2e150a41074b69dae16c106f070981ea80759b26150a410709c7881cfb07dd615324ac11b90a7543806487082c106d6b917fa54b92b05aea15370ac10ea543806153b0ac1a7ed85a0403aa15810fea76807abf2628100bbc2a0fd81f6d07da7fb72164106d99f8828400000bc1062bc1bbb06ea41ba7073c41b01ced7b406d064581a2b0698c1f01df90600dc873807fb6a5641341ce906dfc02a1cc8100a873405ac43b69ce01673a7dc96a07fb714241fedc51904ca62c50b0698b146c1069b4b7347e40a8310806a5b14ac1839621a04007c94afc1bad7819fd481deb06e068d4192507da418a106cdf2ea5964106c064fdefc36190e01073affb619641ba9dc5b041b7fb714a41066da59314ac100ae1eb01ac187a06dd01cb8601b3006dc9dfc1cba06e99707d881a3207888b801c81c59077b01f6f6c1be45af069981a38071b81a41866067b1c17f12606789d06aa86dc5b0402a188810086321045081ce3060989c418f079c741ab92786325260002ea1d01064d32ea14a410c4141bbc078f97c01c74197c8006db41cb1073841caf38029d8d010a763180429d90e0106ee01e3a5ec071c029cc420106a957b76e484241a85b92b0402aa77e741b66072b018c31d50e01fedc759041a220dc7638041dbb075c419a100ca760056101ce8072da9ae1ce81a76b95b0419fa)) (cond (Nat.blt j 30) 0x106ef91120060e8db81ae00bd0780f93b307fc01c6a070d01c2000c7651041d6900a65200438c182b281aa206ae83cc2981e704ee075881afc06fe019b1066941f1cb036a1ce01a8dc96a041af80ac07d0a90aa0618c2884fedc6590437190e01001ee9642c50b058c81f41fc03190941621c50b04033b063f41bf7074ec2ec1d3d06fd41fe506ecc1ff2401c67632073c43b018e9069bc8882fc1a650e00ed0a50ab00a86260429c1d68062acbd82ea0820100a8425040210808100cd81bae0ef43d07ed01fb0079a92edc1f641d065e41d3a2c1c62063901a6a1fd069801d6c0e86e43c20612316f706cb8a00cd47f03b82dd50e01701e6800ed85204186dfb616810818a3075e81d600f1066cde0620610630018f30eba878047ebafc9b043fadda01003981e6143407ead2c819701ed401d2f0be068fc1d61441d31ca95429041a6007589ae818eb381bfa07f847482b422892c1d3a2f0061f4007ed59cc7069f430a8074e4187c06599daea168106c90187d001f01ec1c3366700ca03841e3c42f07e992b4196b1e82c1d2a0b9068e81d3c30e070d07bc1fa200c85430418b5068c42e418e6241bf507ef2615082410a7074d8b079070c0706bf83664c943109041dc1a7700194c4201853921b041da9ee14e8100c802e509c1f7e078d129418bf00654320419621bfb985429041d200af (cond (Nat.blt j 31) 0x13c19aebb72281fed9659051fed951905a941c3600dc96307fb54ca41bac873a0418eb00c87320403714cc107afc1efd0edc738041a28a3c872a068f258a81068a71f659281067882e90c60106dc01ea206ce019e37e2770068800641fe73a1341b3306fe41d7b07dbc1bf5067901c330b80679c1c7706afc1d69077f41fed581a2206884a07a941b37067887079d43ae90e01490e9d8a8107cfc707cec03b72581fed950907fb259641067e819eb00dec707da41bef066f81bfb06fcc1d71070a41d63bac974a04b065dc1ef0001fbf44de41bf1075cc1f6706fb419bc070ac5071bc1ab700a7644041e7c06cb819b906ca819f8075b81c26181c30066f81df4ebfd98a041bf10ed974804197307cc81eec1c18b8079a81c20241cfa761067d019e500dd4907d8c1be9066e01c6307b9c1cb106b841bed075bc1c2773d0076312041d6a070883ae1ce01066901c2b071dc1deb07efc1c71241d25073c4a061e018797b50a4310806d321ce81a4b873a041bfa0feba4807aff7228100536d06f941d3507cec1be1066c01ff70759c1bff065f819b60a4070941c6306aac1e7907ee438019ba067b81b250eba73807fb654a41baed98a040122079f51c030769c1d63074c4ed819ac064a0192b07fcc1c2306fec1ac3b726201071e01abe0f6065e419b5066c403671200bf0075432051b41e7a 0x1167069dc1e2407eb81a3c073b01b3407c8819b5078881e300a188506aed9fd5b05ebad964a05e069e5f7a50606a36effd521090460621c19000aa3f2071a81dba07f801c66068d419b40a0f19066841eea0a1e81ce007d901d3006406eb01f3428b07ea81dec072901caa073a01b3007bf81dfe078b02a6ebb65281068e41a21067caebf15281070a81beefc5210906d9314ac100ba64604f44c3580028320a43ec071901db407ee81c60068bc19ae0a0d81f624c197b07b91e06e981f2c07cb8029d0c4100b7434042872072e01f3c074a0029d4d0100a7651041fa0072f81b2607bd01ba0076f81c76077881c7a072801a2e0a1c81df0077d01e26069381fce9019f8067a41c2206f99b8c19fda84c52b041ee100b864404706491ec41a6c0feb87806e3b65281b86ed5b047943d52b0725354ac13003e00699419f6ba6ed5b06ebb65a81fed52090659354ac10028210733bb69c070cc1da307ea41c2f067f8197d0a0941f31dc5432904196907ac8c06dd01efc00a7436041caf06bdc1ee506dc41f7d076cc1c6b13e067fc1de50a094d6b2fed942904e00dc943041973a7c943a041a3b6650688e9f190e81fed521904036a1941c64d52b0699354ac1baedc6a0419e6001ff53af07df41c23067c81c7d07c841c27076a41c610719c19f5075dc1e2b0799c1ff907fec19e00636c1b61))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x100ed52507fb4842410e90f486c101fc1bfc210c4201d96432906e3b25281064fff94c4241065dc193cc96e53b04076f072066c1bcc04360a80a0901caa069e41d2407ea01d7206e881cae078c01ce8077f81eb20a2801bf007fb81f781a706add54850a3981ba407eca90f14ac16fa73000a8432041c3200ba845041a34002878432072a81dfa0a0801ca6069d41d2007e901d6e06df82901bec07dd068c1ab3078f9ece9f218e8107dc41fe90789c1cbf078ac1ce30739c1ce9069dc28bb07fd4287d0698c197100b8742041a790eba748043b69d201069e402a18d01ebaf98b0438c1fe9f618e8107d9c3fadd20107e0ae72316fb7ed83a060f658a81a7d963a041aa5069f0193c06bc86d52b040425078cc1ff3071e41a68073cc1f77075841c7d077fc1cb700ba744076e90ca410658c1f7f06dc400a1a10882e81c7a077a81ff0071d81a65073c01f74074f81b6e07406ef01f6417306a8c1f6207ee81cf806d801f2e06ee81dfc072d01a680a2b01df8078a81e2e0a1b1807de01a99069a7c984a05b9a9f210e8154b0f10feba78043ae9c6010699eea3152c100a8712041a6907be01bfa06a85bdc193ab84c52b05f983ae10e010adebfc98a0721354ac1c96fd5b04500283c0ae3f6071b81dbe07f901c6a068e419b80a181d066941eee073901f68074c81b6206806ec01f38 (cond (Nat.blt j 34) 0x107fe01db20a4e01da406fb01fba074981e7607a901eba31be8b06bdc2c85942c05060061841b2a06ff819b306bb01afacb86329077218ca410eb8648044f801620a84308042a10c60106884182806bd41825cb86429041ca10eb8638041d84e772190a410028ea13c4a46f00f6071f02e9cc60107ffc2871073dc1ae60769c19f3074ecf075c41ff5076fd0075e5106fbc1cfb0a19c1e7d074d48a01e6b06ba41a651e6079e41d310a4b41be107ebc1eaf17406bac1b290bf38b1819a90608c19a40608372590a41071f29f258e8106af36a190a4106a0be7c18658f486c1061004d828e447e07fe8286c073c81ae10768829948201075ac1fef076e41cf5079941ae3068fc7801d7306eec1ea507aec18300a9431805eddcf83ec1bec623302dc02e991016ae9bf96c1780ca8432904a00ba844043d800a2f11d84b81ff20e8071b82864073a81ab9074b83b6612010758c1fe7076c42a54c601075a802a5510106efc1fbd073ac2837079b41d251f8078ec1ab9068d46d81d770a3f41bb1079ec1e7f07bbc02a50c81dc9432904a066d487ab1802190c01843921b041aeb065d02e18c601065c4ddc96329053068a4065600da84504900285e95ea7290c4241004801d3e0a95418042835072ec1a2606e941da9070f5fe01d90420143a951a04015040c1077f804630a1b8ed96a0403fb5541 0x46cc1a336839828e3061f81bb7600601dae07bd01de00a1914071809bf2e54ca41013c1d1a9581dbe0a18829b341123706ac81dac07bc09c0b0dc9218041a200699c1c2307c94e075f41f21b86dc5b04c07bf01a3f06c808070f0021d0cc1078b41e250a1ac9c41dbf272237a84dc3b041a300ba8418041ce10a60698106148281841920b04782a1770ac127236f005fc21948201076f82862060f42830081e28067b01a2a06d881820067ac1e4017d078a41c2307fc418767fd061972a190a41061841aff072f804e317b241ef900cba87041d703c5ec1db00a0d00314c841fedc3290489c8b81b61068c41f3e1420a0f01837078908c81bfe067948cc1b3c067980072c4369d8601a74dc3b046012f01d94820106f941da90a0b4296e0ac0ed8748048b41f663a1067801863077c81c2622ca4b763a0419be168001df8072b028360a74108041da9416520a0429d90601012d029200a2881d2c074a01eae079f01af7069d81db8076881d6c075982826077c01c2012607f0a5d41db2070c81a2c16a079981e320689372484241072ac307085d2a54e8106b905a42901b33223224226066dc04b11690a1fc1d2506bd01db50769c1bef074a41e790a3ec282d0f8101b32ba7c54b0488c29d0c601066d404ae1660a3e0282a0f512007298287c074881af107599a075f02820077a81bfa)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1068c000052105042ac1a6f06894290b216520a041e2b0a2bd7073bc18be063d0e849520a05efdf80a0a2908072a8197c141f3a077c02a1d060100a874405ec82a104201014e01f81afa077d01f382b826e682947c49ec1bb907d981aa927e06da82ea1020127e0779c907e070ce58f14ac1068e41a64068ec3ec01ed535070078b4286b060b01c730a184019480810739829d8820107906bd42807b01847cd50a2bc306dd1aa821d0c201077981c3c070b81aab07cc09e49e81a33275014c42867060a01c6f0a0f41af3077b41f312b10a95208049981d6a07d1e9073982834101f2e07cb01b60273276077801ae827700eda84049dc3b61c201070a8052d1e50778402a1c0810eda7080418b6a7dc64a041bf827113d643c52b06a2d90e81062e499c18a80149c6fc1b41de307c9c1df50a1e41881dff07400dc982046fc29e926d0660675c28ee07e981f3607c9028ec076e8aac9c135428a2079a87061f41c64062dc1d90c20106dc89e018a52a206288d94d073fc6eceb003b66101543c20b043b618e0186dc54a0401b85200a1f01e64066076f01f2009652080429e2266b96dc5b041f20077b02870641a2407006de81e60a7b954a069ee59281068869ee192810a8641804ab95dc2b059254c68106d90b37f531c20b0428e786dc53a043b619201013d1a06ff81846b431948201 0x42a2207ab81bed00a9855041dfd069c83d81a7026216a54842410a590293e5f207bb1dfc1ffc4ac3b64ae5a7952dc1b043b655201008f56941ea957807ddc1be8077e41a6e0f2069b021829610a4ed7bddf01ff97fc3b3072a56901fa50620719c05a423c079b828ee0063207041e7d0f006ad08f029ac5275295f0a62c60b0698f182c1068c01a620a3ec1a6f141a720a0bdeb4007a901be3079a828ea57307dc01f72072983b41ab14b6141fa00729262e9d281cba632905fd5d0e98ac1068f828f7008d15f01ea006efc1f280699429ae2c29fe0e900dc984041e6b06b9429f36ff0a2b41e7d0a5f01aac070f5b241fef071d41c6dfa6542904385ec4296a461462070f81ea6070b118c3618860116a7290a7d5b982825a9754190403298981b7d865a04196d875ca2b042dd48601015cc8ac1c350a4fc1e630a1e41e3d0a2f41a3c0a696a5950e410a7a9bd81de6079b029730bf06a8c8ad6fd7b8ed0e81dd97c4fe55c41c3607a0ed9658041ff9963dc2b04d0a3a81a3184b973a0612e58e8184b953a057be98f70ac1cb9620904ffdabc3a97543904196d4667b54674683367fc01aa01a396a997da65a05054c82811f2087410805d2588681007f01e3e0a5941a2d068cb1950ca41068b41a3397dc65a047b401f9078ac28ab078ec29625ee0a0c41a225ae0a2ec19f0068be5d698ac1) (cond (Nat.blt j 38) 0x44b51efa9d0ca4174a631a042bc3a403b69d81631c20b043b5d520175dc63a04007bdc287107be4287307df41b6c0a8fc1be80bb00a6215076e9886410a3d4032984c1076915e42e428a0101d6213d00cdc19f6019f9088067d67c019f3b7eea281019e95840679edfcb6a040677edcf65b040675ed7f65b04032b954dc3b040329854dc3b040327854d93b040325076c403247fe00c8c1ae500c8950f18ac100c8150ee8ac100bf950e98ac100bf01b3200bed50dd86c100be4187200be150f182c100bd950e982c100bd1ca402f3066ec02f2435210a040638fedc8690406365eb018d57c80634079c00633079c40632368018c4bc406302a4018bcdd0062efed765904062cfedc54904062afed6549040628fedc639040626fedc539040624fed95390402ba07bd802b97a500ae02dc02b7fc654390402b567900ad02ac05fb5a1017e90f405f9360017e0ab805f7138017dbfb64ca41017d09ac02abcb543290402a907cd402a898543290402a6f6543290402a4d6543290402a20a800a858cc05e856d0179cc8c05e64e101797fb6486410178c8c005e256601784bf005e0467016fffb648241016f7fb588241016ec7fc05ba4e0016e7fb644241009bd950c4241016d51d000a7e81bfa0029f700986470400a7d4026190c10099d8c0026600754310402647b60098d9a002625aa 0x107ef4b07d8428bb06ed82aff0f20adbc2b250b8282a670abd81fb70a8dc3ce98f18ac106eb5ce44ac2a640aaa058580a5c81b6806dac2a3c753c62b0418bea75c60b0418f6218750a041b780b9821807d9484241341c5098dc52a041a89c8007ccc1fb53dcc81f390a2cc1bae0abdc3a82b670abf42c0296b07efc2883e0371d52010087540041b41b3f284883f03a419018ae07a985a61b0459818b4b9dc54a04296f6bf0a6dc18b17e494dc52a04506bc10e1d4681438510a05d47182c1001bad06ac02a64063a01b6b521c60b040075f05dc007e8c2a2307ecc1ba24e7301b7a0a8cc1d83b04f41baaca7f65b042966001db1076b47f86d00501fa606dfc4ac1fa00a8800194c9c10ab9c2e81f2707ca42a7f653d02f034e30a4a41db30769e9948424112b063ac18e9001f290a28ca0aad81ef50a4841f7d0a7f41b7c0ab942e01fad77d7b40dc80606984ba63a05cc4293a075f000768d5ac1da94690a4f4a88006de4e7b107007c90287e07de829fa12507ea82ab10e806d0a4901de606a9c187b0b6075d02938142a7a07d501efe0d9754807f298ca41063aa5d698ec106db9fc49c818bf001db207c88287c07c80287a06dd43902920061dc2c97881d7407df01de207e981a5fac1b2116729eb41b0287e07dd829f6121238169a984329041d6d2700a2ac18bd076bc4b5fbc036e98c1)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x106b25ce4031cc94195dc72a069771ca81a8dc73a04196eb9eda5a0652ea0e810feb94804094a721a05521c86810ed9418042550420194dc73a0653720e810669c010c4081060172831c60b0419236ee6f0001b2307e5c3e42002bbb0690a8a41d4adc1fe3077cc1d6e6fe301bf40acb81f7f078c5de028fd0da75480418f10a6c028f800ca763041f6f0f5585a05884bc3d1713c0e067d063d1b9c1982cc1920063ec869d4b182c1752c61b04306cd829b1061cd9e9ba818f6318520a04186c01b842610c20167ca8dc54a043a85b5bc1bfdbcdbac084a752a05cb5af4007dd028ee1260aca41fea0a9a95079a02a6476d06bdcb76107ef82a2c56b078f02a267b2060a03b829fe063ac1eb006fa5a8c3dc4e44fc1f760a3c02b21ba7d65b04b06eb8196b20707dbc29bd0a68e52e9ce810a9d84c5ca82a199e13714a810630aac421c8420193ba72a069cb186c10028f9355002b2176506bbc30ab881f6207d9836610e012dc8c0076901da22a20a5f82ae0064c81f64006d819210670768c388a8400abdc1f6a0a3981f3a0a9c01fe4482ea152010abf1d80183207d9c28e106ef02b250f80add42b2b0be401fbd0a8f43e48078ec2a370a9b41bb40e30ec1320a9ac2aaf0a5e6e9f196c16b0063941afb20031d4d4100c7525042a60732c60b05baea1718ec11a80a5e01b646ad002a69 (cond (Nat.blt j 41) 0x51f42aee0aa8828b80a2889e53ac0081dba0a0c4b901ca8002c26070fc2b790a3e0286007fa82ae00ad901ca7079d1f8ca078f8c88036611010d98418041f82b3e0f800db94304021d0c810bd07ed003f299410e400b98400429fa0a6f85c829f806dfc1a25126b8dc65a041e330acac3661520106d941c28070a818fb001fe10acec1c7e079adee82bfd0a9cc20709c18b7076078063001fe00a4e85944802a7c0ace81c7d079a85c819371a50ed7b91ba070d450afb82ba41370a19828ee0adb42b6f22d0611296a60aca01c280c2b360f007ee9aa01fae066a018fc0a6e829f406dbe152986c106fd41be7063e0007ef829381700ace01c7b16307ab02aae079a019350fe0a9e9edc2b6b22b7d9e029bc7ab0a3b028641270ac981c260ab89a901eee1a91b8070cc30afb02ba21351e52f656d081b429ee0a7b01fba6a606f98197f063e9061d9800a3ac286307ef42b37071e81e677b60ada8293716f064d08a9e1260ac941c251b7070c8025951410afa82ba01331610fc0a9e0bd15adae02bf63f30ad844d81fbe0a4e1a8aeb71d6810ba5218042abe0a2b04901ea80aaa81eea1a56e90add84bc2b690a4e01fac0a7b01e6c0a9902bf600dba7305c8c4c456f40a6cdbc4261506010ed854804196185dc72a041bb873e721006f029eb0eda848043aea12012756b2feba76904021d0481 0x14ee076ac1f2134e07bf41da80abfc28ed1fa008542505aa21524cac10ae8c2b65587987c828b90a65218045b45e019818400769c1efd24a07be4287f077981fe71f009a945dc791016c001da607bf08241ef8077d829fa0a28029e45640a2c82b360a3a02c6e0f200b8544042abd247b060adfc2b7b0adb41d330a48f2a1486410a4f1cee14a8174b852a0458c2aa6074e95941b6f0a5aaa1b656c10748c00b1fc1da007bd802e6144100ba953041ef00a7c828780a6f14f028760a380297e071e85109f95841884fc006506dca12a54a8107ca1dd82b36069fc00a1cc28bdca8520906a1764ac12791f30029ec0a2902b2807bb83b614a010ed8538041c802614cc106dd479028eb4a30adbd28a6148424123f001df40a1acbf91a81d730a1b429b15310a1fc2b23075c02ae707ba428b50b0e401d949c100875230429630a4bc1f630b1b4021508415f63320b65208041cfd0b1b8a9c6daea484241481b6d5211e807ae21d6a4ac113212e1e6875b92b054bcbc6a1b70ac15310a6ed4c0b8ae1764ac1346e615364ac10ac969bb61681b6ed85a042877169dae4ac10a6c81cf506664ba83a051d43fad920100029d90810ea7648043fa9920100ea874052b800a0d8ba50d42c3d0a2809d81b3d1b7073b3f24842411220a1a42aed0a9641cec853dc2b0429f80a6e829a8a4b853a069ae15281)) (cond (Nat.blt j 43) 0x1862dc1b040239260077c828ec0a8c16c0707d90d1b35b5a8d954a042cb907107cec28e91b63760a5bd9bc1f610a98c1f6d37c0a4cc5cb85219042075fc2a3c5ab3325a1741da7008f41f6b075c5fa4296f438520a04ca000b2d48d01ded0a39c2a2b5ab00da953041f3e1c6b56bc1b01f360a3906c4dc4296a5bc23a66a07cf02a3cb8d954a042b2377d07d9c2b35006432104293e3750a4b0c88992a0f64ac10a006d9c232b0a8d41d7807989fa81bb312206e90037800a7434047ad5e400b39428be0a4a029b20a5f8bf81d740aa001cc1e660a2f4dc12f028f10add41f3b0a49c2cad0779402e1954106606707cd9e075cc02ea18c100ba853042be60aae82a7e0a9802a2e5256002a151010a8a7b854a042afa0aca02b220a4a15c431a50a1e82936073f530add020b38429ac0a5e089828ccac007ecc1dfa078f8007cd018028b63694b50a48029680a6902e9000643230429310a76308040194c001242bab075a68ee14a81a3b952a0402548541852d91b0614b706c11fd23c23b07c80025440c10a094ce81ab007d8429d0c201001ec8f878828ab33e101fa306ad81e76079c5ce81d6784d962a07258842410028f21f70a6c01efa073d0cd4d80292e001f254428bb0acfc28a70a3c42ba90ad8e92e54e8107406e8e14f64ac122722d2ad0095203040078b028a3336645074e829f7 (cond (Nat.blt j 44) 0x1078e829340a9e17e0e5310a8801fac078bc99d6f82b7e008743604adcac49fc1b612d0c5942c1066ec700c96250658b146c1076e41cb4921c50b041abf73a921a069d314ac10ace40076fa93658a810eda4380400f70adcc1dac06cc81fff0a49cee81e2f0a3c419a24ec432079a81dbb075b0c381cbe3400f606cc41ffe27c07ea82b780650a4a02a6e0b2f09e82afe078b82a6c5ec2b923d00da96304036e58c10a490edd48c28ee0a5b829b6076e8019484010a952180428660d9521804025484810b96218041ee523406cf8c9caac036d48c1181db55aa07994a909b028f43360ed8718041f3f962c50b056a8cb41dfa241af3075a02ba6065dd09c1e3f072cc1d610a97318065cf14ac10028f93ac4f80a58c2a6d0a8ee9ed486810a3c83b69c6010da8718041be75762645a4a8d964a0436590e013b307580026907ddd7079f028f33a64f2077ec28f50a8e56e42ce3077e0989067907db41f6b0a9b561e01bc5be07b2cacb8520904286c27f0c29fa081da90a9996d4cf16ac1ac0075edfcc2979068981be8008fc9981df80a3c82a365b6341f6a4c6e56ec80b3801e01f620a3c06f4df429763a34ef0b3e48f99d81f680a9a0da41f740afb840769c1d7a7f20a5e0cc81be5061942afca82dc1b05ceea0a81002be526307dc42aed0a9868ee18a815af3365a50610a5d01b7433e 0x12bf23b23707fa01fe600db93304efcfe98e02ae50a0857f4f982a6b077dc1e240acc42ae11e9d2e4ec162f081c243fc0a2981c262ee12b0029e7863d92b042dcbc828e8001fb90b0942c2b0a5a4ff0297d0b0842d39070c01c660afdc1ffd3f60b1fc8d8f8bf258ca41a4b863a041dba0acac1dfe002c22079b829680aab18b0be49f418818c29663f95650a5e82bfe0b3e8ad0ad41c64070b42bf4377076e692e58e81077f02b29004d02a01eed079b029660aaa98a8bdc9ec18018429643f75632ba07fa02bb60720a0f0286206dbc30b1c02ab80aa98293e62f081f2f078801c0ebc2ba64220aeb828600ae07bac1da907ba829262317f33f10bb07ed01a4ba800a58cfd95882d33076a81ef65f35682b15f101d2b807f982bb40a18029760afe81c29079a829640aaa18a0bd49e5e0a588fd55842d320b1c01df97f907b8c02a19441341da85eb279281ebd64a952a041b3dba9d95b049d17af6e94864106df4b90ab0b881b6e5ec4f407e8158c03b699010613ea6280ed6438061ea48681874a52b0593724a810b0a4d00fad4deeb725a81ba6dc5b05790a90012506d8029353e8077b01837078f429370a9ed7ec29690afb41f200610c02ea1c815ff07ab02aac2690e006c902b740048c1efe4a60adb429333e6077bc29670afac1bfa077a81eb40b2ef6e9d96410b1801b3d070bc282a))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x10b1c42c6d3ee9354ec106ca4b973a06e5b14ac11c2af00adf029a8a84b53b04ee42bef84b972a05c86542c10a87218061f718a815b4778181cb73b71028a9141ba1005e01fb2b84d53b041e7e57e87dc63a0428a6076c18cb142c106df56c01b7f849621a0400a68d0d8cd81eab0ada42b6762c078e81df6001f2b3350b5b029a24355a12b80a6902ae80b5c81eaa0e67c2db90b2902c660b1902c620b0f829ba0afd130096435041bb4282c2f009632304bc5414442d0b2d8ae09b41faa00db8630438984b66428770adc42b6307bb41e3607ac81ef726a07d8c1ff9fba95090400a5f50c01fed07efd80029b00b0d02a2e0b5b21d2e4ec10a0bc2af3071e0af81bf40aa8d1d1d2e18e81280194c401070c82a7f1b2005a0297842b57707a80297a0aaf98f829ac0b0c02d68070fc2da12e72c2ec2aa02e60b507fa9bf8ba49949841ff207fc10942af46630abc82af00a0b18a2a1364ec1cb85329042a741850ba7418042ae974a853a041e2b122077f8fc01c79475078bcfc81ab0071d0bf02b660b474ba83a0400a6982c2a070e4b841fe40a5c82d48fcffc28260a9c029740aae052e319be07635424422070a82a7420f9000a2ac1c2b2f3130002c2c0b0c82c72079e029720aad98d8c8ca9c1b029704230a6902c280b580c981e2c0d9641804a07efc72be0095321042c42a760ab6f4 (cond (Nat.blt j 47) 0x41f7407bcc29ed0acc5ac41a840a7a50b8df82db50a7ad1f97a8c851e0283b0a0b4dc4dacce42df4641bf61c2c250aec42baf67407a8818ed0c2f81e7f07aec3902cb9a4dc62a057d40142baf07dc829fd0b28429e947c5e80a79c1a10b11d828393370b7c81cb00aeb41ea007da82d7107ec02c355c1e6e0a3a4282b0b7882c3b67707bc4df19c81e300aadcdbc38c2e81a7442706fe4ed41e790a2e429eb0acbdabc03b6a5410b6c8bf81e730dc6218041d6d00c9627041b780ba4230bb665006d41f6e0a78c1910a029e54785e44720a0d4ccc2dee4c1bf0061d0ec41e750a2d428270b6f82c376730a79c2b2d0b5ec032d48c136436a502d642fd07fe82c303770b6b8be82b2e2433d9a97078ad088c0ac9829bea8b964a041f6a4a2075a401b206fb42c2e0a7902b2a0a6a829e24750a9d0380d9ad8b146c15ec0b2e42caf0b2aee9354ac10af802b220a6eaa12d8ac112907d991f41e24073ce5cb146c1a3b972a04036f0b69829bc46f5bb2f20a6f82b240a691799d3718a8184dc62a06eb7192810ed7438042bfa0abe81efba8b974a0400b088da41ebe06e858fc2b2c0abea9d2d4ac10a6bc02a1d18107ced1cc1d3a0068c29b346607fd56c8282332137f0798cbd0283f0b18cf9029b50abec2d690a79c2c6bb53c52b0428a40b6ecce02deb00edc5504c90d902d7b2e70a5e42cb3 0x429776616f71ee1ed002b300a8a02a7200c5203059d919c0701faf0a8e82cbe0aae049020b4a02ce80acb828ba0748c007eb82df50a8952e1890e3ab07cb42a270adadbac291e1dbc1ad42ba12963a63b846e2c2e340aaec2ab71230b8c82e3a6cdec2aab3e6181ebc0ade430a48c292100a8644042c6e1c00a88d2d98882a250adac2ab53e3cb9521904ebd1b1b94031440411766ba0709000a1f8ddc2a204b35ff0a8d02cb827407e846941ce70a5a8f81bb4eb44e8297a001f270a7e428790ad85aac01ee070a428fc0a7f92c436a10e01063fc2ec1eb407fa02b71468007b01fa507c9029fe0ad89b88ebc29fc4af5fb14e8aa5b716c10b8a1107a5029f943e0b794cc42a2f0b2cd894031949c10a3a0031951c16200b88828ad07bd82cbb6e4070908f418a80b0ec18001e80b894e07e841f200a7e82b3e6be0774429f643b3ab0b78829f84ab5f732e0a8b02cb00b8c471188a57718a810a3957f828ab0b2e41c2206299e0b0e6a37192816e10a7c01ef30ace99fc007df829f30744380a7d42db100c8503043b6142010b8b03b6542010aa903c02ab00b894807be829f40ace1ae0b4a55f10ab802de200c6321057f0031884c13600b3c82ce03712e42e60a3b2a5770ac143d0b7e029650a1a42a55020133c0065200042b696b800c5405050819f08c1abc2b6007a8c9804985c401bb)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x107cec1f3c072f1bb028a0072cdcd85882bb6124060b04c96dc49848ccb0007f982a3d4f063c18de0eacc3b30a3842caf1c293b3f00b89cdcc2ba70a1a4347b143eea5b152c1001fe40a8ed3b98e843a90711429370b294a3b10a2fc2cad582a390ba47e3ee0b894dc42a3d0ae8c2ba587dc64a041944f8297c6e00ad74007f882a394ec63808e9cefc1bc30a4d483af0a2f42cab079982ba347707a8028f36bf6b70759d984006e0829340b28873ae0a2f02caa0a4d81fe107d802a3a0adf9bf82dc1c4fac2e2879285a6dc8d56e8002d863ad3f80a2ec1b42abd2ff07f801f3f0a8e42b7d6fd0700a8dd3a98d82b7f0aa842e270b980e9590aecdc89b9c30acfc031484c13f6542e733b73e3073e570a6c01eed0aea9281be46adbbc1ef5001fbe0a8d53a18d02e3e3a30b8f043ab0a2e41ac2abb0a8dc2b7b0a9fc1eeb38ef128c207bb02ba947f6f84ed6ee07a8400cea828b80b298f07ef42e2407cf02a360ade9be82cc1b566ff6e407abc021908417200a2c4ea81f381632a74b2001a01fbb07ce82a340ade1be02c41ac2a324e56310ade82a660b3a82a7c07cdc2d340b3d82cf40a9a828e6ba95329042aaf0a3e42923074b929c28ab0ace5bf06c81d3228ee254f70ac13f1a6ed95a06dbb6568176ed95a047cc39d9060100e764405bb8019504810adf82b2e07b8439d04201660 0x142d07afcd982c695c0701a09f81c01bc1aec08de0cf02ce40b1a0cfd0b02d6e00b701bdb06c0a743433d06980237106fdc406cb018ef07a88600181d06d06906e789f01a7f3a707acc2d220b5b195370ac13ae32d47507b882bf12f34730087195d806906706406c27a781ae8338068f42910c4db81bbb06fd36e9882413f506ff81b280a3cc28b7079f82bef065baa5d482410a2c0ca8fb83ae5d60107af42d670b3fc1a6c063b81eae00542070428a6068a81a6e547320a051f418e90024cfc802735c19420b5942d630aae41eaa069d81cac3343330167c18c191150185a409c80319484107aacdec2cf700c542504fecff8e8cfe42c3a0a3f0021d510107ad8dbc1bb00b3acb9eeb714a810dc520805eb81bb574dc52a04dec1aba0b1d0406780c8c2cb83220af8919262dd528146500db7510438cdb004db2693ac3630d9743804c9806096499d13f50b0c6eb71968198ba54a042bbb0a1f418bb2f732333f0034260091cc940302ba600b0b6940282e2a00a0ae940242ba60090b3f4030d3b700c42600b42600b23900a9845040242a210080a88801c2a750060aa900142aef0040b6a400c2db9002079bc007fa01f673f20a9cc2a610a8fc2a3d0b3dc2ba54f272563e0be4a207807568e3b50a38c2cb1242937074f0293d07ba883e53ad0dca82a390a2e42ba3fcba95905b9c1c6e) (cond (Nat.blt j 51) 0x42b382c2dae4674a407c8ccd01c7e00a7423041ba80a4ad480fd81b66470437065ecfc92c019aa06b8cfd2637152810789028ba065b42db80b0c262e90e8137507543a521a041e60002a01e41d82a4adc29819460b6a5194296306d88fb51925ee996814eb3ac46b078813b42db407aecdc800a70a607507400dc972042b300c2da646147d064a818a1974c62b053a10bc007f0a10760712b20a40a00a30775524b8372069d50b01b2144e98406fcc1c2c20542e060f50c828f00669d0a01aa70a3b02cb03c292c0b0a0d9028ea0b6882e5c860107ba12e41be706aa42061d91a12e12f14bd2e92ec18bc062ec1b6b4bf428078a81923071c8506495fcc1cb9001d02881bc1fc1f5340dc0f06fc50b0d0a4a82c260a3a028ee06695098600a6321040328c84142e3a2070a034250789c1920071be5d370ec1071edfbc007107907e07d07b06b0703cc2c90a4982c2233e0b5f0db01bed4280a3901a6f3a00709828ea066850881aa10a3982caa00ca625041afa4b106d8021d5020107bc01e754bb11aae5d2886c14bb00ca213050e52bc18b34b1001981e25d770ac14bb43d654c20b0400660680672a4076dba6329041c7007ae8da82d73001981cc1bc1d0190a881aa507ae42d7242d3b533447c07ba42bf82fa47a00a841cc2de13e400db973042077a92d82d7e4b9001c41b81c0d802d6f 0x10020c2cb20030b8475003082b41be30030b6dc00c2d829760020b50aca40082d3e002cc2c82c028c2ac2802b3d402db352606db01bae0a0d519d1b8ff0fdc2931101e81822070881c3b064c01a4193b43d0b7b4ff8eec293b47e0a3ed2c82c370b3e52c6e771968183b952a0400b00af0a00ace8d5233f90b6c11ad298a20025d5101081dc28f53ee0b0cc1942937002b41f81ec1a42b81a8af01fc83ff))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1436]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
    · revert c4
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,true)],[(2765,true)],[(292,false),(1436,false)],[(292,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400af00fdca20400ad00edca40400ab00edca004006800edba40400a700dcba004006400edb9604006200edb940400aa00dcb9204007f00dca940407003b6e101002900372e081001e40372a101001dc0372a08101400edb760404803b6dd01001e80372dc81001bc03729c81001f403261c41001ec02e61cc1001e402e61c41001dc02a61d41001d402a61cc100000027c100edb6404006900dcb62040780372998101c00dca6404034032618c100b00a98650402c0325d8c10019c0321d8410019402a1d8c10018c02a1d84100185e00987650407dc00987630404c0372d50101b008765504064021d94c100d00dcb4204000000bf040372910100f009874704040021d91c100e0087645040000008f040372cc8100900876370401c021d8cc100000007c10098727040000000f04021d8941001d40310c941001cc0290c941001c40250c941001bc0250c841001b40210c941001ac01d0c941001a40190c9410019c0150c941001940150c841001940150c54100198029084c1001900250854100188025084c100180021084c101e00742130407001d0844101a006421504060019084c1016006421104050015084c101200542110404c01cc848101100732100403c018c848100d00532120402c014c840100918010c848100710010c840100000037c1004210304000000af0400c84081 (cond (Nat.blt j 2) 0x10edb8680401e70dca8680401a40edb7680401e30dca7680401a00fedb580401bf0edca580401e60dcb9580401bb0dca9580401780edb8580401b70dca8580401740edb7580401b30dca7580401b10dca65804016e0fedb480401ad0edca4804016a0edba480401a90dca9480401a70dca8480401a50dca7480401620edb6480401a10dca64804013e0fedb3804017d0fdca3804017b0edca380401380edba380401360edb93804017e0dcb9380401730dca9380401300edb83804016f0dca83804012c0edb7380401740dcb7380401690dca7380401260edb6380401650dca6380401220edb5380401610dca43804013f0fdca2804013d0edca2804013b0dca7280400f80edb6280401370dca6280400f40edb5280400f20edb4280401310dca4280401e00ba32180401be0e932180401bc0d932180401ba0b932180401b80a932180401b60b832180401b40a832180401b209832180401b00b732180401ae0a732180401ac08732180401aa0d632180401a80b632180401a60a632180401a408632180401a207632180401a00d5321804017e0b5321804017c095321804017a0853218040178075321804017606532180401740b321080401720a32108040170093210804016e083210804016c073210804016a0632108040168053210804007400fedb40400c03fb2d01002e81c003b72c01 0x13afc9542190403ada9542190403ab98542190403a9f6542190403a7e6542190403a5c6542190403a3a654219040326cb87609040324321a9876090403222ff98765090402e0a9864090402fb98754090402fc2f998762090402f798721090402b89862109040371fe4210904036ffd4210904036dfc4210904036bec42109040369dc42109040367cb42109040365fa42109040363ea42109040361ca4210904033ff94210904033de94210904033bd942109040339c942109040337a94210904033598421090403339742109040331f64210904032fe64210904032dd64210904032bc642109040329a642109040327f542109040325e542109040323d542109040321c5421090402ff95421090402fd654210904026d0fedca804022a0fedba80402720edcba80402260fedb980402650fdca980402630edca980402200edba980402680dcba980401fc0fedb880401ab0fecb880402620edcb880402370fdca880402350edca880401f20edba8804023a0dcba880401ee0edb9880402360dcb98804022b0dca9880401e80fedb780402300edcb780402250fdca780402230edca780401e00edba7804016f0ecba780402260dcba780401ba0edb8780402220dcb8780401f70dca8780401b40fedb680401fc0edcb680401f10fdca680401ef0edca680401ac0edba680401f40dcba680401a8)) (cond (Nat.blt j 4) 0x40426fe97659040424ec97659040422dc97659040420cb976590403feba9765904043aed87659040438fc87659040436ec87659040434dc87659040432db87659040430cb8765904042eda8765904042cca8765904042aba87659040428425f987659040426423e987659040424421d9876590404223ffc9876590404203fdb9876590403fe3fba9876490403f9a9875490403baa9865490403f83f598765490403f63f3a9876390403f43f198765390403f23efa9876290403eda9875290403ee3eb98765290403e9a9873290403aaa9863290403e83e598763290403e3987532904043adc943290403e23bfa9876190403e03bd9876519040436ed94319040434cb943190404323b79874319040430fe6431904042eca6431904042c374986431904042afe54319040428a954319040426a6543190403a9a9872190403aa3a798762190403a59875219040421fec42190403ffedc42190403fdeda42190403fbfca42190403f9eca42190403f7dba42190403f5fe942190403f3ed942190403f1fc942190403efec942190403eddc942190403ebcb942190403e9fc742190403e736998742190403e5fe642190403e3ed642190403e1ec642190403bffa642190403bdca642190403bb32098642190403b9fe542190403b7fd542190403b5f9542190403b3e9542190403b1d954219040 (cond (Nat.blt j 5) 0x1017b990e54ac1015d95ce1da50ac1015c61ce50ac1014ca18e50ac1015b61e590a81015ae1e550a81017890e550a81017810e1d4a81016f90e1d0a8101599da150a81016fe50bb06c1016f650ba46c1016ee90b706c1016e690b246c1016dd50b246c1014de61f186c1016ced0b186c1016c690b186c1016bdd0b186c1016b550b186c1016ae90b146c1016a650b146c10169d90b146c10169590aa46c10168e50a986c10168610a986c1015fdd0a946c1015f50a9d8681015ed0a994681015f2168c8681013f13e61da546c1013de1ca546c1012e218a546c1015c610a546c1015bdd0a546c1015b590a546c1012c218a506c1013ae1e548681015a93a61e4c86810159550a186c1013a1da190681014f950dd86c1014fd509d86c1014f5087242c1014ed087182c1014e5087142c1014dd086d42c1012e92de1da542c1011e2192542c1012ce1ce542c1011d218a542c1012be1c6542c1014ad086542c1012ae1ce442c1011b218e442c1011aa18a442c10148d086442c101485085d82c1013fd085942c1013f5085482c101283fb61da41011fbb721da41011f3b6a1da41011ebf2a1da41011e3b2a1da41011db6ea1da41011d32ea1da41011c91bfb261da41011c11b76e61da41011b91af2e61da41011b11a7aa61da41011a919f6a61da41011a11972a61da410119918eea61da41 0x61f725a8101ab1aa661f29ac101aa9a9e61ee9ac101aa1a9661e9dac1019a25dbb56c101a921dbb56c101a8a1dba56c1016f5dbb2d681019fa1db716c1019f21db656c1019c1db72d68101996e77296810198ee37296810198663729681018fedf729681018f6db729681018eddb729681018ba5db256c1019aa1db256c10199661f196c10199a1dae56c1019921daa56c10198a1da9d6c1018f661e996c1018f98ee1da616c1018f21db652c10189ee772928101896e37292810188e63729281018869f729281017fed7729281017f657729281017ee17729281017e597729281018aa1db252c10189661f192c10189a1db152c1018921dae52c10188a1daa52c1017f661e992c1016fa61a992c1017f17e61da612c1017e97de1da552c101796d7728e81017da1dae4ec1017d21daa4ec1017be61e98ec1017b661e90ec1017b97ae1da54ec1017b17a61da50ec1016aa1a590e81017961e550e8101799da150e81016c6cf728a81018e190f24ac1018da90f18ac1018d290f14ac1018ca90ee4ac1018c190ea4ac1016d661e98ac1018b250e98ac1018aa10e98ac1016be61e94ac101899d0e94ac1016ae61e90ac1016b21da90ac10188210e90ac1017f90e9d8a81017f10e9d4a81016861ce58ac1017e1d0e58ac1016815f61da54ac1015ee1ce54ac1014f218e54ac1017c210e54ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5cf54f93e1af13d83eea1e015c03725541edc9509077254ca41edc9529041d7b714ca411a2ba8c53b059ad8e47cccdba7659043ee9ca010fba7380402a1c88100a8730069f218e811fb1ebedc8659059e83f720e012b74bd83c942a07727952c101c953913b0bf0184d883f7262011419899c025d94c1edc96590538da9c18c8feeb2592810600139cbddc72436b6673791217549d385a94b30d38300985470462404e52f568df54e69b255281bac954a043ee9920168423a0003a551414205ee9b256c128b30d1e136f47566b012f8bb936fb36263e3704b867c4fea76c95b043ee9da01ba7c95b04029d4d016220e80fdc878054b52c7723a56c132e9b216c10fba628043ee98e0100a762204029d8c01a6c753a046d0d8b71fa56c163d0fdc738051b9199cf210a81dc8e94b040000003f04398d90000013c10a6542804888fc83ee90a01bac854a040edc951907b725524122b1230a764280406e7ebfdcaa0406e5b9dca7a0406e3b8dca7a0406e16f198dca7a0406b4c97fa6b0406f087fed6a0406eed87ec6b0406ec87eda6a0406ea87ed96a0406aab97dc6b0406e6b87dc6b0406e46e1987dc6b0406a4b97da6b0406e0b87da6b0406be6bb987da6b0406b2a7dcb6a0406a7b9dca6a0406a5b8dca6a0406a3a8dca6a0406a167498dca6a04067fb7dca6a04067d6b087dca6a0406ae (cond (Nat.blt j 8) 0x42e990a01ca6e94b072a3a52c11fb67f53d63a842a05ffdbc9daa10e81015d17b02e9d96015fd24a2cffc6a50adfc49f47e47dc3fb21e016e84f853056e53800b6534042e9c86012aaa7c842a07217a52c10e9b6dc85a04056c5e85b45743a40e9646882e02f080ba7638042e9d8a010ba76480402e9d9014204ec2721ec6fc0ba6208054954b69b210a810e1016b55b4df438920b10707aa3f16ed3ff57b3b93bf3f74e30e35e163556772b56500ba8740530b2bafe98a042c9acfb71cca4100c7530043f714e0120cf03947994f02fc29d50a010a94e1216540a0429d886010ba62180499a9b150a81461dc5e94b0406e50652108068f254a8142ffe95219068f1d4a810ad01dd5f53453c36c0b10733b20720744b26625366fa0620b70b82fa2b81ba1c2d82e9d82012b10b8074bafdc7a04cb802e90901282e884201a2c761a0405645363660ab3a252e4402a1cd813ab06b52f6f3000007f04ee1ad1976ea714ec1671edc932905855699d00ca76107b71d96410a100c9730042e9cc2010ba731804bbdcc6542c10ba8738040321cc010a8310806ebf72281edc831904073f52633607b37c70e3aa6a6346c19e8888288c75e53437276556600a8732055a7c963a04b987f95632950b058e550a81007320005aac1a42a1c82012e84ee87c942a053013f8cb81ccdd143a267e52c36a 0x10e80e932f5315e3ba7c94b042b71d7a52c172bb6c753a058e9d0a81777012c818656ee061d1881ed1ea83a52e064f80ebb3c752a045df1dba56c10dc76380400b16607f86ea061c19d01a5ec1eb9e992d2cf254a810b17c5e05e58f5daa61681061855e12b11d08c01f8598029d94c107c0e20a80fb763805bf1b801f88d0025484c100fba74043e99b3b2a48641a86c95b05000a764104bfc9e496fb00a863204573a852a05daa1528156006d07128880293297a52c1193d401f2a3a56c1638542a054d002f70a0663074353c54cc2a773fa6281067738542a041f7b2a15241ec85219042ea14a01002dd9060106b0b764380418a85234b92a90b76208042ea192016ad0065200041fb29ba56c1fe952090407677732cfad7b59a5aacfd5ead9bc3fb2a6010dc953804372552012cc528953a42b04d4bb22b227b3d852a0402d50901a985219042d484201003fb256013e15f77af5e30603ce130000005f04fa96c1e8199037254a01b8dc95a0437261601a952109042e150a010b8521806616992c1985a42b055f15891859642a0725ba92c1b7dc96a04052428e88d017a5e847060a88e4abd7f509c8ac48848d68490f10b65428042dd8860100b763405a9881b20656f0eca540905ce950a81014f558d98cedc032a54c10fb1ba4fcb76c95b043a57ccde402e9d8410feca78042dd90a01)) (cond (Nat.blt j 10) 0x1c96e54b058959c4ba7c542a04052b12e6bdec9520904032548c100c95250725790ac1473216520a0403150901ec92109057f0192bdc5fe4b04deeddb716c10ee0018b0602d129c7b13b4d4ad6711641aedba9659057b0b46a0a96428048653843cd712266d17b17d1f1dc9fe5b050f018f115ef068402e9cd0136d7a9169a3c942a0504b41a6a3c872a058fcdec016ca7c943a04bfc68d4d40668060b1998ebadc97a0479c0062942a51f07853883fb262013d2dd3d468818aa0feca4804c2d99018286627f47ee12bec9521904d84d8c1d88420116413ebadc98a045fc5b078bb71486413e6320a3c862a045d83721ce014a6bafec8a045c03ee90e01cba7659045e86ec00ed63a7fe67c060d18e0299199d4069880feca38043fb29a010feca8804f1b21b34e74af26b1a1441b047e97e10fe593b43fc482ebfb1e8100a76320469069c6bc6940061dd8d1fe19d8182e6320ad2b82b662e5f81b10f417c5b40f50f60f733c0ed5f01ad01fb58cdfdd617f07f43f6610608c03b2e9811c032ea0416e56a500ba876049b16a06ad1981c802a615c17fb42707d07e07f95a742a041fee9fa92c10a05e30a2019b8182600cba710403b29d4162a7ee1764360bd6a0060d4032a604100eca850468c6911c0186b5a44b24a0172badc87a05eb5c4bf1828108418772ab5396211a40e716f5a70ad (cond (Nat.blt j 11) 0x1ca5e64b0771ff9ac162e015e56d42e1d4a010b875480402e1d501527641a052bc59fb699064116800187b57f7357bf2e12bfb3d872a0402dd89015e30b721080400690b66ef062cc00000bc11e157e56a53072e0aa00ca957051061f46d02afb29486410d17ee49b1f2ea55241064015982982c55e8e1b10a83e8061c95d0187006537a5260647b6064f1ba1ba8192517e00a762405db428c29c842010e126946c530b3c872a04006494d36a6f45323e60fb8738042e1cc2016e41b7221075062a1c9bb29cc24148795ea72ea546415363b000fba84042e1d0e01ba9fe5b061ea592815fe46a16320aa870018fc5390790a45670618d836d4f96bd1b01fa06e6eb5294ff5636395c5c1bfc18b76bb4b706306f3bb076171eca765905ef802a5cc81207009542505ab9ab0cf9e13f1322a61e6dc9f54b0729b952c14a673a642a04193a0608edf250e8101bdc18af2c50069dad1bd818eea7716c113073a952a05ff801646af6f3edc540905e1716380a962180401d88481c96e42b042e1c86013bc22e12812400193800c954306df150e81739542a05fd00063981b84e9a9dba44ac1c43a92f48885e879188d4c548d3e58060b418fb254ca4100ec95505384cd41811fd77950650ba8718042ea1ca0117f435627132250cce8fb14842417ee00c5325043fadf724e81b7dc53a043df24f90ac1 0x55bd7dc2e1d0a013f47661fb36268032991416d9d43a919400a62ef6ee06356c067f43b8197a57a060a16a818245fc063b8da97d04ec89dde1688193e7a27fe060b0c3508018e438f061f90674722464067ccb063d818f4063ca61690ec185a743a06e5710ec13f70b985180510b95218053bdce657190a8195a642a0728f90ac16f44371bf92c144c8c3800643901f0b95b9158819f3060897c818e436000ca76507b298ca413f4062e3b29cca4100a743004187000eca4505bcd994196b56b7f906185795d941929769573853a42b05d1b90085212042e60860198a742a0729f992c172a98a642a054dd90a81eca640904b0ba75380485d902810b9831806e9f10ac183a721a0401a47335c193d53d060cdac41a26521760b0401d4c94178af7b29d52415a629d4e81061f400ac0642ad064e14e1f99fd96f97b85fc18f27365607607fe0639818ba0f10601892883fc3702c2e610e012cc64ae446a34ebca7e65b06629d528101fe818b60a80602a95ba0ed73b29886413f3087210805ce818ecb3da62a045e3b299524136872e538064c14c1ef818be853a62b042e614e01985a62b042148420138abbb29c8641b3da72a043ec18b0062c96b0187e5b8063d837218e01064e9ffd4e5fed68c6da4e950a81087542807b69d524183a752a04bec7521904b93a642a045c45bcc96e371d681)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1064f5c001a2f068b4dad0a818647f02e332d1a176c5ea1a206b7b443036c0619819ec063c8187806a2f206998521090462744737e926a06e26b00b7622041abb2af00b63250402dd8d81064e07e888b2a150241001a2936506342406798036a1c010fed87804aed8a818ea12e063e0bf0183c7e83251797645e217a069cc197e7f6634559881b59c8196e36406afc1c0182a06789f989aaddb616c106d176c9521090403b615414403b714411a54e213347400fec5504192f064f7f9484241b7d643a0538edf618e8100ed8650761b94ac1ed6410904827eed95409053b1ec365b952c1d86e54b04e0b86418040258c94135886542c134e0019f53316306d980193c7f873b654ca41465064bc59019af237065adf8d8843fae1e017b42a72f1165067e4cc1c065e1ec84982a1886010086212042e188601d96e52b072ea196410ba821806df658e81963c52b06e3b25a812230f7fec950905df95e0b92a3250a810019e7067949ed7a818aa0ee066903fb69e01060bcf85fede9cb904e1c8d6844e4026191c176a6367e806681ff01a6b0b65218042a54860100652120421ff2251c3e404aa4ba76a842a05cf5d876a3a52c1a85c94b06db6a1681017dc3fb6620122f7beb76d95b044ab65790ac112872201e9deec3cc19390ab2f41e60687750ccdcc87b69952413b60780620651406f1 (cond (Nat.blt j 14) 0x4186b1fc22e0cfc0df81a3106196ea7152c16e87f01cbec0062b41a65061a6df190e810bedc6e54b042fadf718e812e03743a263663c942a0400ee067f019b20feb738055944633060942f003259141b7ec96a04006180186287a942a05cea50a8133c065888829f250a813790018a042a06cd4186c78aad9d19c818ee30ba9541090450875418042dd50a014794670e46b294842413f8614986bc0060f599decc4901b281254dae4a983841839067f418370619daef2e9d52411610f8752804fbcefcf94aedc654904b34e0fca7c652a04b900060e1989eb83fc1b23120399a03fb6a6012a00bb0618558c2e550a0100b985404026150c134fb8fa02e51b84c0ee003b6994100edc610729d50241a75c64b0486150281fec6409043a5485902c198a652a04063d063fe4e9d4a810f4065a002e60d01009c44b45e5a9918885d50281ca65409040069801aae06bc01af80a90608419e50618c19fb7ff060bcdf0df4bd01a6633e67b66366d2a30a71b00065422046c4295b00ed955041adc1e01b14af741979794848cba9509044d1906542c14a152d4b317200b873405c86542c10e1065860ea5ca815e0063d82a19060166b06b177000255080137267107c060e41f419f127967337307f7f57f74310a9542804186afec954904ddda0ec9838046d0ad4bc02ea18e010098731053f21aa54a81 0x4183e06cd88b4dec0255014153d17f67f0e12f443406e89cdc18f76f90bf73b972a0419b62676a6079066e829d90601421007210305a8883a9063c8036ea44106be849c1988c819fb7274ef0ba063adc8418e3feda95907fb725641615a7dc96a06593142c10019726e642b06bcd0b0183406cb088cdc4183006de4021cc94172b294cd4ac18a922d36f1553643fb2261f725502410edc988049b47f818ad4ad183b61ce01014bdc85c9c1a6f062b418abedcf98b049b52f948bf25502411faedfc98a052a03b61ca01001ae9060a8021d49410075212041b6d72206388182067e0e76428050992872d484241201a66063c018a40699018a2a76b95b069ced4ac10eda73806e57142c1a76dc5b07fb71424101bd5bdcdb81f89852d418e53af1f90eba7280419aabaed98a048e493e300dc953043bffb6542410ff001ab50fe061d81a3a062e01a70061d018a4068b01b3b06c941872061c0186e061a8b8d3e8fc4bbcda4ecdfc9bc9bc1b882c4b2276700fb281b212283f92fb5260bc3a7225067c03fae9e012362c02e1cd81066e870b87208047a001c840411380c1d43a52b2ebb262811ef001ab506d9d8f81d18f18da0ea50a81077065ac385b847b0006ab418684f2061a8aecfa5fa99a0bcc1862062c01a682e76e80f3061b8d84eac7fc8802d01af906bf41b330a90095325053f419e7)) (cond (Nat.blt j 16) 0x42bcaca9f710a81063f819801f106f0096403072ea502410196f606291c89e901aec06588192a681aea064a1df01d837260a010dc983806086542c12d6a470a8721804021c858143706fb87a4021cc5411402a1cd010a5070069a429a0e590a81070005064e5dcc1ae306b84191bb5106484196d41df4193b061edbe58b5462f0a3063dc3b69ca01b9dc54a069ee50a8101de41937065a4c07b00db95304193476e06af81abc7c18fa6e83018fc06df56b01a74626064e1dd1e801b3f062271b95dc4b07fb6552413b93ffb7102417f100ed984053daa1b716c1b95c42b0540ed871804585a8e1b714a81521c40b0406be5f8061b1ba9dd8ec91ccec55d1801d9418f106acc18ef066064f41b725a176d064b4032e54c152206e2b100a7634057dc1a3b001b2906cb418ec07100cb50305ab41a23769064a7fb715241b96c54b05aa7fb714a416b606dad5e81a625f4163062b01b6f06191b89d908fd656c5f846b062ebb73d52c187dc42a048a7b963a069ee10e8112d13900db841044b49ed8f54b044c03b618e0186dc42a040062fc1aa1068b41857a4e5325bd52c15c0065fdbcd0e1cec18fb6fd43906ed01ba6061841b3923037e39aac50e10e307e5612f81c6066fc68d09c19bb6a326c0e5101aa1063dc18bf069fc18bd7310eda87804a061a8dc96a04b001bb12c2f8197c6f0436 (cond (Nat.blt j 17) 0x106681dc1aa818280ea4630e7621805dbb7168100dc951042a3f72552410774712b45b8067c8032ea1c1363070818bc1af76a97f706f887bc4947ac4a4eb86c42b052c92ebfc98a052c95fd4b0721b50ac10648c006edc18f47724b546b07106132a0a933e37e76606fed8a81af26a42ab066e1fd01bbd5fc0095426041b509966019bf066b419a9065d43ac4e5fa5f94037250c100dc945041c819256a500c542304196a06599dc04a725b552c12bbed9f54b069f258a811bb243f43ae9ce010eba878052947842a190a01b86c54b0721b552c10eb863807aff72281001bec5fb06b8d9d5f8c1bae0f14ed4651771b667386a942a04029cc9011b746ab86ed5b06e3b65a81fed52090658f54ac100f8d2a98ea54a813e70699d290007164c9819aa36672e06f8d7c81aba66c062f1ce9ef01ba5433211acabae9b716c12ff5793e500ba872045b192a54281066b61aa552810b8640806e1b716c1001b7842c77b4818b5733476cba965904ba96f0e0a97218041bb04c1a0bf419a172506ee97a41ab16637b5065cc28decc8667064bc19290e20ec0710a50bc0f72f76f7066ac02ea1c011641a9a8dc42a06a1b152c1066901e42e190a01b8dc96a07b6bf26c10740018492f63bf6fe4237ae065b01f0d2a57a056a77c08193e07d001bb20feda88042cc195bb838e1ea50e81069f43b81a2f 0x41a3ba7b863a0403f80618436a18e01edaf98b043b698e0113f2e606d801c3f06591f881ed8061981a26061b88d91063d819a80668bb73e52c1c86f94b04c0678002e5514100c9545055857e29b725681edfc87a07fb7242410ed763805df218b242c176dc42a069b710a810a76208051d04f14901a280018311322b9060e419f7060d4183763f86c954a054f5398dea1b7252810688c3e44e439038058c006fdc8060d819f4067d818344f56e086c942a051e435d8860121db72568137500c95030419fe139134b96dc5b044dee57102c10b51340bc0b70ee0ba0b64b7066a80060b4183706fd9290b91dfc1c3466306cadaf4388edc2a8ddc19fb68b9c3e51c891088cdc4ef87fd4cc1ab777b4f94fb4691e2a6c942a07fb725241001bed06fac64eb4a10a7077060d170f646f3200098627042a42f8dccb8d79c1e019fd0688419a777b070c18fc1b276b9060ac19e90f906fc86ec882a3150a810c38c1cc2e07f03c4197fb6a524101de1ac818304c3c91ad09828d1f4b8019a416d22e227001be80ba0a236f7776b1060bd20f146a2fc4384e647c0722fb24afd78c1d019fd070b18ec1b236b5060941bee067c419a7283f53ccbc95d54b0472c2c41938192906d9a6b2a86c42b054ac1847dc7d018818fb57f52c1064c325b50ac1963d42b0529c0302d019eb4ed7ff0f7c95dc4b041932))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x7724842410623eda63c92b042911baa325528106af89c01a3c1b947576dc85a06a17652c1853c92b042ea14e01001c7a0640738818bb069e41cf4db921090402e4c941066dc183507399bbc19fd17f067d41d419f9067ec18b11b200864340402619141067f437210a010729818fc062d018e2074941bb206eb81baa007643405afc02994d0100d643405ae5aa41aa706a97b5be52c1068b81c4032e11c100dba81043b588601072f819e30696e906da6e17252c14c1c1fb01caf76dc43a04035d88810eea3652c14272ad4bc284880072ae9b710e81401c6e062d41bb10638d9ac1aa9069d69ae14e81a6b743a069ae14a81a76b93b0614f10ac100db741048dc3b69da01ed7f94b069f7216810ed75380429d4860175dc42a0403be72e3725281069ec3b698a01a6b842a040071f5c99ab01b740019757f30ac061b4186f170069061dc1a35061d4187f062dc1c3e20bdd042625148f4ba0065210046099f1f57b1730655240f517d3b872817c0698819f00fb0fc0fd0019c1875068d418a106df41873067c72e5502410c18d5e05b88c45eced85bc6a97d81a6016ba7b953a05bfc1b6300187a571126488507180061a45a81c3800865370437214e01061061bc1a2f065b5fac1877063fc19b15c19eb34e56e6296253c1a633b446e1b252c1854c90b042a150a01424ba8c95b041b3b (cond (Nat.blt j 20) 0x46c81ebf2484241075e000749431f9fedc929047ac1e93b01a7f0e600192e068e818b8075a4612e065a01c64064e96c41b3a06b808c872e1063f01aa2a6c974a041aa30a874280430edc87805bbd7a1dac1c350712059c1a6b001b36068d818b40759402990d01064d69b261281069f01d3fa6c843a041cfa065841c3d065bd8b08ac1ab906bec1aff06d8c19276f700dc8430403721141069941d34a63c42b0694f10ac1ba6c43b041d7f070b01c2a06cc15d41f1d929db10ec1b76c43b042ddcd0196a6230759c1a6e069a818a600c9421041aa900d954505f9b723e52c1ed8f94b041b7217652c1a6c853a069b214a812bb44188a007542405d6a10a81b75c42b071d7652c136a0eb753806ebb71e81ebfdc7a043fae9a0100192a0709818f6063e82855ba7d95b057a83ae9da01bafd98a07aebe62c1fd92109047853d92b048014d04ac02ea150133d5fc0ba5318069d724ac10feb76804ab7ed95a06dfb61681fed91090614f646c1001be8077068b81bea067b0186a073eda6f4069a81cfd728441a2a0749c1cb3063e81bf6064a1ac018e61e70aa502ea10a014a876ba85a0512092a006bd0a2c2b81b10060a81badf72168106f0b7521804037e06aac032a50c16a406af818f406fc018e0072bc192063a942a053c84a41d200689c1a23ba8c94b04036a10c1a8dc94a040361d041 0x478041e1005c86155071e019a80759c036550412745e24733711bd1bc17c06aac5f45fadf258e81005bc306dcc1d6452a16c1a3065b41b6f5f2322065f41b3b26b069ec18f9066941cbd1751ef2a41b81e61ed36f1e45e0277005b8206dc81c240c812552b017c0197173706cdcc800074e41a78063d90bc1b3c292b8ddc1ae0245065c81b782730e50769c197a06ce17bc1db3076841abc06ad838438aa4ee4ac10c1c750e57a57a377f06dbc1b6b06bd4032a11c1141da706ac9ec8f37c001d36065dc1b35076c02f81ab306ae41a75063cd0b01b391d2acdd01abd1836a10a0106ff85a17ac99019ae253901b783b02fb7321b806db08f4032a1941ca8f94b0479948d3584dd1fddb6a16810b437706bbd4a00074c41d336e2069c018ee42706cd0032a59414a50097647041ab80d8742804db01ab506db41bf7065bc1b2d5e46b94fe0f8076a01ab10b60a27f3a63b92b06a56e4ac106dbc294006d881a6a063a01d7958196c06cb0196a5cde81ab206a98c071a01c660b87a00f5074f9dc819b006ab81aa806ba1da329be52c1075e81b3d7a536f09007e001d2f065d81c7206691cb08c4036a1d010ba0da852807b6be52c10da7538041ecbe81b6eb7da85a04ab41f29d7252c175da42a07b7f29e810e4001a3f062f41d6e2c193f301aa75b6065841aff22f56ca63c52b042803227138)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5ac81b606266e306b99ab989c3ae98e016285e12eda6d842a04186c2ee06bf9d982e6ebb61e810019e838d776586c81981941d41cb806ed81da5067b01ce8067e81abe064f019b806880ae54f109c029d94416a95e700ba632042e98c6016a20065310041b385b9181c625f0b6dc95a041afdfedc919045f214f246c1063dc41741730da8538045c4ef15b4014d16048584006ad01932307ac6a1c6c1ac1cae066f81af217217c5fb06af97e470ba862804594006fd81bb467a67e06cc1acc0258a0197706ac4192f077806959601a01cab067ac01d90c010a97438041d7f06bdc19b106dbc19a9066bc19b9073dc1ba106db41b35073d44ecaa85b04e80218c941060d01de906bc81aec06ae03dc5b002e54941863b92b04ac01bb25f26b37b47a406ca85b5ab558c4ce9b721681c85f94b045b85b418ea16f171005f5106e841d7253817a081cf106cbc1cef2b2272239001d6b17c401ba0075c54dc1aa8064999a57fc7d46c0df92f8197a1be141b7c06bb01aea2e9a86c94b04036591411f8b86d95b047e0acc51e56ad376001d6717830b6c1c7e1ba6244a606df06b0197606a9019226655fb1f14ba32b066901d6d076ac4bc1832336071d14cc5d4a26d234a86d95b04ab0ac41b6b27b0ed943807f725424100dc94705aa01ab437117e0c6b87a418340a95208047c41af91bf1be1b1 0x1281e2a5f83a86be06d841e242459c1df4068cc182f060d46901cf1068f41e3406ce41b3d00b643406db210e817bded9210905bcedb7252813b200dc923058ab617a52c1139b6d853a040112a07959a01b75dba950904e94bfcdfc1b72078067c026286be6a01b14eb53406cd19c0187c061f81ce05f13373f83f100206dcc1d3706e8419bf06dc478c19ef067e5a915914fd4cc1c7967f7a76bf56d560007881d81be6067b819f8066787d8d181bba2e606e2fb30bf04061e85e43b650a0106e06c8422e46323bf6331f65372272fd2221f72286a71f81f906bec0085dc19ec10b90a2c7801b01bb807406f91c1f466337306bb0196a0642237f437b6f306da01b665362242fc2212262276a62250019eb0cb8c9286fc1ac1bb707306f8db1f306bac19690632220720a2073941e2606cbc1b2d12c1a01ac4f87f3061c5bc88954d4bec880899a9721b652c100184300ba8640471bc07006f07f073884505d0f8c1b2c061b851a93a7061f81e310067c6ec1bc1b81f81ce10679c36e98e011842be52a00fedc50513773e006ca4186b0ec943804694e8c187a078b400936c6dc1ac1a81e81cbd06784bc0bc4bbc180dd41dfe061a44913c001b606a06ee921ea066d18e419a806b881960077c41a41e41cbc067f13501db206ca819e0067b01da9141d2406eb81baa17f6b05e85bf5fa7ea537) (cond (Nat.blt j 24) 0x1069bc5799d1eed1ec1ba7079c0187d074fc032990c106ff0fcee369ce817a577506c00dc645041b7c001bef067e5706f766067fcee51cc1a210738c1a73075958e01be77e1069ac934a060d484743c1bb506e8c1981829061dc18bb06dcd3ac1d3b381ad3b06074b53bc1952c64e9c86810b9310804c5d902810087312052b92d52a81d690759c1d654117d1e12001a9d8419fa3b400eda75051b41be9067cd1da7ec4b05f06db18c5ee80369d94146c060841bbf069bc1a63da7e64b041bac6673a50875218075d790ac1da7ed6b041a67074e758f90ac1eda6329041869074b4182706dd418adda7ec6b0403fb194106a84edee75d4e8198a643a051f01d3b074e41d37985a63b06e5758ec13d1a0021d448101973006cbc19ad078f819eb072b64e9d0a8198a743a041cf53af01672d06cb019aa078ec1ba2060c0021d0d01074841bbf43c739769079c81b7d0fed64807b588424100dc623069cf18ac106ded7e81ba900a654505fa92b0e841bb0066e81c36b8da75a04c5fd074a57fd4e1d0a814a300d724066f4ddd0c41bb7070cc19bf070e41a29da6ec4b07b699024106cd403fb114146c517640a041b2d4fa0b9510805cb2569c8681a73c42b0769f90ac1b5da73a0400dbe82e1d4e0137b068b0067006be41a270688c19f77bd065dc1d23078a07b4c06fcc1b7d06decca10881da8 0x10b1061e94f17071a01e62069981da64386403a60d01069adfd5f941ce973fb718a4142f067e02b83076e82c47f4d0075327046524002f1ecc1bb2068c01ee1069b81ce84c1c6495a743a0656e9ce81ba7c64b040076d83b614e01753c62b0617710a8198ec75a04261486010019ec502c9ea41a64070d8706fdbb73d92c106fec1823073ddc8c767a070a4288186b52d06e9c1a25201c39078cc1a37070dcd1664f24bfb69da41ba7dc4b060e9d0a81074983b6a0e0134bd4ffd1f00382b1e8c1a3e070c1ff81cf26fefedc769059d01c2307c0619549c18a7072dc1cff000006f041c32078b01a3006a981eb152a06e95a643a041d65075bc1da500d9834060e990a814e6538642a05ef01cfe0dc753804793fb718241fedc64906a3190a81a85c64b05d53182c146f3f2001fddd81a31073cc1bff068a5106a07a9824ff063074f4fdc007e77566706fd81aa6069e9006967f3bd070f1f981bfe068a01c28072901a30070801c22077981ef137299042414a506ec41e7a063a418a7075a4b074fc64e02f44c53e424a20182f481ba5073ec1e990b53108069d710ac1537641a044bc0079770070dc1a752c1919e9f852841bad1c1d3b983a42b0418e4070881c7e7ae7acb5d983a041d41d714b6001d9db41a2806fe01bfa069cbb7190241dc6fc4b052d81b7c56506f778001cdda81c31))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x41f3a078a403550d01ed5f64b041e2b0095434041b32078901d7407dadf481e2c0f3440254c80106afc1cb107d071dc1c2306a841927066fc1d6b071ac1f2c0098436040260c9c1983a62b041dec00b84340450698c29a6371928195dc64a06e37192812c6074d01e681c8001f2098dc42a0657710a81b8dc43a04700ed950041d2f0798c03ae54c100b98500400fe7f506c881df4075901cc1f3b3c0298c94107f06abc1ca1071841b41d3b070ec1efc076e4c35c101dfb0e20ed985804183298dc43a041e01ef6068d400fa071072881bc1c647f106fc01a6e07bfd90e4062063d03981de6079e81d6007cdcb301db8341f01aac071f8186c76c070074983b654e98ac100985340402e54d010d44c1cafedc6219041828003d41b01c7d06a070fdfb1af81c6d07bf9498a543a06e97192c1075070dc1aa5074c41c3107bc81daf00d943407b67d92c106f9c1a6507bd818eb0bd076f41e71074dc1f2eca62109065ce98ac1076b402e5cd01071c9e070d82fc18a856a43f753a62b05fcdfbc3b660a010729262e94a8198b753a06dd7592c1078f4995d771928106500ca603041a21521a60b04990288052f98ba75a04f071f2e771d681001d7c075f81da00e27b9069d01c660640f606ee01a36060d01d2873460371d0a01581c25ec7f64b050070a81ee5062e82b01dac16c068e9aa41c38 (cond (Nat.blt j 27) 0x41c6006af81db00bf07e9c1cae07b06d133441c83075f87583b654e015002cf1680bf073c02f41cb2060fdcc41ce006be81dbc06b5e30760ea073b01cac0b8076b81fa5079072c01ee8139064897925d6992c14b807b0b97538041868076d81cfe93ba52a041f01f41eb92e107e0e207f069fc280b8c4840164060ec193e070e81ab82c4dc8142ec1cec0b9072b81af6076e019c4b42b1cb4031951410e50739c1cbb0a0073ec30e076e77196814ad005841838070dc1901af3076d52e16a04064ec1ab5204d050d98538042dc1ce80b5072a84a42a03881ce4072902c01f7d062c81da67b20b6621c60b041a7907b755b400883400bf13d060d01c3306ac419371e906adc41300a70b4073942c81ca706bbc1db10601260a5073841ca10ad062bc1da37af0b3726072d44b818f75b9061cc18630ba4ae069dd2d15f9d4f10ac10a85a398dc75a042a4013a060c41aec076b81c3006ab9d12306cf81e30076802bc1f7706b782f01cbe071f82a81ca407cfc193412607899585c8c1cb207d8c1e38078d81e320ff34b30a202dc1f41a7411f06181712aa74c60b041f8861d0281075895cc1ae4004dc182e06ba41dab070b41aab684802b01c7b064c54f82e41e7bedfca9a041ae0ca7f64b0402e60c81060e01daa0018693418670ed9838052075801e744d4002cc2981c75131060a1be81ca9 0x15f406007e0a21018e5075ac192398ba73a06e9b712c11ac0709c01b00629c506eb81ca606c904c81b62074d01bac067073f01844983c01881ce407cc01fad066e81e7c39de42823064897904d0f127074d84fc4b900605ba07ab97bd7c5d07b4551918c1ae5d690ac1975dc4b045a90d0031900c14395ef1d0006b018a3072881b2012e06cf81d3006ea018c1cf8744883b1e073801f2c07ea419b6079e0a77507ffc18fe5e01302c48c1d3213b12a31c5b607aa97ad7b5907735100ca541050f9eb01d334ec06594d526063ed4941d63062f402e5cc810eb973804cebfca9a065f714a814bf12dfb69a81a65dc4b050ac1bfb43145000690187b071e81af812606cd81d2806e81b073c150fa0e4581cb807c901fa1066b81e70973a42b05db01ff6063d56dc49c019504c10f9074a04c4482e9f71ac1456ac1e7f5e05e2381b03b65ce014e1064e93ed3e81d28cba65490418ef074dc18b10b97218065f690a8100a654107fb695241feda40907b6bf12c197da52a05486902c1071fc1d948601a65c42b040063996a1cf7f29d5241fca6549052cc192c003cc5c4186806c8c1cf52018e35a51200ef0629c1c6706b941b6d072f431d90a010e60b000ca747041ca3066ec1afd07407acc03b6a581641af8feda64907f299024100b9852056b41d7963c0629400ec16a061841afc075d81dbe)) (cond (Nat.blt j 29) 0x1063b9f801cc195a063e41ced63e0b97528041bf20ad07589fdc1ec5e01ba806d06e079c0193e0a500ca655055c03801b94e01d94b41a01c15bc1ec1e01f805c1f3a1f4063ac1ba607cf01e207e17be00cb957053b81ea5061063d45d41bef07dcdef18d559c1da5e994a8106e101d26068f880e87218065f710a81074063f81cf8078007bc18e67b806fbc2e194a010a55f6066f01938064c0036d9441301db987b652a04016d1eb063881b7d07daded01fe8068dc19f5281eb7064d41a41e81b02d800a0ec5b07a818e106df01d6e7b30a1074d837190a0100c6541051ed62c18ea07da81e7400a87270418ed06f8c1f670a0e8010c41c107ead1b01c3c073e9a00ca4030690f102c1068c189a086902c1067b5ad0361c86010650d98218041ead063d4192b7c1def85b973a041ebe5ff07b48206f06c0ab06b06146c6801bf062d8197953417b53300c063901f36075074a85806f818b506dc01d6206f881eb4135075901d6606ee9e9c1f22075d83cc38c3b660601064b5fcba632904036e98c12f2e990241ba6c64b04197352e17e06d43f070bc4dd4b41eb700eda7406e9b10ac11735f633398a621a05d7718a81621c40b0401b3062a81ca906c9c4d41b65074dc1baf06a073fc1904a43cc4a81d3906495df028265e70651621370739c4c5207ec018e94c19bd079fc18d6f41eb15f2 (cond (Nat.blt j 30) 0x107f941fe366e00b875205bb5bb02e1c420100a7421041b2a00b9756041b7907bbd6b81831a71c60b065771d281060c43e5ad84b214e9c6c106f801e700032c1d8c4201007071bc0241f6000807d8401c1f6200607d8c0141f6400407d9400c1f660020a2ac0234064ac1be6076e06d83ac307ba8f00ca641046c40075232064a41c2e0e9075f818330a0e5fec2dc6d01be4079c01d700a0c41f7a076a81c3207f841d660758803295141639067c4197f065c419797fd0b96438041eaa07989cee50a8175b943a041efa07cba1ee50e81a985329041df8066c0196e7fa0b85318042e194e01067daa594c6411730dc9658053f725be92c10089860b1741d01a41928063f41c220bd075c818271a807e981fb57ef069c8f965a42b041f01f41e7f065b4407c8d99038088c1dc7853f819bf87b965a0429c2c0281ab9eda6a0429c1d2b0ab0088818f906ff82e41d6e0608c1c019419242c1e41e7c065a81a6e07ffc19281a406ed18b018c49c1e300ed064d82ddbcd9900601bc19019230b81a3221063e01bb3073dd9a0c385a6521090719484241078d65f7196816260b3074c83a4707f002d01d691fd063d0a073dc36190a017c1f6206eb81f64078a1fa5f98a4f707ab85cc1da206c17e0ba6528045101d2f074ad88cd00fa645041964073ebb63e9ac14ef001f7807fd41d81a2207b9001f7 0x1068facf694a81063001fc286173c066f01c6a078f003b718c107cac1cef06280019440c1543610b0421d442010875438041be9201aad73393a641a0418a207598019040c1085420804187e62108741080509d842812a0277eda74190400730a0d41c3e078c01f20072a01e9cd48f41d904201733edc4109058869d7106c1001b41bd406db9c849c769f996c12625fe074ddcbdc9dcc0007306e06d070e01fee22f4fd078a8186f5ed068e003b719410ae78283607be41c39078ac1e2d072b5f801cbd07cec7ec88bfb718641222fed6219041c41a75723074d5b48e061cc18746fa201d6f06ee41b6bedcf65b04371d5201badc54a0475a0ee90a815f606cbc1ef107bd41c2b0668dbaf29fd96c198dc54a045a05b000636f76f81aa061a8400b9830041ef1065fdbf17b1d4b186c15f100182e4f58ac113407ef294b186c1166067f40063741ae26e7070a01eea070a81dfc6eb13707088197c07ba29cb186c12e4ee9ca8126e9f592c106ce48f0079a759070901fba1fb4e906780032984c107ff8032184c1079242821077d07981fea06fb01e7c060c8a070901df607fc898e14f186c1853a61b041b340dc8548041e7dbadc74a041b7c06fb24ee90a8113607aec48ee7721681296d40515441bfb07ec47c93801b290720dc9738041ff9077b06f81e74060a8254c4201071fc1fe9))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x107ad20ea58a8106ade1ce90ac1fc962190418fc5e85e900eda84041a6a5ef003943a83a018e60a1fc1d35074941cf9072bc1b692a6060e02865574069acd068cc7b003660c812750a1807072982881f72068c060879c6ac1c7c06ad81f2c2fb7a37a273573b070c9dc41db4063a818ec003801f636ff0fed83805e97fb188641068940073d01d300638469c1ab277d77f77e7a0070b870639818e8002fc2f039038872a0068b4798283b27000db933041f01f6c068a81ca807c8818b800b9530041f79071fc283d56c0698c1cf1074b42877062fad7718a81b3dc62a0418b907cec6f86881c7306ab41f2377877a77972c77b070a5da3f29906410638018e2002e82d82f02f81ca307bf418b3079d41cff072841d290a1cc1b01f39079c58ec1c7b071becf6a0a811dd958f0021d4c017280b95308054dd8428107bf54e0842813ea0b186c1002d82c82dc2c42bc1941e6a071d0286c071e98d01c6807ccacf690a8100da8440402a108c10b98428041b3626f0b98308040210c081071d81e68073b1ffc7bc282ab93c62b049dcd6e72a50a2c41e6d07cdc282b53a068c418ac62a00ca653064e994a810065217041a720a1a43a41e4287106cb1cc41cbc073e01f76062c5cdff99486417630678c8edc6109041a9773700c7647066171d2c15acf190a81729075ac1bf1736062a7697992c1 (cond (Nat.blt j 33) 0x41f6d07ce7f298ca41068e8eb019a446e005804f04dc1d7f066d90d418e93b40668d307fc418fd2d2bc19a14e25300a3dc28210a396dfb58a8100b762004013d0a4ac4e428a80747c1a67068a7f725964162c961a0402588441fdc9219041dbc00c762207f7188641681d2c075d819ad074f018fc3cb0c1e2a38d07fa01f2e063d18f4eae14b246c10fd004b04c41b01a3f074e81b68bad954a042e90820173ba42a04015080c107f801962063f01b7c0edc648058d93fc3dc18b9852c90b041972063b3f29d964107efc01260a4841d3a07be97bc1af407cb86074c81fae07c9ae8f24ac1258ec1ebd281f636322c03f29d41077e31dbe56c1068f01dfd06cf40122060068cc28fd074d81ef65eb06bc01f2ab86c95b04bfca8659041d2c601dfa06ce91d402a109811aea3656c14e807e981efe07ada8ee18a8163362afc86219041a350dc8648041def003f418ee73ba82a041ded07ebc1934064c400ff0fb0f70f60f8068a403f2a141073cc1da107bb403f2a541074f0197306bb01d28068a0037261010dc874804186d076f01bb406ea81ba4076cbf25486413d3d418ee4eab3d762a0428a000db7350418ffb7dc94a0402dd8c01a3b762a042dd0820107e9c1f753670618c18fe985420907e55082410ba8548072a3e56c1003a83ac6067e41971073f01eba5ea07af8287207de81ef2 0x1006420206eb721a810ba65480420b90a3172065a01a001a606ad02b41d7f06ad419b4065bc1a1eec01a91a01a61a51a206acc1d7e00dc874041939063e81db507dd59a81b6f07e9c032e48c10779819fd06ac828f80a0a01fb407b46706acc196c56f0624280630640069868c297417f17d0bd06ac0297a0a3c41a28076cc1f716a1069c9c741f750aa0b80a9075ec2a1106b500325898100c6325041e270778c19fa076a41aaf6aa4428610a08c1f7b07cd43b718e0100ca621068f194a81a3c762a0418f1067dc1a79076075dc6f95b07f71d9641072efb6548641067801ffe0edc74807fb6506414a8ba7d94b041e390eba428043ae98a010a74208041901a6e0a606a8c016f673fdc9519041ff446a072a818e6fdc86590401730a5845bc2a81a7d067d41da007cf99b81a3f24a07d881dc2941d41d81d68077d828be076c819e9075e1d70d0c1c221b725486410018e300c8732059d83b71ce01005b8293c16a16716b0a5069e01d7b07ced8c01b3507db58b254681fed9519041f370a2dc1a38067b999ffb65964100da963041f3906e07c06c3d047fb64864100db923050077ad1480371d94106a074f01da6066f41b36075b01a72070801e22077f0b07992e17652c1777069c819701028b707f9c1f736e8ee14a8142507bdbf214864152c66a3e5005804e81d68ba6d95b043668)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x41be00708829e1078b81a65079d01bbe077d01dfa0f46f54270a1b81ffa07f98e069a14f01a3243a07652043c4fc0794fac76d94b041a3d00c7632043ec1ee006bc6d854a07b63e56c1007a879c78c7844841af40a6f01e29069801e6f077dc1fb507edc1def077d41fb90a4d43b970a8e81938086210804298842010b621080402190901071f41c730719c01d9090100a65240402d949010a8a41ea0079e81e780670ea07f981bf606fb01ed1a01be60e607f881f0a103a1ba42ac286207fb81fba07dd29db24ac1068ec28840b7ba6c92b041a2442c07ad028624f24ee068c13b001e01bd1bc1b9077fc1a36064c830a4c4286107fb528028755a8ca6f95b051801eb207c066901ec1e801be1ba1b5077f41a340a4c4196706887f29d8a410a1b86065e81e94b019fe5ad0a1c0296400b763206df721a8103f2a152410ea072801eac006e06d41df7068b829ac00c865507f218ca4107377376a852a055e001b40a6886ac6c03ac1fa30b80a3fc1abe068d81de107dfdabc1aa006a06b00fed95041df2068a429a70e50ad0b6076a02d41e0184f78e4a806494c071b01c62065901e685c1a2b00c76530771ba56c10dc6208048064e419f30a30a184373a862a042b401ae1a51aa0e506ae02c41da3064dc19f10a10a0fc2c128d6bc70648029a20a3e59078c41ded068901b7d06ae42b41e7b 0x100a6426042a7f07bd81eee0bd071b01c620f13c02a1d5811c1a7b0da76380419b700da75306a16e52c1073f01f2e07ca01b30a7dc95a07b5fe56c107f9129d88dd074904001ce9078f420a0a5cd418c1eed008a01c640a0d01ce80c1b2a4fd62162c07bb12941862073e01d2207c91db71528168022f072f01ab1078f01ffa72a079b81aa5136952c41b041f276adfedc419041cf4721a85dc4b04022022b22206cd41e3807fd83901ff8065e41ce207ba02a7b067070d0282a070f81e6a06a841cb8cb95219041901a018c19c1e7747c078d41aac06cd5213176207c8d7d9cc9cb4037251810654208057aa50b042c1b85dc4b07fb704241181974666577567ebafc9b0614f706c1068b6ed85a043fad8e01008807e47f47dc1e3f069d81e2b0a284282d07fe42f1381cbe14b706c10ea7638069bb6168100ea874043fa98e01eafc98a0401f91f61f2078981fe40b207f981967072c01eb60a9a55070881ffa070b01e38496069bc1dfe10296a0a1e8282606bc12e41faa5e16ff5e647a07ad11b43902d55e41ce0073a81eeca6dc54a07b73e56c1007d87b41bb9382a664429f307adc1964483188420100c642404d078cc1a6aba6d92b0454e8065f01a367c25e15e35ee5624670be007c87a42a6206580e072a41e31069a01dfd00fc984041ea8a76c94b052f02b57814fc01ef1e81ec1e6) (cond (Nat.blt j 37) 0x4a849e81eae0a1b81f3e067072d029d90e01074d402e590010a3d81d2c065981967067b42a67079b81b6b0a9cc1db0076d01db2076a8c0a480282ea3b972a045edf00db861041e7afed865904283d0a0ede810070ac1bfbfedc51907fb259641962c51b041d78972c51b043b25d2010748a1f7252810a874380400a9889ac9b49b02a3c06adc1abe794e41e7f06d8029e700dba870419e2079b83ae1ce014c306cfc606d8028ed06dfc1930bafed8a041e64002a3e26906cf028ef066d41e69baedc8a043fae8e010f66b406cf04cc0079c9dcdda819bf070c00079c58cdda036a1ce01070d00266263079dc28350a8f81c7d722720070c428694f1118801d2300b8634041af400b87300459028f50a3a4187d174009949888f81e740a0c81c7a6ff6fd070b828660a1ab2a14ca413c283307dc42aac07c8c1efb30b0feb83d92b0402e14c010a3ec37730a0f45801aef098fc1b3d6345300098c8fc1ae5079c0282e73e07a881ab916a07cf1b881a287375b3008e49888ec1aa5318d81929067895ccf068c0192a3828e307cee54b042c1a3b872a068ed50a816dca150681b54dc1b04023c238233071bc025509c107981d841e7a06ac41ef60ea4af070f8186c066b41a2007cb81d2c065318ad49c906cd0614023a23107117106d901e670a09c1e7906ac02aaa066a01cc1cf10739c1cbb076 0x4ba403dd8d0100b9c035d8d0100b944cc02e41f800b8debc02e20699802e106fb402e000765370402e5060a802bb538002ab32be0a5901b3c0a2981ee20740a2a81ee606dc01b7607bc1fa0806ec41dc1e1c95cac1ba51716f71aa065073e28f258a810096421041bf500b88aec9071142a3507c841b38ba3d52b0461c7b7fb54864107ae7f714864131c94182a00af8adc1efd06cd01ee90a4fc28a50a1b41ee10a8730804b0a1f8286e7e007aeaeb21ce811b1ba3c52b041ea806a00b8732041eb3071f403724941bac973a0459c1b7200dc52105ce5482810758ff71482417211e16fbb76ed5b05ffc00aa84ab0ab8acc2a240a1e81eb606d91f9028b607b8028a007a8829345828620aadc287e07ae01ebe06dfc2aa70674fa7b973d0dc984804193f2cc201d3f341d65281a207680dc843805f901c227af3d59d77776190779ad8b146c1076b68ee58a811ac0a5c1dd9373f501db07b3a7dc64a061f71928100a74260568019740779555802ab07ac1ec419fd071b81eea06c841eb606988025485c11b121ec81c3b7ae00aa4a8828380a9f42aad07ab9ebc193600c865307fb719641067e4292807ad02872074d28ee54a81065b5cf0196e101db91819e8ee50a8107a82e77192810a885ea01c3329da81da5072ac1bb6001ea87a9067d41c6607ab0032544c113721cf01c317a6002a6f)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x5cf698a8100fd2cf618a8100fc8c8803f137400fc2cf654a8100fb81bec00fb6cf5d4a8100faecf594a8100fa6cf610a8100fa0b9003ebb63c92b0403eab53c92b0403e306cbc03e1b3c962a0403e012400efacf218a8100ef41b3500ef099003ba06dd403ba070e003b9070e403b7b3c942a0403b5b3c542a0403b593ba82a0403b52ba00ed58eea0a8100ec60ee9ca8100ebe0ee5ca8100eb60ee58a8100ea4ab403a82bb00ead8ee94a8100e9e0ee54a8100e8c99803a663b852a0403a0a3b752a04037ea3b652a04037e83b652a04037b93b842a04037b73b842a04037973b642a0403764a500de12d403770688003732ab00dcc7a4037206ccc036f063fc036f062d4036f73a842a04036b56d00da81a2300da93f0036a06df0036a63a542a040367077e803660788c0364839752a040362839652a0403607f500cfe0e550a8100cf81b2700cfc19b300d818e08428100cf8a98033907df8033aa975329040338ca6532904032f0fe763804032d0fd763804032b72400ca83b1d8e0100ca03add8e0100c983e4032506dc403240e763080403220b763080403280ba31080403264ee00c982e08420100c902608420100c8819ea00c8419a500c804e802ff13800bf81a6c00bf41af600bf02548420100be819a400be41d48420100bdc1b6d002ae400976550400ab881be0002abf063f40 (cond (Nat.blt j 40) 0x187c964a042a1d06010031b8073dc28a20a98019700a280036a54c107d078f42aef073fd506f8c8a001b60af982c770b19428b217d0a3e028a00a9801e620a1e8287c0a1f81cf5389a81e3c078e81d24073f81a272220ac906a81be200b8630042b273210ac941e35075ac1be41b7165075b4029d4901170201e222cd065d428f407ca001d885c1064a82ce20b3805c85c41fb52ad00a642406db5d4a810b1ac1d650a4bc1d6f00a7420041cb82340739429200a7e8a075af5d7a52c1a6c854a041cba0a5a000a2a45d028732eefd952190419a0ebfd98a047ec00a2985c46a82872073a76ea54a41078bc1cf106ed4bd41e292f706ee0286d077dc0361cc81107e42ae00729c3fb5ce0106b070a35dba56c1072ec00ab84bd02831db656c10068c2c340a8942861073af6ea196410a880283c0a1a819620aaf8286816c07bb01fc5881f41977073e45f84dc5ec28380ec873804bbc1d403b26101242ba40fec738047bf1dbb56c1065c803fb54c12f02a82ef063c8037258c107db81f6c07be01cc1d82ca50a4abfa588641061f28f1d0681061e71fa5928107dc40fec865907fb25464107007da0043206bbc043106efc0429ba3d92b04042ac73d92b040428b73d92b040425b83d62b040420079c403ffb3dc92a0403fd36900ff2cf660a8100fe81aae00fe41abf00fe0d8403f706a9003fa 0x16b6a3a56c10a5e41ca4da5e94b0429e217900b17a0a48c7b828ed06be0da01e7506ab01afb0a9c42b3f0759aea54864107ab02ae617a0a3bbb7244241fec9109042ec18bcdaec98a05f8429b977b0a59c5ff2a148641d85ec4b043a40073fc2a6c0a6a81fe0072a82b36070b298b246c1fdc910904006df02aa90a38c79c1d3c1fd0b0b41bfa06807d9c6f5e7c1d650b28828bb0a2e41ea30ad942b2d0a9f402ea554106df81bb6dba95190458402a6108107ba9f07fb0025884c107fb5f067e858d90acc42a7306bb41aea064e02ec39828b1feca95907b6588641eda7659042c92429510a07f7144241cba5109048e0c00edc930403fb25410770a5844078ac70b0245801fe906e80021d098106b9c6b41fb6a72c51b042b21001fe00b0066bc2af63b29a81d8e964a0698b146c107f8c2aa1e990a81da6e94b04007ffec9219041e23d8ec96a0419a7001d9082010b84208041fbbb8d964a0401ab074807841bbe083074a4287f0aca449c1e6706dec287d301f2b1a10a2ac2a69065e48cc8c8890ed089819a2077f402c2a2a780206fc28a706fac037255c10a1f81d2c0b1bdd241f2817e0afb86a08bc1d6800edc53042af5072f01ab10699c2c7b0b90b2076a81dab07ebd8a5506810b407efdc5419041942f1b0a59c1d610ba1f806fb41d3a2280a1ac1a6e078062e81fab07ecc2ce4)) (cond (Nat.blt j 42) 0x12330abd81b3a073bc8a06f029ba0759c2ab407bd0293a421062a01ce306cd02a222fe76a542a0610a442c17c1a6db694a816800681b80a4a81b350a6d82ab01088c2d710b3ba6d94b042af11b60a4fc8a8e901b350b5c81cea0b3c829a50adec4b02aad07689e07ba41eef0a49c292b1f3236075a81831078841c6f141d6b3af075e029b307b8c3c02d41ca91ee075bc1dfe0a7f5db215281002aef0651b40a4f48a0292706cc8e881b330aab42c7106cd42aab0ade42c6307681c07b9c292906f8029a11251702b1101b27a76d95b047c08cc1d67071b01a3c3ac07007b801d75072982ec1dfbbafed7a041dfd07894eec00b1802aec0621b10a4e8894292406cbcdfc1b300a5f85b4ab82b76122075f429280ab9819f600eda91041b31601ee31b10a4942cee2a579d8a81075c403faa54106b0fea87805dbb25681068d5795ec92a041c2c7b07f6fec521904297ba86ec5b06a17b12c1072fc6c429bf0a79c1d2607c9400a3f82abe0a4c07ed81a72e807ae02af00b39428fa06c94dd5de02ae206c98297406acc02e189811eb0adac3dc1eaf072f01ea106ae02a7f0b18c1b27075c8e07ae42af31a70b4d01ebf0a3ef61ba56c10ad0f400fed74042adae72a1882410a1c06d86ff2ea442410728769ba56c10ee3c1cff07bf8800c94150694b246c1a82c91b04d76ec94a043bc38c2b7c (cond (Nat.blt j 43) 0x10a88c600dc9520403b7254100fdc95042b360abc01e38232274bafe97a041e2f078cc00a5f099c2907cc620296a0aca8cd029683ec06980ce4bf401948081101f6f00954240401d9098142a064b82e81a690a89c2b330749c1ca90040a5e098c2807be54b706c10a58c1a3b3341ef0a5b6577252810a8b8cc4cc000a5d49801db807d1ec07407bfc7b429630ac841a310a4fc29610acec2b2706db41b6a74ee81b6b642da823923707480dd01f6959a06cfc2076b82a2b7c2a41ffd06007706206da018370650a6f4007c1eb0a5d08fc293e06da4ee55641b3e0ac981b6a602da7073fc1f682363730a9808ac0194c0010b1e499ccd02d260a6e42baf16006dac7aca0a79c1fff07ff429ddbfa56810fe9538075ffa568100fec1306dbb2568100ec912048f654f042c11f8c1f730a041a428ab001c8784296a2350a4d01b3f3af2cf06cd02afc06d80e0b5f41cf507cf88b0da48b81ebc06bcc2b30076b41a41ef40acb82936101c780a8901b003b2518107fc41b3c06d06cb6d852a04006f1be0a59c8c8293106cf0eb08301b310acb4b22936607b942af906cf47f81d6a0ae8c1daa06607bc42b2b07bdc2cfc07389dec1e210aee4206b947a428a906e0600611301240640631bb4380a894006e1bd0a5988c4293006ceceac72c1b300acb0a22836507b908d0036595410b5e036590601 0x12a0079e1284186b0029ab0ada43948d42de4069090d90dc2a33382b6b0a6f4aa08d0dd41f650adf41e200bc07d9c29eb2b90a6a429b306ad92942a77065a8cf01aa137606a98ddc1eaa076a08f4de0de4de8dfc1ced066fc18e0063c0decac4df0df8df40341a029aa0ada829bc2a70e423337407d902b7c077fc2ec1f662340b78c2b68069e029a60a6a029b20aaa003b6a541068d999d3069c09c01a4406ad128cdbc1c02a75069fcdc01ea8076988ecde2dbb65681376370b92dc1b04dec1ce9066ec18bc3772ad37a00907ca829a2068cc3b61d2010a7acb0a58403b65d81264382d690a6d8a8429fc07d9829ac0b5ac1f3a065c980afd82b6e0ada82b28061b06e01e70076a321b656c1c7ed95a049a0aacaa899498df881bbf062c44d5f803ae90e011ee079aeeb219281326079fc2a60062842a700a9981aa0dc8f95b041d000b82270a6c09ec4077a41efc077cc2bc1f3a0a698fd42a68641e7d420482b680ad902b22079a81da2079a0990984a9002e98d81076e803ae1d811260190b52240a6b49e029a32793bc1803a5d5410fe95480403fa5d0123476ed95a042a61481e763f92c2b610abec1e63079848f4a801e6b3400a5c003fa61014c03fb65c13b50a6989c41de90ae1fd0a507cc0297c0b4ec03aa548100ed952041b8036548c106e2a507bb41eeba86ed5b043fa1d201))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x122e1e42230a08c1ae10ad8c2c6b06ae018260a2841df337947d0a8d512292244b1064c8036dd8410a9f89c01ee30aa9028a23a23bb003dc99d3402a6b0a7bcae81e322660ee07de42bb30b6901d6a06007b0a6d42d231c400a7655041ea80b1802ba606ad41823077c11e88e8197206f801d7c26e0a9f02aa20a280ee5382db715281373232077882c3b06f8c00b481007dc03d09902df3078451942a627429ec2b7078bc98c3ac1f760a6c8a801df7074d8197006acc2bfa086805b02a303743b80a8e803c2cff0af8c032e9dc1076f09ec2d7d0a7a8ad42a3027e07a9828320a6c01d81f6e074d01ab12e10f22620b7c4f46317c07de829e0062e1fd9833e07a8818b907adc2aa80a9f81eb96800f12610b7c01d4e46217b0b3f4d07db5a2e207de429af0a6fc29e900b7651041db33e7062d42aa60a9f0aa82a2c081ea227c0a0b81d3206abc5a05f018b658cf01eb7062dd800b20c0730ef23f0b7b88f8bfc29f50b6510804025440c106390037244c10a790f8ca982a280a6e81daf0a9e01f740aa882d94820100b765304ab41e250e107db02ba60b5dc1d3d0a6a02c340ade88b41aa9065ca18b246c15694744a122d0a9bd2cc1db6339001f6206c0a780aac1e230e82370bf07da82ba40b5cc2a260718c197c26e2b20b4a0036dccc1b7dc95a04acc7e42c320b081fc81ce83bd272 (cond (Nat.blt j 46) 0x41faa4e0066075c08e02c68004401ff907be02e360a9a4286b3670a8fc2a252f0079a04b49f04901faf2b9078c029f30aeccef41fad0af9c29f10b6e82c650addc1ae92244754bf07ae43ae1920100ba434041c45ec18f11a4004a89e42a222ed0a7b820aee81ae607af11c80304a49e02a212ec2c1db6073e42074c802c1ff40a880bac1e631282770ff07ea829ee0aeb8ee01af00aee829ec074c02ea1d2010aa8429cb8c2ac2bab06aec1db44e7068fc1ab432f0b6d01af306bc41a7b26a0a4076b4021884c10ed954806a36552810aaa82a360ba8438041df007643080610e442c106fbc18f80b19ea0b646c1221001fa7081b380a6f428c1abe57f0a7942ba50a7dcb883fc9b8ebc1ae70aed41feb078e83d81fa10aeec2dac467060b01d72064981eb14a30b1a498c998197b0b8812e03c400a20a7902ba40a7d8b843f89b4eb81f7e0aed82bb8078e43d41fa00aee89b82dfd0a6f02dab067060f9b46f6970a9c9fbc60b1a82c2e2eb1ea00b8642046ac2bbd0aa8c2d3d06af0182a2a307da41f75064947ac3b92842c6d22922e00dba510419352740aaa028a63bfedaf95b06e37152813a423507b942dfb0b706b883b01ae40aec07f08f81976003e49a42df807d591a9549fa82a6d0a6fc2b7d46b0adfc29f12bc2683a907de42bb10b69818818390aecc29b70c2c330b0842bab 0x5307ed81d34142b34329061ec2836ca6521905ab89dae3fb5a81d65ec4b04006807107907b0b0881be23c1fb2071f08d0032988c157f0b2fc18680a1c6e3699681071f42e150e010bab2176992810ab883fb6160126007dfc006d781882940150c0810b54308042ab45a3b5da64a04b8c6001ac1c59781bdb0095414044813ca654190429a20a0982e9d5201073c41f7f07e941f6f7765aeeda6219069d718ac15b50a2b421d48201529430a0407593d66910655130630694819e54a986c100ba76505b92e9f716c100ba745072e988641cba6109056f402a1d4c12bc2b30a28c2bbf5b20a7a76e5486415715720087532041cb2985a74b056b42b240b954380402e551015a60b9430804034b0aad80302e660100aee803c2c6100e0b1c80342ca700c0b5e8034c8403c30a6d004120a8bc0402bb400f0aed403d4c0038af00341f7c00c0a6dc02c29b800a0a6e40242a220080a8b401c2a3c0060b68c0142da40040b6c000c1de900377600207bd40079b02dbe0abd42a290a7dc29f52f40aedc4c4a804a0f841fb307ec42be90b5501ffd20af4dac1efc078d02a630b8e82a6d066f81db8144076f81d394f107484ea82c6b06bc81d3a3e60ed8648041a3f862dc1b048e40441ffa14da02a600a7b02c8206bb53981ef90b8dcae829f40aed02a262f112e27d3be07eb82be80b6ed1d8183b)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x482429fb0aedc287f0d87548041d6a0a8f81ff80b4e833377b35e966a0b89ae7b60e81002b82fc38c3942d82c82f02b438254b186c1077941dfe07c752852898f96d44142bb30a1ec29f70aea428540a0c5eb02c790f107fcc5dc2e5d52014a9a975219051b01e000b40a0b0282806ecc1baf002c42b42dc2bc2cc2f963c907d0a0b42c754018dea36ff2a6816ef0e865280402594881965dc4b041af107fa50d43fa1ce0107fb3a3f6da810b4b6d97712c1321002a42842e02bc2c02802942a81d428250b1b41feb0b3ac02a594410a1b870adb01cbc77f361221a42c10b05e883b659601062c51eccec1fe6962dc1b04296bb96da4b042d262ec0028c2c01f41fc2a42b42c81e81bc1fff0b19c1fe107f942cf506280cb7f29886410a1a1de41d2a77d7b3768079f8ccc3b65d601079ed7f801d484c1074cc019080c107efe98b042c10b4811ccb925cb706c1001d01f42ac2882982941fbe064142d382fc2fb1877770a1882dec7734f9074901fbafca6109043654c2017605ba761001f81c41e82a028828c1e293e906100a9523042cec0b2a82c2e0b0901bee2600675c2b6c0abb9320be0029949c127200a6427056d4283ceda610904287b073f50dd842815b473a074f41ce10097522041fa3ca7521904007607206d0730780a006f07e072842ce526300ca421042af023806f982c26 0x42a380a0f828be076a800ee1240f20fd0f80f90f51261217c1937282d690b4e428710a1b4199ea02bf506de81bf400d87340403f2a50100a542704ea82e6a00db83307f29486410729828604a47310b5e3e99486410a2942825070fc3b25d6010abe8eb8361d4e01003943a83bc3a43c03c83d03c43e43f43b83a03dc3ec1f6c00cba6704186f359d41c60060919d818776776380a36a900cb6130429bc0a2c8293a36b3e506dbc82bc0a2e91f82d72102e3c7ab7e30aa8818690a9e0036e9c410b49cdb01d6c620985ca4b059ec1ffa0a8b02be20ac679003a83883c829e70a6e5f903b654a010a2e028be009842604ef420b5942d630a9fc1d3f0a68d9e99cc18310a8a41c3e0038cc94cfd8a029e60b4c800e60e50bf0ee0a6d42f3e0b8ec2d670b3fdefa14ed86c10a9e8183a0b8d028bc7bf07fd99f0ca2e9f196c136867666f7b50a89426150a01003842f42e039c3b82823202b430600a0f52b9ee02ca57bc0828210b58ccbdeb01b710aef4ddc00e00b70bc0e20e60ef0f00ed0a08877deddeee98b106c14ac0ab0a0ed19cffc03ae61017630708840a2901c02dd94a01370b7ed96a050003903882075b418e60a7f4dd190adfc00e00e50e907ff0ce5ed4183f0b8a9ec57c42a700a9999b02cf60b4f0cec1ffa074ed7bc00e80e60e20b05b94a5077a45078882801852999881ffb) (cond (Nat.blt j 50) 0x5fec28aa0a1d1fe82cc2db60ac0afe0182b060b4fd0fa428700b1965da4b042e594e01004ec4e04b04b443ef3ea0dc97580420af0b6881fc2bf20a190013513e082f7c42f0c18266c186007e07cac2bf3004cc4f44bc4a84d42f7b42b07bf90b80215090142e0ad8d0ac7b02f7c0bd982da10b4fc2ce30b2e41ca32f50a4842ae30aec429fdb95da4b044322083bc38428720afc019373e50048c4b44e84d0eacc981dad66a076b0f9d9a660a986c166a0b6004a84944804844ac4c82bad0a1c4286b985da4b043ad9dc1da93a86666676680048c4c04d84d04804a04b01bd0e910b5ec2cbd0b2cc1c7d3290aaf500a5d4e98029908010b10a5d81caa0bdb419233f900654170428eb142a670c20a19cbfd8d98dc01251200fb13312612d0a7d02aba060ec8673679076941c7c66266366400490029508816fe0a3e028b0071e400f712612c0fa1300fd12e0f81220ac063f828e70b5d4bf02971071dc2aab2f6074c4bcffb2886410b5902eef0b2b02cb667a076c82860060dc6119e02b19bc29f00a7b828eed8eca4a0402e109813273f20a7f99802d6a003c82e90c2010f00a58828e8004804984a84a03f03c82cb10a6063e028e1076b4283b6750b29c2ab137a663071c42aa562e0fed848058ac036a10810a5ac1d716620a3a59c429e9668003f43d049448449c1c6e0b2b82a02ec2b70 0x400c460361d4a010030651ac0f00031b00aeac00c40b1006701ced0064428b20050d7ec9fa6b040105d9e80015c1751f500570f0a90046c692a59486410030b7f000c5cded000c5d949800c80a38400c20a00030bb9c0105c81ec00c5c41c6c003242f400828e300231e9000c70860e30021c614d0e8004160165142f206f2a62c61b040084f819a7002241bc00c4f4f9400c4f02c3800513e07cbc0104f41f2f00316700ca956040099004cc4e84f84d84d44fc2fab43e43c1fd4910c2eae0b48828ba985ba4b044a4186e3bd0a1fc18216e60a4cc2a2d004d05ac59c4f44ccf0bea50e41f2c43c0abc823bc3bb5c1dbe073801dbd6743bd0b7b02d780a4c02ae80a8b0e6e50a1f80182004d84c420a2b0287c0f0061c4013e16813516013013a00eda9404b0be950e0c4390adb88061a41a8507cd028ae0a1c82bfc075b298b706c12b052c0b1005944dc5804c84f058c2aec242fa3437068dc2b6c0aeebfb698a410bba8287d0a1e45067065803a1d4e01))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1436]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
    · revert c4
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

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_case3Proof
