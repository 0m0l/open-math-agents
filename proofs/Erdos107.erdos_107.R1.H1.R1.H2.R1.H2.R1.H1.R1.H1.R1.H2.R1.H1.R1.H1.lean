import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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
  h 7 8 10 = true ∧ h 8 10 11 = true →
  h 4 5 6 = true →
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
  h 7 8 10 = true ∧ h 8 10 11 = true →
  ¬ (h 4 5 6 = true) →
  h 2 3 4 = true →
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
  h 7 8 10 = true ∧ h 8 10 11 = true →
  ¬ (h 4 5 6 = true) →
  ¬ (h 2 3 4 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 4 5 6 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  by_cases c1 : g 2 3 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,true)],[(2219,true)],[(1110,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003982ea10601003f04941d9506010048c1d94c601002123002e82fc2ea1c201002f42ea14201002c42e9d0201003c43e81d950201003e01d94c201003a81d90c201003d01d948201003981d908201003c01d944201003881d904201003f82dc84201003f029c84201003e821884201003e01d884201003d825484201003d021484201003c81d484201003c019484201003b82d084201003b021084201003a81d084201003a019084201003982cc84201003901cc842010038814c842010038010c842010038403fb700100500fecb4040102f403b72d010000001fc10ba00edcb20400b800edca60400b600edca20401803aa610100400ca984040000003f04032a600101100ca9740403c032a5c8100d00ca9700402403ae1d0100a00ca87204020032a1c010062c02ea1d010042402ea1c81001ac000023c100a98710401002ea198100000027c100ba864040000000f041880261d941001800261d54101e00987450403c02dd510100e00c6540040300259500100a00865440402002195081006008654004010d007654404000000af04a00765420402c0261cd4100600765320401001d949810000000bc10076524040000001f040261c14100e0062102040300148400100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x43c08ee61cc8241003e2550c824100bfeda10904027fb644241009932ea44241005fed51090400ffb4c4241006988fc3fb72e01008f43b726201006b43b6a6201006808e43b72de01008dc3b729e01008d43b725e01006dc3b6a5e01006d43b2a5e01008bc3b721e01006bc3fae1e01006b45bc3b6e1e01006ac5c0372e1e01006b03faa1e01006a83b6a1e01006a03b2a1e0100698372a1e01006906a43eea1e010068869c3aea1e01005887ec3b72da01007e43b729a01007dc3b725a01007d43b721a01007cc3b725601004e07c43b72d201004cc3b6dd20100217e005c45d82ea1d201007a83b719201005c82ea19201007983b715201005b82ea152010068c3add5201006845802e9d520100216d005f85882a1d5201005f43b195201005ec3ad95201005e436995201005dc32995201005d42e995201005cc36195201005c432195201005bc2e195201005b42a195201005ac5d035d95201005a45c831d952010059c5c02dd95201005945b829d95201003a06843b72ce010021630048c4a02ea1ce01004982ea18e01004902ea14e01004882ea10e01003d82e9d0e01004d84fc1d950e01003dc3f02ea1ca01003e82ea18a01002c83b6d0a01003d82ea10a01003a82e9d0a01004a84cc1d950a01003c02ea0ca01003902e9cca01004b41d94ca01003fc1d90ca010038c3a02ea1c601 0x1008d9094c428100de08a10d484281004effb6a5641006e3fb29d641004dffb699641004d7fb659641004cffb6a4e41004c7fb694e41004bffb654e410058f2e194e41004affb590e4100bcf26190e410049ffb654a41005e0cc7e61d0a41005d8cbf661d0a41005d0cb7261d0a4100780caf261cca41003f7fb54ca41005b76610ca41005b0c9661d0ca4100b866190ca4100783e550ca41006fb6550ca41006f05ca6150ca41003bffb6a4641003b7fb694641003affb654641003ff2e1946410039ffb68c64100397fb64c64100ab66194c641004d0bb661d0c641006ab6550c641002f7fb648641006a0b9f661c864100698b97261c8641002dffb548641004dcb8661d48641009f66194864100490af661d08641009e66190864100693f95086410068bf55086410068371508641005fbe9508641005f369508641005ebe5508641005e365508641005db25508641005d2a5508641005c83f261508641001e7fb4c8641004e0a8e61cc8641008fe618c8641003d2614c86410038e610c8641004ebd50c8641004e3550c8641004db150c8641004d2950c8641004ca550c864100197fb6a4241005b49bf7261c24100187fb654241005bdffed540904016d0bef98540904016b0bcd9854090401690bac9854090405ffb64c241015fed53090400fe0b498543090400a423d9874209040)) (cond (Nat.blt j 4) 0x4aeed3214a8100ca6cf214a8100aded3194a8100c96cf194a81009aedf290a81009a6df250a810099edf210a8100996df190a810098edf20ca8100aa6d314ca8101084bcddaea0a8100ffdd2ea0a8100c8150ea4ac100a990fe1d258ac100bc90f61ce58ac100fe90ee1da54ac100a810e61d254ac100bb10de1ce54ac1009ee10e54ac100fc90ce1da4cac1009e10c61d24cac100fb61924cac100be0a8a1524cac100bb10ae1e590a8100ba90a61e54ca8100ba109e1e50ca81009b1d2194a8100ae1ce194a81009a1d218ca8100999d214ca81002a724b546c100af21cb246c100bb8fe661f0c6c100b8950aa46c100b8150a8c6c100ad0fce1ca586c1008e0fc61d2546c100ac0fbe1ca546c100eae18a546c1008c610a546c1009f60ca546c1008b8f9e1d24c6c100a98f961ca4c6c100e8618a4c6c10089e10a4c6c100aa950a4c6c1009f9ca194681009f1ca18c68100881d214c681009e1ca14c681009d9ca10c681009c90c9486c100ad6152842c1009e950a842c100ef25288428100abc8821524c2c1007be1064c2c100a815064c2c1007b0e961d2442c1007a610e442c10098150e442c1007d214a442c10078e10a442c10099950a442c1009dcde61e54c281009d4dde1e4c828100e909ccdd61e48428100e886e9d208428100e809d55208428100df90e084281008b10c9442c1 (cond (Nat.blt j 5) 0x40079c96dc5b040077a96dc5b040075c96da5b040073c96d95b0403abb86d95b0403abb86ca5b0403a9b86c95b040377b7ca95a040375b7ca85a04036dedaf54b04036bed9f54b0405a7a8edc4a0403ba573987d54b040379b8d964a040377b8d954a040561a8d654a0403b256b987c54b040363b7ca94a040361b7ca84a04033fb7ca64a04033db7c964a04033bb7c864a040339b7ca54a040337b7c954a040335b7c854a04052d363b8c654a04052b331b7c654a040529a7c654a04052737a533879654a040339b86da3b040337b86d93b0403bbb76d93b040335b86c93b0403b7323b76c93b040331b85c93b0402ffb75c93b04033bb65c93b0402fbb74c93b040366874c93b0403b24fd987c53b0402f5b74c53b0402f3b7ca83a040339b4ca83a0402efb7c963a0402edb7c863a040333b4c863a0402e9b7c953a04032fb4c853a0402e5b7ca43a0402e3b7c843a04032e4e7874963b04032c4e5874953b0404a1864953b0403764e1879643a040326748653a04037c543d92b0403a6954d32b0403672b3b76ca2b0402b1b74ca2b0403632afb76c92b0402adb75c92b0402abb74c92b0402f6874c92b0402a7b73c92b040360873c92b0402a3b74c82b0403684a7987c52b0403664a5987c32b040335b3ca82a04027bb7c962a040279b7c862a0402bfb4c862a04032db3c862a040 0x6a1b24ec13f658c8641962d51b04218c8201471335005b90a0ec96d54b050c9946c11be005ad3f5156e0fc93280554723aa3b656815eb56e3f9d9532190520fc9538046dc6d42e990a014e3007432606a3b65a815bcd964219043f259201ec96519042fd68518f72544241932d51b04aa6a3b64e8153d014a12f98f0dcc98c02a195415be62914fc13ba99724ec153e011e054620e20be0624bb4ec42e3702600e05745bc0fea64807724c8641a64c93b04042433c0fe4b75ae3b40ba011f7aff72a81011efaebf66c1019d51e6ebb72681010d7b6be62c10178d0cfb7ea628101787b3ea6281016ff73ea6281016f7afea6281010afb6be5ac1011afaebe5ac1012f509fb5fe5ac1012f7b1fe5ac10118eebfb1a8101186ebfa5a81010feebf25a81012dedff25a81018e50f6ebb71a81018dee3b71a81018d6a3b71a81018cd2bedfb71a81018c52be9fb71a81012aedfb69a81012a6dfb29a81010beebb65a8101296dfb65a81010aeebb25a8101286dfb25a81011fedfaa5a81011f6dfb61a81011f69fb61a81011e6dfb21a8100fc6e36a5a81011d6df6a5a81011ccefedf2a5a81011c4ef6df2a1a81002bf25bf96c100ecfb6be56c100ec7b63e56c100ebfb5fe56c100eb7b5be56c100fb6e9bb56c10028f25bb56c100fa6e9bb16c10178ea7b7168101786a3b71681016fe9bb71681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x15f266f1710fd0aa183fa58a010f2064019b401d0c9012ec2380b30a3a85c93b04bf406eb5ed66a0b34f00076426058fd7898c51b47969f255281229f2592810a3964d53b06593b4ec162147100d532305794bb018003254d413a95d394cbdb627a7c962a0401bf2eb6610aa4e707f344f44c57fd78bf94c864107f4e024c88c998916de9f250a8138f006f13893e829d39028c80e400c9655041efb2594a41204e17e98b16f403fb55414a107a4bb781b4bbcad4acc8ac03f2488163663006de53f92b04bfcb8f25394ec15af1872001b50a04bd07906d56700ca6510564d8d96e4b801f4ad8ad18b17f90e97247781d3b2594e411315f35eb0744b54a52fbc94d53b056ac3f250a01a8ed94a0650b546c1001e52db72588641141b005a15292fc4241fcdc93109057a77254c6413720003aa19410b8065066962d31b0579418a99314ec1a64ed3b07714c86414a85a736cdc653190406a506d4aa3b63b01401d90d81090c41a90ed0dd43ccf55b8b5eb3673818928cb9d25767801a03ae06b4a86be5fe109f055f236a196e9f3b01d3f5d005fc1a929c18d754ecceb43f25520119af17f01d0c4201279dc95219057b8d9b72594a415b568eaf6590c6414f75c01a30644a142957a1d78cca7c963a043f258a010d5b1580af50a58076320804cf0042f42b562a8ed54a045f909001d8c9815bd (cond (Nat.blt j 8) 0x10a00b8a84c53b043dcee8581a8b19394ec150023a12556242c47643200ed95704037258c137e37c36246207462d67c642951b0459cbff19354ec1015cc4814f43e46e58c08cc037194416ac6b64e463563906fa7c953a052e52dce9c3ac6b51d403724cc1a74c93b043ec1d0c820109bf56b43ad2a0053562a22d6a7315bd5b44fea1b656c1c65d93b0719364ec162f532910b054a7197646c13a0428651a059bd88a9f190a81a8ed64a0590b646c1014adca1888f8d58c6a403fb694156400da853043b94ad0c428d7c8884b519ed9cc7792a529d3f538c2ec5e42b9a851b4da73c92b043fa9ce01135167dc652190618f64ac132f5e8a86c95b0405fa399b43a1494037254c1242850e0be19e92d0d990ca546c11b75faa8d943a0403b71f94275e80e45210b52f3a74c92b053c0037248c173746107b0af43f481f19a4f841f58c534270d5d02d004fc1f65340e14fe0ba17a282b9b210a909179510cbc01ed9a0f801f18c12426d964329055c82c805f16f70054321042f93ec43598d8f41e0bbcbc59c57d17812b42981c02801f030b0a86c53b04288290ee02cd3d0cd828d8e1301bd17b801d508416600752ec66e298e8ff81c17956e4cd92882c41eced804f56f20c2e93dc2cc29d7d052599d7a98e51d4a095b01908fcf01bc53d17a403fb65416650b84f50b10a547320f247ac7637 0x4cadc8c67337313e5365c65d92b04ac130da849e8584035948c1523011d918aa0b646c15af015c159aa365528167c007f85e56d8b2475204fe7ba4dbe0ea9cb0585598216b4ea26a3f80b46ad0b501ec123a94bb12d0d1cd6bc4f8cfc036544c16f03f0004d82dcc8201963d52b04b9c04662a84b61735b0009521005be51c538c4b5b8461640b327700a992d003b65541223184c85894fdc8ced4546f6bf102c49d402a44b21f46712703a20eb7438042dd0c2014a21c6f91b13cb65948641a86ed5b050e194a81016901edc90e1444b45ffdca852904929bad5953b4b00d9523059a4de805a107800edca0056e0595689bf056655fb13e52e56652643c42262a67d25bcb72a08641569a65d93b04da06b83fadd201032a3b56c1ca8d95b054f02a88d32a3552c16ebcaed98a059ad2b8ee805772715af13c355e41b96c49204d41bc7d41b5bcc70a85673730a72bf7ab13a00dc951044a1ac82a0180e91a903fa9d201965321907e54c86413fb2e11e356b0701b3864d91b057a4076e5a91361c3fb29e015720feca68044b41959b9bac3fb2960107300fec9104285afd989ac49953101b0e0a90a3097902f0adc29c01310fec9880403b254c100fe955055ac49c79c5cc483aa1886411200e90086420059fd8e8566436b0bf00e953507257b4ec1427fe9310905588eb02e1a901fc00ba)) (cond (Nat.blt j 10) 0x100ed9840403b619414fd5675272ed46f00dc641043d1db8fc8062f1266676691f40e50ac66b2791a200eca67041cdcb418818296a906168200206248dd5a01bddcac18018276a72aa4327a82362dcf9ca468c6fccf81b44f4bf1df831e3a8d964a055842843bd1a54bdda43c0fb403241ef62c4f61750c6a06ae50f546c12f31e32a176362500014c40411e246576513253b4ec1c64ed3b04f8cf9c5c46f5884bbc9f405ac62213d942d31b045b0f8402fc2f822c1e762400965330772594e41178c65ed3b053c4ba569c6da5934cac1370a86d32b05cd4bb5cfd2fc4dd7ec5b45c5194ea5cec066f2f677800b874105078d8ea13b4ec11ad4ec5a26f71b100d932306a134cac118fd02e10820100b7424052e1cd17d10f8700bbddc48fc6e97ddba0aeca33d33b1a800d953505399bc46af6594c641ea86539045f1a9023ee3fe1b52f401d8c943d292cc0364c4c1a85ed3b057b404a62e82386edda8643905fa19a1da47dc5fc2e94c5331bc1b80acc2dd0ca0133a079008532005b908a85d93b04fe1cf02dd08201428531a051e2594c42415bf428310a06a0f646c1016b94811a10a82dd04201011e9ab5499b84a88ea84d92b0402550d4173053e42e2344fc0b40afa84d93b042e10ca01084320804ac42adae82b56d42c82b8dfd0b5bec04742261e64ec4e4637245b82a5482a1764ac1 (cond (Nat.blt j 11) 0x43b6152012fa2a02002a5954100ea96e04a5ddd4e8183013430b99aa198018264a80a206c4cb2fa00a8645055cd7ec18b57f3061a43fb21e016be438520a0518c7c8ea95a04ba3ea548641a965219049e04983b6192012618b646c143a00e856bc4801e418ca00eca83058d9ff10c0182612a00d965504aec3b9afd4bd5a57c418ab7e96f5060fdad4bbffaa59641fea910904ba618aa46c163e434c86d95b043f7e5948641652a90b049d5c9c00706818277fc060a5155d9465ae5a65a462e4766f9eafd98a05fcc197faa14a415a87e4fd95219047e8488dad0943d3faa0864153800dcd077c06b1cb8ccfcf065ea8f96b042b418733e66f3f96530907e594c641fea8539050614c2814e80b201bd14ac500d985505fb8191fc1ff45eafdc8a04d7fa7f100dca81043dc3e5cd5bac8b96d17f98d17d93c9be85d1db48f1f898e8fb03cc3d0a80077818185fb5febabf7268129fdc30f377a6e90098501058cd8b43d802b6078fea864905b98186601de9d84d91c7f5eafec9a0403faa54100fea850403faa0c100feca407faa1024100ea84307faa10a41fea843904be7aa3d52c1008540104021500c100e854404021508417ac76800fe85505e8faa3f56c1ea8f95b056b56bd6df2a3952c12f2a8e954a04a87fa548641fea865906a3fb1a8142a6e27ac5e67330772f22003b6a001 0x11c5edad018a0101a401948541652d91b0493e876200298280036a44c136436c2f4fa96219040064e9bd9be05bcd25cf8186214acd5d0188ec807fa0095425053e2df654a8116d061e45c8183f73b5e153f1822b05717cebc03faa96510907e59442413642f46ba7a6651a90b0405e1b655281fa9510904ce0ba0073d3f362144187917d0eb0b507c074062a06bdbecd8c84ef061c45a802dcc9016ac6b02a55b8060d8032e584153516662d2b26f332d50a9959c2e590e013a496da54a05300eda5506a1b552c172d00fb18817e85ad6d8a061c85d83902b81d41b418ac72233c5ec60ca05b0182800952050474c0254404157e060a96c05859e93e81866da8651905295ca403b6a5416e4c8da95a0654a842c10168cf957cc5916bc5942f429c1b8198187a6ed26a0095217058d818f0060b802dd0d010628dc33300a95150419c3aa5520186a954a041fc2c45060f002dcc98166f0608c4d9697659442412735340b8643804dc4000b7322051cd3af21ba56c101ae480ba954805ad36a5486416e100ed97904d56818a018e206080183c1600ae0787d7061d8f3267a366c4b4566060c865b613b952da1b04bc58944d44df21bb56c146cda862190586f300a910305ab803b15bf13077e5614af57b060dc4ed79dcc82a41cda4818666b94cbb5abc037244c11e14aa46c1852d91b04032a44c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15b5271535c8d943a0400b7862a51b05ea1a880467599ed0f44fc4a43c03a018fc76f0649c380bb199c18b96312ed062850dd9dc9cd0e723b65a81011959ed443d13d1270ee0e6063e9db419250be1433a167943b09584ba818b762f2eb061fd0d49c400659c4f04983b4395310e819e90f019240bdc8ed95a059c4b8c18f81ff76b06384bc5bf578cbd818adb7ed54a05ac86d80063a57fcdcc943d063d9da4ec5aac6b880de8422341b2571062fc067c6605a453c0629018be06f6f826647a3fc267017f5aa4036a48c1530b7da54a046062d419341c18ad6293b166f43324b899e54e56850aa54681062e818a0b7da42a05bccfd405f80638803b6dc816a3b74d92b0418b0064bedd764ac10629cda50cedf6a52812db810b2df6552812ba671531579062cc18796eda9432190418cfc2df650e8101ead0c8186866012a0f40bb0b30639dce8e8803fb2981062dc4f5e9c6ec6c01bcd8c1f1f0b323636d54c00541010418705f60b8410804699afc18ab14186b53f4ef222865a91b07197686c176d729665068c6da95a04042b5f50a80b2377096f45f5dacc9d98dee45010a829cde02c5ca3f2a44241a84d91b0594aa46c17677b532301791099cb018ac1b0502a0d888e98d06957c03f83a02bc29cdd9df01901c418bb72e22b283dc18c025949c1677064c4186f063941f8025440c1722 (cond (Nat.blt j 14) 0x5cf1a8018fc718c0ee0ed18c6a42c10ed742805d3698e8101ca97981928632a91b07e58c864157ec5da63a04eb40062b52c019ab009542304025909c17c19301a617013712f065b9f904908a96321905cddbb41925c86da3b056f804abda8653906196a4ec17e967d3f5fa965390658a8c6c137b6e73eb865da3b04017d16712e126064e9eb4aa93a4f00b74360551bf064a88b92f8192606591ee8fd0f00dc851045062993dea54c86412362751280bc3f87e24e43e63f66ba86da53a054caa46c101e951fc03fb64c13c19201761601270ff064f83dded08c45063d86f06bdca17c9c898d818e20f96e000f965505dec48465f91bd653d91b0594ea46c1060a4dddeed1846f418741bc00b063f05c84f048c3ec193a7b057c5aefd932190721764ec1018d45bc4e44803e0192c77f6e12a127c20187c064dc3c1eb4f9c19c196e47346346d4f9063bdc8dc857adbed1bd0b5ae403721541fca93190499098a192a4ec14a63ee46626500dc865043e499c9a0187626977106b26a842a91b057a018b653a53826dc8ed64a04062e1681320f90f106495de019300e9063d9a99f468303089d4e4666ba73027a063b93d80063d4b0feb738043fadca0116512f0f60ee064888a5dd4192d0e67a33bd1c18b956956556b063ac18b74b772772b725320c8da54a0723b552816bb1bf0d3fc66a7427 0x419b7060b5db4196b00b4324054c83067d418ae062b15a8187700b863304aa1141b060d5cb418806b276a065a17a019a97fc73e2fe572064f819b4060a91905e81a96a818f70f42ea7f201ac47ac6d45f05d019a87fb73d2fd571064f4be02901975066cc1829463065e54dc1f4186927d58b7a52418ab2e6179060cc84f937e09da579c19670695a9063d83ccba5fc400a322d065e09f01868065d07a86d05ec5cd1888c088c19366601019fc063d6df5d4e810702a52e746913146517571d3694e810710019dcce19764ec16b6432fa9310904f8407f206f07472e5ee63a1fd064c004f34ef00c932505cb17b18e07ec192e001862061853a47846ac5c85a8197e7f12ee30032550810619c02615041061a01e14ac1c47cc8c08891d549548419690669dff549c5b54ec9e833460609c223922a063c004e622e223062fd7e8193e22422567c2267e422722801396a594c641617d88887d5ab01928a963109058ec04e2275060e1be9e90f2201f3064998e826aa1730683be061c00f96310904a3bcb7da63a04067c062ec6d868059c4fc19737e62e35220686c1bc7e41964268060d11b13f1ca0ba14f0192806580197e7f442e066e5045a524772063854066f41874060fc03215081060f05c86d93b047e5ff0dc8da96a05bcddf614ea46c10c0060c8795ea47f19942ac04b81419301f61e9)) (cond (Nat.blt j 16) 0x13a84b8065e81972060b0fec183c3a9a84d53b059f4a88197db8ed94a057f0ea805374019af443a0193c066e48bc7e47806e019ec060fc19f71b0067985c00372a44100da9520528c02a5944172400dca6305484763d5a35250ee17694c864176c964a53b0590a946c16380080669c89c7c46e06c019e4060dc91038019341d2ed48d3fd9b659368ec176e00606695edd48c8947bc6d86b819e2060d4700dc9570725768ec100a953305da9c819a0037294414fd002e419aa2201ea1b11a9066f4183033f62a53a3f10149c7fc7a46c06a019e71a0060f51dc19ad1a90c39518c38818aa2b1062f52fd3fcbe9ecdba5aa41867065fc18235b1c82da1b040063d87f479c6b869819ba060b4ca824fb0af26c0018e45240b506699ed12133065a19c9d989ecc387f07986b46951d019b323f5722c98832f75818640649c28cae0be85e82a11e01822472424ca9d91b041b8291400187b522065e9eb818a300b74220418f823f0b223c56d22d26a66f7630668c7e478c6a868819e1060dc18b9062dd5d4d2b4759e419c542106c0c186123e700214c881063fc056b0dd95cddf84fec406b0b43108041a004fd1ae79b940062aad3698e810a10656e30018ba061cd3e82ac8d55995a089898c18ff065f1ea880eb7328050ac4a0193d66773b2ee067c818782700db73280402dd8dc11ef1b91a0178 (cond (Nat.blt j 17) 0x134c065e8b06598eb90ccbd4bd9ead2dd2fdd87fb248641864c92b04df97e418f20628c18ab00ec874043b1d0e0108bcda8c039ad372a19641dc865190418b2066c3b2bf66c116c74ca91a046d8077b5bb067bd0980215b01969770ecfd98a059b402594d41d96532904ddc19e92a44323f957d57967b061fc18f557100eb864041920ebfd98a0772194e412f04ae0019eb23d2271ee1e6067e92d4186d0f60679dfd5f1818bb2ef2a05b35b13fe73d065a1284fd4266763967742e56f56d3f3063f419af0bb0159019ea14bb9e0f527f5b273c4a006798ff41967278965da3b049d96bc8ec8947b079019f8061ad2cca849d1cac19a7d96310905ac1ae8ee09e55a81866063e803b68d410b8062840560683c419652382221e91e1067d4bf018680688018766419b87e65362fd08ca1cc9df1ce0ca5a91be96c14c019a4060c94c8ca98a03b8cac0069894fd96019b77e5535379066a54ec3c019642372211e81e0067d01867067fc6e12bc9061fc9e54c440fa194bcff4197d089949cc99cdfdc9ced418636ad3b90668d7c402362201e71bf067f86dc3bc19634ae20187e2785300f9154b8036591413e400ec8650565419b47e2532668066f819f12f8061901974064ff7254c24123a5a93bf014e84061e944c19b27e05302321fc1e31bb5260eb666067bcbd818620678018723fa 0x16fa2711e4ecaf96b041979017a02909947a9be12f89b94c000a3068fdaec1a3b061dc010c84c14a20f1632154d84067a5be84f05bc1ae5065f8197c0ec8548057a7b23e5ac16f61330178c1fd8c4dd8ddc1877637629269114ac05e207e061c91f98c1f93b2be62c14f94a510fe5bd4dd0dd58d7b23e56c126652800184ea1c068a41a376e1068cc196236978cf5db5fb58b41a614a85f3063d44064ac19234ab4a300ca85304fdb723e56c16f1371001e17c018f27ea068f98a18a9af8e00fec9507fa4c86410c19bd62e06e139061b89815c019a5670dca910904d988f94a405b8061a179801d4c9810689dae5ee4da979dbac1963484fc5819c432f2a365ac1401970674060a80063f41c56d403fae941063d95b089b6a148641feca919048d818f252000ea9360403b68cc11290ec5b24aa0690178c18e57bd068c5ac5ec403b25901064e06066c5b888dcaf98b05297f7214e414fcfa93219040321940112201edc1a2b5f7744a0183d53f065d003b2a541335063a805b7064cfaff65a81ebfdc6a044b4de407620606726225fefdc921904e4e332d0eb7408051b9d88ca802a084c10638ffb2886410019f71c1ab31019e9066fc0194418106ab01ab4006520504057c1fe006521107f65946417643cbe4197d38055cdd5e47ec19f166d67377d06ac4af419f33ed962da1b07f6588641))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10ea62e06406290db03add0a0133e069c48771069b48a93b91cd5b4188a85deffb24c64100ca933056fc3edd0a0100542010418754c1a24062d419aa464064dced95e4684ff08d01a2c065a49b46a92f8d90010c8081676f953209046ad5ed49c4e05c800e262676a06b9018b206af95d01ae827c064f018b008d56e4fc148cc1a6601894385da49ecd76500a9615041870066f1deb6a594641fa96519041934060f06b8ed96a048a53dc183d772365528119ed90a144281063f7217646c1017f42e6597686c10a30b2063e09ade81ec86c43b210a01017e95a09c002a544c106ac41abb064bc2a88068e41833da95109041922001a2206be9ed57dc2cc186d4310698419f20628c19780054211041a78069d01a726f26ec47b46a52053600fec9704280b999f4192b194c403b6558127637407e061e9c902a90bd4f0192286c954a0721b696c1065bc8942881924064d36a5886410a353f01eb82b01ed9e019266e6522060e8182c254f837202765386a809337d4418fe060890ac00ab064c54fde274017b82a8cec9d594a442c15ebfec91090418fa2603791e6064b8197c10006591ea57ac29c19612f706c8c1a63068fccbc6f5bb5afdcb41b4ed01a01a35354ad49c1dbfb24ca4106098cb59b81920101a6c069a018207f8065ac19b93693f37b4063e0ddc192c53a0d4e1926f6a0270 (cond (Nat.blt j 20) 0x11f83ae1f5001aa412a0a4063e819ef06390eb0188dfc1ab20692019b07c3851a90b0419019418b97b1077063f4ea0aac18333e40019e512806a899b0606cb019a20a206388df41ab07b006031f88ea819c19ae0fe0f35a8062a0de018c19018b807606889d7ba062b8406d3d6b018418fc0c9d48f42e1442013af6777e52fc6bf3a6060c4aa4f8801260a70a2070067e81b09d00669125063d41929063b418213b21ed0659f21364ec10a50a00a406e067e01ac1a89c80069f599c48c1f418bd37806aadeadb1def4a5a731ed5c063cc19e800a865405d3a47818b207006984407ba85c91b042063ac19253f23a0065cd0d4066447f0c1972068f42bc198a9c07f97fb068f2a3255281001dc18b737206a95e95537f1c19b1065dc1b217790800fc660081aa052123d4a60755a0018fc3ef72594641ca86519055f419bafec9519041c41a9fd000f7071062c4de4f36c069fd60639c19bc103b0021944c15a2fec8519041f0197b5a90a822c001b3b0f406e062b8dd8c369069f1377c47206a881a784f90d683721886412bd068b0343a0e9065e40069b18d83c81b018ac37428d9c1a7a45de81a762334f747c57606b2aa7727a42cc34e0628818018e2066dc3b3f65442412018f5062e4dc06e41d94dc032a14410770ec7428043b2952015a274c853a07fb2a42411a8853a90b041a67001a64 0x106ae4aec0254c8413fc729069b57cd90699c19edca6521905681f93f724ca41dc6f95b041b30068b4197206add28d5f12a15b7f7244241642c91b04006016b061b5abcc09c8c1a67069a418b57317bd4e6066dc4b44e94d418e34c4a0cc419e7067c43e95ec06ae7c5a8186c069981a6858ed4d6a42c6067c03081b2673012c1395ec481a6006799357a01e6ad701a6731a8ca1419ef00ca865041bab068b41a64064c8182032e439095c81a3e5b85e64a0063b806ab1674cec8283f724c641395d819e20180619c595afec6539044843dc03b29941132068ddca402994cc106bfbfb294e417e1679001aba50581500954030419b766d639060a4192d12406bedbfc013e6a2068e8a3a93a8068e3fb254e414e1dc9532907f7254e411755bd0ec962806e3b25a8106bf41a2f066d55995a5df772994e4106b98032a19c1066f43d17a76a594e411f4066b018ba019e4837f067ac19e7066a419a1569c965329041b32061f9c999801af800dca95072a594e4106bb818f45e0063f8037195412be5a3a95dc3b0419acfdc3219054fc00d9b80081b68002065e018be061d81ab43a10019e806a959bc4acdec29418fb06394198eb4e8018c19c1ab3062edef5ecc1e41a8f0689c1a257e5496bc1919ddf9c906cbc19b1066944842f81803d96ac18ab062c4707009aedb8c5cc2b029c2ac1d419ff)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x106c906d41b01afc06fe01a7a232a3716c112306ac858d1e0182806dd95d41babdca9659042841b196ed06fd02a590a010086422041aee4a3066bc197106bebb27f56c156fdc96439056b98c4006bf5bc828c6b83f546e806506bd41aa806ec81ba7068d01a28067e8a815ddfb81b701c032a55c116afeca95904afec9659042d3f54c86416be060c92e0acc1b327b67b04b9ecaf54b041af206694006fbc1af76ec07d1a80f739b881ba1067d15c5fa01b6a06a881bac068889e81a2e065894981b3606fac1a6d63a00ca9520402a594c1feca65905adc56bdfeca51907b2bf56c10ef962a51b046dc1962060a9fb95e81b2a778006841d01d819a30659c19650608c1aea00da855059c3b1be96c10688dacc1923a9642190719368ec10ec642804017b07006ef81a6071106cdc19650658c346c068844bbb2be56c17fa6b2001aae06ba01aba6bd17906c3c1b3506587b1be56c106588cf93b41b2c3c1ae914642373006afc1a740688070b11019f45ea0bc4bd063f9fb01b3a065f01ae14ad4b14b2b8ec64a0419b94244b2a84c93b052c81ab3001aaa6b9061dc1ae4068175301ae60095415040254c441082b05881a23241b2f064ec8ecff9cac1aba12e5a35b5183ec1a32067b5cfc1b35065dc1abc4a85a14ad5720ec20006a9c1ab36b606506888806cb8193e068a13f0193a4e706c989 0x46e01aa1007e9cf83bc1c3d06bd81abf0b17b20a0734141bb6065901838061b15d41a66fec952907f7254a415e25e10e072c06ea81926069d01b76628a964329052fdaa41a7d1b4003ac1b6507c730165081bb8065881836069896fc00ea681a6707b72f06bc5006184920706cf819f1102f41a716254f727d52c153e0ec94380401f2067b819e606cdc3efb27d52c153ba7c943a0400e41ef28183b0c20a606cd81d5ca4f5b0501a6106bb41882a16b97b98fd9c43e0180187706606de53f94b005e6060067b01b37001b3c1ed73120183906bac1c3006ac8180906ef81a7100da865041a62444ec1c828de901b3306ba01a7e068e1880186a7bc7666f8379fec5219056b019eb1fc6b16af6b906cd2e3aa5a815e9c964319041a65a64dc3b056c17e3f70c4241007981c2906aad9feca859041bb6068ec1f01b2c081a77068c57e4873f35699acc00b91e4241a9bf81ae00dbe13c83b7f72546410ab5f3068fc00b77261e20b507906ca41a1bf0037255415a2194fdc96590560e700dc96507259086415ee4fa15dd01a3a06bed6dd39c182e46bb8ec94a0419d5c0850006cac2c5c806f02bcf06ecc4ac1bff06a841aba4ad16bca8dc6b042a4947f060bc1b7d1d6f7719086417706ee0ba9648043813d56c81af6dca8439052a9194197800fd95507b1bf56c15e8060068c800aa6f9) (cond (Nat.blt j 24) 0x177026f067e002619041068cc1a37068c56a5db6a1b152c13b9270070e01aba0a933006ab9b9b21b552c1a96f54b05466c001afc60498b42a1853fb57a76776b0f2068d41b7a0c18e9101ab96e5dca931904c840581afa244910a040d5e1da41a333f976506fb41beb061dd6a98f1e94006be448c85509c300dc986055d9d9c1a3106dd8fddd8dc841c3c067f418e5067a41af276906ebd8b13f8bf01abd5ec63b5ee5e706dd01939066d4022c18485306b801aa6070c8193e06ff41ab05634e106bb41b75065ba19324ec17bf069dd8e15d01871009532304187276406f981b7106eb018e2066c9790193600206db800819fc003f0e2270fb06fb41be906684197306bb01a7331d84197f2c19bd071dc1bb528197b06e9418fd215b93e0506d80406aee18b246c117f0bab7ec95a058d41aa12fc144003e4b22406498806fa8197e06ba45ca8521904873d065ed3d1cfc19791a806f94fb46adabd8cc1a7f2fa7ed73b852a047c6e3b25681003d488071019b6071c01bae06f98197a73c15ce819761a5065e03841c24176069e83b218a013e9003cc506f903738065d81abf7345653e8070881a78003c83c47f418ff1027370be06f8c1bb306ec4192b7e106dec7b019711ba06af81aa30c01fc7600f10c1bbe065a01a68060f01be2117941bb2064a97981b7a730065c0606af5abb2a194a41 0x400c216f7f000307365a9801035f3003062f400c1c07d40081c31001905a49d01ed806e501b41a3e7ae101a76069c1eb03071e01afa06bb83c43b09a50ca946c106fddffd9e0f9818fb06fec00621675c1e5806c06a482069b81a3c7ac26617a06b901bf666b0a1677060a0fe96f02944e828c1aee07f6a2001853581e059912717b5068edeacb1de8c3b41af726517906fd59d818fd57f06eb9e942c839da841aed080077543ca86539040341a140753818be06fa81bb562f5774fb00b8644042c6e1bb56c15ff06a8803c1c9006dc72990864127fda64219040329d94107d071b81aec06b8819e61bb00d06e1818472672c1bb006fa418b30b864280468dcf019a4067a01be206eb41bea270627ca53209059a89e418ed6f706fb418710d99192a54e816230b912e06ba8015acdc8d5c81a79002489ec0261068181ab506ab41c61066addb4197306ff41c320688c1ae5a86dc5b0401019802a194c100313277300206bf4054206a9dd9c197d068ec1ba4004bd4081bf806fd86e418a25b56677b0009072804b88e41809c81a61067cc1a23067d419fb5b777306eec1be7101ba27ed5bd5f40fd5f20659403b26101152da19294ec15f1070ec1abb063ac1ab1065c591aa001af2181c7d404ac8d819f05b406f901a20)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,true)],[(2219,true)],[(1110,false)],[(564,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400fc0b7650804007f0ba72080401320743208040130064320804012e05432080400ba0ba81080401310ba210804012f0b8210804012d0b7210804012b0a72108040129086210804012707621080401250b5210804012307521080401210b421080400ff07421080400fd06421080400fb05421080400f90f204321080401403fb2d010040f800edcb4040000007f043d403b72c81003cc03b72981003c403b72901003bc03b7288100400ca984040000003f04032a600100d00ca9740402403ae1d0100a00ca87204020032a1c0100606400ba8740401018802ea1c81001d4000023c100a98710407402ea198101b00ba8640401403e6194100300d9861040000000f041a40261d94101200ba8540404002ea14810018c0261d5410019002dd95010018802dd940100180029d940100600ba8460401002ea110100000027c100ba842040500261d14101800b65430405802d9504101400a654504048025951410100096541040200261cd4100c00654350402801950cc100000007c10098725040000002f0401d949810000002bc100654230405802d0c90101400843200404801d0c9010100064324040380190c88100c0064320040280150c9010080054322040180150c801004004321604000000bf04010c8081006008210204010014840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1005f89c83fb72e01009c03b726201005e89b83b72de01009b03b729e01006bc3b6a5e01009a03b721e01006a43fae1e010069c5b43b6e1e01006945b8372e1e01006983faa1e01006903b6a1e01006883f2a1e01006803b2a1e01005f8372a1e01005f06e83eea1e01005e86e03aea1e01005e06d836ea1e01004f08c03b72da01008b83b729a01008b03b725a01004d88a83b72d601008a03b729601008983b725601008903b721601004ac3b6dd6010021770059468c2ea1d601007f43b719601004903b6d9601005f42ea19601006cc3f9d9601006c43add9601006bc4d02e9d9601003f47c43b72d201003e03b6dd201002173004c85c02ea1d201005b82ea19201005b02ea152010049c2e9d5201007903b724e010021740049c5942ea1ce010058c2ea18e01005842ea14e01003903b6dca01002171003f84f02ea1ca01004e82ea18a01002f43b6d4a01004d82ea14a01003c42e9d4a01005a82dd94a01004c02ea10a01003ac2e9d0a01004b02ea0ca010039c2e9cca01005801d94ca01005e03690ca01005d82e90ca01005d03210ca01005c82e10ca01005c02dd0ca01005b82d90ca01005b02190ca01005a81d90ca01005a02d50ca01005982950ca01005902150ca01005881d50ca01002c03b82ea1c601003b02ea146010029c2e9d0601002a83a02ea1c2010028c2e9d4201 0x40364a9654390403622f398654390401a333ac9875290401b4338c98742904033cf96542904033ad9654290403382e99865429040126feda919040124feda619040122fed9619040120feda3190400fefed93190400fcfed63190402bc324987631904016b32298753190400f6fed431904017a2fe9874319040134cb643190402b19864319040136cb5431904013e98543190402fad6543190402f8c6543190402f696543190400e4feda2190400e2fed92190400e0fed62190402a02e898762190400eccb8521904012cc98521904012b2e29875219040277986521904013a2be98742190400f4cb6421904027198642190400f6cb542190400fe98542190402baf6542190402b8d6542190402b6c6542190402b4a6542190402b296542190401f60a0fed32190401f4fec32190401f2fe932190401f0fd932190401eeed932190401ecec932190401eadc932190401e8fa932190401e6da93219040084e801e30fe27798732190401e1fe632190401bffd632190401bddc632190401bbf9632190401b9d9632190401b7a9632190401b522098632190401b3d9532190401b10ad98532190401af96532190405ffb6a4241002a08fe61d50241013fed930904047fb58c241008fe5950c241002808de61d48241007b261948241009feda1090401ffb644241005fed61090400ffb4c4241)) (cond (Nat.blt j 4) 0x61ca4c6c10108618a4c6c100ac214a4c6c100b8610a4c6c100d891921e58c68100bc9ca18c68100bc1ca14c68100bb9ca10c6810118950d8c6c1011815098c6c100cf21f15028100b990da1ca582c100fae1964c2c1010e19524c2c100b810c21ca4c2c100aa610a4c2c1009d21464c2c1009cd0aa1d6442c100a910a21d2442c1009ba152442c1010a9952442c1009aa14a442c100a9a0ca442c100c88ffa1e55028100c80ff21e58c28100bf8fea1e54828100bf0fe21e50828100be8fda1e4c828100be0fd21e58428100bd8fca1e4c4281010d0bd0fc21e484281009f9ca10c281010c15208428100fc15098c2c100fb9509842c100fb1518c828100fa9518c428101098fa151884281006dbfb65924100dd8efbe61d924100dd0ef3661d924100dc8eeb261d924100887721d5241007fcedbe61d5241007f4ed3661d5241007ececb261d524100ed869bfb59524100ed3b259524100ecb7259524100ec36a19524100ebb2a19524100eb0cf726195241005ebfb6a4e41004affb29ce41005dbfb658e41005d3fb690e41005cbfb650e41007d8deb261d0e41005bbfb590e4100cb726190e4100cb0dd261d90e41006eb26150e41006e4dc261d50e4100dd3f5950e4100dcb71950e4100dc068b2d950e4100dbbe9950e4100db329950e4100dabe5950e4100da365950e4100d9b25950e41 (cond (Nat.blt j 5) 0x4056564ba83a04057e654a93b0403bf576875963b0403f0574874963b0403ba854963b0403ec570874953b040574654d92b040572654ca2b040364b74c92b0403f8568987c32b040360b7ca82a0403bbb4ca82a04033cb7ca62a04033ab7c962a0403ee87c962a0403b3b4c862a0403b1b4c762a040332b7ca52a040330b7c952a04032eb7c852a0403a9b4c852a04032ab7c652a0403be87c652a0403a3b4c652a040324b7ca42a040366b5ca42a040320b7c942a0402feb7c842a040360b5c842a04033eb5c742a04033cb5c642a0402f6b7c542a0403aa87c542a040336b5c832a0402f0b7c632a04036bb4c632a04052f2ecb7c432a04052d32eb5c432a04036a4ee874962b040334854962b0404a24ea876942b0403314e8875942b04032f4e6875932b04047b865932b04033e4e2874932b0404e6654932b04036e4be879652a04036c4bc879642a04036a4ba879542a0403684b8879632a0403664b6879532a0404f13644b4879432a0402fb758642a0402f9758632a04032a748632a040328748532a0404e72f3758432a0404e5658432a0403f2932da1b0403f0532d61b0403ee932d31b04037e4a0987c31b04037c87c931a0403e8632a91b0403e6932a31b040328478872961b0402be852961b0402ef842961b0402bb472875931b0402ec470874931b040474654931b0402fc46c 0x69fb71a8101392ebb65a810138aebb25a810129adf2a5a8101292df2a1a81011fbb6bd96c1011f3b67d96c1012daebfb1681012d2ebf2568101b9d2d2ebb7168101b96a3b71681012c2ebb65681012baebb25681013859e261f596c1012fd9da61f196c1011badf2a5681011b2df2a1681011aadf299681011a2df259681012d61f25968101192df219681010fbb6be52c101ab6a3b7128101aaedfb7128101aa6dbb712810199a597692c1012ce9db652c1011cae97652c101983197652c1018fa997652c1010eae3695281010baddb292c1010b2dd7292c1010dae1b252c1010a2ddb252c1012869db252c101092dd7252c1011c61d7252c1018b10fad97252c1018aa997252c101182d72a528100feadf2a1281010f2d72a128100fdadf299281010e2d729928100fcadf259281010d2d7259281010cad721928100fb2df29528100faadf255281011aa1f25528100f9adf215281010cd7aa1d6592c1004d7253b4ec100faae1364ec1004c725358ec101082d5328ec10189ae9b24ec100f92e1b24ec100edadd724ec10108e1d724ec100efae1324ec100ec2dd324ec1010c21d324ec100faad9324ec100fbad5324ec1016d195324ec100faad5318ec100fa2d72a4e8100ffed32a4e8100e82df2a0e8100feed3298e8100f82d7218e8100fded31d8e8100fd6d3214e8100c969f194e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x53009631404056050b76507456227d6b0289fd2e4cc57aaa3b596815dc00fed6504ac47d7655086414f36730fc95480725798ec12b0532610b07725842415352f0942d61b057f8b00b0fc9428041a94e1cf582a53f10095422041d508201382f42e950a01a54c63b0695324ec14eb2a42725bb4ec12418d4b8bd650b4c6c15f5a8ed94a0402a406152f7343c9f1c1701744b84ae27200d6323072534cac167727e33edc96309077258c64136a426310a049e5b526dc9543904ba83f254a015e6952d31b06a3b65681009e9d858a59dc593659086411921654d452026526366e66a962d31b043f258a0137ddc96439049b14990c68102a1b252c1289d56f806b65a35743f43ea66f63546c0ba64280451210f90ba6528057dc98299324ec1dc9320904026d56f3ef66a3e55b21461c8237258f8adc026c527253dc1b81b03fa9d6015b056d3ed3e36685faa75c94b0403250d41ec9431907725086410543108048c3724c42416362af00dc8d982895997cceb0190052aebfdcaa04073b528baedc9a0404e8edaf98b04066e4e6edfa98a04066cecfa98a04066aebfa98a040676ebfa97a0406754beedfa87a040673ebfa87a0404baed9fd6b0404b8ed9fa6b0404b6edaf96b0404b4ed8f96b0404b2ed7f96b0407214eebaedc6a0406ffa9edc6a0406fdb8edc6a0406fba8edc6a0406f9527 (cond (Nat.blt j 8) 0x13a66f75e16a3072170c54d63b046a7c642a069f194a81652d31b04284037190c1471016f4cd0e819f4ee9a8c182346c517c57bc01950801642930b0594a4c6c100d964006a3659681a8ed64a05188cabb58c8241011c02dd50a0100dc9330428c2840295090177613d00a85230715364ec1008542005e2be6756f36e3666a84c93b04d84fad2b5682df659681016b0c8d6f83816b90ec037250c100feda5056f8036a18c17e76af6ab6fd1ea0b71ac0ad1784f66b966b0b65b3f9642190590a4c6c166f3a857b3280f44aa5a10ba5208069fb61281c84d93b0610b646c1a5c842a0402f80b52d68db6867bf6a76f51e20a00a50b0ec94309042c078ff25086410b12e22e057d0b26eb6e736233e07f63f6e307ca7c962a041e8fec280ebcbad4990c281002c0657e7a3437465628a7c965a041f4ba8400c9635041c81ad494b8cafdba9b98dacbac19c1d01cd5e02b4cf4ce58e9af81de9f254a81075014ac2b03fb262015793a633e2ea23022e22c5316217ad241981d1b9c87ccb8ca98f5aec1a842e83d3c327b5968147b5721bd7e9f250a81018954d63b041869f150a810670f94f3c54ed3b0405236a600a743405dd0018c4041541d0c4201075310804b876550c641dc95319069f25528100e8dafaa3b65a8107b5690654300fc965804700962170725b4cac1dc9621905390018c8441 0x1018f8ed5bdd3b5fe4187c7b26e65af165ca6d94b05ad803fb65417760b334182e72272e009842105083fa50864153d4117244656341432994a010fea6580568e9bb692817a14cce80636061d1ea9af969dabdcf02b41824229a75e94b05000fea7405be116af57f49df90337018ccea999459d8d42a9ead9a5700edca0051061c1db1ce1e992a49cd5fd56fa4e147d0a8ca7d94b072a3652c1408c403f29c8106085bd5fa9b89adc3fadd60100fea7605bfcfc97bd5f9aa14c02e98ca01ca8d93b0729364ec1ca6d93b05bcc3f290a010fca658050c87e9886dfb69a81a42d91b042dd90a0176eda4a0404f167bca8d96b072a3b5ac147b1b3ca8d65b072bb662816a84a92b7017f50e0dd18bc4c429d7fc1d18c5dd43fb296010feca68043fb29e0112612007207a5394a95aa1b64ac1a86d94b047a5cf9bd0a9c1b52cda9157644cf4fb066a86d93b069d724ec11daada816f0abe15364ec156a548632a042dd4ca015af7631602b4b7ed85a043fadd201017c10ad8884917c9e52f2ad06762417d0b2a85d93b054c0373f32c36e00d9623056d97014e95b1591ad56172a74c93b053ac66e4542961b048980760009321504eb0e90cc9aa5bd5ce45d958150a4c6c116d0a000dc95104033d4215f80fa5e852500dc923052819c69d724ac17304731b50b14003b64d415b14e63be3fc)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x50dc0572624007542604182206c0085211049c803a145016330fb24f8ffa4c4241c54e93b04066550cd9681ca95b018b800eca8704791ac85aaa3b64e8157850ff9126826c1ac00ea8530403aa154100ec85704c062e1fe1fd3b25886413e87fb00b742404ad76a10864117c3b00c21a147a3fa1761a31a237e6a71a5018a4feccfc5f44f0bbda98eb45e802ea178137a54ed3b07213b4ec13aa46c3b42be0843108045b57f4018c40c1caed65a059f80635007532604f94bbd8b4063300b73240402dd4d014ccc8f898ed13f85fe1403f31b067e0096437045f58e48e03a11062a8fda5934cac1a86ed3b057e803ef6aa1ac67a062d9df9fb13bcae4f07b0818622792311f91a70f91a82bb1a91751321aa3bb3b96761ab7e47e01741784374a97ba3634f517a3e50fc00fb9aa5ddca905a803650d4100d943305decad863f67e12dedd1896803a86ed4b05bb47d5ce16fc000a864405db84b36590c641019c039da91a8aa13b4ec1da84319057bc6800364c8c166b3b200d93130402dd490142a7ad019a9294f85dc0aadda9db99f05f99b03859f96a53e52d4382a17652c126a77372970a069072276765a84d92b04187c7320ca63656b4674210b751080403e77b20b75208054a10c68146d9643109058f54a0c4281a83d91b0406607600b76746b90c9b4785dc9c910dcf8d8baa1364ec1 0x45b8cc0ba8353c4b87210619f10f586c143d018f96f98c1fecf2e0060e40150c4c10649c8d9c918847a87fc7a46e11dccf46e405f077a1205bc064a1cd550618d3812d13b8f1bb5ea00d9615040364c44130ed9af4300d963504186e46747b0b20a667f00ed0ee12f08c5bfd9a8f1fa6e1202dd0820111beb654c4241a85ed3b0539400cad859849d094c4281621007e47bd1987c003ad00b754404da8ac88a07dc7b51913987b878807ec1a82ff6f20a601bcd2992c9789db16b818f80b85f65f20fd0b54bc7b92fe7eb3aafe96319045136a150e4113a0085422059bc07792a866413c00183e060f163b53006ed5285bc7660ec5a8063c9e7213b2742c98b03d418332c180188312b17d3fc08183d42a54f018e598d9ac18c9c44d4bdc85eb12201bad499bfd698ec092785ba76462a0f3060c42c018f066c20183b0622f6a8eda4a0455ed5236e82a90b4c6c15742303ea4b0fd631090449cfdd8fc4849b72b65528101485b9818eb0ab5b573f6250ee060b1684eac46670dd2f1060d89cc2a04dc18cfd4663d5e526b0fca8d954a04042d42107818c01db49f0a5224e8a82d91b05af006e14fc5b073a6200e90609c298e9aa3658a81fe96219048d80372584157d3b95790638c192b6bca82d31b0419267f900ea813046060b1097b64c82410dd949d13e82dd5020102a3a596810ea6a0) (cond (Nat.blt j 12) 0x401d0c5416b46b256c12d3a8062ccef0ec01c723b59681737150c6416a07af4aa00da843042bc037211c106807622f7753b4260c95d63b053b400639c18e5066b53812d10b9c90036589410797341fd00d9321053e93c8cc9bd82f321bb4ec15bd5b9463da862190618aa46c17a666d76a96da93a064ca842c1001a003fb2901063c45b418f51f8770063f03fb21e017776286ba07f0b80e4062e448cde0ca8d7a1da8521904036a14c100da85504389184037215c14700d7d003b6594107d52f66d4771a70003b215416216b30b10fc323062c818e9165063b5da155824b7149809890ec06b20bc063a059018ec767536da54219048f323a952810bc0bd017f41969066908bd1c47c82edd801a80065a098d2c17f1ab82b03dc2e0037259c1218fc18725b686c100eda9504036a448173500a9611058e40372984136a2f6642a10b05adc89c05704f04601f23b5928100eda670590b686c1daea61a05cb4029840c1017b9a801f8187f4e842a4ea43a56a064e9799cbc6c8ed95a0723b65281952d61b047e509558d0d7257592c13764a06ff570017a59ec1e4187a4e342500dc855053910d15916e09d94f17c1bf723a9968116bc84d63b07fa9842414390608150a986c16a02fe2ac01ca018a017f00feda705ce5cec8ec6c43d403f7280100feca0042b97804905065a59818f18c971e77fd 0x1067ccf14193c0fe5bd23534e06080cdea3e5968158cb9ed43b5d0a01631a90b0580018f05a7009310305f85ba8c6a20f3062fd1f84b98c019757f16b606181cd14901935067e52b91d1eb47d475b0c86d93b052d41d618b646c100da913043b61960138bfbea588641018a9c91cb8192f4b22dac0183a67cf96310906a58c424148cb8b30f0018e60ed9658055f1b80021c84410658def8037258c13780e7062cd1c9ba003259481060bc48419687e4c8d965a042d0c42015ff4656bf77e4630e01e600dc761042f1c90192547e29dcdddcc9836a596010ea9658043b5d5201116dd6e43b5d0201060f47f1f9cbf9ab9d3698e8156103faa442417aa53f0ef75da63a05f8cbe806fb063f13dd3954ad7cf18f686c11b7863a91b05f81a9de931b6a4e817000a374192d1a9064c5eb01938799e41823665066bc19b10648946f7315a54f5aa4b0feb7280443660b51f6062842b95e9181d9f658c42410065323042bc06f3661066b49b85088e90f42c42c02ac02b82380093105048ac0258c081018f419a76af0a1062e0187a2690ae4f7b7ed95a048e08dcef00094cd9fd8ed9bdfe41e530648c5fc192e5019277a229bb43ac19a5483dc4d9ad5ab41fccf4efc18b626806f2672364f53bb237018e81e12064885f99b9fe0192d4c19267a1242c5bb1ea419a40669818e14b800742110500f5)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10018ee067981a3979ff1bedc844b439c19b723306788183e723062b5bbc19ac4402e1c84100ba7260419740aa065c819705f176f00dca2304a067ec5e09f88fd9e98e1ec15f13c1dd019a1065fc18a65220b76208053dc1e8dfc1f46c8da96a05d76a4e814fd7bd862a10b04da0182506b862da1b0400ee00eda9305fd1cb41ea18aa42c15a64f806400196a5e7062fc19ab6ef373181a2d7f06f16f5227066d818326e9061fdbdc18a16e300db7610402dd89413a524a375065bbb2a4c6417207280720b44b83e02722337a4077065d419735b44f45a2060003f42dc19a739bacdbc037298c16f0222066a818256be20e88300dca91045b5aa46e12d4ef407b56bc18690b6e86ea6ee0fa0b40669088019a80608c19af060adbc01979068dd5a802dd08417ad47d4750fec6580418a222fb7da96a06dfb65a8141e994c95e830019e61058dcfd9940061d31bb64e81553a4eec58598d885cf42a5fd002dd8901ca9d91b04ddc07ab0f00aa065e87d8197e7f90669418216e6061c1ac81b9d6c3f6596013b37436dd520112113c061a818ed63e4ac2819371784ba16cb7d962a0402dd098153c77a141827115c18e0198e0093205058e5384024c40410a07eb38d70f40cb007ac7b00db01323812d00ce5ba6df698e8157c01a9c19737ee48ea43e018e44a34c1861239065e9fd9441aec1865 (cond (Nat.blt j 15) 0x16ed12e06ae019ee067c818a67eb201ab6065e04d9652190440650b86328045017b95065f5bc0c841879067bc18a3064ec7474b8ed96a04e94e992e4ea018743a9376635561066e00063b8fd9f801939017adef5bd49f76a190e41da86319042e194a0143237422dd94310905498c428101794c065d1b8ce9db9c18704af060e8196e065c859c48419f106799bf5ae4b908991bc192e2612ddc457b722a005420004326d27647a065a76a10824122e06a8089c1936001a2606391ed8192f37326643e00186a5e12019706e3061b1be4b811ac196e222064a8776d067888f51bc3fad96014aa6b422e6be3a206a9c19bd065a419a31620fc067b019b5066cd7a96b92b88adfb81a39476ca8e93b04193a268064c88fc18f067356b7b90618802990881263b6eda4a0403699141064fc981bf098805fd6271fe06abc0061c44f03d819e6069a1cc9bf898818bc067c419ea061b43dc186506d72c77e060ad0061dcaec037219c17213483fb4231e20f81723819ae00db857043e43d83066bdf805c8192709d91880aa019a353c00ac48895bd8b419a2001a640609d4f94e0a99d8b21764ec1b54d93b056f002d50881066b1eec0062b802e1d4410eb7548042dd506012a50b8532805b5f47b673a066949a53f85d40063c01a206c5f4a8c467f63d7b5065d839019a45254fdc8ed96a045d0182f 0x163962f0a0067a1cec18e4dc94319053889f402dd4881065f8f0727e706c80bb9fa42d4c4201068dcac8192f7ec066dc02619441064dd6063c93fc99121222a376dfe943190477b8128b7da94a06a590c641061ec03aa5041066e02dd8ca01b76ea4b0401b016a068e8f00dca83041a64063801d019b64e312b843a91b054f819abc86d94b0402e19101018a4a063981c019b2f94310906a50c4241473b5da94a04197f061e50c6a42c1018905063841ac19b34ee06bac1a21069b0eb076f823d3250f686c116f33086da94a0418a3943a10b040620067066bd3a88bdc8019a90678c6884f01a2c0688418b541bf04f5c2ac4b6255283b7658c824100d9645048cc52377b20668f21bb52c1b86ed4b0520c863280405fa06106b8419f7066a5391617c13606898a6f61370668dbe8a992c031039ce89fb01aaf067ad7c0f2296fc06294ed4e983f0e9514600b86428048e06067919ac006afc19f51f9067b419eb6225e65aa26323462a1fd3b3061fc05f77819a66f906289bfc5e44cdbdd32a30688c76f31344e122606b80196e06681fa41aac067a0c72118197c4b700ec865041ac722f3cec43e03668067855a95e8dff197b4ec1061f006c19a36f6061fc19f5062a53aae1bb4ec13af061e98ecdf019be567005d04b9906685bc8e27e1dbf1f901aa70678dbd0187d6fa067f80372a1c1)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1064e01b62069e01a3e3a162d1dffc48d4b5697ea5086411b443e063edab6ed84a0419fc7b90c1873864d93b04bf93007e46cc1aa307806b06ab8192a0be068995841b3e069d01a205376790f23001f81b206a881dc1a81aad064a42f419ff52c064cc1b3d069cc91e27fa842a91b0420619d9fd98c1a680629d89cdec0065bd9d02ec1a23776063fc1d419311c781eb0dcd3f818e77a4550bc180197666a1f61b006a801a01aab0649d4f8a8c19fd069d41a692b3790801a3f066ec3fad4a01864a93b05ae9ba14cad76192817fd1356e313b132467465b5ed84a0613698e81019b82d4f42966406f064ac19fd53827d770063e41b35069ac19f71f01aa069e81a6f0f616252000a963506a590864113700a943305e84037290c1c96da4b053ac4e4b943d06068f8aa0fd41a347a9fa9643905ac1ae8bb90b109002a4c4c153db7ed86a05fc01ba19368ec1007986801a70065601a7b063dc19210ab06cac1a610689c183666e632068dc187c67e17e5fa4287ee063971bb61281c84da3b0610b686c15f30198029c19e91e217c069b018544f6063f419ef762063ac1a2306985fd89067853a8af12c04060c99a98b81a3355891f9310f686c1c4da93a0418bf178018f429019ec73f063a064e77818fa5270679870669054e10678be590c6412d0c04c2d76992817bf643a91b040064d018e2 0x10a50a6068b5ae9af03b2196012f4ec8f94b043a429c06ad0f4068f1ebc19380ae065a9006a8841f97e53ac53706698bc81dc19f4081b70068d08067e81f90e4183d0a50e801ab0f0f3068edeb819370ad065a431f87e43ab536076067cc18307bc22e1e806ae02801aa10e1576068d5b081cc1c41c928006ab383c81a3a7ad064d82b01968087ddf8cea94d4ba81a7622d1e706adc1fc1ae2064f9bcc1837068d15ac5bdbf41d419f26c1aac6418fe5752ba46672117516c4a147f75c01aa8d22c1e606ad82ac1f81ae1064f419670f1068e55d0ae5eb01935068cc4c94f0181f801854b0ba41a756f2181836081a2f56a16e1256fc07917546501aa4c0f0068e08ac7941ab50aa06599f7bf06052b2e8069d1bc45060d5f84bb81aaa325066886069f81b7006a9818a306db837e90618d232f464064fa93109051b006a7068baddb652c1067cc1dd0c818360a00e101a94298196200a94350470eb068cc8987801ab069ee9b5262e3069bdbb1e060b802a4c54106a901b512e82ff393dc1a7807706ae8781e8c1a2c00ed984044bc3ded7b65281067b95841920652910b0459c02a440c16c192042b07d001fc193b0e5069859b03062c1ab07a818ff00da932046dc0069f438c1a2b77e0649ca941af10bd06d94186e069bc02d4c9012f76676696a51fd1b706a9c1f01bc1ab2064b81a24531) (cond (Nat.blt j 19) 0x57bc19a806ed81af06e14af2fe244edbfc1ba5612c01a78567b6ec94a0403fb25412ea2419b45a9181882c8fe4192300ed93107b2bf66c100eda350568819a1da94219040068c41888063801ae16b2069d5fa019792f70087521044cdbdc1b7d412a01bae06ba12cffb210e410f506567e066a42bc1e018700019287c56f5069c9f9419766b90648579c1b64069981bac06b99add2955cc197a2f55e5065f9f85f8c1a6e3e7ecaf98b041a39b6eca4a07721086413685c18f84806db9c1b77292881a6e7e1065c81b7c06af01ab8473068d1af55b5fbff7250e41111f9289cc01a2b0c19a94a47f2065ec3fee3b25a8101b91806ae41a6b7be065bc1b741d1fd1c01a3156a47c4a0730068b5cb01aaf6ba7ecfec9439053a51d158c1b7806ad01bac068e81a70dca65390772a15241633066898a90c681feca4390406be06995ee0196906db81a6d069841a6306e8418740a7068fd5b15a95a15901971066dc1a2b067902bc186e2c2b0306accc8c18b20f9067803e002a1914136f38197a01af10061c81a3d0698ded819670a5562067894b01b6c069ad5a0196f7b406df41ab7069f418ae6e66a806abcc0084313059fedfb21281fec83190710f646c1ecfd98a059cff650864176ab7ed94a04193801ad08fa94319042b51f51e43b83d2dbb212812f7dc8431905aec011ac07f018347e8 0x418ba3f16263819644be46b5240640654ea526ca863190419fc54b863a0428800b92c1961062a52edcfd3a19b4197b73306ce819c037259414ef0669dcf1d8371908641fdc963907fb258e412f457b4fd4b87ad06aa8032a1541a85c64b0772950e4100b8542053eee3b25681067c4006ce01b3407089cb58fc1971018f0206ccc18b672c067941970001b67064c5cc72a590e410c1a270678d3e0183a0ba9658041ae6062ac0069802a819fd736061d8192c0076426041b26064b5cb59bffb2a0e4106cf019f150032d9041fec6439058d018ea065a12f5c801b27472a190e4100ca8650402e19081293addec1a78a8c965a04ff83b194a011819e2feb64390403ae99410eb6528056e12e819772990e414e7001f1ca01914981981870a85c94b041ab4001e9fa0cb3fb24c641fdc93190772a10e417d38419b8001a6706891db0187a4be4bd0188c18b906df81a7000b864004183e137066ac1a2206288187806bf52eddb92f00064f01be006a981aa206be9fe5fddfd418f5066a99329063c5ca5bb5bacca01af2064d52e41b746b35f95fb5a75a5067fc19b206de019ae068941a7a06cd0b1604edebfd98a041a4192e57442437eebfda7a05abdaa7f6908641fa8421906db6a12815b04bcdcaf98b06dfb69281ebfdc7a041a78c74d93b040068e019320693cbfc1a7c7ef06681b8c192b))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x460ad00c93150402a4c44100eca9504032a448100481fd01b7772a728952a31b054aa4c6815eafeca9390400fc068fc1bb6240372a541068c81bb10648418e1062a5eedbcd7955901a6406df01b36066cc196900eda81041976063a2d53b0ec14e20ed8528041a07b403ae1541b54dc3b041a37fdc3109054fc00f47a00a206380198197c071ad05386a406cbc18a0061f99a98a82dcebd0dca426101aeb50efd0d0706dac1a2f0eca728054c54bc1be367342872a631a04edca814e400f10640eb64280418bc422071842cc196e76a7a006dbd9c9cc81bbe00eb864054ad4b41a68b7eca6a04288fd81f7aff71a81066a719364ec101ddc3add065cc1c621d4bd9ec1b2662142e623068a9984196d06ba019714ff47906aa18dd083b23e5ac1dc8f96b04037219410688d4c924284323f006afc1af5b7ec64a042e9df5d87b3f65a81478066880073062c570659dd06d8819a773f06af0706c818ec3009642304196a4f852a06a84fe549c19ff0038ddbc1afe6394fa06bf019a573d062bcfd44060c54a81ac4e2dfb25a815f80eb75280400e076c4f706689ce81b613b352806b7b8701ab51740660ac0a70aa52a0a806884006685ce41b6006d0638c18af0649c1a6d11b7018b91d6c430086422045c81ab90655267b243a06cd5bb93ec18b2564002f418e1069ac18ad00b75420445ae (cond (Nat.blt j 22) 0x15bb52c06ac81a250b5420804362023000ba656055c95d15cd6dc1a3e57d22d0b500d066993bc016d20c070fc19ef3ed130159093bd0e01a2106f90adc016c2d8e18f01c1cd001c5185aca067b4fad984032a18c14ec43506adc1cae067f81be100feca5055f4acc00c1b2900306bd40141936004065a400c1c7e00406dc80101b77003071bc0081c70004fc1ab60ed064ac1901bfb069d82c4a7b97b73f406885bb4967d1725b114032e18410ec86480419e346f06eb7ec86a041b91916c0019ecc1801bf7069c82b456790f97b5067f4032a4d810678801d509016af06ff01a780e7864ca3b048fdf985e401370819b506ed9ec5fb5c06fcc1a6e0a906fe81a7667906a903cc5067cc5bd3a5dd401366c1aa30e406edce06499ab0767410357d1a71a9ecaf96b059ec07e013406ed4c641aa1159c930fe66a3ff06eac18280e21f5605bda819d81bf0069ac29bfb2a464116b0ef6a93ee06fd81a72426fd931090418342a24e4060c03b210a012a706801ef04c01bb121a981920541bf3069bc1a7d1721390fe63e0703fb1a606e9c18241761d6996885aad7b21281115d81831da93109045e41a6beda31090407b8441bef069ac2e819721a7da94319059dc8c807b613312412f571001abf129381be5069801ec19b17af069d8032d504106d8c1b5ae1a9bfb150e41536feca3190403b29541 0x41a64069981b774ef13706bcc4fec961907b27d96c15215a3006d41bc1d01b03b819a967f06bb0d062ec1881ce9068fc1b741345e2063e41a634ec06984032a14c1dc8f65b057f41af4060ec1aa277f06ffaa1718ec11ee3b5968106ad9cb5defb23d96c106bac03b724411202d5d4db56b01ae0b8ec94a041838061e8186a06ee41fb21354ec1001b81a402e151812aa06ed969ea1318ec15a706e9418760018c19c1901a0180388197d67306b816072f41a2b429070a8182f52b5b867b40612dfb256810f90eb74280503e7067c5dd55c158d7bc01a6065060b03c9245dd0197856906d94f4bdb8ed95a043c81ae0600066781b211a40636c2f4197866e06aec182a5b30eb5428041cfa06b9003ae1501071f4032e1441067ec3b8ea80214c80106dfc4fec960904a062a72a358ec14f206f9c1ab956201c66300ec954055fc3b150a010ea157940519442cc196e66406ac418205a9061b8187206fc41b6f7a67be0e7ca8543904e882e150a01fdc5439053ac263d0e857a06ae039978401760e2ec9fd6b05ff41a620123d33819f63f406fd41caa2b72190e410ac0659d8f41aaa5aa081cb72274f5665065d41971065bc9e82ac31c1ae04a806bc81aae5bd06ad08cc60619d3bc1bea7a30102d44913080ab065998f01aa95a9072a14856994806cc2a89e76a550e41141abe4a606bc01aac)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10ad1f40ae0af441c79074fdf8019fc06cac187206ad96c16bc1b2f470065c883757a606df81c77069b1fe8dcc5062981ae506b9d9e04acdc4db54a4dd803b2a0010ec8538043b2152017ed06ce01aec064ac1965534376001c7b0aa1f0341c73074dc196e10c7a8071d419f806c9c186e06ac94f6a1b24ec1dc8631904cf81b3b065a82f46a801ed0a9281c72074e1ee4183fda962190658a8c6c133f06b801b28068858f4187d1e9c86da3b0400a80a60a41e90a3181c6c4650659c1a617ef074c01c6e0619c1c72067ac1ae6067cd4b3b1fe5ac10b40ec754805e8c375ca93a046882d01aa23aa7ea062a8cd81878007942842071a8186306aa41aab6372ec1e30079028c2842881fc1a66071073e0d072801b3106bec1f0272c6b606fc51c0ff9599ec01c3b074fc18ea32e2723723734210078c2941f8288c071fc1afa06cc01c0186710ee8d00c9615056fc384388ef050818680735646ae6b2072073d01aff3be06bbc007c0698c1a73064e5ac4fed088007b07f1e0241c7c06bdc1b2d069891801c61062a818a8070dd2ad1b1fb0fa480bf6ac117bc1866069c81a6c6b0ecaf65b07fb29864172c3eb001e01f01a3f46943d070f9cb43b254a0106ca954219042f41af87ff067c715368ec1001e06e41a3b062841c3046506452d7fd069954904729006e01941cec068e81bb5401a62 0x1073a01af3001903ec4901897121417f418e875b542a042fc02e550c1ca95409041ce000eb95404706efc1b756aac954319041a23063f5c9c1a2b1b300ba956058941a3006fec395b918fd0a2e3aa5681a54dc3b041b7b166ebfdc9a0400f7648e10062f999c6841afa141930070b438038420638068c691a886a41b790120f6073800258c8c106c940258c5816396386f56fb07d003d88d03c8f0f317d062e998c3946f19f1be91cd8dc18bc63806c8c00f2583d48ccb28d503b41a33068c4196106eb818354e8072d070e4141af55b6fec930907f724c2410096321041b336e267a66d06dc56b0bc19e0b90bb98f85d80483b90291183068bc1baa068b418f16340e26326bf00ba6540400ec401a2d06ea01ae1062b41cb206bbc1d787b900206dd40201cbf0080e906890028e00dca850402039438468c0202fc0329d541006224067880141bb700ca7650400c1ce00030738c0081ce400306cf40081ba0002e02e42ec7f02d99072941ca10759c1a24061e9fa01b3306af96e1e9854b16f26ee071f419fe06be41a26068a18062c04cc4d1f91bb03a01b69a85c93b054c01bf0665dc85219054fedfb21681002cc2dc2d42c42c95071f41a2006cbc187606ae81c7b074fc1ca1474065d8c51f81ec02141af506891053b06d954e14b41b33002c47dc032a18417fa0eca65804ee438c00b3) (cond (Nat.blt j 26) 0x400cc4479000c1bf8003175101f4010180507b0060a94a000869ad8020573a0080640b85408040181c6e00616d06a8801c9676009641c40206221008169069e001ddcc0181968005069b40145941aa60051645c1a4015bc00101bba00306ff40081c220028c408a801e01e860a113a0ddd018a207206d881c57f08a1ba08a5ba81be126833433e6ae1e6001d82884f9af018b1725069cc0402141e513c4f5ab419da8c773e7645f2129002073f800c4f8a700084f44b0013307c201d4c341b9863506ec54bcfd41dbb073dd9b418ec073ff295086415e46720ba5408041aac73c00611a008135076ca95439040184d9500612e4ef0051340eb54080400c1cc1978002066c40129127070067b024af5f0071ec188c060e98a41ba567b661065d018e0073cc012c07006e06807106f1266d8a06070c18a403258dc1854c93b05fddfc59c019af070a81db6072d81c41cf00e00c18f1062c59ba55318ec172a7305be0f5001b01841db4073b8f901af506bdc47bb5b46620c1a7d0e56b306ea8006a12106906b0605988c19e61c606dfcf8c6c58ec1b2a062e818bc066c81ced0709c1af4065b81af6675066b018f0060d0183206cdc2dc2f437ba5b3661fdc9619041a7b0e36b106ea002660681257819c2c4037254c1dc9f65b058a9ab99841ba5064c02d01c3f06da42edf801c6f0b7001a6b72d 0x10020c18da0a1)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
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
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,true)],[(2219,true)],[(1110,false)],[(564,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x44f429c84201004ec2d884201004e421884201004dc1d884201004d42d484201004cc21484201004c41d484201004bc21084201004b41d084201004ac19084201004a4150842010049c2cc842010049428c842010048c1cc842010048418c84201003fc14c842010048003fb700100500fecb4040103f003b72d010000001fc10f900edcb20400f700edca60400f500edca40400f300edca20400f100edc960400ef00edc920401803aa610100400ea980040000003f04032a600100d00ca97004070032a1d0101a00ca87204060032a1c010164c02ea1d010144402ea1c81001d9200a98710403402ea198100b00ba8640400c0326184100000003c106d00987650401002ea158100000027c100ba854040000008f0402a1d5810018c0261d54101a00b76540407c0261d141001b802995141001b002595141001a8025950c1001a002595041001980219514100190021950c100188021950410018001d9504100d00987350401001d94d810000000bc100765340405c01950dc10150065435040000001f040261c9410100065423040540250c8c10130074321040440190c94100f0064321040340150c8c100b005432104000000af04019504c1006004321504010010c84c10000002fc10043205040200108408100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1007fed41090401bf986410904023b965410904017426c0fedcb804026a0edc9880401a10eda98804016e2660edcb780402640edca780402620edc9780401a70eda9780401a50eca97804023c0edc87804017f0feb87804017d13d0edb87804017b13e0dcb8780401ac0fea8780401aa0eda8780401a80eca8780401a61a30fba8780401a41a10eba87804013222a0edcb680402280edca680402260edc9680402240edc86804012a2220edcb580402200edca580401fe0edc7580401210edb758040085d0017116e0ba87580401f70edc6580400fa0edb6580401680ba86580401a60ed76580401a40ec76580401a21300ba76580401eb0edc9480400859c016013d0ba874804013b0ba86480401390ba85480400ea1e20edcb380400e50edb738040085b801351320ba87380401300ba863804012e0ba85380400fa0ba753804016a0b765380401b30edc4380401260ba84380400f20ba74380401ad0edc7280400b00edb7280400859001200fd0ba87280400fb0ba86280401a40edc5280400f70ba85280400e30ba75280401330d765280401310b765280400ef0ba83280400bb0ba732804012b07653280400ec0e90ba87180400ea0e70ba87080400b30ba75080401230b765080400af0ba73080400ff07653080400ab0ba72080400fb07651080401610b8210804013f0b72108040 0x40378dc64329040376f964329040374d964329040372a9643290403702eb986432904036e1a1985432904036c365d65432904036a363a6543290403683619654329040127feda919040125feda619040123fed9619040121feda4190400fffed94190400fdfed641904016e3229875419040331dc6541904032fca6541904032df96541904032bd965419040329a9654190403272a998654190400edfed931904013d985431904032196543190400e7feda2190400e5fed92190400e3fed621904027c2e898762190401322e6987521904027798652190400bbfed421904013d2e09874219040271986421904012798542190402eb96542190401602b8987321904026998632190400ff98532190402eafe432190402e8fd432190402e6dc432190402e4fa432190402e2da432190402e0f9432190402bed9432190402bcc9432190402baa9432190402b80fc98432190402b6f6432190402b4d6432190402b2c6432190402b0a6432190402ae96432190402ac2a5654321904006bfeda909040069feda409040067fed940904027dd9654090400b5985430904027996543090401f998652090400af98542090400ea2629873209040278ed43209040276dc432090402740b89843209040272f643209040270d64320904026e267654320904037fb68424100bfed910904027fb584241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x614e442c100ba610e442c100bca0ca442c1012850ca442c100ce919e1e55028100ce11961e54c28100cd918e1e50c28100cd11861e58428100cc90fe1e504281011f8cc10f61e48428100a9dd6104281011e996084281011e14e084281011d90e0842810119150d882c10118950d842c101181509842c1011950c9842c1011b10f151884281011a94d884281011a10d884281011990d4842810119109484281007ebfb6a5241002f7fb29d241007dbfb699241007d3fb659241010f32ea59241007c3fb655241010987bbfb59524101093729952410108bfa59524101083f659524100ffbb259524100ff37259524100febea59524100fe36a59524100fdb7219524100fd07cb2e19524100fcbaa19524100fc36a19524100fbb2a19524100fb0dbbe619524100fa8db36619524100fa0dab26195241006bbfb658a41007fcecf261d4a41006abfb690a41006a3fb650a41007e4eb661d50a4100ef329950a4100eebe5950a4100ee365950a4100edaa5950a4100ed0cda61950a41005ebfb68ca410089cdffe61cca4100894df7661cca410088cdef261cca4100794de661d4ca4100caa6194ca4100eb45bbfb50ca4100eaff650ca4100ea7b650ca4100e9fb250ca4100e977250ca4100e8fea50ca4100e876a10ca4100dfc78f6610ca4100df47872610ca410021f900de86fcd8a61d0ca41 0x13e2b5c862a040420b3c862a0403feb3c762a040378b7ca52a040376b7c952a040374b7c852a0403f6b3c852a0405a943c852a04036eb7c652a0403f0b3c652a04036ab7c942a040368b7c842a0403aab5c842a0403e8b3c842a0403e6b3c742a0403e4b3c642a04033eb7ca32a04033cb7c832a04037eb5c832a040338b7c532a0404f073ba82a040566654a92b04056b643a92b04037d531875962b0403ac52f874962b0403b552d873962b040376853962b0405613a5843962b04053f543962b0403ad525873952b04036f523875942b0403a9521873942b04036a853942b0404b14fd876932b0403b84fb879652a0403b64f9879642a0403b44f7879632a0403b24f5879532a04037b738652a04033d758642a040377738642a0404a1768542a040337758542a040371738542a0404f8654d91b0404fd432d91b0404fb432d61b0404f9432c91b0404f0654a91b0404f5432a91b0404f3432a61b0403764b9872961b040322852961b04033c832961b0404eb432961b04036e4b1872941b040462862941b0402f8852941b040332832941b0403664a9872931b0403784a7879641a040362728641a040360728541a04033e728631a04033c728531a0404ae543621b0404b3432a90b040321479873940b040334477872940b0402e1475875910b040426865910b0402f9471873910b0402ba) (cond (Nat.blt j 6) 0x406e4c65da4b0406e2965da4b0406e0865da4b0406bec65d94b0406bca65d94b0406ba965d94b0406b8a65d84b0404a4b75ca4b0406b44beb65ca4b0404b0b86c94b04047eb76c94b0404f5a76c94b0404aab85c94b040478b75c94b0406a84b2b65c94b0406a6a65c94b0406a4865c94b0404ee671987c64b04046eb75c64b0404b0b5ca94a04046ab7ca84a040468b7c964a040325a7c964a040464b7c864a040674965a94b040672865a94b0404ab63f875964b0404e563d987d43b04043ab75c93b040474b65c93b0404bf637987c43b040464b86c43b040432b75c43b04046cb65c43b04042eb7ca83a040470b5ca83a04042ab7c963a040428b7c953a040426b7c653a040424b7ca43a040466b5ca43a040420b7c943a0403feb7c843a040438b6c843a04043eb5c843a0403f8b7c643a0405ab5f7876943b0404615f5875943b0405a6865943b0404795f1879653a0404775ef879643a0404755ed879543a040437758643a040621943da2b0405ffc43d92b0405fd843d92b0405fb943d62b0405f9943d42b0403beb75ca2b0403bcb73ca2b040433a76c92b0403b8b75c92b040423875c92b0403b4b74c92b040271a74c92b0403b0b73c92b040437873c92b0403acb7ca92a04042eb3ca92a0403ecb5ca82a04042ab3ca82a040428b3ca62a0403a2b7c962a0403a0b7c862a040 0x10ea3b65a810a262a19188000d9645050c36594ca4100d942305bb42e994e014f20710ef0003259141dc9621904788cd0ea81d50c201018810b1b9d3bd2e59b5cf4b5a97a007541080401d50901007642607aa1042416bb6b5652841b04bec2e994a01dc94109044cc07356250ba6438051b8046042a16e6386e34f70e8016f3aff72a81015ebb6bfa6c1016e3aebf66c101f856daebb72681015d3b6be62c101bd95cbb7ea628101bd3b3ea628101bcb73ea628101cbd5b3b7ea1e8101cb7b3ea1e81016a3aebf5ac10159bb6be5ac101693aebe5ac10158bb63e5ac101583b5fe5ac1015f2ebfb1a81015eaebfa5a8101e955eaebb71a8101e8ee3b71a8101e86a3b71a8101dfedfb71a8101df56c69fb71a81015c2ebb65a81016b69fb65a81015b2ebb25a81016a69fb61a810169f29f65ac1014eae36a5a81014eae32a5a81014a2df2a5a810149adf2a1a8101da723b7168101d9ee3b71681014bae3659681015adbfe61f196c1013f2df2a5681013eadf2a1681013e2df2996810149ae3259681013d2df259681013cadf219681013abb6be52c1013a3b63e52c10139bb5be52c101393b6bd92c10138bb67d92c101be3197b52c101bda597b52c101bd3197a52c101bca997a52c101c8f27b7128101c86a3b7128101bfcde69fb71281014d663b6528100dd69fb6528101b9a997712c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1631717d4195d9c18726dc8c1e803b659814650613099d0a4a62624e84dcdc806018b5aed9942c58bc1edb75a060a970610ed943804fc5b9d37727200610625e007773e764267289956e2a3b59281c95d64b055a0194331094662214df4dbdbf2a3b50e81015f254f58ac16ba060002a98a3725842415fd376374c94d61b05bb9cc0fb5d257f8a010f88e829d894bdc96419052d54c9906c1c96d43b041d4c8201332330c95d43b04c990428107e5f73783746e77295a9f254a81952d41b0403212f506e0723fb233c96ed4b0772590a4153e736012f41ed7e52c81803060f1cf41d0c42012f106c015f55ddac018404ba7889dd4af01aa03fa9d6014a122516373c574006c81d57cc4652a889032f87b7250864146d730017bd9f46c29f2596815929c02610c416a81fe2201367be6c1c57bdccdb8401d8c9810075326055969f258e816fc722213d299710ec16bf53d67ca8ed95a07654c8641a7c953a07257b52c1095146201996fccf0c6f12c06aa67533d5360651470178d10675e51d3a424c2d18f018d49c0d96321904607632080418029448d1ce59750ec16b5325410a05f5b833515ba84016f4b0615bf5cd4ebd96521905771d0a13330ff6e85b6a7c962a0658b506c1016e51fc716ca75c94b0401d50d8111bf5aad4fe9f250e81671538a8ed94a0405b400fed950401d4c8812b9 0x45daa1b252c12251e5a7c653a06594c86410aa46767ec64d91b050a94a1906817b2770074a8ed65a0594b646c101a8d1b8183157b5bf6bb1276a500feda504029d4dc100ba7320402e9cd0177f7730eda7380530eda53805ca50d10b198ce90ef05b19cd8dc2e8c8201c94d92b048a2a17252c1a52d91b047d29d7652c1060d5d882e948201a3c652a042dd50e01852d91b07e5948241635b7d865a069fb6168113001bbd4d9aa03d180feca68043fb29e010623d9c01f01ec186b382bc1c0c7b437520029d8dc176d0fea738043fa98e010074302044f46ec1c48ac1f470bd7aafe94219041eb659086411af3a10bd1ef7fc00db83ad9a42710b02c81b81e01e9e9c4003a99a14841c07e42bc1e5ce994a8108385df42a96a42d5af804e94e56bd0b4017dd6cc1bd6d4014c84c1449f5cd9bcc1f42b42c860a25ec07927b0600039598c1b8183e2403fb24410628d8c98981b09edcd01d41d82addc9de003b250c100fe945056d0507ac95f64b0772550641c95e43b058a4db89d01f81e190bc6350ab3b20a27670a101899bd46958902f98f019d8801c1dc8187d06672e0a5061d018780fec988041d0b3d8a49c9706c07021cbc9b81c496b20753108042a2a1b10ec1004310107658c424107a0773bc0b500d431505d803de9f194a8117462d016981b1b941ac0266d96531905aa428000b3) (cond (Nat.blt j 10) 0x56d50b5084df4e9d5fd5e5ec967e1a84d92b06a3659281060f82f1256d1efa86e94b050f3719086413046f8503670461a85e94b05ed08b93c8a0041497b34f10190a442c112df659681a8d965a0457af4b5019a594e442c10754208042dd4c2012b10036594e0100865320598dea10d2a17652c101db07d194e10ac17a9016dd6c0ab82dd0c2014e34aba82d91b05b9406ee4b97261726f006d060f0c00edca00457a86755ae3ec060dc1833295818a72a365ac170cbc18a276536357d0feb73805e88582dfb69a8126b0372a10a41ca8ed4b072a3652c1060815e58b0ac72a350ec1139caed98a05ed8fad798182a461012b9bec59c2adb943fb28e010740750735fe48cbdfd072a329ef9eb9ddc3c51d5890f9cccd5c4bd48bdae1fd81a1bc8182c66242500b5324059a58c59ccbb9ed4bf803721041c84d91b069fb50e81547dd2ade906d5ae218b506c10129c581af97e0c3297ee00dc963044cd6e53a0ee8ed8bd1dd818217af6652264301fa12600dc9410404a46f113d6bb5f524d7f13267eb32e7f527a0ec062a989d3a8037254c15890f37fe66a1c1e8037250c100ed947059c16e15a519d94a506c142e532941b05ee1de9ea82885ff19750ec1011f44d9ad17b8037248c1a73c92b05fd98e1dac7ee9f190e8100dc641069d724ac17e50ba2380f60f807643080449bb650c24162b 0x106594ec4d85c904905b85bcaaca946c4217457306a17a167377014f9399dbc18a1952d61b0509c07750f47af7ad070096899cceb93a13a9bfc18670692b401dd1f99eb03cdeb81bdbf0182f1f87760ba0717260c026194410782a67ec06099b9de3a63b06f554077253d6ae7aa0f17ac06d6fa060b4af4ecdc98eb568c18d6ea8321904c76700d951404025440c1061d440629c01d4c9014733a13ab5e752d41f9c9bd960c8281061ac076c061883ade99e91ab8406052b16e005320204d802dd482010003b651415ff66a37d5310b44bf7e1762061c88cf197506c14200045c183c061066892a590b646c1208c02cc6061f426670b14bc3fe061bc0060e929c722f0b2a8d643a05715b8ce809f8e270a85d43b042f82fd94f646c13fa4ea061ac04654775b9a86d94b0407b723f060f0182e52d6a2070061c8ef4052873d060802f1ddddd586e57f800da843059e06a8182e3370098321040214c8010b53208041e7fa4c8641a85d92b053d0186b26472d6790b75328060cb646c106084da29d7a4ec16b400fea74049b03f9d4a0175ed83a0404fb66c2dae1facc6e436b5616a06a40a979f8c7ec963274aaccc42dcc820100b73240418384b372c0dc913b53aea3650e817ff02a13646c146c328410a06a3594e817fb012941d5feaa3654e8101c993c46a9ca19881d85d01870061b01868)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x42e01934064c0192c4e90fb0b74318059e0946a0fe7538048e2a3b50a8175ed94a04d94036588c123b2f8345c4186d7a301aa89a1f98567f1f000d9433050a90a01a28064b419296761ee6724be0c8cc94fc088e4b061adad4bc05bc063d3ab064885ec0060e8b899c8187800186e2647e21f45a53f3061ecb064a819264e74bb1e700d9425048cc036588411818712eb0085431043985a58e0e9818fd45c8c3ad4e108281a86ed4b048af659082414f3002176063e53e1bfd600fbcbacba43856ddbd84d1ab05902e150e016325018f76fd01ed8f9cfa48e9ee0037251c172572f1eb1ea063b418e77803659041187b47009621504025905410096417054815e818bb4365ec1b93e800fed4505ea86c1c986d938c5d9184006188af1c8c1e80060f173bf6fe1e306380f8479018e61e2061a419eaea842190403b2a0012307ae1e5444a0a0bad6532190403aa18c11fa3e100ec86704036585415e56b61ed1027a21eb07a1e93a51e800036504411ed4fd42b062c002e6a85ed4b050f54a418ae00ed8187906e1a53b82b8c8ed96a0403b21941105c879878c02594d411690b8652805d9c5acdc8b814990e018a9012acac594b506c117c1a57776301a117e4ae016bda8003b5914100d9651058b4ec45e81945f0ab45ef25b506c14aa77317d0018263ab6e81ae062c1cb0ecc6b018331fc77a 0x45c15ac1a6647d47b07a06c3c03b2a0c1067981865066c418757b12745a23ea57c1fc66a5908641b8ed96a04c80cf1ae83b614e0116a061e9ce8bed90aa46c185da64a0406285640094217041c819019b5066a9b85a9508c197c061d802a504c1942a21b07ea5086417397732e83b200dca2306dfb61a814a216d018841b1e0668819a4066d48706067b018bc062bc1a2d6bb6a56a3381976061063a447aa0766e753f065f00372a041172063b0aabf65086412e17703b11a416b4ab16a00197d064a5eed1a018ee7b3ea8f94b040067066c3abfb2681065f3abf722815c19a82fa53faa19241441a3b065d0196a7b6063a7aa3f52c1ea8f64b04591e91ed8fdd1951a57f964219049841f41a340658ffaa14e41fea854907aa3d96c1ea8f95b042e150a011018fc17408cb58cc9e018c0f9653190555ad4bd064b807b743ef65321907e54c864143872d63a328541a056949c0192a6314ebc8d953a040063897a54fea862904192dea8f96b0598c1968065efabf7268100fea950403fb2901008732105da1a8d3cd4b7faa0ca41065841939eafd98a049bbfa5886416a4fd96219072a3a5ac12633ec47472f061fffaa0864112dd764ac1324064a7e5948641001862063dc02e1d4410f700b8524056fbfaa14a41061fc06b10608c9bdfb46cc3f81dc81351e023700ed94404cec7d818a53a7) (cond (Nat.blt j 14) 0x419e121be11d9bc818e96b600dca9104eb5bb402a5954133ca9532190437ac862a41b041c54c988819b5003802c81d41a01a2d062b019f8423c95da4b041cd2a06fc00be0b00730660e87419ee060c019637370fa068ac18aa4bf6e506aa93841aac4e3068c8c067d818ba0e8653804190a0ff3702418e1062cdba1f0ae1819b15fe0c19dae1ea46d10898b12a018a517917c061f54ca442c16631a0065e005fc6e273406a89ecc32e8d96410904c9589d0ac0067a45d4b91280b8c0731069fcadc19b4067a01aa64bd17552747f4a33fd3e73e37aa0de93fa5042411202e42e12e2019a45e4187a6b12e70ff0019ed062c5c3680c8653805cb41a7b0b40a6069702f932b3066c01a21062812d5aec1aa04b7068a03fb21e011403b6a5410fb96da94a04dd8fc9dec18658a906c15f14ff066900069ed2c81a7d4b44b0067f0187b0688c18a96aa1e22036990e0148677ac86d94b04fc91e05a45a819a15fa08ae9e9d780dc9dc40a96410905906a42c136f060a80066e57a8780197d4721660019b87fa064b48c4cb59f403b6994100f965505df028402a190416a206f00dc653051b549c58019782b15f1f9641090406374a30648c1a6e0a2066e8187e4002194d012002190c01064945066a819a46ed6eb6e9b8ea96a049fea921905e914ec59036994e0106284c8800d86538042e194e01 0x4182d17e01ba41a646250e31341260e90bc069815fc1c00194c8c113dda86329042cc19b7158d5b06a98192c00da86304037219c15337a907e069a0acc7e45e54a5ff019a62301fc063c08b07ec1868639227066b6dfaa16816ea222001a84b848038c2d84e0036a1941da6532905e941aa007a1b80a8da86419076a190a412f4068c81a3a068d97ecda0183aca6ed4b04742257e1fc19bc80066801904a03e82f42c04c81a75063d01a7c0766dad418002550dc17819a46f0641a37068cd7e17b0da50890900325948113a27c06595dad2e41a300096433044064a47d36a1886411fb2a7579362627c86ed4b04183301add7cc2c5e6eb77d1220f40b70aa12c069d81c018fc281836356cd4d9042811900b30b1941a10b04de5fa818be0ed86580721b692c1862da1b055c8036d7e027e862a91b0721ba52c156f017f032190e010a1c8da96a05eec2dc28cdf01a80060aa192a46c1536420a05695ee3193686c1c6da94a0418b0942a10b040062d81945001967009853104196b00965310441418272b70c18692b63ea4b42637bd1a92fa501ac18b31bc0b864380418f00613717c00609402550d410096533053b11f0183f23f2aa3e64b21a51a6532610b0419bc2ae62101ec4fba592906c1060e93a4073e06ab03942dc1e81b43bc1a32062c41a39062fc1ab3065993993a819019f52e4)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4183006aa01aa43fd65794029908414418a9006421304029084c1624061e4031d910112700dc761056a0ff819e90ed7538046481f03d41836653a92b058c11a8e75da64a06df6992815ee0b75428044063f1cf419e03004fa46c0c86408057842dd082010064201041c218a842c1060b41927101b4182b75d864a04af807f71671390fc0ef06aec19610a37e23067fb3ec2018e3069cdffdff41821171069c5eb034f44665bc2622bd732063c41b436a59601060a806fa7f5069bdea81a6b1651370fa0ed06ac8193106ae42cc193f1ae141bc186b0e8060a49fd8896890fb2369968123f2ba5e3063b1cc419b6852a91b0406f71621340f70ea06ad8193c07e7bd1c1aaf064b82c0e565301966101b6d069b01a6a7a73352b83a746143f060f01838c8ea96a04f98390037298415fd439004fc4c43d039c1aac064ac1ec90658c7069bd8c1ee01b6e2f2069ad5881ab3064e5ee8406733a781b202324b643643e0b853080418614e906c10609c000dc86504197a00c865204053c15ec8187327c32332243600b753404ab87d018283650b60693bd0ab014e81cc37b006bf84dc4a43b02fc1aa40648c2061c45cc9e8c848981f8c801fd0d0d90ab4182701bac1c841361280eb0be160142dc19bb25f5390065431041aa2064841aa90a3069958e0ca0206d801a3f068e5de87ecaacde8183b432 0x4183706cac19aa12c06bd82dc0254c8c1009321704d067806064e02e0187206fac1aec06ba00250c5c13b0626082e18c089018e10629cad4bd41a605fc2a1068c4aec1abf2a7065ecadca9818f36e42b2068e02b5dd8ab8000643150401908441301ae27fd0018672019bb0b00760f30a506bbc19b356a0c6006321304a06f94eac067e67a6a067c068e81ae5068c89f0b3b9064ac187db8ed95a06a17592c11e700186256506da419a8066d86c869059c4e81aff065f81b261203f43d4ed2bd52ad3285c193a064c1dfc6a01a2406afb6a148641618c00765061801bc6c06885944e01afd065f01b24066a9806d9d58c506ed81ab606efc1abc6733a500962170433f15384ac2aa325064dea550c24176f77b0688018ba22f40a2cc42734196c398b4f01c89de0fc00501b630a506b06e946b05f85844d01af9065e170d2a4af0fb99c41abc0eb532961b0528018730e80fa014f418bc0075426041aab1a917b13e13106bf419a300b754405b2fe229781936a95420905da950a586c1064919c419f806ac88fa96219076a588641961a10b04ff3236a5681065803b615201620852da1b04006cd85fc5c44d049c1af30ed0fa96480436a5920100fea970418fc172852a90b0723a596815f900182972e6018330076433041b7117816a12d12006bb019720b47f374689fc43981abb063d0182c) (cond (Nat.blt j 18) 0x13685261405003e59141781881b33065ec1abf1ff1f11b41a706dcc5b419f92a9653a91b0723b596810ba5224a22a506884006bf091fc1ee1b11a406dc05a93a419f600dc85305a78ab01ab706aed7e83813e872b9560c5d943a0617650e81067f46fdac91f81aed0b676c65a943a06a594c64100da943044800063849e1cd8cac187206ba4cb59e002135c1b28065987d07986a45f01b613a6067801b68162067b81b3f00ed9860460ed8438040365514126200dc84704193c238064d000ce49bb07bc7846905dc1b3c3a1066ec1b6313d2ff4314303b83e17e66b0061c8186c06bc57b0ee8ef0eedba8ef50e819b373473006b8d9a99b0eff23b6568100187d31006c84193f069c81bec06bdc1bea1ed1bf1a217506ce819b906d844ec19e706c9419e906e91b997c16801be80659c196306585084d8d0cc1ba23ae3b92294ea4e606bbdec803b298c1eca610904ec403fa9941842a61b0614a986c1721725727fe63219041abb67067c664c8ed64a0723650e81c85e63b048e13b42e14ca01400068bdddc18721e21b417716a06cbc19ae06cd819bc06df41b7b009854105db17981a337a8064fc18a106bc41aed6a64d042356a4be2bc7a27a07ae063b498818dd00a962305e439eda620904197d7c1f01818f80061b9dcc6f86c05cc5981b32066e03e818390a307d061c01bb71e8 0x17bd001aa20a40a8071881dca26227906de4be998819afa85f94b0538c1aa9066c0cec1a68565078066d002a591412632351f81eb06edc1a3d066fd9a86dc1c6206db419770a100a8535041a7c182dd90a0176da94a041924775832a91b043f723690e8106cf1bd405284019211630fb6b006cec07f107b07f06bf01b7023c22e1f11e406ea41a2806fb54e461019623762f0675069801b3e0fa064805e54957aea5948641066ac0219488163900306fa81e01f01b6d066ac1af923922b1ee1e106e981a2506eb469c1a3306e9019c1a01a8197d5f82b606cec2a614a906c10f6068f01922063f15e45d4a854854dd79d8dc19a8001be806b07607a06dac8dc8a47b06fc1ba43e90688c1bab1a506dbc1b3741ad1ae03fadca0112dfb65a8157e00d96530419a027c00c6b006c9ddd1df01c81d8321482012b206af43214ca0106f88192f063f6a1764ec1068d0485a943a057686b7da96a0529c1837008b47fc7886d41bbe4f806106c07006d84197d065dded96f893d4b819ed3a6b7da95a052d4036a44c10ed852805cfe17690e8101ef419c1acae41ae406ca08a07e86f46c01bb94f306cf1c066901b75067d01b7c176068893d55064b8d06ff41978065d01972dc93219040364c9415b700a9545056f321764ec10e9c8ea95a04fbd5a1eb3faa4424106788377506bd9aeda9717590e81)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x172c841a04401691d72a5281161013854a91b045a9cb2a468172c541a0403214881feca90907b17e52c106ce6106a42c1c5da43a052c83b14ca0100906f8819edecaf94b0568c19f27e1066f0187506fe01a7c33b23e52c11f00659419697b606466e0ec832804cf0182706206981f3ac0ec853804d8323659681c85da4b041a65268002067b81bbb061bc1bec069c01bf2069d839c1b7806dd04771141c65677076671067b019e6635195f41abd0658077b1009ec2009b08bc8881bee06f9c1a74069982e42f41c7906eb81b3a067b06403941b7606dc801d8c90176e77e00b6324059cc1c99b419e80679019e2631c8da94a04db81ab8069ed5e0193bb6da43a05eac00b40b806ea42a419f10679c1afa071d01b7f27526722a1fd06fa478c1bad56c2b10feb758059c59ec19e0141a78da8421904bfc1ab6b7ea86a04bfc1b3a06cb1fc419a0068c81b70c8ed94a05bf000a40af0b306e909c09888947e0ab19b419ba07206780e071bc1b7a067b19dc19a456706aa819e206bd41bb357100dca43043066d5e9003ea1141064c93b41841ab338f001ba166a066dd8f0837706dac1979193b13e2a1be52c106c901aaf065e8006aa01af907d0aa0ae06dfc1c68071a902683200fe27f668066ec19b7066d4d888069bd3a95b070087521042e1482010ed752804ba1d76a528175da43a0419e6 0x41ce1481b479c0321950147722b141bf5060e8187000a96110419fafeca61905c817f065f8a65321905391c853a818e30028c1a376fa4fd06ffc2881c3c063c01c6d06bc4ee9bb821019240e376c7a026e63c0679c00a2070ec18ef071b01af0070f418676ff236069d82bb276992816e8067841832002817ddfc41c39063b41c6a06bbb25b692c100a96410419e2feca6490594a906c15ef001efb27d92c1581a686f7001b61079068b596f04f306fd41a716f8070c818e60718c1ae7071a41aed070d018282c8c114cf262fec9549041cb1008754104c946d919c606f94eb9af9b89aebb2bd92c1fec94190508c1a6342652a941a05bc41bae767063943eb2b659681001c81825060effb2586417fe5e65e406787b2be5ac100187e00a921505cb432a50e0106eec02a505410609c006b067fcb6e24e506f9c1c24062e01c3506ae41c3b06afffb2a164122100eca9507fb2a5a41feca949048c216a592810b2fec9649041a3b101b7f3740af0086533056ef217652c11a20e90018819f606fec18af070b01ab0070c81ab62e61a466d2632291a122e001841a2d06d801a396e0067d41ce106fe81a2b068942dc03e551415bb603b210e016b06acec8f95b04dd4dd002dcc8810c85438041baa00b53260419eb07206ecd4d819e10ec7328043b1d4a0114cfeca919041829c7da43a041b3a) (cond (Nat.blt j 22) 0x106cec1ea50ea46c100a93150614ea46c1842a91b05e91bb8036a4c017e927900d9435041fc2f44060f8032191012faec8f96b0406a923d2bf064840063b01b740bd2c1c6b066c10a8cd01c677fc1a9060a0b981c760743610718c192a072b41b310639840da9438041c04a1b9ca9419fa0740688819fe068092b0da8197b6e907a071808c88f9a9caf418ff0b823b002ec9071841c74064a01cab06cbc1abf064882e07cded00063a41bac0ba0638d4c819ad0eb753805fe069418242e2071c81926072a41b2d06e064914067e434a906af419f3361063d07b87c02d7ea5842415ad002dc182200a9423041971071bc1923072981b2a065d5b8c1c3a22c2e22385ab233b7ec86a043b21960106ebc19a9002cc1c6c064801ca306c9c1d330699c1cdca94b5b07c067301a6314f887d878002dd4901069a8fa019fc070814e4186dfa9410906506902c15a506ab02b02b800af201c680780630ae0698c18fc071fc1b23072e97c87064c81a235a45a20c186c061a83b618a0106ff07e4c002b41c66063e81c7706bec1c7d06c84adffb290641067c19cc2a95aedfb216815700eb732805bd4006cfc2a41c62072072d17b1d068f5c8148c1c25063d81c7906bf4deca1e87261c1a7d06fdc1cb8060f17f0414006dc02a01c610717019e6068f1bfd4881c2406a8018f5071c81af6071e01afc 0x1064d49ac1ba4dc9532906e3b2568100c06dec19b07a6081cb9072d419fe061a91e0888196e001be13a12c1b7a066bde941ba806c893e8ee1cdd1ef6a59064106bbd5b5e810e0012806de819ad7a3061e4036a5941676181d78072c41ca706bfde985f6a57592c1da94219041af5061b9e881ca100a964307699486410a7676004881ab6061841cb01bd271feca629059d00064bc4801cb9065b42dc1cf0073a81b7406db81b81cae072a81ca63a4061ac1867060fcd074aca7e166366f00a92130402a50841feca219041a7bfeca4290419b77ab7a9c96da2b05b901c77672fa952190419e113a5f15ef061f43ad94a017f80f76b206febfdc6a051c80064983dc18361e30af0b10e0fec921904299c85ea59b4186f071c8dad94aa46c10a66680019fe0f4062071f81833075f558c1cad1939079c1a70069b81a2e0638d1a4192d1032a59601ecafd9b042ecd8d8003c41caa064f81ce106d9479c6b17986b43b2152012270018fe0ef4dd071f419e25c1c75071e41ca8064f01cbf06d8c19ae6fc071cc1a7b7f81c2e01a2d00a9211041a6c7710c19ef5e309a6c1be90678c02bb271061a8bc000b9c7da94a04371d4e010019f306ec418f80e9066a01c6d07300a854505bd41ca1064d41cb206cd8c0679d6071d819bb435075c53d41c70066cc1c72060cc1fcdb14dc1c6e0093210041cb7))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x40070f8b06cbc1cb306dcdfe9993f72552417d7e5bc4253736c3be10dbddc59ed8cc0070f01c7600fdc45041b3406cb01cb006db94b97c81cf4201cb25be5f40d89ff7250641064c949c1ce75a963b5296a2001b3a065e47cb71be52c1319d81c2e639652c91b040070d81b6b06c9c1caba7c543a040329d94107206fbc1b2f063f00372514100dc6450403715141a85dc4b057f1d901c266783fb00854340589576b50853208041be1065b98d3f7244241001a81bb9075bdf062601cf3401bb5081baf0d6e81ce55e301df5d8c1b2606ce837e50059c1a01bb7741816073c4e06ecd1062f81c7f12006f9c19ec6be2d8c01bbd1c19baa96dc4b044881b24a85c43b06a5710ec11fc0ba9528058dc9521904016106206ec57690073ac806799ae01c7906eb4562a06edcb0759d6c969c036a58c100dc967041b377be076c01cbf0f806efc18b27bc4a206cbc1b2d065faa17192c157957e3ec063dd35ed0e500bfdc96490418f57b95eb06cab727d92c1004e81b26070e43cc1bbadca9649072a3592c17b506ca00137181ce106cbded9806e9cd403c01bb7066f1ab9ec81bb5c65321904fc14c9886c15796a2ca8d65b048acc06de9ec4b808907ebf725864106ea57f001324c1ba220b066ddaa5eb41bb006b981a23061c41ce006de08a772a58a41fec962907f7258a41da853290419715f7 0x41df0060f1fb032a5920117906eb81bac5ae46c0a7735070f85d869c5a45b85b403290d8132a961a041d2a063a4006e9c1cba0769c2060e0c06eac2900071f46e81de0281b6e62b634074d81cf200ca735041a41da506e941cb807106ebcbcad643a041a31ca8dc4b054d9bd329f50ec106dd01b7c06dc999403f651416803f591410cd381c2a6a16b10ba9658059dd8f00060b59ac1a336eb001b6562262b06ea5685380bd04801afb63e4e7073fd8e0196c676006c01b64073a01ba8060bc1a0182d7b516b06e801d10f97ad9e41c260a5160136065a58fc0071c86bc1b63076d58801df062807495f075ec1ce706e9c182e0b0070b41ba556575507094920182a56b068c03078a8276e06dd58f98c01a3c3b03c4e04ece84006d8989c1d246b96bb6673af7a5068f58bc0071c01828068b81b61073955a41ba36260748dd075e4025904c109addae5994cec1afa7a3118b4006cfc1ce3561624074841d7706bdddab7190424106dc01af063163936c62b3aeca8641904ce005655ec5ff5eb0069c1d7306306cec1cbf06df54f41dad5f86210748f2a1486410a7070901ce0063f52c48f9f841cbc00b865605ac861018f65fcdc65219045807079ec6fd4b057a81b3f001a231ae3b25a81006801b6606d91cffb1be52c1b8ec65a04017d6aa06cc41cb562c4b5ec9fd4b048881b383a0622) (cond (Nat.blt j 26) 0x1063841c78073ef7214ca410658803258941065b40325094106bd01cfa062f01af06790ba9438041cffa84c92b06a3259281075f10bfb3f662816ea5771735ed6aa071a43073c81cbadc86329041af1168073dc0574dca8649057dc1977007e41c7906eb41bbf061c19cc1d75141dfc0749c1cf0066e01bb11a55280ba5328041863a5c943a045badfb29681007d4186a06f841cf406ea41db66c1c615772a152411b0078bea325968100a8644055aced01bf2328540a041d27571a8c943a041bac075007bd5070ecf0a70f0071b41c6f0c186a0fd5381a70fe6a51abfd96419041bb4765632061953f40071b530a50ee071aca53e06ecc186408695cc01df8073a13f16a801ec0728c3b41c6a06e812071b0953d06ec81863666075a0ad81bb8073ac02a15041feca549076a150641070d4906f841868079a42845c834604f81380eb8528051b1694ee81d36069d4fa41b2e3a83ec0079c1df272a1a10f63f80c1d350668bf65042411726a57b90079418b8063985c85c40072b07901e6406dd81c30101bba076d01c380e5071881bb00738c506e981bbc0618c1b7807c077fc1dfd16e47206594dccc8d6d01d6072517c0f31ad16d173074c93ec18b9060aff65486411bcecafd4b041ba606df8182d16e4ff572073f018bf574007843881c3f06eb41ce000da84504037291c106df41bb7077 0x41bee72f0778818f91b226d009941d7d5fb078997cdbd01d222a656b063981d3e6bf6ab6f2077841a68624fec910906953246c10f0722073f02e80069c49881e23457c05b41ce2077c01dec077a01b3506cbc19a1063f418ff061072d90186a96f018f57b9076f83073fc19bb7bb612df723e5ac100183500a8655041b3406f9c1e3965be0193e060d9ff81ce7168dcaf98b040074901a6c23d168072f4c077f97ac1de72c8074a4bdcb9c1b73074d018f8074b4197c701deb06cc01d360778c462d061a9ba81ca9063073e9c8c1b32ca6d94b041d37b7eca6a040069a41e65063b5ec6dfb6568176a076d41bb97f8853d92b041937b7ed85a041bbf4ac62a73a001b60078e41d2206db02e950e01076e41db506bd295324ac1063ad890b7c0065c925fe061079b819b67f6073f41be55ac076cc1c7f063b00069848c81b3c072904f4032a48c1077a81caf072c5907ae81dbf076f41dbb6a0065f0197000a94250503c31235fb7819b306db01be20085430041dad074b91001a3d22e139065e4e0608c18eb072881b210749c18e906bf41def074941cfa301b642ff650c64100fdc95050101ce95e7066a421a25fc6b94af071e1694006cd4196a2818e60eb74380569018e1060b5bcc1daa400229341ab200c8655041afd0748c3ad94e0117300eb86405683aff66281001cf6224073c01b3a)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1079801d250749c183a59507cc01e35078c5bd81b7a06de019e6076801ced635241bbb368075c43b2192017623fd0ec9648043b25960107ae5ce81bb206f83257652c15fc073bdcc19cedfb2568109dacf062064fc1cf6001cf75fb12173b862a040341e2906dc01ce562d061d01b6c078b56078f803b65081073f81e37063ec03a5914135ccc03b259817b57631d7edf5f506100a8640041d380eca658041b6306dbc183b077f81d750740ec6538041c275f4b6ed94a04183773b642a046817c4006a94d101e2006d9c1cbc063cc67af73d624078901e2f073d01cfe061b43941b6b074cd5f019f3425a64c92b043d7f7248641073a9cf40281e320609803b261816ab078ac1cf0073c81ef2070f81c26070e81a2b070d81d71234076a81d3727a5f1073e81cbe061a42e01d69070a85074bd5e04077b81da26e36b80c18ef628421c96d94b043c41ce773a0fc001c6606abc18756b0001eef06fed598d8418f0061f01c65001d24072e8183d073d81865074cc1ea556040186706e881aef079a01cfa21cc89b7ec96a041bf5736077a41ce327475b842a06e3b25281001a7926a0788c1ce8073a81e2b175657e09070d81bfe075a41da200ca843057a01cf9073c41cb5061802bdbe01838075dc1d6000a8546041a21070b01c201f826206b070f82dd90e010c9061801e61073cdcaf723e52c1 0x4007a0dff0180b0758c032a194163b06ceddade9802e1079e81d31240372a5c1074f80372a1c1641d31074fc1ebb06d800372594106d941a2f064e41d7bdca8629043901e317790688019fc067e01dbc0799c1e391a61a413a072b44ac193a72000c964305c80ca19068167a077c41de963bdca8539041c763721261387a713d074c00079c81d29074dc8101cff7a806ea81b7206db818ee0798c1e35075d81c77172427061c049c02ea590177cc96521904006f805081ce00688419f507d85dc9c94ddc193377172372b078e00075ac406cd969c1d723d5941d21074d41e3f077b41c7b0fb071cdd90192c0778c1dac6e372f071b41e316fb069d14a18c681069a4195de77258c641064c01a286f66fb001cfe074e8c069074f0a77b0c1d6f081e3c071e03e0192b076a41dec071a8006de81e350719419fc078fdc981ba6062a0480006ee819c1d26130341bec301d3a079a41d2e074c01b3da8ec96a0402e1950153c101cb80718819f907ce41e3c6fd06e841da7099a59e5ced0f59f8dbcfe9094e001bac722423078bd0f32a190a41001e64074a41b384ac154ec1d2b078d41de3071c43c41ca1668071a5ce81922076e50e9689bc5ae448c1e270b8632805bc81a6976f001ab80c1801f9606e8819200ec9438041da10a8132660067cc1e24078c81a670ee076d8006ec41ab6781e66) (cond (Nat.blt j 30) 0x5d7299281061001ce607ae01bf107ad81cbe068ec193f07b801c25069f42267194f89fca001ce507adc19f24c1cb5068881bf007ad41ebf070901a70069f10a08b71faa5a812fd7800611610019c8e0006026100194cb08ec006432becaf98b0403297fe00ca0182300180c9cae00326ec7f96b04074c90bf403232fd0154f001a32120064c80ba4006cb954fc001c2876d001db457400e6aa001db150bed006ca81caf07aa41bee07a841a6606fabfb2a1a4106edcb1402a61441077c01de5061a81c2f6666e906bd81bb8079f54aa50b686c12270fc066e452ab1802a440c12e3074bc7cc1d3f00f2f62c1caa07a901be9069841be51f71ae075d01d6646446500a9656045108903e488c03b21d01070c03b1d4e016e306ec8b801e771ef001bfc1f3075c01cfc07df5d841a31068f548c1e7606ec5b881c6e06b858ed58c02818601fb00bc09072901e7e06f8c1deb065ad9801de71a8060cc7e87fc8e01b6d336003074f400c1d6200507adc0101ebc0042eb00feca504008ba41b36001d6807f4080640651426610ee06eb41e6c004071ec1e75068c81bb607a801d373c80759490610759c1db1076901f2206ec01bbc0f4079ac1e2d076f9cf13e01afcdc853090418bbdca8219042f419fa001e7d074d0c15e07b079b81caa064ec193975cf9cf41e60078e82076841c3a064f5d941dfe 0x10020c1d000cd06c840108065c00142066e40141b0019000b542404010a6f0004181d2f003141d3400307b84010b06784010a073bc0101ef40040798000c1e780031d79c00860629c009700306fc40081c28002077ec0746141e34078a418ae071cdcb4196a101ee7074a41d335f3073d419b4066f81d270748c1d2166370dd5a3b936c076ecaa96062e1b077f8dadd7210e8106bac1dee071eb1f6a5a81002078981c706818ab72a0c1cee181ee86a7070b4009923a2c1db707b8c40df75aa979c00fa06f948e41db601707d8818a8287bc187a001d6007f859069d41c72071b01b25078888dc7b81db426467f2d69c06da06fd01eb907384207aac1b787f6078c01922001bf307ae01961681ce807b881c2707ae81cb8068943552d01a234c1ab153a56e38f)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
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
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_case3Proof
