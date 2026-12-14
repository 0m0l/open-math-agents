import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  h 1 2 4 = true →
  h 6 9 13 = true →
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
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  h 1 2 4 = true →
  ¬ (h 6 9 13 = true) →
  h 4 5 6 = true →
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
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  h 1 2 4 = true →
  ¬ (h 6 9 13 = true) →
  ¬ (h 4 5 6 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 6 9 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  by_cases c1 : g 4 5 6 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002cc03b2e90100000013c100edc9604013a00edb9604013800edb9404013600edb840400a800cba840400a600cba820407003b6610100400ca984040000003f0402ea6001001f4032e9d01001ec032e9c81001e4032e9981001dc032e9901001f003b65901001e8037258c1001e0036e58c1001d8036e584101500f98650404c03a6194101107000d98650403c02e6194100d00b98610404c1a80365d941001b402e1d941001ac02e1d8c1001a402e1d8410019c02a1d841001941c80261d94101700cba540400bd00a87510400bb06c009875504008e002e01a40261d4c101500d96540400a600c76540400a400b76540400a200a76540400a000a765004007e0097654040000005f04032e91010180098747040580261d1410000002bc100d964404010021d914100000003c1008764304007b0087545040079008754304006900765460400670076544040100261cdc100000007c1009873504006e008753504006c00875330407001d94d8101a00765340406001d94c8101600765260405001d949010018c0290c841001840250c94101f0094321040740210c84101b0074321040640190c8410170054323040540150c8410000000bc10076512040380250848100c0074212040280190840100800542100401880043213040100108408100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x44f83b720e01009dc3b6e0e01009d43b6dce010079c32e9ce010068c3b65ce01009bc3b6d8e010078432e98e01007983b658e01009a43b6d4e01006ec32e94e01008cc39d94e01008c431d94e01008bc2dd94e01008b429d94e01008f43b6d0e01006bc32e90e01006d036590e01008941d950e01006a432e9ca010069c32e98a010069432e9c6010068c32e986010068432e94601007e431d94601007dc29d94601005ec32e90601007cc1d950601005dc32e8c601007bc1d94c601005e836588601007ac1d948601007e032d08601007d832908601007d02e908601007c836508601007c02a508601007b832108601007b02e108601007a82a108601007a031d086010079829d086010079021d086010078831908601007802d908601006f829908601006f01d908601006e82d508601006e029508601006d81d508601006d019508601006b42a0c8601006ac2dcc8601006a429cc86010069c21cc8601006941d8c86010068c294c860100684214c8601005fc1d4c8601003e432e9c201003dc32e94201005bc31d94201005b41d94c201005ac1d948201005a41d944201005d829084201005d021084201005c81d084201005c019084201005b8150842010059c28c842010059420c842010058c1cc842010058414c842010059c03fb6d010059403fb6c010058c03b6e9810058403b6e901 0x100cfa61d0824100bae6190824100eb3650c824100eaa610c824100ea2590c8241001a76ea4424100b866194424100afe618c424100fdcb210904032c98721090402b998621090402bd985210904023e0fedca80403770fedba80402e90fecba80402e72380edcba80403710fedb9804036f0fedb880402320edca8804036b0edba880402bd0fcba880402bb0ecba8804022a0edc9880403630edb9880402370eda9880402352b30cba9880402220fedc7804033b0fedb780401fe0edca780403370edba780402a90fcba780402a70ecba780401f60edc87804032f0edb8780402a10cba87804032b0fedb680403290edba6804027b0ecba680402a00fed9680403230edb9680403210edb8680402730cba8680402fd0fedb580401e00edca580402f90edba5804026b0fcba580402690ecba580402f30edb9580402f10edb8580402630cba8580401b20edc7580402eb0edb75804023d0cba7580401ac0edc6580402e50edb6580402370cba65804023c0ed96580402ad0ec76580402ab0cb76580402a90ea76580402a70ca76580402b70fedb4804017a0edca480402b30edba480402b10edb8480402af0edb7480402210cba7480402ab0edb6480401fd0cba6480402220ed96480402a50edb5480401f70cba54804026f0b7654804026d0a765480401620edca3804027b0edba38040)) (cond (Nat.blt j 4) 0x100697f6ea4a4101187ea1d8a41005b772e54a41005ff6ea54a41005a772e14a410059f72d94a4100fcfa6194a410058f72e50a41005d76ea50a41004ff72e10a41010f2e61d0a41004ef72d90a41005b6ea590a4100f97e6190a4100f8fa6190a4100f86e6190a410108d0c261d90a41004bf72d50a4100f87e6150a41011e50aa61d50a4100ede61950a41004ef6ea4ca410049772d8ca4100fd508a61d8ca41011bd08261d4ca4100eb66194ca41011bb6e90ca41011b3f650ca41011abb650ca41011a37250ca410119b6e50ca41011937210ca410118b6e10ca4101183e610ca41010fae610ca41010f0faa61d0ca41010eb7190ca41010e36d90ca41010db6990ca41010d2e990ca41010cbe590ca41010c3a590ca41010bae590ca41010b0da66190ca41010abed50ca41010a3e550ca410109b6550ca4101092e550ca4101088d966150ca4101080ff61d50ca4100ffa5950ca41002ff6ea5464100decea261d9064100fd4e9a61d5064100cce6194c6410028f72e48641002d76ea4864100dc4dfa61d8864100facdf261d4864100ca661948641002b7f6ea4241001df72e54241002a76ea5424100f84dcba61d4241001c772d9424100ef4dba61d5024100db2e61cc24100ee4daa61d4c241001a772e48241001ef6ea4824100cdcd9261d882410018f72d4824100bbe61948241 (cond (Nat.blt j 5) 0x50ee18a81017d10edd8a81017be1d6a4ac1017c1d0ea4ac1017b990ea4ac1017b150ea4ac1017a950ea0ac1017a1d0e94ac1017990ea18a81017910e994a81015c21d258ac1015855ba1da54ac1015b21d254ac1013e619254ac1015a21ce54ac1016e210e54ac1016d990e54ac1016c558a1d650ac1013be19650ac1016c10e194a81015f56b90dd94a81016a9d6d08681016a18ed086810169a1e908681016919690868101689ce908681016814e908681012f618e506c1015ed4b21d6486c1012e6196486c1014a21d2486c1012d6192486c1014921ce486c1012c618e486c1012d614e486c1013fa1e548681015b13f21e508681015a996508681015a20e50868101599ce508681015918e508681015894e508681014fdd610c681014f94f5d6108681014f196108681014e9ce108681014e18e108681014d94e108681014950dd94681014c94d908681014bd3821d6482c1011b6196482c1011ae192482c1011be146482c1011b614a442c1012da1e548281012d21e484281013ccc5d94281006c7f72e56410078ff6ea5641011907876ea5d641013e76ea1d641006a772e1d2410069f72e19241010ec6e6ea5d9241011d528be61d9241011cd283261d9241011c51fae61d9241005f772dd5241013a76e1d52410139eea1d5241013951dbe61d52410138d1d2e61d5241005cff72e4a41 0x1dcbf95b04072bcaedb5a040729c8edb5a040727a8edb5a040725c7edb5a040723a7edb5a040721a6edb5a0403adcb8d95b0403abcb6d95b0406763a9cbd965a040674bad965a040672b8d965a040670b7d965a04066e6ef87d965a0406656ed87cba5a0406eb87cb95a0406e987cb65a0406e787c965a0406e587b965a0406e387a965a0406e5a7edb4a0406e3c6edb4a0406e1a6edb4a04036dcb8d94b04036bcb7d94b040369cb6d94b040367cbd874a040632365cbd964a040630cad964a04062ebad964a04062cb8d964a04062ab7d964a04062895d964a04062b876c94b0406a5875c94b0405fb87cba4a0405f976cba4a0405f775cba4a0405f565cba4a0405ff876b94b040679875b94b040628987b54b0405f9876a94b040673875a94b0405f5622876984b04066f620875964b0405e575cba3a0405e365cba3a040669875b93b040667875a93b0405e95f6876943b0406635f4875943b0405a1865943b04063f758643a0402efcb6d92b0402edcb5d92b0402ebcb4d92b04063ab43d92b040638a43d92b040636843d92b040634643d92b040632543d92b0402bfcb9d52b0402f1ba9d52b0402bbcb6d52b0405a6b7d962a0405a4b4d962a04057b74cba2a04057983cba2a0405ff875b92b040620a43b92b0405fe843b92b0405fc743b92b0405fa643b92b0405f8543b92b0405f6))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5b94f8cfc6d75d0e813ee9f652c1663b74d92b0432dd0e0100cb874072ffb5e81cbfe98a075d3a4ac1fe921090405a55e55fb7704ad4ff12b2b74250ce9dacd9a443b9146f461c8012b13f94b13b84a8381dbd7e9791690ad909029d50e013a56b1667ba5d94b04ed8036509411b9ed921090429d4c601653921b0404a9dcbf98b040725ecfd98a040723ebfd98a040721cbfd98a0406ffeafd98a0406fdbafd98a0407efcaedb8a0406f9cbed98a0406f7caed98a0406f5baed98a0406f9ecfd97a0406f7eafd97a0407e3caedb7a0406f3caed97a04046ddcbf96b040738ecfd96a040736ebfd96a040734cbfd96a040732eafd96a040730bafd96a04072ee8fd96a04072cc8fd96a04072aa8fd96a04072dc87e96b0407abcaedb6a0407a9c8edb6a0407a7a8edb6a0407a5c7edb6a0407a3a7edb6a0407a172187edb6a0406facbed96a0406f8caed96a0406f6c8ed96a0406f4b8ed96a0406f2a8ed96a0406f0c7ed96a0406eea7ed96a0406ec6f187ed96a0406ea431ba9d96b0406e83fbcb8d96b0406e6ca8d96b0406e4ba8d96b0406e23f5cb7d96b0406e0ca7d96b0406beba7d96b0406bc6e1c87d96b0406ba6bfb87d96b0406b86bda87d96b0406bba87cb6b0406b96e6987cb6b0406ab6b787cba6a0406b587cb96a0406b387ca96a0406753f3a97b96b0406afa87b96b0403bb (cond (Nat.blt j 8) 0x167400a9532042a1ec57f55ac5ed58d5fd6bc0365514107b6fa07a7203418a31e40096547041d4b4b52eb4b900a8542053f939002995001ba8d95b0550e486c159e81ec432e1d2010cb6548051d76d94ca41074310805abd4c6482c1015bc1bdbd4187843b57307c7a50cb7548046e17c01bdbb94f01c01c5d983fae9e0153d16d53556f5a16750c754380401d50c810754308041d50c601b65d94b050b3a5950a41c7d865a042e1d0e0144e0cb873804cba8e96b055d61ea50e81221e990e81dba642905df16f032d94e01653a92b053912a90c6482c10a00753108040523575643920b0454e007b29c90057334f07a10052057276312a12e0b8643804b643921b041dc0072525db864290461cf001c13ed48c186b6fd0a64108061d2a4ac1563127176e190641ed864290432e19601240697e5c85cea18a810694fc0a86438050d884281db8621907b61886410cb8648072ffb628101495785e853cc756700da92306d5364ac12750cb543804052152539cdd68eddb652c16a04ee00dba9104036a50c15744e44e65325383e01e6b75d94b05bad4bc32dd46010cb7528043c4aedd6a18a8175a864a05a4bb42bb64d92b05d69886810cb64380729b64ac172f0114e40f44bc4f852e5360f077f41dc1ac18997b16c0029d408100a751204029d4c8100a7542051a8ac11c8ef07a1ec032d4c201 0x579c7dc491aa56fd58cd942cc19c8f5f8540e73775335376291ed2480cb8548045db85209076e1486417b6376e194a41383b549407e60ff6be5ba62c15cea14a81181f005b8060236354c17807c03f5a894f0cf82b1ee83818887982a19520136f752c418b3060944944b17cd8a43a85085210805d2e14a81ed95219048b0052743b6148241ed8521905ead0d484281ed86529041d90c201b7d864a053dc04929818a87645ac536e950a415b31e30f067552f33107f6eb07a4a700a654106eb6196810af000214c941343b1fd59c569d4accb43d4f2256ab0fc5e35f36210bdba5d92b043ce14f64ac17a7b7d854a056813e1bf9ce9486816e30bab65d92b0432dcc60107300cb654072ffb5681b7d543a072ffa5a81d54e92b043bc006384380300ba756056d97b1e81ce03cc2d83c800be6bf5795eb6a950e77f73730fcc02ea15411002a14c8137f083bcdec3c00457a02edaf15d8b73424fc002a1c48137ded94209058886882d1280a89cf8a91d903a55f16b81c5ba831d4c601479066077316420a042a18c601db8632907b618ca4107a0a2015d86995b9ec56e032e1c60126d375431016916a02c5ee96f8747827c0cb7538047b4767b2402550c416aa060e9de965721a256a46400654230595250ac107c464697610b2df61968106b06806771d796c4057e00ba955058e402a55081)) (cond (Nat.blt j 10) 0x10cb7108045f82e1cc60171a520a04bdadf5952810c5c0032d910112f3c0106818ac187f06763b59482417a4009521304fa4f8c4844dd9cc8dc067a0ae06a1a10819690a11806270af6790691a00a26a10ad13d2a516c72b061d45f198d9cdd9c4f8019509410f8db654290429829e594842410a80a21770a40a90a70188c194024840c15f266e0a84fc063f9ee99d05ec58db88cf98f859c18706ec5a63a81702ea62a23a0f60aa2a057a241b02e19520122f22b66b0f60b587a654a04fbae9364ac1063a032d0c60110ef990ea46c141baee9b656c1004f83cc186f0f4019b1c17333e0fed548058d44f818676e35f957d37f16756d07666507f4f3063d5ec44e8193f1712e16212315ca773ed521090480ed6c02e1944114036548c13b63b0139124061ab6ea19641ba6d94b058f83b00b86d95b049b04904d54f00008652305da998921690764ea063b1ea18b04d4183e6ba5f057437613e2b86f4165060cd1a87f802a1cc810c58058847b35ceac2c80365494100186d4bd5330fb00193263e38594590a91dd05843fd8e01c939818e87a412d131060e9ad97b15c0dc84e919002a5d081062dd89f613a4ac1b7d843a04e9fa5484241d86e95b05b53112ab7d643a072ffb5a81d64e92b040635144f04e17aee1764ac15be0cb853805cec3d1287617a4ac1131133001952e418bb (cond (Nat.blt j 11) 0x59fd3ddf941a81ac1b0fac025884c1061c1a98ad93b81d8842010cb8708043ee1c20100a8702054c018bd00fba810406781202f65f0060c01881c46f418e62a06a02b06b46ea063b15886482a590e010ea50f1e513bb7d954a07b654824142f0d86438046885d4a885a5af81e800fb67b2ab6735bd6c5061b76e994a412018b56bc137073001978007543504196c6700f82ee5e8065e4183e0692786782a86bc1361377e6336e948241061a485291d6e45062c9ae45904d048e1ea5928187a953a0569e1ea4868116f62a134135006c1cd418b91e066b6736a74e527900a8742042d16902c06e05f02f85f42f006690f12e70618c025948c1522060817801846b5db018b61bd6702a06a4007643004413b12b2a1ea5528129ac01e11a09d11982c05d03982b0d2c5c05e406650ed2e35bd12b7fd786a9cbdda418b31ba66d27d6a16b16b73f3139346a01d90c601b64d52b0449edb65528100ed955041a9eecadb6520904185ce948281431520b05aa01d8c420126b43f0a70a30cb8638045bc32dcc201b7d863a042b0067517e0629dc8cf9c69cc859849c44b521ae6395a33f90ad45ecc029948c165a889982881f82a85a85ac066f67317c062958dd2bddf402a5c4813c025c84410cb721804e80025908410bb6fd73763916d63b26b67f6f31ab16836f0ae174b7d921a04ee1cea48681 0x578819e333649cba9dae52c1a7b865a04036e50415fbfdb9429054499650c681178db43109048dca864906a1ad0ec10eca878043218c601ecfdbaa04afc3fb21e0100817126d172dc86329049ecfdb8a043b21960100b5636f15b1061cc036ea1412ea00a86520432a1960176e0e7fed94290499498c3fb29e011e3169168167db9420907f650824176cb94a07b2ff66c101c95bbdaedacc8a07e019217f976d13b0ac112dc18290819af5a71ec1665bf52d2e13e33e13e513f1b0061f44ad2ec58058858c5905946f879800ab0d2d818286b213a3306fe061a819ef5b40818703819f362a6c5e45e000aa092d418271f61391386b16ed7233b51ed1645bd2bf0cf8c6fc4a46d406ec1f5063f9ac14a1fd81ec2a41f01f4ff04e04dccb9ed0895ae1ba9c8819b7066e517f0383061a01f8c574066a96a87b058cec16f04f4af840e20096433046f444af1b422a185073212c490742878803dfb819b5066dc29dab84d8cb07cc18fc7687b27f42236b66e86ea720066a879c19a85a81615282bcdba8549044e42fc2a14c6014b44ac2271390a8653804c5508281db86549041b431cc42014aac7d863a041b3b61952411b901a944b4c8c1f9f95952486c10096545047a1e9daacaec18611730f957f1a673a541a043e81d069a1e950e811af6eb2af0019a7066a42450065f09001e1aec79018ed)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4dd002e5094100b952504032509410ea7538042e0ca75c94b042e02d168ea12e4ac12f676ca84a0407fe069901e81a71064c819385ee77c067898f115aa009653304990b842dd4c6011f4db95329041a285ed06890d9cb14cf4bbc1a89c08b0300db865042b5eb0843e626001a3f14032e1c013ea43c1c07a50ecb958057622001a225e5773066e41a3b07200cba70069f2e5a8153fb2e524101785dbc19b53a3065cc03b29d4100ca870041b005be76c066c81a3406a3a0068b42b832194e01dba86490419ccc97e01b4de2a32e5a81074071073018a018ea470472061c021611367e8524001a2666d068bdec5dce96dd0e81a5b843a0480653eb4710a7510805fb9faaddb612c12e37bb453e6972d0e81468001ec1d4b8cadc18e329984da6cb84a0405ff062f41a27a75b94b05d6a10e811f563d2a976cb84a071bae12817bf0fec65807b3ee9e81001c818ba064a01b250f486c162d2b9fed2109043b299601a6cb94a041b5f0feca5807213b4ac1a5c843a0405a27305f0062c99e019f11c19e17aa2767b062042c063a18b103f40a7631805d8c0190c4016eed9431090449ae1b652c1776a5b863a040067c832d946014ff1c3b2d960137e062f95e9ca17a019e9a7cb65a046066c831d8c6011a06e61a175a863a05ba86b94b0407396fb3ef5b301c72c066c53e1cd15d1c881968 (cond (Nat.blt j 14) 0x419e34e106af52d4036e90c100dba45042066e56dc2a81b8012a626686f96c0193265a843a0538de9cb2401284bc7a600fed93058ec1ab5064ec3ad8fdfb504b1060851481ab76ad065bc798186da65d94b0403b6990106ac536b1065cccb8192100a85120418e6065a0c4a8c76d94b04183f2819b10ed6518057f9468c8281453ceea364ac11b4ba3d92b071bb6128151a820a0568d2d7fb60824106490197e653d82b0400fa62e06aa0192e0be6327e00d291fd0415a80193e1918119019621b97fc1c1aa620186025a981968323062f019b05a677e0797400f962d06a9c192d0bd6317bf00db94305289fc8036ea041edaf98b059f0193ac6eda4a050ed0fc193d1b47f7ecbf98b041aa0a85b94b04183900a8650059f819602fb062d0197a063c17a9dd81c7fb648241019d8193406a831bb6528132b07a20183907cecfdb7a0400ed069ed895ecd2bdabc1d9efd9e4193900b954705e6227b06ac501a730b00af0e66a832c328324136ea10a415b50e4329a8cb94a043943a406217af4ab6ab4737e3069e41cc1c5abd972e128101ec57fdeb419f300ba963041a746f606b916896814e90a089029d48601062f69ee596810038c19655fb7a900db94705bc01abe063b01a706f206b8018ee0096521057dde9599c19770a50bb2eb319e55b418ab0629f6e484241dc9210907f6484241 0x56060f83d44c8196c286064d9980de1c8819ea066c92e819b406bf0186c2c18bc061f01af17380ed4b8062e0cdcec83f8c061ea972d8e813018a9062e53fd9fc3c83b4de5fa435370f05394b34af4419ab531d364ac10019695e71215e56fd0ec516320a040167077fed921904025080c15ef516420a0439c0060b41ae872f06bc59ec182906c3418350ec6e9129064b58dcdbdbe419e1066ac1af30618e996e52c1062c818720e34ae062b8cb4ea03d329b652c1061be971d0e8132c32d4f0062b803aa1d014e9060e59ce9bb65281a8ed94a071fb652810fea65804197706297abf6de8163f6e10a41eafdc7a042fcd98066f7fd0604e1060c41ae5065ac3edaf4197f66b107d8b061f4183906ab83801a370628cc88376ed94a0419c18fa6fc38013506b8d9b5fede6bb065f47d0187b06ab02f81a3506284c8019690f924197106c801ae10636e10668ccf81931481919a76ebe62c14be060b9e7c1978067a8e1845b65e0077b83d92b0441e70be0648418f9061f548c199f0e065cb83a040131066fc192f62d0bc061b84d92b04012f241abd06aed99dfd580658c3cdd6bb065f4ce0192b3018f16b5065dc7b81831061d436637020bc5d6212cc19bd1d8ac19377d6d478c012e4786626b4065d87b418306c806af01aba6667f45c19620f271ae8197c337064a8b061d1d063c2ea3652c1)) (cond (Nat.blt j 16) 0x441aa1a63e975ca84a0432a14e010bf67901c06cd9cd0697f65042411b062f1fd01af8186c06ac81b3416a4a0695a0391106bedcb01a3c06cb5be85bc3a86883b2e5a014790fb0e6061f418752803fb2d41feb94290403ae61010c2a1946010fe43f17116f015881a2256006cb9ec01b7e066b1cb01b30dc8654905cdc19a71a81f56330ec8638043ae18e0117127500706bc5ad0186206aa1bc03c91c01b2a7e4414f82e81a2a0054100076e50424117613e067f14e9c981b2a16b1754283b80c8651806ea1952417300ca863804197f5ff1a01ed005d8a06c91e981b746ae060f018b60b25ea170084f10b1ce02f54e00175241b237a506dcc2c57a45bc1aec6ab060e5bec19bd065d418e50638c2ccef5cad4dc49c19f37357314f33b9061b5b0c3f0ec418a9060a43dce95ce69bb21281005cdaa418371c1b217a306dc42bd79c19730b15357334f1061adfbdcbdca419f116d090bcebdbac18a70609d8f58ec4bce8c3d85a0c166005c9aa81838181b207a206dc02b979819720b05347344fc061b1ce1aa018367324f06f8066e81ae916c06388ee8490495fb9cb9ca019f00ecb878045c0588494ffe97218e810c3db6e108241635303c8063863632b0f12b11c06a5060cdbcc1af406bec1d819a14f70619c4a17060fc3d84cc196d2c7092dde32a63701bc819a006be9a901832075 (cond (Nat.blt j 17) 0x5af9436a066f09062e36e9d9241bad953a0419ae067f802a5cc816b70873108047fcc6948281fed420906e9750ac10018bc1f20a6507b1ca818b8060801bee067f01ba0060881bf0067f84c9ec16d01a74009532107fb64ca4100db93305aa41b761296650b8651805bf8cd1ca819a000b983005aaffb654a410d8651807fb6192410ed8718041af51240a96518056067c1ab21f654e81fed94090594a502c100db953058e12faa2e54e810a87318042a0c4201317520a0400736f7062941b6606db4c06e99e8468c6888081a610fd7777c006906ccdbd818a42de8069018b006db01ba576a068a83cc4c1bd018a277e201b6a1a20ec072060e9de83c81bb3069b019bc4721bc0ec7518046f06e0fedd72a0e810ca8518076ea0ca41518320a04006d98506dfc18dd901a246f0061f9de83b44a8fd01b2d17e062a9bb8187c778a76c94b045ec1addcdefc1b6706dd81b74066fc197d1320054312051a86d2196e52c116f286d08b08ac6c1a8cfcc3acc011b018fc065b01b627e406ec819e006d915d81a36219c19b994e50ac16296734db0e87318051911803aa1c6010ec871805bba1e994e814a1061b76e995241015bc1a2f56d601b2206106cedce419f97f506ce41b3406cf45c43ac1a3b066ad34610ec75380470e153617216f0cb9438042e43f418a506ab4187d2cf9c6d5d8c88819b3 0x1069dc0071c01cc9c0192e0c87318055876e98ca41070941af05a6dba5329042f1495ddc197706ebd4cc1a6100a9722041ae6009732105fec1901a2152506306d80fc818419e706da0193106ddc18bb17b6a316dba6d92b04ddc1a7000a9312040298c48107434bff6e994241fed950905886542c1631950b045009431205e0096437061ee59281001913e90e988681431650b041a2c27a2f2642950b05e00196606df818fa522067c93d802a5958141cea54a8101d2390658c1b7b063dd3fc19ef4f344ae48cc7f41aa9068b52064d55ec18633bb085a44ed7068fc0064d018f64f257a654920b04f94c6950281bad943a041a3b00193e06dd818f24fa066c019ea064c13b95d81a262e72a93c029d0c4166b74a653a05fb018a29653109041a33653920b05d294c68141a530a0421d04201010070b08b01928063a93995b800c84081064d41b6d4f106785ce994a812b973a962a04aa47b41a79067f4029cc841066909b0025480c1667137129068b452ba069a421d0c60100a7423050e9486812b8067c80063fc18e14bd565060b65950824100a543004c6908281067b8ad0009ecc0081bed0020699c0063987f01baa06e8c182a73472e060b1ea01bf8063881bfa068981b283e8068a04dc4f02c029c1b71787d915c03b651417b96b567113500da953056f104c1a7c441a16481a22))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4ac4a24b0038c38839019bb065f55e51380258c8c1061b99f01b6038cf818344672a26200668019e806edc1a6056828192e060911b1180cb418e8062e9cc10d83b619201060a4c8d0e01ae5865a93b050d43219520100dba65054e96b019b22ab00dc86707b3f6da81dc65329043b195201002e02e42e819b1065cd5bc7105335279066fc1bf757b068c57ddbb43090dcc9018bf7276ef368060841a3532236c062dc00b70b81819be06fd8197257a068c1bb0021d0d01066bd5b61ea58e81009632504cc4182743a27506c850c6542c11418f243a2fd43b5c19f606a896002cc196d7b9066e41bf1575069942e41a2b065c419ab65cc6a42c12c18ec063f9b9a192a4ac12c9068bd5954de590c42410e87438043fa1ce0147f0e864380518fa3f6da81db6420904c5d08281002a4a94f0668419637af066bc1be756b068ec2bdcc6482c1063d1ae83941a206bc0074312041ba0065a41c3a007531204014c40c1731950b0418e273a951a076e5442415385e006e06be01d8bf89881aee06dcd09590c02994c81068fc1880654a92b04cc81a6d56d954310904321d0e0187b954a04007b277066841bb9064d54f41a2d53106bc41bcbdc8ec1ae7069ac1c01c2e06be4398952f5af5692cdfdf2050c1b2306efed520904cb4ba00065c4193352f5b72b6652920b04184066dba3d52b04c6a48281 (cond (Nat.blt j 20) 0x61f69928103f6e90a4106bf0251da1706ab801311002990c811d2dd4841c32004b44bc1901a35071b419e95f106a9dd8d2941fce857941c28067c419ed0689c1e8f0797ed06fa4bbc1b7b312d4f8c32190e013694b506b981a705fc63a921a042bc1a2126a06bec1c5d941aaf10be85dbaf95b041830f95431904dd0032612a5b45a61e14f9004a432684f8c64d92b041b440049cc895bd932e4a810ec6438040124122123320068e819fc066f96e81bc18c18b06be06e8a14ea4ac160dd5f84b8c1b6f854a92b041a28071817901a7a73606c363873a92b041bbb47707163f06fe819e3066fd2c990e546c1f96431905cd48f002484141064981a7a36700dba63076ebe5ac100da86107b63e5ac10ed853804c00865450418fe3260c8543804fec03219501070e18a92ec19ea00dc85704422123457f5652e2ecfba5a04bbc554cb92a0404b6c54d92b057b43b150e012bdecfdb5a040066a019e606af0df76550c6413a00019f2070a819a65ae0699168819e468272051632d0019b10739c3a8b9c3b03ac90678c19a55a16562818776a506da57367060f51c0aac2f58a4036ea4c15b2067c12b419366e0feda92904182b00ed925051c803b6a10127446533200d52130418ec062f81aee18888182e32843d06ba8720246d06e436076069a0006f9c1a615b3439062cc19b943ac8eda6a048 0x4ff8d881bee77800db657050ac1b6f4f30ed954804fa418e8439521a07f5484241db521090403f65541ecbfd5b0578d932d4a81076005e41a3362f1802a589013f4063a819aa061f81a7e072d98e81b2a17e069c1ce484281439210a043a1cc2014fa00dc02a41a7a072c81a2e63606bb01b26071b41a36071f01c67068b01a32069b01c657a80664f717b63a7f43f20718d96626386640780b700edc800419a300dca670440614222296265f80e50e487cb64a0403fb2101526064f01a01c2000dac1a35518cc1afb071a01a31071dd8fc1a75072b41a2963106b9de8c1a2d071881b396ed2438588c60709cb21dbc3fb2a20133fb2e46413402ea44c143a910a040366069c01ca8068918b01afc07f705c4f6383e82210fd73a621a059f51c91d57fc1bbf13d06985a9cfd04844f0480ff0036406cc81a6e072981a2262a06b81df0d6e60874308059ec1af907c645b8f942e57ec7f91c10e9482816340f962a06bc81bbc068f97f1a901bfe43a210a05d960f298a81ba2d91b06e8b546c1fed91090594a442c1133dba65190729bb56c106fa3fb544241004f04f4ce0e070b52fd8881c2b0ed8738041a61071e419f55fd06bb41c0588ee5eec1ab376f4b10ab5f1068cc0321cc810ec8738042f4de93bc1b7300c76440463280fec7380579c7b8f9c1b217231f1fb6928161db3b6be5ac1)) (cond (Nat.blt j 22) 0x46e41ab1069cd9bdbdc19819eb0ee0625c19657735645e2435379070950ac18696a10f00f10f33818fb22746d228064c5a9d5841aad3a64630fd0fe491001a7e1b81b71b9069c9ca819419ea0ed065b955694b906af81cf667a06da86881ab066e6f60615819647725635e143437807090192a063e8e069d99b18f84a9580180f21988406e9a196a52c14610e86538043e44ada904a4e8ca006cc6d81a7b1b5069bdc9c18819e70ea065ad256606aec1cf367706d9c5fd9a449cb4b674c158fc1b6f7ab427072b81a77072f41a7106ab4f52706cdd63fe00ba9510418fc639521a05fed6127632e7f56c16246a212537f1801b01b11b206aa41a6b6676ef7819e30e668f064f5dad4f16e90b4dc41bfd067f41ab70a43297f9864a21b04193a063e01d90420106ebcfe1506482c1006b06b81a733a91ab1ad0e23ff0699da066fc183d06a959d439039439c3b618e016fe06588953d53253367a06a803c19895428063f94c402ea49414ac63f4f6e88424106ac01ce866c06cf05d03f1ba08064d9d914d56ccda81bf6063b1e801a68183bc2983b194e01dc65429041b76543a21b053e41b293f000dba550418ee20928c3401a41a61a5068fdbdd2066dc2e8193b0a43108054d52958e0c069f18e9b88d009632104192f73d52e5ac069858a54ac1aa9073859941b3516d0f50729c3b594e01 (cond (Nat.blt j 23) 0x50c959d68801ef06ad8fb01ae86b806aa849c1f44a04a81f9ad051da99cb81a2212507906e065f1ea95ed7e41bb2064c81ce156300c8742045cdad418653bf42c0fec748041b6ac7eda6a0419bb007ac1ae406a99a89ca81e419fe12107506a065e1e995dd7d430065437041af1074a5ab41b631b647a16f001ab01e91e81eb1ea06a91a801dc1cc1a01976201bb40c1ae2728067f03fde915d57cd198ea81c360604324eb0bb075571061073b1ae15c85b9a081bb8451d199801e71ea1e806abcf947a41aa30767c19fb67f072067065d4706ecc02a50c014e90737d0c02e55bdad85b180096430050c83f83fdef43f10e41aa506afc1854e41b690eda548050bc184036a5441064b5306806906aed9fd5b059b8ec41a98b01ac380006aa478c790efc1a7d67907006c43f3a3067d4fd03e96983e01abb721735065e41815d1390c0fc0cdc01de13f5141da23ee652921b041bb04e1006fc1aa71e03bd1e1281a7b73306e067cc3d81977795c81ab96776ff06a7c196d77b56c5ea43d3a1070b419330f80f97b7068b50cc1ae7073fda8c1b730fc06fa4bf47caeb65528153206eb8a3eb338075410805906482c1143ee98f486c1da65429041b7422a5631e373a641a0401ba06ac81a746706f8067067b0f9418d0d8de81c260ef06b801cf867c06db021e10a23e76ee4be001a7f3b51b71b8 0x41bb44ec7c18e62f5008ec19018b34e84a50637334a206ed4010c4101064a90dd48681169dae4ac1060f10dd886815ac06b85bc5d6e18a81008d51fdd06ce4dd01aa1062f41990dd4428101c06bec8cd0c51f5b5418ab36c411f0197b06fe5bcc1dbb072841e240679d3501cbb00b9642041bae06ec9ca832a1d20100a8744041cbe542bc1920302a10c201437210a054bc1a66db65219041a67f965219050dd4828174b653a054932a3e5ac10ec06e843f290e010eaa4cb72a06dcb646c1001aed22546f347061f4cf82a594e0146d065b01dac071c81df5066e04141cac0cb062ba12e54e814b306de5af5bad5e00222420076a81be86e257d071c01df3066d801d50c010065435041ba046a2032e59201061dc1a312b80609c182906dd41b776e7b75d92b055cc1d4842016b7068dd2b40a4b953a041821539210a041a2c001d23067c41ce806de4006b807e4fd81cf306c801af206ae01ab406af01d386b06bc07489ce01b7212f0a70a300ba923041a2b07742a06695ecd691889706f8d224a11b9dba72e7b4ac108e950a828c1db70b24351e3007d87203b21d2016e472a501be006bb81ab06ac7340a3068a04ac1fc1d019a27b05a15ff7ec069881afc074d1ae01b6e06ea04c6e97486c106ff50c898c7807f02bdce99468143a510a05946482c100806aac1f81a231266a706ba419b9))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x419ae002badcf64ac12e95ba00aa53cddc41bff081af5062b418b10711400096203058810c5882c10a40a843180402a50a87418041d01e2b073c41e74068dc1ce3079b89c41a395fa0096535047fd4c97e0afdcf01a325f776a873b92b041bf706bb58c6482c126f84b631a0505d4c2810a841080407607aa070901aa4002909ed1e41e23073a41e6c068bd8a01bfb4e50a307d77306b06c063cc1ec1cbb07999106aace0fa201db77637b973b075b01bf16b36a6283b290e0106ab0cce1cf64ac17eb0628c187d062842a1cc201070881bf006006a0075302054901a994e442c1074b84e28f2dca81070011c9f901ca0077f01ce2079941a285e965cb81bec5244a2543621b05e9de941aa90ed8748056e1cc818a4a4b762a041c3b073fc186f06befe5884241b4d862a045e00061d01aa0064899e692e14e817ab77d0db874804007426b4694bf4b5073681be706fac1b5d8db06dbc18e3648064ec3a89061c419b957a3aa0ecb6480469418fcfecb92904fe292e18e81b63d21b05c86932d8e815bb0feca4805cb59f4006cb09901b51892b81b1cf15066070b0df41841dec070a9c916fd2296062f13c41cb2078d419f80640654c1be006f9040e3a4b653a055cad97486c117d3f1009841be14ab06900b9644041b64204728061901bb637f00b98400610e486c1010ed6c802e1d0816f6 (cond (Nat.blt j 26) 0x17787681a6b63d91b0400eb2e2079a81d3007acc1a76159bd4b10064c83883a9ee94a41c3c541c66067070d81be6077d8193a63700cb98405dec1a29571069dd6881d69068b421600e60c0064e18d5de95c01afa07199e8029466fa079a18ec19b00a80a40018e50733fe065cc00e72e02be2e107af12f0c009764004025d0d41526064b060e47b40ac0ad523064d01e64074a81ead069c02f01cfc07a9cac08bc977c637201ae4569071905069c81b300738836310a1070d03b2dd20145bd4bb8fa58d08d905eb00ae9490389e89bc83b29d20142d06885100384ae8ae01eb62ac064c14883801e60074981ea9069b02e0622b15de18cc456506b801928009642505ebc29c2a03aa1d2015b05667364327704c19fe62b072f0e01fcdf9c1e81c2d001e3c074881ea5069a01e25071e81c3a3ff06af047e806c9018220639959c006decacc2f01eb1077ec1e3b074841ea40699c2cd3f42edead3e81c2d181c37601c273ec0608d92a714026194410af7f03ed7d89c1ddaf1595db01c2a531620b0418e17e306c841b3b5f70b7621805dc002af0b807ab52b41e37073f41ea00698c2bd3e42dde9d3d81c2900a7540041c324c1c2250a881f41c2a070b82c01fc1926073b81e7906ad8025949414f653a070cc19f52e076d628281cb3158881c9d9c1c2553d06c8433bb6260668edf654e815bc 0x1141cf9187f9e9c1aa1076ed3d4032a1c817a44f70ca6438053d4d30006ee81bee32944ca04b95cc1e3006fa818b2077d41c6c069981d74b965429041cf5543b21b041b20070e01b26627db54309041e2f06a947e1e841a7b076d402ea59c1267077a01be8078e11bc1df3264073c01a7e00dcb6305fb56c95b01bbb0609f2a76d6c1da9fb5b043a990e010eca96805fc41bf34ec2634ebfdb2109069936cac1c64db2b07b3f69a811f700306b880081e750040800fe2690a8743805de9fb01e2000bcc1bbb0fc4f1079ec1d6107b901aa70f353d0fb42c7eb53a071b41981c770780719c1841ae759a8040f00a965480418260cb965805d0a40a0060fd8dc5c07e81cfd7b107f06c9c19230a1072ec1d7f0a306dec02f00f94ee794e83e1fa03803854ddb065a01e78074f81ee106a903c01af8071e01c767b03c1e2a7b807199ca184647b2071e846a306c8818fa063d018f8865b92b041c670b70e15e957c0e2643910b05df81da61b007a0e900bb43d93ac1c755370f57e55340bd31ed5c9557af070fdb064f51841a350718c1e75074ec1ebe06a85067a5610ed0719c1801c7107207185806fc419650843108045ac18f40ea07f0aa00db923041afd068b40254c541075c81a380f1065f029693218e810978dde5da489028d1e004e6dc86529041971eafdc8a041d720fea74804025440c1)) (cond (Nat.blt j 28) 0x15b91f01f11039c182c0fea738056c69ee50e817b5736737001c41b4eac187b064cc1df73c1aeb3f707407587c641a04c00feca407fb190a41732733408803a994e0122007900e9c1b0e981a81a003f6e54148025908c156907da7f6e4ca415ee06a071dc9acb9cffdb6429041ce206090036e180100db86704fa01c76571064e0192887b943a0772190a41077a81b3649ce9952e4ac11f67fb00db925052e7f6e4824106307e068a5c943a9cc601725653b21b069f194e810ca6538041c637f1ca8d94b0558006c5f0dd42e590e010bc87b643a069ed90e81a8b643a041c670778403f6e141fdb832907f6190a41008643205bf43b210e0106093f6e18a41db8f96b04032e10810cb8318043dfe590824142b738621a04c61082810a731080400c1e69006070a1ca80141bf300dcb97040145981835004060c800c1c3f002070891cc006fb4cf018c190cec1e650798c5859078a01c6d06ff429d90e015a5060981c7e7ec069e01aba06ac01b20063901bfa07699bd88b41dea51fa01d280ea8438041b3906ccd406ef520ea8738043faa1e0106df43a9cc20128032a19c1ca8db6b06a3255281a64cb2b041bfedc9fb5b052a7c643a07abf71a81eafdb6a05344058cb81bf332d078d41bef06ab41e61078dd1e01dfc26d289c01df1183b6a1e0100da867044c55d818b5077e01c6f069a41d77 (cond (Nat.blt j 29) 0x100fd02e4fcc2d42dc3f02801c01fb8071076a402e58c01074c96dc197a078f98f437ae061c02ec1d1df0cfc1e3f6e54241075376076fcdd001f70b23f00b4062d978c1eb40e507ca36a190a41181d5de45ba1ae50e8172c00fb82ccfb42c43d81a41e81a96c81fb206b6386ee201b01d2d06d06e061a402e5948107388afc19a4068d219364ac1864b92b07f6e54a4152806f36e543920b041db64305607f165b943a05dc9dc400ac1ed3e607312e075076078d83072f01dc1e01e41e9dd8187e07c07d0cb843805da01f85d01fd2a428028428800a83e41eb0aa0a60ed5e07b5074071501ea4556060f01856a44b01efc06bb818aa06480196c07200cb8610403b2e101075c0ff4aa4186c1a1ed9528106cb418e90708f2dbb56c1077a0ddc1ae0fed521904ddcfec19b783b621a0403be0a13bd078a593051066687381fb23e5ac1075b0a987062f0825e8579c19a24fb00ef02841fc1e4eec1f401950cc10065427055066595f88061dd498187d063cc196166407895ef7e5950a41db7f96b041d671560650667a83f20a07fd73b521a043bca062e3f6d50a4173b541a05de56fc197a4f3001c41d4ed01e4ecc1dc18105780b764380418704ff064e81dfe07ba8fe81f7740196a07900fdb93041e7100feb9707fa590a41525ca7e96b0418e8061f818725f9073b8183049306bb93ad40b1 0x42f5cee10681003e88ec3d90d43e10d04f43842c57e41ff90b273507db018fa067b189c1ef8129102e42e91293b01ae0069f019802e190c12a506b0b2004210004edc1d7206013506b7bd0ba078818d91e800f50f713a4312380f30be0ae5f6066e41e7d063dc1dbf07da59442b45e41a21d2e4ac166b7ec07b801e6c064542bc38018210be46b0f92f8062f84a7b654a0402e994c1074018a41b79064d41c6fdb6fd5b041e343e306cb0abcf911a01a2406f010b03c43bd0ad0a83b44d189df9c2e02a17c019b3079dc196707fc02a419e307a00b9626042c07142a7f6d8ca417fa0b7068846c11903c86c418b73f600b6530041de4074081a01b74064c01eb06763af001c18c81c41d01db7003b10988b43a83a032f97e266107cf8e182cc28d7ac18a206290406c902077d13841b0284022c42612c4230e94250eb0e70aafdb92190418a20ea8708041b21126459d43a818a50ea7438042bc1fc1fe70a0076e1107ce8a00ba877059b1dcc3f29ee55281076818db9fd5b049b7f6d486412a1a64b52b0419f10f5577061dd79c02233fd0be0e23fc1250e3061f9ee0187a0ea8728041ca10ea72180439038d1982b83881d3a07cc802ea19c166407da64b92b045da1ee48681077943e03bc029cc901535068881870067a17832a3552c156fa8cb54a041ce00e52ed0e606bd818ec3792ea))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x418c1dbe062883f41c26061be96d90e8107bdc1c2f7e106294195a881e2d13a73b921a04a5bb06980007cd41f2fa73b92b041c2207091c061f9f004fd1e41981d6f1261e112d060a4f064c44c02d48a14f41f27011e44f19d11e05fc1e66065075b839c1936061d1b8dde44fc1ae0008642504021951010ae20507ac81d41928063e129d4b43d41867065f81a3a74b652a041ce7072b5dd01cfd281e2500a743405b95ced88681130001c74073a7b854a041c6ddb8f95b04047017613317717846f701d65314cc1ab70a70be064b4186b6ba13623006be5f841afb6f53c1c01e7707aac3a9d0601073803063c1afc1dfe0ed12b44013317446d27413146e175681d630bc064ac18690fa1b56b876e0f306a219f8306fa41ab5281af9194d829518d4c4afc1e6d078ec1d3b34e2e06be06e12a07aa59fdb7429041dfc009c91ad807585a9818277fb0ec0649c19231210ea074e5fb8218842010800f507d004b84b19909bd1a45c11a02dc19260ee06ce832dd4201768843920b043cc38d3f818d3074f003f6e0c10f656b06f84021908c1fb86429043d81b3906bbd5a94b149cad41d3175b843a069ee10e81841920b041ebe0eda7380490be1c1def73b641a043ec50b86538069f619681531640b041863001be406fb98fc1e3e03f6dd52417a007a901be2010e02983f8036dd941062e01de6 (cond (Nat.blt j 32) 0x41975061d43bc1ceb06307585c9040c1f250075436041c6243a0618def81dfa079d91ac700af85ed2e06fd2dc1aa57229843109057cc1da4065c81872060074f81df200a754306e97612c1079c84062941fb60bd46775a643a054e988681060f404b21754b15ee075fc1da31431d90e01061fcfcc193007a880299084173f068c41a330fec758041dec3a600ad12b55070a42576075ec04ad1701721b44ac07907689406957013d13f06806a070a01804e43f01f6c0fd0fe1281296716f717318e0b507db86b469150f348406c13b26d12b5eb077b0192e064984c01ef86310fea758043b29d60117b20e8c18b417c005b45bd2a92a46c5d076075fc4e9113c1701360f907da43e83ecb07dad20f03c1995b41cff1250f80659dbd0a097a01b2f26a061d01a01c41f27078e41c0e166012a45b05b92a04d44959b50449070c81ef462d49c075075f84e44ec5bc3e01f680f90fa281f6a0ef381d30065a81db400ba765042c01cfd0f6065942126061e0b069ac1f21070e41b9fac1c05901e375404a74a617e1a7073075f0188e064070885b41928064817a43e803a9d5010eca738041cec065929f2e1a810ea5308041dac062b297190e8117337a0059059928528059c4b43c01f600f10f2ba7e96b041f610611c94c1b01d751301322039850749c1961076adb741cf50fb0ee064f402e19481 0x54e82d18a43dc1ded062a81d6d071cc1ea94fd0a2941de9078cc1ff51a4174762075fcb2b806e8d9f4c68da41f7507fb81ee1289064bd881bb5bb84eca9209058884b1e981a1a6dc741ef84f3062854ea4868107acc18fa7fb07cfc1c7f007f02d44061fc187e831920b052ec02a0c48107bd002f8066b54ea1068107ab819fc063d418f907ce9bd01c7a013b5d8818a806dfc2d9d8401f64ee2f56ea4ec0ab6202af441eb806cd9dd01ef607af01e4186007580cbdcfd3fdd80192606df9d8404ee4ed1b16e91f54eb2f4076ec19a9062a42a97fc3b41de3062801b35076f41dbf07fadce1e62a1d8b1690f9c18fd065f5b91d8018a60600649d58032a10e0107ce17071d9cf81eba073b832a15201060f2a16e4ac1d952109058e1486810139cbb93981db5073e419a30628c1c41d6f06cbdea01838241eb506bfc1e697f0111e802994841079f81eee63a852a041d6f01394bad391b801ce6076c819a0062801b2c7a50fa076d9cbc2e9886014a142607ab418b2bad854a04c8c18b3072fb2fb61a81ed8f95b0401a52e64bf6bb076b4197b061ec1f02fc1db55ac0f516c13c063941a41d675f1074d41c3b076c41dfb07ef476650fb00a84320579c1ea86b576e4032988601caed86a07fb610a41bad843a041ebc4b7061941b3c079e018bf7e007c901c64012e8b812e47847801da7)) (cond (Nat.blt j 34) 0x488950b567816423c067b42bc4ba864290419e81ee223224222066a08b19fd9e50cc1c2222b1e1001deb53a2601fd1fb539220067ac4e130b30ad00fdcb504467518586996e4ac10a4b48e08bc1f3f13ea6ed95a0419be06e72006df818f20679019f01ff220078881ba0066908a05859d50bc89c053623c1fb1f923e33c1fc0679c4d0f0af0a97a0060d81fe907f96e9950a4106dea9d2e4ac107c841d63074d418320688da9438cfba65219041e26077f84cdd2194a81465a86b95b045ba85219041822dc85219041903b2152010658dbf5c90052d23307d066f121f3066f84ac6067b8280c74c852a072a3656c1c8ed95a043b2a1a016f56f4014a07a549dc8c7ac8b8cb81e018281270a0941fa707ae41e7f077e41df5077f5cf0036ea0c10678818e2072881b6e0b062d3c1fe007ed81c24341ef40b1074a01825074f01d3edb952190428e207eb53e1cdc021884c1dba8219046066cc193b25fd1d32a0a817f4064f1d2a14a816f8061caa32e5681fd9521905be803254fd6fa22552f5b5061bdec5fd01ef407ad81bf800a62110698f64ac13bc3ba33006be83b1d0e01013e8c846f13e5bd81de807de9cbc306fe01d2c07e981fae0fa077c019b6062d818ad077b01ca447c062cc1e3c064c92a56c402990c017a907b8c01be1bb4f72ff2204f94f86f40779819b4062d02880218c841 (cond (Nat.blt j 35) 0x4bbc02656a600aa402a1d0410098c02a59181015f5194057c00a764404023b060e4027f00b743204027d123009f0029d0c81009e82f002362a6015c4ae405701ed015bc3e4056e12b015b46d4056d23027576827356c1188ca801986ec1a2a065a0186d2330a0801ffc07fe81cf406ec9a13d57d16b0798819ee639064ec193d069d03e080dcbc4c019700065431040068884e06987f8027056a37056922f22b230063068ac2f4186a067ec5a111829670a0941ff93bb073ed774a652a05aac1d78068e1ae81e3c11cac23db890edcc819f27347350159c2ec1923dc8641905cddcec18f9065f1cd9cf4007fe41cef075f41f3306190022a56526b22856422b067d858de0be1f11e11b306889a85a905b49947064809205ec50e2065f01a6a0ecb758043cc1d6507cc426e872607ebc1ced0089958d5888a5c0bc67f16b2630b66a50b875b643a0419732346a0064c0026722656122456067d0c18fc1770a1e089c19f211a0ba169238067a07b46f5a801a220a09080eda658044f82cc2d81e2b0bc7366e47223ee1ee07ead0dc1ce95eb07cb41a65075843bc022253e53f220225602e19ec59c8d819e6728067e04078a8026422322153e53d2245c2dd9e85988f87a86e99f44f1ea018f900ea864041ba417367d7fd13d67b470065b81f2a0b26e16ff07ea01ce6001ded1ff53c1fd36253b 0x69f259681012b85e0036c7bf00dac1be1012addd003ac53300d829f2592810129ea16d92c100d91296a2e5928100d8a9ee5928100d80e8d8d804a0a8b864a040678a5b764a04037e5fa011eea2d9528100decac80478321011dea2d50e81011d5dac0331b94d92b040374874d92b040669068e0066827e0199c18b3011b5eac036e236019909b4066327a0198698ee4ac101980990036807284036707290063d072940364072a0036412b00d88fec06395f900d8210e442c1001832fed8659040060c199402f726b00182e060a00631076a406302b3018bc19e2018b90d43d402ed077a402f0077a80333077bc006099b8402ed226010beea1886410018225bd00182173100ba0aa807ff5aa00b9b6e54824100ca41e74017fc1e7501fe92f802e173a00af8b9802bd2f000af1f9002bb2e200ae832a1ce0100bf43f1d0e0100bec3e802fa067bc02f91f100be0329d0e0100bd82e9d0e0100acc9e805ed23b017b0ac802ac63600aac32a1c60100aa82a5cc60100a9d88002eb0c743180402e90a743180405e1060ac02a10ca87080402e40a743080405b9060b402e1064c007b500fed950407b36ad009e88c8027400eda95040079940372e1c100ee1e9003b76b6009c5c9403b51ae001e3f00dcb6704027100cb9640403b01b100ebc02ea18c1009a96fc03ac00ba8570402685650028e8)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x10f800b8732041a6c0a1e41ba106b901a790a4942b49e42d81bef00417d1a00bf1770fc1790b71681320fe1e206ea829ac0ee1780a1d81fec07ef9cc0298290293606a90bb6a1b656c107f0e200d9527041d81ab737467e0ae072f8488ca58f5c88017a17d0bc1740f91760b41651bf2c180186a062a0293106df428cde4c84817932c654d92b05afcda0196f0a0901f0dcc1d0293418287207fe01fba854b92b041fcdc4d0a3fc3fc3b03af2a3596c106f818e41fae06a99bfa9f2d528183b521a041ca6001ba57ac7a9069881da737837c37b006e04062841b761760b516d07c3722fa0c1ba4060a5eac1a610760a3d8db41aaf06b0a4c81e2a738652a0401740b316b1b608187f07a0f016d0ab13c06184292817112616c0a1a81fb22e106b07406c06ab4da81ca006f901efe0f80b7076f19d1be0bfc01730b216a0ef16c0aa0a7fc706dcc1e41c7d36f06b8cbdc407afc1ebd00a75440402a151010a3d428f10757a607ebc00a7f04e02a150e0106aec1c3f07eb5e92e17652c10768819a4005a85b42b03ac6bc1b7707f843a81b73069948e09e459c2dc1b81ff516b07cf41b41ab936406a988e41e3d071e4292f0799c19f906af419fd062e828653722630018b07bb012e81aef0018ae5b9012e01b6d00dd8182a00dd4182100dd01b7e0018a94ea0018a8ed6f95b0404b1067ec0367 (cond (Nat.blt j 38) 0x4ef51f81ff60c1bb81b7062081ec18a56fb0a5b0006c9c1a00144d07e01be00a0a86b4c0b62a20a5e04cc1bbc3c1da406ba46f81aae120076a8b94019504c10638029d5060106c901ea406484008d884c47d41bbd0a09c6a890b327f0a5d44c01bb9301da106b986ecea84a45f029370a4cc3f02dc1af607fc428ab7e82a01b23b82e2062f81b2306bfc192007a8c01f41a9202c8ea4b0ed9218044b81bb712713a0a39c01950d81069a830a4d02ec2d01af30e5065f81fee0a2a2e36552810a3fc9f06b8ed0aec196807da401a5102b829829661f03a50a5a870cb9218044a478cbd8183607cc42e41d3f0bd06a944c59b01bad1ac7315e0ee486810a28801291ed26d0b03f4129ee4868126606dd0f943fa9c601004987a81bb20a6d09a89904906846a02fc39c5c05fc2bc2b43b698e013f03e71a42c80c29c1b71370060e81b693e20fe5f52651b3061d0293b079e428bd07bc49fc1bf50ecb868049b01fba063955f57980246886943904845f82f048c79c1baf07fe44881bab37c06af89c41cb10a59c1e7f07a841a310a3c431a1079dd7d8021949410a4e03b81f7406ad818f10a1f0ea49e801a30e206af01caf1e537a0a4fc71a017a12006ea43e44b028b907bb42074d4182c0b806506fcc1aa72bd17d0a49c1f7306b989dc287b07cf49e4193c3a800306ec06883847903fc1ba8 0x45d45a8eecfc41be6123130301abe2620a0a903ed0059c7905a46ec4f01ab606fe41cbb06da41ea32b00a500de418c1db822c0a5f81b3607af02b4d1220c1de00075310044e41b3a06ae41935066ec1baf008a8ddc1b340ab1662aa0a5f07f41eba1be0612a40cfb41abb06ce4eaa9ed94e81064cc19b942206eb44d0016a0a5e81eb82a21621bf1641c2824104843b0192306d902079f82842802822064943fc18fe063fc00a08c3120064881b632a116e1633af06adc1f7707f86cb94a041923063f418fc003704fc6f05b01ae75fe06ed41bb9162335081e7b07dd4eb41ab5005808901bec27e07d07b063dc4c418f600913d1ba16a0f81251a906acceac00c3e0dbc1b2c0a5d0813e22206fa89f04f06e45a45d818730fa06fb019b206b917ec18e407fd0329cc60106f844b818f3063d01bb10f61231a706ac4df0006ef8622013a1b716713c3b52f406b8831601623ad3e30aad0ed01bb807ff04881ab02343bf0f5b8d943a0400b4547f8dac1b2807f064bd5984138076c84b01aa706ec81bea1200a2c9ba959cc5d5028183b641a05cf8013606efd20769c1aec1fb1351b21b006c9cf0b93b00b10a5c483681c7bc22a60a2c41aeb070c4296d06c941eab6fc063919e01bb91b873d0633828af0073671af382e02c029701fa3af0a5d04d41bbe441da606bac7804d06c42d01b2613c)) (cond (Nat.blt j 40) 0x10ecb738041c7a06e881b7313913732e06cd019a30a6d81abc07bd0293800706be47f05ac286d1aa07a130077bc98c5fc7d29ee18e81328369077e01ebc00db845041ab91ad2e5064b829350ca7518049e29d6d0ec10a78c0075077c8206bd07dc5984a01905e41c22077a81b2f1a512b23e17a42144fac1eb806fd8c8c58029e273a078e819b50a4c8cac192732806db0ca8007423d1a406fecc0a4c41ab5083bcd901ae61ee4000841761f307ac81bfa23c1a307aa01f7e12512a6af6b93b717e3c0204d18d01c8688a0a4bc1ab31b70cb9548042c5706cc46ec6881bbc06fa83e84b419ae078f04f800701a020292d06ac41bf72390c1c25062a81ae206a843f2e1e01065c4b078f07a4fb4cfc3e01ea45ad077c97840101b85f860a4ac1aaf1711ed065b85cc8dcadc28eb0a0cc3a46e01ea300cb955041da0061e0196e0a790296407eb03f50f425bf5e10b006ea81bea161001b01d2f0690680f57770eb001ac5ec30a4a01aac2ae17006bd83f84b21ae55281138079fc19aa0ac0ab17f0a0b41de912a7bf7b806dbc1929064c0006fc01a4ab05b07a45b871850c4e84ac4a8282e073804b41ea8073d82ac2a829b60a0b04a4206db8192f064a1edc1929077a0bfc5f807bd064b01de72fe17d008c05a879c1cf806bc98a4029d4d01062e86d41ea5124301bbf001941de20ab9141681e5 (cond (Nat.blt j 41) 0x10a5d9b073f81f7e0fb071b82afd00dba750429e716106e986e41c69cbed87a0428ba13452d0a7d01bae07cc807488900a4944c41b690aa9c28e50a1ec287706ddc1be10a7d42b78247c01b2752307eac5fc5b802a15001062c45d4292a065fc1a3b072d01fae068d81f3c0a6b040a6d829720ada41de807fe821a406ac418a67b00a6a80079ec1afe31a650a05eac29a801916a1721ec07ced45e60ca4318045bc02550d41caed84a041af9075c05f8055606d84287306ee4286f0a9fc4a54178134075c47076ec2923072b41aaa07e9c1a2f18296b073cd0068c6eb595281077b81f72865d92b042a2b0a6ac2aab0a69c18a8f9521090419750f3caed64a040407d430a3e0490afddd45841fb4068f41dbc068bc03c28691f400a86420428f606ce8286c06ec8488d17172d0a2d81b680a7982a780da864804296706bd81af47e800a8656043881efe0e506284196f854d92b0450a584ae9cd41d6300a5432041db413f00da545041ffd178c7eda5a042a246301a1632075c801c807396eb619281068881f640a5f8029508c10e000ca544072bb6168100306bfc4d41ce02b10a4e00081f65006886b49981f41df213328287006bf04c05b87fc224532c101dfc07b80616b1b22ea064cc19bd1c293a209f829ea00906bec4bc2aa31a0070a41f01df106cd85e45fc7f06b069c1aee0a36c28fb 0x428ec00f0a900b8653049bc1ab1c86d95b045b428e90ec86480432a1920117d0709c1fed067a36dbe56c1067800082a210032710031fb0030a107ef00101ca9004262003072840082b24001ec1f02aff7dc0a88c89980890c296b0ff0729429771f5074f41be206de06f8007a6028f2642a3007db9e0a6d01bea6ef066a4007907a06e95d682a211a8586c81ceb2242702290c293f1c2969069cc1ca31f306afc206e88286f0a7b42837068d92881e731bc06bc81be006ce42975076a4dcc00787190a8801ba41a7546c41cea0a5a01ca21f206af941f40a5a81ca40a4d01a7258296e22800b864204293d0a1ac2a790a9bc9fe8ed94a810a9a81cea07af2932d8a811e4b62d91b040073241fe12905d426b0a6a429fb1a11fe22307f9451d5ac1cf1073a4282d1880ecb54804032d51011e00a79cb087ac9981c7b0a6955ac2a690a1955b15b44b000703544429f817e220543620b0402588141543610b04025840411bb5301b407ef81ce21f756400b8644041fb900b85400429362621e6181bb10a0f81bf80a9881ab553bb52d91b06932d4a810019cb2029ef6f32a18b646c11e074b862a0400640828bc0c29fa07ce08146fc28f4071882b210a4d81bb407ed800631c41ee13706dbc1c710620ac8029350c69828f306f9c1fb50a2fc1bb3a5b864a041f360a7e00062061169ee19281238))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1266073c10a06ed0dc8f42d0283230006f0ea06d0603c283706c9830758c283b06cb469429230a6ec19a00a0841cfb06ee069c28650a1fc1ee3060ac2427401d3d00afc9cd3c41aa5003a01a8ab8d0b08029a70a4a4a8c6e86bc6fc28390b10a0bc29b906caddd47881d3b2851a50a18c287d07dcc1be427227a3a9f19528106ea41ffe0a8d81cb0ba6532905ddc8d83a99520152200190390af82af30eda6480428fa2a0073a08d44072a01caa0ca65480419fada653290419f80a8c08908a41bbd06e8c9cc00e0701ba0067dc2a2f067e01cb522222706ef01ba2272002fc1e341e6078c029a41a80a998036d94c168417e0a3d41ce323026133e067d50cc79019f60a8f41cb3c8ed64a047fc1df8001842f02bf4501fbb0a8ac92a206b901d2f0a3f43078c478c29a11a50a98c28fba7cb64a0520100b917f541c3b0a3ec6b002a191010a5e1cb429aa2a300965270440c5d61b2e5681067e51067c800b60a0c4286b06ec95e09a000b51f81fd06ec55dc99c0282cdca029a507ff47b09ac8943073946ac7b41f651fe1721710aa9c28f3da86529054d8e341c34067b819f5002c485dc9829a31ea072bc8b01ca90a3cc3fae1e0106bc36e1946410aee82aa30a88c2aa51fa009521504cc94d45d0fec3ae552010aacc1a2bfeb91090429aa06ece18ae46c1002ace1bb079910c85f41d6a (cond (Nat.blt j 44) 0x41be50a0c0b8c9b49947981d26073b81d3227d27f00feba4041ce50698c1ce1241a64c8eb65a0723ad9281201cff77f1f608296b077f42ae106fc81bf306fc0a07098d2792a00ac941c32389b801290aaa030a0d8ea43210c60122e070909dca0ac8c012750307be01c2312d06fc29d6e12c100d482942a003a995010ea543804bd01d300a5e850abf82aa8272c7ea64a06952e4ac13bf0aae1d72e128100c0ff0a433826e0abf81ff206f9c1be50709f1fea16810709c9d1d3218a81003242a550e010022e300507900a65450400c3d9dac008bd40082a2e001a99082baa0a0f48b028650a7941b377a1073c46bc1ce926e0a4b51808b41fa51b21b0068b09981a2b001e03cc1d980a1801b2f3019a9075b0282a0a19029e406cd86b8292c201cfe0a79872bf0a9e89b4a889f42a76224073c0606cac192b47a227438521a049801ae80abcd0e084281a3cb82a06e0b646c1001cc3b81c4190283b06ca870759c283f0a6fc19a40a095306cc46a429270c2268073ac1cff06ef08c08d41ee7060bc6010a9307580007106f0ec0910a0e41b28141d650a0f41b2f1a70a495de4a941cfb06688ac82c240a48c99c1cf14291bc4383e623e3c2d428330688c6b0d068901e2706d91007aac2a6b36c1f2001c01b900a0e01b27101d640a0f01b2e1a60a491de0a901cfa06684ac42c232e5082922 0x47e82afc070b41c2e29607184b2b47e17be003983a41c45901b82a69009643104a8c2a2c0a8a1fc419f907ae029a4078d81c2b070b01c3b070fcaac28f82b2069e81a7e2212202b542b069fc29a20a5e81d685000b80670e40e706f16206c33327a078941bfa06ab428652a22f8102a277f0067e01eb70a68c1e35070a81c2b070a01c3a070f82bfa0a3dcac41d3d2201ff0ad9c1c6a0a6842979081a79072e4ad10a81a7e0759d30039858019f7069e41aa3776074a01ce273c862a042eca9000b506406b0e213f06c067078881aaa27f06fdc28622773302fe0a1d828742030aea07f02941d6c074c029b60a4e819363c1cf2078c82af60709c1c370a3d1f1e8747d1ca8ec65a041cf72ae001882cc4f04f419c1a828742752f42ae078801aa806fd428600a5d05102a3a0a790297a0a5d81d2e1f80b81c1c76073887c82af4070941c26069fe172d9281070e01cb306a8803b21501069ddedcc7b42aa01f0660b013906406713a0bd2722f12ab0a5c40372a1c12f80a1b8031951410a1bc1dfb06a8c1bf00a0ecb0b300a8654041cbc1ec069e4fe4ffc1cae073aa9d6d92c1069c803b195010abb01bfd06ff81cf47b10b1bf72150a41070c03f214e0110a8a14ee4ac17ab0ecb858041a77004c02b35070e01c36dc862190400a44da59b12e2ff074ec29a52eb0a59402d95141077c01a78)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x43f8dcc8f82b2832b0a6f01c7f3bc2f2006884946842aa70602e20613737c28b96cbd02079d41979075cc3a029b94640769c1cbb002b46842a42b9406068bccdc9e0a2e01d42a6a0a2f82b38071a41c6a071e41c7d0a4d850a88029e236822a2a80a12360adf01fc73e3a8ed95a041f41d310a6dcbccbc01d39669eafdc5a041a290acf9fea9f150e81002a45f44802a84882a66071981c79071941c750acd0db9a0a2d01c5c590241d722ef336076b81974075b803b2e54106b8838aa32d9681fec92090429b146222f854c92b041d7e7c1a9fd41a2354cb62a049db62109042a188601003d41fc5d02885d43e83b2992010a2c53f43b8032a1841a7c864a05fa01bec069e01ce943443a7e7072899cddc41cab0aca41c3a070ec7ec1c6e0a7c55d02067f02b77071e81c780e7003d81fae1b64ac1071fd53218a817ec7eb005b85b41ec3ccd1cb80cfcb0a2942a370a2accd08ac032e55010a6901c7d00eca74050b90d01d713ae2e4072948842b23070d01c35071901c68103981ce30c7d5f95d32e4a810a7a9f9c2b6656d7e8067d41c7a005a83bcac8ae41aa50adbc1c72071c01c73002a32074f850059c3b41d45a02a6d18aa02a310a2941cedcaed95a0438832950e012210a6f41a7d5680a69c1e390abf41c2e066070f8ab801641650720a5f088c29a43262b742742d075a8e9c1c7e 0x10a88c19b95e4069e3b2fe5ac106be028f81274a3004f459478058da2fa3ab3b1302cb307af41eb30a69c2a21069d89d828f70cb851804a0aa101dea542a3408c84c981fb00a0881aa9003ac5848ac19f60a2ec1fed0ae8c1aa8a5cb83a04196c067c801611bc13913f20286358bd8e9c1eaf0a7f4de09d01a720a3cc70a70eda758041eb80a3e0036e18c12741e000ca752041fe807ea91dcbee9d364ac1067c02b3d53fc7ed84a041ef0006d42a3d0a7bc1cef27100388f0740adb01c7d071f81d24241af708a8ca9429ee0c6ccbdc01b4381cce941cac061c0beceb823ed0c2baf004e0380dc429ec0a7d09b89d41909a01f3c1a80aba06b000bd0bf3ac076fc02e9d5412770aa982c41ba706c077d81ce0281ce100ca734041ee10ca3108068ed48681002c86b42e42e02e84c073600ad93fa550a41073ec1c75071d0df42bf5269a7cb84a049d729fa56c1a7cb85a049b01ca1061955b018ef2f00a4f8be48c8f888f82ba4077c81b7f072e29ed50e812a4072e02b63064bc1eb92352340aa8400b41a70663780a9c060a6881d78102b3e071bc1c70071b41c7f0728f1fb656817bb0898c3b0293b07bec01a40b21a536206b9c1abd074a9f075e848018098029fc0a52f40aea81cad0662e90068c69030aaa4188b8c2a6d0a1dc1e6b0ae8c1abc075e5375c864a041ae5461074a01d7e) (cond (Nat.blt j 48) 0x4db800c4c81b7d003381e220033cba80082cbf00212f075c400828f40081c32888068cc0affc2bb70aed41efd06dac1cf8073f0d80d9c1aaa36f07bcc1daf07dd48b819f7076de972d928106be81da806d94ddc2d4017b17d10812b1fe1a11a328fe01d6f07590c941dab0a8fc1a365a5008543204acc1d41d6c0a3c01efa0fe0aec8293a0aa82972e12815fe067e81af7374069d80202b7e0083a40073a80063720053720043730030adf0008f8001f30fe1741203e406d0b09944910aea81cbb072f080b0f0ac0af4ad82930073ac18af33a07a0a6a29d324ac107d9c2bed13806fa121f40828e107c8c1ad6a17e801741f10fe18aec292e48f88ab8f072e41ce90a6981f66137441da2401a42ba827a2a6072dc0329d5c106a0b08c1de95324ac10ed33600ecb5406a3b2d681061a4cf4186806f007b03e4a072d41cb40ae8cb0660ab0a88c20a9ac2a2d2be07391933333e3e642e2752a1005a05c05b83e0ea02a2a242ba20b4941cb40653250aa102a242a62ad2b31e92a032d0b807c00cb856054ea18a81073e42af2073e1ebc016b1e816d0f5241df91f600fecb70429fe141cb0072bc2b7e181842bfd2b75c2924072fd45e932efeb9209052b8399f0da5438041cf400dca57041861060fc186000580274bf4eb8e06acc013f1651671e20dc2fc3ad3b30a9a49d01def2b207ad428ff 0x10020c8a100748000ca))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 6 9 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,false)],[(1110,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d084210804013b07421080401360a3210804013408321080401320732108040000004f0403fb7101004cc03fb6d01004c403fb6c01004bc03b6e901002cc03b2e901002c40372e801002bc032ea581002b4032ea08100600ea98404010032a61010000000fc100ca9800400a400cba740400a200cba720400a700d98750400a500b98750400a300a98710400b500ed9650400b300dc9670400b100db9670400af00db9620400ad00da9670400c03b6194100d0a900d98610402c02e6194100900a9861040680325d94101800a97650401002a1d94100000003c106800987650403c02e6144101000b97550403802e5d441002bc0321d4c1002b402e1d441002ac02a1d4c1002a402a1d4410029d8009875504008a002915009875304006700d965704006500d965504006300d9653040068009765404010032e910100000017c100cba42040180261d1c10040098745040000001f040261d0c101300d96430403802d9500100c00a65420402802595101008009654204018025950010043801d951010000002fc12c01d950810000002bc100d96330401801d94d810040076526040000002f0401d9490101600a4321040500250c84101200843230404001d0c8c100e0074321040300190c84100a00543210401801d0848100418010c84c100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x1005883b725e01009d03b6e5e01004f83b721e01009c03b6e1e01007d032ea1e01009b03b6e5601007c032ea1601009a03fb6d201004c83b729201009903b6e9201007a03f2e9201007983b2e9201008f83b6e5201004a03b721201008e83b6e1201006f832ea1201004dc32a61201008d03b6dd201006e032e9d201006d832e99201006d032e95201007a4329d5201007a03b595201007983b1952010079032d9520100788329952010078032595201006f82e595201006f02a595201006e832195201006e02e195201006d82a195201006d06f831d95201006c86f02dd95201006c06e829d95201007c03b6e8e01005d03b2e8e01007b03b6e4e01007a83b6e0e01005b832ea0e01007983b6dce01005a832e9ce01005a032e98e01007803b6d0e010059032e90e01002f42a610e01005e06881d950e01004f832e9c601004f032e8c601002d42a60c601005e81d94c601005ac1d90c601005d81d948601006a432d086010069c32908601006942a5086010068c32108601006842a108601005fc29d08601005f425d08601005ec21d08601002170005e04d81d90860100216f005d44d819508601005c02a4c8601005b82e0c8601005b02a0c8601005a829cc8601005a021cc8601004a84d01d950201004c81d94c2010048c1d90c201004b81d948201004b01d944201004fc29084201 0x1d9843290403a7b9843290403a5db743290403a3d9743290403a1c97432904037fb97432904037d32b987432904037bdc64329040379db64329040377da64329040375337d964329040373b9643290403711b9fd5432904036f1b7ed5432904036d1b5fb5432904036b1b3db543290403691b1da543290403671afba543290403651add9543290403631ab2ba98543290400a9dcb96190400bfdba96190400a5dcb95190400bbdba95190401a1db5431904007fdcb921904007ddcb62190402f5ed962190400b1ba9621904032c2bd98752190402efd965219040073dcb96090400a9dba960904006fdcb95090400a5dba950904027ddb97509040069dcb65090402e1ed965090401b3fed54090401b1063dcb5409040161ba543090407f72e4824101ddcb6209040073ba962090406772d4824100bb09f661d4824100abf65948241008c661948241011dcb6109040067ba961090402a7d96510904027198731090402772c8424100a876588424100af83fb6ea01009883fb2ea01009806983b72ea0100ae03fb6e60100ad83fb6e201006803b72a20100ac83b6ea201008d83f2ea201008d03b2ea201005e03b72620100aa83b6e6201006a43faa62010069c3b6a6201006943b2a62010068c8a032ea620100a803fb6de01005a83b729e01009f03b6e9e01008803f2e9e01007f83b2e9e01)) (cond (Nat.blt j 4) 0x1427650a0404a1217650a0404b6432650b0402fc431520b0402fa435210a0402befecb7690402befeca7690402bcfdba7690404241f2dcb9759040422dca9759040420226dba97590404a11ecdcb875904047fdba875904047d42efd9875904047b42ced9875904047942adb987590401e2fdcb65904043afed96590401bedcb96590401f4dba96590401badcb86590401b8dcb96290401eedba96290401b4dcb86290402781b2dcb7629040278dba76290403adba876290403ab3f2d9876290401aadcb95290401e0dba95290403b8db97529040439dc87529040437db87529040435ba875290404333e4d9875290404313e2b98752904017adcb65290403f2fd965290403f0ed965290401acba96529040370d98652904036eb9865290401a6dba942904016cdcb74290401a2ba974290403aed9874290403acb9874290402a3fed64290402a1fdb642904027f160dcb642904027ddba642904027b3b6fd964290402793b4ed96429040277dc96429040275db9642904027316cba96429040271ba8642904026f32ed986429040166dba9329040164ba97329040370d98732904036eb987329040264fed6329040262322b986329040263db9532904008df002603b4365987532904023eed6532904023cdb6532904023a373d9653290403afdca43290403addba43290403abba843290403a9 (cond (Nat.blt j 5) 0x1879653a04057a879643a040471b64ed2b0405e8430543ed2b0405a8d96e52b0405a6965db2b0404695a4964db2b0405e0643db2b040326cb7d52b040463b64d52b04046157c964d52b04043ea63d52b04043c578963d52b0405b4943d52b040439a64cb2b0405b0a43cb2b0405ae3f6543cb2b0405a9875c92b04053183cba2a04042f64cb52a04042d64ca52a0405a1875b92b0405a2a43b92b0405a0843b92b04057e743b92b0402fca96b62b04057aa43b62b040578843b62b040576743b62b0403fba64b52b0403f9964b52b040570a43b52b04056e743b52b04056c643b52b04056a43b952a04056843b852a04056643b752a040564743a52b04056243a952a04056043a852a04053e43a752a0405394ea875962b0404a0865962b0404e6873962b040536843962b040534743962b0404e0874952b0403b7476864952b0404bc873952b0403b2472863952b04052a843952b040528439652a040526438652a0404ed524437652a0404e4962d51b0404e2965d21b0404e0963d21b04027ca92b61b0404a8987b21b040360543b21b0404f487a421a0404f273a421a040469852961b04043747e876951b0404eb47c875921b04047a873921b040430863921b040476879521a0404e4474879421a0404e2839421a0404e0739421a0404a9437651a040435852960b04046a873950b0404a3 0x166787edb6a04052ea7ec96a04066387ec96a04052aa7ec86a040524c7eb86a04066fa97db6b04063ba87db6b0406396a0987db6b040669a97cb6b040635a87cb6b04063367a987cb6b040631a87c96b04066f62f87cba6a0404f6a7cb96a04062b87cb96a04062987ca96a0404f0a7cb86a04063743ea97b96b040623a87b96b04067cd96fe5b040438ba9fd5b040678d96fb5b0406b187fed5a0406af87fdb5a040430ba9ed5b040628c97ed5b040626a97ed5b0406a7c87ed5b0406a5636987ed5b0406a7c9edb5a0406a5a9edb5a0406a367f87edb5a04067d87ec95a04067b62c987db5b040679b87d95b0403e2cb9d65b0403f8ba9d65b0403becb8d65b0403bccb7d65b0405ecb97d65b0405eaa97d65b04066bc87d65b040669b87d65b040667a87d65b0406655f6987d65b0405e0a97cb5b040661a87cb5b04063f5f0987cb5b04063da87c95b04063b5ec987c65b0405e363987cba5a04063787ca95a040635a87b95b0405b03b6a97b65b040631a87b65b04062f5e0987b65b0403b0ba9d54b0405bc987d54b0405eb374cbd654a0405e9cad654a0405e7bad654a0405e5a9d654a0405b2987b64b0403a2a97b54b0405ae987b54b0405bd37ea9b654a0405bba8b654a0405b9a7b654a0405b797b654a0405b587a654a0405b35a2879654a0405a0987d63b040370a9b743a04057c))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100ed9550549c036ea4416f200da657051cd6bd3fccd907a367762f0633d7d55bc02ea158172b0cd9c79dd2594a8163d00f9dc52453a87a964a058ec842dd354ac10cb7438072ffb5e81cb7fe5b055d74e52b047b6e35d0e81118fc06780762108060ea58a8147c013c4ca02a5d0e017352a343e32f3bb413e14b8cad16d8a802a10c810a84318046dc9e57b92b0cdd9b98a82a590e01ed52109056431650b06e1354ac1ba4d52b0578c32e10e012b1cbfd98a072ffb62810b73108043a2df610e81fe521090761394ac1013854f54953bc5d8bf1be5342f2eea3552c15fc243fb66201bad984a0432469c9a4db7b654824163501a98f909d4dac957c849653a04ca82a10c20123b437520a0404b84fc2909ae9f552c15f37664e52f253316c3e763f4b94f533e1660a87438049bcfb8ec4d0a8731804183b5948241ed6521904c5d48281437521a04290c4201012bd4ac591b9d09d2d4bc03f2e62014f26364b04ec00ed655072e7b56c15d3a7b954a043f2dd2010fa743804f840765caedb9a040763caedb8a040761caedb7a04073fc9edb7a04073da9edb7a04073bc8edb7a040564ec7fd6b040566a7fed6a04067b87fed6a040560cb7ed6b040560ca7ed6b04053eba7ed6b0406a5c97ed6b040671c87ed6b040729a9edb6a040727c8edb6a040725a8edb6a040723532a7edb6a040721 (cond (Nat.blt j 8) 0x428f6e5cca413ca012a978565a53f43264ccf8ef0cb83ea5d201a9fed6a043c03adf8c32d0c20172d0feba48041d43bc1cc1e43c52a4182e3265a70a27730076430053998bb6e994a415a75f53beb4d983a041e870ea0a9731804ee3b65cca41622b8d974a0612994e810b843080402f90730e70843108042a0c42010608612a5ce81eba8329057e805af115e41d15cdebc8a88a18cd9ccf88bd0bf0bc802a5d001ba7d65b057f405780deb07848e42e1d0e01015b8e941fd1088dc1c9ab80419f41802bcf982b5a0fed978055b0e8c1f55c8ed446ac0b7694974d52b04e985d0590281985bbc1e41eb6e588641010f9e85385bd15bcea83fae62015681f74b60bcb96ed5b0432e592014ae0a8643804b136ea1d241383faea201170015896c8d00ba865072bfb5a814270ca643804007e44b0a07764b653e5643f162428025948c1db9652904ee44d6a32e5a810ca954804321d0e01cafed9a061ea552810fca8780402480773bc075cbfed9a054d0dac1954e97d07f4e8d9d03e1d0e0124021d0d01db97429042e832e5ce0107d07e33907521080481ca01d994b8d95f5366f8390d91f06ed991edd094d00d652504ef01e81ed7b47d87f0df19b41e021d0c201087431807b65d0a41365335333620ed621090421cc420100a983005ce588681839621a06e365ce810b8310804053e73a 0x50354f11001f18adb9d80770eb4a24c186c5337330618d473556f55ad52d12d81861101b81902c41d0c42010ff53a56606900a874205765801b911ad4c1cc0183e73256c061ea92e54e810ca4318040290c4817292c5dc029d0cc1a7c964a0599402e9cd810f406887b954a0448c3fb29e0100b8732059aea2e5928100ca844053d32bb66281017edfada8c29d0c601714d93c4b18c34e3d05f8452001a97e5ad41831fed652905fa1481c81c894f002a590816a10b74a04a2060b5fc4183c00a974205cc03b61d20167d06281c00dcb95050dd1ac18164eb4c3aa1d201eafd98a043fa9d2012a1ee54e8100db8720432e1d20100dcb87072fb66281dc87329057a43b21d201ecfd98a040653c1bc1ce1ffa54f486c1284d029cc42012fda73ed2b0559ffb484241539210a04087a653a06ea1cca41797a000b4127d953109046ec6b69ee54e815e90ca731807b2ff66c11642406f406195ed1a0ca9648059d4182b0cb954804e00b965104e43e5e712c1a44b05e50ff0e873180772594a411a016e0ec9648043fb2a201fdb652907b3f6e681012c56c83b1d34d953d0266c43b07107906701970d9018380eb5ab3e25b13fa32c3342090f80f90fb0d2eeeb65d2810fb0f93853c4077016a4f81a3f83321873625c1f4ca83dc1ec2843e43d818360e95af3ea7342450760cb98380432e5d201)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1b93d21b0406ad0e652233a7b106481567d40772926214183ffdb962904036d94c157907c749653a04cf43a06e83a48f4967801aa43888f9c953f8cd9eb418fc459e4c0dadda856ad5a86e42f08f0aa08a99dc40e0dca9629041e451d59400e06773f43f00e51b70ba2f42a622800db651053d42f41dc8ec8e59f19d055630e5dc973290432a5d2011e10ec9748042e42ec00ea0c97318051e87d99fc3fb26201ecfdbaa0404af00cb96504f993b06b4ba8067c0b54f13297a0063bc400dba95051d92b8bd038cfa0f901b02e86ac2e51e8566f019e82cded93bcc9ddf818ed00ba9630486bb6b76bd4744ac0e13be3e60b80a75208041ac2d9ba32e7b5ac10eb068002bd9d9da1689ec9be81a018765664e76e8067385061f1ae1ad1ae82f03fc3d429061e70a311de84c018e974a653a076e9cca416e4019cd6c418797af6f74e46b576557f00ba94705ad83ec3c42803fb292010f94b06af5617614e4061bc187c57513b41a941f002ea11c1a8b953a042e10c6015666c32a152010ca8318076ea14a41318520a04073b5750796ed0628de959061c8407a0e807b0f24b86776611a61fe56b56363f12316007d133a8c964a043b2a1e0101df18b9e896061bdba94d9cd83b92dd2e418647385720628001508041691c12901e43062e018b6087420805d90312e17e281bd9e19b863c1c8713b 0x1fe96529041983af2a3a5ac15747a701bf04d41854060e029020a24f752f5214614690a522f0ef23116a76c5f046717073e0600ed0a601bec18375700a3062e418135ff481fdddcac1bc49061e8ab8d0f1dc9731905ce594681276fdb65190579b6d948641081b84d40397e2e5cc4241973b21b04d2296ec23107256112c1aa0a46b43e5004b0a76f6e306198182f56860b5f76d4f08985857a43b6a12010eca84804ca09f83896ff2a7b5ac11fa73c01bbc4a0a91dac1dc1cc182b564062b541d7cca8802a1d1010e41e526b1250645bc0bf1f8ca8ed6b0510ec9848054e53c49844907fc1f08869325ce81016d048dae9ca0182653f3c01d0c4815ed254e0ce0cd0cd8db9b851482fc78018680619864e0db9731905998bdcc0a973080401d4c0014311f0636256653d21b043a806e406c243179a4b973a053d07e10a07d805ac7fe5313315371c01d4c481009731304242517f1f362c1f53e701afc3e1adc19dec57ac18f966d62f4f062a5bb4ac10ef0cb9848043edbe569079cb30d1f20e23d001af03d5eb97a018f67f80670645313697e0176064bc18c185ab1f0ed599a98b0f85052b32b3273296b40ecb9880448c2a1d06010ca8748042a1d02011e857ffecb629072dbb4ac10f5060d4da43d3b2a58a41749531a05d254c281063531620b054d8842811e6749310a042d6932e4e81) (cond (Nat.blt j 12) 0x11e7109edcc6482c17256f14640db87480458458858d6adcb0194598006a7e9062842a81f4e6677731ee060dd9c44ddedd8d59a49e86cc91300c02a1d0015b37b44db7a2018b02a01ecc661063ac187f0687e75b66676657711ec633060d59bc4d5ed46c473280ab1300ac27866376f063cd9a478818f566b1775b40076312043f2d9201488fc5bc4f03fb1920100ba87705677d43e0ef6a911d248428101e9dcb46a068c0175a4c963a0693194e814bdc65ed2b044f80061d1d7bc6ac5ab060a99905a01f419720c5a46dc5d85a878569dcc09d4bb5695cb89ac5b09b469818f816d6320ed984804b985b81885bc1b439c06fe16f6c18f81297a635c99dd018727ba5a90ed974805894186d1bd07a0609d9844a94b15815d05a6a2e5d28100b96420418f322a189a10ca92d94e810700f467c5a1973d21b044dc3b2d9201135cb9ed2b040061a937b257f5a1073066632261d97310905bad5e212e5ce8184c973a05dcddc55c95c0498a12812b6f10018e416372a06198f7ae064a83ec9f4036195c17fb6350fb77b0096525055e55ec1b41818b0187f0ae16e5611b11a7208edb98c5d88281572dba752904025880c1063e9abc036a148142100dca87043f95a04803b21ce016e812201c85fcd8b429c6a83ae5920117f061dd5c55cd7c08d45b97d17c85add88591da84b803fae5414fe0af 0x43b290e0100cd018ef3b4409c8b060bd081e9de8c03b2e541ecbfd6b047885dc9521907f59486410a9520804edc057c739521a07f5884241b95d62b04000b6525042c8457701ed50c25d2d8ac10b01bd5751bedb62109043b25ce0126300c917e08b002e594c11b25f11b92bf3373351b87781ba1b6327019a819b700b964305ab98d58cd8a4794cd4abc8b03a1d0e0177533233e3201b32bc6263241b51b701d9999c6dd656b062e81932060810065f8197c5ef2260776f21b216f6ba09aa878c18b82ad22a23156d36333533733b23b76077276e5bd1ac1e41b47fc2ef10ae0183c2854ff1868c0097a0601d91df06d4d12416e7ee062e1ff88907ed6ec197a6b8065f05b41930386c1bc01d545692b02322ab22f73e36133323976c1b21e22ed7fa0ca743804ad418391dce9886814fbca6ed2b045f807781b125cf818b47fa5eb17517306212016a7ea1f76ec415951d5b881aa10e486c10087436048cc32a522f065a4ced595d985ec6f01c53dc183473a651a0405273377f6535743921b05cbc59829d44201437510a05f841b09f1d844f007387f2062b0192400dcb970468c691d1ee6e30685e063f1c5f5d8c180cd16f89f9d2d94e812a20ecb748056e16905b50dd8868116b009621305183fb24864101cc418a5060ed9d42b82859b41b9fb56f16e920097435059999a818f07761f1)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x418b1062b418b33c0372d9c1136dc652190418a74ae47a4784b046e7770a94308042a1c82013347ff532dc94319055cc187000c9840045ac4f088dd9d6d82e1482011049431f70781b0ec8fd6b05fac043942f1ff008f321f54ac1435fed5219041ccfe01883fb2120100ea8de03aa5d2010080a00b5064e58b88ec4007652104cc02c6e594864176b061fc066763d7f200407c0b132576b66653e5e87f162a00b9625076e48424163a0a5235008bc1932079076063e82b978cc949b0a881e0abcaa57ccddcacc1d0187a061d8f065dca17722c19f9918c5b04801b879d79449cdac325d0e016740ca9738043f0aced97486c1c96ed2b047dc022a4360a9064b57b1890b98f068f99b1ab041221e246a062d5775aba5d62b07fb588641010d4562f100064a4bf098d7a8607006d06f06b061c4db8a989e418f123fb2a5a4143311ef179d8b4b850e5482812432a50e01665017a10d85ac880000cba8004de90d18d801ff27242b27f76e0eca54805f8c19210680652f406706306194186907d5b22782a23663e4067fc18e906599ecc3b2a0e017ba13d5bd2b9009742307725d0a41068bf72a4ca416c9d4fec9fd6b04a5af0c9e06c5627f275a8b973a045a5ecc0066c44e50d729f596c142a283b29ce017b000a94300402a5cc01fecb969050e5886811e9300063cf72948641210e94828142c (cond (Nat.blt j 15) 0x101d80ac17068ac19b30615242ff6e86ea12f66421ad8c0cb9638050c42817e58b49eee57b4ac1c8eb96a0418fa6ebba86529049cc32a18e0123b23f01ce819ad6d3f85a81833061dc7441a25069bdeb4be5dd44a58f81d8c42011f72194a410ec863804fd58943a9d0e010773a700b9525040060ccb553e01a697a70669cbcc99c187b061f50a08cdaa80060c86061c0a0689944f7069a1e9819a62f276e122637063d018f2206c1aa4e908c8196a00a743404187b0ecb878049ac9919f7721d0a41738621a04594027e14f4f20698de8419a1069948d8bb4182b38ed1088032e1c016a322c003060cd0a0197f353c1ad019f700fdb95047909c07f0bb0006184b4ee068fddf4197d6b64fe7b52e90f92ea0e01e7061bc18390686ba4e22f7063ac18e77a95ea06087f6c8424100db65504ef0ee86a95cb2b043aa552012ebeafdb9a043faa1e01003b2a5a013f81bb0fec878040065cc2e81882062ec4c0b81b06195ce40142203061a81a290018168866680609400c9b5f0ec065c18196579066bc182806090da18bc4f889c6c418b006290aa08942985942909a800819e900183200dba9304182d0669006c196c0b30b0069a83a15f42f9cc99859060f8984ae4aada6f71a70e51a066b17e179001a287f72685da0b2064cc1aa20e7065ad30097623055cd5dc49d5d438cd8801d48081 0x5ee85b9a8c187c07227f2b30604773f027e781b9d06580ae76ea18a4107000bb424c1f95841ab27f0067c0cf176f5362063a0cfc1ab42a57257b842510313a07d3ee780481f55801ab17ef067bcced66f43610639ccf9c91c981a3900ca8700440fb2bf66c127e07a35b2c07790818ba068d8f07a53d06ab9fb019ec3384dbc4cf81981c01a6472116867d06126a2792b02be2e133a065064e82e818999c18c02e829eec18b9068d41e54f01aad7eb067accdd26f033d0638c1bc1aaf2a072006ae9da1e9c2e190e0132e00ba86706ea3b5ac12f20feba78041929089949d0cd4ae402e307453706aa1f9819e633235bacce018be06a06aa89ef2bae5a811bdfeb9529045a8b954a0402bf062c01a2c07053306a91f8819e232e25b9ccd018ba06606a989ddbddbe4c949c4ad09bc22731ba6fd064c007e306f53206a8df8419e132d21b98ccc18b97f913d2390ca8438048e90e14868101f801b14bc1aa07be066f8ca856e3330062d819f90627f66f36f57a60679821484201670722237066ec52357addba742907729d0a4126c2fe062a49a0ab407819ba06852b7f27a206290466d066e029d0c2017a9a7b964a040061ac18a16c1a2f065528069e5edc19b71746ec6ee77f133668060f4b14ed498c197b1214c18ad6fc27e27b061849e10f032e1ce01db86529058b940648c28ea1ae4ac1)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x11b8294c40063ac1923068069069a402ea54c100a954204197500b954204cc419361b21d9f4e062d019b4063983b2d5201065fe8ee54a81a3b752a0418ad518c03b2552011b013d529fd652090407c18e20602f63b0068e8cac19301ac390a4dc019be5634ffa4b952a0418ed3d018c9ca010c8b067e1694b80186c00ba87605d2194a81a86b95b04032d36a3a04f94eb303d0061932c3a9068cdfdd9c018a7065d4183327d6a22e40f000ba8510692e14a81632066d40554329062d8f88e981a320b90f12f21358ac1121460279325065c54c018633fe66c0018b6327512067b8bfc19241a006ac81aac065e01972062901aec6f7067899acff45d0288029d0c812b563c76e00ca8740419b0063fbf6548241dc9520904036548c1d952109072bf662812e387c954a07fb54824106894edc3f290e0115bcf6e18864107ca4c862a04bc321bb56c10aa0292e18a814a0dc8621904aed19418a42be00206c8c008186e0019f70a556806ae5cb1fdc908fd419bb11cf0aec501e8c29159c1ab87f6067d8d89d6fb3681c9d086418ee141e81a6e1726a706b6f906f4753640e40ff065919c418a9ee18e810019f40a25651b15c187a06ad9fd0d81b6f9366063b01b9ef05c1a9419b806c07007243f2bb1b706a0730658840041419f30a15641b0581879681ab57f333f6f8365063ac036ea141729 0x1061c5ba84064876d948241067b819e80638818f872f6773019322f633d09a8da9461694a04419b43e0675064f118c3980065ac2c42c0e91ba018ff067b4df0bd4cf17801a615a40638419ef006520304018840410648c1a032d0c601068a91f1486582c1f65210906d3654a816a4ed9f65b041a2822e3615bd843961b05180193384b952a042f01a600029c29818f50678c6a47d435b656e0ecb438059ec00649c29029418f3066fc19e3065d47c419759484241ea9fd6b045f829d486010b9521804cce9fb25681071001fd1cc1b01a3936a06c902e5d0e010c1b2b5a110192c064a0d99ca4806e42474b952a04007c065a919418978c18418ea001ecdb81b2857e06ac0192536b3a94a6ca7ed5b04c941c0ff0eb9cf72bb65e810018fa07707607836b46c363065a07901a7a069c8fa1091b4019ea201a44066461067d81b2557b573064981922ba7d95b06e9358ac106616233e4a13660018f7075368074065947841a774693e560d0679c506650d806061e446ac6320638c19b13018f52b93200c19e9063fe0e9d4a813a20018f5073366072069d419e583b752a05aa418e0066b8cf419621be83b952a0418903e1009521304187462d1c18f02b42fb537061a94a584281fed6109041976065c18a41a685710a2750cd19d0dc842812b7b72d61b06932dca81001a818b80669019a616c165) (cond (Nat.blt j 19) 0x166e06bade929f2e4e81719320a06e4f54ac100032a1c810ca87380432a1c60112f17b72576da84b52b041ae3241aada7b943a0723b6528167c01a3e706eddc95eddb35bf47b10a29d2d4ac1974b52b052eea3b65e81231066e55c03aa10e01078b94d52b05ed2a32e52813be0133e00ed065b4450606c8819773bd7a247c0dec0ee72dbb56c1064a83892d01aa622c420074018c91b41aa90103bd0ea443064e01a286314b33fa22606ddde854946f59065c81a205ef62b5f122a065e0032a5d011e73740a92b41f33b9005c4196a3bb0e80e706dbdbfd9064d81a26064c1bbc6905dd72019fe067f1794192e6ad34035948c10bd19de12e818e5068d419750659dcc89b81f8ad8bfdbb11e12b12d50dd84281063fec6109041ae5079972c61b068ee5ca810019643b516b0e20e16f9064c01a204c192a6e917e4579cbe4db4ab428819f8064a1a9d7ac1974171dc65209056f8ee4b84afd3a87adb98bf0ec43fb28e014efa8cb74a051c12912b5c06afc1ce8f25ca81db972190401650bc6f3064a819fa3419246e31782d794196e5a557d3b4001bad062c41b730019740ba0734ae3ff2019ea065e07e83f29d20100ca744043b29d201061d5bb81a69064941bbc067d772a58241ca9fd6b05cc81d4f8c1a21064fe8ee14a815b716b2b64ad00196d0b33a60b206c1314a737e0668c1aff715 0x1cafeb6a040067fc1bb94a60c9643805290192e4a3caeb98a07adbf56c11a1c8eb64a041cc1aff001ab00ae06cb10ece5b73a3067e02bc28494ee00d5425044e5bb1ba0b06c941b21070b1ab99d1de0182a08698193730182c0656a21c19f906806d3ea3ee007bc036e5541a96db5b0725b6d6c10ca963804f894e4f94006aa429d0d01b250a807a00cb765053996bcdec406bf9a9c182307095dc402d50941759e819f106eac1941c5af81b7806bcea72d92810028c1d02901d9d993889e54e97d888c036d48c1072069002841bec1e442e13b066ec1c82881d01bc5009865105a85db41c1dbc1af85234e90bd06ae9984036a5d417ea06e065cd5204bdee819a32a9d354ac14bd278537533067b08001f50a84dc1ac187a0708c19b707e07042306c065c5312d066844a5206df402ea5c4166fa87b64b05f981af1009743204021d0c817b40610cb9438041ab22720d2dd4c54b419e600feca40404b667ba8b743a05ab01af51c1a7f0678662dd0e81984b52b041ab506ca4c61082817af0a93108064edc868101fa1b39081e8032e4c601431319420a04006c1263f9066981b4fc9b0fc6a700cb65504196f0658c193f7e864186806fc5e4b406fa1cd92070e01ae306afc2a5c8601a87b54b058e98c058819b57e8b97d52b0432e5c6014701cea0e929f2e528149de5dd53a82a1c420172c))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x100ba9570419aa06006a901a60061ac18fb065915f87c559419a006dd03b003f59541ecafd5b053f0187becafd6b0403295101067a14d93c83290c201643950b04006be41af70f5071943983d83a19075070535181be406a841a7d068e51fc1c3e0619018f453e0e5061d8213610bbc8c87a98a01b6d413dc04a11ae00dba750419eb1a357553206d9c063d4f26f1530ca6ed5b0419714eb008c91f46a83c01c600705f93e506b814a83843c438c18c68003b6954163626f0bf44d108958f97885f87dc8b29f25528142b2050eda8780400ec1a60bd06cd03b4197631b841ba4068e1ebf6e548241001c2722000db85505f5b857c068d41ae30648aa1b6d6c11eb0039c8a81bff07f4e9063c81971638ca9ed5b047f1d0ea9648057e019652220c86438056cc00e317b5ec3b80b40e40b662a2630b3301b2b5664e32b95fc5ea62e63646d0fec838076d48424106df549e0f258a81066912bd7cd5c400bf17946c16f0e00b2081b375620a707099798ae51a4480017806cf02f81ae246b00ba76505cf82f8565798ec85b42b82c18908f42b46067dd5a81b2500d521305dfc1d1ac41b7406cc01a28fd52109050d023f83f55ea0638806e7068982b578cebd8848e81c3700b952305e91dfb25bb56c1067c95941aa8ca7e54b045e87d05064dc18be4b14ab0cb6438046892d1b87ae7f56c14b8 (cond (Nat.blt j 22) 0x56e48062f83b03b8928b5fc301ab134e001ab61fc16206ed858c4d49a98d418ab06a98f7c2a818255e5723fdb650904187c0e906dec1c2600fdb530403fad5c100fdb5504a43a4c1ab006a12f06e9b72a59641062f1d069fc1af506afc1aa96641260ebfecb6590418b75a506fc82896c839edd394ac1fdb74290403b2dd815f20ec7438041aa6c74d52b07abf71e81004d47bc187e069e44d84a01c6b06cb55f8306ea48f58a0036d95c1441f03f5fdc1ab65b7519b401331ed06cac4d04982069fc306eacca43eda99001226522b064cc013106ebc4c84901c6757a072b81b2919d12206de4197f726064a02b41a2b066ec19b906fa526e46a8670b952109049941a7a4a47630a80ec8438051a55ed5b52e01aa776443d67eca8d64b0613254a8106dfc012c604b43fc1bf5061cffb2e564132538743f72c1824211445bc0ee06ff8006cb84a9612b0fd061c4c90d190f85071e81b819295ac066b9000fd9550511ed5234ad066a40729081a745b9063fc18234ac06f808f5cec01c8e93e81928001a7a2697274220629c1f4ff019b019bec1a72004946fc4983e0186c2ff061e0fec40c1b7d2fb0ed678fdb52090402667240bb07a066b4012263b0f306da848c3d41afafdb9659056c92958d1e91cd148402d484c1ba87429048d01bb7001b22069c83f83fc3c4a06194be002e9d1410ee 0x41af90e3018bce89b95a955ed4e001ab17c06fcc6b05f81f03ac186e6ee5b1006a89901fc1afc0667a50650b617b06fc86ac1ce7071881c2207b061cc186f1c1aae0ab0ea73d06af8b803884801af47f10605361222b1533068a95f99ec44b82e400ca86707abf6da817eb1801a7a87c54b056a01ae8ca9db5b04006ea06901c2206b806945d41bec070f01d41bfc0748c186f061a41e41af60600a877f7c2c03a04801825060a5de4d941af03aa6d127d06891efc19a90ea6438055dc3803a42a4bcc1d4d06fd4687cb54a06a32d5281a4cb52a043b21c6014ad061f8017e77317f00cb951056201ae5437674244d41a6bcb9fd5b04ad83aa1ce01062d3abf2da810ea7308041976a7b643a040241ad0ec9fd5b041abea8ec96a044e4580006fc83c1da41ae0065ec18f35e05b242e00cb98405ff128585e487cb64a06a32d928106bd41be3142dcab96fd5b06132d4a81ecfb98a041800c84d52b056edeecfdb8a04006af81ab6071c1198ea96cb5b0418e806b8508ceecbfd5b069f2d92810ad7a0001aba2a92206c1ab8491883082f419819f006306ac84b9cec1bbe005947fc4d85984e1d984d41bbd5ae12d6f4069a401641fe062b41aa8070a5906ad81c04d41bac16513706ee09b18dd10611470ac1818275e70ec72506df84061fc3060c44d212594a815ac1a006fe59a018ae0a9)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x4bd41db46e00ba799c17b57074c04b5106598c066f85133ec7fd5b042d5d32d4a810a406ccd2943b2dce01723065a41935146007a48347a86f1b070f5a66c076c0f8c2903d46e98a03dc1bf9ecfdb7a04036e5d4106cac02e5cc810af6ff739652a042bc196400dca7506a32e5e8106c9401e218193b1e31b5501c364d6b019336650ee1b30748d88bfb2dd64106ca51ec3b2e0e016f916c00b983204193e0718e0e594a81006f41b3106be55a89dc6f86c0f2e56b00aa1ae0709470fd070c4e16506fdc2c81b2f0e94b7101b7506cfc1b2906c84699e81899b882881ab1063e0306cadc9aa7b2de8126c066b459c006bdc1b2f1bb341c2f06c9ddf82c01b2d1bc1ae2e36ae0a81ac0708c50fb06cf4691891b801aaf063d92d41aff06dcc0372e4c12c5881bf463d074841d7a9ff56c1eafdb7a043f858d7dc01b726f2711b81aa241c2b204fc1bf13ad63a0ac23f37806fbcec41c81b290e31a8071b41c6b5fda4b652a041d0206c89588591abc1aba76906e76706c810e8a10026d06bc57ec1c6b1a813d57f064998998e01b273bb064b842612e58a81064cd1b81e5aec1af643807884a962a04026a5f80719869693258a81196801af96e00a7009a819a7061cc1afc0e6006bc99c9a41a82901b210bb1b01a206b185dca901ab306bcdd8819c1af974a962a0445f4dc96219042066901870 0x1268060322071069095f01869067941bf013e5ea336066f4bc81cba5b9064cc9edae4007006eedf3212675c1d34084f57a4ae8bc59a4a941cbf001d17ccc80999707078bf81b568d506db87072b8d18bd86859a01cbe66674a652a05d2a54a8177172f1742f11a307481aaa0f298a81dba62190402fb64e8d206c06b0685ee43b2a5964106da0bb0187f061f4187b2c1c7467e073a0c072e19b9ce994a8135cea54a8100a7423076e9946411776ac073b81c74250e988681064b804cdf0bd018579cb065069c41a33fed650905b97fb594641077b403698cc1076ecb9c1ce987a963a041c6a6746a2ba6d52b07fb544241072f1989cea58a816a1064999910b80616fcb070a88892dd5dc009e6710026818e10022e958b00306fd800c1ab700306ae0010d0f800336c664002075e4036a38c2e2548a16d513c1d7c00da653041bf37f47a406ffc1bfd060a07dc1daf070fc19ae06bcc1abd071fc8c81bef062e818e8fed6209076e94824113b271665625633632b74d62b050e9486815a82706be2313bf162072fd0e884281061b6e8b586c1006075f4018d84036e99c100c06dfc02c1cfa00c155880341b7400c06dd402c1b7600a06eec0241c28008070cc01c1cec006073b40141b6600ba9770400c1b6400ba9750401ee3311ef1e11bf081d627731be637007b46f81c351ee1e00f97c1c61) (cond (Nat.blt j 26) 0x106b6347e306cc01ab73ed1ed3b1002a029c280abc2842d460b61a71b51b61b776c373063f81ca11786ae00a652305d3294a817ea27d074941a2e6eb06cb5a9c3b190e0106aafb3ee9a81004070c800c1c67002075dc00ba242cce07d0ae074942c02801fd8d100ac0b110dbd6ec506a9818a80f8066d01a2862d074fc79c37201fb06dfc1b2b1ec2761ad17f620087b86bcdada858ac1b27002e42b42d02bc1e826ff06ca835e35b413f126002b02a42bc2e02c4c07b63218e0aa0b324f2802ea1d4100a87120419b05b70f4074ec78c18a462917d06890d892e41cf53746f21e81e95fcb84ed2b043fae1e011ed1f15be12e67467f06c859d401086f10051c32e18e0100407e065a000c19610020659000ccd01f86c000c1f849c0089e17f400a26240a507b06f33132f0680a10aa07e441bff5ab2ccd81878067d01b7f072fd05b4246b4c90c841d35074bdaf41aaa2b6baed98a056ddd2a18a8133f327008621307aff66281770dba8219043fb1ce0173ca82a04007907d0700785fc076216b095a3061c019ec06fdc193a09bf01b676e8060d8d816c0007907807c06f06f889b97ec1dc1d81939064cc75ab21688186f067ac02a1cc8106fd4b80cec1920072fccf81ca52a05ae2e96be060d01870072e41b6506bc41aa47bacb8ed6b072ffa6281332e96fd5b041aeacae964a0400725f5 0x100210b07400431bec6fd5b040101b7c0046403299441003341c1cdc0081bc18f7002075bc00c7384b00086065880083f511ad002149239001a41f03d860fd064c42f4fc41d7ab96d52b042fc00860e623000e9c30fa0660e10f3201e41dad7350bd873a52b05af5585ffc0083d01a6e0030f22bc002074cc00ec3a40e31c3ccbccd901cba4ae0040ba1b200706100eca84040143d003b29d010030f26210020b8473003a01c3637c0bb308101cba2b200ba96506e994824133a072c87a0037959706624506f9c1d27101fffb2a564122484a952a041d730038cdd82b530ae06f901d24068f5981fbc18f76bc2220c1d7400dd43882b120ad0760c1be3068f01d2363f7ee063d9aec8861d294ac1075c8040ae43802fc2a82ecdcd9982c81801d1ae01b7306cf4187e464062e8aa4025945816b86e66e52e15fd2ac19e8c5072a07f81be41f7075d07066c4801990e2b70ea0600be0bd0a80b93710e6782c003fb54c1201c5ad5fece808887068dc1b6c062dca99ad9b91b8caff23ae5e810729418ac1f4460439521a050e5842812ea06efc1d6f439210a0419ab83ca92a0401c2d15)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 6 9 13 <;> decide
    · revert c6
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,false)],[(1110,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100000013c100fedc404013d00fedb404013b00edba404013900edba20400a400dcba00400a200cba860400a000cba840400b600fa9840400b400ea9840400b200ca98404007800cba740400bd00fd9650400bb00ed9650400b900dc9670400b700db9670400b500da967040242cc0366184100700a98610405802a5d84100400a8761040000000f041a80261d94100184032e950100b00a98510400ec00b87550400ea00b87510400e800a87530400e600a87510400e4700261d5410024000e1640261d4c1001dc036595c1001d403659541001cc036594c10029c02dd940100294029d95010028c029d940100284025d950100000017c100cba440405c02a611810040098747040000001f040261d14101f00d9647040740365914101b00d96430400a10087545040700359514101a00d65430406001d950410000000fc100a9832040064007653604006200765320403c01950dc100d00654350402c01950cc100400d962504000000af04036588c1004006542504000000bf04019508c1001940210c8410018c01d0c841001840190c84101f0054325040740150c8c101b005432104058021d45c10000000bc1007651204048025084010100074212040380190850100c0064212040280190840100800542120401880043213040100108408100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x49e83b6e9e01007943f2e9e010078c3b2e9e01004d83b721e01009c83b6e1e01006f432ea1e01009b83fb6da01009b03b6e9a01006dc3b2e9a01009a03fb6d601009983b6e9601006c43b2e9601006bc32ea1601006b432e9d601008f83b6d9601006a432e99601008903b1d9601008883a9d960100880329d9601008d03fb6d201008c83b6e9201005f43f2e9201005ec3b2e9201008b03b6e5201008a83b6e1201008a03b6dd201005cc32e9d201008903b6d5201005bc32e95201008803b6e8e01005ac3b2e8e01002f83b720e01007e83b6e0e010059432e9ce010058c32e94e01006f831d94e01006f02dd94e01006e829d94e01007b83b6d0e01004e432e90e01004dc32e9ca01004d432e9c601006c029d94601004c432e8c601006b01d94c601006a81d948601006ec32d08601006e432908601006dc32508601006d42e508601006cc2a508601006c432108601006bc2a108601006b429d08601006ac21d08601006a4319086010069c2d90860100694299086010068c21908601006841d908601005fc2d508601005f425508601005ec21508601005e41d508601005c829cc8601005c021cc8601005b81d8c8601005b0294c8601005a81d4c8601004e81d944201005ac29084201005a41d0842010059c190842010059415084201004f828c84201004f020c84201004e81cc84201 0x100ada6194ca4100ea7fb50ca4100e9c3c772d0ca4100e976e90ca4100e8ff650ca4100e87b650ca4100dff7250ca4100df76e50ca4100dec3f6ea50ca4100de77210ca4100ddf6e10ca4100dd6ea10ca4100dccba261d0ca4100dc7f990ca4100dbff590ca4100db7b590ca4100dacc836590ca4100da76d50ca4100d9f6550ca4100d949fe6150ca4100d8cd821d50ca4100d84befd950ca4100cfcbe79950ca4100cf4bdf5950ca4100cecbd6d950ca4100bbbfb658641002e76ea58641002df6ea5064100ba3b6590641001ef72d8864100b93f658864100b8bb658864100b83fb658241001cf72e58241002a76ea5824100aebf6590241008bc9e261d90241009dae61cc24100bf09d261d4c24100acb6594c2410019772d8824100abbf658824100ab3b658824100aab6590824100ab75950824100aaed950824100bbf650c824100bb4a9d950c824100a83b6584241009fb65944241007ca61944241009ff59504241007ba618c4241009ed950c4241009dcb2109040272d9621090402bc0fedba80402270fecba804022517a0edcba80402b60fedb980401760fedc880402b20fedb880401720edca880402ae0edba880401f90fcba880401f70ecba8804016a0edc9880402a60edb9880402290eda9880402270eca9880402251ed0cba98804027e0fedb7804013e0edca78040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x50cbb661d641012e10c37261d641012d90bb6e61d641011b3fb659241007ff72e59241008d76ea59241007ef72e19241007e772dd9241007df72e55241008b76ea55241007cf72e15241007c772dd524100f8bf65d524100f836e5d524100ef888eea5d5241011f3b21d5241011eb721d5241011e36e1d5241011daea1d5241011d0fb3e61d5241011c8fab661d5241011c0fa3261d5241011b8f9ae61d5241010a7fb5952410109f6e99524101095083f65952410108cffbb6595241010876e59524100fff7219524100ff6ea19524100fecdb36619524100fd3fb658a410069f72e58a41006f76ea58a410068f72e18a410068772e54a41006df6ea54a41010c3721d4a41010b8e9ba61d4a41005e772d94a4100f8bf6594a41005d772e50a41006af6ea50a41005c772e10a4100deb661d0a4100de2e61d0a41005af72d90a4100ed3f6590a4100ecbb6590a4100c9cdc261d90a410058f72d50a41005e6ea550a4100cbf66150a4100cb6e6150a4100fb8d9a61d50a4100ea7f9950a4100e9ff5950a4100e97b5950a4100e8f71950a4100e87ed950a4100dff6d950a4100df72d950a4100def69950a4100de4dd365950a4100ddcba261950a41004f76ea4ca4100dbbf658ca4100db3b658ca4100b84caa61d8ca4100bb76614ca4100baee614ca4100eb0c9261d4ca4100d8b6594ca41 0x1cb5d62b0405f1943d62b0405ef543d62b0405a2965d42b04053983cba2a04036ba95b62b040369a94b62b0405e5a43b62b0405e3843b62b0405e1743b62b0405bf843b52b04033fa96b42b0405bb43b852a0405b943a962a0405b743a952a0405b543a752a0405b0528875962b040526874962b0404e9854962b040522873962b0404e5853962b0405a9843962b0405a7743962b0405a5543962b0404af4f8876942b04057e4f6875942b0404f4873942b0404b7853942b040530965d21b040533654d21b04052c963d21b0404ea987b21b04057165b421a04056f87a421a04056d73a421a0404e2874961b0404a5853961b0404a3852961b0405644bc875921b040470865921b04047d854921b0404b6873921b04046a863921b040477853921b0404b0879631a040473859631a0404ac879531a0404aa879431a0404a8879621a0404a6879521a04052d4a4879421a04052b659421a040529839421a040527739421a040525539421a040522758431a040521520758421a0404ff658421a0404fd538421a0404f6658321a0404b5543621b0404f7536421a04046c873960b04042f852960b040468879620a0404ab543620b0404a9541620b0404a7543610b0404a5546210a040233fdcb969040269feba969040267fdba969040420265dba97590404bedba87590404bc434fd987590404ba) (cond (Nat.blt j 6) 0x40726caedb8a0404a5ba9fd6b0404a3ba9ed6b040720caedb6a0406fea9edb6a0406fc5fed8edb6a0406fac8edb6a0406f8a8edb6a0406f6a7edb6a0406f45ff87edb6a04062da97db6b0405fba87cb6b0405f9662987cb6b0406395f787cba6a0405f587cb96a040624d97f65b0406e263a987f65b040620d97e65b0406bed87e65b0406bca87e65b0406becaedb5a0406bcc8edb5a0406baa8edb5a0406b487ed95a0406b287ed65a0403fdcb8d95b0406aeb87d95b0403f9cb9d65b04042fba9d65b0403f5cb8d65b0403f3cb7d65b0405e4b97d65b0405e2a97d65b0406a0c87d65b04067eb87d65b04067ca87d65b04067a5f2987d65b040678a87c65b0406765ee987c65b0405e567487cba5a04067287cb95a04067087ca95a04066e87cb65a04066c87ca65a04066a87c965a0405a83eda97b65b040666a87b65b0406645bc987b65b04066287b965a04066087a965a04063e875ed4b0403a9cb9d64b0403bfba9d64b0403a5cbd954a040636875cb4b040634875c94b0405a387cba4a0405ed65ca84a04062e875b94b0405e9a65b94b04062a875b64b040628875a94b04062657e875964b0403a9ba9d63b040622875b43b040620578875963b04052d576876943b0405fc574875943b040572879653a040570879643a04056e879543a0405f4758643a0405aad96e92b04033d 0x107b87a543a041e54fc052e3646a74f24fc56631788d42c7257231a472b63212c1207722c02ea1cc116967a3710cb87180418c7e89e21ea5528163fed6210904892d4f58ac1b54d62b0402950c0100ba5330432d50e016b10149002ea51414e7556dc02a50c814206f76ff06b57c00a974005bc59d9be05dd895d9402590c8172a53000a87420402ea114106842a00a84320432dd0e011f272c4a446e1c1d50c2010754318050d884281843921b07b64842410174e44f843027ab7d854a041d0c42010640a85318076e14ca41ed853290432e15201280325412cd2f54edad9a8d4bd4cce061503b402e9914100ba74505ae16857956f4029d0c811b672a36e7283f833a1b83b4162dba73290432e1d20147243c1741660a75408041832ffa6281cbfed8a049d49ece427fe921090429032d0c20156d361ce810a731080488406ee0a965380582ad137012a8a998812992914c13a12d03f2e620127d543fb662012f41970b965380420024c4c9acccf8ee89884f0300ed5bf4fecfdceac1dc70a753180475aa246c86a08018c89dcbeca8c4bd6f4db46a6e9f596c1ba8d65b042a150e0100a754404fd56941c468eeb65d2810a87438046ac043a424531620b048d4290c420100b958a1ab803659401ed6532904036551c15ba3aa12c00ad42b56bcfb4cfcdac29d50e01cb9ed6b069ee59681))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x43e950e01dba54290405a80e957200dba9105c995ad5d56a5c80da42e41e8707100da653046905e03bd7a9bed8f98b81b81bd57b44b815ca53f8fa802ea184127b27327f6b907b5b559e18bc4cb59cc1f032dcc2012ca302fb2e3f9ac138f00f6fb45ec12d13894d1eb95c15981b06801d42d03ac1a81ad8a8d92eb66128147b3b70e25a31bd5b10ebba8d64b059b82b83bc9d89b89e9cea58a810a9621805acaeb6552810b73208041cedf610e81b84d62b0432e10e01cbfd98a042cb67f99681d84e62b07f9884241014e019c34aebad854a05ed42d158428828c2902b405360a4702ed8a9b9cea15d197a23b64e40a96518042c46b568402a1c4810ba2e0541e8aa032dd46011c796dd7652c13f046ced9420904bcc7b47ad45908281359d82a144201316420a050c8ac0052d07b4c2c9af97c4dfd03ad1a500a873205de12e8d0722a60cb7318055dc2c42c8a8d3bc2a14d55a5da19ac1b801d50d010754108059876e150a413e60a964180490064103050c5882c14f50753108049d2df614e810cb853807b6150a41077019d19c8fa8ef81882a590e01063014a13f84138341b028c02e9d18100b874204322666c00db5ac0fac2a58ec1dc6b4c8c0241a13e94894904d04c81fd7b96f842a200a871004aa8c871a059fc06ac7a6291fee9358ac11a82626360b8731804884029508c1 0x10eca8780461a64e50f84a9f2e16810fd4cc5446c207e07d4ba07312037c0fa0fb00187d529061c01fc02e589410fe07f0f837a0f9001b96f41ec1e8016a32e5681477011dc962190568c1dc6b2a2e59681a7c965a058ec032a15010730600feca7804062e4ee26a63e00dba85052ec01d50c811320c75438053b418627a469dd028d94584199d21764d2d54cbed98a06ebb662810cb8658071fae9681db86429043b1d0e0125ce46db96219055d01a019c195474ca82a041836ea08641438210a04008621080449dd0a864380405fd4bd23962d07500ba855040295094100a85220402150841dba842904183c0085321076ea0ca411614a06a000a85320552a58a81060918c0395cf772950a414a10fa4e34b5060a9db0036ea5415b4372bb662814803b295010ec54380470f833100a8430042bc200257346d0ad0b300d3cc403b590e01db96209042a8043f648424154cb92a04a0032a196010ca8438076ea18a41438621a0400feca58043b290e01ecbfd9b0432e59601a4cb92a076e590a41db9210904280bf3590c424107a017a83e510fb3e21ba6bc4fa47847246246c1231ea32d96811432a596011f2cafed9a043f2a1e0100c0f63bd6b71b54f55e546d0f4467cbfed6a04780fc10f032150e0100c86540723fb5a810fc8738048d10d95c9bc6a7fb5a8112b00fa954043fae9601) (cond (Nat.blt j 10) 0x122e067a3b852a057c17883b2152012b721486413802b553d5f51fe00186a0fb6b25dfed25818c280b903842bc3d98883d43fb21e012eb0638d067353f4f52ed6e10a50764f10a80aa1e800cb874076e1886415bb1b43002e9d0810ca74380429d0c20100ca874042ec3fb28e010888d7b088407e3c8ed65a047c47fd7890d4842811b8a3c852a076e14864101a903b53903b6612014e72bf6b30b21d40a00726657b7062d7fb5886415301dfac0372a5c11eddca742905d2a18a8106c071ca8ed6b0485b80715c00e667d52b06385f98036ea4c14bc00eda95052fcadc3b6a1e0100dca8705aa41b46e42a06816ed6cc9ec9dc9d478c02a151010ca8548042a10c6010a657e0c1b469c6b469568869068c41e6a7cb84a05f067014885ed6d89d818b85646e667e63a56e1bd1e51bb1e01e40a74318057e55ffb3f662810ec87480406704fe07f4363f41e70d9e83b2e62011e84b1002dc18264fc3f2174062952c8aa99f818934ae3cc0c02e19501101a01b800b85438044b93d4188066a0b30794ae30d3818a12a667a7849c02ea15c11b40e11b36032950e01061942bb2bae568112db96ed2b0590f486c1fed21090403e70629c02150d0152e0085423041c41a81f000a97f866006f4a400a965404f8c2a550e01db95429053ac58c6d018a152d061d09e59b510098651051f0186c 0x100ca866044bc5929f2e1a8112501cc94d018e8770063e5dd9dc8ea058428803b21d01777101886060b43b2192015b0ba8642905401989ef8f0745b21714b476cb94a049d18bceb4072c76c66013b7418285ac17206e16f3b4a7cb96a04329d4e0100182d37f533065f9fa41861061c9d95cfdccdbfdbbcf143f41802c54b55d41c5f57b0b80621019317e77b906a0ea75380595818245626b20a86538041a85949941b00578061bc036ea0c10ad4e32d4dcded8e54bda9d7dc29d4c201060c0eb36ea192414f10a86218054dc865290505797989c67690a764380403aa1d015a31dfdc3fa99601a6ec84a040dba754904dc58bd4949303fa9d6017f6eafd98a076e990a4100ea864043a990e0100193d7af0ea7518069fb21a81000219084146f7ed7abdba76490401381c2a1946010eb86580476a33f15f3302a8a469b84ed2b0400628c19600a75218054d9fb8d817f818e14f40af17a22a401e43b2196010ec87380485b83683707f46784b600c86450696e18e815ecdc863290696e10e81516320a054ec29d4420143e01f94cdd7d4029d4d0122746666adc8642904c55082810b86438047ed48dce1886810018b253b5b746133b2220048dae818237d3e81813f8bd8184189ba9a0e9568781ad9f02dc2a18a9fd1fb8bd02a4bb0825cf1b91a803b2e1e01232dba74290419ee3259681)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1456b55a4183500a9732056d83b660e01062ad5fd0848009843104513917c1ba11ee8ff98814894821ea54e810c87318040303016e9898b994b000c7894946b807a4066a818ae062c8fe8197b5ae1b36a86a03f81337b4176245f06d0a0ca853804b538621a053914887807a46ac6f832a18e01863b92b05d72a12816730ec753804182a30077d3f36b1065d169c6b019a56fd3fd4256a167f72d6793f13eb12c7ad7ab16fdba8549045d01e86b03fae9e011b70ca851807aff66281db8652904865c062a13e93d868c685972a0e8175ca83a046cc90fec758076e10c641c7eb86a0450c764380418665f6003190c601119e99e0ef31bae12810fec658040658431a040210c481061ec32a0c601518320a045d007681b1061b15c84fcef99f0193f0658d9d03b43b818b1063f818fc7a87a6444f03c15b02e49b402e9d1c166158e063b818217f77b106816a0ad0bd5eb0f6177060fd3b46a03fb29a01a6cb84a04ab19b5b958d4f9418716f500d94330697210e81639c86ed4b0697218e8113650c42416fc4ba0a76318041f98a41f401a706188ed01935061d8abc014c4001943d21b041ec3e52e3213b4ac101ce8183e063c1de04b94f832e1ce01062882f82fc3b6a16010e0063fddf1de0eb99b15881a418340615b86e20ca64380439820793bf13a07827e17507a07c2750032190e01 0x16f907847d2be01ff0196507022b08180ec90e18d007fb47172f22a0609c3ac3b21c601061815a99c11b8182a1ee281a202bb07d076310804199d72e528172000b9425041c48f94dc3b218e010cb8638058bc2063bd5ec3cc3bc046a23a1efa8cb96a05d6a1928101dc51c51e42d5bcc19210e586cb94a0418ec12800ec864054a43b190e0123564cb92a0407ec063c1189c8019e3171064d45b07ec33d1b1bb9bb1ba02b50d01d90c60113b0bb22e060c42fc07ea23316f065a418ee4600678c036991c1063a56f41a3e062a418e7068a47e019660629c18753290054312044ac18c19a90669d1eb690c4241fed420905dc0036d95c1d953109041878422cb5ed4b0418bfdb53109076e9082414f10e8731805887cb53a049c04bd4bc88880b301ef819e4063a018ec066d47b5ac9ac06dcfe9fb8032a1c0126e1b112d52ddb8632904263c2221ff22001eec7a81a2a062d42e42a18c6010064310049c01e88db94209047ec32e50e01007fc18ba5f6063b9de17e82b81bc2f0186e063fca5e01ad42c066b41a2b061d818b86819bc0639018e02418740c75318049d9aa5a9dd72e12813f07e42651a865491af02a1486011bd1be1078c6945898cff65082416782690a963180401ed1ec0671b90ae318420a0418a9739007dd7b818b2062c01a23061b818e67705f20a60670b4063df729d5241) (cond (Nat.blt j 14) 0x12e02c183d73706ab03067909b91e4797fb594a412653ee0018752be24183b1fa067d1ccc18b906aa81ab9006532105c881aab07363006900ba96105fadeecfada8c1c7fb58ca414644b24ea065062c018a2068a0eec18ec3ce56a141bcc658828100a931204192cbad643a04cbcdd8a56936500adc03fb64c106c53d1cd8d7567542960b05733b0e85438061e908281432e8fd95a043fa1c20100a0874318050b81824448a402ae621675069f180628c19fb3ae062fc02a5d081063b02e4032ea0010feca880418720614641e05380604a443406a99cc8c8c210c4201743961b0501bf34cbc18f433f52828321d0e010e874380421d0c201465425439610a06e9758ac1fed6109050e948681952d61b04052732d4a1531954d62b04698a9b23b656810018f8562564caed94a04ca154e187b943a040739621a054e5886814429c027763e34888a42c5ba0cb87080402c1a63009642505bac19744f10a962080519818be060e863a2a4b962a06a2e592811f7063b018f6176cad984a0612e58a814fc2ae009b87e44635fed620907fb590a414252a41a1063c53e4aa8aac009b885a40060849a9985994698196a1a15bd064e419250648df8d8ad1dc3e47e02e849c1d418b9062a41d81b161852641710653b546943d47563372176b6774a1069b15dcb8994e486c10873108061e994e810019f4 0x1060a92903ad799ab0b8c3b65d2010be0e05e3063ec18333e10a70a6062a40063a8ccc3a579002a550810659c036e954106098bddab9e3c75e000db95107b67d96c10b90a40649018f60a5069f0ef04066e02a88e866741c38c006394cb81afc0e42f46ab07906f6cb00fed6505bd02dddd12f12d82881922063d0b0a3069e96f329f996c1237156f4ee432e55201066d0299d2a54a8166fb95d62b042f40062fcca01a4bb856ef4b70cb9718052c01c82f56b8cb8a84a893a08b82a82a42ec8f5c65882816290c87108040062ecc901941bc2e96adda5decba81a24112f52cd2b529432e5d2015b207d5a8066a909b29f596c12ab2e9263423063a53d4ebc35b34e53292292320018b80b706bbc2b8f2e767e396a1de19d1fe8186476a328341d818e80774f4436ca9ed6b043faea2010ca97280432a5ce0150753a00954320419bb0ca943804025cc8417277756270ca9318042c8c650828101cd89c92eb23ae56811fd0018ac2f50ab57c7ee3f773a2a142373e060e0aed9c8032e61013bc06b8828432e592010cb983805da41abe6672613f7321577262066f759484241309b29f2e56810cb951804032e5501271277009651204e80bc432a1c60123d00d6515057bbae7f5ac100d6211072bfad68123cb54ed2b0402605236e70a873180402a1cd01839521a04c5d082810a83108040)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x17e53215670b9065a50e4037215c110ed08435c54d62b07b3f6d68136c00bc90ac032a5501271feca9690403b2a1010019351347e332a0f7623069a5fd55c4936406ac9fbd5ac192b00fecb505bb1890e9323ae968113a67fdb6210907f5884241ecbfd6b052b1532d8a81ecfba5a04d800064b4dd84b17f5eedfb4ac81a7606906a91efd3fd84a443347837d2f00754772472ff064f55a7fb6a5a41585066d819aa53427c0f8c8eda5a04aa54d62b0697650e811262c0371064069fdee93e849d7e13378069c5ed91fc1c0be9fa11cd1c8193856448bac18a00bd6e4471066c05f419befd9542904025509410095423050acdf402950c812bd3f6066e32bb65681068affb650a4100a73210423f01c1a334403690ff0fd27f439620a05525882810efbad943a043fc19b931a540a0400e1ba3d62b04fa5ce948681066d43ecc6908281009c018499d48c0481a6d7a84e86b60f55e6068fc1b24060d17c018264ae0c1a6f4e0317b82e5790fb019e60649b29f592c143f2e727f32500cf50069ade993983cd7b8c065c818325e06b01c18683cde0036550810669d6f56ed0f0196d0b006b8d7ad7a4fdeea3552c106488fa02d02d82b53b9a81a9019760ef0b90b80ba521960b041a2d43a210a05692e8b586c10018ee337062d0a0699403fb59c106bedfec1b2477d2fc77f4e54bf132e7992c1 0x41afe32606c81cf41861060ec183f067941d500638c18e167b5730ca954804506cd16d96f15811d93a4197612e06a069c819fa06300eca86042fc4f02f8cbf6e5486416760bf5ac0752108044e01b81b5c8402c18ba536062f81c05ed9b019ac3704e657a325069a850fb2fe62c12634704b266d6e706db41ab967106b42342200f8c906ea03062a818bc06b8c18b856c1796740b2067e0414c84c895d95f01b819ec06690ffae9f592c10b4069a599d39cca59c4ca02bd4c40065e0f845dd9a07062e819a84e2321069981ae1062d95a99c82c019f600dba5307b6bd96c12fd2fe57257806a06090e941af306bb4c943f66120132517c66b6636e10ec8438041aa80699018e132d8a814bf0644bc065f40065c8eec1985c5988bdc1af1060c0e841aef060b01820060c8183406e9c1abb2f27367383674bd32800a8654051066852fcca52ecd818fcfa43f018fd0608c1aa532a0ea543806ea3b5ac10e800ca65407b2bf5ac1333a8c965a04edbb27f5ac1703b260e012fc0eecb9fd6b04cb772550a41a8ec95a043faa1e0100feba407abf2d6810e47ea00eb954043ad50e010019610608c5818c4ec4ec9537006af9fed5dc19370cc9179d4cdfcd2ec8fd6b055b89e40064fd336e06af1fe55d419352e406af9ff419a37ff57b0edfecb96905be01aa72be06ae5fd15884f58b836150e01) (cond (Nat.blt j 18) 0x5117fb2d8a4106500b9623041aec00cb964041875438001cc1b1a0608819ee66a7fe18c1403f6e5413a250b8c7e81a3908f4112e62e901d881820067b19a018f423b67267006c801afc063910d90e36e58ca417777354b24a80019c1bc1b790cb6538059941be67fd067a5fd41823061bc18eb33543306ba5dd59bd9b48e69f2d9681fdb9629052b81af7067c4e062ccecc3b29c60100986330772a1924147b23173a4a1233001858fd842c18cbc0443060a90ac02e594817fb00195e06ba98f0f070ec1aa67f4067801b6318706790a301bbd7f01402e5914122fa75b94b0418e00eca75804dc8ae4accad81a2900185906b99fa01c3706a89fc019bc06cfff6d94a41ecfdbaa04e9819ec6367ea06be018e266063e06bbb6d94ca41069f53fc8eb6e594a4136d1ec1e52b872e2be2271e81e93214256fe1e6019fea5b2d2c11007e30617e9066d4032e1c8162062862cfecb4290481d9ed5bd79dfc5b951a403c1b6142106af1f9819b27b406cd5ef98b81c2d069e0026188c11ad0096427041c2706ac01aac069f9c98ad432188601fec864907fb2d9241fecb949042a1c42010ea8718046dc3cdc6508281a86ed4b056f07a6d9750ac100206cac02019a7009065f002019af007066f001819e1005067d00101a2500306ba40081aea00684206a997e1db85e10941bf30019a11a066d3b0 0x16b10608cac41b3b060b72e7b52c1062b89d5eb9ec8df6a2e54e811e2002c0e06cf01866068c8183406ed5ab81cad06be01b380613ea06088182a34f06fec18a8060c1900b97320440649c1e41af506b9c8330074062adebdeb69ee54e810ea73180400ac0ae0ad06ce0a6aa06189d3e67fe24b06fdc182c072a41af406290183e3e3065a01860068b01a2e06cd81b6c06d881b606b4064d819346a207167c37c06980182a00cb867052f002e1940133e76c7b0479062a8dbc19381418b6a64b92b04cc8cf29fb2da81eafcb6a04cd800a70a667e06ca81b2638cc81a76331eafcb7a0400a51ba0708c1860064a0a9d5b1ab09001b2f6a106d8c1c7c067b488400a30a20a1067c82901b2e060d0ee530ecb6580402e9944167e060d8ee9fc86d81a22060b81b602c1b2406c881b2006bf8032d9141063fc57ad1018f76a7a75b43b05a801b32064a01a3436e1aa1ae52c131fcc1abf069b4ceccdcc9de8ccb4187d328362329064ac007c06cc95ac18f657d001ec1ab306ac69ed94e81562a76b94b05fc41b27061d43b2dce0177272073b651a046900077076067981e01d41b22674060b073b07e81ac064c819f806cd818a2066a0187c2ff670a75b64b069ed90e81a5b643a041a2936306c9c0372e1c1063a9ff0cc1584bccccc18ec33d328538060d1ce0cfcbd1186a1ae4ac1001afc66e061)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x10f806a2bf1e70f6013b01ba70628403aa5d01062c01a7c06691c81be002e59041061f41cf606d841bb90ec063d4ba8aace00b96210539c806cf8c3e32a81038d9a7eb96a05e9ee53b4ac143b003d13981ba1062ac1a7706fe818a306ed56f5bfea5bb4ac1221439739651a06d97486c1003c13881b7d0629c1a73061d418ed1bc2e2065edbe41ba70626ef06184187f0628c196b0a84bd0e91f74bf4a97ff536420a051a96fdc654c2811f1db953290400ed0ec4be06de418a3069bc18710cb973805d068e8187e6ea060f0ba8187a06eb01b320730a6a8b653a04ed96c418f107fcb6ed2b047edec018aa42f839651a042a1cc20100965320549032e54e01739510a06e57486c10038c1b6f3deec2062fc1e81a870c00e14b306db81878069901ba239ee89d12c4acc196c6ea06de1ba1306f9db801832061c01874072fc1b2a06db02f82b01b2840eb49c9eb061250fea73805489bac2b032e58e0133e77043a42547800ed42504b96a17b52c1012b838c2f01b69061cc1a3f06df49bd2b019676e306c8cab8ea09b5e94e6bb060b4186b061bc1cba06c9448403fb290136cfeb9429051cc3aa18e010ea873804032a1c81061f1b88ec032194e010a2c8eb96a0400b40618c18674ee0ae0fea71804d9004a40b206cfc1869068d41bb8064f5aec1b6907d06be41cb006bec2bc4068841865 0x10f60629018a2062d03b65ce01064e41baf063b41cb0062fc1bf112428ca01843913c9cec1941e5d070a8012f52106ef1cb818a0063882841a7e4af0ae067b01caf062f81bf0071f41c3f070f41b7206da01b223b90a76218052e94e90b4193b7b30739d39c1baf060f5f3724f83735fe7250669dcdc1ae50fe06f8c1a67374066fd09cdd419ad37637708fd8fd41a6f2fc4b0013fc18327ee37c251cc04fe12d12e06ee5cac187d062fc1f81a7b4ac067a41cac0638c1aaf072c019e106fb497230f20b506b8c3f0df41bb1007643604ba90901a3e0c273473c3754af3732bc2e037f7f437e0a44fb013f04a81bb7729068f4187b062f41f01a794aa0a90679c18e106ab41beb3f43aa5fa3a13f64ae5f14b67f13f84fa0bb013ec4a81bb6728061e818bc07b069e12a5c80de81ca906de8036508c100d9425043b41be8066981a8db51b5cc29ee50e8100d9213057d5fb0fc57b001254f612407606ec418b7723061d4c8c18bb06a9c18b3074881b6d066bdcb41bbb0632c406085ff5eac1ba922b3e4a76ed4b052f11f8908187662573e065f8b9c1b6a68fbc8d401224f47210096423041ba60689818b07fa0fa062e01aa40629971ed3a0060803f018e222f2e572c7aa532640b0429cc8201719320a069f2e4e81b93d42b0400fb4ed06ea018aa7f40f4062c81a7e062801c21073e41b64) (cond (Nat.blt j 22) 0x52e5c650c281579062f41ab3001c06941af607257722a0a506fe01bf4061f80259084100b954405e073e803259101072e512bf381b6d76373f76100dcb67041b2400a9744045e45e83ea1c601066f8025d08c1071d9cb49061ec616a7f596816fea8ed65a048e42c89a019b5061ec9a562aa322a8fd54a05ea9ed00067069941aaf7a92a82a92ab2ac001985e4032e55416f10669c1a6306ab6a2d50e817a62a92a52a8005dc18c9dc6d8dd5bbd9d419b106b946d4006006217407506fa061fa0698819b806ab1e91ab1aa9a803a1cc2012dce50828101d5641711727c5e07dc1be5a9d954a041c402a59101071c003f6554122c066a819a86f26e825cb9be0036d94c1068ec1aa50eda83805a899e1df002508081073e003a1cd010ea973804cd1cc6482c1061983a0c42010145391ec06ee802a55101071f4183f0095421055fc4f89b04ff2a3996c1070f9acc488036d944172406b99b901e48bc1862719520a044f49c3f55082417707eaa9ed54a041a7b06fbffb548241062063b93d52b040247273008066d40204e419a2007065c401819a20050668c0101cf5003073d80081d22004d14981be106efc18e77330638c1cb40629429862418f1068dc18b7066e42c8573d0629c1beb10182d7bf060cc4b48ec4b898801cc40814ec73e531640b052b57a51076004c548c1bbe7300c60af 0x4beeea150a415f60038c3a5bf0bfdebc1bb156b5775714f36f0534dc85429043b214e0101663bcaeb98a056001cb46a8067e818244c00be1f60bd5e8072067cdedcbdd4c5806de5ed5ecd78da241ae16a55746ea0609461304cc957a48141b3906294010c40413270e0e58868153a12c1a8001cb0064c04704a400b91f27b106af418213207af5700a9743805ec8bc81b7465f078127db974290400b60b906ae95b5b994ed5d41ae606198182e072b01d8bfcbc400b65e01ee7af06dc41b1341206a00db943049d41a7840e3419ea5287ac06ee16e9de1db931232b951b91a42c301aac063e95cd3d41864b9ed65a041841ca9071943fae5e01a7cb54a0498898faff59681116bea12d8ac1781c3dc8eb54a040073995fde561070f49813f87f47f000ca8738058995f43b29ce01007896d1e066fde8cb8d3f41b65069b7f6e50a41b94d62b0402e61101009843304026150416c036e554173d0f22a877b00b974404025d0cc16b11e0e5506816ad7e80f3122739540a05d4e033e00ed6250418f4063c13f5ce504281b94d21b0401b407b5a677311991aa1f8cb88b8c3f5ce5506812e560010c40c1338063ac01b15a3008543605dbc1a6f241af7062f4b88320c42014b700a84340403214d014af0f2fb59681006ce1f2d5281a8cb54a052893e05cc01a87670a9431804187a4bb7e81a02ae))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x106ef81a7072f27476c1a4061a81a6c235063b9da01ab20ed8538055a8036a15c16326337685b776e3a5068f81cf6069e803ee594106f950972a36dac15305a6221ecafb9b07f6c842412a7a54db2b055d800fb233075dc3e98944802bc1a306203e606ff9fd1fc81bb633206706af81cc1d0aede41681607a7e67336e26e372a06fa0cd81be05188cf195e41f44fc306ee9688c727062b17cf72a58a415a367e2802370f80fc2392340fe0f66207bc06d060f9b855847ed5d17a94a95cd4ce952d8ac16292a8da8542904a436678063e99e40075c83d58803e43d83cc8d88b83ec2a81a2b5fb7ef06ec57f5fb4188ad9957b06ae5172e33129ee41a8183b3e16bd2c1d5c94f5fe7e106f8daf85a81bc1b8cb4035884c10790095413047675676953d21b0418f66770c7d57914910c8e80f0c854180400f606ed95e16932a3596c16fc66e3bb3f6e2813805f8074e1798eb07e418fb4ae66032d5321e4003c03a43c81d690ec5f72250ed0ea0a1068897c9f91f981ba864ab41ab04086b40097547041adbed5c5c90c9c51bd160009653005acd7c81da9155a194f486c1060bc01d4c48132f003ad7bc1cbd2818775a6003a839c3997c439089c7fc3b0a07594a881da57e006e895b01ec19fc06aa802550cc16fe3216ae7b15eb5ed79ef4ec57b95904a86060ad7bd9a018e90c7a074f7425 0x11792b20662b1705f9ec5ecc9b8192a5f000fdb65041aeb060b58b9e9c1927074a5e93f6e58641065abf6e582412a73b52a872c2c29dff41835070ed1072f69f2e528187b543a044d818253ba0b9543804fa5506582c13bb83b541a04eec01722a84dd063f4019480c1006210504cc419bb065eea2e50e8142227e3fd060b001d040813b2072cd06588281317520a060ee506813b300a90a8c5b532c02e95041070fdb542907f6d882417ec066c83aa1c20100e3c58c9f0588627e1685f977277b77d238063c81d38063d1dbc03f6d8c100ca855056ece801a8196efb62109040089f569c0109d81835003060c801419e100616006ad80141be30f2005067800101be100dcb97040081d74002071a800e808013827313126a133134137132069a18e1906ce01ab006ab81aac5e945e89e81de01bee3b706b881aa0069c12664074a1995de86060c1e936a7edac106f8f2a76dac10eca97805dc418212a406ff4fe15856a8ad818fb23251533b3f69681622004b44bc4b84b04cd406aa41b330e20698d8ccc06fa41a7b73a27f7775e477b3b2069ac1d23766076d1de41aab7a106f9c1aa72aa1af26006db418f90ea7308041bae280329d5415bda7c543a069532cac1dc9fb6b049ec03a99501eafdc5a07abf6da81c54db2b0490048c9884a04904949904a4a06ca41a7f0b8068e58a4036e5941) (cond (Nat.blt j 26) 0x5fa9fb1de41ab563c67011dedae98c019b562e0ef0f32b44f15e30ee3e76e3006c06c4ba9aec1f86b81f46d81d018f86367e97eb2ae063d916677e0779778061d047bd065881ab26a906ad18ed9bdcc83b2e520187cb94a04fa9de1cc41c7c6b7066c93b9895a802fc01ad1ae2e707b07a1b31ab6b80c18f56337e67e82ab063cddd9dd45060d45adda11b17b84c1cbdddc19bb62c73006abc1ab1a8ed95a048842ec01ab1ac1b10752e5063ccc99f91f99da4d00cb956041d7206ab8193e001d86bcb8c18f162f1c2079f5d90193d2c1d71006a06a4b886b8b841b0ba4395ae897e17e310263022b2ab5ba0069c1ac6a0b80b8c6b4194c918f9edd8d07064dc19b50b1075f4be8ce7abf59681001a4b95ac0c88c8c18d780eed193fae58a41067c802bc2bf1a90672e40613200e06b5101829eafdb5a04bd42b0262a2252a55b400688ae81a18b9ab419ef06f9c01a11a006506d06c2ba06406e1a66370e9078c9ec1ee5eec9d8a064e01932064c01af47ad075d9f68bcc9066b8cc85064d01d68a7b543a05b0609c18230ea843804bed89aa32e52810af067d41c63078074325001a45f4ad85f01a01806881a866337ac7b57b7272064b01d721419aa32e07aac2a1c8601064b57cc1aef060c41d2d7a81c3c47f54942b4182307185721ce4182d063a61ee54a8187b521a04dac0064065178 0x44c42807fd0d81db3435065fd0c801eb0b40ae3241f010197c7f730bf420793653660d0a8d8418ae060881b3e071c8d8801e91ef1ea0ad6f41ec0b20af08b4290c197b7f63606a07f9065e442fb07f07c901af3069f4187b1aa436424078910c86b400ac0b60b51ee08197a7f5290a13d19d8fe19b801e83211e41e76f20b50b41ed0ab67e7f724021d05412f807c7af43a871a05095ff818202b706b9daf81ae9068dd3c432e5060106800954120402590c0100a84360599dd8d0b19bcff4021cc5c15f0135006fc780be5ba82b42b079079428dfe1fe8c1350c1ae106b8d3ac02550c0122b66c3fa5ee133002842ac2a878ca133065bdfa824e966b3ed663006f02802906fd9cdfb0196c076c819eadc62109048131077c0366006aa95c62b04186c067a8fd4007d1b91ba2f30a31bc1bf7f27f406fc5a183ea1ce01065a9f96a3f6d68112d32e66e7e70659c1dad62f067948e4cc8dd0cccea4300d652505dc4186c77456006491e01b801a51d0d9dfbccb41c3d006d06d4bb82882846dc6c86e4281afcbc06e81e1fb5fbcac99adf91df418fc063e98e8a06bf05079cc1e3342106ca1af98c8dc1cdc4065a819660659019e27e1076a8d958cc2f8fe58bcc9c37ee32ea8ecb5a04cc8cc001b21b32ec0767eb7ed0f066062e6e13f43f6006c8bac6c41fc1f9af01d41e8bc8ba86dd26687e1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x4510307a9c18e9063ad6f5187b961a0418e23b7075e81d6a061b99ad1066c10912078b9306a9944bb54006006473c36f070e41a2906ccc19ed42e064dc1db50719d8f819b7078b41da54231407c18c180da83d1cecdb81c3806cc819be0638819ec281de2067801860437521a041a2742c064d41db3071941f37110ee1468163b076881e2ab4d952a04ffc00ef6cd983c01ea87377c3e9c22d06cb819e800b9540041d69079981c33009761304cf001d840814b2b52d61b0418baa7b954a041db9066dc18370678402e5d0010758032a1d201422a8d954a041db407c801c3a079e018ba062f1eec3b2dd201063fc18b33a8075ac1d3b060fd8f20ee54a8106690fd02a10c201077f50dc84281a3cb72a06dcb586c1001e790e120d465464009760304021cc581466431760b05cc6582c10b16660cb4318041a6484b973a04197d074bc18ad062ddeb801838c18b0005062e40181bea00606fbc0141bf200406fd400c1ebe00207afc01ee3281ef6f91f43270b20609ded9a9418297fe06f40c806a490a407ca4806680197e7fb66660707098607d46507e0c1e29ed95429041abf061ede901fc187d4ac074d5ea01ec6c01f90d10e10dc01ec1ed0b61f23250ba3260b00c6065f9fe4e2ff101ecd9cda018250609c50709118d0b0d8da8dff0197c1cbf82881f277b5061524479610e588681 0x41a2b6e2469063ac0073e81f81f0280eb49b828c28572c1863729073e036e15201338064b41ee106dcccb83070f5fe9b841b5b801927072841cb7a4b753a041ab40628018a100e9c4dc1e82801e4eac1ed4201860726073d69ee152816bc6a306ac81ae06fc0096215041cef071f4025840c10ec9648041e656a56bafec9109059d59da14b246c1001d8e801cc99c1e418fc0c206da8906588183f070d1ad99f41aac6a2073a8007507107837e12931a9418f7067cc1a21067f4b11ac818755c007026726507437d12807776f07ae018fc2da9018f6185065801924301b68075f01c740688019fc283b655201a8b954a041881872077c81ab60678a12e54a817d3b0187b4ea0098ddacde81b41c0019484c1063d418f1074bc183866936867d070b4507ccc1b630738c1c716a0a7b964a041e3a763b8ed65a059cd9bf2bae1e81677675679001b8dd419f7067ad5077b4076506d0fe37423b06a063b01b3c067a019f6501dec07ce019ea067b928431c032e5941061d01935632060c89063bc07630fc375121068061a01b3a067981c6e00b98320692e60e81075f818f6060bc18ec1880b8521804186806a843b401220f836e0f706337106406773f071a81b360678819f0431064e9106398e077981f32067a019e4061918067b8f075b90077901f30070f01e6f17a831960b041c63066bc1866) (cond (Nat.blt j 30) 0x1683d06c1d5917b57770feca48045bdcc81cb00a87408042a1d060100754020401d5048106cc02a104201081b33063bdf9850c02ba06406c1a92e106394d4f832900ae50060f818ee06afe93214e810140e90ec54af819018500ea7e4060386981a559dbd01cb323c4ba738326b96d21b049749610a0418e9560749310a0418e9b93d61b06932e4e81005dc384fb0828391b1a02b83818c39860ca8418042b9bf81ca0ba853290418a00638e1254c6810c8531804bf14f52c01ca900f9c5f03172142fc2f0917b2b30e1781c7a1325300c84318053b418bf301ab753b2fa0729d2b80102fc1af200817858e8401d51777a3006505d9da0015337500449cc800dec41ba800207de40302dc5a14172068f0206ba81ab26f14e412800b0b61700b22859c5c5316f0af3bc0b10b345eb81a3d062cc1a33078d44c01e79068fd29054a00f6068ed0d047376b57757a21f5078c403215101c8ed94a05af019f16e2008282cc5b5eac716c0af3e1164405b8f0ac068e818b0068c01e76431078c84b43cc1d6e068f1284036e54c147cdb9f65b041a367e8074ecbf65b04e81c944847c41e2d42f7e6c84d62b046bcfac0142a4186e00a0a54a30091620cb98480401c5812bc0189dddf001458c32e5020100316157f0021600e4001fc1cfb0a113507d0a00648d830306190ce9ca8192f073e425c18a16e3 0x40083441c08b400c49dc9c010bf41f818e90032fc237214ca410021c18e500212506b064980081a018e200207380007b1048419c8063a9d8c19b1224003076f80106d837fb0031b5066f800c6c5dd400c1ec194ee00081850b0fb80202006d81c1fd03e81801841e41d5e1ad2ee2ef0780621b71b00fec84805be8dac19b8066d04ec5b0ce5db8cd4825cd402550081749531a06132e4e8106cec18f776442e4f486c1003bde0731b16069cb8db)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 6 9 13 <;> decide
    · revert c6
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

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_case3Proof
