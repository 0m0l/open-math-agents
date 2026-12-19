import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  h 1 2 4 = true ∧ h 5 7 8 = true →
  h 2 6 9 = true →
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
  h 1 2 4 = true ∧ h 5 7 8 = true →
  ¬ (h 2 6 9 = true) →
  h 7 8 10 = true →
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
  h 1 2 4 = true ∧ h 5 7 8 = true →
  ¬ (h 2 6 9 = true) →
  ¬ (h 7 8 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 2 6 9 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  by_cases c1 : g 7 8 10 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100edb6404007800cba6604007600cba640405802e6184101400a9861040540365d94101300b976104007c00c876304007a00c876104007800b876304007600b876104007400a876304007200a87610400829c006f06c009876504008298006c069009876304068032e950101800cba5204006f00a985604006d00a98520400b600c87540400b400b87500400b200a87540400b000a87520400ae00a87500400ac00987500400c02a19401002ac2a0021d940100000017c100cba420406002a6118101600a98440405002a610810060098747040100261d14100000007c10098743040000000f04021d9141001cc021d5181001c4021d510100400a9836040000003f0402a60c81001a8021d4d01001a0021d4c81001a401d94c81001a803658881001a0036588010019802a5880100190026188c100188025d88c101a0087524040780259494101c00964270406802590941018009632504007100a432104006f008432304006d008432104006b0074321040069006432104006700543230400650054321040000009f04021d44810000000bc1007651204000000af040258848101600742140405001d084810120064212040400190840100e0054212040300150840100900832140401c01cc850100500732100400c014c850100000023c114010c84c10030043203040000007f0400001bc1 (cond (Nat.blt j 2) 0x4023a07652180402720da42180402700ca421804026e0ba421804026c0c9421804026a0b942180402680a942180402660c842180402640b842180402620a842180402600d7421804023e0c7421804023c0b7421804023a0a742180402380874218040236096421804023407642180402320b542180402300a5421804022e095421804022c085421804022a07542180402270a932180402250c832180402230a832180402210a732180401ff08732180401fd07632180401fb0b532180401f90a532180401f708532180401f507532180401b70c875080401b50a875080401b308753080401b70b962080401b50a962080400ed0a762080401ab08752080401ac076520804013c0a981080401a508751080401a607651080400e107621080401bc0a421080401ba09421080401b808421080401b607421080401b405421080401b10a321080401af08321080401ad07321080401ab05321080401803fb7101006b403fb6d0100000013c100edca20401a800edba60401a600edba40400be00ecba40400bc00dcba00401a000edb940400b800cba960400b600cba860400b400cba840400b200cba820400e900ea9840400e700ca9840400e500ca9820400e300ca9800400e100ba9800400a600cba740400b100d98750400af00d98730400ad00b98750400ab00b98710400a900a9871040160 0x4ecc3b6e5201008a03b72120100ebc3b6e120100b9c32ea120100bf83aa6120100bf032a6120100e9c3b6dd20100afc32e9d20100e8c3b6d920100aec32e9520100bc82a61520100cec2e1d520100ce42a1d5201007c03b728e0100ddc3b6e8e0100abc3f2e8e0100ab43b2e8e0100dc43b6e4e01007983b720e0100db43b6e0e0100a9432ea0e0100af03aa60e0100ae832a60e0100d943b6dce01009f432e9ce0100d843b6d4e01009e432e94e0100ac02a614e0100be43e1d4e0100bdc3a1d4e0100bd4321d4e0100bcc2e1d4e0100bc42a1d4e01009ac32e90e0100a882a610e0100bac21d50e0100bb01d950e010098c3f2e8a0100c9c3b6e4a0100c943b6d8a01008f432e98a0100b943b658a0100b8c3b258a0100b8432e58a0100afc3aa58a0100af432a58a01007c83b218a01007c032e18a01007b832a18a01007bc329d8a01008a432e94a0100aac2a1d4a01008943f2e8601008f03aa60601008e832a60601007fc32e94601008d82a614601009fc3a1d4601009f4321d4601009ec2e1d4601009e42a1d4601007cc32e90601008a82a610601009cc21d50601007b432e8c601008902a60c601009b421d4c601009b81d94c60100aac3b6c8601007f02a608601009ac36588601009a4325886010099c2e588601009942a588601005e82a188601005ec29d88601008e421d48601)) (cond (Nat.blt j 4) 0x1013ab7190ca41013a3ed90ca410139b6d90ca41013936550ca410138bd950ca41013835950ca41001df72e586410109eea1d86410109508b661d8641002a6ea5946410029f6ea4864100296ea5c864100feb661c864100fe2e61c86410019f72d88641001f6ea5486410018ff72d82410018772e58241001df6ea5824100e93b65d824100e881ceea5d824100faf2a1d824100fa6ea1d824100f9cf93a61d824100f94f8ae61d8241011dcb75090403f72d9424100ddcb62090402f72d48241011c3590c8241007dcb210904046d0fedba80403a50fecba80403a32e00edcba80404670fedb980404650fedb880402ba0edca880404610edba880403790fcba880403770ecba880402b20edc9880404390edb9880403aa0fea9880403a80eda9880403a60eca9880403a436b0cba98804042f0fedb780402a40edca7804042b0edba780403630ecba780404270edb9780404250fedb680404230fedb580402780edca580403ff0edba580403370fcba580403350ecba580402700edc9580403f70edb95804026c0edc8580403f30edb85804032b0cba8580403620ea98580403600ca98580402620edc7580403e90edb7580403210cba7580403a30fc87580403a10ec875804037f0eb875804037d0cb875804037b0ea87580403790ca87580402300edca480403b70edba480402ef0ecba48040 (cond (Nat.blt j 5) 0x1006d7f72dda41013ebfb65da41013e3fb25da41013dbfae5da41013d3f6e5da41013c86af72e5da41013c3faa5da41013bbb2a5da41013b372a5da41013a86ef6ea5da41014cffb61da41014c7f721da41014bff6e1da41014b45ef72e1da41014affaa1da41014a7b2a1da410149f72a1da41014976ea1da410148d483fa61da41014853fbf661da41013fd3f3b661da41013f53eb7261da41013ed3e36e61da41013e53db2e61da4100597f72d96410058f72e59641005e76ea59641004ff72e5d241005d76ea5d241013ab6e61d241004e772e59241005bf6ea59241011f3b65d9241011eb6e5d92410138f6e1d924101386ea1d9241012fd2f3661d9241012f52eae61d9241004a772e55241004ff6ea55241012df6e1d8e41012d52cb661d8e41004e6ea5d4e41004df6ea5ca41003f7f72d8a41004cf6ea54a41003e772dd4a41004beea5d4a41003d772d94a41003cf72e50a41004a76ea50a41003bf72dd0a4100496ea5d0a41011eb661d0a41003a772d90a410039f72d50a41003f76ea4ca410038f72dcca41003e6ea5cca41002ff72d8ca4101493fb50ca41014882ef72d0ca41014836e90ca41013fb7250ca41013f36e50ca41013e83aeea50ca41013e36610ca41013db6dd0ca41013d2e9d0ca41013c90ea61d0ca41013c3f990ca41013bbf590ca41013b3b590ca41 0x5cca10e58ac101bd5cc1d0e58ac101bcdcb950e58ac1019d21ce50ac101ca90e5d4a8101ca10e594a8101889c9950e18ac101b8dc910e1d4a81018e9c890e194a81017fdc8150dd8ac101b81bf90dd94a8100ad72df586c100acf2db486c101bd2eb50868101bca6350868101bc2a2d0868101bba62d0868101bb216d0868101baa0ed0868101ba14ed0868101b9a1690868101b91d690868101b8a5290868101b820e90868101af94e908681018a21ca586c101a8d89a1e58868101a8616588681019fdd6588681019f5d2588681019ee0e588681019e5ce588681019dd4e588681019d50e58868101aaa1650868101aa1d650868101a9a0e50868101a91ce50868101a894e508681019fe164c8681015f94e188681015f10e188681019e94e108681015ed51d88681015e54dd88681015dd0dd88681019c951d08681019c14dd08681016ea1ca582c1019c10ca582c1016da1c6582c1018c616588281018bdd6588281018b5d2588281018ad4e588281018a50e5882810189e0658828101895465882810188d0658828101884c6588281017e4c61d4281015c0c6194281014c90e188281014c106188281014b8c6188281018c10c9d82c1017c109d94281017b8c5d94281017b085d942810149d0dd882810149545d882810148d05d8828101484c5d88281006e7f72e5a41007bff6ea5a41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x407b0987d64b0403ffcb5d64b0403fdcbd974a0403fbcbd654a0407a8987c64b04077985cba4a04077775cba4a04042ba97b64b0407a0987b64b040427a95b64b040425a9b754a04076d85cba3a04076b75cba3a0403ffa9b743a040774879643a040060a9d0f98ac1001829d6edb2a0403bfcb9d62b0403f5ba9d62b0403bbcb8d62b0403b9cb7d62b040766987d62b0403b5cb5d62b0403b3cb4d62b0407f8b43d62b0407f6a43d62b0407f4943d62b0407f2843d62b0407f0743d62b0407ee543d62b0403a5cb7d52b0403a3cb6d52b0407adbad962a04072e987c62b0407e4843c62b0406fd84cba2a0407a584c962a0407a354c962a0407a183c962a040722987b62b0403a9a95b62b0403a7a94b62b0403a5a93b62b0407b2a43b62b0407b0943b62b0407ae843b62b0407ac743b62b0407aa543b62b040379a94b52b04076b75b962a040769a4b962a04076784b962a04076574b962a04076354b962a04077c843a92b04077a543a92b040778843a62b04077643a972a04077443a872a04073784a962a04073574a962a04073354a962a04073183a962a04072f53a962a04072d76843a962a04066276643a862a04066353a762a04076243a952a04076043a752a0407236a6874962b040721854962b0406ff754962b0406fd6a0873962b0406fb853962b0406f9753962b0406f7 (cond (Nat.blt j 8) 0x1caedb9a040065c5586ebb6e68100196fcaedb8a0407e4a8edc7a040065af2bb6de81001969a9edb7a0400659f23b6de81001965a8edb7a040062aa632e5e81001860d97fe6b04052fba9fd6b040060f3a5ff5ac100183ab97fd6b0400628c18a0987fd6b040060db65fedac100187f87fed6a040523ba9ed6b040060c325fb5ac100182eb97ed6b040060b2a5fb5ac1001875c87ed6b040061cee1fb5ac1001871a87ed6b040061bc186c987ed6b0400608b25fadac100186bc87eb6b040776a9edc6a0407740619e1fb71a810018fbcaedb6a040063e727b6da810018f7a9edb6a040063d723b6da810018f3a8edb6a040063c71fb6da810018efa7edb6a040063b4183787edb6a040060d61fb2da8101fa325f6dac101f9aa5f6dac100182fc87db6b040060b6a1f6dac100182b060a261f6dac1011df2e765ac101ef2a5f2dac1001825a87cb6b0400608c1820987cb6b0407f1060861f2e9a8101ffea1ee5ac1011af72fd96c10018b1caedb5a040062bf27b6d6810018ada9edb5a040062af23b6d6810018a9a8edb5a04043fcb9d65b040475ba9d65b04043bcb7d65b040439cbd985a040437cbd975a040060ef2b61d681011aea5ed96c1001879caedb4a040061dea7b6d281001875a8edb4a040061ce9fb6d281010a72e7592c1010feea7592c1010972e3592c10108f2df592c1 0x45f60ea54a81001c92adf9c19aa5b946f0636c32e606013284b40fed978056c50cc1994c41ec1f01d90c2010764318042a590e011ee551c9476c0a9753804c65d2594a813c644d9028c18602be6ec0065431050d48428197d653a07b59486410019f0003210004a07d2b8006521305b95ddd0c5482c1d975209040060d021d08201078064ef6e5d5241d9754290432e5ce01315420a04cd421cc420101a4737af065c86edf8d5ecff51f41982a5d0e015a04362b2ffb66810cb9858041c1d6590e810cb9758076e5d0a41db9732904db02a5cc60108531080418405710c03fb650118057d421063a1984aecc6a96b31f36f12e35bf42700ed96506eb66168127d06085e95000d6427053b018dce0cf90e81941900062d55ad5e4ff5bac01d94801064f55c10983f2e62013eb0639002a5d58163a2b40a954380518c02e594010fcb6580418be0a85438059f96d18f018225660fed958043fb6620143a77647e4c02e614810fe9858043f2e16010a73e92058ee97592c12ddd82950c2010a543180655358ac132f49fc50dc84281a3b872a053cc043076c064bd0e99c92e3b59082410076430045da96d90e810a87438042e1cc60146d32b317420a04294c4201010a1d901927d98542906617592c17e276600d64250696e59281cb9ed6b052afb5884241859643a04bec2a14c601001973)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x14534ee6a0ba8d64b06e9f592c106188d88484dc0742812b063a0d9088032d50e012552e5ca81b5d974a04dafb65c86410a84308043d802d3999e02d50c6010a8431806d76612813650019a36fc3760e7764158c13998c82cc032e61013396b7062f53f4480183d3fb3b90688048832e14601120b85d64b0569c00c2e43fb58a01067b00065ac2d018e462a4e00feb9880588d9ac3882ad4953eddcc186d060dc0218c941067e4d16013ab9fed6a072ffb5a8106a0ab73233c0aa0f87438056954e61f2d9281060b1a9a9f2d9281c8fed6a0403218d01060f444ad065d9ab43f29d601cafb98a0406fa0feba8804bdc4c405fc4b20a607e07f0b5297d91e01907e87d03a418267f6060c819f7067f552419bb32eed65329042a5d520107f3600a00a10b10854308042150c6010790a0ba8d65b0536f30e8062a42e20ea5ca81db972190405f40fed948041f41d57b5b1eb7ed302b07c5ff419ee4a90cb984805580021d0d816c2a51b5ea5c95f47d975d64b05bb1ca95c832e5520134381ed52b4506e077076739652a052324d9742090421d0c601060017acdf47068007431204cb97d65b04cc5ed5c02e5358ac12390cb94380405bf4615e53b3377066062b97d64b0405e34790cb9838056f018742bc4a0839652a0460752108051db975290421d0c2010cb974804bcc05b65bc3f6e548641 0x44a05a00067a81973760068b0ee832e10e016fb067c9e841a3d72d07c67f5216a71d0d50bc85c1e10079b87d64b0418ba00854360418ad0b3103c42a9946f3e93fb65c824112b0ab123431720b040067919e93f001d884810a97218041862064881cc1d44a1a80ea9ee074300b44b2e7f9ac14365f94ac1d97e65b04186700fe65507f94842410018a2069cd9c8183e53663806f4f467a0f71203c2aee365d2810ed3ad0618c2b040ee0019636ec0678d0801a5dc81a2e426219c0183c5346366786fe564062901a6757006b06d4f25f013a13b0e22b00f71018a0ed9742904390b243ac3e509c1861060b43d1d4a582c10f20eb3a07ae01aa59d419606fb561062841a640685ed2ad6e9064b41dc183900ba96507ae990a4185a643a044d019bd3fa06376c068a108032e0c6010666694eb0688c1a2137743937906a94183b1018270bd0eded97529043b6e365ce813ff00a9818ae0636664e866e4380f00f5b8d975a044d3b65cca410f201e6634f53978c3063ec18a713a00a873404182e2a25300019a8066adc317859853cd8066f1b9ddec19ba793e43c5aac0218c801dba83290401d8c94112912b36c063c10d84d44dc182e060a81828dba7649054af2e7f5ac1061c04d09f3f59082412270a873180432d4c601128b5d983a04fb82a0c4201018d93a0d4b0066bdca0e883cc19b16bc) (cond (Nat.blt j 12) 0x1d97e62b0761398ac106082d7610e8153a972a04193c003b169dce4032e15010700bc4280e401bb55bc3e90e5cac19c2a5d4a01b75d62b043a0c6b333306ad8183517b6f3735066f9fb5eadd9c1b002ea19813ba85a974a041a2a06b0649418ad5358ac1065e02d9485d82c100cb754041a33cbfed5a053ba5d62b05483a521a0755398ac107ab8d543a04069b81589ba1ca8700a9752043b01ecab5d950ac2b42bcfec51b30ac063b4029d0c813ec7fa0b87438046aae9358ac156656e0b573843e001af1063bc18ab07f0146ba0819ad56456c061a9ea81a3546c45d801af03f61ae1a70a73e8063a004531696b96e16f7065e41831767067e96e56b41923063b40358c9411acb87d63b05a063fc18e7b74d62b04b60f066062f0fc828832dd0e017b70bf5819b6cbfed7a072dff9ac1eba732907f988424100a7430075d398ac17ebb8d743a06e9398ac106543501ab062f4069dc021d0c0137f3e776b0097545054f1df006a90cbc5ac41965064e4f86e1358ac17e27e053a53276828de000a20a46a75296af065065e9ea5d9c1a65068ccf849205f8193f064ec19393a70b83b556b0ed18ee5f9cf96e36552810d63e20ef0fd0ffed95219049b43c80741d41a750872108040060065d5bf819f507d0c5e4193e3b80cb85380419353b17a36a1523064e42c8193307e6a90ae74fb530720af 0x7b27f5ac177700189a9ae53b4ac10ecb988045c3b2ff5ac100feb65043fb262010feca58042fb25398ac1a5c943a0402f72e9288001ab40ac7f01be56206df83ccf0076216041975065dc1979067ecf84d06e841b7f0076415041b3f23c00a7644069ee5928136a13336849ed1dc86062b8b90af3ed8842410fea758061ea592812797f3eafd98a04006be5351dd6a16d92c100db97704a2380751ea4750ecb758048d12066b0c001fdf8c6c54d41b710e60ea9758042a5d4601065ac1af30659c19690649c19250ed621804ac0036d88c175b621a05ef2df58868125daee5f58ac11e162228196822a33a1233380ed985805e8dd843b2dc6014e4a5b943a06a16e52c1cbed98a044a8197f22a853b62b0406293630658ed9358ac100d3295f9fed642904193e00b00d65250403a5940100ed652040399494100ed9520403fb5941075fe6510906575886810a951080407215a30fe07b06200da970057c019341f4125d358ac1064bc192d06ae43b29d7592c17a401e0770fa6fd57f1a446b125d758ac10740a8063bb99484241001d1be95f0684dd83dd6c849d19833841b70819300e842a2e601a1a90f65b16f957b1264657210735e9064b47b4680dd4035d514132ea35d6c11b40f10e3063f41c09cbfd98a04889bf16c83b95c32ffb62810e84e973f0eb390bc19a9064b419696e5d281)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10ca9758058ca9ed6b042e4da8032a58c12675eb06ee01a632ec2a2db6532906a32d96812e0489fc1f7725cca4106801fcc19ff06e9c19fd4231f30608c0372e5c16a8415f822e62e70af06b8dff8f07e0019fd06e941bff76f7e930186920724a0695212c6d000ec3c19faa7ed64a044b47c8187106f882988fd78c2c419fb06e8c1a7d06ff5a7c181d00b642504031909413fd1ed3f57fd7fb0722c806194b883f2a1601a87b64b04afdf8c1851f56942a14420100531020545cc82810605240074310046a800a3a85c64b05fc43fb2a201070002fc03fb58c12670ec985804acc1a5efc006c982f1f8019ea0fe061881bb30770076425041d7fb65d24100d974504025d51010075423041bf1066a41b88ad6bc19e706dbc1a6906fac1aee068cc19a300a9644048a41d216a59281fed620907f588424100d62130419b20619018620a8721804aa803f65941fed2109041940372d9c1db6210905ccf7188424143e4327e07be3cec066fc6fa00b9745040325d1412350ec9758049fc032e58c151ea800669c7ed5fc3a419b5068e42a50c601d643109049d42286a44340069b72bae628127944790000eb9650403b2d8c10eb975804e66501ec1ec819ac060919068c01ab2bb66281712cc3b29d6016419eaa7c964a045fe9fad92810c200606ba1facc2406e86e6a7cb94a069fb2528126c (cond (Nat.blt j 15) 0x1eb9fd6b071fae5281005a41c723419f706bbdb069f41c600097421041af6069a18b01a78069d81c2207080029d50410097541055e001d50541005410204647a07e267061c003b2d9414611bb18842411374c1c7a07a3a400d6413042806fed4109047389626067f95e0ba81ab0060f0829e800441a73070d9f94184ba51fc19fd2e42e300186213e06fe15c01bf60719c32a14601067ac1ae33c1a71070d02c1ced0ec4c8dfc3b214601347067e95d0b981aac7e27be060e003590cc123e7a307aca9ed4b06172a4e810ca951805de1464c82810001d4c4c15ef06fd802a54c810ca953804ae0180adc1d03b294e015038a972d9281002069901c277ae1f62ba470067b8ad4ad0006de81b79101d41c24071957bc19fb06785bf5c94183b001b793e20eca85804efc19bf062f4e9c3009764304407084add7b007b1068fc01d90c810cbdd4e007236fb060f40128068e01aba7ae00db643041bfe2fbfdb64290480fb4662fe0741ed2af06a5be2f56f03622f6ecfdb9a069725ce810b70048c3a0dc4de4f441a31165062a41bfa0be2775fb00a9754043a0197aa7f5ac1ca9fd6b04da0d0bd22759549e99cf36d90824143f00cb96504ec81a662a933c24bd802a6140106100c985204af43faa16010a700feb9404d802b43fb21601feb6429046fcd90b9e9721ce812e7003d8ea81828 0x41af4fdb9659057a57ec19f71ae5f5cad654a06a2e55281060ff6e7d96c100bf57bccf818f9070b81a653a01386735e12f306b844f400688818f834cf42901ae6072a4cf018385ea06c88bf17b9b701bb92aa065804073d05545ccc070bc196437f1225e006b8032f2b87d62b044ecebc4d801b000cb9740432dcc6014482755e206bd0be17a8ded6f01abc339069819801b246b0065817981afe5d8067f818f4242801ae207294ce0183416f070ac1afc06da81cb106ed4a98193c0ecb97804edc0358c8410fa0f90fb3f00fe00ed3250421301352af7fb12c133004a329fb4ec17cac32bfae2810069ccc96fc1af72f15e3411067dc18ed00db965041e01aba071f4cc0182c16706d881bad32f06fa6a32e5e8100ba875042f81ab4068078072958d03e29d2d8ac10ca743804e9329fb5ac1b73d62b07fb58864100ca56d81aee2e85ba1c807006ac81c7506e94acd6e018e4063e818aa0ea06191eca16a50e817ed0caccae0c890c6582c10018b717b2e55b7007543605d72e52813245b106ba401d50c41008543406172e5281062f0036ea44106706aa41c6c063c4387fb6a5a4106280183a6e206cc0bf81b7b26c0648819e45a287cb94a041a7d0688418fd625751960b04321442015f311fbc2fc7d06dbb3f6e281066b054e6c7eda4a04016e0b137c3a8ecfba8a049dc3fb1d601)) (cond (Nat.blt j 17) 0x10aa074edb85d650c681db96519042bc2b42b0b13a0ca94380578818601a0065bbb3f6ea8106f9c1be506f8c1bbf06ef46f598cd918f58e41a61069acdd11b59a4e883fb20e0100a9544076d948641063a29ed9528183c952a075950c641c9ed65a0405ff1e106ccc022208eb41c2907e1a006ad01a3c6b46e263a1711b006ef85d003ac0f306cd41a710659c1f032e5ca013a307436a3f4301be208d801b2011006fe4036963b07126b2c23aa0f106cccfcc1c262f7066b441419b12a23fd001b2c07d2694200019af0ef06cc41cf406bf5af45a02d40069b019620773a70ee06cc07bc21360aa0a2068c8033c069ac19610761e336563706d2673a606cac321d0e012655f6078420064f1da018e07be742960b058f47c1385d2a54a81b95d62b04cbd8d41a3762907f08542080419780a1703f9e7c01f53a00e706ca4fa41bfc32a62f33f631067064ec1a65064bc18c1c418ff0ca8438043a04d403b2a101ca9d62b072a7592c1065ec1af133133207f06c843a1d0e0133932b443b29d20100eca74057a8029d08c157f72a5a41dca96190729358ac141d32e4a81439610a04fe8fdc7a050ea486810fe8438076e484241b92d61b041b73fed61090613b58a81008b08adb0b206bd06cc032e9c01dca74290403729d4100dba75047ff1d358ac10639c3b290e010ec7438045ebb3f6de81 (cond (Nat.blt j 18) 0x419201a322c4725ba4e406f88325d4e014267710c973180509d19c027706b9da941c29074a41c7e066f50881dcdbc3c81a2518712506fac1b2506ab5de5ca43983f47907ac7941db700ba87706a1ee52c14b9a73b62b041a260fca7380550ec1f1129001ae2066e03b41ccfd4398ff5cc81d81b240ee0019b7063841c4fd0ff11ec1ae106bb59fc1c23063ac02e50941202b45087d41bc1881a220019730ea67d07085c8478d8941905841ba31e21e41a71a61bd063a41d27073b01cea75a921a04182a72d8a811ac0019a826c066c8036e50c1fed942907f6e50a41db942090418b83f313a06df01d3f676074886c81da206cf01a0035948413ea2c19a773d06fb41af9344901976e5042411372a50a410eca9780470098d887a943a05d6a50e8106bfcf94f99be5cea506810e20eca738045b00065e81aec06f90ea19e81aae066902e4f84fa402ea5cc100ca9740510bb0ca7518057c4186f0659d1081cf566917566d06fb43f46bdbcc023a4641ec061b8197c5fe5f0681aaa066802d4f94e90206f902f11f084403a367537407180db99ccdbc1aa9065fc2d0ef0f906b5bc4ef820a806bdc06f20ed953804eec036e55c1668db52109041a7506c9cecae9d48241008cd9bcdb81b6306fac1be7005210205789993fb548641069c725bb56c166e3a5209063c0a2cc34022f12106d8c1d26 0x17b8068d1468c82815f5ba3d62b0402b913b22676b7e5070fc06e606f881d722fd06bd17a18b85b45a80067cc19bb2b7067847a851a906fac1dae6e506f942d47940372594100ba963044c01d6f7ab077c41ba73fd26f1ff0719c1d67075b50e02d4191f071ca7d64b048f8aa4192406d1340731a813807091bb01b7243843976c2282292221eb1ec1f33b80019ef075b5b85ea41def06e941bbd06f841cac0c1b27069942063846941e01be711d1cfec0067b8ac8032ea44106c841caa0698c19eb068c41b25072b1afc1bbb0758d0f06f46a418795e306f94031d910111712b3f30a61b22a526200742020554eb0c97208040067a4ab41caa6bb074fc1da400dba95041c79067801c7306be178019e400da96704788c4a5068ac31b7531a97d64b0419301a51ac27f4a25ea0a006fc88f018ee4e64d24797a2439001d636b777f077941b7b070ec1dbd062dc32a5ce01214a14913e94c81b340e8721805ce498f69884241da9fb6b05d7298a8187ca62a044e01a2decfda8a040074edabc7ac1c331f51637390019b45b41b7071f419b2066a81d3a6ae776076f01b721ea070c81d77066e87845d01820ca9db6b041cf2064945e86847cd1dd6fc5ec1be713725d4a411600ec973805cd403f01f47741ad42b42a46b009ec183717306ebcef89c12e4de7f6e5d241075c469c69818a05ac070))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x419365ae068b0ad12925d6d0ec1065fc197d0658d5df29f6dac1570dc9fb6b04ad01a2106a86a1f2d2c157e06a9870079c1c29077b01daf7237eb078c41be70708d0f52075c01b2f069ed1fcac05c0197b0881f83f907f01106cb9cb01c62722070887981c28077ac1d6f069e8abc1ba67b406a901aa6075b41dae7ea078c01be643c07691cb93a03d10d0f841860066e01a621a338b888bd7d19b01aa2b87d94b041a6d4f176f278665060068fe97210e81a5cb43a059957ad7a4ab81bf7eafdc8a0721358ac10019f22ee6fc06ff07801c2207794b075a41a742a900cb961041b27477168065cc036e58c1724070e81da67e2078a01d650a85218040214c90106df1df1ea81a7a069f07f418a406ef10c818a62a4075a41c7c16c23823947d23b23c26d093803068f00067b4ba5bdc1c7b23823b23716b1fc0628c18a506fdc9e01cc9a89cc5a419392710019ec075e1c8a96e10e811fa6f506fd41d7f4b8063e4eb01cb0067a4ad49b09cc1935270b8ec94a04a8c1a72eafcb8a04186f006d81bf8081cb95761fe064800067fcb8c5bc6d41bf7076e9bc41bf10e11703d1075f45f41bef075d45f819eddca95490772a582412c79018fd1fb067c419ed4b7fecb96904ad57883c0eb528c1a6606da01aee00a951204762521da5d8c1b7d071941b6d0cb751805d4ee4ac107dc87d64b041c2c (cond (Nat.blt j 21) 0x1336601d61076bd4bc1c68553062c1206ae9d901c64076c41abc2f1067e86c41e6a2a607188bf94a9a918e18c8be41c34077081ca415db03b4c880076c01abb7630718d0881aa3071858dc1c3d00db74705aa01ae606f981dad07791db81b8c898d0183006b88edc1aae5322e7064a5cb73a05a946d1ebc9c09b80076ad4ac1dec760060a01e6e070901de20728148801d4c84132276506aacfe1f52006afe10a582c1630070d0032f441d3a076a14a01c6138c062a4b06acdcf41c3d076a81ab52ea06406f841c3b073841e61076fdda41de1077e08b49f5ef42a1c4201007410204762f6293fa201c2b069ed380393fb6482412790094203041871060e499a16e5068106a91806ae18a82e10c6010637e54f9b7d943a053dc5ec0327070e41c35076881aad2e222a0658cbf019a53ed4fd667069e4fb93cd3d93dc03262018a000b9752041bb7075f9ccc1c316276292e82f14fb7b5272260061ac0063801c36732078e0eb46076d92bd2b4036e5cc14662ee4fb268066848840068981d7b4fb074b44070076f1cc1fe01e3e06fd01db400dcb93041cee068d53ec3b65d6016342682652b7064f01d351fe1f3002075e81b390c01f0070c81db8281a6414193a077d5cb01c2806f070b03f16c01c8007591cac1c2b1ef070c41df406b253dca88a8c02190941a7c864a041db5069865d6d92c1 0x5c86582c1001ae4077ccea0025d80c106efc1931064845ad3ec196506adc3b2e0e016197e02d4b402e5d08168ff1fcc3b2dd20100b7540041ca900a8434051d11dc866c0ecb548041ea0063950c5d82c183b752a04bb11a5d4a586c16ee83b521a04006ae1a6cdf0193a06ed0192638f7b606ab0dc418f61604f006ed81e3f7b81a44f1fed652905984506eedeb46981cb133c6a1303b2d4e015a200b753206dd7592c101850ddd3801aa77b51e3071f4b00b842306a3b2de81066dc02dd0c010ecb438059f5b9550d882c12bf001aad40193306ea418fb063ac4d53941bab078d0192f5b75670ea8538041aa00ecb84804cc002e61081072a9ea1e803aa10e0106eb6a2e5d2817aa4e11b8065f18caa2d95281067dc0181e6300677d005076c801d8c9c1004078f400c1e680030799400c1c77003071c80081df6001883092d00069eccfc18423a106b948071c5db41c6d060dc913d0ab0c988197b279069bc1a6b53542c334001807071c02b01df05ee670065e807c6071bd3a01def76b060d47092814c41c6b13b23b10078576a071a84e81c66077b8025d90410ac071b41a6f0af66f5ed065dc071395da018320c1c6c077b1747d0087531053a0ffc1ca15284e64e7001e2f079b81c6c070888c019244e300cdc1db206af41d6265d941c65077a41c692f2581b02241cb327c2a4613a80)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x51f5b84936827d1630065203041920062baa2e54e8108741080454e283b951a041bf74f1b8d654a041d32541620b041827072b40578571060981c34001b2f0b40b26b9070ac197d07a84182d475060bd4b87ec025d094117d07099988037190c107ad11c59c4196b1b5565070ac1caf3b97373f326f270150f10f4e6bb074d42073112915d55b81823070c400af06fc0e4690075427041cf53c00ad4392c1d320c1c01c405ef5f532e07e0a132d239074a4182b7ff070b400ad0ab0a93ec53543726d4382402dd4c01737cbed97a052d01bf606183b921a041b4187fb648641738075f14fed5364ac14b500294036e1d411d0c01d29a8b743a04000b8737041be206fa92f10ecfe01cfe073a1fd2a2dd5281001afc3e006fe8197206dd81ea306fe0196a46006fd1980193a1a4534071f81d38567701d50dc182e06e981ce606607afda98b06df9188182847306318ea2e0f58ac1b85d62b05de11d90e148681318520a04400eecca08f418e1062f418a7a4b953a04290c4201063ad4c5882c1470b8d653a04006bc81e213b606091c67c072f01eb5007543004025d84c138192e17852806fb8197206784b972a0612e54a817ec1bf4529129c1960063d90dd84281483fb28e012fd1ef47a42906ec053e667a07289486582c1075955da8f2dca81b72d61b0400cb754804d6f73a0edc8681521 0x10c186f0729c1867074dc1de7072941eae3b80fb060cdc8c1df70758c1e6006decee40329d1013fa2ea3ab001b6d06e951a419e322d5bd0749c5a4bd46d4bd81b2d06bdc1a2b0f943d00ba943043846a41b81e3d070a01b743a907bd018a23c18b60629001d50dc10b30ed00a9742041c2e00a754006e9f596c1070c043b12e6065981938282b4c69d4281bad653a041cfc01185ef51f857eeb5d52814a506babb5fd96c1074df2bb5d281001d37071e41f38061a46913c03801cf778c6948281084310804006dd83e03e50e83dc1801e2f37b06d901b66070f10bc19b41fe5ae071c01cf807bf42e5d0e012615ae0bf7216ff141c79061ac9901d715fc073841c6717b00a75300418e21a0a73d62b051f0f7650ec85380400f60f44350bb6fd57057e061cc02a55001070810436381d261429bd948424174b952a04183c47e071b81a56ed9f65b0400f14300ef076c1be15e41de8077801dbc57d83a752a051d14a584281ca7d65b041c6926c2ac43a210a069d358ac1ba2d61b0723b69e817b30fec8480400e60619560097523042a55f4507e01095bb4dc85b42d10ea54681bad654a041c3f003850890fd090029d484143a521a04329c8601070ef2bb65e81bad954a07fb654a41001b370b90ba3fb0bc3f007af81c33066951ec19751bf56f072e41d73701ea9060dc88d5c018355360a1) (cond (Nat.blt j 25) 0x522213e2fed6329052a52a1084cd8b9019a6241a66070c01f27066d032e14201341ed7f019b7066ec3273dba7429041c38005c97b2169d0e8163f431620b04c69d0281bad643a041d67001be8281a2627006fe82063a019f04b9077919c01fb3063e018e45b9005b01bb706fe41cd7d019af066cea2e50e814780ca8318059e4c61d0281001be3141a2126b0638c19eb85b974a05a5b4975d63b0418f15b20058d2901e6d0788018a03f132467a6c186c075f00161081abf1001614a2072e1ce01cbc07b94e95cd002ea5841077ec706294187d3ee072f41869441d793e260c84006ef04fc4ed2801cba07b8c19fa2645f4077c9806290fac187c062881cbc071a01cae58606d901b2e069884c02a5942010f8fed6509046fc2901e73072801bfa06ea8efc02a10c413e9bada74a059076e06062b818c1cbc70006edc4d84e91ec1ded061f41ca9061dc1c63061fc1cb73e6077dc1cb507af819f523f5ef0618d9c1ccc1e27075cc1d71076cc1e7006eac1ba7006210105100da7440418abba7d96b07fb69da41072dd81cee0bdcad8036584c111e478079fed960907fb6596416c047306385fbc1f66582a595201501afc001bad130072adca41b7d06e841839077f4183d072a41eb0067ac8d5797fb2dda41ecbfd9b052ec32dd4e01062f018aa060d2eb65d281074ff65fd96c168012a46b 0x1eca9619044505f0888eb8ebc1ee433126964183e073b81ca4063d0da0363d3295653a70f86b10fa85c743a050a40064f14e16918bdabc68400708c1c3b07da93fc5b07fceac19233ac069e4b8c18f507d067c4190e858b15841875065ac1ca50eda758040369d14100a54320402950c01ba7d62b054f40369514153a721a04193417053007aa032150e01625c8eda5a045983ac3bccd418a00ed001c311b11b30729c1ee607adc1cc1fba141a6f2b907b901852f5ba53b018af19206a9d4e81c71077b419775ee102839065fc1d236b800ca544042064b001b14f36e76b6078ad880193f3dab41a656b9380070b86b86b46c4c981eb407b841c01fb70065327053a32a7596c1069a8ad02a54c601181d6d00a5421041e2a52685b964a04192906ec5e2f5078f59f00294c84131a420a048c81da5006993a94cee9758ec1078dc3294c6010648254f58ac1caed95a06eb65d681068dc01a3071d81a3e06a881c32070981bf036277c06ec81ba82041793819202ec2e7121a5b743a05b6b3318420a0401792ee00ca844054d818fa0ca431804a16000a543605ab8006fe41c6f06fa5dd41b6b070adb068dca841a7b753961b057a6a2e5d6810649c32a14e0100ca8540419a70ca543806a12d8ac1a5b984a04b8c18f0001bf11711734b5176174074bc1efa0719c1ea6079dd3068bc1ea4))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x10b27392dca419a857907a902d4197c060f01d7c741af07b4caed85a04fb614f58ac1001ca556906b8ccb439c20a2b419a15ab073bc1a3b06307ce01da5073fc196d06f4760670683eb06b070073941c9b067d41961008a48815a01881ae207cddb07f941ce4725073b9a073e9cd58bc19a45d5d41cb61c1e62076902863065b8196c065832a3b5ac1065066067cc1a61092d0fa41ab1068ec4001b4ab50e9c8681077fc150c420131a720a040223562072c002a1d1010799dcb8197d073cc3d4b06eb41ab306b9539440d698e078e41d7fcaed84a0418ba008807dd4fd899cb01f2e0bc46c4ac3e106aa41a331a7001cac072b81d6c07c9c03b2e4c107aec1e2d065941ef9185078d72ba5d281cae984a041975212a5881dac1925cbfe98a056f00539064855f9cbd29801f95380729aeb61d28106aec1aeb77f00feb950528c3fae9601984d62b06ebb61281075c418ad001e6a00a5434041e9bd81961721cae985a046c41c20001abd06b85b073940071a81f7952e1ef200150c58106a9cbc41efc07e981fa006aed900ba945041e26077801d6807388282700a94120402a50c81064b8025504814361c026151c11a2065883251d59c41a30001c630a506a84bac282c065cc193f634001c2a52607dc41c621e31e71e50a40075327041a7f2e9063ec025d484106cb81ef3064a10c7b2a58241 (cond (Nat.blt j 28) 0x6086582c1063fd4ee086810148c02a1c9012c8a82a08420106cec1f3db82d61b06932e0a81009bd6b82a0282776b066f828b577b06ca01fb307ec41c6006cc87f8367c67d065f1e910c0fb418fc972d61b053f405ac076f32fa61681cbed85a05fc81850b00073949a81cad0a30a089d981b2377606794490db42824762763341b6324807dd01d7f073dd6d81ee176d76e066e53b55141b3f13b381b33453dc18f74952e1ca8100dcb570436d50e01009981ff05a507f07ff9d8819b506bfddc819e1120221061c55c59cc1af7065cc18ad071a41c33060ccb988cc7c9ce0a2221f53e406cbc19f543b871a050edc428106a8401510019bd07b06bec1e6b069d4b89d981cf35ae00193aa4b973a041c3d068dc0072881cba23f07807fddcec1af876b066e83e4d881ff973773800dcb95041b3706ccc4bc1d77073bc3b2e16015a906c981eb40da543805cfdd8019ab00dca57052f860c2069b93a0007cbdd81d841c3301cfb15358ac1ecfd95a04401ea5487b3e61681064883b150e01008cd5c9cfc19ae181ae4481e7806c07fadcbc1aeccad984a054f419ab066841ea957e0738cac9584193b5f3008c55c01f3f07ce41f3214ac7fb2a5a41ecafd9b04197206c901daa07a064d81afc4f207999cec1ae0066ab2b65d281008b55b01f2e0660ea06b9850a2c01a3e06690407807d841afa 0x12a775b943a051894801b2206ad81cf24780ea743807abf71e81ea7fd6b050f559402b10a184ac8ad0ad57d84a81cba270681b70171068c85d0cddfb003fb29011625ea4fb6ef7fd077d6dd758ec1099818fd5851d81aa452f33706ce802b25f3070a616dd0e8122f7eb06b914c5d82c14736bb064f49a00074b028210a0cc02e9d8410e9078bc1b693b306884bad8c41d751c1b790daf58a988802e150c17ab13407f8c1cfe52f17f001d2906d9cec439c1e2d067fd8bc1d73141b7706eac19bb444cc1b7f4e17aa06df4021508c1067f01de07ac071074e827e2001d270a0ccab01d65066e41c790098613041cae06d91ae4eb83901e2a067f18b01d7000ba871041b7300b9754042e550e010095423041bf81640d7ce952d8ac1068841cbd0728dcb9c801aed216cc02a25e45b9074f82f858802e950810b37a77a820646563c665438610a050e1c868142023907ddd0e084281a3cb82a050009f16f96cc1ab006aa9eb99818dd4ac4c01af8199d8007ec81ced4fe2fe0002ea1581074d6a1ed8ac1072c81c7806ab1ea84b01af4b8d643a059c402700a08d6e09e42c81b3206dd828317a567f775067d04cc1d3264ffd0072e95ac28275e507bc02a1df1df419e806ab0b06291691a981b2a6a70669952e60a816a7071ec1c657ad0778c8c48910e48e089de9cfd850698d09ddf832e1d201)) (cond (Nat.blt j 30) 0x6132d8a81fdb62190457f15615bdb975429041ea406a89eec3b25520143cdc952190437af01007fe41da77ec069cc1ea1069fdee1de50e9eb6a72d96817ad00bf8e069ed6ce5d2d8ac11d0f92996b3b1ff5ac100bdcbec28af063c01d6e075d818ec07fc01f785a86743be069e3725d0a4116172d92815fb2254ff075986ac1aea072991f56b92840329d18174cb62a0402f52f607fad5b94c96ac27e35335af3bb4f906bbc02f4141fea56d5aa7e17b94f806bb800c28680020a1b40081ea300bb4bc0300b9642041c6d534004a81e72077e838471002e991810885321018e76fd2819fd07dac02e5128079c002d95141077dc2f8407653000cb6540692e58e816f9472067e428c1f635be4fb001d660a2bc1e66077883fb29201068b4da8dd400a0e41df20b9641f640c02ea1cc106ec490c02e1076881a95c869802e32e62e46250a1f01da90aa075fd607cf41fb91a306dfc1bb7062f41d73073a4d99fed8c90b56e17e97e41a61234a5cb84a05db5cfc9f04085897c99bc1b2c57101a8c1a1fcd4e1c8681018841daf09ae41b3b16056e67a00af8b85881ced7d48ec1a15b45c802ba0a1a8af81dad077a42c1007ce41bfb07cec1fb317d06de402e61401179132068e8025d08c122c06da41ce1061070bc9dc9d4ea16f88278081c332cc0618cab802bd2bb7377650a0fd6fc03b2dd01 (cond (Nat.blt j 31) 0x17ec53a00543130418247632bd060d41b680eb973804183b06500d9c1835269061e53801d343b7001e81f029391c193d079dc607de41aa70a0f58841bd1060d1fdc1afb069b429a000b6525041e7200a9654048e8280206bdc1d35074ddee0c8587e95a7441ef900186413877827b3ee5681077fc18bb070857dc96e2001d41dc1e720a6bc1ae2064f01dba00cb7650419375b5dca965904f997060b5fc1431ecd6941af275cb64a05ecc183f00cb7560772550a41771158bc4787954b62b042832130077e17c01bfa6bbecfdb5a0405f47028380619d5f1ec5ec80060981933076c4e00ec954044b1532d8a815f10a0d418647aedc9721904006a060881ae97e5064bc1dad0ca3fe97cb65a041f6c4730189425ed5428315757aa7e17ab0a5a9bdc000b9753041ae5975b62b041a36441ff607da01e3c0a09bf59482412637b3db7f65b055c000627fa06b85ef4192707695fbc606d9c1f657a223906afde801aab3f67bb07cc43b25d20156e1cb2bb0cb653804032f3317cca032d90e01078e429760648c1da1063fc1aab55f911ddea897eb0cb6218041f6009fe5fc41aa672106c981f2c7f327b00cb8cb01aa97a87f90df857941b3f5697fcfdb6209046f80323075fdf9c1f3d21bf81eab543621b05f9e62d952817eefdb6529041b205643ec00ca0c981aa37b0063ec1d7934907ffc1ff7 0x106f9089256d90e81263061d818a006384c3bf5f7b73d21b0418f800eaceb4ec02f8eb81b2b060a8297d06ca41d27581d2b074d4b0a3915ac02e5d0c10b1974b52b041d23077941dabfecb62904032d8941073cc287500ecb9404dd9ab41de837e00b5213041fbd073e4dfc2801f293f0060f5ab9985d6d90e8106ee82b88ebabf72681061d97b6a16d8ec100e98e902d01b21060b81dff0a3881def396e41df70a68c29380ab00cb97605cc090a7ac1afa141da20a7078a8186f4e453806bdbfb2d964167307c8dd2d94a8163006c80287a060e5fe8182efd6521904182e1f2001de437e3a137f06bf1fec1cf80a5b81cfc00dcb63041fab68ffc1834060ec1fb10c186b0a2073077ce62d90e81002b0dd41868061801aef77006dd41efd060e8186200de8ddcdec2acdd0292f0e0073e0287007fe18a2616d92c13fb077bd9a938c186766b060f92ed8a41b7352a061801f79060fc03750a3f41df4065a8196c077917ed3a03b2a12010eca838056b01f2e0a590292b0a3d41af20ec84380420a1ac1ff307c0679588dbbd5f10e41e41b6700290ddcdd0dc4dd42962065a81de8077c019660a6f41ae606bb0a00b964704806bc42e41ed399ff81935064df6d90c2415af5b600fecb5041826feb942904d3f20609c1b0207bc81ae463462a060f96b80372369370060b41fa306bb53881931))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x1075c8fa0c369141cfeb95d64b0418760629802615041063e81b7a06fd802a15101060d01829062f00070c029af07be01e720a4063ec02a1508100a9546042070a03cc1f7a0f400fcdada52dd4e8194b653a041a233a2062f8e841aa932dce8101cdc1e2f6a4985b62b055801e6a00fccfc5cd4fd0490a2a20a698187f0a4f81cbf075c41bff2673418f2381e2d6a27a0101ec1be506dacf079a59c028a3071c58a5cb93a053b93d62b057f4012107ef018bb85b621a041ced07aac1ea7953b62b0656d8868128287d72e071ae972e0e81518320a04dbc072c0a2d80358848167d00ed6250400a8b81b6f06cfc1ef700f94f9c3dc297906fc88e829eb135061c82931072c8f075a81d3e101bfc859743a0656dd0e81062bc1e7c0738803e60f40638829760618018ea1e2071a448a972e5281071ba12dcc68107ee41b3d141e790cb9518041cbeb94d63b041c2d062aa1650c68163b02e5758ec195b731a041e316fc985b74b054610c28107e9400e90a5ac8b10f41c6063506ea818a3072d81e70283075c01beea5cb74a0418be00ee418330097434049a425cc42010639873e400ec4ecced8390ed1bd4eb5c074c41d3b06cc41d2d060c07077dd8d8485aa028ea5712018a10b8074ac1e6b077b41db3069df2dbb4ac10a1f9998035484c107f9c1d2397b654a042a41f325ad3f9068a01866 (cond (Nat.blt j 34) 0x404ed066f404ec079cc04ea060b8dec04e9079cc0060b3fb5c864100182a6ac0018295f90018283ab001827774001826fed52090404e3db742090404e1ba74209040060818fc07fffed51090407fd76f007ac19b4007a9ea801e966e007a019a20079c19a300798192c00794196000790192d0078c1939007881976007842c001e0064c804b1621012c17d804af066ec04a80658001bb064ec01ba0ea006e432e4c6010128018af012a01922012981938006d032e4860101290192c0128cfac04790659801af0f7001ee36f2001efa00eba9104007be14c4007bdd99c01a9062c8007bd402ea5dc1001ef300ba97504007bc55e407b47b0001eb700dcb6504007ad43cc017e62b005ec032e1941005e849c046d00c874404046b26a011840321cd01010fc1866010f802a1cc01010f1fe8043c065b800a7b019390118002dd08c1010f868c043d637010ec1971010eceb80439006542704043500b632504042f00873120400a6f0021884810029bd7fb0029bc007620404042e0064203040079c84f4283a0a3e029ef67400a96530419b3065d41881bbf00b621004282e00dcb2705700dc213041f7a0658c02a14d0118031484410a2b02aa47a2063901da953146c106ebc18ad06ba402a1518107e9018ab0a1b2612d8ac101089d904cc1bfe0cb95380587380a6d01d7f0a0dd1e42a548601 0x42ae10085430041ab0226a5c984a045f41ea422402616d8ec122e069dc19f743a003a9d5201526a8c754a0419f2753b62b04bc71d758ec107bac1ae72ec07fe40076d02ab707fd83b03bc1a2a073f01d78068d88561a8cb53a06a31d4e81a8b753a055d41efdc75d62b041ba8a8b543a042dea32dd28156b07cc83e800ae1690addc19a50a7ec70f2077ac2d43a97d62b048006e6e75952810094312049b819f70a3dcc542760b0401a3b9d653a042b93f400e3650e5c86810669c01a60748c5982be00ed1300a6941cff1bf1e90097432041901c320e0063f01bee4ed0a7c029f4181fe40bdb9d652a06e4f54ac1b94d52b041d630a60e4065dc1bcc6508281004dc296f0799e60ed4ac198b752a0428a50a5941f7d93b621a041dba0a9310804056727566e009d1a9402736f3009c819e2009c5bf8026e063bc026dcb7ed6b040061f9180026ca8cb95a04026aa8cb94a0402681760099dc8c0532a5c964a040264a8cb93a040262160014a5d6a58e81014ac19fa014b9ad4052d062e4052cb74d52b04023aa3cb92a0405282320149db98052622a0148e5ced8ac10148e9d2d4ac1014845d80520070f404ff066d404fe075f4022b3ef008a81dad00183c3e600183b076b40060ebfb5952410018384be013d81e6d013d419e2013d01e6d013c81834060a404f172e013c01e6e013b81e73)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x428ea06ca87e07dc9e55e41f3c07b805c15e028e4077a07e5e7c1fa62615ad13423d0029317ac0aac42a23075f6db594a81129266fd521090403b595410e900fd655041b713333350fea8380400a59c292b0af941fe7077cc2939077ec28211ba0f807ce54c07244067cc28c1dbf0a4b44d81b6906cb41ee526f2e10f60a494b802969077e56c8215042014bb079c03ca4edd0681006dc61720aa981df80a580292807ae02aed0a0f86d41aaa079815bd1e01aa30a7883aa0c60147d00b65320499c296606da81b2c06c9018c3ac013e067e13a56e55b001950dc1001df3069d4293b077d54b81aa816122d076e44bd9e83b01afb015fc1ca207ef81ff80efa8b643a04513d13953c5ae4710e95b513f00cb655041f2e076d82aa012c07fe03e42f72dbb56c106a92a7b2de81001fb907fcc1d69077bc1f2b4e1a8b653a0558c01730abb81eab0a2bc1bab0ed07aa428ad0780afd85d81d63075841d33a84b63b051f2a0ed8ac107c9c2ba10a6b428b9121a4b653a041fee07ed01efe078b81eb20aa802a5042010a2bca075847b460779d4f9713507c841dada8cb73a069325ce81088901f690f7570220001af606be819ff0fea848059d08ac00a6ba5d6d8ec1067f01ae8069f81b2f06bcc1e390e22fc94b731a06a32dd6810bd001db80749828ae06df83801e7c0a0e028a0079e87e01fb8 0x42b6f0a3b0287c0a2901ef2067e51c47cc6b81af707e901e7813b7f41790ab801da800d0a19c4f858c1c4aa8193006bf81a7e4e1002c73076e81da6069ec6e01ef0a75b63b0428790ca7548056b36dd4ca4106dbc1b6d0a284ddc06429a8202a2807dc8286213913e17017107c1828c2882aba076da62dd52810a4069db2dd4ca4136e06d0ec754804287ddc7532904dbc01bf0acb89c469945e40a0f47d01f6d0a08c2bb80a38c18a9060e41eff07bd4032a114127e0a2c07dc02790a0842aed0a184283b0ab841ce51b34d20c7a42ae50a8dc1db100b65240550a6904f49e960666028a60a1c83fc18cda8287836c011401fff0abac28391f213007dc55a060a1d459c9b8594317b5277c1d7d5aa07aac286d16c97b653a041aee07b880396f81e317c6ac1ee100db97504286a0600a05f4643d21b04bd1798297d0028345630aaf01f6c30b0a5e82bfa07fe81e260a5b01e2e0aae87b41f6412b0ad8c2b3b2a22f427f98b753a0468d90a9dcbc80190c54107d99a0a5e81e2aa75b64b076dd50a4144329d4e010ea7538041b3a06ce0286c36236033f26bfd64109071d7592c133a0ec7538040075b1a0aef828f613c27a07bb81b2c001fef0788c296b2670aaec282f0a0a42aaf07ce41cb31251a10a4cc307d854e090aac46b81d6b681e67077f53ac2bbb0a3d428f313b0a94308041eec) (cond (Nat.blt j 38) 0x42aae2030a7989906c01db80acf06ec1de41b30a2f01f201ae0aec41f32068a870a4e828f4064ec0372a141064dc18f56b906880bc41838006e41de21b10aebc1f300a5e01df20affc2bf706d8029380adfc1de0075906c0296495cb84a041f6107cb428f90a3ec1b7f07cfcc903b2612010aaf018a03a1064dc0069e018fe076f41d3f1ad0a4f41f3f007e46d48c01e76063c81a77074d01dbc1ac0028790a0fc1fa93092020c6d07e01e75069d802e94f8078d829a61ad06de81f3c00a0a1dc283d07e9c71830a685d22e17307cb41f2f2ab7e60a3ac207ba55941b2e069a41e732ba078d41b262320a68c1efb001f2e0a3a890a1d8283c07e9861402a10c0107cadf90aa4297f6c2a3b22c16c2271bd0a8e41e41ead06f8c1ba507ca46d05c05a88c0ea8193e0b106ab059c1e714ef98b743a06e7590e810a2bc0079990dc1eb407b913c86cc2bc05c2a37107d0029d4d410a5e828700b1f41de42702e9076c0296a0085312041b7006c981cd3bc1ee106ef41b7f16a342c42ac1caf069b059c1db10a8b46841eaf07ccc28c29310aa0140a8d02a3616a0655f5082c7b077881aec241dae06a8caac780d2800641ef4c2a330a0cc88c286d164169181ddfc8724c2aa0c1f230ca8508041e740a3d05f01b6e07cc000a1ac888283127f37f36b06498898000975350428c1e290ee002a2e1ff 0x42879075fc19640ba142aef2a50a89c9981e310769d8e429a73e607dc42b21eafdb9a04d9c2fc1c2e1e90c1a2262ca85b62b04ac82c380a7dc1ba12bf002b7c42742843700194297f076841d7b065802a2b00b9421048fc29ee17d65032d00ca8730429e107da42b270a3dd20a79c2a7f0a4e429bf07dcc292f2ef0a79428b10b1fc2b231b2a8c974a054b02b72141e300768998c49c4f020b9070a06e46ac1d34072b04248067f01d322800a794fb4bec1f3507dec3b260e010028f30a4d5f1ae072dc1d336ef0acb4ac0a3f4067e0a841ca3002b6e0b1e82afe0a7801b6506ff81f3a06f886d42d45c41d301232b9a8ecb4a041d291a07b420fcaa3215281071f819f5a8cb54a041d2b124edd4a815fa067d04964ed486814f8133001ca20a2b06c41eea07be84ca4edc8681002af20abc0bf01cec0a7993a01ea40029b707d9c2b7c0eda838042bf722f0a6f85b42af807d894b0032a0c815040c28e706eb660ed8ac10a6e0007db46ec6f81deb079cdef93ec30aacc0077b05a8182f12c060c069c02241baa8d974a041f261747a47a506fc323b652811a412b00c0b0942bb70a5f8293e1bf22300a9746041df70779c1d6b0aac42aab06da06d8297100db971045c091429e82660a2f86c06c81dba0ab8820c1928064b81be806df45dc01312b106ba44a868000b084297a077d01b651ff)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x10ace81e706a3672854b62b047a81aeb22206cfe0e5d4a8110182a839521a041a390aed50e4842811b4060f002291a1078ec1bba001f09dc2a261b50710683653280a7f8fd82b600a6d82930076e01ac2a20381db2503b4407ed83071883cd53362c1fa40a2f9ac029ba843b60b0400acf81e8292e06931200c9832041fb30a7ec9d02a231b206e3f307e8c032e0c810a8f950a7f02ab40a6c829f40643613240a3982cb42661ef00dc6230720f58ac1075a029b2075f82a342b20ae982afc181a300052105049ea52dd4a810a8d01d720c3ac1bfca8ed54a046987b84e01d7370007db8cb01b791b6076c84dc00abdc29650acd41c429250600a7d42aad26c0a7ec6a8199d33a07e84293d2fd1fc0ab8d9d4df01d615c1db34c3a01f6d32b063c01b781b506eac1db195cb74a0400accc1bc29237829f30aaac29eb26a0a7e46a0191b33807dfc293b2fb0a7c428bd0b2ac2b2f23d0adf42aef065902c7700a974406a1318ac1070b41f6906fc47903906804c81d3959462d0689c20a7b59c41e6b074f41d3f4cf002b3006c0a481b0aaa029620a7a099c29f61a506160cd41f7c0a4e029ee3e607dd828ba0b2a06ed8b8afc2b3a2bd5d0844dc32e1520152a00db855045901a23490074e800acb41a428fd6029ed0a68c1da50a4fc99029f31a279533207de429350a6f429eb3e307dcc28b7 (cond (Nat.blt j 41) 0x400b43c80a5a020b2f02b3a0b22f007c802a72002cce0addc70a59c2882aef2bd73b621a042a3a0a8b82cee0adc86ac6b01f660a4a24ed94a8106eb42b230a8ccab02a3b1ea0a607d33d07f8c29e7077ac187837a07f84297d0a3fc3aa4c60142a83b621a042a2f07edc1a0b881a59d36dd4824107da04941c7422857866e0630080ad2a80a8dc7982881e4dd81fbd0a5e4ce48e07a02a2f07efc29e30779c18740afd029650a3ec2ce90adb47f08849bc1fe907e95cac3c003725dc123907b884a03ea0c601071c41fb717b2be0a0ec7d01ba71af366067b2a3f6d6810abf0bf02b7a0ad9842242f8b53d62b049805a00254c401002b631f407f8c8d01ebd06bc48c41e610a8a41f7107cdc1bb523e16d0ad0ab955e42f41b3606bf199c1e7300298a842a301bf07b07236f3320a8a0b26807f881fe022c101955c02bb6087f419740718819b6066e000a52a00a8bc6f81e81c4db8a0c6ac1fe122d22b2323312300e807ed429711e00a89cffc1faf0a3cc2ce10ad947d0aa4bcc1b651b823c1b307b9c1ee316a0097312042b7206bb81afd1a5067d41f641791fd073b99905bc2b600acf819e52e406ff48cc1eea002a253fd07eb41fbf22d078f41aa523006f36c07ecc296f0a7dccbc8b86f828f10a2cc2b670b2ac2b2906be01af56b70ac8c1c691fa06d8c1a7c2331ab0a5f4025d0c01 0x10a6a818c5942ab42bb0a689acc1ee40a2990b980b4d03d83942c2e0a6f08c02a30078c829b80a7901c722f00b2e49949a829f40a6b03aa5d2010ea9438046b4ee803fae9010af8c2baf4af1c02e9d4c112a07af86d96ec3a950e0100ea754051e819be06aa41d2c0a6a9507fc08d0297aeafdc5a06a3150e814f8003b41e230ada4297969aa82a3313c0aaac6a9ae428f70a3e7adfd96c13f9074db27add28198cb74a04f067f029a40618002d60b49c3a4297d0b80b084ab829ab2220a7fc1e230a5d44e1ba02aa72e30b2b08e0a8c3a90c60107ad81e2800ea7440428770a8b4ffc40abac29e50a5f662d0c6813ac47006dd419b407ac828f0076e9a98fcfabf6d2810039029aa1fe0a7f81e20066fc1dc29780a4d89f81fa0078901eb21910b4882cc29ba1330aa888cc1d3a072908ec8b41db80cb43180656d0c68100cb744041d2b0f907ab41b70095431804e981d760aba81a3f334002fca9029f5077e429730a4c429a51f90a7e41dfb0a5ac29ad304b82a7d2b922ea5b621a0460ab902ae2070e018a50eca518043277066e01eab077f41c2a72dd28106ee01fb80acb8bbc2868067f43d01b6b07aa002a00a59c2eea2d886810a5ba62d886810aafc1c330eca8180450b3d829c2d760aef0020c40810aaec898de8297d1f107cad0ed886815a867306ef6a32d0e812b5071d41da722f)) (cond (Nat.blt j 43) 0x419372f20a1d81ef6079b89b08b81a772e4c8ea97a043aa5ce0118286c2b6067f81a60066e08e42bec07b882af007bb83aa552010a2e41d77739521a0759484241004b01e6c081e4c982cef2f82f60a0b85bc99429b823f4b41b64b60b19019fa001e05e82ae93250b3b82d6912b27a2f00a99429f10a6fc29ed0799c9943e89902c6306d1c1e6b4b3070c860a8a429e160fc52d42be7067e418ae23e0a7942a2fca9db7b05d52d8ac10a6cc2ae9a8c743a041e6a23aa9cb54a052c02867075850fc2931001caa073988e49f400671250a7ac8fc2a3f07984ba829b10a6e41c85d1c902ae30a9adb881ef30a2d50f501c036dd4c100b7545042be10ab8c2daa0a4b4292f1e0430226075b47a1a0a6b429b50ca06fdc1c7dc97d65b0419e3431065f80073842821278061d81dfda9ed74a0402829b306c0b4f43fc3b82dbd0a5c572e40a6adaf1c801a42c2307be418429f516e0aaf49b8513707bac78c4082bbb06980f9430a7fc1c7900ff41c38065f41d3e072f81ab727501f06a16c0aaec3f429b13396fc2f70668c19710738c282d2740a7a41def0bf0029b006916b0aae84d01ee80a7c802e5d441742d390fb0ea0b0ccb8029bd2340a7848d42a35078dc29a76fa26a2eb07fdc2d03c432a5d201065e403f6d9410ade41c73070cc19e73f80aed41a3a065b6a3250e810a7c94d62b040 (cond (Nat.blt j 44) 0x12b773107d882d23066c803b298410a8a403fa99411721fc0b2a81b6206bb32df996c12331a42352722e8079b72df98ac10a6e8282c63a0afc82c320b39cbe0c94afcac8ed74a041ea7819320a04a0ea8108048a8b721a0509c1aad2e100c8534042c27b54d72b041dac01f0a294bbd44829b30b60a1ac29f57260a0945a46e1da18cc2beb1f30b0accd428610b380bc4ae08b829f30a1a42a23062fc600c85440419f006aa723aa4e810ea8508041e7e859320a0406828a02ea3cd0a198cc0283c0b11b37632290a7b828640a7f818ba0a7c1c841f320a3d1de85907b82c7c0a8c8c9c1be20a7e8cf82d272b800ca85206172dd2813fd0aff82c324fe213b01a30101bc1d802a550412232ed17400db955048901af90150a1ecb9480a184cac2837062d42b029eb6fc07cb428ef076c44fc7a42c770a9d41e790a6a42aa51ae73e2b30a4c41f2100ea944041af806bd01dd0e5486811ff079c45c32baa56816250112fd0a1d41a6d0a1dcb8440a80a0f429e76f807ca428eb076b44ecc949d06a9ce8abf27a9d2810aed81e7006707bf29d6d8ac11a406a16c069001932faa5e8107bcc1b230029ec0a31a5330136079d8bd0ba0b070f4614ce0f890812f81e6c00eca93049b818829f70c2c650b884ca92a04296a004cc1e732ed0a7a48070e8cd41e690600ac9403aa5d014ba26b0a7d02978 0x1321178281d692e74710a3ac29ed2e8066b0d9c4069d41ab7068be172a52810b1881f380ad981f640ca954804292f077b41e01e400b2d049c1c429ba0028a50a4dc4d8e9403320a8b828a40a9f82cf70780a2f8ca03bc2c22063dc7cc1a7d0718818bb18be4532d072a41b3a0b0f820698c1ab2069c02cba073a41c33070d002f8101ca807dbc2df40770a2f4c9c3b87c1e80dec2d642f5068b819a107bec1eff6b00b2c41a6f06ac432b01b400ca754059a4007298ca9dac1c730a6ac1c3d003acde02d6117e42a16f068acaf800a1fc1cc3a8ddc5f4bb0bc42be907fc428e10a78c1ca42be4292b70a4b41c79068a8c982bef3f21ac06ec06fc2bbb005f08082a280a1f82a01f3837e33607ac81fb80a9002cf20710a2dcc8c707eac533e06fe43a07a9de85ecbbc02ea11410e143507ad0e0b1a8307d99ce820a7741fb60b3005e4398dcc19762b20a2ac1bc28b532e1e877816f07abcd9441bc2bb2f60a7bc2b5ebc02e70b3bc1b828b4320101fa80ea8518041ab80b0cc5dc2f8b0e43710a794cb02b37070989881fb3819420a0428c1eac002d2406b0a2c4bec19b30c2a2b10388791dd0dbc5d4b90ba4181e0a1dc2a630a8847fdcc82cad07d8c1b6506bbcd27614ae0bb08dd4846a028a32390819fd4c1ab60b0c54c41b2e63e076c400e106a0a2c0be9f7428760a880ba078ddccc))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x10a0ac1b6d078bd9e5ddc1eab07e8c3d41c660f706be01c312fa3ea067ec1d3506ba801233b01c28e80aa906d83e43f4895ed5d07bc02a24066cdb0ac0a3c8dacc94ca842f01f9181d760a2c8ca4a98bfccc02966072c81c740a1802c28141f830a3903e8fa51c41af70b2982234071942bf407e889c0032918488ebc6d43f032ef2247b4701eef0ab0a3c4da9a141d7532f0a0fc4a8ca43a0428b00a88828e60aa883dc28e20f83e746f1f72a473b3e50a5910a4c8c8d9a987d81ce3006cc480eb44066c0bb02a428ef3680b5d8cf8ac81f6f43f0ca81080419b10a0f019b232c006c43f8eac2066b8ba869c3e0881ec1807bac2d742eb2ec072e01cbf0a0941aac6f767307bb4287b6e82b732b066c43e801b00aab02a3c0a2c8933b072dc1b6807df870880a0901cac070fc2c2207df12ec1c3d002a3b0a2c42aab201b670b1ac2e360a533a060b4bd41cb607df4d0b0bc6bc1afa06c98ab41f2506d801df7071b42b6b0acf41c3cbaed94a04036e954107de41c3706d983ad50e010739828a200eb954052a800a8d828ac0aa98306d881cb13350a00f71aa0b3881c3b070f01ba8073c42dfb070e12d41f76070dc00a8d428ab0aa94206d842c650b00b3f81fc28e532f241a77069a81ab9002a3418707e0a390cb83d4e882d6b1f71a807d910d0b88025d0dc13653613393302a30a0bc1fe3 (cond (Nat.blt j 47) 0x10eb004dcf91b0a3f02ab81ea339081b2b0b2996982a741028ea0aa90ab81ba36b307898006e0c28e50bf2e50619ccbc29253711362387e8068b41a6f0a09ea3b652812e60181341e72710ba94f842a350bd2e322a2fa7a41dfa04c5607efc1eb907ed41b3e07294186532d0a2fc1b322367e66b10b1a428f90aad419e43200b3fc6f41bf0071d01a660b19f6dc8424107ec81d2007298b90aa8036551411b900cb545042064e99fc1a6c6ad2ed5a00b2800304c078d426d0b3ec2e428ff369332068dc1aa406c90c982c7f54cb72a052e402bd0b7484b8890bd1df81faf06ce01c7f2307e00a5c5fdca0065217042e33060f8c98f901ca31e006707be8ee819bd2f926a0b3e02a2e7266a20c6d81881c6d068fc2c6057007eb01b362be661232bb65281068cc01be12b22d7bd3c1941ef86a00b42ba2212f177b07eb0296e7f43b80a8b0287a32d2600630a3e8dcc1d7e3ab0a6e803995141142a670a2f419740a9dc032a510107f881e300094310041eaf372a8b431a050a0906d00498ecca0a89c2bcad47f0bb1dd828753bd0a3d4d84cfc8a1ee0ca0cb4b949f909c1a4bf0282127b1ec071a03e81afa3f9069d0dbc1a23006e049489dedc97c1ef23b20a899d0ae0a3d0d80dfccf8c9cf981fe80ff070c433bc2b406bfc1b23071ec7ecaa01be12eb072d028b47750b0a83faa0601 0x41e760b1d8197d001ff10a3ed4fd4f02ab707d8d4ec2b690a8b54c0038eb4fa8325d0e01068801dbd33a06ccd4f4197700d302be00a4882aee3e80acc939cff829f80a898029d51410a06e8101faf5bb6a9072b41af3feb6219054e82df3075942d36077a819740a8d81b30065d60f25ca810779c0242aa80acb938c2d300b2e01af05634e206cf47a02ab006980a9828f40a1902cbe065c81f340b606a90020e993881d750a3e41aa83ec0a3cc1d223af07dd41fe90a8842d2b0b1f42e6e06bbcfc1ca908c1dbd07d75cb63a04ca40329d58122e07f95b881f770b2d55801bb106a842af5065bc292b0040aaa8010fa400cfa80081e2900d8c7d0584fb82db70ea0a4c0de81e41949f819f10b4b02cb632d3ec74306b88dac1b24076d01db6069f0206ad42c87941b350fb0b2c01d0070236a0e93b50a4b4292f3791601f306427d0b4ac1ae106c8c1b25076bc989fc82d6c1b207601b13f1f206327c0b4a8fb02a600e80a4b8de8ddcde0985fc4d84d98bb88d4c95ebc1fe006da527f314bf8be0add180036e51412f1334078ec283907b941be12b313d07acc8901ee32b500b5423072d79d2c10b2acabc1b3007fbc1aaa06aac038ba8391f13b2313217ab07ef01b65072b08f5fb4297e060907b89e02d265c018840c10720a9dc7076b4db8407ee429f77ad0eab75d61b04bbd0e5d4681)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x107de82b3e066cd4901f740b3e82cba5f9146079f01bf798b543a0428290a99ea75d528133f001f333393eb0b2dd7db27b5d28100c9544041e7706fc8bf428250a98ee75d528133b001915f81b7806afc1a7b22b0a1d4cd400630ada13f41b7e3323fe36f14dc0db82c300b7ec357e0b2b82076c19a0292e07ee819ac0afc81bfb001882c2f0b7e82b674fcfeca7690403fb29410b5f14842b3313a0a4d4292f066a540a4ad107ffc2ae726b01d06ff819b501e0b8f41feb0ad8d3e02c2b0b7d81a31301fed3e23ef3e3068c01e310b7b01df33714fb06af825730b5855b15b419a70af0ae06698071d37c06af01fec3e2077c8f841e3006d8819a706ae080abd84371082bf007f882cec57b57701c3e0078bcfb41fed142ac32d95201142a3a00db42a610a5c42d350abbcd981b21b62d51b042d643ae07cf0197d00ef01e2b3e9520066901aff07488007fa0ed81e720669c2aec36306bf82d620748419a5073d80541fe53bb077ac19a006cecdd41ab53ba078a4f9cd8cdd0da01afd00db625042abc0b5802d3c00db521041f3707ee42be707f941cfe0a337f0a99c197806688da019a4066802a3353f013482c200b7ac2b384ed068982e323b13eeba7ed6b042d6a0aaf4b0ac944b02927078ac1de50aac42abb133101ff3182eaa07fc5f948eae9d4ca4108197a06cd81de0064b029b2 0x1090d01aa376c2ab076a54d400a40a0d428ed4247bf3ea2bc0a58c2a6f6260769c186f0a5ec28650ac941d28a85b74b0400a20a43cfc42e240b2d5ea820a19428eb3e07bd3818605a70028428d0f02e233e306bc16a0e3f04eb4344300718828fe7684360a2b9090ae4f846075f419eb07a9800a20a00b888f881aef5a738d07ce53a8036c84c13e728fb82ba653b4390aca01dee0b6ec2b360add02b2c32d2428b00a3a1d9819e9071810d01da30a399e9c4a73b21b041df50eda73804400ef8e96dd3486c1061e53f90bc2ca80b391ff0ee44002dfc3bc06ba41a6e2b9a74d21b04eacad90b54982ca67fa0b38aa75952813b6001e42df93b906b982b200adf94cc1de60adb14c90c42af80acb8efc036d8cc11033e50b9dc28250b1942e30425073e828390a0dced0036d94c12e80b2a09f89f49fd7001d95f01bb106ec02df6001d01d42e740ade94bc2c620b8b580b7d4ed4efc1ae236406ec10c08d0e842ea65c283607ea0ec6d9758ac10aeb5a5bc00dba71048f4eaceb02afe441b782429a206ec41d243ee142f200b4896b432148601082af172f3c2ce70029660a5da16a5ca810acfc033e06eb50a8ded107e882ba807cf830a0b81cb006fec1e7e72b5fe54a972a042b2f0a58c006b33c2373a6073b418360a5881bf60abb02822183b650e0100ce9098ddcd07ce82b780abc81db8) (cond (Nat.blt j 51) 0x41aac06ce42bac0a2f01af02460a3f8443d466441eac0a3a17841a2112a068881bbe079a02b12b8fe01b382bb3bddb63109040190c4c1002d82d42cf50798c2dee0ad841b365bc4a70a19428fd1b00a6ac1eaf0a8b42b355be0aabc19ff06fa81bbb074e01e650a1d4325d5201002d02cc2cf306cd16e82c3b07a9d6f020a1d428630768c6b82cf90a6a42a35067f419af06ee41e63002cc2c96e42c3a07a981fcbc02ce40b3b01db90b3c81b330b3b82db046006a9428e2067ec4902b68067f1094f8c1bb80a00798829819ae4a83f23a1326b975209050802cf7067d81da13e6002c42c02cf056b06cc56dc2cec0b6b92d450b3882c382ee07a901f4446243e06a8c292c067e44882b663e107e0819fa06ed81e600a43f0324060acffcf9419f5002c0fc7f6c842412ea53a0b1882cf6062c56ec1d400ae0ad0b3b41b2e0a1bc283d0a3d46a1f9c29a33f30a5ac186a066a96c41e3d5ba06ecc19f7002b42cec078e82de50ace159c1b2d091f8283c0a3d10ac69d1a029a207a982b2c0aa981be10b4f01d2f0bc9c286c07d2b5002b02ac28f10b3ad5981b2c0adfd2b50c10e41aa8079fcac029b111dc429695b13b0007431104fb01b2a067d01bb0078e8fa8325d0601010f01dab0a2d216a5ce814f53e70029d3492a02ea60a0d02e273ed3e73f4401af45ac1829b64220a2a81abe1028ec 0x1003089070dc011207606ec00102141b7e0050a8f4018d47a00528d63400512a2fb0044a70040c4a0ecc01019429e50040a2d00141801e3e0047dcd400c1881d6c00606307bc001818429690050ac0040652f20030b4f80082d3f003e555104cc153842c3a07bf01ef40b8f42af4070f03b6612015fe0ed9748041ea40a1f828a807b882da607fe8fe16e01c21ecfd98a04044c0f80f94cd6080abc98cc7463142be20ae816c81bb00c1b6806dd018bd06ffc1eae06cf02da4078c17ac1be00b8881e33a3c872a042b2700f283dc3d102110c2be01850abc18c4032e1581074dc7c58941bb71ec0b7f405080f32c3d471030a890cad1c91c02abe0a28828780b7f02da006ef01bb6570623079e81bfb5b2ecfb98a0402c3cd2603c091850f10abb18b42bbe070b819780a098b856c02c2c0b2901ce82bd733522072fd0b01c320ade828760a6f82d7e06bdd5b81bf90181191c1e3f0a884196347206f8d0ac1ea306fa50f260f58ac1007441cba00646d008401dfe0081c1dfa0080b68c0242d640090a1e40212e80202e320080a298024a077c80292c80251c00212b401d1a00182be40050b0940102eab0030bab000c2f41ee00030bc07b840082e27002e82bbf574081a3a0a19c2bf14370789c29e9002e42e02bbe5730b2982e710bae028660650b3e16fd3))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 2 6 9 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,false)],[(1930,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x405402e6184101700d9765040540325d94101300b97650404402a5d841003880361d8c1003800321d941002f802e1d8c1002f002e1d841002e802a1d841002e028c0261d9410020a00020b0002d01fc0261d8c1001d4032e9501001cc032e948100300ca9500404000000fc100a9856040400329d50101f00d8752040740321d48101b00b87540406402e1d48101700b87500405418c02a1d5010023804818002a1d48101000987500403402e1950100b00b86520402402e194010029c02dd940100294029d94010028c025d940100284000027c100876500403402a1d10100194021d91410018c021d90c1001e001d9508100000017c100cba3204000000bf0402a1cc81001c001d94c8100000007c1009872704007e00d962504007c00d962304007a00d962104007800c962504007600b962504007400b962304007200b9621040070009762704010021d894100000003c1008762304006900964240400670096421040065009632104006a00a432104006800743250400660074323040064007432104006200643230400600064321040780150c8410000000bc1007651204048025884c101500942120404c01908481011006421004014034c840100300532140402cd004321304010025881410000002bc1009620304018010c80c100000023c10042102040000007f0400001bc1 (cond (Nat.blt j 2) 0x1009d43b6e9201007903f2e9201007883b2e9201009bc3b6e1201009b43b6dd201009ac3b6d9201009a43b6d5201006e032e952010021b3006a86e02a1d5201009883b6e8e01006c43f2e8e01006bc3b2e8e01008f03b6d4e01006ac32e94e010021ae005f46ac2a1d4e010069832e90e01003a82a5d0e01006942a1d0e01004c82a550e01004fc2a150e01008ac3b6e4a01003123009752104016d17b0a875280401760ecba180400879c01681760a875180401740a874180401300a8541804016d0cba3180400b10a9731804016c0a873180401280a853180401f10ca42180401ef0ba42180401ed0b842180401eb0b742180401e90a742180401e70b642180401e50a642180401e308642180401e107642180401bf0a542180401b30a732180401b10a632180401af07632180401ad0a532180400fe12c0a875080400e80a854080400e60a853080401260a872080401240a871080400e00a851080401a90a421080401a707421080401a506421080401a305421080401770a3210804017505321080401a000edba40400ef00dcba004017c00edb9404017a00edb8404007c00ea98404007a00ca98404007800ba9840400e600ca8700400e900c98750400e700b98750400e500b98710400e30be00a98710407c03e6194101d00e98650406c0366194101900d98610405c02e61941 0x40324b9872190400a1dcb621904037ffd9621904037ded9621904037bdc96219040379db96219040276d98621904032b2f698762190400bddba7609040071dcb94090403252f0987640904006ddcb920904006bdcb8209040069dcb6209040367fd96209040365ed96209040363dc96209040361db9620904023ef98620904023cd9862090402f12bc98762090402ba9874209040236986420904033c96432090404f72e44241011dcb21090402b0987210904032df96210904032bd962109040329b962109040226986210904032d0fedba804027c0fecba804027a0b30edcba80403270fedb980403250fedb880400ad0edc9880403210edb9880402ff0edb9780402fd0fedb680402fb0edb9680402f90fedb580400a10edca580402f50edba580402640fcba580402620ecba580400790edc9580400770edc8580402eb0edb8580402e90edb7580401fc0fea7580401fa0eda7580401f80fca7580401f60eca7580401f42300cba7580402230fe87580402210ed87580401ff0ec87580401fd0db87580401fb0cb87580401f92270fa8758040084e801f62240ea8758040084e401f32210ca8758040084e001f01fe0ba87580402a80edb6580401ba0eca6580401b81f50cba6580401e70ed86580401e50ec86580401e30cb86580402610cb765804023f0ea7658040000004f043b729201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012d7f6e58a41012cc6cf72e58a41012c48bf6ea58a41006bf72e18a41008a7b2a18a41006af72dd8a41007cf6e9d8a4100eabf65d8a4100ea3b65d8a4100e9b6e5d8a41010dfb61d8a41010d7721d8a41010cf6e1d8a41010c4ff3e61d8a41010bcfeba61d8a41010b4fe3661d8a41010acfdb261d8a41010a4fd2e61d8a41009c45c772e54a41005bf72e50a41007af6ea50a41005af72e10a41005a772dd0a4100fa3e61d0a4100f9ba61d0a4100f93661d0a4100f8ae61d0a41004ff72d90a4100cf3e6190a4100ceb66190a4100ce2e6190a4100fb4ee261d90a41007eb6dd50a41007df65950a41004c772e4ca41004bf72dcca41005df6e9cca4100eb3e61cca4100eab661cca4100ea2e61cca410049772d8ca4100c8b6618ca4100edce8a61d8ca41007c36594ca4101093fb50ca410108bf650ca4101083b650ca4100ffb6e50ca4100ff36610ca4100feae610ca4100fe36dd0ca4100fd84e6e9d0ca4100fd0dba61d0ca4100fcbf590ca4100fc3b590ca4100fbbed90ca4100fb36d90ca4100fabe590ca4100fa3a590ca4100f9b6590ca4100f92e590ca4100f88aea6190ca4100f82e950ca4100efae150ca4100ef26150ca4100ee85e2dd50ca4100ee05da5d50ca4100ed85ce5950ca4100d8f6e1d8641002af72e1464100cfccaa61d906410029f72e4864100c9b661c8641 0x100fb1d658c68100fa9d650c6810179958a1e508681017921650868101788f91d650868101780f8596508681016f9ce508681016f18e508681016c0ef1d64c868100de150dd86c100e8d4dd9068100dd151d8c68100dfd4dd88681016c0df54dd0868100db550d886c1016b0de14d90868100fd9d6e482810128a18a502c1014dd48a1da482c1011fa192482c1011f218e482c1011ea186482c100e81d46482c1011da18a442c100f99d650c28100f91d64c428100cd950dc82c100dd945d8c28100dd145d0c28100cc151d8828100ced4dd8828100db945d8828100db145d0828100da945cc828100ccd4dd0428100c9151cc428100c8550d882c100cb14c5882c100cfd4590828100bed5188428100c994d884281008cff72dda410139ffb61da4101397f721da410138ff6e1da41013848af72e1da41012fd2abfa61da41012f52a3f661da41012ed29bb661da41012e52937261da41012dd28b6e61da41007ff72e19241007f772dd9241009976e9d924100ff3b65d924100feb6e5d9241012afb61d9241012a76e1d92410129d1cbe61d9241012951c3a61d92410128d1bb661d9241012851b3261d9241011fd1aae61d92410079f72e152410079772dd8e41008b76e9d8e41011dd18b661d8e41006fff72e4a4100efffb65ca41012effb658a41012e7fb258a41012dffae58a41) (cond (Nat.blt j 6) 0x101196e9f592c1019ea61f592c101ab61db2d2c1010fe9dae52c101aa61dae52c1010ee9dae12c1019c261ed92c1010de9ee59281012c1d6e59281010ce9ee19281011b2e9b64ec10199a61f58ec100f8f2db50ec1010ae9dae4ec10198261ed0ec10109e9ee58e81012b5d6e58e810108e9ee18e81010869ee50e8100ffe9ee10e81010e29add0e8100fee9ed90e8101285d6d90e810198d8ba1da50ec1018b21e590e81011edd6590e8101a9f25bb4ac101a96e5bb4ac101a8cfeea5bb4ac101a8765ba4ac1019ff25b6cac100df72df64ac101082e9b64ac1018be1db64ac100ddf2d364ac1019f2d0f64ac1019e9d0f64ac1019e190f64ac100dbf2e750ac100db72e350ac1019acfa6a5ae4ac100ece9dae4ac1017f61dae4ac1010a9d52e4ac1010d5d4ee4ac1010c994ee4ac10199a90ee4ac10199210ee4ac101989d0ee4ac10198190ee4ac1018f950ee4ac100dfe9dad8ac1018e9d0ed8ac100dee9dad0ac1018d90e9d8a810178d6ba1da50ac1016b21ce50ac1014a218e50ac1016f56a21da4cac1018b0fa950dd8ac1018a2eb50868100dae9cae46c10109a5d6c86c100d9e9cec86c101089d6d8c68101081d6e4868100ff596e48681017ea16d08681017e0fe9d6d086810169d5ca1da486c1015c21d2486c1013b2192486c1015b21ce486c1013a218e486c100ee5d4e486c1 0x14a300ce99acd9801d90c010a964380481745fcd964209059b0f84fec9e58d0294c4201317420a0403aa1fc5fcd98542906617592c16a14364f4a5b643a049c59b18c36614ca41015dbb2bf66c1015d32bfb668101ffd5cb2bb6e681015c7b2be62c1015b3abf72281015b72bfae281015a3abf6e281015a72bf6e2810159f2bfa62810158babf6628101fbd58f2bb6e281015872bb66281014ff2bae62810138772fe5ac101dd761fe5ac1014cea3fb5a81014c6a3fb1a81014bea3f2da81014b6a3fa5a81014c72a3b5ac1013f6e9fb5ac101ad2e5fb5ac101d9721fb5ac101d8ee1fb5ac101d85cb261fb5ac1014972a3a5ac101cf761fa5ac101eb727b6da8101eaf23b6da8101ea53eaa3b6da8101e9e9fb6da81013daa3b2da81013d2a3b65a81013caa3b25a81013c2a3ae5a8101cae1fae5a8101ca721f6dac101c9dbca61f6dac1011bf2e365ac1013b2ea365ac1011af2df65ac1012cee9f65ac101bf721f65ac101beee1f65ac101be5b9261f2dac1012f6a32e5a8101bd61f2e5a8101d972bb6d681010ef2f65d68101a9d0e72f61d68101a972b61d68101a8eeb61d681010cf2f65968101bfb2b5d9681012a2a1bb52c101cd529aa3b6d28101cce9fb6d281010a72e3652c10109f2df652c1011bee9f652c10108f2db652c10129ae9b652c101ad61db652c100ff72df592c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x57d909b6e1d0a4106b6790035a43ae3ac5f4cbfed8a04057a3ee5a037e5b407016a3ec06a14207b5db8ce98e9032e24304c05215390608018634bf6c1c86c5c6ba0eeb65d6813f8781999c804eb071072062781901e8ad40141995d96c05995f0de81b18c198d5f84d84caeb659681bad964a05eb93a8af8667442a12e347212e1afc1b81bc3c8928bfd9210905bf1e2d48c00625783760683e45725ac16263f57a343f6592010fd9658044c04b1398ae9ea99c10983f2dd6011292029d90e01a5b764a052c5ae019c1a03ad90e486c10fed8580615364ac15dbcd5a3b762a053e4043616e2e64741c78296e50e81141a8700ee8706700d964507b6590a414706ad2e21bc37036e6b53829d8c60114aac6ed9420904194c5908281013a1481f9c182a4a6ed96329058177a5b963a059fc66380a743080429d0c601ed97429046431620b0441dd278013853e5f8073b90fd9748043f65d6014ab452436210a05d0e486c1ed92109040233437620a04c014dccd473a356b5fe1853bf36923167a6313fb102a190e0147685b964a0481671c9299c0ca4fc58acb5296b830d4af003fb662013656763bb22d0fed968054c8cc03f2e620137d3bf5655f852b37f0730773f14002e614010fcb85804c8c846f465a5b964a044d02950c2010a54318058890dd886814ff6ae437210a068ee1ca81 0x1a7cb96a056e36e590a410064203041b83cc29d0820153152da7cb64a072ffb5a81001d57b97d988981ae1aa1a66660742d6e029d886012e30639818e06e556907a4c2814c5cb94dd6f5ed05aeeb6192817c18201bcbad874a07b618824121af5ac148952a18a8153a862a05dbc2d4c82016ed75d0e81d74e92b04006b5ec386918f01a97a8fa019d7906817e104702bc4685d1e9fe06d06c03fb5d6016a91c34b17687283611e76d3bc03650941648c02bd72fc006b55c5ca87074062b5394848182d75d9281b5d964a051074d76e92b053d920a20a9016f4191794717d635063179251846b5a8c6a4ad4ef72ff662815f01018a84aa4e000a7644041b9529d8e810a12c1fcc4f201bf86f5397f650824123007807601e5b75bf5eb060f95dd77e018187373c720335073d96e94b0428cfb0fa0f81b393898b829d88201308b482ad2ef00a7634041cbfa508241201cc0499e1a95eec8d94e95c93656c90996e9798187e06f0740b354a963a053b432d50e011ba6f1061e12a0c628589b5d874a0539d1bc1cc1d32ffa6281079075fe921090429cc42012e22e653a741a06d761ce810cb5318040061c3b61cca41ed87429050a9aeda8840a2140061b50b76e1cca4121ae5a80c5d8828107f054310804056100ed96505680fd1698e916a05c056e9742852f08ba5d64b046a4fc5b80032e6101) (cond (Nat.blt j 10) 0x478882f6e4842410fd00d92130418fd00b94250419a1ee592815d6c8d13d446f08c05bc5d14c87d1306d1b6a5c643a07193b4ac101bac1cd74bd067061d1a941a4216a13a2c1dc6e48b41a9001bc5ba81991b019d6a16b9688a812d86a9ad01a41e7b2ff5ac101ba01c1ba5ebd66f5197e157e16be4e23662226600e2101d41dae1f592c14c6f520648d3f418d1a425ab684f9ac5abc69c5e52cc06e66e706e51af17d937bf4e036422063e0e0008742406e1f652c13ba7ab6f1db8642904192d565063fd2d5f1620764318044c7f6590a4106dfe96429046e88893d09943d21b07650c4241544fc1d8c42011635211e3ecbfd9b072e7b4ac1698ee48681a5cb63a0400f087b943a044e1da82cc06b76b67bfb590a411a51ad4af3f17b25e5007620005eb47b818f04ea4a640036ea14116b67bca7ed6b04c144c4485e1be17e4a593b4ac10feb858047b85d21b0406b56ae58a4302d5b15c9d125062f51f83b2e6201a7cb94a072dbb4ac1537fed2109042a50c601643d21b0406ae6a700fe984059d018e24bc47800dba9504036e9941060b58f83fae96010feca580403fae541ecfe98a061fae4a8187eb94a046b19c018af52a2bfb2d8a410a94308043ee1f2d9281db643090406275ff5fd5f73fb46b07e283b03ac48f2ffb66814a442e6600790cb985804bd5cf99b5bd43ec3f1df17bc9 0x53fed9329045e85c2e97652c1ba5d93b045bc00ee4be4b800dba5504f8c77bfa5b874a046c0182d1bd067946f83065b487c1901a418ab6aaa3b862a05aec186a01f805ded5364ac1cbed85a044bc00e7061b15fe1d364ac17949bfb648241277cad960a040258804112501ef838818e30619c01d508417f806088adc3653fffb650a4113f3fe013b5ff9957f01cddcd9c882f818bf00dba75042c428c186276272b062c94ed3949cdff0197131e63297652c1060e4281ab32dfb5ac10e5429a5cb74a0505e4066cd9d36e1882417ab0094207042ec69c2a1886011316615f31af1f706e066cc30a532080418859818c1c0294072e7b107b060e801d4c841dca5329044986b1ef86b4072872b7710b20785303a87a8268064c4183700dca8504a7f21a11a27e8dc85429044a83fb216017a11731a1fed6209059f87e8182d1a1a3c872a076e1c864101c902adda88f53ad2adfa93f41c4183009be49105bdf89df44940769cbed98a055a4300a7541045b1efdde958000a7062a3297592c1a5b864a041a72e3b5ac101bf1bec28d3d50d5fc88d41922077069060a1ca0a0609018200762108055fb6e14ca41dca5429058897f3fb588641db862190432e596010ecb858042a188201607841c806f26f307a0607b96ff41ba1889f7eb07f22c063dd3b0dc0192e06e66a3e80ec38280c3de)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x154c862a0479c3b150e01ecfd85a0406eb7275818b622a7a122bdc87219040063d17b41827227725062d08a08a5aac07f3304082b47e0186b060997b007ab2c5d54cc18720d7ccb9449d4b43fd5edd955f42bc2c4888032e194166e5ee22701e9dea55edd8c4954ac3f55e491732e3569061e14c418701dca418b60a14098ddeddb69fb2da815ec136e950a411fe062b19adbfc8b4de51f41872228dc8732904688183901fb02987c418647ffdc874290404216a7fd96329043891e078c8847e488c7ec79c07a277f7a173b2ef0fd5230f5721062b81e43bdba5abd6b4fdd69d6955ecead6d419397730ecb75804757857c1a70991b21676285ec3761b847c1bc2211be01f959c40299504100a5434047d47d818605e91ae1e61e21a91fe43901df5df04903e13f83a8d25590877209688077b3087650f71836bd6b7ecfd98a05db02fcaf8012177977a0e70f54fb28656115dbd4a458d2c41dc1fc029501010eca5080400fe7767773f47f40e40f24f80d4f8276c5264f20bb1201fa061ec183f6ee12807c1216b8005d81d42e93c407750e22b22ae76aecbf98b07fb2e1a41062d55e84f0490f99ad9ba1fa292e18a81061c00770063d03e1ce83b13c8187d0feca08043fb28e010ed065a018f72e02ba645bd5066d0025d08415a100973210476b467a578566fed762904dd41ac68803b65d41 0x107830ac56eccb4c69d8281631920b0418a0bad963a0401774c1d082ad5b7329063b850a6210804018840813f50a7610804347e005ccf07010aa56ccc941a3c6f9fed9219050fae9364ac1060fc0065ac5c0c06d2c192f5f4067c5198186611bd1d803c818ed2e02b626c17ecae985a0432950e01015ec18ac62d5a7062d19957c518c906a1771d3f438c329502010ea104cc3a4eb8df8329cc6010ca7438046f88f06fc0169577062a168c18b05ed43ffed6329044b0df8da81873060e86f08e86f400658859c036609410679dc902e42c0ab007bd13953f5af7771315ad4865c8d018e20819245737236a1735062902bc8e8b8d88407ba7bc776156063844e14f84c16b08cd171cf018e90b40dbe1a81cd018c9d85b92c9eb9e8159150628d8808f0988eb88f418a75c186f0076432048f418356007b8061810e9dd0307300d9427053062f99739063982c4bd4bcdeac5ac1801a2a1e501ee5e91ed9ff9ffcd610d818367723267387f20609418e50b00a41266c2e418a1230231061ec18776260d89190e5530302060c9507b7aa7dbd0bc878cbc07a47ac51e4062dc07b57a37fd7b87fe06091743522f2300b8061d84941835062836e150a410e352e299061e41a206380a26245cb7703247367f00638c2b88d08c01a2720bc8784bb9ea3e590c641a4b762a05b278ec8f96b0418b272f1bf) (cond (Nat.blt j 14) 0x41927062a0c0b53a0201971065b429c842014a7a54b92b04182800cb754042808d171255713abfed9109047b72d91b06932dca8101b647a52943b690e0106995ed9ef05a4d862a043bc188dcc182f060d4637d0eca43804be801e551dad2ec18bb06988193c063d1ecdee76d8842410c182c3a67c8ac036e1841344fc19240078818a17bc7684b8062e01a3f066c56b03f4bf9c062d12a91a8035d51417403b5d5010ed5438045064809b0900db542040372d5c10f4c54d92b05ed029029402818717614b1062c41aaa72d2650f036bdb7f96b04dc0486172dd2811b07efecfdb8a04db0182202152e4ac10dfb8d88db018240042a427d063d9fb552e18a8136a36006088015fc4015f80010183f003061c40081932001a82006b42a9e2e300fed93057b0cf96281a7b069e41a7577a7a068018841416fd22f00864250418bb062e48cc7990d2eb5d92811b4caed64a0418bfed7f96b07b63e5ac10f9caed74a05fb61d358ac142c061d801a37c28142b95e33313351ad0ed7634774710b30e43b737d063a018be67d66722c6e32064254237ebfed8629046b418b3061c01a3a43a621a06e8f64ac11f50629cc6988281005f9a07b3cad11c82b8ec818e36780d6f8cc11b02fcde018b96622272320ba352a041f343a761a048a0186b220005f1807934ac96f0cb9ba06e47f81838005ed3d57 0x58b0b1419266ec1292ae061f818a200ec984046ac182b12c132fec920906dd324ac17e51c0230060a819717b6526064981ec18681c6841ab532006be42fc1ab11b24f019f91be018201b40669c1882366100063b818290a0065c149419250619c61a03202ff0e237f1a806598cac3ede943857fc1a86d29321ca811eb37a1a001ff419ac7e10619421a51ea061ec4e05fc688de46840060981f418640c18241b10f65fc008ac182507b00dcb87041af30b97b0067a4f80ef81878061d068818220ecb748044a0ee4ab43b819a0001a23062c41aa50e330cf83b6486010ed9648043b65960100ed984041aef77006294186c239063e92990829fb6528122d4ef06588ab0193a864d92b05d81ce84f4182a33e063d124e24e4068062e819630ea543805d2aea4ed92a07abf616810fea4380401fd06c06690d3089d3ad2c44f81a2d060dc406290fc419320ca9c4c9b85cadefd5c696dd0e814642f506584ac9bd8ac0006b062e4a22506aa019a22c77e74af068ac1835b76d92b0418a147847c3bc7ba4b60f5064ec02950d81064d01abd6bd2a20d5ad2f47062cd6e6d4f64ac126600193823e2e812f2b4062f8bc14edc8681001941aea0644b10032102041971065bc290c420119add594b8c9f0ad000620611f2065e4036e48c14ad069b81ae07777634e723300a7624049e48b018e67304b2)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x12ea643920b04cfcae8da8dec1969062e94ee186816ff42d063bc0064f83bc186017b066ec1b6277a1790ecb548043b2d4e016ee54b763a0696dd8e8153b761a04db0dd0ce00064e09e8187458a90183a722061f1bc85d419b573e3231517ee5a4127006210005bf41a701e3068e9ae43e018e10ed975805bb0400db8720418e506e1ef6f3061bc18e117601f807172001aa9064cc9d5fa55fdaf45c019b07392fe7b1449fc1b3776f32900a8546041a676f26e4064a018ac18186c23233c263065a96f258f486c10a843180612e58e8101ee8d80d84cc4cb47e0da56900064b45a819aa7332f82c9e5bdc187100db96705e91ea81af76e66f2060b819c2144168062905b5ba818b801ad7fb2e4a4147c16501bcc186d6e32370cb975804999ed2172d9281064fc07f600b9203048cffb2c8241001923265069ec58019a07292ee06699e06b981b2e7eb1e70f453b2a7076531064ec3e0cd41b3e00ca65404f06bb5fc9fd8ff0186400cb98605fec18b119caddfc18331e70ec96580617259281066e01cdfec18770618cd95ee41f143e93adfdb6209046cbb3f6e6810002e48541632bb65a813f277a643910b041d818633f7fdb9109047881a660629019b10a3a4c762a043fb1d601c7ed96a040063d48d8183006cbdef14b0192c06bfc3946bc196d065dc036e48814eb0a000dcb9704186c 0x1fdb920905292972e5281064c4af84c000d22f054a762a041bae0698818b726d063b402e4133402f43dc1a610cc98bb81bbd06ecc1bb1062d018b2062e0880183606a8c4ecfe8c8098019fb470064ca1d2e4ac1066d44a568c006af418bc1313802e60941a5b984a041b6f7645ae57426a06bc0192e1f506c8418fa39cb1fb8193b73c23c064a818203697a4634082f48e01928062e12f06fcbfdf814b8dc0dd0ee4dd802bf12e7a3633067e0186b0b81fb16e22036e0094203057a12c2ddb652c14b5064945a819f006593fb610a410064100052be106482c10bf0b74318040210c5413b1b6d843a04db432d8c6010019731242b50ae1b0067d819f006de41b777797af33e2f83690712bf061d5cd4706ce95ac50e1569063bc192309bd5bcc7c45909335111d56fca90a586ec0062b81c0af86568064880372e14172f063f5cdc18730ac22b062ac6c9c9c6b5c00484ac819f306dda94ee4ac13a236e3aa3a16f16ef1ed160331471414ee486812f72e8065dc0065b4abc1acae5cdc18b1727061bc6a819ea06dc5ea4d8cbc9dccce02a1a00b97520419418e86f6060f018225b813b598b9506bcd1d82a803b6494127c3818821a92c0061b17f8466c1342fab5d963a0552e58e810659000f92f40b75b9b73d21b0692dd8e81a4b873a05bd9c92932dce813b90feca480400618c1979373374) (cond (Nat.blt j 18) 0x4cc81b5ee819347aa6207b67b8063c81be106f06bfcae9b06bdd877a51df9dc83a419a0468666068fd7060d81996819a81a7900a763204dd0f976e58ca4100a963604e0fec98804c94306591ea823eb3e43b77f200de10998f4188032c7b4064b9e9032e5c601063ae17258e8185cb93a055f4be2e4f486c1b63d21b04025cc4410a9310806172d8e81068bcf84ee9f821ed90e81005c41b9d7aa06491dea96e5d28118182500974330419f206ebc1ae576c065b9df9da0bb0036e5941765717b402e5084106e9ffb2d0a412f91660659cbed48418333a6001b302fc5c1bab06b85da0196a77a7a07a4063f8036e58c173b43176176306700a854205485cb94a04bc0192f1627750658c01672f8064060e83c4f9c4234081a373a106ee8f3a37f236d3ac1a000598bdd277f063e57948e0036e50c10625c1b624fe060901b26065901b37064c01971600063bc59105e377777977b77d06e91206100ed986050a8193c181b2406588db4189d809b018a2770270063b07b5766e670064f9d9296dd82810a76408043807c47d1ed93bbfb250a416657f1a5c943a054f8fa4e90e98029ddc18f15bd76d15ecd3dd98dfcddeff6e50a41db94209054ed2a4cc0e8419373a31363383e62e45fda5c873a04013a5cee86773063b48060b41a2a37406eb402590d41009643304dd1f8dfb4cf8df45c41877 0x41bab4d9a01a682dee8183c7fe06481eb849c02ea58415ab577071a9bcc1ab806ac01ae6102fdd85e941ba106ec09a83b2d9601520060b09982066e89bd1b11941ab1062b10fc01be26343e062ad1b56e51a01ab23e3262069e8006990bcd243685b963a0419f0066dc4060a4186385b643a0616d8c6813f61f33e00164e823b066991c93fb72190a41062950c000658946a606b06fc44d5d81d88498cd019b606c3640c19aa36b281aa70819220019614c4d1cfc49419b50819a936a2070c19b1006e51e85734006e1cffb3ee6281158e9ea8da003ee5941ecfdbaa046ad6d0187606690ed0da41a79018dc1a3706bc93f418cd956cc187736833f0f9069e01a33065dc1bff4332343b6069b0ed40064e8a304b5ce1ce9f817c98a9899ec1ee119819a21c3e461418aa6e206ad433630fe32c7a6062066b8191efa9db2d2c11a8069f819a93637bb5b1065d418750f500829eb97c18b18c9e9818287ea77a0f30f257856423706a941a7d06dc15f818ae00ecb840419a77b9465065e48b9fe418335a963d3e81e53b2002bc3cc8d43c401deed184197da76cb2b057b018ae00b921304c97fb2c8641003066d802e9d84100690cd44b82841c81c018bb7bd7bb7b9064ddeb55101ab01e17f91e23be37163f3f600a97410478c18a8fdb921904cc11a43c41837066841b587b132a4ef17c065f40)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4ae419fc06de5fa018e03bd063d81af9a5b843a04dd92dc187900b8644041f018742a7002859bc1812da14ee4ac12b5067b8db95b15981a242af2bc002841fd99c1ca872572366d061a43cc186d0688cad0aec19312ae5650088c18f44a3a5c864a0418eb279008841b6df9854290418e906bc928001ff07c067c83b295201066ed1fb29f65ac1063a801fc0796eb06f981b9a8db841aba701c3263d3376af296cc19e7486067dc266f650e018e547e06da114b33001fb1ff19ac1d36906bac1c751c80b00689c963c4a33630cb643804d8ccfdb6429041a47cc9560a5cb43a0419f706bc8abd2007dc1d032e486016ab60d916b41ae6071c032d8860100b6421042a696e4868106cd7fb29da410eca51804500b96400598cce4ce14d50ee48681066da172d0e81019d0df2972d9281069bd1b91bc01eb065d81abb071959c81a72060e04067983091ad6a91911b41ab3066d11b85cc1a6e2710019418b7062cd4ac6274007a4197406ae41aa74712383d1e17901a6c066c91cc1abd17126d52e26f06a951c91d001e8063060d41aa60d1c0e477066c41ae2f985329051dc9dccc14a14b89c419e627e0018419b10c18b3062bd49fb2fe5ac126f00791f070f99ac1a6b46406ad89c51991c51b919c9d10c81a67064a5a85496df6592810cb7418040067c5e065b1c1e16a6069fc1c3b6b06b8 0x59ec00e20846a86ec06bb01c7b4c2841a2e064b92f800e14fb071e830666b76a76eb06bac3b2d9201078441b35068b08fc00bf0bd2c1be4071e13e41a353f6481b320729cdf5a94ac41ae51818af00cb76504032e180100cb87005312e4b706da5d815a95b81afdb64d92b04eb01a11cc0067a0ab01ae067e141d44f1cf81a3c12c002e419e706cb19fdb8c1ae367d071c8213b069c8dc902384b506da81929066f52d1ced5ac1d018a9002e01bbd06cad9f9b881ae267c071c5ee024b4064a028c3062a000b723a23c06ca99f5b859ec1c70070a8dc01f1eec18a70819274ba5f94bb4bc2bf06c88b80adc1abd4bd1e000aa01c41abc73a2bf002ccfa48e13bc806ca19e41c6e068cc76a36a11390eca5380444b7569721d2814c1af4491067fc40782e00628d5dc18274bc0ed98580400b106a902bc8d88d0367d101b240729d9ddaec1abb675071a8cf81b264b54b606bf08c019fd082a4af9ed55d4ac4b9019792bb002c08cc1c694ea06898f9c306c8c1ca66746763a12ea068c95e819782ba008c8206c881c680729c1b244b2150063ed406df93a400ac0ae0719dfb17a1f813a002e509c10688dba4f90aebfb2e5241001bba22e06ca12f41c640ff0728c1b201204ae18ddc187b0c187d864b92b041bfb0698c1bcb900061e42e190e010c8643804aa94cc1a29495c489000a62294ba) (cond (Nat.blt j 22) 0x13c1a2f6e9073ac18fb3ee1c18f707a0086423041c73071c41abb06ac41c683ae063981a01a703772e5372073fe10e486c1074b9e8c1f54b92a50c6482c10cb731806df650e81003ed0c41afd0a700b764705bc01b22201d93dcb5aa570069f818b6d90824100db643045b0fc9df9f915d01ba342510029d4c4152606dc149e1cee4ac106cdc027a42b16906e9018ef3e2072fced52ecedcee0fe8ed0f9616e486813bf06988006806da110639c70969cf4f0001c231819c1b674018e616800fb980041cac10b06d4ee28032e19c15a05e0069d01f4f8c03f6e0813bd5bb001bff0f0067f89cd0901afc1f17fc30311fd81bbf6b66fa06be85901ca9073064f109864f36323e146b06cedfe018b87c1af6061913a09c019e0003bc19fd27242306bec7c1fecb00fc9820403fb25c17f306ef01801b606b36f706bdc1ca600cb9640418bc0c1bc19381b2fa616814ee62d3bc46606cd9fcc18b3681af1060fd38c9ac19bb009b4606ee5d06cf41ca30b9643804aed04fb667f964209041aee069981b3f068062c018ec4f506c9d3d8006bd439c9a89b0394fec1bb66ad6f106bc41ca000b9525041a419324e74e962862a37f4ea4eb06cc4bcdfa8b996a95060e800e30e53f9601c7e447144356a56b47c4a2f26b972176f62906bac193113753306cc14841a35a7ed96a069fb2d281333 0x100feca4041bb5068ea590c424106abcee88881f1ccd98401d0c48106df419c182a06f9c1a616d0c6813206f700afc1cf507444c064d0192c32e56e06d88206af85b86b81b7b7e006df55a44955a81aa856862600af84e51bd02c192b6b906ec9aec1aa956d064cd0981d230670699c8568157fc73b00dd7adcf64ac16cea805f90b2064c4c5d902810dfa0046b2ba3070649c18c1a636fb062ad580f8c013446a06499ad81aa4064b8ca17eb2fb65a815f510e942b83068b558c013446813224406491ad01aa2064b0c981b3a06006981be9ee1ed81920074c4f8018a82f75f8b74d92b0432dd0e01004c41b31465073a8199d068f5bdc1d3206e901ba206df9ee4187366bcb6ed4b041b713ee067b8196267c11806eb54f41ba7853942b042b9ccc1f81a7b06db818a3061ad2dc1ab17bb5ef0b86218040070f44b4ac199cfac1b3906595abc1ba87330a10c1ce6113e857a37a518183d06db01aaf1c18697f9069e41bb60f7001c3c12c2af06ce002e5c941073908074b01b7e06df1ecd99419633e907f6ad074a81ba60b9731067a46a5b973a053de96e18e8177f632940b04183806d9c1aaa873b42b0418637f3069cc1bb048012606c99980f901d250b4067901b676ec381ba353306df4295ca81a7206d9418624ae06aa1ec950c86218040124070c44890e0a9c2b819c1cbd70026191c1))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x15a54b52ed068d01ab4274068a9090a957f8017b3203c706e96572dd28106b902841b6806d995fcfdc1abc0d5d41a6a069a09c56d03b2592012714a6005e05ebf6dd8a41064af729d8a415ba06bb007a1061a41a6b00418be4bec19b807590187a068e908802e1c8813be008720304192c374060c95e40181ca200b9821040101ca100b9721040081d2c005b9288bc4bcc1d2773477807a069e93101af00818e2066f8fe95c5ac15c95cc1bb936e005acbc05b52843072c41abb06bb41aef49d8c1b39067841e41a7973377706ddc1c6063162d3f92b56b33fd4e806ee01be25715723342eb072a43d01b2c09c565573060941a752772bd2b65742b82b700bbc5b1281cc9dd9106780206bb98b0ff15c1ac81bb7078069e01c3f3f8072c01aba12d687fcef0016916b47f401dc1a7773177506dd41d24293d0662f635070a01ab75b306b9cba959c3c0c06ff01be052a06aecf98024841410a773e3ba00fed95041b6f3b84e706ed1fb59b55d8014c408172206fc43d1e8b2d3a4ac100ba8598ba5cb1dc054ef2c1b70736073fc1cf7066d95a558832e5920142456906ac41b6b0679d4f55ad0dd84281075bc1a682630096101055a81a3f771005881d6b2e51dca1db01cfb2a30819b20699959508559c1b68568004fc5851d4606d72776b06dac1cfa62562b06ca41aad5a97332e053d0e6 0x13ad068acd067e41b296ff064dc1a37105623067ec02a5d18128206bc01aa85b25b32284eb067c804ed06b067dc1b27068d41be3067ec02e1d08100db875057fc1b2d074dcea41a27074d41da7064ac19bf06fd855bd06aec1a65071a1a8ee6150a4106ba803261481124069a59ce972592815b84d7001949d96e14f019ef53ba5c984a041a7867e006c418c1bbb06c9c19f3074c4e8c1da1073a01af11d2f01af9ca7db6b041ae6062f019fa066e0306fbc42a614a956d94e14e401ad332061067c41d2f3a1067fc1d7f0b406decd1dee41bb906edd6cd45b23f842a06bdc18bb141ae55e7066de616d92c14b906fb43b2616012a3fdb621904a856c94d14d4079ed41d79075ec1a79069854c50f96c57cd19d4d12d84cd4cc6901be8db973290401a9712f419eb0749c70a8430804ad0032dd0810749c1bfa075f419b5379063ec1a7b069841963064fc1abd4335f117c064cc1b2906ce03fb1d2014b1064e00329d841c76ed2b04ffc1b6c06bc16a098c19fc26f070941bbd06480187c060909a129c99804b71a11a30a806dbcabc19e50748cdd419f3063dce06c94d06eb41bab2ff201aeb1cda96a002950c81072f85068f0193e064d29db24ac157606adc1aeddc9210904192c85b974a055d404b241117e067801cfe370067b81d315775a4076ac1a6a42527306a881a60111e41c29) (cond (Nat.blt j 26) 0x1068b41b6b064c418bd2e0777dca7649069db252c11e906cfc1c7c061941c6e06ccf72508241060b07df2d3b4ac1859631a053cd6e818ac5fd1fda5cb93a0405221ee201962073b4032e5c01072d022bf5240a96bb06dbc1b63068f58d58dd7a01929067841c60014801fc036e5881073a85064fc1a7306ab41df8062cc1c74081c3e0c1af71731e4007a8192c724139066a8183a001f13f41a71077991f12ed3b01aab077d8a06fbc193d081b6b475066f4ed419b547a070d1cbc007b36b076c019a8067801a7007794186a06aa81df5241bee4a74bd068e16b92cd2d804fb1e507707907a06bd41b7a36a201bed064ec4a818f9064c4506ab41a75070e81c62062bc18ad47a061a419b7071c01c6a06b9478c4072c81b6900cb974049a019621aa3f01ac06d902070bc19b24723f906bc8006de13e478cda06a44a018f7070e019b56f7066ad2f41c3043f72706bc41a353f85ee001be40744f81e207706fa849c18f6070dc19b4724064b81c3f00cb7250418bf00754310418e600b874305bcd2e50ec1aed4e12ae064f46a001be072363076c01a220c196412306781fa81aa6069b96e17990a55a402e1ccc156706ff801be071068801d3e3b0068b90067f07201b2c62672206cd0193a101ab2069e0197a06706bd01afe065a8aa432e5ce0127c0097431048a819f4001ca8067f41d3b 0x156d321b96d43b04187f5ff063c598898819c0568075070e819a80677c1a2c6da06ea8c06a9a5936cac156b00b964306e59082414fc06d9c1a210689c19ff6fd62c072f818b506d95aff72590a4100db645046e81d2c6e532553a6a30d4c93c13be9f190e8163b072958f01a36071b40062c48b43d21b04183c77c2e9071ae5cf486c1639a5c973a058dc053d0bb065f5c40f06dfc1a81c2f081aef06bddbd41b3f06cf419f706bd41c740c053c065f1b3ce06df93074841a41c2e063c01cb1201b3e067d9da01cb5071cc18ac067e01b2ca7c964a05bcc1dbe06cec2a1edc352a00db21304307207a175065f1ac0fc94c52b01a706a67aa076bc1c6522e5ae008941b397b57b17ad630079069be616c86c100db86505acff6c8424166206dc805350b30639c1ca4063a41caa065d5420706ddc1881c2500b974504197c064b8b9c1ab6db9742906e5f592c1068d94d13f92c41c69859431a0616590e81521069993fd4dd3f80633665064a41ae906ac4f9d99d9e400ad52e065b8d1419760738c1b322e50ecb978054bcb801ae706abd4c479818e14ac061eddfc1ca20698cae035246656637a3985d21b053ec00a952b2651af068bd3e418634fa5e8062cd8908909007d94a81972073bc1dbc072941c690719c187e00b964504193b064e41937064941b2b52b4f506ca58fc1b7706b8c192d)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x418a3731065841bf3073c81a2306ba41bbd009c0fc81c625a43f312330fa76d21b04937e76b074a8ecc036e49412a8b92d21b052f41a19c04a5ec41e6a079e8cd41bbb22e13c22f665199c42062ccbd9f8defc187f72d429064f41bef073b819ff06b941bb900b063b01ca50a54108041ae3417630a041bb6063f019fc0b86318041beb729001c3a103ed5f0fac73770748ca899aceb12e01e757ac06ed88a44dd980025951417630d96438043c048d1d818fa2f8004263729003074dc0081d3e015d83d419b60a3071a0f06cd81afc067f819fa06de1ab08dcca419ee06db95b53b81be40948419be32d7e832106ab0ac01a7a063f18dd3f81b018aa003d09855d4e067e419b5067f41b7723606db53b41be3067cc1bad6ab12206ec4906edc186306bec1ab11d5e01ae906885dec1d90c2010d58c193a439210a041ce210057223e06ab8b0618019b2067d9aa01bb4115d419fe778529624067e81b7423306da93a81be0067c01baa964d21b054ac18bb85b943a041c7d008ed5bc1f01c61081b312019af067cda9419f706dc48c03f01bab0d59819e71aa066dd5ccc981cea072b818e3064c54f86073901a6d1c1b189418f766826806d015b88e87066b819f26a4067d81b7022f0fb06eaa9dbb4ac156406ebc19e5060ec01d908410076426041ce4062eddc69dbb52c1539067d89f81a68 0x4b856079e01ab04c025d91c13dd0e482c10729818e033356b17e301d771615ab06fc1cc0700b985204556f2ad1018fd853921b05906482c107480196b001cbd6a9265570069b0007aa0196f17c072f0180006ea19581ced078f402190841564076fc1be506f9ce901a2b068a41bfb739068f47c9fcc18bb064a418f72a117a16217c17b017278546d5b881be8139004a96ac9dd406ecceec1b394e75ae6e106fb400768c4a554d6a8fe5206ec8a079cc18f8104801ce9079b01aa41c5d01e3e07a8cca610e482c1560081dbb06f841be34a273f06fdd4853a9dec7c5a885d97f45e05dc04cfdc49c9d01ea1064f01cfd06ec08079c418f6072d41c7e079a81aa2078f01db6066f15c88f5af01a6406fa87ed6ac1bb4067901a3423b56933d1751355646a106f915a1c90a8803f6484989cc1baf1c1e70073981e6906a844501ae76322be08187d063d59dd7f01cb452373306fd5cf41bbf6bb06fa47e16a819e306cd41ea042f064ec1cfc23d23a069f4cf08ac4d01abd06f8dc8c03f544e12527206a8032bd06eb8663106b9899c206ba14897edcc81bf4068901bbe6ba06fa07dc4cd6a53b41be206cd1c890b81abc22a069f018a623c06f801cfb06ac01934001c641243d695006eb49981b6508af05079b8406c3b5075c13f8cc19d58fcbe0cb9d941ab306efd3841ca81818b72fa42d7e7) (cond (Nat.blt j 30) 0x117b391598141d29730070f97fc1a3806dc01c3406a1c25b8065a01850a41d21065e97ac1b62066a16e81d712af0102e717a11cbc1c3d5fe06dbc192d0a863080402a18d010c030d2e41770a2257e1372c070e97ec1b6c07b841c30066067064b01d673a1066f8db179c006fc4b8d7dd2205d828893114dcac1c395fa068cc1b6b070bc0372e0c10748caa91f98e4842810a831080578c0214c4013675b13ef2a606cfc00cd00d92170400c5bd08001019400c1bf6002076c0007720bc93075cc1bee7663e706ab81b2a6b300506b940101ea000407ae80101e7c00307aa400cc0020749002b00718c1bc58d7901e3206aa019f67ea06f9819e82ea1402ea184177d7af76f061bc1a6f181c31063f419a5067ac1d36074e01bfb719420a0616e5c68100ab01a04e81ad7810bc19f206f89f981ae4060b81d2706a9019347ea1019e8077c01c2e4b9061b98e5db32e3b52c1069affb508241062c031a26746b7001a0aa419ef06efdf8c1ae1060ac1d242e306a841931073a81bf56f127106ffd7801a69062bc19210a86318040066073e81e7d06ad580cb841af900db961041bbc734069f1a840076c84e0a950a01cf8079ec1ab35868c1be16533cce11401e683446edeca7629041a26068d81de067f0709818e6069a019222200ca5318040076bc1db31355b62a206ef81cf5079a8c349dcb4f7 0x100309245bf000c472a005489f801114a75b400440554b863a04014d0658c018c0659801900cb5408040141b81d9042010040655eb0051019f200407cac00c1f2143900307bd00101958a97e40146a01b7d0070b37b40061a1172e3b4ac1004659f80102b10e000c2ad3f000c1c70002078c40082aded802eb4c5f980aa5903975ff69c501c37733071858881b41b7306aac1ee8201d2c0b011dfd4bcdcd0d00364c4815ed00931030419e10ab075a82a81b636e56726a8001bf640ba01ef15fc5d2)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 2 6 9 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,false)],[(1930,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013a093210804013808321080401360532108040000004f0403fb7101004e003fb6d01004d803fb6c81004d003b6e90101e00fcba0040700372e801004b803b6e50101800cba9604012a00edb8404050032ea1010028c036a600100284032a6101001fc032a6081001f4032a6001001ec02ea600100800cba7404018032e9c8101900ca873040000005f04032e998101100ba8650404402e9d94100f00ba761040440325d94100f00a9765040380321d8c100c00b87630402802e1d8410081002a1d94100600000bf0402a1d8c100207500000003c1000001f040261d8c101600a985204007100c875404006f00c875204007406d00876500403802a61081001a4021d51810019c021d510100194021d5081001a801d95181001a001d950810000000fc100a983204070021d4d8101a008753404060021d4c8101d00765360406c01d94c81001d403658941001cc036588c1001c403258941001bc02e58941001b402e588c1001ac02a58941001a402a588410019c025d89c100000027c1008752404006200965210401001d949010000000bc100765220406c0259084101b0074321040640190c8c10170064321040540150c8410110096213040300150848100a00542100401c014c850100500532120400c014c840100000023c118010c84c10000002bc10096203040000007f0400001bc1 (cond (Nat.blt j 2) 0x48d43b61d601008cc3f21d601008c43b21d601008bc32e1d601005fc32e99601006fc32e19601004d83b729201009b43b6e9201009ac3b6e5201004c03b721201005cc32ea1201007883aa612010078032a61201009843b6dd201005ac32e9d201005a432e99201008ec3b6d52010059432e95201006d02a615201007bc3a1d5201007b4321d5201007ac2e1d5201008bc3b6e4e01003d03b720e01004dc32ea0e01006983aa60e010069032a60e01004c432e9ce01004bc32e98e01004b432e94e01005f02a614e01006dc3a1d4e01006d4321d4e010049432e90e01005d02a610e01006bc21d50e010058421950e01006c81d950e01003ec32e9ca010069c3a1d4a01003dc32e9c601003d432e94601005902a614601005fc3a1d4601005f4321d4601004f82a610601005e421d50601003a432e8c601004e02a60c601005cc21d4c601005c421d486010048c21948601005d01d948601006ac2a508601006a431d086010069c21d0860100694299086010068c21908601006841d908601005fc29508601005f421508601005ec1d508601005e021cc8601005d81d8c8601005d0214c8601004cc321d4201004c421d50201004bc21d4c201004b421d48201004c81d948201004a421d44201004b81d94420100594250842010058c21084201005841d084201004fc19084201004f415084201 0x100ec36dd0ca4100ebb65d0ca4100eb2e5d0ca4100eabb590ca4100ea36d90ca4100e9b6990ca4100e92e990ca4100e8be590ca4100e836590ca4100dfae590ca4100df2e950ca4100deb9950ca4100ae76e9d864100af0ae2ea1d864100aeee61cc641002deea50c641002d76ea48641001e772d8864100dabfa58864100da3f658864100d9bb658864100d937258864100d8b6e58864100d8029eea58864100a98a9e61d886410028f6ea502410019f72e48241001ff6ea482410018f72d8824100cd3f658824100ccbb658824100cc37258824100cbb6e58824100cb01ceea588241009c89ce61d88241001beea50824100ca2590c8241001af6ea4424100fdcb2109040067ba921090402fed9621090402fcb9621090401e40fedca80402fb0fedba80402250fecba80402231be0edcba80401bc0fedc980402f30fedb980402f10fedb880401b60edca880402ed0edba880401f70fcba880401f50ecba880401ae0edc9880402e50edb9880402600fea98804023e0eda98804023c0eca98804023a1e90cba9880401a20fedc780402b90fedb780402b70edba7804017c0edc9780402b30edb9780402b10edba680401760edca580402ad0edba580402ab0edb9580401700edc8580402a70edb8580401b10cba8580402200ea98580401fe0ca98580401ab0cba7580402370fe8758040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012f5d6908681012ed4e908681012e1d68c8681012ddd6508681012d596508681012cdce508681012c58e508681012b9d64c8681012b54dd08681012ad4d908681012b1886542c100fb7fb29da4100fc06d772e1da4100fb8fabb2a1da4100fb0fa372a1da4100fa8f9b6ea1da4100fa0fa77261da4100f98f9fee61da4100f90f976e61da4100ef76e9d924100f836e1d924100ef8eeaea1d9241006ef6ea5524100ed76e9d8e4100ee36e1d8e4100ed8ecaea1d8e41006cf6ea54e41006c7f6ea4a4100ebb72a5ca4100eb06b76ea5ca41005c7f72d8a410118bfb658a4101183fb258a41010fbf6e58a41010f05a772e58a41010ebfaa58a41010e3f6a58a41010db72a58a41010d05ef6ea58a4100dd76e9d8a4100de3721d8a4100ddb6e1d8a4100dd0dc2ea1d8a4100dc8dcee61d8a41005bf6ea54a41004cf72dd4a41005aeea5d4a41004bf72d94a410059eea594a41004af72e50a410058f6ea50a410049f72dd0a41004feea5d0a4100ceaea1d0a410048772d90a41004e6ea590a4100cc6ea190a4100cd8cde61d90a41004cf6ea4ca41003df72dcca41004beea5cca4100caaea1cca41003c772d8ca4100c8eea18ca4100ca0ca661d8ca41003af72d4ca4100efbfb50ca4100ef36e90ca4100eeb6e50ca4100ee03f6ea50ca4100edb6a10ca4100ed2ea10ca4100ecae610ca41 0x1014eb21f65ac1014e2e1f65ac1014d6a5f2dac1014d14c2a1f2dac1014c94ce61f2dac1014c14b2a1f25ac1013d54ba1f2e9a81014b21f2e5a81014aa1f2a5a81014a1492a1ee5ac1017872bb6d681014921dbb52c100b9f2df592c10139e1f2e928101396172e9281013f21dae92c1013daa1ee52c1013e21dae52c100bd6a5ed92c1013c2a1ed92c100bc6a56d92c100bbea6e5528100bb6a6dd528100baea6d95281013a939a1daa52c1013a13921da952c10138a1ea59281013913961da552c1012a6172e8e810129e132e8e81012eaa1ed8ec1012f12e21daa4ec1012e92da1da90ec1012d21ea58e81012ca1e994e81012c21ea50e81012ba1e990e81012c12c61da50ec1012be1e590e8100aaeea7b4ac10158b25bb4ac101582a5bb4ac10129a1dbb4ac1014f365b94ac1014eaa5b6cac1014ea90f64ac10098f2db54ac1014d2e5b54ac1014caa5b2cac1010fe0f2e8a81014ba5b294a81014b09cea5ad4ac1011c91ba1daa4ac1011b21d2a4ac10119e192a4ac1011a21cea4ac10149210ea4ac101489d0ea4ac10148190ea4ac1013f950ea4ac1013f210e98ac1013e9d0e98ac1013e150e98ac1010f10f61da50ac1010e90ee1da4cac1013c990e4cac1010fd3c10e194a81013b950dd8ac1012b93b10dd94a81013a258b546c1010aaa1f486c1010a2a1ec86c10109a1ea48681) (cond (Nat.blt j 6) 0x403f53eb2615be47126b53f2b53fb46127d2af3f30fed978072ffb66810fd3b337f3d085a964a04588215082013d60a96548045501a124ecdb974290765d50a410cb97580403ec3e22385b54682ac5a53ea23e4c9d1e0874318047b4d84cb42a5d5201b97e65b0432e5d20100ef4a84f94f9c8cd6c118c9954ef6e58ca4116453823c530db96429044d4e94019080c1087420804dbca8c9aceff725cca41dc97429042a5cc6010a9743804c5d88281437621a05600ef0ec88a16950e09f0ee8da01d88420117557422d0feb988076e594a414f5b96ed5b07b54842410001950dc12400fc7538043f1d5201537621a046cc214c42010854318050c5882c10371d4ca41dc754290538d29d4c5882c1543621b04210c420100eefaebf66c100ee6ebfb6681019cf2bb6e681014e2a7b71e81019bf2bb6de81019b727b6de81019aea7b6de81019a56aaa3b6de81016a2a3b2de810169aa32e5e81016a6632e5e810168729fb5ac10168f25fb5ac101686a5fb5ac10168321fb5ac1015f95eaa1fb5ac1018df2bb6da81018d723b6da81018cf1fb6da81018c55da1fb6da81015d21fb2da81015ca1fb29a81015c21fb65a81015a69fb25a81015b21fb25a810159729f6dac10159ea5f6dac10159b21f6dac101591582a1f6dac10158ae1f69ac100c972df65ac1014e729f65ac1014dee9f65ac1 0x100fca84052f0e46443a2b062d4e016207000ed9630403fa59415fb0feba8805880c84ff4fa52b4becafd6d41a41a8add6ac19c1a01c11dd3acded6bd6dc7cc29d8501881c82d42b803f29d8100fba720403ae9d410a963180518c2d82bc2d3f98c424123e574b75e63b06a35d5281ed7532905ccbfed7a04042d2f14372a36204b31350631e92f73bf07d4e137138a6172e94a32b55ab7c1816b4ab5685d0663f343d2bf102c02a42b88e55bc1b9d6e58e81e97532905818042a2ee4342a05fd4b01321e62f43bc07a4be36e2c70652aa57e686915e128018d688fc10e8af01e01d821d0c2012ea365d681543620b05652dcbfe97a07a5d50a4103f6594a41d96fe5b055abf948424101080b910a89d97cd2984a0a815d1017a56e2ea3b20704302b2462181b81b3b65d0a4120e0cb7438059b74d52b044d96ed5b055901c003fb2bf4252715ee4a11232a35793468d5dd1c4e57b27b56f2c5d543e12e542b2ad43d07e0776c1a089c8a419bb6594a41ed97329044cbfd97a041e4553a1803f726d46d2bb4215ea47d0ff27f575349295dc9dd5ac740ef4b850e44ac199b0a9653805100cb9760440780710762215370cb7548076dd4ca4100fc89a11a0ad8ff17951e03e89c959bb6590a41295a42a590e0127856eed963290616a58e813b43a02b843006b0700694f4068db754290432dd4e01))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x149586ebfb5e810760128cd9d2b4be59d94a46ad36782c8fcdb50d43cd4dccad8842d4c0a40a00be4f93235f70b30bc5fb1a13803b699410b33f20b54684b25720ff1240b10fd5a86a10750fc547621a06e9f592c1064085410806e35d4e81417620a0432e0c60183a741a04047a33e4a42f066d5201a2299bc3fb6620123536342b0e952d3215f70ab84a963a041e41d428d3b82ad7e032e10e012f75eb0a71f10b043d0feda88043e43c82d83dca89d2a58e815b7b8d754a043f69d20106500eda7504047b4712e76644f72f15e52f95ef17933b4e75253353b550642322d0a30a14370720e10a40a20aa06e0ac5f10e7143d03b43c89f56cc189d6a58e810620ca7548072bfb5e81011b4cc51dcb8d9813cc5d50088a4cdcffc2f5484ec41b81a82a0b07c011d91b0b898fd3d93c8bb17836e190a4117332f0f1cafed9a04280032a59010ca9648053a8f8832190e010ca64380723ee9a81dba642904046d4632b96364e92e35b72eb5e116b32d4ed6794734b953332762346500cb876072dfa5ac1501dd53effe964290403fb64411fb0714250af0ad0700781b9701c82f175b707a0ba642e559440c043e2b44f23a24686314e42be5b22e65bc16632846e4b452e43c2b2322153801d0fc07e81c01b90902b81c41bc1dd6d9f6c1e440bb0e006d0b9564442e3b5d50a41a8d753a0404392af 0x13bad975329045a007740874108059cdf91ddd9e5fa17b48dd9fdfa81b04cc75692db56d0b772e5d4ca411b016556022e1b44343b43b85ba53c530eafdc7a06125cc6811a10a8410806a31d528100f8f6e98ca41656e8bd82a9d298c6814bd631920b0406757e01295b500db9750402e5d0815e122b46f5bf1e346b346addad9b5ef0018c80c1003210004018841415fc6bd56453a524474308b83b69520100da75404298b3b01393ae1a0346a9d258c6812d3fc1876d8c4241a84b63b0403729dc1ecfdb7a045903b1d52010199dec83ec5fd55b31b773f6617b042528b3d05af5adfdb53290465304faba753290570ea7548043faa1201eafdb7a04058036e9d415d6f005ab1af63f7aa7376397a83fd0076530076d94ca410764318050d16a87d10e17f9cc0199505882c10087412040299500123300b65400432d952015f757f0a943180662d952814f13fb35d4ed8ac10e800b7533045acfcc3aa106010ecb54806a32d5281a8b654a07fb2d8a410feca88053844ff6e94ca410ca731804029d4c41017ac01d504415786e26287730bb00b7514046b76594ca410b9654804d9c032e5d010cb94180402e5c4c1009741004066b4b04a636a2fc67953a4fc52c32e3263701ae6245fa599ece4382620b80b646c0f63c2e42fc88100a76260a30b1104a4488398d1272b24803f6e9815e7) (cond (Nat.blt j 10) 0x4254c42012270049e5cec86c1a4c973a047e9c90186f7fa66e6600a0b9853290489088e92dd4e8147aa4cb73a0477b71e8625d6c86c1eafdc9a05cc42f4019440c1266236fed610906dcf586c1003f10fcce42e7fb484241232b73d21b0407ec1be3ac006520305c950dd882816622667ee0bb4ee6642ae4f26663ec6a21e906e7f76be0611fd6bc202f82fd8f98f36d4c42417d1b432dcc60158506a0693f6984b53b0662d94e8163046e2202a40eca8480400f13ec67c0065435042e18d4e8df8db8c183463b23f7bf0e100db651051abf6d94a4106198cb64a06a32d92815a557d1d6e52fc54211f91b20bfdc9752907b3f6e6810ec97480405a90ca974804547c1c622800a8cf84de46f45d9d2594e8142ca8b974a05694183b3f6ea810c97318043fb2620122200380dcc9ddd88032ea00157657257a428dba6529045f9d2994e811b45fe27607d266dba752906df594e8113e0ca753804decbfd9b047e02b000b87b80087312059f001d4c58162576f17098b753a0696dd468100ba75104029d458100a7310059d052d5a15932dfb5ac1bad653a07fb594a41015a17982a10c2012693ed1a31e12594e81005f1df59f5fb85bde841b81aca13c2a143d0a941080652dcc6815bd14ea4996a2dd52813e83028c32e61201db97329049002917cdcf48a4efda8dfb94ed4df2fb65e81 0x4c37136f0ed975805df8021cc50173567926156d0087510069725d281517620a042a54420195b731a054aa972dd2815652ad2ab0fea858049941d898c062f2a1673985b64b055a8bc8af19aa17299281018898c834b822f017856dccac8b8c849f43b2a160101aedae4af495bf3290ccac187e5bd5b5fdb6209049e8c80bf85818982916e8b980063905b018e7060fc8c4ffdae4c8daed184182576b062d9fb82b9a9588d7fd89f6e9882415ba3f03ee3246ac2735ae2f400321020418745b35e9fed6209042c4019484c10b913b7311fa2a70ad753b92b042b80629166060f5cfc18ae523060e48acfe5accbf5ad5ffdd9418b076f06f77306e589b8290c42012df9d9f97f17e1880fa0f812bb6e98864100ba923045c48e08b4bf32e7b4ac1068963d21b04bb0ba8b999e1bd9a88d9ae8f486c100a731105528c428174a310a04c6a40cb740804183c52b0fb004eda98aa9ce818a56a8060c10d8be1498036e584147b475201a432a1520100ca84206ea14ca41237099d02c89910e004775235f14755710742350fec84804dc8ed97a04a5251fc001826726061dd3a821cc42012ef473061890b59953f4182972b061e93bc1d8c42013e4730061ed0a8b889b19892b11a8032d8941561523a4b653a04890025d50010065317056a032e55201193e579f6e5d4a41db9532906125d4e81)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x138ea0e91bf130639818227b872475a960a0565bd11cf4688c42ebb65a811a3c8eba4a058f41cd1cc06ba1f700dba93057bd1d58effb6a4a41528009620107b3f6e2810c76208043fb1d601c7eda6a0401ef51a89ba8289280bc14e0ab57b8de1bc077ac2dbe002590d415eb064d1c9c1bc036e98c1175edaf96b05d698c6811756303d1990c019b23b69281007a41f11e819dec0e67c6e42ea5322a75e83727641bf6ea4766606a03a037400dba6505afd6fcebe172d92815aacbed96a05d690c68100a431207fb64ca417f47a6ba5d93b05de5468c828151a430a06e8f64ac1643920b07fb648241019946f01bd1b5b70af5d693ad38d2dcde5efded468018ec4fd5bd580372e5c14bc62a00db96304036e59414f84b60ecb98804b2aa4f35af6ceacea42a54c6017aa27c063ec3855b8321cc601212bcd9cbc5a9c6a04ca972e52810f50f42d5e8bd82a144201519430a07fb58ca410cb951806e5758ec1006bd2c032e6160178032a14810ca8518043aa165cc6810fec85804498bbc1dc9b7fb590a41975d64b0404ae7a053416b3645a8690e0aa19884060bdac172b46e46a6574543210c60157d00c864404bc0063f6716797f6060c52ac5a15fcd8569418b477d4b37a75d0d40150c48176a0a54318042550c6012a205431080512723504793316715395294b9975b63b04e9aa16d92c1 0x5da96a91a10e81ad6b9d8088c47bc7a23f600a9630058dc19297ab767101b02fc1b87a01bc31d8c6010185ad6ef4e75ed465060fd69dcf56952bda8479037f97e17a9072272754a93b047942f0023a5819775ab6ed17d4e55eb463060f478938d6ed0d4183327c5a573b77b7b57ef5a34ad67f6795a77717311c029d444107506f5fc4203fe060d8ce8bf819a3209a85f418627a41e347836143e11e808b6e97486c122e13e0618d4d884281008d969dba59d47f43e5518842810f613b008d105a172b76b5a56e74bd5b542f1f806d62b065c45dd2fd7950f418371bc57f73577557d4a76796a713d06195fbc01484001472139257d8fe8fe018303342f8065f5d5298ec12631767f311fa5de55298c6811bb33951a310a050d43c405a06e257a7aa4a2674223225060e9fd994e482c1006531306eb6596810ec008ac757c6be4b45ac4261ef57676c7a657447e6706e200a743104bbc18fd42987cb64a04029d504162706b063069fed942905efae97652c1008942e12d828c197b7ec7f2065801a8187d6b873056e57a2c7a40190c4815b35273ff3ed27777f7256655eb5a55e71fa00a9750050e13981801826060d1f81ef9f998ca502c13b93e31aa5e300a631406e9750ec17b700a651005f516420a06e8f50ac1fed42090400606f60ae4ac2fc6ae5642b9061cdc99cd01f019615fa) (cond (Nat.blt j 14) 0x76d48424100fd65507b2ff56c1ec7fd6b05d32d4a810ec74380402b83f7caed97a048a803b59541974d52b0418e44c00752b45fd75a964a076e950a41754a92b05d5298ac1060bdafc02a54c01643921b04bb9dca6ed2b0418b81b3539210a04076e06c2ab5a60648dee819667625f430e7cbf8f067062b85ed0dd8c68137406a2819a1065f418357f77f50628c187d431520b07d50c424143f4610095203048bdc061a90443ffb67d52c11f73fb32e964d52b05d2e54a81fed5209072e7b56c10019647640622a155d17106100dba95057a4bcc18a336a067ec8b801d8c4810064311042a5906010097647055ddccc18ec575065d4025d504100654130568c19ea0a952180418625c884e060f2eb590e81bad943a04a061991c92a0025080c1070061bc18770e8731804380fa8adc3b50bbf6590a411bc2673b3269dba732905dd1d6990e81060e4c531920b0765950a4100965360403c9b80190c4c12418701f500a631204182f06c13c5b500a9646057b0ab4025508410618d5b5fedf95dac029d484107f061e8182442a62a101820ba5d42b041a41b48f8c5508281060b802660680a606906a06b0060076434051e50fd9c401018f27703fa76406081fa01854b949819695f45e465a943a051ad0c6482c113101c8c981c5b35b14eb4e94b36fb062e1bcd7c5785a955cc036ea441 0x127e74ca419000f6396c9d900065bd3acdd85b41975066907ed2f52ed2fd3b41875060d418a75a100dba2305200a752304212b14187d4a7003c819666b2065b99e8c0a02cf062c0036884c1062ed4e88428107d07f064e9cf82f8288032e0ef0658dabc02a5d0016280619802a15041061cc49419fd6ee9764ac1062d90d484281fed921904e99d0e486c101fa8193c6a806599ae019646227be00a9540044062c41d81cc7903fb29e01fecb9290400e45a47dcc804ab062dc44b9064fc196300754250401d94841068e0192d062cc18ab3f5146f475a758186700bfd2d81936065817e81874068f81a3c5ae83a652a041a36062c4fcc8ba6d95b0421c84201064bc54a54714a7062c403b65541061b8029c84411559ee8b546c101eecbe01e5ccd2c52bf6e994641064a86d17c9eb819675f006885cb16b0823ffed5109050ecba729bb56c12213298a8101ed8bcc2d36e9486415ed060ac1a3e72156d07372d064a419332019fcd96521907fb5886412eb435d654319043b210e01caed65a0613294a8100bad1811d8380183e652910b054dffb644241ba2d91b0407aa2e70a86225e27e2066ba6150c641066dc18b9064f9fd419a177d064d96fd7f58bc19c1a32543921b04fb0ee8ee03b6552013a43b50ca743804036594412cad7fb2dda4136936a0818ae3b836447a22903f5484241)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4192d4a946200d9653040365954106b914ec1a370639c036e95416b6481ac18fa0052105076548424111cea54a81004f0a2c192230037a675060c419ea6730f80bbca9ed5b04db00378139064a59cc18b106d069a4196b00a7421041abb062e05c018e452e063893062f818f216c4ec241960965210905ce994a8107907bfed950907fb548641664ba4d52b06e9b54ac1063e10e988681001a3113036f062c05a018ba4e4062d859018bc5266a600a974205a6690629c18c1a3f008743404fa818f824186e063a01aac009752105b2affed9529076e9482410600e20621ae00ed925048e02949bd2bad954a044c5946482c1063b90e94428100196006abc18ac339093b920638018ea33b001827125364064fd8fc187d65fec19b463d0e516f069b99fc03b6a5411c4f018a40eda74805da5ab4be150dd86c14364660c854380432950e0177a070774068a00329d5814f72a647d33100182033d0699c193806a9d8e019b5061b019f87f4066b58d82f818aa7c42fd6a843277806e7724f62ae2a53ef3303f047c2a42a2a7b965a041969d9652090407fd06ac818a74f1709f418a5063958d418af064d41aa406284cb802a14c41068dc7c08a14d81932069edae81872381a2a7f0066a58c82e818ee063a818b4061e9ce9946813043b53c0194844106606776c0ef069bc196471dc832e59601 (cond (Nat.blt j 17) 0x11f647f4bc4ba4e90679019ba0c87438076e4842414b64e5dba7429052cd38d1d51f91f4036dd541065b83f400629468dcad2893a4196d6bd068e818f1069f41879062f41a326bb16328ed418eb1221418e36ed6e53a272d0679419bb095ed2b52b11e09c91e939019bf4e247b4e147c00689af01a39063c01a7c061e048418bc72a722329fd96329045b51e11d9d6e592814e14794bf4be005fdc9d1b9ae41a36063a4187512c2c5e819e10c2a7fb2e52413255aa16a066d80061fdc944f529d299aacfc819a300187e17c585187065a8a2c1a616b6061c81a2b6b413cdb96549050f430b600eca8404c8418e2572005e5300ba625076e884241543a21b04196416626b062d9bf81960123d964319045c019b7362754a21b041b23065f36e99524100a6524041aecba6d42b04192b2480ca6518043066917884fb6590824127d065d45a003ad3efca6ed4b0419a576d1b15a7965d43b044f96e8c590828127900ea59b8772a2af5a40fd06688fa4fac03a86bf00a9732059b81c1ca055a22ad066803ecfa4f9c0061a459ce9818e76bd641c819216a1060f418bf067d99fdbbc49c1ec1885fc1a77064c418f3694f4f060952b51985065ccba41b11f50a4329952010fd53e2ed27437806e73a621a06597486c10f72a90058c18e317b063bd4e4193367d062ec1dc1a73065d4c78b0608486eb 0x440c18a64fa5264f8165527fd97429054a0db8af8fe559401e642572006481db944e3060b0b068881b6f3e54b8283943981aee0d9766356b81b2f770062f01a756fe069993e84d8183a56a36d3f81159058c518700795091bfc18ff76d4d388182b281a2106db8f912dc90e40e506bb42150c2015dd90b5ac73e06cb418ba069cdbf0bc06062884d0183806990dacfd83fb20e0156116083ca72a050dc84281dba72190403fe1bf6f9063e5d9cd4bc060944067ec1b683be4b10c2f802150d0145cf854b35a6738768062d01a6d6f64f04fc13b4fd1674ff3f006198d9403794ae00fec6f1bd81a7306498f73c2a1ee59281067b41b3e1a8063d5d8d2e019f7a7b964a05689cd01b217643b9062c01a696f2730065f82a5d4e0100a7530041aae065d81e45982cc18764ea4e800a7432044d0197d1019a14fd130bad654a07f648424113d33c3e70154b54ad371006ccfc8606a85bd419eb43473d57b6fd6ed062a418ed06989badf00d9643045f819001d90c011988c9a0ce019f13e317e52f3e512e341a290678cc5d08281061b81ae24efdba7549053b4cd401ae069f1bc019e642f5766e8063a060b80cb964805695906ad4197185a643a043214c60106bc36594c6410018ab1a96eb06785bcc19eb7335713a86e30638c1a381f300dca9705bf9cc05a01af54b2060d92c4182247d4a55e6)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x106ca8194399ed01a32067c1888300a762305af42c01893e83739067d470019ee62006da41a6a068c018e87a00630679038c391ec8c54a963a0419f7067cc2dd1b4d0f406ee07c01a31141a61068f5cdd98d3e032994e01062a1fa259750ac1732940b05cb02e402254647819657ad1b20b1067a57ec1a2b06d9018e306db019bf4a60b74a4101b78742a8be8da93d2593486c156973a641a04cc40461068a01b610658819bc1b11fb3300be73a921a046d0036484c1365007fd0f819e35f506d881a6106cf818bd602e4193f066e5e9d6d96320905af819ec067a02b06ad1886b402a595810a906eb07901a250dc94bf3658c42417bc36132a6360b8068d06bd1f51ec0066fd7c41a2106cf8ca87b47d18d42b41a33007e90e41aad7704c197a0ec125064e9cd019347a246f2469c298036591411f4068ec941d4ea4ac1068f061ad327d9431090616a50e81061db2a7b52c10094200048e001f343230193377b468769065cc3943f801d50d8117f07e1ed068d258f50ac11bf72b06aa0193f0639dbe4bc1ec4cd98ac03b509412ee068a0292192e4ac147006ae11b579432d90e01064d81934b64ed2b0723ae9a81c8feb6a054cc0429061bb2a7b4ac117e32e2e8007a109dc881a7f064c818be064881a7772073e7703e75b0060b9dc81b316dda164bd39394f067e81a2406dc4d4ba3039cb 0x13a2069f09b4688ae09b000607e90ac067cc5945f81a2d12c066cdfed3a0025d4c410a17e21ff541ec8841c250708c1ab606ab81a7a2391d9a18f0ba819a86b4678061d1af01ab4089813cc1aaa6ac063c818322b077a264009c52c1b0aa066c5eac196796431090488b6d90c641005310204024841412e606af4b9ddb4bc0bb8026c4ab59e981b23066d98e01b21066c019a47e20a5066b17067b04f85dc1b7606ac81a68066d0399d6a4828176d7676ff009210104182a069e819226a400c7644041aa16ff2190ea46c10629019ea87da64a076ebe5ac12ba2b32b5c7ed96a071fb692812e7ba4d92b05b9c1a290128616d90e814bfc8ed96a057a8b8ed9364ac100196047d23e077065f9f99ed019be13016906d1eb4b32c877806bd419a862a065d89064d0aa0cec18e2062b0aa45e8cf07cd09dd4e486c11ef3a276557c22b7fd7fb85b943a059da50f486c10c7643806e9b652c1067d58be98f486c106d88aa0a9c07ad070065dc02a5d48106ae05881a7c067e9d64842817818a3001b43b8197406be5ef01b7d00da96004036989c10c1aae06ab01aa61617f24b316c065f85bf69950a41067f40064c81a43a9da81ae7065e8192606afdda018ee111882ccedc02ea50c163b062dc5a41a670ad1fb009654704022d06b81e8c19819ad0ff138065b5ed424a27141ba0ad0b9069bc8a00) (cond (Nat.blt j 21) 0x1141866004063f40141ba4006066c401819a4005066e401019be003067840081b390018350e6067b459c300a9644048e47981a761e900aace0e4067ac96a3069bc2063a48f418f90b406006bbc04e90608038c19ea07535a881aa67ac061a9b901ae2067c019f2069b8032e59012770bc52a1549d8cc2f81ac30b275a921a041b2a0f40a95f03ed0be0bc0019a94e6067bdff438019e707206a8dea418676e106afc1a6b2755280d4942f01a6306bb4bc4192b063d4bc9bfc8f01cf23b69a813eb06f0019a74e47fb0be067941c01aa17a706195afc1abd069a49cd4981a6106c067b41aeb06ebdefc1b3c067ccbbd3fdcec1929063cdfdcbc08e81c4bc8bd0bd71fae9a8106d6fc3e90019a506ebca8c40086542042ec19e2060a898ae590c64112727c57006b8c4940066881bac0dfd82e41a201721ab2600086546041baf06ad43e56a59dc027e0b7138066f8182606b301be1069881ae0674668465066d082731b81bb069a08ac306991a9002990c0106ae48bc8b018eb012ec6281aa20b5136069068f98c01ab006ff4ad4ad81a3a53a641a05de419bb0608c9c06d46e01a6522806b9419592fe172641920b04efd4e904281ba4d21b0404b6141a3b66d06ee81ab943e064068e58ac1a7d06ed9fb42c01a31130066dd3e1f06abde94ac003b651416b600a653004025508c177a068c81c21 0x1321062b019d0841a3a67a963b21b065d2c86c166d0673fd3fb6234ec43a66b00b5213041b6746566906cdc3b65ce0117247c62b53a06ca94b8007d074078329071065a5d9d8ecb06ced2983b2a0e013f706d9002150d812019b57af668666665a8b753a0434fc1a35fe06bc19b1896df59528163b2a506cbc006f32406c7ac066c81cad06591d898d8606cd8aac3b1d4e0163c622c7d654a058e2e5b6d6c106cb4a84006b320068072a4196073e63228021d0c8106cc41a2b47569adc03b25d010ec97580419a92a4b97542904031d51016345fadc965290725b6d6c106c949ec006fe4180be018dc741938071a5cd81b2a2d024762c62a173066c98a03a1d0e015b3663427974cb2b05a936d90c24115b9419ff269f2d928152648d0ea7438041c3e4696a901a5c196c065898f9b91b883b29d601067a419e15236ab065a461d19c006fc4bc1b615064c01c6172e06c883aa5920100a9725049ec1ab8069e1eb99f0036d894107f118841967064f7f6d886416386be6bc067913f819644620ec964804048e54ba8f00b92130419a91640668ff6c842415fa62e067d18d0fe3abf6e6815f74ee974b52b05ae1ad83fa95201069a419bd4f700ea7510499b7248424143906badd7b24a810074018ad00607184018e062e4018183e005070a80101c2b00406bcc0101afc0086b50077fe006060940))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x42e8dc81ce3073f5ae19c500a56a46a2701cf5060a82b442f417206df9282e5948241328002cc2e01a7c21fe1a98bc01b7a019bc2a9aecbc43b29ce0106de81b76064a3729d4a4173d068f40071b42cc2d02c42bcdb02ec2dc19ac072f5ea9d981d41cf767e0766fa62807807f67c0098740041865541b7d073b8182307d4c19630638c032e584147a067c01a246ab478155ec18e63f20ecb97804290c4a37c192b0ec9738041b746e0676064892a15c90cdabaa16d8ec106cc5a98b6a51af002c42ad6942b8d982a5fb1e919e01c1bd11b018e006867606de1d801a2ccb6ed2b052a8035484c106dc018fe00b965305989aa41b2d299803061e5abcfd8fdd98cfe50a19951be5d7486c100d842902b19cd9c50c803fb29010feca5805ae50a802e5d0c1975b64b05acc18ff1a54a367ba5cb73a04294c4201002941f41b76519e59e0689f2dad15b00070e82915e02b02982841f0ce43b69d601065e01ca97767320610738d9a8189b990f818b25f4064681ad9a02a48420106da41cba7ef070b4032dd94172872697cb64a05b957f01a2d068954a873559da8419e363567663708606bfd6ad9eda94af51015cc1edc918c4eb432a14e013e9008753005ad90f8f825d758ec1001ec1b6c298c59bcae59b92d8056e07407732f07a07e065bddb598510ca84380586bc434062a01898f81b60 0x10ca8318060e5d068100eb83fc9ba64319042cb6e5d524106fa11e000f90f63ab0fa5ea0689daf5afc1a3b6ec060b4183b072f41be906dd41b351ba66727e074d1bc5ce42dd2e56c96ec1b2f00db653056b0cb01bb606ec8196653c21ca818240c97538053b8196100db2130432a5ce014e1001aa80e90f10ea0fa3a60f50ee5e5301ab27227206a80cb9738041a3342b42c0648c19ff069d5b9818ff1376b96b77b52200a72780784b3241835064ac1aa500ca9740548548c506f881b6e074b4bfdba8c816d0e5a632606ec1ae832594e01739651a05ff2d97486c14e6003ace803c03bd6fc39dec1ac8288706752600ca75405184032a14014347224aa42c06e001a7f069943803a03b0394df43b56f03c01aa9068adaf90904bdeb419f76af2704ab06ebd6e19901fdac508c18f76f7069b418fb4226a467f00cb97205400ba973047066ec1c71775101b65a75b64b0418d5bc1c96b01846c99dc19d2fc3b6a160150186f0038c2f0de02ec3816dc1aa4067c9ab07cdaa8ff818f206081bc8bcdaf8bd12b19dc036e55c12366ad201be55a9334108f802a54901001c760e03750b80bd5b4066d41c6b073982a1dbdecc1ba707e07481f6a76a507f6317230a147b063bca32206cfcbc1aed2a59d15f08d01af9101aa16ef19ff5aad69c1be32fd332db9520904bc48edd2a54a81002f41c73) (cond (Nat.blt j 25) 0x1066b403ea135629139060c13e1bf1bf83aa5ce016f9231065ac18650ac72752e066ac2bdca02b828d4bd2d1cfc013013b13312f3e813712d0743446fa6fc063068a01cbc0fa06099be01bfa0f26a42bb0ab6e87760f4066a8606ec8dd42b02c48c1c98306481ee01af80678019604f8069b81aa2729063813d82b9c9c28d4882897e69725ce8173f6f54b2527004b84c4f99cc9be01a2606090ae41bf8072e9bd9be81ca506ad82e17e12d41abe5bb07089bd039c012a075c01a35dca921905ed01ab4004b8f8c1cb76f76f57296f36e25ea0fe6e3141b6772f36506fbc197d5357b57b306aed7d43a94e43e4013112d3e2125621073d01bf40759419b806eb01a72068f81872065a0186c7236f66f472806ac81a7c4f00e47b20b84fc06ea81bee009743004197b0cb943805fe17aa5ed952810ea9438041ab86ee760b9d654a055bc012d12a1301241273bc12c068074bd0071e41b3806af1ed81a6c068e0186c060f9bf5bc1bb81a7820753bfeca629054e018ed87ca64a0419380f30e406cb929990ec86c1943b21b042b9d982c832a50e0106f8dbd94a5bd5fbd4f5bf5e06e8401243b65f50fc125121071c41b320627b0068c9ba81a72843921b042a1b9c1a656f606ad41af306db502d7e480ca975805dc0599f88325d0e01859743a05cc9c90281bc51a51d1bc2dd7592c15f70ac5f9 0x41b3400ca9540418315b000ba95104ed16c41c3e070ebb2594a41062ad5d82a887af7b53a47b15b726f653d21b042a29d6c86c100ca8320558c1c7ea8b973a06a2d94e81db65109042a8017217116d17066917942a175733101ac196a393856f0036d9041441b4576f07a06fcd266d005c81af016f17016d17716b66716e1737326fd062e1cc402590c010680659d2bcb4ac0658c1daa067f54d5cec9dc19ad062c41af706b85fdde843f558419ef6380e37275f2070bc025d4c01a8b643a056915a81cd4e8c49e96e53486c1076839751a052e99aedd7486c1296e4b060e1998017016442116c66016616806ba42b41f0199d735733681ab10669c18ab06076206cc41af106aed995fc41a40372d941067e018300e4dc64319041865070c54b54e56a97c64b048064f97a432e60e014af4a506c0b973c56273b643d21b04025d4c8106b0cb9538043d6e57592c11a0e550681004f84f059c5881f8197d06b9df9c196f067bdcac18a106ac41af11c1bad06ccc1af3983b21b0538e616d8ec10a83108041c307337320ea753806a31d4e815b473600fc44e05818c04dc4f01aeb06c941ba1065dc1ae17e1067a418374ff060841c2363506c841aa1723725061b5dcdcfdd954d92a31d7592c153606015cb81d316e9a9c753a041baf7f10a93108052ee4edd0681633635014902ca56dd0e810b0)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x15f4072841c7d063bd6e83b8452c06c06d062a41f01c54dcfc254f486c1067374c8ed95a04ac401bc1b81e61ba1e21e1074c419f05ef5f177c0722e217c06081fc1fd9fc8fbcac03aa9d2c86c10645a663106506ddb6410905ce590681006cc6d0788781ab41daf06df819a613c074b5ff06881b81b7a06da03070981b6e061a15068e165d95255eb063f17b6e94842417ed0639c1c750e55b20689439839d69c07b822a3b29681006b06d46d06c86e46c06bdaa51a81ded069815e01a8ae81a301747f857000db62305df402190c01070c1206dd01b6239ed0400eca8205fb418374fe00ed625041a2e063b0ad56adcec48c1c72068819c1eb01c3012a0702ae006b46ac1b3f0c1d3709ce861c1a2d06cf41837006a86cc19ea06cd01834068b0b06006fe880679801a906dbdfc41b6d09fec3f0557d73806bf418ed006a86a01b6c7ae06db803b2a58111cd802e590c1dc96429048060cd6d59c400679018e8067801b2e06be03faa0e01577a8c973a0401a01a11af67a16f6c1cf806fcc1b3b060d662d90e81060e018ea06890036d90c1fdb642904ee834ef5b5071816dc18b27b857d0b00b1067c15c82c801a217c1a106bfc5f85f45fc6ac6a59d869c6981c3d076e81a2d5655ca9c19fd1617e553d066c45addad2f019b5760761065cd172c0c96438043b650e0106394036e51c1341cef 0x1062e36e508241076fc01d508c12fd4a562a072c81aa01c3e401f506dcc7cc7d87c07b9ba87c5efc2acbec1e2e488530067ac1b39068a419337b50679d4cdef1e805068c41b7b061ec18256bc7ab66662a0f9009731204182a0cb931805582e7590e81007c47c87d87b5b987ed29c7dc1e2a069f5ee18c01c9ec8bdc1a6d1b1060d41d6206e9c3e189028d8981bc192153e5ec5ff060945901a6b072cc3d17bdd6590e8143d072b18b01c7047fba754290401f31ee1e51ef6e31ea4a41f80a42f4069a86b818320789c1a7a06fe01bb006dfae50c4241201d60070ec187d0ed06a06ccc193306cdc1ac036d914106b7b3539db43109057e41a650c3b81ca7975b43b04047f7e44785ec00db655076d950a413ff071ac1ca94345e5007881b76060a9fa026250728018c1a64065061b8186c06dd01b6c6ae068897c9dc418347801e01e66ba060a537ac5d5c81821007a47906fc794789ae41e8ba81a601a4060a12077f41a707ae5a809ee0606ca81b28571061d018205801eb6b81bf0609c1e44fdee296d90e8106052f7fe09406ed818720c1a62006f46fc6e819b77a1529859643a0401e01ba1bf1bc1bd1b91e91e76b41bb1b81e4475077e01a6b5a30752e5068ec5fc182357b067bc6a5ea41db6071ecc06e9419ad074d058c8067cddf9dfcbc01b81bc1801b750610bf0648d7c81889) (cond (Nat.blt j 29) 0x1081df0008bc8b48a88d08ac394cd4206e941b6106cfc1b35074f418bf062dc18b52f806aac183106ef47bdbdc1b3d061cc187d0ae63b008cc8948bdc8c8a88e0391fe1a073d81df6063d1ca1906ab01e73062d81cec541bf0183070881be4062fa1f2a528106dcc1aad06dddfd0193906e4bc4ae0748c1d27073a418716a40ab0ac13057a66006add9899841863008c538888c8a08a81cf4063b018018f206aa818b206ec81df2060bb72a50a415b0064c6e59082410653314ab007fc8b88a88a489c8942fdfcd5073c41df1723079b81ce7401bb9067f418ef06a9c18af06ebc55ee3c182b0699441b85b0079077e435ed064ae1f190e81064c06c88061c01c2018a34c1f7007f48a088c1bb7067ef72bee6c1060a1fc03a190e0106c941dc1c7d06ff403a1cd017f8e8fdc6a043a0c42017f70e332ddca64290403b29901e8fca6a043b190e01cafdb9a071936cac11eb007f07dc2c5f9470738c1de36f5079801cb9081bab06ef41bef062ac1a7b0649dc5bf7f0066f41c73064060fc1dc01ff1f81f62246ef0738818e0069e018a006e8018a2077814dc1a2e7ba681e1e941ec192657f567068d98b58bc192a060c17d6d93486c1096f5fb818419bb1291270699c01ef2221f61fd1f46ed0738018be535076565069d818a0068b0187e076f9ee15f58ad8b4182e064901cee06df9e8c1a34 0x100308b06cf000c9d019350032c2b8011f37d004703214c20100426b520060c80149a97537620a040109941b770032645a300226306ea4034c26226549423a409913e81bf4061981c381d79c1d7606ee81838370985b43b0427771418a362807807900b2898d3e1426026639306fc81864070d85075d01bb8060a8dc831d886015e406cdc1b2d064d418b70628c1a7becfda8a0559401c8f4d2603c82352dcd08eca061841c3306fbee6150a41075c01bb4060c8da8481785dc81fc187e06af82f6d8f486c176fc8ea96a058dddc48b2993b4ac1c8fea6a0400c93ef0041cdd40108e53b4fb00201c32007070cc0181c76005072b40101daf003077bc0)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 2 6 9 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_case3Proof
