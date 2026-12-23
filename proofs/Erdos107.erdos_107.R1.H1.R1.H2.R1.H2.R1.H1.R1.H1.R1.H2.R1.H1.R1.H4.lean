import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1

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
  ¬ (h 7 8 11 = true) →
  h 2 4 7 = true →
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
  ¬ (h 7 8 11 = true) →
  ¬ (h 2 4 7 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 2 4 7 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,false)],[(583,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004cc29d08201004c421d08201003841d944201004d82e084201004d029c84201004c825c84201004c021c84201004b81d884201004b02d484201004a825484201004a021484201004981d484201004903ec1d084201004882cc842010048028c84201003f824c84201003f020c84201003e81cc84201003e018c84201003d814c84201003d010c8420100500fecb4040103cc03b72d010000001fc10f000edcb20400ee00edca40400ec00edc960400ea00edc940400a100ca98204007f00ca98004050032e1c41001d4036a1d41001d803261d41002f803b71981002f003b7190100e00ba7650404002e5d94100e00a976504034400b87650402c00002bc100b87630402018802a1d94100606000a8763040101840261d94100000003c1780261d8c101f00a98520405c02a1d5c101500a8753040580261d5c10140098753040000002f04031d940101200a98420402802a1d1c100800a8743040240261d1c100a00a9832040000009f0402a1cdc100000007c10098733040000003f0402a6088101a00a742404060029d0881016009742404050025d0801012008742404040021d088100e00874200403001d5098100a00754230402001d5084100600743270401001d0c9410000002fc10074320040200148408100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1c964219040170dc5421904016ec95421904016cf65421904016ad65421904077fb69824101bfed9609040269cba96090401e11b86f2e1d8241015fed65090404ffb590241011fed54090403ffb58c24100dfed43090402ffb58424100bcb961090401ffb544241005fed41090400ffb4c42410058c8c83fb72e01005848c03b72e601004fc8b83b72e201008b03b72a201004e03b6ea201008a03b726201004d03b6e6201006f43f6a6201006ec3b6a6201006e43b2a6201006dc372a6201006d43aea6201002137004a87e43b72de01007dc3b729e01007d43b725e01004907cc3b72da01004887c43b72d601007bc3b729601007b43b725601003e43b6e16010068836a616010068032a61601005f82ea616010078c3b71d601003c87843b72d201006fc3b729201006f43b725201006ec3b715201003a86e43b72ce01006dc3b728e01006d43b720e01003843b6e0e01005a832a60e01005a02ea60e01006b43b71ce01006ac3b714e01005882a614e010069c3b710e01004ac1d950e01002c43b6e0a01004e82ea60a01004e02a614a01005c43b5d0a01005bc3b1d0a01005b43add0a01005ac329d0a01005a42e9d0a010059c365d0a0100594325d0a010058c2e5d0a01005842a5d0a01004fc3a1d0a01004f4361d0a01003b41d950a01003ac1d94ca01003a41d9506010039c1d950201 0x402f917ccb87549040176fed65490403a4cba6549040174cb965490402ee174cb8654904016efeda63904016cfed963904037acba96390402f22e916ccb87639040166fed9539040374cba7539040164cb975390402e1164cb8753904013efed653904013ecb9653904013afed9439040368cba7439040138cb974390402b5138cb87439040132fed6439040360cba6439040130cb964390402aa130cb86439040163cb75439040088a402b12a812bcb87629040335cba75290402a4127cb875290402e8c9875290400fffed642904027e121cb873290400fbfed53290400f9fed43290400f7feda6190400f5fed9619040323cba961904027b2720f5cb876190400effed95190400edfed65190400edcb965190400e9fed94190402f7cba74190400e7cb974190400e3fed64190400e3cb9641904023d0e3cb8641904023e0e1cb873190400bbfed63190400bbcb963190400b9cb953190400b9cb853190400eccb753190400b1fed43190400e8cb743190402bdcba72190400adcb9721904022a0adcb872190400a7fed62190402b5cba62190400a5cb962190400a1fed52190400a1cb952190400b6cb752190400bacb652190401a4079fed42190401a2fdc42190401a0dc9421904017eda9421904017cca8421904017afd64219040178ed64219040176dc64219040174ca64219040172)) (cond (Nat.blt j 4) 0x40323b3c642a0402acb8c542a0402aab8c732a04042587ba62a04042387b962a04046487a962a04046287a652a0404a146087a742a04047f85a742a04047d83a742a04043a87a642a04043b879652a040477859742a040475839742a040473539742a040433879642a04046f538742a0400e9537642a04013fc62d51b04013dc62d41b04036dc42d41b040139c62d31b040137a62d31b040367642d31b040273b74c61b040131a62c31b040361542a61b04033f842961b04033d542961b04033b429631a04013e543761b04013c532761b0403e1437651a0403bf327651a0400a7537641a0400a5527641a0400a3327641a0400b9547631a0400b7527631a040327542631b0401e4541760b0401e2431760b040126547610a040124537610a040122527610a040120327610a0403fc537210a0401ecfeda96904036f1eafeda76904036dfeba76904036f1e6fed976904036dfdc976904036bdca9769040369376ea5da4100d9cfbb2ea5da4100d986f3fb61da4100d907cbf721da4100d88ce7fae1da4100d80deb72a1da410021bc00cf4ddcf8f2ea1da4100cecde3f261da410021bb00ce0dd46c32e61da41006b3fb699641006abfb65964100ee32ea596410069bfb69924100693fb65924100ecb2ea5924100ca8c846932e1d9241005fbfb69524100eb32e9d5241005f32e5d5241 (cond (Nat.blt j 5) 0x1008cae5358ec1008c2e5f50ec1008a6eb65ce810089eeb594e81017a2e9f18ec100ee2e5f18ec1014d4ee2e1f18ec100edae1718ec100fa6dd718ec1016fae9318ec100ec2e1318ec100f8edd318ec100eaae5f14ec10149ceaae1f14ec1016d2e9314ec100eeedd314ec1016c2e9f10ec100e82e5f10ec1013f4e82e1f10ec1016aae9b10ec100deae5b10ec100deae1710ec100eb6dd710ec100eced7260e8100dd2e329ce8100dcae325ce8100eb6d725ce8100dbae3294e8100db2e3254e8100da2e71d4e8100da2e31d4e8100eced31d4e8100d92e3194e8100d8ae3290e8100df6d7290e8100cfae3250e8100de6d7250e8100ceae31d0e8100dd6d71d0e8100cdae3190e8100dc6d7190e81013ca1ea58e81013c21ea50e81013ba1e9d0e81013b21e990e81013b61e594e81013ae1e590e81005bee9f58ac1005cae5f58ac1011fee1f58ac1011f6e1f50ac1011ecbfae1f18ac100bf2e1718ac100beae0f18ac100cd6d4f18ac100bdae0f14ac1011c4bd2e1f10ac100bcae329ca8100cb6d729ca8100d8ecf29ca8100bb2e325ca8100c9ed725ca8100cf6cf25ca8100b9ae3294a8100b92e31d4a8100cdecf1d4a8100bf6d7250a8100ccecf210a81012f4af2e31d0a81012eea31d0a81012e4bd6d71d0a81012dccaecf1d0a81012d68f1d0a8100acae3190a8100bb6d7190a81 0x100d86ea771ac1019dccfee9f71ac1019e6a5f71ac1019e1ad661f71ac1019c4ce6e9f65ac1019d19ad3bae1f29ac1019c99a53b2e1f25ac1019c199e1eea5a8101393b5bf16c10138bb67d96c101383b5fd96c101bbee7b7168101bb61fb7168100c9eea7716c100c96e9b716c100c8eea7596c100c86e9f596c100c92e5f596c1013a321f596c1018bee1f596c1019c2a1f596c101aeaea7196c101ae2e9f196c1012a2e5f196c1018952a2e1f196c10199aa1f196c101292e32a56810128ae329d68101282e325d681017ee1ee99681017e61ee59681018ea1ea59681011d3b5bf52c1011cbb5bf12c1011c3b6bd92c1011bbb67d92c1011b3b5fd92c1011abb6bd52c1011a3b5bd52c100aceea7712c100ac6e9b712c100abeea7592c100ab6e9f592c100ac2e5f592c1016f6e1f592c100ab2e57592c100a96e9f552c100a8eeb65528100a86eb5952810198aea7192c101982e9f192c1010c2e5f192c1016b50c2e1f192c1010bae17192c101186dd7192c1010a2e5f152c1016950a2e1f152c1018cae9b152c10108ae5b152c10108ae3295281018b2eb25528100ffae3255281018a2eb1d52810189aeb19528100fe2e3195281015ce1ee99281015c61ee59281016ca1ea59281016c21ea55281016c61e595281008d6e9b70ec1008cee9f58ec1008dae5f58ec10158ee1f58ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x46880972d61b05ca58c681baed97a052800f643219050ca586c117ba7d943a0400064103050c9842c108741080421d0ca01974d31b069d358ec106b526749631a0404b7501dc2a5cca017e153731d543d62b055c13e99a4eed19dbd725f596c13744804b353400d642004b63c73536a839642a06a5f552c1ca9641904035508c13b46a06ee46036e182e9d4e0100a75250406772325f552c106a0002ea5d41a97d65b058c60e5d4a81002ea5ce010a975380418f725d5241025cb106c1c97d43b042ea5ca01780a7d654a043e1708754280403e46999b25f592c101a1600ecc74d63b071d7592c10a743280429d50e0165432090403fa00d641204b00ed645055cc00af42fdc963190725bb4ec1115c8042c4bbb96ed3b041d8c420156f00fc52c2e5bb52c10764108055a80769542610b04021d510166000edf6ebf26c101de6ebb7268101ddeebb71e8101dd6e7b71e8101dcdb8ee3b71e8101b86e3b69e8101afee3b65e8101af6e3b25e8101aeee36a5e8101ae54f2e32a5e81001b7b2bf5ac1001b7b27f5ac101acbadff5ac101ae9ac6e1ff5ac101acf29fb5ac101ac6e9fb5ac101acf25fb5ac101ac6e5fb5ac101ac1a9ee1fb5ac101cd6ebb71a8101ccee7b71a8101cc59fae3b71a8101cbda86a3b71a8101cb5a9a1fb71a8101a921fae9a81019f69fae5a8101a821fae5a81 (cond (Nat.blt j 8) 0x52cc8f41989c418720674e76f76bf064062810151d523d6c2a325ce812e048037194c106f481d07e5300654330545d6743f5869b71946e07f0f0015c46c5e8d398c4e36f37ee0654ef5a45f206937f77706226d00d962305ec1e990b8fa28f25ca810ba853805ca594681a85c62b041dd69dde81e47831f595281543d83e150e58ac1f654319071f6552811ae0069dfd5de52f01872004321704186d4b86b06e87e3695e4026184c163269cad6261061897465732961b041995fcac29725ce817c3b6a0e01328741a06a35952811bc741960b05950c864100431030421d50e010a5310804398014c8441142e8c82010a53208068f1d4a814330640b500ca184281328410a058c6a13586c1014c92985c929debc03718cc100dc643048b0182d0ba842806a1318ec100dc961041a92ad7e95803bc03725c416f200dba73051a47cc9fc03658cc15ab00dc62304cdc021cc801764087320804365cca010ba832804c1dd0e586c10ae749653a04210c420137600c6535053adcaea31952811800ab35e7c0371d1411b8a8c943a0403725041011c05bea3190e81731960b054a1cc6810ba852806a325d681a85c64b05d4a586c11cd9aa31d0e812dff02150ca01754963b0429d50a013e65b7a8d954a044d401b60b00780770a7431806a31d4a81431960b07d90c42410eda82806a3650e81 0x5facff5fd418ee009621505d4e586c13ea0f18ac147c83a962a05be372a596416f2a7592c107d42783a942a0588d0a584281261ca9d65b05b8dcaa5468157257586c11ac583ae10a010609cbc7fb2a5a414b800eca740459c3b1d4e0116b007fd6fd4d1fcd08c183c6600b77f93f17650b02bb7ff47d0723ed7e50b3062a42ea0c2010eba838041f03b69ce01a85d62b05fa43a1094598f77f0d4e41bd7d85808d45852c5a8a9f655281220016e4591fb4ff4183663a0b17f33eb73f088cc713f016e07e1fb0ff1bf018356390b07f23ea3e67be00ed655057c9ed41adae3f7259641a72d51b065cb546c13f217e1461c05b313e060c18d02adfb4f95f9cf85ee44e04dd9e9ac371fd96c1a72d61b043b0fbc5ef29f592c10feb83807aff72a8101bb56b5f84fc58b8182a0a53bb7b30073212071cf58ac100c973605dc8032e5c41062a0fdc9c402ea5d811c39438da943ae0e5842810a961080429d0420100c983005491d25946817275be147ec4f84a401e27b45a27b63e67ff62307a3b006284fc0fe0010c84817a70754ff45500dca80056ef235952811f712547566660794057e1bc4f37fb06f37600dca6104036990c15fd0743aa061ec1b83e88a11e02e14ca010b532080616990e810eda85806a3590e81062073013a86d818247a84eb7f306a0b35a94998c4e01adcf01b0036a5c41)) (cond (Nat.blt j 10) 0x1019a56f8aa48e418e613a365061944f4036590c16e91604760659c4e81859ef25b4c6c106106900d9653043d0ba92009631405ac84d431eb2210a9654804594181dc402a33b7fdc961905b1ea23233e1ed514f903b8188b25d358ec10621a70ba9758059d42a590e011a31390e6d97321904fe8027d5b20feb858043ae14a01061fcf00eca950437670ad0ef0eba8580405aa503b2a160185a963a0402755f5062c84a44b07a003b58d411eb739009ce5b1906812c5d4214c82010b732f2bd41d6590e8117453813f1e3160009bcfcc6b41c1000ec974047e3fb25864107f061c4062c060f89b018a90fd328060a1d8dab44904802f4193c061b018660619018600043200053a50f6a4f58ac14a04a87b0006421504e7f176d49adc96109058ef25b546c11f716a24a842f550d842c10eb0db71ccf72a58641015e42dc18ee0670680e3069008530205253708541080468369d50641975d64b045d04f4006963a7207fd01fc04bc0319514127d015c4300a983005e95f1a2012ca60f18ac11a172a017e15b418750e92f4060e12d82ac182c060c9cbd9e43c1099ff9f8092002a5d4810a97528045d0484a883b69d601063e9c882e14c2010b854280549ea17592c16ef0b10624a2430063017c5ca1ee6a5f592c11e0060910d1cd0186d6710e8060a9089dd81922060c10902d4c42010e02eb (cond (Nat.blt j 11) 0x116034032e0669e1658428100dc96504025d51411e828bb4b9c2c018af1c7edd658c68174a963a04150c42014f2a7b5ac1a74c63b04400c94192957fb258e411370ab183b29d60100c894d8500dc96305ef84c53f5ee9cba1658c2811fa419f018a42aadca7439042904c8022626806288a8006bd632062c5a9cce419c193a73e1b54eb066f06bc5f819421d50601262007543604025d4cc1541630b05054c42815e45ae005432105ec3718c42413a5d318ec10b8432805fe0f8b25758ec100bc989ff7258e4166d66f1ee0feba88043aea0a01ebfdc7a060aa58681238062b53d406ac062f8192917d3a872d1a44ba062c87c54a1d0681062d53fd49d3b428c79c7b9be1ea08d47987c49d47ac701aa97fc192772b1a24b8066a45f07cdbdea1358ec10c7bc6988cd4a10c6814fc062c80066c07ad1ede931d3586c1004bc6f8790cfc0509d02f1eec0372a5c1061bc8ac196b83a941a0546e15869c6ed1c84ac2d216a50e810c29d4ca011260b432c00186b57b1fd0ca753805d52586c10ee325410a060e9d068113d017bcbf8187616c0097544047fc4f9094c42810ac0875328054ca586c184a953a045d05c86ec6d44e002a50c813a8cad654a065f59528113343c0b01310b83108048e48ec193983a951a047d5aa60ca586c1060c729f656c10b83208060e9d4681432510b05d46582c1 0x5a94187e00b9856045d02e550a01a95d64b044064c002ea5d012eb2ea061d04ae617192c1067d406b56b6429068d0196337723223767f061e1aaf6a5c8641171062d03aea56010ba9538042ea54a01068d97ccce57dc025d48010ba94280419692650b85208047819909999c0d7a70619c18370698ea5358ec11710094320054a50c6810ca93280599aa4f586c1529310a040061cda9c1a3c3fb18cbc8a59c4bd44a031022b13bf62f1b90018726a632e2286702f4127063e8187600cba7104032a5c410e82702bb6bc3f85be064f81a390a7430806169d0e813641ff36a12f23b26b57643c752a05fe8192d062fc442b13c23900b8534049907ac18390a914010c40411ed019fc2b8ca1506811282251eb160a9d0681260003b03fae0a013b256e23300d959e8197c29a1f64250656c19eb5f91266b31af244d002150981064c88c60e9d4a810eb7528042e9d4a01064ec5e81c08c48c01a2a26126007d2eb23e0eb8328041c53c93b8196447b1fd92c10720ec752804aa4033b33d6721a7065d29d7592c14819e25f01ee00da8450501ec3f7067d8192117f1a0975a64b04ba83ec19b36aa00ba852042ea142010ba8518048846a82fc021d448100875200614a586c15b200975250418fd064cc02d4c901148e08cb690c864123006d4e14bddc9f64b04ae88b42d418b4064d058fb2bd92c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4d8cdf02a91a0bac6f4ba4bb04ac072f7307354a30e3669067a4fc4ab12e41abe06ab819bd069fcfdc5d0ac5be418f272507c1ec063065cc1965063e01ab46734a93b737d6fb0a13660feb98805090e3202e96b41818b75c2061066e98a9888d91b901827001abc6e76e1c54d61b042e504201060918dd3fc19b7829431a0406e7009540204025901810096100042ea44201a9d641a04bcc6bdae1ff4018c40c10770943108040735066fc19e706a981cd1ec196563b066ec01d9500100d6545041ab426607e29a9d5bd5b402e0c90113e066a916b826e0b9310804506299b854c9842c1009732006a7594e811c0a94d61b041c0ca50428110006aad1c0182b064e80254c8011710ba932806a75d0e81a9d643a04af4b890e8187bb9ed75a05d4b586c1754d61b0578e0a550681065e806ed6ee6e30648c9bdadc18b01aa631275461069b0197b681a727c18b633b3750a16270669cebc9a91dd500ba95605500a954104ffda6daf58c5c529741a0418e00628c2e94ca0167f27c7e22654eba54c63b04590a8cae01a7d061c6971d0e810ee01b9d0e81e988019a0068d8ea098c193e405f4bc10f00325d0c12f92f867b66d00b9756043ae5d601062ec3802e54ca0195c643a07aff72681fdc6319042dd384ac44ecaa8abf71fd92c1fdc61090418bf752c61b0406bb6e16bc37d23823d (cond (Nat.blt j 14) 0x101dcc193e77254196c4e650fe81b210b83e02f473c1f373e1e30658819e60ee0ef1b630ca0a9c1af106881aa84a8918186b56406b88ac5af019f86ae2a81730cbecd90cf85e8cee5d3586c1063e8d84bdc6c47816dc02a60043215044d0010c80811c006a9ddb802618cc106780ca18c6813602f316c010d8fc8193a4323a97b21e2720333972d31b0419ff63701da418fb0c19bc06bc4b985a45accf448c8067f85b05b40063e9d9c19334bb2893ef06bd82b419373b5066ec38c390ba5cc47a06ac03fb58c126a26b22006ad90b86ac1aa56a022185a964a042fc02e149013287ae062fc1afb336067c01ae0854963b04ce8bb20a58c681127fd6310904bd54be0a9cc68101d8091b31b167901cf90a9cfcb31080aed09868d2c8b81ca03c93a10066d82a071b911ff5ffccb46b07a5bc833721a937d4762fa1b51eb2f91e732732e67a13b1ba06891b986f03add4e0137413c01cf1cf4e0a624a3fe2b94b0064b0ea0b22c1d9e01a220109dcf0032584c11bf063941f8e983ae5920107a13601ce1ce4a4ac0ec672067c8fe8ad5388518813500eba840489c1a27673067f43916e4218bc019270e20cbc81aec3233225b55b10f40e513636e0e6011b81c4073507f00dba7506dd7592c13f52b03fb1ea0be1e0975c64b04bb8192212d01cc8307b4a50e566b067acfccab92ecfe403ae9d41 0x4193b01ed419a12b92ba4b34772ef4b51311320c1b6c3ac52906c94e9ccdddfce37943d423236068a419a51f900a974105c381b3d1b41dff8192f177062b56888801d4bacda0196d1e700197f7b352733577d30bf9bbcddc1b2f4753306c9890ed0848d01a2712f1300668c7ddcd4adcae0d00ca976051e87dcdf802550d811418784b120fa8037254c10ed954804bd17ec19286ab1ef068ec7c60a9d46811f101ce52c7d643a04cfc7e9ae8196526f068e20a59468100fe12a92a0f8cbe4794bb0dcda98186f068da0aa546810019747a87a946a325408dd0c0ca9dc8fd88a419fc124125065e07b1ca8325d52014fb06bdc1b303256bf36534332f008432004cadcc8186d2f34ae2f52f70018317a542d32776f3f3226062c8d4f906bd51b4aec736e08ddca18186c2f64ad007c25d354ec100d6327040354c8c100bbc51bb0619c07a9471f65321904ca2a3594e8136f061910c9946c101df108d0f4be0322a4ef06bac1b242f9067edfc4ba128dccc18ee1b1061d11b65d758ec136300196577977a4ed06ba41b222f706be01a276b12fb7634610f506ca1ed5c2330bf069f819ed065a43d9b4213e77651fa1ea1bd4ccbcae0ab84c4021d4c816e23cc061c45f03008543304bfc601ddc1ab02be06b981aff2f46ae2fb1b42e22bf5b8009753504aa0bb0b8f65d04241063b43b65d601)) (cond (Nat.blt j 16) 0x13a07c3b55dcbcdcfc6c1a9419ec7f9069ed5e41ae90ab0a97548047fcac41b72069f01aa84366080ed6548061fb596810ed652805edcdc0db8fc47df718c86411f50065321048c88cf25d4c64101fc41a7306dac1a7506de81aa906a848068ec918fb5a9428371944241fdc6519048ec4e8dfc3ae5ce01c973219040005420305fac1a6dd654209065f195281dc6520904037195c106e9891e90a4dc53209041a70dc6531907f7194e4122312f1e54ac0eb972804ed41865060dc2a594a0101fb12b4da070b553f2bb72717866d06ac419b47e10698c1b3b06bc84062c818614bb070069aff14c86413bc974c53b0407e953c10ae1c901aae066c5ef81a601e506ae01b690eba428052a4d901bc9d81b374e756742077f336fec631904ee06f807e57e653906cd41b6e36306d00875400402a151014a536027206d881a713657ad066991ad0c4990b3f60689c4b44c01b68135a9d754a0454e2a9d654a0402a1d4413f9778427064cccbc18b9065a52d0ec84d06bc1a286bc743d61b041a6b0b600186a06d8c4c01a22063ac18a5060d0035949c1769068f40354c9410e2a94d53b043a03a8180eb5d971d354ec10b16b60699800619518418e652d06ca52841a2d1ceac2060bc1a3936359f8ce88052c06ca063aa42646047a33506026706d841a3e2f2101a6400b842405acd5dcfb55098c2c1 (cond (Nat.blt j 17) 0x571f72594a41dc9654904187b06bb41aaf331066f81b355ff71187590c8641d54321904aef25b552c100186c53752ddc65329041836068cc186006b88ce81bbe06ce8fd02a594e016f7061ec192a1c1ae72f9dc6541907fb195241066c127af4634c3b25ce0106be01b2c729641a04ebb719042413ea27500186406c84182f33306edc183f06ccd4ac900d964705490015084c1066db7194864106a818a9e820e594a8143106bc41b251ecf54321907650c86416a36b73a6ec9f54b04f88827e37c06300183c5274fd5af3b806ef01bba06eac1ae106ba438cba819c1dc1a2423812532b075060c41b2b77706acc1b211e86bd641a2b6a1401ac1a01a7b5f906a0c1abb54866942d0e02c189ce594a8127c3e0014941a29dc96539041a8f93fb194e412a026c22e00ec9650418a00ec972804ff40520068901b240053215040194c94130ef198999372594641328fec9659041a7c7ba2af4b222f0a43108041a7900fd655041d7f54c424100182d2819fc0680f65a02fc7681b906bc82d019f506088b06eb41997a08a41afc06df01bb53aa06906a4ee3a92bb06ac93d09c54b0d994a96b01b5195a81f911cc197f37b0f2ec7f65b04ff5eb41a755a95e300dc95707727d96c1140194c8c1dc53219058e41a734a9226fd63219050f0023b0a9532804b907f88e47ec3918b92981a700018244e5 0x51a02fc54b3183b82887064b018f4065ae9ee596812f1201d50c60106dd97e0ac48241ec19240646f07fa06506db03b92880062e96941966062941aa2062bc1ba557b06ce51942f001d8c8014af06ea028828f19750ec10e90a006cbccac1f4037191c1070d5fc01b6406dc01dc2e594a010ea063fc5064941d4c42012ab47c0a0062474fd4310907710c424171ba1d0e600193e062c95f4187d069e81b3107a5733257eb06dac1c839818fb065c818e30629c01d94801367070bc1b3e06cd81c2006e801e81ed0f01b7c00c9657041b270750f000a975604aeccaf725d4e4106007947f4754360a92a406cac9cb71950e410039402e9d141070ac0062a81875069c8187f379152cc18a55b50c1b6f236d65321905bf00062a0ddc1a705697e336923162b062e5d6590a81067bc0567060b5fc41b6b067b9f858a400629418f0061c01a6d061e81afc37406fe15982d01a9b0076530052b52452bb725d4a414a5dc97409041b3d062382e594e0172e7e006206cc81b66dc97219041e42a5c820100742000490aa58031950c1005432004c9d5068100c5437051c0ffdabd29ff50c82410ac00fd64507ae7f5ac1001ab563f2519c0064801875560068f4186a06bb11df725d0e413630c5061fc1af106acccd419e206ce588c74650018fe061cd4f8183e068ec186806ba8d8b725886415330a1))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x16e90b64f50018ee06bad790193409406ed01ca9061a9aa81a6b0019ad5ed06488196d063b41aea341933758c41dd46e1069d94cd7a4036595c10b007862a0fd065b81bec336374070fcbf81c7c063d97883b65ca012803725dc106ee0800c76300771cc86414f309fa1206ea06ec0066a01b730a9526dc9731904ec41ad49d0c681062bd32f00a40873108044b1ea19f990019a35e3063e019a4063cc18e336b06b8018ed85a972a04da01bb000ba963041927458941ac86b5069a949c2941b4cac1b6d2f306f942ed6ddbedbdcdc44520dc9741904eac19418a4381fc4a19e9bc82c53acc9d04281002f9ef98a95c81b7e36ffd64319060a90c68100197b5bb063c018eb062ecefc1c6307f2c19c1bbb06ae019b032d27c064857fc19402ea11816ae0698d480c90d881c2d0b45b00704b673443711baa169cca8133f62536a4a900c6435041fd9d929c05b706eec3b8498b8a1658ca810b50ec6528041ba30ec975807f5948641364759632a052895a0aac9c47672001971063996c41972062c5b339070901aae062ec1bb50755a7070b81881bb106d942b91c42bc2c0d669661065841a2e07168a2f200a7544047063d8192e859642a041b7d0a450de93b8182b0af06dd42001900325d48133e4a9dc6431904adc1d0c42010216a58a810f206ddc1f80065a418a806a9418b206ea15f81b3c (cond (Nat.blt j 20) 0x1007643004029d0d010096424045d45a89fc3f5ce590a813bd0fd4e600a753004b852c4266f0b7375005c03dc1bbe36f001afa0054325052af7150c2410fe006542106631952816e7dc6f54b049e45b05851e03fc4fd2f8de80064dc19380729c9427205061fc1be906c80f0668419f83ab071d81d41bf13354b9064841afa28d841af0a8c642a041bfc064b01bae33306c983f17e01ac3a41dff7190e41527276066cc03ae5d0116827213a4fc4ed06ec8cacafcbe419be0a9566664001933064d051fd2e006fe41afc064a41bab3a73304b5063f41af618cf41aec06c8c3e57d41a7c069e1addae5ed53ac03f719410e51382734ed3e1270c975439040072917c8186c52c6b4069e40066ec1963081aec0f55f15b757b068f0196d066c59ec1b654b306dbc83e30f206fd40064bc19ba065897e83d0432b5b6068ed090196c069d419ff066c19e9f801bb206db8706ef01ab10f10073210043881bf306fb5ce5906810e85287fc52206d8819200019b7064b0193f5f70bb5ed0f1076063dc1af437f0a17819c763b6eb0a336106a801bf753d195a8197506f16006f9419418e15ad2b66b776b069d3710c86410a96428041d90ca01dc964390400649c19b25f20b606207e06fc98d8cf0032594c1063c4de43ad79c406913a0a96328041bbe7849d699ca01b702af72e062d372590641371 0x41c663b6077975c43b04006e9803259041069c3f71906410eb965804af00065e8197b06c3ee072e4de01cf646a37706d8d3f0196406cf41b4e901b3306cdc1b6a63c06b071801a1a0b80724418e2065070d019e4066981c2c41bd819f612648a1ae1a32b85621366c4dc36aa0f23b0975c63b04fd8dc02e82ec013107541080419b3132614c64164021d4d814fb000194c4810875318053f8fbcda42cc2d00065c41972066947067b418c1b3a4610627c1a4197d070ddbb43f418b90708cf941cb00af070acdbd3cc193b06cd0190dec1b2a70196736e6331a11370bc069e83d05568007320205df1e9868419c1a42c41e02c909f714c424167d0678429d4c6010e30b300196d065b83067a5f06cd90f5e6c1941979070cdba43e41a3a36b4ef064dc1b3006037706c9983419633e136a06cf58bc5dc18ff85a973a044a41e8fa03a03915d849419a60f300196b065b0197f750edc6418b306ff41b34063065dcefc1caa0a907094da53b4193506cb9e37506c9160b96428041c30065801be2181cb607398d9d8b05e84c02d41cba5070637fa061381baa085068e5e814ed58449c18fc001b262aa0f4fdc65490428a63194a810019b2065e819660659d8a05d9960d8c3aea1201072c41b2e064ec1bbd435581c2b4cd8d39c192f06ca0dbc1afe41d065c418ad06fdcf076430805d7f4201ba4)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5042513f0646be07485a806904a41cae066a803fae541fec9649052b10c0616c0ba0b6fdc9649051f43fc2d01ca1071d42c8b065acfc51cbfa5d4e417fa00ec97604d90da18ecee058f1d750ec11c0066dda8c19b80698c19eb0668d0ad29d9fc19e700c9643041ce300ba9710473fc1366dad41cf867717b120537065fc1b783bf06e94bd9806db9500fdc45042817e8186e4f54750adfdc4109041c65071b41c79fd43219056fc1962532641b042cd1a0f9e5d750ec10019b067b0678d9c41cba1bf0a206edc1b7f0a106de0eb11fc19a50709d64c1afc0764208043070b01bee06bf5cf9d81cf1d881d35070a20e990a81070fd9ac1c731b82ee57f0761700019ad068e01f81b754c19be066890819b82072e41abd067b81a7f0f00ef07199ae8193c4630019ac072d819eb07d06dd12066f4ea01f99b490642ec2e9185b03a994a011bf0638003aa5901067ac1c3beafdc9a059901aaf0fea7280400669d9c81a32066e81e01b6f3419b806bccfe81e41b6306dd99a05b03c41cb1071881c60068e616990a810e9068a41ab607e6630e875380418f0181c7007b0019a3066919bc1d4e841cff3f73a0525065b41b660763ad06cf01b6066507f7422e424b844001a2e071fdc6219042ed3881c3b0019a1068b019b46b007206da47066c91c0df41cc1b706621660eb06ac41a264620f8079 0x419f2071d0789cd12cd89819ac065a3f59042410a047733c1286291295f20019fb067981be3067c01c7246e074e419f6301b1be81d3d1e04daf06b481380f2065894072d11b01a64072b16dc6810c051a512a09cc92c419b01221a83f233b33c01b946fcb1a412900d6435041ce806a6ba5b45b33bd7a22b80e4fec6439056fcce078878d7c000686f61bc3d05b3064f81ca8071b9ae14c03092b4e85c9038c0170333069cddec3f44d806b606652e06cade801a7e7f84ab1353b97223eb2285bc0019f4066fc1bbc067a41c6b46714195bcc1d361b931ad41b3c06ce1deddddde45f99d41c7b5e52b5064b4cc41c3f7fd06be1df41cad1f60854318047d90a036240eb75480419a906bc8fa109806bc2bf77c5ac06f80ded8bc19a60019f06bb6b70614361b521ac41d477b30b96408042e590e010a4a7b964a041c7406db41b3506cc59d02ecfa52f1180cb59b81928064981c38072c81ca617f5be74b963a077258c241629235066811e4dd5dd806b5067a81a75067f41cf655ac5b43016a6e9074b06bc035951016aa13306cd419f800654230569093e466f5b006bd01ab8069a58881879076431804037104c100d4315041c72972d41b043072bc1cab0728c192f973d62b0418b25ea001973456e0fdd7b52062bc325d4a01071d819700019e0069adaac19f3073b0b073a802ea58416a6) (cond (Nat.blt j 24) 0x120299cd07e81b494316bc06ed4019500c10a75408041b2306de41b3f5b4067f01bf5073f81cf8073d81cf2065f8025cc9c106484025d4c016260689b6a5d524107194df98daa5758ac1066f81ce6001a2e06ae4242a6b506ce818bf072ec7cc1afe6686f51e906b068f57d8006ae01a2d781b3d07e72c067e01bf54fc068882073e01cf21a81a6636001a2c06adc1a3f067dc1bf4068851fdd07d72b075b87c4606ce01bac06bf01aad76d76b062f419bd124fc43219041e4029cc80162006184183d7ff0eba328056b84f01822532640b041ce143d066dc18674be3b24a40f40c006ac81a27068e819f206fbc19fc47a601b37078726075a5ba07b05c440c1a3806be41aacfeb9649045a419b70750fe072fd7f10ec3f019b5060ec18650f23b0001a25068e01d83b594e01225067bc1bec067e41c7b477075893cc19ff6e51e916e0f43b0283f11c418b31418a50fa06b90021cc981141b6b072d01cbc0c24b962c360066c8196e06bc418381bf47e1305f9001cdc8479da53c63a6e306da818b153b72f43147e23522a42e1bd0e21be5a7432001a340688419ec4f00f1474074fe16590e810085326041cb80706fe1e45d4e58ddb8019fa3ab062801b6706f9d1b01abf062b83dd01a91a806d090b91ed0ac1b840a342f33f5a45f70bf0619003c6a1afc1b66067e43ae14e01067a01be5 0x126243a1713354e27b706f892bc30ba7548050901e27068b94c9addec13bd8c53c80763060f41cff25d6a592810ad6a82e101d85bc41c65073d48f8c081aa70decc1d2f4ab068944001d324f8066f08c01d26001aff069d1cfc88d0fc1aa306a942e5ba46dd09d3901d635720b8069c53993a40581aa673e06b98ff8021d49010748c8b40325914106a885a9d6a58e8112cc96d43b077250c24106fd1d6a50e81ba9ed4b040736074a01a7e39ac13b81c3a6e600dca91041ce9435072f402a5c881a9c972a041933064d45a41cf3072a41cfd00ed965041b25069da0a590681067d41abb13d00a982004fc0295da81a2c628759641a051e43b69ca010075315052f90c41ae33f2002076b00081dad002072b80068f41ae9069c41a3e5bf7256ff0689c88c6a02bdcf5243a6e56ab06da81b2e06afd9e17841e310f506c1063d81870409067b978579026255bd5e3069b01928064a84c41ce8073c8bf419ec62007d2e04b90ac469001a3b069bc1ae7068f088504386e306cb08067b4f06da018ed073a41abd0766760786fd1a60776a90ad73b075f96f41a2506ff860ab07b471068c6a5f50ec1067a028c1c7e070ea165cca81073cc19e93aa064b4ea41ce5a95d43b060a54c681001a36068dca1fc2d0cdaf81b270c19e833c0a85b8068801bf997d653a04cf18b0d881a29001a3406b801a35))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x400b900985410400b9233002e0029d5041001b273f4001af300ba83204006bd802e60c8101ee803258dc101ee003258cc1001e26009763704006cd099800aa00a743504006cc468c07ae00ca6270407ac00ca6230400a10098423040077e1898006e8001d94401001b7e0076410040075dc01508541001d75277001d740054211040075c97ec0075c4010c8401001b3d77d072849847d59001b3c77c07207307281cb01a01d7c260471706b923819e484a962a047cc18750758519c0215084100754240401d485c10dd2a586814ad0758419790c006aaddd90f91d81b694f57204fb075e96a54a81aa84fd520001b3506aa9dd41b10f90f41dea239066f41d3b1a7061bd3dc1dff72a961a04197000dca71041a715bc09b991ad9e48e99c50bccd4077247266e0064311041aed087431804cc918c006cbc198606d901aed069ac706ec01b746276207f5064f4193f060ad0ed3d1bddbe40369d0c1259b00371d1c10a94328059c81afa67463106de41a24068d81978074d8076b06cac18c1881c6f2c5f5bed7073fc1d6b460073cc1d391eea7b5ac106cfc1ae80699bfaea5a4106ea81af306db98856dd7e819377ad060941d2f4b3081b76070899c99941a3366e590a5c6ae42e47146e01da1f071b10f57e41824c75d63b05085bbdbc69f590e8166e66466c001a7a75d958bc1d33071a41cf9 (cond (Nat.blt j 27) 0x16670018e5dca651904006394fa400638b729906410018e22f40018bfdca6319040062fc18320018bec9653190401b3ca74319040062e32990c6410018b8c964319040071d81cf7001c75fec6219040071cc99c0071c818b0dca6219040071c01cf3001c6f062bcdcc0071b81be7db96219040071b01cf1001c6bca96219040062a725948641005f41cfe0018a4074940062941d260018a2ca632190400628b7259424100187edca6309040061f87a40061ef7298424100187b634001878ca6510904016fda74109040061d3298c4241001874c96310904006e9d68c006ead1e001680feba7804006e8d7d801650eba758040163128001b7f66e005843ae9ce01001b7c6ba004f9de8006de95dc013c0eba72804006dddcb00139521001b756fc004dc2e9cca01001ba526a001ba41ab001ba322c004c82e9c8201001ba01bf001bb7076320804006df5ebc006ed1eac006db0036ea441001cfa00cba91040078d403b6e081001b6200eba8204012300fba7404012100eba740400749d8fc00fe73f003f402ea5c01001d2200dc8750400748003721c4101ff403b2994101fec0372994101fe4037298c101fdd8f407f82f701fdd3b007f64f601fd5aa4006ca52f000eb00ba7560407ef00ca6530407ef00c96550407ed1fd0038c0329d0410038402a5d1c101fa0032591c101f982ac07e5164 0x41fbbfeca21905cfc1eb87e9a75c64b045a4007ae06f8c074f06843d81f68346f01f3c0a1d47cdbf0e0075320044e4325cca0100975310401d50d01276063d801950c410769002a584c1064a5bdc02590d41075f80259500107a8c2ea55201da9531904007cf5bcd0a819ed4ef005c41f64078941a64001f3b0dbc50a019eb4ed001f3a0788cfbc5bdac426f0427067a93b00074b5de418eb6ee009eda80027a7ac009e418a4009e418af00197eca6ed5b040065fb25b716c100197aca6ed4b040065eb25bb52c1009be9fb59281001976c96dc4b040065d325b692c1009a5e8c0065c50e802667f10099818b40098cda80264a7c654a040262061cc0065ab25b54ec1008fe9d354ec1008f5984023ca74c53b0400658699314ec1008e18e4023774a953a04023574a653a040231849753a04023285ba72a04022e1be008ba9d3586c10019356ef001934c96d41b040064c29930c6c100192e06f800226743a61b0402241b7008841be000889d06982c1001927feca6590400649d0b0006499cc400648ffb29924100192327d001920dca654904006480f980063f7fb298e410018fd5fa0018fc62c0018f9dca6539040063e4fd80063db72990e410018f63240018f5c965439040063c72994ca410018f1c965329040063b72990ca410018edc964329040063a7fb2986410018e967d0018e8)) (cond (Nat.blt j 29) 0x50906f4007bf07944e82077b437a3225007941efb1e41390639dbc08841f7f769061d018b41b81b9481d3d073cdea11b01ab306ab418fd4be063ddacdcdc1860007984e01deb2bc7a11aa2a1fd97549056c3aebf66c107885de419b60137e50600a2d81ff307bdc1a3f4604677e107ca43073f5ef469cd0e0606fc0259050107ad41e4046507c9c1a3d07bfc7ac2e5d4a0106db01ef41bd1321fa1f807de01f247715e26e9a974319041ba3062c8407b9803b69941076fc1dfb973a61b041af342a0088f6a5cc641da943190549cc428142667006cd61650ca813f3001eeb1b41291dee41b6307f9c18641a9090ec1efd068cc6d41cf127f0738c9b1db0196f10006e81cea58681422006981a3007bc90c46c41ee807db01d2a27b077c41aea421061f8fb69cf586c1077a01ea0069be5f590e81061001ee51eb646b81fe10728c1df60075313047b81deb62c181a2c42d43407bb8182607bd8523753a961a0614e586c10a0c41ef207bb82833171073a09d41cba7aa0778c1deb069a81d14e1d06810638c59829c1820079e818e1061dc1824060e81b39001ee01e61e407d903d01fe0761065f81de173407ffdeb4f07acc1dad001fbb07afc7953077c07a589c0294c4c100a3211041c7b0f8186983ec79018a97add97531906a5d4c6417686b0076a83c019610659d0b1d941dea73b73c228 (cond (Nat.blt j 30) 0x52981f3d26326407f8427bb2fa36f52a07ecc1f6d06bd41bf107ba1ca018bb0a08ddbc0075f02fd7e81ea707bec1c243aa07ff801fb76107facb5018bb0043105041f3a13e0a0d86a098090758087a0065f1f9c3841d7c175461071f81baa07ff0708bd8188ea04007a48b5d6a58a816f3005c819a2067d469403aea5412f57c19aa073d9edc282085b962a04007cd08ec1d745304660b73b507bac0074e41a7306a84187d7f3075d41db95202f02e62fc1ec001fe20065436047c4a07cc44d4282d23707e9447770075324041a70069f01ffcc65dc4b0418eb520436736071fc1b7b5fe07fc41feb0649c1c2b001a2c07c9c1f741ee0a0a88d5eec9941d6e0b70b5169128dc9410905be50d20ca506c1201b74066e0196b33b26a5b10ec107fb41f29060e81923a75c43b047981cea07fd00214c90106dddea819e7066bc1e325e000282407ca08b8283d1f116607c071064085310805fd41b7906dfd1063cdbf002150d012c1eff06890907cc0815ecc2bc2b4584481bc90b41ce8975a43b041b6d1e3066c50fb72a5924107c881833a73c41b05e90dbc19e1065b80068801efb2284731654e56e57bf066b819ac073e83770063f86fc2ea50e016b97f5061981eea063a407b82a707ba418e8001eff22507e8c6fd1c05881ab76e20648419ab062e0581edc1efd001ab806db00371914146e 0x10a3a4ae44ac196013007dc8ecc1d6c060b01b2e064f5cf5fd88c019f8735001b0282307dcc9e41ff73d64e41b635106cadde81975064bdde41ab3066d4408e2dcd88bc19ff0bb0619c1f71001f722785538c306c901fb82c1ff606b381b2a065d1de0282231de4192e06ac819b40a4a428340a1b8f1f4065b8292b0659500a0f0283806a72b73d06e901bfe07df0037250c107006b9d2e98bc8065a01f2a001ff4069301f702764d3841b28065c9dd8282029ddc192c06ac019b27b60a49c28320a1b0d1f2065b170064303047b819623418ef0a291ee0cd08ac7fc70a0e4283506773a06e85eac1be106fec1bf77bd00dc94505cec1880372904122a009741305caa5068106afc1c63062c03d9c8c187a4b44bb7ecc9ed64a041f7c77b001f690623061eb101932001fec061101f6826e2d2e41b20065a9db81ff8006431305db8192306a9c19a97ad0a18c41e90658c6a81c650a0b4272a064c019a622306be4cb0007d989b094b706bf81ff2075b8286207fa9f9743109041967431610b047981960064df590c42410638c1aab06294507dcdf81cb1bc018300ed8528041f6007cd47881ab6432a61b0617690e81001af706bc5dec7e9dc44bc18bd07ba805c18be07cf89901fe2234101aa606b062802070f02824073f85e54adef0dc01af607ed01f6e77007ba418bc001aa5061fc1f67))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x53a81d781f023916e974a63b0436a5d601060b41876076a0980187836316207ae4074cb029760fa07ebc9c06d82a0283f1b32b52b338296c2ea0a480cbcb7f5067c41a2836f0fb0a5a02871203465d698ec107e841e24001a39375076942075d419a537644df01e3313b00dd01da47ae2b27b36ba06f82a5718ec122d0fb7548041d3c27c0fcba9fd6b059e5ecc4ec1b73068b418a300ab83f4ab089c6a41e2200a9633058881fa0077f42e59520107de48068c819e54818f607e9018b51362321019f7001fa54c9986b0b8028f63254fc32207e0a0d46a4aacaa4282906b941af1063bd4a819615e8576078ac1b7f7ac073d42d019a70a19c1f78da97439041a302018f4065f31974c6c1077f4f067d01f7c22f062c8040bfc29692632c1e340698032e706ec939c196e008732404f80293c06cec187b0608c1bb97b6001dec7e607e80a98a90e261241e320af07dcf6a5d4e41068ac1a3d0a3d06981e0b89e98907594a23b33f3370608428617751c1ef847b46610333c065df1934c6c1077e019ef07ddc8a818ad0019bc366330236001a2823729d4e41065cc3b29ca01363003841b3307ddcee050659400a3b41f78188e45fc1c49f89f018b906495cec1b3006890292f3600a0e852bb77fdc93109041d3d852931b048c8cb82f9cdc1d6e07dd0d9772a58e4133e065b402f106cb01976 (cond (Nat.blt j 33) 0x106aa4187c0c017f17c67a67900196817707b801da567e2a73a0001e7a06d90aa16ec006a94707f9cbb8c95ea01e3507ba030739c28b7076a519ca969f594e81001aa3068c0acc8b01cab0a29ce890cc1e25069ac0338a75d41b069d7586c107ae41a2d07dec5c01ee3068e9e8c1a24001fe12e70ba06f33e2a21e84029ab33b0a2b428ab0a29c70a5f81ea2073c45295b08e01f3a7a406de41b7b069b419e311ed0d7e806fec5e0283d07efff72a5a41081861069f81a6207ba41a26001a717ee6af06894006c33b07ef8b909fc794d0a2a8756907cdc1b7606780297b2357a1069a828a8338101b780a6a01e7f087510804406994183e08292e26c13600b0a2a02979141fbc06a27d1e356723377f069a0b881f350a298cd80215090133b0668c19c1fa400b841e32068a06ea5d74c6c10a2e41a3f060e801c287e072d81fb82be2bf521081e30068999d81d3c6a007288287a0149c1fe906bfc1fe152018287d072d41ce70652783340b00a0ec20a2dc1838069d47f81e69101c7d06cfdd902879066e41fb5066bc71f300aecfc01a661fe06db81ca0066e02878067f019ae6a6005c41bab36200183152407f98188cc4297b272061e8990cd4036a5c0106bec1fbd4fc07ecc9d06e820a1e41cb13700ac0a68c28371fa079941c7906cec287512e066a81f6c001802ac1fb20a0d8aa040bf 0x1066ec1be60a2e0a1c282c06f063981925067dc40a4982924062fdcea54a81073ef72548641064e81bf6060ec1dbe7e7069b81be8001ac282b066a81872061e42a550e017e7c95d64b041ca5005c29cf18ac1066a028ff06698026d066e81cf00a3a19981efd0639019760c18f9102824009b019b9073bc28e706d941b2d065bc1efc0638c197500dc5130418f7a72c51b0428210028223ea077e933280819af141bba3028ac002821327268066d41ceb0a38c1841f22069b29cb506c12b90990778928028702be6c1e6e001fff0a3d428ef073b41cff064b4ef07e43f0192e00f07ff8c9099419b2073a029b9063e05cc9b029337bf06980197f065c5606fa028f60a3d018afa73d62b041ceb2f700dca7704ac0192a0eb830804283b07f90192a00c98320418eb1f1622065d60e594281f654209046941fa7001ff72fd23e066ac1ce10a2e4efc1def2fe06cdc1aff065841fa60799418b50a2a428672c18ffa96c54b04ae4abc63829e20a3a818a717000732000724f58ac10a0f01e2e739650a040325cc01001ff12f7238066941cbb0a2cc1ef2296f428e1073c40401ff02f72be06ab81a72069d08dc0369d4c100dc75704814306c901e3c062b028a00a0fb153546c106eb419ef0c1eee1890a2f41ced00c069c01aaa2330c1fec2f3065b41a65067b8207bb452028bc073b00069bc1a6d)) (cond (Nat.blt j 35) 0x10709c1d21658c8023f065a029f2374069e99801fe707f8c1c280609c2938068dd8fc1bae070f83070a81ab0078801ff3070e0196506383a952a040760281afe065e800ab0a1acae5c3224330798c1f0192323c065956061841e790eca8380429ee0feca880772a58241064ec2a5a0ec0a6f5b47d36e067d47b4193c1f3070801c2200eca76043b83b29ce010a7f5ffc196300a97320429270a4bc19b50fb068b89ecf10293d0a4edce994a8163506e901c34776064ed8641c2e077d81aa6070801aab73883b752a041872065c400a188da019ef06fe82a270087434046d8010c81c10ed6438041fc28e3068ec19b8062b418a613f0ea94380419f47fb072e8fc41a3e073a1633213200975410428b97ef068f81de7fec61090445e50ec65380401950c01671062b0022a0a0e4cfc28bd0668ea7b59681061ec00770a2ec2935068e4187e067c47d1780192e0028363fe078b8807633c1ab27d1029342f66f907ba019e306fb81a3806d42500eda7404ff828ad41d3594e8163d7696672b61eb061ec28321f1064ac00a0ccce49e819e7073f428f53fb078ac1cca8442ea1524223fc0d6b81f34069f97fd1fc4c29cb106c10a0c000710a0c49fdd4e58ac12e73f8078a0184cd89dc19e4073e829eb064a8f3ff00ca97304fe0a065e41bff0a58819aa0a6cc19300a69214e58ac1463073e828f8 (cond (Nat.blt j 36) 0x108db9dadaec1cb8068f95e59fc28216791f006fa01c78068a41a270039c28a73ad0a4adef018e8069841d2b34044286f0710c18f4ca832190428eb33843800f0a28839028a43ab06f46f063ad06ab6ae23c07388bc81d4ced1b01e7c0b50a1b4be8197e0761283aa3614b3067b450a59819fd068e84070f01a671ec06a9999d0c9942c173807b2fe729541a04806f881c720688c1a210038428a13a806c46c063a0d6a86ab072fcc0a1a8cf819ea067e81a374b00a58ea3254e812ee071337468079e02c4183d0a1f88e01c8490e981ff910ae09f49dc1ebc0a4e8292e0a1e41fff066bc2accb10f559ee5bb56c1c64d51b04283b00287d3a307fd82f419ed14466a062f8306ef40319510106af939806646b20a3ac1c75063b41a7d0019ea0ba0a1e8e819993e89d01ebc62b073f828731019a906bb8c980067a42e4287937f0a3f5d062e7f7255241062e59959913e01eba629073f02871c65d41b0419a606bacc8c0061061b01a03e8287637d4610b62e40a7ac1a419ccb50f81e6e0a74ab37c07a90192e065a4f17334e4333090a5b01833062f41cec0ed95380419ee67c67f072cc3d41a2b0a4dc19e51cea998bfb19064107f8c18b50818b4002cd9c42873379081c6d06bb15981bb3002c818b30a1c8de028f6701a733ef127067cb72a506410ea94280585f9598e5a9c28e0063880 0x10fe6e8141ae027b07483faea56410a4e4ec400a2f0ae4296a23b0a0ec1c7c06ee83f0ca8d9c19ea3fb066b829b20c1abe279278ba9ed5b049b81fa400adc292a2f276f67e064e099800f90a2e4c9c2a8dc02a2e0ac4a13bf07ac43a93b8290190d0a6bc22f12b007bd429730a2c819e83650679c1da7281e376c28760022028a132e066c840679832b207be819e70a2c400a8ec28fd36a46a00287f32c0a2d0ef1aa01ae20a0bc1c701fe061bc29a06a706fd81ca606be01e680a0e41ca06be0ab0679428af36906fc01a800a1f8cac28b33bb3f63f40768da9cbfc23610679028ae07bdc1ae10a0b81c6f1fd061b8297f6a606fd41bef06bdc1a41e670aa071fc03ba076881e3432214fd41b2806b80282d071b87f0186d0a5f9a941bf4072901af6079982839071fae7b596810a883b952a0400a1e8c9c19ab0a2bcbfcedcccc9e8b981fa20a3dc28aa06780cf419bf075fc1da383b962a040371894100dc521041b2206ae82827071a07d818670a5e01ff141a819fc1bee071f81af006c9400ed0a2b4bec1f8d911d41ea50be6028763230669c28ab07f078131209d4b881f7e0a2981ae6066f0ce419bb0cca0b94aaaa5b716c10a5981e680a4e9ad828690a0ac1cea264381c6c0b7069893c01aae2800a2ac9d0cb43ac025945010919d4a81afe63b003a4014c84c10a2a0eb87f4b8c1aa7)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x1069e81afb069e00241ba40a3b428ef0a3e0ff89b4ff0297c2f307cc09d429a60a3afb550824106c9001c28ed36106e88293a0a3d8d90ff0fb029ee0a7b029e6973a62b041e27077d40325cc8172d0a4f01ab30829b60aaac1de8078d81cac079d81b680a1b41b2000406dfc28f33f93f7061c030a3981fe0004c828f23600c29200e506df828e93e8070e84066ec1eaa07ba01ee20a788dc81df2972a61b0401300a3c0fd8f992e0477a070e02e5d4e0163f0aab81e6b07a9c2921066e4d9c28680729c1e693a50fb85380548dee81ba206eb01ee60a18c197f004b428ed33b0be3a4546d829b930b0a9651805ad01965070e80194c4413292a70829e156b3264a6073841a6c06bb41a6a012201c380658dac828ea3382af12a0bb3a17750829ba56a069a4c941a6b4a50028e93374419bb428078b429ab1290ba3a04b13f0077a42067dc1ba70fa12507fa829f0289d01fb80778d1c800a3a0cd90066e8dec66b0078b029aa2ad06f984a02e4dfc2a3d0bb3ef0a7f429e807bd07c53f419e200fd96507f594ca410819f507bc0becb802926443b4007bcf29f596c107b076f8196746d2f80048c28e33310b437a2c6b029af0053217052a8fa4fc0ae41efcdc953190403b6a5410f11429e02b60658c30a6e029b673a962a0419b1373076067b81eed0028be2bb0a5b08f4283d071f81bbc (cond (Nat.blt j 39) 0x50d829b30a9f81bfd06fe41bf5068e4184ccca081d2f03fb194641fec650905ca994681829650a041e300eb82080401717ab010b8297d07aac2a2d0a6f5280fb90dd0e429ab0a9d828240a2f81f6f00a965304bd425d0ca017281f5072bc7a41dbb0669418680669c29f1751a60b05ee8476b071c80591f0fa829e307cd4292843107d842a620a4810ccaa10d50a829790a69d7501ab406db93076dc507a9c19a30619818f00a7bc1bf1829741a060a5d468116e06ed41ffe0a2e1d52986c1322065c40491e01f3d0a8f828fc4c1f310a4910b5006ac01b6a06147600965300432a54e013e442d42f4240a5cc1ce30a29840a88c1b6406ce5d6990a8136707da8ab41eec0a3fc28770a7d2a5750ac100d47307ce02a390a3dce07cb028ff4282c1aab06d95c073801b6e42a281dae4660a6e9084297e43d0a3142dcc8bfb29524100a9641054a9906814f3078a429e300907cd02a350a3cc03725d414270a8947068cc1bbf0a0981f7307b9f1f594e813e2079884fc29e006ea20a5cc68107d85ce990681004069adbac1f6f0c1bbb0030a3b42a77071801b296ea07db83fb2620106ee403f40a68828fe4243c28f506ea8d2471850065435065e994e810b97328041ebd334062f81a7c6b2070edb9000a5f8b06e98397a654a0442028f01390a3e4ffdb81c895e41c39372332169062f01b72 0x1065881bb80a2881bee0a9dd88428b41a9d750ec1002891fcf981b33079a42b3a064e02a694bb07eb42aae0a5b0282506ea01ed28429e50a7cc286c0a4981fbd07f95d4a986c106f00dca53041bb4068e0dbc5097532804029d4d414dd6990e812740a0b1306f841e01e7e0a8d8007c0a9bd7e54ca986c10a1e41df206ef018ab0670a8d0007a301fa50aa9829644c1ffd06e811dcef81b2b0732ec47946e0a69c29bd0a7ae1525cec106b84282832106ee81a390a9b01af50acf41890d0710a06fb9fc4fd8292f3f30a4acd90ca01bbc181ea20a5a42a320a3f41d0198fc75d61b042d0c4201181df6006da75439041fe800da975042964010881cb60acbc1a3a01d5298ec11825d50a01066c8006f07de82a7b0a4e41a11a01f7446c3b306c801e360ac9c3b610a011c1ff106dd01ab536d2e046d4620a6c429bf47e4a90a7e429bb0732f906af5eec1d3b4a607afc1e770a4f82a270a0e028f20696d814cb21369ce81753a61b05cc6982c1066b4000b843404196f066d819b8001a01f730a9d029320c1f634ac478603c5db130a7dc29f30a6d428e4074942afe0abf02a276f70abe8414709ed419b00a4e0f0019c1f720a9cc293100dc973041f610abe82a256f50abe03b650a0100dc94705d4380a69c19ff00d5415041b7307ad0a0a8d8293324006207d84293443d07db42a6e)) (cond (Nat.blt j 41) 0x4006cec1bfc14000fdc6305fec03f195417ef0a99dff8186c36f0a300cac1b35060c428bf718c24136c002dc2b3d4ab0a79139c1fe24b607ed82ae30a6a429a14b20701c1c722e3071b81c6a0a69c2d819029253e67ae525073d01aae076903063981bf8caed65a041f25075e41a3507d841cf906fd41974002d5394ea82ac1c604b04a90a78829f876c0a49d7f01bbe72006fd02aa8065bc1a344ee06fb41e26073e02ab69cc86417c0369d541078a81b66da5320905441662e5e906de81d690129429be60346546a0828af0a1cc1f6e07ca82a780aaa96981f70002c11a51912b4fd01b6107eec2abc0a5e92bc29bd0a7cc2a2133806fc41a70073cc1eff0aa8c187a064c01a2f07d942a6907dfc1aef07c0ab42d0a59863734f737b070c419a20a4d019800af07ee82abb0a5e41a0283206ed562d3a12b01af6073b0fcf25f58ac10a9ac1b3f0a73203f64ad4a20a6ec29f10a7fd2f82afc0e82539070a5f828780a4c81fe907fc6152986c10a338506cdc1bee069b41bf1075901efc061dc2a660790a837c11d4e98ac13c1aeb062859743a04197d3760019ed0789c19e8067dc00a7b029fa0a0e028a70a1acd4fc06ec819ec38000a9750051ec29f85018fd1e10a2941d01bef0a9806941e7a002981fb10aac829707c282906eb0d097543804fa51e429e827d5e11029754a9d758ac1 (cond (Nat.blt j 42) 0x106ad19b82ae6a96c41b0451c06c2af50a7841ce20a7953942b7707e305a97c64b04296606fe82b2c4340a3b81eb106fd41c380aab42a3da96d41b047b4283a073f81ac20ab902ae2368002b740a79029fb0a8c41a3907eb52a178c60aad400a6cc29e30a7e82a300a9c01f3e07cf02ae04a70aad034aa06eb45081af94760729888c2a3a0690a0e01cfc01b89ef02a390686b20749c00eb0a7842a3c0a1e81ca447406bddb9c1fe86e40a4f429b598c642a0400a0c9491d8429af5637a906ea42072891c81af567b6636af07e9999434a2067666068b000a0c548c28e60a5d81c320a0cc1fa507e9c28f806cbd2841b7b066a8c653a057b81a2a002aea0a6d81cb73380730a7e53d029ac0a6e829e10a7a52e829bc0a7cc2a294f606dc01ab0075ec2b760a9a41f3707cd42ab94a00aab51f81ba6201af246f071fc1c63060d81cf5060cc306690447a47f00ca953041f7a07ea019620a3ac192906db8dd0ea080ae0a5ec1a6e06f88006007506d80183c0ad0a5d8dcc00a9981c60071f01b6d0a8981f3447d06e8c29f007cc91ec2aaa0aad93f019a10709d1dd1f01f7807e9828e906db0dc86064a42b01a6c06f8018fb0a5e42e550e0100dc613041937952c61b04193d002fc1fbc0a6a44073f0dac3065f51cd1e01f7407e88192e373a85c63b0429c1a6706eec1bb6064bc192e064c029ed 0x403c50afc0025d0d011de954b828680a7f58876a5cca410a3d02b213aa7300a7faa5f10ec1014ad3f82a370ad9939c50aab440a2e4cd829fada9643904a8c1c28077981dbe0a5fdddddd02af073e333628381d50ca01071f829a4075942ab37aa0049c1bb1071a180a7c42b310138c2b213785271d3e82a770ad881e23141bb0061076eceb830aee829f60ab94cc828790a4b09f5ca98c681063c41ef80aaf8012415f1029f64ff0a0bc2b303ac078bd3e02a315340b10a5c95c81aee0aed01f730ab842072fc1cbb0e306a8c48c19330759c186c074cc19e207fa42d404f70a8c01aed07dc82aea0b0788942bb3101e205330a4a4187307f981d32061c12f018019e1003078b53d82a730acf828b1601cbbdca9739052a829f30abf93f0ff01cac061a58e09e02973063b41f340aae804f406a0ac9029f0073c5b082be44bd1235800690ac8c29ef073c029f34f30ae942b1a4d00a5d6a5f152c10a9842b3a2c60abdc2af107ddc4b72a5d4a41a97dc5b0480ab977150ca417e90a9a1fab2a5952410060fc0630abf429e9073a829ed4ed0adfc299434adc64329076a5d0641070842a240accdee01fb60a9901c227e162673206a801fac126ca9754906a5f196c17a97bb003d1e0a7a13a02b7a0abe029e40a107394f20576c0a7a82a370acc04072b51f41b2043bfdc974905a9429bd4b8))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x42a210a3b02b2e07c4a8001c01b8653f0759c2b290a4bd5fc2ba60a9c82bb8075bcc8c036a5941ca96439042a76079c58e81d3d074fc1e6f5294e0a64dc3b0519c1bab7eefdc310904057a0ae842a6d0631820a5841ee207ce82b727a114006a17c141d69072c82a72062793c15e42ba00a9b01d3d07584181876a973c42b0403fae101a96dc4b041ba50a78c006179a4ec074f42aff078d55ec2a7d075cc1cf15294003ae99010eba6580402a594812c29393d0442b6e07fb91f1bfc3ad94e010a4c82b3d4e51429be483a190a014c29750a3914e02b22c9541090771504241079981d78015cc2a3a0a2801ce7074d42af7078b42a7500dc545041d760799029ed0abe828e0b65dc4b043a194a01e8fdb6a040482b603f250c864107abc1eff76e0779403cb074b81de6082b3e35db41eae01138a077955ac1d63073853e53c01d2d0abbc1e25074ac292cca73219069cf10ac11a50fe8738042b3e0a6bd2cc03faa101e8fdc6a0419b1eafdc6a05bd51ac3a194e010ea65380428b1075a42aad066001d240ba6438041ef7073ec3a1cca010a8cd3b9ce990a81074a52c41ab7001d200ab891a11981e2e078a81d28073e02a3100713a00c9745040184e0032a5c0100452b003072f80082ab9002530074902b370a88c04d4cc90afd0630597a643a05fc7f590ca410ac9403f699411029fd (cond (Nat.blt j 45) 0x1481d2c4c2871007ac2e02cb8394fc1eba103077981d64074ac18a6d643209041ce9002dc7a42d82d5c314f41eb80b1f42ba80adc03ae992010a8f82cb30b2d4e074901b62061de5cb186c10678c2ab100dca95044981bf256f141aea067c41aeb0a9f01ce5062981978ca965190420add11c49a00067cc1c60063c81c62001e2c33b071841c3f0078950ae061c42aac072dea5b14ec1074bc346d339432a594e410639c2b6d002ac39828a4078a01cfe00f0ac0aa00643270450ba6328041bfa4be5600a5ac70adec300ba96504cf1c0aac41cb077f06f9c1d295640050ba642804296e067076d002a590814bc074c45075fc60fe87280400a224296b0640064325042c690a0a81e724b9581db0074baebf72681075edfe8fba6a056f1100dc6550428fb0a8b82ac2b3d060d001108c00d6c40096d005b1075cc2ab30acd41e6b495ac2963341da907a841d275230a5854d95c1c0c1b019fc31d8428f70a74b30ace7255082410a8a41ea2076d00075075c500b1c01c0b07cfc2b330a4e55a41e7f4ee7fb5325af0769c1d255625210c293d07fdc2b6b0a8a72c31b041ea4380075bc2b310a4dce567241e7d4ec7f90a4fd3fd85ad0a9d028ba076941d210748c1e670aec81d7d0ed9828066310ca81060f42aad483ae98a01483ad90a0147048900dc53506d9370ec1076ad9079e43fa1d601 0x10f707c07e701841ba5181d670ac842a63062e81965cb146c10b3882af406516a7403714441070d56c8d67500da623049dd5b01de306ffc1c33216142101d67001e829a8079911e018eb001e48981a22061d01af80608c00b385db01ca3381ca1003c81dc8901d03c1206df80325d54167e0aff02bf6061c418e7067fc1e600b2f41d620afb01dc2aa547226eca95219049b800ef0ed074221077f15c01d370aec12b42e995201678063b830afd42bf3973c52b0418f326d26f27e0a8fc00711fe0e70aea52a81b42a7a07aec2b6b064d4e07ce52cc1cb1073f41b6d066c15f800eb06e1fd0e9070074cc1df8101c3b065082bac4a9071901bb8076e01bf4070a050afc0193418d0b2fc19af07ce19072c0a80006d1fc0ea06f06c06dd830729819f8070e8193197592c1078e01d3a071e41d700aac41db606fc81c260c2bee101c77003a03981b57801df5101b740a6a41db506fc41c2583ba62a042bec062e420615394b006bac907389d80187b074e01e36003983907e03941ac1a019b85be077cf2a58c64106dc55ac2a6d07b9819f3073db25d0c64106bec193b072bb718c824184b963a04400654370402995141063e01e39465074c42aaa0759c00610640adf11f41b33060064c018f80adf800610be1f00630a1cc282d0aebc5074b0a972c31b040371854100dc311040747b0286f066)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x1076ed7dc183a062c17bc1c255f87280a6a8c632a042c380a6e02a2f074d81b65701b330714b5005432705e9c012c23f12d0768158c18ee0a7b818643e0002c44ac8f84b02bfd0b3d82ab407bcc60a5dc30b0dc2c330b0c428b50ae9c2075fc18ed0a7b4efc01260b00ad0ad882b27076d81ab55e55ed5ee5ea06bcc1aab0b2f92882c24064b09064ac2c41e740ccb82a7f004a84948f04a42bc2b040a6cc29750aac81ef1242b610ac981db55e45f25ed5e906aa9c883d92841d31202c03ae55201081e784e7079c81cb9072dc1d3a06d813d41b3f0a9941b7d004a02a84948e82b5abc1db35f07200729d7882be10728419722f72bd073b400ac0aabc1eee1c6076c825e3004942ac2a048c8e02aae07bb46142b3d5ad076c5795bc040ac5ee6be0aefc2c35fec9749042c3d06a941a2c0abbc1dac066d81bad00d9651042a2c065b819e8074d400af801d7406fc81e72008d04841d75063bc18f4074cc02335a8182c261425bb070f81d73077b829e2003fc8c82c250b09d69c357d075cc9c42aa45e3ebafd6b040076a41a7e5e0068941bff57c003e88bd9ac306ff818be57d076a01a245b7069f400f90a022e0fb0c1d01d568d6881f210670b3881da7075b82bed063a429bd0aa8018bd074b41de9265063b90d02c21070e60ee5ca81003e01e270ad082beb0b38028a107bed68000f922b 0x10058c3a89dc5941a82a28442c36482b6d079c81db306fc4f5e6064982c42a42b610b20aa0728c2ad8801de5075b050abb468018e5062e4025908010b1c5ca50c68106de41af4070a94c53b04290289eec1b81db3005844f09cc4fc3981982a24342c32381daf064882b3d076a41bed079b82bb607ca01a6f7dba0a5b1075c8cc050aee82aef98c543a042066a41a24073b81d250ae4fe2f5004f44fc9c439030aee01902a222c2d290b0c0c076b419200acec2b7e06ba41b270b0e02b670ac071f57e890769c2c66141cc1d2200dc523056d02ab0078acbbc1c7b065901b4193e4fc004ec4e04f49bc3881882a2024a06fa41a6b6c1f24196b41d6e06dc82d270b0b81dab063f82b390adf01ae706c942c360afd82b650aa071ed7e07076940314c9410c2c63973c62b041cfe2bc5b12bd078a02aad071e0bb01a819614f9064ec0065cc2ba3079c7150c8641073a4013613826a1370ba1330bd7429fb10506f901a6659a881eff076982c2900ba966041ec28c1f01f42b3f063e02901c755f2076dc1d3e0accdb8db91bcc1a2906db819ae07506db41e41bab077ca7531904196e4b9002e82cfb0a2c81efc0aaf400b96429f75b00b094900a6420043a990a01182b2e076f42c705ec6315f95fa066ac1ab2060f018b272a431a041fa00818687e80a7d9fa41e2e1200ad004c02d440acb02c6e) (cond (Nat.blt j 49) 0x57bc1f700a9c44885806e42c7c0abe42c2036d0a8902a20167121005ece504945078ad8fd98d9a18e818b616c07fdd2985a10bc1e790b1c41ff937e1ae11ce0367772a641a04182c07dc01aff067079f02bfe0ada42a2006af01976522060b801794963c48c2070ac3078a59845a85998e018620aac01afe079ec017d44b178393122515081e28660169062cc1ff442c0b1b81d6263c4a3071c9995dd42b790a7a029ee0a9f41cfc769065e41b3e52006fb41bec33207bb14ec1d2d073dc040a2ae17c0d9918fddd0d9c193ddc97329042c6c0b2890a818b107fc802ac175485e85dc29a95f71850799c1e3f42d0709d7902076c0296b0b1fc1c7b0a0360072dc29b7072e0044e18d2ab17914442c0709978c1e667714730097325041de50b1fdfd018262ee077ec03f651410e74af077841c27071b55a429660b1c00145d8b2a8077c81dab0aae01de300a9d7c819361fa0b1997ac28e87370030f8065c80103e129800c3dc1d2e0020f60abe4016b205c0a89ade5f190e81a7c643a041bfb076d98c5cc01da300563c00463c00363c0026e5005a05a49ec3ac3b855e21a9061d028620ad942c3a081df4076dc1bf50b5072069dc1aec067077c149c3a819b0102c320059c9e858c3a83b445e10a1842c391a80ad901873630627a72c61b04dd12f81aea065077b94943a019aefdc5109042c2f 0x400836bc003401c818710021680740629c009f2c1d2000267c00607107649a2f20744459453db101e637ac066f01ba1563070c325d506410819b70b0f81c60068942bab074f8dc00201d81f2d57c075b81d38001b41c46ed94cf062ccfdc1dfa0a50b0f07d8197d07ce0186c070c801c40e60070c0371044100613e0fe0061b61250050aecc01512e80bf00440b9c1e210033cb98480008e2e5065d00082ca3004151800103075d401092e1061c000c28250032bf1819f60020606818e201b2bd106a4713064812f1830b2c82cb0062ac1c458d2dc1de862400dc423041ce83f50ac919941ce7078b8ca801469d8a80186a01df00051a7070cc0106981df400307ac80082bac0080805849cad121a2078b58f1991994db430b5fc2cad0b2a42ca70a4b42a78062881a0192e0a7cd7ec1ca312106c898881e7f00eb9640418660b0e85bc183d6e0))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,false)],[(583,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43b6d0e01003d82a610e0101007654380400f20ca98280400f00ba98280400ee0a98428040201d94ca01003a832a606010040765308040000002f041d9442010049c2e484201004942a4842010048c2e084201004842a084201003fc25c84201003f421c84201003ec1d884201003e42d484201003dc29484201003d425484201003cc21484201003c41d484201003bc2d084201003b429084201003ac25084201003a4210842010039c15084201003942cc842010038c28c842010038420c84201002fc14c84201002f410c84201002f803fb700100500fecb4040102e803b72d010000001fc10b700edcb20400b500edca60400b300edca20400b100edc9604006800ea98004006600ca98404006400ca98204006200ca98004048036e1c4101000cb8710407c032a1d4101500c987504007f00edc6604014032e184100e00b976504060400b87650405800002bc100b87630404d000a876504044e00a87630403c4009876504034000007c100987630401002a614810000000fc100a9842040000009f0402a1d1c100000003c100876450404001d9088100e00754270403001d5088100a00743240402001d0c84100600742170401001d084c10000002fc10074203040300108410100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 0x400adfeda6190400abfed961904026ecba961904022c1f80abcb876190400a7cb975190400a3fed6519040266cba65190400a1cb9651904007dfed931904007dcb97319040079fed6319040079cb96319040075fed9219040075cb97219040071fed6219040071cb962190401bb071cb8621904006bfed521904006bcb9521904006bcb842190401fbdc742190401f907ecb742190401f7da742190401f5ca742190401f3d9742190401f1c9742190401efa9742190405ffb4c8641015feda6090404ffb658241007db2ea58241006d06813cb8760904037fb59424100bfed630904027fb54c241007fed610904017fb544241003fed31090401311e70fedcb804012f1e50edcb9804012d1e30edcb880401e10edca880401260edba880401bd0edc9880401220edb9880401720fea9880401700eda98804016e0fca98804016c0eca98804016a0fba9880401680eba988040084a400f61ac0edcb780401aa0edca780401a80edc978040084a800ef1a50edcb680400ed1a30edcb580401a10edca5804017f0edc9580401360ca98580401340ba98580400e31790edcb480401770edca480401750edc8480400ba0edb84804012a0ca98480401280ba984804016d0edc7480400b20edb7480400b31690edcb380400ae0edb8380400fe0ca98380400fc0ba98380401610edc6380400a6) (cond (Nat.blt j 3) 0x4dc509d94281002e551d8c281002dcdb509d8c281004bd51d84281004b54dd84281004ad0dd84281004a549d842810049cd8d09d8428100494c9d8428100cfd09cc428100da951c8428100da10dc8428100d990d48428100687fb6a5a4100bd05fffb69da4100bcbfb29da4100bc3f729da4100bbbfae9da4100bc05dffb65da4100bbbfb25da4100bb3f725da4100babfaa5da4100ba3f2a5da4100b9bb2a5da4100b9372a5da4100b88cbb2ea5da4100bb059ffb61da4100ba85fffb21da4100ba05f7f721da4100b98acbfae1da4100b90b87faa1da4100b88afff2a1da4100b80af7b2a1da4100af8aef72a1da4100213f00aecae0bef2ea1da4100ae4abb7261da4100213e00ad8aac4cf2e61da41004bffb699641004b7fb65964100bc32ea59641004a7fb5952410049ffb698e4100497fb658e4100ba32ea58e4100a989c84972e1d8e41004872e5d4e41009b84872e1d4e41003effb594e4100afb2e994e41009bb26194e4100aeb2ea5ca410020a70021bb009d89883d72e1d8a41003c72e5d4a41009bf2a1d4a41003affb594a4100abb2ea50a41009f7b25d0a41009ef725d0a41009e43972e5d0a41009df6a5d0a41009d72a5d0a41002264002260009c48b02ff2e1d0a41002e7fb590a41003cb2dd50a41008982e72e1cca41002cffb58ca41002d72e10ca41003cf2d50ca41 (cond (Nat.blt j 4) 0x1ba5c62b0402f5b85c62b0404b4ba4c62b0402f1b84c62b0404a1326b74c62b04047fa74c62b04032bb54c62b0404aaba3c62b0402e7b83c62b04032fb43c62b0402e3b84c52b0402e1b8ca92a0402ffb5ca92a040327b4ca92a040335b3ca92a040323b4ca82a040331b3ca82a0402ffb4ca72a04032db3ca72a0402b1b8c972a0402f9b4c972a040327b3c972a0402f5b4ca52a040323b3ca52a0402a7b8c952a0402efb4c952a0402fdb3c952a0402ebb4c752a04027db9ca42a0402f7b3ca42a0402bbb5c942a040279b8c542a0402e1b4c932a0402bfb4c832a0402bdb4c732a0402bbb4c632a040421974a62b0403ff74a962a0403fd749652a0403bf879632a0403f9749632a04016f543862b04016f543762b0402f8437652a04013b547632a0403ef742d61b0403ed742c61b0402b3b32c61b0403e9742a61b0403e7742961b0401a9543761b0401a7542761b0401a5532761b0401a3432761b0402e23bd427651a0402e0327651a040123547631a040121527631a0400ff3b5427631a0403b3427531a0403be1ffb8c210a0403bc859210a0403ba849210a0403b8549210a0403b6839210a0403b4539210a0403b2439210a0403b0548210a0403ae538210a0403ac438210a0401b9543760b0401b7542760b0401b5432760b0401b3541760b0401b1531760b0401af431760b040276 0x142bed9f65b040429ed7f65b0405edbaedc5a0405eba9edc5a0405e9b8edc5a0402ebba9dc5b0402e9ba9d65b0402e7ba7d65b04056cb87d65b04057ba87d65b0402e1bada75a0402bfbad975a0405b8ba9c65b0403f3b97c65b0405603f3b87c65b04056fa87c65b0403efb8ca95a0405aebaca75a0403ebb8ca75a0405aabac975a0403e7b8c975a04056387a965a0402a9ba9d64b0402a7ba5d64b0405a0ba5c64b0403bbb95c64b0403bbb85c64b0403b9b8ca94a0403f7b5ca94a0403f5b5ca84a0403f3b5c984a040572baca74a0403afb8ca74a0403edb5ca74a04056cbac974a0403a9b8c974a0403e7b5c974a0403a5b8ca54a0403a3b8c954a0403a1b8c754a04037fb8c654a04053fa8edc3a0404e8b87d63b0404f7a87d63b040375b97c63b0404e2375b87c63b0404f1a87c63b040532ba5c63b04036fb85c63b0403a4b75c63b04036bb84c63b0403a0b74c63b0403a7b54c63b0403a5b5ca93a0403adb4ca83a0403abb4c983a0403a9b4ca73a04033db8c973a0403a5b4c973a0403a3b4c953a040337b8c753a04037fb4c753a040333b8c653a04037bb4c653a04032fb8ca43a04032db8c743a04032bb8c543a0404a454a983a0404a587a963a04047b879653a0404b5c74d62b0404b3a74d62b0404b1974d62b0404beba9c62b0404682fbb87c62b040477a87c62b0404b8))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4fd03cd1b50e14fc3eea0a010fba838043eea12010fba85804ef5d00dc96304037259414d1ad2cc037190c100dc62306a17192c1a83c62b048dea1318ac1621457e583202f84ba4a647ca8c743a04bd42150ca0112a325d2812212ebbaed97a051c00c97d65b0725f58ec10a9754804ba952a5ce81a8c542a042e950a01c54d63b043b004200bb527277258864106eba9ed6b043ee9d2012a600edf6ebf26c101ac72bb7268101abeebb7268101ab6ebb71e8101aaee7b71e8101aa6a7b71e8101a9d8cae3b71e8101a95986a3b71e81018bae3b69e81018b2e3b29e81018aae3b65e81018e6a3b65e810189ae3b25e81018912dee32a5e81001e7b2bf5ac1001e7b27f5ac1017f7adff5ac10189325ff5ac1018b97eae1ff5ac1001bf2bf71a81017eb29fb5ac1017e2e9fb5ac1017eb25fb5ac1017e2e5fb5ac1017daa5fb5ac1018817b2e1fb5ac1017f97eea1fb5ac1017b2e9fb1ac1017bae5fb1ac1017e1792e1fb1ac1018dd9caedc6a040635baedc6a040633b9edc6a040631a9edc6a04062f5b9b7edc6a04062d5ec87edc6a0405ea87eb96a04032dba9dc6b0405b632bba7dc6b0405b832eb97dc6b0405b6a97dc6b0405e05acb87dc6b0405be5aa43db87ca6b0405bc5a843bb87c96b0405ba46f87ca96a0405b85a487ba96a040431ed6fe5b04042fed6fd5b04042dedaf65b040 0x10ba4a74721d0992a54c62b057a5c974a05ad6125842813b952f0a053f54a963a04380150c8201690ac04fa17e47f4a10ba43280693260e816b90ba854804021d500100ba854041ed6a60ca586c10ba8328048d6a3b64e81c32d61b064cb586c1182e02e9502013e5854932b04ef02e9082017693260a81780a54c32b06972612816a0842961b0404e54b016b46c0b907f5310a14e91e30a04390a467c3a337b5294ff00dc63304037194c1a84c63b046c01942902a5d0e010600a74270a9732805500a8541041f07842ea14a010ba8538041a6a3b65281202a50ca01069c94d63b04fb15c250b586c1943d61b0697250a81528431a058fc04a013b06f5210710a243e369943d62b059d59c42a50c201853962b0694f18ac1a3c982a04ef03b6616010ba53080559260b586c137f011dc4c92b02812c198cd893985a90801c41cccf0ac95d64b04a3f13694ef0654f70670a8542804021509810854208058d4ee14f8506933c667665066a3c952a043faa0e01952d61b04700588fe01e01a41accd02a550a0100dc97304fa019a55358ec10fea82806a3b65681011a54e84901c8cd37259464133bdc963190403fb69410eda7480419d323c326dc96109052b52ac2a594e016c1f83b65d6010ba7438043faa1601743962b05154210c8201754963b054c9842c10ba75480421d4ca01a75d63b040) (cond (Nat.blt j 8) 0x42f828805725a922d4ed245816e42905857cc58c9ac80608dda8e8e90f18ac10a50b43108042e90c201085ac9f10c82980009754504a0075432052ec07b356b22652726413a0be5ec13c3687231395384e600dc9710540098633056c149d0c82a02950ca010a80660650ac732961b05200987500615258ec10a65dc9dd4a586c1a85d63b048a4c752a06931cca81c75d63b0449d4ca586c1f653219071f654e8122401c9029c1b10a14c6814a0753961b05896931d4e81c75d61b0405fe5b04727c28819804f2a8c975a049881d84d01f9520c8281548732a055218ca81dc6320904ac805655301eb0ff5b112132d6e85691204b916b065122a85c62b043980215008100854220402150c816ee75c901ac31ff204a02a5d4e014684643f03f25f65f26f1582f1437c0003b595415785201ea6b43f63f46aefe53219057d41f9bba5cb546c1c97e53b04db401e04f60f40781fe0ffa4c653a069325ce81d97321904e5ed46706d44500ed635055e81d8c4201972d31b057b8027b975d63b0470e40e2002a584201529610a053a4dadca58c681572276c95d63b0421cc82010a95328042ec0972d61b065d7586c1a4c972a050a1d46816b90149c021d0c813a43a24f60eb1e8d975219050e1d4a81013b069d2a148c3b92a8f34e1210e58ac137e682e950e01013a5295480690a2cc0b856a (cond (Nat.blt j 9) 0x46e46ec7a86f47b86fc6f07806f805f762c06c62a69b2b60686f627e06f06e7f326e0feb85805619f89385aa7719086414b6ca96519041983fb1920106647e1a05387b51a1ec65219041d4e018a09e0037195c1ca84209072a1086415aa1314ac1061e9eec037148c100dc52505f5c1d504201246b021d0c2010dd992dc6541904bb4026ed654309054d6a319528166cdc6521906a5bb56c146e009a5ee8f67d136411471017857e08e803faa1010fe8748057c82ea5d60100ba974049f0e6bc26487ed65a06a7b596810ba954804a7a87a63aa130cac11ad08754380403718941543962b040370c8417ad0084324059bc4a2a5bb4ec1dc632190518405b1ca962190598d1c5085ba74a072a584241493cc5d04f1d5258ac1015a17856b099dea03faea2010feca78043fb2a2011720feca58043fb292010feca38046beebfb2681dc964290469891fd1f51f31a71653c5ed0b612a58a8185a964a041b83fa9d20116176d16347446c46217713b13a13e0bd1650a965480539429508201165d654219069fb59681019b48dd5f14e16cc6945f85ac5a84dd7f45b4e94de5cd1ff83b402ea11010ba8408042ea10a010ba8438043b6a12010fea848042a06a4336d1381b176e5bd53b437749651a05d8d7902b8b015d08bc69c58d7d4594dc5cb05893f41953bd4e4b0ae0d8e578d2adca594681 0x132e2f66f0260263060ed4e9af87882ad589ba078478daa08fc0190c9010084320048c001950dc11b13c8f898a95318ec12dcd9490700dc7530771d50e41132063950a5d4681f654219053330a9ed74a040060f4c90bb06dea31d4e81194ad4a4b263a95c63b0402ea55010169889838c25d4ca01525121a8c754a04072f5fa5316b777b1f973f1b6859732a061650ca815a3a94d63b05c9871b81fc1b500be4b846b1eec5940254c901326a95c64b04025508010954328042ea50a014f8235a94c63b048ca0a50c6817e7018c9c8d7b87b5ccdcc4a9dacea5f58ac12f02b822200da973056ac285db5de42d82e02e42ec59818282441c8849753a04c4f6849532a0402a267c6242ee4fa7b212626a5f94ec1013d85ed9e81faa5f596c156d849752a040984c62b05c88021508010fa7f40f84f916467f3888438a125cca8116256c01891781a95d861525cac11641ba0f5954d62b05f901a53cea5758ec167a01bc56f18801d4afc1c46edc84776907807907a6330641818720a60a70a80a90aa0ab0ba7418046fd3e84d49e08c9fdda80fd88e803725d816655e367b4bf0aa00dc92305fad9b295324ac10b201bb18c17ec1c18b9e7cae81b1be8a886d9bf0036a58c1072071118cd9ec7a87acfc508c7b86d86e9f986f13b53952ed9cf2a58c641668199801b05ac5b1d2594e8123316c2fb)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x7b2590a416a70fca838043f2a160185a962a045b20ea58a8185a963a042a58ca01062b09e02e150a01062f7f98c864162d3f75afc97e63b05ec8a909edbd0214c820123c52a961a059808e97d1ccb586c10fca52804ae65535cec1caed95a0406e037b00edca005f89990d81d80ac1900dc961059d43f2a0a010fca84804b8d05a772b2b63c55656c3723279caed97a05881dc06428015ee0aa58681426061ac50168dc9deedde5457900a9742045ad0916342e10820100b8424053317e818677a082a751a07297586c11e1751960b050a944281cad974a043f290a010018fd12c1fe2806ad1d2a0186572e7b0061ec18791214b284a972a044a8967320b844e9285becb00a75400490fca54806129d4a81ca5d62b04594186601a9d288183f064a5ca1ea8d983ac80eadca96590772a586411315666f4061cc18710f94aa26b0feb8480729f596c12b80fca748051dc07726b66a163d23c7a27a00fb0fa0f80f90f67f67be3603280f20a20ba974804032a5c410702f42ae5fa6b872047226f27006e273061ad5c95a9be1bbaa5f58ec11f10753a10ba40b289c60e550a810ba8308048b01947d82ea54e011fd0ba9438072a508641839420a056f76a5842411bb061b47ee54f58ac11ef22d018c418691ba53e26a014e4015084c1542f371d486416543219060e5d4a8106190066f6a462b76e 0x40424769066c4026184c17e9061a5336a008421304adc2e90a1cc681276063847c06109e98bd7064d985a55f9a82d61b055060c10e184281002d50ca01200061b58b1ec18d1ee8032e9c410ca7328049a69f594e81a73d61b0418286a23220b5420804c8d884c90c88073b064cdef0f1f54f23380b4320805a841825a75d61b04b4625fe33801ce0187d00ca97705ee0ca14c818ef060e00372a5c1064901922063f15f55dc7908fa9cb586c17a47ae06080aa32a7596c142b4af675749610a042e10c2010b54308042c86a75d62b04329d520143a66c5e20b854080451fc4e5a73d62b0405730875208048fc8c8192300b43240612a54a814e44ee1b31e322e001c93f57a4cf418f40a552d00df8dd0df02911b8d996c0401fdcf85c9818252e10648818290a600eca970550cdcb2a7b5ac10a35ad00ef9c8dae96065c1306806098ca9aa0e90195e90bd13f818bb06400a975204bf83f29d6012018ef063b615258ac15b707517e73fdc97219041ef29f58ec142d84a732a042e150e015af063d05a46da12a5ce8101be8ed5ff59fcbd8829ac4c7cd3215ed06d5bf7732ad1c1d96ec9be16a5d2812a62a74418bb065fd8f90a3725c82417e32ac83a972a0725f586c1671063a94aa5c6815be4cbad52aa01ca5bd1f94ebdfdd9e402a5d5012ef5b82a62fa5e62ad1e900fed6507b2588641) (cond (Nat.blt j 13) 0x1627dc9753904077c00a87310493ba2796260ba732804ab0bacbfcedaa1758ac1a8d975a04197e27963127d0a75318054c6582c1f65310906a3654e8147f00196932d57230ed03d0ec5cc8ab59f8b88b818984b85d62b06e3b65681065dcd9807702c2e14ca012fca85d73b05adcbcc00873108042a4c4201c73d61b0724f586c163062c2672f5b8d973a04bc9c9c07ab466767063c018ac0763ad066e99f99d99b018247fa3200ae5264a212940194bec3f81993b88d446701a60705ac6f000ba8560418753a90665e9065e99cc1a55dce9cbb992ef428310a04c0019f07bf7642f80648cae19cdfdd9ec182106106890ba8e904d8ba43dce88994998af09b89bc014c40c10a75328046061c44328610a04da8baaa3594e8100197b0a73208041a48f14f4073d26aa85d61b054fd5842e0c4201066a83d61b04ca1442812e201ce18f4bc59bdfd489039c3a1b84192e0619c706b4002e10d016aa6640b8320804196a5b982a971a0550a4403b6a0e010a083a752a04822a373018dc1f0b84a753a04dc0c0eda828041f20a9cc681731960b043067b8db9094c4281238008918d51fc2a0076f061edcaccadfc0d815a81927412e12d82e9d020132e062cd766163962f7e77bd4e96d19461f60b96b3060e5a5b1064f98dc2e10ca01a84d63b0612a54e810eda858048b01c8cc4cc9c47562f0a2 (cond (Nat.blt j 14) 0x5de9dd0fd8ed8ed407ee0648ce9dbacebc4f493aa3ab3f3a8ed74a0403fb5d4111be7f9cc86413aac94e73b04eb1aa4eb819ea001a23067f54ea5ca8166b0ca5308042cdcc8037f85a942a044c419eb3ff1356f2676067e407e400ba8420402a151815770a5430804afa16950a811647656ed0679818ef067d0ed59dc04203b8422baed95a0407bd4bc0608418f23bc06288fc85f43e8ef403729dc1dca9639045e82c772a582415f9066d818ff0e94202740658c5ec1d01aa9067b019ea0b8410804b0b42a7854a62b041a6b171849631a0612594a810fc061cc18210fd4f11780fe1721430e9120843a62b04acc19f101c8dd9cfd0ad40060b88bc3008fc3ec9a94940007543305d8cfc0ac4006391fcdebc182a069f818743e4067857f82d504201066e18bc19be5ed066a8eb418f30bda84d62b049e09e89f0021d008132218d8c2f539c8062edcc42f83805c430f22f80e5061a43cd5ac22be6a173706e01eaccc0b89372c066c4facab007aa066d019bc63554a972a04f9cfa5ca8b80cd802a150c132f00183a7f22796a0a8d972a0419e22e101fa5e94186a3ba5f46260a56f20b900dc6130578c19a033b4bf08bf19ed9e4f90ca4a94c066a807e71654be0b46240a3065e41868066fc2f9a915e96b002e0c9810f2a758ec10e85601950003594d81060f14cb586c16b12ea3a93be 0x418b37ce72343607b76d765490d018e943316709fd4193906384cc44b1cec3c179c0060d4187953447b722065e05cc18fa2ef099c12c86fc7d97800065a41878533060d1d8d0c4be50d96a5dad0c818f1063e51e90cc3b65d20125cf08c51ccb8325fd96c1975d62b040365d4c13785e153d43b081a6c12824bf0bf8e90e88193f43937713b37362f00182f6a43a7654320905d0f58ac100b843604be43dc180695080006290182b062a1088bc51b8029509013f97b33b106d068b019391764233ff4646e1737068f8006288193e061b54a10a0196e13846f6f6063b818a62ea065b05a551c1a3b7604273a914612c4635b65ae2ec84a963a0448d0b421b23e60648595bb01f9818b2a8d974a05cac04293be66072a461062c00064e41868523060911a952a58a81068d5ce9084e8dbc06f418e8422007543705cbd0a01a3c068d94ea58a816a46c3b694e010fea53805e8a9765d281a5ed84a04192c3fe7bc843d62b0610b586c11a6a5ed94a04b9cb00192e060f53e1fe41872064f0fe0193e12843f137061db2a7592c1062f50b45ac4e0ac86e1c599841a2872f727fe6421905bf018b4062a8ec16a0eb50d84a0fbc94355e67b64377203eec95e64b0584f297592c118ecee3b65281caed94a04fe03fae0e0113e5fd42c43a972a040060d1c9c18ad42f3aa062d725f58ac13a80818fe))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41aab06aa41aa706a8c6f9b8aa5358ac16f53fd0ca943804025d0c811841a908fc0ac41ab22ae0018b9066a91d019ba064eaa5758ac1069e0ac06a483627a9064c4ae0aac3805901ab077f01fe1ee819a218007176977d06ab804f40639832a552015bb009754004699fc1ec0197ea92d61b0400668818b1061b4aa4193246c066c83843d4ce8cf01a733e72a34687a206aa5de0ac0192a2a42f82b1015a418e50668418b0061b018e756b0628419af00feca0051a819b000feda70403f728011784af1a7064b91f9ad019fa06af818386a80699418e61f01a9fca6219041861322060bc03f2a54107006f7347d206cd81a79069dc1a73069c4295042016b56af3286ad6e7067bc89cccccd0ef104e3196ed1a09dc963090518f25bb4ec1006530304ea1dd821d4c201065d5288398ea1bb4056000d96530772594a4137a738069ec006288183e062e54f42a58c601063e99c128c1a6d2ff32a3b33280699c1a6f00a9654056c50f82d8243d0b37e11a23320c1a7817763b37f36e3a337347c7bd014e8187f06481284e9479c196a068c5ea0eb05bccc5b990ea58a81479069d85d4020c84c10e700b8324040536065b0187b063f11b01a676a0067810d90dc1f06f8193a063881868061804b42a40062bc196b061e818365352f01bd065e50d4197b16547c174063ed1ada8419e706aac1825 0x5fedbf6a75d0e811b80ca932804ca504281015b4193f069a432a54a01063634532941b04c17a7e14f586c1061802d4c4201529310a05aeaa4f586c100193c0649d78818e35667f2065d8bf87c9fe938419a0066a01a9bf14d81938069881a7a065814a4195f66e66467e2a5da9421904bb0c067c4186b859420a04ab922aa19a009542305a62b0054202054e5082810b852080582e65117ea06bdc006194b0954208041af37e40975438059ccab801950d413be094320804af53840062dd8e0036a5141539529069b41aa17b3069a42d61b04ad0b06a9dfe01aab77027eca4d63b04911794d0c1aec7e12e34f87757bd2b2a9d754a0578001a027a29eed9ac0062c41a307ee0ba8508041a7b181aa6297edfd402e149012a1690ca81853a62b05ee81ae70018ac0698dfbc9d41a770098211041aa16e252e064801a2a6b8859743a041cc5e31d758ac16627b2271a95d64b0432a54e015f27ec0b85308040063a418aa065a802e611811b7108cc02e10881060b002e50981066c41a74540524063d96881a2c0699002610841434249b8a06094b01489eb819322ba7b6064f019fe068a81a3666e009843104fe0ad0aa01aba0ca941805881ea00250844117f3cdf019ab3018252e022b2b30018bf066c819b0061ed1e819e04fe2b0060e818f000da9750419f906894032ea441064f819bc) (cond (Nat.blt j 18) 0x10a000192f5b27fa06ab818b8062c81bc2a828029828c183c06da4006cd01c8025484c1062d03801a3c001918b41aab29eade9da06d801b2c062d54a50c6812f9068e9a6dc062018a4196e6271c03fb2901eca6219056adfcc2e81aa70648c1b7b0699d5b81b680b26ab6a900a9545042c8ba19c978820c8a88ec18340b506cede98006a941b3806cc09ade8c2d80624060f0182e5232a1425001a39621065f41968623064a41b6206d9148c2ec1a67069a498c2f02e82f56cc8cd5a898819a1067a54e5dbc1ab506de418f30b906a8d69c19790aa060ec18330678548819b74ba2eb4bb66b0620ca920805e89df9df01b3706c8c1af93c28030b507c060b01f59b8025d4c0127e060b50886d01e4182f30894cb1a940065941a38068d81926064841f94801a665a4060c019b433c060e019be3360638019760a806ab01ae40a906798026150413ab492942b4d920a54c6811c32a50a010a80095422042a0182a1f53330a9060a018742ac0095320050a4c4281062902ea4ca01068a57001828066b01830066d98a9d654a04c8860b943280418a02eb06898e907061b02e50420100196e06ae15e01824066a0cc20a5d4681060ac19b15675f5069cc1aab065c59d532fe009420204c94187c2e10688a14a586c147a7efa94d61b04ff83b614a016a97f71d8841a60a5506812fe06193153586c1 (cond (Nat.blt j 19) 0x428829028c006c9150f18ac1360241ba433f36100197006a8819af668065ad7b81a018c1901836349061e819fe3a66305220f33cfd818a2068a0ebc1a300f80f27a4065981bbe06aa81930643b65520100dc95704df9606bd01b2006ec81ba90feb988041c2a3775ac1059cdf81c28260008432205bc9ba1c893c0ca4dc42d4d941c42b19d2e7b5d281069d41863001a7c065a81ba1061f01a2206bc01b280ed46a061c0df01a81b020e22f42f506f063b81b3b36f069d019c1a028818bc06b001b276e56fd36e061ac186d376060941b3a0198998019a7069e83ac73ee0606dc5e6060b85068a03c01b6737762857806bb8193e06ed81aa25a9181b7306dc41b6d7e00ec7ac7ee0ed0ee0f12764bd06dfc237f379061e0186e06880de8e9c037dc97ed5b0419f4065f0187206cb8e841a6ea97d53b040717064e81bb20fec988041b7e5f95f32ff6ef0019a163c695064e01bb0069f168c1b7d0c1b6fda9542905a9d73ab5f7018e019b45be0e261300eca630403fa994106de458c1a2e0c2c803b590c15f35e92f96e3018d019b0065ed43d05ba060883a42f81a2c00a754504d075061b42841bf4009754704193006ea01a7436a00dc97704192b06e8418f900eda910403b6618106ac41ae906dc81a82b19f4025d4c813a05ec066b819f6067b8cec2d060ad10cea90f58ac1081a3f0e30a5 0x15f906ff0b6780ac06dd81b6a06cf81b326b4636061f81d41a785e87f206306ebc1af8065a81a3c0678819ba3402a584c12c02a58cc100a965304706f881be006ee8bd5fe61258ca811fa060e81b38068c819fa5ee5ed6ea3ef3eb114a4b883754a62b04d43b0658406dc06290bd8006fa0b9dcca986c17a601a9c19ee66f069bd6fdfd41b3b06ffc19797e906e981bf300dca63041a32972a61b04193f00dca730419b606aa019a206fe81ae6062f818b6062a94ec1a64068e8369d0e017337310ed842804cd048ccd54f01b2e00b5426041b7a6eb06e902cc2d61769d281401b9d4a986c107188e062bc9e8010c8081849653a061369ce811d6aa5d698ec1753a61b04325d52012705bb731a60b060a5cc681014ca986c1f6532090613694e8167f001bad06ea4da818225b300369d5201b8da75a04187b2ee019c01aa866e066d41b81a58d81a97d0183c4c1a365a606bf01b280f9065b01be406ac16dce99e54ff03f81b753c18a8062801a2e068914a0eb1ae074eb09cb0314ff8187a3390b706ea418fa061f8187c06a801d8186e0780a5001aa7065d41b330f80ed0ec06e7ef7e906e901b66061f42883ec1e0cec0066cc1aa66b65f2061f81a223aa062981a2c0f73fa068d03f01b737a606c981b326f072a0cff001d50c01061dddeccd82d04dc8e418f706d901a7d0a0061ac1f818e3))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x53066d08009632504d06ac510609443ab2e22332310608c1cb0069b5884182b06fa01cb23734a615fe56947a12e41ba1068ed2f1d06582c106ff41bfb069f8183a23f3ad72623e2e63a7854a61b048e08e406e8068b419e9070a439838419e4070f01b2862f0ac5d332706ab8e060881cad069a8f066c1ab8dc128c30087430047912d41bf84aa001a60068adb9819e70709c3902fc19e2070e81b2662d0aa551325214c41af61ae400190c841069a5aac1aab5fb060941be2070bc1a631ef3019ad4a05ec062fc18f31a8068c41bfe06ff01bfa1ab060e4cfc1837061a47d4ebcaccdc81bbc0819334b34a81e106fd8dd819a55373711f36243355a7626062f418ef1bc1f21fe2215a30019e54bb00a4302040210c00100ba8460612e8c281001a3906891afc1c200bd0b8066ec1c3306bfd89828ce28bf81aa515fe41c29068f47a460669da94d9ce801a6b5e11a70cda9fed5e419655a70ca4308056947b407670ca7438052cc196201aec1a20141ca00b90b46a106ff019b7070bc1afb62207f2862fa06a857c403fb2981066881c240eda738056e9cea58a812f637901adc19fc0b50b067d06fe019b3070ac1af75fe07b1803b2a4412f5069f17b1fd81bb300dca9104cf41bff065b4196b00eda9504f062881a6041caa5868106384183b06fa006b06b2067dc2c02ac19ae070981af2 0x1064a018fc5f706ad97d96bc27e81f23ba2603b9066b99b8bbcacc06f7068f01c380f50f0067cc1c6b06cdd8f82ec198188cd81abd6bd37f2f07a3081833063f4e881aa3001a70068edbd819f75fe2ef0f40ef071801941c37067c81c6a06cd98f42e8184cd4192606aa8ca01a742205b6064b81ab45b76bc62b7419be4b17a85ef636635066d96c58dc19a2064801b265ee2396317763634665b32245b95b85bb062d81bf701bd41a3a071f81a6f067d802a184c10f20ed6ba070d419f0071a01b3463b0b80637cccc1aba62a070f81a721fe6c19bc4af401cb9069e0a79a060b8cb5634ed08f0bac95fb063b819220698319758ac1070b81c2c070a0c94ed9cec1867061dc1ba9223141c24008432504af1e92e365d281224630066c48acd818c87fceecafc18e9063ec0210c0811e7065d9da87f41b205bd5b22f1360064f08b16b806ed069a41a346ef067c190ed0e8070e419eb6b5070c01c6306cbd8d82cde68cb96066dcb15106ad55060a483af2e62372356250e9060e4aa81c22060fc323c5684be08c9018e50639d5d58c09e13c41bf600bc0193c06bf8bbc06ed068c819ee0eb0e66b3070b819e9071841b2d6340b171832c06acd88c1837060b41bea5019b54bb3213a72623aa3342e923b33a23d001a66068c5bb019ed583a83941c36067a1ac81c2d071801b2c6330b06d732b) (cond (Nat.blt j 23) 0x4db01af366307180187d2a10054324055073bc1cc19f4071d801d950014e4064fc19271bb068e4df81ae9c63d62b055e8dc95e018e00c566c54a732a054a00728069b41a291261216ee071a41a24071f01b6866f0ec07707336706bb98f81bc19f04e37f2061b1da9dea1294ca81070a819e723a4f326b27f5fd06cdc0726069ac4903fc1c702828419be0eda54804db41a210629c1c66071e41b6566c0e907407036406bac1b019ed0ba5328056cb29758ec10669418b306cce94b586c1070a40214c98110bf616a5ce8185a732a053f80067fcbfca9c19685a401bf41a620fb0f66e3070f819f9071c41b3d6640e106c06833c06b8d8cc183d06fe819019e50690719c18a306b2643bd066cccecbd0006985bf03e83d5b881c3d067e01c7006cf198c3801ac19ccec1ae263214186606e988063067901a01c66064d0192c064816c57ed7e81ab07a47383205710cbcc19b4066c95f5d6a586810aa73b064958fc0067edbe81a3f0c3e03cdb801c3b067d81c6e06ce99842f81a4194ce41ae0630061901ba4064a81aae73656f196bde88bf81c6432c06ea0193206ae17e419203bc670072f418419e23a24b5075066c8ad40258410106bf41aff06ca4e915e95b07c18e81923001a3d067e5be040f60f16be070e419f4071b01b3863f0bc06706333706af98b9f067801901c62070a53941930 (cond (Nat.blt j 24) 0x4df09c96d31b04707298ff5c88f901b22672061f01c390a3068901a01cff06506298ff81ae86ba1fd52263f7b24ff00ca842043fb212017e063c06790d9029829d4a41be407a1f5062f0dd818323b40648323b64e8100d9631047f019624376792285a0060e25cf58ac1001a6c57b06bd01b6a57c001a36735069e81c7613312e6fb068c41ca906dd59f03e4290280dd01afb66b78187f3f76ab06efc1841c72073e01875070c81f019fd3bd071fd3c1a074941c68071809f8a062dcdc4182f060b56f990b0067b496761818fd1418e10d68212a586813e106d9148c1c2b5a62ec1fe3bf06ce01a66068f87e418681fa6372af06bc8ba8fdcdf0ae80733069e01aaf068d18070f9f071c04c41e828819fb1d9d03062fcdbc4063ed6e96e44b01c7d5c2b819eb068bc182b071d1be41ca706dcd9e83dc1f8dc81af966970187d3f56a906ef41873070c09e8fcd6814981af106b9dfccdeddbf1f594e815a110ded8f94e98f14854e41b622e05a473e3bd01cc41a7612f12a6f7071c81a2d072941b716780f50a007c37006bdd99c1871070b81e019f962a67056d001a75730071c44b84a41a2c072901b706770f407f07b36f065894bc1ae4060c19bc053500975350418e852d530401c3501cb41a7206aa12070e11641c6a12b126068a41ca13690609d6d81cfd6f3071b81b6d6740f107c078 0x4077076e2d116e169072e933c19fa7363f8072c4010c80c1090c436ed069e4076c06acddb85b059dcd01caf069a81ce206eb9ad44c82f42e4eb41cb844e658941b346a4062e0183e060801c7f065d01e10bc193c01dac1ab276d16b166072dc2f01cae069a41ce106eb5ad04c42e0eb103582ee0e600da633040298c58100a931205cc0fc803658cc106bcc806cbd9fc2c01a3142b6bf6e36e70628c1b6d06bd41b23360329610a0403724cc1322064ac1c72001ae076406aadd9870729c5904fc1a62072e81ba66ad12a0b50b13a5072c0919115cb01b2c67c062981c6306b902b41a2e0628a5d7592c12365ae5ff53f071b9fdc1bef0c1d39067c5685881e865f594e8167066e01d8c1aa876116113c072b46dca6109042a42c41a2a0728c1a3e072d81ba26a91260ad3a106ca0187e5fc067a1fd0dd9ca329b4c6c1317e018270ba06bad6c0b06184eb0db54c16dc006a95d81cf84f84e41caa0f29b546c1072801a3b072cc1b7f6a61230ae0aa37e67e12006bcc1b71070bc006a8dcf84f04ddc901c7f068e81cb206df9a944882b42a4df41b24674061f81c3b0a51f9068982a8f981ca806a0748419c18a842028ffc1aea0d9814842adaf019e87e452d1ff3687b4661524242071a4196843d67f22e5a62019ea060f8da80068f81aa273d071f84ec4d81a39072c41b7d6a41210ac0a8))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41a7c17a7660f9073d01be01646e70ef0eb069a0efc1b666b6063801c7d0637c1b2a060068a81ad8dc186620f91b8470688864300cf9dfd1fc8ee18b82072cc1cab063c16ccba89fc1922068b0ee4df1184d8cbd4df8197856e0b33b5001ae477f77d17d178073a4189e068a4542f0e60ee0699c76e0069ec1cf306efdb990dc19a906094ea4006e981ae377e77c069fc5f05dc1ce8061741a28110b81cbf069e81cf206ef9b945883b43a4ef43941a66182a5d42010076500041ba66bd43656806088bd0e9819a6001a7c06bd5de5dec1ae0072f05e45d01a77073bc1bbb6e213f0ea0e63ba06d841ce50f4781b250e20698c33bf0eda7580418b4656d419fe6bb760681958c41a246b006be10894d418e4061a81cab066902909dce91585a8419a87f4060b81cb56672ad2b401de41abe17717273f072e81a75073b41bb96e013d0e80e43b806cfdabda0818e3060acc072a82ec197f01dd81abd778074941af4069e45d85c5cf81cb9069d01cec06ee1afc4f039c38cedc1ce26d806362f060f895e74d9420417068883c41b2206cf9ab818b8071d72a758ac1071b02f81a3f070850e509dbb5bc5bd418b13b006dec1b2306a841b3933a37536eca7d92b0418ec331070d01ca907286d365ca8152e063ddca5842815670ba7208041b277ad7af0a75438042900261d0016785ec2e053f42e 0x17c3981d21073b41aa0064c9a06c00eb75405ecdef403ae1501dc6542907f718864100b85430588d6dcb00a9756042a55020100b95430403ae55011819bf0854308041a786a0081c3b33672d001ae6c975429055b01b36732ebfdc9a055f80073fd5d15d99ec006b9c1d3f069c41cbc070f41b3906c8c1c2fbaec65a07aff72a8166d1797770b97438041a703f3066d92e41cfb572001b397bb7bd781b22073c019b9076b421d042010075417041cec074bc1bf706fec0372994139c85057d341aa6611ed1d03b2a1601323181b2b4206730075211041cb5069a81a68072fc18f83ed0eb540804fbd3066bc99e16d4ca81b5ec63a041cf2569001b3006be5ec881280eca758055b17b819af008754504182606090c8802e151011801d50c41066a0981db01ced3a90ad06cd0fec2b8fe16bc3b2952010a701eb81af33deb01ce1066a84075881beadca6219044841d2106fb5bd01cb8072f81c2d06fddcc4fcc1a6715ff4f94fdc3ae15201068f019a476812612206cc019384ed6ec01eac1aac7a9301af0073fc1beb6f2072d81cbc5790eca848041a6417fb29864172f064bc5063a41ca60c1c3572d624123073983fc1935fd63219053a5ba007a506bb087a700eca6507fb188641063941ca200eca9507fb2a5a41fec9619043c00081a7301e801ae577e074b41aa1073845f85e439c1cea) (cond (Nat.blt j 28) 0x41d6b7fa00ba7540402e95081101cba060f17817b81bb0060c91f81b402a150010790761f13670084321041a2e7f84c1c41e5206ba00060d41b7a7a341df0cd000b4060d01d67078076b803b2a141064075ec1c79701c03767060a4182d0eba758056e9e80006eb0183106dd81d64681b81841d41da1127c965429041d611835e67770ba965805df4006dcc1ba906cd0d124075841881d3f07279706b101bdfc81da87c1b2c075f81a2a00632170455e1fdc6319041d69075941b81a241e633c6a87ee24cac81d6d0006cb01b70071e5798c06be5d913941801bef4720eb9758041a0006ca81b6e06cbdfb41b27075e41d3a7e90ba75380465f6008432605d817a9cba9ec6b041a16b8780cdb2a5c86417e783b972a040063cc50028c1b67060881b2306df8b066074d419fe074cd007e00c962305ce8196b5ef0eba848059dcc802003070fddb661318ec1072b0007e06bf81abf06bec1d2e074c01b2006b843b2612010ec985805d6764614bd074e1a85edc1a27a85c63b041b7e5323ad668b8ec95a04006cf41af97f807921c06bd81c74071f81d2b067d01d23074941c6d06691cfc025c84c15b06280ec975804186867c00ec965041d3fb248641fec6329054f418bb66f626067ac1d3000a4324057c58d4006db01b6d07206bc9fc41b36074915075af29d50a4106bb81d60067b01b70 (cond (Nat.blt j 29) 0x10ec7548054f9a8baff71e81001878061e81bbf06dec3ec1db7073bdeb8d62e06583298c8641076912d41979077d419737e06c7fc1a25076a8d00c974204293fb2596410f67ff0749c3cd9d9c803c019b76e6721075d19abfb194641062f819a0101cb20ec6394bf4be0de887e9fe94943d03b29d2010018740f50c467c065d86001bef06dd0187306ee03d01fc3bc3cbfb25824151be5be01d7d6a9075e59d01a2c67877e532960b059e6a3254e81ec9f65b040061b83bc1d79067e81d7f068e040ec9748041e45fec6319041a3e6b9075a4006ec03b0186b06db01ce07b2068fff7258e41fec963905fac307880ea01a802a5d0c152a7ec0aa0e506d982fc0061941b6d0e862a84a632a041b7afeca639041cb3072bceb01ca10a75f21ff527fec32190612e58a81b96ec3b0400c1d740748d7bc1d418a9001e23075f419325f400380183f06e901d723019af0bb06b081cb406a7a65f8002fc183c06e8c1d712c19ae0ba0b9072a01a3a075bc2076c81c7a0b40a6071f82942c81b2a4f83a806ec1295be01af007906f981932075ed7c800be060ec1b3e06e881d702819ad0b90b80729d1b01b81e81a39075b84072ade0eba85804b06cab2a150a41060c5107007a068cc1d81aed6f506ebc1dd2002ec183806dfc1b6006ce01d6d1c19aa0b60b5072911a41ac1dc1da207281ff81a36 0x1065edd0e586c10f763f06ddb725486414fe081d2f06fb4192506ac598c00709458418be077c41a2a13c13b074a81deffeba9690448612ea4a81dca94290772a486415a806c900070d41bbc0c7dc1e37079bc032610810bb130075881bb806eb83f00062e418b7074b9fb41de4077a81e7c077d99ad3d419b906c06166d065fc19a90605c183d58183b57b3c46b8728200194c8817e400c65350418ff001bfb062db7258ca417fc0779bf7258641083d81bb257512a3ae001bb4074842d01c61676001bf7062c81bb30778d9901def079d5fe5f984081cee0f40f10b30018af64f060d41de206ebc49d9d15c4fe57fc187594c86414ab4e20018af27f7259641797f03b254e016b5dc9f65b04006fc018a90709c18ab06eb01de807481efde63f06d73220182d120065dc03b25d013c1dbb63c065e95b12079b5120182e127076d539819aa7f1230065e1d4e58ac1254a41833fd6320905ab8efdc960905cca582c1201e3d0a74aebb25e8119ec00070801be90628818a412506e941de15cc0799cb974a63b041827073e1edd8dc1969064074d41dae4bf0668c1dff065f41db46357ea065229079cc3a02bcd122060ad9d17c5a89cb03f0e6f272d063ad07afb75d63b043add52010c2883dc1dfb3e9d718ec17f07ab00480196f061076c1989ce13a03f41cbb4e700eca7405febf72a5a41)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x7f54c8641663c97d53b040071941ce6c95d62b041e2463c63606cd41b2b072f58dddb40071e85f818fe0718c5fc381e943b215201078a01e2e075c81aa92a3060c418640bd0651991c3b25ce01067e84a02990b05e018b8068f01ce2077e5bbc29c1cb006590484c973a05dd01da36fdc85d62b041e21001bfa063dc5e81a39077d81a636e752d6bc060c81bad074d5bed6d96f01875171177273061f40070f45e418f8071d01801d6d060b02e0183f079d01e29065177066061e82b03f41d1ffddcd9d5ff5506b999380063dc1c71071cc1bf8070f1f07af01c790098730041e270e1232075ac182a0b6060f42e09f01e7277d77c48776d071f1dc41af07fd2365b807aa9d07690019485c1062c4186b16b00a8547041d7c06f881ca8072e81bf200dca810660f58ac1075e1b983b661201001bf1070d418f0063b85c41eb5075941837076c1af9acc6354903ee10e01062cc187106e8c187d16b0796f100ca62304182743a5ab973a62b041d29fd652190418705af16a061a00063ac1bf106fb01c30063a41c6716c6a62a507580183267b7ff068d41a63065f42a459dfc85983999a01d3567706dff2a548641fec52190612e54a81b96ec5b06e7b1968106ad99a00063941be6070a81c6107accd17707af41d3a7f90a5060b19d41df606eecb7606b30eb843804210c42016a6068b41975 0x1b65dc3b07f70c824103714c8641c95321904197c561001caa0738419651272890e8743805cf803a1d101062a81da307ad5be41d2b07b956066079d01e766f500543210725d4ca410e87538041b3a066db259486410e84308041bf200193d0728818a4074944f4192d064bc5c85ec0070f4193c07285bdc20628c1d7c062a81eae06581bc80070f01ca01bc064e5e06ff41ea7079b147296fe0818ff063dc18b90c6dc1d21069dcaac1ce9061d06cd8841d77076941c27001c602f4079ad7f090f80fa0649001ba071f81e6a6eb077e5c06fec1e64079a018fd063d46d41cff06a8d9e01aaf56d075e43fad0e01c94d62b06d3b24a810ec9438050e58428106df01d64c92d61b040070cc1c381b3071dc19300798cb6e46e27206f512c077c9bb4bb03d17d03fae0201461069ec1aa90ef06db402e60c811ac00c52170418f91aa12a063c41d796bb0b975480450739a0e594a8108191abc1981a00072a01e3506f832a5d4a416a85f1060c80071bc6ad6077e91dbfb144241063001c2e070a41c6d6e32e2078e435ea00b9842051981a710e5067dc1cad063c41e6413c6bb0e127a0069c1c6b078dc18ea1a2081d66061d19941db4001c6a1a6201be70e7063841ceb079c418a306984ee03b255201063a06801a64078841e350709d5ac4a610e5cac1079804061881cb7070fc192b06cd41ded) (cond (Nat.blt j 33) 0x42d45d01ca0072f819a600ba9630418f24fd1e6107bfae7f5ac1dc975290418ee07ae03900072bc1d2a4419a2170071f018ef07afc6072e93e8416e50576073e0730f01af0eb9548043ae5d201062cdca41c6072e075e819f05e90019f1073cdcb41eb4002403060940072a8c06e07cf41e371aa0eb001ca92c1b41eb91c1de807bf02072f03a8197c1a91e707cf0bec0227073b019a5181de707bec5d41eef077b41ca507b90a06c07ae01e35077d66130cac16e51e81bbfdc32190419a1065b6a5b70ec1078b8bde12e98e8112b0019a022307afc50670a5071901ead07acc1ca5073d01c661a7081df06681e4071b81dec070f07e84f819282f82f36e32f5063887ec0066848881ca21630a4073cd0d01c630729069818b5101981eb007ac81c6f072b41cef072d438c18e232300a954004bcc6843ae95201062f83c1ccc1a69279007fc197e071fc40630a1071801eaf00ca962042ea58a0173f1f917d1f3063a81c7a071806f80073801c7c073dc1cb1065ec1801c7100eba80041f6a13c6f607aac18e1fc96219041df7076e41eed07badcbc197d0639c18e317a07cb5c99d55c803a1d5201984c53b072610ca414706fc0738019ec07acf258c8641079fb25950641076320805584a652a04b078f01cb2fea6539041caf0e865480403ae9981e8fdb6a07a3ee9a810eb652806ebf72681 (cond (Nat.blt j 34) 0x17f8003a7261086410039c1e6f003981e74003941e77003901e78001df30e37ea0038b2950864100381dd400bf060f40069d0bd488c02f4fec6109040069c41973002cbf5944241002c371944241002bff58c4241002b7718c4241001d690608c0075b508400759c8ac00759899800a80feb7480400a70eba6480400a70eb9648040074fc18e4001d3e0eba838040074f018f9001d3b060a00074e83aea0a01001d38063d002b60ec8428040074d41821001d340ba8218040074c928c0074c5ff00074c1be40076a9eac0074b82ea08201001d3000dba91040079852c802a81f600aa003fb1941001a2300dca610400688c8bc0068881936001d225bd001a2000c9653040073fd4f4006100b97460407c02dd5141001cfa00ba832040067dc03258cc1001e6c00c8637040074a401d90c01001cf700b9826040067bc7bc0074d001d8c8010019ea00ca613040067a8032584c1001f755e60090096515040074a802588541005006510304010018c40c100906fbc0201bf6007076c40181d36066eb29908641004074d019bac964219040081fa1001cfc074cc1ee807c072b5d39da43d01b21185d41e25087e47b019af0669c19a1301d018be001cfb237066d01ee707b072b0d0f306c808c88c41e2015da01f7b0b900dca95041ca1dc97329042ea5ce01001cf707b8c1dc1ca8243bc1afc295 0x17fd5e94bd072d5cf8286a84ca73a041d6272d001b3707e841fe1078a4510dd437f9077fc1f7d0720750644a306efc1a0800b981be40751c19c00b806706ad5fc80077d01d01981941be214007df41ded078941fb107ef41fe907fd41fad07e901f6f00c9851042d028a20a2802c1fd028a8127078b0032a15c10eb8428042c4287436e068c41a2d07dc81b260b40a707500fdc65041fa617192c1983c62b066319528198c653a06a5f196c106fda6318ca810a0f81d3337e069801a2d060803068c05068c81fb5060ad5068bff718424101f1290699c02e9d5810028e298c754a042af71fd96c1005a11d801674fa00599adc01656f100591ec801637eb00589ff40161060c8013f064dc0376ec7f65b04013a062dc013b06590013b073c4013a073d0013843d004e10aa58681004d819a1004d41cf1004d1fa00133542861b040131064f001306e6004bc1cef004b81cfe00d90d840363075f003620768c0078e81e3e001abd360337001abe33f33d001abd22a00cf7fb1d4641003f01e6e003ecce899000fafdc65190400f8079b0006ad43dc19b3003d81e6c003d41825003d2ea594641003cc1e6e003c8cc099000f12a3001aad0f0066b000ef079b0032c2b8003cdbc400f2079b400f12a4001dec328323001deb2bb001dea06a9419ec001de9079b000eddc942190400eb079c400ea))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x107ee81fb677f060c419280f507fb01fac077e8c06381a801bf00698c2b03e420b8201ac1ae2263003a01b730bd744b01b3d12907ef41ffd06cbc1b31069d0988db2a5f716c1069ca975390428a60aa075ef7194c6410a0d93b88981a74a97c53b041df70b973280400ed0e9077cc0210808113c16b1620e20ba0b0072f01c38a8c632a041881c6f0a280183823a7e5069bc1aff00ed633041bc006da52d429c1faf063f468c1def060981fa1141bf70a54c4881b330ed07f9c1b2906aeee3b252810ac0e806eb2e3b1d28108751080429c1bfc07e068d59069e41fa21320e05a30018273c3f81b2f13d06d941fe307fbc182306c941afd0bb0b3173185e02912c43bc1ae30a307bac1deb07eac1fa77f10608aa5f18ec106a0e207f981fbc07df018a107e803841dec131127061d212548281066e81e25a95c62b0419e0b8ea95a0418e90615f000a7fe06c802901ba40b616e06ac83801af807d0ae0f906ca83901fbe07fa81ff60a0881c44a5fb1fb41de60a0cc3a81f6c982c61b041f7b1c032a5cc1078995a97c61b041e41f75567062e819f2a84c61b0419667316a1060fc1829060076ba0ca5c6c10608028720689c1a2033f0fd0b85418041a6d0037f706be41fe306a7e5076fc38c5a8199f98594282806bc41f650a0b04801f44d82981fb707fbc1ffb07dfc1d1847a07dec1aaf (cond (Nat.blt j 37) 0x41aeb062e41ae9174001cc4fc206cf4398c0ff38384186b065441fef079c41fe1587841c370e516206dcc4b428270a0fc1a2e07d073e4186e0a3801fe56b5069b81a7516b3ad06af0fd402c3f81c85841b7212c064070d8d975c64b042fc18693c1fed079bc1fff07efc2829506fc38c28251a724f9802e5d50100ba946041fc2e550a01062b8186b15d0f18ac1065d01dad061c019760a2e81cf3078941a68953c62b05ab84b0590e9a953186c106ad01a0006189c201fe6079a01ff80c3b8500ba976041e4187617f070b42ec1a44e01b6912307ff41ab65a607206fec18ad07eec18eb062b03e580030b606181a181fe4079981ff6070b1ea43fc3cc1a04dc1b6812213407fa01b3e06ce81b3c063a9aa81a7f07837706fe828b3069b41da806ad41875064b84c46b41e28472a5cc641018070a8407f89e9c3f4183e0f10a3801fbe246c81984d41b6613207f982826141b3c06ce01b3a6a8069f49acdd72a5d4641281c8b0a2c04a82d01da53028614f9231069fcd327510a04d002d02dc1c210a6014070b829350bc070c03fc2801bbc064896f43981c64070982d189c9c428e0177060e81884b8282e07980032a55c1501b81faf0fc26606cac1ae50e40f707bb9ec74a055f41a7a061a418a407b078e03aa50a0107e842a0197f010070881836784b41b3e0f816c12a06dd13802c81efa 0x1077c41afe072de55318ec10eb542807aff25681ebfdc5a041b6b06c910e00489067e433fc17f23312b2340a965280404036bc0a5f419f712806bec19a21680021e9005381a740043402a5d1010022c186600d13c0ec0a0ac1f641b513212a122166060c81c2c06ae4197c07980306aa5c9950d842c11a806af028f2065a43141abd06b841abf00b284e828291b313c0ea0f743106cd83e01f62070d0388192416f3fc3f607ac802890e90f643013906cd428280f712707d841ca3061d426ad42a001eb0069ac5b8fd001c81370e70f43280a0985841e3b06a903b4cd87c44941f3f174060b0214c420142d12c075f8cf03d01c7eca753190771d4c64132e06ae4cd01afe167004079ec00c68800868c006eb81e059c1b78132081efe1300e007a401fff0ed07ff44983f83d84e81b2c12f075f81d7a078d018fa061b01aaf070a84a81ab1063e01a7c069f428e70a2c4398193e064b01ab5071e8cac1bf206ac81ab606ad0007716606ddc4c458c1ff7061bc1a5507fcc1e7507f9520a09439500fb181b6106bec3e84b45061e83063e43fae0a01070a01d6a06b8c1aed0628c1bb806bb00061b419c1c390e70a3cd307fc41e730a08c1fe3075161101b3f06be4e0f90681aa16406dd44bd0144ac3061e0187e079b43e038c28290a1b6e3aa5281062e018b017006af4fd81ae106ee81dae)) (cond (Nat.blt j 39) 0x41c64071803060ac1ee007ae0287a0a0f01b6a0a0e07806e06dc197d06cd2a3194e810a6bc1ab406cc82934078a41b3606c8da06bcc4dc1b3c0fb5c28ab06c9c4ac1b250f80019429760e9361001901c01bc1801eef072fcd143a0eb41cab0a6b428e113c00eb844046d11bc4ccce84dd1c9cea58681075fc1cf30a4b03ad0ca0107890006906b701801b090a5a428351710a0c41eeb135311c90f4446c0618818640fc0a4b83a81e23073941b3006bf41ce91c3067b9106cd029b6686849941cb1284f43b18ca0101a0697819c713347043b06180a0eca8380418610a4ac1e2006cb41ce607ba0282e0a598283216e4690f90e7073881b33061944b81dfa06ba923304535003b2550106df43b150a011a506cd4055a0632428ab264072cc1aaa081b30061884ac1ae73c1c6d429004070d01e4684006451806107b8c28a907badc42f0a2b46d46c42f029c623d10183c0a4981dfb141af5089881c3307dfc1cb11a006aa01e0006042a23ddc97519041b2a46417c06cac1d81aa601516216123f42800181d3d00c183c06ca84941ae10719c1ee742b1b106cb022391a406c8028c1df706c901cbd2508cb23a06cb918804ce70f07b990a869c4cc03190d411a206bf86bc2841ebd5828a70b61ab0a28c02a59581241f20975c63b041b2612106af43a150a0106c9c03a1d5012a7060f428fc (cond (Nat.blt j 40) 0x165be5fe01aa906d987dc7c419fe001d073bd227171071c45b06d81cbb072e41cbd233060b41822187b04bd6bc413c72385a961a041ab81f5162062f10a144281001f41c01ec1b41c44072e8182a0c4b018e15ac072d81aaa0a58cb072e018e806f885b4ebc28b61bf06dd01ebc081f2406d8828ac1f3067d41a211316f5001c01e81bc1e41ec58cec41ebb283072dc18e706f84ee488c5fceb828b51681b20a1844a8006a07806f07a08ee059c8f5e22e07290187113c22406da01aa306a9428a016207c891b0006907a06a06b077206f01b7107c99d163428142078c41ae306cf81aa50728c197306efc5d01b6306b901abe0e007abdff06cc186e1381f0001a01e01e41d8218187506d8c4f81afa1c6ec1b7007c945890a11fc5f9c0a4f4293b06bac187c1e822a441b39732061fc1bbe42a16306bc8006707707806807514187406d884f41af9186e81b6f07c9058509d1f85e05f5b06da4ff05885ec1af1081e2f0a4f0293a06ba81870075d479d073106ce10a4187e001981dc1d01a051b906db81f2316042507eb84d47b41b6817106d80186b09a06b801b3b7f906b841ca00bd065c000730760c187206d804ec1af713f106e01b6d2297aebb2568106d881b60069fc1b3e06d985bc0074086d81b6b641b3c06216406d9400620720730630705828b807bc8407bc05dc59428a4 0x400830a68800c46c19fc00418f06384010e063880141c3d0052280061b80051bf0050ac2b60040b700eba95040087fc038a1500b12cf06ffc323c1b107c846d018b9067c4297643a062b1db4884032a0c8147e07ce800b20a5381ba91f40eba748051e01c301ad0080b0302b429061a8070b4aa41ba11f01ac1f21f406298407b9dfbc1b2c075bc5d41b7a0cab91dcaa81b787befd65319045d40282b860a20ab06dfc7c818a4070ac7b8207b941b2a17306de0699fb41d6d071f41f6f0ec1740050ad242a830a1070a81b7e1fa1ef1a906d06294296f067a89a41af1dc97319041ff14732aa00407f3e800406fdc00c29b000222f0031a200223b002941d41e4288c072f8f888b05c46a05d81d6c071d829231a4181e3c07690296700ba436043241f2b06da6a0f24ac10a2c828a81f31fe068841aab06a955a41a2477a071f81aa8002881c81fc1d890c1e390a5801db90a5902966401cbd063b41be71723b40a2ecefc5b81cbb1e406de469c4f44f81a7672c062941db3077a4283b16a13a0a5cc3b294e01))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_case2Proof
