import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  h 11 12 13 = true →
  ¬ (h 0 1 2 = true ∧ h 2 3 4 = true) →
  h 0 1 2 = true →
  h 1 4 6 = true →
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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  h 11 12 13 = true →
  ¬ (h 0 1 2 = true ∧ h 2 3 4 = true) →
  h 0 1 2 = true →
  ¬ (h 1 4 6 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 1 4 6 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,true)],[(326,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013d064210804013b0b321080401390a32108040137093210804013508321080401330732108040131063210804012f05321080402c03fb714100900fedc104012b00fedb504012a00fdcb404012800fdcb204012612500edcb404012300edba504012200dcba604012000dcba40400fd00edb970400fc00dcb960400f900edb870400f700edb850400f600dcb860400f300edb750400f200dcb760400f000dcb7204007a00d987304007800b987304007600b987104007400a987504007200a987304007000a98710400e200dcb660404402e6194100f00b98610403402a6194100b00a98610402c02e5d9410019c02e1d8c10019402a1d9410018c02a1d8c100185c00987650407da0098763040600261d5c10160098755040500261d4c1017008765504054021d94c10028403b6d0c100c00987470403c021d91c100d00876450402c021d90c10040098737040000001f040261cd410040087637040000000f04021d8d41001a80310c941001a00290c941001980290c841001900250c8c1001880210c941001800190c94101e00643230403001d9040100a0065413040200190c5c10060064217040100190854100000033c100642100403c010c854100d0043213040300208408100a0072102040200108408100600421000401000c840810000002fc100000af040000009f04000023c1 0x489a61d88241009d3f90c8241009cbf10c8241009c3b10c8241009bb710c8241009b2e50c8241009aa550c82410059fb728424100597b72442410099fb6e4424100587b7144241004ffb7104241007ba61d04241009803f72ea01008f83f72e601008f0372ea601008e83f72e201008e0372ea201008d8372e6201008d03f72de01008c8372e9e01008c0372e1e01008b83f72da01008b0372e9a01008a8372dda01008a03f72d60100898372e560100890372e160100888372dd60100880372e5201007f83f72ce01007f0372e8e01007e8372e4e01007e0372e0e01007d8372dce01007d0372d8e01007c8372e0a01007c0372dca01007b8372d8a01007b0372d4a01007a8372cca01006d036d90601006c836990601006c02e990601006b82e590601006b02a590601006a836190601006a032190601006982e190601006902a1906010068839d906010068035d90601005f82dd90601005f029d90601006b8372dc201005e02d904201005d829904201005d021904201005c81d904201006842e884201005fc36484201005f42a484201005ec2e084201005e426084201005dc2dc84201005d429c84201005cc25c84201005c421c84201005bc2d884201005b429884201005ac1d884201005a4294842010059c2548420100594214842010058c1d4842010058419484201004fc1d084201) (cond (Nat.blt j 3) 0x4033d338c98764904033b336b987649040339334a9876490402a1fedc5490403a3fedb54904027dedca54904027bedc954904037dedb9549040277edc8549040379edb8549040324a987549040271edc65490402e5a9865490403232fe98765490403212fca9876390402ff2fa987653904036bedba9290402fb2f6a9876290402f4a9875290402f72f298765290402f52f098764290402eea9873290402f12ec98763290402ea98753290403382e89874329040336ea54329040334e954329040332c9543290403309854329040331edba9190402e12bca987619040229edc95190402bd2b89876519040225edc9419040327edb9419040221edc54190402b098754190402ae98753190401fbedca2190401f9edc92190401f7edc62190402f9edb6219040269a9862190402a72a298762190402a0987521904027e987421904027c987321904023f98632190402e8fe432190402e6fc432190402e4ec432190402e2cb432190402e0fa432190402beea432190402bcca432190402baf9432190402b8e9432190402b6d9432190402b4c9432190402b2b9432190402b0a9432190402ae98432190402ac97432190402aaf5432190402a8e5432190402a6c5432190402a495432190402a265432190402a3edba90904017dedc950904027fedb950904022aa98750904022d228987650904022b (cond (Nat.blt j 4) 0x50ca4c6c101299ca590681012914a5906810118a1e55068101281ca190681011f94dd90681011f10dd90681011e949d90681011e0c9d90681011d9509906c1011d14c9906c1011c92890c9906c1012865e884281010cd0ba1da442c100fc618e442c1011e90ca442c1011e50a21e484281011ddce484281011d58e084281011cd0e08428101180c9904281011b90c9442c1011bffb6ea641011b7b6ea5a41011affb6dda4100d97b729da410119fb6e9da4100ee7fb65da4100edffb25da4100ed5187b6e5da4100ecfb2e5da4100fbcce7b721da4100fb50efb6e1da4100fafb2e1da4100fa72ea1da4100f9cf8bb661da4100f94f83b261da4100f8cefb6e61da4100f84ef32e61da4100efceebea61da4100ef4ee3aa61da4100eecedb6a61da4100ee4ed32a61da4100edcecaea61da410108ffb6e564101087b6ea564100befb729964100ff7b6e9964100bdfb721964100fe7b6e1964100fdfb6dd964100da72e5d964100d9eea5d964100e8fb21d964100e872e1d964100dfeea1d964100df4de3e61d964100decddba61d964100de4dd3661d964100ddcdcb261d964100dd4dc2e61d964100f87fb6e924100effb6ea524100ae7fb71924100adfb729924100ee7b6e9924100edfb6e5924100d9fb21d924100d972e1d924100d8eea1d924100d84cf3e61d924100cfcceba61d9241 0x405f1dbae94b0404ebdc8e94b0405eddb8e94b0404e7dc7e94b0405e9db7e94b0405e7db6e94b040577876e94b0405e3db5e94b0404bddcae54b0404bbdc9e54b0405bddb9e54b0404b7dc8e54b0405b9db8e54b0405b7db6e54b040562987dc4b040565876d94b04053e987ca4b040561876c94b04053f876b94b04053d876a94b040536987a64b040539534876984b040537532876954b040530875954b040533876b93b040531876a93b04052a987a63b040528987a43b04052b526876953b040529524876943b040522875943b040520879643a0404fe879543a0404e1869543a0404ff768743a0404fd768543a0404f6987b62b040564543a92b0404f2987a42b040560943a42b04053e43a952a04053c43a652a0404ef4ea876952b0404e8873952b0404ab863952b040534843952b0404e2873942b0404a5863942b04052e439752a0404bc879652a0404ba879642a0404b8879632a0404b6879532a0404b9768642a040522437642a040520543642b0404fe432b91b0404ec73b641a0404ea82b641a0404e872b641a0404e632b641a0404f4432a91b0404e298a641a0404e092a641a0404be82a641a0404bc72a641a0404ba32a641a04043d863951b040476872951b040439862951b0404e2432951b040475470876941b04046e872941b040431862941b0404ba432941b0404b8))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x765fb1ac1019e6e5fb1ac101ad761fb1ac1017f7727a9ac101bff6e7a9ac1017e7723a9ac101bef6e3a9ac101be76dfa9ac1019af65fa9ac101a9f61fa9ac101a9721fa9ac101a8d9fa61fa9ac101bbf6e3a5ac1019fe1fb29a8101baf6faa1a81019ed9da61f71ac1019e59d261f6dac1019dd9ca61f69ac101b92a372da8101b8a9f72da8101b819c61f72da81019be1f729a81019b61f6e9a81019ae1f725a81019a61f6e5a81018a6e5f29ac101996e1f29ac10198d8fa61f29ac1019858f261ee9ac1018fd8ea61e9dac101aafb6fe56c1018ee1dbe56c1018e61dbb16c10168772ba56c101a8f6eba56c1015f7723a56c1019ff6e3a56c1015e771fa56c1019ef6dfa56c1019e76dba56c1019df6dba16c1019d76fa59681018961db716c10188e1db6d6c1018861db656c1019ba9b72d681019b1db72d681017da61f296c1016ee5db256c1017de1db256c1017d61dae56c1017ba61ed96c1017b261ea56c1017be1daa56c1017a261e996c1017ad79a1da616c1018dfb6ff12c1018d7b6fe92c1018cfb6fe52c10178e1dbe52c1018bfb6fd52c1018b76ebb12c1018af6e7b12c1018a76dfb12c10148f717b12c1018976d7b12c1013ff72ba92c1018876eba92c1013ef727a92c1017f76e7a92c1013df723a92c1017e76dfa92c1013cf71ba92c1017d76dba92c1013bf72ba52c1 0x10fd8628051918e83d83c83c03f61ce010fdb738058c1cee18a8126dd86ea4b05ac949807377d6b41a51ecf94de4ff4fdd99c6a589c28c02ea1d814e80ba8748042ea1ce010fda87804026191c14a60ba7438055eda7659043f69ce01111fd26abda8e94b054b02ea10e010143f20787381870ba86280569c44eb4ed0076326042dd8ca0166b20bc52ac040fb81d1cd3b6a196410ba8638056896e1a89a819e09f29cf24ac100c9525043f729e01b76c95b041b02dd8c201b3ca82a04ce3b6a08641011b88d99e93c800ba7638043f69da0146b233da7e94b059d93b8056b37956967f1870fdba880472002ea604124a3e116d2cc5f746322166742716134e3d0457f524d4125015999f1a883fb6a2010fdba48043f6e9a010fdba98043f6e9e0100da9810400001bc1000004f04ee05932e9d96410fdc988057b10e07d98f0ff04dae9b256c10fdc87804029951010a654180429950a015ed985410907a5508641bac854a043c80771edbfcab04076fedbfc9b04076dedbfa9b04076bdbaec9b040769dbeca9a040767edbf98b040661dcae98b040763dbae98b040761dbec98a04073fedbf87b04073ddbae97b04073bdbae87b040739dbeca7a040737dbec97a040735dbec87a040733dbea87a0407326be98dcb7a0406bc98dba7a04072dedbfa6b0406bd87fea6a040729db7ec6b04067b) (cond (Nat.blt j 8) 0x5cb818621ee43266267467eb3ca72a0474bf2479d4cc2e1d4e01537642a0402d4c881766ea6321906d7298e81014adc9c183b7ad3a597a642a05bf8072d5297254eb6e100db765055e05a05e01f53f818340ea6386744b84b600ba626046f5bb42e1d4a015704f82340b7541807a9948641b7d865a042e194a01b3c652a053d4037219c1b8fdc6a043f718e010ef06dec63219061cf28ac1730002f58ad8c58dd99dcede0e87df85efd3fd1ed1d518eebf726817200fe06522657000ca8720432a1ce014680fea878043a1a9d66af0fdb76804ae9db094fc72c72a722720520b3c752a0445270eb25ce150a8125388ab3c852a040d76e95b046f43f5d8e0100fdc740406a62b262a72e5685b00b6543806db2a1681ea852190441b31bbb6c852a043f6d8a0101a80ab003a551410a400b7634041e02dcc82013bb326541a07a550424102df2a1a8107a86a954a052a801000000fc1000007f051841842b005ec6fc4bc47e3fe3fc0a76b80fdca980403f6a50100fda8405fa43f660a010fd983804a46516d0fdb8780542880cdd14f82e1cca012a3012d1ac1ba1b992f260e98ac10fb873807b6988641b8fda6a0404af6ab7bf98a642a0403a991414ff46f671000005f052882e194e0100b8624059da60a906c1eda410904036991410fda438043f69960152dea6532905af006f54a367f4f5 (cond (Nat.blt j 9) 0x13b639fa76e94b049af6ffa9e81dcfea7a043f6d8e010dc7638049cddb2a168176ca54a042d403aa15415b00038838d495acd3cc036e5d014f073636256a00ba95304aa46cd68de9d69c02dd8c816f21365a07a22ac061885a521315f83b23ac46e7a8fe94219052fea8219044d43fb2ce01cb6e95b072dba52c10b6541805cd05afe550424176a854a07aa3e56c101ed1ec9af9aa1a899f803fb2d814ab0feb98805ef12904d44c82c803f6e84100fdca404b182c44ec2c81834060c95c93b93a003aea4414b50747731731710b800fea95049e17881d01d52f04f5bf02ac1ddf8868bfaa1964107e1207a177737b575077fe95219041e407a96754a3551c59e59fdfad68d58d4aca061cdc84187121dfc2e5d0601076430805400a97450545fc4f41fe1fc1350b2334fea4309042e4abc6d450e601e919c11f9046c67467a06a7e656453e5264a27606fc0fea948041873061a44007632205de0f5f8413c07e87e04c42b8cc17a82d8ab06cadf250e810e201581cf0187006199f89fb9e819b11e8c4686706762c3f6dca010fdb708042fc02e5c88100b97020534224ea5a61f41f2b73ca2b043fb262010a676e328330a9632190578725ba92c1b7c963a04053673206198183c4f86ee7b87766624700fdb988050f599469447613f3242e5cca0132097a643a041fd3847a404f46ea1a2532 0x4f0aa00dca7604f06b0a1639fe85209071dba52c11352f3441f80062f0025d954100e9755055c1ed9890182857e224341a42936ffa5e81004fd68038c03b254c113f5a172f56f07e56d7b33bf5e707f32762106094280cac7a002ea1d011b9a76c95b069dba56c10feca78041cb2a3a56c10730ba854804b96615086410b654280407605647aa063817e1ff19a95c87e10741eb6ffb1e81b3c742a071dba56c136d06d004c4bc8bf95b86ec18e500a8732045d018002a18c8100a7430047c4acc36e98e010dba438046e478029950e015fe004a84ac1acbcddfd7b5fc4ead7adfb559c6d17e46f44843ec8601f8195042013f43f24ffa50424116c00b762405cc87a9ed32eba62c1391ac1af6ffb2281b3c872a055d405e67ea5640a75e47e6560dbfe98a05172db721681203acfc96bbb2508641377a85c94b043fb21e01ec85219042ea14a01a3b852a046f83003edb2e35bb7bd53713e286f4aec3f6e8e01ec95219068ee54a8101495dacddd4cc18770f06755f9ec95419042dd50e012b527ffe95419043a773fa62816290dc87380400f00f15336e1521413fdd94dc55e512b91e35b7154b4187317a7f77f5186c46cc416c3c37e10e6629a86e95b0458407f50ee0ef5316bf4ff393f5d8cdbd5dcf2b752b1afbaca87a045a42cc032ea441dcafe9b046f96b9ec8d5ac7ae1753bc)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x72ea54a415e64ac077062ca1ea58e81632951b0401be06585a9545c02a194415fe16167e062806f899ce9802ea1c810727b31e46b15e5dbafe9b076ffb2a8155ff436e14a011c388d4a463a952a0402a190810609036dcca0173b2e196410680635bcb7ca63a040674061d81936b86c95b048a036e18e017d1fb2e3a56c1124006bd7c04cd7c9e819c01872064c86c08e56f097fc5b43781f30c032e54c10c00b647a4781ff061f86ac69c2e401ac6736c36dd8e01064b19b0186e6be0db75280402dd944176ba85a046a4036ea10167c852a91b052064a56cdfcc192f6710db7438056a8db87a55c079c8857a1dd82e88bc7ec1a9ed81b0c63228187673b952a05ceea0a8116d0f70054217042e15eca82190419791508aa3255281060842ea10201008410104023017806191ff9980017c36517d5bf76d0b1063fc8985d9ad47bbb2a19641179382a42c4074b852a05cee14a81060f418691726b1854a91b047a42e150a01174229016d83e582fc1eb63b852a043fb2de017a60b9018e45c96cc3d85cd6d5d8c29c03b2a4415a2063c98c818346a433e063d07ec2c568018e27e60b300db874058ccfc401d90dc1060d97e02c0ce0988280372a1e01079060fc1839060dc19510a02f90b75208068edd4a81777710f4a0dba87804f34186e0ba75280403fb29010bb00fea850769fa56c1 0x4187f1fc590e41a4000ecb95058fc19b700a963305ba9ca01924068e019601fa064e89f437258e010dc9838041f4c839642a05d83b962a055061d936344321f500ef4183762d00b985205981b9019a4066c09dd7807aaa60c86410d87328043e1cca01008732404ea018f45616e58e8100853260418fe5b85c464ce8eb07c3b2595241242e594a01407dc06bb062c418bd17fa98ca41632a41b072dfa9ac12c187029590026aecb654905ad818b8065d819a2975a63b0494402994d41cbea63a042e594e01061c0cad9468153f965a41b072dba92c1fea410904028fe56b4b00e91ff97d1ab16a06ddba818e6067e819f062823fecb9649072e7a9ac1578859642a046ec18e95a35790b9752805d6590e811b73faa681fea6549042e994e013f05a408753280402350dc9528043725ca01ec95409065f298e81ec975490421d50201eca654904f9c06b8062d019e853022b062980065cc196b063c45987e925d8f58ed8c4ef58bceed8cdfac5f95ecb95290436a1ce010e90a87318042a1cca01627ecb765907b2e55241ecb9659052f36bfb22810608d1cc18ab23b00b9732053e1cee58a810619c19e1335739542a072db952c1ec9621907f9508641a7dc96a07727f96c1001e07a47a9ee1b148b436e1ce013b15ffecba959043fb2e20100193e1e5009765304795ecf2ea596411b2ea54641) (cond (Nat.blt j 13) 0x106ae1ba1ba9bb81a3a069f9007e3a83ac063f8288192029eb9df92e819b02a80f4b7c865a0518d1842983b260e0100c9832044945ecfea9a04398fd8fc0a9edf259681a9652190406e32fa2340fec83804384388fe8fc07dc06ab2418f56e53a32f806abc9d146b14390fdb838055730dbfec9a040372a5010e60dc973804076077e065e81aae066d89c019b06e2062b0bcc1aaa6be06880a2d2b0bb0f0db983805a94036ea5810b9753805cae5d6992c10019ad7a173b779065d41aa9066c49ac021d4c01066a019aa067f1af018a66aa2ed06a91ac90c818e80fecb9804032e98c1cba6549072e98864100ba93205284b864e990a810d875380421d50601720fcba64907fb2992410dba83804acba7329072e9d524100a7530064e9d4a810dba53805890196a0659a61698ac1ba5c62b0436614e017b33e500df836e9ce010ed98380403660c810d9830807b7f2e6810fed838060e9882813a3d8eca7a07fb188241a73c62b0400659c196967d0619dce419353f5ecba7690461c18aeecb62190446713f15370629fb2e99241064b24ee9ca815af019e018620658bb2e8ca4100ba6300418a806591bd018f6069cdcc8192e069899b99c01866ecbfa9b04196b1e0201b8683b642a0402e60c81063983a42b07fa9082410019607346ee72c064a01a3c065907f818e42a1061f802e1cc0163b (cond (Nat.blt j 14) 0x7fb108641ca6532906997b12c10d865380763fa9a8100182b0689c1b3f7ed067bddb48b96ec4b07b2908641a42c41b043fb2a601fec4109040b96ca4b04920ff0a0e72cc01d94d4234b5767064c403b2e9410608819fe06cc81b287e4067981b6306a90bc0032990c13755734754a129afdce590a81973a42b065ce98ac1068c029bf29082410aa064c52af2e5886413f40fed988042fb65ba92c183d962a04006ba9ce803b290c13f74a9069edcec19257297f7067cc1b27061a4021908010ba84280402a611c106be8da41b20069d81a280f7062a8187e067a836e50e01365d690ec1281926161f6d968156500b9641065ed90e8167f10007f12ecb9754905abc36e5ca010db6538059ed4fc02e590c1013c662d94e811286aa025fa90e81069a1f9819e206bd81aec2b433a43a06be9ca818f47a80e975280436e5d6016a097ba43a0419e552bcba4219051c261690ac10730db9858043b66160100d985205be02803fb6160101ef019b806bc0cc5ec836194a013c37194a01c65ea4b0434634652f7290864101de4197b06be1bcccb03b61ce01336d8eca6a0763fb1a81eca42090428c5d8ecb6a04032606af5e8cab5ecc19b506795ee419e3773065a5e9c1a3f00cb76504ab65ca4b04a965ea4b04ab60ed94a81427063fc4a518c03c193206781ed1db9eb019a806af019e427e3217a2 0x1061e01a7406ea08125532066b0183a068f01bb955616c60ca4206e06eb1ee81c11e14a8f736064885e599807bb066941877069cc1ba71c4914c41839068ec1bb851516b5cca0506eadee5acc1a6d727101bc03299041311d803b191410aa4b9001874069c01ba46b0069a9c91ee019a2060d81a3806ed51485a1406ac8412152e066a0029908817b159752b52760c886c05b86d85bc1aa5731063ecd808001874069d96801b347b6066801872069b81ba200a6420043f94ac1833068d41bb238f16544c881aaf06694f981ba573100a542205eb8db418c600ca54505356fb97ca5b0532fd1ab4fe169965ca4b0531746a7069fc18c1a6372b063d5bf4ce86c25f290e8100186b0699c1b7f060b41a2f7ad063064065066001aa2060b0186a069981b7a33c068b81bab7ae065e01a223bf061801a7e061c9ea01af806a80187406eb41d8c420106ddc01d90c01069e81ae40d87438042c8f9c0361cc810f662600ed984041867573069a43c53fc19790ba138161cba4209044e003ae9081cbfea9a0403fae941edfea9a04bc43fb5ce0154d00ca6450403b290815f500feca504bacc8c5e4533933b0a2839652a0763f2da811600acb8dc96a042b46d419ab4ef012a0d07e0b387b965a0436e5960100b8732076ffaa6813b5001833068bc1b677f5067a4ea018297752c032908c1335fb29a81))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1061f41a7f06ff01a717fd43006bcc1aef06bb44c0eb418e31b7232e5952410b75240a00e40be10316a125075141d82abb7f2a68107b01ff019e6062e01ab406fa01a05955c8199842c15488036e608106ba44b06cc19eb061e41a7b06fe15954ac2cc0062e17901abaca6521904006ba018bc06b981aec5018b406ac01be4064429062a9fd81b62303fd0d094b407f00db96406a594ca410a60e8d8eb96a043f6d97a92c1fca62190763fada81ebfca9a040062b01aa806ef0186e06b90df81abe104f1fc019ba704e55984846a01ae0062d0c202d95902067f86895881a202280fc4b43750018ab06a9c1bbb061b41ae337d06af4313b062b41aaf06afc18b32dfbc19b96c4e159419bf06ce402e1cd0117b0745fe12506cc83bc0061ac1a61062a41aa506ee5724ff53e41a6d06ef40290854100a41030577e37e95315394fb00db877052892985a7b298864100db832054c05d419a25f8b62ca1b060f6d8a8101f9419af062841a7d06ec5112e53b066d41863069941be278f068e5efcfd85d5f06106afccc8b0096541041d8906306453806532f3671bd17b0dc985804753152f06c1f6081ab706acc1ab13711f317c420067c53bd4d4e37000fcd21af53636506206181cf0192676066c96ca43a0661690ec13e80b96328042e14ca015301781f800183b41cdc192117a66701ef019a6 0x528ddd1c9ae57292c106ec4183f065fc4e04e44e819e3061a41bbb000002f04192e63606cc0b0fed8780549d59d8fc3d84e436e54e011a500cb945072e7e92c1a953219053066ac1d94ca0117865db43a07b7f2da810ed6528040064901b26064881afe070c82c01a1bc019ac0e5066a01ba6061981a30060d0197412d12e12f066e02882c86bd6f01a36070891dc18f806ec1017d0b6168d8ec96a045b531a1ee50e81b87ca3b04032e50c1cb9ea4b049ec80018818018fc06be01c2c0aa07c470471063c8fed5a836e0ca010c865280419a0066901b7e060f81a28060b0196c125126127066c01c20068d1194032e19c1b8c943a06e3190e81169ec9fa4b059a036d94a0113cdbfec6a044f0006ecc18f506bdea6148641062d01aaa063c81aee070882801c919958819be0db750805cd4021d0d0159af8197a6a8060d019fe0a017d5aa068901bf66e60ed065d81b740608819620fb0fc0fd066995a01ab4070901a41a81bf0060c87dc2ec8842e93c1ec81a2aeca321904b0dc965806e325968116763700b8522041cc1a22069aaa614c64185c943a06d7250e810dc85280436d4c6013395bbe96fa4b0403ae00c9643053b0eac9bffb284241ec6fa4b06e1728ec1652ca1b043614ca01d8ec65a040061fddec021cc8811bc06ec00062ec1ab706fac1a5b42f7ff067a41ac5a15d419ef) (cond (Nat.blt j 18) 0x5780365cca0116b1ab1a265ba43a05ff036594e01172004b459d7f9fe85fc0064ac2bc1827149b01b3f06c84196906d941c790f70e94bd5b926a0e45bd5f34b50ad2f706fb418ad069dc187b066ec5d05d45d819ff0629418ab06fdd2f85dd5955a56cc6b45cc036e14811ba85b943a049b01b690608cc84b087883ec1cd7ddaedac5ed509c1ae1009dc4c018282a6001be9062a41a73061dc196506d841c75066dc5c05c45c82ac19fb0649c1afd0f30e54b95b50f51f25ff069e41c6b73373b067bc58835f700db87005ac0194006494196306cfc1c737a70740a9731067b5bec18a7069c43cc7c17f41a77071a5ce45801afb0f10e34b75b306084bc41be7061d419b516e16f170067e551f3084b9abc1907401aab56b42342c6ad07600193c507c801d94c010ed8758040361d48106484193f06cec1c6f7a30700a572d067a5bdc19e506bdc3b42fd2cd6bdff4bb41be30628c1a6d061c419b116a16b16c067d43bc7b17e41c3f0718c1af54b4064d4187d06fb43cc02594d41426245b1f75b943a04a06a943f6dd6015645aa3fcb7c843a044a01982e18ca016a8fea321904de037219601c86ea3b040069a9969a88f00db9840436e1d601b87ca4b07b7f2e2812b00fed75805cd7ec96a040064bc1b2b070fc2f41d5bf419b500fa645041872068f02f86ed7a01a62070d1c9019b812b (cond (Nat.blt j 19) 0x52a81b01bf0061d801eb97ba65a049e09a006fb6616db8c197706db418b3063e41ae33c19c1cb306dac3b6606012731f6060a0a9d31f413913f06f98187606ed81a38085320804bcc186f36d4dbed5661071ec995760aed7fc6b05300fc645041aa5001c6c063d01abe1ba1af281881cae065c81c32070f949496478402e5d0415237236ff6311c1ae366923723bba6ea4b04980186c068c9af03a994e0100eba4604186e071d0bb101bb1e60605fe00d9743046c47b47ac1bad0619cd950edfcb7a04d2c1a2a001c65009764705bb98d018ec06ad8032e91c1641ca5775070ac18b90669c1ba3072dc19f91b21b31b47ad065a53f018e10ee22b1e827a1e706ee41ba9061941a2b0618c21cc820136040032e5d41346ac3b650e0100d97410496b198a653a0418642e275ba43a06dd710ec100eba41041a730719fb5ff12c175db43a043b5d4a010018bf06aa53c089ff2995241628572001c2700a9643053b1af9891888a071d9d997a85fcc205d8501af588d884977b06db41c75765062ec1aa5064e41b3b06fe436e5ce011ab174972a41b072d948641cba410907f29042410d965280436e90a0156817717600193106ccc1cb0065bc1b6b071fc18b3069f41b274e40ff0fd12c1fc62906a8c3bd38d6fc2d4182d2c9c09c97f43a81b6500db9800466ba6200b515ad05c819f85fa566174 0x58c10c0acc06bb0b10b0064841cfd7ed067841c31062f55ac192d125067fc1bfb074bc1d250658c1b2d574064e5ae4a481b632ab2c19af06fb43660ca0195ba42a05cac186967d06ff41b75067c418b9b8c653a04fd818be75a643a04cec00ac073e0193e06ca0b289f81c78064d1ad05064a01b6a181be893ba42a041865070a41b7113d183fc00aa073d8193c06c983fa90a012c81c9edac662e90a81101c7400ba647041be30648c18610fb06db6e3290e81002944de0ee90a8127a2e700193506bfc032e90c10a27f406f981cee067c01bec074801cf698a643a0662e90e810a506c880070c59dc1fdfc41be3073adeec193106bec192d064bc19af5627331f700eca410536781eb00edc4305c061ec8801c6b063e4f0feda980403b690c11c7bd106ec4183f53d63d63b0fed82804aac8b00366088183da42a061765ca8106fdc1be70628c1e478c88c1c9cb662994a816722700019e306efc1cf3073a41c670649c1af1063d419fd073b41d999d98dddc9af69ba92c1734328741a04ca82ea0ca010dca82806a3190e81001c3d063ac192106bac79c6f019bd06ee41ced0738c197f06dd418bb0c1c18f57d49941969061eedf190e8136a014c01ce77216670616e926c063f4372a4a0106c072e019ba06ed81cea063f81ae8065f06062fb67a90a8106e84182f0c365d4e011f2))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1068b41c21070be62dd4a8160d181aec265ba6c43b041a43aa6298ca81458cb106c126d067cc2f9d7718e810eb001ca907b25a9c9ac306b94399d7710e810bb0e9002cddd42c839c3a00073903d01866070e019a606dc01a24070983c03b89dc1d60060c019200bd069881c3e075c81d6806fe16dc1d6e06dd94b8d38b986b0a8c2fae7190e81062d6629cca812a0341c62063f0e14bb019f076e0bf2f106488bd89d0e80036e9d010d9752804fe02fc1b3406cc803b191c10ad67f26376f0ac0e10e201bc019ea0b8067f818fa6ea07289de019e4dbafe4b041abd26106ae6e5f10ec1da7e43b043b50dd244dbda642eb67b29e813f22eb468003a41d350609419f9071a418f5339060ec1c2d06fec1979072e56b1906dad48c36e606010db9828045fc9d818a92751e02c03a99041070d818f098a752a04800b76400453681099c2f8032904c1366eca4109059b88a888c8ac00e1074b5b8c9b480e3003802fc1c74074b01cb023d0ae149acfa1b89dbb6dff92c1066ec1aaf06aad0acd158f4e2e043d0002e991410bd0bc071c419ed063a4182f070841d2923c062ec981afc9a419b90bf10d87b69d4e41190a0371d4a0100196a57d00ca653042b4dbc8b48859a7fb195241001a25070841d35074ac19e706ef5d6d90e813be664db7fe6b046bc03f9914106a901aa0a75c43b071d790ec1 0x40077a41de2065d0f48196e401cac5f306c8819f21621f42bb076b8187e3b15fc066f836e10a01342c83845065ac1cb12ef0c1d390679c02e611c10b50b7540066ecbb8eb1ab41bf30fdb85805d881a3a33f32d32c22e06788024196f28b5ee074bd9dc1bb9066f41de4076f4d0729c1afd2b62b72b806d84196913d076a418793ac074b4ae818af1ef57d0658c1de2008752004025d48813e40d98528040254c801074e419af22c0db9328042b4ad0214c42010ff0aecb43109041b8b0630019610659c01d90d010076537057904cc1d7f061bd7b419af66d06ebc1db8064ec01d50d81076e41db20076424041c7b064dc1c391326ff066e5ce41aed06f8c03190801181d7a0c19a0068ba56990a810a3071f51dc1939001d20066b856b633240c741c7c071a819381c029d48811c9001a3c064c819be066d01bbe00ba952041ba77333240f3072ac1afd064dc4ac187d071bc1a79071d41da9075fc1cfd066ac1c3d07c0ab224364066068a4cacc8c36ea0a0132b241c660b20ed9828060a94c6813380af6bc33b22206be09c41dae9710ec1a72c41b0490dba52804700a752006569cca81064b41c710019b406df81a70071b1ca8bf419aa068c8192e446064b01c7232a2b22b33322b46b63351fcfec6219041af1a75c62b06e9f10ec10dba758040073b43f41d6927a725066bc1b79) (cond (Nat.blt j 23) 0x106cf99cdbf41bf206fa02c59d01df6077d01b6e06cd01b2c0b006d56966406dd8021d5041008753504192206ce81b760065310041d330065320041a1ba559c1ba6070981a81bb8066e81bbe06ef019f80653108041ba1062bd9941c330639c18e90639418e17fb0719436d8ca01b85c94b041901c2b00ba913041970065e9e72a06291dae10e8134036dd8014e00fed76805ce5cef5d7a52c1c85e94b055e08072a75e94b069d7252c1ea8f94b05cc32a3a52c12e40dca868056b4187457a75ca43a043d40061e1d6e10e814b5061ec029d49014f400a732005c9c36e8ca016ba203698c601a6b743a041c346bebac843a06eb1d0e81536781872fe931090548c3af1d7a4ec1029b5d4a81a6dc85a041ce9dc8f94b058add0681b6c843a041c6800f00db876069b6e16813d14a31694818614e20d6daecb7a05313f7fe16d16c015581bff5c05c1aa8629076a81af206b88194c8201062e41bbf062841bff06ddc187f6296b2062a41ba7065430806ea50c2410628402e5514106b981ce806ce01b6e06267f4fb06a881bf6068d81db006bc018c18a406de81aa000dba95041d2f75db94a046b158e9b6e56814b800dc9840458c36e10e014770dc8438072e3e52c100cb845072e3a52c1b75c94b041b3c4a912fec8f94b043fb69a01daec87a04369d4a01a75b43b05d6a10e8106faaea3252c1 (cond (Nat.blt j 24) 0x41a5df97a81ac19a100b953505bcdbd002ea4cc1065e41c3b070f4282ddb252c10a8072064a83d03d81881c54e5ba7db85a055f81d4c8201069e050a806a99694a07393b7f2ea81a76b95b043b69da01035fb25681d7ec85a07fb244241852c91b0407730f300ba760049018070dd96e407995b95db819b9078fc1c2f060070cc1a2d070d41c801d9500106f9819666de656ed8adaf5ae81cba009410304186f077076541f03801df5072854e41e03a019f1072fc776ba43a0418818f60615770a75328069d6e52c1072d002e9d8810eb76a843a040078f54481cb30716bd00763240429d8ca01641d7300a7645069dae52c176db85a04029d5041072ac18efba5c94b05db6e9681070ddddd4b5bfd6da106a42c156662b841a0418e5073aedb290e8100032e10c10b40b653d0002610c810708002a611417366ac078b41baf6a606ff61d6e52c1072881e2e06fe8192e00c9545053e48b81e3e06f857c81bf56a1060dde008754305e0087545056801c6d875c94b061d6a52c1065ec1e2100e984505300d76550435d4ca010d7632806614c864176b853a041c7d0a60db75380418bc7707726aa17a52c10dc853806db214e810ca853805daa14e810ba85380418b0072c9ce83729da0173b069a7c843a041d2e00a7322069add4a816c1c70bac853a0400a1077f81af206bb01aea063d018f2 0x41d7c06790fd01ca27b90789019ec0e207bb81d625ba072d9d881cea00b764305dac39996b15bb16f0768c1d7d0b85438045a802e18c812f1072841d8c82010ae0e606bc02c01922074981d3ccb5e94b043f19858ad506815be5ef001db95ba7b3064e4182b060cd9bc1e3d6b001d901cdee41de4076e81c3c0ba419540a055e001504041068ec9510907f2544241cb9510906ea5442417f80608819200db9548069ee55281064917c44f01d327f200cba740459f2e1086410feda780436a10a01daec98a04007ab82a41ca80aa73573607bd01ca6074f0188191efc1ab60096432049a81cab071f403e61141071f82bc02e61141072841f2816e07ba01bf9067ac19b7066e419b3071a41c67074a41cb17290a972363f0a754380435d50e01067ac18bd062ec39436dd0a0157a6c1d2c0e76f70db76080436dd8a01cb7e95b072dfe52c12ae06ac01cb8070f036d88201077840298c9013c38882b2065881ce8a6b843a042f81d23068dee9f256c1b7ca43a05db419395b96280cb76a852a058a8e7e8018803fb2da01102f9bdc056a4c91c30fecba8040cba910904757ab7ca85a0425b41c4ac18807e05647680bc0048d201ee81ab2316c4369d0e0112e9f252c11260dba76805c001cf22802e9d8412c007ad01c66073f32e4c8641065e41ceb0718c1a75130065d41c73066bc2a41a01c67))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x44b81d2100954300402550c81a95b93b042f5e984981978065c838c193c076981da41635fe060f02c41abe119941d32064c945430b85418050064d4e00589f0f7067980061bd00f960f0f868183e001f2407e841af406bb01cfa073f01db20ff7c1b2c0780602e1074881cfe1207ab073d01841835068069076f01f2e073d849c1a2c068981a24074a9e884881da24345fa07388324876ec94a04067f07cb01ce27a35f9064c0184183b06cf029cc8201a7b863a041d7c060d03061aaa1ae16c167a67801e997f98ed8bc1c7a001efd07de81aed06b941cf3073d41dab0f8601b2507164ae81cfb073dc3e5e901ced68182e0610625d8c81db5067f50b41cbb7f2078f41a250fb07c9c1d7b5f3073bdb0678ddec1d23067fde94481e0eb1230e76328044dc1b2c0ec76db94a041d610bb075dc4e01ab13068c3b036e18a01b84c91b044d58a1506810a8543806ea3256c16330748019200ba543805506a42c1a54c91b04ca10428176dca5a04cec19ab2620019f80ee66d06091db819b0063f8f24183a76dba4a0438c36e98a01ba4c91b043818a95068106096153246c132a410a05dbb2168113617713901dc17a1ee98959c57e41cf2622667066882f42fc2f81da8001ee707d901ab706abc1cbd072fc1d750e200c9845041aee68032591412a20738c1cbf0e176c072d40325d1417f5209 0x41fad069f54e01c7106db5fec1bbd0db853804182353a00ca655056ac196362b001d28069f8187806fc2ea7256c100cba95041f70072b81ca2070b81c2a070a019ba066d99805fdf9c19b0077918f01e3aa9b863a058f029402a50c01062a818b02c1d6a6e1061e002e98d8115bd59801860077ed1cc1d21062e95321905bdc3f254e016e700fec9705bbd7fc18aa001ebf732001f3e07a981b660b2139074e01d36074c01d2e06cb81b2606ae81d342fb13a077b05841f6007b7e5061bdf981f681220b10a206fd1b079981e3c078e01b601244cc073f9efc015040c10a70a80669c3e1db6e5681066b01dba076e0b0e506bc98caa46c10d8c41e2f081d617b968031ad818a47bf060cc000c9513042802843fb25201061e41875fec510905ac429b69bb16c1ba6c94b041dfc001f3307ec01fa9407e41e7306c8c1e3b0f9078b41e3106bec1d29074ac1de112e06e06cec29c1bcbc01d31074b44bdee81d23070061901dc1e01dad241be97bb6ef074944d81d07075cc1b6f07d07e065f41fc3b819a3076c41d79076bc036e9c0116f06ba0207a07b061d0187e061c19bc6e828879828429028c0b8c954a06eb2552816ab074e41879060858dc4919a4495bb019e9077bffa544241125065885a401280749c4a5ed0029d94c106bf03c802dd94c107cd5ecc1f710748c1db90bf060f01cfd) (cond (Nat.blt j 28) 0x1001ee306496ea324ac10ec22700a8320043c030ed077f40260422832910b043981dfb0bf01dcc1ddbc1c92a3250e81eca841904ce438c007becfb0186c07e941f7b07de41cb9070e41c353a943b070a41ebb301ff506bec1ae507bb49b97e01863397e5c73f066841c233d0c1d49056f0690675a306b066c419ad078ac1e27066ac66755e100b6320041e76cbea43a043632064cc19a56377f25fb00965220406316285fe37f079b5edc007fc078d2dd8c019626a015a74eb659690ec13ec953a42b06db254e81747981e697b306cf4dec1a63624001e7606df81938523001881831060c0186207dec1f7107dbc1caf070bcdfd0c41ff97b506ffc1eb107a941bab00ca956041fea06bc03255060106ae41ee12625ec060dc3a1cca013dcc8197406fd802a615c14223c032615c1560615d1c066881dfc065f019643034ad626081e7006de019324fd012b189419376753c57b106cd41e61006de1fb256810ec953805890ef801b400ecb91049b96e94b0403b250c106988deed97252c1965a42b04fa80071fc1b7b36f07eec1aab060a5084321cca0106fa03720ca015332cf065c41deb7a23001ab06f83fb25924100fec95051f4032e5cc100cb96105bc97d036e58e013700649402594dc1662b7c953a041e2d77772b941a04cf819fe5e70068819bf3305f106dcc006fc803b2a5011a0361 (cond (Nat.blt j 29) 0x107cd29ee0ca81079e6eb258e81081ca87772690e906ef00064b0187c7ae06c8c1f230bf163062881cbf6f632a951a041964267002f01b2f0c1e75079bc1e6b0799c19290a08c1d350738c1ce1072f41a6d072e41e716f30698c6d01e7707bdc029d8d011e66ee06c801db8061e5bbc1dfe06591ea9bd418f507ac14a01db60f80f7070c8187a002e81b2d06f7fa1e41381e5063b47f4d07cdc194187e064a1daa61681061f82820072e81a3e0eb762064a018f3068e1db72568176fc95a042b81f4192807bd01e6e4c1a640a0b002e9c081068f402a1c081079c01c246e807688ff4206f801d76546004064eea1ae56c112300a862204072b063881cbc1c007fdc1b231f3068bcc068dc1e6b6e33f8061d429c1a3d483c9dbb256817230638818e9079986e838419200e2072c06e41f2c0f7632804032a50c100a9432061aa50e812418ba7256e8062f01df206eb81bb61840f10ac09da02e01dee1407a476fe95a05c8018686ee01db87bdbfdd95e8800f1061983c019ee0018b5061adc801ded1b806be46c01f23062dc1bb106ea41d3f1e906894032e5441068b01e60062e0183006691eec7f5d8adb250e810bc07a843a86dc2943b82c82d01de7067ac3b4007290192a0bc73c0095433042c4042bbac943a04186500cba93041ca007b91cec1ae40778850818ae0bf1c3eddc419ea 0x41df7066bc1eeda8b943a0478078836a10e010da8328072ea1064117c002834063cc1d3607b901db42a1493065f4a9418edc953219041981cff381ee7341e291c36e1ca010c1b7275e072929ee54e81169001e26071c01ba2074c81ee007dc01f6612c6c88c6c81ba4731070b01e6c07df8700a7324069ee58e81001c6d06dfd2aa1ee54e81601b6c06e801f6c079a32e504241b96c54b058ca506c187b963a0400a09c18e6074a41eb76f16ff071841aa906d9d3002826063949cc4141cf20dbc019296fe07180032ea141074dc00a09018e32710a8753804021d944100b8655041ced065a818ba077e418e10748c1eb17f5074841df74403b2a541065e818630eca87805dd0032ea1c1cba8659041cf3cb85419041f2a0da863804036e1c81b86c54b0468c1e35fec5419041b6c13afc954190725504241cb9541906a36e5681065a81c6646617c12cd86ec5b069f618e810028290a1841ff1062c1bb418b16ee07bdc193a062a9ef01b3106d941f3107c9c1e2b0ed064eca17100ba87005bc4707a9ae3258e81471001fee064dc18a70779818ad073a01cee062b81ff007fd81efa6fd00b86340402ea58c107bc0196a065c0399ed9edc1b2c07cb01c260e80a9732805ad5bd45ac283906cfdbb20ca546c10789002a58c81c96e54b041af463e060b81e2c06bb81ebe841950b05cae10681)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x106a74d801ec1cab1e409e06806007be41ef707bd4361906d22f22d681b336dc0028a40658c1964077b0d81fe41da607cd1dc0806a0a82498ca06214b07be01ef600dc5450403b15141a86dc5b042bcf4f32730028a0064fc1da207cc1db08fc1de810824e2724f256c4fcb95ec4b0495f6001b41c38065942941f340a1f8193d06fb019ac075b0a8c1ff62bc2a41f7076801f2e075f8193e0679c28ea06ef818c183558ce7f2e5524107795da41ccce41ca37f21bc388f1b32a1ad0ec10d86328046b96c43b0436e58a01a8db96a04626a4ea153d17be58b106c1001eea07ba2a1b712c1d86ec4b043b6a1e014e5265001bb22d5347f01ee607b8a9db712c1147e4606bfc720006ec0a982870064bc1d70075cb2e9d92412c5d8848a07b841ebf00ec94506e57f12c11f71f5edfb98a041afa0ed8628061b6d0e81009fc193007bfc2869064a01bb7065dc1d3726e07f84a9c9bc7885988f01efd170201c6f1a8142a18ca0186b943a06e1b10ec106c801eb80028650649019250759c1ef5060e41dab00dca9505ed81a1ea5ee5da819befec95490400a18819ab7f9064841d6407bc81d62064898ec9410907f2504241066e819b67b51e80641ea76da85a0436a18a01a85b94b045f8000c954304283b063e81d3d07bac1d3b063ec18260650660670095413041dfa066d04dc8b69db716c17ae 0x42c49e08a76db5b043b69ca0127400a8722054d828428a1b6d4e8106de32d4c864107b941ca5b95c43b040078a41ba726f07b969f6e5a8106d0028e5066901de707dd41c3306481ebd5894e41ee5076edfa43841b67074941c372ea0a0f4c8cbac8f8cc838c3901a2e06a06b401c3987b543a042a72e550241078ac187a081801b3706bc41ba306a07b8400a3e828e2066841de407dc81db26737be068ac1c7c0a96328040258c8810a0c82a1c82010da87280402a595413b4729631a04036a6101316540a06a57712c1729310a041f3ab93c41b0400a2d81975076d818f9076e01f663230b40b507bc81ef007bb81d2a0ad06efb2e7d52c106b8dd7818ca9d49c38d4c46e0b00dd01cf40708818ef77e07098ae4282c2ba0a2d01973065d01db607d9018a83210b20b30a5a41f6a0a30bb0db871804197a23a37607acd607fccf0738c1c271af07bbc1eed07bac2ab2e3952c1cb8f54b04acb86219042e00218c80107ef41fb7073854c41ffd5340a100ca947041bb206081fcc50608c2c81f6226da7b962a069ee50e81101bb455a27e4fe0ba5281af962c51b04006891ec3b27d52c10028a80659c1daa07ce01da8065a29f6e1a811e60729489c8a48a01a2122b067f5ff08bea2e5528123022f00807f941d01c3f0ac07cec1bf32aa07ff4b8caac7f828a5065901da707cd41da52bb06b) (cond (Nat.blt j 33) 0x1067d0087a943a045067c819f1560071f029ac001c7f37e0a79829330a4c44bc19f00a98438044bc19f0078c81e30078b03f4196b3352a9336068f8db8599fe828a8077f8297e060e9e07f981f55e01ab4077f0283c5735c1ca407da81f68076901c3c070e0ac2a6e10e8100ba9430610a546c10749c1d2b22217e66117717800a6320041aae3b1063809dc60a4fec9509061b250e81143b218a011bb23d52c1001c33078a55bc807db60c6542c10c1c3040b00ecb850418e02e4069ac1a6f0002e10d015653ab07fe41fb772b831a069ee10a810a1bc02f3a6b954a041fb30699436e9ca01073d32eb952c1062e02869061ab21b952c1b7c862a0400a3e819b9077e81a7e077f158819ba07ea818ee077d81a63330079802fc1e620b8c95ec4b042d8ee018b02ec07bdc186b0b9a86c43b041cfe0689037218a01069e41a3ddbfc98a0418b1c95fe4b0721b90ec107bb8007184192e7bd0a3cc19b2077d41fa3570077a41b751020719defc2c5fb4057107cb01f2acb9e54b041a5fac00a3c019af077c81fa0070f8192b7ba56d56407bc01b72077981d3007188bd4286832e2f6269077c0c0a3f02a50081f2c07ca81f280759039c1bf8709c8b073b82cc9e89e14ec1ba60a60a70028ef066b81df107dfd5b158c1eef06dc41de500cb957041dee068dc1c642c2cc1c81e36062943901cf4 (cond (Nat.blt j 34) 0x1068e029b90029ae076e002190c8107eac026191410028f52701b50800640800c1dad07ac41cb307a9c1801a320a08436ea620106fe88002068c0907abc28b10029a4068c01e6806fe01e6207ff86061a41e3406ae81cc02a5c88111fb01a372227ee06de41e6506eb428e1061a5ca550681075905dee9b152c1001a2c079901ffa06fd32ea55241681cbfba9c54b041fa60143b6068a01ab1068e95dd8a41ff30a78c1ce95eb077dc1cb30a2ec4e1f98a6f306ddd3b13b94fd2bc1f69101b7377106fcc8d418254e80769c1b6506bfc1eb9cba721906eb194e813eb3ec0002ea0c8100a9837058901a353b1dba4109064ca906c143947d06de01e2a079b81bec22e0609dff938402ea0881075fc1b3d0a0d41eb14e20019ff56e0a6e81caa5377bd620077e01dfe068c4eb41da0077d01de406af01ab81019a923a4ee22c081b6c0c1a306e606c999c15dc056d072fc28b1077e41a3007a95fe18f1fe47b80067f41a2f07df97f81df20b983280662950e81077e81ab8228060801b6407a801b70077d01ab423656a072f028ae0a6d8293a0a598ea41b6810197f67d7f67ed06c895915cdfec7a25f294e815b2532a41b0403a67bb5700799c1d657f8c97e43b059a41fa6dcafe4b04007780293000ba873055f4186e081d6f067f440c1e3b06ff419f507ce419f4071fc0079c81c6e067cc1e3a 0x41d41941f403b255414c29330a2c4fc32e5486410769819ac06390293c0aadc2aaa0a39a8ed90a814f90a5ccbdda37b1f2077e68ee18a8107b9888829ea063c819e906383fb2e5641ec9fe5b04bef6bb2e281fe54109043b69ce010748c1bf9130b62c51b041eb6a3db62a043fb68e0101d067061641cc1b7307ad41b6b06bd01924001981901a01941c5878292606ce888428a6063b429300aaac2a7e4ee0a5a02aad06594182a1f406681cea58a8173a862a041d78629541a044f819b52e906dc45992b72e108241001841b01bc18943418d306d0a3f429210a4ac29fd07b8c1c7300a8643042878063a4283f2ea564107ab41b33075cc192206c9c182308731080418e0062fc02a5cc81739541a041ebcfeca9590467ac6fc630723d76ec5b05cc3fb148641ec541090698f14ac1075065d00601c3206fa81fa00740065419b3005581eae0055c01570a9743804024286a00a0a4ec039007aa803c1c6300e07ac00341eb100c07ac802c1eb300a07ad00241f2500807cc001c1ff90060a798192c0050a79418a90040a7b800c1a6b0025fb0092ce069a01af15b70a0cdfe1de81bbf7adcba632905fb00076fc1f7907b9429e70699800846bb0020a8bc00886b800507ca401c292c0060a4bc01429300040a4c400c29320020a8f003e914800753260401d4c901076d0014c84c107adc1f6b))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1005ba0e550a81005b5ce190a81005ac1b73004c6d4b246c1004bae4b146c1004b2e4b106c1004ac19fd002f610a442c1004d81f360049839c01200fa004cc1fa1004c83d0013112f066e0012f07e90012e07e94012d06fa0012c2bb004bbfb5d9641004b01fa2004ac197e004a81fa6004a41fa7004a01fa8003d88cc00f5065e80123163004882860003c8adc0120cba92190400f00e6003bc1aba003bbf2548641003b01a6c003ac3a82a000ea0699400e9cb852190400e9068a000f40a38000e4273003a5ff800e906af800bd6a1003dc3b5d8e01003d41a71003d03add8e01003c819a9003c4369d8e01003bc1bac003ac19ab002fc1a24002f835950a01002f019f6002ec1bbb002e81bb90039c29d8c2010038c1a7d002d819508201002d019fb0039c2a0c4201002a21060002b93fc00ae6a700284036e5c010028c196e002c41a3b002b419b9002a41ba70029c18a6002d4035d8c81002cc1a36002c89d400b100a763204007500754250400770095215040075009521304007300852130400710659c007a006510004006b0a9b0007c06806d0a60a7941cc1f41b0291b543d8026190410a5902abf0aac9488297c0a4e950a3b828b8a3b972a04fd88076b418eb066cc42ff1803b724c13ac387a818f707f8828a21f9178a3b962a040078c02cc2a1c42010aae0007606607f0730a0 (cond (Nat.blt j 37) 0x106df02a1cc2010a0dcea5b1f70660a4ac1ea91fa065881f449c02364e9009809ac1aaf009a88fc1abf008f89a41b35009848f41b75008f49901bab009949888ec1bb6008e41d3d008b41d60008b3b2fe62c1008abb2be62c1008a32ebe62c10089c1ba90089b6bfa62810089bb7f2628100893aff26281008801d36007fc1b6d008801d36007fd4ec01febaec98a040223a86fe5b040224077a002231e8008881c36008841b3700880fd401fc327007f8db801fd077dc01fc077e801fb077f401fa5ae007e4f9401f847d007dd6a001f6360007c81aab007d01cb1007cc1aff007c81df8007c41df9007c15ac01ef077e401ee06ab801ed077f401bb36b006eae57152c1007c9cf6e8a81007ba8f6e4a81007b28f6e0a81007b1cf6e0a81007a9cf6a0a81007a58f6a0a81007928f61ca81007885c401e1a3d762a0401bfa3db52a0401bda3d852a0401a01bba3d752a0401bab83c92b0401bba53c92b0401b8176005e06d60ee5ca81006d1cee98a81006c81c2f006bc1af9006c01a77005c86b41aa2006b9cee90a81006b1cee10a81006a41976006a5ced90a81006968ed50a81006920ea58a810068dcea54a8100685cea14a81006818ea14a81005f45b5ce994a81005ac1ea0005e60e990a81005e1ce950a81005dd8e950a81005d01e7d005d01e7e003b01e7f005c41ea0005bc1967 0x10ac1b7686d02c69b7256816211f31e21e10f00ad9c1c331ad23a45ff850121ef0b40ab802b82af40fb1fe0aaf82cc7e07886e1f0a6b02bb00fd281a93bffb2486411a30f0079cc6d82b82af96be069ed713a06fa41c2b206afe55086413b2e3e56c100cb855041e6ccb54219041b340a1ac28735fdb82c91b042e08cdfdc1e3e1ac76db54a0401bd1b80fd139079e81f246766b606107be88c43e038c5844e97e800aabc5c82ab5247982a87b802a1cd811be1ae347b82a82ab60aba83c42a150a6882ba60aa99a5bf06f882bf41ad16eecb8319046a42aef069c44c01bbf1060fda638076bfb1e81064075177002aa2586a56ec41e10a60aac910a5f82ba217e075b9dae1528106cac012b1b00f5131079c95d19b81bfc0ec0601796a8002ae3085d8edc3a96e05b0034297a0adfb255086411b20a69c6a4ef42aa51680aaac5f4198712512812e175172074a8032508410a007ffec4209042aab06d94182e1a31e300da874041903b698e016a76b1173075a488818650b6d85ec4b040060182a7f16206ae41ba11c1ae906116107b07ca47f45bc293916716307de45e06b8283d17507fcc500a76240429d842010acf47a01ff3081ac19b60ab060e87f800a4b82a6e1fd1280a0001a0df4292d0a9bc7f04a41fc00a9e84f42aa00acb02b220751b116a0a4d04fc1e83e85cd6ac1ab4)) (cond (Nat.blt j 39) 0x10fc0da85280438c9887e062c03c1a87ac48c1bec0bb0e50b0ec1be9408a879c2c6d0aebc2b6706706f915f802e1c0816c19be0b80a3805d46805dc69c9b07db2ea08641117f47143983947c03fae9e0112e0bf1f5bae1681002c418650f41fa017e430e1d6ec95a044a83007067070bd9e83b81aa42391380fed638075bb296810042210b91ad1e10aa077d09f01d6f5661fc17d1a30a50f2070b1b814c41c6e083c43dc2b3c1aa13e007e08dc1dfd077dc2b3d6ad0ad073f00082cf8002d240afbc2ba90a7ac06c0255094123b1be23f06ea88dc6ec3cc2cf51e90710600ef0bc2c3b07d08cc2c39077b41df7077e41eb10ace42f95841c330a107f97b23e56c10dc854806db215281076dc2b6200b6424041eaf0aedc2a33122272102c01bebda8e95b041c6c00dca86041f800dba548041bf300ba6510459400670e11bf0b3ac8d41ba0424406c43a42b2d0abe4d00ba732044b05841da812a2c2b7c0adb81d9082017396390b90bb0b20054203042bb20aad8021884c100a6213045c15ba2c91b04406eb01bea0e757a13a065d402e148c10750db85480400a11751b70bf065ca14aa42c10e9125079e4014032e9d411e10abb5b1b322906dd06942f41c3a57406e986981e73542a91b05dae95281002af80ab8848418c29b00aed160b51f30b80b70ab906f07f051eeb7ec95a076bb25e81 (cond (Nat.blt j 40) 0x4a0a8101c3316e12c122621310aa14681067ef2e14424106b001c81ccb1650adc4c07fec2bfb0b95408058e492ac009510304372552010acd17842bec225269b7c954a042ba71ad0084213042cc6bedb2552810ad9c2be512e07b0b95428041ec2be61210ed0f4579d7ecb6a048b428000c1ff20afa0213b0ad989e078878428362ae0e900207fc49d88bcab478400a322413c082b664ac06ed000a222313b2c2076c81c241bd1f00ed2295a95740e8007f82843ec1dec2146061bc22c22800eb9520403fae5410b1983fae1e010b1dc22285701300e52380021bb0f707d110508c0e00184307c1f30f606223f1f90b3f01ba1070e89ac3e01c3c0a7c41df5ba6c85b0519829f2071dc3907dc1c6301f0601f707a0a85428046f57a41b7e0a7b09a03d499c29ee4640e2071d41c611f501d787d41e07e44c49b1a06fe87bc3086f001f40771f813006fe47b821b51b207788a38322a0be221231129001d87dc4bc1b7b0be0f20709400751f612e06fdc8307c872200c3841bf24a922f1271fd0eb077e003b61d0112222901800942130440721f312b0b18c1bf10e106fd0525823223522400ed953043ec18f0087ed0077a86a81c310150095427047e81bf2ea15241508b88c48d87ac7bc49c3a83b01beb2281206b11f600c9423042982a420a70ea7612a972e13d1fa0089d8844883a46 0x400c21b30037c1e2900326900217101c0ba5da40417927c082bb1078981b332691af22b220277266337069bd4b07b8edc1cb600d6516df30b0ba06028f585e003fb154106f26c2724fd06fa43d09a88d0c88cc01bf55fd0a0bd8906fccb803900c42a700d97320429e1068f400b5497342bac078841b2e2641aa2261fb27226333233f06b941a35065a41a3c00c5866c415a44b26e4f906f943ea1ce011320ef26517607bf85bdce5502812fc0aaecc999e86a028290aded290ca029bd1b932a0040b122c0050b01f10041e40032e0003108e00102be300534612c00517d0042620042b4005241cbf005201be700623b0070b19401c8cc01c8cc0242bfc0080aff40201fc7f401c1f828a50060afc00142bf10040afc800c2c210020b4b804828210afdc2bf50afcc9ecbdc8b9166516a0add57a100cbc4af48f8032548c123b070d42930266239078d81b04d99a019fe130178001d81dd007ffc2bff3c663e38ac470afd45a02b731690add42bf322c2702f50afc49217a42baf0acec6cc6e0029084c1))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v326 : CC8.value h 326 = h 1 4 6 := CC8.value_turn h 1 4 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v326]
      cases h 1 4 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,true)],[(326,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f41d084201004ec15084201004e42cc84201004dc28c84201004d424c84201004cc20c84201004c41cc84201004bc18c84201004b414c8420100900fedc50401c03fb7041004a403fb6d41004a003f72d010049849403b72d010048c03b6e941004880372e981004800372e901003f403b6e541003f00372e581003e80372e481003dc03b6e141003d80372e181003d00372e081003c80372dd81001dc03661cc1001d402e61d41001cc02e61cc1001c402e61c41001bc02a61d41001b402a61cc1003900372d98101300a98650404402a618c101100c97610403c02e5d94100d00b9761040580361d8c101400b87630404802e1d84101000a8761040397009876504031500987630404c0261d5c101100987550403c0261d4c10040087655040000000f04021d94c10080098747040180261d1410040098737040000001f040261cd41001d00290c941001c80250c8c1001c001d0c8c1001b801d0c841001b00190c941001a80190c8c1001a00150c8c101e00a641504070029904c101a00a641104060025904c1016009641104050021904c10120065417040400195048100e0064316040300190c50100a006431104040010c85c100e004321504030010c84c100000033c10064103040200108408100600321020401000c840010000002fc100000af040000009f04000023c1 (cond (Nat.blt j 2) 0x6610c8641009d3d90c8641009cb990c8641009c3190c8641009bad90c8641009b2990c8641009abd50c8641009a3950c86410099b150c864100992550c864100989950c86410098fb6ea4241004f7b7298241008ffb6e98241006f0796a61d8241008efb6e54241004d7b7288241008d2550c8241008c9950c8241004bfb7284241004b7b7244241004afb7184241008b7b6d842410049fb7144241007fbf9904241007f3e9904241007eba9904241007e329904241007daa5904241008803f72ea01007f83f72e601007f0372ea601007e83f72e201007e0372ea201007d8372e6201007d03f72de01007c8372e9e01007c0372e5e01007b8372e1e01007b0372e9a01007a8372e1a01007a03f72d60100798372e560100790372e160100788372dd60100780372d9601006f8372e9201006f0372e5201006e8372e1201006e0372dd201006d8372d9201006d0372d5201006c83f72ce01006c0372e8e01006b8372e4e01006b0372e0e01006a8372dce01006a0372d4e0100698372d0e0100690372e0a0100688372d4a0100680372e0201005ec2a484201005e42e084201005dc26084201005d42dc84201005cc29c84201005c421c84201005bc1d884201005b42d484201005ac25484201005a4214842010059c1d48420100594194842010058c290842010058425084201004fc21084201 0x403aacb643290403a8fa643290403a6ea643290403a4ca643290403a2a9643290403a02f5986432904037ec95432904037ca95432904037af654329040378e654329040376c654329040374a654329040271fedca1904026ffedc91904026dedca91904036fedba919040269fedc61904036bfedb619040265edca619040367edba6190402e42eda98761904023ffedc519040361fedb51904023bedc951904033dedb95190402ba2e39876519040235edca419040337edb9419040335edb74190402bba987419040326fec641904032422bedc641904032232dedb6419040320ecb64190402fefea64190402fceda64190402fafca64190402f8eca64190402f6dca64190402f4cba64190402f2ec964190402f0cb964190402eeec864190402eccb864190402ea267a9864190402e827227b98764190401ededc541904027798754190402ededb9319040273a98731904023ba98631904026626f98763190401e1edca2190402e3edba2190401bdedc92190402bfedb92190402bdedb82190402bbedb7219040261a9872190401b3edc62190402b5edb6219040225a98621904023023998762190401abedc52190402adedb5219040233987521904023198732190401f998632190402a2cb432190402a0ea4321904027eca4321904027cf94321904027ac943219040278a943219040276)) (cond (Nat.blt j 4) 0x52effb6ea641012e7fb6e9a4100ecffb71da41012d7fb6dda4100ebfb729da41012c7b6e9da410108ceafb725da41010852b7b6e5da4100fffb2e5da41010a3fb61da4101098e8fb721da4101091297b6e1da410108bb2e1da4101083faa1da4100ffbb2a1da4100ff32ea1da4100fe908ffa61da4100fe1087b661da4100fd8fffb261da4100fd0ff76e61da4100fc8fef2e61da4100fc0fe7ea61da4100fb8fdfaa61da4100fb0fd76a61da4100fa8fcf2a61da4100fa0fc6ea61da4100d8ffb72564101197fb6e564100cffb72a564101187b6ea5641010fffb6d964100ce7b7299641010efb6e9964100cd7b7259641010dfb6e5964100cc7b7219641010cfb6e19641010c7b6dd964100e8f2e5d964100e86ea5d964100eabfa1d964100ea3b61d964100e9bb21d964100e932e1d964100e8aea1d964100e80ea7e61d964100df8e9fa61d964100df0e97661d964100de8e8f261d964100de0e86e61d964100bcffb72924100fd7b6e1524100deea61d524100dc0de6a61d8e4100db8dde61d94e4100ba7b72a4a4100fafb6ea4a4100b97b7298a4100d98dbf261d8a4100d90db6a61d8a4100daea61d4a4100d80da661d94a4100d9ea61d0a4100d96a61cca4100ce8d8e61d8ca4100edb2e50ca4100ed2a610ca4100ecaa5d0ca4100ec0cee61d0ca4100ebbf190ca4100eb3b190ca41 (cond (Nat.blt j 5) 0x1a43b92b0405ee743b92b0405ec643b92b0405ea743b82b0405e8843b62b0405e6743b52b0405e443ba62a0405e2643a92b0405e0543a92b040569987a62b0405bc943a62b0405ba843a62b0405b8743a62b0405b6643a62b0405b4543a62b0405b2743a52b0405b0643a52b0405ae43a862a0405ac43a762a0405aa43a952a0405a843a752a0405a643a652a04052652f876952b04052d874952b04052b873952b0404f3863952b04057c843952b04057a743952b040578643952b040521879542a040574543862b040572743852b040570438752a04056e543762b04027d537642a04027b56a437642a040560b64ca1b04053e964ca1b040564432c61b04053ab64c51b040538a64c51b040536864a91b04053c432a91b0404af986a61b040538432a61b040536432a51b04052c64a951a0404b44bd876951b0404bb874951b0405264a3864951b0404a1863951b0404b5872951b04047d862951b040526432951b0404fc479864921b040522432761b040520432651b0404fe432631b0404a7987a10b0404fa432a10b0404f998a210a0404f753a210a0404f543a210a0404ea641950b0404f0432910b040479879510a0404ed649210a0404eb739210a0404e9539210a0404e7438210a0404e4432760b0404e3437210a0404e0432610b0404bf436210a0404bc432510b0404bb435210a040 0x40727db9ea6b040621dc8ea6b040723db8ea6b040721db7ea6b040673d97ea6b040671c97ea6b04067ad87ea6b040678c87ea6b04067667f987ea6b04067487eca6a0406f3dbea86a040670679987dc6b04066e677987db6b04066c675987da6b0406eca9dcb6a0406eaa8dcb6a0406e8a7dcb6a0406e666487dcb6a04066287dca6a04063597dba6a04063e87dba6a04063c87dc96a04063a87db96a040638661987cb6b04062bb97ca6b040634b87ca6b04063263b987ca6b040630639987ba6b04062e87ba86a04062c635987a76b0406abdb9ec5b0406a9dbae95b0406a7db8e95b0406a5db7e95b0406a3db6e95b0406a1dbae65b04067fdb8e65b04067ddb7e65b04067bdbea95a040679dbea85a040677dbe985a040675dbea75a040673dbe975a040671dbea65a0405ee876dc5b0405ec876db5b0405ea876d95b04066a98dcb5a04066876dcb5a0405ed987ca5b0405e2876c95b0405e0876ba5b0405be876b95b0405bc876b65b0405ba876a95b0405e1987a65b0405b65bf876985b040635edbf64b040633db8ea4b04052ddcae64b04062fdbae64b040529dc9e64b04062bdb9e64b040629db7e64b040627db5e64b040521dcae54b040623db9e54b0405a9987a64b0405a7987a63b0405a5987a43b0405a3879643a0405a1879543a0405f4743ba2b0405f2543ba2b0405f0))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x178f6801950dc14700fd964807b658864125fadb91af9ae2a614ca41983a62b06cf258a81085310807b69886410e5ea65319043f69960101b000007f0400000fc135b897b0dd8e6ec37037c3c3f661601403f6a5201000005f05c6e35eda983219055c16815d95a86e262950e81985a64b06e3250e81da5e64b042e150e010fb832806e3f6968101ad9780da83f6e62016bf36336f00fda94043f6612014230fd983804db83f72a6014e339ad56fc2e190e0198a643a052d52bc486e3f69a810fdb878043ee1ce010fb843804fd46d45fd9fd4bc04be1dab96f8c37072e3b21760620fda87807b6a196410ba8648050ac9f42dd90e0146eb76c95b0406fe4b85ac6a40fdba98043f6e8e010fdba48043f6e9e01000006f04025d94c146a3aacba7659043f7262010a764080429d90e0136827ebac964a0599cac6e8f24ac14be01df7b6ff2ac101defb6ff26c101de7b6fea6c101ddf6ebb26c101dd76fb2a68101dcfb6fe62c1019b772ba62c101dbf6eba62c101db76fb2a28101daf6fb6628101da76fb2628101d9f6fb29e8101d976faa1e8101d91bae6372de8101ba663729e8101b9e636e9e8101ac765ff9ac101ae9b8e61ff9ac101ce7b6fe9ac101aafa5fe9ac101cd76ebb1ac101ccf6dfb1ac101a9765fb1ac101a8ee5fb1ac101ab361fb1ac101aa9ace61fb1ac101897727a9ac1 (cond (Nat.blt j 8) 0x10fb8758042e1d4a01b8fdc6a0401d94801566ea6521906d7190a81724015fc3983c818390e867f76b0a900a7653051803990c2ebf726814330fdb738054c2df298e8163a951a040072443899cd9e5aedd95ffd3a52c41b9cc500a4000004f04289fa12a91b119801d94dc10086540053e91f90a1c883e83e002ea1d810ba7538042ea152012a122b852a91b042e0029d94410ba8748043faa1e0100ca87204bb10903f721e013d0ac2dd0c2011cdfbaa18864101cd999018c03f7290179c85ca5cb42c9ce59a59d5aac1ddded1dcfb51fc1a12ddbac03faa5010fe96480569ecf218a8160698692cf298a810fec988041a803b259c14a70fdc648055f863ae130b3c872a052acb57bb5ca64a06df299281b7ca65a04b01ca58dc5ec1f5ce41adc46b00fdc84043f7216010fd87380614f18ac11310fd85380528ba994ca4185da64a047c2e329968106914adc04626b000b74240402dd4901466462202e1d520133f2b30b5430804073b6e76ed6fb6253af0677253a96714394b9489841a9abc9972a61b04dcacf25ca8100bf16a96c13907b974ba1fe2fa0b8743804de45a43f6e0e014b4b8ca43a04b8406f45fe3a80606fe3a2181e403f725014333ff1670626a948ebde0feca980418bb29886414af21b8d68caf479e63290e81001b1bcdbbd7e4e8db6f937d66506634e45cd50c4ea5a95c 0x10db873804037261014e500db98406df219281639195972ba1d2810dca43804c8cdb4da5ce6e9b256c1dc952190405b83f07ba57000a74300401d0c0816436e90e0142f4bfbac864a058fa8edd8a8173f0018605b23ea7ba4f46f852c7a616976473665ced94a81ecb921907b2e596412fb2f97350d8743805448db8d9a1ee5928100b87320404e70618c3f52945dcaac4e4372a1e01eca86590405f04e80ad0fa4ea6ee00cba910403b2a44100fea9505694ef5eb54f53fdde5384183d7bf16f56f4f347d00dba95045c032a192010ca854805d80be0a88c00a8653041e17f42ea1ce0107917647e3662ec3380db76480436dd0e01724fe952190402dd94c10a6cb6e95b043fb2de0101eb5b85aec4a82e803f6e841078194c02d41a1e8040eb0ea060c12d13a11c8190591cd89e04997cbfaa19641b73c92b045b018c077577d6b76ff7a94eb0af4f373f1fb0795fd0fdfea6219041ddee06d06a828c28405bb7a76b143b0f34211c2e5d0e0170395f9855ac5640ac0f82ac974a61b042e60ca01328741a0405b65b40f300764320418716af6b56e17a11f30ca6438043d02a86915d13a1a89da0010c40c1ea6421904b00ca652049ac3f7196010b87538055cccced7190e81b7c643a042d4c82010b7310804c9d042815b20b873280407740e81784b60b66b4ea65419041d5042014a6)) (cond (Nat.blt j 10) 0x10a8743804057f7a35b7060c55e72e54864107033833464b873a041edf8773fa62810e00be01164a873a041d57c15e04f56c8182c063c0206c33007f0783ea53e0a40a50018e563746f3c1d436e9ce011ee5720dba878072eba62c10fecb3804032ea141568073107a55d01d54d818345ea572137063a8fc8f98f81ff01f81fc7b94e3b2588641071a3b962a0559078c70018e7537060bc18315a90608c686ea548641cba951904f85fdc029d890143c7f2a3b862a050e46f84cf6ffb228153e005ed584ca5db45181a8753f005ed8a118018300f95e00fb17a56a76e0a2482841f91eca951907b2a54a4142c3be3ba7f0436154f9da8036ea10106653becba959043fb2e201001e018ba0790600ea873805b0790dca73804e5343aaeca7659054bdf06b0650a76108072ba1ce810618d48c1ab2ba19281fe86109043728c6015227a6a3b861a04016b5b000feca4043a03a81c01b54dc3f05a54e5cf41c41c81cc03fb29815f642e7f87fe063915d818ac5707ea6a6062b8bd81b403b2a0c13f2bfb628106c00fea8505494f5230dca64804029950010dca54807b294864100a952605eb1d1ce9bb254864107117dc86e95b0729ba56c10db763804df0a816a3b752a05677500ba1f00eca85053ec032e1c4157e70187e7802a190810dba648054f9ee149149802a1cc810a87308043721ce01 (cond (Nat.blt j 11) 0x44cfb2a10641eca8219042ea10e0152b00196672044eb099c9cc5b17e9ff97917e06f58c818ac26f065c17c01eda0ecec95419051b418b33c18210746c4a41e3b2e546410b964380418674bf642951b0419ac00b973204f238ecb941907b2e196417ff1418b9738642a05ced90a810da873805af8c8004bf732951b061ee50e810a873280406f15e91ae623061f49908e035d90e0137c282f17817909d001d90d01064fc1d81d32ea1964123e12d0a86438041c08e9ba52bc38fb25442413e643c520062b02dcc8201076320805cdadf218e810db863805b881dc05bb00cb951048ba9dae56c11247e706a007bc19325f6061c1cb16e83fb662015bb1a05bd7e15b767b064cc7b45b048c19696330065432052c97e818a2061f01cd543206d7c2bbb6548641009521304de0dd0dc0da05c9f983fb21e01b86c95b0460b96f200ba92304fb4c2232610dba5480430f80e30a92240ab32a00ba751042ad08dffc2fc380062a0db8648076ffa62815c88c894372192010dc8748041929ee192815f5ec862190429d0c2014e5006f1790183e74da96b1ec03901922a86e95b06a1b256c10ec0bfdcafe9b0405a21b8095808c8d9839c0063cd9951f418675a516a5a77ab5bf060e47f03b5d35fc43fb2ea01a3b652a042d474233f7a3b952a042c0032e5541ecb765907b2d486417f17e30b43b10b3 0x15260873208041961973a62b04a9436e60e0100b9832057989dc2e5d5201dbfec9a065d698ac1c97e65b053f03725ce01069dc9f65b06e325528100a9836e1d6011704314716f301dd0a90021951416a31705e35bb1019bf42fa98541905bc07b8aa0d9002e195010098802e1d4814f300b9756042e550e010019b476e1ae2791f7278066f8af5a819981a26063e88ac2ac1a280a02e12b563006f061ab2ea596412bd0a9643804036e9c01067edd843fb69e01cba941904e1a80ff2b163713506b192ed62ae0d8a4036ea1812a56ec4fa018fc8919e418f31334b96350618c9c598418651790a02a71607634b70649c6b7c963a058ca546c10f16f93fd583a45cc9018f08859d818f01304b0066d001d8c801064941e86ec36dcca0143c5767ea07752652452c0b863280402a50c8187a943a057fedf290e810e227e42cdbfecaa045ac073c2a376ba85a041837635060e57fc69c68819ae2ae1be0764308041b019f426416c66c0639819aa4c3bfb2e99641ecba919042c4fc02e990e01854a91b0479418a0393c8183c789cc19ea4e8ecb8419042ea18e012de81eb81ad40db84380402e10c814018a00dca868040372a5410a26e417fa550641fe951090432550e0156100de32fa5528123f7e70002ea1c81060bc182500ecba504018c85010639d1e5ceea0a8173b852a072e3a56c1160076)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5f428fea61090400c1a3c338201ccc069d13912e0e0b72a42e73f433e12cb8dc95a040736068d16a9df0025d508100a97550406af0a206b3402ea5581068d8ccaa59506411b92626ab2fe0ba543807b295064119c852eee1f296c14ae0b7543804029951411f72bbb7c965a05ccdfcc19bd4f5062840005431604184025504c1077cb95419059e46bc3fb2d6016a02f3726065e99f9e9818ae068902881850d8192a5d5064178bcd563d00dba9605ec82e5d4e0148c06977f537610a040372a5010dca94804b0b95308043725d6015244c2e50c201510dd84281cb85319048d03f6e1601ec97419041b8043066e672067da552986c12310dca958051808bd8a036d50e014ffb5ca74a0407e52310af22c77122d01ed17c08ac8b187705f40ae01bc419652bf7b30db98580418836e54e0100a98550661698ec12fd953a62b0654e986c108532080505ec01863b1711fa6632b66e9064f4ba41a717690679c198190fe5ead7eca631904ad91d12b9506c00954340421d50e0100b9856065d6992c10075413072dd5064100b9754057e4bad32b62f1065c436e0ca015a098a743a07b29d0641b8ca75a05d52986c1eca6109056f4254c8201532761b0436dd4e01b8c753a076ffb1e81ec7541904062e2a12b4068f04f0f3e4eca6519050fdacc19272a10fecb980589019b01e40618818326fc6fa (cond (Nat.blt j 14) 0x10c24af0618558cebc3c4ae9adc1f0aec2b4006a883e89a5dc15a0bac196201ff4763d06ccddf419f165b6f736a6f32af6bd43f365060bd584183f060e4193d2be4af0632ea085410804cadeb8dc96a05db5dac1863859642a04ba42e148201527410a040061a5ddc19eb4d50619c1a2d09adc52b53a633f43977d53b067f419372b82e45ed7692bb001a2877e068801a260e56e81fe1ee6f0363776067a9bb81a742614a636457a36b067a03a03a4cfc3adb9037260e016ab00dca9604ce9fc0ce407733733642979dd9419fd068a4389b941b87ac1a736ed3606b90679d2ac1a712a52606b36ab0f548adc3d0de6a5d4ca4110183436053637533a49357c5d55166e06a40fec958065729d281001a737af76f0678c18a12fc6e52a14a12fd2fe09eaca98dc9544042e4360dc8758041c10e50a43fb2160185c964a04076a066f8187c1e2067d0bdc19fc772068806207c9b90cdcda81af2000002f0421d506010b75418053cc02dd95010b432247642a4262312652bd2301e7432001af162900632100400b26b5274786ec1a636bd3306a9763066ddafdf8c9d41edd48e511548c1a8d9ecc060e428428802e1d5017f436832a00b8742043818842e614e01067d850dc9858051c4cb41a214e98ac17ba0dca8580407bc5fc067981a3a76c6b2672dcfea9a06d725d2813200662fd2f92ff4a8 0x101d81d9819b41bb2e986415e7068a72faa52815ee06ad05736720061a16b0faf2fa992813af0a70a900b9746042b03a82b83ac006ac403b2e5417327347e4068e0f901b6c73a061901ae400a6215041b3f00a6515057996995b802e1c9013a93a30a0068ada858d4f9d4069dcf9037260a0153b982a0428029419fd0a2723cbea85a04006af5ce419a77257373aa7bd068c4183d06aecef44b0995cbc19c193d67d7c1933064b56842c8e94021d0c815686fc4ec1ae0f73aa00a9847043e16fd7841a2d4c92f706dccbd83f04843f4efce8199485730dc972804e915b8919bc8bcc2e5d4a01c97e64b05d4a986c112c068c42fa16e5ca8101cbce89f5c1925060d59d4491c9c192b57934bc4bc03df29f992c123c37c6f40f54e40874108041b6b0f963d37d5670dca75804e2e306490ec819320a753e0edb75c64b05ec41a2537f0e23bb0db98280661698ac1982a61b041a28067e1d4a906c1b8c752a0436dd4a01c75e64b043d4006a9d32c18ff3a9064a41f94d43903988c4182966956d3714b96e900874340418fa7a8067f01901983ddbe828dc88dd5c801930142e43e8eac3a8d00a7413041b3f741a60b07b29042410eb064a49d58bc06646bc0a12bd0a20b3a974109043ac3cc82eaa97321906e17192c1b5c973a0429c2a03d4025dfc19f36dd0ee6f12276f936c6f7061bc1a7d3ae)) (cond (Nat.blt j 16) 0x175b943a05d4ee4ac1066901af0001a3d069d4e75b643a048d121a84c006ced0dce905c849e1ee596810018a3625cbea65a041a6600192506ec54068ac1a35069b41b2506bfc1c1dac183306a9dea41b31433061bc18ef067cc18cdc401950cc1dbfea9a043dcda803f6e1014018220fd8758054bd4c54dc18e9ecb62190418ba063da16d90e8187b643a04b0b1854b62b041ab336c83b642a041aba065b06975ca4b05d6590e811a0087532804298c95042811760048c4a19ec4b65f290e8113b0b9732804db000fe16012512a01084db84f0db56b40063c10805f9d8853e25ac0f508680436c06780db400b73ff7613e15ab061b43cc2e81b3b060841a7ba985219043cc18ee42417d36b066f92cb8ea6b041a3942c1eb065cc1aaf01cf81ae865da9ff01a70772061f019a47ee67017e0bb06881088d11780ffcf902f9be83881bbb33305431080553d0edd8681068e80063adceca7f966d7eb0b83ff17b067f4cf403b2e14106b91576606b81d901a6c76e06bd850be32f4e6313910c402dd89010ab065b41831069949a01aad0648d2954ee1ca810a5cbe975a041a3300037261810b50a7a985429052f81a7a33300ea6450599c1aa71819331c006389fc1991f882bcfd85c819f433406af0d73e7661d7f00299094100a64270509d9901b3ccb7ea6b042e14ca01062a261690ec10b10ad (cond (Nat.blt j 17) 0x106ab41aa706a8dd1fe7002e6108100b9852041bbb7730ef062ddc065618d596fd4abecba5490402e9940106ab551e44aa4b70670ef1a50085436042150c2010d85438041aa800d87540444710f547806bf41b33763067cc19f11eb20ef32df992c10eb1b91a51b17a416852b741a0479c706b943ac9001801aa417e0e84b07fc069a96e3b2e9da417f5063fc032e98415a0432065f8706cb80214c98173d067b419eb1e506bdc2e9d0e013b50e51b317f77e162164ea7f64b043954ae98681cbea75a041abd00187806bb1fb91b60ee5ca8183b742a04eb44f05e65d328ac1ec9721904eb5dd00074069ac1a6f06e941b737ef068f5eec1a7f102e5f8c1ab915cf463c1935061001cc1a6a069b81ba406dc9fb81a3c7ba069f830b87e206ae0473c14e47206fe878059c18007a91e5072069a41a6d06e8c1b717ed068edee41a7d00ba842042d9f801ab600b980205ce7b2e88641281a7000ba8520402a615c106a986fc1b380a9061b01ae07e206da91b0021d51011a6067ac18b5062c41afbcb9e65b047850fe0ee54a813a012f0dc97480437255201061dcc9421d0c20176e001b3106da51941e72e7a9ac1069a100c1a280096545044385f8077a0699802e5d48106cb41b3f06d94b060cdd6e59281754ba2b044ec1be1061fc1ae700942110418eca96421904ce05063dd4f4361d4e01 0x106a90196e73206cf81b300db9548041bb3cbae65b04ce5bf02e60ee98a81065fc1af198ba54a0436610e010984308056801826cb7e65b0459d00018764e9063f01b704ea061e01ae625b810b85801c98d01f81bfc061901bfa770239201bf8060d8183e06bb01b3e06cd81afe00ba832042bd9072e01bb106eac1ba91be4f0098310804400a75450616e9d28106a440429061c53904ec1b41be1063dc1b6b4e54ec1a3061943fb24e010db9758041bf1060dc1b2f061c41abf00cba670419ae0eb060b81ae462812c4c1af67680e762c076301caf16f83b741a044081945944f41b6d00d0f98538055cd5ec1c0800365d4a0183b752a064f1d4a81ecb7549055b93e767fb1e81573162fe642190401370c26150e0116d688b40502f436614e0106db95a1d0a986c1ecb7419041bc0060fc1aad5f70fbecba609041be2060a81d8197c5fa064065881c787a2832a61b05509d86c10654c3660ca010f9832804260c82010098324054f95981b281616990e810cb22152986c1242d40134069d45600741972068a1ee97ecb61090616dd0e8182b741a044c05985b64b06152d86c10985328042b400985428044d662e9d6811f400182a069e1788399ce12fa62e90e81067f72eb992c1001827069d578cd06eadfcc18ab06bfc18210608c192b068cc1ba906dddfedf8c6a03a02b01af106b941ab7))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1072801cf86616590e8114000db972058cdab41a3300ca643040073cc36590e017f4073e87009754104506cf767b29a816a8feca41904296e57292c106c2aa01fbc365d0e01073b1d803cb974190460a11c9c45b8b945bc5c00069981cea73e32d00431010421cc42012b0172e5d524116a0db9738045a9ce590a8116a2bf001e8365d4e01cb9731905f88365cca012a24b4001a3a0d8642805f841cbf3818bdecbfa9b041c66071b01b2c068c81c72672641d03fb61e0146400d875204361d420112a0db64380763b2da81067d43fb5d601975a10b05ede5d690ec17ba0d74108041bf506a8ffb284241d7eca4a04046e2e153c0718018b8062d81b265291a00b24802a591c1068859bc1b2b183e036e596010db96480598ea5950a41228072e81afc06f81294cc43f0192a0db9438043f01aa17ad06fb40062c81b20067f19a81b26061c018818ac068981c34536065c819f206bd849436190e01135cbfea9a041926009754306a5d50a41ecb9549041bb92634721419fb63b00db9640448836d90a01d8fcb6a0419e8004994e590a81126010f418a54f816f0a10629c1af5070a54ac881adc400cba63058f81afa06192e72996815472661f4264014a07f5ad10e818a24f516c07e062901af26600aa064a01b7c0709954f60fb353a82e9d5201087542804984186800a97570655298ac1 (cond (Nat.blt j 20) 0x145bfd7b46ac6b8f8c1b630689c1c7f067d431b84ec4b8070a59a4b8fb27e9ac1001b61071ec03fb294106a981d6638c94361d520117f068ddee5acdcf55f81bfb06206fde0f6d4a817b61a3063c1eb52ca1b042a8006ae1a9019606362818fe066e01ab6073901cea075d14917fd7d4ef1aa9aa01d6806ea93ccd881a745266f606fa04f892e20b5071b86a81d908201196e49d0780021d4d811a932d3346e4b75ca4b041bff1ab73b942a04183c942a10b042900071d86e81b2aa9753190475b603fb2986416ed06efc1ce106e8419bd070c402988441feca219041a3b2b917b06efedd328ac1071805f81830071c01b243ba85b943a041a0bc0407cb74ca1b06dcf286c152036800029840c1061f4c9d84281369365001aa5064ad2069c5aacf8c192f06df41a796e706e8c1cb1078503070ec1c390a20bf6e1cb974290419f0753c003c192d06dec1a776e52e22e4064a50069bdaa4f841ba1074bc19b10609419a3070941cb50764f2175ca64219041e1afb2e5886410bb07d181b25071941c3f753962b0461730e87538040150c0816766ae67c643a10b044068dc1b885072bd0629406b80b606f3c68d108753080468c5b91673483fb60e012baa9532190654e842c1062801c36069b92ca1b060f6e4a81001a018ff06db41a696b706dcc18fb0feda98041a6067a3b20cacc1974 0x1018ec1aa93261331390019b6070901b2076e070a8d1222819b4074e01a2c0a814806ec01a74069c81cf06e62e975db64a047f83b5d4e010759bb5fe9ac101da81c2616276406bdbb7f2a68167d0ed975805ce000096432043f1d981c220fa00cb965048a83fc2a47d9cdd9e41af173306a8419ff062aee53286c10b90ed3626bc539410a041bed0019aa06fe01af476206ff81afe074b01d3262e076c01bf206be01a6e074e03e84e83d5ce0bf95ec1a2007c0ed8758047c81ce9ed8f96b0763ae5a812bafeb94190403e59141072fc3cc1b6f0019a2678080781ae3076942bc19a306fc41aed73b074ac3b41af76270768db9470098640041bea0699802595041068cc7d18d0180bc5b9c7bd5c81d3f3e506ff436e1c2012f43a300b85440418e9b8c965a04394187e0188540819f37ad2f5069bc04d706af01a200c18740db754805785b8c1d2f01506ae9af0fd01b74072b81cb4441c2200b9642041c2d068dc1971669075e4185cbc19fd071c418818cc074b5cb4032dd8416e0070d81bfeec7fa6b04d920ee58a8185b964a05d4f28ac1175174d8ec75a041b41c02ea0f6dca81962ca1b06dcb286c1b7c964a0418f35200019f2071981b24073c14d8db8a85ad19b94ee18a8100fec95045070b99fad72592817612fb00506aa9ab0196263a065a81bb8075a819ee07189350032e88c1)) (cond (Nat.blt j 22) 0x106dff5dbb16c1d7ec96a0436e58e01fec52190658f14ac1001a7b071fc1a651606ab5b606acc1d2d0609dee5ed41be706de6992d4ac11600144ae7b3069bc1b73071ec06ac0a50736c9ecf9c18380c1c6eca65419057e0006df028c1c5aa992793e5060d81f41e45d018745e8078e01a26071d01b707be3fc00a9835041c79078941aa9073f43b81e277b713a0db972804e31eb9ea81d6a00edca1041b3306e9c1b01d2906b3018f33f7073e5ca550681a654109057944d0025cc4c11059c196c932a10b06e7290e81100b93ca1b041c436e4ca01329410a04067d57a101aa3739542a041d22060001b6d074067dc1c6506d85ebc1c6b7a912c06267b289a8e3b606e061941b6b1675b907594b075e41df9655e110d8732804361cc201401a7fd8eca6a044aa5ce842c1073f43fc4ebe99086410ff642ca1b042abb63e9ac13a695c643a04c38006b641d3c0650dc9648044e419ed070ec1b377a53e353e07184ca41def06f9c1aab06abc1d23074872e7e9ac10a5069e14ede816075430804ea835d50e010e4643a20b041a6f7f900d7654041ce830a0ed8738040361cc81edfcb8a043fb5ce01d7eca6a075fb256810ee1290ef952ca1b0436e54a01021f6e56817640eb06bb801c1d3f76f0db9748041a70660839542a0402550c81a6542190449c1ce3072fc1a63b94ca2b054e41be873e (cond (Nat.blt j 23) 0x152506a0697c1e76076d01d81da8071f818ec17307a901bec071060b29f6e5a814819c1b2d06c06d301ba30c2597601be7640a6dc54a05bf01aeb073bdbed4a01a254c19b5066b43618ca0100da8670450eda988043b6a1e01a9dc54a052b8047fb6a56414a20da943804006fa01adbcc1b344f9061d12bf2d50c24106b841ce506be41d735644f9065dc1abf078dc6bd1f8e0d3f819fb5c9d86ec5b0419a81ac00193723258c8641308381bb81aa07382a1ad52c1001be20656ed06af01ce006ee9fe81af4075b81b2e4f3614fc1dba393d1bb17dc1aba1baa6db94a041c37066ac03259141cb951090513419f34f6064c7298c86410dba638043b698e0106ec3b7f2ea81daec98a041cb61a20da863806a1ae52c1d8ec96a046c4006ed996e106ac01cb406ba01d6206c8939cc533064881dae76dc95a051f18841965069e45d16c01e254730649555ae5e007906b07a06a8c1923341d6913417506eb52206b4407cfed8659041e85ebf2e54641065d4006b901d3e350fec5109050439510a04cfec951904006aa01cac06b801d3a00cb9430461c1cc1d0824b30006eb0f6b706a981caa06af81d3806be12f5db6e5681528063dd8d01e633b35f7069bc5a96981da36b55e007c0629468c37250e015a3069e0c468296d41b81801bc18f8739410a041d3dfcb941907fb25064112606d16706e 0x41b32074d8507bc01bf0068a1eac1d3a57446006fa01fa9db716c1383b69ce01064c18b00070d5ea159c1b277b506cbc1d3306d9c1de10076545041eec078901caa067f875b80680c1d3657000cb953041ae143b5b00a107506afde1245670699d5a819a556c1c0070c81dfc0729bae3e52c1067ec1ca756256306cac1d2f07a855916e15941ee51ae13246c15c1bb0071f01f159c032551411200698c1c5723b7a701ce01afe063981d2a5ba02e1b252c186dc94a043c4a001c2a079c01cb873873506f8819fa75de5dc599c1abe1f50d2fddf41b24074a01cb0281d2c074995981afa06ae1e222cb9f54b044001830a96dc5b0419b506edc0072d1cd1cc41b20074901eae0053213056881ab306bdde941bbd067d41ee707b8c1c31072bc1eb506ff6e53146c13c1bb453886dc54a0419e5065068dd4e8197553c0ed8638041bfe0e8001e67070841ca7077ac1caf72f72c06bcde841df10dba988041ae606ee019f066c0a97438041e72071e53b7ae3d52c177106be01cfc76d079b81ee007af01c2a072a01caa76e4b2ba9c54b056812c92f802a5cc8106fd1882eb2552811018b357f52e5a252f06fdc19bd0eb8638041c66531068b9cfc9510904895dc4000ba9530568c1aa5066e5490182f52b0aca8db96a052e0a001bf50787206ff62a06bbc1cf300a7642041b60066901eae526))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41c39069c5fd1fc500769deac1b676ed0a307bd01cfb72406dec1d7f06d9439d90e015b17e706d07ce01b7407bc01f6207cf81cac76ec95a05f9d7883ad9f86fbfb24c6410f8077a1eed5a15c16901f2a07bd4a0608aea3252c1ba8c93b0438002a10c8100a8630059f81ce6ba4c91b056c01d3b069e46bac943a0402a0c8810dba328040071d41f2977f06cec1c2d06995b841dc1ee8073bdef01881f2d07cdc1f33072857e54ec1bf95600689dea558818e10738558d6b01981d37069d60ca442c17a64e3001c7377d06dac1981801f2b06db41d7106ce41c2b0698dafc1d41ee6073b4999ee81b357e67e352952a3002ea1c01075e17f81b6607b881f3407cc01c7e073f81cf8246c43901e16d53e99d9ebd5801d227f686a954a054dd5c54faa3255281072f03b2a1a015a61b406a8faa3d52c1561851a90b04186d062e58ee146810db63280407e60b15ee16a2e55281017d1606ff91c02e99f42a550e010ae5eb073c436a10e01ba8c54b040071901b3e075881b2806ff01a347b7441efc5c1b3c07c981f22071c01f28078e01d6c075981d605a0565481bfa46cb95c51b042c42942d48888ec015040c1cb9421904a1c1939064ec1c390096423041a7406e0bd5774f707dba63219076bb25a810dca6380436990a01068015a95998c8289ce5082814f1426510a0419c7e41c31001c38 (cond (Nat.blt j 26) 0x1859543a04e75dc64a0467ac53756156053f06be84063fa52e98681060fff2984241001b211c36e9d60153900032e5d41077d81de275ba64a04d87f2e98641cba610907b7f2de8106bc06dd496dd4c8641014a81eee071901c6611d52d86c1077bc0062f8186c0718add3186c1001ea013d5a47f806bd06061b8000ba747072e9d0641ba4c61b054981c3c0ed98380418b7001cb407dd81f7207381ef82841c6c06eb81b7a07db01aa4076c9c815ec18270b607c9c1d2e1c1ea8076f01db6076c01c57c16d41f320096430046c32e50c241074a02801c684ba0f4cb932190402e58d410f11226ab1a106b902f95f979c1c81d03bc36990e0107256607b001cae7b806dd01c66069f9be82c01f21074a16fc182106ea01dac07b07d982841ba007bf9ff98e9d076d0406b98182e63257c5e107d5e207d88d07f069070bbb6be62c10f90a40674b5fc95419044881824001ef1072ac1c63069edfc81b6d7fe7fb5617b563706dc5bdc2b41efe074941f6d07da5fe8025945c10096311041f3b06e8c1da707607d841f01ba127c560062081d355cf068f41841c2d62d001ca8071801a787ef06da9fedfe14f8036a1c0126f53e27a7b106db5bcc2a41efa074841d01f3f06dfc1ef707dac18475a900c95430725508641060843b3fb15064100654220589de0becba8419049a01f36001ca1 0x1061ac1deb560067dd6996a401d0c581062a81e3407da81bb206688a1436ea0e01063bdcfc50a50a63ad06583a742a0509d84281001b7a07391f956ac0062941e2f073e46061886e802990c810739018ea73a0e1cba731904280029cc88178abc0062841e2b073d6eb190e81060f41ce006c806d41a24060a01ba007d801ba8061801de0065e01f6675a643a0569d6986066ecec5e901b7300b532406636e96810ba00ba523040294c801017d81cee3733a9008541304e90dfc1e3b0dba85806e3190e81b84c61b041cb45774802a184c1328610a040060c01833076ccbe06a14a019bf56e571072cc1af3061cc1dfd0738c1f271c8197bc18632c400fed94059883fa60e010649418b3063ac1ce757006977757a357895e49f95e00063906241ce456f75c643a055e002f3060ac182e076b868d48c19ba56956c072b81aee072f81f220dc743807fb1d0641061b01df6198f018e0d9ec75a05d53186c1181b2c571572573695a7fb2e9a41d9ecb7a04007b9d5941cb7063ec18a900edc6305595efec6109055b81b2756d56c0018c1821060901da41e75a8072b0bb80255058106df57a6572a468100a9411041ca195b761a0436550e010095414054e01abe060f81de8076981fb407adbfb65464106cb45c9ca819e14f26fa066a54e0cf8a8d505d82c153a735595075b9300d985404026150c1)) (cond (Nat.blt j 28) 0x41ead0ec94280616e4ca812ba07c8fa5fd92c1428067e81eec0db532806d7290e81013a8186d06f959951800190c1410064101041ba54f15ba7bd3ee2e707a94400384187f074881b62077e01a66061a81fb20659818e2079b01fa206fa939d9d13a01dec07e8018a2078895dc1a2e5bd5bf06f899893ecde0a06ff0025504415bf1c406ee418f17ba57f2b87bb5e95692e506e8ee32992815f05b707a893fe16e5ce81001e6e0a0c80150c441061f41dfd077cd5c81a295b8373066d41cfd367257956b88a985319041e16cc1b7e001bed066bc1e7b073e402ea54815a4002e01876073e41b39061e41df9062e41e63066c41bf307884282f63f23c5b35fd07707c069941ec1e01e81d21301e4d8c1d8cf87b81a3d56e061841a2506ee56d18e4ee8bfc1f96dcb3240677a6064f4192b00db7650491c1bac3fd117816fc1b7a074078c29d3186c1b94c61b0418f407998ab54f8f99e3e4061079e0006ea507f4066a41ff29d506410799018f2b9ca64a04adc0241f7206ee81cf228036e9d013c2b5d956cdd9c2b81b41b732ced4a00186d073c02826061c01df01e5565067f16acec42550820106cbc1a3b0087430041a32060d81bae62e0705a8062b81e3807db81bb6066998a8187e2d78040743b00760085322056d4815d8ceb402e9d04107e1460018681e020187b627073ac1b2b (cond (Nat.blt j 29) 0x1097532804021d4c81061c13b036e14e0153a43457042307ca8006ec41d79063b018ef079bc1e655e4069ed8a81ab353d0075417041d6e0a2910bc1bae4a9064b81eb8079801f8bcba751904010c80410a54208058cae97192c16320dba53804029d4c810019fb06ea41d71063901d670a1f418e70799c1e3d5bc069cd8890a01ba706aad4b018af0709da9c1e3700e654504ef019fe06fe81a2a075902850d98b82b90b58b402ea140106f9c1ee70e10b000287806090fac1e3a06e981d6e063841aa8532075901ba4062b01ff4065d8192407ab81fe4070b0ee836ea060107b07200a8311060ca906c142506f8cca9042810bc13dba3c61b040078d01ba0075a018bb06a894b018fe07aa01fbe070981d3e06df948dac14901e283a8062981fee065c01bee0a1d018be078f96cc1a6a5f93ff06ff8ed01eae00db980057b836e6020162e06a6ec062fe165d0e8198a410a057f00215090153e0854208043d01f320675c025485410095415042e025fe060d57ec18cbe81934017b00254c80106ed88d82c2e71d0e810aa0a80a90028660094311041d3106dc41e27069d4187907f85ef8197507ebc18b1078c56981a3d5ec5ee06fc4e9c1dff070ac286706fa41921076a5fa96bcba0ce57e4d5797eb942a61b041b3a0b7410805fae506982c17e95effeca60904894187794ca61a064ca986c1 0x1067941de361b701b4194007aa01bf4076f0192f428065c81efc069984a8282a0a0c0193207ac989c1abe66d66f076c828e847306fc81ea4060fc20623e667b5a2066d04acf46d762064d45816dc4ec59c0069941ea706fcc1dbb064b81af557f076c59e42067853001bf2076e81970072881f300b707be828e40a3801a64cba6319050981ea5064b01af357d064bc1eaf62406aed9a81daf06fbc182c5a842507a849070c59d99fd99a569d0e8166216a066d04ede8cf00d9852069d7192c1732a61b04dbc4f363b29e81edfcb9a043fb61601001be9076c4196707bc419240a09c1c6f0bf079f41aeb57500b7415041a3a0769828bc064981ea65fb06ac998519c1be613806ec1199ff0516313e00a741104032e9d4100ba7120400a0801ae6570068d84d0183c3ad3f80fe07ae019bc066d819f60e98328043b6616016620648c4f11c0006f841da9063f01d7f667071c41eff068cc1e753f5079bc1ab5075f41ba975ba43a0656e90e8107c859904d41bff0f9001e705a1469079b02d50420106ae41c6d07bec1a2f079c41bbd0769418f806afd5a428af060ec1ff9063ec1e7b5f006a9d8d98e01d7b06eed58018e3070edaecfc41a33079b4036dd541076aa62dd0e8195b743a04ffc254c420124014c8441070a81d74118f98f51941bf84610f207be2e0f186c10e0636328410a040578))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1075c81fe60a1c0547e1028220659f2e98864106a941a7707d8419b9069fff298864100286da975219051e8196e0a098b8d98c1afa065c4197e06cc81cea07ce01dee0a4901eee070b81eb86a96b0061ed0e12bc90c1f3e103f05f56f17cd6f9addad9a941c7017a069d1d2e98681066d45e0006a81a4be0a4916d85f800a48c2869065ad9801af76a66a84774610a0fc4ffb1fd92c106cb81932072a8186700c6545041f390ad67a6bb0f7b97c64b045dc196b6aa5b8cb74109042bee9f192c15bc07f814a5d0681322b95c64b045985774096b85d85bc1a6a066b00b9ca75a045bf29fd92c1066a40d9ec65a044d44edd4b186c1001ead06ffc1de7064e8193d07af41eb363206ba59e002dd504106be8197c07c98283c072901dbc06ff01b205a172e5a207a98283a679064901c7c432072d81eaa072b01c74066b01af6061d58e93f3b2bd92c100b943405a881f3e0b4063b8df82b8187406f916a018760b50ad061d59ec1f7e2b2064914ae506810af07cec1fb30b100607ab81bfa07788193506bf1698197807c882838072801db806fe15f5ca95f8283607aa04071c01af2061c42e504201974a41b04294006fdc1dbf064c81db506fd418620c197507bfc2835071f41eab06be55e9c9d5ec1e7f3ff07800b974104007aa41bf5076f4193006bdd6841db306fcc18fb0a18c1ca507ccc2 (cond (Nat.blt j 32) 0x13e4001db60a0a81d3207e80199247b32b0eba6480419b56aa06ba41fa50a19429720db984805b941de2066dc210c420138a2c1a67241865ee99281069a0365d520143c0feb988041c2400feba5054ad4b018e6072bf63a99681cb972190509a0f65ca81007470076ac1fff0749c1f756c1abf07decc80600ca62307fb1886416ba6bc066a59f81b3506db428a74b536a6e6076e5b90f85592a550c641077d01a60072c12981a9085fde0f654a810019a667b06cc828a406ad0db12c9b85b8c0076941ff9074841f6f541ab907dd41cf9073fc28a306694283d067c4dc4be9667a06accdac1b314b16e06e2001d2007db81da407fe01e7406691c88286c7b4067f878803b661010a40ed984804283a0db86580402a61141076b8bd428b206d9019b00668c1cb00ed8748053e84076cc1ef100ca6420403f299410a0b419e5065c818643400a0d0bc419ac073e01f66075f01ff00a1e823cb4a807ba8282c065c4c06ac01aa207db019e406aa8d00197b0a0ccbc19c01b27066ac1cf707d9428795f11c282b07bec1ee9065f5ad81b2b0b26b81ab5eb4a70729c6a82cc1f6b0690a4cc6b41c25532a61b053b82a4032e9141cbaf64b041eb81ab75db43a043b5d4a010019750a0b4ba99a81b21073c41f3f075d41fe90a1cc196a839752a0446b197ba65a041a796ae07da419bb339100073b81f3c 0x5006fdc1d3d0a1f419e27600a09c28a306fc4283f075841a394b23626e206de428ed0759c1a3d424074c41b25281d25077b428eb431ecafe6b0419b1fe65329054ee5ca810a0a1bdc2074a81b30066b01c3e6f6067c01b36067b5ab5aac0b8ca74a05ea01c3a009752505cec1c3b4ef6f372b00db854040074d480a1d419ba73807ffc2877077b4287b0a68819e5074e41a314aa33a6ba06dc41ba906bf41d3f068d7fb29da41073f028e2066b05dc18fd074901af47a4974a62b0509d4e1d0a810f3066e5c99d4e986c16bf6fe6fc078a41befecaf65b06e32952810019be074c81a2a4a33336b306da81ba2074e01a2e3f5074d9aec1dbe0a0c828bc5fc00a62130419ab063d01ebf061d81b310dbe9be0fd4197f0a4dc1f3d06eb41aa70a3b59b0286d07fbd0d81aa17263f6065c81feb06ead5e01ce5543610b04fd90a01f6e0028a3076ec282f074bc1a274a0074d41a2b3f2063c81aa1066eccc1ac01b2f066a41d3707e941ad7e41b7f073cc1d2b07bb41e3b57b2c1fbf070bc196f6e7065b81ff908292d071ec1de30a1c4286b3eb0c1a7d72e062981ff506bac00668818e70a3a81a7e011f8cb819b96ae06cb5b94196c07fdc196d061c81db90a0b41eeb078e419ba0a1bc286b3e953b762a041de0069e81a7c0628c18e506ba01fba85ba64a054cd4d01cb76bc2908d0c01f693e2)) (cond (Nat.blt j 34) 0x16e10063103052cc1a246f906ec01fa473f5656bc2312600c1af81ff07ae8781ced5a1db20e950a8113c13a13b015903660c2011ba83a420a046e802828fd374067fdbd01bab07dfdce9cf14ac1e7f0a6d55801cbf0a3c41d7b07fa41fef16377173007a068bdd841a2207dc42e802150d011660b70a1e12a41ec1ab20d188032984c1187e43c81cff065f1cd1d9400a3b85801e7c0a6c819fc3716f106ea01f7c73753d1dcb419ff1640a1d81e41cbc07fb028fa73952876e068b01f6e0b54a70b407da85859b428fc075e01fe6075901ffe5b05b10a0d948802a60dc10729662984281170952a61b04deced859cde02d82c02fc7ef67b29e810b90ed98a752a040075a81d70079d828f4067d81d66074b81a620699802ea5c414ba42c36a06ee5ba81ba160407dd41cb573057a064b9cc98f5bcdcd5cf430a0bc1ff776800b9850041a2466607d882e0286e0ba57a6c2f45c1af19c81c7e63e57406d90283816e16f001d67068fd2e0da01bb7079cc2072cc19bb074cc1d2b064b01d6d0698c1d630a3c41b23437071f4192d064bc192e7340688c19bd07d842e405419f2075981a3e4b73676e706df81d62075b81fbc077c828a80a28819e77650a0b0506c913a419b006c883f260e0153ba62a0419b200fec9704282d0718c1d3906689bec19f506cf419f20019ee07788a00764300419be (cond (Nat.blt j 35) 0x49dc6ed20a2c41cef07b9429fb069972e99524106fc01fe477f5a507fb09a41d2407ca94e81c280a190293e076902964076b01b7c06ce01ae623f07fe9ad003fb1941242925075dc1fe906fe57a1af859f69f992c1065f80254c9817a25a50a2e54a1d06810db8528042ea14a0185ba43a05234287f0689daf41bf157606b866369d681131001ebb073ec293b076dc28250768c36ea0a0122306b820a9506810f4ba7c61b045be169d0e8116f1fb532a71b056940068d4ea9ca81be107ed5dc02935076c41fff075f4286f53b355d55dc1ab706ca41eeb6a506cac1eed57806afc4d41aef6c6ac0260c9810a2815e1607ad029ea5750a4c9dc41cf40a0d97a0287606db01fbc6ec57a1f5065ea0adcc6812040ba0cac07bc5ac5d05a88e0ca950681001b65075941fb75b6201fed6ac06fb55f40076b01ffa06c901ee61f106da04fd5fc7c81bac5a2065d41d6482b531a04ab07cc0294c881cba531904077598db75a05dcd5e8057a57757157962500286b37e06fb41ea9073a4192606ca41a296fe06ed41fa97640a0ac2929076941ff3075c4286352f2d59c1b3d0a49dd996f429b10a6a41ea723b0a784019440c10f60975108041a3756d087a44ed2ec1aad1b726577006aec8819dc1ebb0028e60a6f01da207fc0dec78c18fccba4219041a3506fa429bd67307a941ce567e078942879 0x10a6f0025d954106a801ea30a3dc1ae30a1b44cc1def0a78402a1d481077a836ea1201072a568e61298ac10a4901f66576071902ac02a1d4010a58c015084410a3e828f80975418072e9d4a416ee5a422c7ad5b7170072984077b9788197907fb81fea4c5a85c42a342ae07498196c5f0162125173174175005f03e1bb428f5001f6c0c19f50a5e0295185edd5c01efa3687e20f752e7e306cb89cc1f2e6ea001f6b00765400419f30a343f56e0076547041ab70a1849bc1e770a3ac49c29757b40a4b42927201a6c52b7e02b506cac9c01f2b6e7002850f55b01e76073a82928079f829260a4b01df20a18028ea06eb81daa201baa126076881ef406c98036e9941069a81fa500d983204307ca13b489c85760a3e2612d8ac10001d50dc1071edd4e98ac10c00a3fc1e81e6f0a38c283f7e10ea069902e8480187f06adc007781780286e274209c000a3ec292306e841de90a0dc1f33563265070c41e6d0a3843f41dbf0a294196a5f2d8ecb7a056a1af02ae4edd4a815a66bd5bd0a395ad400750a4d1bd81b7607a881de60a0d1ef01b7e07cc01c2e069a8706fd81dbc0a1a829b50a5a81db206e881eea07fc81fea074a81fbc07ee84e1e947f42a2226f27c155b16b019a65aa328541a0488402615041075f01fee95ba74a05b8800a4981de20717b8076e0287e00ba93204282f06de429fd)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1001fba3a7001fb90689400a7f81fb806b8c1eea0a5901a610668018fd28ee41b27061b0d0a9c01f700a8a0b073d81b28064ecc06c954241f2a0c2978325076a01d7a063b018eb064f21e990e8146c060d41c3b077ac287f001ee80a5881eae0a89970e1ea59281380064e019aa0639c1d2400c9523041930065fcb5bf060d81b2b431061a8feb69bb16c10da864804c8c1f210029f607ec01abb07b88293c068e41978063d72e948641073b42a673b006bf8186300a7644041afe064c4a00dba7204032ea54107a9029fc063ac7062f4bf81861345064c019a2062b418bf073f0036a1901064a3fb254a41fc9521904fc0ffc186006c84037b874a52b0418ac0a4ec00a7b0e9c1ab106bd4183a068bc18e5060ec2a3e0a598bcc7fc1ca043b060901c2a07ea0286e24533120007cf402a1d08172b066bd9b4ddc1c2807fa01fa60a1b10d94428126e060e019a7649510a06e9314ac10a4bc18a673a642a05ff81db432a640a06eb150e813290029e3077dc906aa01aeb07aac2d828750a3fd6dd6881f7113b071bd684a8c81106f5ca75219048e836e9d2014ed2bb072cc2c82a6153453d0f96f753526b4428791770029e0181aa507aa028fc06aa02a3006ba028720a798296c5ba06cf0a841f3cfec6519043fee9f196c1236063edbf1bd9f84282607bb81cb40a4e01961a73c62b043982b80 (cond (Nat.blt j 38) 0x429fb069bc1976071f4407e8d90ea46c106af41b78065e81ae00668c19a1071f81ae106ee01be0064bbfb299641069b0297b06bcc00aa80197307d8829bc0770aba01b41ac1a81b6d06de018f647cd76e95b042ae30a5e41abe063e93d8192b73ba52a05ce150a81071e7b694864173db82a0461028ed543910b0610e442c1062c418f702e0b246c13f8078c418f50036950e0100854320550aa46c1063c429b5b84c92b04006ab5906a901fb906cac207acc1eb9072e41a3a075c429e136e077c41dbd063ac006ca818c28fc062d019b40669019f90db874804fc81d6f06b0a6fc2aaf077a418b706384000c9513041f2f0a6a654b146c1075a0297e077901b2600cba9304032a55c1a52c51b041b81eed07ec5c0a9a41de9075c429b90a6dc1d69065b0afec965904032e58c14b506dac1ea30c1ee5067c0206dec192a067ec1d39001b20068bc19aa072b81ea8001d6106bfc293d0a3ec197c629068860e9d8a8183a952a041b6307a941e419f7074c419fe6bc07af41def57aba2c51b060f6e8a81001afa4c18a407ba01b7a0ec96480419e8962c51b041ebc83a962a042935065d1884007fb01a26001feb0da764804007fa42e9d9201001fe7063e0007f981b2d001fe506ce0007f9018ab001fe352d0029b02eb0029af00edc530400a8941ac00a8901b2d002a21009864704007eece 0x42834079b01df40a8d820a7801bec06fc01de006a8000779c29fd068a419f20798c2831001f6c06fe99b42f41f720709028d6e41f6e06ff81fac0a8981d360a0c81ba451290406ad9cea54a81076fc19fc069f69dae16c10b4079a01df00a8c81bec067bc29bc001d33441ba10ba07dc41a7207ccc02ea58c10ab981f3600ba863041f6706fd59a01f6d06ffc1f6906fe4e302c82c42bc192a06ec819b10604e10670b90aca41e610a5dc19f80dba6180436e98a010a2954e8fc9cea10a810ac81cf6e8a8113fb244241ba2c91b04fdc1e6b069cc0066842910b04fcc2ac1a7100a642106e9324ac1001f6006fc803b654c107d841bf300ec953041d2400b9851041f3906f9d8e82ab707c9c2ab507de429f30a2bc1fff07edc1e3700b8642041a3a0a88029a4068ed107c0ac303fb68e0100dba320419ba068d28ee14a81072cc1cb10085213068f6d8a810760a1dc1ba90a5f41d67066bc1e730bfb62c91b043a3d952a0402b6065fcca3dc92a04025440c10a3f80073ac2aa907db429e70a28c2aabdaecb7a0769fa56c1daec87a041ba007683fb21964106c068ec1ca5068f01a270a5ec006ae41972068d4293800293b07d9c29e107c0aa941b3f06b841b41ab85419e02ad065d81ced3a2066e41a6e06b982b200a7d42a25079b41fb906ec42aaa07dd41d0c420162757306883fb248641)) (cond (Nat.blt j 40) 0x50aa0ca546c1079f019e90a83208059e81b3207ddc297306b9c1eb9001faa07eb81c3e0aab01ae91210adc81fb40a6e06075b818e206f901fa00a1c82a7a0a973280419e842607aa419e5076cc1e7b0f5181db10a58419ed06cf0032a19c10ada028b0076a32e5042414b44e24e34eb0da8708050a01eb8125526003f02b6d0a1b42b250a6ec2841fa5202b370a9d419e40a9a50881ea5079fc1e770f00c8643805ab81dac066d41bf1067a01f7600cb8670419b807dcff2e1964106794036e1c010db8728056ec29b2079d81eb20a8ba9ed90a81078f51e13fd9dd3a8007a0a6d01fa80a6b01fe00a8e81fa607ec82afe401aa70b000db872041dfd0a3dc1fed068a82a67a86b95b046067bc28a80fa069e049019e00fc06da401950c014f252907ff5adc2aa10708c19eb6730658819d39a9f655281a3d862a0419f7cb86219041eba001fb90a8cc1fa10a694906a801df706890bfc1f7b073070ac29ad0ee0acfc1f7f067bc2b3b07fdc39038c38419a80678e9f6e1a814fc76db85a0429a7068a32e14864142373a852a06ea3256c14f40f00fa52006fe93f419395694e973da82a050f32ea0864107aa8006b07dbc1f730708c29a507ec42a2b07dc41f7707de43882aef069e81bff07cfc1c296725be0a8ecbf98b045073a81aba077b81a740688420020b906ee819b9078fc2833001de8 (cond (Nat.blt j 41) 0x16f4001ff00a0c82aac07fe829fe06c076d01a7d07fb82a3a7a5079d02b3e07f8828b81621634c19c1e70068ac1af751207bc01e780aae91009751304907eb41fbb0759c036e55410ba06caaa2e5928157b0a58e8f6dca81069dc2a10c201a3dc52a041e24437510a041f270a7842a35b72c51b04006bb880a0a42aa307fc429f5063076ac1a7407f942a3177c079ac28af07b9c2be22730aac41e6f281a222c1e630a9e41fbb07fb44e9799ad9bb5d0e546c1501efc676fcb9659057cc1a700a0ec4068cc2c55a3d962a053d96ec5b0558c0781da807f816e01fa65b687db64a0400a0882a7c07fa829ee701da4069b41fb40a2a14c828a616e5bf06bcc1e6601b07ef41da307fa429edfecb9590428200a9e81a6b078f819f9daecb8a041ae34b806b9002a1cd010a8d0196d1330ae9018f44ba07ec01fe40a2904d04a01a67a76db5b052d41e3912b0a9fc03fb1541382aa80aa916ebf9508641114ac287f00b9513054e9a9c287a4ae4a86e04f600b964505790007fe02a721224b00a4a81cf207f81207ed02a2e0659c1d7c0a7901faa1291c19ea839642a041fa1b64c52b05a8dabdce54428107ba41f770a6ac1fee4b146c1a3db92a0404aa073b0c07eb82a2807ee829be0a2e019e54ee0fe7e5076c01e6e83b942a0429a7429510a04007edc907eac2a25064f81d710a6ec1fa1120 0x41faa7780fed9380418e793db72a048c81de40040ae8c019c0a5d80202ba50082c372596010076029a8006064c40256078800295078dc02857390090acec02c2ae400d141fb700e14d965a64b040303065840302a3500c716fc02c9d00281da000907f8402028660070a3940182b620050ad8c0102b660030718400c1ca0002070f00401c3a0a188282a0aaf02a2e06d881f01de406ab41e7c0aac818fa442a2c068a01de852307f8bfb2a564107bc4e72930d101b3300a643004cba98f146c1075857917c403030a0f82ab824a00c5215041c3516e302a27066fca067801dc1a230778c1fbd075bc2b6d071ec1aae4fe1ab1c2ab90aedc1a301ac00a070d01d8b068881de207ef02a261c8075b82b6c071e81aad2459f2ea5424116c066f419be07c9db95b98029cc4c1ba3c51b052c828210a8941b39076ed3d44b8032944c10ab9819a407b80dd41b2aba4c51b0401050a8801c2e167066e03066e42bb4066f01c019fc4f70a0d82ab007ff82a22076e01aa1079d019e60ab901eee003070b41bc4067ec1dbb07ed429ff0adcc1d6706cec2b65071cc6a418e907ff42a21076dd3c45b028f7074dd3d81ee509bf41fe906a994a16e579c1854f95cc0081c2c06e0c19fa076e81fb40a7f81d660ad901c721a80adc81b3a076d028340aab85d01ffc0a8801db64f0063a01e6212516b002ae7))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1067d819f83420a5bc2a2d075ac1a77001a019c1dc1e81f01c41d01d82b01c82a3a067d419f7302b7c07de8183f7e6072881ffa0b1c0dc8d073a82a2a0a8a01e702792803729cc13ae00ca745040329d0c1377ca742190419e10ba7528041c340a7e4db01cfd067f418290aa94fe419e636e06b94fee165d0a8173f075a019eb0acb81fb63754b00d9532805107cc6e5710ec12ba66f001c5e06e06d7c1a41a01cc28c1f71071e41ff1072c819f20738429ff0a8c419ec067b9ef42c677f2081de53200aa84fd419e22b373c076fc1cb43f90acaccb8ae8dddbd41c7b07cec006c781c1d06d0670610660680720a2073802a200799829fe6280a8c019eb067b5ef01f70071e01ff03600a4b81f3a426060918c82aa03f436962f23673b3762b9001981801941c41b764bc074d4cfc8948d4006e6c1a9c0700a006507db81c760a8b819e926527a00cb8750418fd092e90f51bc19f6001b19064068681b81f81f6c071d01fec263278476067b41be806ea41dac00cb6430419fd07ff42aab95b643a043b190e01076f4182e063b81a690b0fc2a2906791fa829270a8bc1f3106491fe419293ba532861b0419ef4753b54a447301c80bd8eca5a041ff20d854280436614a017f101b68194a9c22fe0aa8c0617ba6c61b04a941db57790a9c403520627a2843a61b041ef11ff063a48a9de405c1fb2 (cond (Nat.blt j 44) 0x13aa42b24187f06c0a5e044bc754a62b041963069882ba10adcc1830060d616dd0a8107ad000a80af0ad0a90a50b70a40b40ae0b90b30e9513302863194c01ec1ab3063981a32068d01a42975231061f01cbf0a0dd0a02ea14e01075e01c350608c1b01d26069a028680acba4ed90a813a507be42b6706d2b3071d01867060b88854a62b041974067cc2b7c0acb93c0182b060c2dcb186c1061f81e01eaf002a42c81fc28c2ac2901e8f382b83902a07075d0283e06a36a063841a2d4af22c0a09953ad4aa06fa12aee9318ac1b74c62b042b7006ff418310a080bb81d109e4f6e8a814274b342809853080419ed07ee93aae8b186c1001cc1f42b01e42a429028cd07e2c2942a02b890be0a2070adfe41881cfc068f8283e062ec1a27068a41aa837c0644a90086430054a5fb49d89e003660d0126026b0aeb92892cdc06f802b6e064e419adfcba76904e90b94182a32606090f84ba261690ac12e60624e40ad88ffe94b186c10dba528040182b730050add00102b750030ade00082c7e002801f01b41b81e41c81d82882c82a6007e8019fb072a02820181ff400ba765072e9d52414764a708de41a202a82752aa4a8067fdff8ff93c0ae4007d06a07307606f0af06507f0740c1ff14a6fecba79042a3c067dc29720a5c02a2e076c01d6e073b018227fe263470001ec1a01e02b41c82a3b 0x42b6607cc8183b0f984380418390e98438041de00a2881df0fe65319043b650e010c28680a18018b90b8068e54c01882e41e7c2ea08183c065f81a6f0a0f000ee060b418a507e9c186c003a0492536e8a810709c1fff43a610a041914b000f106c0e70f006f1210e00e1065b41d2406a8428a10ace4307cd440798c2a3d3a70788c1dbf060c4abc2c400f006b0e60ef0bf06e0bb203803a439c196c0748c1aa00a2802b3800ba942041f330943108050f52b85c62b041aeb0ae942b41f7d00854300419742aa07df8283e0609000c1a41d200020ba4c00bf0b80bd0660b90b50b20e00e90680630e30f9073ec1a380b0842879078ec28670acfc2b273b707cac19ea0ade418bb0729d3c02b290087540041f740a0e8ac42832076da4ee9ca810a1c42a64f6e0a811418a92be0954308041a284ffa72c61b06e0b186c133a07ff41ae1002b82d82c8389f0b80b10f20be073d01a31078d0ec019e34e9076c0de0297e062d02b220afe8286033f00a874704183b07c9c2ba306afc5002942d03c02bc2d42b1d0b00b7238501c3d06ae81d81ce6060acdd8283e00cb623041abd10186333c853b62b053942afe0a0c0297ab84c62b0418a0060dc2b7f002ac3b02a02dc2c02e829d60bc0b20b1074a81a6c0a1b02b32063a41a353c1d7c065a8ac01c390609c1c06068dc8d01ce20a0e81c8ae01ab6)) (cond (Nat.blt j 46) 0x1067843e24ee94a8108752080428e1079a54a9842810f70aca8288013312512a16512c0b01290af0fb0f906d12e07607591742b0b0dd2c54acbcc1c3a2eb0dca748054ad1bc2a8bb4ebf2dd0864183a752a04e5a2842a61b0490d9842804180026109010b18c28b907986dd718ac10aee02b2200a8211041fdd0b186c107c0ee0a1e828780a298d81db03b614e0107ef61771d2810628400f90ff1230a40fd0fe1290f40a61390f8070b8fdc1d3c06ae428b9182f53fc7062a0d951f91fc3075a819b952b0e35a52f407e063950fdf803841dffa53c62b04ef807c3b43ec28418a00780a2c41e3998db74a0428300abe828740780e8076003d448c3e83d03ec4942803e5d0ff070a8fcc1d3806ad4032e99410b83fa2ba2bd4fa4fb065074cc64fc0e629d528106288cfd2a91e018ae47907447a0698000f70f10f207d0fc0f64f84f94fa2e00709cfc01f680618c261082010699002a108c10cce81c34003e83d43bc3d03fc3e43b83cc56fe0b0e4287d0af842bbd1032bd07090fb55bcaf81f6506180183f069881e3100a7432042a6a070c81b000fd07c0f20a6e41e6f47f2ed003dc3ac1dd30fc0f20ea0fb0f0483cc3d84b01d839c2bba0aef02bbe0af8802a5d0c16fa0b0d42879065dc1f3d074b8198ae82bab06aac19e50a2ac1e6d079942b710ad8cd07cfcb741a4c00ba740042b64 (cond (Nat.blt j 47) 0x1100372994100407a980105a10d000c6882a640020a994016c16516b0eb17013b16613e16e1641a013f0ec4664d1a42c05071d44801c23078d10f81aeb06bfc1da307ed8cd01ae97e6060fc1b20068e8cec18b00a7d81fbcb97c65b0418ae98ca54a072ebd96c13ec4a3060901e634a2423327005a85805a05884ec5b028c5f04e02883984dcf0ac4650ad075ec2c6c0c2c320b0c02c2e0828f607a881e7e078b0807688aec2ab80bb0a3f01ebe07eb81fb40b7368072dc2be20a8a02bfc065941e01d82ab40b212d06b9428b2005844e85ac306f0679c1fb132a062ac016813913513f0e916a1601c300db98604cc8ce41b41ae20679429f107ed41eeb062a0016813e1340e217816a61086410087426042bf60b4d890a70a3c01e7807898036e60812b40a3d41eb73610aeec2a210a2bc5062fc49c1f390c4181f3f1c4a15fc2c4016013a1331381641300be1740b4d070a40a53ef0a3d01eb60aee90c82a200a2b81e3207e981faa062f8d802bf40629021d0820193b742a07f990c6410a3ac1e2107cd41f3b12393ba42a0448d0a9842810ab579004f04e41d84d44b42e44f84d05b81d02f44a42e01fc1d6d06473d0b1e028bc4ad0600b4b8a0a2c01882e9d0a010629002e9d081066e001d084c10ae9c1d6e06bac28eb07ab662e9d2810660aec01e2806280cd818730640054213041ebb 0x400c207bd800c5e101221a3373002441e70005c45d85c03f05dce106845d5218cfc1ca646f076d01fe736506cc4db018e10a4c418383604b70b18f2ebf1ac1fc6421904008d079d00168105d819397f3064e0282f0041710f693a642a040105bc5e81dbb0041710dca938040102bc18f0006))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v326 : CC8.value h 326 = h 1 4 6 := CC8.value_turn h 1 4 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v326]
      cases h 1 4 6 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_case2Proof
