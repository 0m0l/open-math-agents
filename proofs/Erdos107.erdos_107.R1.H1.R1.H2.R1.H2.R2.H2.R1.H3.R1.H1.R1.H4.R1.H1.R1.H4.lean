import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-!
# A finite Erdős–Szekeres signotope case

Credit: @tharunekam. The geometric clauses and the semantic bridge follow the
W40 and W93 proofs. This certificate resolves the false/false case of the
16-point reduction by @paulogeyer (upstream PR 168678). Its numeric data
are a reverse unit propagation refutation checked by the Lean kernel.
-/

namespace W93Sem
def clauseEval {α : Type} (v : α → Bool) (c : List (α × Bool)) := c.any fun l => v l.1 == l.2
end W93Sem

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

def End3 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x, a < x ∧ x < b ∧ h a x b = s

def End4 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y, a < x ∧ x < y ∧ y < b ∧ h a x y = s ∧ h x y b = s

def End5 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y z, a < x ∧ x < y ∧ y < z ∧ z < b ∧
    h a x y = s ∧ h x y z = s ∧ h y z b = s

def Prefix3 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ a, a < b ∧ b < c ∧ h a b c = s

def Prefix4 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x a, x < a ∧ a < b ∧ b < c ∧ h x a b = s ∧ h a b c = s

def Prefix5 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x y a, x < y ∧ y < a ∧ a < b ∧ b < c ∧
    h x y a = s ∧ h y a b = s ∧ h a b c = s

theorem end3_intro {h : Coloring} {a b x : Point} {s : Bool}
    (ha : a < x) (hb : x < b) (hc : h a x b = s) : End3 h a b s :=
  ⟨x, ha, hb, hc⟩

theorem end4_intro {h : Coloring} {a b x y : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hb : y < b)
    (hc : h a x y = s) (hd : h x y b = s) : End4 h a b s :=
  ⟨x, y, ha, hx, hb, hc, hd⟩

theorem end5_intro {h : Coloring} {a b x y z : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hy : y < z) (hb : z < b)
    (hc : h a x y = s) (hd : h x y z = s) (he : h y z b = s) : End5 h a b s :=
  ⟨x, y, z, ha, hx, hy, hb, hc, hd, he⟩

theorem joined44_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End4 h a b true) (hq : End4 h a b false) : False := by
  rcases hp with ⟨x, y, hax, hxy, hyb, haxy, hxyb⟩
  rcases hq with ⟨u, v, hau, huv, hvb, hauv, huvb⟩
  exact hn (Or.inr (Or.inr (Or.inl
    ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, haxy, hxyb, hauv, huvb⟩)))

theorem joined35_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End3 h a b true) (hq : End5 h a b false) : False := by
  rcases hp with ⟨x, hax, hxb, haxb⟩
  rcases hq with ⟨u, v, w, hau, huv, hvw, hwb, hauv, huvw, hvwb⟩
  exact hn (Or.inr (Or.inr (Or.inr
    ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, haxb, hauv, huvw, hvwb⟩)))

theorem prefix3_intro {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hc : h a b c = s) : Prefix3 h b c s :=
  ⟨a, hab, hbc, hc⟩

theorem prefix4_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix3 h a b s)
    (hc : h a b c = s) : Prefix4 h b c s := by
  rcases hp with ⟨x, hxa, _, hxab⟩
  exact ⟨x, a, hxa, hab, hbc, hxab, hc⟩

theorem prefix5_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b s)
    (hc : h a b c = s) : Prefix5 h b c s := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact ⟨x, y, a, hxy, hya, hab, hbc, hxya, hyab, hc⟩

theorem true5_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b true)
    (hc : h a b c = true) : False := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact hn (Or.inl ⟨x, y, a, b, c, hxy, hya, hab, hbc, hxya, hyab, hc⟩)

theorem false6_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix5 h a b false)
    (hc : h a b c = false) : False := by
  rcases hp with ⟨x, y, z, hxy, hyz, hza, _, hxyz, hyza, hzab⟩
  exact hn (Or.inr (Or.inl
    ⟨x, y, z, a, b, c, hxy, hyz, hza, hab, hbc, hxyz, hyza, hzab, hc⟩))

theorem packet_no_alternation (x y z w : Bool)
    (hp : (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)) :
    (x = z → x = y) ∧ (x = w → x = y) ∧
    (x = w → x = z) ∧ (y = w → y = z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

end W40Coloring



namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

end W40Atoms

/- Combine this source with ColoringSemantics.lean and AtomEncoding.lean.
The standalone smoke artifact contains one Mathlib import and all three bodies. -/

namespace W40Rules

open W40Coloring W40Atoms

abbrev Unit := (W40Coloring.Point × W40Coloring.Point × W40Coloring.Point) × Bool
abbrev AtomClause := List (Atom × Bool)

def color (a b c : W40Coloring.Point) : Atom := .inl (a, b, c)
def auxiliary (tag : Fin 12) (a b : W40Coloring.Point) : Atom := .inr (tag, a, b)

def auxiliaryMeaning (h : Coloring) (tag : Fin 12) (a b : W40Coloring.Point) : Prop :=
  match tag.val with
  | 0 => End3 h a b false
  | 1 => End3 h a b true
  | 2 => End4 h a b false
  | 3 => End4 h a b true
  | 4 => End5 h a b false
  | 5 => End5 h a b true
  | 6 => Prefix3 h a b false
  | 7 => Prefix3 h a b true
  | 8 => Prefix4 h a b false
  | 9 => Prefix4 h a b true
  | 10 => Prefix5 h a b false
  | _ => Prefix5 h a b true

noncomputable def atomValue (h : Coloring) : Atom → Bool
  | .inl (a, b, c) => h a b c
  | .inr (tag, a, b) => by
      classical
      exact decide (auxiliaryMeaning h tag a b)

def UnitHolds (h : Coloring) (u : Unit) : Prop :=
  h u.1.1 u.1.2.1 u.1.2.2 = u.2

def UnitsHold (h : Coloring) (units : List Unit) : Prop :=
  ∀ u ∈ units, UnitHolds h u

def fixedUnits : List Unit :=
  [((6, 7, 8), false), ((7, 8, 9), false),
   ((5, 6, 7), true), ((8, 9, 10), true)]

theorem fixedUnits_hold {h : Coloring}
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) :
    UnitsHold h fixedUnits := by
  intro u hu
  simp only [fixedUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact h67
  · exact h78
  · exact hl
  · exact hr

theorem unitsHold_append {h : Coloring} {first second : List Unit}
    (hf : UnitsHold h first) (hs : UnitsHold h second) :
    UnitsHold h (first ++ second) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hf u hu
  · exact hs u hu

inductive Rule where
  | packet (a b c d : W40Coloring.Point) (slot : Fin 4) (bit : Bool)
  | noTrue5 (a b c d e : W40Coloring.Point)
  | noFalse6 (a b c d e f : W40Coloring.Point)
  | end3True (a x b : W40Coloring.Point)
  | end4True (a x y b : W40Coloring.Point)
  | end4False (a x y b : W40Coloring.Point)
  | end5False (a u v w b : W40Coloring.Point)
  | joined44 (a b : W40Coloring.Point)
  | joined35 (a b : W40Coloring.Point)
  | unit (a b c : W40Coloring.Point) (bit : Bool)
  deriving DecidableEq

/- Slots enumerate the increasing triples 012, 013, 023, 123 of a packet. -/
def packetTriple (a b c d : W40Coloring.Point) (slot : Fin 4) : Atom × Atom × Atom :=
  match slot.val with
  | 0 => (color a b c, color a b d, color a c d)
  | 1 => (color a b c, color a b d, color b c d)
  | 2 => (color a b c, color a c d, color b c d)
  | _ => (color a b d, color a c d, color b c d)

def Rule.clause : Rule → AtomClause
  | .packet a b c d slot bit =>
      let t := packetTriple a b c d slot
      [(t.1, !bit), (t.2.1, bit), (t.2.2, !bit)]
  | .noTrue5 a b c d e =>
      [(color a b c, false), (color b c d, false), (color c d e, false)]
  | .noFalse6 a b c d e f =>
      [(color a b c, true), (color b c d, true),
       (color c d e, true), (color d e f, true)]
  | .end3True a x b =>
      [(color a x b, false), (auxiliary 1 a b, true)]
  | .end4True a x y b =>
      [(color a x y, false), (color x y b, false), (auxiliary 3 a b, true)]
  | .end4False a x y b =>
      [(color a x y, true), (color x y b, true), (auxiliary 2 a b, true)]
  | .end5False a u v w b =>
      [(color a u v, true), (color u v w, true),
       (color v w b, true), (auxiliary 4 a b, true)]
  | .joined44 a b => [(auxiliary 3 a b, false), (auxiliary 2 a b, false)]
  | .joined35 a b => [(auxiliary 1 a b, false), (auxiliary 4 a b, false)]
  | .unit a b c bit => [(color a b c, bit)]

def Rule.Valid (units : List Unit) : Rule → Prop
  | .packet a b c d _ _ => a < b ∧ b < c ∧ c < d
  | .noTrue5 a b c d e => a < b ∧ b < c ∧ c < d ∧ d < e
  | .noFalse6 a b c d e f => a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f
  | .end3True a x b => a < x ∧ x < b
  | .end4True a x y b => a < x ∧ x < y ∧ y < b
  | .end4False a x y b => a < x ∧ x < y ∧ y < b
  | .end5False a u v w b => a < u ∧ u < v ∧ v < w ∧ w < b
  | .joined44 a b => a < b
  | .joined35 a b => a < b
  | .unit a b c bit => ((a, b, c), bit) ∈ units

instance instDecidableValid (units : List Unit) (r : Rule) : Decidable (Rule.Valid units r) := by
  cases r <;> dsimp [Rule.Valid] <;> infer_instance

theorem clause_of_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hm : (a, bit) ∈ clause) (hv : values a = bit) :
    W93Sem.clauseEval values clause = true := by
  apply List.any_eq_true.mpr
  exact ⟨(a, bit), hm, by simpa using hv⟩

theorem forced_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hn : W93Sem.clauseEval values clause ≠ true)
    (hm : (a, bit) ∈ clause) : values a = !bit := by
  have hne : values a ≠ bit := fun he => hn (clause_of_literal hm he)
  cases bit <;> cases he : values a <;> simp_all

theorem orientation_forced {h : Coloring} {clause : AtomClause}
    {a b c : W40Coloring.Point} {bit : Bool}
    (hn : W93Sem.clauseEval (atomValue h) clause ≠ true)
    (hm : (color a b c, bit) ∈ clause) : h a b c = !bit := by
  simpa [atomValue, color] using forced_literal hn hm

theorem noABA_clause_sound (values : Atom → Bool) (x y z : Atom) (bit : Bool)
    (hp : values x = values z → values x = values y) :
    W93Sem.clauseEval values [(x, !bit), (y, bit), (z, !bit)] = true := by
  cases hx : values x <;> cases hy : values y <;> cases hz : values z <;>
    cases bit <;> simp_all [W93Sem.clauseEval]

theorem packet_selected_noABA {h : Coloring} (hp : Packet h)
    {a b c d : W40Coloring.Point} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (slot : Fin 4) :
    let t := packetTriple a b c d slot
    atomValue h t.1 = atomValue h t.2.2 → atomValue h t.1 = atomValue h t.2.1 := by
  have hn := packet_no_alternation (h a b c) (h a b d) (h a c d) (h b c d)
    (hp a b c d hab hbc hcd)
  have allSlots : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hs := allSlots slot
  rcases hs with rfl | rfl | rfl | rfl
  · simpa [packetTriple, atomValue, color] using hn.1
  · simpa [packetTriple, atomValue, color] using hn.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.2

theorem clause_sound {h : Coloring} {units : List Unit} {r : Rule}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (hv : Rule.Valid units r) :
    W93Sem.clauseEval (atomValue h) r.clause = true := by
  classical
  cases r with
  | packet a b c d slot bit =>
      rcases hv with ⟨hab, hbc, hcd⟩
      exact noABA_clause_sound (atomValue h) _ _ _ bit
        (packet_selected_noABA hp hab hbc hcd slot)
  | noTrue5 a b c d e =>
      rcases hv with ⟨hab, hbc, hcd, hde⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      exact hn (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, habc, hbcd, hcde⟩)
  | noFalse6 a b c d e f =>
      rcases hv with ⟨hab, hbc, hcd, hde, hef⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hdef : h d e f = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      exact hn (Or.inr (Or.inl
        ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, habc, hbcd, hcde, hdef⟩))
  | end3True a x b =>
      rcases hv with ⟨hax, hxb⟩
      apply Classical.byContradiction
      intro hbad
      have haxb : h a x b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End3 h a b true := end3_intro hax hxb haxb
      apply hbad
      apply clause_of_literal (a := auxiliary 1 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4True a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b true := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 3 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4False a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b false := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 2 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end5False a u v w b =>
      rcases hv with ⟨hau, huv, hvw, hwb⟩
      apply Classical.byContradiction
      intro hbad
      have hauv : h a u v = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have huvw : h u v w = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hvwb : h v w b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End5 h a b false := end5_intro hau huv hvw hwb hauv huvw hvwb
      apply hbad
      apply clause_of_literal (a := auxiliary 4 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | joined44 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 3 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 2 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End4 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End4 h a b false := by
        exact of_decide_eq_true hright
      exact joined44_forbidden hn hl hr
  | joined35 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 1 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 4 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End3 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End5 h a b false := by
        exact of_decide_eq_true hright
      exact joined35_forbidden hn hl hr
  | unit a b c bit =>
      apply clause_of_literal (a := color a b c) (bit := bit)
      · simp [Rule.clause]
      · simpa [atomValue, color, UnitHolds] using hu ((a, b, c), bit) hv

end W40Rules


namespace W93Rup

abbrev Clause := List Nat

def Satisfied (p : Nat → Prop) (clause : Clause) : Prop :=
  ∃ l ∈ clause, p l

def Compatible (p : Nat → Prop) (mask : Nat) : Prop :=
  ∀ l, mask.testBit l = true → ¬ p l

def mark (mask l : Nat) : Nat := mask ||| 2 ^ l

theorem compatible_mark {p : Nat → Prop} {mask l : Nat}
    (hm : Compatible p mask) (hl : ¬ p l) : Compatible p (mark mask l) := by
  intro j hj
  by_cases h : l = j
  · subst j
    exact hl
  · apply hm j
    simpa [mark, Nat.testBit_two_pow, h] using hj

theorem compatible_seed {p : Nat → Prop} (xs : Clause) (mask : Nat)
    (hm : Compatible p mask) (hn : ∀ l ∈ xs, ¬ p l) :
    Compatible p (xs.foldl mark mask) := by
  induction xs generalizing mask with
  | nil => exact hm
  | cons x xs ih =>
    exact ih (mark mask x) (compatible_mark hm (hn x (by simp)))
      (fun l hl => hn l (by simp [hl]))

def run (db : Nat → Clause) (opp : Nat → Nat) (bound : Nat) (mask : Nat) :
    List Nat → Bool
  | [] => false
  | j :: js =>
    if j < bound then
      match (db j).filter (fun l => !(mask.testBit l)) with
      | [] => true
      | [v] => run db opp bound (mark mask (opp v)) js
      | _ => false
    else false

theorem run_conflict {p : Nat → Prop} {db : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {bound : Nat}
    (earlier : ∀ j, j < bound → Satisfied p (db j)) (hints : List Nat) (mask : Nat)
    (hm : Compatible p mask) (ok : run db opp bound mask hints = true) : False := by
  induction hints generalizing mask with
  | nil => simp [run] at ok
  | cons j js ih =>
    by_cases hj : j < bound
    · obtain ⟨l, hl, hp⟩ := earlier j hj
      have hfree : l ∈ (db j).filter (fun t => !(mask.testBit t)) := by
        apply List.mem_filter.mpr
        refine ⟨hl, ?_⟩
        cases hb : mask.testBit l with
        | false => rfl
        | true => exact False.elim (hm l hb hp)
      cases hs : (db j).filter (fun t => !(mask.testBit t)) with
      | nil => simp [hs] at hfree
      | cons x xs =>
        cases xs with
        | nil =>
          have he : l = x := by simpa [hs] using hfree
          subst l
          apply ih (mark mask (opp x)) (compatible_mark hm (hop x hp))
          simpa only [run, if_pos hj, hs] using ok
        | cons y ys => simp [run, hj, hs] at ok
    · simp [run, hj] at ok

theorem consequence {p : Nat → Prop} {db : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {bound : Nat}
    (earlier : ∀ j, j < bound → Satisfied p (db j)) (claim hints : Clause)
    (ok : run db opp bound (claim.foldl mark 0) hints = true) : Satisfied p claim := by
  apply Classical.byContradiction
  intro hn
  have none : ∀ l ∈ claim, ¬ p l := fun l hl hp => hn ⟨l, hl, hp⟩
  have zero : Compatible p 0 := by intro l h; simp at h
  exact run_conflict hop earlier hints _ (compatible_seed claim 0 zero none) ok

/-- An increasing row number makes an externally supplied proof trace acyclic. -/
theorem replay {p : Nat → Prop} {db hints : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {base last : Nat}
    (inputs : ∀ i, i < base → Satisfied p (db i))
    (checks : ∀ i, base ≤ i → i ≤ last →
      run db opp i ((db i).foldl mark 0) (hints i) = true) :
    ∀ i, i ≤ last → Satisfied p (db i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hb : i < base
    · exact inputs i hb
    · exact consequence hop (fun j hj => ih j hj (Nat.le_trans (Nat.le_of_lt hj) hi))
        (db i) (hints i) (checks i (Nat.le_of_not_lt hb) hi)

end W93Rup



namespace W129Proof

def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
def lit0 : Array Nat := #[0x2167355,0x859c92,0xda8a,0x85ae8a,0x216b72a,0x2140a,0x2177155,0x85cc0a,0x816d0a,0x85ed0a,0x2f5ca,0x2187655,0x860dca,0x81ae0a,0x26752,0x25686,0x869f52,0x868e86,0xe052,0x31406,0x86bc52,0x86ac06,0x277d2,0x822d06,0x86dfd2,0x86cd06,0x285c6,0x86fd92,0x86edc6,0x38606,0x870e06,0x21d7132,0x2b454,0xf01a,0x879c54,0x878c1a,0x2c7d4,0x3951a,0x87ad1a,0x87dd94,0x87cdda,0xedb34,0x3261a,0x837fc0,0x33502,0x885fc0,0x884d02,0x34580,0x2d5c2,0x887d80,0x886dc2,0x221f6a0,0x221ba22,0x3c602,0x2227b20,0x888e02,0x2237120,0x3d588,0x842dde,0x891d88,0xf9b28,0x844e1e,0x3f60c,0x898e0c,0x213f12e,0x227712e,0x89cc07ec,0x2157130,0x99b01,0x95724,0x22a7b01,0x22a3724,0x8a9ca81,0xe0281,0xc51a4,0x8abc281,0x22ab1a4,0x8abe281,0x8aaf04,0x8acc0be4,0xa1824,0x22bb824,0x22c3224,0x8b4c0ee4,0x8b4c14e4,0x2b42b9,0x3c1b6,0x22f35b6,0x8bec0bf6,0x22fb636,0xe9836,0xc9236,0x345e8d,0x2d6085,0x8cfde8d,0x3c4885,0x3f48bd,0x215703991,0x8ffe299,0x23ffe19,0x901f299,0x903f4dd,0x325295,0x904d295,0x24479b8,0xd1438,0x244f438,0x244f6b8,0x20efc38,0x2467538,0x3d509d,0x248f0859d,0x3e709d,0x24970899d,0x933fea5,0x84fd4dd,0x937d4dd,0x855d4a5,0x943d4a5,0xcd63c,0x95ff2ad,0x95fe6ad,0x2d417fc,0x960c17fc,0xf1dbc,0x258bdbc,0x3d74b1,0x3e64b1]
def lit1 : Array Nat := #[0x3241860b7,0xc9b20b7,0x97ec1ae0b3,0x855c1960c7,0x26afabe,0x845c1d7e,0x9adc1d7e,0x26b7b3e,0x26c733e,0x9b6c20e0db,0x84ac0d5,0x9bac0d5,0xcd320e7,0xcdba0e7,0x214f07981,0x855cc81,0x344c81,0x9f0c22e10b,0x84fc23610f,0x2813093d9,0x857c24611f,0x28a70999d,0x28a70a59d,0xa2bee9d,0x28af0a99d,0x28fb0a3dd,0xa3fc2b613f,0x9180,0x8a9d80,0x22a7520,0x8a9d485,0x22120,0x22af120,0x8abdc0,0x22ab109,0x26420,0x22bf420,0x8afd00,0xd83160,0xadda0,0x22d7da0,0x8b5d40,0xc8485,0x8bff285,0x8bec2fec,0x245085,0x8c1d085,0x2303d2c,0xb14ac,0x230b4ac,0x8c6c33ec,0x2572e1,0x8cdf2e1,0x233fc61,0x233fc69,0x8d0d289,0x8e9dee9,0x3176a5,0x8ffdc4,0x8ffc3c64,0xf1829,0x2407e24,0x24504,0x903d04,0x240fea4,0x240fea6,0x21ff1a4,0x24171a4,0x909d44,0x908d6a9,0x2543662,0x911c3662,0xe902,0xe0ce,0x913d02,0x912cce,0x913f06,0x341a2,0x3e6ce,0x24571a2,0x2457f22,0x914e8e,0x919d42,0x24635ae,0x919f82,0x891d10,0x923d10,0xb91b0,0x24976b0,0x929d50,0x24a7fb0,0x932ec8,0x933c4c66,0x89dd46,0x937d46,0x24df7a6,0x31556,0x943d56,0x250f836,0x943e0ad,0x95e32,0x95fc4272,0x3aeb2,0x961f12,0x258f632,0x258ff32,0xc9621ef,0xc96a1ef,0x260713191,0x227710591,0x985de91,0x2633103b1,0x9adda95,0x225fe15,0x9bae98,0x89df9a,0x3379a,0xcd7ba,0x9c5c507a,0x8a3c4574,0x31794,0x34794,0xd1834,0xd182237,0x27c372243,0x27f312bb5,0x317eb9,0x9fffeb9]
def lit2 : Array Nat := #[0x9ffc52624f,0x28a7135b5,0x8a5ecb5,0xa2becb5,0x28af149b5,0xa30c50e263,0x28fb143d9,0x20439,0x824bd,0xc9c2,0xa11a2,0x2846c1,0xd382,0x38239,0xb382,0x38a39,0x26022,0x3a222,0xf9c22,0x2427839,0xcd0a2,0x90cc65e2,0x3f5c8,0xfd19bc1,0x244f23d,0x912f88,0x95028,0x2453028,0x914c68e8,0x916f4c5,0x235783d,0x246783d,0x24630a8,0x8dbc8e,0x923c8e,0x8ddfce,0x2a8ae,0x249b545,0x928c2c1,0x92cf6c1,0xf1024,0xa9024,0xa9324,0xa933e,0x8e9e1c,0x23a30a4,0x937e1c,0x24db0a4,0x27459fe,0x940ede,0x2503b45,0x942c77f0,0x944c5bfe,0xad909,0x2b7289,0x2b728d,0x95ec66f2,0x2583183c9,0x258719d89,0xd1309,0x962c8c9,0x344a89,0x964f4dd,0x25ab1b3c9,0xd530d,0xaae8d,0x976d52,0x25db55d,0x97ac64f2,0x25f3db2,0xf1234,0xb1234,0xb1334,0xb1326,0x985c74631f,0x98ac75f4,0x9dc26,0x2633c26,0x98cec6,0x98fc77631f,0x990c64e6,0x264f1e591,0x9aed434b,0x9b4f6e5,0x9bac68e33b,0x9bacc95,0x9bfc6a633f,0x277495,0x2723b15,0x9f0c6ee36b,0x9fcd4373,0x9fcec373,0x28b31e3f1,0xa51c7776,0x29531e79d,0x29531f39d,0xa7ec7de3db,0x2447420,0xad420,0xadfa0,0x913d80,0x961d80,0x961c8960,0x915f40,0x34740,0x3448a60,0x245ff20,0x24679a0,0x259f9a0,0x967c8c60,0x96dc8f60,0x248f625,0x973c9178,0x2497d25,0xd5d25,0xd5249a5,0xd5249f5,0x927fca5,0x25f325ba1,0xa9eac,0x2c499ec,0x981d4f5,0x2c499fa,0x934c83ec,0x983c9a78,0x983c9a641f,0x24df9b8,0x985c9b78]
def lit3 : Array Nat := #[0x2617811,0x3c48423,0x98bf840f,0x98ce8413,0x98ce841b,0x214846417,0x3d6c417,0xf5b11,0x264b4a413,0x2687311,0x9a1cc43f,0x9a3d891,0x95f51,0x99c51,0x26b7c51,0x9b2c95e443,0x3e496e443,0x932f5e,0x225de,0x9bbc997a,0x225d8,0xa1aaa,0x26f73aa,0x904a,0xc19e,0x3144a,0x3160a,0x3160c,0x9bec82,0x3248f6a,0x3278a,0x9c4e5e,0x327847f,0x34aba,0x2348bf8,0x23698,0x2145a,0x3345a,0x336da,0x336cc,0x273b4b8,0x949c445f,0x275752c,0x276329bd5,0x988fe2,0x9e1c8f6c,0x9e1ccc,0x278f62c,0x9e2cabe2,0x9f0ccd9,0x27d7815,0x27d3259,0x3225d95,0x27e7e15,0x27eb27fd9,0x9fcc93e493,0x9fce8493,0x8525199,0x27ffb19,0xa00ca2e4ab,0x280b4a4b3,0x2867624a7,0x343ae,0xfd3ae,0xfd02e,0x3f40a1,0xa2be0e,0xa2bece,0xa2bec4,0x28cf821,0xa33d4a1,0x28e391d,0xa3cca9e4eb,0x2b784,0xa3fcc4,0xa3fcd2,0x28fb5bc,0x2907ba4,0x256fbb2,0x292fbb2,0xa4bcad72,0xa4fcae64ff,0x2947534,0xa51d485,0x294b29781,0xa54d281,0x295329b81,0xa5eca9e51b,0x2987305,0x2a3f2a5e1,0x2a3f2b1e1,0x2a47361,0xa9bd8ad,0x2a6f2b5ad,0xa9fcae655f,0x25cf439,0x26af439,0x25d7039,0x974deb5,0x26b7039,0x9accbae0,0x976f2b5,0x26bb2efb5,0x26bb2efc1,0xf92fbb5,0xf92fbed,0x26037a8,0x897a8,0x224c0e8,0x224c0e0,0x26f3ca8,0xf1d28,0x26fbd28,0xc5e2587,0x270b313ed,0x324c56587,0x8dca0,0x234c6e0,0x8d31bc1,0xcd31de9,0x272bea59b,0x990cb4e0,0x9cccb4e0,0x9cccc8e0,0x993f6bd,0x9cecc9e0,0x275b333c1,0x2763337c1]
def lit4 : Array Nat := #[0x9d8f05ab,0xb1925cb,0x2d4c365cf,0x80bbe5d3,0x20325d3,0x20325db,0x8531dc9,0x264f2f9c9,0xf59a5db,0xa0cf05f3,0xf99a5e3,0x287f34dcd,0x226c607,0x226c60f,0xa2ccc8e603,0xa2ecc9e603,0xa31cca662f,0xc13a60b,0xc13a61b,0xa36f060b,0xa3ecc5e613,0xc8d06617,0x236899,0x8da263f,0x913b6,0x295732599,0xd316,0xd3064b,0xa56ccaf6,0xa63cd1663f,0xa74ced1,0xa7eccee663,0xaa4cd3e693,0xb1426ab,0x20446af,0x20446c7,0x3b51a,0x80d7e6b3,0x8086b3,0x8086bb,0x272fd21,0x85d21,0x85621,0x21586c7,0x9d5f46bf,0x282fb26cf,0x3e4da,0x89379a5,0x89525,0x22546f7,0x28af125,0xa2bd88,0xa2cce6e6eb,0x9d0f86eb,0xa31eaa5,0xa33fc8,0xc1526f3,0xc152703,0xa36cece70b,0x9dcce0e2,0xa3acc2,0x2b782,0x32aa8,0x325a8,0x28fbc22,0x325bc,0x2907ca8,0x27afaa70f,0x314e37c,0x315dc,0xa4fcf7671f,0x23584,0x237c4,0x237c72f,0xa53ce664,0x244e6ea,0x294fb24,0x9152a,0xd0e7ea,0xa55cec64,0xd0ecea,0x254cc,0x254c733,0xa5ecefe73b,0xa60ce8ec,0xa64cf3e73b,0xa71dc747,0xa71dc74f,0x29d353e,0x29d3359,0x29e3bbe,0x29efca757,0x29ff3d1dd,0x2a2775d,0xa8fcf366,0x2a475a6,0xa9bf2e1,0x2a6f761,0xa9bdc78f,0xa00dab1,0x2813831,0x3d5ae9,0x283b869,0x28e3869,0x3e5aed,0xfd86d,0x323f181,0xcbe81,0x29073f581,0xa1ce07db,0x3151270,0x3151267ef,0xa4fd1367ef,0x28230a0,0xf5e20,0x91e20,0x24505e0,0xd101e0,0xd106e0,0x283b7a0,0x295b7a0,0xa5ad08e0,0x2578b9,0x95427b9,0x25509e803,0xa5ed0ae80b,0x3f5eb9,0xa60deb9]
def lit5 : Array Nat := #[0x2278803,0x227880b,0xa66d02e803,0x33505e823,0x33509fa,0x29e372823,0x8d6a82f,0x3479a,0xd1e35,0xd573a,0x3550efa,0x29ff439b9,0x2450a684f,0xc911e86b,0xc911e87b,0x2f5157e,0xa35d167e,0xa53d167e,0xa55d1b7e,0x2987028af,0xa79c0bd,0xa7be0bd,0x2352168df,0x2a278a8e7,0x2452168ef,0xdd028ef,0xa4be085,0xa9be085,0xa9be285,0x2a7749985,0xa9fd276907,0xe18a917,0x297f92947,0x29979294f,0xa6bd30697f,0x2a8b4db89,0x324df89,0x3853869a7,0xd139e9c3,0x2a4b503cd,0x2a63b29db,0xa9cd45e9e3,0xa83ea8d,0x2a9750d8d,0xcacd1,0x32b2a03,0xd146ea23,0x2a5752191,0x2a6752591,0xe1535dd,0x2aa7539dd,0xd14fea6b,0xaaed52ea8b,0xd155ea9b,0xd157eab3,0x8bcd42,0x8bed42,0x8c2d42,0x8c4d42,0x8cad42,0x8ccec2,0x8d0ec2,0x8d2ec2,0x8d8ec2,0x237b322,0x2383322,0x238b322,0x2393da2,0x23abda2,0x23b3e22,0x23c3e22,0x8f8c3262,0x900d80,0x902d80,0x904d80,0x906d80,0x90cd80,0x910dc0,0x912dc0,0x914dc0,0x916dc0,0x91cdc0,0x249b3a0,0x24ab3a0,0x24b33a0,0x932c3760,0x2503420,0x2513420,0x251b420,0x94cc3960,0x257b4a6,0x25934a6,0x25ab4a6,0x25dbea6,0x25f3ea6,0x980c3e66,0x2633526,0x2643526,0x264b526,0x26bbf28,0x26d3f28,0x26ebfa8,0x26fbfa8,0x27235a8,0x27335a8,0x273b5a8,0x9d8c4568,0x27c312195,0x27f312595,0xb512995,0x28eb139e5,0x81139e5,0xc9145e9,0x2973149e9,0x900e04,0x902e04,0x904e04,0x906e04,0x90ce04,0x910f04,0x912f04,0x914f04,0x916f04,0x249b624,0x24ab624,0x24b3624,0x932c5764,0x934c5764]
def lit6 : Array Nat := #[0x936c5768,0x2503ca8,0x2513ca8,0x251bca8,0x94ac5968,0x94cc5968,0x950c5a68,0x952c5a68,0x304c2,0x960cc2,0x314c2,0x96acc2,0x23642,0x97ae42,0x32642,0x2446062,0x25682,0x990e82,0x992e82,0x2663622,0x266b622,0x99ec6362,0xcd6ba,0x996ba,0x274677a,0xa1d3a,0x9dcc6a7a,0x2833da05b,0xa2cdcd5,0xa2edcd5,0x28eb1d1d5,0x38e206b,0x8debc,0xc9ebc,0x91f3c,0x95fbc,0x99ec847c,0xcd12a,0x9912a,0x274896a,0x9bec896a,0x367aa,0x2848b6a,0x9d8c8b6a,0x9dcc8c6a,0xc092608b,0x28b3265a5,0x28d3269a5,0x28db269a5,0x28eb26da5,0xe0a0609b,0x26cb824,0x99824,0x274b064,0x9becb064,0xd8b164,0x9cecb164,0xa18a4,0x27638a4,0x9dccb364,0x9e6cb464,0xc0ba7e,0x28331be,0x28431be,0xa12cbc7e,0xa1acbd7e,0x28bb220bb,0x382a0c3,0x344c760c3,0x27c3355a9,0x30359a9,0x284b361a9,0x286b365a9,0xa3acdf60e3,0x294bb59,0x38b59,0xd1395d9,0x294b82d,0x3882d,0x296b82d,0xd13fdad,0xab0d256143,0x304c0,0x962cc0,0x314c0,0x96acc0,0x970cc0,0x23640,0x97ae40,0x32640,0x2446060,0x25680,0x990e80,0x992e80,0x2663620,0x266b620,0x99ec6360,0xcd6ae,0x996ae,0x274676e,0xd8686e,0x9ccc686e,0xa1d2e,0x2763d2e,0x27c31b581,0x301b981,0xa0af681,0xa0cf681,0x288b1c581,0xa2cdcdd,0xa2edcdd,0x28d31cddd,0xa52f8e1,0xe38e1,0xd11dde1,0x327a85,0x247c85,0x988fc85,0x257e85,0x990fe85,0xcd12c,0x26cb12c,0x9912c,0x274896c,0x367ac,0x27337ac,0x274b7ac,0x2848b6c]
def lit7 : Array Nat := #[0x3448b61ab,0x27c324595,0x3024995,0x225695,0xc9695,0x28b3e65,0xdde65,0x8d26de5,0xe1621c3,0x34621c3,0x217c6,0x327c6,0x9bacb066,0xcd6a6,0x275b726,0xd1726,0x9e6cb466,0x302e999,0x224099,0xc8099,0xd52f199,0x375e9d,0xa34e09d,0xa38e09d,0x8d3099d,0x385d6,0xd1d6,0xa5add6,0x244c776,0xa64cc876,0xa7cccc6203,0x30359a1,0xca2a1,0xd5361a1,0x3642a1,0x234df621b,0xd26e9,0x91395e9,0x2993399e9,0xd2024b,0x244ff624b,0x29f312253,0xab0d256283,0x81ea2,0x25ebea2,0x25f3ea2,0xbdf22,0x261bf22,0x2623f22,0x2efa2,0x2643fa2,0x264bfa2,0x998c8362,0x99ac8362,0x99ec8462,0x9a4c8562,0x3148860,0x2148860,0x3248860,0x26eb520,0x26f3520,0x26fb520,0x2703520,0x3348a60,0x9ccc8a60,0x9cec8a60,0x9d6c8b60,0x3448b60,0x9dcc8c60,0x9dec8c60,0x9e0c8c60,0x9f0c9168,0xc09268,0x895a8,0x325a8,0x3549468,0x3649568,0xa22c9668,0xa2cf8a,0x3778a,0xa30f8a,0xa34c9a6a,0xa36c9a6a,0x2349b6a,0xa3ec9b6a,0x3858ed,0xd18ed,0x91285ed,0xa86ca662cb,0xaa4cac62db,0x317c4,0x217c4,0x327c4,0x9bacb064,0x9becb064,0xcd6a4,0x27336a4,0x273b6a4,0x275b724,0xd1724,0x9dccb364,0x9e0cb364,0x9e6cb464,0xc0ba6c,0x8902c,0x3202c,0x354bc6c,0xa14cbc6c,0x364bd6c,0xa22cbe6c,0x28b37b8,0xdd7b8,0x28d3838,0x28db838,0x234c278,0x385da,0xd1da,0xa5adda,0x244c77a,0xa64cc87a,0x29d332df1,0x29f3331f1,0x2a1b335f1,0xaa4cd26323,0x30359a5,0xca2a5,0x3642a5,0xa22e4a5]
def lit8 : Array Nat := #[0x296289,0xa9f09,0xd9f09,0xe8089,0xa3ec089,0x2ac2d,0x2cc2d,0x2e395ad,0xc0ead,0x3a4ea634b,0x249234b,0x2a16d,0x2c16d,0xbaaed,0xe9411f1,0x902f1,0xa86d0f1,0xa9cd3063bb,0x814463eb,0xcd2e58d,0x22a0d,0x214a8d,0x284a8d,0x284b2f18d,0xa5301b1,0xa9305b1,0xd9305b1,0x3a309b1,0x2a319f5,0x2c319f5,0x2e31df5,0xa92ccf6423,0x3360b5,0x22b35,0x284cb5,0xa12feb5,0x296291,0xa9f11,0xd9f11,0xe8091,0xa3ec091,0x2ac39,0x2cc39,0x2e395b9,0xc0eb9,0x249245b,0x3aa248b,0x2a13d,0x2c13d,0xe513d,0xbaabd,0x240a49b,0x26ba4e3,0x20c24f3,0x914503,0x98852b,0x814d6553,0xcd828,0x8ac8,0x85328,0xa1328,0x2843328,0x284bfa8,0x2853fa8,0xa1acd968,0xa22cda68,0xa58bc,0x28bb8bc,0x2a7dc,0x367dc,0x3a03c,0x28fb03c,0xab12,0xb312,0x39712,0xb8e572,0x303b2,0x29a33b2,0xa6ece772,0xe93a9f9,0x924f9,0x2a1b3b1f9,0x98f365a3,0x3aa25cb,0xa854,0xb054,0x39454,0x2eab4,0xc10074,0xa72d0374,0xe941195,0x90295,0xa86d095,0x990d65eb,0x26ba61b,0x20c262b,0x9a0643,0xa9ed3d665b,0x988663,0x81446673,0x814d6683,0x815666a3,0xea8c1,0xa3ce8c1,0xa856,0xb056,0x39456,0x2eab6,0xc10076,0x90299,0x990d66cb,0x811266db,0x26ba703,0x20c2713,0x2681d,0x81386743,0xa9ed3d6753,0x26249,0xaaed426763,0x8144676b,0x814d6783,0x815367a3,0x815667ab,0xc12cd,0x24527cb,0x26ba7db,0xaaad2367db,0x20c27e3]
def lit9 : Array Nat := #[0xa74d2870,0xedcb0,0xf1cb0,0x2a03cb0,0xa86d2a70,0xf5d30,0x2a2bd30,0xa8cd2c70,0x2a4b4b9e1,0x2a734c1e1,0x2a7b4c5e1,0xaa4d326803,0xaa8d336803,0x21536680b,0x99386813,0xa9cd3c6823,0xa9ed3d6823,0x2a93da82b,0x2aa3e282b,0x215426833,0x26ea83b,0x266285b,0x21551686b,0x26f2873,0x9ac883,0x26628fb,0x9ac923,0x9bae9,0x2662983,0x26f299b,0x9ac9ab,0x2154b69db,0x26629e3,0x85545ed,0x9bcf1,0x9aca0b,0x9aca53,0x9aca83,0x4a8a9c80,0x62f080,0x4cf080,0x4ef080,0x123ff080,0x1243f080,0x491ef480,0x492ef480,0x498ef480,0x1930480,0x49ef0480,0x49ff0480,0x12878b1c80,0x12938b3c80,0x12ab8b5c80,0x12af8b5c80,0x12b78b9c80,0x12bb8bbc80,0x7c45c0,0x4b1e45c0,0x19a45c0,0x4b6e45c0,0x12e78bfdc0,0x12eb8bfdc0,0x688c1dc0,0x13178c1dc0,0x131f8c3dc0,0x133b8c5dc0,0x1aa337120,0x14233f120,0x14a33f120,0x4e5e347120,0x15239f6a0,0x1023a76a0,0x15a3af6a0,0x7c5702,0x19a5702,0x4b7e5702,0x68903f02,0x132f907f02,0x1ab1502,0x4dcf1502,0x1426502,0x1b26502,0x14a6502,0x1397915d02,0x13ab917d02,0x1ba7502,0x4f1e7502,0x4f2e7502,0x13db91fd02,0x13df921d02,0x4fde48f1a2,0x4ffe4971a2,0x512e4bf1a2,0x513e4c71a2,0x54935e42,0x1032642,0x520f2642,0x148b939e42,0x5693de42,0x149f93fe42,0x14a3941c38e2,0x151394fc39e2,0x54de557fa2,0x54fe55ffa2,0x1543959c3be2,0x6a95fe8a,0x1383fa8a,0x6cfa8a,0x52fa8a,0x1bb368a,0x13db96de8a,0x15260f72a,0x40d172a,0x15a62f72a,0x14c398fc3fea,0x14e3995c3fea,0x13ff9adc42ec,0x549bdf4c,0x102874c,0x520e874c,0x15b674c,0x527e974c,0x14a39c9c44ec,0x14e39d1c44ec,0x54df7446ec,0x153f9e3c46ec,0x15439e7c47ec,0x409f5c48e027]
def lit10 : Array Nat := #[0x16a7e7123e9,0x527e7ef123e9,0x136112fe9,0x190913399,0x12a8df13799,0x4ce13b99,0x54eee13b99,0x5090f13f99,0x12ae451e037,0x136852e037,0x147053e03f,0x12e7901d44,0x4c5ff544,0x136f911c44,0x701444,0x1633444,0x6a917c44,0x1baa444,0x4fce48f1a4,0x4fde48f1a4,0x1c24a71a4,0x512e4bf1a4,0x5c4584,0x520e4584,0x53fe52ff24,0x4c557924,0x56da9e,0x136fda9e,0x1373da9e,0x1c161e9e,0x58963e9e,0x6e967e9e,0x72983c60fe,0x5d819fc1,0x16a71719fc1,0x5ed51a7c1,0x13591abc1,0x14707ee077,0x4d6f6845,0x70587845,0x1aa597845,0x72983fec5,0x729bdc281,0x1760281,0x5a9c5c281,0x6546681,0x74c6681,0x4d65481,0x54ff75481,0x1d1ffc92e08f,0x19092679d,0x544e8e726b9d,0x133889d,0x153bb889d,0x5090f2739d,0x5ec8a0e09f,0x12ae4a0e09f,0x1470a8e0a7,0x709b1ec0af,0x4d64b3e0af,0x1d1ffcbae0b7,0x14cfa01cbae0b7,0x6424c0e0bf,0x12ae4c6e0c7,0x1470cfe0cf,0x14839f5d6a1,0x5a9f9d6a1,0x747ff35ba1,0x53fe82f35fa1,0x1361363a1,0x1909377ed,0x54ae8f7c6d,0x4cec6d,0x5eca8a5,0x12ae68a5,0x1513a57e8a5,0x13698a5,0x5099739ba5,0x1427dcebe0f7,0x1470eee0ff,0x1338fae10f,0x147109e11f,0x5ec84f1,0x12ae44f1,0x4da457f1,0x1427dd1ae137,0x14711de13f,0x1b4140,0x12c3c140,0x12c7c140,0x12cfc140,0x12dbc140,0x12dfc140,0x12eb901d40,0x4c2ff540,0x1343909d40,0x56911c40,0x1373911c40,0x701440,0x4e2e1440,0x4e3e1440,0x1633440,0x6a917c40,0x1b2a440,0x1baa440,0x13d391bc40,0x13db91fc40,0x4fde48f1a0,0x512e4bf1a0,0x44933d80,0x72935d80,0x5c4580,0x520e4580,0x148b939d80,0x149393bd80,0x5a93dd80,0x149f93fd80,0x64507ea0,0x7450fea0,0x531e50fea0,0x17a527f20,0x53fe52ff20,0x78547920,0x4c557920,0x54fe55f920,0x14159c5be0,0x56da816f,0x1373da816f]
def lit11 : Array Nat := #[0x1325682,0x1625682,0x4e3e5682,0x13a3963e82,0x13ab965e82,0x1cb5682,0x4f1f5682,0x13db96de82,0x13f7973c5fe2,0x40a9922,0x1759922,0x78d9922,0x13a62f922,0x1618dc61e2,0x4d7461e2,0x19197c62e2,0x7e999c62e2,0x13f79abc66f8,0x102b467f8,0x5c6467f8,0x13ac467f8,0x598468f8,0x449dbc69f8,0x51946af8,0x17691b7b9,0x78e91b7b9,0x13a7e71b7b9,0x13351bbb9,0x5961cba1,0x44ed1cfa1,0x54ae8f71d3a1,0x50e1d3a1,0x153ff11d3a1,0x10be476e18f,0x141877e18f,0x54347ee19f,0x135795fe00,0x137395fe00,0x1325600,0x1625600,0x4e3e5600,0x1397963e00,0x13ab965e00,0x1cb5600,0x4f1f5600,0x13db96de00,0x40a99a0,0x17599a0,0x522e61f9a0,0x13a62f9a0,0x1618dc82e0,0x4d7482e0,0x19197c83e0,0x141a1c84e0,0x14179afc88e4,0x102b7c4,0x5c67c4,0x1e267c4,0x148f9c1fc4,0x14939c3fc4,0x13ac7c4,0x526ec7c4,0x1661a24,0x4c72fa24,0x533e737a24,0x538e747a24,0x191d5c8be4,0x449dbc8be4,0x15179dbc8be4,0x51948ce4,0x153f9e3c8ce4,0x1769247bd,0x13a7e7247bd,0x133524bbd,0x538e81724bbd,0x165899fa,0x64049afa,0x42a37c9afa,0x113b49afa,0x46a3bc9bfa,0x14389bfa,0x55d49cfa,0x64c283c1,0x53dec283c1,0x42f9283c1,0x506287c1,0x5434a8e1d7,0x4cd4bae1ef,0x14cfa01cbae1ef,0x7ea0bcbbe1ef,0x59630391,0x6405491,0x42a37d491,0x113b5491,0x143ac91,0x157530f91,0x506ba1ff,0x54ee6ba1ff,0x5434cfe20f,0x4cd4d6e217,0x14e3a05cd6e217,0x7ea0bcd7e217,0x1658ddfc,0x19015bc,0x10a8df5bc,0x44ed5bc,0x50e33c,0x55d4e0fc,0x154fa45ce0fc,0x19330c5,0x10be70c5,0x506397c5,0x5499739bc5,0x1527dcebe22f,0x5434eee237,0x50ed2247,0x55d4fbe247,0x5066a24f,0x15265d00e24f,0x543509e25f,0x64cb25,0x1fa94fb25,0x42f9b25,0x11295fb25,0x506457a5,0x1527dd1ae26f,0x54351de277,0x149b9f9c91e2b7]
def lit12 : Array Nat := #[0x130242bf,0x1240a8e2d7,0x14d7a03d4e5,0x15209d6e5,0x1620dd6e5,0x4c062307,0x59e72347,0x16780397,0x13f7f1422,0x5ed9422,0x141ff5422,0x142ff9422,0x510e6d7422,0x103a82,0x1822682,0x11ad682,0x520ed682,0x148b9c1e82,0x14979c5e82,0x149b9c5e82,0x149f9c7e82,0x13394a2,0x1b7d4a2,0x533e7374a2,0x535e73f4a2,0x538e7474a2,0x54757a22,0x19a75fa22,0x58767a22,0x13276fa22,0x50787d22,0x54fe78fd22,0x148b9f7cb9f8,0x1b3d538,0x533e807538,0x538e817538,0x548275b8,0x19a82f5b8,0x588375b8,0x14217cbcf8,0x4c063a,0x1541aba,0x588dfaba,0x1328e7aba,0x545e8e7aba,0x70a3dcc2fa,0x5034c2fa,0x154fa45cc3fa,0x151b69d,0x167b69d,0x4ca57f69d,0x51631f9d,0x12453239d,0x4854cce41f,0x1240cfe427,0x11b77881,0x6cf6c81,0x14e3a05ec81,0x15209fa81,0x14217fc81,0x4886f36781,0x1301dc,0x154113c,0x64c113c,0x588df13c,0x1328e713c,0x1c28f76bc,0x140d6bc,0x12243ce0fc,0x1519c85,0x6499c85,0x1679c85,0x70a5ffe85,0x145be85,0x124539b85,0x4854ebe45f,0x1240eee467,0x140dba48f,0x12243cfbe48f,0x5167a497,0x124109e4a7,0x151812,0x649812,0x19a4412,0x540e4412,0x167812,0x4ca57c12,0x145915f2,0x491516f2,0x154fa67d16f2,0x48551ae4d7,0x12411de4df,0x1301d4,0x4903bbe9,0x1245403a9,0x546031,0x1926031,0x59e031,0x5036ef1,0x1459ed9,0x1215417f5,0x490427f9,0x15180e,0x64980e,0x19a440e,0x540e440e,0x16780e,0x4ca57c0e,0x145915ee,0x491516ee,0x121546b89,0x490477b5,0x490477dd,0x70a77cc0,0x1428c0,0x1215220,0x154fcd220,0x12412ee8af,0x4904ebc1,0x5806d6b,0x5da6acb,0x559e01b,0x559e083,0xb5bc35600b,0xb01c5ee04f,0x176b8bdc2de007,0x176b8854e047,0x5816d73]
def lit13 : Array Nat := #[0x5db6ad3,0x1fa023,0x1fa08b,0x1fa0db,0xbd0bdc1,0xe82fe2,0xbd0d9c5,0xe83dfe,0xbd109c9,0x3a3aa,0x3a42c,0x3a4b8,0xbd221d9,0xe8281,0x181d222,0x18212a2,0x60337322,0x609434f2,0x1825c2a,0x60447caa,0x1805d2c,0x1805db8,0x5826d7b,0x5dc6adb,0x5ad1,0x16a093,0x16a0e3,0x16a10b,0x3c0c1c1,0xb830e2,0x3c0ddc5,0xb837f2,0x3c10dc9,0x3c15d8d,0xb857ea,0xb860ec,0x2e19fd5,0xf081607b,0x3c225d9,0xb9481,0x2e2e7dd,0x2ef20df,0x4c2bf222,0x4c3072a2,0x4c33f322,0x130dbc2fe2,0x4ca43cfe,0x137910bcd,0x4c40fc2a,0x4c44fcaa,0x4c48f3aa,0x1329d2c,0x4c5cf42c,0x1329db8,0x4de4281,0x5836d83,0x5dd6ae3,0x172033,0x17209b,0x1720eb,0x17212b,0x240c5c1,0xa031e2,0x240e1c5,0x903f6013,0xa03ffe,0x24111c9,0x28113cd,0x24131d1,0x241618d,0xa058ea,0x9061604b,0xa061ec,0x90686053,0x281a3d5,0xa06ee05f,0x9082607b,0x28e38,0x24229d9,0x28ea087,0x90996093,0x90b160ab,0xa1681,0xa18dd,0x28120df,0x90dd60e3,0x402c7222,0x4030f2a2,0x40347322,0x41c434f2,0x41d435f2,0x10125c36f2,0x40b43cfe,0x40c43dfe,0x100910bcd,0x1071c2a,0x1075caa,0x404973aa,0x102dd2c,0x103142c,0x100919bd5,0x102ddb8,0x10314b8,0x402488e087,0x4024281,0x5846d8b,0x2d8f1658d,0x2c272efdd,0x5856d93,0x5de6aeb,0x6803b,0x68073,0x680a3,0x680cb,0x680fb,0x6811b,0x6813b,0x2d97139d1,0x2d971698d,0xb0bcc7e0c7,0xb0bcffe117,0x6c2d7222,0x6c31f2a2,0x6c357322,0x1b0e9c30e2,0x1b0efc31e2,0x1b119c35f2,0x1b129c36f2]
def lit14 : Array Nat := #[0x404df0dff9,0x4050f0e3f9,0x10650fbfd,0x10690fffd,0x407443e01f,0x408444e01f,0x409449e027,0x40467230,0x10137c57f0,0x10143c58f0,0x10149c59f0,0x418758,0x419460f8,0x41a461f8,0x10197c62f8,0x101d19fad,0x10211a3ad,0x1061934,0x405e79b4,0x419481f4,0x1069a34,0x101d227b1,0x4086ab1,0x4075722fb1,0x1025b208f,0x40a4a0e09f,0x4074b0fe,0x10212be,0x101d5cb2fe,0x1025320b7,0x40a4c6e0c7,0x409780df,0x10233cdee0e7,0x40a4e4e0ef,0x40a514e12f,0x5866d9b,0xb67ca860a3,0xb0dce6e0ef,0x5df6af3,0x1da0d3,0x1da103,0x1da123,0x4c47f230,0x1313dc57f0,0x13155c5af0,0x1316df58,0x4c7871abad,0x4c5b7934,0x131a1c84f4,0x4c787c3e,0x1320fcd7e0df,0x13267d00e117,0x5876da3,0x5e06afb,0x55fe1b3,0x55fe213,0x2c3f8ac,0x2da722189,0x1783cd82a,0x5e0f774c,0x5886dab,0x5e16b03,0x78b9,0x78bd,0x1e2243,0xb11c60ec,0x2c471b7b5,0xb6bc8161a3,0x2daf22589,0x6440f82a,0x6444f22a,0x19123c56ea,0x19161f4c,0x645cf8ac,0x646af19b81,0x191abee8d,0x5896db3,0x5e26b0b,0x1ea1c3,0x1ea223,0x1ea263,0x8858ea,0x9061616b,0x8861ec,0x90686173,0x221a381,0x221bbb5,0x90726183,0x908261a3,0x8a885,0x2422989,0x22aa1af,0x22b21b7,0x24265b9,0x90b161e3,0x88a8d,0x22321ef,0x90c061f3,0x8b8217,0x24375bd,0x90f86243,0x145182a,0x145522a,0x516456ea,0x50574c,0x14198ac,0x51c19b81,0x5056485,0x5066685,0x147088e1af,0x1472e8d,0x58a6dbb,0x5e36b13,0x562e26b,0xb859ea,0xb862ec,0x2e1a781,0x2e1bfb5,0x2e20f85,0x3622d89,0xb893e1b7,0x36269b9,0xd8a061c3,0xd8b261e3,0x2e2cb8d,0xb8bbe1ef,0xd8d76213,0x36379bd]
def lit15 : Array Nat := #[0xb6fce46223,0xb6fcfe624b,0x5e3e5df326,0x178f965c7fea,0x58b6dc3,0x5e46b1b,0x52d9,0x14a20b,0x52dd,0x52e5,0x2c1d3ad,0x2c1df89,0x2c1ebd5,0xf88c61ab,0xf89b61bb,0x2c287b5,0xf8c261f3,0xb208d,0xf8df621b,0xb0e91,0xf8fa6243,0xb2c24f,0x2ca2257,0x40427d28,0x10119c55e8,0x404a7e28,0x404dff28,0x4050ffa8,0x10149c59e8,0x4059f2a6,0x405e7326,0x10185c60e6,0x410461e6,0x10197c62e6,0x101b1c66f0,0x101bfc67f0,0x407468f0,0x413469f0,0x407d71b785,0x4161bb85,0x10511bf85,0x10211cfad,0x4181db89,0x10167c7fea,0x10185c81ea,0x410482ea,0x10197c83ea,0x40748af2,0x41348bf2,0x41624bb1,0x105124fb1,0x40849ae1bf,0x418283b5,0x101bfcb0f4,0x101d7b4,0x4134b2f4,0x1058bae1ef,0x4084c1e1f7,0x41831b8d,0x105a2b9,0x4084dee21f,0x41839391,0x418453e1,0x58c6dcb,0x5e56b23,0x1521db,0x15223b,0x15227b,0x15229b,0x9064e6,0x906bf0,0x241c385,0x241e389,0x241efd5,0x9085ea,0x24257b1,0xb8a561cb,0x90a5e1cf,0x2e2a1d9,0x90b4f4,0x243238d,0x24367b9,0x92491,0x90ebe22f,0x2e3b9dd,0xb909625b,0xb9166263,0x2e475e5,0xb929628b,0xb92e6293,0x444e7f28,0x44517fa8,0x11187c60e6,0x11191c61e6,0x11199c62e6,0x448d71cfad,0x45a1db89,0x11187c81ea,0x11199c83ea,0x111b3c88f2,0x45248af2,0x111d7c8bf2,0x45a283b5,0x11497b4,0x45a31b8d,0x4482f35fb9,0x45a39391,0x45a453e1,0x58d6dd3,0x5e66b2b,0x1597f5,0x2dd7225ed,0x2c6f2e799,0x5e6e6af2bf95,0x58e6ddb,0x5e76b33,0x566e2c3,0x3c20be9,0x81229ed,0x3c24bf1,0x81265f5,0xf1e95,0x3c2eb99,0x204c06303,0x3c8a337,0x204dd633b,0x204f8636b,0x179fc52bf95]
def lit16 : Array Nat := #[0x58f6de3,0xe08b7a,0x38281e1,0x234b2ea,0x234bbee,0x234c1fc,0x38319ed,0x234d7fe,0x38391a1,0x383f9a5,0x5906deb,0x5e86b3b,0x6c99,0x6cfd,0x6cb1,0x32211dd,0xc88c7a,0xc89462b3,0x3226d95,0xb0b3ea,0xb0c7f0,0x2c32ff1,0x3237d9d,0xb2481,0x2c3abf9,0xc8fa636b,0xb04a9,0xb2685,0x2ca39,0x131b1cafea,0x4c6ff7aa,0x4d24b1ea,0x131d5cb2ea,0x130982e,0x4d34bbee,0x13233cc1fc,0x4d48b0,0x4c24d6fe,0x4c8cf37bf5,0x4d439381,0x4d4453ad,0x5916df3,0x5e96b43,0x568e2db,0x568e3f3,0x888d7a,0x2227195,0x22289e1,0x22295e5,0x90a5e2cf,0x222a199,0x90b4ea,0x90bdee,0x2230de9,0x90c3fc,0x90c8f0,0x24333f1,0x88cf631b,0x90d9fe,0x223819d,0x22399a1,0x2439b81,0x243aff9,0x223b9fd,0x88fb636b,0x90fbe36f,0x22401a5,0x24403a9,0x2441785,0x89166393,0x2445bad,0x891a639b,0x22475b1,0x224a5b5,0x928b9,0x892e63bb,0x1227077aa,0x12280782e,0x48d18b0,0x48d1453ad,0x5926dfb,0xb25d0de387,0x2dff4a9b5,0x5936e03,0x5ea6b4b,0x569e2e3,0x569e3ab,0x2021ddd,0x808f7a,0x2027995,0x2029de5,0x202a999,0x80b662f3,0x20315e9,0x20329ed,0x80ce6313,0xd8d4e32f,0x80db6333,0x203899d,0x203a1a1,0x80ed634b,0x80f4635b,0xd8f5e367,0xd8fce36f,0x20409a5,0x3641f85,0x810e6383,0xd910e38f,0x81186393,0x811c639b,0x2047db1,0x204adb5,0x813063bb,0x813363c3,0x813c63d3,0x507177aa,0x5081782e,0x1423fcc2fc,0x5095f8b0,0x5154c7f0,0x14205cd6fe,0x5156481,0x51544a9,0x14279e685,0x509e7a39,0x5eb6b53,0x56ae2eb,0x5ebe92f38bf5]
def lit17 : Array Nat := #[0x19271ce8e347,0x19289cede34f,0x19271d02e377,0x19289d1ce39f,0x1929bd1fe3a7,0x1929bd30e3bf,0x5946e0b,0x5ec6b5b,0x15afad,0x2ca76a2,0x2ca77ac,0xb83cdd76,0xb83cf878,0x5ece6b70a2,0x5956e13,0x5ed6b63,0x56cfe,0xd9722,0xd982c,0xd98b4,0x254de76,0x953919d,0x254f978,0x953f9a5,0x5ede6bf0a2,0x5966e1b,0x5ee6b6b,0x68f1,0x68a1,0x6881,0xc0b3e2,0xc0bcec,0xc0c7f4,0x3032fed,0xb87cdf76,0xc0e5fa,0xb87cfa78,0xc24a9,0x309bc,0x3012507,0x546c70a2,0x5472f6a2,0x54757722,0x15497ac,0x154d82c,0x548cf307e9,0x15098b4,0x154935b99,0x154d35f99,0x5424e4fa,0x1509453b1,0x5976e23,0x5ef6b73,0x1aa46b,0x1aa4e3,0x1aa543,0xa0b4e2,0xa0bdec,0x2030de5,0xa0c8f4,0x28333ed,0x2033df1,0x2836799,0x80e076,0x203999d,0xa0e6fa,0x203adf5,0xa0ebe45f,0x203b9a1,0x80fb78,0x20401a5,0x28403a9,0xa105fc,0x20425f9,0x20459ad,0x2845bb1,0x811a7e,0x2047581,0x81296503,0x281a507,0x812e650b,0x813a6523,0x4c6cf0a2,0x131c1cb0e2,0x4c7376a2,0x4c75f722,0x131f7cb9ec,0x4c8077ac,0x4c82f82c,0x4c8d7307e9,0x130d8b4,0x13235cdee44f,0x4c34e4fa,0x130d453b1,0x5986e2b,0x37506fc,0xdd437fd,0x3851b7e,0xe147981,0x37532e517,0x3853b6523,0x5996e33,0x5f06b7b,0x12247b,0x1224bb,0x1224f3,0x122553,0xb8b6e2,0xb8bfec,0x24315e5,0x90ca6413,0xb8d4e437,0x90e276,0x243a19d,0x243b5f5,0x243c1a1,0xb8f5e477,0x90fc78,0xb8fce48f,0x24409a5,0x2e40ba9,0xb907fc,0x2442df9,0x2e43bfd,0xb910e4b7,0x24461ad,0x911c7e,0x2447d81]
def lit18 : Array Nat := #[0xb92264e3,0xb92b6503,0xb930650b,0xb9336513,0xa52251f,0xb93c6523,0xb93f652b,0x297852f,0xa532537,0x294c567,0x406df924,0x101c5cb0e4,0x101d1cb1e4,0x4174b2e4,0x101e1cb3e4,0x101e9cb4e4,0x101ebcb5e4,0x101f9cb9e8,0x1061a28,0x4083f128,0x41a4bce8,0x1021dcbde8,0x10221cbee8,0x1071307ad,0x41830bad,0x100db32,0x1068c7f2,0x41f4c8f2,0x4044c9f2,0x409e732fb1,0x41c333b1,0x4184d6ea,0x1020fcd7ea,0x41a4d8ea,0x10221cdaea,0x41837fb5,0x40927387b5,0x4034e4f4,0x1068e5f4,0x41f4e6f4,0x4044e7f4,0x10279ceaf6,0x1070ebf6,0x4064ecf6,0x1018f3e46f,0x1060fae48f,0x41a3ffb9,0x107d403b9,0x41cca49f,0x406506e49f,0x10190de4af,0x40376bd,0x101145fbd,0x101921e4e7,0x10279fa85,0x1073c85,0x10194ab85,0x101932e517,0x10193ee52f,0x40651fc5,0x5f16b83,0x7c483,0x7c4c3,0x7c4fb,0x7c55b,0x7c56b,0x111edcb6e4,0x4492f317ad,0x4454caf2,0x111d33bb1,0x11207cd6ea,0x11225cdbea,0x4492f38bb5,0x4454e8f4,0x111dbb6,0x4484f0e467,0x44570b9,0x1121d24a7,0x1115463bd,0x111de24d7,0x44a5f47bc1,0x1121c41,0x112a7d22e4e7,0x4474685,0x4487450f,0x44a8f51fc5,0x59a6e3b,0x5f26b8b,0x571e573,0xb35cb8e4,0xb8fd58656b,0x102a2fbb6,0x102a2fe24d7,0x102a77c41,0x40a9df450f,0x102a9751fc5,0x59b6e43,0x5f36b93,0x15cbcd,0xb91cdf6583,0xa93ffd1,0xa941389,0x2a519e60f,0x2a7ad9,0x5f3fd76d5,0x59c6e4b,0x5f46b9b,0x573e67b,0x2c367c9,0xc0e06583,0xc0e6658b,0xc0eb6593,0xb0ebe597,0x303b9cd,0x2c403d1,0xb3289,0x2c45bd5,0xc11a660b,0xc11d6613,0xb3cd9,0x17d3e535fc9,0x5f4fe76d5,0x59d6e53,0xb95cec6593,0x2e573bdcd,0x2cef41b89,0xb3bd0de5ef,0xb95d1b660b]
def lit19 : Array Nat := #[0xcd479dd,0xcd4a9e5,0x2cef72e,0xcd4bde9,0xb3bc2f1,0x59e6e5b,0x5f56ba3,0x17a5b3,0x5ee1,0x5efd,0x80e26583,0x80e8658b,0x80ed6593,0x90ede597,0x203c1d1,0x80f465a3,0x90f5e5af,0x80fc65cb,0x90fce5cf,0x810265d3,0x2440b95,0x9107fe,0x810b65e3,0x910be5e7,0x810e65eb,0x24443d5,0x81186603,0x811c660b,0x2047ddd,0x8122661b,0x9124e627,0x204ade5,0x930e,0x204c1e9,0x24d6d,0x81336643,0x241264f,0x813c665b,0x813f6663,0x24975,0x24a79,0x910697,0x45a3ff95,0x4499f40395,0x443504fe,0x45253e,0x4545be,0x448625ef,0x1161ad9,0x110945fd9,0x112121e61f,0x443528ee,0x45202e,0x45472e,0x11202f1,0x4484fbf5,0x112147e67f,0x59f6e63,0x5f66bab,0x575e5bb,0x2e673c5d1,0xb3fd25e62f,0xb3fd38e657,0x48a89d1ce60f,0x48a9bd1fe617,0x48a89f0e,0x122a6fd6d,0x5a06e6b,0x2d07447d5,0x2e6f499e1,0x2d0750ff9,0x2e6f539fd,0x5a16e73,0x5f76bb3,0x576e773,0x31500e6b7,0xc5530,0x2e77475a1,0xc5036,0x2e774b9a5,0x5f7e05a9d,0x5a26e7b,0xc95b0,0x325899,0xf11b66f3,0x3c479a1,0xf12a6723,0x3c4bda5,0xc90a737,0xf13b6753,0x5a36e83,0x5f86bbb,0x1826db,0x182713,0x182783,0xa8fc66ab,0xb107f0,0xa90b66c3,0x2c43b99,0xb110e6d7,0xa91866eb,0xa91c66f3,0x2a47da1,0xa9226703,0xa92b6723,0xb316,0x2a4c1a5,0xb3472f,0xa9336733,0x2c1273f,0xa93c6753,0xa93f675b,0xb2475f,0xb28767,0xb1079f,0x1368ffe6b7,0x4c3504f0,0x4d2530,0x4d45b0,0x1321899,0x1361a9d,0x130945f9d,0x132121e707,0x4c3528f6,0x4d2036,0x4d4736,0x4c80a737,0x13213ee75f]
def lit20 : Array Nat := #[0x5f8ee13d,0x5a46e8b,0x5f96bc3,0x1126e3,0x44e1,0x11278b,0x44ed,0x95e26ab,0x2550c66c3,0x958a6fb,0x25531672b,0x8d9a747,0x8da65,0x8d569,0x236c7a7,0x413502e6b7,0x10510be6c7,0x4096742d,0x409b745fad,0x104d463ad,0x1051473dd,0x40a5f47bb1,0x41447fb1,0x105922e707,0x409ef4a3b5,0x10514afb5,0x4149272f,0x40a639,0x4164cfb9,0x102a475f,0x40a13d,0x5a56e93,0x5fa6bcb,0x579e793,0x579e7bb,0x2e9749de1,0x384b7b5,0x380a767,0xe14ce77f,0xe2ae5,0x38269,0x2e9786d,0x142a2f473dd,0x50d547fb1,0x1424639,0x142413d,0x5a66e9b,0x2e9f4a9f5,0xb4dc5a,0x5a76ea3,0x5fb6bd3,0x57ae7e3,0x2651f67d3,0x994adf5,0x2653067fb,0x2653c6823,0xb4fd41e837,0x2d3f779,0x17efba482f,0x17efb85a,0x5fc6bdb,0x15eff1,0x5fcf4927ff,0x17f3a85a,0x5a86eab,0x5fd6be3,0x57ce89b,0x2d47279,0xbabe0893,0x17f7905a,0x5fe6beb,0x57de8fb,0x57de913,0x52a7fd29e8,0x14aa0f028,0x52b99c,0x52ba5e,0x5ff6bf3,0x15fbc5,0x57ee92b,0x1327bd28e8,0x4ca17028,0x4d452be8,0x4ca5f4bffd,0x13299c,0x135933fc,0x132a5e,0x13593ffe,0x4ca141,0x5a96eb3,0x6006bfb,0x57fe933,0x57fe93b,0x2452de8,0x24540fe,0x910a8df,0x91527c1,0x2754c68f3,0x9d53dc5,0x27552690b,0x276092b,0x5485028,0x153564fd,0x54919c,0x1524141,0x5aa6ebb,0xb55c281,0xb55c8c,0xbafe09c3,0x5ab6ec3,0x3654e69e3,0x3654f69eb,0xb57c92,0x3660a23,0x5ac6ecb,0xb59c82,0xbb3e0a6b,0x27c7,0x28a3,0x27cf,0x27f7,0x23fb,0x2a3b,0x28cb,0x2163,0x2ab7,0x2ac7,0x28ab]
def lit21 : Array Nat := #[0x2abf,0x26a3,0x27ab,0x2883,0x2923,0x29ab,0x2a0b,0x2a53,0x2a83,0x2a43,0x29d7,0x2977,0x2943,0x29df,0x2a5b,0x4cc6aa9e21ae5,0x266356c828d4f30b5,0x220293018936bc9,0x3a100cc52603136,0x1d0a680cca2c6ad9051a9e61,0x4d54a1e5d3,0x4cc44993abc9,0xe8c95882bcc062bb,0x998b546bbdfce4e4df,0x266355abdfc9e6727,0x1331aa50f4352c5c9,0x1d192b1aa50f057e1,0x26a2087405dd26fa0dde393,0x982dfe4817651bea,0x1d08066584a2ed82e44f,0x9956222d7233a3281,0x11239858fb72911cebe50f,0x996aa8916ee8126fbd3cbde8,0x13500f6403,0x132d55122d8b0e88,0x42df6546205f9,0x998b55448b62c3b34,0xea014cc5aaa2507,0x303315a6844ee6403,0x3c269f122597bdf7e8,0x606043a9af9269d925ba2ddc6f75d0f4,0x820662d419f0d7fa69244ce8,0x10218198b546bf2ba68d87,0x4dc6ba6924bbe8,0x40860662d51afda95d34,0x4dcd2f77133b2fca568,0x4cb70462c940bfc82fc,0x207265b82234b1638192817fe1,0x178bc861e2a7,0xc0c2a7043966c3eed556496e8b74c998deeb8ddd0f4,0x82067125c807419df9,0x82067197db8e4d4403d34,0x40eda04c27e,0x285e81fd52,0x40e7dbedf01,0x130a9cc9addf6e21f163ed78b81,0x1a305ed2,0x22040804c0626dd7c587,0xb05968257dd4fbc9,0x3a23008b2d2a09ae4afba35732727a29f7,0x74944f8e4e94f,0xe8408114ca0b2d2a04935c95f6,0x3a10048f022994283a5409,0x1810d6f44a54d8f2,0x1d409c2bd7c587,0x1d080247425c08a6504ee5074a8,0x3a4a177f1dbce4e4537e389,0xe840123a12e045328277283a5,0x46c09c652c6c72b2,0xe81c671f280319d994fbc1,0x1d009c6511e4a86fd00633b329f7,0xc080434e1af3b789,0x604c2ce216f72f985ca86fd3ee603,0x580415e64726607,0x16278de8ea4b2f6,0x9add3060db673fd,0x742006ed1d77591f6eb2,0x1d0804533689,0x16593c6f473ada9,0x2a6593c6f47063a9,0x53c7172a062e5f7,0x142f48a65a0818b95e8e8,0xa9807bb414f1c5caf470d3a9,0x404da1bff01,0x3c12303b079fc8207a9,0x440706eccc1,0x22043848f709b079fc8,0x8a68204e123dc2696,0x54c17181fd,0x114d0408a709,0x8a0a7717bff882f0489e0af,0x8810229c2fb2bc5effe441,0x8810229c2fb2a078bdffc8,0x10430bb8f834e30331bc1,0x220408a70becad1effe,0x440430229c2fb2b4,0x81085229c1bfdbe,0x50bd5385f69e3ca8,0x1161c63f9113d26ee1779399,0x221b822e189c80a2dc,0x4401b822e189c809f4d16,0x880edf1a4c1170c4e404fa68,0x880e4693045c313901,0x89d272f913e299,0x44370e185c93fee5f549a2dc,0x4401b870c2e49874ffaa4d16,0x44076f8dc3861724c3a7fd5268,0x89096149822c3a8ebc,0x440425852608b247516,0x114197d22bc572f99,0x88290a9dfbd500645f,0x207aa932ef962cb36723,0xc8e5e44341786bce462ab,0x40491adcffe44b,0x221a43e9fd3919ffc8ae58b,0x220a4c2ec07dc43e63f3be,0x1101dbe35e8523b01f71859d,0x229a07285ec0291d8,0x44842b9522079d,0x2348e54a2984c34e1af2c991,0x45340e5080ce0148e,0x22127852153bf461e4e3ea45f,0x880e46a12c29198227648,0x8a681c8d7a148cc113b2,0x88014984c3f8ffe6b7,0x1101c85233077c5d3,0x45340e46bd0a466089d,0x201a4c4a2974c35e443]
def lit22 : Array Nat := #[0x2031d773c0549294979f4deee66cc1,0x2c8522963cb2e2f7,0x1200c75dcec80a92519,0x26a143d525ce8d6fe74c1,0x20642850f50bdc44e987,0x120861f65e4e2fb,0x9006773b202a4550573a,0x2400131dc1564054,0x9006c3202711,0x9006809cae0d,0x2401acc8082941e6a3aea8cecb06b448c1deffa,0x9006b320250f85545283cd475a1aa0af19d960d689,0x441545935ad74c1,0x9006638f599013a5c,0x480360ac04e54948d,0x240198e0afacc809d2,0x480331f5990139485e9efbfe0918382bd6c5,0x480331f59901394d874365e9efbfe09,0x1200cc7d66404e5361d0d97a7bdfdf7fc,0x1060afad015189ca6c388bd489,0x4800263b8019d990,0x488ba444cbf64799,0x48045089c0c5c,0x1450889499,0x1450885a3a,0x901e452444e062,0x90005dbfe622821f911,0x263a8a4943a3119,0x32458ee27,0x28baf8765f8573a,0x2810f8dbaa163f5,0xa2ec9f0ecbfd05,0x4800263b8f3114,0x2a7b42fa79f8d19ba,0xe3c8711,0x102091ea73a1bc,0x810e54b437c89,0x24001304ad0e5485a70f8d,0x20b21ca96aaa1e09,0x90004c80a2151980c1262bb04d814c8ce0a3,0x240013598872a42d5543c,0x50e93fdda1e6d371389,0x480026c598872a5445a,0x2a4a34c27c,0xe0ab92a9,0x2a4a1f7e0d,0x120009b056cc43952a22,0x120009b057d6621d2,0x40007,0x5000f,0x410607f,0x415607f,0x422e10b,0x1099bd,0x10a5bd,0x109dbd,0x10a9bd,0x1c216b,0x14a16b,0x14a1a3,0x182173,0x1da173,0x1da1ab,0x437e183,0x1e2183,0x1e21bb,0x438e18b,0x43ae19b,0x45ae1d3,0x10d5e1,0x10f1e1,0x449e243,0x44ae24b,0x1135e5,0x1139e5,0x1149e5,0x74a5,0x1179ed,0x46ee36b,0x46fe373,0x476e373,0x47763b7,0x1223f5,0x12bff5,0x4afe443,0x1f240b,0x4b0e40b,0x4b0e44b,0x48ae413,0x4b1e413,0x4b1e453,0x48be41b,0x48ce423,0x4b3e423,0x4b3e463,0x4b6e47b,0x492e48b,0x493e493,0x4a0e493,0x1269b5,0x1281b5,0x1281fd,0x64b5,0x1285b5,0x4a164df,0x64fd,0x1291fd,0x4a4650f,0x4a96547,0x4ac6547,0x4aa6547,0x10a5cb,0x6699,0x131b99,0x4c6e5db,0x4c66607,0x4c6660f,0x4cb6637,0x4cb663f,0x4cce65b,0x4d6e6ab,0x4d7e6b3,0x15a6b3,0x15a6bb,0x4de66ef,0x4e466ef,0x4e466f7,0x1526ef]
def lit23 : Array Nat := #[0x1545,0x1745,0x19270f,0x154d,0x174d,0x5c72f,0x64a,0x64733,0x4ebee,0x6475b,0x4f372,0x1a32,0x6cd5,0x140991,0x4cd5,0x7291,0x147191,0x787ff,0x4c95,0x1615,0x1661,0x4080f,0x40837,0x72dd,0x14addd,0x102847,0x12a6,0x7c6,0x1f59,0x1c3c,0x1f19,0x50a7e,0x146b9d,0x14a79d,0x52ae8db,0x14c3ed,0x53de903,0x1485e9,0x76e9,0x1e20,0x14c1f1,0x14e7f5,0x1f2a07,0x54c6a1f,0x53f69f7,0x151b85,0x1533f9,0x553f4,0x554ea73,0x54ff4,0x552ea8b,0x1557fd,0x1121a1,0x44a1,0x4526033,0x5008b,0x440b3,0x740c3,0x46a5,0x1225,0x596,0x416,0x1036,0x4d6,0x60143,0x11b5a9,0x1c29,0x477618b,0x5ead,0x142d,0x441eb,0x741fb,0x48213,0x54223,0x1009,0x1309,0x60283,0x5eb1,0x1431,0x4a162c3,0x442fb,0x7430b,0x4cb6313,0x48333,0x54343,0x5c34b,0x598,0x418,0x4d8,0x7837b,0x10a3eb,0x12e5b5,0x1135,0x74413,0x46b9,0x1239,0x54453,0x588,0x408,0x1028,0x4c8,0x604f3,0x68553,0x46c1,0x1241,0x5458b,0x5c593,0x582,0x402,0x1022,0x4c2,0x785db,0x6062b,0x10a673,0x68683,0x584,0x404,0x4c4,0x51266db,0x1849,0x1ea743,0x5426763,0x10a76b,0x1a51,0x1fa7a3,0x14c99d,0x53e68d3,0x607e3]
def lit24 : Array Nat := #[0x14f9b5,0x14fdb5,0x1501b5,0x5436953,0x5eb9,0x1515b9,0x5466963,0x54967fb,0x536680b,0x5386813,0x5426833,0x17a83b,0x7885b,0x551686b,0x182873,0x788fb,0x5eb9,0x78983,0x18299b,0x789e3,0x55169f3,0x1829fb,0x480,0x203a2,0x81c2,0x20422,0x20d22,0x8090e2,0x20daa,0x8092ea,0x8098ea,0x204a6,0x20f26,0x20fa6,0x2028795,0x2029399,0x80aaec,0x80abec,0x80ade2e7,0x80aee2ef,0x201cf8d,0xa1491,0x282cf91,0x282df91,0x28e21bf,0xa2c1c7,0xa0ace1df,0x805f01f7,0x3e5a21f,0xfa0227,0xf8f3e23f,0x113381,0x2051be26f,0x20521e27f,0x80de428f,0x453e03f,0x204fc5d,0x47ee077,0x9ade857f,0xb1a29,0x9d5e8597,0x34c38,0xc55ae,0xc22e5,0x1267c9,0xc9487f5,0x3ab4d,0x329b6,0x4a8e0a7,0x4c0e0bf,0xc818e637,0x4cfe0cf,0x1377d1,0xb1a28f7,0x3a805,0x320b0,0x29970a737,0xa7dcebe0f7,0x4eee0ff,0x509e11f,0x1d09,0x1909,0x2a6f12987,0xa7dd1ae137,0x51de13f,0x4afe4,0x1524,0x4b1e4,0x4b3e4,0x4b6e4,0x4b7e4,0x975c80e4,0x24c2617,0x90d0e427,0x26af11d,0x26e711d,0x2262e,0x89c717,0x89c71f,0x22397e5,0x88eae45f,0x2242787,0x224278f,0x88f4e46f,0x22d27b7,0x3b547ef,0xa912e4bf,0x1e26,0x2647fa5,0x264a907,0x2648bf5,0x49de6,0x26497f9,0x26fa93f,0x1b15,0x254a1e98f,0x3a32527,0x2653fe52f,0x4a8ec,0xa9bd8557,0xb14fe55f,0x4ace2df,0xd5bb8,0x35461e637,0xd919fad,0x3660347,0x11cb8d,0x23474e8f7]
def lit25 : Array Nat := #[0xa031e3b7,0x9abc56,0x9b9c56,0x25444,0x2415d,0x90471f,0x38458,0x2757105,0x2787109,0x223c789,0x9edc45b7,0x88091,0x896d5,0x3158e,0x315870f,0x31614,0x1525,0x812d1,0x294cd1,0x29744e7,0x20283f9,0x28f2507,0x4a8e1d7,0x82491,0x324c91,0x327461f,0x4cfe20f,0x1329,0x2052e,0x9952e,0xa9b3a,0x2084d,0x289b0,0xcd965,0x1d2237,0x891f47df,0x893e4807,0x1da25f,0x41e,0xf8eb9,0x51e,0xf9ef5,0xc1f35,0x226fe3c,0x162277,0x542bf,0x4a8e2d7,0x25d7fa80f,0x3f4bbe837,0x11a307,0xa20347,0x50397,0x9abec7ef,0x9adcfff6,0x9afd07f6,0x4daf6,0x5c4,0x28ff2a4,0x25520e4,0x2917259,0x292f25d,0x293725d,0x9127e71f,0x618,0xe16b8,0x384cfe5,0x4e7f8,0xa71f0747,0x203ab85,0x857275f,0x13b385,0xbd0a76f,0xc13c389,0x2254fe78f,0x901d06e5df,0x4681,0x80091,0x204c91,0x204c2e8f7,0x816d5,0xa16d5,0x2b64647,0x907f8667,0x4cfe427,0x4cc,0x818e,0x2c721,0x265cc,0x25588f7,0x2cd59,0x8214,0x28614,0xa290,0x34c297f,0x34965,0x917f875f,0x1d2467,0x923f47df,0x1da4a7,0x40a,0x142a,0xa8eb9,0x2a3aa07,0x50a,0xbd575,0xc1535,0xa916f2,0xd1e3c,0x1624df,0x4c4,0x7489,0x975e4807,0x100d,0x508d,0x140d,0x9aff882f,0x1da6c7,0x406,0x1426,0x98eb9,0x263aa07,0x506,0x99ef5,0xc1335,0x9916f2,0x3c5dc,0x5895,0x1627d7]
def lit26 : Array Nat := #[0x1537bd,0x53ef4,0xaa7e89ff,0xbb5c08ec,0x3c02edf,0xbb7fc8,0x3c773a1,0x2ee7f35,0x3c77785,0xbbbfca,0xf2c2d7,0x36f0d,0xd9c09f,0xd818f2,0x6c12f,0x3658f07,0xb2ec5,0x2770c5,0x923c0c5,0x162785,0x5b6e243,0xb0aa9,0x274aad,0x925ca81,0x9532a,0x162bd5,0x5b7e24b,0x265e3f0,0xb084e2,0x2748ce2,0x24a7022,0xa1d22,0x250f0a2,0x2527155,0x861c439f,0x218f4a2,0x991a2,0x86fc44d7,0x871dc2,0x21f7111,0x87fe42,0x887cdee2,0x2227722,0x1151,0x5b9e293,0x2864ed,0x2164f1,0xd1a49,0x5bbe36b,0x5bce373,0x1643a5,0x2307c11,0xe061f2,0xe067e6f7,0x2e468f8,0x70397,0x5bee3bb,0x18232f,0x182367,0x18238f,0xbd7aba5,0x594ea,0x1707e5,0x9addece8,0x595f0,0x170be5,0x5c2e493,0xbdbcd7e8,0x165b8d,0x596ee,0x9b1cc8,0x9cbcca,0x9d5cd0,0xdd311,0x26532,0x99cad,0x1309,0x165ff9,0x5c4e50b,0x1713f5,0xe8d9e8,0x3a6a707,0xe94737,0xea075f,0x22754,0x1717f5,0x485b7,0x48437,0x48477,0x484b7,0x4851f,0x48537,0x48567,0xa006df,0x206a717,0x814747,0x82076f,0x203c38d,0x20f27a7,0x107d,0x20b25f7,0x205264f,0x8088e6d7,0x20c270f,0x205a73f,0x808be767,0x808de79f,0x8095e86f,0x201295f,0x20128bf,0x20da90f,0x2f40e,0xa55c0e,0x20e2997,0x813ee52f,0x1031,0x334f6e5b7,0xe947bcd,0xaa3d8cd,0x59ae5c7,0x5c7e56b,0x2a9762f97,0x166f91,0x59bf2,0x5f3e607,0xbe9cc0f4,0x167bfd,0x59ee5f7]
def lit27 : Array Nat := #[0x59ee627,0x59ee64f,0x59ee66f,0x59ee697,0x284bbe837,0x284bde86f,0x284c0e95f,0x28517e607,0x284c3e90f,0x29e742637,0x3242637,0x28532e647,0xa12a667,0x14267f,0x5cee72b,0xbeff2f9,0x5cfe753,0x5a3e6d7,0x5a3e73f,0x5a3e767,0x5a3e79f,0x283735f8d,0x234d9e86f,0xe54af8d,0xa2ff28d,0x27071a90f,0xa79f48d,0xcb48d,0x23532e737,0x8d2a75f,0x11a777,0x395f9e967,0xd11eefcf,0x3a53defcf,0xaa3ceeefcf,0x5d2e7b3,0xaa5ceeefd7,0x5d3ec,0x169bf5,0x5d4e95b,0x5a7e837,0x5a7e86f,0xbf7caf1,0x17eff5,0x2a8f7f3f5,0x5d5e893,0x2a977f7f5,0xa9f29ff,0x1532,0x2a516e997,0xa92a8d7,0x1829ef,0x3250bc1,0x30544e95f,0x18297f,0x28ef547c1,0x5a9e96f,0x5d6e92b,0xca00ea1f,0x2a77fb007,0xa3bd52f007,0x5d7e9c3,0x5d8ea23,0x5acea97,0x176799,0x402b3bfc0b20d87133a3ac5aea,0x980145c700ceceff,0x2013d24bed0fffc4ebecbf,0x804f7c4919a49,0x4027be248ca914,0x227a7492fa964f1397d1,0x13004f4e925f52c9187f13339d7c5ee7db271b5,0x9802e1d248ca12c9,0x4c016a4654872c77,0x4c0170ee892126548,0x2600b8774490932a,0x13005c3ba248499,0x402e3a69250449,0x4d88136d0e461e2f7113b5,0x2600b8e9a494148,0x100b876c490982d,0x980145c76ad3492,0x10279cde647f497e9,0x26009c4619,0x4c0111904291f6c5a8cecb078,0x4c011177ac4621425c6f4,0x4c011176bd606b9188509,0x260088fac46410a634c35,0x4562383e82bf,0x4c0111f588c8214c5eff4,0x1300445daf581ae460a3d0a,0x1300447d6232080d3d10b7b97f1462507,0x1300445deb11880d3d10b7b97f14,0x980222ed7ac0d723051e8,0x980145c700cec4,0x13002bdf019087c499,0x26005171de032,0x10580b20aa31c09,0x1009d602c82a98,0x13002880b940a8cc060936a09bba2d3,0x2600513ac10702c82154,0x400590525c09,0x10380b20a4b8,0x1300289d6083816410a,0xd80b1040347d89,0x1300289dab041c0b208,0x4c00a2e380676,0x2600b8e24a134766a,0x4c0171da08f84fc92,0x13004c48c82a88c35,0x20797918a8a4d382f8711389,0x10551a457133952f5d9,0x9802700fc8c55118,0x9802239828eae826795257d9,0x984e76d1030752551a7845eef47,0x13088e61b688183a92679560b911f0c5,0x260088b95de462a88,0x89f7e48103dc1eb5c2f8a244b,0x5caef6105d6f9,0x80475f7e482881fb5c1f45a2fb70b95c59,0x13a80b52d17dc552447c2cbf,0x4023aaef2202c92e6b782b6b83e8b45f6e172b8,0x98014445caef23154,0x9802769e5e4625687a22f9,0x207688c8292d5ba8c59,0x17688c82b0a037f1525e8ff,0x4c013b5e797918a4b55a1f7518,0x4c013b5e797bdfc8c525aad0fba8]
def lit28 : Array Nat := #[0x2092c90bcc9bfa,0x14028212395f284b57791c6,0x22577ed7250b7e12c1db291,0x502ba583b657a80319dcd,0x106d4b85f5f95ea00c577a,0x14004aef239896285bf09d5f96,0x88aabbf6b92e12c1813f291,0x4022aaef2398970f009fa,0x1abb58962bebcede4cf,0x1400457cabbc8e7296285bf0ba1d51f6,0x1402823a540664,0x2560d57dff9cf87707f1c91,0x20179848f2e79b88ff,0x4ac1aafbff39f0ee0fe11,0x8bc48f2e7be1cbd621b,0x8bc8339248f2e7be1cce0fe137d1a7a,0xa0022b06abeffce6154dad8dc,0x5001158355f7fe730aa6d6c6,0x12b05cce703f91,0x500a08af93b9c1abe730aa76,0x117892e583401bdca4d319dcd,0xa01411d2a033,0x500a0848e553c6ef28eb577a12ccf754eb64,0x500a08e95,0x402433544e410966,0x8282420e7d210f301a89c,0x20112498738b993ffc9,0x20433492c2583326b3,0xa00243a9aa248d0b09f2583,0xa3aa98199c5ef04ffe21722bc5,0x50017543a52a240cce75f4138bdd096587825d3,0x500175438512468588f9,0xa002ea870a248d0b11,0x15016ef85,0x80d0425b915f8de2443,0x834a21a094b02ddf,0x14005d50e14491a16,0x1008e90f0e85f4c3813ccce5d3,0x4023b354bd9c9231e1d0be9874f3a67d3fea9302791,0x14004770a248d0,0x201289232c5eee7ff417c9,0x2c449ffd30684b2238d22bc5,0x3afb6187a60cb1e2bb,0x1d2be99b0c3d307445860ab,0x2800baa1d289267d6226c5d3,0x81464085,0xbbbc89e362245ff1488672b,0x54bbbc86631127fb159d1b22ff3b9c5,0x112e45fe447e2cbf,0xa002ea870a248cc136,0x4023aa2498c5eee2409e5d3,0x177790cc17dd9221871df8e987,0xa977790cc32c4ff62fb0346cc5,0x2805047544309,0xa94f1b192378c5,0x500a08ea886,0x14a5df35fa7fce0682f,0x22512494b1694b,0x3a52977cd7e7db130,0x2805047544,0xa00243355e340e07c,0x500a21d2a55efb54d0333dd,0x2242af4245d3,0x500a08ea8d0,0xe9528fff3058e2a7,0x2805047546,0x1402823aa,0x100943e053ce6f34cb85,0x10394259b1cd7e680de22bf,0x20169d3886030,0xa002ba078360d522a9f18785,0x140046037396a41702e37e0dcb06a91,0x500169c43016704ee8d30b6,0x401bf9a80b3011b95006f45f6453,0x140040970dfea6a9710cce09df2a00de85,0x235ed168bbffcbd6443,0x2e4d7e43309be35ea34e8b45dffe2bf,0x140058301b9a90dc,0x1009c4301648885,0x8301877304963c3fe378d85fe8ff,0x14030e238dd922258f0ff8de36,0x500161cd486911,0x22c5d219c6ec93d0a2af,0x21bfba66486d862e453,0x1006ff575c99923e9bd331851b6,0x10626a02cc058f50067571a2fb32453,0x140058405dd92853219927a80333185,0x830187926bf6252cb1e75b1bc6c8ff,0x106030f24d7e4338dd894ba258f1ad17e36,0xa002c180dcd486,0x402d2e2250b0,0x1d2eda970960f2c148b91,0x700e7d2eda40f4b859c,0x500160c06e6a4,0x10094b9cf857e6030,0x440e7d20ce4923cb9fe15f99c1ec0bc,0x402c3bc2bf305,0xa002c180dcd4dc,0x500160c06e6a6,0x828811d,0x44907df0f0,0x804b416ea215,0x20df505,0x280094481b9e4cdd,0xa0025aa240dc,0x56eacc9c6e4473244b,0x15ae8722399022af,0x22b732b7f,0x205a217d29a36612125d3,0x50012d05baa06911,0xa0025a0b751206,0x50012d05ba890,0x5ddea68d9230cb131fecee6044c5,0x20b7d5163172d438f7580e2bb,0x800be1b705be9ddea68d9233e99626727fb6a1c72819dcc089,0x10516817c1be2175061ec930c349,0x102dd59dac9192239ffc82e44b,0x2012d47f9184473ff928cb2675f022af,0x7e8adc8ae2bb,0x40afac456ef872c99d7c8ae72f,0x10504b40bea0c39186,0x500a0944,0x106ff8ffe25f0f0,0x280504a,0x102282,0x4001f54028920b99,0x82801f54029b691,0x20a007d444300a6]
def lit29 : Array Nat := #[0x281638919b6413a9,0x14089a2336dc,0x402232aa9,0x10204433b7f4c,0x100b0e75e53c627ff,0x100880dbd7a9253c,0x204a46b875ea55,0x10088606dbb7daebd4,0x8102218047a,0x8044baa82c,0x888af4989cbd3076,0x20c136e0ed6e3f5,0x1008824f7385507d2e69,0x80443093dce1541f525c,0x224a472af55,0x40221849eedf7385507d4,0x2222bc06d2,0x408110c023,0x810221b4c,0x40b74a780df627ff,0x40222dd7a9253c,0x20043a5057935ea55,0xa67d527e2a92b,0x8040af2196ebd4,0x408110da,0x10089754c,0x1008860db87bd5ea4b80db,0x8044306dc16eaf525c06fb9,0x44457a457f636,0x205aa527ff12987,0x224b80dfa3fd6abdc2239ffd3062ab,0x402219682dc3deaf525c,0x44948af55,0x1008865a0b70f7abd4,0x2040886,0x102044d3194f4,0x204088374c,0x1020441ba,0x204080ae4,0xa550f916c8c5,0x22771236207a9,0x11394f7c4c1646d2,0xbb8f9,0x201394f7c4c16c,0x20409da,0x18010c4498a99,0x5ca3978931573bc53b98d,0x600432862afc7,0x3002194315,0x4095017354453a55238,0x81d429385287be1c3fef27,0x10204e3abd04982993db8d,0x804a26bbd,0x18010ca2651a62ab,0x3002194319,0x810e532824e8e60b154d93ad8d,0x60043286,0x804e53280431b8,0x804a0219928795,0x229aa3b41204322d990af87,0x3002194,0x5d62b472bc9ccf6c4f,0x1139562b8a2472bd,0x1009ca658c57034491,0x201394cb18ae0689,0x408138e813730ccf,0x810273009b98,0x600458c54c89,0x600430dc,0x14f181b3c9ccc72,0x20139474085ba264bd,0x10204e3a04c1704cbba34491,0x54d40d8df764cc72,0x20409cd4e812c9982e099774689,0xb94d40da8998c43f641cf2,0x201394d4e810b8a2ccf,0x408138b164533a04b2660b8,0x810271d0260a646c84d1,0x100956328d391dbdefe607,0x408138e812c9982991b2,0xa04a319469f9,0x3002186,0x18010c,0xc008,0x41611194,0x1b12481db2,0x18008cd6d,0x300119a,0x18008c,0x44eefa79,0x102102793d4,0x286c4029ffdb2,0x18009a,0xc004,0x5081fed3421f4,0x201399a,0x6c0877114d5272fba1cae037e40fb22ab,0x4085cc91b98,0x2042e648dc,0x82c273502c9182e2ca39c6a9,0x1b282e11ce92b,0x2042e648d8,0x1b080aa4651a660b,0x1021027b992,0xa1b38b3663733da3af295,0x1009c04eaa4bedd1d6144bd,0x4027013aa1b24b364137db85309,0x2042e3aaf26,0x810813dcc,0x600,0x60177231587ea93333e9,0x387b142dee4f723c9,0xc0886006d527c,0x1c3d8a6f350385bdc8ee572dbc9,0xc08c00d85,0x30221801b,0x309734c589ef87,0x30c499842ee445cd69,0x30c01edeaa3d3ffb66e5,0xa3fc8aa3dcee587,0x6044339a,0x60f56278bfc3fe16f,0x803fea524baa5d02e997,0x18139f5504f6fd4597a462ee071dfa5,0x18110e79f547b7ea33b165e9,0x1007fd24b8c2d8a5401aa5df0e817,0x302219c,0x2444a07ca21f]
def lit30 : Array Nat := #[0x220486d9,0x44090d,0x89e2eb48a4aa1,0x1ba1ab82f0f783b132c,0x45748a17d8ee0af3236f19fb9,0x8812201a15,0xa9e2ea51a4ee6c6a787,0x54037990106a48e5d2c6a583,0xc2085469f31a99,0x153c5d691491123e0a06c6a78377bb1,0x215017719b9cacfc6e87,0xa9e2eb60403042914091f4f89e78281879cee6c,0x1100356a4bb615e8e6c71b45,0x4445354dec72ce3af99,0x49c749bf1a1cd,0x15008a506e3ab1b0dc5934dfa12d1de343,0x110204521506d24f3e3ae58596d4d86e,0x111010615ea2ae9f618b539599,0x150080830a8331b085c66e72b4e39f8ddee177,0x440205362cd538e84b77b917cec6593,0x220488068db7,0x1ba8ca04f627d7,0x2a02d8100c10a4507736013dc3edc76ae,0x540940806085228dac,0x44002a4bb615e91caf47db66e3c5,0x88102020c29146b967353618b2f06,0x55748227228aba7079dad1,0x22040804bb6148a36b1d72ce,0x110244034,0x440910095,0x5407b0d1c24810ffa5431c6c382a185,0x2a0d1c9528718b365ef3acbf,0x4409100b1c6,0x220488058e,0x52e0e561e742585,0xaa49cecc74b6e79f,0x2204880586,0x11024402c,0x440113a9441fb63140d38e72f,0x15494059888e74dbe86f,0x888051a405fdb15ecc543c063da1e5db,0x8812201,0x110244651095,0x2c4178d89c4cd8ee5f,0xad8104b29851871c4f2c5,0x5405b0209653c5ab461cdb7,0x6ead8104b281ffc28c3b6c5,0x5405b02096503ffe2d5a30e,0x881223286,0x5575905e1ec4c9edd12eb7f,0x44091194,0x1265c9895eb1381d1,0xa89972207c18945f685f4f3cd7a4489ee,0x110244615,0x11488258951e4d87059b3b985,0x546eb03dc128bed072ffa5db,0x220d1c04b10e20b9b1cdec65fa37f2f799,0x110244638c21f,0x8812231c6,0x4409118e,0x220488c,0x151bac2ee448fe90f6fbb9,0x220104eb943ab95,0x18135c721c0d0f8cd,0x450272d475537b19489e76299,0x22b51ee0596762bf3c92ecbf,0x220408279671bd1c83087cec5,0x8810209d72ce37a38cdb7,0xc08177d708baaa1c4d,0x220408275cb38de8e345,0x457604e59c8aa622399,0x4408104eb9671bd1c6,0x2a011411fccb9,0x220103cfab5114431eb7f,0x54093440aed09d4cfa05ccc5,0x2a042489a228a13a99f40b99,0x4408104879f5cb38de8e,0x2204894,0x8a04e5889f94defa213722ae1e99,0x4408104c1d101f964ae,0x15409c315,0x2a9280b315ecdbecbf3a447,0x2a241d202cde2bd9b7c3562ab687a78ea99,0x935cf1ccd0cd,0xaa4a02cdf4af621336f86ad075f1e6bb,0x110244,0x2a01d6cb1e663e193ce313,0x54f172c79dccca7b3c3a79f4c,0x101afce56fff,0x440915,0x9d6caf7853c62f3,0x45566bfc3c53c686f,0x8812,0x6693c92b,0x4401a5486,0x4401a5494,0x22413960e8ed4be,0x88abdda945f6faf,0x2200d2a4,0x153923fb87d1ee1af,0x2a0751aa7b503927ccb7f,0xa8dd62237294b12503,0x5ca93dc8e8ef,0x548df375ddea59372e1f23fb95cc168d3,0x1100695,0x41e4c7f650bd201ad,0x110069a6a5,0x2200d34d,0x2aea30b39bfac86bd09d401925ccae417,0x88034c82b,0x2200d325,0x4401a6,0x4401a47f,0x1575479185863ce6f46ca10d7a00ce925ede,0x4401a82b,0x8188d221bf346ca17adc7,0x44edf2c1edf263fa36504fe,0x2200d,0x40c8612a92b,0x4404c3a7fe691279b9,0x2eefea5e34cba5,0x440315,0x2aea6f21b32435e453185a00ce925ccae417,0x88067282b,0x10013d8843658f978798fdead,0x440339,0x1040b56637,0x1777bd9c09f0c29e3e29f7]
def lit31 : Array Nat := #[0x40884be1cee68b7d49af92cd863c61638f,0x820222d7017f,0x4101116b8,0x208088b5,0x410111,0x1010bb617b,0x40c1777e97bb89397976c80f2,0x40c28813c9a6e89279f10a0bcd8,0x1040458f,0x8202,0x6147498fc8a9,0x818510dd8c2c4bd0c7e8ed04366,0x410238,0x20811,0x20829,0x18013c8f0f31fa0bc4bd17b9a847b,0x20860d4,0x104306,0x8218,0x10412dd,0x82075f,0x410,0x150fa79cdc6ed09e,0x40c1503914e8db7,0x40a44a,0x205488eb62f3,0x54f69e761135fe9155b45c80efff,0x20522,0x1029,0x402371f49,0x80443229e,0x8044e2f42c9,0x8044c1914,0x10222210990c5eed5d0fe,0xc90cf7,0x402228c8,0x20110daf49,0x20fa432f991a41feaa773ae,0x83e90c65f0a646f961520f982cc56413,0x100886d782d9f5ec,0x804436a9e,0x201134f42c9,0x24d391b4f4ddec,0x8044c1b54,0x20110da43e605,0x10088af1d6ca907cb0ee,0x102215992ce8a961d1f784b4638f,0x804451bcc,0x201134593713e53ae,0x402228de,0x100a4a3216dbb2085,0x402228cc,0x80c86097bc685,0x2011146,0x22642a7f28ebb281d0068,0x201517dbb9ea60f,0x112fb7475b0c1640b,0x100a42a7,0x8044,0x201228e,0x1124d3fa40715fb8dd0c0a8fb,0x804a405,0x20120b0f4,0x201290e,0x100948,0x2016a8e,0x100b54,0x10094e,0x10094c,0x804a,0x10090e,0x8048,0x8045786cf5a987,0x10098e,0x804c,0x402759,0x804e,0x402,0x105d,0x2044ac2a7,0x204396c92bf4,0x1787f1c126a1,0x2043952,0x1021c2ff,0x40d170f1ed,0x81e2e2f368bed,0x810e,0x2046d,0x81166648b4c2e95f,0x44a43d1664672185edc,0x102312,0x810df7,0x408,0x1025074a7d8f6e9ff,0x10394a23,0x81c453b99,0x83897034bea597,0x207114c,0x10388a,0x82a8d1c5e686b673ad,0x81c4,0x40e,0x2066d,0x104acb384cb,0x409584671558d,0x41d781a3181983ceb9,0x44919c2c9e5,0x2023381a372c47,0x209299c,0x80894ab111b9bdceb8de6b93db8d,0x2c70d917e1ab,0x82494ab111bd8dee4cb,0x4044a34345da71cf1692f7c7a38d186faf3ad9d,0x8aed1868b3201b9,0x2092996,0x40956244f9a6f7,0x412b28d32ac489e38f,0x10494c,0x2071bd523f8d,0x4094f8b6aa17b,0x204a7c5b55,0x813e6e27b617bf8de0c0cc5e463,0x20227cdc4e617b617bf8d3bc,0x4044f9998b35c9f6,0x80985a662c1cbc,0x543ef87379c9,0x543e4333489f94de62d749785,0x412545]
def lit32 : Array Nat := #[0xc85c528b19,0x190b8a516,0x1938c8,0xc85c5324ee654676c4f,0x64e315,0xc9c6,0xc9c02ac,0x190d1cda6c4f,0x193816,0xc9c0,0xc868ec,0xc9cc4f,0x32779,0xc9c4,0x64e,0x646ab6,0xc8c0,0x646,0x1955,0x32,0x200b,0x22a7,0x888b931b99,0x584502ab,0x1d3a608cbe4228,0x2222a723b9,0x70a93c4454e47,0x4c04ac179,0xe9769ab04150a93,0x183e3c6f5,0xe1059a8910249,0x1030416ae5,0x99c0b3048,0x13684148633,0x54e47819,0x8890bbe,0x8045873058d,0x9805441544,0x74e842ab20b99,0x4c012a1756b9,0x4ce05982,0x4085ae088473c9,0x4085ab304419,0x810b566088,0x74a28799,0xe95d53ce45327b8d,0x74a2299c5c5768ef,0x9b5e5141c8fd,0x113e51180d,0x4c04a87c37f743a96f9,0x13004f88a3798d,0x136bca283fd,0x13688a37db9,0x26702cc,0x3b4056cc04303ca59f,0xed015b30ba2181e5,0x26015b345a2,0x14019f6ecd10a93,0x44935f8c2e911942a8bcc9e307,0x203ed89a6088,0x133816,0x70bd031020aa97,0x4ce03102,0x1da062c46082d7,0x2670188,0x980c5420a4,0x4d040958b142,0x1d3a519,0x1300556f877e3f9,0x13313a3bf1d6aa5ea91,0x2602bc40a6f34738d,0x7691bde45f0a4db,0x13380c,0x133145dbf1d91eb552f54ed640b,0x13380a97,0x99c0,0xbda2817d,0x27788820fdf1e82b,0x584b109c6f68fb,0x60a104e6fb,0x9de309640a083f1a2af,0x609de309640a083f,0xf0822cdbddc7668fb,0x1e110a050522af,0x910a05c829,0x2f609da2c25902,0x68a12fd,0x1215c3e3c84e3b30a8fb,0x4ef096461285ee02af,0x3c259184a742f70,0xba0d1612c8,0xaa3dceea17552717,0x9a89142875,0x6289f0f4,0x4040f1161d3c6553,0x8228867f4,0x4040f1161d90,0x8142,0x40d0beef87,0x135be00963c8259ce95b,0x10280c28e,0x813c749a2ff209,0x10452c7a78e9345fe4,0x2f4b1f37885cc5ffe2bd89,0x8140614,0xbe3e0987,0x40a030,0x20501,0x8144,0xbd37867e75be2ee72f989,0x40a,0x414,0x20,0x2a8b,0xf1,0x3a,0x28b3,0x682272012c42657f,0x1a01c0c1c63e5f7,0x342f98c5c3fe4,0x3403e,0x316867b038,0x18b433d81,0x64a54cee735dee25ebe31f724,0xc94a99dcccf735dee25e9ef5fc23431b8,0x554,0x34,0x2b5f]
def lit33 : Array Nat := #[0x2f63,0x64e01154b99,0x59a4ffe9409d132c2e5a0,0x3a4ffe9409d132c2c72d,0x9860f759a,0x58a04a18,0x113140940ee6deff19,0x11281077867e8,0x88c460250,0x888c50246bf3a8,0x448552a19,0xa80f477b8,0x44623012,0xd162a0d88a62c5878,0x2231180,0x2a42f950324a1f8,0x11188c,0x2aaaa609d8dc8d,0x2a855a2983e6c44722fb9,0xd154018,0x895003bc8,0x112187da09,0x5eee7d35285b1a58d,0x6d27d40337691,0x628dec106443,0x287ed8ebfea453e9a09c0cd42db9,0x2222a00,0x88c4,0xf194fb6ebe3dc0,0x45c,0x85bc0e5a8,0x110128d,0x11010e,0x110348,0x22015,0x8808,0x881a,0x440,0x45a,0x22,0x8d,0xf9,0x38,0x2d0f,0x257f,0x2e73,0x4c6ffe2773b310a547,0x42d9caef7,0x54248a1f54fb1ee57a799,0x130104,0x10238e,0x9808,0x1350892fb75,0x26a1125f6,0x808a64477952eff5,0x9804,0x414711,0x10538e,0x4c0,0x4a93dc6ee5d3,0x9904,0x4c8,0x4c4,0x26,0x5885b2ef7,0x240f0aa9f181961cc6e07b7af7f,0x14310a0a3,0xa004,0x25836ba,0x1e35713f1,0x500,0x28,0x2b6f,0x2f73,0x404,0xb5,0x20,0x29e3,0x2ecf,0x20ef,0xc5,0x2d63,0x20df,0x2bbb,0x2a97,0x2ad7,0x2713,0x292b,0x2edb,0x24,0x30,0x25d7,0x1]
def litRead (i : Nat) := ((if i < 2176 then (if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then lit0 else lit1) else (if i < 384 then lit2 else lit3)) else (if i < 768 then (if i < 640 then lit4 else lit5) else (if i < 896 then lit6 else lit7))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then lit8 else lit9) else (if i < 1408 then lit10 else lit11)) else (if i < 1792 then (if i < 1664 then lit12 else lit13) else (if i < 1920 then lit14 else (if i < 2048 then lit15 else lit16))))) else (if i < 3200 then (if i < 2688 then (if i < 2432 then (if i < 2304 then lit17 else lit18) else (if i < 2560 then lit19 else lit20)) else (if i < 2944 then (if i < 2816 then lit21 else lit22) else (if i < 3072 then lit23 else lit24))) else (if i < 3712 then (if i < 3456 then (if i < 3328 then lit25 else lit26) else (if i < 3584 then lit27 else lit28)) else (if i < 3968 then (if i < 3840 then lit29 else lit30) else (if i < 4096 then lit31 else (if i < 4224 then lit32 else lit33))))))).getD (i % 128) 0
def litA : Array Nat := #[0x100a8020210240140180d0160280000900404003007,0x6e230438860e22243c86d0d41683a06e0de1a435859,0x1602bc821031da3005f0b415a4086f8aa1842b8540ff,0x2244f08a9142845049e936266464899602a84dc8c162,0x3a8714d819b3189511f9f93d8728e41bf3ba724df1fc,0x45286d050aa0b8ac1520a80d41a02d00600804000002,0x580780a2543903085f1fc0b81a8100101780a80905a,0x2bc4c8610c00fc951061fc3182f8570ac0f02f0540aa,0x3785811d1c83585d0b12644b89512915e5489f0fe2b0,0x2c22ac438695581e4379fc0b601c0286b56016401801,0x26a3d309bf2be2f5288ff47e2bc54aa153604455859,0x22621c3785d4522f53c8ff47e94550a9b4c21ac2d869,0x4aa44c819014c258499a8f376a0d3ca9b4a2a847fa29,0xad7d8181f77aaec01bb760a04c08b07772d8400bbb,0x566b45e8136de07de181162a16c2cbc577edb589bbd,0x6e2c7529a513fe1e43585d6e6c5c348590b6c65e5bc9,0x19a3045537964e945bd8c317ec845ebd57a2c8dbeb81,0x26849c8a922224415ebb2d666405eeb2f7bee347fb89,0x5c29fd30a3f22e45482b9371ace4889015423fdf1be1,0x2eee7d30a57392a0d3f9af31ad1dd0aa17e2cf5f5b97,0x46a8b509b4b54ea6d3eab054299551a297fea9547bf3,0x37e5d4002552bc8f8df3bd0260492a10102004401006,0x4246fc8080a77a955838114a8efd4d81000c00009002,0x426820c70dc088a68eea4a3a8948e51243fc6b0ba254,0xea693c98328207d2a9c92262d45680315e2a455801,0x1329f5219632be455329c937a44c99a5537658434a79,0x3e005efbd177a94cc69652822a4b195f7baccde4be1,0x4240205293277a6fd2aa9b0149508081200004403002,0x206fc9900b024010df29a4a8a6d2a80020204403002,0x3909f14d1ba0d2404540004a87254d80402295403802,0x26c41c62bc97025d0021c82c416c01a9b0de9f000255,0x31af25529622247145f25547e9f4e4aa415016c37800,0x17a94d2905a0e84cc0029b17c4c889912392e5c2da7d,0x37c4485e1634c04d85a0bf47ee5c5e9370b444ce429b]
def litB : Array Nat := #[0x941142183a0620b81602604a0300083906c0c01001903004c1c02d0560a01382404607c0f01b02a0380a011,0x12c2203e07a0cc1842f05d09c1101c1cb37e5d4528a413824c4907e0ea1a0318600960f84287d0e01702d83b,0x220418828e41c634c660c5188270ba9632102f0590ac1562a44c9802be4c8809001d8394680c317e2f45a8b1,0x4526d0c79842d459cb295127c4888b111396714df9642c657caf1562aa520a3935268494919093906e8a1940,0x42c849052013e87c8f11e13b6758e21962f65d525a3440a7f8fb9f03c075cdd9ad3326352e2524a28a4ff9f5,0x10c2103d0620c0030052a7522a1d3f27c4e89512524046683d060ac1101f83c0700d81780428f4fa9911fa3e,0x208408800ec1bc348580620c00e80c25c35c5f0b215e228390660c40880d8121d63746d0c61802ec4403405e,0x208408800c41602203725245c869091d83906d0d7182300590b114024c448660840f81e83625c474828d9176,0x360590820de1b89d12d24a4848d8ff1f43e0758dd1aa248450881021a08d11620c3986b8bb112200339051be,0xeaa994427e4f8959291fe3c2714d59852ce4dc888af15a1f430a9a4968cce39bf23244c7f8bd0da1755723f,0x2062cc5884b07202519a173c6784ea9c922a2d40f8154f2955259cb3564641d83704a02d4193715a8a489821,0x4fe95521a414727d4f09c931e614b3915206304448710da17cff9c537a60c4c8614966fcb087d51ea2541a33,0x3966c4d79ab31a59c5fa953ea6b4c19654fe9ed32a333fe724df9812ee5d4b195f20aa253ea5347e6f48a911,0x56a6ac8a9051fe2f4558a905a0800a80a00e018010006baae55b9752c6584808bf15a1742d8590206b4af82b,0xa00d61ac157a63cc29672be4948a9052023fc5f8a910c1b82f82102a944ff9cb37e5d4b18ab0f21a83485d,0x1622bc570ad1542a44e0991181d032a093aa734d698f2c62143886d0c2b2563a333962fc5e8890fe18c2fb77,0x1a834c678c5184300590b0150b3d30a5341272cc69752c23b4760e81ca3746e0d019c2d0573d363e7fc6f8d1,0x2564a08b10820e40c8138b662cad6eadb4127fcc69772ea594b193326449492118228445c2adf4a6944af936,0x4ce94d28a3945285d05a053b6634c09752cc57ca893726649489907206cdd99a9b512a0d38a6b4ae5dca0be5,0x34066ccc99131e638c618a308604be96672ad15a1aef5d295514a1b41a82ce51be3766ccbabed4f29ad32a53,0x45686cfe1fa3d879cf09c637aec54ea894e29852023b3ba734e49bf377005febf575aea5d1b53692bc543a55,0x2be3045ebfd47e5009b0a805809812018008f85259ba14a0205782002a0a80a00a534580993077724cddfa9b,0x26a44c800af1562a84c86978a9811f1792ee4d85806b0960b0998913926f85489d0105d052a9a47e4c8ba804,0x54ca493825f47c8ed0720b40a800fb9e0392710df95e244440800ac0d81781b008458829009f93542494425a,0x27e4f49c93524647c8a9031821742d83904e09410aa6510959291bf37a5849b9192222cc588690c212c1d80b,0x17e1c52ba35426774e69cb38a704c69351121f435a9b5129fd30a3b20a21c37a7b4a68dcdf98330259cb2903,0x2d65a4a41452724dc91113206404598997c6f2de1b274f2724b095122a414768af1561a5e29832ce4cc588ad,0x4c294d09a0b400724dd9ba2324405506b0925d0af3ff76e5d45709d026ff4df3eb772a693e8917e2c1c02010,0x26c2944991715021dfeb972ea225ef9c83746b435bcb4fa5783cbc9012f1434bb701092c052531549f0e4913,0x39a2a4432794165d0891100fa02d291802ea580899f43c26b4af10501292c3580578a6ed299c5156e353e900,0x3fc63002bf16267d0df3dd47e4487406e5488b4d68bf416714af8bd150454babe154a8e94d24b39201cff806,0x1601d44a65436720b395426c3303a00572e929079ba318600828750baa68ea9c47026fdd8a0a0d6a6cb0003,0x534a211fa343aa72cdd962232391d8a7c4c06e8c01792ea580440750d492cbb8b4158461e4a6537ef45449c8,0x396728e29ba35a594a813f20a3bc688aa0d81a9f8be1742c8d1f19e30849491915186df530a3a3582b92a20b]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (11 * ((x >>> 1) % 16))) % 2048) :: litDecode p q n (x >>> 5)
    else if x % 4 = 1 then ((q >>> (11 * ((x >>> 2) % 32))) % 2048) :: litDecode p q n (x >>> 7)
    else ((x >>> 2) % 2048) :: litDecode p q n (x >>> 13)
def litList (i : Nat) := litDecode (litA.getD (i / 128) 0) (litB.getD (i / 128) 0) 23 (litRead i)
def reason0 : Array Nat := #[0x8a3f0414,0x22b6c110c,0x2465c110c,0x247ac110c,0x2498c110c,0x249ac110c,0x249ec110c,0x24a3c110c,0x24a4c110c,0x24a5c110c,0x22afc2b3d,0x99db140a06,0x99d72a0a06,0x92030084,0x2671f3d040e,0x493fe92a37,0x13cc632ce695571d221c504eb767ae2daf94c19f12230c458d519b66451f04d213e9d1e15b7020a0618080c1004,0xa7b3392e88a55c0f9ae163eadf24dfc44f8bbcd421c391f5d2c8128724ec0e91e882bd6a4ec830025dd8b88a8fce865f8cbb3c2d4adbcd0bd3180c0800060412020a14,0x101a7ae81eb741a178ea4d38a185e0e04,0x22b9d0499e77f5458def98b506ece30cd37b6c2c44a0e2a470fbe3aa22e5f5e1c195f48e6a144158285a0e0a060218042a0c12,0x98b182cc2beb1165288a980e02bbc95221f1a2dccfe39d2f54964aa6a31ed0920e7d9fb76f4e39a28fdd8c03525487b91c2f3c28180961081a000c04120e,0x13267516174c870993a7d9ec4b820b6521e3b4e102a52402120a060c0400,0x103465591159b7c2eeb435d8da8ec4110f615269a4ef48e6fe0044158285a060200040e5e0a0c,0x4f47b13c88b23a827cc5eb6a23023d99ac2c44a0e2a57f14f576104a595561dd28484a6f568e398d438c0352040e0a0602140c12,0x2562c64f9ca369c3d8ff65a8dcc012e6096ce1e16207c710b9f82970204000a06,0x1554659911e6350ec433d8b412328cc8a3e09a427d54be32fcb50a06020e14,0x24c653e8b62192413a8f0ba80eca98e7ab88ffd8244749de46aa530a060212040c1a,0x2493cc4da94719fe54f039a9db6c74dc6633c9c38a99c45566419866d0cb52b6ea96e385e7cd2a53d21204000c02140e,0x5f11652ce5a6028c2560b0a5fbd3e4e1170a0299b7f24639a4199b02040e0a065e0c,0xa3b7922c66904ee3bdb62e735f34a95e0c020e00,0x2a92ddd8e221e164d1d040e08,0x222bb5f4138ef63349e631632264c2c7a9cd01cb49451bf1090a2b32890e05624d40e18020a060400,0x8beb461e560cb08cda613195aa2d846495db020a060c,0x17c22292606a0372ea8427f00aa6f46175858ccf5540c9201af907490600040e,0x11917608d36430980ca8cd68c879a02040e1808,0xce2a838650558e20b3942d1f100a8ccda8805537d6335503206be41d27b5091e40cd5990d8b926028324904fbd060a02040e5e0c00,0x120d6d8aa7314,0x1551fb9608d36430980ca8c44b5bb8cd2a8b9c4247903302040e180800,0x3ed00733d1c7bf127746f7040ea38bc4454b3da972ab50094542c20372b3e72ec47faa93ee4e3397204cfdd38be249c699822b9074918f7f0816dfd40e73c8183391605ec2831c80b3d040e061000,0x9c4fb220ce612cd8a69321b7b8312e1d1a6c9fc18501524654b4896b7419a1e2006145e040e0208,0x12e961b70dac2c667aaa000604,0x1b2389e60aa3d1889dc7419a553ffc00b04e6770a2caebe2715c79411c480192418020a0600,0x519144bd4c52871354689c09e0d227d625fbf153692701676825854352341038308518021a,0xa3273fc514d4d8e8b9fd70bbe80a6364b4244a2334aa9cd8fbc6a120e4a44600c1f0ebe1d5f89040e02080c00,0xa93b3a6c55296a0e2b242cd6212a44f0d40810850c,0x6793d5605bc58e3de7202c096aa9bd05557f02b322aab1c9488c0d424d647138c1f0ebe1d5f890e0a06020c00,0x8fa3c90db204bf397ef22ee906f15d092b416559095e8d50d5b9486d430101885022a0e,0x144ae04a23b224496a1c0522d2638a3369b272e0ac174d88ecdb637350133120204,0xa9b32f26a69d1efa9af4e48b18b8f9b48c5a72fca5191a2f3384b0e54c26324145953f9938c916f20565f5d53910d96555dc90b212f522f4c99d86c6e6ac45238860f480790261883008281800104085121a,0x22c647a0c999d295ed225110a06100208,0x12eee4090671e54ad8fa5ded0ea5cbfc5258338e9165276f8d8a10fd415546482a3c91b8328fecb50c000a060214d2,0x4fefce26db88a28c8c9817b649470cdd918040e,0x23e90dbf68752e5fe292c19c3c8b10279cd383a417c56491f9ce27f7cd95de23fdff8851b5596988f34240294c0abea2348c2329c478e5a09060b875b0a060c021814000e0408,0x294ec97a3f2c3df80a06,0x296b2202f0a2ada6c931ba529ad7cacc0e0a0608,0x5569a703,0x4e6b9ceb39bf4e9eef4b26432d399c51f9c9632648b191b24c6e94a9c2c3d675ed020010180a06,0x572f911dd1c5a118,0x194ad470cd548f517c81ede5,0x8aa834d061ce6d24eb866150618,0x5f088b2f80ac4f23e4a09b413f00d419b5aca0e2aeb426e15e140e0406,0x3c8a09f3d1f502c6698a601e32c189ae1b611fe0044158285a0e0a0604,0x9c8302ee84aaefb84b9579bb4aaab9d571de604702be4d06a8d2baa288d24f144158285a1406000a0e041a0c,0x18c316c05ab9f5469765ec986864b69c6f82ac9fff304eabdcd53a50b4fea06af141bec95425e4e15874b3f9e7f4cb9dc8e057c9a028182161040e1a00022a,0x11253298b0db053fe7508c9b18bfa0b96888a34c71111f3081273e3a3c06180872,0x136a67012421934b01859b08,0x658b9094256592c5562506580b5a914a3e0e165f854579ed1ff37036a665449f14337882810dfd40e73c817f390eed2aab0355ff7843ee30f9693a343c55f71c0a92217934600f10012f0600145e180a0e08040c1a,0x12cb6319c90b81a9f8cb8329aaf3000604,0x6db35b8222e594cb25b1202b2aac2c89f0490e4301a043407efea0739e40bf96fb390f10bb6425a6cb5396ab1c4758a6c910c170145a30c9b74f4d6ba560e04bc093d25051152bc8a53c00c145e0e08182a00,0x449a64c362c70c176aa16343d1e82e5a22182a34c712146223e61061872,0x299bcbd398102d8a30f210ed0fae1ec6cae8a2442e6109960c141806,0x1c24b180397ace7c186e2c44e07b3c0536f9595a6ba52819397a8cab1796c01e200a06145e040e0c,0x1a54b8781a485cb9361a5e722f04b56f8989d2d78737896d731b6b089bc2f19402ff5a8a0600040a0e,0x8f23e903ec5ced5df9479d89299bc2ffb624eee4b09cf540c06140004,0x5f088a7780a32f9230816b1a4a7d87b35e040e,0x28914ae2083bebc18,0x742d3d95652d998270608,0x19c41a663cc21199ee8748dddd74a5173695d49a9cfb06,0x4395f447f990f566778acbff12ed8aa14ad091a2bcac02315ea0c6d9aa7354666ac226f32be955a942475072b6f56b9a2a51234909542040e0a062a0c1a00,0x4673ab2b,0x44a19857f440fbab2b080e,0x2fea04b40af3c9a5d38c0711a150218,0xe0ac6d42b9a0588968983aab24cdcadaf0c822c0aed049fdb3670da5686acfcc118a75821afd566c04d5aa9172b31a09121289018060a2a080e0400,0x932619160b233f3d5e5d4281aaa9179aa0066edd567eacee810a060800,0x2957497a3d3c3dc8f8060a,0x24098af1e7f51f6e1f62e83611aeb08c314593cb9ed730774080a44f88861ed7285bedd523984158285a1f7e658ff18e0c0600040a08145e180e,0x5c5725cdd759998,0xbe07244be80a8eab577955a98fbf8e055239960a169d94aea8a5e040e0c,0xe4260ac7d18b55ba7a6b5d2b5b3d55718b6ba4a0a248e64aea8a1808140e040c,0x4ff98c5f3635267fbc2a9c77fa60dc1530ae1dff6d30661e1d0bc9a08d24040e08181a00,0x4b6b8b2710ae62ed5afab631f96eca26f4a2848ea6f56b9a2a5124f2680c0a06040e2a1a00,0xf1623dc5cc92c6ced092df65b7dc9715cd76664e37bcaba9c5700060e142a,0x1204b9d8f3868fb2c5d88f12797386e8860ec3efae50342df2b6b2c7a1f67edc2aba3cec496093761ac98064d0f8e8f10975915a20d66aa240c06000814180a2a,0x1580e4a1f30122e201428db2aecdd2940c9cbd4655b7c8ad059cd65340e5e040200,0x12e8765bf3f5524b5db01c2f277616643d9cc169b0006140a08,0x7f86d004b9825b3bf5162d767acc9d1a461194b59a8175016a12d5bbb2bc410cce1b9c33546c8c11bd3595b9d25051123706579c01e2004000a06140e08180c2ad2,0x15c1ee688f08e2d0ab7baeb08c5a7a1cacc343e3a3c42180a060008,0xa6cff0e2537b8e5bb2332f0666db5488c6d90e040c08,0x53098b16d7a781f66c9a1dd69c4a37f01456722b40fa7d428900a060e00,0x4092244aea07afcb7bb92e287e37343e18f7b12,0x302d323a8128844b8a03dcedd7855c58b191326223b2c44968bcf807f3a8e354b414effcd60b2f56491398cf318ecc76ccd5926a95989b1b9a8a1ee862890c83438201e400812180a060410,0x1163dde64ea9374114fb94d69f21faae3c2d0a061000,0x22c7b1cc8297449aede8229f7edca6b4d98fdbe4d5a64313c4d299f2b933a3c2890c83438201e40000a061a08101204,0xd3204bc24510a8631a3f48a0c763c4be060988d18b63deae9e9ad74ae5ed586265254a49d706928288807901b1b9a8a1ee12180810041a,0xb92e2e339b108f7b,0x9127d7501ed76ebc2ae7ee2d8ad3b5507ebff358631d9a49aa62080c040612,0x5d5e8b46e5e43f55d185a609a2ca11000,0x1744b91f42647bf6e535a770cc7edb5f2621ceda64312356789a533e574e747870609a2ca11a0c0008041012,0x543188981024c8fe62448ce954528e56924f312e626c619b83f26d4c26a70e56245366a26a958e189a92c41d807e82120406d20a0c72,0x28a5fe829344d13e374285c3a3aa456c638ed14f9e76f254aaebef02dc2000c0410,0x28a4cb91fd3a28a3fa1323b4a670cd1b877f0f5e528cdb100a06,0x8cdf346efcf41b3a34c5c9c4d46369c58388c3d253e1241e218efa475d52a93e3a3c807e82840a0c0604000810,0xfe25cf524ad605407c6448f9d0a0604,0x498c8e516384f5fe52c88ee30a06,0x7a1d5344e7bbc2916452e65f44c68909f000a06,0x27b1c582932bb5d1264527d0466fe8d1b9adb451e337da5000a0610,0x53d1c7a5235fc2323ecd895c9f03986e2a9a3b6dcd396e5e2d99076f6c83d762201e402f472e9193c2120a06080c04,0x25a7cdd503648945024763abbf2d9e5abef5a37595d5abcf807e2c60b0aad07692828a6189b1b9a8a1080e120a0c721004,0x1573718abd33876217ca1ee6420e64d1e079c1386a4049529cacc0e100412,0x1238e5b1cb4fa623377c0d916569b3d453187fcf70a8764f68078399efcda92778248077dd0c080e0a047200,0x24c976ccbf05a1d3d5e5c3e4c0d554887c5a83c38c6e9a26cfd28a8a7f88f9eeec0a0608000e,0x9c37e2544b65b726ccde1915ef96ab8a510c171183d1ba7a6b5d2b872ef70d9090abdb274bb5839b16d6ab5c5cd9f2b833a56fe68786e3d5b3a1122bd7cacce94d719ae7a4a0a20e2a0818040010,0x22aa0bb41be2691834e2fb638aeed253a46fa475d52a93e3a3c807e8206840a0c040008,0x37eb35db7c852d297272dfe0c7c5a1abe718565d1f78c3791c32448eb88ef644c43aa08bb349e18d5278982f0b1e7caecf61254a4d0e8f0e1a9c22c41d807e821a08001006040a0c7212,0x7e9542e9e0c2cad24862e0d2e7a597517f0d94b6e6e969f5022024bd7abbf22f65abef52d8746eb2beb2fbfb2ec13ae0d250514c3129231e406c6e6aec996ad807e8204060e08120a0c00,0x11c49769e852f49a27f87a2cd755d2d131c6403c805e8e618a5d001204,0x6cd168748abe7349e16a0aafcf7b9091d849529c2184f6c900f20174722f6836c55419718b483d798623966438f71c1807e82343800100612040a0c08,0x4705d4f7e97a553e12b6cd4b9ee946dd2baf57eff8a49cc7a04613b05b3b0abef807e82ab4befecbb1494144403c805e8e618a5dec120406080a0c00]
def reason1 : Array Nat := #[0x488095057878c6088ab578e82f2116f54436591200060410,0x39298782993d007972bf44294f8f76a211cfbf47512a6cc800e05116f94016af2cba9b220d7c2d3c418fa2bf349eafff61254a7b3916100120c1a0810,0x8e270ba26a00ba640066c803df9381204,0xaa2607a0f25e37c1580e2c644c98588b8c679fa29f2d3e3a20eb0288aaf2c2d323e8afd817458065f5f7b9091d8ec8c61ad5264a24320d0e0807901610a0608120010041a,0x13216263d7e983a9617577a066f38c8f3a9f7c0944225c501dcec6e31db76c6e6a86201e400a06121804,0x226d3271b0e3f22eb4a2d6cbdf975738121004,0xaa2607a0d1821da18,0x8e270ba26a00ba640066c804dc160b8b1913261660b50f06828e3b4565609f3a647d8174581f78609f566f062cc631cd5aa92588e8f3ed2890c83438201e40120a06081004,0x1534ea6bd4d991332e0e927d347b22568e22efcb7294e2c384c113530e5345025937d3fa648a0d0298b2a2a2b05fe92eae5d4c1858c8f1707bd12a62ff0304c461e6d18b63deae946fa6b6d3b6dd2c1b5658170d9118abfbfb7b191b0809d34786e1e704e1a9032b3292828a350c0a060412180810,0xa863113029fbcc8bdc3b5b3f2a5ecdbe5a6a444d7a5393d1c49b67cde761f0ab7642e667500f06878fc666db5d16092300a9420e0c08140a0400,0x1348c745,0x1a44cd7e33d299fe214f4c0711a15da7036a623fe24d6226dd3181144e28acb11b9a927c4519f972b1b46b68d8e0d9248d1e203404180c001a,0xdb66b70402f18b6fd2236de3fd84802c0599c8cfc58b9f5885591d91823042e9e9b4dd2c2baeb0dc8c564eb484af34a4a0a21e200c14040a06001808,0x1c84c0b89a352a486f680d4fc6e05c446c36be1fdb0ca61c96fbfe0044158285a180006040e0a,0x558b9741b08d7584618a2cfad91823043b4e06db828c723a2c9f597d05d6b0cef158285a585ffe9c73795313887a68f45a40b09c5ddfc1eaba952b08cf9ece05624d400040a06180e08142a,0x12e1e40d2a3c81a3e977b65a9cbce139498c858f57a63b0e53fde423c4c7819613556098a489d91140c0455cc646569610b1ae9e9adb4dd2b47a828407779208a9f642ca7468790da2d2505146a8490ef2609a3f48a7cf9eccacc0c06000a080e18022a04,0xc5752b134a35b6eee9ad0c5bd0ac3b586e347cf936a7d99598484aa12c23040e1a00,0x2368a25c6cac6d09bb8105b1f4eb0bd318b4f92a750996139a2b03bc3e3a3c4224040008060a,0x59aaab0643a328c5e98252a326dd2186c38984a3384eb10dd80f7caaac0ef0b399f6e0197594e82f385df3686687848846cce35040e182a080200,0x28e9b575f4e41ac33426f1ff4e39bcb70ac1c43d34b8a22d8456971dd5623ac273d57524040e1406002a,0x26cece2fc134abb17c7814b8758a4bf3a2269b305c41c68cc68c53f4ba10d6ad1f01156a0a1091a03b90457221958990fb3e594e8d0f091092136671ab73bc982427c996d78cacc0e0608000418020a2a,0x528d49f545ba2c52e2b13c807ac4bfeae415600d820b326608c2d1edcada0f7c1f1838305cef06c2cd7f9af764587eb08c5e1ac1f57c74941444c97dfd97a5d8040e0a062a0800101a,0x2ce963b7b4575f52838d179918b54de43491c2807e8210020406000a0c,0xef44a58efc19d535edaf4219a70aa58ae2a9b20ef144b27b3027f2cac5f5324df8626c6e6ac45238201e40c2121002080a060c04,0xa74f0e5c247bea6d88c5aac33b5537aa54349152386c6e6a2c41d807e82020c0406000a7212,0x90f731d7c092433b54a1cd36c74958fb8cc48e3cf271f560e062cc914cd5aa623a3c2890c45238201e40995a94800040e020c081012,0x54536778dd558688cd2c63a255962fac5b6c6e6a0e08021204,0x9cd739d6737e9db44baf90cb4e66d16ee8c8d35b95aa85841cd17bc4a9b8fc02d534e61a5a695ce5f811f8e563397af21a700fc58c1611193075b1b9a8ae3a91c29231e400200100406120a080c72,0x8c5b412eaafd0541f6a9fc8a1a2474476897d399b72946462a9c258848ce54c26321632719921642522deab0cbebaa6f7221b4e9fa48cb24cec3637356207b30c55080ee75174713a7a1880790148e00020082818850410121a,0x2642c4c64a623430a060210,0x30cf6b389cbd05cf0602,0x14dd69bbd56f9573445059aba080200,0xac7756,0xab930a66695fba3958deb1fd63d962c732d0faccea2d6c5d1c4e9e456d50f619635e23236104c2972af0dc3cc470607da9009949529cacc081202041a,0x1cc4e99e52869c490c70c49a45302040e,0x5367f8202a6bdb5ecd2c87e0a255991b149e1bb99b5486a665d4240e0208040c00,0x96263d644e1a432b439da9427a747d60ad5a6a568c48bf5a73fc48588fb321e1efc0a6f8606040e020a,0xbd4e1668612a9eed15561546f9124ef4566a0385019ed3a40fa7b20e948d0f10921e05624d486060a0802000e04,0x2a93d52d81539062069381ab8f4395b7baa9803ae651592668ac8f560d4923815f268020a06040e2a1a00,0x88b7ced8eaa5f9a70d38ae562cb154fbd4e4321bbfb9fe2e401555f06b00e57674a580b44461f3e212ecb55a4e948d0f10b815b514192164250d4907880600818382820508500,0xaa4f54b606de3d,0x9c5f4616a9acb1525a32f3a5e0691ef16e65c44939d221c22f8395c1aee52c220a738153593eb09aaa97ee4a0e7dc7a5ceaab4600e2ab95c564d9ea722c95428e057c9a3195e648590943524061a00085841008283850852a,0x1cb5d8b84596bec34f8b53a523c420006080214,0xd758234b29ceab8d64fa52a97ea8f7553007155cae2b29cb1ea73d9d05cb4385114698673394711116b28c7941e848261592f242cfd4704a89fc150d4e45f93412aac486d4d08202818103861c88502001a,0x29a9d1739fe41bc3df8020a06,0x116323cbe4c324ca555ae88a6e3f0536bd020a0608,0x5657977b,0x16055379c719c59547beb60d9182693189764a0296e82b2dd659ee732348c232912d6cd2cab0a060e025e0408,0x144558e9ede4835186f34827deaba719cb9fc47949567aacb200bd6149f9955b634a6eb185314dde328157367fc455cce25aad74b4e239ad7d440c5f7011f8e565dd12ad95980cb4122c8b5e060e02040800,0x800302,0x800702,0x818b08,0x75108,0x82471a,0x825704,0x825b04,0x825f2a,0x82632a,0x826f02,0x48902,0x827702,0x827f02,0x828302,0x828702,0x56502,0x829302,0x829702,0x75902,0x829f02,0x82a702,0x82eb08,0x82ef08,0x83f31a,0x83f700,0x840704,0x840f2a,0x84132a,0x841f08,0x842308,0x85671a,0x856b00,0x856f00,0x85770e,0x1ba08,0x76d08,0x858f08,0x859308,0x859708,0x859b08,0x859f08,0x85a308,0x85a708,0x85ab08,0x85af08,0x85b308,0x85b708,0x85bb08,0x1f21a,0x86df00,0x86e300,0x77504,0x57104,0x870704,0x6512a,0x870f2a,0x87132a,0x871714,0x871b14,0x874f0e,0x87670a,0x876b0a,0x876f72,0x48d1a,0x65900,0x49100,0x881700,0x883304,0x883704,0x885b0e,0x885f0e,0x887b84,0x4951a,0x889700,0x4f100,0x889f00,0x88bf04,0x88c304,0x88c704]
def reason2 : Array Nat := #[0x7792a,0x5752a,0x4f514,0x2243d61,0x891f0e,0x89230e,0x89270e,0x894710,0x894b10,0x77d84,0x896784,0x897b0a,0x897f72,0x898f1a,0x89931a,0x2265f39,0x2266f39,0x2267f39,0x89c700,0x89cb00,0x89cf00,0x89d300,0x41900,0x1d400,0x89df00,0x89e300,0x78100,0x89eb10,0x89ef10,0x89f310,0x8a0f84,0x8a1384,0x8a330a,0x8a4304,0x8a4704,0x65d04,0x5792a,0x8a5714,0x8a630a,0x66172,0x7890e,0x8a8b5e,0x8a9b0c,0x8a9f84,0x4551aa37,0x8aab12,0x8abb0c,0x8ac30a,0x41d72,0x8acb72,0x6650c,0x8ad3d2,0x8ad70c,0x4991a,0x1d800,0x7a510,0x8cb700,0x8cf700,0x8d1310,0x8d171a,0x8d1b00,0x8d3700,0x7dd00,0x8d3f00,0x8d4310,0x8d470c,0x8da31a,0x8da700,0x8dcb10,0x8e071a,0x8e0b00,0x8e4700,0x8e7310,0x8e7f00,0x8e9710,0x8e9f00,0x8ea310,0x8eab0c,0x8f1f1a,0x42900,0x7ed10,0x4fd00,0x4a110,0x8fe384,0x8ff300,0x901f10,0x902784,0x902f00,0x903300,0x903710,0x903b84,0x904b0c,0x904f1a,0x69d00,0x59d10,0x90831a,0x50500,0x90af10,0x90bf00,0x16800,0x90c700,0x90cb10,0x90d70c,0x90e30c,0x90e71a,0x42d00,0x5a510,0x913f84,0x50d00,0x12400,0x6a500,0x1e410,0x916b84,0x917f0c,0x918f0c,0x91930c,0x6a900,0x14200,0x43110,0x91bf0c,0x91c70c,0x91cf0c,0x91dbd2,0x91df0c,0x6ad0c,0x91e70c,0x91ef1a,0x247cf39]
def reason3 : Array Nat := #[0x91ff0c,0x12e00,0x920b00,0x920f00,0x4a900,0x921700,0x921b00,0x921f00,0x922310,0x9237d2,0x923b0c,0x924fd2,0x6b10c,0x5a90c,0x925bd2,0x925f0c,0x1c00c,0x926f0c,0x1c20c,0x92770c,0x1480c,0x9287d2,0x4b10c,0x929b0802,0x929f02,0x92a302,0x92a702,0x92ab02,0x92af02,0x92b302,0x92b702,0x92bb02,0x92bf02,0x92c302,0x92c702,0x92cb02,0x92cf02,0x92d302,0x92d702,0x92db02,0x92df02,0x931b14,0x932708,0x932b08,0x932f08,0x937b14,0x93930e,0x93a306,0x93bf14,0x93d714,0x93eb0e,0x93fb06,0x940f0e04,0x941312,0x941f06,0x942312,0x942b060a,0x948314,0x9497060a,0x949b08,0x949f08,0x94a308,0x94a714,0x94ab14,0x94b70e,0x6b90e04,0x94db06,0x94df0e,0x94e312,0x94e7060a,0x94fb0e04,0x94ff12,0x9503060a,0x951b0e04,0x2547f3d,0x95270e,0x952b12,0x953706,0x953b06,0x953f060a,0x9547060a,0x954b0e04,0x954f1204,0x95532a,0x955706,0x955b060a,0x955f0208,0x5110208,0x95670208,0x5ad0208,0x6bd0208,0x95730208,0x43502,0x6c102,0x957f02,0x958302,0x958702,0x958b02,0x958f02,0x959302,0x959702,0x959b02,0x959f02,0x95a302,0x95a702,0x95ab02,0x95af02,0x95b302,0x4b51402,0x1c402,0x6c502,0x95c702,0x4ae5aa1302,0x19e02,0x95d302,0x4b90e02,0x95df02,0x95e302,0x95e702,0x95eb0a02,0x18802,0x95f302,0x95f70602,0x5b114,0x6c90e,0x964b14,0x96570e,0x96730e04]
def reason4 : Array Nat := #[0x4b3daa1f,0x96872a,0x969300,0x969700,0x969b00,0x969f00,0x96a300,0x96a700,0x96ab00,0x96af00,0x96b300,0x96b700,0x96bb7c,0x96cb0c,0x96df7c,0x4b77aa13,0x96fb0c,0x972f0c0a,0x97337c,0x97372a,0x974702,0x974b0c,0x97532a,0x975b0232,0x976f7c,0x97732a,0x977f02,0x978b0232,0x979b0c0a,0x979f7c,0x97a32a,0x97af02,0x97b70c,0x97bb2a,0x97c302,0x97cb0232,0x97d302,0x97db02,0x97df0232,0x97e30c0a,0x97e70a,0x97eb2a0a,0x97ef0a,0x25fcee5,0x97f702,0x97fb0232,0x98030c0a,0x98070232,0x2602c31,0x98132a,0x98170c0a,0x981b2a,0x981f2a0a,0x982300,0x982700,0x982b00,0x260cd6100,0x983b7c00,0x983f00,0x984300,0x984700,0x984b00,0x984f00,0x985300,0x98570c00,0x985b00,0x985f00,0x2618c3100,0x986700,0x986b00,0x986f00,0x98732a00,0x987700,0x987b00,0x987f00,0x989b2a,0x98a30c0a,0x98a77c,0x98ab2a,0x4c5baa1f,0x98c30c,0x98c72a,0x98d302,0x98d702,0x98db0232,0x98f70c0a,0x98fb7c,0x98ff7c,0x99032a,0x4c85aa1f,0x991302,0x99170c,0x991b0c,0x991f2a,0x4c91aa1f,0x992b02,0x992f02,0x99330232,0x993b02,0x99430232,0x99470c0a,0x994b0c0a,0x994f0a,0x99530a,0x99572a0a,0x995b0a,0x2657ee5,0x996302,0x996b02,0x996f0232,0x99730c0a,0x99770232,0x997b02,0x997f0c0a,0x99830c0a,0x99872a0a,0x999302,0x99970232,0x999b0c0a,0x999f0c0a,0x99a30a,0x99a70a,0x99ab2a0a,0x99af0a,0x266cee5,0x99b702,0x99bb02,0x99bf0232]
def reason5 : Array Nat := #[0x99c30232,0x99cb0c0a,0x99cf020a,0x99d30a,0x99fb00,0x9a3b56,0x9a5700,0x9aab56,0x9ad700,0x9b5b56,0x9b9700,0x9be756,0x9c4700,0x9c670c,0x9c7b0c,0x9c8b0c0a,0x9ceb56,0x9d1756,0x9d1b56,0x9d1f56,0x9d4756,0x4ec9a9d7,0x9d9756,0x9d9b56,0x9d9f56,0x9daf00,0x9dcb56,0x2781ee1,0x9e0f00,0x9e5f56,0x9e6356,0x9e6756,0x9e6b56,0x9e6f56,0x9e7356,0x9ea77c,0x9eab0c,0x9eaf00,0x9ecf7c,0x9ed30c,0x9ee77c,0x9eeb0c,0x9ef37c,0x9ef70c,0x9efb0c0a,0x4fb3aa2f,0x9f6b56,0x9f6f56,0x9faf0a,0x4ffda9d7,0x2809ee1,0xa0730c,0xa08f7c,0xa0930c,0xa09b7c,0xa09f0c,0xa0a30c0a,0x5097aa2f,0x50c1aa07,0x50cdaa0b,0x286bd61,0xa1f30c,0xa22700,0x5119a9d7,0xa23700,0xa24700,0x512da9df,0x2897ee1,0xa26300,0xa27b00,0xa29f0c,0xa2a300,0xa2a700,0xa2ab00,0xa2b77c,0xa2bb0c,0xa2c70c,0xa2cb0c0a,0xa2e300,0x51a1aa2f,0x51a3aa2b,0xa34b00,0xa34f00,0xa35300,0xa35700,0xa3770a,0x51c9aa37,0xa3af00,0x51dfaa07,0x51e9aa0b,0x28fcd61,0x2904c31,0xa4232a,0xa42702,0xa42b00,0xa42f00,0xa43300,0xa43700,0xa43b00,0xa43f00,0x5221aa0b00,0x2916d61,0x291cc31,0x2922d61,0x5249aa13,0x2928c31,0xa4af2a,0xa4b302,0xa4cb02,0xa4cf0a,0x2934c31,0xa4d702,0xa4db0c,0xa4e32a,0xa4e702,0xa4eb02,0xa4ef0232,0xa50b00,0x52a1aa3b,0xa55732,0xa56700,0x295ad5d,0xa57f32,0xa59b7c,0xa59f0c,0xa5a30c0a,0xa5e70a,0x5321aa0b]
def reason6 : Array Nat := #[0x2999d61,0x533daa13,0x29a4c31,0xa6a32a,0xa6a702,0xa6bb2a,0xa6bf02,0xa6c30a,0x29b1c31,0xa6cb02,0xa6cf0c,0xa6d72a,0xa6db02,0xa6df02,0xa6e30232,0x539faa2f,0xa7430a,0x53b3aa37,0x29e3d61,0x29edc31,0xa7c72a,0xa7cb02,0xa7db2a,0xa7df02,0xa7e30a,0x29f9c31,0xa7eb02,0xa7ef0c,0xa7f72a,0xa7fb02,0xa7ff02,0xa8030232,0xa8470a,0x542baa3b,0xa8630c,0xa87b32,0x2a29d5d,0xa8b732,0x2a2fee1,0xa8c332,0x2a35ee1,0xa8e32a,0xa8e702,0xa8eb02,0xa8ef0232,0xa8ff32,0x2a44d5d,0xa91732,0xa9270a,0xa92b2a0a,0xa92f02,0xa93302,0xa9430c0a,0xa9470a,0xa94b0a,0x1529ea8eee5,0xa96332,0xa9770a,0x2a64d5d,0xa9970a,0x2a66ee5,0xa9a332,0x2a6cd5d,0x2a71d5d,0xa9cf32,0x2a74d5d,0x1418eaadfe5083e424660bc27a951d553a4f3364e940d8fbb1e394245671bc69394e3b81df1a24dc4e65a7837f52278f2ca9d8e7d93fca46d4d2dcc7a30caac60b875b844f05ab0fdbc120e10597f0b51c7e,0xaacf5566b2ddb1644d93da2a8b1f7b555594395659e0abeb15f62b648dafb3707bc63f625088723a7820306d6540715fc08160e0cb56c0745165fac8b1c7e5906b14c4123571c8,0x34aa820ac4a689e990d4779f5b488b4b005f90a418108993bf26c2e8b,0x1ef415b0764c71f5a481ad22514d17fa9a10dc3e4d531f109aa7222a14546316adc3e45e600e0d0e9989c2b18335d05060422d8,0x1b34619df4d2116512a0c2e3145bcc80495a464d2823ee4c620cb8e96e26cc0d055a58393601a0d04228038343a,0x56f7f416dba655ff96ffa68811631,0x2ec971f05518bf7aaf2c22c029614c718039848dc6c0fbaee72c762bafe907184bf29620bb50600604228a,0x3f4dc6c8100789253a47716705e6e3ec93d9478c2b531f4ccc5d711addf88e8455be11509bd8c62dba56dd2d43c601e2092808c8eae38343a,0x55340d930cc86215856da6aefd81596176657c030ce68255fde706874504c5db174243a9887800e1060,0x88b10b99e9867faf2c87502c985c0592298d03525b91b717d2d41048dc860bc5798c,0xd22089401a4dd85ce2b7134155d5e0372bd2d41048dc8d8060422808eae38343a,0x4779b1a3d0122ffad30b4431aa5ed2d6016857d66e34039d88aa1849a42917b577e5b0d9119024940dc7b372f38343a5fde02b3cb584c4e834108878824993bf26c2e8ba8,0x549afd99230bd02984a80acb1025a831c749fe93cd299824f37c66ecd4b99bd752d680b6f3307a1085c46d4dda918cf319d61ab653cb4d658d2fe369f6348953266a3e2cb4f7579760c2a2bfcc245807daa137b1516dd390d4ec28d925e8c85f3d6d3e78663c60060422,0x1582ea2a37d374d04a80960f4f50,0xe6bb8bd7c304be252f37bbb0b59363459c179b9d89ac2e62c0fba2b448a1bd1d49b19af4b82e5a92dcdda9db603842f5a8146c92643e78663c60060422,0x15bb670ed7a3ab9bc0f40604223c60,0x54d7a9a72266dbdcb8197074d1fd17c8bbd39da73308334ad30559451680fd2dc8a0d1908c9582e9694b24830b191edeecad8ac2d4c5e988d48b6390249641e6ee3515a9fec321c641b73f0226dd0d9993d1b99deb50283c0c029e36100233cb6092226a76584c4e,0x8ef36347a0245d50c331b35b36b,0x70131ba667f56ad67946e97c13458a0bd4d10a5fd1c3a37b471ee1fa8b5f165c64a6d6fc71ea4212a81566c9cd923870a0f1c721e0836101a33d7671eca6cea3175181c,0x118a6838fe59c534da0cb46d79cd1a8158ac6c5948c56b276539cd55358a960377503c182452160449a24a0406,0x2ac5d00c596672ab153c368c79fd339a95973704d161ff766a7aeac33f34653e425ba9901b38d671cea93657a29c2304561f62830bbb3771d85462d92160449a24aeaa8,0x1905627dc078da3453526ac3c5df90135876dd5d211d98d1f0417d46d4d49a86a76181cb6,0x2ac3ea9ea6ea6128cdd63f7089e2b03ba120e101c18,0x87a505492ad0708e9d,0x1d75619b353f3558b901b38e671ac6540aa4e21e8a7d2caafb425656ebedd8c1018dd85569262e485811268928c518,0x1683527dcabed59bc82cab13c807b7679caa407155a560f7c1c1b60420e8a375b584c4eb6,0xc4297fa62017a0c8dc777e536cf9b6efe2ca2c20f11a33f46403d66ac8c05564f54e8aac3d6131397563f7089e26734c56c83c1018dd,0x430d9c27033fd4332dbb7992ba3c5dd9bb8edb0113,0x41efac4f0845161dab136ee6ac7d319c82368d1b2923365c048423c9db8d456a7fb376b6a76584c4e1882b6,0x9c374c4c96466caacd99b60a2bdf9046d1a3652466c890bbd93b71ec0e6e79570eab5c5cd8933327a072b7f3c10371ead9dbbbc15b0bc31c186e8eb0989cb6b53b0326b9c4123571c8393e729ce4db70b,0x4e6bb43f39bebdcd412ebf14d20bef16eefca6b7be42081f9e8bddb15b6370b530fd8317762ced05f0269455633c9a434ce0d238ea017e5d70f104931bb475820d0422,0x2ae4c299b417c0455637ac7f08640670ac7b5a17b6ec2c68b382f17ab4f4be7b2377fc2450781b911d161ed84009b0c0cb3e48896dd2d46a76,0x1591ea4ac9b18a24a,0x87a5494343183f0769dc5fd489e3cb2a7b27f0b56c146f0e2d587e8c1bbcc54481bb871e083f0e1d24c5c91b4dcc7a302eef1d,0x10266b27c23f8153,0x1b04218c9a32f17c72eaff754ee8060d5ddae3b5b7964d1169c0d7759547eb1db6f1e089fc5195a06059f777e01cb42595bc83103595bc5c2ad0efe0723d1860449a24a,0x3e0113eaca7dc36335e868115951a7ac0cba6d649a933afc0e142dff262e18,0x13e556ef010cc8cef598ebb29f1a144e9e0d3998f266b2a7182eacd921d6d01fc5a565ab60a3797bc120e3c107e1c48da6e63d18,0x5abb8b0227549759e2aa6b3f5a00bdb78f201fdc06ac0a186736766072d95bc831035b3eb66dbcd942dff6f26c0930925d1eb43b18a24af81c,0x2ca2d54d9e2368668caa3cf3fb1734ce6a4d81c625b1ef20ee6cdd675a42c8aa2aaafadaaa87,0x5555fe1b272d451bd1c802fb596ed8b22a8b1f755650e55966beb15f21164970dafb379f7e,0x4695639b2406436249903fed0ccfefb437475567ef1626320148c7dd9fef0a3e080bed56583362ab6d91b4551aa6d55540ab9b9fc14dcdaad7685ed07d667accb04f734a2accb7a75916383094bbddbc1b77b3946726db85b53b0326b9c4123571c8,0x4299e02b976e7fa5a8d4ec28d925e878c05f3d6d060422,0x2dbdcb83a9a74c5ea6bef948899d9b6440925024edc7b37af460e85d09684c72158d3016c65470082b52edb2f35e3047a7b92e898bb6466f404a6dccea01358a0f0300a78d84008cf2d824889a9d8f9584c4e,0x622994bf9653222e98af0d526ea764580f9b80579cd1ff32c505d460ddba120e101c,0x5c1c94592494066e7eacfcdb00752bfe4c0ec2122bf84fbb8f598a1a3ca44fdc7a949a87e18,0x3693cca9e813d1f3a34d96cda45a152524,0x7317a4377079025fdc46f7fe011e4cabd02515a4ed828deec5d3b5a37b4b26b98c1ac99a22c1aeeb21a8d3566d636e199c952b4a03d2a5a29d0e5bdbde090708353b010b98c2ca7e1cb6262e18,0x4fe1f01fb32c267efd6199443b0423c27d6cb72eadf730e43441958323756e831f922d53194f909f05a3ba40e9,0x2d35d58be7207b,0x26a7dc1221f92b5b716aca35019beadf2ee99d7ad8f,0xa5d763d78c2b7d5979fff6f9ecd4c319b7c7f14fe7b3af68169e7f4d03b81abfe4b320b2ad8f6f86080cba3d21374b9b6f81c3146272a8ed79581126892a15,0xbaa329a27c60d49db318fc31e7e6a3e9d67eed08054e521ea25328,0x3802898b6236b946630b28b99caa3b5e5,0x19ea0b45cec77bc91958478712d96d3cb980d1a26cead0a92b2370cce56b7d724840406f43c,0xf33bde48a07e0789c4f0,0xa7971a65c66ce28a3d9d881b6808cf1f8fa01ff6b8281f7bc91958437e30c9e18ddbefc20204e30612f40e3c1098c2ca2e6d9b74f1a9449a2,0x1502e5c6d405ebaa6fd425b3539e56af406a7d715a9b3ab9e47df8fbb56c66a3c65683eee4259c9c837e7406fb65ea24b1f4e6b4dbe9b53b3f0e5b3023864e9244c59caa3b5e560449a24a262e18,0x11a36d670561d8b22928d89cee51b6,0x17d6b9568e9eb36b2fdf1a11ee6ceaa4a48b7fe113c120e101c,0xbeb5cab474f59a11,0x43950f22c089ac4e602519dc36847a1a0451a7ac0cdfdd7ff89a731dedfcd01bf7f2a241c7820316cb7fe75f81c]
def reason7 : Array Nat := #[0x4691b543dc55c7e2bd3428d3ee566f20dfee75f81c,0x4d86851d612660e3c10,0xaae33176ad8c7e59a8f68ee907006ae1fc935a6dffc78999a56ab2e4ba2dfac496a763c6a53e5e998c2ca2e672a8ed794728928e91882b6,0x38d02c033897b318a699dcfbd9f874d371dc802e7394b5f798c2ca2e52d5a5af8e6a1b66dd3c6a5,0x148558b87b3,0x7b1b44cdf3cc8be80055c6c3fbc3cfc79d9e0f4784,0x108465f60aff7975b17980c473458f7baab73c650bc6510cf817fac3342641c09d3ad05487ae03f0dce841c501c0582031ba307285a989fa9de561313a39a8641641f28c86d69,0xc025ecf1933bc0a7e1e38a1e4017396fb794b5f798c2ca2e52d5a5af8e6a1b66dd3c6a5,0x572837a7b99b40f4bd395299bda02f9843ba7439ce70270838a0381b0406f43c0b5313f53bcac262747350b20f,0x84232fb057fbcbad8bcc0b878ecb345809b233755b0dadcf1942f1a01f02ff9650990,0x5b39ae0f03a09167a52d190d970f1a5296556a1ddb100c14058a37ef4e5ea8a04d61d99a56e22c85f5959725d1702ed4ec7cbd33185945c8e26339046d82b6,0x1404e76a1dc4a1a80be147c5a813337c9642eacba2e07dc13b8234c6720b0371b5b0b8d05a6ca4989d19b2ea7809075993b71a8ad4ff6700f056cdecf79584c4e5b5a9d84123571c8379f1cd427cbd3395476bcaf0b7ab,0x22cca3828dcf2517cfb4b18314286cca651,0x5a3c12a564797ab,0x21c2420e0be591c,0xb5af9f45f9f82d12da05d2a7d1,0x398bd21bb83c812fee26d2c60ca03d7077e10c11786af90931b70e4391d10,0x15616aa2d1e5982dfb6326c63ce534484b8be3d7435daa773a5e32b40ba7ddc73ec0a1fe35b742641881acae0fe1101c1b8258a0ce0ce155a5fa8928e9f81c16ac262e48da6e63d18,0xaae33a5ed02ef71cfb0e5720b66dbcdb843f81c,0x4d9b8a10776c81651,0x1f443d175c07b443c34833e74220384b04550e0cc7ad65ba42d8a5cb6471951ff555395659aceb5f58ad9236bece11ed9b74605b9b58f16ac,0x51fd97a748b46267899a03fbeb859bc7fdf99e4ce84,0x1b49e2eef408fed7123798920ce418c996886d12c5df443d70a7868739c8ec2480202fb06406c556db84b4b96c8da38ca8dabfeaab82afaab5da0f82ab04f734a2accb84f16e6d63c5ab288fd59163094053dbc1b82b9c98aac23c4edcaa95e5377e5cbc2deac4123571c86a76,0x2e07dd17047e4a6331f16e09e41606e36b6171a0b4d949313a3365c049d48eb3276e3515a9fedbcb807584c4e6a768c,0x3693c5dde811fdae246f312419c831932d10da258bbe887ae14c1019b155b6c8da2a8e1b6aaaab3df3b055f5699aad7683f34a2ab65dc27fe1fa052c0a7b85b626ec53c71409467262ab0a88f18e4edca627ef0a546023f041e075c0c3810f04967c823b5a5ed0ecf56286b38d66facdb59aeb34c07f80fb01ee035c0558077006ee15da9d96d,0x104691034a3b099b8b9738a828302113713,0xc9296830b42a8d96f851305d9a10a5ebc66506980d2edabbf64465afe81b870c670c4fcd03d583ef04967423fd0507a7a4b127e971d5a5c818108805584c4e,0x49340c71abc7,0x3d0aede99b0896ed,0x15e0cf6a050584d309745386b70de6cc336df4c56e8c0602a49a7c5538343a8eae,0x2838fe515d6842d949d5a59bc8e5fd02cf3f265bfce58038343a,0x3de82a337dd9097ad2c0d540a29af29ae0102c14a4a7005c3bf453361128b8f4f9e9f4c85305465e74d1022c5462bcc0462e23,0x2bc6cb8430b28295348f658b9c530f7230b87b983e1ec35c8e1b2ef70e62091ac4b4e4e83c408906821146b10e022aae77be1856cc5fa14238343a8eae,0x7ed08e29546107171401ec201ae2e1fc55421e204438343a,0x2a8c61cc1ed21585,0x1e74415a74f590e9d1c3cbb6435f565c2e8524bc5798c38343a,0x9b2bd0ce0db3c58921a48731d6e22d29775a9e35c43a8032589eb78af319cac3a38f22257e87082e53,0x41f580dffa5c425984b1c47945d1309175fb16b88372740e1062445a,0x3c5f6b223081f26a69a5328a760ca2c355041e3f5b4abb22082a0ffcd15c52f43c8d2d4,0x10440dac7b07718f6b4fa660a8cbcc231ab9f5e365c218594a989247b285c1d7889bb9310e30973897524d3eb9dc55bec062142,0x19241d4b45355c0590e3f3c7d18fabc64dc79230ec5abe1d7298e2e26dc499c1a4746a751900bcafefbc6bb234b51c9d078803841891168192c4f5,0x211f8bf2d1df7de86cae42b67b30344ea80ae856b4a8b8f24578e7bbd15f88ab,0x10a535081e1f90a9b9697ad1ec69a8586a34fb35a831f,0xa935fb324617a05309501596204b50,0xbe2803fdd185ec6b58f16705e715633af2d1a1a5a8f8cdf3e78,0x10a42135535007b47b7c435698fec9e9f764d0982bde815f715ed20ff9486ac62d1c01714fd14cd844b76b8a3107b507fedea731574adc3640604223e78,0x154d030cc21585,0xa0073d86f88dbf08d2726c9ccd251dc666bbad8eef9,0x5f9df53908cd5125fe2f45eb47782512bf428b5ab8bbac60875,0xb2c30f2e288d3502429c4,0x27e9ef13998cd7e13e1ef4f8b0d7827dd5d2e529c260caa10e30c5c9e4a009238bf6cf7cdb0983593635505833db82f373b135c5bdd091437a3ad2136335e85cf2e0b96e2cdc9d0788038418910192c4f564466e963e78665a060422,0x72de146b211a4bd6a3ed42c7bffb2694dd9b0bb4157147da9a2b4e6297a1adc3c8d2d464060422,0x2d96f89a17c1dd08be655514a5,0x2346c34a4b5abba895cbd44963e9f357a825c67982a0337d0ac475,0x453001d5e8e5297871a655247e3410d47d1619b620f7f1ed628f03d80682248e34c4d716e2451b28ea4d8c9b8faf4b82e5b8cb718f90e43c401c20c40c9627ac13223374b1f3c33389f70cfa6a268203aff9d34b516995060422,0x2346c36a4a7b0eb1,0x15677802c8a03b24a33b08c402771e946fa2c32471b694bbad4d13c6b8b7281f9fc893632245c48dfb16af875ca684e35df53e46ae5e1b93d64669682713e00cdc8788038418968181088192c4f570cfa6a268203aff9d195d2d4,0x388aa402618c9f5ecd,0x250b5ef061e960e494b1e96e2350a828601090aca0e89584c4e,0x171c726df11f738348e3aae,0x350297a84252a8a649eb7061650ecad8ac2d4c468c5b1db99259c75a138e7521017f41e7ec8b61b46f20681276e17b7b8df70ce02ac2627696a3a7f00ebd37411e2044068341088ee19dc761a6ba2d95,0x541a562815b0373668bcd29a2ae2ac5b414181088192c4f580,0x96a708a04377ffb61de231461,0x1506c295682e0aa2a68ad62fc52f4380,0x58e98c136aae1d4d1bdc928e0c1de745108415b77f17e62ac3b48e3dcc558c6173dc7db8f39348699c1a1d46696a7f393a0f10226120d388b6d8ddb4ae3bd9d6560d0422,0xda2ab7ed5b0c158adb157,0x2fca722fbcdd7ac77a4374ed72e2a293756304fb5690ffca41748da6e5c818434833876d63459c11979b9925a09c7fe47f0f1022612d2b8ef67595060422,0x17e45f7df521c452689aac20ea00e158f7b6a1060f20e6d8ac2d4c3ed15d8b3b6abdcdc83e12d2b8ef060422677f878811195,0x18852ff4c9d4f413a3aa276330174798d9ad93fb36b,0x26cc32f36cf7024862c63ad243b88bbc5798c,0x70052e81d0959299675286aae44d29775a973651c87a12e0ab3064e1312c7b934667ec9cd8a1c6a75195cba8c2e7f21ffacae9f866f048703841f8914a,0x549347d91f7752afcdc10d81346a8a1616e7085edcc3f568dce21,0x1141641d704fcd9b750d34bb4f66903d4abc31aacbacfcf87ab94723698c7236bce62118,0xee012f58998922497915ed2c9ae0162c0758119d46f9065b9b4396f6f743024381c204a943b,0x3d8f95a044f7850712b8281d3cbef0d08d36c96c8dc7818f07cc84,0x6d278a67d02797f25c1a0866f66d88cb8c7c18a3c0b8bd8068224922b9273b4eccb92365ff0c890e0708143b28262e1884,0x6d2790da04f47ce8d274f36a1525,0xe62f486ee0f204bfb88e4bc5bc2b0228df29b439,0xa1b689e8e786a80d97051de28f63cedbdbb93386355975a747ce4eb728b7edc95c220391f3167262ab08edca04039e040c18a1d92a0f5f49e956900d77824381c20fc48a5246d35a308f10391728262e18727462445afe,0x17b4b3cd9afc79821b3dab43467e60314fa95302a3405332714c4216a5ed4ada559f233c2f0dcf4b233b3404f95d36ac99a9cec60914a82,0x5a4df503a708a040b2e30d59f920d0f71b6d28df546ae5b93d66961e20121c0e1062445a82,0x13f066bdd0dfcc0a21b842cc3650f2e09aa041d3c19b145f06fe3562eb393f429ea0d39cb0577f004b56dd00331e20bc121c0e1062445a7e42,0x5a918da7c34f06dc2b803146ad665ca18f0f1f41d1894373651c9d890e0708246d35a308f1041391728262e18727462445afe,0x2a48a4fa10ee34ab7a46825babd963eb15e18dba827500ea0bfc181384244bb045a5d7050d660bca02d517efa813478ec61d8c58463288650fca098b9c9d1707ae13,0xab436466e6d69a1a2c6c96f68f0782,0x10e543c8b0226b13980946770da11e86811469eb03333c1f12352f915ca78c4f,0x4f61a3252dd2ecb18032a02683927cc5a,0xb803ec78034f8116a5f22b9575ffe269cc4f8faf3b4eccb9537296b84c4838418968a098b9c9d12369ad18478811275f8,0x71020094677b8d26de81d51be288b0c59245676e36df53e46ae5e1b93d66961e20120e1062445a82,0x30ce4ccd58428be096283395f502c096e848384189116901a9,0xb5231b4f869e0db85700628d5accb9631e1e9d1c7d12869d6dcd9472b6cd2c7140728ee4de09c8ba46d1435a4c175c612e0067fce4e831acae9f8677da44a1e20bc121c0e1062445a7e,0x2dd2e9bf5881652f6d6ff3bab11a8156ea8287060109a366b64fec9ccea3175,0xc0b38e36eb009f8b2f669a6e3b39,0x1b49e2f4f419cb90838a0396f4cee7e1e630b7b28139902060cc83f49e95c9337b22f,0x4c151b3db2f7ff52c7a717c64b069c3e056bde809c6e716c67ba8ed30b4f5db4934c468c5b1db9925b59cb9a6978272d6346ca5288cd91024edc3967015613139d3f8788175121c0e1062445a,0x2e44c5f58fae6b90f5c38ee4d2353a8cae5d46173f90ffd6574fc3378fc196c39,0x5c1faa5f169cacaa3f56d9813b9b4391b183255893b1bf2872,0xeb0d4b27a76eb251bf1a5596a108a379772fefd4474a43124cd225397b28262e187274121c0e10625a1e2044,0x18440707ee47c5a6272b30aa8fdca5b66093681030e460c4ae92c49fa57ea23a58dfa43124cd212294e5eca098b861c9d04870384189687d735cc1b4aceb9771e2044,0x2c6dcc13550108866ec443518091e5a43b5af7f460b8b5921d6dc3f178b55ffe28269dbcbceae61cc77ed23eb9ae60d20bc1397b28262e727418f821ffacae9f866f0487038418969f9a56745f9a43124cb977a44a1e2044,0x5c29a025cb8171bfd043c4182ad8233596e597d2c7c625836c4e98edaf785aa441dd30f9cb64d15d8b3afac56c902edb6bece62c39265a572ef3c89520e0c25390b0e101e7262d3481d3415a6751195,0x22a9c247b348e3aae,0x80275bc29e808688e60b92cde9328b23a328ae26ec4d5b3ff3ca7c4784d353acf4c78ff21d84a188bd4bd5b1776dd222a1547aa2eb5075e6e071c10f82075df6bbcc51a299d03037eb34db007780e768489923c60060422584c4e,0x10436c4beed,0x6612cec50034a2d8224ae81413173008fb71505060422d8,0x332f10b1d674747ea945768a626ec9ffa647229e1dfc35b0298ea0c5399f52a64d3f102a88a8450912ba243eb83eb660682e3ab4b4202ec1810884d44489584c4e808eae38343a,0x13ca6784ca019e4f67fe8f5ef97243198647,0x2740ca018ba9dfda23b17b,0x436d848b137e1cfd798d5b823a3,0x481fae24937328b39afe87356e69e983589620a63a8222c5462d0c024241f21be349f0fa138343a8eae,0x81bd808cc358960ee3501f41c7af2303955c0d91ed6102d0c0d9c4bed995943a9531e5e3af12e43b48621c6129ee173dcd99797156fb018850803380bb1e20920e10601351122602358eae38343a,0x3aab9134b529e4795621e3e8901c38778d6a6fd5de6b94c71736ee68da11e20920e106044489,0x20fad5dffd322320681b87376706874bfbc7882484d44489584c4e,0x1717ee34e9229,0x8d2347b6cd87bf8a3d8059e68a52cbd54355,0x13d97beafbfcd7e17a7c609f74a538655087186058fb051c9459c179ce381a0880248e70e2a9229,0x9b8be05caf9f474a4f7f8fbc89f63e36896a5b55a139cb283c498111a8cb2ee55887b0db519f14b9bc1af81c301e73c950b3dde0f0c10f897c342019f3dd8064b13d4788248384111663c6064466e96060422,0x9ddb3b7fbab46b6c16706d49ad784c9da7a5454506907cdf3f4b9a7724323a28b,0x5ad3bb7b476fd21a35a3eb3836502de13eaedabde93dfea32cf9dd4fa7a8cf23361ffc5d594032a87969d0334de342eb539ab688e56b17b584c4e64,0xa28ffafa5a7ba2932667fed3ec7a7848b,0xa8cf2ffe8a4d465a96f67fedabd4b5982a6b6eb08228e14b5a7007e9ad5147b47b,0x852008438a753547db6af51e6a32d47ba8cf289e512da7d9334f7fa73bfd0e75dce9a6b908b17ad1edcd7942d42c35ba7d9af50875bf625739e019c05d89a88912b0989de8c88cdd2ce65f3d3e78663c60060422,0x9eb7325452854be988dd9102080c9db85ee6e78d19ba59cdfb997584c4e00479e8b0f659e0c08443c412426a2244b98f,0xb157b017ae543e6580,0x7f9486907b48cdcb728ae40e59cf5df23e8b0beb01dee6bc2968a69ad3047ab90c41c2d13cbd1150b6d6a1714af8f5f0eb62e9309027e8eb9e7135111e06e42004d8609222004644b98f,0x5cbbcf204fc4a903878408188bb1034403f606ec073acd31c4a5deee7bf3d684011b98f,0x332f10b1d67fd7d56346763c777891727c6e2df6150c085,0x12ec718ae08aa54e221a98d973ee508b775b96625efb018850a358eae38343a]
def reason8 : Array Nat := #[0xf8a239cc8785a43187716e5bafba788fdf62e336f5c1c573f6692c797678a25c2f72a0851608e4,0x29acc5bb933e2b00cc8ad81dd64,0xc031672d7eb0ac934626af4b96e4db7d4a987a78ba03bc6f26928408003aa3d11464a3a50885b2131e,0x1837950a5d7c0198d1b0222eeb238b71e1608e4,0x8ed328665b4c833884b230fe2b6cf320f520f15f86e82d933b8a296c49d0391a7eb9ff1608e464c74a943aaaec7a8,0x5cc98b2f0a3acfe00cc68d81dd641dfe2c5bfc20455a7cf21605,0x23b8c231a7d7638610502c145bcdcc9f70b2f9e3b67d810ba13c85b96625ef0851e1c2e7e5dde068e8900451928e94,0x1094fcab88b64ae3c2c19fe12b9cc853893770381c2e7e,0x2cc1c89591cbd052a6641ea41e2e85e695d0e24e86cd2590a068e89f4451928e94,0x23abc3cdb929f5e9020405934fba072c6f048ad68c6469fae87dd07c94700328288e173f1a03340e079c0578087,0x465ec7511697d875cc8dbd4eb3b44b24c821765aacb7c2ab660f1f8b5b5e60d265e7e14b0baf82d7f06686346c11ebbac93c2c25dc88843a0b716fc83c5d0d95384002000e,0x20abb00a705cfaf9e03384313e56776c76f8ed76c1ed82c411d3d6e1874849cb0031d671e02000e,0x4eb98b4bbd7b168964842ecb5c20668ab5823d,0x9ec716977af62d1ec911f5aaaa10fd9360c0e4093a631610af0d0b411627be9cb23a2f56f6e15d15cc17d71156229cf2be40ca10adc7d44851e2e86ca9c0a6f4002000e,0x769821e563af625c8ca486c892d550e511dfb2c62d12b8eff0686bc9dce1860127410842c9c96f3767ba7b0dec455e173dd1990a3ca8cd10385cfc80307c5d0d953802000e,0x9d062138db017e3c2c115e1234ac85389378802000e1c2e7e46,0xba37349624e8ec85,0x590bd2072c86cc05c83083a2b3ace7991d03c8004001d0914b4631c2e7e,0x8b7b3c3bee2018d20fa73c06c9b49c17ab609da60754b260a9e472f073802af77da36565b9b7f725d21f1314c2332d18d67391a7eba3f744e5f3d01d1181a35dde680c0579a075daebb4e89a54a102000e5466881c2e7e,0x13406683dd07b99b,0x2d14ca0183277f3acec81c597b9930a735f7a982531ca87805f814893e191d7928e9400451,0x49155632e8bcd70f8ee3165ec4ccdcf9db3042ee4bf5c215dfeb9add27e42dcb312e544dd0b9637944aa33440e173f2fef00451928e94,0xba1b37466e7e61546688,0x2cc1c89591cbd052a6641ea41e2ba1e6912,0x1341e542cd01a6475f3e692ca17b15774a6e96c4134f96224e95e89217d100451928e94,0x8eaf724bb3d2085e32265f74b624c0417cad065cded18df129e6469fae97dd25c947003e8ca40ac0cc51010e3c385cfc025c04dba47,0x390cbae89d6d02000e,0x147d6a10da3d9b0607274c62d0b414e591d17cc1e3fb255bdb85745790116c5adadc7bd56c5998f1156229c75383af06c6bcbd691ba3f34079081a3341ebbbd775d123c5d0d95384002000e,0x5591f5fb347be1430a8bba2b3abd445588a72a1f90840d8d797b11b017ee8dc0ff82132a0e6e7c10fcbb44aa33440a6f02000e,0x4b9367456a03e11905b4631c2e7e,0x168a60c500d7547aebcfd8d3975751ee2d6d479deab62d47d993f,0xfbbdeb8a7f0430a019d345342064e4eb7bb23bfd1140,0x4e13ea67cdc4d16cfa2a41b0d5feca7c3d943088e9cd5a16829cb255b30a16c093c7e6c102d6c85ba80f4ee61a3c345b17f286f84ba7bb25d3bab7b70ae9cf216e3a2af5fae60af7f74dee9ac851e1c2e7e00ce80307c5d0d953802000e,0x2e8ee61,0x139be6dee39305a1fb15774fea8cd1024ea0c85,0x277dc311f4e780f69382f04ec3aa593054bc1ce00abddf68d9596e6dfdc984665d21b46359ce0eac8d3f5d43ba6774c6026c04bba47a54a102000e5466881c2e7e,0x5bd73f7d8d0fe3939be6ded6d546688,0x2bc9073261258740f38b1672345e59faea3e7bb98c38b04720f0e173f3a8b,0x5c9a417aec88bcd8040901934fac735d4b1180ee96c4834790a77527251c00fa328288f31b317f6ea2ce008003b091c2e7e,0x9b0725cb18bb27416906ac19ec742f6d09c81a72c8c00cba8c070d1ee99d01d4baf83c24099ba8b1c02a54b80078a17e0e,0x2b288eb321e1e90c61d91d96f3,0x17a5b139d672606ed580b63b233d7,0x8ed72da6213c8c3acadb3cc83d483c5d51c04333c3,0x2d89c99e9589c58b38e17329b,0x7b2788dee754eea7c5820b85b66bdc21618a99ebbaab,0x84a771166a8f0b621646e1206cda318937215634bc95755e246e8cdcf8c2c97c71524a952e668e678782b29b62872950bb1e89010f0d4cda6d45db697,0xb6556b2c1768fe6c8cb5d42435ff60b49b244d5d8525384e3018ed7dd46f2cc56516c4edad6a6c9c28559f7adff2a617717576d,0x6c12435555384e707ec9762e41536014393958c5943b,0x1104d36787dec61d8c533647a86bfc4359227e6d1b5e5b607c4f6186fa6602038ea81a583536c354789e6211bdd5da7f3025853d591f90b6474f73ab756f6e14ed98e54b3685c72f67bb0ab717576d,0x86a7297eea7db85821d5ff73ab7a2485860b8e5ecf7659aadedc29db32a1ca966d46617717576d,0x1724f5400d80598a031872de6caf706539eec4470,0x155d66d3cd91ea0b4f35fe0d7da4d9226ab4a3d75a41af2b2a,0x63534f66a8dcd1a0e8fde5103542792411b230b9f4ed5f5b2f944708d15b84dea0c75962e2c256b2e912c2bc18d1b1936e4a82e397b66a3592cfbd85,0x595495a4b8c065f7514bf13689,0x4d47c6ab0ccd3d96137342738f3f1f7ed98c21b9d69a61fc38c4fd984673f7e42b7254c2ee2eaedbb82ab3b7,0x2c06db3faeb73612eea06d1e5bacf6326eb5d9fbadf3dc8242dfad832f55bdb853b6655b8baa3952cdbb6a23ac3,0x2517ec5504e84a01ce94178604aeb2d225d922e1c28b945de506c48c70c394616118d8c5943b6326547aee05c72f6cd46,0x6a9b1cabe62eb7d7d084e459c176595758fdc194dd6db8223ac35caec2ee4f7623c756f6e14ed9956e2ea8e54b36b23f2176d,0x2d20ec90c2e4e8d8b9b216a0720eb7974e58c5b18376595ee0ca67acf762b7b70a76cca889883218bf7c3472a59b431bb23f214bd,0x492c12d4603b47f6906182fffa9d69b28b5c5ed6b530ae12dff,0x1d458fe6c5c918e5a30b480ebeb65f086e137a8335d1826d72ecd46,0x10d8611fc4c5877363bec68c35f00a75de88ebaec967deeb9d8c9813375c6adedc29db32a617717577072a59b76d,0x9eb380565a39e122f7676309019b46c16a2ef49aa759d75,0x2106d001e783db64600675ef08932c06322bea5044d,0x1803f0ec58d33b8e220d81d42f862345fe0c3c5b1921f9bb04d56976903f2d50e67c4cd986f8027680e34fe6511c1a98468adcebed8c390a24af818a,0x409757611a08b3aff3d6c8e9,0x534d881f8b3c1dafd138886b7a4fd19b03d436366a9f9bcb4f89b0df01c67d4c090816646038419a059f2f3ae732b03b16c62d4d1eda3ef6ad73cad83235107998a23dec34bd,0x252fc7898e204b493080c163a2de684800eb97310224e4f1880d7bb3d1003bad115a66ec0d59d83b2bc08653a25858a0c6ec8fc852f472a59b48d44,0xb4738045ee7acc9159b0630d5b45a41bd364bab767df84b7fc33a9945fc797a33bb8449961915a82b8bdad6a615617717576d,0x4f3a04271b65e93f466c0f50d8d9aacfada4dc022d8d1f3b56b56761f96861f0bea6196ca2d715b5ad4c2aec2d10795e1a3952cda5eef6e2eaeda46baf3,0x29a5c40f5d9e0ed3e8,0x631c468fe0162812cb7da9c295e99c5d8bb63326580c6457d4eb4d41135188d,0x162c638b81310635e788fec5bda8537c57019418149861b93da4c64e21b2627003b4b6b8114475ae6241f457636424d909b1872a6148d7012,0x10750888e988303d1bb17e846,0x4a59c7a76a71725d9187fb4e57d2876ec846822cec7d8523595,0x441cb99e3b23e880,0x49eded014e0014b88f4bdb38b92ecac067a72c30d8019b199d732616a6b13cb55b2f48d,0x12d8fdaa01303ad8cdcb9bb2b10224e4f1880d7bb3d1003bad115a66ec9d59d97d2acaf02194e896143c39506372f48d,0x150a66cc04ced6cbe511c22d5d15b9917bb1b80a55852356f9b3b7103ce8,0xb8231e7e4cd98d3138416d76e5aeeeb4fd231f20867f0cb1c85,0x59138e27689a6dd4a13c3025762e8f8c423ab322f766e99ae01d9dd822d7633e25cd319881e7417a8cc291abacd9fbadf3,0x1137a9b83021a4fb663a547dffc30e3f220cfe86b0c08db163044d35b123,0x701d80697603c6dd9dbad34c6718883ad708ce78ecffa1da1b3f71556f9bb337626c2ee2eac5323f21472a59b76d643e46baf3dc,0x168ff62862cb717ffd5b54abad313673e071297c841e9f43c569c58b1b92176e7917962fddda3baf3c3472a59b4bd617717576d,0x992e43ced49c99a8622e2236d76d7e1ea7bf52767e5c9ef80235fcb6c50740ac0f89a16c30df3ab870101c61844ac0d2c1a9b8db62f61e2e3c3c7758bdfe148d1fef84b4633b7676dced58e177aa3e81a7017e9d1c1e5822f129e250d3ad90ab1d2634bc49d92b76bb4b4661698ab7974fee2023c85a27797576d,0x520c9cfbba67d012c806064eb7ab71e00ed9b43f28470b9fa3939be6ded6d546688,0x385b4acce462597684b5f8eaf8028408003af1,0x2c8c0900c64e814e879a142c737a6ab4d66bc93cb265eeeb138b16776af788f32131608e4664fd76a746dcb40d0b8ced3c70b9fa05a8,0x4d940db68364568e2d611bd9331b346fe9ace313658159243f154c1b6d36d9e641e8f27483c70d5d56e82d7c3b8a24415ef1dadc9474a542ec702000e1c2e7e6496ca9c6aac84c582391da9d1b72d0342bb4f,0xcc1e3f3c862d6e550c26aeaf2bcfd61265d6fd58060bdf00c8acec38303505d33bb5f6e08e4a168db9681769e50810007324b654e355,0x139be6dee39305a1fb157,0x2ea1dd29811f76ce024c17b8193a168db9448ad4832d02256d09d519a2281,0x24eadc71879b76ae3abd68dad4f,0x2e814f9a142c19355a6b360266458a462cee4bb6fbc6f248423932f803295102b03314685a36e51e122b520cb40895b327ee30e173f105f67a6228d7bfad4b84684ea8cd1140bb6b76c70ebb4f,0x356b24c521e3f10b24f1582edcf22d4cef18f2b0c7693c0705869c171d57c9bb25930567005da365657caa9c2c5adaba183d7bbac338dfae4ba4376e67ebb6b4832d0225714bb6384684e38a8045ccc00fd101d0ed0b46dcb40bb4f,0x47d01ce5c024c700c99db3,0xb33380755eeaad9e1d42ec7,0x252fd551c409692610182c745bcd0900901db05cb99aa06bdd908de88ad17,0x8e226b4933ea618049d04141b1607538fb23973019e5b5d8076da70f3841a114e267cbceb9934ca3cdc5a9ac23db9e5aadab3b037706027c181c032bc086535996b60e2991fad1776fe207844c41e8fa1dbdacd35dee5542b0eba6441e66288f7b0d1ca966da36e5a04bd,0x5598c389f68c03d3f0714fc9dbd0de5b3bb6276d6b528ee142acfbd6ffbb874476ff46dca2079d0eded669aef72aa1681,0x2a0b8a4a14dc8d8c93b400a239dff02d159109d8dd2110b3a0c5907861ddb7646ec5c769b63326ed4b63a3081e7438092b3b2f1ca966d76fe0c0e03818a,0x2e4a464a800110b5c026426297d01c17012,0x2ecadb1981af7649911ed5dc796c777276a809f61ee0c0e0195e04329accb61d74d14c8fd68bbb7fa36e5103ce876f6b34d77b9550b40bb8b,0x2a14cd98099dad97d913840e2dc26f5063b17108f6aa3081e742df3,0x8313c056bbec0e360eb4dd9dc630010cd87bb0e37736cfdd6f9bb97771698cc40f3a008fbb7b59a6bbdcaa8561e7b8edfe8db9681,0x1063b0eebdce05863b751bcb6516c4ed5946632d1f8f2f4,0x18c711a3f8058a052a860e63ea763626bad3,0xa6fb4dce12a6f34ca6511c43451c5dd3a3bb2ac2da9c295e9,0x2419d85f9ac33b0e08831a6b67ee75cd891adf316a6ecbe7956775746dca5eb0eba676f6b34d77b95502aeac37efc797a223ba36306b4cf0b6a70a572611265862cef4ce2c58e85,0x47110774e78ac176e7917eeeebd11dd1b183c2da9c844a557499e95856271bf58b3b163725699bb9f76ff868e54b36d1b7297aeded669aef72aa1681,0x23e9700bf1c045ed18c69792b76bbb376ef46dcb42d030ebb4f,0xa0ef66ce594d294c7a45726548e81ce327479,0x1315190cce585f68a9,0x43d6dbe789cbc4cb9dddfce462597685305bbd53e2eeeecaf13a4b1bc449a408003857bb2cb166e08e4193e3c734ce73863b5b41ba94d5b331026e2ec8023373,0x543fa89b530e64da3d2f9b363f14b0f9617da7b4a9,0xf8a64239d207c5f11607778eb04c97ae71794c1652a8abc9954cd9dbd71452d89331b127e2cdc11c8327d93b8b971ed541ba94d5b331026e2ec8023373,0x14c5eaac0084f239e57e2660a5546716b68d9e2342f5681291d24ef0dde5b60332398aed7ea464f813701662e5d351764010780800399b9b99b1608e4,0x2bd48e0044b48d6e64e05,0x139a6eeece73892a4f8053bd30660646d1e90a1fcc9449e86413ab71c10b1928e94,0x9b281b6d16587d19588c264c68535bc42320fb16bdcf13572a7b849ba4d19004,0x10f5b6f9e272f132e7,0x2eefe72312cbb422ddd31f1aa066cea5c43934777b778de4947002ef5e50511e3445990040c76cdcd6d15eecb2db9de7bbdfb23a512691608e402000e,0x198ab4f23e160114f5e905a23d,0x120265299d42c0f72b4e92fea8b3,0x9f3b9a386253e465aa1c724497e8c7c8b1bbeb4346e8588535cc9b7aa5344b1a485de155b3124c5a132e0d4142bc14904ae02000eba405a23d06601e19751,0x62d699724beb30816ead4544977df9e98103cd48bbe7331fc48423cadc7c865d02000e06601e,0x148de3f7c505bbeb,0x291bc9198fdf5d86a2cd457e93dcd424c902513095dfba17b30ac96745a7e14f2de7825cb685498c125594570aad983c8f91c4af24cb180587d7978ba602f316ef54f8bbf3d756d7af3f5d5b01830ffbb0751653645044d2ef680ef8ca977bf6424ace9449a478080038021d2a509a22cc8022da2bdd9658b3704723bcf]
def reason9 : Array Nat := #[0x132f152084bb230c3,0x11f8658afc54c0664da0d20d9dd5036a4f833a97ac28194c1706b517517955e5d41981dffa6443d93ddc248f0100071a22cc8023263a54a1d54582391de7b8ade893bfb,0x1f14c8473a40f8be22c0eef1d60992f5ce2f2982ca55157932a819b3a966cee21d9af93477806deb8a296c49dfdb70b04331be466e624fc13551e,0x645fc691845c36112dac3a49b7326bfbe05,0x98df39cebe7c8a79cd339df209ce3,0x4b319a13112667fca759a37304ff988a6c9653e2,0x259acd09a77f33fe6b6cd1b9829f3c2059e09822a6b107417683bd081a557348bc0f5a54660f2785a337e12a98e5b018e6db43387d66a06b794bcdd8e19a39af280a7816442dbd3e1b31764f6475d4c7963251c00ca40ac0cc513802000e1c2e7e34459904d45cb8f0b9fe345d044247908520cb409d,0x5149936b064e6da28f8e61140f95fb39df22a807fc5419b323,0xa30f24195e8c9f65f748bbd4effe0972337fe8a4dd8e6d8320ac728a3c05a74e77c207833643dd9521eaca11e,0x6592251f6d94e7551e63e6c2d51eed4dcafd9623242336453cb5183e,0x491193a2f3f747f3f7a773fc10c4a018ed73bd6018cdffb60b380e736c4034dc7238c21cefac645,0x2a3dd479964751f69dfe59,0x9c076a7677ac90316a6e77cc7cdfdad94f652278561b5d1498333ab5130b47cbbc2776054057846f06cc15e9e8afce739cd30556738d35e345d183e,0x39841f4949ed981b45a5b75a9ab22e7d6b657ad46f188a8afd04b88ab183e7a0402000e,0x1cc20fa4a4f6cc0f5b68b4d6afcbfa2becb1226683ed179a3074a241a4b5043e44184,0x141e6958ad722a4cb1,0x14a6e8c9d3c392112307d9489991477f54d5ad2c0a52720ccfab6b46de6f0efad,0x2419894cfe978bdb3026ffed169464edbad4d5921147461ed69c23b8afbad5e1fbb02a02bc37f77bd4347e09e9f0dae684d14999ff0669d346e8a3c89d87d319bf095d7480bd061d21270201000735a30a28,0xa30f195f4eeca803c89001cb2d31d47d9e9f51e614a8f7935969a512119b1a4b5,0x902533cc5e2ff46ffed9193da1236eb461e451e9d401e32bd001eca868da63911e9f78560b3c30e9093808003bddef7c1,0x24094cf310d1af17fa3d3e6ffed8d09a327b433fe48dbacd1ba30f228e33ae9d04,0x2701c3759deb6a1618a23b3be6d40de27b5a708ee2bede25bb02a02bc47f77bdf0436bb4fb5fc73cd5fe7569eef10d03b982bd3d791bc33d76cd56f630634810897cd488adf785e048b7308837110c160a183a644a0f908d1e938be7b53453381c2e7e34459904d464f8f71a2e822123c84232ea29065a04ea33e66b5cf05c08003ae901,0x1044d679a6f364aa1b3ff,0x430e9e17ad32b30da6466d1499e5378aeb62c9b9936f39b6bf6e3928de51ace7785bc88e173f22a327c5d1e02000e,0x1229f20ad342a39468501464df1169f62dce7aa969eef16cc13b16688ccffcc03268acf23d7a310f0178080038d116643896686b58cc50d26bcfd75e345d,0x8b04322f0ccd031513a5a656672d95ba2e3cec5a6a327c5d041e,0x843c431667fec8bc37347a04193e3dc6d70100075d2034e87d3,0x13e9644cce17e4f9dda20b6c14270dcd793772c579baf13ae44d9993749f694466c8268693a5e951e255a6854728f9104535cc1e4f84,0x2741884f19d39e3584c35a86e8684ccff9a3740ee60bc63983c9e337f9184173fc68ca8a8c9f1741079f335ae02000eba40575,0x250c70c2b5b116c16e67f9ea978de6040844be6a4456fbc5f0678a6f05d20cb402127479d44e0d1166401109,0x2aefcb0b83eb4c16ee16c2553e354b6030b6fd66a662ec70cd1d2d91d728920a8e007d1781728bfbc51381c2e7e344599044173fc68ba0884bc73,0xbf3683f7ed8fa1fd1c3987cec8269297fc238882bbf3c3d06320c6e7881b455e0fac5cf869784e345dac42d,0x2419894bfe871b610b43c7e46e79133945183869784,0x985675b2c949f29200c730ef5fd1c07b676b4055b7980a5a923c7f795a1577fcc8fa703769096084ff8eaf1ee3119ad6b1835050c0a183a283e42347a4e1640219f220f12cd0d6b1a0010007332f1cc70b9f82d2f7ef1dc1f5869be345d040557c8b28b07cf082e7d09,0x26c9bab4d0a8e53c83983c9e16c20b9f4251578ee327c5d041e02000e,0x11d0e0e4c4579ee3,0x39841f4d74ed9b47da287f7e54518957,0x6683b19f3b6a7670921f3f6a6e3e6de47a17330ac96ca4313bbed69fed6a472ca7bb796f08add621ed7f4e72fd7791765ee8b736c77dea0b88cea19e0850c1d06d7283e42347a4ea0a2383e4414d42e1b72f1cc6458b20850a3203c7702000e661722bc871c2e7e,0x63159685688dbaa2b79e6338f238b6bc016ef54af3e20cd4f24de43d0511c712cd0d6b1f1a2e82212f1ccbbdbc7702000ea54a1,0x39841f4949edbadb4ad5b7588a45cd00fa013fe5001ed2802e09a418ea1a6cbdfe72fd7a0a2380c3a424e0402000e,0x399f4416c947ed1b5bbf2a40c503a90f,0x10ec734d4ecf9d921c28becfa3e32f27d0c39e8b2c457dd7283ed29a71968b1d60b69fe47718b8fa76dd0f2e329f2208137176401087dae6f,0x53dd91208362a746f5a30f45f648b1cd005a007c650018a234026cb0de51d9363b79371684cbd74250c489706a0a741484509d66b1c3636770ad9dadec60bf5db18d205043b2bfaa085fcd48a60adf792ef99ad720233c77370e174de39ad63e3409b8b9f4d45dba404080039519a228288e0d1166401109,0x29f3cc1082bf62c9dfca01b211005b6068a69ebc2d5dbe0cbe0d6b5a4bb77a6f02e051e1c2e7e425e5384390b71cd1166401120cb409d,0x9b072a10cb05a65ba4,0x20282a72bb591c17b74f019dfb0c4ee78fe745e63b5db05883caf24557d95786739d15f88a727a6108cba89cd339c679ec79840b4090816,0x23f9d1799dcf240c51939e031dae6ffce0b8803f75db65ef41539b645e080b1ca77f2806f08ce7795fb015e60aeef79664f6d90be7b034531e02000e1e4214832d027460fa102d,0x2f2cc9edb23be7c865d1e520cb409d,0x51798ed72410068c9f656d6644a3cd3bfa8f72806513da3da2933ca77abc5726dea16ce6d9b472a03ce7795ff2bf602bcc15ddef2ee60191fce791ebd188614df017819e5b85b2004001d3484390b71d20cb409d183e,0x43168d677cce0dfdaedb282a4402bc2b78461b5c36580b769f6137c1cbcf4eb22878b69eef2fc30e909e55e221430507c68f49c04001c385cfc688b3200884ef2023de538f210f12b71d20cb409d,0x18e4e6dbc0f26e6a4a3a3f0,0x5407933f5ef66c24e42a16d247bcab0a798e26eddd135623ec8a79b2b4a8cc1ba791c2dc0aa57a4106686aca79869065a1c493a3cadc704381e02000e424047bca7,0x1686305bba5b77c4dd06686aca,0x14d66320c99229f6a14182ca0d1e67b3671f56a63d9e99908a3d00f2616912b84166f1,0x26850d4140cf02ea95ad6f34ddedba5bbc928e007d194a86066bfbc51381e346406458b20850a1334a2008f794eccbccb1c2e7e,0x39841f4944ed981b45a5f97f47efa17b3e866070d61f5396134f518e2f2de08342787a0c6418dcf10368abd72380433e441e2720d116640123119,0x43926966d4c972649c75ee829eda7b07d38c83,0x50bd982513ac2096ccca7e831511e780d43f93ef3d06a27c254c5e8e8e2489c4fd88172a10cf0d86e787328960b24364b50484ac42d,0x9e8342f68ea5133010096b0f04fdcb0b7b2e5421e5277dc80d831cc0e4f01fd13e7382f6ced680ab6f3015e71f32f2de0a23685b09bcdf79b7188c812102c4f6d9078021bca766470b9fb2229346404518793799708307cf44dda860b344019162c94358861d2127023cd702000e0b509,0x14a264085ef30c3eab2d98196b45a7297e5fd796f07eff628bbc90b5c2674191c275eb613c016eebcf88620c77fdd96079ce4dda860b347a1e191650adfb3e44136df7a8427665e658e173f2a3344203cd702000ec88a509344599004,0x52378fdf2466fcaec3b4515e156da4f8091bee6f149a85a14b9624933188a902b356a5475a641226a0aa34838cc081e473cc016f62ddc3dfaf3e26e833435653cebc8e242d8a4e078d11664011093e441794ef32d00bbdbcd702000ea54a1,0x9856217396791f948f9b0c4f9f9ddf385ad3b4b3fb4a13b5239653ddbcb78456eb10f6bfa7397ebbc8bb2f75b1df7a7b6fc10a180c0dae507c7468f484d49c8300db073e6daea99141d3a7ab5ad985bcef404679ae170db979963c04001ca8cd10385cfd414470322c5904284f9104047bca7,0xb367125077a92594ddd,0x1233e599cd5f852bc8c2a5a7cf4fa6102cf3dd8ff82234a9ab4c41d025a0bb4206faa52057670f5caddf5e6ec70d4c7962e6bca3c2482a38a47b99394a8814107ae901757790857dfea229ad20cb409d02000e,0xfb23bfd556b464844ed179bc3b2c409,0x5815a541fa1a37f4d8f4f91630e4294e5e4d2e4db2a6528e5786e348204232ea34e87d3,0x541fb02868d693d3efe852458c24ba31fec421,0x5e19d326fed55247a0ebc5cdffa3eb50866c1c93e7b676b4055b7980af40c45184232ea308f99ad75d202f5ae861d21270259a8c4f6c08003b4102420599120cb409d,0x5403a833503fa2936bf6499d831b47ae3bfe992806f10cf4580af3057bfaf4f5e46bbbde85bcff0816642f9ec0d14c78210a28344832d0276b5de75d0c3a424e0402000eb3519e7dae1784,0x2816f08b298d2fa8b25205708ae56efbcff2c6b584,0x52999021a3cc74fa0a6d981bd64db45a5a25a53f2fe90bb41e642cf09df7d5aeecc06474316d124832776416bc7b9ee42f42ccc7cba707c882108cba8d6b1684cb8375db351819e87bd130c3a424e0a283404ae79f6b85e1008003ae9014832d027779,0x1688e427da142d9d03362f9ea03c8cd933f26763bfe99786f4e87d37a0c3a424e04,0xcc1e53924a03e7aa07cb9500e6ca0cd407e8a4cfc99d9bfbb6a65dad1e2182adbcd9ff80af46c213b9b5773d1602bcc15efebd3d777bd177a271684cbd760d0c0a3a2842344e04de4214832d0276b808003ae901b3519e7dae1784,0x515124d952789dd1e02000e,0x15a5817f4c7391631bc69cbeddb2065672867f11f6f48d0d1ba162149835cc9a74bd288cd8d2b4a8cc4939e993f326f7aaf37735fe008108cba8a4196813b5c04001d7480a167b868ca066a38,0x224a2b509b2246d97d8726ca0fed981b45a5f97f48b1a4bfbd424586cfc865d1e264812a38f4f02000e,0x2a16cd8747a80f06464cfe99460e3a6c91f9464f68daeed948389c352164ddc1b5af13281692dc4d989af23366afc057af7f5e46bbbde959b0f49f7a808901b435352a394d31e9e7029ad20cb409d02000eb8,0x5407933f36a657bf972649ccc7e7b24cc2a2b4f4bd0d1ba21c70a4f91c9a70a51f3b4196f44d050a7a4e1916fe05639ac943978304b742ced570f47eb9e7dae17840438ba404080038f91077908465d4520cb409d,0x4052d4152476461ef13e9d401e800da638e033d3fb286111d2fe3785684d5fde05cebee850c77a507de0b1c3636659adab59a6182d34e419b026d839f36d7549fe70f169ead6b7a669065a01093a703c04001ca8cd10385cfc84ef2023de538adf08974898102adecc6f33cf3344599004,0x11d608b9da4d87418736e934bb2a64e5786e09094e87d3,0x1ec4709926d2aac11bfb1d6992e52939b10073984f9fead9dad0156de602bd3b195009a003eb5011bd13ad430e82542ae4896e64c090a0828166386522d20cb40895c26f26dbc2e782774f761487756e13905b67fdc7ae90136f6bf5d1578c1f31b3d66caa3802000e546688,0x4d1d2d944905477a2e64e505144,0x1c6517dbc9f,0x28c3e9d400ed48d001a7bb40264432b15ba37ac6f1bd472c6b9244a2d4693e441183e,0xac73417e4894d71d179d72472cb1,0xa5536a763a92413d47da46f18e83,0x588886f5a7bb7a8e7a5c910c9ac734a56802d003c02800d227a013196dd7aa64199f56d68dbcdea7bd4b8342830a0e98e1a15720233d43b26c766e0cdb5b54b9d56b5bd3f430e6e4cdbde72fd7455f60308b6cf9396376c6cee016deb1ff76c657f54f4dcc081089710f352298f3cf79755e539f2208f5d20204a48c0039519a228288e0d1166401109,0x87adb4cf15fce68cc6ca07c58548a91dc6bdaf4b1c2e7e,0x1343c4a03d0a6d9ed61c8c3fe258fe45,0x53a5a74760569d7db69b6db,0xa0d3c7531b2dc93d5f1bcf1cf56d243ca5430335fdebb1c70b9f971390fb5ce6e0218d9a1ad675ade37fcdb590a7546688126e102dc49e8f2521276406b42c711c1a1450687887af58e75183e7a02000e21deb94c11a81aa916d79d30d05115a849c093d57,0x9127bb626a47f48f8b,0x5161a8df1dcf04d96c0d,0xa52b204327987a5fe93dddb112e5a312836eb1bd622a90aaf45f79ce3b8cbd6f30205069f32648af5ac30e90919eb3a52127640648b42d19d8e23834202858a388d0f10f5eb1cea307cf49cd40d548dff21de2dacdc19b6b4f73885395a24de615ca624f55d0990041e02000e5466881c2e7ea0a238,0x124463ebe3cb572d06dbea54cc83d483c6693e441,0x13f53559a47f37e57448d614e02f2125d7899261832c053074250c8ee9a3d777ac63406683dccdc0b78518c86fc9474a480200228912f0bbdfb23a512691608e402000e1ed2,0x2ed9ddeb9faa8cd1018ed9b9ada2bdd965912f0bbdfb23a512691608e402000e1ed2,0x7cd744b2614ce206fda7d7090258e1fb8,0xba053e6850b4d569ade0500451,0x2972e31c91950deda2cd940df42b04cf61cdc7bd7f066a7af64edde177bf6424ace9bc449a4e078080039519a221dd2166e08e4928e94,0x26cda0d40db3aa49347,0x8e3b275e238ded66be24bd8f47168dec1946fe8a6d8159243f15b69b6cf320f520f13428f0d547998d893f1608e47a02000e,0x581dff8313475d419df2a388dc5,0xa471196d2983c2,0x11c764ebc471bdacd7c497b1e980c9e18e5b,0xf42f0bbbc49065e2bd9f666f00c59d60992f5af2982d455e066a7b27e0140cc1ad45decb8e0f36debe1dc5679eef2c49ec5aec704d54e0a11e02000e546688c6d25bdeca0d98d893f1608e4,0x709596763019686bd48c63abf2200a102000e,0x3e6ba25930a67024bbd9bec7f595490b19aba41fd175a3b7585a39b443bf5ed3f6067509ad11ec2380145068093ddcecde362323ee268f219756d67a622cd6f7ee2b356f1ec6308928a130d750a76bc932c742a0b72f033032112f0f10b0472203da302000e1ec6d2,0x41945275e86d7f953239a47904fd1e5ed588360b1fd6309a03341ee66f219756d688f70029b8928abc0cc0c844e32f24cb1d0bc3c42c3da4a0b704721a02203da302000e,0x15167a48e77ee5177d42484c96a4184944c9e7b3a12832efdebdc0,0x1926633d3c869c2e55278eaea3b7585a21b0afc8f95ed9ab217b9e4c024fd64b3a2d870926b4fc867bcab92da23d0986bae045a14ec48495a8abc0cc18cbc932c742a0b73d3b20c9d9089787887b4858239028a0d01101ed18100073daf,0x7cd4b26e93814ed0497595fd8caa48aea2f7585a39dfaf69fb033a84d844261aea14ed792658e85416ec05e0660c60a2834049eee76590897878b4858239101ed18100070f3db7,0x832ced7b85f2914f348f209fa3cbdbb76410d019a0f733790cbab6b447abc932c742a0b7602f033032112f0f10b0472203da302000e1ec6d2,0xcb65358bd9cc1ec1e7a3cc92189ce3319f30779ce69fcaa8ada739ceb45d69497a460818ed9b9adb8116853b5e49963a1505b978198190897878858239101ed18100070f63693dbf,0x1575385ac39eb0af927e5987b66a8e0217b,0x55d95561595ec2bf23e548de39dd459e93dcd426c1c99d420368619cd2a394d37b8e871cf919c27cee690b798564b2d87ca4867bcb78b92c122d0a762424ad455e06606422719792658e85e1e240d250425bdc573da302000eba40435bb709219dc58239079050c4ef5c1a15e0f70c1b7bdbf38,0xabb2aac2b2befd7b4fd83cc82453d6aad544080039a23dc05e06609eee1e,0xd7bf2832691d9d3f709ec18e1f04,0xf7350e924ca8af200ce6951dee9904792661ee7998ff35d029936f17b9694832d051242833b86b7f07b8612dee1edfc5b8014ed79790626605864e84897878941c86b901ed19a036e16341e112eb99be45b4107ae90102000ec6d2,0xbd631ed73ae7160f2b6610f446bba5b3c5c11ea0a238f4451928e94,0x13f5db3a6abc8f35235ba60052bc143c1935b964360bc2c499904960892b6295afef0b57f0d07c4235c79519a231b4a190a28,0x15ce6394d9df9b77,0x15efee6ad3e78093085771bde32306914d2378eafc872741a45610483ed0a69f21bf78588eff12493656c53091922a33f8812102cf77c89b29914b6b16d61c28a0d1eedc947003e8aff394815819afef145519a2070b9fb1b4a19183e7a0402000e,0x39841f4944ed981b45a5f97f4859bdb3,0x324cc67a790d385caa4f1d5d476eb0b443615f91f2bdeb5642f73c98049fac965b0f948493219ef2de2e4b7a2216248647644e229122b62d0ac75ac2357f11ae1450680aac30e9093811a23d68ce189dff5bf70ce02f033032112f0f1203de702000e1ec6d2,0x4a39af9f501f909b114f50b78520b3a3c833d95ebda7c802000e9eee1e,0xf9a964dd27029da092eb2bfb1954915d45ee7eac2d1cddb3dfaf7cdef7e034675e0c419a2113bfec11e93322c11314961f2a5e16afec8bbbc4235c79519a221dc6d25bf70c861d212705141a203de702000e04,0x10fe7148867]
def reason10 : Array Nat := #[0x17ad66e2f38ad9857d12,0x73083e9289db30368b4bf2fe8fdf48de871cf919c27d4c4d1c4410bd9e180517ac,0x2ec0a9c17014f01bce30c4f4fe5218748423ed69fbca43eda8791b7447e890d715cf7cc9e0b19718ee19dc761a69daa8a1f7bfe102cf7dd19ef38c1f3d01000743b4144706d9c11519a221089e4619d2,0x21c9b13b32e6911d103d0678f80c28bcb3e078b42b1d6244d6a16f230818748414506880049f220de08bbe9e0b19718ee19dc761a69daab50f236ef7fc2059efba33de7183e7a02000e8661dd2a0a238546688447e890d7104,0x2d62d0cb8f9b3e36f23ce142e6d2ccc0a13d600a7965dcf9498cf0c6593bde44d53d89eb58e2f9d4dc59b736616f82ec116d93875246145068807c88378f288bbe9e0b19718ee19dc761a69daab50f236ef7fc2059efba33de7183e7a02000e8661dd2a0a238546688447e890d7104,0x10c4f01e52705e59d828b82a7802881b3489ab0a7a657c1fcab58df079e0b195e5c63b86771d869a76aa23edefde2214506880f7fc2059efba33de7183e7a0402000e8661dd2a0a238546688,0x10a160abc29,0xbcdf455e6e6c79,0x145e63b5c903ffa327d97dd22ef4dffa77ff05d836b82a736d14980b1c832f08ce7793a71cf75e9820efd78fbcb3797e10b32f86c757b43188cbc57ac4890b43e9f23083c385cfc23ec080038097bfe102c8c307d414470a8cd1190f7ef110a28,0x4ef5862701da9d9dd376245eae0ab5376a46028f9b1c7ef08db29eca3c9122af7856bf5d7a7e72d4f1ed76e86d7326f642bfda7db63b09ff3d3a9b8b36e6d3dd519a228288e21dc6d286460f9eb1183428a0d101ef3810007023e13,0x182da4751c9e964d345b426dde704230fd5eefb5488cbb679c5c9ac4897c3e16f22f88df098121023ec59efb861d1a21203de77a4e0402000e5466881c2e7e8771b4a19,0x16686b59c73395a2579251c4f2e5205,0x8fdf7e5237da21c7b63e46246ce1a8428faf933e08424903d23013e8aa5475a3c8756aa33124e7a633fa5c8802847870b9c6009134002000e,0x64998cf4f21a70b9555d05f6b0acefbf5f17b252081e180517ac96740a0eb4fde5bc8b4dd120a7614dc890b4ad8a7910468ca407c5780bc0cd4f89ce31a19d202000e,0x12046feb3075a4505b0212b30feb4c2b25b257411569fa01f796f08dba003124036a2b3435acef8cd725af03353e2738c6d2,0x260bc1f31c652cce73d3224b3ffc2525e63f8053bd3137790991ce69bb67904e719fa3ca6abf35d1f0ba6b326582c3eeed21ba4485bc8b3035ea7928afb09f61f6d98bba5b23af24211c58fd345803e8ca5440a28820f0100072a33442dfb865a3296ede02f03353e2738c6d2bc449729be37,0x5ef9850677f0,0x134668afccff982687de0f842bc6c60a59bd833ea644967ff84b4a4bd237c7eee820f43ab7ef017819a8e2f1125ca6f8dd01f1d8100074526e85b0cb4653e27c6d2,0x139de60c72f2cc6030e6dbd833e3a06b6b4cacd1499b2f15c47dbe43066bdc802000e877017819a8e2f1125ca6f8ddf1dc5244f226e85b0cb4653e27c6d2,0x8607955ec1aba7eac2113ddb3dfaf91cdd2242de45519a231b4a1968ca066a38bc5f1b84b7ae7c7604001d7480dc3e27,0x1c9457daf5340c73abea30812cfae019a9f139c3e4b,0xaf4fce3a563dac57ddba83eec9288cd9ca34ad3e4f5c47414470d194f89df1bd75d2026e2e1dd254668865ce9e8f193769f73cd3ddf25be3b02000e,0x1604c47ad2868dfd74236614a5cb1e64d8c9052959229e34ad2a33124e7a60d3ac57fe4b9cb53c2af8e2b23ae40ac45bbe538b4c9bf4a14eda7d98cf0bbecd0e78db9ad6769eef92eb9f1d892e537c6f80bc0cd0d594f89f1b4a81500a8ae99800e101880e,0x4c965484bfe58cd2f5febdaa6137b364c3b2e71b13ec252aebb5d5ecccc2ffc033c3183e,0x5dff93474d7a960,0x922bcf96d30c0792436d9e1e9e2685014d6fc7259aaf8aea0cf97c5821b35b52f2a5d8ecf5dd55d40ab71437bce4e02430c30a49474a0c1f3d02303f,0x4f10f4d1b679411d30a6626d61c7c5fe2bb1d7f7d42e27,0x4411b92f312663ac921b6cf,0x5b2d8de7c75243a457080a1628e2343c43d7cd710a648af99d3a39b8336d69e89374eb642ac957cc72008bb1d819b03b1459ebbaab54666286385cca6c488778a1b1864a3a521b7887de7505160b514cda6d45db69714,0x952587f89b47a4287f32512eb2a5ef4bfe97ac59309ac0433131d964cd9ad70bb33f6c4fceaf53247255e11530ff9d536036b355c3e6f727012185999c940473aab67aecf0f0594a8862aa614,0x8ecb1076919d9638504330d4c91e973400b2ae6306ee0464b8dc20da0244cabcce1850b17104,0x3a4a88751564d7d129df223b602e308fed127a467d8558765b5736c5e3d9c98269ac35c75afe0cbc28341b225068f9dc221b1ef5c411c9c048618614,0xb709a102eb65f3536442c32df5192445c30016510e679fc08c84218853082e8090bf0d799c3162e31a9a7f1f5381028d92228c7ef4d,0x226f53706041e836cbe8edb220d83c7f79f17384fadb3f367de2ebe5f3536191d91347cfe0c581d78279922f9ecb1cd8d4d3f8fa9c082addc9c048618614,0x4a3bd203a20f4d83cf87f78c0c470a87b0b1ef,0x220bc2898a3b11063fbc7dbb60f3c,0x13d068e86172746c841c83a582cb01d2083e8b245f4391365322963b2c3f58f830fdf8a840b3e8372701218618b1992a141c2e1f53810f58a,0x100453fa6d34cee884c7dcd49313e5a10cd403159f131e96857d726986faca2060297c1bb8103324c96867c38f841b04ce809132af975e66bc0e1bc9e06e4a850b1714e04,0x1204a2e4ca17fa84f43f7219a49d28af42042c,0x4ed3627eea14fa9b17b431749e21e7f2c5e00d2813e9742ee61592d6aba080336073ac63b3f8051714dda316133704,0x13c10e8b5554fa85300366a408ed6b7997a26b66281a894cfafa0911d8c4fa893f6148cefa6c30585f70bdeb83b4d41b19a92e2cc950a0e170fa9cb75f6a70a50a28347d260cbc5d35371a9a7f04,0x542fa403696e6cac859ced9e4c09ad849fac5572d9662767c4dd0de5b0df0676020e758ce0183bb26660c1cb55652dbc01246002d7dec1b45369a36b447d3e96ad2d7c23604db0b082ad7f065e141a0d9128e2347d266abd9b088738c7bca5e05d76babe1b0d1c2e1f53810bd14,0x200a9576d7e9a3d10fbba965aa07c4d7186f80080a5f0206bfdc083d4c961c7c133be7f403c6655f2ebc0db92a2c5c538109114,0x651e8e64f00d1082b667d67d648b88ccd419fba92df3,0x3d07928881223a5a9e83380618edd46f2d945b13b6b5a9e6615144688faaf099f7adff6064174d4db2268fa9c18b03af04f3245f51ef162e31a9a7f664a85070b87d4e04,0x38800f681065b11f6fa7f697126ed43058ec30f978885142e0b347041270a5,0x240945f310bffd180a7bac6c659b43ba1b03072758cb059e87d85eb5860c1d1f213d0a6fe0462c4ecea0a273698517099b822dd7,0x2d74c81b478daa1fd8f1a8a36c47cda1735d26580c9c183b62912b216f629e4c02a7849fac,0x1620f4645d00eca251df991f0606e2b043f7e7d18968bbd233b5973ac60ce92cfaeda9b922333c4000e6604faddf5993371da6a0beb63352e05c70d2f77d664a870b87d4ecea0a2736985020589bb50c163b0c3e5e221450b82cd1c17d5efa3e28116ebb1ef,0x16ba6da3c8143fe62897fa42e7f6db5636818dbcce8b5427a86142c4e04,0x46d2063c6d74d4c5b68f3250feb2a89711d685cfed2c0658bd0b783ad287337d8685dcc2b259d018eb1915230ab6c96208c87f76c0e49183b3daa7d8368a36b126688fafcd50886c7be1b8050090816b0d84143058ec30f978885142e0b34705f57be8f8a04,0xca3cc9201a8c2e089a9a8dfea5159b52f183e7a0200c47b432df74f76741e08521523162e2083e9f7853717d0816,0x13e187a6a5e05d4801353c446168ccc9251e8e64f00d1082b667d50ce6c1c960b7d96b8a0bebeab525c5992a1c2e1f53813702059f57be8f09e7140cbc48bec714,0x415015d8d937f64d0d55ee249e947b3a0f0429010a850090816,0x3d07928881223aaa9e8337f618ec5c9d02a6ccacc050e4e52c16580df69f5365ccc2a8dcce9144688fb3c1978279922fb1ec361a9415ad0a024a020d059c17d5efa3f78b1992a141c2e1f53810f58a,0x10200954c920de418da21b447aeffe9041c9f45b92aeac37efc797a3163,0x2127e5a7974560647f6761d37fb0bfe05c70d1c2e1f53810bd14,0x10002c4954833906f,0xe23da00c30c0a3d595ed0c5cda21bee37dbeb8a0a4fb6dc1c544774650ef0b6a7211f82955d26f24d5e90086b0ac7a2cfb9c5677dfac59d8b1b92b4ce4050b070b87d4e04,0x2bfadac1b6d70a0f4355277344e0c1bd9f0c3523b853dd91317dbf4c8a250c957daefb9d992a462ccea0a2736985070b87d4e04,0x38ea0d30352a090618eacfbdae5eba821fb82831f191283acd4d10ab9034d4e049eec88530aacd56f663799b54b518b0618614,0x16cbf3e84413701a26e3a030e51624649d4442d1998619388d1fc02c502727012,0x475822e40d36c74397da64d2c6fbe2ad4bd043840c3e08dbd0458fb357ddef55cfbccb1714e0488759b2a930a9cd43666040b1fbd355bd98de66d52d3d5c9c048618614,0xcd037b0d6c50a7dded5ec10b15bd98de66d52d,0x8eb045c81a6d8e872834c9a5a50df741e6d4bd043b4db187c3ecd5eab810a8b34d4c4b4f5ba71508167df6fbddc9c048618614,0x40dc7609069cfa94925d05be6250ec1d7dfed6ac28a0d1c17df774bef7226ca6452c3f3b3477270121864012182238ae76d5b2a9312d2a148a,0xa1bf67d6d23d70d7ba86a291b4f441a0f60a0d335491280d69065a8d30564e10eacfbd6ffa087ee0c7c644eb3534427aae402cd353810c0819eec88530a8515bd98de66d52d,0x49ad9dba29b09aa13c5dee065e6a6d9134096654896911c2ba8350c28ced1fc259d8a86edf83c8372591a9a7f049eec88759b2a930a851cd43666040b1fbd355bd98de66d52d,0xa1bf50ced23d70d7ba86a291b4f441a0f6081a6ac134831d6c9944b9243655439f658c5b94f6a5e821c3061f0e8fb3511f684f55c542859a6a702522004e214c30204f5d055bd98de66d52d0242059f85bf03,0x12876a09f31500e949d417f5ac7dc45ce7190348209286d9f508fb1e36dae59ddb15c50c45290d373a828a991fdae3a084a912c28a0d1c17e16fc0e210002096686ecc081d66caa4c2a1473574987aa4ec9c1d8afc3d5bd98de66d52d04,0xbabbcc6c91b99d288fc4ec361050a024a020d34116705f85bf033d64010b1b2a930a8515bd98de66d52d,0xa520d341878eebaf5bc3060e8f909ebf9cea0a27369b7932cd56f663799b54b518b3092156385c3ea7040b35cb0a2834705f7da7a4addafc5c10618614,0x43d7266a4ef109c18058a04fc6c6190862cfe73a828a9b7a21d66caa4c2a7355bd98de66d52dc248558e170fa9c089d1d3adbf1714,0x58888775a7bb45f67a5c910c9b53b4a56954c8333eadad1b7798103cc968f0f12878490ab7e2e28385c3ea7022e29bb462c,0x27c7e590d5854f4f16c4452cbf23114e1ce4f99a51397418685af19d75eb7a07f0c187c3a3ecd509eabb4dfe73a8289cda6de15be6040d9aadecc6f336a96a31612b8490ab7e2e28385c3ea7040b35cb0a2834705f85822e28293f1f,0x10f5c99a93bc427060162813f27902cfe73a828a9b7a21d66caa4c2a7355bd98de66d52dc248558e170fa9c089d1d3adbf1714,0x1621dd644e30d3dd921e9758e6864cd54a56953c8333eadad1b79bd4b430e22ae57a45e9c6d8f0f12878490ab1c2e1f50dfb48f35efa86d2d59fa30d0f46d688111c573d86c20a004c30e90938c081e68052278cb6ed9363b40fef99ad71669a4abf1715bffce7505139b4dbc28fcae214c6d52d0a2834705f85bf1f04,0x399f4416c953ed0d56de6b1cc69244a45f79c845f7e5f00a1bf489ed23c6535ef6eea591b4b6c76acfd03f863e1d66a84f55c8c59a6ff3868e170fa9c5e8adf002710a618103cc4abf17c64511ef67505139b4c343d1b5a23f2b088e2b9db54b6c361050a2834705f85bf1f0414,0x9f8335ee86ff51b6b9b4b804669a78362224f6796a9573e261eb0df00549d81076d7e4e0c1718058a86ec09f999f28820bf2b6a9761b08285141a382fc2df8f92afc5d5bd8c18d20799b54b7f9cea0a24ed35cd04dea614,0x2872cc0f19d60b1f960afee8d32c19f5986a4096a8ad9be014462cb878,0x99e733c6fb6da07c802162d19a2addc048618614,0x41979a8916b67b08c050ecbbef06c5e4d6d49263a27da9cf32c66741ff5e9601f9ffc797a22acc8c4c1900f774483965304785a335c9c048618614402c4c,0x8f83c54dd08a416,0x4e799d073a27fad43d2f7301a4fc28aff27e7e2a9fd115602ecc8c807bf43120e594dfa3883e8b4c044668ca785a72701218618510099204a8f142bdda6dbe7f31df894cd2c,0x23ac16b206eb63ad8834d043d5150a5c3c250d35d74e8be7f31df894b168cd,0xeb3443ad032d7ce1c57049d3c0da6142c,0x13b763dbdfa9a74fa614,0x1d65aa590622ad72562114883e7296cc51b91bb7eaf18acf4ab56d3a3c8a9ea75be7495bb5fa5a63f4f4a1a6bae9d11c7c3a7619fc0e1ff18efcd44a082858f0b68d68cd,0x2852da47a1431636851c2b98b07744f4dbe067f7e31df9a0d429ad9a8d39f6080d04f2780b070b9920004fd6dc9c04861861478,0x5991b77a0479365ff820063eecf479e7f0cfc9a0d429ad982160e1778,0x2cc8fd1bbc823e1b338fbb1df679ffd9,0x4d94279da99aca3fc123e0c75f8c47c55b11b62f08261c5b9313fc2189e6bf031fb3bf3f15480196539958f7ae37096d95cc6fd8dfa3b4a22886fafa2d3010b1a3288fbae3b1437bc89bef861251c2e6480013938090c30cf00e913111070f0e542828ddfafbf5b,0x128ce1aff053e35bb74505da11790042cb87823eeb8ec50def1920004fd6dc9c048618614,0x5fb183b70b4a451420c4fdadf45a60fff115069e7294fdbc51be3a46edfaf9920004fd6dc9c048618614,0x7c1490a12526fb3df,0x4d89ea211b2f3ebe31bce1934f938a270b06fddd4111fe8a8b1f3942bfd9212b3a511494172015ed7bdc0c48e27070eb68c51a57867e4d02250d35d74e8be7f31df894b168cd,0xfea741fa539e6374ce89ad17f8a87cbb9f4d25991a8af11fe8a822d13240951ccd2c,0x196ac743006432675ed98f9edfe014,0x2be840f8b16374b299b2403dfbfa9bb50524668ca785a62501fc1bf7b3d2e2bdda6dbe7f31df8adc0cfc9a894cd042c,0x2e80c14b549a659c01249648cdfbbaec3505fbf88ff454e5b23a4f944105fc3bc0e27070f3408b68d087a50d35d74e8be7f31df894b168cde014,0x48a5962d67e96a4b660c3fef25ad4ed5d30a163c067e0e1d3b070eb68ccd,0x2a0a4b88890da286fc91691e7a0cd7ba3ba9ac881b53d66bf660348db027fb4ebce4ff98aff115fc7c62b3d2bf575ab69d1e454f53adf3a4addafe2e9852e1e1890cfc1c3a760e1e68116d1a50d35d74e8be7f31df894b168cd,0x14452672ea021fd717e3a4286fda479af7d4369e341c0d821d759d6306c206b9410e834eab9a914c7f269434d75d3a2f819fdf8c77e6a25042a142cb8785a33589,0x5211c2f3e99304280c0d780002435c04971414989,0x7d1993f9363f0cf1e02fd584ed574d937f98af50a63f0c8039e7f3d1ed283a204486dcf188c028b854fac966916e9740c12adab8052e1e13045c4000243571414989,0x9b28773b4785935b26a608bb2d89,0xa1b7691662bee86e98523,0x57d081f16dd58b323,0x4c1fd3d60fc3963a0e742fc9e014c4000243571414989,0x6b0c2590dbba348b06ba600aae641c553a2673cdfd7b4a77b7e0ddf2fc7d1fd5ad177f47ec98b7c3092bf9f7f067a5f80b1a329e133718fb88bbe87878a2a14c4000243571414989,0x2943d0bb9031eb9946db55721ffaa14db1368012de76b163633638e8a858c4d52535042c5c,0x421b9b31fc224834f,0x87b36cc6fedc204bbb723cb1349a9a6afeec4158f279300a2e127eb259d019a870d8487b878f27805131726810b2e9,0x2d8bc6efaff74a26c2ad2e9a17b4de718c7bd373a5bf5ba69bdcb098e571cbe14bd0b982bb056e2c4dae9b1fb12b686cfad04,0x279d02010dd3359063,0x1f46157e4743fe2097f8f28a32f2446164d4ce899cf33a172d5860ff0d43b931b253b4a7e989ced2099431386bf1b571b84b7c89bffd5cc630d8b5b7485256726fefc84bf93c0bb2d33718fb88bbe87878a2a148c71000090db8785c5052627997f37d4141acd7e063fb3042c,0x9025231b665ff5721b6348641d9adb2e35c,0xffa36b6240ba4d29fb2eb4f2ef6bfcf0744088f18828b854f0443631b8785c,0x26e8f87221ed68dadbf52d40ce92cff4c1958aaff2c28359afc0c7f66a188a409c058d194f0c4800121a99be87878a2a14,0x2a0e8aa4834b042c,0xb52d6c2a6289278ddfedf80520b30832cf2da50bb7934013852285d18b0513b6bf0002435591f38e1306aef0b47d795ef0a2d13,0xdf0c034b494e89b51cf3063a16e8ff7fc9e01478,0x992ca903f1d287a367201ba64cbaf7a8611ee49be34958f26d26b5ffd1550d66b5ec1218518910419a9294478,0x30ab5288b5bec98aff9d0bb9e7f44,0x236907fa943d4c5a4192ca3f1d0bb9f734ceea17d1b39b0dd3121676b5f761564d6d2d5a32aaa5af6516c9afa8f0f863feb30434e14ba033fbb6a1c3796a527c4ec186fec4d007fc05ff1a2ff0486e02c1040124ec4513b6bf4400021c260d5de168faf2bde146950d,0x260862d0d3f105290e8640cb29d7b20167b5d971953589e8f86e014,0x565222e64d5ed21c1,0x58f1a98b1b4c8485902ca586d29191172a69055]
def reason11 : Array Nat := #[0x163c6a62c6d32205952a588eb4f3ff6b54765d66ebffb7fee832d05da549a14ba0335359f46ded53d290ab00d7626b01fc0c7fe68c98a197c557fdf182044d0a6574f06289c121b80b2e1a329e1307d3ef2def1177d0f0f145428208933005b5f800121a72d91d288ff5d68cd,0x175ee374e114a1e4c40b04cad7fa85fed9e3742ef3079fcf15ab2ac86ee327930b4424fd61232cbce80ddcb57c69292f9369318f4556f96bd820487b878f2781698943433f092c11c4e0e1d6d199a2974e8be7f2d13,0xc2ad4a22d6fb262c0030cfc,0x11b483fd4a1ea62d0bb991f7359533b909b50bea14cd84859db00c58c9adb61f46555266516b1d4b5fc31497fd6256d5910436fd6c61e1822ffb4428bd6121232c7dfec15e74ba1c4e0cfeec255836f6a1c3796a527c4ec186fec4d007fc06003824370165c3c2631f71177d0f0f14542820802dafc00090d396c8e9447faeb466c0332ae3f09572fbfff,0x254d63c48ca18b8c30b46b091965e74e014,0x13647a8b05cd85922704ed1768c37868cb113ac760a9b03dae94b01d7b6a06801e7a3da55bc2e8f4353045df43c3c5150a1cb6474a23fd75a99571fbfff154c50cbf002ccd,0x58f1a98b1b4c881656ba623ad0b9fdacbacdd7ff68c88216f8c3c30b4428bd61232cbce8257c186fdb5359f46ded53d1b9a5215601aec4d603f819004cc50cbe0cae00584b32ae5f5c7efffce5b2126674a2082ff5c121b8050b1a329e168cd4c,0x4ff9b63f9fd6a614b878,0x7791727929d8ba614,0x109fed7ec57f883f8f69630f3fa5d71f86d27cec383401f6222b8521803619f9ce9bad194f09904ad5b4f49514bb600be2000121afe6d71414989,0x915c2c490fd2d4d50c187fde4a76ac57f84ffc442ac035d89ac060118e1d3b616eb65d7231507f3788a4094c5970c4800121bce9ba9e92a2976c01768ca784c,0x88a7fcf256c06d66aa614b878,0x3beb2df11600fe4bcec01714,0x47fb9ff34bc6d82dacff79c0b3cfed2881edf144e98dc4b5c02bfaf7a9918b3ed375a329e1304a1a5ab4b5ecd3c30bad675b4666b6bf0002435d8de1b1130cfcc0762c1298057cea240273b0e0d00be095ab69e92a2976c017,0x8c5f36567fcf51b0d819fef6946702cf3fdb2d2d321a98ec6f0d889867e603b16094a240273b0e0d00be095ab69e92b76b1115c290c0338057ce8a4017,0x318acbf8f38162bfc5b984ff6bf62100dceddfd2c44570a4300ccec383402f76378780b1131cd83a7760c2dd295b2700ac511a24027824dd5ab69ef3a4addb005d30137a9851a329e168cd,0x2a01d413a82f3d1e5a0cffbf5a2bdee85569b6e89fbf7c0c08fffdf8b44cfd99fc343766040f3482d194dca1b7c3092b62ce4c255cc690ae6b3655403b2a14b878,0x26a7c671910f6b462ae627efca21a30b249446839aa38d4d39b1fb4366bea53b086b6e40dc1436fc21affb3500fc255cc690b62b8a0fe6d4a4010b189085e121fc9e03f667f0d9c998103cd20b4653737c3092eb3655403b2a14b878dc8a,0xbb1bc3387ec44d579ec1ca7fdec2ca154a4e9448086b466b52d698b7c3092eb3655403b2a14b878,0x46dff483f129d8621b3691ec7ecd7b9a73d48d4da59a9f19a6c44412a1bfb85731a42d8ae021fc715bf2ed31fb73f76ce4f59b2aae0c081e690601db4653c372549e92a2976c047,0x286fcfc1a426bde01d44f066d2c8959f83a343cf6bb4a3cb5f030f83ff7e30bb657780adb7d8b04a511494202583a34f495bb6023980b6bfe4813f8fac004f1b9856fb64835500ed0d624fdbb41fbbcab878462c975b9a62ade1404,0xacc31a,0xb05b1a,0x125deb0549333f36c5e20ec765fc6c3e431e97cb5ec6931,0xb3f31e76888467,0x254cea0d77a477544747699b5f260614218d45f080b6c1ad833c05fba5311a,0x252bccf58119e30033ee64ed152442c551a,0xb33bfd53ab92ff65ce1f3decd810b002747083253b1e2a234c7c192e380ce2aad571a,0xb32a314336be285d454b2e52ce406b80c6e4a420bd2d4132b93075c8057e39eb14e0baadc5121a,0x2953c81ecbb3d7b649900369a5d6ebb06f59ef49018e02f88393e8b70ba7751a,0x208b41b34d63d3ca91a547c21a,0x47e1e212fb006940a03bb3ad49c1920186a2e4cdf3d9760de0d2d358044449e044a92e91add531,0x133c667dccf5fe2530cc5be186a4f01f1e5e8cc9ced36509e3f0c7a19aaf683612822b98db134d6cfdd9f5b3db6246b7cc6931,0x7a0f3b0427a03df7407f94508e529280e67ac50f224d2ac33f20378fa3679eb7bd31,0x26bbd50a979b5fb65451a,0x11608e240027684818f1b1e26199ef91a,0x252fccf58e2678c97599f71a,0x1c41f86004bec083e3b2e71a,0x2089aaf537f529afd283b024d68f8c578c27976a4644feadb25b2e3fc47c3953023cc58116a6ed1a5142394a49ca035ce14b021f7229c1755b8a242aad571a,0xaa1b5f35dea28243d8589d8c0f13be1a,0x3b53823fca502514017b1019edea4a5fb0fb61fe67accf199f72a448551a,0x2089aaf537f529afd283ab5024cf8c59a79718602e45b0a6836c96a28f8709e64b8d971c09f0697026d4dda3283033521d9e997df45b60710812f7cad57810701bcf58a1f56cf4c459ee090fa3679eb7bc33f06931,0x1505c524a7ee5189938812cc00295b4a04360e03bd4422ceb5bf26064802961a8b933e0b5fdecbb06f60d69aa22424c497012a4ba7751a,0x529fae1028132a4c1bdc9021b3f37d6311e76815da0d8d7b044423a69734d6cfdd9ebb1235be7029ed56a4f01f1e431e97cb5edc0486931,0xa20fb550fbb4cf1b7e87ec6b59a77613ff11a877bf235361dcfd0a5ffc2cc8db15c6e500852a86cc6e4cfdd9edb3d71e7f017c779a22119d833c0ab70127cfe1a,0x13677a852ccd7da40dc332166996a60c21f511e604a0431e26199c349aeab716f91a,0xa15742a6c26da7987431b86906beccb53c53676f694af65cee2b3571a,0x1d435f66cec6e194b3699690fa99204b5306b4baadc51a,0x584da50742ae40854daeba1cf1e9e6cc0bb4eaf02dd841a74728164ec614103c0dadfb66b66d750c0fef91a,0x10032408885a2a81ec55,0x129a6a69f022306acda978d971bef8a840b21cf40b7b40ec0c342a6face215740de965d84d8a170eee8d02fdc90b7a9182821a75c805c39508d77cb4db7cfe121a,0xc0b766d7508a810062322f6d2207b12,0xc9394740bf9470,0x2d4bc6205d9f30835a644d9a41a,0xa55f4aee958d4ddb09f5043f6a487ddc9103e2a366c6cb9ab30454d29a6812d843e63ea40815d2958d7b1bfe1fed7d0816e209d7034d34ba340cf0760658a5f320f031c1a5c0b3b55a67f2abcfc6b5846be06f915605791263362101b561e8cf104182b31ace352e051ee078f8a5b5c0487d1b3cf5bded2ac33f1a6dbe7f2d131a,0x18d4d4b9a778246dd8fbf6cc610dcc3cd991bfab1a,0x2dc1052fdb3199eb1f7e678fe0cfbf97e3e9036cc51a,0x262bd3cbae1128364b521f0ee44b8d971c06b813e178c325f03037e71af58fc3355fb914e0baadc512675eb63ea3050454df56f861251a,0x26a6ca5fc6adc69dc206dbb667675647ddcaa3051df6c19ef861251a,0x236fd1079a7743ef1aa1fb3536c27ca5fa5636e4abe1095cdb31daa20fda67b2c71a,0x2dccc8c23d1b31f90dbbf8057e35ae0758d7769a76cb01748571414a073864b70127459d7ad8fa8c16f86125,0x2881d0fb8d9b43f66acd84f90074ac6641d2afdaa95bda67b0171ad690b37fe06063865715607791263362100f4678820c6b38d4b81c636ac1a59ab7be044614d675e92faab63e06bba2f819fdf8b44f703c7c52dab8ec7d1b3cf5bdfe4af5b121a,0x47e1e212fb006940a03bb3a0ca2874d2e3b4c41b19b5273c262018e858266fbb0977b06f60cf3d0054a23ddc0a3407f94508e5292ba46931,0x534bb27f80c62101cdc9f45c0f780de7ac50f2e0243e8d9e7adef,0x5833df2007184006d49d00bdaa94fd714149c86b5c01353325b0fbfbb8c479d8f3f60ff88180c01a50280ee427c052605481313bb0da189d7cdb42b612ec24dc04818bace71a4c775,0xa6a0d1e6d815f03fc40f06b3c0fb0c8fb903cf75,0x18941d3e812630917deb5a7975f48821b25b7050f872a7e10d6047cd233fcf94508e5292721e2701ad945ce7514a19021e04b878f8a5b5c1755b8a242aad57be7751a,0x181260ea45f8953cb9f110c364b7ad63e1c971b2e3813e4d4c785afa10dc15f086b348d026d8198ecf4cbed81c42083c06f3d7703c7c52da24b55ef91add531,0x579f846f81661a5ef91a,0xb962aa43c0d4124bae30437012,0x236ffa40d8a52766dec08df75a7157f775,0x294fc82311b71184b807f013e307f456065866b819fcab08b0d3f043cf5121a,0xa52b204c6798d48d8438c204b3e1a,0x182369e5dfe7a82939192000e810f3b89583fc11f82263c2df55f5027840e2dc15f086b35033f9561161a7e08791310807a33c1ace352e085df3040cf50f1f14b68fab67a622cf71c0487d1b3cf5bdf03cf751a,0x4d3b8dbb8d508d9a975feec3ce08ba6334c5e20d80c6ebee452d171a,0x4f06b3881aaf4cd63efe09824e94ad29d900dbfeb62a0a4ce4c11537d56b6ec04d29061b5cb611eb6ad6c784ab98dad98506a4d4c785afa10ddf0cd5460b03cd833df0c24b048f706b75,0x1612e36a16f20304a4f5837dd3178db3c544051bb93e8b82564d4c0d1e1612c12fab98e7d086b66dc14c19fe10d4d5bdf4d0223150a6a4b82fab048e079f92bd6dc04b72286b75,0x14d664c3abef158ecbc25df3d2454f74733d794a8ba5311a,0x603b8133a000cb6bf4536289c7938a1746,0xba030daf6ae0de06f61c180c01a502,0x23abd2cba27f9c067699dba531,0x193609da50edb419708c077826e829310052c133e04bbd837b06b5a6eb44d311a,0xbea81bd0218daf314d5bb5be4822d4f06f1a6b85479891a23050e09f8a17461a,0x5d8de59c4f62766ccd19d48c35f7b0da2371c910e2606008eb4a04ba3e03e3cbd06931,0x1af7032178a5069c06583699d5bff01de0a5a12b4a41968290050c32133e17c006c975b06f60d6c19d67bad37a4ba5311a,0xf4b01052fe1a65f93ea31e8810efbf56776629aaf6b4116a4d35e142ac48c77ba23053c6931,0x3054e655c7f051e099a22d13,0x4996135bad7fbc60d72488c733d700652a0511a,0xb4a3b64161a54f1b8e6ab08b0e0c3e008e812e8f1a,0xa3a954ebd5e7f90ba94a0d380cb06d33ab7fe03bc15f6414bf00c137b564d4256d49d286d78edb804196d84e11f84149bc880296063d099f05aff7cb5ec00db06f60d6c19d67bad130cfca4ba5311a,0x82c71b8e814da65bea810cc56b51d6a59f7c2a3c88c163,0x60b3c15b0566357e0ab8f2109d1131,0x99e333ee67aca92966ef7c551a,0x8dc742566bed2b510739b33669fb0b42f5aee48fe3c80492e308a41682de6d7cdf5aa0c3b331f02ab37d680539501159a6c8e9441a,0x9aaf0447dfa9ad6dfd51a,0x181260ea45f8953cb9f110c313d6bfa73a828a0bb8506b30c12b7ec49b92e72b609792f36e5bd121a,0x370a4244b8c4a0362d48ff991cb6c67567fbc7dd9ab3355e08a9beacc224be09792f36e5bd121a,0x2089aaf537f529a7d28100192e4a4a0b8632d455e066a1e760ded83fad1f0c4d3d6b82f68ce024dd6b3dc244c5f4e750514c24b9cad825e4bcdb96f4486b75,0x9b5f545159999fb143a8830705fc2a9a7ab59c80b95b04bc979b72de890ab04ad571a,0x4898ae10f4ed6cf11,0x11d16762d2d9837d213bcea5b101ad34c8a0ad9b867d,0x65940fe44352d3c5a5b3237697ed2f5a60743b635cd9a3b929280a2f5c80521831f18975d0a9b4cf42aef8c26ff83bbb0930d42a0c5881e0d671ac6bacdc2611ad7061e095aaeb59cad1238d659d7ad8f1a,0xe3a208d49045a80a175c8040d4860ad91d5a69a0875ca6140dbd12,0x2bf8d29db57f200a1b435612ec24ff9f20cba66b1a,0xb0a3423e757d281b39aa46c58e2fc65880d22829647540fe821dd11a,0x39c8d8bc65880d22824ab867d4186d6cdae58506ac24ff9f20cf9fc71aaed7ec420cdc19335667edc11611e7eed4d675eb6af59656feaad8f6f65d986095aaf061cad0aa6405c4855461a,0x1546846ccbcfd8a5a5531a,0x9b631b16a99cb3252cdf418602b08f2d5a9f9222fb1dd6c4452cc1a7c65eb78435cb9d4805828633191283e610ec20d83feb361fe71a9643bf3a828a0d1a32e53986f9830e569017121a,0x16107ac50d8147f9dadf8d4be5739a11d02a513360ac50ea20d595b308941871a,0x109529da44b200a1b435612ec24ff9f20cba66b8256ab842f60eebe1d9b59927819fcab08b0d3f043c6a7c541873d75983f9f0c352fcc6f96caa825f06bdbd121a,0x116f6f89abb067b471d9d5369ae820da6dee1ab31a,0x39c8d8bc65880d22824a4f273ea0c34a76925dae590050da1ab0976127fcf906dc254ca6782106ccd59822a6b3aff556c7eb307f3e1866fed4bc3439ff7cc7956c611ec22ea86a7878f0d561a7e087c12f8adc3d60d7c187be4556f661121a,0x27eccfdf9fc360cf04befaed180c9692b72de8941bb1a,0x269ad891823dcd06e7b5bb1b0217d5412f214e191e0dfc1bb60eedeaf87121a,0x334c1c3,0x220c1c3,0xa241c3,0x27cc1cb,0x142766c7ed9d4484d87c022e4d96db2df415682bd8f3adb7d8b04a4741ef1c41cf,0x914b2c481fc3d18d4b83ae762ce198334a757d1099bf31a5290958dc737ee14fd1d103c5a5b374dacd460aec6f0d889ba2f9fccaed0fba1fb613e958d2afb5e7d8b04a455bb39b862547499c0d41cf,0x2757cdf9830d2f8a50b7bae4e07a69b4759cbad2d9b2a38d66a305763786c44dd17cfe6577b160948d41cf,0x4df98d2757d281b39aa46c58e2f62229671940fe7f1d696cd8a076756b95cfdb9fbb656facd460b2ed33b1bc3745f3f995d92a6d8f9d385435d6076d889ec58252b67c6a0e7c1d3,0x11cd684ee0ef8d7f1aee20209c40fb5fb83b6355c6c18d6bde2a38415682bd8f3adb7d8b04a60f1c1cf,0x244c49ecc6c5a0f73fe694d8839cff79beb355f079cdb1f3b4c7008a9bea99670059cbbb1bc35435d6076d889ec58252b67c6a0e7c1d3,0x264b2a4111743fed35c6c79bef41fe9484ac6e39bf70a7f488ec30d41cf,0x22decd83be3a80c6c9cea99c3f261e7fdc735b6213baa1aee359db039e0841ef40f6360c6a7950d41cf,0x26bec6e3ea212b368e9471ad0739526faccfbc1f3396c9a6d9d31507ad0fba1fb613e82ad2b1be3b20af4abffc6f0d8f3b5e76576c44d6db99e3d8d64cf5b34f31455bd8435401ab0bf6197d699cda527182faab66c558256ab8d41cf,0xb5ad498b0adf064b1883ee92c1cf]
def reason12 : Array Nat := #[0xa22304,0x510fc1ff,0xf224ba890e968a884d50fd00,0xea7269392882eed1e6e90f6f11048b1a10f1e1f53524a48746199b23356e970d2d7e440b40901531c2305240ce919895fc60b50b4476d40c184001a50204,0x61d6e662ecd10e026c20b02,0x6107d2b39a0181cef8b80a2f829af1a2254cd0c388dbd8255b12861556f39b35df6b1ed95c356de11aa6352c9d000274,0xebb0886a76ec39864f16390ea14cc6d94d35419e834ce12998f422fe3543a6f6cd5fec8ea191090b30cf822a20ee46228a138456a10b00636a0602b8f13d7cd000432,0x17750f1ee532f4cb409a8fa58931218034ba710ff9484261909cc14a255d0654a823884b283bbd9562dbba45516030283a49915058d85775020400,0x1a69a665774b1dcfe365656e0b20b70d83dc8a4893edf9101a5da0220240510984991dc24e30020004,0x1a64a36b8f85b370d6a7056a0474f86459e716a8843a608832ece22ba9e19054bd464eaad5f670d9224c1242b68905dc544c8fa228a045165220de6d5a247a10dceb8890c8866628215b55495ccc6df7c0716a80b7bf81a5c31855d574649637520689086af06156020072,0x1d4e4d2725101dda3cdd21ede22095283dc787d905e91771128005260e6f3ae1620a6f480ccc0a4a0efc0c6496200184138c1086801a50204,0x5627980480652109028956912a08e612ca0d276559f8aa34e30400,0x6088a2ad842101a81800004,0xaf0829687a168f254a5bb466ad2212822a8a285248cc4afc0c562117dab448f422b844f7c1f6d041a7bb38b47343cdfeaf51d088cf13d481a2421abc1855b390200,0x5255fc443f336a83b1c411b94e0154c7ea0ae1109d057564169e204e100680021c0004,0x2b8d3282348fe1bdee5f0f9541bdc2d4452d7a2019105d92f4a9864d9460fa0a232740b4f7da408e87a183ce22148c8716a18c92c4237aa10ee187d2b68bad9a899d2311263b4ef6241018beb10d7688fc3ea8db90f0423320689086af06156b800027232,0x5b21887d84a921d9c589383e05431b850d5402160d8ec18db2d80ae740004,0x131c6aacd1a32869318d491cd32b4491c97dd2f590434c1f2087bd0efa1e79cd006e21018714a1952a128d524db37758847f84a8a6dada11ecabc4cb0375f3133333f59715705c68606626c23b206f06156a2421a0004721c02,0x3f07ccda508232682ac154c41bad7dca618550200,0x1935806c5b120ebbd6112ed767835640e7611156d9091ed0713884000274,0x870aa14d819b0c5ac87ecf1723040daa83d092df91dd638da1c425b592ea44242d0454403114509c22b50858031b4004f7ae74020004,0x2403f7930,0xa0aaacd1a32869318d48749cb3ec8042d4f28c4830905c0ce76d49fd1016200004,0x841d28d8c5c68589a24c2ca11c4e2d95c61a995500,0x4390d505d67c0709ee2323a064269e1620,0x33036be51b2bcd0c9700,0x1d643521e61ca2c34161319ca108c5d097db212da1133e4b51620186a0676901740072,0x51820b86d3f5507a133d6a6dbdc12b57df8c4e2d4088320a97a74bed91b24498248905dc5516f4451408b095e129e2300631056d557c6521c80b7bf8e8c92c424f421a007202,0x918b6e4d3ecd10e026c26b7a78541afd96424302,0x1341a65860e3fa2975ad6f2502c4a0845068db45c8a2c84fc077b60032,0x9a0d32c30543c255ad67a5a168df430884829f14550dc3439d55771d60be6c42ac3d7e06c0647126fd00320204,0x512410160dc23000,0x420e946c62e347846008a3508b10703fd1e8605072d4b861569b0d567678186a00,0x1e063d567678,0x4232a51aca34211e074f96a9e508f8f262e9efc4a1901b624382a103149e246524559d9e0e2d2096ce16c0dab8a5001c74,0x5800d625458a598cf76a2421a7800,0x874905442190a1f89767800,0x304b65a70a7161086cbad714b0a2c58838d74,0x2108c7297192b0446cc588497199b0a4e338d76421a7800,0x9a0038c28c72621e196a7cd23dac6c3a7d33aae74bd4d332d65e652fa5faa2af0c32a0c20512c9d772716542491ad510358189655c7668a2421a78d95b999c3151379100041c7202,0x4c98d4c50fc666fd429b5440d606259571a39142761a7800,0xadeb14,0xae0f14,0xb2ff14,0xa73b1c14,0x16c743c,0xd042af,0x1d2d483e7c8d36e85494f108415e909eb94c79f45657758b6dc9916485001402,0x1ce1e7c543846d1c00,0xa133b76cd4a96948dffb910956288e43c082ed511b783a108041cb,0x44378547f046bf857b7c41c79c3d0b0e854166c39cddf843530aec8d384d36956858e6a83d1244540b2c4873ca143286293cc48e2372ad9893a4c600c209c390acc1000f885,0x11e1f73855bbe0b2cf8d9f3e0642bafc8a81245c1848e872b301c0004,0x380c0e329cd4a9eac26e8435246f8ab43d92da5416b2c50647a1f5e849209f7816a3010e0a5d4618a4f2b0b1c1842a93af91c000402,0x17a50242c5a4a9f73292fa634948940a54a6929282e599eeba063b469791620de268c003eb8143c,0x548a120a96d127cb2385a923528b141e57a194916b9d40f13615b3d9d2642d3063b46979162008462e268c00143e,0x7935125d248510ba57b53491fe4582fc149b3b7b365ce7384fb24aef301f30461b51aba003c,0x3e4be1313617f93ab353216dada9058a4a114f51ca04e0891405912d286bb630616b92bbc0c304c76b6beec60d13b74bc8b1073200290a9cf8f085,0x9aa88548fa099fd003e,0x1df5f122d2515360a55dd84a477badff67f70b8c493c3200,0x136d8d6c97c8d5a850440e2ce80ab46010ce742ffbdba6d735ead7b0cc70b7f990032,0x3c4e2e832338a0d32c6ad2fb700,0x16bb644a8941c7b89083e811f79c66cf4aa5b74c42d4b63893a1a45e0f31293518b4705e33c3bacd579b999c1994c3a1d571590e4ebe6c89263006104eb800043e14023c,0x84a24b4869263b1d80d0c2f306104e685a460693496ec17570890002043c14,0x3d09252474c5832814cd032525cb887ee8c68bacd5994c3a1d5715916499515799de95b999c089001402b83e3c,0x425125a437589b19b3d237bf61a185f6245d9de946069344c966e3aec661d45d5a5c171a089723202003c14,0x73879f28d386511c0040,0xe73e0f6420d77e317f24dbb54b5471c00,0x1c8535f9ad02423bdca0004,0x6183b0eff4fa8a52e3a6216a5dff63a9e712cb64b3ad63c1d1b983a10d675310c487050ca19cc489343c46e4695b31263000401c14723e,0x966a3b6beab6e7a902c810e9d6777cc9ea73ecc0ffbe8b4dc3828310070c885,0x2b51daddb420b0dd505845bcaa5a775b1936c0d8a80e0a0cfad56c5b2625eb449401c3200,0x5fb2249534e27b5b54847b1ba146e0d586414f5113935581c9618b83a10d6752f6eaba6d8b5cd935ec4bf5d6b22130287050672a24c30f30aabe7e94e001c403204,0x76914631004c93431658cdecf41756965ceb8acc31b26304002003c143e,0x120ea,0x8b4323,0x7db3d6140d7d4e983514c622cdc6f582e64a976f13464327140040323eb802ea,0xf922e7501f66584bdc503da35180c52db1c3993d10a9e8043378c80101a5ea,0xf3b0cafb1ea,0x571b1,0x5c1b1,0x117453b5,0x11d453b5,0xb3433b,0xf61e433f,0x9d4343,0xb74347,0xcb434b,0xa6434f,0x2cef5014353,0x9a4357,0x771b83eec5021adc35f,0x200a0004363,0xed2d881204367,0x11461b7c36b]
def reasonRead (i : Nat) := ((if i < 768 then (if i < 384 then (if i < 128 then reason0 else (if i < 256 then reason1 else reason2)) else (if i < 512 then reason3 else (if i < 640 then reason4 else reason5))) else (if i < 1152 then (if i < 896 then reason6 else (if i < 1024 then reason7 else reason8)) else (if i < 1408 then (if i < 1280 then reason9 else reason10) else (if i < 1536 then reason11 else reason12))))).getD (i % 128) 0
def reasonA : Array Nat := #[0x4e4a5a513266f2458eb43629863641b18d3c67f328915c7e833e1880c3c61c2ec16409d9500a393c41a60d2e5d02de15bc93849919a0c202c2a6452ca8c53388b745a222d11480b3fc19f8cf26782b98d045e42e552623a91ca89d3141758b9657b14e2a294e8a7353927791726c42248b355127fa3a81d34bf44304431adccd45f2542a78d16489c36999cc5fc9dd474a334d2c4a04cca7688d2a4a446a22110e6553f90b54f12985240a2cd4fe89a2ff11553b6a4752323994eaa833c2a9ed50ca8b54629f94f4a7954429d94f8a78,0x1931c97d2b785a92b4d1988b934f19f07ac3bf1870b945962b86d8b6a5aaecf94f31a04d005bc2220b3d86ebb54b4a2f8f886c824890f06102c86e9b6f9afebe85d7a3a916e6c66dcb45d6c0a70536a2d0ff47c02829125950c9060ab04d7dca59526b6c9a00c115cb29ed46289d34c00c18908e93c49b10d2e6962e80a701b8ce7638122c038d0353e277530a7f833c99e17c48e53c2b0cda02c0044d0b55b80dbf6c8a9c94f49db4451fc950c88b4430b35b607503a6afd13b4bec4731adda7e888443aa314ec8b3523a919510a79,0x4061e189c6d7c6aba5892c28e7445a228f103ad15db66d978bd75cb2e112c68b73fc1addeb8db869fa4fce7c3b1001b6c99fcbd144e1244586b4152e29693908b42cfb4ecff4c135fa262911088744325809cc7841613701b7eb3153925a597ec51601afa54623ae654202c9befcd3769d58916b934ef1fc8eba73d35e13e1b227633a9b6f99d89874729ae14e0a6d00d8ae1052db96803000a0a29c44eb5fcf12ce750113894b28533a83e717d88e94c322cd3b493c67c9d3602689a4eebe55a029856d81e151cc9db3a63bb548ea46,0x32699249744501fa0f7475a3780cf021a18ed06670309d84cc245d3273113288b44521f90fa8554252050de06be341190ca683bb1ad8d6831d071834b645ae6d3e69eb111844bec5f42f096b09c8466a150d1868534199fc8923641ab8669842c155faa7a927e7f935b8dc46b309d84dc202028dc06dfb4fd838c1153922ccd786b8248b04d7dcbe95aaa0c9024d7f60fa77534280a37a1a5c77f0bf856c2a13b69da4431a0202acec62a26151d2c204e69fe927889d414c1cd830bce44d429d1cc7f86d8291d48c6ed3f941fa0e1013]
def reasonB : Array Nat := #[0x2030fcc7e03ee1eb8f547a23bc1a70d2068633a1990c7463430b1818c085f82f917c0bd45e22ef1738b7c5862bd15b8a8050227912c08c837e1760b104281fc0f406402980e406302b012959aaa1543a9dd4bea4f4e7273132098c49124092028da466231117c8ae4462224ed67073591a88d1465a309183cbe65e32dc1634ae055e2ad94c8a3249423c11a08ac44020a0f7c7843bb1d58d006763351988c7c6022fd17d8bdc566299149080c3d41c20cd05c82e205c0280114088ad3561a7b936a98a4bba4c922c8dd46ba2c51528284051fe4f3e79a3b29ca8e346b33539a8cd1068633e19eccee66132d97f0bf05892ad125489644720f0f7479e3bf1dd0c6060c2cf1670a4c4661c00810374146a82525a8d94009a14c3a5c52ce8ff4739d9ce7a70f3669a04d0067231e9798b3e55822a111084241d1f38f5846e22652ea93539a9c84b1a5811568a24061e6cf0c6b135015d4adc4a2248921088c3f61d70bac4422041008271502a7153829b53d49e64e825a12c496149c23bd0527fd3959c20da464c2f51714aba46b21d0f205ec2b815889d42dea7d4ffa7f53f29ca,0x4b8a4091ce8c445e22650528044011ec4e9873f3839accd526a83469888bea5ce2e496d4a9047522e910887c43b2148fb07c63db1e50ed876a33e1808bdc5c02d616709f425210a07602340ac028012b6bdb50da76c9b63daccd4067f334192cc8463e31b18b4c145f9af8179ebb15bd2dc54fea784e527253769ba4b9a4051fe8c2455a038f5e76d3b41c3cde46f13511a4cd105b828c91207723ab1a08b6844421a097011dcc8dc96ceb551a9cd2f64f325591ec8762db11d824bed5f5af917beba15ce2e55702b3f52428d92ee96d49023210168003fb1bd0de06ed3701a18b8a446215109c7ba3341880bd85e42df16609340a20170050011c2ed7c6b835659b8ccb62c3031806bb65da2e016c8a8353f27352c49614649b4cbde5e32cf916c8a03f41ea8f0877430f17f07a008ae666dab531972cac63bb1518a2c4e6222dbd678b1c584a93d49c9de4e426851ae8cd4471bb8d8a6bc3589a80baa3b11d68bf433417107f00b1b36d1868b302d7eab934f727a913876c39e9b488c43dc17385bdb70ca564db1ad79ca854c3230cff26c235f9ae0cfe67b33b910075c2d0,0x27390f07e43e41f18f706ec1ae6d5b475880c125ec2d394bca3351928893108c84319d68c5c4ee2030fb07aa38d1948b805981ed09c001e028ea673e36a1b26d4a690b3a5744b7059fa8811e68f043820e901c7f63e01dd4eaa66222e9101b38d6368bb4599c6c9662d306179cb9d5bead5d6669e84e6267d336977482a4091fe8cf45020e0f4879d3c91d7ce9e4d92280df05be2ba010004c02200f6d3b565a8ed15618b0517febf35bc27a93808b94221e2ced074939f9cd4d2c3d116287d439410a0013dd5b1ed8d6b8332d822c0b535a99d014760222107481e38c122833000ad376483159804bf75f5adbd674a6f4e527253389734511da45aa19e08abf71d58dbd6ceb629a26c2c5bd29a54be9bb4dd25d918878e34c93607e62610f580c40290157dd3551a98ce84d0a5c4c863bb7f2bc05ae6cb35ee2e81706a4f502a73939a7bf3a411187ac0487e736c59c0be85f1286919a4622240f75af6cf25f6a4f48923f4164008802ad39619af4146c98e4a021208b62ac00900399a8baf27e0dec578bfe526a8111d476f1ef8b01812bee4f32264de86976d4b6798a8c15,0x9e04e826a13309784a824c12008e046c22810c08502dc1640b103a002e19b0cb862430a17b0bb85cc2ce1650a5851c28213f09e84e421e10b05b8294131d2ce306d4b6a1b1ad816be35edaf2d4d6a534019b4cd46603145890c2560d3065824c095efaf3d79ab955beada166ea6752e29694029f54f3a78534699c4c5261d30c9654b1258529a940493a3691888ab44e21e90ea83f41ca0dd05481f40d205d02c8044019ff0fe27ee3f69d30df66fa36c1b30d586ab31714c4a5c52b26392f89764b923a91348944401f90f707ac3d41e98f0c7663b11d70eac6c035518b0a943ea1f40f407443a01b90d3065c22d0cc86042be0e90567aebbddcd6db96dc36bdb36d8f6b8352da8ed4669933d58a0c4e60db03d7a6bd15e1ae8d73aa594e527253269764b9a58d2b09574a8a52527a8ea473a33d15e8a342420f901880b3fb1c60e2c6fd3791a6cd3469033e99e8cf064f2a814b09a646622d91307be3671a98ab053817e0a7c2ea155084840b6f5b34d9368534119a6ccb625300d7e8bd05d7ad5d680a6b534a8d946298b4b4a58125c8b745a229100480036b9b40d3268f]
def reasonDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (13 * ((x >>> 1) % 128))) % 8192) :: reasonDecode p q n (x >>> 8)
    else if x % 4 = 1 then ((q >>> (13 * ((x >>> 2) % 256))) % 8192) :: reasonDecode p q n (x >>> 10)
    else ((x >>> 2) % 8192) :: reasonDecode p q n (x >>> 15)
def reasonList (i : Nat) := reasonDecode (reasonA.getD (i / 512) 0) (reasonB.getD (i / 512) 0) 100 (reasonRead i)
def db (i : Nat) := litList i
def hints (i : Nat) := reasonList (i - 2687)
def rowOK (i : Nat) : Bool := W93Rup.run db opp i ((db i).foldl W93Rup.mark 0) (hints i)
def rangeOK (start len : Nat) := (List.range len).all fun t => rowOK (start + t)
def Slice (start stop : Nat) := ∀ i, start ≤ i → i < stop → rowOK i = true
theorem sliceOfCheck {start n : Nat} (h : rangeOK start n = true) : Slice start (start+n) := by
  intro i hlo hhi
  have hx : i - start ∈ List.range n := List.mem_range.mpr (by omega)
  have hy := List.all_eq_true.mp h (i-start) hx
  have he : start + (i - start) = i := by omega
  simpa only [he] using hy
theorem joinSlices {a b c : Nat} (p : Slice a b) (q : Slice b c) : Slice a c := by
  intro i ha hc; by_cases hb : i < b
  · exact p i ha hb
  · exact q i (Nat.le_of_not_lt hb) hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2687 : PLift (Slice 2687 2711) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2711 : PLift (Slice 2711 2735) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2735 : PLift (Slice 2735 2759) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2759 : PLift (Slice 2759 2783) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2783 : PLift (Slice 2783 2807) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2807 : PLift (Slice 2807 2831) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2831 : PLift (Slice 2831 2855) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2855 : PLift (Slice 2855 2879) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2879 : PLift (Slice 2879 2903) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2903 : PLift (Slice 2903 2927) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2927 : PLift (Slice 2927 2951) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2951 : PLift (Slice 2951 2975) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2975 : PLift (Slice 2975 2999) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2999 : PLift (Slice 2999 3023) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3023 : PLift (Slice 3023 3047) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3047 : PLift (Slice 3047 3071) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3071 : PLift (Slice 3071 3095) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3095 : PLift (Slice 3095 3119) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3119 : PLift (Slice 3119 3143) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3143 : PLift (Slice 3143 3167) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3167 : PLift (Slice 3167 3191) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3191 : PLift (Slice 3191 3215) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3215 : PLift (Slice 3215 3239) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3239 : PLift (Slice 3239 3263) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3263 : PLift (Slice 3263 3287) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3287 : PLift (Slice 3287 3311) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3311 : PLift (Slice 3311 3335) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3335 : PLift (Slice 3335 3359) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3359 : PLift (Slice 3359 3383) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3383 : PLift (Slice 3383 3407) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3407 : PLift (Slice 3407 3431) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3431 : PLift (Slice 3431 3455) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3455 : PLift (Slice 3455 3479) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3479 : PLift (Slice 3479 3503) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3503 : PLift (Slice 3503 3527) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3527 : PLift (Slice 3527 3551) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3551 : PLift (Slice 3551 3575) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3575 : PLift (Slice 3575 3599) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3599 : PLift (Slice 3599 3623) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3623 : PLift (Slice 3623 3647) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3647 : PLift (Slice 3647 3671) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3671 : PLift (Slice 3671 3695) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3695 : PLift (Slice 3695 3719) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3719 : PLift (Slice 3719 3743) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3743 : PLift (Slice 3743 3767) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3767 : PLift (Slice 3767 3791) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3791 : PLift (Slice 3791 3815) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3815 : PLift (Slice 3815 3839) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3839 : PLift (Slice 3839 3863) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3863 : PLift (Slice 3863 3887) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3887 : PLift (Slice 3887 3911) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3911 : PLift (Slice 3911 3935) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3935 : PLift (Slice 3935 3959) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3959 : PLift (Slice 3959 3983) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3983 : PLift (Slice 3983 4007) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4007 : PLift (Slice 4007 4031) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4031 : PLift (Slice 4031 4055) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4055 : PLift (Slice 4055 4079) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4079 : PLift (Slice 4079 4103) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4103 : PLift (Slice 4103 4127) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4127 : PLift (Slice 4127 4151) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4151 : PLift (Slice 4151 4175) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4175 : PLift (Slice 4175 4199) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4199 : PLift (Slice 4199 4223) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4223 : PLift (Slice 4223 4247) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4247 : PLift (Slice 4247 4271) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4271 : PLift (Slice 4271 4295) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4295 : PLift (Slice 4295 4317) := ⟨sliceOfCheck (n := 22) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 2687 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 4316) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice2687.down slice2711.down) (joinSlices slice2735.down slice2759.down)) (joinSlices (joinSlices slice2783.down slice2807.down) (joinSlices slice2831.down slice2855.down))) (joinSlices (joinSlices (joinSlices slice2879.down slice2903.down) (joinSlices slice2927.down slice2951.down)) (joinSlices (joinSlices slice2975.down slice2999.down) (joinSlices slice3023.down slice3047.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice3071.down slice3095.down) (joinSlices slice3119.down slice3143.down)) (joinSlices (joinSlices slice3167.down slice3191.down) (joinSlices slice3215.down slice3239.down))) (joinSlices (joinSlices (joinSlices slice3263.down slice3287.down) (joinSlices slice3311.down slice3335.down)) (joinSlices (joinSlices slice3359.down slice3383.down) (joinSlices slice3407.down slice3431.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice3455.down slice3479.down) (joinSlices slice3503.down slice3527.down)) (joinSlices (joinSlices slice3551.down slice3575.down) (joinSlices slice3599.down slice3623.down))) (joinSlices (joinSlices (joinSlices slice3647.down slice3671.down) (joinSlices slice3695.down slice3719.down)) (joinSlices (joinSlices slice3743.down slice3767.down) (joinSlices slice3791.down slice3815.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice3839.down slice3863.down) (joinSlices slice3887.down slice3911.down)) (joinSlices (joinSlices slice3935.down slice3959.down) (joinSlices slice3983.down slice4007.down))) (joinSlices (joinSlices (joinSlices slice4031.down slice4055.down) (joinSlices slice4079.down slice4103.down)) (joinSlices (joinSlices slice4127.down slice4151.down) (joinSlices slice4175.down slice4199.down)))))) (joinSlices (joinSlices slice4223.down slice4247.down) (joinSlices slice4271.down slice4295.down))) i lo (by omega)) 4316 (by decide)
  have he : db 4316 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W129Proof
namespace W129Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x1a,0x23,0x24,0x25,0x26,0x27,0x28,0x2a,0x34,0x35,0x36,0x37,0x38,0x3a,0x45,0x46,0x47,0x48,0x4a,0x4d,0x56,0x57,0x58,0x59,0x5a,0x5d,0x67,0x68,0x6a,0x6d,0x78,0x79,0x7a,0x7d,0x89,0x8a,0xad,0x123,0x124,0x125,0x126,0x127,0x128,0x129,0x12a,0x134,0x135,0x136,0x137,0x138,0x139,0x13a,0x13b,0x145,0x146,0x147,0x148,0x149,0x14a,0x156,0x157,0x158,0x159,0x15a,0x15b,0x167,0x168,0x169,0x16a,0x178,0x179,0x17a,0x17b,0x17d,0x189,0x18a,0x1ab,0x234,0x235,0x236,0x237,0x238,0x239,0x23a,0x23b,0x23d,0x23e,0x245,0x246,0x247,0x248,0x249,0x24a,0x24b,0x24c,0x256,0x257,0x258,0x259,0x25a,0x25b,0x25c,0x267,0x268,0x269,0x26b,0x26c,0x278,0x279,0x27a,0x27d,0x289,0x28a,0x28b,0x28c,0x29a,0x29b,0x29c,0x29d,0x2ab,0x345,0x346,0x347,0x348,0x349,0x34a,0x34b,0x34c,0x34d,0x356,0x357,0x358,0x359,0x35a,0x35b,0x35c,0x35d,0x35e,0x367,0x368,0x369,0x36a,0x36b,0x36c,0x36d,0x36e,0x378,0x379,0x37a,0x37b,0x37c,0x37d,0x37e,0x389,0x38a,0x38b,0x38c,0x39a,0x39b,0x39c,0x39d,0x3ab,0x3ac,0x3ad,0x3ae,0x3bc,0x3de,0x3ef,0x456,0x457,0x458,0x459,0x45a,0x45b,0x45c,0x45d,0x45e,0x45f,0x467,0x468,0x469,0x46a,0x46b,0x46c,0x46d,0x478,0x479,0x47a,0x47b,0x47c,0x47d,0x489,0x48a,0x48b,0x48c,0x48d,0x49a,0x49b,0x49c,0x49d,0x4ab,0x4ad,0x4ae,0x4bc,0x4bf,0x4cd,0x567,0x568,0x569,0x56a,0x56b,0x56c,0x56d,0x56e,0x578,0x579,0x57a,0x57b,0x57c,0x57d,0x57e,0x589,0x58a,0x58b,0x58c,0x58d,0x58e,0x59a,0x59b,0x59c,0x59d,0x5ab,0x5ac,0x5ad,0x5ae,0x5af,0x5bc,0x5bd,0x5cd,0x5de,0x5ef,0x678,0x679,0x67a,0x67b,0x67d,0x67e,0x689,0x68a,0x68b,0x68c,0x68d,0x68e,0x69a,0x69b,0x69c,0x69d,0x69f,0x6ab,0x6ac,0x6ad,0x6ae,0x6bc,0x6bd,0x6bf,0x6cd,0x6cf,0x6de,0x6ef,0x789,0x78a,0x78b,0x78c,0x78d,0x79a,0x79b,0x79c,0x79d,0x7ab,0x7ac,0x7ad,0x7ae,0x7bc,0x7bd,0x7be,0x7cd,0x7de,0x7df,0x7ef,0x89a,0x89b,0x89c,0x89d,0x89e,0x89f,0x8ab,0x8ac,0x8ad,0x8ae,0x8bc,0x8bd,0x8be,0x8cd,0x8ce,0x8cf,0x8de,0x8ef,0x9ab,0x9ac,0x9ad,0x9ae,0x9bc,0x9bd,0x9bf,0x9cd,0x9ce,0x9cf,0x9de,0x9df,0x9ef,0xabc,0xabd,0xabf,0xacd,0xace,0xacf,0xade,0xadf,0xaef,0xbcd,0xbce,0xbcf,0xbde,0xbdf,0xbef,0xcde,0xcef,0xdef,0x1105,0x1106,0x1107,0x1108,0x110a,0x110d,0x1116,0x1117,0x1118,0x1119,0x111a,0x111b,0x1127,0x1128,0x112a,0x112b,0x112d,0x112e,0x1138,0x1139,0x113a,0x113b,0x113d,0x113e,0x113f,0x114a,0x114b,0x114d,0x114e,0x115b,0x115d,0x115e,0x115f,0x116d,0x116e,0x116f,0x117d,0x117e,0x117f,0x1205,0x1206,0x1207,0x1208,0x1209,0x120a,0x120b,0x1216,0x1217,0x1218,0x1219,0x121a,0x121b,0x1227,0x1228,0x1229,0x122a,0x122b,0x122c,0x122d,0x1238,0x1239,0x123a,0x123b,0x123c,0x123d,0x123f,0x124a,0x124b,0x124c,0x124d,0x124e,0x124f,0x125b,0x125c,0x125d,0x125e,0x125f,0x126c,0x126d,0x126f,0x127f,0x128f,0x129f,0x12af,0x1305,0x1306,0x1307,0x1308,0x1309,0x130a,0x130b,0x1316,0x1317,0x1318,0x1319,0x131a,0x131b,0x1327,0x1328,0x1329,0x132a,0x132b,0x132c,0x132d,0x1338,0x1339,0x133a,0x133b,0x133c,0x133d,0x133f,0x134a,0x134b,0x134c,0x134d,0x134e,0x134f,0x135b,0x135c,0x135d,0x135e,0x135f,0x136c,0x136d,0x136f,0x137f,0x138f,0x139f,0x13af,0x1405,0x1406,0x1407,0x1408,0x140a,0x140d,0x1416,0x1417,0x1418,0x1419,0x141a,0x141b,0x1427,0x1428,0x142a,0x142b,0x142d,0x142e,0x1438,0x1439,0x143a,0x143b,0x143d,0x143e,0x143f,0x144a,0x144b,0x144d,0x144e,0x145b,0x145d,0x145e,0x145f,0x146d,0x146e,0x146f,0x147d,0x147e,0x147f]

def point16 (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag12 (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def atom (i : Nat) : Atom :=
  let n := physical.getD i 0
  if n < 4096 then .inl (point16 (n / 256), point16 (n / 16), point16 n)
  else .inr (tag12 ((n - 4096) / 256), point16 (n / 16), point16 n)

def asLit (v : Nat) : Atom × Bool := (atom (v / 2), decide (v % 2 = 1))
def model (h : Coloring) (v : Nat) : Prop := atomValue h (atom (v / 2)) = decide (v % 2 = 1)

theorem opposite (h : Coloring) (v : Nat) : model h v → ¬ model h (W129Proof.opp v) := by
  intro hp hn
  have d : (W129Proof.opp v) / 2 = v / 2 := by unfold W129Proof.opp; split <;> omega
  have e : (W129Proof.opp v) % 2 ≠ v % 2 := by unfold W129Proof.opp; split <;> omega
  unfold model at hp hn
  rw [d] at hn
  have eq := hp.symm.trans hn
  by_cases a : v % 2 = 1 <;> by_cases b : (W129Proof.opp v) % 2 = 1 <;> simp_all

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),false),((6,7,9),true),
  ((6,8,9),true),((3,4,5),false),((10,11,12),false),((7,9,10),false),((1,2,3),false),((12,13,14),true),((13,14,15),true)]

/-- Recover a geometric rule from a numeric clause. Every proposed rule is tested below. -/
def guess : AtomClause → Rule
  | [(.inl (a,b,c), s)] => .unit a b c s
  | [(.inr (k,a,b), _), (.inr _, _)] =>
      if k.val = 3 then .joined44 a b else .joined35 a b
  | [(.inl (a,x,b), _), (.inr _, _)] => .end3True a x b
  | [(.inl (a,x,y), s), (.inl (_,_,b), _), (.inr _, _)] =>
      if s then .end4False a x y b else .end4True a x y b
  | [(.inl (a,x,y), _), (.inl (_,_,z), _), (.inl (_,_,b), _), (.inr _, _)] =>
      .end5False a x y z b
  | [(.inl (a,b,c), _), (.inl (_,_,d), _), (.inl (_,_,e), _), (.inl (_,_,f), _)] =>
      .noFalse6 a b c d e f
  | [(.inl (a,b,c), f), (.inl (_,y,d), m), (.inl (z,_,e), _)] =>
      if f = m then .noTrue5 a b c d e
      else if b = y then .packet a b c d (if z = a then 0 else 1) (!f)
      else .packet a b y d (if c = y then 2 else 3) (!f)
  | _ => .unit 0 0 0 false

def translated (i : Nat) := (W129Proof.db i).map asLit

def sourceOK (i : Nat) : Bool :=
  let c := translated i
  let r := guess c
  decide (r.Valid units) && decide (r.clause = c)

theorem sourceSound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    {i : Nat} (ok : sourceOK i = true) : W93Rup.Satisfied (model h) (W129Proof.db i) := by
  have hpair := Bool.and_eq_true_iff.mp ok
  let r := guess (translated i)
  have valid : r.Valid units := of_decide_eq_true hpair.1
  have shape : r.clause = translated i := of_decide_eq_true hpair.2
  have raw := clause_sound hp hn hu valid
  obtain ⟨entry, hentry, hv⟩ := List.any_eq_true.mp raw
  rw [shape] at hentry
  obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hentry
  refine ⟨v, hm, ?_⟩
  simpa [asLit, model] using hv

def SourceSlice (a b : Nat) := ∀ i, a ≤ i → i < b → sourceOK i = true
theorem sourceChecked {start n : Nat}
    (h : ((List.range n).all fun k => sourceOK (start+k)) = true) : SourceSlice start (start+n) := by
  intro i hlo hhi
  have hmem : i-start ∈ List.range n := List.mem_range.mpr (by omega)
  have hy := List.all_eq_true.mp h (i-start) hmem
  have he : start + (i-start) = i := by omega
  simpa only [he] using hy
theorem sourceJoin {a b c : Nat} (l : SourceSlice a b) (r : SourceSlice b c) : SourceSlice a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact l i ha hb
  · exact r i (Nat.le_of_not_lt hb) hc

end W129Geom


namespace W129Geom
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source0 : PLift (SourceSlice 0 64) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source64 : PLift (SourceSlice 64 128) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source128 : PLift (SourceSlice 128 192) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source192 : PLift (SourceSlice 192 256) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source256 : PLift (SourceSlice 256 320) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source320 : PLift (SourceSlice 320 384) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source384 : PLift (SourceSlice 384 448) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source448 : PLift (SourceSlice 448 512) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source512 : PLift (SourceSlice 512 576) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source576 : PLift (SourceSlice 576 640) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source640 : PLift (SourceSlice 640 704) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source704 : PLift (SourceSlice 704 768) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source768 : PLift (SourceSlice 768 832) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source832 : PLift (SourceSlice 832 896) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source896 : PLift (SourceSlice 896 960) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source960 : PLift (SourceSlice 960 1024) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1024 : PLift (SourceSlice 1024 1088) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1088 : PLift (SourceSlice 1088 1152) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1152 : PLift (SourceSlice 1152 1216) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1216 : PLift (SourceSlice 1216 1280) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1280 : PLift (SourceSlice 1280 1344) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1344 : PLift (SourceSlice 1344 1408) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1408 : PLift (SourceSlice 1408 1472) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1472 : PLift (SourceSlice 1472 1536) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1536 : PLift (SourceSlice 1536 1600) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1600 : PLift (SourceSlice 1600 1664) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1664 : PLift (SourceSlice 1664 1728) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1728 : PLift (SourceSlice 1728 1792) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1792 : PLift (SourceSlice 1792 1856) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1856 : PLift (SourceSlice 1856 1920) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1920 : PLift (SourceSlice 1920 1984) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1984 : PLift (SourceSlice 1984 2048) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2048 : PLift (SourceSlice 2048 2112) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2112 : PLift (SourceSlice 2112 2176) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2176 : PLift (SourceSlice 2176 2240) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2240 : PLift (SourceSlice 2240 2304) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2304 : PLift (SourceSlice 2304 2368) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2368 : PLift (SourceSlice 2368 2432) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2432 : PLift (SourceSlice 2432 2496) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2496 : PLift (SourceSlice 2496 2560) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2560 : PLift (SourceSlice 2560 2624) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2624 : PLift (SourceSlice 2624 2687) := ⟨sourceChecked (n := 63) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W129Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source64.down) (sourceJoin source128.down source192.down)) (sourceJoin (sourceJoin source256.down source320.down) (sourceJoin source384.down source448.down))) (sourceJoin (sourceJoin (sourceJoin source512.down source576.down) (sourceJoin source640.down source704.down)) (sourceJoin (sourceJoin source768.down source832.down) (sourceJoin source896.down source960.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source1024.down source1088.down) (sourceJoin source1152.down source1216.down)) (sourceJoin (sourceJoin source1280.down source1344.down) (sourceJoin source1408.down source1472.down))) (sourceJoin (sourceJoin (sourceJoin source1536.down source1600.down) (sourceJoin source1664.down source1728.down)) (sourceJoin (sourceJoin source1792.down source1856.down) (sourceJoin source1920.down source1984.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source2048.down source2112.down) (sourceJoin source2176.down source2240.down)) (sourceJoin (sourceJoin source2304.down source2368.down) (sourceJoin source2432.down source2496.down))) (sourceJoin source2560.down source2624.down))) i (Nat.zero_le i) hi)
end W129Geom
namespace W129Bridge
open W40Coloring

private abbrev On (g : Coloring) (t : Bool) (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → g x y z = t

private theorem spread {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

private theorem card3 {a b c : Point} (ab : a < b) (bc : b < c) :
    ({a, b, c} : Finset Point).card = 3 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne]

set_option maxHeartbeats 1200000 in
private theorem on3 {g : Coloring} {t : Bool} {a b c : Point}
    (ab : a < b) (bc : b < c)
    (sabc : g a b c = t) : On g t ({a, b, c} : Finset Point) := by
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ncc : ¬ c < c := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card4 {a b c d : Point} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a, b, c, d} : Finset Point).card = 4 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne]

set_option maxHeartbeats 1200000 in
private theorem on4 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sabc : g a b c = t)
    (sbcd : g b c d = t) : On g t ({a, b, c, d} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have ndd : ¬ d < d := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card5 {a b c d e : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ({a, b, c, d, e} : Finset Point).card = 5 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne]

set_option maxHeartbeats 1200000 in
private theorem on5 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t) : On g t ({a, b, c, d, e} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nee : ¬ e < e := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card6 {a b c d e f : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ({a, b, c, d, e, f} : Finset Point).card = 6 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne, ((((ab.trans bc).trans cd).trans de).trans ef).ne, (((bc.trans cd).trans de).trans ef).ne, ((cd.trans de).trans ef).ne, (de.trans ef).ne, ef.ne]

set_option maxHeartbeats 1200000 in
private theorem on6 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t)
    (sdef : g d e f = t) : On g t ({a, b, c, d, e, f} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨scdf, scef⟩ := spread hp cd de ef scde sdef
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  obtain ⟨sbcf, sbdf⟩ := spread hp bc cd (de.trans ef) sbcd scdf
  have sbef := (spread hp (bc.trans cd) de ef sbde sdef).2
  obtain ⟨sabf, sacf⟩ := spread hp ab bc ((cd.trans de).trans ef) sabc sbcf
  have sadf := (spread hp (ab.trans bc) cd (de.trans ef) sacd scdf).2
  have saef := (spread hp ((ab.trans bc).trans cd) de ef sade sdef).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nfa : ¬ f < a := not_lt_of_ge ((((ab.trans bc).trans cd).trans de).trans ef).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have nfb : ¬ f < b := not_lt_of_ge (((bc.trans cd).trans de).trans ef).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have nfc : ¬ f < c := not_lt_of_ge ((cd.trans de).trans ef).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nfd : ¬ f < d := not_lt_of_ge (de.trans ef).le
  have nee : ¬ e < e := lt_irrefl _
  have nfe : ¬ f < e := not_lt_of_ge ef.le
  have nff : ¬ f < f := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

theorem semanticToH4
    (solve : ∀ g : Coloring, Packet g →
      g 6 7 8 = true → g 7 8 9 = false → g 6 7 9 = true → g 6 8 9 = true →
      g 3 4 5 = false → g 10 11 12 = false → g 7 9 10 = false → g 1 2 3 = false → g 12 13 14 = true → g 13 14 15 = true → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch s0 s1 s2
  obtain ⟨h678, h789, h679, h689, h345⟩ := hbase
  obtain ⟨h101112, h7910⟩ := hbranch
  rcases solve g hp h678 h789 h679 h689 h345 h101112 h7910 s0 s1 s2 with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h
    exact False.elim (no5 ⟨{a,b,c,d,e}, card5 ab bc cd de,
      on5 hp ab bc cd de s1 s2 s3⟩)
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,s1,s2,s3,s4⟩ := h
    exact False.elim (no6 ⟨{a,b,c,d,e,f}, card6 ab bc cd de ef,
      on6 hp ab bc cd de ef s1 s2 s3 s4⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,haxy,hxyb,hauv,huvb⟩ := h
    apply Or.inl
    refine ⟨a,b,{a,u,v,b},{a,x,y,b},ax.trans (xy.trans yb),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card4 au uv vb, card4 ax xy yb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans (xy.trans yb)).le | exact au.le | exact (uv.trans vb).le | exact (au.trans uv).le | exact vb.le | exact ax.le | exact (xy.trans yb).le | exact (ax.trans xy).le | exact yb.le
    · intro i hi j hj k hk ij jk _
      exact on4 hp au uv vb hauv huvb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on4 hp ax xy yb haxy hxyb i hi j hj k hk ij jk
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,haxb,hauv,huvw,hvwb⟩ := h
    apply Or.inr
    refine ⟨a,b,{a,u,v,w,b},{a,x,b},ax.trans xb,
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card5 au uv vw wb, card3 ax xb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans xb).le | exact au.le | exact (uv.trans (vw.trans wb)).le | exact (au.trans uv).le | exact (vw.trans wb).le | exact (au.trans (uv.trans vw)).le | exact wb.le | exact ax.le | exact xb.le
    · intro i hi j hj k hk ij jk _
      exact on5 hp au uv vw wb hauv huvw hvwb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on3 ax xb haxb i hi j hj k hk ij jk

end W129Bridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
  apply W129Bridge.semanticToH4
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply W129Geom.finiteOutcome h hp
  intro u hu
  simp only [W129Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
