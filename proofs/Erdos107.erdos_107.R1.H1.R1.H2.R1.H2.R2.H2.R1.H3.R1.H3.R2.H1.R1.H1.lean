import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1
import Mathlib

/-! Finite sixteen-point certificate, using W40 geometric rules, W93 RUP replay, and the W138 seven-pin adapter. -/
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



namespace W93Proof
def lit0 : Array Nat := #[8879345665,8875153408,8665442304,8887738369,8883546112,8678027265,8904523777,8946507777,8719966211,8963235843,8963289093,8967436290,8980021251,9017767940,9055526917,9055592453,9131020297,9139413001,9198137357,9223335953,9294620690,9315598355,9332379667,9382703125,8829067285,9449816087,9466597399,9609207835,9688918046,9772804128,0x25a415029,0x25b416029,0x25f41602b,0x260c1702b,0x265c1702d,0x26fc1c031,0x27281b832,0x280c1f03b,9223417925,9223454789,9223454791,9231810629,9227618372,9227655236,8980156485,9252796484,9265381445,9017903174,9298919495,9294727238,9030488135,9307312199,9303119942,9315704903,9332490311,9332551751,9332551761,9357664327,9357725767,9089208393,9382809673,9391202377,9395402824,9407987785,9114390601,9412188232,9449922635,9450029131,9454123082,9466708043,9462515786,9466810443,9475100747,9491882059,9491984459,9512843340,9525428301,9177307212,9529628748,9609322577,9022132313,9017940056,9663862872,9672255576,9680648280,9701650521,9705826392,9760333915,9768726619,9772927066,9793904731,9789712474,9810669661,9865201758,9881987166,9882069086,0x258438067,0x25a435069,0x25a440069,0x25b437069,0x25b44106f,0x25f43706b,0x260c3906b,0x265c3906f,0x265c4806f,0x26d43c077,0x26d83d876,9143838838,0x26e83e876,0x26f03f876,0x270044876,9169000568,0x27183d878,0x27283e878,0x280c41081,0x281042880,0x287c43083,0x28ac44085,0x28d444087,0x2a744808f,9299083415,9668182167,9668214935,9307476119,9676607639,9315868823,9684967575,9685000343]
def lit1 : Array Nat := #[9324261527,9332654231,9701752983,9701785751,9710145687,9718571159,9726963863,9382973593,9760460953,9760530585,9756338328,9760530587,9756338330,9391366297,9387174040,9768853657,9764661400,9768923289,9768923293,9399759001,9773054104,9777315993,9773123736,9777315999,9773123742,9403959448,9781446808,9785708697,9416544409,9412352152,9794031769,9789909144,9789909154,9798301848,9810895005,9814997146,9819287707,9815095450,9815095454,9827680411,9827680417,9471072410,9831782554,9840273562,9513007260,9865328796,9865455772,9865455774,9878040733,9529792668,9882114204,9563347102,9924204702,9932597414,0x2564550a9,0x25645e0a9,0x256c5f0ad,0x2574600a9,0x2570608a8,0x2570608ae,0x257c610b1,0x2584590a9,0x2580628a8,0x25885a8a8,0x2588638a8,0x2598658a8,0x25a4560ab,0x25a4660ab,0x25a4660ad,0x25ac670ab,0x25a8678aa,0x25b4580ab,0x25b4680ab,0x25b4680b1,0x25b8698aa,0x25cc5b0ab,0x25c85b8aa,0x25cc6b0ab,0x25d45c0ab,0x25e86e8ac,9525625005,0x25f4580ad,0x25f46f0ad,9529825452,0x25f8708ac,0x25fc700b3,9546610860,0x260c5b0ad,0x26085b8ac,0x260c720ad,0x260c720b7,0x26145c0ad,0x2630758ae,0x2630758b4,0x2654780b1,0x265c5b0b1,0x265c790b1,0x265c790b7,0x26647a0b1,0x26a45c0b7,0x26a47d0b7,0x26d4660bf,0x26d0668be,0x26d8608bc,0x26d8678bc,0x26d8678c0,0x26e4680bd,0x26e8628bc,0x26e8698bc,0x26e8698c4,0x26f06a8bc,0x2718608be,0x27186e8c0,0x27246f0bf,0x27246f0c3,9529862334,0x2728628be,0x2728708be,0x2730638be,0x2754610c1,0x2754730c1,0x2754730c3,0x275c620c1,0x2760758c0,0x2800678cc,0x28006e8cc,0x28006e8ce,0x280c680cd]
def lit2 : Array Nat := #[0x280c6f0cd,9529891020,0x2810698cc,0x281c6a0cd,9550868685,9546676428,0x28246b0cd,0x2824720cd,0x283c730cf,0x2844690cf,0x2874780d5,0x287c6b0d1,0x287c790d1,0x28d46c0d7,0x28ec7f0d9,0x290c700dd,0x2930778e0,0x2a00768e8,0x2a74790ef,0x2a8c790f1,0x2aac7a0f3,0x2aac7d0f3,0x256481101,0x25648b103,9764874496,9773267200,0x25708d900,0x25708d906,0x25788e900,9790052608,0x25808f900,9798445312,0x258890900,0x25a491105,0x25a091904,9815210242,0x25a883902,0x25a892902,0x25a892906,0x25b484103,0x25b493103,9831995650,0x25b894902,0x25c095902,0x25cc87103,0x25c887902,9865541892,0x25e883904,0x25e898904,0x25f484105,9882327300,0x25f885904,0x25f89a904,0x260887904,0x261488105,9911681287,9915881734,0x26309f906,0x26309f90c,0x2648a290a,0x265c87109,0x265ca410f,0x266488109,0x2678a690a,9999780106,0x26d491117,0x26d491119,0x26d091918,9819443479,9815251222,0x26d88d916,0x26d892916,0x26d89291a,0x26e493117,0x26e88f916,0x26ec94117,0x26e894916,0x26e89491e,0x26f095916,0x26fc96117,0x270097916,9865582872,0x27188d918,0x271898918,0x27189891a,0x27248e119,0x272499119,0x27249911d,9882368280,0x27288f918,0x27289a918,0x27289a91e,0x27548e11b,0x27549d11b,0x27549d11d,9920114971,0x275c8f11b,0x27588f91a,0x275c9e11b,0x27609091a,0x27609f91a,0x27609f920,0x2784a211d,9957869852,9983035678,0x27a89091e,0x27a8a691e,0x280098922,0x280098924,0x280c93123,0x280c99123,9882388770,0x281094922,0x28109a922,9890781474,0x282496123,0x28249c123,0x28209c922,0x283c9d125,0x283c9d127,0x284494125,0x284094924,0x28489f924,0x2898a692a,0x290c9a131,0x2930a2934,0x29649b135,0x29c89e93a]
def lit3 : Array Nat := #[0x29f89f93c,0x2a00a093c,0x2a44ab143,0x2a94a5147,0x2aaca5149,0x2ae0a894c,0x2b20aa952,0x25a4ad159,0x26d4ad159,0x26d4b4159,0x25acae159,0x26dcae159,0x25b4af159,0x26e4af159,0x26e4b6159,0x25bcb0159,0x26ecb0159,0x26ecb7159,0x26fcb9159,0x25e8ae95a,0x2718ae95a,0x2718bd95a,0x2724af15b,0x2724be15b,0x2724be15f,0x25f8b095a,0x2728b095a,0x2728bf95a,0x273cb215b,0x273cc115b,0x273cc1165,0x2610b395a,0x2754af15d,0x2754c415d,0x2754c415f,0x275cb015d,0x2758c595c,0x2760c695c,0x264cb015f,0x2794cb15f,0x2790cb964,0x27a4cd15f,0x27a8cf960,0x27bcd1161,0x27b8d1960,0x27ccd2163,0x27e4d4165,0x27e0d4964,0x27f4d6165,0x2800b5968,0x2800bd968,0x2800bd96a,0x280cb6169,0x280cbe169,0x280cbe16d,0x25f8b7968,0x2810bf968,0x281cb8169,0x281cc0169,0x260cb9169,0x2824b9169,0x2820b9968,0x2824c1169,0x282cc2169,0x283cb616b,0x283cc416d,0x262cb716b,0x2658b996c,0x287ccb16d,0x2878cb96c,0x2894ce16d,0x28a4d016f,0x28acd116f,0x28acd1175,0x26a4ba173,0x28d4d4173,0x28e4d6173,0x28ecd7175,0x2904c417d,0x290cbf17b,0x291cc117b,0x2930c997e,0x2944c117d,0x2940c197c,0x2944cb17d,0x2940cb97c,0x2940cb982,0x294ccc17d,0x2954cd17d,0x295cc317d,0x295cce17d,0x2964c017f,0x296cd0183,0x2974c217f,0x2970c297e,0x2970d197e,0x2984d2181,0x2984d2183,0x2988d3984,0x26a4c2183,0x299cd4183,0x2998d4982,0x2998d4984,0x29a4d5183,0x29acd6183,0x29bcd8187,0x29f8c698a,0x2a04d018b,0x2a0cd118b,0x2a6cca193,0x2a74cb193,0x2a8ccb195,0x2a8cd2197,0x2a94cc195,0x26a4cc197,0x2aaccc197,0x2aacd4197,0x2aa8d4996,0x2aa8d4998,0x2ab4cd197,0x2ab4d5197,0x2abcd6197,0x2ac4d7199,0x2ad4d919b,0x2adcd21a1,0x2ae0d199e,0x2afcd41a3,0x2af8d49a2]
def lit4 : Array Nat := #[0x2b20d39a4,0x2b20d49a6,0x2b54d71a9,0x2800db9b4,0x2800e39b4,0x2800e39b6,0x2724dc1b5,0x2728dd9b4,0x2810dd9b4,0x2810e59b4,0x2730de9b4,0x2738df9b4,0x2820df9b4,0x2820e79b4,0x2748e19b4,0x275cdd1b7,0x2758dd9b6,0x2840eb9b6,0x2848ec9b6,0x2768df9b6,0x2850df9b6,0x2854ed1b7,0x2790df9b8,0x27a8de9ba,0x28b4f81bb,0x28c0fa9bc,0x28e8ff9c2,0x2904ea1c9,0x275ce51c7,0x290ce51c7,0x2908eb9ca,0x2914ec1cd,0x2784e51c9,0x2934e51c9,0x2934f01c9,0x2944e71c9,0x2944f21c9,0x294ce81c9,0x294cf31c9,0x2954f41c9,0x2964e61cb,0x2964f51cb,0x296cf61cf,0x2984f91cf,0x2988fa9cc,0x2990e99cc,0x2990fb9cc,0x299ce81cf,0x299cfc1cf,0x2998fc9d0,0x29a0fd9ce,0x2784eb1d5,0x29cceb1d5,0x29ccf01d5,0x27acec1d7,0x29f8ec9d6,0x29f8f59d6,0x27d0ee9d8,0x2a70f29e0,0x2aacf31e5,0x2adcf91eb,0x2ae0f79ea,0x2ae0fa9ea,0x2ae8f89ea,0x2ae8fb9ea,0x2afcfc1ed,0x2b0cff1ef,0x2b20fa9f2,0x283901a00,0x290902a00,0x290908a00,0x29210ba00,0x29290ca00,0x286d02203,0x293502203,0x287503203,0x287d04203,0x294504203,0x29450f203,0x294d05203,0x294d10203,0x295511203,0x295d12203,0x296503205,0x296513205,0x296d04205,0x296d14209,0x297505205,0x297115a04,0x297115a0a,0x298517209,0x298918a06,0x298918a0a,0x299119a06,0x299d05209,0x299d1a209,0x29991aa08,0x299d1a20b,0x29991aa0a,0x29a51b209,0x29ad1c209,0x29b11da0a,0x29b11da0c,0x29bd1e20b,0x29cd0d20f,0x29f913a10,0x29fd13213,0x29f913a12,0x28a10aa10,0x28ad0b211,0x2a0915a16,0x28bd0a213,0x2a2517215,0x2a290ba12,0x2a2918a16,0x2a3119a12,0x2a411aa14,0x2a451a217,0x2a411aa16,0x2a491ba14,0x2a591da16,0x2a750f21b,0x2a710fa1a,0x2aad1021f,0x2aad1a21f,0x2aa91aa1e,0x2aa91aa20,0x2ab51121f]
def lit5 : Array Nat := #[0x2ab51b21f,0x2abd1c21f,0x2ac51d221,0x2ad51f223,0x2add17227,0x2add17229,0x2ae115a26,0x2ae118a26,0x2ae916a26,0x2ae919a26,0x2ae919a2c,0x2af915a28,0x2b091da2a,0x2b091da2c,0x2b2118a2e,0x2b391da32,0x2b511da36,0x29cd26241,0x29dd28241,0x29e529241,0x29ed2a241,0x29f52b241,0x296522243,0x29f92ca42,0x29f92ca44,0x296d23243,0x297524243,0x299d24247,0x2a4533247,0x2a4533249,0x2a692ca4c,0x2a692ca4e,0x296d2824d,0x2a712da4c,0x2a712da50,0x2a792ea4c,0x2a812fa4c,0x29852824f,0x2a8930a4e,0x2a8930a50,0x2a9131a4e,0x299d29251,0x299929a50,0x2aa933a50,0x2ab134a50,0x2ab134a54,0x2add2d259,0x2add30259,0x298d2e259,0x2ae52e259,0x2ae531259,0x2aed2f259,0x2afd2e25b,0x2afd3325b,0x2b053425b,0x2b092fa5c,0x2b0d3625d,0x2b0d3625f,0x299d31261,0x2b5536267,0x2b6d3826d,0x29fd3a273,0x2a753b273,0x2a093ca72,0x2a8d3b275,0x2a293ca74,0x2aa948a76,0x2ab149a76,0x2add4427f,0x2add44281,0x2ae141a7e,0x2ae145a7e,0x2ae946a7e,0x2af147a7e,0x2a4141a80,0x2af941a80,0x2af948a80,0x2b0149a84,0x2b2145a88,0x2b2148a8a,0x2b3946a8a,0x2add5129b,0x2add5129d,0x2aed5329b,0x2b0d5829f,0x2b2152aa2,0x2b2155aa4,0x2b2d532a3,0x2b3d582a7,0x2b4d5a2a7,0x2b55562ab,0x2b55582ab,0x2b5158aaa,0x2b6d592b1,0x2b6d5a2b1,0x2afd5c2b7,0x2b255c2b7,0x2b2d5d2b7,0x2b095dab8,0x2b395dab8,0x2b3961ab8,0x2b3d612bb,0x2b4162ab8,0x2b4963aba,0x2b4963abc,0x2b5161abe,0x2b6163ac0,0x2b6d622c3,0x2b5167ac8,0x2b5167aca,0x2b5968ac8,0x2b6169aca,0x2b6d682cf,0x2b6d692cf,0x2b6969ace,0x2b6d692d1,0x2b6969ad0,0x2b6d6c2d5,0x2b696cad4,0x2b6d6c2d7,9227608064,9235996672,9244385280,9252773888,9261162496,9269551104,9277939712,9294721024]
def lit6 : Array Nat := #[9303109632,9311498240,9319886848,9328275456,9336664064,9345052672,9378611200,9395388416,9412165632,9420554240,9437331456,9454112768,9470889984,9479278592,9512837120,9529614336,9571561472,9579950080,9588342784,9663856642,9672245250,9689022466,9705799682,9714188290,9756135426,9772912642,9789689858,9798078466,9814859778,9831636994,9840025602,9856802818,9865195522,9881972738,9923919874,9982648322,0x257033004,0x258033004,0x25a834004,0x25b834004,0x25f835004,0x263036004,0x264837004,0x26d83b006,0x26e83b006,0x26f03b006,0x27183c006,0x27283c006,0x27603d006,0x280040008,9756262416,9773039632,9798205456,9814986768,9831763984,9840152592,9865322512,9882099728,9915658256,9924046864,0x257054012,0x258854012,0x25a855012,0x25e856012,0x25f856012,0x263057012,0x26d85e014,0x27185f014,0x27285f014,0x276060014,0x280066016,0x25708001e,0x25888001e,0x25a88101e,0x25e88201e,0x25f88201e,0x26288301e,0x26308301e,0x26d88b020,0x26e88b020,0x26f08b020,0x27188c020,0x27288c020,0x27588d020,0x27608d020,0x27708d020,0x289894022,0x29f89e024,0x2718ad026,0x2758ae026,0x2800b4028,0x2800da030,0x2840db030,0x2848db030,0x2850db030,0x2898dd030,0x29f8eb034,0x2ae0f5036,0x29090003a,0x29f90803c,9756262468,9764651076,9773039684,9781428292,9789816900,9798205508,9814986820,9831764036,9840152644,9856929860,9865322564,9882099780,9915658308,9924046916,9949216836,9982775364,0x256854046,0x257054046,0x257854046,0x258054046,0x258854046,0x259054046,0x25a855046,0x25b855046,0x25c055046,0x25c855046,0x25d055046,0x25e856046]
def lit7 : Array Nat := #[0x25f856046,0x262857046,0x263057046,0x264858046,0x265858046,0x267859046,0x268859046,0x26a05b046,0x26d85e048,0x26e85e048,0x26f05e048,0x27005e048,0x27185f048,0x27285f048,0x275860048,0x276060048,0x278061048,0x27a862048,0x27b862048,0x27d863048,0x28006604a,0x28406704a,0x28486704a,0x28586704a,0x28686804a,0x28986904a,0x28c86a04a,0x29707004c,0x29f87404e,0x2a007404e,0x2a087404e,0x2a307504e,0x2a387504e,0x2ae07c052,0x257080058,0x258080058,0x258880058,0x25a881058,0x25b881058,0x25d081058,0x25e882058,0x25f882058,0x263083058,0x264884058,0x267885058,0x26d88b05a,0x26e88b05a,0x26f08b05a,0x27008b05a,0x27188c05a,0x27288c05a,0x27588d05a,0x27608d05a,0x27a88f05a,0x27b88f05a,0x28009105c,0x28989405c,0x29089805e,0x29709a05e,0x29f89e060,0x2a309f060,0x2ae0a6064,0x2718ad066,0x2760ae066,0x2800b4068,0x2908bd06a,0x2ab0cb06e,0x2800da076,0x2840db076,0x2848db076,0x2850db076,0x2858db076,0x2898dd076,0x28e8e0076,0x2908e3078,0x2970e5078,0x29f8eb07a,0x2a08eb07a,0x2a30ec07a,0x2a58ee07a,0x2ae0f507c,0x2ae8f507c,0x2b48fb07e,0x290900080,0x298903080,0x2ae113084,0x26d88b098,0x26e88b098,0x26f08b098,0x27008b098,0x27088b098,0x27188c098,0x27288c098,0x27588d098,0x27608d098,0x27708d098,0x27808e098,0x27a88f098,0x27b88f098,0x28009109a,0x28409209a,0x28489209a,0x28989409a,0x28c89509a,0x29089809c,0x29709a09c,0x29f89e09e,0x2a089e09e,0x2a309f09e,0x2a389f09e,0x2a58a109e,0x2aa8a40a0,0x2ae0a60a2,0x2ae8a60a2,0x2718ad0a8,0x2728ad0a8,0x2758ae0a8,0x2760ae0a8,0x2780af0a8,0x2790af0a8,0x27a8b00a8,0x27b8b00a8,0x2800b40aa,0x2848b50aa,0x2868b60aa,0x2898b70aa,0x28a0b70aa,0x28d0b90aa]
def lit8 : Array Nat := #[0x2908bd0ac,0x2998c10ac,0x29f8c50ae,0x2aa8cb0b0,0x2ae0cf0b2,0x2ae8cf0b2,0x2b50d40b6,0x2800da0bc,0x2840db0bc,0x2848db0bc,0x2858db0bc,0x2898dd0bc,0x28a8dd0bc,0x28c0de0bc,0x28c8de0bc,0x28d0df0bc,0x28d8df0bc,0x28e8e00bc,0x2908e30be,0x2970e50be,0x2988e60be,0x2990e60be,0x2998e70be,0x29a0e70be,0x29b0e80be,0x29f8eb0c0,0x2a10eb0c0,0x2a28ec0c0,0x2a30ec0c0,0x2a58ee0c0,0x2aa8f20c2,0x2ae0f50c4,0x2ae8f50c4,0x2af8f60c4,0x2b00f60c4,0x2b08f70c4,0x2b48fb0c6,0x2909000cc,0x2921000cc,0x2971020cc,0x2989030cc,0x2991030cc,0x2999040cc,0x29a1040cc,0x29f9080ce,0x2a31090ce,0x2a410a0ce,0x2a590b0ce,0x2aa90f0d0,0x2ae1130d2,0x2af9140d2,0x2b09150d2,0x2aa9280de,0x2ae93f0e8,0x2af13f0e8,0x2af9400e8,0x2b09410e8,0x2b39450ea,0x2b41450ea,0x2b51480ec,0x2718ad100,0x2728ad100,0x2758ae100,0x2760ae100,0x2768ae100,0x2770ae100,0x27a8b0100,0x27b8b0100,0x27d0b1100,0x27d8b1100,0x27e0b2100,0x27e8b2100,0x27f8b3100,0x2800b4102,0x2840b5102,0x2848b5102,0x2858b5102,0x2898b7102,0x28a8b7102,0x28c0b8102,0x28c8b8102,0x28d0b9102,0x28e8ba102,0x2908bd104,0x2930be104,0x2970bf104,0x2978bf104,0x2988c0104,0x2990c0104,0x2998c1104,0x29a0c1104,0x29b0c2104,0x29c8c4106,0x29d0c4106,0x29d8c4106,0x29e8c4106,0x29f8c5106,0x2a08c5106,0x2a10c5106,0x2a18c5106,0x2a28c6106,0x2a30c6106,0x2a58c8106,0x2a90ca108,0x2a98ca108,0x2aa8cb108,0x2ab0cb108,0x2ae0cf10a,0x2ae8cf10a,0x2af8d010a,0x2b00d010a,0x2b08d110a,0x2b20d210c,0x2b50d410e,0x2b68d7110,0x2800da116,0x2840db116,0x2848db116,0x2858db116,0x2860db116,0x2898dd116,0x28a8dd116,0x28c0de116,0x28c8de116,0x28d0df116,0x28d8df116,0x28e8e0116,0x2908e3118]
def lit9 : Array Nat := #[0x2970e5118,0x2978e5118,0x2988e6118,0x2990e6118,0x2998e7118,0x29a0e7118,0x29b0e8118,0x29f8eb11a,0x2a00eb11a,0x2a08eb11a,0x2a10eb11a,0x2a18eb11a,0x2a28ec11a,0x2a30ec11a,0x2a38ec11a,0x2a40ed11a,0x2a58ee11a,0x2a60ef11a,0x2aa8f211c,0x2ae0f511e,0x2ae8f511e,0x2af8f611e,0x2b00f611e,0x2b08f711e,0x2b38fa120,0x290900122,0x297102122,0x298903122,0x299103122,0x299904122,0x29a104122,0x29b105122,0x29f908124,0x2a3109124,0x2aa90f126,0x2ab10f126,0x2ae113128,0x2ae913128,0x2af914128,0x2b0114128,0x2b0915128,0x2b391812a,0x2b511a12c,0x2a9127132,0x2aa928132,0x2b3931136,0x2ae13f13c,0x2ae93f13c,0x2af13f13c,0x2af94013c,0x2b014013c,0x2b094113c,0x2b114113c,0x2b194213c,0x2b214413e,0x2b294413e,0x2b394513e,0x2b494613e,0x2b5148140,0x2b5948140,0x2b6149140,0x2b694b142,0x2b395c14c,0x2b415c14c,0x2b495d14c,0x2b515f14e,0x2b6961150,0x2b5164152,0x2b5964152,0x2b6165152,0x2b6967154,0x2970e515a,0x2988e615a,0x2990e615a,0x2998e715a,0x29b0e815a,0x29f8eb15c,0x2a08eb15c,0x2a18eb15c,0x2a28ec15c,0x2a30ec15c,0x2a68f015e,0x2a78f015e,0x2a90f115e,0x2aa8f215e,0x2ae0f5160,0x2ae8f5160,0x2af0f5160,0x2af8f6160,0x2b08f7160,0x290900168,0x291100168,0x29f90816a,0x2a910e16c,0x2aa90f16c,0x2ab10f16c,0x2ae11316e,0x2ae91316e,0x2b511a172,0x2a912717c,0x2a992717c,0x2aa92817c,0x2ab12817c,0x2b5133182,0x2ae13f18a,0x2ae93f18a,0x2af13f18a,0x2af94018a,0x2b014018a,0x2b094118a,0x2b214418c,0x2b294418c,0x2b394518c,0x2b414518c,0x2b494618c,0x2b694b190,0x2b395c19e,0x2b415c19e,0x2b495d19e,0x2b515f1a0,0x2b69611a2,0x2b51641a4,0x2b59641a4,0x2b61651a4,0x2b69671a6,0x2b696a1a8,0x2909001b4,0x2911001b4]
def lit10 : Array Nat := #[0x2921001b4,0x2971021b4,0x2979021b4,0x2989031b4,0x2991031b4,0x2999041b4,0x29a1041b4,0x29b1051b4,0x29f9081b6,0x2a09081b6,0x2a11081b6,0x2a19081b6,0x2a29091b6,0x2a31091b6,0x2a410a1b6,0x2a490a1b6,0x2a590b1b6,0x2a690d1b8,0x2a790d1b8,0x2a810d1b8,0x2a910e1b8,0x2a990e1b8,0x2aa90f1b8,0x2ab10f1b8,0x2ab90f1b8,0x2ac1101b8,0x2ae1131ba,0x2ae9131ba,0x2af1131ba,0x2af9141ba,0x2b01141ba,0x2b09151ba,0x2b19161ba,0x2b21171bc,0x2b39181bc,0x2b49191bc,0x2b511a1be,0x2b611b1be,0x2b691d1c0,0x2b39311cc,0x2b51331ce,0x2ae13f1d6,0x2ae93f1d6,0x2af13f1d6,0x2af9401d6,0x2b01401d6,0x2b09411d6,0x2b11411d6,0x2b19421d6,0x2b21441d8,0x2b29441d8,0x2b31441d8,0x2b39451d8,0x2b49461d8,0x2b51481da,0x2b694b1dc,0x2ae14d1e0,0x2ae94d1e0,0x2b395c1ea,0x2b415c1ea,0x2b495d1ea,0x2b515f1ec,0x2b61601ec,0x2b69611ee,0x2b51641f2,0x2b59641f2,0x2b61651f2,0x2b69671f4,0x29f921200,0x2a0921200,0x2a1121200,0x2a2922200,0x2a3122200,0x2a4123200,0x2a4923200,0x2a5924200,0x2b092e204,0x2b3931206,0x2b5133208,0x2b5933208,0x2b693620a,0x2ae13f210,0x2ae93f210,0x2af13f210,0x2af940210,0x2b0941210,0x2b2144212,0x2b3945212,0x2b4946212,0x2b5148214,0x2b5948214,0x2b694b216,0x2b395c226,0x2b415c226,0x2b495d226,0x2b515f228,0x2b696122a,0x2b516422e,0x2b616522e,0x2b6967230,0x2b395224e,0x2b5155250,0x2b6958252,0x2b696125c,0x2ae94d272,0x2b5155276,0x2b6156276,0x2b6958278,0x2b395c27e,0x2b415c27e,0x2b495d27e,0x2b515f280,0x2b595f280,0x2b6961282,0x2b5164288,0x2b5964288,0x2b6165288,0x2b696728a,0x2b395c29a,0x2b515f29c,0x2b51642a2,0x2b69672a4,0x2b696a2aa,0x2b69672b8,0x2b696a2c8,0x120625c22801,0x121225c22801,0x121e25c22801]
def lit11 : Array Nat := #[0x122225c22801,0x122625c22801,0x122a25c22801,0x122e26422801,0x124e26c22801,0x126627422801,0x127627c22801,0x12b22a423801,0x12da2ac23801,0x12e62ac23801,0x12ea2ac23801,0x12ee2ac23801,0x12f22ac23801,0x12fa2b423801,0x13062b423801,0x13122bc23801,0x132e2c423801,0x13322c423801,0x13362c423801,0x133a2c423801,0x13422cc23801,0x134a2d423801,0x13522dc23801,0x13562dc23801,0x135a2dc23801,0x135e2e423801,0x13622e423801,0x13662ec23801,0x13722f424801,0x13822f424801,0x13862f424801,0x13922fc24801,0x13aa30424801,0x13ca30c24801,0x13d230c24801,0x140633425801,0x143e34425801,0x144234425801,0x144634425801,0x144a34425801,0x145e35425801,0x146a35c25801,0x146e35c25801,0x147235c25801,0x147a36425801,0x147e36c25801,0x148237426801,0x14a237c26801,0x14a637c26801,0x14aa37c26801,0x14ae37c26801,0x14c238c26801,0x15063a427801,0x15363bc28801,0x15463c428801,0x15563cc28801,0x155a3cc28801,0x155e3cc28801,0x15623d428801,0x15663d428801,0x156a3dc28801,0x15aa3ec2a801,0x15ae3ec2a801,0x15b23f42a801,0x15b63fc2b801,0x12b24042c803,0x12da40c2c803,0x12fa4142c803,0x132e4242c803,0x13364242c803,0x133a4242c803,0x135243c2c803,0x135a43c2c803,0x13924642d803,0x13aa46c2d803,0x140648c2e803,0x144a49c2e803,0x14824c42f803,0x14c24dc2f803,0x155a52431803,0x14065a434805,0x147e5dc34805,0x14825ec35805,0x14ce60c35805,0x154665437805,0x155665c37805,0x155a65c37805,0x155e65c37805,0x156266437805,0x156666437805,0x156a66c37805,0x15aa6a439805,0x15b26ac39805,0x15b66bc3a805,0x14066d43b807,0x14ce82440809,0x154687441809,0x155687c41809,0x155a87c41809,0x155e87c41809,0x156a88c41809,0x15aa8d443809,0x15b28dc43809,0x15b68ec44809,0x156e9644680b,0x156ea6c4780d,0x15aaaac4880d,0x15aeaac4880d,0x15b2ab44880d,0x15b6ac44980d,0x15b6b544a80f,0x12fa4144b811,0x132e4244b811,0x134a4344b811,0x135243c4b811,0x135643c4b811,0x135a43c4b811,0x135e4444b811,0x13624444b811,0x136644c4b811,0x156252c50811,0x14065a455813,0x146a5cc55813,0x14725cc55813,0x14825ec56813,0x14a25f456813,0x14aa5f456813,0x14c260456813]
def lit12 : Array Nat := #[0x14ce60c56813,0x154665458813,0x155665c58813,0x155a65c58813,0x155e65c58813,0x156266458813,0x156666458813,0x15aa6a45b813,0x15b66bc5c813,0x146a6fc5e815,0x14aa7245f815,0x14a280c66817,0x14a680c66817,0x14aa80c66817,0x14ae80c66817,0x14c281c66817,0x155687c68817,0x155a87c68817,0x15aa8d46b817,0x15b68ec6c817,0x156e96470819,0x156ea6c7781b,0x15a6a9c7881b,0x15aaaac7981b,0x15aeaac7981b,0x15b2ab47981b,0x15b6ac47a81b,0x15b6b547d81d,0x147e5dc8181f,0x15b66bc8881f,0x14066d48b821,0x14aa7248c821,0x14066d4ac827,0x14a280cb4829,0x14a680cb4829,0x14aa80cb4829,0x14ae80cb4829,0x14c281cb4829,0x14ce824b4829,0x155687cb6829,0x155a87cb6829,0x15aa8d4b9829,0x156e964bf82b,0x156ea6cc982d,0x15aaaaccb82d,0x15aeaaccb82d,0x15b2ab4cb82d,0x15b6ac4cc82d,0x15b6b54d482f,0x15aa8d4df831,0x156ea6d0d83f,0x15aaaad0f83f,0x15aeaad0f83f,0x15b2ab50f83f,0x15b6ac51083f,0x15b6b551a841,0x15b6b5555843,0x12b24044b845,0x12da40c4b845,0x12e640c4b845,0x12ea40c4b845,0x12ee40c4b845,0x12f240c4b845,0x12fa4144b845,0x131241c4b845,0x132e4244b845,0x13324244b845,0x13364244b845,0x133a4244b845,0x134242c4b845,0x134a4344b845,0x135243c4b845,0x135643c4b845,0x135a43c4b845,0x13624444b845,0x136644c4b845,0x137245c4c845,0x137e45c4c845,0x13924644c845,0x13aa46c4c845,0x140648c4d845,0x143e49c4d845,0x144249c4d845,0x144a49c4d845,0x145e4ac4d845,0x146a4b44d845,0x14824c44e845,0x14a24cc4e845,0x14a64cc4e845,0x14aa4cc4e845,0x14ae4cc4e845,0x14ce4e44e845,0x155a52450845,0x156252c50845,0x137256454847,0x137e56454847,0x138256454847,0x138656454847,0x138a56454847,0x139256c54847,0x13aa57454847,0x13ca57c54847,0x13e658c54847,0x14065a455847,0x141e5ac55847,0x143e5b455847,0x145e5c455847,0x146a5cc55847,0x146e5cc55847,0x14725cc55847,0x14765d455847,0x147e5dc55847,0x14825ec56847,0x14a25f456847,0x14a65f456847,0x14aa5f456847,0x14ae5f456847,0x14c260456847,0x14ce60c56847,0x14da61456847,0x154665458847,0x155665c58847,0x155a65c58847,0x155e65c58847,0x156266458847,0x156666458847,0x156a66c58847,0x15aa6a45b847]
def lit13 : Array Nat := #[0x15ae6a45b847,0x15b26ac5b847,0x15b66bc5c847,0x14066d45e849,0x143e6e45e849,0x14426e45e849,0x14466e45e849,0x144a6e45e849,0x148271c5f849,0x14a27245f849,0x14a67245f849,0x14aa7245f849,0x14ae7245f849,0x14c27345f849,0x154678c61849,0x156e7ac62849,0x14a280c6684b,0x14a680c6684b,0x14aa80c6684b,0x14ae80c6684b,0x14c281c6684b,0x14ce8246684b,0x14d28246684b,0x14da82c6684b,0x15028446784b,0x15468746884b,0x155a87c6884b,0x155e87c6884b,0x15628846884b,0x156a88c6884b,0x156e89c6984b,0x15aa8d46b84b,0x15ae8d46b84b,0x15b28dc6b84b,0x15b68ec6c84b,0x15129146e84d,0x152291c6e84d,0x156a9546f84d,0x156e9647084d,0x15aa99c7284d,0x156ea6c77851,0x15a6a9c78851,0x15aaaac79851,0x15aeaac79851,0x15b2ab479851,0x15b6ac47a851,0x156666484859,0x14066d48b85b,0x141e6dc8b85b,0x14a27248c85b,0x14aa7248c85b,0x14c281c9185d,0x14ce8249185d,0x14d28249185d,0x151a84c9285d,0x15129149885f,0x152291c9885f,0x152691c9885f,0x15aaaaca4863,0x15b2ab4a4863,0x14066d4ac867,0x146a6fcac867,0x14a6724ad867,0x14aa724ad867,0x14a280cb4869,0x14a680cb4869,0x14aa80cb4869,0x14ae80cb4869,0x14c281cb4869,0x14ce824b4869,0x14d2824b4869,0x155687cb6869,0x155a87cb6869,0x1512914bd86b,0x152291cbd86b,0x152691cbd86b,0x156e964bf86b,0x15aa99cc186b,0x15b69b4c286b,0x156ea6cc986f,0x15aaaaccb86f,0x15aeaaccb86f,0x15b2ab4cb86f,0x15b6ac4cc86f,0x15b6b54d4873,0x156e96502881,0x15b29a504881,0x156ea6d0d883,0x15aaaad0f883,0x15aeaad0f883,0x15b2ab50f883,0x15b6ac510883,0x156e9fd2188b,0x15b2b052d88d,0x15b6b5555891,0x137256480897,0x137656480897,0x137e56480897,0x138256480897,0x138656480897,0x138a56480897,0x139256c80897,0x13aa57480897,0x13ca57c80897,0x13ce57c80897,0x13d257c80897,0x13f259480897,0x14065a481897,0x143e5b481897,0x14425b481897,0x14465b481897,0x144a5b481897,0x145e5c481897,0x146a5cc81897,0x146e5cc81897,0x14725cc81897,0x147a5d481897,0x147e5dc81897,0x14825ec82897,0x14a25f482897,0x14a65f482897,0x14aa5f482897,0x14ae5f482897,0x14c260482897,0x14ce60c82897,0x14d260c82897,0x14da61482897,0x150262c83897]
def lit14 : Array Nat := #[0x153664c84897,0x154665484897,0x155665c84897,0x155a65c84897,0x155e65c84897,0x156266484897,0x156666484897,0x156a66c84897,0x156e67c85897,0x15aa6a487897,0x15ae6a487897,0x15b26ac87897,0x15b66bc88897,0x14066d48b899,0x143e6e48b899,0x14426e48b899,0x14466e48b899,0x144a6e48b899,0x14526ec8b899,0x145e6f48b899,0x146a6fc8b899,0x146e6fc8b899,0x14726fc8b899,0x14a27248c899,0x14a67248c899,0x14aa7248c899,0x14ae7248c899,0x14c27348c899,0x14ce73c8c899,0x14d273c8c899,0x14da7448c899,0x150275c8d899,0x150675c8d899,0x15127648d899,0x15167648d899,0x152676c8d899,0x156e7ac8f899,0x14a280c9189b,0x14a680c9189b,0x14aa80c9189b,0x14ae80c9189b,0x14c281c9189b,0x14ce8249189b,0x14d28249189b,0x14da82c9189b,0x156e89c9489b,0x15129149889d,0x151a9149889d,0x152291c9889d,0x152691c9889d,0x156e9649a89d,0x156e9fc9e89f,0x156ea6ca28a1,0x15aaaaca48a1,0x15b2ab4a48a1,0x15b6ac4a58a1,0x14066d4ac8a9,0x14426e4ac8a9,0x144a6e4ac8a9,0x14a2724ad8a9,0x14a6724ad8a9,0x14aa724ad8a9,0x14ae724ad8a9,0x14c2734ad8a9,0x14ce73cad8a9,0x14d273cad8a9,0x14da744ad8a9,0x150675cae8a9,0x15aa7e4b28a9,0x14a280cb48ab,0x14a680cb48ab,0x14aa80cb48ab,0x14ae80cb48ab,0x14c281cb48ab,0x14ce824b48ab,0x14d2824b48ab,0x14da82cb48ab,0x152e85cb58ab,0x155687cb68ab,0x155a87cb68ab,0x156e89cb78ab,0x15aa8d4b98ab,0x1512914bd8ad,0x152291cbd8ad,0x152691cbd8ad,0x156e964bf8ad,0x159e98cc08ad,0x15aa99cc18ad,0x15b69b4c28ad,0x156e9fcc58af,0x156ea6cc98b1,0x15aaaaccb8b1,0x15aeaaccb8b1,0x15b2ab4cb8b1,0x15b6ac4cc8b1,0x15b6b54d48b7,0x1556944e48bf,0x155a944e48bf,0x156294ce48bf,0x156694ce48bf,0x15b69b4e88bf,0x156e9fceb8c1,0x15b6ac4f38c3,0x1556945018cd,0x156294d018cd,0x156e965028cd,0x15aa99d048cd,0x15aaaad0f8d1,0x15aeaad0f8d1,0x15b2ab50f8d1,0x15b6ac5108d1,0x1592add138d3,0x15b6b551a8d7,0x156e9fd218dd,0x1592add2c8e1,0x159eae52c8e1,0x15aaafd2d8e1,0x15b6b55558f3,0x14066d4ac901,0x156e964bf905,0x15aaaaccb909,0x15b6ac4cc909,0x15b6b54d490f,0x151284cdb917,0x154693ce4919,0x1556944e4919,0x155a944e4919,0x155e944e4919]
def lit15 : Array Nat := #[0x156694ce4919,0x156a954e4919,0x156e964e5919,0x15b29a4e7919,0x156e9fceb91b,0x156ea6cf091d,0x15aaaacf291d,0x156e96502923,0x15b2ab50f927,0x15b6b551a92d,0x156e9fd21931,0x159eae52c935,0x15b6b3d31937,0x159eae54d945,0x15b6b5555949,0x149a80cda959,0x149e80cda959,0x14a280cda959,0x14a680cda959,0x14aa80cda959,0x14ae80cda959,0x14b2814da959,0x14c281cda959,0x14ce824da959,0x14d2824da959,0x14da82cda959,0x1502844db959,0x1506844db959,0x151284cdb959,0x151684cdb959,0x155687cdc959,0x155a87cdc959,0x1562884dc959,0x156e89cdd959,0x15b28dcdf959,0x1512914e395b,0x152291ce395b,0x152691ce395b,0x154693ce495b,0x1556944e495b,0x155a944e495b,0x155e944e495b,0x156294ce495b,0x156694ce495b,0x156a954e495b,0x156e964e595b,0x15aa99ce795b,0x15ae99ce795b,0x15b29a4e795b,0x15b69b4e895b,0x156e9fceb95d,0x157ea04eb95d,0x15aaa44ed95d,0x15b2a4ced95d,0x156ea6cf095f,0x15aaaacf295f,0x15aeaacf295f,0x15b2ab4f295f,0x15b6ac4f395f,0x159eae4f5961,0x15aaafcf6961,0x154693d01969,0x154a93d01969,0x155694501969,0x155e94501969,0x156294d01969,0x156694d01969,0x156e96502969,0x159e98d03969,0x15aa99d04969,0x15ae99d04969,0x15b29a504969,0x15b69b505969,0x156e9fd0896b,0x157ea050896b,0x156ea6d0d96d,0x159ea950e96d,0x15a6a9d0e96d,0x15aaaad0f96d,0x15aeaad0f96d,0x15b2ab50f96d,0x15b6ac51096d,0x1592add1396f,0x15a6aed1396f,0x15b6b3d18971,0x15b6b551a973,0x156e9fd2197b,0x1592add2c97f,0x159eae52c97f,0x15aaafd2d97f,0x15b6b0d2e97f,0x15b6b3d31981,0x15b6b5533983,0x159eae54d993,0x15aaafd4e993,0x15b6b0d4f993,0x15b6b3d52995,0x15b6b5555997,0x15b6ac5299c9,0x1592add2c9cb,0x1596add2c9cb,0x159eae52c9cb,0x1592add3f9d7,0x159eae54d9e1,0x15b6b55559e5,0x156ea6d26a03,0x1592add2ca05,0x1596add2ca05,0x159eae52ca05,0x15aaafd2da05,0x15b2b052da05,0x15b6b0d2ea05,0x15b6b3d31a07,0x15b6b5533a09,0x159eae54da1b,0x15aaafd4ea1b,0x15b6b0d4fa1b,0x15b6b5555a1f,0x156ea6d39a41,0x1592add3fa43,0x1596add3fa43,0x15b6b0d41a43,0x15aab255ba59,0x15b6b3d5ca59,0x15b6b555fa5b,0x15b6b555fa9d,5870480,6255324]
def lit16 : Array Nat := #[5695526,0x2e4424000,0x2ccc2d803,0x2e4433004,0x2ccc4c811,0x2e4454012,0x2ccc8081f,0x17de26422801,5874578,6259422,5699592,5699606,5699624,0x2e4c25000,0x2cd425801,0x2e4c2e002,0x2cd42e803,0x2e4c34004,0x2e4c3b006,0x2cd43b807,0x2e4c4d010,0x2cd44d811,0x2e4c55012,0x2e4c5e014,0x2cd45e815,0x2e4c8101e,0x2cd48181f,0x2e4c8b020,0x2cd48b821,0x2cd4ac827,0x17e226c22801,0x17e22f424801,0x17e240c2c803,0x17e245c2d803,0x17e256433805,0x17e240c4b811,0x17e245c4c811,0x17e256454813,0x17e25648081f,5878676,0x2e5426000,0x2cdc2f803,0x2e5435004,0x2cdc3c807,0x2e544e010,0x2cdc4e811,0x2e5456012,0x2cdc8c821,5882774,0x2e5c27000,0x2ce427801,0x2ce430803,0x2e5c36004,0x2ce43d807,0x2e5c4f010,0x2ce44f811,0x2e5c57012,0x2e5c67016,0x2ce48381f,0x2e5c8d020,0x2ce48d821,0x2e5cae026,0x2e5cb5028,0x2e5cbd02a,0x2e5cdb030,0x2e5d0003a,5886872,6263520,5703692,5703706,5703724,5703742,0x2e6428000,0x2e6458012,0x2e6468016,0x2cece4833,0x2cecea835,0x2ced0183b,0x2ced0783d,0x17e628422801,0x17e62c423801,0x17e630c24801,0x17e634425801,0x17e637c26801,0x17e639c27801,0x17e64242c803,0x17e64742d803,0x17e649c2e803,0x17e64cc2f803,0x17e64ec30803,0x17e65f435805,0x17e67243c807,0x17e64244b811,0x17e649c4d811,0x17e64cc4e811,0x17e64ec4f811,0x17e65b455813,0x17e65f456813,0x17e67245f815,0x17e680c66817,0x17e65f48281f,0x17e66248381f,0x17e66e48b821,0x17e67248c821,0x17e67548d821,0x17e680c91823,0x17e6724ad827,0x17e680cb4829,0x17e680cda831,5890970,0x2e6c29000,0x2cf429801,0x2cf432803,0x2e6c38004,0x2cf43e807,0x2e6c51010,0x2cf451811,0x2e6c59012,0x2e6c62014,0x2cf48581f,0x2cf48f821,0x2e6cb0026,0x2e6cdd030,6267618,5707804,5707822,5707840,5707842]
def lit17 : Array Nat := #[0x17ea29c22801,0x17ea2dc23801,0x17ea32424801,0x17ea35c25801,0x17ea39426801,0x17ea4e42f803,0x17ea60c35805,0x17ea82440809,0x17ea60c56813,0x17ea82466817,0x17ea5cc8181f,0x17ea824b4829,5895068,6271716,5711946,5711976,0x2e7455046,0x2cfc8b85b,0x17ee45c4c845,0x17ee56480859,5899166,0x2e7c56046,0x2d048c85b,0x2d049185d,0x2d04da877,5903264,0x2d0c4f845,0x2e8457046,0x2d0c57847,0x2d0c60849,0x2e846704a,0x2e846e04c,0x2d0c83859,0x2d0c8d85b,0x2e849205c,0x2e84ae066,0x2e84b5068,0x2e84bd06a,0x2e84db076,0x2d0cdb877,0x2e8500080,5907362,6275814,5716048,5716066,5716078,5716098,0x2e8c50044,0x2e8c58046,0x2e8c6804a,0x2d148e85b,0x2d149d861,0x2d14e4879,0x2d14ea87b,0x2d1501881,0x17f24244b845,0x17f24744c845,0x17f249c4d845,0x17f24cc4e845,0x17f24ec4f845,0x17f25f456847,0x17f262457847,0x17f26e45e849,0x17f27245f849,0x17f280c6684b,0x17f283c6784b,0x17f29046e84d,0x17f257c80859,0x17f25b481859,0x17f25f482859,0x17f26e48b85b,0x17f27248c85b,0x17f27548d85b,0x17f280c9185d,0x17f283c9285d,0x17f2724ad867,0x17f280cb4869,0x17f280cda877,5911460,6279912,5720204,5720206,0x2e9451044,0x2d1c51845,0x2e9459046,0x2d1c62849,0x2e946904a,0x2d1c6984b,0x2e947004c,0x2d1c7484f,0x2e9477050,0x2d1c85859,0x2d1c8f85b,0x2e949405c,0x2d1c9485d,0x2e949a05e,0x2d1c9e861,0x2e94b0066,0x2e94b7068,0x2e94bf06a,0x2d1cc586d,0x2e94c906e,0x2e94dd076,0x2d1cdd877,0x2e94e5078,0x2d1ceb87b,0x2e9502080,0x2e950d082,0x17f642c4b845,0x17f647c4c845,0x17f64f44f845,0x17f662c57847,0x17f675c60849,0x17f675cae867,5915558,6284010,5724244,5724274,5724294,5724304,0x2e9c87058,0x2d24ed87b,0x17fa43c4b845,0x17fa4b44d845,0x17fa60c56847,0x17fa68459847,0x17fa6fc5e849,0x17fa73c5f849]
def lit18 : Array Nat := #[0x17fa7b462849,0x17fa8246684b,0x17fa87c6884b,0x17fa8a46984b,0x17fa91c6e84d,0x17fa9446f84d,0x17faa047484f,0x17faadc7c853,0x17fa5cc81859,0x17fa8249185d,0x17fa9449985f,0x17faa049e861,0x17faadca6865,0x17fa6fcac867,0x17fa73cad867,0x17fa824b4869,0x17fa91cbd86b,0x17fa984c086b,0x17faa04c586d,0x17faadccf871,0x17fa944e4879,0x17faadd2c88d,6288108,5728342,5728372,5728392,5728402,5728404,0x17fe55c53845,0x17fe61456847,0x17fe7445f849,0x17fe7bc62849,0x17fe82c6684b,0x17fe8ac6984b,0x17fe9246e84d,0x17fe94c6f84d,0x17fea0c7484f,0x17fe64483859,0x17fe68c85859,0x17fe82c9185d,0x17fe9249885f,0x17fe94c9985f,0x17fea0c9e861,0x17fea0cc586d,0x17fe94ce4879,0x17fe99d04881,5919656,0x2d2c83897,0x2d2c8d899,0x2d2c9289b,0x2d2cae8a9,0x2ea4b50aa,0x2ea4bd0ac,0x2d2cdb8bd,0x2ea4e30be,0x2ea5000cc,5923754,6292206,5732528,5732560,0x2d349989d,0x2eacb60aa,0x2d34e48bf,0x180257c80897,0x18025f482897,0x180262483897,0x18026e48b899,0x18027248c899,0x18027548d899,0x180280c9189b,0x180283c9289b,0x18029049889d,0x1802724ad8a9,0x180280cda8bd,0x1802904e38bf,5927852,6296304,5736626,5736658,5736672,5736686,0x2d3c85897,0x2d3c8f899,0x2d3c9489b,0x2eb49a09c,0x2d3c9e89f,0x2eb4b00a8,0x2d3cb08a9,0x2eb4b70aa,0x2d3cb78ab,0x2eb4bf0ac,0x2d3cc58af,0x2eb4c90b0,0x2eb4dd0bc,0x2d3cdd8bd,0x2eb4e50be,0x2eb4eb0c0,0x2d3ceb8c1,0x2eb4f00c2,0x2eb5020cc,0x2d3d088cf,0x2eb50d0d0,0x2eb5210dc,0x2eb5260de,0x180658480897,0x180662c83897,0x18066ec8b899,0x180675c8d899,0x18068449289b,0x180675cae8a9,0x1806844b58ab,0x180690cbd8ad,5931950,6300402,5740784,0x2d449b89d,0x2d44a68a3,0x2ebcb80aa,0x2ebcc00ac,0x2ebcc60ae,0x2d44c68af,0x2ebcca0b0,0x2d44cf8b3,0x2ebcde0bc,0x2d44de8bd,0x2ebce60be,0x2d44e68bf,0x2d44ec8c1]
def lit19 : Array Nat := #[0x2d44f58c5,0x2ebd030cc,0x2ebd0e0d0,0x2ebd220dc,0x2d453f8e9,0x180a6f48b899,0x180a84cb58ab,5936048,6304500,5744822,5744854,5744868,5744882,0x2ec49609a,0x2ec49c09c,0x2d4c9c89d,0x2d4ca089f,0x2ec4a40a0,0x2d4ca78a3,0x2d4ca98a5,0x2ec4b90aa,0x2ec4c10ac,0x2d4cc18ad,0x2ec4c70ae,0x2ec4cb0b0,0x2d4cd08b3,0x2d4cd28b5,0x2ec4df0bc,0x2d4cdf8bd,0x2ec4e70be,0x2d4ce78bf,0x2ec4ed0c0,0x2d4ced8c1,0x2ec4f20c2,0x2ec4f60c4,0x2d4cf68c5,0x2d4cf98c7,0x2ec5040cc,0x2d4d048cd,0x2d4d0a8cf,0x2ec50f0d0,0x2ec5140d2,0x2d4d178d5,0x2ec5230dc,0x2ec5280de,0x2ec5400e8,0x2d4d408e9,0x2d4d448eb,0x2d4d5b8f9,0x180e59480897,0x180e5cc81897,0x180e60c82897,0x180e63c83897,0x180e68485897,0x180e69486897,0x180e6fc8b899,0x180e73c8c899,0x180e76c8d899,0x180e7b48f899,0x180e7cc90899,0x180e8249189b,0x180e8a49489b,0x180e8bc9589b,0x180e91c9889d,0x180e9449989d,0x180e9849b89d,0x180ea049e89f,0x180ea249f89f,0x180eadca68a3,0x180e73cad8a9,0x180e76cae8a9,0x180e7b4b08a9,0x180e7ccb18a9,0x180e824b48ab,0x180e854b58ab,0x180e8a4b78ab,0x180e8bcb88ab,0x180e91cbd8ad,0x180e944be8ad,0x180e984c08ad,0x180e9dcc48af,0x180ea04c58af,0x180ea24c68af,0x180eadccf8b3,0x180e824da8bd,0x180e8bcde8bd,0x180e91ce38bf,0x180e944e48bf,0x180e984e68bf,0x180ea04eb8c1,0x180ea24ec8c1,0x180eadcf58c5,0x180e985038cd,0x180ea05088cf,0x180ea25098cf,0x180eadd138d3,0x180eadd2c8e1,0x180eadd3f8e9,0x180eadd4d8ef,5940146,6308598,5748920,5748952,5748980,5748986,0x2d54a189f,0x2ecca50a0,0x2d54a88a3,0x2d54aa8a5,0x2eccab0a6,0x2d54b38a9,0x2d54ba8ab,0x2eccc20ac,0x2d54c28ad,0x2eccc80ae,0x2d54c88af,0x2ecccc0b0,0x2d54d18b3,0x2eccd30b4,0x2eccd40b6,0x2ecce00bc,0x2d54e08bd,0x2ecce80be,0x2d54e88bf,0x2d54ee8c1,0x2eccf30c2,0x2eccf70c4,0x2d54f78c5]
def lit20 : Array Nat := #[0x2d54fa8c7,0x2eccfc0c8,0x2ecd050cc,0x2d55058cd,0x2ecd100d0,0x2ecd150d2,0x2d55158d3,0x2ecd180d4,0x2d55188d5,0x2ecd1a0d6,0x2ecd240dc,0x2ecd290de,0x2ecd2e0e0,0x2ecd310e2,0x2ecd330e4,0x2ecd410e8,0x2d55418e9,0x2d55458eb,0x2ecd520f0,0x2ecd550f2,0x2ecd5c0f8,0x18125d481897,0x181261482897,0x181264483897,0x181268c85897,0x181269c86897,0x18126a487897,0x18127048b899,0x181282c9189b,0x181285c9289b,0x18128ac9489b,0x18129249889d,0x1812a0c9e89f,0x1812a2c9f89f,0x1812ae4a68a3,0x1812744ad8a9,0x18127d4b18a9,0x18127e4b28a9,0x181285cb58ab,0x18128acb78ab,0x18128d4b98ab,0x1812924bd8ad,0x181294cbe8ad,0x181298cc08ad,0x181299cc18ad,0x1812a0cc58af,0x1812a2cc68af,0x1812a44c78af,0x1812afcd08b3,0x181294ce48bf,0x181299ce78bf,0x1812a0ceb8c1,0x181299d048cd,0x1812a0d088cf,0x1812a2d098cf,0x1812a45238dd,0x1812ae52c8e1,6312696,5753018,5753050,5753078,5753084,5753086,0x18167ecb28a9,0x18167fcb38a9,0x18168dcb98ab,0x18168ecba8ab,0x1816994c08ad,0x18169a4c18ad,0x18169b4c28ad,0x1816a5cc88af,0x1816ab4cb8b1,0x1816b04d08b3,0x1816b0cd18b3,0x1816954e48bf,0x18169a4e78bf,0x18169b4e88bf,0x1816b04f68c5,0x18169b5058cd,0x1816ab50f8d1,0x1816aed138d3,0x1816b05148d3,5944244,0x2ed4bd104,0x2d5cdb917,5948342,6316794,5757192,0x2edcb6102,0x2d64e4919,0x2d64ea91b,0x181a80cda917,0x181a904e3919,5952440,6320892,5761332,5761348,0x2d6cb0901,0x2ee4b7102,0x2ee4bf104,0x2d6cc5907,0x2ee4c9108,0x2ee4dd116,0x2d6cdd917,0x2ee4e5118,0x2d6ceb91b,0x2ee502122,0x2d6d08925,0x2ee521130,0x181e844db917,5956538,0x2eecc0104,0x2eecc6106,0x2d74c6907,0x2eecca108,0x2d74de917,0x2d74e6919,0x2d74ec91b,0x2eecf511e,0x2d74f591f,0x2d7509925,0x2eed22130,0x2d753f93d,5960636,6324990,5765390,5765420,5765448]
def lit21 : Array Nat := #[0x2ef4b2100,0x2ef4b9102,0x2ef4c1104,0x2ef4c7106,0x2ef4cb108,0x2ef4d010a,0x2d7cd090b,0x2d7cd290d,0x2ef4df116,0x2d7cdf917,0x2ef4e7118,0x2d7ce7919,0x2ef4ed11a,0x2d7ced91b,0x2ef4f211c,0x2ef4f611e,0x2d7cf691f,0x2d7cf9921,0x2ef504122,0x2d7d04923,0x2ef50a124,0x2d7d0a925,0x2ef50f126,0x2ef514128,0x2d7d14929,0x2d7d1792b,0x2ef523130,0x2d7d23931,0x2ef528132,0x2d7d2d935,0x2ef54013c,0x2d7d4093d,0x2d7d4493f,0x2d7d5b94d,0x1822a24c6907,0x1822824da917,0x1822854db917,0x18228a4dd917,0x18228bcde917,0x1822944e4919,0x1822984e6919,0x1822a04eb91b,0x1822a24ec91b,0x1822a8cf191d,0x1822adcf591f,0x182298503923,0x1822a0508925,0x1822a2509925,0x1822add13929,0x1822a2522931,0x1822add2c935,0x1822add3f93d,0x1822add4d945,5964734,6329088,5769488,5769546,0x2efcb3100,0x2efcba102,0x2efcc2104,0x2efcc8106,0x2efccc108,0x2efcd110a,0x2efcd310c,0x2d84d390d,0x2efcd410e,0x2d84e0917,0x2efce8118,0x2d84e8919,0x2d84ee91b,0x2efcf311c,0x2efcf711e,0x2d84f791f,0x2d84fa921,0x2efd05122,0x2d8505923,0x2d850b925,0x2efd10126,0x2efd15128,0x2d8515929,0x2efd1812a,0x2d851892b,0x2efd1a12c,0x2d851a92d,0x2efd24130,0x2efd29132,0x2d852e935,0x2efd31136,0x2efd33138,0x2efd4113c,0x2d854193d,0x2d854593f,0x2d8548941,0x2efd5c14c,0x2d855c94d,0x2efd5f14e,0x1826a0cc5907,0x182685cdb917,0x18268acdd917,0x18268d4df917,0x182694ce4919,0x182699ce7919,0x1826a0ceb91b,0x1826a44ed91b,0x182698d03923,0x182699d04923,0x1826a0d08925,0x1826ae513929,0x1826a4523931,0x1826ae52c935,0x1826b254493f,6333186,5773586,0x182a954e4919,0x182a9a4e7919,0x182a9b4e8919,0x182a9a504923,0x182a9b505923,0x182aa4d23931,0x182ab5555949,6337284,5777684,0x182e95ce4919,0x182eb5d55949,0x182eb6556949,0x182eb6d5894b,0x182eb6d6a957,5968832]
def lit22 : Array Nat := #[6341382,5781856,5781886,5781906,0x2d8cdd959,0x2d8ceb95d,0x2f0502168,0x2f050d16c,0x2f052117a,0x1832844db959,0x1832934e495b,5972930,6345480,5785968,5786004,0x2d94de959,0x2d94ec95d,0x2d94f5961,0x2f0d0e16c,0x2f0d2217a,0x2d952c97f,0x2f0d3f18a,0x2d953f98b,0x183684cdb959,0x183693ce495b,5977028,6349578,5790052,5790066,5790082,5790102,5790116,0x2d9cdf959,0x2f14e715a,0x2d9ce795b,0x2d9ced95d,0x2f14f215e,0x2d9cf6961,0x2d9cf9963,0x2f1504168,0x2f150f16c,0x2f152317a,0x2f152817c,0x2f154018a,0x2d9d4098b,0x2d9d4498d,0x2d9d5b99f,0x183a824da959,0x183a854db959,0x183a87cdc959,0x183a8a4dd959,0x183a8bcde959,0x183a91ce395b,0x183a944e495b,0x183a984e695b,0x183aa04eb95d,0x183aa24ec95d,0x183aadcf5961,0x183a98503969,0x183aa050896b,0x183aa250996b,0x183aadd1396f,0x183aa052197b,0x183aa252297b,0x183aadd2c97f,0x183aa7539989,0x183aadd3f98b,0x183aadd4d993,5981126,6353676,5794164,5794180,5794200,5794216,0x2da4e0959,0x2da4ee95d,0x2f1cf315e,0x2da4f7961,0x2da4fa963,0x2f1cfc164,0x2f1d05168,0x2da50b96b,0x2f1d1016c,0x2da51596f,0x2f1d18170,0x2da518971,0x2f1d1a172,0x2da51a973,0x2f1d2417a,0x2f1d2917c,0x2f1d2e17e,0x2da52e97f,0x2f1d31180,0x2da531981,0x2f1d33182,0x2da533983,0x2f1d4118a,0x2da54198b,0x2da54598d,0x2f1d4818e,0x2da54898f,0x2f1d52194,0x2f1d55196,0x2f1d5c19e,0x2da55c99f,0x2f1d5f1a0,0x183e82cda959,0x183e85cdb959,0x183e8acdd959,0x183e8c4de959,0x183e8d4df959,0x183e924e395b,0x183e94ce495b,0x183e98ce695b,0x183e99ce795b,0x183ea0ceb95d,0x183ea44ed95d,0x183eae4f5961,0x183eafcf6961,0x183e94d01969,0x183e98d03969,0x183e99d04969,0x183ea0d0896b,0x183ea2d0996b,0x183ea450a96b,0x183ea950e96d,0x183eae51396f,0x183eafd1496f]
def lit23 : Array Nat := #[0x183ea0d2197b,0x183ea2d2297b,0x183ea452397b,0x183eae52c97f,0x183eae53f98b,0x183eafd4098b,0x183eae54d993,0x183eb255b99f,5985224,6357774,5798262,5798298,5798314,5798318,0x2dace1959,0x2dacef95d,0x2dacfb963,0x2dad1696f,0x2dad19971,0x2dad1b973,0x2dad1d975,0x2dad2597b,0x2dad2f97f,0x2f2532180,0x2f2534182,0x2f2536184,0x2dad4698d,0x2f254b190,0x2f2553194,0x2f255d19e,0x2f25601a0,0x2f25611a2,0x2dad619a3,0x2f256a1a8,0x1842834da959,0x18428dcdf959,0x18428ece0959,0x1842954e495b,0x1842994e695b,0x18429a4e795b,0x18429b4e895b,0x1842a4ced95d,0x1842ab4f295f,0x1842aecf5961,0x1842b04f6961,0x184299503969,0x18429a504969,0x18429b505969,0x1842a150896b,0x1842a9d0e96d,0x1842ab50f96d,0x1842ac51096d,0x1842aed1396f,0x1842b051496f,0x1842b0d1596f,0x1842b551a973,0x1842a4d2397b,0x1842a5d2497b,0x1842aed2c97f,0x1842b0d2e97f,0x1842b3d31981,0x1842b5533983,0x1842b3d4598d,0x1842b554898f,0x1842aed4d993,0x1842b0d4f993,0x1842b3d52995,0x1842b5555997,0x1842b555f9a1,5989322,6361872,5802360,5802396,5802412,5802416,5802418,0x2db557997,0x2f2d6d1ae,0x184695ce495b,0x1846af4f5961,0x18469c506969,0x1846aa50e96d,0x1846abd0f96d,0x1846acd1096d,0x1846ad51196d,0x1846b5d1a973,0x1846b651b973,0x1846a552397b,0x1846b4d32981,0x1846b5d33983,0x1846b6534983,0x1846b6d36985,0x1846b5d4898f,0x1846b6d4b991,0x1846b4552995,0x1846b4d53995,0x1846b5d55997,0x1846b6556997,0x1846b6d58999,0x1846b6d679a7,0x1846b6d6a9a9,5993420,0x2f35031b4,0x2f350e1b8,0x2dbd3f9d7,5997518,6365970,5806526,5806542,5806564,0x2f3d041b4,0x2f3d0f1b8,0x2f3d141ba,0x2dc5179bd,0x2f3d231c6,0x2dc5409d7,0x2dc5449d9,0x2dc55b9eb,0x184aa8d279c9,0x184aadd2c9cb,0x184aa8d3a9d5,0x184aadd3f9d7,0x184aadd4d9e1,6001616,6370068,5810624,5810662,0x2f45051b4]
def lit24 : Array Nat := #[0x2dcd0b9b7,0x2f45101b8,0x2dcd159bb,0x2dcd189bd,0x2f451a1be,0x2dcd299c9,0x2dcd319cd,0x2f45331ce,0x2dcd419d7,0x2f45451d8,0x2dcd459d9,0x2f45481da,0x2dcd489db,0x2f45521e2,0x2dcd5c9eb,0x2f455f1ec,0x2dcd5f9ed,0x184ea0d089b7,0x184eaad289c9,0x184eafd409d7,0x184eb25449d9,0x184eb255b9eb,6005714,6374166,5814722,0x2f4d061b4,0x2f4d111b8,0x2f4d1b1be,0x2f4d1d1c0,0x2dd5329cd,0x2f4d341ce,0x2dd5349cf,0x2f4d361d0,0x2dd5369d1,0x2dd5429d7,0x2dd5469d9,0x2f4d491da,0x2dd5499db,0x2dd54b9dd,0x2dd5539e3,0x2dd5569e5,0x2dd55d9eb,0x2f4d601ec,0x2dd5609ed,0x2dd5619ef,0x2dd5679f5,0x2dd56a9f9,0x1852ab5289c9,0x1852ac5299c9,0x1852b3d319cd,0x1852b55339cf,0x1852b3d459d9,0x1852b55489db,0x1852b55559e5,0x1852b3d5c9eb,0x1852b555f9ed,6009812,6378264,5818820,5818876,0x2f551c1be,0x2f551e1c0,0x2f551f1c2,0x2ddd549e3,0x2ddd579e5,0x2ddd689f5,0x2ddd699f7,0x2f556b1f8,0x2f556c1fa,0x1856abd289c9,0x1856acd299c9,0x1856ad52a9c9,0x1856b5d339cf,0x1856b65349cf,0x1856b6d369d1,0x1856b5d559e5,0x1856b65569e5,0x1856b6d589e7,0x1856b6d679f5,0x1856b6d6a9f9,6013910,6382362,5823006,0x2f5d23200,0x2de55ba27,0x185aadd2ca05,6018008,6386460,5827104,5827124,0x2f6524200,0x2ded2ea05,0x2f6533208,0x2ded41a11,0x2ded45a13,0x2f6548214,0x2f655221c,0x2ded5ca27,0x2f655f228,0x185eae52ca05,0x185eae54da1b,6022106,6390558,5831202,5831222,5831226,0x2f6d32206,0x2f6d34208,0x2f6d3620a,0x2df546a13,0x2f6d49214,0x2f6d4b216,0x2df54ba17,0x2f6d5621e,0x2f6d58220,0x2f6d5d226,0x2df55da27,0x2f6d60228,0x2f6d6122a,0x2df561a2b,0x2f6d6522e,0x2df567a31,0x2f6d6a234,0x1862aed2ca05,0x1862b0d2ea05,0x1862b3d31a07,0x1862b5533a09,0x1862b0d41a11]
def lit25 : Array Nat := #[0x1862aed4da1b,0x1862b3d52a1d,6026204,6394656,5835300,5835320,5835324,5835326,0x2f754a214,0x2dfd4ca19,0x2f755721e,0x2f755a222,0x2dfd5ea27,0x2f756622e,0x2dfd68a31,0x2dfd69a33,0x2f756b234,0x2f756c236,0x2f756d23a,0x2dfd6da3b,0x1866b4d32a07,0x1866b5d33a09,0x1866b6534a09,0x1866b6d36a0b,0x1866b4552a1d,0x1866b4d53a1d,0x1866b5d55a1f,0x1866b6556a1f,0x1866b6d58a21,0x1866b6d67a31,0x1866b6d6aa35,6398754,5839440,0x186aadd3fa43,6030302,6402852,5843538,5843558,0x2e0541a43,0x2e0545a45,0x2f7d5224e,0x2f7d55250,0x2e055ca59,0x186eae53fa43,0x186eafd40a43,0x186eb255ba59,6034400,6406950,5847636,5847656,5847660,0x2e0d3da41,0x2e0d42a43,0x2e0d46a45,0x2e0d4ba49,0x2f855324e,0x2f8556250,0x2f8558252,0x2e0d5da59,0x2e0d61a5d,0x2e0d65a61,0x2f8567262,0x2e0d67a63,0x2f856a266,0x2e0d6aa67,0x1872aed3fa43,0x1872b0540a43,0x1872b0d41a43,0x1872b3d45a45,0x1872b5548a47,0x1872b2d5ba59,0x1872b3d5ca59,0x1872b555fa5b,6038498,6411048,5851734,5851754,5851758,0x2e1543a43,0x2e1547a45,0x2f8d5424e,0x2f8d57250,0x2f8d59252,0x2f8d5a254,0x2e155ea59,0x2e1562a5d,0x2e1563a5f,0x2f8d68262,0x2e1568a63,0x2f8d69264,0x2e1569a65,0x2f8d6b266,0x2e156ba67,0x2f8d6c268,0x2f8d6d26c,0x2e156da6d,0x1876b5d48a47,0x1876b6549a47,0x1876b6d4ba49,0x1876b355ba59,0x1876b4d5da59,0x1876b6560a5b,0x1876b6d61a5d,0x1876b6d67a63,0x1876b6d6aa67,6042596,6415146,5855866,0x2f9556276,0x2e1d5da7f,0x2e1d61a83,0x2e1d67a8b,0x2f956a290,0x187ab555fa81,6046694,6419244,5859964,0x2f9d57276,0x2f9d59278,0x2f9d5a27a,0x2e255ea7f,0x2e2563a85,0x2f9d66288,0x2e2568a8b,0x2e2569a8d,0x2f9d6b290,0x2f9d6c292,0x2f9d6d296]
def lit26 : Array Nat := #[0x2e256da97,0x187eb6d61a83,0x187eb6d67a8b,0x187eb6d6aa91,6050792,6423342,5864108,5864112,0x2e2d5da9b,0x2fa56a2aa,0x1882b2d5ba9b,0x1882b3d5ca9b,6054890,6427440,5868206,5868210,5868212,0x2e355ea9b,0x2e3562a9f,0x2e3563aa1,0x2e3568aa5,0x2e3569aa7,0x2fad6b2aa,0x2fad6c2ac,0x2fad6d2b0,0x1886b455ca9b,0x1886b4d5da9b,0x1886b5d5fa9d,0x1886b6560a9d,0x1886b6d61a9f,0x1886b6d67aa5,6058988,0x2e3d68ab9,0x2e3d69abb,0x2fb56b2be,0x2fb56d2c2,2561,2624,2562,2392,2648,2504,2198,2742,2574,2516,2650,2656,0x26a21cbfd876124b037514a975672c3,0x1862881fe8675aaa2d449d9,0x25813f1d6,0x122e824833f520216c400cd,0x61dc2b5b6588e62cf,0x2869562c3574574da250,0x601a1a1a2ab221ac35746d0bf250,0x1584b4d3f2da,0x124eab0b4045,0x621ac25a6a955c27e,9468635653,0x50e4432c2b6d5c16c,0x4849b5464468601bc,0x22c4bea4508ea2521001,0x5021003aefe4b6968,0x97e3ae47c220ac,0x187f01e0ea425b62b55f1bb,4255761,4321339,4337733,4374597,4374599,4460673,4540568,4720792,4720808,4544666,4724906,4548764,4728988,4729004,4552862,4556960,4737184,4737200,4741282,4745396,4749494,4542633,4579497,4649151,4649155,4591809,4665537,4665539,4618444,4647116,4647118,4620493,4649165,4665551,4722945,4763907,4776217,4821273,4821277,4776219,4837659,4837661,4819234,4819236,4796707,4821283,4837669,4837671,4829493,4933978,5089626,5089640,4938076,5093724,4942174,5097822,5097836,4946272,5101920,5101934,5110130,4911451,4972891]
def lit27 : Array Nat := #[4972895,4911453,4997469,4997471,4938088,4970856,4970858,4940137,4972905,4972909,4940139,4997485,4997501,4981119,5046659,5054849,5054851,5054881,5093812,5126580,5126582,5095861,5179850,5401034,5401056,5409230,5409252,5413328,5413350,5417448,5136843,5198283,5202383,5214671,5179862,5478870,5478880,5214699,5378565,5378577,5390871,5394969,5298692,5401092,5302790,5306888,5409288,5409310,5413386,5413408,5417506,5421604,5255685,5321221,5259781,5325321,5337609,5478938,5337639,5337641,5478988,5487184,5491282,5495380,5499478,5382723,5501506,5501508,5386819,5558860,5558862,5407309,5562956,5562960,5407311,5575246,5575248,5446236,5622364,5622370,5626462,5634652,5634662,5638760,5454434,5522047,5522049,5575323,5575325,5634744,5655224,5659322,4456456,4612118,4931624,5087280,5378106,4612170,4788316,4931688,5087350,5378176,4788378,4931754,5087420,5378252,5390540,4931842,5087510,5378338,5378408,5382504,5378484,5382580,5390772,5501506,5509698,5513794,5526084,5530180,5538374,5542470,5550664,9676261445,9701427269,9726593093,8594688069,8594692165]
def lit28 : Array Nat := #[8594696261,8594475079,8594520137,8594524233,9449769035,8594286813,8594286819,9668052995,9768720387,8972195843,9810667523,8602712369,8602712375,8611645545,8611682411,0x26d403877,4483083,0x2a6c0688f,0x25f482811,9701460375,0x26940890d,8662108431,8662112527,9726626221,8662120721,0x26c408911,8662128915,0x25a4098ab,8670402733,8669981057,8678406741,0x294466817,9449814611,8687626445,0x295c66817,9450829847,4655129,0x2a6c0d8ef,0x26d410917,8729569561,5089319,0x294414969,8762640979,8762640981,0x295cb4829,0x281c14969,4978731,0x2a6cc982d,0x2a6c1fa1b,4720709,0x25b481845,9677019205,9677023301,9677027397,9677031493,0x25f482845,0x262483845,9702258757,9702262853,0x266c84845,9702271045,0x268485845,0x269486845,0x26a487845,8880216335,9726732717,8880228625,0x26cc89845,9768675481,9777236037,9810618523,9249065029,0x26e454847,9298917823,9298917825,0x270c54847,0x271454847,0x256c54847,0x257454847,0x25a4238ab,0x25ac238ab,8888506541,8888084865,0x26d4248bd,8896510407,0x2944248bf,9391196755,9392269385,0x295c5f849,9391196621,0x27ac248c5,0x2944258cd,9449921107,8905730253,0x295c258cd,9450829899,0x289c258d3,4655181,0x2a6c77851,0x26d42d917,0x26dc8b85b,0x29442d919,8972839193,0x281c2e923,5089383,9022863925,9022659155,0x256d2a867,0x294434969,9031076435,0x25a52a869,0x295c34969,0x281c34969,4978795,0x2a6c37993,5253249,0x2a6d0d883,0x29fd2188b,0x2b656088d,5097729,5101825,5110017,5114113,5118209,5122305,4905217,4909313,0x257c809e5]
def lit29 : Array Nat := #[0x257c809e7,0x257cf4901,0x2594809f9,4933891,0x287c8196d,0x25b481a21,0x25b481a23,0x2894b6903,0x28bc81971,9677416819,9677019703,0x28e481973,9677433205,0x28fc81977,4970757,0x25f528905,0x25f482a53,0x25f52a905,0x25f52b905,4983045,9685907843,0x260d34905,9685920133,0x2a048398b,0x2a6cc9909,0x2a8cca909,9702824343,9702828439,9702832535,9702836633,9702840729,0x2ad48499b,5044491,0x26a56a90f,0x2b5cd490f,0x2b64d590f,0x2b6cd7911,0x26d48b899,0x29444c919,9232881945,9232886041,0x295c4c919,9768847821,0x27ac4c91f,0x29444d923,9240648275,9241274659,0x295c4d923,9241114915,0x289c4d929,4827293,0x29fc4f93d,0x2a6c50945,5089449,9299675681,0x2894549b9,0x256d288a9,9299483219,9299483221,0x295cad8a9,0x256c549cd,0x294455969,9307900499,9307900501,0x295c55969,0x281c55969,0x289c5596f,4978861,0x29fc5798b,0x2a6c58993,9392261803,9392450129,9392458323,9392462419,0x29fceb8c1,9450982059,9451178579,5253325,0x289c69ac9,0x29fd218dd,5654753,9535126201,9535138495,5089537,4978949,0x2a8d27919,9769749163,9769937489,9769941585,0x2acd29919,0x2ad52a919,5134617,0x29fceb91b,0x2a6cf091d,5253411,0x29fd21931,0x2b3d5c935,5401013,5405109,5409205,5413301,5417397,5421493,5253557,5257653,0x26d533a09,0x26d534a09,0x29b4daa0b,0x2a04dba11,0x2a0d089b7,0x2a24dba13,0x2a2cdba13,0x26e555a1f,0x26e556a1f,0x2ac4dca21,5323195,0x2b64dfa37,0x2a8d2795b,0x256d55a51,0x256d56a51,0x256d57a51,0x256d58a53,0x256d59a53,0x256d5aa55,5134683,0x29fcae9d7,0x2a6cf095f,0x2a8d27969]
def lit30 : Array Nat := #[0x2a9527969,0x2aad28969,0x2abcb4a51,0x25a558a53,0x25a559a53,5253481,0x29fd0896b,0x2a6d0d96d,0x289d6496f,0x29fd2197b,5654911,0x25fd67ab9,0x2b555f97f,0x2b6d58a53,5654987,5659083,0x272d67ab9,0x29fd649d7,5560909,5655045,5659141,0x281567ab9,0x28156aabf,0x2b6502ac1,5560947,0x290d64a7f,0x290d65a7f,5679817,0x2b6d5cacf,0x2b6d6aabf,5875751,8612972647,9676295153,9300838419,9667935217,6076474,5888051,5888053,5888059,5888061,9097460723,9701460979,8678407155,9449815027,9768602611,9776991219,9810549747,0x256c13bf3,0x25a414bf3,0x26d418bf3,9668054007,6097024,5908601,5908603,5908609,9703508037,8896510969,9449921529,8904932345,8913349625,9768721401,8972196857,9812559965,9820948573,9022659577,0x2fe434969,0x26d43bbf9,0x2fec85845,0x2ff487845,9636407379,9988728933,0x2ff4c086b,0x2ff4cf871,0x2945fe879,6285453,0x2ffc3ca53,5921031,6113484,5925055,0x257c80c01,0x25f482c01,0x262483c01,9232239617,9232243713,9810795521,9240652801,9250539825,0x256c54c01,0x26d45ec01,9391979521,5929227,0x300cb0901,0x300cc5907,5937401,0x259480c07,0x301c81973,0x260e03905,0x263e03907,0x301cd090b,0x26960390d,9250552119,9988749475,0x301c56981,0x267e038b3,0x29445fc07,9393158605,0x27ae038c5,9451878919,0x289e038d3,6306017,0x29fe038e9,0x2a6e038ef,9678375285,0x302482985,0x302483991,0x3024d190b,0x3024d390d,0x3024d490f,9393162835,0x2ae6048e1,0x302c5fa55,5949721,5949723,0x26d606917,0x271e06919,5962037,5962061,0x29448cc11]
def lit31 : Array Nat := #[9770666445,0x27ae0891f,9812609543,0x289e08929,6326581,0x29fe0893d,0x2a6e08945,0x304d29919,0x2ae609935,0x30552a919,0x295e0b919,5970363,0x3064dba11,0x30652695b,5974461,5974399,0x306cdba13,0x306d2795b,5978559,5978527,0x26d60ea09,0x26de0ea15,0x26e60ea1f,0x3074dda29,0x28be0e9bd,0x256e0ea51,0x256e0e9cd,0x27ae0e961,0x307503969,0x289e0e96f,6351231,0x29fe0e98b,0x2a6e0e993,5982657,0x307cdaa0b,0x307cdba17,0x307cdda2b,0x307d189bd,0x307d1a9bf,0x307d2995b,0x307d29969,0x307d5c97f,0x307d6499f,5986755,0x3084daa0d,0x3084dfa37,0x30851d9c1,0x256e10a55,0x30855d97f,0x295cadc23,5999083,0x2a8e12a4f,6367691,0x2a8e12a75,0x29fe129d7,0x2a6cf0c25,6003283,0x309d28aab,0x309cf5ac9,0x30a556a51,0x30a558a53,0x30ad57a51,0x30ad59a53,0x30ad5aa55,6208070,6015527,6384133,6212168,0x30bd5ca05,0x30c502abb,0x29fd21c35,6032057,6404809,6036091,6036155,6036171,6408907,0x30e567ab9,0x30e56aabf,6040253,6413005,0x30ed69abb,0x30ed6cac1,0x2a6e20acb,0x13504261097d29a89cada420002f211c1d,0x26a1f097d0022a0fbad4,0x60cb5b6664582e211,0x4d42c22fc5f40084418a7d5fa847,0x307e1cac25770ee1f95b08840a0ea081782f86034f6b6b555f2db,0x60f805584ae4bf0000922f1558aa410b553f266,0xc210002f13f2da2aa89da7844,0x4d442100ab095dc3f2b6000248bc20501e0ebfd5aaaf921226,9466546693,0x136cdf4ee116,0x55c2d501a3c829bb3,0x20041341d4fc75da9a81,0x30861cabb0021101341d4fc75d6d11e69ed855f353,0x15870ed692db,0x97e08e2f1213ad,0x4d442158708c5e1028228208235b570b44db098,0xc1f8725f96d0bc08a410eb27e,0x18430c5368495aa6d145a89766ff4ae066,0x10026d48b0482322b0cb9b6,0x55d0a883a16c59046,0x2004af84955a65d552d9,0x12fc5b8ebbfd0885f423098,0x8013685f4bf25c,0x4eba51150811ce846,0x10025cc56168,0x1546b0d678000922f48bad327ab64b99975582f8f595b,0x8483707b46821e,0x14fc2f8ada504c6b6210aaa,0x122c7913f045832fe4512b8,0x1586aed6dc3b,0x2b0c801ed55a6e0b6222,0x26d55d2db17c7ad5c41d,0x8f0584aea0cab809110ce0a7e,0x4daaba5b70755c0be,0x136aae8222db570d6e00a7e,0x4d42c236a0055dadb088264b0849,0x916876ae96d8455707320ca7e,0x136a45824aba5b61155c41d,0x13510ec552bb5728216da27,0x2780008442fc75c91098,0x281c8191a2323442c850,0x4782c25b6ae13f2d317e940ad2ae,0x48ba5120216c850cd,0x2780008443ae81c4c17e]
def lit32 : Array Nat := #[0x4da0016169884cc07,0xadb002c2d67a501322dc5f847,0x2780008442e675c91098,0x4da2db002ae0cba7f13b10cb0aa5846f8e19a62,0xc1f38c004b9a7f4a26e1529d7,0x2b6c0099716eac5d9847,0x9e083e6d15d00157275c22098,0x60f9b400298d69a512d48845b969,0x8014a25805595b,0x4d42db59e114863bf,0x15b6940229194c4740cb8be,0x1546b6c25a5117d10d5c0a37beb4df0901,0xa510022f8b415b,0x245c8085b20c825fa84a,0x4da2bb5b6004242714a213158a043ae7bdce95b,0x521c2b576ae56da7f,0x2b6d6641d36c84db496b,0xaba002b09310bd22c6f42ec07,0x22fd5d001584988de91617a16c92407,0x11e01216da50414ae96127e5701da0caae,0x26a0542ba0022f55f41d80efd42d9c1,0xc1f5b656d2107642447c84994554b55c0a96,0x183eb6cdaaba5849083b21223e424ca2aa,0x2a8cd42db36aae9610444841d909098,0x54e8485b66d55d242132aae0e8bc,0x60f97d2045f82d11b0ec9f9459b6,0x56dc3b556415e3ad5,0x4d40a82fab21693e183a0043b2d4,0x2120330a85905fa0d9160ecaf9fa9bb25260dada88,0x21205417d2fd07400916376df5449b6,0x97d2fc0044c91680efd4c19065027589e27e,0x1368004bea5c,0x5272db856aa967bdf,0x521ace506418c0b69,0x136872800a5c,0x1350b6c00a2b1305f42217e876aadfe9d7,0xadb36a6a400ac3,0x2b6cda9a9584264222aa,0x9b5002908db9eb48e2c56a41d,0x11500055592325016c58997,0x15b66d4d4801132ae1212ce,0x2b6cda9a90022655c242,0x56d9b53520044cab8,0x136a0048b2425a907458aba,0x24592117e52307c5e8ac,0x56dc3b572aed0b227,0x56d9b5002b088b0445729096a41d,0xadb36a264222b9484b50ccabb,0x11500048b2ab24665c589ba,0x54497b5acb4d238ad,0x544ad613ab4d23931,0x136a0044caab48465d5d0b1,0x2b6cda9a9002265212d4,0x56d9b53520044ca42,0x15b65a400ac24fc5f85896a4da27c250ac,0x15b66d400ac24fc5f82dabb1626e91396a3ae4f84f84a,0x15b66d400ac222c1113f2d483aaec589ba,0x2b6cda801584458222435a86595d8b1,0xadb36a0053f1223ae2f941c1f,0xadb36a00561099486b50cb2bb,0x15b66d400ac213290d6a196,0xadb36a0048b2ab4fc65ccc8b1,0xadb3940044c8444fc8bc5826735e791f989a,0x29c8d48015842c05e3f30ba8449f0bf,0x2b6cda9a90022656a3e1,0x56d9b53520044cad4,0xadb36a6a400899,0xadb312005213bd1625f948c1f0beecdff8ac,0x2b6cda8012469088bbbd2fc99d5cabb466a46099ba456d3c941b7,0x2b6cda8012469096a11777aae55dc131366e915b4f,0x2ef5e2a675222b46ec09,0x2b6cda80158448d212d422eef5e2ab957704c4d9ba,0x148445cbf1bb,0x56d989002909de8b12fca460f89d767025ff8ac,0xadb36a00561123484b502211777af155cabb,0x8014842c60ea675a691dd88ac,0x15b66d400ac21309096a044,0x2b6cda801584261212d4,0x80121c67456109,0xadb36a6a400a42,0x2b6cda9a9002111de97e3b05e85e8ac,0x4da8015849f94b3bd3b011919ab156b04e0fc2137468d48a26,0x15b66d400ac24fca596a1170b446dde8465766e8d1a91,0x5612d483a11a0fa110f7024d096b,0x2b6cda8015849f94b2d422e1688dbbd2ea1195d9ba,0x4de04627a041489b75061ecc7c09,0x15b66d5611c64fc45c8dbbd3781195893d316041489b7,0x56d9b558491ce327e5a845c2d11b77a1195893d316040b5a91,0x2b6cda9a9002b50222bb,0x56d9b53520056a044,0x15b694800ac24fc114cca10,0xadb36a6a400ad4,0x400ac24869f94802a36ed3daac1d,0x15b66d4d4801,0x15b66d4002d4484111de8ac,0x15b66d56a24208826513abb,0x2b6cda8005a8908223bd,0xadb36ab5121044132ae515abb,0x2b6cdaad44841104d8990df074a60ac,0x56d9b5000b5121044,0x2b6cda8005a89088babb,0x2b6cda8005a890a08917,0x2908bd81148e0102fa91,0x56d9b5352b5121098,0x2b6cda8005a83344d17b22c264e3c1d,0x56d9b5000b513f8cd38e134ccabb,0x2b291795d1344695d246,0x257d5584513265ddead7,0xadb36a6a56a242,0x2b6cda8005a890c2241d56307d469bb,0xadb36a6a56a0445230755d998,0x15b66d4d4ad4088a460eabb,0x2b6cda9a95a811148c1d,0x4e500019a12508bf9,0x56d9b5352b5022291,0x56d9b5000b512184483a84cebabb,0x15b66d4002d44861110ac1d,0xadb36a0016a3b133212508be1,0xadb36a6a56a044,0x56d9b5000a24822d24146e84d22b42708e03a26,0xadb36a6a56a2bb83aa2d05117,0x136ab0822b5b83e75d46a2a,0x21996104583e75da789f,0x15b66d4d4ad457707548c1f,0x2b6cda9a95a8aee0ea91,0x2b6cda9a95a8aee0e917,0x4da800512b093f0455a499e0e8ed22c264ebc1f,0x56d9b5352b515dc1d]
def lit33 : Array Nat := #[0x26d40028945eb093f1344cf09dfcbf322d04c5f098,0x56127e08afe5b0a10,0x2b0822c270ecd3d0889f,0xadb36a6a56a2bb,0x4da8005a811608a113aeb4d46117,0x4da8005a81155d2d35184f48b41d,0x26d400289422a30249b7,0x54d84527a4ec5809f,0x9b55a6ef56b122,0x15b66d4d4ad4,0xadb36a6a42227f,0xadb36a6a4222c2,0x15b66d4d4844,0x4adac048e1a82290822c90824996,0x15b66d4d4a7f,0x15b66d4d4ab9,0x2b6cda9a9,0x15b66d56a242,0xadb36ab5000abb,0x15b66d56a001,0x2b6cdaad4,0x15b66d5210012fc8adbdab9,0x2b6cda8444fe0048bc1d,0x15b66d42227f22e1195d226,0x56da422d647c233818869b12497545a3c2048ad,0x15b66d53f91723eaa95d076,0x56d9b50889fc00917,0x2b6cda8444840048b2bb,0x2b6cdaa4283a2f6039bb,0xadb36a90800916132aea0eaab,0xadb36a908009164282c555047,0x15b66d53f80122c2655d41d,0x15b66d52119725016c58b41,0x2b6cda801424e04588f378ef0c56851,0xadb36a1112100122c848cb9ba,0xadb36a1113f801,0x15b66d5210470a226c8b2bb,0x9b500028c8b2ba83adedbe9ba,0x4daa665249080009b1464595d41d,0x15b66d42227f,0x2b6cda84400245d5da2b,0x56d9b50880048babb,0x15b66d53f0012126d8b7a27,0xadb36a004ae9d736c84dbe97183a414232ab,0x2b6c00aaa59e144783b3,0x56d9b50880048bc1d,0xadb36a11000917,0x12fa6a022001132b096717e7ea7a862847,0xadb36a11000abb,0x56d9b508800423c1d,0xadb36a11000847,0x15b66d4009165748442341d,0xadb36a9f800916574118dd0ac,0x15b66d53f00122cae8231ba,0x15b66d53f00122cae8230ac,0x15b66d422001,0x15b66d4222bb,0x15b66d4222b9,0x15b6b302391675a988dec1d,0x2b6cda844,0x15b66d48babb,0x15b66d48ba7f,0x2b6cda917,0x2b6cda801,0x15b66d5212b9,0x2b6d51997210b3c37805,0x15b66d53facf,0x2b6cdaa7f,0x55f1164fc62d614197fad8402098,0x2b6cdaab9,5691829,0x15b6ae53fabb,0x13689fd33a355a8ae800c1d,0x2b6c2227f4a699d5d001,0xadb5729fc000a3096f8d53c1d,0x15b61115ca7f,0x2b6c00be108e26c90996352b5104252,0x15b69f800be153611c6e09b2427586f996352b521da08,0x2b6c00be108e484cb2675a8f1d04c1f,0x15b61113f0017c2a6c238dc69e26c909d61be65851a67352b51e3c3b,0x80108e5f4908bf32c4396a329,0x56d844572005f0a9b08e371a789b2422fceb19614699cd4ad4,0x56da7e002a74560dc3ac37d33ad5,0x15b61115c8017c2940238dc69e26c908bf3ac65851a67,0x2b6d2ea7e002f860eaab08e758cb266,0x56d844572005f0c1d4a011c4c196,0x56d80153611c908bf5a860c91208,0x2b6d3f00108e39dd59994ce82541ab1,0x56d80155a11c8c8bf7c665d04a53,0xadb088ae400be183a94023898,0x56d8014a011c8f1965a8120ecb71,0x15b6005558474cef3d588b1,0x2b6c2225d002f855584769e264cb2d47563a5e7a52,0xadb088ae400be14a011da78991806596a0bf,0xadb0889754e90069e75cdc122052ac544a08,0x2b6c222b9002f852804769e75d6a11837048814a52,0xadb088ae400be14a011da789d13275ccb2d4,0x56d8ac5aa7b424267,0xadb088ae40097e08e264cb2d53dafd4241ea,0x56d844572004bf0471326596aa1e3dafd4df0bf,0x56d844572005f097e4a011c4c996,0xadb002ab54d84732eb505fa88,0x2b6c222b9002f852804769e75d6a1b823048910a52,0x56d844572005f0a5008ed3ceb997370460910bf,0x15b61115c8017c307528047,0xc1d08c339448aa,0x56dab177af1484a351565a892208,0x53f04615a99da7bbd4129b146c09,0x56da7e08c2b48026769eac5dea090ba40d4696d,0x15b62b4bea67732ac5dea21,0xadb4fcaee0eaab08c2c48011924258cbead432c759a7a52,0x2b6d3f00157707555aad53611858900232484ad9635a8658eb34f,0x2b6d2ea1108c2b4be9d683eef51a8aa,0xadb4ba844eb2b182707ddebc52128d455a08,0x2b6d5ca117c2aac230ad1624008c9212c65f56a1963ace65d6a52,0x14230754e84624275a21aca51302c940aa,0x2b6c222b9002aee0ea50130b50cb1d6,0x56d8b1268260eb905562760550f5,0x2b6d08c1d08c2c44c2d43ae41558ac2346ef4948aa,0x56d844572005f0c1d4a02616a1d7,0xadb088ae400abb83a9404c2d4,0xadb5ab01c4d923,0x2ae53f00108cfd46e10a4cca0cd1b69,0x56dab94fc004230ad5aa87a03bf53ac2ac8543b,0x29f89817d43ca0455a57,0x56dab94fc0060e8462005f56aabe43d01dfa9d6,0x15b61115c80157707528098,0x5088993d446c2534f]
def lit34 : Array Nat := #[0xadb572845f0aab08c2b458ad43ac4008c97d732949d6921,0x29f88d89f5161294192002484cc5c09,0x15b69f88d89f516ac4cc04a5062ac90169,0x14fc84423267200334251f3512a0cb4409,0x15b6ae53f0017c2aac230ad1622656a1d6,0x13690754d846132b50eb8aa,0x136800456a67156a2460169,0x27193f00108cd3c601d8,0x2b6d5c80157675d5896815258105900,0x2b6d5ca7e002aee0eaab08c99ceb8ab562a24c4b4f,0x2b6c0097e5564d04c9d7562518f997d204400ec121,0x26d0bf29b268264eb97d2047609011b,0x2005558ab5624082522b27a4f82d919,0x1002aac55ab12048ac69851,0x10025f955a9b156ac4be9690948adc9ba5,0x56da5d0025f955a9b15a265339d7156ac4a31f351307cbe969,0x26d000a9b15a2656a2673af07cbebad2d076161100,0x400a9b268264ebac20ce631c991b,0x2b6c00a9b3aeac4e52c22026302d8cd,0x2b6c00abb5362b44cad43aeac60f97d75a5a0ec2c2,0x15b697400abb2f4a6c568995a875d58c1f2faeb4b41d8,0x2b6c00aab4ce75d58bad2d02a5e7900,0x15b6ae53f00157707555a9b53e1184cad43aeac4a31f35126960f97d,0x27193f00108c75cec34f,0x56da7e002a6c9a0993aeac4339016d28d4c63933b0eb46fac2,0x2b6d2ea7e0029302313413299cebab134a19c80b6946a631c99d8,0x2b6d5ca7e002aee0ea5008c2656a252,0x56d801576eb46c84b,0xadb002941569d74a66e08f0c51a217cc53bd,0xadb4fc0055da5008c4c16a1d74a65a0dc05b23c729ad9d8,0x60ead43ae5a0ec95d,0x245c00a530b6404850cd,0xadb002aed4eaad08cb28b01c02bd10c85017096340c68d9,0xadb4fc0055da5008c2b56a2530b6404b034f,0x56dab94fc0055dc1d4a01184cad4,0x15b6ae53f00183a1196aabe43d01dfa9d6,0x91783a1188f0aa,0x15b6ae44cad580e7288f05a,0xadb5ab01c55969,0x56dab9002aee0e846132b5558c0740875c8034f,0x2b6e0e846132b55fa9ca0ba8c48d0aa,0x15b6ae400abb83a1184cad557cac50f4077ea75c54b4f,0xadb5720056aabe80efd48d1032b82a466900,0x2b6c222b9002aee0ea50,0x2b6d5c8014a2118af42b39468c25ab1,0x56dab9002f852890108c16d6a90a,0x56d8445720055dc1d,0x15b69f800a5f7c265c2396955a6653391917e39ceb209,0x56d8444fc0055d98332e11cb4a9f55ab50cc9192422fc739d6,0x15b61113f0015765ccc199708ea7d56ad433304470098,0x15b61115c80157611d2834f,0x2b6c222b9002aec23a50,0x56d8445720055d847,0x15b6005f099708cab4cc87b,0x2b6c222b9002aed28098,0x9b408c264b68b0,0x56dbe108c6644c969,0x56d8445720055da50,0x15b61115cabb2e611928898,0xadb088ae400abb,0x2b6c222b900211d283e1,0x2b6c222b900211d55898,0x100211d558995a8824b4919,0x48b80108eaac4cad44125a5f18b1,0x136800569ad908e941558995a9075e7969,0x26d02200157475c9ead351811d282ab13267d6a41d,0x9b4002ae9698474a0aac4cb0b,0x56d84457200423a50,0xadb088ae400847,0x26d02221308caad4dbb944e6a56a169,0x2110009d708c260f0168,0x56d84457200528098,0x4da0013ae4f569a8c08caad4d8995a85a513c1d,0x44d96902482401a67,0x4da2d31365a4d48125ac16504803,0x4da044002ae8eb93d5a6a30232505562656a169,0x100275d69ad95565a1291cc4087cc54a094ce7388016d,0x100275d69a8c316b65558991365a08c9f35122a504a67,0x275cb420479ef15fca1e,0x9b400275d69a8c316b64232ab132b50b4119,0x9c600275d69ad95565a0f9bcf41299c54a1e,0x56c9184ce2a50f95b,0x122e0055585b20c87c808d1,0x26d0009d75a6a30c5ad908c941558995a85a0f5a67,0x26d0009d708caacb405b79e73dd8a1e,0x15a6aac8c26643f0745495b,0x4da044002ae8eb93d5a6a30c58464a0aac4cad4,0x56daba5aa5f854a67,0x2b6d5c801574b555f4077ea8108d1032b82a5331ce,0xadb088ae400a50,0x4da0445720055d1d75a611928898,0x136800528aab,0x9b4002ae969a5113240c56a67,0xa5115a60d26407,0x13680055d2510b62b56a18353a418c4c1d,0x26d15c80157475cc58464a216d332d4,0x2b6d5caba4a2f456a901,0x15b61115c801,0x2b6d2ea7e00026452a5008ef856a1d6,0xadb4ba0004c89f14aa6c23be15a875cb4919,0x114aa756a15b09273960ad9,0xadb14af856a0c052257458a52,0x2b6c52a9b0927396c253,0x15b626452a507c2b50eb9691804f024a08,0x1000294eb96983a3009e209594d1d4495d,0x2b6c4c8472da665e8ab1,0x15b69f80009913e29528047576b50eb969726b4a0e8ac,0xadb4ba27c528477c2b50eb96923c12c098ad,0x15b6295f0ad409666504252,0x2b6c52a507c2b50eb9690964f0cca08,0xadb4a0ab4eb96d2786e00284d18894cb0bb1,0xadb14a28d282ad5a875cb693c37001426aca18894e2195d,0x15b60004c8a514694155847576b50eb9697264f09f197,0xadb4fc0004c89f14a28d282ab08eaed6a1d72d2e4c5613c,0x56dab94fc0004c89f14a28c9a25008eaed6a169,0x2b6d2e8a57c2b50eb84b4105709e252,0x15b69753f0a54a0f856a1d7096820ae13c,0x15b69753f09f14a94023be15a875cb4208,0x2b6d2e9d72d04f20f95d,0x4da099576ab533a0927cec60f95c79e1256c900,0x136826555abb55a99d0481727cec60f95c79ef1424ad9,0xadb13282c10ab1092f45e98bf,0x15b60004caab08eaed56ad43ae8240b98b2784f810ab180eec613c1f872571e7a81,0x9b400026555847576ab5339d7412330c593e512ec60f95c79eb0474ad9,0x100011cae048,0x2b6c0009955611d5daad5a875d048173164f09f02156301dd8c2783f0e4ae281,0xadb13299d05821562ec60f95c092a4549900,0xadb00026555847576ab5339d7412330c598927c08558a8976307cae2c12803a548bcf]
def lit35 : Array Nat := #[0x2b6d2e800132295282ab08eaed6a1d72d0824c593c27c0840fa52,0x423abb3ae5a14195d,0x15b626555847576ab533a0902e4f9f1a532b8125d888979ef1409c1f,0x56d8994a0aac23abb4ce75cbd0ab2068240b98b27cf8d2995c092ec444a81,0x56d84703e225e995a,0x2b6c4ca5055611d5da673ae5e85590341205c2698b2784f80fbe34a657024bb1,0x155a75c8198b370afd6ca81,0x2b6d2ea7e000264528a34a0aac23abb5a85a10493c,0xadb5729f80009913e294519344a011d5dad4,0xadb4fc0004cad557d01dfe9d6,0x56dace4fcb555f41d37c75cb493c,0xadb59c9f84f8475aaafa0ebfd2446f8eb969,0x2b6d6727e132b555f21e37c75cae13c,0x2b6d6727e00026c4c89f53aaac23ad5,0x9b400026555a9b08eae9d6969,0x1368b50eba8c75a5a025a08,0x2ae423ad43ae5a0ec95d,0x122e26555bad09682424a67,0x15b6ae53f0001362644f8a51464d128047,0xadb5729f8002ab08cb51f09d6,0x26d0000025362a45597e5a899ceb969,0x2b6d2e8a93ae5a09e15d,0xadb4ba9f8000a54a02a457ad457675cb413c,0x115275cb415d,0x138c40cae335,0x2b6d2eace00027d4e8af16ab51f09d72d04f4ae208,0x15b6ae53f0001320084f8a54a01196a2bb,0x4da000004aad4d8041522acbf2d457475d69969,0x9b4000265282ab1525e96a3ad096824c6a67,0x2b6d5ca7e0002640109f14a940232d4,0x15b6ae53f0001362640109f14a28c9a250,0x29f84fa513703316a169,0x138c94423aab,0x48b899412b51c5abb,0x4da2b94fc0004c89f4a24696a047,0x9b45729f80009913e9448d2d4,0xadb4fc0004c89f4a275d6a969,0x2b6d289b85aa2ac818477c2a2cae0a8,0x15b6944dc1d7316b54b40477c24f145a04,0x15b6ae53f25137075cc5ad52d011d5d93c,0x56dab94a23316abad,0x2b6c222b9,0x2b6c220014fc260f0047,0x15b6b3c9189b,0x56daa359e65de3909,0xadb08800528098,0xadb0029416789944e11c553ad,0x56d8014a0b3d6c89908e5a5e7b0b,0x15b6ae000a5013289c23969,0x2b6d5c0014a02649a047,0x56daa359e175138461621648d0aa,0x15b6a8cebacf13289c23169,0x48bab81324d10f257,0xadb5700052809926881066a1e,0x15b600551acf3703cc6a851,0x4e31032b8468548d14c481c28100,0x15b6ae000a501324d1023ad,0x15b6ae000a501324d10221e,0x56da5059eb64bf0a92fa87d55263,0x15b600551acf2065708d0a943e6e131100,0x245c0090640e4042d8cd,0x2b6d5c0014a02649a204,0x15b611000a50,0xadb570004b09978865cc5ba7f3d6a94eb09d776604b4847,0x56d84400226167169,0xadb002aa8eb2660aa075508fb,0xadb0880044c2ce,0x15b611000898,0x2b6c00a51234e74eb169,0x9c600294455847,0x15b60052885b3def84b4100,0x56d844002b39f0ad4,0x2b6c00a51096ac4f33b3,0x15b60050484b15eab8c4a97,0x2b6c00a510970add9ab1,0xadb088005671d6,0x15b611000ace,0x15b60052885b234479679d6,0x15b60052891837027567969,0x56d8014a24608f2cf15640cbf100,0x2b6c22001,0x122e2656c8471a2aa8cbaad,0x15b611128169,0x56dacf75ab6481847096144beaad,0x15b6ae15184b2c287cb60d1,0xadb0889402395b,0x15b611128047,0x56daa359eeb4548af0964187015b,0x2b6c22250,0x56d91a59c81c5b8475545a5271d6,0xadb088b3823969,0x56da512f4ebc5b847156f853195b,0xadb088b38239d6,0x56da5159c5e9d78b708e2acadbe1,0x15b611167047,0x2b6c222ce,0x15b61102395b,0x2b6c22047,5691460,0xadb4fc005611d6,0x26d209ac87c248cecad4,0x56d8017c2878ecad4,0x15b6aac00ad5,0x15b6004eb9d8,0xadb556004ecbe1,0x422aab00265dd8ad7,0x26d131c13412b4d6b123,0x845556005de89b,0x56da7e4ba98d55801,0x56da114ba7595d925,0x56d811096ac5df8cd,0x56d800182a2c92123410ac4f9bbf,0xadb4ba001f09d6182a2c9212327ab5104252,0xadb4ba001f09d6182a2c8c9242464f56a208,0x56da5d000f85569d6182a2c8cbe324848c9ead4,0x56da7e4baaac003e155a75945923,0x29f8c581150601030bff,0xadb4fc974003e13acb51afa52,0xadb4fc974003e13ac4896a208,0x56da7e572001f09d65a88246e09f,0x15b6aac4da67412ac5de969,0x2b6d3f25d556001f09d6136b5104a52,0xadb4fcae555be155a758912d4,0x2b6d3f133244b5540a08,0x2b6d3f2ce556f85569d6,0x15b69f92e8003ae48c9a1d8,0x2b6d3f25d000ab4eb9235a899db8bbd,0x56da7e4ba001569d7246b5133b71]
def lit36 : Array Nat := #[0xadb4fc974003e155a75c91ad4,0x56d8985aa38024a08,0x15b69f95caab7c2ab4eb923,0x2b6c002d46e2d7c8d119,0x4ad9d709204cbf0c1,0xadb4084f40b89f,0x56da5d7c275d0221a234265c99d8,0x15b6974003e13ae4896a208,0x15b64891abb9,0x56daab7c2ab44da67412ef48c969,0x56daab7c2ab44da67412469de919,0xadb556f855689b4ce8248d3bd,0x2b6d55bcf0925b4ccab1,0x56daab7c299d0491939cf3c24969,0x15b69f92eaab000f856a209268469af919,0xadb4baf84eb91a132e4d44a1e,0x56da7e4baaac003e155a75c912d4,0x15b6000ebad51c0fec8d208,0x89b7fafd50217e234824c1849584d84f5098,0x56da1e7fa82533099,0x15b6ae44dad543cff5fa97e23482424969,0x15b6941673e1,0xadb4a0b396a208,0x15b69f95c8003aeb509191b,0x15b69f92e8003aeb656a20924612556a67,0xadb4fc974002d33aeb656a20924604424aad,0x56da5059c8249192409207d56267,0xadb556b50b9811092ab037ad7,0x42ca632465a492207,0xadb4a0b396a123,0x15b6ae4913b9,0x21156c89b55a878843bd,0x56a2682321249fb5f,0x15b6001462d35b2b510489b234ab4b4898,0x15b60015d28c5a6b656a20924446956969,0xadb5720015d28c5a6b649dad44124888d2ad,0x108aaad04aac2d2e4c37a67,0x2b6d55ad35a882556169022125c986f,0x56da5059cb50b4898,0xadb4a0b396a169,0x56daab5a6ab13404983f08ce63f9,0x15b6941672d4,0x2b6d282ce,0x2b6d67801,0x2b6d282ab,0x15b6941023b9,0x15b6940b4a63,0x15b6940b4923,0x2b6d28169,5691984,0x2b6d52a653acae8f58c5,0x15b646ceb0c0,0x56dace4ca75862a7f,0xadb59c46d329d6,0x15b6b388d9d7,0x2b6d6711b,0x2b6d672b1,5692110,2779,0xab9312aad3f9b5002274bf26d4106e9df9092f660cc2ab5,0x2ae4c4aab4fe9080089d2fc9b4589ba77aefc84904,0xab95569fcb5ab100307cdd3bf08c63d5a851,0x2ae4b49b583e6e882bf9,0x5671695569fd2100108907c5e898,0x2908008bd83a174701bb,0xace2d2aac8da7f4840042241f,0x159c5a55591b4fe90800844,0x159c5a4eb2ab2369fd21001,0x15729088b21483e5f85e8ac,0xab94847cc0011642907cbf048,0x2ae55591b4847cc00044,0xace5569fcda84d20c260bd8ac375085040c7,0x5672ab4fe9080004520c260bdc1f,0x5671693ac9408da7f,0x15164093f2d55025e88bc1d842ef504104,0x55c9695569f8009b557ca060fc1d31e415131ba,0x87b5026f00804636e62c9ec07,0x2aac3cad50026d4de0f3,0x13ac9fa1ca8183e6f1df81008d01cc59bb,0x5671693acaad3f2ad0026d44c41f,0xace2d275955a7e55a004da898,0xace2d27595591b4fcab4009b5,0x4b4aab4dab54009b42fcefd131831362c437847,0x4b49d65aa6d10897a83a60e03846,0x12d2aad36ad50026d0bf3bd77e8982c98313611dd8996,0x12d275955be35aa8bc009b442307cbf17a83a111debbf1a289882407,0x25a4eb2ab7c6e8d6aa2f0026d108c1f2fc5ea0e84477aefd13104,0x4b49d6556f8dd1ad545e004da21183e5f8bd41d088ef5dfa26,0x9694dab54da3bf13660e03c21,0x25a555be35aa005debbf1a226c238b0,0x12d2aadf1ad50026d1debbf1a226cc1847,0x4b49d6556f8dd1ad50026d10897a83aef5df8d12dc4904d983,0x2b38b49d65569f8009b483e2620e844,0x13acaac9da7e232b5400845,0x4fa9693acaadf1ba35aa8bc009b44221120f97e2f489a0e9960b2fcc2d3bd,0x2b38b49d655646d3f00136907d1341d,0x4fa96955646df1ad53e6004da211088284c930b,0x155646d6a8010b2424900f3,0x9693acaac8dad50026d10897a83a16425046502ef484920,0x27d4b49d655646df1ba35aa7cc009b44225ea0e8992dc49140bbd,0x91b422128c581250248030c07,0xace2d27595591b4fc004da41f,0x4eb2d542304482125,0x13ea5a55591b7c6e8d6a8010884204dbbd,0x159c5a4eb2ab2369f956801,0x159caac8da7e51ab551780080e6d540844,0x5671023acaad3f2d580e6d423845208261dec1f,0xace20475955a7e17eac4001b508a4104c3bd,0x159c5a4eb2ab2369f8001b5,0x4b49d655646d3f2d500100d08844,0x159c5a555a7e1829b56a80080e6d022bbd83ea05df996,0x4fa9695564cc5fbe35aa7cc0004524e4d025997,0xace2d2aac99a7e182f8d6a9f300101cda045130ef60fa81,0x159c5a4eb2ab2669f8001b408a261dec1f,0x159c5a4eb2ab2764cd3f0003681144c3bd,0xace2d27592811b,0x55c95b55616d21116002111481bc,0x2b38ad95d5564684c85b48479000bbd,0x159c56ceb2ab234908f2001,0x1572aad211163e6af80009b,0x4ad95d5564684cad53c8114e3bbd,0x159c5a4eb250,0x4faa5113082892044,0x2b38b49d6,0x157256ceba7f,0x25a54d9d74fcf8400ad4,0x159c5a400a50236110da898,0x2b38b48014a046c221b5]
def lit37 : Array Nat := #[0x54d9d70021dddf9d802011961ab545268494c07,0x97d2044014d9d7002b5544aab2361103b9ba77aefde3996,0x9f52fa408e510053675c00ad5512aac8d9230881dcdd098,0x5671690029408d844,0xace2d20052811b,0x9023aeafa0ea10,0x400ad52fc99c58983,0x4be9023ae0056aa895564684c89d36a658de26739c8acb73bd,0x97d3ae9f800ad536a65933a81,0x15165a4eba7e002b5517aab234110da996,0x28c53f001088950cdc012302fc23a10,0x2b38b48014a0110dabbd,0x14fc004f23f31780c108a81,0x567169002940221b5,0x8015aaaac4c9172e6f4458847,0x2a2cb49d7002b555591a1326d0cb281,0xa8b2fa0056aaab2341108b97e2e64f458847,0x969002aad5891a368ef49e8460948a6039d8,0x15165a5449b483a119369d9,0x2b38b48014a06d20ea8077a424232be,0x2b38b48014a0110cb3bd,0x12fa0056a97e50027c58847,0x12d2a6c00aab5625f89f04a4524f4ed95d0b6e4c55c07,0x2b38b48014a06d20ea8027c344232be,0x2b38b48014a0110cb0b1,0x56716900294022196,0xace2d200528044,0x5459ca4fc0056aa2f556468229b5,0x159c5a400a50,0x2ae4eb9c65aa9448211b,0x159c5a400899,0x2b38b4801,0x25a54d9d74fcf84002d4,0x4be90253675c002d555646c91844,0x2ae4bea04204a6ceb8005aaa255591b,0xace2d2110da996,0xace2d2aac221b5,0x5459693ae9f8002d55562644f85b3682c60ea81,0x2b38b4aab08865823abe,0x567169556110cb047,0xace2d2aac22196,0x159c5a555844,0x15165a53f0005aa4682c90436b074db117,0x275d3f0450cd075afa81,0x2a2cb49d74fc0016aa2f234114da996,0x14627293f00008a950cdbf922c2f940898,0xa313949f8001e408a950cdbf922c1d85f281,0x91a7e6fe42f919,0x159c5a5281b5,0x96d000a250f11a08a2f48b86e,0xa8b2d20016aaab234114da098,0x153675c8b883132010ae811,0x2b38b4a50,0x2a2cb48005aa9448d045,5665129,0x12060016aa895569f82295b26875c8d098,0x25a00029b2b65f92a0991d288c9f09e,0x2b38002d54a01144ca80,0x5670005aa940229d7,0xace000b5528045,0x25a0002d55569f84f94876275cad997,0x4b40003ae56c56bf9,0x2b38002d54a075cadbad,0xad576256c24abf,0x1206b5555bb176656c2c84903ef8de2bf9,0x2b38002d54a075c8d15b,0x4002d5512aac6f95c20212c5fbf9,0x159c0016aa503ae569403ad,0x2b38002d54a075cad280,0x5670005aa940eb95a,0xace000b55281d7,0xa7e3125f456c075026300fbf3,0x159c0016aa50,0xace000944eb95b,0x2ae56aa5119893026bad,0x159c0016a9d7,0x159c0016a95b,0x2b38002d5,0x240c0027e4a6a6da795b,0x25a0002044fc94d4d8cc,5664768,0x5672d5556f3c61849,0x5671d778a59de7be32b8810ffa1e,0xace5aaaaceb89977ef14b39ef79e2fc25a807c6571022be,0x5672d52ca684f6abf,0x5672ab3ae469e2bcf0b273dd8a1e,0x5672d555675c8d04e77ef14b39ef7a2f3c5fabe0968102ca80,0x2b396aaab3ae469e2bd179e165d8a1e,0xace5aaaaceb95b23413874bbf78a7bde8bcf17eaf825a04,0xace5aaaacad8993b2ef4f6a05,0xace5aa940eb95b2144688f09e,0xace5aa75c9e15d,0x159cb555595b13216cae1b9,0x2b396aa503ae56da791a,0x5672d54a075cadb4f,0x2b396aa503ae56c8d15d,0x2b396aaab2b6468ae1b9,0x5672d54a075cad91a,0xace5aa940eb95b,0xa9b3940848398b,0x5672d54a075c8d21e,0x400ad55129314eaab4fc4042321f,0x159cb55281d7,0x400ad55569b5df8d115aad4c18cc,0xace5aa9410f121,0x5672ad236f8cbf1204cc5b493bc7,0x5672d54a04802c96d,0xace5aa9410f059,0x159cb552821e,0x159cb55282bf,0x159cb552823f,0x2b396aa50,0xace4a2e74eb95b,0x567251394a6c25bad,0x5672d53ae6f9330cc,0x159cb548c1d7,0x138cb54e7a67,0x2b396a9d7,5665493,0x2b38ae15b,5665114,2766,0x15aa3806921e092aac4c17f,8897022549,0x91a0b28248b9b5,0x2b54692092c25a424aab02245c5e9b9,0x56aa66092aac229193247a96b997,0x25f53304908a464cb255]
def lit38 : Array Nat := #[0x5262d53ae56c8d059422380692664125850f16920812555898,0xad52be9f8691695562642297f,0x29f8f2045832459fc8a2,0x14fc5b4f209908a64a0c86e,0xa4c5aa57d3f0d2412584b69695562648f045,0x4eba7e57c8782493c,0xa4c5aa75cada7e234165088e01a49990496143c5b4b4b4f20812422aab,0x2825689b45b10442e923,0x48d059412574b484908aaa8dcad137449156898,0x29416a8003ae56c8d059198998aea1e,0x54dad500075cad8512c2f050faab,0x42ca095a2490089b40d0b6208804,0x29402c8cc4cc87d68ac32481148c8110926d0cb969,0x14a0000e511a08e3313315d2c2f050faaa5a2b0c92098,0x14a0728b0a1f570b0c4c845,0x5282d500075cad91a08e3313315d,0xa4c5aa75cad91a0b2844700d24cc82424a1e08aaac4c255,0x29316a9d72b69f88d047422380692664126d824a1e21411555898,0x5262d53ae56d3f11a08e844700d24cc824db04943cd3c22aab,0x14125a8b4ad155a6d037997,0x91a0b2824b51b6092115551b92e6ae0b4ad144eb0d56898,0x5282d500075cad91a08e3313321e,0x15aa99824a1f08a46408aab,0x5280591989982492443e1148c811368b4561969,0xa505aa56d2191a0b2331331b60924910f898,0x2b54ad95c43e26422aab,0x5282d52b690c23a662b887c4c845,0xad52b69f93304903e87c4faab,0xa505aa000eb95b23411c66266,0xa9d59056c702ab130114089d9092585042b9,0x23802284922e8215c3f9,0xa9d5aa75cad8e01a499d5589808a044ec8492fc8108b95d,6408889,0x2a6e20ab9,5621985,5622069,5622143,5622219,5622277,0x2a6d5c945,0x2a6d5c993,0x2a6d5ca1b,0x2a6d5c9e1,0x2ae6149eb,6044299,5585584,6232684,0x276614a8b,0x29161ca8b,5112378,0x3084c6a8b,6023729,5014166,5288598,5169814,5550402,0x2a9610995,0x298cb4a07,5489328,6007285,0x2a94b6a1d,5411504,0x30a5319cd,6036067,0x298e10981,5640834,5640746,5640528,5640610,5640686,5640796,5591764,0x2a8c24997000ab05e9175b256cb98be5864f4f5ad3,0x298c56981,0x2a950ec31,0x298d03c31,5653204,5657300,0xa9d59056c540e0556260228113b2125042b9,0x2b54660e04ce2608215c570f8c379b5,0xa9d5aa56d3f0a819838133aab130114089d90925f8ae169,0x153ab54eb95b4fc2a0660e04ceaac4c04502276424a1e,0x153ab54001d72b69f88d0a819899d55898,0x12b626422a55,0x2b54afa7e1a499d5589908a7add2969,0x14a0b54eb95b1a499c4c845,0x153ab54001d72b69f86626755627c52969,0xac800075cada7e198aace709913e294b42b9,0x14a0b54001d72b6468238cc,9449917013,0xa4c5aa75cada7e23411c66a66130124700510c61bc25aab,0x14a04682ca044cc26024ad1586648921175545a4dc95d,0xa50234165588982081255c2d158618c379b6554408ae1b5,0x5281ca2341650226613041024ab85a2b0c3186f36caa8b49b9,0x5280cd58612d551b8,0xa505aa000eb95b23411d33098,0x4ad9184a873d68ac30de408dac1d,0x14a0000eb95b19a9984c845,0x80038c3344ca55,0x15aa2644faca5703ca01c1d36c46429a26,0x54dad500075cad84719a9984c89f422eb555849,0x1536b54001ca08e2644f85b594ae1089615562f4b79b5,0x54dad500075cad84719a9984c89f0b6845d6aab,0x89f58638124b83,0x5282d50007282389913e16d652b8586eb4b08490a22c4db1b5,0xa505aa000e511a08e3353309913e16d652b85a284561bad18658555049,0x5652b83b2aa8ae96f22d0ecdb196,0x14a0000e504713e16d652b842276561aaa17a574b79b5,0x14a0b54001d72b646823a66,0x2b5533904092ae15a86f22e348ae1b5,0x14a0b54001d72b646823898,0xa505aa000eb95b19a99c4c845,0x5282d500075cad84719aaad040993b227c2d849,0x29416a8003ae56c8d047,0x14a00004fa4975a345618cc,0x153675cad8a916630c9a2d119aab504849,0x56a8ab0d282555969,0x15aa000eb95b1522ac598ad0d233504aab,0x22acda2d10d2ab504969,0x1536b54001d72b62a4558b315a30c9a2d10d233556a09,0x5282d500075cad91a,0x25f5dcab9,0x2a6c001d72fa46d618cc,0x2a6c001d72fa72899bb9422b0c66845,0xa505aa000eb95b,0xa505aa000ebab9,0x14a0b54001d7,0x275955be32104f611a66]
def lit39 : Array Nat := #[0x14a0b54002b9,0x2b54eb2b84841155591a,0xa4208a46424bf9,0x15aaae0229062f6aac740980922f0cb13c428b5d4589e,0x15aaae1210592f667d558980925f84f9ea,0x15aaae13fa4215416422a6655701c4c049,0x15aa000eb2b8484115332ab,0x1000ae06695f08aaa84c8c4524a2d56bf9,0x14ec000eb2b84841155511a,0x2a2523ad15b10442f931,0x53b2b85129082c84548e26037997,0xa76000ae144a4208aaa84c049,0x14ecb54001d657090822a66,0xad55709082c8455562607419f27812545a26,0x2b54da8452f699c4c227,0xad5570a252105908aaac4c0e833e4f113049,0x14a0b5400045,0x56a9d65704083327a2bb0e437c1d428b456191a,0x56aab81509e823c3987626c4c91616285a0ea145a2b0ced34f,0x56a9d65709082385113626451aab,0x29d95c28308e2c4f5a26,0xa50000a25210a352e0852eaac,0x14a0b540011a,0xa50000a25210a322ca5cec2ac,0x55c24208e26cbf226,0x29416a800,8595556421,0xa9d5aa004e517e43478155a553ae6e08f047,0x54eac8002728f49c64fc11a149e416710d68049,0x5282d557275c8d289,0x200555a231b6b5dd884b,0xa505aaae4eb91a,0x14a0b555c9d7,0x56abe3242488b4ad6,0x54ead5002aaceb19b7c6486219771763a491047,0x56abe324241056ad6,0x29416aab9,0xad5002ae144a4255626023844,0x2b5400ab8484aac4c045,0x2b5400ab83ac90955898,0x15aa0055c24255626423997,0x2b5400ab8484aac4c847,0x15704588f8a3098048cfc07,0x56a801570759212ab,0x400ab85129095524713011cc1844,0x14ec0055c289484aa84c045,0x400ab85129095526648e26022047,0x29413f85a23e42423197,0x14a0b54eb098,0xa76002ae0eb24255426423997,0x14ec0055c1d6484aa84c847,0x14a09090916132e975e197a,0x53b00151248c540f325016cbd8ad,0xa505aa758cb9ba,0x29092391613afe59ba93,0xa8948491c8b09d5a2b61fcb37,0x14a0b54eb197,0x29416a9d6,0x1002ae0ebad7556260cbc017e704470173394781f89b4,0x29416aad755626023997,0x5282d54fcaac4c047,0x15aaae15584422e72891997,0x2b5400aab08d0743c9b52e285509a89,0x42207d3766d8080a2,0x157084423117236408dd9b6580df451c07,0xa505aa9f955898,0xad5002ae15589908e45c9a197,0x15aa00568aab13211c8bbc532c825e9bb1,0xad5002ae0eba7e55626423917,0xad5002ae108aab13211cda997,0x15aa0055c1d74fcaac4c847,0x29416aaab132118da197,0xab844e47c5184a02467c8d407,0x56aab83aeaaccb13444e4a05591f23228c25169,0x55c22709416459c07,0x2b5400ab83aeaac4c84632c89c941ea,0x2b5400ab83aeb455591e79e2a504c072d05893695b,0xa4c5aa0055c1d74fcaac4c9171567ac54c07,0x29316a80157075d3f2ab13245ccb227,0xa505aa9f955917,0x1570118da8b0,0x14a0b553f2ab,0x20055520955a115f1bf3,0x100275c4c1e08024a0b9844,0x2005552ad7f25b42289b,0x8013aeb45550983c0edccbc0136882556bf980f04494173,0x2004eb904306260f0172,0x4009d75a2aa8238983c0edcb99b441289d56997,0x4009d75542b04c196,0x5282d54fc11c4c1b4,0xa505aa9f823898,0x40084738c2f5569cf43ef8d5796d,0x29400084738c2f556bab32e73d0fbe3,0x5280015a2aa823899368ab5d5997,0x80155411c4ca091e5085e9919,0xa505aa9f8239b4,0xa505aa9f823997,0x14a0b553f047,0xa505aa9f84c1b4,0x15360050897d08c575dc9024b8991be97e,0x14a00053f2115865f42305a2ba729dc90236a424db197,0x21196521383a5c603ad8,0x2ae10884622e46c8143b5946d909c1d37628cb8c07,0x25f4811b536cda482bf9,0x14a0b553f098,0x15a2118da20944e5a56c41d,0x50489b2d204801a69,0x15a26d10489b2d20496c003,0x1536004ebad15541184c99736882556969,0x1132ab48185943e469fc919,0x14a0005689972082b42c8db39473c54c07,0xa505aa9f8cb9b4,0x400ad1422998cb9b522c2c4c92ad,0x14a0b553f197,0x2004ebad1554118cb1b441289d56969,0x568a66132b608c95a,0x100275d68a8a5549984caad2d0fe56c119,0x400a662fa2b5fcaaf4d2405e2859,0x12fa5f88baad0b687c83058,0xa50002998be8ad7f2b60e78a9394165e2be3,0x5282d54fc6d1fcad8,0x100275d552ad2d0fe56c8d1,0xa505aa9f8da3f9,0x200568aaa4cc1184cc1d22e9b4de0511e47656c119,0x80155a14441a1f,0x14a0b553f1b4,0x29416aa7e,5407445]
def lit40 : Array Nat := #[2640,2568,2590,2485,2510,2532,2487,2503,2166,2236,2326,2626,2628,0x10027288d098,0x29f823801,4340409,0x29f823898,4340397,0x10004f44c969,0x108e0009eac32302ac8195b,0x20009eac32302ac23903,5500999,4197037,6425273,0x4230013aeb4561898,0x4230013aeb0dce95b,0x108c00568ac30b6404b017d,0x108cae1618ad4989a0d0c07,0x4230015a2b0cb01be54a35d0204b,0x10b64048304a,0x846002b456196037ca94258d7,0x2af93f001,5632638,0x14fe5a52e8ac160938274218470e4eb2c3,0x14cc004b49ca4ba2b05824e84308e1c919,0x53f8012d2974560b049c13a0fc218470e4dc2c3,0x299823801,0xa7f00056d61898,0x1570ab00015b5862648d1d6,0x14cc11cadac3,0x14fe000c19972e67ad52898,0x108e000a894d54a265f1969,0x4238001505cca894d54a2648d1d6,0x29982395b,0x55c0be1470a5f1ad0,5451847,0x29995610458626152a10,0x5332ac2b6b0c4c2a5,0xa6600256d53aa4,0x14cc004adac3,0x22b400aa530a9882abe3,0x12e6a95e1903,0x29980095b,0x15700048085b4e4a0c57ac3,0x4009be15e12cc4ad8,5451777,2662,2642,2773,2762,2730,2507,2565,2687,2409,2049,2253,2637,2715,1]
def litRead (i : Nat) : Nat := ((if i < 2560 then (if i < 1280 then (if i < 640 then (if i < 256 then (if i < 128 then lit0 else lit1) else (if i < 384 then lit2 else (if i < 512 then lit3 else lit4))) else (if i < 896 then (if i < 768 then lit5 else lit6) else (if i < 1024 then lit7 else (if i < 1152 then lit8 else lit9)))) else (if i < 1920 then (if i < 1536 then (if i < 1408 then lit10 else lit11) else (if i < 1664 then lit12 else (if i < 1792 then lit13 else lit14))) else (if i < 2176 then (if i < 2048 then lit15 else lit16) else (if i < 2304 then lit17 else (if i < 2432 then lit18 else lit19))))) else (if i < 3840 then (if i < 3200 then (if i < 2816 then (if i < 2688 then lit20 else lit21) else (if i < 2944 then lit22 else (if i < 3072 then lit23 else lit24))) else (if i < 3456 then (if i < 3328 then lit25 else lit26) else (if i < 3584 then lit27 else (if i < 3712 then lit28 else lit29)))) else (if i < 4480 then (if i < 4096 then (if i < 3968 then lit30 else lit31) else (if i < 4224 then lit32 else (if i < 4352 then lit33 else lit34))) else (if i < 4864 then (if i < 4608 then lit35 else (if i < 4736 then lit36 else lit37)) else (if i < 4992 then lit38 else (if i < 5120 then lit39 else lit40))))))).getD (i % 128) 0
def reason0 : Array Nat := #[0x8911a4cd24,0x886da52d25,72733765,72741957,0x53fc90026c3321a5d53527e93199ccc2c,0xa43887abf76959b7f408c0763f2fba89090d35e54d9803720,0x48846e6696b4a8998238,0x8c55126d27a2554dd112043,0x9b95a54d29264339c888c4e,0x9bb160f44e295328740a4493e1b4af4084fe6921406c4f44b,0x3a0625eb474a2470e1b3046da6a969274b2854186a61870becb49a051ca03f4ed2d2b31fe81196c50027f11cda4850122ad89e8964e6,0x5a40d1f6918b18ae22f4,0x126f9944c7407b69511247f4d24,0xb479a6e56c,0x740a9021ca1da688ad24,0x2b1129d347b0304dd,0x257e6950d98e1a307341b4988f640e,0x159fd13cb21538,0x560a3a24621125a49450,0x2366a9c81fda55afb,0x2549681957d6649cda29ac11a4ed24,67267882,67415334,67423530,67431722,67439914,68046118,68095274,68103466,68111658,68119850,68128042,68136234,68144426,68152618,68160810,68169002,68177194,68185386,68193578,68201770,68209962,68603175,68611367,69086505,69094697,69135661,69143853,69152045,69176612,69184804,69192996,69201190,69209382,69274924,69389607,69397799,69905705,69913897,69922089,69963053,69971245,69979437,70085924,70094116,70102310,70110502,70176044,70184236,70241576,70315303,70323495,70331687,70339879,70348071,70356263,70364455,70372647,70380839,70389031,70397223,70405415,70438185,70446377,70454569,70520109,70528301,70536493,70659364,70667556,70675748,70683942,70692134,70700326,70782252,70790444,70896933,71003432,71011630,71044399,71052591,71273771,71331108,71339300,71347492,71355689,71568681,71576873,71585065,71593257,71601449,71609641,71617833,71626025,71634216,71642408,71650606,71658799,71724333,71732525,71740717,71798059,71871780,71879972,71888164,71896356,71904550,71912742]
def reason1 : Array Nat := #[71920934,71929126,71937318,71945510,71953702,71961894,71970086,71978278,71986472,71994664,72002862,72011054,72043823,72158508,72387883,72396075,72494373,72502565,72510757,72518949,72527141,72535336,72543528,72551720,72559918,72600872,72609064,72617262,72625454,72633646,72658223,72666415,72674607,72748328,72756520,72764712,72772904,72781102,72789294,72797486,72830255,72912171,72920363,73018667,73026859,73133355,73141547,73149739,73805092,73977124,74140964,74149156,74206500,74616100,74902820,74976548,75001124,75132196,75263268,75451684,75558180,75803940,75812132,76098852,76442916,76754212,77286692,77294884,77581604,77589796,77597988,78155044,78163236,78171428,78179620,78187812,78196004,78204196,78212388,78621994,78630186,78638378,78646570,78654762,78662954,78703911,78900521,78908717,78933286,79023397,79064367,79179047,79244585,79252781,79260966,79277349,79285551,79301926,79318309,79416614,79500357,79506731,79555882,79564074,79572266,79580458,79588650,79596842,79605034,79613226,79621418,79637798,79662373,79686959,79777065,79785254,79793446,79801638,79809830,79818031,79860805,79867179,79940902,79949097,79959350,79965478,79973670,79981862]
def reason2 : Array Nat := #[79990054,79998255,80041029,80047403,80104747,80164392,80170282,80178474,80186666,80194858,80203050,80211242,80219434,80227626,80235818,80244010,80252202,80260394,80268586,80276778,80284970,80293162,80301354,80309546,80334121,80342317,80350502,80399653,80465191,80473383,80481575,80489767,80497959,80506153,80514349,80538918,80547116,80612645,80653615,80768294,80809253,80817449,80825641,80833833,80842025,80850223,80866603,80874790,80882982,80891174,80899366,80907567,80989483,81056837,81071403,81128742,81136940,81145129,81153321,81161519,81237302,81243431,81251625,81259817,81268006,81276198,81284390,81292582,81300783,81368133,81390891,81441861,81456427,81497387,81505582,81524264,81532456,81540648,81548840,81557032,81565224,0x9b95a54d29,0x9b99a5ad2a,81587498,81595690,81603882,81612074,0x9bada54d26,81628458,81636650,81644842,81653034,81661226,81669418,81677610,81685802,81693994,81702186,0x9bd9a54d25,81718570,81726762,81734954,81743146,0x9beda5ed2a,81759530,81767722,81775914,81784106,81792298,81800490,81808682,81816874,81825066,81833258,81841450,81849642,0x9c21a56d2a,81866026,81874218,81882410,81890602,81898790,81980713,81988905,81997097,82005289,82013487,82087211]
def reason3 : Array Nat := #[82095398,82103590,82111782,82119974,82128175,82160939,82203717,82210091,82218283,82253110,82259239,82267431,82275625,82283817,82292009,82300201,82308399,82357542,82365734,82373926,82382118,82390319,82447659,82490437,82521387,82529579,82578729,82586921,82595113,82603305,82619691,82636070,82644262,82654277,82701611,82717995,82728005,82734376,82742574,82761014,82768965,82808105,82816297,82824489,82832681,82840873,82849065,82859077,82873643,82881835,82900037,82922795,82930984,82965814,82974006,82982198,82990390,82998582,83006774,0x9e55a50d27,0x9e59a5ed27,83029287,83037479,83045671,83053863,83062055,83070247,83078439,83086631,83094823,83103015,0x9e85a56d27,83119399,83152169,83160361,83168553,83176745,83184937,83193129,83201321,83211333,83250475,83283243,83340582,83348774,83356966,83365158,83373350,83381542,83391557,83438891,83455275,83512619,83545387,83555397,83561768,83569966,83643689,83653701,83661893,83668264,83676459,0x9fa5a56d26,83711045,83719237,83725608,83733806,83741998,0x9fd9a56d25,83815723,83823915,83842117,83848488,83856686,84127015,84167975,84176170,84192551,84200743,84421924,84503849,84512045,84520230,84528428,84634921,84643114,84692265,84700454]
def reason4 : Array Nat := #[84733225,84741421,84749606,84757801,84765990,84774182,85093671,85265700,85364009,85372205,85380390,85388586,85454121,85462310,85470508,85478693,85519657,85527853,85536038,85544236,85552425,85560614,85568806,85822762,85937450,86043947,86084907,86125871,86142251,86150441,86160453,86347049,86371626,86437156,86494505,86502698,86510890,86519082,86535465,86543661,86551846,86560044,86568229,86576425,86584614,86592805,86650154,86838570,86846762,87428395,87436586,87444778,87452970,87461162,87469354,87477546,87567663,87592235,87682351,87715115,87747881,87756079,87780651,87788847,87813419,87823429,87829803,87837995,88255786,88263978,88272170,88280362,88288554,88296746,88485161,88542504,88689961,88812841,88821037,88829222,88837413,89369902,89402667,89451817,89460015,89492779,89500975,89525547,89543749,89550123,89558315,89951529,90025256,90058025,90131753,90213671,90254631,90262825,90303783,90344744,90369319,90377513,90443047,90557739,90565927,90574119,90582311,90590503,90598695,90615081,90623279,90647851,90656047,90680619,90707013,90721579,90729771,90787111,91049255,91057447,91065639,91073831,91082023,91098409,91155750,91254056,91286827,91344167]
def reason5 : Array Nat := #[91508007,91516199,91524391,91532585,91704616,91868457,92187947,92196137,92206149,92212525,92220715,92228907,92319017,92425513,92450091,92663081,92671273,92843305,92851497,92859689,92957988,92966187,92976197,93015332,93089064,93285672,93596971,93670696,93697093,93744421,93801768,93818159,93901893,93908264,93916462,94014760,94139461,94145832,94154030,94457131,0xe0716cd53b7a22b0556aac21ebb91082381b64415ed8f381adf8af5d7705595c158a6a74e39a2a8bf6e4297b206be61f2aef36dd1021b4f454,0x12c6e07597e3785c82e21742406,0x28021d6be30638a6b,0x14a90da559353c6aa925d3fe9e34fbd14510258d,0x159bb5d4aa8a6b0928da92a772220cb304824b34a9f102f03c2e2,0xadcdaea5554b2514418c30b46bd16883289d44ca295110886c885164c705602199044518fa4b15102ea7a002,0x16493ebb40e9f8a9a92c12ab45b,0x559181f1f0b9105f3911211ebf1f616296fc3501a06560b91383aa7ebab6bd515089a40b,0x1aa01691bc2ecd,0x163812408ec146,0x345c7a2a850bd4a13,0x354141eacdc7389ae,0x50da8795d5a1bc9263a17e695d55b63714aa92c5fbef5d,0x22e66e733985e62eb,0x1a9fb9452ba95a,0xbeb5922bda541103c396a81aa1d8b081aaa66dd58ac81840bc1003ad4ce3d6,0x70445637e6b9177e562a294921c1ce419,0x58fcc0747fa7e97503be6c9d11ea883bf,0x4b2162dc11a25875a388,0x51b84947cda3391a8377,0x50868514231078f7262e,0x5a7545f7a82c19d0744ed04298d4c5545,0x34607ee3d40a02455,0x2b0675ed139120375,0x9625bcf546,0x11db29df414bc2d04dc95834bd4aa4d521cca3dc449551dc725143e6d8b8d08daf65c0b66e482fbb91904ddf8ef5,0x3824a33a68d30e9a8,0xb3635fb726a342e9c82c2ab,0x3a0bb17d50caa23f0,0x5fc2fd1,0x488772560d2c96e4e27f,0x159a1049f8d53a270e094ad8ce720a3e6b5fcd73,0x53f23887c66831a7354c,0x24207f983d1df8d73,0x17aa126ddd0ce7aa75534ad8552,0x2fd87ea9091fa3474aa987d2aa5472b1807f835642307a3bf2e51550a373a0dca6e0307b0245c04b716e7d53e8a82e2,0x2e44b17920aaa8552,0x255cb193912c62b3f23f914df8cdd57fc3951feb476c13e099c6f475,0x10e5b1e819840667458d18b9633,0x5276fdc49cbd41b003f66a3a9a94c7545,0xa0275fe80b711b7868ee045,0x53f7a0c69cd1e0997636,0x118b6c01cb7828,0x21ba5833b79ff6e93a2760a54c7545,0x24827a95558068de17b5bda5d8382aa3d38b5bd6f5fa3cac79638503,0x53f64867a958d93c69f65f1d198b2ab1faab07e563c598,0x5e0afec761bfed4d5545,0x5d7adeb74236bf05637a7831429968df06c934ef41a5904bca5c12e64ad68f32617bccd7,0x25891babae341db016f3b61d6fb912,0x3a0f5e4a7d0b30590,0x2e8358336d1ffefa95312df8a37557b1c513b053545,0x2bd36693ea305837a75eb61ec72b78,0x1aac16246eeeb8,0x1aa4af8d582abf,0x21f9720d1f9f00cd1664b37c830414,0x6c766a068b3ee7604c0665ea5f6ab64be68f3431a2acb76543ecec75559,0x158e3fb28fa0b8,0x6ab800c443b4cee58057,0x74223914ffa78e00ac195e83fb30580357f5d562c78eb8d080e31b26d7e,0x5b36c4a65932bd983a12,0x372d67d14416a2b3c,0x2a0d7032361edb82d467237894a47e1468a21b749d5,0x2e0818e4044904f69,0x22651e4bfd28f1636,0x2f677f391b1ec4b69a9da2053ef82d,0x14f4186c03763d794279143fbf31963bcd4f355d2ae14e9f8f82eb973a71c260e05b32d96a763c913c3e8c794b6f6fd0f11b4ed52,0x20751460f240dcfa10358f45f3763e74e6c0e02adbda34520ee5ed73,0xba3b05f53fb9801b07a2f9ba2787d202ce99aaf5cbe8a963f,0xb5029127fd3bad22290fa1424a3e6df31640aafb5ec714389,0x68a45c31d2aded4d23cc1e2802c65606a,0x5310f605af33a1318775,0x206d1e93f55f30561,0x17eb522d11148a4af237a8b48861c40034656f902aa375a8ec556,0x12c6e0c091ac6da4525788eb913,0x2318450dcc77e88882c6a4d2c549d1a46121c8c03bb,0xac71fd948d761bfa9e0a501,0x2d0e7ded905952ca8,0x3a0d65a11896c2b5d,0xb5fe03e4c7,0x301ab2115bc3fc1c87f4acdf053831a27d5872281f4,0x6920022b2187783c42017e4214c736f6d6b0909ddcf48f3af98c05d2dd16e6d23a8d955f,0x255c7c1e0cec62dedb223f19baaff61713f1e8e5832b2052468f677a06f9d7cad2dbda346455ae61f5,0x2b455c12d20b23538b22dcc9d6b475,0x1d820c76c8d916,0x15e4592604c593b22d13e04f648a9d559075c36b0a63bcdd6b563ab1591cab853a,0xacfee683c1033592f42c6d417640a2c90fc8c1ad57eac564a,0x60243887013fd475a1477c611e84b6ce7a27d26e91e7e10f69f80ebe2ec2b61549f8d02916b40945c50247e4559b22f735,0x604d53a24a0529de6289b269586ad1567]
def reason6 : Array Nat := #[0x6e6cb8223c257a8a2400,0x2ce27e1b1bec69633,0x760e98c2dc5279e7d65046f0c7b42ee054b35cdee4553f23c40b5f4764f65cd5a60575641d7ec1a910f9eaa7557e8ddb05,0x2a7b54d3d5b610a991b63d50f4847f7a955ae8f675ec8cd22323155f6f6b79706ed73,0xc09c75c14c,0xe860ea6752,0xe860e6072e,0x1d0c1e92c88f3c18c20a4773032413a0ba062df91619d745de55e779c0c1f9808d1a23bf2adb73900a3ad5d4a453098ba69bdb64aa3ad1dceb9916,0x2843c8d3d653428463dc18b59fa7a454d3d5aad89874d51578734289779e8646d814cc19b7dec8836f0ad6c2606702fb2940ba055648a443bf2abf73570260e6c9556e,0x68f6593ab7bd4ac5353e06bec2b435034b2460d6ac4d73,0x14f86c2d3c6a10c1dd144b2639c1c0011018c0c2,0x12de55c2caca504736fd74376541bd5cee06cc6c7d1593c5bd56a7723ad6a9f634,0xa0c873afdf41820f56e7573501596096757270240decaea887d33e8ac9f56ac1eacf3618f94773d57dc50c7ab1a121c4d61450bc09a48f014c,0xe0fe93cf3d516a26f438488c8dbe3203ae02c1f2caeaec95f1bc5ceee6f7226566c3a07164fab50ebf60d4a7a533f19f3cefcb2655d6e79b0d,0x6ae69fa3d8927df4573d41eb8a1ae6b73,0x6ae69fd428d242e7a83f01018be95503a7010e29eb1b0fc1de10343a94b4ae51ee0727baab56c1967f5717e359303dd574b9ab706941b0d,0xb241f4ca88b2d8ef343e8e17cdaf6694549d303164f43d65a1cfd50507a58d1ba8cf167048d0a33e3092814a779e476e7d54cb2c8a2607625db26d5c5f8d5777745932aeb73c752b9a1c51b0d,0x391f24f127323c2ac3aedcfea98fca77455b6cb8ee4771d26d4bba20a4bd22dd6ae9aa3b9d78eb9916,0x37403042125084f275192a286c6a6ba393d4b443842d0cd1ec6d836a,0x34ab7b6a362cab9204598c8902080840bbca82fe4b37768e21c05a22,0xd505080c111ce55cd3fa4b3b91e46a07f7416f1595f62103e7ac51ee07af31c2287e83e584481a88eec9157177e3ba57f8bfe3dd55e2acadbc770dcd6adccbf,0x50868514d0d96873e8d94672399de68463dc18b723ea9225292702e0f54707d96c6e37237010e2000a3427771286a9b54c25790d708ecae8203d628e5b0981e87cb088dc181ad922959846773d932e6b56e,0x54d65547efe1228a5742a3d921d2615792c98e0362249d7ca04d9d481e606bec28ffba1a1014105f8d035b246bfaae9562,0xaf75bf54a24942a697049f22c9963c800380,0x5736ce25ac3a3b094925541aa0945ea2c44d8df0b1b043dfb590b09295944ca29c89a3c802e014c7703991afc0b6af42ddab5354acbaee4741dd13624ae1,0x1516410f09205c1dc0e6605aa827472d619c451050eefd9688b572920f186b82148226c51528b7cabd0b76e8d488dfbb54acbb65f540d5f2e898376d3dd0dae8953,0x2e8e594aa0946ea2c,0xc0b55c23c81e23d0a8efb15823259a915045ab56fdecbaee4a41e0ddb4e51f,0xba3aa7fb16,0x57badfa50f8ee60874a24f9164cb1e380,0xbdc9736ce25054119506a2f1c09636093bf6c248f2073235f7c1e12825636c1b5c11ca3f048d8a6c22af556bc919cdc5bb746a443e7f7ef660c8c553acbee83ba2379706fb12,0x167eaf66944b82a4ee492adf83859fd92932a400,0x357f51432419c05bbc8edcf84ba4504e6156539437b2c6c12ea74f9dd8be130a7851b0360f447262408254120a754b4abb2a06966561a535d1f2456600a152caacd84b0905cbeaf8da7aa78da6c7e02a,0x692062db32688d5f6cfdab615799dace9678261d34e5595762fc9ef8ef3dfc0f5def7b186fbaac724b84d8265222cc2efea59597e92e395ba25929b4f56e,0x2f9e1c0164f63213c,0x1a399571de7631654aac4fc34b854de1347af92782754f81af83aa489de8ebf04db30c10a048efec27525ec954a0,0x374a29abf4744852ac27c13d8d8fa2d85d27724966070234fc1ca38db1fec69df9afe6b9878d504d4ea28a4d6af2380,0x14672351491b1b166aec11d252e575143ca11928517aa0dee4b9bc252a516f9a251be0de944f4a82de16eaae174cba5b5d0a3e3c8,0x3b155146c7eae1019b331dec4d7051d8a15b363d851abd5d345bd74659c6c32afdc4e,0x764052e5bd28c0adeb3b,0x58f574a514112c6f5053d8de0feae1b222842a90ab305229abf4763d57ac91e467642f9eabf713839251f,0x8cb7250a2f41aa0c106ca20,0x465bb24d91c1570a4ae6541ab80aaaa6ddfd5d36cd1497,0xaa160a7b227b9d2a0c3563d798ae7d710b93292b384a1e5081af084e0adb1ed146c316f957aabf2b9ee9bc4e,0x573e926542c14d1f0f75c2552a06f896eac416e8b6b57047923e76457451aeaa904d855929b415dc24b2b54f32b345383e571157d54bb1682a16360a0fc66e261530a621d827be78a4638a7cc55e8a6a53459c55faad792339bd9a2aec1ca540d2cf25411a1b364a763454c8123f4696956aa53d299df9b25ba7d25dda7665,0x1d8ba733258ec2c2a94340d4f8cdfd8f385910582c6c141f8d854827be78715a28abf68aaabd4b31b484686cc364d8d529ca8149cb35525dda7665,0x1ab9a7a95fb751427e116ad56636b11554aa442c,0x2f2cb36615903680840768920b41f2b3259adf08eee1ec0f59ef79252c2c165f8d04fb308f72085024ab8ec9b22f56e,0x1b9ea0ff622a102aaa59085cf95,0x16069f803db8565fdb00085e96482d1572cdc7e1b294171de69e34f6abfacc766b44016147ae3d6c93c139f08d0306b8087074aaba48a1ed0fa77a3af98c20b6fc6c29c13ecc30422a64091dfcee7c1ad596cdb4a0,0x24c0817b3684bb64d0c2dc85306b3fab8b3259a4e9e0a004fa954b8235254eace0a97c888c3c267b27b9959bccf3564774597e97b563b23b538801753,0x349d817be8e05a2e2b3959c6ac6da7,0x568afa65a41abb656c90b9f1302e4297bdfe92520bf92f7c5b38165392e82f6ff2e64b197c959bccf3564aa736facbf92d544558ec8f753,0x568b75482fad2205eea5,0xd2a970553a2ececb36564c024a0a260c24a8ac592fa969bfc4a9a549297487b9959c5b7d55fab1b9a1b4e400,0x568afa65a41767659b2b23e89dd9c2c90b9f0bbc98049482fb382a7592f7c5e4ba0c4f7e53dc181f99bfcb9964c406f564baab6facbf4bdab1b9a2c8f4bc,0x2922ba2a6af098309729b7e97baabcc99902c6bf0481f35cd861fb27728e161705b2e71c64cace556aa53557b7fd4bd6f6e0dee87475,0xbe0414030872994f37febd9204aa90ab2b82d9802a9f0651b8325d5d55e3e4c2c5d59befb2fc9952b2abd55fb23d1d4a9caa3,0x505a8274151b287d06b8,0x504e82d4151b247d06b76fbeffe0cc55e7e55970da66d11908024bab7595f96cc6ce61f2b323bcf7f03d71995d620caf847235643264d45c9a55c6965499a6051b9bdb475,0xbe90867672a4e98bead400fbad235e8b4e0eb3a0a248f633718685381dcf98a446cc9f3dbfe7342cd1ae608c,0x29874d5bced35430d79ce16aad4561ab41e91ae775b,0x2a8cd0c9ed45de55e1f38a26e6cdf9,0x51548b854722b4f706d1,0x25d5b3a0cd9f0775a18603b1de655edffc1ad4f6a952ac9e920d5069b2941a061e0f572a3915bef644722419eeb10651f2391ab2193282ebf32ae243eb3ae12dda6e68c1cb709b4fb33,0x365e796a49345883c244646df18d7523ae8a707d6721a83e6135b4c42b0d30df494767cf32b361dbfeac935d05fc2f8,0x8c1dca7b34d8fd31ab284870a285e04d24780a641b6b2706cbae92e54434a835680d9331935b3bdd7296956a2618b3df9154eb3b616e93a1f2,0x8c341dcf5879ce4d8ebc6d383768b4538dc483653105fd05dba31584987568,0x6b29678144c1beebc47bc2e53160baf982b0d272b0f85b,0x5296964185bce52bef38,0x5f9565c36993005de6d2acb3dfb66d5951569279ea985db2941c1f8da2d14e37120d993517f6cd5f994c377e59db26ed73,0x3b38aca11e20dae53d9a31eae944b97e8d275387489369dd7ead575a0228c2c18cb3c4d42696cf4f94778553acbfb37752b655ae9677,0x1aca59e0513073b26d22090efc623a8519f2b64cd9bba95ae94c5,0x1838bbf345b85a65cbb91ae6cbf,0xa575de7678252d9ee0ebb360b83d530bb65283a15660e575ec9ad16f66b4c3773b28eb0f937,0xdd28a6a9da183b94d8d8bdb55de1648163e6,0xa3391bae0a46cd6695b6438accaaec637598541078d7b6c6cb1a2bae0ee3ea1f2828f0b0a6b28fd9f0a11bf271be4ec05d076ac9e1520d993aba6d5aaec0f9eb3464e5cc7938,0x25555358f95c8c170773adcdaea44bd1731b707c4a8,0x15b9e0ed14785e,0x1d1964f15b5674c30c1eb0c0987d9a6c7df3ba313d8b1b2c69a3023c3e920f2e53243b914973c00c2fc1e28a4e3783b564e0d993a5b96ce5f314a7167bf21f44f9eb38d931cd154f,0x51b231105aab7087159956322e07b174948e68cf0c54c20c10fbb6748a53bc977465406536987ea95507bbb161530a7761b391eeae8d5717d059c722fb33,0x2ae363d58d20ef56b2fc0f9466aa6b2843e54ab307c4cdb94c60e9dab2d14d08730787d16162eac51fb3e38df27602ec9ee4eaad54ac7cf59a3273938,0x1d19566c222a9fb3a6186b3507a7cee8c08f0fa483cd149f3ce6872992e7800e37a642dc9ae6029,0xab688708d9c300fa932098783aaad558d86245c616a95507e243e17c28d07d2843e54ab24ba21dc1f327b93a65f9eeae8d5717d059c722f4a0,0xb0448708d9b3eecec858f3ab30bbfb0c030d4d5261d33aae5a59525eadc3d6,0x28bb6b7e8d0aaa4a0,0x1608e0ed14d85e,0x140aa021024f281f33bcd1d08e6c9e2b6b0c3082c30261e0eaacf219840a0e308155aab1a949a0b8403deec61b3c7a168d6ce7936a481b4ccf262f0fd594a0fef84ac864f726967265faff17fc23b3dd55aaae3846d92d9db26f56e,0x5920fa62082f5ae7f73e69e2f65504a81c9f028d55eaa6ab8b94e995863286a9b54bca5f7c2563f65d55eb3f5649c8d4c9a369539546141,0x375a2159ec2e7e30c0653e74bb34aad1b64fa8c295d779b94c648b38246b915c8991d14489748f785f7cc55c6aeeee8b3f6cddcd146d,0x35967396159df8d5d216bbba92ed73,0x2e724ae531e9828bb,0x1c8f9271dd0a92,0x391f21590a60e393fb3a0cd5c8d0888359ec151593e843b9107ac14784359e70bb4a1842c2105df54c29505fecb3083ac864f7268fcca56611ae9edc56de3b8746f56e,0x125f3186ce04a77e968e12cc904187bdb5ecadf8b18b40e8b0b3f1e0819ac9744f4de523d1e68f5d0d1b505eb089812ba96ea705dd9ebf1b04cdd5,0xb174940931abcd8aa1144b3ca061901b61e66746858d04202844c0945fe2fba5e4176a9ceb5,0x41bf643ab212683bece684587fcffa75f844ecd764b574,0x8f85520422d7e5d1daf63d772258a689f4a9,0x2d022ae3f1ded9b3f6fb1e8c824f38a345308fc2067846dd61ef6e46a5b6cf9fa553e03360ea91e75f36a0bd611305dc1cbf1b04d865,0x3a392aa2a7f6748a5b1542391ae4327cb91e1ef74a9a5b6cfa8a3764a9ebe501b61e60336c28ffa7e136a1a08405089c9a554ab0b73c,0x1033d65b282fd1bac39189364286738bc4ad8551847c23ae93b3e5e45924da908982ebbf2accd73,0x4a7502e752c135f363772c6c18dc6fc012a7554f28559db3959c726f475,0xa5312dc5550f62cad9581fed8741514f6a891ed0d98057844848a540b6b57080dbeac6f8b92291be619c429b594ba39c6fa2929aace2e77c01abbac65f24c6563d1148520b935c42e8689e5240e584b728559d7e8d9ca8e9571c9cd25dd6b665,0x1d8bc06539992c7616154a1af8cdfd8b22124366015e112122f9e71b94d167173be00d5deecb49bca107bab3b672ab8e4e6e79665,0xb2e60db4742a93e308f027313589bc42907423dba945f10937e34245f30e3709a8792aef765a4d949039612d23887bab3a561a4e59aaae9665,0x11c027348a701aa9f5225103459bb327de121552c27590ae998491ccdd11ae8c61,0x53dfa0cb97114b036c8a2dc96daae1017a65a732cccd3db9a113c4b6ce729d14685c5095a2c6d04a4251f10bc121f9168059e112ab3f7477cb3e52cc0ee8c1ad93297772f1b45649babb40,0x1c11a26202f090761c122d00fc6e013a94a3626a,0xd574a74fc753ce8ed425a3a4c30ded722b885ccbdc543ed4c229a8a52e2972,0x4ef7016ad05a0078959f74cd57b804dd5,0xe8f21305bd2db013eae182344c4264a40ef384bbf288a42667d66825bf547868033e6ecf63674e5131d37468b4104f01c14a184b5a06120df5225567ecc1c03a5d8da2b24d74,0x85a0930fd77b2ebec7009cda9f6d101383917fbd4ff47a478226c0b5f52fa3da1e513808e836fa559ea9e364,0x14ad3500ffb0947cf5902ae9a3e,0x15ebb22347e47e80a5288b27538b22925075c14a84e4062ed2e02ca2acd2a7d7683fedd9a120f95b205cf2acf475,0xb209910bd7a9f425192647e7d0d902a71475a515210b26590,0x1a9facfee6853aca30dde13d66e84edda6c5353e84a3e548e959fb20512e8dd865,0x7606dfa5b7d682e72604402bad728e8976f6b5cc8fe896,0x1589a8a74825bd84a37eb291739c1769001bc5b6a5dd1e0b7204f,0x1ca3bcf900ae1c229a3168ef0a1c11c28348449484dd1a2b3b76a1bb96401c156424bb406c8146e028b9a2cff4751d70dac29814a,0x36415b2d4ef296fa4687652905c8274148c6112d6843a954fcb217691dc9cb811fa43b9a1571de70a2ca4c27e136eee23a0d921355a0b40567f805865,0x17f142729126acb40a52eed9754816bea5f475a0a2799eaad35641717012cff567,0x14b825ef7fa97425f31e6d0aeb56dd318492992f,0x52b4e51a9fa52d2a64a5779c295f3d81a7cae19297b567,0x148d97b80254ad7962459244828413a0bc69eef34c1d56cab84be7e3e0bb48153b23fadbdbf5478ca411fb68d46833d87d00d14a18534290cf0037ab23bbaac684817fdd4e146ce1a9f6d16eda8427935a1ab3f835e01d2edd6b865,0xe086c54a54284429d8ba52e811c06ac8444dc0f2a8e95f45739b1b7ad02fa9da18b89fe3569b345616b2554f,0x15b0ac55616f8e2912d54aaaa6d2882d446f837ad22a8391096504738f2748901abb76c58a3e45214642a30a6df3853bdb59d1b447d4ed0f2882b77f8efeacd1585a4bba0dba154f,0x56a3a4668f15b16fd5a0a3c1443290e9c1bd1642b4373974cd2edd84d52,0xe8e88a581b646a8391088d8b338f3d8e09cc2260dea020b4b5a24069edace8da23f42a9da2e]
def reason7 : Array Nat := #[0x2d0eb2096e5426a12,0x34cb4e63234b72c8ad1f914b48b0acbb7a31474a37a8082d116b994c855b1958e792c8551435f18e93c18a98f7f62c8854c29dfa0f9e7cb68aaabd867c286452b25b40,0x25b6ab80f25f42a12d1d0de96a3a4668f15b1f8f47828865208a5b4674e51a2d054a1856be30aa50a9853ddb5d33a2ab305ce6cdba2e,0x29520b49261faf94d,0x14e1407812638f59c40716e79507eb239d1bd4cda45a2211080da1c38e006eb0afa2904ba0343917fbe44095194bbaa0d9215c17c6f9c29df08f6dd1e913703d4afbb41ff4f1d766a3b653d618b0e0f7e53b288ff17e4553aabeee3a5ddcf348f54f,0x225cb42b6eeaa8c611ff0ff704b86829542c368f458ca1ddb5f3cf94aa7393e99d46d,0x152ebfd9f8ea687a951a2aad76b858c2c06c9b478483bf1dc6d73,0xbf1ca750aca345a21ecefe7c1691f9926b9d5c42e3c922c896413235fa05b6bb991dc75b9137c651d9f3cf9823d8a284301590a5125047ef9b77e5a1f693b48,0xc04cc2c468855652802d86b7eb654d12fc05bb6bba19cc258773e922ee837b06135d14baa66ca8d5308f2478,0x2d39a3c2d94b720debb7e47a916e1d85a2d72d15a49c36051b2a7952bba83869430b31c3c241dd0ce612c3b9f0cf77252ea99aa98479,0x1809985973994a00b61adfacce6caa3f99710b956d491df2a6897e02ddb708da48da46546a9837f,0x615976fc8f60b48fc28d6732d6a8a4ec3a45b87616c288779c2d5d26b5cb4569270d9913ca9f0146ea02f859154a161b478483ba30cfa37,0x72208fca455db32977547fd61729790b76746072129c061713fc6a9d85b,0x391023f0a3c512b7e47e692acf10b8c2e531616f0a76746072129b4b7e6d54aeab85b,0x1d222d71ca548723f606d91af98,0x17d0e91ae5c47eda319ee9430ba33c559093647a12dd55217367885c3a945fe2fba5e42de14f76d7e83ba2d0eeb5,0x70395527a22b072662e267359f30da3e663a31958d6f947232f6ab1f58e22cb8de177b45848557ab0b938,0x17cd82f8610e537ea0fc415412a7ce94e98c251b85e6d330c9858ad1d8c765f4556fe42ef682fc6aaf60d689746e741b756a9e141,0xb94c81ac9da6795b0a550bd4a5d6518c251b85e3e61b7651eda66191c9f5a40e338f2b1ce376fe350e176fd2da2d975af3b40,0x1a399572c62ca955887d2970a9b1f43f19bada34ca8259072ee0408110cdf48fa3b190f5a17cce6b358fa5f0953cac137f0b0cd6a2c2d98500f0bba9f1ff61295a077f3b9f04cdc8a4b9ffe9254a0,0x17edd68e11b956caa8fc55bd81f723234e8b43284885156176fd2a9f607ad167fdbbb5a0780dc04aba3a0ecff54f,0x1d25975c8ce5d4,0x47d082d413a0a8d6e321004c305c739411714302eb395619965555ad95772339134986c922cd155a890bbda0953367b9457e33b9cf47734c1352edbab475,0x59ea5d7bad5cb5bf4b6fd26d9d07ae33618605301d8ef32ae430b2822e2860655b2aae4685dd68367ade97e35903807771,0x283041be8d1068912ca83e307ac332,0x12ac41e5fa2487722a9e09288ed19aa012188a6e537bd1f0dc3287ec9182187956baa655703ee4f72338e28a4e376a1c2ef47a44da9e92759d1457d279ff749d094a3b70199cd585aba691db9db12,0x3c078608f5ab44335a682995ce559671ce505fa3758723126c850ce717895b0aa30c5861c2fe17d0bb77e559acdb771,0x121e39f1874c398079ec5b36cb2657b307425777,0x14e8656ad1ba5127b5de4ad2fb9cac9229f6c2bd7dabecc76377862461be890e691c0e942b4a3be7cce561f3e57878cbb7dbe14d2,0x769ea4366cd6b0a16f06537d574a78d15cac94c1dfa3687538ecb69dc083000dfc6f4375cadb44c549b4d6cb8e35df95a877b3bd5d7ceb974a207e8f4e2a6f5ba24f5e43c7412c756381ae58dac6a1905783f8b6b846195878cbc25be14d76f2364e9ada52,0x2c1660eb070d449e64f228892fb55b260431d9b37797dcb1230dee55bbe6d4069977bcac7026eeef9f,0x5712bad66cae34d056905112606ab64c0bbcbbd85feeb96f5ba24f5e43c7412c71636b1a86556b32b395dbbed6c2b5f778ad70bf45f10c986395e0fe2dae1186561e32edfd2932974255ad,0x2a1c283ec2e09c1e3541353ad2383f01b3549525b51700b556af0596,0x17e9150ad24a91acabab4a5a9aeba161c4b605910ebc332b62e01,0xb54b6a2850a6e18db6a55b3700ad4aefcb79,0xa0c87389ae41820f8f944b27e91509f99a563e41899bce955c202a4743ba55ba1164569058aa6ec3384bd0cdada14cdfa0237,0xd378a80a91a54c139948f76ba016683d2ccd0ed076599658d,0x15b0ad1219e52ea4743408050cb2c7b60ed275b3adab561aaa596,0x1c3896cad2977f4ca94b0ffa7dc,0x20d820307921a30d2865e95eb6cd58,0x15085a593c69f7e056966f0173d41f222dbce588d2c1008b1ed83b49d3896774e1b4ab8070e4881a2c9fd4c70cbf,0x619d0cca4e875cb22d5254261daa86b445b404fc6e70d38694352a9b781067d391ab14520470dbf0ead4e69fd1470e9873adab7246d2368,0x2bc65ed141a18c5427e9af2b8175b2adc1501523595,0x15022149bc27d149e963178fa0f51a278d421740ba8e114b321fa,0x74b4de7cb056ceb7461db4caf870f1c0b7008029a8a003,0xb79cf902b8297435cb19a5cd2dc3604bd0d67aa32fe8f67e133c87cc3ad0d5a72d534a57781c3cd2c9ab945204c8dc811c36f09de1d5a9cd3fc3a554af055b5a7032e06d2368,0x9259a395bc77d268ee845910ebd6c76a75b8c123806b6d783,0x5af377e5bced517df49d13d98db4ba591,0x1259e1e92ab840d0ed5cd3e8be2a73163127a1c45f7d6f61b7b55a56380597f578,0x527b9600e22fbf4bd0dc5f4c3687390cbdaad54b0f238f01f380ab6a952,0x92ceb6ee2cc3d9f4560f5c0adfd6f9b6c2796d6a556caea92,0x47395734fa436ea82f236a1511887eb7331b2d4b0fb87a5f153992ab6575452dcab8458c2c55df8c4d0de201432cb1f87cad9d2b2aa4d49adab72597f578,0x1cb0379dc550dfc3f167071a0a2073024a1baefc6f456cdc02961,0xe092b7c9a34c3a654fe27dc,0xb39a15f46b0ed56c5e395b5cb0e9670fe391,0x53285886bcda774bec073eada7181d0e2870da45c04e01,0x1a35b8b19d0505445b79cb114e3592910b6ad87e2ce0e361c769fa2c9256d3d59e870121e196efc49855e69c94d71b784d1a9dafbb48d54b100dc9,0x15e32f86d40bcae05d6cab70572,0x16c3b77a1bfa60,0x15c4aec927b9605c69a0b0ef0e613dde161cb5b33f0d54b0f3a61700d381970961,0x35bb2c5379dc550dfc3f0e361cef547a956f4fc2679872121d2610d9aa6de05df9579a72535e8a4d4ea28e1d30e6e01,0x159e0e586f4034,0x4638f3edabdd39450a811d2ba0d64ea92,0x23825cd2e21732f71cb12a09468a2c,0x74c747742bd2eae9d0eb64be9884bc128,0x2a2c5413d42f0f460309a128edc282,0xb329fa2535876332db66e8759409ee1dadeb6f12de4e550ea052352818b0e9dac25929c39638632b9597f49dab59d7b233576caf5d81f3d8816a852646c0237,0xaa09488cdda59950b4cba645943a15bd6ebe874de20a64fd3added3eb64382ae184b9d20db187770300e0d934b256d29caf9e6bf94ac798237,0xaa09d257890f19d6057052e5bd072c6fa37a,0xc3a96f4aeab4b3abda94a92,0x74c6deb42bb7896f3b2351a1caa1e2d4a878258df88c5762c2ca152c27b876e58e18d576da8b7395cb74d6a832fec9f578,0x6b30a9752884261d254268e14b567637a,0x2fd266533344cee8c296acb0a84b26b93ba15bd6ebe87994c9fa6a4f4b2b2018ccc690e6d6ecc3b699da7d6cab78efa0b7bab76b24601a504b9d20db16d843c92970efae28241a999651bc43a3102508c290d8046f0cba7235fed2f78abc156dad42369,0x1b33d719bc959cbc5d6c5ace09a6a85a86b0c80840b1ab402c61a,0x4661053d8dde3143d4a887aec84a3f5577595265d20e120486591bc95b17cf6822c9e37a,0x3967bc5d1df81b4baba7289e1eca975bf8722f1ab0676f3feca3f5570b33ad1d64d6704d3540120d4ca4eace0adeb37a271d787079668745e06967760adbba4aaf0e90a723791aff697531de09b9d4e0b50d1786d2366,0x1bbd32e4b80a3ed331d783e70f4c2943dc707968a68de2af04dc7,0x5994ce8b4ab32dd5e9bc,0xa21141c9e34faa27d1328a01d6699c8c0b61,0x969dbc2c84641b2793509874cb04101b2b5e3b82d596890fa7af843dbe0deb4e4da55eda52e237b399b9cce8,0x3727743b7add80b2c23004b9d24db3,0x1189a0cc7769c26a7a2808c04020f5bd8ad46e0441820e51134ea7ad43ef2d30fce0669a13bb5b47e13e7a9d252c,0x180d2d116aa37c4e5bfa68d6e92ab0c3f6d1745928eda7aeec63887c555c1215c4cb41488414f9aa7256c68e987378e3726d42366,0x1dad259076a952,0x30f20f99d79972120,0x8c6f6b4a36dfa28b4776a20,0x71063bb42ca1576b7b23880da908c044b1d284916f55b4741b86dad349d,0x918145a382596a280748b26c425a8d46aa34,0xb788e55b5c42bab374d43bb42c8e91041b5bac35124d5a01ab34c40dbd7102880252e1ff7601bd2dead2cea9a4e9db8ebda69bc865aa8bef53bc7e204a68f1c73f373ab8ed6965fd232d4a09320c8d80470237,0xd9f6f17b5e474de3902c01571255872d63b4d90ed77623499753b598764efc6f82245bd8d886f3b7929c4d631bab559a975ab,0x57e9a6105c35ca9ce74a,0x35c3a75a4d9c043820d282e406238f,0x383fa4f34f9fb8a23610325eb48eb76bcb004edd6aabc8e84710c442,0x2382ae1bd4565b79311ded828c076edafc4204bd5444abe0c220f106dac5345f3c961,0x35c66f2431b2ced67bc5a023105561ac31868b6e114a65a6ec2ce163,0x72cfb5bb54f036d50de4b5253b2ac3b61,0x1226bdb144f96dcb65dcf7eae08,0x244d7b6289f2db96c,0x1db15aa11b5477886ba0d1c68d6,0x14a7b89129896d00cf03900b866191687e21d4d9c43c42c2cb10a6f65952b7f4e7db1bc16b6eec07595e51c36e046b93530e940c4,0x46456acb2321876c8f6d49962232df795766e58d6e54edb2a570087e0d2,0x1b3eed954d4fdca2fbd4d1c832978fd124032f4ddaf38929d945ecb5d2309da720,0x36a9b56bd71e78a6852ee5c5e65a6ec44d724edcd60,0x6d59b64259a8cf2e588b7b6e2287555a9bcab7752c7112c444445010f1e0d2b9f877c35873ee9be221a614afb67843edf16c9dabab940d2,0x2f321d43a4ab9378921fe9c0fdf113,0x349e69f6c554689637ee35e57de27b3b75aaa9dbb54,0x1b563ddc64413a7b192cd6c24607a8b81c750f50d392cb6f27795cb969c4fe8965a305e60edc6361416d7e22a23b3b32589f6f5ae12fd513061114887a52e2131050690dfc39f4d8b573e79b9cd8c,0x620e961,0x146c6d91edb655c4512cd6c24601d556a6f2a963889622222388c,0x118bbcc950ea7b5452084762ea9a24b88ab937894b19fbc45e76415c44612cf79988bd733118dc5,0x1b5669cc9667f44b2a52e212f77c4528b48c045d1d504e6b53972d38d370edc6361416d9a23280878f1388386d896bc36008783be1ac35fd688b592780e0965ab19595445a20b104dae873e9df4eea4e87ccebc183c8c95c8a804f97e45549aa0383bc13c70550dcf151b738580dcc6e55381b7b499,0x37974b1b8118d26a2,0x35cd52793b149b95cb4724a5538a8f,0x93b1a38c1327daa1c9eea8653dc4732e231702b3ccac7443f0d2d72dd9a32319069d1ac172c88da79ad315bc7648e45c0579988bd731fa7569ad956d82d4236,0x178995c96715c0,0x118b3ccb4e95c9,0x29874cc91b9a389a864de9d711ac292ba2cb6b90c2860b3070c265ac,0x246e5180e15f26d1c2ba2cb4adeb2c58caca94557878900e0b2c45a56f0b77623f4f07e9d5a6b78fbe7ad56c9d015a673d56d9b62d9c,0x148b245cb8010ec48308d252a9c53daa1c9f2c1427913bc3d4a6418bd570641a74b96446d3cd698bccc485a355bc7df61bf2e6eb9db44475fa788fad93afb11cea7d2f56bb4a511a882c413819b67aa90e0ef054e0,0x187eb9fab8e4cc,0x23b57cd8dddaadb4e,0xda89d52c07c4326e076a3b2,0x2ce8b4ad1add809c9,0x57f6bff8843038884957db4c4929e0952,0x28885af5a89d521598926d6102d79a18ca2469e0f9e5a22d56b5637c,0x29f5237d6ddb669e3504b27ab488832d3eda93509874cc8eb311bb5673bc49df8446d7ad373a9d2957,0xa37092a9c722130397f6c07a668c676d6889442041f2d2ebb4e2de45eda3a2,0x2e22b4a141601bc0e8928c55eb8f32275d735cee9ba26c2986255b6d894b7af6d31284b5c48dbc579b25485ca1f3b6c7b2703e913588a2ce9dc22559e16dc4881110feae265a29c94f0a3a61cde38dc9]
def reason8 : Array Nat := #[0x379c2d5b215906c9c5021691b5e38d2d0b6693fa9e34fae99f4e4c4d,0x14faa78d4028821c6bda070ba79db753510f687e3b818ded38fb865cc4b2d194f0237de749a55ce73fb13ed60d9a,0x2315c14258df89b002d225958c979e53269bac76770bce5e65eb512dbceb425f73a7a2691345b2d88fc48b9ff0df559d2813332e8f996d7b66a2570cb0e7d6b68e8f9e,0x252e86bb2e61b14e5c3ce9eca5625e,0x2ab77525ac5780ab657514b8fbea65d3e61221ad12fae8538a9c36ae700b741aa5556,0x466178ccbaa3a699a85e429d9b14cb45e8982aaa1cad676ae02681323727c353ce9e4de4ad9b56012008ebcfb805bced52aab16246d2366,0x30df71561f871b0e7d87bd49284088898bdb5bcf7a1b591f872f1892cbbe5d85474f1a6bd6cef155b5,0x1259a380644aa0872e1ef4c0f76acaa8d2e80599db7d3350a766c410d1e803ce2e4b3e9f92b87daa4544cb61f8934a10222262f6d782e9f6f42cbfb591f872f18922c765df2ed979a78ed56f155b5,0x601d4f615e121b122ffb24bb4fca5ca10d3fc015d59b59c38833c39efa965cbe9e8a867fb1e573ddf0d0977b16bdab2390a7adace266f056f3b53963c58ecbbde82f03a7acbcb65e9e4df0a6bda5e8e95b5,0x6ef4070a68b2e4b80a3ed331d791616b4,0x50bc814cbaec236e08a9b5b68d6cd96b15e029968bc3cc89ac4d1d35892cbb37929a378a76ed381acf6b5,0x5123893a6951eeb560c7,0x6b56ebe4488ec5d4ecb93af44deb98d87,0x1c4ab7ac37b13889b44d197e7e1c495e828e9552,0x164e5e996a5c105bd5a68a1046086594baa7212f0e7bea5972fa7d405521a13a7a6e2de91b2eedba3c3b61dace8f6f8536b6e34746e736bda8e366,0x355ca25396f0514ea7ad44b54c9a6eb1db9e6f4efebbcdbf1291cccc1323a2d97f79ec4ade95d595d12438ec782208889d36ba273134cbb57328e8dce,0x57e90e5246bd4e8ce9428013d506d6f83a48ba8ed6e7d000f98baf5256e29ce5ec59113b6c3bfb28f67e12c807e163d4f4cb4365af514d7b48d549c02cb8,0x1557e122f425965a4d1ecb234aa8034008ae47e158f5eade14d3f29514345917aaa7961d1c02368,0x94a2f589b8ac0964406d769,0x3a81a515eb0a489b7ac0e490378036,0xa8c99b77402cd6dced6e7cf313afbeb7b13f242c4f99a3b7277e0fc9c02deca3cb61cf8ebee,0x50a09985f05370c68cdba3e68d8906f52a30042cb524e27f6596ecb45727d5539ab84b282c6162aefd5d38a053a30d039f1b880b7280f9aa7c5749c03a82,0x259ab4828c99b7b73cbe120ded36b73e7989db0e4853e3bfb17df7ae24a05670655d2700a50a9afa82b5965e163cb1c,0x36b96f39415980c04d425a7cfea7758a0e21b0d14f98a153e08d8132e09022227acae89e5750a3765989dde06f50dec6a761d2aa4e01,0x6b83007387401981d8687d487096fd454cadd3d6d66fecaac36be2875d428d93a6f54d96bd4535f4aedcf,0x5c2b47e557a053091b70cbf3a6ab425727846dd1bc8d93,0x5ffeec36da551ab81a08,0x275e1c21f845b71458a345116934aa803517b2f650d1645eaaaafb71aa93b769c16b5,0x118cea18eb9137c4c5aea97461866da3197df477b442724e95544cbfbaf8e9d105246ea1474cf9ddb93a0dbd8d87,0x1d43a058e9472a,0x1d43be0902cec1cc045269225c7,0x274e28ba31aba23198a553ea28a3ab74d51dca0c2ac3ae9d730681f40705286290ec589bedd6f217a9a701435b24d87,0x6afea2522388c992cc4364ae989bd65bbc8eb0e188422e222a722f60d3e,0xd8d68efb6b30816dc218b288a662696437883909342b96465dbb3f72d78eaa753b7ace5471c,0x173bb4f97deb28,0xb9f49938991d16daced86108a758d6d7b6baa3bda213705288a6d510e424d0dbbdd82d78eaaa4cba9ef20deb,0x314c7e13e69b62eb6c4e1d03136deb6bcd3a57de25f,0x4edb6aa156bae890a740,0x355ca2554dcc205a4,0x162065f08b0f6661c30f4b589e64f228b08b4f505923d3ef2ad60a304549892b2a590de20ae4fbac3790f22a3150db411954c94722468ec42a314f7da6272b5c25fbd757169b0deb6d2b64da99546,0x14e2eddf1377b046353497de9a8,0x59b747c241be68ed96aa,0x2cda22c3d99ea15d5625ac91e9f7956b051822a55a621e45576d189c13e4551d2f6bdb5d261d32c5280e9939e2a74e824a123711c1518a7d715bd6d4caa3452e9b1a82,0x9359f655be0ccbaeed287f1,0x2957a52c4a9cfa4d66072fed80e4ca,0x69d179224a26e9b4043c4e2c5622aedebdb4c4a1bc50f9db63e7b81f44fa44948930a9714b925aeb11459d3b9f84226112acf45581111478a26606cb37aaae66275b98dc9,0x1bd7ba65738b885cb6d3628c8a979a5de5d4432fbc63856bad006dbd6de5bae539bd8bb594c6e8f6f26de1a8f545,0x96757fabfc7dc8e31d8d479,0x12d4da30266e8fd441392ef315b7d9b75ca735ce624569b6a0ec3c48e272b5cdec12fb6b9b32d93,0x9151ec09ce,0x3b7ba24b87ee585a9a4045774dfb507895348ad0b41,0x175c3fadf89a0ebcf1491d134f48af117df92debc4f3a5f514577b5d364f5124e7,0x12363d692976be7b469e76dcc4fad36a2d809559,0x35d65bac020ebe0d70ce90f22c115f8ae37af13d88624a6a32ba3982c4b4569b331598a26606f555cc,0xd5ed0c293459fa45924831006eacb467a0bf59326b6b2e540a61b2b0a7ab25c42393d266b7ab4b3aa693aa34a541d78d5ba69c4fe5aa89e67b668d396baef4db5fb93ab8ed3265fd2336f8360,0x14d4a486cbcf2caec37b16fe958a63d95087e3545fa62829cfb63b3d25aed817ac33e80daed2f05adbbaa45bba6973eb93dae4cbf,0x49876c14ceb9629befd27e45265df5a8d,0x533f4c4a61add2c9f578,0x1262da4ad838a2,0x6b7b165600ea3ab7e99fb3d1f46af11668b237b09744b20c0afce9ce20d86339f6b6d4fd,0x39843e3b74d35a8d9cc1ace0964b37,0xa4e52854f0600a4e8fa267c,0x5246cb9d199776d62bb24d66610fa1a8f63945a6e943fb6bad1187eb16825bbf334ad8a3b615168ba6811259e9ecd8a25e0df459c61c0cf0e7d3629dd569a6792e4301940727b935ba14fd,0x294b4ac2ed492cb762213ec92ab654adfe2829ce9a9490ed8ecf4f0573eb93eb6f4b9a4ea45923467e33e17b45bd578d4819d0ce40d1a7f06f8ceccbf,0x534b4c4a61bce70b5578,0x9316d24d1cdbea64f52316c2592fceb7d5b6,0xd7357644b25d656e8bba91848b248d3589a2,0x4964d1c262a64cf67a554c3c5b9b921a3,0x5247a332eedac57649accc21f42f0a3f58b7edf597316925bbf301e8f38a7fe95b1477b2c9fa044967a7b3629a544bd16dd4908269dd569782b935ba14fda3da034cf21f3,0x1259374cf8e2efbd9bbed95949977d3489a3ed21c50b4685b316a3e3459f671487a27c5c1be16ae169d381ae4180,0x2b488b62d15f52e5c34aa58ef691718b5a05b6fc1588b1c58b6cf552782b93db9d4e0,0x1259b0231135bfadf6a4cedc9a84d2d9e9b5b578,0x161cbefa9a7a8dadf931496f6924c9ea462e64b25f9d6fab6c180,0xea5523e4d97ad97b78269a2608622487e0301faafd069ab2db3d3d735284edd49a8829506db356d5e1cb8047022a5952c6035bda45d31415beae989e5b935cb0dc36d9b5b884,0x9fbeca95c0,0x2c9660f30598464b97e8ea597de6dac5251adcb0dec4ceadca9da43f,0x5e9eb24dbfdedaf25177,0x148b2479840c97ad255ed0cc711a783004db78a4,0xbd3d698c4db625ed97dee48ad2adc933b17960b308896a2ea8bc330aeee25ed9ce28f0fa2e9609daf460e9d9,0x2b2d58cc5e2f640dc188236519c8ea78ba3bd19e8d073b3774dacdd3,0x82e860e030,0xafa62f4bf3,0x18bca6756e579160b309751c440,0x56c9a727a7ed8132f46045ed408db6610dafc5fa2f84bc8bdc319bba25e,0x1a2fbd3cedcc01d472d31688b644cfa65d13a89c44cbcccbbf7b5db039deb7ebe98bfa6b49744b20c0c5f62f9176aed286e9e15c27b8117ab534a8c9d8c48220e616eed2c4d4b4ff34ab2fc5bccb9ab4a6b2cf4debae9b71db7b499,0x711666e6f3d3756e75c0,0x979f120c1f66ec5e2a00f2172556cdf4f8a2,0x1725624183e3f25d3b3774cba64add1a08cdc0cea6ec60b51f5ccab4e289b63a9719f99c96556bd,0x6f6a5e760e39288795b3,0x15c69774648e6a5c4ae9e308dd360b30ac9651834d103d1f695aea78628923291848b248d35825f,0x74c8c8364ddb169bab85,0x2c3a61cbef9c983f277d6a34965186262a64f4aa9878c2c5f2302fd3a8312cc5a8f0dd2f46022c55cca729180038f4c00ee5bdbbb4ff34ab2fead3505ae9d410546dc76c292c06ae180,0x1060867d23a91648c979f11630a0183ce1afe8bca81178aa816c6d3f5ed230efb47cf51229f671434a99ac4bf1756f3d74e2e51626f653baf14dce,0x72d2ea9b52240714b5b47a6d230a58487,0xb012d73b54c5339f5ae4be9d4c12e0962180,0xb3299d0ccb22ca3f0ce97b48c53e79b10121,0x5808c9ed4b53c314ce77b6292e0962180,0x36a272c1415203a7ea63c6322f95d3ae5c62e3130f94dbd3c36d9c0fdc069dcfc3776,0xedf9ea4f39c53a5730bb5a14b1edd6f6f4d2,0xe5fdcb8bf426869c1b6d4e7,0xb164cd74f488f576dbcf5c0,0x6f7154079c5afad8d4484b19c50d2a25f,0xdafab5d6c879c5ee2a816c6bdde600d574cb4e15aea32317c8c862a091a96bcc2946ce24db78c7d74e31db81aea596631118d6f656d313b5b6,0x148b2492af6865d1620e8690a244d6a61d334498238047e200fc823028b6d2cebb65652a0a7a9c7c9dd5e1d72df00ca65aad7ef1c73f3739b055c74a5a55da656a51b00c146078a9,0x3539462daa46a881cd4c8109cc2950b6525b6b7f97f75f0c52f28deca7f539ce940c3,0x13f7d700966743,0x53cc6a2c45a79145a4b33f7d3ab2c46958ba4656bb0decb5700746ae162,0x2ecd7a6d70125c932,0x2e7d1ac3c7868e81a,0x1a57704d22c91fbbe0d3545c2d08c79365eb69a26086226b7e9874cd15c89f2fc87ae6a509dba9351052a0edc6adabc397008e0450215771b278a0adf37ad2c6db64b289e5b5b4c7,0x234dbdec6453a54d40869a8b117b83dc156a4ae4f136eea58cd2a25f8ccd77232f4c78cb37ae329193db3e275d86dceadb0c16d937bc,0x28ab355b36f1545058ca22a9e823277616dd6c72ec1,0xdef6323b831a53d43704b2abc415c9e26dec6eeb64d2c6695,0x280172cdafab5d6c8b47ee0c906f521a53d43704dddbdde600d574cb4e15ae83a64e78ce463c8caf5cc546616bb9a9a27086de337b81cc0d9663354e4a6956d2aa4ec3a700c06f78004,0x6d44e5e282a406bb97be8c6465e312deb893661936f68bb4f5dda33b7bc8c9573313adc9,0x1257b420a22daaab93c17536f01,0x5c94bfd5fe3ee47e4ef6,0x2beb38a097f672bea7da365db8ad08,0xafa9f68beb4af98246876cd8c85b212c76782468b22343a9b8d0467f82870ea6bdb31b26487,0x168a95ba3435a8d4dbee4d4179c2723a3f312e55b5f3eccaf0f13b1d51234df7a7a75256c1aa304cc4468b30fb84e0a37b1b5cd93,0x6bacfa8ab50390c360181a1b95753c0236021f458038a3a6792cc95fa9d68ed760a2470e6f6377c6a34d16d53c168f0f0275336bed73a9c,0xbe9f53f4f7a2a1de8cda12caac56cf6cc3f5,0xa621ebc98a3b85a71810b4fc3ede76f4ec4fb62392634b4d1a829449b555cb,0x76dd7a7627db1234b181d45db230fa7ef8d353468e84b878e5415b9c180,0x36bea2418c5bbf0c67b46a2ed90963,0x31a7181256c95f4618d44692346460bbdd76090e351bbc1c39b5f19eae28bf85fb5ddcc545861975ad,0x382c6aae2af540ab55660da9d61002bd5b550b2ad8f2819f6db1a26d28f9f69a7f5de8d4c08aaaf5d21edda99a8e368,0x2ce7cc5bac28d6eaf]
def reason9 : Array Nat := #[0x1a3c3a73480e99,0x7545aa070a205312997e8d6590b266d350fc3a8e8fcf831b5c6aeb42f07c4bb644fa61c7bc6b61e28d1aacc71475bb345ecc6946a352fc6aabea87318edddc2e0a68976b5,0x348f800c0012beefc3edb6352b569158d3e75c02958,0x11c6400695700040fd1e9c5b8aca261f417de942be0361eaacb1e,0x9c45b678ad5f79f435485037ce2c6a35f4e8d51c6bad9f98fa78393dbb57c1,0x1673e2ba9f6feca35bec5ea54e6a30169165058cbbf574e3616d1ac9d3e1be1790be1353b4af44b,0x3a4b302119cc02816bcd1710632891a785686b5637b,0x2cca673940dd82ccb76046c80a6de2d52c6ae26e088a783c15d06d87,0x5f65990754d19ce22db3,0x941d4069e385658d8b7376f69f39df324775a65bdaf82b1b4be1db445d95dec57d3c1bb5991,0x372e2dc94502145b6,0x24827fe3af08783a2,0x8ec76f6eaa26439f636f1b6a24b88c2078aca261db4e1c10c8daee1ef86a69dbb5b46d9f993dc35725bb4dcc4b2b6aa896963,0x3a3f64516e69969c8222086841c22d1163af089189bb4ea7bb328c94d3101141917c5235bd69b4baa38dc6a9e36bc158da5416d5faa6b68e63770d991,0xedfc9a88c3bc8baec752e92c56d408db5aa4,0x1081c6d9ff8de12d20432d5448275e53b73163a2,0x1aae54ddc475c9,0x29f122dd8db7122812d5ee2382c5a82d237863783b17551321cfb1bb281c6e8fea70e8dcacaa9f046b7ad252e370ec36f5d51ad5faa6534eddada36cfcc9ee19bb5991,0x14f8916d92e25780fee24b57b88e0b3f709ca7f5aa06a9dd9a7f06da46f6a8daa6af05ae1ad71ab04446b6d9d5de8d4d4229e1991,0x15bc400f5505045ec0ba3162df0281431acb8fa8782af883e2a726a953dd79f466a2a0730b316d2,0xc32597ecb916e186c00f8b2d1e28af71450a783702332c37a8dfc56eab0d55aa40b8b55456476abaf54dee8fa85684237cf091b73b7ddb955d2b614eb82f7b1d50d36b6e211e08e5a846d16b5,0xe2c7716d13ad46a24c365be,0x716365c7bb3359992cd7515e9063822a422b3b0dfd8c9c64c5e9b12ad3b5a93a12da690843e21ed114deb8e0456d689021aac14bb55456476aa9bc75034a0973a3dbb16cc11d366a37cf0976fbb72aba56c29d705ef62df0a6d0f6c7194d108f5a8722802a,0x1d516a81c28814c4a65fa3591aa55aab306d5b7a5a22d6dffeefda2f14b84dd8b32818aa1a3d1c2dbc947f554ed56ec06b5b4223ad08366637c538e0bb65aaafaa11f9663024011c08d5a846d36b5,0x53f89e3802b2e5f51a4966533328a81e82cc656dbe55a76f80e3b0557c84483af6d661c46d786fb53848a,0x347d1f93805638589,0xbdda019a9f5a95daa0117a6d2096f597f895b69a422ab17917425416d98052,0x30c965c8b722b71be2b60b8e3534ee,0x379c1c65344b56c85641b2714085a46d79685b349fd,0xa628b5626466633299c4df286326213a1b03,0x6390c4d,0x238c7b4535110487b43f1dc0c6f69c7dc32e6394a01d55919a392c4f8e3e56ad18fbd1c08691cfd5a673cc71a38ade78e2125f5195a7a7b122b305c118e1b6ba37cf1875015d89e9c18,0x2b458021591deab492cb0dd5d71a0e6beea7b6031cb387470db5f1be6ebdf2a3535cc,0x6040fb3b58471a38915bad3d42c92e7f96f853da9e150a6d13668914489,0x921abc2cd0d3fa7d97c6bd1c16165751582a6f40ec69a34ab4e012addfedd813d36a9e0a514b973c09d7b6b36d7b64037da9c,0x593ab54bb5125cfdefeb8e6c7160117a6be5d3d9bd843c1d8e2d29a2e886dc36b88aa118,0x245baf0b3413e3b8961fb0e18785abd53c6f1d1edacd4414509c64d3b973ef54c84e8ccbb65b11ee7fb58473dd87b8ca82b61639d1cd8e66a33305c11387470db716cc6cd46fa3535cc,0x1ade9458eda67a,0x3641233c6b1a1c67b33c5da46a481cd4cb97f15964228fd89e3a318ead09f4ef6f1b3252052ebbeeb24b2defabbbb8dcc76637330fc6a6c14044130c6783bc1770b7c1,0x6f7798b7e15f129d26daaeca2f0ce9487a7dbd7e9126ac,0x2d0d69db438d36699,0x593ab54b4545f29ee5fba7a3e69cb24827a90cfdca5c168ea19a6a817bbc56124196d44c8e9ba2315096bcc2d416ba6d858e936eb5597cdbe6577771b98eaef666309edf26f85359df8e4d6e6371daff44b,0x166534d1cb2ccb72c45f2d7c6666d29355eb76c4c5ae5d23ab6c7730574db0b1d2d56531ebba2f98e815b3331c19,0x68f069baa034798c0c5662ddeed419aab2333389be598b34cdaaaf88ebb,0x4d52ffd2f19454bc16c63f7deeebb28c5cc4b964a064c88dd257c98efb42729fd6d3b55973b93572e71d718abd71cc38a8cc2d77232eec3c54c759bd71d2d566e06bba2f9000c74331c2f1cc9e66309f4efa6b3731b8f44b,0x575acd9bbcd6b2b74682340038ebacb7865ee56771795d,0x496acb4d44897ce2972b689d6a0ebe680aeb2df72251d98d02606b615afbbc144ce1d6cc8ec62ddd675c5b6a6e39e0e56477ff06af92d87,0xad15f4eb493afb2ff53f4f72fd897cbf55585a919a6d98b445aea5d867faad,0x160eb05a308cd980581dad38c064bedb368f0fbdb623926b4a34c0d2064e3b6de78ed5deeb59b8a02557632ba351bbc47613158b7ccd3aceb8b6d4dc73c27835c18,0x63b6cbd,0x68a868068b3431a26b7166beaa096acb465747752fb6cd64c1591f222a4240d431cf34f738b6c072251dc5862c34cd4de78ed4681d4cdb83875b323b18b7759db5298b1d07893c2716d7c9,0x1c4830759b300ba3c3ef4d4410db4e30192fae55ad66e2aef84632310d31d895a673d39e6f4f9888ef56a78291d8d816669d676d4a62c743835c18,0x593b4f75aa19b4cd4de78d23aceed57cc29712cf166d1e176477eab0497ae7bbe1deaeb815192002b0ea66ec36e1b5c23adc7bacb71cdda8d4ee2db2f4f2,0x399ab91db35950d1ebceeab89a5b90b6262d4cca3f20c986563c11dfdc78bee3a1777,0x29623475df0694e8fd5793b71664e3269b47af3baae2696e41cff6b0bd3a5bf1531e18efdb1dcc15e07562036f7fb8f7590beb71b7c9,0x1ab9a7a95fb751427e115972f8755ee9a87d45866b50f829e550ed8c37f2f9f4746ad94b8a54419,0x2bee574b2fe88c572,0x21492c2379a3c9785cbfbe1ee917cf,0x503cde6549d1e91179697c5598e952dfce0dd164fc2638,0x807b0fc38fc5c38b94c75e3ac15b5b56145e1ef5b563c57c0,0x113dc7963cda607c3dd21b0fc1b,0x5087a2357dd98d08c62d,0x35d566d2ba4a08ae8,0xa030c4ed87b6b2a5b562584,0x6eff1e98f55ae95d2de68f5e2e4adc4351f8d9ee3d15448f395ca3cd1e37e456ddf154997c382c9f09b18ac137f35617cf,0x556eea4db7aad95d452e3ed298efa3a7c,0x148b2480a0ebdbac7aaeefa34aeaf2aaf4da775a,0xa45a95d5e5493941cd9c8a55c0d27557a6d3baca28b1743094d259623dc3351858295c8cabbb6bb7c41df4d1,0x172c5e24a5cada184a69130e98d569aad63dee468f103bdb26524106431a94d578,0xaa7ca5ad1cb6c2f68a84fd3c3c3866d335b2dbea69352230972b47c37223351858295c8d8bb077b64ca0d0c6,0x1d2d56e9d48be1c5f61e1c336c2d5962f63e2335723048b1794ee,0xab6b03f696e0538f2970a9f2963c768ae7e136f47c87d40a38f6b91abc996aa7294aca5599b,0x5060834495a0dc7d492a,0x1c41bca47d485faf317b752b1f41910025c1b7d24522de96a549d36da2b8da7759b4d5a59cb1c1c722eacf0f950edc903bed4caa05489500a62fc86b4d5e3336237,0x168e150ad25ab44d20c25cac52d54fa61d31c3ea05699623ead6c8f6b7229e76d90a903bed4d4ecaca94ab336175,0x28605a96ad4680a2c54129ee3eafa9af317b752a92d799d78dbcf7aca541b6cda66ad65ca2ba9828bbc2f19623c54d1b5fb739ad34ec65f921c6c00ac,0x51548b98f12a584f67d16c3a2b4da76c2,0x2f3754207c97c55e8a811b6d6a55e78fc6ad70eca7b8fae2f29dccb9,0x2a9f296b74d75cdeb53daa59764a58dca56eb7266526d8c7e47d51f76af1a563ed1eca8700b23c4152a68a955ef4de66f157a597e487,0x1056357cd3065a016478a9c3694b4ab78afa7595,0x1665b6cd994ce62e60c895b652eaccab4952d898485ece914890fb5cc7eefa4b3bd2c14b1e3b44f47dd15f1806de8fd3799bc51f38f66acf0f950ea88d6d2bd34ec2b614d090e237,0x121c2b9b46bb6f46cd9f76ca80840c0b20838345cc1df411758a7b366adac875d03ed55847bce44b6bd1e6fa8d6e,0x2bc65f0da81794e19b4cd6cb17c33932c075eb717838febe12ba1590c3b62f2fa8d6e,0x9089a39b53d5a03cdcad5b8a6554e5e14ed0bc1c7f5efaa9053dc7fb7223e172262f2fa8fb2,0x8c1f1706856d8b2e57debb2add07e9d49590b616ac8cb61e40df05d2a251ff6c3e2ee8f34ee,0x4842a90b6c5b5c7c2fb2079b961b27694a739f72d2af1d,0x2ac8211d6dea79c0a71e0f8772b4b8549a356bd488518e2424f121740b9c8054d68fea65618df08f6d7a26676d174593f09e3aeec63890047b1c896d7a3cd386fa95e9,0x1da9b473568422079b95ab71b91730de0d5203e11ef0c3860e0f004b391383afb2,0x5088e11ae8210d0c2d7fa45258756e8f0,0x6bcce11ae8543b56e8ee8f15345e577be,0x28d0708233d1e2010a802092ce833b902805c68b20473892ceb6ee6f5b9d274da6cb9736a059c9ee0d031ac1c0c4061ae010fefab6da014c78af80164,0x3b946f5b9b6b717839035b6a9b23dc1a8c80c4f2dc86cbdb669a55bed52b6d9b5b595,0x37ab531d78ccd77d6a68b79de0aa6a,0xae37726b895d92a58ca4db165cc7e23c4d87,0x2f3754207cb4b6fa7e0f667952c6525a9579e4123337226ad70ed7d1,0xb7adc694ddd1b1b16db43dc9053bf2a1d5e2,0xe30618cbefa6109ecfa26d3,0x571bb935c4aeb882ee5665cc831b0f6c2,0xa3675714ac21c61eb106be2b3ed370c6db52b1abcdf83d99ebec6e5e41abe99018fab33ee44e0eb59997ea8b,0x320613cb7229e350edcc1932bc5986,0x51c685a401bd0327988379bd6470c359abb1bccda8db9936d98d84f720f55052b30f4be2da93e7b33d9a0335b79cd8b6daa6c8f706a320e53dc82e9f52087c229f14fc65512fc81ddf8d7fbead789bcccbf,0xdb6a402e6f6f5b8db4b8fb1a870c1c1308ee8f1534ad284b15f9d39ed2af1d,0x179037ad21e809405221d1d4811443238edba4235645f647c2333,0x1719538f83f50e6f5a43edb55e2,0x26536d9de26424a9653daa40843afc44370807c23339099166bc7b9555aab4829e8fbaf13f09e3adcea74a43cfe36b9,0x2ce69093eca8d6fb1a9e2f92bd1467dcbc8524277b24809164fe3211d52bf09f3cf6d7a253a7701a4fa2ce300eeba4e31c4841bcc02c6f1480a3f91ec6e453c6daf6decc7d34597144b,0x1901d3ea4115958ff94a82b2494e117085f654efa739490558506282883218d44b,0xc7f5f08aaaac86e68ae4f0a531df45b9d45e,0x1369530517d5038ffe2fad858bbbe41e21adb8bd,0x12926a06c72f8247f6686bcb58f54252bcda48ad35de31117d6c5b5d48603798bbbe41e21adb8bd,0xaf4b2f99a2b6f9411f058787215640a2e8bec9fe2f9b0f6c20f206fb177552cc7b7a2f9dab2c5e80206386b4,0x28f347f14917ab58f8f137a218c8f72f5d7948d46d1,0x4b8f8ab18e399ebacb78,0x34c290da2f8a2e7cf66dd8e643921a90cb5046663070a2025a42e1bcd5cf089c88d87091578f7258c3a6c51e6fa944b,0x1bcf4821f88a6a,0x34c145caa58da4a84,0xd379948e562b92a8082ea8b,0x3a81db9563d6f3b2e90f92a91f79a1a56a17552ca7b910478b3187d06c39f1c7d833318386f012c094,0x5f644940ac39128ce64c910c78a9e0171782b798fa0d87,0x2aa02b93eab7363ec45dd408db57c523604cdf52be1ccf579e4457d1,0x48d4e3ab6117550226c5,0x4babb9c408b9c330122490dc78a18c1bc,0x2e42adcab959b7b73cbe1055f0041779c5640f9ea9645cd3083e83c2912a9ee4402ac911df647d999fdceb79b8a2d96e10e27f3197c1,0x36da363945cc99226911ee778a2d96e10b7c6b5b7c1,0x6baabe02353cdd6e5c1d66d105c82af38,0x35d566d2dc890a4837220ccde408094051b64bc35d991445f23215e85b8db6dbd64a369c489c559223246ee778a34f2e12e30f13f7ce,0x908372a8fe46aece290fc27487dae784c40547eb6391f850522cb30289f457c601b7a45397be115ea2bc77d6b6f663dbd17ce,0x7562de67c12031c5bc157c5598eb05c1b]
def reason10 : Array Nat := #[0x38b91f8234d19c8e2487c8464578637ceb8f03b58ad281be7384cf6d235bd0f701a4fc601dd749d6ce294946b73cdc86cbdea2dafc19,0x2507565e55f498459155c8b17b754971fe2aca067db91536343baa63c5e140618ca6a,0x69954fa9169a1ca2d22c915c6d0fa02f71773768a52f1c6d9b5c715baa43c60bc2455508a6bc319e0b7c1,0x941d597957b1b07e7738e3f2e462ac638e67281c8ba9a122dd26116455722c915578f72584fa77d359e0b44b,0x1a614305e7100a5622ad55a1c2032a379a45ee39dce0f6edb95ec7381f5037250391753ea45b22b6dd14a4a35b9e6ebd3cc40f6d97e356b5e0b44b,0x1d25978ca285e0c525f5edb8e442411052f88fb1a9ce09ebd17dc6bc937abcf23091648aca53b9e6ebd742dafc19,0xd971f50be20f8a9caaba0a0058b985968530173af62a9230e067ae0334c52ed5e5f7b576976338df769e2d7fe12d6b52e0980,0x74b6fa8d5eab1483ace266533328cc1e8720ee7efbce390ea074a4635e46f9569eb5a41a,0xc8c99836e50f3b900a759a80f238fea917de0e948c78515ad,0x2be2ab52af74d452a1f548d0610e55077c8cdf5154905684c17019a62976af2fbdabbbeed3c6daf5ad,0x54c6fa9dcfdf7a4635e3af115b1db945e,0x2cd7d5462c741abde53929b94e85275bc141246b236aa4ee7f69b7de71cdf778515ad,0x11f0ab208460f3730b95581d5c12b670a47ba30e18382b82a809691baad557abe2aa4adf734dabcb709f47353abb6d7df778517c0,0x2cdacd133259a565c5e9946647041572aadc5b9e56ce148f769952377d455256fb9a6b70e6a5b5f231cd5d3cedb37c0,0x2cd0664b37c830e555e89454d094cf2975f1e04166b56b2b132aebdf233b4785e32398d030e58774660d83905c7f7e0d5e5b873538c671f38e5b5e19c6cc87c2fbb9a76bff095be17c0,0x14cbaefdbf058f1c0291744a9bfa4496f0b6f57056a2ee59fecf267c147079153d4c3a63d5b0bbd2be48eaad1851,0x4b25ac0d5fb172c6651c7e7b3259a723b7ca57bf18f58c6f82aed504453,0x4a38cf867933fd6fc37b513156e474a4655e3d84702b84d12e5b4b7996c,0x56fc3c87a16b0518ad88,0x539437b5bf1471f9e55a66e33259a723d5af3d82f6123e5b1b315652e8ebb748f2090fa9bcfdba2aed5f2a59d7c735a550cd6544df4555eb16e462cfd57c09039f7584da76c5d7c06d208a,0xd9411bc4a67e7631df2f67e702b7c12cda3e,0x77424789203e55edb48930bd8f5e5a31e7048ebc6a014ebf0c8febdf62d1c53e95c060971b83e16be36e7c646462cfdac2,0x2f3dc1ed13e8ee75b2dd038abaf92774ed2aa4839aec64c8eaad0df0,0x2991dd1261d34038e701302d98abf2d98afed807bf87bd8f71c8b8cab31490add38c877e59f9be0d72,0x3bf181611e12bd451,0x2c6123c3e2f032cc5594e4ba4898c7b3f55d85fe0c075ab7c0612306,0xee86ce04a6d1c3f89ca72457e73e7a93b44f10aa6e691275b35519f335d513ab25f8ecfd4bdbf0b7c2d0d4bc,0xe32de629046fc2829772cff67933e0a3835fa9eaefd77aa83a59eb1132b84cb73e6c2ad00a1,0x2fc3b19aee4ab6ae1205eb146132478245dc2b4758eab59976cd1822187bdb6bed9adc645f8eabee51a5eb7c1bc0da7,0x13685992eb3b311ec3deecf34b671d51eccf94aa9240f71c8ae38a2ac9185ff243aa966b71939b0ab43ad5be0fc677e362ebe144b,0x1225b17a8b0bbd59daa08a11bf2,0xe4a13a24607b0942167637a4e5dec247d74cafbb538a3a3c8,0x8cb72509d141aa0c106c9c2,0x232dd925618c2e5b7,0x2ad9926330cac123a7d237cc798210,0xa8e5484c92d038ded6fd24bb77527a47d24e2303d86ddae12bb7492abfeb63662d2cf362f94c28d13dd376e855d57cb254dfcaaf608afcd7e5afdd45abf40ef03857e6adb7946e25f929fd6eb,0x3ba24c8e32b0fec0f5fdb00c7b192774ed2aa49efceb74bf2336523ab77d5b4722e036f9b5cabf0238,0x56c09d1b76a26f43983d6619580516f97b740de0b1a93459f6e8c8f02697765f86919250affdba5f919b2a8b03bc0e15f9c66b7ce9fd6eb,0x29091dc6446bee5055deab2975f4b9b00164801c003,0x74d18724e49414eae37f,0x19290155508998,0x37e8c67f0a949caca3e2ec41bc347b4295f9e4a89874c92b7d6fea974a9e5364a7601ba636215043730bda6fb6b23a9,0xab29e7c74cd3461c8639a863ada2c2b0c75730b8dfc0725bd2db84553194ab92ad80758d7e95416e9115e3a9,0xd80939763d4320de86938d028edfa9d2376e92b5aeee98d88,0x29bc282aef5594baf,0x7854a4eb00dfa319eaca3e2ec41bc2852afa2a11aa547b,0x14c449629734b52c900da4b3601,0x4638f3edabee964a6aca5421d6d16074c1bdc96ac03ac1,0x1b77334dd22a395210deeedd49e462aa0a4b636b7c1b24b40e3a65bf2abc4d7257d6352ce95e7ce39a95f2fd95fe7d4df99702abaaf915eebf77eb457dad2ddee83bf26e9add6369,0xddfd323751cd7d2e153f5ffa58be27194dfc6ad8fa8b0c419,0x1d63c95c637a86,0x5067ac918dd6624bcf3d41820f9e61586dd2a72d2663a5c681475f9c75baebdfb64b925ddd4bea6fcd7e5afdeea2d779b3ba66e9f5916eb,0x20a892d57c952d4b31b4bd4c6d54d0532ba6afd347b1c19d6d63cb1d,0x1c68ed5cc2e5b7,0x14508c6cb86a82929da8f856d88,0xa2a918aa8292dd7c91576884ddc98950893b3add75ef1fac1bc857dd26948c,0x231bdad27777e89d1,0x7756859a5d6e964c9ac9acc498dc36b7e4999180248b7b55789ae4bfc2c92e2c6a4c16f192e95f059d5feb03581570d5195c0d8137519b3741ee9f5916eb,0x2a6378614b155da7c,0xeb1e4b23697a9eb1afd347b4581d6d5088af,0x1422d80a4c884342c01775935ffdd59814b740e2aebe6d06d35989338daa4cce9d23004b9d2cb485a3ad164caab1b78c9769c32512be0b3abfd7e666f54637519b3bf26b229d96eb,0xe32de5a906507b30f45883c1a8300ea6a5632b0131a474c025fdb02d98b56d23c09acd6c145752b711be631e4df26e45fd98a,0x324aa5cd7bccfd62d4ea3f91f53822cda958e4755faaffd5b5b8652b,0x76796f25423a768f667ca5549aabed8c7b5fd81a97a360,0x2a89208394c4eece11ec300d7f6c0b54a828efa78bf54894f9520a8d53dc9adc8c3e1722b8de4d2cc2affb316bedba9cd9150ca6b51bb5f850b367755741b711be74feafc0d80470237,0x2933727acec6049d1affee8ebed6bfb01854abf2460091ba0dbe6d724b652306c14bc,0x2309500278d40489d44ca29121e901c690cd64b124add23ea736b516741aebeb46a8271bb7b1b86b3bc52d385b1166f,0xaf2f85aaf5b00af1b19ea023e2a695e73ac4c260c25e70de619ca2e91736f2,0x38d2487a293839ac7937492ab46b3bb37c9bf1a8cdecdad45addee83d6537b1b878a5a70b62152d9b6,0x1937aa11c77a39a289d5dba56e65e214b24e0a96a449f38d559b1c6a5f9aa397ebb5fdbbdb1ca82d656e9abf0360,0x414c30b937c999f097ee45ddbc9508e9d5a4d2aa4e2a963e766c71997ebb77eb2b74d5f8,0xd171224834706a2916775f542fa0c106f7d3affdfbde714b172bf072b31272722eace4db4e19365b01091268ab4e6c7103606b0437cec0a52b29510646c1249aa96356a2cefc6c5d3f5ad34ec,0x17b6dbb6480478df8be5463ce081c5380b28a3ca59a57bf18f564aafdbcf60b836,0x53ad9b7aeb3e948ffb094586886fcf66493a37e0f696e7147632375955fb9aeb0b084a8c,0x1a65bdb64805b7a4f3cfc63da171c5380d2c17370bc9299f2f53fd9933164e8f9e7cc57beac836cd65c9d59e36e714763219d4ceb6dfd9f9d6aea521f39f6ac4df0b2392207ba3b3,0x774367025368e1fc4e53922e35a93b5ef33e66baa27564b3f52f5be1b05,0x1a50acd1bf160945c2a38f68a8c,0x17cbecc88648d7bb22cd2fdef3970759d066e30d055eb2e4f1a4da2a8be64ef2766789edf752cea675b6feb18ea573437c1bd2fc6244121c7bb273b05158ea2c43e73eb6231af44b,0x2aca75657c86d4369,0x2e5b5016b106163096fe829815a65793d2ebedebba47d4e824260b81d405521a2eef775339569d951a295942385d9a83e295e9ded89fa903b8dd1edae93ce6e2a2d4fe,0x13d715f2474becb1bbc47813675,0x9c3ca30bcc4cc596ad403666ff2f1579abb2add11c8b338772c88dede103a02da147086c2c9cdd541857e56b781b7b35982087723afaa72e90a3d38a9b621d7adc3c29970ef62be15e85ed23a6dcb6aac195f0,0x775ea4955f3d8aa44cdc5af3d82ddb570d905d2c0d30195b4a9b4ae05547e768a33785715b9d5e85b727dc18e0bd66f44f74deebb37727baa96feaa33bad2bdd7eca8751bb346b3424011a73ed3f86d3929,0x3856762d75efc255438fc9f9f9d8d8c6ad46eadad72,0xdbb91b4f6f51ca92557cf62d900cc2f189bd,0x3967bc5d1df81b4babf8ca0159cbb6dd86146bf4b6928ebf39d654b1748b849a9b831c179471f3ab73abd53b167166fba80b6c2c011a,0x1d83a627240f3446c599c66032fbc6217af3ef545555fba8f6853bf387d25034b3121bc6e9d8d58dd68e3725402a,0x6503bad090442df3ca7b54c0d59f3bba37971475da4eb2b5465ace4408f941379041127fb095fcd4d57500a90872fe560b2a1dbdef294fe,0xa03872caaf404206c28af7b6f4259103e38fc5c3cb4aa8f0ca3d0079c5d8d9b362aa9553582532d988b0b283b095fce8bd27b6e35be29fd4ec,0x159bb5d4aa844a,0xeb00b25abf,0x188605916704b159b8deee769959433f39f3ce040512a49f298cd4c3a6715103af7528e29c05b19048aa295082db,0x650da1e4c3bf7df3c58dbb938a166f44f,0xdbb5ed88e8dfae86dc089634ac531c963288b2bca1df3a479b383188f5cc5ccdff0c307af94b0970bc6dd9bec66d64b37a366,0x3aceb00a8e8b361fbafd2b0d56aad11b63d54aa64a0,0x147012c5dd83220bd29ae5154cd7b6bbbc710f58a39523f2408b242b624e8f6853d10df9c3ee1f494482c06dc09b1b30552508fcebf82a38f6f27d65c6ed2aa5bb3dd955b71aea9c,0xddfd342851b9ea100710eec,0xd2adeda8d8b2ae481166322408202102ef2a429df3698e17f258ca32e82de27aa61006d9acb945bd61e6347bbf387d25132847e766f0f6f9c0b0a6ed5b72dab6d55832adb8d7,0xa6dd808bb7a5cd604b24036,0x8c650ab4b8544b01118d9c14e29d446f4375947301f14d89aa2eea496762116c92fbf36c7c50de544b53144f,0x11b88591814bfb947255729a366,0x2a8a8861139d069cb106a727515888,0x4e9985510936497ff447,0x68b5b6247051dc645786bf8ca469b2052c4385925258dc16de702a322b8ce115c6a36e0406255bca3b6bbd67d3f953c2cb,0xbaa2df2a8ad684a4e520a9e947b7b3389284bf9e70df3ca81741d3f9aa566f,0xdfa8962955a288760b2458d,0x3a1f8871139d06322d0db6213969c6,0x68b5b624705618645537355006ac05296ae8d36487f887949123f1b82dbce054645719c22b8d46dc080c4ab79476d77acfa7f12c45982cb,0x31240ac389c6a929275fdbe4576dd294bca56caf294947b7b251b6b81b305531b960fb0b670df3cefc6c403269fb44f,0x140638aedf369b1c7ee612c24b1a30a572b7b298b2bca5251f4d7ce26370f9d7f3ce187bb1b54fd,0x24b1b563db736f1371912087127a223ef25735a238f0b26edab7b490b5b9d6c03e62c0fa4a669af9c4c6e1f3ac1f616ce1dfd2c194fd,0x4aa8fce4d72592e7a83b1cb203901081b796261d323ba2b35be11dde3d81eb3deeadbab01ee558b195925,0xd7d2970a8bd11e97d80f4471c696717de7c5aa20f787b8583a6bca6f194dfc94d4a133787cece06ecf7654fd,0x3b9a750d522ac2152,0x2c0a1c7eeddf535c15d99599f5154aa2a181cb2f63cae897f502d4d938737b3598ee375ee715d4d6b36d7ca72fe76156e35be1df95f0,0x346553eb7f738d29e94eba3e5397f3b0ae3577654fe,0x1add3861765785adcabbad403334490fb75a44b02470b27375506781b7b0d0ade8772533e8a267217fbae6a72e90a3239b5b635b878532e1dec57c2bd0bda4755f0,0x54c74f9a8a559118b6a9a2f6d8462998a,0x140c37a1ef68084078c610b08dfacd8d173078b855510dd5537eedcd3cf9e7b67345d530a9206d0316590de198d9950d3b14d545e,0x133f5b99fb55fa729e72a8c3594b38318b37fc30ce4e7230b9677ce3e6e2df5c2fc66ba0dae544f,0xbf3d992cde775a808961572838ecdb26dad3951ca837702f9ce3e357396d72,0x99fabf56e65dbb01314ce7d6d90c013924b04e126debed49e4631c41bd8befcdb06f2a25a98,0x36fb481a81576d4b933f57e8a38f9dd48205abb03546052fed7fe1bf33b99cf4954c7c6e92c45972a56f614744112a418cca89331c31a9ad9dc0039c7a8ce70adf4f9e782ba0dc9f9bd,0xeb4468ae1e4ad19cedf39cd4ce9f175a12a695270c45fd9c7cdc5be9f3d9bd,0x2042730db292db5d821f8d525258dd16533171bc0c3bde4a9e54adec9520c66544998e18d9dc003bb96e2087a4f7519ce1672ef299bd,0x24b16e91f1534b57279cedf9ea55cdaded30b5a72a86f64a929897f63e74a82cef29fdda63573974fd,0xa36486efcee13b83481767c0040d2df3dab854fdb6177ac5c7ca52e7775612ab6b94e994094752e37f1b63571090d5003ae26,0x1bb1a28d66f7d3]
def reason11 : Array Nat := #[0xe8cab3767419dd6692aa4b121bcaadf3ba30b38394f800c623d7317337f85f95570c1f30f94b0970beadba4771bd3f9a8944f,0x2aef579d8055e0e430fdd7e93f49e35040c35e745532163bb07b83d6,0x5dd84a06b7a2ed14d85ebe9a9ef4172ad,0xd8d50b0d66,0x140a8cee94906b1f2a9ae8e43dc957bbbd010812195bca11d08dfacd8c414229e350141c5dd6955c6e95c0aa84b121b8b2a55cf847bdd8c3678f42ddde4dade06d031607dc3e92ac954ca89f9d9bc6629ede54129fdd7371043d27baa95466c2f5fbb7beb35b118d7,0xde1517d4c21ef532abd8063,0x38d247f301176f5a35421b42562a7b545b01cf8a1bcaa2584a9654d7cdb511c7bd6dc,0x1468b84519e8f1008d401049674,0x5086f2b4223846f7dab74770cee5660171a2c8109637ea737205ab5ee4470690fc2c9bb6b6d19300532b27cf58600c92b1a6bcac1c9ed43954ca8ac247ce9505fd6c2d7f2b05dbdef295f0,0x959a474fa8d402ecea94e40aa452cb6cc6841ef53291254d7771d51db5f4fd,0x51ea5dcb7e2ebedebad4505bbe69fed1868bd4694044b0d4ea04501b7bfa9ad9de56b29d77bb7b1dc6e8f7364ad254129fdda66e33974fe,0x28d9af54abc86f2abe193d03571b9be0f52cb1c17dca6e5fddaf2e32a230f78666094,0xa169006f40bcb23aea045e4bebd48999edef6f5b5fd1c759bac88fb467759a,0x69c6b25be61b62bb28bb95c3fc95b7a315d463742fe4b124a90dc597c320ac6351c9ae37b0cdb6f72ed7fdde0b6aaa56172bac8e9c88e3115f56d9b7ad43,0x54f72ab7a02a11e6f50236c5b165732b77e354e71a8e37c705b6efb8d7971954a1aff4edb7f5bf5c6344b,0x154fee6c7d48bb6b4d408db1a58296121e574fce2303f1aff0e38c7038caa5187ca76e739c6344b,0x166dd394f5c99d79c672b280c9a0e2849dd354fb09637af5ac66f6f38345affad5a610c0f5a613d,0xc65c648f4017f8011178d7f,0x420c69faee301288f54421fe9c330d69f36c22b8d55bbda43d13e5794c439a8bf85f94c595deb5dbd78e2b7fe73dcfb44b,0x172bdbe533bad0,0x2c8730e54a5751601bfcb36d3f47ae4cebce16508c4,0x1698bf9697267e669b6cb5b18cb4331a197de69c4d41b62bb32c0d4b90fd66f6bd258cafedeba39a678c092b64b000e80706af46195f513d3312bca9ad310e6a31317f0bf31c92bb26e11835aedeb6f43612a4a2dbb7fe73f1c744b,0x14c4274869b5a9a8b81329fef39bde82ec60ef38,0x345c69806bd85cc1660d1a76bf45eae09ddf069af5c275bf3a8d6e5ea58b9752c6fc226bbec9ebc571c3d9a712cae74b6053a434bb98a449b6115dbbe96126b29882fe95dd7712be19ac4639ddbd74ed0c9dc005b7552b0bd49f39f4e0,0x172bdbe533ac486e912ed86899fa6792c4303461961d3128b72bbad3586b7799cf,0x5659793cc3b5831cb6c59623f1aff4e776f753b6dfd9d0,0x14b0825658294b95f4b145f12bb,0x29d12302194682861,0x24605966211074830418a4192038cb963a83d986b621a42d38a7eb4d5a22d40d2f6f5c52d7fde9b5f6b5fd80dcfcd82ae3b4c926948cb815bd06c12c6a9a8bf85f12bb26e54aae03bbf2ba950c98d9d0,0x1b7e2ea13f56cd66f1a059bb4e5ae592c2ae4fc4131ba2af3ce8972deee1c66deb06580cdbcf2b693e15ec98d23aaac0bfdd70dae,0xdb20bcb6c647b6b512ce963,0x51ec5e660db0598436f5d6a282df797b54fd3955a30d17a8d6728038357a30cb2ab534ff72dd771f76fb66cbbed37819d1ddc38c4878193964cb21bd78e62bd8b54af38e1,0xa4c090f2cb17c38ceab15793388bfdd719a83d736665915286c2cadaff6d7f,0x2c32b0d702499843c0c9cb32596d9996437bb1cd7fb,0xa5549619ba91d0bef728ef9,0x1b7b3ef2a5ae4b68892c12abad9ad2cb3a474302cb137aea594a5,0x4a38ececdd3b30618e5c967d6e1e32f13a79881de1c57c966b7baa4b23a,0xdfdef088512ce4b41bd1525,0x1b2b2900b78375de0d27a29ccd36d93a1aff8b28,0x759cac37a928ecb5bc33c72cb4a5a0cde1216ec0ae02cb,0x12c5ef0aa52bc41bb9ef0e88241,0xc5537823192e15416a4ab28,0xeb39586f5251d96b78678e596ab01d9b965a1d0333d9932d3ce937bdbd75cb95b0ae2c2f5272b8d498ae02cb,0x58ccc7e603cb558cee866f5ac9e56cb28,0x15e1d491330850e1a6f0cc672d7bc04b5affa3a2ae5cad9572e7d,0x15e1a6610a14dc319bfbb4be38d968d493868a8a7a951801d4fdc96837a1671adb6f3d496d914462bdef13085ada,0x32d5603a61d34c76a6f09dac7312d86d50e8ab972d996a0e365a3720593de2158eab556daa3f084a85540596c73816409c8dc46cc02da975ffa56c7b7b056f131c7704,0x158e1d46d90b1a59b92c5e2cde75834adaff744e,0x14c4271696a375de0b01d8fdad8a4f2318e20dec6f3afbaa4b720b7e90fdcfad79,0x17f070cae84bc3d18aea2a48850e1a3cbde59adb6026f0efee21696e5c8087f2dbb7a92c00b23bb00e8d5d2ab2da4a96748add52abfe1ededff51b7ad3c6dcfb704,0x471eaaa01502565bb5f11b905f6d7152e6b602912c84dcbff5ffdb092b6de2b71e896961,0x14010c8ad5948b430e5c12ce965a454b7a5b69c396d0ec42b2f520995f19fb96b8ce9465df3cf6da7dd350ea2612b643775d9b5050aa54b160d2b62bdef1300144e,0x118ccb733a45c26f5cadb134d79,0x963690f8e7d6db0131cabef10b4b82e4043f96fa52e5bdbc23dbef15cfb693,0x691afff58e1d46d9196f766b6d2b8011a970d4baff97fb77f39f69c0d7e,0x2845712dab5eb884379629a14baa64,0x462ea87acababaa6ee21b7c9da9ba44eb9718ea9e65b6d88be23310e1a5ddb39ddc039749714b435af7ffc73549c4004fc91d6f1a9c1801,0x36ac7b6e22b4e64b13f9a59755e3aa1c104e565ab2cbc9e61eff54d430969c77878e8,0xa3391c832978fd124032f4dace6d949d6ed2daf38929d8aa2535517b2d748c38f846e5c9986972a0223315f16a80e0c3a2ec3daee942b4a3be0c9cb8a5a17feb80dbfadfb9d3,0xaaedec0a4551cdbb808ade1a44985c034ddd,0x9866996f6066eba56c7a8571d4e98e8efbaf5274b9dbc472c66f57e9b64b5e63f6b61d0cb50b740dff509b5c09039fae052e69685ff814f7ff6c286e256c2daaa957c952d4b32bde6c378d801,0x2619a65bd82c7a857c68b375d2a3a946251df75ea4e7a6b34dd5148c1b4d4b9bd6de23965ffc2a552c5a84adac02b5e,0x289ee15f0b34396f49730da6a5c4dca950c6cb841276f5b64f77f9d0,0x1e15a2791328a009b918165972797570b06d32e86b4dbd31d24dcbff364f77f9d0,0x1974dba0250b283b56d707492eb7a6d2306d32e8a72b9fb6f98e9bff06e256c2dab0566c378d801,0x258bab7d4a5788a853abef2f794132de4d1810bdadcc744bb38a16a5e1ad4aaff960acd65499ba544b,0xa1413319d4976d5bd48aabbaf96f2b792a3951dd180b5a8b142f5d475b98e89765bd78a0d5bdbe106786afc65e1d491d1adeebfe582aa2d44b,0x12c5dc1757ecdb669b26b5ac2839773e7b797bcade4d1810bdadc31989fc4f92eca72f1433ab6a5e1ad4ab86e2dab0566b2a4d44b,0x1b643fae38b2d0744f0deff77cb,0x4b5361b6322594b492d0bfdde71b5e95f,0xa6222ba98a309301288f1175af2d116c43824ada52e5e3b8c977dff71cdbc016ad4624744607db365df695a978db785bbb448,0xa4295aafbc479a3d0b7ba3c7ba581556aac0275299062f55c19060a2b932f27db623f780c32e1c4bc1ad6eac6cccbbe5a14f66f65ffc7638e216a95e49f9526,0x352b60bb0c88787ae,0x18a35ec5d4d2f38e2cbbea5dc37,0x2a39522dbd547a5bfc59345ddaeabbaf90da5d4ce8fa8d3715b30da2ae3dc0ade985297ae6a25e9b8c6cccbbea5cdeea82e398af7516,0x1add96286eaeb9adc6f3378523a,0xdbd9f795b8688935df754f37870665e15bccb0d58eb77923a,0x2d11295ac165ef6f677ccbe2b70f19a283c4e9e6f0ede637ba56d23a,0xd3a17df8c17bdef3f3afbcede6d9cede5643,0x16f43b94d0cdb2,0x25c4a50be52abd8df,0x2a93a54bca5bcc85dde8a43efb76ddcebef425f72f97cddfbd17c149,0x1c7560095e441679c5871c877e85f06b770c56f2,0xa9ed51641672baa11c761d8,0x73b2f291f802c90bdbd1487df6edbb9d7de84bfe89f2fe7d915c2b9b2fd6f44bf2c5f4760e884d25f52f9cec5c1866602a,0x3adec01a9ee0d68e67798bbb3b5bce7a15bcac86f1b6f657b00c2e71,0x1e1cbfc1dcadec,0x66048d3c31530abd8063,0x17376012d07adf7ca58626074760e8cc065f27b7,0x32fbe1cdb149624ae,0x1982254a600d7e,0x1b0ebe099ba6b5,0x1b0eb9c19ba6c6e10379a60e6d218e0024bad4c1c60cbf300a1f8de90f7c7ae333,0x1a611b4b7a88b82491ee787642877437b2da064c984052041eef32b6e76f8745169836b4a60b23a2163f19a9c0c45835ec884efc2b3ae01a9c6b232478a75bd4dd26e3b5fa9fed5dc00d1388541a3,0x8c1de700f420f9fca5f3bb795edd1e9f6f5f77e37adb0eb07a44d40b1d66aa,0xb79a60e8154042044638009,0xb90f1a6af266eaf2ef5acd1a979058828f38cee4c2df018053e81b203f161e213bc15b0e42a,0x41e841f7cdbce35c37dc6f5ac1f1d930c97e6f3f3b7806a706b828d1bd22150f7f38d6dc,0x511e6c8b1753d1f375eb6f63655de361e24992031dae44,0xba2af5695a95ef0f4900f3cd70b7ad60f8ec782defb87930e986852041eef32b692bb3b78079854c273bb675189044300d4e0d70512e89c1a3,0x244298037acb841c597fed5a5f631973352c9cfb4c9,0x160daf5b1def9c47f634ab1ebaead1d9bec128beb4ed50f3bc3f8c1002fa6001bce1315c4ada46b1636f42620de897e4be6474e4da64b5147ac333,0xbe52c31303cefda75600b011fc069a60d7d2a71f07e622f5a726d3275b4d45,0xd875ce0cdd3691b1864c5d6,0xbe075bbc271f130b3012bd6487a3fb3438ef7ce5796b1ebaead1d2bccb8d50cf0100e6274c1c60cbf07ac333,0xa2e33b94a17ca1248f73c3b2143ba31e19df98a15b73b6deb228b8cb87599213ecc4b5a53058be35d9aeb30f91d10b1f8d4a5213bf0aceb8066e9371dafd4ff6aeb51700242a,0xd2a71c0a58c78aa2c82cf38794ee671d6633,0x8712618d87,0x15f0bfbc828f38234bcdea045e2b0f115704f7d7af45866fb8deb98bebf700f31697e67769654c9a2590ab3c2333,0x47e1802bfc234eec8f7e42d0c91e81619cd018a5bbcd876bfa9ed51dada45c6e671d78e8,0x9b699bb52fd7ee2babb28b82492ea974f619cd019b1bced873646b7db2aef114070ea6339dd2403bf3185704,0x9872e0bc39e19b36e9ca4b02575c8de70efc6f5b61ea058eb,0x169b3f29f1e96573a51e28998182f19788bc18a4c763c16d8c963072a57e98e4ae7e3e01e6362fb98d4c6262b17c6bb0499aea347987e776ceb8e3d4a6e175c144b,0xd2a57c18f2e16be2552042168ddc21df6573ce6bb941e6e5771d87630083e13ddcbe6964d7f,0xd3a17dcf7b20fef3696cf37,0x345c7a421c5c1b7db436a1d2bebc3fe1f5b7483ef9bbf7cc788d643198ebc6f3b1875a649f16b801a3,14338,94466809,98185977,98308857,15310,98702073,98743033,82948857,83604217,83776249,83686137,92721913]
def reason12 : Array Nat := #[94237433,73077497,13825,92697337,93885177,77910586,91738873,93270777,77492794,78344762,78049850,77050426,91771641,83399417,78475834,92648185,83464953,78434874,92680953,93836025,91722489,15280,78385722,77091386,77533754,78115386,78443066,78598714,0x5fdb2f9,82498297,93336313,93303545,73241337,73249529,0x57dcee5b0fd3a07f131d,0x55055435dee78d9a6ee5c7860801e60e5,0xa10f87e844b7dbd200c0324706f0f91c56dd26a907f7ab34f7cedfbe63d52f2b691ac86334eb17bc6f3b187571bb751afe42c6aed1d8f8a101,0x2caf99032c1f5e46b7c9d866e4f5e79a84c7ec5f476099cbe9f854c921635769d2101,0x8fc26417f8cecbca71c0a58058a17a9b87ce319cd471e39d8dc20f786cd6dc,0x5cdcdeb71adc16db5ae2,0x2f9b58d2c771e7301470b9a2f5c7c5,0x10d1cc6661cb28af3cd526834f8d6f124c8d63f0cf24d4defca7b5454bd1f8c21e10e05602658f47225326e082ab,0x177dd87da20d0d68dcc14988f1ba6792baae4f05bf4a64ecb07c5,0x12625b0533ae5764d6b5af0a5d121f8c92b974cf25b0602ae5326b82b9ace20db2b0feb3dbc6d74,0x2074aeccaf6a805e5b63097db6c963bda12ba6aef9ea7d8335bcf356a2dcd566a52f40829a9c55731c7e33c6f3cb806726b7269ff44b,0x8399dcae57,0x77ad9e62078988d2e2b89a0dc28b8dbbac6fd8b081ae53282cc47014e32be2bdb154cdbb28e94694cf62fa9811af3c9359a2961b6936e7271eb6388b2e376e93715afe76b6b0351733b4893681ae8d54366,0x344c98432eca0a5017bda99f5c74b671cef487be366,0x54fea7c7f1cbf0b9f61ea2961b6b1d70a2e36ee83ec5d8c78637dca79e1,0xd132628cbb28d1414a022079ae35d66b733d741b9ca9c01bb22ce784554148,0x1a311405d9ad9565c1a69ac0516,0x16f5cd75c64d799af4d6a68230b074eb9115b8c4838d4c33c93597668131ac39e77308c3843c0afcdf38df000d45a258d9a994094,0xae2574f9e86bd2e2cbb4325b864c82e178ae7ca7101cd14b1,0x6e4ccd834b67a5c8c335e039b48bad4a19b039a1c659df5f7aca0d3561e9a0b97c6160e9d72565a9d00fa72d29aea60493cf24d4df8d95410f7101633c1fa703582896029,0x69b3ae21a8baa101ae5d,0x14f4ccdd3c6fde63831958f0f98a56bcb08f44761a725a8a34287,0xa10d0c233cae5b93eb28844b7da404618f6c282b94c1d6ef39b1e7a883e0401e8710690ef9bd726f5ed815f601fa589dfd613766a559c9b693,0xa1ba6c6f9d436a1e02b36831a75a26d815ef35500dac5ae63,0x17b66cfe91f6f233f87d2b4370d9b2f10a6c9c41b09bb352ace4d,0x1d034cdd419ae5,0x66c6159b419ab0ac4f98a2799eb7b247a02410c450eef3731db01cc2da84ae90286160e8729d38007a95f,0x16134cdf0129e94f1a84ed3e3554335798d585ecdeccd78d438ef72fb7c9bd945c4809a58076de408314166d15a24ae39cab2ce61a7000f52be03f,0x163ab195fbafd27cb9469f3ab4ba4215d167144f,0x1413a0a1cc33674179202c4e67a9b561b069d689b16d539cc74e0,0xea666bc81c1a8bd4ab7a67aad0b7b2c3c51a280881e6d7c429b4cd9a6839ec4b15f32a604aeb84e3d78793619aff10ddfcdc1cf2b9369c1704,0x2a82aa1aef73c78f01f802a4116e53,0xd2b787f6fb7a40180648e0de1f238adba4d520fef566db31f7cebdb0a35b4c593d3e2c5f7c27c2526dce599da989aeb189071b85d4c269cdd44c4262ced46a7155cdb26b3c4378db985acc3dc187087815f9be726b8deb6cd7fa258f786cd99f,0x5f37bd76bd83b5cb4551249cc830173557e30878439c40722512c556029,0x5fbda0699bb09982cc2a7e96a4088233cae5b93eb28574ce6dc366d1341a43a6e8926040c7b56892b8e72debd1adcb15f601fa5892bf7cc2a892bae138f57e33bfb3caecd73eb937001704,0xd1eccfd6e65da4639ea59eadeadc366cbc429b85f3387936fcf65c2ea604aee20cdb9ba876a155cdb3886dc1cf2b9369c144b,0xef64d35540730b7869fe963,0x109911ae640f67c6f52250c95e635617b31deeb51a3b9f52db6c072fb5fe8b890134b00f1aae03f,0xeef9e838aa,0x2864099e3debedbbdde8a406bb8347d4d4dd2641613761e379cfad7f,0x166e9ab293cf41b0ebb0715474b,0x1b931ab377acd8281b97cd2d5dc509a78d3f8441d4d4dda6ea3079b9d84dd6ae7d,0x3aab99a3f7984cc166153f490dc86d43bd2b50c8133c7b910468e96db60271ebed77326ae7a9f64574ce68aaca0b377b0f1405d9b3729a0e7b064eec22b6946ae12fccb553b0e8d6ebbc6f37c840eeb57590c66bba0016a1eabc6080bc181db26f780049b89181f8cdc1b3ae38f001704,0x1748a98e64961f,0xbe0483f379de6e0175cd7b2213bc1714fab6a31ac7af578d917c65bf7099bb,0xb9028fcf84d731405eb0954d688c1c60d071a3dbb151758a7d5b590dd9b8d9,0x5084f240120d85d568487316d845f137b9bd4d04aa22c69bcd3b33773787e359d700144b,0x34c4262346d344c37258acb330e0f372bd33eae4e5daee3f1b7b55c8740f1128b6e31a9453b4326d856b9b5ca6f932699167b5b9344b,0x9394d554cb7b53d4331230879c6b852cb46034d587a68369dc545ee6f9b4c728d13573dd37daee3f1898e19b0cd6231cf0e77d6cd4a29da2116c9064db0ad736b94df29c144b,0x1c4c61c95098cf,0x713052c68daa117c05414d25960f8b37f72e8c2c14d4d09bcd395bd6e35b82e3cb85af89b843b69c763ea19c02b4cb22f87540c25caed800d4b6069d99d526670ba6fc17c9919422a11520772e7b5b9344b,0x1dea23875bd60945d67894f72780adbbf1cd1a4dd73b7c0f6f9efc7d124c7ba161,0x2f7c2093ce296cf37,0x2d7b1eba9cc81b33353729c2664f9bd6edd912218d2c0d2ee1bf0bdcdedaa11507543a278fc06740b3,0x143a21b50e2f481f83d1b19685f1990168631048075b94c012e0e6f835c1adaded471db7492641f,0x5771bdca9d52e4b8a31a732103554cdbb1ebb5ec89a3fec12be071738207b54e127078d62a7be51f0adf659fe676a626bac624e09edd4b2741eb148d6e3d71c36388b380c6c5b622e1d8fb,0xaf6b3e8cfe5dc54eb3e7bdbaaf63f047af6a6fb2cff26362d4ea0c233e5385722ce06bed7e372864b6af8e4622ceba73e39f0,0x2cfb2aebbcc1dbb3fd751ee49248b8,0x5f0655d67deba866dc07369175a983387c0287e301ae6872d3919bed4a159a1e96c88e44b79e7bf0739f50148f74584161,0xf1155626b9,0xf114d966c9415209d05a3e89c4e014da405818c0024bac1f8def157450d6321993dee9654b671cd15701dbdd,0x11f83f508160a907641207b2fa17cf6f6ec7c4690face2a983382a5964b5ca6e46b79ef75bda2c2,0x73e99f35ed33fb1f8f9b7ca563d7715a36fb2d36909b2faaf02f86119f29c5b9167119f69c33ad5d06e4622ceba6e1f621,0x6709383ba3be56fdf382defd2cb58ae38c06362db1170e6d3b5e8aba4e0,0x3ac0d9838eeabdbcf,0x34a159fb7da71b6099c152ca8abbdd,0x5c8ea6cb98255347d9f29c7946a71ce459c0be15f08f6ebd08358d4e404187834dedb5f6155ce32fc6e51c96b91b5d39f1df04e026fd710,0x1247df89752c6eaa1113889ad7acf1ecb19ef6202462ce33ea161,0x6dccfadd7691f04e97e26126779f3667e67bd882c58272d7612912a76d0,0x17c59469f3b92ed25252e7249b99c8cd0df479f799ee35897e1857b2e4c4071564aa77119d6b56372855f1cd1ae76f837bac8f5f6,0x4cf5bdedea35e89c0286,0xa0a0d46a0ac7f4d0d04e82fd21b7da659532d77b6f75cb44c,0x19c8cd0d3d69e34fc3e877fa4bfb90a5d56ab6857cad8f8cf539512c91e5de6dba9ca4e4e66afa37d167dc071564ab1dd4e72133dbf1f119ca14bdabe39a35cf80ecf8d67f3eb3801a985866fd710,0x11a7ce5668cc029a12fed81332c67737d35dedbd,0x2e51a9fdcdca344a4,0x33929a19c8f7b894baca12fc30b7214baad575d9398c6b58f8cf5397390ce5a7273357d1e7deac9563ba9ce4267b7e3aa77119ca14bdabe37c33e359fb10ce026fd44b,0xbe247b93252c1eb8ac3f6ea,0x14cc61ff048be0c7970a9ef049568d95cd7e838fb5bb8adbcf4673e70ff0b1770578ddc21df6de8ddbdc45dca5920d48fd9c02d9d,0x95cd35e43a997c41da3646d7ad380ec60e024cca61d3425a2,0x550ea7b54f5ab0b62d581c6ce709f4d1b275e5c462ef3219154ddc43b6d88b859265f88d995d7365ca4f168cef6965b5c8740f11087a19a75d5abdd7e8909cdd1ca9ed88e7541c406cdbe19954ca664d3259924c8e645508a696bc33db9d3,0x37f9643a6a0b5a5a6,0x1dbdd125c4372c9cf61fc92ad1b53895cc9dd39dd78bde072238d9ce29b94ed88d995b4677b5c4421e8669d756af75fa2427374f6c473aa0e20366df0ccaa653326992cc92647508a696bc33db9d3,0x16c04de47ee7866b4351e8bc96b9cfdb0e645552,0x55254b32a0bc6cf8acdb,0x73a8d1b4cc2f82742de7c79166cb2458b,0x3bcb2a0bc6ceaecdb,0x15941dac73139e74337add7e33e59ddaf73a8d1b9d1d7bcbfd9659d13ab86d5266a72dc154778ce7bc5c21db4369754118025ee916c006a5b038712d8b565ab59d526670ba7415f11b96f86653328993873e64810f9911422a11520d7836771ff9d3,0x57b59f467f2ee36619f3c7e08f5f03af2b855c4b632778aaf2a8ede349f741f11dbcb63f,0x81378911e9429d7d31723bd02f8179f082ee2aed8c9ef6f1b705e495be184dc7d3585bd2000,0x3656520ebb4b7970bb1631b84b644f4e6272adda45113b5f8aa8474d227599aae0dba28d085c0d9048a7cd4511613a59a2ccd8a760711e808e447c23d7c0aaaade363f9d36eb2ce357cc0837973e03dd,0x3be21d08139eda9a1c8d3d648ff8323dbe7bd0a6d616f4dacabe9978,0x5712bb8dee54ead0adbb5f853a1716592ab235ec89a36b09560975474877cad13e750474ac9558b88f647,0x231846e5335eda870436a1d5ecfbe3,0x73b23bd02f21610aa31879ee706754e1c1d4d5bef84e8ea9fb8152cda140b0852813d683af7a2c06ef3a97c23a96de28079d3d27dd6a7ffa4937c31f4de5]
def reason13 : Array Nat := #[0x1cfa67cd7b4cfec7e3e6df29af2a512ee2972b4db1f5c48b21660b97ba0f88f63f,0x14278fbd5f949031760359fd6202aed8c9ef766357b5ba9becab1ac152d88d2dfcb79e1371f42c2,0x9006759900,0x13970ee5c19bf30058cb32a2752229ba4d6b976a56baad55913457d24d0a67f57a99e8f28f46df69963b92e5eceee24bf1b5df44c74db84dbab710,0x6caca41d7696f2e1762c637096c89e9cc4e55224b7180faa14d1489d666ab836e8a3406cbab94ef1ecb4db1f4ebe75d55e08f58fc0573ad6fc11445842ab13f4eadde533dab33b95dc8ed3abe37d1b2adf06f7567ec439f9,0x167f3fa301a38d7acd880abaef30a6e0cc2c2f536fb1e96c89832ab15bcf3deded6ead558a522c2,0x666647a4be0e2df4381a7cab8092e09775b16bc97714b9a42104966944f2c9100e763563b79963db16400afbdc3b3e02c2,0x2b4d9a2ad116b0cb699a89c666156db13ba6dbe01316c437b9626453,0x1a3b96e301af3e18ee85dbec752,0xe035bec603402e51d12f64444b5a127693b3d2103811603779d93bb892625823c91d075c14c0a56f9275749f75ae041bdade56d3b69b7c19f9,0xecec8fe7a5a9920a4772731,0xeced053a431dc9cbdbeccfbd754ed8ab173f77755b7021567,0x1e229d50ea482e413cedf895bdea9f957450cef39da838116008d1c680be765be4cfb4eaf758e68e24b7977c19f9,0x53185b8c07cd1760f240bb98c7dc103b01c58541f439465a6d212c5344f9dc0ddc05f3b2df267da757a37e24bf18a539f9,0x72ea36b8f4be0f7c43a1027688b59970d,0x50a604de2447a5ac2102218d8cb0233ba9dcce91edaf4a782ec9b1af47a0dd8079bcf6b2479a3d4bb76d22c5800e733bbba706b5692002031607d03ac1d5,0x73b2dfc1f802c4b0a366a9cec9da9d4ce6b367edb299039ddcee45dd530a99bc6db92d47,0x17c1dc35ef7833dddd1eceb61f4,0x36ed7cc27330aa270,0x8cad1ce8ce46921c90da873,0x5ec58f75cf2e2172837e4b7235119c8e72260f1d8e1336998db0dedaac55612ad55baf65,0x8caf6499c19e04efd8cbbe52ba4ef9f9946b74952c5d22e12c17be5c40e51a2278a1df3a071c7b1438a199039deedd228db266bfd5146c8d431bb8dd86e93bc9dc954459e2c7a99bc6eb6cd47,0x369dcc83d4afd2de72c5eb55285556,0x1a97926df39a5a6f3af5983770a4ca6a1289e9bcb4f98cf4ba5b7b8900d9330088,0xde11e5f7f743ca1b50de59c020f1227877aecef02fae19904a27cf0a6834f8be1704ae1aefc6a75c45d4ae012c1e7f0112088,0xe405342851df30e850de86d43d3bcebc0f54aa6d1c82b4f52798bbf2ac47b7ab751eebe8590,0x1deb11f04c1286b165a157b570ab89687b7c4dbbcf40ff9af43a1437a1b50f370cc82554e78ae4fab137b2beedeb6b24f126839fc,0xb619b151371bf8344eb61d5,0x46328dc4672359ed8870436a1d5ecfbe3,0x35431de817a55ea8442ad8d73833c8d428e99f3a46b094ba0dc3744f,0x28db4672359ed98f7,0x1d7fd1de8926aa00d580a794deb1d102f46ea11aae5cf25c089637ee3ac9cfad4c1c00665f3d666b5e0565b3f44fd0a135413c493,0x2a3f622325983cc1699da8e6ddd49e8a73f729f0446118b256b48eb75f79daed55bdfb8588b1d78eba61c31048d644408eb9f538a742,0x8c550e1be3436a1d9e548dba66e9cef32f5a6a991adf27793bfd51829b876c319de4887b3cc15c4d06044fb44e4deb9eb96c37b6bdab7beeab752a721b4b4484db95b49d02c6,0x35435422154746e771de8c640b68c65f79dadac0de1c09985c0925bd08aa6329013cda7459142beeab9e58dee78cf9d758d13c95c088,0x8821b6a51a9e74f1e78cea59e0cee6a66dc7,0x23d5779ef980e6f36773ddd28f7713,0xad9ed14fdd632ef95f2ef67ac0ddcd1a88ce46e056728c57459c123075a146b44d7be7a0fcc77e5d57692d736f64f3e78d3c19dce7f6a674e0,0x16f3207a8f4f3057a33755f9663b755b587de84f,0x72ea36b,0x280c3141289173ab1,0x2846421cf48c5d8ef7c12bd1bcd3d4b754f4d4b0f5f,0x5ff6f9e6fde6802441bb,0x33d57c1de86d659dc2cb96403f0003,0x1c820da1bf99e0,0x19ebcf627ad8146a76416e2bbe728d588f1e2eddaabd381acb638,0x25747e62bf07de84fb366159ddd61ed1259ac7d2f847020408862ef3b31d608b0a3d71eb6045dcf56d9ecd2d9aa45909ec16349ca4acb8b1546c474e0,0xa8e5496cdd51d166d7977adc1551e8fa0628,0xb3757c34e65d3d490b1858b49ecf6f896cd1,0x5f34b1a80012099b0cc99ee1211ea5c4b28b6a4a8f36b22cb96405561f8,0x258826f0432d78de75d73079371489,0x4b103ff5eb13784fa63566ed4bd74e4842414f79837808221e41b04f70aa27da7f4ba5b8b8900d88073dd49c24f33fc96b2c1cf6b02894c4a69651b1d905b8a92b37ce2c69d2712e7334d2,0xbfa37ccef3e1d92933d216f7aa3acac3d54dcaa0dbb37cee8ab155ba7bef524b5cf6929894d2ca363b20b907cfe4e92aad399,0x77ad62cd7612912a636d0a83e857b59e86bd64192974877ca5c2ac7d712201cf808f827e779564aac4d956ba4f7e7b5905c83cce8ada2c1cff8b01b98dbd,0xa051c2d47e7c1cf4dea9b70cbf3a6c3f15a1dba06f228cedd28d0872aaf45eb5aebce7c3814e26588dbc94e0,0x12dadab52dc44c6384cda93c8c51d38df97293317d0ae2172ee935a5ad116b4a63,0xbac877405476a6fccb8800b195e545d873e3632b1a99b59a27745555d383cbb13ba6dc274e0,0x30e94ef2730ae8562,0x2c659e06f967caf97,0x2b511e3bd0874a8c5,0x166d4f8f345555b13b1958e25b92dc527a7cf4cb9f34efdc24a63761cf60a3444f143be771ed63e0e24f90a195a2d104f41f997559f15e35b0f14676ebb6e8bd6b51b2e4a5a863771bacf849cb7162a8e7fe9c0d47,0x2cdd3a5d99ac3af9c,0x1d43a058e9672b,0x5010816760a041bc4eb0281b362e4d3ea,0x13a7945918d5d118ccfae9f5a20e25038226ee9b6f6021dbd0d87,0x280b308daf1013aff,0x587cc386203346a5e4577b306a1ebc5addb539ec87a9c5,0x1a97e2b99ba74121e6c00b554809f70ddee184840ac4fb5f69539761d3edd1544838a8a009bc1276f5a8ef4cd9022dc0ea01c00d0aa34fb3825908043cfa1a873e1098ba6f5e971521a0aaee2d530b11d35e9c0d93,0x372677533633d391e774522dd6bae374dd26f8940e0,0xad6ad15336761bf98901ae5a264fc30d96899e83bf2ee4ea5da44fbf02b6259a0d4c2c474e0,0x2319bc318667d3a8546351dcb718aa1d35999d06dec28b0711b0f9e0,0x6a5e4c87553374e3a4ca,0x67da4de69f626a7e6721267d72dfb85747e65af2c06deb,0x12d6eda987ce7b61c3101649af1522116518a8c3,0x4c2345f7a87038752315,0x243d9fa9d059bacd1,0x4b54de18de6e2087aebc28192088aecd8664cfde9f17c2462cfda5c6fb4b22d120e2a28028b2318926484ce285627e93f2ae555bdb29be8e26ebd389953027467fdbd95b6,0x2d3e7ee39df32476d,0x1dbfac9118643d7da3d5ec8b4f8cc83d488d63a90993d42890ef4a300a008613f99fc4fcab9556fa27cfc789baf4b8aef9ec46dec,0x6ddcc8bb1628e547ec4461c310488c21922239f67e69c8c1815d0a84fcc38814582196bcb01d22446271e,0x20062f101182185b8,0x14b1b81279494b4ab82f488772560f325a7f64844e28e8b6ef89bd4b14588613fca4492312d758845716e0b6b49e9fd4fc9b29be8389f136c3c2b880fb6e1b6fc4ca9867fdbd95b6,0xb5f26d4fccca35d5769248cbf0cff77d18159e8e7f6748dc9,0x8846b3ed7677ecffa77344b,0x39097de39ec87aef9996bc3c5af34dadc4d327fedcc,95802368,95810560,98333696,95630336,95638528,95572995,95581187,96244739,96277507,96310275,96343043,96351235,0x3465a0029f5bfb9c6,0x57a970b60d602072498024125f92e097999c3a9ada05143875036814fafa3353e94ca94b4ae2f0576354a2cc165ec79beab92680058d32177fdacf4fb1c5151c07dbb14f311d53cae34ef76bfb548b21af51f95c677d2e01,0x5c97beb1f9bbde800d06682cc869e7325,0x2bd460d6844add348b8590514e9a0a99c107c1e6e55d009451763724342533e8a20d45dde8033dd40f7d7df7ea9354a72038e5bd6a587198be281d40aa04ede71e390abd8bb5f55baf5cfddc677d2d47,0x5c963f2a03efaddef400,0x117dea75125af6753551e800f05,0x296372debda98e2fb719b1f321866caac5000900efc,0xa57ed9afb4c5ad31f5b35a50ca504e80f400,0x6829505a093a9a821341cf7503e81d400,0x967a81238ca03efadd8f400,0xd3ce64b321,0x6d6c538a0ba995d32b65c86e80d152f34197a04e81150aa02a021029b7a9eb067a808ea370b6b99688b5b811500ea90a63c0b5ec5afe3791ba351ea8baf3,0xf0f603f4037f5ba2aab17a575c5001afe890,0xa5c12f446ba0be80d304c98a7b8e18358c2c269b09f0125ab2d51692d18133761ea2313d5d1a0532ddf66e7fa8550168c5022b8c605ab9d559,0x23865d02e2173115da003d9c8d6f62,0x297a235d05c70c1ac6166024d42d17d01a5c13045a4a013d6a94ae04b8db2629ee5ab,0xa08681544970fd002ab972c,0xe3ba838c68350b45e82d022a01bed2e37448,0xbd688db41bb183da29a941ea0eb1274024e3a0d4b8f55cd9729c6e42d61973a0cbb0f13d5d1ce2ba9a831a002740b1a82fa03a0ad02b21d400,0xe434d43c3da9a0b1a64371a7dd938df6779c747e625caadd826888e9b2c95f2403ed29d55c3bbdd41de3cec373ff0e06b0eb875362a45f141f6a1d056e33400,0x15d6940e680cd9d7baf7d2f29764b82610a5e39e661d02e807724,0x54e555ddf6cce37d942176e012dd9f71ea06d02cb5ed58df50da2fc0ea6b59dc75aa55ee,0x5762514802508680e1bca00d001b0f724,0x52f3338b1325c12fe38e6044d068475c138712307b8152a11012dd9f4209985032e3ebb399ebea2dcb466aa55150b301e72cbe56cb5ed58df55acf4fb1c580fe42a9e5aad2c86bd433a3f2c876fa5c02dd2,0x94bd9aacc966caeb4a073407650c1cd0851499c2f7f544a72537a9b94f43eb661db9576354a0f3b8586700ad76fd02e813548b710f6e80ecb777ab8e6a141a7a028676809462280dc61e0b9a9c0b53cad262f8,0xa606da935399cb7add14cd725fe436b587b0131b2c6a46cc3b13502dcb7af6c855c728035587536fb8916489,0x15c4ae9890534b5c61a059bacd9d7b92d1d66c99a7bb1ff219a9e38b098ce2a2fb326dcad7cebe6b95084684d7242403a9926070ea12d092af2f09b8f5046e3f406c855016e31401338efbae0d5ee,0x8f754ea41b99850301dee55e148c2013ea77d054ce2dcb54a0f3b858670edfa05d026a916e21edd01e80540099e38e6c5c2f8,0x5a2f411b8db35e6725dc01d62dedf8baf5012605cb78feb6a2249023af6753551e80132e,0x2b10c0c4d2b3d96e5c86098ccd98eca14d032b5940ba0150049163f4,0xefbd8d0715b95e44a85493038750a37da1859a1efb284f424abcbc26e3d71fc85069e80a19da02500af96671df7374ad275ee]
def reason14 : Array Nat := #[0x297d99f335eab64bf,0xb06cd43b0260b30853f58fe0c2cd0d987af8d00d0b265d6cdad65898916489df80549ccb6c4a96b92f16a2fd718d74dae55a50280ef832942ba125c7a82340bc875c75a8b5ee,0x2a6f9a4b35eaba53bc869e0c6d1af31bfe43ee3d5acd7cd02ca16509a035011ba55ee,0xe062694b16230b1ff218e8ae083c1a85d42d0973b7e84140ba01556302d706,0xb365486a3951e96ff164c99bd31377820f0668bb431a25af729794240de3cdc59915c5516e4cbcbe35dfbafacb3643dceb420a0b502e80d01fb8c5f2f02d706,0x17455e944c7af940b53649123510a93a9a85f43065bdb91b8af8d77eebe8bfb966c87d08282d71fa03d18a03f403a00df2e801706,0x25bf68bd05947aa39522ccbae36cd7,0x77deb1274250098d0e8a,0x3349a1962cab5850b7832aed56aac8537d5746d0ea61d96d3b81037a75eb7ae867a42df6efb28636e46e2be375f4d43ccb0ddf21f71eb8fd02280d7cbc0b3bf2e0d5ee,0xa7432b54d42d569449eb90d6765059892263d7cd89ae3efb3a855c72803400ae75ac19d2cee,0x69009d02b55058b54525,0xefbd8d05aaa4027493049704bc1192661af8a1b6568b49a510fecd1286ada3b1313347021a4df86246d60d47ad2865286942d6eadc7a81971fc87500ae3b5ee,0x71fd343661ebe13f4c21c049a8740342c9973eeeb5962626713377e14807b3b956ef846b1a604e2ef750778f3b12b4dc381ac0651d70eb318266205fa2fba1bb50e85b71ea05e43ae3b5ee,0x8aa6871400,0x197a50e280f404,0x669b43a,0x668f43a,98694203,98735163,0xbc6a87740b,0xbc06879400,0x18add0f2807400,0xbb2e879400,95614013,0xcb3e885441a2050fe87d439,0xb716889443]
def reasonRead (i : Nat) : Nat := ((if i < 896 then (if i < 384 then (if i < 128 then reason0 else (if i < 256 then reason1 else reason2)) else (if i < 640 then (if i < 512 then reason3 else reason4) else (if i < 768 then reason5 else reason6))) else (if i < 1408 then (if i < 1152 then (if i < 1024 then reason7 else reason8) else (if i < 1280 then reason9 else reason10)) else (if i < 1664 then (if i < 1536 then reason11 else reason12) else (if i < 1792 then reason13 else reason14))))).getD (i % 128) 0
def pair0 : Array Nat := #[0x15a2ad25610aff52ea98d29695a57fac19634b1e57fac158a4c5165732e193eca0446a23901280b5f52fad7f6c0a5f4afd1a56d28,0x1446a23dbd6e3365732ed2aa94b49ca4ed27693952ea9a527493947ba3cc5fc2fb467238d0f687f62b31711e68f76283f048a6e37,0x16573f29944fc752ea9a19e8dc077332bd960ee5771bad5ae8d73665bb99994ccb773327d940ee365132a57d2bef5e32f254f8f7f,0x15a22d98acaee3652328d310f684c526217d6e7953ea9f1634f99664b36927293a404a031bd0d93686b4391548ab5802c09afed73,0x149cbd5100e7ff40038a14f8a7d421a1193109896733329634f9e49724c0ffc8054ad252d31098c2b0bf212b4f9e6523b914acf7b,0x155029ed154f425e32f2163cb1a6bc3655152f36455a2a968ab487e4328d600b037743329946ca4772327db8aee1679b3d1b80cca,0x1176bf314f6a911ee3bf195ecb0772b28d4f8a7f48d17b50888432b93f213129885a42d154f6a844f2279cae45612a03f21296963,0x14c3a64c986fc845522b515a8aa7721595790e3c6e695345feeb517c8be1b96ee2421a115712b8b54229eddccee352b295d3185b7,0x14c42629874e7c6f6364db270c6535a97460e9612c6b5fd19c8d85a4c2413189881838259c6ed7f6bfb5d12969554b0a52c5f62f8,0x10e7b7c1650b191f9364ca10d926e2b71d996cca651bf2168cb45421a11da0ef0d6bf8fc901081c6f837b1bd8de86c9431925cf4d,0x158e2c69b8ad976cb3bf1b2eefc6f64319be0d9386332fc878d936b3b5a1e9892e4b1a52d8a2c525f4bec97d2bee5e32f1d992fcf,0x16e4b7157debe945522b9872c3a405202461cd5e6c435c9b0ed724242109634b1c534a975f3cb1a58cbe4d906c85446224471a81f,0x158f1d6e474fc85f72fa63c4d936bf90f1c631e221e38c63c4dec77e10f1944ca66ec08e9970cae7e337c101a808682b41dbd6de7,0x15c4ae29960caf669b324add27c6c9b649e0057b654b289f8e57b2bd95e45e523a6863445b8cf002bc95d53186aa2a1c8e94fe735,0x19a095b67493996b937b8da08ad2b69545992cd86fdcb4182ec186c9b5d1830e7b7e337b9714b896f737ac59c57591d3c6dae92b6,0x15f751194f6f7e632b1dd064830a26bf0a8a6f8b6fc340d8c345855aab05688fa17e051594d34522001635043449693b4993c69ec,0x167395b1f2944f654d1ce8e346ba3851bdaff46d66551b06d4a6b2b7154a8d54695c4ae328cce4153ed1968c8e6c1bfb6168bc366,0x149d52508e8ea5a49d2494c745e679d1c594748652bd2154dca7718abcc92e09745feb9e97d547f58e51f440eedba3d9641992cd1,0x16e43b854209e34aad294ae5488455d28c700f9ea5035cd95f46f67933f156cab865cd1d1971474a4e52188e8da7a4d51b2931469,0x157cb80156cab7a48b7f53114b5a58d2c13ce9e4a27ba6a90d4832253a0e95d4ada4eba7525c93465cd264a9cf9458cac9a9361ee,0x14ac3e74ad8fc6752ba0cffc804a48b8fd78d4bfa27b8e68d94b1a5852199cd4bea5f52d1dd146b4a6254290d44ba3bd2ea8d74b7,0x1641b212972e3b7c6526e942f9d5a2d331b4efc63ba98e03e909046fa16119c8d918802d15b4ab5548a9ee988572a60c1c54f6a92,0x128453587e54d1682d36e9b54d172da0369b2351a241c529b14d1664b339118890409a021e994d5686345995ccb461cd34c8783f2,0x16a60dfd2b64605a2ad197f6c01583513887ebf4a73c31928547b686b43e9bafa75c4ae3556eab665253799cd46b6e4d381c02dce,0x12b714a8064de32c6d3691214f66e2d3c5a3b4786cb3ed17e74676f6534560b4507593532894e0458cac91b00d81198204c2f8eb2,0x1a88543e99350ea86d3459becc925205bc2df1ab2b614a45f62faa83c6618aefc45fe2ff515c8aa406d3668baf535a4ad15992cdb,0x1a4818b15e0dff55aab254f95156c453f5635514651b2947b6892449519111a892467237db9edcea7338d9c64deb421a11295af29,0x12bdd462962ea830bd32d9bd23aa2b97a8a58fce121bf21d90d18a8d5466a30563669d39443aefc2959064b1ad884c4545cbd54ad,0x16e3547c438efc1673c6e4f6ca9a39b71a4fb474a90c9ee8e9521782bbf2a3f518a8f5474da14c10778876a2a8afa4cbb21a3151a,0x19e8cee458d53367633a5baa52967933eea4732065c518aa5e503577abc18b2c5760bd4aea48e35a279b41b9c57ba90887043927b,0x1632b1d18acc617798f5da04df64a5a57c7acf8c6c3d18e8baf5864132398d75420e7b7cc8feb34695349d97744c654542c5573d1,0x13d191fd63d48d5a22d4da1ad1eab03b986d0364a42513d08a8434c4d2057f6c045fe556a8f85041edb64d7d4fb666fd554632f3c,0x1259adcd9d0bc80f952859d2ced46c233a93a75e7e0b1408f6f98a4cd5943cace86eab70978cbe4812c091bdada7401522c6eef9b,0x1a50be615f1584a5b37f1ace3e06a9557994757d48b55eeabd54e65732e54f6aa04c3a6bc95e2c84c3a6946e34a451e28e519c8e0,0x1401d64696ce9a673562ab1355023c3e5e89ea847e3d1a2977497a4838bd296954ac3d20cc3557f6a8d57919c8e91bdbe75d0754f,0x144a2254926f9b2c807d05eb094680b7d1be8deda58d63119d59c533d149f94caeacbd30c60cf58a6392bc5fd4c5ac0561c43cefc,0x1a6fb3a1afed7e7e9d6c8b1b5b14f2a790ffc80648ba45a9a85a96f0bffa9134575a22d2eb44ec52dbd32eb0b4bb6f6b7808f4f98,0x10a9364d13289e67451ada90d472ba3f4d36f4893fe9fd57df4e86022fed01281f5a22d86b72f874f23dda9c54d629756dca0b0c6,0x1454bcd68f4e29a47d1ed71ab89ad355646eb5cba7751d12a094c4705334b52de1a2fbd5e8eee62a5d389529896b6c9d6d0998487,0x1a80b93129894fa552de5326987ac4398a9f8f254afbed1632b2ca2fbd48410f052b7b748faa1bc7590dba9eb47a4583b146ce366,0x1aad8bf51e88f32cb16409495df249a5485ea2ec1763769cab17c6d7b6b8ffc8014a7a53060430162cd76d29894e6ee39cea06bf3,0x177ab75e8a8e3f32bb59abdb547a31d56195d215aa957a519c8d5199d32ab84e34447d7aea1950f53daa09c6f5e46f5b7ec7b6583,0x10a9121dbf0df0a611b414f9607a481d6c1df5f951e16f291324dafed7f2bf03cc577d7ccaf828e5a22d38af857b5c5ae2595ecb1,0x16bf512e9b876b2959331b26d856c2d496c15527a92d82aa4f5265c62e24bd545c263546ea46fceb05d46ea3760c68634619bd4e5,0x1155d8911528b02c9964a99d4e26ded12dbdcded6c3d4c8a342077cd924d9a752fa5152e458d320686b440ae2ca66e935fea52faf,0x165bd18a8c295f2543e912e8970a23d11a81740a655d082800dd2a02d011a18d14682b41a80f405a01d0089ca2abb124d04a0a4e5,0x16fb340a92b46c2acbe5513289b52ea99c23ced368f51e19e4d006f0d1297d76375f2afa193efc6679d545632b28664b375858c16,0x170237a5b074a04c3a660940f554f227945defcc641323c739541aba3ad46ea58db29d925b7aee3b28b70a914953b273f01d4b562,0x17d211e05fb4bc5803e30738854531517ab0166a356d9a6ad6737226ba0c660e0f632b1b5ef74b6ac1b7f9f3cf9bab53e62cbcf31,0x1a2d3e7913489983b3f1a0d905d2b952982286ad7e341b1d4ae4f82ebf459e1651a60bce6982f381830232090f9ea4eb8ea8d7550,0x1017b9a293cf3c1babad5cd0d737d4be50b6d49e2c6b539f455a04a992a03e94a15a22d368baf52a44d1659e4cf5acf42528a944f,0x1423a10cae4bf40e8be78a110cb4c3a6b935c9872c4379df6cfb3400da3eb52e5bb473d2da2b5a80a8ba99be14d13ba9b7acdc1f4,0x1741b9f6b90f4f5f7b9dc8794d104437b1c08f4d19856a94c4e83ad520506268c5ab4d54a9bece658cacb53c89e642ad2e97df446,0x168e8a8d0108131973cd2922d55a7a44b86def8462bb166b9efbd4c552054baa6a40420412be94b429d3718ccfc5a6e38c29a96ab,0x14ad531df994b1a67d295b2cedbac0d27ad6ca655f753a178cbd25bcd27563948d89dc32c5deddb103bbf0878eb8a7bba2dbd6ebd,0x1673d1ae3671b123584c9b0f44ba6bd346b5eea64b1d31d00d6cb1800bfd2c6e5f187357c212e60a8117852b0e4fa301842a00f22,0x10a1c3187d4a9f6f5b8cadaf4d1a632552dab5e2a68d12d2ce95f4ab531eab0eb82bb15b23535ad6f4534594cca27a851816514f8,0x16f9b70e9f8f26662d4e828cea56fed520a02f05b70db803a9231a7db8cd1c4f9db6fc7b101081513dafbea00f206a1c78aa1cd43,0x16e436ae4fb60db08d840d556021473c6e89f609a48ba86c0748c1670a3aa2d4e57e752c4f9cd875e5af1ade062ca4cdbb170257b,0x1a91bf347e0f7e7e6cbe68974e9a7035fda94de77e354a25a0de7a82cad8af723a61ad869906c9aa58bebcc66bef0c33c6e53f474,0x1b0f407eb0c6aa7c6513c6c8f7b6f854cac44cee6fa37c2c4532ca2ab7c29633622273e7582cc1b60b30b2e0f468080b986922e40,0x11c8bec912a8941ec3e954a4a531f80276a78f44a9eb3a01b01e4a2b9b79926c82632b1b98acc5f585ac49a18d17747d0027d13e1,0x130116dc6d6f547a93bf0b1ad3f1baace14c6f9e653955d3c69f9a3316619417291c6207c234d48a9bb87df3cf9ab94552daf4f9b,0x181e3f191608a904daa399b6ee91b8aa829505ba632b1d875ef98b2a8c889669550f2dce9bdade9ab637dd9e17381b6053a92d733]
def pair1 : Array Nat := #[0x159fb7059c429a0380f32972e9f08d3b4ca10fc6ab056147d05854c3a692b0157d5c42e493c6a061b53d51f94cb577e3ba292062f,0x1a2c3e52a72f9e46723947d433b18826bc0523d844ca26a8f6679bae8bfe8dcd74a611b4d56aacf723563d610e51581dd486f4b3c,0x1a675a5eaa4f9e296374873804b51f1702b4d63a3ff200c8aaf9e6d411d900a7feb44a2c09363d424a34feb0b66d3ff2009baad73,0x158cac9eb32abd40ca191084f256a4b80530e9a34065a6ed344b36c1b5f98115c1adbbec5270f4e5e32f293cb6980f22a08268133,0x1bd1de88762f520f9ac78762ea660e305a8e4fb41d8856070a1aa7da55658d3797191381eb82e771da05907683545fdb0392a094f,0x1aecbce17f6c084ceb959a1ed0d2b7afcdbe2df0aa33af6aa4f1ca7dba24878e771d139f59b55d553daa7d4d4f050a9ba984bee89,0x10a8854ef8eca8b69bd24a60cb4503b276a100882413e6a9bece7281b2fa8fcf82a65a726d922ff0265eea984e72a2390fc6169dd,0x145622aadbd593242391117cde83fa9f846120a154238e94f6a93af1d4442456d744ca276970f7ebe83e12956f65be512fa890e49,0x109a3ea55e0aefb005794636f3d59d94b17c0cdb51d28e6adaeb5bf315e68af5f557bdba851c5632b1d44caf9513a3c3be242c2ef,0x117d8004232e7d6c9d49498d5265e1d864632e63a58bae857057194258498acc5ebfa3c154c6e37b07d839aef4fd7cf3e56a3351c,0x10ad3bf0d9a8e35e32f2d4aaf7919239a19bb61d63331f02b015a334b79cf9c6d8658b2be5cd52e31989f06eaf576c9dc028c076b,0x169fbe7b025575a3b9d75eba987afbb7bac3f5524f1a7af01451ab1014edbaada76b737b5b3b61faa93c6c8d6f671e83e6df9980b,0x11b40d987101465f3dca92a74515af54ee85af09a03dc71a2981763331a281435177ad429830c1728d1c4ae2f716b8634fc80258d,0x12c9964695e184abbd5fa9505bb2cb610f08347c79f3f599a547c7aa121d6e65554288e34e6f56a457d27ec99497c1a038193f469,0x117fc1770b251fa2ac18e89e67918402f88f014a57fe15da8b4bd2280a24aa452a0900da46c802b453dcc46c97495f88f62b05662,0x11728b899d1094238901a942ff9a30d21e9845d5b2d8fb20ed75eacd90e291375fbae59caacd74fa3a8504acb46ea3dd30a9882ff,0x1a3912030d549fc34d5511316842aa9552ee1765aced54a8a258daaa59b88fc28c3021806cdd76b6805d9f0cc31d0a55a0c8fe412,0x1ae25390a4820bae1d6a57c94a22c556ee9441da54252cc91648a51ce1c0b2d63c22e56a596f5a76cce0ad56b00918342fc1190be,0x1ad2864c878199bc3984d4c83aa429de592614d528f88229514892dd16df10b6a70a95a98a0b6a2874432d1d367d1bf8dd470637f,0x1a6213146200fb1d88dbaba84e92826266959499454debdad8178668d1f0a5451bbd28de9b8a2a32cb5a0963a589bd0432dea9002,0x14f1e2c2bbc4e828b1379b9944b2498560ad950817adb385e35de1edd344a070c6a5e00046977bd1810bfc8c15a97e153a6d8f7b9,0x10bf92bdf975d42b73f2a8ae5ec6f5d3eedb8094af45b6e89f4afc5d0cd090e419a8592cebba2f825746a6efb50a2fe8dfe3522a3,0x1bc7dfb42a56efc66158caf95fe121d45909f5f42be159adce566121950cac96e45f39a11b0f6e0655d7badc95d0b71df82fbf6e2,0x19468d9afe56f86e75812b0d7f1c6c554b1b64750aa584e9fd44f1675fc28bc160688dbd81de4196e3582e91e5963e753f6fca575,0x1bc014b2b6d44b1b354bac3555991d512c30d8e1b7f48e97e94e7a620b3898d6f7a6792c13314c4bfb4a82feb60e1ee0d98762351,0x1b84d2c69725da059600c7ac366a2791a5bd864cc040fe6474fc6a611758862fc72b690c5efd4a96b352c886241faac90f0a56194,0x1b15cd171fb7570460c19bdd686c7d94a5aef70e2570b1b1f38f82464cc22f83060ac924c93a49bb15913a6b0fc65ed58ac43d613,0x169534a2e35416c85d01da2f71ba9a14a458f6231b70550aa22c7a980b187e43db30196e2a677106f8100293a67c6fc0b0ac42493,0x14a5a54904e82ba4132ad82cc290d3b66978cbe221e39e595ccbd4f1a84951c8b853729caa94ea31bab51d904c8c4f1a7a689ac55,0x11cb259109e991429b56071a851532bb151c08ce4cc2656952d5244ca286c8ce1b3f09d7d4f6a99c1c33f6c8ce1ca279f85060838,0x11f52b6922c918471383556aac34a5a575514e44741b5d134aee9418a0c19e4cfda4dba60896c6d7cc2ce14c0eb4c282a05472a3c,0x17d0ad108fe7a3585ac453c89e868f2d95904c934a5a5796ead7a4f4279305cd1e4f1a7bc6169644a9a52dd6ae685b92a2ab06ea4,0x1651b2aeb54816130b6c2d18ea0700b51d19e8d103b9b788fee4471f3642c82d0e4ad2560920ce2c33bad5d06e685a22d953de9e3,0x16433a306268c4ad23a1c71ee023e8b2e530e99e387b6c6f088505e3af197c4cb966eaeb8b26998a71acb2d22e01657b2c8982992,0x1a9bb8810a69675a22d31bbad60ae5a58ca48e79276b0232e0965404a0850b481155aab6aaf0ea71bd2cec70ab6851ca91d936c83,0x12c42ca32faeb1bd4b64d7aacdba2a3a853f69e34b1a57db0ede752ea9ac5727c868234216d0b445f52fb6d3c7e84472235906c86,0x1b61b986b6ee5e4a137b2cb0e5ca56a1857de70f5fdb033142d1c0ac3aca9a8770ae8b7b195ccbfa40273af34de242aaa129f4a62,0x1a84b2fada094ba33385dbe0de45f1aafd972c9ca55a6deae4e5b6d7361da08d098cbb7ad01080d5f9acdd7d2bf3ad21c45234916,0x1ade3b648c0e38adcaba501281e2c2b59929695b7d9b760ce2d7fb68bac93c69f3ae7bb62044d97664b358b50de1be1b6ea9f4a6a,0x14f1a802fc4c5f6f8379474ce83b732ef47007575f42f9557aab5bd2669718ce39bed369318b9a3acd2a811a28cf532b8e5688b5f,0x1479a414eb66d017da5552969613d73749cfadec51ca932adae83a7ab7a1532a7b71bb7cc776a9f6b935a5592ab50542a58810e53,0x1ad139c94baa656f63b96a04e74a7fb516db4dec467234c83e8d5b819d469f67513dbb5f85f6e31633319ea54dec641b21ea52bc3,0x1c0a36dc6cad436fb34f5476a39772b6c99d2cecab6bb91922ce1b42b6e9beccfe67933fb018d8863731946b2e28b7e2eed976cb6,0x179f51dd9eb72da403d96e56efd7995129041635a35d52cadafc746ad1692a5451a3b3b0f1d4cc3b72b125992cd5aec680834ed7e,0x1291bf46ae1745ba1d53c39ef9e5493d53238f532afbe5e8eb44fab8be797b74a2c1d513dea547b1b7be21310f6dc1b3e61bdb567,0x17a13ca2b0d74eba5c0656714ac46a599c4eb02d29a52d1aa365dd13599550af730154109aa544fb31dd22b03570531dcc0d5b57f,0x14cdbe9a94147523c5cd8824f7c0e854e967f58ebab563ab1b58c192be6d9ed56cc983e6c4e764d77755c41a8f9e77f3bf1dcf54e,0x1bb45d9ab41552aa5d2ef2870906cad53c618f3971e4231a0367f79c59e4630f3c1f55d8d97f474183d319c9f4bdb3cdd045f305d,0x15f74318ae9692abc3e9f2bd4a621e3e672b977a448d6aca04f05b3e3e79f535a0ca4c2cc6ef772017ddc615d0a7132d8d99d1681,0x1d36bf732dd0c6d35bd052a16a7626d6984f7792b54daa1d655c4593d5d8636f3c450da8ea9b4521bfd3928ef7867d9519dbd95b3,0x1c4bde357957adb1cbe72c714d6c4a51eed62fb05a7bd7ab934ea7e13ed1041449d3b3ccad5f1261bac47a9a56ae600d11d01ef3e,0x1730d3fc878f57bdb55012cf4c7a27da2d8995a6406d6beb78f04295da9504355c756400aab1548a6d58e2d5efdc5325e6ca376bb,0x171a56edd496996a24789b915d011d5739b351d8cccc7429791d01bfc715be10c665ed69f3294f7a403d99bd76afc57d731b994e0,0x1535d14abdf5d7cd7d993587633cd3d792dc754878e48aa9f521ea50be72952f37aeb3ea6a054dc5fa519daf35e7a87d34581d63b,0x1b06d856c295fba8dbbf250afce2b8c8e8b7965665c5836dd15f2a4fbbf31a3477a44c986dd35febf5dad2fc94e1a70d7c0c2f688,0x1b7ebbf28c1703bfecad8b112d06e33ecdb096fe355527a93d2bda76d496fdd6732e2d57a53f60da9ad16d2c34515fa5736bf751b,0x1a50be6ddd552f5b35a2abcd6fb7e6d2c47aeef3785cbe41e6f382be4bd95054b319a3d4dea14fbb78dad2b8f4ec7e13c6ec156fd,0x1752cec077af654c3bd767353997e358845dcf1bc07cd09b11532d744cceb1f5a3b843efea13367bdbd702c31596648beb5f654e7,0x1419e855059a1352a60858c3819ccbd7398cd34aa0053c847b345b134d07212fbba7ad026e31400c81cfc6e295341c4bd618eafd2,0x1680e139b7b915ab06d0826b81da5268bd9f9a2ba4d6cb5ca7b2ad94eca2ea192b52f689f097b1c5f4e499f3d922c90ec4d1ad83c,0x1ad85efc0237b5b5c6a0c2a389674265ea9d3a78405e9b2f1d882ae2e590b358775f2657d94ba54197e94d00986eca7e53b2a5b4a,0x1d5ce69308faba7e55f6adb38c3408df656458c2bdc5f5c879b96cce62fedad7cf6ebe2daa117ce1725f2732baa922bdf18a077c4,0x12c5e39d90f7f97e75fe33999c87c66ec6aeb8dab7a66e5c358d3affe6d13bbbaa2cde33b57d9aa2b26e8119d7dbbe95f16a1d7d6,0x1ad35fe9d9b9e7dec67ae6418f50ac63d10bd9e2b6c63cd8d18ee18ce3919bbbd3b0f601ea47802b0d675aa0b8e2de46f1c7998e9]
def pair2 : Array Nat := #[0x643bc4fbcff0db849c23d8eefe7211815282e41c879880c8167e9be98101d0e4073f19006dfebbac41aeb]
def pairRead (i : Nat) : Nat := ((if i < 64 then pair0 else (if i < 128 then pair1 else pair2))).getD (i % 64) 0
def unroll (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x <= 1 then [] else (x % (2^w)) :: unroll w n (x / (2^w))
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n+1, t, tail =>
    if t < 5189 then t :: tail else
    let k := t - 5189
    let p := pairRead (k / 16) >>> (26 * (k % 16))
    expand n (p % 8192) (expand n ((p >>> 13) % 8192) tail)
def db (i : Nat) := unroll 11 25 (litRead i)
def hints (i : Nat) := (unroll 13 78 (reasonRead (i - 3372))).foldr (expand 6) []
def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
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
def slice3372 : PLift (Slice 3372 3396) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3396 : PLift (Slice 3396 3420) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3420 : PLift (Slice 3420 3444) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3444 : PLift (Slice 3444 3468) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3468 : PLift (Slice 3468 3492) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3492 : PLift (Slice 3492 3516) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3516 : PLift (Slice 3516 3540) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3540 : PLift (Slice 3540 3564) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3564 : PLift (Slice 3564 3588) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3588 : PLift (Slice 3588 3612) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3612 : PLift (Slice 3612 3636) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3636 : PLift (Slice 3636 3660) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3660 : PLift (Slice 3660 3684) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3684 : PLift (Slice 3684 3708) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3708 : PLift (Slice 3708 3732) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3732 : PLift (Slice 3732 3756) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3756 : PLift (Slice 3756 3780) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3780 : PLift (Slice 3780 3804) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3804 : PLift (Slice 3804 3828) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3828 : PLift (Slice 3828 3852) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3852 : PLift (Slice 3852 3876) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3876 : PLift (Slice 3876 3900) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3900 : PLift (Slice 3900 3924) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3924 : PLift (Slice 3924 3948) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3948 : PLift (Slice 3948 3972) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3972 : PLift (Slice 3972 3996) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3996 : PLift (Slice 3996 4020) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4020 : PLift (Slice 4020 4044) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4044 : PLift (Slice 4044 4068) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4068 : PLift (Slice 4068 4092) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4092 : PLift (Slice 4092 4116) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4116 : PLift (Slice 4116 4140) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4140 : PLift (Slice 4140 4164) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4164 : PLift (Slice 4164 4188) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4188 : PLift (Slice 4188 4212) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4212 : PLift (Slice 4212 4236) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4236 : PLift (Slice 4236 4260) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4260 : PLift (Slice 4260 4284) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4284 : PLift (Slice 4284 4308) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4308 : PLift (Slice 4308 4332) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4332 : PLift (Slice 4332 4356) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4356 : PLift (Slice 4356 4380) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4380 : PLift (Slice 4380 4404) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4404 : PLift (Slice 4404 4428) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4428 : PLift (Slice 4428 4452) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4452 : PLift (Slice 4452 4476) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4476 : PLift (Slice 4476 4500) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4500 : PLift (Slice 4500 4524) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4524 : PLift (Slice 4524 4548) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4548 : PLift (Slice 4548 4572) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4572 : PLift (Slice 4572 4596) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4596 : PLift (Slice 4596 4620) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4620 : PLift (Slice 4620 4644) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4644 : PLift (Slice 4644 4668) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4668 : PLift (Slice 4668 4692) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4692 : PLift (Slice 4692 4716) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4716 : PLift (Slice 4716 4740) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4740 : PLift (Slice 4740 4764) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4764 : PLift (Slice 4764 4788) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4788 : PLift (Slice 4788 4812) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4812 : PLift (Slice 4812 4836) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4836 : PLift (Slice 4836 4860) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4860 : PLift (Slice 4860 4884) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4884 : PLift (Slice 4884 4908) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4908 : PLift (Slice 4908 4932) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4932 : PLift (Slice 4932 4956) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4956 : PLift (Slice 4956 4980) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4980 : PLift (Slice 4980 5004) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5004 : PLift (Slice 5004 5028) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5028 : PLift (Slice 5028 5052) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5052 : PLift (Slice 5052 5076) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5076 : PLift (Slice 5076 5100) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5100 : PLift (Slice 5100 5124) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5124 : PLift (Slice 5124 5148) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5148 : PLift (Slice 5148 5172) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5172 : PLift (Slice 5172 5190) := ⟨sliceOfCheck (n := 18) (by decide +kernel)⟩
theorem span3372to3420 : Slice 3372 3420 := joinSlices slice3372.down slice3396.down
theorem span3420to3468 : Slice 3420 3468 := joinSlices slice3420.down slice3444.down
theorem span3468to3516 : Slice 3468 3516 := joinSlices slice3468.down slice3492.down
theorem span3516to3564 : Slice 3516 3564 := joinSlices slice3516.down slice3540.down
theorem span3564to3612 : Slice 3564 3612 := joinSlices slice3564.down slice3588.down
theorem span3612to3660 : Slice 3612 3660 := joinSlices slice3612.down slice3636.down
theorem span3660to3708 : Slice 3660 3708 := joinSlices slice3660.down slice3684.down
theorem span3708to3756 : Slice 3708 3756 := joinSlices slice3708.down slice3732.down
theorem span3756to3804 : Slice 3756 3804 := joinSlices slice3756.down slice3780.down
theorem span3804to3852 : Slice 3804 3852 := joinSlices slice3804.down slice3828.down
theorem span3852to3900 : Slice 3852 3900 := joinSlices slice3852.down slice3876.down
theorem span3900to3948 : Slice 3900 3948 := joinSlices slice3900.down slice3924.down
theorem span3948to3996 : Slice 3948 3996 := joinSlices slice3948.down slice3972.down
theorem span3996to4044 : Slice 3996 4044 := joinSlices slice3996.down slice4020.down
theorem span4044to4092 : Slice 4044 4092 := joinSlices slice4044.down slice4068.down
theorem span4092to4140 : Slice 4092 4140 := joinSlices slice4092.down slice4116.down
theorem span4140to4188 : Slice 4140 4188 := joinSlices slice4140.down slice4164.down
theorem span4188to4236 : Slice 4188 4236 := joinSlices slice4188.down slice4212.down
theorem span4236to4284 : Slice 4236 4284 := joinSlices slice4236.down slice4260.down
theorem span4284to4332 : Slice 4284 4332 := joinSlices slice4284.down slice4308.down
theorem span4332to4380 : Slice 4332 4380 := joinSlices slice4332.down slice4356.down
theorem span4380to4428 : Slice 4380 4428 := joinSlices slice4380.down slice4404.down
theorem span4428to4476 : Slice 4428 4476 := joinSlices slice4428.down slice4452.down
theorem span4476to4524 : Slice 4476 4524 := joinSlices slice4476.down slice4500.down
theorem span4524to4572 : Slice 4524 4572 := joinSlices slice4524.down slice4548.down
theorem span4572to4620 : Slice 4572 4620 := joinSlices slice4572.down slice4596.down
theorem span4620to4668 : Slice 4620 4668 := joinSlices slice4620.down slice4644.down
theorem span4668to4716 : Slice 4668 4716 := joinSlices slice4668.down slice4692.down
theorem span4716to4764 : Slice 4716 4764 := joinSlices slice4716.down slice4740.down
theorem span4764to4812 : Slice 4764 4812 := joinSlices slice4764.down slice4788.down
theorem span4812to4860 : Slice 4812 4860 := joinSlices slice4812.down slice4836.down
theorem span4860to4908 : Slice 4860 4908 := joinSlices slice4860.down slice4884.down
theorem span4908to4956 : Slice 4908 4956 := joinSlices slice4908.down slice4932.down
theorem span4956to5004 : Slice 4956 5004 := joinSlices slice4956.down slice4980.down
theorem span5004to5052 : Slice 5004 5052 := joinSlices slice5004.down slice5028.down
theorem span5052to5100 : Slice 5052 5100 := joinSlices slice5052.down slice5076.down
theorem span5100to5148 : Slice 5100 5148 := joinSlices slice5100.down slice5124.down
theorem span5148to5190 : Slice 5148 5190 := joinSlices slice5148.down slice5172.down
theorem span3372to3468 : Slice 3372 3468 := joinSlices span3372to3420 span3420to3468
theorem span3468to3564 : Slice 3468 3564 := joinSlices span3468to3516 span3516to3564
theorem span3564to3660 : Slice 3564 3660 := joinSlices span3564to3612 span3612to3660
theorem span3660to3756 : Slice 3660 3756 := joinSlices span3660to3708 span3708to3756
theorem span3756to3852 : Slice 3756 3852 := joinSlices span3756to3804 span3804to3852
theorem span3852to3948 : Slice 3852 3948 := joinSlices span3852to3900 span3900to3948
theorem span3948to4044 : Slice 3948 4044 := joinSlices span3948to3996 span3996to4044
theorem span4044to4140 : Slice 4044 4140 := joinSlices span4044to4092 span4092to4140
theorem span4140to4236 : Slice 4140 4236 := joinSlices span4140to4188 span4188to4236
theorem span4236to4332 : Slice 4236 4332 := joinSlices span4236to4284 span4284to4332
theorem span4332to4428 : Slice 4332 4428 := joinSlices span4332to4380 span4380to4428
theorem span4428to4524 : Slice 4428 4524 := joinSlices span4428to4476 span4476to4524
theorem span4524to4620 : Slice 4524 4620 := joinSlices span4524to4572 span4572to4620
theorem span4620to4716 : Slice 4620 4716 := joinSlices span4620to4668 span4668to4716
theorem span4716to4812 : Slice 4716 4812 := joinSlices span4716to4764 span4764to4812
theorem span4812to4908 : Slice 4812 4908 := joinSlices span4812to4860 span4860to4908
theorem span4908to5004 : Slice 4908 5004 := joinSlices span4908to4956 span4956to5004
theorem span5004to5100 : Slice 5004 5100 := joinSlices span5004to5052 span5052to5100
theorem span5100to5190 : Slice 5100 5190 := joinSlices span5100to5148 span5148to5190
theorem span3372to3564 : Slice 3372 3564 := joinSlices span3372to3468 span3468to3564
theorem span3564to3756 : Slice 3564 3756 := joinSlices span3564to3660 span3660to3756
theorem span3756to3948 : Slice 3756 3948 := joinSlices span3756to3852 span3852to3948
theorem span3948to4140 : Slice 3948 4140 := joinSlices span3948to4044 span4044to4140
theorem span4140to4332 : Slice 4140 4332 := joinSlices span4140to4236 span4236to4332
theorem span4332to4524 : Slice 4332 4524 := joinSlices span4332to4428 span4428to4524
theorem span4524to4716 : Slice 4524 4716 := joinSlices span4524to4620 span4620to4716
theorem span4716to4908 : Slice 4716 4908 := joinSlices span4716to4812 span4812to4908
theorem span4908to5100 : Slice 4908 5100 := joinSlices span4908to5004 span5004to5100
theorem span3372to3756 : Slice 3372 3756 := joinSlices span3372to3564 span3564to3756
theorem span3756to4140 : Slice 3756 4140 := joinSlices span3756to3948 span3948to4140
theorem span4140to4524 : Slice 4140 4524 := joinSlices span4140to4332 span4332to4524
theorem span4524to4908 : Slice 4524 4908 := joinSlices span4524to4716 span4716to4908
theorem span4908to5190 : Slice 4908 5190 := joinSlices span4908to5100 span5100to5190
theorem span3372to4140 : Slice 3372 4140 := joinSlices span3372to3756 span3756to4140
theorem span4140to4908 : Slice 4140 4908 := joinSlices span4140to4524 span4524to4908
theorem span3372to4908 : Slice 3372 4908 := joinSlices span3372to4140 span4140to4908
theorem span3372to5190 : Slice 3372 5190 := joinSlices span3372to4908 span4908to5190
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 3372 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 5189) hop inputs (fun i lo hi => span3372to5190 i lo (by omega)) 5189 (by decide)
  have he : db 5189 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof

namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,22,23,25,28,35,36,37,38,39,41,44,52,53,54,56,69,70,71,73,76,86,87,88,90,92,103,104,105,108,156,291,292,293,294,295,296,297,298,300,301,308,309,310,311,312,313,314,325,326,327,328,329,330,332,333,342,343,344,346,347,359,361,362,364,365,376,378,410,412,413,461,564,565,566,567,568,569,570,571,572,581,582,583,584,585,586,587,588,589,590,598,599,600,601,602,603,604,605,615,616,617,618,619,620,621,622,632,633,634,635,636,649,650,651,652,666,667,668,669,670,683,717,718,734,837,838,839,840,841,842,843,844,845,846,847,854,855,856,857,858,859,871,872,873,874,875,876,877,888,889,890,891,892,905,906,907,908,909,922,923,924,925,939,940,941,956,957,973,1110,1111,1112,1113,1114,1115,1116,1117,1127,1128,1129,1130,1131,1132,1133,1134,1135,1144,1145,1146,1147,1148,1149,1151,1161,1162,1163,1164,1165,1178,1179,1180,1181,1182,1183,1195,1196,1197,1212,1213,1229,1230,1231,1246,1247,1263,1383,1384,1385,1386,1387,1388,1389,1390,1391,1400,1401,1402,1403,1404,1405,1406,1417,1418,1419,1420,1421,1422,1434,1435,1436,1437,1438,1451,1452,1453,1454,1468,1469,1470,1485,1486,1487,1502,1656,1657,1658,1659,1660,1661,1662,1673,1674,1675,1676,1677,1678,1690,1691,1692,1693,1694,1695,1707,1708,1709,1710,1724,1725,1726,1741,1742,1743,1758,1759,1775,1929,1930,1931,1932,1933,1934,1946,1947,1948,1949,1950,1951,1963,1964,1965,1966,1980,1981,1982,1997,1998,1999,2014,2015,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2223,2236,2237,2238,2239,2253,2254,2255,2270,2287,2475,2476,2477,2478,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4357,4358,4361,4364,4374,4377,4378,4380,4381,4393,4394,4395,4396,4397,4398,4409,4410,4412,4413,4414,4415,4426,4427,4428,4429,4430,4431,4444,4445,4446,4447,4460,4461,4462,4463,4476,4477,4478,4479,4494,4495,4510,4511,4613,4614,4615,4616,4617,4618,4630,4631,4632,4633,4634,4636,4648,4649,4650,4651,4652,4653,4664,4665,4666,4667,4668,4669,4682,4683,4684,4685,4686,4687,4699,4700,4701,4702,4703,4716,4717,4718,4719,4733,4734,4735,4750,4751,4766,4767,4783,4869,4870,4871,4872,4873,4874,4886,4887,4888,4889,4890,4892,4904,4905,4906,4907,4908,4909,4920,4921,4922,4923,4924,4925,4938,4939,4940,4941,4942,4943,4955,4956,4957,4958,4959,4972,4973,4974,4975,4989,4990,4991,5006,5007,5022,5023,5039,5125,5126,5129,5132,5142,5145,5146,5148,5149,5161,5162,5163,5164,5165,5166,5177,5178,5180,5181,5182,5183,5194,5195,5196,5197,5198,5199,5212,5213,5214,5215,5228,5229,5230,5231,5244,5245,5246,5247,5262,5263,5278,5279]

def point16 (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag12 (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def atom (i : Nat) : Atom :=
  let n := physical.getD i 0
  if n < 4096 then .inl (point16 (n / 256), point16 (n / 16), point16 n)
  else .inr (tag12 ((n - 4096) / 256), point16 (n / 16), point16 n)

def asLit (v : Nat) : Atom × Bool := (atom (v / 2), decide (v % 2 = 1))
def model (h : Coloring) (v : Nat) : Prop := atomValue h (atom (v / 2)) = decide (v % 2 = 1)

theorem opposite (h : Coloring) (v : Nat) : model h v → ¬ model h (W93Proof.opp v) := by
  intro hp hn
  have d : (W93Proof.opp v) / 2 = v / 2 := by unfold W93Proof.opp; split <;> omega
  have e : (W93Proof.opp v) % 2 ≠ v % 2 := by unfold W93Proof.opp; split <;> omega
  unfold model at hp hn
  rw [d] at hn
  have eq := hp.symm.trans hn
  by_cases a : v % 2 = 1 <;> by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),false),((6,7,9),false),((6,8,9),false),((4,5,6),false),((7,10,11),false),((5,7,9),false),((2,3,4),false),((10,11,12),false)]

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

def translated (i : Nat) := (W93Proof.db i).map asLit

def sourceOK (i : Nat) : Bool :=
  let c := translated i
  let r := guess c
  decide (r.Valid units) && decide (r.clause = c)

theorem sourceSound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    {i : Nat} (ok : sourceOK i = true) : W93Rup.Satisfied (model h) (W93Proof.db i) := by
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

end W93Geom

namespace W93Geom
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck0 : PLift (SourceSlice 0 96) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck96 : PLift (SourceSlice 96 192) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck192 : PLift (SourceSlice 192 288) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck288 : PLift (SourceSlice 288 384) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck384 : PLift (SourceSlice 384 480) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck480 : PLift (SourceSlice 480 576) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck576 : PLift (SourceSlice 576 672) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck672 : PLift (SourceSlice 672 768) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck768 : PLift (SourceSlice 768 864) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck864 : PLift (SourceSlice 864 960) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck960 : PLift (SourceSlice 960 1056) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1056 : PLift (SourceSlice 1056 1152) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1152 : PLift (SourceSlice 1152 1248) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1248 : PLift (SourceSlice 1248 1344) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1344 : PLift (SourceSlice 1344 1440) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1440 : PLift (SourceSlice 1440 1536) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1536 : PLift (SourceSlice 1536 1632) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1632 : PLift (SourceSlice 1632 1728) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1728 : PLift (SourceSlice 1728 1824) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1824 : PLift (SourceSlice 1824 1920) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1920 : PLift (SourceSlice 1920 2016) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2016 : PLift (SourceSlice 2016 2112) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2112 : PLift (SourceSlice 2112 2208) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2208 : PLift (SourceSlice 2208 2304) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2304 : PLift (SourceSlice 2304 2400) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2400 : PLift (SourceSlice 2400 2496) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2496 : PLift (SourceSlice 2496 2592) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2592 : PLift (SourceSlice 2592 2688) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2688 : PLift (SourceSlice 2688 2784) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2784 : PLift (SourceSlice 2784 2880) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2880 : PLift (SourceSlice 2880 2976) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2976 : PLift (SourceSlice 2976 3072) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck3072 : PLift (SourceSlice 3072 3168) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck3168 : PLift (SourceSlice 3168 3264) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck3264 : PLift (SourceSlice 3264 3360) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck3360 : PLift (SourceSlice 3360 3372) := ⟨sourceChecked (n := 12) (by decide +kernel)⟩
theorem src0to192 : SourceSlice 0 192 := sourceJoin ck0.down ck96.down
theorem src192to384 : SourceSlice 192 384 := sourceJoin ck192.down ck288.down
theorem src384to576 : SourceSlice 384 576 := sourceJoin ck384.down ck480.down
theorem src576to768 : SourceSlice 576 768 := sourceJoin ck576.down ck672.down
theorem src768to960 : SourceSlice 768 960 := sourceJoin ck768.down ck864.down
theorem src960to1152 : SourceSlice 960 1152 := sourceJoin ck960.down ck1056.down
theorem src1152to1344 : SourceSlice 1152 1344 := sourceJoin ck1152.down ck1248.down
theorem src1344to1536 : SourceSlice 1344 1536 := sourceJoin ck1344.down ck1440.down
theorem src1536to1728 : SourceSlice 1536 1728 := sourceJoin ck1536.down ck1632.down
theorem src1728to1920 : SourceSlice 1728 1920 := sourceJoin ck1728.down ck1824.down
theorem src1920to2112 : SourceSlice 1920 2112 := sourceJoin ck1920.down ck2016.down
theorem src2112to2304 : SourceSlice 2112 2304 := sourceJoin ck2112.down ck2208.down
theorem src2304to2496 : SourceSlice 2304 2496 := sourceJoin ck2304.down ck2400.down
theorem src2496to2688 : SourceSlice 2496 2688 := sourceJoin ck2496.down ck2592.down
theorem src2688to2880 : SourceSlice 2688 2880 := sourceJoin ck2688.down ck2784.down
theorem src2880to3072 : SourceSlice 2880 3072 := sourceJoin ck2880.down ck2976.down
theorem src3072to3264 : SourceSlice 3072 3264 := sourceJoin ck3072.down ck3168.down
theorem src3264to3372 : SourceSlice 3264 3372 := sourceJoin ck3264.down ck3360.down
theorem src0to384 : SourceSlice 0 384 := sourceJoin src0to192 src192to384
theorem src384to768 : SourceSlice 384 768 := sourceJoin src384to576 src576to768
theorem src768to1152 : SourceSlice 768 1152 := sourceJoin src768to960 src960to1152
theorem src1152to1536 : SourceSlice 1152 1536 := sourceJoin src1152to1344 src1344to1536
theorem src1536to1920 : SourceSlice 1536 1920 := sourceJoin src1536to1728 src1728to1920
theorem src1920to2304 : SourceSlice 1920 2304 := sourceJoin src1920to2112 src2112to2304
theorem src2304to2688 : SourceSlice 2304 2688 := sourceJoin src2304to2496 src2496to2688
theorem src2688to3072 : SourceSlice 2688 3072 := sourceJoin src2688to2880 src2880to3072
theorem src3072to3372 : SourceSlice 3072 3372 := sourceJoin src3072to3264 src3264to3372
theorem src0to768 : SourceSlice 0 768 := sourceJoin src0to384 src384to768
theorem src768to1536 : SourceSlice 768 1536 := sourceJoin src768to1152 src1152to1536
theorem src1536to2304 : SourceSlice 1536 2304 := sourceJoin src1536to1920 src1920to2304
theorem src2304to3072 : SourceSlice 2304 3072 := sourceJoin src2304to2688 src2688to3072
theorem src0to1536 : SourceSlice 0 1536 := sourceJoin src0to768 src768to1536
theorem src1536to3072 : SourceSlice 1536 3072 := sourceJoin src1536to2304 src2304to3072
theorem src0to3072 : SourceSlice 0 3072 := sourceJoin src0to1536 src1536to3072
theorem src0to3372 : SourceSlice 0 3372 := sourceJoin src0to3072 src3072to3372
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h) (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun j hj => sourceSound hp hn hu (src0to3372 j (Nat.zero_le j) hj)
end W93Geom

-- Combine with the canonical R2 import and the W40Coloring definitions.
namespace W138LeafBridge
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

theorem semanticToLeaf
    (solve : ∀ g : Coloring, Packet g →
      g 6 7 8 = true → g 7 8 9 = false → g 6 7 9 = false → g 6 8 9 = false →
      g 4 5 6 = false → g 7 10 11 = false → g 5 7 9 = false →
      g 2 3 4 = false → g 10 11 12 = false → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch p0 p1
  obtain ⟨h678, h789, h679, h689, h456⟩ := hbase
  obtain ⟨h7_10_11, h579⟩ := hbranch
  rcases solve g hp h678 h789 h679 h689 h456 h7_10_11 h579 p0 p1 with h | h | h | h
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

end W138LeafBridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1.H1 := by
  apply W138LeafBridge.semanticToLeaf
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8
  apply W93Geom.finiteOutcome h hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
